"""Barbell risk-budget shell, v2.4 SHADOW candidate (research only, not the hosted entry).

Evolved from v2.3 FINAL (paper_v2_barbell.py, sha256 87d022ec...), which stays frozen as the gated
fallback. Everything v2.4 adds is OFF by default, so with the shipped switches this file decides
exactly as v2.3 does:

  * X3_REV   reverse proxy carry: long a Binance perpetual, short the IBKR proxy priced from it,
             while the perpetual's funding pays the long. Zero basis by construction.
  * ROOF     cross-section on the ratio of a coin's two Binance spot volumes (USDC over USDT).
  * DD_BUDGET  a ceiling on total gross from the room left above the line, met on the equity
             left after the cost of the cut itself; no tolerance on the way down.
  * SEED     a $20 holding so that an otherwise empty account still counts as invested.

Two things differ from v2.3 whatever the switches, and only where v2.3 could not be exact:
  * the line, the ladder levels and the cost margin are compared in the parser's own precision,
    so they are exact to the 96th decimal the parser reads (v2.3: about 70 at this account size);
  * X3_REV reads a funding interval strictly (see STRICT_INTERVAL_CLOCK); the other engines
    read it as v2.3 did.

The v2.3 text follows unchanged.

Barbell risk-budget shell, prototype v2.3 "B50, live-hardened".

One UTF-8 JSON snapshot on stdin, one JSON decision on stdout; standard library only, Decimal
for every amount, no state between calls, no disk, no network, no secrets.

What is new against the gated v1 core (whose parsing, 0.2.8 cost model, mode validators and
encoder are reused here unchanged):

  * Budgets by engine inside one total. Default "B50": 50% of post-cost equity in all, X2
    cross-section 35%, X1A dislocation pairs 15% (it may stretch to 25% with room others are not
    entitled to), X3 anchor and X4 trend switched off. BUDGET_B85 keeps the wider Wave 2 barbell
    for comparison runs.
  * No new position unless the whole book could still be closed in one step from the lock level
    without the exit cost eating the 55 bp that separate it from the line.
  * A drawdown ladder with room to breathe: 1.00% yellow, 1.60% orange, 2.15% red, 2.45% lock.
  * Every engine has its OWN pause switch (its own drawdown level and its own open-loss stop), so
    a losing trend sleeve cannot lock a market-neutral sleeve out.
  * Hold exact quantity: a holding is copied to the digit until an engine exits it, the ladder
    cuts it, or it drifts 15% past a cap. Nothing is resized hour by hour.
  * Stateless hysteresis: open above one threshold, keep above a lower one, judged only from
    the positions in the snapshot.
  * Every cost the shell chooses to pay, entry or exit, is charged exactly before it is sent,
    and none may carry the account across the 97% line.

v2.2, after the first live fills on the external account:

  * X1A puts new exposure only on a Binance contract paired with a NATIVE Hyperliquid perpetual
    on a crypto underlying: no HIP-3 dex leg (xyz:, io:, para:, any other prefix), no -us / -kr
    style underlying, both legs at least $5M of 24h volume, the two prices within 1.2% of each
    other, the Binance funding interval known. Of two Binance contracts on one underlying the
    USDT one is taken, then the larger volume; never the alphabetically first. (The platform's
    "thin" flag only means under $50M a day; refusing on it is a switch, off by default.)
  * X1A builds a pair over several hours: at most 12 bp of impact a step, 8% of equity a pair,
    exact hold once a leg is within 90% of its target. On the way out below the red level no
    step moves either leg more than 12 bp either, the last one included.
  * X2 starts at once when it holds nothing; with one leg on it keeps to its six-hour grid.
  * An unknown Binance funding interval never opens anything. The settlement-hour guess is off.
  * Account amounts are read exactly to 96 decimals; quotes up to 50 s old may be opened on.

v2.3 adds X5 (off by default): the same cross-section frame as X2, ordered by one exact Decimal
ratio, Hyperliquid 24h volume over Binance 24h volume. It needs no funding interval.

ENGINE_CONFIG below is the whole switchboard. Set every "enabled" to False for the safe mode:
the shell then only holds pairs, closes lone legs and follows the ladder.
"""

import json
import math
import re
import sys
from decimal import ROUND_DOWN, Context, Decimal, InvalidOperation, localcontext

D = Decimal
ZERO = D(0)
ONE = D(1)
BP = D(10000)

MAX_OUTPUT_BYTES = 1_048_576
MAX_TARGETS = 3_100
MAX_INPUT_BYTES = 64 * 1024 * 1024
MAX_MODEL_REQUEST_BYTES = 4096
QUOTE_MAX_AGE_MS = 60_000
ENTRY_MAX_AGE_MS = 50_000
ENTRY_MAX_SKEW_MS = 3_000
HOUR_MS = 3_600_000
DAY_MS = 86_400_000

# ---- budgets: shares of post-cost equity, gross -------------------------------------------
BUDGET_B50 = {"total": D("0.50"), "anchor": D("0.45"), "alpha": D("0.50")}
BUDGET_B85 = {"total": D("0.85"), "anchor": D("0.45"), "alpha": D("0.40")}   # Wave 2 barbell, comparison only
BUDGET = BUDGET_B50
GROSS_BUFFER = D("0.98")          # sum |qty * mark| <= 0.98 * E', inside the platform's 1.0 * E'
VENUE_CAP = D("0.60")
DRIFT_BAND = D("1.15")            # a HELD position is trimmed only once it is 15% past a cap
SIZING_MARGIN = D("0.98")
MIN_LEG_USD = D(500)

# ---- drawdown ladder (bp of the peak) ---------------------------------------------------
YELLOW_BP, ORANGE_BP, RED_BP, LOCK_BP = 100, 160, 215, 245
ORANGE_CUT = D("0.5")             # alpha is halved on every call while orange
RED_GROSS_CAP = D("0.20")         # what may remain while red, anchor only
LINE = D("0.97")
LINE_MARGIN = D("0.0002")         # costs we choose to pay should leave 2 bp of the peak above the line
LOCK_BUFFER = D(300 - LOCK_BP) / 10000      # 55 bp of the peak between the lock level and the line
DEGRADED_CUT = D("0.10")

# ---- pre-entry stressed-exit check --------------------------------------------------------
STRESS_EXIT_K_MULT = D(4)         # the exit is priced as if 24h volume had fallen 75%
EXIT_BUDGET_SHARE = D("0.5")      # a sliced exit plans to spend at most half of what is left above the line
EXIT_RESERVE = (LOCK_BUFFER - LINE_MARGIN) * (1 - EXIT_BUDGET_SHARE)   # 26.5 bp of the peak a planned exit leaves above the line

# ---- exits ------------------------------------------------------------------------------
SLICE_GRID = tuple(D(x) for x in ("1", "0.9", "0.8", "0.75", "0.7", "0.6", "0.5", "0.4", "0.3", "0.25", "0.2", "0.1"))
SLICE_GRID_FINE = (D("0.05"), D("0.02"), D("0.01"))
K_MAX = D(2000)
MAX_REDUCE_OFFSET_BP = D(250)
QTY_STEP = D("0.000001")

# ---- optional two-round model hook: off, so a missing model can never stall a round ------
MODEL_HOOK_ENABLED = False
MODEL_CHOICES = ("risk_on", "risk_off")

# ---- the switchboard --------------------------------------------------------------------
# budget       share of equity this engine may hold, gross (budget_max: how far it may stretch
#              into room that the other engines are not entitled to at the moment)
# name_cap     gross per underlying, all legs together, share of equity
# pause_new_dd_bp  this engine opens nothing new once drawdown reaches this level
# loss_budget  a trade is closed once its open loss reaches this share of equity (when the
#              snapshot carries entry prices or unrealised PnL); engine_stop pauses the engine
# gap_stress   same-direction gap charged before entry on the engine's unhedged legs
ENGINE_ORDER = ("SEED", "X3", "X3_REV", "X1A", "X4", "X5", "ROOF", "X2")
SINGLE_LEG_ENGINES = ("X5", "ROOF", "X2")      # all hold lone Binance perpetuals; see X2CrossSection.claims
ENGINE_CONFIG = {
    "X3": dict(enabled=False, sleeve="anchor", budget=0.45, name_cap=0.12, pause_new_dd_bp=ORANGE_BP,
               loss_budget=0.003, engine_stop=0.006, max_impact_bp=5.0, max_new=8,
               open_bp=0.5, hold_bp=-0.5, open_without_prediction=False, allow_short_proxy=False,
               min_volume_usd=5000000.0),     # open_bp / hold_bp: funding of the mapped perpetual in bp an hour
    # X1A names its two size limits its own way; the adapter maps them onto name_cap / max_impact_bp:
    #   per_pair_cap  both legs of one pair together, share of equity (8% = $400k a leg at $10M)
    #   step_imp_bp   impact one hourly step may cause on the thinner leg, building or leaving
    #   tot_imp_bp    impact a whole leg may represent at today's k (binds only on thin names)
    "X1A": dict(enabled=False, sleeve="alpha", budget=0.15, budget_max=0.25, pause_new_dd_bp=ORANGE_BP,
                loss_budget=0.003, engine_stop=0.006, max_new=3,
                open_bp_h=1.0, hold_bp_h=0.3, horizon_h=24.0, stop_frac=0.075, unknown_benefit_h=8.0,
                per_pair_cap=0.08, step_imp_bp=12.0, tot_imp_bp=50.0, hold_frac=0.90, min_step_usd=10000.0,
                gradual_exit=True, allow_thin=True, min_volume_usd=5000000.0, max_entry_basis_bp=120.0,
                exit_ineligible=False),
    "X4": dict(enabled=False, sleeve="alpha", budget=0.10, name_cap=0.04, pause_new_dd_bp=YELLOW_BP,
               loss_budget=0.003, engine_stop=0.006, max_impact_bp=10.0, max_new=2, max_names=4, gap_stress=0.12,
               z_open=1.5, z_hold=0.5, risk_bp=10.0, stop_vols=2.0, min_frames=16, min_span_h=20.0,
               venues=("binance", "hyperliquid")),
    "X2": dict(enabled=False, sleeve="alpha", budget=0.35, name_cap=0.02, own_limits=True, pause_new_dd_bp=YELLOW_BP,
               loss_budget=0.003, engine_stop=0.006, max_impact_bp=2.0, max_new=24,
               phase=0, tails=True, exclude_diff_bp_h=1.0, basis_max_bp=500.0, cold_start=True, allow_thin=True),
    # X5: long the 10 names Hyperliquid trades most relative to Binance, short the 10 it trades least.
    #   shrink        size limit falls with funding and basis magnitude, as in X2 (False: equal weight)
    #   min_leg_usd   a new leg smaller than this is not opened
    "X5": dict(enabled=False, sleeve="alpha", budget=0.10, name_cap=0.02, own_limits=True, pause_new_dd_bp=YELLOW_BP,
               loss_budget=0.003, engine_stop=0.006, max_impact_bp=2.0, max_new=24,
               phase=0, shrink=True, min_leg_usd=10000.0, min_volume_usd=0.0,
               exclude_diff_bp_h=1.0, basis_max_bp=500.0, cold_start=True, allow_thin=True),
    # ---- v2.4 shadow engines, all off -------------------------------------------------------
    # X3_REV: long Binance perpetual / short its IBKR proxy while funding pays the long.
    #   open_net_bp_h  funding in bp an hour AFTER the round trip is spread over horizon_h
    #   hold_bp_h      a pair is kept while the raw funding is at least this, bp an hour
    "X3_REV": dict(enabled=False, sleeve="anchor", budget=0.16, pause_new_dd_bp=ORANGE_BP,
                   loss_budget=0.003, engine_stop=0.006, max_new=2,
                   open_net_bp_h=1.0, hold_bp_h=0.3, horizon_h=24.0,
                   per_pair_cap=0.08, step_imp_bp=12.0, tot_imp_bp=50.0, hold_frac=0.90, min_step_usd=10000.0,
                   gradual_exit=True, min_volume_usd=5000000.0),
    # ROOF: u = ln((USDC spot volume / USDT spot volume) / center); score = min(u, -right_slope * u).
    #   Long the 10 highest scores, short the 10 lowest, on the USDT perpetual, equal weight, once a day.
    #   max_volume_age_h  all three volumes must carry one volume_end_ms no older than this
    "ROOF": dict(enabled=True, sleeve="alpha", budget=0.15, name_cap=0.025, own_limits=True, pause_new_dd_bp=YELLOW_BP,
                 loss_budget=0.003, engine_stop=0.006, max_impact_bp=2.0, max_new=24,
                 phase=2, period_h=24, min_leg_usd=10000.0, center=0.10, right_slope=0.25, max_volume_age_h=26,
                 exclude_diff_bp_h=1.0, cold_start=True, allow_thin=True, neutralize_nv=False),
    # SEED: one tiny long so that an account with nothing else on still accrues invested time.
    "SEED": dict(enabled=True, sleeve="anchor", budget=0.0001, name_cap=0.0001, pause_new_dd_bp=LOCK_BP,
                 loss_budget=1.0, engine_stop=1.0, max_impact_bp=1.0, max_new=1,
                 instrument="binance:BTCUSDT", usd=20.0, max_usd=100.0),
}

# ---- drawdown budget: a ceiling on total gross from the room left above the line -------------
# gross / equity <= max(0, (1 - line * peak / equity - reserve) / stress)
# At the peak that is 28.4% of equity; 18.1% at a 1% drawdown; 7.6% at 2%; nothing from 2.7%.
# On the way DOWN there is no tolerance: the book is cut until, measured on the equity left
# after the cost of that very cut (E' = E - cost(old, target)),
#     gross(target) <= max(0, min(total budget * E', ((1 - reserve) * E' - line * peak) / stress))
# On the way UP there is a dead band, so a book cut this hour is not rebuilt the next:
#   regrow_min      nothing is added while less than this share of equity is free under the ceiling
#   solve_steps     fixed-point steps before the search falls back to bisection
#   respect_step_cap  an engine that leaves in capped steps (X1A, X3_REV) keeps its cap below the
#                   red level; a book that cannot get under the ceiling that way is reported "over"
#   exempt_sleeves  sleeves left out of the ceiling, e.g. ("anchor",) for zero-basis pairs
DD_BUDGET = dict(enabled=True, line=0.97, reserve=0.003, stress=0.095, regrow_min=0.035, solve_steps=12,
                 respect_step_cap=True, exempt_sleeves=())

# ---- Binance funding intervals --------------------------------------------------------------
INTERVAL_MODULO_FALLBACK = False  # layer 3 below is OFF: an interval comes from signals or the table, or is unknown
# Binance moves contracts between intervals (three share perpetuals went 8h -> 1h -> 8h within
# four days of December). A table entry is a past observation; the next settlement time in the
# quote is the only fresh evidence a stateless process has. In STRICT reading a table entry is
# used only when that evidence rules out every LONGER interval the venue uses: read too short,
# a per-period rate is overstated by the ratio of the two (1h for 8h: eight times). So a 1h
# entry is usable while the next settlement is not on a 4h boundary, a 4h entry while it is not
# on an 8h boundary, an 8h entry whenever it is not contradicted; otherwise only a signal will do.
# X3_REV always reads strictly. The switch extends it to every engine (off: v2.3 behaviour).
STRICT_INTERVAL_CLOCK = False
INTERVAL_CANDIDATES = (1, 4, 8)   # the intervals found on the venue (all 834 contracts of the table)
# Exact Binance contract symbols by settlement interval. Source: codex2_x2_x3/bn_intervals_verified.json
# (sha256 6af445562b97060d..., taken 2026-12-28T04:35Z from Binance fundingInfo + exchangeInfo,
# cross-checked there against BAPI and the DSH radar). A snapshot: intervals do change.
# A symbol in none of the three lists has an UNKNOWN interval; it is never assumed to be 8h.
_BN_1H = (
    "BIGTIMEUSDT BTWUSDT DIAUSDT DYMUSDT KORUUSDC KORUUSDT MOVEUSDT NVDLUSDT NVDUSDT OUSDT SKDDUSDT SKUUUSDT "
    "SOXLUSDC SOXLUSDT SOXSUSDT"
).split()
_BN_4H = (
    "0GUSDT 1000000MOGUSDT 1000BONKUSDC 1000BONKUSDT 1000CATUSDT 1000CHEEMSUSDT 1000RATSUSDT 1000SATSUSDT 100"
    "0XECUSDT 1MBABYDOGEUSDT 2ZUSDT 4USDT ACEUSDT ACTUSDT ACUUSDT ADAUSDC AEROUSDT AEVOUSDT AGTUSDT AIAUSDT A"
    "IGENSYNUSDT AINUSDT AIOTUSDT AIOUSDT AIXBTUSDT AKEUSDT AKTUSDT ALCHUSDT ALICEUSDT ALLOUSDT ALPINEUSDT AL"
    "TUSDT ANIMEUSDT ANKRUSDT API3USDT APRUSDT ARCUSDT ARIAUSDT ARKUSDT ARXUSDT ASRUSDT ASTERUSDT ATHUSDT ATU"
    "SDT AUCTIONUSDT AUSDT AVAAIUSDT AVAUSDT AVNTUSDT AWEUSDT AXLUSDT AXSUSDT AZTECUSDT B2USDT BABYUSDT BANAN"
    "AS31USDT BANANAUSDT BANKUSDT BANUSDT BARDUSDT BASEDUSDT BASUSDT BBUSDT BEAMXUSDT BEATUSDT BERAUSDT BILLU"
    "SDT BIOUSDC BIOUSDT BIRBUSDT BLESSUSDT BLUAIUSDT BLURUSDT BMTUSDT BOMEUSDC BOMEUSDT BRETTUSDT BREVUSDT B"
    "ROCCOLI714USDT BROCCOLIF3BUSDT BRUSDT BSBUSDT BSVUSDT BTRUSDT BULLAUSDT BUSDT BYDUSDT BZUSDT CAKEUSDT CA"
    "PUSDT CARVUSDT CATIUSDT CCUSDT CETUSUSDT CFGUSDT CGPTUSDT CHILLGUYUSDT CHIPUSDT CLANKERUSDT CLOUSDT CLUS"
    "DT COAIUSDT COLLECTUSDT COOKIEUSDT COPPERUSDT COTIUSDT COWUSDT CROSSUSDT CSOPSAMSUNG2LUSDT CSOPSKHYNIX2L"
    "USDT CTKUSDT CTRUSDT CTUSDT CUSDT CVCUSDT CVXUSDT CXMTUSDT CYBERUSDT CYSUSDT DATAIPUSDC DATAIPUSDT DEEPU"
    "SDT DEXEUSDT DODOXUSDT DOGSUSDT DOLOUSDT DOODUSDT DOSUSDT DRIFTUSDT DUSKUSDT EDENUSDT EDGEUSDT EIGENUSDT"
    " ELSAUSDT ENAUSDC ENAUSDT ENJUSDT ENSOUSDT ERAUSDT ESPORTSUSDT ESPUSDT ETHFIUSDC ETHFIUSDT ETHWUSDT EULU"
    "SDT EVAAUSDT FARTCOINUSDT FFUSDT FHEUSDT FIDAUSDT FIGHTUSDT FLOCKUSDT FLOWUSDT FLUIDUSDT FLUXUSDT FOGOUS"
    "DT FOLKSUSDT FORMUSDT FRAXUSDT FUSDT GASUSDT GENIUSUSDT GIGADEVUSDT GIGGLEUSDT GLMUSDT GMTUSDT GOATUSDT "
    "GPSUSDT GRAMUSDT GRASSUSDT GRIFFAINUSDT GRVTUSDT GTCUSDT GUNUSDT GUSDT GWEIUSDT HAEDALUSDT HANAUSDT HANM"
    "IUSDT HBARUSDC HEMIUSDT HIVEUSDT HK0625USDT HK0700USDT HK0992USDT HK1810USDT HK1888USDT HMSTRUSDT HOLOUS"
    "DT HOMEUSDT HOTUSDT HUMAUSDT HUSDT HYPERUSDT HYPEUSDC HYPEUSDT HYUNDAIUSDT ICNTUSDT IDOLUSDT IDUSDT ILVU"
    "SDT IMXUSDT INITUSDT INUSDT INXUSDT IOSTUSDT IOTXUSDT IOUSDT IRYSUSDT JCTUSDT JDUSDT JELLYJELLYUSDT JSTU"
    "SDT JTOUSDT JUPUSDT KAIAUSDT KAITOUSDC KAITOUSDT KASUSDT KATUSDT KAVAUSDT KERNELUSDT KGENUSDT KITEUSDT K"
    "MNOUSDT KODEX200USDT KOMAUSDT KUAISHOUUSDT LABUSDT LAUSDT LAYERUSDT LGELECTRONICSUSDT LIGHTUSDT LINEAUSD"
    "T LISTAUSDT LITUSDT LPTUSDT LSKUSDT LUMIAUSDT LUNA2USDT MAGICUSDT MAGMAUSDT MANTAUSDT MANTRAUSDT MARSCOI"
    "NUSDT MASKUSDT MAVIAUSDT MEGAUSDT MEITUANUSDT MELANIAUSDT MEMEUSDT MERLUSDT METISUSDT METUSDT MEUSDT MEW"
    "USDT MINIMAXUSDT MIRAUSDT MMTUSDT MOCAUSDT MONUSDT MOODENGUSDT MORPHOUSDT MTLUSDT MUBARAKUSDT MUSDT MYXU"
    "SDT NAORISUSDT NATGASUSDT NAVERUSDT NEIROUSDT NEWTUSDT NIGHTUSDT NILUSDT NMRUSDT NOMUSDT NOTUSDT NXPCUSD"
    "T OGNUSDT OGUSDT ONDOUSDT ONEUSDT ONGUSDT ONTUSDT ONUSDT OPENUSDT OPGUSDT OPNUSDT ORCAUSDT ORDERUSDT ORD"
    "IUSDC ORDIUSDT PARTIUSDT PAXGUSDT PENGUUSDC PENGUUSDT PHAROSUSDT PHAUSDT PIEVERSEUSDT PIPPINUSDT PIXELUS"
    "DT PLAYUSDT PLUMEUSDT POLUSDT POLYXUSDT PONSUSDT POPCATUSDT POPMARTUSDT PORTALUSDT POWERUSDT POWRUSDT PR"
    "EDICTUSDT PRLUSDT PROMUSDT PROVEUSDT PUMPUSDT PUNDIXUSDT PYTHUSDT QUSDT RAREUSDT RAVEUSDT RAYSOLUSDT REC"
    "ALLUSDT REDUSDT RENDERUSDT RESOLVUSDT REUSDT REZUSDT RIFUSDT RIVERUSDT RLCUSDT ROBOUSDT RONINUSDT RPLUSD"
    "T RVNUSDT SAFEUSDT SAGAUSDT SAHARAUSDT SAMSUNGEMUSDT SAMSUNGUSDT SANTOSUSDT SAPIENUSDT SCRUSDT SENTUSDT "
    "SHELLUSDT SIGNUSDT SIRENUSDT SKHYNIXUSDT SKLUSDT SKRUSDT SKYAIUSDT SKYUSDT SLPUSDT SLXUSDT SOLVUSDT SOMI"
    "USDT SONICUSDT SOONUSDT SOPHUSDT SPACEUSDT SPKUSDT SPORTFUNUSDT SPXUSDT SQDUSDT STABLEUSDT STARUSDT STBL"
    "USDT STEEMUSDT STOUSDT STRKUSDT SUNUSDT SUPERUSDT SUSDT SWARMSUSDT SXTUSDT SYNUSDT SYRUPUSDT TACUSDT TAG"
    "USDT TAIKOUSDT TAKEUSDT TAOUSDT TAUSDT TENCENTUSDT THEUSDT TIAUSDC TIAUSDT TLMUSDT TNSRUSDT TOSHIUSDT TO"
    "WNSUSDT TRADOORUSDT TRBUSDT TREEUSDT TRIAUSDT TRUMPUSDC TRUMPUSDT TRUSTUSDT TRUTHUSDT TSTUSDT TURBOUSDT "
    "TURTLEUSDT TUSDT TUTUSDT TWTUSDT UAIUSDT UBUSDT UMAUSDT UNITREEUSDT USELESSUSDT USTCUSDT USUALUSDT USUSD"
    "T VANAUSDT VELVETUSDT VIRTUALUSDT VTHOUSDT VVVUSDT WALUSDT WAXPUSDT WCTUSDT WETUSDT WIFUSDC WIFUSDT WLFI"
    "USDC WLFIUSDT WUSDT XAGUSDC XAGUSDT XAIUSDT XANUSDT XAUTUSDT XAUUSDC XAUUSDT XIAOMIUSDT XNYUSDT XPDUSDT "
    "XPINUSDT XPLUSDT XPTUSDT XTZUSDT YBUSDT YGGUSDT ZAMAUSDT ZBTUSDT ZECUSDC ZEREBROUSDT ZESTUSDT ZETAUSDT Z"
    "HIPUUSDT ZHONGJIUSDT ZILUSDT ZKCUSDT ZKPUSDT ZKUSDT ZORAUSDT ZROUSDT ZRXUSDT \u54c8\u57fa\u7c73USDT \u5e01"
    "\u5b89\u4eba\u751fUSDT \u6211\u8e0f\u9a6c\u6765\u4e86USDT \u725b\u6765USDT \u9f99\u867eUSDT"
).split()
_BN_8H = (
    "1000FLOKIUSDT 1000LUNCUSDT 1000PEPEUSDC 1000PEPEUSDT 1000SHIBUSDC 1000SHIBUSDT 1INCHUSDT AAOIUSDT AAPLUS"
    "DT AAVEUSDC AAVEUSDT ABBVUSDT ACHUSDT ACNUSDT ADAUSDT ADBEUSDT AGLDUSDT AGPUUSDT AKAMUSDT ALABUSDT ALGOU"
    "SDT ALLUSDT AMATUSDT AMCUSDT AMDLUSDT AMDUSDT AMGNUSDT AMZNUSDT ANDDUSDT ANETUSDT ANTUSDT ANUUUSDT APEUS"
    "DT APLDUSDT APPUSDT APTUSDT ARBUSDC ARBUSDT ARKMUSDT ARMUSDT ARPAUSDT ARTYUSDT ARUSDT ASEUSDT ASMLUSDT A"
    "STRUSDT ASTSUSDT ATOMUSDT AVAXUSDC AVAXUSDT AVGOUSDT AXTIUSDT BABAUSDT BACUSDT BANDUSDT BATUSDT BBXUSDT "
    "BCHUSDC BCHUSDT BELUSDT BEUSDT BICOUSDT BITOUSDT BMNRUSDT BNBUSDC BNBUSDT BNCUSDT BNTUSDT BOTUSDT BRKBUS"
    "DT BSPUSDT BTCDOMUSDT BTCU BTCUSD1 BTCUSDC BTCUSDT BWETUSDT BXUSDT C98USDT CATUSDT CBRSUSDT CCJUSDT CEGU"
    "SDT CELOUSDT CELRUSDT CFXUSDT CHRUSDT CHZUSDT CIENUSDT CKBUSDT COHRUSDT COINUSDT COMPUSDT COSTUSDT CRCLU"
    "SDT CRDOUSDT CRMLUSDT CRMUSDT CRVUSDC CRVUSDT CRWDUSDT CRWVUSDT CSCOUSDT CTSIUSDT CVNAUSDT CYPHUSDT DAMD"
    "USDT DASHUSDT DDOGUSDT DELLUSDT DISUSDT DJTUSDT DKNGUSDT DOGEUSDC DOGEUSDT DOTUSDT DRAMUSDT DYDXUSDT EBA"
    "YUSDT EDUUSDT EGLDUSDT EIDOUSDT ENSUSDT EQTUSDT ETCUSDT ETHBTC ETHU ETHUSD1 ETHUSDC ETHUSDT ETNUSDT EURU"
    "SDUSDC EWJUSDT EWTUSDT EWYUSDT EWZSUSDT EWZUSDT FETUSDT FILUSDC FILUSDT FLEXUSDT FLNCUSDT FOXCONNUSDT FR"
    "HCUSDT FTNTUSDT FWDIUSDT GALAUSDT GBPUSDUSDC GDXUSDT GEVUSDT GLWUSDT GMEUSDT GMXUSDT GOOGLUSDT GPROUSDT "
    "GRTUSDT GSUSDT GTLBUSDT HBARUSDT HDUSDT HIMSUSDT HOODUSDT HPEUSDT HUTUSDT IBITUSDT IBKRUSDT IBMUSDT ICPU"
    "SDT IGVUSDT INJUSDT INTCUSDC INTCUSDT INTWUSDT IONQUSDT IOTAUSDT IRENUSDT IVVUSDT IWMUSDT JASMYUSDT JNJU"
    "SDT JOEUSDT JPMUSDT KLACUSDT KNCUSDT KOUSDT KSMUSDT KSTRUSDT LDOUSDT LINKUSDC LINKUSDT LITEUSDT LLYUSDT "
    "LQTYUSDT LRCXUSDT LTCUSDC LTCUSDT LYTEUSDT MANAUSDT MARAUSDT MAVUSDT MCDUSDT MDBUSDT MDTUSDT MEDIATEKUSD"
    "T MELIUSDT METAUSDT MINAUSDT MOONSHOTUSDT MPUSDT MRKUSDT MRNAUSDT MRVLUSDT MSFTUSDT MSTRUSDT MSTUUSDT MU"
    "USDC MUUSDT MUUUSDT MVLLUSDT NBISUSDT NEARUSDC NEARUSDT NEOUSDC NEOUSDT NETUSDT NFLXUSDT NIOUSDT NKEUSDT"
    " NOKUSDT NOWUSDT NUUSDT NVDAUSDC NVDAUSDT NVOUSDT OKLOUSDT ONDSUSDT OPENAIUSDT OPUSDT ORCLUSDT OURAUSDT "
    "OXYUSDT PANWUSDT PATHUSDT PAYPUSDT PDDUSDT PENDLEUSDT PENGUSDT PEOPLEUSDT PFEUSDT PLTRUSDT PYPLUSDT QCOM"
    "USDT QNTUSDT QNTXUSDT QQQUSDT QTUMUSDT RAMUSDT RBLXUSDT RDDTUSDT RDWUSDT RIVNUSDT RKLBUSDT ROSEUSDT RSRU"
    "SDT RUMUSDT RUNEUSDT SANDUSDT SECZUSDT SEIUSDT SFPUSDT SHAZUSDT SHOPUSDT SKHYUSDC SKHYUSDT SMCIUSDT SMHU"
    "SDT SMRUSDT SNDKUSDC SNDKUSDT SNOWUSDT SNPSUSDT SNXUSDT SNXXUSDT SOFIUSDT SOLUSDC SOLUSDT SONYUSDT SOXXU"
    "SDT SPCXUSD1 SPCXUSDC SPCXUSDT SPELLUSDT SPYUSDT SQQQUSDT SSVUSDT STMUSDT STRCUSDT STXUSDT STXXUSDT SUIU"
    "SDC SUIUSDT SUSHIUSDT TBTUSDT TEAMUSDT TEMUSDT TERUSDT THETAUSDT TMFUSDT TQQQUSDT TRXUSDC TRXUSDT TSLAUS"
    "DT TSLLUSDT TSMCUSDT TSMUSDT TTWOUSDT TWSTUSDT TXNUSDT TZAUSDT UBERUSDT UNHUSDT UNIUSDC UNIUSDT URNMUSDT"
    " USARUSDT USDBRLUSDT USDCUSDT USDEXUSDT USDJPYUSDC UVXYUSDT VETUSDT VKTXUSDT VRTUSDT VSTUSDT VUSDT WDCUS"
    "DT WENUSDT WLDUSDC WLDUSDT WMTUSDT WOOUSDT XBIUSDT XLEUSDT XLMUSDT XMRUSDT XOMUSDT XRPUSDC XRPUSDT XVGUS"
    "DT XVSUSDT YFIUSDT ZCSHUSDT ZECUSDT ZENUSDT ZMUSDT ZSUSDT"
).split()
BN_INTERVAL_H = {**{k: 1 for k in _BN_1H}, **{k: 4 for k in _BN_4H}, **{k: 8 for k in _BN_8H}}

_NUMBER = re.compile(r"[+-]?[0-9]+(?:\.[0-9]+)?(?:[Ee][+-]?[0-9]+)?")
_Q96 = D("1e-96")                 # real post-trade /account scalars carry 43+ decimals
_LIMIT = D(10) ** 18
_PLAIN = re.compile(r"-?[0-9]+(?:\.[0-9]+)?")


# =======================================================================================
# 1. Errors and strict input parsing (from the gated v1 core)
# =======================================================================================
class PaperError(ValueError):
    """Carries a static reason code. Never put snapshot content in the message."""

    code = "paper_error"

    def __init__(self, reason: str = ""):
        super().__init__(reason)
        self.reason = reason


class InputError(PaperError):
    code = "invalid_input"


class NoSafeDecision(PaperError):
    code = "no_safe_decision"


class CostError(PaperError):
    code = "cost_rejected"


class RiskError(PaperError):
    code = "risk_input_missing"


class OutputError(PaperError):
    code = "invalid_output"


def _unique_object(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise InputError("duplicate_key")
        out[key] = value
    return out


def _reject_constant(_name):
    raise InputError("non_finite_number")


def _exact_float(text):
    value = D(text)
    if not value.is_finite():
        raise InputError("non_finite_number")
    return value


def strict_loads(text: str):
    """json.loads that refuses duplicate keys, NaN/Infinity and trailing data."""
    try:
        return json.loads(
            text,
            object_pairs_hook=_unique_object,
            parse_constant=_reject_constant,
            parse_float=_exact_float,
        )
    except InputError:
        raise
    except (ValueError, RecursionError, InvalidOperation):
        raise InputError("malformed_json") from None


def amount(raw) -> Decimal:
    # Decimal alone also accepts underscores, whitespace and non-ASCII numerals.
    if not isinstance(raw, str) or len(raw) > 128 or not _NUMBER.fullmatch(raw):
        raise InputError("invalid_decimal")
    value = D(raw)
    # Own context: exact under any caller precision, and no arithmetic signal can escape.
    with localcontext(Context(prec=140)):
        if value.copy_abs() >= _LIMIT or value != value.quantize(_Q96):
            raise InputError("decimal_out_of_range")
    return value


def scalar(raw) -> Decimal:
    """Account-level amount: a decimal string, or a JSON number that is not a bool."""
    if isinstance(raw, str):
        return amount(raw)
    if isinstance(raw, bool) or not isinstance(raw, (int, Decimal)):
        raise InputError("invalid_amount")
    value = D(raw)
    if not value.is_finite() or value.copy_abs() >= _LIMIT:
        raise InputError("amount_out_of_range")
    return value


def fresh(quote: dict, now: int) -> bool:
    stamp = quote.get("as_of_ms")
    if type(stamp) is not int or stamp <= 0 or not 0 <= now - stamp <= QUOTE_MAX_AGE_MS:
        return False
    if type(quote.get("close_only", False)) is not bool:
        return False
    try:
        return amount(quote.get("price", "")) > 0
    except (InvalidOperation, ValueError):
        return False


def spot_namespace(key: str) -> bool:
    # Reserve these IDs even if a quote loses its market tag.
    name = key.lower()
    return name.startswith(("binance:spot:", "hyperliquid:@")) or name == "hyperliquid:purr/usdc"


def canonical_symbol(symbol: str) -> bool:
    # Live venue keys are opaque JSON strings. Decode only to verify the bytes.
    if not re.fullmatch(r"[!-~]+", symbol):
        return False
    raw = bytearray()
    for part in re.findall(r"~[0-9A-F]{2}|.", symbol):
        if len(part) == 1:
            if part in "#%*,/?~":
                return False
            raw.append(ord(part))
            continue
        value = int(part[1:], 16)
        if value < 128 and value not in b"#%*,/?~":
            return False
        raw.append(value)
    try:
        raw.decode("utf-8")
    except UnicodeDecodeError:
        return False
    return True


def valid_spot_id(key: str, venue) -> bool:
    if venue == "hyperliquid":
        return re.fullmatch(r"hyperliquid:@(?:0|[1-9][0-9]{0,8})", key) is not None
    if venue != "binance" or not key.startswith("binance:spot:"):
        return False
    symbol = key[len("binance:spot:"):]
    return len(symbol) <= 59 and ":" not in symbol and canonical_symbol(symbol)


def valid_perpetual_id(key: str, venue) -> bool:
    prefix, _, native = key.partition(":")
    if prefix != venue or len(native) > 64:
        return False
    if venue == "binance":
        return ":" not in native and canonical_symbol(native)
    if venue != "hyperliquid":
        return False
    dex, separator, coin = native.partition(":")
    if not separator:
        return re.fullmatch(r"[A-Za-z0-9]{1,16}", native) is not None
    return (
        dex != "dex" and re.fullmatch(r"[a-z0-9]{1,16}", dex) is not None and canonical_symbol(coin)
    )


class Quote:
    """A fresh quote. kind: perp (direct), spot, ref (IBKR / proxy on a direct perp), invalid."""

    __slots__ = (
        "id", "raw", "venue", "underlying", "price", "as_of", "kind", "close_only",
        "s", "k", "f", "bid", "ask", "ask_size", "volume", "volume_end",
    )


def _optional(raw: dict, key: str):
    """Non-negative decimal field, or None when absent or unusable (never silently zero)."""
    if key not in raw:
        return None
    try:
        value = amount(raw[key])
    except ValueError:
        return None
    return value if value >= 0 else None


def _is_direct_perp(key: str, raw: dict) -> bool:
    underlying = raw.get("underlying")
    source = raw.get("price_source", "")
    return (
        valid_perpetual_id(key, raw.get("venue", ""))
        and isinstance(underlying, str)
        and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._:/@-]{0,127}", underlying) is not None
        and raw.get("market", "") == ""
        and raw.get("mapped_instrument", "") == ""
        # Only a direct DataHub quote can attest the wider live alphabet.
        and (
            source == "datahub"
            or (source == "" and re.fullmatch(r"[A-Za-z0-9._&=+:~-]+", key) is not None)
        )
    )


def _is_valid_spot(key: str, raw: dict) -> bool:
    underlying = raw.get("underlying")
    return (
        raw.get("market") == "spot"
        and valid_spot_id(key, raw.get("venue", ""))
        and isinstance(underlying, str)
        and len(underlying) <= 64
        and re.fullmatch(r"u:[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*", underlying) is not None
        and raw.get("price_source") == "datahub"
        and raw.get("mapped_instrument", "") == ""
        and raw.get("fee_bps") == "10"
        and "next_funding_ms" not in raw
        and "oracle" not in raw
    )


def _is_valid_ref(key: str, raw: dict, direct: dict) -> bool:
    ref = direct.get(raw.get("mapped_instrument")) if isinstance(raw.get("mapped_instrument"), str) else None
    if (
        raw.get("venue") != "ibkr"
        or not re.fullmatch(r"ibkr:usequity:[1-9][0-9]*", key)
        or ref is None
        or raw.get("price_source") not in ("ibkr", "proxy")
        or ref.get("underlying") != raw.get("underlying")
    ):
        return False
    if raw["price_source"] == "proxy" and (
        amount(raw["price"]) != amount(ref["price"]) or raw["as_of_ms"] != ref["as_of_ms"]
    ):
        return False
    return True


def build_quotes(raw_quotes: list, now: int) -> dict:
    """Fresh quotes by raw instrument ID. Stale or malformed quotes are simply absent."""
    seen = {}
    for raw in raw_quotes:
        if not isinstance(raw, dict):
            raise InputError("invalid_quote")
        key = raw.get("instrument")
        if not isinstance(key, str) or not key:
            raise InputError("invalid_instrument")
        if key in seen:
            raise InputError("duplicate_instrument")
        seen[key] = raw
    live = {key: raw for key, raw in seen.items() if fresh(raw, now)}
    direct = {key: raw for key, raw in live.items() if _is_direct_perp(key, raw)}
    quotes = {}
    for key, raw in live.items():
        quote = Quote()
        quote.id, quote.raw = key, raw
        quote.venue = raw.get("venue") if isinstance(raw.get("venue"), str) else ""
        quote.underlying = raw.get("underlying") if isinstance(raw.get("underlying"), str) else ""
        quote.price = amount(raw["price"])
        quote.as_of = raw["as_of_ms"]
        quote.close_only = raw.get("close_only", False)
        if key in direct:
            quote.kind = "perp"
        elif raw.get("market") == "spot" or spot_namespace(key):
            quote.kind = "spot" if _is_valid_spot(key, raw) else "invalid"
        else:
            quote.kind = "ref" if _is_valid_ref(key, raw, direct) else "invalid"
        if not quote.venue or not quote.underlying:
            quote.kind = "invalid"
        quote.s = _optional(raw, "slippage_bps")
        quote.k = _optional(raw, "impact_bps_per_million")
        quote.f = _optional(raw, "fee_bps")
        quote.bid = _optional(raw, "bid")
        quote.ask = _optional(raw, "ask")
        quote.ask_size = _optional(raw, "ask_size")
        quote.volume = _optional(raw, "volume_24h_usd")
        quote.volume_end = raw.get("volume_end_ms") if type(raw.get("volume_end_ms")) is int else None
        quotes[key] = quote
    return quotes


class Leg:
    """One holding. ok is False when it has no fresh, verified, source-consistent quote."""

    __slots__ = ("id", "qty", "quote", "ok", "why", "underlying", "upnl")


def _verify_leg(position: dict, qty: Decimal, quote) -> str:
    if quote is None:
        return "missing_or_stale_quote"
    if any(position.get(f, "") != quote.raw.get(f, "") for f in ("mapped_instrument", "price_source")):
        return "source_changed"
    if quote.kind == "invalid":
        return "unverified_quote"
    if quote.kind == "spot":
        if qty <= 0:
            return "invalid_spot_holding"
        if "as_of_ms" in position or "mark" in position:
            stamp = position.get("as_of_ms")
            if type(stamp) is not int or not 0 < stamp <= quote.as_of:
                return "spot_quote_predates_mark"
            try:
                mark = amount(position.get("mark"))
            except ValueError:
                return "invalid_spot_mark"
            if mark <= 0 or (stamp == quote.as_of and mark != quote.price):
                return "conflicting_spot_mark"
    return ""


class State:
    __slots__ = ("now", "equity", "peak", "flagged", "quotes", "legs", "marks", "signals", "model_response")

    def held(self) -> dict:
        return {leg.id: leg.qty for leg in self.legs}


def _open_pnl(position: dict, qty: Decimal, quote):
    """Open PnL of one holding when the snapshot lets us know it: unrealized_pnl if present,
    otherwise quantity times (mark minus entry_price). None means unknown, never zero."""
    try:
        if "unrealized_pnl" in position:
            return amount(position["unrealized_pnl"])
        if "entry_price" in position:
            entry = amount(position["entry_price"])
            return qty * (quote.price - entry) if entry > 0 else None
    except ValueError:
        return None
    return None


def parse_snapshot(snapshot) -> State:
    if not isinstance(snapshot, dict):
        raise InputError("root_not_object")
    version = snapshot.get("version")
    if type(version) is not int or version != 1:
        raise InputError("unsupported_version")
    now = snapshot.get("now_ms")
    if type(now) is not int or now <= 0:
        raise InputError("invalid_now_ms")
    account = snapshot.get("account")
    if not isinstance(account, dict):
        raise InputError("invalid_account")
    positions, raw_quotes = account.get("positions"), snapshot.get("quotes")
    if not isinstance(positions, list) or not isinstance(raw_quotes, list):
        raise InputError("invalid_positions_or_quotes")
    flagged = snapshot.get("reduce_only_required", False)
    if type(flagged) is not bool:
        raise InputError("invalid_reduce_only_required")

    state = State()
    state.now, state.flagged = now, flagged
    state.equity = scalar(account.get("equity"))
    if state.equity <= 0:
        raise InputError("non_positive_equity")
    # account.peak is optional. Without a usable one the book is held, never grown.
    state.peak = None
    if "peak" in account:
        try:
            peak = scalar(account["peak"])
            state.peak = peak if peak > 0 else None
        except ValueError:
            state.peak = None
    state.quotes = build_quotes(raw_quotes, now)

    legs = {}
    for position in positions:
        if not isinstance(position, dict):
            raise InputError("invalid_position")
        key = position.get("instrument")
        if not isinstance(key, str) or not key:
            raise InputError("invalid_instrument")
        if key in legs:
            raise InputError("duplicate_position")
        qty = amount(position.get("quantity"))
        if not qty:
            raise InputError("zero_position")
        leg = Leg()
        leg.id, leg.qty, leg.quote = key, qty, state.quotes.get(key)
        leg.why = _verify_leg(position, qty, leg.quote)
        leg.ok = not leg.why
        leg.underlying = leg.quote.underlying if leg.ok else None
        leg.upnl = _open_pnl(position, qty, leg.quote) if leg.ok else None
        legs[key] = leg
    state.legs = [legs[key] for key in sorted(legs)]

    marks = snapshot.get("recent_marks")
    state.marks = marks if isinstance(marks, dict) else None
    # v2: optional side channels. The hosted platform sends neither signals nor (by default) a model response.
    state.signals = snapshot.get("signals") if isinstance(snapshot.get("signals"), dict) else None
    state.model_response = snapshot.get("model_response") if isinstance(snapshot.get("model_response"), dict) else None
    return state


def predicted_funding(quote, now: int):
    """Signed predicted rate, or None for unknown. Unknown is never treated as zero."""
    if quote is None or quote.kind != "perp":
        return None
    raw = quote.raw
    try:
        rate = amount(raw.get("funding_rate_predicted"))
    except ValueError:
        return None
    stamp, nxt = raw.get("funding_predicted_ms"), raw.get("next_funding_ms")
    if type(stamp) is not int or stamp != quote.as_of or not 0 <= now - stamp <= QUOTE_MAX_AGE_MS:
        return None
    if type(nxt) is not int or nxt <= now or nxt % HOUR_MS:
        return None
    if quote.venue == "binance":
        return rate if quote.as_of < nxt <= quote.as_of + DAY_MS else None
    if quote.venue == "hyperliquid":
        return rate if nxt == (quote.as_of // HOUR_MS + 1) * HOUR_MS else None
    return None



# =======================================================================================
# 2. Exact 0.2.8 cost model (from the gated v1 core)
# =======================================================================================
class Fill:
    __slots__ = ("price", "fee", "adverse_cost", "offset_bp", "impact_bp", "notional")


def _zero_fill() -> Fill:
    out = Fill()
    out.price = None
    out.fee = out.adverse_cost = out.offset_bp = out.impact_bp = out.notional = ZERO
    return out


def cost(delta: Decimal, quote, k_fallback=None) -> Fill:
    """Fill price, fee and equity loss for changing a position by delta at this quote.

    N = |d| * P; u = P*s/10000 + P*k*N/10^10 (spot: first term is at least the half spread);
    fill = P + sign(d)*u; fee = |d| * fill * f/10000; loss = |d|*u + fee. A missing k is an
    error unless the caller supplies a conservative fallback. u >= P rejects the change.
    """
    if not delta:
        return _zero_fill()
    if quote is None:
        raise CostError("no_quote")
    if quote.s is None or quote.f is None:
        raise CostError("missing_cost_field")
    k = quote.k if quote.k is not None else k_fallback
    if k is None:
        raise CostError("missing_impact")
    price, size = quote.price, abs(delta)
    notional = size * price
    base = price * quote.s / BP
    if quote.kind == "spot":
        if quote.bid is None or quote.ask is None or not 0 < quote.bid <= quote.ask:
            raise CostError("no_two_sided_book")
        base = max(base, (quote.ask - quote.bid) / 2)
    impact = price * k * notional / D(10) ** 10
    offset = base + impact
    if offset >= price:
        raise CostError("offset_reaches_price")
    fill_price = price + offset if delta > 0 else price - offset
    if quote.kind == "spot":
        # A buy never fills below the ask, a sale never above the bid.
        fill_price = max(fill_price, quote.ask) if delta > 0 else min(fill_price, quote.bid)
        offset = abs(fill_price - price)
        if offset >= price:
            raise CostError("offset_reaches_price")
    out = Fill()
    out.price = fill_price
    out.fee = size * fill_price * quote.f / BP
    out.adverse_cost = size * offset + out.fee
    out.offset_bp = offset / price * BP
    out.impact_bp = impact / price * BP
    out.notional = notional
    return out


def spot_add_violations(delta: Decimal, quote, now: int) -> list:
    """Limits on buying spot. Reductions are exempt from every one of them."""
    if quote is None or quote.kind != "spot":
        return ["not_spot"]
    if delta <= 0:
        return []
    out = []
    if quote.close_only:
        out.append("close_only")
    if quote.bid is None or quote.ask is None or not 0 < quote.bid <= quote.ask:
        return out + ["no_two_sided_book"]
    end = quote.volume_end
    if quote.volume is None or quote.volume <= 0 or end is None or end > now or end // DAY_MS != now // DAY_MS:
        out.append("no_volume_sample")
    elif delta * quote.price * 14400 > quote.volume:
        out.append("volume_limit")
    if (quote.ask - quote.bid) * BP > 100 * quote.price:
        out.append("spread_limit")
    if quote.ask_size is not None and delta > quote.ask_size:
        out.append("ask_size_limit")
    return out



# =======================================================================================
# 3. Line, exposure, output modes, encoder, group reduction (from the gated v1 core)
# =======================================================================================
def _exact():
    # Wide enough for any accepted scalar (below 1e18, 96 decimals) times a level: nothing is rounded.
    return localcontext(Context(prec=140))


def breached(equity: Decimal, peak: Decimal) -> bool:
    with _exact():
        return 100 * equity < 97 * peak


def high_water(peak: Decimal, equity: Decimal) -> Decimal:
    return peak if peak >= equity else equity


class Exposure:
    __slots__ = ("gross", "by_underlying", "by_venue", "venue_sides", "underlying_sides")


def exposure(book: dict, quotes: dict) -> Exposure:
    out = Exposure()
    out.gross, out.by_underlying, out.by_venue = ZERO, {}, {}
    out.venue_sides, out.underlying_sides = {}, {}
    for key in sorted(book):
        qty = book[key]
        if not qty:
            continue
        quote = quotes.get(key)
        if quote is None or quote.kind == "invalid":
            raise RiskError("unpriced_holding")
        value = abs(qty) * quote.price
        out.gross += value
        out.by_underlying[quote.underlying] = out.by_underlying.get(quote.underlying, ZERO) + value
        out.by_venue[quote.venue] = out.by_venue.get(quote.venue, ZERO) + value
        for table, name in ((out.venue_sides, quote.venue), (out.underlying_sides, quote.underlying)):
            longs, shorts = table.get(name, (ZERO, ZERO))
            table[name] = (longs + value, shorts) if qty > 0 else (longs, shorts + value)
    return out


def _is_add(old: Decimal, new: Decimal) -> bool:
    return abs(new) > abs(old) or (bool(old) and bool(new) and (old > 0) != (new > 0))


class Decision:
    __slots__ = ("targets", "reduce_only", "require_hedge", "changed")

    def __init__(self, targets: dict, reduce_only=False, require_hedge=False, changed=()):
        self.targets = dict(targets)
        self.reduce_only, self.require_hedge = bool(reduce_only), bool(require_hedge)
        self.changed = frozenset(changed)


def check_default(legs: list, targets: dict, changed=frozenset(), allow_adds=False) -> None:
    """Default mode replaces the whole book. Every holding not explicitly marked as changed
    must be copied with its exact quantity; an omitted holding would be closed."""
    held = {leg.id: leg.qty for leg in legs}
    if any(not leg.ok for leg in legs):
        raise NoSafeDecision("default_requires_all_quotes")
    if held and not targets and not set(held) <= set(changed):
        raise NoSafeDecision("empty_targets_while_holding")
    for key, qty in held.items():
        if key not in changed and targets.get(key) != qty:
            raise NoSafeDecision("old_leg_not_preserved")
    for key, qty in targets.items():
        if not qty:
            raise NoSafeDecision("default_zero_target")
        if not allow_adds and _is_add(held.get(key, ZERO), qty):
            raise NoSafeDecision("add_not_allowed")


def check_hedge_book(book: dict, quotes: dict) -> None:
    """Every non-empty underlying group is spot long against perpetual short, equal in base
    units, with each perpetual price inside 95%-105% of each spot mid (inclusive)."""
    groups = {}
    for key in sorted(book):
        qty = book[key]
        if not qty:
            continue
        quote = quotes.get(key)
        if quote is None:
            raise NoSafeDecision("require_hedge_unpriced")
        if quote.kind not in ("spot", "perp"):
            raise NoSafeDecision("require_hedge_proxy_or_unverified")
        groups.setdefault(quote.underlying, []).append((quote, qty))
    for members in groups.values():
        spots = [(q, n) for q, n in members if q.kind == "spot"]
        perps = [(q, n) for q, n in members if q.kind == "perp"]
        if not spots or not perps:
            raise NoSafeDecision("require_hedge_not_spot_against_perpetual")
        if any(n <= 0 for _, n in spots) or any(n >= 0 for _, n in perps):
            raise NoSafeDecision("require_hedge_direction")
        if sum(n for _, n in spots) != -sum(n for _, n in perps):
            raise NoSafeDecision("require_hedge_quantity_mismatch")
        for spot, _ in spots:
            for perp, _ in perps:
                if not 95 * spot.price <= 100 * perp.price <= 105 * spot.price:
                    raise NoSafeDecision("require_hedge_price_band")


def check_require_hedge(legs: list, targets: dict, quotes: dict) -> None:
    if not targets:
        raise NoSafeDecision("require_hedge_empty")
    for leg in legs:
        if leg.id not in targets:
            raise NoSafeDecision("require_hedge_missing_old_leg")
        if not leg.ok:
            raise NoSafeDecision("require_hedge_unverified_leg")
    check_hedge_book(targets, quotes)


def check_reduce_only(legs: list, targets: dict, quotes: dict, with_hedge=False) -> None:
    """Non-empty subset of real holdings, each strictly smaller in the same direction or zero.
    Per underlying the signed net quantity may not grow in size or flip. While any holding's
    identity is unknown, only changes that leave every net quantity untouched are allowed."""
    if not targets:
        raise NoSafeDecision("reduce_only_empty")
    by_id = {leg.id: leg for leg in legs}
    for key, new in targets.items():
        leg = by_id.get(key)
        if leg is None:
            raise NoSafeDecision("reduce_only_not_held")
        if not leg.ok:
            raise NoSafeDecision("reduce_only_unpriced_leg")
        if new and ((new > 0) != (leg.qty > 0) or abs(new) >= abs(leg.qty)):
            raise NoSafeDecision("reduce_only_not_smaller")
        if not new and not leg.qty:
            raise NoSafeDecision("reduce_only_not_smaller")
    unknown = any(not leg.ok for leg in legs)
    before, after = {}, {}
    for leg in legs:
        if not leg.ok:
            continue
        before[leg.underlying] = before.get(leg.underlying, ZERO) + leg.qty
        after[leg.underlying] = after.get(leg.underlying, ZERO) + targets.get(leg.id, leg.qty)
    for name, was in before.items():
        now_net = after[name]
        if abs(now_net) > abs(was) or now_net * was < 0:
            raise NoSafeDecision("reduce_only_net_increase")
        if unknown and now_net != was:
            raise NoSafeDecision("reduce_only_unknown_identity")
    if with_hedge:
        if unknown:
            raise NoSafeDecision("require_hedge_unverified_leg")
        check_hedge_book({leg.id: targets.get(leg.id, leg.qty) for leg in legs}, quotes)


def format_quantity(qty: Decimal) -> str:
    text = format(qty, "f")
    return "0" if not qty else text


def encode_targets(decision: Decision) -> bytes:
    """Serialize, then read the bytes back and compare them with what was intended."""
    if len(decision.targets) > MAX_TARGETS:
        raise OutputError("too_many_targets")
    wire = {}
    if decision.require_hedge:
        wire["require_hedge"] = True
    if decision.reduce_only:
        wire["reduce_only"] = True
    wire["targets"] = [
        {"instrument": key, "quantity": format_quantity(decision.targets[key])}
        for key in sorted(decision.targets)
    ]
    try:
        payload = (json.dumps(wire, allow_nan=False) + "\n").encode("utf-8")
    except (TypeError, ValueError, UnicodeError):
        raise OutputError("not_serializable") from None
    if len(payload) > MAX_OUTPUT_BYTES:
        raise OutputError("output_too_large")
    try:
        back = strict_loads(payload.decode("utf-8"))
    except InputError:
        raise OutputError("output_not_reparseable") from None
    flags = {name: True for name in ("require_hedge", "reduce_only") if getattr(decision, name)}
    if not isinstance(back, dict) or {k: v for k, v in back.items() if k != "targets"} != flags:
        raise OutputError("output_flags_changed")
    rows = back.get("targets")
    if not isinstance(rows, list) or len(rows) != len(decision.targets) or len(rows) > MAX_TARGETS:
        raise OutputError("output_targets_changed")
    seen = set()
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"instrument", "quantity"}:
            raise OutputError("output_row_shape")
        key, text = row["instrument"], row["quantity"]
        if not isinstance(key, str) or key in seen or key not in decision.targets:
            raise OutputError("output_instrument_changed")
        seen.add(key)
        if not isinstance(text, str) or not _PLAIN.fullmatch(text):
            raise OutputError("output_quantity_not_decimal_string")
        try:
            if amount(text) != decision.targets[key]:
                raise OutputError("output_quantity_changed")
        except InputError:
            raise OutputError("output_quantity_out_of_range") from None
    return payload


def _truncate(qty: Decimal) -> Decimal:
    """Toward zero at six decimals, without padding zeros in the emitted string."""
    value = qty.quantize(QTY_STEP, rounding=ROUND_DOWN)
    return value.normalize() if value else ZERO


def _groups(state: State) -> dict:
    groups = {}
    for leg in state.legs:
        if leg.ok:
            groups.setdefault(leg.underlying, []).append(leg)
    return groups


def _is_lone(legs: list) -> bool:
    """Every leg on one side: a directional holding with no counterpart on its underlying."""
    return all(leg.qty > 0 for leg in legs) or all(leg.qty < 0 for leg in legs)


def _reduce_group(legs: list, cut: Decimal, unknown: bool):
    """(targets, equity lost, notional traded) for one underlying group, or None. Tries the
    requested cut, then smaller slices when one leg's exit would move its price too far, then
    a full close of the group."""
    tries = [cut / 2 ** i for i in range(9)]
    if cut < 1:
        tries.append(ONE)
    net = sum((leg.qty for leg in legs), ZERO)
    for share in tries:
        new = {leg.id: _truncate(leg.qty * (1 - share)) for leg in legs}
        if any(abs(new[leg.id]) >= abs(leg.qty) for leg in legs):
            continue
        after = sum(new.values(), ZERO)
        if abs(after) > abs(net) or after * net < 0 or (unknown and after != net):
            continue
        try:
            fills = [cost(new[leg.id] - leg.qty, leg.quote, k_fallback=K_MAX) for leg in legs]
        except CostError:
            continue
        if any(fill.offset_bp > MAX_REDUCE_OFFSET_BP for fill in fills):
            continue
        return new, sum((f.adverse_cost for f in fills), ZERO), sum((f.notional for f in fills), ZERO)
    return None


def _context():
    # Fresh context per call: 80 digits, default traps, nothing inherited from the caller.
    return localcontext(Context(prec=80))



# =======================================================================================
# V2-A. Ladder, survival line, recent_marks tools, hysteresis
# =======================================================================================
def drawdown_reached(equity: Decimal, peak, level_bp: int) -> bool:
    """True once drawdown is at or past level_bp. Unknown peak counts as not reached."""
    if peak is None:
        return False
    with _exact():
        return 10000 * equity <= (10000 - level_bp) * peak


def ladder_tier(equity: Decimal, peak) -> int:
    """0 green, 1 yellow (1.00%), 2 orange (1.60%), 3 red (2.15%), 4 lock (2.45%)."""
    return sum(drawdown_reached(equity, peak, level) for level in (YELLOW_BP, ORANGE_BP, RED_BP, LOCK_BP))


def keeps_margin(e_post: Decimal, peak) -> bool:
    if peak is None:
        return True
    with _exact():
        return e_post > 0 and e_post >= (LINE + LINE_MARGIN) * peak


def mark_series(state, key: str):
    """Usable recent_marks frames for one instrument, oldest first, ending with the live quote.
    None when the server sent no recent_marks or nothing usable for this instrument."""
    if state.marks is None:
        return None
    frames = state.marks.get(key)
    if not isinstance(frames, list):
        return None
    seen = {}
    for frame in frames[:25]:
        if not isinstance(frame, dict):
            continue
        stamp, observed = frame.get("as_of_ms"), frame.get("observed_ms")
        if type(stamp) is not int or type(observed) is not int or not 0 < stamp <= observed <= state.now:
            continue
        try:
            price = amount(frame.get("price"))
        except ValueError:
            continue
        if price > 0:
            seen[stamp] = float(price)
    quote = state.quotes.get(key)
    if quote is not None:
        seen[quote.as_of] = float(quote.price)
    series = sorted(seen.items())
    return series if len(series) >= 2 else None


def hourly_vol(series):
    """Realised volatility per hour from irregular frames (each return scaled by its own gap)."""
    scaled = []
    for (t0, p0), (t1, p1) in zip(series, series[1:]):
        hours = (t1 - t0) / HOUR_MS
        if hours <= 0:
            continue
        scaled.append(math.log(p1 / p0) / math.sqrt(hours))
    if len(scaled) < 2:
        return None
    mean = sum(scaled) / len(scaled)
    var = sum((x - mean) ** 2 for x in scaled) / (len(scaled) - 1)
    return math.sqrt(var) if var > 0 else None


def momentum_z(series, min_frames=16, min_span_h=20.0):
    """(z, hourly vol, span in hours): the log return over the window in units of its own
    volatility. None when frames are missing, too few, or span too short."""
    if series is None or len(series) < min_frames:
        return None
    span = (series[-1][0] - series[0][0]) / HOUR_MS
    vol = hourly_vol(series)
    if span < min_span_h or vol is None:
        return None
    return math.log(series[-1][1] / series[0][1]) / (vol * math.sqrt(span)), vol, span


def hysteresis(held: bool, value, open_at: float, hold_at: float) -> str:
    """Stateless two-threshold band. 'open' needs value >= open_at; a holding is kept while
    value >= hold_at and also while the value is unknown; below hold_at it is an 'exit'."""
    if value is None:
        return "hold" if held else "idle"
    if held:
        return "hold" if value >= hold_at else "exit"
    return "open" if value >= open_at else "idle"


def blocked(state, underlying: str) -> bool:
    """Optional cooldown supplied by an external runner: signals.blocked_until_ms[underlying].
    The hosted platform sends nothing of the kind, so there this is always False."""
    table = state.signals.get("blocked_until_ms") if isinstance(state.signals, dict) else None
    until = table.get(underlying) if isinstance(table, dict) else None
    return type(until) is int and until > state.now


def nstar_usd(edge_bp: float, quotes) -> Decimal:
    """Leg notional maximising N * (e - K * N): N* = e / (2K). e is the expected edge in bp of a
    leg after fees and base slippage on entry and exit; K is the impact slope in bp per USD,
    entry once and exit at twice today's coefficient."""
    linear, slope = ZERO, ZERO
    for quote in quotes:
        if quote.k is None or quote.s is None or quote.f is None:
            return ZERO
        linear += 2 * (quote.f + quote.s)
        slope += 3 * quote.k / D(10) ** 6
    edge = D(str(edge_bp)) - linear
    if edge <= 0:
        return ZERO
    return edge / (2 * slope) if slope > 0 else D(10) ** 12


def _bn_symbol(key: str):
    """Exact Binance contract symbol behind a binance:* ID, for table lookup only. ~HH escapes
    are decoded here and nowhere else; the ID itself is never rewritten."""
    if not key.startswith("binance:"):
        return None
    native = key[len("binance:"):]
    if "~" not in native:
        return native
    raw = bytearray()
    for part in re.findall(r"~[0-9A-F]{2}|.", native):
        raw.extend(bytes([int(part[1:], 16)]) if len(part) == 3 else part.encode("ascii", "ignore"))
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        return None


def bn_interval(quote, state, strict=False):
    """(hours, source) of a Binance perpetual's funding interval, or (None, reason).

    1. signals.bn_interval_h, keyed by instrument ID, exact symbol or underlying (external runner);
    2. the verified table above, by full contract name;
    3. only with INTERVAL_MODULO_FALLBACK (off by default): the next settlement hour itself, not a
       multiple of 4 -> 1h, a multiple of 4 but not of 8 -> 4h.
    Whatever the layer, an interval that disagrees with the quote's own next settlement (off the
    interval's clock, or more than one interval away) is refused. Anything else is unknown.
    Unknown is never read as 8h, and 8h only ever comes from 1 or 2.
    strict (or STRICT_INTERVAL_CLOCK): layer 2 also needs the next settlement to be given and to
    exclude every longer interval the venue uses.
    """
    symbol = _bn_symbol(quote.id)
    nxt = quote.raw.get("next_funding_ms")
    index = nxt // HOUR_MS if type(nxt) is int and nxt > state.now and nxt % HOUR_MS == 0 else None
    table = state.signals.get("bn_interval_h") if isinstance(state.signals, dict) else None
    if isinstance(table, dict):
        for key in (quote.id, symbol, quote.underlying):
            value = table.get(key)
            if isinstance(value, (int, Decimal)) and not isinstance(value, bool) and value in (1, 2, 4, 8):
                if index is not None and (index % int(value) or nxt - state.now > int(value) * HOUR_MS):
                    return None, "signal_conflicts_with_next_funding"
                return int(value), "signal"
    known = BN_INTERVAL_H.get(symbol)
    if known is not None:
        if index is not None and (index % known or nxt - state.now > known * HOUR_MS):
            return None, "table_conflicts_with_next_funding"
        if strict or STRICT_INTERVAL_CLOCK:
            if index is None:
                return None, "table_not_confirmed_by_next_funding"
            if any(c > known and index % c == 0 for c in INTERVAL_CANDIDATES):
                return None, "interval_ambiguous"       # the same settlement time is also on a longer interval's clock
        return known, "table"
    if INTERVAL_MODULO_FALLBACK and index is not None:
        guess = 1 if index % 4 else (4 if index % 8 else None)
        if guess is not None and nxt - state.now <= guess * HOUR_MS:
            return guess, "next_funding_modulo"
    return None, "unknown"


def funding_diff_bp_h(underlying: str, bn, hl, state):
    """Binance minus Hyperliquid funding in bp an hour, or None when it cannot be known exactly:
    signals.x1a[underlying].diff_bp_h if supplied, else both live predictions and a known interval."""
    table = state.signals.get("x1a") if isinstance(state.signals, dict) else None
    row = table.get(underlying) if isinstance(table, dict) else None
    value = row.get("diff_bp_h") if isinstance(row, dict) else None
    if isinstance(value, (int, float, Decimal)) and not isinstance(value, bool):
        return float(value)
    if bn is None or hl is None:
        return None
    bn_rate, hl_rate = predicted_funding(bn, state.now), predicted_funding(hl, state.now)
    hours = bn_interval(bn, state)[0]
    if bn_rate is None or hl_rate is None or hours is None:
        return None
    return float(bn_rate * BP) / hours - float(hl_rate * BP)


def dd_budget_share(state):
    """Total gross allowed as a share of equity under DD_BUDGET, or None when it is off or the
    peak is unknown."""
    cfg = DD_BUDGET
    if not cfg["enabled"] or state.peak is None or state.equity <= 0:
        return None
    peak = max(state.peak, state.equity)
    room = ONE - D(str(cfg["line"])) * peak / state.equity - D(str(cfg["reserve"]))
    return max(ZERO, room / D(str(cfg["stress"])))


def dd_limit_usd(e_post: Decimal, state, total_share: Decimal) -> Decimal:
    """Gross the counted book may carry once the account stands at e_post, in USD."""
    cfg = DD_BUDGET
    peak = max(state.peak, state.equity)
    room = ((ONE - D(str(cfg["reserve"]))) * e_post - D(str(cfg["line"])) * peak) / D(str(cfg["stress"]))
    return max(ZERO, min(total_share * e_post, room))


def capped_step_share(legs, step_imp_bp) -> Decimal:
    """Largest share of a holding that may be cut in one step without moving any leg more than
    step_imp_bp: each leg by its own k and price, one quantity step kept back for the rounding
    of the cut. ONE when the whole holding fits."""
    cap = D(str(step_imp_bp)) * D(10) ** 6              # k (bp per $M) x USD traded, at the cap
    share = ONE
    for leg in legs:
        k = leg.quote.k if leg.quote.k is not None else K_MAX
        if k > 0 and k * abs(leg.qty) * leg.quote.price > cap:
            room = cap / (k * leg.quote.price) - QTY_STEP
            share = min(share, max(room, ZERO) / abs(leg.qty))
    return share


NON_CRYPTO_UNDERLYING = re.compile(r"-[a-z]{2}$", re.IGNORECASE)   # u:nvda-us, u:005930-kr: listed shares, not 24/7


def is_thin(quote) -> bool:
    """The platform's own "thin" flag (on the live feed: under $50M of 24h volume, 3 bp of base
    slippage). Absent means not flagged; anything but an explicit false counts as thin."""
    return quote.raw.get("thin", False) is not False


def native_hl(underlying: str, state):
    """The native Hyperliquid perpetual on this underlying (no dex prefix), lowest ID, or None."""
    ids = sorted(k for k, q in state.quotes.items()
                 if q.kind == "perp" and q.venue == "hyperliquid" and q.underlying == underlying and k.count(":") == 1)
    return state.quotes[ids[0]] if ids else None


def bn_contracts(underlying: str, state) -> list:
    """Binance perpetuals on this underlying, best first: USDT-quoted, then the larger 24h volume,
    then the ID. KORUUSDT ($67M) must come before KORUUSDC ($0.1M), whatever the alphabet says."""
    found = [q for q in state.quotes.values() if q.kind == "perp" and q.venue == "binance" and q.underlying == underlying]
    return sorted(found, key=lambda q: (0 if (_bn_symbol(q.id) or "").endswith("USDT") else 1,
                                        -(q.volume if q.volume is not None else ZERO), q.id))


# ---------------------------------------------------------------------------------------
# X2 basket: the stateless candidate from codex2_x2_x3/candidate.py, x2(), logic unchanged.
# rows[key] = (price, volume24, k, daily_bp, basis_bp); q = this engine's current holdings.
# ---------------------------------------------------------------------------------------
def _x2_qty(n, p):
    return (n / p).quantize(QTY_STEP, rounding=ROUND_DOWN)


def _x2_rank(data, idx):
    ordered = sorted(data, key=lambda s: data[s][idx])
    out = {}
    i = 0
    while i < len(ordered):
        j = i + 1
        while j < len(ordered) and data[ordered[j]][idx] == data[ordered[i]][idx]:
            j += 1
        for key in ordered[i:j]:
            out[key] = j + i - 1
        i = j
    return out


def x2_basket(rows, q, equity, hour, gross=D("0.40"), phase=0, tails=False):
    """Target basket, q unchanged off the six-hour grid, or None when it must not be judged
    (a holding without a row, or fewer than 40 rows). None never means "close"."""
    if hour % 6 != phase:
        return q.copy()
    if not set(q) <= rows.keys() or len(rows) < 40:
        return None
    data = {s: rows[s] for s in sorted(rows, key=lambda s: (-rows[s][1], s))[:40]}
    a, b = _x2_rank(data, 3), _x2_rank(data, 4)
    keys = sorted(data, key=lambda s: (a[s] + b[s], s))
    ans = {}

    def limit(s):
        f, u = data[s][3:5]
        return equity * D(".001") / max(D(".05"), abs(f) / 200, abs(u) / 200 if tails else ZERO)

    for sg, order in ((1, keys), (-1, keys[::-1])):
        budget = equity * gross / 2
        kept = 0
        for s in order[:20]:
            if q.get(s, ZERO) * sg <= 0:
                continue
            p = data[s][0]
            ans[s] = sg * _x2_qty(limit(s), p) if abs(q[s]) * p > D("1.5") * limit(s) else q[s]
            budget -= abs(ans[s]) * p
            kept += 1
        if kept >= 10 or budget <= 0:
            continue
        for s in [s for s in order[:10] if s not in ans][:10 - kept]:
            p, v, k, f, u = data[s]
            ans[s] = sg * _x2_qty(min(budget / (10 - kept), limit(s), D(2000000) / k), p)
    return {s: x for s, x in ans.items() if x}


def x5_basket(rows, q, equity, hour, gross=D("0.35"), phase=0, shrink=True, min_usd=D(10000)):
    """VolRatio basket. rows[key] = (price, volume24, k, ratio, daily_bp or None, basis_bp) with
    ratio = Hyperliquid 24h volume / Binance 24h volume, an exact Decimal.

    The frame is x2_basket's: the 40 most liquid names, open 10 a side, keep a name while it is
    in the top 20 of its side, exact hold, 2 bp of impact on a new leg, judged on the six-hour
    grid. Only the order differs: the ratio alone, highest first. Long the highest, short the
    lowest. None means "do not judge"; it never means "close"."""
    if hour % 6 != phase:
        return q.copy()
    if not set(q) <= rows.keys() or len(rows) < 40:
        return None
    data = {s: rows[s] for s in sorted(rows, key=lambda s: (-rows[s][1], s))[:40]}
    keys = sorted(data, key=lambda s: (-data[s][3], s))
    ans = {}

    def limit(s):
        f, u = data[s][4], data[s][5]
        if not shrink:
            return equity * gross / 20
        return equity * D(".001") / max(D(".05"), abs(f) / 200 if f is not None else ZERO, abs(u) / 200)

    for sg, order in ((1, keys), (-1, keys[::-1])):
        budget = equity * gross / 2
        kept = 0
        for s in order[:20]:
            if q.get(s, ZERO) * sg <= 0:
                continue
            p = data[s][0]
            ans[s] = sg * _x2_qty(limit(s), p) if abs(q[s]) * p > D("1.5") * limit(s) else q[s]
            budget -= abs(ans[s]) * p
            kept += 1
        if kept >= 10 or budget <= 0:
            continue
        for s in [s for s in order[:10] if s not in ans][:10 - kept]:
            p, k = data[s][0], data[s][2]
            usd = min(budget / (10 - kept), limit(s), D(2000000) / k)
            if usd >= min_usd:
                ans[s] = sg * _x2_qty(usd, p)
    return {s: x for s, x in ans.items() if x}


def roof_basket(rows, q, equity, hour, gross=D("0.15"), phase=2, period=24, min_usd=D(10000)):
    """ROOF basket. rows[key] = (price, perpetual volume24, k, score). The x2 / x5 frame at equal
    weight, judged once every `period` hours: the 40 most liquid names, long the 10 highest
    scores, short the 10 lowest, a name kept while in the top 20 of its side, exact hold, 2 bp of
    impact on a new leg. None means "do not judge"; it never means "close"."""
    if hour % period != phase:
        return q.copy()
    if not set(q) <= rows.keys() or len(rows) < 40:
        return None
    data = {s: rows[s] for s in sorted(rows, key=lambda s: (-rows[s][1], s))[:40]}
    keys = sorted(data, key=lambda s: (-data[s][3], s))
    limit = equity * gross / 20
    ans = {}
    for sg, order in ((1, keys), (-1, keys[::-1])):
        budget = equity * gross / 2
        kept = 0
        for s in order[:20]:
            if q.get(s, ZERO) * sg <= 0:
                continue
            p = data[s][0]
            ans[s] = sg * _x2_qty(limit, p) if abs(q[s]) * p > D("1.5") * limit else q[s]
            budget -= abs(ans[s]) * p
            kept += 1
        if kept >= 10 or budget <= 0:
            continue
        for s in [s for s in order[:10] if s not in ans][:10 - kept]:
            p, k = data[s][0], data[s][2]
            usd = min(budget / (10 - kept), limit, D(2000000) / k)
            if usd >= min_usd:
                ans[s] = sg * _x2_qty(usd, p)
    return {s: x for s, x in ans.items() if x}


# =======================================================================================
# V2-B. Holdings as groups, engines as adapters
# =======================================================================================
class Group:
    """Every verified holding on one underlying. owner is the engine that claims it, or None."""

    __slots__ = ("underlying", "legs", "gross", "upnl", "lone", "owner", "sleeve")


class Proposal:
    """One new position an engine wants: legs maps instrument -> +1 / -1, best score first."""

    __slots__ = ("underlying", "legs", "score", "max_leg_usd", "edge_bp", "fixed_qty", "base", "min_usd")

    def __init__(self, underlying, legs, score, max_leg_usd=None, edge_bp=None, fixed_qty=None, base=None, min_usd=None):
        self.underlying, self.legs, self.score = underlying, dict(legs), float(score)
        self.max_leg_usd, self.edge_bp, self.fixed_qty = max_leg_usd, edge_bp, fixed_qty
        self.base = base      # a top-up: instrument -> signed quantity already held; the proposal adds to it
        self.min_usd = min_usd                    # smallest leg worth sending; None: the shell's MIN_LEG_USD


class Ctx:
    __slots__ = ("state", "config", "tier", "budget", "groups", "skips", "dd_cap", "dd_state", "_z", "_x2")

    def __init__(self, state, config, tier, budget=None):
        self.state, self.config, self.tier, self._z = state, config, tier, {}
        self.budget = BUDGET if budget is None else budget
        self.groups, self._x2 = [], {}            # _x2: per-engine cache of the cross-section plans
        self.skips = {}       # engine -> [(underlying, why)]: positions an engine wanted and refused itself
        self.dd_cap = dd_budget_share(state)      # share of equity, or None when DD_BUDGET is off
        self.dd_state = "off" if self.dd_cap is None else "within"    # "cut": brought under; "over": could not be

    def enabled(self, name: str) -> bool:
        return bool(self.config.get(name, {}).get("enabled"))

    def z(self, key: str, cfg: dict):
        if key not in self._z:
            self._z[key] = momentum_z(mark_series(self.state, key), cfg["min_frames"], cfg["min_span_h"])
        return self._z[key]

    def entry_ready(self, quotes) -> bool:
        """Fresh enough to open on: every leg within 15 s, legs within 3 s of each other, none close-only."""
        if any(q is None or q.close_only or self.state.now - q.as_of > ENTRY_MAX_AGE_MS for q in quotes):
            return False
        stamps = [q.as_of for q in quotes]
        return max(stamps) - min(stamps) <= ENTRY_MAX_SKEW_MS

    def perp_of(self, underlying: str, venues):
        """One direct perpetual per underlying for the directional engines: first venue in order, lowest ID."""
        for venue in venues:
            ids = sorted(k for k, q in self.state.quotes.items() if q.kind == "perp" and q.venue == venue and q.underlying == underlying)
            if ids:
                return self.state.quotes[ids[0]]
        return None


def held_groups(state) -> list:
    table = {}
    for leg in state.legs:
        if leg.ok:
            table.setdefault(leg.underlying, []).append(leg)
    out = []
    for name in sorted(table):
        group = Group()
        group.underlying, group.legs = name, table[name]
        group.gross = sum((abs(leg.qty) * leg.quote.price for leg in group.legs), ZERO)
        group.upnl = None if any(leg.upnl is None for leg in group.legs) else sum((leg.upnl for leg in group.legs), ZERO)
        group.lone = _is_lone(group.legs)
        group.owner = group.sleeve = None
        out.append(group)
    return out


class EngineAdapter:
    """What the shell asks of an engine. Engines only say WHAT they want; the shell sizes it,
    charges it, fits it into the sleeves and the ladder, and may refuse it."""

    name = ""

    def __init__(self, cfg: dict):
        self.cfg = cfg
        self.sleeve = cfg["sleeve"]

    def claims(self, group: Group, ctx: Ctx) -> bool:      # is this holding mine?
        return False

    def manage(self, group: Group, ctx: Ctx) -> str:       # "hold" or "exit"
        return "hold"

    def cut_share(self, group: Group, ctx: Ctx):           # (share of the holding to cut now, why)
        return (ONE, "engine_exit") if self.manage(group, ctx) == "exit" else (ZERO, "")

    def proposals(self, ctx: Ctx) -> list:                 # new positions wanted, any order
        return []

    def leg_cap_usd(self, proposal: Proposal, ctx: Ctx):   # engine-specific size limit per leg, or None
        return proposal.max_leg_usd


class X3Anchor(EngineAdapter):
    """Zero-basis ballast: long the IBKR proxy, short the perpetual it is mapped to, while the
    perpetual's predicted funding pays the short. The two legs share one price by construction.

    Carry is read in bp an HOUR (a Binance rate divided by its real interval; unknown interval:
    no reading, so nothing new and a holding is kept). The mapped perpetual needs min_volume_usd
    of 24h volume: a proxy on a contract nobody trades goes stale with it. allow_short_proxy
    (off) would also take the other side, long perpetual / short proxy, when funding pays longs;
    whether the platform accepts a negative proxy quantity has not been established."""

    name = "X3"

    def claims(self, group, ctx):
        kinds = {leg.quote.kind for leg in group.legs}
        if not ("ref" in kinds and "perp" in kinds and not group.lone):
            return False
        # v2.4: a pair whose proxy is SHORT belongs to X3_REV when that engine runs
        return not (ctx.enabled("X3_REV") and all(leg.qty < 0 for leg in group.legs if leg.quote.kind == "ref"))

    def _carry_bp(self, perp_quote, perp_sign, ctx):
        rate = predicted_funding(perp_quote, ctx.state.now)
        hours = bn_interval(perp_quote, ctx.state)[0] if perp_quote.venue == "binance" else 1
        if rate is None or hours is None:
            return None
        return float(-perp_sign * rate * BP) / hours          # bp an hour; a short collects a positive rate

    def manage(self, group, ctx):
        values = [self._carry_bp(leg.quote, 1 if leg.qty > 0 else -1, ctx) for leg in group.legs if leg.quote.kind == "perp"]
        value = None if any(v is None for v in values) else sum(values)
        return "exit" if hysteresis(True, value, self.cfg["open_bp"], self.cfg["hold_bp"]) == "exit" else "hold"

    def proposals(self, ctx):
        out = []
        for key in sorted(ctx.state.quotes):
            ref = ctx.state.quotes[key]
            if ref.kind != "ref":
                continue
            perp = ctx.state.quotes.get(ref.raw.get("mapped_instrument"))
            if perp is None or perp.kind != "perp" or not ctx.entry_ready((ref, perp)):
                continue
            if perp.volume is None or perp.volume < D(str(self.cfg["min_volume_usd"])):
                continue                      # the proxy is priced from this contract: it has to be one that trades
            for proxy_sign in ((1, -1) if self.cfg["allow_short_proxy"] else (1,)):
                value = self._carry_bp(perp, -proxy_sign, ctx)
                if value is None and self.cfg["open_without_prediction"] and proxy_sign == 1:
                    value = self.cfg["open_bp"]
                if hysteresis(False, value, self.cfg["open_bp"], self.cfg["hold_bp"]) == "open":
                    out.append(Proposal(ref.underlying, {ref.id: proxy_sign, perp.id: -proxy_sign}, value))
                    break
        return out


class X3Reverse(EngineAdapter):
    """Reverse proxy carry: LONG a Binance perpetual, SHORT the IBKR proxy that is priced from it,
    while the perpetual's funding is negative (longs are paid). The proxy carries the perpetual's
    own price and pays no funding, so the pair has no basis; what it earns is the funding.

    New exposure needs, all at once (refusal()):
      * a proxy (price_source "proxy") mapped to a Binance perpetual on the same underlying;
      * the perpetual at min_volume_usd of 24h volume or more;
      * a funding interval that is known (never a guess) and not contradicted: a signal, or a
        table entry the next settlement time confirms against every longer interval;
      * both quotes fresh (a proxy quote is only accepted by the parser at all while it shows
        the mapped perpetual's own price and timestamp);
      * funding, in bp an hour, of at least open_net_bp_h AFTER the round trip (fees, base
        slippage and impact on both legs, in and out) is spread over horizon_h.
    A pair is built and left in steps of at most step_imp_bp, the last step included, up to
    per_pair_cap of equity, and kept while raw funding stays at hold_bp_h or better.

    Off by default: whether a short proxy is charged a borrow fee, and whether the funding lasts,
    is being established on the external account."""

    name = "X3_REV"

    def __init__(self, cfg: dict):
        cfg = dict(cfg)
        cfg["name_cap"] = cfg["per_pair_cap"]
        cfg["max_impact_bp"] = cfg["step_imp_bp"]
        super().__init__(cfg)

    @staticmethod
    def _pair(group):
        """(perpetual leg, proxy leg) of a two-leg holding, or None."""
        if len(group.legs) != 2:
            return None
        perp = [leg for leg in group.legs if leg.quote.kind == "perp"]
        ref = [leg for leg in group.legs if leg.quote.kind == "ref"]
        if len(perp) != 1 or len(ref) != 1 or ref[0].quote.raw.get("mapped_instrument") != perp[0].id:
            return None
        return perp[0], ref[0]

    def claims(self, group, ctx):
        pair = self._pair(group)
        return pair is not None and pair[0].qty > 0 and pair[1].qty < 0

    def carry_bp_h(self, perp, ctx, held=False):
        """What a long in this perpetual is paid, bp an hour; None when it cannot be known.
        The interval is read strictly. For a pair already held an interval that cannot be read
        is taken as the longest the venue uses: the least the rate can be worth an hour."""
        rate, hours = predicted_funding(perp, ctx.state.now), bn_interval(perp, ctx.state, strict=True)[0]
        if hours is None and held:
            hours = max(INTERVAL_CANDIDATES)
        if rate is None or hours is None:
            return None
        return float(-rate * BP) / hours

    def target_leg_usd(self, quotes, ctx) -> Decimal:
        limits = [D(str(self.cfg["per_pair_cap"])) * ctx.state.equity / 2]
        k = max(q.k for q in quotes)
        if k > 0:
            limits.append(D(str(self.cfg["tot_imp_bp"])) * D(10) ** 6 / k)
        return min(limits)

    def round_trip_bp(self, perp, ref, ctx) -> float:
        """Cost of getting into and out of one unit of the pair, bp of a leg: fee and base slippage
        on both legs both ways, plus the impact of a full leg capped at one step, four times."""
        k = max(perp.k, ref.k)
        impact = min(D(str(self.cfg["step_imp_bp"])), k * self.target_leg_usd((perp, ref), ctx) / D(10) ** 6)
        return float(2 * (perp.f + ref.f + perp.s + ref.s) + 4 * impact)

    def refusal(self, perp, ref, ctx) -> str:
        if perp.venue != "binance" or ref.raw.get("price_source") != "proxy" or ref.underlying != perp.underlying:
            return "not_a_binance_proxy_pair"
        if perp.volume is None or perp.volume < D(str(self.cfg["min_volume_usd"])):
            return "low_volume"
        if bn_interval(perp, ctx.state, strict=True)[0] is None:
            return "interval_unknown"
        if perp.k is None or ref.k is None or perp.s is None or ref.s is None or perp.f is None or ref.f is None:
            return "missing_cost_field"
        if not ctx.entry_ready((perp, ref)):
            return "quotes_not_ready"
        return ""

    def manage(self, group, ctx):
        pair = self._pair(group)
        if pair is None:
            return "hold"
        value = self.carry_bp_h(pair[0].quote, ctx, held=True)
        return "exit" if hysteresis(True, value, self.cfg["hold_bp_h"], self.cfg["hold_bp_h"]) == "exit" else "hold"

    def cut_share(self, group, ctx):
        if self.manage(group, ctx) != "exit":
            return ZERO, ""
        if not self.cfg["gradual_exit"] or ctx.tier >= 3:
            return ONE, "engine_exit"
        share = capped_step_share(group.legs, self.cfg["step_imp_bp"])
        return (ONE, "engine_exit") if share >= 1 else (share, "engine_exit_step")

    def proposals(self, ctx):
        cfg, state, out = self.cfg, ctx.state, []
        mine = {g.underlying: g for g in ctx.groups if g.owner == self.name}
        skips = ctx.skips.setdefault(self.name, [])
        for key in sorted(state.quotes):
            ref = state.quotes[key]
            if ref.kind != "ref":
                continue
            perp = state.quotes.get(ref.raw.get("mapped_instrument"))
            if perp is None or perp.kind != "perp" or perp.venue != "binance":
                continue
            carry = self.carry_bp_h(perp, ctx)
            usable = perp.k is not None and ref.k is not None and perp.s is not None and ref.s is not None and perp.f is not None and ref.f is not None
            if carry is None or not usable:
                if carry is None and predicted_funding(perp, state.now) is not None and predicted_funding(perp, state.now) < 0:
                    # it pays longs, but per how many hours is not known: the reason says which way it is unknown
                    skips.append((ref.underlying, "interval_unknown:" + bn_interval(perp, state, strict=True)[1]))
                continue
            net = carry - self.round_trip_bp(perp, ref, ctx) / cfg["horizon_h"]
            if net < cfg["open_net_bp_h"]:
                continue
            why = self.refusal(perp, ref, ctx)
            if why:
                skips.append((ref.underlying, why))
                continue
            group, base = mine.get(ref.underlying), None
            if group is not None:
                pair = self._pair(group)
                if pair is None or (pair[0].id, pair[1].id) != (perp.id, ref.id) or pair[0].qty != -pair[1].qty:
                    continue                            # not this pair, or not balanced: left exactly as it is
                base = {perp.id: pair[0].qty, ref.id: pair[1].qty}
                if abs(pair[0].qty) * perp.price >= D(str(cfg["hold_frac"])) * self.target_leg_usd((perp, ref), ctx):
                    continue
            out.append(Proposal(ref.underlying, {perp.id: 1, ref.id: -1}, net, base=base))
        return out

    def leg_cap_usd(self, proposal, ctx):
        quotes = [ctx.state.quotes[k] for k in proposal.legs]
        held = max((abs(q) * ctx.state.quotes[k].price for k, q in (proposal.base or {}).items()), default=ZERO)
        limits = [self.target_leg_usd(quotes, ctx) - held]
        k = max(q.k for q in quotes)
        if k > 0:
            limits.append(D(str(self.cfg["step_imp_bp"])) * D(10) ** 6 / k)
        return min(limits)


class X1ADislocation(EngineAdapter):
    """Market-neutral pair across Binance and Hyperliquid when their funding has come apart.

    Edge, in bp an hour, comes from signals.x1a[underlying].diff_bp_h when an external runner
    supplies a smoothed BN-minus-HL differential. Otherwise it is read from the two live
    predictions with the Binance rate divided by its real interval (bn_interval). For a pair
    already HELD whose interval has become unknown the conservative reading applies (a Binance
    rate that helps is spread over unknown_benefit_h, one that hurts is charged in full every
    hour); nothing NEW is ever opened or added on an unknown interval.

    New exposure goes only where refusal() finds nothing to object to, and it is built in hourly
    steps: see proposals() and leg_cap_usd(). Leaving below the red level uses the same step.
    """

    name = "X1A"

    def __init__(self, cfg: dict):
        cfg = dict(cfg)
        cfg["name_cap"] = cfg["per_pair_cap"]          # the shell's generic names for the same two limits
        cfg["max_impact_bp"] = cfg["step_imp_bp"]
        super().__init__(cfg)

    def _pair(self, underlying, ctx):
        """(Binance contract, native Hyperliquid perpetual) X1A would trade on this underlying."""
        found = bn_contracts(underlying, ctx.state)
        return (found[0] if found else None), native_hl(underlying, ctx.state)

    def structural(self, underlying, bn, hl) -> str:
        """Why this pair is outside X1A's universe whatever the signal, or ''."""
        if hl.id.count(":") != 1:
            return "hl_dex_perp"                       # xyz:, io:, para: and every other HIP-3 dex
        if NON_CRYPTO_UNDERLYING.search(underlying):
            return "non_crypto_underlying"
        floor = D(str(self.cfg["min_volume_usd"]))
        for quote in (bn, hl):
            if not self.cfg["allow_thin"] and is_thin(quote):
                return "thin"
            if quote.volume is None or quote.volume < floor:
                return "low_volume"
        return ""

    def refusal(self, underlying, bn, hl, ctx) -> str:
        """Why no new exposure may go on this pair right now, or ''. Holdings are not judged by this."""
        why = self.structural(underlying, bn, hl)
        if why:
            return why
        if bn_interval(bn, ctx.state)[0] is None:
            return "interval_unknown"                  # unknown or conflicting: never opened on a guess
        if abs(bn.price - hl.price) * 2 * BP > D(str(self.cfg["max_entry_basis_bp"])) * (bn.price + hl.price):
            return "basis_too_wide"
        if not ctx.entry_ready((bn, hl)):
            return "quotes_not_ready"
        return ""

    def edge_bp_h(self, underlying, bn, hl, side, ctx):
        """Edge of holding side * (long BN, short HL); None when it cannot be known."""
        table = ctx.state.signals.get("x1a") if isinstance(ctx.state.signals, dict) else None
        row = table.get(underlying) if isinstance(table, dict) else None
        if isinstance(row, dict) and isinstance(row.get("diff_bp_h"), (int, float, Decimal)) and not isinstance(row.get("diff_bp_h"), bool):
            return -side * float(row["diff_bp_h"])
        bn_rate, hl_rate = predicted_funding(bn, ctx.state.now), predicted_funding(hl, ctx.state.now)
        if bn_rate is None or hl_rate is None:
            return None
        bn_bp, hl_bp = float(bn_rate * BP), float(hl_rate * BP)
        bn_leg = -side * bn_bp                              # what the BN leg earns per settlement
        hours = bn_interval(bn, ctx.state)[0]
        if hours is not None:
            bn_leg /= hours
        elif bn_leg > 0:
            bn_leg /= self.cfg["unknown_benefit_h"]
        return bn_leg + side * hl_bp

    def claims(self, group, ctx):
        venues = {leg.quote.venue for leg in group.legs}
        return not group.lone and all(leg.quote.kind == "perp" for leg in group.legs) and len(venues) >= 2

    def _held_pair(self, group):
        by_venue = {leg.quote.venue: leg for leg in group.legs}
        if len(group.legs) != 2 or set(by_venue) != {"binance", "hyperliquid"}:
            return None
        return by_venue["binance"], by_venue["hyperliquid"]

    def manage(self, group, ctx):
        pair = self._held_pair(group)
        if pair is None:
            return "hold"
        side = 1 if pair[0].qty > 0 else -1
        value = self.edge_bp_h(group.underlying, pair[0].quote, pair[1].quote, side, ctx)
        return "exit" if hysteresis(True, value, self.cfg["open_bp_h"], self.cfg["hold_bp_h"]) == "exit" else "hold"

    def cut_share(self, group, ctx):
        """A faded pair leaves one capped step an hour; from the red level on it leaves at once."""
        cfg, pair = self.cfg, self._held_pair(group)
        why = "engine_exit" if self.manage(group, ctx) == "exit" else ""
        if not why and cfg["exit_ineligible"] and pair is not None and self.structural(group.underlying, pair[0].quote, pair[1].quote):
            why = "x1a_ineligible"
        if not why:
            return ZERO, ""
        if not cfg["gradual_exit"] or ctx.tier >= 3 or pair is None:
            return ONE, why
        # No leg may be moved more than step_imp_bp by one step, the last step included. There is
        # no minimum on the way out: what is left after a step simply leaves on a later call.
        share = capped_step_share(group.legs, cfg["step_imp_bp"])
        if share >= 1:
            return ONE, why                             # the whole pair fits inside the cap
        return share, why + "_step"

    def target_leg_usd(self, quotes, ctx) -> Decimal:
        """What one leg of a full pair is built up to: half the pair cap, no more than tot_imp_bp
        of impact at today's k, no more than a stop_frac basis move may cost of the loss budget."""
        cfg, equity = self.cfg, ctx.state.equity
        k_thin = max(q.k for q in quotes)
        limits = [D(str(cfg["per_pair_cap"])) * equity / 2, equity * D(str(cfg["loss_budget"])) / D(str(cfg["stop_frac"]))]
        if k_thin > 0:
            limits.append(D(str(cfg["tot_imp_bp"])) * D(10) ** 6 / k_thin)
        return min(limits)

    def proposals(self, ctx):
        cfg, state, out = self.cfg, ctx.state, []
        mine = {g.underlying: g for g in ctx.groups if g.owner == self.name}
        skips = ctx.skips.setdefault(self.name, [])
        for underlying in sorted({q.underlying for q in state.quotes.values() if q.kind == "perp" and q.venue == "binance"}):
            bn, hl = self._pair(underlying, ctx)
            if bn is None:
                continue
            # a name with only a dex perpetual on Hyperliquid is still read, so that the refusal is on record
            ref = hl if hl is not None else ctx.perp_of(underlying, ("hyperliquid",))
            if ref is None:
                continue
            group, base = mine.get(underlying), None
            if group is not None:
                pair = self._held_pair(group)
                if pair is None or (pair[0].id, pair[1].id) != (bn.id, ref.id) or pair[0].qty != -pair[1].qty:
                    continue                            # not the pair X1A would build today: left exactly as it is
                sides = (1 if pair[0].qty > 0 else -1,)
                base = {pair[0].id: pair[0].qty, pair[1].id: pair[1].qty}
            else:
                sides = (1, -1)
            edge, side = max(((self.edge_bp_h(underlying, bn, ref, side, ctx), side) for side in sides),
                             key=lambda x: (x[0] is not None, x[0] or 0.0))
            if hysteresis(False, edge, cfg["open_bp_h"], cfg["hold_bp_h"]) != "open":
                continue
            why = self.refusal(underlying, bn, ref, ctx)
            if why:
                skips.append((underlying, why))
                continue
            if bn.k is None or ref.k is None:
                skips.append((underlying, "missing_cost_field"))
                continue
            if base is not None:
                leg_usd = abs(base[bn.id]) * max(bn.price, ref.price)
                if leg_usd >= D(str(cfg["hold_frac"])) * self.target_leg_usd((bn, ref), ctx):
                    continue                            # close enough to target: exact hold, no drift trades
            out.append(Proposal(underlying, {bn.id: side, ref.id: -side}, edge, edge_bp=edge * cfg["horizon_h"], base=base))
        return out

    def leg_cap_usd(self, proposal, ctx):
        """One step of one leg: what is left to the target, step_imp_bp of impact on the thinner
        leg, and N* (a step never spends more than half its own net edge on impact)."""
        quotes = [ctx.state.quotes[k] for k in proposal.legs]
        held = max((abs(q) * ctx.state.quotes[k].price for k, q in (proposal.base or {}).items()), default=ZERO)
        limits = [self.target_leg_usd(quotes, ctx) - held, nstar_usd(proposal.edge_bp, quotes)]
        k_thin = max(q.k for q in quotes)
        if k_thin > 0:
            limits.append(D(str(self.cfg["step_imp_bp"])) * D(10) ** 6 / k_thin)
        return min(limits)


class X4Trend(EngineAdapter):
    """Light, volatility-targeted trend on single perpetuals, from recent_marks only.
    With no recent_marks it proposes nothing and leaves what it holds alone."""

    name = "X4"

    def _value(self, quote, sign, ctx):
        z = ctx.z(quote.id, self.cfg)
        return None if z is None else sign * z[0]

    def claims(self, group, ctx):
        if not (group.lone and len(group.legs) == 1 and group.legs[0].quote.kind == "perp"):
            return False
        if not ctx.enabled("X2"):
            return True
        leg = group.legs[0]
        value = self._value(leg.quote, 1 if leg.qty > 0 else -1, ctx)
        return value is not None and value >= self.cfg["z_hold"]

    def manage(self, group, ctx):
        leg = group.legs[0]
        value = self._value(leg.quote, 1 if leg.qty > 0 else -1, ctx)
        return "exit" if hysteresis(True, value, self.cfg["z_open"], self.cfg["z_hold"]) == "exit" else "hold"

    def proposals(self, ctx):
        out = []
        for underlying in sorted({q.underlying for q in ctx.state.quotes.values() if q.kind == "perp"}):
            quote = ctx.perp_of(underlying, self.cfg["venues"])
            z = ctx.z(quote.id, self.cfg) if quote is not None else None
            if z is None or not ctx.entry_ready((quote,)):
                continue
            if hysteresis(False, abs(z[0]), self.cfg["z_open"], self.cfg["z_hold"]) == "open":
                daily = z[1] * math.sqrt(24.0)
                equity = float(ctx.state.equity)
                size = min(equity * self.cfg["risk_bp"] / 1e4 / daily, equity * self.cfg["loss_budget"] / (self.cfg["stop_vols"] * daily))
                out.append(Proposal(underlying, {quote.id: 1 if z[0] > 0 else -1}, abs(z[0]), max_leg_usd=D(str(size))))
        return out


class X2CrossSection(EngineAdapter):
    """Binance-only cross-section from the Codex-2 candidate (x2_basket), pool rule "A":
    Binance USDT perpetuals that have a native Hyperliquid perpetual on the same underlying, one
    pair per underlying, the 40 most liquid by Binance 24h volume; ranked half on predicted daily
    funding and half on cross-venue basis; long the lowest 10, short the highest 10, keep a name
    while it is in the top 20 of its side, judge only at 00/06/12/18 UTC, and never resize a
    holding unless it is 1.5 times over its signal limit. A missing Hyperliquid leg is never
    replaced by an oracle or index price; with fewer than 40 names nothing is judged.

    Kept out of the pool: any underlying X1A holds, and any whose funding differential is at or
    past exclude_diff_bp_h. Those are X1A's to trade; an X2 leg already on such a name is closed.
    """

    name = "X2"
    tag = "x2"                                # prefix of this engine's cut reasons

    def basket(self, rows, mine, equity, hour):
        cfg = self.cfg
        return x2_basket(rows, mine, equity, hour, D(str(cfg["budget"])), cfg["phase"], cfg["tails"])

    def rows(self, ctx):
        """(rows by Binance instrument, underlyings kept out for X1A, this engine's holdings,
        the Hyperliquid reference quote behind each row)."""
        state, cfg = ctx.state, self.cfg
        held = {g.legs[0].id: g.legs[0].qty for g in ctx.groups if g.owner == self.name}
        x1a_names = {g.underlying for g in ctx.groups if g.owner == "X1A"}
        chosen, excluded = {}, set()
        for key in sorted(state.quotes):
            quote = state.quotes[key]
            if quote.kind != "perp" or quote.venue != "binance":
                continue
            # the differential is read against the leg X1A itself would pair this contract with
            hl = native_hl(quote.underlying, state)
            diff = funding_diff_bp_h(quote.underlying, quote, hl, state)
            if quote.underlying in x1a_names or (diff is not None and abs(diff) >= cfg["exclude_diff_bp_h"]):
                excluded.add(quote.underlying)
                continue
            symbol = _bn_symbol(key)
            if symbol is None or not symbol.endswith("USDT") or hl is None:
                continue                      # USDT contracts with a native two-venue quote only
            if not cfg["allow_thin"] and is_thin(quote):
                continue                      # optional: keep to legs the platform does not flag thin
            rate, hours = predicted_funding(quote, state.now), bn_interval(quote, state)[0]
            if rate is None or hours is None or quote.volume is None or quote.volume <= 0 or quote.k is None or quote.k <= 0:
                continue                      # unknown interval or prediction: skipped, never guessed
            basis = 20000 * (quote.price - hl.price) / (quote.price + hl.price)
            if abs(basis) > D(str(cfg["basis_max_bp"])):
                continue                      # not the same unit on the two venues, or a broken quote
            row = (quote.price, quote.volume, quote.k, D(240000) * rate / hours, basis)
            best = chosen.get(quote.underlying)
            rank = (key in held, quote.volume)
            if best is None or rank > best[0]:
                chosen[quote.underlying] = (rank, key, row, hl)
        return ({key: row for _, key, row, _ in chosen.values()}, excluded, held,
                {key: hl for _, key, _, hl in chosen.values()})

    def _plan(self, ctx):
        if self.name not in ctx._x2:
            state, cfg = ctx.state, self.cfg
            rows, excluded, held, partner = self.rows(ctx)
            mine = {k: v for k, v in held.items() if state.quotes[k].underlying not in excluded}
            hour = state.now // HOUR_MS
            if cfg["cold_start"] and not held:
                hour = cfg["phase"]           # nothing on at all: judge now; with one leg on, the six-hour grid rules again
            ctx._x2[self.name] = (self.basket(rows, mine, state.equity, hour), excluded, held, partner)
        return ctx._x2[self.name]

    def claims(self, group, ctx):
        """X5, ROOF and X2 all hold lone Binance perpetuals and nothing in the snapshot tells their
        legs apart. Asked in that order, each takes the legs inside its own keep band; the last
        one that is switched on takes whatever is left."""
        leg = group.legs[0]
        if not (group.lone and len(group.legs) == 1 and leg.quote.kind == "perp" and leg.quote.venue == "binance"):
            return False
        later = SINGLE_LEG_ENGINES[SINGLE_LEG_ENGINES.index(self.name) + 1:]
        if not any(ctx.enabled(name) for name in later):
            return True
        longs, shorts = self.band(ctx)
        return leg.id in (longs if leg.qty > 0 else shorts)

    def band(self, ctx):
        """(long keep band, short keep band) of this engine's own ranking. X2 is last in the
        chain and is never asked."""
        return set(), set()

    def cut_share(self, group, ctx):
        basket, excluded, _, _ = self._plan(ctx)
        leg = group.legs[0]
        if group.underlying in excluded:
            return ONE, self.tag + "_excluded_for_x1a"
        if basket is None:
            return ZERO, ""
        new = basket.get(leg.id, ZERO)
        if new == leg.qty:
            return ZERO, ""
        if not new or (new > 0) != (leg.qty > 0):
            return ONE, self.tag + "_rank_exit"
        return (ONE - abs(new) / abs(leg.qty), self.tag + "_resize") if abs(new) < abs(leg.qty) else (ZERO, "")

    def proposals(self, ctx):
        basket, _, held, partner = self._plan(ctx)
        if basket is None:
            return []
        out, seen = [], {1: 0, -1: 0}
        for key, qty in basket.items():           # insertion order is the candidate's own rank order
            if key in held:
                continue
            side = 1 if qty > 0 else -1
            quote = ctx.state.quotes[key]
            if ctx.entry_ready((quote, partner[key])):       # both prices behind the rank are fresh and in step
                out.append(Proposal(quote.underlying, {key: side}, -seen[side], fixed_qty=abs(qty)))
            seen[side] += 1
        return out


class X5VolRatio(X2CrossSection):
    """Where a coin trades: Hyperliquid 24h volume over Binance 24h volume, an exact Decimal ratio.
    Long on Binance the 10 names with the highest ratio, short the 10 with the lowest; everything
    else is X2's frame (x5_basket). Only the two volumes are read: no funding interval is needed,
    and a missing funding prediction costs nothing but the size shrink on that name.

    The pool is X2's rule A without the funding requirement: Binance USDT perpetuals on a crypto
    underlying with a native Hyperliquid perpetual, one pair per underlying, names X1A holds or
    would trade kept out.

    Run instead of X2, it owns every lone Binance perpetual. Run next to X2, the two cannot be
    told apart by anything in the snapshot, so a leg is X5's while it sits in X5's keep band
    (top 20 of its side) and X2's otherwise.
    """

    name = "X5"
    tag = "x5"

    def basket(self, rows, mine, equity, hour):
        cfg = self.cfg
        return x5_basket(rows, mine, equity, hour, D(str(cfg["budget"])), cfg["phase"], cfg["shrink"], D(str(cfg["min_leg_usd"])))

    def rows(self, ctx):
        state, cfg = ctx.state, self.cfg
        held = {g.legs[0].id: g.legs[0].qty for g in ctx.groups if g.owner == self.name}
        x1a_names = {g.underlying for g in ctx.groups if g.owner == "X1A"}
        floor = D(str(cfg["min_volume_usd"]))
        chosen, excluded = {}, set()
        for key in sorted(state.quotes):
            quote = state.quotes[key]
            if quote.kind != "perp" or quote.venue != "binance":
                continue
            hl = native_hl(quote.underlying, state)
            diff = funding_diff_bp_h(quote.underlying, quote, hl, state)
            if quote.underlying in x1a_names or (diff is not None and abs(diff) >= cfg["exclude_diff_bp_h"]):
                excluded.add(quote.underlying)
                continue
            symbol = _bn_symbol(key)
            if symbol is None or not symbol.endswith("USDT") or hl is None or NON_CRYPTO_UNDERLYING.search(quote.underlying):
                continue
            if not cfg["allow_thin"] and is_thin(quote):
                continue
            if quote.volume is None or quote.volume <= 0 or quote.volume < floor or quote.k is None or quote.k <= 0:
                continue
            if hl.volume is None or hl.volume < 0:
                continue                      # the ratio needs both volumes; a missing one is not a zero
            basis = 20000 * (quote.price - hl.price) / (quote.price + hl.price)
            if abs(basis) > D(str(cfg["basis_max_bp"])):
                continue
            rate, hours = predicted_funding(quote, state.now), bn_interval(quote, state)[0]
            daily = D(240000) * rate / hours if rate is not None and hours is not None else None
            row = (quote.price, quote.volume, quote.k, hl.volume / quote.volume, daily, basis)
            best = chosen.get(quote.underlying)
            rank = (key in held, quote.volume)
            if best is None or rank > best[0]:
                chosen[quote.underlying] = (rank, key, row, hl)
        return ({key: row for _, key, row, _ in chosen.values()}, excluded, held,
                {key: hl for _, key, _, hl in chosen.values()})

    def band(self, ctx):
        """(long keep band, short keep band) by ratio alone, whatever is held. Used only to share
        lone Binance legs with X2; it is asked while holdings are still being classified."""
        if "X5:band" not in ctx._x2:
            rows = self.rows(ctx)[0]
            pool = sorted(rows, key=lambda s: (-rows[s][1], s))[:40]
            order = sorted(pool, key=lambda s: (-rows[s][3], s))
            ctx._x2["X5:band"] = (set(order[:20]), set(order[::-1][:20])) if len(rows) >= 40 else (set(), set())
        return ctx._x2["X5:band"]



ROOF_RISK_TABLE_ASOF = '2026-12-28'
ROOF_RISK_TABLE = {
    '0GUSDT': ('-3.1498', '1.1194'), '1000CHEEMSUSDT': ('-3.3281', '1.0280'), '1000SATSUSDT': ('-3.7863', '0.6578'), '1INCHUSDT': ('-3.7634', '0.6210'), '1MBABYDOGEUSDT': ('-3.6688', '0.7109'), '2ZUSDT': ('-3.5520', '0.3504'),
    'AAVEUSDT': ('-3.6898', '0.4600'), 'ACEUSDT': ('-3.8445', '0.6620'), 'ACHUSDT': ('-2.9793', '0.8202'), 'ACTUSDT': ('-3.6906', '0.1198'), 'ADAUSDT': ('-3.5831', '0.6893'), 'AEROUSDT': ('-3.0328', '1.2018'),
    'AIGENSYNUSDT': ('-3.8454', '0.4003'), 'AIXBTUSDT': ('-3.4566', '0.4795'), 'ALGOUSDT': ('-2.8915', '1.0140'), 'ALLOUSDT': ('-3.0684', '0.2672'), 'ALTUSDT': ('-3.6749', '0.6151'), 'ANIMEUSDT': ('-3.6835', '0.6482'),
    'APEUSDT': ('-3.4022', '0.7653'), 'API3USDT': ('-3.6266', '0.6139'), 'APTUSDT': ('-3.4551', '0.6510'), 'ARBUSDT': ('-3.4562', '0.6533'), 'ARKMUSDT': ('-3.3691', '0.9827'), 'ARUSDT': ('-3.2815', '0.9486'),
    'ASTERUSDT': ('-3.9229', '0.3506'), 'ATOMUSDT': ('-3.5318', '0.9066'), 'ATUSDT': ('-2.2372', '0.4842'), 'AVAXUSDT': ('-3.7397', '0.5136'), 'AVNTUSDT': ('-3.2920', '0.8175'), 'AXSUSDT': ('-3.6231', '0.6811'),
    'BABYUSDT': ('-3.0915', '1.2467'), 'BANANAS31USDT': ('-3.4468', '0.6448'), 'BANANAUSDT': ('-3.3595', '0.5821'), 'BANKUSDT': ('-2.1208', '1.0810'), 'BARDUSDT': ('-2.6710', '0.7640'), 'BBUSDT': ('-3.1629', '0.4339'),
    'BCHUSDT': ('-3.8845', '0.6487'), 'BEAMXUSDT': ('-3.6604', '0.0396'), 'BERAUSDT': ('-3.4258', '0.9594'), 'BIGTIMEUSDT': ('-2.9177', '-0.1090'), 'BIOUSDT': ('-2.9786', '0.9500'), 'BLURUSDT': ('-3.5518', '0.8371'),
    'BMTUSDT': ('-2.8971', '1.5185'), 'BNBUSDT': ('-4.0455', '0.6153'), 'BOMEUSDT': ('-3.4865', '0.6235'), 'BROCCOLI714USDT': ('-3.1330', '1.1978'), 'BTCUSDT': ('-3.5947', '1.0000'), 'CAKEUSDT': ('-4.1238', '0.5048'),
    'CATIUSDT': ('-2.4432', '1.8104'), 'CELOUSDT': ('-3.3147', '0.7665'), 'CETUSUSDT': ('-3.7154', '0.7121'), 'CFGUSDT': ('-2.6755', '-0.4815'), 'CFXUSDT': ('-3.0542', '-0.0067'), 'CGPTUSDT': ('-3.4145', '0.6379'),
    'CHIPUSDT': ('-3.0257', '1.2397'), 'CHZUSDT': ('-3.7969', '0.4099'), 'CKBUSDT': ('-3.0928', '0.9262'), 'COMPUSDT': ('-3.7732', '0.5379'), 'COTIUSDT': ('-3.3047', '0.9622'), 'COWUSDT': ('-3.2203', '0.9698'),
    'CRVUSDT': ('-3.4515', '0.6810'), 'CUSDT': ('-3.1217', '0.1688'), 'CVXUSDT': ('-3.5157', '0.7424'), 'DASHUSDT': ('-3.4279', '1.0695'), 'DOGEUSDT': ('-3.3936', '1.0619'), 'DOGSUSDT': ('-3.4673', '0.6183'),
    'DOTUSDT': ('-3.5730', '0.5835'), 'DYDXUSDT': ('-3.5699', '0.8588'), 'DYMUSDT': ('-3.1280', '0.2663'), 'EDENUSDT': ('-1.6643', '3.4423'), 'EGLDUSDT': ('-2.3827', '0.8489'), 'EIGENUSDT': ('-2.9503', '0.6193'),
    'ENAUSDT': ('-2.9395', '0.7723'), 'ENSOUSDT': ('-3.6072', '0.3098'), 'ENSUSDT': ('-3.6875', '0.6614'), 'ERAUSDT': ('-3.4998', '0.1415'), 'ESPUSDT': ('-3.3060', '0.9279'), 'ETCUSDT': ('-3.5778', '0.7842'),
    'ETHFIUSDT': ('-3.4203', '0.4132'), 'ETHUSDT': ('-3.6107', '0.7620'), 'EULUSDT': ('-3.3991', '0.8417'), 'FETUSDT': ('-3.0744', '0.8668'), 'FFUSDT': ('-2.4551', '0.7364'), 'FILUSDT': ('-3.2615', '0.3995'),
    'FLUXUSDT': ('-3.6471', '0.8225'), 'FOGOUSDT': ('-2.6887', '0.1654'), 'FORMUSDT': ('-2.9012', '0.8547'), 'GALAUSDT': ('-2.5685', '0.5185'), 'GASUSDT': ('-3.6991', '0.4800'), 'GENIUSUSDT': ('-2.6881', '0.7815'),
    'GIGGLEUSDT': ('-3.3848', '0.7797'), 'GMTUSDT': ('-3.7672', '0.5610'), 'GMXUSDT': ('-3.5641', '0.6212'), 'GPSUSDT': ('-3.2251', '0.8507'), 'GRAMUSDT': ('-3.5243', '0.7647'), 'GRTUSDT': ('-3.6437', '0.5967'),
    'GUNUSDT': ('-3.6410', '0.5090'), 'HAEDALUSDT': ('-3.5703', '0.6512'), 'HBARUSDT': ('-3.5407', '0.8528'), 'HEMIUSDT': ('-3.2288', '0.8966'), 'HMSTRUSDT': ('-3.6208', '0.7520'), 'HOLOUSDT': ('-3.4066', '0.5384'),
    'HOMEUSDT': ('-1.1614', '-3.1770'), 'HYPERUSDT': ('-3.6745', '0.4602'), 'HYPEUSDT': ('-3.6990', '0.5002'), 'ICPUSDT': ('-3.3432', '0.7770'), 'IMXUSDT': ('-3.3011', '0.2927'), 'INITUSDT': ('-1.8326', '1.7924'),
    'INJUSDT': ('-3.6481', '0.5845'), 'IOTAUSDT': ('-3.5534', '0.5378'), 'IOUSDT': ('-3.3799', '0.9130'), 'JTOUSDT': ('-3.0640', '1.0069'), 'JUPUSDT': ('-3.4151', '1.0469'), 'KAIAUSDT': ('-3.4474', '0.3651'),
    'KAITOUSDT': ('-3.3809', '0.9077'), 'KATUSDT': ('-2.7092', '-1.1328'), 'KERNELUSDT': ('-3.3687', '0.3342'), 'KITEUSDT': ('-3.1092', '0.8685'), 'KMNOUSDT': ('-3.3461', '0.1892'), 'LAYERUSDT': ('-3.5401', '0.8272'),
    'LDOUSDT': ('-3.1884', '0.5608'), 'LINEAUSDT': ('-3.4988', '0.5539'), 'LINKUSDT': ('-3.6190', '0.5764'), 'LISTAUSDT': ('-2.3329', '0.1697'), 'LTCUSDT': ('-3.7143', '0.4351'), 'MANTAUSDT': ('-3.3837', '0.2681'),
    'MANTRAUSDT': ('-2.9458', '0.4453'), 'MARSCOINUSDT': ('-2.9480', '1.0128'), 'MEGAUSDT': ('-3.6381', '0.2775'), 'MEMEUSDT': ('-2.8358', '0.7323'), 'METUSDT': ('-3.0548', '1.2222'), 'MEUSDT': ('-3.0830', '0.5032'),
    'MINAUSDT': ('-3.3191', '1.1565'), 'MIRAUSDT': ('-2.6914', '2.1300'), 'MMTUSDT': ('-2.3876', '1.4480'), 'MONUSDT': ('-2.7671', '1.2545'), 'MORPHOUSDT': ('-3.0554', '0.4172'), 'MOVEUSDT': ('-2.4911', '0.0275'),
    'MUBARAKUSDT': ('-3.2898', '0.8449'), 'NEARUSDT': ('-3.4893', '0.6676'), 'NEIROUSDT': ('-3.5852', '0.7400'), 'NEOUSDT': ('-3.5545', '0.7614'), 'NEWTUSDT': ('-3.6612', '0.4708'), 'NIGHTUSDT': ('-3.0640', '0.4343'),
    'NILUSDT': ('-3.4425', '0.9847'), 'NOMUSDT': ('-3.3802', '0.7386'), 'NOTUSDT': ('-2.3524', '0.3294'), 'NXPCUSDT': ('-3.7485', '0.3983'), 'ONDOUSDT': ('-2.5858', '1.6705'), 'ONTUSDT': ('-3.5870', '0.4907'),
    'OPENUSDT': ('-3.0551', '0.6203'), 'OPGUSDT': ('-3.0300', '0.8939'), 'OPNUSDT': ('-3.6589', '0.5049'), 'OPUSDT': ('-3.2855', '0.7332'), 'ORCAUSDT': ('-3.4641', '0.4294'), 'ORDIUSDT': ('-3.3468', '0.7909'),
    'PARTIUSDT': ('-3.1440', '0.2979'), 'PENDLEUSDT': ('-3.1168', '1.0302'), 'PENGUUSDT': ('-3.5601', '0.5756'), 'PEOPLEUSDT': ('-3.6891', '0.6049'), 'PHAUSDT': ('-3.3895', '0.2844'), 'PIXELUSDT': ('-3.4371', '0.8539'),
    'PLUMEUSDT': ('-3.0413', '0.9113'), 'POLUSDT': ('-3.9577', '0.5103'), 'POLYXUSDT': ('-3.6722', '0.4830'), 'PREDICTUSDT': ('-3.3581', '-0.0736'), 'PROVEUSDT': ('-3.1412', '0.5975'), 'PUMPUSDT': ('-2.9430', '0.9591'),
    'PYTHUSDT': ('-3.3356', '0.8446'), 'RAREUSDT': ('-3.2391', '-0.0006'), 'REDUSDT': ('-3.4598', '0.2694'), 'RENDERUSDT': ('-3.4924', '0.8189'), 'RESOLVUSDT': ('-2.2448', '-0.8741'), 'REUSDT': ('-3.3460', '0.4364'),
    'REZUSDT': ('-3.6325', '0.7007'), 'ROBOUSDT': ('-3.4299', '0.5885'), 'ROSEUSDT': ('-3.4312', '0.9421'), 'RSRUSDT': ('-3.6226', '0.5899'), 'RUNEUSDT': ('-3.6051', '0.8588'), 'SAGAUSDT': ('-3.3924', '0.2177'),
    'SAHARAUSDT': ('-3.4252', '0.3640'), 'SANDUSDT': ('-3.4981', '0.7577'), 'SAPIENUSDT': ('-2.6609', '0.5240'), 'SEIUSDT': ('-3.5865', '0.8179'), 'SENTUSDT': ('-2.8078', '0.6789'), 'SHELLUSDT': ('-2.8023', '1.1636'),
    'SIGNUSDT': ('-3.7612', '0.6824'), 'SKYUSDT': ('-3.1256', '0.4596'), 'SNXUSDT': ('-4.0372', '0.2565'), 'SOLUSDT': ('-3.6952', '0.8127'), 'SOLVUSDT': ('-3.1937', '0.4527'), 'SOMIUSDT': ('-2.7941', '1.1122'),
    'SOPHUSDT': ('-3.7303', '0.4631'), 'SPKUSDT': ('-3.1255', '0.0671'), 'SSVUSDT': ('-3.4301', '0.7271'), 'STOUSDT': ('-3.2404', '1.0067'), 'STRKUSDT': ('-2.2664', '2.0374'), 'STXUSDT': ('-3.0078', '1.1056'),
    'SUIUSDT': ('-3.3897', '0.9448'), 'SUPERUSDT': ('-3.0162', '0.9622'), 'SUSDT': ('-3.2046', '0.2386'), 'SUSHIUSDT': ('-3.6680', '0.7852'), 'SYNUSDT': ('-3.1146', '0.4231'), 'SYRUPUSDT': ('-3.1179', '1.3513'),
    'TAOUSDT': ('-3.2768', '0.3699'), 'THETAUSDT': ('-3.5759', '0.8303'), 'THEUSDT': ('-2.7776', '0.3951'), 'TIAUSDT': ('-3.3107', '0.8299'), 'TLMUSDT': ('-3.2745', '0.0249'), 'TNSRUSDT': ('-3.4496', '0.4119'),
    'TOWNSUSDT': ('-2.6347', '1.6053'), 'TRBUSDT': ('-3.8170', '0.6561'), 'TREEUSDT': ('-3.4960', '0.3910'), 'TRUMPUSDT': ('-3.5385', '0.2312'), 'TRXUSDT': ('-4.8360', '0.1959'), 'TSTUSDT': ('-3.5603', '0.4515'),
    'TURBOUSDT': ('-3.5640', '0.7529'), 'TUTUSDT': ('-3.1985', '0.8444'), 'TWTUSDT': ('-3.5467', '0.4028'), 'UMAUSDT': ('-3.7613', '0.5812'), 'UNIUSDT': ('-3.5078', '0.5806'), 'USUALUSDT': ('-3.2161', '-0.1459'),
    'VETUSDT': ('-2.9849', '1.0379'), 'VIRTUALUSDT': ('-2.8691', '0.9964'), 'WALUSDT': ('-3.1564', '1.0265'), 'WCTUSDT': ('-3.3981', '0.8813'), 'WIFUSDT': ('-3.1972', '0.9655'), 'WLDUSDT': ('-2.8110', '1.1287'),
    'WLFIUSDT': ('-3.1732', '1.1754'), 'WUSDT': ('-3.4536', '0.8018'), 'XAIUSDT': ('-3.6324', '0.7520'), 'XLMUSDT': ('-3.5772', '0.8177'), 'XPLUSDT': ('-3.1633', '1.1027'), 'XRPUSDT': ('-3.7091', '0.7518'),
    'XTZUSDT': ('-3.5492', '0.7507'), 'XVGUSDT': ('-3.3598', '0.4558'), 'YBUSDT': ('-3.2185', '0.5746'), 'YGGUSDT': ('-3.6844', '0.5563'), 'ZAMAUSDT': ('-3.1231', '1.0271'), 'ZBTUSDT': ('-3.4916', '0.6744'),
    'ZECUSDT': ('-2.4102', '2.7806'), 'ZENUSDT': ('-3.4504', '0.9561'), 'ZKCUSDT': ('-3.6318', '0.5554'), 'ZKPUSDT': ('-3.6858', '0.3495'), 'ZKUSDT': ('-3.6264', '0.5494'), 'ZROUSDT': ('-3.0074', '1.0249'),
    '\u5e01\u5b89\u4eba\u751fUSDT': ('-4.0446', '-0.0805'), '\u725b\u6765USDT': ('-3.3197', '0.8312'),
}


def _solve_3x3_dec(A, b):
    """Exact 3x3 linear solve in caller's Decimal localcontext using partial pivoting."""
    M = [[A[r][c] for c in range(3)] + [b[r]] for r in range(3)]
    for col in range(3):
        piv = max(range(col, 3), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) == ZERO:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(col + 1, 3):
            fac = M[r][col] / pv
            for c in range(col, 4):
                M[r][c] -= fac * M[col][c]
    x = [ZERO, ZERO, ZERO]
    for r in range(2, -1, -1):
        s = M[r][3]
        for c in range(r + 1, 3):
            s -= M[r][c] * x[c]
        x[r] = s / M[r][r]
    return x


def _roof_neutralize_nv(rows: dict, risk_table: dict) -> dict:
    """Cross-sectional OLS residualization of ROOF scores against (log_rvol14, btc_beta14).

    Pure Decimal, zero external deps. Uses the full eligible pool (matching Wave-4/4B OOS audit).
    Falls back cleanly if fewer than 15 keys match risk_table or the system is singular.
    """
    matched = []
    for key in sorted(rows):
        sym = _bn_symbol(key)
        entry = risk_table.get(sym) if sym is not None else None
        if entry is not None:
            matched.append((key, rows[key][3], D(entry[0]), D(entry[1])))
    n = len(matched)
    if n < 15:
        return rows
    with localcontext(Context(prec=40)):
        n_d = D(n)
        m1 = sum((x[2] for x in matched), ZERO) / n_d
        m2 = sum((x[3] for x in matched), ZERO) / n_d
        v1 = sum(((x[2] - m1) ** 2 for x in matched), ZERO) / n_d
        v2 = sum(((x[3] - m2) ** 2 for x in matched), ZERO) / n_d
        s1 = v1.sqrt() if v1 > ZERO else ZERO
        s2 = v2.sqrt() if v2 > ZERO else ZERO
        eps = D('1e-12')
        z_map = {}
        A = [[ZERO, ZERO, ZERO], [ZERO, ZERO, ZERO], [ZERO, ZERO, ZERO]]
        b = [ZERO, ZERO, ZERO]
        for key, y, x1, x2 in matched:
            z1 = (x1 - m1) / s1 if s1 > eps else ZERO
            z2 = (x2 - m2) / s2 if s2 > eps else ZERO
            z_map[key] = (z1, z2)
            row_x = (ONE, z1, z2)
            for r in range(3):
                b[r] += row_x[r] * y
                for c in range(3):
                    A[r][c] += row_x[r] * row_x[c]
        # Tiny ridge on standardized slopes for unconditional stability
        A[1][1] += eps
        A[2][2] += eps
        beta = _solve_3x3_dec(A, b)
        if beta is None:
            return rows
        b0, b1, b2 = beta
        out = {}
        for key in sorted(rows):
            price, vol, k, y = rows[key]
            zz = z_map.get(key)
            resid = (y - (b0 + b1 * zz[0] + b2 * zz[1])) if zz is not None else (y - b0)
            out[key] = (price, vol, k, resid)
        return out


class RoofCrossSection(X2CrossSection):
    """ROOF: where a coin's SPOT trades by quote currency. R = USDC spot volume over USDT
    spot volume on Binance; u = ln(R / center); score = min(u, -right_slope * u). The score peaks
    where R equals center (10%): a coin whose USDC market is nearly dead is marked down hard, one
    whose USDC market is overheated mildly. Long the 10 highest scores, short the 10 lowest, on
    the USDT perpetual, equal weight, judged once a day (roof_basket).

    A name is ranked only when its USDT perpetual and both spot markets carry a 24h volume with
    ONE volume_end_ms that is at most max_volume_age_h old. A sample a day late turned the result
    negative in the signal's own tests, so a stale or unsynchronised volume drops the name, and with
    fewer than 40 names nothing is judged."""

    name = "ROOF"
    tag = "roof"

    def cut_share(self, group, ctx):
        share, why = super().cut_share(group, ctx)
        return (ZERO, "") if self.cfg.get("_freeze") and why == "roof_rank_exit" else (share, why)

    def proposals(self, ctx):
        return [] if self.cfg.get("_freeze") else super().proposals(ctx)

    def basket(self, rows, mine, equity, hour):
        cfg = self.cfg
        return roof_basket(rows, mine, equity, hour, D(str(cfg["budget"])), cfg["phase"], int(cfg["period_h"]), D(str(cfg["min_leg_usd"])))

    def _volume(self, quote, now):
        """(24h volume, its end stamp) when the sample is positive and fresh enough, else None."""
        end = quote.volume_end
        if quote.volume is None or quote.volume <= 0 or end is None or not 0 <= now - end <= int(self.cfg["max_volume_age_h"]) * HOUR_MS:
            return None
        return quote.volume, end

    def rows(self, ctx):
        state, cfg = ctx.state, self.cfg
        held = {g.legs[0].id: g.legs[0].qty for g in ctx.groups if g.owner == self.name}
        x1a_names = {g.underlying for g in ctx.groups if g.owner == "X1A"}
        x1a_on = ctx.enabled("X1A")
        # v2.5.2: a missing spot quote closes a held name only on a call that judges the book anyway
        judging = (state.now // HOUR_MS) % int(cfg["period_h"]) == cfg["phase"] or len(held) > 20
        spots = {}
        for key in sorted(state.quotes):
            quote = state.quotes[key]
            if quote.kind == "spot" and quote.venue == "binance" and key.startswith("binance:spot:") and key[-4:] in ("USDT", "USDC"):
                best = spots.get((quote.underlying, key[-4:]))
                if best is None or (quote.volume or ZERO) > (best.volume or ZERO):
                    spots[(quote.underlying, key[-4:])] = quote
        chosen, excluded = {}, set()
        for key in sorted(state.quotes):
            quote = state.quotes[key]
            if quote.kind != "perp" or quote.venue != "binance":
                continue
            diff = funding_diff_bp_h(quote.underlying, quote, native_hl(quote.underlying, state), state)
            if quote.underlying in x1a_names or (x1a_on and diff is not None and abs(diff) >= cfg["exclude_diff_bp_h"]):
                excluded.add(quote.underlying)
                continue
            symbol = _bn_symbol(key)
            if symbol is None or not symbol.endswith("USDT") or NON_CRYPTO_UNDERLYING.search(quote.underlying):
                if key in held:
                    excluded.add(quote.underlying)
                continue
            if not cfg["allow_thin"] and is_thin(quote):
                continue
            usdt, usdc = spots.get((quote.underlying, "USDT")), spots.get((quote.underlying, "USDC"))
            if usdt is None or usdc is None:
                if key in held and judging:
                    excluded.add(quote.underlying)  # no dual-spot market on a judging call: closed, and the basket fills the slot
                continue                      # the score needs both spot markets
            if quote.k is None or quote.k <= 0:
                continue
            perp_v, usdt_v, usdc_v = self._volume(quote, state.now), self._volume(usdt, state.now), self._volume(usdc, state.now)
            if perp_v is None or usdt_v is None or usdc_v is None or not perp_v[1] == usdt_v[1] == usdc_v[1]:
                continue                      # a missing, stale or unsynchronised sample: not ranked
            with localcontext(Context(prec=40)):
                u = (usdc_v[0] / usdt_v[0]).ln() - D(str(cfg["center"])).ln()
                score = min(u, -D(str(cfg["right_slope"])) * u)
            row = (quote.price, perp_v[0], quote.k, score)
            best = chosen.get(quote.underlying)
            rank = (key in held, perp_v[0])
            if best is None or rank > best[0]:
                chosen[quote.underlying] = (rank, key, row, quote)
        out_rows = {key: row for _, key, row, _ in chosen.values()}
        if cfg.get("neutralize_nv", False):
            out_rows = _roof_neutralize_nv(out_rows, ROOF_RISK_TABLE)
        return (out_rows, excluded, held,
                {key: quote for _, key, _, quote in chosen.values()})

    def _plan(self, ctx):
        if self.name not in ctx._x2:
            state, cfg = ctx.state, self.cfg
            rows, excluded, held, partner = self.rows(ctx)
            mine = {k: v for k, v in held.items() if state.quotes[k].underlying not in excluded}
            hour = state.now // HOUR_MS
            if cfg["cold_start"] and (not held or len(mine) > 20):
                hour = cfg["phase"]           # empty or inherited oversized legacy book: rebalance immediately
            ctx._x2[self.name] = (self.basket(rows, mine, state.equity, hour), excluded, held, partner)
        return ctx._x2[self.name]

    def band(self, ctx):
        if "ROOF:band" not in ctx._x2:
            rows = self.rows(ctx)[0]
            pool = sorted(rows, key=lambda s: (-rows[s][1], s))[:40]
            order = sorted(pool, key=lambda s: (-rows[s][3], s))
            ctx._x2["ROOF:band"] = (set(order[:20]), set(order[::-1][:20])) if len(rows) >= 40 else (set(), set())
        return ctx._x2["ROOF:band"]


class SeedAnchor(EngineAdapter):
    """Eligibility seed. The season counts hours with a position on; an account whose engines are
    all waiting or paused holds nothing. With this on, a book that would otherwise be empty holds
    `usd` worth of `instrument`, long. The seed is dropped as soon as anything else is on, so it
    never keeps an engine off its underlying for more than one call."""

    name = "SEED"

    def claims(self, group, ctx):
        leg = group.legs[0]
        return (group.lone and len(group.legs) == 1 and leg.id == self.cfg["instrument"] and leg.qty > 0
                and leg.qty * leg.quote.price <= D(str(self.cfg["max_usd"])))

    def cut_share(self, group, ctx):
        return (ONE, "seed_not_needed") if any(g is not group for g in ctx.groups) else (ZERO, "")

    def proposals(self, ctx):
        quote = ctx.state.quotes.get(self.cfg["instrument"])
        if ctx.groups or quote is None or quote.kind != "perp" or not ctx.entry_ready((quote,)):
            return []
        qty = _truncate(D(str(self.cfg["usd"])) / quote.price)
        return [Proposal(quote.underlying, {quote.id: 1}, 0, fixed_qty=qty, min_usd=ZERO)] if qty > 0 else []


ADAPTERS = {"SEED": SeedAnchor, "X3": X3Anchor, "X3_REV": X3Reverse, "X1A": X1ADislocation, "X4": X4Trend,
            "X5": X5VolRatio, "ROOF": RoofCrossSection, "X2": X2CrossSection}


def make_adapters(config: dict) -> list:
    return [ADAPTERS[name](config[name]) for name in ENGINE_ORDER if config.get(name, {}).get("enabled")]


def classify(groups: list, adapters: list, ctx: Ctx) -> None:
    """Give every group at most one owner, asking engines in ENGINE_ORDER."""
    for group in groups:
        for adapter in adapters:
            if adapter.claims(group, ctx):
                group.owner, group.sleeve = adapter.name, adapter.sleeve
                break


# =======================================================================================
# V2-C. Exits: requested cuts, then synchronous slices that the account can pay for
# =======================================================================================
def requested_cuts(state, groups: list, adapters: list, ctx: Ctx, notes: dict) -> dict:
    """Share of each group to cut on this call, from the ladder, the engines, the per-trade loss
    budget and cap drift. Groups that get no entry here are copied at their exact quantity."""
    equity, tier = state.equity, ctx.tier
    by_name = {a.name: a for a in adapters}
    cuts = {}

    def cut(group, share, why):
        if share > cuts.get(group.underlying, ZERO):
            cuts[group.underlying] = min(ONE, share)
            notes[group.underlying] = why

    if tier >= 4:
        for group in groups:
            cut(group, ONE, "lock")
        return cuts
    anchor = [g for g in groups if g.sleeve == "anchor"]
    alpha = [g for g in groups if g.sleeve != "anchor"]            # engines' alpha and anything unowned
    for group in groups:
        adapter = by_name.get(group.owner)
        if adapter is None:
            if group.lone:
                cut(group, ONE, "unowned_lone_leg")
            continue
        share, why = adapter.cut_share(group, ctx)
        if share > 0:
            cut(group, share, why)
        budget = D(str(adapter.cfg["loss_budget"])) * equity
        if group.upnl is not None and group.upnl <= -budget:
            cut(group, ONE, "loss_budget")
        cap = D(str(adapter.cfg["name_cap"])) * equity
        if not adapter.cfg.get("own_limits") and group.gross > cap * DRIFT_BAND:
            cut(group, ONE - cap / group.gross, "name_cap_drift")
    if tier >= 3:
        for group in alpha:
            cut(group, ONE, "red")
        total = sum((g.gross for g in anchor), ZERO)
        if total > RED_GROSS_CAP * equity:
            for group in anchor:
                cut(group, ONE - RED_GROSS_CAP * equity / total * SIZING_MARGIN, "red_cap")
    elif tier == 2:
        for group in alpha:
            cut(group, ORANGE_CUT, "orange")
    limits = ((anchor, ctx.budget["anchor"], "sleeve_cap_drift"), ([g for g in alpha if g.owner], ctx.budget["alpha"], "sleeve_cap_drift"),
              (groups, ctx.budget["total"], "total_cap_drift"))
    for members, cap, why in limits:
        left = sum((g.gross * (ONE - cuts.get(g.underlying, ZERO)) for g in members), ZERO)
        if left > cap * equity * DRIFT_BAND:
            for group in members:
                kept = ONE - cuts.get(group.underlying, ZERO)
                cut(group, ONE - kept * cap * equity / left, why)
    left = sum((g.gross * (ONE - cuts.get(g.underlying, ZERO)) for g in groups), ZERO)
    if left > GROSS_BUFFER * equity:            # the platform bound is not a band: bring it back inside
        for group in groups:
            kept = ONE - cuts.get(group.underlying, ZERO)
            cut(group, ONE - kept * GROSS_BUFFER * equity / left * SIZING_MARGIN, "platform_gross")
    if ctx.dd_cap is not None:                  # v2.4: the drawdown budget, exact after its own cost
        table, ctx.dd_state = dd_budget_cuts(state, groups, by_name, cuts, ctx)
        for group in groups:
            cut(group, table.get(group.underlying, ZERO), "dd_budget")
    return cuts


def dd_counted(group) -> bool:
    return (group.sleeve or "alpha") not in DD_BUDGET["exempt_sleeves"]


def dd_step_cap(group, adapter, ctx) -> Decimal:
    """Most of a holding the drawdown budget may take on one call. An engine that leaves in
    capped steps keeps its cap below the red level: the ceiling does not buy a faster exit
    with a price move the engine itself would refuse."""
    if adapter is None or not adapter.cfg.get("gradual_exit") or ctx.tier >= 3 or not DD_BUDGET["respect_step_cap"]:
        return ONE
    return capped_step_share(group.legs, adapter.cfg["step_imp_bp"])


def dd_budget_cuts(state, groups: list, by_name: dict, cuts: dict, ctx: Ctx):
    """(share to cut per underlying, state) that brings the counted gross under dd_limit_usd().

    The limit is taken on the equity left after the exact cost of EVERY reduction on this call,
    the ones asked for above included. One common extra share goes on every counted group, on
    top of what it is already cut by; quantities are truncated toward zero, so what is kept is
    never more than the share says. The smallest such share is found by fixed-point steps (each
    one re-prices the whole reduction), then by bisection when those do not settle.
    state: "within" nothing to do; "cut" the targets fit; "over" they do not, because a capped
    step or a price move nobody may pay is in the way. Nothing is opened on a "cut" or "over" call.
    """
    counted = [g for g in groups if dd_counted(g)]
    caps = {g.underlying: dd_step_cap(g, by_name.get(g.owner), ctx) for g in counted}
    total = ctx.budget["total"]

    def shares(extra):
        table = dict(cuts)
        if extra > 0:
            for group in counted:
                base = table.get(group.underlying, ZERO)
                wanted = ONE - (ONE - base) * (ONE - extra)
                table[group.underlying] = max(base, min(wanted, caps[group.underlying]))
        return table

    def outcome(extra):
        table, kept, spent = shares(extra), ZERO, ZERO
        for group in groups:
            share = table.get(group.underlying, ZERO)
            made = _reduce_group(group.legs, share, False) if share > 0 else None
            if made is not None:
                spent += made[1]
            if dd_counted(group):
                kept += group.gross if made is None else sum((abs(made[0][leg.id]) * leg.quote.price for leg in group.legs), ZERO)
        return kept, dd_limit_usd(state.equity - spent, state, total)

    kept, limit = outcome(ZERO)
    if kept <= limit:
        return {}, "within"
    extra, fits = ZERO, False
    for _ in range(int(DD_BUDGET["solve_steps"])):
        extra = ONE if limit <= 0 else ONE - (ONE - extra) * limit / kept
        kept, limit = outcome(extra)
        fits = kept <= limit
        if fits or extra >= 1:
            break
    if not fits and extra < 1:
        low, extra = extra, ONE
        kept, limit = outcome(ONE)
        fits = kept <= limit
        if fits:
            for _ in range(48):                 # keeps the invariant: extra fits, low does not
                mid = (low + extra) / 2
                kept, limit = outcome(mid)
                if kept <= limit:
                    extra = mid
                else:
                    low = mid
    table = shares(extra)
    return {g.underlying: table.get(g.underlying, ZERO) for g in counted}, ("cut" if fits else "over")


def dd_fits(state, groups: list, targets: dict, spent: Decimal, ctx: Ctx) -> bool:
    """Whether the counted book, with these targets in place of what is held, is under the
    ceiling on the equity left after spent."""
    kept = sum((abs(targets.get(leg.id, leg.qty)) * leg.quote.price for g in groups if dd_counted(g) for leg in g.legs), ZERO)
    return kept <= dd_limit_usd(state.equity - spent, state, ctx.budget["total"])


def build_cuts(state, cuts: dict, unknown: bool):
    """(reduce_only targets, cost) for one synchronous slice of the requested cuts, or None.

    Slices run from the whole request down to 1% of it. A slice that trades a share s of the
    request needs about 1/s equal steps to finish it, so it is costed as that whole schedule.
    Taken, in this order:
      1. the largest slice whose whole schedule fits in EXIT_BUDGET_SHARE of what is left above
         the line AND leaves EXIT_RESERVE of the peak above the line untouched;
      2. the largest whose schedule fits in EXIT_BUDGET_SHARE of what is left;
      3. the largest whose schedule fits in all of it;
      4. the largest single step that still leaves LINE_MARGIN above the line;
      5. the largest single step that does not cross the line.
    Spending the buffer on one big slice and then being unable to move is what rule 1 avoids.
    The reserve is a fixed level, not a share of what is left: a share alone is re-taken from a
    smaller remainder on every stateless call and walks the account down to the line step by step.
    Past the line already, the full cut goes out.
    """
    groups = _groups(state)
    equity, peak = state.equity, state.peak
    doomed = peak is not None and breached(equity, peak)
    room = None if peak is None else equity - (LINE + LINE_MARGIN) * peak
    found, seen = {}, set()
    wanted = sum((cuts[name] * abs(leg.qty) * leg.quote.price for name in cuts if name in groups and cuts[name] > 0
                  for leg in groups[name]), ZERO)
    for scale in SLICE_GRID + SLICE_GRID_FINE:
        targets, spent, traded = {}, ZERO, ZERO
        for name in sorted(cuts):
            share = cuts[name] * scale
            if share <= 0 or name not in groups:
                continue
            made = _reduce_group(groups[name], share, unknown)
            if made is not None:
                targets.update(made[0])
                spent += made[1]
                traded += made[2]
        mark = tuple(sorted(targets.items()))
        if not targets or mark in seen:
            continue
        seen.add(mark)
        try:
            check_reduce_only(state.legs, targets, state.quotes)
        except NoSafeDecision:
            continue
        if doomed or peak is None:
            return targets, spent
        e_post = equity - spent
        # steps of this size the whole request would take: counted on what the slice really
        # trades, because a group whose price would move too far is cut by less than asked
        planned = spent * math.ceil(wanted / traded) if traded > 0 else spent
        if planned <= min(EXIT_BUDGET_SHARE * room, room - EXIT_RESERVE * peak):
            return targets, spent
        if 2 not in found and planned <= EXIT_BUDGET_SHARE * room:
            found[2] = (targets, spent)
        if 3 not in found and planned <= room:
            found[3] = (targets, spent)
        if 4 not in found and keeps_margin(e_post, peak):
            found[4] = (targets, spent)
        if 5 not in found and e_post > 0 and not breached(e_post, peak):
            found[5] = (targets, spent)
    return found.get(2) or found.get(3) or found.get(4) or found.get(5)


# =======================================================================================
# V2-D. Entries: exact cost, sleeve budgets, per-engine pause switches
# =======================================================================================
class Usage:
    """Gross already committed, by sleeve, engine, venue and underlying, plus cost paid so far."""

    __slots__ = ("total", "sleeve", "engine", "venue", "names", "spent", "book", "gap")

    def __init__(self):
        self.total, self.spent = ZERO, ZERO
        self.sleeve, self.engine, self.venue, self.names = {}, {}, {}, set()
        self.book, self.gap = {}, {}             # gap: engine -> [long, short, rate] on its unhedged legs

    def add(self, sleeve, engine, legs, gap_rate=None):
        for quote, qty in legs:
            value = abs(qty) * quote.price
            self.total += value
            self.sleeve[sleeve] = self.sleeve.get(sleeve, ZERO) + value
            self.engine[engine] = self.engine.get(engine, ZERO) + value
            self.venue[quote.venue] = self.venue.get(quote.venue, ZERO) + value
            self.names.add(quote.underlying)
            self.book[quote.id] = qty
            if gap_rate:
                row = self.gap.setdefault(engine, [ZERO, ZERO, D(str(gap_rate))])
                row[0 if qty > 0 else 1] += value

    def gap_usd(self) -> Decimal:
        return sum((rate * max(longs, shorts) for longs, shorts, rate in self.gap.values()), ZERO)


def stressed_exit(book: dict, state):
    """(cost, worst leg offset in bp) of closing the whole book in ONE step with every impact
    coefficient multiplied by STRESS_EXIT_K_MULT. (None, None) when some leg could not be closed."""
    total, worst = ZERO, ZERO
    for key in sorted(book):
        qty = book[key]
        if not qty:
            continue
        quote = state.quotes.get(key)
        if quote is None or quote.s is None or quote.f is None:
            return None, None
        price, k = quote.price, (quote.k if quote.k is not None else K_MAX) * STRESS_EXIT_K_MULT
        base = price * quote.s / BP
        if quote.kind == "spot" and quote.bid is not None and quote.ask is not None:
            base = max(base, (quote.ask - quote.bid) / 2)
        offset = base + price * k * abs(qty) * price / D(10) ** 10
        if offset >= price:
            return None, None
        fill = price - offset if qty > 0 else price + offset
        total += abs(qty) * offset + abs(qty) * fill * quote.f / BP
        worst = max(worst, offset / price * BP)
    return total, worst


def exit_check(book: dict, e_post: Decimal, gap_usd: Decimal, state) -> str:
    """Why this book must not be grown, or ''. Asked before every new position.

    From the lock level (2.45%) there are 55 bp of the peak to the line. The whole book has to be
    closable in one step, under stressed impact, for less than that minus the margin, with no leg
    past the per-leg exit limit. And today's distance to the line has to cover a same-direction
    gap on the unhedged legs plus that exit plus the margin.
    """
    if state.peak is None:
        return "no_peak"
    spent, worst = stressed_exit(book, state)
    if spent is None:
        return "leg_cannot_exit"
    if worst > MAX_REDUCE_OFFSET_BP:
        return "leg_exit_offset"
    margin = LINE_MARGIN * state.peak
    if spent + margin > LOCK_BUFFER * state.peak:
        return "lock_exit_cost"
    if not e_post - LINE * state.peak > gap_usd + spent + margin:
        return "gap_plus_exit"
    return ""


def engine_cap_usd(adapter, adapters: list, usage: Usage, paused: dict, equity: Decimal, budget: dict) -> Decimal:
    """What this engine may hold. An engine with budget_max may go past its base budget, but only
    into room no other engine is entitled to right now: a running engine keeps its whole base
    budget reserved, a paused one only what it already holds."""
    base = D(str(adapter.cfg["budget"])) * equity
    if "budget_max" not in adapter.cfg:
        return base
    reserved = ZERO
    for other in adapters:
        if other is not adapter:
            used = usage.engine.get(other.name, ZERO)
            reserved += used if paused.get(other.name) else max(used, D(str(other.cfg["budget"])) * equity)
    return max(base, min(D(str(adapter.cfg["budget_max"])) * equity, budget["total"] * equity - reserved))


def engine_paused(adapter, groups: list, e_post: Decimal, state) -> str:
    """Why this engine may open nothing new right now, or ''. Each engine is judged on its own
    drawdown level and its own open loss; one engine's trouble never pauses another."""
    if drawdown_reached(e_post, state.peak, adapter.cfg["pause_new_dd_bp"]):
        return "drawdown_level"
    known = [g.upnl for g in groups if g.owner == adapter.name and g.upnl is not None]
    if known and sum(known, ZERO) <= -D(str(adapter.cfg["engine_stop"])) * state.equity:
        return "engine_open_loss"
    return ""


def size_proposal(adapter, proposal: Proposal, usage: Usage, ctx: Ctx, cap_usd: Decimal, shrink=ONE):
    """((targets, legs, cost), '') for one proposal, or (None, reason). Same base quantity on every
    leg. targets are resulting holdings; legs are (quote, traded change) and are what is costed."""
    state, cfg = ctx.state, adapter.cfg
    quotes = [state.quotes[k] for k in sorted(proposal.legs)]
    if any(q.k is None or q.s is None or q.f is None for q in quotes):
        return None, "missing_cost_field"          # an add is never costed on a guess
    equity = state.equity - usage.spent
    n = len(quotes)
    base = proposal.base or {}                      # a top-up is sized as what is ADDED to the holding
    held_gross = sum((abs(base.get(q.id, ZERO)) * q.price for q in quotes), ZERO)
    limits = [
        (D(str(cfg["name_cap"])) * equity - held_gross) / n,
        (cap_usd - usage.engine.get(adapter.name, ZERO)) / n,
        (ctx.budget[adapter.sleeve] * equity - usage.sleeve.get(adapter.sleeve, ZERO)) / n,
        (ctx.budget["total"] * equity - usage.total) / n,
        (GROSS_BUFFER * equity - usage.total) / n,
    ]
    if ctx.dd_cap is not None and adapter.sleeve not in DD_BUDGET["exempt_sleeves"]:
        counted = usage.total - sum((usage.sleeve.get(name, ZERO) for name in DD_BUDGET["exempt_sleeves"]), ZERO)
        limits.append((ctx.dd_cap * equity - counted) / n)
    for quote in quotes:
        limits.append(VENUE_CAP * equity - usage.venue.get(quote.venue, ZERO))
        if quote.k > 0:
            limits.append(D(str(cfg["max_impact_bp"])) * D(10) ** 6 / quote.k)
    own = adapter.leg_cap_usd(proposal, ctx)
    if own is not None:
        limits.append(own)
    notional = min(limits) * SIZING_MARGIN
    qty = _truncate(notional / max(q.price for q in quotes)) if notional > 0 else ZERO
    if proposal.fixed_qty is not None:              # the engine's own exact size, unless a budget is tighter
        qty = min(qty, proposal.fixed_qty)
    qty = _truncate(qty * shrink)
    if qty <= 0 or qty * min(q.price for q in quotes) < (MIN_LEG_USD if proposal.min_usd is None else proposal.min_usd):
        return None, "no_room"
    if qty * min(q.price for q in quotes) < D(str(cfg.get("min_step_usd", 0))):
        return None, "step_below_minimum"
    targets, legs, spent = {}, [], ZERO
    try:
        for quote in quotes:
            signed = qty * proposal.legs[quote.id]
            if quote.kind == "spot":
                return None, "spot_add_disabled"
            if base and (quote.id not in base or (base[quote.id] > 0) != (signed > 0)):
                return None, "top_up_side_mismatch"
            spent += cost(signed, quote).adverse_cost
            targets[quote.id] = base.get(quote.id, ZERO) + signed
            legs.append((quote, signed))            # legs carry the traded change; targets the resulting holding
    except CostError as err:
        return None, "cost:" + err.reason
    return (targets, legs, spent), ""


def plan_entries(state, adapters: list, groups: list, cut_targets: dict, cut_cost: Decimal, ctx: Ctx, log: list) -> dict:
    """New positions that fit: engine switch on, engine not paused, room in its budget and in the
    total, cost charged exactly, the grown book still closable from the lock level, and the
    account still on the right side of every level afterwards."""
    if state.peak is None or state.peak < state.equity or state.flagged:
        return {}
    usage = Usage()
    usage.spent = cut_cost
    by_name = {a.name: a for a in adapters}
    for group in groups:
        legs = [(leg.quote, cut_targets.get(leg.id, leg.qty)) for leg in group.legs]
        owner = by_name.get(group.owner)
        gap = owner.cfg.get("gap_stress") if owner is not None and group.lone else None
        usage.add(group.sleeve or "alpha", group.owner or "unowned", [(q, n) for q, n in legs if n], gap)
    held_names = {g.underlying for g in groups}
    owner_of = {g.underlying: g.owner for g in groups}
    e_now = state.equity - usage.spent
    why = exit_check(usage.book, e_now, usage.gap_usd(), state)
    if why:
        log.append(("entries", "blocked:stressed_exit:" + why))      # the book as it stands must not grow
        return {}
    if ctx.dd_cap is not None and usage.total > 0:
        counted = usage.total - sum((usage.sleeve.get(name, ZERO) for name in DD_BUDGET["exempt_sleeves"]), ZERO)
        if ctx.dd_cap * e_now - counted < D(str(DD_BUDGET["regrow_min"])) * e_now:
            log.append(("entries", "blocked:dd_budget_regrow"))      # too little room under the ceiling to be worth re-adding
            return {}
    paused = {a.name: engine_paused(a, groups, e_now, state) for a in adapters}
    adds = {}
    for adapter in sorted(adapters, key=lambda a: a.name == "SEED"):     # the seed is asked last: only if nothing else opened
        if adapter.name == "SEED" and (adds or usage.total > 0):
            continue
        if paused[adapter.name]:
            log.append((adapter.name, "paused:" + paused[adapter.name]))
            continue
        room = int(adapter.cfg["max_new"])
        if "max_names" in adapter.cfg:
            room = min(room, int(adapter.cfg["max_names"]) - sum(1 for g in groups if g.owner == adapter.name))
        gap_rate = adapter.cfg.get("gap_stress")
        ranked = sorted(adapter.proposals(ctx), key=lambda p: (-p.score, p.underlying))
        log.extend((adapter.name, name + ":refused:" + why) for name, why in sorted(ctx.skips.get(adapter.name, ())))
        for proposal in ranked:
            topup = proposal.base is not None       # adds to this engine's own holding; not a new name
            if blocked(state, proposal.underlying):
                continue
            if topup:
                if owner_of.get(proposal.underlying) != adapter.name or proposal.base != {k: state.held().get(k) for k in proposal.legs}:
                    continue
                if any(k in cut_targets or k in adds for k in proposal.legs):
                    continue                         # being reduced on this very call: not grown
            else:
                if room <= 0:
                    continue
                if proposal.underlying in held_names or proposal.underlying in usage.names:
                    continue
                if any(k in adds or k in state.held() for k in proposal.legs):
                    continue
            cap_usd = engine_cap_usd(adapter, adapters, usage, paused, state.equity - usage.spent, ctx.budget)
            sized, reason, shrink = None, "", ONE
            for _ in range(7):                       # full size, then halves, down to 1/64
                sized, reason = size_proposal(adapter, proposal, usage, ctx, cap_usd, shrink)
                if sized is None:
                    break
                targets, legs, spent = sized
                book = dict(usage.book)
                book.update(targets)
                extra = D(str(gap_rate)) * sum((abs(q) * quote.price for quote, q in legs), ZERO) if gap_rate and len(legs) == 1 else ZERO
                gap_usd = usage.gap_usd() + extra    # upper bound: the new leg is charged on top of the engine's worse side
                why = exit_check(book, state.equity - usage.spent - spent, gap_usd, state)
                why = "stressed_exit:" + why if why else ""
                if not why and ctx.dd_cap is not None and adapter.sleeve not in DD_BUDGET["exempt_sleeves"]:
                    counted = usage.total - sum((usage.sleeve.get(name, ZERO) for name in DD_BUDGET["exempt_sleeves"]), ZERO)
                    counted += sum((abs(q) * quote.price for quote, q in legs), ZERO)
                    if counted > dd_limit_usd(state.equity - usage.spent - spent, state, ctx.budget["total"]):
                        why = "dd_budget"               # over the ceiling once its own cost is paid
                if not why:
                    break
                sized, reason, shrink = None, why, shrink / 2
            if sized is None:
                log.append((adapter.name, proposal.underlying + ":" + reason))
                continue
            targets, legs, spent = sized
            e_post = state.equity - usage.spent - spent
            if not keeps_margin(e_post, state.peak) or drawdown_reached(e_post, state.peak, adapter.cfg["pause_new_dd_bp"]):
                log.append((adapter.name, proposal.underlying + ":cost_would_reach_pause_level"))
                continue
            usage.spent += spent
            usage.add(adapter.sleeve, adapter.name, legs, gap_rate if len(legs) == 1 else None)
            usage.book.update(targets)              # the book holds resulting quantities, not the change
            adds.update(targets)
            if not topup:
                room -= 1
            log.append((adapter.name, proposal.underlying + (":add" if topup else ":open") + ("" if shrink == 1 else "_shrunk")))
    return adds


# =======================================================================================
# V2-E. Decision and the last gate
# =======================================================================================
def plan(state, config=None, log=None, budget=None) -> Decision:
    """Pure and deterministic. Existing risk first, new positions last."""
    config = ENGINE_CONFIG if config is None else config
    log = [] if log is None else log
    held = state.held()
    tier = ladder_tier(state.equity, state.peak)
    if state.peak is not None and breached(state.equity, state.peak):
        tier = 4
    unknown = any(not leg.ok for leg in state.legs)
    if state.flagged or unknown:
        # Some holding has no usable price, or the platform demands a reduction: only an explicit
        # reduce_only may go out, pairs shrink together, and nothing is opened.
        if not held:
            raise NoSafeDecision("reduce_only_required_with_empty_book")
        share = (DEGRADED_CUT, DEGRADED_CUT, ORANGE_CUT, ONE, ONE)[tier]
        cuts = {name: (ONE if not unknown and _is_lone(legs) else share) for name, legs in _groups(state).items()}
        made = build_cuts(state, cuts, unknown)
        if made is None:
            raise NoSafeDecision("no_legal_reduction")
        return Decision(made[0], reduce_only=True)
    ctx = Ctx(state, config, tier, budget)
    adapters = make_adapters(config)
    groups = held_groups(state)
    classify(groups, adapters, ctx)
    ctx.groups = groups
    start = len(log)
    notes = {}
    cuts = requested_cuts(state, groups, adapters, ctx, notes)
    log.extend(("cut", name + ":" + why) for name, why in sorted(notes.items()))
    cut_targets, cut_cost = {}, ZERO
    if cuts:
        made = build_cuts(state, cuts, False)
        if made is None:
            if ctx.dd_cap is not None and not dd_fits(state, groups, {}, ZERO, ctx):
                log.append(("dd_budget", "over:no_affordable_exit"))
            return Decision(held)          # no exit is affordable this hour: keep the exact book
        cut_targets, cut_cost = made
    if ctx.dd_cap is not None:
        # The slice that really goes out may be smaller than the one asked for: judged again on it.
        if not dd_fits(state, groups, cut_targets, cut_cost, ctx):
            ctx.dd_state = "over"
        if ctx.dd_state != "within":
            log.append(("dd_budget", ctx.dd_state))
    ladder_cut = any(why in ("lock", "red", "red_cap", "orange", "platform_gross", "total_cap_drift") for why in notes.values())
    ladder_cut = ladder_cut or ctx.dd_state in ("cut", "over")      # v2.4: nor on a call that meets the drawdown ceiling
    adds = {} if tier >= 2 or ladder_cut else plan_entries(state, adapters, groups, cut_targets, cut_cost, ctx, log)
    if tier < 3 and "roof_rank_exit" in notes.values() and not config["ROOF"].get("_freeze"):
        b, _, old, _ = ctx._x2["ROOF"]
        roof = next(a for a in adapters if a.name == "ROOF")
        paused_here = tier >= 2 or ladder_cut or engine_paused(roof, groups, state.equity - cut_cost, state)
        planned = {k: v for k, v in b.items() if k not in old}
        partial = any(adds.get(k, ZERO) * v <= 0 or abs(adds[k]) + QTY_STEP < abs(v) * D("0.90") for k, v in planned.items())
        if len(old) <= 20 and (paused_here or partial):
            log[start:] = [("ROOF", "freeze_incomplete")]
            return plan(state, dict(config, ROOF=dict(config["ROOF"], _freeze=True)), log, budget)
    if not adds:
        return Decision(cut_targets, reduce_only=True) if cut_targets else Decision(held)
    book = dict(held)
    book.update(cut_targets)
    book.update(adds)
    return Decision({k: v for k, v in book.items() if v}, changed=set(cut_targets) | set(adds))


def change_cost(state, targets: dict, full_book: bool):
    """Exact cost of moving from the held book to this decision. Adds need every cost field;
    reductions without an impact coefficient are charged at the documented maximum."""
    held, total = state.held(), ZERO
    keys = (set(held) | set(targets)) if full_book else set(targets)
    for key in sorted(keys):
        old, new = held.get(key, ZERO), targets.get(key, ZERO)
        if new == old:
            continue
        fallback = None if _is_add(old, new) else K_MAX
        total += cost(new - old, state.quotes.get(key), k_fallback=fallback).adverse_cost
    return total


def finalize(decision: Decision, state) -> bytes:
    """The last gate, shared by every path: legal for its mode, exact cost paid, account not
    carried across the line by that cost, and never more gross than the platform allows."""
    if state.flagged and (not decision.reduce_only or decision.require_hedge):
        raise NoSafeDecision("reduce_only_required")
    held = state.held()
    if decision.reduce_only:
        check_reduce_only(state.legs, decision.targets, state.quotes, with_hedge=decision.require_hedge)
    else:
        check_default(state.legs, decision.targets, decision.changed, allow_adds=True)
    changed = decision.reduce_only or decision.targets != held
    if changed:
        try:
            spent = change_cost(state, decision.targets, full_book=not decision.reduce_only)
        except CostError as err:
            raise NoSafeDecision("change_cost_unknown:" + err.reason) from None
        e_post = state.equity - spent
        if state.peak is not None and not breached(state.equity, state.peak) and (e_post <= 0 or breached(e_post, state.peak)):
            raise NoSafeDecision("cost_crosses_line")
        adding = any(_is_add(held.get(k, ZERO), q) for k, q in decision.targets.items())
        if adding:
            if state.peak is None or state.flagged:
                raise NoSafeDecision("add_without_risk_inputs")
            gross = exposure(decision.targets, state.quotes).gross
            if gross > GROSS_BUFFER * e_post:
                raise NoSafeDecision("gross_above_post_cost_equity")
    return encode_targets(decision)


def model_request_payload(state):
    """First-round model request, or None. Off by default; never sent when a reduction is
    demanded, when a choice has already come back, or when the payload would break the contract."""
    if not MODEL_HOOK_ENABLED or state.flagged or state.model_response is not None:
        return None
    prompt = "Risk regime for the next hour. Answer risk_on to allow new alpha positions, risk_off to hold only."
    body = {"model_request": {"model": "default", "prompt": prompt, "choices": list(MODEL_CHOICES)}}
    payload = (json.dumps(body, allow_nan=False) + "\n").encode("utf-8")
    ok = (len(payload) <= MAX_MODEL_REQUEST_BYTES and 0 < len(prompt.encode("utf-8")) <= 2048
          and 2 <= len(set(MODEL_CHOICES)) == len(MODEL_CHOICES) <= 8
          and all(re.fullmatch(r"[a-z][a-z0-9_]{0,31}", c) for c in MODEL_CHOICES))
    return payload if ok else None


def effective_config(state, config=None) -> dict:
    """Second round of the model hook: anything but an explicit risk_on switches alpha entries off."""
    config = ENGINE_CONFIG if config is None else config
    if not MODEL_HOOK_ENABLED or state.model_response is None:
        return config
    choice = state.model_response.get("choice") if isinstance(state.model_response, dict) else None
    if choice == "risk_on":
        return config
    return {name: (dict(cfg, enabled=False) if cfg["sleeve"] == "alpha" else cfg) for name, cfg in config.items()}


def run(text: str, config=None, budget=None) -> bytes:
    with _context():
        state = parse_snapshot(strict_loads(text))
        request = model_request_payload(state)
        if request is not None:
            return request
        return finalize(plan(state, effective_config(state, config), None, budget), state)


def decide(snapshot: dict, config=None, budget=None) -> dict:
    with _context():
        state = parse_snapshot(snapshot)
        payload = finalize(plan(state, effective_config(state, config), None, budget), state)
    return json.loads(payload.decode("utf-8"))


def main(stdin=None, stdout=None, stderr=None) -> int:
    stdin = sys.stdin.buffer if stdin is None else stdin
    stdout = sys.stdout.buffer if stdout is None else stdout
    stderr = sys.stderr if stderr is None else stderr
    try:
        raw = stdin.read(MAX_INPUT_BYTES + 1)
        if len(raw) > MAX_INPUT_BYTES:
            raise InputError("input_too_large")
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            raise InputError("not_utf8") from None
        payload = run(text)
    except PaperError as err:
        # Static codes only: no snapshot content, IDs or account data reach either stream.
        stderr.write("paper: " + err.code + ": " + err.reason + "\n")
        return 2
    except Exception as err:  # noqa: BLE001 - any failure must leave stdout empty
        stderr.write("paper: internal_error: " + type(err).__name__ + "\n")
        return 3
    stdout.write(payload)
    stdout.flush()
    return 0


if __name__ == "__main__":
    sys.exit(main())
