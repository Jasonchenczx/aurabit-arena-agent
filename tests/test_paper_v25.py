"""Tests for the promoted paper.py (v2.5-Pure: ROOF_NV_14d 20%, X1A/X5 OFF, DD_BUDGET, SEED). Synthetic fixtures only: no network, no
market files, no secrets.

    python -IB -m unittest discover -s tests -v

Every subprocess gets its program as a FILE and its snapshot on stdin; nothing long goes on a
command line (Windows refuses a 114 KB argument with WinError 206).
"""

import ast
import copy
import importlib.util
import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
import unittest
from decimal import Decimal as D
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SHELL = ROOT / "paper.py"
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import paper as v2  # noqa: E402

# Capture the shipped (promoted) switchboard before T1-T18 run under the baseline v2.3/v2.4-shadow config.
PROMOTED_ENGINE_CONFIG = copy.deepcopy(v2.ENGINE_CONFIG)
PROMOTED_DD_BUDGET = copy.deepcopy(v2.DD_BUDGET)
BASELINE_ENGINE_CONFIG = copy.deepcopy(v2.ENGINE_CONFIG)
BASELINE_ENGINE_CONFIG["X1A"]["enabled"] = True
BASELINE_ENGINE_CONFIG["X2"]["enabled"] = True
BASELINE_ENGINE_CONFIG["X5"]["enabled"] = False
BASELINE_ENGINE_CONFIG["X5"]["budget"] = 0.35
BASELINE_ENGINE_CONFIG["ROOF"]["enabled"] = False
BASELINE_ENGINE_CONFIG["ROOF"]["budget"] = 0.15
BASELINE_ENGINE_CONFIG["ROOF"]["name_cap"] = 0.02
BASELINE_ENGINE_CONFIG["ROOF"]["neutralize_nv"] = False
BASELINE_ENGINE_CONFIG["SEED"]["enabled"] = False
BASELINE_DD_BUDGET = dict(v2.DD_BUDGET, enabled=False)

# The shell takes a Binance funding interval only from its verified table (or from signals).
# The synthetic contracts below are not real symbols, so the in-process copy of the table is
# given a 4h entry for each of them. REAL_INTERVALS is the table as shipped; tests that run the
# file as a subprocess (cli) see only that, and use real contract names or signals instead.
REAL_INTERVALS = dict(v2.BN_INTERVAL_H)
SYNTHETIC_4H = ([f"C{i}USDT" for i in range(1, 10)] + [f"D{i}USDT" for i in range(1, 11)] + [f"T{i}USDT" for i in range(1, 10)]
                + [f"P{i:02d}USDT" for i in range(1, 45)] + ["P01USDC", "Q1USDT", "Q9USDC", "KORUXUSDT", "KORUXUSDC"])
assert not set(SYNTHETIC_4H) & set(REAL_INTERVALS)
v2.BN_INTERVAL_H.update({name: 4 for name in SYNTHETIC_4H})

HOUR = 3600_000
MIDNIGHT = 1798761600000                                 # a UTC midnight
NOW = MIDNIGHT + 18 * HOUR + 30 * 60_000                 # 18:30 UTC: mid-hour, an X2 evaluation hour, 1.5h before a 4h settlement
BN, HL = "binance", "hyperliquid"
E0 = D(10000000)

OFFICIAL_INPUT = {
    "version": 1, "synthetic_practice": True, "now_ms": 1798761600000,
    "account": {"id": "fixture", "cash": "10000000", "equity": "10000000", "pnl": "0", "peak": "10000000",
                "drawdown": "0", "last_target_ms": 0, "mark_ms": 0, "positions": []},
    "quotes": [
        {"instrument": "binance:BTCUSDT", "venue": "binance", "underlying": "u:BTC", "price": "80000", "fee_bps": "4", "slippage_bps": "1", "as_of_ms": 1798761599000},
        {"instrument": "hyperliquid:SOL", "venue": "hyperliquid", "underlying": "u:SOL", "price": "100", "fee_bps": "4", "slippage_bps": "1", "as_of_ms": 1798761599000},
        {"instrument": "hyperliquid:xyz:NVDA", "venue": "hyperliquid", "underlying": "u:nvda-us", "price": "150", "fee_bps": "4", "slippage_bps": "1", "as_of_ms": 1798761599000},
        {"instrument": "ibkr:usequity:4815747", "venue": "ibkr", "underlying": "u:nvda-us", "price": "150", "fee_bps": "4", "slippage_bps": "1",
         "as_of_ms": 1798761599000, "price_source": "proxy", "mapped_instrument": "hyperliquid:xyz:NVDA"},
    ],
}


# ---------------------------------------------------------------------------------------
# Synthetic builders
# ---------------------------------------------------------------------------------------
def perp(key, underlying, price="100", s="1", k="1", f=None, age=1000, pred=None, vol="100000000", nxt_hour=None, now=NOW, **extra):
    """A direct perpetual with $100M of 24h volume (vol=None leaves the field out). With pred, the
    quote carries a valid prediction: Hyperliquid settles at the next hour; Binance at nxt_hour UTC
    (default 20:00, one 4h interval ahead of the fixture clock)."""
    venue = key.split(":", 1)[0]
    quote = {"instrument": key, "venue": venue, "underlying": underlying, "price": price,
             "fee_bps": f if f is not None else ("5" if venue == BN else "4.5"),
             "slippage_bps": s, "impact_bps_per_million": k, "as_of_ms": now - age}
    if key.count(":") == 2:
        quote["price_source"] = "datahub"
    if vol is not None:
        quote["volume_24h_usd"] = vol
    if pred is not None:
        day = (now // (24 * HOUR)) * 24 * HOUR
        nxt = ((now - age) // HOUR + 1) * HOUR if venue == HL else day + (20 if nxt_hour is None else nxt_hour) * HOUR
        quote.update({"funding_rate_predicted": pred, "funding_predicted_ms": now - age, "next_funding_ms": nxt})
    quote.update(extra)
    return quote


def proxy(number, mapped):
    return {"instrument": f"ibkr:usequity:{number}", "venue": "ibkr", "underlying": mapped["underlying"],
            "price": mapped["price"], "fee_bps": "2", "slippage_bps": mapped["slippage_bps"],
            "impact_bps_per_million": mapped["impact_bps_per_million"], "as_of_ms": mapped["as_of_ms"],
            "price_source": "proxy", "mapped_instrument": mapped["instrument"]}


def frames(last_price, drift, noise=0.0015, hours=24):
    top = (NOW // HOUR) * HOUR
    price, out = float(last_price), []
    for i in range(hours + 1):
        out.append({"as_of_ms": top - i * HOUR, "observed_ms": top - i * HOUR + 800, "price": f"{price:.8f}"})
        price /= (1 + drift + (noise if i % 2 == 0 else -noise))
    return list(reversed(out))


def snap(positions=(), quotes=(), equity="10000000", peak="10000000", now=NOW, **top):
    out = {"version": 1, "now_ms": now,
           "account": {"id": "fixture", "cash": equity, "equity": equity, "peak": peak, "positions": list(positions)},
           "quotes": list(quotes)}
    out.update(top)
    return out


def position_of(quote, quantity, **extra):
    out = {"instrument": quote["instrument"], "quantity": str(quantity)}
    for field in ("price_source", "mapped_instrument"):
        if field in quote:
            out[field] = quote[field]
    out.update(extra)
    return out


def apply(snapshot, wire):
    """Feed a decision back as the next snapshot's holdings (what a fill at the marks would leave)."""
    quotes = {q["instrument"]: q for q in snapshot["quotes"]}
    held = {p["instrument"]: p for p in snapshot["account"]["positions"]}
    if wire.get("reduce_only"):
        book = {k: p["quantity"] for k, p in held.items()}
        book.update({row["instrument"]: row["quantity"] for row in wire["targets"]})
    else:
        book = {row["instrument"]: row["quantity"] for row in wire["targets"]}
    nxt = copy.deepcopy(snapshot)
    nxt["account"]["positions"] = [position_of(quotes[k], q) for k, q in sorted(book.items()) if D(q) != 0]
    return nxt


def cli(payload):
    data = payload if isinstance(payload, bytes) else json.dumps(payload).encode("utf-8")
    done = subprocess.run([sys.executable, "-IB", str(SHELL)], input=data, capture_output=True, timeout=120)
    return done.returncode, done.stdout, done.stderr


def run_source(source: str, payload: bytes):
    """Run a variant of the shell given as source text: written to a temporary .py file, never passed with -c."""
    folder = tempfile.mkdtemp(prefix="v24_shadow_")
    path = os.path.join(folder, "variant.py")
    try:
        with open(path, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(source)
        return subprocess.run([sys.executable, "-IB", path], input=payload, capture_output=True, timeout=120)
    finally:
        try:
            os.remove(path)
            os.rmdir(folder)
        except OSError:
            pass


def config(**overrides):
    out = {name: dict(cfg) for name, cfg in BASELINE_ENGINE_CONFIG.items()}
    for name, change in overrides.items():
        out[name].update(change)
    return out


ALL_OFF = config(**{name: dict(enabled=False) for name in v2.ENGINE_CONFIG})
ONLY_X1A = ALL_OFF | {"X1A": config()["X1A"]}
ONLY_X2 = ALL_OFF | {"X2": config()["X2"]}
ONLY_X5 = ALL_OFF | {"X5": dict(config()["X5"], enabled=True)}
STRICT_THIN = ALL_OFF | {"X1A": dict(config()["X1A"], allow_thin=False)}      # the Wave 3 task book as first written
# The Wave 2 barbell, kept as a comparison budget: anchor on, trend on, cross-section off.
LEGACY = config(X3=dict(enabled=True, max_new=8),
                X1A=dict(budget=0.16, max_new=4, per_pair_cap=0.04, step_imp_bp=60.0, tot_imp_bp=60.0, stop_frac=0.15, min_step_usd=0.0),
                X4=dict(enabled=True, max_new=3, budget=0.12, venues=(BN,)), X2=dict(enabled=False))
B85 = v2.BUDGET_B85


class Universe:
    """4 proxied stocks (X3), 4 dislocated BN/HL pairs (X1A), 3 trending Binance-only perps (X4),
    and 44 quiet BN/HL pairs with a spread of funding and basis (the X2 pool)."""

    def __init__(self, k="1", s="1", now=NOW, funding_step="0.00002", nxt_hour=None):
        self.quotes, self.marks, self.anchor_ids = [], {}, set()
        for i in range(1, 5):
            mapped = perp(f"{HL}:xyz:S{i}", f"u:s{i}-us", "200", s=s, k=k, pred="0.0001", now=now)
            ref = proxy(1000 + i, mapped)
            self.quotes += [mapped, ref]
            self.anchor_ids |= {mapped["instrument"], ref["instrument"]}
        for i in range(1, 5):            # HL pays 3 bp an hour, BN nothing: a 3 bp/h dislocation
            self.quotes += [perp(f"{BN}:C{i}USDT", f"u:c{i}", "50", s=s, k=k, pred="0", vol="2000000000", now=now, nxt_hour=nxt_hour),
                            perp(f"{HL}:C{i}", f"u:c{i}", "50", s=s, k=k, pred="0.0003", now=now)]
        for i in range(1, 4):
            key = f"{BN}:T{i}USDT"
            self.quotes.append(perp(key, f"u:t{i}", "20", s=s, k=k, now=now))
            self.marks[key] = frames("20", 0.002)
        for i in range(1, 45):           # funding and basis both rise with i; volume falls with i
            rate = (D(i) - D("22.5")) * D(funding_step)        # per 4h settlement; the default is 1.2 * (i - 22.5) bp a day, exact
            self.quotes += [perp(f"{BN}:P{i:02d}USDT", f"u:p{i:02d}", "10", s=s, k=k, pred=str(rate), vol=str(1000000000 - 10000000 * i), now=now, nxt_hour=nxt_hour),
                            perp(f"{HL}:P{i:02d}", f"u:p{i:02d}", str(D(10) * (1 - D(i) / 10000)), s=s, k=k, pred=str(rate / 4), now=now)]
        self.by_id = {q["instrument"]: q for q in self.quotes}
        self.alpha_ids = set(self.by_id) - self.anchor_ids

    def snapshot(self, positions=(), marks=True, **kw):
        top = dict(kw)
        if marks:
            top["recent_marks"] = self.marks
        return snap(positions, self.quotes, **top)

    def gross(self, book, ids=None):
        return sum(abs(D(q)) * D(self.by_id[k]["price"]) for k, q in book.items() if ids is None or k in ids)


def real_pool(n=44, now=NOW, funding_step="0.00002"):
    """(symbols, quotes): n real 4h Binance USDT contracts from the shipped table, each with a native
    Hyperliquid quote, laid out like the P pool. Only the names are real; every number is synthetic."""
    symbols = sorted(k for k, v in REAL_INTERVALS.items() if v == 4 and re.fullmatch(r"[A-Z]{3,12}USDT", k))[:n]
    quotes = []
    for i, symbol in enumerate(symbols, 1):
        coin = symbol[:-4]
        rate = (D(2 * i) - D(n + 1)) / 2 * D(funding_step)
        quotes += [perp(f"{BN}:{symbol}", f"u:{coin.lower()}", "10", pred=str(rate), vol=str(1000000000 - 10000000 * i), now=now),
                   perp(f"{HL}:{coin}", f"u:{coin.lower()}", str(D(10) * (1 - D(i) / 10000)), pred=str(rate / 4), now=now)]
    return symbols, quotes


class Core(unittest.TestCase):
    def setUp(self):
        ctx = v2._context()
        ctx.__enter__()
        self.addCleanup(ctx.__exit__, None, None, None)
        p_cfg = mock.patch.dict(v2.ENGINE_CONFIG, copy.deepcopy(BASELINE_ENGINE_CONFIG), clear=True)
        p_dd = mock.patch.dict(v2.DD_BUDGET, copy.deepcopy(BASELINE_DD_BUDGET), clear=True)
        p_cfg.start()
        p_dd.start()
        self.addCleanup(p_cfg.stop)
        self.addCleanup(p_dd.stop)

    def state(self, snapshot):
        return v2.parse_snapshot(v2.strict_loads(json.dumps(snapshot)))

    def run_plan(self, snapshot, cfg=None, budget=None):
        st, log = self.state(snapshot), []
        decision = v2.plan(st, cfg, log, budget)
        wire = json.loads(v2.finalize(decision, st))
        return st, decision, wire, log

    def book_of(self, wire):
        return {row["instrument"]: row["quantity"] for row in wire["targets"]}

    def exact_cost(self, st, book):
        held = st.held()
        return sum((v2.cost(D(book.get(k, "0")) - held.get(k, D(0)), st.quotes[k], k_fallback=v2.K_MAX).adverse_cost
                    for k in set(book) | set(held)), D(0))


# =======================================================================================
# 1. Official input, safe mode, provenance
# =======================================================================================
class T1OfficialInput(Core):
    def official(self):
        path = HERE.parents[2] / "arena_agent" / "input.json"
        return path.read_bytes() if path.exists() else json.dumps(OFFICIAL_INPUT).encode()

    def test_official_input_gives_empty_targets(self):
        self.assertEqual(cli(self.official()), (0, b'{"targets": []}\n', b""))
        self.assertEqual(v2.decide(json.loads(self.official())), {"targets": []})

    def test_safe_mode_holds_pairs_closes_lone_legs_and_opens_nothing(self):
        u = Universe()
        self.assertEqual(self.run_plan(u.snapshot(), ALL_OFF)[2], {"targets": []})
        pair = [position_of(u.by_id[f"{BN}:C1USDT"], "1000"), position_of(u.by_id[f"{HL}:C1"], "-1000")]
        self.assertEqual(self.book_of(self.run_plan(u.snapshot(pair), ALL_OFF)[2]), {f"{BN}:C1USDT": "1000", f"{HL}:C1": "-1000"})
        lone = pair + [position_of(u.by_id[f"{BN}:T1USDT"], "50")]
        wire = self.run_plan(u.snapshot(lone), ALL_OFF)[2]
        self.assertEqual((wire.get("reduce_only"), self.book_of(wire)), (True, {f"{BN}:T1USDT": "0"}))

    def test_reused_core_is_the_gated_v1_text(self):
        v1 = HERE.parents[2] / "arena_agent" / "paper.py"
        if not v1.exists():
            self.skipTest("v1 core not next to this checkout")
        def defs(path):
            text = path.read_text(encoding="utf-8")
            return {n.name: ast.get_source_segment(text, n) for n in ast.parse(text).body
                    if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
        old, new = defs(v1), defs(SHELL)
        same = ["strict_loads", "scalar", "fresh", "canonical_symbol", "valid_spot_id", "valid_perpetual_id",
                "build_quotes", "_verify_leg", "predicted_funding", "cost", "spot_add_violations", "exposure",
                "check_default", "check_hedge_book", "check_require_hedge", "check_reduce_only", "encode_targets",
                "_reduce_group", "_truncate"]
        for name in same:
            self.assertEqual(new[name], old[name], name)
        self.assertEqual(new["amount"], old["amount"].replace("_Q18", "_Q96").replace("prec=60", "prec=140"))    # the one deliberate change in v2.2
        # v2.4: the v1 comparison itself, with its two products taken in the parser's precision
        self.assertEqual(new["breached"].replace("    with _exact():\n        return", "    return"), old["breached"])
        self.assertNotEqual(new["breached"], old["breached"])

    def test_standard_library_only_and_ascii_source(self):
        source = SHELL.read_text(encoding="utf-8")
        imported = {line.split()[1] for line in source.splitlines() if line.startswith(("import ", "from "))}
        self.assertEqual(imported, {"json", "math", "re", "sys", "decimal"})
        for word in ("open(", "print(", "socket", "urllib", "subprocess", "os.environ", "random"):
            self.assertNotIn(word, source)
        source.encode("ascii")

    def test_default_switchboard_is_b50(self):
        on = {name for name, cfg in v2.ENGINE_CONFIG.items() if cfg["enabled"]}
        self.assertEqual(on, {"X1A", "X2"})
        self.assertEqual(v2.BUDGET, {"total": D("0.50"), "anchor": D("0.45"), "alpha": D("0.50")})
        self.assertEqual((v2.ENGINE_CONFIG["X2"]["budget"], v2.ENGINE_CONFIG["X2"]["max_new"], v2.ENGINE_CONFIG["X2"]["tails"]), (0.35, 24, True))
        self.assertEqual((v2.ENGINE_CONFIG["X1A"]["budget"], v2.ENGINE_CONFIG["X1A"]["budget_max"]), (0.15, 0.25))
        self.assertEqual((v2.ENGINE_CONFIG["X2"]["pause_new_dd_bp"], v2.ENGINE_CONFIG["X1A"]["pause_new_dd_bp"]), (100, 160))


# =======================================================================================
# 2. Budgets, sizing, last gate (Wave 2 barbell kept as the B85 comparison budget)
# =======================================================================================
class T2Budgets(Core):
    def fill(self, u, cfg=LEGACY, budget=B85, **kw):
        st, decision, wire, log = self.run_plan(u.snapshot(**kw), cfg, budget)
        book = self.book_of(wire)
        return st, wire, book, st.equity - self.exact_cost(st, book), log

    def test_b85_comparison_book_fits_every_budget_after_exact_costs(self):
        u = Universe()
        st, wire, book, e_post, log = self.fill(u)
        self.assertEqual(set(wire), {"targets"})
        anchor, alpha, total = u.gross(book, u.anchor_ids), u.gross(book, u.alpha_ids), u.gross(book)
        self.assertLessEqual(anchor, D("0.45") * e_post)
        self.assertGreater(anchor, D("0.43") * E0)
        self.assertLessEqual(alpha, D("0.40") * e_post)
        self.assertGreater(alpha, D("0.26") * E0)
        self.assertLessEqual(total, D("0.85") * e_post)
        by_under = {}
        for key, qty in book.items():
            by_under.setdefault(u.by_id[key]["underlying"], []).append((key, D(qty)))
        for name, legs in by_under.items():
            gross = sum(abs(q) * D(u.by_id[k]["price"]) for k, q in legs)
            if name.startswith("u:s"):
                self.assertEqual(sum(q for _, q in legs), 0)
                self.assertLessEqual(gross, D("0.12") * e_post)
                self.assertGreater([q for k, q in legs if k.startswith("ibkr")][0], 0)
            elif name.startswith("u:c"):
                self.assertEqual(sum(q for _, q in legs), 0)
                self.assertLessEqual(gross, D("0.04") * e_post)             # LEGACY keeps the Wave 2 pair cap of 4%
                self.assertLess([q for k, q in legs if k.startswith(HL)][0], 0)
            else:
                self.assertTrue(name.startswith("u:t"), name)
                self.assertLessEqual(gross, D("0.04") * e_post)
                self.assertGreater(legs[0][1], 0)

    def test_extreme_costs_shrink_the_book_but_keep_it_legal(self):
        u = Universe(k="2000", s="3")
        st, wire, book, e_post, log = self.fill(u)
        self.assertTrue(book)
        self.assertLess(u.gross(book), D("0.02") * E0)
        for key, qty in book.items():
            cap = 5 if key in u.anchor_ids else (60 if ":C" in key else 10)
            self.assertLessEqual(v2.cost(D(qty), st.quotes[key]).impact_bp, cap)
        self.assertGreaterEqual(e_post, D("0.9702") * E0)

    def test_holding_is_an_exact_copy_hour_after_hour(self):
        u = Universe()
        first = u.snapshot()
        wire = self.run_plan(first, LEGACY, B85)[2]
        held = apply(first, wire)
        for _ in range(3):
            again = self.run_plan(held, LEGACY, B85)[2]
            self.assertEqual(set(again), {"targets"})
            self.assertEqual(self.book_of(again), self.book_of(wire))
            held = apply(held, again)

    def test_exact_quantity_survives_price_drift_inside_the_band(self):
        u = Universe()
        first = u.snapshot()
        wire = self.run_plan(first, LEGACY, B85)[2]
        drifted = apply(first, wire)
        for q in drifted["quotes"]:
            if q["underlying"] == "u:c1":
                q["price"] = "55"
        self.assertEqual(self.book_of(self.run_plan(drifted, LEGACY, B85)[2]), self.book_of(wire))
        for q in drifted["quotes"]:
            if q["underlying"] == "u:c1":
                q["price"] = "60"
        st, decision, trimmed, log = self.run_plan(drifted, LEGACY, B85)
        self.assertIs(trimmed.get("reduce_only"), True)
        self.assertEqual(set(self.book_of(trimmed)), {f"{BN}:C1USDT", f"{HL}:C1"})
        self.assertIn(("cut", "u:c1:name_cap_drift"), log)
        left = sum(abs(D(q)) * 60 for q in self.book_of(trimmed).values())
        self.assertLessEqual(left, D("0.04") * E0)
        self.assertGreater(left, D("0.039") * E0)

    def test_x1a_stretches_only_into_room_nobody_else_is_entitled_to(self):
        u = Universe()
        many = config(X1A=dict(max_new=4), X2=dict(enabled=False))
        # X2 off: nothing is reserved, X1A may go to its 25% maximum
        st, decision, wire, log = self.run_plan(u.snapshot(), many)
        alone = u.gross(self.book_of(wire))
        self.assertLessEqual(alone, D("0.25") * E0)
        self.assertGreater(alone, D("0.235") * E0)
        # X2 on and running: its 35% stays reserved, X1A keeps to its 15% base
        both = config(X1A=dict(max_new=4))
        st, decision, wire, log = self.run_plan(u.snapshot(), both)
        book = self.book_of(wire)
        x1a = u.gross(book, {k for k in book if ":C" in k})
        self.assertLessEqual(x1a, D("0.15") * E0)
        self.assertGreater(x1a, D("0.14") * E0)
        # X2 paused by the yellow light and holding nothing: its reservation is released
        st, decision, wire, log = self.run_plan(u.snapshot(equity="9895000"), both)
        book = self.book_of(wire)
        self.assertIn(("X2", "paused:drawdown_level"), log)
        self.assertFalse(any(":P" in k for k in book))
        self.assertGreater(u.gross(book), D("0.235") * D("9895000"))
        self.assertLessEqual(u.gross(book), D("0.25") * D("9895000"))

    def test_total_and_sleeve_budgets_each_bind_on_their_own(self):
        u = Universe(funding_step="0.000005")
        for budget, cap in (({"total": D("0.30"), "anchor": D("0.45"), "alpha": D("0.50")}, "0.30"),
                            ({"total": D("0.50"), "anchor": D("0.45"), "alpha": D("0.20")}, "0.20")):
            st, decision, wire, log = self.run_plan(u.snapshot(), None, budget)
            book = self.book_of(wire)
            with self.subTest(cap=cap):
                self.assertLessEqual(u.gross(book), D(cap) * (st.equity - self.exact_cost(st, book)))
                self.assertGreater(u.gross(book), (D(cap) - D("0.01")) * E0)
                self.assertTrue(any(":P" in k for k in book) and any(":C" in k for k in book))

    def test_entries_need_fresh_aligned_open_quotes_and_usable_risk_inputs(self):
        def market(bn_age=1000, hl_age=1000, **hl_extra):
            return [perp(f"{BN}:C1USDT", "u:c1", "50", pred="0", age=bn_age),
                    perp(f"{HL}:C1", "u:c1", "50", pred="0.0003", age=hl_age, **hl_extra)]
        opens = lambda snapshot: bool(self.run_plan(snapshot, ONLY_X1A)[2]["targets"])
        self.assertTrue(opens(snap((), market())))
        self.assertTrue(opens(snap((), market(50_000, 50_000))))
        self.assertFalse(opens(snap((), market(50_001, 50_001))))
        self.assertTrue(opens(snap((), market(4_000, 1_000))))
        self.assertFalse(opens(snap((), market(4_001, 1_000))))
        self.assertFalse(opens(snap((), market(close_only=True))))
        self.assertFalse(opens(snap((), market(), peak=None)))
        self.assertFalse(opens(snap((), market(), equity="10000001")))
        self.assertFalse(opens(snap((), market(), equity="9840000")))

    def test_unowned_holdings_follow_the_ladder_as_alpha(self):
        quotes = [perp(f"{HL}:C1", "u:c1", "50"), perp(f"{HL}:xyz:C1", "u:c1", "50")]
        held = [position_of(quotes[0], "1000"), position_of(quotes[1], "-1000")]
        self.assertEqual(self.book_of(self.run_plan(snap(held, quotes), config())[2]), {f"{HL}:C1": "1000", f"{HL}:xyz:C1": "-1000"})
        wire = self.run_plan(snap(held, quotes, equity="9840000"), config())[2]
        self.assertEqual(self.book_of(wire), {f"{HL}:C1": "500", f"{HL}:xyz:C1": "-500"})
        wire = self.run_plan(snap(held, quotes, equity="9785000"), config())[2]
        self.assertEqual(self.book_of(wire), {f"{HL}:C1": "0", f"{HL}:xyz:C1": "0"})

    def test_platform_gross_bound_is_not_a_band(self):
        quotes = [perp(f"{HL}:C1", "u:c1", "50"), perp(f"{HL}:xyz:C1", "u:c1", "50")]
        held = [position_of(quotes[0], "99000"), position_of(quotes[1], "-99000")]
        roomy = {"total": D("0.95"), "anchor": D("0.45"), "alpha": D("0.95")}      # a budget whose own band ends past 98%
        st, decision, wire, log = self.run_plan(snap(held, quotes), ALL_OFF, roomy)
        self.assertIs(wire.get("reduce_only"), True)
        left = sum(abs(D(q)) * 50 for q in self.book_of(wire).values())
        e_post = st.equity - self.exact_cost(st, self.book_of(wire))
        self.assertLessEqual(left, D("0.98") * e_post)
        self.assertGreater(left, D("0.95") * e_post)
        self.assertIn(("cut", "u:c1:platform_gross"), log)

    def test_held_book_past_the_total_budget_band_is_brought_back(self):
        quotes = [perp(f"{HL}:C1", "u:c1", "50"), perp(f"{HL}:xyz:C1", "u:c1", "50")]
        inside = [position_of(quotes[0], "57000"), position_of(quotes[1], "-57000")]       # 57%: over 50%, inside the 15% band
        self.assertEqual(self.book_of(self.run_plan(snap(inside, quotes), ALL_OFF)[2]), {f"{HL}:C1": "57000", f"{HL}:xyz:C1": "-57000"})
        outside = [position_of(quotes[0], "58000"), position_of(quotes[1], "-58000")]      # 58%: past the band
        st, decision, wire, log = self.run_plan(snap(outside, quotes), ALL_OFF)
        self.assertIn(("cut", "u:c1:total_cap_drift"), log)
        left = sum(abs(D(q)) * 50 for q in self.book_of(wire).values())
        self.assertLessEqual(left, D("0.50") * E0)
        self.assertGreater(left, D("0.495") * E0)

    def test_entry_cost_may_not_carry_the_account_into_the_engines_pause_level(self):
        u = Universe()
        only_x4 = ALL_OFF | {"X4": dict(config()["X4"], enabled=True, venues=(BN,))}
        st, decision, wire, log = self.run_plan(u.snapshot(equity="9900000.01"), only_x4)
        self.assertEqual(wire, {"targets": []})
        self.assertTrue(any(note.endswith("cost_would_reach_pause_level") for _, note in log))
        self.assertTrue(self.run_plan(u.snapshot(equity="9901000"), only_x4)[2]["targets"])
        late = ALL_OFF | {"X1A": dict(config()["X1A"], pause_new_dd_bp=215)}
        self.assertEqual(self.run_plan(u.snapshot(equity="9840000"), late)[2], {"targets": []})
        self.assertTrue(self.run_plan(u.snapshot(equity="9850000"), late)[2]["targets"])

    def test_no_engine_can_add_spot(self):
        spot_quote = {"instrument": f"{BN}:spot:C1USDT", "venue": BN, "underlying": "u:c1", "market": "spot", "price": "50",
                      "bid": "49.99", "ask": "50.01", "fee_bps": "10", "slippage_bps": "1", "impact_bps_per_million": "1",
                      "price_source": "datahub", "as_of_ms": NOW - 1000, "volume_24h_usd": "900000000", "volume_end_ms": NOW - 60000}
        st = self.state(snap((), [spot_quote, perp(f"{BN}:C1USDT", "u:c1", "50")]))
        adapter = v2.X1ADislocation(config()["X1A"])
        proposal = v2.Proposal("u:c1", {f"{BN}:spot:C1USDT": 1, f"{BN}:C1USDT": -1}, 9.0, edge_bp=500.0)
        self.assertEqual(v2.size_proposal(adapter, proposal, v2.Usage(), v2.Ctx(st, config(), 0), D(1500000)), (None, "spot_add_disabled"))

    def test_missing_impact_field_blocks_an_add(self):
        u = Universe()
        for q in u.quotes:
            q.pop("impact_bps_per_million")
        st, wire, book, e_post, log = self.fill(u)
        self.assertEqual(wire, {"targets": []})
        self.assertTrue(any(note.endswith("missing_cost_field") for _, note in log))

    def test_last_gate_refuses_gross_above_post_cost_equity_and_cost_across_the_line(self):
        u = Universe()
        st = self.state(u.snapshot())
        too_big = v2.Decision({f"{BN}:T1USDT": D(495000)}, changed={f"{BN}:T1USDT"})
        with self.assertRaises(v2.NoSafeDecision) as caught:
            v2.finalize(too_big, st)
        self.assertEqual(caught.exception.reason, "gross_above_post_cost_equity")
        thin = Universe(k="2000", s="3")
        st = self.state(thin.snapshot(equity="9705000"))
        costly = v2.Decision({f"{BN}:T1USDT": D(12000)}, changed={f"{BN}:T1USDT"})
        with self.assertRaises(v2.NoSafeDecision) as caught:
            v2.finalize(costly, st)
        self.assertEqual(caught.exception.reason, "cost_crosses_line")


# =======================================================================================
# 3. The ladder and the independent pause switches
# =======================================================================================
class T3Ladder(Core):
    def setUp(self):
        super().setUp()
        self.u = Universe()
        first = self.u.snapshot()
        self.full = apply(first, self.run_plan(first, LEGACY, B85)[2])
        self.full_book = {p["instrument"]: p["quantity"] for p in self.full["account"]["positions"]}

    def at(self, equity, snapshot=None):
        snapshot = copy.deepcopy(snapshot or self.full)
        snapshot["account"]["equity"] = snapshot["account"]["cash"] = equity
        return snapshot

    def test_tier_boundaries(self):
        peak = D(10000000)
        for equity, tier in (("9900000.01", 0), ("9900000", 1), ("9840000.01", 1), ("9840000", 2), ("9785000.01", 2),
                             ("9785000", 3), ("9755000.01", 3), ("9755000", 4), ("9690000", 4)):
            with self.subTest(equity=equity):
                self.assertEqual(v2.ladder_tier(D(equity), peak), tier)
        self.assertEqual(v2.ladder_tier(D(1), None), 0)

    def test_yellow_pauses_trend_entries_but_not_the_neutral_sleeve_or_the_anchor(self):
        for equity, x4_opens in (("9910000", True), ("9900000", False), ("9845000", False)):
            with self.subTest(equity=equity):
                st, decision, wire, log = self.run_plan(self.at(equity, self.u.snapshot()), LEGACY, B85)
                book = self.book_of(wire)
                self.assertEqual(any(":T" in k for k in book), x4_opens)
                self.assertTrue(any(":C" in k for k in book))
                self.assertTrue(any(k.startswith("ibkr") for k in book))
                self.assertEqual(("X4", "paused:drawdown_level") in log, not x4_opens)
                self.assertNotIn(("X1A", "paused:drawdown_level"), log)

    def test_b50_yellow_pauses_x2_and_leaves_x1a(self):
        st, decision, wire, log = self.run_plan(self.u.snapshot(equity="9900000"), config())
        book = self.book_of(wire)
        self.assertIn(("X2", "paused:drawdown_level"), log)
        self.assertFalse(any(":P" in k for k in book))
        self.assertTrue(any(":C" in k for k in book))
        st, decision, wire, log = self.run_plan(self.u.snapshot(equity="9840000"), config())       # orange: X1A stops too
        self.assertEqual(wire, {"targets": []})

    def test_yellow_keeps_existing_positions_at_exact_quantity(self):
        wire = self.run_plan(self.at("9870000"), LEGACY, B85)[2]
        self.assertEqual(self.book_of(wire), self.full_book)
        self.assertEqual(set(wire), {"targets"})

    def test_orange_halves_alpha_every_call_and_leaves_the_anchor(self):
        st, decision, wire, log = self.run_plan(self.at("9840000"), LEGACY, B85)
        self.assertIs(wire.get("reduce_only"), True)
        cut = self.book_of(wire)
        self.assertEqual(set(cut), self.u.alpha_ids & set(self.full_book))
        for key, qty in cut.items():
            self.assertEqual(D(qty), v2._truncate(D(self.full_book[key]) / 2))
        again = self.run_plan(apply(self.at("9840000"), wire), LEGACY, B85)[2]
        for key, qty in self.book_of(again).items():
            self.assertEqual(D(qty), v2._truncate(v2._truncate(D(self.full_book[key]) / 2) / 2))

    def test_red_closes_alpha_and_caps_the_anchor_at_20_percent(self):
        st, decision, wire, log = self.run_plan(self.at("9785000"), LEGACY, B85)
        self.assertIs(wire.get("reduce_only"), True)
        left = dict(self.full_book)
        left.update(self.book_of(wire))
        self.assertEqual(self.u.gross(left, self.u.alpha_ids), 0)
        anchor = self.u.gross(left, self.u.anchor_ids)
        e_post = st.equity - self.exact_cost(st, left)
        self.assertLessEqual(anchor, D("0.20") * e_post)
        self.assertGreater(anchor, D("0.19") * e_post)
        for i in range(1, 5):
            self.assertEqual(D(left[f"ibkr:usequity:{1000 + i}"]), -D(left[f"{HL}:xyz:S{i}"]))

    def test_lock_closes_everything_when_the_exit_is_affordable(self):
        st, decision, wire, log = self.run_plan(self.at("9755000"), LEGACY, B85)
        self.assertIs(wire.get("reduce_only"), True)
        self.assertEqual(set(self.book_of(wire)), set(self.full_book))
        self.assertEqual(set(self.book_of(wire).values()), {"0"})

    def test_engine_open_loss_pauses_that_engine_only(self):
        u = self.u
        held = [position_of(u.by_id[f"{BN}:T{i}USDT"], "10000", unrealized_pnl="-25000") for i in (1, 2, 3)]
        cfg = ALL_OFF | {"X4": dict(config()["X4"], enabled=True, max_names=6, venues=(BN,)), "X1A": dict(config()["X1A"], max_new=4),
                         "X3": dict(config()["X3"], enabled=True)}
        extra = [perp(f"{BN}:T9USDT", "u:t9", "20")]
        marks = dict(u.marks, **{f"{BN}:T9USDT": frames("20", 0.002)})
        st, decision, wire, log = self.run_plan(snap(held, u.quotes + extra, recent_marks=marks), cfg, B85)
        book = self.book_of(wire)
        self.assertIn(("X4", "paused:engine_open_loss"), log)
        self.assertNotIn(f"{BN}:T9USDT", book)
        self.assertEqual(book[f"{BN}:T1USDT"], "10000")
        self.assertTrue(any(":C" in k for k in book))
        self.assertTrue(any(k.startswith("ibkr") for k in book))
        two = snap(held[:2], u.quotes + extra, recent_marks=marks)
        self.assertIn(f"{BN}:T9USDT", self.book_of(self.run_plan(two, cfg, B85)[2]))

    def test_trade_loss_budget_closes_that_trade(self):
        u = self.u
        held = [position_of(u.by_id[f"{BN}:T1USDT"], "10000", unrealized_pnl="-30000"),
                position_of(u.by_id[f"{BN}:T2USDT"], "10000", entry_price="23.1"),
                position_of(u.by_id[f"{BN}:T3USDT"], "10000", entry_price="22.9")]
        cfg = ALL_OFF | {"X4": dict(config()["X4"], enabled=True)}
        st, decision, wire, log = self.run_plan(snap(held, u.quotes, recent_marks=u.marks), cfg)
        book = self.book_of(wire)
        self.assertEqual((wire.get("reduce_only"), book), (True, {f"{BN}:T1USDT": "0", f"{BN}:T2USDT": "0"}))
        self.assertIn(("cut", "u:t1:loss_budget"), log)


# =======================================================================================
# 4. recent_marks: present, absent, partial (X4 switched on for these)
# =======================================================================================
class T4RecentMarks(Core):
    X4_ON = ALL_OFF | {"X4": dict(config()["X4"], enabled=True, venues=(BN,), max_new=3)}

    def test_tools_on_clean_frames(self):
        u = Universe()
        st = self.state(u.snapshot())
        series = v2.mark_series(st, f"{BN}:T1USDT")
        self.assertEqual(len(series), 26)
        z, vol, span = v2.momentum_z(series)
        self.assertGreater(z, 1.5)
        self.assertAlmostEqual(span, 24.5 - 1000 / HOUR, places=6)

    def test_absent_marks_are_silent(self):
        u = Universe()
        self.assertIsNone(v2.mark_series(self.state(u.snapshot(marks=False)), f"{BN}:T1USDT"))
        self.assertEqual(self.run_plan(u.snapshot(marks=False), self.X4_ON)[2], {"targets": []})
        self.assertEqual(cli(u.snapshot(marks=False))[::2], (0, b""))
        held = [position_of(u.by_id[f"{BN}:T1USDT"], "5000")]
        wire = self.run_plan(snap(held, u.quotes), self.X4_ON)[2]
        self.assertEqual(self.book_of(wire), {f"{BN}:T1USDT": "5000"})                     # kept, not dumped

    def test_partial_and_broken_frames(self):
        u = Universe()
        key = f"{BN}:T1USDT"
        good = u.marks[key]
        junk = [7, {"as_of_ms": "x"}, {"as_of_ms": NOW + 5, "observed_ms": NOW + 9, "price": "1"},
                {"as_of_ms": NOW - 5, "observed_ms": NOW - 9, "price": "1"}, {"as_of_ms": NOW - 50, "observed_ms": NOW - 40, "price": "NaN"}]
        for label, series, opens in (
            ("every other hour", good[::2] + good[-1:], False),
            ("three hours missing", good[:10] + good[13:], True),
            ("only six hours", good[-6:], False),
            ("garbage mixed in", junk + good[4:], True),
            ("more than 25 frames", good + [{"as_of_ms": NOW - 5, "observed_ms": NOW - 4, "price": "1"}] * 9, True),
            ("not a list", "frames", False),
        ):
            with self.subTest(label=label):
                marks = dict(u.marks, **{key: series})
                wire = self.run_plan(snap((), u.quotes, recent_marks=marks), self.X4_ON)[2]
                self.assertEqual(key in self.book_of(wire), opens)
                if opens:
                    self.assertGreater(D(self.book_of(wire)[key]), 0)
                self.assertEqual(cli(snap((), u.quotes, recent_marks=marks))[0], 0)
        for junk_marks in ("garbage", [], 5, {"x": None}):
            self.assertEqual(cli(snap((), u.quotes, recent_marks=junk_marks))[0], 0)

    def test_x4_is_off_by_default_so_no_unstopped_directional_leg_is_opened(self):
        u = Universe()
        self.assertFalse(v2.ENGINE_CONFIG["X4"]["enabled"])
        st, decision, wire, log = self.run_plan(u.snapshot())                              # strong trends are on offer
        book = self.book_of(wire)
        self.assertFalse(any(":T" in k for k in book))
        self.assertFalse(any(name == "X4" for name, _ in log))
        # every single-leg position the default book does hold belongs to X2 and is sized by its own limit
        lone = {k: D(q) for k, q in book.items() if ":P" in k}
        self.assertTrue(lone)
        self.assertLessEqual(max(abs(q) * 10 for q in lone.values()), D("0.02") * E0)
        self.assertEqual(sum(1 for q in lone.values() if q > 0), sum(1 for q in lone.values() if q < 0))
        # a single leg on Hyperliquid has no owner in the default book: closed, whatever its trend
        stray = [position_of(u.by_id[f"{HL}:C1"], "4000")]
        wire = self.run_plan(u.snapshot(stray, equity="9840000"))[2]
        self.assertEqual((wire.get("reduce_only"), self.book_of(wire)), (True, {f"{HL}:C1": "0"}))
        # switching it on is an explicit act, and then the gap is charged before entry
        on = ALL_OFF | {"X4": dict(config()["X4"], enabled=True, venues=(BN,))}
        self.assertTrue(any(":T" in k for k in self.book_of(self.run_plan(u.snapshot(), on)[2])))


# =======================================================================================
# 5. Missing prices and forced reductions
# =======================================================================================
class T5Degraded(Core):
    def setUp(self):
        super().setUp()
        self.u = Universe()
        self.pair = [position_of(self.u.by_id[f"{BN}:C1USDT"], "1000"), position_of(self.u.by_id[f"{HL}:C1"], "-1000")]

    def test_reduce_only_required_shrinks_pairs_together_and_opens_nothing(self):
        rc, out, err = cli(self.u.snapshot(self.pair, reduce_only_required=True))
        self.assertEqual((rc, err), (0, b""))
        wire = json.loads(out)
        self.assertEqual({k: v for k, v in wire.items() if k != "targets"}, {"reduce_only": True})
        self.assertEqual(self.book_of(wire), {f"{BN}:C1USDT": "900", f"{HL}:C1": "-900"})
        lone = self.pair + [position_of(self.u.by_id[f"{BN}:T1USDT"], "50")]
        wire = json.loads(cli(self.u.snapshot(lone, reduce_only_required=True))[1])
        self.assertEqual(self.book_of(wire), {f"{BN}:C1USDT": "900", f"{HL}:C1": "-900", f"{BN}:T1USDT": "0"})
        self.assertEqual(cli(self.u.snapshot((), reduce_only_required=True))[:2], (2, b""))

    def test_unpriced_holding_allows_only_balanced_cuts(self):
        ghost = [{"instrument": f"{HL}:ZZZ", "quantity": "3"}]
        wire = json.loads(cli(self.u.snapshot(self.pair + ghost))[1])
        self.assertEqual((wire.get("reduce_only"), self.book_of(wire)), (True, {f"{BN}:C1USDT": "900", f"{HL}:C1": "-900"}))
        lone = [position_of(self.u.by_id[f"{BN}:T1USDT"], "50")] + ghost
        rc, out, err = cli(self.u.snapshot(lone))
        self.assertEqual((rc, out), (2, b""))
        self.assertEqual(err.splitlines(), [b"paper: no_safe_decision: no_legal_reduction"])

    def test_forced_cut_grows_with_the_ladder(self):
        for equity, kept in (("10000000", "900"), ("9840000", "500"), ("9785000", "0"), ("9755000", "0")):
            with self.subTest(equity=equity):
                wire = json.loads(cli(self.u.snapshot(self.pair, equity=equity, reduce_only_required=True))[1])
                self.assertEqual(self.book_of(wire)[f"{BN}:C1USDT"], kept)

    def test_malformed_input_leaves_stdout_empty(self):
        text = json.dumps(self.u.snapshot(self.pair))
        for payload in (b"", b"[]", text[:-1].encode(), text.replace('"version": 1', '"version": 1, "version": 1').encode(),
                        text.replace('"10000000"', "NaN", 1).encode(), b"\xff\xfe"):
            rc, out, err = cli(payload)
            self.assertNotEqual(rc, 0)
            self.assertEqual(out, b"")
            self.assertEqual(len(err.splitlines()), 1)


# =======================================================================================
# 6. Stateless hysteresis, X1A reading, N*, anchor
# =======================================================================================
class T6Hysteresis(Core):
    def test_helper_truth_table(self):
        h = v2.hysteresis
        self.assertEqual([h(False, x, 1.0, 0.3) for x in (0.99, 1.0, 5.0, None)], ["idle", "open", "open", "idle"])
        self.assertEqual([h(True, x, 1.0, 0.3) for x in (5.0, 0.99, 0.3, 0.29, -2.0, None)], ["hold", "hold", "hold", "exit", "exit", "hold"])

    def pair_market(self, hl_bp_h):
        rate = str(D(str(hl_bp_h)) / 10000)
        return [perp(f"{BN}:C1USDT", "u:c1", "50", pred="0"), perp(f"{HL}:C1", "u:c1", "50", pred=rate)]

    def test_no_flapping_around_the_thresholds(self):
        positions, trades, sizes = [], [], []
        for edge in (0.6, 0.99, 1.2, 0.8, 0.5, 0.31, 0.3, 0.29, 0.8, 0.99, 1.0, 0.4):
            snapshot = snap(positions, self.pair_market(edge))
            wire = self.run_plan(snapshot, ONLY_X1A)[2]
            before = {p["instrument"]: p["quantity"] for p in positions}
            positions = apply(snapshot, wire)["account"]["positions"]
            after = {p["instrument"]: p["quantity"] for p in positions}
            trades.append(before != after)
            sizes.append(after.get(f"{BN}:C1USDT"))
        self.assertEqual(trades, [False, False, True, False, False, False, False, True, False, False, True, False])
        self.assertEqual(len(set(sizes[2:7])), 1)
        self.assertIsNone(sizes[7])
        self.assertIsNone(sizes[9])

    def test_external_signal_overrides_and_can_block(self):
        quotes = [perp(f"{BN}:C1USDT", "u:c1", "50"), perp(f"{HL}:C1", "u:c1", "50")]
        self.assertEqual(self.run_plan(snap((), quotes), ONLY_X1A)[2], {"targets": []})
        wire = self.run_plan(snap((), quotes, signals={"x1a": {"u:c1": {"diff_bp_h": 1.4}}}), ONLY_X1A)[2]
        book = self.book_of(wire)
        self.assertLess(D(book[f"{BN}:C1USDT"]), 0)
        self.assertGreater(D(book[f"{HL}:C1"]), 0)
        cooled = snap((), quotes, signals={"x1a": {"u:c1": {"diff_bp_h": 1.4}}, "blocked_until_ms": {"u:c1": NOW + 1}})
        self.assertEqual(self.run_plan(cooled, ONLY_X1A)[2], {"targets": []})
        for junk in ("x", [], {"x1a": "y"}, {"x1a": {"u:c1": {"diff_bp_h": True}}}, {"x1a": {"u:c1": {"diff_bp_h": "9"}}}):
            self.assertEqual(self.run_plan(snap((), quotes, signals=junk), ONLY_X1A)[2], {"targets": []})

    def test_nstar_sizes_a_thin_edge_below_the_caps(self):
        quotes = [perp(f"{BN}:C1USDT", "u:c1", "50", k="50"), perp(f"{HL}:C1", "u:c1", "50", k="100")]
        st = self.state(snap((), quotes))
        legs = [st.quotes[f"{BN}:C1USDT"], st.quotes[f"{HL}:C1"]]
        self.assertEqual(v2.nstar_usd(60.0, legs), (D(60) - 23) / (2 * 3 * D(150) / D(1000000)))
        self.assertEqual(v2.nstar_usd(23.0, legs), 0)
        wire = self.run_plan(snap((), quotes, signals={"x1a": {"u:c1": {"diff_bp_h": -2.5}}}), ONLY_X1A)[2]
        size = D(self.book_of(wire)[f"{BN}:C1USDT"]) * 50
        self.assertEqual(size, v2._truncate(D("41111.111111") * D("0.98") / 50) * 50)

    def test_anchor_hysteresis_on_predicted_funding(self):
        cfg = ALL_OFF | {"X3": dict(config()["X3"], enabled=True)}
        def market(rate):
            mapped = perp(f"{HL}:xyz:S1", "u:s1-us", "200", pred=rate) if rate is not None else perp(f"{HL}:xyz:S1", "u:s1-us", "200")
            return [mapped, proxy(1001, mapped)]
        self.assertEqual(self.run_plan(snap((), market("0.00004")), cfg, B85)[2], {"targets": []})
        self.assertEqual(self.run_plan(snap((), market(None)), cfg, B85)[2], {"targets": []})
        opened = snap((), market("0.00005"))
        wire = self.run_plan(opened, cfg, B85)[2]
        self.assertEqual(len(wire["targets"]), 2)
        held = apply(opened, wire)["account"]["positions"]
        for rate, kept in (("0.00001", True), ("-0.00005", True), (None, True), ("-0.00006", False)):
            with self.subTest(rate=rate):
                self.assertEqual(not self.run_plan(snap(held, market(rate)), cfg, B85)[2].get("reduce_only"), kept)

    def test_anchor_reads_carry_per_hour_and_needs_a_traded_mapped_contract(self):
        cfg = ALL_OFF | {"X3": dict(config()["X3"], enabled=True)}
        def market(symbol, rate, nxt, **kw):
            mapped = perp(f"{BN}:{symbol}", "u:x-us", "200", pred=rate, nxt_hour=nxt, **kw)
            return [mapped, proxy(1001, mapped)]
        opens = lambda quotes, c=cfg: len(self.run_plan(snap((), quotes), c, B85)[2]["targets"])
        self.assertEqual(opens(market("NVDAUSDT", "0.0004", 24)), 2)                         # 8h contract: 4 bp a settlement is 0.5 bp/h
        self.assertEqual(opens(market("NVDAUSDT", "0.00039", 24)), 0)
        self.assertEqual(opens(market("SOXLUSDT", "0.00005", 19)), 2)                        # 1h contract: 0.5 bp every hour
        self.assertEqual(opens(market("ZZAUDITUSDT", "0.01", 20)), 0)                        # interval unknown: no reading, nothing opened
        self.assertEqual(opens(market("NVDAUSDT", "0.0004", 24, vol="4999999")), 0)          # the ACN case: a mapped contract nobody trades
        self.assertEqual(opens(market("NVDAUSDT", "0.0004", 24, vol=None)), 0)
        # the other side stays behind its switch: funding pays longs, long perpetual / short proxy
        self.assertEqual(opens(market("SOXLUSDT", "-0.0014", 19)), 0)
        both_ways = ALL_OFF | {"X3": dict(config()["X3"], enabled=True, allow_short_proxy=True)}
        wire = self.run_plan(snap((), market("SOXLUSDT", "-0.0014", 19)), both_ways, B85)[2]
        book = self.book_of(wire)
        self.assertGreater(D(book[f"{BN}:SOXLUSDT"]), 0)
        self.assertEqual(D(book["ibkr:usequity:1001"]), -D(book[f"{BN}:SOXLUSDT"]))


# =======================================================================================
# 7. Model hook: off by default, contract-correct when switched on
# =======================================================================================
class T7ModelHook(Core):
    def test_off_by_default(self):
        self.assertFalse(v2.MODEL_HOOK_ENABLED)
        u = Universe()
        for snapshot in (u.snapshot(), u.snapshot(model_response={"choice": "risk_off"})):
            rc, out, err = cli(snapshot)
            self.assertEqual((rc, err), (0, b""))
            self.assertIn("targets", json.loads(out))
            self.assertNotIn(b"model_request", out)

    def test_contract_when_enabled(self):
        u = Universe()
        with mock.patch.object(v2, "MODEL_HOOK_ENABLED", True):
            first = v2.run(json.dumps(u.snapshot()))
            request = json.loads(first)["model_request"]
            self.assertEqual((set(json.loads(first)), request["model"]), ({"model_request"}, "default"))
            self.assertTrue(0 < len(request["prompt"].encode()) <= 2048 and 2 <= len(set(request["choices"])) == len(request["choices"]) <= 8)
            self.assertLessEqual(len(first), 4096)
            ids = lambda extra: {row["instrument"] for row in json.loads(v2.run(json.dumps(u.snapshot(**extra)), LEGACY, B85))["targets"]}
            on, off, odd = (ids({"model_response": {"choice": c}}) for c in ("risk_on", "risk_off", "anything"))
            self.assertTrue(on & u.alpha_ids)
            self.assertFalse(off & u.alpha_ids)
            self.assertTrue(off & u.anchor_ids)
            self.assertEqual(odd, off)
            pair = [position_of(u.by_id[f"{BN}:C1USDT"], "1000"), position_of(u.by_id[f"{HL}:C1"], "-1000")]
            self.assertIs(json.loads(v2.run(json.dumps(u.snapshot(pair, reduce_only_required=True)))).get("reduce_only"), True)


# =======================================================================================
# 8. Wave 2.5 (1): account scalars with 22 decimals
# =======================================================================================
class T8Decimals(Core):
    RAW = {"cash": "9999873.4411029384756102938475", "equity": "9999873.4411029384756102938475",
           "pnl": "-126.5588970615243897061525", "peak": "10000000.0000000000000000000000",
           "drawdown": "0.0000126558897061524389706152"}

    def raw_account(self, u, positions=()):
        snapshot = u.snapshot(positions)
        snapshot["account"].update(self.RAW)
        return snapshot

    def test_raw_22_decimal_account_parses_without_normalisation(self):
        self.assertTrue(all(len(v.split(".")[1]) >= 22 for v in self.RAW.values()))
        snapshot = snap((), real_pool()[1])                                      # real names: the subprocess has only the shipped table
        snapshot["account"].update(self.RAW)
        st = self.state(snapshot)
        self.assertEqual(st.equity, D(self.RAW["equity"]))                       # exact, digit for digit
        self.assertEqual(st.peak, D(10000000))
        src_x5 = SHELL.read_text(encoding="utf-8").replace(
            '"ROOF": dict(enabled=True,', '"ROOF": dict(enabled=False,'
        ).replace(
            '"SEED": dict(enabled=True,', '"SEED": dict(enabled=False,'
        ).replace(
            '"X5": dict(enabled=False, sleeve="alpha", budget=0.10,', '"X5": dict(enabled=True, sleeve="alpha", budget=0.10,'
        )
        done = run_source(src_x5, json.dumps(snapshot).encode())
        rc, out, err = done.returncode, done.stdout, done.stderr
        self.assertEqual((rc, err), (0, b""))
        rows = json.loads(out)["targets"]
        self.assertEqual(len(rows), 20)
        for row in rows:                                                         # what we size is still cut to six decimals
            self.assertLessEqual(len(row["quantity"].partition(".")[2]), 6)

    def test_precision_edges(self):
        self.assertEqual(v2.amount("0." + "0" * 95 + "1"), D("1e-96"))
        self.assertEqual(v2.amount("999999999999999999." + "9" * 96), D("999999999999999999." + "9" * 96))
        live = long_decimal("10004339", "094910440853", "588259306411", *TAIL)                 # 43 decimals, as the live account returned
        self.assertEqual((len(live.partition(".")[2]), str(v2.amount(live))), (43, live))
        for bad in ("0." + "0" * 96 + "1", "1000000000000000000", "1e18", "NaN", "Infinity", "1_0", " 1", ""):
            with self.subTest(bad=bad):
                self.assertRaises(v2.InputError, v2.amount, bad)
        with v2.localcontext(v2.Context(prec=6)):                                # exact whatever the caller's precision
            self.assertEqual(v2.amount(self.RAW["equity"]), D(self.RAW["equity"]))

    def test_a_22_decimal_holding_is_copied_digit_for_digit(self):
        u = Universe()
        long_q, short_q = "1000.1234567890123456789012", "-1000.1234567890123456789012"
        pair = [position_of(u.by_id[f"{BN}:C1USDT"], long_q), position_of(u.by_id[f"{HL}:C1"], short_q)]
        rc, out, err = cli(self.raw_account(u, pair))
        self.assertEqual((rc, err), (0, b""))
        book = self.book_of(json.loads(out))
        self.assertEqual((book[f"{BN}:C1USDT"], book[f"{HL}:C1"]), (long_q, short_q))


# =======================================================================================
# 9. Wave 2.5 (2): Binance funding interval, three layers
# =======================================================================================
class T9Intervals(Core):
    def interval(self, key, nxt_hour=None, signals=None, pred="0.0001", underlying="u:x"):
        raw = perp(key, underlying, "10", pred=pred, nxt_hour=nxt_hour)
        st = self.state(snap((), [raw], **({"signals": signals} if signals is not None else {})))
        return v2.bn_interval(st.quotes[key], st)

    def test_embedded_table(self):
        self.assertEqual((len(v2._BN_1H), len(v2._BN_4H), len(v2._BN_8H)), (15, 463, 356))
        self.assertEqual(len(REAL_INTERVALS), 834)
        self.assertEqual(len(v2.BN_INTERVAL_H), 834 + len(SYNTHETIC_4H))         # the in-process copy carries the fixtures' names too
        self.assertEqual(self.interval(f"{BN}:INITUSDT", 20), (4, "table"))
        self.assertEqual(self.interval(f"{BN}:SOXLUSDT", 19), (1, "table"))
        self.assertEqual(self.interval(f"{BN}:NVDAUSDT", 24), (8, "table"))                      # 00:00 tomorrow, 5.5h away
        self.assertEqual(self.interval(f"{BN}:BTCUSDT", 24), (8, "table"))
        self.assertEqual(self.interval(f"{BN}:ADAUSDT", 24), (8, "table"))                       # same coin, two contracts, two clocks
        self.assertEqual(self.interval(f"{BN}:ADAUSDC", 20), (4, "table"))
        self.assertEqual(self.interval(f"{BN}:INITUSDT", 20, pred=None), (4, "table"))           # the table needs no prediction
        path = HERE.parent / "codex2_x2_x3" / "bn_intervals_verified.json"
        if path.exists():
            source = json.loads(path.read_text(encoding="utf-8"))
            for hours in (1, 4, 8):
                self.assertEqual(sorted(k for k, v in REAL_INTERVALS.items() if v == hours), sorted(source[f"interval_{hours}h"]))

    def test_a_symbol_outside_the_table_is_unknown_and_the_settlement_hour_is_not_a_guess(self):
        self.assertNotIn("QQQQUSDT", v2.BN_INTERVAL_H)
        self.assertIs(v2.INTERVAL_MODULO_FALLBACK, False)                                        # v2.2: off
        for hour in (19, 20, 21, 24, 28, 32, None):
            self.assertEqual(self.interval(f"{BN}:QQQQUSDT", hour, pred=None if hour is None else "0.0001"), (None, "unknown"))
        self.assertEqual(self.interval(f"{BN}:INITUSDT", 20), (4, "table"))
        with mock.patch.object(v2, "INTERVAL_MODULO_FALLBACK", True):                            # the old third layer, kept behind the switch
            self.assertEqual(self.interval(f"{BN}:QQQQUSDT", 19), (1, "next_funding_modulo"))    # 19:00 is not a multiple of 4
            self.assertEqual(self.interval(f"{BN}:QQQQUSDT", 20), (4, "next_funding_modulo"))    # multiple of 4, not of 8
            self.assertEqual(self.interval(f"{BN}:QQQQUSDT", 24), (None, "unknown"))             # multiple of 8: 1h, 4h or 8h
            self.assertEqual(self.interval(f"{BN}:QQQQUSDT", 32), (None, "unknown"))
            self.assertEqual(self.interval(f"{BN}:QQQQUSDT", pred=None), (None, "unknown"))      # no settlement time at all
            # a settlement further away than the interval it would imply is not that interval's next settlement
            self.assertEqual(self.interval(f"{BN}:QQQQUSDT", 21), (None, "unknown"))             # 2.5h away cannot be a 1h contract
            self.assertEqual(self.interval(f"{BN}:QQQQUSDT", 28), (None, "unknown"))             # 04:00 tomorrow, 9.5h away

    def test_signals_come_first_and_conflicts_are_refused(self):
        for key in (f"{BN}:QQQQUSDT", "QQQQUSDT", "u:x"):
            with self.subTest(key=key):
                self.assertEqual(self.interval(f"{BN}:QQQQUSDT", 24, {"bn_interval_h": {key: 8}}), (8, "signal"))
        self.assertEqual(self.interval(f"{BN}:INITUSDT", 19, {"bn_interval_h": {"INITUSDT": 1}}), (1, "signal"))     # over the table's 4h
        # a signal is held to the same check as the table: it must agree with the quote's own next settlement
        self.assertEqual(self.interval(f"{BN}:INITUSDT", 20, {"bn_interval_h": {"INITUSDT": 1}}), (None, "signal_conflicts_with_next_funding"))
        self.assertEqual(self.interval(f"{BN}:QQQQUSDT", 20, {"bn_interval_h": {"QQQQUSDT": 8}}), (None, "signal_conflicts_with_next_funding"))
        self.assertEqual(self.interval(f"{BN}:QQQQUSDT", 20, {"bn_interval_h": {"QQQQUSDT": 4}}), (4, "signal"))
        self.assertEqual(self.interval(f"{BN}:QQQQUSDT", 20, {"bn_interval_h": {"QQQQUSDT": 4}}, pred=None), (4, "signal"))  # nothing to check against
        for junk in ({"bn_interval_h": {"QQQQUSDT": 3}}, {"bn_interval_h": {"QQQQUSDT": True}}, {"bn_interval_h": {"QQQQUSDT": "4"}},
                     {"bn_interval_h": "x"}, {"bn_interval_h": {"QQQQUSDT": 0}}):
            self.assertEqual(self.interval(f"{BN}:QQQQUSDT", 24, junk), (None, "unknown"))
        # the table says 4h, the quote's own next settlement is 19:00: the schedule has changed, do not trust either
        self.assertEqual(self.interval(f"{BN}:INITUSDT", 19), (None, "table_conflicts_with_next_funding"))
        self.assertEqual(self.interval(f"{BN}:NVDAUSDT", 20), (None, "table_conflicts_with_next_funding"))
        # on the right clock but more than one interval away: also a changed schedule
        self.assertEqual(self.interval(f"{BN}:INITUSDT", 24), (None, "table_conflicts_with_next_funding"))
        self.assertEqual(self.interval(f"{BN}:SOXLUSDT", 20), (None, "table_conflicts_with_next_funding"))
        self.assertEqual(self.interval(f"{BN}:NVDAUSDT", 32), (None, "table_conflicts_with_next_funding"))

    def test_escaped_symbols_are_decoded_for_lookup_only(self):
        escaped = f"{BN}:~E5~B8~81~E5~AE~89~E4~BA~BA~E7~94~9FUSDT"
        self.assertEqual(v2._bn_symbol(escaped), "\u5e01\u5b89\u4eba\u751fUSDT")
        self.assertEqual(self.interval(escaped, 20), (4, "table"))
        self.assertIsNone(v2._bn_symbol(f"{HL}:INIT"))

    def test_x1a_edge_uses_the_real_interval(self):
        eng = v2.X1ADislocation(config()["X1A"])
        def edge(symbol, nxt_hour, bn_bp, hl_bp, side, signals=None):
            quotes = [perp(f"{BN}:{symbol}", "u:x", "50", pred=str(D(str(bn_bp)) / 10000), nxt_hour=nxt_hour),
                      perp(f"{HL}:X", "u:x", "50", pred=str(D(str(hl_bp)) / 10000))]
            st = self.state(snap((), quotes, **({"signals": signals} if signals else {})))
            return eng.edge_bp_h("u:x", st.quotes[f"{BN}:{symbol}"], st.quotes[f"{HL}:X"], side, v2.Ctx(st, config(), 0))
        # INIT settles every 4h: -8 bp a settlement is 2 bp an hour to a BN long; HL shorts collect 3
        self.assertAlmostEqual(edge("INITUSDT", 20, -8, 3, 1), 5.0)
        self.assertAlmostEqual(edge("INITUSDT", 20, 8, 3, 1), 1.0)            # under the old fixed 8h reading: 3 - 8 = -5
        self.assertAlmostEqual(edge("SOXLUSDT", 19, -8, 3, 1), 11.0)          # 1h contract: 8 bp every hour
        self.assertAlmostEqual(edge("NVDAUSDT", 24, -8, 3, 1), 4.0)           # 8h contract
        self.assertAlmostEqual(edge("QQQQUSDT", 20, 8, -3, -1), 4.0)          # not in the table: unknown, 8 / 8 + 3
        with mock.patch.object(v2, "INTERVAL_MODULO_FALLBACK", True):
            self.assertAlmostEqual(edge("QQQQUSDT", 20, 8, -3, -1), 5.0)      # with the guess switched on: 4h
        # unknown interval: what helps is spread over 8 hours, what hurts is charged every hour
        self.assertAlmostEqual(edge("QQQQUSDT", 24, -8, 3, 1), 4.0)
        self.assertAlmostEqual(edge("QQQQUSDT", 24, 4, 3, 1), -1.0)
        self.assertAlmostEqual(edge("QQQQUSDT", 20, 4, 3, 1, {"bn_interval_h": {"QQQQUSDT": 4}}), 2.0)

    def test_x2_daily_funding_uses_the_real_interval_and_skips_the_unknown(self):
        u = Universe()
        extra = [perp(f"{BN}:INITUSDT", "u:init", "10", pred="0.0001", vol="5000000000", nxt_hour=20), perp(f"{HL}:INIT", "u:init", "10", pred="0.000025"),
                 perp(f"{BN}:SOXLUSDT", "u:soxl", "10", pred="0.0001", vol="5000000000", nxt_hour=19), perp(f"{HL}:SOXL", "u:soxl", "10", pred="0.0001"),
                 perp(f"{BN}:NVDAUSDT", "u:nvda", "10", pred="0.0001", vol="5000000000", nxt_hour=24), perp(f"{HL}:NVDA", "u:nvda", "10", pred="0.0000125"),
                 perp(f"{BN}:QQQQUSDT", "u:qqqq", "10", pred="0.0001", vol="5000000000", nxt_hour=24), perp(f"{HL}:QQQQ", "u:qqqq", "10", pred="0.0000125")]
        st = self.state(snap((), u.quotes + extra))
        ctx = v2.Ctx(st, config(), 0)
        rows = self.rows(ctx)
        self.assertEqual(rows[f"{BN}:INITUSDT"][3], D(6))                      # 240000 * 0.0001 / 4
        self.assertEqual(rows[f"{BN}:SOXLUSDT"][3], D(24))                     # / 1
        self.assertEqual(rows[f"{BN}:NVDAUSDT"][3], D(3))                      # / 8
        self.assertNotIn(f"{BN}:QQQQUSDT", rows)                               # interval unknown: skipped, not guessed as 8h
        self.assertEqual(rows[f"{BN}:P01USDT"][3], D("-25.8"))

    @staticmethod
    def rows(ctx):
        """The X2 rows as the adapter itself builds them."""
        return v2.X2CrossSection(config()["X2"]).rows(ctx)[0]


# =======================================================================================
# 10. Wave 2.5 (3)+(4): B50 with the Codex-2 X2 basket, and the X1A / X2 exclusion rule
# =======================================================================================
class T10B50(Core):
    LONGS = {f"{BN}:P{i:02d}USDT" for i in range(1, 11)}
    SHORTS = {f"{BN}:P{i:02d}USDT" for i in range(31, 41)}

    def test_x2_opens_twenty_legs_in_one_step_inside_fifty_percent(self):
        u = Universe()
        st, decision, wire, log = self.run_plan(u.snapshot())
        book = self.book_of(wire)
        x2 = {k: D(q) for k, q in book.items() if ":P" in k}
        self.assertEqual(len(x2), 20)                                           # 10 long + 10 short in a single call
        self.assertEqual({k for k, q in x2.items() if q > 0}, self.LONGS)
        self.assertEqual({k for k, q in x2.items() if q < 0}, self.SHORTS)
        self.assertEqual(len(book), 20 + 2 * 2)                                 # plus two X1A pairs: 8% and the 7% left of its 15%
        c1 = u.gross(book, {f"{BN}:C1USDT", f"{HL}:C1"})
        self.assertLessEqual(c1, D("0.08") * E0)
        self.assertGreater(c1, D("0.078") * E0)
        self.assertLessEqual(u.gross(book, {k for k in book if ":C" in k}), D("0.15") * E0)
        e_post = st.equity - self.exact_cost(st, book)
        self.assertLessEqual(u.gross(book), D("0.50") * e_post)
        self.assertLessEqual(u.gross(book, set(x2)), D("0.35") * e_post)
        for key, qty in x2.items():                                             # 2 bp entry impact, six decimals
            self.assertLessEqual(v2.cost(qty, st.quotes[key]).impact_bp, 2)
            self.assertEqual(qty, v2._truncate(qty))

    def test_full_b50_never_exceeds_fifty_percent(self):
        u = Universe(funding_step="0.000005")                                      # funding under 10 bp a day: no magnitude shrink
        wide = config(X2=dict(tails=False), X1A=dict(max_new=4))                   # both engines ask for all they may
        st, decision, wire, log = self.run_plan(u.snapshot(), wide)
        book = self.book_of(wire)
        e_post = st.equity - self.exact_cost(st, book)
        total, x2, x1a = u.gross(book), u.gross(book, {k for k in book if ":P" in k}), u.gross(book, {k for k in book if ":C" in k})
        self.assertLessEqual(total, D("0.50") * e_post)
        self.assertGreater(total, D("0.485") * E0)
        self.assertLessEqual(x2, D("0.35") * e_post)
        self.assertGreater(x2, D("0.34") * E0)
        # an engine's own budget is measured on equity when it is sized; engines sized later still pay their
        # entry cost, so against the final equity it can sit a fraction of a bp over. The total cannot.
        self.assertLessEqual(x1a, D("0.15") * E0)
        self.assertLessEqual(x1a, D("0.15001") * e_post)
        self.assertEqual(len([k for k in book if ":P" in k]), 20)

    def reference(self):
        path = HERE.parent / "codex2_x2_x3" / "candidate.py"
        if not path.exists():
            return None
        spec = importlib.util.spec_from_file_location("codex2_candidate", path)
        module = importlib.util.module_from_spec(spec)
        with mock.patch.object(sys, "dont_write_bytecode", True):
            spec.loader.exec_module(module)
        return module

    def test_embedded_basket_equals_the_codex2_candidate(self):
        ref = self.reference()
        if ref is None:
            self.skipTest("candidate.py not next to this checkout")
        rnd = random.Random(2128)
        for trial in range(300):
            names = [f"S{i:02d}" for i in range(rnd.choice([39, 40, 44, 60]))]
            rows = {s: (D(str(rnd.choice([0.5, 10, 250, 80000]))), D(rnd.randrange(10 ** 6, 10 ** 10)), D(rnd.choice([1, 20, 500, 2000])),
                        D(rnd.randrange(-400, 400)) / 10, D(rnd.randrange(-600, 600)) / 10) for s in names}
            q = {s: D(rnd.choice([-1, 1])) * D(rnd.randrange(1, 10 ** 6)) / 100 for s in rnd.sample(names, rnd.choice([0, 0, 3, 12, 25]))}
            if rnd.random() < 0.1:
                q["GONE"] = D(5)
            args = (D(rnd.choice([10 ** 7, 9876543])), rnd.randrange(0, 48), D(str(rnd.choice([0.35, 0.40, 0.14]))), rnd.choice([0, 0, 3]), rnd.random() < 0.5)
            with self.subTest(trial=trial):
                self.assertEqual(v2.x2_basket(dict(rows), dict(q), *args), ref.x2(dict(rows), dict(q), *args))

    def test_shell_output_equals_the_candidate_on_the_same_rows(self):
        ref = self.reference()
        if ref is None:
            self.skipTest("candidate.py not next to this checkout")
        u = Universe()
        st = self.state(u.snapshot())
        rows = {}
        for i in range(1, 45):
            bn, hl = st.quotes[f"{BN}:P{i:02d}USDT"], st.quotes[f"{HL}:P{i:02d}"]
            rows[bn.id] = (bn.price, bn.volume, bn.k, D(240000) * v2.predicted_funding(bn, st.now) / 4, 20000 * (bn.price - hl.price) / (bn.price + hl.price))
        want = ref.x2(rows, {}, st.equity, st.now // HOUR, D("0.35"), 0, True)
        wire = self.run_plan(u.snapshot(), ONLY_X2)[2]
        self.assertEqual({k: D(v) for k, v in self.book_of(wire).items()}, want)

    def test_off_grid_hours_small_pools_and_unjudgeable_books_do_nothing(self):
        late = Universe(now=NOW + HOUR)                                          # 19:30 UTC: not a multiple of six
        waiting = ALL_OFF | {"X2": dict(config()["X2"], cold_start=False)}       # the pre-v2.2 behaviour, behind its switch
        self.assertEqual(self.run_plan(snap((), late.quotes, now=NOW + HOUR), waiting)[2], {"targets": []})
        u = Universe()
        small = [q for q in u.quotes if not any(f"P{i:02d}" in q["instrument"] for i in range(40, 45))]     # 39 rows
        self.assertEqual(self.run_plan(snap((), small), ONLY_X2)[2], {"targets": []})
        first = u.snapshot()
        held = apply(first, self.run_plan(first, ONLY_X2)[2])
        book = {p["instrument"]: p["quantity"] for p in held["account"]["positions"]}
        again = copy.deepcopy(held)                                               # a held name loses its Hyperliquid quote
        again["quotes"] = [q for q in again["quotes"] if q["instrument"] != f"{HL}:P03"]
        wire = self.run_plan(again, ONLY_X2)[2]
        self.assertEqual((set(wire), self.book_of(wire)), ({"targets"}, book))     # not judged: nothing closed, nothing opened

    def test_hold_band_exit_and_resize(self):
        u = Universe()
        first = u.snapshot()
        wire = self.run_plan(first, ONLY_X2)[2]
        held = apply(first, wire)
        book = self.book_of(wire)
        self.assertEqual(self.book_of(self.run_plan(held, ONLY_X2)[2]), book)       # same ranks: exact hold
        def with_rate(snapshot, i, daily_bp):
            out = copy.deepcopy(snapshot)
            for q in out["quotes"]:
                if q["instrument"] == f"{BN}:P{i:02d}USDT":
                    q["funding_rate_predicted"] = str(D(str(daily_bp)) * 4 / 240000)
                if q["instrument"] == f"{HL}:P{i:02d}":
                    q["funding_rate_predicted"] = str(D(str(daily_bp)) / 240000)
            return out
        # P05 slips a few places but stays in its side's top 20: kept at its exact quantity, nothing replaces it
        nudged = self.run_plan(with_rate(held, 5, -8.4), ONLY_X2)[2]
        self.assertEqual(self.book_of(nudged), book)
        # P05 gets the highest funding of all: out of the long top 20, so it is closed and the next name comes in
        st, decision, moved, log = self.run_plan(with_rate(held, 5, 30), ONLY_X2)
        new = self.book_of(moved)
        self.assertNotIn(f"{BN}:P05USDT", new)
        self.assertIn(("cut", "u:p05:x2_rank_exit"), log)
        self.assertEqual({k: v for k, v in new.items() if k in book}, {k: v for k, v in book.items() if k != f"{BN}:P05USDT"})
        self.assertGreater(D(new[f"{BN}:P11USDT"]), 0)
        # a holding 1.5 times over its signal limit is cut to the limit; at 1.4 times it is left alone
        limit = D(10000000) * D("0.001") / max(D("0.05"), D("25.8") / 200, (20000 * (D(10) - D("9.999")) / D("19.999")) / 200)
        for factor, resized in (("1.4", False), ("1.6", True)):
            big = copy.deepcopy(held)
            for p in big["account"]["positions"]:
                if p["instrument"] == f"{BN}:P01USDT":
                    p["quantity"] = str(v2._truncate(limit * D(factor) / 10))
            st, decision, out, log = self.run_plan(big, ONLY_X2)
            with self.subTest(factor=factor):
                self.assertEqual(bool(out.get("reduce_only")), resized)
                if resized:
                    self.assertEqual(self.book_of(out), {f"{BN}:P01USDT": str(v2._truncate(limit / 10))})
                    self.assertIn(("cut", "u:p01:x2_resize"), log)

    def test_dislocated_and_x1a_held_names_are_kept_out_of_the_x2_pool(self):
        u = Universe()
        # C1..C4 are the four most liquid Binance names and would rank, but their funding is 3 bp/h apart
        wire = self.run_plan(u.snapshot(), ONLY_X2)[2]
        self.assertFalse(any(":C" in k for k in self.book_of(wire)))
        self.assertEqual(len(wire["targets"]), 20)
        # at exactly 1.0 bp/h the name is out; just under, it is in the pool like any other
        def c_market(diff):
            """C1..C4 with the lowest funding in the pool (-3 bp/h on Binance) and Binance minus Hyperliquid = diff bp/h."""
            quotes = copy.deepcopy(u.quotes)
            for q in quotes:
                if q["instrument"].startswith(f"{BN}:C"):
                    q["funding_rate_predicted"] = "-0.0012"                      # per 4h settlement
                if q["instrument"].startswith(f"{HL}:C"):
                    q["funding_rate_predicted"] = str((D(-3) - D(str(diff))) / 10000)
            return quotes
        for diff in (1.0, -1.0):
            st = self.state(snap((), c_market(diff)))
            self.assertEqual(v2.funding_diff_bp_h("u:c1", st.quotes[f"{BN}:C1USDT"], st.quotes[f"{HL}:C1"], st), diff)
            self.assertFalse(any(":C" in k for k in self.book_of(self.run_plan(snap((), c_market(diff)), ONLY_X2)[2])))
        for diff in (0.99, -0.99):
            longs = {k for k, q in self.book_of(self.run_plan(snap((), c_market(diff)), ONLY_X2)[2]).items() if D(q) > 0}
            self.assertLessEqual({f"{BN}:C{i}USDT" for i in range(1, 5)}, longs)
        # a name X1A already holds stays out even after its differential has faded below 1.0
        pair = [position_of(u.by_id[f"{BN}:C1USDT"], "1000"), position_of(u.by_id[f"{HL}:C1"], "-1000")]
        st, decision, wire, log = self.run_plan(snap(pair, c_market(-0.5)))
        book = self.book_of(wire)
        self.assertEqual((book[f"{BN}:C1USDT"], book[f"{HL}:C1"]), ("1000", "-1000"))            # X1A keeps it (edge 0.5 >= 0.3)
        self.assertTrue(any(":C" in k and "C1" not in k for k in book))                          # C2..C4 are ordinary names now
        self.assertEqual(sum(1 for k in book if "C1" in k), 2)                                   # and X2 put nothing on C1
        longs = {k for k, q in book.items() if D(q) > 0 and "C1" not in k}                       # nor kept a slot for it:
        self.assertEqual(longs, {f"{BN}:C{i}USDT" for i in (2, 3, 4)} | {f"{BN}:P{i:02d}USDT" for i in range(1, 8)})   # ten names
        # an external differential counts the same way
        signalled = snap((), c_market(0.0), signals={"x1a": {"u:c2": {"diff_bp_h": -1.2}}})
        self.assertFalse(any("C2" in k for k in self.book_of(self.run_plan(signalled, ONLY_X2)[2])))

    def test_x2_owns_lone_binance_perps_and_nothing_else(self):
        u = Universe()
        # a BN/HL pair nobody runs (X1A off), short on a name X2 would be long: it is not X2's to judge
        pair = [position_of(u.by_id[f"{BN}:P05USDT"], "-1000"), position_of(u.by_id[f"{HL}:P05"], "1000")]
        st, decision, wire, log = self.run_plan(u.snapshot(pair), ONLY_X2)
        book = self.book_of(wire)
        self.assertEqual((book[f"{BN}:P05USDT"], book[f"{HL}:P05"]), ("-1000", "1000"))
        self.assertEqual(len(book), 2 + 19)                                                      # X2 trades the other names
        # a lone Hyperliquid leg is nobody's: closed as unowned, and X2 is not frozen by it
        lone = [position_of(u.by_id[f"{HL}:P05"], "1000")]
        st, decision, wire, log = self.run_plan(u.snapshot(lone), ONLY_X2)
        book = self.book_of(wire)
        self.assertIn(("cut", "u:p05:unowned_lone_leg"), log)
        self.assertNotIn(f"{HL}:P05", book)
        self.assertEqual(len(book), 19)
        # a lone Binance perp is X2's: on the wrong side of the ranking it is closed by rank
        wrong = [position_of(u.by_id[f"{BN}:P05USDT"], "-1000")]
        st, decision, wire, log = self.run_plan(u.snapshot(wrong), ONLY_X2)
        self.assertIn(("cut", "u:p05:x2_rank_exit"), log)
        self.assertNotIn(f"{BN}:P05USDT", self.book_of(wire))

    def test_pool_is_binance_usdt_with_a_native_hyperliquid_quote(self):
        u = Universe()
        adapter = v2.X2CrossSection(config()["X2"])

        def rows(quotes):
            st = self.state(snap((), quotes))
            return adapter.rows(v2.Ctx(st, config(), 0))
        base, _, _, partner = rows(u.quotes)
        self.assertEqual(len(base), 44)
        self.assertEqual(partner[f"{BN}:P01USDT"].id, f"{HL}:P01")
        native_basis = 20000 * (D(10) - D("9.999")) / D("19.999")
        self.assertEqual(base[f"{BN}:P01USDT"][4], native_basis)
        # only a dex (HIP-3) perpetual on Hyperliquid: not a native quote, so not ranked, and nothing stands in for it
        dex_only = [q for q in u.quotes if q["instrument"] != f"{HL}:P01"] + [perp(f"{HL}:xyz:P01", "u:p01", "9.999", pred="-0.0001075")]
        self.assertNotIn(f"{BN}:P01USDT", rows(dex_only)[0])
        # a dex perpetual that sorts ahead of the native one does not replace it as the reference
        both = u.quotes + [perp(f"{HL}:0dex:P01", "u:p01", "9.6", pred="-0.0001075")]
        got, _, _, partner = rows(both)
        self.assertEqual((partner[f"{BN}:P01USDT"].id, got[f"{BN}:P01USDT"][4]), (f"{HL}:P01", native_basis))
        # USDC contracts are not traded: neither instead of the USDT contract nor on their own
        rate = "-0.00043"
        usdc = u.quotes + [perp(f"{BN}:P01USDC", "u:p01", "10", pred=rate, vol="9000000000"),
                           perp(f"{BN}:Q9USDC", "u:q9", "10", pred=rate, vol="9000000000"), perp(f"{HL}:Q9", "u:q9", "10", pred="-0.0001075")]
        got = rows(usdc)[0]
        self.assertIn(f"{BN}:P01USDT", got)
        self.assertFalse(any(k.endswith("USDC") for k in got))
        # two prices more than 5% apart are not the same unit (or one of them is broken): skipped
        def with_hl_price(price):
            out = copy.deepcopy(u.quotes)
            for q in out:
                if q["instrument"] == f"{HL}:P02":
                    q["price"] = price
            return out
        self.assertIn(f"{BN}:P02USDT", rows(with_hl_price("9.6"))[0])            # 408 bp
        self.assertNotIn(f"{BN}:P02USDT", rows(with_hl_price("9.4"))[0])         # 619 bp
        self.assertNotIn(f"{BN}:P02USDT", rows(with_hl_price("0.01"))[0])        # a 1000x contract against a 1x one

    def test_new_x2_legs_need_both_venues_fresh_and_in_step(self):
        u = Universe()
        quotes = copy.deepcopy(u.quotes)
        for q in quotes:
            if q["instrument"] == f"{HL}:P01":                                   # the reference quote is 4 s behind Binance
                q["as_of_ms"] = q["funding_predicted_ms"] = NOW - 5000
        st, decision, wire, log = self.run_plan(snap((), quotes), ONLY_X2)
        book = self.book_of(wire)
        self.assertNotIn(f"{BN}:P01USDT", book)                                  # still ranked, but not opened on a stale basis
        self.assertEqual(len(book), 19)

    def test_shell_impact_cap_holds_even_without_an_engine_size(self):
        key = f"{BN}:Q1USDT"
        st = self.state(snap((), [perp(key, "u:q1", "10", k="100")]))
        adapter = v2.X2CrossSection(config()["X2"])
        sized, why = v2.size_proposal(adapter, v2.Proposal("u:q1", {key: 1}, 0), v2.Usage(), v2.Ctx(st, config(), 0), D(3500000))
        self.assertEqual((sized[0], why), ({key: D(1960)}, ""))                                  # 2 bp at k=100 is $20,000; x 0.98; / $10

    def test_x2_leg_on_a_name_that_becomes_dislocated_is_handed_over(self):
        u = Universe()
        first = u.snapshot()
        held = apply(first, self.run_plan(first, ONLY_X2)[2])
        hot = copy.deepcopy(held)
        for q in hot["quotes"]:
            if q["instrument"] == f"{HL}:P02":
                q["funding_rate_predicted"] = "0.0004"                                           # 4 bp/h against Binance's ~0
        only_c1 = [q for q in hot["quotes"] if not any(f":C{i}" in q["instrument"] for i in (2, 3, 4))]
        hot["quotes"] = only_c1                                                                  # one other dislocated name, so X1A keeps room
        st, decision, wire, log = self.run_plan(hot)
        self.assertIn(("cut", "u:p02:x2_excluded_for_x1a"), log)
        book, before = self.book_of(wire), {p["instrument"]: p["quantity"] for p in held["account"]["positions"]}
        self.assertNotIn("reduce_only", wire)                                                    # X1A opens C1 in the same call
        self.assertIn(f"{BN}:C1USDT", book)
        self.assertNotIn(f"{BN}:P02USDT", book)                                                  # full book: left out means closed
        self.assertNotIn(f"{HL}:P02", book)                                                      # the pair itself waits for the next call
        self.assertEqual({k: v for k, v in book.items() if k in before}, {k: v for k, v in before.items() if k != f"{BN}:P02USDT"})
        nxt = apply(hot, wire)                                                                   # next call: the name is free for X1A
        st, decision, wire, log = self.run_plan(nxt)
        book = self.book_of(wire)
        self.assertLess(D(book[f"{HL}:P02"]), 0)
        self.assertEqual(D(book[f"{BN}:P02USDT"]), -D(book[f"{HL}:P02"]))


# =======================================================================================
# 11. Wave 2.5 (3): stressed-exit check before entry, and the exit schedule
# =======================================================================================
class T11StressedExit(Core):
    HOT = {"x1a": {"u:c1": {"diff_bp_h": -100}}}

    def test_nstar_alone_keeps_thin_names_small(self):
        any_size = ALL_OFF | {"X1A": dict(config()["X1A"], min_step_usd=0.0)}
        for k, usd in (("1000", D(41) / D("0.012")), ("2000", D(41) / D("0.024"))):         # (72 - 31 bp) / (2 x 3k/1e6 x 2 legs)
            wire = self.run_plan(snap((), self.pair_market(k)), any_size)[2]
            self.assertEqual(D(self.book_of(wire)[f"{BN}:C1USDT"]), v2._truncate(usd * D("0.98") / 50))
            # by default a step that small is not worth an order: N* is $3,417 / $1,708, the minimum step $10,000
            st, decision, wire, log = self.run_plan(snap((), self.pair_market(k)), ONLY_X1A)
            self.assertEqual((wire, log), ({"targets": []}, [("X1A", "u:c1:step_below_minimum")]))

    def pair_market(self, k, n=1):
        out = []
        for i in range(1, n + 1):
            out += [perp(f"{BN}:C{i}USDT", f"u:c{i}", "50", s="3", k=k, pred="0"), perp(f"{HL}:C{i}", f"u:c{i}", "50", s="3", k=k, pred="0.0003")]
        return out

    def test_stressed_exit_cost_from_first_principles(self):
        st = self.state(snap((), self.pair_market("1000")))
        book = {f"{BN}:C1USDT": D(1000), f"{HL}:C1": D(-1000)}
        spent, worst = v2.stressed_exit(book, st)
        off = (3 + 4 * 1000 * D(50000) / 1000000) / 10000                       # 3 bp + 4 x 50 bp
        want = 50000 * off + 50000 * (1 - off) * D("0.0005") + 50000 * off + 50000 * (1 + off) * D("0.00045")
        self.assertEqual((spent, worst), (want, D(203)))
        self.assertEqual(v2.stressed_exit({}, st), (0, 0))
        self.assertEqual(v2.stressed_exit({f"{BN}:C1USDT": D(1000000)}, st), (None, None))        # could not be closed at all

    def test_thin_names_are_shrunk_until_the_book_could_still_leave_in_one_step(self):
        for k, steps in (("1000", 1), ("2000", 1)):
            with self.subTest(k=k):
                eager = ALL_OFF | {"X1A": dict(config()["X1A"], step_imp_bp=100.0, tot_imp_bp=100.0)}   # 100 bp of impact in one step
                # a 100 bp/h differential from the runner: without it N* alone keeps a thin name to a few thousand dollars
                st, decision, wire, log = self.run_plan(snap((), self.pair_market(k), signals=self.HOT), eager)
                size = abs(D(self.book_of(wire)[f"{BN}:C1USDT"])) * 50
                asked = D(100) * 1000000 / D(k) * D("0.98")
                self.assertIn(("X1A", "u:c1:open_shrunk"), log)
                self.assertEqual(v2._truncate(size / 50), v2._truncate(v2._truncate(asked / 50) / 2))   # halved once
                spent, worst = v2.stressed_exit({k_: D(v) for k_, v in self.book_of(wire).items()}, st)
                self.assertLessEqual(worst, 250)                                 # 4 x 49 bp + 3
                self.assertGreater(4 * D(100) * D("0.98") + 3, 250)              # the size asked for would have been 395 bp

    def test_default_step_passes_without_shrinking_even_at_the_impact_ceiling(self):
        for k in ("600", "1000"):
            st, decision, wire, log = self.run_plan(snap((), self.pair_market(k), signals=self.HOT), ONLY_X1A)
            self.assertIn(("X1A", "u:c1:open"), log)                             # 12 bp in, 51 bp out under stress
            self.assertEqual(abs(D(self.book_of(wire)[f"{BN}:C1USDT"])), v2._truncate(D(12) * 1000000 / D(k) * D("0.98") / 50))
        st, decision, wire, log = self.run_plan(snap((), self.pair_market("2000"), signals=self.HOT), ONLY_X1A)
        self.assertEqual((wire, log), ({"targets": []}, [("X1A", "u:c1:step_below_minimum")]))    # 12 bp at k=2000 is a $6,000 step

    def stuck(self, k, legs_usd=400000, pairs=10):
        """An oversized neutral book on thin names: what the check exists to prevent."""
        quotes, held = [], []
        for i in range(1, pairs + 1):
            a = perp(f"{BN}:D{i}USDT", f"u:d{i}", "50", s="3", k=k, pred="0")
            b = perp(f"{HL}:D{i}", f"u:d{i}", "50", s="3", k=k, pred="0.0003")
            quotes += [a, b]
            held += [position_of(a, legs_usd // 50), position_of(b, -(legs_usd // 50))]
        return quotes, held

    def test_a_book_that_could_not_leave_blocks_every_new_position(self):
        for k in ("1000", "2000"):
            quotes, held = self.stuck(k, legs_usd=100000, pairs=2)               # inside every cap, but 403 / 803 bp to leave
            snapshot = snap(held, quotes + self.pair_market("1", 2))             # liquid opportunities are on offer
            st, decision, wire, log = self.run_plan(snapshot, ONLY_X1A)
            with self.subTest(k=k):
                self.assertEqual(self.book_of(wire), {p["instrument"]: p["quantity"] for p in held})
                self.assertTrue(any(name == "entries" and note.startswith("blocked:stressed_exit:") for name, note in log), log)
        quotes, held = self.stuck("1", legs_usd=100000, pairs=2)                 # the same book on liquid names may grow
        st, decision, wire, log = self.run_plan(snap(held, quotes + self.pair_market("1", 2)), ONLY_X1A)
        self.assertTrue(any(":C" in k for k in self.book_of(wire)))

    def test_whole_book_exit_cost_is_checked_against_the_lock_buffer(self):
        quotes, held = self.stuck("100", legs_usd=590000, pairs=2)               # every leg leaves at 239 bp: inside the per-leg limit
        st = self.state(snap(held, quotes))
        book = st.held()
        spent, worst = v2.stressed_exit(book, st)
        self.assertEqual(worst, D(239))
        self.assertGreater(spent, D(53000))                                       # but together they cost more than 55 bp less the margin
        self.assertEqual(v2.exit_check(book, st.equity, D(0), st), "lock_exit_cost")
        one = {k: v for k, v in book.items() if "D1" in k}
        self.assertLess(v2.stressed_exit(one, st)[0], D(30000))
        self.assertEqual(v2.exit_check(one, st.equity, D(0), st), "")
        self.assertEqual(v2.exit_check(one, D(9730000), D(0), st), "gap_plus_exit")          # 30k from the line does not cover it
        self.assertEqual(v2.exit_check(one, st.equity, D(280000), st), "gap_plus_exit")      # nor does 300k after a 280k gap
        self.assertEqual(v2.exit_check({}, st.equity, D(0), st), "")
        self.assertEqual(v2.exit_check({}, st.equity, D(0), self.state(snap((), quotes, peak=None))), "no_peak")
        roomy = ALL_OFF | {"X1A": dict(config()["X1A"], per_pair_cap=0.15, budget=0.30, budget_max=0.30)}
        st, decision, wire, log = self.run_plan(snap(held, quotes + self.pair_market("1", 2)), roomy)
        self.assertEqual(self.book_of(wire), {p["instrument"]: p["quantity"] for p in held})
        self.assertIn(("entries", "blocked:stressed_exit:lock_exit_cost"), log)

    def test_gap_stress_limits_same_direction_legs(self):
        u = Universe()
        on = ALL_OFF | {"X4": dict(config()["X4"], enabled=True, venues=(BN,), max_new=3, budget=0.30, name_cap=0.10, max_names=3)}
        # 2.5% from the line: 12% of what the trend sleeve wants (three legs, same direction) does not fit
        st, decision, wire, log = self.run_plan(u.snapshot(equity="9950000"), on)
        directional = u.gross(self.book_of(wire))
        self.assertGreater(directional, D(1500000))
        self.assertLess(D("0.12") * directional, D("9950000") - D("9700000"))
        self.assertTrue(any(note.endswith("open_shrunk") or "stressed_exit:gap_plus_exit" in note for _, note in log), log)
        full = self.run_plan(u.snapshot(equity="10000000"), on)[2]               # 3% from the line: more room
        self.assertGreater(u.gross(self.book_of(full)), directional)

    def loop(self, snapshot, cfg=ALL_OFF, hours=80, shock_at=None, recover_at=None):
        """Call, fill at the marks, charge the exact cost, repeat. Returns the trace."""
        trace = []
        for hour in range(hours):
            if recover_at == hour:
                for q in snapshot["quotes"]:
                    q.update(impact_bps_per_million="1", slippage_bps="1")
            if shock_at == hour:                                                 # every Binance leg moves 1 bp against us
                loss = sum(abs(D(p["quantity"])) * 50 * D("0.0001") for p in snapshot["account"]["positions"] if p["instrument"].startswith(BN))
                snapshot["account"]["equity"] = str(D(snapshot["account"]["equity"]) - loss)
            st = self.state(snapshot)
            if not st.legs:
                break
            decision = v2.plan(st, cfg, [], B85)
            wire = json.loads(v2.finalize(decision, st))
            new = dict(st.held())
            if wire.get("reduce_only"):
                new.update({r["instrument"]: D(r["quantity"]) for r in wire["targets"]})
            spent = self.exact_cost(st, {k: str(v) for k, v in new.items()})
            trace.append(dict(hour=hour, reduced=bool(wire.get("reduce_only")), equity=st.equity, spent=spent,
                              gross=sum(abs(v) * 50 for v in new.values())))
            snapshot = apply(snapshot, wire)
            snapshot["account"]["equity"] = snapshot["account"]["cash"] = str(st.equity - spent)
        return trace

    def test_repeat_a_stuck_book_at_the_lock_level_walks_out_without_stalling(self):
        for k in ("1000", "2000"):
            quotes, held = self.stuck(k)
            trace = self.loop(snap(held, quotes, equity="9755000"))
            with self.subTest(k=k):
                self.assertTrue(all(step["reduced"] for step in trace))          # never a HOLD with a book still on
                self.assertEqual(trace[-1]["gross"], 0)                          # and it does get flat
                self.assertLess(len(trace), 80)
                floor = min(step["equity"] - step["spent"] for step in trace)
                self.assertGreater(floor, D("9702000") + D("20000"))             # about half the 53k is still there at the end
                self.assertLess(sum(step["spent"] for step in trace), D("26500"))

    def test_adverse_1bp_during_the_exit_does_not_cross_or_stall(self):
        for k in ("1000", "2000"):
            quotes, held = self.stuck(k)
            trace = self.loop(snap(held, quotes, equity="9755000"), shock_at=3)
            with self.subTest(k=k):
                self.assertTrue(all(step["reduced"] for step in trace))
                self.assertEqual(trace[-1]["gross"], 0)
                self.assertGreaterEqual(min(step["equity"] - step["spent"] for step in trace), D("9702000"))
                self.assertLess(trace[3]["equity"], trace[2]["equity"] - trace[2]["spent"])       # the shock did land

    def test_recover_once_liquidity_is_back_the_rest_goes_in_one_step(self):
        for k in ("1000", "2000"):
            quotes, held = self.stuck(k)
            trace = self.loop(snap(held, quotes, equity="9755000"), recover_at=4)
            with self.subTest(k=k):
                self.assertGreater(trace[3]["gross"], 0)
                self.assertEqual((len(trace), trace[4]["gross"]), (5, 0))

    def test_no_affordable_slice_holds_or_fails_but_never_crosses(self):
        quotes, held = self.stuck("2000")
        book = {p["instrument"]: p["quantity"] for p in held}
        wire = self.run_plan(snap(held, quotes, equity="9700050"), ALL_OFF, B85)[2]
        self.assertEqual((set(wire), self.book_of(wire)), ({"targets"}, book))    # ordinary: exact hold
        rc, out, err = cli(snap(held, quotes, equity="9700050", reduce_only_required=True))
        self.assertEqual((rc, out), (2, b""))                                     # forced: no legal exit
        st = self.state(snap(held, quotes, equity="9755000"))
        with self.assertRaises(v2.NoSafeDecision) as caught:
            v2.finalize(v2.Decision({k: D(0) for k in book}, reduce_only=True), st)
        self.assertEqual(caught.exception.reason, "cost_crosses_line")
        past = self.run_plan(snap(held, quotes, equity="9690000"), ALL_OFF, B85)[2]
        self.assertIs(past.get("reduce_only"), True)                              # already past the line: full cut requested


# =======================================================================================
# 12. Wave 3 (v2.2): what the first live fills on the external account taught
# =======================================================================================
def long_decimal(whole, *groups):
    """A decimal string with a long fraction, written in groups so no source line carries a 32-digit run."""
    return whole + "." + "".join(groups)


TAIL = ("4404167990941", "356766")                               # the last 19 of 43 decimals, as the platform returned them
LIVE_ACCOUNT = {     # shapes of the live /account after eight real fills: 43 decimals on the scalars
    "cash": long_decimal("10005469", "294985681257", "301222802111", *TAIL),
    "equity": long_decimal("9999098", "025746465921", "301222802111", *TAIL),
    "pnl": long_decimal("-901", "974253534078", "698777197888", "5595832009058", "643234"),
    "peak": long_decimal("10000028", "575473934909", "185472158711", *TAIL),
    "drawdown": "0.000093054706838664",
}


class T12LiveHardening(Core):
    HOT = {"x1a": {"u:c1": {"diff_bp_h": -100}}}                # 100 bp/h to a Binance long: N* is far out of the way

    @staticmethod
    def market(bn="C1USDT", hl="C1", underlying="u:c1", bn_price="50", hl_price="50", k="1", bn_kw=None, hl_kw=None):
        """One BN/HL pair, Hyperliquid paying 3 bp an hour more than Binance."""
        return [perp(f"{BN}:{bn}", underlying, bn_price, k=k, pred="0", **(bn_kw or {})),
                perp(f"{HL}:{hl}", underlying, hl_price, k=k, pred="0.0003", **(hl_kw or {}))]

    def x1a(self, quotes, positions=(), cfg=ONLY_X1A, **top):
        st, decision, wire, log = self.run_plan(snap(positions, quotes, **top), cfg)
        return wire, log

    def refused(self, quotes, why, name="u:c1", cfg=ONLY_X1A, **top):
        self.assertEqual(self.x1a(quotes, cfg=cfg, **top), ({"targets": []}, [("X1A", f"{name}:refused:{why}")]))

    def opened(self, quotes, cfg=ONLY_X1A, **top):
        return sorted(self.book_of(self.x1a(quotes, cfg=cfg, **top)[0]))

    # ---- 1. precision ------------------------------------------------------------------
    def test_43_decimal_live_account_is_read_exactly(self):
        self.assertTrue(all(len(LIVE_ACCOUNT[f].partition(".")[2]) == 43 for f in ("cash", "equity", "pnl", "peak")))
        self.assertEqual(v2._Q96, D("1e-96"))
        self.assertFalse(hasattr(v2, "_Q36") or hasattr(v2, "_Q18"))
        quotes = self.market(k="100")
        upnl = (long_decimal("-1177", "92492782667660", "53987865246052", "948167980032"),          # 40 and 36 decimals, as returned
                long_decimal("314", "5774397014706", "0110569547786", "0839709075"))
        self.assertEqual([len(x.partition(".")[2]) for x in upnl], [40, 36])
        held = [position_of(quotes[0], "2352", entry_price=long_decimal("50", "00889589998332", "05026886770099", "9725"), unrealized_pnl=upnl[0]),
                position_of(quotes[1], "-2352", entry_price=long_decimal("49", "99372798012769", "02464030425135"), unrealized_pnl=upnl[1])]
        snapshot = snap(held, quotes)
        snapshot["account"].update(LIVE_ACCOUNT)
        st = self.state(snapshot)
        self.assertEqual((st.equity, st.peak), (D(LIVE_ACCOUNT["equity"]), D(LIVE_ACCOUNT["peak"])))          # digit for digit
        self.assertEqual([leg.upnl for leg in st.legs], [D(upnl[0]), D(upnl[1])])
        rc, out, err = cli(snapshot)
        self.assertEqual((rc, err), (0, b""))
        self.assertEqual(self.book_of(json.loads(out)), {f"{BN}:C1USDT": "2352", f"{HL}:C1": "-2352"})
        pool = snap((), real_pool()[1])                                           # and a decision is sized from it: 20 legs, six decimals
        pool["account"].update(LIVE_ACCOUNT)
        src_x5 = SHELL.read_text(encoding="utf-8").replace(
            '"ROOF": dict(enabled=True,', '"ROOF": dict(enabled=False,'
        ).replace(
            '"SEED": dict(enabled=True,', '"SEED": dict(enabled=False,'
        ).replace(
            '"X5": dict(enabled=False, sleeve="alpha", budget=0.10,', '"X5": dict(enabled=True, sleeve="alpha", budget=0.10,'
        )
        done = run_source(src_x5, json.dumps(pool).encode())
        rc, out, err = done.returncode, done.stdout, done.stderr
        rows = json.loads(out)["targets"]
        self.assertEqual((rc, err, len(rows)), (0, b"", 20))
        self.assertTrue(all(len(row["quantity"].partition(".")[2]) <= 6 for row in rows))

    def test_the_line_is_exact_at_43_decimals(self):
        peak = D(LIVE_ACCOUNT["peak"])
        with v2.localcontext(v2.Context(prec=200)):
            line = peak * D("0.97")                                               # 45 decimals, exact
            below, above = line - D("1e-45"), line + D("1e-45")
        quotes = self.market()
        held = [position_of(quotes[0], "1000"), position_of(quotes[1], "-1000")]
        def state_at(equity):
            snapshot = snap(held, quotes, equity=str(equity), peak=str(peak))
            return self.state(snapshot)
        self.assertFalse(v2.breached(state_at(line).equity, peak))
        self.assertFalse(v2.breached(state_at(above).equity, peak))
        self.assertTrue(v2.breached(state_at(below).equity, peak))
        self.assertEqual(state_at(below).equity, below)

    # ---- 2. real quote delay -------------------------------------------------------------
    def test_quotes_thirty_seconds_old_are_opened_on(self):
        self.assertEqual((v2.ENTRY_MAX_AGE_MS, v2.QUOTE_MAX_AGE_MS), (50000, 60000))
        for age, opens in ((29_900, True), (31_800, True), (50_000, True), (50_001, False)):
            with self.subTest(age=age):
                quotes = self.market(bn_kw=dict(age=age), hl_kw=dict(age=age))
                self.assertEqual(bool(self.opened(quotes)), opens)
        late = Universe()                                                         # the whole X2 pool 31.8 s behind
        for q in late.quotes:
            shift = 30_800
            q["as_of_ms"] -= shift
            if "funding_predicted_ms" in q:
                q["funding_predicted_ms"] -= shift
        self.assertEqual(len(self.run_plan(snap((), late.quotes), ONLY_X2)[2]["targets"]), 20)

    # ---- 3. unknown or conflicting funding interval ---------------------------------------
    def nine(self, symbol, coin, bn_bp, nxt_hour=20):
        """Codex-1's probe: Binance +-9 bp a period, Hyperliquid 0, both at 100."""
        name = f"u:{coin.lower()}"
        return [perp(f"{BN}:{symbol}", name, "100", pred=str(D(bn_bp) / 10000), nxt_hour=nxt_hour), perp(f"{HL}:{coin}", name, "100", pred="0")], name

    def test_unknown_or_conflicting_interval_opens_nothing(self):
        self.assertNotIn("ZZAUDITUSDT", v2.BN_INTERVAL_H)
        for bn_bp in (9, -9):
            with self.subTest(bn_bp=bn_bp):
                quotes, name = self.nine("ZZAUDITUSDT", "ZZAUDIT", bn_bp)                    # not in the table
                self.refused(quotes, "interval_unknown", name)
                quotes, name = self.nine("INITUSDT", "INIT", bn_bp, nxt_hour=19)             # table says 4h, the quote settles at 19:00
                st = self.state(snap((), quotes))
                self.assertEqual(v2.bn_interval(st.quotes[f"{BN}:INITUSDT"], st), (None, "table_conflicts_with_next_funding"))
                self.refused(quotes, "interval_unknown", name)
                quotes, name = self.nine("INITUSDT", "INIT", bn_bp)                          # the same contract on its own clock: opens
                self.assertEqual(self.opened(quotes), [f"{BN}:INITUSDT", f"{HL}:INIT"])
        quotes, name = self.nine("ZZAUDITUSDT", "ZZAUDIT", 0)
        # an external differential does not get round it either; an interval the runner supplies does, if the quote agrees
        self.refused(quotes, "interval_unknown", name, signals={"x1a": {name: {"diff_bp_h": -5}}})
        both = {"x1a": {name: {"diff_bp_h": -5}}, "bn_interval_h": {"ZZAUDITUSDT": 4}}
        self.assertEqual(self.opened(quotes, signals=both), [f"{BN}:ZZAUDITUSDT", f"{HL}:ZZAUDIT"])
        self.refused(quotes, "interval_unknown", name, signals=dict(both, bn_interval_h={"ZZAUDITUSDT": 8}))   # 20:00 is not on an 8h clock
        with mock.patch.object(v2, "INTERVAL_MODULO_FALLBACK", True):                        # even the old guess (20:00 -> 4h) is behind the switch
            self.assertEqual(self.opened(self.nine("ZZAUDITUSDT", "ZZAUDIT", -9)[0]), [f"{BN}:ZZAUDITUSDT", f"{HL}:ZZAUDIT"])

    def test_a_held_pair_with_an_unknown_interval_is_never_added_to_but_can_still_leave(self):
        quotes, name = self.nine("ZZAUDITUSDT", "ZZAUDIT", -9)
        held = [position_of(quotes[0], "100"), position_of(quotes[1], "-100")]               # a small pair, far under target
        wire, log = self.x1a(quotes, held)
        self.assertEqual(self.book_of(wire), {f"{BN}:ZZAUDITUSDT": "100", f"{HL}:ZZAUDIT": "-100"})    # -9 / 8 = 1.1 bp/h: kept, not grown
        self.assertEqual(log, [("X1A", f"{name}:refused:interval_unknown")])
        quotes, name = self.nine("ZZAUDITUSDT", "ZZAUDIT", 9)                                # now the Binance long pays: charged in full
        wire, log = self.x1a(quotes, held)
        self.assertEqual((wire.get("reduce_only"), self.book_of(wire)), (True, {f"{BN}:ZZAUDITUSDT": "0", f"{HL}:ZZAUDIT": "0"}))

    # ---- 4. X1A universe -------------------------------------------------------------------
    def test_no_new_pair_on_a_dex_perpetual(self):
        for dex in ("xyz", "io", "para", "abc"):
            with self.subTest(dex=dex):
                self.refused(self.market(hl=f"{dex}:C1"), "hl_dex_perp")
        both = self.market() + [perp(f"{HL}:abc:C1", "u:c1", "50", pred="0.0009")]            # the dex quote sorts first and pays more
        self.assertEqual(self.opened(both), [f"{BN}:C1USDT", f"{HL}:C1"])
        # the live case: KORUUSDT against xyz:KORU on a listed share
        self.refused(self.market("KORUUSDT", "xyz:KORU", "u:koru-us", "6.10", "6.02"), "hl_dex_perp", "u:koru-us")

    def test_no_new_pair_on_a_listed_share_underlying(self):
        self.assertIn("KORUUSDT", v2.BN_INTERVAL_H)
        for name in ("u:koru-us", "u:005930-kr", "u:700-hk", "u:TSM-TW"):
            with self.subTest(name=name):
                self.refused(self.market(underlying=name), "non_crypto_underlying", name)
        for name in ("u:c1", "u:us", "u:c-usd", "u:c-wrapped"):                           # crypto names are not caught by it
            with self.subTest(name=name):
                self.assertEqual(len(self.opened(self.market(underlying=name))), 2)

    def test_no_new_pair_on_a_low_volume_leg_and_the_thin_flag_is_only_a_switch(self):
        self.assertIs(v2.ENGINE_CONFIG["X1A"]["allow_thin"], True)                           # 21:57 correction: thin only means under $50M
        for kw in (dict(bn_kw=dict(thin=True)), dict(hl_kw=dict(thin=True)), dict(bn_kw=dict(thin=True), hl_kw=dict(thin=True))):
            self.assertEqual(len(self.opened(self.market(**kw))), 2)                         # $100M legs with the flag set: traded
        self.assertEqual(len(self.opened(self.market(hl_kw=dict(thin=True, vol="5000000")))), 2)
        self.refused(self.market(bn_kw=dict(thin=True)), "thin", cfg=STRICT_THIN)             # the strict reading, behind its switch
        self.refused(self.market(hl_kw=dict(thin=True)), "thin", cfg=STRICT_THIN)
        self.refused(self.market(hl_kw=dict(thin="false")), "thin", cfg=STRICT_THIN)          # only an explicit false is not thin
        self.assertEqual(len(self.opened(self.market(bn_kw=dict(thin=False), hl_kw=dict(thin=False)), cfg=STRICT_THIN)), 2)
        self.refused(self.market(hl_kw=dict(vol="4999999.99")), "low_volume")
        self.refused(self.market(bn_kw=dict(vol="4999999.99")), "low_volume")
        self.refused(self.market(hl_kw=dict(vol=None)), "low_volume")                         # unknown volume is not enough volume
        self.assertEqual(len(self.opened(self.market(bn_kw=dict(vol="5000000"), hl_kw=dict(vol="5000000")))), 2)
        # the three legs behind the live warning: next to no volume. It is the volume that keeps them out.
        for vol in ("0", "80000", "640000"):
            self.refused(self.market(hl_kw=dict(thin=True, vol=vol)), "low_volume")
            self.refused(self.market(hl_kw=dict(vol=vol)), "low_volume")
        loose = ALL_OFF | {"X1A": dict(config()["X1A"], min_volume_usd=0.0)}                   # the floor is a switch too
        self.assertEqual(len(self.opened(self.market(hl_kw=dict(thin=True, vol="640000")), cfg=loose)), 2)

    def test_no_new_pair_when_the_two_prices_are_more_than_120bp_apart(self):
        self.assertEqual(len(self.opened(self.market(bn_price="100.6", hl_price="99.4"))), 2)          # exactly 1.2% of the mid
        self.refused(self.market(bn_price="100.61", hl_price="99.4"), "basis_too_wide")
        self.refused(self.market(bn_price="99.4", hl_price="100.61"), "basis_too_wide")
        self.refused(self.market(bn_price="134.47", hl_price="130.24"), "basis_too_wide")              # SAMSUNG / SMSN at +3.2%
        wide = ALL_OFF | {"X1A": dict(config()["X1A"], max_entry_basis_bp=400.0)}
        self.assertEqual(len(self.opened(self.market(bn_price="134.47", hl_price="130.24"), cfg=wide)), 2)

    def test_usdt_contract_is_taken_before_usdc_whatever_the_alphabet_says(self):
        hl = perp(f"{HL}:KORUX", "u:korux", "6.1", k="100", pred="0.0003")
        usdt = perp(f"{BN}:KORUXUSDT", "u:korux", "6.1", k="15", pred="0", vol="66917007")
        usdc = perp(f"{BN}:KORUXUSDC", "u:korux", "6.1", k="2000", s="3", pred="0", vol="101592", thin=True)
        st = self.state(snap((), [usdc, usdt, hl]))
        self.assertEqual([q.id for q in v2.bn_contracts("u:korux", st)], [f"{BN}:KORUXUSDT", f"{BN}:KORUXUSDC"])
        self.assertLess(f"{BN}:KORUXUSDC", f"{BN}:KORUXUSDT")                                 # the alphabet would have picked the $0.1M one
        self.assertEqual(self.opened([usdc, usdt, hl]), [f"{BN}:KORUXUSDT", f"{HL}:KORUX"])
        big_usdc = dict(usdc, volume_24h_usd="900000000", impact_bps_per_million="1")
        del big_usdc["thin"]
        self.assertEqual(self.opened([big_usdc, usdt, hl]), [f"{BN}:KORUXUSDT", f"{HL}:KORUX"])         # USDT first even when USDC trades more
        self.assertEqual(self.opened([big_usdc, hl]), [f"{BN}:KORUXUSDC", f"{HL}:KORUX"])               # alone, a liquid USDC contract will do
        small_usdt = dict(usdt, volume_24h_usd="1000000")
        self.refused([big_usdc, small_usdt, hl], "low_volume", "u:korux")                      # and the choice is not a way round the gates
        # two contracts of the same quote currency: the larger volume, then the ID
        twin = dict(usdt, instrument=f"{BN}:AKORUXUSDT", volume_24h_usd="1000000")
        st = self.state(snap((), [twin, usdt, hl]))
        self.assertEqual([q.id for q in v2.bn_contracts("u:korux", st)], [f"{BN}:KORUXUSDT", f"{BN}:AKORUXUSDT"])

    def test_a_held_pair_outside_the_universe_is_kept_but_never_grown(self):
        quotes = self.market("KORUXUSDT", "xyz:KORUX", "u:korux", "6", "6", k="100")
        held = [position_of(quotes[0], "2000"), position_of(quotes[1], "-2000")]
        wire, log = self.x1a(quotes, held, signals={"x1a": {"u:korux": {"diff_bp_h": -100}}})
        self.assertEqual((set(wire), self.book_of(wire)), ({"targets"}, {f"{BN}:KORUXUSDT": "2000", f"{HL}:xyz:KORUX": "-2000"}))
        self.assertEqual(log, [("X1A", "u:korux:refused:hl_dex_perp")])
        wire, log = self.x1a(quotes, held, signals={"x1a": {"u:korux": {"diff_bp_h": 0.1}}})  # the edge fades: it may leave as before
        self.assertEqual((wire.get("reduce_only"), self.book_of(wire)), (True, {f"{BN}:KORUXUSDT": "0", f"{HL}:xyz:KORUX": "0"}))
        leave = ALL_OFF | {"X1A": dict(config()["X1A"], exit_ineligible=True)}                # optional: leave it for being outside
        st, decision, wire, log = self.run_plan(snap(held, quotes, signals={"x1a": {"u:korux": {"diff_bp_h": -100}}}), leave)
        self.assertIn(("cut", "u:korux:x1a_ineligible"), log)
        self.assertEqual(self.book_of(wire), {f"{BN}:KORUXUSDT": "0", f"{HL}:xyz:KORUX": "0"})
        inside = self.market(k="100")                                                          # a pair inside the universe is not touched by it
        held = [position_of(inside[0], "8000"), position_of(inside[1], "-8000")]
        self.assertEqual(self.book_of(self.run_plan(snap(held, inside), leave)[2]), {f"{BN}:C1USDT": "8000", f"{HL}:C1": "-8000"})

    # ---- 5. building and leaving in hourly steps -------------------------------------------
    def walk(self, snapshot, cfg=ONLY_X1A, hours=8):
        trace = []
        for _ in range(hours):
            st, decision, wire, log = self.run_plan(snapshot, cfg)
            held = st.held()
            snapshot = apply(snapshot, wire)
            now = {p["instrument"]: D(p["quantity"]) for p in snapshot["account"]["positions"]}
            trace.append(dict(wire=wire, log=log, bn=now.get(f"{BN}:C1USDT", D(0)), hl=now.get(f"{HL}:C1", D(0)),
                              impact=max((v2.cost(now.get(k, D(0)) - held.get(k, D(0)), st.quotes[k]).impact_bp for k in set(now) | set(held)), default=D(0))))
        return trace

    def test_a_pair_is_built_twelve_bp_an_hour_up_to_eight_percent_and_then_held_exactly(self):
        cfg = v2.ENGINE_CONFIG["X1A"]
        self.assertEqual((cfg["per_pair_cap"], cfg["step_imp_bp"], cfg["hold_frac"]), (0.08, 12.0, 0.9))
        trace = self.walk(snap((), self.market(k="100"), signals=self.HOT))
        # k = 100: 12 bp is $120,000 a step (x 0.98); the target is $400,000 a leg, 4% of $10M
        self.assertEqual([step["bn"] for step in trace], [D("2352"), D("4704"), D("7056"), D("7981.12")] + [D("7981.12")] * 4)
        self.assertTrue(all(step["hl"] == -step["bn"] for step in trace))
        self.assertEqual([step["log"] for step in trace[:4]], [[("X1A", "u:c1:open")]] + [[("X1A", "u:c1:add")]] * 3)
        self.assertTrue(all(D("11.7") < step["impact"] <= 12 for step in trace[:3]))           # each step at the cap, none above it
        self.assertLess(trace[3]["impact"], 5)                                                # the last one only fills what is left
        for step in trace[4:]:                                                                # within 90% of target: an exact copy
            self.assertEqual((set(step["wire"]), step["log"], step["impact"]), ({"targets"}, [], 0))
        pair_gross = 2 * trace[-1]["bn"] * 50
        self.assertLessEqual(pair_gross, D("0.08") * E0)
        self.assertGreater(pair_gross, D("0.0798") * E0)
        one_shot = v2.cost(D("7981.12"), self.state(snap((), self.market(k="100"))).quotes[f"{BN}:C1USDT"]).impact_bp
        self.assertGreater(one_shot, 39)                                                      # the same leg in one order: 39.9 bp

    def test_eight_percent_is_a_ceiling_on_a_liquid_name_too(self):
        trace = self.walk(snap((), self.market(k="1"), signals=self.HOT), hours=3)
        self.assertEqual([step["bn"] for step in trace], [D("7840")] * 3)                     # one step: 98% of $400,000, then held
        many = snap((), [q for i in range(1, 5) for q in self.market(f"C{i}USDT", f"C{i}", f"u:c{i}")])
        book = self.book_of(self.run_plan(many, ONLY_X1A)[2])                                # 25% with nothing else running: 8 + 8 + 8 + 1
        per_pair = [abs(D(book[f"{BN}:C{i}USDT"])) * 100 for i in (1, 2, 3)]
        self.assertTrue(all(D("0.078") * E0 < g <= D("0.08") * E0 for g in per_pair), per_pair)
        self.assertLessEqual(sum(abs(D(q)) * 50 for q in book.values()), D("0.25") * E0)

    def test_the_ninety_percent_band(self):
        quotes = self.market(k="100")
        def hold(qty, **top):
            held = [position_of(quotes[0], qty), position_of(quotes[1], "-" + qty)]
            wire, log = self.x1a(quotes, held, **top)
            return self.book_of(wire)[f"{BN}:C1USDT"], log
        self.assertEqual(hold("7200", signals=self.HOT), ("7200", []))                        # $360,000 is 90% of target: no drift trade
        self.assertEqual(hold("7199", signals=self.HOT), ("7983.98", [("X1A", "u:c1:add")]))  # just under: topped up (40,050 x 0.98 / 50)
        # an add needs the entry signal, not just the holding one: 0.5 bp/h keeps the pair and leaves it alone
        self.assertEqual(hold("2352", signals={"x1a": {"u:c1": {"diff_bp_h": -0.5}}}), ("2352", []))
        self.assertEqual(hold("2352", signals=self.HOT)[0], "4704")

    def test_an_add_is_refused_like_a_new_pair_and_the_holding_is_left_alone(self):
        def after(quotes, bn_qty="2352", hl_qty="-2352", **top):
            held = [position_of(quotes[0], bn_qty), position_of(quotes[1], hl_qty)]
            wire, log = self.x1a(quotes + list(top.pop("more", ())), held, **top)
            return self.book_of(wire).get(quotes[0]["instrument"]), log
        hot = dict(signals=self.HOT)
        self.assertEqual(after(self.market(k="100", bn_price="50.4", hl_price="49.6"), **hot), ("2352", [("X1A", "u:c1:refused:basis_too_wide")]))
        self.assertEqual(after(self.market(k="100", hl_kw=dict(vol="4000000")), **hot), ("2352", [("X1A", "u:c1:refused:low_volume")]))
        self.assertEqual(after(self.market(k="100", hl_kw=dict(age=51_000)), **hot), ("2352", [("X1A", "u:c1:refused:quotes_not_ready")]))
        self.assertEqual(after(self.market(k="100"), hl_qty="-2300", **hot), ("2352", []))    # legs not equal: not ours to grow
        self.assertEqual(after(self.market(k="100"), bn_qty="-2352", hl_qty="2352", **hot), ("0", [("cut", "u:c1:engine_exit")]))   # held the other way: it leaves
        usdc = self.market("C1USDC", k="100")                                                 # holding the contract we would not choose today
        better = [perp(f"{BN}:C1USDT", "u:c1", "50", k="100", pred="0")]
        self.assertEqual(after(usdc, more=better, **hot), ("2352", []))
        # orange: nothing is added anywhere, alpha is halved
        self.assertEqual(after(self.market(k="100"), equity="9830000", **hot), ("1176", [("cut", "u:c1:orange")]))
        # a cooldown from the runner blocks the add as it blocks an entry
        cool = {"x1a": {"u:c1": {"diff_bp_h": -100}}, "blocked_until_ms": {"u:c1": NOW + 1}}
        self.assertEqual(after(self.market(k="100"), signals=cool), ("2352", []))

    def test_a_step_never_spends_more_than_half_its_net_edge_on_impact(self):
        quotes = [perp(f"{BN}:C1USDT", "u:c1", "50", k="10", pred="0"), perp(f"{HL}:C1", "u:c1", "50", k="10", pred="0.0002")]
        # 2 bp/h for 24h is 48 bp; fees and base slippage both ways on both legs 23 bp; slope 3 x (10 + 10) bp per $M
        nstar = D(25) / D("0.00012")
        self.assertLess(nstar, D(12) * 1000000 / 10)                                          # $208,333 against a 12 bp step of $1.2M
        trace = self.walk(snap((), quotes), hours=3)
        self.assertEqual(trace[0]["bn"], v2._truncate(nstar * D("0.98") / 50))
        self.assertEqual(trace[1]["bn"], trace[0]["bn"] + v2._truncate(min(nstar, 400000 - trace[0]["bn"] * 50) * D("0.98") / 50))
        self.assertEqual(trace[2]["bn"], trace[1]["bn"])
        self.assertGreaterEqual(trace[2]["bn"] * 50, D("0.9") * 400000)

    def test_a_faded_pair_leaves_one_step_an_hour(self):
        quotes = self.market(k="100")
        held = [position_of(quotes[0], "8000"), position_of(quotes[1], "-8000")]              # $400,000 a leg
        faded = {"x1a": {"u:c1": {"diff_bp_h": -0.1}}}
        trace = self.walk(snap(held, quotes, signals=faded), hours=5)
        left = [step["bn"] * 50 for step in trace]
        for got, want in zip(left, (280000, 160000, 40000, 0, 0)):                            # $120,000 an hour; the last $40,000 fits the cap
            self.assertTrue(want <= got <= want + D("0.01"), (got, want))
        self.assertTrue(all(step["hl"] == -step["bn"] for step in trace))
        self.assertEqual([step["log"] for step in trace], [[("cut", "u:c1:engine_exit_step")]] * 3 + [[("cut", "u:c1:engine_exit")], []])
        self.assertTrue(all(step["wire"].get("reduce_only") is True for step in trace[:4]))
        self.assertTrue(all(step["impact"] <= 12 for step in trace))
        self.assertGreater(trace[0]["impact"], D("11.9"))
        # the signal comes back half way: what is left is topped up again
        back = apply(apply(snap(held, quotes, signals=faded), trace[0]["wire"]), trace[1]["wire"])
        back["signals"] = self.HOT
        st, decision, wire, log = self.run_plan(back, ONLY_X1A)
        self.assertEqual(log, [("X1A", "u:c1:add")])
        self.assertGreater(D(self.book_of(wire)[f"{BN}:C1USDT"]) * 50, 270000)

    def test_from_the_red_level_a_faded_pair_leaves_at_once(self):
        quotes = self.market(k="100")
        held = [position_of(quotes[0], "8000"), position_of(quotes[1], "-8000")]
        faded = {"x1a": {"u:c1": {"diff_bp_h": -0.1}}}
        flat = {f"{BN}:C1USDT": "0", f"{HL}:C1": "0"}
        for equity in ("9785000", "9755000"):                                                 # red, lock
            self.assertEqual(self.book_of(self.x1a(quotes, held, signals=faded, equity=equity)[0]), flat)
        wire, log = self.x1a(quotes, held, signals=faded, equity="9830000")                   # orange: the ladder's half beats the 30% step
        self.assertEqual((self.book_of(wire)[f"{BN}:C1USDT"], log), ("4000", [("cut", "u:c1:orange")]))
        at_once = ALL_OFF | {"X1A": dict(config()["X1A"], gradual_exit=False)}
        st, decision, wire, log = self.run_plan(snap(held, quotes, signals=faded), at_once)
        self.assertEqual((self.book_of(wire), log), (flat, [("cut", "u:c1:engine_exit")]))

    def test_no_exit_step_moves_a_leg_more_than_twelve_bp_the_last_one_included(self):
        """Codex-1 Wave 3 gate: two equal legs at $100, k = 100, no drawdown, signal faded. The cap is $120,000 a leg."""
        faded = {"x1a": {"u:c1": {"diff_bp_h": -0.1}}}
        quotes = self.market(bn_price="100", hl_price="100", k="100")
        def step(qty, market=quotes):
            held = [position_of(market[0], qty), position_of(market[1], "-" + qty)]
            st, decision, wire, log = self.run_plan(snap(held, market, signals=faded), ONLY_X1A)
            left = D(self.book_of(wire)[market[0]["instrument"]])
            impact = max(v2.cost(left - D(qty), st.quotes[market[0]["instrument"]]).impact_bp, v2.cost(D(qty) - left, st.quotes[market[1]["instrument"]]).impact_bp)
            self.assertEqual(D(self.book_of(wire)[market[1]["instrument"]]), -left)
            return left, impact
        self.assertEqual(step("1200"), (D(0), D(12)))                                         # exactly at the cap: one order
        for qty in ("1200.01", "1250", "1300", "1300.01", "2600", "3900"):
            left, impact = step(qty)
            with self.subTest(qty=qty):
                self.assertEqual(left, D(qty) - D("1199.999999"))                             # never more than the cap, however little is left
                self.assertLessEqual(impact, 12)
                self.assertGreater(impact, D("11.9999"))
                after, again = step(str(left))                                                # what is left goes on a later call
                self.assertLessEqual(again, 12)
                if left <= 1200:
                    self.assertEqual(after, D(0))
                else:                                                                         # the cut is the cap or one quantity step under it
                    self.assertIn(left - after, (D("1199.999999"), D("1200")))
        left, impact = step("0.010001")                                                       # a $1 remainder is a plain small reduction
        self.assertEqual((left, impact < D("0.001")), (D(0), True))
        # legs at different prices and different k: the leg that reaches 12 bp first sets the step
        uneven = [perp(f"{BN}:C1USDT", "u:c1", "100.5", k="40", pred="0"), perp(f"{HL}:C1", "u:c1", "99.5", k="300", pred="0.0003")]
        left, impact = step("3000", uneven)
        cap_qty = D(12000000) / (300 * D("99.5"))                                             # 402.01 units of the k = 300 leg
        self.assertTrue(cap_qty - D("0.000003") <= D(3000) - left <= cap_qty, left)
        self.assertLessEqual(impact, 12)
        self.assertGreater(impact, D("11.9999"))
        flipped = [perp(f"{BN}:C1USDT", "u:c1", "99.5", k="300", pred="0"), perp(f"{HL}:C1", "u:c1", "100.5", k="40", pred="0.0003")]
        left, impact = step("3000", flipped)                                                  # the thinner leg is the Binance one this time
        self.assertTrue(cap_qty - D("0.000003") <= D(3000) - left <= cap_qty, left)
        self.assertLessEqual(impact, 12)
        blind = [dict(quotes[0]), dict(quotes[1])]                                            # no impact field on one leg: priced at the ceiling
        del blind[1]["impact_bps_per_million"]
        held = [position_of(blind[0], "200"), position_of(blind[1], "-200")]
        wire = self.run_plan(snap(held, blind, signals=faded), ONLY_X1A)[2]
        self.assertEqual(self.book_of(wire), {f"{BN}:C1USDT": str(D(200) - D("59.999999")), f"{HL}:C1": str(D("59.999999") - D(200))})
        # a very thin pair: 12 bp at k = 2000 is $6,000, well under the $10,000 minimum that applies to adds only
        thin = self.market(bn_price="100", hl_price="100", k="2000")
        left, impact = step("200", thin)
        self.assertEqual((left, impact <= 12), (D(200) - D("59.999999"), True))

    def test_on_a_thin_leg_the_target_and_the_step_follow_the_thinner_k(self):
        thin_ok = ONLY_X1A
        quotes = [perp(f"{BN}:C1USDT", "u:c1", "50", k="10", pred="0"), perp(f"{HL}:C1", "u:c1", "50", k="600", pred="0.0003", thin=True)]
        self.refused(quotes, "thin", cfg=STRICT_THIN, signals=self.HOT)                        # only the strict switch keeps it out
        trace = self.walk(snap((), quotes, signals=self.HOT), thin_ok, hours=6)
        # k = 600 on the thinner leg: a step is $20,000 (x 0.98), the target 50 bp of impact = $83,333, held from 90% of it
        self.assertEqual([step["bn"] for step in trace], [D(392), D(784), D(1176), D(1568), D(1568), D(1568)])
        # an add is what is LEFT to the target, even when the step alone would allow far more
        wide_step = ALL_OFF | {"X1A": dict(config()["X1A"], step_imp_bp=50.0)}
        part = [position_of(quotes[0], "1176"), position_of(quotes[1], "-1176")]              # $58,800 of the $83,333
        wire = self.run_plan(snap(part, quotes, signals=self.HOT), wide_step)[2]
        self.assertEqual(D(self.book_of(wire)[f"{BN}:C1USDT"]), D(1176) + v2._truncate((D(250000) / 3 - 58800) * D("0.98") / 50))
        held = [position_of(quotes[0], "8000"), position_of(quotes[1], "-8000")]              # and the way out is $20,000 an hour too
        trace = self.walk(snap(held, quotes, signals={"x1a": {"u:c1": {"diff_bp_h": -0.1}}}), thin_ok, hours=3)
        self.assertEqual([step["bn"] for step in trace], [D("7600.000001"), D("7200.000002"), D("6800.000003")])
        self.assertTrue(all(D("11.9999") < step["impact"] <= 12 for step in trace))

    def test_a_pair_being_cut_is_not_topped_up_and_adds_do_not_use_up_the_new_name_slots(self):
        quotes = self.market(k="100")
        losing = [position_of(quotes[0], "2352", unrealized_pnl="-40000"), position_of(quotes[1], "-2352", unrealized_pnl="0")]
        wire, log = self.x1a(quotes, losing, signals=self.HOT)                                # the entry signal is still on, the trade is at its stop
        self.assertEqual((wire.get("reduce_only"), self.book_of(wire), log),
                         (True, {f"{BN}:C1USDT": "0", f"{HL}:C1": "0"}, [("cut", "u:c1:loss_budget")]))
        three = quotes + self.market("C2USDT", "C2", "u:c2", k="100") + self.market("C3USDT", "C3", "u:c3", k="100")
        held = [position_of(quotes[0], "2352"), position_of(quotes[1], "-2352")]
        signals = {"x1a": {"u:c1": {"diff_bp_h": -100}, "u:c2": {"diff_bp_h": -90}, "u:c3": {"diff_bp_h": -80}}}
        one_new = ALL_OFF | {"X1A": dict(config()["X1A"], max_new=1, budget=0.25)}
        st, decision, wire, log = self.run_plan(snap(held, three, signals=signals), one_new)
        self.assertEqual(log, [("X1A", "u:c1:add"), ("X1A", "u:c2:open")])                     # the add, and still one new name
        self.assertEqual(self.book_of(wire), {f"{BN}:C1USDT": "4704", f"{HL}:C1": "-4704", f"{BN}:C2USDT": "2352", f"{HL}:C2": "-2352"})

    def test_after_an_add_the_exit_check_sees_the_whole_holding(self):
        big = ALL_OFF | {"X1A": dict(config()["X1A"], per_pair_cap=0.40, budget=0.5, budget_max=0.5, tot_imp_bp=60.0, step_imp_bp=60.0,
                                     stop_frac=0.01, max_new=2)}
        quotes = self.market(k="30") + self.market("C2USDT", "C2", "u:c2", k="30")
        held = [position_of(quotes[0], "20000"), position_of(quotes[1], "-20000")]            # $1M a leg already on
        signals = {"x1a": {"u:c1": {"diff_bp_h": -100}, "u:c2": {"diff_bp_h": -90}}}
        st, decision, wire, log = self.run_plan(snap(held, quotes, signals=signals), big)
        self.assertEqual(log, [("X1A", "u:c1:add_shrunk"), ("X1A", "u:c2:open_shrunk")])
        book = {k: D(q) for k, q in self.book_of(wire).items()}
        self.assertEqual(book[f"{BN}:C1USDT"], D(24900))                                      # +$245,000: a quarter of the step asked for
        self.assertEqual(v2.exit_check(book, st.equity, D(0), st), "")                        # the book as it will stand can still leave
        spent, worst = v2.stressed_exit(book, st)
        self.assertGreater(spent, D(45000))                                                   # and it is the check that held C2 back:
        doubled = dict(book, **{f"{BN}:C2USDT": 2 * book[f"{BN}:C2USDT"], f"{HL}:C2": 2 * book[f"{HL}:C2"]})
        self.assertEqual(v2.exit_check(doubled, st.equity, D(0), st), "lock_exit_cost")       # C2 at the size the budget allowed would not fit

    # ---- 6. X2 cold start --------------------------------------------------------------------
    @staticmethod
    def rerank(snapshot, i, daily_bp):
        out = copy.deepcopy(snapshot)
        for q in out["quotes"]:
            if q["instrument"] == f"{BN}:P{i:02d}USDT":
                q["funding_rate_predicted"] = str(D(str(daily_bp)) * 4 / 240000)
            if q["instrument"] == f"{HL}:P{i:02d}":
                q["funding_rate_predicted"] = str(D(str(daily_bp)) / 240000)
        return out

    def test_x2_with_nothing_on_builds_twenty_legs_at_once_off_the_grid(self):
        self.assertIs(v2.ENGINE_CONFIG["X2"]["cold_start"], True)
        for hours, nxt in ((1, None), (2, 24), (3, 24), (5, 24)):                              # 19:30, 20:30, 21:30, 23:30 UTC
            now = NOW + hours * HOUR
            self.assertNotEqual((now // HOUR) % 6, 0)
            u = Universe(now=now, nxt_hour=nxt)
            st, decision, wire, log = self.run_plan(snap((), u.quotes, now=now), ONLY_X2)
            book = {k: D(q) for k, q in self.book_of(wire).items()}
            with self.subTest(hours=hours):
                self.assertEqual({k for k, q in book.items() if q > 0}, {f"{BN}:P{i:02d}USDT" for i in range(1, 11)})
                self.assertEqual({k for k, q in book.items() if q < 0}, {f"{BN}:P{i:02d}USDT" for i in range(31, 41)})
                self.assertLessEqual(u.gross(self.book_of(wire)), D("0.35") * E0)
        on_grid = self.book_of(self.run_plan(Universe().snapshot(), ONLY_X2)[2])               # the same basket the grid hour gives
        late = Universe(now=NOW + HOUR)
        self.assertEqual(self.book_of(self.run_plan(snap((), late.quotes, now=NOW + HOUR), ONLY_X2)[2]), on_grid)

    def test_with_one_leg_on_x2_keeps_to_its_six_hour_grid(self):
        now = NOW + HOUR                                                                       # 19:30
        u = Universe(now=now)
        first = snap((), u.quotes, now=now)
        wire = self.run_plan(first, ONLY_X2)[2]
        held = apply(first, wire)
        book = self.book_of(wire)
        moved = self.rerank(held, 5, 30)                                                       # P05 now ranks last on the long side
        self.assertEqual(self.run_plan(moved, ONLY_X2)[2], {"targets": [{"instrument": k, "quantity": q} for k, q in sorted(book.items())]})
        # one single leg on, nineteen missing: still nothing until the grid hour
        one = snap([position_of(u.by_id[f"{BN}:P01USDT"], book[f"{BN}:P01USDT"])], u.quotes, now=now)
        self.assertEqual(self.book_of(self.run_plan(one, ONLY_X2)[2]), {f"{BN}:P01USDT": book[f"{BN}:P01USDT"]})
        # the same books at 00:30: judged
        grid = NOW + 6 * HOUR
        self.assertEqual((grid // HOUR) % 6, 0)
        g = Universe(now=grid, nxt_hour=4)
        at_grid = self.rerank(snap(held["account"]["positions"], g.quotes, now=grid), 5, 30)
        st, decision, wire, log = self.run_plan(at_grid, ONLY_X2)
        self.assertIn(("cut", "u:p05:x2_rank_exit"), log)
        self.assertNotIn(f"{BN}:P05USDT", self.book_of(wire))
        filled = self.book_of(self.run_plan(snap(one["account"]["positions"], g.quotes, now=grid), ONLY_X2)[2])
        self.assertEqual(len(filled), 20)

    def test_cold_start_counts_x2_legs_only_and_respects_the_pause(self):
        now = NOW + HOUR
        u = Universe(now=now)
        pair = [position_of(u.by_id[f"{BN}:C1USDT"], "1000"), position_of(u.by_id[f"{HL}:C1"], "-1000")]
        book = self.book_of(self.run_plan(snap(pair, u.quotes, now=now))[2])                   # an X1A pair is not an X2 leg
        self.assertEqual(sum(1 for k in book if ":P" in k), 20)
        st, decision, wire, log = self.run_plan(snap((), u.quotes, now=now, equity="9895000"), ONLY_X2)
        self.assertEqual((wire, log), ({"targets": []}, [("X2", "paused:drawdown_level")]))    # yellow: no start either
        stale = copy.deepcopy(u.quotes)
        for q in stale:
            if q["instrument"] == f"{HL}:P01":
                q["as_of_ms"] = q["funding_predicted_ms"] = now - 5000                         # one reference quote out of step
        wire = self.run_plan(snap((), stale, now=now), ONLY_X2)[2]
        self.assertEqual(len(wire["targets"]), 19)                                             # the other nineteen do not wait for it

    def test_cold_start_through_the_shipped_table(self):
        self.assertFalse(any(s in SYNTHETIC_4H for s in real_pool()[0]))
        x2_src = SHELL.read_text(encoding="utf-8").replace(
            '"X2": dict(enabled=False,', '"X2": dict(enabled=True,').replace(
            '"X5": dict(enabled=True,', '"X5": dict(enabled=False,').replace(
            '"ROOF": dict(enabled=True,', '"ROOF": dict(enabled=False,').replace(
            '"SEED": dict(enabled=True,', '"SEED": dict(enabled=False,').replace(
            'DD_BUDGET = dict(enabled=True,', 'DD_BUDGET = dict(enabled=False,')
        for hours in (0, 1):                                                                   # 18:30 on the grid, 19:30 off it
            now = NOW + hours * HOUR
            symbols, quotes = real_pool(now=now)
            done = run_source(x2_src, json.dumps(snap((), quotes, now=now)).encode())
            rc, out, err = done.returncode, done.stdout, done.stderr
            book = {row["instrument"]: D(row["quantity"]) for row in json.loads(out)["targets"]}
            with self.subTest(hours=hours):
                self.assertEqual((rc, err), (0, b""))
                self.assertEqual({k for k, q in book.items() if q > 0}, {f"{BN}:{s}" for s in symbols[:10]})
                self.assertEqual({k for k, q in book.items() if q < 0}, {f"{BN}:{s}" for s in symbols[30:40]})
        # the same market under names the table does not know: nothing, in the subprocess as in the task book
        unknown = [dict(q, instrument=q["instrument"].replace("USDT", "ZZUSDT")) if q["venue"] == BN else q for q in real_pool()[1]]
        done_u = run_source(x2_src, json.dumps(snap((), unknown)).encode())
        self.assertEqual((done_u.returncode, done_u.stdout, done_u.stderr), (0, b'{"targets": []}\n', b""))

    def test_x2_can_be_kept_to_legs_the_platform_does_not_flag_thin(self):
        u = Universe()
        flagged = copy.deepcopy(u.quotes)
        for q in flagged:
            if q["instrument"] in (f"{BN}:P01USDT", f"{BN}:P02USDT", f"{HL}:P03"):
                q["thin"] = True
        book = self.book_of(self.run_plan(snap((), flagged), ONLY_X2)[2])                      # default: the validated pool, flag or no flag
        self.assertEqual(len(book), 20)
        self.assertIn(f"{BN}:P01USDT", book)
        strict = ALL_OFF | {"X2": dict(config()["X2"], allow_thin=False)}
        book = self.book_of(self.run_plan(snap((), flagged), strict)[2])                      # 42 names left: P03 stays (only its reference is thin)
        self.assertEqual(len(book), 20)
        self.assertFalse({f"{BN}:P01USDT", f"{BN}:P02USDT"} & set(book))
        self.assertIn(f"{BN}:P03USDT", book)
        for q in flagged:
            if q["instrument"] in (f"{BN}:P04USDT", f"{BN}:P05USDT", f"{BN}:P06USDT"):
                q["thin"] = True
        self.assertEqual(self.run_plan(snap((), flagged), strict)[2], {"targets": []})          # 39 names: under forty, nothing is judged

    # ---- 7. the live snapshot, read only -------------------------------------------------------
    def test_live_snapshot_opens_no_dex_leg_and_no_thin_x1a_leg(self):
        path = HERE.parents[1] / "external_probe" / "fixtures" / "replay_snapshot_live_2142.json"
        if not path.exists():
            self.skipTest("live fixture not next to this checkout")
        snapshot = json.loads(path.read_text(encoding="utf-8"))
        raw = {q["instrument"]: q for q in snapshot["quotes"]}
        st, decision, wire, log = self.run_plan(snapshot)
        held = st.held()
        book = {k: D(q) for k, q in self.book_of(wire).items()}
        full = dict(held, **book) if wire.get("reduce_only") else book
        new = {k for k, q in full.items() if v2._is_add(held.get(k, D(0)), q)}
        self.assertFalse([k for k in new if k.startswith(HL)])                                 # X2 trades Binance only, X1A found nothing
        self.assertFalse([k for k in new if any(k.startswith(f"{HL}:{dex}:") for dex in ("xyz", "io", "para"))])
        self.assertFalse([name for engine, name in log if engine == "X1A" and (name.endswith(":open") or name.endswith(":add"))])
        self.assertEqual(len(new), 20)                                                         # the X2 cold start, at 13:43 UTC
        self.assertTrue(all(k.startswith(f"{BN}:") and k.endswith("USDT") and raw[k]["underlying"][-3] != "-" for k in new))
        for key, qty in held.items():                                                          # nothing already held was grown
            self.assertLessEqual(abs(full.get(key, D(0))), abs(qty))


# =======================================================================================
# 13. v2.3: X5, the Hyperliquid / Binance volume-ratio cross-section
# =======================================================================================
class T13VolRatio(Core):
    LONGS = {f"{BN}:P{i:02d}USDT" for i in range(31, 41)}       # HL volume is flat at $100M, BN volume falls with i:
    SHORTS = {f"{BN}:P{i:02d}USDT" for i in range(1, 11)}       # the ratio rises with i inside the 40 most liquid

    @staticmethod
    def pool(n=44, prefix="ZV", hl_vol=None, **kw):
        """n BN/HL pairs under names the interval table does not know, with no funding prediction at all."""
        quotes = []
        for i in range(1, n + 1):
            vol = hl_vol(i) if hl_vol else "100000000"
            quotes += [perp(f"{BN}:{prefix}{i:02d}USDT", f"u:{prefix.lower()}{i:02d}", "10", vol=str(1000000000 - 10000000 * i), **kw),
                       perp(f"{HL}:{prefix}{i:02d}", f"u:{prefix.lower()}{i:02d}", "10", vol=vol, **kw)]
        return quotes

    def sides(self, wire):
        book = {k: D(q) for k, q in self.book_of(wire).items()}
        return {k for k, q in book.items() if q > 0}, {k for k, q in book.items() if q < 0}, book

    def test_off_by_default_and_the_default_decision_is_unchanged(self):
        self.assertIs(v2.ENGINE_CONFIG["X5"]["enabled"], False)
        self.assertEqual(v2.ENGINE_ORDER, ("SEED", "X3", "X3_REV", "X1A", "X4", "X5", "ROOF", "X2"))
        u = Universe()
        with_x5_off = self.run_plan(u.snapshot())[2]
        self.assertEqual(with_x5_off, self.run_plan(u.snapshot(), config(X5=dict(enabled=False, budget=0.9)))[2])
        self.assertEqual(len(with_x5_off["targets"]), 24)

    def test_long_the_highest_ratio_short_the_lowest(self):
        u = Universe(funding_step="0.000005")                                                   # quiet funding: no size shrink
        st, decision, wire, log = self.run_plan(u.snapshot(), ONLY_X5)
        longs, shorts, book = self.sides(wire)
        self.assertEqual((longs, shorts), (self.LONGS, self.SHORTS))
        self.assertLessEqual(u.gross(self.book_of(wire)), D("0.35") * (st.equity - self.exact_cost(st, self.book_of(wire))))
        self.assertGreater(u.gross(self.book_of(wire)), D("0.22") * E0)                         # the short side is whole; the long side shrinks with its 31-40 bp basis
        self.assertEqual({abs(q) * 10 for k, q in book.items() if q < 0}, {D(175000)})
        loud = Universe()                                                                        # funding up to 26 bp a day: the same names, smaller
        l2, s2, b2 = self.sides(self.run_plan(loud.snapshot(), ONLY_X5)[2])
        self.assertEqual((l2, s2), (self.LONGS, self.SHORTS))
        self.assertLess(loud.gross({k: str(v) for k, v in b2.items()}), D("0.20") * E0)
        for key, qty in book.items():
            self.assertLessEqual(v2.cost(qty, st.quotes[key]).impact_bp, 2)
            self.assertGreaterEqual(abs(qty) * 10, 10000)
            self.assertEqual(qty, v2._truncate(qty))
        # exactly the mirror image of what X2 does with this market (funding and basis rise with i there)
        x2_longs, x2_shorts, _ = self.sides(self.run_plan(u.snapshot(), ONLY_X2)[2])
        self.assertEqual((x2_longs, x2_shorts), (self.SHORTS, self.LONGS))

    def test_needs_neither_a_funding_prediction_nor_a_known_interval(self):
        quotes = self.pool()
        self.assertFalse(any("funding_rate_predicted" in q for q in quotes))
        self.assertNotIn("ZV01USDT", v2.BN_INTERVAL_H)
        self.assertEqual(self.run_plan(snap((), quotes), ONLY_X2)[2], {"targets": []})          # X2 has nothing to rank here
        longs, shorts, book = self.sides(self.run_plan(snap((), quotes), ONLY_X5)[2])
        self.assertEqual(longs, {f"{BN}:ZV{i:02d}USDT" for i in range(31, 41)})
        self.assertEqual(shorts, {f"{BN}:ZV{i:02d}USDT" for i in range(1, 11)})
        payload = json.dumps(snap((), quotes)).encode()                                          # and the file alone does the same:
        source = SHELL.read_text(encoding="utf-8").replace('"ROOF": dict(enabled=True,', '"ROOF": dict(enabled=False,').replace(
            '"SEED": dict(enabled=True,', '"SEED": dict(enabled=False,').replace(
            'DD_BUDGET = dict(enabled=True,', 'DD_BUDGET = dict(enabled=False,').replace(
            '"X5": dict(enabled=False, sleeve="alpha", budget=0.10,', '"X5": dict(enabled=True, sleeve="alpha", budget=0.35,')
        self.assertGreater(len(source), 100000)                                                  # far past what Windows takes on a command line
        done = run_source(source, payload)
        self.assertEqual((done.returncode, done.stderr), (0, b""))
        self.assertEqual({r["instrument"]: D(r["quantity"]) for r in json.loads(done.stdout)["targets"]}, book)

    def test_the_order_is_the_exact_ratio(self):
        # ratios that differ in the 30th decimal, and one exact tie broken by the ID
        base = D("0.1")
        def hl_vol(i):
            bn = D(1000000000 - 10000000 * i)
            ratio = base + (D(i) if i != 7 else D(8)) * D("1e-30")                              # 7 and 8 tie
            return str(bn * ratio)
        quotes = self.pool(hl_vol=hl_vol)
        st = self.state(snap((), quotes))
        ctx = v2.Ctx(st, ONLY_X5, 0)
        rows = v2.X5VolRatio(ONLY_X5["X5"]).rows(ctx)[0]
        self.assertEqual(rows[f"{BN}:ZV05USDT"][3], base + D("5e-30"))
        self.assertEqual(rows[f"{BN}:ZV07USDT"][3], rows[f"{BN}:ZV08USDT"][3])
        longs, shorts, book = self.sides(self.run_plan(snap((), quotes), ONLY_X5)[2])
        self.assertEqual(longs, {f"{BN}:ZV{i:02d}USDT" for i in range(31, 41)})
        self.assertEqual(shorts, {f"{BN}:ZV{i:02d}USDT" for i in range(1, 11)})
        # reverse the ratios and the book reverses with them: nothing else decides the side
        flipped = self.pool(hl_vol=lambda i: str(D(1000000000 - 10000000 * i) * (base - D(i) * D("1e-30"))))
        longs, shorts, book = self.sides(self.run_plan(snap((), flipped), ONLY_X5)[2])
        self.assertEqual(longs, {f"{BN}:ZV{i:02d}USDT" for i in range(1, 11)})
        self.assertEqual(shorts, {f"{BN}:ZV{i:02d}USDT" for i in range(31, 41)})

    def test_basket_against_an_independent_reference(self):
        from fractions import Fraction
        forty = {f"S{i:02d}": (D(10), D(10 ** 9 - i), D(1), D(i), None, D(0)) for i in range(40)}
        self.assertIsNone(v2.x5_basket(forty, {"GONE": D(5)}, E0, 0))                             # a holding without a row: do not judge
        self.assertIsNone(v2.x5_basket(dict(list(forty.items())[:39]), {}, E0, 0))                # 39 names: do not judge
        self.assertEqual(len(v2.x5_basket(forty, {}, E0, 0)), 20)
        self.assertEqual(v2.x5_basket(forty, {"GONE": D(5)}, E0, 1), {"GONE": D(5)})              # off the grid: untouched
        rnd = random.Random(523)
        for trial in range(200):
            names = [f"S{i:02d}" for i in range(rnd.choice([39, 40, 44, 60]))]
            rows = {s: (D(str(rnd.choice([0.5, 10, 250, 80000]))), D(rnd.randrange(10 ** 6, 10 ** 10)), D(rnd.choice([1, 20, 150, 500, 2000])),
                        D(rnd.randrange(0, 5000)) / 1000, rnd.choice([None, D(rnd.randrange(-400, 400)) / 10]), D(rnd.randrange(-600, 600)) / 10) for s in names}
            q = {s: D(rnd.choice([-1, 1])) * D(rnd.randrange(1, 10 ** 6)) / 100 for s in rnd.sample(names, rnd.choice([0, 0, 3, 12, 25]))}
            if rnd.random() < 0.1:
                q["GONE"] = D(5)                                                              # a holding the pool has no row for
            equity, hour, gross, phase, shrink = D(rnd.choice([10 ** 7, 9876543])), rnd.randrange(0, 48), D(str(rnd.choice([0.35, 0.25]))), rnd.choice([0, 0, 3]), rnd.random() < 0.6
            got = v2.x5_basket(dict(rows), dict(q), equity, hour, gross, phase, shrink, D(10000))
            # the same rule written again with exact fractions
            if hour % 6 != phase:
                want = dict(q)
            elif len(rows) < 40 or not set(q) <= set(rows):
                want = None
            else:
                pool = sorted(rows, key=lambda s: (-rows[s][1], s))[:40]
                order = sorted(pool, key=lambda s: (-Fraction(rows[s][3]), s))
                def lim(s):
                    if not shrink:
                        return Fraction(equity) * Fraction(gross) / 20
                    f, b = rows[s][4], rows[s][5]
                    return Fraction(equity) / 1000 / max(Fraction(1, 20), abs(Fraction(f)) / 200 if f is not None else 0, abs(Fraction(b)) / 200)
                def units(usd, price):
                    return D(int(usd / Fraction(price) * 10 ** 6)) / 10 ** 6
                want = {}
                for sign, side in ((1, order), (-1, order[::-1])):
                    budget, kept = Fraction(equity) * Fraction(gross) / 2, 0
                    for s in side[:20]:
                        if s in q and q[s] * sign > 0:
                            want[s] = sign * units(lim(s), rows[s][0]) if abs(Fraction(q[s])) * Fraction(rows[s][0]) > Fraction(3, 2) * lim(s) else q[s]
                            budget -= abs(Fraction(want[s])) * Fraction(rows[s][0])
                            kept += 1
                    if kept < 10 and budget > 0:
                        for s in [s for s in side[:10] if s not in want][:10 - kept]:
                            usd = min(budget / (10 - kept), lim(s), Fraction(2000000) / Fraction(rows[s][2]))
                            if usd >= 10000:
                                want[s] = sign * units(usd, rows[s][0])
                want = {s: x for s, x in want.items() if x}
            with self.subTest(trial=trial):
                self.assertEqual(got, want)

    def test_hold_band_exact_hold_and_rank_exit(self):
        u = Universe()
        first = u.snapshot()
        wire = self.run_plan(first, ONLY_X5)[2]
        held = apply(first, wire)
        book = self.book_of(wire)
        for _ in range(2):
            self.assertEqual(self.book_of(self.run_plan(held, ONLY_X5)[2]), book)                # exact copy
        def with_hl_volume(snapshot, i, vol):
            out = copy.deepcopy(snapshot)
            for q in out["quotes"]:
                if q["instrument"] == f"{HL}:P{i:02d}":
                    q["volume_24h_usd"] = vol
            return out
        # P40 (long) loses Hyperliquid volume: its ratio falls to between P25 and P26, still in the top 20 -> kept, not replaced
        ratio = lambda i: D(100000000) / D(1000000000 - 10000000 * i)
        mid = (ratio(25) + ratio(26)) / 2 * D(1000000000 - 10000000 * 40)
        self.assertEqual(self.book_of(self.run_plan(with_hl_volume(held, 40, str(mid)), ONLY_X5)[2]), book)
        # it falls to the very bottom: out of the long band, closed, and the next name by ratio (P30) comes in
        st, decision, moved, log = self.run_plan(with_hl_volume(held, 40, "1000"), ONLY_X5)
        new = self.book_of(moved)
        self.assertIn(("cut", "u:p40:x5_rank_exit"), log)
        self.assertNotIn(f"{BN}:P40USDT", new)
        self.assertGreater(D(new[f"{BN}:P30USDT"]), 0)
        self.assertEqual({k: v for k, v in new.items() if k in book}, {k: v for k, v in book.items() if k != f"{BN}:P40USDT"})
        # off the six-hour grid the same change is not acted on
        late = Universe(now=NOW + HOUR)
        off_grid = with_hl_volume(snap(held["account"]["positions"], late.quotes, now=NOW + HOUR), 40, "1000")
        self.assertEqual(self.book_of(self.run_plan(off_grid, ONLY_X5)[2]), book)

    def test_equal_weight_switch_and_minimum_leg(self):
        u = Universe()
        flat = ALL_OFF | {"X5": dict(config()["X5"], enabled=True, shrink=False)}
        _, _, book = self.sides(self.run_plan(u.snapshot(), flat)[2])
        sizes = sorted(abs(q) * 10 for q in book.values())                                       # 35% / 20 legs; the shell's own budget trims the last
        self.assertEqual((sizes[1:], D(170000) < sizes[0] <= D(175000)), ([D(175000)] * 19, True))
        thin = Universe(k="250")                                                                 # 2 bp at k = 250 is $8,000: under the $10,000 minimum
        self.assertEqual(self.run_plan(thin.snapshot(), ONLY_X5)[2], {"targets": []})
        smaller = ALL_OFF | {"X5": dict(config()["X5"], enabled=True, min_leg_usd=5000.0)}
        _, _, book = self.sides(self.run_plan(thin.snapshot(), smaller)[2])
        self.assertEqual({abs(q) * 10 for q in book.values()}, {D(7840)})                        # $8,000 less the shell's 2% sizing margin

    def test_pool_keeps_out_what_x1a_trades_and_everything_that_is_not_a_native_crypto_usdt_pair(self):
        u = Universe()
        adapter = v2.X5VolRatio(ONLY_X5["X5"])
        def rows(quotes, positions=()):
            st = self.state(snap(positions, quotes))
            ctx = v2.Ctx(st, config(X5=dict(enabled=True)), 0)
            ctx.groups = v2.held_groups(st)
            v2.classify(ctx.groups, v2.make_adapters(config(X5=dict(enabled=True))), ctx)
            return adapter.rows(ctx)
        got, excluded, _, _ = rows(u.quotes)
        self.assertEqual(len(got), 44)                                                           # the P pool; C1..C4 are 3 bp/h apart
        self.assertEqual(excluded, {f"u:c{i}" for i in range(1, 5)})
        extra = [perp(f"{BN}:P01USDC", "u:p01", "10", vol="9000000000"),                         # a USDC twin: not traded
                 perp(f"{BN}:Q1USDT", "u:q1", "10", vol="9000000000"), perp(f"{HL}:xyz:Q1", "u:q1", "10"),     # dex reference only
                 perp(f"{BN}:KORUUSDT", "u:koru-us", "10", vol="9000000000"), perp(f"{HL}:KORU", "u:koru-us", "10"),   # a listed share
                 perp(f"{BN}:T9USDT", "u:t9", "10", vol="9000000000"), perp(f"{HL}:T9", "u:t9", "10", vol=None)]       # no Hyperliquid volume
        self.assertEqual(set(rows(u.quotes + extra)[0]), set(got))
        quiet = [q if not q["instrument"].startswith(f"{HL}:C") else dict(q, funding_rate_predicted="0") for q in u.quotes]
        self.assertEqual(len(rows(quiet)[0]), 48)                                                # no longer dislocated: ordinary names
        pair = [position_of(u.by_id[f"{BN}:C1USDT"], "1000"), position_of(u.by_id[f"{HL}:C1"], "-1000")]
        got, excluded, _, _ = rows(quiet, pair)
        self.assertEqual((len(got), excluded), (47, {"u:c1"}))                                   # what X1A holds stays out
        def c_at(diff):                                                                          # Binance minus Hyperliquid funding = diff bp/h on C1..C4
            return [q if not q["instrument"].startswith(f"{HL}:C") else dict(q, funding_rate_predicted=str(-D(str(diff)) / 10000)) for q in u.quotes]
        self.assertEqual(len(rows(c_at("1.0"))[0]), 44)                                          # exactly 1.0 bp/h: out
        self.assertEqual(len(rows(c_at("0.99"))[0]), 48)
        far = [q if q["instrument"] != f"{HL}:P02" else dict(q, price="9.4") for q in u.quotes]  # 619 bp apart: not the same unit
        self.assertNotIn(f"{BN}:P02USDT", rows(far)[0])
        near = [q if q["instrument"] != f"{HL}:P02" else dict(q, price="9.6") for q in u.quotes]
        self.assertIn(f"{BN}:P02USDT", rows(near)[0])
        flagged = [dict(q, thin=True) if q["instrument"] == f"{BN}:P03USDT" else q for q in u.quotes]
        self.assertIn(f"{BN}:P03USDT", rows(flagged)[0])                                         # the flag alone does not matter by default
        strict = v2.X5VolRatio(dict(ONLY_X5["X5"], allow_thin=False))
        st = self.state(snap((), flagged))
        self.assertNotIn(f"{BN}:P03USDT", strict.rows(v2.Ctx(st, ONLY_X5, 0))[0])

    def test_next_to_x2_a_leg_belongs_to_whichever_keep_band_it_sits_in(self):
        u = Universe(funding_step="0.000005")
        both = config(X1A=dict(enabled=False), X5=dict(enabled=True, budget=0.25), X2=dict(budget=0.25))
        # X2's own book first (long P01..P10, short P31..P40), then X5 is switched on next to it
        first = u.snapshot()
        x2_only = config(X1A=dict(enabled=False), X2=dict(budget=0.25))
        held = apply(first, self.run_plan(first, x2_only)[2])
        st = self.state(held)
        ctx = v2.Ctx(st, both, 0)
        groups = v2.held_groups(st)
        v2.classify(groups, v2.make_adapters(both), ctx)
        self.assertEqual({g.owner for g in groups}, {"X2"})                                      # none of them is in X5's band on its side
        st, decision, wire, log = self.run_plan(held, both)
        self.assertEqual(self.book_of(wire), {p["instrument"]: p["quantity"] for p in held["account"]["positions"]})   # X5 wants the same names the other way: taken
        # an X5 book stays X5's while X2 runs beside it, and X2 does not close it
        x5_only = config(X1A=dict(enabled=False), X2=dict(enabled=False), X5=dict(enabled=True, budget=0.25))
        held = apply(first, self.run_plan(first, x5_only)[2])
        st = self.state(held)
        ctx = v2.Ctx(st, both, 0)
        groups = v2.held_groups(st)
        v2.classify(groups, v2.make_adapters(both), ctx)
        self.assertEqual({g.owner for g in groups}, {"X5"})
        st, decision, wire, log = self.run_plan(held, both)
        book = self.book_of(wire)
        self.assertEqual({k: v for k, v in book.items() if k in st.held()}, {p["instrument"]: p["quantity"] for p in held["account"]["positions"]})
        self.assertFalse([note for engine, note in log if engine == "cut"])
        self.assertLessEqual(u.gross(book), D("0.50") * E0)
        # an X5 long that has slipped to 15th of its side is still inside X5's keep band: X5's, and left alone
        ratio = lambda i: D(100000000) / D(1000000000 - 10000000 * i)
        slipped = copy.deepcopy(held)
        for q in slipped["quotes"]:
            if q["instrument"] == f"{HL}:P40":
                q["volume_24h_usd"] = str((ratio(25) + ratio(26)) / 2 * D(1000000000 - 10000000 * 40))
        st = self.state(slipped)
        groups = v2.held_groups(st)
        v2.classify(groups, v2.make_adapters(both), v2.Ctx(st, both, 0))
        self.assertEqual({g.underlying: g.owner for g in groups}["u:p40"], "X5")
        self.assertFalse([note for engine, note in self.run_plan(slipped, both)[3] if engine == "cut"])
        # the trend engine beside X2 (the older case of the same sharing rule): no trend, no claim
        with_x4 = config(X1A=dict(enabled=False), X4=dict(enabled=True, venues=(BN,)))
        lone = [position_of(u.by_id[f"{BN}:P05USDT"], "1000")]
        st = self.state(u.snapshot(lone))
        groups = v2.held_groups(st)
        v2.classify(groups, v2.make_adapters(with_x4), v2.Ctx(st, with_x4, 0))
        self.assertEqual([g.owner for g in groups], ["X2"])
        # run alone, X5 owns every lone Binance perpetual and closes one that is on the wrong side
        stray = [position_of(u.by_id[f"{BN}:P40USDT"], "-1000")]
        st, decision, wire, log = self.run_plan(u.snapshot(stray), ONLY_X5)
        self.assertIn(("cut", "u:p40:x5_rank_exit"), log)

    def test_cold_start_grid_and_pause_follow_x2(self):
        now = NOW + HOUR
        u = Universe(now=now)
        longs, shorts, book = self.sides(self.run_plan(snap((), u.quotes, now=now), ONLY_X5)[2])
        self.assertEqual((longs, shorts), (self.LONGS, self.SHORTS))                             # off the grid, nothing held: at once
        st, decision, wire, log = self.run_plan(snap((), u.quotes, now=now, equity="9895000"), ONLY_X5)
        self.assertEqual((wire, log), ({"targets": []}, [("X5", "paused:drawdown_level")]))
        small = [q for q in u.quotes if not any(f"P{i:02d}" in q["instrument"] for i in range(40, 45))]
        self.assertEqual(self.run_plan(snap((), small), ONLY_X5)[2], {"targets": []})            # 39 names: not judged


# =======================================================================================
# 14. v2.4 shadow: X3_REV, long Binance perpetual / short its IBKR proxy
# =======================================================================================
REV = ALL_OFF | {"X3_REV": dict(config()["X3_REV"], enabled=True)}


class T14ReverseProxy(Core):
    PERP, REF = f"{BN}:KORUUSDT", "ibkr:usequity:754315862"

    @staticmethod
    def market(symbol="KORUUSDT", bp_h="-13.92", nxt=19, vol="66900000", k="14.9", price="6.1", number=754315862, name="u:koru-us", **kw):
        """A 1h Binance share perpetual paying longs |bp_h| an hour, and the proxy priced from it."""
        mapped = perp(f"{BN}:{symbol}", name, price, s="1", k=k, pred=str(D(bp_h) / 10000), nxt_hour=nxt, vol=vol, **kw)
        return [mapped, proxy(number, mapped)]

    def rev(self, quotes, positions=(), cfg=REV, **top):
        st, decision, wire, log = self.run_plan(snap(positions, quotes, **top), cfg)
        return st, wire, log

    def test_off_by_default_and_frozen_base_untouched(self):
        self.assertIs(v2.ENGINE_CONFIG["X3_REV"]["enabled"], False)
        self.assertEqual(self.run_plan(snap((), self.market()))[2], {"targets": []})          # the shipped switches: nothing
        self.assertIn("KORUUSDT", REAL_INTERVALS)
        self.assertEqual(REAL_INTERVALS["KORUUSDT"], 1)

    def test_long_perpetual_short_proxy_one_capped_step(self):
        st, wire, log = self.rev(self.market())
        book = {k: D(v) for k, v in self.book_of(wire).items()}
        self.assertEqual(log, [("X3_REV", "u:koru-us:open")])
        self.assertEqual(set(book), {self.PERP, self.REF})
        self.assertGreater(book[self.PERP], 0)                                                # long the perpetual: it is paid
        self.assertEqual(book[self.REF], -book[self.PERP])                                    # short the proxy, same quantity
        self.assertEqual(book[self.PERP], v2._truncate(D(400000) * D("0.98") / D("6.1")))     # 4% of equity a leg, less the sizing margin
        self.assertLessEqual(v2.cost(book[self.PERP], st.quotes[self.PERP]).impact_bp, 12)
        self.assertLessEqual(2 * book[self.PERP] * D("6.1"), D("0.08") * E0)

    def test_hourly_net_threshold(self):
        # round trip on this pair: fees 5 + 2 and base slippage 1 + 1, both ways = 18 bp; impact of a full
        # $400,000 leg at k = 14.9 is 5.96 bp, four times = 23.84 bp; 41.84 bp over 24 h = 1.7433 bp/h.
        need = D(1) + D("41.84") / 24
        self.assertEqual(len(self.rev(self.market(bp_h="-2.7434"))[1]["targets"]), 2)
        self.assertEqual(self.rev(self.market(bp_h="-2.7433"))[1], {"targets": []})          # 0.0000333 bp/h short of it
        self.assertEqual(self.rev(self.market(bp_h="13.92"))[1], {"targets": []})            # funding pays SHORTS: not this engine's trade
        loose = ALL_OFF | {"X3_REV": dict(config()["X3_REV"], enabled=True, open_net_bp_h=0.0)}
        self.assertEqual(len(self.rev(self.market(bp_h="-1.75"), cfg=loose)[1]["targets"]), 2)
        self.assertEqual(self.rev(self.market(bp_h="-1.74"), cfg=loose)[1], {"targets": []})
        # a thin contract costs more to turn round: the same funding no longer clears
        self.assertEqual(self.rev(self.market(bp_h="-2.75", k="150"))[1], {"targets": []})
        self.assertGreater(need, D("2.7433"))
        self.assertLess(need, D("2.7434"))

    def test_protections(self):
        def refused(quotes, why, **top):
            st, wire, log = self.rev(quotes, **top)
            self.assertEqual((wire, log), ({"targets": []}, [("X3_REV", f"u:koru-us:refused:{why}")]))
        refused(self.market(vol="4999999.99"), "low_volume")
        refused(self.market(vol=None), "low_volume")
        self.assertEqual(len(self.rev(self.market(vol="5000000"))[1]["targets"]), 2)
        refused(self.market(symbol="ZZAUDITUSDT"), "interval_unknown:unknown")                # not in the table: no guessing
        refused(self.market(nxt=21), "interval_unknown:table_conflicts_with_next_funding")    # 1h contract "settling" in 2.5 h: contradicted
        self.assertEqual(len(self.rev(self.market(symbol="ZZAUDITUSDT"), signals={"bn_interval_h": {"ZZAUDITUSDT": 1}})[1]["targets"]), 2)
        refused(self.market(age=50_001), "quotes_not_ready")
        self.assertEqual(len(self.rev(self.market(age=50_000))[1]["targets"]), 2)
        refused(self.market(close_only=True), "quotes_not_ready")
        # 8h and 4h contracts are read per hour: -24 bp a settlement on an 8h clock is 3 bp/h
        self.assertEqual(len(self.rev(self.market(symbol="NVDAUSDT", bp_h="-24", nxt=24))[1]["targets"]), 2)
        self.assertEqual(self.rev(self.market(symbol="NVDAUSDT", bp_h="-21.9", nxt=24))[1], {"targets": []})
        # a proxy that does not show the perpetual's own price is not a proxy quote at all
        off = self.market()
        off[1]["price"] = "6.11"
        self.assertEqual(self.rev(off)[1], {"targets": []})
        real = self.market()
        real[1]["price_source"] = "ibkr"                                                      # a real IBKR price: basis is back
        st, wire, log = self.rev(real)
        self.assertEqual((wire, log), ({"targets": []}, [("X3_REV", "u:koru-us:refused:not_a_binance_proxy_pair")]))
        hl = perp(f"{HL}:xyz:KORU", "u:koru-us", "6.1", pred="-0.001392")                     # a proxy mapped to a dex perpetual: not read
        self.assertEqual(self.rev([hl, proxy(754315862, hl)])[1:], ({"targets": []}, []))
        blind = self.market()
        del blind[0]["impact_bps_per_million"], blind[1]["impact_bps_per_million"]
        self.assertEqual(self.rev(blind)[1], {"targets": []})

    def walk(self, snapshot, cfg=REV, hours=7):
        trace = []
        for _ in range(hours):
            st, decision, wire, log = self.run_plan(snapshot, cfg)
            held = st.held()
            snapshot = apply(snapshot, wire)
            now = {p["instrument"]: D(p["quantity"]) for p in snapshot["account"]["positions"]}
            trace.append(dict(wire=wire, log=log, perp=now.get(self.PERP, D(0)), ref=now.get(self.REF, D(0)),
                              impact=max((v2.cost(now.get(k, D(0)) - held.get(k, D(0)), st.quotes[k]).impact_bp for k in set(now) | set(held)), default=D(0))))
        return trace

    def test_built_and_left_in_twelve_bp_steps(self):
        quotes = self.market(k="100", price="50")
        trace = self.walk(snap((), quotes))
        self.assertEqual([step["perp"] for step in trace], [D("2352"), D("4704"), D("7056"), D("7981.12")] + [D("7981.12")] * 3)
        self.assertTrue(all(step["ref"] == -step["perp"] for step in trace))
        self.assertEqual([step["log"] for step in trace[:4]], [[("X3_REV", "u:koru-us:open")]] + [[("X3_REV", "u:koru-us:add")]] * 3)
        self.assertTrue(all(step["impact"] <= 12 for step in trace))
        self.assertTrue(all(set(step["wire"]) == {"targets"} and not step["log"] for step in trace[4:]))   # exact hold from 90% of target
        # funding fades under 0.3 bp/h: out in capped steps, the last one included
        faded = self.market(k="100", price="50", bp_h="-0.2")
        held = [position_of(faded[0], "8000"), position_of(faded[1], "-8000")]
        trace = self.walk(snap(held, faded), hours=5)
        self.assertEqual([step["perp"] for step in trace], [D("5600.000001"), D("3200.000002"), D("800.000003"), D(0), D(0)])
        self.assertTrue(all(step["impact"] <= 12 for step in trace))
        self.assertEqual([step["log"] for step in trace[:4]], [[("cut", "u:koru-us:engine_exit_step")]] * 3 + [[("cut", "u:koru-us:engine_exit")]])
        kept = self.market(k="100", price="50", bp_h="-0.3")                                  # at the keep threshold: held, not grown
        st, wire, log = self.rev(kept, held)
        self.assertEqual((self.book_of(wire), log), ({self.PERP: "8000", self.REF: "-8000"}, []))
        # A held pair whose interval cannot be read is judged on the longest interval the venue uses,
        # the least its rate can be worth an hour: -5 bp a period is 0.625 bp/h (kept), -2 bp is 0.25 (leaves),
        # and funding that charges longs leaves whatever the interval.
        for rate, stays in (("-5", True), ("-2.4", True), ("-2.39", False), ("-2", False), ("5", False)):
            unknown = self.market(symbol="ZZAUDITUSDT", k="100", price="50", bp_h=rate)
            held_u = [position_of(unknown[0], "8000"), position_of(unknown[1], "-8000")]
            st, wire, log = self.rev(unknown, held_u)
            with self.subTest(rate=rate):
                self.assertEqual(self.book_of(wire) == {f"{BN}:ZZAUDITUSDT": "8000", self.REF: "-8000"}, stays)
                self.assertEqual(("cut", "u:koru-us:engine_exit_step") in log, not stays)
        blind = self.market(symbol="ZZAUDITUSDT", k="100", price="50")                        # no prediction at all: no reading, kept
        for field in ("funding_rate_predicted", "funding_predicted_ms", "next_funding_ms"):
            del blind[0][field]
        held_b = [position_of(blind[0], "8000"), position_of(blind[1], "-8000")]
        self.assertEqual(self.book_of(self.rev(blind, held_b)[1]), {f"{BN}:ZZAUDITUSDT": "8000", self.REF: "-8000"})

    SWITCHED = (("KORUUSDT", 754315862, "u:koru-us"), ("SOXSUSDT", 892340391, "u:soxs-us"), ("SOXLUSDT", 73340487, "u:soxl-us"))
    EARLY, LATE = MIDNIGHT + HOUR + 30 * 60_000, MIDNIGHT + 7 * HOUR + 30 * 60_000           # 01:30 and 07:30 UTC

    def test_interval_switch_needs_fresh_evidence(self):
        """Three contracts the shipped table has at 1h that settle every 8h again, next at 08:00 UTC.
        At 01:30 the table is contradicted by the quote. At 07:30 it is not: 08:00 is the next
        settlement on a 1h clock and on an 8h clock alike. Read as 1h, -5 bp a period looks like
        5 bp/h; it is 0.625 bp/h. Without a signal nothing is opened at either time, at any rate."""
        for symbol, number, name in self.SWITCHED:
            self.assertEqual(REAL_INTERVALS[symbol], 1)
            for now, reason in ((self.EARLY, "table_conflicts_with_next_funding"), (self.LATE, "interval_ambiguous")):
                def go(rate, signal=None, key=None):
                    quotes = self.market(symbol, rate, nxt=8, number=number, name=name, now=now)
                    top = {"signals": {"bn_interval_h": {key or f"{BN}:{symbol}": signal}}} if signal else {}
                    st, wire, log = self.rev(quotes, now=now, **top)
                    return len(wire["targets"]), log
                refusal = [("X3_REV", f"{name}:refused:interval_unknown:{reason}")]
                with self.subTest(symbol=symbol, hour=(now // HOUR) % 24):
                    self.assertEqual(go("-5"), (0, refusal))
                    self.assertEqual(go("-40"), (0, refusal))                                 # however much it seems to pay
                    self.assertEqual(go("-400"), (0, refusal))
                    self.assertEqual(go("-5", 8), (0, []))                                    # verified 8h: 0.625 bp/h, under the threshold
                    self.assertEqual(go("-40", 8), (2, [("X3_REV", f"{name}:open")]))         # verified 8h: 5 bp/h
                    self.assertEqual(go("-40", 8, symbol)[0], 2)                              # the signal may be keyed by symbol
                    self.assertEqual(go("-40", 4), (0, [("X3_REV", f"{name}:refused:interval_unknown:" +
                                                         ("signal_conflicts_with_next_funding" if now == self.EARLY else "interval_ambiguous" if False else "signal_conflicts_with_next_funding")
                                                         )]) if now == self.EARLY else (2, [("X3_REV", f"{name}:open")]))
            # a signal that the quote itself contradicts is not believed either
            quotes = self.market(symbol, "-40", nxt=8, number=number, name=name, now=self.EARLY)
            st, wire, log = self.rev(quotes, now=self.EARLY, signals={"bn_interval_h": {symbol: 1}})
            self.assertEqual((wire, log), ({"targets": []}, [("X3_REV", f"{name}:refused:interval_unknown:signal_conflicts_with_next_funding")]))

    def test_strict_reading_of_the_table(self):
        def read(symbol, now, nxt, strict=True, pred="-0.0005"):
            quote = perp(f"{BN}:{symbol}", "u:x-us", "50", pred=pred, nxt_hour=nxt, now=now)
            st = self.state(snap((), [quote], now=now))
            return v2.bn_interval(st.quotes[f"{BN}:{symbol}"], st, strict=strict)
        four = sorted(k for k, v in REAL_INTERVALS.items() if v == 4)[0]
        at = lambda hour: MIDNIGHT + hour * HOUR + 30 * 60_000
        self.assertEqual(REAL_INTERVALS["NVDAUSDT"], 8)
        # 1h entry: usable while the next settlement is off the 4h clock
        self.assertEqual(read("KORUUSDT", at(18), 19), (1, "table"))
        self.assertEqual(read("KORUUSDT", at(1), 2), (1, "table"))
        self.assertEqual(read("KORUUSDT", at(19), 20), (None, "interval_ambiguous"))          # 20:00 is also a 4h settlement
        self.assertEqual(read("KORUUSDT", at(7), 8), (None, "interval_ambiguous"))            # ... 08:00 a 4h and an 8h one
        self.assertEqual(read("KORUUSDT", at(23), 24), (None, "interval_ambiguous"))
        # 4h entry: usable while the next settlement is off the 8h clock
        self.assertEqual(read(four, at(3), 4), (4, "table"))
        self.assertEqual(read(four, at(1), 4), (4, "table"))
        self.assertEqual(read(four, at(7), 8), (None, "interval_ambiguous"))
        self.assertEqual(read(four, at(4), 8), (None, "interval_ambiguous"))
        self.assertEqual(read(four, at(3), 8), (None, "table_conflicts_with_next_funding"))   # 4.5 h away
        # 8h entry: nothing longer to confuse it with
        self.assertEqual(read("NVDAUSDT", at(7), 8), (8, "table"))
        self.assertEqual(read("NVDAUSDT", at(0), 8), (8, "table"))
        self.assertEqual(read("NVDAUSDT", at(7), 12), (None, "table_conflicts_with_next_funding"))
        # no next settlement in the quote: nothing fresh to confirm the table with
        self.assertEqual(read("KORUUSDT", at(18), 19, pred=None), (None, "table_not_confirmed_by_next_funding"))
        self.assertEqual(read("NVDAUSDT", at(7), 8, pred=None), (None, "table_not_confirmed_by_next_funding"))
        self.assertEqual(read("ZZAUDITUSDT", at(18), 19), (None, "unknown"))
        # every other engine reads as v2.3 did, unless the switch is thrown
        self.assertIs(v2.STRICT_INTERVAL_CLOCK, False)
        self.assertEqual(read("KORUUSDT", at(7), 8, strict=False), (1, "table"))
        self.assertEqual(read("KORUUSDT", at(18), 19, strict=False, pred=None), (1, "table"))
        with mock.patch.object(v2, "STRICT_INTERVAL_CLOCK", True):
            self.assertEqual(read("KORUUSDT", at(7), 8, strict=False), (None, "interval_ambiguous"))
        with mock.patch.object(v2, "INTERVAL_CANDIDATES", (1, 2, 4, 8)):                      # were a 2h clock ever in use
            self.assertEqual(read("KORUUSDT", at(1), 2), (None, "interval_ambiguous"))
            self.assertEqual(read("KORUUSDT", at(18), 19), (1, "table"))

    def test_target_hold_band_and_smallest_step(self):
        # k = 200: 50 bp of total impact is $250,000 a leg (5,000 units), under the 4% cap; one 12 bp step is $60,000
        thin = self.market(k="200", price="50")
        trace = self.walk(snap((), thin), hours=6)
        self.assertEqual([step["perp"] for step in trace], [D(1176), D(2352), D(3528), D(4704), D(4704), D(4704)])   # kept from 90% of 5,000
        self.assertTrue(all(step["impact"] <= 12 for step in trace))
        part = [position_of(thin[0], "4400"), position_of(thin[1], "-4400")]                  # under 90%: topped up by what is missing, not by a step
        self.assertEqual(self.book_of(self.rev(thin, part)[1]), {self.PERP: "4988", self.REF: "-4988"})
        quotes = self.market(k="100", price="50")                                             # target 8,000 units; kept from 7,200
        for size, after in (("7300", "7300"), ("7200", "7200"), ("7100", "7982")):
            held = [position_of(quotes[0], size), position_of(quotes[1], "-" + size)]
            st, wire, log = self.rev(quotes, held)
            with self.subTest(size=size):
                self.assertEqual(self.book_of(wire), {self.PERP: after, self.REF: "-" + after})
                self.assertEqual(log, [] if after == size else [("X3_REV", "u:koru-us:add")])
        # a step under $10,000 a leg is not sent: here the engine's budget leaves $3,500 a leg
        tight = ALL_OFF | {"X3_REV": dict(config()["X3_REV"], enabled=True, budget=0.0722)}
        held = [position_of(quotes[0], "7150"), position_of(quotes[1], "-7150")]
        st, wire, log = self.rev(quotes, held, cfg=tight)
        self.assertEqual((self.book_of(wire), log), ({self.PERP: "7150", self.REF: "-7150"}, [("X3_REV", "u:koru-us:step_below_minimum")]))
        # legs that are not the same size are left exactly as they are
        uneven = [position_of(quotes[0], "4000"), position_of(quotes[1], "-3999")]
        st, wire, log = self.rev(quotes, uneven)
        self.assertEqual((self.book_of(wire), log), ({self.PERP: "4000", self.REF: "-3999"}, []))

    def test_only_a_proxy_of_this_very_perpetual_is_a_pair(self):
        bn = perp(self.PERP, "u:koru-us", "6.1", k="14.9", pred="-0.001392", nxt_hour=19, vol="66900000")
        dex = perp(f"{HL}:xyz:KORU", "u:koru-us", "6.1", pred="-0.001392")
        other = proxy(754315862, dex)                                                         # priced from the dex perpetual, not from Binance
        held = [position_of(bn, "1000"), position_of(other, "-1000")]
        st = self.state(snap(held, [bn, dex, other]))
        groups = v2.held_groups(st)
        v2.classify(groups, v2.make_adapters(REV), v2.Ctx(st, REV, 0))
        self.assertEqual([g.owner for g in groups], [None])
        self.assertEqual(self.book_of(self.rev([bn, dex, other], held)[1]), {self.PERP: "1000", "ibkr:usequity:754315862": "-1000"})

    def test_engine_refuses_on_its_own_strict_reading(self):
        quotes = self.market(nxt=8, now=self.LATE)
        st = self.state(snap((), quotes, now=self.LATE))
        engine = v2.X3Reverse(REV["X3_REV"])
        ctx = v2.Ctx(st, REV, 0)
        self.assertEqual(engine.refusal(st.quotes[self.PERP], st.quotes[self.REF], ctx), "interval_unknown")
        self.assertIsNone(engine.carry_bp_h(st.quotes[self.PERP], ctx))
        self.assertAlmostEqual(engine.carry_bp_h(st.quotes[self.PERP], ctx, held=True), 13.92 / 8, places=12)
        ok = self.state(snap((), self.market()))                                              # 18:30, next 19:00: the clock confirms 1h
        self.assertEqual(engine.refusal(ok.quotes[self.PERP], ok.quotes[self.REF], v2.Ctx(ok, REV, 0)), "")
        self.assertAlmostEqual(engine.carry_bp_h(ok.quotes[self.PERP], v2.Ctx(ok, REV, 0)), 13.92, places=12)

    def test_held_pair_through_an_unreadable_hour(self):
        for rate, stays in (("-5", True), ("-2", False)):                                     # 07:30, next 08:00: read at 8h while held
            quotes = self.market(k="100", price="50", bp_h=rate, nxt=8, now=self.LATE)
            held = [position_of(quotes[0], "4000"), position_of(quotes[1], "-4000")]          # half built
            st, wire, log = self.rev(quotes, held, now=self.LATE)
            with self.subTest(rate=rate):
                if stays:                                                                     # kept exactly, and NOT grown on an unread interval
                    self.assertEqual(self.book_of(wire), {self.PERP: "4000", self.REF: "-4000"})
                    self.assertEqual(log, [("X3_REV", "u:koru-us:refused:interval_unknown:interval_ambiguous")])
                else:
                    self.assertIn(("cut", "u:koru-us:engine_exit_step"), log)
                    self.assertLess(D(self.book_of(wire)[self.PERP]), 4000)

    def test_ownership_budget_and_the_forward_engine(self):
        quotes = self.market(k="100", price="50")
        short_proxy = [position_of(quotes[0], "1000"), position_of(quotes[1], "-1000")]
        long_proxy = [position_of(quotes[0], "-1000"), position_of(quotes[1], "1000")]
        def owner(positions, cfg):
            st = self.state(snap(positions, quotes))
            groups = v2.held_groups(st)
            v2.classify(groups, v2.make_adapters(cfg), v2.Ctx(st, cfg, 0))
            return groups[0].owner
        both = ALL_OFF | {"X3": dict(config()["X3"], enabled=True), "X3_REV": dict(config()["X3_REV"], enabled=True)}
        only_forward = ALL_OFF | {"X3": dict(config()["X3"], enabled=True)}
        self.assertEqual((owner(short_proxy, both), owner(long_proxy, both)), ("X3_REV", "X3"))
        self.assertEqual((owner(short_proxy, REV), owner(long_proxy, REV)), ("X3_REV", None))
        self.assertEqual((owner(short_proxy, only_forward), owner(long_proxy, only_forward)), ("X3", "X3"))    # as in v2.3
        self.assertEqual((owner(short_proxy, config()), owner(long_proxy, config())), (None, None))
        # a short-proxy pair nobody runs is a neutral pair: copied exactly
        self.assertEqual(self.book_of(self.run_plan(snap(short_proxy, quotes))[2]), {self.PERP: "1000", self.REF: "-1000"})
        # the wrong way round for this engine: not grown, not judged
        self.assertEqual(self.book_of(self.rev(quotes, long_proxy)[1]), {self.PERP: "-1000", self.REF: "1000"})
        # 16% of budget is two pairs of 8%; a third waits
        three = self.market() + self.market("SOXSUSDT", "-6.33", number=892340391, name="u:soxs-us") + self.market("SOXLUSDT", "-3.9", number=73340487, name="u:soxl-us")
        st, wire, log = self.rev(three, cfg=ALL_OFF | {"X3_REV": dict(config()["X3_REV"], enabled=True, max_new=3)})
        book = self.book_of(wire)
        self.assertEqual(log, [("X3_REV", "u:koru-us:open"), ("X3_REV", "u:soxs-us:open"), ("X3_REV", "u:soxl-us:open")])   # best funding first
        self.assertGreater(D(book[f"{BN}:SOXSUSDT"]) * D("6.1"), D(391000))                   # two whole pairs of 8% ...
        self.assertLess(D(book[f"{BN}:SOXLUSDT"]) * D("6.1"), D(16000))                       # ... and the third gets what is left of 16%
        gross = sum(abs(D(q)) * D("6.1") for q in book.values())
        self.assertLessEqual(gross, D("0.16") * E0)
        self.assertGreater(gross, D("0.155") * E0)
        # the zero-basis sleeve is not halved at orange; it leaves at the lock
        held = [position_of(quotes[0], "8000"), position_of(quotes[1], "-8000")]
        self.assertEqual(self.book_of(self.rev(quotes, held, equity="9830000")[1]), {self.PERP: "8000", self.REF: "-8000"})
        self.assertEqual(self.book_of(self.rev(quotes, held, equity="9755000")[1]), {self.PERP: "0", self.REF: "0"})

    def test_live_snapshot_proposes_the_liquid_share_perpetuals_only(self):
        path = HERE.parents[1] / "external_probe" / "fixtures" / "replay_snapshot_live_2142.json"
        if not path.exists():
            self.skipTest("live fixture not next to this checkout")
        snapshot = json.loads(path.read_text(encoding="utf-8"))
        snapshot["account"]["positions"] = []
        st, decision, wire, log = self.run_plan(snapshot, REV)
        book = {k: D(v) for k, v in self.book_of(wire).items()}
        perps = {k for k in book if k.startswith(BN)}
        # KORU at -13.9 bp/h clears; SOXS at -3.25 bp/h does not: its round trip (3 bp slippage legs) is 2.44 bp/h over a day
        self.assertEqual(perps, {f"{BN}:KORUUSDT"})
        eager = ALL_OFF | {"X3_REV": dict(config()["X3_REV"], enabled=True, open_net_bp_h=0.5)}
        self.assertEqual({k for k in self.book_of(self.run_plan(snapshot, eager)[2]) if k.startswith(BN)}, {f"{BN}:KORUUSDT", f"{BN}:SOXSUSDT"})
        for key in perps:
            self.assertGreater(book[key], 0)
            self.assertGreaterEqual(st.quotes[key].volume, 5000000)
        self.assertEqual(sorted(q for k, q in book.items() if k.startswith("ibkr")), sorted(-book[k] for k in perps))
        self.assertFalse([k for k in book if k.startswith(HL)])


# =======================================================================================
# 15. v2.4 shadow: ROOF, the two-spot-volume ratio
# =======================================================================================
ONLY_ROOF = ALL_OFF | {"ROOF": dict(config()["ROOF"], enabled=True)}


def roof_market(now=NOW, n=44, end=None, ratio=None, **perp_kw):
    """n coins, each with a USDT perpetual and USDT / USDC spot markets whose 24h volumes carry one
    end stamp (today's 00:00 UTC). Ratios put coins 1..10 at the centre (best scores), 11..30 above
    it (mildly marked down) and 31..n far below it (worst)."""
    end = (now // (24 * HOUR)) * 24 * HOUR if end is None else end
    def default_ratio(i):
        if i <= 10:
            return D("0.10") - D(i) / 100000                    # u just under 0
        if i <= 30:
            return D("0.16") + D(i) / 1000                      # u about +0.5 .. +0.64: score about -0.13
        return D("0.01") / i                                    # u under -5.7: the worst
    quotes = []
    for i in range(1, n + 1):
        name, r = f"u:r{i:02d}", (ratio or default_ratio)(i)
        usdt_vol = D(50000000)
        quotes.append(perp(f"{BN}:R{i:02d}USDT", name, "10", vol=str(1000000000 - 10000000 * i), now=now, volume_end_ms=end, **perp_kw))
        for quote_ccy, vol in (("USDT", usdt_vol), ("USDC", usdt_vol * r)):
            quotes.append({"instrument": f"{BN}:spot:R{i:02d}{quote_ccy}", "venue": BN, "underlying": name, "market": "spot", "price": "10",
                           "bid": "9.99", "ask": "10.01", "fee_bps": "10", "slippage_bps": "3", "impact_bps_per_million": "50",
                           "price_source": "datahub", "as_of_ms": now - 1000, "volume_24h_usd": str(vol), "volume_end_ms": end})
    return quotes


class T15Roof(Core):
    LONGS = {f"{BN}:R{i:02d}USDT" for i in range(1, 11)}
    SHORTS = {f"{BN}:R{i:02d}USDT" for i in range(31, 41)}

    def sides(self, wire):
        book = {k: D(q) for k, q in self.book_of(wire).items()}
        return {k for k, q in book.items() if q > 0}, {k for k, q in book.items() if q < 0}, book

    def test_off_by_default(self):
        self.assertIs(v2.ENGINE_CONFIG["ROOF"]["enabled"], False)
        cfg = v2.ENGINE_CONFIG["ROOF"]
        self.assertEqual((cfg["budget"], cfg["period_h"], cfg["max_volume_age_h"], cfg["center"], cfg["right_slope"]), (0.15, 24, 26, 0.10, 0.25))
        self.assertEqual(self.run_plan(snap((), roof_market()))[2], {"targets": []})

    def test_score_is_the_asymmetric_roof(self):
        st = self.state(snap((), roof_market(ratio=lambda i: D(i) / 100)))                    # R = 1% .. 44%
        rows = v2.RoofCrossSection(ONLY_ROOF["ROOF"]).rows(v2.Ctx(st, ONLY_ROOF, 0))[0]
        self.assertEqual(len(rows), 44)
        for i in (1, 5, 10, 11, 25, 44):
            u = math.log(i / 100 / 0.10)
            self.assertAlmostEqual(float(rows[f"{BN}:R{i:02d}USDT"][3]), min(u, -0.25 * u), places=12)
        self.assertEqual(rows[f"{BN}:R10USDT"][3], 0)                                         # at the centre: the top of the roof
        best = sorted(rows, key=lambda k: -rows[k][3])[:3]
        self.assertEqual(best, [f"{BN}:R10USDT", f"{BN}:R11USDT", f"{BN}:R12USDT"])           # just above the centre beats just below it
        self.assertLess(rows[f"{BN}:R09USDT"][3], rows[f"{BN}:R13USDT"][3])

    def test_cold_start_twenty_equal_legs_inside_fifteen_percent(self):
        quotes = roof_market()
        st, decision, wire, log = self.run_plan(snap((), quotes), ONLY_ROOF)                  # 18:30 UTC, not the daily hour: nothing on, so now
        longs, shorts, book = self.sides(wire)
        self.assertEqual((longs, shorts), (self.LONGS, self.SHORTS))
        sizes = sorted(abs(q) * 10 for q in book.values())
        self.assertEqual((sizes[1:], D(73000) < sizes[0] <= D(75000)), ([D(75000)] * 19, True))   # 15% / 20; the shell's budget trims the last
        self.assertLessEqual(sum(sizes), D("0.15") * (st.equity - self.exact_cost(st, self.book_of(wire))))
        for key, qty in book.items():
            self.assertLessEqual(v2.cost(qty, st.quotes[key]).impact_bp, 2)
        self.assertFalse([k for k in book if ":spot:" in k])                                  # the spot markets are read, never traded

    def test_judged_once_a_day_with_a_leg_on(self):
        first = snap((), roof_market())
        wire = self.run_plan(first, ONLY_ROOF)[2]
        book = self.book_of(wire)
        held = apply(first, wire)["account"]["positions"]
        flipped = lambda now: roof_market(now=now, ratio=lambda i: D("0.10") - D(45 - i) / 100000 if i > 34 else (D("0.01") / (45 - i) if i <= 10 else D("0.2")))
        for hours in (1, 2, 5, 7):                                                            # 19:30, 20:30, 23:30, 01:30: not the daily hour
            now = NOW + hours * HOUR
            self.assertEqual(self.book_of(self.run_plan(snap(held, flipped(now), now=now), ONLY_ROOF)[2]), book)
        now = NOW + 8 * HOUR                                                                  # 02:30 UTC next day: judged
        self.assertEqual((now // HOUR) % 24, 2)
        st, decision, wire, log = self.run_plan(snap(held, flipped(now), now=now), ONLY_ROOF)
        self.assertIn(("cut", "u:r01:roof_rank_exit"), log)
        longs, shorts, new = self.sides(wire)
        # the new best ten in the pool of 40 are R35..R40 and then R11..R14. R35..R40 are held SHORT: a leg is never
        # flipped in one call, so they are closed now and may be bought at the next daily judgement.
        self.assertEqual(longs, {f"{BN}:R{i:02d}USDT" for i in range(11, 15)})
        self.assertFalse({f"{BN}:R{i:02d}USDT" for i in range(35, 41)} & set(new))
        self.assertFalse(self.LONGS & set(new))

    def test_volume_freshness_and_synchronisation(self):
        day = (NOW // (24 * HOUR)) * 24 * HOUR
        opens = lambda quotes, now=NOW: len(self.run_plan(snap((), quotes, now=now), ONLY_ROOF)[2]["targets"])
        self.assertEqual(opens(roof_market(end=day)), 20)
        self.assertEqual(opens(roof_market(end=NOW - 26 * HOUR)), 20)                         # exactly 26 h old: the limit
        self.assertEqual(opens(roof_market(end=NOW - 26 * HOUR - 1)), 0)                      # one millisecond older: stale, nothing judged
        self.assertEqual(opens(roof_market(end=day - 24 * HOUR)), 0)                          # yesterday's sample at 18:30: 42.5 h
        self.assertEqual(opens(roof_market(end=NOW + 1)), 0)                                  # a sample from the future
        quotes = roof_market()
        for q in quotes:                                                                      # five coins whose USDC sample is a day behind
            if q["instrument"].endswith("USDC") and q["underlying"] in {f"u:r{i:02d}" for i in range(1, 6)}:
                q["volume_end_ms"] = day - 24 * HOUR
        self.assertEqual(opens(quotes), 0)                                                    # 39 synchronised names left: under forty
        quotes = roof_market(n=49)
        for q in quotes:
            if q["instrument"].endswith("USDC") and q["underlying"] in {f"u:r{i:02d}" for i in range(1, 6)}:
                q["volume_end_ms"] = day - HOUR                                               # fresh, but not the perpetual's stamp
        longs, shorts, book = (lambda w: ({k for k, v in w.items() if D(v) > 0}, None, w))(self.book_of(self.run_plan(snap((), quotes), ONLY_ROOF)[2]))
        self.assertEqual(len(book), 20)
        self.assertFalse(longs & {f"{BN}:R{i:02d}USDT" for i in range(1, 6)})                 # the unsynchronised five are simply not ranked
        for drop in ("volume_end_ms", "volume_24h_usd"):
            quotes = roof_market()
            for q in quotes:
                if q["instrument"].endswith("spot:R07USDT") or q["instrument"].endswith("spot:R08USDC") or q["instrument"] == f"{BN}:R09USDT":
                    q.pop(drop)
            st = self.state(snap((), quotes))
            rows = v2.RoofCrossSection(ONLY_ROOF["ROOF"]).rows(v2.Ctx(st, ONLY_ROOF, 0))[0]
            self.assertEqual(len(rows), 41, drop)
        quotes = [q for q in roof_market() if q["instrument"] != f"{BN}:spot:R03USDC"]        # no USDC market at all
        st = self.state(snap((), quotes))
        self.assertNotIn(f"{BN}:R03USDT", v2.RoofCrossSection(ONLY_ROOF["ROOF"]).rows(v2.Ctx(st, ONLY_ROOF, 0))[0])
        twin = roof_market() + [perp(f"{BN}:R01USDC", "u:r01", "10", vol="9000000000", volume_end_ms=day)]   # a USDC perpetual is not traded
        book = self.book_of(self.run_plan(snap((), twin), ONLY_ROOF)[2])
        self.assertEqual((len(book), f"{BN}:R01USDT" in book, f"{BN}:R01USDC" in book), (20, True, False))
        stricter = ALL_OFF | {"ROOF": dict(config()["ROOF"], enabled=True, max_volume_age_h=18)}
        self.assertEqual(len(self.run_plan(snap((), roof_market()), stricter)[2]["targets"]), 0)   # 18.5 h old against an 18 h limit

    def test_paused_from_the_yellow_level(self):
        quotes = roof_market()
        self.assertEqual(len(self.run_plan(snap((), quotes, equity="9905000"), ONLY_ROOF)[2]["targets"]), 20)
        st, decision, wire, log = self.run_plan(snap((), quotes, equity="9900000"), ONLY_ROOF)        # 1.00% down
        self.assertEqual((wire, [name for name, _ in log]), ({"targets": []}, ["ROOF"]))
        self.assertTrue(log[0][1].startswith("paused:"), log)
        st, decision, wire, log = self.run_plan(snap((), quotes, equity="9900100"), ONLY_ROOF)        # a hair above it: legs open until
        self.assertTrue(0 < len(wire["targets"]) < 20)                                                # the next one's cost would carry it there
        self.assertTrue(any(why.endswith(":cost_would_reach_pause_level") for _, why in log), log)
        self.assertGreater(st.equity - self.exact_cost(st, self.book_of(wire)), D(9900000))
        held = apply(snap((), quotes), self.run_plan(snap((), quotes), ONLY_ROOF)[2])["account"]["positions"]
        st, decision, wire, log = self.run_plan(snap(held, quotes, equity="9900000"), ONLY_ROOF)      # what is held stays as it is
        self.assertEqual(self.book_of(wire), {p["instrument"]: p["quantity"] for p in held})

    def test_names_with_dislocated_funding_or_an_x1a_pair_are_left_out(self):
        quotes = roof_market(n=46)
        longs = lambda wire: {k for k, q in self.book_of(wire).items() if D(q) > 0}
        r = lambda *numbers: {f"{BN}:R{i:02d}USDT" for i in numbers}
        self.assertEqual(longs(self.run_plan(snap((), quotes), ONLY_ROOF)[2]), r(*range(1, 11)))
        # v2.5.2 F2: with X1A off, funding-diff dislocation does NOT exclude ROOF names
        diffs = {"x1a": {"u:r01": {"diff_bp_h": 1.0}, "u:r02": {"diff_bp_h": -1.0}, "u:r03": {"diff_bp_h": 0.99}, "u:r04": {"diff_bp_h": -0.99}}}
        st, decision, wire, log = self.run_plan(snap((), quotes, signals=diffs), ONLY_ROOF)
        self.assertEqual(longs(wire), r(*range(1, 11)))
        self.assertEqual(len(self.book_of(wire)), 20)
        # with X1A enabled, exactly 1.0 bp/h either way is out; 0.99 is in
        x1a_off_signals = ALL_OFF | {"ROOF": dict(config()["ROOF"], enabled=True), "X1A": config()["X1A"]}
        st, decision, wire, log = self.run_plan(snap((), quotes, signals=diffs), x1a_off_signals)
        self.assertEqual(longs(wire), r(*range(3, 13)))
        self.assertEqual(len(self.book_of(wire)), 20)
        # a name X1A holds as a pair is out as well, whatever its funding
        pair_quotes = [perp(f"{HL}:R05", "u:r05", "10")]
        pair = [position_of(quotes[12], "1000"), position_of(pair_quotes[0], "-1000")]
        self.assertEqual(quotes[12]["instrument"], f"{BN}:R05USDT")
        with_x1a = ALL_OFF | {"ROOF": dict(config()["ROOF"], enabled=True), "X1A": config()["X1A"]}
        st, decision, wire, log = self.run_plan(snap(pair, quotes + pair_quotes), with_x1a)
        book = self.book_of(wire)
        self.assertEqual((book[f"{BN}:R05USDT"], book[f"{HL}:R05"]), ("1000", "-1000"))       # the pair is X1A's and is untouched
        self.assertEqual(longs(wire) - {f"{BN}:R05USDT"}, r(1, 2, 3, 4, 6, 7, 8, 9, 10, 11))
        loose = ALL_OFF | {"ROOF": dict(config()["ROOF"], enabled=True, exclude_diff_bp_h=5.0)}
        self.assertEqual(longs(self.run_plan(snap((), quotes, signals=diffs), loose)[2]), r(*range(1, 11)))

    def test_impact_cap_thin_flag_and_keep_band(self):
        st, decision, wire, log = self.run_plan(snap((), roof_market(k="100")), ONLY_ROOF)    # 2 bp at k = 100 is $20,000 a leg
        sizes = sorted(abs(D(q)) * 10 for q in self.book_of(wire).values())
        self.assertEqual(len(sizes), 20)
        self.assertTrue(all(D(19000) < size <= D(20000) for size in sizes), sizes)
        # the platform's thin flag: read by default (v2.3 erratum), left out on request
        flagged = roof_market(n=49)
        for q in flagged:
            if q["instrument"] in {f"{BN}:R{i:02d}USDT" for i in range(1, 6)}:
                q["thin"] = True
        longs = lambda w: {k for k, q in self.book_of(w).items() if D(q) > 0}
        self.assertEqual(longs(self.run_plan(snap((), flagged), ONLY_ROOF)[2]), self.LONGS)
        strict = ALL_OFF | {"ROOF": dict(config()["ROOF"], enabled=True, allow_thin=False)}
        self.assertEqual(longs(self.run_plan(snap((), flagged), strict)[2]), {f"{BN}:R{i:02d}USDT" for i in range(6, 16)})
        # with X2 also on, ROOF keeps what sits inside its keep band of twenty a side; the rest is X2's
        quotes = roof_market()
        by_id = {q["instrument"]: q for q in quotes}
        both = ALL_OFF | {"ROOF": dict(config()["ROOF"], enabled=True), "X2": config()["X2"]}
        def owner(key, qty):
            state = self.state(snap([position_of(by_id[key], qty)], quotes))
            groups = v2.held_groups(state)
            v2.classify(groups, v2.make_adapters(both), v2.Ctx(state, both, 0))
            return groups[0].owner
        self.assertEqual([owner(f"{BN}:R{i:02d}USDT", "1000") for i in (5, 15, 20, 21, 35)], ["ROOF", "ROOF", "ROOF", "X2", "X2"])
        self.assertEqual([owner(f"{BN}:R{i:02d}USDT", "-1000") for i in (5, 20, 21, 26, 40)], ["X2", "X2", "ROOF", "ROOF", "ROOF"])

    def test_basket_frame(self):
        forty = {f"S{i:02d}": (D(10), D(10 ** 9 - i), D(1), D(-i)) for i in range(40)}
        self.assertIsNone(v2.roof_basket(forty, {"GONE": D(5)}, E0, 2))
        self.assertIsNone(v2.roof_basket(dict(list(forty.items())[:39]), {}, E0, 2))
        self.assertEqual(v2.roof_basket(forty, {"S00": D(7)}, E0, 3), {"S00": D(7)})          # off the daily hour: untouched
        self.assertEqual(v2.roof_basket(forty, {"S00": D(7)}, E0, 26)["S00"], D(7))           # 26 % 24 == 2: judged, and S00 is kept
        got = v2.roof_basket(forty, {}, E0, 2)
        self.assertEqual({k for k, v in got.items() if v > 0}, {f"S{i:02d}" for i in range(10)})
        self.assertEqual({k for k, v in got.items() if v < 0}, {f"S{i:02d}" for i in range(30, 40)})
        self.assertEqual({abs(v) for v in got.values()}, {D(7500)})                           # $75,000 at $10
        thin = {k: (r[0], r[1], D(250), r[3]) for k, r in forty.items()}                      # 2 bp at k = 250 is $8,000: under the minimum
        self.assertEqual(v2.roof_basket(thin, {}, E0, 2), {})
        big = v2.roof_basket(forty, {"S00": D(11251), "S01": D(11250)}, E0, 2)                # more than 1.5 x $75,000: back to the limit
        self.assertEqual((big["S00"], big["S01"]), (D(7500), D(11250)))
        kept = v2.roof_basket(forty, {"S15": D(100), "S25": D(100)}, E0, 2)                   # 16th is inside the long keep band, 26th is not
        self.assertEqual((kept.get("S15"), kept.get("S25")), (D(100), None))

    def test_shares_lone_legs_with_x2_by_keep_band(self):
        u = Universe(funding_step="0.000005")
        quotes = u.quotes + roof_market()
        both = config(X1A=dict(enabled=False), ROOF=dict(enabled=True), X2=dict(budget=0.25))
        st, decision, wire, log = self.run_plan(snap((), quotes), both)
        book = self.book_of(wire)
        self.assertEqual(sum(1 for k in book if ":R" in k), 20)
        self.assertEqual(sum(1 for k in book if ":P" in k), 20)
        held = apply(snap((), quotes), wire)
        state = self.state(held)
        groups = v2.held_groups(state)
        v2.classify(groups, v2.make_adapters(both), v2.Ctx(state, both, 0))
        self.assertEqual({g.owner for g in groups if g.underlying.startswith("u:r")}, {"ROOF"})
        self.assertEqual({g.owner for g in groups if g.underlying.startswith("u:p")}, {"X2"})
        self.assertEqual(self.book_of(self.run_plan(held, both)[2]), book)                    # and both books are held exactly
        by_id = {q["instrument"]: q for q in quotes}
        wrong = [position_of(by_id[f"{BN}:R05USDT"], "-1000")]                                # run alone, ROOF owns every lone Binance perpetual
        self.assertEqual(self.book_of(self.run_plan(snap(wrong, quotes), ONLY_ROOF)[2]), {f"{BN}:R05USDT": "-1000"})   # 18:30 is not its hour
        at_18 = ALL_OFF | {"ROOF": dict(config()["ROOF"], enabled=True, phase=18)}
        st, decision, wire, log = self.run_plan(snap(wrong, quotes), at_18)
        self.assertIn(("cut", "u:r05:roof_rank_exit"), log)
        stray = [position_of(u.by_id[f"{BN}:P05USDT"], "-1000")]                              # v2.5.2 F1: off-phase 1-leg missing-spot is preserved
        self.assertEqual(self.book_of(self.run_plan(snap(stray, quotes), ONLY_ROOF)[2]), {f"{BN}:P05USDT": "-1000"})
        # on the judging hour (18:00), a non-dual-spot orphan IS closed (omitted in default mode) and the basket fills the slot
        jbook = self.book_of(self.run_plan(snap(stray, quotes), at_18)[2])
        self.assertNotIn(f"{BN}:P05USDT", jbook)
        self.assertEqual(sum(1 for q in jbook.values() if D(q) != 0), 20)


# =======================================================================================
# 16. v2.4 shadow: the drawdown budget ceiling on total gross
# =======================================================================================
class T16DrawdownBudget(Core):
    def on(self, **kw):
        return mock.patch.dict(v2.DD_BUDGET, dict(enabled=True, **kw))

    def share(self, equity, peak="10000000"):
        return v2.dd_budget_share(self.state(snap((), [], equity=equity, peak=peak)))

    def test_formula_and_switch(self):
        self.assertIs(v2.DD_BUDGET["enabled"], False)
        self.assertIsNone(self.share("10000000"))                                             # off: no ceiling at all
        with self.on():
            self.assertEqual(self.share("10000000"), D("0.027") / D("0.095"))                 # 28.42% at the peak
            self.assertEqual(self.share("9900000"), (1 - D("0.97") * 10000000 / 9900000 - D("0.003")) / D("0.095"))
            self.assertAlmostEqual(float(self.share("9900000")), 0.181074, places=6)
            self.assertAlmostEqual(float(self.share("9800000")), 0.075832, places=6)
            self.assertEqual(self.share("9729187.5"), 0)                                      # 1 - 0.97 H / E = 0.003 is at E = 0.97 H / 0.997 = 9,729,187.56
            self.assertGreater(self.share("9729187.6"), 0)
            self.assertEqual(self.share("9700000"), 0)
            self.assertEqual(self.share("10000001"), D("0.027") / D("0.095"))                 # equity above the recorded peak is the peak
            self.assertIsNone(v2.dd_budget_share(self.state(snap((), [], peak=None))))
        with self.on(stress=0.19):
            self.assertEqual(self.share("10000000"), D("0.027") / D("0.19"))

    def test_ceiling_in_usd_on_a_given_equity(self):
        st = self.state(snap((), [], equity="9950000"))
        half = D("0.50")
        with self.on():
            self.assertEqual(v2.dd_limit_usd(D(9950000), st, half), (D("0.997") * 9950000 - D("0.97") * E0) / D("0.095"))
            self.assertEqual(v2.dd_limit_usd(D(9949000), st, half), (D("0.997") * 9949000 - D("0.97") * E0) / D("0.095"))   # $1,000 of cost: $10,494.74 less
            self.assertEqual(v2.dd_limit_usd(D(9729187), st, half), 0)                        # no room left: never negative
            self.assertEqual(v2.dd_limit_usd(D(9000000), st, half), 0)
            above = self.state(snap((), [], equity="10000500", peak="10000000"))              # equity over the recorded peak is the peak
            self.assertEqual(v2.dd_limit_usd(D(10000500), above, half), D("0.027") * D(10000500) / D("0.095"))
        with self.on(stress=0.02):                                                            # a loose stress rate: the shell's own total budget binds
            self.assertEqual(v2.dd_limit_usd(E0, self.state(snap((), [])), half), D(5000000))
            self.assertEqual(v2.dd_limit_usd(E0, self.state(snap((), [])), D("0.85")), D(8500000))
        with self.on(reserve=0.0):
            self.assertEqual(v2.dd_limit_usd(E0, self.state(snap((), [])), half), D("0.03") * E0 / D("0.095"))

    def test_new_positions_stop_at_the_ceiling(self):
        u = Universe(funding_step="0.000005")
        wide = config(X2=dict(tails=False), X1A=dict(max_new=4))
        free = u.gross(self.book_of(self.run_plan(u.snapshot(), wide)[2]))
        self.assertGreater(free, D("0.485") * E0)                                             # switched off: the B50 book
        with self.on():
            st, decision, wire, log = self.run_plan(u.snapshot(), wide)
            book = self.book_of(wire)
            e_post = st.equity - self.exact_cost(st, book)
            self.assertLessEqual(u.gross(book), D("0.027") / D("0.095") * e_post)
            self.assertGreater(u.gross(book), D("0.27") * E0)
            st, decision, wire, log = self.run_plan(u.snapshot(equity="9950000"), wide)       # 0.5% down: 23.3%
            self.assertLessEqual(u.gross(self.book_of(wire)), (1 - D("0.97") * 10000000 / 9950000 - D("0.003")) / D("0.095") * D(9950000))
            self.assertGreater(u.gross(self.book_of(wire)), D("0.22") * E0)

    def pairs(self, usd_each=700000, n=4, k="1"):
        quotes, held = [], []
        for i in range(1, n + 1):
            a, b = perp(f"{BN}:D{i}USDT", f"u:d{i}", "50", pred="0", k=k), perp(f"{HL}:D{i}", f"u:d{i}", "50", pred="0.0003", k=k)
            quotes += [a, b]
            held += [position_of(a, usd_each // 100), position_of(b, -(usd_each // 100))]
        return quotes, held

    OFF_GRID = MIDNIGHT + HOUR + 30 * 60_000                                                 # 01:30 UTC: not an X2 hour

    def after(self, st, wire):
        """(book, gross at the marks, ceiling on the equity left after the exact cost of the change)."""
        book = dict(st.held())
        sent = {row["instrument"]: D(row["quantity"]) for row in wire["targets"]}
        book = {**book, **sent} if wire.get("reduce_only") else sent
        spent = sum((v2.cost(book.get(k, D(0)) - q, st.quotes[k], k_fallback=D(2000)).adverse_cost for k, q in st.held().items() if book.get(k, D(0)) != q), D(0))
        spent += sum((v2.cost(q, st.quotes[k]).adverse_cost for k, q in book.items() if k not in st.held()), D(0))
        e_post = st.equity - spent
        peak = max(st.peak, st.equity)
        ceiling = max(D(0), min(D("0.50") * e_post, (D("0.997") * e_post - D("0.97") * peak) / D("0.095")))
        gross = sum(abs(q) * st.quotes[k].price for k, q in book.items())
        return book, gross, ceiling, e_post

    def forty_legs(self, share):
        """40 equal Binance legs at k = 1, 20 long and 20 short, this share of $10M in all: X2's book off its grid."""
        u = Universe(now=self.OFF_GRID, nxt_hour=4)
        qty = D(share) * E0 / 40 / 10
        held = [position_of(u.by_id[f"{BN}:P{i:02d}USDT"], str(qty if i <= 20 else -qty)) for i in range(1, 41)]
        return u.snapshot(held, now=self.OFF_GRID), {p["instrument"]: p["quantity"] for p in held}

    def test_forty_leg_book_against_the_ceiling_after_cost(self):
        # At the peak of $10M the ceiling before any cost is $2,842,105.26. The four books over it are the pre-check's.
        self.assertEqual((D("0.027") / D("0.095") * E0).quantize(D("0.01")), D("2842105.26"))
        for share, over in (("0.283", False), ("0.2842", False), ("0.28421", False), ("0.28422", True),
                            ("0.285", True), ("0.2865", True), ("0.288", True), ("0.32", True), ("0.45", True)):
            snapshot, exact = self.forty_legs(share)
            with self.on():
                st, decision, wire, log = self.run_plan(snapshot, ONLY_X2)
            book, gross, ceiling, e_post = self.after(st, wire)
            with self.subTest(share=share):
                self.assertLessEqual(gross, ceiling)                                          # on post-cost equity, no tolerance
                self.assertGreaterEqual(e_post, D("0.97") * E0)
                if not over:
                    self.assertEqual(self.book_of(wire), exact)
                    self.assertNotIn("dd_budget", [name for name, _ in log])
                    continue
                self.assertIs(wire.get("reduce_only"), True)
                self.assertIn(("dd_budget", "cut"), log)
                self.assertEqual(len([1 for name, why in log if name == "cut" and why.endswith(":dd_budget")]), 40)
                self.assertGreater(gross, ceiling - D("0.01"))                                # and not a cent more than it takes
                self.assertEqual(len({abs(q) for q in book.values()}), 1)                     # one common ratio, truncated toward zero
                self.assertEqual(sum(book.values()), 0)
                self.assertTrue(all(abs(q) < abs(D(exact[k])) and (q > 0) == (D(exact[k]) > 0) for k, q in book.items()))
            self.assertEqual(self.book_of(self.run_plan(snapshot, ONLY_X2)[2]), exact)        # switched off: v2.3 behaviour
        # The ceiling moves with the cost of the cut itself: on pre-cost equity the last book would still be over.
        snapshot, exact = self.forty_legs("0.45")
        with self.on():
            st, decision, wire, log = self.run_plan(snapshot, ONLY_X2)
        book, gross, ceiling, e_post = self.after(st, wire)
        self.assertGreater(E0 - e_post, 1000)
        self.assertLess(gross, D("0.027") / D("0.095") * E0 - 10000)

    def test_any_book_any_drawdown_ends_under_the_ceiling_or_says_so(self):
        rnd = random.Random(1609)
        checked = cut = 0
        for trial in range(60):
            k = rnd.choice(["1", "20", "150", "600", "2000"])
            u = Universe(now=self.OFF_GRID, nxt_hour=4, k=k, s=rnd.choice(["1", "3"]))
            held = []
            for i in rnd.sample(range(1, 45), rnd.randint(1, 40)):
                size = D(rnd.randrange(5000, 250000)) / 10
                held.append(position_of(u.by_id[f"{BN}:P{i:02d}USDT"], str(size if rnd.random() < 0.5 else -size)))
            for n in rnd.sample([1, 2, 3, 4], rnd.randint(0, 3)):
                size = rnd.choice(["2352", "8000", "20000"])
                held += [position_of(u.by_id[f"{BN}:C{n}USDT"], size), position_of(u.by_id[f"{HL}:C{n}"], "-" + size)]
            equity = str(rnd.randrange(9756000, 10000001))
            snapshot = u.snapshot(held, now=self.OFF_GRID, equity=equity)
            with self.on():
                st, decision, wire, log = self.run_plan(snapshot, config())
            book, gross, ceiling, e_post = self.after(st, wire)
            states = [why for name, why in log if name == "dd_budget"]
            with self.subTest(trial=trial, k=k, equity=equity):
                self.assertGreaterEqual(e_post, D("0.97") * E0)
                if states:                                                                    # a call that cuts opens nothing
                    self.assertTrue(all(abs(book.get(key, D(0))) <= abs(q) for key, q in st.held().items()))
                    self.assertFalse(set(book) - set(st.held()))
                if gross > ceiling:
                    self.assertTrue(states and states[0].startswith("over"), (states, gross, ceiling))
                    self.assertFalse(set(book) - set(st.held()))
                else:
                    self.assertFalse([s for s in states if s.startswith("over")])
                    checked += 1
                cut += "cut" in states
        self.assertGreater(checked, 30)
        self.assertGreater(cut, 15)

    def test_the_book_is_cut_to_the_ceiling_at_once(self):
        quotes, held = self.pairs()                                                           # 4 pairs x $700,000 = 28% of $10M
        exact = {p["instrument"]: p["quantity"] for p in held}
        with self.on():
            self.assertEqual(self.book_of(self.run_plan(snap(held, quotes), ONLY_X1A)[2]), exact)             # at the peak: 28% under 28.42%
            st, decision, wire, log = self.run_plan(snap(held, quotes, equity="9900000"), ONLY_X1A)           # 1% down: ceiling 18.1%
            self.assertIs(wire.get("reduce_only"), True)
            self.assertEqual(sorted(log), sorted([("cut", f"u:d{i}:dd_budget") for i in range(1, 5)] + [("dd_budget", "cut")]))
            book, left, ceiling, e_post = self.after(st, wire)
            self.assertLessEqual(left, ceiling)
            self.assertGreater(left, ceiling - D("0.01"))
            self.assertLess(ceiling, (D("0.997") * 9900000 - D("0.97") * E0) / D("0.095"))                    # the cut's own cost lowered it
            self.assertEqual(len({abs(q) for q in book.values()}), 1)                                         # pro rata, pairs stay matched
            fresh = quotes + [perp(f"{BN}:C1USDT", "u:c1", "50", pred="0"), perp(f"{HL}:C1", "u:c1", "50", pred="0.0003")]
            again = self.run_plan(snap(held, fresh, equity="9900000"), ONLY_X1A)                              # a new pair is on offer:
            self.assertFalse(any(":C1" in k for k in self.book_of(again[2])))                                 # nothing is opened in a call that cuts
            # No tolerance on the way down. $2.8M is the ceiling at E = (0.095 x 2.8M + 9.7M) / 0.997 = 9,995,987.96
            close = snap(held, quotes, equity="9995988")                                      # ceiling $2,800,000.38
            self.assertEqual(self.book_of(self.run_plan(close, ONLY_X1A)[2]), exact)
            near = snap(held, quotes, equity="9995987")                                       # ceiling $2,799,989.88: $10.12 over
            st, decision, wire, log = self.run_plan(near, ONLY_X1A)
            self.assertIs(wire.get("reduce_only"), True)
            book, left, ceiling, e_post = self.after(st, wire)
            self.assertLessEqual(left, ceiling)
            self.assertGreater(left, D(2799900))
        self.assertEqual(self.book_of(self.run_plan(snap(held, quotes, equity="9900000"), ONLY_X1A)[2]), exact)   # switched off: v2.3 behaviour

    def test_capped_steps_are_kept_and_the_state_says_over(self):
        # k = 100: a $350,000 leg cannot leave inside 12 bp; one step is $120,000 less a quantity step.
        quotes, held = self.pairs(k="100")
        with self.on():
            st, decision, wire, log = self.run_plan(snap(held, quotes, equity="9900000"), ONLY_X1A)           # yellow: the engine's cap stands
            book, left, ceiling, e_post = self.after(st, wire)
            self.assertIn(("dd_budget", "over"), log)
            self.assertGreater(left, ceiling)
            self.assertEqual({abs(q) for q in book.values()}, {D("4600.000001")})                             # 7,000 less $120,000 / $50, one step kept back
            for key, qty in book.items():
                self.assertLessEqual(v2.cost(qty - st.held()[key], st.quotes[key]).impact_bp, 12)
            fresh = quotes + [perp(f"{BN}:C1USDT", "u:c1", "50", pred="0"), perp(f"{HL}:C1", "u:c1", "50", pred="0.0003")]
            st, decision, wire, log = self.run_plan(snap(held, fresh, equity="9900000"), ONLY_X1A)
            self.assertIn(("dd_budget", "over"), log)
            self.assertFalse(any(":C1" in k for k in self.book_of(wire)))                                     # over the ceiling: nothing new
            # from the red level the cap no longer holds an exit back (and this sleeve leaves at red anyway)
            st, decision, wire, log = self.run_plan(snap(held, quotes, equity="9780000"), ONLY_X1A)
            book, left, ceiling, e_post = self.after(st, wire)
            self.assertLessEqual(left, ceiling)
            self.assertNotIn(("dd_budget", "over"), log)
            group = v2.held_groups(st)[0]
            adapter = v2.make_adapters(ONLY_X1A)[0]
            self.assertLess(v2.dd_step_cap(group, adapter, v2.Ctx(st, ONLY_X1A, 2)), D("0.35"))
            self.assertEqual(v2.dd_step_cap(group, adapter, v2.Ctx(st, ONLY_X1A, 3)), 1)
            self.assertEqual(v2.dd_step_cap(group, None, v2.Ctx(st, ONLY_X1A, 0)), 1)
        with self.on(respect_step_cap=False):                                                                 # the ceiling first, the cap second
            st, decision, wire, log = self.run_plan(snap(held, quotes, equity="9900000"), ONLY_X1A)
            book, left, ceiling, e_post = self.after(st, wire)
            self.assertLessEqual(left, ceiling)
            self.assertIn(("dd_budget", "cut"), log)

    def test_solver_states(self):
        def solve(held, quotes, equity, cuts=None):
            st = self.state(snap(held, quotes, equity=equity))
            ctx = v2.Ctx(st, ONLY_X1A, v2.ladder_tier(st.equity, st.peak))
            groups = v2.held_groups(st)
            adapters = v2.make_adapters(ONLY_X1A)
            v2.classify(groups, adapters, ctx)
            return v2.dd_budget_cuts(st, groups, {a.name: a for a in adapters}, dict(cuts or {}), ctx)
        quotes, held = self.pairs()
        heavy, _ = self.pairs(k="100")
        with self.on():
            self.assertEqual(solve(held, quotes, "10000000"), ({}, "within"))
            table, state = solve(held, quotes, "9900000")
            self.assertEqual((state, len(set(table.values())), set(table)), ("cut", 1, {f"u:d{i}" for i in range(1, 5)}))
            self.assertTrue(D("0.35") < table["u:d1"] < D("0.37"))                            # 28% down to 18.1%
            table, state = solve(held, heavy, "9900000")                                      # the same book where a step is $120,000 a leg
            self.assertEqual(state, "over")
            self.assertEqual(set(table.values()), {(D(2400) - D("0.000001")) / 7000})         # 12 bp at k = 100 and $50, one quantity step kept back
            # a holding already being cut by more keeps that cut; the others make up the rest
            table, state = solve(held, quotes, "9900000", {"u:d1": D(1)})
            self.assertEqual((state, table["u:d1"]), ("cut", D(1)))
            self.assertTrue(D("0.13") < table["u:d2"] < D("0.15"))                            # three pairs of 7% down to 18.1% in all
            self.assertEqual(len({table[f"u:d{i}"] for i in (2, 3, 4)}), 1)
        exact = {p["instrument"]: p["quantity"] for p in held}
        on_the_line = snap(held, quotes, equity="9700000")                                    # exactly on the line: no cost may be paid at all
        with self.on():
            st, decision, wire, log = self.run_plan(on_the_line, ONLY_X1A)
            self.assertEqual(self.book_of(wire), exact)                                       # the book stands, and the state says why it is over
            self.assertIn(("dd_budget", "over:no_affordable_exit"), log)
        with self.on(exempt_sleeves=("alpha",)):                                              # nothing counted: nothing over
            st, decision, wire, log = self.run_plan(on_the_line, ONLY_X1A)
            self.assertEqual((self.book_of(wire), [name for name, _ in log if name == "dd_budget"]), (exact, []))
        st, decision, wire, log = self.run_plan(on_the_line, ONLY_X1A)
        self.assertEqual((self.book_of(wire), [name for name, _ in log if name == "dd_budget"]), (exact, []))
        with self.on(regrow_min=-1.0):                                                        # even with the regrow gate out of the way,
            fresh = heavy + [perp(f"{BN}:C1USDT", "u:c1", "50", pred="0"), perp(f"{HL}:C1", "u:c1", "50", pred="0.0003")]
            st, decision, wire, log = self.run_plan(snap(held, fresh, equity="9900000"), ONLY_X1A)
            self.assertIn(("dd_budget", "over"), log)                                         # a book over the ceiling asks no engine for anything
            self.assertFalse([name for name, _ in log if name == "X1A"])
            self.assertFalse(any(":C1" in k for k in self.book_of(wire)))

    def test_an_add_is_checked_on_the_equity_its_own_cost_leaves(self):
        quotes = [perp(f"{BN}:C{i}USDT", f"u:c{i}", "50", pred="0") for i in range(1, 5)]
        quotes += [perp(f"{HL}:C{i}", f"u:c{i}", "50", pred="0.0003") for i in range(1, 5)]
        wide = ALL_OFF | {"X1A": dict(config()["X1A"], max_new=4)}
        start = snap((), quotes, equity="9950000")                                            # 0.5% down: the ceiling is 23.2%, under the venue caps
        with self.on(), mock.patch.object(v2, "SIZING_MARGIN", D(1)):                         # sized right up to the pre-cost ceiling
            st, decision, wire, log = self.run_plan(start, wide)
            book, gross, ceiling, e_post = self.after(st, wire)
            self.assertLessEqual(gross, ceiling)
            self.assertGreater(gross, D("0.21") * E0)
            # the third pair landed on the pre-cost ceiling and was over it once paid for: halved, as was the fourth
            self.assertEqual([why for name, why in log], ["u:c1:open", "u:c2:open", "u:c3:open_shrunk", "u:c4:open_shrunk"])
        with self.on():
            st, decision, wire, log = self.run_plan(start, wide)
            book, gross, ceiling, e_post = self.after(st, wire)
            self.assertLessEqual(gross, ceiling)
            self.assertGreater(gross, ceiling - 1000)
            self.assertEqual([why for name, why in log], ["u:c1:open", "u:c2:open", "u:c3:open", "u:c4:step_below_minimum"])   # the sizing margin alone was enough
        st, decision, wire, log = self.run_plan(start, wide)                                  # switched off: four pairs, no ceiling
        self.assertEqual([why for name, why in log], ["u:c1:open", "u:c2:open", "u:c3:open", "u:c4:open"])

    def test_nothing_is_added_back_until_there_is_room(self):
        quotes, held = self.pairs(usd_each=600000)                                            # 24% held
        more = quotes + [perp(f"{BN}:C1USDT", "u:c1", "50", pred="0"), perp(f"{HL}:C1", "u:c1", "50", pred="0.0003")]
        with self.on():
            st, decision, wire, log = self.run_plan(snap(held, more), ONLY_X1A)               # at the peak: 4.42% free, at least 3.5%
            self.assertIn(("X1A", "u:c1:open"), log)
            total = sum(abs(D(q)) * 50 for q in self.book_of(wire).values())
            self.assertLessEqual(total, D("0.027") / D("0.095") * E0)
            st, decision, wire, log = self.run_plan(snap(held, more, equity="9990000"), ONLY_X1A)     # ceiling 27.40%: 3.37% free
            self.assertEqual(log, [("entries", "blocked:dd_budget_regrow")])
            self.assertEqual(self.book_of(wire), {p["instrument"]: p["quantity"] for p in held})
            empty = self.run_plan(snap((), more, equity="9990000"), ONLY_X1A)                 # an empty book may always start
            self.assertIn(("X1A", "u:c1:open"), empty[3])
        with self.on(regrow_min=0.0):
            self.assertIn(("X1A", "u:c1:open"), self.run_plan(snap(held, more, equity="9990000"), ONLY_X1A)[3])
        with self.on(regrow_min=0.5):                                                         # however large the threshold, it only guards RE-adding
            self.assertIn(("X1A", "u:c1:open"), self.run_plan(snap((), more), ONLY_X1A)[3])
            self.assertEqual(self.run_plan(snap(held, more), ONLY_X1A)[3], [("entries", "blocked:dd_budget_regrow")])

    def test_a_sleeve_can_be_left_out_of_the_ceiling(self):
        quotes = T14ReverseProxy.market(k="100", price="50")
        pair = [position_of(quotes[0], "8000"), position_of(quotes[1], "-8000")]              # $800,000 of zero-basis pair
        with self.on():
            st, decision, wire, log = self.run_plan(snap(pair, quotes, equity="9730000"), REV)        # 2.7% down: ceiling 0.01%
            self.assertIn(("cut", "u:koru-us:lock"), log)                                     # past the lock anyway
            st, decision, wire, log = self.run_plan(snap(pair, quotes, equity="9780000"), REV)        # 2.2% down: ceiling 5.5% = $537,000
            self.assertIn(("cut", "u:koru-us:dd_budget"), log)
        with self.on(exempt_sleeves=("anchor",)):
            st, decision, wire, log = self.run_plan(snap(pair, quotes, equity="9780000"), REV)
            self.assertEqual(self.book_of(wire), {p["instrument"]: p["quantity"] for p in pair})


# =======================================================================================
# 17. v2.4 shadow: the eligibility seed
# =======================================================================================
SEEDED = config(SEED=dict(enabled=True))
ONLY_SEED = ALL_OFF | {"SEED": dict(config()["SEED"], enabled=True)}


class T17Seed(Core):
    BTC = f"{BN}:BTCUSDT"

    def btc(self, price="80000", **kw):
        return perp(self.BTC, "u:btc", price, **kw)

    def test_off_by_default_and_on_the_official_input(self):
        self.assertIs(v2.ENGINE_CONFIG["SEED"]["enabled"], False)
        official = json.loads(T1OfficialInput().official())
        self.assertEqual(v2.decide(official), {"targets": []})
        self.assertEqual(v2.decide(official, SEEDED), {"targets": []})                        # its quotes carry no impact coefficient: nothing is costed on a guess
        for q in official["quotes"]:
            q["impact_bps_per_million"] = "1"
        self.assertEqual(v2.decide(official, SEEDED), {"targets": [{"instrument": self.BTC, "quantity": "0.00025"}]})   # $20 at $80,000
        self.assertEqual(v2.decide(official), {"targets": []})

    def test_seed_only_when_nothing_else_would_be_on(self):
        st, decision, wire, log = self.run_plan(snap((), [self.btc("60000")]), ONLY_SEED)
        self.assertEqual((self.book_of(wire), log), ({self.BTC: "0.000333"}, [("SEED", "u:btc:open")]))
        seed = [position_of(self.btc("60000"), "0.000333")]
        self.assertEqual(self.run_plan(snap(seed, [self.btc("60000")]), ONLY_SEED)[2], {"targets": [{"instrument": self.BTC, "quantity": "0.000333"}]})
        u = Universe()
        quotes = u.quotes + [self.btc("60000")]
        st, decision, wire, log = self.run_plan(snap((), quotes), SEEDED)                     # the engines open: no seed beside them
        self.assertNotIn(self.BTC, self.book_of(wire))
        self.assertEqual(len(wire["targets"]), 24)
        st, decision, wire, log = self.run_plan(snap(seed, quotes), SEEDED)                   # seeded account, engines start: the seed stays this once
        first = self.book_of(wire)
        self.assertEqual((first[self.BTC], len(first)), ("0.000333", 25))
        nxt = apply(snap(seed, quotes), wire)
        st, decision, wire, log = self.run_plan(nxt, SEEDED)                                  # and goes on the next call
        self.assertIn(("cut", "u:btc:seed_not_needed"), log)
        self.assertEqual((wire.get("reduce_only"), self.book_of(wire)), (True, {self.BTC: "0"}))

    def test_what_is_and_is_not_a_seed(self):
        quotes = [self.btc("60000")]
        def owner(qty, cfg=ONLY_SEED):
            st = self.state(snap([position_of(quotes[0], qty)], quotes))
            groups = v2.held_groups(st)
            v2.classify(groups, v2.make_adapters(cfg), v2.Ctx(st, cfg, 0))
            return groups[0].owner
        self.assertEqual([owner(q) for q in ("0.000333", "0.001666", "0.001667", "-0.000333")], ["SEED", "SEED", None, None])   # $100 is the most a seed can be
        self.assertEqual(owner("0.000333", SEEDED), "SEED")                                   # asked before X2
        self.assertEqual(owner("0.5", SEEDED), "X2")
        self.assertEqual(owner("0.000333", config()), "X2")                                   # switched off: an ordinary lone leg
        # never without a usable peak, in a forced round, from the orange level on, or on a stale quote
        self.assertEqual(self.run_plan(snap((), quotes, peak=None), ONLY_SEED)[2], {"targets": []})
        self.assertEqual(self.run_plan(snap((), quotes, equity="9830000"), ONLY_SEED)[2], {"targets": []})
        self.assertEqual(self.run_plan(snap((), [self.btc("60000", age=50_001)]), ONLY_SEED)[2], {"targets": []})
        self.assertEqual(self.run_plan(snap((), [perp(f"{BN}:ETHUSDT", "u:eth", "3000")]), ONLY_SEED)[2], {"targets": []})
        other = ALL_OFF | {"SEED": dict(config()["SEED"], enabled=True, instrument=f"{BN}:ETHUSDT", usd=50.0)}
        self.assertEqual(self.book_of(self.run_plan(snap((), [perp(f"{BN}:ETHUSDT", "u:eth", "3000")]), other)[2]), {f"{BN}:ETHUSDT": "0.016666"})
        with mock.patch.dict(v2.DD_BUDGET, enabled=True):                                     # the seed is far too small to matter to any ceiling
            self.assertEqual(self.book_of(self.run_plan(snap((), quotes), ONLY_SEED)[2]), {self.BTC: "0.000333"})


# =======================================================================================
# 18. v2.4 shadow: 54 decimals and beyond; the shipped switches decide exactly as v2.3
# =======================================================================================
class T18PrecisionAndBase(Core):
    def test_54_decimal_account_and_the_line(self):
        frac = "".join(str((7 * i + 3) % 10) for i in range(54))
        equity, peak = "9999098." + frac, "10000028." + frac[::-1]
        self.assertEqual((len(frac), len(equity.partition(".")[2])), (54, 54))
        quotes = [perp(f"{BN}:C1USDT", "u:c1", "50", pred="0"), perp(f"{HL}:C1", "u:c1", "50", pred="0.0003")]
        held = [position_of(quotes[0], "1000", unrealized_pnl="-12." + frac), position_of(quotes[1], "-1000")]
        snapshot = snap(held, quotes, equity=equity, peak=peak)
        snapshot["account"]["cash"] = equity
        st = self.state(snapshot)
        self.assertEqual((st.equity, st.peak, st.legs[0].upnl), (D(equity), D(peak), D("-12." + frac)))
        rc, out, err = cli(snapshot)
        self.assertEqual((rc, err), (0, b""))
        self.assertEqual(self.book_of(json.loads(out)), {f"{BN}:C1USDT": "1000", f"{HL}:C1": "-1000"})
        self.assertEqual(v2._Q96, D("1e-96"))
        widest = "9999098." + "7" * 96                                                        # read exactly to 96 decimals
        self.assertEqual(self.state(snap(held, quotes, equity=widest, peak=peak)).equity, D(widest))

    def edge(self, peak_decimals, steps):
        """(peak, equity) as strings: a peak whose last digit sits at peak_decimals, and equity that
        many units of the 96th decimal away from 0.97 x peak (which ends two places after the peak)."""
        with v2.localcontext(v2.Context(prec=200)):
            top = D(10000000) + 3 * D(1).scaleb(-peak_decimals)
            value = top * D("0.97") + steps * D(1).scaleb(-(peak_decimals + 2))
        return format(top, "f"), format(value, "f")

    def test_line_is_exact_at_the_last_digit_the_parser_reads(self):
        quotes = [perp(f"{BN}:C1USDT", "u:c1", "50", pred="0"), perp(f"{HL}:C1", "u:c1", "50", pred="0.0003")]
        held = [position_of(quotes[0], "1000"), position_of(quotes[1], "-1000")]
        exact = {f"{BN}:C1USDT": "1000", f"{HL}:C1": "-1000"}
        for peak_decimals in (52, 68, 94):                       # 94: 0.97 x peak ends at the 96th decimal, the parser's last
            for steps, out_of in ((-1, True), (0, False), (1, False)):
                top, value = self.edge(peak_decimals, steps)
                self.assertEqual((len(top.partition(".")[2]), len(value.partition(".")[2])), (peak_decimals, peak_decimals + 2))
                snapshot = snap(held, quotes, equity=value, peak=top)
                state = self.state(snapshot)
                with self.subTest(peak_decimals=peak_decimals, steps=steps):
                    self.assertEqual((state.equity, state.peak), (D(value), D(top)))          # read without loss
                    self.assertEqual(v2.breached(state.equity, state.peak), out_of)
                    self.assertEqual(v2.ladder_tier(state.equity, state.peak), 4)
                    wire = self.run_plan(snapshot)[2]
                    if out_of:                                    # one unit of the last digit under the line: everything goes
                        self.assertEqual((wire.get("reduce_only"), self.book_of(wire)), (True, {k: "0" for k in exact}))
                    else:                                         # on the line or a digit over it: no cost may be paid, the book stands
                        self.assertEqual(self.book_of(wire), exact)
        # the levels of the ladder are exact at the same digit
        with v2.localcontext(v2.Context(prec=200)):
            top = D(10000000) + 3 * D(1).scaleb(-92)
            yellow = top * D("0.99")
            under, over = yellow - D(1).scaleb(-96), yellow + D(1).scaleb(-96)
        self.assertEqual([v2.drawdown_reached(v, top, 100) for v in (under, yellow, over)], [True, True, False])
        self.assertEqual([v2.ladder_tier(v, top) for v in (under, yellow, over)], [1, 1, 0])
        with v2.localcontext(v2.Context(prec=200)):
            floor = top * (D("0.97") + D("0.0002"))
            around = (floor - D(1).scaleb(-96), floor, floor + D(1).scaleb(-96))
        self.assertEqual([v2.keeps_margin(v, top) for v in around], [False, True, True])

    def test_ninety_eight_decimals_are_out_of_range(self):
        quotes = [perp(f"{BN}:C1USDT", "u:c1", "50", pred="0"), perp(f"{HL}:C1", "u:c1", "50", pred="0.0003")]
        held = [position_of(quotes[0], "1000"), position_of(quotes[1], "-1000")]
        top, value = self.edge(96, 1)                             # a 96-decimal peak: 0.97 x peak needs 98
        self.assertEqual((len(top.partition(".")[2]), len(value.partition(".")[2])), (96, 98))
        self.assertEqual(self.state(snap(held, quotes, peak=top)).peak, D(top))               # the 96-decimal peak itself is read
        snapshot = snap(held, quotes, equity=value, peak=top)
        with self.assertRaises(v2.InputError) as caught:
            self.state(snapshot)
        self.assertEqual(caught.exception.reason, "decimal_out_of_range")
        rc, out, err = cli(snapshot)                              # refused whole: no decision is made on a rounded account
        self.assertEqual((rc, out), (2, b""))
        self.assertIn(b"decimal_out_of_range", err)
        blind = self.state(snap(held, quotes, peak=value))        # an unreadable PEAK is an unknown peak, as in v1:
        self.assertIsNone(blind.peak)                             # the book is held and never grown
        self.assertEqual(self.book_of(self.run_plan(snap(held, quotes, peak=value))[2]), {f"{BN}:C1USDT": "1000", f"{HL}:C1": "-1000"})
        ninety_seven = "9999098." + "7" * 97
        with self.assertRaises(v2.InputError):
            self.state(snap(held, quotes, equity=ninety_seven))

    def test_shipped_switches_decide_exactly_as_v23(self):
        base_path = ROOT / "paper_v2_barbell.py"
        if not base_path.exists():
            self.skipTest("frozen v2.3 not next to this checkout")
        spec = importlib.util.spec_from_file_location("frozen_v23", base_path)
        v23 = importlib.util.module_from_spec(spec)
        with mock.patch.object(sys, "dont_write_bytecode", True):
            spec.loader.exec_module(v23)
        v23.BN_INTERVAL_H.update({name: 4 for name in SYNTHETIC_4H})
        rnd = random.Random(2404)
        same = 0
        for trial in range(160):
            now = NOW + rnd.choice([0, 0, HOUR, 6 * HOUR])
            u = Universe(k=rnd.choice(["1", "20", "300", "2000"]), s=rnd.choice(["1", "3"]), now=now,
                         funding_step=rnd.choice(["0.00002", "0.000005"]), nxt_hour=None if now == NOW else (24 if now < NOW + 6 * HOUR else 28))
            extra = roof_market(now=now) + T14ReverseProxy.market(now=now, nxt=(now // HOUR) % 24 + 1) + [perp(f"{BN}:BTCUSDT", "u:btc", "80000", now=now)]
            positions = []
            for q in u.quotes:
                if rnd.random() < rnd.choice([0, 0.05, 0.3]):
                    positions.append(position_of(q, rnd.choice(["1000", "-1000", "17500", "-17500", "250.5", "0.000333"]),
                                                 **({"unrealized_pnl": rnd.choice(["-40000", "5000"])} if rnd.random() < 0.2 else {})))
            for n in rnd.sample([1, 2, 3, 4], rnd.randint(0, 3)):
                a, b = u.by_id[f"{BN}:C{n}USDT"], u.by_id[f"{HL}:C{n}"]
                positions = [p for p in positions if p["instrument"] not in (a["instrument"], b["instrument"])]
                size = rnd.choice(["2352", "8000", "20000"])
                positions += [position_of(a, size), position_of(b, "-" + size)]
            top = {}
            if rnd.random() < 0.6:
                top["recent_marks"] = u.marks
            if rnd.random() < 0.1:
                top["reduce_only_required"] = True
            text = json.dumps(snap(positions, u.quotes + extra, now=now, equity=rnd.choice(["10000000", "9950000", "9890000", "9830000", "9780000", "9750000"]), **top))
            def outcome(module):
                try:
                    return module.run(text)
                except module.PaperError as err:
                    return (err.code, err.reason)
            with self.subTest(trial=trial):
                self.assertEqual(outcome(v2), outcome(v23))
            same += 1
        self.assertEqual(same, 160)


class T19PromotedDefaults(unittest.TestCase):
    """Verify the unmodified promoted v2.5-Pure paper.py switchboard via real -IB subprocesses."""

    def test_shipped_switchboard_matches_v25_pure(self):
        on = {name for name, cfg in PROMOTED_ENGINE_CONFIG.items() if cfg["enabled"]}
        self.assertEqual(on, {"SEED", "ROOF"})
        self.assertEqual(PROMOTED_ENGINE_CONFIG["ROOF"]["budget"], 0.15)
        self.assertEqual(PROMOTED_ENGINE_CONFIG["ROOF"]["name_cap"], 0.025)
        self.assertFalse(PROMOTED_ENGINE_CONFIG["ROOF"]["neutralize_nv"])
        self.assertEqual(PROMOTED_ENGINE_CONFIG["ROOF"]["pause_new_dd_bp"], 100)
        self.assertEqual(PROMOTED_ENGINE_CONFIG["ROOF"]["engine_stop"], 0.006)
        self.assertEqual(PROMOTED_ENGINE_CONFIG["ROOF"]["loss_budget"], 0.003)
        self.assertFalse(PROMOTED_ENGINE_CONFIG["X1A"]["enabled"])
        self.assertFalse(PROMOTED_ENGINE_CONFIG["X5"]["enabled"])
        self.assertFalse(PROMOTED_ENGINE_CONFIG["X2"]["enabled"])
        self.assertFalse(PROMOTED_ENGINE_CONFIG["X3"]["enabled"])
        self.assertFalse(PROMOTED_ENGINE_CONFIG["X3_REV"]["enabled"])
        self.assertFalse(PROMOTED_ENGINE_CONFIG["X4"]["enabled"])
        self.assertTrue(PROMOTED_DD_BUDGET["enabled"])
        self.assertTrue(PROMOTED_DD_BUDGET["respect_step_cap"])
        self.assertEqual(PROMOTED_DD_BUDGET["stress"], 0.095)
        self.assertEqual(PROMOTED_DD_BUDGET["regrow_min"], 0.035)
        self.assertEqual(v2.ROOF_RISK_TABLE_ASOF, "2026-12-28")
        self.assertEqual(len(v2.ROOF_RISK_TABLE), 248)

    def test_official_input_and_empty_quiet_seed_subprocess(self):
        official_bytes = (ROOT / "input.json").read_bytes()
        self.assertEqual(cli(official_bytes), (0, b'{"targets": []}\n', b""))
        # Quiet market with BTC impact coeff -> $20 qualification seed opens
        quiet = snap((), [perp(f"{BN}:BTCUSDT", "u:btc", "80000", k="1")])
        rc, out, err = cli(json.dumps(quiet).encode())
        self.assertEqual((rc, err), (0, b""))
        tgts = json.loads(out)["targets"]
        self.assertEqual(tgts, [{"instrument": f"{BN}:BTCUSDT", "quantity": "0.00025"}])

    def test_missing_volume_end_ms_falls_back_to_seed_only(self):
        # If hosted snapshots omit volume_end_ms, ROOF stays flat and $20 BTC SEED still qualifies.
        quotes = [perp(f"{BN}:BTCUSDT", "u:btc", "80000", k="1")]
        for i in range(1, 41):
            bn_v = 1_000_000_000 - 10_000_000 * i
            quotes.append(perp(f"{BN}:ZV{i:02d}USDT", f"u:zv{i:02d}", "10", vol=str(bn_v)))
        rc, out, err = cli(json.dumps(snap((), quotes)).encode())
        self.assertEqual((rc, err), (0, b""))
        tgts = json.loads(out)["targets"]
        self.assertEqual(tgts, [{"instrument": f"{BN}:BTCUSDT", "quantity": "0.00025"}])

    def test_v254_freeze_incomplete_roof_rotation_preserves_symmetry_and_hard_exits(self):
        # Build a 20-leg ROOF basket inside the top-40 volume pool (R01..R10 long, R31..R40 short),
        # then rotate the scores within the top-40 pool on judging hour (phase=2 UTC) so 6-10 names
        # on each side exit via roof_rank_exit and brand-new non-held replacements fill every slot.
        judge_now = ((NOW // (24 * v2.HOUR_MS)) * 24 + 2) * v2.HOUR_MS
        q_open = roof_market(now=judge_now, n=44)
        q_map = {q["instrument"]: q for q in q_open}
        held = (
            [position_of(q_map[f"{BN}:R{i:02d}USDT"], "7500") for i in range(1, 11)]
            + [position_of(q_map[f"{BN}:R{i:02d}USDT"], "-7500") for i in range(31, 41)]
        )

        def rot_ratio(i):
            # New top-10 longs: R11..R20 (centre); old longs R01..R10 drop to rank 21..30 (exit band)
            # New bottom-10 shorts: R21..R30 (tiny); old shorts R31..R40 move to rank 11..20 (exit band)
            if 11 <= i <= 20:
                return D("0.10") - D(i - 10) / 100000
            if 21 <= i <= 30:
                return D("0.01") / (i + 10)
            if 1 <= i <= 10:
                return D("0.05") - D(i) / 1000
            return D("0.16") + D(i) / 1000

        q_rot = roof_market(now=judge_now, n=44, ratio=rot_ratio)
        saved_dd = dict(v2.DD_BUDGET)
        try:
            v2.DD_BUDGET.clear()
            v2.DD_BUDGET.update(PROMOTED_DD_BUDGET)

            def run_case(equity, upnl_override=None, positions=held, quotes=q_rot):
                pos = [dict(p) for p in positions]
                if upnl_override:
                    for p in pos:
                        if p["instrument"] in upnl_override:
                            p["unrealized_pnl"] = upnl_override[p["instrument"]]
                s = snap(pos, quotes, equity=equity, peak="10000000", now=judge_now)
                st = v2.parse_snapshot(s)
                log = []
                dec = v2.plan(st, copy.deepcopy(PROMOTED_ENGINE_CONFIG), log)
                wire = json.loads(v2.finalize(dec, st))
                return wire, log

            # 1. Green judging hour (DD=0%): rotates cleanly (10L/10S), no freeze_incomplete.
            wire_g, log_g = run_case("10000000")
            self.assertNotIn(("ROOF", "freeze_incomplete"), log_g)
            self.assertNotIn("reduce_only", wire_g)
            bg = {t["instrument"]: D(t["quantity"]) for t in wire_g["targets"]}
            self.assertEqual((sum(1 for q in bg.values() if q > 0), sum(1 for q in bg.values() if q < 0)), (10, 10))
            self.assertGreater(len(set(bg) - {p["instrument"] for p in held}), 5)

            # 2. Yellow (DD=1.05%): freezes incomplete rotation, holds all 20 legs (10L/10S), full book.
            wire_y, log_y = run_case("9895000")
            self.assertIn(("ROOF", "freeze_incomplete"), log_y)
            self.assertNotIn("reduce_only", wire_y)
            by = {t["instrument"]: D(t["quantity"]) for t in wire_y["targets"]}
            self.assertEqual(by, {p["instrument"]: D(p["quantity"]) for p in held})

            # 3. engine_open_loss at DD=0.65% (-$65k total unrealized PnL): freezes symmetrically.
            upnl_65 = {p["instrument"]: "-3250" for p in held}
            wire_e, log_e = run_case("9935000", upnl_override=upnl_65)
            self.assertIn(("ROOF", "freeze_incomplete"), log_e)
            self.assertNotIn("reduce_only", wire_e)
            be = {t["instrument"]: D(t["quantity"]) for t in wire_e["targets"]}
            self.assertEqual(be, {p["instrument"]: D(p["quantity"]) for p in held})

            # 4. Orange (DD=1.60%): suppresses roof_rank_exit and halves ALL 20 legs symmetrically.
            wire_o, log_o = run_case("9840000")
            self.assertIn(("ROOF", "freeze_incomplete"), log_o)
            self.assertIs(wire_o.get("reduce_only"), True)
            self.assertEqual(len(wire_o["targets"]), 20)
            for t in wire_o["targets"]:
                self.assertEqual(abs(D(t["quantity"])), D("3750"))
            self.assertFalse(any("roof_rank_exit" in msg for _, msg in log_o))

            # 5. Hard exits NOT suppressed:
            # 5a. loss_budget (-0.30% on 1 short leg = -$30k) closes that leg even during freeze.
            wire_lb, log_lb = run_case("9895000", upnl_override={f"{BN}:R40USDT": "-31000"})
            self.assertIn(("ROOF", "freeze_incomplete"), log_lb)
            self.assertIs(wire_lb.get("reduce_only"), True)
            blb = {t["instrument"]: D(t["quantity"]) for t in wire_lb["targets"]}
            self.assertEqual(blb.get(f"{BN}:R40USDT"), D(0))
            self.assertEqual(len(blb), 1)  # sparse reduce_only closes only the stopped leg

            # 5b. Red (DD=2.15%): flattens entire book.
            wire_r, _ = run_case("9785000")
            self.assertIs(wire_r.get("reduce_only"), True)
            br = {t["instrument"]: D(t["quantity"]) for t in wire_r["targets"]}
            self.assertEqual(len(br), 20)
            self.assertTrue(all(q == 0 for q in br.values()))

            # 5c. Legacy oversized book (>20 legs) still trims down cleanly even in yellow.
            q_rot_map = {q["instrument"]: q for q in q_rot}
            extra = position_of(q_rot_map[f"{BN}:R42USDT"], "500")
            wire_ov, log_ov = run_case("9895000", positions=held + [extra])
            self.assertNotIn(("ROOF", "freeze_incomplete"), log_ov)
            self.assertIs(wire_ov.get("reduce_only"), True)
        finally:
            v2.DD_BUDGET.clear()
            v2.DD_BUDGET.update(saved_dd)


class T20RoofNV(unittest.TestCase):
    """Pure-stdlib verification of Decimal 3x3 OLS neutralization for ROOF_NV_14d."""

    def test_residuals_orthogonal_to_intercept_vol_and_beta(self):
        syms = sorted(v2.ROOF_RISK_TABLE.keys())
        rng = random.Random(20261229)
        rows = {}
        for s in syms:
            rows[f"{BN}:{s}"] = (D("10"), D("50000000"), D("20"), D(f"{rng.gauss(0.0, 1.0):.10f}"))
        rows[f"{BN}:UNMAPPED1USDT"] = (D("10"), D("50000000"), D("20"), D("0.5"))
        out = v2._roof_neutralize_nv(rows, v2.ROOF_RISK_TABLE)
        self.assertEqual(set(out.keys()), set(rows.keys()))
        n = D(len(syms))
        x1s = [D(v2.ROOF_RISK_TABLE[s][0]) for s in syms]
        x2s = [D(v2.ROOF_RISK_TABLE[s][1]) for s in syms]
        m1, m2 = sum(x1s) / n, sum(x2s) / n
        s1 = (sum((x - m1) ** 2 for x in x1s) / n).sqrt()
        s2 = (sum((x - m2) ** 2 for x in x2s) / n).sqrt()
        resids = [out[f"{BN}:{s}"][3] for s in syms]
        self.assertLess(abs(sum(resids)), D("1e-10"))
        self.assertLess(abs(sum(r * ((x - m1) / s1) for r, x in zip(resids, x1s))), D("1e-10"))
        self.assertLess(abs(sum(r * ((x - m2) / s2) for r, x in zip(resids, x2s))), D("1e-10"))
        # Unmapped coin uses y - b0 (with mean(y))
        mean_y = sum(rows[f"{BN}:{s}"][3] for s in syms) / n
        self.assertLess(abs(out[f"{BN}:UNMAPPED1USDT"][3] - (D("0.5") - mean_y)), D("1e-10"))

    def test_degenerate_inputs_never_raise(self):
        syms = sorted(v2.ROOF_RISK_TABLE.keys())
        tiny = {f"{BN}:{s}": (D("10"), D("50000000"), D("20"), D(i)) for i, s in enumerate(syms[:10])}
        self.assertIs(v2._roof_neutralize_nv(tiny, v2.ROOF_RISK_TABLE), tiny)
        const_tbl = {s: ("-3.0000", "1.0000") for s in syms[:25]}
        rows = {f"{BN}:{s}": (D("10"), D("50000000"), D("20"), D(i)) for i, s in enumerate(syms[:25])}
        out = v2._roof_neutralize_nv(rows, const_tbl)
        mean_y = sum(D(i) for i in range(25)) / D(25)
        for i, s in enumerate(syms[:25]):
            self.assertLess(abs(out[f"{BN}:{s}"][3] - (D(i) - mean_y)), D("1e-10"))

    def test_risk_table_refreshed_to_20261228_with_init(self):
        self.assertEqual(v2.ROOF_RISK_TABLE_ASOF, "2026-12-28")
        self.assertEqual(len(v2.ROOF_RISK_TABLE), 248)
        for sym in ("INITUSDT", "PHAUSDT", "BTCUSDT", "牛来USDT", "币安人生USDT"):
            self.assertIn(sym, v2.ROOF_RISK_TABLE)

    def test_hot_swap_closes_non_dual_spot_orphan_but_preserves_stale_dual_spot_roof(self):
        # v2.5.2 F1:
        # A1. 1-leg missing-spot on off-phase (not phase=2) -> preserved (no panic close on 1-frame outage)
        # A2. 1-leg missing-spot on judging hour (phase=2 UTC) -> closed ("0")
        # A3. Oversized book (>20 legs incl. orphan) on off-phase -> orphan closed ("0")
        # B.  Held real dual-spot leg whose volume_end_ms is 30h stale -> preserved
        quotes = roof_market(n=42)
        end_fresh = quotes[0]["volume_end_ms"]
        end_stale = NOW - 30 * v2.HOUR_MS
        orphan_q = perp(f"{BN}:ORPHUSDT", "u:orph", "10", vol="50000000", volume_end_ms=end_fresh)

        # Case A1: off-phase 1-leg orphan -> preserved
        off_now = ((NOW // (24 * v2.HOUR_MS)) * 24 + 18) * v2.HOUR_MS
        off_q = [dict(q, as_of_ms=off_now, volume_end_ms=off_now) for q in quotes]
        off_orph = dict(orphan_q, as_of_ms=off_now, volume_end_ms=off_now)
        rc, out, err = cli(json.dumps(snap([position_of(off_orph, "-1000")], off_q + [off_orph], now=off_now)).encode())
        self.assertEqual((rc, err), (0, b""))
        self.assertEqual({t["instrument"]: t["quantity"] for t in json.loads(out)["targets"]}, {f"{BN}:ORPHUSDT": "-1000"})

        # Case A2: judging hour (phase=2 UTC) 1-leg orphan -> closed (omitted in default mode) and the basket opens
        judge_now = ((NOW // (24 * v2.HOUR_MS)) * 24 + 2) * v2.HOUR_MS
        jq = [dict(q, as_of_ms=judge_now, volume_end_ms=judge_now) for q in quotes]
        j_orph = dict(orphan_q, as_of_ms=judge_now, volume_end_ms=judge_now)
        rc, out, err = cli(json.dumps(snap([position_of(j_orph, "-1000")], jq + [j_orph], now=judge_now)).encode())
        self.assertEqual((rc, err), (0, b""))
        jtmap = {t["instrument"]: t["quantity"] for t in json.loads(out)["targets"]}
        self.assertNotIn(f"{BN}:ORPHUSDT", jtmap)
        self.assertEqual(sum(1 for q in jtmap.values() if D(q) != 0), 20)

        # Case A3: oversized book (>20 legs) on off-phase -> orphan closed
        perp_quotes = [q for q in off_q if not q["instrument"].startswith("binance:spot:")][:21]
        pos_22 = [position_of(q, "-100") for q in perp_quotes] + [position_of(off_orph, "-1000")]
        rc, out, err = cli(json.dumps(snap(pos_22, off_q + [off_orph], now=off_now)).encode())
        self.assertEqual((rc, err), (0, b""))
        tmap = {t["instrument"]: t["quantity"] for t in json.loads(out)["targets"]}
        self.assertNotIn(f"{BN}:ORPHUSDT", tmap)
        self.assertLessEqual(sum(1 for q in tmap.values() if D(q) != 0), 20)

        # Case B: held R01USDT HAS both spot quotes, but its volume_end_ms is 30h stale (>26h) -> preserved!
        stale_quotes = []
        r01_perp = None
        for q in quotes:
            qq = dict(q)
            if qq["underlying"] == "u:r01":
                qq["volume_end_ms"] = end_stale
                if qq["instrument"] == f"{BN}:R01USDT":
                    r01_perp = qq
            stale_quotes.append(qq)
        self.assertIsNotNone(r01_perp)
        rc, out, err = cli(json.dumps(snap([position_of(r01_perp, "-1000")], stale_quotes)).encode())
        self.assertEqual((rc, err), (0, b""))
        self.assertEqual(json.loads(out)["targets"], [{"instrument": f"{BN}:R01USDT", "quantity": "-1000"}])


if __name__ == "__main__":
    unittest.main(verbosity=1)
