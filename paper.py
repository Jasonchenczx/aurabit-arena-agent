"""Arena paper v1 stateless safety core.

One UTF-8 JSON snapshot on stdin, one JSON decision on stdout. Standard library only,
Decimal throughout, no state between calls, no disk or network access, and nothing but the
decision on stdout.

What `python3 -IB paper.py` does in production:
  * It never opens risk. No frozen evidence table ships in this file, so every engine reports
    `unavailable`, and the last gate before stdout refuses any target that adds exposure.
  * Empty book: {"targets": []}.
  * Held book: an exact copy of every holding, or a `reduce_only` decision when drawdown
    tiers, caps, or missing prices call for one.
  * No legal safe decision: non-zero exit with empty stdout.

Entries exist only as pure functions (candidate / plan with an in-process FrozenEvidence
object) so they can be unit tested. Nothing read from stdin can supply evidence or thresholds.
"""

import json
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
QUOTE_MAX_AGE_MS = 60_000
ENTRY_MAX_AGE_MS = 15_000
ENTRY_MAX_SKEW_MS = 3_000
HOUR_MS = 3_600_000
DAY_MS = 86_400_000

# Risk limits, all relative to post-cost equity E'.
BUFFER_RATIO = D("0.9775")
GROSS_CAP = D("0.10")
UNDERLYING_CAP = D("0.02")
VENUE_CAP = D("0.05")
PERMANENT_CAP = D("0.10")
MAX_ADD_IMPACT_BP = D(2)
# Drawdown tiers (0.75% / 1.25% / 1.75%). On reaching 0.75% every reducible group is cut by
# TIER_CUT on each call; from 1.25% gross is also brought to 5%; from 1.75% the book is closed.
TIER_GROSS_CAP = (D("0.10"), D("0.10"), D("0.05"), ZERO)
TIER_CUT = (ZERO, D("0.25"), D("0.25"), ONE)
# Share of each reducible group cut per call while a holding has no usable price.
DEGRADED_CUT = D("0.10")
SCALE_MARGIN = D("0.999")
# Synchronous slices of the requested cut that the whole-book fee check may fall back to.
SLICE_GRID = tuple(D(x) for x in ("1", "0.9", "0.8", "0.75", "0.7", "0.6", "0.5", "0.4", "0.3", "0.25", "0.2", "0.1"))
SLICE_GRID_FINE = (D("0.05"), D("0.02"), D("0.01"))
SIZING_MARGIN = D("0.98")
K_MAX = D(2000)  # documented clamp; used when a reduction leg carries no impact coefficient
MAX_REDUCE_OFFSET_BP = D(250)  # larger exits are sliced over several calls
QTY_STEP = D("0.000001")
MIN_EDGE_BP = D(5)
ENGINE_PRIORITY = ("D", "A", "B", "C")
DISABLED_ENGINES = ("E",)
# Engines whose signal rests on predicted funding. An unknown prediction on either leg (for
# instance the seconds around an hourly settlement) blocks their entries and nothing else.
PREDICTION_ENGINES = ("B", "C")

# Stress parameters. 500 bp, 12% and 75% come from the brief; the funding charge and the
# size of the two-sided dislocation are this file's placeholders and are named as such.
STRESS_BASIS = D("0.05")
STRESS_VENUE = D("0.12")
STRESS_OPPOSITE = D("0.05")
STRESS_LIQUIDITY_K_MULT = D(4)
STRESS_FUNDING = D("0.005")
STRESS_MISSED_EXITS = 2
STRESS_SHOCKS = ("basis", "venue", "opposite", "settle", "miss2", "exit")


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


# ---------------------------------------------------------------------------------------
# 1. Strict input parsing
# ---------------------------------------------------------------------------------------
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


_NUMBER = re.compile(r"[+-]?[0-9]+(?:\.[0-9]+)?(?:[Ee][+-]?[0-9]+)?")
_Q18 = D("1e-18")
_LIMIT = D(10) ** 18


def amount(raw) -> Decimal:
    # Decimal alone also accepts underscores, whitespace and non-ASCII numerals.
    if not isinstance(raw, str) or len(raw) > 128 or not _NUMBER.fullmatch(raw):
        raise InputError("invalid_decimal")
    value = D(raw)
    # Own context: exact under any caller precision, and no arithmetic signal can escape.
    with localcontext(Context(prec=60)):
        if value.copy_abs() >= _LIMIT or value != value.quantize(_Q18):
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

    __slots__ = ("id", "qty", "quote", "ok", "why", "underlying")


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
    __slots__ = ("now", "equity", "peak", "flagged", "quotes", "legs", "marks")

    def held(self) -> dict:
        return {leg.id: leg.qty for leg in self.legs}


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
        legs[key] = leg
    state.legs = [legs[key] for key in sorted(legs)]

    marks = snapshot.get("recent_marks")
    state.marks = marks if isinstance(marks, dict) else None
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


def capabilities(state: State) -> dict:
    """What this snapshot actually carries. Nothing is inferred from a version number."""
    quality = {}
    for key in sorted(state.quotes):
        frames = state.marks.get(key) if state.marks is not None else None
        usable = 0
        if isinstance(frames, list):
            for frame in frames[:25]:
                if not isinstance(frame, dict):
                    continue
                seen, stamp = frame.get("observed_ms"), frame.get("as_of_ms")
                if type(seen) is not int or type(stamp) is not int or not 0 < stamp <= seen <= state.now:
                    continue
                try:
                    usable += amount(frame.get("price")) > 0
                except ValueError:
                    continue
        quality[key] = "history" if usable else "current_only"
    return {
        "peak": state.peak is not None,
        "reduce_only_required": state.flagged,
        "recent_marks": state.marks is not None,
        "per_leg_validity": {leg.id: leg.why or "ok" for leg in state.legs},
        "mark_quality": quality,
        "impact": {key: q.k is not None for key, q in sorted(state.quotes.items())},
        "funding_prediction": {
            key: predicted_funding(q, state.now) for key, q in sorted(state.quotes.items())
        },
    }


# ---------------------------------------------------------------------------------------
# 2. Exact cost model
# ---------------------------------------------------------------------------------------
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


# ---------------------------------------------------------------------------------------
# 3. Risk: drawdown line, caps, stress paths
# ---------------------------------------------------------------------------------------
def breached(equity: Decimal, peak: Decimal) -> bool:
    return 100 * equity < 97 * peak


def buffer(equity: Decimal, peak: Decimal) -> Decimal:
    return equity - BUFFER_RATIO * peak


def high_water(peak: Decimal, equity: Decimal) -> Decimal:
    return peak if peak >= equity else equity


def drawdown_tier(equity: Decimal, peak) -> int:
    """0 below 0.75% drawdown, then 1 / 2 / 3 on reaching 0.75% / 1.25% / 1.75%."""
    if peak is None:
        return 0
    if 10000 * equity <= 9825 * peak:
        return 3
    if 10000 * equity <= 9875 * peak:
        return 2
    if 10000 * equity <= 9925 * peak:
        return 1
    return 0


def permanent_cap_ok(long_usd: Decimal, short_usd: Decimal, e_post: Decimal) -> bool:
    """Per venue: |L - S| <= 10% E' and max(L, S) <= 10% E'. Independent of first-version caps."""
    limit = PERMANENT_CAP * e_post
    return abs(long_usd - short_usd) <= limit and max(long_usd, short_usd) <= limit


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


class Risk:
    __slots__ = ("e_post", "cost", "exposure", "violations", "headroom")


def _is_add(old: Decimal, new: Decimal) -> bool:
    return abs(new) > abs(old) or (bool(old) and bool(new) and (old > 0) != (new > 0))


def book_risk(held: dict, proposed: dict, quotes: dict, equity: Decimal, now=None, allow_spot_adds=False) -> Risk:
    """Post-cost equity and every cap for moving the whole book from held to proposed."""
    out = Risk()
    out.violations, out.cost, out.headroom, out.exposure = [], ZERO, {}, None
    for key in sorted(set(held) | set(proposed)):
        old, new = held.get(key, ZERO), proposed.get(key, ZERO)
        if new == old:
            continue
        quote = quotes.get(key)
        try:
            fill = cost(new - old, quote)
        except CostError as err:
            out.violations.append("cost:" + err.reason)
            continue
        out.cost += fill.adverse_cost
        if _is_add(old, new):
            if fill.impact_bp > MAX_ADD_IMPACT_BP:
                out.violations.append("impact_cap")
            if quote.close_only:
                out.violations.append("close_only")
            if quote.kind == "spot":
                if not allow_spot_adds or now is None:
                    out.violations.append("spot_add_disabled")
                else:
                    out.violations.extend(spot_add_violations(new - old, quote, now))
            elif quote.kind != "perp":
                out.violations.append("add_not_direct_perpetual")
    out.e_post = equity - out.cost
    try:
        exp = out.exposure = exposure(proposed, quotes)
    except RiskError as err:
        out.violations.append(err.reason)
        return out
    e_post = out.e_post
    if e_post <= 0:
        out.violations.append("non_positive_equity")
    if exp.gross > e_post:
        out.violations.append("platform_gross")
    if exp.gross > GROSS_CAP * e_post:
        out.violations.append("gross_cap")
    if any(v > UNDERLYING_CAP * e_post for v in exp.by_underlying.values()):
        out.violations.append("underlying_cap")
    if any(v > VENUE_CAP * e_post for v in exp.by_venue.values()):
        out.violations.append("venue_cap")
    if not all(permanent_cap_ok(l, s, e_post) for l, s in exp.venue_sides.values()):
        out.violations.append("permanent_cap")
    out.headroom = {"gross": GROSS_CAP * e_post - exp.gross, "platform": e_post - exp.gross}
    return out


def default_paths() -> tuple:
    """Every shock alone and all of them together, after a fill and after a rejected order."""
    paths = []
    for start in ("fill", "reject"):
        for shock in STRESS_SHOCKS:
            paths.append((start + "+" + shock, (start, shock)))
        paths.append((start + "+rally+basis", (start, "rally", "basis")))
        paths.append((start + "+joint", (start, "rally") + STRESS_SHOCKS))
    return tuple(paths)


def _basis_amount(exp: Exposure) -> Decimal:
    return sum((STRESS_BASIS * max(l, s) for l, s in exp.underlying_sides.values()), ZERO)


def _stressed_exit_cost(book: dict, quotes: dict) -> Decimal:
    """Closing everything after liquidity fell 75% (impact x4). An impossible exit loses the notional."""
    total = ZERO
    for key in sorted(book):
        qty = book[key]
        if not qty:
            continue
        quote = quotes[key]
        notional = abs(qty) * quote.price
        k = (quote.k if quote.k is not None else K_MAX) * STRESS_LIQUIDITY_K_MULT
        unit = quote.price * (quote.s if quote.s is not None else D(3)) / BP
        if quote.kind == "spot" and quote.bid is not None and quote.ask is not None:
            unit = max(unit, (quote.ask - quote.bid) / 2)
        unit += quote.price * k * notional / D(10) ** 10
        if unit >= quote.price:
            total += notional
            continue
        fee = abs(qty) * quote.price * (quote.f if quote.f is not None else D(10)) / BP
        total += abs(qty) * unit + fee
    return total


class StressResult:
    __slots__ = ("min_buffer", "worst_event", "ok", "trace")


def stress(held: dict, proposed: dict, quotes: dict, equity: Decimal, peak, paths=None) -> StressResult:
    """Walk each path event by event. The high-water mark is refreshed after every event,
    and the buffer E_path - 0.9775 * H_path is recorded at every point."""
    if peak is None or peak <= 0 or equity <= 0:
        raise RiskError("peak_or_equity_missing")
    out = StressResult()
    out.min_buffer, out.worst_event, out.trace = None, "", []
    for name, events in (default_paths() if paths is None else paths):
        e_path, h_path, book, exp = equity, high_water(peak, equity), dict(held), None
        for event in events:
            if event == "fill":
                for key in sorted(set(held) | set(proposed)):
                    delta = proposed.get(key, ZERO) - held.get(key, ZERO)
                    try:
                        e_path -= cost(delta, quotes.get(key), k_fallback=K_MAX).adverse_cost
                    except CostError:
                        raise RiskError("stress_fill_cost_unknown") from None
                book, exp = dict(proposed), None
            elif event == "reject":
                book, exp = dict(held), None
            else:
                if exp is None:
                    exp = exposure(book, quotes)
                if event == "rally":
                    e_path += _basis_amount(exp)
                elif event == "basis":
                    e_path -= _basis_amount(exp)
                elif event == "venue":
                    e_path -= STRESS_VENUE * max((max(l, s) for l, s in exp.venue_sides.values()), default=ZERO)
                elif event == "opposite":
                    e_path -= STRESS_OPPOSITE * exp.gross
                elif event == "settle":
                    e_path -= STRESS_FUNDING * exp.gross
                elif event == "miss2":
                    e_path -= STRESS_MISSED_EXITS * STRESS_FUNDING * exp.gross
                elif event == "exit":
                    e_path -= _stressed_exit_cost(book, quotes)
                else:
                    raise RiskError("unknown_stress_event")
            h_path = high_water(h_path, e_path)
            point = e_path - BUFFER_RATIO * h_path
            out.trace.append((name, event, e_path, h_path, point))
            if out.min_buffer is None or point < out.min_buffer:
                out.min_buffer, out.worst_event = point, name + ":" + event
    out.ok = out.min_buffer is not None and out.min_buffer >= 0
    return out


# ---------------------------------------------------------------------------------------
# 4. The three output modes: validators shared by construction and the final gate
# ---------------------------------------------------------------------------------------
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


_PLAIN = re.compile(r"-?[0-9]+(?:\.[0-9]+)?")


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


def validate_and_encode(decision: Decision, state: State, allow_adds=False) -> bytes:
    """The last gate. Production calls it with allow_adds=False."""
    if state.flagged and (not decision.reduce_only or decision.require_hedge):
        raise NoSafeDecision("reduce_only_required")
    if decision.reduce_only:
        check_reduce_only(state.legs, decision.targets, state.quotes, with_hedge=decision.require_hedge)
        # One whole-book check for every reduction, ordinary or forced: an account still inside
        # the line must not be carried across it by the cost of its own exit.
        if state.peak is not None and not breached(state.equity, state.peak):
            spent = _reduction_cost(state, decision.targets)
            if spent is None or breached(state.equity - spent[0], state.peak):
                raise NoSafeDecision("reduction_cost_crosses_line")
    elif decision.require_hedge:
        check_require_hedge(state.legs, decision.targets, state.quotes)
        if not allow_adds:
            held = state.held()
            if any(_is_add(held.get(k, ZERO), q) for k, q in decision.targets.items()):
                raise NoSafeDecision("add_not_allowed")
    else:
        check_default(state.legs, decision.targets, decision.changed, allow_adds)
    return encode_targets(decision)


# ---------------------------------------------------------------------------------------
# 5. Engines: testable interface only. Production has no evidence, so nothing is available.
# ---------------------------------------------------------------------------------------
UNAVAILABLE = "unavailable"
PRODUCTION_EVIDENCE = None


class EvidenceRow:
    __slots__ = ("engine", "long_id", "short_id", "lower_bp", "stress_round_trip_bp")

    def __init__(self, engine, long_id, short_id, lower_bp, stress_round_trip_bp):
        if not isinstance(lower_bp, Decimal) or not isinstance(stress_round_trip_bp, Decimal):
            raise TypeError("evidence values must be Decimal")
        if not lower_bp.is_finite() or not stress_round_trip_bp.is_finite() or stress_round_trip_bp < 0:
            raise ValueError("evidence values must be finite")
        self.engine, self.long_id, self.short_id = engine, long_id, short_id
        self.lower_bp, self.stress_round_trip_bp = lower_bp, stress_round_trip_bp


class FrozenEvidence:
    """Verified label lower bounds and stressed costs, built in-process by a caller that owns
    the verification. No parser in this file produces one, so stdin cannot claim to be verified."""

    __slots__ = ("rows",)

    def __init__(self, rows):
        rows = tuple(rows)
        if not all(isinstance(row, EvidenceRow) for row in rows):
            raise TypeError("rows must be EvidenceRow")
        self.rows = rows


class Candidate:
    __slots__ = ("engine", "long_id", "short_id", "edge_bp", "stress_round_trip_bp")


def engine_d_label(net_settled_bp: Decimal, mark_to_market_bp: Decimal) -> Decimal:
    """Realised discrete net funding in bp plus min(0, same-window mark-to-market bp)."""
    return net_settled_bp + min(ZERO, mark_to_market_bp)


def net_edge_bp(frozen_lower_bp: Decimal, stress_round_trip_bp: Decimal) -> Decimal:
    """Frozen lower bound minus stressed round-trip cost. Predicted funding is never added."""
    return frozen_lower_bp - stress_round_trip_bp


def incremental_hold_edge_bp(forward_lower_bp: Decimal, paid_entry_cost_bp: Decimal = ZERO) -> Decimal:
    """Value of staying in from now on. The entry cost is sunk and is not charged again."""
    return forward_lower_bp


def entry_pair_reason(state: State, long_id: str, short_id: str) -> str:
    """Empty when both legs are fresh direct perpetuals on the identical underlying."""
    if long_id == short_id:
        return "same_instrument"
    legs = (state.quotes.get(long_id), state.quotes.get(short_id))
    if legs[0] is None or legs[1] is None:
        return "missing_or_stale_quote"
    if any(q.kind != "perp" for q in legs):
        return "not_direct_perpetual"
    if legs[0].underlying != legs[1].underlying:
        return "underlying_mismatch"
    if any(q.close_only for q in legs):
        return "close_only"
    if any(state.now - q.as_of > ENTRY_MAX_AGE_MS for q in legs):
        return "entry_quote_too_old"
    if abs(legs[0].as_of - legs[1].as_of) > ENTRY_MAX_SKEW_MS:
        return "entry_leg_skew"
    if any(q.k is None or q.s is None or q.f is None for q in legs):
        return "missing_cost_field"
    return ""


def candidate(engine: str, state: State, evidence=None):
    """UNAVAILABLE, or the best pair for this engine whose net edge is strictly above 5 bp."""
    if engine in DISABLED_ENGINES or engine not in ENGINE_PRIORITY:
        return UNAVAILABLE
    if not isinstance(evidence, FrozenEvidence):
        return UNAVAILABLE
    best = None
    for row in evidence.rows:
        if row.engine != engine or entry_pair_reason(state, row.long_id, row.short_id):
            continue
        if engine in PREDICTION_ENGINES and any(
            predicted_funding(state.quotes.get(key), state.now) is None for key in (row.long_id, row.short_id)
        ):
            continue
        edge = net_edge_bp(row.lower_bp, row.stress_round_trip_bp)
        if not edge > MIN_EDGE_BP:
            continue
        rank = (-edge, row.long_id, row.short_id)
        if best is None or rank < best[0]:
            best = (rank, row, edge)
    if best is None:
        return UNAVAILABLE
    out = Candidate()
    out.engine, out.long_id, out.short_id = engine, best[1].long_id, best[1].short_id
    out.edge_bp, out.stress_round_trip_bp = best[2], best[1].stress_round_trip_bp
    return out


def round_trip_cost(qty: Decimal, long_quote, short_quote) -> Decimal:
    """Open and later close an equal-quantity pair at unchanged prices."""
    return sum(
        (cost(d, q).adverse_cost for q in (long_quote, short_quote) for d in (qty, -qty)), ZERO
    )


def _truncate(qty: Decimal) -> Decimal:
    """Toward zero at six decimals, without padding zeros in the emitted string."""
    value = qty.quantize(QTY_STEP, rounding=ROUND_DOWN)
    return value.normalize() if value else ZERO


def plan_entry(state: State, evidence):
    """A default-mode decision that adds one pair, or None. Reached only with evidence."""
    if not isinstance(evidence, FrozenEvidence) or state.flagged:
        return None
    equity, peak = state.equity, state.peak
    if peak is None or not peak >= equity > 0 or drawdown_tier(equity, peak) != 0:
        return None
    if any(not leg.ok for leg in state.legs):
        return None
    held = state.held()
    try:
        now_exp = exposure(held, state.quotes)
    except RiskError:
        return None
    for engine in ENGINE_PRIORITY:
        pick = candidate(engine, state, evidence)
        if pick is UNAVAILABLE:
            continue
        long_q, short_q = state.quotes[pick.long_id], state.quotes[pick.short_id]
        if pick.long_id in held or pick.short_id in held or long_q.underlying in now_exp.by_underlying:
            continue
        limits = [
            UNDERLYING_CAP * equity / 2,
            (GROSS_CAP * equity - now_exp.gross) / 2,
            VENUE_CAP * equity - now_exp.by_venue.get(long_q.venue, ZERO),
            VENUE_CAP * equity - now_exp.by_venue.get(short_q.venue, ZERO),
        ]
        if long_q.venue == short_q.venue:
            limits.append((VENUE_CAP * equity - now_exp.by_venue.get(long_q.venue, ZERO)) / 2)
        for quote in (long_q, short_q):
            if quote.k > 0:
                limits.append(MAX_ADD_IMPACT_BP * D(10) ** 6 / quote.k)
        notional = min(limits) * SIZING_MARGIN
        if notional <= 0:
            continue
        qty = _truncate(notional / max(long_q.price, short_q.price))
        if qty <= 0:
            continue
        proposed = dict(held)
        proposed[pick.long_id], proposed[pick.short_id] = qty, -qty
        risk = book_risk(held, proposed, state.quotes, equity, state.now)
        if risk.violations:
            continue
        try:
            if not stress(held, proposed, state.quotes, equity, peak).ok:
                continue
            live_bp = round_trip_cost(qty, long_q, short_q) / (qty * long_q.price) * BP
        except PaperError:
            continue
        if live_bp > pick.stress_round_trip_bp:
            continue
        return Decision(proposed, changed=(pick.long_id, pick.short_id))
    return None


# ---------------------------------------------------------------------------------------
# 6. Decision: existing risk first, candidates last
# ---------------------------------------------------------------------------------------
def _groups(state: State) -> dict:
    groups = {}
    for leg in state.legs:
        if leg.ok:
            groups.setdefault(leg.underlying, []).append(leg)
    return groups


def _is_lone(legs: list) -> bool:
    """Every leg on one side: a directional holding with no counterpart on its underlying."""
    return all(leg.qty > 0 for leg in legs) or all(leg.qty < 0 for leg in legs)


def requested_cuts(state: State, tier: int, degraded: bool, equity=None) -> dict:
    """Share of each underlying group that policy wants cut on this call, before the fee check.

    Rebuilt from the real holdings every time: identified lone legs go to zero, drawdown tiers
    and missing prices cut every group, and a fully priced book is brought inside the hard caps
    (10% gross, 5% per venue, 2% per underlying, 10% per venue side) with no tolerance.
    """
    groups = _groups(state)
    equity = state.equity if equity is None else equity
    unknown = any(not leg.ok for leg in state.legs)
    base = max(TIER_CUT[tier], DEGRADED_CUT) if degraded else TIER_CUT[tier]
    keep = {name: ZERO if not unknown and _is_lone(legs) else ONE - base for name, legs in groups.items()}
    if not unknown and tier < 3:
        quotes = state.quotes
        exp = exposure(state.held(), quotes)
        for name, value in exp.by_underlying.items():
            if value * keep[name] > UNDERLYING_CAP * equity:
                keep[name] = UNDERLYING_CAP * equity / value * SCALE_MARGIN
        exp = exposure({leg.id: leg.qty * keep[leg.underlying] for leg in state.legs}, quotes)
        overall = ONE
        cap = TIER_GROSS_CAP[tier] * equity
        if exp.gross > cap:
            overall = min(overall, cap / exp.gross)
        for value in exp.by_venue.values():
            if value > VENUE_CAP * equity:
                overall = min(overall, VENUE_CAP * equity / value)
        for longs, shorts in exp.venue_sides.values():
            if not permanent_cap_ok(longs, shorts, equity):
                overall = min(overall, PERMANENT_CAP * equity / max(longs, shorts))
        if overall < 1:
            keep = {name: share * overall * SCALE_MARGIN for name, share in keep.items()}
    return {name: ONE - max(share, ZERO) for name, share in keep.items()}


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


def reduction_targets(state: State, cuts: dict, scale=ONE, lone_scale=None) -> tuple:
    """(reduce_only targets, equity lost, notional traded) for the requested cuts.

    scale slices every paired group by the same factor while lone legs still close in full.
    lone_scale (used only when nothing else survives) slices the lone legs and leaves pairs alone.
    """
    groups = _groups(state)
    unknown = any(not leg.ok for leg in state.legs)
    targets, spent, traded = {}, ZERO, ZERO
    for name in sorted(groups):
        legs = groups[name]
        lone = not unknown and _is_lone(legs)
        if lone_scale is None:
            share = cuts.get(name, ZERO) * (ONE if lone else scale)
        else:
            share = cuts.get(name, ZERO) * lone_scale if lone else ZERO
        if share <= 0:
            continue
        made = _reduce_group(legs, share, unknown)
        if made is not None:
            targets.update(made[0])
            spent += made[1]
            traded += made[2]
    return targets, spent, traded


def _priced(state: State) -> dict:
    return {leg.id: leg.qty for leg in state.legs
            if state.quotes.get(leg.id) is not None and state.quotes[leg.id].kind != "invalid"}


def _reduction_cost(state: State, targets: dict):
    """(equity lost, notional traded) for these reduce_only targets, or None if not computable."""
    held = state.held()
    spent = traded = ZERO
    try:
        for key in sorted(targets):
            fill = cost(targets[key] - held[key], state.quotes.get(key), k_fallback=K_MAX)
            spent += fill.adverse_cost
            traded += fill.notional
    except (CostError, KeyError):
        return None
    return spent, traded


def _worsens_permanent_cap(state: State, targets: dict, spent: Decimal, base=None) -> bool:
    """True when a venue's net side excess over 10% E' would grow. base caches (priced book, its exposure)."""
    priced, old = base if base is not None else (_priced(state), None)
    if old is None:
        old = exposure(priced, state.quotes)
    after = dict(priced)
    after.update(targets)
    new = exposure(after, state.quotes)
    e_post = state.equity - spent
    for venue, (longs, shorts) in new.venue_sides.items():
        was_l, was_s = old.venue_sides.get(venue, (ZERO, ZERO))
        if abs(longs - shorts) > PERMANENT_CAP * e_post and abs(longs - shorts) > abs(was_l - was_s):
            return True
    return False


def _worst_path(state: State, targets=None, spent=ZERO, priced=None):
    """Lowest buffer on the joint stress path once these targets have filled at this cost
    (targets=None: the book is kept as it is). None when there is no peak to measure against."""
    if state.peak is None:
        return None
    after = dict(_priced(state) if priced is None else priced)
    if targets:
        after.update(targets)
    try:
        # Starting from post-cost equity on the remaining book is the fill point of the path.
        path = (("joint", ("reject", "rally") + STRESS_SHOCKS),)
        return stress(after, after, state.quotes, state.equity - spent, state.peak, paths=path).min_buffer
    except PaperError:
        return None


class Reduction:
    __slots__ = ("targets", "legal", "cost", "traded", "e_post", "survives", "worst")


def evaluate_reduction(state: State, targets: dict, spent=None, base=None) -> Reduction:
    """Whole-book accounting for one reduce_only candidate: legality, total cost over every
    changed leg, post-cost equity against the 97% line, per-venue side excess, and the worst
    point of the joint stress path on what would remain. spent and base are optional caches."""
    out = Reduction()
    out.targets, out.legal, out.survives = targets, False, False
    out.cost = out.traded = out.e_post = out.worst = None
    try:
        check_reduce_only(state.legs, targets, state.quotes)
    except NoSafeDecision:
        return out
    if spent is None:
        spent = _reduction_cost(state, targets)
        if spent is None:
            return out
    out.cost, out.traded = spent
    out.e_post = state.equity - out.cost
    out.survives = out.e_post > 0 and (state.peak is None or not breached(out.e_post, state.peak))
    out.legal = not _worsens_permanent_cap(state, targets, out.cost, base)
    doomed = state.peak is not None and breached(state.equity, state.peak)
    if out.legal and (out.survives or doomed):
        out.worst = _worst_path(state, targets, out.cost, base[0] if base is not None else None)
    return out


def build_reduction(state: State, cuts: dict, forced: bool):
    """The reduce_only decision for these cuts, or None when no candidate is acceptable.

    Candidates are synchronous slices of the requested cut. While the account is still inside
    the elimination line, a candidate whose own cost would cross it is never chosen; among the
    rest the one with the best worst stress point wins, the larger cut on a tie. The 97.75%
    entry buffer is deliberately not applied here: being inside it must not block de-risking.
    """
    doomed = state.peak is not None and breached(state.equity, state.peak)
    seen, pool = set(), []
    priced = _priced(state)
    base = (priced, exposure(priced, state.quotes))
    groups = _groups(state)
    unknown = any(not leg.ok for leg in state.legs)
    # With no paired group to slice, every scale gives the same targets: build them once.
    sliceable = any(cuts.get(name, ZERO) > 0 and (unknown or not _is_lone(legs)) for name, legs in groups.items())

    def consider(made: tuple) -> None:
        targets, spent, traded = made
        if not targets:
            return
        mark = tuple(sorted(targets.items()))
        if mark in seen:
            return
        seen.add(mark)
        found = evaluate_reduction(state, targets, (spent, traded), base)
        if found.legal and (doomed or found.survives):
            pool.append(found)

    for scale in (SLICE_GRID if sliceable else SLICE_GRID[:1]):
        consider(reduction_targets(state, cuts, scale))
    if not pool and sliceable:
        for scale in SLICE_GRID_FINE:
            consider(reduction_targets(state, cuts, scale))
    if not pool:
        # Even closing the lone legs in full is too expensive: slice them, leave pairs alone.
        for scale in SLICE_GRID + SLICE_GRID_FINE:
            consider(reduction_targets(state, cuts, lone_scale=scale))
    if not pool:
        return None

    def rank(made: Reduction):
        return (made.worst if made.worst is not None else ZERO, made.traded)

    best = pool[0]
    for made in pool[1:]:
        if rank(made) > rank(best):
            best = made
    if not forced:
        kept = _worst_path(state, priced=priced)
        if kept is not None and best.worst is not None and best.worst < kept:
            return None  # trading would leave the worst case worse than not trading
    return Decision(best.targets, reduce_only=True)


def plan(state: State, evidence=None) -> Decision:
    """Pure and deterministic. Handles existing risk before it looks at any candidate."""
    if not state.legs:
        if state.flagged:
            raise NoSafeDecision("reduce_only_required_with_empty_book")
        return plan_entry(state, evidence) or Decision({})
    tier = drawdown_tier(state.equity, state.peak)
    if state.peak is not None and breached(state.equity, state.peak):
        tier = 3
    degraded = state.flagged or any(not leg.ok for leg in state.legs)
    cuts = requested_cuts(state, tier, degraded)
    if any(cut > 0 for cut in cuts.values()):
        # The caps bind on post-cost equity: size the trim once more against E minus its cost.
        spent = reduction_targets(state, cuts)[1]
        if spent > 0:
            cuts = requested_cuts(state, tier, degraded, state.equity - spent)
    if degraded:
        # A plain copy is not a legal hold here. Only an explicit reduction can go out.
        decision = build_reduction(state, cuts, forced=True)
        if decision is None:
            raise NoSafeDecision("no_legal_reduction")
        return decision
    if any(cut > 0 for cut in cuts.values()):
        decision = build_reduction(state, cuts, forced=False)
        # When no exit is affordable this hour, keeping the exact book is the safe decision.
        return decision if decision is not None else Decision(state.held())
    return plan_entry(state, evidence) or Decision(state.held())


def _context():
    # Fresh context per call: 80 digits, default traps, nothing inherited from the caller.
    return localcontext(Context(prec=80))


def run(text: str) -> bytes:
    """Snapshot text to response bytes, through the production path (no evidence, no adds)."""
    with _context():
        state = parse_snapshot(strict_loads(text))
        return validate_and_encode(plan(state, PRODUCTION_EVIDENCE), state, allow_adds=False)


def decide(snapshot: dict) -> dict:
    """Starter-compatible entry: parsed snapshot in, JSON-ready decision out."""
    with _context():
        state = parse_snapshot(snapshot)
        payload = validate_and_encode(plan(state, PRODUCTION_EVIDENCE), state, allow_adds=False)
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
