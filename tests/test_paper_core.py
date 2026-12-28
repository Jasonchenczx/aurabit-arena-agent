"""Counter-example tests for the paper.py safety core. Synthetic fixtures only.

No network, no market files, no credentials, nothing written outside temporary directories.
Entries are exercised only by calling pure functions with an in-process FrozenEvidence object;
every test that goes through real stdin checks that the production path adds no risk.

Run from the project root:
    python -IB -m unittest discover -s tests -v
"""

import copy
import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from decimal import Decimal as D
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAPER = ROOT / "paper.py"
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import paper  # noqa: E402

NOW = 1798761600000 + 12 * 3600_000 + 30 * 60_000  # 12:30 UTC: mid-day and mid-hour
BN, HL = "binance", "hyperliquid"


# ---------------------------------------------------------------------------------------
# Synthetic builders
# ---------------------------------------------------------------------------------------
def perp(key, underlying, price="100", s="1", k="20", f=None, age=1000, **extra):
    venue = key.split(":", 1)[0]
    quote = {
        "instrument": key, "venue": venue, "underlying": underlying, "price": price,
        "fee_bps": f if f is not None else ("5" if venue == BN else "4.5"),
        "slippage_bps": s, "as_of_ms": NOW - age,
    }
    if k is not None:
        quote["impact_bps_per_million"] = k
    quote.update(extra)
    return quote


def spot(key, underlying, bid="99.8", ask="100.2", price="100", s="3", k="100", age=1000, **extra):
    quote = {
        "instrument": key, "venue": key.split(":", 1)[0], "underlying": underlying, "market": "spot",
        "price": price, "bid": bid, "ask": ask, "fee_bps": "10", "slippage_bps": s,
        "impact_bps_per_million": k, "price_source": "datahub", "as_of_ms": NOW - age,
        "volume_24h_usd": "10000000", "volume_end_ms": NOW - 60_000,
    }
    quote.update(extra)
    return quote


def pos(key, quantity, **extra):
    out = {"instrument": key, "quantity": quantity}
    out.update(extra)
    return out


def snap(positions=(), quotes=(), equity="10000000", peak="10000000", **top):
    account = {"id": "fixture", "cash": equity, "equity": equity, "positions": list(positions)}
    if peak is not None:
        account["peak"] = peak
    out = {"version": 1, "now_ms": NOW, "account": account, "quotes": list(quotes)}
    out.update(top)
    return out


def pair_quotes(name, price="100", **kw):
    """Direct perpetuals on the same underlying at Binance and Hyperliquid."""
    return [perp(f"{BN}:{name}USDT", f"u:{name.lower()}", price, **kw),
            perp(f"{HL}:{name}", f"u:{name.lower()}", price, **kw)]


def pair_positions(name, qty="1000"):
    return [pos(f"{BN}:{name}USDT", qty), pos(f"{HL}:{name}", "-" + qty)]


def cli(payload, cwd=None, env=None):
    data = payload if isinstance(payload, bytes) else json.dumps(payload).encode("utf-8")
    done = subprocess.run([sys.executable, "-IB", str(PAPER)], input=data, capture_output=True,
                          cwd=cwd, env=env, timeout=60)
    return done.returncode, done.stdout, done.stderr


def wire_targets(stdout):
    body = json.loads(stdout.decode("utf-8"))
    return body, {row["instrument"]: row["quantity"] for row in body["targets"]}


class Core(unittest.TestCase):
    """Runs every test inside the 80-digit context the production path uses."""

    def setUp(self):
        ctx = paper._context()
        ctx.__enter__()
        self.addCleanup(ctx.__exit__, None, None, None)

    def state(self, snapshot):
        return paper.parse_snapshot(paper.strict_loads(json.dumps(snapshot)))

    def refused(self, payload, code=None):
        rc, out, err = cli(payload)
        self.assertNotEqual(rc, 0, out)
        self.assertEqual(out, b"")
        if code is not None:
            self.assertIn(code.encode(), err)
        return err


# =======================================================================================
# Group 1: elimination line, dynamic high-water mark, no template buying
# =======================================================================================
class Group1Drawdown(Core):
    def test_line_at_10400000_and_10088000(self):
        peak = D("10400000")
        self.assertFalse(paper.breached(D("10088000"), peak))           # 100E == 97H: not over
        self.assertTrue(paper.breached(D("10088000") - D("0.01"), peak))  # one cent lower: over
        self.assertEqual(paper.buffer(D("10088000"), peak), D("-78000"))

    def test_tier_boundaries_are_inclusive(self):
        peak = D("10000000")
        for equity, tier in (("9925000.01", 0), ("9925000", 1), ("9875000.01", 1), ("9875000", 2),
                             ("9825000.01", 2), ("9825000", 3), ("9700000", 3)):
            with self.subTest(equity=equity):
                self.assertEqual(paper.drawdown_tier(D(equity), peak), tier)
        self.assertEqual(paper.drawdown_tier(D("1"), None), 0)

    def test_high_water_mark_is_refreshed_event_by_event(self):
        st = self.state(snap(pair_positions("AAA"), pair_quotes("AAA"), equity="1000000", peak="1000000"))
        held = st.held()
        up_down = paper.stress(held, held, st.quotes, st.equity, st.peak,
                               paths=(("up_down", ("reject", "rally", "basis")),))
        # +5,000 then -5,000 on 100k per side. H follows the high to 1,005,000.
        self.assertEqual([(e, h) for _, _, e, h, _ in up_down.trace],
                         [(D("1000000"), D("1000000")), (D("1005000"), D("1005000")), (D("1000000"), D("1005000"))])
        self.assertEqual(up_down.min_buffer, D("17612.5"))   # a frozen H would have said 22,500
        self.assertEqual(up_down.worst_event, "up_down:basis")
        down = paper.stress(held, held, st.quotes, st.equity, st.peak, paths=(("down", ("reject", "basis")),))
        self.assertEqual(down.min_buffer, D("17500"))

    def test_fill_then_basis_matches_hand_arithmetic(self):
        st = self.state(snap((), pair_quotes("AAA"), equity="1000000", peak="1000000"))
        proposed = {f"{BN}:AAAUSDT": D(1000), f"{HL}:AAA": D(-1000)}
        res = paper.stress({}, proposed, st.quotes, st.equity, st.peak, paths=(("p", ("fill", "basis")),))
        # each leg: offset 1 bp + 20 * 0.1 = 3 bp -> 30; fees 100030 * 5 bp and 99970 * 4.5 bp
        fill_cost = D(30) + D("50.015") + D(30) + D("44.9865")
        self.assertEqual(res.trace[0][2], D("1000000") - fill_cost)
        self.assertEqual(res.min_buffer, D("1000000") - fill_cost - D(5000) - D("977500"))

    def test_joint_path_is_worse_than_every_single_shock(self):
        quotes, positions = [], []
        for name in ("AAA", "BBB", "CCC", "DDD", "EEE"):
            quotes += pair_quotes(name)
            positions += pair_positions(name)
        st = self.state(snap(positions, quotes, equity="9900000", peak="10000000"))
        held = st.held()
        res = paper.stress(held, held, st.quotes, st.equity, st.peak)
        by_path = {}
        for name, _event, _e, _h, point in res.trace:
            by_path[name] = min(point, by_path.get(name, point))
        singles = [v for k, v in by_path.items() if k.startswith("reject+") and k != "reject+joint"]
        self.assertTrue(all(v > 0 for v in singles), by_path)
        self.assertLess(by_path["reject+joint"], min(singles))
        self.assertTrue(res.worst_event.endswith("joint:exit"), res.worst_event)
        names = [name for name, _ in paper.default_paths()]
        for needed in ("fill+basis", "fill+venue", "fill+opposite", "fill+settle", "fill+miss2", "fill+exit",
                       "fill+rally+basis", "fill+joint", "reject+joint"):
            self.assertIn(needed, names)

    def test_joint_stress_can_refuse_what_single_shocks_allow(self):
        quotes, positions = [], []
        for name in ("AAA", "BBB", "CCC", "DDD", "EEE"):
            quotes += pair_quotes(name)
            positions += pair_positions(name)
        st = self.state(snap(positions, quotes, equity="9900000", peak="10000000"))
        held = st.held()
        single = tuple(p for p in paper.default_paths() if "joint" not in p[0])
        self.assertTrue(paper.stress(held, held, st.quotes, st.equity, st.peak, paths=single).ok)
        self.assertFalse(paper.stress(held, held, st.quotes, st.equity, st.peak).ok)

    def test_stress_refuses_without_a_peak(self):
        st = self.state(snap((), pair_quotes("AAA"), peak=None))
        self.assertRaises(paper.RiskError, paper.stress, {}, {}, st.quotes, st.equity, st.peak)

    def test_original_input_json_gives_legal_empty_targets(self):
        rc, out, err = cli((ROOT / "input.json").read_bytes())
        self.assertEqual((rc, out, err), (0, b'{"targets": []}\n', b""))

    def test_no_template_buying_without_peak_prediction_or_history(self):
        quotes = pair_quotes("BTC", "80000") + pair_quotes("ETH", "2000") + pair_quotes("SOL", "100")
        variants = [snap((), quotes), snap((), quotes, peak=None), snap((), quotes, peak="not-a-number"),
                    snap((), quotes, peak="0"), snap((), [q for q in quotes if q.pop("impact_bps_per_million", 1)]),
                    snap((), [])]
        for snapshot in variants:
            with self.subTest(peak=snapshot["account"].get("peak", "absent")):
                rc, out, err = cli(snapshot)
                self.assertEqual((rc, out, err), (0, b'{"targets": []}\n', b""))
                self.assertEqual(paper.decide(snapshot), {"targets": []})

    def test_held_book_without_peak_is_copied_exactly(self):
        snapshot = snap(pair_positions("AAA", "12.50"), pair_quotes("AAA"), peak=None)
        rc, out, _ = cli(snapshot)
        body, targets = wire_targets(out)
        self.assertEqual(rc, 0)
        self.assertEqual(set(body), {"targets"})
        self.assertEqual(targets, {f"{BN}:AAAUSDT": "12.50", f"{HL}:AAA": "-12.50"})


# =======================================================================================
# Group 2: permanent caps, first-version caps, post-cost breaches
# =======================================================================================
class Group2Caps(Core):
    E = D("10000000")

    def test_permanent_cap_function(self):
        self.assertTrue(paper.permanent_cap_ok(D("1000000"), D("1000000"), self.E))       # exactly at the cap
        self.assertFalse(paper.permanent_cap_ok(D("1000000.01"), D("1000000"), self.E))   # one cent more on L
        self.assertFalse(paper.permanent_cap_ok(D("1000000"), D("1000000.01"), self.E))
        # net 100k passes on its own, each side does not
        self.assertLessEqual(abs(D("1200000") - D("1100000")), paper.PERMANENT_CAP * self.E)
        self.assertFalse(paper.permanent_cap_ok(D("1200000"), D("1100000"), self.E))
        self.assertTrue(paper.permanent_cap_ok(D("1000000"), D(0), self.E))               # net exactly 10%
        self.assertFalse(paper.permanent_cap_ok(D("1000000.01"), D(0), self.E))

    def free(self, quotes):
        return [dict(q, slippage_bps="0", impact_bps_per_million="0", fee_bps="0") for q in quotes]

    def test_first_version_venue_cap_triggers_before_the_permanent_cap(self):
        # one venue: longs 300k, shorts 300k -> 6% gross on the venue, 3% a side
        names = ("AAA", "BBB", "CCC", "DDD")
        quotes = [perp(f"{BN}:{n}USDT", f"u:{n.lower()}", k="10") for n in names]
        proposed = {f"{BN}:{n}USDT": D(1500) * (1 if i % 2 == 0 else -1) for i, n in enumerate(names)}
        st = self.state(snap((), quotes))
        risk = paper.book_risk({}, proposed, st.quotes, st.equity, st.now)
        self.assertEqual(risk.violations, ["venue_cap"])
        self.assertEqual(risk.exposure.venue_sides[BN], (D(300000), D(300000)))

    def ten_pairs(self, quotes_filter):
        names = ("AAA", "BBB", "CCC", "DDD", "EEE")
        quotes, proposed = [], {}
        for n in names:
            quotes += pair_quotes(n, k="10")
            proposed[f"{BN}:{n}USDT"], proposed[f"{HL}:{n}"] = D(1000), D(-1000)
        st = self.state(snap((), quotes_filter(quotes)))
        return paper.book_risk({}, proposed, st.quotes, st.equity, st.now)

    def test_caps_bind_on_post_cost_equity(self):
        # 1,000,000 gross is exactly 10% of E; with free trading E' == E and every cap is met
        free = self.ten_pairs(self.free)
        self.assertEqual(free.violations, [])
        self.assertEqual(free.e_post, self.E)
        self.assertEqual(free.headroom["gross"], D(0))
        # with real costs E' drops below E, so the same book is over 10% E' and 5% E' per venue
        paid = self.ten_pairs(lambda q: q)
        self.assertLess(paid.e_post, self.E)
        self.assertIn("gross_cap", paid.violations)
        self.assertIn("venue_cap", paid.violations)
        self.assertNotIn("permanent_cap", paid.violations)

    def test_underlying_and_impact_and_platform_caps(self):
        st = self.state(snap((), self.free(pair_quotes("AAA"))))
        ids = (f"{BN}:AAAUSDT", f"{HL}:AAA")
        ok = paper.book_risk({}, {ids[0]: D(1000), ids[1]: D(-1000)}, st.quotes, st.equity, st.now)
        self.assertEqual(ok.violations, [])                                   # 2% exactly
        over = paper.book_risk({}, {ids[0]: D("1000.01"), ids[1]: D(-1000)}, st.quotes, st.equity, st.now)
        self.assertIn("underlying_cap", over.violations)
        st = self.state(snap((), pair_quotes("AAA", k="100")))
        hit = paper.book_risk({}, {ids[0]: D(1000), ids[1]: D(-1000)}, st.quotes, st.equity, st.now)
        self.assertIn("impact_cap", hit.violations)                           # 100k * 100 = 10 bp > 2 bp
        st = self.state(snap((), pair_quotes("AAA", k="20")))
        edge = paper.book_risk({}, {ids[0]: D(1000)}, st.quotes, st.equity, st.now)
        self.assertNotIn("impact_cap", edge.violations)                       # exactly 2 bp
        st = self.state(snap((), self.free(pair_quotes("AAA")), equity="100000", peak="100000"))
        huge = paper.book_risk({}, {ids[0]: D("1000.01")}, st.quotes, st.equity, st.now)
        self.assertIn("platform_gross", huge.violations)                      # gross above E'

    def test_missing_impact_blocks_an_add(self):
        st = self.state(snap((), pair_quotes("AAA", k=None)))
        risk = paper.book_risk({}, {f"{BN}:AAAUSDT": D(1)}, st.quotes, st.equity, st.now)
        self.assertEqual(risk.violations, ["cost:missing_impact"])

    def test_over_cap_old_book_is_trimmed_not_grown(self):
        # one underlying at 6% of equity (3% a side): far over the 2% underlying cap
        snapshot = snap(pair_positions("AAA", "3000"), pair_quotes("AAA", k="1"))
        rc, out, _ = cli(snapshot)
        body, targets = wire_targets(out)
        self.assertEqual(rc, 0)
        self.assertIs(body.get("reduce_only"), True)
        long_q, short_q = D(targets[f"{BN}:AAAUSDT"]), D(targets[f"{HL}:AAA"])
        self.assertEqual(long_q, -short_q)
        self.assertTrue(0 < long_q < 3000)
        self.assertLessEqual(2 * long_q * 100, D("0.02") * D("9999000"))      # inside 2% of a lower-bound E'
        self.assertGreater(2 * long_q * 100, D("0.0199") * D("10000000"))     # trimmed to the cap, not flattened

    def after_trim(self, snapshot):
        """Run the CLI, then rebuild the book and its post-cost equity with separate arithmetic."""
        rc, out, err = cli(snapshot)
        self.assertEqual((rc, err), (0, b""))
        body, targets = wire_targets(out)
        self.assertIs(body.get("reduce_only"), True)
        st = self.state(snapshot)
        new = dict(st.held())
        new.update({k: D(v) for k, v in targets.items()})
        spent = sum(paper.cost(new[k] - q, st.quotes[k]).adverse_cost for k, q in st.held().items())
        e_post = st.equity - spent
        self.assertLess(e_post, st.equity)
        return new, paper.book_risk(new, new, st.quotes, e_post, st.now), e_post

    def test_underlying_cap_has_no_tolerance(self):
        new, risk, e_post = self.after_trim(snap(pair_positions("AAA", "1050"), pair_quotes("AAA")))   # 2.1%
        self.assertEqual(risk.violations, [])
        self.assertEqual(new[f"{BN}:AAAUSDT"], -new[f"{HL}:AAA"])
        gross = sum(abs(q) * 100 for q in new.values())
        self.assertLessEqual(gross, D("0.02") * e_post)                          # inside 2% of post-cost equity
        self.assertGreater(gross, D("0.0199") * e_post)                          # and trimmed to the cap, no further
        just_over = snap(pair_positions("AAA", "1000.01"), pair_quotes("AAA"))   # 2.0002%
        self.assertEqual(self.after_trim(just_over)[1].violations, [])

    def test_gross_and_venue_caps_have_no_tolerance(self):
        quotes, positions = [], []
        for name in ("AAA", "BBB", "CCC", "DDD", "EEE", "FFF"):                  # 6 pairs: 10.5% gross, 5.25% a venue
            quotes += pair_quotes(name)
            positions += pair_positions(name, "875")
        new, risk, e_post = self.after_trim(snap(positions, quotes))
        self.assertEqual(risk.violations, [])
        gross = sum(abs(q) * 100 for q in new.values())
        self.assertLessEqual(gross, D("0.10") * e_post)
        self.assertGreater(gross, D("0.0995") * e_post)
        for venue in (BN, HL):
            self.assertLessEqual(sum(abs(q) * 100 for k, q in new.items() if k.startswith(venue)), D("0.05") * e_post)
        self.assertEqual(len({abs(q) for q in new.values()}), 1)                 # every pair trimmed alike

    def test_venue_cap_binds_on_its_own(self):
        # three pairs held entirely on one venue: 5.4% there, only 5.4% gross overall
        quotes, positions = [], []
        for name in ("AAA", "BBB", "CCC"):
            quotes += [perp(f"{HL}:{name}", f"u:{name.lower()}"),
                       perp(f"{HL}:xyz:{name}", f"u:{name.lower()}", price_source="datahub")]
            positions += [pos(f"{HL}:{name}", "900"), pos(f"{HL}:xyz:{name}", "-900", price_source="datahub")]
        new, risk, e_post = self.after_trim(snap(positions, quotes))
        self.assertEqual(risk.violations, [])
        gross = sum(abs(q) * 100 for q in new.values())
        self.assertLessEqual(gross, D("0.05") * e_post)
        self.assertGreater(gross, D("0.0495") * e_post)

    def test_trim_is_sized_on_post_cost_equity(self):
        # ten underlyings at 4% each on a thin book: the trim itself costs about 0.5% of equity
        quotes, positions = [], []
        for name in ("AAA", "BBB", "CCC", "DDD", "EEE", "FFF", "GGG", "HHH", "III", "JJJ"):
            quotes += pair_quotes(name, s="3", k="1000")
            positions += pair_positions(name, "2000")
        snapshot = snap(positions, quotes)
        new, risk, e_post = self.after_trim(snapshot)
        self.assertLess(e_post, D("9960000"))                                    # tens of thousands spent
        self.assertEqual(risk.violations, [])                                    # and still inside every cap on E'
        gross = sum(abs(q) * 100 for q in new.values())
        self.assertGreater(gross, D("0.10") * D("10000000") * D("0.99"))
        self.assertGreater(D("0.10") * D("10000000"), gross)                     # a trim sized on pre-cost E would sit above 10% E'

    def test_a_book_exactly_at_its_caps_is_held(self):
        quotes, positions = [], []
        for name in ("AAA", "BBB", "CCC", "DDD", "EEE"):                         # 10% gross, 5% a venue, 2% each
            quotes += pair_quotes(name)
            positions += pair_positions(name, "1000")
        body, targets = wire_targets(cli(snap(positions, quotes))[1])
        self.assertEqual((set(body), len(targets), targets[f"{BN}:AAAUSDT"]), ({"targets"}, 10, "1000"))


# =======================================================================================
# Group 3: exact cost model
# =======================================================================================
class Group3Cost(Core):
    def quote(self, raw):
        return self.state(snap((), [raw])).quotes[raw["instrument"]]

    def test_binance_single_leg_100k(self):
        q = self.quote(perp(f"{BN}:AAAUSDT", "u:aaa", "100", s="3", k="100", f="5"))
        buy = paper.cost(D(1000), q)
        self.assertEqual((buy.price, buy.fee, buy.adverse_cost), (D("100.13"), D("50.065"), D("180.065")))
        self.assertEqual((buy.offset_bp, buy.impact_bp, buy.notional), (D(13), D(10), D(100000)))
        sell = paper.cost(D(-1000), q)
        self.assertEqual((sell.price, sell.fee, sell.adverse_cost), (D("99.87"), D("49.935"), D("179.935")))

    def test_guide_example_one_million(self):
        q = self.quote(perp(f"{BN}:AAAUSDT", "u:aaa", "100", s="3", k="100", f="5"))
        self.assertEqual(paper.cost(D(10000), q).adverse_cost, D("10805.15"))
        self.assertEqual(paper.cost(D(-10000), q).adverse_cost, D("10794.85"))

    def test_dual_perp_round_trip_is_310(self):
        st = self.state(snap((), [perp(f"{BN}:AAAUSDT", "u:aaa", "100", s="1", k="20", f="5"),
                                  perp(f"{HL}:AAA", "u:aaa", "100", s="1", k="20", f="4.5")]))
        total = paper.round_trip_cost(D(1000), st.quotes[f"{BN}:AAAUSDT"], st.quotes[f"{HL}:AAA"])
        self.assertEqual(total, D(310))
        self.assertEqual(total / D(100000) * 10000, D(31))                    # 31 bp of one leg's notional

    def test_missing_impact_is_never_treated_as_zero(self):
        q = self.quote(perp(f"{BN}:AAAUSDT", "u:aaa", k=None))
        self.assertIsNone(q.k)
        with self.assertRaises(paper.CostError) as caught:
            paper.cost(D(1), q)
        self.assertEqual(caught.exception.reason, "missing_impact")
        bad = self.quote(perp(f"{BN}:AAAUSDT", "u:aaa", k="-1"))
        self.assertRaises(paper.CostError, paper.cost, D(1), bad)             # unusable is missing, not zero
        self.assertGreater(paper.cost(D(1), q, k_fallback=paper.K_MAX).adverse_cost,
                           paper.cost(D(1), self.quote(perp(f"{BN}:AAAUSDT", "u:aaa", k="0"))).adverse_cost)
        no_fee = perp(f"{BN}:AAAUSDT", "u:aaa")
        del no_fee["fee_bps"]
        self.assertRaises(paper.CostError, paper.cost, D(1), self.quote(no_fee))

    def test_zero_change_costs_nothing(self):
        fill = paper.cost(D(0), None)
        self.assertEqual((fill.fee, fill.adverse_cost, fill.notional), (D(0), D(0), D(0)))
        self.assertEqual(paper.cost(D("0.000"), self.quote(perp(f"{BN}:AAAUSDT", "u:aaa", k=None))).adverse_cost, D(0))

    def test_offset_of_exactly_100_percent_is_rejected(self):
        q = self.quote(perp(f"{BN}:AAAUSDT", "u:aaa", "100", s="0", k="2000", f="5"))
        with self.assertRaises(paper.CostError) as caught:
            paper.cost(D(50000), q)                                           # N = 5,000,000 -> 10,000 bp
        self.assertEqual(caught.exception.reason, "offset_reaches_price")
        self.assertRaises(paper.CostError, paper.cost, D(-50000), q)
        near = paper.cost(D("49999.99"), q)
        self.assertLess(near.offset_bp, 10000)
        st = self.state(snap((), [perp(f"{BN}:AAAUSDT", "u:aaa", "100", s="0", k="2000")]))
        risk = paper.book_risk({}, {f"{BN}:AAAUSDT": D(50000)}, st.quotes, st.equity, st.now)
        self.assertIn("cost:offset_reaches_price", risk.violations)

    def test_an_impossible_exit_is_sliced(self):
        # 5,000,000 on one leg with k = 2000: closing it all at once moves the price 100%
        snapshot = snap([pos(f"{BN}:AAAUSDT", "50000")], [perp(f"{BN}:AAAUSDT", "u:aaa", "100", s="1", k="2000")],
                        equity="9000000", peak="10000000")
        rc, out, _ = cli(snapshot)
        body, targets = wire_targets(out)
        self.assertEqual(rc, 0)
        self.assertIs(body.get("reduce_only"), True)
        # 1/64 of the position is the first slice whose offset stays within 250 bp (1 + 156.25)
        self.assertEqual(D(targets[f"{BN}:AAAUSDT"]), D(50000) * 63 / 64)

    def test_spot_example_from_the_guide(self):
        q = self.quote(spot(f"{BN}:spot:AAAUSDT", "u:aaa"))
        buy = paper.cost(D(2), q)
        self.assertEqual((buy.price, buy.fee), (D("100.2002"), D("0.2004004")))
        self.assertEqual(buy.adverse_cost, D("0.4004") + D("0.2004004"))
        sell = paper.cost(D(-2), q)
        self.assertEqual(sell.price, D("99.7998"))

    def test_spot_fill_needs_both_sides_of_the_book(self):
        for drop in ("bid", "ask"):
            raw = spot(f"{BN}:spot:AAAUSDT", "u:aaa")
            del raw[drop]
            with self.subTest(missing=drop):
                self.assertRaises(paper.CostError, paper.cost, D(-1), self.quote(raw))
        crossed = self.quote(spot(f"{BN}:spot:AAAUSDT", "u:aaa", bid="100.3", ask="100.2"))
        self.assertRaises(paper.CostError, paper.cost, D(1), crossed)

    def test_spot_add_limits_and_their_edges(self):
        key = f"{BN}:spot:AAAUSDT"
        check = lambda d, **kw: paper.spot_add_violations(D(d), self.quote(spot(key, "u:aaa", **kw)), NOW)
        self.assertEqual(check("2", ask_size="2"), [])
        self.assertEqual(check("2.000001", ask_size="2"), ["ask_size_limit"])
        self.assertEqual(check("2"), [])                                         # no ask_size: depth unknown
        self.assertEqual(check("2", volume_24h_usd="2880000"), [])               # 200 * 14400 == V
        self.assertEqual(check("2", volume_24h_usd="2879999.99"), ["volume_limit"])
        self.assertEqual(check("2", volume_24h_usd="0"), ["no_volume_sample"])
        self.assertEqual(check("2", volume_end_ms=NOW - 13 * 3600_000), ["no_volume_sample"])   # yesterday
        self.assertEqual(check("2", volume_end_ms=NOW + 1), ["no_volume_sample"])               # after the fill
        self.assertEqual(check("2", bid="99.5", ask="100.5"), [])                # 100 bp exactly
        self.assertEqual(check("2", bid="99.5", ask="100.51", price="100.005"), ["spread_limit"])
        self.assertEqual(check("2", close_only=True), ["close_only"])
        # reductions are exempt from every add limit
        self.assertEqual(check("-2", volume_24h_usd="0", bid="90", ask="110", ask_size="0.1", close_only=True), [])

    def test_production_risk_check_never_admits_a_spot_add(self):
        st = self.state(snap((), [spot(f"{BN}:spot:AAAUSDT", "u:aaa", ask_size="5")]))
        key = f"{BN}:spot:AAAUSDT"
        self.assertIn("spot_add_disabled", paper.book_risk({}, {key: D(2)}, st.quotes, st.equity, st.now).violations)
        opened = paper.book_risk({}, {key: D(2)}, st.quotes, st.equity, st.now, allow_spot_adds=True)
        self.assertEqual(opened.violations, [])
        too_big = paper.book_risk({}, {key: D(6)}, st.quotes, st.equity, st.now, allow_spot_adds=True)
        self.assertIn("ask_size_limit", too_big.violations)


# =======================================================================================
# Group 4: the three modes and the missing-price state machine
# =======================================================================================
class Group4Modes(Core):
    def book(self, extra_positions=(), extra_quotes=(), **top):
        return snap(pair_positions("AAA") + list(extra_positions), pair_quotes("AAA") + list(extra_quotes), **top)

    def test_old_third_leg_is_kept_in_default_mode(self):
        third = f"{HL}:xyz:AAA"                                                   # third leg of one neutral group
        held = [pos(f"{BN}:AAAUSDT", "1000"), pos(f"{HL}:AAA", "-600"), pos(third, "-400", price_source="datahub")]
        snapshot = snap(held, pair_quotes("AAA") + [perp(third, "u:aaa", price_source="datahub")])
        rc, out, err = cli(snapshot)
        body, targets = wire_targets(out)
        self.assertEqual((rc, err, set(body)), (0, b"", {"targets"}))
        self.assertEqual(targets, {f"{BN}:AAAUSDT": "1000", f"{HL}:AAA": "-600", third: "-400"})
        st = self.state(snapshot)
        dropped = {k: v for k, v in st.held().items() if k != third}
        with self.assertRaises(paper.NoSafeDecision) as caught:
            paper.check_default(st.legs, dropped)
        self.assertEqual(caught.exception.reason, "old_leg_not_preserved")
        changed = dict(st.held(), **{third: D(-399)})
        self.assertRaises(paper.NoSafeDecision, paper.check_default, st.legs, changed)
        paper.check_default(st.legs, changed, changed={third})                    # an explicit change is fine

    def test_empty_targets_while_holding_need_an_explicit_full_close(self):
        st = self.state(self.book())
        with self.assertRaises(paper.NoSafeDecision) as caught:
            paper.check_default(st.legs, {})
        self.assertEqual(caught.exception.reason, "empty_targets_while_holding")
        paper.check_default(st.legs, {}, changed=set(st.held()))
        self.assertRaises(paper.NoSafeDecision, paper.check_default, st.legs, dict(st.held(), **{f"{HL}:AAA": D(0)}),
                          {f"{HL}:AAA"})                                         # closes are omitted, not zeroed

    def assert_pair_cut(self, snapshot, long_qty="900", short_qty="-900"):
        rc, out, err = cli(snapshot)
        self.assertEqual((rc, err), (0, b""))
        body, targets = wire_targets(out)
        self.assertEqual({k: v for k, v in body.items() if k != "targets"}, {"reduce_only": True})
        self.assertEqual(targets, {f"{BN}:AAAUSDT": long_qty, f"{HL}:AAA": short_qty})

    def test_unrelated_missing_price_allows_only_a_paired_cut(self):
        # the third holding has no quote at all: a plain copy is not legal, the priced pair shrinks 10%
        self.assert_pair_cut(self.book([pos(f"{BN}:CCCUSDT", "5")]))

    def test_61_second_old_leg_counts_as_missing(self):
        stale = perp(f"{BN}:CCCUSDT", "u:ccc", age=61_000)
        self.assert_pair_cut(self.book([pos(f"{BN}:CCCUSDT", "5")], [stale]))
        edge = perp(f"{BN}:CCCUSDT", "u:ccc", age=60_000)                        # 60 s exactly is still fresh:
        fresh_book = snap(pair_positions("AAA", "500") + [pos(f"{BN}:CCCUSDT", "5")], pair_quotes("AAA") + [edge])
        body, targets = wire_targets(cli(fresh_book)[1])
        self.assertEqual(targets, {f"{BN}:CCCUSDT": "0"})                         # priced and identified, the pair is left alone
        self.assertIs(body.get("reduce_only"), True)
        future = perp(f"{BN}:CCCUSDT", "u:ccc", age=-1)                          # from the future
        self.assert_pair_cut(self.book([pos(f"{BN}:CCCUSDT", "5")], [future]))

    def test_a_neutral_pair_with_one_unpriced_leg_is_never_split(self):
        quotes = pair_quotes("AAA")
        quotes[1]["as_of_ms"] = NOW - 61_000
        self.refused(snap(pair_positions("AAA"), quotes), "no_legal_reduction")
        self.refused(snap(pair_positions("AAA"), quotes[:1]), "no_legal_reduction")
        self.refused(snap(pair_positions("AAA"), quotes[:1], reduce_only_required=True), "no_legal_reduction")
        # tier 3 changes nothing: the priced leg alone may still not be touched
        self.refused(snap(pair_positions("AAA"), quotes[:1], equity="9800000"), "no_legal_reduction")

    def test_mapping_or_source_change_makes_a_leg_unverified(self):
        ref = {"instrument": "ibkr:usequity:4815747", "venue": "ibkr", "underlying": "u:aaa", "price": "100",
               "fee_bps": "2", "slippage_bps": "1", "impact_bps_per_million": "20", "as_of_ms": NOW - 1000,
               "price_source": "proxy", "mapped_instrument": f"{HL}:AAA"}
        quotes = pair_quotes("AAA") + [ref]
        held = [pos(f"{BN}:AAAUSDT", "1000"),
                pos("ibkr:usequity:4815747", "-1000", price_source="proxy", mapped_instrument=f"{HL}:AAA")]
        body, targets = wire_targets(cli(snap(held, quotes))[1])
        self.assertNotIn("reduce_only", body)                                     # consistent mapping: plain hold
        self.assertEqual(targets["ibkr:usequity:4815747"], "-1000")
        moved = copy.deepcopy(held)
        moved[1]["mapped_instrument"] = f"{BN}:AAAUSDT"
        self.refused(snap(moved, quotes), "no_legal_reduction")
        resourced = copy.deepcopy(held)
        resourced[1]["price_source"] = "ibkr"
        self.refused(snap(resourced, quotes), "no_legal_reduction")
        st = self.state(snap(moved, quotes))
        self.assertEqual(paper.capabilities(st)["per_leg_validity"]["ibkr:usequity:4815747"], "source_changed")
        drifted = copy.deepcopy(quotes)
        drifted[2]["price"] = "100.01"                                            # proxy no longer equals its reference
        self.refused(snap(held, drifted), "no_legal_reduction")

    def test_delisted_orphan_leg(self):
        orphan = [pos(f"{HL}:ZZZ", "3")]
        self.refused(snap(orphan, pair_quotes("AAA")), "no_legal_reduction")       # no quote, nothing legal
        self.refused(snap(orphan, pair_quotes("AAA"), reduce_only_required=True), "no_legal_reduction")
        # with other complete pairs on the book, those shrink and the orphan is left alone
        self.assert_pair_cut(self.book(orphan))
        # a lone priced leg next to an unknown one may be the unknown one's hedge: do not touch it
        lone = [pos(f"{BN}:CCCUSDT", "5")] + orphan
        self.refused(snap(lone, [perp(f"{BN}:CCCUSDT", "u:ccc")]), "no_legal_reduction")

    def test_identified_lone_leg_goes_to_zero_first(self):
        # one closable direct perpetual, fresh price, 1,000 USD of direction, nothing to pair it with
        for top in ({}, {"reduce_only_required": True}):
            for qty in ("10", "-10"):
                with self.subTest(top=top, qty=qty):
                    snapshot = snap([pos(f"{HL}:CCC", qty)], [perp(f"{HL}:CCC", "u:ccc", close_only=True)], **top)
                    rc, out, err = cli(snapshot)
                    body, targets = wire_targets(out)
                    self.assertEqual((rc, err, body.get("reduce_only"), targets), (0, b"", True, {f"{HL}:CCC": "0"}))
        # next to healthy pairs only the lone leg is listed; with a forced reduction the pair shrinks as well
        lone, lone_quote = [pos(f"{BN}:CCCUSDT", "-5")], [perp(f"{BN}:CCCUSDT", "u:ccc")]
        _, targets = wire_targets(cli(snap(pair_positions("AAA", "500") + lone, pair_quotes("AAA") + lone_quote))[1])
        self.assertEqual(targets, {f"{BN}:CCCUSDT": "0"})
        # a pair sitting exactly on its 2% cap is trimmed too: the lone leg's exit cost lowers E'
        _, targets = wire_targets(cli(self.book(lone, lone_quote))[1])
        self.assertEqual(set(targets), {f"{BN}:AAAUSDT", f"{BN}:CCCUSDT", f"{HL}:AAA"})
        self.assertTrue(D(998) < D(targets[f"{BN}:AAAUSDT"]) == -D(targets[f"{HL}:AAA"]) < D(1000))
        _, targets = wire_targets(cli(self.book(lone, lone_quote, reduce_only_required=True))[1])
        self.assertEqual(targets, {f"{BN}:AAAUSDT": "900", f"{BN}:CCCUSDT": "0", f"{HL}:AAA": "-900"})
        # two legs on the same side are still lone; a partly hedged group is not
        same_side = [pos(f"{BN}:CCCUSDT", "5"), pos(f"{HL}:CCC", "3")]
        _, targets = wire_targets(cli(snap(same_side, pair_quotes("CCC")))[1])
        self.assertEqual(targets, {f"{BN}:CCCUSDT": "0", f"{HL}:CCC": "0"})
        partly = [pos(f"{BN}:CCCUSDT", "5"), pos(f"{HL}:CCC", "-3")]
        body, targets = wire_targets(cli(snap(partly, pair_quotes("CCC")))[1])
        self.assertEqual((set(body), targets), ({"targets"}, {f"{BN}:CCCUSDT": "5", f"{HL}:CCC": "-3"}))

    def test_lone_leg_is_sliced_when_closing_it_whole_would_cross_the_line(self):
        # 95,000 USD on a thin book: closing it all costs about 1,880 with 1,000 left above the line
        snapshot = snap([pos(f"{BN}:AAAUSDT", "950")], [perp(f"{BN}:AAAUSDT", "u:aaa", s="3", k="2000")],
                        equity="9701000")
        st = self.state(snapshot)
        whole = paper.cost(D(-950), st.quotes[f"{BN}:AAAUSDT"]).adverse_cost
        self.assertGreater(whole, 1000)
        body, targets = wire_targets(cli(snapshot)[1])
        self.assertEqual((body.get("reduce_only"), targets), (True, {f"{BN}:AAAUSDT": "285"}))   # 70% off
        spent = paper.cost(D(285 - 950), st.quotes[f"{BN}:AAAUSDT"]).adverse_cost
        self.assertGreaterEqual(100 * (D("9701000") - spent), 97 * D("10000000"))
        self.assertGreater(paper.cost(D("-712.5"), st.quotes[f"{BN}:AAAUSDT"]).adverse_cost, 1000)   # 75% would not survive

    def test_reduce_only_required_forces_reduce_only_alone(self):
        self.assert_pair_cut(self.book(reduce_only_required=True))
        self.refused(snap((), pair_quotes("AAA"), reduce_only_required=True), "reduce_only_required_with_empty_book")
        self.refused(self.book(reduce_only_required="true"), "invalid_reduce_only_required")
        self.refused(self.book(reduce_only_required=1), "invalid_reduce_only_required")
        st = self.state(self.book(reduce_only_required=True))
        for decision in (paper.Decision(st.held()), paper.Decision({}, changed=st.held()),
                         paper.Decision({f"{BN}:AAAUSDT": D(900), f"{HL}:AAA": D(-900)}, reduce_only=True, require_hedge=True)):
            with self.assertRaises(paper.NoSafeDecision) as caught:
                paper.validate_and_encode(decision, st)
            self.assertEqual(caught.exception.reason, "reduce_only_required")

    def test_reduce_only_validator(self):
        third = [pos(f"{BN}:CCCUSDT", "-7")]
        st = self.state(self.book(third, [perp(f"{BN}:CCCUSDT", "u:ccc")]))
        a, b, c = f"{BN}:AAAUSDT", f"{HL}:AAA", f"{BN}:CCCUSDT"
        ok = lambda t: paper.check_reduce_only(st.legs, {k: D(v) for k, v in t.items()}, st.quotes)
        ok({a: "400", b: "-400"})
        ok({a: "0", b: "0"})
        ok({c: "-6.999999"})
        ok({c: "0"})
        for bad, reason in (({}, "reduce_only_empty"),
                            ({a: "400"}, "reduce_only_net_increase"),            # one leg of a neutral pair
                            ({b: "0"}, "reduce_only_net_increase"),
                            ({a: "1000", b: "-400"}, "reduce_only_not_smaller"), # unchanged is not a reduction
                            ({a: "1000.000001", b: "-1000.000001"}, "reduce_only_not_smaller"),
                            ({c: "1"}, "reduce_only_not_smaller"),               # flipped
                            ({c: "-7"}, "reduce_only_not_smaller"),
                            ({f"{BN}:NEWUSDT": "0"}, "reduce_only_not_held"),
                            ({a: "400", b: "-399"}, "reduce_only_net_increase")):
            with self.subTest(bad=bad):
                with self.assertRaises(paper.NoSafeDecision) as caught:
                    ok(bad)
                self.assertEqual(caught.exception.reason, reason)

    def test_reduce_only_with_unequal_legs_may_shrink_but_not_flip_the_net(self):
        st = self.state(snap([pos(f"{BN}:AAAUSDT", "1000"), pos(f"{HL}:AAA", "-970")], pair_quotes("AAA")))
        a, b = f"{BN}:AAAUSDT", f"{HL}:AAA"
        paper.check_reduce_only(st.legs, {a: D(970)}, st.quotes)                  # net 30 -> 0
        paper.check_reduce_only(st.legs, {a: D(900), b: D(-873)}, st.quotes)      # net 30 -> 27
        self.assertRaises(paper.NoSafeDecision, paper.check_reduce_only, st.legs, {a: D(969)}, st.quotes)  # 30 -> -1
        self.assertRaises(paper.NoSafeDecision, paper.check_reduce_only, st.legs, {b: D(-900)}, st.quotes)  # 30 -> 100

    def test_reduce_only_with_an_unidentified_holding_must_leave_every_net_untouched(self):
        # ZZZ has no quote, so nobody can say which underlying it hedges
        held = pair_positions("AAA") + [pos(f"{BN}:CCCUSDT", "5"), pos(f"{HL}:ZZZ", "-5")]
        st = self.state(snap(held, pair_quotes("AAA") + [perp(f"{BN}:CCCUSDT", "u:ccc")]))
        a, b, c = f"{BN}:AAAUSDT", f"{HL}:AAA", f"{BN}:CCCUSDT"
        paper.check_reduce_only(st.legs, {a: D(900), b: D(-900)}, st.quotes)        # balanced: allowed
        for bad in ({c: D(4)}, {c: D(0)}, {a: D(900), b: D(-900), c: D(4)}):
            with self.subTest(bad=bad):
                with self.assertRaises(paper.NoSafeDecision) as caught:
                    paper.check_reduce_only(st.legs, bad, st.quotes)
                self.assertEqual(caught.exception.reason, "reduce_only_unknown_identity")
        with self.assertRaises(paper.NoSafeDecision) as caught:
            paper.check_reduce_only(st.legs, {f"{HL}:ZZZ": D(-4)}, st.quotes)       # the unpriced leg itself
        self.assertEqual(caught.exception.reason, "reduce_only_unpriced_leg")
        known = self.state(snap(held[:3], pair_quotes("AAA") + [perp(f"{BN}:CCCUSDT", "u:ccc")]))
        paper.check_reduce_only(known.legs, {c: D(4)}, known.quotes)                 # same cut once everything is identified

    def hedge_state(self, perp_price="100", extra_positions=(), extra_quotes=()):
        quotes = [spot(f"{BN}:spot:AAAUSDT", "u:aaa"), perp(f"{BN}:AAAUSDT", "u:aaa", perp_price, price_source="datahub")]
        held = [pos(f"{BN}:spot:AAAUSDT", "10", price_source="datahub"), pos(f"{BN}:AAAUSDT", "-10", price_source="datahub")]
        return self.state(snap(held + list(extra_positions), quotes + list(extra_quotes)))

    def test_require_hedge_validator(self):
        s, p = f"{BN}:spot:AAAUSDT", f"{BN}:AAAUSDT"
        st = self.hedge_state()
        check = lambda state, t: paper.check_require_hedge(state.legs, {k: D(v) for k, v in t.items()}, state.quotes)
        check(st, {s: "10", p: "-10"})
        check(st, {s: "4", p: "-4"})
        for bad, reason in (({}, "require_hedge_empty"),
                            ({s: "10"}, "require_hedge_missing_old_leg"),
                            ({s: "10", p: "-9.999999"}, "require_hedge_quantity_mismatch"),
                            ({s: "10", p: "0"}, "require_hedge_not_spot_against_perpetual"),
                            ({s: "0", p: "-10"}, "require_hedge_not_spot_against_perpetual"),
                            ({s: "-10", p: "10"}, "require_hedge_direction")):
            with self.subTest(bad=bad):
                with self.assertRaises(paper.NoSafeDecision) as caught:
                    check(st, bad)
                self.assertEqual(caught.exception.reason, reason)

    def test_require_hedge_price_band(self):
        s, p = f"{BN}:spot:AAAUSDT", f"{BN}:AAAUSDT"
        live = {s: D(10), p: D(-10)}
        for price in ("95", "105"):                                               # both edges are inside
            st = self.hedge_state(price)
            paper.check_require_hedge(st.legs, live, st.quotes)
        for price in ("94.99", "105.01", "105.4"):
            st = self.hedge_state(price)
            with self.subTest(price=price):
                with self.assertRaises(paper.NoSafeDecision) as caught:
                    paper.check_require_hedge(st.legs, live, st.quotes)           # non-zero remainder at 5.4% off
                self.assertEqual(caught.exception.reason, "require_hedge_price_band")
        # Explicit all-zero close at 5.4% off: an empty group has nothing to compare, so the
        # local construction passes. Whether the platform accepts it is NOT established here.
        st = self.hedge_state("105.4")
        paper.check_require_hedge(st.legs, {s: D(0), p: D(0)}, st.quotes)
        wire = paper.encode_targets(paper.Decision({s: D(0), p: D(0)}, require_hedge=True))
        self.assertEqual(json.loads(wire), {"require_hedge": True, "targets": [
            {"instrument": p, "quantity": "0"}, {"instrument": s, "quantity": "0"}]})

    def test_require_hedge_rejects_dual_perpetuals_and_proxies(self):
        s, p = f"{BN}:spot:AAAUSDT", f"{BN}:AAAUSDT"
        other = [perp(f"{HL}:AAA", "u:aaa"), perp(f"{BN}:BBBUSDT", "u:bbb"), perp(f"{HL}:BBB", "u:bbb")]
        st = self.hedge_state(extra_quotes=other)
        base = {s: D(10), p: D(-10)}
        with self.assertRaises(paper.NoSafeDecision) as caught:                   # a dual-perp group mixed in
            paper.check_require_hedge(st.legs, dict(base, **{f"{BN}:BBBUSDT": D(5), f"{HL}:BBB": D(-5)}), st.quotes)
        self.assertEqual(caught.exception.reason, "require_hedge_not_spot_against_perpetual")
        with self.assertRaises(paper.NoSafeDecision) as caught:                   # a long perp inside a hedge group
            paper.check_require_hedge(st.legs, {s: D(10), p: D(-15), f"{HL}:AAA": D(5)}, st.quotes)
        self.assertEqual(caught.exception.reason, "require_hedge_direction")
        paper.check_require_hedge(st.legs, {s: D(10), p: D(-6), f"{HL}:AAA": D(-4)}, st.quotes)   # two short perps
        ref = {"instrument": "ibkr:usequity:1", "venue": "ibkr", "underlying": "u:aaa", "price": "100",
               "fee_bps": "2", "slippage_bps": "1", "as_of_ms": NOW - 1000, "price_source": "proxy",
               "mapped_instrument": p}
        st = self.hedge_state(extra_quotes=[ref])
        with self.assertRaises(paper.NoSafeDecision) as caught:
            paper.check_require_hedge(st.legs, {s: D(10), p: D(-5), "ibkr:usequity:1": D(-5)}, st.quotes)
        self.assertEqual(caught.exception.reason, "require_hedge_proxy_or_unverified")

    def test_both_flags_check_the_whole_remaining_book(self):
        s, p = f"{BN}:spot:AAAUSDT", f"{BN}:AAAUSDT"
        st = self.hedge_state()
        paper.check_reduce_only(st.legs, {s: D(4), p: D(-4)}, st.quotes, with_hedge=True)
        wire = json.loads(paper.validate_and_encode(
            paper.Decision({s: D(4), p: D(-4)}, reduce_only=True, require_hedge=True), st))
        self.assertEqual((wire["require_hedge"], wire["reduce_only"]), (True, True))
        dual = pair_positions("BBB")
        st = self.hedge_state(extra_positions=dual, extra_quotes=pair_quotes("BBB"))
        paper.check_reduce_only(st.legs, {s: D(4), p: D(-4)}, st.quotes)           # fine on its own
        with self.assertRaises(paper.NoSafeDecision) as caught:                    # the kept dual-perp pair fails the hedge check
            paper.check_reduce_only(st.legs, {s: D(4), p: D(-4)}, st.quotes, with_hedge=True)
        self.assertEqual(caught.exception.reason, "require_hedge_not_spot_against_perpetual")
        body, targets = wire_targets(cli(snap(
            [pos(s, "10", price_source="datahub"), pos(p, "-10", price_source="datahub")] + dual,
            [spot(s, "u:aaa"), perp(p, "u:aaa", price_source="datahub")] + pair_quotes("BBB")))[1])
        self.assertEqual(len(targets), 4)                                          # mixed book: plain exact hold
        self.assertEqual(set(body), {"targets"})

    def four_pairs(self, equity):
        quotes, positions = [], []
        for name in ("AAA", "BBB", "CCC", "DDD"):
            quotes += pair_quotes(name)
            positions += pair_positions(name, "900")                               # 1.8% each, 7.2% gross
        return snap(positions, quotes, equity=equity)

    def gross_after(self, snapshot, targets):
        held = {p["instrument"]: D(p["quantity"]) for p in snapshot["account"]["positions"]}
        held.update({k: D(v) for k, v in targets.items()})
        return sum(abs(q) * 100 for q in held.values())

    def test_drawdown_tiers_drive_the_book(self):
        hold = self.four_pairs("9930000")                                          # 0.70%: nothing to do
        body, targets = wire_targets(cli(hold)[1])
        self.assertEqual((set(body), len(targets)), ({"targets"}, 8))
        body, targets = wire_targets(cli(self.four_pairs("9920000"))[1])           # 0.80%: a quarter off every pair
        self.assertIs(body.get("reduce_only"), True)
        self.assertEqual(sorted(targets.values()), ["-675"] * 4 + ["675"] * 4)
        for equity, cap in (("9870000", "0.05"),):                                 # 1.30%: down to 5% gross
            with self.subTest(equity=equity):
                snapshot = self.four_pairs(equity)
                body, targets = wire_targets(cli(snapshot)[1])
                self.assertIs(body.get("reduce_only"), True)
                self.assertEqual(len(targets), 8)
                for name in ("AAA", "BBB", "CCC", "DDD"):
                    long_q, short_q = D(targets[f"{BN}:{name}USDT"]), D(targets[f"{HL}:{name}"])
                    self.assertEqual(long_q, -short_q)
                    self.assertTrue(0 < long_q < 675)                              # more than the quarter alone
                gross = self.gross_after(snapshot, targets)
                self.assertLessEqual(gross, D(cap) * (D(equity) - 1000))          # under the cap on a lower-bound E'
                self.assertGreater(gross, D(cap) * D(equity) * D("0.99"))         # and not cut further than asked
        body, targets = wire_targets(cli(self.four_pairs("9825000"))[1])          # 1.75%: flatten explicitly
        self.assertIs(body.get("reduce_only"), True)
        self.assertEqual(sorted(targets.values()), ["0"] * 8)
        body, targets = wire_targets(cli(self.four_pairs("9600000"))[1])          # past the line: still a legal flatten
        self.assertEqual(sorted(targets.values()), ["0"] * 8)

    def test_reaching_075_percent_cuts_even_a_small_pair(self):
        small = pair_positions("AAA", "10")                                       # 2,000 USD gross, far under every cap
        body, targets = wire_targets(cli(snap(small, pair_quotes("AAA"), equity="9925000"))[1])    # exactly 0.75%
        self.assertEqual((body.get("reduce_only"), targets), (True, {f"{BN}:AAAUSDT": "7.5", f"{HL}:AAA": "-7.5"}))
        body, targets = wire_targets(cli(snap(small, pair_quotes("AAA"), equity="9925000.01"))[1])  # one cent above
        self.assertEqual((set(body), targets), ({"targets"}, {f"{BN}:AAAUSDT": "10", f"{HL}:AAA": "-10"}))
        body, targets = wire_targets(cli(snap(small, pair_quotes("AAA"), equity="9880000"))[1])    # 1.20%: same quarter
        self.assertEqual(targets, {f"{BN}:AAAUSDT": "7.5", f"{HL}:AAA": "-7.5"})
        body, targets = wire_targets(cli(snap(small, pair_quotes("AAA"), equity="9870000"))[1])    # 1.30%: no less than before
        self.assertEqual(targets, {f"{BN}:AAAUSDT": "7.5", f"{HL}:AAA": "-7.5"})

    def test_unaffordable_reduction_falls_back_to_an_exact_hold(self):
        quotes = pair_quotes("AAA")
        del quotes[0]["fee_bps"]                                                   # cost cannot be computed
        snapshot = snap(pair_positions("AAA"), quotes, equity="9820000")
        body, targets = wire_targets(cli(snapshot)[1])
        self.assertEqual((set(body), targets), ({"targets"}, {f"{BN}:AAAUSDT": "1000", f"{HL}:AAA": "-1000"}))
        self.refused(dict(snapshot, reduce_only_required=True), "no_legal_reduction")

    def test_reduction_without_impact_field_uses_the_documented_maximum(self):
        snapshot = snap(pair_positions("AAA"), pair_quotes("AAA", k=None), equity="9820000")
        body, targets = wire_targets(cli(snapshot)[1])                             # 100k * 2000 = 200 bp, within the slice cap
        self.assertEqual((body.get("reduce_only"), sorted(targets.values())), (True, ["0", "0"]))

    def test_three_leg_group_that_cannot_stay_neutral_is_closed_whole(self):
        # +3 / -2 / -1 millionths: no 10% cut survives six-decimal truncation with a zero net,
        # so the whole group is closed rather than left with a residual direction
        held = [pos(f"{BN}:AAAUSDT", "0.000003"), pos(f"{HL}:AAA", "-0.000002"),
                pos(f"{HL}:xyz:AAA", "-0.000001", price_source="datahub")]
        quotes = pair_quotes("AAA") + [perp(f"{HL}:xyz:AAA", "u:aaa", price_source="datahub")]
        body, targets = wire_targets(cli(snap(held, quotes, reduce_only_required=True))[1])
        self.assertIs(body.get("reduce_only"), True)
        self.assertEqual(sum(D(v) for v in targets.values()), 0)
        self.assertEqual(sorted(targets.values()), ["0", "0", "0"])


# =======================================================================================
# Group 5: funding prediction validity, Engine D arithmetic, determinism
# =======================================================================================
HOUR = 3600_000


class Group5Engine(Core):
    def pred(self, venue_key, **over):
        raw = perp(venue_key, "u:aaa")
        raw.update({"funding_rate_predicted": "0.0001", "funding_predicted_ms": raw["as_of_ms"],
                    "next_funding_ms": (NOW // HOUR + 1) * HOUR})
        raw.update(over)
        st = self.state(snap((), [raw]))
        return paper.predicted_funding(st.quotes.get(venue_key), NOW)

    def test_prediction_is_used_only_when_timestamps_line_up(self):
        for key in (f"{BN}:AAAUSDT", f"{HL}:AAA"):
            with self.subTest(key=key):
                self.assertEqual(self.pred(key), D("0.0001"))
                self.assertEqual(self.pred(key, funding_rate_predicted="-0.0003"), D("-0.0003"))
                self.assertIsNone(self.pred(key, funding_predicted_ms=NOW - 1001))        # not the quote's time
                self.assertIsNone(self.pred(key, funding_predicted_ms=NOW - 999))
                self.assertIsNone(self.pred(key, next_funding_ms=NOW))                    # settlement not in the future
                self.assertIsNone(self.pred(key, next_funding_ms=(NOW // HOUR) * HOUR))   # settlement before the quote
                self.assertIsNone(self.pred(key, next_funding_ms=(NOW // HOUR + 1) * HOUR + 1))
                self.assertIsNone(self.pred(key, funding_rate_predicted="NaN"))
                self.assertIsNone(self.pred(key, funding_rate_predicted=0.0001))
                self.assertIsNone(self.pred(key, funding_rate_predicted=True))
        raw = perp(f"{BN}:AAAUSDT", "u:aaa")
        st = self.state(snap((), [raw]))
        self.assertIsNone(paper.predicted_funding(st.quotes[f"{BN}:AAAUSDT"], NOW))       # absent is unknown, not zero
        self.assertIsNone(paper.capabilities(st)["funding_prediction"][f"{BN}:AAAUSDT"])

    def test_venue_settlement_rules(self):
        later = (NOW // HOUR + 8) * HOUR
        self.assertEqual(self.pred(f"{BN}:AAAUSDT", next_funding_ms=later), D("0.0001"))        # any hour within 24 h
        self.assertIsNone(self.pred(f"{BN}:AAAUSDT", next_funding_ms=(NOW // HOUR + 25) * HOUR))
        self.assertIsNone(self.pred(f"{HL}:AAA", next_funding_ms=later))                        # HL: next hour only
        spot_raw = spot(f"{BN}:spot:AAAUSDT", "u:aaa")
        spot_raw.update({"funding_rate_predicted": "0.0001", "funding_predicted_ms": spot_raw["as_of_ms"]})
        st = self.state(snap((), [spot_raw]))
        self.assertIsNone(paper.predicted_funding(st.quotes.get(f"{BN}:spot:AAAUSDT"), NOW))

    def test_prediction_for_a_settlement_that_has_just_passed_is_unknown(self):
        hour = (NOW // HOUR + 1) * HOUR
        now, stamp = hour + 200, hour - 500                                         # quoted before the hour, read after it
        for key in (f"{BN}:AAAUSDT", f"{HL}:AAA"):
            for nxt, expected in ((hour, None), (hour + HOUR, D("0.0001") if key.startswith(BN) else None)):
                raw = perp(key, "u:aaa")
                raw.update({"as_of_ms": stamp, "funding_rate_predicted": "0.0001", "funding_predicted_ms": stamp,
                            "next_funding_ms": nxt})
                snapshot = snap((), [raw])
                snapshot["now_ms"] = now
                st = self.state(snapshot)
                with self.subTest(key=key, nxt=nxt - hour):
                    self.assertEqual(paper.predicted_funding(st.quotes[key], now), expected)

    def test_engine_d_label_and_edge(self):
        self.assertEqual(paper.engine_d_label(D(42), D(0)), D(42))       # 14 days, 42 bp net, basis unchanged
        self.assertEqual(paper.engine_d_label(D(42), D(-10)), D(32))     # a mark-to-market loss counts
        self.assertEqual(paper.engine_d_label(D(42), D(10)), D(42))      # a gain does not
        self.assertEqual(paper.net_edge_bp(D(42), D(31)), D(11))
        self.assertEqual(paper.incremental_hold_edge_bp(D(12), D(31)), D(12))   # entry cost is sunk

    def evidence(self, lower="42", cost="31", engine="D", name="AAA"):
        return paper.FrozenEvidence([paper.EvidenceRow(engine, f"{BN}:{name}USDT", f"{HL}:{name}", D(lower), D(cost))])

    def test_candidate_needs_evidence_and_more_than_5bp(self):
        st = self.state(snap((), pair_quotes("AAA")))
        for engine in ("A", "B", "C", "D", "E", "Z"):
            self.assertIs(paper.candidate(engine, st, None), paper.UNAVAILABLE)
            self.assertIs(paper.candidate(engine, st, paper.PRODUCTION_EVIDENCE), paper.UNAVAILABLE)
        self.assertIsNone(paper.PRODUCTION_EVIDENCE)
        pick = paper.candidate("D", st, self.evidence())
        self.assertEqual((pick.engine, pick.long_id, pick.short_id, pick.edge_bp), ("D", f"{BN}:AAAUSDT", f"{HL}:AAA", D(11)))
        self.assertIs(paper.candidate("D", st, self.evidence(lower="36")), paper.UNAVAILABLE)     # edge exactly 5
        self.assertEqual(paper.candidate("D", st, self.evidence(lower="36.01")).edge_bp, D("5.01"))
        self.assertIs(paper.candidate("E", st, self.evidence(engine="E")), paper.UNAVAILABLE)     # E is disabled
        self.assertIs(paper.candidate("A", st, self.evidence()), paper.UNAVAILABLE)               # no row for A

    def test_evidence_cannot_be_claimed_by_anything_but_the_type(self):
        st = self.state(snap((), pair_quotes("AAA")))
        row = {"engine": "D", "long_id": f"{BN}:AAAUSDT", "short_id": f"{HL}:AAA", "lower_bp": "42",
               "stress_round_trip_bp": "31", "verified": True}
        for fake in (row, [row], {"rows": [row], "verified": True}, "verified", True):
            self.assertIs(paper.candidate("D", st, fake), paper.UNAVAILABLE)
            self.assertEqual(paper.plan(st, fake).targets, {})
        self.assertRaises(TypeError, paper.FrozenEvidence, [row])
        self.assertRaises(TypeError, paper.EvidenceRow, "D", "a", "b", 42, 31)
        self.assertRaises(ValueError, paper.EvidenceRow, "D", "a", "b", D("NaN"), D(31))
        # keys in the snapshot that look like evidence or thresholds change nothing on real stdin
        loud = snap((), pair_quotes("AAA"), frozen_evidence=[row], evidence={"rows": [row]}, verified=True,
                    min_edge_bp="0", allow_adds=True, engine="D")
        self.assertEqual(cli(loud), (0, b'{"targets": []}\n', b""))

    def test_predicted_funding_is_never_added_to_the_edge(self):
        quotes = pair_quotes("AAA")
        for q in quotes:
            q.update({"funding_rate_predicted": "0.05", "funding_predicted_ms": q["as_of_ms"],
                      "next_funding_ms": (NOW // HOUR + 1) * HOUR})
        st = self.state(snap((), quotes))
        self.assertEqual(paper.predicted_funding(st.quotes[f"{HL}:AAA"], NOW), D("0.05"))
        self.assertEqual(paper.candidate("D", st, self.evidence()).edge_bp, D(11))
        self.assertIs(paper.candidate("D", st, self.evidence(lower="36")), paper.UNAVAILABLE)

    def test_entry_filters(self):
        ev = self.evidence()
        fine = lambda quotes: paper.candidate("D", self.state(snap((), quotes)), ev) is not paper.UNAVAILABLE
        self.assertTrue(fine(pair_quotes("AAA", age=15_000)))
        self.assertFalse(fine(pair_quotes("AAA", age=15_001)))                      # older than 15 s
        a, b = pair_quotes("AAA")
        b["as_of_ms"] = a["as_of_ms"] - 3000
        self.assertTrue(fine([a, b]))
        b["as_of_ms"] = a["as_of_ms"] - 3001
        self.assertFalse(fine([a, b]))                                              # legs more than 3 s apart
        self.assertFalse(fine(pair_quotes("AAA", k=None)))
        self.assertFalse(fine(pair_quotes("AAA", close_only=True)))
        a, b = pair_quotes("AAA")
        b["underlying"] = "u:AAA"                                                   # not byte-identical
        self.assertFalse(fine([a, b]))
        self.assertFalse(fine([a]))
        proxy = dict(pair_quotes("AAA")[1], mapped_instrument=f"{BN}:AAAUSDT", price_source="proxy")
        self.assertFalse(fine([pair_quotes("AAA")[0], proxy]))                      # a mapped quote is not direct

    def test_injected_entry_is_sized_inside_every_cap_and_keeps_old_legs(self):
        old = pair_positions("BBB", "500") + pair_positions("CCC", "7")
        quotes = pair_quotes("AAA", k="10") + pair_quotes("BBB") + pair_quotes("CCC")
        st = self.state(snap(old, quotes))
        decision = paper.plan(st, self.evidence())
        a, b = f"{BN}:AAAUSDT", f"{HL}:AAA"
        self.assertEqual((decision.targets[a], decision.targets[b]), (D(980), D(-980)))   # 1% of E, 2% margin
        for key, qty in st.held().items():
            self.assertEqual(decision.targets[key], qty)                                   # old legs untouched
        self.assertEqual(len(decision.targets), 6)
        self.assertFalse(decision.reduce_only or decision.require_hedge)
        risk = paper.book_risk(st.held(), decision.targets, st.quotes, st.equity, st.now)
        self.assertEqual(risk.violations, [])
        self.assertTrue(paper.stress(st.held(), decision.targets, st.quotes, st.equity, st.peak).ok)
        wire = json.loads(paper.validate_and_encode(decision, st, allow_adds=True))
        self.assertEqual(len(wire["targets"]), 6)
        with self.assertRaises(paper.NoSafeDecision) as caught:                            # the production gate
            paper.validate_and_encode(decision, st)
        self.assertEqual(caught.exception.reason, "add_not_allowed")

    def test_injected_entry_is_refused_when_risk_inputs_are_missing(self):
        ev = self.evidence()
        quotes = pair_quotes("AAA", k="10")
        blocked = [snap((), quotes, peak=None),                         # no peak
                   snap((), quotes, equity="9925000"),                  # 0.75% drawdown: no adds
                   snap((), quotes, equity="10000001"),                 # H < E: peak not usable
                   snap(pair_positions("AAA", "5"), quotes),            # underlying already held
                   snap([pos(f"{HL}:ZZZ", "1")], quotes)]               # an unpriced holding
        for snapshot in blocked:
            st = self.state(snapshot)
            with self.subTest(equity=snapshot["account"]["equity"], peak=snapshot["account"].get("peak")):
                try:
                    decision = paper.plan(st, ev)
                except paper.NoSafeDecision:
                    continue
                held = st.held()
                self.assertTrue(all(not paper._is_add(held.get(k, D(0)), q) for k, q in decision.targets.items()))
        st = self.state(snap((), pair_quotes("AAA", k="10"), reduce_only_required=True))
        self.assertRaises(paper.NoSafeDecision, paper.plan, st, ev)
        costly = self.evidence(lower="42", cost="20")                   # frozen stress cost below today's real cost
        self.assertEqual(paper.plan(self.state(snap((), quotes)), costly).targets, {})

    def test_engine_priority(self):
        rows = [paper.EvidenceRow("A", f"{BN}:BBBUSDT", f"{HL}:BBB", D(90), D(31)),
                paper.EvidenceRow("D", f"{BN}:AAAUSDT", f"{HL}:AAA", D(42), D(31))]
        st = self.state(snap((), pair_quotes("AAA", k="10") + pair_quotes("BBB", k="10")))
        decision = paper.plan(st, paper.FrozenEvidence(rows))
        self.assertEqual(set(decision.targets), {f"{BN}:AAAUSDT", f"{HL}:AAA"})     # D first, despite A's larger edge
        self.assertEqual(paper.ENGINE_PRIORITY[0], "D")
        self.assertIn("E", paper.DISABLED_ENGINES)

    def test_same_snapshot_and_permuted_input_give_identical_bytes(self):
        held = pair_positions("AAA") + pair_positions("BBB") + [pos(f"{BN}:CCCUSDT", "-7")]
        quotes = pair_quotes("AAA") + pair_quotes("BBB") + [perp(f"{BN}:CCCUSDT", "u:ccc")] + pair_quotes("DDD")
        for equity in ("10000000", "9870000"):
            base = snap(held, quotes, equity=equity)
            first = cli(base)
            self.assertEqual(first[0], 0)
            self.assertEqual(cli(base), first)
            flipped = snap(list(reversed(held)), list(reversed(quotes)), equity=equity)
            flipped["quotes"] = [dict(reversed(list(q.items()))) for q in flipped["quotes"]]
            self.assertEqual(cli(dict(reversed(list(flipped.items())))), first)
        st1 = self.state(snap(held, quotes + pair_quotes("EEE", k="10")))
        st2 = self.state(snap(list(reversed(held)), list(reversed(quotes + pair_quotes("EEE", k="10")))))
        ev = self.evidence(name="EEE")
        self.assertEqual(paper.plan(st1, ev).targets, paper.plan(st2, ev).targets)


# =======================================================================================
# Group 6: output limits, ID fidelity, malformed input, isolation, clean streams
# =======================================================================================
class Group6Protocol(Core):
    def test_3100_targets_pass_and_3101_fail(self):
        make = lambda n: paper.Decision({f"{BN}:A{i}USDT": D(1) for i in range(n)})
        self.assertEqual(len(json.loads(paper.encode_targets(make(3100)))["targets"]), 3100)
        with self.assertRaises(paper.OutputError) as caught:
            paper.encode_targets(make(3101))
        self.assertEqual(caught.exception.reason, "too_many_targets")

    def big_book(self, n):
        ids = [f"{BN}:A{i}USDT" for i in range(n)]
        return snap([pos(k, "0.001") for k in ids], [perp(k, f"u:a{i}") for i, k in enumerate(ids)])

    def test_3100_holdings_end_to_end(self):
        rc, out, err = cli(self.big_book(3100))
        self.assertEqual((rc, err), (0, b""))
        self.assertEqual(len(json.loads(out)["targets"]), 3100)
        self.assertLessEqual(len(out), paper.MAX_OUTPUT_BYTES)
        self.refused(self.big_book(3101), "too_many_targets")                      # never a truncated list

    def padded(self, total_bytes):
        probe = len(paper.encode_targets(paper.Decision({"x": D(1)})))
        return paper.Decision({"x" * (1 + total_bytes - probe): D(1)})

    def test_byte_limit_counts_the_newline(self):
        exact = paper.encode_targets(self.padded(1_048_576))
        self.assertEqual((len(exact), exact[-1:]), (1_048_576, b"\n"))
        with self.assertRaises(paper.OutputError) as caught:
            paper.encode_targets(self.padded(1_048_577))
        self.assertEqual(caught.exception.reason, "output_too_large")
        multibyte = paper.Decision({"\u5e01" * 200_000: D(1)})                     # non-ASCII goes out escaped
        self.assertRaises(paper.OutputError, paper.encode_targets, multibyte)

    def test_ids_survive_byte_for_byte(self):
        ids = [f"{BN}:~E5~B8~81USDT", f'{HL}:xyz:A"B', f"{HL}:xyz:A\\B", f"{HL}:xyz:A:B", f"{HL}:xyz:A&B=C+D",
               f"{BN}:spot:~E5~B8~81USDT"]
        under = ["u:x0", "u:x0", "u:x1", "u:x1", "u:x2", "u:x2"]                   # three neutral pairs
        sizes = ["1", "-1", "1", "-1", "-2", "2"]
        quotes = [perp(k, u, price_source="datahub") for k, u in zip(ids[:5], under)]
        quotes.append(spot(ids[5], "u:x2"))
        held = [pos(k, q, price_source="datahub") for k, q in zip(ids, sizes)]
        rc, out, err = cli(snap(held, quotes))
        self.assertEqual((rc, err), (0, b""))
        body, targets = wire_targets(out)
        self.assertEqual((set(body), targets), ({"targets"}, dict(zip(ids, sizes))))
        self.assertIn(b'A\\"B', out)
        self.assertIn(b"A\\\\B", out)
        self.assertIn(b"~E5~B8~81", out)                                           # never decoded or re-escaped
        st = self.state(snap(held, quotes))
        self.assertTrue(all(leg.ok for leg in st.legs), [leg.why for leg in st.legs])

    def test_quantities_are_plain_decimal_strings(self):
        held = [pos(f"{BN}:AAAUSDT", "1E+3"), pos(f"{HL}:AAA", "-1000.000"),
                pos(f"{BN}:CCCUSDT", "+0.5e1"), pos(f"{HL}:CCC", "-5.0")]
        quotes = pair_quotes("AAA") + pair_quotes("CCC")
        _, targets = wire_targets(cli(snap(held, quotes))[1])
        self.assertEqual(targets, {f"{BN}:AAAUSDT": "1000", f"{HL}:AAA": "-1000.000",
                                   f"{BN}:CCCUSDT": "5", f"{HL}:CCC": "-5.0"})
        self.assertEqual(paper.format_quantity(D("-0")), "0")
        with self.assertRaises(paper.OutputError):
            paper.encode_targets(paper.Decision({"x": D("1e18")}))
        with self.assertRaises(paper.OutputError):
            paper.encode_targets(paper.Decision({"x": D("0.0000000000000000001")}))

    def test_malformed_input_leaves_stdout_empty(self):
        good = snap(pair_positions("AAA"), pair_quotes("AAA"))
        text = json.dumps(good)
        cases = {
            "empty": b"", "whitespace": b"  \n", "truncated": text[:-1].encode(), "trailing": (text + "{}").encode(),
            "array root": b"[]", "string root": b'"x"', "bom": b"\xef\xbb\xbf" + text.encode(),
            "not utf8": text.encode().replace(b"fixture", b"\xff\xfe"),
            "nan": text.replace('"10000000"', "NaN", 1).encode(),
            "infinity": text.replace('"10000000"', "Infinity", 1).encode(),
            "minus infinity": text.replace('"10000000"', "-Infinity", 1).encode(),
            "overflowing float": text.replace('"10000000"', "1e999999999999999999999", 1).encode(),
            "duplicate key": text.replace('"version": 1', '"version": 1, "version": 1').encode(),
            "duplicate nested key": text.replace('"quantity": "1000"', '"quantity": "1000", "quantity": "1"', 1).encode(),
            "deep nesting": b"[" * 100_000,
        }
        for name, payload in cases.items():
            with self.subTest(case=name):
                self.refused(payload)

    def test_invalid_fields_leave_stdout_empty(self):
        def broken(mutate):
            snapshot = snap(pair_positions("AAA"), pair_quotes("AAA"))
            mutate(snapshot)
            return snapshot
        acct = lambda field, value: (lambda s: s["account"].__setitem__(field, value))
        qty = lambda value: (lambda s: s["account"]["positions"][0].__setitem__("quantity", value))
        cases = {
            "version 2": lambda s: s.__setitem__("version", 2),
            "version bool": lambda s: s.__setitem__("version", True),
            "version float": lambda s: s.__setitem__("version", 1.0),
            "version string": lambda s: s.__setitem__("version", "1"),
            "now bool": lambda s: s.__setitem__("now_ms", True),
            "now float": lambda s: s.__setitem__("now_ms", float(NOW)),
            "now zero": lambda s: s.__setitem__("now_ms", 0),
            "equity bool": acct("equity", True), "equity zero": acct("equity", "0"),
            "equity negative": acct("equity", "-5"), "equity text": acct("equity", "1_000"),
            "equity nan string": acct("equity", "NaN"), "equity missing": lambda s: s["account"].pop("equity"),
            "equity huge": acct("equity", "1e18"), "positions not list": acct("positions", {}),
            "quantity number": qty(1000), "quantity bool": qty(True), "quantity zero": qty("0"),
            "quantity inf": qty("Infinity"), "quantity nan": qty("NaN"), "quantity spaces": qty(" 1"),
            "quantity underscore": qty("1_000"), "quantity fullwidth": qty("\uff11"), "quantity empty": qty(""),
            "quantity hex": qty("0x10"), "quantity 19 decimals": qty("0.0000000000000000001"),
            "quantity null": qty(None),
            "duplicate position": lambda s: s["account"]["positions"].append(dict(s["account"]["positions"][0])),
            "duplicate quote": lambda s: s["quotes"].append(dict(s["quotes"][0])),
            "quote without id": lambda s: s["quotes"][0].pop("instrument"),
            "quote id empty": lambda s: s["quotes"][0].__setitem__("instrument", ""),
            "quote not object": lambda s: s["quotes"].append("x"),
            "position not object": lambda s: s["account"]["positions"].append(7),
            "account missing": lambda s: s.pop("account"),
            "quotes missing": lambda s: s.pop("quotes"),
        }
        for name, mutate in cases.items():
            with self.subTest(case=name):
                self.refused(broken(mutate), "invalid_input")

    def test_bad_quote_fields_degrade_the_quote_not_the_run(self):
        # a holding whose own quote is unusable has no price: the pair cannot be touched
        for field, value in (("price", "0"), ("price", "-1"), ("price", True), ("price", 100), ("price", "NaN"),
                             ("as_of_ms", True), ("as_of_ms", str(NOW - 1000)), ("as_of_ms", float(NOW - 1000)),
                             ("close_only", "false"), ("close_only", 0), ("venue", "okx"), ("underlying", ""),
                             ("underlying", 5), ("market", "spot"), ("mapped_instrument", f"{HL}:AAA")):
            quotes = pair_quotes("AAA")
            quotes[0][field] = value
            with self.subTest(field=field, value=value):
                self.refused(snap(pair_positions("AAA"), quotes), "no_legal_reduction")
                self.assertEqual(cli(snap((), quotes)), (0, b'{"targets": []}\n', b""))

    def test_stderr_carries_codes_only(self):
        marker = "<synthetic-account-id>"
        snapshot = snap([pos(f"{HL}:ZZZ", "3")], pair_quotes("AAA"))
        snapshot["account"]["id"] = snapshot["account"]["user_id"] = marker
        rc, out, err = cli(snapshot)
        self.assertEqual((rc, out), (2, b""))
        self.assertEqual(err.splitlines(), [b"paper: no_safe_decision: no_legal_reduction"])   # one line, LF or CRLF
        for payload in (snapshot, json.dumps(snapshot)[:-1].encode(), b"\xff" + marker.encode()):
            rc, out, err = cli(payload)
            self.assertNotEqual(rc, 0)
            self.assertEqual(out, b"")
            self.assertEqual(len(err.splitlines()), 1)
            self.assertTrue(err.startswith(b"paper: "))
            self.assertNotIn(marker.encode(), err)
            self.assertNotIn(b"ZZZ", err)
            self.assertNotIn(b"Traceback", err)

    def test_isolated_start_ignores_the_environment(self):
        with tempfile.TemporaryDirectory() as hostile:
            for name in ("json.py", "re.py", "decimal.py", "sitecustomize.py", "usercustomize.py"):
                Path(hostile, name).write_text("raise SystemExit('hijacked')\n", encoding="utf-8")
            env = dict(os.environ, PYTHONPATH=hostile, PYTHONSTARTUP=str(Path(hostile, "json.py")),
                       PYTHONDONTWRITEBYTECODE="", PYTHONHOME="")
            env.pop("PYTHONHOME")
            rc, out, err = cli((ROOT / "input.json").read_bytes(), cwd=hostile, env=env)
            self.assertEqual((rc, out, err), (0, b'{"targets": []}\n', b""))
            self.assertEqual(sorted(p.name for p in Path(hostile).iterdir()),
                             ["decimal.py", "json.py", "re.py", "sitecustomize.py", "usercustomize.py"])

    def test_runs_from_a_read_only_copy_and_writes_nothing(self):
        with tempfile.TemporaryDirectory() as box:
            app = Path(box, "app")
            app.mkdir()
            target = app / "paper.py"
            target.write_bytes(PAPER.read_bytes())
            os.chmod(target, 0o444)
            os.chmod(app, 0o555)
            try:
                done = subprocess.run([sys.executable, "-IB", str(target)], input=(ROOT / "input.json").read_bytes(),
                                      capture_output=True, cwd=str(app), timeout=60)
                self.assertEqual((done.returncode, done.stdout, done.stderr), (0, b'{"targets": []}\n', b""))
                self.assertEqual([p.name for p in app.iterdir()], ["paper.py"])
            finally:
                os.chmod(app, 0o755)
                os.chmod(target, 0o644)

    def test_stdout_is_one_json_line_and_stderr_is_silent(self):
        held = pair_positions("AAA") + [pos(f"{BN}:CCCUSDT", "-7")]
        quotes = pair_quotes("AAA") + [perp(f"{BN}:CCCUSDT", "u:ccc")]
        for snapshot in (snap((), quotes), snap(held, quotes), snap(held, quotes, equity="9820000"),
                         snap(held, quotes, reduce_only_required=True)):
            rc, out, err = cli(snapshot)
            self.assertEqual((rc, err), (0, b""))
            self.assertEqual(out.count(b"\n"), 1)
            self.assertTrue(out.endswith(b"\n"))
            body = json.loads(out)
            self.assertLessEqual(set(body), {"targets", "reduce_only", "require_hedge"})
            for row in body["targets"]:
                self.assertEqual(set(row), {"instrument", "quantity"})
                self.assertIsInstance(row["quantity"], str)
            self.assertNotIn(b"fixture", out)

    def test_only_standard_library_and_no_io_modules(self):
        source = PAPER.read_text(encoding="utf-8")
        imported = set()
        for line in source.splitlines():
            if line.startswith("import "):
                imported.add(line.split()[1])
            elif line.startswith("from "):
                imported.add(line.split()[1])
        self.assertEqual(imported, {"json", "re", "sys", "decimal"})
        for word in ("open(", "print(", "socket", "urllib", "subprocess", "os.environ", "time.", "random", "pathlib"):
            self.assertNotIn(word, source)

    def test_calls_leave_no_state_behind(self):
        def module_state():
            return {k: repr(v) for k, v in vars(paper).items()
                    if not k.startswith("__") and not callable(v) and not isinstance(v, type(sys))}
        before = module_state()
        held = pair_positions("AAA")
        first = paper.decide(snap(held, pair_quotes("AAA"), equity="9870000"))
        for _ in range(3):
            paper.decide(snap((), pair_quotes("BBB")))
            self.assertEqual(paper.decide(snap(held, pair_quotes("AAA"), equity="9870000")), first)
        self.assertEqual(module_state(), before)

    def test_simulated_hourly_slot_is_consumed_by_a_hold(self):
        # Test-only clock. paper.py keeps no timer: an unchanged hold still uses the hour, so
        # nothing in the risk model may assume the next call can act.
        class Slot:
            last = None

            def submit(self, now_ms):
                if self.last is not None and now_ms - self.last < HOUR:
                    return False
                self.last = now_ms
                return True
        slot, snapshot = Slot(), snap(pair_positions("AAA"), pair_quotes("AAA"))
        accepted = []
        for minute in (0, 30, 59, 60, 61, 120):
            shifted = copy.deepcopy(snapshot)
            shifted["now_ms"] += minute * 60_000
            for q in shifted["quotes"]:
                q["as_of_ms"] += minute * 60_000
            self.assertEqual(paper.decide(shifted), paper.decide(snapshot))        # same decision at every minute
            accepted.append(slot.submit(shifted["now_ms"]))
        self.assertEqual(accepted, [True, False, False, True, False, True])
        joint = dict(paper.default_paths())["fill+joint"]
        self.assertIn("miss2", joint)
        self.assertEqual(paper.STRESS_MISSED_EXITS, 2)
        self.assertLess(joint.index("miss2"), joint.index("exit"))

    def test_cold_start_is_far_inside_the_ten_second_limit(self):
        payload = (ROOT / "input.json").read_bytes()
        cli(payload)
        samples = []
        for _ in range(5):
            started = time.perf_counter()
            rc, out, _ = cli(payload)
            samples.append(time.perf_counter() - started)
            self.assertEqual((rc, out), (0, b'{"targets": []}\n'))
        self.assertLess(max(samples), 5.0)

    def test_capabilities_follow_the_input_not_a_version(self):
        quotes = pair_quotes("AAA")
        marks = {f"{BN}:AAAUSDT": [{"as_of_ms": NOW - 3600_000, "observed_ms": NOW - 3599_000, "price": "99"},
                                   {"as_of_ms": NOW + 5, "observed_ms": NOW + 9, "price": "101"}],
                 f"{HL}:AAA": [{"as_of_ms": NOW + 5, "observed_ms": NOW + 9, "price": "101"}]}
        caps = paper.capabilities(self.state(snap((), quotes, recent_marks=marks, reduce_only_required=False)))
        self.assertEqual((caps["peak"], caps["recent_marks"], caps["reduce_only_required"]), (True, True, False))
        self.assertEqual(caps["mark_quality"], {f"{BN}:AAAUSDT": "history", f"{HL}:AAA": "current_only"})
        bare = paper.capabilities(self.state(snap((), pair_quotes("AAA", k=None), peak=None)))
        self.assertEqual((bare["peak"], bare["recent_marks"]), (False, False))
        self.assertEqual(set(bare["impact"].values()), {False})
        self.assertEqual(cli(snap((), quotes, recent_marks="garbage")), (0, b'{"targets": []}\n', b""))


# =======================================================================================
# Round 2: whole-book fee survival, hour boundary
# =======================================================================================
class Round2FeeSurvival(Core):
    NAMES = ("AAA", "BBB", "CCC", "DDD", "EEE")
    PEAK = D("10000000")

    def thin_book(self, equity, **top):
        """Five neutral pairs of 95,000 USD a leg whose liquidity has collapsed: k = 2000, close only."""
        quotes, positions = [], []
        for name in self.NAMES:
            quotes += pair_quotes(name, s="3", k="2000", close_only=True, volume_24h_usd="500000")
            positions += pair_positions(name, "950")
        return snap(positions, quotes, equity=equity, **top)

    def exit_cost(self, share):
        """Cost of cutting every pair by this share, from first principles (no call into paper.py)."""
        n = D(95000) * D(share)
        off = (3 + 2000 * n / 1000000) / D(10000)
        long_leg = n * off + n * (1 - off) * D("0.0005")        # sells: fee on the lower fill
        short_leg = n * off + n * (1 + off) * D("0.00045")      # buys back: fee on the higher fill
        return 5 * (long_leg + short_leg)

    def kept(self, snapshot):
        rc, out, err = cli(snapshot)
        self.assertEqual((rc, err), (0, b""))
        body, targets = wire_targets(out)
        self.assertEqual({k: v for k, v in body.items() if k != "targets"}, {"reduce_only": True})
        self.assertEqual(len(targets), 10)
        sizes = set()
        for name in self.NAMES:
            long_q, short_q = D(targets[f"{BN}:{name}USDT"]), D(targets[f"{HL}:{name}"])
            self.assertEqual(long_q, -short_q)                   # pairs stay neutral
            sizes.add(long_q)
        self.assertEqual(len(sizes), 1)                          # and are sliced together
        return sizes.pop()

    def test_fixture_matches_the_audited_numbers(self):
        self.assertEqual(self.exit_cost("1"), D("18785.791625"))
        self.assertEqual(self.exit_cost("0.5"), D("4880.508625"))
        self.assertEqual(self.exit_cost("0.25"), D("1312.157515625"))
        st = self.state(self.thin_book("9710000"))
        flat = {key: D(0) for key in st.held()}
        self.assertEqual(paper.evaluate_reduction(st, flat).cost, D("18785.791625"))

    def test_gap_of_10000_is_not_spent_on_a_full_close(self):
        equity = D("9710000")
        self.assertLess(paper.buffer(equity, self.PEAK), 0)       # already inside the 97.75% zone: still de-risks
        keep = self.kept(self.thin_book("9710000"))
        self.assertEqual(keep, D(285))                            # 70% off: the largest slice the gap can pay for
        self.assertGreaterEqual(100 * (equity - self.exit_cost("0.7")), 97 * self.PEAK)
        self.assertLess(100 * (equity - self.exit_cost("0.75")), 97 * self.PEAK)
        self.assertLess(100 * (equity - self.exit_cost("1")), 97 * self.PEAK)

    def test_gap_of_5000_is_not_spent_on_a_full_close(self):
        equity = D("9705000")
        keep = self.kept(self.thin_book("9705000"))
        self.assertEqual(keep, D(475))                            # half off
        self.assertGreaterEqual(100 * (equity - self.exit_cost("0.5")), 97 * self.PEAK)
        self.assertLess(100 * (equity - self.exit_cost("0.6")), 97 * self.PEAK)

    def test_lone_leg_closes_in_full_while_the_pairs_are_sliced(self):
        snapshot = self.thin_book("9710000")
        snapshot["quotes"].append(perp(f"{BN}:ZZZUSDT", "u:zzz"))                 # liquid, costs well under a dollar
        snapshot["account"]["positions"].append(pos(f"{BN}:ZZZUSDT", "10"))
        rc, out, _ = cli(snapshot)
        _, targets = wire_targets(out)
        self.assertEqual(rc, 0)
        self.assertEqual(targets.pop(f"{BN}:ZZZUSDT"), "0")                       # lone leg first, and whole
        self.assertEqual(sorted(set(targets.values())), ["-285", "285"])          # pairs take the slice that survives

    def test_forced_reduction_goes_through_the_same_check(self):
        for equity, keep in (("9710000", D(285)), ("9705000", D(475))):
            with self.subTest(equity=equity):
                self.assertEqual(self.kept(self.thin_book(equity, reduce_only_required=True)), keep)

    def test_no_affordable_slice_holds_or_fails_but_never_crosses(self):
        for equity in ("9700001", "9700000"):                     # one dollar above the line, and on it
            with self.subTest(equity=equity):
                self.assertGreater(self.exit_cost("0.01"), D(equity) - D("9700000"))
                rc, out, err = cli(self.thin_book(equity))
                body, targets = wire_targets(out)
                self.assertEqual((rc, err, set(body)), (0, b"", {"targets"}))     # ordinary mode: exact hold
                self.assertEqual(sorted(set(targets.values())), ["-950", "950"])
                rc, out, err = cli(self.thin_book(equity, reduce_only_required=True))
                self.assertEqual((rc, out), (2, b""))                              # forced mode: no legal exit
                self.assertEqual(err.splitlines(), [b"paper: no_safe_decision: no_legal_reduction"])
        # a little more room buys the smallest slices instead
        self.assertTrue(D(0) < 950 - self.kept(self.thin_book("9700060")) <= D("47.5"))

    def test_once_past_the_line_the_book_is_closed_for_the_best_worst_case(self):
        rc, out, _ = cli(self.thin_book("9690000"))
        _, targets = wire_targets(out)
        self.assertEqual((rc, sorted(targets.values())), (0, ["0"] * 10))

    def test_last_gate_refuses_a_reduction_whose_cost_crosses_the_line(self):
        st = self.state(self.thin_book("9710000"))
        flat = paper.Decision({key: D(0) for key in st.held()}, reduce_only=True)
        paper.check_reduce_only(st.legs, flat.targets, st.quotes)                  # legal as a reduction ...
        with self.assertRaises(paper.NoSafeDecision) as caught:
            paper.validate_and_encode(flat, st)                                    # ... but it would eliminate the account
        self.assertEqual(caught.exception.reason, "reduction_cost_crosses_line")
        chosen = paper.plan(st)
        paper.validate_and_encode(chosen, st)
        made = paper.evaluate_reduction(st, chosen.targets)
        self.assertTrue(made.legal and made.survives)
        self.assertEqual(made.cost, self.exit_cost("0.7"))
        self.assertEqual(made.e_post, D("9710000") - self.exit_cost("0.7"))
        full, half = paper.evaluate_reduction(st, flat.targets), paper.evaluate_reduction(
            st, {k: q / 2 for k, q in st.held().items()})
        self.assertTrue(full.legal and not full.survives and half.survives)
        self.assertGreater(made.worst, half.worst)                                 # chosen for the better worst case
        missing_peak = self.state(self.thin_book("9710000"))
        missing_peak.peak = None
        paper.validate_and_encode(flat, missing_peak)                              # nothing to measure against

    def test_selection_follows_the_worst_stress_point_not_the_size_of_the_cut(self):
        # With every stress charge switched off, trading only costs money: the smallest slice has the
        # best worst case, and an ordinary reduction that cannot beat doing nothing is not sent.
        from unittest import mock
        quotes, positions = [], []
        for name in self.NAMES:
            quotes += pair_quotes(name)
            positions += pair_positions(name, "900")
        zero = {name: D(0) for name in ("STRESS_BASIS", "STRESS_VENUE", "STRESS_OPPOSITE", "STRESS_FUNDING",
                                        "STRESS_LIQUIDITY_K_MULT")}
        ordinary = self.state(snap(positions, quotes, equity="9920000"))          # 0.8%: policy asks for a quarter
        forced = self.state(snap(positions, quotes, equity="9920000", reduce_only_required=True))
        self.assertEqual(set(paper.plan(ordinary).targets.values()), {D(675), D(-675)})
        with mock.patch.multiple(paper, **zero):
            self.assertEqual(paper.plan(ordinary).targets, ordinary.held())       # hold: no reduce_only
            self.assertFalse(paper.plan(ordinary).reduce_only)
            sliced = paper.plan(forced)                                           # forced: must reduce, picks the cheapest
            self.assertTrue(sliced.reduce_only)
            self.assertEqual(set(sliced.targets.values()), {D("877.5"), D("-877.5")})   # a tenth of the quarter
        self.assertEqual(set(paper.plan(forced).targets.values()), {D(675), D(-675)})

    def test_a_liquid_book_still_gets_the_full_requested_cut(self):
        quotes, positions = [], []
        for name in self.NAMES:
            quotes += pair_quotes(name)
            positions += pair_positions(name, "950")
        self.assertEqual(self.kept(snap(positions, quotes, equity="9710000")), D(0))      # 1.75%+: all out, cost ~310
        self.assertEqual(self.kept(snap(positions, quotes, equity="9920000")), D("712.5"))  # 0.8%: a quarter


class Round2HourBoundary(Core):
    def at_boundary(self, hl_fields, positions=()):
        hour = (NOW // HOUR + 1) * HOUR
        now = hour - 4_000                                                         # hh:59:56
        quotes = pair_quotes("AAA", k="10")
        for q in quotes:
            q.update({"as_of_ms": now - 500, "funding_rate_predicted": "0.0001",
                      "funding_predicted_ms": now - 500, "next_funding_ms": hour})
        for key, value in hl_fields.items():
            if value is ...:
                quotes[1].pop(key)
            else:
                quotes[1][key] = value
        snapshot = snap(positions, quotes)
        snapshot["now_ms"] = now
        return snapshot, now, hour

    BROKEN = [{"next_funding_ms": ...}, {"next_funding_ms": None}, {"next_funding_ms": 0},
              {"next_funding_ms": "expired"}, {"next_funding_ms": True}, {"next_funding_ms": 1.5},
              {"next_funding_ms": (NOW // HOUR) * HOUR}, {"next_funding_ms": (NOW // HOUR + 2) * HOUR},
              {"funding_rate_predicted": ...}, {"funding_rate_predicted": None}, {"funding_rate_predicted": "unknown"},
              {"funding_predicted_ms": ...}, {"funding_predicted_ms": 0},
              {"next_funding_ms": ..., "funding_rate_predicted": ..., "funding_predicted_ms": ...}]

    def test_unknown_prediction_never_unwinds_a_healthy_pair(self):
        held = pair_positions("AAA")
        healthy, now, _ = self.at_boundary({}, held)
        expected = cli(healthy)
        self.assertEqual(expected[0], 0)
        self.assertEqual(json.loads(expected[1]), {"targets": [
            {"instrument": f"{BN}:AAAUSDT", "quantity": "1000"}, {"instrument": f"{HL}:AAA", "quantity": "-1000"}]})
        st = self.state(healthy)
        self.assertEqual(paper.predicted_funding(st.quotes[f"{HL}:AAA"], now), D("0.0001"))
        for fields in self.BROKEN:
            with self.subTest(fields=repr(fields)):
                snapshot, now, _ = self.at_boundary(fields, held)
                st = self.state(snapshot)
                self.assertIsNone(paper.predicted_funding(st.quotes[f"{HL}:AAA"], now))     # unknown, not zero
                self.assertTrue(all(leg.ok for leg in st.legs))                             # the holding stays priced
                self.assertEqual(cli(snapshot), expected)                                   # exact hold, no unwind
                flagged = dict(snapshot, reduce_only_required=True)                         # price/risk gates still act
                _, targets = wire_targets(cli(flagged)[1])
                self.assertEqual(targets, {f"{BN}:AAAUSDT": "900", f"{HL}:AAA": "-900"})

    def test_unknown_prediction_blocks_only_prediction_based_entries(self):
        rows = lambda engine: paper.FrozenEvidence([paper.EvidenceRow(engine, f"{BN}:AAAUSDT", f"{HL}:AAA", D(42), D(31))])
        healthy = self.state(self.at_boundary({})[0])
        for engine in ("B", "C", "D", "A"):
            self.assertIsNot(paper.candidate(engine, healthy, rows(engine)), paper.UNAVAILABLE)
        self.assertEqual(paper.PREDICTION_ENGINES, ("B", "C"))
        for fields in self.BROKEN:
            st = self.state(self.at_boundary(fields)[0])
            with self.subTest(fields=repr(fields)):
                for engine in ("B", "C"):
                    self.assertIs(paper.candidate(engine, st, rows(engine)), paper.UNAVAILABLE)
                    self.assertEqual(paper.plan(st, rows(engine)).targets, {})
                self.assertIsNot(paper.candidate("D", st, rows("D")), paper.UNAVAILABLE)    # D does not read predictions
                self.assertEqual(cli(self.at_boundary(fields)[0]), (0, b'{"targets": []}\n', b""))
        one_leg = self.at_boundary({})[0]
        one_leg["quotes"][0].pop("funding_rate_predicted")                                  # the other venue's leg
        self.assertIs(paper.candidate("B", self.state(one_leg), rows("B")), paper.UNAVAILABLE)


if __name__ == "__main__":
    unittest.main(verbosity=2)
