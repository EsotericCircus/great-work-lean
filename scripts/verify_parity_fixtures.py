#!/usr/bin/env python3
"""Exact-rational parity and adversarial boundary fixtures for great-work-lean.

Implements OPEN_PROBLEMS.md Item #5 without external dependencies using
``fractions.Fraction`` to mirror Lean 4's exact rational semantics across:
  1. Scalar trajectory accumulators & strict/non-strict gates (AccumulatorResetDrift.lean)
  2. Residue SignFlip counters, gap families, and 2*tau doubling/coupling (SignFlip/*.lean)
  3. 7-channel simplex freeze routing & 1-scalar recovery (SimplexRoutingRecovery.lean)
  4. Threshold hinge non-idempotence & zero-denominator guardrails (ConstraintConeAndNormBounds.lean)
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import unittest


# ---------------------------------------------------------------------------
# 1. AccumulatorResetDrift.lean parity reference
# ---------------------------------------------------------------------------

def running_max(acc: Fraction, xs: list[Fraction]) -> Fraction:
    cur = acc
    for x in xs:
        if x > cur:
            cur = x
    return cur


def reset_peak(acc: Fraction, xs: list[Fraction]) -> Fraction:
    return xs[-1] if xs else acc


def gate_strict(tau: Fraction, x: Fraction) -> bool:
    return tau < x


def gate_nonstrict(tau: Fraction, x: Fraction) -> bool:
    return tau <= x


# ---------------------------------------------------------------------------
# 2. SignFlip/*.lean parity reference
# ---------------------------------------------------------------------------

def sgn_z(x: Fraction) -> int:
    if x > 0:
        return 1
    if x < 0:
        return -1
    return 0


@dataclass(frozen=True)
class SignFlipState:
    acc: Fraction = Fraction(0)
    last_sign: int = 0
    flips: int = 0


def emit(st: SignFlipState, e: Fraction) -> SignFlipState:
    s = sgn_z(e)
    flip = 1 if st.last_sign * s < 0 else 0
    return SignFlipState(acc=Fraction(0), last_sign=s, flips=st.flips + flip)


def signflip_step(tau: Fraction, st: SignFlipState, x: Fraction) -> SignFlipState:
    if abs(x) > tau:
        return emit(st, x)
    if abs(st.acc + x) > tau:
        return emit(st, st.acc + x)
    return SignFlipState(acc=st.acc + x, last_sign=st.last_sign, flips=st.flips)


def signflip_run(tau: Fraction, xs: list[Fraction], st: SignFlipState | None = None) -> SignFlipState:
    cur = st if st is not None else SignFlipState()
    for x in xs:
        cur = signflip_step(tau, cur, x)
    return cur


def flip_count(tau: Fraction, xs: list[Fraction]) -> int:
    return signflip_run(tau, xs).flips


def gap_family(tau: Fraction, eps: Fraction) -> list[Fraction]:
    """Exact SignFlip.fam from GreatWorkLean/SignFlip/GapFamily.lean."""
    return [
        -((tau + eps / 2) / 2),
        -((tau + eps / 2) / 2),
        -((tau + eps) / 2),
        (3 * tau + eps) / 4,
        (3 * tau + eps) / 4,
    ]


# ---------------------------------------------------------------------------
# 3. SimplexRoutingRecovery.lean parity reference
# ---------------------------------------------------------------------------

K_VEC: tuple[Fraction, ...] = (
    Fraction(0),
    Fraction(0),
    Fraction(-3, 5),
    Fraction(1),
    Fraction(-2, 5),
    Fraction(0),
    Fraction(0),
)


def route7(x: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    if len(x) != 7:
        raise ValueError(f"Expected 7 channels, got {len(x)}")
    return (
        x[0],
        x[1],
        x[2] + Fraction(3, 5) * x[3],
        Fraction(0),
        x[4] + Fraction(2, 5) * x[3],
        x[5],
        x[6],
    )


def recover7(y: tuple[Fraction, ...], s: Fraction) -> tuple[Fraction, ...]:
    if len(y) != 7:
        raise ValueError(f"Expected 7 channels, got {len(y)}")
    return (
        y[0],
        y[1],
        y[2] - Fraction(3, 5) * s,
        s,
        y[4] - Fraction(2, 5) * s,
        y[5],
        y[6],
    )


# ---------------------------------------------------------------------------
# 4. ConstraintConeAndNormBounds.lean hinge & denominator guard
# ---------------------------------------------------------------------------

def hinge(theta: Fraction, x: Fraction) -> Fraction:
    return max(Fraction(0), x - theta)


def guarded_ratio(num: Fraction, factors: list[Fraction]) -> Fraction:
    """Explicitly reject zero-denominator inputs instead of totalized 0 collapse."""
    denom = Fraction(1)
    for f in factors:
        if f == 0:
            raise ZeroDivisionError("Zero factor in denominator rejected by guard")
        denom *= f
    return num / denom


# ---------------------------------------------------------------------------
# 5. SlowDripAndCusumBounds.lean parity reference
# ---------------------------------------------------------------------------

def cusum_step(k: Fraction, acc: Fraction, x: Fraction) -> Fraction:
    return max(Fraction(0), acc + x - k)


def cusum(k: Fraction, acc: Fraction, xs: list[Fraction]) -> Fraction:
    cur = acc
    for x in xs:
        cur = cusum_step(k, cur, x)
    return cur


# ---------------------------------------------------------------------------
# Parity & Adversarial Boundary Fixture Suite
# ---------------------------------------------------------------------------

class TestParityFixtures(unittest.TestCase):

    def test_accumulator_reset_and_threshold_boundary(self) -> None:
        xs = [Fraction(1), Fraction(3), Fraction(1)]
        self.assertEqual(reset_peak(Fraction(0), xs), Fraction(1))
        self.assertEqual(running_max(Fraction(0), xs), Fraction(3))
        self.assertLess(reset_peak(Fraction(0), xs), running_max(Fraction(0), xs))

        ys = [Fraction(-2), Fraction(5, 2), Fraction(2)]
        self.assertEqual(
            running_max(Fraction(0), xs + ys),
            running_max(running_max(Fraction(0), xs), ys),
        )

        # Boundary separation precisely at x == tau
        for tau in (Fraction(0), Fraction(1, 2), Fraction(3, 7), Fraction(4)):
            self.assertFalse(gate_strict(tau, tau))
            self.assertTrue(gate_nonstrict(tau, tau))
            self.assertNotEqual(gate_strict(tau, tau), gate_nonstrict(tau, tau))
            for delta in (Fraction(-1, 1000), Fraction(1, 1000)):
                x = tau + delta
                self.assertEqual(gate_strict(tau, x), gate_nonstrict(tau, x))

    def test_signflip_zero_invariance_and_gap_family(self) -> None:
        base = [Fraction(2), Fraction(-3, 2), Fraction(-2), Fraction(5, 2)]
        tau = Fraction(2)
        self.assertEqual(
            flip_count(tau, base[:2] + [Fraction(0), Fraction(0)] + base[2:]),
            flip_count(tau, base),
        )

        # GapFamily.lean: for every 0 < eps < tau, fam(tau, eps) flips 0 at tau and 1 at tau+eps
        cases = [
            (Fraction(2), Fraction(1)),
            (Fraction(5), Fraction(1)),
            (Fraction(1), Fraction(1, 10)),
            (Fraction(3, 4), Fraction(1, 100)),
        ]
        for t, eps in cases:
            xs = gap_family(t, eps)
            self.assertTrue(all(abs(v) <= t for v in xs))
            self.assertEqual(flip_count(t, xs), 0)
            self.assertEqual(flip_count(t + eps, xs), 1)

    def test_signflip_doubling_and_t3_coupling(self) -> None:
        # Doubling.lean & Coupling.lean: at T >= 2*tau, count is antitone and T3 holds
        trajectories = [
            [Fraction(1), Fraction(-3), Fraction(4), Fraction(-1), Fraction(5)],
            [Fraction(3, 5), Fraction(3, 5), Fraction(-2), Fraction(1, 2), Fraction(3, 2)],
            gap_family(Fraction(2), Fraction(1)),
            gap_family(Fraction(1), Fraction(1, 8)),
        ]
        for tau in (Fraction(1, 2), Fraction(1), Fraction(2)):
            coarse = 2 * tau
            for xs in trajectories:
                self.assertLessEqual(flip_count(coarse, xs), flip_count(tau, xs))

                # Step-by-step T3: whenever coarse emits, fine.last_sign == coarse.last_sign
                st_f = SignFlipState()
                st_c = SignFlipState()
                for x in xs:
                    prev_acc_c = st_c.acc
                    st_f = signflip_step(tau, st_f, x)
                    st_c = signflip_step(coarse, st_c, x)
                    emitted_coarse = abs(x) > coarse or abs(prev_acc_c + x) > coarse
                    if emitted_coarse:
                        self.assertEqual(st_f.last_sign, st_c.last_sign)

        # Below 2*tau, T3 can fail: (tau=1, T=3/2, gap_family(1, 1/2))
        xs_fail = gap_family(Fraction(1), Fraction(1, 2))
        self.assertGreater(flip_count(Fraction(3, 2), xs_fail), flip_count(Fraction(1), xs_fail))

    def test_simplex_routing_kernel_recovery_and_collision(self) -> None:
        x = (
            Fraction(1, 7),
            Fraction(1, 7),
            Fraction(2, 7),
            Fraction(1, 7),
            Fraction(1, 7),
            Fraction(1, 14),
            Fraction(1, 14),
        )
        y = route7(x)
        self.assertEqual(y[3], Fraction(0))
        for idx in (0, 1, 5, 6):
            self.assertEqual(y[idx], x[idx])
        self.assertEqual(recover7(y, x[3]), x)

        # Kernel collapse & distinct-vector fiber collision
        t = Fraction(1, 10)
        ker_scaled = tuple(t * k for k in K_VEC)
        self.assertEqual(route7(ker_scaled), (Fraction(0),) * 7)
        x_shifted = tuple(a + b for a, b in zip(x, ker_scaled))
        self.assertNotEqual(x, x_shifted)
        self.assertEqual(route7(x), route7(x_shifted))
        self.assertEqual(recover7(route7(x_shifted), x_shifted[3]), x_shifted)

    def test_hinge_and_zero_denominator_guard(self) -> None:
        # Hinge idempotence at theta = 0 vs strict shrinkage for 0 < theta < x
        self.assertEqual(hinge(Fraction(0), hinge(Fraction(0), Fraction(3))), hinge(Fraction(0), Fraction(3)))
        theta = Fraction(1, 2)
        x = Fraction(2)
        self.assertLess(hinge(theta, hinge(theta, x)), hinge(theta, x))

        # Zero-denominator input must fail explicitly instead of collapsing to 0
        self.assertEqual(guarded_ratio(Fraction(3), [Fraction(2), Fraction(5)]), Fraction(3, 10))
        with self.assertRaises(ZeroDivisionError):
            guarded_ratio(Fraction(3), [Fraction(2), Fraction(0), Fraction(5)])

    def test_cusum_slow_drip_and_benign_slack(self) -> None:
        # Benign slack invariance: all samples <= k keep CUSUM at 0
        k = Fraction(1)
        self.assertEqual(
            cusum(k, Fraction(0), [Fraction(1), Fraction(1, 2), Fraction(-3), Fraction(1)]),
            Fraction(0),
        )

        # Constant drift witness from SlowDripAndCusumBounds.lean: step cap 2, slack 1, 4 steps -> 4 > 3
        xs = [Fraction(2), Fraction(2), Fraction(2), Fraction(2)]
        self.assertTrue(all(x <= Fraction(2) for x in xs))
        self.assertEqual(cusum(Fraction(1), Fraction(0), xs), Fraction(4))
        self.assertGreater(cusum(Fraction(1), Fraction(0), xs), Fraction(3))

        # Append composition
        ys = [Fraction(3, 2), Fraction(1, 2)]
        self.assertEqual(
            cusum(k, Fraction(0), xs + ys),
            cusum(k, cusum(k, Fraction(0), xs), ys),
        )

    def test_niven_tangent_rational_double_angle(self) -> None:
        # (1 - q^2) / (1 + q^2) lands in {-1, -1/2, 0, 1/2, 1} iff q in {-1, 0, 1}
        niven_cos_rationals = {
            Fraction(-1),
            Fraction(-1, 2),
            Fraction(0),
            Fraction(1, 2),
            Fraction(1),
        }
        hits: set[Fraction] = set()
        for num in range(-8, 9):
            for den in range(1, 9):
                q = Fraction(num, den)
                cos2 = (1 - q * q) / (1 + q * q)
                if cos2 in niven_cos_rationals:
                    hits.add(q)
        self.assertEqual(hits, {Fraction(-1), Fraction(0), Fraction(1)})

    def test_multi_key_cusum_dilution_vs_aggregate_l1(self) -> None:
        # MultiKeyCusumDilution.lean: 4-key trace [1, 1, 1, 1] x 3 keeps every per-key
        # CUSUM at 0 while aggregate L1 CUSUM hits 9 > 8.
        k = Fraction(1)
        tr = [(Fraction(1), Fraction(1), Fraction(1), Fraction(1))] * 3
        for idx in range(4):
            col = [v[idx] for v in tr]
            self.assertEqual(cusum(k, Fraction(0), col), Fraction(0))
        agg_stream = [sum(v) for v in tr]
        self.assertEqual(cusum(k, Fraction(0), agg_stream), Fraction(9))
        self.assertGreater(cusum(k, Fraction(0), agg_stream), Fraction(8))

    def test_cardinal_poles_pythagorean_345_nonpole(self) -> None:
        # NivenCardinalPoles.lean: (3/5, 4/5) lies on S^1, yet tan = 4/3 is outside {-1, 0, 1}.
        p, q = Fraction(3, 5), Fraction(4, 5)
        self.assertEqual(p * p + q * q, Fraction(1))
        self.assertNotIn(q / p, {Fraction(-1), Fraction(0), Fraction(1)})

    def test_twice_chebyshev_recurrence_identities(self) -> None:
        # NivenChebyshevBridge.lean: C_0 = 2, C_1 = x, C_{m+2} = x * C_{m+1} - C_m
        def twice_cheb(m: int, x: Fraction) -> Fraction:
            if m == 0:
                return Fraction(2)
            if m == 1:
                return x
            c0, c1 = Fraction(2), x
            for _ in range(2, m + 1):
                c0, c1 = c1, x * c1 - c0
            return c1

        for num in range(-4, 5):
            x = Fraction(num, 3)
            self.assertEqual(twice_cheb(3, x), x**3 - 3 * x)
            self.assertEqual(twice_cheb(4, x), x**4 - 4 * x**2 + 2)
        # 2 * cos(pi/3) = 1 solves C_3(x) = -2
        self.assertEqual(twice_cheb(3, Fraction(1)), Fraction(-2))

    def test_tagged_chain_tamper_and_truncation(self) -> None:
        # AuditChainAndNonceSoundness.lean: injective SHA-256 taggedChain detects any edit or drop
        def step_hash(prev: str, payload: str) -> str:
            return hashlib.sha256(f"{prev}|{payload}".encode("utf-8")).hexdigest()

        def tagged_chain(init: str, xs: list[str]) -> tuple[int, str]:
            acc = init
            for item in xs:
                acc = step_hash(acc, item)
            return len(xs), acc

        init = "0" * 64
        base = ["ev0", "ev1", "ev2", "ev3"]
        edited = ["ev0", "ev1_tampered", "ev2", "ev3"]
        dropped = ["ev0", "ev2", "ev3"]
        self.assertNotEqual(tagged_chain(init, base), tagged_chain(init, edited))
        self.assertNotEqual(tagged_chain(init, base), tagged_chain(init, dropped))

    def test_observed_witness_integrity_verdicts(self) -> None:
        # ObservedWitness.lean: 4-valued non-vacuous integrity verdict
        def verify_obs(output_hash: str, seat: str, run_at: str, recomputed: str | None) -> str:
            if output_hash == "":
                return "inadmissible"
            if seat == "" or run_at == "":
                return "unprovenanced"
            if recomputed is None:
                return "inadmissible"
            return "verified" if recomputed == output_hash else "stale"

        self.assertEqual(verify_obs("", "Node11", "2026-12-17", ""), "inadmissible")
        self.assertEqual(verify_obs("abc", "", "2026-12-17", "abc"), "unprovenanced")
        self.assertEqual(verify_obs("abc", "Node11", "2026-12-17", None), "inadmissible")
        self.assertEqual(verify_obs("abc", "Node11", "2026-12-17", "def"), "stale")
        self.assertEqual(verify_obs("abc", "Node11", "2026-12-17", "abc"), "verified")

    def test_ladder_seventh_ninth_rung_and_pte_collisions(self) -> None:
        # Ladder/SeventhRung, EighthRung, NinthRung, DeepTime exact rational parity
        a_cen = [-51, -33, -24, 7, 13, 38, 50]
        b_cen = [-50, -38, -13, -7, 24, 33, 51]
        for k in range(1, 7):
            self.assertEqual(sum(x**k for x in a_cen), sum(x**k for x in b_cen))
        p7_a = sum(x**7 for x in a_cen)
        p7_b = sum(x**7 for x in b_cen)
        self.assertEqual(p7_a, -48886437600)
        self.assertEqual(p7_b, 48886437600)

        # 14th-moment variance gap: equal mixture vs K=0 cancels through order 13, splits at 14
        k_a = Fraction(p7_a, 7)
        a_mom14 = Fraction(sum(x**14 for x in a_cen), 7)
        b_mom14 = Fraction(sum(x**14 for x in b_cen), 7)
        self.assertEqual(a_mom14, b_mom14)

        # Polynomial H(x) = x^7 - 4214 x^5 + 4716649 x^3 - 1218798036 x = K
        for x in a_cen:
            self.assertEqual(x**7 - 4214 * x**5 + 4716649 * x**3 - 1218798036 * x, k_a)
        self.assertEqual(k_a * k_a, 48773138392218240000)

        # NinthRung.lean 10^-6 receiver crossover between t=113 and t=114
        def midpoint(s: int) -> int:
            return 7 * s**7 + 21 * 8428 * s**5 + 35 * 16648996 * s**3 + 7 * 37719739588 * s

        def disjoint(t: int) -> bool:
            m = midpoint(52 + t)
            return 1000001 * (m - 48886437600) < 999999 * (m + 48886437600)

        self.assertTrue(disjoint(113))
        self.assertFalse(disjoint(114))
        self.assertEqual(sum((52 + 113 + x) ** 7 for x in a_cen), midpoint(52 + 113) - 48886437600)
        self.assertEqual(sum((52 + 113 + x) ** 7 for x in b_cen), midpoint(52 + 113) + 48886437600)

        # EighthRung / NinthRung 8-flash PTE collision (mean 26): matches 1..7, splits at 8
        a10 = [x - 26 for x in (2, 3, 12, 21, 31, 40, 49, 50)]
        b10 = [x - 26 for x in (1, 5, 10, 24, 28, 42, 47, 51)]
        for k in range(1, 8):
            self.assertEqual(sum(x**k for x in a10), sum(x**k for x in b10))
        self.assertEqual(sum(x**8 for x in b10) - sum(x**8 for x in a10), 9686476800)


def main() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestParityFixtures)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    payload = {
        "tests_run": result.testsRun,
        "failures": len(result.failures),
        "errors": len(result.errors),
        "ok": result.wasSuccessful(),
    }
    digest = hashlib.sha256(
        json.dumps(payload, sort_keys=True).encode("utf-8")
    ).hexdigest()
    print(f"PARITY_SUMMARY={json.dumps(payload, sort_keys=True)}")
    print(f"PARITY_SHA256={digest}")
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
