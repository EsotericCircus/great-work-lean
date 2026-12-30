"""Exact asymmetric PTE size-11 formulation and small-span controls.

The suffix-walk algorithm is adapted from Anton Lebed's CC0 l1walk.py and
ideal.py (https://antonlebed.com/code/l1walk.py), source SHA-256 values
048563cf3281da98e0a467d601d8053db8ce795d41f2735c04e0600380f4a736 and
8e956262acaf269518c0fe1abb129514593271d22333acbfad74e0fcbc01b8c5.
This standalone copy retains the exact Python reference walk, not the compiled
engine. It checks known paths and brute-force cells, then reads size 11 through
width 108 (span at most 107). It does not reproduce the external span-249 run.

All pruning decisions use exact integers. Every ideal solution is represented
by P(x) = sum_A x^a - sum_B x^b, shifted to nonnegative exponents. Then
(x-1)^11 divides P, its l1 norm is 22, and its degree is the solution's span.
"""

import json
import time
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path

SIZE = 11
MODULI = (3, 4, 5, 7, 11, 13, 17, 19)
INDICES = (2, 3, 4, 5, 7, 11, 13, 17, 19)
REQUIRED_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19)
WIDTH_COUNTS = {84: 96745, 90: 198307, 96: 389272,
                102: 737649, 108: 1368313}

SMALL = {2: ((0, 3), (1, 2)), 3: ((0, 4, 5), (1, 2, 6)),
         4: ((0, 4, 7, 11), (1, 2, 9, 10)),
         5: ((0, 4, 8, 16, 17), (1, 2, 10, 14, 18)),
         6: ((0, 5, 6, 16, 17, 22), (1, 2, 10, 12, 20, 21))}
REPEATS = (((0, 2), (1, 1)), ((0, 3, 3), (1, 1, 4)),
           ((0, 3, 4, 7), (1, 1, 6, 6)),
           ((0, 3, 5, 11, 13, 16), (1, 1, 8, 8, 15, 15)))
SEVEN = ((0, 18, 27, 58, 64, 89, 101), (1, 13, 38, 44, 75, 84, 102))
KNOWN = (
    (8, ((0, 4, 9, 23, 27, 41, 46, 50), (1, 2, 11, 20, 30, 39, 48, 49))),
    (9, ((-98, -82, -58, -34, 13, 16, 69, 75, 99),
         (98, 82, 58, 34, -13, -16, -69, -75, -99))),
    (9, ((-174, -148, -132, -50, -8, 63, 119, 161, 169),
         (174, 148, 132, 50, 8, -63, -119, -161, -169))),
    (10, (tuple(s * a for a in (99, 100, 188, 301, 313) for s in (1, -1)),
          tuple(s * a for a in (71, 131, 180, 307, 308) for s in (1, -1)))),
    (10, (tuple(s * a for a in (103, 189, 366, 452, 515) for s in (1, -1)),
          tuple(s * a for a in (18, 245, 331, 471, 508) for s in (1, -1)))),
    (12, (tuple(s * a for a in (22, 61, 86, 127, 140, 151) for s in (1, -1)),
          tuple(s * a for a in (35, 47, 94, 121, 146, 148) for s in (1, -1)))),
)
CELLS = ((2, 8), (3, 12), (4, 16), (5, 22), (6, 24))
CPRIMES = {2: (), 3: (2,), 4: (2, 3), 5: (2, 3, 5),
           6: (2, 3, 5), 7: (), 8: (2, 3, 5, 7, 11, 13),
           9: (2, 3, 5, 7, 11, 13), 10: (2, 3, 5, 7, 13, 17, 23),
           11: REQUIRED_PRIMES, 12: (2, 3, 5, 7, 11, 17, 19)}


def totient_prime_power(prime, exponent):
    return (prime - 1) * prime ** (exponent - 1)


def forced_prime_powers(size=SIZE):
    """Prime powers passing p^size > (2 size)^phi(q).

    No prime above size passes. For a fixed prime at most size, phi(q)>size
    already makes the inequality impossible, so this finite candidate loop is
    complete. At size 11 the result is (2, 3, 4, 5, 7).
    """
    forced = []
    for prime in (2, 3, 5, 7, 11):
        for exponent in range(1, size + 1):
            phi = totient_prime_power(prime, exponent)
            if phi > size:
                break
            q = prime ** exponent
            if prime ** size > (2 * size) ** phi:
                forced.append(q)
    return tuple(sorted(forced))


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def polymul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def polydiv_exact(a, b):
    """Exact monic polynomial division, coefficients ascending."""
    a = list(a)
    out = [0] * (len(a) - len(b) + 1)
    for i in range(len(out) - 1, -1, -1):
        coefficient = a[i + len(b) - 1]
        out[i] = coefficient
        for j, x in enumerate(b):
            a[i + j] -= coefficient * x
    assert not any(a)
    return out


def cyclotomic(n, cache={}):
    if n not in cache:
        polynomial = [-1] + [0] * (n - 1) + [1]
        for d in divisors(n)[:-1]:
            polynomial = polydiv_exact(polynomial, cyclotomic(d, cache))
        cache[n] = polynomial
    return cache[n]


def forced_polynomial(size=SIZE):
    polynomial = [1]
    for _ in range(size):
        polynomial = polymul(polynomial, [-1, 1])
    for q in INDICES:
        polynomial = polymul(polynomial, cyclotomic(q))
    return polynomial


def vector(A, B):
    lo = min(min(A), min(B))
    width = max(max(A), max(B)) - lo + 1
    v = [0] * width
    for a in A:
        v[a - lo] += 1
    for b in B:
        v[b - lo] -= 1
    return v if v[-1] > 0 else [-x for x in v]


def form(v):
    """The translated form (A, B), with the side containing zero first."""
    A = [i for i, c in enumerate(v) for _ in range(max(c, 0))]
    B = [i for i, c in enumerate(v) for _ in range(max(-c, 0))]
    lo = min(A + B)
    A, B = tuple(a - lo for a in A), tuple(b - lo for b in B)
    return (A, B) if 0 in A else (B, A)


def span(pair):
    return max(pair[0] + pair[1])


def excess(pair):
    multiplicities = {}
    for a in pair[0] + pair[1]:
        multiplicities[a] = multiplicities.get(a, 0) + 1
    return sum(m * m - m for m in multiplicities.values())


def equal_sums(size, A, B):
    return (len(A) == len(B) == size
            and all(sum(a ** k for a in A) == sum(b ** k for b in B)
                    for k in range(1, size)))


def moduli(size):
    """Class moduli, dropping a modulus when a multiple is present."""
    indices = set(CPRIMES[size]) | set(forced_prime_powers(size))
    return tuple(sorted(n for n in indices
                        if not any(k != n and k % n == 0 for k in indices)))


class Walk:
    """Exact suffix walk; every ideal solution of span below width occurs."""

    def __init__(self, size, width, mods, dmax=None):
        self.size, self.width, self.mods = size, width, mods
        self.dmax = size - 1 if dmax is None else dmax
        self.children = 0
        self.found = []
        self.elements = []
        self.sums = [[0] * n for n in mods]
        self.debt = [0] * len(mods)

    def child_range(self, t, budget):
        lo = hi = budget
        for i, n in enumerate(self.mods):
            s = self.sums[i][t % n]
            half = (budget - self.debt[i]) // 2
            hi = min(hi, half - s if s < 0 else half)
            lo = min(lo, half + s if s > 0 else half)
        return -lo, hi

    def alive(self, m, budget, extra=None):
        """Chebyshev pairing test; rejection is an exact necessary condition."""
        R = m - 1
        elements = self.elements if extra is None else self.elements + [extra]
        previous = [c for _t, c in elements]
        if abs(sum(previous)) > budget:
            return False
        g1 = [2 * t - R for t, _c in elements]
        current = [c * g for c, g in zip(previous, g1)]
        bound = budget * R
        if self.dmax >= 1 and abs(sum(current)) > bound:
            return False
        R2 = R * R
        for _d in range(2, self.dmax + 1):
            previous, current = current, [2 * g * cu - R2 * pr
                                          for g, cu, pr in zip(g1, current, previous)]
            bound *= R
            if abs(sum(current)) > bound:
                return False
        return True

    def push(self, t, c):
        self.elements.append((t, c))
        for i, n in enumerate(self.mods):
            row = self.sums[i]
            r = t % n
            self.debt[i] += abs(row[r] + c) - abs(row[r])
            row[r] += c

    def pop(self):
        t, c = self.elements.pop()
        for i, n in enumerate(self.mods):
            row = self.sums[i]
            r = t % n
            self.debt[i] += abs(row[r] - c) - abs(row[r])
            row[r] -= c

    def bottom(self, m, budget):
        """Solve the unique prefix using the unitriangular binomial matrix."""
        size = self.size
        mu = [sum(c * comb(t, j) for t, c in self.elements)
              for j in range(size)]
        prefix = [0] * size
        for j in range(size - 1, -1, -1):
            prefix[j] = -mu[j] - sum(prefix[t] * comb(t, j)
                                     for t in range(j + 1, size))
        if sum(abs(v) for v in prefix) != budget or (m > size and any(prefix)):
            return
        v = [0] * self.width
        for t, c in self.elements:
            v[t] += c
        for t in range(size):
            v[t] += prefix[t]
        self.found.append(v)

    def down(self, m, budget):
        while True:
            if budget == 0 or m == self.size:
                self.children += 1
                self.bottom(m, budget)
                return
            t = m - 1
            lo, hi = self.child_range(t, budget)
            for c in range(lo, hi + 1):
                if c == 0:
                    continue
                self.children += 1
                if self.alive(t, budget - abs(c), (t, c)):
                    self.push(t, c)
                    self.down(t, budget - abs(c))
                    self.pop()
            self.children += 1
            if not self.alive(t, budget):
                return
            m = t

    def run(self):
        t = self.width - 1
        _lo, hi = self.child_range(t, 2 * self.size)
        for c in range(1, hi + 1):
            self.children += 1
            if self.alive(t, 2 * self.size - c, (t, c)):
                self.push(t, c)
                self.down(t, 2 * self.size - c)
                self.pop()
        return self


def read_back(size, v, mods):
    return (equal_sums(size, *form(v))
            and not any(sum(v[r::n]) for n in mods for r in range(n)))


def path(size, v, mods):
    """Check that every published witness survives all pruning tests."""
    walk = Walk(size, len(v), mods)
    budget = 2 * size
    for t in range(len(v) - 1, size - 1, -1):
        c = v[t]
        lo, hi = walk.child_range(t, budget)
        if not lo <= c <= hi:
            return False
        if not walk.alive(t, budget - abs(c), (t, c) if c else None):
            return False
        if c:
            walk.push(t, c)
            budget -= abs(c)
    walk.bottom(size, budget)
    return walk.found == [v]


def known_paths():
    rows = [(size, vector(*pair)) for size, pair in sorted(SMALL.items())]
    rows += [(len(pair[0]), vector(*pair)) for pair in REPEATS]
    rows += [(size, vector(*pair)) for size, pair in KNOWN]
    rows.append((7, vector(*SEVEN)))
    return rows


def brute_row(size, width):
    """Independent power-sum-signature enumeration for the small cells."""
    groups = {}
    for candidate in combinations_with_replacement(range(width), size):
        key = tuple(sum(a ** k for a in candidate) for k in range(1, size))
        groups.setdefault(key, []).append(candidate)
    out = []
    for matches in groups.values():
        if matches[0][0] == 0:
            out += [(matches[0], other) for other in matches[1:]]
    return sorted(out)


def main():
    started = time.time()
    assert forced_prime_powers() == (2, 3, 4, 5, 7)
    assert moduli(11) == MODULI
    F = forced_polynomial()
    assert len(F) - 1 == 82
    span_bound = len(F) - 1
    height_bound = (span_bound + 1) // 2
    assert height_bound == 41
    required_constant = 2**8 * 3**4 * 5**3 * 7**2 * 11 * 13 * 17 * 19

    path_rows = []
    for size, v in known_paths():
        alive = path(size, v, moduli(size))
        path_rows.append({"size": size, "width": len(v), "alive": alive})
    assert all(row["alive"] for row in path_rows)
    assert len(path_rows) == 16

    brute_cells = []
    for size, width in CELLS:
        walked = sorted(form(v) for v in Walk(size, width, moduli(size)).run().found)
        brute = brute_row(size, width)
        assert walked == brute
        brute_cells.append({"size": size, "width": width,
                            "forms": len(walked), "matches_brute": True})

    size_eight_walk = Walk(8, 56, moduli(8)).run()
    size_eight_forms = sorted(form(v) for v in size_eight_walk.found)
    assert len(size_eight_forms) == 1 and span(size_eight_forms[0]) == 50

    size_eleven = []
    for width, expected_children in WIDTH_COUNTS.items():
        before = time.time()
        walk = Walk(11, width, MODULI).run()
        assert walk.children == expected_children
        assert not walk.found
        assert all(read_back(11, v, MODULI) for v in walk.found)
        size_eleven.append({
            "width": width,
            "maximum_span_covered": width - 1,
            "children": walk.children,
            "matches_external_record": walk.children == expected_children,
            "ideal_solutions": len(walk.found),
            "seconds": time.time() - before,
        })

    result = {
        "scope": "General asymmetric multisets; exact small controls through span 107",
        "not_claimed": [
            "No size-11 solution found",
            "No universal nonexistence claim",
            "The external span-249 run was not reproduced",
            "No Lean formalization was produced",
        ],
        "required_constant_divisor": required_constant,
        "required_constant_factorization": "2^8*3^4*5^3*7^2*11*13*17*19",
        "norm_forced_prime_powers": forced_prime_powers(),
        "cyclotomic_indices": INDICES,
        "class_moduli": MODULI,
        "forced_polynomial_degree": len(F) - 1,
        "general_span_lower_bound": span_bound,
        "general_height_lower_bound": height_bound,
        "known_path_controls": path_rows,
        "brute_force_cells": brute_cells,
        "size_8_positive_control": {
            "children": size_eight_walk.children,
            "spans": [span(pair) for pair in size_eight_forms],
        },
        "size_11_observed_walks": size_eleven,
        "external_algorithm_source": "https://antonlebed.com/code/l1walk.py",
        "external_l1walk_sha256": "048563cf3281da98e0a467d601d8053db8ce795d41f2735c04e0600380f4a736",
        "elapsed_seconds": time.time() - started,
    }
    output = Path(__file__).with_name("pte_m11_asymmetric_results.json")
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "general_span_lower_bound": span_bound,
        "general_height_lower_bound": height_bound,
        "known_paths_alive": "16/16",
        "brute_cells_matched": "5/5",
        "size_11_observed_walks": size_eleven,
        "elapsed_seconds": result["elapsed_seconds"],
        "receipt": output.name,
    }, indent=2))


if __name__ == "__main__":
    main()
