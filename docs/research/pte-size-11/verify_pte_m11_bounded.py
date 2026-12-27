"""Small, pre-registered PTE size-11 instrument check.

Scope fixed before running:
1. Verify two published local controls modulo 23 and 29 for moments 1..10.
2. Enumerate every 11-element subset A of [-12,12]\\{0}, set B=-A, and
   test the odd moments 1,3,5,7,9 with exact Python integers.
3. Count a global solution only when A and B are disjoint as sets.

This is not a search for a new record and says nothing about asymmetric
solutions, repeated entries, height > 12, or universal existence.
"""

from itertools import combinations
from math import comb, prod
from pathlib import Path
import json
import time

ODD_MOMENTS = (1, 3, 5, 7, 9)
HEIGHT = 12
VALUES = tuple(range(-HEIGHT, 0)) + tuple(range(1, HEIGHT + 1))
EXPECTED_CANDIDATES = comb(24, 11)


def check_local_control(p, expected_a, generator=None):
    if generator is None:
        a = list(expected_a)
    else:
        a = []
        value = 1
        for _ in range(11):
            a.append(value)
            value = value * generator % p
        assert sorted(a) == sorted(expected_a)
    b = [(-value) % p for value in a]
    assert len(a) == 11
    assert set(a).isdisjoint(b)
    differences = [sum(x**k for x in a) - sum(x**k for x in b) for k in range(1, 11)]
    assert all(value % p == 0 for value in differences)
    constant = -2 * prod(a)
    assert constant % p != 0
    return {
        "p": p,
        "A": a,
        "B_sorted": sorted(b),
        "moment_differences_mod_p": [value % p for value in differences],
        "C_mod_p": constant % p,
        "A_and_B_disjoint": True,
    }


def run():
    started = time.perf_counter()
    controls = [
        check_local_control(
            23,
            [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18],
            generator=2,
        ),
        check_local_control(
            29,
            [1, 1, 1, 15, 19, 21, 21, 22, 23, 25, 25],
        ),
    ]

    powers = {k: {a: a**k for a in VALUES} for k in ODD_MOMENTS}
    tested = 0
    survivors = {str(k): 0 for k in ODD_MOMENTS}
    solutions = []
    overlapping_moment_matches = 0

    for a in combinations(VALUES, 11):
        tested += 1
        for k in ODD_MOMENTS:
            if sum(powers[k][x] for x in a) != 0:
                break
            survivors[str(k)] += 1
        else:
            b = tuple(-x for x in a)
            if set(a).isdisjoint(b):
                solutions.append({"A": a, "B": b})
            else:
                overlapping_moment_matches += 1

    assert tested == EXPECTED_CANDIDATES == 2_496_144
    elapsed = time.perf_counter() - started
    return {
        "scope": {
            "size": 11,
            "degree": 10,
            "height": HEIGHT,
            "entries": "distinct nonzero integers in A; B=-A",
            "expected_candidates": EXPECTED_CANDIDATES,
            "tested_moments": list(ODD_MOMENTS),
            "excluded": [
                "asymmetric solutions",
                "repeated entries",
                "height greater than 12",
                "universal existence or nonexistence",
            ],
        },
        "local_controls": controls,
        "enumeration": {
            "tested": tested,
            "survivors_through_each_odd_moment": survivors,
            "disjoint_solutions": solutions,
            "overlapping_moment_matches_not_pte_solutions": overlapping_moment_matches,
        },
        "elapsed_seconds": elapsed,
    }


if __name__ == "__main__":
    results = run()
    output = Path(__file__).with_name("pte_m11_bounded_results.json")
    output.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))
