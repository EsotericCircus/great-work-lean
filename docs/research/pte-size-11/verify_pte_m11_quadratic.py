"""Exact verification of the two published size-11 real-quadratic PTE witnesses.

An element is stored as (r, s), meaning r + s*t. For t^2 = u*t + v,
multiplication uses (r+s*t)(x+y*t) = (r*x+v*s*y) + (r*y+s*x+u*s*y)*t.
All arithmetic therefore remains exact Python integer arithmetic.
"""

from pathlib import Path
import json


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def neg(a):
    return (-a[0], -a[1])


def mul(a, b, u, v):
    r, s = a
    x, y = b
    return (r * x + v * s * y, r * y + s * x + u * s * y)


def power(a, exponent, u, v):
    result = (1, 0)
    for _ in range(exponent):
        result = mul(result, a, u, v)
    return result


def moment_sum(values, order, u, v):
    result = (0, 0)
    for value in values:
        result = add(result, power(value, order, u, v))
    return result


def check_case(name, polynomial, u, v, labels, values):
    assert len(labels) == len(values) == 11
    assert len(set(values)) == 11
    b = [neg(value) for value in values]
    assert set(values).isdisjoint(b)
    differences = []
    for order in range(1, 11):
        moment_a = moment_sum(values, order, u, v)
        moment_b = moment_sum(b, order, u, v)
        differences.append(
            {
                "order": order,
                "A_minus_B": add(moment_a, neg(moment_b)),
            }
        )
    assert all(item["A_minus_B"] == (0, 0) for item in differences)
    return {
        "name": name,
        "minimal_polynomial": polynomial,
        "A_labels": labels,
        "A_coordinates": values,
        "B": "-A",
        "A_and_B_disjoint": True,
        "moment_differences": differences,
        "arithmetic": "exact integers in Q(t), represented as r+s*t",
    }


CASE_ALPHA = check_case(
    "A1",
    "t^2 + 163*t - 8 = 0",
    -163,
    8,
    [
        "-95", "-68-alpha", "-52", "-48", "-13", "-9",
        "30", "34", "61", "65", "95+alpha",
    ],
    [
        (-95, 0), (-68, -1), (-52, 0), (-48, 0), (-13, 0), (-9, 0),
        (30, 0), (34, 0), (61, 0), (65, 0), (95, 1),
    ],
)

CASE_BETA = check_case(
    "A2",
    "t^2 - 633*t + 30 = 0",
    633,
    -30,
    [
        "-589", "-546+beta", "-363", "-185", "-170", "41",
        "87-beta", "234", "355", "548", "588",
    ],
    [
        (-589, 0), (-546, 1), (-363, 0), (-185, 0), (-170, 0), (41, 0),
        (87, -1), (234, 0), (355, 0), (548, 0), (588, 0),
    ],
)

results = {
    "scope": "Two published size-11 symmetric real-quadratic PTE witnesses",
    "orders_checked": list(range(1, 11)),
    "cases": [CASE_ALPHA, CASE_BETA],
    "integer_solution_claimed": False,
}

if __name__ == "__main__":
    output = Path(__file__).with_name("pte_m11_quadratic_results.json")
    output.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))
