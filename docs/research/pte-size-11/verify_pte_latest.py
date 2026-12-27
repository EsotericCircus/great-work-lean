def symmetric(values):
    return sorted(values + [-x for x in values])


def psum(values, order):
    return sum(x ** order for x in values)


CASES = [
    (
        "m10 Letac/Smyth",
        symmetric([99, 100, 188, 301, 313]),
        symmetric([71, 131, 180, 307, 308]),
        10,
        56872727036080091136000,
    ),
    (
        "m10 second classic",
        symmetric([103, 189, 366, 452, 515]),
        symmetric([18, 245, 331, 471, 508]),
        10,
        None,
    ),
    (
        "m12 classic",
        symmetric([22, 61, 86, 127, 140, 151]),
        symmetric([35, 47, 94, 121, 146, 148]),
        12,
        809283534716112648192000,
    ),
]

for name, a, b, seam, expected_gap in CASES:
    lower = [(k, psum(a, k) - psum(b, k)) for k in range(1, seam)]
    assert all(delta == 0 for _, delta in lower), (name, lower)
    gap = psum(a, seam) - psum(b, seam)
    print(f"{name}: sizes {len(a)}/{len(b)}; agreement 1..{seam - 1}; gap({seam}) = {gap}")
    if expected_gap is not None:
        assert gap == expected_gap, (name, gap, expected_gap)
        print(f"  posted gap matches: {expected_gap}")
    assert gap != 0
    assert len(set(a)) == len(a) and len(set(b)) == len(b) and set(a) != set(b)

print("ALL CHECKS PASS — exact Python integers, independent implementation")
