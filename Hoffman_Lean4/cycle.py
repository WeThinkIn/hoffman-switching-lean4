#!/usr/bin/env python3
"""Check the five-cycle table by integer arithmetic, independent of Lean."""
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer_det(a):
    """Leibniz formula, including det of the empty matrix."""
    n = len(a)
    total = 0
    for perm in permutations(range(n)):
        inv = sum(perm[i] > perm[j] for i, j in combinations(range(n), 2))
        term = (-1) ** inv
        for i, j in enumerate(perm):
            term *= a[i][j]
        total += term
    return total


def polynomial(a):
    """Coefficients in descending powers, via sums of principal minors."""
    return tuple((-1)**k * sum(
        integer_det([[a[x][y] for y in subset] for x in subset])
        for subset in combinations(range(len(a)), k))
        for k in range(len(a) + 1))


def expand(*factors):
    p = [1]
    for q in factors:
        out = [0] * (len(p) + len(q) - 1)
        for i, v in enumerate(p):
            for j, w in enumerate(q):
                out[i+j] += v * w
        p = out
    return tuple(p)


def check():
    r = json.loads((Path(__file__).resolve().parent / "examples/cycle5.json").read_text())
    require(r == [[-1 if (i-j) % 5 in (1, 4) else 1 for j in range(5)]
                  for i in range(5)], "Incorrect input")
    q = (1, -2, -4)
    g = (1, -8, 0, 8)
    expected = {
        (5, 0): (2, expand((1, -6), q, q)),
        (3, 2): (10, expand((1, -2), (1, -6, -4), q)),
        (1, 2): (10, expand((1, -2), (1, -6, 4), q)),
        (1, 4): (10, expand(g, q)),
    }
    require(polynomial(r) == expand((1, -1), q, q), "Input polynomial")
    seen = {key: 0 for key in expected}
    for s in product((-1, 1), repeat=5):
        c = sum(s[j] != s[(j+1) % 5] for j in range(5))
        key = abs(sum(s)), c
        a = [[r[i][j] + s[i]*s[j] for j in range(5)] for i in range(5)]
        w = sum(r[i][j]*s[i]*s[j] for i in range(5) for j in range(5))
        require(w == sum(s)**2 - 20 + 8*c, f"Pairing for {s}")
        require(polynomial(a) == expected[key][1], f"Polynomial for {s}")
        seen[key] += 1
    require(seen == {k: v[0] for k, v in expected.items()}, "Class sizes")
    def cubic(t):
        return t**3 - 8*t**2 + 8
    left = Fraction(1074803154045, 10**12)
    right = Fraction(1074803154055, 10**12)
    require(Fraction(16, 15) < left < right < 2, "Invalid interval")
    for a, b in [(-1, 0), (left, right), (7, 8)]:
        require(cubic(a)*cubic(b) < 0, f"Cubic signs on {a}, {b}")
    print("Verified the input, 32 updates in four classes and three disjoint cubic intervals.")


if __name__ == "__main__":
    check()

