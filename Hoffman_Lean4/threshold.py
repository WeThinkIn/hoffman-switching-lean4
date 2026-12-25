#!/usr/bin/env python3
"""Exact, small-order checks of the threshold criterion. No floating point."""
from fractions import Fraction
from itertools import product
import json
from pathlib import Path


def negative_count(a):
    """Inertia by congruence, using scalar or invertible 2 by 2 pivots."""
    a = [list(map(Fraction, row)) for row in a]
    negatives = 0
    while a:
        indices = range(len(a))
        p = next((i for i in indices if a[i][i]), None)
        if p is not None:
            # Split off the nonzero scalar pivot.
            d = a[p][p]
            negatives += int(d < 0)
            rest = [i for i in indices if i != p]
            a = [[a[i][j] - a[i][p]*a[p][j]/d for j in rest] for i in rest]
            continue
        pair = next(((i, j) for i in indices for j in range(i) if a[i][j]), None)
        if pair is None:
            return negatives
        # All diagonals vanish. The block [[0,d],[d,0]] has one negative root.
        p, q = pair
        d = a[p][q]
        negatives += 1
        rest = [i for i in indices if i != p and i != q]
        a = [[a[i][j] - (a[i][p]*a[q][j] + a[i][q]*a[p][j])/d
              for j in rest] for i in rest]
    return negatives


def solve(a, s):
    """Return one rational solution or None. Free coordinates are set to zero."""
    n = len(a)
    rows = [list(map(Fraction, row)) + [Fraction(b)] for row, b in zip(a, s)]
    pivots = []
    for j in range(n):
        r = len(pivots)
        pivot = next((i for i in range(r, n) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        rows[r] = [x/rows[r][j] for x in rows[r]]
        for i in range(n):
            if i != r and rows[i][j]:
                factor = rows[i][j]
                rows[i] = [x - factor*y for x, y in zip(rows[i], rows[r])]
        pivots.append(j)
    if any(row[-1] for row in rows[len(pivots):]):
        return None
    y = [Fraction(0)] * n
    for i, j in enumerate(pivots):
        y[j] = rows[i][-1]
    return y


def passes(a, count, s, i):
    """Trial at one-based index i, with a = t I - R and count = inertia_-(a)."""
    if count != i - 1:
        return count < i - 1
    y = solve(a, s)
    return y is not None and sum(x*b for x, b in zip(y, s)) <= 1


def trial(r, t, i):
    """Enumerate all signs and compare with direct inertia of the updated form."""
    n = len(r)
    if not 1 <= i <= n or any(len(row) != n for row in r):
        raise ValueError("Check the index and dimension")
    if any(r[x][y] != r[y][x] or r[x][y] not in (-1, 1)
           for x in range(n) for y in range(n)):
        raise ValueError("Expected a symmetric sign matrix")
    a = [[(Fraction(t) if x == y else 0) - r[x][y]
          for y in range(n)] for x in range(n)]
    count = negative_count(a)
    wins = 0
    for s in product((-1, 1), repeat=n):
        result = passes(a, count, s, i)
        updated = [[a[x][y] - s[x]*s[y] for y in range(n)] for x in range(n)]
        if result != (negative_count(updated) < i):
            raise AssertionError((t, i, s))
        wins += result
    return wins


def check():
    r = json.loads((Path(__file__).resolve().parent / "examples/cycle5.json").read_text())
    levels = [1, Fraction(1074803154045, 10**12), Fraction(1074803154055, 10**12), 2]
    counts = [trial(r, t, 3) for t in levels]
    if counts != [0, 0, 10, 30]:
        raise AssertionError(counts)
    # Singular, consistent case. The vector (1,-1) solves the system up to scale.
    if trial([[-1, 1], [1, -1]], 0, 1) != 2:
        raise AssertionError("Zero threshold")
    print(f"Five-cycle threshold counts {counts}. The singular two-by-two test passed.")


if __name__ == "__main__":
    check()
