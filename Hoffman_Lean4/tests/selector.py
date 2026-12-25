#!/usr/bin/env python3
"""Compare the two Lean selectors with a direct loop-and-maximum implementation."""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path
import random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
LEAN = ["lake", "env", "lean", "--run"]
COMMAND = LEAN + ["Hoffman_Lean4/Select.lean"]
READABLE = LEAN + ["Hoffman_Lean4/tests/ReadableBatch.lean"]


def reference(matrix):
    """Charge entry queries by the formula, without simulating incumbent rescans."""
    n = len(matrix)
    cost = 0

    def majority(row, active):
        plus = [j for j in active if matrix[row][j] == 1]
        minus = [j for j in active if matrix[row][j] == -1]
        return (1, plus) if len(plus) >= len(minus) else (-1, minus)

    active = list(range(n))
    record = {1: [], -1: []}
    for _ in range(n.bit_length()):
        if not active:
            break
        x, *rest = active
        cost += len(rest)
        sign, kept = majority(x, rest)
        record[sign].append(x)
        active = kept[:(len(rest) + 1) // 2]

    active = max(record.values(), key=len)  # +1 comes first on a tie.
    rounds = (len(active).bit_length() - 1) // 2
    for _ in range(rounds):
        # Python's max keeps the first maximizing row.
        def minority(x):
            pos = sum(matrix[x][j] == 1 for j in active)
            return min(pos, len(active) - pos)

        winner = max(range(n), key=minority)
        cost += (2 * n + 1) * len(active)
        active = majority(winner, active)[1][:(len(active) + 1) // 2]

    cost += n * len(active)
    signs = [majority(x, active)[0] for x in range(n)]
    return {"n": n, "queries": cost, "signs": signs}


def symmetric(n, bits):
    rows = [[0] * n for _ in range(n)]
    for (x, y), b in zip(itertools.combinations_with_replacement(range(n), 2), bits):
        rows[x][y] = rows[y][x] = b
    return rows


def cases(limit=4):
    for n in range(1, limit + 1):
        for bits in itertools.product((-1, 1), repeat=n * (n + 1) // 2):
            yield symmetric(n, bits)
    rng = random.Random(1974)
    for n in (5, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128):
        if n <= limit:
            continue
        yield symmetric(n, itertools.repeat(1))
        yield symmetric(n, itertools.repeat(-1))
        for _ in range(3):
            yield symmetric(n, (rng.choice((-1, 1)) for _ in range(n * (n + 1) // 2)))


def batch(command, data):
    result = subprocess.run(command, cwd=ROOT, input=data, capture_output=True, text=True)
    if result.returncode:
        raise ValueError(f"Batch failed: {result.stderr}\n{result.stdout[:1000]}")
    return json.loads(result.stdout)


def compare(limit=4):
    inputs = list(cases(limit))
    data = json.dumps(inputs, separators=(",", ":"))
    original = batch(COMMAND + ["--batch"], data)
    readable = batch(READABLE, data)
    if not len(original) == len(readable) == len(inputs):
        raise ValueError("Incomplete batch result")
    for j, (a, old, new) in enumerate(zip(inputs, original, readable)):
        want = reference(a)
        if old != want or new != want or want["queries"] > 12 * len(a) * len(a).bit_length():
            raise ValueError(f"Case {j} of order {len(a)}: Python {want}, original {old}, review {new}")
    invalid = [([], "positive order"), ([[1, 1]], "square"),
               ([[0]], "only -1 and 1"), ([[1, -1], [1, 1]], "symmetric")]
    for a, reason in invalid:
        response = subprocess.run(COMMAND, input=json.dumps(a), cwd=ROOT,
                                  capture_output=True, text=True)
        if response.returncode != 1 or reason not in response.stderr:
            raise ValueError(f"Missing rejection of {a}: {response.stderr}")
    return {f"exhaustive_orders_1_to_{limit}": sum(len(a) <= limit for a in inputs),
            "larger_examples": sum(len(a) > limit for a in inputs),
            "implementations": ["original_lean", "reading_lean", "python"],
            "invalid_inputs_rejected": len(invalid)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through-five", action="store_true",
                        help="Include all 32,768 symmetric sign matrices of order 5")
    args = parser.parse_args()
    try:
        print(json.dumps(compare(5 if args.through_five else 4), sort_keys=True))
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
