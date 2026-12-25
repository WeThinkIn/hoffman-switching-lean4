#!/usr/bin/env python3
"""Compare the Lean CLI with a direct loop-and-maximum reading of the selection rule."""

from __future__ import annotations

import itertools
import json
from pathlib import Path
import random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
COMMAND = ["lake", "env", "lean", "--run", "Hoffman_Lean4/Select.lean"]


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


def cases():
    for n in range(1, 5):
        for bits in itertools.product((-1, 1), repeat=n * (n + 1) // 2):
            yield symmetric(n, bits)
    rng = random.Random(1974)
    for n in (5, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128):
        yield symmetric(n, itertools.repeat(1))
        yield symmetric(n, itertools.repeat(-1))
        for _ in range(3):
            yield symmetric(n, (rng.choice((-1, 1)) for _ in range(n * (n + 1) // 2)))


def compare():
    inputs = list(cases())
    result = subprocess.run(COMMAND + ["--batch"], cwd=ROOT, check=True,
                            input=json.dumps(inputs, separators=(",", ":")),
                            capture_output=True, text=True)
    outputs = json.loads(result.stdout)
    if len(outputs) != len(inputs):
        raise ValueError("Incomplete batch result")
    for j, (a, got) in enumerate(zip(inputs, outputs)):
        want = reference(a)
        if got != want or got["queries"] > 12 * len(a) * len(a).bit_length():
            raise ValueError(f"Case {j} of order {len(a)}: expected {want}, received {got}")
    invalid = [([], "positive order"), ([[1, 1]], "square"),
               ([[0]], "only -1 and 1"), ([[1, -1], [1, 1]], "symmetric")]
    for a, reason in invalid:
        response = subprocess.run(COMMAND, input=json.dumps(a), cwd=ROOT,
                                  capture_output=True, text=True)
        if response.returncode != 1 or reason not in response.stderr:
            raise ValueError(f"Missing rejection of {a}: {response.stderr}")
    return {"exhaustive_orders_1_to_4": sum(len(a) <= 4 for a in inputs),
            "larger_examples": sum(len(a) > 4 for a in inputs),
            "invalid_inputs_rejected": len(invalid)}


if __name__ == "__main__":
    try:
        print(json.dumps(compare(), sort_keys=True))
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
