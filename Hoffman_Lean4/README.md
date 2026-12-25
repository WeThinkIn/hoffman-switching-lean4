# Hoffman in Lean 4

[Repository overview](../README.md) · [Zenodo preprint](https://zenodo.org/records/25594660) · [English guide](READING_GUIDE.md) · [中文导读](Review/REVIEW_GUIDE.zh-CN.md) · [Full reproduction](REPRODUCE.md)

For a self-contained statement using characteristic roots, open [`HoffmanRoots.byRoots`](HoffmanRoots.lean#L38-L96). For the same claim with the two sets of candidates named once, open [`HoffmanReview.hoffman`](Review/Lean/ReviewStatement.lean#L136-L146). For the explicit upper bound obtained from the sparse decomposition, read [`fromDecomposition`](Review/Lean/ReviewDerivation.lean#L53-L66).

## Three import roots

| Import | What it provides |
| --- | --- |
| [`GoalRoot`](Lean/GoalRoot.lean) | Original library of 54 mathematical modules plus its import root |
| [`AllProofs`](AllProofs.lean) | The library and nine original mathematical applications |
| [`ReviewRoot`](Review/Lean/ReviewRoot.lean) | The complete original development and all new mathematical interfaces |

Open the **repository root** in your editor. The single [Lake configuration](../lakefile.toml) exposes all three roots. This avoids separate dependency downloads. After `lake build`, check [tests/Contracts.lean](tests/Contracts.lean) for short examples of using the proof in another file.

## What to read

| Path | Contents |
| --- | --- |
| [READING_GUIDE.md](READING_GUIDE.md) | Quantifiers, notation, local inertia, the algorithm and exact threshold tests |
| [THEOREM_INDEX.md](THEOREM_INDEX.md) | English and Chinese descriptions and exact source ranges of 150 selected theorems |
| [PROOFS.md](PROOFS.md) | Guide accompanying the archived supplement, retained verbatim |
| [Lean/](Lean/) · [examples/](examples/) | Original mathematical sources, proof clients and small computations |
| [Review/](Review/) | Additional Lean proofs, mathematical correspondence, definition index and offline reader |
| [publication/](publication/) | Exact original code ZIP and versioned preprint link |
| [metadata/](metadata/) | Original digests and module groups with their selected endpoints |
| [dependencies/](dependencies/) | Locked third-party Git source snapshots, nine licenses and restoration details |
| [scripts/](scripts/) · [tests/](tests/) | Reproducible rebuild, comparison of proof terms, downstream and executable checks |
| [verification/](verification/) | Recorded scope, compiled declarations and independent comparison |

## Verification

From the parent directory of this README, the repository root, run

~~~sh
python3 -B Hoffman_Lean4/scripts/reproduce.py --offline --fresh
~~~

For inventory checks without Lean, use `--files-only` by itself. See [REPRODUCE.md](REPRODUCE.md) for prerequisites, resource notes and the original standalone verifier. The main theorem applies to every allowed finite order. Computation on small examples illustrates the statement and is independent of the proof of the general case.
