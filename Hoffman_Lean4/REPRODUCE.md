# Reproducing the Lean 4 proof

[Overview](../README.md) · [What is verified](verification/README.md) · [Review edition](Review/Reproduce.md) · [Source provenance](metadata/README.md)

Run the commands below **from the repository root**, the directory with [lakefile.toml](../lakefile.toml). A downloaded source ZIP works without the repository's Git history. Put each independent build in a new directory. The proof has no model or service dependency.

### Get the verified version

The [GitHub release](https://github.com/WeThinkIn/hoffman-switching-lean4/releases/tag/local-lean4331-reproduction-20261225) supplies the source archive, the standalone bilingual reader, a Git bundle, the JSON verification report and a checksum list. Download the five assets together to check the files before extracting them. Use the named ZIP below for this comparison. GitHub also generates its own archives with different directory names.

~~~sh
sha256sum -c hoffman-switching-lean4-SHA256SUMS.txt
python3 -m zipfile -e hoffman-switching-lean4.zip .
cd hoffman-switching-lean4
~~~

For an offline checkout with the Git history, run `git clone hoffman-switching-lean4.bundle hoffman-switching-lean4` in a fresh directory instead. For just the mathematics, download the [single HTML file](https://github.com/WeThinkIn/hoffman-switching-lean4/releases/download/local-lean4331-reproduction-20261225/hoffman-switching-lean4-Reader.html) and open it locally.

## 1. Prepare the tools

Use Git, Python 3.10 or newer, and a native Lean toolchain with Lake and `leanchecker`. Only the Python standard library is used. This procedure has been tested on x86-64 Linux. On Windows, a Linux filesystem inside WSL is a suitable way to preserve executable bits and symbolic links in the upstream trees.

Install [Elan](https://lean-lang.org/install/) and the pinned toolchain **before** disconnecting the network.

~~~sh
elan toolchain install leanprover/lean4:v4.33.1
lean --version
lake --version
git --version
python3 --version
~~~

The [toolchain](../lean-toolchain) selects Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The [Lake lock](../lake-manifest.json) pins Mathlib v4.33.1 at `0df444a360eaa60ab8c11dca51a86af692955474` and eight other packages. Keep the lock unchanged. No toolchain binaries are bundled.

## 2. Choose a check

| Goal | Command |
| --- | --- |
| Inspect digests, archived files, package pins and reading material without Lean | `python3 -B Hoffman_Lean4/scripts/reproduce.py --files-only` |
| Restore offline sources, build, audit declarations and run examples | `python3 -B Hoffman_Lean4/scripts/reproduce.py --offline` |
| Also compare a separate build of the supplement and replay the full proof | `python3 -B Hoffman_Lean4/scripts/reproduce.py --offline --fresh` |
| Use ordinary Lake dependency resolution with network access | `python3 -B Hoffman_Lean4/scripts/reproduce.py --fresh` |

**Recommended independent check** in a new source directory with the toolchain installed

~~~sh
python3 -B Hoffman_Lean4/scripts/reproduce.py --offline --fresh \
  --report local-reports/verification.json
~~~

The last line of a successful run is `All requested checks passed.` The report destination must be new. A second run can omit `--report` or choose a different filename. The report includes the root inventory digest and identifies the exact 78 mathematical inputs, which modules were compiled this time and whether pre-existing local or dependency build directories were found.

- `--offline` restores the nine [Git source packs](dependencies/README.md) into `.lake/packages` and runs `lake --no-cache build`. It disables remote Git transports and Lake's cache download. It can reuse already built objects in that workspace. An existing package tree must pass validation and is never replaced automatically.
- `--fresh` builds the 65 original modules again in a separate temporary directory. Only Lean and third-party library objects are shared. It compares the original and current types and bodies, then runs `lake env leanchecker --fresh --verbose ReviewRoot`. A fresh replay starts from an empty Lean environment. Use a new extraction as well to ensure **all** dependencies build from source.
- `--verbose` prints Lake's build log. The independent rebuild uses up to six simultaneous Lean processes by default. Control it with `--workers 2`. Setting `LEAN_NUM_THREADS=4` before the command also limits Lake's parallelism. Leave several GiB free beyond the toolchain for sources, objects and temporary files. The test build used about 3.8 GiB in `.lake`. Replay may be quiet for several minutes.
- `--files-only` works with Python alone. It confirms agreement with the included digests. Obtain the code through a trusted channel if you also need assurance about authorship. Digests do not sign the release.

## 3. Check a particular claim

The following commands can be used manually. The first two suffice to prepare an offline workspace. With a normal networked checkout you can instead run `lake build`.

~~~sh
python3 -B Hoffman_Lean4/scripts/restore.py
lake --no-cache build
lake env lean Hoffman_Lean4/Audit.lean
lake env lean Hoffman_Lean4/CheckModules.lean
lake env lean Hoffman_Lean4/scripts/ClientAudit.lean
lake env lean Hoffman_Lean4/Review/scripts/ReviewAudit.lean
lake env lean Hoffman_Lean4/tests/Contracts.lean
lake env lean Hoffman_Lean4/tests/Finite.lean
~~~

The first example in [Contracts.lean](tests/Contracts.lean) uses `HoffmanReview.hoffman` at the exact root-based statement of the preprint. The next three examples recover the original explicit majorant, simultaneous bound and fixed-parameter program. Two more reconstruct the original finite-alphabet and grid decompositions, including both row bounds. For the source behind a specific claim use the [theorem index](THEOREM_INDEX.md).

~~~sh
python3 -B Hoffman_Lean4/scripts/rebuild_baseline.py
python3 -B Hoffman_Lean4/scripts/build_indices.py
lake env leanchecker --fresh --verbose ReviewRoot
~~~

The corresponding smaller replay targets are `GoalRoot` for the core and `AllProofs` for the original library with the nine mathematical applications. Supply the target explicitly. Running a replay alone does not run the signature probes, comparison or executable examples.

## 4. Run the selector

~~~sh
lake env lean --run Hoffman_Lean4/Select.lean < Hoffman_Lean4/examples/cycle5.json
lake env lean --run Hoffman_Lean4/IndexedExample.lean
lake env lean Hoffman_Lean4/examples/BoundParts.lean
python3 -B Hoffman_Lean4/cycle.py
python3 -B Hoffman_Lean4/threshold.py
python3 -B Hoffman_Lean4/tests/selector.py
python3 -B Hoffman_Lean4/tests/selector.py --through-five
~~~

The first command accepts a JSON square array of integer signs with positive order and symmetric entries. Add `--batch` after `Select.lean` to pass an array of such matrices. The five-cycle output, up to key order, is

~~~json
{"n":5,"queries":15,"signs":[1,1,1,1,-1]}
~~~

The selected signs give third eigenvalue 2. The optimum signs `[1,-1,1,-1,1]` give a value strictly between 1.074803154045 and 1.074803154055. The two Python scripts use integer polynomials and rational arithmetic to check the cycle and the singular threshold criterion. For the 32 vectors, the counts at 1, the two isolating endpoints and 2 are respectively 0, 0, 10 and 30.

The indexed example constructs the entries by a function at order 32,768. It returns all positive signs in 1,769,479 queries. The bound counts calls to the Boolean entry function, including repeats. Dense input validation, JSON handling and elapsed time are outside the model. `BoundParts.lean` evaluates only small parts of the integer estimates. The selector works without evaluating the rapidly growing bound.

The last two commands compare three implementations, the [original program](Select.lean), the [finite-iteration version](tests/ReadableBatch.lean) and an independent Python implementation. The smaller run covers all 1,098 symmetric sign matrices of orders 1–4 and 55 larger inputs. The `--through-five` option adds all $2^{15}$ order-five matrices to the exhaustive part and uses 50 larger cases. Both commands check the rejection of four invalid inputs by the original CLI. The extended comparison is included with `--fresh`.

**Optional control experiments.** After building, use the following commands to test the verifier itself.

~~~sh
python3 -B Hoffman_Lean4/tests/test_reproduction.py -v
python3 -B Hoffman_Lean4/tests/test_preservation.py -v
~~~

The first suite is included in the inventory checks. The second compiles valid variants of original declarations in temporary directories to verify that the structural comparison detects changes even when the type still elaborates and the mathematical result is unaffected.

## 5. Reproduce Appendix B exactly as distributed

The [archived supplement](publication/README.md) contains its original Lake project and verifier. It can also be used on its own. This optional path uses normal Lake package resolution and may require network access. Start in the repository root. The subshell keeps the separate Lake project outside this checkout.

~~~sh
original=$(mktemp -d)
python3 -m zipfile -e Hoffman_Lean4/publication/hoffman-journal-lean4.zip "$original"
(
  cd "$original/hoffman-supplement" || exit 1
  python3 -B verify.py --files-only
  python3 -B verify.py --fresh
)
~~~

The original `verify.py` checks 60 library signatures and 87 axiom reports, then replays `AllProofs` in fresh mode. For a network-free comparison use the recommended command in section 2. The repository verifier handles the additional review proofs and rebuilds the original mathematical modules directly from this same ZIP.

## If a check fails

- **Wrong toolchain.** Run `lean --version` from the repository root. Check for an Elan override and ensure the pinned release is installed before going offline.
- **Partial package checkout.** The installer stops on modified tracked files, missing packages or a mismatched revision. Preserve that directory and start in a fresh extraction, especially after an interrupted network download.
- **Changed inventory.** Use `sha256sum -c SHA256SUMS` from the root to locate changes. Keep edits in a working copy separate from the released version. See [contribution guidance](../CONTRIBUTING.md) for intentional updates.
- **Memory pressure.** Try `LEAN_NUM_THREADS=4 python3 -B Hoffman_Lean4/scripts/reproduce.py --offline --fresh --workers 2` on Linux. Reusing a previous build can save time. The report records reuse.
- **A specific claim is in doubt.** Follow [the map](Review/FormalizationMapping.md), read the full Lean type and check the corresponding source. Record the revision, commands, platform and first failing output in a reproducible report.
