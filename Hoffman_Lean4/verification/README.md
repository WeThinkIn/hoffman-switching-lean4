# Verification evidence

[Reproduce](../REPRODUCE.md) · [Original files](../metadata/README.md) · [Review edition](../Review/verification/README.md) · [Preprint](https://zenodo.org/records/25594660)

The three layers of evidence answer different questions. File hashes check which sources were used. The preservation comparison checks the compiled mathematics of the original development. A fresh kernel replay checks the Lean declarations in the full import closure of the new root.

The [release report](ReleaseBuild.json) is a byte-for-byte copy of the [GitHub asset](https://github.com/WeThinkIn/hoffman-switching-lean4/releases/download/local-lean4331-reproduction-20261225/hoffman-switching-lean4-verification.json). It covers the [tagged distribution](https://github.com/WeThinkIn/hoffman-switching-lean4/releases/tag/local-lean4331-reproduction-20261225) at [`becdbf4`](https://github.com/WeThinkIn/hoffman-switching-lean4/commit/becdbf4d2371d45b6624652613d6d63666324ba7). This run built all 78 project modules and their dependencies without network access or existing build objects. The three selector implementations agreed on all 33,916 inputs. The full comparison and replay passed.

The following documentation revision adjusts the way GitHub renders formulas and adds this report to the repository. The Lean sources, dependency snapshots, executable checks and standalone reader are identical to the release. Compare the report's `root_inventory_sha256` with `sha256sum SHA256SUMS` **inside the tagged ZIP**. In a newer Git checkout, use the following commands to inspect the original inventory and review any changes.

~~~sh
git show local-lean4331-reproduction-20261225:SHA256SUMS | sha256sum
git diff --name-status local-lean4331-reproduction-20261225 HEAD
~~~

| Record | What to inspect |
| --- | --- |
| [ReleaseBuild.json](ReleaseBuild.json) | Published distribution, full source build, exact comparison totals, expanded selector checks and kernel replay |
| [ColdBuild.json](ColdBuild.json) | Toolchain, pinned revisions, input hashes, empty build directories, recompiled modules, checked examples and replay result |
| [Preservation.json](Preservation.json) | Structural type and body comparisons for each of the 65 original modules |
| [Declarations.json](Declarations.json) | Module imports and counts, source spans and transitive axiom dependencies for the 150 selected statements |
| [StatementDefinitions.json](../Review/verification/StatementDefinitions.json) | Local definition graph for the statements with references at the external boundary |
| [OriginalSHA256SUMS](../metadata/OriginalSHA256SUMS) | The unchanged inventory inside the [original supplement](../publication/hoffman-journal-lean4.zip) |

## How the original proof is preserved

1. [proof_data.py](../scripts/proof_data.py) compares the archived supplement with its known SHA-256 digest. It checks the 79 internal entries, including the original verifier and Lake file. The 76 directly exposed files include all 70 original Lean files.
2. [rebuild_baseline.py](../scripts/rebuild_baseline.py) extracts the checked ZIP to a new temporary directory. It invokes Lean in import order for the original mathematical modules. Its search path contains a separate output directory, the locked third-party objects and the toolchain. The new review modules are absent from this build.
3. [check_declarations.lean](../scripts/check_declarations.lean) imports `AllProofs` twice from the separate object trees. It compares names within each module, declaration kind, universe parameters, safety flags, types and all available values. It uses `Lean.Expr.equal` on the elaborated expressions, including the proof terms. A change gives an error. Original declarations retain their original names.
4. The comparisons cover **1,057 type entries, 269 definition bodies and 773 theorem bodies**. Entries without bodies include inductive declarations and their associated operations. Generated names can occur in more than one module. Counting distinct names gives 986 original names, including 702 theorem names and 269 definition names.

## Joint environment

| Group | Modules | Declaration entries | Theorem entries | Axiom queries |
| --- | ---: | ---: | ---: | ---: |
| Library, including `GoalRoot` | 55 | 926 | 665 | 60 |
| Original applications | 9 | 131 | 108 | 27 |
| `AllProofs` import file | 1 | 0 | 0 | 0 |
| Reading edition, including `ReviewRoot` | 13 | 185 | 141 | 63 |
| **Total** | **78** | **1,242** | **914** | **150** |

The joint environment has **1,147 distinct local names**. The theorem-entry counts include private and generated declarations. The [theorem index](../THEOREM_INDEX.md) selects 150 public statements for readers.

- [Audit.lean](../Audit.lean) elaborates **60 independently specified original signatures** against their named proof terms. The same 60 declarations, [27 application results](../scripts/ClientAudit.lean) and [63 review results](../Review/scripts/ReviewAudit.lean) have explicit `#print axioms` checks. Only the 60 original probes are frozen signatures.
- [CheckModules.lean](../CheckModules.lean) covers the 55 core modules. [Inspect.lean](../scripts/Inspect.lean) checks the 78-module joint environment. It rejects local axioms, unsafe declarations and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. For the selected statements, 141 reports use all three axioms, 7 use only `propext` and `Quot.sound`, and 2 use none.
- Lean emits seven auxiliary runtime implementations for recursive definitions in the core. The inspector requires a safe logical counterpart in the same module and rejects logical references to those runtime helpers. Each of the seven functions also has a [proved finite presentation](../Review/DEFINITION_INDEX.md).
- [Contracts.lean](../tests/Contracts.lean) asks the reading interfaces to supply original types and consequences. [Finite.lean](../tests/Finite.lean) covers small examples using kernel reduction. Neither file is imported by `ReviewRoot`. Both are checked separately by [reproduce.py](../scripts/reproduce.py).

## Recorded local runs

The standalone archive passed `python3 -B verify.py --fresh` with all 79 file checks and a fresh replay of `AllProofs`. That run used prebuilt third-party dependencies.

The [source-build report](ColdBuild.json) concerns the mathematical sources at revision `e5c9d5086c644933851c8abd525c1029b1b0a791`. The test used a new local clone in a path with spaces, an empty user home and a Linux network namespace without external connectivity. The pinned compiler was preinstalled. All nine package source trees were restored from Git packs. Lake completed 2,725 jobs, including all 78 local mathematical modules. The comparison was followed by a fresh replay of `ReviewRoot`. The report's `inputs` table contains the SHA-256 digest of each mathematical module so subsequent documentation and tooling revisions can be distinguished from proof changes.

The run used x86-64 Linux, Git 2.25.1, Python 3.12.14, Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and the [nine locked revisions](../dependencies/README.md). To generate a report for the exact checkout at hand, run in a new source directory

~~~sh
python3 -B Hoffman_Lean4/scripts/reproduce.py --offline --fresh \
  --report local-reports/verification.json
~~~

The current script also records the digest of the root inventory and a summary of the declaration comparison. Existing build products can be reused. The report distinguishes this from a first build. `leanchecker --fresh` uses Lean's own kernel in a fresh environment, including imported declarations. This is a local mechanical check. It does not certify a paper's historical claims, semantic correspondence or peer review.

## Executable checks

The original CLI returns `[1,1,1,1,-1]` after 15 queries on the five-cycle. Exact integer and rational checks cover all 32 sign words. The indexed input of order 32,768 gives 1,769,479 reads. The recorded source build compared the Lean CLI with a direct implementation on all 1,098 symmetric sign matrices of orders 1–4 and 55 additional inputs. The current [selector test](../tests/selector.py) also runs the [reading version](../tests/ReadableBatch.lean) on the same inputs. With `--fresh` the coverage increases to all **33,866** symmetric sign matrices of orders 1–5 and 50 larger cases. All three implementations must agree on the signs in order and the exact charge. Four invalid inputs must be rejected by the original CLI. These experiments are supplementary. No general theorem depends on them or on Appendix C's separate order-ten enumeration.

The [structural comparison controls](../tests/test_preservation.py) can be run separately after the build. They recompile one unchanged module and three variations in disposable directories. The variations rename a bound variable, wrap one proof in the identity function or wrap one definition body in the identity function. All compile, and the comparator must still identify each variation at the expected declaration. These tests demonstrate the sensitivity of `Lean.Expr.equal` even to changes preserving the mathematics.

The [offline tests](../tests/test_reproduction.py) check the material presented to readers and exercise rejection of changed inputs, malformed reports and incomplete package directories. They use disposable directories. They run even with `--files-only`. The [formalization record](../../formalization.yaml) describes the scope of the preprint correspondence and the use of AI assistance.
