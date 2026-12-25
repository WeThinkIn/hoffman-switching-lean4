# Reviewing or changing this development

[Project overview](README.md) · [Reproduction](Hoffman_Lean4/REPRODUCE.md) · [Source correspondence](Hoffman_Lean4/metadata/README.md) · [Apache-2.0](LICENSE)

Mathematical reviews are particularly useful when they point to a precise Lean declaration, a quantifier or a discrepancy with the [versioned preprint](https://zenodo.org/records/25594660). Include the paper number, the commit being read and a short example whenever possible. For a build problem, include the platform, compiler version, command, first relevant error and whether a fresh directory was used. Remove private paths and account details from logs.

## Working with the proof

The project uses a single Lake workspace. Open its root in the editor. The [original code ZIP](Hoffman_Lean4/publication/README.md) is the fixed input for comparison. The same 70 Lean files also appear unpacked. A change to the teaching material should leave those files unchanged. For an additional formulation, put its mathematical type and the proof that connects it to the original in the [review namespace](Hoffman_Lean4/Review/Lean/). Keep tests, executable examples and environment-inspection tools outside the mathematical imports.

For a new theorem explain which quantities are fixed before the input, which witnesses are preserved and which conclusions have been projected away. Supply a short downstream use in [Contracts.lean](Hoffman_Lean4/tests/Contracts.lean) if it helps check the intended type. The original [60 signature probes](Hoffman_Lean4/Audit.lean) have independent expected types. The review queries cover all public review theorems.

## Validation during editing

Run the relevant Lean files before updating any generated records. For example, from the repository root with the pinned toolchain installed

~~~sh
python3 -B Hoffman_Lean4/scripts/restore.py
lake --no-cache build
lake env lean Hoffman_Lean4/tests/Contracts.lean
lake env lean Hoffman_Lean4/tests/Finite.lean
~~~

For a documentation-only change, links and displayed numbers are checked by [test_reproduction.py](Hoffman_Lean4/tests/test_reproduction.py). For an edit to the [bilingual annotations](Hoffman_Lean4/Review/metadata/guide.tsv) or to the [reader template](Hoffman_Lean4/Review/scripts/reader.template.html), regenerate the indices and local reader. Add only the intended files to the Git index, including new files. Review the staged paths before rebuilding the inventories.

~~~sh
python3 -B Hoffman_Lean4/scripts/build_indices.py --write
python3 -B Hoffman_Lean4/scripts/checksums.py --write
python3 -B Hoffman_Lean4/Review/scripts/reader.py local-reports/updated-reader.html
cp local-reports/updated-reader.html Hoffman_Lean4/Review/Reader.html
python3 -B Hoffman_Lean4/scripts/checksums.py --write
python3 -B Hoffman_Lean4/tests/test_reproduction.py -v
python3 -B Hoffman_Lean4/scripts/reproduce.py --offline --fresh
~~~

The reader exporter creates a new file. Use a fresh destination each time. The checksum writer takes the list of paths from Git and hashes their current bytes on disk. Stage the updated indices, reader and all three `SHA256SUMS` files after checking the diff. Keep `.lake`, editor state, toolchains and local reports out of the commit.

For mathematical changes, update the module inventory, probes and descriptions to reflect their actual scope. Recompute and review [declaration records](Hoffman_Lean4/verification/README.md) and the [statement graph](Hoffman_Lean4/Review/scripts/DEFINITION_METRIC.md) from the new Lean environment. A prior verification report remains evidence for its own inputs. Preserve the baseline proof archive and label any new verification scope explicitly.

Project code is distributed under the [Apache License 2.0](LICENSE). The paper is cited by DOI. Keep manuscript files outside the code distribution. Preserve upstream licenses and notices when changing dependencies. Describe any assistance used to produce mathematical claims so a reviewer can assess the work independently.
