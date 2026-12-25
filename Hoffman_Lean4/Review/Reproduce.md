# Reproducing the reading edition

[Full instructions](../REPRODUCE.md) · [Definition metric](scripts/DEFINITION_METRIC.md) · [Results](verification/README.md)

Use the same Git, Python 3.10+ and Lean 4.33.1 installation as the original proof. Work from the **repository root**. The review edition belongs to the same Lake project.

## Verify everything

~~~sh
python3 -B Hoffman_Lean4/scripts/reproduce.py --offline --fresh
~~~

This checks the original sources, all mathematical modules, the axiom probes, statement dependencies, generated indices, examples, independent comparison and fresh replay. The SHA-256 digests check the stored inputs. The mathematical verification uses the installed Lean kernel.

## Inspect just the additional layer

For a previously unbuilt offline directory, first run

~~~sh
python3 -B Hoffman_Lean4/scripts/restore.py
lake --no-cache build
~~~

For a first read, check the statement, its uses and the 63 axiom queries.

~~~sh
lake env lean Hoffman_Lean4/Review/Lean/ReviewStatement.lean
lake env lean Hoffman_Lean4/tests/Contracts.lean
lake env lean Hoffman_Lean4/Review/scripts/ReviewAudit.lean
~~~

To isolate the numerical identities and the selector, run

~~~sh
lake env lean Hoffman_Lean4/Review/Lean/ReviewConstants.lean
lake env lean Hoffman_Lean4/Review/Lean/ReviewSelector.lean
lake env lean Hoffman_Lean4/tests/Finite.lean
python3 -B Hoffman_Lean4/tests/selector.py --through-five
~~~

The finite checks cover the empty product, empty active lists, the tie rules, the five-cycle and a branch that performs no queries. The last command compares the original program, the finite-iteration version and the Python implementation on all orders through five, plus 50 larger samples. The tests can be read separately from the proofs of the universal identities.

## Inspect the generated material

~~~sh
python3 -B Hoffman_Lean4/scripts/build_indices.py
python3 -B Hoffman_Lean4/Review/scripts/reader.py local-reports/Reader.html
cmp Hoffman_Lean4/Review/Reader.html local-reports/Reader.html
~~~

The first command compares the indexed declarations and dependency links with the built environment. The second creates a **new** self-contained file, including the sources of all 78 mathematical modules. Use a new destination when repeating it. The last command checks byte equality on systems with `cmp`. A copy of [Reader.html](Reader.html) can also be opened without any compiler or network.

For the full graph and its external boundary, consult [StatementDefinitions.json](verification/StatementDefinitions.json). Each theorem has an ordered list of the project definitions in its statement. The [metadata](metadata/guide.tsv) provides English and Chinese descriptions. These descriptions are editorial annotations. Lean verifies the statements in the linked source files.
