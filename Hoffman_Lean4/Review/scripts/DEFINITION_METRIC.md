# Counting definitions in a theorem statement

[Raw graph](../verification/StatementDefinitions.json) · [Definition index](../DEFINITION_INDEX.md) · [Comparison notes](../verification/README.md)

This measure answers a concrete question. Starting with a theorem **type**, how many distinct project definitions can a reader reach by opening the definitions used there? It is a transitive count of local names. It says nothing about the time to check a proof, the speed of a program or the number of tactics.

## Traversal

1. [definition_closure.lean](definition_closure.lean) imports the joint environment and starts at the 150 endpoints in [modules.json](../../metadata/modules.json). It inspects elaborated expressions, so notation and implicit arguments are already resolved.
2. Visit types, including binder domains. Under binders use a local context. Skip proof-valued subterms by Lean's `isProof` predicate. For example, the term witnessing a bound on a subscript contributes no dependency. A predicate such as `Signed R` appearing in a hypothesis still contributes its definition.
3. For a non-proof definition, visit its type and body. Theorem proof bodies are never opened. For inductive types, follow constructors and their types to include field declarations. Track projections and recursors as links. Record constants outside the project's 78 mathematical modules as the external boundary and stop there.
4. Record each reachable name once. Among non-internal names count definitions, matchers, structures and other inductive types. Project abbreviations count as definitions. The tally excludes constructors, recursors, projections and theorems even though their edges can lead to counted names. Generated matchers in the tally link to their source declarations.
5. [proof_data.py](../../scripts/proof_data.py) computes the set of reachable names for each statement and intersects it with the seven original self-recursive definitions. The seven equality theorems must reach the original functions they compare. The principal reading statements must avoid those functions in their types.

The traversal found **367 nodes** and **204 counted names** across all endpoints. There are 190 definitions, 4 structures and 10 generated matchers. These totals use distinct names over the union. One name may occur in many statements.

## Examples

- `HoffmanRoots.byRoots` is already written in library primitives. Its count is zero. `HoffmanReview.hoffman` gives names to three repeated concepts, `atRank`, `diagonalValues` and `updateValues`. Counting fewer names is only one way to make mathematics easier to read.
- `HoffmanReview.oneChoice` has two reachable names, `Hoffman.Mat` and `Hoffman.eig`. Existential quantification hides the formulas for the bound and the rule. Use `HoffmanReview.allIndices` for the explicit certificate.
- `HoffmanReview.Selector.run_eq` deliberately mentions the original program. Its role is to connect the two implementations. The theorem `HoffmanReview.algorithm` states the cost and spectral guarantee using the finite-iteration version alone.
- Iteration, list folding and finite summation have library implementations and computational costs. Removing the seven project recursions from a type does not remove recursion from Lean or Mathlib.

## Recompute

From a built repository root run

~~~sh
lake env lean Hoffman_Lean4/Review/scripts/definition_closure.lean
python3 -B Hoffman_Lean4/scripts/reproduce.py --offline
~~~

The first command prints one JSON object per graph node. The second recalculates reachability, validates the graph against the stored JSON and checks the generated indices. The `targets` table in the raw graph stores each full list under `definitions`, its length under `definition_count` and the intersection under `recursive_sources`.

The **nearest theorems** in the offline reader use a different traversal, in [build_indices.py](../../scripts/build_indices.py). It follows local references from types **and bodies**, traverses unaudited helpers and stops at the first audited theorem on each branch. This navigation aid has no effect on the definition counts or on Lean.
