# Reading edition checks

[Full verification](../../verification/README.md) · [Method](../scripts/DEFINITION_METRIC.md) · [Raw statement graph](StatementDefinitions.json) · [Index](../../THEOREM_INDEX.md)

Read a pair of columns as **distinct project definitions in the type** and **the subset that consists of original self-recursive functions**. The numbers come from the elaborated types. The comparison column describes what is being held fixed.

| Original statement | Defs | Recursive | Reading statement in `HoffmanReview` | Defs | Recursive | Comparison |
| --- | ---: | ---: | --- | ---: | ---: | --- |
| `HoffmanRoots.byRoots` | 0 | 0 | `hoffman` | 3 | 0 | Names three repeated expressions. Can be used directly at the original type |
| `Hoffman.Eff.hoffman` | 40 | 3 | `explicit` | 29 | 0 | Same numerical function, with symmetry and signs written out |
| `HoffmanExamples.allIndices` | 55 | 6 | `allIndices` | 49 | 0 | Same real input, encoding, word, length, charge, thresholds and explicit bound |
| `FixedParameters.linearSelector` | 58 | 6 | `fixedExact` | 47 | 0 | Same sample, rule, output, coefficient and cap |
| `Decomposition.finiteAlphabet` | 11 | 0 | `localInertia` | 2 | 0 | Writes out the type condition, uses principal roots and includes the shift |
| `Decomposition.onGrid` | 36 | 3 | `gridInertia` | 20 | 0 | Integer witnesses for membership in the full grid, same constants and both row bounds |
| `Hoffman.Five.tight` | 36 | 3 | `optimum_vs_rule` | 36 | 0 | Combines a rational interval, the optimum and actual output. The number of definitions stays the same |

The [downstream checks](../../tests/Contracts.lean) recover all six original statements in the first six rows using the new interfaces. For the local results, [ReviewLocal.lean](../Lean/ReviewLocal.lean) proves the test and split equivalences. A finite subalphabet lies in the full grid whenever all its members do. The original [grid theorem](../../examples/Decomposition.lean#L161) uses the same full grid through the `Palette` predicate. The [cycle statement](../Lean/ReviewCycle.lean) is a derived comparison. Use the original theorem for the entire original conjunction.

Two shorter views have different purposes. `fromDecomposition` uses 25 definitions and explicitly supplies least elements via roots. `oneChoice` uses two and exposes the order of quantifiers only. Its statement hides the implementation, exact budget and cost. These two counts are reported separately to distinguish a change of scope from the rewrites above.

## Seven equalities over all inputs

| Original recursion | Proved replacement |
| --- | --- |
| `Hoffman.Eff.width` | [`Constants.width_eq`](../Lean/ReviewConstants.lean#L38-L51) sums prefix products |
| `Hoffman.Eff.scale` | [`Constants.scale_eq`](../Lean/ReviewConstants.lean#L68-L73) iterates a growth map from 1 |
| `Hoffman.Eff.levels` | [`Constants.levels_eq`](../Lean/ReviewConstants.lean#L124) adds orders and maximizes shifts along a finite path |
| `Hoffman.Alg.record` | [`Selector.record_eq`](../Lean/ReviewSelector.lean#L57-L59) uses a forward loop with a prefix invariant |
| `Hoffman.Alg.chooseRow` | [`Selector.chooseRow_eq`](../Lean/ReviewSelector.lean#L82) folds from the right with the earlier row winning ties |
| `Hoffman.Alg.rounds` | [`Selector.rounds_eq`](../Lean/ReviewSelector.lean#L112-L118) iterates a transition on columns and accumulated cost |
| `Hoffman.SelectorAux.rounds` | [`keepMajority_eq`](../Lean/ReviewChoices.lean#L30-L36) iterates the qualitative choice of the full majority |

The [exact source ranges](../DEFINITION_INDEX.md) are taken from Lean. The two counted programs are compared as complete values by [`Selector.run_eq`](../Lean/ReviewSelector.lean#L139) and [`fixedRun_eq`](../Lean/ReviewChoices.lean#L58-L61). The proof layer keeps induction where it justifies a finite formula. The metric excludes proofs, imports and the implementation of external library functions.
