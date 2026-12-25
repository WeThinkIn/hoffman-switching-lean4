# A reading edition of the Lean proofs

[中文导读](REVIEW_GUIDE.zh-CN.md) · [English guide](../READING_GUIDE.md) · [Theorem index](../THEOREM_INDEX.md) · [Definition index](DEFINITION_INDEX.md) · [Reproduce](Reproduce.md)

The original [mathematical library](../Lean/) and [applications](../examples/) are unchanged. This directory adds twelve mathematical modules and one [import root](Lean/ReviewRoot.lean). Each new formulation comes with a Lean proof. None is imported by the original proofs.

## A first pass

1. Read [the last eleven lines of the main theorem](Lean/ReviewStatement.lean#L136-L146). Then expand [the three definitions](Lean/ReviewStatement.lean#L20-L34). Check that the same function works for all matrix sizes and that both minima are attained.
2. Use [`pointwise_iff`](Lean/ReviewStatement.lean#L115-L132) to see exactly how the original pointwise inequality is recovered for any given function. Use [`beta_least`](Lean/ReviewEnvelope.lean#L52-L63) to see the additional hypotheses needed to compare that function with the intrinsic envelope.
3. Follow [the proof from the decomposition](Lean/ReviewDerivation.lean#L18-L66). If the order of the quantifiers in the selection rule is the main question, read [`oneChoice`](Lean/ReviewUniform.lean#L104) first and [`allIndices`](Lean/ReviewUniform.lean#L80-L89) for the full bounds.
4. Contrast [the selected signs and the optimum on the five-cycle](Lean/ReviewCycle.lean#L29-L44). This is a small example of the distinction between a uniform guarantee and attaining a minimum.

Download [Reader.html](Reader.html) and open it locally for a searchable, bilingual view. It includes the complete sources of the 78 mathematical modules. Expand **Compare** to read the corresponding original formula and its proof of equality on the same page. There are 16 such comparisons and seven pairs of theorem statements. Use a theorem's definition list to inspect what appears in its type. Its nearest audited theorems also use proof dependencies. Open a module to see intermediate lemmas and local imports. The page works offline with JavaScript enabled. Only the optional Zenodo link opens an external site.

## Where to go next

| Question | Lean source |
| --- | --- |
| Which spectrum and which minimum? | [ReviewStatement](Lean/ReviewStatement.lean) |
| Which functions dominate the intrinsic supremum? | [ReviewEnvelope](Lean/ReviewEnvelope.lean) |
| Why count strictly negative roots? | [ReviewInertia](Lean/ReviewInertia.lean) |
| Do ordinary principal tests suffice? What is the sparse error? | [ReviewLocal](Lean/ReviewLocal.lean) |
| Can the proof use the actual decomposition witnesses? | [ReviewDerivation](Lean/ReviewDerivation.lean) |
| What do the integer recurrences compute? | [ReviewConstants](Lean/ReviewConstants.lean) |
| How are order, ties, repeated entries and query counts preserved? | [ReviewSelector](Lean/ReviewSelector.lean) |
| Which choice is independent of the index? | [ReviewUniform](Lean/ReviewUniform.lean) |
| How does fixed-parameter selection differ? Can one word attain all minima? | [ReviewChoices](Lean/ReviewChoices.lean) |
| How much does the diagonal cost in the graph reduction? | [ReviewGraph](Lean/ReviewGraph.lean) |
| What happens at a singular threshold or an odd eigenvalue? | [ReviewThreshold](Lean/ReviewThreshold.lean) |
| What does the five-cycle prove about the third index? | [ReviewCycle](Lean/ReviewCycle.lean) |

[ProofSummary.md](ProofSummary.md) gives the argument and links to the original proofs. [FormalizationMapping.md](FormalizationMapping.md) aligns the declarations with the [preprint](https://zenodo.org/records/25594660). The [measure of statement dependencies](scripts/DEFINITION_METRIC.md) and [verification notes](verification/README.md) explain the scope of the comparisons. The definitions used to read a statement can change even when the program outputs and all numerical constants are exactly equal.
