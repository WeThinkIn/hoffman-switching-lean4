# Guide to the mathematical statements

## Two ways to read the answer

The argument concerns an arbitrary real symmetric matrix with entries −1 and +1, including independently chosen diagonal signs. All eigenvalue indices in the paper are one-based, decreasing, with multiplicity.

* [HoffmanRoots.byRoots](HoffmanRoots.lean) uses the decreasing list of roots of the real characteristic polynomial. All three lookups must return a value at position i − 1. The two `IsLeast` assertions require attainment and minimality. The proof instantiates the function with `Hoffman.Eff.majorant`.
* [Hoffman.explicitMinimum](Lean/HoffmanLiteral.lean) expresses the original minimum using Mathlib's Hermitian spectrum. [HoffmanExamples.sublevel](examples/UseTheorems.lean) adds the specified majorant for every real threshold. [HoffmanExamples.allIndices](examples/UseTheorems.lean) explicitly puts the one run before the quantification over indices and thresholds.
* [HoffmanDefs](Lean/HoffmanDefs.lean) defines the quadratic form and negative index test. A nonzero coefficient vector is required in the domain of the test map. This matters for pullbacks with repetitions and for a possibly singular column update. The spectrum on valid inputs is Mathlib's `eigenvalues₀` at position i − 1. The formal infimum in `best` is attained by `Hoffman.minimum`.
* [HoffmanProgram](Lean/HoffmanProgram.lean) operates on Boolean arrays. [HoffmanCompanionDefs](Lean/HoffmanCompanionDefs.lean) interprets the bits and defines the cost, cycle and spectral specifications. [HoffmanNatBound](Lean/HoffmanNatBound.lean) defines the natural number recursion. [HoffmanEffectiveDefs](Lean/HoffmanEffectiveDefs.lean) interprets the positive branch by taking a real ceiling and a finite maximum. For a nonpositive threshold the minimum allows the sign vector to be chosen from a column.

## Where each argument is proved

The table links all 60 statements checked in [Audit.lean](Audit.lean). Open the linked file to inspect the proof. Several auxiliary lemmas take implications as arguments. For the final conclusions, [HoffmanMain](Lean/HoffmanMain.lean), [HoffmanCertified](Lean/HoffmanCertified.lean), [HoffmanELocal](Lean/HoffmanELocal.lean) and [HoffmanEResult](Lean/HoffmanEResult.lean) supply the corresponding proofs.

The general real-alphabet proof also constructs a selector using choice and a monotone supremum. The executable rule uses ordered lists with truncated majorities. Its correctness and cost are proved for those lists. The quantitative branch uses a single negative direction with a bounded integer witness.


### Finite real alphabets and switching

| Declaration | Source |
| --- | --- |
| [Hoffman.cloud](Lean/HoffmanCloud.lean#L272) | HoffmanCloud.lean |
| [Hoffman.frame](Lean/HoffmanFrame.lean#L187) | HoffmanFrame.lean |
| [Hoffman.project](Lean/HoffmanProject.lean#L309) | HoffmanProject.lean |
| [Hoffman.rounding](Lean/HoffmanRound.lean#L162) | HoffmanRound.lean |
| [Hoffman.anchors](Lean/HoffmanAnchor.lean#L239) | HoffmanAnchor.lean |
| [Hoffman.profiles](Lean/HoffmanProfiles.lean#L152) | HoffmanProfiles.lean |
| [Hoffman.descent](Lean/HoffmanDescent.lean#L268) | HoffmanDescent.lean |
| [Hoffman.obstruction](Lean/HoffmanObstruction.lean#L295) | HoffmanObstruction.lean |
| [Hoffman.compress](Lean/HoffmanCompress.lean#L239) | HoffmanCompress.lean |
| [Hoffman.selector](Lean/HoffmanSelector.lean#L211) | HoffmanSelector.lean |
| [Hoffman.spectral](Lean/HoffmanSpectral.lean#L102) | HoffmanSpectral.lean |
| [Hoffman.ramsey](Lean/HoffmanRamsey.lean#L85) | HoffmanRamsey.lean |
| [Hoffman.switching](Lean/HoffmanSwitch.lean#L19) | HoffmanSwitch.lean |
| [Hoffman.minimum](Lean/HoffmanSwitch.lean#L62) | HoffmanSwitch.lean |
| [Hoffman.zeroColumn](Lean/HoffmanZero.lean#L56) | HoffmanZero.lean |
| [Hoffman.uniformStep](Lean/HoffmanBound.lean#L94) | HoffmanBound.lean |
| [Hoffman.monotoneStep](Lean/HoffmanBound.lean#L122) | HoffmanBound.lean |
| [Hoffman.localTheorem](Lean/HoffmanMain.lean#L36) | HoffmanMain.lean |
| [Hoffman.uniform](Lean/HoffmanMain.lean#L40) | HoffmanMain.lean |
| [Hoffman.refinement](Lean/HoffmanMain.lean#L44) | HoffmanMain.lean |
| [Hoffman.hoffman](Lean/HoffmanMain.lean#L48) | HoffmanMain.lean |
| [Hoffman.rankOne](Lean/HoffmanMain.lean#L56) | HoffmanMain.lean |

### The minimum, algorithm and five-cycle

| Declaration | Source |
| --- | --- |
| [Hoffman.explicitMinimum](Lean/HoffmanLiteral.lean#L9) | HoffmanLiteral.lean |
| [Hoffman.principal](Lean/HoffmanPrincipal.lean#L35) | HoffmanPrincipal.lean |
| [Hoffman.updateMonotone](Lean/HoffmanStrict.lean#L24) | HoffmanStrict.lean |
| [Hoffman.strictOdd](Lean/HoffmanStrict.lean#L78) | HoffmanStrict.lean |
| [Hoffman.oddSimple](Lean/HoffmanParity.lean#L30) | HoffmanParity.lean |
| [Hoffman.Five.polynomials](Lean/HoffmanFivePolys.lean#L185) | HoffmanFivePolys.lean |
| [Hoffman.Five.spectra](Lean/HoffmanFiveRoots.lean#L71) | HoffmanFiveRoots.lean |
| [Hoffman.Alg.homogeneous](Lean/HoffmanRecord.lean#L110) | HoffmanRecord.lean |
| [Hoffman.Alg.cutCorrect](Lean/HoffmanCut.lean#L73) | HoffmanCut.lean |
| [Hoffman.Alg.voteCorrect](Lean/HoffmanCut.lean#L104) | HoffmanCut.lean |
| [Hoffman.Alg.reads](Lean/HoffmanCost.lean#L85) | HoffmanCost.lean |
| [Hoffman.Alg.retained](Lean/HoffmanRetention.lean#L116) | HoffmanRetention.lean |
| [Hoffman.Alg.fromRetention](Lean/HoffmanProgramBound.lean#L87) | HoffmanProgramBound.lean |
| [Hoffman.Five.tight](Lean/HoffmanFiveResult.lean#L25) | HoffmanFiveResult.lean |
| [Hoffman.Alg.certified](Lean/HoffmanCertified.lean#L10) | HoffmanCertified.lean |
| [Hoffman.Alg.realUniform](Lean/HoffmanCertified.lean#L23) | HoffmanCertified.lean |

### Integer bounds and the effective conclusion

| Declaration | Source |
| --- | --- |
| [Hoffman.Eff.witness](Lean/HoffmanEWitness.lean#L199) | HoffmanEWitness.lean |
| [Hoffman.Eff.newGrid](Lean/HoffmanENewGrid.lean#L58) | HoffmanENewGrid.lean |
| [Hoffman.Eff.rounding](Lean/HoffmanERounding.lean#L104) | HoffmanERounding.lean |
| [Hoffman.Eff.fitting](Lean/HoffmanEFitting.lean#L33) | HoffmanEFitting.lean |
| [Hoffman.Eff.stability](Lean/HoffmanEStability.lean#L55) | HoffmanEStability.lean |
| [Hoffman.Eff.newTypes](Lean/HoffmanETypes.lean#L15) | HoffmanETypes.lean |
| [Hoffman.Eff.switched](Lean/HoffmanESwitched.lean#L92) | HoffmanESwitched.lean |
| [Hoffman.Eff.base](Lean/HoffmanEBase.lean#L19) | HoffmanEBase.lean |
| [Hoffman.Eff.gridFacts](Lean/HoffmanEGrid.lean#L7) | HoffmanEGrid.lean |
| [Hoffman.Eff.gap](Lean/HoffmanEGap.lean#L15) | HoffmanEGap.lean |
| [Hoffman.Eff.cloud](Lean/HoffmanECloud.lean#L8) | HoffmanECloud.lean |
| [Hoffman.Eff.anchors](Lean/HoffmanEAnchors.lean#L23) | HoffmanEAnchors.lean |
| [Hoffman.Eff.twoColors](Lean/HoffmanERamsey.lean#L87) | HoffmanERamsey.lean |
| [Hoffman.Eff.inductionStep](Lean/HoffmanEDescent.lean#L8) | HoffmanEDescent.lean |
| [Hoffman.Eff.patternBound](Lean/HoffmanETests.lean#L12) | HoffmanETests.lean |
| [Hoffman.Eff.columnBound](Lean/HoffmanETests.lean#L30) | HoffmanETests.lean |
| [Hoffman.Eff.retained](Lean/HoffmanERetention.lean#L124) | HoffmanERetention.lean |
| [Hoffman.Eff.programStep](Lean/HoffmanEProgram.lean#L20) | HoffmanEProgram.lean |
| [Hoffman.Eff.answerStep](Lean/HoffmanEMajorant.lean#L47) | HoffmanEMajorant.lean |
| [Hoffman.Eff.localGrid](Lean/HoffmanELocal.lean#L19) | HoffmanELocal.lean |
| [Hoffman.Eff.effective](Lean/HoffmanEResult.lean#L12) | HoffmanEResult.lean |
| [Hoffman.Eff.hoffman](Lean/HoffmanEResult.lean#L16) | HoffmanEResult.lean |

## Additional checked consequences

* [UseTheorems.lean](examples/UseTheorems.lean) contains `sublevel`, `third`, `lowerAtOne`, `programAtThree`, `allIndices` and `cycleInterval`. The last result uses rational endpoints and proves uniqueness on (1,2).
* [FixedParameters.lean](examples/FixedParameters.lean) contains `linearReads`, `output` and `linearSelector`. The introductory comment describes the history of this variant. Its statement, code and proof only depend on this project and the pinned libraries. They concern a different rule for a known index and positive integer threshold.
* [HoffmanRoots.lean](HoffmanRoots.lean) proves `ordered` and `byRoots`. The latter uses ordinary transpose and characteristic roots throughout its statement.

The manuscript computes the cycle polynomials using a resolvent identity. Lean checks those polynomials by direct determinant expansions and proves the ordered-root comparisons. The paper and the code also organize the grid and finite-alphabet arguments in different orders. A mathematical statement verified by a theorem can have several equivalent derivations.

## Further results in the revised manuscript

The six files below import `GoalRoot` and can be read independently. [AllProofs.lean](AllProofs.lean) collects all nine mathematical clients for joint replay. Within each file, the namespace has the same name as the file stem. The external assumptions are the ones displayed in each statement. Each axiom report follows the corresponding proof or group of proofs.

* [Decomposition.lean](examples/Decomposition.lean) defines `Small` (two row bounds and symmetry) and `Split` (a positive semidefinite matrix minus a sum of outer products plus a small error). `finiteAlphabet` proves existence with uniform constants. `onGrid` uses exactly the constants `Eff.levels` and uses the shift also as a row support bound. A smaller alphabet is included in the entire grid by enlarging the allowed entry set. `principalTests` equates the test hypothesis with testing ordinary principal submatrices. `forcesShift` deduces the negative inertia bound by taking a kernel in the coefficient space.
* [GraphSwitching.lean](examples/GraphSwitching.lean) treats graphs by their symmetric zero-one adjacency matrices with zero diagonal. `identity` and `graphBound` express switching and the attained graph minimum. `diagonalBounds` and `transfer` show how to pass from graph sublevel bounds to independent diagonal signs.
* [ZeroExample.lean](examples/ZeroExample.lean) proves `columnOptimal` at a zero eigenvalue. `four` checks the matrix, rule, exact query count and different largest eigenvalues in the order-four example.
* [Divisibility.lean](examples/Divisibility.lean) proves `integralHalf` for every real characteristic root of an update and `strict` when half the original ordered eigenvalue fails to be integral over the integers.
* [Simultaneous.lean](examples/Simultaneous.lean) proves `noCommon`. For every sign matrix of order at least two the indexwise minima cannot all be attained by one word.

* [Threshold.lean](examples/Threshold.lean) gives an exact test in terms of a possibly singular linear system. The theorem `inertia` handles a quadratic form with exactly k negative eigenvalues. Theorem `atThreshold` gives the criterion for a single rank-one update, including the separate cases covered by interlacing. Theorem `minimumTest` gives the equivalent test for the attained minimum over signs. These are consequences of elementary inertia arguments. The proof of the main existence result is independent of these additional tests.

The examples comparing the hypotheses with statements in the literature, and the short order-two illustration of the algebraic criterion, are explanatory arguments in the manuscript. The certificate for the main theorem does not depend on them.
