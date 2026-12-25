import ReviewRoot

/-! Public theorem reports. Run after building from the repository root. -/

-- Review/Lean/ReviewChoices.lean
#print axioms HoffmanReview.keepMajority_eq
#print axioms HoffmanReview.retained_size
#print axioms HoffmanReview.fixedRun_eq
#print axioms HoffmanReview.fixedWord_eq
#print axioms HoffmanReview.parameters_eq
#print axioms HoffmanReview.fixedExact
#print axioms HoffmanReview.linearCost
#print axioms HoffmanReview.missesSomeRank

-- Review/Lean/ReviewConstants.lean
#print axioms HoffmanReview.Constants.doubledBudget
#print axioms HoffmanReview.Constants.width_eq
#print axioms HoffmanReview.Constants.growth_eq
#print axioms HoffmanReview.Constants.scale_eq
#print axioms HoffmanReview.Constants.tests_eq
#print axioms HoffmanReview.Constants.shift_eq
#print axioms HoffmanReview.Constants.nextPair_eq
#print axioms HoffmanReview.Constants.levels_eq
#print axioms HoffmanReview.Constants.bound_eq

-- Review/Lean/ReviewCycle.lean
#print axioms HoffmanReview.fiveCycle
#print axioms HoffmanReview.optimum_vs_rule
#print axioms HoffmanReview.lowerAtOne
#print axioms HoffmanReview.beta_three

-- Review/Lean/ReviewDerivation.lean
#print axioms HoffmanReview.localFromSplit
#print axioms HoffmanReview.effectiveFromSplit
#print axioms HoffmanReview.witnessAt
#print axioms HoffmanReview.fromDecomposition

-- Review/Lean/ReviewEnvelope.lean
#print axioms HoffmanReview.beta_isLUB
#print axioms HoffmanReview.beta_mono
#print axioms HoffmanReview.beta_least
#print axioms HoffmanReview.beta_le_majorant
#print axioms HoffmanReview.beta_zero

-- Review/Lean/ReviewGraph.lean
#print axioms HoffmanReview.graphComparison

-- Review/Lean/ReviewInertia.lean
#print axioms HoffmanReview.negativeCount_eq
#print axioms HoffmanReview.inertia_iff

-- Review/Lean/ReviewLocal.lean
#print axioms HoffmanReview.sparseSplit_iff
#print axioms HoffmanReview.principal_iff
#print axioms HoffmanReview.shift_from_split
#print axioms HoffmanReview.localInertia
#print axioms HoffmanReview.gridInertia
#print axioms HoffmanReview.sublevel_iff_inertia

-- Review/Lean/ReviewSelector.lean
#print axioms HoffmanReview.Selector.record_eq
#print axioms HoffmanReview.Selector.start_eq
#print axioms HoffmanReview.Selector.chooseRow_eq
#print axioms HoffmanReview.Selector.cut_eq
#print axioms HoffmanReview.Selector.rounds_eq
#print axioms HoffmanReview.Selector.finish_eq
#print axioms HoffmanReview.Selector.run_eq

-- Review/Lean/ReviewStatement.lean
#print axioms HoffmanReview.atRank_iff
#print axioms HoffmanReview.symmetric_iff
#print axioms HoffmanReview.sameValues
#print axioms HoffmanReview.commonMinimum
#print axioms HoffmanReview.pointwise_iff
#print axioms HoffmanReview.hoffman

-- Review/Lean/ReviewThreshold.lean
#print axioms HoffmanReview.gapTest
#print axioms HoffmanReview.minimumInGap
#print axioms HoffmanReview.columnAtZero
#print axioms HoffmanReview.arithmetic

-- Review/Lean/ReviewUniform.lean
#print axioms HoffmanReview.majorant_eq
#print axioms HoffmanReview.explicit
#print axioms HoffmanReview.word_eq
#print axioms HoffmanReview.algorithm
#print axioms HoffmanReview.allIndices
#print axioms HoffmanReview.select_bound
#print axioms HoffmanReview.oneChoice
