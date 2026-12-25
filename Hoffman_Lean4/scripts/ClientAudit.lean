import AllProofs

/-! Public theorem reports. Run after building from the repository root. -/

-- HoffmanRoots.lean
#print axioms HoffmanRoots.ordered
#print axioms HoffmanRoots.byRoots

-- examples/UseTheorems.lean
#print axioms HoffmanExamples.allIndices
#print axioms HoffmanExamples.cycleInterval
#print axioms HoffmanExamples.sublevel
#print axioms HoffmanExamples.third
#print axioms HoffmanExamples.lowerAtOne
#print axioms HoffmanExamples.programAtThree

-- examples/FixedParameters.lean
#print axioms FixedParameters.linearReads
#print axioms FixedParameters.output
#print axioms FixedParameters.linearSelector

-- examples/Decomposition.lean
#print axioms Decomposition.finiteAlphabet
#print axioms Decomposition.onGrid
#print axioms Decomposition.principalTests
#print axioms Decomposition.forcesShift

-- examples/GraphSwitching.lean
#print axioms GraphSwitching.identity
#print axioms GraphSwitching.graphBound
#print axioms GraphSwitching.diagonalBounds
#print axioms GraphSwitching.transfer

-- examples/ZeroExample.lean
#print axioms ZeroExample.columnOptimal
#print axioms ZeroExample.four

-- examples/Divisibility.lean
#print axioms Divisibility.integralHalf
#print axioms Divisibility.strict

-- examples/Simultaneous.lean
#print axioms Simultaneous.noCommon

-- examples/Threshold.lean
#print axioms Threshold.inertia
#print axioms Threshold.atThreshold
#print axioms Threshold.minimumTest
