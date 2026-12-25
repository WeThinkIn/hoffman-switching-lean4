import HoffmanEGrid
import HoffmanEWitness
import HoffmanEGap
import HoffmanEStability
import HoffmanECloud
import HoffmanERounding
import HoffmanEAnchors
import HoffmanEFitting
import HoffmanERamsey
import HoffmanEBase
import HoffmanENewGrid
import HoffmanETypes
import HoffmanEDescent

namespace Hoffman.Eff

/-- The test order and diagonal shift in `levels` work uniformly over all
admissible common denominators and all finite matrix orders. -/
theorem localGrid : Local := by
  have energyGap : GapLaw := gap gridFacts witness
  have shortTests : Rounding := rounding gridFacts (stability energyGap)
  have boundedAnchors : Anchors := anchors (cloud gridFacts) shortTests
  have baseCase : Base := base gridFacts boundedAnchors fitting twoColors
  exact inductionStep baseCase energyGap (newGrid gridFacts) (newTypes gridFacts)

end Hoffman.Eff
