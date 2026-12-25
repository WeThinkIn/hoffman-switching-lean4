import HoffmanELocal
import HoffmanETests
import HoffmanERetention
import HoffmanEGrid
import HoffmanESwitched
import HoffmanEProgram
import HoffmanEMajorant

namespace Hoffman.Eff

/-- The same program signs satisfy the integer bound throughout each spectral sublevel set. -/
theorem effective : Effective :=
  programStep localGrid patternBound columnBound retained (switched gridFacts)

/-- The switching minimum admits the specified monotone majorant, zero on nonpositive inputs. -/
theorem hoffman : AnswersWithBound :=
  answerStep effective

end Hoffman.Eff
