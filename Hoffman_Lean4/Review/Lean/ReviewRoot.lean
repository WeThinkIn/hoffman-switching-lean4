import AllProofs
import ReviewDerivation
import ReviewChoices
import ReviewGraph
import ReviewThreshold
import ReviewCycle

/-!
# Entry point for replay

* `HoffmanReview.hoffman` is the concise statement with attained minima.
* `HoffmanReview.fromDecomposition` gives the same sublevel guarantee
  with the explicit majorant via the sparse local theorem.
* `HoffmanReview.oneChoice` separates the simultaneous guarantee from
  the implementation and query count in `HoffmanReview.algorithm`.
* `HoffmanReview.localInertia` and `HoffmanReview.gridInertia` express
  the principal tests by counting negative characteristic roots.

The original root and all nine original clients remain in `AllProofs`.
No proof imports the audit scripts, tests or generated reports.
-/
