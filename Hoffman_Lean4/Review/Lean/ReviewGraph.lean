import ReviewStatement
import examples.GraphSwitching

/-!
# When the input comes from a graph

For a simple graph write `A` for the adjacency matrix and `S = J − I − 2A`
for the Seidel matrix. A sign vector complements exactly the crossing edges.
The converse retains the additive cost of changing the diagonal.
-/

set_option autoImplicit false

open Matrix Hoffman GraphSwitching
namespace HoffmanReview

variable {i : ℕ}

/-- A bound at a fixed graph threshold with the factor 2 left visible. -/
def graphBoundAt (i : ℕ) (t C : ℝ) : Prop :=
  ∀ n ≥ i, ∀ A : Matrix (Fin n) (Fin n) ℝ, Simple A → eig (-seidel A) i - 1 ≤ t →
    ∃ s : Fin n → ℝ, Signs s ∧ 2 * eig (cut A s) i ≤ C

/-- Corollary 9. A bound on matrices gives one on graphs with no loss.
In reverse, a graph bound incurs at most 2 from the diagonal. -/
theorem graphComparison (hi : 0 < i) (t : ℝ) :
    graphBoundAt i t (beta i t) ∧
    ∀ C : ℝ, 0 ≤ C → graphBoundAt i t C → beta i t ≤ C + 2 := by
  constructor
  · intro n hn A simple ht
    obtain ⟨spec, m, least, eq, _⟩ := GraphSwitching.graphBound simple i hi hn
    obtain ⟨s, signs, attained⟩ := least.1
    refine ⟨s, signs, ?_⟩
    rw [attained, ← eq]
    have sym : Hoffman.Sym (base A) := by
      intro a b
      simp [base, J, simple.1 a b]
    have signed : Signed (base A) := by
      intro a b
      rcases simple.2.2 a b with h | h <;> norm_num [base, J, h]
    exact (beta_isLUB hi t).1
      (Or.inr ⟨n, hn, base A, sym, signed, spec.trans_le ht, rfl⟩)
  · intro C nonneg graph
    apply (beta_isLUB hi t).2
    rintro m (rfl | ⟨n, hn, R, hr, signs, ht, rfl⟩)
    · positivity
    · refine GraphSwitching.transfer hi t C ?_ hn hr signs ht
      intro n hn A ha le
      rw [(GraphSwitching.graphBound ha i hi hn).1] at le
      exact graph n hn A ha le

end HoffmanReview
