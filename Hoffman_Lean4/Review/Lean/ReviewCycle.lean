import ReviewStatement
import ReviewUniform
import examples.UseTheorems

/-!
# A worked example at index three

The value of the minimum is fixed by a cubic and an isolating interval.
The selector has a different job. Its output value is exactly 2 here.
-/

set_option autoImplicit false

open Matrix Hoffman
namespace HoffmanReview

/-- The cyclic five-by-five matrix has third eigenvalue 1. Its optimal
third eigenvalue after updating is the unique root in (1,2). -/
theorem fiveCycle :
    eig Five.R 3 = 1 ∧
    ∃! ρ : ℝ, 1 < ρ ∧ ρ < 2 ∧ ρ^3 - 8 * ρ^2 + 8 = 0 := by
  obtain ⟨_, _, initial, _, _, _, _, _, ρ, lo, hi, root, _, _, eq⟩ := Five.tight
  refine ⟨initial, ρ, ⟨by linarith, hi, root⟩, ?_⟩
  rintro x ⟨hx, hx', poly⟩
  exact ((HoffmanExamples.cycleInterval.2.2 x hx hx').mp poly).trans eq

/-- The mathematical optimum and the actual output, in one comparison.
The strict interval uses rational endpoints, not floating-point estimates. -/
theorem optimum_vs_rule :
    let ρ := best Five.R 3
    (1074803154045 : ℝ) / 1000000000000 < ρ ∧ ρ < (1074803154055 : ℝ) / 1000000000000 ∧
    ρ^3 - 8 * ρ^2 + 8 = 0 ∧
    IsLeast (updateValues 3 Five.R) ρ ∧
    eig (Five.R + vecMulVec Five.optimum Five.optimum) 3 = ρ ∧
    Alg.matrix Five.input = Five.R ∧
    word Five.input (by decide) = Five.chosen ∧
    (Selector.run Five.input (by decide)).val = [true, true, true, true, false] ∧
    (Selector.run Five.input (by decide)).cost = 15 ∧
    eig (Five.R + vecMulVec Five.chosen Five.chosen) 3 = 2 := by
  obtain ⟨sym, _, _, matrix, bits, cost, wordEq, chosen, ρ, _, _, poly, _, opt, eq⟩ := Five.tight
  obtain ⟨lo, hi, _⟩ := HoffmanExamples.cycleInterval
  have least := (commonMinimum (i := 3) (by decide) (by decide) (symmetric_iff.mpr sym)).2
  rw [Selector.run_eq, word_eq]
  exact ⟨lo, hi, eq.symm ▸ poly, least, opt.trans eq.symm, matrix, wordEq, bits, cost, chosen⟩

/-- Any candidate answer, even a nonmonotone one, must reach the cubic
root at the *single* input 1. This gives a lower bound, not an evaluation
of the all-orders supremum β₃(1). -/
theorem lowerAtOne (f : ℝ → ℝ)
    (bound : ∀ n ≥ 3, ∀ R : Matrix (Fin n) (Fin n) ℝ, Rᵀ = R →
      (∀ a b, R a b = -1 ∨ R a b = 1) →
      ∃ x m, atRank 3 R x ∧ IsLeast (diagonalValues 3 R) m ∧
        IsLeast (updateValues 3 R) m ∧ m ≤ f x) :
    ∀ ρ : ℝ, 1 < ρ → ρ < 2 → ρ^3 - 8 * ρ^2 + 8 = 0 → ρ ≤ f 1 := by
  intro ρ lo hi poly
  obtain ⟨sym, signs, initial, _⟩ := Five.tight
  have h := (pointwise_iff (by decide : 0 < 3) f).mp bound 5 (by decide) Five.R sym signs
  rw [initial] at h
  exact ((HoffmanExamples.cycleInterval.2.2 ρ lo hi).mp poly).trans_le h

/-- In particular the least nonnegative monotone answer is strictly above 1. -/
theorem beta_three :
    (1074803154045 : ℝ) / 1000000000000 < beta 3 1 := by
  obtain ⟨sym, signs, initial, _⟩ := Five.tight
  have h := (beta_least (by decide : 0 < 3)).1.2.2 5 (by decide) Five.R sym signs
  rw [initial] at h
  exact HoffmanExamples.cycleInterval.1.trans_le h

end HoffmanReview
