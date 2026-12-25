import ReviewLocal
import ReviewUniform

/-!
# Reading the proof from Theorem 3 to Theorem 1

This route uses the sparse decomposition with its witnesses. The original
library also proves the shift directly. Both arguments feed the same
quantitative compression and selection lemmas. The final step names the
chosen signs and keeps the two cases of the real threshold separate.
-/

set_option autoImplicit false

open Hoffman Matrix
namespace HoffmanReview

/-- Recover the local input of the program theorem from the decomposition.
Only the row-sum bound enters the shift. -/
theorem localFromSplit : Eff.Local := by
  intro k d M p hp hpM X _ _ G palette tests
  have split := Decomposition.onGrid k d M p hp hpM palette tests
  exact Decomposition.forcesShift split

/-- The proof uses one grid, one sample and one tuple of integer sizes.
The five arguments supply the local shift, the obstruction, compression,
retention and conversion back to eigenvalues, in that order. -/
theorem effectiveFromSplit : Eff.Effective :=
  Eff.programStep localFromSplit Eff.patternBound Eff.columnBound Eff.retained
    (Eff.switched Eff.gridFacts)

/-- Keep the actual sign vector at a specified threshold. For `t ≤ 0`
a column suffices. Otherwise use the very same rule at every index. -/
theorem witnessAt {n i : ℕ} (hi : 0 < i) (hin : i ≤ n)
    (R : Matrix (Fin n) (Fin n) ℝ) (sym : Rᵀ = R)
    (signs : ∀ a b, R a b = -1 ∨ R a b = 1)
    (t : ℝ) (ht : eig R i ≤ t) (j : Fin n) :
    let s := if t ≤ 0 then R.col j else select n (hi.trans_le hin) R
    Signs s ∧ eig (R + vecMulVec s s) i ≤ majorant i t := by
  have hr := symmetric_iff.mp sym
  have hs : Signed R := fun a b => (signs a b).symm
  by_cases zero : t ≤ 0
  · simp only [if_pos zero, majorant]
    exact ⟨fun x => hs x j, zeroColumn spectral i hi n hin R hr hs (ht.trans zero) j⟩
  · simp only [if_neg zero, majorant]
    obtain ⟨out, bound⟩ := select_bound n (hi.trans_le hin) R sym signs
    refine ⟨fun a => (out a).symm, (bound i hi hin t ht).trans ?_⟩
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun j => Constants.bound (i - 1) (max 1 j))
      (Finset.self_mem_range_succ ⌈t⌉₊))

/-- The explicit bound, recovered via the alternative proof of the local
input. The hypotheses are only the index, dimension, symmetry and entries. -/
theorem fromDecomposition (i : ℕ) (hi : 0 < i) :
    Monotone (majorant i) ∧ (∀ t ≤ 0, majorant i t = 0) ∧
    ∀ n ≥ i, ∀ R : Matrix (Fin n) (Fin n) ℝ, Rᵀ = R →
      (∀ a b, R a b = -1 ∨ R a b = 1) →
      ∃ x m, atRank i R x ∧ IsLeast (diagonalValues i R) m ∧
        IsLeast (updateValues i R) m ∧ ∀ t, x ≤ t → m ≤ majorant i t := by
  rw [majorant_eq]
  obtain ⟨mono, zero, bound⟩ := Eff.answerStep effectiveFromSplit i hi
  refine ⟨mono, zero, ?_⟩
  intro n hn R sym signs
  have h : R.IsHermitian := isHermitian_iff_isSymm.mpr sym
  obtain ⟨d, s⟩ := commonMinimum hi hn sym
  exact ⟨_, _, (atRank_iff hi hn h).mpr rfl, d, s,
    bound n hn R (symmetric_iff.mp sym) (fun a b => (signs a b).symm)⟩

end HoffmanReview
