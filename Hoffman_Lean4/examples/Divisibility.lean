import GoalRoot

/-!
Every eigenvalue of the rank-one update of a sign matrix is twice a
real algebraic integer. This also obstructs equality for some nonrational
eigenvalues, without any condition on the order of the matrix.
-/
open Hoffman Matrix Polynomial
set_option autoImplicit false
namespace Divisibility
variable {n : ℕ}

/-- An eigenvalue of the updated matrix, divided by two, satisfies a monic
polynomial with integer coefficients. No symmetry assumption is needed here. -/
theorem integralHalf {R : Mat (Fin n)} (hs : Signed R) {s : Fin n → ℝ} (hv : Signs s)
    {a : ℝ} (he : (upd R s).charpoly.eval a = 0) : IsIntegral ℤ (a / 2) := by
  classical
  have even (x y : Fin n) : ∃ v : ℤ, (v : ℝ) = (upd R s x y) / 2 := by
    use if R x y = s x * s y then (if R x y = 1 then 1 else -1) else 0
    rcases hs x y with h|h <;> rcases hv x with hx|hx <;> rcases hv y with hy|hy <;>
      norm_num [upd, vecMulVec_apply, h, hx, hy]
  choose m hm using even
  let B : Matrix (Fin n) (Fin n) ℤ := of m
  have hentries (x y : Fin n) :
      B.map (algebraMap ℤ ℝ) x y = upd R s x y / 2 := by
    change (m x y : ℝ) = _
    exact hm _ _
  refine ⟨B.charpoly, B.charpoly_monic, ?_⟩
  rw [← eval_map, ← charpoly_map, eval_charpoly]
  have half : scalar (Fin n) (a/2) - B.map (algebraMap ℤ ℝ) =
      (1/2 : ℝ) • (scalar (Fin n) a - upd R s) := by
    ext x y
    rw [Matrix.sub_apply, hentries, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
        scalar_apply, scalar_apply]
    by_cases h : x = y <;> simp [h] <;> ring
  rw [eval_charpoly] at he
  rw [half, det_smul, he, mul_zero]

/-- Strict increase whenever the original value divided by two is not integral. -/
theorem strict {R : Mat (Fin n)} (hr : Sym R) (hs : Signed R)
    (i : ℕ) (hi : 0 < i) (hin : i ≤ n) (ha : ¬ IsIntegral ℤ (eig R i / 2)) :
    eig R i < best R i := by
  obtain ⟨s, h⟩ := (minimum n R i).1
  have he : eig (upd R s.val) i = best R i :=
    ((switching n R hr s.val s.property).2 i).symm.trans h
  rw [← he]
  refine lt_of_le_of_ne (updateMonotone i n hi hin R hr s.val) ?_
  intro hsame
  have ht : Sym (upd R s.val) := by
    intro x y
    simp only [upd, Matrix.add_apply, vecMulVec_apply, hr x y, mul_comm (s.val x) (s.val y)]
  have hA : (upd R s.val).IsHermitian := IsHermitian.ext fun x y => by simpa using ht y x
  have hk : i - 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  apply ha
  rw [hsame]
  apply integralHalf hs s.property
  apply isRoot_of_mem_roots
  rw [hA.roots_charpoly_eq_eigenvalues₀, eig, dif_pos hA, dif_pos hk]
  exact Multiset.mem_map.mpr ⟨⟨i-1, hk⟩, by simp, rfl⟩

#print axioms integralHalf
#print axioms strict
end Divisibility

