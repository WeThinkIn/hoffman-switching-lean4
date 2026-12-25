import GoalRoot

/-!
The same rule bounds all indices, but an attaining sign vector cannot
be the same at every index in any signed matrix of order at least two.
-/
open Hoffman Matrix
set_option autoImplicit false
noncomputable section
namespace Simultaneous

variable {n : ℕ} {R : Mat (Fin n)} {s : Fin n → ℝ}

private theorem herm (hR : Sym R) (v : Fin n → ℝ) : (upd R v).IsHermitian := by
  apply IsHermitian.ext
  intro x y
  simp only [upd, Matrix.add_apply, vecMulVec_apply, star_trivial,
    hR y x, mul_comm (v y) (v x)]

private theorem size (hs : Signs s) : s ⬝ᵥ s = n := by
  have hit (j : Fin n) : s j * s j = 1 := by
    rcases hs j with h|h <;> simp [h]
  simp [dotProduct, hit]

private theorem first (R : Mat (Fin n)) (hs : Signs s) :
    (upd R s).trace = R.trace + n := by
  rw [upd, trace_add, trace_vecMulVec, size hs]

private theorem second (R : Mat (Fin n)) (hs : Signs s) :
    (upd R s * upd R s).trace = (R * R).trace + 2 * q R s + (n : ℝ)^2 := by
  rw [upd, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add,
      trace_mul_comm (vecMulVec s s) R, mul_vecMulVec, trace_vecMulVec,
      mul_vecMulVec, trace_vecMulVec]
  rw [dotProduct_comm (R *ᵥ s) s, dotProduct_comm (_ *ᵥ s) s,
    dotProduct_mulVec s (vecMulVec s s), vecMul_vecMulVec, smul_dotProduct,
    smul_eq_mul, size hs, q]
  ring

private theorem squareTrace {M : Mat (Fin n)} (h : M.IsHermitian) :
    (M * M).trace = ∑ j, (h.eigenvalues j)^2 := by
  let U : Mat (Fin n) := h.eigenvectorUnitary
  have hU : U * star U = 1 := h.eigenvectorUnitary.property.2
  have hd : star U * M * U = diagonal h.eigenvalues := by
    have hdiag := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hdiag
    simpa only [U, RCLike.ofReal_real_eq_id, Function.id_comp] using hdiag
  calc
    _ = (star U * (M * M) * U).trace := by rw [trace_mul_cycle, hU, one_mul]
    _ = (star U * M * U * (star U * M * U)).trace := by
      rw [← mul_assoc _ _ U, ← mul_assoc (star U * M * U) (star U) M,
          mul_assoc (star U * M) U (star U),
          hU, mul_one, mul_assoc (star U) M M]
    _ = _ := by rw [hd, diagonal_mul_diagonal, trace_diagonal]; simp [pow_two]

private theorem order {A B : Mat (Fin n)} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (le : ∀ i, 0 < i → i ≤ n → eig A i ≤ eig B i) (ht : A.trace = B.trace) :
    (A * A).trace = (B * B).trace := by
  have hs (j : Fin (Fintype.card (Fin n))) : ha.eigenvalues₀ j ≤ hb.eigenvalues₀ j := by
    have hj : j.val + 1 ≤ n := by
      have hz := j.isLt
      have hsize := Fintype.card_fin n
      omega
    have h := le (j.val + 1) (Nat.succ_pos _) hj
    simpa only [eig, dif_pos ha, dif_pos hb, Nat.add_sub_cancel, dif_pos j.isLt] using h
  have he (j : Fin n) : ha.eigenvalues j ≤ hb.eigenvalues j := hs _
  rw [ha.trace_eq_sum_eigenvalues, hb.trace_eq_sum_eigenvalues] at ht
  simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
  have hall := (Finset.sum_eq_sum_iff_of_le (fun j _ => he j)).mp ht
  rw [squareTrace ha, squareTrace hb]
  exact Finset.sum_congr rfl fun j hj => by rw [hall j hj]

/-- Comparing four vectors that differ only at two coordinates isolates the
corresponding off-diagonal entry of the original matrix. -/
private theorem detect (hr : Sym R) (c : ℝ)
    (const : ∀ s, Signs s → q R s = c) (x y : Fin n) (h : x ≠ y) : R x y = 0 := by
  let a : Fin n → ℝ := 1 - (2 : ℝ) • Pi.single x (1 : ℝ)
  let b : Fin n → ℝ := 1 - (2 : ℝ) • Pi.single y (1 : ℝ)
  let w : Fin n → ℝ := a - (2 : ℝ) • Pi.single y (1 : ℝ)
  have ha : Signs a := by
    intro i
    by_cases hi : i = x <;> norm_num [a, Pi.single_apply, hi]
  have hb : Signs b := by
    intro i
    by_cases hi : i = y <;> norm_num [b, Pi.single_apply, hi]
  have hw : Signs w := by
    intro i
    by_cases hi : i = x
    · subst i
      norm_num [w, a, Pi.single_apply, h]
    · by_cases hj : i = y <;> norm_num [w, a, Pi.single_apply, hi, hj, h, Ne.symm h]
  have e : q R w - q R a - q R b + q R 1 = 8 * R x y := by
    simp only [q, w, a, b, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, mulVec_single_one,
      single_one_dotProduct, Matrix.col_apply, hr y x]
    ring
  rw [const w hw, const a ha, const b hb, const 1 (fun _ => Or.inl rfl)] at e
  linarith only [e]

/-- Attainment at all positions fails as soon as there is a nonzero
off-diagonal entry. This version specializes to arbitrary sign matrices. -/
theorem noCommon (hn : 2 ≤ n) (hr : Sym R) (hs : Signed R) :
    ¬ ∃ s : Fin n → ℝ, Signs s ∧
      ∀ i : ℕ, 0 < i → i ≤ n → eig (upd R s) i = best R i := by
  rintro ⟨s, hsg, hmin⟩
  have hq (v : Fin n → ℝ) (hv : Signs v) : q R v = q R s := by
    have comp (i : ℕ) (hi : 0 < i) (hin : i ≤ n) : eig (upd R s) i ≤ eig (upd R v) i := by
      rw [hmin i hi hin, ← (switching n R hr v hv).2 i]
      exact (minimum n R i).2 ⟨⟨v,hv⟩, rfl⟩
    have eq := order (herm hr s) (herm hr v) comp ((first R hsg).trans (first R hv).symm)
    rw [second R hsg, second R hv] at eq
    linarith only [eq]
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have h := detect hr _ hq x y (by simp [x, y])
  rcases hs x y with e|e <;> linarith only [h,e]

#print axioms noCommon
end Simultaneous

