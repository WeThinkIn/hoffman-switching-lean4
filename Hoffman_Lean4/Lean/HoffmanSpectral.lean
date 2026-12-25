import HoffmanDefs

/-! The threshold for a strictly negative subspace in ordered spectral coordinates. -/

noncomputable section
open Matrix
namespace Hoffman
namespace SpectralAux

variable {n : ℕ} {R : Mat (Fin n)}

/-- Congruence by a real matrix acts by substitution on the quadratic form. -/
private theorem congr_q (U G : Mat (Fin n)) (x : Fin n → ℝ) :
    q G (U *ᵥ x) = q (star U * G * U) x := by
  rw [q, q, ← mulVec_mulVec, ← mulVec_mulVec, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, dotProduct_mulVec x, vecMul_transpose]

private theorem in_basis (hR : R.IsHermitian) (t : ℝ) (x : Fin n → ℝ) :
    q (shift (-R) t) ((hR.eigenvectorUnitary : Mat (Fin n)) *ᵥ x) =
      ∑ i, (t - hR.eigenvalues i) * x i ^ 2 := by
  rw [congr_q, ← Unitary.conjStarAlgAut_star_apply (S := ℝ) hR.eigenvectorUnitary,
    shift, map_add, map_neg, map_smul, map_one, hR.conjStarAlgAut_star_eigenvectorUnitary,
    q, add_mulVec, neg_mulVec, smul_mulVec, one_mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- Undo Mathlib's relabelling of the eigenvectors to keep the sorted indices. -/
private theorem ordered_basis (hR : R.IsHermitian) (t : ℝ) :
    ∃ E : (Fin (Fintype.card (Fin n)) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
      ∀ x, q (shift (-R) t) (E x) = ∑ i, (t - hR.eigenvalues₀ i) * x i ^ 2 := by
  let U := hR.eigenvectorUnitary
  let B : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinearMap (U : Mat (Fin n)).mulVecLin (star (U : Mat (Fin n))).mulVecLin
      (by rw [← mulVecLin_mul, U.property.2, mulVecLin_one])
      (by rw [← mulVecLin_mul, U.property.1, mulVecLin_one])
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine ⟨(LinearEquiv.funCongrLeft ℝ ℝ e.symm).trans B, fun x => ?_⟩
  change q _ ((hR.eigenvectorUnitary : Mat (Fin n)) *ᵥ (fun i => x (e.symm i))) = _
  rw [in_basis]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

/-- Extend a vector by zero beyond its last coordinate. -/
private def pad (d m : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun u i := if hi : i.val < d then u ⟨i.val, hi⟩ else 0
  map_add' u v := by ext i; by_cases hi : i.val < d <;> simp [hi]
  map_smul' c u := by ext i; by_cases hi : i.val < d <;> simp [hi]

/-- An ordered diagonal expansion detects the negative index, including zero weights. -/
private theorem diagonal_test {k m : ℕ} (hk : k < m) (a : Fin m → ℝ) (ha : Antitone a)
    (G : Mat (Fin n)) (t : ℝ) (E : (Fin m → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hE : ∀ x, q G (E x) = ∑ i, (t - a i) * x i ^ 2) :
    a ⟨k, hk⟩ ≤ t ↔ NegLe G k := by
  constructor
  · intro ht V
    -- Project the spectral coordinates of V onto the first k positions.
    let W := E.symm.toLinearMap.comp V
    let P := (LinearMap.funLeft ℝ ℝ (fun i : Fin k => (⟨i.val, i.isLt.trans hk⟩ : Fin m))).comp W
    have hker : LinearMap.ker P ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      simp
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hP : P u = 0 := LinearMap.mem_ker.mp hu
    refine ⟨u, hu0, ?_⟩
    have hV : V u = E (W u) := (E.apply_symm_apply (V u)).symm
    rw [hV, hE]
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : i.val < k
    · have hz : W u i = 0 := congrFun hP ⟨i.val, hi⟩
      simp [hz]
    · exact mul_nonneg (sub_nonneg.mpr ((ha (Fin.mk_le_mk.mpr (le_of_not_gt hi))).trans ht))
        (sq_nonneg _)
  · intro hG
    by_contra! ht
    -- All of the first k+1 coordinates have strictly negative weights.
    obtain ⟨u, hu, hq⟩ := hG (E.toLinearMap.comp (pad (k+1) m))
    change 0 ≤ q G (E (pad (k+1) m u)) at hq
    rw [hE] at hq
    refine (not_lt_of_ge hq) (Finset.sum_neg' ?_ ?_)
    · intro i _
      by_cases hi : i.val < k+1
      · have hle : i ≤ (⟨k, hk⟩ : Fin m) := Nat.le_of_lt_succ hi
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht.le.trans (ha hle))) (sq_nonneg _)
      · have hz : pad (k+1) m u i = 0 := dif_neg hi
        simp [hz]
    · obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
        by_contra! h
        exact hu (funext h)
      let i : Fin m := ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
      have hle : i ≤ (⟨k, hk⟩ : Fin m) := Nat.le_of_lt_succ j.isLt
      have hp : pad (k+1) m u i = u j := dif_pos j.isLt
      refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [hp]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr (ht.trans_le (ha hle))) (sq_pos_of_ne_zero hj)

end SpectralAux

/-- The one-based eigenvalue bound is equivalent to the shifted form's inertia bound. -/
theorem spectral : SpectralLaw := by
  intro k n hk R h t
  have hR : R.IsHermitian := Matrix.IsHermitian.ext fun i j => by simpa using h j i
  have hk' : k < Fintype.card (Fin n) := by simpa using hk
  obtain ⟨E, hE⟩ := SpectralAux.ordered_basis hR t
  simpa only [eig, dif_pos hR, Nat.add_sub_cancel, dif_pos hk'] using
    SpectralAux.diagonal_test hk' hR.eigenvalues₀ hR.eigenvalues₀_antitone (shift (-R) t) t E hE

end Hoffman
