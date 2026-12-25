import HoffmanDefs

namespace Hoffman
open Matrix

namespace ZeroAux

variable {n : ℕ}

/-- Add the column pairing in coordinate j. This map may have a kernel. -/
noncomputable def liftColumn (R : Mat (Fin n)) (j : Fin n) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v := v + (R.col j ⬝ᵥ v) • Pi.single j 1
  map_add' v w := by rw [dotProduct_add, add_smul, add_add_add_comm]
  map_smul' c v := by rw [dotProduct_smul, smul_assoc, RingHom.id_apply, smul_add]

private lemma updateForm (R : Mat (Fin n)) (s v : Fin n → ℝ) :
    q (upd R s) v = q R v + (s ⬝ᵥ v)^2 := by
  unfold q upd
  rw [add_mulVec, dotProduct_add, dotProduct_mulVec v (vecMulVec s s),
    vecMul_vecMulVec, smul_dotProduct, smul_eq_mul, dotProduct_comm v s, pow_two]

/-- The difference between the lifted and updated forms is one weighted square. -/
lemma liftForm (R : Mat (Fin n)) (hR : Sym R) (j : Fin n) (v : Fin n → ℝ) :
    q R (liftColumn R j v) =
      q (upd R (R.col j)) v + (1 + R j j) * (R.col j ⬝ᵥ v)^2 := by
  have hj : (R *ᵥ v) j = R.col j ⬝ᵥ v := by
    have hrow : R j = R.col j := funext (hR j)
    change R j ⬝ᵥ v = _
    rw [hrow]
  rw [updateForm]
  change q R (v + (R.col j ⬝ᵥ v) • Pi.single j 1) = _
  unfold q
  rw [mulVec_add, mulVec_smul, mulVec_single_one, add_dotProduct,
    smul_dotProduct, dotProduct_add, dotProduct_smul, single_one_dotProduct,
    Pi.add_apply, hj, Pi.smul_apply, dotProduct_comm v (R.col j)]
  simp only [smul_eq_mul, col_apply]
  ring

private lemma atZero (R : Mat (Fin n)) (v : Fin n → ℝ) :
    0 ≤ q (shift (-R) 0) v ↔ q R v ≤ 0 := by
  simp [shift, q, neg_mulVec, dotProduct_neg]

lemma transfer {k : ℕ} (R : Mat (Fin n)) (hR : Sym R) (j : Fin n)
    (hd : 0 ≤ 1 + R j j) (h : NegLe (shift (-R) 0) k) :
    NegLe (shift (-(upd R (R.col j))) 0) k := by
  intro V
  obtain ⟨u, hu, hq⟩ := h ((liftColumn R j).comp V)
  refine ⟨u, hu, (atZero _ _).mpr ?_⟩
  rw [LinearMap.comp_apply, atZero, liftForm R hR] at hq
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _))) hq

end ZeroAux

/-- Every column preserves the nonpositive eigenvalue bound, including at singular R. -/
theorem zeroColumn : Hoffman.SpectralLaw → Hoffman.ZeroLaw := by
  intro spectral i hi n hn R hR hs he j
  cases i with
  | zero => exact (Nat.lt_irrefl 0 hi).elim
  | succ k =>
    have hsym : Sym (upd R (R.col j)) := by
      intro x y
      simp only [upd, Matrix.add_apply, vecMulVec_apply]
      rw [hR x y, mul_comm]
    have hd : 0 ≤ 1 + R j j := by
      rcases hs j j with h | h <;> rw [h] <;> norm_num
    exact (spectral k n hn _ hsym 0).mpr
      (ZeroAux.transfer R hR j hd ((spectral k n hn R hR 0).mp he))

end Hoffman
