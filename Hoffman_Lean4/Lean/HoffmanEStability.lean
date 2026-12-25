import HoffmanEffectiveDefs

/-! Quantitative separation of a failed grid test from every PSD matrix. -/

namespace Hoffman.Eff
open Finset Matrix

namespace StabilityAux
variable {X : Type} [Fintype X]

/-- The two finite sums in the quadratic error factor into the square of the ℓ¹ norm. -/
private lemma energy (A B : Mat X) (x : X → ℝ) {δ : ℝ}
    (close : ∀ i j, |B i j - A i j| ≤ δ) :
    q B x - q A x ≤ δ * (∑ i, |x i|)^2 := by
  have expand (G : Mat X) : q G x = ∑ i, ∑ j, x i * (G i j * x j) := by
    simp only [q, mulVec, dotProduct, Finset.mul_sum]
  rw [expand, expand, ← sum_sub_distrib, sq, sum_mul, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  calc
    _ = (B i j - A i j) * (x i * x j) := by ring
    _ ≤ |(B i j - A i j) * (x i * x j)| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (close i j) (by positivity)

private lemma mass_bound {b M : ℕ} (size : Fintype.card X ≤ b) (v : X → ℤ)
    (hv : ∀ i, |v i| ≤ (width b M : ℤ)) :
    (∑ i, |(v i : ℝ)|) ≤ (mass b M : ℝ) := by
  calc
    _ ≤ ∑ _i : X, (width b M : ℝ) := sum_le_sum fun i _ => by exact_mod_cast hv i
    _ = (Fintype.card X : ℝ) * width b M := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mass, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)

/-- The successor in the threshold gives a strict bound even for zero error. -/
private lemma scaled_error {M p K h L : ℕ} (hp : p ≤ M)
    (hh : 4 * K * M * M * L^2 + 1 ≤ h) :
    (p : ℝ) * (4 * K * M / (h : ℝ) * (L : ℝ)^2) < 1 := by
  have ht : 4 * K * M * p * L^2 < h :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp))
      (Nat.lt_of_succ_le hh)
  have hpos : (0 : ℝ) < h := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ht)
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ hpos, one_mul]
  calc
    _ = 4 * (K : ℝ) * M * p * (L : ℝ)^2 := by ring
    _ < _ := by exact_mod_cast ht

end StabilityAux

open StabilityAux in
/-- A perturbation within the prescribed radius preserves the negative certificate. -/
theorem stability : GapLaw → StableLaw := by
  intro gap M p K b h hp hpM hh X _ size A B sym entries hB close
  by_contra fail
  obtain ⟨v, hv, hneg⟩ := gap b M p hp hpM X size A sym entries fail
  let x : X → ℝ := fun i => v i
  have hx : (∑ i, |x i|) ≤ (mass b M : ℝ) := mass_bound size v hv
  have err : (p : ℝ) * (q B x - q A x) < 1 := by
    apply lt_of_le_of_lt _ (scaled_error (K := K) (h := h) (L := mass b M) hpM hh)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
    exact (energy A B x close).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2) (by positivity))
  rw [mul_sub] at err
  change (p : ℝ) * q A x ≤ -1 at hneg
  linarith only [err, hneg, mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (hB x)]

end Hoffman.Eff
