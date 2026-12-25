import HoffmanEffectiveDefs

namespace Hoffman.Eff

/-- A fixed positive denominator allows exact recovery of the bounded integer
numerator. Division by it cannot increase the absolute value. -/
theorem gridFacts : GridLaw := by
  intro M p hp _hpM
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp1
  have mem (x : ℝ) : x ∈ grid M p ↔
      ∃ z : ℤ, |z| ≤ (M : ℤ) ∧ (p : ℝ) * x = (z : ℝ) := by
    simp only [grid, Finset.mem_image, Finset.mem_Icc, abs_le,
      div_eq_iff_mul_eq hp0.ne', mul_comm x (p : ℝ)]
  refine ⟨?_, mem, ?_⟩
  · unfold grid
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  · intro x hx
    obtain ⟨z, hz, hpx⟩ := (mem x).mp hx
    calc
      |x| ≤ (p : ℝ) * |x| := le_mul_of_one_le_left (abs_nonneg x) hp1
      _ = |(z : ℝ)| := by rw [← hpx, abs_mul, abs_of_pos hp0]
      _ ≤ (M : ℝ) := by exact_mod_cast hz

end Hoffman.Eff
