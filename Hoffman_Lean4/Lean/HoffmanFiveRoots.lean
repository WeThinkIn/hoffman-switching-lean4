import HoffmanCompanionDefs
import Mathlib.Tactic.LinearCombination

/-! Ordered third eigenvalues of the five characteristic polynomials. -/

namespace Hoffman.Five
open Polynomial

/-- Sorting preserves repeated factors. The one-based third eigenvalue comes
from index two in the list supplied by the Hermitian spectral theorem. -/
private theorem third_of_factors (A : Mat (Fin 5)) (h : Sym A)
    (a b c d e : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hde : e ≤ d)
    (hf : ∀ x : ℝ, A.charpoly.eval x = (x-a)*(x-b)*(x-c)*(x-d)*(x-e)) :
    eig A 3 = c := by
  have hA : A.IsHermitian := Matrix.IsHermitian.ext fun i j => by simpa using h j i
  have hp : A.charpoly = (([a,b,c,d,e] : Multiset ℝ).map (fun r => X - C r)).prod := by
    apply Polynomial.funext
    intro x
    rw [hf, Multiset.map_coe, Multiset.prod_coe]
    simp [mul_assoc]
  have hs := hA.sort_roots_charpoly_eq_eigenvalues₀
  rw [hp, roots_multiset_prod_X_sub_C, Multiset.map_coe, Multiset.coe_sort] at hs
  have hl : List.ofFn hA.eigenvalues₀ = [a,b,c,d,e] := by
    rw [← hs]
    change [a,b,c,d,e].mergeSort (fun x y => decide (x ≥ y)) = _
    apply List.mergeSort_of_pairwise
    simp [List.pairwise_cons]
    all_goals grind
  have hi : 3 - 1 < Fintype.card (Fin 5) := by simp
  rw [eig, dif_pos hA, dif_pos hi]
  have hx := congrArg (fun l : List ℝ => l[2]?) hl
  rw [List.getElem?_ofFn, dif_pos hi] at hx
  exact Option.some.inj hx

/-- Subtract the equations at two distinct roots and cancel their difference. -/
private theorem divided (a b : ℝ) (hne : a ≠ b)
    (ha : a^3 - 8*a^2 + 8 = 0) (hb : b^3 - 8*b^2 + 8 = 0) :
    a^2 + a*b + b^2 - 8*(a+b) = 0 := by
  apply (mul_eq_zero.mp (show (a-b)*(a^2 + a*b + b^2 - 8*(a+b)) = 0 by
    linear_combination ha - hb)).resolve_left (sub_ne_zero.mpr hne)

private theorem cubic_factors (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (ha : a^3 - 8*a^2 + 8 = 0) (hb : b^3 - 8*b^2 + 8 = 0)
    (hc : c^3 - 8*c^2 + 8 = 0) (x : ℝ) :
    x^3 - 8*x^2 + 8 = (x-a)*(x-b)*(x-c) := by
  have h₁ := divided a b hab.ne ha hb
  have h₂ := divided b c hbc.ne hb hc
  have hsum : a+b+c-8 = 0 := by
    apply (mul_eq_zero.mp (show (a-c)*(a+b+c-8) = 0 by
      linear_combination h₁ - h₂)).resolve_left (sub_ne_zero.mpr (hab.trans hbc).ne)
  linear_combination ha + (x-a)*h₁ + (x-a)*(x-b)*hsum

/-- Locate the three distinct real roots by exact sign tests. -/
private theorem cubic_intervals :
    ∃ a b c : ℝ, (-1 < a ∧ a < 0) ∧ (16/15 < b ∧ b < 2) ∧ (7 < c ∧ c < 8) ∧
      a^3 - 8*a^2 + 8 = 0 ∧ b^3 - 8*b^2 + 8 = 0 ∧ c^3 - 8*c^2 + 8 = 0 := by
  let f : ℝ → ℝ := fun x => x^3 - 8*x^2 + 8
  have hf : Continuous f := by
    unfold f
    exact ((continuous_id.pow 3).sub (continuous_const.mul (continuous_id.pow 2))).add
      continuous_const
  obtain ⟨a, ha, ea⟩ := intermediate_value_Ioo (show (-1 : ℝ) ≤ 0 by norm_num)
    hf.continuousOn (show 0 ∈ Set.Ioo (f (-1)) (f 0) by norm_num [f])
  obtain ⟨b, hb, eb⟩ := intermediate_value_Ioo' (show (16 : ℝ)/15 ≤ 2 by norm_num)
    hf.continuousOn (show 0 ∈ Set.Ioo (f 2) (f (16/15)) by norm_num [f])
  obtain ⟨c, hc, ec⟩ := intermediate_value_Ioo (show (7 : ℝ) ≤ 8 by norm_num)
    hf.continuousOn (show 0 ∈ Set.Ioo (f 7) (f 8) by norm_num [f])
  exact ⟨a, b, c, ha, hb, hc, ea, eb, ec⟩

/-- Third eigenvalues for the base polynomial and each update polynomial. -/
theorem spectra : FiveSpectra := by
  obtain ⟨a, ρ, c, ⟨ha, ha'⟩, ⟨hr, hr'⟩, ⟨hc, _⟩, ea, er, ec⟩ := cubic_intervals
  refine ⟨ρ, hr, hr', er, ?_⟩
  intro A hA
  have s5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have s13 := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  have l5 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have u5 : Real.sqrt 5 < 3 := by nlinarith
  have l13 : 3 < Real.sqrt 13 := by nlinarith [Real.sqrt_nonneg 13]
  have u13 : Real.sqrt 13 < 4 := by nlinarith
  have fq (x : ℝ) : x^2 - 2*x - 4 = (x-(1+Real.sqrt 5))*(x-(1-Real.sqrt 5)) := by
    linear_combination s5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    refine third_of_factors A hA (1+Real.sqrt 5) (1+Real.sqrt 5) 1 (1-Real.sqrt 5)
      (1-Real.sqrt 5) le_rfl (by linarith) (by linarith) le_rfl ?_
    intro x
    simp [hp, p₀, q₀, fq]
    ring
  · intro hp
    refine third_of_factors A hA 6 (1+Real.sqrt 5) (1+Real.sqrt 5) (1-Real.sqrt 5)
      (1-Real.sqrt 5) (by linarith) le_rfl (by linarith) le_rfl ?_
    intro x
    simp [hp, pA, q₀, fq]
    ring
  · intro hp
    refine third_of_factors A hA (3+Real.sqrt 13) (1+Real.sqrt 5) 2 (3-Real.sqrt 13)
      (1-Real.sqrt 5) (by linarith) (by linarith) (by linarith) (by linarith) ?_
    intro x
    have fb : x^2 - 6*x - 4 = (x-(3+Real.sqrt 13))*(x-(3-Real.sqrt 13)) := by
      linear_combination s13
    simp [hp, pB, q₀, fq, fb]
    ring
  · intro hp
    refine third_of_factors A hA (3+Real.sqrt 5) (1+Real.sqrt 5) 2 (3-Real.sqrt 5)
      (1-Real.sqrt 5) (by linarith) (by linarith) (by linarith) (by linarith) ?_
    intro x
    have fc : x^2 - 6*x + 4 = (x-(3+Real.sqrt 5))*(x-(3-Real.sqrt 5)) := by
      linear_combination s5
    simp [hp, pC, q₀, fq, fc]
    ring
  · intro hp
    refine third_of_factors A hA c (1+Real.sqrt 5) ρ a (1-Real.sqrt 5)
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    intro x
    have fd := cubic_factors a ρ c (by linarith) (by linarith) ea er ec x
    simp [hp, pD, q₀, fq, fd]
    ring

end Hoffman.Five
