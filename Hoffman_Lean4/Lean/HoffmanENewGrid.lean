import HoffmanEffectiveDefs

/-! A common denominator for the scalar Schur reduction. -/

open Matrix
namespace Hoffman.Eff
namespace NewGridAux

/-- Taking a dot product with the integer test multiplies the numerator budget
by at most its mass. The denominator stays unchanged. -/
private lemma scaledDot {I : Type} [Fintype I] {b M p : ℕ} (hi : Fintype.card I ≤ b)
    {v : I → ℤ} (hv : ∀ i, |v i| ≤ (width b M : ℤ))
    {A : ℤ} (hA : 0 ≤ A) (r : I → ℝ)
    (hr : ∀ i, ∃ a : ℤ, |a| ≤ A ∧ (p : ℝ) * r i = a) :
    ∃ u : ℤ, |u| ≤ A * (mass b M : ℤ) ∧
      (p : ℝ) * (r ⬝ᵥ (fun i => (v i : ℝ))) = u := by
  choose a ha he using hr
  refine ⟨∑ i, a i * v i, ?_, ?_⟩
  · calc
      _ ≤ ∑ i, |a i * v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : I, A * (width b M : ℤ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (ha i) (hv i) (abs_nonneg _) hA
      _ = (Fintype.card I : ℤ) * (A * (width b M : ℤ)) := by simp
      _ ≤ (b : ℤ) * (A * (width b M : ℤ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
      _ = _ := by rw [mass, Nat.cast_mul, mul_left_comm]
  · simp only [dotProduct, Finset.mul_sum, Int.cast_sum, Int.cast_mul, ← mul_assoc, he]

/-- Bound a corrected numerator without evaluating the width recurrence. -/
private lemma numeratorBound {m l t a u v : ℤ} (hm : 0 ≤ m) (hl : 0 ≤ l)
    (ht : |t| ≤ m * l ^ 2) (ha : |a| ≤ m) (hu : |u| ≤ m * l) (hv : |v| ≤ m * l) :
    |t * a + u * v| ≤ 2 * m ^ 2 * l ^ 2 + 1 := by
  calc
    _ ≤ |t * a| + |u * v| := abs_add_le _ _
    _ ≤ (m * l ^ 2) * m + (m * l) * (m * l) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul ht ha (abs_nonneg _) (by positivity))
        (mul_le_mul hu hv (abs_nonneg _) (by positivity))
    _ = 2 * m ^ 2 * l ^ 2 := by ring
    _ ≤ _ := le_add_of_nonneg_right zero_le_one

/-- Clearing the scalar correction only requires the energy to be nonzero. -/
private lemma clearEntry (p g x y δ : ℝ) (hd : δ ≠ 0) :
    p * (-(p * δ)) * (g - δ⁻¹ * (x * y)) =
      -(p * δ) * (p * g) + (p * x) * (p * y) := by
  calc
    _ = -(p * δ) * (p * g) + (p * x) * (p * y) * (δ * δ⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hd, mul_one]

end NewGridAux

open NewGridAux

/-- All entries of the reduced matrix share the denominator obtained by
multiplying the original denominator by the absolute scaled energy. -/
theorem newGrid : GridLaw → NewGrid := by
  intro law b M p hp hM X I _ hi G f v hG hv x δ hd
  have entries := fun i j => ((law M p hp hM).2.1 (G i j)).mp (hG i j)
  let w := (G.submatrix id f) *ᵥ x
  have rows (i : X) : ∃ a : ℤ, |a| ≤ (M : ℤ) * (mass b M : ℤ) ∧
      (p : ℝ) * w i = a :=
    scaledDot hi hv (Int.natCast_nonneg M) (fun j => G i (f j)) (fun j => entries i (f j))
  have energy : ∃ e : ℤ, |e| ≤ (M : ℤ) * (mass b M : ℤ) ^ 2 ∧ (p : ℝ) * δ = e := by
    have eq : δ = (fun i => w (f i)) ⬝ᵥ x := dotProduct_comm x ((G.submatrix f f) *ᵥ x)
    rw [eq, sq, ← mul_assoc]
    exact scaledDot hi hv (by positivity) (fun i => w (f i)) (fun i => rows (f i))
  obtain ⟨e, he, heq⟩ := energy
  have heNeg : e < 0 := by
    have h : (e : ℝ) < 0 := heq ▸ mul_neg_of_pos_of_neg (by exact_mod_cast hp : (0 : ℝ) < p) hd
    exact_mod_cast h
  let t := (-e).toNat
  have ht : (t : ℤ) = -e := Int.toNat_of_nonneg (neg_pos.mpr heNeg).le
  have htPos : 0 < t := by omega
  have htBound : |(t : ℤ)| ≤ (M : ℤ) * (mass b M : ℤ) ^ 2 := by
    rw [ht, abs_neg]
    exact he
  have hp' : 1 ≤ p * t := Nat.mul_pos hp htPos
  have hM' : p * t ≤ gridNext M b := by
    have htNat : t ≤ M * (mass b M) ^ 2 := by
      rw [abs_of_nonneg (Int.natCast_nonneg t)] at htBound
      exact_mod_cast htBound
    calc
      _ ≤ M * (M * (mass b M) ^ 2) := Nat.mul_le_mul hM htNat
      _ = M ^ 2 * (mass b M) ^ 2 := by rw [← mul_assoc, sq M]
      _ ≤ 2 * M ^ 2 * (mass b M) ^ 2 := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
      _ ≤ _ := Nat.le_succ _
  refine ⟨p * t, hp', hM', ?_⟩
  intro i j
  obtain ⟨a, ha, haeq⟩ := entries i j
  obtain ⟨u, hu, hueq⟩ := rows i
  obtain ⟨z, hz, hzeq⟩ := rows j
  apply ((law _ _ hp' hM').2.1 _).mpr
  refine ⟨(t : ℤ) * a + u * z, ?_, ?_⟩
  · simp only [gridNext, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact numeratorBound (by positivity) (by positivity) htBound ha hu hz
  · have htReal : (t : ℝ) = -((p : ℝ) * δ) := by
      rw [heq]
      exact_mod_cast ht
    change ((p * t : ℕ) : ℝ) * (G i j - δ⁻¹ * (w i * w j)) = _
    rw [Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      htReal, ← haeq, ← hueq, ← hzeq]
    exact clearEntry _ _ _ _ _ hd.ne

end Hoffman.Eff
