import HoffmanEffectiveDefs

/-! A discrete energy bound for failed tests on a grid of common denominator. -/
namespace Hoffman.Eff
open Matrix

/-- The real quadratic form at integral data is the cast of an integer sum. -/
private lemma cast_energy {X : Type} [Fintype X] (B : Matrix X X ℤ) (v : X → ℤ) :
    q (B.map (Int.castRingHom ℝ)) (fun i => (v i : ℝ)) =
      ((∑ i, v i * ∑ j, B i j * v j : ℤ) : ℝ) := by
  simp only [q, mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
    Int.cast_sum, Int.cast_mul]

/-- Clear the common denominator and retain the witness's original coordinate bound. -/
theorem gap : GridLaw → WitnessLaw → GapLaw := by
  intro hGrid hWitness b M p hp hpM X _ hcard A hsym hentries hfail
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p from hp)
  have numerators := fun i j => (hGrid M p hp hpM).2.1 (A i j) |>.mp (hentries i j)
  let B : Matrix X X ℤ := Matrix.of fun i j => (numerators i j).choose
  have hB (i j : X) : |B i j| ≤ (M : ℤ) ∧ (p : ℝ) * A i j = (B i j : ℝ) :=
    (numerators i j).choose_spec
  have hsymB (i j : X) : B i j = B j i := by
    have he : (B i j : ℝ) = (B j i : ℝ) := by
      rw [← (hB i j).2, ← (hB j i).2, hsym i j]
    exact_mod_cast he
  have hscale : B.map (Int.castRingHom ℝ) = (p : ℝ) • A := by
    ext i j
    exact (hB i j).2.symm
  have hq (x : X → ℝ) : q (B.map (Int.castRingHom ℝ)) x = (p : ℝ) * q A x := by
    rw [hscale, q, smul_mulVec, dotProduct_smul, smul_eq_mul, q]
  have hfailB : ¬ PSD (B.map (Int.castRingHom ℝ)) := by
    intro hpos
    apply hfail
    intro x
    exact nonneg_of_mul_nonneg_right ((hq x) ▸ hpos x) hpR
  obtain ⟨v, hv, hneg⟩ := hWitness b M X hcard B hsymB (fun i j => (hB i j).1) hfailB
  refine ⟨v, hv, ?_⟩
  let e : ℤ := ∑ i, v i * ∑ j, B i j * v j
  have he : (e : ℝ) < 0 := (cast_energy B v) ▸ hneg
  have heZ : e < 0 := by exact_mod_cast he
  have hunit : e ≤ -1 := by omega
  rw [← hq, cast_energy]
  exact_mod_cast hunit

end Hoffman.Eff
