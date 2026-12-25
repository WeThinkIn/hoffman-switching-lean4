import HoffmanDefs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Matrix Polynomial

namespace Hoffman

/-- The root at 1 of the all-ones matrix over the field of two elements
has multiplicity one in odd dimension and zero in even dimension. -/
private theorem onesMultiplicity (n : ℕ) :
    rootMultiplicity (1 : ZMod 2)
        (vecMulVec (fun _ : Fin n => (1 : ZMod 2)) (fun _ : Fin n => (1 : ZMod 2))).charpoly =
      if (n : ZMod 2) = 1 then 1 else 0 := by
  rw [charpoly_vecMulVec]
  simp only [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, smul_eq_C_mul]
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ, mul_comm (C _), ← mul_sub]
    have hX : ¬ IsRoot ((X : (ZMod 2)[X]) ^ k) 1 := by simp [IsRoot]
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _)),
      rootMultiplicity_eq_zero hX, zero_add, rootMultiplicity_X_sub_C]
    simp only [eq_comm (a := (1 : ZMod 2))]

/-- An odd integer root of the characteristic polynomial of a signed symmetric
matrix forces odd order and has algebraic multiplicity one. -/
theorem oddSimple : ∀ n : ℕ, ∀ R : Hoffman.Mat (Fin n), Hoffman.Sym R → Hoffman.Signed R →
    ∀ a : ℤ, Odd a → (a : ℝ) ∈ R.charpoly.roots →
      Odd n ∧ Multiset.count (a : ℝ) R.charpoly.roots = 1 := by
  intro n R _hsym hs a ha hroot
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if R i j = 1 then 1 else -1
  have hreal : A.map (Int.castRingHom ℝ) = R := by
    ext i j
    rcases hs i j with h | h <;> simp [A, h, show (-1 : ℝ) ≠ 1 by norm_num]
  have htwo : A.map (Int.castRingHom (ZMod 2)) =
      vecMulVec (fun _ : Fin n => (1 : ZMod 2)) (fun _ : Fin n => (1 : ZMod 2)) := by
    ext i j
    by_cases h : R i j = 1 <;> simp [A, h, vecMulVec, ZMod.neg_eq_self_mod_two]
  -- The real count is exactly the multiplicity in the integral lift.
  have hcount : Multiset.count (a : ℝ) R.charpoly.roots = rootMultiplicity a A.charpoly := by
    rw [count_roots, eq_rootMultiplicity_map (f := Int.castRingHom ℝ) (by
      exact Int.cast_injective) a, ← charpoly_map, hreal]
    rfl
  have hpos := Multiset.count_pos.mpr hroot
  rw [hcount] at hpos ⊢
  -- Reduction can merge roots, but the monic polynomial stays nonzero.
  have hne : A.charpoly.map (Int.castRingHom (ZMod 2)) ≠ 0 :=
    (A.charpoly_monic.map _).ne_zero
  have hle := le_rootMultiplicity_map hne a
  have ha₁ : Int.castRingHom (ZMod 2) a = 1 := ha.intCast_zmod_two
  rw [← charpoly_map, htwo, ha₁, onesMultiplicity] at hle
  split at hle
  · rename_i hn
    exact ⟨ZMod.natCast_eq_one_iff_odd.mp hn, le_antisymm hle hpos⟩
  · exact (Nat.not_lt_of_ge hle hpos).elim

end Hoffman
