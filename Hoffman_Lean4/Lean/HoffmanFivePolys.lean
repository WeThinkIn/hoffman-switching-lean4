import HoffmanCompanionDefs
import Mathlib.Tactic.FinCases

noncomputable section
namespace Hoffman.Five
open Polynomial

-- All positive, one negative, adjacent negatives, separated negatives.
private def word : Fin 4 → Fin 5 → Bool :=
  ![![true, true, true, true, true], ![true, true, true, true, false],
    ![true, true, true, false, false], ![true, false, true, false, true]]

private def rep (i : Fin 4) : Fin 5 → ℝ := fun j => Alg.sign (word i j)

-- A shift and an optional complement suffice for every Boolean word.
set_option maxHeartbeats 3000000 in
private theorem classify : ∀ a b c d e : Bool, ∃ i : Fin 4, ∃ k : Fin 5, ∃ flip : Bool,
    ∀ j : Fin 5, ![a,b,c,d,e] j =
      if flip then !(word i (j + k)) else word i (j + k) := by
  decide +kernel

private theorem asWord (s : Fin 5 → ℝ) (hs : Signs s) :
    ∃ i : Fin 4, ∃ k : Fin 5, ∃ flip : Bool, ∀ j : Fin 5,
      s j = if flip then -(rep i (j+k)) else rep i (j+k) := by
  let b : Fin 5 → Bool := fun j => decide (s j = 1)
  have hb (j : Fin 5) : s j = Alg.sign (b j) := by
    rcases hs j with h | h <;> norm_num [b, Alg.sign, h]
  obtain ⟨i,k,f,h⟩ := classify (b 0) (b 1) (b 2) (b 3) (b 4)
  refine ⟨i,k,f,fun j => ?_⟩
  have hj : b j = ![b 0,b 1,b 2,b 3,b 4] j := by fin_cases j <;> rfl
  rw [hb, hj, h]
  unfold rep
  cases f <;> cases word i (j+k) <;> simp [Alg.sign]

private theorem cyclic (k x y : Fin 5) : R (x+k) (y+k) = R x y := by
  fin_cases k <;> fin_cases x <;> fin_cases y <;> rfl

private theorem reduce (s : Fin 5 → ℝ) (hs : Signs s) :
    ∃ i : Fin 4, (upd R s).charpoly = (upd R (rep i)).charpoly := by
  obtain ⟨i,k,f,h⟩ := asWord s hs
  let e : Fin 5 ≃ Fin 5 := Equiv.addRight k
  refine ⟨i, ?_⟩
  rw [← Matrix.charpoly_reindex e.symm (upd R (rep i))]
  congr 1
  ext x y
  change R x y + s x * s y = R (x+k) (y+k) + rep i (x+k) * rep i (y+k)
  rw [cyclic, h x, h y]
  cases f <;> simp

-- Keep the matrix indices out of the final ring calculation. The next three
-- identities express Laplace expansion in terms of the individual entries.

private def minor3 (a00 a01 a02
      a10 a11 a12
      a20 a21 a22 : ℝ[X]) : ℝ[X] :=
  a00*a11*a22 - a00*a12*a21 - a01*a10*a22 + a01*a12*a20 + a02*a10*a21 - a02*a11*a20

private theorem expand3 (A : Matrix (Fin 3) (Fin 3) ℝ[X]) :
    A.det = minor3
      (A 0 0) (A 0 1) (A 0 2)
      (A 1 0) (A 1 1) (A 1 2)
      (A 2 0) (A 2 1) (A 2 2) := by
  exact Matrix.det_fin_three A

private def minor4 (a00 a01 a02 a03
      a10 a11 a12 a13
      a20 a21 a22 a23
      a30 a31 a32 a33 : ℝ[X]) : ℝ[X] :=
  (-1)^(0 : ℕ) * a00 * minor3
      a11 a12 a13
      a21 a22 a23
      a31 a32 a33 +
  (-1)^(1 : ℕ) * a01 * minor3
      a10 a12 a13
      a20 a22 a23
      a30 a32 a33 +
  (-1)^(2 : ℕ) * a02 * minor3
      a10 a11 a13
      a20 a21 a23
      a30 a31 a33 +
  (-1)^(3 : ℕ) * a03 * minor3
      a10 a11 a12
      a20 a21 a22
      a30 a31 a32

private theorem expand4 (A : Matrix (Fin 4) (Fin 4) ℝ[X]) :
    A.det = minor4
      (A 0 0) (A 0 1) (A 0 2) (A 0 3)
      (A 1 0) (A 1 1) (A 1 2) (A 1 3)
      (A 2 0) (A 2 1) (A 2 2) (A 2 3)
      (A 3 0) (A 3 1) (A 3 2) (A 3 3) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    ← add_assoc, expand3, Matrix.submatrix_apply]
  rfl

private def minor5 (a00 a01 a02 a03 a04
      a10 a11 a12 a13 a14
      a20 a21 a22 a23 a24
      a30 a31 a32 a33 a34
      a40 a41 a42 a43 a44 : ℝ[X]) : ℝ[X] :=
  (-1)^(0 : ℕ) * a00 * minor4
      a11 a12 a13 a14
      a21 a22 a23 a24
      a31 a32 a33 a34
      a41 a42 a43 a44 +
  (-1)^(1 : ℕ) * a01 * minor4
      a10 a12 a13 a14
      a20 a22 a23 a24
      a30 a32 a33 a34
      a40 a42 a43 a44 +
  (-1)^(2 : ℕ) * a02 * minor4
      a10 a11 a13 a14
      a20 a21 a23 a24
      a30 a31 a33 a34
      a40 a41 a43 a44 +
  (-1)^(3 : ℕ) * a03 * minor4
      a10 a11 a12 a14
      a20 a21 a22 a24
      a30 a31 a32 a34
      a40 a41 a42 a44 +
  (-1)^(4 : ℕ) * a04 * minor4
      a10 a11 a12 a13
      a20 a21 a22 a23
      a30 a31 a32 a33
      a40 a41 a42 a43

private theorem expand5 (A : Matrix (Fin 5) (Fin 5) ℝ[X]) :
    A.det = minor5
      (A 0 0) (A 0 1) (A 0 2) (A 0 3) (A 0 4)
      (A 1 0) (A 1 1) (A 1 2) (A 1 3) (A 1 4)
      (A 2 0) (A 2 1) (A 2 2) (A 2 3) (A 2 4)
      (A 3 0) (A 3 1) (A 3 2) (A 3 3) (A 3 4)
      (A 4 0) (A 4 1) (A 4 2) (A 4 3) (A 4 4) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    ← add_assoc, expand4, Matrix.submatrix_apply]
  rfl

set_option maxHeartbeats 800000 in
private theorem base : R.charpoly = p₀ := by
  rw [Matrix.charpoly, expand5]
  simp +decide only [Matrix.charmatrix_apply, Matrix.diagonal_apply, R, Matrix.of_apply,
    Matrix.cons_val, if_true, if_false, map_neg, map_one, zero_sub, neg_neg, p₀, q₀]
  unfold minor5 minor4 minor3
  ring

set_option maxHeartbeats 800000 in
private theorem polyA : (upd R (rep 0)).charpoly = pA := by
  rw [Matrix.charpoly, expand5]
  simp +decide only [Matrix.charmatrix_apply, Matrix.diagonal_apply, upd, Matrix.add_apply,
    R, Matrix.of_apply, Matrix.vecMulVec_apply, rep, Alg.sign, Matrix.cons_val,
    if_true, if_false, map_neg, map_one, map_add, map_mul, zero_sub, pA, q₀]
  unfold minor5 minor4 minor3
  ring

set_option maxHeartbeats 800000 in
private theorem polyB : (upd R (rep 1)).charpoly = pB := by
  rw [Matrix.charpoly, expand5]
  simp +decide only [Matrix.charmatrix_apply, Matrix.diagonal_apply, upd, Matrix.add_apply,
    R, Matrix.of_apply, Matrix.vecMulVec_apply, rep, Alg.sign, Matrix.cons_val,
    if_true, if_false, map_neg, map_one, map_add, map_mul, zero_sub, pB, q₀]
  unfold minor5 minor4 minor3
  ring

set_option maxHeartbeats 800000 in
private theorem polyC : (upd R (rep 2)).charpoly = pC := by
  rw [Matrix.charpoly, expand5]
  simp +decide only [Matrix.charmatrix_apply, Matrix.diagonal_apply, upd, Matrix.add_apply,
    R, Matrix.of_apply, Matrix.vecMulVec_apply, rep, Alg.sign, Matrix.cons_val,
    if_true, if_false, map_neg, map_one, map_add, map_mul, zero_sub, pC, q₀]
  unfold minor5 minor4 minor3
  ring

set_option maxHeartbeats 800000 in
private theorem polyD : (upd R (rep 3)).charpoly = pD := by
  rw [Matrix.charpoly, expand5]
  simp +decide only [Matrix.charmatrix_apply, Matrix.diagonal_apply, upd, Matrix.add_apply,
    R, Matrix.of_apply, Matrix.vecMulVec_apply, rep, Alg.sign, Matrix.cons_val,
    if_true, if_false, map_neg, map_one, map_add, map_mul, zero_sub, pD, q₀]
  unfold minor5 minor4 minor3
  ring

/-- Characteristic polynomials of the five-cycle and all its sign updates. -/
theorem polynomials : FivePolys := by
  have ho : optimum = rep 3 := by funext j; fin_cases j <;> rfl
  have hc : chosen = rep 1 := by funext j; fin_cases j <;> rfl
  refine ⟨?_, ?_, base, ?_, ?_, ho ▸ polyD, hc ▸ polyB, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> rfl
  · intro x y
    fin_cases x <;> fin_cases y <;> first | exact Or.inl rfl | exact Or.inr rfl
  · intro x
    fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
  · intro x
    fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
  · intro s hs
    obtain ⟨i, hi⟩ := reduce s hs
    rw [hi]
    fin_cases i <;> simp [polyA, polyB, polyC, polyD]

end Hoffman.Five
