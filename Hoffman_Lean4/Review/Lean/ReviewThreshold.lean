import ReviewStatement
import examples.Threshold
import examples.Divisibility
import examples.ZeroExample

/-!
# The threshold, the zero case and the arithmetic obstruction

The resolvent is unnecessary in the gap. These statements use `tI − R`,
not its inverse. They apply at an eigenvalue as well as between eigenvalues.
-/

set_option autoImplicit false

open Hoffman Matrix
namespace HoffmanReview

variable {n i : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}

/-- Proposition 16. The first index has no predecessor. The vector `s`
is arbitrary here, even when `R` is not a sign matrix. -/
theorem gapTest (hi : 0 < i) (hn : i ≤ n) (sym : Rᵀ = R)
    (lower : eig R i ≤ t) (gap : i = 1 ∨ t < eig R (i - 1)) (s : Fin n → ℝ) :
    eig (R + vecMulVec s s) i ≤ t ↔
      ∃ y, (t • (1 : Matrix (Fin n) (Fin n) ℝ) - R) *ᵥ y = s ∧ s ⬝ᵥ y ≤ 1 := by
  cases i with
  | zero => exact (Nat.lt_irrefl 0 hi).elim
  | succ k =>
    have stop : ¬ (0 < k ∧ eig R k ≤ t) := by
      rintro ⟨hk, prev⟩
      rcases gap with first | lt
      · omega
      · exact lt.not_ge prev
    rw [sub_eq_add_neg, add_comm _ (-R)]
    simpa only [upd, shift, lower, true_and, stop, false_or, dotProduct_comm s]
      using Threshold.atThreshold (symmetric_iff.mp sym) hn t s

/-- The minimum passes the gap test exactly when some sign vector does.
Membership in the image of `tI − R` remains part of the conclusion. -/
theorem minimumInGap (hi : 0 < i) (hn : i ≤ n) (sym : Rᵀ = R)
    (lower : eig R i ≤ t) (gap : i = 1 ∨ t < eig R (i - 1)) :
    best R i ≤ t ↔ ∃ s y : Fin n → ℝ, (∀ a, s a = -1 ∨ s a = 1) ∧
      (t • (1 : Matrix (Fin n) (Fin n) ℝ) - R) *ᵥ y = s ∧ s ⬝ᵥ y ≤ 1 := by
  have link := switching n R (symmetric_iff.mp sym)
  obtain ⟨⟨s, eq⟩, least⟩ := minimum n R i
  constructor
  · intro le
    have hu : eig (upd R s.val) i = best R i :=
      ((link s.val s.property).2 i).symm.trans eq
    obtain ⟨y, solution⟩ := (gapTest hi hn sym lower gap s.val).mp (hu.trans_le le)
    exact ⟨s.val, y, fun a => (s.property a).symm, solution⟩
  · rintro ⟨v, y, signs, solution⟩
    have hv : Signs v := fun a => (signs a).symm
    have lb : best R i ≤ eig (sw R v) i := least ⟨⟨v, hv⟩, rfl⟩
    rw [(link v hv).2] at lb
    exact lb.trans ((gapTest hi hn sym lower gap v).mpr ⟨y, solution⟩)

/-- At a zero input eigenvalue every column attains the minimum. -/
theorem columnAtZero (hi : 0 < i) (hn : i ≤ n) (sym : Rᵀ = R)
    (signs : ∀ a b, R a b = -1 ∨ R a b = 1) (zero : eig R i = 0) :
    best R i = 0 ∧ ∀ j : Fin n, eig (R + vecMulVec (R.col j) (R.col j)) i = best R i := by
  obtain ⟨m, columns⟩ := ZeroExample.columnOptimal n i hi hn R
    (symmetric_iff.mp sym) (fun a b => (signs a b).symm) zero
  exact ⟨m, fun j => (columns j).trans m.symm⟩

/-- Proposition 17. All updated values are at least the original one.
The attained optimum itself has algebraic-integer half. -/
theorem arithmetic (hi : 0 < i) (hn : i ≤ n) (sym : Rᵀ = R)
    (signs : ∀ a b, R a b = -1 ∨ R a b = 1) :
    eig R i ≤ best R i ∧ IsIntegral ℤ (best R i / 2) ∧
    (¬ IsIntegral ℤ (eig R i / 2) → eig R i < best R i) ∧
    ∀ a : ℤ, Odd a → eig R i = (a : ℝ) →
      eig R i < best R i ∧ Odd n ∧ Multiset.count (a : ℝ) R.charpoly.roots = 1 := by
  have hr := symmetric_iff.mp sym
  have hs : Signed R := fun a b => (signs a b).symm
  obtain ⟨s, eq⟩ := (minimum n R i).1
  have hu : eig (upd R s.val) i = best R i := ((switching n R hr s.val s.property).2 i).symm.trans eq
  have herm : (upd R s.val).IsHermitian := by
    apply IsHermitian.ext
    intro a b
    simp only [upd, Matrix.add_apply, vecMulVec_apply, star_trivial, hr b a, mul_comm (s.val b)]
  have member (M : Matrix (Fin n) (Fin n) ℝ) (h : M.IsHermitian) :
      eig M i ∈ M.charpoly.roots := by
    have idx : i - 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    rw [h.roots_charpoly_eq_eigenvalues₀, eig, dif_pos h, dif_pos idx]
    exact Multiset.mem_map.mpr ⟨⟨i - 1, idx⟩, by simp, rfl⟩
  refine ⟨(updateMonotone i n hi hn R hr s.val).trans_eq hu, ?_,
    Divisibility.strict hr hs i hi hn, ?_⟩
  · rw [← hu]
    exact Divisibility.integralHalf hs s.property (Polynomial.isRoot_of_mem_roots (member _ herm))
  · intro a odd eq
    refine ⟨strictOdd i n hi hn R hr hs a odd eq, oddSimple n R hr hs a odd ?_⟩
    rw [← eq]
    exact member R (isHermitian_iff_isSymm.mpr sym)

end HoffmanReview
