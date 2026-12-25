import HoffmanSpectral
import HoffmanSwitch
import Mathlib.Data.ZMod.Basic

/-! Monotonicity of a real rank-one update and strict increase at odd integers. -/

open Matrix
namespace Hoffman

private lemma sym_update {n : ℕ} {R : Mat (Fin n)} (hR : Sym R) (s : Fin n → ℝ) :
    Sym (upd R s) := by
  intro x y
  simp only [upd, Matrix.add_apply, vecMulVec_apply, hR x y, mul_comm (s x) (s y)]

/-- At any threshold, subtracting the update from the shifted form costs a square. -/
private lemma shifted_update {n : ℕ} (R : Mat (Fin n)) (s v : Fin n → ℝ) (t : ℝ) :
    q (shift (-(upd R s)) t) v = q (shift (-R) t) v - (s ⬝ᵥ v)^2 := by
  have h : shift (-(upd R s)) t = shift (-R) t - vecMulVec s s := by
    rw [shift, shift, upd, neg_add, sub_eq_add_neg, add_right_comm]
  rw [h, q, q, sub_mulVec, dotProduct_sub, dotProduct_mulVec v (vecMulVec s s),
    vecMul_vecMulVec, smul_dotProduct, smul_eq_mul, dotProduct_comm v s, pow_two]

/-- The same coefficient vector witnesses the inertia test before the update. -/
theorem updateMonotone : ∀ (i n : ℕ), 0 < i → i ≤ n → ∀ R : Hoffman.Mat (Fin n),
    Hoffman.Sym R → ∀ s : Fin n → ℝ, Hoffman.eig R i ≤ Hoffman.eig (Hoffman.upd R s) i := by
  intro i n hi hin R hR s
  cases i with
  | zero => exact (Nat.lt_irrefl 0 hi).elim
  | succ k =>
    let t := eig (upd R s) (k+1)
    apply (spectral k n hin R hR t).mpr
    intro V
    obtain ⟨u, hu, hq⟩ := (spectral k n hin _ (sym_update hR s) t).mp le_rfl V
    rw [shifted_update] at hq
    exact ⟨u, hu, hq.trans (sub_le_self _ (sq_nonneg _))⟩

/-- Both integer representatives of a sign have residue one. -/
private lemma sign_lift {x : ℝ} (hx : x = 1 ∨ x = -1) :
    ∃ b : ℤ, (b : ℝ) = x ∧ (b : ZMod 2) = 1 := by
  rcases hx with rfl | rfl
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨-1, by simp, by decide⟩

/-- The integer lift of the characteristic matrix reduces to the identity. -/
private lemma odd_eval_ne_zero {n : ℕ} {R : Mat (Fin n)} (hR : Signed R)
    {s : Fin n → ℝ} (hs : Signs s) {a : ℤ} (ha : Odd a) :
    (upd R s).charpoly.eval (a : ℝ) ≠ 0 := by
  choose B hB hB₂ using fun x y => sign_lift (hR x y)
  choose u hu hu₂ using fun x => sign_lift (hs x)
  let M : Matrix (Fin n) (Fin n) ℤ := diagonal (fun _ => a) - (Matrix.of B + vecMulVec u u)
  have real_lift : M.map (fun z => (z : ℝ)) = scalar _ (a : ℝ) - upd R s := by
    ext x y
    rw [scalar_apply]
    by_cases h : x = y <;> simp [M, upd, h, hB, hu, vecMulVec_apply]
  have reduction : M.map (fun z => (z : ZMod 2)) = 1 := by
    have htwo : (1 : ZMod 2) + 1 = 0 := by decide
    ext x y
    by_cases h : x = y <;>
      simp [M, Matrix.one_apply, h, hB₂, hu₂, vecMulVec_apply, ha.intCast_zmod_two, htwo]
  have hdet : (M.det : ZMod 2) = 1 := by rw [Int.cast_det, reduction, det_one]
  have hn : M.det ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hdet
    exact zero_ne_one hdet
  rw [eval_charpoly, ← real_lift, ← Int.cast_det]
  exact_mod_cast hn

/-- An in-range value of the ordered spectrum is a root, with no simplicity assumption. -/
private lemma eval_eig {i n : ℕ} (hi : 0 < i) (hin : i ≤ n) {A : Mat (Fin n)}
    (hA : Sym A) : A.charpoly.eval (eig A i) = 0 := by
  have h : A.IsHermitian := IsHermitian.ext fun x y => by simpa using hA y x
  have hk : i - 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  apply Polynomial.isRoot_of_mem_roots
  rw [h.roots_charpoly_eq_eigenvalues₀, eig, dif_pos h, dif_pos hk]
  exact Multiset.mem_map.mpr ⟨⟨i-1, hk⟩, by simp, rfl⟩

/-- An odd input eigenvalue is strictly below even the least switched value. -/
theorem strictOdd : ∀ (i n : ℕ), 0 < i → i ≤ n → ∀ R : Hoffman.Mat (Fin n),
    Hoffman.Sym R → Hoffman.Signed R → ∀ a : ℤ, Odd a → Hoffman.eig R i = (a : ℝ) →
      Hoffman.eig R i < Hoffman.best R i := by
  intro i n hi hin R hR hsigned a ha he
  obtain ⟨s, hs⟩ := (minimum n R i).1
  have hmin : eig (upd R s.val) i = best R i :=
    ((switching n R hR s.val s.property).2 i).symm.trans hs
  rw [← hmin]
  refine lt_of_le_of_ne (updateMonotone i n hi hin R hR s.val) ?_
  intro heq
  have hz := eval_eig hi hin (sym_update hR s.val)
  rw [← heq, he] at hz
  exact odd_eval_ne_zero hsigned s.property ha hz

end Hoffman
