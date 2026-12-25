import HoffmanDefs
import Mathlib.Order.ConditionallyCompleteLattice.Finset

open Matrix

namespace Hoffman

/-- Sorting the roots retains multiplicities and gives precisely the indexing used by eig. -/
private theorem eig_eq_of_charpoly {n : ℕ} {A B : Mat (Fin n)}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hp : A.charpoly = B.charpoly) :
    ∀ i, eig A i = eig B i := by
  have he : hA.eigenvalues₀ = hB.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← hA.sort_roots_charpoly_eq_eigenvalues₀,
      ← hB.sort_roots_charpoly_eq_eigenvalues₀, hp]
  intro i
  unfold eig
  rw [dif_pos hA, dif_pos hB, he]

theorem switching : SwitchLaw := by
  intro n R hR s hs
  have hD : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rcases hs x with hx | hx <;> simp [hx]
  have hJ : diagonal s * J (Fin n) * diagonal s = vecMulVec s s := by
    ext x y
    simp [J, vecMulVec_apply]
  have hconj : diagonal s * sw R s * diagonal s = upd R s := by
    unfold sw upd
    rw [mul_add, add_mul, hJ, ← mul_assoc, ← mul_assoc, hD, one_mul,
      mul_assoc, hD, mul_one]
  refine ⟨hconj, ?_⟩
  have hsw : (sw R s).IsHermitian := by
    apply IsHermitian.ext
    intro x y
    simp only [star_trivial, sw, Matrix.add_apply, mul_diagonal, diagonal_mul, J, of_apply, hR y x]
    ring
  have hup : (upd R s).IsHermitian := by
    apply IsHermitian.ext
    intro x y
    simp only [star_trivial, upd, Matrix.add_apply, vecMulVec_apply, hR y x, mul_comm (s y) (s x)]
  apply eig_eq_of_charpoly hsw hup
  rw [← hconj, Matrix.charpoly_mul_comm (diagonal s * sw R s) (diagonal s),
    ← mul_assoc, hD, one_mul]

/-- Every real sign vector can be decoded from one Boolean per coordinate. -/
private theorem finite_choices (n : ℕ) : Finite (Choices n) := by
  classical
  let decode : (Fin n → Bool) → Choices n := fun b =>
    ⟨fun x => if b x then 1 else -1, by
      intro x
      by_cases h : b x = true <;> simp [h]⟩
  apply Finite.of_surjective decode
  intro s
  refine ⟨fun x => decide (s.val x = 1), Subtype.ext ?_⟩
  funext x
  by_cases h : s.val x = 1
  · simp [decode, h]
  · simpa only [decode, decide_eq_true_eq, if_neg h] using ((s.property x).resolve_left h).symm

theorem minimum : MinLaw := by
  intro n R i
  have : Finite (Choices n) := finite_choices n
  have : Nonempty (Choices n) := ⟨⟨fun _ => 1, fun _ => Or.inl rfl⟩⟩
  let f := fun s : Choices n => eig (sw R s.val) i
  have hf := Set.finite_range f
  exact ⟨(Set.range_nonempty f).csInf_mem hf, fun _ hx => csInf_le hf.bddBelow hx⟩

end Hoffman
