import HoffmanEffectiveDefs
import HoffmanSpectral
import HoffmanSwitch
import HoffmanZero

namespace Hoffman.Eff

/-- Only the range of the finite supremum has to grow with the ceiling. -/
private theorem envelope_mono (k : ℕ) : Monotone (envelope k) := by
  intro a b hab
  unfold envelope
  exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hab))

private theorem bound_le_envelope (k m : ℕ) : bound k (max 1 m) ≤ envelope k m :=
  Finset.le_sup (f := fun j => bound k (max 1 j)) (Finset.self_mem_range_succ m)

private theorem majorant_mono (i : ℕ) : Monotone (majorant i) := by
  intro a b hab
  unfold majorant
  by_cases hb : b ≤ 0
  · rw [if_pos hb, if_pos (hab.trans hb)]
  rw [if_neg hb]
  by_cases ha : a ≤ 0
  · rw [if_pos ha]
    exact Nat.cast_nonneg _
  rw [if_neg ha]
  exact Nat.cast_le.mpr (envelope_mono (i-1) (Nat.ceil_mono hab))

/-- Compare the attained switching minimum with any admissible rank-one update. -/
private theorem best_le_update {n : ℕ} {R : Mat (Fin n)} (hR : Sym R) (i : ℕ)
    (s : Fin n → ℝ) (hs : Signs s) : best R i ≤ eig (upd R s) i := by
  rw [← (switching n R hR s hs).2 i]
  exact (minimum n R i).2 ⟨⟨s, hs⟩, rfl⟩

/-- Encode all entries, including the diagonal, by their positive sign bit. -/
private theorem encode_signed {n : ℕ} {R : Mat (Fin n)} (hs : Signed R) :
    ∃ B : Alg.Bits n, Alg.matrix B = R := by
  classical
  refine ⟨fun x y => decide (R x y = 1), ?_⟩
  ext x y
  simp only [Alg.matrix, Matrix.of_apply, Alg.sign, decide_eq_true_eq]
  split
  · exact ‹R x y = 1›.symm
  · exact ((hs x y).resolve_left ‹R x y ≠ 1›).symm

/-- Pass from the integer guarantee for the program to the specified real sublevel bound. -/
theorem answerStep : Effective → AnswersWithBound := by
  intro effective i hi
  refine ⟨majorant_mono i, fun t ht => if_pos ht, ?_⟩
  intro n hin R hR hs t ht
  have hn : 0 < n := hi.trans_le hin
  unfold majorant
  by_cases hzero : t ≤ 0
  · rw [if_pos hzero]
    let j : Fin n := ⟨0, hn⟩
    exact (best_le_update hR i (fun x => R x j) (fun x => hs x j)).trans
      (zeroColumn spectral i hi n hin R hR hs (ht.trans hzero) j)
  rw [if_neg hzero]
  obtain ⟨B, rfl⟩ := encode_signed hs
  have hsign : Signs (Alg.signs B hn) := by
    intro x
    unfold Alg.signs Alg.sign
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  apply (best_le_update hR i _ hsign).trans
  cases i with
  | zero => exact (Nat.lt_irrefl 0 hi).elim
  | succ k =>
    have hceil : t ≤ (max 1 ⌈t⌉₊ : ℕ) :=
      (Nat.le_ceil t).trans (Nat.cast_le.mpr (le_max_right _ _))
    exact (effective k (max 1 ⌈t⌉₊) (le_max_left _ _) n hin B hn hR (ht.trans hceil)).trans
      (Nat.cast_le.mpr (bound_le_envelope k ⌈t⌉₊))

end Hoffman.Eff
