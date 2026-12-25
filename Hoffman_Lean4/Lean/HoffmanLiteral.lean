import HoffmanMain

open Matrix

namespace Hoffman

/-- The switched matrices and the rank-one updates attain the same minimum
at each valid index. The bound is uniform in the order and in the diagonal signs. -/
theorem explicitMinimum :
    ∀ (i : ℕ) (hi : 0 < i), ∃ f : ℝ → ℝ, Monotone f ∧ (∀ t ≤ 0, f t = 0) ∧
    ∀ (n : ℕ) (hn : i ≤ n), ∀ R : Matrix (Fin n) (Fin n) ℝ, ∀ hR : R.IsHermitian,
    (∀ a b, R a b = -1 ∨ R a b = 1) → ∃ m : ℝ,
    IsLeast {v : ℝ | ∃ D : Matrix (Fin n) (Fin n) ℝ,
      (∀ a b, a ≠ b → D a b = 0) ∧ (∀ a, D a a = -1 ∨ D a a = 1) ∧
      ∃ hA : (D * R * D + Matrix.of (fun _ _ => (1 : ℝ))).IsHermitian,
        hA.eigenvalues₀ ⟨i - 1, by simpa only [Fintype.card_fin] using
          (Nat.sub_lt hi Nat.one_pos).trans_le hn⟩ = v} m ∧
    IsLeast {v : ℝ | ∃ s : Fin n → ℝ, (∀ a, s a = -1 ∨ s a = 1) ∧
      ∃ hA : (R + Matrix.vecMulVec s s).IsHermitian,
        hA.eigenvalues₀ ⟨i - 1, by simpa only [Fintype.card_fin] using
          (Nat.sub_lt hi Nat.one_pos).trans_le hn⟩ = v} m ∧
    m ≤ f (hR.eigenvalues₀ ⟨i - 1, by simpa only [Fintype.card_fin] using
      (Nat.sub_lt hi Nat.one_pos).trans_le hn⟩) := by
  intro i hi
  obtain ⟨f, hmono, hzero, bound⟩ := refinement i hi
  refine ⟨f, hmono, hzero, ?_⟩
  intro n hn R hR hsign
  have sym : Sym R := fun a b => by simpa only [star_trivial] using hR.apply b a
  have signed : Signed R := fun a b => (hsign a b).symm
  have idx : i - 1 < Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using (Nat.sub_lt hi Nat.one_pos).trans_le hn
  have readEig {A : Mat (Fin n)} (hA : A.IsHermitian) :
      eig A i = hA.eigenvalues₀ ⟨i - 1, idx⟩ := by
    unfold eig
    rw [dif_pos hA, dif_pos idx]
  -- Both witnesses come from the same attaining sign vector.
  obtain ⟨attained, lower⟩ := minimum n R i
  obtain ⟨s, hs⟩ := attained
  have hsw : (sw R s.val).IsHermitian := by
    apply IsHermitian.ext
    intro a b
    simp only [star_trivial, sw, Matrix.add_apply, mul_diagonal, diagonal_mul, J, of_apply, sym b a]
    ring
  have hup : (upd R s.val).IsHermitian := by
    apply IsHermitian.ext
    intro a b
    simp only [star_trivial, upd, Matrix.add_apply, vecMulVec_apply, sym b a,
      mul_comm (s.val b) (s.val a)]
  refine ⟨best R i, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨diagonal s.val, fun a b hab => diagonal_apply_ne _ hab, ?_, hsw,
      (readEig hsw).symm.trans hs⟩
    intro a
    rw [diagonal_apply_eq]
    exact (s.property a).symm
  · rintro v ⟨D, off, diagSigns, hA, hv⟩
    have hD : diagonal D.diag = D := by
      ext a b
      obtain rfl | hab := Decidable.eq_or_ne a b
      · rw [diagonal_apply_eq, diag]
      · rw [diagonal_apply_ne _ hab, off a b hab]
    refine lower ⟨⟨D.diag, fun a => (diagSigns a).symm⟩, ?_⟩
    change eig (sw R D.diag) i = v
    unfold sw
    rw [hD]
    exact (readEig hA).trans hv
  · refine ⟨s.val, fun a => (s.property a).symm, hup, ?_⟩
    exact (readEig hup).symm.trans (((switching n R sym s.val s.property).2 i).symm.trans hs)
  · rintro v ⟨u, hu, hA, hv⟩
    have signs : Signs u := fun a => (hu a).symm
    refine lower ⟨⟨u, signs⟩, ?_⟩
    exact ((switching n R sym u signs).2 i).trans ((readEig hA).trans hv)
  · rw [← readEig hR]
    exact bound n hn R sym signed

end Hoffman
