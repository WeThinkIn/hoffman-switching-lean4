import GoalRoot

/-!
Small clients of the accepted library. These applications are kept
separate from the frozen modules. None is imported by GoalRoot.
-/
open Matrix Hoffman

set_option autoImplicit false

namespace HoffmanExamples

/-- Both literal minima, with the particular function supplied by the integer recurrence.
The spectral position is one-based externally and zero-based in Mathlib. -/
theorem sublevel (i : ℕ) (hi : 0 < i) (t : ℝ) (n : ℕ) (hn : i ≤ n)
    (R : Matrix (Fin n) (Fin n) ℝ) (hR : R.IsHermitian)
    (signed : ∀ a b, R a b = -1 ∨ R a b = 1)
    (ht : hR.eigenvalues₀ ⟨i - 1, by simpa only [Fintype.card_fin] using
      (Nat.sub_lt hi Nat.one_pos).trans_le hn⟩ ≤ t) :
    ∃ m : ℝ,
      IsLeast {v : ℝ | ∃ D : Matrix (Fin n) (Fin n) ℝ,
        (∀ a b, a ≠ b → D a b = 0) ∧ (∀ a, D a a = -1 ∨ D a a = 1) ∧
        ∃ hA : (D * R * D + Matrix.of (fun _ _ => (1 : ℝ))).IsHermitian,
          hA.eigenvalues₀ ⟨i - 1, by simpa only [Fintype.card_fin] using
            (Nat.sub_lt hi Nat.one_pos).trans_le hn⟩ = v} m ∧
      IsLeast {v : ℝ | ∃ s : Fin n → ℝ, (∀ a, s a = -1 ∨ s a = 1) ∧
        ∃ hA : (R + Matrix.vecMulVec s s).IsHermitian,
          hA.eigenvalues₀ ⟨i - 1, by simpa only [Fintype.card_fin] using
            (Nat.sub_lt hi Nat.one_pos).trans_le hn⟩ = v} m ∧
      m ≤ Eff.majorant i t := by
  obtain ⟨_, _, _, law⟩ := explicitMinimum i hi
  obtain ⟨m, ds, vs, _⟩ := law n hn R hR signed
  have sym : Sym R := fun a b => by simpa only [star_trivial] using hR.apply b a
  have sign : Signed R := fun a b => (signed a b).symm
  have idx : i - 1 < Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using (Nat.sub_lt hi Nat.one_pos).trans_le hn
  have he : eig R i ≤ t := by
    unfold eig
    rw [dif_pos hR, dif_pos idx]
    exact ht
  refine ⟨m, ds, vs, le_trans ?_ ((Eff.hoffman i hi).2.2 n hn R sym sign t he)⟩
  obtain ⟨s, hs⟩ := (minimum n R i).1
  change eig (sw R s.val) i = best R i at hs
  have hu : (R + Matrix.vecMulVec s.val s.val).IsHermitian := by
    apply IsHermitian.ext
    intro a b
    simp only [star_trivial, Matrix.add_apply, vecMulVec_apply, sym b a, mul_comm (s.val b)]
  apply vs.2
  refine ⟨s.val, fun x => (s.property x).symm, hu, ?_⟩
  rw [(switching n R sym s.val s.property).2 i] at hs
  unfold eig upd at hs
  rw [dif_pos hu, dif_pos idx] at hs
  exact hs

/-- Index three for arbitrary order and arbitrary diagonal signs. -/
theorem third (n : ℕ) (hn : 3 ≤ n) (R : Mat (Fin n)) (sym : Sym R) (hs : Signed R) :
    best R 3 ≤ Eff.majorant 3 (eig R 3) :=
  (Eff.hoffman 3 (by decide)).2.2 n hn R sym hs _ le_rfl

/-- Every possible answer at i = 3 is forced above 16/15 at the argument 1.
No regularity assumption on f is needed. -/
theorem lowerAtOne (f : ℝ → ℝ)
    (law : ∀ n ≥ 3, ∀ R : Mat (Fin n), Sym R → Signed R → best R 3 ≤ f (eig R 3)) :
    16/15 < f 1 := by
  obtain ⟨hs, hd, hi, _, _, _, _, _, ρ, hlo, _, _, _, _, hm⟩ := Five.tight
  have h := law 5 (by decide) Five.R hs hd
  rw [hi, hm] at h
  exact hlo.trans_le h

/-- The same Boolean program returns signs and pays the certified entry cost.
The threshold is used by the theorem, never by the selection code. -/
theorem programAtThree (T : ℕ) (hT : 1 ≤ T) (n : ℕ) (hn : 3 ≤ n) (B : Alg.Bits n)
    (sym : Sym (Alg.matrix B)) (ht : eig (Alg.matrix B) 3 ≤ (T : ℝ)) :
    let pos : 0 < n := (show 0 < 3 by decide).trans_le hn
    (Alg.run B pos).cost ≤ 12 * n * (Nat.log 2 n + 1) ∧
    Signs (Alg.signs B pos) ∧
    eig (upd (Alg.matrix B) (Alg.signs B pos)) 3 ≤ (Eff.bound 2 T : ℝ) := by
  let pos : 0 < n := (show 0 < 3 by decide).trans_le hn
  exact ⟨Alg.certified.2.1 n B pos, (Alg.certified.2.2.2 n B pos).2,
    Eff.effective 2 T hT n hn B pos sym ht⟩


/-- Encode a real matrix without using either the index or a spectral threshold.
The executable routine takes bits. This specification uses classical comparison
on arbitrary real inputs only to describe their mathematical encoding. -/
noncomputable def encode {n : ℕ} (R : Mat (Fin n)) : Alg.Bits n := by
  classical
  exact fun x y => decide (R x y = 1)

/-- The same output works for every index and every real threshold, with a
specific integer bound using only the index and the rounded threshold.
The initial quantifier over matrices is possible because the bound is fixed. -/
theorem allIndices (n : ℕ) (hn : 0 < n) (R : Mat (Fin n)) (hs : Sym R) (hd : Signed R) :
    let B := encode R
    let s := Alg.signs B hn
    Alg.matrix B = R ∧ Signs s ∧ (Alg.run B hn).val.length = n ∧
      (Alg.run B hn).cost ≤ 12 * n * (Nat.log 2 n + 1) ∧
      ∀ i : ℕ, 0 < i → i ≤ n → ∀ t : ℝ, eig R i ≤ t →
        eig (R + Matrix.vecMulVec s s) i ≤ (Eff.bound (i - 1) (max 1 ⌈t⌉₊) : ℝ) := by
  classical
  let B := encode R
  have hm : Alg.matrix B = R := by
    ext a b
    simp only [Alg.matrix, Matrix.of_apply, Alg.sign, B, encode, decide_eq_true_eq]
    split
    · exact ‹R a b = 1›.symm
    · exact ((hd a b).resolve_left ‹R a b ≠ 1›).symm
  have hout := Alg.certified.2.2.2 n B hn
  refine ⟨hm, hout.2, hout.1, Alg.certified.2.1 n B hn, ?_⟩
  rintro (_ | k) hi hik t ht
  · exact (Nat.lt_irrefl 0 hi).elim
  have hc : t ≤ (max 1 ⌈t⌉₊ : ℕ) :=
    (Nat.le_ceil t).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h := Eff.effective k (max 1 ⌈t⌉₊) (le_max_left _ _) n hik B hn
    (hm.symm ▸ hs) (by rw [hm]; exact ht.trans hc)
  rw [hm] at h
  exact h

private def poly (x : ℝ) : ℝ := x^3 - 8*x^2 + 8

private theorem dec {x y : ℝ} (hx : 1 < x) (h : x < y) (hy : y < 2) :
    poly y < poly x := by
  have xl : x < 2 := h.trans hy
  have yl : 1 < y := hx.trans h
  have xsq : x^2 < 4 := by nlinarith
  have ysq : y^2 < 4 := by nlinarith
  have xy : x*y < 4 := by nlinarith [sq_nonneg (x-y)]
  have neg : x^2 + x*y + y^2 - 8*(x+y) < 0 := by linarith
  have fac : poly y - poly x = (y-x)*(x^2+x*y+y^2-8*(x+y)) := by unfold poly; ring
  exact sub_neg.mp (fac.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr h) neg))

/-- A rational isolation certificate for the displayed 11-place decimal,
and uniqueness throughout (1,2). No numerical eigenvalue solver is involved. -/
theorem cycleInterval :
    let m := best Five.R 3
    (1074803154045 : ℝ) / 1000000000000 < m ∧ m < (1074803154055 : ℝ) / 1000000000000 ∧
    ∀ x : ℝ, 1 < x → x < 2 → (x^3 - 8*x^2 + 8 = 0 ↔ x = m) := by
  obtain ⟨_, _, _, _, _, _, _, _, m, hlo, hhi, hp, _, _, hm⟩ := Five.tight
  let l : ℝ := 1074803154045 / 1000000000000
  let r : ℝ := 1074803154055 / 1000000000000
  have hl : 1 < l := by norm_num [l]
  have hr : r < 2 := by norm_num [r]
  have hlr : l < r := by norm_num [l, r]
  have fl : 0 < poly l := by norm_num [l, poly]
  have fr : poly r < 0 := by norm_num [r, poly]
  have e : poly m = 0 := hp
  have hm1 : 1 < m := by linarith
  dsimp only
  rw [hm]
  refine ⟨?_, ?_, ?_⟩
  · rcases lt_trichotomy m l with h|h|h
    · have z := dec hm1 h (hlr.trans hr)
      rw [e] at z
      exact (lt_asymm z fl).elim
    · rw [h] at e
      exact (fl.ne' e).elim
    · exact h
  · rcases lt_trichotomy m r with h|h|h
    · exact h
    · rw [h] at e
      exact (fr.ne e).elim
    · have z := dec (hl.trans hlr) h hhi
      rw [e] at z
      exact (lt_asymm z fr).elim
  · intro x hx hx'
    change poly x = 0 ↔ x = m
    refine ⟨fun fx => ?_, fun eq => eq.symm ▸ e⟩
    rcases lt_trichotomy x m with h|h|h
    · have z := dec hx h hhi
      rw [fx, e] at z
      exact (lt_irrefl _ z).elim
    · exact h
    · have z := dec hm1 h hx'
      rw [fx, e] at z
      exact (lt_irrefl _ z).elim

#print axioms allIndices
#print axioms cycleInterval

#print axioms sublevel
#print axioms third
#print axioms lowerAtOne
#print axioms programAtThree

end HoffmanExamples
