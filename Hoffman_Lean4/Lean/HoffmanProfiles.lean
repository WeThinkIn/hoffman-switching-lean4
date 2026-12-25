import HoffmanDefs

/-! Finite pairing profiles and the positive semidefinite base case. -/

open Finset Matrix
open scoped Classical
noncomputable section
namespace Hoffman
namespace ProfilesAux

variable {X Z : Type} {d h K M L n : ℕ} {E : Finset ℝ} {τ : X → Fin d}
  {a : Mat (Fin d)} {G : Mat X} {σ : Z → Fin d} {U : Z → Finset X}
  {H P : Mat (X ⊕ Z)}

/-- A constant pairing on the set is inherited by its symbol. The witness
outside the exceptional set may depend on the coordinate being tested. -/
lemma inheritPairing (C : Cloud E τ a G h K σ U H) (hk : K < h)
    (z : Z) (w : X ⊕ Z) (c : ℝ) (hc : ∀ y ∈ U z, H w (.inl y) = c) :
    H w (.inr z) = c := by
  obtain ⟨B, hb, he⟩ := C.dense z w
  obtain ⟨y, hy, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (U z).card by rw [C.size]; exact lt_of_le_of_lt hb hk)
  rw [C.sym, ← he y hy hn, C.sym (.inl y) w, hc y hy]

/-- Count the positions with a discrepancy, including the diagonal.
The extra coordinate in the profile records the original row itself. -/
lemma sparse [Fintype X] [Fintype Z] (g : Typed E τ a G)
    (C : Cloud E τ a G h K σ U H) (hk : K < h)
    (F : Fit H (univ.image (Sum.inr : Z → X ⊕ Z)) P M L)
    (ram : ∀ (S : Finset X) (r : ℝ), n ≤ S.card →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → Pair r (G u v)) →
      ∃ V : Finset X, V ⊆ S ∧ V.card = h ∧ ∃ c : ℝ, Hom G V c)
    (x : X) :
    (univ.filter fun y => G x y ≠ P (.inl x) (.inl y)).card ≤
      d * (E.card + 1) ^ (L + 1) * n := by
  obtain ⟨B, _, hB, hprof⟩ := F.profile (.inl x)
  let D := insert (Sum.inl x) B
  let bad := univ.filter fun y => G x y ≠ P (.inl x) (.inl y)
  let color : X → Fin d × (↥D → ↥E) := fun y =>
    (τ y, fun w => ⟨H w.val (.inl y), C.entries _ _⟩)
  have count : Fintype.card (Fin d × (↥D → ↥E)) ≤ d * (E.card + 1) ^ (L + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_coe]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ E.card) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) ((card_insert_le _ B).trans (Nat.succ_le_succ hB))))
  change bad.card ≤ _
  rw [card_eq_sum_card_fiberwise (f := color) (s := bad) (t := univ) (fun _ _ => mem_univ _)]
  refine le_trans (sum_le_card_nsmul _ _ n ?_) ?_
  · intro t _
    let S := bad.filter fun y => color y = t
    change S.card ≤ n
    by_contra! hlarge
    have ht (y) (hy : y ∈ S) : color y = t := (mem_filter.mp hy).2
    have hty (y) (hy : y ∈ S) : τ y = t.1 := congrArg Prod.fst (ht y hy)
    obtain ⟨V, hVS, hv, c, hc⟩ := ram S (a t.1 t.1) hlarge.le (by
      intro u hu v hv huv
      simpa only [hty u hu, hty v hv] using g.2.2 u v huv)
    obtain ⟨z, hz, _, _⟩ := C.cover V t.1 c hv (fun y hy => hty y (hVS hy)) hc
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < V.card by rw [hv]; exact Nat.zero_lt_of_lt hk)
    have hyS := hVS hy
    have same (w) (hw : w ∈ D) : H w (.inl y) = H w (.inr z) := by
      symm
      apply inheritPairing C hk
      rw [hz]
      intro u hu
      exact congrArg (fun s : Fin d × (↥D → ↥E) => (s.2 ⟨w, hw⟩).val)
        ((ht u (hVS hu)).trans (ht y hyS).symm)
    apply (mem_filter.mp (show y ∈ bad from (mem_filter.mp hyS).1)).2
    calc
      G x y = H (.inl x) (.inl y) := (C.orig _ _).symm
      _ = H (.inl x) (.inr z) := same _ (mem_insert_self _ _)
      _ = H (.inr z) (.inl x) := C.sym _ _
      _ = P (.inr z) (.inl x) := (F.exact_on _ (mem_image_of_mem _ (mem_univ z)) _).symm
      _ = P (.inl x) (.inr z) := F.sym _ _
      _ = P (.inl x) (.inl y) := (hprof _ _ (fun w hw => same w (mem_insert_of_mem hw))).symm
  · rw [card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right n count

/-- Transfer the global positivity of the fit to its original block. -/
lemma origPSD [Fintype X] [Fintype Z] (hp : PSD P) :
    PSD (P.submatrix Sum.inl Sum.inl) := by
  intro v
  simpa [q, dotProduct, mulVec, Fintype.sum_sum_type] using
    hp (Sum.elim v (fun _ => 0))

lemma twoTerms (u a v : ℝ) :
    2 * (u * (a * v)) ≤ |a| * (u * u) + |a| * (v * v) := by
  calc
    _ ≤ 2 * |u * (a * v)| := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    _ = |a| * (2 * |u| * |v|) := by rw [abs_mul, abs_mul]; ring
    _ ≤ |a| * (u ^ 2 + v ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
    _ = _ := by ring

/-- The two square terms have the same sum by symmetry. -/
lemma rowEnergy [Fintype X] {R : Mat X} (hs : Sym R) {c : ℝ}
    (hr : ∀ x, ∑ y, |R x y| ≤ c) (v : X → ℝ) : q R v ≤ c * dotProduct v v := by
  let W (x y : X) := |R x y| * (v x * v x)
  have oneSide : ∑ x, ∑ y, W x y ≤ c * dotProduct v v := by
    rw [dotProduct, Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    unfold W
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr x) (mul_self_nonneg _)
  have both : 2 * q R v ≤ (∑ x, ∑ y, W x y) + ∑ y, ∑ x, W x y := by
    rw [q, dotProduct, Finset.mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    unfold W
    rw [hs y x]
    exact twoTerms _ _ _
  rw [sum_comm (f := fun y x => W x y)] at both
  linarith

lemma shiftPSD [Fintype X] [DecidableEq X] {Q : Mat X} (hg : Sym G) (hs : Sym Q)
    (hp : PSD Q) {c : ℝ} (hr : ∀ x, ∑ y, |Q x y - G x y| ≤ c) : PSD (shift G c) := by
  have symm : Sym (Q - G) := by
    intro x y
    rw [Matrix.sub_apply, Matrix.sub_apply, hg x y, hs x y]
  intro v
  have bound := rowEnergy symm hr v
  rw [q, Matrix.sub_mulVec, dotProduct_sub] at bound
  rw [shift, q, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have pos := hp v
  unfold q at pos
  linarith

lemma rowBound [Fintype X] {Q : Mat X} (g : ∀ x y, |G x y| ≤ (M : ℝ))
    (p : ∀ x y, |Q x y| ≤ (M : ℝ)) (x : X)
    (hn : (univ.filter fun y => G x y ≠ Q x y).card ≤ n) :
    ∑ y, |Q x y - G x y| ≤ (n : ℝ) * (M + (M : ℝ)) := by
  let S := univ.filter fun y => G x y ≠ Q x y
  rw [← sum_subset (subset_univ S) (by
    intro y hy hny
    have eq : G x y = Q x y := by
      by_contra h
      exact hny (mem_filter.mpr ⟨hy, h⟩)
    simp [eq])]
  refine le_trans (sum_le_card_nsmul _ _ ((M : ℝ) + M) fun y _ =>
    (abs_sub _ _).trans (add_le_add (p x y) (g x y))) ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)

end ProfilesAux

open ProfilesAux

/-- Sparse discrepancies give a uniform diagonal shift for the PSD base case. -/
theorem profiles : Hoffman.RamseyLaw → Hoffman.AnchorLaw → Hoffman.FitLaw → Hoffman.BaseLaw := by
  intro ram anchor fit d E
  obtain ⟨M, hM⟩ := exists_nat_gt (∑ e ∈ E, |e|)
  have bound (e : ℝ) (he : e ∈ E) : |e| ≤ (M : ℝ) :=
    le_trans (single_le_sum (f := fun t => |t|) (fun _ _ => abs_nonneg _) he) hM.le
  choose b L fitAt using fit M
  obtain ⟨N, hmax, amax, build⟩ := anchor d E b
  choose r ramAt using ram
  -- Take a maximum of the whole discrepancy bound over the possible scales.
  let count (i j : ℕ) := d * (E.card + 1) ^ (L i + 1) * r j
  let D := (range (amax + 1)).sup fun i => (range (hmax + 1)).sup (count i)
  refine ⟨N, (D : ℝ) * (M + (M : ℝ)), by positivity, ?_⟩
  intro X _ _ G palette short
  obtain ⟨τ, a, g⟩ := palette
  obtain ⟨h, K, i, Z, fZ, σ, U, H, A, hh, hk, hi, hA, C, hH, anch⟩ :=
    build X τ a G g short
  obtain ⟨P, F⟩ := fitAt i (X ⊕ Z) H _ A C.sym
    (fun y => (le_abs_self _).trans (bound _ (C.entries y y))) hA hH anch
  have hD : count i h ≤ D := by
    exact (le_sup (f := count i) (mem_range.mpr (Nat.lt_succ_of_le hh))).trans
      (le_sup (f := fun j => (range (hmax + 1)).sup (count j))
        (mem_range.mpr (Nat.lt_succ_of_le hi)))
  refine shiftPSD (Q := P.submatrix Sum.inl Sum.inl) g.1
    (fun x y => F.sym (.inl x) (.inl y)) (origPSD F.psd) ?_
  intro x
  apply rowBound (fun u v => bound _ (g.2.1 u v)) (fun u v => F.bound (.inl u) (.inl v)) x
  exact (sparse g C hk F (fun S t => ramAt h X G S t g.1) x).trans hD

end Hoffman
end
