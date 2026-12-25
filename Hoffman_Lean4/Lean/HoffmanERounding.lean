import HoffmanEffectiveDefs

/-! Effective transfer of short PSD tests to a cloud. The private averaging
lemmas follow HoffmanRound. Here the grid supplies the entry bound directly,
and stability applies to the actual finite index type of the test. -/
noncomputable section
open Finset Matrix
namespace Hoffman.Eff
namespace ERoundingAux

variable {Y : Type} [Fintype Y]

private lemma expand_q (A : Mat Y) (v : Y → ℝ) :
    q A v = ∑ i, ∑ j, v i * (A i j * v j) := by
  simp only [q, mulVec, dotProduct, Finset.mul_sum]

/-- Each block of h coordinates receives the same coefficient vᵢ/h. -/
private def block {h : ℕ} (A : Mat (Y × Fin h)) : Mat Y :=
  Matrix.of fun i j => (∑ r : Fin h, (∑ s : Fin h, A (i,r) (j,s)) / (h : ℝ)) / (h : ℝ)

private lemma block_psd {h : ℕ} {A : Mat (Y × Fin h)} (ha : PSD A) : PSD (block A) := by
  intro v
  have hp := ha (fun p => v p.1 / (h : ℝ))
  rw [expand_q, Fintype.sum_prod_type] at hp
  rw [expand_q]
  apply hp.trans_eq
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_prod_type, block, Matrix.of_apply, Finset.sum_div,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  ring

variable {X Z : Type} {d h K : ℕ} {E : Finset ℝ} {τ : X → Fin d}
  {a : Mat (Fin d)} {G : Mat X} {σ : Z → Fin d} {U : Z → Finset X}
  {H : Mat (X ⊕ Z)}

/-- Repeat original labels, and enumerate each symbol's support without repetition. -/
private def sample (U : Z → Finset X) (hu : ∀ z, (U z).card = h) : X ⊕ Z → Fin h → X
  | .inl x, _ => x
  | .inr z, r => ((Finset.equivFinOfCardEq (hu z)).symm r).val

private lemma row_error (hc : Cloud E τ a G h K σ U H)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ t ∈ E, |t| ≤ M) (u y : X ⊕ Z) :
    ∑ r : Fin h, |H (.inl (sample U hc.size u r)) y - H u y| ≤ (K : ℝ) * (M + M) := by
  classical
  cases u with
  | inl x =>
    simp only [sample, sub_self, abs_zero, sum_const_zero]
    positivity
  | inr z =>
    obtain ⟨B, hB, good⟩ := hc.dense z y
    let e := (Finset.equivFinOfCardEq (hc.size z)).symm
    let T := univ.filter fun r => (e r).val ∈ B
    have ht : T.card ≤ K := by
      refine le_trans (card_le_card_of_injOn (fun r => (e r).val) ?_ ?_) hB
      · intro r hr
        exact (mem_filter.mp hr).2
      · intro r _ s _ hrs
        exact e.injective (Subtype.ext hrs)
    let D := fun r => |H (.inl (e r).val) y - H (.inr z) y|
    change ∑ r, D r ≤ _
    calc
      _ = ∑ r ∈ T, D r := by
        symm
        refine sum_subset (subset_univ _) fun r hr hrt => ?_
        have hout : (e r).val ∉ B := fun he => hrt (mem_filter.mpr ⟨hr, he⟩)
        simp only [D, good _ (e r).property hout, sub_self, abs_zero]
      _ ≤ ∑ _r ∈ T, (M + M) := by
        refine sum_le_sum fun r _ => ?_
        exact (abs_sub _ _).trans (add_le_add (hb _ (hc.entries _ _)) (hb _ (hc.entries _ _)))
      _ = (T.card : ℝ) * (M + M) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

private lemma mean_sub (hh : 0 < h) (g : Fin h → ℝ) (c : ℝ) :
    |(∑ r, g r) / (h : ℝ) - c| ≤ (∑ r, |g r - c|) / (h : ℝ) := by
  have hr : (0 : ℝ) < h := by exact_mod_cast hh
  have he : (∑ r, g r) / (h : ℝ) - c = (∑ r, (g r - c)) / (h : ℝ) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hr.ne']
  rw [he, abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hr.le

private lemma double_error (hh : 0 < h) (g : Fin h → Fin h → ℝ) (p : Fin h → ℝ)
    (c D : ℝ) (hg : ∀ r, ∑ s, |g r s - p r| ≤ D) (hp : ∑ r, |p r - c| ≤ D) :
    |(∑ r, (∑ s, g r s) / (h : ℝ)) / (h : ℝ) - c| ≤ (D + D) / (h : ℝ) := by
  have hr : (0 : ℝ) < h := by exact_mod_cast hh
  refine (mean_sub hh (fun r => (∑ s, g r s) / (h : ℝ)) c).trans
    (div_le_div_of_nonneg_right ?_ hr.le)
  calc
    _ ≤ ∑ r, (D / (h : ℝ) + |p r - c|) := by
      refine sum_le_sum fun r _ => (abs_sub_le _ (p r) _).trans (add_le_add_left ?_ _)
      exact (mean_sub hh (g r) (p r)).trans (div_le_div_of_nonneg_right (hg r) hr.le)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hr.ne']
      exact add_le_add_right hp _

end ERoundingAux
open ERoundingAux

/-- A cloud with supports of size at least roundSize preserves positivity on
all tests of order at most b when G passes the enlarged tests. -/
theorem rounding : GridLaw → StableLaw → Rounding := by
  intro gridLaw stable M p K b h hp hpM hsize X Z _ _ d τ a G σ U H hc hG Y _ hY f
  have hh : 0 < h := lt_of_lt_of_le (Nat.succ_pos _) hsize
  have hb := (gridLaw M p hp hpM).2.2
  have hm : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  let t := sample U hc.size
  let F : Y × Fin h → X := fun ir => t (f ir.1) ir.2
  have hcard : Fintype.card (Y × Fin h) ≤ b * (h + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul hY (Nat.le_succ _)
  refine stable M p K b h hp hpM hsize Y hY (H.submatrix f f) _
    (fun i j => hc.sym (f i) (f j)) (fun i j => hc.entries (f i) (f j))
    (block_psd (hG _ hcard F)) ?_
  intro i j
  let D := (K : ℝ) * ((M : ℝ) + M)
  have hD : (4 : ℝ) * K * M = D + D := by unfold D; ring
  rw [hD]
  refine double_error hh (fun r s => G (t (f i) r) (t (f j) s))
    (fun r => H (.inl (t (f i) r)) (f j)) (H (f i) (f j)) D ?_
    (row_error hc hm hb (f i) (f j))
  intro r
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (row_error hc hm hb (f j) (.inl (t (f i) r)))
  intro s _
  rw [← hc.orig, hc.sym (.inl (t (f i) r)) (.inl (t (f j) s)),
    hc.sym (.inl (t (f i) r)) (f j)]

end Hoffman.Eff
