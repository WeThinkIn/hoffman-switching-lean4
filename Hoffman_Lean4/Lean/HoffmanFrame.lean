import HoffmanDefs

/-! Local tests for the orthogonal frame of anchor differences. -/
noncomputable section
open scoped Classical
namespace Hoffman.FrameAux

variable {Y : Type} {H : Mat Y} {b : ℕ}

lemma flip (hs : Sym H) (e f : Y × Y) : ipDiff H e f = ipDiff H f e := by
  unfold ipDiff diff
  rw [hs e.1 f.1, hs e.2 f.1, hs e.1 f.2, hs e.2 f.2]
  ring

/-- Evaluate the test at a label plus a weighted list of differences.
Each endpoint has its own slot, so coincidences cost no side conditions. -/
lemma energy (hs : Sym H) (hp : ShortPSD H b) (y : Y)
    {I : Type} [Fintype I] (e : I → Y × Y) (a : I → ℝ)
    (hb : 1 + (Fintype.card I + Fintype.card I) ≤ b) :
    0 ≤ H y y + (∑ i, a i * diff H (e i) y) +
      ∑ i, a i * (diff H (e i) y + ∑ j, a j * ipDiff H (e i) (e j)) := by
  let f : Unit ⊕ I ⊕ I → Y := Sum.elim (fun _ => y)
    (Sum.elim (fun i => (e i).1) (fun i => (e i).2))
  let v : Unit ⊕ I ⊕ I → ℝ := Sum.elim (fun _ => 1) (Sum.elim a (fun i => -a i))
  let r (x : Y) := H x y + ∑ i, a i * diff H (e i) x
  have row (k : Unit ⊕ I ⊕ I) : (H.submatrix f f).mulVec v k = r (f k) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, v, f, Sum.elim_inl, Sum.elim_inr, mul_one, mul_neg,
      Finset.sum_neg_distrib, r]
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold diff
    rw [hs (e i).1, hs (e i).2]
    ring
  have dr (i : I) : r (e i).1 - r (e i).2 =
      diff H (e i) y + ∑ j, a j * ipDiff H (e i) (e j) := by
    unfold r
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [flip hs (e i) (e j), ← mul_sub]
    rfl
  have h := hp (Unit ⊕ I ⊕ I) (by simpa only [Fintype.card_sum, Fintype.card_unit] using hb) f v
  unfold q dotProduct at h
  simp only [row, Fintype.sum_sum_type, Fintype.sum_unique, v, f, Sum.elim_inl,
    Sum.elim_inr, one_mul, neg_mul, Finset.sum_neg_distrib] at h
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib] at h
  simp_rw [← mul_sub, dr] at h
  exact h

/-- A linear function bounded below on the real line has zero slope. -/
lemma vanish {d x : ℝ} (h : ∀ t : ℝ, 0 ≤ d + 2*t*x) : x = 0 := by
  by_contra hn
  have bad := h ((-d-1) / (2*x))
  rw [mul_assoc, mul_left_comm, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)] at bad
  linarith

lemma zeroColumn (hs : Sym H) (hp : ShortPSD H b) (hb : 5 ≤ b)
    (e : Y × Y) (he : ipDiff H e e = 0) (y : Y) : diff H e y = 0 := by
  apply vanish (d := H y y)
  intro t
  have h := energy hs hp y (fun _ : Unit => e) (fun _ => t)
    (by simp only [Fintype.card_unit]; omega)
  simp only [Fintype.sum_unique, he, mul_zero, add_zero] at h
  linarith

lemma orient {x y : ℝ} (hx : Trinary x) (hy : Trinary y) (hn : x - y ≠ 0) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ 1 ≤ c * (x-y) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | (refine ⟨1, .inl rfl, ?_⟩; norm_num; done)
          | (refine ⟨-1, .inr rfl, ?_⟩; norm_num; done)
          | norm_num at hn

lemma align (hs : Sym H) (hp : ShortPSD H b) (hb : 5 ≤ b)
    (e f : Y × Y) (he : ipDiff H e e = 1) (hf : ipDiff H f f = 1)
    (ht : ∀ y, Trinary (diff H e y)) (hn : ipDiff H e f ≠ 0) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ y, diff H e y = c * diff H f y := by
  obtain ⟨c, hc, hcf⟩ := orient (ht f.1) (ht f.2) hn
  change 1 ≤ c * ipDiff H e f at hcf
  refine ⟨c, hc, fun y => sub_eq_zero.mp ?_⟩
  apply vanish (d := H y y)
  intro t
  have h := energy hs hp y (fun i : Bool => if i then e else f)
    (fun i => if i then t else -c*t) (by simpa using hb)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, he, hf, flip hs f e] at h
  have h₁ := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hcf)
  rcases hc with rfl | rfl <;> linarith only [h, h₁]

/-- Subtract the components of y along a short orthonormal family. -/
lemma count (hs : Sym H) (hp : ShortPSD H b) (y : Y) (S : Finset (Y × Y))
    (hb : 1 + (S.card + S.card) ≤ b)
    (hu : ∀ e ∈ S, ipDiff H e e = 1)
    (ho : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ipDiff H e f = 0)
    (ha : ∀ e ∈ S, Trinary (diff H e y) ∧ diff H e y ≠ 0) :
    (S.card : ℝ) ≤ H y y := by
  let a (i : S) := -diff H i.val y
  have coord (i : S) : (∑ j : S, a j * ipDiff H i.val j.val) = a i := by
    rw [Fintype.sum_eq_single i, hu i.val i.property, mul_one]
    intro j hji
    rw [ho i.val i.property j.val j.property (fun h => hji (Subtype.ext h.symm)), mul_zero]
  have term (i : S) : a i * diff H i.val y = -1 := by
    obtain ⟨ht, hn⟩ := ha i.val i.property
    unfold a
    rcases ht with h | h | h
    · rw [h]; norm_num
    · exact (hn h).elim
    · rw [h]; norm_num
  have h := energy hs hp y (fun i : S => i.val) a (by simpa using hb)
  simp_rw [coord, term] at h
  simp [a] at h
  linarith

variable {L A : Finset Y}

def Eligible (H : Mat Y) (L A : Finset Y) (e : Y × Y) : Prop :=
  e.1 ∈ L ∧ e.2 ∈ A ∧ ipDiff H e e = 1 ∧ ∀ y, Trinary (diff H e y)

structure Family (H : Mat Y) (L A : Finset Y) (D : Finset (Y × Y)) : Prop where
  good : ∀ e ∈ D, Eligible H L A e
  orth : ∀ e ∈ D, ∀ f ∈ D, e ≠ f → ipDiff H e f = 0

/-- Every eligible direction meets some representative nonorthogonally. -/
lemma maximal [Fintype Y] (hs : Sym H) (L A : Finset Y) :
    ∃ D, Family H L A D ∧ ∀ e, Eligible H L A e → ∃ f ∈ D, ipDiff H e f ≠ 0 := by
  let U := Finset.univ.filter (Family H L A)
  have mem (D) : D ∈ U ↔ Family H L A D := by simp [U]
  have hem : U.Nonempty := ⟨∅, (mem ∅).mpr ⟨by simp, by simp⟩⟩
  obtain ⟨D, hd, hmax⟩ := Finset.exists_max_image U Finset.card hem
  have hD := (mem D).mp hd
  refine ⟨D, hD, ?_⟩
  intro e he
  by_contra h
  have hz (f) (hf : f ∈ D) : ipDiff H e f = 0 := by
    by_contra hne
    exact h ⟨f, hf, hne⟩
  have hnot : e ∉ D := fun hmem => zero_ne_one ((hz e hmem).symm.trans he.2.2.1)
  have hins : Family H L A (insert e D) := by
    constructor
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact he
      · exact hD.good x hx
    · intro x hx z hz' hne
      rcases Finset.mem_insert.mp hx with hx' | hxD
      · subst x
        rcases Finset.mem_insert.mp hz' with hze | hzD
        · exact (hne hze.symm).elim
        · exact hz z hzD
      · rcases Finset.mem_insert.mp hz' with hze | hzD
        · subst z
          rw [flip hs]
          exact hz x hxD
        · exact hD.orth x hxD z hzD hne
  have hle := hmax _ ((mem _).mpr hins)
  rw [Finset.card_insert_of_notMem hnot] at hle
  omega

lemma incidence (hs : Sym H) {M : ℕ} (hd : ∀ y, H y y ≤ M)
    (hp : ShortPSD H b) (hb : 2*M + 3 ≤ b)
    {D : Finset (Y × Y)} (hD : Family H L A D) (y : Y) :
    ∃ B : Finset (Y × Y), B ⊆ D ∧ B.card ≤ M ∧
      ∀ e ∈ D, e ∉ B → diff H e y = 0 := by
  let B := D.filter (fun e => diff H e y ≠ 0)
  refine ⟨B, Finset.filter_subset _ _, ?_, ?_⟩
  · by_contra! hlarge
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlarge)
    have sub (e) (he : e ∈ S) := Finset.mem_filter.mp (hS he)
    have hle := count hs hp y S (by omega)
      (fun e he => (hD.good e (sub e he).1).2.2.1)
      (fun e he f hf => hD.orth e (sub e he).1 f (sub f hf).1)
      (fun e he => ⟨(hD.good e (sub e he).1).2.2.2 y, (sub e he).2⟩)
    rw [hcard, Nat.cast_succ] at hle
    linarith [hd y]
  · intro e he hnot
    by_contra hn
    exact hnot (Finset.mem_filter.mpr ⟨he, hn⟩)

end Hoffman.FrameAux

namespace Hoffman
open FrameAux

/-- An orthonormal frame of differences obtained using only bounded local tests. -/
theorem frame : Hoffman.FrameLaw := by
  intro M
  refine ⟨max 5 (2*M + 3), ?_⟩
  intro Y inst H L A hs hd hp ha
  obtain ⟨D, hD, hmax⟩ := FrameAux.maximal hs L A
  refine ⟨D, ha.1, ?_, ?_, hD.orth, incidence hs hd hp (le_max_right _ _) hD, ?_⟩
  · intro e he
    exact ⟨(hD.good e he).1, (hD.good e he).2.1⟩
  · intro e he
    exact (hD.good e he).2.2.1
  · intro z hz
    obtain ⟨p, hpa, hlen, ht⟩ := ha.2 z hz
    refine ⟨p, hpa, ?_⟩
    rcases hlen with hzero | hone
    · left
      intro y
      exact sub_eq_zero.mp (zeroColumn hs hp (le_max_left _ _) (z,p) hzero y)
    · obtain ⟨f, hf, hn⟩ := hmax (z,p) ⟨hz, hpa, hone, ht⟩
      obtain ⟨c, hc, hcol⟩ := align hs hp (le_max_left _ _) (z,p) f hone
        (hD.good f hf).2.2.1 ht hn
      right
      refine ⟨f, hf, c, hc, fun y => ?_⟩
      rw [← hcol y]
      change H z y = H p y + (H z y - H p y)
      ring

end Hoffman
