import HoffmanDefs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Orthogonal subtraction on small tests, followed by projection onto the residual anchors. -/
noncomputable section
open Matrix
open scoped Classical
namespace Hoffman
namespace ProjectAux

variable {Y I : Type} {H : Mat Y} {L A : Finset Y} {D : Finset (Y × Y)} {M : ℕ}

/-- The part of the kernel supplied by a family of unit differences. -/
def coords (H : Mat Y) (B : Finset (Y × Y)) : Mat Y :=
  Matrix.of fun x y => ∑ e ∈ B, diff H e x * diff H e y

lemma coords_sym (H : Mat Y) (B : Finset (Y × Y)) : Sym (coords H B) := by
  intro x y
  simp only [coords, Matrix.of_apply, mul_comm]

lemma residual_sym (hs : Sym H) (B : Finset (Y × Y)) : Sym (H - coords H B) := by
  intro x y
  simp only [Matrix.sub_apply, hs x y, coords_sym H B x y]

/-- The orthogonal coordinates reproduce every selected direction. -/
lemma coords_diff (h : Frame H L A D M) {B : Finset (Y × Y)} (hb : B ⊆ D)
    {e : Y × Y} (he : e ∈ D) (y : Y) :
    diff (coords H B) e y = if e ∈ B then diff H e y else 0 := by
  simp only [diff, coords, of_apply, ← Finset.sum_sub_distrib, ← sub_mul]
  change ∑ f ∈ B, ipDiff H f e * diff H f y = _
  have hz : ∀ f ∈ B, f ≠ e → ipDiff H f e * diff H f y = 0 := by
    intro f hf hne
    rw [h.ortho f (hb hf) e he hne, zero_mul]
  split
  · rename_i heB
    rw [Finset.sum_eq_single_of_mem e heB hz, h.unit e he, one_mul]
    rfl
  · rename_i heB
    exact Finset.sum_eq_zero fun f hf => hz f hf (by rintro rfl; contradiction)

lemma diff_sub (G K : Mat Y) (e : Y × Y) (y : Y) :
    diff (G - K) e y = diff G e y - diff K e y := by
  simp only [diff, Matrix.sub_apply]
  ring

/-- Evaluate a test after adjoining one coordinate with coefficient t. -/
lemma extend_eq [Fintype I] (hs : Sym H) (f : I → Y) (z : Y) (v : I → ℝ) (t : ℝ) :
    let g : Option I → Y := fun i => i.elim z f
    q (H.submatrix g g) (fun i => i.elim t v) =
      q (H.submatrix f f) v + 2*t*(v ⬝ᵥ (fun i => H (f i) z)) + t^2*H z z := by
  dsimp only
  simp only [q, dotProduct, mulVec, submatrix_apply, Fintype.sum_option,
    Option.elim_none, Option.elim_some, mul_add, Finset.sum_add_distrib]
  have he : (∑ i, v i * (H (f i) z * t)) = (v ⬝ᵥ (fun i => H (f i) z)) * t := by
    simp only [dotProduct, Finset.sum_mul, mul_assoc]
  have hf : (∑ i, H z (f i) * v i) = v ⬝ᵥ (fun i => H (f i) z) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hs z, mul_comm]
  rw [he, hf]
  simp only [dotProduct]
  ring

lemma extend_test [Fintype I] {b : ℕ} (hs : Sym H) (hp : ShortPSD H (b+1))
    (hi : Fintype.card I ≤ b) (f : I → Y) (z : Y) (v : I → ℝ) (t : ℝ) :
    0 ≤ q (H.submatrix f f) v + 2*t*(v ⬝ᵥ (fun i => H (f i) z)) + t^2*H z z := by
  rw [← extend_eq hs]
  exact hp (Option I) (by simpa using hi) _ _

/-- Subtract one coordinate by testing the vector with the opposite component
on its two endpoints. The endpoints may already be among the tested labels. -/
lemma subtract_one {b : ℕ} (hs : Sym H) (hp : ShortPSD H (b+2)) (e : Y × Y)
    (hu : ipDiff H e e = 1) : ShortPSD (H - coords H {e}) b := by
  intro I _ hi f v
  let d : I → ℝ := fun i => diff H e (f i)
  let c := v ⬝ᵥ d
  let g : Option I → Y := fun i => i.elim e.2 f
  let u : Option I → ℝ := fun i => i.elim c v
  have htest := extend_test hs hp (I := Option I) (by simpa using hi) g e.1 u (-c)
  have expand : q (H.submatrix g g) u = q (H.submatrix f f) v +
      2*c*(v ⬝ᵥ (fun i => H (f i) e.2)) + c^2*H e.2 e.2 :=
    extend_eq hs f e.2 v c
  have cross : (u ⬝ᵥ (fun i => H (g i) e.1)) = c * H e.2 e.1 +
      (v ⬝ᵥ (fun i => H (f i) e.1)) := by
    simp only [dotProduct, Fintype.sum_option, u, g, Option.elim_none, Option.elim_some]
  have hc : c = (v ⬝ᵥ (fun i => H (f i) e.1)) - (v ⬝ᵥ (fun i => H (f i) e.2)) := by
    rw [← dotProduct_sub]
    unfold c d diff
    congr 1
    funext i
    simp only [Pi.sub_apply, hs e.1 (f i), hs e.2 (f i)]
  have hv : (coords H {e}).submatrix f f *ᵥ v = c • d := by
    funext i
    change (∑ j, coords H {e} (f i) (f j) * v j) = c * d i
    rw [mul_comm, show c = d ⬝ᵥ v from dotProduct_comm v d]
    simp only [coords, of_apply, Finset.sum_singleton, d, dotProduct, Finset.mul_sum, mul_assoc]
  rw [expand, cross] at htest
  simp only [ipDiff, diff, hs e.1 e.2] at hu
  change 0 ≤ v ⬝ᵥ (H.submatrix f f - (coords H {e}).submatrix f f) *ᵥ v
  rw [sub_mulVec, dotProduct_sub, hv, dotProduct_smul, smul_eq_mul]
  change 0 ≤ q (H.submatrix f f) v - c * c
  linarith only [htest, congrArg (fun x : ℝ => c^2 * x) hu,
    congrArg (fun x : ℝ => 2*c*x) hc]

lemma subtract_many (hs : Sym H) (h : Frame H L A D M)
    (B : Finset (Y × Y)) (hb : B ⊆ D) (b : ℕ)
    (hp : ShortPSD H (b + 2*B.card)) : ShortPSD (H - coords H B) b := by
  induction B using Finset.induction_on generalizing b with
  | empty =>
    have hem : coords H ∅ = 0 := by ext; simp [coords]
    simpa only [hem, sub_zero, Finset.card_empty, mul_zero, add_zero] using hp
  | @insert e B he ih =>
    obtain ⟨hed, hbd⟩ := Finset.insert_subset_iff.mp hb
    have heq : H - coords H (insert e B) =
        (H - coords H B) - coords (H - coords H B) {e} := by
      ext x y
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply]
      have hd (z : Y) : diff (H - coords H B) e z = diff H e z := by
        rw [diff_sub, coords_diff h hbd hed, if_neg he, sub_zero]
      change H x y - (∑ f ∈ insert e B, diff H f x * diff H f y) = _
      rw [Finset.sum_insert he]
      simp only [coords, of_apply, Finset.sum_singleton] at hd ⊢
      rw [hd, hd]
      ring
    rw [heq]
    apply subtract_one (residual_sym hs B)
    · apply ih hbd
      rw [Finset.card_insert_of_notMem he] at hp
      rwa [show b + 2 + 2*B.card = b + 2*(B.card+1) by omega]
    · simp only [ipDiff, diff_sub, coords_diff h hbd hed, if_neg he, sub_zero]
      exact h.unit e hed

lemma active (h : Frame H L A D M) (S : Finset Y) :
    ∃ B : Finset (Y × Y), B ⊆ D ∧ B.card ≤ S.card*M ∧
      ∀ x ∈ S, ∀ e ∈ D, e ∉ B → diff H e x = 0 := by
  choose U hu using h.degree
  refine ⟨S.biUnion U, ?_, Finset.card_biUnion_le_card_mul S U M
    (fun x _ => (hu x).2.1), ?_⟩
  · intro e he
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp he
    exact (hu x).1 hx
  · intro x hx e he hne
    exact (hu x).2.2 e he (fun hm => hne (Finset.mem_biUnion.mpr ⟨x, hx, hm⟩))

lemma residual_short (hs : Sym H) (h : Frame H L A D M) (b : ℕ)
    (hp : ShortPSD H (b + 2*(b*M))) : ShortPSD (H - coords H D) b := by
  intro I _ hi f
  obtain ⟨B,hb,hc,hz⟩ := active h (Finset.univ.image f)
  have hle : B.card ≤ b*M := hc.trans (Nat.mul_le_mul_right _
    (Finset.card_image_le.trans (by simpa using hi)))
  have heq : (H - coords H D).submatrix f f = (H - coords H B).submatrix f f := by
    ext i j
    simp only [submatrix_apply, Matrix.sub_apply, coords, of_apply]
    congr 1
    exact (Finset.sum_subset hb fun e he hen => by
      rw [hz (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i)) e he hen, zero_mul]).symm
  rw [heq]
  exact subtract_many hs h B hb b (fun J _ hj => hp J (by omega)) I hi f

/-- Every linear functional vanishing on the image of the anchor matrix
vanishes on the prescribed column. No nonsingularity is required. -/
lemma solve [Fintype I] {b : ℕ} (hs : Sym H) (hp : ShortPSD H (b+1))
    (hi : Fintype.card I ≤ b) (f : I → Y) (z : Y) :
    ∃ v, (H.submatrix f f) *ᵥ v = (fun i => H (f i) z) := by
  let S := H.submatrix f f
  let w : I → ℝ := fun i => H (f i) z
  change w ∈ LinearMap.range S.mulVecLin
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  obtain ⟨u,rfl⟩ := (dotProductEquiv ℝ I).surjective φ
  have hz (v : I → ℝ) : u ⬝ᵥ S *ᵥ v = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hφ _ ⟨v,rfl⟩
  change u ⬝ᵥ w = 0
  by_contra hn
  let t := -(H z z / 2 + 1) / (u ⬝ᵥ w)
  have ht : t * (u ⬝ᵥ w) = -(H z z / 2 + 1) := div_mul_cancel₀ _ hn
  have test := extend_test hs hp hi f z (t • u) 1
  change 0 ≤ (t • u) ⬝ᵥ S *ᵥ (t • u) + 2 * 1 * ((t • u) ⬝ᵥ w) + 1^2 * H z z at test
  rw [smul_dotProduct, hz, smul_dotProduct, smul_eq_mul, smul_eq_mul, ht] at test
  linarith only [test]

lemma pull_psd [Fintype I] [Fintype Y] {S : Mat I} (hp : PSD S) (B : Matrix I Y ℝ) :
    PSD (Bᵀ * (S * B)) := by
  intro v
  rw [q, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
  exact hp _

/-- Project onto the residual anchor block. Each row is a linear combination
of its anchor rows, with the same bound on the diagonal. -/
lemma core [Fintype I] [Fintype Y] {b : ℕ} (hs : Sym H) (hp : ShortPSD H (b+1))
    (hi : Fintype.card I ≤ b) (f : I → Y) :
    ∃ Q : Mat Y, Sym Q ∧ PSD Q ∧ (∀ x, Q x x ≤ H x x) ∧
      (∀ z p, (∀ y, H z y = H (f p) y) → ∀ y, Q z y = H z y) ∧
      (∀ x y w, (∀ i, H (f i) y = H (f i) w) → Q x y = Q x w) := by
  choose v hv using solve hs hp hi f
  let S := H.submatrix f f
  let B : Matrix I Y ℝ := Matrix.of fun i x => v x i
  let Q := Bᵀ * (S * B)
  have hS : Sᵀ = S := by ext i j; exact hs _ _
  have hQ : Sym Q := by
    have he : Qᵀ = Q := by
      unfold Q
      rw [transpose_mul, transpose_mul, transpose_transpose, hS, Matrix.mul_assoc]
    intro x y
    exact congrArg (fun G : Mat Y => G y x) he
  have hc (x y : Y) : Q x y = v x ⬝ᵥ (fun i => H (f i) y) := by
    rw [← hv y]
    rfl
  refine ⟨Q,hQ,pull_psd (hp I (by omega) f) B, ?_, ?_, ?_⟩
  · intro x
    have ht := extend_test hs hp hi f x (v x) (-1)
    rw [q, hv] at ht
    rw [hc]
    linarith only [ht]
  · intro z p hz y
    rw [hQ, hc, hz y]
    have hw : (fun i => H (f i) z) = S p := by
      funext i
      rw [hs _ z, hz]
      rfl
    rw [hw, dotProduct_comm]
    exact congrFun (hv y) p
  · intro x y w hw
    rw [hc, hc, funext hw]

lemma coords_psd [Fintype Y] (H : Mat Y) (D : Finset (Y × Y)) : PSD (coords H D) := by
  let B : Matrix D Y ℝ := Matrix.of fun e x => diff H e.val x
  have heq : coords H D = Bᵀ * B := by
    ext i j
    rw [mul_apply]
    exact (Finset.sum_coe_sort D (fun e => diff H e i * diff H e j)).symm
  rw [heq]
  intro v
  rw [q, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma entries_bound [Fintype Y] (hs : Sym H) (hp : PSD H) (hd : ∀ y, H y y ≤ M)
    (x y : Y) : |H x y| ≤ (M : ℝ) := by
  have ha := hp (Pi.single x 1 + Pi.single y 1)
  have hb := hp (Pi.single x 1 - Pi.single y 1)
  simp only [q, mulVec_add, mulVec_sub, mulVec_single_one, add_dotProduct, sub_dotProduct,
    single_dotProduct, Pi.add_apply, Pi.sub_apply, Matrix.col_apply, hs y x] at ha hb
  exact abs_le.mpr ⟨by linarith only [ha, hd x, hd y], by linarith only [hb, hd x, hd y]⟩

lemma residual_anchor (hs : Sym H) (h : Frame H L A D M) {z : Y} (hz : z ∈ L) :
    ∃ p ∈ A, ∀ y, (H - coords H D) z y = (H - coords H D) p y := by
  obtain ⟨p,hp,hh⟩ := h.span z hz
  refine ⟨p,hp,?_⟩
  rcases hh with heq | ⟨e, he, c, _, heq⟩
  · intro y
    have eq (f : Y × Y) : diff H f z = diff H f p := by
      unfold diff
      rw [hs _ z, hs _ z, heq, heq, hs p, hs p]
    simp only [Matrix.sub_apply, coords, of_apply, eq, heq]
  · intro y
    have eq (f : Y × Y) : diff H f z = diff H f p + c * ipDiff H e f := by
      unfold ipDiff diff
      rw [hs _ z, hs _ z, heq, heq, hs p, hs p]
      unfold diff
      ring
    have hc : coords H D z y = coords H D p y + c * diff H e y := by
      change (∑ f ∈ D, diff H f z * diff H f y) = _
      simp_rw [eq, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hu : (∑ f ∈ D, ipDiff H e f * diff H f y) = diff H e y := by
        rw [Finset.sum_eq_single_of_mem e he, h.unit e he, one_mul]
        intro f hf hne
        rw [h.ortho e he f hf (Ne.symm hne), zero_mul]
      rw [hu]
      rfl
    rw [Matrix.sub_apply, Matrix.sub_apply, heq y, hc]
    ring

lemma profiles (h : Frame H L A D M) {a : ℕ} (ha : A.card ≤ a) (x : Y) :
    ∃ B : Finset Y, B ⊆ L ∧ B.card ≤ a + (a+1)*M ∧
      ∀ y w, (∀ z ∈ B, H z y = H z w) →
        (∀ z ∈ insert x A, coords H D z y = coords H D z w) ∧
        ∀ p ∈ A, (H - coords H D) p y = (H - coords H D) p w := by
  obtain ⟨U,hu,hc,hz⟩ := active h (insert x A)
  let B := A ∪ U.image Prod.fst
  refine ⟨B, ?_, ?_, ?_⟩
  · intro z hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact h.sub hm
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hm
    exact (h.ends e (hu he)).1
  · have hsize : (insert x A).card ≤ a+1 :=
      (Finset.card_insert_le x A).trans (Nat.add_le_add_right ha 1)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ha
      (Finset.card_image_le.trans (hc.trans (Nat.mul_le_mul_right _ hsize))))
  · intro y w he
    have eq (z : Y) (hm : z ∈ insert x A) : coords H D z y = coords H D z w := by
      apply Finset.sum_congr rfl
      intro e hed
      by_cases heu : e ∈ U
      · have h1 : e.1 ∈ B := Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.fst heu)
        have h2 : e.2 ∈ B := Finset.mem_union_left _ (h.ends e hed).2
        rw [show diff H e y = diff H e w from congrArg₂ (· - ·) (he _ h1) (he _ h2)]
      · rw [hz z hm e hed heu, zero_mul, zero_mul]
    refine ⟨eq, ?_⟩
    intro p hp
    rw [Matrix.sub_apply, Matrix.sub_apply, he p (Finset.mem_union_left _ hp),
      eq p (Finset.mem_insert_of_mem hp)]

end ProjectAux
open ProjectAux

/-- Fit the distinguished columns by a global positive semidefinite matrix. -/
theorem project : ProjectLaw := by
  intro M a
  refine ⟨a+1 + 2*((a+1)*M), a + (a+1)*M, ?_⟩
  intro Y _ H L A D hs hd ha hp h
  have hr := residual_short hs h (a+1) hp
  obtain ⟨Q,hqs,hqp,hqd,hqe,hqr⟩ := core (residual_sym hs D) hr
    (I := ↥A) (by simpa using ha) Subtype.val
  let P := Q + coords H D
  have hps : Sym P := by
    intro x y
    simp only [P, Matrix.add_apply, hqs x y, coords_sym H D x y]
  have hpp : PSD P := by
    intro v
    rw [q, show P = Q + coords H D from rfl, add_mulVec, dotProduct_add]
    exact add_nonneg (hqp v) (coords_psd H D v)
  have hpd (x : Y) : P x x ≤ (M : ℝ) := by
    have hd' := hqd x
    rw [Matrix.sub_apply] at hd'
    exact (le_sub_iff_add_le.mp hd').trans (hd x)
  refine ⟨P, hps, hpp, entries_bound hps hpp hpd, ?_, ?_⟩
  · intro z hz y
    obtain ⟨p,hp',he⟩ := residual_anchor hs h hz
    change Q z y + coords H D z y = _
    rw [hqe z ⟨p,hp'⟩ he y, Matrix.sub_apply, sub_add_cancel]
  · intro x
    obtain ⟨B,hb,hc,he⟩ := profiles h ha x
    refine ⟨B,hb,hc,?_⟩
    intro y w hw
    obtain ⟨hc',hr'⟩ := he y w hw
    exact congrArg₂ (· + ·) (hqr x y w (fun p => hr' p p.property))
      (hc' x (Finset.mem_insert_self _ _))

end Hoffman
