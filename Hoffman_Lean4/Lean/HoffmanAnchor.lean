import HoffmanDefs

/-! Finite scales and anchors for the rounded extension. -/

noncomputable section
open scoped Classical
open Finset
namespace Hoffman
namespace AnchorAux

variable {X Z : Type} {d h K : ℕ} {E : Finset ℝ} {τ : X → Fin d}
  {a : Mat (Fin d)} {G : Mat X} {σ : Z → Fin d} {U : Z → Finset X}
  {H : Mat (X ⊕ Z)}

/-- A clique of one type, with the specified common off-diagonal value. -/
def Clique {Y : Type} (M : Mat Y) (c : Y → Fin d) (t : Fin d) (r : ℝ)
    (S : Finset Y) : Prop :=
  (∀ x ∈ S, c x = t) ∧ Hom M S r

lemma maximumClique {Y : Type} [Fintype Y] (M : Mat Y) (c : Y → Fin d)
    (t : Fin d) (r : ℝ) :
    ∃ S, Clique M c t r S ∧ ∀ T, Clique M c t r T → T.card ≤ S.card := by
  let C := (univ : Finset (Finset Y)).filter (Clique M c t r)
  have hempty : ∅ ∈ C := by simp [C, Clique, Hom]
  obtain ⟨S, hS, hmax⟩ := exists_max_image C card ⟨∅, hempty⟩
  exact ⟨S, (mem_filter.mp hS).2, fun T hT =>
    hmax T (mem_filter.mpr ⟨mem_univ _, hT⟩)⟩

lemma subClique {Y : Type} {M : Mat Y} {c : Y → Fin d} {t : Fin d} {r : ℝ}
    {S T : Finset Y} (hS : Clique M c t r S) (hT : T ⊆ S) : Clique M c t r T :=
  ⟨fun x hx => hS.1 x (hT hx), fun x hx y hy => hS.2 x (hT hx) y (hT hy)⟩

lemma insertClique {Y : Type} {M : Mat Y} {c : Y → Fin d} {t : Fin d} {r : ℝ}
    {S : Finset Y} {x : Y} (hs : Sym M) (hS : Clique M c t r S) (hx : c x = t)
    (hp : ∀ y ∈ S, M x y = r) : Clique M c t r (insert x S) := by
  constructor
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hx
    · exact hS.1 _ hy
  · intro y hy z hz hne
    rcases mem_insert.mp hy with rfl | hy2 <;> rcases mem_insert.mp hz with rfl | hz2
    · exact (hne rfl).elim
    · exact hp _ hz2
    · exact (hs _ _).trans (hp _ hy2)
    · exact hS.2 _ hy2 _ hz2 hne

/-- Avoid all the exceptions on the specified rows, as well as vertices already used. -/
lemma fresh (C : Cloud E τ a G h K σ U H) (z : Z) (V : Finset X)
    (W : Finset (X ⊕ Z)) (hs : V.card + W.card * K < h) :
    ∃ x ∈ U z, x ∉ V ∧ ∀ y ∈ W, H (.inl x) y = H (.inr z) y := by
  have exc := C.dense z
  unfold Few at exc
  choose B hB hgood using exc
  have hlt : (V ∪ W.biUnion B).card < (U z).card := by
    rw [C.size]
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_biUnion_le_card_mul W B K (fun y _ => hB y)) _)) hs
  obtain ⟨x, hx, hout⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨x, hx, fun hv => hout (mem_union_left _ hv), fun y hy =>
    hgood y x hx (fun hb => hout (mem_union_right _ (mem_biUnion.mpr ⟨y, hy, hb⟩)))⟩

/-- Replace the symbols in S by originals. The mixed pairings to V are the
induction invariant, so overlapping supports require no disjointness assumption. -/
lemma realize (C : Cloud E τ a G h K σ U H) (hs : Sym G) (t : Fin d) (r : ℝ)
    (S : Finset Z) (V : Finset X)
    (hS : Clique (H.submatrix Sum.inr Sum.inr) σ t r S)
    (hV : Clique G τ t r V)
    (hm : ∀ x ∈ V, ∀ z ∈ S, H (.inl x) (.inr z) = r)
    (hsize : (V.card + S.card) + (V.card + S.card) * K < h) :
    ∃ T, Clique G τ t r T ∧ T.card = V.card + S.card := by
  induction S using Finset.induction_on generalizing V with
  | empty => exact ⟨V, hV, by simp⟩
  | @insert z S hz ih =>
    rw [card_insert_of_notMem hz] at hsize ⊢
    let W := V.image (Sum.inl : X → X ⊕ Z) ∪ S.image Sum.inr
    have hw : W.card ≤ V.card + (S.card + 1) :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le
        (card_image_le.trans (Nat.le_succ _)))
    obtain ⟨x, hx, hxV, hxW⟩ := fresh C z V W (lt_of_le_of_lt
      (Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_right K hw)) hsize)
    have hxt := (C.types z x hx).trans (hS.1 z (mem_insert_self _ _))
    have hxpair : ∀ y ∈ V, G x y = r := by
      intro y hy
      rw [← C.orig, hxW (.inl y) (mem_union_left _ (mem_image_of_mem _ hy)), C.sym]
      exact hm y hy z (mem_insert_self _ _)
    have hmix : ∀ y ∈ insert x V, ∀ w ∈ S, H (.inl y) (.inr w) = r := by
      intro y hy w hw'
      rcases mem_insert.mp hy with rfl | hy
      · rw [hxW (.inr w) (mem_union_right _ (mem_image_of_mem _ hw'))]
        exact hS.2 z (mem_insert_self _ _) w (mem_insert_of_mem hw')
          (fun e => hz (e.symm ▸ hw'))
      · exact hm y hy w (mem_insert_of_mem hw')
    have heq : (insert x V).card + S.card = V.card + (S.card + 1) := by
      rw [card_insert_of_notMem hxV]; omega
    rw [← heq] at hsize ⊢
    exact ih (insert x V) (subClique hS (subset_insert _ _))
      (insertClique hs hV hxt hxpair) hmix hsize

lemma difference_nonneg {Y : Type} {M : Mat Y} (hp : ShortPSD M 2) (z p : Y) :
    0 ≤ ipDiff M (z,p) (z,p) := by
  let f : Fin 2 → Y := ![z,p]
  let v : Fin 2 → ℝ := ![1,-1]
  have htest := hp (Fin 2) (by simp) f v
  simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, f, v] at htest
  simp only [ipDiff, diff]
  linarith

lemma sameType (C : Cloud E τ a G h K σ U H) {t : Fin d} {z p : Z}
    (hz : σ z = t) (hp : σ p = t) : Pair (a t t) (H (.inr z) (.inr p)) := by
  simpa only [Sum.elim_inr, hz, hp] using C.pair z (.inr p)

lemma trinary (C : Cloud E τ a G h K σ U H) {t : Fin d} {z p : Z}
    (hz : σ z = t) (hp : σ p = t) (y : X ⊕ Z) :
    Trinary (diff H (.inr z, .inr p) y) := by
  have hz' := C.pair z y
  have hp' := C.pair p y
  rw [hz] at hz'
  rw [hp] at hp'
  rcases hz' with hz' | hz' <;> rcases hp' with hp' | hp' <;>
    simp [Trinary, diff, hz', hp']

/-- A lower diagonal forces every pairing of this type to be lower. -/
lemma lower (C : Cloud E τ a G h K σ U H) (hpos : ShortPSD H 2)
    {t : Fin d} {z p : Z} (hz : σ z = t) (hp : σ p = t)
    (hd : H (.inr p) (.inr p) = a t t) :
    ipDiff H (.inr z, .inr p) (.inr z, .inr p) = 0 ∨
    ipDiff H (.inr z, .inr p) (.inr z, .inr p) = 1 := by
  have hnn := difference_nonneg hpos (.inr z) (.inr p)
  simp only [ipDiff, diff, C.sym (.inr p) (.inr z), hd] at hnn ⊢
  rcases sameType C hz hz with hz' | hz' <;> rcases sameType C hz hp with he | he <;>
    rw [hz', he] at hnn ⊢ <;> first | left; ring1 | right; ring1 | linarith

/-- The split required at the selected scale. -/
def Split (G : Mat X) (τ : X → Fin d) (a : Mat (Fin d)) (B h : ℕ) : Prop :=
  ∀ t : Fin d, (∀ S, Clique G τ t (a t t) S → S.card ≤ B) ∨
    ∃ S, Clique G τ t (a t t) S ∧ S.card = h

lemma oneType [Fintype Z] {B : ℕ} (C : Cloud E τ a G h K σ U H)
    (hs : Sym G) (hpos : ShortPSD H 2) (hgap : Split G τ a B h)
    (hbig : B + 1 + (B + 1) * K < h) (t : Fin d) :
    ∃ S : Finset Z, S.card ≤ B + 1 ∧ ∀ z, σ z = t → ∃ p ∈ S, σ p = t ∧
      (ipDiff H (.inr z, .inr p) (.inr z, .inr p) = 0 ∨
       ipDiff H (.inr z, .inr p) (.inr z, .inr p) = 1) := by
  rcases hgap t with hsmall | ⟨V, hV, hv⟩
  · have hd : ∀ z, σ z = t → H (.inr z) (.inr z) = a t t + 1 := by
      intro z hz
      rcases sameType C hz hz with hl | hu
      · have hhom := C.hom z
        rw [hl] at hhom
        have hle := hsmall (U z) ⟨fun x hx => (C.types z x hx).trans hz, hhom⟩
        rw [C.size] at hle
        omega
      · exact hu
    let M : Mat Z := H.submatrix Sum.inr Sum.inr
    obtain ⟨S, hS, hmax⟩ := maximumClique M σ t (a t t)
    have hbound : S.card ≤ B := by
      by_contra! hgt
      obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (show B + 1 ≤ S.card from hgt)
      obtain ⟨V, hV, hv⟩ := realize C hs t (a t t) T ∅ (subClique hS hT)
        (by simp [Clique, Hom]) (by simp) (by simpa only [card_empty, zero_add, hcard] using hbig)
      have := hsmall V hV
      rw [card_empty, zero_add, hcard] at hv
      omega
    refine ⟨S, hbound.trans (Nat.le_succ _), ?_⟩
    intro z hz
    have hu : ∃ p ∈ S, H (.inr z) (.inr p) = a t t + 1 := by
      by_contra! hnone
      have hlow : ∀ p ∈ S, M z p = a t t := by
        intro p hp
        exact Or.resolve_right (sameType C hz (hS.1 _ hp)) (hnone _ hp)
      have hout : z ∉ S := fun h => hnone z h (hd _ hz)
      have hsym : Sym M := fun x y => C.sym (.inr x) (.inr y)
      have hle := hmax _ (insertClique hsym hS hz hlow)
      rw [card_insert_of_notMem hout] at hle
      omega
    obtain ⟨p, hp, hzp⟩ := hu
    have hpt := hS.1 p hp
    refine ⟨p, hp, hpt, Or.inl ?_⟩
    simp only [ipDiff, diff, C.sym (.inr p) (.inr z), hd z hz, hd p hpt, hzp, sub_self]
  · obtain ⟨p, _, hp, hd⟩ := C.cover V t (a t t) hv hV.1 hV.2
    exact ⟨{p}, by simp, fun z hz =>
      ⟨p, mem_singleton_self _, hp, lower C hpos hz hp hd⟩⟩

lemma assemble [Fintype Z] {B : ℕ} (C : Cloud E τ a G h K σ U H)
    (hs : Sym G) (hpos : ShortPSD H 2) (hgap : Split G τ a B h)
    (hbig : B + 1 + (B + 1) * K < h) :
    ∃ A : Finset (X ⊕ Z), A.card ≤ d * (B + 1) ∧
      Anchored H (univ.image (Sum.inr : Z → X ⊕ Z)) A := by
  choose S hcard hcover using oneType C hs hpos hgap hbig
  refine ⟨(univ.biUnion S).image Sum.inr, card_image_le.trans ?_, ?_, ?_⟩
  · simpa using card_biUnion_le_card_mul univ S (B+1) (fun t _ => hcard t)
  · exact image_mono _ (subset_univ _)
  · intro y hy
    obtain ⟨z, _, rfl⟩ := mem_image.mp hy
    obtain ⟨p, hp, hpt, hd⟩ := hcover (σ z) z rfl
    exact ⟨.inr p, mem_image_of_mem _ (mem_biUnion.mpr ⟨σ z, mem_univ _, hp⟩),
      hd, trinary C rfl hpt⟩

/-- Among d+1 consecutive intervals, at least one misses every type maximum. -/
lemma vacant (s : ℕ → ℕ) (hs : StrictMono s) (m : Fin d → ℕ) :
    ∃ i : Fin (d+1), ∀ t, m t ≤ s i ∨ s (i.val+1) < m t := by
  by_contra! hfull
  choose f hflo hfhi using hfull
  have hne : ∀ i j : Fin (d+1), i < j → f i ≠ f j := by
    intro i j hij he
    have hle := (hfhi i).trans (hs.monotone (show i.val + 1 ≤ j.val from hij))
    rw [he] at hle
    exact (hflo j).not_ge hle
  have inj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (hne i j hlt he).elim
    · exact heq
    · exact (hne j i hgt he.symm).elim
  have hcard := Fintype.card_le_of_injective f inj
  simp at hcard

lemma splitScale [Fintype X] (s : ℕ → ℕ) (hs : StrictMono s)
    (G : Mat X) (τ : X → Fin d) (a : Mat (Fin d)) :
    ∃ i : Fin (d+1), Split G τ a (s i) (s (i.val+1)) := by
  choose V hv hmax using fun t => maximumClique G τ t (a t t)
  obtain ⟨i, hi⟩ := vacant s hs (fun t => (V t).card)
  refine ⟨i, fun t => ?_⟩
  rcases hi t with hle | hgt
  · exact Or.inl (fun S hS => (hmax t S hS).trans hle)
  · obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hgt.le
    exact Or.inr ⟨S, subClique (hv t) hS, hcard⟩

lemma restrictOrder {Y : Type} {M : Mat Y} {b n : ℕ} (hp : ShortPSD M n)
    (hle : b ≤ n) : ShortPSD M b :=
  fun T _ hT => hp T (hT.trans hle)

end AnchorAux
open AnchorAux

/-- Choose all scales and test orders before seeing the matrix. The requested
order function may vary arbitrarily with the bound on the anchor count. -/
theorem anchors : Hoffman.CloudLaw → Hoffman.RoundLaw → Hoffman.AnchorLaw := by
  intro clouds rounded d E b
  obtain ⟨K, h₀, makeCloud⟩ := clouds E
  let cap (B : ℕ) := d * (B + 1)
  let order (B : ℕ) := max 2 (b (cap B))
  choose threshold roundAt using fun B => rounded E K (order B)
  let nextSize (B : ℕ) := max (max h₀ (threshold B))
    (max K (B + 1 + (B + 1) * K)) + 1
  let s (i : ℕ) := Nat.rec (motive := fun _ => ℕ) 1 (fun _ B => nextSize B) i
  have step (i : ℕ) : s (i+1) = nextSize (s i) := rfl
  have hs : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [step]
    unfold nextSize
    omega
  let need (i : Fin (d+1)) := max (s (i.val+1) + 1) (order (s i) * (s (i.val+1) + 1))
  let heights (i : Fin (d+1)) := s (i.val+1)
  let caps (i : Fin (d+1)) := cap (s i)
  refine ⟨univ.sup need, univ.sup heights, univ.sup caps, ?_⟩
  intro X _ τ a G typed test
  obtain ⟨i, hgap⟩ := splitScale s hs G τ a
  let B := s i
  let h := s (i.val + 1)
  have heq : h = nextSize B := step i
  have hscale : h₀ ≤ h ∧ threshold B ≤ h ∧ K < h ∧ B + 1 + (B + 1) * K < h := by
    rw [heq]
    unfold nextSize
    omega
  obtain ⟨hc, hr, hk, hbig⟩ := hscale
  have hn : max (h+1) (order B * (h+1)) ≤ univ.sup need :=
    Finset.le_sup (f := need) (mem_univ i)
  obtain ⟨Z, instZ, σ, U, H, C⟩ := makeCloud h hc X d τ a G typed
    (restrictOrder test ((le_max_left _ _).trans hn))
  have hpsd := roundAt B h hr X Z d τ a G σ U H C
    (restrictOrder test ((le_max_right _ _).trans hn))
  obtain ⟨A, hcard, hanch⟩ := assemble C typed.1
    (restrictOrder hpsd (le_max_left _ _)) hgap hbig
  exact ⟨h, K, cap B, Z, instZ, σ, U, H, A,
    Finset.le_sup (f := heights) (mem_univ i), hk,
    Finset.le_sup (f := caps) (mem_univ i), hcard, C,
    restrictOrder hpsd (le_max_right _ _), hanch⟩

end Hoffman
end
