import HoffmanDefs

/-! Simultaneous representatives for all single-type homogeneous sets. -/
noncomputable section
open scoped Classical
open Finset
namespace Hoffman
namespace CloudAux

variable {X : Type} {G : Mat X} {V W : Finset X} {h m : ℕ} {r M : ℝ}

/-- In the test with one extra coordinate, the common off-diagonal term
vanishes against zero-sum weights. The extra index may occur in the set. -/
lemma energy {I : Type} [Fintype I] (f : I → X) (hf : Function.Injective f)
    (hv : ∀ i, f i ∈ V) (hs : Sym G) (hom : Hom G V r) (x : X) (c : ℝ)
    (w : I → ℝ) (hw : ∑ i, w i = 0)
    (hp : PSD (G.submatrix (Option.elim · x f) (Option.elim · x f))) :
    0 ≤ c * (G x x * c + ∑ i, G (f i) x * w i) +
      ∑ i, w i * (G (f i) x * c + (G (f i) (f i) - r) * w i) := by
  have row (i : I) : ∑ j, G (f i) (f j) * w j = (G (f i) (f i) - r) * w i := by
    have he : ∑ j, (G (f i) (f j) * w j - r * w j) =
        G (f i) (f i) * w i - r * w i := by
      apply sum_eq_single_of_mem i (mem_univ _)
      intro j _ hji
      rw [hom _ (hv i) _ (hv j) (hf.ne hji.symm), sub_self]
    rwa [sum_sub_distrib, ← mul_sum, hw, mul_zero, sub_zero, ← sub_mul] at he
  have hx : ∑ i, G x (f i) * w i = ∑ i, G (f i) x * w i := by
    exact sum_congr rfl fun i _ => by rw [hs x (f i)]
  have p := hp (fun o => o.elim c w)
  simp only [q, dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Fintype.sum_option,
    Option.elim_none, Option.elim_some, row, hx] at p
  exact p

/-- Two large classes in a binary column would produce negative energy. -/
lemma no_split {P N : Finset X} (hP : P ⊆ V) (hN : N ⊆ V)
    (p : P.card = m) (n : N.card = m) (x : X) (b : ℝ)
    (lo : ∀ y ∈ P, G y x = b) (hi : ∀ y ∈ N, G y x = b + 1)
    (hs : Sym G) (hom : Hom G V r) (hc : V.card = h)
    (bound : ∀ i j, |G i j| ≤ M) (hr : |r| ≤ M)
    (hm : M * (2*M+1)^2 < (m : ℝ)) (hp : ShortPSD G (h+1)) : False := by
  let f : P ⊕ N → X := Sum.elim Subtype.val Subtype.val
  have sep (i : P) (j : N) : i.val ≠ j.val := by
    intro he
    have e := lo i i.property
    rw [he, hi j j.property] at e
    linarith
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (sep i j he).elim
    · exact (sep j i he.symm).elim
    · exact congrArg Sum.inr (Subtype.ext he)
  have mem : ∀ i, f i ∈ V := by
    rintro (i|i)
    · exact hP i.property
    · exact hN i.property
  have sz : Fintype.card (P ⊕ N) ≤ h := by
    rw [← hc, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun i => (⟨f i, mem i⟩ : V))
      (fun _ _ he => inj (congrArg Subtype.val he))
  let w : P ⊕ N → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  let c := 2*M+1
  have zero : ∑ i, w i = 0 := by simp [w, Fintype.sum_sum_type, p, n]
  have pos := energy f inj mem hs hom x c w zero
    (hp _ (by rw [Fintype.card_option]; omega) _)
  have cp : ∀ i : P, G i.val x = b := fun i => lo _ i.property
  have cn : ∀ i : N, G i.val x = b+1 := fun i => hi _ i.property
  have cross : ∑ i, G (f i) x * w i = -(m : ℝ) := by
    simp [Fintype.sum_sum_type, f, w, cp, cn, p, n]
  have side : ∑ i, w i * (G (f i) x * c + (G (f i) (f i) - r) * w i) ≤
      (∑ i, G (f i) x * w i) * c + ∑ _ : P ⊕ N, 2*M := by
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hd : G (f i) (f i) - r ≤ 2*M := by
      linarith [(abs_le.mp (bound (f i) (f i))).2, (abs_le.mp hr).1]
    have hw : w i = 1 ∨ w i = -1 := by cases i <;> simp [w]
    rcases hw with hw|hw <;> rw [hw] <;> linarith only [hd]
  rw [cross] at pos side
  simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_coe, p, n,
    nsmul_eq_mul, Nat.cast_add] at side
  have dd := mul_le_mul_of_nonneg_right (abs_le.mp (bound x x)).2 (sq_nonneg c)
  dsimp [c] at pos side dd
  linarith only [pos, side, hm, dd, Nat.cast_nonneg (α := ℝ) m]

/-- An off-diagonal value occurs in the alphabet as soon as the set has two points. -/
lemma occurs {E : Finset ℝ} (he : ∀ i j, G i j ∈ E) (hc : 1 < V.card)
    (hom : Hom G V r) : r ∈ E := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hc
  rw [← hom i hi j hj hij]
  exact he i j

/-- Any column is constant outside at most m exceptions. We charge the
possible diagonal entry to the same budget. -/
lemma single (hs : Sym G) (hom : Hom G V r) (hc : V.card = h)
    (bound : ∀ i j, |G i j| ≤ M) (hr : |r| ≤ M)
    (hm : M * (2*M+1)^2 < (m : ℝ)) (hp : ShortPSD G (h+1))
    (x : X) (b : ℝ) (pair : ∀ y ∈ V, y ≠ x → Pair b (G y x)) :
    ∃ v, Few V m (fun y => G y x = v) := by
  let A := V.filter fun y => G y x = b
  let B := V.filter fun y => G y x = b + 1
  by_cases ha : m ≤ A.card
  · have hb : B.card < m := by
      by_contra! hn
      obtain ⟨P, hP, p⟩ := exists_subset_card_eq ha
      obtain ⟨N, hN, n⟩ := exists_subset_card_eq hn
      exact no_split (hP.trans (filter_subset _ _)) (hN.trans (filter_subset _ _))
        p n x b (fun _ hy => (mem_filter.mp (hP hy)).2)
        (fun _ hy => (mem_filter.mp (hN hy)).2) hs hom hc bound hr hm hp
    refine ⟨b, insert x B, (card_insert_le ..).trans hb, ?_⟩
    intro y hy he
    rw [mem_insert, not_or] at he
    exact (pair y hy he.1).resolve_right fun e => he.2 (mem_filter.mpr ⟨hy, e⟩)
  · refine ⟨b+1, insert x A, (card_insert_le ..).trans (Nat.lt_of_not_ge ha), ?_⟩
    intro y hy he
    rw [mem_insert, not_or] at he
    exact (pair y hy he.1).resolve_left fun e => he.2 (mem_filter.mpr ⟨hy, e⟩)

lemma common {α : Type} {S : Finset α} {k l : ℕ} {p q : α → Prop}
    (hp : Few S k p) (hq : Few S l q) (hs : k+l < S.card) :
    ∃ x ∈ S, p x ∧ q x := by
  obtain ⟨A, ha, pa⟩ := hp
  obtain ⟨B, hb, qb⟩ := hq
  obtain ⟨x, hx, he⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt ((card_union_le A B).trans (Nat.add_le_add ha hb)) hs)
  rw [mem_union, not_or] at he
  exact ⟨x, hx, pa _ hx he.1, qb _ hx he.2⟩

lemma apart (V : Finset X) (y : X) : Few V 1 (fun x => x ≠ y) :=
  ⟨{y}, by simp, fun _ _ he => by simpa using he⟩

lemma weaken {p : X → Prop} {k : ℕ} (hp : Few V m p) (hle : m ≤ k) : Few V k p := by
  obtain ⟨A, ha, pa⟩ := hp
  exact ⟨A, ha.trans hle, pa⟩

/-- Simultaneous agreement on a sample S costs at most |S| m exclusions. -/
lemma sample (S : Finset X) (g : X → ℝ)
    (hg : ∀ y, Few V m (fun x => G x y = g y)) :
    Few V (S.card * m) (fun x => ∀ y ∈ S, G x y = g y) := by
  choose B hb he using hg
  refine ⟨S.biUnion B, card_biUnion_le.trans ?_, ?_⟩
  · simpa using (sum_le_sum (s := S) (fun i _ => hb i))
  · intro x hx hout y hy
    exact he y x hx fun hxy => hout (mem_biUnion.mpr ⟨y, hy, hxy⟩)

lemma restrict {p : X → Prop} (sub : V ⊆ W) (hp : Few W m p) : Few V m p := by
  obtain ⟨A, ha, pa⟩ := hp
  exact ⟨A, ha, fun x hx => pa x (sub hx)⟩

/-- Sample more than twice the maximum number of exceptions. Any two rows
agreeing with g throughout the sample have the same selected value. -/
lemma majority (f g : X → ℝ) (hs : Sym G)
    (hf : ∀ x, Few W m (fun y => G y x = f x))
    (hg : ∀ y, Few V m (fun x => G x y = g y))
    (hv : (2*m+1)*m < V.card) (hw : 2*m+1 ≤ W.card) :
    ∃ v, Few V ((2*m+1)*m) (fun x => f x = v) := by
  obtain ⟨S, sub, sz⟩ := exists_subset_card_eq hw
  obtain ⟨A, ha, he⟩ := sample S g hg
  rw [sz] at ha
  obtain ⟨z, hz, hza⟩ := exists_mem_notMem_of_card_lt_card (ha.trans_lt hv)
  refine ⟨f z, A, ha, ?_⟩
  intro x hx hxa
  obtain ⟨y, hy, ex, ez⟩ := common (restrict sub (hf x)) (restrict sub (hf z)) (by omega)
  rw [← ex, ← ez, hs y x, hs y z, he x hx hxa y hy, he z hz hza y hy]

/-- Select a sample on which the reverse representative is already constant,
then a row realizing both the sample and the forward representative. -/
lemma compatible {k : ℕ} {v w : ℝ} (f g : X → ℝ) (hs : Sym G)
    (hf : ∀ x, Few W m (fun y => G y x = f x))
    (hg : ∀ y, Few V m (fun x => G x y = g y))
    (hv : k + (m+1)*m < V.card) (hw : m+k < W.card)
    (ef : Few V k (fun x => f x = v)) (eg : Few W k (fun y => g y = w)) : v = w := by
  obtain ⟨B, hb, eb⟩ := eg
  have sz : m+1 ≤ (W \ B).card := by
    have := card_le_card_sdiff_add_card (s := W) (t := B)
    omega
  obtain ⟨S, sub, sc⟩ := exists_subset_card_eq sz
  obtain ⟨x, _, ex, hx⟩ := common ef (sample S g hg) (by rwa [sc])
  obtain ⟨A, ha, ea⟩ := hf x
  obtain ⟨y, hy, hya⟩ := exists_mem_notMem_of_card_lt_card (show A.card < S.card by omega)
  obtain ⟨hyw, hyb⟩ := mem_sdiff.mp (sub hy)
  rw [← ex, ← ea _ hyw hya, hs y x, hx y hy, eb y hyw hyb]

variable {E : Finset ℝ} {d : ℕ} {τ : X → Fin d} {a : Mat (Fin d)}

/-- First form the columns at original indices, then simultaneously form all
symbol pairings. The cover is given independently of either choice. -/
lemma assemble {Z : Type} (σ : Z → Fin d) (U : Z → Finset X) (diag : Z → ℝ)
    (size : ∀ z, (U z).card = h) (types : ∀ z, ∀ x ∈ U z, τ x = σ z)
    (hom : ∀ z, Hom G (U z) (diag z))
    (cover : ∀ (V : Finset X) (t : Fin d) (r : ℝ), V.card = h →
      (∀ x ∈ V, τ x = t) → Hom G V r → ∃ z, U z = V ∧ σ z = t ∧ diag z = r)
    (ht : Typed E τ a G) (bound : ∀ u ∈ E, |u| ≤ M)
    (hm : M * (2*M+1)^2 < (m : ℝ)) (hp : ShortPSD G (h+1))
    (large : 2*((2*m+1)*m) + 2*m + 2 ≤ h) :
    ∃ H, Cloud E τ a G h ((2*m+1)*m) σ U H := by
  let k := (2*m+1)*m
  have hk : m ≤ k := Nat.le_mul_of_pos_left _ (by omega)
  have hh (z : Z) : 2*k + 2*m + 2 ≤ (U z).card := by rwa [size]
  have first (z : Z) (x : X) : ∃ v, Few (U z) m (fun y => G y x = v) := by
    have hd := occurs ht.2.1 (show 1 < (U z).card by have := hh z; omega) (hom z)
    refine single ht.1 (hom z) (size z) (fun i j => bound _ (ht.2.1 i j))
      (bound _ hd) hm hp x (a (σ z) (τ x)) ?_
    intro y hy hne
    rw [← types z y hy]
    exact ht.2.2 y x hne
  choose F good using first
  have valid (z : Z) (x : X) : F z x ∈ E ∧ Pair (a (σ z) (τ x)) (F z x) := by
    obtain ⟨y, hy, he, hne⟩ := common (good z x) (apart (U z) x) (by have := hh z; omega)
    rw [← he, ← types z y hy]
    exact ⟨ht.2.1 y x, ht.2.2 y x hne⟩
  have self (z : Z) (x : X) (hx : x ∈ U z) : F z x = diag z := by
    obtain ⟨y, hy, he, hne⟩ := common (good z x) (apart (U z) x) (by have := hh z; omega)
    exact he.symm.trans (hom z y hy x hx hne)
  have second (z w : Z) : ∃ v, Few (U z) k (fun x => F w x = v) := by
    apply majority (F w) (F z) ht.1 (good w) (good z)
    · exact lt_of_lt_of_le (show k < 2*k + 2*m + 2 by omega) (hh z)
    · have := hh w
      omega
  choose D close using second
  have symD (z w : Z) : D z w = D w z := by
    apply compatible (F w) (F z) ht.1 (good w) (good z) _ _ (close z w) (close w z)
    · have hkm : (m+1)*m ≤ k := Nat.mul_le_mul_right _ (by omega)
      have := hh z
      omega
    · have := hh w
      omega
  have realize (z w : Z) : ∃ x ∈ U w, D z w = F z x := by
    obtain ⟨A, ha, he⟩ := close w z
    obtain ⟨x, hx, hxa⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < (U w).card by have := hh w; omega)
    exact ⟨x, hx, (symD z w).trans (he x hx hxa).symm⟩
  have diagonal (z : Z) : D z z = diag z := by
    obtain ⟨x, hx, he⟩ := realize z z
    exact he.trans (self z x hx)
  let H : Mat (X ⊕ Z) := Matrix.of (Sum.elim
    (fun x => Sum.elim (G x) (fun z => F z x)) (fun z => Sum.elim (F z) (D z)))
  refine ⟨H, ?_, ?_, fun _ _ => rfl, size, types, ?_, ?_, ?_, ?_⟩
  · rintro (x|z) (y|w)
    · exact ht.1 x y
    · rfl
    · rfl
    · exact symD z w
  · rintro (x|z) (y|w)
    · exact ht.2.1 x y
    · exact (valid w x).1
    · exact (valid z y).1
    · obtain ⟨u, _, he⟩ := realize z w
      change D z w ∈ E
      rw [he]
      exact (valid z u).1
  · intro z
    change Hom G (U z) (D z z)
    rw [diagonal]
    exact hom z
  · rintro z (x|w)
    · exact (valid z x).2
    · obtain ⟨u, hu, he⟩ := realize z w
      change Pair (a (σ z) (σ w)) (D z w)
      rw [he, ← types w u hu]
      exact (valid z u).2
  · rintro z (x|w)
    · exact weaken (good z x) hk
    · exact close z w
  · intro V t r hc ht' hr
    obtain ⟨z, hz, he, hd⟩ := cover V t r hc ht' hr
    exact ⟨z, hz, he, (diagonal z).trans hd⟩

end CloudAux

/-- The exception budget and minimum set size are fixed from E alone. -/
theorem cloud : CloudLaw := by
  intro E
  let M := ∑ u ∈ E, |u|
  have bound : ∀ u ∈ E, |u| ≤ M := fun u hu =>
    single_le_sum (f := fun x : ℝ => |x|) (fun _ _ => abs_nonneg _) hu
  obtain ⟨m, hm⟩ := exists_nat_gt (M * (2*M+1)^2)
  refine ⟨(2*m+1)*m, 2*((2*m+1)*m) + 2*m + 2, ?_⟩
  intro h large X _ d τ a G ht hp
  let Z := {z : Finset X × Fin d × ↥E // z.1.card = h ∧
    (∀ x ∈ z.1, τ x = z.2.1) ∧ Hom G z.1 z.2.2.val}
  let U : Z → Finset X := fun z => z.val.1
  let σ : Z → Fin d := fun z => z.val.2.1
  let diag : Z → ℝ := fun z => z.val.2.2.val
  refine ⟨Z, inferInstance, σ, U, CloudAux.assemble σ U diag (fun z => z.property.1)
    (fun z => z.property.2.1) (fun z => z.property.2.2) ?_ ht bound hm hp large⟩
  intro V t r hc ht' hr
  have he := CloudAux.occurs ht.2.1 (show 1 < V.card by omega) hr
  exact ⟨⟨(V,t,⟨r,he⟩),hc,ht',hr⟩,rfl,rfl,rfl⟩

end Hoffman
