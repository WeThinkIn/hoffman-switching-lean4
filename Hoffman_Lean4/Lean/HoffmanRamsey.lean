import HoffmanDefs

namespace Hoffman
namespace RamseyAux

variable {X : Type} {G : Mat X} {U W : Finset X} {x : X} {r c : ℝ} {k : ℕ}

/-- A witness of the specified size and colour inside the current vertex set. -/
private def HasSet (G : Mat X) (U : Finset X) (c : ℝ) (k : ℕ) : Prop :=
  ∃ V : Finset X, V ⊆ U ∧ V.card = k ∧ Hom G V c

private theorem empty_set : HasSet G U c 0 :=
  ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp [Hom]⟩

private theorem keep (sub : W ⊆ U) (h : HasSet G W c k) : HasSet G U c k := by
  obtain ⟨V, hV, size, hom⟩ := h
  exact ⟨V, hV.trans sub, size, hom⟩

private theorem extend_set (symm : Sym G) (hx : x ∈ U) (sub : W ⊆ U) (out : x ∉ W)
    (row : ∀ y ∈ W, G x y = c) (h : HasSet G W c k) : HasSet G U c (k + 1) := by
  classical
  obtain ⟨V, hV, size, hom⟩ := h
  have fresh : x ∉ V := fun h => out (hV h)
  refine ⟨insert x V, Finset.insert_subset hx (hV.trans sub),
    (Finset.card_insert_of_notMem fresh).trans (congrArg Nat.succ size), ?_⟩
  intro y hy z hz hne
  rcases Finset.mem_insert.mp hy with rfl | hyV <;>
    rcases Finset.mem_insert.mp hz with rfl | hzV
  · exact (hne rfl).elim
  · exact row _ (hV hzV)
  · exact (symm _ _).trans (row _ (hV hyV))
  · exact hom _ hyV _ hzV hne

/-- Removing the pivot leaves enough vertices in at least one of the two classes. -/
private theorem split_row (hx : x ∈ U) (size : k * 2 ≤ U.card)
    (pairs : ∀ y ∈ U, x ≠ y → Pair r (G x y)) :
    ∃ W : Finset X, W ⊆ U ∧ x ∉ W ∧ k ≤ W.card ∧
      ((∀ y ∈ W, G x y = r) ∨ (∀ y ∈ W, G x y = r + 1)) := by
  classical
  let p := fun y => G x y = r
  let A := (U.erase x).filter p
  let B := (U.erase x).filter (fun y => ¬ p y)
  have sum : A.card + B.card = (U.erase x).card :=
    Finset.card_filter_add_card_filter_not (s := U.erase x) p
  have erase := Finset.card_erase_add_one hx
  by_cases big : k ≤ A.card
  · have sub : A ⊆ U.erase x := Finset.filter_subset _ _
    exact ⟨A, sub.trans (Finset.erase_subset _ _), fun h => Finset.notMem_erase _ _ (sub h),
      big, Or.inl fun _ h => (Finset.mem_filter.mp h).2⟩
  · have sub : B ⊆ U.erase x := Finset.filter_subset _ _
    refine ⟨B, sub.trans (Finset.erase_subset _ _), fun h => Finset.notMem_erase _ _ (sub h),
      by omega, Or.inr ?_⟩
    intro y hy
    obtain ⟨hne, mem⟩ := Finset.mem_erase.mp (sub hy)
    exact (pairs y mem hne.symm).resolve_left (Finset.mem_filter.mp hy).2

/-- Either colour may have its own requested cardinality. Reducing one request
halves the threshold, while the other request stays unchanged. -/
private theorem two_sizes (symm : Sym G) (r : ℝ) (a b : ℕ) :
    ∀ U : Finset X, 2 ^ (a + b) ≤ U.card →
    (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Pair r (G x y)) →
    HasSet G U r a ∨ HasSet G U (r + 1) b := by
  induction a generalizing b with
  | zero => exact fun _ _ _ => Or.inl empty_set
  | succ a iha =>
    induction b with
    | zero => exact fun _ _ _ => Or.inr empty_set
    | succ b ihb =>
      intro U size pairs
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) size)
      rw [Nat.succ_add, pow_succ] at size
      obtain ⟨W, sub, out, big, row⟩ := split_row hx size (pairs x hx)
      have inside : ∀ y ∈ W, ∀ z ∈ W, y ≠ z → Pair r (G y z) :=
        fun y hy z hz => pairs y (sub hy) z (sub hz)
      cases row with
      | inl first =>
        exact (iha (b + 1) W big inside).imp (extend_set symm hx sub out first) (keep sub)
      | inr second =>
        rw [show a + (b + 1) = a + 1 + b by omega] at big
        exact (ihb W big inside).imp (keep sub) (extend_set symm hx sub out second)

end RamseyAux

/-- The two-colour bound used for the homogeneous sets in the signing argument. -/
theorem ramsey : RamseyLaw := by
  intro h
  refine ⟨2 ^ (h + h), ?_⟩
  intro X G U r symm size pairs
  rcases RamseyAux.two_sizes symm r h h U size pairs with
    ⟨V, sub, card, hom⟩ | ⟨V, sub, card, hom⟩
  · exact ⟨V, sub, card, r, hom⟩
  · exact ⟨V, sub, card, r + 1, hom⟩

end Hoffman
