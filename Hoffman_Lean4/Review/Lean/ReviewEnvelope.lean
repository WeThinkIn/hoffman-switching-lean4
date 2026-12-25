import HoffmanMain
import HoffmanEResult

/-!
# The optimal nonnegative, nondecreasing answer

The proof of `Hoffman.monotoneStep` uses a local supremum. Here it has a
public name and a universal property. The qualitative argument stops at
`beta_least`. The last two lemmas connect it to the explicit bound.
-/

set_option autoImplicit false

open Hoffman

namespace HoffmanReview
noncomputable section

/-- All attained optima on the sublevel set, together with zero.
The order `n` varies inside the set. In particular the set is never empty. -/
def candidates (i : ℕ) (t : ℝ) : Set ℝ :=
  {m | m = 0 ∨ ∃ n ≥ i, ∃ R : Mat (Fin n),
    Sym R ∧ Signed R ∧ eig R i ≤ t ∧ best R i = m}

/-- The function βᵢ in the paper. Finiteness is justified by `beta_isLUB`. -/
def beta (i : ℕ) (t : ℝ) : ℝ := sSup (candidates i t)

variable {i : ℕ} (hi : 0 < i)
include hi

/-- A bound uniform in the order makes the real supremum meaningful. -/
theorem beta_isLUB (t : ℝ) : IsLUB (candidates i t) (beta i t) := by
  obtain ⟨f, mono, zero, bound⟩ := Hoffman.refinement i hi
  refine isLUB_csSup (s := candidates i t) ⟨0, Or.inl rfl⟩ ?_
  refine ⟨f t, ?_⟩
  rintro m (rfl | ⟨n, hn, R, sym, signs, ht, rfl⟩)
  · rcases le_total t 0 with ht | ht
    · exact (zero t ht).ge
    · exact (zero 0 le_rfl).symm.trans_le (mono ht)
  · exact (bound n hn R sym signs).trans (mono ht)

/-- Enlarging the threshold enlarges the set of admissible optima. -/
theorem beta_mono : Monotone (beta i) := by
  intro a b hab
  apply (beta_isLUB hi a).mono (beta_isLUB hi b)
  rintro x (hx | ⟨n, hn, R, sym, signs, ha, eq⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨n, hn, R, sym, signs, ha.trans hab, eq⟩

/-- The least element is taken in the pointwise order on real functions.
The comparison class does not assume continuity or vanishing at zero. -/
theorem beta_least :
    IsLeast {f : ℝ → ℝ | Monotone f ∧ (∀ t, 0 ≤ f t) ∧
      ∀ n ≥ i, ∀ R : Mat (Fin n), Sym R → Signed R → best R i ≤ f (eig R i)}
      (beta i) := by
  refine ⟨⟨beta_mono hi, fun t => (beta_isLUB hi t).1 (Or.inl rfl), ?_⟩, ?_⟩
  · intro n hn R sym signs
    exact (beta_isLUB hi _).1 (Or.inr ⟨n, hn, R, sym, signs, le_rfl, rfl⟩)
  · rintro f ⟨mono, nonneg, bound⟩ t
    apply (beta_isLUB hi t).2
    rintro m (rfl | ⟨n, hn, R, sym, signs, ht, rfl⟩)
    · exact nonneg t
    · exact (bound n hn R sym signs).trans (mono ht)

/-- Compare the intrinsic answer and the constructive estimates without
evaluating a single integer in the construction. -/
theorem beta_le_majorant (t : ℝ) : beta i t ≤ Eff.majorant i t := by
  obtain ⟨mono, _, bound⟩ := Eff.hoffman i hi
  have nonneg (x : ℝ) : 0 ≤ Eff.majorant i x := by
    unfold Eff.majorant
    split <;> positivity
  have comparison : beta i ≤ Eff.majorant i :=
    (beta_least hi).2 ⟨mono, nonneg, fun n hn R h s => bound n hn R h s _ le_rfl⟩
  exact comparison t

/-- Equality to zero is asserted for the majorant. Individual minima can
be negative when the input eigenvalue is strictly negative. -/
theorem beta_zero (t : ℝ) (ht : t ≤ 0) : beta i t = 0 :=
  le_antisymm ((beta_le_majorant hi t).trans_eq ((Eff.hoffman i hi).2.1 t ht))
    ((beta_least hi).1.2.1 t)

end
end HoffmanReview
