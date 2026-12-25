import HoffmanEffectiveDefs

namespace Hoffman.Eff
open Matrix DescentAux

/-- The next test order and shift are fixed before the failed test is selected.
The induction hypothesis allows any denominator within the new grid budget. -/
theorem inductionStep : Base → GapLaw → NewGrid → NewTypes → Local := by
  intro base gap newGrid newTypes k
  induction k with
  | zero =>
    intro d M p hp hpM X inst dec G pal tests
    rw [levels] at tests ⊢
    apply psd_negLe (base d M p hp hpM X G pal ?_)
    intro I fi hi f
    exact negLe_zero (tests I hi f)
  | succ k ih =>
    intro d M p hp hpM X inst dec G pal tests
    let b := baseN d M
    let r := levels k (typesNext d M b) (gridNext M b)
    rw [levels] at tests ⊢
    change Tests G (k+1) (b + r.1) at tests
    change NegLe (shift G (↑(max (baseC d M) r.2) : ℝ)) (k+1)
    by_cases h : ShortPSD G b
    · exact raiseShift (psd_negLe (base d M p hp hpM X G pal h))
        (Nat.cast_le.mpr (le_max_left _ _))
    -- A failed pullback can have repeated labels.
    obtain ⟨I, fi, hi, f, bad⟩ : ∃ (I : Type) (fi : Fintype I),
        Fintype.card I ≤ b ∧ ∃ f : I → X, ¬ PSD (G.submatrix f f) := by
      by_contra hn
      apply h
      intro I fi hi f
      exact Classical.byContradiction fun bad => hn ⟨I, fi, hi, f, bad⟩
    obtain ⟨τ, a, typed⟩ := pal
    have hs := typed.1
    have entries := typed.2.1
    obtain ⟨v, hv, he⟩ := gap b M p hp hpM I hi (G.submatrix f f)
      (fun i j => hs (f i) (f j)) (fun i j => entries (f i) (f j)) bad
    let x := fun i => (v i : ℝ)
    have hd : q (G.submatrix f f) x < 0 := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg p) hn)) (he.trans_lt neg_one_lt_zero)
    obtain ⟨p', hp', hpM', mem⟩ := newGrid b M p hp hpM X I hi G f v entries hv hd
    have refined := newTypes d M p b hp hpM X I hi G f x (q (G.submatrix f f) x)
      (grid (gridNext M b) p') ⟨τ, a, typed⟩ mem
    have smaller := testStep (N := r.1) hs f x hd hi tests
    have shifted := ih (typesNext d M b) (gridNext M b) p' hp' hpM' X _ refined smaller
    exact raiseShift (restore shifted) (Nat.cast_le.mpr (le_max_right _ _))

end Hoffman.Eff
