import HoffmanEffectiveDefs
import HoffmanAnchor

/-! Quantitative scale selection for the rounded extension. -/

namespace Hoffman.Eff
open AnchorAux

/-- The right endpoint pays for both extension steps and for replacing
up to B + 1 symbols by distinct original vertices. -/
private lemma scale_bounds (d M j : ℕ) :
    let B := scale d M j
    let h := scale d M (j+1)
    cloudSize M ≤ h ∧ roundSize M (exceptions M) (order d M B) ≤ h ∧
      exceptions M < h ∧ B + 1 + (B + 1) * exceptions M < h := by
  dsimp only
  rw [scale]
  unfold grow
  omega

/-- Choose an interval avoiding all type maxima and use its two test budgets
from the fixed supremum to construct a cloud with bounded anchors. -/
theorem anchors : Hoffman.Eff.Clouds → Hoffman.Eff.Rounding → Hoffman.Eff.Anchors := by
  intro clouds rounding d M p hp hpM X _ τ a G typed test
  have hs : StrictMono (scale d M) := by
    apply strictMono_nat_of_lt_succ
    intro j
    exact lt_of_le_of_lt ((Nat.le_succ _).trans (Nat.le_add_right _ _))
      (scale_bounds d M j).2.2.2
  obtain ⟨j, split⟩ := splitScale (scale d M) hs G τ a
  let B := scale d M j.val
  let h := scale d M (j.val+1)
  obtain ⟨hc, hr, hk, hbig⟩ := scale_bounds d M j.val
  have hn : max (h+1) (order d M B * (h+1)) ≤ baseN d M :=
    Finset.le_sup (f := need d M) (Finset.mem_range.mpr j.isLt)
  obtain ⟨Z, instZ, σ, U, H, C⟩ := clouds M p h hp hpM hc X d τ a G typed
    (restrictOrder test ((le_max_left _ _).trans hn))
  have hpsd := rounding M p (exceptions M) (order d M B) h hp hpM hr
    X Z d τ a G σ U H C (restrictOrder test ((le_max_right _ _).trans hn))
  obtain ⟨A, hcard, hanch⟩ := assemble C typed.1
    (restrictOrder hpsd (le_max_left _ _)) split hbig
  exact ⟨j, Z, instZ, σ, U, H, A, hk, hcard, C,
    restrictOrder hpsd (le_max_right _ _), hanch⟩

end Hoffman.Eff
