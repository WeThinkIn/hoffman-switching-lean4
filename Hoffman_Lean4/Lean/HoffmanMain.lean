import HoffmanAnchor
import HoffmanBound
import HoffmanCloud
import HoffmanCompress
import HoffmanDescent
import HoffmanFrame
import HoffmanObstruction
import HoffmanProfiles
import HoffmanProject
import HoffmanRamsey
import HoffmanRound
import HoffmanSelector
import HoffmanSpectral
import HoffmanSwitch
import HoffmanZero

/-! Hoffman's switching problem, ICM 1974, item (6). -/

namespace Hoffman

/-- Choose a single test order before seeing the array. The frame and the
projection then use restrictions of the very same local positivity hypothesis. -/
private theorem fitFromAnchors : FitLaw := by
  intro M a
  obtain ⟨b₁, makeFrame⟩ := frame M
  obtain ⟨b₂, K, fit⟩ := project M a
  refine ⟨max b₁ b₂, K, ?_⟩
  intro Y _ H L A hsym hdiag hcard htests hanchors
  have restrict (b : ℕ) (hb : b ≤ max b₁ b₂) : ShortPSD H b := by
    intro X _ hX f
    exact htests X (hX.trans hb) f
  obtain ⟨D, hD⟩ := makeFrame Y H L A hsym hdiag (restrict b₁ (le_max_left _ _)) hanchors
  exact fit Y H L A D hsym hdiag hcard (restrict b₂ (le_max_right _ _)) hD

/-- A uniform scalar shift globalizes the local negative index bound for each palette. -/
theorem localTheorem : ∀ k : ℕ, Hoffman.LocalLaw k :=
  descent (profiles ramsey (anchors cloud rounding) fitFromAnchors)

/-- The choice of signs precedes both the index and the sublevel threshold. -/
theorem uniform : Hoffman.UniformLaw :=
  uniformStep spectral obstruction (selector ramsey) compress localTheorem

/-- The optimal switched value admits a monotone bound vanishing on nonpositive inputs. -/
theorem refinement : Hoffman.SharpAnswers :=
  monotoneStep uniform minimum switching (zeroColumn spectral)

/-- Hoffman's inequality for arbitrary diagonal signs and every positive index. -/
theorem hoffman : ∀ i : ℕ, 0 < i → ∃ f : ℝ → ℝ, ∀ n ≥ i,
    ∀ R : Matrix (Fin n) (Fin n) ℝ, Hoffman.Sym R → Hoffman.Signed R →
      Hoffman.best R i ≤ f (Hoffman.eig R i) := by
  intro i hi
  obtain ⟨f, _, _, bound⟩ := refinement i hi
  exact ⟨f, bound⟩

/-- Transport an attaining switch to a sign vector for the actual rank-one update. -/
theorem rankOne : ∀ i : ℕ, 0 < i → ∃ f : ℝ → ℝ, ∀ n ≥ i,
    ∀ R : Matrix (Fin n) (Fin n) ℝ, Hoffman.Sym R → Hoffman.Signed R →
      ∃ s : Fin n → ℝ, Hoffman.Signs s ∧
        Hoffman.eig (R + Matrix.vecMulVec s s) i ≤ f (Hoffman.eig R i) := by
  intro i hi
  obtain ⟨f, bound⟩ := hoffman i hi
  refine ⟨f, ?_⟩
  intro n hn R hsym hsigned
  obtain ⟨s, hs⟩ := (minimum n R i).1
  refine ⟨s.val, s.property, ?_⟩
  calc
    eig (upd R s.val) i = eig (sw R s.val) i := (switching n R hsym s.val s.property).2 i |>.symm
    _ = best R i := hs
    _ ≤ f (eig R i) := bound n hn R hsym hsigned

end Hoffman
