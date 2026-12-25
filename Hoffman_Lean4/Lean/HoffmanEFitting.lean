import HoffmanEffectiveDefs
import HoffmanFrame
import HoffmanProject

/-! Explicit local test and profile bounds for reconstruction from anchor differences. -/
namespace Hoffman.Eff
open Matrix
open scoped Classical

/-- Five positions suffice for alignment. A test on a row and the endpoints of
M + 1 directions bounds the number of active directions at that row. -/
private theorem boundedFrame {Y : Type} [Fintype Y] {H : Mat Y} {L A : Finset Y}
    {M b : ℕ} (hs : Sym H) (hd : ∀ y, H y y ≤ M) (ht : ShortPSD H b)
    (h₅ : 5 ≤ b) (hM : 2*M + 3 ≤ b) (ha : Anchored H L A) :
    ∃ D, Frame H L A D M := by
  obtain ⟨D, hD, meet⟩ := FrameAux.maximal hs L A
  refine ⟨D, ha.1, ?_, ?_, hD.orth, FrameAux.incidence hs hd ht hM hD, ?_⟩
  · exact fun e he => ⟨(hD.good e he).1, (hD.good e he).2.1⟩
  · exact fun e he => (hD.good e he).2.2.1
  · intro z hz
    obtain ⟨p, hp, hlen, htri⟩ := ha.2 z hz
    refine ⟨p, hp, ?_⟩
    rcases hlen with hz0 | hz1
    · exact Or.inl fun y => sub_eq_zero.mp (FrameAux.zeroColumn hs ht h₅ (z,p) hz0 y)
    · obtain ⟨e, he, hne⟩ := meet (z,p) ⟨hz, hp, hz1, htri⟩
      obtain ⟨c, hc, heq⟩ := FrameAux.align hs ht h₅ (z,p) e hz1
        (hD.good e he).2.2.1 htri hne
      exact Or.inr ⟨e, he, c, hc, fun y => sub_eq_iff_eq_add'.mp (heq y)⟩

/-- Reconstruct the distinguished columns at the prescribed test order. The
residual anchor block may be singular, since ProjectAux.core solves the
column equations by the annihilator criterion. -/
theorem fitting : Fitting := by
  intro M a Y _ H L A hs hd ha ht anchored
  have hf : max 5 (2*M + 3) ≤ fitSize M a := le_max_left _ _
  obtain ⟨D, frame⟩ := boundedFrame hs hd ht ((le_max_left _ _).trans hf)
    ((le_max_right _ _).trans hf) anchored
  have hp : ShortPSD H (a+1 + 2*((a+1)*M)) := by
    intro I _ hi f
    exact ht I (hi.trans (le_max_right _ _)) f
  have hr := ProjectAux.residual_short hs frame (a+1) hp
  obtain ⟨Q, hsym, hpsd, hdiag, hexact, hrow⟩ :=
    ProjectAux.core (ProjectAux.residual_sym hs D) hr (I := ↥A) (by simpa using ha) Subtype.val
  let P := Q + ProjectAux.coords H D
  have ps : Sym P := fun x y => congrArg₂ (· + ·) (hsym x y) (ProjectAux.coords_sym H D x y)
  have pp : PSD P := by
    intro v
    unfold P q
    rw [add_mulVec, dotProduct_add]
    exact add_nonneg (hpsd v) (ProjectAux.coords_psd H D v)
  have pd (x : Y) : P x x ≤ (M : ℝ) :=
    (le_sub_iff_add_le.mp (hdiag x)).trans (hd x)
  refine ⟨P, ps, pp, ProjectAux.entries_bound ps pp pd, ?_, ?_⟩
  · intro z hz y
    obtain ⟨p, hpA, he⟩ := ProjectAux.residual_anchor hs frame hz
    change Q z y + ProjectAux.coords H D z y = _
    rw [hexact z ⟨p, hpA⟩ he y, Matrix.sub_apply, sub_add_cancel]
  · intro x
    obtain ⟨B, hB, hcard, hdet⟩ := ProjectAux.profiles frame ha x
    refine ⟨B, hB, hcard, ?_⟩
    intro y w hw
    obtain ⟨he, hres⟩ := hdet y w hw
    exact congrArg₂ (· + ·) (hrow x y w (fun p => hres p p.property))
      (he x (Finset.mem_insert_self _ _))

end Hoffman.Eff
