import HoffmanEffectiveDefs
import HoffmanProfiles

/-! An explicit diagonal shift from the discrepancy count at the chosen scale. -/

namespace Hoffman.Eff
open ProfilesAux

/-- Use the same scale index for the profile length and the Ramsey threshold. -/
private lemma count_le_baseD {d M e : ℕ} (j : Fin (d+1)) (he : e ≤ 2*M+1) :
    d * (e+1) ^ (profile M (cap d (scale d M j.val)) + 1) *
      ramSize (scale d M (j.val+1)) ≤ baseD d M := by
  calc
    _ ≤ badCount d M j.val := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.succ_le_succ he) _))
    _ ≤ baseD d M := Finset.le_sup (f := badCount d M) (Finset.mem_range.mpr j.isLt)

/-- Short PSD tests at the explicit order suffice for the prescribed shift. -/
theorem base : GridLaw → Anchors → Fitting → TwoColors → Base := by
  intro gridLaw anchors fitting colors d M p hp hpM X _ _ G palette short
  obtain ⟨hcard, _, bound⟩ := gridLaw M p hp hpM
  obtain ⟨τ, a, g⟩ := palette
  obtain ⟨j, Z, fZ, σ, U, H, A, hk, hA, C, hH, anch⟩ :=
    anchors d M p hp hpM X τ a G g short
  obtain ⟨P, F⟩ := fitting M (cap d (scale d M j.val)) (X ⊕ Z) H _ A C.sym
    (fun y => (le_abs_self _).trans (bound _ (C.entries y y))) hA hH anch
  rw [baseC, Nat.cast_mul, Nat.cast_add]
  refine shiftPSD (Q := P.submatrix Sum.inl Sum.inl) g.1
    (fun x y => F.sym (.inl x) (.inl y)) (origPSD F.psd) ?_
  intro x
  apply rowBound (fun u v => bound _ (g.2.1 u v)) (fun u v => F.bound (.inl u) (.inl v)) x
  exact (sparse g C hk F (fun S r => colors (scale d M (j.val+1)) X G S r g.1) x).trans
    (count_le_baseD j hcard)

end Hoffman.Eff
