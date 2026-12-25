import HoffmanEffectiveDefs
import HoffmanProfiles
import HoffmanSpectral

/-! Explicit spectral bounds and a denominator-two grid for the switched test. -/

open Matrix
namespace Hoffman.Eff
namespace SwitchedAux

variable {n : ℕ} {R : Mat (Fin n)} {s : Fin n → ℝ}

private lemma entry (x y : Fin n) : sw R s x y = s x * R x y * s y + 1 := by
  simp [sw, J]

private lemma symmetric (hR : Sym R) (s : Fin n → ℝ) : Sym (sw R s) := by
  intro x y
  rw [entry, entry, hR x y]
  ring

private lemma values (hR : Signed R) (hs : Signs s) (x y : Fin n) :
    sw R s x y = 0 ∨ sw R s x y = 2 := by
  rw [entry]
  rcases hs x with hx | hx <;> rcases hR x y with hr | hr <;>
    rcases hs y with hy | hy <;> simp [hx, hr, hy, one_add_one_eq_two]

/-- The absolute row sums control the quadratic form at every order. -/
private lemma rowShift (h : Sym (sw R s)) (hR : Signed R) (hs : Signs s) :
    PSD (shift (-(sw R s)) (2 * (n : ℝ))) := by
  have rows (x : Fin n) : ∑ y, |sw R s x y| ≤ 2 * (n : ℝ) := by
    calc
      _ ≤ ∑ _y : Fin n, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro y _
        rcases values hR hs x y with e | e <;> rw [e] <;> norm_num
      _ = _ := by simp [mul_comm]
  intro v
  rw [DescentAux.q_shift, q, neg_mulVec, dotProduct_neg]
  rw [add_comm, ← sub_eq_add_neg]
  exact sub_nonneg.mpr (ProfilesAux.rowEnergy h rows v)

/-- Off the diagonal the two entries differ by one. The diagonal can also
use either sign, with numerators T+1 and T-1. -/
private lemma palette (law : GridLaw) (h : Sym (sw R s)) (hR : Signed R)
    (hs : Signs s) (T : ℕ) (hT : 1 ≤ T) : Palette 1 (grid (T+1) 2) (swTest R s T) := by
  have off (x y : Fin n) (hne : x ≠ y) :
      swTest R s T x y = -1 ∨ swTest R s T x y = 0 := by
    simp only [swTest, shift, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.neg_apply,
      one_apply_ne hne, mul_zero, add_zero]
    rcases values hR hs x y with e | e
    · right; rw [e]; ring
    · left; rw [e]; ring
  have mem := (law (T+1) 2 (by decide) (by omega)).2.1
  refine ⟨fun _ => 0, Matrix.of (fun _ _ => -1), ?_, ?_, ?_⟩
  · intro x y
    simp only [swTest, shift, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.neg_apply,
      Matrix.one_apply, h x y, eq_comm (a := x) (b := y)]
  · intro x y
    apply (mem _).mpr
    by_cases he : x = y
    · subst y
      simp only [swTest, shift, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.neg_apply, one_apply_eq]
      rcases values hR hs x x with e | e
      · refine ⟨(T : ℤ) + 1, abs_le.mpr (by omega), ?_⟩
        rw [e]; push_cast; ring
      · refine ⟨(T : ℤ) - 1, abs_le.mpr (by omega), ?_⟩
        rw [e]; push_cast; ring
    · rcases off x y he with e | e
      · exact ⟨-2, abs_le.mpr (by omega), by rw [e]; norm_num⟩
      · exact ⟨0, abs_le.mpr (by omega), by rw [e]; norm_num⟩
  · intro x y hne
    simpa [Pair] using off x y hne

/-- Multiplication by two preserves the nonnegative witness on each test map. -/
private lemma rescale {k : ℕ} {T c : ℝ} (h : NegLe (shift (swTest R s T) c) k) :
    NegLe (shift (-(sw R s)) (T + 1 + 2*c)) k := by
  have he : shift (-(sw R s)) (T + 1 + 2*c) = (2 : ℝ) • shift (swTest R s T) c := by
    ext x y
    simp only [shift, swTest, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
    ring
  rw [he]
  intro V
  obtain ⟨u, hu, hq⟩ := h V
  refine ⟨u, hu, ?_⟩
  rw [q, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (by positivity) hq

end SwitchedAux
open SwitchedAux

/-- The order bound, grid certificate and shifted bound hold for every sign choice. -/
theorem switched : Hoffman.Eff.GridLaw → Hoffman.Eff.Switched := by
  intro law k n hk R s hR hr hs
  have h := symmetric hR s
  have spec := spectral k n hk _ h
  refine ⟨(spec _).mpr (DescentAux.psd_negLe (rowShift h hr hs)), ?_⟩
  intro T hT
  refine ⟨palette law h hr hs T hT, ?_⟩
  intro c hc
  exact (spec _).mpr (rescale hc)

end Hoffman.Eff
