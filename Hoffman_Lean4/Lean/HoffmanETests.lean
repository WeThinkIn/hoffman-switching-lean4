import HoffmanEffectiveDefs
import HoffmanObstruction
import HoffmanCompress

/-! Explicit obstruction and compression thresholds for the switching argument. -/

namespace Hoffman.Eff
open Matrix Finset CompressAux

/-- The prescribed minority size makes the diagonal of the triangular
interaction strictly larger than the bound forced by the inertia test. -/
theorem patternBound : PatternBound := by
  intro k T hT
  let i := k + 1
  let a := (i * ((i+1)^i)^2 * i) * (T+i) * (T+2) * i
  have hcap : minorityCap k T = a + 2 := rfl
  rw [hcap]
  refine ⟨by omega, ?_⟩
  intro X _ _ R hR hr hn
  refine ObstructionAux.exclude (by exact_mod_cast hT) (by positivity) ?_ hR hr hn
  have ha : ObstructionAux.loss i * ((T : ℝ) + i) * (T + 2 : ℝ) * i = (a : ℝ) := by
    simp only [a, ObstructionAux.loss, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
  change ObstructionAux.loss i * ((T : ℝ) + i) * (T + 2 : ℝ) * i < _
  rw [ha]
  exact_mod_cast (show a < (a + 2) + (a + 2) by omega)

/-- After removing the image of a test and all its row exceptions, at least
T*N+1 columns remain. Collecting by fibers allows arbitrary repetitions. -/
theorem columnBound : ColumnBound := by
  intro k m N T _ X _ _ R s Q hR hr hs hn hQ hrows Y _ hY f V
  let S := univ.image f
  have hS : S.card ≤ N := card_image_le.trans (by simpa using hY)
  obtain ⟨U, hbU, hU⟩ := good_columns R s Q S m (T*N+1)
    ((Nat.add_le_add_left (Nat.mul_le_mul_right (m+1) hS) _).trans hQ) hrows
  have hu : 0 < (U.card : ℝ) := by exact_mod_cast (show 0 < U.card by omega)
  have hsize : (T : ℝ) * S.card ≤ U.card := by
    exact_mod_cast (Nat.mul_le_mul_left T hS).trans ((Nat.le_succ _).trans hbU)
  let W := (extendVec s U).comp ((signMap s).comp ((collect f).comp V))
  obtain ⟨u, hne, hnonneg⟩ := hn W
  refine ⟨u, hne, ?_⟩
  let v := collect f (V u)
  let z := diagonal s *ᵥ v
  have hz : ∀ x ∉ S, z x = 0 := by
    intro x hx
    rw [show z x = s x * v x from mulVec_diagonal s v x, show v x = 0 from
      collect_zero f (V u) hx, mul_zero]
  change 0 ≤ q (shift (-R) T) (extendVec s U z) at hnonneg
  have h := hnonneg.trans (energy R s z S U T hR hr hs (Nat.cast_nonneg T) hz hU hu hsize)
  rw [collect_q]
  change 0 ≤ q (swTest R s T) v
  have heq : 2 * q (swTest R s T) v = ((T : ℝ)+1)*(z ⬝ᵥ z) - q R z - (s ⬝ᵥ z)^2 :=
    sw_q R s hs T v
  linarith only [h, heq]

end Hoffman.Eff
