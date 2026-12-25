import HoffmanEffectiveDefs
import HoffmanCertified

namespace Hoffman.Eff

/-- Compare the two estimates before substituting the recursive sizes. -/
private theorem combineEstimates (x : ℝ) (n n₀ T c : ℕ)
    (hsmall : x ≤ 2 * (n : ℝ))
    (hlarge : n₀ ≤ n → x ≤ (T : ℝ) + 1 + 2 * c) :
    x ≤ (max (2 * n₀) (T + 1 + 2 * c) : ℕ) := by
  rw [Nat.cast_max, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  rcases lt_or_ge n n₀ with h | h
  · exact le_max_of_le_left (hsmall.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr h.le) (by positivity)))
  · exact le_max_of_le_right (hlarge h)

/-- The cutoff and the one-type test sizes depend only on the index and the
integer ceiling. Both estimates apply to the signs produced by the same run. -/
theorem programStep : Local → PatternBound → ColumnBound → Retained → Switched → Effective := by
  intro globalize patterns compress retain switched k T hT n hk B hn hsym heig
  have hR : Signed (Alg.matrix B) := by
    intro x y
    change Alg.sign (B x y) = 1 ∨ Alg.sign (B x y) = -1
    cases B x y <;> simp [Alg.sign]
  have hs := (Alg.certified.2.2.2 n B hn).2
  rw [← (switching n (Alg.matrix B) hsym (Alg.signs B hn) hs).2 (k+1)]
  let r := levels k 1 (T+1)
  let m := minorityCap k T
  let l := columns T r.1 m
  obtain ⟨small, test⟩ := switched k n hk (Alg.matrix B) (Alg.signs B hn) hsym hR hs
  refine combineEstimates _ n (cutoff k l) T r.2 small ?_
  intro hlarge
  have neg := (spectral k n hk (Alg.matrix B) hsym T).mp heig
  obtain ⟨hm, exclude⟩ := patterns k T hT
  obtain ⟨size, few⟩ := retain k m l hm n hlarge B hn hsym (exclude _ _ hsym hR neg)
  have tests := compress k m r.1 T hT _ (Alg.matrix B) (Alg.signs B hn)
    (Alg.finish B hn).val.toFinset hsym hR hs neg size few
  obtain ⟨palette, rescale⟩ := test T hT
  exact rescale r.2 (globalize k 1 (T+1) 2 (by decide) (Nat.succ_le_succ hT)
    _ _ palette tests)

end Hoffman.Eff
