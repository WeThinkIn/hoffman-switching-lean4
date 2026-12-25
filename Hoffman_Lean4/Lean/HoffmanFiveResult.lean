import HoffmanFivePolys
import HoffmanFiveRoots
import HoffmanSwitch

namespace Hoffman.Five

private theorem decode_input : Alg.matrix input = R := by
  ext x y
  fin_cases x <;> fin_cases y <;> rfl

private theorem output : (Alg.run input (by decide)).val = [true, true, true, true, false] := by
  decide +kernel

private theorem reads : (Alg.run input (by decide)).cost = 15 := by
  decide +kernel

private theorem decode_output : Alg.signs input (by decide) = chosen := by
  funext x
  unfold Alg.signs
  rw [output]
  fin_cases x <;> rfl

/-- On the cyclically ordered five-cycle the rule gives third eigenvalue two,
whereas the optimum is the middle root of the cubic factor of pD. -/
theorem tight :
    Sym R ∧ Signed R ∧ eig R 3 = 1 ∧ Alg.matrix input = R ∧
    (Alg.run input (by decide)).val = [true, true, true, true, false] ∧
    (Alg.run input (by decide)).cost = 15 ∧ Alg.signs input (by decide) = chosen ∧
    eig (upd R chosen) 3 = 2 ∧
    ∃ ρ : ℝ, 16/15 < ρ ∧ ρ < 2 ∧ ρ^3 - 8*ρ^2 + 8 = 0 ∧ Signs optimum ∧
      eig (upd R optimum) 3 = ρ ∧ best R 3 = ρ := by
  obtain ⟨hR, hsign, hbase, ho, _, hd, hb, hall⟩ := polynomials
  obtain ⟨ρ, hlo, hhi, heq, values⟩ := spectra
  have symUpdate (s : Fin 5 → ℝ) : Sym (upd R s) := by
    intro i j
    simp only [upd, Matrix.add_apply, Matrix.vecMulVec_apply, hR i j, mul_comm (s i) (s j)]
  have hchosen := (values _ (symUpdate chosen)).2.2.1 hb
  have hopt := (values _ (symUpdate optimum)).2.2.2.2 hd
  refine ⟨hR, hsign, (values R hR).1 hbase, decode_input, output, reads, decode_output,
    hchosen, ρ, hlo, hhi, heq, ho, hopt, ?_⟩
  apply le_antisymm
  · -- The explicit sign vector gives the upper bound for the minimum.
    exact (minimum 5 R 3).2 ⟨⟨optimum, ho⟩, ((switching 5 R hR optimum ho).2 3).trans hopt⟩
  · -- Classify the rank-one update corresponding to a minimizing switch.
    obtain ⟨s, hs⟩ := (minimum 5 R 3).1
    change eig (sw R s.val) 3 = best R 3 at hs
    rw [← hs, (switching 5 R hR s.val s.property).2 3]
    obtain ⟨_, va, vb, vc, vd⟩ := values _ (symUpdate s.val)
    have hp := hall s.val s.property
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with ha | hb' | hc | hd'
    · rw [va ha]
      have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
      have h : 2 < Real.sqrt 5 := by nlinarith only [sq, Real.sqrt_nonneg 5]
      linarith only [hhi, h]
    · rw [vb hb']
      exact hhi.le
    · rw [vc hc]
      exact hhi.le
    · exact (vd hd').ge

end Hoffman.Five
