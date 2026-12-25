import HoffmanRecord
import HoffmanCut
import HoffmanCost
import HoffmanRetention
import HoffmanProgramBound

namespace Hoffman.Alg

/-- The same run supplies the votes, the query count and the rank-one bound. -/
theorem certified : ProgramLaw ∧ CostLaw ∧ ProgramBound ∧
    ∀ (n : ℕ) (B : Bits n) (hn : 0 < n),
      (run B hn).val.length = n ∧ Signs (signs B hn) := by
  have law : ProgramLaw := retained homogeneous cutCorrect voteCorrect
  refine ⟨law, reads, fromRetention law, ?_⟩
  intro n B hn
  refine ⟨(voteCorrect n B hn).1, ?_⟩
  intro x
  change sign ((run B hn).val[x.val]?.getD false) = 1 ∨
    sign ((run B hn).val[x.val]?.getD false) = -1
  cases (run B hn).val[x.val]?.getD false <;> simp [sign]

/-- Encoding depends only on the input matrix. The bound is chosen before its order. -/
theorem realUniform : ∀ (i : ℕ) (hi : 0 < i), ∀ t : ℝ, ∃ C : ℝ,
    ∀ (n : ℕ) (hn : i ≤ n), ∀ R : Mat (Fin n), Sym R → Signed R → eig R i ≤ t →
      ∃ B : Bits n, matrix B = R ∧
        (run B (hi.trans_le hn)).cost ≤ 12 * n * (Nat.log 2 n + 1) ∧
        eig (sw R (signs B (hi.trans_le hn))) i ≤ C := by
  classical
  intro i hi t
  obtain ⟨_, cost, bound, output⟩ := certified
  obtain ⟨C, hC⟩ := bound i hi t
  refine ⟨C, ?_⟩
  intro n hn R hsym hsigned ht
  let B : Bits n := fun x y => decide (R x y = 1)
  have decode : matrix B = R := by
    ext x y
    by_cases h : R x y = 1
    · simp [matrix, B, sign, h]
    · simpa only [matrix, Matrix.of_apply, B, sign, decide_eq_true_eq, if_neg h] using
        ((hsigned x y).resolve_left h).symm
  have pos : 0 < n := hi.trans_le hn
  refine ⟨B, decode, cost n B pos, ?_⟩
  rw [(switching n R hsym (signs B pos) (output n B pos).2).2 i]
  have result := hC n hn B pos (decode.symm ▸ hsym) (by rw [decode]; exact ht)
  rw [decode] at result
  exact result

end Hoffman.Alg
