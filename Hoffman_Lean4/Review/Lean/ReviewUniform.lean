import ReviewConstants
import ReviewSelector
import ReviewStatement
import examples.UseTheorems

/-!
# From a single output to all indices

`oneChoice` is the short mathematical assertion. `algorithm` identifies
the actual output and cost. `explicit` gives the bound on the minimum,
whose nonpositive branch may use a different vector.
-/

set_option autoImplicit false

open Matrix Hoffman

namespace HoffmanReview
noncomputable section

/-- Eq. (18) of the preprint, expressed as a finite maximum on the
positive half-line. The integer ceiling is taken only on that half-line. -/
def majorant (i : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
    ((Finset.range (⌈t⌉₊ + 1)).sup fun j => Constants.bound (i - 1) (max 1 j) : ℕ)

/-- Equality of functions, with no bound on the size of the parameters. -/
theorem majorant_eq : majorant = Eff.majorant := by
  funext i t
  simp only [majorant, Constants.bound_eq, Eff.majorant, Eff.envelope]

/-- The explicit formula works on every real spectral sublevel set. -/
theorem explicit (i : ℕ) (hi : 0 < i) :
    Monotone (majorant i) ∧ (∀ t ≤ 0, majorant i t = 0) ∧
    ∀ n ≥ i, ∀ R : Matrix (Fin n) (Fin n) ℝ, Rᵀ = R →
      (∀ a b, R a b = -1 ∨ R a b = 1) →
      ∀ t, eig R i ≤ t → best R i ≤ majorant i t := by
  rw [majorant_eq]
  obtain ⟨mono, zero, bound⟩ := Eff.hoffman i hi
  exact ⟨mono, zero, fun n hn R h signs =>
    bound n hn R (symmetric_iff.mp h) (fun a b => (signs a b).symm)⟩

/-- Decode the output by a lookup in the returned list. The length
certificate below guarantees that every position is present. -/
def word {n : ℕ} (B : Alg.Bits n) (hn : 0 < n) : Fin n → ℝ :=
  fun x => Alg.sign ((Selector.run B hn).val[x.val]?.getD false)

theorem word_eq {n : ℕ} (B : Alg.Bits n) (hn : 0 < n) : word B hn = Alg.signs B hn := by
  unfold word
  rw [Selector.run_eq]
  rfl

/-- For indexed Boolean input, one execution produces the signs for every
index and every positive integer threshold. Repeated queries count again. -/
theorem algorithm {n : ℕ} (B : Alg.Bits n) (hn : 0 < n) (sym : (Alg.matrix B)ᵀ = Alg.matrix B) :
    let R := Alg.matrix B
    let s := word B hn
    (Selector.run B hn).val.length = n ∧
    (Selector.run B hn).cost ≤ 12 * n * (Nat.log 2 n + 1) ∧
    (∀ a, s a = -1 ∨ s a = 1) ∧
    ∀ i : ℕ, 0 < i → i ≤ n → ∀ T : ℕ, 1 ≤ T → eig R i ≤ (T : ℝ) →
      eig (R + vecMulVec s s) i ≤ (Constants.bound (i - 1) T : ℝ) := by
  dsimp only
  rw [Selector.run_eq, word_eq]
  obtain ⟨len, signs⟩ := Alg.certified.2.2.2 n B hn
  refine ⟨len, Alg.certified.2.1 n B hn, fun a => (signs a).symm, ?_⟩
  rintro (_ | k) hi hik T hT ht
  · exact (Nat.lt_irrefl 0 hi).elim
  · rw [Constants.bound_eq]
    exact Eff.effective k T hT n hik B hn (symmetric_iff.mp sym) ht

/-- Encode real entries for the mathematical statement only. The executable
`Selector.run` already takes bits and performs no real arithmetic. -/
def select (n : ℕ) (hn : 0 < n) (R : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  word (HoffmanExamples.encode R) hn

/-- The full certificate on real inputs. Only the expressions for `run`,
`word` and `bound` have changed from `HoffmanExamples.allIndices`.
The three rewrite rules account for the entire change of notation. -/
theorem allIndices (n : ℕ) (hn : 0 < n) (R : Mat (Fin n))
    (sym : Hoffman.Sym R) (signs : Signed R) :
    let B := HoffmanExamples.encode R
    let s := word B hn
    Alg.matrix B = R ∧ Signs s ∧ (Selector.run B hn).val.length = n ∧
      (Selector.run B hn).cost ≤ 12 * n * (Nat.log 2 n + 1) ∧
      ∀ i : ℕ, 0 < i → i ≤ n → ∀ t : ℝ, eig R i ≤ t →
        eig (R + vecMulVec s s) i ≤ (Constants.bound (i - 1) (max 1 ⌈t⌉₊) : ℝ) := by
  simp only [word_eq, Selector.run_eq, Constants.bound_eq]
  exact HoffmanExamples.allIndices n hn R sym signs

/-- Keep both specific witnesses while passing to real thresholds. -/
theorem select_bound (n : ℕ) (hn : 0 < n) (R : Matrix (Fin n) (Fin n) ℝ)
    (sym : Rᵀ = R) (signs : ∀ a b, R a b = -1 ∨ R a b = 1) :
    let s := select n hn R
    (∀ a, s a = -1 ∨ s a = 1) ∧
    ∀ i : ℕ, 0 < i → i ≤ n → ∀ t : ℝ, eig R i ≤ t →
      eig (R + vecMulVec s s) i ≤ (Constants.bound (i - 1) (max 1 ⌈t⌉₊) : ℝ) := by
  obtain ⟨_, output, _, _, estimate⟩ :=
    allIndices n hn R (symmetric_iff.mp sym) (fun a b => (signs a b).symm)
  exact ⟨fun a => (output a).symm, estimate⟩

/-- A short reading of the simultaneous conclusion. The existential
witnesses are supplied by `select_bound`. Use `algorithm` for the cost. -/
theorem oneChoice :
    ∃ (B : ℕ → ℕ → ℕ)
      (choose : ∀ n : ℕ, 0 < n → Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ),
    ∀ n : ℕ, ∀ hn : 0 < n, ∀ R : Matrix (Fin n) (Fin n) ℝ,
      Rᵀ = R → (∀ a b, R a b = -1 ∨ R a b = 1) →
      let s := choose n hn R
      (∀ a, s a = -1 ∨ s a = 1) ∧
      ∀ i : ℕ, 0 < i → i ≤ n → ∀ t : ℝ, eig R i ≤ t →
        eig (R + vecMulVec s s) i ≤ (B (i - 1) (max 1 ⌈t⌉₊) : ℝ) :=
  ⟨Constants.bound, select, select_bound⟩

end
end HoffmanReview
