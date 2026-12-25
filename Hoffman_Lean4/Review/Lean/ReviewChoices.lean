import HoffmanSelector
import examples.FixedParameters
import examples.Simultaneous
import ReviewUniform

/-!
# Three choices with different quantifiers

The qualitative proof keeps whole majority classes. The parameter-free
list algorithm truncates them. A separate fixed-parameter program can use
a linear number of queries, with a constant depending on the parameters.
The last theorem shows why all-index bounds cannot be all-index optima.
-/

set_option autoImplicit false

open Hoffman Matrix
namespace HoffmanReview

section Qualitative
variable {X : Type} [Fintype X] [Nonempty X] (R : Matrix X X ℝ)

/-- The choice-based proof takes all indices in the majority class. -/
noncomputable def keepMajority (U : Finset X) : Finset X :=
  let x := SelectorAux.pick R U
  SelectorAux.fiber R U x (SelectorAux.vote R U x)

/-- One finite iterate explains the set recursion in the existence proof.
It makes no assertion about the execution time of this choice-based step. -/
theorem keepMajority_eq (Q : Finset X) (j : ℕ) :
    (keepMajority R)^[j] Q = SelectorAux.rounds R Q j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, SelectorAux.rounds]
    rfl

/-- Each step retains at least half the remaining set. -/
theorem retained_size (signs : Signed R) (Q : Finset X) (j : ℕ) :
    Q.card ≤ 2^j * ((keepMajority R)^[j] Q).card := by
  rw [keepMajority_eq]
  exact SelectorAux.size_bound R signs Q j

end Qualitative

/-- The fixed-parameter variant receives the sample length `h` and cut
count `i` from outside. Small inputs need no queries. -/
def fixedRun {n : ℕ} (h i : ℕ) (B : Alg.Bits n) (hn : 0 < n) : Alg.Counted (List Bool) :=
  if 2 * h ≤ Nat.log 2 n then
    let r := Selector.record B (2 * h) (List.finRange n)
    let q := (Alg.larger r.val).take h
    let z := Selector.rounds B hn q i
    let rows := (List.finRange n).map fun x => Alg.scan B x z.val
    ⟨rows.map (fun row => Alg.vote row.val), r.cost + z.cost + (rows.map Alg.Counted.cost).sum⟩
  else ⟨List.replicate n true, 0⟩

/-- This comparison includes the branch that returns all positive signs. -/
theorem fixedRun_eq {n : ℕ} (h i : ℕ) (B : Alg.Bits n) (hn : 0 < n) :
    fixedRun h i B hn = FixedParameters.select h i B hn := by
  simp only [fixedRun, Selector.record_eq, Selector.rounds_eq]
  rfl

/-- Real interpretation of the bits in the fixed-parameter output. -/
noncomputable def fixedWord {n : ℕ} (h i : ℕ) (B : Alg.Bits n) (hn : 0 < n) : Fin n → ℝ :=
  fun x => Alg.sign ((fixedRun h i B hn).val[x.val]?.getD false)

theorem fixedWord_eq {n : ℕ} (h i : ℕ) (B : Alg.Bits n) (hn : 0 < n) :
    fixedWord h i B hn = FixedParameters.word h i B hn := by
  unfold fixedWord
  rw [fixedRun_eq]
  rfl

/-- The parameters in the original linear estimate with the finite path
in place of the descent recursion. The pair is (sample size, spectral cap). -/
def parameters (k T : ℕ) : ℕ × ℕ :=
  let r := Constants.levels k 1 (T + 1)
  let ℓ := Eff.columns T r.1 (Eff.minorityCap k T)
  let h := FixedParameters.sampleSize (k + 1) ℓ
  (h, max (2 * 2^(2 * h)) (T + 1 + 2 * r.2))

theorem parameters_eq (k T : ℕ) :
    parameters k T = (FixedParameters.budget k T, FixedParameters.ceiling k T) := by
  simp only [parameters, Constants.levels_eq]
  rfl

/-- Corollary 8 with all numerical constants retained. The spectral budget
is attached to the inequality, never to the calculation of a vote. -/
theorem fixedExact {n : ℕ} (k T : ℕ) (hT : 1 ≤ T) (B : Alg.Bits n) (hn : 0 < n)
    (hk : k < n) (hs : Hoffman.Sym (Alg.matrix B)) (ht : eig (Alg.matrix B) (k + 1) ≤ (T : ℝ)) :
    let h := (parameters k T).1
    let s := fixedWord h (k + 1) B hn
    Signs s ∧ (fixedRun h (k + 1) B hn).val.length = n ∧
      (fixedRun h (k + 1) B hn).cost ≤ n * FixedParameters.coefficient h (k + 1) ∧
      eig (upd (Alg.matrix B) s) (k + 1) ≤ ((parameters k T).2 : ℝ) := by
  simp only [parameters_eq, fixedWord_eq, fixedRun_eq]
  exact FixedParameters.linearSelector k T hT B hn hk hs ht

/-- Corollary 8. For fixed `k = i - 1` and `T` choose the sample length,
the query coefficient and the spectral cap *before* the order of the
input. The output and charge refer to the very same run of `fixedRun`. -/
theorem linearCost (k T : ℕ) (hT : 1 ≤ T) :
    ∃ h C L : ℕ, ∀ n : ℕ, ∀ hn : 0 < n, ∀ B : Alg.Bits n,
      k < n → (Alg.matrix B)ᵀ = Alg.matrix B → eig (Alg.matrix B) (k + 1) ≤ (T : ℝ) →
      let out := fixedRun h (k + 1) B hn
      let s := fixedWord h (k + 1) B hn
      Signs s ∧ out.val.length = n ∧ out.cost ≤ n * C ∧
        eig (Alg.matrix B + vecMulVec s s) (k + 1) ≤ (L : ℝ) := by
  let h := (parameters k T).1
  refine ⟨h, FixedParameters.coefficient h (k + 1), (parameters k T).2, ?_⟩
  intro n hn B hk sym ht
  exact fixedExact k T hT B hn hk (symmetric_iff.mp sym) ht

/-- Proposition 15 as a strict gap. Every word misses at least one minimum,
including the particular word computed by the parameter-free selector. -/
theorem missesSomeRank {n : ℕ} (hn : 2 ≤ n) (R : Matrix (Fin n) (Fin n) ℝ)
    (sym : Rᵀ = R) (signs : ∀ a b, R a b = -1 ∨ R a b = 1)
    (s : Fin n → ℝ) (hs : ∀ a, s a = -1 ∨ s a = 1) :
    ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ best R i < eig (R + vecMulVec s s) i := by
  have hr := symmetric_iff.mp sym
  have hv : Signs s := fun a => (hs a).symm
  by_contra! all
  apply Simultaneous.noCommon hn hr (fun a b => (signs a b).symm)
  refine ⟨s, hv, ?_⟩
  intro i hi hin
  apply le_antisymm (all i hi hin)
  change best R i ≤ eig (upd R s) i
  rw [← (switching n R hr s hv).2 i]
  exact (minimum n R i).2 ⟨⟨s, hv⟩, rfl⟩

end HoffmanReview
