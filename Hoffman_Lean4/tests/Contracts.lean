import ReviewRoot

/-!
Read these as requests from a downstream user. Example 1 has no project
definitions in its type. The next three recover the original quantitative
contracts by the proved equalities. Two recover the original local
decomposition theorems. The last examples check consequences
without traversing the construction.
-/

set_option autoImplicit false
open Matrix Hoffman
namespace ContractChecks

/-- The exact characteristic-root contract of the supplement. -/
example :
    ∀ i : ℕ, 0 < i → ∃ f : ℝ → ℝ, Monotone f ∧ (∀ t ≤ 0, f t = 0) ∧
    ∀ n ≥ i, ∀ R : Matrix (Fin n) (Fin n) ℝ, Rᵀ = R →
    (∀ a b, R a b = -1 ∨ R a b = 1) →
    ∃ x m : ℝ, (R.charpoly.roots.sort (· ≥ ·))[i-1]? = some x ∧
      IsLeast {v : ℝ | ∃ D : Matrix (Fin n) (Fin n) ℝ,
        (∀ a b, a ≠ b → D a b = 0) ∧ (∀ a, D a a = -1 ∨ D a a = 1) ∧
        ((D * R * D + Matrix.of (fun _ _ => (1 : ℝ))).charpoly.roots.sort
          (· ≥ ·))[i-1]? = some v} m ∧
      IsLeast {v : ℝ | ∃ s : Fin n → ℝ, (∀ a, s a = -1 ∨ s a = 1) ∧
        ((R + vecMulVec s s).charpoly.roots.sort (· ≥ ·))[i-1]? = some v} m ∧
      ∀ t : ℝ, x ≤ t → m ≤ f t :=
  HoffmanReview.hoffman

/-- Eq. (18), with exactly the original positive and nonpositive branches. -/
example : Eff.AnswersWithBound := by
  intro i hi
  obtain ⟨mono, zero, bound⟩ := HoffmanReview.explicit i hi
  rw [HoffmanReview.majorant_eq] at mono zero bound
  exact ⟨mono, zero, fun n hn R h hs =>
    bound n hn R (HoffmanReview.symmetric_iff.mpr h) (fun a b => (hs a b).symm)⟩

/-- Same bits, complete output, cost, order of quantifiers and explicit bound. -/
example (n : ℕ) (hn : 0 < n) (R : Mat (Fin n)) (hr : Hoffman.Sym R) (hs : Signed R) :
    let B := HoffmanExamples.encode R
    let s := Alg.signs B hn
    Alg.matrix B = R ∧ Signs s ∧ (Alg.run B hn).val.length = n ∧
    (Alg.run B hn).cost ≤ 12 * n * (Nat.log 2 n + 1) ∧
    ∀ i : ℕ, 0 < i → i ≤ n → ∀ t : ℝ, eig R i ≤ t →
      eig (R + vecMulVec s s) i ≤ (Eff.bound (i - 1) (max 1 ⌈t⌉₊) : ℝ) := by
  simpa only [HoffmanReview.word_eq, HoffmanReview.Selector.run_eq,
    HoffmanReview.Constants.bound_eq] using HoffmanReview.allIndices n hn R hr hs

/-- The fixed-parameter rule has the very same sample and spectral budgets. -/
example {n : ℕ} (k T : ℕ) (hT : 1 ≤ T) (B : Alg.Bits n) (hn : 0 < n)
    (hk : k < n) (hs : Hoffman.Sym (Alg.matrix B)) (ht : eig (Alg.matrix B) (k+1) ≤ (T : ℝ)) :
    let h := FixedParameters.budget k T
    let s := FixedParameters.word h (k+1) B hn
    Signs s ∧ (FixedParameters.select h (k+1) B hn).val.length = n ∧
    (FixedParameters.select h (k+1) B hn).cost ≤ n * FixedParameters.coefficient h (k+1) ∧
    eig (upd (Alg.matrix B) s) (k+1) ≤ (FixedParameters.ceiling k T : ℝ) := by
  simpa only [HoffmanReview.parameters_eq, HoffmanReview.fixedRun_eq, HoffmanReview.fixedWord_eq]
    using HoffmanReview.fixedExact k T hT B hn hk hs ht

/-- Recover the original finite-alphabet split. The caller need not
supply decidable equality or a particular choice of types. -/
example (k d : ℕ) (E : Finset ℝ) :
    ∃ (N D : ℕ) (c : ℝ), 0 ≤ c ∧
    ∀ (X : Type) [Fintype X] (G : Mat X), Palette d E G → Tests G k N →
      Decomposition.Split k D c G := by
  classical
  obtain ⟨N, D, c, hc, build⟩ := HoffmanReview.localInertia k d E
  refine ⟨N, D, c, hc, ?_⟩
  rintro X _ G ⟨τ, a, sym, entries, pairs⟩ tests
  have h := HoffmanReview.symmetric_iff.mpr sym
  have small := (HoffmanReview.principal_iff h).mp tests
  exact HoffmanReview.sparseSplit_iff.mp (build X G τ a h entries pairs small).1

/-- Recover the exact grid constants and both of the original row bounds. -/
example {X : Type} [Fintype X] {G : Mat X} (k d M p : ℕ) (hp : 1 ≤ p) (hpM : p ≤ M)
    (pal : Palette d (Eff.grid M p) G) (tests : Tests G k (Eff.levels k d M).1) :
    Decomposition.Split k (Eff.levels k d M).2 (Eff.levels k d M).2 G := by
  classical
  obtain ⟨τ, a, sym, entries, pairs⟩ := pal
  have h := HoffmanReview.symmetric_iff.mpr sym
  have build := HoffmanReview.gridInertia k d M p hp hpM τ a h
    (fun x y => ((Eff.gridFacts M p hp hpM).2.1 _).mp (entries x y)) pairs
  rw [HoffmanReview.Constants.levels_eq] at build
  have small := (HoffmanReview.principal_iff h).mp tests
  exact HoffmanReview.sparseSplit_iff.mp (build small).1

/-- All thresholds at once, without an assumption about continuity. -/
example (i : ℕ) (hi : 0 < i) :
    ∃ f : ℝ → ℝ, ∀ n ≥ i, ∀ R : Mat (Fin n), Hoffman.Sym R → Signed R →
      best R i ≤ f (eig R i) :=
  ⟨HoffmanReview.beta i, (HoffmanReview.beta_least hi).1.2.2⟩

/-- The gap test at the top index has no predecessor condition. -/
example {n : ℕ} (hn : 0 < n) (R : Matrix (Fin n) (Fin n) ℝ)
    (h : Rᵀ = R) (s : Fin n → ℝ) (t : ℝ) (ht : eig R 1 ≤ t) :
    eig (R + vecMulVec s s) 1 ≤ t ↔
      ∃ y, (t • (1 : Matrix (Fin n) (Fin n) ℝ) - R) *ᵥ y = s ∧ s ⬝ᵥ y ≤ 1 :=
  HoffmanReview.gapTest (by decide) hn h ht (Or.inl rfl) s

/-- In particular, the optimum on the five-cycle is a lower bound for
the all-orders majorant. -/
example : (1074803154045 : ℝ) / 1000000000000 < Eff.majorant 3 1 :=
  HoffmanReview.beta_three.trans_le (HoffmanReview.beta_le_majorant (by decide) 1)

end ContractChecks
