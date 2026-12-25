import HoffmanProgram
import HoffmanSelector
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic

/-!
Interfaces for the executable selector and the five-cycle illustration.
All analytic assertions concern the original, one-based ordered eigenvalues.
-/
noncomputable section

namespace Hoffman.Alg
variable {n : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def matrix (B : Bits n) : Mat (Fin n) := Matrix.of fun i j => sign (B i j)

def signs (B : Bits n) (hn : 0 < n) : Fin n → ℝ :=
  fun x => sign ((run B hn).val[x.val]?.getD false)

def RecordLaw : Prop :=
  ∀ n : ℕ, 0 < n → ∀ B : Bits n, Sym (matrix B) →
    (start B).val.Nodup ∧ (Nat.log 2 n + 1 ≤ 2 * (start B).val.length) ∧
    ((start B).val.length ≤ Nat.log 2 n + 1) ∧
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ Hom (matrix B) (start B).val.toFinset c

def CutLaw : Prop :=
  ∀ (n : ℕ) (B : Bits n) (hn : 0 < n) (U : Rows n), U.Nodup →
    (cut B hn U).val.Nodup ∧ (cut B hn U).val.toFinset ⊆ U.toFinset ∧
    (cut B hn U).val.length = (U.length + 1) / 2 ∧
    ∃ i : Fin n,
      (∀ x, SelectorAux.minority (matrix B) U.toFinset x ≤
        SelectorAux.minority (matrix B) U.toFinset i) ∧
      ∃ c : ℝ, ∀ y ∈ (cut B hn U).val, matrix B i y = c

def VoteLaw : Prop :=
  ∀ (n : ℕ) (B : Bits n) (hn : 0 < n),
    (run B hn).val.length = n ∧ ((finish B hn).val.Nodup →
      ∀ x, signs B hn x = SelectorAux.vote (matrix B) (finish B hn).val.toFinset x)

/-- The induction conclusion is stated on the actual retained list. -/
def ProgramLaw : Prop :=
  ∀ k m l : ℕ, 2 ≤ m → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (B : Bits n) (hn : 0 < n),
    Sym (matrix B) → ¬ Pattern (matrix B) k m →
    l ≤ (finish B hn).val.toFinset.card ∧
      ∀ x, Few (finish B hn).val.toFinset m (fun y => matrix B x y = signs B hn x)

def CostLaw : Prop :=
  ∀ (n : ℕ) (B : Bits n) (hn : 0 < n),
    (run B hn).cost ≤ 12 * n * (Nat.log 2 n + 1)

def ProgramBound : Prop :=
  ∀ (i : ℕ), 0 < i → ∀ t : ℝ, ∃ C : ℝ, ∀ n ≥ i, ∀ (B : Bits n) (hn : 0 < n),
    Sym (matrix B) → eig (matrix B) i ≤ t →
      eig (upd (matrix B) (signs B hn)) i ≤ C

end Hoffman.Alg

namespace Hoffman.Five

/-- J − 2A(C₅), in cyclic order. -/
def R : Mat (Fin 5) :=
  !![1, -1, 1, 1, -1; -1, 1, -1, 1, 1; 1, -1, 1, -1, 1;
     1, 1, -1, 1, -1; -1, 1, 1, -1, 1]

def optimum : Fin 5 → ℝ := ![1, -1, 1, -1, 1]
def chosen : Fin 5 → ℝ := ![1, 1, 1, 1, -1]
def input : Alg.Bits 5 := Alg.fiveCycle

open Polynomial

def q₀ : ℝ[X] := X^2 - 2*X - 4
def p₀ : ℝ[X] := (X - 1)*q₀^2
def pA : ℝ[X] := (X - 6)*q₀^2
def pB : ℝ[X] := (X - 2)*(X^2 - 6*X - 4)*q₀
def pC : ℝ[X] := (X - 2)*(X^2 - 6*X + 4)*q₀
def pD : ℝ[X] := (X^3 - 8*X^2 + 8)*q₀

def FivePolys : Prop :=
  Sym R ∧ Signed R ∧ R.charpoly = p₀ ∧ Signs optimum ∧ Signs chosen ∧
  (upd R optimum).charpoly = pD ∧ (upd R chosen).charpoly = pB ∧
  ∀ s, Signs s → (upd R s).charpoly ∈ ({pA, pB, pC, pD} : Set ℝ[X])

def FiveSpectra : Prop :=
  ∃ ρ : ℝ, 16/15 < ρ ∧ ρ < 2 ∧ ρ^3 - 8*ρ^2 + 8 = 0 ∧
    ∀ A : Mat (Fin 5), Sym A →
      (A.charpoly = p₀ → eig A 3 = 1) ∧
      (A.charpoly = pA → eig A 3 = 1 + Real.sqrt 5) ∧
      (A.charpoly = pB → eig A 3 = 2) ∧
      (A.charpoly = pC → eig A 3 = 2) ∧
      (A.charpoly = pD → eig A 3 = ρ)

end Hoffman.Five

