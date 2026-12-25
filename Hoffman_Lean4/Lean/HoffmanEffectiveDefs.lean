import HoffmanNatBound
import HoffmanCompanionDefs
import HoffmanDescent
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring

/-!
Quantitative interfaces for the switching proof. The only noncomputable
mathematical objects below are used in specifications, in the interpretation
of a real threshold, or in analytic statements. The integer formulas are in
HoffmanNatBound, the executable selector in HoffmanProgram.
-/
noncomputable section
namespace Hoffman.Eff
open Matrix
open scoped Classical

/-- A grid with a single denominator p and numerator budget M. -/
def grid (M p : ℕ) : Finset ℝ :=
  (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun z : ℤ => (z : ℝ) / (p : ℝ))

def GridLaw : Prop :=
  ∀ M p : ℕ, 1 ≤ p → p ≤ M →
    (grid M p).card ≤ 2*M+1 ∧
    (∀ x : ℝ, x ∈ grid M p ↔ ∃ z : ℤ, |z| ≤ (M : ℤ) ∧ (p : ℝ) * x = (z : ℝ)) ∧
    (∀ x ∈ grid M p, |x| ≤ (M : ℝ))

/-- First an integer matrix, before division by a common denominator. -/
def WitnessLaw : Prop :=
  ∀ b M : ℕ, ∀ (X : Type) [Fintype X], Fintype.card X ≤ b →
  ∀ A : Matrix X X ℤ, (∀ i j, A i j = A j i) → (∀ i j, |A i j| ≤ (M : ℤ)) →
  ¬ PSD (A.map (Int.castRingHom ℝ)) →
    ∃ v : X → ℤ, (∀ i, |v i| ≤ (width b M : ℤ)) ∧
      q (A.map (Int.castRingHom ℝ)) (fun i => (v i : ℝ)) < 0

def GapLaw : Prop :=
  ∀ b M p : ℕ, 1 ≤ p → p ≤ M →
  ∀ (X : Type) [Fintype X], Fintype.card X ≤ b →
  ∀ A : Mat X, Sym A → (∀ i j, A i j ∈ grid M p) → ¬ PSD A →
    ∃ v : X → ℤ, (∀ i, |v i| ≤ (width b M : ℤ)) ∧
      (p : ℝ) * q A (fun i => (v i : ℝ)) ≤ -1

def StableLaw : Prop :=
  ∀ M p K b h : ℕ, 1 ≤ p → p ≤ M → roundSize M K b ≤ h →
  ∀ (X : Type) [Fintype X], Fintype.card X ≤ b →
  ∀ A B : Mat X, Sym A → (∀ i j, A i j ∈ grid M p) → PSD B →
  (∀ i j, |B i j - A i j| ≤ (4:ℝ) * K * M / h) → PSD A

def Clouds : Prop :=
  ∀ M p h : ℕ, 1 ≤ p → p ≤ M → cloudSize M ≤ h →
  ∀ (X : Type) [Fintype X] (d : ℕ) (τ : X → Fin d) (a : Mat (Fin d)) (G : Mat X),
    Typed (grid M p) τ a G → ShortPSD G (h+1) →
    ∃ (Z : Type) (_ : Fintype Z) (σ : Z → Fin d) (U : Z → Finset X)
      (H : Mat (X ⊕ Z)), Cloud (grid M p) τ a G h (exceptions M) σ U H

def Rounding : Prop :=
  ∀ M p K b h : ℕ, 1 ≤ p → p ≤ M → roundSize M K b ≤ h →
  ∀ (X Z : Type) [Fintype X] [Fintype Z] (d : ℕ) (τ : X → Fin d)
    (a : Mat (Fin d)) (G : Mat X) (σ : Z → Fin d) (U : Z → Finset X)
    (H : Mat (X ⊕ Z)), Cloud (grid M p) τ a G h K σ U H →
    ShortPSD G (b*(h+1)) → ShortPSD H b

def Anchors : Prop :=
  ∀ d M p : ℕ, 1 ≤ p → p ≤ M →
    ∀ (X : Type) [Fintype X] (τ : X → Fin d) (a : Mat (Fin d)) (G : Mat X),
    Typed (grid M p) τ a G → ShortPSD G (baseN d M) →
    ∃ (j : Fin (d+1)) (Z : Type) (_ : Fintype Z) (σ : Z → Fin d)
      (U : Z → Finset X) (H : Mat (X ⊕ Z)) (A : Finset (X ⊕ Z)),
      exceptions M < scale d M (j.val+1) ∧ A.card ≤ cap d (scale d M j.val) ∧
      Cloud (grid M p) τ a G (scale d M (j.val+1)) (exceptions M) σ U H ∧
      ShortPSD H (fitSize M (cap d (scale d M j.val))) ∧
      Anchored H (Finset.univ.image (Sum.inr : Z → X ⊕ Z)) A

def Fitting : Prop :=
  ∀ M a : ℕ, ∀ (Y : Type) [Fintype Y] (H : Mat Y) (L A : Finset Y),
    Sym H → (∀ y, H y y ≤ M) → A.card ≤ a → ShortPSD H (fitSize M a) →
    Anchored H L A → ∃ P, Fit H L P M (profile M a)

def TwoColors : Prop :=
  ∀ h : ℕ, ∀ (X : Type) (G : Mat X) (U : Finset X) (r : ℝ),
    Sym G → ramSize h ≤ U.card →
    (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Pair r (G x y)) →
    ∃ V : Finset X, V ⊆ U ∧ V.card = h ∧ ∃ c : ℝ, Hom G V c

def Base : Prop :=
  ∀ d M p : ℕ, 1 ≤ p → p ≤ M →
  ∀ (X : Type) [Fintype X] [DecidableEq X] (G : Mat X),
    Palette d (grid M p) G → ShortPSD G (baseN d M) → PSD (shift G (baseC d M))

/-- The scalar Schur step retains a common bounded denominator for all entries. -/
def NewGrid : Prop :=
  ∀ b M p : ℕ, 1 ≤ p → p ≤ M →
  ∀ (X I : Type) [Fintype I], Fintype.card I ≤ b →
  ∀ (G : Mat X) (f : I → X) (v : I → ℤ), (∀ i j, G i j ∈ grid M p) →
  (∀ i, |v i| ≤ (width b M : ℤ)) →
  let x := fun i => (v i : ℝ)
  let δ := q (G.submatrix f f) x
  δ < 0 → ∃ p' : ℕ, 1 ≤ p' ∧ p' ≤ gridNext M b ∧
    ∀ i j, DescentAux.reduce G ((G.submatrix id f) *ᵥ x) δ i j ∈ grid (gridNext M b) p'

def NewTypes : Prop :=
  ∀ d M p b : ℕ, 1 ≤ p → p ≤ M →
  ∀ (X I : Type) [Fintype I], Fintype.card I ≤ b →
  ∀ (G : Mat X) (f : I → X) (v : I → ℝ) (δ : ℝ) (E : Finset ℝ),
  Palette d (grid M p) G →
  (∀ i j, DescentAux.reduce G ((G.submatrix id f) *ᵥ v) δ i j ∈ E) →
  Palette (typesNext d M b) E (DescentAux.reduce G ((G.submatrix id f) *ᵥ v) δ)

def Local : Prop :=
  ∀ k d M p : ℕ, 1 ≤ p → p ≤ M →
  ∀ (X : Type) [Fintype X] [DecidableEq X] (G : Mat X),
    Palette d (grid M p) G → Tests G k (levels k d M).1 →
    NegLe (shift G (levels k d M).2) k

def PatternBound : Prop :=
  ∀ k T : ℕ, 1 ≤ T → 2 ≤ minorityCap k T ∧
  ∀ (X : Type) [Fintype X] [DecidableEq X] (R : Mat X), Sym R → Signed R →
    NegLe (shift (-R) T) k → ¬ Pattern R k (minorityCap k T)

def ColumnBound : Prop :=
  ∀ k m N T : ℕ, 1 ≤ T → ∀ (X : Type) [Fintype X] [DecidableEq X]
    (R : Mat X) (s : X → ℝ) (Q : Finset X),
    Sym R → Signed R → Signs s → NegLe (shift (-R) T) k → columns T N m ≤ Q.card →
    (∀ x, Few Q m (fun y => R x y = s x)) → Tests (swTest R s T) k N

def Retained : Prop :=
  ∀ k m l : ℕ, 2 ≤ m → ∀ n ≥ cutoff k l, ∀ (B : Alg.Bits n) (hn : 0 < n),
    Sym (Alg.matrix B) → ¬ Pattern (Alg.matrix B) k m →
    l ≤ (Alg.finish B hn).val.toFinset.card ∧
    ∀ x, Few (Alg.finish B hn).val.toFinset m (fun y => Alg.matrix B x y = Alg.signs B hn x)

def Switched : Prop :=
  ∀ k n : ℕ, k < n → ∀ (R : Mat (Fin n)) (s : Fin n → ℝ),
  Sym R → Signed R → Signs s →
    eig (sw R s) (k+1) ≤ 2 * (n : ℝ) ∧
    ∀ T : ℕ, 1 ≤ T → Palette 1 (grid (T+1) 2) (swTest R s T) ∧
    ∀ c : ℕ, NegLe (shift (swTest R s T) c) k → eig (sw R s) (k+1) ≤ (T : ℝ)+1+2*c

def Effective : Prop :=
  ∀ k T : ℕ, 1 ≤ T → ∀ n : ℕ, k < n → ∀ (B : Alg.Bits n) (hn : 0 < n),
    Sym (Alg.matrix B) → eig (Alg.matrix B) (k+1) ≤ (T : ℝ) →
      eig (upd (Alg.matrix B) (Alg.signs B hn)) (k+1) ≤ (bound k T : ℝ)

/-- A specified majorant with value zero on the entire nonpositive half-line. -/
def majorant (i : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else (envelope (i-1) ⌈t⌉₊ : ℝ)

def AnswersWithBound : Prop :=
  ∀ i : ℕ, 0 < i → Monotone (majorant i) ∧ (∀ t ≤ 0, majorant i t = 0) ∧
    ∀ n ≥ i, ∀ R : Mat (Fin n), Sym R → Signed R →
    ∀ t : ℝ, eig R i ≤ t → best R i ≤ majorant i t

end Hoffman.Eff

