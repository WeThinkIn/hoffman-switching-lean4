import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Shared mathematical definitions for Hoffman's switching problem.
Indices in the public statement are one-based. All arrays here are real.
Intermediate propositions are spelled out to share one immutable vocabulary
between independent developments. They are not instances, hypotheses of the
final result, or postulates. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Matrix
namespace Hoffman

abbrev Mat (X : Type) := Matrix X X ℝ

def Sym {X : Type} (G : Mat X) : Prop := ∀ x y, G x y = G y x

def Signs {X : Type} (s : X → ℝ) : Prop := ∀ x, s x = 1 ∨ s x = -1

def Signed {X : Type} (R : Mat X) : Prop := ∀ x y, R x y = 1 ∨ R x y = -1

def q {X : Type} [Fintype X] (G : Mat X) (v : X → ℝ) : ℝ :=
  dotProduct v (G.mulVec v)

def PSD {X : Type} [Fintype X] (G : Mat X) : Prop := ∀ v, 0 ≤ q G v

def shift {X : Type} [DecidableEq X] (G : Mat X) (c : ℝ) : Mat X :=
  G + c • (1 : Mat X)

/-- Equivalent to having at most k strictly negative eigenvalues for symmetric G.
The nonzero vector is in the coefficient space. No injectivity premise is needed. -/
def NegLe {X : Type} [Fintype X] (G : Mat X) (k : ℕ) : Prop :=
  ∀ V : (Fin (k+1) → ℝ) →ₗ[ℝ] (X → ℝ), ∃ u, u ≠ 0 ∧ 0 ≤ q G (V u)

/-- Pullbacks may repeat an index. This preserves the negative-index bound. -/
def Tests {X : Type} (G : Mat X) (k N : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ N → ∀ f : Y → X,
    NegLe (G.submatrix f f) k

def ShortPSD {X : Type} (G : Mat X) (b : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ b → ∀ f : Y → X,
    PSD (G.submatrix f f)

def Pair (a x : ℝ) : Prop := x = a ∨ x = a + 1

/-- All actually occurring entries, including diagonal entries, are in E. -/
def Typed {X : Type} {d : ℕ} (E : Finset ℝ) (τ : X → Fin d)
    (a : Mat (Fin d)) (G : Mat X) : Prop :=
  Sym G ∧ (∀ x y, G x y ∈ E) ∧ ∀ x y, x ≠ y → Pair (a (τ x) (τ y)) (G x y)

def Palette {X : Type} (d : ℕ) (E : Finset ℝ) (G : Mat X) : Prop :=
  ∃ (τ : X → Fin d) (a : Mat (Fin d)), Typed E τ a G

def LocalLaw (k : ℕ) : Prop :=
  ∀ (d : ℕ) (E : Finset ℝ), ∃ (N : ℕ) (c : ℝ), 0 ≤ c ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (G : Mat X),
    Palette d E G → Tests G k N → NegLe (shift G c) k

def BaseLaw : Prop :=
  ∀ (d : ℕ) (E : Finset ℝ), ∃ (N : ℕ) (c : ℝ), 0 ≤ c ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (G : Mat X),
    Palette d E G → ShortPSD G N → PSD (shift G c)

def Hom {X : Type} (G : Mat X) (U : Finset X) (r : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G x y = r

def RamseyLaw : Prop :=
  ∀ h : ℕ, ∃ n : ℕ, ∀ (X : Type) (G : Mat X) (U : Finset X) (r : ℝ),
    Sym G → n ≤ U.card → (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Pair r (G x y)) →
    ∃ V : Finset X, V ⊆ U ∧ V.card = h ∧ ∃ c : ℝ, Hom G V c

/-- At most K exceptions, phrased without a decidability instance for a predicate. -/
def Few {X : Type} (U : Finset X) (K : ℕ) (p : X → Prop) : Prop :=
  ∃ B : Finset X, B.card ≤ K ∧ ∀ x ∈ U, x ∉ B → p x

/-- Z indexes symbols. Only off-diagonal entries of G obey the pair condition,
whereas symbol diagonals are homogeneous off-diagonal values too. -/
structure Cloud {X Z : Type} {d : ℕ} (E : Finset ℝ) (τ : X → Fin d)
    (a : Mat (Fin d)) (G : Mat X) (h K : ℕ) (σ : Z → Fin d)
    (U : Z → Finset X) (H : Mat (X ⊕ Z)) : Prop where
  sym : Sym H
  entries : ∀ x y, H x y ∈ E
  orig : ∀ x y, H (.inl x) (.inl y) = G x y
  size : ∀ z, (U z).card = h
  types : ∀ z, ∀ x ∈ U z, τ x = σ z
  hom : ∀ z, Hom G (U z) (H (.inr z) (.inr z))
  pair : ∀ z y, Pair (a (σ z) (Sum.elim τ σ y)) (H (.inr z) y)
  dense : ∀ z y, Few (U z) K (fun x => H (.inl x) y = H (.inr z) y)
  cover : ∀ (V : Finset X) (t : Fin d) (r : ℝ), V.card = h →
    (∀ x ∈ V, τ x = t) → Hom G V r →
    ∃ z, U z = V ∧ σ z = t ∧ H (.inr z) (.inr z) = r

def CloudLaw : Prop :=
  ∀ E : Finset ℝ, ∃ (K h₀ : ℕ), ∀ h ≥ h₀,
    ∀ (X : Type) [Fintype X] (d : ℕ) (τ : X → Fin d) (a : Mat (Fin d)) (G : Mat X),
    Typed E τ a G → ShortPSD G (h+1) →
    ∃ (Z : Type) (_ : Fintype Z) (σ : Z → Fin d) (U : Z → Finset X)
      (H : Mat (X ⊕ Z)), Cloud E τ a G h K σ U H

def RoundLaw : Prop :=
  ∀ (E : Finset ℝ) (K b : ℕ), ∃ h₀ : ℕ, ∀ h ≥ h₀,
    ∀ (X Z : Type) [Fintype X] [Fintype Z] (d : ℕ) (τ : X → Fin d)
      (a : Mat (Fin d)) (G : Mat X) (σ : Z → Fin d) (U : Z → Finset X)
      (H : Mat (X ⊕ Z)), Cloud E τ a G h K σ U H →
    ShortPSD G (b*(h+1)) → ShortPSD H b

def diff {Y : Type} (H : Mat Y) (e : Y × Y) (x : Y) : ℝ :=
  H e.1 x - H e.2 x

def ipDiff {Y : Type} (H : Mat Y) (e f : Y × Y) : ℝ :=
  diff H e f.1 - diff H e f.2

def Trinary (x : ℝ) : Prop := x = -1 ∨ x = 0 ∨ x = 1

def Anchored {Y : Type} (H : Mat Y) (L A : Finset Y) : Prop :=
  A ⊆ L ∧ ∀ z ∈ L, ∃ p ∈ A,
    (ipDiff H (z,p) (z,p) = 0 ∨ ipDiff H (z,p) (z,p) = 1) ∧
    ∀ y, Trinary (diff H (z,p) y)

/-- Abstract scale conclusion. The bound on anchor count is fixed before
the required local PSD order b(A) is evaluated. -/
def AnchorLaw : Prop :=
  ∀ (d : ℕ) (E : Finset ℝ) (b : ℕ → ℕ),
    ∃ N hmax amax : ℕ, ∀ (X : Type) [Fintype X] (τ : X → Fin d)
      (a : Mat (Fin d)) (G : Mat X), Typed E τ a G → ShortPSD G N →
    ∃ (h K Amax : ℕ) (Z : Type) (_ : Fintype Z) (σ : Z → Fin d)
      (U : Z → Finset X) (H : Mat (X ⊕ Z)) (A : Finset (X ⊕ Z)),
      h ≤ hmax ∧ K < h ∧ Amax ≤ amax ∧ A.card ≤ Amax ∧
      Cloud E τ a G h K σ U H ∧ ShortPSD H (b Amax) ∧
      Anchored H (Finset.univ.image (Sum.inr : Z → X ⊕ Z)) A

/-- Orthogonal directions of norm one, with small incidence and enough
columns to express all distinguished labels. -/
structure Frame {Y : Type} (H : Mat Y) (L A : Finset Y)
    (D : Finset (Y × Y)) (M : ℕ) : Prop where
  sub : A ⊆ L
  ends : ∀ e ∈ D, e.1 ∈ L ∧ e.2 ∈ A
  unit : ∀ e ∈ D, ipDiff H e e = 1
  ortho : ∀ e ∈ D, ∀ f ∈ D, e ≠ f → ipDiff H e f = 0
  degree : ∀ y, ∃ B : Finset (Y × Y), B ⊆ D ∧ B.card ≤ M ∧
     ∀ e ∈ D, e ∉ B → diff H e y = 0
  span : ∀ z ∈ L, ∃ p ∈ A,
    (∀ y, H z y = H p y) ∨ ∃ e ∈ D, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
      ∀ y, H z y = H p y + c * diff H e y

def FrameLaw : Prop :=
  ∀ M : ℕ, ∃ b : ℕ, ∀ (Y : Type) [Fintype Y] (H : Mat Y) (L A : Finset Y),
    Sym H → (∀ y, H y y ≤ M) → ShortPSD H b → Anchored H L A →
    ∃ D, Frame H L A D M

structure Fit {Y : Type} [Fintype Y] (H : Mat Y) (L : Finset Y)
    (P : Mat Y) (M K : ℕ) : Prop where
  sym : Sym P
  psd : PSD P
  bound : ∀ x y, |P x y| ≤ (M : ℝ)
  exact_on : ∀ z ∈ L, ∀ y, P z y = H z y
  profile : ∀ x, ∃ B : Finset Y, B ⊆ L ∧ B.card ≤ K ∧
    ∀ y w, (∀ z ∈ B, H z y = H z w) → P x y = P x w

def FitLaw : Prop :=
  ∀ M a : ℕ, ∃ b K : ℕ, ∀ (Y : Type) [Fintype Y] (H : Mat Y) (L A : Finset Y),
    Sym H → (∀ y, H y y ≤ M) → A.card ≤ a → ShortPSD H b →
    Anchored H L A → ∃ P, Fit H L P M K

/-- A core and a list of unit directions orthogonal to the core. -/
def ProjectLaw : Prop :=
  ∀ M a : ℕ, ∃ b K : ℕ, ∀ (Y : Type) [Fintype Y] (H : Mat Y) (L A : Finset Y)
    (D : Finset (Y × Y)), Sym H → (∀ y, H y y ≤ M) → A.card ≤ a →
    ShortPSD H b → Frame H L A D M → ∃ P, Fit H L P M K

/-- A triangular pattern of balanced rows on a homogeneous set. -/
def Pattern {X : Type} (R : Mat X) (k m : ℕ) : Prop :=
  ∃ (Q : Finset X) (c : ℝ) (x : Fin (k+1) → X)
      (P N : Fin (k+1) → Finset X),
    Hom R Q c ∧ (c = 1 ∨ c = -1) ∧ Function.Injective x ∧
    (∀ j, x j ∉ Q) ∧
    (∀ j, P j ⊆ Q ∧ N j ⊆ Q ∧ (P j).card = m ∧ (N j).card = m ∧
      (∀ y ∈ P j, R (x j) y = 1) ∧ (∀ y ∈ N j, R (x j) y = -1)) ∧
    ∀ j l, j < l → ∃ r, ∀ y ∈ P l ∪ N l, R (x j) y = r

def ObstructionLaw : Prop :=
  ∀ (k : ℕ) (T : ℝ), 1 ≤ T → ∃ m : ℕ, 2 ≤ m ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (R : Mat X), Sym R → Signed R →
      NegLe (shift (-R) T) k → ¬ Pattern R k m

abbrev Selector := ∀ n : ℕ, Mat (Fin n) → Fin n → ℝ

def SelectLaw : Prop :=
  ∃ s : Selector, (∀ n R, Signs (s n R)) ∧
    ∀ k m l : ℕ, 2 ≤ m → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ R : Mat (Fin n),
      Sym R → Signed R → ¬ Pattern R k m →
      ∃ Q : Finset (Fin n), l ≤ Q.card ∧
        ∀ x, Few Q m (fun y => R x y = s n R x)

def J (X : Type) : Mat X := Matrix.of fun _ _ => (1 : ℝ)
def sw {X : Type} [Fintype X] [DecidableEq X] (R : Mat X) (s : X → ℝ) : Mat X :=
  diagonal s * R * diagonal s + J X

def swTest {X : Type} [Fintype X] [DecidableEq X] (R : Mat X) (s : X → ℝ)
    (T : ℝ) : Mat X := (1/2 : ℝ) • shift (-(sw R s)) (T+1)

def CompressLaw : Prop :=
  ∀ (k m N : ℕ) (T : ℝ), 1 ≤ T → ∃ l : ℕ, ∀ (X : Type) [Fintype X] [DecidableEq X]
    (R : Mat X) (s : X → ℝ) (Q : Finset X),
    Sym R → Signed R → Signs s → NegLe (shift (-R) T) k → l ≤ Q.card →
    (∀ x, Few Q m (fun y => R x y = s x)) → Tests (swTest R s T) k N

/-- The ith largest eigenvalue (one-based). The default applies only outside
the advertised positive, in-range Hermitian domain. -/
def eig {n : ℕ} (R : Mat (Fin n)) (i : ℕ) : ℝ := by
  classical
  exact if hR : R.IsHermitian then
    if hi : i - 1 < Fintype.card (Fin n) then hR.eigenvalues₀ ⟨i-1,hi⟩ else 0
  else 0

def SpectralLaw : Prop :=
  ∀ (k n : ℕ), k < n → ∀ (R : Mat (Fin n)), Sym R → ∀ t : ℝ,
    eig R (k+1) ≤ t ↔ NegLe (shift (-R) t) k

def UniformLaw : Prop :=
  ∃ s : Selector, (∀ n R, Signs (s n R)) ∧
    ∀ (i : ℕ), 0 < i → ∀ t : ℝ, ∃ C : ℝ,
    ∀ n ≥ i, ∀ R : Mat (Fin n), Sym R → Signed R → eig R i ≤ t →
      eig (sw R (s n R)) i ≤ C

abbrev Choices (n : ℕ) := {s : Fin n → ℝ // Signs s}

def best {n : ℕ} (R : Mat (Fin n)) (i : ℕ) : ℝ :=
  sInf (Set.range (fun s : Choices n => eig (sw R s.val) i))

def Answers : Prop :=
  ∀ i : ℕ, 0 < i → ∃ f : ℝ → ℝ, ∀ n ≥ i, ∀ R : Mat (Fin n),
    Sym R → Signed R → best R i ≤ f (eig R i)
end Hoffman


namespace Hoffman
noncomputable section

def upd {X : Type} (R : Mat X) (s : X → ℝ) : Mat X :=
  R + Matrix.vecMulVec s s

def SwitchLaw : Prop :=
  ∀ (n : ℕ) (R : Mat (Fin n)), Sym R → ∀ s : Fin n → ℝ, Signs s →
    Matrix.diagonal s * sw R s * Matrix.diagonal s = upd R s ∧
    ∀ i : ℕ, eig (sw R s) i = eig (upd R s) i

def MinLaw : Prop :=
  ∀ (n : ℕ) (R : Mat (Fin n)) (i : ℕ),
    IsLeast (Set.range (fun s : Choices n => eig (sw R s.val) i)) (best R i)

def ZeroLaw : Prop :=
  ∀ i : ℕ, 0 < i → ∀ n ≥ i, ∀ R : Mat (Fin n), Sym R → Signed R →
    eig R i ≤ 0 → ∀ j : Fin n, eig (upd R (fun x => R x j)) i ≤ 0

def SharpAnswers : Prop :=
  ∀ i : ℕ, 0 < i → ∃ f : ℝ → ℝ, Monotone f ∧ (∀ t ≤ 0, f t = 0) ∧
    ∀ n ≥ i, ∀ R : Mat (Fin n), Sym R → Signed R → best R i ≤ f (eig R i)

end
end Hoffman
