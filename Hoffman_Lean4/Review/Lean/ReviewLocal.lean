import ReviewInertia
import ReviewConstants
import ReviewStatement
import examples.Decomposition

/-!
# The local theorem with ordinary principal submatrices

`localInertia` is the finite-alphabet result. For the grid specialization
`gridInertia` supplies both budgets. The bridges below explain why repeated
coordinates in the original tests leave the hypothesis unchanged.
-/

set_option autoImplicit false

open Finset Matrix Hoffman
open scoped Classical
namespace HoffmanReview

variable {X : Type} [Fintype X] [DecidableEq X] {G : Matrix X X ℝ} {k N D : ℕ} {c : ℝ}

/-- The shape of the error, including *both* row conditions.
Zero vectors may be used to pad the negative part to exactly `k` terms. -/
def sparseSplit (G : Matrix X X ℝ) (k D : ℕ) (c : ℝ) : Prop :=
  ∃ (P E : Matrix X X ℝ) (v : Fin k → X → ℝ),
    P.PosSemidef ∧ Eᵀ = E ∧
    (∀ x, (univ.filter fun y => E x y ≠ 0).card ≤ D ∧ ∑ y, |E x y| ≤ c) ∧
    G = P - (∑ j, vecMulVec (v j) (v j)) + E

omit [DecidableEq X] in
/-- Mathlib's PSD condition already includes symmetry. -/
theorem sparseSplit_iff : sparseSplit G k D c ↔ Decomposition.Split k D c G := by
  constructor
  · rintro ⟨P, E, v, psd, sym, rows, eq⟩
    obtain ⟨herm, form⟩ := posSemidef_iff_dotProduct_mulVec.mp psd
    refine ⟨P, E, v, symmetric_iff.mp (isHermitian_iff_isSymm.mp herm), ?_,
      ⟨symmetric_iff.mp sym, rows⟩, eq⟩
    intro x
    simpa only [q, star_trivial] using form x
  · rintro ⟨P, E, v, sym, form, ⟨esym, rows⟩, eq⟩
    refine ⟨P, E, v, posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_iff_isSymm.mpr (symmetric_iff.mpr sym), ?_⟩,
      symmetric_iff.mpr esym, rows, eq⟩
    intro x
    simpa only [q, star_trivial] using form x

omit [Fintype X] in
/-- No repeats, no pullbacks and no hidden rank assumption on the test map. -/
theorem principal_iff (sym : Gᵀ = G) :
    Tests G k N ↔ ∀ S : Finset X, S.card ≤ N →
      negativeCount (G.submatrix (fun x : ↥S => x.val) (fun x : ↥S => x.val)) ≤ k := by
  have h : G.IsHermitian := isHermitian_iff_isSymm.mpr sym
  rw [Decomposition.principalTests]
  exact forall_congr' fun S => forall_congr' fun _ =>
    inertia_iff (h.submatrix (fun x : ↥S => x.val)) k

/-- The row sum controls the error after adding a scalar matrix. -/
theorem shift_from_split (sym : Gᵀ = G) (split : sparseSplit G k D c) :
    negativeCount (G + c • (1 : Matrix X X ℝ)) ≤ k := by
  have h : G.IsHermitian := isHermitian_iff_isSymm.mpr sym
  have identity : (c • (1 : Matrix X X ℝ)).IsHermitian := isHermitian_one.smul (star_trivial c)
  exact (inertia_iff (h.add identity) k).mp
    (Decomposition.forcesShift (sparseSplit_iff.mp split))

/-- The constants depend on `k,d,A` alone. The type map and offsets are
allowed to vary with the matrix. The diagonal is constrained only by `A`. -/
theorem localInertia (k d : ℕ) (A : Finset ℝ) :
    ∃ (N D : ℕ) (c : ℝ), 0 ≤ c ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (G : Matrix X X ℝ)
      (τ : X → Fin d) (a : Matrix (Fin d) (Fin d) ℝ),
      Gᵀ = G → (∀ x y, G x y ∈ A) →
      (∀ x y, x ≠ y → G x y = a (τ x) (τ y) ∨ G x y = a (τ x) (τ y) + 1) →
      (∀ S : Finset X, S.card ≤ N →
        negativeCount (G.submatrix (fun x : ↥S => x.val) (fun x : ↥S => x.val)) ≤ k) →
      sparseSplit G k D c ∧ negativeCount (G + c • (1 : Matrix X X ℝ)) ≤ k := by
  obtain ⟨N, D, c, hc, build⟩ := Decomposition.finiteAlphabet k d A
  refine ⟨N, D, c, hc, ?_⟩
  intro X _ _ G τ a sym entries pairs tests
  have palette : Palette d A G := ⟨τ, a, symmetric_iff.mp sym, entries, pairs⟩
  have split := sparseSplit_iff.mpr (build X G palette ((principal_iff sym).mpr tests))
  exact ⟨split, shift_from_split sym split⟩

/-- A common denominator and bounded numerators suffice. Only entries
that occur need to lie on the grid. The same number controls both row bounds. -/
theorem gridInertia (k d M p : ℕ) (hp : 1 ≤ p) (hpM : p ≤ M)
    (τ : X → Fin d) (a : Matrix (Fin d) (Fin d) ℝ)
    (sym : Gᵀ = G)
    (entries : ∀ x y, ∃ z : ℤ, |z| ≤ (M : ℤ) ∧ (p : ℝ) * G x y = (z : ℝ))
    (pairs : ∀ x y, x ≠ y → G x y = a (τ x) (τ y) ∨ G x y = a (τ x) (τ y) + 1) :
    let (N, C) := Constants.levels k d M
    (∀ S : Finset X, S.card ≤ N →
      negativeCount (G.submatrix (fun x : ↥S => x.val) (fun x : ↥S => x.val)) ≤ k) →
    sparseSplit G k C C ∧ negativeCount (G + (C : ℝ) • (1 : Matrix X X ℝ)) ≤ k := by
  rw [Constants.levels_eq]
  intro tests
  have palette : Palette d (Eff.grid M p) G :=
    ⟨τ, a, symmetric_iff.mp sym,
      fun x y => ((Eff.gridFacts M p hp hpM).2.1 _).mpr (entries x y), pairs⟩
  have split := sparseSplit_iff.mpr
    (Decomposition.onGrid k d M p hp hpM palette ((principal_iff sym).mpr tests))
  exact ⟨split, shift_from_split sym split⟩

/-- The link back to the ordered eigenvalue. Eigenvalues equal to `t`
give zero eigenvalues of `tI − R` and do not enter the count. -/
theorem sublevel_iff_inertia {n k : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hn : k < n) (sym : Rᵀ = R) (t : ℝ) :
    eig R (k + 1) ≤ t ↔ negativeCount (t • (1 : Matrix (Fin n) (Fin n) ℝ) - R) ≤ k := by
  have h : R.IsHermitian := isHermitian_iff_isSymm.mpr sym
  have identity : (t • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    isHermitian_one.smul (star_trivial t)
  rw [sub_eq_add_neg, add_comm _ (-R)]
  exact (Hoffman.spectral k n hn R (symmetric_iff.mp sym) t).trans
    (inertia_iff (h.neg.add identity) k)

end HoffmanReview
