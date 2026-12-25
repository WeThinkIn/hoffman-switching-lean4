import ReviewEnvelope
import HoffmanRoots

/-!
# Hoffman's question in three lines of notation

Read `hoffman` first. The three definitions below are ordinary characteristic
roots and sets of real numbers. `pointwise_iff` allows the reader to move in
either direction between this notation and the original Lean specification
for *each* proposed function, with no regularity assumption.
-/

set_option autoImplicit false

open Matrix
namespace HoffmanReview

variable {n i : ℕ}

/-- Position `i` in descending order, retaining multiplicities. A failed
lookup supplies no eigenvalue. All uses require `1 ≤ i ≤ n`. -/
def atRank (i : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) : Prop :=
  (A.charpoly.roots.sort (· ≥ ·))[i - 1]? = some x

/-- All diagonal switches. The constant matrix here is J, not the identity. -/
def diagonalValues (i : ℕ) (R : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {v | ∃ D : Matrix (Fin n) (Fin n) ℝ,
    (∀ a b, a ≠ b → D a b = 0) ∧ (∀ a, D a a = -1 ∨ D a a = 1) ∧
    atRank i (D * R * D + Matrix.of (fun _ _ => (1 : ℝ))) v}

/-- All positive rank-one updates with a sign vector. -/
def updateValues (i : ℕ) (R : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {v | ∃ s : Fin n → ℝ, (∀ a, s a = -1 ∨ s a = 1) ∧
    atRank i (R + vecMulVec s s) v}

variable {R : Matrix (Fin n) (Fin n) ℝ} {x : ℝ}

/-- The core's total eigenvalue function is used only on its valid domain. -/
theorem atRank_iff (hi : 0 < i) (hn : i ≤ n) (h : R.IsHermitian) :
    atRank i R x ↔ Hoffman.eig R i = x := by
  unfold atRank
  rw [(HoffmanRoots.ordered R h).2 i hi hn, Option.some.injEq]

/-- Transpose symmetry as an entrywise identity. -/
theorem symmetric_iff {X : Type} {R : Matrix X X ℝ} : Rᵀ = R ↔ Hoffman.Sym R := by
  constructor
  · intro h a b
    exact congrFun (congrFun h b) a
  · intro h
    ext a b
    exact h b a

/-- Look up the ordered root after switching by a diagonal with entries `s`. -/
private theorem switch_root (hi : 0 < i) (hn : i ≤ n) (sym : Hoffman.Sym R)
    (s : Fin n → ℝ) : atRank i (Hoffman.sw R s) x ↔ Hoffman.eig (Hoffman.sw R s) i = x := by
  apply atRank_iff hi hn
  apply IsHermitian.ext
  intro a b
  simp only [Hoffman.sw, Hoffman.J, star_trivial, Matrix.add_apply, of_apply, diagonal_mul,
    mul_diagonal, sym b a]
  ring

/-- Conjugating by the same diagonal turns the switch into the update.
This identifies the *entire sets* of possible values, before minimizing. -/
theorem sameValues (hi : 0 < i) (hn : i ≤ n) (h : Rᵀ = R) :
    diagonalValues i R = updateValues i R ∧
    updateValues i R = Set.range (fun s : Hoffman.Choices n => Hoffman.eig (Hoffman.sw R s.val) i) := by
  have sym := symmetric_iff.mp h
  have diagonalSet :
      diagonalValues i R = Set.range (fun s : Hoffman.Choices n => Hoffman.eig (Hoffman.sw R s.val) i) := by
    ext v
    constructor
    · rintro ⟨D, off, signs, root⟩
      have diag : diagonal D.diag = D := by
        ext a b
        obtain rfl | ne := eq_or_ne a b
        · rw [diagonal_apply_eq, Matrix.diag]
        · rw [diagonal_apply_ne _ ne, off a b ne]
      refine ⟨⟨D.diag, fun a => (signs a).symm⟩, (switch_root hi hn sym D.diag).mp ?_⟩
      unfold Hoffman.sw
      rw [diag]
      exact root
    · rintro ⟨s, eq⟩
      exact ⟨diagonal s.val, fun a b ne => diagonal_apply_ne _ ne,
        fun a => by rw [diagonal_apply_eq]; exact (s.property a).symm,
        (switch_root hi hn sym s.val).mpr eq⟩
  have updateRoot (s : Fin n → ℝ) (signs : Hoffman.Signs s) (v : ℝ) :
      atRank i (R + vecMulVec s s) v ↔ Hoffman.eig (Hoffman.sw R s) i = v := by
    have hu : (R + vecMulVec s s).IsHermitian := by
      apply IsHermitian.ext
      intro a b
      simp only [star_trivial, Matrix.add_apply, vecMulVec_apply, sym b a, mul_comm (s b)]
    rw [atRank_iff hi hn hu, (Hoffman.switching n R sym s signs).2 i]
    rfl
  suffices e : updateValues i R =
      Set.range (fun s : Hoffman.Choices n => Hoffman.eig (Hoffman.sw R s.val) i) from
    ⟨diagonalSet.trans e.symm, e⟩
  ext v
  constructor
  · rintro ⟨s, signs, root⟩
    have hs : Hoffman.Signs s := fun a => (signs a).symm
    exact ⟨⟨s, hs⟩, (updateRoot s hs v).mp root⟩
  · rintro ⟨s, eq⟩
    exact ⟨s.val, fun a => (s.property a).symm, (updateRoot s.val s.property v).mpr eq⟩

/-- Both minima are attained. This step requires only real symmetry of `R`. -/
theorem commonMinimum (hi : 0 < i) (hn : i ≤ n) (h : Rᵀ = R) :
    IsLeast (diagonalValues i R) (Hoffman.best R i) ∧
    IsLeast (updateValues i R) (Hoffman.best R i) := by
  obtain ⟨same, range⟩ := sameValues hi hn h
  rw [same, range]
  exact ⟨Hoffman.minimum n R i, Hoffman.minimum n R i⟩

/-- Exact translation of the original pointwise inequality for any fixed `f`. -/
theorem pointwise_iff (hi : 0 < i) (f : ℝ → ℝ) :
    (∀ n ≥ i, ∀ R : Matrix (Fin n) (Fin n) ℝ, Rᵀ = R →
      (∀ a b, R a b = -1 ∨ R a b = 1) →
      ∃ x m, atRank i R x ∧ IsLeast (diagonalValues i R) m ∧
        IsLeast (updateValues i R) m ∧ m ≤ f x) ↔
    (∀ n ≥ i, ∀ R : Hoffman.Mat (Fin n), Hoffman.Sym R → Hoffman.Signed R →
      Hoffman.best R i ≤ f (Hoffman.eig R i)) := by
  constructor
  · intro bound n hn R sym signs
    have h := symmetric_iff.mpr sym
    obtain ⟨x, m, root, least, _, le⟩ := bound n hn R h (fun a b => (signs a b).symm)
    rw [(atRank_iff hi hn (isHermitian_iff_isSymm.mpr h)).mp root,
        (commonMinimum hi hn h).1.unique least]
    exact le
  · intro bound n hn R h signs
    obtain ⟨d, s⟩ := commonMinimum hi hn h
    exact ⟨_, _, (atRank_iff hi hn (isHermitian_iff_isSymm.mpr h)).mpr rfl, d, s,
      bound n hn R (symmetric_iff.mp h) (fun a b => (signs a b).symm)⟩

/-- Hoffman's inequality, with one monotone function chosen before the
order and the matrix. Set `t = x` for the question as originally posed. -/
theorem hoffman (i : ℕ) (hi : 0 < i) :
    ∃ f : ℝ → ℝ, Monotone f ∧ (∀ t ≤ 0, f t = 0) ∧
    ∀ n ≥ i, ∀ R : Matrix (Fin n) (Fin n) ℝ, Rᵀ = R →
      (∀ a b, R a b = -1 ∨ R a b = 1) →
      ∃ x m, atRank i R x ∧ IsLeast (diagonalValues i R) m ∧
        IsLeast (updateValues i R) m ∧ ∀ t, x ≤ t → m ≤ f t := by
  refine ⟨beta i, beta_mono hi, beta_zero hi, ?_⟩
  intro n hn R h signs
  obtain ⟨x, m, root, d, s, bound⟩ :=
    (pointwise_iff hi (beta i)).mpr (beta_least hi).1.2.2 n hn R h signs
  exact ⟨x, m, root, d, s, fun _ ht => bound.trans (beta_mono hi ht)⟩

end HoffmanReview
