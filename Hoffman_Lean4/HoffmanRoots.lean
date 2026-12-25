import GoalRoot

/-!
An external reader's theorem using the roots of the real characteristic
polynomial, with multiplicity. No project definition occurs in the statement
of `byRoots`. In particular the index is a position of the descending list,
with no default value when a lookup fails.

Run this file from the built project with
  lake env lean HoffmanRoots.lean
It is separate from the registered modules. It contributes no hypothesis to them.
-/

open Matrix
set_option autoImplicit false
namespace HoffmanRoots

variable {n i : ℕ}

/-- The sorted list has exactly n entries, including all repeated roots. -/
theorem ordered (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian) :
    (A.charpoly.roots.sort (· ≥ ·)).length = n ∧
    ∀ j : ℕ, 0 < j → j ≤ n →
      (A.charpoly.roots.sort (· ≥ ·))[j - 1]? = some (Hoffman.eig A j) := by
  have e : A.charpoly.roots.sort (· ≥ ·) = List.ofFn h.eigenvalues₀ := by
    have s := h.sort_roots_charpoly_eq_eigenvalues₀
    change (A.charpoly.roots.map (fun x : ℝ => x)).sort (· ≥ ·) = _ at s
    rwa [Multiset.map_id'] at s
  rw [e]
  refine ⟨by simp, ?_⟩
  intro j hj hnj
  have q : j-1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  rw [List.getElem?_ofFn, dif_pos q, Hoffman.eig, dif_pos h, dif_pos q]

/-- The minimum statement with ordinary transpose, actual diagonal matrices
and rank-one updates. All three spectra are taken directly from charpoly.roots.
In each IsLeast, membership proves that the minimum is attained. -/
theorem byRoots :
    ∀ i : ℕ, 0 < i → ∃ f : ℝ → ℝ, Monotone f ∧ (∀ t ≤ 0, f t = 0) ∧
    ∀ n ≥ i, ∀ R : Matrix (Fin n) (Fin n) ℝ, Rᵀ = R →
    (∀ a b, R a b = -1 ∨ R a b = 1) →
    ∃ x m : ℝ, (R.charpoly.roots.sort (· ≥ ·))[i-1]? = some x ∧
      IsLeast {v : ℝ | ∃ D : Matrix (Fin n) (Fin n) ℝ,
        (∀ a b, a ≠ b → D a b = 0) ∧ (∀ a, D a a = -1 ∨ D a a = 1) ∧
        ((D * R * D + Matrix.of (fun _ _ => (1 : ℝ))).charpoly.roots.sort
          (· ≥ ·))[i-1]? = some v} m ∧
      IsLeast {v : ℝ | ∃ s : Fin n → ℝ, (∀ a, s a = -1 ∨ s a = 1) ∧
        ((R + Matrix.vecMulVec s s).charpoly.roots.sort (· ≥ ·))[i-1]? = some v} m ∧
      ∀ t : ℝ, x ≤ t → m ≤ f t := by
  intro i hi
  obtain ⟨mono, zero, bound⟩ := Hoffman.Eff.hoffman i hi
  refine ⟨Hoffman.Eff.majorant i, mono, zero, ?_⟩
  intro n hn R hR hs
  have herm : R.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hR
  have sym : Hoffman.Sym R := fun a b => by simpa using congrFun (congrFun hR b) a
  have sg : Hoffman.Signed R := fun a b => (hs a b).symm
  have switch (s : Fin n → ℝ) :
      ((diagonal s * R * diagonal s + Matrix.of (fun _ _ => (1 : ℝ))).charpoly.roots.sort
        (· ≥ ·))[i-1]? = some (Hoffman.eig (Hoffman.sw R s) i) := by
    have h : (Hoffman.sw R s).IsHermitian := by
      apply IsHermitian.ext
      intro a b
      simp only [Hoffman.sw, Hoffman.J, star_trivial, Matrix.add_apply, of_apply, diagonal_mul,
        mul_diagonal, sym b a]
      ring
    exact (ordered _ h).2 i hi hn
  have update (s : Fin n → ℝ) (h : Hoffman.Signs s) :
      ((R + Matrix.vecMulVec s s).charpoly.roots.sort (· ≥ ·))[i-1]? =
        some (Hoffman.eig (Hoffman.sw R s) i) := by
    have u : (Hoffman.upd R s).IsHermitian := by
      apply IsHermitian.ext
      intro a b
      simp only [Hoffman.upd, star_trivial, Matrix.add_apply, vecMulVec_apply, sym b a, mul_comm (s b)]
    rw [(Hoffman.switching n R sym s h).2 i]
    exact (ordered _ u).2 i hi hn
  obtain ⟨⟨s, eq⟩, least⟩ := Hoffman.minimum n R i
  change Hoffman.eig (Hoffman.sw R s.val) i = Hoffman.best R i at eq
  refine ⟨Hoffman.eig R i, Hoffman.best R i, (ordered R herm).2 i hi hn,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, bound n hn R sym sg⟩
  · exact ⟨diagonal s.val, fun a b h => diagonal_apply_ne _ h,
      fun a => by rw [diagonal_apply_eq]; exact (s.property a).symm,
      (switch s.val).trans (congrArg some eq)⟩
  · rintro v ⟨D, off, signs, hv⟩
    have diag : diagonal D.diag = D := by
      ext a b
      obtain rfl | h := eq_or_ne a b
      · rw [diagonal_apply_eq, Matrix.diag]
      · rw [diagonal_apply_ne _ h, off a b h]
    have sol := switch D.diag
    rw [diag] at sol
    exact least ⟨⟨D.diag, fun a => (signs a).symm⟩, Option.some.inj (sol.symm.trans hv)⟩
  · exact ⟨s.val, fun a => (s.property a).symm,
      (update s.val s.property).trans (congrArg some eq)⟩
  · rintro v ⟨u, hu, hv⟩
    have signs : Hoffman.Signs u := fun a => (hu a).symm
    exact least ⟨⟨u, signs⟩, Option.some.inj ((update u signs).symm.trans hv)⟩

#print axioms ordered
#print axioms byRoots

end HoffmanRoots
