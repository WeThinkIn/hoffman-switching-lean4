import HoffmanSpectral

/-!
# What the coefficient-space test counts

Measure inertia by the actual negative real roots of the characteristic
polynomial, with multiplicity. The comparison holds on every finite index
set, including an empty principal submatrix. Zero modes contribute nothing.
-/

set_option autoImplicit false

open Matrix Finset Hoffman
namespace HoffmanReview
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {G : Matrix X X ℝ}

/-- The negative index ν(G) for a real symmetric matrix. -/
def negativeCount (G : Matrix X X ℝ) : ℕ :=
  (G.charpoly.roots.filter (fun t => t < 0)).card

/-- Multiplicities in the polynomial agree with dimensions in an eigenbasis. -/
theorem negativeCount_eq (h : G.IsHermitian) :
    negativeCount G = (univ.filter fun x => h.eigenvalues x < 0).card := by
  rw [negativeCount, h.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map]
  rfl

/-- In eigenvector coordinates the quadratic form is a weighted sum of squares. -/
private theorem diagonalize (h : G.IsHermitian) :
    ∃ E : (X → ℝ) ≃ₗ[ℝ] (X → ℝ), ∀ z, q G (E z) = ∑ x, h.eigenvalues x * (z x)^2 := by
  let U := h.eigenvectorUnitary
  let E : (X → ℝ) ≃ₗ[ℝ] (X → ℝ) := LinearEquiv.ofLinearMap (U : Matrix X X ℝ).mulVecLin (star U : Matrix X X ℝ).mulVecLin
    (by rw [← mulVecLin_mul, U.property.2, mulVecLin_one])
    (by rw [← mulVecLin_mul, U.property.1, mulVecLin_one])
  refine ⟨E, ?_⟩
  intro z
  change q G ((h.eigenvectorUnitary : Matrix X X ℝ) *ᵥ z) = _
  have congruence (A : Matrix X X ℝ) : q G (A *ᵥ z) = q (star A * G * A) z := by
    rw [q, q, ← mulVec_mulVec, ← mulVec_mulVec, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, dotProduct_mulVec z, vecMul_transpose]
  rw [congruence, ← Unitary.conjStarAlgAut_star_apply (S := ℝ) h.eigenvectorUnitary,
    h.conjStarAlgAut_star_eigenvectorUnitary, q, dotProduct]
  apply sum_congr rfl
  intro x _
  simp only [mulVec_diagonal, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  ring

omit [DecidableEq X] in
/-- If there are at most `k` negative coordinates, the projection of a
`k+1` parameter family onto those coordinates has nontrivial kernel. -/
private theorem projectAway {k : ℕ} (a : X → ℝ)
    (few : (univ.filter fun x => a x < 0).card ≤ k)
    (W : (Fin (k + 1) → ℝ) →ₗ[ℝ] (X → ℝ)) :
    ∃ u, u ≠ 0 ∧ 0 ≤ ∑ x, a x * (W u x)^2 := by
  let S := univ.filter fun x => a x < 0
  let P := (LinearMap.funLeft ℝ ℝ (fun x : ↥S => x.val)).comp W
  have ker : LinearMap.ker P ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] using Nat.lt_succ_of_le few
  obtain ⟨u, inKer, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
  have zero : P u = 0 := LinearMap.mem_ker.mp inKer
  refine ⟨u, ne, sum_nonneg ?_⟩
  intro x _
  rcases lt_or_ge (a x) 0 with hx | hx
  · have hz : W u x = 0 := congrFun zero ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩
    simp [hz]
  · exact mul_nonneg hx (sq_nonneg _)

/-- If enough negative coordinates exist, copy each coefficient to a
distinct such coordinate. All other nonnegative directions are set to zero. -/
private theorem negativeFamily {k : ℕ} (a : X → ℝ)
    (many : k < (univ.filter fun x => a x < 0).card) :
    ∃ W : (Fin (k + 1) → ℝ) →ₗ[ℝ] (X → ℝ), ∀ u, u ≠ 0 → ∑ x, a x * (W u x)^2 < 0 := by
  let S := univ.filter fun x => a x < 0
  obtain ⟨e⟩ : Nonempty (Fin (k + 1) ↪ ↥S) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_coe]; exact many)
  let W : (Fin (k + 1) → ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun u x => if hx : x ∈ S then u (Function.invFun e ⟨x, hx⟩) else 0
      map_add' := by intro u v; ext x; by_cases hx : x ∈ S <;> simp [hx]
      map_smul' := by intro c u; ext x; by_cases hx : x ∈ S <;> simp [hx] }
  refine ⟨W, ?_⟩
  intro u ne
  apply sum_neg'
  · intro x _
    by_cases hx : x ∈ S
    · exact mul_nonpos_of_nonpos_of_nonneg (mem_filter.mp hx).2.le (sq_nonneg _)
    · simp [W, hx]
  · obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
      by_contra! zero
      exact ne (funext zero)
    have copy : W u (e j).val = u j := by
      change (if hx : (e j).val ∈ S then u (Function.invFun e ⟨_, hx⟩) else 0) = u j
      rw [dif_pos (e j).property]
      exact congrArg u (Function.leftInverse_invFun e.injective j)
    refine ⟨(e j).val, mem_univ _, ?_⟩
    rw [copy]
    exact mul_neg_of_neg_of_pos (mem_filter.mp (e j).property).2 (sq_pos_of_ne_zero hj)

/-- The vector required to be nonzero is the coefficient vector `u`.
No injectivity hypothesis on the test map `V` is needed. -/
theorem inertia_iff (h : G.IsHermitian) (k : ℕ) : NegLe G k ↔ negativeCount G ≤ k := by
  obtain ⟨E, form⟩ := diagonalize h
  rw [negativeCount_eq h]
  constructor
  · intro tests
    by_contra! many
    obtain ⟨W, neg⟩ := negativeFamily h.eigenvalues many
    obtain ⟨u, ne, nonneg⟩ := tests (E.toLinearMap.comp W)
    change 0 ≤ q G (E (W u)) at nonneg
    rw [form] at nonneg
    exact (neg u ne).not_ge nonneg
  · intro few V
    obtain ⟨u, ne, nonneg⟩ := projectAway h.eigenvalues few (E.symm.toLinearMap.comp V)
    refine ⟨u, ne, ?_⟩
    rw [← E.apply_symm_apply (V u), form]
    exact nonneg

end
end HoffmanReview
