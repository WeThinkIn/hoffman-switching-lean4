import GoalRoot

/-!
An exact threshold criterion for a rank-one update. A linear system is
used in place of an inverse so that singular thresholds are included.
The first two theorems do not require a sign condition on the update.
-/
open Matrix Hoffman
noncomputable section
set_option autoImplicit false
namespace Threshold

variable {X : Type} [Fintype X] {A : Mat X} {k n : ℕ}

/-- A negative definite subspace with k coordinates, including k = 0. -/
def Filled (A : Mat X) (k : ℕ) : Prop :=
  ∃ V : (Fin k → ℝ) →ₗ[ℝ] (X → ℝ), ∀ u, u ≠ 0 → q A (V u) < 0

private lemma pair (h : Sym A) (u v : X → ℝ) :
    u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by
  have eq : Aᵀ = A := by ext i j; exact h _ _
  simpa only [eq] using dotProduct_transpose_mulVec A u v

/-- The range of a symmetric matrix is the orthogonal complement of its kernel. -/
private lemma solve (h : Sym A) (s : X → ℝ)
    (hs : ∀ z : X → ℝ, A *ᵥ z = 0 → z ⬝ᵥ s = 0) :
    ∃ y, A *ᵥ y = s := by
  classical
  change s ∈ LinearMap.range A.mulVecLin
  by_contra hm
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hm inferInstance
  obtain ⟨z, rfl⟩ := (dotProductEquiv ℝ X).surjective f
  apply hf
  apply hs z
  have van (v : X → ℝ) : z ⬝ᵥ A *ᵥ v = 0 := by
    have mem : A *ᵥ v ∈ LinearMap.range A.mulVecLin := ⟨v, rfl⟩
    have hv := Submodule.mem_map_of_mem (f := dotProductEquiv ℝ X z) mem
    rw [hf0, Submodule.mem_bot] at hv
    exact hv
  funext i
  have hv := van (Pi.single i 1)
  rw [pair h, single_dotProduct, one_mul] at hv
  exact hv

private lemma subtract (A : Mat X) (s x : X → ℝ) :
    q (A - vecMulVec s s) x = q A x - (x ⬝ᵥ s)^2 := by
  simpa only [DescentAux.reduce, inv_one, one_smul, one_mul] using
    DescentAux.q_reduce A s 1 x

private lemma expand (h : Sym A) (x y : X → ℝ) (a : ℝ) :
    q A (x + a • y) =
      q A x + 2*a*(x ⬝ᵥ A *ᵥ y) + a^2*(y ⬝ᵥ A *ᵥ y) := by
  unfold q
  rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_smul,
    smul_dotProduct, dotProduct_add, dotProduct_smul, pair h y x]
  simp only [smul_eq_mul]
  ring

/-- Adjoin an arbitrary direction to a maximal negative space for A. -/
private lemma probe {s : X → ℝ}
    (hu : NegLe (A - vecMulVec s s) k) (hf : Filled A k) (y : X → ℝ) :
    ∃ (x : X → ℝ) (a : ℝ), q A x ≤ 0 ∧ (0 ≤ q A x → x = 0 ∧ a ≠ 0) ∧
      0 ≤ q (A - vecMulVec s s) (x + a • y) := by
  obtain ⟨V,hV⟩ := hf
  let tail : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun u i => u i.succ
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let W := V.comp tail + (LinearMap.proj (0 : Fin (k+1))).smulRight y
  obtain ⟨u,hu0,hq⟩ := hu W
  refine ⟨V (tail u), u 0, ?_, ?_, hq⟩
  · by_cases hz : tail u = 0
    · simp [hz, q]
    · exact (hV _ hz).le
  · intro hn
    have ht : tail u = 0 := by
      by_contra hne
      exact (hV _ hne).not_ge hn
    exact ⟨by rw [ht, map_zero], fun hz =>
      hu0 (funext fun i => Fin.cases hz (fun j => congrFun ht j) i)⟩

/-- If the form already has k strictly negative directions, the update
preserves the allowed index exactly when this system is feasible. -/
theorem inertia (h : Sym A) (ha : NegLe A k) (hf : Filled A k) (s : X → ℝ) :
    NegLe (A - vecMulVec s s) k ↔ ∃ y, A *ᵥ y = s ∧ y ⬝ᵥ s ≤ 1 := by
  classical
  constructor
  · intro hu
    obtain ⟨y, hy⟩ : ∃ y, A *ᵥ y = s := by
      apply solve h
      intro z hz
      obtain ⟨x, a, _, hx0, hq⟩ := probe hu hf z
      rw [subtract, expand h, hz, dotProduct_zero, dotProduct_zero, mul_zero, mul_zero,
        add_zero, add_zero] at hq
      obtain ⟨rfl, ha0⟩ := hx0 (hq.trans (sub_le_self _ (sq_nonneg _)))
      rw [zero_add, smul_dotProduct, smul_eq_mul, show q A 0 = 0 by simp [q]] at hq
      by_contra hzs
      linarith only [hq, sq_pos_of_ne_zero (mul_ne_zero ha0 hzs)]
    refine ⟨y, hy, ?_⟩
    obtain ⟨x, a, hx, hx0, hq⟩ := probe hu hf y
    have e : q (A - vecMulVec s s) (x + a • y) =
        q A x - (x ⬝ᵥ s + (y ⬝ᵥ s - 1)*a)^2 + (1-y ⬝ᵥ s)*a^2 := by
      rw [subtract, expand h, hy, add_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
    rw [e] at hq
    by_contra! hh
    by_cases h0 : a = 0
    · rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, mul_zero, add_zero] at hq
      exact (hx0 (hq.trans (sub_le_self _ (sq_nonneg _)))).2 h0
    · have hn := mul_neg_of_neg_of_pos (sub_neg.mpr hh) (sq_pos_of_ne_zero h0)
      linarith only [hn, hx, hq, sq_nonneg (x ⬝ᵥ s + (y ⬝ᵥ s - 1)*a)]
  · rintro ⟨y,hy,hle⟩ V
    let L : (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
      LinearMap.id + (-(dotProductEquiv ℝ X s)).smulRight y
    obtain ⟨u, hu, hq⟩ := ha (L.comp V)
    refine ⟨u, hu, ?_⟩
    have e : q A (L (V u)) = q (A - vecMulVec s s) (V u) +
        (y ⬝ᵥ s - 1)*(V u ⬝ᵥ s)^2 := by
      change q A (V u + (-(s ⬝ᵥ V u)) • y) = _
      rw [expand h, hy, subtract, dotProduct_comm s (V u)]
      ring
    change 0 ≤ q A (L (V u)) at hq
    rw [e] at hq
    exact hq.trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hle) (sq_nonneg _)))

#print axioms inertia

private lemma filled_of_gap {R : Mat (Fin n)} (h : Sym R) (hn : k < n) (t : ℝ)
    (gap : ¬ (0 < k ∧ eig R k ≤ t)) : Filled (shift (-R) t) k := by
  cases k with
  | zero =>
    refine ⟨0, fun u hu => ?_⟩
    exact False.elim (hu (funext (fun i => Fin.elim0 i)))
  | succ j =>
    have bad : ¬NegLe (shift (-R) t) j := fun small => gap
      ⟨Nat.succ_pos _, (spectral j n (Nat.lt_of_succ_lt hn) R h t).mpr small⟩
    rw [NegLe] at bad
    push Not at bad
    obtain ⟨V,hV⟩ := bad
    exact ⟨V,hV⟩

private lemma shifted_sym {R : Mat (Fin n)} (h : Sym R) (t : ℝ) :
    Sym (shift (-R) t) := by
  intro x y
  simp only [shift, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.one_apply, h x y, eq_comm (a := x) (b := y)]

private lemma upd_sym {R : Mat (Fin n)} (h : Sym R) (s : Fin n → ℝ) :
    Sym (upd R s) := by
  intro x y
  simp only [upd, Matrix.add_apply, vecMulVec_apply, h x y, mul_comm (s x) (s y)]

private lemma interlace {R : Mat (Fin n)} (h : Sym R) (hn : k < n) (t : ℝ)
    (s : Fin n → ℝ) (prev : 0 < k ∧ eig R k ≤ t) : eig (upd R s) (k+1) ≤ t := by
  cases k with
  | zero => exact (Nat.lt_irrefl _ prev.1).elim
  | succ j =>
    have h0 := (spectral j n (Nat.lt_of_succ_lt hn) R h t).mp prev.2
    apply (spectral _ n hn _ (upd_sym h s) t).mpr
    apply DescentAux.restore (w := s) (δ := -1)
    have eq : DescentAux.reduce (-(upd R s)) s (-1) = -R := by
      simp only [DescentAux.reduce, upd, inv_neg, inv_one, neg_smul, one_smul]
      abel
    rw [eq]
    exact h0

/-- At a trial level t, interlacing covers all but the interval between
the eigenvalue of interest and its predecessor. There the system is exact. -/
theorem atThreshold {R : Mat (Fin n)} (h : Sym R) (hn : k < n) (t : ℝ)
    (s : Fin n → ℝ) :
    eig (upd R s) (k+1) ≤ t ↔
      eig R (k+1) ≤ t ∧ ((0 < k ∧ eig R k ≤ t) ∨
        ∃ y, shift (-R) t *ᵥ y = s ∧ y ⬝ᵥ s ≤ 1) := by
  by_cases prev : 0 < k ∧ eig R k ≤ t
  · have ht := interlace h hn t s prev
    exact ⟨fun _ => ⟨(updateMonotone _ _ (Nat.succ_pos _) hn _ h s).trans ht,
      Or.inl prev⟩, fun _ => ht⟩
  have eq : shift (-(upd R s)) t = shift (-R) t - vecMulVec s s := by
    rw [shift, shift, upd, neg_add, sub_eq_add_neg, add_right_comm]
  have main (ht : eig R (k+1) ≤ t) : eig (upd R s) (k+1) ≤ t ↔
      ∃ y, shift (-R) t *ᵥ y = s ∧ y ⬝ᵥ s ≤ 1 := by
    rw [spectral _ _ hn _ (upd_sym h s) t, eq]
    exact inertia (shifted_sym h t) ((spectral _ _ hn _ h t).mp ht) (filled_of_gap h hn t prev) s
  constructor
  · intro hu
    have ht := (updateMonotone _ _ (Nat.succ_pos _) hn _ h s).trans hu
    exact ⟨ht, Or.inr ((main ht).mp hu)⟩
  · rintro ⟨ht,he⟩
    exact (main ht).mpr (he.resolve_left prev)

/-- The exact test for the minimum over sign vectors. -/
theorem minimumTest {R : Mat (Fin n)} (h : Sym R) (hn : k < n) (t : ℝ) :
    best R (k+1) ≤ t ↔
      eig R (k+1) ≤ t ∧ ((0 < k ∧ eig R k ≤ t) ∨
        ∃ s y, Signs s ∧ shift (-R) t *ᵥ y = s ∧ y ⬝ᵥ s ≤ 1) := by
  obtain ⟨⟨a,ha⟩, least⟩ := minimum n R (k+1)
  change eig (sw R a.val) (k+1) = best R (k+1) at ha
  rw [(switching n R h a.val a.property).2] at ha
  constructor
  · intro hm
    obtain ⟨ht,he⟩ := (atThreshold h hn t a.val).mp (ha.trans_le hm)
    refine ⟨ht, he.imp_right ?_⟩
    rintro ⟨y,hy⟩
    exact ⟨a.val,y,a.property,hy⟩
  · rintro ⟨ht, hprev | ⟨s,y,hs,he⟩⟩
    · exact ha.symm.trans_le (interlace h hn t a.val hprev)
    · have hl : best R (k+1) ≤ eig (sw R s) (k+1) := least ⟨⟨s, hs⟩, rfl⟩
      rw [(switching n R h s hs).2] at hl
      exact hl.trans ((atThreshold h hn t s).mpr ⟨ht, Or.inr ⟨y,he⟩⟩)

#print axioms atThreshold
#print axioms minimumTest
end Threshold
