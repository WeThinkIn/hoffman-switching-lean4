import HoffmanDefs

/-! A scalar Schur step for finite palettes. Both the original and the corrected
matrix have the same index type, even if a test uses a label several times. -/

noncomputable section
open Matrix
open scoped Classical
namespace Hoffman
namespace DescentAux

variable {X Y I : Type} {k : ℕ}

def reduce (G : Mat X) (w : X → ℝ) (δ : ℝ) : Mat X :=
  G - δ⁻¹ • vecMulVec w w

lemma q_reduce [Fintype X] (G : Mat X) (w : X → ℝ) (δ : ℝ) (z : X → ℝ) :
    q (reduce G w δ) z = q G z - δ⁻¹ * (z ⬝ᵥ w) ^ 2 := by
  unfold q reduce
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_mulVec z (vecMulVec w w), vecMul_vecMulVec, smul_dotProduct,
    dotProduct_comm w z, smul_eq_mul, smul_eq_mul, sq]

lemma q_shift [Fintype X] [DecidableEq X] (G : Mat X) (c : ℝ) (z : X → ℝ) :
    q (shift G c) z = q G z + c * (z ⬝ᵥ z) := by
  unfold q shift
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

lemma raiseShift [Fintype X] [DecidableEq X] {G : Mat X} {c C : ℝ}
    (h : NegLe (shift G c) k) (hc : c ≤ C) : NegLe (shift G C) k := by
  intro V
  obtain ⟨u, hu, hq⟩ := h V
  refine ⟨u, hu, hq.trans ?_⟩
  rw [q_shift, q_shift]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hc
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)) _

lemma psd_negLe [Fintype X] {G : Mat X} (h : PSD G) : NegLe G k := by
  intro V
  exact ⟨1, one_ne_zero, h _⟩

lemma negLe_zero [Fintype X] {G : Mat X} (h : NegLe G 0) : PSD G := by
  intro v
  let V : (Fin 1 → ℝ) →ₗ[ℝ] (X → ℝ) := (LinearMap.proj 0).smulRight v
  obtain ⟨u, hu, hq⟩ := h V
  have h0 : u 0 ≠ 0 := by
    intro he
    exact hu (funext fun i => (congrArg u (show i = 0 by omega)).trans he)
  change 0 ≤ (u 0 • v) ⬝ᵥ G *ᵥ (u 0 • v) at hq
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq] at hq
  exact nonneg_of_mul_nonneg_right hq (sq_pos_of_ne_zero h0)

/-- The preimage of the hyperplane perpendicular to w has codimension at most one. -/
lemma restore [Fintype X] [DecidableEq X] {G : Mat X} {c δ : ℝ} {w : X → ℝ}
    (h : NegLe (shift (reduce G w δ) c) k) : NegLe (shift G c) (k+1) := by
  intro V
  let L : (Fin (k+1+1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => V u ⬝ᵥ w
      map_add' := by intros; rw [map_add, add_dotProduct]
      map_smul' := by intros; rw [map_smul, smul_dotProduct]; rfl }
  have hdim : Module.finrank ℝ (Fin (k+1) → ℝ) ≤ Module.finrank ℝ (LinearMap.ker L) := by
    have hsum := L.finrank_range_add_finrank_ker
    have hr := (LinearMap.range L).finrank_le
    simp only [Module.finrank_pi, Fintype.card_fin, Module.finrank_self] at hsum hr ⊢
    omega
  obtain ⟨e, he⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨u, hu, hq⟩ := h (V.comp ((LinearMap.ker L).subtype.comp e))
  refine ⟨(e u).val, fun hz => hu (he (Subtype.ext (by simpa using hz))), ?_⟩
  have hw : V (e u).val ⬝ᵥ w = 0 := (e u).property
  change 0 ≤ q (shift (reduce G w δ) c) (V (e u).val) at hq
  simpa only [q_shift, q_reduce, hw, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] using hq

lemma blockEnergy [Fintype I] [Fintype Y] (A : Mat I) (B : Matrix Y I ℝ) (C : Mat Y)
    (v : I → ℝ) (z : Y → ℝ) (t : ℝ) :
    q (fromBlocks A Bᵀ B C) (Sum.elim (t • v) z) =
      t ^ 2 * q A v + 2 * t * (z ⬝ᵥ B *ᵥ v) + q C z := by
  unfold q
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  change (t • v) ⬝ᵥ (A *ᵥ (t • v) + Bᵀ *ᵥ z) +
    z ⬝ᵥ (B *ᵥ (t • v) + C *ᵥ z) = _
  simp only [dotProduct_add, mulVec_smul, smul_dotProduct, dotProduct_smul,
    dotProduct_transpose_mulVec, smul_eq_mul]
  ring

lemma squareStep (δ p a : ℝ) (hd : δ ≠ 0) :
    (a - p * δ⁻¹) ^ 2 * δ + 2 * (a - p * δ⁻¹) * p = δ * a ^ 2 - δ⁻¹ * p ^ 2 := by
  calc
    _ = δ * a ^ 2 - δ⁻¹ * p ^ 2 + (δ * δ⁻¹ - 1) * (p ^ 2 * δ⁻¹ - 2 * a * p) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hd, sub_self, zero_mul, add_zero]

/-- Split off a negative vector in the first block, then test the second block. -/
lemma lowerIndex [Fintype I] [Fintype Y] (A : Mat I) (B : Matrix Y I ℝ) (C : Mat Y)
    (v : I → ℝ) (hd : q A v < 0) (ht : NegLe (fromBlocks A Bᵀ B C) (k+1)) :
    NegLe (reduce C (B *ᵥ v) (q A v)) k := by
  intro V
  let tail : (Fin (k+1+1) → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ) :=
    { toFun := fun u i => u i.succ
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let Z := V.comp tail
  let t : (Fin (k+1+1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => u 0 - (Z u ⬝ᵥ B *ᵥ v) * (q A v)⁻¹
      map_add' := by
        intro x y
        rw [Pi.add_apply, map_add, add_dotProduct, add_mul]; ring
      map_smul' := by
        intro r x
        simp only [Pi.smul_apply, map_smul, smul_dotProduct, RingHom.id_apply, smul_eq_mul]
        ring }
  let W : (Fin (k+1+1) → ℝ) →ₗ[ℝ] (I ⊕ Y → ℝ) :=
    { toFun := fun u => Sum.elim (t u • v) (Z u)
      map_add' := by
        intro x y
        rw [map_add, map_add, add_smul]
        funext j; cases j <;> rfl
      map_smul' := by
        intro r x
        rw [map_smul, map_smul, smul_assoc]
        funext j; cases j <;> rfl }
  obtain ⟨u, hu, hq⟩ := ht W
  have he : q (fromBlocks A Bᵀ B C) (W u) =
      q A v * (u 0) ^ 2 + q (reduce C (B *ᵥ v) (q A v)) (Z u) := by
    change q _ (Sum.elim (t u • v) (Z u)) = _
    rw [blockEnergy, q_reduce]
    change (u 0 - (Z u ⬝ᵥ B *ᵥ v) * (q A v)⁻¹) ^ 2 * q A v +
      2 * (u 0 - (Z u ⬝ᵥ B *ᵥ v) * (q A v)⁻¹) * (Z u ⬝ᵥ B *ᵥ v) + _ = _
    rw [squareStep _ _ _ hd.ne]
    ring
  rw [he] at hq
  refine ⟨tail u, ?_, ?_⟩
  · intro hz
    have h0 : Z u = 0 := by simp [Z, hz]
    rw [h0, show q (reduce C (B *ᵥ v) (q A v)) 0 = 0 by simp [q], add_zero] at hq
    have hu0 : u 0 = 0 := by
      by_contra hne
      exact (mul_neg_of_neg_of_pos hd (sq_pos_of_ne_zero hne)).not_ge hq
    apply hu
    funext i
    exact Fin.cases hu0 (fun j => congrFun hz j) i
  · exact hq.trans (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hd.le (sq_nonneg (u 0))))

lemma testStep [Fintype I] {G : Mat X} (hs : Sym G) (f : I → X) (v : I → ℝ)
    (hd : q (G.submatrix f f) v < 0) {N b : ℕ} (hi : Fintype.card I ≤ b)
    (ht : Tests G (k+1) (b+N)) :
    Tests (reduce G ((G.submatrix id f) *ᵥ v) (q (G.submatrix f f) v)) k N := by
  intro Y inst hy g
  have h := ht (I ⊕ Y) (by rw [Fintype.card_sum]; exact Nat.add_le_add hi hy) (Sum.elim f g)
  have hblock : G.submatrix (Sum.elim f g) (Sum.elim f g) =
      fromBlocks (G.submatrix f f) (G.submatrix g f)ᵀ (G.submatrix g f) (G.submatrix g g) := by
    ext i j
    cases i <;> cases j <;> first | rfl | exact hs _ _
  rw [hblock] at h
  exact lowerIndex _ _ _ v hd h

/-- It suffices to check ordered tests, since a relabelling preserves energy. -/
lemma shortOfFin {G : Mat X} {b : ℕ}
    (h : ∀ m ≤ b, ∀ f : Fin m → X, PSD (G.submatrix f f)) : ShortPSD G b := by
  intro Y inst hy g v
  let e := (Fintype.equivFin Y).symm
  have ht := h _ hy (g ∘ e) (v ∘ e)
  change 0 ≤ (v ∘ e) ⬝ᵥ (G.submatrix g g).submatrix e e *ᵥ (v ∘ e) at ht
  rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    comp_equiv_dotProduct_comp_equiv] at ht
  exact ht

variable {d b : ℕ} {E : Finset ℝ}

/-- A bounded array over the original alphabet. -/
abbrev Code (b : ℕ) (E : Finset ℝ) :=
  Σ m : Fin (b+1), Fin m.val → Fin m.val → ↥E

namespace Code

def mat (p : Code b E) : Mat (Fin p.1.val) := of fun i j => (p.2 i j).val

def vec (p : Code b E) : Fin p.1.val → ℝ :=
  if h : ∃ v, q (mat p) v < 0 then Classical.choose h else 0

def energy (p : Code b E) := q (mat p) (vec p)

lemma negative (p : Code b E) (h : ¬ PSD (mat p)) : energy p < 0 := by
  have hex : ∃ v, q (mat p) v < 0 := by
    by_contra hn
    exact h fun v => le_of_not_gt fun hv => hn ⟨v, hv⟩
  unfold energy vec
  rw [dif_pos hex]
  exact Classical.choose_spec hex

abbrev Row (p : Code b E) := Fin p.1.val → ↥E

def eval (p : Code b E) (u : Row p) : ℝ := (fun i => (u i).val) ⬝ᵥ vec p

def corr (p : Code b E) (u v : Row p) := (energy p)⁻¹ * (eval p u * eval p v)

def alphabet (p : Code b E) : Finset ℝ :=
  Finset.univ.image fun t : ↥E × Row p × Row p => t.1.val - corr p t.2.1 t.2.2

def count (d : ℕ) (p : Code b E) := Fintype.card (Fin d × Row p)

lemma palette (p : Code b E) {G : Mat X} (h : Palette d E G) (f : Fin p.1.val → X) :
    Palette (count d p) (alphabet p)
      (reduce G ((G.submatrix id f) *ᵥ vec p) (energy p)) := by
  obtain ⟨τ, a, hs, hm, hp⟩ := h
  let row : X → Row p := fun x i => ⟨G x (f i), hm _ _⟩
  let e := Fintype.equivFin (Fin d × Row p)
  let A : Mat (Fin d × Row p) := of fun s t => a s.1 t.1 - corr p s.2 t.2
  refine ⟨fun x => e (τ x, row x), A.submatrix e.symm e.symm, ?_, ?_, ?_⟩
  · intro x y
    change G x y - corr p (row x) (row y) = G y x - corr p (row y) (row x)
    unfold corr
    rw [hs x y, mul_comm (eval p (row x))]
  · intro x y
    exact Finset.mem_image.mpr ⟨(⟨G x y, hm _ _⟩, row x, row y), Finset.mem_univ _, rfl⟩
  · intro x y hxy
    change Pair (A (e.symm (e (τ x, row x))) (e.symm (e (τ y, row y)))) _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change Pair (a (τ x) (τ y) - corr p (row x) (row y))
      (G x y - corr p (row x) (row y))
    rcases hp x y hxy with h0 | h1
    · exact Or.inl (congrArg (· - corr p (row x) (row y)) h0)
    · right; rw [h1]; ring

end Code

lemma failure {G : Mat X} (hp : Palette d E G) (hf : ¬ ShortPSD G b) :
    ∃ (p : Code b E) (f : Fin p.1.val → X), G.submatrix f f = p.mat ∧ p.energy < 0 := by
  obtain ⟨τ, a, _, hm, _⟩ := hp
  by_contra hn
  apply hf
  apply shortOfFin
  intro m hmb f
  let p : Code b E := ⟨⟨m, Nat.lt_succ_of_le hmb⟩, fun i j => ⟨G (f i) (f j), hm _ _⟩⟩
  by_contra hbad
  exact hn ⟨p, f, rfl, p.negative hbad⟩

lemma successor (base : BaseLaw) (ih : LocalLaw k) : LocalLaw (k+1) := by
  intro d E
  obtain ⟨b, c₀, hc₀, hb⟩ := base d E
  choose n c hc step using fun p : Code b E => ih (p.count d) p.alphabet
  let N := ∑ p, n p
  let C := c₀ + ∑ p, c p
  have hbase : c₀ ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hc p)
  refine ⟨b + N, C, hc₀.trans hbase, ?_⟩
  intro X inst dec G hp ht
  by_cases h : ShortPSD G b
  · exact raiseShift (psd_negLe (hb X G hp h)) hbase
  obtain ⟨p, f, he, hd⟩ := failure hp h
  have hneg : q (G.submatrix f f) p.vec < 0 := by rw [he]; exact hd
  have hs : Sym G := by obtain ⟨_, _, hG⟩ := hp; exact hG.1
  have hcard : Fintype.card (Fin p.1.val) ≤ b := by
    rw [Fintype.card_fin]; exact Nat.le_of_lt_succ p.1.isLt
  have htests := testStep hs f p.vec hneg hcard ht
  rw [he] at htests
  have hn : n p ≤ N := Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ p)
  have hC : c p ≤ C := (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ p)).trans
    (le_add_of_nonneg_left hc₀)
  apply raiseShift _ hC
  apply restore (w := (G.submatrix id f) *ᵥ p.vec) (δ := p.energy)
  apply step p X _ (p.palette hp f)
  intro Y fy hy g
  exact htests Y (hy.trans hn) g

end DescentAux

open DescentAux in
/-- Finite-palette descent from local positivity to bounded negative index. -/
theorem descent : Hoffman.BaseLaw → ∀ k : ℕ, Hoffman.LocalLaw k := by
  intro base k
  induction k with
  | zero =>
    intro d E
    obtain ⟨N, c, hc, hb⟩ := base d E
    refine ⟨N, c, hc, ?_⟩
    intro X inst dec G hp ht
    apply psd_negLe (hb X G hp ?_)
    intro Y fy hy f
    exact negLe_zero (ht Y hy f)
  | succ k ih => exact successor base ih

end Hoffman

