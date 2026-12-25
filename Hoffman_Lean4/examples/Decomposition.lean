import GoalRoot

/-!
An additional consequence of the local argument. Retain the matrix that
fits the representative columns, and keep every eliminated direction.
This file is an independent client of the checked library.
-/
open Hoffman Matrix Finset Hoffman.ProfilesAux Hoffman.DescentAux
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace Decomposition

variable {X : Type} [Fintype X] {G : Mat X} {k D : ℕ} {c : ℝ}

/-- The error has bounded support and bounded absolute sum in each row. -/
def Small (D : ℕ) (c : ℝ) (E : Mat X) : Prop :=
  Sym E ∧ ∀ x, (univ.filter fun y => E x y ≠ 0).card ≤ D ∧ ∑ y, |E x y| ≤ c

/-- At most k negative rank-one terms. Zero vectors are allowed as padding. -/
def Split (k D : ℕ) (c : ℝ) (G : Mat X) : Prop :=
  ∃ (P E : Mat X) (v : Fin k → X → ℝ), Sym P ∧ PSD P ∧ Small D c E ∧
    G = P - (∑ j, vecMulVec (v j) (v j)) + E

private theorem larger {D' : ℕ} {c' : ℝ} (h : Split k D c G)
    (hd : D ≤ D') (hc : c ≤ c') : Split k D' c' G := by
  obtain ⟨P,E,v,hs,hp,⟨he,rows⟩,hg⟩ := h
  exact ⟨P,E,v,hs,hp,⟨he,fun x => ⟨(rows x).1.trans hd, (rows x).2.trans hc⟩⟩,hg⟩

private theorem addDirection (w : X → ℝ) (δ : ℝ) (hd : δ < 0)
    (h : Split k D c (reduce G w δ)) : Split (k+1) D c G := by
  obtain ⟨P,E,v,hs,hp,he,hg⟩ := h
  let z := Real.sqrt (-δ⁻¹) • w
  have hz : vecMulVec z z = (-δ⁻¹) • vecMulVec w w := by
    ext x y
    change (Real.sqrt (-δ⁻¹) * w x) * (Real.sqrt (-δ⁻¹) * w y) =
      -δ⁻¹ * (w x * w y)
    have hr := Real.sq_sqrt (neg_nonneg.mpr (inv_nonpos.mpr hd.le))
    linear_combination w x * w y * hr
  refine ⟨P, E, Fin.cons z v, hs, hp, he, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, hz, neg_smul]
  unfold reduce at hg
  rw [sub_eq_iff_eq_add.mp hg]
  abel

private theorem endStep {M : ℕ} {P : Mat X} (hs : Sym G) (ht : Sym P) (hp : PSD P)
    (hg : ∀ x y, |G x y| ≤ (M : ℝ)) (hb : ∀ x y, |P x y| ≤ (M : ℝ))
    (bad : ∀ x, (univ.filter fun y => G x y ≠ P x y).card ≤ D) :
    Split k D ((D : ℝ) * (M + (M : ℝ))) G := by
  refine ⟨P, G - P, fun _ => 0, ht, hp, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    simp only [Matrix.sub_apply, hs i j, ht i j]
  · intro x
    constructor
    · simpa only [Matrix.sub_apply, sub_ne_zero] using bad x
    · simpa only [Matrix.sub_apply, abs_sub_comm] using rowBound hg hb x (bad x)
  · simp

/-- Keep the sparse residual before bounding its quadratic form. -/
private theorem base (d : ℕ) (E : Finset ℝ) :
    ∃ (b D : ℕ) (c : ℝ), 0 ≤ c ∧
    ∀ (X : Type) [Fintype X] (G : Mat X), Palette d E G → ShortPSD G b →
      ∀ j, Split j D c G := by
  obtain ⟨M, hM⟩ := exists_nat_gt (∑ e ∈ E, |e|)
  have bound (e : ℝ) (he : e ∈ E) : |e| ≤ (M : ℝ) :=
    le_trans (single_le_sum (f := fun t => |t|) (fun _ _ => abs_nonneg _) he) hM.le
  obtain ⟨N, hmax, amax, build⟩ :=
    Hoffman.anchors cloud rounding d E (Eff.fitSize M)
  let count (i j : ℕ) := d * (E.card + 1) ^ (Eff.profile M i + 1) * Eff.ramSize j
  let D := (range (amax+1)).sup fun i => (range (hmax+1)).sup (count i)
  refine ⟨N, D, (D : ℝ) * (M + (M : ℝ)), by positivity, ?_⟩
  intro X _ G pal short k
  obtain ⟨τ,a,g⟩ := pal
  obtain ⟨h, K, i, Z, fZ, σ, U, H, A, hh, hk, hi, hA, C, hH, anch⟩ :=
    build X τ a G g short
  obtain ⟨P,F⟩ := Eff.fitting M i (X ⊕ Z) H _ A C.sym
    (fun y => (le_abs_self _).trans (bound _ (C.entries y y))) hA hH anch
  have hD : count i h ≤ D := by
    exact (le_sup (f := count i) (mem_range.mpr (Nat.lt_succ_of_le hh))).trans
      (le_sup (f := fun a => (range (hmax+1)).sup (count a))
        (mem_range.mpr (Nat.lt_succ_of_le hi)))
  refine endStep (P := P.submatrix Sum.inl Sum.inl) g.1
    (fun x y => F.sym (.inl x) (.inl y)) (origPSD F.psd)
    (fun x y => bound _ (g.2.1 x y)) (fun x y => F.bound (.inl x) (.inl y)) ?_
  intro x
  exact (sparse g C hk F (fun S t => Eff.twoColors h X G S t g.1) x).trans hD

/-- A uniform sparse decomposition for arbitrary finite real alphabets. -/
theorem finiteAlphabet (k d : ℕ) (E : Finset ℝ) :
    ∃ (N D : ℕ) (c : ℝ), 0 ≤ c ∧
    ∀ (X : Type) [Fintype X] (G : Mat X), Palette d E G → Tests G k N → Split k D c G := by
  induction k generalizing d E with
  | zero =>
    obtain ⟨b,D,c,hc,hb⟩ := base d E
    refine ⟨b,D,c,hc,?_⟩
    intro X _ G pal ht
    exact hb X G pal (fun Y _ hy f => negLe_zero (ht Y hy f)) 0
  | succ k ih =>
    obtain ⟨b,D,c,hc,hb⟩ := base d E
    choose n m a ha step using fun p : Code b E => ih (p.count d) p.alphabet
    let N := ∑ p, n p
    let M := D + ∑ p, m p
    let C := c + ∑ p, a p
    have hbC : c ≤ C := le_add_of_nonneg_right (sum_nonneg fun p _ => ha p)
    refine ⟨b + N, M, C, hc.trans hbC, ?_⟩
    intro X _ G hp ht
    by_cases h : ShortPSD G b
    · exact larger (hb X G hp h (k+1)) (Nat.le_add_right _ _) hbC
    obtain ⟨p, f, he, hd⟩ := failure hp h
    have hn : n p ≤ N := single_le_sum (fun i _ => Nat.zero_le (n i)) (mem_univ p)
    have hm : m p ≤ M :=
      (single_le_sum (fun i _ => Nat.zero_le (m i)) (mem_univ p)).trans (Nat.le_add_left _ _)
    have hC : a p ≤ C := (single_le_sum (fun i _ => ha i) (mem_univ p)).trans
      (le_add_of_nonneg_left hc)
    have hneg : q (G.submatrix f f) p.vec < 0 := by rw [he]; exact hd
    have hs : Sym G := by obtain ⟨_, _, hG⟩ := hp; exact hG.1
    have hcard : Fintype.card (Fin p.1.val) ≤ b := by
      rw [Fintype.card_fin]; exact Nat.le_of_lt_succ p.1.isLt
    have smaller := testStep hs f p.vec hneg hcard ht
    rw [he] at smaller
    apply addDirection ((G.submatrix id f) *ᵥ p.vec) p.energy hd
    apply larger _ hm hC
    apply step p X _ (p.palette hp f)
    exact fun Y _ hy g => smaller Y (hy.trans hn) g

#print axioms finiteAlphabet


open Hoffman.Eff

private theorem gridBase (d M p : ℕ) (hp : 1 ≤ p) (hpM : p ≤ M)
    (pal : Palette d (grid M p) G) (short : ShortPSD G (baseN d M)) (j : ℕ) :
    Split j (baseC d M) (baseC d M) G := by
  have build := Eff.anchors (Eff.cloud gridFacts)
    (Eff.rounding gridFacts (stability (gap gridFacts witness)))
  obtain ⟨hcard, _, bound⟩ := gridFacts M p hp hpM
  obtain ⟨τ,a,g⟩ := pal
  obtain ⟨l, Z, fZ, σ, U, H, A, hk, hA, C, hH, anch⟩ :=
    build d M p hp hpM X τ a G g short
  obtain ⟨P,F⟩ := fitting M (cap d (scale d M l.val)) (X ⊕ Z) H _ A C.sym
    (fun y => (le_abs_self _).trans (bound _ (C.entries y y))) hA hH anch
  have hD : baseD d M ≤ baseC d M := by
    apply Nat.le_mul_of_pos_right
    omega
  refine larger ?_ hD (le_of_eq (show
    (baseD d M : ℝ) * (M + (M : ℝ)) = (baseC d M : ℝ) by
      rw [baseC, Nat.cast_mul, Nat.cast_add]))
  refine endStep (P := P.submatrix Sum.inl Sum.inl) g.1
    (fun x y => F.sym (.inl x) (.inl y)) (origPSD F.psd)
    (fun x y => bound _ (g.2.1 x y)) (fun x y => F.bound (.inl x) (.inl y)) ?_
  intro x
  apply (sparse g C hk F (fun S r => twoColors (scale d M (l.val+1)) X G S r g.1) x).trans
  calc
    _ ≤ badCount d M l.val := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.succ_le_succ hcard) _))
    _ ≤ baseD d M := Finset.le_sup (f := badCount d M) (Finset.mem_range.mpr l.isLt)

/-- On a rational grid the very same N and c work. In particular c also
bounds the number of error positions in each row. -/
theorem onGrid (k d M p : ℕ) (hp : 1 ≤ p) (hpM : p ≤ M)
    (pal : Palette d (grid M p) G) (tests : Tests G k (levels k d M).1) :
    Split k (levels k d M).2 (levels k d M).2 G := by
  induction k generalizing d M p G with
  | zero =>
    rw [levels] at tests ⊢
    apply gridBase d M p hp hpM pal
    intro Y fy hy f
    exact negLe_zero (tests Y hy f)
  | succ k ih =>
    let b := baseN d M
    let r := levels k (typesNext d M b) (gridNext M b)
    rw [levels] at tests ⊢
    change Tests G (k+1) (b + r.1) at tests
    change Split (k+1) (max (baseC d M) r.2) (↑(max (baseC d M) r.2) : ℝ) G
    by_cases h : ShortPSD G b
    · exact larger (gridBase d M p hp hpM pal h _) (le_max_left _ _)
        (Nat.cast_le.mpr (le_max_left _ _))
    obtain ⟨I, fi, hi, f, bad⟩ : ∃ (I : Type) (fi : Fintype I),
        Fintype.card I ≤ b ∧ ∃ f : I → X, ¬ PSD (G.submatrix f f) := by
      by_contra hn
      apply h
      intro I fi hi f
      exact Classical.byContradiction fun bad => hn ⟨I, fi, hi, f, bad⟩
    obtain ⟨τ, a, typed⟩ := pal
    have hs := typed.1
    have entries := typed.2.1
    obtain ⟨v, hv, he⟩ := gap gridFacts witness b M p hp hpM I hi (G.submatrix f f)
      (fun i j => hs (f i) (f j)) (fun i j => entries (f i) (f j)) bad
    let x := fun i => (v i : ℝ)
    have hd : q (G.submatrix f f) x < 0 := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg p) hn)) (he.trans_lt neg_one_lt_zero)
    obtain ⟨p', hp', hpM', mem⟩ := newGrid gridFacts b M p hp hpM X I hi G f v entries hv hd
    have refined := newTypes gridFacts d M p b hp hpM X I hi G f x (q (G.submatrix f f) x)
      (grid (gridNext M b) p') ⟨τ, a, typed⟩ mem
    have smaller := testStep (N := r.1) hs f x hd hi tests
    have split := ih _ _ p' hp' hpM' refined smaller
    exact larger (addDirection _ _ hd split) (le_max_right _ _)
       (Nat.cast_le.mpr (le_max_right _ _))

#print axioms onGrid

omit [Fintype X] in
/-- Coordinate tests with no repetitions give precisely the same hypothesis.
The collection map can have a kernel, so the nonzero input belongs to the
coefficient space in the definition of NegLe. -/
theorem principalTests {N : ℕ} :
    Tests G k N ↔ ∀ S : Finset X, S.card ≤ N →
      NegLe (G.submatrix (fun x : ↥S => x.val) (fun x : ↥S => x.val)) k := by
  refine ⟨fun h S hS => h (↥S) (by simpa using hS) _, ?_⟩
  intro h Y _ hY f V
  let S := univ.image f
  let g : ↥S → X := Subtype.val
  let p : Y → ↥S := fun y => ⟨f y, mem_image_of_mem f (mem_univ y)⟩
  have hS : S.card ≤ N := card_image_le.trans (by simpa using hY)
  obtain ⟨u, hu, hq⟩ := h S hS ((CompressAux.collect p).comp V)
  refine ⟨u, hu, ?_⟩
  change 0 ≤ q ((G.submatrix g g).submatrix p p) (V u)
  rw [CompressAux.collect_q]
  exact hq

/-- The decomposition also proves the inertia conclusion directly, since the
error is absorbed by the shift on the orthogonal complement of the k vectors. -/
theorem forcesShift [DecidableEq X] (h : Split k D c G) : NegLe (shift G c) k := by
  obtain ⟨P,E,v,_,hp,⟨hs,rows⟩,hg⟩ := h
  intro V
  let F : (X → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x j => v j ⬝ᵥ x
      map_add' := by intro x y; ext j; exact dotProduct_add _ _ _
      map_smul' := by intro r x; ext j; exact dotProduct_smul _ _ _ }
  have hker : LinearMap.ker (F.comp V) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have orth (j : Fin k) : v j ⬝ᵥ V u = 0 :=
    congrFun (LinearMap.mem_ker.mp hu) j
  have gone : (∑ j, vecMulVec (v j) (v j)) *ᵥ V u = 0 := by
    rw [sum_mulVec]
    exact sum_eq_zero fun j _ => by rw [vecMulVec_mulVec, orth, MulOpposite.op_zero, zero_smul]
  have he := rowEnergy (R := -E) (c := c)
    (fun x y => by simp [hs x y]) (fun x => by simpa using (rows x).2) (V u)
  have hP := hp (V u)
  refine ⟨u, hne, ?_⟩
  rw [hg, q_shift]
  rw [q, add_mulVec, sub_mulVec, gone, sub_zero, dotProduct_add]
  rw [q, neg_mulVec, dotProduct_neg] at he
  unfold q at hP
  linarith

#print axioms principalTests
#print axioms forcesShift
end Decomposition

