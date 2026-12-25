import HoffmanDefs

/-! A triangular family forces a large strictly negative subspace.
The columns of differences here have no denominator, so the diagonal
of the triangular matrix is twice the common sample size. -/

noncomputable section
open Matrix Finset
namespace Hoffman
namespace ObstructionAux

variable {d : ℕ} {X : Type} [Fintype X]

lemma energy_nn {I : Type} [Fintype I] (v : I → ℝ) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma l1_sq (v : Fin d → ℝ) : (∑ i, |v i|) ^ 2 ≤ d * (v ⬝ᵥ v) := by
  simpa [dotProduct, sq_abs, sq] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d => (1 : ℝ)) (fun i => |v i|)

/-- Forward substitution with a common upper bound for all earlier indices. -/
lemma forward (L : Mat (Fin d)) (b : ℝ) (hd : ∀ i, L i i = b)
    (hu : ∀ i j, i < j → L i j = 0) (hb : ∀ i j, |L i j| ≤ b)
    (v : Fin d → ℝ) (h : ℕ) (i : Fin d) (hi : i.val < h) :
    |b * v i| ≤ ((d : ℝ) + 1)^h * ∑ j, |(L *ᵥ v) j| := by
  induction h generalizing i with
  | zero => omega
  | succ h ih =>
    let S := ∑ j, |(L *ᵥ v) j|
    let B := ((d : ℝ) + 1)^h * S
    have hs : 0 ≤ S := sum_nonneg fun j _ => abs_nonneg _
    have hsB : S ≤ B := le_mul_of_one_le_left hs (one_le_pow₀ (by simp))
    have hB := hs.trans hsB
    let f := fun j => L i j * v j
    have ht : |∑ j ∈ univ.erase i, f j| ≤ (d : ℝ) * B := by
      refine (abs_sum_le_sum_abs f _).trans ?_
      calc
        _ ≤ ∑ _j ∈ univ.erase i, B := by
          apply sum_le_sum
          intro j hj
          rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with hj' | hj'
          · dsimp [f]
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right ((hb i j).trans (le_abs_self b)) (abs_nonneg _)).trans
              (by rw [← abs_mul]; exact ih j (by omega))
          · simpa [f, hu i j hj'] using hB
        _ ≤ ∑ _j : Fin d, B := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; exact hB)
        _ = _ := by simp
    have he : b * v i = (L *ᵥ v) i - ∑ j ∈ univ.erase i, f j := by
      apply eq_sub_of_add_eq
      rw [← hd i]
      exact add_sum_erase univ f (mem_univ i)
    have hw : |(L *ᵥ v) i| ≤ S := single_le_sum (f := fun j => |(L *ᵥ v) j|)
      (fun j _ => abs_nonneg _) (mem_univ i)
    rw [he]
    refine (abs_sub _ _).trans ((add_le_add (hw.trans hsB) ht).trans ?_)
    change B + d * B ≤ ((d : ℝ) + 1)^(h+1) * S
    dsimp [B]
    rw [pow_succ]
    exact le_of_eq (by ring)

def loss (d : ℕ) : ℝ := d * (((d : ℝ) + 1)^d)^2 * d

lemma triangular (L : Mat (Fin d)) (b : ℝ) (hd : ∀ i, L i i = b)
    (hu : ∀ i j, i < j → L i j = 0) (hb : ∀ i j, |L i j| ≤ b)
    (v : Fin d → ℝ) :
    b^2 * (v ⬝ᵥ v) ≤ loss d * ((L *ᵥ v) ⬝ᵥ (L *ᵥ v)) := by
  let w := L *ᵥ v
  let C := ((d : ℝ) + 1)^d
  calc
    _ = ∑ i, (b * v i)^2 := by simp only [dotProduct, mul_pow, mul_sum, ← pow_two]
    _ ≤ ∑ _i : Fin d, (C * ∑ j, |w j|)^2 := by
      apply sum_le_sum
      intro i _
      rw [← sq_abs (b * v i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (forward L b hd hu hb v d i i.isLt) _
    _ = (d : ℝ) * C^2 * (∑ j, |w j|)^2 := by simp [mul_pow, mul_assoc]
    _ ≤ (d : ℝ) * C^2 * (d * (w ⬝ᵥ w)) := mul_le_mul_of_nonneg_left (l1_sq w) (by positivity)
    _ = _ := by rw [← mul_assoc]; rfl

/-- Unnormalized difference of selected indicators. -/
def contrast [DecidableEq X] (P N : Finset X) (y : X) : ℝ :=
  (if y ∈ P then 1 else 0) - (if y ∈ N then 1 else 0)

variable [DecidableEq X]

lemma pairing (P N : Finset X) (f : X → ℝ) :
    ∑ y, f y * contrast P N y = (∑ y ∈ P, f y) - ∑ y ∈ N, f y := by
  simp [contrast, mul_sub, sum_sub_distrib]

lemma contrast_sq (P N : Finset X) :
    ∑ y, (contrast P N y)^2 ≤ (P.card : ℝ) + N.card := by
  calc
    _ ≤ ∑ y : X, ((if y ∈ P then 1 else 0 : ℝ) + (if y ∈ N then 1 else 0 : ℝ)) := by
      apply sum_le_sum
      intro y _
      by_cases hp : y ∈ P <;> by_cases hn : y ∈ N <;> norm_num [contrast, hp, hn]
    _ = _ := by simp [sum_add_distrib]

omit [Fintype X] [DecidableEq X] in
lemma sign_abs {R : Mat X} (hr : Signed R) (x y : X) : |R x y| = 1 := by
  rcases hr x y with h | h <;> simp [h]

omit [Fintype X] [DecidableEq X] in
lemma sign_sum {R : Mat X} (hr : Signed R) (x : X) (U : Finset X) :
    |∑ y ∈ U, R x y| ≤ (U.card : ℝ) := by
  exact (abs_sum_le_sum_abs _ _).trans (by simp [sign_abs hr])

omit [DecidableEq X] in
/-- The factor d allows all the columns to overlap. -/
lemma combine_sq (Z : Matrix X (Fin d) ℝ) (b : ℝ) (hc : ∀ i, ∑ y, (Z y i)^2 ≤ b)
    (v : Fin d → ℝ) :
    (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) ≤ (d * b) * (v ⬝ᵥ v) := by
  have hz : (∑ y, ∑ j, (Z y j)^2) ≤ d * b := by
    rw [sum_comm]
    exact (sum_le_sum (s := univ) (fun j _ => hc j)).trans (by simp)
  calc
    _ ≤ ∑ y, (∑ j, (Z y j)^2) * (v ⬝ᵥ v) := by
      apply sum_le_sum
      intro y _
      simpa only [dotProduct, mulVec, sq] using sum_mul_sq_le_sq_mul_sq univ (Z y) v
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hz (energy_nn v)

omit [DecidableEq X] in
lemma combine_zero (Z : Matrix X (Fin d) ℝ) (hz : ∀ j, ∑ y, Z y j = 0)
    (v : Fin d → ℝ) : ∑ y, (Z *ᵥ v) y = 0 := by
  unfold mulVec dotProduct
  rw [sum_comm]
  simp [← sum_mul, hz]

lemma shifted (R : Mat X) (T : ℝ) (z : X → ℝ) :
    q (shift (-R) T) z = -(z ⬝ᵥ (R *ᵥ z)) + T * (z ⬝ᵥ z) := by
  simp only [q, shift, add_mulVec, neg_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul]

/-- On the homogeneous set the constant part drops out of every row. -/
lemma homogeneous {R : Mat X} {Q : Finset X} {c : ℝ} (hQ : Hom R Q c)
    (hc : c = 1 ∨ c = -1) (hr : Signed R) (T : ℝ) (z : X → ℝ)
    (hs : ∀ y, y ∉ Q → z y = 0) (hz : ∑ y, z y = 0) :
    q (shift (-R) T) z ≤ (T+2) * (z ⬝ᵥ z) := by
  have hb : -(z ⬝ᵥ (R *ᵥ z)) ≤ 2 * (z ⬝ᵥ z) := by
    unfold dotProduct
    rw [← sum_neg_distrib, mul_sum]
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ Q
    · have he : (R *ᵥ z) x = (R x x - c) * z x := by
        calc
          _ = ∑ y, (R x y - c) * z y := by
            simp only [mulVec, dotProduct, sub_mul, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero]
          _ = _ := by
            apply sum_eq_single_of_mem x (mem_univ _)
            intro y _ hy
            by_cases h : y ∈ Q
            · simp [hQ x hx y h (Ne.symm hy)]
            · simp [hs y h]
      rw [he]
      have h : 0 ≤ 2 + (R x x - c) := by
        rcases hc with h | h <;> rcases hr x x with g | g <;> linarith
      linarith only [mul_nonneg h (mul_self_nonneg (z x))]
    · simp [hs x hx]
  rw [shifted]
  linarith

def axes (x : Fin d → X) : Matrix X (Fin d) ℝ :=
  Matrix.of fun y i => if y = x i then 1 else 0

lemma axes_dot (x : Fin d → X) (u : Fin d → ℝ) (z : X → ℝ) :
    (axes x *ᵥ u) ⬝ᵥ z = ∑ i, u i * z (x i) := by
  simp only [dotProduct, mulVec, sum_mul]
  rw [sum_comm]
  simp [axes]

omit [Fintype X] in
lemma axes_read {x : Fin d → X} (hx : Function.Injective x) (u : Fin d → ℝ) (i : Fin d) :
    (axes x *ᵥ u) (x i) = u i := by
  simp [mulVec, dotProduct, axes, hx.eq_iff]

lemma axes_bound {x : Fin d → X} (hx : Function.Injective x) {R : Mat X} (hr : Signed R)
    (T : ℝ) (u : Fin d → ℝ) :
    q (shift (-R) T) (axes x *ᵥ u) ≤ (T+d) * (u ⬝ᵥ u) := by
  have hn : (axes x *ᵥ u) ⬝ᵥ (axes x *ᵥ u) = u ⬝ᵥ u := by
    simp only [axes_dot, axes_read hx]; rfl
  have hrow (i : Fin d) : |(R *ᵥ (axes x *ᵥ u)) (x i)| ≤ ∑ j, |u j| := by
    change |R (x i) ⬝ᵥ (axes x *ᵥ u)| ≤ _
    rw [dotProduct_comm, axes_dot]
    exact (abs_sum_le_sum_abs _ _).trans (by simp [abs_mul, sign_abs hr])
  rw [shifted, hn, axes_dot]
  have he : -(∑ i, u i * (R *ᵥ (axes x *ᵥ u)) (x i)) ≤ d * (u ⬝ᵥ u) := by
    refine (neg_le_abs _).trans ((abs_sum_le_sum_abs _ _).trans (le_trans ?_ (l1_sq u)))
    rw [sq, sum_mul]
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hrow i) (abs_nonneg _)
  linarith only [he]

lemma expand {R : Mat X} (hs : Sym R) (T a : ℝ) (u z : X → ℝ) (ho : u ⬝ᵥ z = 0) :
    q (shift (-R) T) (u + a • z) = q (shift (-R) T) u +
      a^2 * q (shift (-R) T) z - 2*a*(u ⬝ᵥ (R *ᵥ z)) := by
  have ht : Rᵀ = R := Matrix.ext fun i j => hs j i
  have hcross : z ⬝ᵥ (R *ᵥ u) = u ⬝ᵥ (R *ᵥ z) := by
    simpa only [ht] using dotProduct_transpose_mulVec R z u
  simp only [shifted, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross, dotProduct_comm z u, ho]
  ring

/-- If the sum of the two blocks has nonnegative energy, the small
block must compensate for at least the full squared cross term. -/
lemma compensate {R : Mat X} (hs : Sym R) (hr : Signed R) (T : ℝ)
    {x : Fin d → X} (hx : Function.Injective x) (z : X → ℝ) (u : Fin d → ℝ)
    (ho : ∀ i, z (x i) = 0) (hu : ∀ i, (R *ᵥ z) (x i) = u i)
    (ha : 0 < T + d) (he : 0 ≤ q (shift (-R) T) (axes x *ᵥ u + (T+d) • z)) :
    u ⬝ᵥ u ≤ (T+d) * q (shift (-R) T) z := by
  have h0 : (axes x *ᵥ u) ⬝ᵥ z = 0 := by simp [axes_dot, ho]
  have h1 : (axes x *ᵥ u) ⬝ᵥ (R *ᵥ z) = u ⬝ᵥ u := by simp only [axes_dot, hu]; rfl
  rw [expand hs _ _ _ _ h0, h1] at he
  apply le_of_mul_le_mul_left _ ha
  linarith only [he, axes_bound hx hr T u]

/-- A bound on the common column size forced by a nonnegative test. -/
lemma size_bound {T b : ℝ} (hb : 0 < b) {u v : Fin d → ℝ}
    (hv : v ≠ 0) (hl : b^2 * (v ⬝ᵥ v) ≤ loss d * (u ⬝ᵥ u))
    (he : u ⬝ᵥ u ≤ (T+d) * ((T+2) * ((d * b) * (v ⬝ᵥ v)))) :
    b ≤ loss d * (T+d) * (T+2) * d := by
  have hp : 0 < v ⬝ᵥ v := lt_of_le_of_ne (energy_nn v) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  have hL : 0 ≤ loss d := by unfold loss; positivity
  apply le_of_mul_le_mul_right _ (mul_pos hb hp)
  linarith only [hl.trans (mul_le_mul_of_nonneg_left he hL)]

/-- For any pattern, factor the interaction through the rows indexed by x. -/
lemma exclude {k m : ℕ} {T : ℝ} (hT : 1 ≤ T) (hm : 0 < (m : ℝ) + m)
    (hlarge : loss (k+1) * (T+↑(k+1 : ℕ)) * (T+2) * ↑(k+1 : ℕ) < (m : ℝ) + m)
    {R : Mat X} (hs : Sym R) (hr : Signed R) (hneg : NegLe (shift (-R) T) k) :
    ¬ Pattern R k m := by
  rintro ⟨Q, c, x, P, N, hQ, hc, hx, hout, hsets, hconst⟩
  let d := k+1
  let b := (m : ℝ) + m
  let Z : Matrix X (Fin d) ℝ := Matrix.of fun y j => contrast (P j) (N j) y
  let L : Mat (Fin d) := Matrix.of fun i j => (R * Z) (x i) j
  have hL (i j : Fin d) : L i j = (∑ y ∈ P j, R (x i) y) - ∑ y ∈ N j, R (x i) y :=
    pairing (P j) (N j) (R (x i))
  have hd (i : Fin d) : L i i = b := by
    obtain ⟨_, _, hp, hn, hp', hn'⟩ := hsets i
    rw [hL, sum_congr rfl hp', sum_congr rfl hn']
    simp [hp, hn, b]
  have hu (i j : Fin d) (h : i < j) : L i j = 0 := by
    -- Match the equality decision used by the union in Pattern.
    let _ : DecidableEq X := fun _ _ => Classical.propDecidable _
    obtain ⟨r, hsame⟩ := hconst i j h
    have hp (y) (hy : y ∈ P j) := hsame y (mem_union_left _ hy)
    have hn (y) (hy : y ∈ N j) := hsame y (mem_union_right _ hy)
    rw [hL, sum_congr rfl hp, sum_congr rfl hn]
    simp [(hsets j).2.2.1, (hsets j).2.2.2.1]
  have hb (i j : Fin d) : |L i j| ≤ b := by
    rw [hL]
    refine (abs_sub _ _).trans ?_
    simpa only [(hsets j).2.2.1, (hsets j).2.2.2.1] using
      add_le_add (sign_sum hr (x i) (P j)) (sign_sum hr (x i) (N j))
  let V := (axes x).mulVecLin.comp L.mulVecLin + (T + (d : ℝ)) • Z.mulVecLin
  obtain ⟨v, hv, he⟩ := hneg V
  let u := L *ᵥ v
  let z := Z *ᵥ v
  have hz (y : X) (hy : y ∉ Q) : z y = 0 := by
    change (∑ j, Z y j * v j) = 0
    apply sum_eq_zero
    intro j _
    have hp : y ∉ P j := fun h => hy ((hsets j).1 h)
    have hn : y ∉ N j := fun h => hy ((hsets j).2.1 h)
    simp [Z, contrast, hp, hn]
  have hz0 : ∑ y, z y = 0 := by
    refine combine_zero Z ?_ v
    intro j
    simpa [Z, (hsets j).2.2.1, (hsets j).2.2.2.1] using
      pairing (P j) (N j) (fun _ => 1)
  have hsq : z ⬝ᵥ z ≤ (d * b) * (v ⬝ᵥ v) := by
    refine combine_sq Z b ?_ v
    intro j
    simpa only [Z, of_apply, (hsets j).2.2.1, (hsets j).2.2.2.1] using contrast_sq (P j) (N j)
  have hcross (i : Fin d) : (R *ᵥ z) (x i) = u i := by
    dsimp only [z]
    rw [mulVec_mulVec]
    rfl
  have ha : 0 < T + d := by positivity
  have he' : u ⬝ᵥ u ≤ (T+d) * q (shift (-R) T) z :=
    compensate hs hr T hx z u (fun i => hz _ (hout i)) hcross ha he
  refine (not_le.mpr hlarge) (size_bound hm hv (triangular L b hd hu hb v) ?_)
  exact he'.trans (mul_le_mul_of_nonneg_left ((homogeneous hQ hc hr T z hz hz0).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity))) ha.le)

end ObstructionAux

open ObstructionAux in
/-- The size is fixed before the ambient type and the signed matrix. -/
theorem obstruction : Hoffman.ObstructionLaw := by
  intro k T hT
  let d := k+1
  obtain ⟨m, hm⟩ := exists_nat_gt (loss d * (T+d) * (T+2) * d)
  refine ⟨m+2, by omega, ?_⟩
  intro X _ _ R hs hr hn
  refine exclude hT (by positivity) ?_ hs hr hn
  exact hm.trans (by simp; linarith [Nat.cast_nonneg (α := ℝ) m])

end Hoffman

