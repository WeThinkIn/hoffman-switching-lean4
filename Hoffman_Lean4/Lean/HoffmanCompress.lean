import HoffmanDefs

/-! Local compression for arbitrary pullbacks of the switched test. -/
noncomputable section
open Matrix Finset
namespace Hoffman
namespace CompressAux

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]

omit [Fintype X] in
/-- The good columns avoid every tested row as well as all of its exceptions. -/
lemma good_columns (R : Mat X) (s : X → ℝ) (Q S : Finset X) (m b : ℕ)
    (hQ : b + S.card * (m + 1) ≤ Q.card)
    (hrows : ∀ x, Few Q m (fun y => R x y = s x)) :
    ∃ U : Finset X, b ≤ U.card ∧ ∀ x ∈ S, x ∉ U ∧ ∀ y ∈ U, R x y = s x := by
  unfold Few at hrows
  choose B hB hgood using hrows
  let E := S.biUnion fun x => insert x (B x)
  have he : E.card ≤ S.card * (m + 1) :=
    card_biUnion_le_card_mul _ _ _ fun x _ =>
      (card_insert_le x (B x)).trans (Nat.succ_le_succ (hB x))
  refine ⟨Q \ E, ?_, ?_⟩
  · have := card_le_card_sdiff_add_card (s := Q) (t := E)
    omega
  intro x hx
  constructor
  · intro h
    exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨x, hx, mem_insert_self ..⟩)
  · intro y hy
    obtain ⟨hyQ, hyE⟩ := mem_sdiff.mp hy
    exact hgood x y hyQ (fun h => hyE (mem_biUnion.mpr ⟨x, hx, mem_insert_of_mem h⟩))

/-- Collect coefficients on each fiber, including collisions. -/
def collect (f : Y → X) : (Y → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v x := ∑ y, if f y = x then v y else 0
  map_add' v w := by
    ext x
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  map_smul' c v := by
    ext x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp

omit [Fintype X] in
lemma collect_zero (f : Y → X) (v : Y → ℝ) {x : X} (hx : x ∉ univ.image f) :
    collect f v x = 0 := by
  have h : ∀ i, f i ≠ x := fun i e => hx (mem_image.mpr ⟨i, mem_univ _, e⟩)
  simp [collect, h]

lemma collect_dot (f : Y → X) (v : Y → ℝ) (w : X → ℝ) :
    collect f v ⬝ᵥ w = ∑ y, v y * w (f y) := by
  change (∑ x, (∑ y, if f y = x then v y else 0) * w x) = _
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

lemma collect_q (f : Y → X) (v : Y → ℝ) (G : Mat X) :
    q (G.submatrix f f) v = q G (collect f v) := by
  unfold q
  rw [collect_dot]
  apply sum_congr rfl
  intro i _
  congr 1
  change (G.submatrix f f i ⬝ᵥ v) = (G (f i) ⬝ᵥ collect f v)
  rw [dotProduct_comm, dotProduct_comm (G (f i)), collect_dot]
  rfl

lemma shift_q (G : Mat X) (T : ℝ) (v : X → ℝ) :
    q (shift (-G) T) v = T * (v ⬝ᵥ v) - q G v := by
  rw [q, shift, add_mulVec, neg_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_neg, dotProduct_smul, smul_eq_mul, q]
  ring

lemma sw_q (R : Mat X) (s : X → ℝ) (hs : Signs s) (T : ℝ) (v : X → ℝ) :
    let z := diagonal s *ᵥ v
    2 * q (swTest R s T) v = (T+1) * (z ⬝ᵥ z) - q R z - (s ⬝ᵥ z)^2 := by
  let z := diagonal s *ᵥ v
  have hleft : v ᵥ* diagonal s = z := by
    ext x
    rw [vecMul_diagonal, mul_comm, ← mulVec_diagonal]
  have hnorm : z ⬝ᵥ z = v ⬝ᵥ v := by
    apply sum_congr rfl
    intro i _
    simp only [z, mulVec_diagonal]
    rcases hs i with h | h <;> rw [h] <;> ring
  have hsum : s ⬝ᵥ z = ∑ x, v x := by
    apply sum_congr rfl
    intro i _
    simp only [z, mulVec_diagonal]
    rcases hs i with h | h <;> rw [h] <;> ring
  have hj : v ⬝ᵥ J X *ᵥ v = (∑ x, v x)^2 := by
    simp [J, mulVec, dotProduct, sq, sum_mul]
  have hsw : q (sw R s) v = q R z + (∑ x, v x)^2 := by
    rw [q, sw, add_mulVec, dotProduct_add, hj, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec v (diagonal s), hleft]
    rfl
  have hhalf (G : Mat X) : q ((1/2 : ℝ) • G) v = (1/2 : ℝ) * q G v := by
    rw [q, smul_mulVec, dotProduct_smul, smul_eq_mul, q]
  dsimp only
  rw [swTest, hhalf, shift_q, hsw, hnorm, hsum]
  ring

/-- Indicator of the auxiliary set, before dividing by its size. -/
def ind (U : Finset X) (x : X) : ℝ := if x ∈ U then 1 else 0

lemma dot_ind (U : Finset X) (v : X → ℝ) :
    v ⬝ᵥ ind U = ∑ x ∈ U, v x := by
  simp [dotProduct, ind]

lemma ind_norm (U : Finset X) :
    ind U ⬝ᵥ ind U = (U.card : ℝ) := by
  rw [dot_ind]
  calc
    _ = ∑ _x ∈ U, (1 : ℝ) := sum_congr rfl fun x hx => if_pos hx
    _ = _ := by simp

lemma lower_aux (R : Mat X) (hr : Signed R) (U : Finset X) :
    - (U.card : ℝ)^2 ≤ q R (ind U) := by
  rw [q, dotProduct_comm, dot_ind]
  calc
    _ = ∑ _x ∈ U, ∑ _y ∈ U, (-1 : ℝ) := by simp [sq]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      change _ ≤ R x ⬝ᵥ ind U
      rw [dot_ind]
      apply sum_le_sum
      intro y _
      rcases hr x y with h | h <;> rw [h]
      norm_num

omit [DecidableEq X] in
lemma supported_dot (S : Finset X) (z w : X → ℝ) (hz : ∀ x ∉ S, z x = 0) :
    z ⬝ᵥ w = ∑ x ∈ S, z x * w x := by
  symm
  exact sum_subset (subset_univ _) fun x _ hx => by rw [hz x hx, zero_mul]

omit [DecidableEq X] in
lemma cs (S : Finset X) (s z : X → ℝ) (hs : Signs s) (hz : ∀ x ∉ S, z x = 0) :
    (s ⬝ᵥ z)^2 ≤ S.card * (z ⬝ᵥ z) := by
  have hone : ∀ i, s i ^ 2 = 1 := by
    intro i
    rcases hs i with h | h <;> rw [h] <;> norm_num
  rw [dotProduct_comm, supported_dot S z s hz, supported_dot S z z hz]
  have h := sum_mul_sq_le_sq_mul_sq S z s
  simp only [hone, sum_const, nsmul_eq_mul, mul_one, sq] at h
  rw [mul_comm (S.card : ℝ), sq]
  exact h

lemma cross_terms (R : Mat X) (s z : X → ℝ) (S U : Finset X)
    (hz : ∀ x ∉ S, z x = 0) (hU : ∀ x ∈ S, x ∉ U ∧ ∀ y ∈ U, R x y = s x) :
    z ⬝ᵥ ind U = 0 ∧ z ⬝ᵥ R *ᵥ ind U = U.card * (s ⬝ᵥ z) := by
  constructor
  · rw [supported_dot S z _ hz]
    exact sum_eq_zero fun x hx => by simp [ind, (hU x hx).1]
  · rw [supported_dot S z _ hz, dotProduct_comm s, supported_dot S z s hz, mul_sum]
    apply sum_congr rfl
    intro x hx
    have hrow : (R *ᵥ ind U) x = (U.card : ℝ) * s x := by
      change R x ⬝ᵥ ind U = _
      rw [dot_ind, sum_congr rfl (hU x hx).2, sum_const, nsmul_eq_mul]
    rw [hrow]
    ring

/-- The arithmetic estimate also covers an empty support. -/
lemma cost (T a u n d c : ℝ) (ht : 0 ≤ T) (hu : 0 < u) (hn : 0 ≤ n)
    (hc : c * u = a) (hcs : a^2 ≤ d * n) (hsize : T * d ≤ u) :
    T * c^2 * u ≤ n := by
  apply le_of_mul_le_mul_right _ hu
  calc
    _ = T * a^2 := by rw [← hc]; ring
    _ ≤ T * (d * n) := mul_le_mul_of_nonneg_left hcs ht
    _ = (T * d) * n := by ring
    _ ≤ u * n := mul_le_mul_of_nonneg_right hsize hn
    _ = n * u := mul_comm _ _

omit [DecidableEq X] in
lemma expand_q (R : Mat X) (hR : Sym R) (z w : X → ℝ) (c : ℝ) :
    q R (z + c • w) = q R z + 2*c*(z ⬝ᵥ R *ᵥ w) + c^2 * q R w := by
  have ht : Rᵀ = R := Matrix.ext fun i j => hR j i
  have hsym : w ⬝ᵥ R *ᵥ z = z ⬝ᵥ R *ᵥ w := by
    simpa only [ht] using dotProduct_transpose_mulVec R w z
  simp only [q, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
  ring

omit [DecidableEq X] in
lemma expand_norm (z w : X → ℝ) (c : ℝ) (h : z ⬝ᵥ w = 0) :
    (z + c • w) ⬝ᵥ (z + c • w) = z ⬝ᵥ z + c^2 * (w ⬝ᵥ w) := by
  have h' : w ⬝ᵥ z = 0 := (dotProduct_comm w z).trans h
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, h, h']
  ring

/-- Extend a vector linearly along the uniform auxiliary direction. -/
def extendVec (s : X → ℝ) (U : Finset X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun z := z + ((s ⬝ᵥ z) / U.card) • ind U
  map_add' v w := by rw [dotProduct_add, add_div, add_smul, add_add_add_comm]
  map_smul' c v := by rw [RingHom.id_apply, smul_add, dotProduct_smul, smul_eq_mul,
    mul_div_assoc, mul_smul]

lemma energy (R : Mat X) (s z : X → ℝ) (S U : Finset X) (T : ℝ)
    (hR : Sym R) (hr : Signed R) (hs : Signs s) (ht : 0 ≤ T)
    (hz : ∀ x ∉ S, z x = 0) (hU : ∀ x ∈ S, x ∉ U ∧ ∀ y ∈ U, R x y = s x)
    (hu : 0 < (U.card : ℝ)) (hsize : T * S.card ≤ U.card) :
    q (shift (-R) T) (extendVec s U z) ≤ (T+1)*(z ⬝ᵥ z) - q R z - (s ⬝ᵥ z)^2 := by
  let c := (s ⬝ᵥ z) / U.card
  have hc : c * U.card = s ⬝ᵥ z := div_mul_cancel₀ _ hu.ne'
  have hn : 0 ≤ z ⬝ᵥ z := sum_nonneg fun i _ => mul_self_nonneg _
  have hcost := cost _ _ _ _ _ _ ht hu hn hc (cs S s z hs hz) hsize
  obtain ⟨horth, hcross⟩ := cross_terms R s z S U hz hU
  have haux : -(s ⬝ᵥ z)^2 ≤ c^2 * q R (ind U) := by
    calc
      _ = c^2 * (-(U.card : ℝ)^2) := by rw [← hc]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (lower_aux R hr U) (sq_nonneg _)
  have hmix : 2*c*(z ⬝ᵥ R *ᵥ ind U) = 2*(s ⬝ᵥ z)^2 := by
    rw [hcross, ← hc]
    ring
  change q _ (z + c • ind U) ≤ _
  rw [shift_q, expand_norm _ _ _ horth, ind_norm, expand_q R hR, hmix]
  linarith only [hcost, haux]

def signMap (s : X → ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v := diagonal s *ᵥ v
  map_add' _ _ := mulVec_add ..
  map_smul' _ _ := mulVec_smul ..

end CompressAux
open CompressAux

/-- A large set with few errors per row gives all small switched tests,
including those with repeated labels. -/
theorem compress : Hoffman.CompressLaw := by
  intro k m N T hT
  have ht : 0 ≤ T := le_trans zero_le_one hT
  obtain ⟨b, hb⟩ := exists_nat_gt (T * N)
  refine ⟨b + N * (m + 1), ?_⟩
  intro X _ _ R s Q hR hr hs hneg hQ hrows Y _ hY f V
  let S := univ.image f
  have hS : S.card ≤ N := card_image_le.trans (by simpa using hY)
  obtain ⟨U, hbU, hU⟩ := good_columns R s Q S m b
    ((Nat.add_le_add_left (Nat.mul_le_mul_right (m+1) hS) b).trans hQ) hrows
  have hbig : T * N < (U.card : ℝ) := hb.trans_le (by exact_mod_cast hbU)
  have hu : 0 < (U.card : ℝ) := lt_of_le_of_lt (by positivity) hbig
  have hsize : T * S.card ≤ (U.card : ℝ) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hS : (S.card : ℝ) ≤ N) ht).trans hbig.le
  let W := (extendVec s U).comp ((signMap s).comp ((collect f).comp V))
  obtain ⟨u, hne, hnonneg⟩ := hneg W
  refine ⟨u, hne, ?_⟩
  let v := collect f (V u)
  let z := diagonal s *ᵥ v
  have hz : ∀ x ∉ S, z x = 0 := by
    intro x hx
    rw [show z x = s x * v x from mulVec_diagonal s v x, show v x = 0 from
      collect_zero f (V u) hx, mul_zero]
  change 0 ≤ q (shift (-R) T) (extendVec s U z) at hnonneg
  have h := hnonneg.trans (energy R s z S U T hR hr hs ht hz hU hu hsize)
  rw [collect_q]
  change 0 ≤ q (swTest R s T) v
  have heq : 2 * q (swTest R s T) v = (T+1)*(z ⬝ᵥ z) - q R z - (s ⬝ᵥ z)^2 :=
    sw_q R s hs T v
  linarith only [h, heq]

end Hoffman
