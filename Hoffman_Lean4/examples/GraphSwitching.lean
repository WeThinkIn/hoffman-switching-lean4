import GoalRoot

/-!
The graph interpretation of Hoffman's problem. A graph is given by its
simple, symmetric, zero-one adjacency matrix. The Seidel matrix is J-I-2A.
A sign vector reverses the adjacencies across the associated cut.
-/
open Matrix Hoffman
noncomputable section
set_option autoImplicit false
namespace GraphSwitching
variable {n : ℕ}

def Simple (A : Mat (Fin n)) : Prop :=
  Sym A ∧ (∀ x, A x x = 0) ∧ ∀ x y, A x y = 0 ∨ A x y = 1

def cut (A : Mat (Fin n)) (s : Fin n → ℝ) : Mat (Fin n) :=
  .of fun x y => if s x = s y then A x y else 1 - A x y

def seidel (A : Mat (Fin n)) : Mat (Fin n) := J (Fin n) - 1 - (2 : ℝ) • A

/-- The sign matrix with negative diagonal corresponding to the graph. -/
def base (A : Mat (Fin n)) : Mat (Fin n) := (2 : ℝ) • A - J (Fin n)

def graph (R : Mat (Fin n)) : Mat (Fin n) :=
  .of fun x y => if x = y then 0 else (1 + R x y) / 2

private lemma symCut {A : Mat (Fin n)} (ha : Sym A) (s : Fin n → ℝ) :
    Sym (cut A s) := by
  intro x y
  simp only [cut, of_apply, ha x y, eq_comm (a := s x) (b := s y)]

private lemma baseSym {A : Mat (Fin n)} (ha : Sym A) : Sym (base A) := by
  intro x y
  simp [base, J, ha x y]

private lemma symSwitch {A : Mat (Fin n)} (ha : Sym A) (s : Fin n → ℝ) :
    Sym (sw A s) := by
  intro x y
  simp [sw, J, ha x y]
  ring

private lemma baseSigned {A : Mat (Fin n)} (ha : Simple A) : Signed (base A) := by
  intro x y
  rcases ha.2.2 x y with h|h <;> norm_num [base, J, h]

/-- The cut really is a simple graph and the switched update is twice its adjacency matrix. -/
theorem identity {A : Mat (Fin n)} (ha : Simple A) {s : Fin n → ℝ} (hs : Signs s) :
    Simple (cut A s) ∧ sw (base A) s = (2 : ℝ) • cut A s ∧
    base A = -seidel A - 1 := by
  refine ⟨⟨symCut ha.1 s, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    simp [cut, ha.2.1 x]
  · intro x y
    rcases ha.2.2 x y with h|h <;> by_cases he : s x = s y <;> simp [cut, he, h]
  · ext x y
    simp only [sw, base, cut, J, Matrix.add_apply, diagonal_mul, mul_diagonal, of_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rcases hs x with hx|hx <;> rcases hs y with hy|hy <;>
      norm_num [hx, hy] <;> ring
  · unfold base seidel
    abel

private theorem shifted (A : Mat (Fin n)) (t : ℝ) (z : Fin n → ℝ) :
    q (shift (-A) t) z = -q A z + t * (z ⬝ᵥ z) := by
  rw [DescentAux.q_shift, q, neg_mulVec, dotProduct_neg, q]

/-- Compare ordered eigenvalues by the already proved negative-index criterion. -/
private theorem affine {i : ℕ} (hi : 0 < i) (hin : i ≤ n)
    {A B : Mat (Fin n)} (ha : Sym A) (hb : Sym B)
    {a b : ℝ} (hp : 0 < a)
    (hq : ∀ z, q A z ≤ a * q B z + b * (z ⬝ᵥ z)) :
    eig A i ≤ a * eig B i + b := by
  cases i with
  | zero => exact (Nat.lt_irrefl 0 hi).elim
  | succ k =>
    apply (spectral k n hin A ha _).mpr
    intro V
    obtain ⟨u, hu, huq⟩ := (spectral k n hin B hb _).mp le_rfl V
    refine ⟨u, hu, ?_⟩
    rw [shifted] at huq ⊢
    linarith only [hq (V u), mul_nonneg hp.le huq]

private theorem twice {i : ℕ} (hi : 0 < i) (hin : i ≤ n)
    {A : Mat (Fin n)} (ha : Sym A) :
    eig ((2 : ℝ) • A) i = 2 * eig A i := by
  have h2 : Sym ((2 : ℝ) • A) := fun x y => by simp [ha x y]
  have hq (z : Fin n → ℝ) : q ((2 : ℝ) • A) z = 2 * q A z := by
    rw [q, smul_mulVec, dotProduct_smul, smul_eq_mul, q]
  have h := affine hi hin h2 ha (a := 2) (b := 0) (by norm_num)
    (fun z => by rw [hq]; simp)
  have h' := affine hi hin ha h2 (a := 1/2) (b := 0) (by norm_num)
    (fun z => by rw [hq]; linarith)
  linarith

private theorem spectralBase {i : ℕ} (hi : 0 < i) (hin : i ≤ n)
    {A : Mat (Fin n)} (ha : Simple A) :
    eig (base A) i = eig (-seidel A) i - 1 := by
  have h0 := baseSym ha.1
  have hs : Sym (-seidel A) := by
    intro x y
    simp only [seidel, J, Matrix.neg_apply, Matrix.sub_apply, of_apply, Matrix.one_apply, Matrix.smul_apply,
      ha.1 x y, eq_comm (a := x) (b := y)]
  have hq (z : Fin n → ℝ) : q (base A) z = q (-seidel A) z - z ⬝ᵥ z := by
    rw [(identity ha (s := fun _ => 1) (fun _ => Or.inl rfl)).2.2,
      q, sub_mulVec, one_mulVec, dotProduct_sub, q]
  have h := affine hi hin h0 hs (a := 1) (b := -1) (by norm_num)
    (fun z => by rw [hq]; linarith)
  have h' := affine hi hin hs h0 (a := 1) (b := 1) (by norm_num)
    (fun z => by rw [hq]; linarith)
  linarith

/-- Express the optimized switching value as twice an attained adjacency minimum. -/
theorem graphBound {A : Mat (Fin n)} (ha : Simple A) (i : ℕ) (hi : 0 < i) (hin : i ≤ n) :
    eig (base A) i = eig (-seidel A) i - 1 ∧
    ∃ m : ℝ, IsLeast {v : ℝ | ∃ s : Fin n → ℝ, Signs s ∧ eig (cut A s) i = v} m ∧
      best (base A) i = 2 * m ∧
      2 * m ≤ Eff.majorant i (eig (-seidel A) i - 1) := by
  have he := spectralBase hi hin ha
  have h (s : Fin n → ℝ) (hs : Signs s) :
      eig (sw (base A) s) i = 2 * eig (cut A s) i := by
    rw [(identity ha hs).2.1, twice hi hin (symCut ha.1 s)]
  obtain ⟨s,hs⟩ := (minimum n (base A) i).1
  change eig (sw (base A) s.val) i = best (base A) i at hs
  rw [h _ s.property] at hs
  refine ⟨he, eig (cut A s.val) i, ⟨⟨s.val, s.property, rfl⟩, ?_⟩, hs.symm, ?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    have b := (minimum n (base A) i).2 ⟨⟨v,hv⟩, rfl⟩
    change best (base A) i ≤ eig (sw (base A) v) i at b
    rw [h v hv] at b
    linarith only [hs, b]
  · rw [hs]
    exact (Eff.hoffman i hi).2.2 n hin _ (baseSym ha.1) (baseSigned ha) _ he.le

#print axioms identity
#print axioms graphBound


private lemma band {i : ℕ} (hi : 0 < i) (hin : i ≤ n) {A B : Mat (Fin n)}
    (ha : Sym A) (hb : Sym B) (off : ∀ x y, x ≠ y → A x y = B x y)
    (diag : ∀ x, A x x ≤ B x x ∧ B x x ≤ A x x + 2) :
    eig A i ≤ eig B i ∧ eig B i ≤ eig A i + 2 := by
  let e : Fin n → ℝ := fun x => B x x - A x x
  have hBE : B = A + Matrix.diagonal e := by
    ext x y
    by_cases he : x = y
    · subst y
      simp [e]
    · simp [he, off x y he]
  have form (z : Fin n → ℝ) : q B z = q A z + ∑ x, e x * z x ^ 2 := by
    rw [hBE, q, add_mulVec, dotProduct_add, q]
    congr 1
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro x _
    simp only [mulVec_diagonal]
    ring
  have low (z : Fin n → ℝ) : q A z ≤ q B z := by
    rw [form]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ =>
      mul_nonneg (sub_nonneg.mpr (diag x).1) (sq_nonneg _))
  have high (z : Fin n → ℝ) : q B z ≤ q A z + 2 * (z ⬝ᵥ z) := by
    rw [form, dotProduct, Finset.mul_sum]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro x _
    have hx : e x ≤ 2 := sub_le_iff_le_add'.mpr (diag x).2
    rw [← pow_two]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  constructor
  · simpa only [one_mul, zero_mul, add_zero] using
      affine hi hin ha hb (a:=1) (b:=0) (by norm_num) (fun z => by simpa using low z)
  · simpa only [one_mul] using
      affine hi hin hb ha (a:=1) (b:=2) (by norm_num) (fun z => by simpa using high z)

/-- Every diagonal can be reset to -1 at a cost of at most two at each
eigenvalue index, both before and after every sign switch. -/
theorem diagonalBounds {R : Mat (Fin n)} (hr : Sym R) (hs : Signed R)
    (i : ℕ) (hi : 0 < i) (hin : i ≤ n) :
    let A := graph R
    Simple A ∧ eig (base A) i ≤ eig R i ∧ eig R i ≤ eig (base A) i + 2 ∧
    ∀ s : Fin n → ℝ, Signs s →
      2 * eig (cut A s) i ≤ eig (sw R s) i ∧
      eig (sw R s) i ≤ 2 * eig (cut A s) i + 2 := by
  let A := graph R
  have ha : Simple A := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      by_cases he : x = y
      · subst y; rfl
      · simp [A, graph, he, Ne.symm he, hr x y]
    · intro x
      simp [A, graph]
    · intro x y
      by_cases he : x = y
      · simp [A, graph, he]
      · rcases hs x y with h|h <;> norm_num [A, graph, he, h]
  have off (x y : Fin n) (he : x ≠ y) : base A x y = R x y := by
    simp [base, J, A, graph, he]
    ring
  have diag (x : Fin n) : base A x x ≤ R x x ∧ R x x ≤ base A x x + 2 := by
    rcases hs x x with h|h <;> norm_num [base, J, A, graph, h]
  obtain ⟨lo,up⟩ := band hi hin (baseSym ha.1) hr off diag
  refine ⟨ha,lo,up,?_⟩
  intro s hsign
  have off' (x y : Fin n) (he : x ≠ y) :
      sw (base A) s x y = sw R s x y := by
    simp [sw, off x y he]
  have diag' (x : Fin n) :
      sw (base A) s x x ≤ sw R s x x ∧ sw R s x x ≤ sw (base A) s x x + 2 := by
    have h := diag x
    rcases hsign x with hx|hx <;> simp [sw, J, hx] <;> constructor <;> linarith
  have h := band hi hin (symSwitch (baseSym ha.1) s) (symSwitch hr s) off' diag'
  rw [(identity ha hsign).2.1, twice hi hin (symCut ha.1 s)] at h
  exact h

/-- A bound on graph sublevel sets suffices for Hoffman's general matrices. -/
theorem transfer {i : ℕ} (hi : 0 < i) (t C : ℝ)
    (graphs : ∀ m ≥ i, ∀ A : Mat (Fin m), Simple A → eig (base A) i ≤ t →
      ∃ s : Fin m → ℝ, Signs s ∧ 2 * eig (cut A s) i ≤ C)
    (hin : i ≤ n) {R : Mat (Fin n)} (hr : Sym R) (hs : Signed R)
    (ht : eig R i ≤ t) : best R i ≤ C + 2 := by
  obtain ⟨ha,lo,_,switches⟩ := diagonalBounds hr hs i hi hin
  obtain ⟨s,hsg,hb⟩ := graphs n hin _ ha (lo.trans ht)
  have h : best R i ≤ eig (sw R s) i := (minimum n R i).2 ⟨⟨s,hsg⟩, rfl⟩
  exact h.trans ((switches s hsg).2.trans (add_le_add_left hb _))

#print axioms diagonalBounds
#print axioms transfer

end GraphSwitching
