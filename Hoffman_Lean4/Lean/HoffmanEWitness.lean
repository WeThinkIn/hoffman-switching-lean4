import HoffmanEffectiveDefs

/-! Bounded integral witnesses of failure of positive semidefiniteness.
The pivot step clears the denominator before descending to the smaller matrix. -/

noncomputable section
open Matrix Finset
namespace Hoffman.Eff
namespace WitnessAux

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Unit vectors and their pairwise sums and differences suffice when no
positive pivot is available. -/
private lemma noPivot (A : Matrix X X ℤ) (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i ≤ 0) (hn : ¬ PSD (A.map (Int.castRingHom ℝ))) :
    ∃ v : X → ℤ, (∀ i, |v i| ≤ 1) ∧
      q (A.map (Int.castRingHom ℝ)) (fun i => (v i : ℝ)) < 0 := by
  by_contra h
  let G := A.map (Int.castRingHom ℝ)
  have test (v : X → ℤ) (hv : ∀ i, |v i| ≤ 1) :
      0 ≤ q G (fun i => (v i : ℝ)) := le_of_not_gt fun hq => h ⟨v, hv, hq⟩
  let e (i : X) : X → ℤ := Pi.single i 1
  have cast_e (i : X) : (fun k => (e i k : ℝ)) = Pi.single i 1 := by
    funext k
    by_cases hk : k = i
    · subst k; simp [e]
    · simp [e, Pi.single_eq_of_ne hk]
  have unit (i k : X) : |e i k| ≤ 1 := by
    by_cases hk : k = i
    · subst k; simp [e]
    · simp [e, Pi.single_eq_of_ne hk]
  have diag (i : X) : G i i = 0 := by
    have hi := test (e i) (unit i)
    rw [cast_e, q, mulVec_single_one, single_dotProduct, one_mul, col_apply] at hi
    exact le_antisymm (show (A i i : ℝ) ≤ 0 by exact_mod_cast hd i) hi
  have vanish (i j : X) : G i j = 0 := by
    by_cases hij : i = j
    · subst j; exact diag i
    have small (k : X) : |e i k + e j k| ≤ 1 ∧ |e i k - e j k| ≤ 1 := by
      by_cases hk : k = i
      · subst k; simp [e, Pi.single_eq_of_ne hij]
      · simpa [show e i k = 0 from Pi.single_eq_of_ne hk _] using unit j k
    have ha := test (e i + e j) (fun k => (small k).1)
    have hb := test (e i - e j) (fun k => (small k).2)
    have symm : G j i = G i j := congrArg (Int.castRingHom ℝ) (hs j i)
    have addCast : (fun k => ((e i + e j) k : ℝ)) =
        (Pi.single i 1 + Pi.single j 1 : X → ℝ) := by
      rw [← cast_e, ← cast_e]; funext k; simp
    have subCast : (fun k => ((e i - e j) k : ℝ)) =
        (Pi.single i 1 - Pi.single j 1 : X → ℝ) := by
      rw [← cast_e, ← cast_e]; funext k; simp
    rw [addCast] at ha
    rw [subCast] at hb
    simp only [q, mulVec_add, mulVec_sub, mulVec_single_one, add_dotProduct,
      sub_dotProduct, single_dotProduct, Pi.add_apply, Pi.sub_apply, col_apply,
      symm, diag, one_mul] at ha hb
    linarith
  apply hn
  intro v
  change 0 ≤ q G v
  simp [q, mulVec, dotProduct, vanish]

private abbrev Rest (t : X) := {i : X // i ≠ t}

private def tailVec {R : Type} (t : X) (v : X → R) : Rest t → R := fun i => v i.val

private lemma dot_split (t : X) (u v : X → ℝ) :
    u ⬝ᵥ v = u t * v t + tailVec t u ⬝ᵥ tailVec t v :=
  Fintype.sum_eq_add_sum_subtype_ne (fun i => u i * v i) t

/-- Split the quadratic form into its pivot, cross and complementary terms. -/
private lemma split_q (G : Mat X) (hs : Sym G) (t : X) (x : X → ℝ) :
    q G x = x t * (G t t * x t + tailVec t (G t) ⬝ᵥ tailVec t x) +
      (x t * (tailVec t (G t) ⬝ᵥ tailVec t x) +
        q (G.submatrix (Subtype.val : Rest t → X) Subtype.val) (tailVec t x)) := by
  let B : Mat (Rest t) := G.submatrix (Subtype.val : Rest t → X) Subtype.val
  have hx : tailVec t (G *ᵥ x) = x t • tailVec t (G t) + B *ᵥ tailVec t x := by
    funext i
    change G i.val ⬝ᵥ x = x t * G t i.val + B i ⬝ᵥ tailVec t x
    rw [dot_split t, hs i.val t, mul_comm (G t i.val)]
    rfl
  rw [q, dot_split t, hx, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (tailVec t x) (tailVec t (G t))]
  change x t * (G t ⬝ᵥ x) + _ = _
  rw [dot_split t (G t)]
  rfl

private def pivot (A : Matrix X X ℤ) (t : X) : Matrix (Rest t) (Rest t) ℤ :=
  Matrix.of fun i j => A t t * A i.val j.val - A t i.val * A t j.val

/-- Completing the square after multiplying by the pivot works without division. -/
private lemma square (A : Matrix X X ℤ) (hs : ∀ i j, A i j = A j i)
    (t : X) (x : X → ℝ) :
    let G := A.map (Int.castRingHom ℝ)
    G t t * q G x = (G t t * x t + tailVec t (G t) ⬝ᵥ tailVec t x) ^ 2 +
      q ((pivot A t).map (Int.castRingHom ℝ)) (tailVec t x) := by
  intro G
  have hG : Sym G := fun i j => congrArg (Int.castRingHom ℝ) (hs i j)
  let B : Mat (Rest t) := G.submatrix (Subtype.val : Rest t → X) Subtype.val
  let w := tailVec t (G t)
  have hc : (pivot A t).map (Int.castRingHom ℝ) = G t t • B - vecMulVec w w := by
    ext i j
    change ((A t t * A i.val j.val - A t i.val * A t j.val : ℤ) : ℝ) =
      (A t t : ℝ) * A i.val j.val - (A t i.val : ℝ) * A t j.val
    simp
  have form (y : Rest t → ℝ) : q ((pivot A t).map (Int.castRingHom ℝ)) y =
      G t t * q B y - (w ⬝ᵥ y) ^ 2 := by
    rw [hc, q, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_mulVec y (vecMulVec w w), vecMul_vecMulVec, smul_dotProduct,
      dotProduct_comm y w, smul_eq_mul, smul_eq_mul, sq]
    rfl
  rw [form, split_q G hG t]
  dsimp only [B, w]
  ring

private lemma pivot_fails (A : Matrix X X ℤ) (hs : ∀ i j, A i j = A j i)
    (hn : ¬ PSD (A.map (Int.castRingHom ℝ))) (t : X) (hp : 0 < A t t) :
    ¬ PSD ((pivot A t).map (Int.castRingHom ℝ)) := by
  intro hc
  apply hn
  intro x
  have hpos : 0 < A.map (Int.castRingHom ℝ) t t :=
    show 0 < (A t t : ℝ) by exact_mod_cast hp
  apply nonneg_of_mul_nonneg_right _ hpos
  rw [square A hs t]
  exact add_nonneg (sq_nonneg _) (hc _)

private def liftVec (A : Matrix X X ℤ) (t : X) (v : Rest t → ℤ) (i : X) : ℤ :=
  if h : i ≠ t then A t t * v ⟨i, h⟩ else -(tailVec t (A t) ⬝ᵥ v)

/-- The lifted vector kills the square, and its other coordinates are
multiplied by the positive pivot. -/
private lemma lift_neg (A : Matrix X X ℤ) (hs : ∀ i j, A i j = A j i)
    (t : X) (hp : 0 < A t t) (v : Rest t → ℤ)
    (hv : q ((pivot A t).map (Int.castRingHom ℝ)) (fun i => (v i : ℝ)) < 0) :
    q (A.map (Int.castRingHom ℝ)) (fun i => (liftVec A t v i : ℝ)) < 0 := by
  let G := A.map (Int.castRingHom ℝ)
  let x := fun i => (liftVec A t v i : ℝ)
  let y := fun i => (v i : ℝ)
  let C := (pivot A t).map (Int.castRingHom ℝ)
  have hpos : 0 < G t t := show 0 < (A t t : ℝ) by exact_mod_cast hp
  have ht : x t = -(tailVec t (G t) ⬝ᵥ y) := by
    simp [x, liftVec, tailVec, G, dotProduct, y]
  have hy : tailVec t x = G t t • y := by
    funext i
    simp [tailVec, x, liftVec, i.property, G, y]
  have he : G t t * q G x = G t t * (G t t * q C y) := by
    rw [square A hs t, ht, hy, dotProduct_smul, smul_eq_mul, mul_neg,
      neg_add_cancel, zero_pow (by decide : 2 ≠ 0), zero_add]
    unfold q
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  change q G x < 0
  rw [mul_left_cancel₀ hpos.ne' he]
  exact mul_neg_of_pos_of_neg hpos hv

private lemma product_bound {a b : ℤ} {M W : ℕ} (ha : |a| ≤ (M : ℤ))
    (hb : |b| ≤ (W : ℤ)) : |a*b| ≤ (M : ℤ) * W := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

omit [Fintype X] [DecidableEq X] in
private lemma pivot_bound (A : Matrix X X ℤ) {M : ℕ}
    (ha : ∀ i j, |A i j| ≤ (M : ℤ)) (t : X) (i j : Rest t) :
    |pivot A t i j| ≤ ((2*M^2 : ℕ) : ℤ) := by
  refine (abs_sub _ _).trans ((add_le_add (product_bound (ha t t) (ha i.val j.val))
    (product_bound (ha t i.val) (ha t j.val))).trans ?_)
  push_cast
  exact le_of_eq (by ring)

private lemma lift_bound (A : Matrix X X ℤ) {M b W : ℕ}
    (ha : ∀ i j, |A i j| ≤ (M : ℤ)) (t : X) (hc : Fintype.card (Rest t) ≤ b)
    (v : Rest t → ℤ) (hv : ∀ i, |v i| ≤ (W : ℤ)) (i : X) :
    |liftVec A t v i| ≤ ((1 + (b+2)*M*W : ℕ) : ℤ) := by
  have budget (n : ℕ) (hn : n ≤ b + 2) :
      (n : ℤ) * ((M : ℤ) * W) ≤ ((1 + (b+2)*M*W : ℕ) : ℤ) := by
    have h : n * (M*W) ≤ 1 + (b+2)*M*W := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right W (Nat.mul_le_mul_right M hn)).trans (Nat.le_add_left _ _)
    exact_mod_cast h
  unfold liftVec
  split
  · rename_i h
    exact (product_bound (ha t t) (hv ⟨i,h⟩)).trans (by simpa using budget 1 (by omega))
  · rw [abs_neg, dotProduct]
    calc
      _ ≤ ∑ j : Rest t, |tailVec t (A t) j * v j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Rest t, (M : ℤ) * W :=
        sum_le_sum fun j _ => product_bound (ha t j.val) (hv j)
      _ = (Fintype.card (Rest t) : ℤ) * ((M : ℤ) * W) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := budget _ (by omega)

end WitnessAux
open WitnessAux

/-- A failed real PSD test on an integral symmetric matrix has an integral
negative vector within the prescribed recursive coordinate bound. -/
theorem witness : WitnessLaw := by
  classical
  intro b
  induction b with
  | zero =>
    intro M X _ hx A _ _ hn
    have : IsEmpty X := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hx)
    exact (hn (fun x => by simp [q, dotProduct])).elim
  | succ b ih =>
    intro M X _ hx A hs ha hn
    by_cases hp : ∃ t, 0 < A t t
    · obtain ⟨t, ht⟩ := hp
      have hc : Fintype.card (Rest t) ≤ b := by
        have hlt := Fintype.card_lt_of_injective_of_notMem
          (Subtype.val : Rest t → X) Subtype.val_injective (b := t)
          (fun ⟨i, hi⟩ => i.property hi)
        exact Nat.le_of_lt_succ (hlt.trans_le hx)
      have symm : ∀ i j, pivot A t i j = pivot A t j i := by
        intro i j
        simp only [pivot, of_apply, hs i.val j.val, mul_comm (A t i.val) (A t j.val)]
      obtain ⟨v, hv, hneg⟩ := ih (2*M^2) (Rest t) hc (pivot A t) symm
        (pivot_bound A ha t) (pivot_fails A hs hn t ht)
      refine ⟨liftVec A t v, ?_, lift_neg A hs t ht v hneg⟩
      rw [width]
      exact lift_bound A ha t hc v hv
    · have hd : ∀ i, A i i ≤ 0 := fun i => le_of_not_gt fun h => hp ⟨i, h⟩
      obtain ⟨v, hv, hneg⟩ := noPivot A hs hd hn
      refine ⟨v, fun i => (hv i).trans ?_, hneg⟩
      have hw : 1 ≤ width (b+1) M := by rw [width]; exact Nat.le_add_right _ _
      exact_mod_cast hw

end Hoffman.Eff
