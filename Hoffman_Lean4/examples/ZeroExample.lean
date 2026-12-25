import GoalRoot

/-!
A zero eigenvalue and a four-vertex example. The certified simultaneous
selector and the sharper nonpositive part of the majorant have different
quantifiers. These proofs use the library as a client.
-/
open Matrix Hoffman
noncomputable section
set_option autoImplicit false
namespace ZeroExample

/-- At a zero eigenvalue every column is an actual minimizer. -/
theorem columnOptimal (n i : ℕ) (hi : 0 < i) (hin : i ≤ n)
    (R : Mat (Fin n)) (hR : Sym R) (hs : Signed R) (he : eig R i = 0) :
    best R i = 0 ∧ ∀ j : Fin n, eig (upd R (R.col j)) i = 0 := by
  have lower (s : Fin n → ℝ) : 0 ≤ eig (upd R s) i :=
    he ▸ updateMonotone i n hi hin R hR s
  have cols (j : Fin n) : eig (upd R (R.col j)) i = 0 :=
    le_antisymm (zeroColumn spectral i hi n hin R hR hs he.le j) (lower _)
  refine ⟨le_antisymm ?_ ?_, cols⟩
  · let j : Fin n := ⟨0, hi.trans_le hin⟩
    have hcol : Signs (R.col j) := fun x => hs x j
    exact (minimum n R i).2 ⟨⟨R.col j, hcol⟩, ((switching n R hR _ hcol).2 i).trans (cols j)⟩
  · obtain ⟨s,hs'⟩ := (minimum n R i).1
    change eig (sw R s.val) i = best R i at hs'
    rw [← hs', (switching n R hR s.val s.property).2 i]
    exact lower _

def u : Fin 4 → ℝ := ![1,-1,-1,1]
def R : Mat (Fin 4) := -vecMulVec u u
def input : Alg.Bits 4 := fun i j =>
  (![true,false,false,true] i != ![true,false,false,true] j)

private theorem sym : Sym R := by
  intro i j
  simp [R, vecMulVec_apply, mul_comm]

private theorem decode : Alg.matrix input = R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [R, input, Alg.matrix, Alg.sign, u, vecMulVec_apply, Matrix.cons_val]

private theorem signed : Signed R := by
  rw [← decode]
  intro i j
  simp only [Alg.matrix, Matrix.of_apply, Alg.sign]
  split <;> simp

private theorem top (A : Mat (Fin 4)) (ha : Sym A) (t : ℝ)
    (up : ∀ x, q A x ≤ t * (x ⬝ᵥ x))
    (eqn : q A 1 = t * ((1 : Fin 4 → ℝ) ⬝ᵥ 1)) : eig A 1 = t := by
  have ht := spectral 0 4 (by decide) A ha
  have shiftq (c : ℝ) (x : Fin 4 → ℝ) :
      q (shift (-A) c) x = -q A x + c * (x ⬝ᵥ x) := by
    rw [DescentAux.q_shift, q, neg_mulVec, dotProduct_neg, q]
  apply le_antisymm
  · apply (ht t).mpr
    apply DescentAux.psd_negLe
    intro x
    rw [shiftq]
    linarith only [up x]
  · have h := DescentAux.negLe_zero ((ht _).mp le_rfl) (1 : Fin 4 → ℝ)
    rw [shiftq, eqn] at h
    have oneq : ((1 : Fin 4 → ℝ) ⬝ᵥ 1) = 4 := by
      norm_num [dotProduct, Fin.sum_univ_succ]
    rw [oneq] at h
    change 0 ≤ -(t * 4) + eig A 1 * 4 at h
    linarith only [h]

private theorem q1 (v x : Fin 4 → ℝ) :
    q (vecMulVec v v) x = (v ⬝ᵥ x)^2 := by
  rw [q, dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct,
      smul_eq_mul, dotProduct_comm x v, pow_two]

private theorem input_top : eig R 1 = 0 := by
  have hr (x : Fin 4 → ℝ) : q R x = -(u ⬝ᵥ x)^2 := by
    rw [← q1, R, q, neg_mulVec, dotProduct_neg, q]
  apply top R sym
  · intro x
    rw [hr, zero_mul]
    exact neg_nonpos.mpr (sq_nonneg _)
  · rw [hr]
    norm_num [dotProduct, Fin.sum_univ_succ, u]

private theorem output_top : eig (upd R 1) 1 = 4 := by
  have ha : Sym (upd R 1) := by
    intro i j
    simp [upd, sym i j]
  have h (x : Fin 4 → ℝ) :
      q (upd R 1) x = -(u ⬝ᵥ x)^2 + ((1 : Fin 4 → ℝ) ⬝ᵥ x)^2 := by
    rw [← q1, ← q1, upd, R, q, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg, q, q]
  apply top _ ha
  · intro x
    rw [h]
    have diff : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, (x i - x j)^2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply le_trans (add_le_of_nonpos_left (neg_nonpos.mpr (sq_nonneg _)))
    simp only [dotProduct, Fin.sum_univ_succ, Pi.one_apply, one_mul, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero] at *
    linarith only [diff]
  · rw [h]
    norm_num [dotProduct, Fin.sum_univ_succ, u]

/-- The four-vertex selector actually returns the all-positive word. -/
theorem four :
    Sym R ∧ Signed R ∧ Alg.matrix input = R ∧ eig R 1 = 0 ∧ best R 1 = 0 ∧
    (Alg.finish input (by decide)).val = [0,2] ∧
    (Alg.run input (by decide)).val = [true,true,true,true] ∧
    (Alg.run input (by decide)).cost = 12 ∧
    Alg.signs input (by decide) = 1 ∧ eig (upd R (Alg.signs input (by decide))) 1 = 4 := by
  have out : (Alg.run input (by decide)).val = [true,true,true,true] := by decide +kernel
  have words : Alg.signs input (by decide) = 1 := by
    funext i
    unfold Alg.signs
    rw [out]
    fin_cases i <;> rfl
  refine ⟨sym, signed, decode, input_top,
    (columnOptimal 4 1 (by decide) (by decide) R sym signed input_top).1,
    by decide +kernel, out, by decide +kernel, words, ?_⟩
  rw [words]
  exact output_top

#print axioms columnOptimal
#print axioms four
end ZeroExample

