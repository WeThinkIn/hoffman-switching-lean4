import HoffmanMain
import HoffmanCompanionDefs

/-! The uniform rank-one bound for the signs read from the executable program. -/
noncomputable section
open Matrix
namespace Hoffman.Alg
namespace ProgramBoundAux

-- The one-type calculation and change of scale follow the private lemmas
-- of HoffmanBound. They apply to any fixed signs, including the output of run.
variable {n : ℕ} {R : Mat (Fin n)} {s : Fin n → ℝ}

private theorem sw_entry (x y : Fin n) :
    sw R s x y = s x * R x y * s y + 1 := by
  simp [sw, J]

private theorem sw_sym (hR : Sym R) (s : Fin n → ℝ) : Sym (sw R s) := by
  intro x y
  rw [sw_entry, sw_entry, hR x y]
  ring

private theorem sw_values (hR : Signed R) (hs : Signs s) (x y : Fin n) :
    sw R s x y = 0 ∨ sw R s x y = 2 := by
  rw [sw_entry]
  rcases hs x with hx | hx <;> rcases hR x y with hr | hr <;>
    rcases hs y with hy | hy <;> simp [hx, hr, hy, one_add_one_eq_two]

private def alphabet (T : ℝ) : Finset ℝ := {-1, 0, (T-1)/2, (T+1)/2}

private theorem test_palette (hR : Sym R) (hsg : Signed R) (hs : Signs s) (T : ℝ) :
    Palette 1 (alphabet T) (swTest R s T) := by
  have off (x y : Fin n) (hne : x ≠ y) :
      swTest R s T x y = -1 ∨ swTest R s T x y = 0 := by
    simp only [swTest, shift, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.neg_apply,
      one_apply_ne hne, mul_zero, add_zero]
    rcases sw_values hsg hs x y with h | h
    · right; rw [h]; ring
    · left; rw [h]; ring
  refine ⟨fun _ => 0, Matrix.of (fun _ _ => -1), ?_, ?_, ?_⟩
  · intro x y
    simp only [swTest, shift, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.neg_apply,
      Matrix.one_apply, sw_sym hR s x y, eq_comm (a := x) (b := y)]
  · intro x y
    simp only [alphabet, Finset.mem_insert, Finset.mem_singleton]
    by_cases he : x = y
    · subst y
      right; right
      simp only [swTest, shift, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.neg_apply, one_apply_eq]
      rcases sw_values hsg hs x x with h | h
      · right; rw [h]; ring
      · left; rw [h]; ring
    · exact (off x y he).imp_right Or.inl
  · intro x y hne
    simpa [Pair] using off x y hne

private theorem rescale {k : ℕ} {T c : ℝ}
    (h : NegLe (shift (swTest R s T) c) k) :
    NegLe (shift (-(sw R s)) (T + 1 + 2*c)) k := by
  have he : shift (-(sw R s)) (T + 1 + 2*c) =
      (2 : ℝ) • shift (swTest R s T) c := by
    ext x y
    simp only [shift, swTest, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
    ring
  rw [he]
  intro V
  obtain ⟨u, hu, hq⟩ := h V
  refine ⟨u, hu, ?_⟩
  rw [q, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (by positivity) hq

/-- Below the cutoff, index the outputs by a positive order and a Boolean array. -/
private theorem small_bound (i n₀ : ℕ) : ∃ C : ℝ, ∀ n < n₀, ∀ (B : Bits n) (hn : 0 < n),
    eig (upd (matrix B) (signs B hn)) i ≤ C := by
  let val : (Σ m : {j : Fin n₀ // 0 < j.val}, Bits m.val.val) → ℝ := fun p =>
    eig (upd (matrix p.2) (signs p.2 p.1.property)) i
  obtain ⟨C, hC⟩ := (Set.finite_range val).bddAbove
  exact ⟨C, fun n h B hn => hC ⟨⟨⟨⟨n, h⟩, hn⟩, B⟩, rfl⟩⟩

private theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b <;> simp [sign]

end ProgramBoundAux
open ProgramBoundAux

/-- Retention for the actual final list suffices for a uniform sublevel bound. -/
theorem fromRetention : Hoffman.Alg.ProgramLaw → Hoffman.Alg.ProgramBound := by
  intro retain i hi t
  cases i with
  | zero => exact (Nat.lt_irrefl 0 hi).elim
  | succ k =>
    let T := max t 1
    have hT : 1 ≤ T := le_max_right _ _
    obtain ⟨N, c, _, globalize⟩ := localTheorem k 1 (alphabet T)
    obtain ⟨m, hm, exclude⟩ := obstruction k T hT
    obtain ⟨l, test⟩ := compress k m N T hT
    obtain ⟨n₀, retained⟩ := retain k m l hm
    obtain ⟨C, small⟩ := small_bound (k+1) n₀
    refine ⟨max C (T + 1 + 2*c), ?_⟩
    intro n hin B hn hsym ht
    rcases lt_or_ge n n₀ with hsmall | hlarge
    · exact le_max_of_le_left (small n hsmall B hn)
    have hR : Signed (matrix B) := fun x y => sign_cases (B x y)
    have hs : Signs (signs B hn) := fun x => sign_cases ((run B hn).val[x.val]?.getD false)
    have neg : NegLe (shift (-(matrix B)) T) k :=
      (spectral k n hin (matrix B) hsym T).mp (ht.trans (le_max_left _ _))
    obtain ⟨size, few⟩ := retained n hlarge B hn hsym (exclude _ _ hsym hR neg)
    have tests := test _ (matrix B) (signs B hn) (finish B hn).val.toFinset
      hsym hR hs neg size few
    have shifted := globalize _ _ (test_palette hsym hR hs T) tests
    rw [← (switching n (matrix B) hsym (signs B hn) hs).2 (k+1)]
    exact le_max_of_le_right
      ((spectral k n hin _ (sw_sym hsym (signs B hn)) _).mpr (rescale shifted))

end Hoffman.Alg
