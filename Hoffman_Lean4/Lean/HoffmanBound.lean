import HoffmanDefs

/-! Assembly of the uniform switching bound and its monotone refinement. -/

noncomputable section
open Matrix
namespace Hoffman
namespace BoundAux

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

/-- All orders below the cutoff and their sign arrays form one finite family. -/
private theorem small_bound (s : Selector) (i n₀ : ℕ) :
    ∃ B : ℝ, ∀ n < n₀, ∀ R : Mat (Fin n), Signed R → eig (sw R (s n R)) i ≤ B := by
  let decode (m : ℕ) (a : Fin m → Fin m → Bool) : Mat (Fin m) :=
    Matrix.of fun x y => if a x y then 1 else -1
  let val : (Σ m : Fin n₀, Fin m.val → Fin m.val → Bool) → ℝ := fun p =>
    eig (sw (decode p.1 p.2) (s p.1 (decode p.1 p.2))) i
  obtain ⟨B, hB⟩ := (Set.finite_range val).bddAbove
  refine ⟨B, fun m hm A hA => hB ?_⟩
  let a : Fin m → Fin m → Bool := fun x y => decide (A x y = 1)
  have ha : decode m a = A := by
    ext x y
    by_cases h : A x y = 1
    · simp [decode, a, h]
    · simp only [decode, a, of_apply, decide_eq_true_eq, if_neg h]
      exact ((hA x y).resolve_left h).symm
  refine ⟨⟨⟨m, hm⟩, a⟩, ?_⟩
  change eig (sw (decode m a) (s m (decode m a))) i = _
  rw [ha]

end BoundAux
open BoundAux

/-- The selector is fixed before the eigenvalue index and the sublevel threshold. -/
theorem uniformStep : SpectralLaw → ObstructionLaw → SelectLaw → CompressLaw →
    (∀ k : ℕ, LocalLaw k) → UniformLaw := by
  intro spectral obstruction selection compress localLaw
  obtain ⟨s, signs, select⟩ := selection
  refine ⟨s, signs, ?_⟩
  intro i hi t
  cases i with
  | zero => exact (Nat.lt_irrefl 0 hi).elim
  | succ k =>
    let T := max t 1
    have hT : 1 ≤ T := le_max_right _ _
    obtain ⟨N, c, _, localTest⟩ := localLaw k 1 (alphabet T)
    obtain ⟨m, hm, noPattern⟩ := obstruction k T hT
    obtain ⟨l, sufficient⟩ := compress k m N T hT
    obtain ⟨n₀, findQ⟩ := select k m l hm
    obtain ⟨B, small⟩ := small_bound s (k+1) n₀
    refine ⟨max B (T + 1 + 2*c), ?_⟩
    intro n hn R hR hsg ht
    rcases lt_or_ge n n₀ with hsmall | hlarge
    · exact le_max_of_le_left (small n hsmall R hsg)
    have neg : NegLe (shift (-R) T) k :=
      (spectral k n hn R hR T).mp (ht.trans (le_max_left _ _))
    obtain ⟨Q, size, few⟩ := findQ n hlarge R hR hsg (noPattern _ R hR hsg neg)
    have tests := sufficient _ R (s n R) Q hR hsg (signs n R) neg size few
    have shifted := localTest _ _ (test_palette hR hsg (signs n R) T) tests
    exact le_max_of_le_right ((spectral k n hn _ (sw_sym hR (s n R)) _).mpr (rescale shifted))

/-- The envelope includes zero even when no matrix meets the threshold. -/
theorem monotoneStep : UniformLaw → MinLaw → SwitchLaw → ZeroLaw → SharpAnswers := by
  intro uniform minimum switching column i hi
  obtain ⟨s, signs, bound⟩ := uniform
  have best_le (n : ℕ) (R : Mat (Fin n)) (v : Fin n → ℝ) (hv : Signs v) :
      best R i ≤ eig (sw R v) i :=
    (minimum n R i).2 ⟨⟨v, hv⟩, rfl⟩
  let S (t : ℝ) : Set ℝ := {b | b = 0 ∨ ∃ n ≥ i, ∃ R : Mat (Fin n),
    Sym R ∧ Signed R ∧ eig R i ≤ t ∧ best R i = b}
  have zero_mem (t : ℝ) : (0 : ℝ) ∈ S t := Or.inl rfl
  have bounded (t : ℝ) : BddAbove (S t) := by
    obtain ⟨C, hC⟩ := bound i hi t
    refine ⟨max 0 C, ?_⟩
    intro b hb
    rcases hb with rfl | ⟨n, hn, R, hR, hsg, ht, rfl⟩
    · exact le_max_left _ _
    · exact le_max_of_le_right ((best_le n R (s n R) (signs n R)).trans (hC n hn R hR hsg ht))
  refine ⟨fun t => sSup (S t), ?_, ?_, ?_⟩
  · intro a b hab
    apply csSup_le_csSup (bounded b) ⟨0, zero_mem a⟩
    intro x hx
    rcases hx with h | ⟨n, hn, R, hR, hsg, ht, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨n, hn, R, hR, hsg, ht.trans hab, he⟩
  · intro t ht
    apply le_antisymm _ (le_csSup (bounded t) (zero_mem t))
    apply csSup_le ⟨0, zero_mem t⟩
    intro b hb
    rcases hb with rfl | ⟨n, hn, R, hR, hsg, he, rfl⟩
    · exact le_rfl
    · let j : Fin n := ⟨0, hi.trans_le hn⟩
      have hj : Signs (fun x => R x j) := fun x => hsg x j
      apply (best_le n R _ hj).trans
      rw [(switching n R hR _ hj).2 i]
      exact column i hi n hn R hR hsg (he.trans ht) j
  · intro n hn R hR hsg
    exact le_csSup (bounded (eig R i)) (Or.inr ⟨n, hn, R, hR, hsg, le_rfl, rfl⟩)

end Hoffman
