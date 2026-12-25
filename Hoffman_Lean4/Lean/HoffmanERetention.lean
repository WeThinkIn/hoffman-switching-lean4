import HoffmanEffectiveDefs
import HoffmanRecord
import HoffmanCut

/-!
Explicit retention for the executable selector. We adapt the private arguments
of HoffmanRetention to the prescribed cutoff and the proved list operations.
-/
namespace Hoffman.Eff
open Alg

namespace RetentionAux
open Finset
open SelectorAux (minority minority_mono small_minority)

/-- The order cutoff gives both the required depth and a lower bound for
what survives that many rounded halvings. -/
private theorem depth {n h k l : ℕ} (hn : cutoff k l ≤ n)
    (hh : Nat.log 2 n + 1 ≤ 2 * h) :
    max (k + 1) l ≤ Nat.log 4 h ∧ 2 ^ Nat.log 4 h * 2 ^ Nat.log 4 h ≤ h := by
  unfold cutoff at hn
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hbig : 4 ^ max (k + 1) l ≤ h := by omega
  have hpos : 0 < h := lt_of_lt_of_le (by positivity) hbig
  refine ⟨Nat.le_log_of_pow_le (by decide) hbig, ?_⟩
  rw [← mul_pow]
  exact Nat.pow_log_le_self 4 hpos.ne'

/-- A large minority on a nested terminal set forces a triangular pattern.
Only constancy on the next set is needed, even when the majority was trimmed. -/
private theorem pattern {X : Type} (R : Mat X) (U : ℕ → Finset X)
    (nested : Antitone U) {c : ℝ} (hom : Hom R (U 0) c) (hc : c = 1 ∨ c = -1)
    (step : ∀ i, ∃ x, (∀ z, minority R (U i) z ≤ minority R (U i) x) ∧
      ∃ a : ℝ, ∀ y ∈ U (i + 1), R x y = a)
    {k m r : ℕ} (hm : 2 ≤ m) (hr : k + 1 ≤ r)
    (z : X) (hz : m ≤ minority R (U r) z) : Pattern R k m := by
  classical
  choose row maximal constant using step
  let x (i : Fin (k + 1)) := row i.val
  have sub (i : Fin (k + 1)) : U i.val ⊆ U 0 := nested (Nat.zero_le _)
  have balanced (i : Fin (k + 1)) : m ≤ minority R (U i.val) (x i) :=
    hz.trans ((minority_mono R (nested (i.isLt.le.trans hr)) z).trans (maximal i.val z))
  have later (i j : Fin (k + 1)) (h : i < j) : ∃ a, ∀ y ∈ U j.val, R (x i) y = a := by
    obtain ⟨a, ha⟩ := constant i.val
    exact ⟨a, fun y hy => ha y (nested (show i.val + 1 ≤ j.val from h) hy)⟩
  have outside (i : Fin (k + 1)) : x i ∉ U 0 := by
    intro hi
    have bound : minority R (U i.val) (x i) ≤ 1 :=
      small_minority R (a := c) fun y hy => hom _ hi y (sub i hy)
    exact (by decide : ¬ (2 : ℕ) ≤ 1) (hm.trans ((balanced i).trans bound))
  have different (i j : Fin (k + 1)) (h : i < j) : x i ≠ x j := by
    obtain ⟨a, ha⟩ := later i j h
    have bound : minority R (U j.val) (x i) ≤ 1 :=
      small_minority R (a := a) fun y hy _ => ha y hy
    intro he
    rw [he] at bound
    exact (by decide : ¬ (2 : ℕ) ≤ 1) (hm.trans ((balanced j).trans bound))
  have inj : Function.Injective x := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => different j i h he.symm)
      (le_of_not_gt fun h => different i j h he)
  have sizes (i) := le_min_iff.mp (balanced i)
  choose P hP pcard using fun i => exists_subset_card_eq (sizes i).1
  choose N hN ncard using fun i => exists_subset_card_eq (sizes i).2
  have ps (i) : P i ⊆ U i.val := (hP i).trans (filter_subset _ _)
  have ns (i) : N i ⊆ U i.val := (hN i).trans (filter_subset _ _)
  refine ⟨U 0, c, x, P, N, hom, hc, inj, outside, ?_, ?_⟩
  · intro i
    exact ⟨(ps i).trans (sub i), (ns i).trans (sub i), pcard i, ncard i,
      fun _ hy => (mem_filter.mp (hP i hy)).2, fun _ hy => (mem_filter.mp (hN i hy)).2⟩
  · intro i j h
    obtain ⟨a, ha⟩ := later i j h
    exact ⟨a, fun y hy => ha y (union_subset (ps j) (ns j) hy)⟩

/-- Track lists throughout the iteration so that the cut law applies at each
step. Passing to finite sets preserves their lengths by duplicate-freeness. -/
private theorem control {n : ℕ} (B : Bits n) (hn : 0 < n)
    (Q : Rows n) (hq : Q.Nodup) {c : ℝ} (hc : c = 1 ∨ c = -1)
    (hom : Hom (matrix B) Q.toFinset c) {k m r : ℕ} (hm : 2 ≤ m)
    (hr : k + 1 ≤ r) (avoid : ¬ Pattern (matrix B) k m) :
    (rounds B hn Q r).val.Nodup ∧
    Q.length ≤ 2 ^ r * (rounds B hn Q r).val.toFinset.card ∧
    ∀ x, minority (matrix B) (rounds B hn Q r).val.toFinset x < m := by
  let L (j : ℕ) := (rounds B hn Q j).val
  let U (j : ℕ) := (L j).toFinset
  have next (j : ℕ) : L (j + 1) = (cut B hn (L j)).val := by
    simp only [L, rounds]
  have distinct (j : ℕ) : (L j).Nodup := by
    induction j with
    | zero => simpa only [L, rounds] using hq
    | succ j ih => rw [next]; exact (cutCorrect n B hn (L j) ih).1
  have cut_spec (j : ℕ) := cutCorrect n B hn (L j) (distinct j)
  have nested : Antitone U := by
    apply antitone_nat_of_succ_le
    intro j
    change (L (j+1)).toFinset ⊆ (L j).toFinset
    rw [next]
    exact (cut_spec j).2.1
  have size (j : ℕ) : Q.length ≤ 2 ^ j * (L j).length := by
    induction j with
    | zero => simp [L, rounds]
    | succ j ih =>
      rw [pow_succ, mul_assoc, next, (cut_spec j).2.2.1]
      exact ih.trans (Nat.mul_le_mul_left _ (by omega))
  refine ⟨distinct r, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (distinct r)]
    exact size r
  · intro x
    apply lt_of_not_ge
    intro hx
    apply avoid
    refine pattern (matrix B) U nested (by simpa only [U, L, rounds] using hom) hc ?_ hm hr x hx
    intro j
    obtain ⟨i, hi, a, ha⟩ := (cut_spec j).2.2.2
    refine ⟨i, hi, a, fun y hy => ha y ?_⟩
    change y ∈ (L (j + 1)).toFinset at hy
    rw [next, List.mem_toFinset] at hy
    exact hy

end RetentionAux

/-- At the specified order the actual list of columns is long enough, and
its decoded votes have at most m exceptions in each row. -/
theorem retained : Retained := by
  intro k m l hm n hn B hpos sym avoid
  obtain ⟨hq, hsize, _, c, hc, hom⟩ := homogeneous n hpos B sym
  let r := Nat.log 4 (start B).val.length
  obtain ⟨hd, hp⟩ := RetentionAux.depth hn hsize
  have hr : k + 1 ≤ r := (le_max_left _ _).trans hd
  obtain ⟨hfinal, bound, small⟩ :=
    RetentionAux.control B hpos (start B).val hq hc hom hm hr avoid
  constructor
  · have hl : l ≤ r := (le_max_right _ _).trans hd
    exact (hl.trans (show r < 2 ^ r from Nat.lt_two_pow_self).le).trans
      (Nat.le_of_mul_le_mul_left (hp.trans bound) (by positivity))
  · have signed : Signed (matrix B) := by
      intro x y
      change Alg.sign (B x y) = 1 ∨ Alg.sign (B x y) = -1
      cases B x y <;> simp [Alg.sign]
    intro x
    rw [(voteCorrect n B hpos).2 hfinal x]
    exact SelectorAux.few_vote (matrix B) signed _ x (small x).le

end Hoffman.Eff
