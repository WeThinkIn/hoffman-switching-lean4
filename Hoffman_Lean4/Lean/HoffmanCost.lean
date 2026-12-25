import HoffmanCompanionDefs

/-! Indexed bit queries charged by the executable selector. -/
namespace Hoffman.Alg

variable {n : ℕ} (B : Bits n)

private theorem scan_cost (x : Fin n) (U : Rows n) : (scan B x U).cost = U.length := by
  simp [scan]

private theorem record_bounds (j : ℕ) (U : Rows n) :
    (record B j U).cost ≤ U.length * j ∧
    (record B j U).val.1.length + (record B j U).val.2.length ≤ j := by
  induction j generalizing U with
  | zero => simp [record]
  | succ j ih =>
    cases U with
    | nil => simp [record]
    | cons x xs =>
      let V := (larger (scan B x xs).val).take ((xs.length + 1) / 2)
      have hV : V.length ≤ xs.length + 1 := by
        simp only [V, List.length_take]
        omega
      obtain ⟨hc, hl⟩ := ih V
      constructor
      · change (scan B x xs).cost + (record B j V).cost ≤ (xs.length + 1) * (j + 1)
        rw [scan_cost, Nat.mul_succ]
        have := hc.trans (Nat.mul_le_mul_right j hV)
        omega
      · simp only [record]
        split <;> simp only [List.length_cons] <;> unfold V at hl <;> omega

private theorem start_bounds :
    (start B).cost ≤ n * (Nat.log 2 n + 1) ∧ (start B).val.length ≤ Nat.log 2 n + 1 := by
  obtain ⟨hc, hl⟩ := record_bounds B (Nat.log 2 n + 1) (List.finRange n)
  rw [List.length_finRange] at hc
  refine ⟨hc, ?_⟩
  simp only [start, larger]
  split <;> omega

private theorem choose_cost (U : Rows n) (fallback : Fin n) (xs : Rows n) :
    (chooseRow B U fallback xs).cost = 2 * xs.length * U.length := by
  induction xs with
  | nil => simp [chooseRow]
  | cons x xs ih =>
    simp only [chooseRow, scan_cost, ih, List.length_cons]
    ring

variable (hn : 0 < n)

private theorem cut_cost (U : Rows n) : (cut B hn U).cost = (2 * n + 1) * U.length := by
  simp only [cut, choose_cost, scan_cost, List.length_finRange, Nat.add_mul, one_mul]

private theorem cut_size (U : Rows n) : 2 * (cut B hn U).val.length ≤ U.length + 1 := by
  simp only [cut, List.length_take]
  omega

/-- Reserve twice the cost of a cut on the surviving list. Each rounding up
    consumes at most one additional column's worth of queries. -/
private theorem rounds_budget (Q : Rows n) (j : ℕ) :
    (rounds B hn Q j).cost + (2 * n + 1) * (2 * (rounds B hn Q j).val.length) ≤
      (2 * n + 1) * (2 * Q.length + j) := by
  induction j with
  | zero => simp [rounds]
  | succ j ih =>
    let U := (rounds B hn Q j).val
    have hstep : U.length + 2 * (cut B hn U).val.length ≤ 2 * U.length + 1 := by
      have := cut_size B hn U
      omega
    simp only [rounds, cut_cost]
    rw [Nat.add_assoc, ← Nat.mul_add]
    apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * n + 1) hstep) _)
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_succ (2 * Q.length) j, Nat.mul_succ]
    exact Nat.add_le_add_right ih _

private theorem vote_cost (U xs : Rows n) :
    ((xs.map fun x => scan B x U).map Counted.cost).sum = xs.length * U.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, scan_cost, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

/-- The charged query bound holds for every Boolean input of positive order. -/
theorem reads : CostLaw := by
  intro n B hn
  let Q := (start B).val
  let j := Nat.log 4 Q.length
  let last := rounds B hn Q j
  have hfinal : n * last.val.length ≤ (2 * n + 1) * (2 * last.val.length) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hrounds : last.cost + n * last.val.length ≤ (2 * n + 1) * (2 * Q.length + j) :=
    (Nat.add_le_add_left hfinal _).trans (rounds_budget B hn Q j)
  obtain ⟨hc, hQ⟩ := start_bounds B
  have hj : j ≤ Q.length := Nat.log_le_self 4 _
  have hbudget : (2 * n + 1) * (2 * Q.length + j) ≤ (3 * n) * (3 * (Nat.log 2 n + 1)) := by
    change Q.length ≤ _ at hQ
    exact Nat.mul_le_mul (by omega) (by omega)
  simp only [run, vote_cost, List.length_finRange, finish]
  rw [Nat.add_assoc]
  apply le_trans (Nat.add_le_add hc (hrounds.trans hbudget))
  rw [show n * (Nat.log 2 n + 1) + 3 * n * (3 * (Nat.log 2 n + 1)) =
      10 * n * (Nat.log 2 n + 1) by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end Hoffman.Alg
