import HoffmanProgram
import Mathlib.Logic.Function.Iterate

/-!
# The parameter-free selector as three finite operations

A row scan partitions the active list and stores its cost. Use the original
`scan`, `vote`, `larger` and `score` so the tie rules are visible. Every
identity compares the full `Counted` object, including the number of queries.
-/

set_option autoImplicit false

open Hoffman

namespace HoffmanReview.Selector

open Alg (Bits Rows Groups Counted scan vote larger score)

variable {n : ℕ} (B : Bits n)

/-- The state holds the active list, the two lists already recorded, and
the cumulative cost. An empty active list leaves the state unchanged. -/
def recordStep : Rows n × Counted (Groups n) → Rows n × Counted (Groups n)
  | ([], saved) => ([], saved)
  | (x :: xs, saved) =>
    let row := scan B x xs
    let active := (larger row.val).take ((xs.length + 1) / 2)
    let pos := saved.val.1
    let neg := saved.val.2
    let sides := if vote row.val then (pos ++ [x], neg) else (pos, neg ++ [x])
    (active, ⟨sides, saved.cost + row.cost⟩)

/-- Operation 1. Start with empty records and take `j` forward steps. -/
def record (j : ℕ) (U : Rows n) : Counted (Groups n) :=
  ((recordStep B)^[j] (U, ⟨([], []), 0⟩)).2

/-- Loop invariant. The final records are the old prefixes followed by
the records from the remaining list. Query counts add in the same order. -/
private theorem record_prefix (j : ℕ) (U : Rows n) (saved : Counted (Groups n)) :
    ((recordStep B)^[j] (U, saved)).2 =
      let later := Alg.record B j U
      ⟨(saved.val.1 ++ later.val.1, saved.val.2 ++ later.val.2), saved.cost + later.cost⟩ := by
  induction j generalizing U saved with
  | zero => simp [Alg.record]
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases U with
    | nil =>
      rw [recordStep, ih]
      cases j <;> simp [Alg.record]
    | cons x xs =>
      rw [recordStep, ih, Alg.record]
      dsimp only
      split <;> simp [Nat.add_assoc]

theorem record_eq (j : ℕ) : record B j = Alg.record B j := by
  funext U
  simp [record, record_prefix]

/-- Keep the larger recorded class. Ties go to the positive class. -/
def start : Counted (Rows n) :=
  let saved := record B (Nat.log 2 n + 1) (List.finRange n)
  ⟨larger saved.val, saved.cost⟩

theorem start_eq : start B = Alg.start B := by
  unfold start
  rw [record_eq]
  rfl

/-- Compare a candidate against the incumbent, rescanning both.
The earlier row wins a tie. -/
def compareRows (U : Rows n) (x : Fin n) (current : Counted (Fin n)) : Counted (Fin n) :=
  let a := scan B x U
  let b := scan B current.val U
  ⟨if score b.val ≤ score a.val then x else current.val, current.cost + a.cost + b.cost⟩

/-- Operation 2. The right fold preserves the original leftmost tie break. -/
def chooseRow (U : Rows n) (fallback : Fin n) (xs : Rows n) : Counted (Fin n) :=
  xs.foldr (compareRows B U) ⟨fallback, 0⟩

theorem chooseRow_eq (U : Rows n) (fallback : Fin n) (xs : Rows n) :
    chooseRow B U fallback xs = Alg.chooseRow B U fallback xs := by
  induction xs with
  | nil => rw [Alg.chooseRow]; rfl
  | cons x xs ih =>
    rw [Alg.chooseRow, ← ih]
    rfl

variable (hn : 0 < n)

/-- Keep the first ⌈|U|/2⌉ positions on the selected majority side. -/
def cut (U : Rows n) : Counted (Rows n) :=
  let selected := chooseRow B U ⟨0, hn⟩ (List.finRange n)
  let row := scan B selected.val U
  ⟨(larger row.val).take ((U.length + 1) / 2), selected.cost + row.cost⟩

theorem cut_eq (U : Rows n) : cut B hn U = Alg.cut B hn U := by
  unfold cut
  rw [chooseRow_eq]
  rfl

/-- One transition acts on an active list and its cumulative cost. -/
def cutStep (state : Counted (Rows n)) : Counted (Rows n) :=
  let step := cut B hn state.val
  ⟨step.val, state.cost + step.cost⟩

/-- Operation 3. Iterate this transition exactly `j` times. -/
def rounds (Q : Rows n) (j : ℕ) : Counted (Rows n) :=
  (cutStep B hn)^[j] ⟨Q, 0⟩

theorem rounds_eq (Q : Rows n) (j : ℕ) : rounds B hn Q j = Alg.rounds B hn Q j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold rounds at *
    rw [Function.iterate_succ_apply', ih, Alg.rounds]
    simp only [cutStep, cut_eq]

/-- Record once, then cut a logarithmic number of times. -/
def finish : Counted (Rows n) :=
  let seed := start B
  let kept := rounds B hn seed.val (Nat.log 4 seed.val.length)
  ⟨kept.val, seed.cost + kept.cost⟩

theorem finish_eq : finish B hn = Alg.finish B hn := by
  unfold finish
  simp only [start_eq, rounds_eq]
  rfl

/-- Vote on the final list. There is no index, threshold or spectral input. -/
def run : Counted (List Bool) :=
  let kept := finish B hn
  let rows := (List.finRange n).map (fun x => scan B x kept.val)
  ⟨rows.map (fun row => vote row.val), kept.cost + (rows.map Counted.cost).sum⟩

/-- Equality of the returned bits in order and the exact query count.
No symmetry premise is needed to compare implementations. -/
theorem run_eq : run B hn = Alg.run B hn := by
  unfold run
  rw [finish_eq]
  rfl

end HoffmanReview.Selector
