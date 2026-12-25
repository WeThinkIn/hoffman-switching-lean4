import ReviewSelector
import Lean.Data.Json

/-!
Run the iteration and fold formulas on the same batches used by the
original CLI. This is an executable test client. The all-input comparison
is the Lean theorem `HoffmanReview.Selector.run_eq`.

Input is a JSON list of nonempty square sign arrays. The test generator
also enforces symmetry. The equality of programs does not require it.
-/

open Lean
set_option autoImplicit false

namespace ReadableBatch

def solve (rows : Array (Array Int)) : Except String Json := do
  let n := rows.size
  if hn : 0 < n then
    for row in rows do
      unless row.size == n do throw "matrix must be square"
      unless row.all (fun x => x == -1 || x == 1) do throw "expected only -1 and 1"
    let B : Hoffman.Alg.Bits n := fun i j => rows[i.val]![j.val]! == 1
    let result := HoffmanReview.Selector.run B hn
    let signs := result.val.map fun b => if b then (1 : Int) else -1
    return Json.mkObj [("n", toJson n), ("signs", toJson signs), ("queries", toJson result.cost)]
  else
    throw "positive order required"

def batch (input : String) : Except String Json := do
  let rows : Array (Array (Array Int)) ← fromJson? (← Json.parse input)
  return .arr (← rows.mapM solve)

end ReadableBatch

def main : IO UInt32 := do
  match ReadableBatch.batch (← (← IO.getStdin).readToEnd) with
  | .ok result => IO.println result.compress; return 0
  | .error message => IO.eprintln message; return 1
