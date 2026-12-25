import HoffmanProgram
import Lean.Data.Json

/-!
A JSON interface to the executable selector. Matrix validation, decoding and
serialization are outside the counted entry-query model. Only the program
imported from HoffmanProgram is used to choose the signs.
-/
open Lean Hoffman.Alg

namespace SelectorCLI

def solve (rows : Array (Array Int)) : Except String Json := do
  let n := rows.size
  if hn : 0 < n then
    for row in rows do
      unless row.size == n do throw "matrix must be square"
      for v in row do
        unless v == 1 || v == -1 do throw "expected only -1 and 1"
    for x in [:n] do
      for y in [:x] do
        unless rows[x]![y]! == rows[y]![x]! do throw "matrix must be symmetric"
    let B : Bits n := fun x y => rows[x.val]![y.val]! == 1
    let result := run B hn
    let signs := result.val.map (fun b => if b then (1 : Int) else -1)
    return Json.mkObj [("n", toJson n), ("signs", toJson signs), ("queries", toJson result.cost)]
  else
    throw "positive order required"

def execute (batch : Bool) (s : String) : Except String Json := do
  let j ← Json.parse s
  if batch then
    let data : Array (Array (Array Int)) ← fromJson? j
    return .arr (← data.mapM solve)
  else
    solve (← fromJson? j)

end SelectorCLI

def main (args : List String) : IO UInt32 := do
  unless args == [] || args == ["--batch"] do
    IO.eprintln "Usage: lake env lean --run Select.lean [--batch] < matrix.json"
    return 2
  let input ← (← IO.getStdin).readToEnd
  match SelectorCLI.execute (args == ["--batch"]) input with
  | .ok result => IO.println result.compress; return 0
  | .error message => IO.eprintln message; return 1

