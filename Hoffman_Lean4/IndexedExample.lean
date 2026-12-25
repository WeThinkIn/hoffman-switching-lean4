import HoffmanProgram
import Lean.Data.Json

/-! An indexed input of order 32768. Its matrix has negative diagonal and
positive off-diagonal entries. No dense array is materialized. This is a
runtime regression test for the formalized algorithm. -/

open Hoffman.Alg Lean

def main : IO UInt32 := do
  let n := 32768
  let B : Bits n := fun x y => x != y
  let out := run B (by decide)
  if out.val.length != n || !(out.val.all id) || out.cost != 1769479 then
    IO.eprintln "Unexpected result in the indexed example"
    return 1
  IO.println (Json.mkObj [("n", toJson n), ("queries", toJson out.cost),
    ("allSignsPositive", toJson true), ("outputLength", toJson out.val.length)]).compress
  return 0
