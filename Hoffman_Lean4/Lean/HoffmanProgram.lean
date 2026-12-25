import Mathlib.Data.Nat.Log
import Mathlib.Data.List.FinRange

/-!
An executable form of Hoffman's switching rule. Each input entry is a Boolean
with true meaning +1. The single access site is the map in scan. The cost field
records entry queries, excluding all other work such as list traversal.
-/
namespace Hoffman.Alg

abbrev Bits (n : ℕ) := Fin n → Fin n → Bool
abbrev Rows (n : ℕ) := List (Fin n)
abbrev Groups (n : ℕ) := Rows n × Rows n

structure Counted (α : Type) where
  val : α
  cost : ℕ
deriving Repr

variable {n : ℕ}

/-- One sample of each requested position. The two filters act on saved bits. -/
def scan (B : Bits n) (x : Fin n) (U : Rows n) : Counted (Groups n) :=
  let reads := U.map fun y => (y, B x y)
  let pos := (reads.filter fun p => p.2).map Prod.fst
  let neg := (reads.filter fun p => !p.2).map Prod.fst
  ⟨(pos, neg), reads.length⟩

def vote (G : Groups n) : Bool := decide (G.2.length ≤ G.1.length)
def larger (G : Groups n) : Rows n := if vote G then G.1 else G.2
def score (G : Groups n) : ℕ := min G.1.length G.2.length

/-- Split by the first remaining row. Record that vertex in the group of
the majority color and continue on the first half of the active positions. -/
def record (B : Bits n) : ℕ → Rows n → Counted (Groups n)
  | 0, _ => ⟨([], []), 0⟩
  | _+1, [] => ⟨([], []), 0⟩
  | j+1, x :: xs =>
    let row := scan B x xs
    let rest := record B j ((larger row.val).take ((xs.length+1)/2))
    let out := if vote row.val then (x :: rest.val.1, rest.val.2)
               else (rest.val.1, x :: rest.val.2)
    ⟨out, row.cost + rest.cost⟩

def start (B : Bits n) : Counted (Rows n) :=
  let r := record B (Nat.log 2 n + 1) (List.finRange n)
  ⟨larger r.val, r.cost⟩

/-- Maximum minority count with ties resolved by the first row in order.
Rechecking the incumbent makes the comparison cost explicit. -/
def chooseRow (B : Bits n) (U : Rows n) (fallback : Fin n) :
    Rows n → Counted (Fin n)
  | [] => ⟨fallback, 0⟩
  | x :: xs =>
    let tail := chooseRow B U fallback xs
    let a := scan B x U
    let b := scan B tail.val U
    ⟨if score b.val ≤ score a.val then x else tail.val, tail.cost + a.cost + b.cost⟩

def cut (B : Bits n) (hn : 0 < n) (U : Rows n) : Counted (Rows n) :=
  let index := chooseRow B U ⟨0, hn⟩ (List.finRange n)
  let row := scan B index.val U
  ⟨(larger row.val).take ((U.length+1)/2), index.cost + row.cost⟩

def rounds (B : Bits n) (hn : 0 < n) (Q : Rows n) : ℕ → Counted (Rows n)
  | 0 => ⟨Q, 0⟩
  | j+1 =>
    let prev := rounds B hn Q j
    let step := cut B hn prev.val
    ⟨step.val, prev.cost + step.cost⟩

def finish (B : Bits n) (hn : 0 < n) : Counted (Rows n) :=
  let a := start B
  let b := rounds B hn a.val (Nat.log 4 a.val.length)
  ⟨b.val, a.cost + b.cost⟩

def run (B : Bits n) (hn : 0 < n) : Counted (List Bool) :=
  let a := finish B hn
  let answers := (List.finRange n).map (fun x => scan B x a.val)
  ⟨answers.map (fun p => vote p.val), a.cost + (answers.map Counted.cost).sum⟩

/-- The positive entries of J − 2A(C₅). -/
def fiveCycle : Bits 5 := fun x y =>
  !(((x.val + 1) % 5 == y.val) || ((y.val + 1) % 5 == x.val))

end Hoffman.Alg
