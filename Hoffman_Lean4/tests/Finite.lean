import ReviewRoot

/-!
Readable checks for finite expressions. The main theorems do not use these
examples. In particular do not attempt to evaluate the full spectral bound.
-/

open Hoffman HoffmanReview
set_option autoImplicit false

-- Width 2 has the three terms 1, 3 and 12.
example : Constants.width 0 0 = 1 := by decide +kernel
example : Constants.width 2 1 = 1 + 3 + 12 := by decide +kernel
example : Constants.width 3 1 = 413 := by decide +kernel

-- A tie in a scan is positive. In a row comparison the first row wins.
example : Alg.vote (n := 2) ([0], [1]) = true := by decide +kernel
example : (Selector.chooseRow (n := 2) (fun _ _ => true) [0, 1] 1 [0, 1]).val = 0 := by
  decide +kernel

-- Empty active lists are fixed points of the forward loop.
example : (Selector.record (n := 0) (fun _ _ => false) 4 []).cost = 0 := by decide +kernel
example : (Selector.run (n := 1) (fun _ _ => false) (by decide)).val = [false] := by
  decide +kernel

-- On the cycle the first recording visits vertices 0, 2 and 3.
example : (Selector.run Alg.fiveCycle (by decide)).val = [true, true, true, true, false] := by
  decide +kernel
example : (Selector.run Alg.fiveCycle (by decide)).cost = 15 := by decide +kernel
example : (fixedRun 2 3 Alg.fiveCycle (by decide)).cost = 0 := by decide +kernel

#eval (Constants.width 0 0, Constants.width 2 1, Constants.width 3 1)
#eval Selector.record Alg.fiveCycle 3 (List.finRange 5)
#eval Selector.run Alg.fiveCycle (by decide)
