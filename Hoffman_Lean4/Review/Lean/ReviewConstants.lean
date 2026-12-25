import HoffmanNatBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Function.Iterate

/-!
# A finite formula for each of the three integer recursions

* `width` is a sum of prefix products.
* `scale` iterates one growth map, starting at 1.
* `levels` sums test orders and maximizes shifts along one finite path.

The lemmas below are identities of natural numbers for all arguments.
Large constants are for symbolic reasoning. The selector never evaluates them.
-/

set_option autoImplicit false

open Finset Hoffman

namespace HoffmanReview.Constants

/-- After `j` updates `M ↦ 2M²` the budget equals `(2M)^(2^j)/2`.
At depth `r` take the product of the first `r` factors. The contribution
at `r = 0` is the empty product, equal to one. -/
def width (b M : ℕ) : ℕ :=
  ∑ r ∈ range (b + 1), ∏ j ∈ range r, (b + 1 - j) * ((2 * M)^(2^j) / 2)

/-- The division by two in the closed form is exact, including at `M = 0`. -/
theorem doubledBudget (M j : ℕ) :
    (2 * M)^(2^j) = 2 * ((fun z : ℕ => 2 * z^2)^[j] M) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ 2 j, pow_mul, ih, Function.iterate_succ_apply']
    rw [mul_pow, ← mul_assoc, pow_two]

/-- Splitting off the first factor recovers the one-vector recurrence. -/
theorem width_eq (b M : ℕ) : width b M = Eff.width b M := by
  induction b generalizing M with
  | zero => simp [width, Eff.width]
  | succ b ih =>
    rw [Eff.width, ← ih, width, width, sum_range_succ', mul_sum]
    simp only [range_zero, prod_empty]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro r _
    rw [prod_range_succ', mul_comm]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, doubledBudget,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), Function.iterate_zero_apply,
      Function.iterate_succ_apply]

/-- One growth step. The four terms protect the cloud, rounding,
exceptional set and remaining sample, respectively. -/
def growth (d M B : ℕ) : ℕ :=
  let K := Eff.exceptions M
  let b := Eff.order d M B
  let rounding := 4 * K * M * M * (b * width b M)^2 + 1
  max (max (Eff.cloudSize M) rounding) (max K (B + 1 + (B + 1) * K)) + 1

theorem growth_eq (d M : ℕ) : growth d M = Eff.grow d M := by
  funext B
  simp only [growth, width_eq, Eff.grow, Eff.roundSize, Eff.mass]

/-- The `j`th scale is the `j`-fold iterate at 1. -/
def scale (d M j : ℕ) : ℕ := (growth d M)^[j] 1

theorem scale_eq (d M j : ℕ) : scale d M j = Eff.scale d M j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold scale at *
    rw [Function.iterate_succ_apply', ih, growth_eq, Eff.scale]

/-- The maximum order needed at a single descent level. -/
def tests (d M : ℕ) : ℕ :=
  (range (d + 1)).sup fun j =>
    let h := scale d M (j + 1)
    max (h + 1) (Eff.order d M (scale d M j) * (h + 1))

/-- The worst discrepancy count multiplied by twice the entry budget. -/
def shift (d M : ℕ) : ℕ :=
  let count := (range (d + 1)).sup fun j =>
    let profile := Eff.profile M (Eff.cap d (scale d M j))
    d * (2 * M + 1 + 1) ^ (profile + 1) * Eff.ramSize (scale d M (j + 1))
  count * (M + M)

theorem tests_eq (d M : ℕ) : tests d M = Eff.baseN d M := by
  simp only [tests, scale_eq]
  rfl

theorem shift_eq (d M : ℕ) : shift d M = Eff.baseC d M := by
  simp only [shift, scale_eq]
  rfl

/-- Each pair records the number of types and the grid budget.
Both new coordinates use the same test order `b`. -/
def nextPair (p : ℕ × ℕ) : ℕ × ℕ :=
  let (d, M) := p
  let b := tests d M
  (Eff.typesNext d M b, 2 * M^2 * (b * width b M)^2 + 1)

theorem nextPair_eq (d M : ℕ) :
    nextPair (d, M) =
      (Eff.typesNext d M (Eff.baseN d M), Eff.gridNext M (Eff.baseN d M)) := by
  simp only [nextPair, tests_eq, width_eq, Eff.gridNext, Eff.mass]

/-- Read the same path of length `k + 1` twice, once for the sum and once
for the maximum. In particular `k = 0` includes the base level. -/
def levels (k d M : ℕ) : ℕ × ℕ :=
  let path := fun j => nextPair^[j] (d, M)
  (∑ j ∈ range (k + 1), tests (path j).1 (path j).2,
   (range (k + 1)).sup fun j => shift (path j).1 (path j).2)

private theorem sup_head (f : ℕ → ℕ) (n : ℕ) :
    (range (n + 1)).sup f = max (f 0) ((range n).sup fun j => f (j + 1)) := by
  have head : range (n + 1) = insert 0 ((range n).image (· + 1)) := by
    ext j
    cases j <;> simp
  rw [head, sup_insert, sup_image]
  rfl

/-- Remove the initial pair. The remaining path begins at `nextPair (d,M)`. -/
theorem levels_eq (k d M : ℕ) : levels k d M = Eff.levels k d M := by
  induction k generalizing d M with
  | zero => simp [levels, tests_eq, shift_eq, Eff.levels]
  | succ k ih =>
    rw [Eff.levels, ← ih]
    unfold levels
    dsimp only
    rw [sum_range_succ', sup_head, add_comm]
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, nextPair_eq,
      tests_eq, shift_eq]

/-- The two branches are the small-order estimate and the shifted estimate. -/
def bound (k T : ℕ) : ℕ :=
  let (N, c) := levels k 1 (T + 1)
  let columns := Eff.columns T N (Eff.minorityCap k T)
  max (2 * Eff.cutoff k columns) (T + 1 + 2 * c)

theorem bound_eq (k T : ℕ) : bound k T = Eff.bound k T := by
  simp only [bound, levels_eq, Eff.bound]

end HoffmanReview.Constants
