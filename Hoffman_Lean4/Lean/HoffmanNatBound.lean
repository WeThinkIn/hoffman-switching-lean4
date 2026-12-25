import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range

/-!
Natural-number formulas for a uniform spectral bound. They use the
one-vector descent, so the constants differ from a full-block recurrence.
All parameters and results in this module are natural numbers. The values
quickly exceed feasible machine resources. Never expand a full example
just to select a vector.
-/
namespace Hoffman.Eff

/-- Coordinate bound for negative integer certificates up to order b. -/
def width : ℕ → ℕ → ℕ
  | 0, _ => 1
  | b+1, M => 1 + (b+2) * M * width b (2*M^2)

def mass (b M : ℕ) : ℕ := b * width b M

/-- Bounds for homogeneous labels. -/
def sampleSize (M : ℕ) : ℕ := M * (2*M+1)^2 + 1
def exceptions (M : ℕ) : ℕ := (2 * sampleSize M + 1) * sampleSize M
def cloudSize (M : ℕ) : ℕ := 2 * exceptions M + 2 * sampleSize M + 2

/-- For rounding, a nonzero negative test has energy at most -1/q. -/
def roundSize (M K b : ℕ) : ℕ := 4 * K * M * M * (mass b M)^2 + 1

def profile (M a : ℕ) : ℕ := a + (a+1)*M
def fitSize (M a : ℕ) : ℕ := max (max 5 (2*M + 3)) (a+1 + 2*((a+1)*M))
def cap (d B : ℕ) : ℕ := d*(B+1)
def order (d M B : ℕ) : ℕ := max 2 (fitSize M (cap d B))
def grow (d M B : ℕ) : ℕ :=
  max (max (cloudSize M) (roundSize M (exceptions M) (order d M B)))
    (max (exceptions M) (B + 1 + (B + 1) * exceptions M)) + 1

def scale (d M : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => grow d M (scale d M j)

def need (d M j : ℕ) : ℕ :=
  let B := scale d M j
  let h := scale d M (j+1)
  max (h+1) (order d M B * (h+1))

def ramSize (h : ℕ) : ℕ := 2^(h+h)
def badCount (d M j : ℕ) : ℕ :=
  let B := scale d M j
  let h := scale d M (j+1)
  d * (2*M+1+1) ^ (profile M (cap d B) + 1) * ramSize h

def baseN (d M : ℕ) : ℕ := (Finset.range (d+1)).sup (need d M)
def baseD (d M : ℕ) : ℕ := (Finset.range (d+1)).sup (badCount d M)
def baseC (d M : ℕ) : ℕ := baseD d M * (M+M)

/-- Updated type budget. Both budgets take the old test order b as input. -/
def typesNext (d M b : ℕ) : ℕ := d * (2*M+1)^b
def gridNext (M b : ℕ) : ℕ := 2 * M^2 * (mass b M)^2 + 1

/-- First coordinate = test order. Second coordinate = scalar shift. -/
def levels : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, d, M => (baseN d M, baseC d M)
  | k+1, d, M =>
    let b := baseN d M
    let r := levels k (typesNext d M b) (gridNext M b)
    (b + r.1, max (baseC d M) r.2)

/-- The index is i = k+1. T is the positive integer spectral ceiling. -/
def minorityCap (k T : ℕ) : ℕ :=
  let i := k+1
  (i * ((i+1)^i)^2 * i) * (T+i) * (T+2) * i + 2

def columns (T N m : ℕ) : ℕ := (T*N+1) + N*(m+1)
def cutoff (k l : ℕ) : ℕ := 2^(2 * 4^(max (k+1) l))

def bound (k T : ℕ) : ℕ :=
  let r := levels k 1 (T+1)
  let l := columns T r.1 (minorityCap k T)
  max (2 * cutoff k l) (T+1 + 2*r.2)

/-- A monotone majorant on integer ceilings. -/
def envelope (k T : ℕ) : ℕ :=
  (Finset.range (T+1)).sup (fun j => bound k (max 1 j))

end Hoffman.Eff

