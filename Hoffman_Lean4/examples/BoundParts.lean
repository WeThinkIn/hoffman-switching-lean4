import HoffmanNatBound

/-!
Small checks for the integer subroutines. These calculations use neither a
real-valued oracle nor a spectral approximation. Never evaluate the full
levels, bound or envelope on a concrete input merely to choose signs.
-/
open Hoffman.Eff

example : width 2 1 = 16 := by decide +kernel
example : mass 2 1 = 32 := by decide +kernel
example : sampleSize 1 = 10 := by decide +kernel
example : exceptions 1 = 210 := by decide +kernel
example : cloudSize 1 = 442 := by decide +kernel
example : roundSize 1 (exceptions 1) 2 = 860161 := by decide +kernel
example : gridNext 1 2 = 2049 := by decide +kernel
example : typesNext 1 1 2 = 9 := by decide +kernel
example : minorityCap 2 1 = 1327106 := by decide +kernel

#eval (width 2 1, mass 2 1, sampleSize 1, exceptions 1, cloudSize 1)
#eval (roundSize 1 (exceptions 1) 2, gridNext 1 2, typesNext 1 1 2, minorityCap 2 1)

