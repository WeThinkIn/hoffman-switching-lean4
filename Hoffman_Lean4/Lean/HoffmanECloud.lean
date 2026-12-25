import HoffmanEffectiveDefs
import HoffmanCloud

namespace Hoffman.Eff

/-- All homogeneous sets on the grid admit simultaneous representatives
with sample size, exception budget and size threshold depending only on M. -/
theorem cloud : GridLaw → Clouds := by
  classical
  intro gridLaw M p h hp hpM large X _ d τ a G typed tests
  have bound := (gridLaw M p hp hpM).2.2
  have sample : (M : ℝ) * (2 * (M : ℝ) + 1)^2 < (sampleSize M : ℝ) := by
    exact_mod_cast (show M * (2 * M + 1)^2 < sampleSize M from Nat.lt_succ_self _)
  change 2 * exceptions M + 2 * sampleSize M + 2 ≤ h at large
  -- Recording the common value in the grid makes the whole index type finite.
  let Z := {z : Finset X × Fin d × ↥(grid M p) // z.1.card = h ∧
    (∀ x ∈ z.1, τ x = z.2.1) ∧ Hom G z.1 z.2.2.val}
  let U : Z → Finset X := fun z => z.val.1
  let σ : Z → Fin d := fun z => z.val.2.1
  let diag : Z → ℝ := fun z => z.val.2.2.val
  refine ⟨Z, inferInstance, σ, U, CloudAux.assemble (m := sampleSize M) σ U diag
    (fun z => z.property.1) (fun z => z.property.2.1) (fun z => z.property.2.2)
    ?_ typed bound sample tests large⟩
  intro V t r size types hom
  have mem := CloudAux.occurs typed.2.1 (show 1 < V.card by omega) hom
  exact ⟨⟨(V, t, ⟨r, mem⟩), size, types, hom⟩, rfl, rfl, rfl⟩

end Hoffman.Eff
