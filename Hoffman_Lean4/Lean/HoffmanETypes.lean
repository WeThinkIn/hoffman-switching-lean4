import HoffmanEffectiveDefs

open Matrix
namespace Hoffman.Eff

/-- Extend offsets by zero on unused labels, even when there are no represented types. -/
private lemma extendOffsets {S : Type} {n : ℕ} (e : S ↪ Fin n) (a : Mat S) :
    ∃ A : Mat (Fin n), ∀ s t, A (e s) (e t) = a s t := by
  refine ⟨of (Function.extend e (fun s => Function.extend e (a s) 0) 0), ?_⟩
  intro s t
  rw [of_apply, e.injective.extend_apply, e.injective.extend_apply]

/-- Refine each old type by the row on all test positions. Repeated labels in the
    test contribute separate coordinates, and the correction translates both offsets equally. -/
theorem newTypes : GridLaw → NewTypes := by
  classical
  intro law d M p b hp hM X I _ hi G f v δ E hG hE
  obtain ⟨τ, a, hs, hm, hpairs⟩ := hG
  have count : Fintype.card (Fin d × (I → ↥(grid M p))) ≤
      Fintype.card (Fin (typesNext d M b)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin, typesNext]
    exact Nat.mul_le_mul_left d ((Nat.pow_le_pow_left (law M p hp hM).1 _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hi))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le count
  let row (x : X) (i : I) : ↥(grid M p) := ⟨G x (f i), hm _ _⟩
  let weight (r : I → ↥(grid M p)) : ℝ := (fun i => (r i).val) ⬝ᵥ v
  let corr (r s : I → ↥(grid M p)) := δ⁻¹ * (weight r * weight s)
  let offset : Mat (Fin d × (I → ↥(grid M p))) :=
    of fun s t => a s.1 t.1 - corr s.2 t.2
  obtain ⟨A, hA⟩ := extendOffsets e offset
  refine ⟨fun x => e (τ x, row x), A, ?_, hE, ?_⟩
  · intro x y
    change G x y - corr (row x) (row y) = G y x - corr (row y) (row x)
    unfold corr
    rw [hs x y, mul_comm (weight (row x))]
  · intro x y hxy
    rw [hA]
    change Pair (a (τ x) (τ y) - corr (row x) (row y)) (G x y - corr (row x) (row y))
    rcases hpairs x y hxy with h | h
    · left
      rw [h]
    · right
      rw [h, add_sub_right_comm]

end Hoffman.Eff
