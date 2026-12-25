import HoffmanCompanionDefs

/-! Correctness of the greedy first stage of the indexed switching rule. -/

namespace Hoffman.Alg
namespace RecordAux

variable {n : ℕ} {B : Bits n}

private theorem larger_bounds (G : Groups n) :
    G.1.length + G.2.length ≤ 2 * (larger G).length ∧
    (larger G).length ≤ G.1.length + G.2.length := by
  simp only [larger, vote, decide_eq_true_eq]
  split <;> omega

/-- Both classes are computed from the same saved samples, in input order. -/
private theorem scan_val (B : Bits n) (x : Fin n) (xs : Rows n) :
    (scan B x xs).val = (xs.filter (B x), xs.filter (fun y => !B x y)) := by
  simp [scan, List.filter_map, List.map_map, Function.comp_def]

/-- The head is no longer eligible. The retained prefix still has half the
size of the full input, rounded down, including when the tail is empty. -/
private theorem retain (B : Bits n) (x : Fin n) (xs : Rows n) :
    let G := (scan B x xs).val
    let V := (larger G).take ((xs.length + 1) / 2)
    V.Sublist xs ∧ V.length = (xs.length + 1) / 2 ∧
    ∀ y ∈ V, matrix B x y = sign (vote G) := by
  intro G V
  have sum : G.1.length + G.2.length = xs.length := by
    rw [show G = _ from scan_val B x xs]
    exact (List.length_eq_length_filter_add (l := xs) (B x)).symm
  have half := (larger_bounds G).1
  have size : V.length = (xs.length + 1) / 2 := by
    unfold V
    rw [List.length_take, min_eq_left (by omega)]
  have parts : (larger G).Sublist xs ∧ ∀ y ∈ larger G, B x y = vote G := by
    unfold larger
    split <;> rename_i h
    · rw [h, show G = _ from scan_val B x xs]
      exact ⟨List.filter_sublist, fun _ hy => (List.mem_filter.mp hy).2⟩
    · rw [Bool.eq_false_iff.mpr h, show G = _ from scan_val B x xs]
      refine ⟨List.filter_sublist, fun y hy => ?_⟩
      simpa using (List.mem_filter.mp hy).2
  exact ⟨(List.take_sublist _ _).trans parts.1, size,
    fun y hy => congrArg sign (parts.2 y (List.mem_of_mem_take hy))⟩

private theorem prepend {x : Fin n} {U V : Rows n} {c : ℝ}
    (symm : Sym (matrix B)) (sub : U.Sublist V)
    (row : ∀ y ∈ V, matrix B x y = c) (hom : Hom (matrix B) U.toFinset c) :
    Hom (matrix B) (x :: U).toFinset c := by
  intro y hy z hz hne
  rw [List.toFinset_cons] at hy hz
  rcases Finset.mem_insert.mp hy with rfl | hyU <;>
    rcases Finset.mem_insert.mp hz with rfl | hzU
  · exact (hne rfl).elim
  · exact row _ (sub.subset (List.mem_toFinset.mp hzU))
  · exact (symm _ _).trans (row _ (sub.subset (List.mem_toFinset.mp hyU)))
  · exact hom _ hyU _ hzU hne

private def Recorded (B : Bits n) (U : Rows n) (j : ℕ) (G : Groups n) : Prop :=
  G.1.Sublist U ∧ G.2.Sublist U ∧
  Hom (matrix B) G.1.toFinset 1 ∧ Hom (matrix B) G.2.toFinset (-1) ∧
  G.1.length + G.2.length = j

/-- With enough vertices, every unit of fuel records exactly one vertex.
Sublist witnesses track both the order and the provenance of later choices. -/
private theorem recorded (symm : Sym (matrix B)) (j : ℕ) (U : Rows n)
    (enough : j = 0 ∨ 2 ^ j ≤ 2 * U.length) : Recorded B U j (record B j U).val := by
  induction j generalizing U with
  | zero => simp [record, Recorded, Hom]
  | succ j ih =>
    have bound : 2 ^ j ≤ U.length := by
      rw [pow_succ] at enough
      omega
    cases U with
    | nil => exact (Nat.not_lt_of_le bound (by simp)).elim
    | cons x xs =>
      let G := (scan B x xs).val
      let V := (larger G).take ((xs.length + 1) / 2)
      obtain ⟨sub, size, row⟩ := retain B x xs
      have next : j = 0 ∨ 2 ^ j ≤ 2 * V.length := by
        change V.length = _ at size
        rw [size]
        rw [List.length_cons] at bound
        cases j with
        | zero => exact Or.inl rfl
        | succ k => rw [pow_succ] at bound ⊢; omega
      obtain ⟨sp, sn, hp, hn, total⟩ := ih V next
      let W := (record B j V).val
      change Recorded B (x :: xs) (j + 1)
        (if vote G then (x :: W.1, W.2) else (W.1, x :: W.2))
      change ∀ y ∈ V, matrix B x y = sign (vote G) at row
      change W.1.length + W.2.length = j at total
      split <;> rename_i h
      · rw [h] at row
        refine ⟨(sp.trans sub).cons_cons x, (sn.trans sub).cons x,
          prepend symm sp row hp, hn, ?_⟩
        simp only [List.length_cons]
        omega
      · rw [Bool.eq_false_iff.mpr h] at row
        refine ⟨(sp.trans sub).cons x, (sn.trans sub).cons_cons x,
          hp, prepend symm sn row hn, ?_⟩
        simp only [List.length_cons]
        omega

end RecordAux

open RecordAux in
/-- The larger recorded color class is homogeneous, with no repeated indices. -/
theorem homogeneous : RecordLaw := by
  intro n hn B symm
  let depth := Nat.log 2 n + 1
  let G := (record B depth (List.finRange n)).val
  have enough : 2 ^ depth ≤ 2 * (List.finRange n).length := by
    unfold depth
    rw [pow_succ, List.length_finRange, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn.ne')
  have spec : Recorded B (List.finRange n) depth G := recorded symm _ _ (Or.inr enough)
  obtain ⟨sp, sn, hp, hm, total⟩ := spec
  obtain ⟨lo, hi⟩ := larger_bounds G
  rw [total] at lo hi
  refine ⟨?_, lo, hi, ?_⟩
  · change (larger G).Nodup
    unfold larger
    split
    · exact sp.nodup (List.nodup_finRange n)
    · exact sn.nodup (List.nodup_finRange n)
  · change ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ Hom (matrix B) (larger G).toFinset c
    unfold larger
    split
    · exact ⟨1, Or.inl rfl, hp⟩
    · exact ⟨-1, Or.inr rfl, hm⟩

end Hoffman.Alg
