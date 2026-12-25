import HoffmanCompanionDefs

/-! Correctness of the executable majority cut and the final row votes. -/
namespace Hoffman.Alg

variable {n : ℕ} (B : Bits n) (U : Rows n)

private theorem scan_parts (x : Fin n) :
    (scan B x U).val = (U.filter (B x), U.filter (fun y => !B x y)) := by
  simp [scan, List.filter_map, Function.comp_def]

private theorem scan_fibers (x : Fin n) :
    (scan B x U).val.1.toFinset = SelectorAux.fiber (matrix B) U.toFinset x 1 ∧
    (scan B x U).val.2.toFinset = SelectorAux.fiber (matrix B) U.toFinset x (-1) := by
  rw [scan_parts]
  constructor <;> ext y <;> cases h : B x y <;>
    norm_num [SelectorAux.fiber, matrix, sign, h]

private theorem scan_counts (hU : U.Nodup) (x : Fin n) :
    (scan B x U).val.1.length = (SelectorAux.fiber (matrix B) U.toFinset x 1).card ∧
    (scan B x U).val.2.length = (SelectorAux.fiber (matrix B) U.toFinset x (-1)).card := by
  obtain ⟨hp, hn⟩ := scan_fibers B U x
  rw [← hp, ← hn, scan_parts]
  exact ⟨(List.toFinset_card_of_nodup (hU.filter _)).symm,
         (List.toFinset_card_of_nodup (hU.filter _)).symm⟩

private theorem scan_vote (hU : U.Nodup) (x : Fin n) :
    sign (vote (scan B x U).val) = SelectorAux.vote (matrix B) U.toFinset x := by
  obtain ⟨hp, hn⟩ := scan_counts B U hU x
  simp only [sign, vote, hp, hn, decide_eq_true_eq, SelectorAux.vote]

private theorem scan_score (hU : U.Nodup) (x : Fin n) :
    score (scan B x U).val = SelectorAux.minority (matrix B) U.toFinset x := by
  obtain ⟨hp, hn⟩ := scan_counts B U hU x
  rw [score, hp, hn, SelectorAux.minority]

/-- The untrimmed list realizes the entire majority fiber in its original order. -/
private theorem larger_spec (hU : U.Nodup) (x : Fin n) :
    (larger (scan B x U).val).Sublist U ∧
    (larger (scan B x U).val).toFinset =
      SelectorAux.fiber (matrix B) U.toFinset x (SelectorAux.vote (matrix B) U.toFinset x) := by
  constructor
  · rw [scan_parts, larger]
    split <;> exact List.filter_sublist
  · rw [← scan_vote B U hU x, larger]
    cases vote (scan B x U).val
    · exact (scan_fibers B U x).2
    · exact (scan_fibers B U x).1

/-- A comparison keeps a score at least as high as every candidate's,
including the fallback used at the end of the list. -/
private theorem choose_max (fallback : Fin n) (xs : Rows n) (x : Fin n)
    (hx : x ∈ xs ∨ x = fallback) :
    score (scan B x U).val ≤ score (scan B (chooseRow B U fallback xs).val U).val := by
  induction xs with
  | nil =>
    have e : x = fallback := by simpa using hx
    subst x
    exact le_rfl
  | cons a xs ih =>
    rw [List.mem_cons, or_assoc] at hx
    simp only [chooseRow]
    split
    · rename_i h
      rcases hx with rfl | hx
      · exact le_rfl
      · exact (ih hx).trans h
    · rename_i h
      rcases hx with rfl | hx
      · exact le_of_not_ge h
      · exact ih hx

theorem cutCorrect : CutLaw := by
  intro n B hn U hU
  let i := (chooseRow B U ⟨0, hn⟩ (List.finRange n)).val
  let V := larger (scan B i U).val
  have cut_eq : (cut B hn U).val = V.take ((U.length + 1) / 2) := rfl
  obtain ⟨hsub, hfib⟩ := larger_spec B U hU i
  have htake := List.take_sublist ((U.length + 1) / 2) V
  have hinc := htake.trans hsub
  rw [cut_eq]
  refine ⟨hinc.nodup hU, ?_, ?_, i, ?_, SelectorAux.vote (matrix B) U.toFinset i, ?_⟩
  · intro y hy
    exact List.mem_toFinset.mpr (hinc.subset (List.mem_toFinset.mp hy))
  · have hs : Signed (matrix B) := by
      intro x y
      cases h : B x y <;> simp [matrix, sign, h]
    have half := SelectorAux.half (matrix B) hs U.toFinset i
    rw [← hfib, List.toFinset_card_of_nodup (hsub.nodup hU),
        List.toFinset_card_of_nodup hU] at half
    apply List.length_take_of_le
    change U.length ≤ 2 * V.length at half
    omega
  · intro x
    rw [← scan_score B U hU x, ← scan_score B U hU i]
    exact choose_max B U ⟨0, hn⟩ (List.finRange n) x (.inl (List.mem_finRange x))
  · intro y hy
    have hyV : y ∈ V.toFinset := List.mem_toFinset.mpr (htake.subset hy)
    unfold V at hyV
    rw [hfib, SelectorAux.fiber] at hyV
    obtain ⟨_, he⟩ := Finset.mem_filter.mp hyV
    exact he

theorem voteCorrect : VoteLaw := by
  intro n B hn
  have len : (run B hn).val.length = n := by simp [run]
  refine ⟨len, ?_⟩
  intro hU x
  have hx : x.val < (run B hn).val.length := len.symm ▸ x.isLt
  have entry : (run B hn).val[x.val]? = some (vote (scan B x (finish B hn).val).val) := by
    refine List.getElem?_eq_some_iff.mpr ⟨hx, ?_⟩
    simp only [run, List.getElem_map, List.getElem_finRange]
    rfl
  rw [signs, entry]
  exact scan_vote B (finish B hn).val hU x

end Hoffman.Alg
