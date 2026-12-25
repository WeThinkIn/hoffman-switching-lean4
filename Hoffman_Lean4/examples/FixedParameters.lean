import GoalRoot

/-!
Fixed-index variant of the signing algorithm from the final paragraph of
Section 4 of the input manuscript. Only this additional client knows the
index and the ceiling. The code below accepts a fixed sample size h and
number of cuts i explicitly. Its mathematical instantiation deliberately
uses the constants of the formalized one-direction proof.

The open-private commands reuse already checked lemmas from this locked
source tree. The running program calls only the public list operations.
-/
open Hoffman Hoffman.Alg

open private Hoffman.Alg.RecordAux.recorded Hoffman.Alg.RecordAux.larger_bounds from HoffmanRecord
open private Hoffman.Alg.record_bounds Hoffman.Alg.rounds_budget Hoffman.Alg.vote_cost from HoffmanCost
open private Hoffman.Alg.scan_vote from HoffmanCut
open private Hoffman.Eff.RetentionAux.control from HoffmanERetention

set_option autoImplicit false
namespace FixedParameters
variable {n : ℕ}

def initialRows (h : ℕ) (B : Bits n) : Counted (Rows n) :=
  let r := record B (2*h) (List.finRange n)
  ⟨(larger r.val).take h, r.cost⟩

def finalRows (h i : ℕ) (B : Bits n) (hn : 0 < n) : Counted (Rows n) :=
  let q := initialRows h B
  let z := rounds B hn q.val i
  ⟨z.val, q.cost + z.cost⟩

def finishVotes (h i : ℕ) (B : Bits n) (hn : 0 < n) : Counted (List Bool) :=
  let z := finalRows h i B hn
  let answers := (List.finRange n).map (fun x => scan B x z.val)
  ⟨answers.map (fun p => vote p.val), z.cost + (answers.map Counted.cost).sum⟩

/-- Test the cutoff with a logarithm so no power tower is evaluated in this branch.
The constant h is a parameter here. No large spectral bound is evaluated. -/
def select (h i : ℕ) (B : Bits n) (hn : 0 < n) : Counted (List Bool) :=
  if 2*h ≤ Nat.log 2 n then finishVotes h i B hn else ⟨List.replicate n true, 0⟩

noncomputable def word (h i : ℕ) (B : Bits n) (hn : 0 < n) : Fin n → ℝ :=
  fun x => sign ((select h i B hn).val[x.val]?.getD false)

def coefficient (h i : ℕ) : ℕ := 2*h + 3*(2*h+i)

/-- A linear entry-query bound, even before the spectral choice of h. -/
theorem linearReads (h i : ℕ) (B : Bits n) (hn : 0 < n) :
    (select h i B hn).cost ≤ n * coefficient h i := by
  unfold select
  split
  · let Q := initialRows h B
    have hp : Q.cost ≤ n * (2*h) := by
      have hc := (Hoffman.Alg.record_bounds B (2*h) (List.finRange n)).1
      rw [List.length_finRange] at hc
      exact hc
    have hq : Q.val.length ≤ h := by
      change ((larger (record B (2*h) (List.finRange n)).val).take h).length ≤ h
      rw [List.length_take]
      exact min_le_left _ _
    let Z := rounds B hn Q.val i
    have hlast : n * Z.val.length ≤ (2*n+1) * (2 * Z.val.length) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hc : Z.cost + n * Z.val.length ≤ 3*n * (2*h+i) :=
      ((Nat.add_le_add_left hlast _).trans (Hoffman.Alg.rounds_budget B hn Q.val i)).trans
        (Nat.mul_le_mul (by omega) (by omega))
    simp only [finishVotes, Hoffman.Alg.vote_cost, List.length_finRange, finalRows]
    rw [Nat.add_assoc]
    apply (Nat.add_le_add hp hc).trans
    unfold coefficient
    exact le_of_eq (by ring)
  · exact Nat.zero_le _

theorem output (h i : ℕ) (B : Bits n) (hn : 0 < n) :
    (select h i B hn).val.length = n ∧ Signs (word h i B hn) := by
  constructor
  · unfold select
    split <;> simp [finishVotes]
  · intro x
    unfold word sign
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem sample (h : ℕ) (B : Bits n) (hs : Sym (matrix B))
    (enough : 2*h ≤ Nat.log 2 n) (hn : 0 < n) :
    (initialRows h B).val.Nodup ∧ (initialRows h B).val.length = h ∧
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ Hom (matrix B) (initialRows h B).val.toFinset c := by
  let G := (record B (2*h) (List.finRange n)).val
  have he : (2:ℕ)^(2*h) ≤ n :=
    (Nat.pow_le_pow_right (by decide) enough).trans (Nat.pow_log_le_self 2 hn.ne')
  have fuel : 2*h = 0 ∨ 2^(2*h) ≤ 2*(List.finRange n).length := by
    rw [List.length_finRange]
    exact Or.inr (he.trans (by omega))
  obtain ⟨sp, sn, hp, hm, total⟩ :=
    Hoffman.Alg.RecordAux.recorded hs (2*h) (List.finRange n) fuel
  have hG : 2*h ≤ 2*(larger G).length := by
    have hb := (Hoffman.Alg.RecordAux.larger_bounds G).1
    rw [show G.1.length + G.2.length = 2*h from total] at hb
    exact hb
  have prev : (larger G).Nodup ∧
      ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ Hom (matrix B) (larger G).toFinset c := by
    unfold larger
    split
    · exact ⟨sp.nodup (List.nodup_finRange n), 1, Or.inl rfl, hp⟩
    · exact ⟨sn.nodup (List.nodup_finRange n), -1, Or.inr rfl, hm⟩
  obtain ⟨nd, c, hc, mono⟩ := prev
  have hsub := List.take_sublist h (larger G)
  have hs' : ((larger G).take h).toFinset ⊆ (larger G).toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp ha))
  refine ⟨hsub.nodup nd, List.length_take_of_le (show h ≤ (larger G).length by omega),
    c, hc, ?_⟩
  exact fun x hx y hy ne => mono x (hs' hx) y (hs' hy) ne

private theorem counts (h i : ℕ) (B : Bits n) (hn : 0 < n)
    (enough : 2*h ≤ Nat.log 2 n) (nd : (finalRows h i B hn).val.Nodup) (x : Fin n) :
    word h i B hn x = SelectorAux.vote (matrix B) (finalRows h i B hn).val.toFinset x := by
  let U := (finalRows h i B hn).val
  have len : (finishVotes h i B hn).val.length = n := by simp [finishVotes]
  have hx : x.val < (finishVotes h i B hn).val.length := len.symm ▸ x.isLt
  have eq : (finishVotes h i B hn).val[x.val]? = some (vote (scan B x U).val) := by
    refine List.getElem?_eq_some_iff.mpr ⟨hx, ?_⟩
    simp only [finishVotes, List.getElem_map, List.getElem_finRange]
    rfl
  rw [word, select, if_pos enough, eq]
  exact Hoffman.Alg.scan_vote B U nd x

/-- The record length in the parameter-dependent variant of the manuscript. -/
def sampleSize (i l : ℕ) := max (4^i) (l^2)

private theorem enoughSize (i l : ℕ) : 2^i*l ≤ sampleSize i l := by
  have eq : (2:ℕ)^i * 2^i = 4^i := by rw [← mul_pow, show 2 * 2 = (4 : ℕ) from rfl]
  rcases le_total l (2^i) with h|h
  · exact le_max_of_le_left ((Nat.mul_le_mul_left (2^i) h).trans eq.le)
  · exact le_max_of_le_right ((Nat.mul_le_mul_right l h).trans (sq l).symm.le)

private theorem retain (k l m : ℕ) (hm : 2 ≤ m) (B : Bits n) (hn : 0 < n)
    (hs : Sym (matrix B)) (avoid : ¬ Pattern (matrix B) k m)
    (large : 2 * sampleSize (k+1) l ≤ Nat.log 2 n) :
    let h := sampleSize (k+1) l
    let Q := (finalRows h (k+1) B hn).val.toFinset
    l ≤ Q.card ∧ ∀ x, Few Q m (fun y => matrix B x y = word h (k+1) B hn x) := by
  let h := sampleSize (k+1) l
  let U := (initialRows h B).val
  obtain ⟨nd, len, c, hc, mono⟩ := sample h B hs large hn
  obtain ⟨nd', size, few⟩ := Hoffman.Eff.RetentionAux.control B hn U nd hc mono hm
    (show k + 1 ≤ k + 1 from le_rfl) avoid
  have low : 2^(k+1)*l ≤ U.length := (enoughSize (k+1) l).trans len.ge
  refine ⟨Nat.le_of_mul_le_mul_left (low.trans size) (by positivity), ?_⟩
  intro x
  have sig : Signed (matrix B) := by
    intro a b
    cases e : B a b <;> simp [matrix, sign, e]
  rw [counts h (k+1) B hn large nd' x]
  exact SelectorAux.few_vote (matrix B) sig _ x (few x).le

def requested (k T : ℕ) : ℕ :=
  Eff.columns T (Eff.levels k 1 (T+1)).1 (Eff.minorityCap k T)

def budget (k T : ℕ) := sampleSize (k+1) (requested k T)

def ceiling (k T : ℕ) : ℕ :=
  max (2 * 2^(2*budget k T)) (T+1 + 2*(Eff.levels k 1 (T+1)).2)

/-- For fixed k,T the coefficient and the spectral ceiling are independent of n.
Use this theorem symbolically. Calling select requires only a supplied h,i. -/
theorem linearSelector (k T : ℕ) (hT : 1 ≤ T) (B : Bits n) (hn : 0 < n)
    (hk : k < n) (hs : Sym (matrix B)) (ht : eig (matrix B) (k+1) ≤ (T : ℝ)) :
    let h := budget k T
    let s := word h (k+1) B hn
    Signs s ∧ (select h (k+1) B hn).val.length = n ∧
    (select h (k+1) B hn).cost ≤ n * coefficient h (k+1) ∧
    eig (upd (matrix B) s) (k+1) ≤ (ceiling k T : ℝ) := by
  let h := budget k T
  let s := word h (k+1) B hn
  obtain ⟨len, signs⟩ := output h (k+1) B hn
  refine ⟨signs, len, linearReads h (k+1) B hn, ?_⟩
  have sig : Signed (matrix B) := by
    intro a b
    cases e : B a b <;> simp [matrix, sign, e]
  rw [← (switching n (matrix B) hs s signs).2 (k+1)]
  obtain ⟨small, test⟩ := Eff.switched Eff.gridFacts k n hk _ s hs sig signs
  rcases lt_or_ge n (2^(2*h)) with hsmall|hlarge
  · apply small.trans
    have cast : (n : ℝ) ≤ (↑(2^(2*h) : ℕ) : ℝ) := Nat.cast_le.mpr hsmall.le
    have hle : 2 * (2^(2*h) : ℕ) ≤ ceiling k T := le_max_left _ _
    exact (mul_le_mul_of_nonneg_left cast (by positivity)).trans (by exact_mod_cast hle)
  · have neg := (spectral k n hk (matrix B) hs T).mp ht
    obtain ⟨hm, exclude⟩ := Eff.patternBound k T hT
    obtain ⟨size, few⟩ := retain k (requested k T) _ hm B hn hs
      (exclude _ _ hs sig neg) (Nat.le_log_of_pow_le (by decide) hlarge)
    let z := Eff.levels k 1 (T+1)
    have localTests := Eff.columnBound k _ z.1 T hT _ (matrix B) s _ hs sig signs neg size few
    obtain ⟨pal, rescale⟩ := test T hT
    have globalize := Eff.localGrid k 1 (T+1) 2 (by decide) (Nat.succ_le_succ hT)
      _ _ pal localTests
    have hle : T+1 + 2*z.2 ≤ ceiling k T := le_max_right _ _
    exact (rescale z.2 globalize).trans (by exact_mod_cast hle)

#print axioms linearReads
#print axioms output
#print axioms linearSelector

end FixedParameters
