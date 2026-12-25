import HoffmanDefs

/-! A single sign choice for all excluded triangular patterns. -/
noncomputable section
open scoped Classical
open Finset
namespace Hoffman
namespace SelectorAux

variable {X : Type} (R : Mat X)

def fiber (U : Finset X) (x : X) (a : ℝ) : Finset X :=
  U.filter fun y => R x y = a

def minority (U : Finset X) (x : X) : ℕ :=
  min (fiber R U x 1).card (fiber R U x (-1)).card

def vote (U : Finset X) (x : X) : ℝ :=
  if (fiber R U x (-1)).card ≤ (fiber R U x 1).card then 1 else -1

theorem votes_signs (U : Finset X) : Signs (vote R U) := by
  intro x
  unfold vote
  split <;> simp

theorem minority_mono {U V : Finset X} (h : U ⊆ V) (x : X) :
    minority R U x ≤ minority R V x :=
  min_le_min (card_le_card (filter_subset_filter _ h)) (card_le_card (filter_subset_filter _ h))

theorem half (hR : Signed R) (U : Finset X) (x : X) :
    U.card ≤ 2 * (fiber R U x (vote R U x)).card := by
  have hn : U.filter (fun y => ¬ R x y = 1) = fiber R U x (-1) := by
    ext y
    rcases hR x y with h | h <;> simp [fiber, h] <;> norm_num
  have hsum : (fiber R U x 1).card + (fiber R U x (-1)).card = U.card := by
    rw [← hn]
    exact card_filter_add_card_filter_not (fun y => R x y = 1)
  unfold vote
  split <;> omega

theorem few_vote (hR : Signed R) (U : Finset X) (x : X) {m : ℕ}
    (h : minority R U x ≤ m) : Few U m (fun y => R x y = vote R U x) := by
  unfold minority at h
  unfold vote
  split
  · refine ⟨fiber R U x (-1), by omega, fun y hy hn => ?_⟩
    exact (hR x y).resolve_right fun he => hn (mem_filter.mpr ⟨hy, he⟩)
  · refine ⟨fiber R U x 1, by omega, fun y hy hn => ?_⟩
    exact (hR x y).resolve_left fun he => hn (mem_filter.mpr ⟨hy, he⟩)

/-- A row constant except possibly at its diagonal cannot be balanced. -/
theorem small_minority {U : Finset X} {x : X} {a : ℝ}
    (hc : ∀ y ∈ U, x ≠ y → R x y = a) : minority R U x ≤ 1 := by
  have bound (b : ℝ) (hb : b ≠ a) : (fiber R U x b).card ≤ 1 := by
    have diag (y : X) (hy : y ∈ fiber R U x b) : x = y := by
      obtain ⟨h, e⟩ := mem_filter.mp hy
      by_contra hne
      exact hb (e.symm.trans (hc y h hne))
    exact card_le_one.mpr fun y hy z hz => (diag y hy).symm.trans (diag z hz)
  by_cases ha : (1 : ℝ) = a
  · exact (min_le_right _ _).trans (bound (-1) (by rw [← ha]; norm_num))
  · exact (min_le_left _ _).trans (bound 1 ha)

section Iteration
variable [Fintype X] [Nonempty X]

def pick (U : Finset X) : X :=
  (univ.exists_max_image (minority R U) univ_nonempty).choose

theorem pick_max (U : Finset X) (x : X) : minority R U x ≤ minority R U (pick R U) :=
  (univ.exists_max_image (minority R U) univ_nonempty).choose_spec.2 x (mem_univ x)

/-- At a maximizing row keep the whole majority fiber. -/
def rounds (Q : Finset X) : ℕ → Finset X
  | 0 => Q
  | j + 1 =>
    let U := rounds Q j
    let x := pick R U
    fiber R U x (vote R U x)

theorem decreasing (Q : Finset X) : Antitone (rounds R Q) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [rounds]
  exact filter_subset _ _

theorem size_bound (hR : Signed R) (Q : Finset X) (r : ℕ) :
    Q.card ≤ 2 ^ r * (rounds R Q r).card := by
  induction r with
  | zero => simp [rounds]
  | succ r ih =>
    rw [pow_succ, mul_assoc]
    apply ih.trans
    apply Nat.mul_le_mul_left
    rw [rounds]
    exact half R hR _ _

theorem later (Q : Finset X) {i j : ℕ} (h : i < j) :
    ∃ a, ∀ y ∈ rounds R Q j, R (pick R (rounds R Q i)) y = a := by
  refine ⟨vote R (rounds R Q i) (pick R (rounds R Q i)), fun y hy => ?_⟩
  have hy' : y ∈ rounds R Q (i + 1) := decreasing R Q h hy
  rw [rounds] at hy'
  exact (mem_filter.mp hy').2

/-- A large final minority supplies all the witnesses at the earlier rounds. -/
theorem pattern_of_minority {Q : Finset X} {c : ℝ} (hQ : Hom R Q c)
    (hc : c = 1 ∨ c = -1) {k m r : ℕ} (hm : 2 ≤ m) (hr : k + 1 ≤ r)
    (z : X) (hz : m ≤ minority R (rounds R Q r) z) : Pattern R k m := by
  let U (j : Fin (k+1)) := rounds R Q j.val
  let x (j : Fin (k+1)) := pick R (U j)
  have sub (j : Fin (k+1)) : U j ⊆ Q := by
    simpa only [rounds] using decreasing R Q (Nat.zero_le j.val)
  have bal (j : Fin (k+1)) : m ≤ minority R (U j) (x j) := by
    have hj : j.val ≤ r := j.isLt.le.trans hr
    exact hz.trans ((minority_mono R (decreasing R Q hj) z).trans (pick_max R (U j) z))
  have out (j : Fin (k+1)) : x j ∉ Q := by
    intro hin
    have h := small_minority R (U := U j) (x := x j) (a := c)
      (fun y hy => hQ _ hin y (sub j hy))
    have := bal j
    omega
  have sep (i j : Fin (k+1)) (hij : i < j) : x i ≠ x j := by
    obtain ⟨a, ha⟩ := later R Q (show i.val < j.val from hij)
    have h : minority R (U j) (x i) ≤ 1 :=
      small_minority R (a := a) fun y hy _ => ha y hy
    intro he
    rw [he] at h
    have := bal j
    omega
  have inj : Function.Injective x := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => sep j i h he.symm)
      (le_of_not_gt fun h => sep i j h he)
  have parts (j : Fin (k+1)) := le_min_iff.mp (bal j)
  choose P hp sp using fun j => exists_subset_card_eq (parts j).1
  choose N hn sn using fun j => exists_subset_card_eq (parts j).2
  have ps (j) : P j ⊆ U j := (hp j).trans (filter_subset _ _)
  have ns (j) : N j ⊆ U j := (hn j).trans (filter_subset _ _)
  refine ⟨Q, c, x, P, N, hQ, hc, inj, out, ?_, ?_⟩
  · intro j
    exact ⟨(ps j).trans (sub j), (ns j).trans (sub j), sp j, sn j,
      fun _ hy => (mem_filter.mp (hp j hy)).2, fun _ hy => (mem_filter.mp (hn j hy)).2⟩
  · intro i j hij
    obtain ⟨a, ha⟩ := later R Q (show i.val < j.val from hij)
    exact ⟨a, fun y hy => ha y (union_subset (ps j) (ns j) hy)⟩

end Iteration

/-- An initial set large enough to leave at least d+2 columns after d rounds. -/
def Ready (d : ℕ) : Prop :=
  ∃ (Q : Finset X) (c : ℝ), 2 ^ d * (d + 2) ≤ Q.card ∧ Hom R Q c ∧ (c = 1 ∨ c = -1)

/-- Choose signs before any request for a particular depth or pattern size. -/
theorem simultaneous (n : ℕ) (A : Mat (Fin n)) :
    ∃ s : Fin n → ℝ, Signs s ∧ ∀ d ≤ n, Ready A d → Signed A →
      ∃ V : Finset (Fin n), d ≤ V.card ∧ ∀ k m, k < d → 2 ≤ m → ¬ Pattern A k m →
        ∀ x, Few V m (fun y => A x y = s x) := by
  by_cases h : ∃ d ≤ n, Ready A d
  · obtain ⟨b, hb, hready⟩ := h
    let r := Nat.findGreatest (Ready A) n
    have hmax : Ready A r := Nat.findGreatest_spec hb hready
    obtain ⟨Q, c, hsize, hom, hc⟩ := hmax
    have hpow : 0 < 2 ^ r := by positivity
    have hpos : 0 < Q.card := lt_of_lt_of_le (by positivity) hsize
    let _ : Nonempty (Fin n) := (card_pos.mp hpos).to_subtype.map Subtype.val
    let V := rounds A Q r
    refine ⟨vote A V, votes_signs A V, ?_⟩
    intro d hd hgood hA
    have hdr : d ≤ r := Nat.le_findGreatest hd hgood
    have hV : r + 2 ≤ V.card :=
      Nat.le_of_mul_le_mul_left (hsize.trans (size_bound A hA Q r)) hpow
    refine ⟨V, by omega, ?_⟩
    intro k m hk hm hno x
    apply few_vote A hA
    by_contra! hx
    exact hno (pattern_of_minority A hom hc hm (show k + 1 ≤ r by omega) x hx.le)
  · exact ⟨fun _ => 1, fun _ => Or.inl rfl, fun d hd hr => (h ⟨d, hd, hr⟩).elim⟩

/-- Halving turns signs into two colors separated by one. -/
theorem eventual_ready (ram : RamseyLaw) (d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Mat (Fin n), Sym A → Signed A → Ready A d := by
  obtain ⟨N, hN⟩ := ram (2 ^ d * (d + 2))
  refine ⟨N, ?_⟩
  intro n hn A hsym hsign
  let G : Mat (Fin n) := Matrix.of fun x y => A x y / 2
  have sym : Sym G := by
    intro x y
    change A x y / 2 = A y x / 2
    rw [hsym x y]
  have hp (x : Fin n) (_ : x ∈ univ) (y : Fin n) (_ : y ∈ univ) (_ : x ≠ y) :
      Pair (-1 / 2) (G x y) := by
    change Pair (-1 / 2) (A x y / 2)
    rcases hsign x y with h | h <;> norm_num [Pair, h]
  obtain ⟨Q, _, hsize, c, hhom⟩ := hN (Fin n) G univ (-1 / 2) sym (by simpa) hp
  have hom : Hom A Q (2 * c) := by
    intro x hx y hy hxy
    have he : A x y / 2 = c := hhom x hx y hy hxy
    linarith
  have htwo : 1 < Q.card := by
    rw [hsize]
    have hpow : 0 < (2 : ℕ) ^ d := by positivity
    exact lt_of_lt_of_le (show 1 < d + 2 by omega) (Nat.le_mul_of_pos_left _ hpow)
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp htwo
  refine ⟨Q, 2 * c, hsize.ge, hom, ?_⟩
  rw [← hom x hx y hy hxy]
  exact hsign x y

end SelectorAux

open SelectorAux in
theorem selector : Hoffman.RamseyLaw → Hoffman.SelectLaw := by
  intro ram
  choose s hs h using simultaneous
  refine ⟨s, hs, ?_⟩
  intro k m l hm
  let d := max (k + 1) l
  obtain ⟨N, hN⟩ := eventual_ready ram d
  refine ⟨max N d, ?_⟩
  intro n hn A ha hb hno
  obtain ⟨V, hV, hv⟩ := h n A d (le_max_right _ _ |>.trans hn)
    (hN n (le_max_left _ _ |>.trans hn) A ha hb) hb
  exact ⟨V, (le_max_right _ _).trans hV, hv k m (Nat.lt_of_succ_le (le_max_left _ _)) hm hno⟩

end Hoffman
