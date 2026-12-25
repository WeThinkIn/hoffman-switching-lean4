import HoffmanMain

/-! Principal tests for the finite-alphabet inertia theorem. -/
namespace Hoffman

/-- A test too small to carry a negative space of dimension k+1 needs no hypothesis. -/
private theorem smallTest {m k : ℕ} (hm : m ≤ k) (A : Mat (Fin m)) : NegLe A k := by
  intro V
  have hker : LinearMap.ker V ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using Nat.lt_succ_of_le hm
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨u, hne, by simp [LinearMap.mem_ker.mp hu, q]⟩

/-- Factor a test through its distinct indices and collect coordinates on each fiber. -/
private theorem testsOfInjective {n k N : ℕ} (G : Mat (Fin n))
    (h : ∀ m ≤ N, ∀ g : Fin m → Fin n, Function.Injective g → NegLe (G.submatrix g g) k) :
    Tests G k N := by
  intro Y _ hY f V
  let S := Finset.univ.image f
  let e : ↥S ≃ Fin S.card := Finset.equivFinOfCardEq rfl
  let g : Fin S.card → Fin n := fun i => (e.symm i).val
  let p : Y → Fin S.card := fun y => e ⟨f y, Finset.mem_image_of_mem f (Finset.mem_univ y)⟩
  have hg : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  have hS : S.card ≤ N := Finset.card_image_le.trans (by simpa using hY)
  have hf : g ∘ p = f := by funext y; simp [g, p]
  obtain ⟨u, hu, hq⟩ := h S.card hS g hg ((CompressAux.collect p).comp V)
  refine ⟨u, hu, ?_⟩
  rw [← hf]
  change 0 ≤ q ((G.submatrix g g).submatrix p p) (V u)
  rw [CompressAux.collect_q]
  exact hq

/-- Injective principal tests in dimensions above k suffice for a uniform shift. -/
theorem principal : ∀ (k d : ℕ) (E : Finset ℝ), ∃ (N : ℕ) (c : ℝ), 0 ≤ c ∧
    ∀ n : ℕ, k < n → ∀ G : Hoffman.Mat (Fin n), Hoffman.Palette d E G →
      (∀ m : ℕ, k < m → m ≤ N → ∀ f : Fin m → Fin n, Function.Injective f →
        Hoffman.eig (-(G.submatrix f f)) (k+1) ≤ 0) → Hoffman.eig (-G) (k+1) ≤ c := by
  intro k d E
  obtain ⟨N, c, hc, globalize⟩ := localTheorem k d E
  refine ⟨N, c, hc, ?_⟩
  intro n hn G hG htest
  have hs : Sym G := by
    obtain ⟨_, _, ht⟩ := hG
    exact ht.1
  have hs' : Sym (-G) := fun i j => congrArg Neg.neg (hs i j)
  apply (spectral k n hn (-G) hs' c).mpr
  rw [neg_neg]
  apply globalize (Fin n) G hG
  apply testsOfInjective
  intro m hm g hg
  rcases le_or_gt m k with hmk | hkm
  · exact smallTest hmk _
  have hsub : Sym (-(G.submatrix g g)) := fun i j => hs' (g i) (g j)
  have h := (spectral k m hkm _ hsub 0).mp (htest m hkm hm g hg)
  simpa only [neg_neg, shift, zero_smul, add_zero] using h

end Hoffman
