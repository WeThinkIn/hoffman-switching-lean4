import GoalRoot

/-! Standalone public checks. Every type below is copied from a frozen
obligation. The proof term in each example must match that whole type. -/
set_option autoImplicit false

-- cloud
example : Hoffman.CloudLaw :=
  Hoffman.cloud
#print axioms Hoffman.cloud

-- frame
example : Hoffman.FrameLaw :=
  Hoffman.frame
#print axioms Hoffman.frame

-- projection
example : Hoffman.ProjectLaw :=
  Hoffman.project
#print axioms Hoffman.project

-- rounding
example : Hoffman.RoundLaw :=
  Hoffman.rounding
#print axioms Hoffman.rounding

-- scales
example : Hoffman.CloudLaw → Hoffman.RoundLaw → Hoffman.AnchorLaw :=
  Hoffman.anchors
#print axioms Hoffman.anchors

-- profiles
example : Hoffman.RamseyLaw → Hoffman.AnchorLaw → Hoffman.FitLaw → Hoffman.BaseLaw :=
  Hoffman.profiles
#print axioms Hoffman.profiles

-- descent
example : Hoffman.BaseLaw → ∀ k : ℕ, Hoffman.LocalLaw k :=
  Hoffman.descent
#print axioms Hoffman.descent

-- triangular
example : Hoffman.ObstructionLaw :=
  Hoffman.obstruction
#print axioms Hoffman.obstruction

-- compress
example : Hoffman.CompressLaw :=
  Hoffman.compress
#print axioms Hoffman.compress

-- selector
example : Hoffman.RamseyLaw → Hoffman.SelectLaw :=
  Hoffman.selector
#print axioms Hoffman.selector

-- spectral
example : Hoffman.SpectralLaw :=
  Hoffman.spectral
#print axioms Hoffman.spectral

-- ramsey
example : Hoffman.RamseyLaw :=
  Hoffman.ramsey
#print axioms Hoffman.ramsey

-- switch
example : Hoffman.SwitchLaw :=
  Hoffman.switching
#print axioms Hoffman.switching

-- minimum
example : Hoffman.MinLaw :=
  Hoffman.minimum
#print axioms Hoffman.minimum

-- zero
example : Hoffman.SpectralLaw → Hoffman.ZeroLaw :=
  Hoffman.zeroColumn
#print axioms Hoffman.zeroColumn

-- uniformstep
example : Hoffman.SpectralLaw → Hoffman.ObstructionLaw → Hoffman.SelectLaw → Hoffman.CompressLaw → (∀ k : ℕ, Hoffman.LocalLaw k) → Hoffman.UniformLaw :=
  Hoffman.uniformStep
#print axioms Hoffman.uniformStep

-- monotonestep
example : Hoffman.UniformLaw → Hoffman.MinLaw → Hoffman.SwitchLaw → Hoffman.ZeroLaw → Hoffman.SharpAnswers :=
  Hoffman.monotoneStep
#print axioms Hoffman.monotoneStep

-- local
example : ∀ k : ℕ, Hoffman.LocalLaw k :=
  Hoffman.localTheorem
#print axioms Hoffman.localTheorem

-- uniform
example : Hoffman.UniformLaw :=
  Hoffman.uniform
#print axioms Hoffman.uniform

-- refinement
example : Hoffman.SharpAnswers :=
  Hoffman.refinement
#print axioms Hoffman.refinement

-- hoffman
example : ∀ i : ℕ, 0 < i → ∃ f : ℝ → ℝ, ∀ n ≥ i, ∀ R : Matrix (Fin n) (Fin n) ℝ, Hoffman.Sym R → Hoffman.Signed R → Hoffman.best R i ≤ f (Hoffman.eig R i) :=
  Hoffman.hoffman
#print axioms Hoffman.hoffman

-- rankone
example : ∀ i : ℕ, 0 < i → ∃ f : ℝ → ℝ, ∀ n ≥ i, ∀ R : Matrix (Fin n) (Fin n) ℝ, Hoffman.Sym R → Hoffman.Signed R → ∃ s : Fin n → ℝ, Hoffman.Signs s ∧ Hoffman.eig (R + Matrix.vecMulVec s s) i ≤ f (Hoffman.eig R i) :=
  Hoffman.rankOne
#print axioms Hoffman.rankOne

-- literal
example : ∀ (i : ℕ) (hi : 0 < i), ∃ f : ℝ → ℝ, Monotone f ∧ (∀ t ≤ 0, f t = 0) ∧ ∀ (n : ℕ) (hn : i ≤ n), ∀ R : Matrix (Fin n) (Fin n) ℝ, ∀ hR : R.IsHermitian, (∀ a b, R a b = -1 ∨ R a b = 1) → ∃ m : ℝ, IsLeast {v : ℝ | ∃ D : Matrix (Fin n) (Fin n) ℝ, (∀ a b, a ≠ b → D a b = 0) ∧ (∀ a, D a a = -1 ∨ D a a = 1) ∧ ∃ hA : (D * R * D + Matrix.of (fun _ _ => (1 : ℝ))).IsHermitian, hA.eigenvalues₀ ⟨i - 1, by simpa only [Fintype.card_fin] using (Nat.sub_lt hi Nat.one_pos).trans_le hn⟩ = v} m ∧ IsLeast {v : ℝ | ∃ s : Fin n → ℝ, (∀ a, s a = -1 ∨ s a = 1) ∧ ∃ hA : (R + Matrix.vecMulVec s s).IsHermitian, hA.eigenvalues₀ ⟨i - 1, by simpa only [Fintype.card_fin] using (Nat.sub_lt hi Nat.one_pos).trans_le hn⟩ = v} m ∧ m ≤ f (hR.eigenvalues₀ ⟨i - 1, by simpa only [Fintype.card_fin] using (Nat.sub_lt hi Nat.one_pos).trans_le hn⟩) :=
  Hoffman.explicitMinimum
#print axioms Hoffman.explicitMinimum

-- principal
example : ∀ (k d : ℕ) (E : Finset ℝ), ∃ (N : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ n : ℕ, k < n → ∀ G : Hoffman.Mat (Fin n), Hoffman.Palette d E G → (∀ m : ℕ, k < m → m ≤ N → ∀ f : Fin m → Fin n, Function.Injective f → Hoffman.eig (-(G.submatrix f f)) (k+1) ≤ 0) → Hoffman.eig (-G) (k+1) ≤ c :=
  Hoffman.principal
#print axioms Hoffman.principal

-- monotonicity
example : ∀ (i n : ℕ), 0 < i → i ≤ n → ∀ R : Hoffman.Mat (Fin n), Hoffman.Sym R → ∀ s : Fin n → ℝ, Hoffman.eig R i ≤ Hoffman.eig (Hoffman.upd R s) i :=
  Hoffman.updateMonotone
#print axioms Hoffman.updateMonotone

-- odd
example : ∀ (i n : ℕ), 0 < i → i ≤ n → ∀ R : Hoffman.Mat (Fin n), Hoffman.Sym R → Hoffman.Signed R → ∀ a : ℤ, Odd a → Hoffman.eig R i = (a : ℝ) → Hoffman.eig R i < Hoffman.best R i :=
  Hoffman.strictOdd
#print axioms Hoffman.strictOdd

-- parity
example : ∀ n : ℕ, ∀ R : Hoffman.Mat (Fin n), Hoffman.Sym R → Hoffman.Signed R → ∀ a : ℤ, Odd a → (a : ℝ) ∈ R.charpoly.roots → Odd n ∧ Multiset.count (a : ℝ) R.charpoly.roots = 1 :=
  Hoffman.oddSimple
#print axioms Hoffman.oddSimple

-- polynomials
example : Hoffman.Five.FivePolys :=
  Hoffman.Five.polynomials
#print axioms Hoffman.Five.polynomials

-- roots
example : Hoffman.Five.FiveSpectra :=
  Hoffman.Five.spectra
#print axioms Hoffman.Five.spectra

-- record
example : Hoffman.Alg.RecordLaw :=
  Hoffman.Alg.homogeneous
#print axioms Hoffman.Alg.homogeneous

-- cut
example : Hoffman.Alg.CutLaw :=
  Hoffman.Alg.cutCorrect
#print axioms Hoffman.Alg.cutCorrect

-- vote
example : Hoffman.Alg.VoteLaw :=
  Hoffman.Alg.voteCorrect
#print axioms Hoffman.Alg.voteCorrect

-- cost
example : Hoffman.Alg.CostLaw :=
  Hoffman.Alg.reads
#print axioms Hoffman.Alg.reads

-- retention
example : Hoffman.Alg.RecordLaw → Hoffman.Alg.CutLaw → Hoffman.Alg.VoteLaw → Hoffman.Alg.ProgramLaw :=
  Hoffman.Alg.retained
#print axioms Hoffman.Alg.retained

-- bound
example : Hoffman.Alg.ProgramLaw → Hoffman.Alg.ProgramBound :=
  Hoffman.Alg.fromRetention
#print axioms Hoffman.Alg.fromRetention

-- tight
example : Hoffman.Sym Hoffman.Five.R ∧ Hoffman.Signed Hoffman.Five.R ∧ Hoffman.eig Hoffman.Five.R 3 = 1 ∧ Hoffman.Alg.matrix Hoffman.Five.input = Hoffman.Five.R ∧ (Hoffman.Alg.run Hoffman.Five.input (by decide)).val = [true, true, true, true, false] ∧ (Hoffman.Alg.run Hoffman.Five.input (by decide)).cost = 15 ∧ Hoffman.Alg.signs Hoffman.Five.input (by decide) = Hoffman.Five.chosen ∧ Hoffman.eig (Hoffman.upd Hoffman.Five.R Hoffman.Five.chosen) 3 = 2 ∧ ∃ ρ : ℝ, 16/15 < ρ ∧ ρ < 2 ∧ ρ^3 - 8*ρ^2 + 8 = 0 ∧ Hoffman.Signs Hoffman.Five.optimum ∧ Hoffman.eig (Hoffman.upd Hoffman.Five.R Hoffman.Five.optimum) 3 = ρ ∧ Hoffman.best Hoffman.Five.R 3 = ρ :=
  Hoffman.Five.tight
#print axioms Hoffman.Five.tight

-- executable
example : Hoffman.Alg.ProgramLaw ∧ Hoffman.Alg.CostLaw ∧ Hoffman.Alg.ProgramBound ∧ ∀ (n : ℕ) (B : Hoffman.Alg.Bits n) (hn : 0 < n), (Hoffman.Alg.run B hn).val.length = n ∧ Hoffman.Signs (Hoffman.Alg.signs B hn) :=
  Hoffman.Alg.certified
#print axioms Hoffman.Alg.certified

-- realprogram
example : ∀ (i : ℕ) (hi : 0 < i), ∀ t : ℝ, ∃ C : ℝ, ∀ (n : ℕ) (hn : i ≤ n), ∀ R : Hoffman.Mat (Fin n), Hoffman.Sym R → Hoffman.Signed R → Hoffman.eig R i ≤ t → ∃ B : Hoffman.Alg.Bits n, Hoffman.Alg.matrix B = R ∧ (Hoffman.Alg.run B (hi.trans_le hn)).cost ≤ 12 * n * (Nat.log 2 n + 1) ∧ Hoffman.eig (Hoffman.sw R (Hoffman.Alg.signs B (hi.trans_le hn))) i ≤ C :=
  Hoffman.Alg.realUniform
#print axioms Hoffman.Alg.realUniform

-- witness
example : Hoffman.Eff.WitnessLaw :=
  Hoffman.Eff.witness
#print axioms Hoffman.Eff.witness

-- newgrid
example : Hoffman.Eff.GridLaw → Hoffman.Eff.NewGrid :=
  Hoffman.Eff.newGrid
#print axioms Hoffman.Eff.newGrid

-- rounding
example : Hoffman.Eff.GridLaw → Hoffman.Eff.StableLaw → Hoffman.Eff.Rounding :=
  Hoffman.Eff.rounding
#print axioms Hoffman.Eff.rounding

-- fitting
example : Hoffman.Eff.Fitting :=
  Hoffman.Eff.fitting
#print axioms Hoffman.Eff.fitting

-- stability
example : Hoffman.Eff.GapLaw → Hoffman.Eff.StableLaw :=
  Hoffman.Eff.stability
#print axioms Hoffman.Eff.stability

-- types
example : Hoffman.Eff.GridLaw → Hoffman.Eff.NewTypes :=
  Hoffman.Eff.newTypes
#print axioms Hoffman.Eff.newTypes

-- switched
example : Hoffman.Eff.GridLaw → Hoffman.Eff.Switched :=
  Hoffman.Eff.switched
#print axioms Hoffman.Eff.switched

-- base
example : Hoffman.Eff.GridLaw → Hoffman.Eff.Anchors → Hoffman.Eff.Fitting → Hoffman.Eff.TwoColors → Hoffman.Eff.Base :=
  Hoffman.Eff.base
#print axioms Hoffman.Eff.base

-- grid
example : Hoffman.Eff.GridLaw :=
  Hoffman.Eff.gridFacts
#print axioms Hoffman.Eff.gridFacts

-- gap
example : Hoffman.Eff.GridLaw → Hoffman.Eff.WitnessLaw → Hoffman.Eff.GapLaw :=
  Hoffman.Eff.gap
#print axioms Hoffman.Eff.gap

-- cloud
example : Hoffman.Eff.GridLaw → Hoffman.Eff.Clouds :=
  Hoffman.Eff.cloud
#print axioms Hoffman.Eff.cloud

-- anchors
example : Hoffman.Eff.Clouds → Hoffman.Eff.Rounding → Hoffman.Eff.Anchors :=
  Hoffman.Eff.anchors
#print axioms Hoffman.Eff.anchors

-- ramsey
example : Hoffman.Eff.TwoColors :=
  Hoffman.Eff.twoColors
#print axioms Hoffman.Eff.twoColors

-- descent
example : Hoffman.Eff.Base → Hoffman.Eff.GapLaw → Hoffman.Eff.NewGrid → Hoffman.Eff.NewTypes → Hoffman.Eff.Local :=
  Hoffman.Eff.inductionStep
#print axioms Hoffman.Eff.inductionStep

-- minority
example : Hoffman.Eff.PatternBound :=
  Hoffman.Eff.patternBound
#print axioms Hoffman.Eff.patternBound

-- columns
example : Hoffman.Eff.ColumnBound :=
  Hoffman.Eff.columnBound
#print axioms Hoffman.Eff.columnBound

-- retained
example : Hoffman.Eff.Retained :=
  Hoffman.Eff.retained
#print axioms Hoffman.Eff.retained

-- programstep
example : Hoffman.Eff.Local → Hoffman.Eff.PatternBound → Hoffman.Eff.ColumnBound → Hoffman.Eff.Retained → Hoffman.Eff.Switched → Hoffman.Eff.Effective :=
  Hoffman.Eff.programStep
#print axioms Hoffman.Eff.programStep

-- answerstep
example : Hoffman.Eff.Effective → Hoffman.Eff.AnswersWithBound :=
  Hoffman.Eff.answerStep
#print axioms Hoffman.Eff.answerStep

-- localgrid
example : Hoffman.Eff.Local :=
  Hoffman.Eff.localGrid
#print axioms Hoffman.Eff.localGrid

-- effective
example : Hoffman.Eff.Effective :=
  Hoffman.Eff.effective
#print axioms Hoffman.Eff.effective

-- majorant
example : Hoffman.Eff.AnswersWithBound :=
  Hoffman.Eff.hoffman
#print axioms Hoffman.Eff.hoffman

