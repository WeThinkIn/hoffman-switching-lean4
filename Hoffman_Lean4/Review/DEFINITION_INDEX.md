# Statement definitions · 陈述中的定义

The 150 audited theorem types reach **204 distinct counted names**. Use the source links to read each definition. A generated matcher links to the definition or theorem for which Lean generated it. The last column counts how many of the audited types reach that name, transitively. The raw graph contains the direct references and external boundary for each node.

下表统计阅读定理陈述时需要追溯的本项目定义。自动生成的模式匹配辅助项链接到对应的源声明。右栏是引用此项的定理陈述数，含间接引用。

[Theorem index](../THEOREM_INDEX.md) · [Method](scripts/DEFINITION_METRIC.md) · [Full graph](verification/StatementDefinitions.json)

## Seven original recursions · 七个递归定义

| Original | Proved reading formula |
| --- | --- |
| [`Hoffman.Eff.width`](../Lean/HoffmanNatBound.lean#L14-L16) | [`HoffmanReview.Constants.width_eq`](Lean/ReviewConstants.lean#L38-L51) |
| [`Hoffman.Eff.scale`](../Lean/HoffmanNatBound.lean#L36-L38) | [`HoffmanReview.Constants.scale_eq`](Lean/ReviewConstants.lean#L68-L73) |
| [`Hoffman.Eff.levels`](../Lean/HoffmanNatBound.lean#L60-L65) | [`HoffmanReview.Constants.levels_eq`](Lean/ReviewConstants.lean#L124-L133) |
| [`Hoffman.Alg.record`](../Lean/HoffmanProgram.lean#L35-L43) | [`HoffmanReview.Selector.record_eq`](Lean/ReviewSelector.lean#L57-L59) |
| [`Hoffman.Alg.chooseRow`](../Lean/HoffmanProgram.lean#L51-L58) | [`HoffmanReview.Selector.chooseRow_eq`](Lean/ReviewSelector.lean#L82-L88) |
| [`Hoffman.Alg.rounds`](../Lean/HoffmanProgram.lean#L65-L70) | [`HoffmanReview.Selector.rounds_eq`](Lean/ReviewSelector.lean#L112-L118) |
| [`Hoffman.SelectorAux.rounds`](../Lean/HoffmanSelector.lean#L74-L79) | [`HoffmanReview.keepMajority_eq`](Lean/ReviewChoices.lean#L30-L36) |

## ReviewChoices

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`HoffmanReview.fixedRun`](Lean/ReviewChoices.lean#L48-L55) | definition | 4 |
| [`HoffmanReview.fixedWord`](Lean/ReviewChoices.lean#L64-L65) | definition | 3 |
| [`HoffmanReview.keepMajority`](Lean/ReviewChoices.lean#L24-L26) | definition | 2 |
| [`HoffmanReview.parameters`](Lean/ReviewChoices.lean#L75-L79) | definition | 2 |

## ReviewConstants

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`HoffmanReview.Constants.bound`](Lean/ReviewConstants.lean#L136-L139) | definition | 8 |
| [`HoffmanReview.Constants.growth`](Lean/ReviewConstants.lean#L55-L59) | definition | 17 |
| [`HoffmanReview.Constants.levels`](Lean/ReviewConstants.lean#L110-L113) | definition | 12 |
| [`HoffmanReview.Constants.nextPair`](Lean/ReviewConstants.lean#L98-L101) | definition | 13 |
| [`HoffmanReview.Constants.nextPair.match_1`](Lean/ReviewConstants.lean#L98-L101) | matcher | 13 |
| [`HoffmanReview.Constants.scale`](Lean/ReviewConstants.lean#L66-L66) | definition | 16 |
| [`HoffmanReview.Constants.shift`](Lean/ReviewConstants.lean#L82-L86) | definition | 13 |
| [`HoffmanReview.Constants.tests`](Lean/ReviewConstants.lean#L76-L79) | definition | 14 |
| [`HoffmanReview.Constants.width`](Lean/ReviewConstants.lean#L25-L26) | definition | 18 |

## ReviewEnvelope

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`HoffmanReview.beta`](Lean/ReviewEnvelope.lean#L26-L26) | definition | 7 |
| [`HoffmanReview.candidates`](Lean/ReviewEnvelope.lean#L21-L23) | definition | 7 |

## ReviewGraph

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`HoffmanReview.graphBoundAt`](Lean/ReviewGraph.lean#L20-L22) | definition | 1 |

## ReviewInertia

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`HoffmanReview.negativeCount`](Lean/ReviewInertia.lean#L20-L21) | definition | 7 |

## ReviewLocal

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`HoffmanReview.gridInertia.match_1`](Lean/ReviewLocal.lean#L85-L101) | matcher | 1 |
| [`HoffmanReview.sparseSplit`](Lean/ReviewLocal.lean#L24-L28) | definition | 4 |

## ReviewSelector

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`HoffmanReview.Selector.chooseRow`](Lean/ReviewSelector.lean#L79-L80) | definition | 15 |
| [`HoffmanReview.Selector.compareRows`](Lean/ReviewSelector.lean#L73-L76) | definition | 15 |
| [`HoffmanReview.Selector.cut`](Lean/ReviewSelector.lean#L93-L96) | definition | 14 |
| [`HoffmanReview.Selector.cutStep`](Lean/ReviewSelector.lean#L104-L106) | definition | 13 |
| [`HoffmanReview.Selector.finish`](Lean/ReviewSelector.lean#L121-L124) | definition | 8 |
| [`HoffmanReview.Selector.record`](Lean/ReviewSelector.lean#L35-L36) | definition | 14 |
| [`HoffmanReview.Selector.recordStep`](Lean/ReviewSelector.lean#L24-L32) | definition | 14 |
| [`HoffmanReview.Selector.recordStep.match_1`](Lean/ReviewSelector.lean#L24-L32) | matcher | 14 |
| [`HoffmanReview.Selector.rounds`](Lean/ReviewSelector.lean#L109-L110) | definition | 13 |
| [`HoffmanReview.Selector.run`](Lean/ReviewSelector.lean#L132-L135) | definition | 7 |
| [`HoffmanReview.Selector.start`](Lean/ReviewSelector.lean#L62-L64) | definition | 9 |

## ReviewStatement

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`HoffmanReview.atRank`](Lean/ReviewStatement.lean#L22-L23) | definition | 8 |
| [`HoffmanReview.diagonalValues`](Lean/ReviewStatement.lean#L26-L29) | definition | 6 |
| [`HoffmanReview.updateValues`](Lean/ReviewStatement.lean#L32-L34) | definition | 7 |

## ReviewUniform

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`HoffmanReview.majorant`](Lean/ReviewUniform.lean#L23-L25) | definition | 4 |
| [`HoffmanReview.select`](Lean/ReviewUniform.lean#L74-L75) | definition | 2 |
| [`HoffmanReview.word`](Lean/ReviewUniform.lean#L45-L46) | definition | 6 |

## HoffmanCompanionDefs

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`Hoffman.Alg.CostLaw`](../Lean/HoffmanCompanionDefs.lean#L49-L51) | definition | 2 |
| [`Hoffman.Alg.CutLaw`](../Lean/HoffmanCompanionDefs.lean#L28-L35) | definition | 2 |
| [`Hoffman.Alg.ProgramBound`](../Lean/HoffmanCompanionDefs.lean#L53-L56) | definition | 2 |
| [`Hoffman.Alg.ProgramLaw`](../Lean/HoffmanCompanionDefs.lean#L43-L47) | definition | 3 |
| [`Hoffman.Alg.RecordLaw`](../Lean/HoffmanCompanionDefs.lean#L22-L26) | definition | 2 |
| [`Hoffman.Alg.VoteLaw`](../Lean/HoffmanCompanionDefs.lean#L37-L40) | definition | 2 |
| [`Hoffman.Alg.matrix`](../Lean/HoffmanCompanionDefs.lean#L17-L17) | definition | 22 |
| [`Hoffman.Alg.sign`](../Lean/HoffmanCompanionDefs.lean#L15-L15) | definition | 27 |
| [`Hoffman.Alg.signs`](../Lean/HoffmanCompanionDefs.lean#L19-L20) | definition | 15 |
| [`Hoffman.Five.FivePolys`](../Lean/HoffmanCompanionDefs.lean#L80-L83) | definition | 1 |
| [`Hoffman.Five.FiveSpectra`](../Lean/HoffmanCompanionDefs.lean#L85-L92) | definition | 1 |
| [`Hoffman.Five.R`](../Lean/HoffmanCompanionDefs.lean#L63-L65) | definition | 5 |
| [`Hoffman.Five.chosen`](../Lean/HoffmanCompanionDefs.lean#L68-L68) | definition | 3 |
| [`Hoffman.Five.input`](../Lean/HoffmanCompanionDefs.lean#L69-L69) | definition | 2 |
| [`Hoffman.Five.optimum`](../Lean/HoffmanCompanionDefs.lean#L67-L67) | definition | 3 |
| [`Hoffman.Five.pA`](../Lean/HoffmanCompanionDefs.lean#L75-L75) | definition | 2 |
| [`Hoffman.Five.pB`](../Lean/HoffmanCompanionDefs.lean#L76-L76) | definition | 2 |
| [`Hoffman.Five.pC`](../Lean/HoffmanCompanionDefs.lean#L77-L77) | definition | 2 |
| [`Hoffman.Five.pD`](../Lean/HoffmanCompanionDefs.lean#L78-L78) | definition | 2 |
| [`Hoffman.Five.p₀`](../Lean/HoffmanCompanionDefs.lean#L74-L74) | definition | 2 |
| [`Hoffman.Five.q₀`](../Lean/HoffmanCompanionDefs.lean#L73-L73) | definition | 2 |

## HoffmanDefs

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`Hoffman.AnchorLaw`](../Lean/HoffmanDefs.lean#L126-L134) | definition | 2 |
| [`Hoffman.Anchored`](../Lean/HoffmanDefs.lean#L119-L122) | definition | 6 |
| [`Hoffman.BaseLaw`](../Lean/HoffmanDefs.lean#L63-L66) | definition | 2 |
| [`Hoffman.Choices`](../Lean/HoffmanDefs.lean#L230-L230) | definition | 34 |
| [`Hoffman.Cloud`](../Lean/HoffmanDefs.lean#L82-L95) | structure | 8 |
| [`Hoffman.CloudLaw`](../Lean/HoffmanDefs.lean#L97-L102) | definition | 2 |
| [`Hoffman.CompressLaw`](../Lean/HoffmanDefs.lean#L206-L210) | definition | 2 |
| [`Hoffman.Few`](../Lean/HoffmanDefs.lean#L77-L78) | definition | 17 |
| [`Hoffman.Fit`](../Lean/HoffmanDefs.lean#L155-L162) | structure | 4 |
| [`Hoffman.FitLaw`](../Lean/HoffmanDefs.lean#L164-L167) | definition | 1 |
| [`Hoffman.Frame`](../Lean/HoffmanDefs.lean#L138-L148) | structure | 2 |
| [`Hoffman.FrameLaw`](../Lean/HoffmanDefs.lean#L150-L153) | definition | 1 |
| [`Hoffman.Hom`](../Lean/HoffmanDefs.lean#L68-L69) | definition | 20 |
| [`Hoffman.J`](../Lean/HoffmanDefs.lean#L199-L199) | definition | 44 |
| [`Hoffman.LocalLaw`](../Lean/HoffmanDefs.lean#L58-L61) | definition | 3 |
| [`Hoffman.Mat`](../Lean/HoffmanDefs.lean#L18-L18) | definition | 115 |
| [`Hoffman.MinLaw`](../Lean/HoffmanDefs.lean#L252-L254) | definition | 2 |
| [`Hoffman.NegLe`](../Lean/HoffmanDefs.lean#L36-L37) | definition | 21 |
| [`Hoffman.ObstructionLaw`](../Lean/HoffmanDefs.lean#L185-L188) | definition | 2 |
| [`Hoffman.PSD`](../Lean/HoffmanDefs.lean#L29-L29) | definition | 20 |
| [`Hoffman.Pair`](../Lean/HoffmanDefs.lean#L48-L48) | definition | 23 |
| [`Hoffman.Palette`](../Lean/HoffmanDefs.lean#L55-L56) | definition | 14 |
| [`Hoffman.Pattern`](../Lean/HoffmanDefs.lean#L176-L183) | definition | 9 |
| [`Hoffman.ProjectLaw`](../Lean/HoffmanDefs.lean#L170-L173) | definition | 1 |
| [`Hoffman.RamseyLaw`](../Lean/HoffmanDefs.lean#L71-L74) | definition | 3 |
| [`Hoffman.RoundLaw`](../Lean/HoffmanDefs.lean#L104-L109) | definition | 2 |
| [`Hoffman.SelectLaw`](../Lean/HoffmanDefs.lean#L192-L197) | definition | 2 |
| [`Hoffman.Selector`](../Lean/HoffmanDefs.lean#L190-L190) | definition | 4 |
| [`Hoffman.SharpAnswers`](../Lean/HoffmanDefs.lean#L260-L262) | definition | 2 |
| [`Hoffman.ShortPSD`](../Lean/HoffmanDefs.lean#L44-L46) | definition | 13 |
| [`Hoffman.Signed`](../Lean/HoffmanDefs.lean#L24-L24) | definition | 41 |
| [`Hoffman.Signs`](../Lean/HoffmanDefs.lean#L22-L22) | definition | 56 |
| [`Hoffman.SpectralLaw`](../Lean/HoffmanDefs.lean#L220-L222) | definition | 3 |
| [`Hoffman.SwitchLaw`](../Lean/HoffmanDefs.lean#L247-L250) | definition | 2 |
| [`Hoffman.Sym`](../Lean/HoffmanDefs.lean#L20-L20) | definition | 85 |
| [`Hoffman.Tests`](../Lean/HoffmanDefs.lean#L40-L42) | definition | 13 |
| [`Hoffman.Trinary`](../Lean/HoffmanDefs.lean#L117-L117) | definition | 6 |
| [`Hoffman.Typed`](../Lean/HoffmanDefs.lean#L51-L53) | definition | 18 |
| [`Hoffman.UniformLaw`](../Lean/HoffmanDefs.lean#L224-L228) | definition | 3 |
| [`Hoffman.ZeroLaw`](../Lean/HoffmanDefs.lean#L256-L258) | definition | 2 |
| [`Hoffman.best`](../Lean/HoffmanDefs.lean#L232-L233) | definition | 33 |
| [`Hoffman.diff`](../Lean/HoffmanDefs.lean#L111-L112) | definition | 7 |
| [`Hoffman.eig`](../Lean/HoffmanDefs.lean#L214-L218) | definition | 67 |
| [`Hoffman.ipDiff`](../Lean/HoffmanDefs.lean#L114-L115) | definition | 7 |
| [`Hoffman.q`](../Lean/HoffmanDefs.lean#L26-L27) | definition | 37 |
| [`Hoffman.shift`](../Lean/HoffmanDefs.lean#L31-L32) | definition | 19 |
| [`Hoffman.sw`](../Lean/HoffmanDefs.lean#L200-L201) | definition | 44 |
| [`Hoffman.swTest`](../Lean/HoffmanDefs.lean#L203-L204) | definition | 5 |
| [`Hoffman.upd`](../Lean/HoffmanDefs.lean#L244-L245) | definition | 20 |

## HoffmanDescent

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`Hoffman.DescentAux.reduce`](../Lean/HoffmanDescent.lean#L14-L15) | definition | 3 |

## HoffmanEffectiveDefs

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`Hoffman.Eff.Anchors`](../Lean/HoffmanEffectiveDefs.lean#L63-L72) | definition | 2 |
| [`Hoffman.Eff.AnswersWithBound`](../Lean/HoffmanEffectiveDefs.lean#L148-L151) | definition | 2 |
| [`Hoffman.Eff.Base`](../Lean/HoffmanEffectiveDefs.lean#L85-L88) | definition | 2 |
| [`Hoffman.Eff.Clouds`](../Lean/HoffmanEffectiveDefs.lean#L49-L54) | definition | 2 |
| [`Hoffman.Eff.ColumnBound`](../Lean/HoffmanEffectiveDefs.lean#L120-L124) | definition | 2 |
| [`Hoffman.Eff.Effective`](../Lean/HoffmanEffectiveDefs.lean#L139-L142) | definition | 4 |
| [`Hoffman.Eff.Fitting`](../Lean/HoffmanEffectiveDefs.lean#L74-L77) | definition | 2 |
| [`Hoffman.Eff.GapLaw`](../Lean/HoffmanEffectiveDefs.lean#L36-L41) | definition | 3 |
| [`Hoffman.Eff.GridLaw`](../Lean/HoffmanEffectiveDefs.lean#L22-L26) | definition | 8 |
| [`Hoffman.Eff.Local`](../Lean/HoffmanEffectiveDefs.lean#L109-L113) | definition | 4 |
| [`Hoffman.Eff.NewGrid`](../Lean/HoffmanEffectiveDefs.lean#L91-L99) | definition | 2 |
| [`Hoffman.Eff.NewTypes`](../Lean/HoffmanEffectiveDefs.lean#L101-L107) | definition | 2 |
| [`Hoffman.Eff.PatternBound`](../Lean/HoffmanEffectiveDefs.lean#L115-L118) | definition | 2 |
| [`Hoffman.Eff.Retained`](../Lean/HoffmanEffectiveDefs.lean#L126-L130) | definition | 2 |
| [`Hoffman.Eff.Rounding`](../Lean/HoffmanEffectiveDefs.lean#L56-L61) | definition | 2 |
| [`Hoffman.Eff.StableLaw`](../Lean/HoffmanEffectiveDefs.lean#L43-L47) | definition | 2 |
| [`Hoffman.Eff.Switched`](../Lean/HoffmanEffectiveDefs.lean#L132-L137) | definition | 2 |
| [`Hoffman.Eff.TwoColors`](../Lean/HoffmanEffectiveDefs.lean#L79-L83) | definition | 2 |
| [`Hoffman.Eff.WitnessLaw`](../Lean/HoffmanEffectiveDefs.lean#L29-L34) | definition | 2 |
| [`Hoffman.Eff.grid`](../Lean/HoffmanEffectiveDefs.lean#L19-L20) | definition | 15 |
| [`Hoffman.Eff.majorant`](../Lean/HoffmanEffectiveDefs.lean#L145-L146) | definition | 7 |

## HoffmanNatBound

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`Hoffman.Eff.badCount`](../Lean/HoffmanNatBound.lean#L46-L49) | definition | 22 |
| [`Hoffman.Eff.baseC`](../Lean/HoffmanNatBound.lean#L53-L53) | definition | 22 |
| [`Hoffman.Eff.baseD`](../Lean/HoffmanNatBound.lean#L52-L52) | definition | 22 |
| [`Hoffman.Eff.baseN`](../Lean/HoffmanNatBound.lean#L51-L51) | definition | 24 |
| [`Hoffman.Eff.bound`](../Lean/HoffmanNatBound.lean#L75-L78) | definition | 13 |
| [`Hoffman.Eff.cap`](../Lean/HoffmanNatBound.lean#L30-L30) | definition | 35 |
| [`Hoffman.Eff.cloudSize`](../Lean/HoffmanNatBound.lean#L23-L23) | definition | 36 |
| [`Hoffman.Eff.columns`](../Lean/HoffmanNatBound.lean#L72-L72) | definition | 23 |
| [`Hoffman.Eff.cutoff`](../Lean/HoffmanNatBound.lean#L73-L73) | definition | 20 |
| [`Hoffman.Eff.envelope`](../Lean/HoffmanNatBound.lean#L81-L82) | definition | 7 |
| [`Hoffman.Eff.exceptions`](../Lean/HoffmanNatBound.lean#L22-L22) | definition | 36 |
| [`Hoffman.Eff.fitSize`](../Lean/HoffmanNatBound.lean#L29-L29) | definition | 36 |
| [`Hoffman.Eff.gridNext`](../Lean/HoffmanNatBound.lean#L57-L57) | definition | 22 |
| [`Hoffman.Eff.grow`](../Lean/HoffmanNatBound.lean#L32-L34) | definition | 27 |
| [`Hoffman.Eff.levels`](../Lean/HoffmanNatBound.lean#L60-L65) | definition | 20 |
| [`Hoffman.Eff.levels.match_1`](../Lean/HoffmanNatBound.lean#L60-L65) | matcher | 20 |
| [`Hoffman.Eff.mass`](../Lean/HoffmanNatBound.lean#L18-L18) | definition | 30 |
| [`Hoffman.Eff.minorityCap`](../Lean/HoffmanNatBound.lean#L68-L70) | definition | 23 |
| [`Hoffman.Eff.need`](../Lean/HoffmanNatBound.lean#L40-L43) | definition | 24 |
| [`Hoffman.Eff.order`](../Lean/HoffmanNatBound.lean#L31-L31) | definition | 35 |
| [`Hoffman.Eff.profile`](../Lean/HoffmanNatBound.lean#L28-L28) | definition | 31 |
| [`Hoffman.Eff.ramSize`](../Lean/HoffmanNatBound.lean#L45-L45) | definition | 31 |
| [`Hoffman.Eff.roundSize`](../Lean/HoffmanNatBound.lean#L26-L26) | definition | 29 |
| [`Hoffman.Eff.sampleSize`](../Lean/HoffmanNatBound.lean#L21-L21) | definition | 36 |
| [`Hoffman.Eff.scale`](../Lean/HoffmanNatBound.lean#L36-L38) | definition | 26 |
| [`Hoffman.Eff.scale.match_1`](../Lean/HoffmanNatBound.lean#L36-L38) | matcher | 26 |
| [`Hoffman.Eff.typesNext`](../Lean/HoffmanNatBound.lean#L56-L56) | definition | 30 |
| [`Hoffman.Eff.width`](../Lean/HoffmanNatBound.lean#L14-L16) | definition | 33 |
| [`Hoffman.Eff.width.match_1`](../Lean/HoffmanNatBound.lean#L14-L16) | matcher | 33 |

## HoffmanProgram

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`Hoffman.Alg.Bits`](../Lean/HoffmanProgram.lean#L11-L11) | definition | 37 |
| [`Hoffman.Alg.Counted`](../Lean/HoffmanProgram.lean#L15-L18) | structure | 37 |
| [`Hoffman.Alg.Groups`](../Lean/HoffmanProgram.lean#L13-L13) | definition | 37 |
| [`Hoffman.Alg.Rows`](../Lean/HoffmanProgram.lean#L12-L12) | definition | 37 |
| [`Hoffman.Alg.chooseRow`](../Lean/HoffmanProgram.lean#L51-L58) | definition | 27 |
| [`Hoffman.Alg.chooseRow.match_1`](../Lean/HoffmanProgram.lean#L51-L58) | matcher | 27 |
| [`Hoffman.Alg.cut`](../Lean/HoffmanProgram.lean#L60-L63) | definition | 26 |
| [`Hoffman.Alg.finish`](../Lean/HoffmanProgram.lean#L72-L75) | definition | 18 |
| [`Hoffman.Alg.fiveCycle`](../Lean/HoffmanProgram.lean#L83-L84) | definition | 2 |
| [`Hoffman.Alg.larger`](../Lean/HoffmanProgram.lean#L30-L30) | definition | 36 |
| [`Hoffman.Alg.record`](../Lean/HoffmanProgram.lean#L35-L43) | definition | 26 |
| [`Hoffman.Alg.record.match_1`](../Lean/HoffmanProgram.lean#L35-L43) | matcher | 26 |
| [`Hoffman.Alg.rounds`](../Lean/HoffmanProgram.lean#L65-L70) | definition | 24 |
| [`Hoffman.Alg.rounds.match_1`](../Lean/HoffmanProgram.lean#L65-L70) | matcher | 24 |
| [`Hoffman.Alg.run`](../Lean/HoffmanProgram.lean#L77-L80) | definition | 17 |
| [`Hoffman.Alg.scan`](../Lean/HoffmanProgram.lean#L23-L27) | definition | 37 |
| [`Hoffman.Alg.score`](../Lean/HoffmanProgram.lean#L31-L31) | definition | 34 |
| [`Hoffman.Alg.start`](../Lean/HoffmanProgram.lean#L45-L47) | definition | 20 |
| [`Hoffman.Alg.vote`](../Lean/HoffmanProgram.lean#L29-L29) | definition | 36 |

## HoffmanSelector

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`Hoffman.SelectorAux.fiber`](../Lean/HoffmanSelector.lean#L12-L13) | definition | 5 |
| [`Hoffman.SelectorAux.minority`](../Lean/HoffmanSelector.lean#L15-L16) | definition | 4 |
| [`Hoffman.SelectorAux.pick`](../Lean/HoffmanSelector.lean#L67-L68) | definition | 2 |
| [`Hoffman.SelectorAux.rounds`](../Lean/HoffmanSelector.lean#L74-L79) | definition | 1 |
| [`Hoffman.SelectorAux.rounds.match_1`](../Lean/HoffmanSelector.lean#L74-L79) | matcher | 1 |
| [`Hoffman.SelectorAux.vote`](../Lean/HoffmanSelector.lean#L18-L19) | definition | 4 |

## examples.Decomposition

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`Decomposition.Small`](../examples/Decomposition.lean#L17-L18) | definition | 4 |
| [`Decomposition.Split`](../examples/Decomposition.lean#L21-L23) | definition | 4 |

## examples.FixedParameters

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`FixedParameters.budget`](../examples/FixedParameters.lean#L162-L162) | definition | 2 |
| [`FixedParameters.ceiling`](../examples/FixedParameters.lean#L164-L165) | definition | 2 |
| [`FixedParameters.coefficient`](../examples/FixedParameters.lean#L46-L46) | definition | 3 |
| [`FixedParameters.finalRows`](../examples/FixedParameters.lean#L28-L31) | definition | 5 |
| [`FixedParameters.finishVotes`](../examples/FixedParameters.lean#L33-L36) | definition | 5 |
| [`FixedParameters.initialRows`](../examples/FixedParameters.lean#L24-L26) | definition | 5 |
| [`FixedParameters.requested`](../examples/FixedParameters.lean#L159-L160) | definition | 2 |
| [`FixedParameters.sampleSize`](../examples/FixedParameters.lean#L131-L131) | definition | 3 |
| [`FixedParameters.select`](../examples/FixedParameters.lean#L40-L41) | definition | 5 |
| [`FixedParameters.word`](../examples/FixedParameters.lean#L43-L44) | definition | 3 |

## examples.GraphSwitching

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`GraphSwitching.Simple`](../examples/GraphSwitching.lean#L14-L15) | definition | 5 |
| [`GraphSwitching.base`](../examples/GraphSwitching.lean#L23-L23) | definition | 4 |
| [`GraphSwitching.cut`](../examples/GraphSwitching.lean#L17-L18) | definition | 5 |
| [`GraphSwitching.graph`](../examples/GraphSwitching.lean#L25-L26) | definition | 1 |
| [`GraphSwitching.seidel`](../examples/GraphSwitching.lean#L20-L20) | definition | 3 |

## examples.Threshold

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`Threshold.Filled`](../examples/Threshold.lean#L16-L17) | definition | 1 |

## examples.UseTheorems

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`HoffmanExamples.encode`](../examples/UseTheorems.lean#L86-L88) | definition | 4 |

## examples.ZeroExample

| Declaration | Kind | Types |
| --- | --- | ---: |
| [`ZeroExample.R`](../examples/ZeroExample.lean#L31-L31) | definition | 1 |
| [`ZeroExample.input`](../examples/ZeroExample.lean#L32-L33) | definition | 1 |
| [`ZeroExample.u`](../examples/ZeroExample.lean#L30-L30) | definition | 1 |
