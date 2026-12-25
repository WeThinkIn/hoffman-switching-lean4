# Theorem index · 定理索引

Each name links to its Lean declaration and proof. The reference column follows the [Zenodo preprint](https://zenodo.org/records/25594660). T, L, P and C stand for theorem, lemma, proposition and corollary. A and B refer to appendices. A section link records a mathematical connection, including supporting implications or a derived consequence, without asserting a one-to-one transcription.

先看复核层，再按需追到原证明。每一行给出 Lean 源码位置、论文对应处及陈述所依赖的项目定义数。数字不含证明体。部分中间引理带前提，完整结论可从主定理入口查阅。

[Reading guide](READING_GUIDE.md) · [中文导读](Review/REVIEW_GUIDE.zh-CN.md) · [Definition index](Review/DEFINITION_INDEX.md) · [Counting method](Review/scripts/DEFINITION_METRIC.md)

## Review theorems · 复核层 (63)

### [ReviewChoices](Review/Lean/ReviewChoices.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`HoffmanReview.keepMajority_eq`](Review/Lean/ReviewChoices.lean#L30-L36) | §3 | Iterate the full majority step in the qualitative proof<br>反复应用保留整个多数类的操作 | 8 |
| [`HoffmanReview.retained_size`](Review/Lean/ReviewChoices.lean#L39-L42) | §3 | Bound the loss after any number of full majority steps<br>估计多轮完整多数选择后的集合大小 | 7 |
| [`HoffmanReview.fixedRun_eq`](Review/Lean/ReviewChoices.lean#L58-L61) | C8 | Match fixed-parameter output and cost in both branches<br>核对固定参数算法两个分支的输出和成本 | 28 |
| [`HoffmanReview.fixedWord_eq`](Review/Lean/ReviewChoices.lean#L67-L71) | C8 | Decode the same real signs from either implementation<br>从两种实现解码出相同实符号向量 | 31 |
| [`HoffmanReview.parameters_eq`](Review/Lean/ReviewChoices.lean#L81-L84) | C8 | Recover the original sample length and spectral cap<br>恢复原样本长度和谱上界 | 39 |
| [`HoffmanReview.fixedExact`](Review/Lean/ReviewChoices.lean#L88-L96) | C8 | Keep the exact linear coefficient and bounds without self-recursion<br>无自递归地保留线性系数与完整数值界 | 47 |
| [`HoffmanReview.linearCost`](Review/Lean/ReviewChoices.lean#L101-L111) | C8 | Choose all constants before the matrix order<br>先于矩阵阶数选定所有常数 | 23 |
| [`HoffmanReview.missesSomeRank`](Review/Lean/ReviewChoices.lean#L115-L128) | P15 | Give a strictly suboptimal rank for every proposed word<br>证明每个符号向量都至少在一个指标上严格次优 | 7 |

### [ReviewConstants](Review/Lean/ReviewConstants.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`HoffmanReview.Constants.doubledBudget`](Review/Lean/ReviewConstants.lean#L29-L35) | A.1 | Solve the repeated squaring and doubling formula<br>给出反复平方再翻倍的闭式 | 0 |
| [`HoffmanReview.Constants.width_eq`](Review/Lean/ReviewConstants.lean#L38-L51) | L19 | Express witness width as a sum of prefix products<br>把见证宽度写成前缀乘积之和 | 3 |
| [`HoffmanReview.Constants.growth_eq`](Review/Lean/ReviewConstants.lean#L61-L63) | A.2 | Identify one step of the scale growth rule<br>核对尺度增长的一步公式 | 13 |
| [`HoffmanReview.Constants.scale_eq`](Review/Lean/ReviewConstants.lean#L68-L73) | A.2 | Compute each scale as a finite iterate<br>以有限次函数迭代表示每一尺度 | 16 |
| [`HoffmanReview.Constants.tests_eq`](Review/Lean/ReviewConstants.lean#L88-L90) | A.2 | Maximize test orders over the same scales<br>在相同尺度上取最大检验阶数 | 19 |
| [`HoffmanReview.Constants.shift_eq`](Review/Lean/ReviewConstants.lean#L92-L94) | A.2 | Recover the row-discrepancy shift<br>还原由行差异界得到的平移量 | 22 |
| [`HoffmanReview.Constants.nextPair_eq`](Review/Lean/ReviewConstants.lean#L103-L106) | A.3 | Update both budgets from one pair<br>用同一对旧参数计算两个新参数 | 23 |
| [`HoffmanReview.Constants.levels_eq`](Review/Lean/ReviewConstants.lean#L124-L133) | A.3, (42) | Sum test orders and maximize shifts on one path<br>沿同一条有限路径求阶数和与最大平移量 | 32 |
| [`HoffmanReview.Constants.bound_eq`](Review/Lean/ReviewConstants.lean#L141-L142) | (17) | Preserve the exact integer ceiling<br>保持原始整数上界完全相同 | 37 |

### [ReviewCycle](Review/Lean/ReviewCycle.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`HoffmanReview.fiveCycle`](Review/Lean/ReviewCycle.lean#L19-L25) | P18 | Prove the input value and uniqueness of the root in (1,2)<br>验证输入谱值和目标三次根的唯一性 | 3 |
| [`HoffmanReview.optimum_vs_rule`](Review/Lean/ReviewCycle.lean#L29-L44) | P18 | Compare the optimum, isolating interval, bits and reads<br>并列最优值、隔离区间、返回符号和读取次数 | 36 |
| [`HoffmanReview.lowerAtOne`](Review/Lean/ReviewCycle.lean#L49-L59) | P18 | Obtain the exact cubic lower bound for arbitrary answers<br>任意候选函数在 1 处都不小于指定三次根 | 3 |
| [`HoffmanReview.beta_three`](Review/Lean/ReviewCycle.lean#L62-L67) | (20), P18 | Transfer the lower endpoint to the least monotone answer<br>把有理数下界传给最小非负非减上界 | 11 |

### [ReviewDerivation](Review/Lean/ReviewDerivation.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`HoffmanReview.localFromSplit`](Review/Lean/ReviewDerivation.lean#L20-L23) | T3 | Use the decomposition to supply the quantitative local input<br>由稀疏分解提供定量局部结论 | 35 |
| [`HoffmanReview.effectiveFromSplit`](Review/Lean/ReviewDerivation.lean#L28-L30) | T2 | Feed the local split into the program proof<br>将局部分解接入算法证明 | 54 |
| [`HoffmanReview.witnessAt`](Review/Lean/ReviewDerivation.lean#L34-L49) | T1, T2 | Show which sign vector works on each half-line<br>明确两段阈值各自采用的符号向量 | 48 |
| [`HoffmanReview.fromDecomposition`](Review/Lean/ReviewDerivation.lean#L53-L66) | T1–3 | Reach both attained minima from the sparse decomposition<br>从稀疏分解推出两个可达最小值的显式界 | 25 |

### [ReviewEnvelope](Review/Lean/ReviewEnvelope.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`HoffmanReview.beta_isLUB`](Review/Lean/ReviewEnvelope.lean#L32-L40) | (20) | Justify the finite supremum even on an empty sublevel<br>证明加入零后上确界总是有限 | 11 |
| [`HoffmanReview.beta_mono`](Review/Lean/ReviewEnvelope.lean#L43-L48) | (20) | Compare nested sublevel sets<br>通过次水平集包含关系得到单调性 | 11 |
| [`HoffmanReview.beta_least`](Review/Lean/ReviewEnvelope.lean#L52-L63) | (20) | Establish minimality in the pointwise order on functions<br>确立非负非减上界中的逐点最小性 | 11 |
| [`HoffmanReview.beta_le_majorant`](Review/Lean/ReviewEnvelope.lean#L67-L74) | (18), (20) | Compare the intrinsic and constructive envelopes<br>比较内禀上界和构造上界 | 41 |
| [`HoffmanReview.beta_zero`](Review/Lean/ReviewEnvelope.lean#L78-L80) | (20) | Identify the whole nonpositive branch<br>确定整个非正半轴上的值 | 11 |

### [ReviewGraph](Review/Lean/ReviewGraph.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`HoffmanReview.graphComparison`](Review/Lean/ReviewGraph.lean#L26-L50) | C9 | Compare the graph and matrix thresholds in both directions<br>双向比较图与矩阵的阈值界 | 15 |

### [ReviewInertia](Review/Lean/ReviewInertia.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`HoffmanReview.negativeCount_eq`](Review/Lean/ReviewInertia.lean#L24-L27) | (4) | Count negative roots with multiplicity in an eigenbasis<br>按重数统计特征基中的严格负根 | 1 |
| [`HoffmanReview.inertia_iff`](Review/Lean/ReviewInertia.lean#L102-L117) | (4) | Equate the coefficient test and actual negative inertia<br>证明系数空间检验与负惯性指标界等价 | 4 |

### [ReviewLocal](Review/Lean/ReviewLocal.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`HoffmanReview.sparseSplit_iff`](Review/Lean/ReviewLocal.lean#L32-L45) | (8)–(9) | Translate to Mathlib PSD and symmetric row error bounds<br>改写为 Mathlib 半正定性和对称误差行界 | 7 |
| [`HoffmanReview.principal_iff`](Review/Lean/ReviewLocal.lean#L49-L55) | (7) | Use negative root counts on ordinary principal submatrices<br>改用普通主子矩阵的负根计数 | 5 |
| [`HoffmanReview.shift_from_split`](Review/Lean/ReviewLocal.lean#L58-L63) | (10) | Infer the shifted count from the decomposition<br>从分解推得平移后的负根数界 | 2 |
| [`HoffmanReview.localInertia`](Review/Lean/ReviewLocal.lean#L67-L81) | T3 | State the finite-alphabet theorem with only two project definitions<br>仅用两个项目定义陈述有限字母表定理 | 2 |
| [`HoffmanReview.gridInertia`](Review/Lean/ReviewLocal.lean#L85-L101) | T3, A | Keep the explicit grid formula and the same two row budgets<br>给出显式网格公式及两种行界的共同常数 | 20 |
| [`HoffmanReview.sublevel_iff_inertia`](Review/Lean/ReviewLocal.lean#L105-L113) | (5) | Translate a sublevel inequality into a count for tI − R<br>把次水平集条件化为 tI − R 的负根计数 | 3 |

### [ReviewSelector](Review/Lean/ReviewSelector.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`HoffmanReview.Selector.record_eq`](Review/Lean/ReviewSelector.lean#L57-L59) | L5 | Identify the recording loop with the recursive program<br>将前向记录循环与递归程序对应 | 12 |
| [`HoffmanReview.Selector.start_eq`](Review/Lean/ReviewSelector.lean#L66-L69) | L5 | Preserve the first majority list and cost<br>保持初始多数列表及其成本 | 14 |
| [`HoffmanReview.Selector.chooseRow_eq`](Review/Lean/ReviewSelector.lean#L82-L88) | §3.2 | Verify the first maximizing row by a right fold<br>用右折叠验证首个最大化行 | 10 |
| [`HoffmanReview.Selector.cut_eq`](Review/Lean/ReviewSelector.lean#L98-L101) | §3.2 | Preserve the truncated majority and cost<br>保持截断多数列表及其成本 | 14 |
| [`HoffmanReview.Selector.rounds_eq`](Review/Lean/ReviewSelector.lean#L112-L118) | §3.2 | Iterate the cut and accumulate reads<br>迭代执行截取并累加读取次数 | 18 |
| [`HoffmanReview.Selector.finish_eq`](Review/Lean/ReviewSelector.lean#L126-L129) | §3.2 | Finish with the same list and cost<br>得到相同的最终列表与累计成本 | 27 |
| [`HoffmanReview.Selector.run_eq`](Review/Lean/ReviewSelector.lean#L139-L142) | T2 | Prove equality of ordered output and exact read count<br>证明有序输出和精确读取次数都相同 | 29 |

### [ReviewStatement](Review/Lean/ReviewStatement.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`HoffmanReview.atRank_iff`](Review/Lean/ReviewStatement.lean#L39-L42) | B | Bridge roots to the core on valid indices<br>在有效指标上对接有序特征根和核心定义 | 3 |
| [`HoffmanReview.symmetric_iff`](Review/Lean/ReviewStatement.lean#L45-L51) | (1) | Pass between transpose and entrywise symmetry<br>转换转置对称性与逐项对称性 | 2 |
| [`HoffmanReview.sameValues`](Review/Lean/ReviewStatement.lean#L65-L104) | (1) | Identify full candidate sets before taking minima<br>先证明全部候选值集合一致 | 9 |
| [`HoffmanReview.commonMinimum`](Review/Lean/ReviewStatement.lean#L107-L112) | (1) | Show the two minima have a common attained value<br>证明两个最小值一致且可达 | 10 |
| [`HoffmanReview.pointwise_iff`](Review/Lean/ReviewStatement.lean#L115-L132) | T1 | Translate both ways for each arbitrary function<br>对每一个固定的任意函数双向转换命题 | 12 |
| [`HoffmanReview.hoffman`](Review/Lean/ReviewStatement.lean#L136-L146) | T1 | One nondecreasing function bounds both attained minima<br>两个最小值都由同一非减函数控制 | 3 |

### [ReviewThreshold](Review/Lean/ReviewThreshold.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`HoffmanReview.gapTest`](Review/Lean/ReviewThreshold.lean#L22-L36) | P16 | Test one update in the spectral gap, allowing singularity<br>在谱隙中检验单个更新并允许奇异情形 | 2 |
| [`HoffmanReview.minimumInGap`](Review/Lean/ReviewThreshold.lean#L40-L56) | P16 | Test a sign minimizer without using an inverse<br>不用逆矩阵检验是否存在满足界的符号向量 | 7 |
| [`HoffmanReview.columnAtZero`](Review/Lean/ReviewThreshold.lean#L59-L64) | (19) | Identify the optimizer at a zero input eigenvalue<br>给出零特征值处的最优列向量 | 7 |
| [`HoffmanReview.arithmetic`](Review/Lean/ReviewThreshold.lean#L68-L94) | P17 | Combine monotonicity, integrality after division by two and odd-root simplicity<br>合并单调性、除二后的代数整性与奇整数单根结论 | 7 |

### [ReviewUniform](Review/Lean/ReviewUniform.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`HoffmanReview.majorant_eq`](Review/Lean/ReviewUniform.lean#L28-L30) | (18) | Identify both real-valued bounds as functions<br>证明两种实函数上界逐点相同 | 40 |
| [`HoffmanReview.explicit`](Review/Lean/ReviewUniform.lean#L33-L41) | T1 | Retain the exact threshold function with finite formulas<br>用有限表达式保留同一个显式阈值函数 | 29 |
| [`HoffmanReview.word_eq`](Review/Lean/ReviewUniform.lean#L48-L51) | T2 | Identify the returned word on every input<br>识别每个输入上实际解码的符号向量 | 32 |
| [`HoffmanReview.algorithm`](Review/Lean/ReviewUniform.lean#L55-L70) | T2 | Give indexed Boolean input, exact cost model and integer thresholds<br>布尔输入、查询次数模型与正整数阈值 | 45 |
| [`HoffmanReview.allIndices`](Review/Lean/ReviewUniform.lean#L80-L89) | T2 | Preserve the full real-input contract including length and cost<br>保留实矩阵输入下的完整结论、长度和成本 | 49 |
| [`HoffmanReview.select_bound`](Review/Lean/ReviewUniform.lean#L92-L100) | T2 | Separate the chosen word and spectral cap from the bookkeeping<br>明确所选向量及其谱界 | 46 |
| [`HoffmanReview.oneChoice`](Review/Lean/ReviewUniform.lean#L104-L113) | T2 | Make the order of the existential and universal quantifiers visible<br>直接展示选择函数、矩阵、指标和阈值的量词顺序 | 2 |

## Original library · 原库 (60)

### [HoffmanAnchor](Lean/HoffmanAnchor.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.anchors`](Lean/HoffmanAnchor.lean#L239-L280) | L12 | Pass from representative classes to bounded anchors<br>从代表类选取有界锚点 | 17 |

### [HoffmanBound](Lean/HoffmanBound.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.uniformStep`](Lean/HoffmanBound.lean#L94-L119) | T2 | Combine the selector, obstruction, compression and local shift<br>拼合选择、障碍、压缩与局部平移 | 25 |
| [`Hoffman.monotoneStep`](Lean/HoffmanBound.lean#L122-L157) | T1, (20) | Take the supremum of sublevel optima and zero<br>对次水平集上的最优值与零取上确界 | 16 |

### [HoffmanCertified](Lean/HoffmanCertified.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Alg.certified`](Lean/HoffmanCertified.lean#L10-L20) | T2 | Certify output, retention, cost and a uniform bound for one run<br>同一次运行的输出、保留列、成本与统一界 | 32 |
| [`Hoffman.Alg.realUniform`](Lean/HoffmanCertified.lean#L23-L46) | T2 | Encode a real sign matrix as a Boolean oracle<br>把实符号矩阵编码为布尔输入 | 27 |

### [HoffmanCloud](Lean/HoffmanCloud.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.cloud`](Lean/HoffmanCloud.lean#L272-L289) | L10 | Extend the matrix by simultaneous majority labels<br>引入同时满足多数条件的辅助标号 | 11 |

### [HoffmanCompress](Lean/HoffmanCompress.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.compress`](Lean/HoffmanCompress.lean#L239-L268) | L4 | Extend a short test using nearly constant columns<br>用近乎恒定的列延拓小规模检验 | 13 |

### [HoffmanCost](Lean/HoffmanCost.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Alg.reads`](Lean/HoffmanCost.lean#L85-L104) | L5 | Bound the number of indexed entry reads<br>给出按下标读取矩阵元的次数上界 | 19 |

### [HoffmanCut](Lean/HoffmanCut.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Alg.cutCorrect`](Lean/HoffmanCut.lean#L73-L102) | L5–7 | Verify the maximizing row and the retained half<br>验证最大少数派行和保留半数的操作 | 17 |
| [`Hoffman.Alg.voteCorrect`](Lean/HoffmanCut.lean#L104-L115) | L5–7 | Identify the list vote with the finite-set vote<br>把列表投票与集合投票对应起来 | 25 |

### [HoffmanDescent](Lean/HoffmanDescent.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.descent`](Lean/HoffmanDescent.lean#L268-L279) | §5 | Remove one negative direction for a finite alphabet<br>在有限字母表下逐次消去一个负方向 | 13 |

### [HoffmanEAnchors](Lean/HoffmanEAnchors.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.anchors`](Lean/HoffmanEAnchors.lean#L23-L43) | L12, A | Select anchors at a controlled grid scale<br>在可控网格尺度上选择锚点 | 33 |

### [HoffmanEBase](Lean/HoffmanEBase.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.base`](Lean/HoffmanEBase.lean#L19-L33) | P14, A | Absorb the base error by a specified shift<br>用指定平移量吸收基步误差 | 43 |

### [HoffmanECloud](Lean/HoffmanECloud.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.cloud`](Lean/HoffmanECloud.lean#L8-L26) | L10, A | Construct majority representatives on a rational grid<br>在有理网格上构造多数代表 | 16 |

### [HoffmanEDescent](Lean/HoffmanEDescent.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.inductionStep`](Lean/HoffmanEDescent.lean#L8-L48) | §5, A | Update test order and shift by one descent step<br>一次降阶后更新检验阶数与平移量 | 42 |

### [HoffmanEFitting](Lean/HoffmanEFitting.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.fitting`](Lean/HoffmanEFitting.lean#L33-L64) | L13, A | Fit the representative columns with explicit parameters<br>以显式参数拟合代表列 | 13 |

### [HoffmanEGap](Lean/HoffmanEGap.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.gap`](Lean/HoffmanEGap.lean#L15-L43) | A.1 | Turn an integer witness into a negative energy gap<br>由整数见证得到严格为负的能量间隔 | 10 |

### [HoffmanEGrid](Lean/HoffmanEGrid.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.gridFacts`](Lean/HoffmanEGrid.lean#L7-L25) | A | Check the grid cardinality, membership and entry bound<br>核对网格大小、成员资格与数值范围 | 2 |

### [HoffmanELocal](Lean/HoffmanELocal.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.localGrid`](Lean/HoffmanELocal.lean#L19-L24) | T3, A | Globalize local inertia tests with the computed shift<br>用显式常数把局部惯性检验推至整体 | 35 |

### [HoffmanEMajorant](Lean/HoffmanEMajorant.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.answerStep`](Lean/HoffmanEMajorant.lean#L47-L73) | T1, (18) | Make a monotone real envelope from integer estimates<br>由整数估计构造实数域上的单调上界 | 63 |

### [HoffmanENewGrid](Lean/HoffmanENewGrid.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.newGrid`](Lean/HoffmanENewGrid.lean#L58-L105) | A.3 | Control the grid after reducing a negative direction<br>控制消去一个负方向后的新网格 | 10 |

### [HoffmanEProgram](Lean/HoffmanEProgram.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.programStep`](Lean/HoffmanEProgram.lean#L20-L41) | T2, (17) | Combine the small- and large-order estimates<br>合并小阶与大阶两种估计 | 75 |

### [HoffmanERamsey](Lean/HoffmanERamsey.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.twoColors`](Lean/HoffmanERamsey.lean#L87-L93) | P14, A | Produce a large homogeneous set in a binary coloring<br>用二着色得到足够大的齐次集 | 6 |

### [HoffmanEResult](Lean/HoffmanEResult.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.effective`](Lean/HoffmanEResult.lean#L12-L13) | T2 | Certify the actual program against the integer bound<br>用整数上界验证实际程序 | 54 |
| [`Hoffman.Eff.hoffman`](Lean/HoffmanEResult.lean#L16-L17) | T1, (18) | Prove the specified monotone sublevel bound<br>证明指定的单调次水平集上界 | 40 |

### [HoffmanERetention](Lean/HoffmanERetention.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.retained`](Lean/HoffmanERetention.lean#L124-L142) | L7 | Bound the retained set and its exceptional entries<br>估计保留列数量和例外项 | 28 |

### [HoffmanERounding](Lean/HoffmanERounding.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.rounding`](Lean/HoffmanERounding.lean#L104-L128) | L11, A | Transfer short PSD tests at the specified rounding scale<br>在指定舍入尺度上传递小阶半正定检验 | 17 |

### [HoffmanEStability](Lean/HoffmanEStability.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.stability`](Lean/HoffmanEStability.lean#L55-L68) | L11, A | Use the energy gap to rule out a negative direction<br>借助能量间隔排除负方向 | 11 |

### [HoffmanESwitched](Lean/HoffmanESwitched.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.switched`](Lean/HoffmanESwitched.lean#L92-L100) | T2, (12) | Rescale the switched test matrix back to an eigenvalue<br>将切换检验矩阵的界还原为特征值界 | 17 |

### [HoffmanETests](Lean/HoffmanETests.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.patternBound`](Lean/HoffmanETests.lean#L12-L26) | L6 | Compute a sufficient forbidden-pattern size<br>给出足以排除三角构型的大小 | 10 |
| [`Hoffman.Eff.columnBound`](Lean/HoffmanETests.lean#L30-L54) | L4 | Compute a sufficient number of retained columns<br>计算压缩所需的保留列数 | 14 |

### [HoffmanETypes](Lean/HoffmanETypes.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.newTypes`](Lean/HoffmanETypes.lean#L15-L44) | A.3 | Count the types created by a single reduction<br>计算一步消元后产生的类型数 | 10 |

### [HoffmanEWitness](Lean/HoffmanEWitness.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Eff.witness`](Lean/HoffmanEWitness.lean#L199-L228) | L19 | Find a bounded integer negative witness<br>构造有界整数负方向见证 | 6 |

### [HoffmanFivePolys](Lean/HoffmanFivePolys.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Five.polynomials`](Lean/HoffmanFivePolys.lean#L185-L200) | P18 | Classify the five-cycle characteristic polynomials<br>分类五环及其更新矩阵的特征多项式 | 15 |

### [HoffmanFiveResult](Lean/HoffmanFiveResult.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Five.tight`](Lean/HoffmanFiveResult.lean#L25-L60) | P18 | Separate the optimal word from the rule's word<br>区分最优符号向量与算法返回的向量 | 36 |

### [HoffmanFiveRoots](Lean/HoffmanFiveRoots.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Five.spectra`](Lean/HoffmanFiveRoots.lean#L71-L118) | P18 | Locate the third roots with multiplicity<br>按重数确定各多项式的第三大根 | 10 |

### [HoffmanFrame](Lean/HoffmanFrame.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.frame`](Lean/HoffmanFrame.lean#L187-L211) | L13 | Build the orthogonal frame of column differences<br>由列差构造正交标架 | 11 |

### [HoffmanLiteral](Lean/HoffmanLiteral.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.explicitMinimum`](Lean/HoffmanLiteral.lean#L9-L73) | (1) | State both attained minima with the Hermitian spectrum<br>用厄米谱写出两个可达最小值 | 0 |

### [HoffmanMain](Lean/HoffmanMain.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.localTheorem`](Lean/HoffmanMain.lean#L36-L37) | T3, (10) | Complete the qualitative local-to-global shift<br>完成定性局部到整体的谱平移结论 | 10 |
| [`Hoffman.uniform`](Lean/HoffmanMain.lean#L40-L41) | T2 | Choose signs before the index and threshold<br>在指标和阈值之前选择符号 | 9 |
| [`Hoffman.refinement`](Lean/HoffmanMain.lean#L44-L45) | T1 | Add monotonicity and the nonpositive branch<br>强化为非减且非正半轴为零的上界 | 10 |
| [`Hoffman.hoffman`](Lean/HoffmanMain.lean#L48-L53) | T1 | Prove the original pointwise inequality<br>证明原问题的逐点不等式 | 9 |
| [`Hoffman.rankOne`](Lean/HoffmanMain.lean#L56-L69) | (1), T1 | Give the attaining rank-one formulation<br>给出由符号向量实现的秩一更新形式 | 5 |

### [HoffmanObstruction](Lean/HoffmanObstruction.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.obstruction`](Lean/HoffmanObstruction.lean#L295-L302) | L6 | Exclude triangular patterns by negative inertia<br>用负惯性指标排除三角构型 | 9 |

### [HoffmanParity](Lean/HoffmanParity.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.oddSimple`](Lean/HoffmanParity.lean#L30-L58) | P17 | Force odd order and simplicity at an odd integer root<br>奇整数根迫使矩阵阶数为奇数且该根为单根 | 3 |

### [HoffmanPrincipal](Lean/HoffmanPrincipal.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.principal`](Lean/HoffmanPrincipal.lean#L35-L56) | T3 | Use injective principal tests and ordered eigenvalues<br>用不重复主子矩阵和有序特征值检验 | 6 |

### [HoffmanProfiles](Lean/HoffmanProfiles.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.profiles`](Lean/HoffmanProfiles.lean#L152-L178) | P14 | Bound the number of discrepancies per row<br>约束每行的差异项数 | 21 |

### [HoffmanProgramBound](Lean/HoffmanProgramBound.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Alg.fromRetention`](Lean/HoffmanProgramBound.lean#L87-L113) | T2 | Deduce a spectral bound from retained columns<br>由保留列推出谱界 | 30 |

### [HoffmanProject](Lean/HoffmanProject.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.project`](Lean/HoffmanProject.lean#L309-L339) | L13 | Construct a PSD fit from the frame<br>由标架构造半正定拟合矩阵 | 10 |

### [HoffmanRamsey](Lean/HoffmanRamsey.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.ramsey`](Lean/HoffmanRamsey.lean#L85-L92) | §4 | Find homogeneous sets over a finite alphabet<br>在有限字母表中寻找齐次集 | 5 |

### [HoffmanRecord](Lean/HoffmanRecord.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Alg.homogeneous`](Lean/HoffmanRecord.lean#L110-L132) | L5 | Certify the homogeneous initial list<br>验证初始列表的齐次性 | 16 |

### [HoffmanRetention](Lean/HoffmanRetention.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.Alg.retained`](Lean/HoffmanRetention.lean#L116-L137) | L7 | Control columns by excluding the obstruction<br>排除三角构型后控制剩余列 | 33 |

### [HoffmanRound](Lean/HoffmanRound.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.rounding`](Lean/HoffmanRound.lean#L162-L189) | L11 | Transfer PSD by averaging over representatives<br>通过对代表类取平均传递半正定性 | 10 |

### [HoffmanSelector](Lean/HoffmanSelector.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.selector`](Lean/HoffmanSelector.lean#L211-L222) | §3 | Build a choice-based selector independently of spectral parameters<br>构造不使用谱参数的选择函数 | 11 |

### [HoffmanSpectral](Lean/HoffmanSpectral.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.spectral`](Lean/HoffmanSpectral.lean#L102-L108) | (5) | Compare ordered eigenvalues with shifted negative index<br>把有序特征值不等式转换成负惯性指标界 | 7 |

### [HoffmanStrict](Lean/HoffmanStrict.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.updateMonotone`](Lean/HoffmanStrict.lean#L24-L35) | P17 | Show rank-one addition cannot lower a fixed eigenvalue<br>证明半正定秩一更新不降低对应特征值 | 4 |
| [`Hoffman.strictOdd`](Lean/HoffmanStrict.lean#L78-L90) | P17 | Get strict increase at odd integer eigenvalues<br>证明奇整数特征值处最小值严格增大 | 9 |

### [HoffmanSwitch](Lean/HoffmanSwitch.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.switching`](Lean/HoffmanSwitch.lean#L19-L45) | (1) | Conjugate a diagonal switch into a rank-one update<br>把对角切换共轭成秩一更新 | 8 |
| [`Hoffman.minimum`](Lean/HoffmanSwitch.lean#L62-L68) | (1) | Show the finite infimum is attained<br>证明有限下确界可达 | 8 |

### [HoffmanZero](Lean/HoffmanZero.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Hoffman.zeroColumn`](Lean/HoffmanZero.lean#L56-L68) | (19) | Use any column when the input eigenvalue is nonpositive<br>输入特征值非正时取任意列 | 10 |

## Original applications · 原应用 (27)

### [HoffmanRoots](HoffmanRoots.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`HoffmanRoots.ordered`](HoffmanRoots.lean#L21-L33) | B | Match the sorted characteristic roots and the ordered spectrum<br>对应特征根降序表与有序谱 | 2 |
| [`HoffmanRoots.byRoots`](HoffmanRoots.lean#L38-L96) | T1, B | Read the entire claim without project definitions<br>不引入项目定义直接阅读完整命题 | 0 |

### [examples.UseTheorems](examples/UseTheorems.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`HoffmanExamples.allIndices`](examples/UseTheorems.lean#L93-L117) | T2 | Keep one word and cost for all real thresholds<br>所有实阈值共用一组符号和一次查询成本 | 55 |
| [`HoffmanExamples.cycleInterval`](examples/UseTheorems.lean#L134-L175) | P18 | Isolate the unique cubic root in (1,2)<br>用有理端点隔离区间内唯一的三次根 | 8 |
| [`HoffmanExamples.sublevel`](examples/UseTheorems.lean#L15-L53) | T1 | Attain both minima with the explicit real bound<br>用显式实函数控制两个可达最小值 | 30 |
| [`HoffmanExamples.third`](examples/UseTheorems.lean#L56-L58) | T1 | Specialize to index three in arbitrary order<br>将全阶结果专门化到第三大特征值 | 39 |
| [`HoffmanExamples.lowerAtOne`](examples/UseTheorems.lean#L62-L68) | P18 | Force every answer at 1 above 16/15<br>证明任何答案在 1 处都超过 16/15 | 9 |
| [`HoffmanExamples.programAtThree`](examples/UseTheorems.lean#L72-L80) | T2 | Bound cost and output at the third index<br>第三个指标下的查询成本与输出界 | 54 |

### [examples.FixedParameters](examples/FixedParameters.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`FixedParameters.linearReads`](examples/FixedParameters.lean#L49-L73) | C8 | Bound the reads for any supplied sample length<br>任意指定样本长度下的线性查询界 | 20 |
| [`FixedParameters.output`](examples/FixedParameters.lean#L75-L84) | C8 | Check sign membership and output length<br>核对符号取值与输出长度 | 22 |
| [`FixedParameters.linearSelector`](examples/FixedParameters.lean#L169-L200) | C8 | Instantiate the fixed parameters and bound the selected value<br>代入固定参数并控制所选向量的谱值 | 58 |

### [examples.Decomposition](examples/Decomposition.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Decomposition.finiteAlphabet`](examples/Decomposition.lean#L90-L125) | T3 | Produce the PSD matrix, negative directions and sparse error<br>给出半正定矩阵、负方向和稀疏误差 | 11 |
| [`Decomposition.onGrid`](examples/Decomposition.lean#L161-L200) | T3, A | Keep the explicit grid parameters for the whole split<br>分解中保留网格情形的显式参数 | 36 |
| [`Decomposition.principalTests`](examples/Decomposition.lean#L208-L221) | T3, (7) | Remove repetitions from coordinate pullbacks<br>将允许重复的坐标拉回化为普通主子矩阵 | 4 |
| [`Decomposition.forcesShift`](examples/Decomposition.lean#L225-L249) | T3, (10) | Obtain the inertia shift from the sparse split<br>由稀疏分解推出惯性平移 | 8 |

### [examples.GraphSwitching](examples/GraphSwitching.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`GraphSwitching.identity`](examples/GraphSwitching.lean#L48-L62) | C9 | Verify the crossing-edge complement identity<br>验证跨割边取补所对应的切换恒等式 | 9 |
| [`GraphSwitching.graphBound`](examples/GraphSwitching.lean#L114-L133) | C9 | Give an attained adjacency minimum and the Seidel shift<br>给出邻接矩阵最小值及塞德尔矩阵平移 | 42 |
| [`GraphSwitching.diagonalBounds`](examples/GraphSwitching.lean#L178-L215) | C9 | Bound the spectral effect of independent diagonal signs<br>控制自由对角符号对谱的影响 | 11 |
| [`GraphSwitching.transfer`](examples/GraphSwitching.lean#L218-L226) | C9 | Pass a graph bound back to sign matrices with additive cost 2<br>把图上的界加 2 后传回符号矩阵 | 12 |

### [examples.ZeroExample](examples/ZeroExample.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`ZeroExample.columnOptimal`](examples/ZeroExample.lean#L14-L28) | (19) | Every column attains the minimum at zero<br>输入对应特征值为零时每列均最优 | 10 |
| [`ZeroExample.four`](examples/ZeroExample.lean#L106-L122) | §3.4 | Separate the rule from the zero-branch optimum in order four<br>四阶例子区分选择算法与零点最优解 | 34 |

### [examples.Divisibility](examples/Divisibility.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Divisibility.integralHalf`](examples/Divisibility.lean#L15-L37) | P17 | Show half of each updated root is an algebraic integer<br>证明更新矩阵每个实根的一半是代数整数 | 4 |
| [`Divisibility.strict`](examples/Divisibility.lean#L40-L59) | P17 | Exclude equality by algebraic integrality<br>用代数整性排除等号 | 9 |

### [examples.Simultaneous](examples/Simultaneous.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Simultaneous.noCommon`](examples/Simultaneous.lean#L101-L115) | P15 | Exclude a simultaneous minimizer for every order at least two<br>排除二阶及以上的共同极小化向量 | 10 |

### [examples.Threshold](examples/Threshold.lean)

| Theorem | Paper | What to check / 核对内容 | Defs |
| --- | --- | --- | ---: |
| [`Threshold.inertia`](examples/Threshold.lean#L84-L125) | P16 | Use a solvable system at possibly singular inertia thresholds<br>在可能奇异的阈值处使用可解线性系统 | 5 |
| [`Threshold.atThreshold`](examples/Threshold.lean#L170-L190) | P16 | Cover the two interlacing cases and the gap for one update<br>单个更新的交错情形和谱隙检验 | 5 |
| [`Threshold.minimumTest`](examples/Threshold.lean#L193-L210) | P16 | Test feasibility after minimizing over all sign vectors<br>对所有符号向量取最小值后的可行性检验 | 9 |
