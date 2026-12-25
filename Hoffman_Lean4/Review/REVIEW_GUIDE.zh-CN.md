# Hoffman 符号矩阵猜想的 Lean 4 复核导读

[Zenodo 预印本](https://zenodo.org/records/25594660) · [离线阅读页](Reader.html) · [原始题面](../HoffmanRoots.lean#L38-L96) · [定理索引](../THEOREM_INDEX.md) · [验证命令](../REPRODUCE.md)

在 GitHub 上阅读时，可直接[下载中英双语阅读页](https://github.com/WeThinkIn/hoffman-switching-lean4/releases/download/local-lean4331-reproduction-20261225/hoffman-switching-lean4-Reader.html)。将 HTML 文件保存到本地，用浏览器打开，在搜索框输入 `T1` 或 `hoffman`，即可对照原命题、精简陈述和证明源码。阅读页可以离线使用，无需安装 Lean。要独立检验证明，使用[同一版本的完整代码与校验清单](https://github.com/WeThinkIn/hoffman-switching-lean4/releases/tag/local-lean4331-reproduction-20261225)。

如果只想先核对猜想本身，请从 [`HoffmanReview.hoffman`](Lean/ReviewStatement.lean#L136-L146) 开始。这条定理的陈述只用到本项目的三个定义，分别是特征根的位置和两种候选值集合。把这三个定义展开后，Lean 可以直接用它证明原附件的字面题面，见 [Contracts.lean 的首个例子](../tests/Contracts.lean)。

## 一、先检查量词

固定正整数 $i$，选出一个函数 $f_i$。此后才出现矩阵阶数 $n\ge i$、矩阵 $R$ 和实数阈值 $t$。因此 $f_i$ 不能使用 $n$、具体矩阵或某次运行结果作为额外参数。

设 $R$ 是任意实对称符号矩阵，**包括对角元在内**，每个元素都属于 $\lbrace -1,1\rbrace$。特征值按降序排列，重根重复计入。记 $D$ 为对角符号矩阵，记 $J_n$ 为全一矩阵。目标是

$$
\lambda_i(R)\le t\quad\Longrightarrow\quad
b_i(R):=\min_D\lambda_i(DRD+J_n)\le f_i(t).
$$

令 $t=\lambda_i(R)$ 就得到原问题。这里还证明了 $f_i$ 可取为非减函数，在整个非正半轴上为零。原问题并未假定任何正则性。[`pointwise_iff`](Lean/ReviewStatement.lean#L115-L132) 对**任意一个固定的函数**证明两种逐点表述等价，两个方向都不需要单调性。

| Lean 写法 | 数学含义 | 复核要点 |
| --- | --- | --- |
| `Fin n` | 从 0 到 $n-1$ 的下标集 | 行列从零开始编号，题中的特征值指标从一开始 |
| `Rᵀ = R` | 普通实对称性 | [与逐项对称性等价](Lean/ReviewStatement.lean#L45) |
| `atRank i A x` | 降序特征根列表的第 $i$ 项为 $x$ | 下标为 $i-1$，读取必须返回 `some x` |
| `diagonalValues i R` | 所有合法 $D$ 给出的第 $i$ 大特征值组成的集合 | 非对角元要求为零，每个对角元都取符号值 |
| `updateValues i R` | 所有 $R+ss^{\mathsf T}$ 给出的第 $i$ 大特征值组成的集合 | $s$ 的每个分量都为正一或负一 |
| `IsLeast S m` | $m\in S$ 且 $\forall x\in S,\ m\le x$ | 同时保证可达性和最小性 |
| `Hoffman.best R i` | 原库对切换后谱值集合取下确界 | [有限非空，故可达](../Lean/HoffmanSwitch.lean#L62) |
| `Hoffman.eig R i` | 对合法输入使用 Mathlib 的 `eigenvalues₀` | [有序根对照](../HoffmanRoots.lean#L21) 和 [有效指标等价式](Lean/ReviewStatement.lean#L39) 排除无效输入分支 |

对角符号矩阵满足 $D^2=I$。令 $s$ 为其对角元组成的列向量，则

$$
D(DRD+J_n)D=R+ss^{\mathsf T}.
$$

这说明同一个 $s$ 下两个矩阵相似。[`sameValues`](Lean/ReviewStatement.lean#L65-L104) 还把任意满足条件的 $D$ 还原为其对角元生成的矩阵，并证明**取最小值之前的两个候选集合已经相等**。[`commonMinimum`](Lean/ReviewStatement.lean#L107) 随后转移可达的最小值。

## 二、两个上界函数各有什么用

**先读内禀上界。** 论文式 (20) 在代码中由 [`candidates` 和 `beta`](Lean/ReviewEnvelope.lean#L19-L26) 表示。

$$
\beta_i(t)=\sup\bigl(\lbrace 0\rbrace\cup
\lbrace b_i(R): n\ge i,\ R=R^{\mathsf T},\ R_{ab}\in\lbrace -1,1\rbrace,\ \lambda_i(R)\le t\rbrace\bigr).
$$

1. 把 $0$ 放入集合，即使某个阈值下没有合格矩阵，也能保证非空。
2. 原始库的 [`refinement`](../Lean/HoffmanMain.lean#L44) 提供统一非减上界。[`beta_isLUB`](Lean/ReviewEnvelope.lean#L32) 用它证明候选集合有上界，故实数上确界确实具有所需性质。
3. 阈值增大时集合只会扩大，所以 $\beta_i$ 非减。设 $g$ 是任一非负、非减并满足原逐点不等式的函数。若 $\lambda_i(R)\le t$，则 $b_i(R)\le g(\lambda_i(R))\le g(t)$。取上确界得到 $\beta_i(t)\le g(t)$。
4. [`beta_least`](Lean/ReviewEnvelope.lean#L52-L63) 在函数的逐点序中形式化了这个最小性。比较对象要求非负且非减，不能省略这两个限制而仍沿用此论证。

**再读显式上界。** 论文式 (18) 的 $F_i$ 见 [`majorant`](Lean/ReviewUniform.lean#L23-L30)。当 $t\gt 0$ 时对 $0\le j\le\lceil t\rceil$ 的整数取 $B(i-1,\max(1,j))$ 的有限最大值。当 $t\le0$ 时直接取零。已证明 $0\le\beta_i(t)\le F_i(t)$，因此在非正半轴两者都为零。一般正阈值上没有断言两者相等。

[`witnessAt`](Lean/ReviewDerivation.lean#L34-L49) 明确写出了两段分别使用的向量。若 $\lambda_i(R)\le t\le0$，取 $R$ 的任意列即可达到所需上界。若 $\lambda_i(R)=0$，半正定秩一更新又不能降低原特征值，所以每一列都实现零这个最小值。对于严格为负的输入，这个论证只给出相应上界。

## 三、从局部惯性到全局谱界

论文用 $\nu(G)$ 表示实对称矩阵 $G$ 的严格负特征值总数，按重数计。[`negativeCount`](Lean/ReviewInertia.lean#L20) 直接过滤特征多项式的实根多重集。零根不计入，空主子矩阵也允许出现。

原库用 [`NegLe G k`](../Lean/HoffmanDefs.lean#L36-L42) 表达一个线性映射判据。

$$
\forall V:\mathbb R^{k+1}\longrightarrow\mathbb R^X\ \text{linear},
\quad\exists u\ne0,\quad (Vu)^{\mathsf T}G(Vu)\ge0.
$$

[`inertia_iff`](Lean/ReviewInertia.lean#L102-L117) 证明这个条件当且仅当 $\nu(G)\le k$。在实正交特征基中，若严格负坐标至多 $k$ 个，把 $V$ 复合到这些坐标上的投影，核中必有非零系数向量。若至少有 $k+1$ 个严格负坐标，就把系数空间嵌到负特征子空间中，得到矛盾。这里非零的是 **$u$**。拉回矩阵时可以重复坐标，因而 $V$ 可能有核，额外强求 $Vu\ne0$ 会改变命题。

[`principal_iff`](Lean/ReviewLocal.lean#L49-L55) 证明只检验普通主子矩阵已经足够。接下来读 [`localInertia`](Lean/ReviewLocal.lean#L67-L81)。先固定 $k$、类型数 $d$ 和实数有限集 $A$，再取得 $N,D,c$。矩阵的所有元素都在 $A$ 中。每一对类型允许两个相差一的非对角值。对角元只需属于 $A$。这个条件允许类型映射和偏移量随矩阵变化。

若所有阶数不超过 $N$ 的主子矩阵的负惯性指标至多为 $k$，则

$$
G=P-\sum_{j=1}^k v_jv_j^{\mathsf T}+E,
\quad P\succeq0,\quad E=E^{\mathsf T},\quad
|\lbrace y:E_{xy}\ne0\rbrace|\le D,\quad\sum_y|E_{xy}|\le c.
$$

[`sparseSplit_iff`](Lean/ReviewLocal.lean#L32) 把原分解换成 Mathlib 的半正定性。由误差的对称性和行绝对值和界可得 $|z^{\mathsf T}Ez|\le c\lVert z\rVert^2$。在所有 $v_j$ 的公共正交补上，矩阵 $G+cI$ 的二次型非负，所以 $\nu(G+cI)\le k$。代码同时保留了行支撑大小的界。

若还要复核这一分解的构造，读 [`finiteAlphabet`](../examples/Decomposition.lean#L90) 和 [`onGrid`](../examples/Decomposition.lean#L161)。基步把大型齐次类替换成代表标号，拟合半正定矩阵，再估计每一行的差异项。归纳步使用标量 Schur 补，每次消去一个负方向。有限字母表通过细化类型保持有限。网格情形的实际常数由 [`gridInertia`](Lean/ReviewLocal.lean#L85) 给出。

## 四、怎样读七处递推

下面的等式都以任意参数为量词。原始程序和证明仍保留，建议先读右栏公式，再回到对应的归纳证明。

| 原递推 | 复核写法与 Lean 等式 |
| --- | --- |
| `Eff.width` | [有限和与前缀乘积](Lean/ReviewConstants.lean#L25-L51)，第零项为空积 |
| `Eff.scale` | [从 1 开始迭代增长函数](Lean/ReviewConstants.lean#L66-L73) |
| `Eff.levels` | [沿同一路径求和与取最大值](Lean/ReviewConstants.lean#L110-L134) |
| `Alg.record` | [逐轮更新活动列表、记录和读取计数](Lean/ReviewSelector.lean#L24-L60)，循环不变量允许任意已有前缀 |
| `Alg.chooseRow` | [对候选行右折叠](Lean/ReviewSelector.lean#L73-L89)，同分时保留先出现的行 |
| `Alg.rounds` | [对活动列和累计成本做有限次迭代](Lean/ReviewSelector.lean#L104-L118) |
| `SelectorAux.rounds` | [反复保留整个多数类](Lean/ReviewChoices.lean#L24-L42)，用于定性存在性证明 |

例如，令 $M_j=(2M)^{2^j}/2$，则 $M_0=M$ 且 $M_{j+1}=2M_j^2$。将见证宽度写成

$$
w(b,M)=\sum_{r=0}^{b}\prod_{j=0}^{r-1}(b+1-j)M_j.
$$

$w(2,1)=1+3+12=16$。取出首个因子，就能读出原递推。[`doubledBudget`](Lean/ReviewConstants.lean#L29) 保证自然数除二是精确的。另一处容易忽略的细节是 `levels` 有 $k+1$ 个位置，包含起点。当 $k=0$ 时也使用基步常数。

应当把这些式子用于符号推理。完整整数界增长极快，选择符号时无需计算它。有限次迭代和列表折叠仍有计算成本。仓库中的定义统计衡量阅读陈述时需要追溯的范围，不能用作性能指标。

## 五、同一组符号与各指标的最优符号

[`oneChoice`](Lean/ReviewUniform.lean#L104) 可以先看量词。若要核对全部输出、参数和成本，请看 [`allIndices`](Lean/ReviewUniform.lean#L80-L89)。一次运行只依赖矩阵，所有 $i$ 和 $t$ 都在输出确定之后量化。

1. 按顺序取活动列表的首行，扫描其余位置。保留多数一侧的指定前缀，记录本轮首行。平局偏好正号。
2. 取记录较多的一组作为初始列。每一轮在所有行中找少数一侧计数最大的行，同分取最小下标。保留对应多数类的规定长度。
3. 在最终保留列上逐行投票。原程序最多读取 $12n(1+\lfloor\log_2n\rfloor)$ 次矩阵元，重复访问重复计费。这个界不含 JSON 校验、列表操作和实际运行时间。

为什么它足够？令 $k=i-1$，把输入条件写为 $\nu(TI-R)\le k$。它排除了三角障碍构型，保证足够多的列能留下来。压缩论证由这些列得到

$$
G_s=\tfrac12\big((T+1)I-(D_s R D_s+J)\big)
$$

的小阶惯性检验。矩阵 $G_s$ 的非对角值为 $-1$ 或 $0$。应用一类型网格结论，得到大阶情况下的 $T+1+2c$，再与小阶估计取较大者。[`fromDecomposition`](Lean/ReviewDerivation.lean#L53-L66) 从稀疏分解接回原始程序证明。

当 $i,T$ 预先固定时，[`fixedExact`](Lean/ReviewChoices.lean#L88-L96) 给出另一套线性查询规则，系数依赖这两个参数。对于 $n\ge2$，[`missesSomeRank`](Lean/ReviewChoices.lean#L115) 证明每个符号向量都会在至少一个指标上严格劣于该指标的最小值。

## 六、用五环核对数值和量词

取 $R=J_5-2A(C_5)$，按环上顺序编号 $0,1,2,3,4$。输入满足 $\lambda_3(R)=1$。

| 对象 | 精确结果 |
| --- | --- |
| 最优向量 | $(1,-1,1,-1,1)$ |
| 最小值 | $\rho$ 为 $x^3-8x^2+8=0$ 在 $(1,2)$ 内唯一的根 |
| 有理隔离区间 | $1.074803154045\lt\rho\lt 1.074803154055$ |
| 选择规则 | 读取 15 次，输出 $(1,1,1,1,-1)$，结果为 2 |

[`optimum_vs_rule`](Lean/ReviewCycle.lean#L29-L44) 把精确最优值和实际程序输出放在一起。[`lowerAtOne`](Lean/ReviewCycle.lean#L49-L59) 说明任何符合原猜想要求的函数都满足 $f_3(1)\ge\rho$。五环例子没有确定全阶的 $\beta_3(1)$。论文附录 C 的独立有限枚举不属于本 Lean 附件。

## 七、独立复核

预装 Git、Python 3.10 或以上版本和带 Lake 的 Lean 4.33.1。在仓库根目录执行

~~~sh
python3 -B Hoffman_Lean4/scripts/reproduce.py --files-only
python3 -B Hoffman_Lean4/scripts/reproduce.py --offline --fresh
~~~

第一条检查原附件、分层清单和依赖包。第二条恢复锁定源码，编译全项目，核对类型、公理与阅读索引，独立重编译原附件并比对证明体，运行示例，最后重放整个内核导入范围。已构建的目录会复用可用构建结果。需要从零编译时，使用新解压的目录。

如需单独复核选择器，在完成构建后运行

~~~sh
python3 -B Hoffman_Lean4/tests/selector.py --through-five
~~~

这项检查穷举一至五阶全部 33,866 个对称符号矩阵，另测 50 个更大的矩阵。它逐一比对原 Lean 程序、有限迭代版和独立 Python 实现的输出次序与精确查询次数。任意阶结论由 [`run_eq`](Lean/ReviewSelector.lean#L139-L142) 等定理保证。

不安装 Lean 时，可以下载 [Reader.html](Reader.html) 在本地浏览器中打开，按论文编号、中文关键词或 Lean 名称检索。展开“对照”可在同一页查阅原定义、有限写法和等式证明。阅读页提供 16 组定义对照和 7 组定理对照。选择“模块”还能逐行查看未单独列为公开定理的辅助证明。浏览器只负责阅读，内核验证以 [复现指南](../REPRODUCE.md) 和 [实际验证记录](../verification/README.md) 为准。
