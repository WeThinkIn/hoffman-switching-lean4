# How the proof fits together

[Paper correspondence](FormalizationMapping.md) · [Full source index](../THEOREM_INDEX.md) · [中文导读](REVIEW_GUIDE.zh-CN.md)

Write $i=k+1$, $W_s=D_sRD_s+J$, $U_s=R+ss^{\mathsf T}$ and let $\nu$ count strictly negative eigenvalues. The following route starts with the local theorem and ends at the asserted minimum. [ReviewDerivation.lean](Lean/ReviewDerivation.lean) is a short Lean version of the composition.

## 1. Replace spectral comparisons by tests of quadratic forms

For real symmetric $G$, the original [`NegLe` predicate](../Lean/HoffmanDefs.lean#L34-L42) says that every linear map from a coefficient space of dimension $k+1$ admits a nonzero coefficient vector with nonnegative energy. [`inertia_iff`](Lean/ReviewInertia.lean#L102-L117) identifies this with $\nu(G)\le k$ by projecting onto negative eigenspaces. In particular, [`sublevel_iff_inertia`](Lean/ReviewLocal.lean#L105-L113) gives

$$
\lambda_{k+1}(R)\le T \quad\Longleftrightarrow\quad \nu(TI-R)\le k.
$$

A test may repeat a coordinate. Summing coefficients along each fibre factors its quadratic form through the ordinary principal submatrix on the image. The nonzero coefficient vector remains in the domain of the original test. This is why a kernel in the summation map is harmless. [`principal_iff`](Lean/ReviewLocal.lean#L49-L55) allows either presentation.

## 2. Turn small tests into a decomposition

Each off-diagonal entry has one of two allowed values, separated by one, determined by the types of its row and column. Entries actually present belong to a fixed finite real alphabet, including the diagonal. The number of types and the alphabet are fixed before the order.

**Base case.** Local PSD tests provide a global PSD fit whose discrepancies have bounded row support and row mass. Here are the key dependencies, in reading order.

| Step | Role in the construction |
| --- | --- |
| [`Hoffman.ramsey`](../Lean/HoffmanRamsey.lean#L85-L92), [`Hoffman.cloud`](../Lean/HoffmanCloud.lean#L272-L289) | Find homogeneous subsets. A large homogeneous subset has a consistent representative value for each row with few exceptions |
| [`Hoffman.rounding`](../Lean/HoffmanRound.lean#L162-L189), [`Hoffman.Eff.stability`](../Lean/HoffmanEStability.lean#L55-L68) | Transfer small PSD tests to representatives by averaging. In the grid case integer witnesses give a numerical gap |
| [`Hoffman.anchors`](../Lean/HoffmanAnchor.lean#L239-L280) | Keep a bounded list of anchors with controlled differences to representatives |
| [`Hoffman.frame`](../Lean/HoffmanFrame.lean#L187-L211), [`Hoffman.project`](../Lean/HoffmanProject.lean#L309-L339) | Separate orthogonal unit differences and project the remaining coordinates. Recover all representative columns, including when the anchor form is singular |
| [`Hoffman.profiles`](../Lean/HoffmanProfiles.lean#L152-L178) | A row with too many discrepancies would contain a homogeneous subset sharing the relevant profile. Its representative contradicts the discrepancy |
| [`Hoffman.Eff.base`](../Lean/HoffmanEBase.lean#L19-L33) | Supply explicit test and error budgets for the grid case |

**Descent.** If the small tests are all PSD, use the base case and pad with zero vectors. Otherwise choose a vector $v$ of negative energy $\delta$ on a failed test. With $w$ its pairing against the ambient rows, form

$$
G'=G-\delta^{-1}ww^{\mathsf T}.
$$

Completing the square on the failed test joined to another small test spends one negative direction. The two images may overlap. Refine each type by the entries against the failed test. The resulting correction is fixed for each pair of refined types, so the gap of one survives. Finally $G=G'-uu^{\mathsf T}$ with $u=\sqrt{-1/\delta}\thinspace w$. This step preserves the error matrix.

See [`Hoffman.descent`](../Lean/HoffmanDescent.lean#L268-L279) for the qualitative shift, [`Hoffman.Eff.inductionStep`](../Lean/HoffmanEDescent.lean#L8-L48) for the quantitative shift, and [`Decomposition.finiteAlphabet`](../examples/Decomposition.lean#L90-L125) and [`Decomposition.onGrid`](../examples/Decomposition.lean#L161-L200) for the actual decomposition. [`localInertia`](Lean/ReviewLocal.lean#L67-L81) and [`gridInertia`](Lean/ReviewLocal.lean#L85-L101) present the result in terms of negative characteristic roots.

**Use the error estimate.** If $G=P-\sum_j v_jv_j^{\mathsf T}+E$, then $P$ is PSD and symmetry with the absolute row-sum bound gives $|z^{\mathsf T}Ez|\le c\lVert z\rVert^2$. The form of $G+cI$ is nonnegative on the common orthogonal complement of the $v_j$. [`shift_from_split`](Lean/ReviewLocal.lean#L58-L63) gives $\nu(G+cI)\le k$. [`localFromSplit`](Lean/ReviewDerivation.lean#L20-L23) supplies the specific hypothesis needed by the program theorem.

## 3. Understand the constants without unfolding a recursion tree

The grid version uses common denominator $p$ and a bound $M$ on $p$ and all absolute numerators. The [original natural-number functions](../Lean/HoffmanNatBound.lean) can be read in [three steps](Lean/ReviewConstants.lean).

1. A negative test of order at most $b$ has a bounded integer witness by [`Hoffman.Eff.witness`](../Lean/HoffmanEWitness.lean#L199-L228). Write $M_j=(2M)^{2^j}/2$. Then $M_0=M$ and $M_{j+1}=2M_j^2$. The width is the sum of prefix products $\sum_{r=0}^b\prod_{j\lt r}(b+1-j)M_j$. The $r=0$ term is one. See [`Constants.width_eq`](Lean/ReviewConstants.lean#L38-L51).
2. Iterate one growth map from $1$. Take maxima over $d+1$ successive intervals for the test order and discrepancy cost. See [`Constants.scale_eq`](Lean/ReviewConstants.lean#L68-L73), [`Constants.tests_eq`](Lean/ReviewConstants.lean#L88-L90) and [`Constants.shift_eq`](Lean/ReviewConstants.lean#L92-L94).
3. Set $(d_0,M_0)=(d,M)$ for a **new** path of type and grid budgets. Move to the next pair using the present test order for both coordinates. The order budget is the sum of the test orders at positions $0,\ldots,k$, and the shift is the maximum at those same positions. See [`Constants.nextPair_eq`](Lean/ReviewConstants.lean#L103-L106) and [`Constants.levels_eq`](Lean/ReviewConstants.lean#L124-L133).

The selector never needs these integers at runtime. The comparison [`Constants.bound_eq`](Lean/ReviewConstants.lean#L141-L142) is an exact equality on all natural numbers.

## 4. Choose the signs and transfer the tests

For a positive integer $T$, put $A=TI-R$ and $G_s=((T+1)I-W_s)/2$. Now $G_s$ has one type, off-diagonal entries in $\lbrace -1,0\rbrace$, and grid budget $(M,p)=(T+1,2)$. The grid theorem fixes $(N,c)$ without knowing $s$ or $n$.

**Select.** The [program](../Lean/HoffmanProgram.lean) records heads of successively smaller lists, takes the larger record class and repeatedly restricts to a majority in a row of maximum minority count. The final votes give $s$. Positive wins a sign tie. A row tie goes to the first row in the ordering. [ReviewSelector.lean](Lean/ReviewSelector.lean) expresses the loops as finite iterates and a right fold. [`Selector.run_eq`](Lean/ReviewSelector.lean#L139-L142) equates the entire output, including repeated reads. [`Hoffman.Alg.reads`](../Lean/HoffmanCost.lean#L85-L104) proves the query bound.

**Retain.** Once the order is large enough, a final row with too many minority entries would produce $i$ rows and balanced pairs of sets. Each earlier chosen row is constant on every later pair. Pairing with signed differences of their indicators gives a triangular matrix with large diagonal. This would force too many negative directions for $A$. Follow [`Hoffman.obstruction`](../Lean/HoffmanObstruction.lean#L295-L302), [`Hoffman.Eff.patternBound`](../Lean/HoffmanETests.lean#L12-L26) and [`Hoffman.Eff.retained`](../Lean/HoffmanERetention.lean#L124-L142).

**Extend.** Fix a test supported on $S$ with $|S|\le N$. Discard the test coordinates and every column disagreeing with a prescribed sign on a row of $S$. If each row has at most $m$ disagreements, $TN+1+N(m+1)$ available columns leave a set $U$ of size at least $TN+1$. For $w$ supported on $S$, write $z=D_sw$, $\alpha=s^{\mathsf T}z$ and $z'=z+\alpha\mathbf1_U/|U|$. The constant rectangular block and Cauchy–Schwarz give $q_A(z')\le 2q_{G_s}(w)$. This is the transfer behind [`Hoffman.compress`](../Lean/HoffmanCompress.lean#L239-L268) and [`Hoffman.Eff.columnBound`](../Lean/HoffmanETests.lean#L30-L54).

**Return to the spectrum.** The shift yields $2(G_s+cI)=(T+1+2c)I-W_s$. For orders below the cutoff, the absolute row sum bounds the spectrum by $2n$. [`Hoffman.Eff.programStep`](../Lean/HoffmanEProgram.lean#L20-L41) takes the larger bound. [`effectiveFromSplit`](Lean/ReviewDerivation.lean#L28-L30) supplies its five inputs. [`allIndices`](Lean/ReviewUniform.lean#L80-L89) makes the order of selection and quantification visible.

## 5. Pass to the minimum

Conjugation identifies the candidate sets by [`sameValues`](Lean/ReviewStatement.lean#L65-L104). Finiteness and nonemptiness give the two least elements in [`commonMinimum`](Lean/ReviewStatement.lean#L107-L112).

For $t\gt 0$, take $T=\lceil t\rceil$ and include its bound in the finite maximum in [`majorant`](Lean/ReviewUniform.lean#L21-L30). For $t\le0$, choose a column $v=Re_j$ and define $Lz=z+(v^{\mathsf T}z)e_j$. Then

$$
q_R(Lz)=q_{R+vv^{\mathsf T}}(z)+(1+R_{jj})(v^{\mathsf T}z)^2.
$$

The last term is nonnegative for either sign of $R_{jj}$. Compose the test with $L$ even if $L$ is singular. [`Hoffman.zeroColumn`](../Lean/HoffmanZero.lean#L56-L68) proves the required bound. At a zero eigenvalue every column is optimal by [`columnAtZero`](Lean/ReviewThreshold.lean#L59-L64).

[`witnessAt`](Lean/ReviewDerivation.lean#L34-L49) records these two choices and [`fromDecomposition`](Lean/ReviewDerivation.lean#L53-L66) gives the explicit conclusion. For the intrinsic route, [`beta_isLUB`](Lean/ReviewEnvelope.lean#L32-L40) uses the uniform bound to justify the supremum and [`beta_least`](Lean/ReviewEnvelope.lean#L52-L63) proves minimality among nonnegative, nondecreasing answers. [`hoffman`](Lean/ReviewStatement.lean#L136-L146) uses that function. The [first downstream example](../tests/Contracts.lean#L16-L28) requires the entire root-based type.
