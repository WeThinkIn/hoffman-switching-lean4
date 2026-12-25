# Reading the formal proof

[中文导读](Review/REVIEW_GUIDE.zh-CN.md) · [Theorem index](THEOREM_INDEX.md) · [Paper correspondence](Review/FormalizationMapping.md) · [Offline reader](Review/Reader.html)

## 1. Begin with the quantifiers

The mathematical question is about the dependence of a bound on a single eigenvalue. Fix $i\ge1$. An admissible function must work for **all** orders $n\ge i$, all symmetric sign matrices of that order, and both possible diagonal entries at each position. Eigenvalues decrease and are counted with multiplicity.

Read [`ReviewStatement.lean`](Review/Lean/ReviewStatement.lean#L20-L41) from the three definitions to [`hoffman`](Review/Lean/ReviewStatement.lean#L136-L146).

| Symbol | Reading interface | Meaning |
| --- | --- | --- |
| $\lambda_i(A)=x$ | `atRank i A x` | Looking up position $i-1$ in the descending list of real characteristic roots succeeds with value $x$ |
| $S_D$ | `diagonalValues i R` | The set of eigenvalues obtained from actual diagonal sign matrices $D$ |
| $S_s$ | `updateValues i R` | The corresponding set obtained from all real sign vectors $s$ |
| $b_i(R)=m$ | `IsLeast (diagonalValues i R) m` | Membership gives an attaining switch. The other field compares it with every candidate |
| $\nu(G)$ | [`negativeCount G`](Review/Lean/ReviewInertia.lean#L20-L27) | Number of strictly negative characteristic roots, with multiplicities, used here for real symmetric $G$ |
| $P\succeq0$ | `P.PosSemidef` | Mathlib packages symmetry and the nonnegative quadratic form |

If $s$ is the diagonal of $D$, then $D^2=I$ and $D J_n D=ss^{\mathsf T}$. Conjugation by $D$ carries $DRD+J_n$ to $R+ss^{\mathsf T}$. [`sameValues`](Review/Lean/ReviewStatement.lean#L65-L104) identifies the entire candidate sets. The original [`minimum`](Lean/HoffmanSwitch.lean#L62) obtains a least member of a finite nonempty range. [`commonMinimum`](Review/Lean/ReviewStatement.lean#L107) transfers it to both representations.

The original `eig` is a total function, which is convenient when defining global predicates. Its default branches disappear for real symmetric matrices in the valid index range. Check [`ordered`](HoffmanRoots.lean#L21) and [`atRank_iff`](Review/Lean/ReviewStatement.lean#L39). The root formulation cannot pass a failed lookup. In [`pointwise_iff`](Review/Lean/ReviewStatement.lean#L115-L132) the function is fixed *before* the equivalence, so the translation also works for discontinuous and nonmonotone candidates.

## 2. Two routes to the bound

**The intrinsic envelope.** Write

$$
\beta_i(t)=\sup\bigl(\lbrace 0\rbrace\cup
\lbrace b_i(R): n\ge i,\ R=R^{\mathsf T},\ R_{ab}\in\lbrace -1,1\rbrace,\ \lambda_i(R)\le t\rbrace\bigr).
$$

The added zero handles an empty sublevel set. The qualitative [`Hoffman.refinement`](Lean/HoffmanMain.lean#L44) gives a uniform upper bound for this set. Thus [`beta_isLUB`](Review/Lean/ReviewEnvelope.lean#L32) supplies the missing boundedness and least-upper-bound property over the reals. Nested sublevel sets imply monotonicity. For any nonnegative, nondecreasing pointwise answer $g$, every member of the set is at most $g(t)$. The resulting [`beta_least`](Review/Lean/ReviewEnvelope.lean#L52-L63) compares functions in pointwise order.

**The explicit envelope.** For $t\gt 0$ the paper takes a finite maximum over $0\le j\le\lceil t\rceil$ of $B(i-1,\max(1,j))$. On $t\le0$ it takes zero. See [`majorant`](Review/Lean/ReviewUniform.lean#L23) and its equality with the original function. The two envelopes satisfy $0\le\beta_i(t)\le F_i(t)$. Their equality on the nonpositive half-line follows by squeezing. No assertion of equality on the positive half-line is made.

[`witnessAt`](Review/Lean/ReviewDerivation.lean#L34-L49) identifies the vector used on each branch. At $t\le0$, any column of $R$ works. If $\lambda_i(R)=0$, every column is a minimizer. At positive thresholds the selection rule suffices. The order-four [`ZeroExample.four`](examples/ZeroExample.lean#L106) has $\lambda_1(R)=b_1(R)=0$, while the selected word gives 4. This explains the two branches.

## 3. How a local test becomes a global estimate

For a real symmetric $G$, the core writes `NegLe G k` for the following condition on linear maps.

$$
\forall V:\mathbb R^{k+1}\longrightarrow\mathbb R^X,\quad
\exists u\ne0,\quad (Vu)^{\mathsf T}G(Vu)\ge0.
$$

The nonzero vector is $u$. When a test repeats a coordinate, the map $V$ can have a kernel. Requiring $Vu\ne0$ would change the statement. [`inertia_iff`](Review/Lean/ReviewInertia.lean#L102-L117) proves the equivalence with $\nu(G)\le k$ on an arbitrary finite set, including the empty set.

1. Diagonalize the quadratic form in a real orthonormal eigenbasis.
2. If there are at most $k$ negative coordinates, project the image of $V$ onto them. The composition has a nonzero kernel vector.
3. If there are at least $k+1$ negative coordinates, embed the coefficient space into the negative eigenspace. This contradicts the test.

[`principal_iff`](Review/Lean/ReviewLocal.lean#L49) reduces tests with repetitions to ordinary principal submatrices. [`localInertia`](Review/Lean/ReviewLocal.lean#L67-L81) fixes $k,d$ and the finite real alphabet before the ambient set. Each pair of vertex types permits two off-diagonal choices one unit apart. Only the entries that actually occur must be in the alphabet. The diagonal belongs to the alphabet and has no unit-gap constraint.

The conclusion has the form

$$
G=P-\sum_{j=1}^{k}v_jv_j^{\mathsf T}+E,\qquad
P\succeq0,\quad E=E^{\mathsf T},\quad
|\lbrace y:E_{xy}\ne0\rbrace|\le D,\quad \sum_y |E_{xy}|\le c.
$$

The row sum gives $|z^{\mathsf T}Ez|\le c\lVert z\rVert^2$ by symmetry. On the orthogonal complement of the $v_j$, the shifted matrix $G+cI$ is PSD. This proves $\nu(G+cI)\le k$. The separate support estimate is retained in the statement. [`gridInertia`](Review/Lean/ReviewLocal.lean#L85-L101) uses explicit constants when all entries have a common denominator and bounded numerators.

To follow the construction itself, start at [`finiteAlphabet`](examples/Decomposition.lean#L90). The base case fits large homogeneous classes by a PSD matrix and bounds discrepancies. The step removes a negative direction by a scalar Schur complement. The type includes entries against the test coordinates. This keeps the new alphabet and number of types finite. See [the module map](Review/ProofSummary.md) for the base lemmas and the grid version.

## 4. Use the signs only once

In the offline reader, expand **Compare** below the Lean code to bring the original statement or formula into view. For each of the seven recursions it also displays the theorem proving the change of notation.

The short statement [`oneChoice`](Review/Lean/ReviewUniform.lean#L104) exhibits the order of quantifiers. For the precise rule, input encoding, length and charge use [`allIndices`](Review/Lean/ReviewUniform.lean#L80-L89). Its proof rewrites just three equalities, on the real word, the counted run and the integer ceiling. The earlier selector in [`HoffmanSelector`](Lean/HoffmanSelector.lean) uses mathematical choice and retains the entire majority set. The executable [list selector](Review/Lean/ReviewSelector.lean) keeps a prescribed number of entries in order.

1. Scan the first row of the active list against its tail. Record the row on the majority side and keep a truncated majority. Positive wins a tie.
2. Use the larger recorded class as the seed. At each cut, maximize the size of the minority, choosing the first maximizing row. Keep the prescribed half of its majority.
3. Vote on the final list for each input row. The rule uses neither $i$ nor $T$. The cost counts indexed entry queries, including repeated ones.

For $k=i-1$, the input hypothesis is equivalent to $\nu(TI-R)\le k$. It rules out a triangular obstruction. Enough nearly constant columns then survive to extend small tests for the switched matrix. The grid result and rescaling give the large-order branch $T+1+2c$. A separate estimate treats small orders. The [short derivation](Review/Lean/ReviewDerivation.lean) obtains the local hypothesis from the sparse decomposition and applies the original program proof. [`fixedExact`](Review/Lean/ReviewChoices.lean#L88) gives the distinct rule for a fixed index and ceiling.

## 5. Check an exact example

On $R=J_5-2A(C_5)$ one has $\lambda_3(R)=1$. The alternating word $(1,-1,1,-1,1)$ attains

$$
b_3(R)=\rho,\qquad \rho^3-8\rho^2+8=0,\qquad
1.074803154045\lt\rho\lt 1.074803154055.
$$

The program returns $(1,1,1,1,-1)$ in 15 reads and gives 2. See [the complete comparison](Review/Lean/ReviewCycle.lean#L29-L44) and [the exact Python calculation](cycle.py). Therefore $f_3(1)\ge\rho$ even without regularity assumptions. The value of $\beta_3(1)$ over all orders is not determined by this example.

For a proposed threshold in the remaining spectral gap, [`gapTest`](Review/Lean/ReviewThreshold.lean#L22) requires a solution of $(tI-R)y=s$ with $s^{\mathsf T}y\le1$. The statement covers singular systems. The [threshold check](threshold.py) uses rational arithmetic. The [reproduction guide](REPRODUCE.md) gives exact commands and separates tests from kernel verification.
