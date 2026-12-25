# Hoffman's switching problem for symmetric sign matrices

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25594660.svg)](https://doi.org/10.5281/zenodo.25594660)
[![License Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-395167)](LICENSE)
[![Lean 4.33.1](https://img.shields.io/badge/Lean-4.33.1-224765)](lean-toolchain)
[![Mathlib v4.33.1](https://img.shields.io/badge/Mathlib-v4.33.1-11695b)](lake-manifest.json)

**ZhiPeng Liu and Jue Ding** · [Zenodo preprint, 24 December 2026](https://zenodo.org/records/25594660) · [中文导读](Hoffman_Lean4/Review/REVIEW_GUIDE.zh-CN.md) · [Reproduce](Hoffman_Lean4/REPRODUCE.md)

[Download the bilingual reader](https://github.com/WeThinkIn/hoffman-switching-lean4/releases/download/local-lean4331-reproduction-20261225/hoffman-switching-lean4-Reader.html) · [Source ZIP](https://github.com/WeThinkIn/hoffman-switching-lean4/releases/download/local-lean4331-reproduction-20261225/hoffman-switching-lean4.zip) · [Verification report](https://github.com/WeThinkIn/hoffman-switching-lean4/releases/download/local-lean4331-reproduction-20261225/hoffman-switching-lean4-verification.json) · [Release and checksums](https://github.com/WeThinkIn/hoffman-switching-lean4/releases/tag/local-lean4331-reproduction-20261225)

This repository contains the Lean 4 proof of Hoffman's switching inequality for **every positive index**, including arbitrary signs on the diagonal. It preserves all 70 Lean files of the original supplement and adds a reading edition. Each change of mathematical language is supported by a Lean proof. The paper is available at [Zenodo 25594660](https://zenodo.org/records/25594660).

**Start with the statement.** Compare the [11-line statement and proof](Hoffman_Lean4/Review/Lean/ReviewStatement.lean#L136-L146) with the [original formulation using only characteristic roots and matrices](Hoffman_Lean4/HoffmanRoots.lean#L38-L96). The [first downstream check](Hoffman_Lean4/tests/Contracts.lean) uses the concise theorem directly at the original type.

| 入口 | 阅读建议 |
| --- | --- |
| [中文数学导读](Hoffman_Lean4/Review/REVIEW_GUIDE.zh-CN.md) · [English reading guide](Hoffman_Lean4/READING_GUIDE.md) | 从题面的量词、两个最小值和五环例子入手 |
| [Lean 原始证明](Hoffman_Lean4/Lean/) · [原始应用](Hoffman_Lean4/examples/) | 逐项复核投稿附件的证明、程序与算例 |
| [复核层](Hoffman_Lean4/Review/) · [论文对应表](Hoffman_Lean4/Review/FormalizationMapping.md) | 查看原定理与新表述间的等式和等价证明 |
| [150 个定理入口](Hoffman_Lean4/THEOREM_INDEX.md) · [204 项定义](Hoffman_Lean4/Review/DEFINITION_INDEX.md) | 按论文编号、中英文主题、Lean 名称和源码行号查找 |
| [离线阅读页](Hoffman_Lean4/Review/Reader.html) · [复现与验证](Hoffman_Lean4/verification/README.md) | 下载 HTML 后用浏览器打开，或从工程根目录运行内核验证 |

## Main mathematical result

Let $R=R^{\mathsf T}\in\lbrace -1,1\rbrace^{n\times n}$, and let $\lambda_i$ denote the eigenvalue at position $i$ in nonincreasing order, counted with multiplicity. Write $J_n$ for the all-ones matrix. For every $i\ge1$ there is a nondecreasing $F_i:\mathbb R\to\mathbb R$ vanishing on $(-\infty,0]$ such that for every $n\ge i$ and every $t\in\mathbb R$,

$$
\lambda_i(R)\le t\quad\Longrightarrow\quad
b_i(R):=\min_D\lambda_i(DRD+J_n)
=\min_{s\in\lbrace -1,1\rbrace^n}\lambda_i(R+ss^{\mathsf T})
\le F_i(t).
$$

Here $D$ ranges over all diagonal sign matrices. Both minima are attained. Taking $t=\lambda_i(R)$ answers Hoffman's question in *Spectral functions of graphs*, ICM Vancouver 1974, vol. 2 (1975), p. 462, item (6). The [fixed-function equivalence](Hoffman_Lean4/Review/Lean/ReviewStatement.lean#L115-L132) assumes no regularity of the proposed answer.

The proof also yields the following results.

- **One choice before all indices.** A deterministic rule reads at most $12n(1+\lfloor\log_2 n\rfloor)$ indexed entries. Its single output satisfies simultaneous upper bounds for every index and threshold. Different indices can require different minimizers.
- **Local inertia.** For a fixed finite real alphabet with two off-diagonal choices a unit apart for each pair of types, bounded negative inertia on small principal submatrices yields a PSD part, at most $k$ negative rank-one terms and a symmetric error with two uniform row bounds.
- **A concrete obstruction.** On $J_5-2A(C_5)$ the optimum at index three is the unique root of $x^3-8x^2+8$ in $(1,2)$. The selector makes 15 queries and attains 2. This example forces a lower bound on every candidate $f_3(1)$.

### Principal declarations

| Result | Original | Reading edition |
| --- | --- | --- |
| Attained minima and a uniform sublevel bound | [`HoffmanRoots.byRoots`](Hoffman_Lean4/HoffmanRoots.lean#L38) | [`HoffmanReview.hoffman`](Hoffman_Lean4/Review/Lean/ReviewStatement.lean#L136) |
| Explicit function from the sparse decomposition | [`Hoffman.Eff.hoffman`](Hoffman_Lean4/Lean/HoffmanEResult.lean#L16) | [`fromDecomposition`](Hoffman_Lean4/Review/Lean/ReviewDerivation.lean#L53) |
| Simultaneous selection with the exact read bound | [`HoffmanExamples.allIndices`](Hoffman_Lean4/examples/UseTheorems.lean#L93) | [`allIndices`](Hoffman_Lean4/Review/Lean/ReviewUniform.lean#L80) |
| Principal tests and sparse decomposition | [`Decomposition.finiteAlphabet`](Hoffman_Lean4/examples/Decomposition.lean#L90) | [`localInertia`](Hoffman_Lean4/Review/Lean/ReviewLocal.lean#L67) |
| Quantitative grid case | [`Decomposition.onGrid`](Hoffman_Lean4/examples/Decomposition.lean#L161) | [`gridInertia`](Hoffman_Lean4/Review/Lean/ReviewLocal.lean#L85) |
| Five-cycle optimum and returned signs | [`Hoffman.Five.tight`](Hoffman_Lean4/Lean/HoffmanFiveResult.lean#L25) | [`optimum_vs_rule`](Hoffman_Lean4/Review/Lean/ReviewCycle.lean#L29) |

### What changed for readers

Seven original recursive definitions now have [proved finite formulas or loop descriptions](Hoffman_Lean4/Review/DEFINITION_INDEX.md). For the full simultaneous guarantee, the transitive set of project definitions in the statement falls from **55 to 49**. For the fixed-parameter rule it falls from **58 to 47**. Both retain the exact bounds and query counts. The original [definition-free statement](Hoffman_Lean4/HoffmanRoots.lean#L38) remains available. These [counts](Hoffman_Lean4/Review/scripts/DEFINITION_METRIC.md) measure which definitions must be followed when reading a statement. They give no estimate of runtime or proof length. See the [side-by-side comparisons](Hoffman_Lean4/Review/verification/README.md) and [proof outline](Hoffman_Lean4/Review/ProofSummary.md).

## Reproduce from the repository root

Install Git, Python 3.10+ and [Lean 4.33.1 with Lake](https://lean-lang.org/install/). For an offline run install the toolchain beforehand. The nine external source snapshots are included. No model, private data or Python packages are required.

Clone the [verified release](https://github.com/WeThinkIn/hoffman-switching-lean4/releases/tag/local-lean4331-reproduction-20261225) or unpack the source ZIP. To clone it, run

~~~sh
git clone --branch local-lean4331-reproduction-20261225 https://github.com/WeThinkIn/hoffman-switching-lean4.git
cd hoffman-switching-lean4
~~~

From that directory, check the files and then the complete proof. Both commands work without a network connection.

~~~sh
python3 -B Hoffman_Lean4/scripts/reproduce.py --files-only
python3 -B Hoffman_Lean4/scripts/reproduce.py --offline --fresh
~~~

For a standard networked Lake checkout, `lake build` builds the same roots. See the [reproduction guide](Hoffman_Lean4/REPRODUCE.md) for caches, resource use, commands to check individual statements and instructions for running the selector.

**Verification scope.** The [reports](Hoffman_Lean4/verification/README.md) cover the original 55-module library, nine mathematical applications, their joint import and 13 additional review modules. They include 60 original signature checks, 150 theorem axiom reports, an independent rebuild of the archived supplement and fresh kernel replay. The [preservation comparison](Hoffman_Lean4/verification/Preservation.json) uses structural equality on all original module entries. The separate enumeration through order ten in Appendix C is outside this Lean supplement.

## Citation and attribution

The preprint byline is **ZhiPeng Liu, Jue Ding**. The [Zenodo record](https://zenodo.org/records/25594660) lists **Jue Ding, ZhiPeng Liu**. The preferred paper citation in [CITATION.cff](CITATION.cff) follows the deposited metadata. Please include the commit used when reporting a verification run.

> Jue Ding and ZhiPeng Liu. *Hoffman's switching problem for symmetric sign matrices*. Zenodo preprint, 24 December 2026. [doi:10.5281/zenodo.25594660](https://doi.org/10.5281/zenodo.25594660).

The [formalization record](formalization.yaml) and [machine-readable source map](Hoffman_Lean4/metadata/source-correspondence.json) describe the source, verification scope and principal Lean declarations. The preprint describes the use of AI tools. Codex assisted with the review edition and verification tooling. Kernel checks concern the encoded claims. Mathematical interpretation, attribution and historical priority remain subjects for human review.

## License

The project's Lean sources, review materials and verification tools are licensed under the [Apache License 2.0](LICENSE). Third-party sources retain their [upstream licenses](Hoffman_Lean4/dependencies/README.md). The [Zenodo preprint](https://zenodo.org/records/25594660) has its own license. See [CONTRIBUTING.md](CONTRIBUTING.md) for review and contribution guidance.
