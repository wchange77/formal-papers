# Towards Automatic Linearization via SMT Solving (`arXiv:2408.13487v1`)

Lean 4 formalization of the mathematical definitions, reductions, counterexample characterizations, and Counter-Example Guided Inductive Synthesis (CEGIS) results from Jian Cao, Liyong Lin, and Lele Li, *"Towards Automatic Linearization via SMT Solving"* (`arXiv:2408.13487v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing the compiled source of Jian Cao, Liyong Lin, and Lele Li, *"Towards Automatic Linearization via SMT Solving"*, `arXiv:2408.13487v1` (`ijcai19-multiauthor.tex`), together with the corresponding Lean counterexamples and amended formulations.

### 1. Quantifier Placement in Definition 1 (`(l, k)`-Linearizability) and Formula 1 / Formula 2

- **Source location**: `ijcai19-multiauthor.tex` (`arXiv:2408.13487v1`), Section 2.2 ("Methodology"), Definition 1 (lines 234–242), Definition 2 (lines 249–252), Counterexample Condition (lines 256–260), Formula 1 (lines 265–268), and Formula 2 (lines 271–274).
- **Note**:
  In Definition 1, the preprint defines $\Phi(\mathbf{y})$ to be $(l, k)$-linearizable on $D_1 \times \dots \times D_m$ iff
  $$\exists \mathbf{X} \in \mathbb{R}^{l \times (m+k+1)},\; \forall \mathbf{y} \in D_1 \times \dots \times D_m,\; \bigvee_{\mathbf{u} \in \{0,1\}^k} \left(\Phi(\mathbf{y}) \iff \mathbf{X}[\mathbf{y}, \mathbf{u}, 1]^T \le \mathbf{0}\right),$$
  placing the existential disjunction $\bigvee_{\mathbf{u} \in \{0,1\}^k}$ outside the biconditional rather than on the right-hand side:
  $$\exists \mathbf{X} \in \mathbb{R}^{l \times (m+k+1)},\; \forall \mathbf{y} \in D_1 \times \dots \times D_m,\; \left(\Phi(\mathbf{y}) \iff \bigvee_{\mathbf{u} \in \{0,1\}^k} \mathbf{X}[\mathbf{y}, \mathbf{u}, 1]^T \le \mathbf{0}\right).$$
  When $k = 0$, $\{0, 1\}^0$ is a singleton and both formulas coincide. However, whenever $k \ge 1$ and $l \ge 1$, placing $\bigvee_{\mathbf{u} \in \{0,1\}^k}$ outside the biconditional allows choosing $\mathbf{u} = (0, \dots, 0)$ when $\Phi(\mathbf{y})$ holds and $\mathbf{u} = (1, 0, \dots, 0)$ when $\neg\Phi(\mathbf{y})$ holds for the single linear inequality $2 u_1 - 1 \le 0$. Under that literal quantifier placement, *every* predicate $\Phi$ on *every* domain is $(1, 1)$-linearizable (and hence linearizable under Definition 2). Correspondingly, negating the outer-disjunction formula produces $\bigwedge_{\mathbf{u} \in \{0,1\}^k}$ in Formula 2 (lines 258 and 273), under which a non-reduction matrix such as $y_1 + 2 u_1 - 1 \le 0$ on $[-1, 1]$ can admit zero literal counterexamples because $\neg(y_1 \le 0)$ is not paired with a single binary assignment violating $y_1 + 2 u_1 - 1 \le 0$ for all $u_1 \in \{0, 1\}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2408_13487.isLiteralLKLinearizable_one_one` (`Papers/arxiv_2408_13487/LinearizablePredicate.lean`): proves that for any domain box $D$ and any predicate $\Phi$, the literal Definition 1 holds with $(l, k) = (1, 1)$.
  - `Papers.arxiv_2408_13487.literalLKLinearizable_unitCirclePred` and `Papers.arxiv_2408_13487.not_isLinearizable_unitCirclePred` (`Papers/arxiv_2408_13487/ErrataAndWitnesses.lean`): on the genuine domain $\mathbb{R}^2$ (`realPlaneBox`) and the unit circle predicate $\Phi(y_0, y_1) \iff y_0^2 + y_1^2 = 1$ (`unitCirclePred`), the literal formula holds at $(1, 1)$, whereas under the intended existential MILP-projection semantics $\Phi$ is not $(l, k)$-linearizable for any $l, k \in \mathbb{N}$ (proved via the stereographic rational parameterization `circleRatPoint`, pigeonhole over $\{0, 1\}^k$, and midpoint convexity of slice polyhedra).
  - `Papers.arxiv_2408_13487.formula2_refutation_erratum_witness` (`Papers/arxiv_2408_13487/ErrataAndWitnesses.lean`): exhibits `formula2ErratumMatrix` ($y_0 + 2 u_0 - 1 \le 0$ on $[-1, 1]$), which is not a $(1, 1)$-reduction of $y_0 \le 0$ (refuted at $y_0 = 1$ with $u_0 = 0$) yet has no literal counterexamples (`LiteralRefutationWitness`).
- **Formalized statement**:
  - `Papers.arxiv_2408_13487.IsLKReduction` and `Papers.arxiv_2408_13487.IsLKLinearizable` (`Papers/arxiv_2408_13487/LinearizablePredicate.lean`), matching Proposition 1 of the paper:
    $$\Phi(\mathbf{y}) \iff \exists \mathbf{u} \in \{0, 1\}^k,\; \mathbf{X}[\mathbf{y}, \mathbf{u}, 1]^T \le \mathbf{0}.$$
  - `Papers.arxiv_2408_13487.IsCounterexample` and `Papers.arxiv_2408_13487.isLKReduction_iff_not_exists_isCounterexample` (`Papers/arxiv_2408_13487/CegisSynthesis.lean`), placing $\forall \mathbf{u} \in \{0, 1\}^k$ on the $\Phi(\mathbf{y})$ branch and $\exists \mathbf{u} \in \{0, 1\}^k$ on the $\neg\Phi(\mathbf{y})$ branch, which yields exact equivalence with reduction validity and strict sample progress (`not_mem_of_solvesReductionFinding_of_isCounterexample`).

### 2. Projection Target in Remark 1

- **Source location**: `ijcai19-multiauthor.tex` (`arXiv:2408.13487v1`), Section 2.2 ("Methodology"), Remark 1 (lines 243–245).
- **Note**:
  Remark 1 states informally that the linear inequalities are chosen *"such that, the region defined by the set of linear inequalities, after being projected to $\mathbf{y}$, spans the universe $D_1 \times D_2 \times \ldots \times D_m$"*. Whenever $\Phi(\mathbf{y})$ is not identically true on $D_1 \times \dots \times D_m$, the $\mathbf{y}$-projection of $\{(\mathbf{y}, \mathbf{u}) \in (D_1 \times \dots \times D_m) \times \{0, 1\}^k \mid \mathbf{X}[\mathbf{y}, \mathbf{u}, 1]^T \le \mathbf{0}\}$ equals the satisfaction locus $\{\mathbf{y} \in D_1 \times \dots \times D_m \mid \Phi(\mathbf{y})\}$, which is a proper subset of $D_1 \times \dots \times D_m$.
- **Lean counterexample and amended formulation**:
  - `Papers.arxiv_2408_13487.proj_liftedFeasibleSet_ne_domainBox` and `Papers.arxiv_2408_13487.remark1_projection_erratum_witness` (`Papers/arxiv_2408_13487/ErrataAndWitnesses.lean`): proves that for any $(l, k)$-reduction of $y_2 = \max(y_0, y_1)$ on $[-1, 1]^3$, the $\mathbf{y}$-projection of `liftedFeasibleSet` is strictly smaller than $[-1, 1]^3$ (witnessed by $(0, 0, 1) \in [-1, 1]^3$).
  - `Papers.arxiv_2408_13487.isLKReduction_iff_proj_eq` (`Papers/arxiv_2408_13487/LinearizablePredicate.lean`): proves that $\mathbf{X}$ is an $(l, k)$-reduction of $\Phi$ on $D$ if and only if the $\mathbf{y}$-projection of `liftedFeasibleSet D X` equals `{y ∈ domainBox D | Φ y}`.

## Source & Attribution

- **Title**: *Towards Automatic Linearization via SMT Solving*
- **Author(s)**: Jian Cao, Liyong Lin, Lele Li
- **Copyright**: Copyright © 2024 Jian Cao, Liyong Lin, Lele Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.13487 (`arXiv:2408.13487v1`); arXiv cs.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source scope**: Covers all compiled mathematical content in `ijcai19-multiauthor.tex` (`arXiv:2408.13487v1`, Sections 2.1 and 2.2). Uncompiled `\begin{comment}` draft blocks (the schematic flowchart, Examples 1–4, and experimental table) and the un-`\input`ed conference formatting template `ijcai19.tex` are excluded.
- **Namespace**: All paper-specific definitions, lemmas, and theorems live inside `namespace Papers.arxiv_2408_13487`, reusing binary scalar predicates (`Optimization.IsBinary`) and half-space polyhedra (`Matrix.halfspacePolyhedron`) from the surrounding mathematical libraries.

## Section-to-Module Mapping

| Source Section (`ijcai19-multiauthor.tex`, `arXiv:2408.13487v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2.1: Motivating Examples — Nonlinear Constraints (Eq. (1), Proposition 1) | [`MotivatingMax.lean`](Papers/arxiv_2408_13487/MotivatingMax.lean) | `MaxBigMSystem`, `max_eq_iff_exists_maxBigMSystem`, `max_eq_iff_exists_maxBigMSystem_of_abs_sub_le`, `not_exists_maxBigMSystem_of_lt_abs_sub` |
| Section 2.1: Motivating Examples — Nonlinear Objectives (Eqs. (3)–(7)) | [`MotivatingMax.lean`](Papers/arxiv_2408_13487/MotivatingMax.lean) | `EpigraphFeasible`, `epigraph_isMinOn_iff`, `epigraph_sInf_eq`, `epigraph_iInf_ereal_eq`, `maxObj_bigM_epigraph_isMinOn_iff` |
| Section 2.2: `(l, k)`-Linearizability & Projection / Polyhedra (Definitions 1–2, Remarks 1–3) | [`LinearizablePredicate.lean`](Papers/arxiv_2408_13487/LinearizablePredicate.lean) | `domainBox`, `IsBinaryTuple`, `augVec`, `SatisfiesMatrixIneq`, `IsLKReduction`, `IsLKLinearizable`, `isLKReduction_iff_proj_eq`, `isLKReduction_iff_eq_biUnion_polyhedra`, `IsLinearizable`, `isLKLinearizable_fin_all` |
| Section 2.2: Counterexamples & CEGIS Synthesis (Formulas 1–2, Remark 4) | [`CegisSynthesis.lean`](Papers/arxiv_2408_13487/CegisSynthesis.lean) | `SolvesReductionFinding`, `IsCounterexample`, `isLKReduction_iff_not_exists_isCounterexample`, `not_mem_of_solvesReductionFinding_of_isCounterexample`, `cegisSolve`, `cegisSolveBox`, `exists_optimal_lkLinearizable_of_isLinearizable` |
| Section 2.1–2.2: Formalization notes Counterexamples, Matrix Realization & CEGIS Trace | [`ErrataAndWitnesses.lean`](Papers/arxiv_2408_13487/ErrataAndWitnesses.lean) | `unitCirclePred`, `not_isLinearizable_unitCirclePred`, `formula2_refutation_erratum_witness`, `maxBigMMatrix`, `isLKReduction_maxBigMMatrix_of_box`, `not_isLKLinearizable_max_zero_bools`, `cegisTrace_execution_witness` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2408_13487
lake exe axioms --module Papers.arxiv_2408_13487
```
