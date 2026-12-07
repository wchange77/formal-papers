# A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized Problems

Lean 4 formalization of the mathematical theory, simultaneous dual-screening branch-and-bound
procedure, closed-form penalty conjugates and biconjugates, and mixed-integer programming
reformulations of `arXiv:2406.03504v1`.

## Formalization Notes

The notes below record minor hypothesis and formulation discrepancies identified while formalizing
`arXiv:2406.03504v1` (*"A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized
Problems"* by Theo Guyard, Cédric Herzet, Clément Elvira, and Ayşe-Nur Arslan), together with the
corresponding Lean counterexamples and amended statements in `Papers/arxiv_2406_03504/`.

### 1. Leaf-Node Relaxation Tightness and Critical-Depth Pruning (`arXiv:2406.03504v1`, Appendix A.1)

- **Source location (`arXiv:2406.03504v1`)**: Appendix A.1, Lemma 1, Item 2 (`\label{lemma appendix discussion}`, `sections/proofs.tex`, lines 26 and 53) and the ensuing critical-depth argument (`sections/proofs.tex`, lines 58–88).
- **Note**: Lemma 1, Item 2 states under the standing assumptions `(H₁)`–`(H₄)` and $\lambda > 0$ that $r^\nu = p^\nu$ whenever $\mathcal{S}_\bullet = \emptyset$, with the proof writing $(g^\nu)^{\star\star} = g^\nu$ when $\mathcal{S}_\bullet = \emptyset$. For any node $\nu$ with $\mathcal{S}_1 \ne \emptyset$, the punctured constraint $x_i \ne 0$ ($i \in \mathcal{S}_1$) makes $\mathcal{X}^\nu$ non-closed at $x_i = 0$: specifically, $g^\nu(\mathbf{0}) = +\infty$ whereas $(g^\nu)^{\star\star}(\mathbf{0}) = |\mathcal{S}_1|\lambda < +\infty$, so $(g^\nu)^{\star\star} \ne g^\nu$. Moreover, if the loss $f \in \Gamma_0(\mathbb{R}^m)$ is not finite/continuous across the boundary points where $x_i = 0$ (for example $f = \iota_{\{\mathbf{0}\}}$), one can have $r^\nu < +\infty = p^\nu$ at a leaf $\mathcal{S}_\bullet = \emptyset$, and a direct-successor chain satisfying $r^{\nu_0} \le \bar{p} < p^{\nu_0}$ can fail to cross $\bar{p}$ at any depth. (Note that every data-fidelity loss studied in Section 4 of `arXiv:2406.03504v1` has full domain $\mathrm{dom}(f) = \mathbb{R}^m$ and is continuous.)
- **Lean counterexamples**:
  - `Papers.arxiv_2406_03504.nodeBiconjRegFunc_ne_nodeRegFunc_of_sOne_nonempty` (`DepthTightness.lean`): proves $(g^\nu)^{\star\star}(\mathbf{0}) \ne \top = g^\nu(\mathbf{0})$ whenever $\mathcal{S}_1 \ne \emptyset$.
  - `Papers.arxiv_2406_03504.unrepaired_lemma1_item2_counterexample` (`DepthTightness.lean`): on $m = n = 1$ with $f = \iota_{\{0\}}$, $h = \iota_{[-1, 1]}$, $\lambda = 1$, $\mathbf{A} = \mathbf{I}_1$, and leaf $\nu = (\emptyset, \{0\}, \emptyset)$, all standing assumptions `(H₁)`–`(H₄)` and $\lambda > 0$ hold, yet $r^\nu = 1 < \top = p^\nu$.
  - `Papers.arxiv_2406_03504.unrepaired_critical_depth_pruning_counterexample` (`DepthTightness.lean`): on $m = n = 2$ with $f = \iota_{\{\mathbf{0}\}}$, $h = \iota_{[-1, 1]}$, $\lambda = 1$, $\mathbf{A} = \mathbf{I}_2$, $\bar{p} = 1 \ge 0 = p^\star$, and $\nu_0 = (\emptyset, \{0\}, \{1\}) \to \nu_1 = (\{1\}, \{0\}, \emptyset)$, proves $r^{\nu_0} = 1 \le \bar{p} < \top = p^{\nu_0}$ while $r^{\nu_1} = 1 \le \bar{p}$.
- **Amended statements**:
  - `Papers.arxiv_2406_03504.nodeRelaxVal_eq_nodeOptimalVal_of_sOne_empty` (`DepthTightness.lean`): proves $(g^\nu)^{\star\star} = g^\nu$ and $r^\nu = p^\nu$ unconditionally at the all-zero leaf $\mathcal{S}_1 = \emptyset, \mathcal{S}_\bullet = \emptyset$.
  - `Papers.arxiv_2406_03504.nodeRelaxVal_eq_nodeOptimalVal_of_continuous`, `Papers.arxiv_2406_03504.nodeRelaxVal_eq_nodeOptimalVal_of_sFree_eq_empty`, and `Papers.arxiv_2406_03504.exists_critical_depth_pruning` (`DepthTightness.lean`): prove $r^\nu = p^\nu$ at any leaf $\mathcal{S}_\bullet = \emptyset$ and establish the critical pruning depth $\ell_c \in \llbracket 0, L - 1 \rrbracket$ whenever $f \circ \mathbf{A}$ is continuous (in particular whenever $f \in \Gamma_0(\mathbb{R}^m)$ satisfies $\forall \mathbf{y},\ f(\mathbf{y}) \ne \top$, covering all losses in Section 4).

### 2. Extended-Real Indeterminate Sum in the Dual-Link Relation (`arXiv:2406.03504v1`, Section 3.1 & Appendix A.3)

- **Source location (`arXiv:2406.03504v1`)**: Section 3.1, Proposition 2 (`\label{prop:dual-link}`, Eq. `(18)`, `sections/screening.tex`, lines 89–100) and Appendix A.3, Lemma 3 (`\label{lemma:dual-link direct successor}`, `sections/proofs_dual_link.tex`, lines 22–37; also Eq. `(19)` in `sections/screening.tex`, lines 109–118).
- **Note**: Proposition 2 and Lemma 3 state the additive relation
  $$D^{\nu'}(\mathbf{u}) = D^\nu(\mathbf{u}) + \sum_{i \in \mathcal{S}_0' \setminus \mathcal{S}_0} \Delta_0(\langle \mathbf{a}_i, \mathbf{u} \rangle) + \sum_{i \in \mathcal{S}_1' \setminus \mathcal{S}_1} \Delta_1(\langle \mathbf{a}_i, \mathbf{u} \rangle)$$
  for all $\mathbf{u} \in \mathbb{R}^m$ under `(H₂)`–`(H₄)`. When $\mathrm{dom}(h)$ is unbounded, $h^\star(\langle \mathbf{a}_i, \mathbf{u} \rangle)$ can equal $+\infty$ at some $i \in \mathcal{S}_0' \setminus \mathcal{S}_0$. At such a dual point $\mathbf{u}$, $(g_i^\nu)^\star(\langle \mathbf{a}_i, \mathbf{u} \rangle) = [h^\star(\langle \mathbf{a}_i, \mathbf{u} \rangle) - \lambda]_+ = +\infty$ is subtracted in $D^\nu(\mathbf{u})$ (making $D^\nu(\mathbf{u}) = -\infty$) and replaced by $(g_i^{\nu'})^\star = 0$ in $D^{\nu'}(\mathbf{u})$ (which can remain finite), whereas $D^\nu(\mathbf{u}) + \Delta_0(\langle \mathbf{a}_i, \mathbf{u} \rangle)$ is an indeterminate $(-\infty) + (+\infty)$ expression (evaluating to $\perp$ in `EReal`). Note that every big-$M$ penalty studied in Section 4 of `arXiv:2406.03504v1` has bounded effective domain $\mathrm{dom}(h) \subseteq [-M, M]$, for which $h^\star$ is finite everywhere on $\mathbb{R}$.
- **Lean counterexample**: `Papers.arxiv_2406_03504.unrepaired_dual_link_counterexample` (`Screening.lean`): on $m = n = 1$ with $f(z) = \tfrac{1}{2}\|z\|_2^2$, $h(t) = |t|$, $\lambda = 1$, $\mathbf{A} = \mathbf{I}_1$, $\nu = \nu_0$, $\nu' = \nu_{0,0}$, and $\mathbf{u} = (2)$, all standing assumptions `(H₁)`–`(H₄)` hold, yet $D^{\nu'}(\mathbf{u}) = -2$ whereas $D^\nu(\mathbf{u}) = \perp$ and $\Delta_0(\langle \mathbf{a}_0, \mathbf{u} \rangle) = \top$.
- **Amended statements**:
  - `Papers.arxiv_2406_03504.nodeDualFunc_childOne_eq` (`Screening.lean`): proves $D^{\nu_{1,i}}(\mathbf{u}) = D^\nu(\mathbf{u}) + \Delta_1(\langle \mathbf{a}_i, \mathbf{u} \rangle)$ unconditionally for all $\mathbf{u} \in \mathbb{R}^m$.
  - `Papers.arxiv_2406_03504.nodeDualFunc_childZero_eq` and `Papers.arxiv_2406_03504.nodeDualFunc_isSuccessor_eq` (`Screening.lean`): prove the exact additive relation under the explicit finiteness hypothesis $h^\star(\langle \mathbf{a}_i, \mathbf{u} \rangle) \ne \top$ on newly zero-fixed indices $i \in \mathcal{S}_0' \setminus \mathcal{S}_0$.
  - `Papers.arxiv_2406_03504.nodeDualFunc_isSuccessor_eq_of_bdd_dom` (`Screening.lean`): proves the additive relation unconditionally for all $\mathbf{u} \in \mathbb{R}^m$ whenever $\mathrm{dom}(h)$ is bounded (covering all Section 4 penalties).
  - `Papers.arxiv_2406_03504.nodeDualFunc_mono_of_isSuccessor` and `Papers.arxiv_2406_03504.propagation_tests_of_isSuccessor` (`Screening.lean`): prove Proposition 3 ($D^\nu(\mathbf{u}) \le D^{\nu'}(\mathbf{u})$ and pruning-test propagation) unconditionally via conjugate antitonicity, without invoking the additive difference formula.

### 3. Auxiliary Constraints and Ambient Dimension in Table 2 MIP Formulations (`arXiv:2406.03504v1`, Appendix B.1)

- **Source location (`arXiv:2406.03504v1`)**: Appendix B.1, Table 2 (`\label{table:mip}`, `sections/supp_numerics.tex`, lines 25–129).
- **Note**: Table 2 summarizes mixed-integer conic reformulations of the six real-world problem classes from Section 4 and exhibits three minor typographical omissions:
  1. In the three $\ell_2$-perturbation column entries (`sections/supp_numerics.tex`, lines 50, 84, and 116), the rotated-quadratic constraint $x_i^2 \le s_i z_i$ is printed without $s_i \ge 0$. When $z_i = 0$ and $x_i = 0$, any negative $s_i < 0$ satisfies $0 \le s_i \cdot 0 = 0$, driving $\alpha \mathbf{1}^\mathrm{T}\mathbf{s} \to -\infty$ for $\alpha > 0$.
  2. In the two logistic-loss row entries (`sections/supp_numerics.tex`, lines 65 and 82), the exponential-cone epigraph constraint is printed with $+\mathbf{y} \odot \mathbf{A}\mathbf{x}$ (`-\log(\mathbf{v}) + \mathbf{y} \odot \mathbf{A}\mathbf{x} \le \mathbf{u}`) rather than $-\mathbf{y} \odot \mathbf{A}\mathbf{x}$. For fixed $(\mathbf{y}, \mathbf{z})$, the $+\mathbf{y} \odot \mathbf{z}$ epigraph evaluates pointwise to $\sum_j \log(1 + \exp(y_j z_j)) = f_{\mathrm{log}}(-\mathbf{y}, \mathbf{z})$ rather than $f_{\mathrm{log}}(\mathbf{y}, \mathbf{z}) = \sum_j \log(1 + \exp(-y_j z_j))$ (`sections/numerics.tex`, lines 115–118), reversing primal minimizer signs $\mathbf{x} \mapsto -\mathbf{x}$ (though the global infimum over $\mathbf{x} \in \mathbb{R}^n$ coincides when the regularizer is even).
  3. In the two squared-hinge row entries (`sections/supp_numerics.tex`, lines 105 and 120), the slack vector $\mathbf{w}$ satisfying $\mathbf{w} \ge \mathbf{1} - \mathbf{y} \odot \mathbf{A}\mathbf{x}$ is declared in $\mathbb{R}^n$ rather than the observation space $\mathbb{R}^m$.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_03504.unrepairedMipLeastSquaresBoxL2_eq_bot` (`MIP.lean`): proves that for any $m \ge 0$, $n + 1 \ge 1$, and $\lambda, \alpha, M > 0$, omitting $0 \le s_i$ makes the least-squares plus box-$\ell_2$ MIP optimal value equal $\perp$ whereas `l0OptimalVal` lies in $[0, \tfrac{1}{2}\|\mathbf{y}\|_2^2]$.
  - `Papers.arxiv_2406_03504.unrepairedLogisticEpigraph_eq_neg_and_ne` (`MIP.lean`): proves that the $+\mathbf{y} \odot \mathbf{z}$ epigraph infimum equals `logisticLoss (-y) z` and strictly disagrees with `logisticLoss y z` at $m = 1, y_0 = 1, z_0 = 1$.
- **Amended statements**: `Papers.arxiv_2406_03504.mipLeastSquaresBoxL2Val_eq`, `Papers.arxiv_2406_03504.mipLogisticBoxL1Val_eq`, `Papers.arxiv_2406_03504.mipLogisticBoxL2Val_eq`, `Papers.arxiv_2406_03504.mipSquaredHingeBoxL1Val_eq`, and `Papers.arxiv_2406_03504.mipSquaredHingeBoxL2Val_eq` (`MIP.lean`) include $0 \le s_i$, use $-y_j (\mathbf{A}\mathbf{x})_j$, and type $\mathbf{w} \in \mathbb{R}^m$, establishing exact equality with `l0OptimalVal` in all six Table 2 cells.

## Source & Attribution

- **Title**: *A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized Problems*
- **Author(s)**: Theo Guyard, Cédric Herzet, Clément Elvira, Ayşe-Nur Arslan
- **Copyright**: Copyright © 2024 Theo Guyard, Cédric Herzet, Clément Elvira, Ayşe-Nur Arslan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03504 (`arXiv:2406.03504v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live inside `namespace Papers.arxiv_2406_03504` and are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external
megatheorems, and zero unproved conjecture hypotheses.

- **Formalized mathematical content**: Sections 1–3 (problem formulation $(\mathscr{P})$,
  decision-tree regions $\mathcal{X}^\nu$, successor and direct-successor relations, node problems
  $(\mathscr{P}^\nu)$, $(\mathscr{R}^\nu)$, $(\mathscr{D}^\nu)$, biconjugate and dual lower bounds,
  closed-form node conjugate $(g^\nu)^\star$, dual screening pivots $\Delta_0, \Delta_1$, direct-
  and general-successor dual-link relations, unconditional pruning-test propagation, simultaneous
  tree-expansion Algorithm 1, Figures 1 and 2, and Fenchel–Rockafellar subgradient dual iterates),
  Section 4.1 mathematical loss and penalty models (`leastSquaresLoss`, `logisticLoss`,
  `squaredHingeLoss`, `boxPenalty`, `boxL1Penalty`, `boxL2Penalty`) together with concrete
  $m = 2, n = 2$ non-vacuity verification, Appendix A (Lemma 1 Items 1–2, critical-depth pruning
  along direct-successor chains, Lemma 2, Lemma 3, Proposition 2, Proposition 3), and Appendix B
  (mixed-integer programming equivalences for synthetic and Table 2 formulations, working-set
  subproblems $(\mathscr{R}^\nu_{\mathcal{W}})$, max-magnitude branching selection, Fermat
  working-set stopping optimality, and closed-form conjugates, sublevel thresholds, reverse-Huber
  representations, and full-node biconjugates $(g^\nu)^{\star\star}$).
- **Out-of-scope empirical material**: Numerical solver runtime tables, performance profiles, and
  dataset benchmark plots in Section 4.2 (`figures/datasets.tex`, `figures/perfprofile.tex`,
  `figures/regpath_sparsity.tex`, `figures/sensibility.tex`) report empirical solver timings rather
  than mathematical statements.
- **Documented minor source repairs**: Three subtle boundary/formulation hypotheses in
  `arXiv:2406.03504v1` (continuity/full-domain in Lemma 1 Item 2, finite conjugate evaluation on
  newly zero-fixed indices in Lemma 3 / Proposition 2, and auxiliary constraints/dimensions in
  Table 2) are accompanied by both compiling counterexamples and sharp amended theorems; see
  `## Formalization Notes` for details.

## Shared Mathematical Carriers

Definitions and theorems are stated directly on shared mathematical carriers from `Mathlib`,
`TauCeti`, and `PaperLib`:

- Euclidean primal and observation spaces `EuclideanSpace ℝ (Fin n)`, `EuclideanSpace ℝ (Fin m)`,
  the $\ell_0$ sparsity count `EuclideanSpace.l0Norm`, linear operators `Matrix (Fin m) (Fin n) ℝ`
  via `Matrix.toEuclideanLin`, and canonical Riesz duality `innerₗ`.
- Extended-real convex analysis via `VariationalAnalysis.InGamma0` (proper, lower semicontinuous,
  convex extended-real functionals), `TauCeti.IsProper`, `TauCeti.erealIndicator`,
  `TauCeti.fenchelConjugate`, and `TauCeti.subdifferential`.
- Topological accumulation points `AccPt (0 : ℝ) (Filter.principal {t : ℝ | h t ≠ ⊤})` and binary
  MIP variables `Optimization.IsBinary`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2406.03504v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1, §2.1, §3.1 (Problem $(\mathscr{P})$, regions $\mathcal{X}^\nu$, Definition 1) | `Defs.lean` | `l0RegFunc`, `l0PrimalObj`, `l0OptimalVal`, `BnBNode`, `BnBNode.root`, `BnBNode.region`, `BnBNode.childZero`, `BnBNode.childOne`, `BnBNode.IsSuccessor`, `BnBNode.IsDirectSuccessor`, `BnBNode.card_directSuccessors` |
| §2.1–§2.3, §3.1, App. A.1 ($(\mathscr{P}^\nu), (\mathscr{R}^\nu), (\mathscr{D}^\nu)$, weak duality, pruning soundness, Lemma 1 Item 1) | `Relaxation.lean` | `nodeOptimalVal`, `nodeRelaxVal`, `nodeDualFunc`, `nodeDualVal`, `nodeRelaxVal_le_nodeOptimalVal`, `nodeDualVal_le_nodeRelaxVal`, `notMem_region_of_lt_nodeOptimalVal`, `notMem_region_of_pruning_test`, `notMem_region_of_lt_nodeDualFunc`, `nodeRelaxVal_mono_of_isSuccessor`, `fenchelConjugate_nodeBiconjRegFunc` |
| §3.1, App. A.2, App. B.3 (Lemma 2, Proposition 1, node biconjugate decomposition) | `Conjugate.lean` | `iInf_ne_eq_iInf`, `nodeScalarDualReg`, `fenchelConjugate_nodeScalarReg`, `fenchelConjugate_nodeRegFunc`, `nodeScalarBiconjReg`, `nodeBiconjRegFunc_eq_sum_nodeScalarBiconjReg` |
| §3.1, §3.3, App. A.3, App. A.4 (Pivots, Lemma 3, Proposition 2, Proposition 3) | `Screening.lean` | `pivotZero`, `pivotOne`, `nodeDualFunc_isDirectSuccessor_eq`, `nodeDualFunc_isSuccessor_eq`, `nodeDualFunc_isSuccessor_eq_of_bdd_dom`, `unrepaired_dual_link_counterexample`, `nodeDualFunc_mono_of_isSuccessor`, `propagation_tests_of_isSuccessor` |
| §3.3, §3.4, App. B.2 (Algorithm 1, Figure 2, dual iterate, working sets) | `TreeExpansion.lean` | `prunedZeroSet`, `prunedOneSet`, `expandTree`, `expandTree_surviving_of_disjoint`, `region_eq_expandSurviving_union_pruned`, `mem_region_iff_mem_expandSurviving_of_isMinOn`, `figure2_bnb_scr_example`, `primal_dual_optimality_of_mem_subdifferential`, `nodeWorkingSetVal`, `exists_branching_index_max_abs`, `workingSetUpdate`, `workingSet_fermat_stop_optimal` |
| §2.3, App. A.1 (Lemma 1 Item 2, depth-$L$ critical pruning index) | `DepthTightness.lean` | `unrepaired_lemma1_item2_counterexample`, `unrepaired_critical_depth_pruning_counterexample`, `nodeRelaxVal_eq_nodeOptimalVal_of_sOne_empty`, `nodeRelaxVal_eq_nodeOptimalVal_of_sFree_eq_empty`, `exists_critical_depth_pruning`, `notMem_region_of_exists_critical_depth` |
| §4.1 (Loss functions, big-$M$ penalties, standing regularity) | `LossPenalties.lean` | `leastSquaresLoss`, `fenchelConjugate_leastSquaresLoss`, `logisticLoss`, `squaredHingeLoss`, `boxPenalty`, `boxL1Penalty`, `boxL2Penalty`, `inGamma0_*`, `accPt_zero_dom_*` |
| App. B.3 (Closed-form conjugates, thresholds, reverse Huber, $(g^\nu)^{\star\star}$) | `PenaltyBiconjugates.lean` | `fenchelConjugate_boxPenalty`, `fenchelConjugate_boxL1Penalty`, `fenchelConjugate_boxL2Penalty`, `reverseHuber`, `nodeBiconjRegFunc_boxPenalty`, `nodeBiconjRegFunc_boxL1Penalty`, `nodeBiconjRegFunc_boxL2Penalty_of_le`, `nodeBiconjRegFunc_boxL2Penalty_of_gt` |
| App. B.1 (Synthetic and Table 2 MIP reformulations) | `MIP.lean` | `mipBoxOptimalVal_eq_l0OptimalVal`, `mipLeastSquaresBoxL1Val_eq`, `mipLeastSquaresBoxL2Val_eq`, `mipLogisticBoxL1Val_eq`, `mipLogisticBoxL2Val_eq`, `mipSquaredHingeBoxL1Val_eq`, `mipSquaredHingeBoxL2Val_eq` |
| §2.1, §3.3, §4.1 (Figure 1 vs. Figure 2; concrete $m = 2, n = 2$ instance) | `SyntheticInstance.lean` | `figure1_std_bnb_vs_figure2_screening`, `synthetic_l0_unique_minimizer_and_optimalVal`, `synthetic_simultaneous_screening_nonvacuous`, `synthetic_critical_depth_nonvacuous` |
