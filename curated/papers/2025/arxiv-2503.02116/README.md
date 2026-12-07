# Multi-Agent Fact Checking (`arXiv:2503.02116v1`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Ashwin Verma, Soheil Mohajer, and Behrouz Touri, *"Multi-Agent Fact Checking"*
(`arXiv:2503.02116v1`, 2025).

## Formalization Notes

The notes below record compiled statement discrepancies encountered while formalizing Ashwin Verma,
Soheil Mohajer, and Behrouz Touri, *"Multi-Agent Fact Checking"* (`arXiv:2503.02116v1`,
`main.tex`), together with the corresponding Lean 4 counterexamples and adjusted formulations in
`namespace Papers.arxiv_2503_02116`.

1. **Missing `1 / 2` normalization factor in the boundary output-law display (Section 5.2,
   Eq. (19), `main.tex:521–527`)**
   - *Compiled text*: For a singly-extreme parameter $\boldsymbol{x} \in \mathcal{X}_{\mathrm{bound}}^{(i)}$
     and $\boldsymbol{r} \in \{+1, -1\}^n$, Eq. (19) writes $g_{\boldsymbol{x}}(\boldsymbol{r})$ as
     the unnormalized product $\prod_{k \in [n]_{-i}} x_k^{(1 \mp r_k)/2}(1 - x_k)^{(1 \pm r_k)/2}$
     without the symmetric-prior factor $\frac{1}{2}$, whereas the proof of Lemma 4 in Appendix D
     (`main.tex:783`) and Lemma 4(i) (`main.tex:572`, adding $+\log 2$) retain the factor
     $\frac{1 \pm r_1}{4} = \frac{1}{2}$.
   - *Counterexample & repair*: Without the $\frac{1}{2}$ factor, the boundary expression sums over
     $\boldsymbol{r} \in \{+1, -1\}^n$ to $2 \neq 1$ (`sum_unnormalizedBoundaryProb_eq_two` in
     `Papers/arxiv_2503_02116/Lyapunov.lean`). `outputProb` and `outputProb_eq_of_mem_boundarySetAt`
     (`Papers/arxiv_2503_02116/Model.lean`) include the $\frac{1}{2}$ factor uniformly across
     `openCube n` and `boundarySet n`, matching Appendix D and Lemma 4(i).

2. **Missing minus sign in the boundary gradient identity (Section 5.3, Lemma 4(iii),
   `main.tex:577`)**
   - *Compiled text*: Lemma 4(iii) prints $f_j(\boldsymbol{x}) = x_j(1 - x_j)\frac{\partial
     V(\boldsymbol{x})}{\partial x_j}$ for $\boldsymbol{x} \in \mathcal{X}_{\mathrm{bound}}^{(i)}$,
     whereas the derivation at the end of its proof in Appendix D (`main.tex:843`) proves
     $f_j(\boldsymbol{x}) = -x_j(1 - x_j)\frac{\partial V(\boldsymbol{x})}{\partial x_j}$ (matching
     the interior identity in `main.tex:762` and ensuring $-\sum_j x_j(1 - x_j)(\partial_j V)^2 \le
     0$ in Lemma 5(i), `main.tex:852`).
   - *Counterexample & repair*: For $n = 2$, $\boldsymbol{\pi} = (\frac{1}{4}, \frac{1}{4}) \in
     (0, 1)^2$, and $\boldsymbol{x} = (0, \frac{1}{4}) \in \mathcal{X}_{\mathrm{bound}}^{(1)}$,
     $f_2(\boldsymbol{x}) = \frac{1}{8} \neq -\frac{1}{8} = x_2(1 - x_2)\partial_2 V(\boldsymbol{x})$
     (`exists_boundarySet_meanField_ne_pos_mul_gradient` in `Papers/arxiv_2503_02116/Lyapunov.lean`).
     `meanField_eq_neg_mul_gradient_of_mem_boundarySet` proves the negated identity from Appendix D.

3. **Compact-exhaustion requirement for truncation covers (Section 3.3, `main.tex:350`; Lemma 7,
   `main.tex:635–638, 945–946`; Theorem 5; and Theorem 2)**
   - *Compiled text*: Section 3.3 specifies three conditions on $\{\mathcal{K}_t\}$:
     (i) $\bigcup_{t=0}^\infty \mathcal{K}_t = \bar{\mathcal{X}}$, (ii) each $\mathcal{K}_t$ is
     compact, and (iii) $\mathcal{K}_t \subseteq \mathcal{K}_{t+1}$. In the proof of Lemma 7
     (`main.tex:944–946`), the authors deduce from compactness of $\bar{\mathcal{W}}_{C_M'} \subseteq
     \bar{\mathcal{X}}$ and $\bigcup_{t=0}^\infty \mathcal{K}_t = \bar{\mathcal{X}}$ that
     $\bar{\mathcal{W}}_{C_M'} \subseteq \mathcal{K}_q$ for some finite $q$ — which requires Chen's
     compact-exhaustion condition ($\forall C \subseteq \bar{\mathcal{X}}$ compact, $\exists q,\,
     C \subseteq \mathcal{K}_q$, equivalently $\mathcal{K}_q \subseteq
     \mathrm{int}_{\bar{\mathcal{X}}}(\mathcal{K}_{q+1})$), satisfied by the explicit coordinate-band
     family in `main.tex:353–356` but not implied by (i)–(iii) alone.
   - *Counterexample & repair*: On $n = 3$ with $\boldsymbol{\pi} = (\frac{1}{4}, \frac{1}{4},
     \frac{1}{4}) \in (0, 1)^3$, step sizes $\eta_t = \frac{1}{2(t + 1)}$, anchor
     $\boldsymbol{P}_0 = (0, \frac{1}{2}, \frac{1}{2}) \in \mathcal{X}_{\mathrm{bound}}^{(1)}$, and
     $\mathcal{K}_q = \{\boldsymbol{P}_0\} \cup \{x \in \mathcal{K}_q^{\mathrm{band}} \mid
     \|x - \boldsymbol{P}_0\| \ge \frac{1}{q + 1}\}$, conditions (i)–(iii) hold
     (`isWeakTruncationCover_puncturedTruncationSet`), yet every candidate step exits
     $\mathcal{K}_{\gamma(t)}$, forcing $\gamma(t) = t \to \infty$ on $\Omega_{\mathrm{conv}}$
     (`not_bddAbove_resettingCounter_puncturedTruncationSet_on_convergenceEvent` in
     `Papers/arxiv_2503_02116/MartingaleTruncation.lean`) and keeping $d(\boldsymbol{P}_{\mathrm{pr}}(t),
     \bar{\mathcal{E}}) = d(\boldsymbol{P}_0, \bar{\mathcal{E}}) > 0$ for all $t$
     (`not_ae_tendsto_infDist_puncturedTruncationSet` in `Papers/arxiv_2503_02116/Convergence.lean`).
     `IsExpandingTruncationCover` adds compact exhaustion, and
     `isExpandingTruncationCover_explicitTruncationSet` (`MartingaleTruncation.lean`) proves that the
     paper's explicit coordinate-band truncation sets satisfy it directly, yielding
     `ae_tendsto_infDist_equilibriumSet` and `ae_tendsto_infDist_equilibriumSet_explicitTruncationSet`.

4. **Compactness of $\mathcal{K}$ and ambient open-neighborhood codomain in perturbed Lyapunov
   descent (Appendix F, Lemma 8, `main.tex:978–986, 990`, and Lemma 9, `main.tex:1062`)**
   - *Compiled text*: Lemma 8(i) states uniform step descent over a subset $\mathcal{K} \subset
     \bar{\mathcal{X}}$ without listing compactness of $\mathcal{K}$ in the statement (though its
     proof at `main.tex:990` explicitly invokes compactness of $\mathcal{K}$), Lemma 8(ii) writes
     $\boldsymbol{\theta} + \rho \boldsymbol{f}(\boldsymbol{\theta}) + \rho \boldsymbol{\zeta} \in
     \bar{\mathcal{W}}_{\bar{M}} \subseteq \bar{\mathcal{X}}$ for arbitrary $\|\boldsymbol{\zeta}\|
     \le \beta$ and $\boldsymbol{\theta} \in \bar{\mathcal{W}}_{\bar{M}}$, and Lemma 9
     (`main.tex:1062`) restricts the equilibrium neighborhood to $\mathcal{N} \subset
     \bar{\mathcal{X}}$ while requiring $\bar{\mathcal{E}} \cap \mathcal{K}_q \subseteq
     \mathrm{int}(\mathcal{N})$.
   - *Counterexample & repair*: At a singly-extreme point $\boldsymbol{\theta} = (0, \frac{1}{2}) \in
     \mathcal{X}_{\mathrm{bound}}^{(1)} \subseteq \bar{\mathcal{W}}_{\bar{M}}$ ($n = 2$,
     $\boldsymbol{\pi} = (\frac{1}{4}, \frac{1}{4})$), we have $f_1(\boldsymbol{\theta}) = 0$, so
     for any $\lambda, \beta > 0$ the perturbation $\boldsymbol{\zeta} = (-\beta / 2, 0)$ yields a
     negative first coordinate $-\lambda \beta / 2 < 0$, exiting $\bar{\mathcal{X}}$ into the smooth
     open neighborhood $\{x \mid \forall r,\, g_x(r) > 0\}$
     (`exists_boundary_perturbation_notMem_extendedCube` in
     `Papers/arxiv_2503_02116/Convergence.lean`); moreover $\mathrm{int}(\bar{\mathcal{X}}) =
     (0, 1)^n$ excludes $\mathcal{E}_{\mathrm{boundary}}$. `lyapunovKL_step_descent_on_compact` and
     `lyapunovKL_sublevel_step_invariance` include `IsCompact K` and prove $V(\boldsymbol{\theta} +
     \rho \boldsymbol{f}(\boldsymbol{\theta}) + \rho \boldsymbol{\zeta}) \le \bar{M}$ on
     `smoothDomain n` (hence membership in `sublevelSet π M` whenever the perturbed point lies in
     `extendedCube n`, which suffices for Theorem 6 and Lemma 9), and
     `shadowing_descent_resettingEstimator` allows `N_nbhd` in ambient `EuclideanSpace ℝ (Fin n)`
     (`K q \ interior N_nbhd`).

5. **Index shift typo in Lemma 9 and positivity of $\varepsilon$ in Lemma 10 (Appendix F,
   Lemma 9, `main.tex:1072`, and Lemma 10, `main.tex:1116`)**
   - *Compiled text*: Lemma 9 (`main.tex:1072`) prints $V(\hat{\boldsymbol{P}}_{\mathrm{pr}}(j))$ on
     both sides of the step inequality instead of $V(\hat{\boldsymbol{P}}_{\mathrm{pr}}(j - 1))$ on
     the right-hand side (which is what the proof derives at `main.tex:1109` and Theorem 5 applies at
     `main.tex:1143`). Lemma 10 (`main.tex:1116`, quoting Andrieu, Moulines, and Priouret, Lemma 2.5)
     writes "Let $\varepsilon$ be a real constant" without stating $\varepsilon > 0$.
   - *Counterexample & repair*: Outside $\mathcal{N}$, the unshifted inequality reduces to
     $\eta_{j-1}\varepsilon \le 0$, contradicting $\eta_{j-1} > 0$ and $\varepsilon > 0$
     (`not_unshifted_shadowing_rhs_outside_nbhd`), and for $\varepsilon = 0$ the constant sequence
     $u_j = 2$ satisfies Lemma 10's step inequality with $A = [0, 1]$ while having cluster point
     $2 \notin A$ (`exists_clusterPt_outside_Icc_when_eps_eq_zero` in
     `Papers/arxiv_2503_02116/Convergence.lean`). `shadowing_descent_resettingEstimator` uses
     $V(\hat{\boldsymbol{P}}_{\mathrm{pr}}(j - 1))$ on the right-hand side and
     `clusterPt_mem_finiteIcc_of_step_descent` includes `0 < ε`.

## Source & Attribution

- **Title**: *Multi-Agent Fact Checking*
- **Author(s)**: Ashwin Verma, Soheil Mohajer, Behrouz Touri
- **Copyright**: Copyright © 2025 Ashwin Verma, Soheil Mohajer, Behrouz Touri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.02116 (`arXiv:2503.02116v1`); arXiv `math.OC` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Open Conjecture Disclosure**: Conjecture 3 (Section 4, characterizing the interior
  mean-field equilibrium set $\mathcal{E} = \{\boldsymbol{\pi}, \mathbf{1} - \boldsymbol{\pi},
  \frac{1}{2}\mathbf{1}\}$ for $n \ge 3$ and $\pi_i \in (0, 1) \setminus \{\frac{1}{2}\}$) is an
  unproved open conjecture in the source preprint. It is defined as a `Prop` in
  `Statistics.BinaryMixtureEMEquilibriumConjecture`
  (`PaperLib/Statistics/Clustering/BinaryMixtureEM.lean`), proved equivalent to the paper's
  interior equilibrium characterization in
  `binaryMixtureEMEquilibriumConjecture_iff_interiorEquilibriumSet`, and passed as an explicit
  hypothesis binder in `ae_tendsto_infDist_threePoint_union_boundary_of_conjecture`.
- **Statement Discrepancies**: Five minor statement discrepancies in `arXiv:2503.02116v1` (such as
  the compact-exhaustion condition on general truncation covers, which holds directly for the
  paper's explicit coordinate-band cover) are documented with compiling counterexamples and sharp
  repairs in `## Formalization Notes`.

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2503_02116` and are exported via
[`Papers/arxiv_2503_02116.lean`](Papers/arxiv_2503_02116/):

- [`Papers/arxiv_2503_02116/Model.lean`](Papers/arxiv_2503_02116/Model.lean): Verdict space `Verdict n`, open/closed/extended
  unit cubes and singly-extreme boundary faces (`openCube`, `boundarySetAt`, `boundarySet`,
  `extendedCube`, `smoothDomain`, Definition 1 & Figure 1), marginal verdict distribution
  `outputProb` / `outputPMF` / `outputMeasure` (Section 2 Properties (i)–(iii) & Eq. (19)), linear
  threshold estimator `linearThresholdEstimator` (Eq. (1)), multi-agent BSC stochastic process
  `IsBSCFactCheckingProcess`, and canonical infinite-product realization `canonicalBSCMeasure`.
- [`Papers/arxiv_2503_02116/MeanField.lean`](Papers/arxiv_2503_02116/MeanField.lean): Indistinguishable parameter set
  `indistinguishableSet` and its two-point characterization `indistinguishableSet_eq_pair` (Problem 1,
  Eq. (2), & Lemma 1), likelihood ratio `likelihoodRatio`, binary label estimator `labelEstimate`,
  online stochastic update field `stochasticUpdateField` and mean-field vector field `meanField`
  (Eqs. (3)–(10)), hyperbolic `cosh`/`tanh` identities (Lemma 3 & Eqs. (15)–(16)), unprojected
  online estimator `onlineEstimator`, pairwise agreement probability `agreementProb`, and
  equilibrium sets `interiorEquilibriumSet`, `boundaryEquilibriumSet`, `equilibriumSet` (Eq. (13)).
- [`Papers/arxiv_2503_02116/Lyapunov.lean`](Papers/arxiv_2503_02116/Lyapunov.lean): Discrete KL divergence Lyapunov function
  `lyapunovKL` and measure-level `InformationTheory.klDiv` correspondence (Definition 2 & Eq. (18)),
  interior gradient identity and strict Lyapunov decrease (Theorem 4), singly-extreme boundary KL
  values, mean-field coordinates, and boundary equilibrium characterization (Lemma 4 & Corollary 1),
  non-closedness of open-cube sublevel sets above `minBoundaryLyapunovLevel`, compact sublevel sets
  `sublevelSet` on `extendedCube`, compact `equilibriumSet`, and Sard empty-interior theorem
  `interior_closure_image_equilibriumSet_eq_empty` (Lemma 5).
- [`Papers/arxiv_2503_02116/MartingaleTruncation.lean`](Papers/arxiv_2503_02116/MartingaleTruncation.lean): Step-size
  assumption `IsStepSizeSeq` and supervised add-$\beta$ estimator recursion (Assumption 1 &
  Section 3.2), weak vs. expanding truncation covers (`IsWeakTruncationCover`,
  `IsExpandingTruncationCover`) and compact-exhaustion proof for `explicitTruncationSet`
  (Section 3.3), resetting estimator `resettingEstimator`, counter `resettingCounter`, and
  stochastic-approximation correction `resettingCorrection` (Section 3.4, Eqs. (11)–(12) & (17)),
  martingale difference and norm bounds (Lemma 2), almost-sure noise convergence
  `ae_mem_convergenceEvent` and `measure_convergenceEvent_eq_one` (Lemma 6, Eq. (20)), and the
  punctured-anchor counterexample without compact exhaustion.
- [`Papers/arxiv_2503_02116/Convergence.lean`](Papers/arxiv_2503_02116/Convergence.lean): Perturbed Lyapunov step descent and
  sublevel invariance (Lemma 8 & Theorem 6), finite resetting recurrence on `convergenceEvent` and
  almost surely (Lemma 7), asymptotic shadowing and finite-interval step-descent localization
  (Lemmas 9 & 10), deterministic trajectory convergence
  `tendsto_infDist_equilibriumSet_of_mem_convergenceEvent` (Theorem 5), main almost-sure convergence
  theorems `ae_tendsto_infDist_equilibriumSet` and
  `ae_tendsto_infDist_equilibriumSet_explicitTruncationSet` (Theorem 2), equivalence and conditional
  convergence under `Statistics.BinaryMixtureEMEquilibriumConjecture` (Conjecture 3), and the
  three-agent joint non-vacuity witness `joint_convergence_witness_three_agents`.

Reusable paper-independent foundations developed in `PaperLib/`:

- `PaperLib/Probability/StochasticApproximation/{StepDescent,LyapunovShadowing,ExpandingTruncation}.lean`:
  Chen's expanding-truncation recursion and Andrieu–Moulines–Priouret $C^1$ Lyapunov shadowing,
  sublevel stability, step-descent localization, and limit-set distance convergence.
- `PaperLib/Statistics/Clustering/BinaryMixtureEM.lean`: Symmetric two-component Bernoulli product
  mixture identifiability, population EM operator, sharpness counterexamples for $n = 2$ and
  $\pi_i = \frac{1}{2}$, and `Statistics.BinaryMixtureEMEquilibriumConjecture`.
