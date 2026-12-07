# Cross-Domain Lossy Compression via Constrained Minimum Entropy Coupling (`arXiv:2605.09833v1`)

Lean 4 formalization of the mathematical formulations, deterministic common-randomness reduction, and Bernoulli closed-form characterizations in **arXiv:2605.09833v1**, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This section records mathematical discrepancies identified in the compiled LaTeX source of **arXiv:2605.09833v1** (`main.tex`), together with compiled Lean 4 counterexamples and repaired characterizations under `Papers.arxiv_2605_09833`.

---

### 1. Theorem 2 & Appendix B (Lemma 1): Unconditional $p_U(2) = 0$ Restriction

- **Compiled location**: Section III.A.1, Theorem 2, and Appendix B (Lemma 1).
- **Note**: Lemma 1 claims that for any feasible four-mapping vector $p_U = (p_U(1), p_U(2), p_U(3), p_U(4))$ of the four-mapping Bernoulli MEC-B-R optimization problem in Appendix B (Eq. (6)), one may restrict without loss of optimality to $p_U(2) = 0$ by setting $\tilde{p}_U(1) = p_U(1) - p_U(2)$. When $p_U(1) < p_U(2)$ ($d < 0$), $\tilde{p}_U(1) < 0$ is not a valid probability. Because $F(d)$ is nonincreasing on $d \ge 0$ and nondecreasing on $d \le 0$, minimizing $F(d)$ over all feasible couplings requires maximizing $H_b(q_Y) - F(d)$ over both the positive branch ($p_U(2) = 0$, $d = \alpha_{\mathrm{pos}}$) and the symmetric negative branch ($p_U(1) = 0$, $d = -\alpha_{\mathrm{neg}}$).
- **Counterexample**: [`bernoulli_pos_branch_suboptimal_counterexample`](Papers/arxiv_2605_09833/BernoulliMEC.lean) exhibits $q_X = 1/5$, $q_Y = 3/10$ (matching Theorem 2's $0 < q_X, q_Y \le 1/2$ assumption and Figure 1), and $R = \frac{1}{20} H_b(1/5)$, where `bernMECBRPosClosedForm qX qY R < iMECBRBernoulli4 qX qY R`.
- **Formalization**: [`iMECBRBernoulli4_eq_max`](Papers/arxiv_2605_09833/BernoulliMEC.lean) and [`iMECBR_bernPMF_eq_max`](Papers/arxiv_2605_09833/BernoulliMEC.lean) establish the global closed form $\max(I_{\mathrm{pos}}, I_{\mathrm{neg}})$ for all $0 < q_X < 1$, $0 \le q_Y \le 1$, and $R \ge 0$, while [`iMECBR_bernPMF_eq_posClosedForm_of_large_rate`](Papers/arxiv_2605_09833/BernoulliMEC.lean) proves Theorem 2's stated formula holds in the high-rate regime $R \ge H_b(q_X) \min\{q_Y/q_X, (1 - q_Y)/(1 - q_X)\}$.

---

### 2. Section III.B (Definition 2) vs. Appendix C: $H(S \mid Y)$ vs. $H(S \mid Y, U)$

- **Compiled location**: Section III.B, Definition 2 (Eq. (5)), vs. Appendix C (proof of Theorem 3, leading to Eq. (10)).
- **Note**: Definition 2 (Eq. (5)) imposes the unconditioned constraint $H(S \mid Y) \le C$ (`MECBRCFeasible` / `iMECBRC`), whereas Appendix C computes $\sum_{u \in \mathcal{U}} p_U(u)\, H(S \mid f_u(X))$, which equals the common-randomness-conditioned conditional entropy $H(S \mid Y, U) \le C$ (`MECBRCCondUFeasible` / `iMECBRCCondU`). Because conditioning reduces entropy, $H(S \mid Y, U) < H(S \mid Y)$ can hold strictly whenever $Y$ alone does not determine $U$, yielding both strict coupling separation and strict optimal-value separation $\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R\text{-}C}} < \mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R\text{-}C}}^{(U)}$ across active budgets $H_b(q_{S_1}) < C < H_b(m)$.
- **Counterexamples**:
  - [`condEntropy_S_given_Y_strictly_gt_given_YU_counterexample`](Papers/arxiv_2605_09833/ClassificationCounterexamples.lean) constructs a four-mapping coupling on `Fin 4 × Bool × Bool × Bool` at $q_X = 1/2$, $q_Y = 1/2$, $q_{S_1} = 1/4$, $R = 1$, $C = H_b(1/4)$, and $p = (1/2, 1/2, 0, 0)$ where $H(S \mid Y, U) = H_b(1/4) \le C$ (`MECBRCCondUFeasible`) while $H(S \mid Y) = \log 2 > H_b(1/4)$ (`¬MECBRCFeasible`).
  - [`iMECBRC_strictly_lt_iMECBRCCondU_pos_counterexample`](Papers/arxiv_2605_09833/ClassificationCounterexamples.lean) proves strictly positive optimal-value separation $0 < \mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R\text{-}C}} < \mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R\text{-}C}}^{(U)}$ in the active regime $H_b(q_{S_1}) < C < H_b(m)$ under all standing assumptions at $(q_X, q_Y, q_{S_1}) = (1/5, 1/5, 1/5)$, $R = \frac{1}{3} H_b(1/5)$, and $C = 123/200$, where the positive branch ($d = 1/3$) satisfies $H(S \mid Y) \le C$ while the strictly higher-mutual-information negative branch ($d = -1/4$) fails $H(S \mid Y) \le C$ yet satisfies $H(S \mid Y, U) \le C$.
  - [`eq_MEC_B_R_C_both_active_positive_counterexample`](Papers/arxiv_2605_09833/ClassificationCounterexamples.lean) proves a boundary separation at $(3/10, 1/2, 1/10)$, $R = H_b(3/10)$, $C = \frac{4}{5} H_b(1/10) + \frac{1}{5} H_b(33/50)$ where `iMECBRC = 0 < iMECBRCCondU`.
- **Adjusted formulations**:
  - For `iMECBRCCondU` (Appendix C's relaxation, Eq. (10)): [`iMECBRC_le_iMECBRCCondU`](Papers/arxiv_2605_09833/ClassificationFormulation.lean), [`iMECBRCCondU_bernPMF_eq_iMECBRCBernoulli4`](Papers/arxiv_2605_09833/ClassificationReduction.lean), [`iMECBRC_bernPMF_le_iMECBRCBernoulli4`](Papers/arxiv_2605_09833/ClassificationReduction.lean), and [`iMECBRCCondU_bernPMF_eq_exactClosedForm`](Papers/arxiv_2605_09833/ClassificationClosedForm.lean) give the exact characterization across all regimes.
  - For Definition 2 (Eq. (5)) / Theorem 3's true `iMECBRC` ($H(S \mid Y) \le C$): [`iMECBRC_bernPMF_eq_iMECBRCBernoulli4Uncond`](Papers/arxiv_2605_09833/ClassificationUncondClosedForm.lean) reduces `iMECBRC` to the exact four-mapping program with nonlinear constraint `bernCondEntropySY qX qY qS1 (p 0 - p 1) ≤ C`, and [`iMECBRC_bernPMF_eq_exactClosedForm`](Papers/arxiv_2605_09833/ClassificationUncondClosedForm.lean) proves the exact all-regime closed form across all $0 < q_X < 1$, $0 \le q_Y, q_{S_1} \le 1$, and $R, C \in \mathbb{R}$ (together with high-budget reductions [`iMECBRC_bernPMF_eq_iMECBR_of_entropy_le`](Papers/arxiv_2605_09833/ClassificationClosedForm.lean) and [`iMECBRC_bernPMF_eq_posClosedForm_of_large_rate_and_budget`](Papers/arxiv_2605_09833/ClassificationClosedForm.lean)).

---

### 3. Theorem 3 / Eq. (4) (Branches 1–2): Overlapping Guards Without Selection Maximum

- **Compiled location**: Section III.B.1, Theorem 3 / Eq. (4) (Branches 1–2), and Appendix C, Part I Case 1 and Part II Case 1.
- **Note**: At low rates where $R \le H_b(q_X) \min\{q_Y/q_X, (1 - q_Y)/(1 - q_X)\}$ and $R \le H_b(q_X) \min\{q_Y/(1 - q_X), (1 - q_Y)/q_X\}$ both hold alongside $\frac{R(H_b(q_{S_1}) - H_b(m))}{H_b(q_X)} + H_b(m) < C < H_b(m)$, the guards of Branches 1 and 2 are simultaneously satisfied with distinct objective values, and the negative branch (Branch 2) can strictly outperform Branch 1.
- **Counterexample**: [`eq_MEC_B_R_C_branch1_suboptimal_counterexample`](Papers/arxiv_2605_09833/ClassificationCounterexamples.lean) at $(q_X, q_Y, q_{S_1}) = (1/5, 3/10, 1/100)$, $R = \frac{1}{20} H_b(1/5)$, and $C = \frac{1}{2}(H(S \mid Y)_{d=-1/20} + H_b(m))$ proves that both Branch 1 and Branch 2 strict guards hold simultaneously while `branch1Val` strictly underestimates both `iMECBRCBernoulli4` and `iMECBRC`.

---

### 4. Theorem 3 / Eq. (4) (Branches 3–4) & Appendix C (Case 2): Sign Reversal and Suboptimal Value

- **Compiled location**: Section III.B.1, Theorem 3 / Eq. (4) (Branches 3–4), and Appendix C, Part I Case 2 and Part II Case 2.
- **Note**:
  1. **Sign reversal**: Rewriting $H_b(q_X) \frac{C - H_b(m)}{H_b(q_{S_1}) - H_b(m)} < R$ by multiplying by the negative quantity $H_b(q_{S_1}) - H_b(m) < 0$ flips `<` to `>`, giving $C > \frac{R(H_b(q_{S_1}) - H_b(m))}{H_b(q_X)} + H_b(m)$. Branches 3–4 of Eq. (4) and Appendix C (Part I Case 2 and Part II Case 2) print the unflipped inequality $C \le \dots$ / $C < \dots$, under whose strict satisfaction $a_{\min}(C) > R / H_b(q_X)$, rendering both Appendix C's four-mapping program (Eq. (10)) and `MECBRCFeasible` infeasible (`iMECBRCBernoulli4 = 0`, `iMECBRC = 0`) while Branches 3–4 evaluate to a strictly positive quantity.
  2. **Suboptimal branch evaluation**: Even after reversing the sign to the intended condition $H_b(q_X) a_{\min}(C) < R$, the classification constraint Eq. (13) gives a lower bound $a \ge a_{\min}(C)$, whereas minimizing $F(d)$ drives $|d|$ upward toward $\alpha_{\mathrm{pos},\max}$ / $\alpha_{\mathrm{neg},\max}$ rather than downward to $a_{\min}(C)$. Thus setting $|d| = a_{\min}(C)$ in Case 2 / Branches 3–4 strictly underestimates both `iMECBRCBernoulli4` and `iMECBRC`.
- **Counterexamples**:
  - [`eq_MEC_B_R_C_branch3_printed_guard_infeasible`](Papers/arxiv_2605_09833/ClassificationCounterexamples.lean) at $(1/2, 1/4, 1/4)$, $R = \frac{1}{8} H_b(1/2)$, $C = \frac{3}{4} H_b(1/2) + \frac{1}{4} H_b(1/4)$ proves every printed strict guard of Branches 3 and 4 holds, yet both `BernMECBRC4Feasible` and `MECBRCFeasible` are empty (`iMECBRCBernoulli4 = 0`, `iMECBRC = 0 < branch3Val = branch4Val`).
  - [`eq_MEC_B_R_C_branch3_suboptimal_counterexample`](Papers/arxiv_2605_09833/ClassificationCounterexamples.lean) at $(1/2, 1/4, 1/4)$, $R = \frac{1}{2} H_b(1/2)$, $C = \frac{3}{4} H_b(1/2) + \frac{1}{4} H_b(1/4)$ proves the sign-corrected Case 2 inequalities hold strictly, yet `branch3Val` and `branch4Val` strictly underestimate both `iMECBRCBernoulli4` and `iMECBRC`.

---

### 5. Theorem 3 / Eq. (4) (Branch 5) & Appendix C (Part II Case 4): Empty Guard and Missing $H_b(q_Y)$

- **Compiled location**: Section III.B.1, Theorem 3 / Eq. (4) (Branch 5), and Appendix C, Part II Case 4.
- **Note**:
  1. Since $q_S = q_X + q_{S_1} - 2 q_X q_{S_1} = 1 - m$, symmetry of binary entropy gives $H_b(q_S) = H_b(m)$ identically, so Branch 5's printed guard $H_b(q_S) < C < H_b(m)$ is always empty (the unconstrained high-budget condition is $C \ge H_b(m)$).
  2. In Appendix C, Part II Case 4, the printed expression omits the leading $H_b(q_Y)$ term and has `+` instead of `-`, evaluating to $H(Y \mid X)$ instead of $H_b(q_Y) - H(Y \mid X)$.
- **Counterexamples**: [`eq_MEC_B_R_C_branch5_guard_empty`](Papers/arxiv_2605_09833/ClassificationCounterexamples.lean) proves the Branch 5 guard is empty for all $q_X, q_{S_1}, C \in \mathbb{R}$, and [`appendix_c_part2_case4_missing_Hb_qY_counterexample`](Papers/arxiv_2605_09833/ClassificationCounterexamples.lean) evaluates $(1/2, 1/2, 1/4, R = 1, C = 1)$ where Part II Case 4 yields $0 < \log 2$ strictly below both `iMECBRCBernoulli4` and `iMECBRC`.

---

### 6. Theorem 3 / Eq. (4) & Appendix C: Missing Intermediate Regime with Both $p_0 > 0$ and $p_1 > 0$

- **Compiled location**: Section III.B.1, Theorem 3 / Eq. (4), and Appendix C (Part I and Part II).
- **Note**: Appendix C enforces $p_U(2) = 0$ in Part I and $p_U(1) = 0$ in Part II, and Eq. (4) contains no branch covering $C < H_b(m)$ when $a_{\min}(C) > \max(\alpha_{\mathrm{pos},\max}, \alpha_{\mathrm{neg},\max})$ while $a_{\min}(C) \le \min(1, R / H_b(q_X))$ and at least one branch interval (`bernClassPosFeasible` / `bernClassNegFeasible`) is nonempty. In this regime for `iMECBRCCondU`, any feasible coupling must satisfy both $p_0 > 0$ and $p_1 > 0$ because reducing $a = p_0 + p_1$ to $|p_0 - p_1|$ violates $a \ge a_{\min}(C)$. Conversely, for Definition 2's unconditioned constraint $H(S \mid Y) \le C$ (`iMECBRC`), `bernCondEntropySY` depends only on $d = p_0 - p_1$, so reduction to $p_1 = 0$ or $p_0 = 0$ always preserves feasibility.
- **Counterexample**: [`eq_MEC_B_R_C_both_active_positive_counterexample`](Papers/arxiv_2605_09833/ClassificationCounterexamples.lean) at $(q_X, q_Y, q_{S_1}) = (3/10, 1/2, 1/10)$, $R = H_b(3/10)$, and $C = \frac{4}{5} H_b(1/10) + \frac{1}{5} H_b(33/50)$ proves $a_{\min}(C) = 4/5 > 5/7 = \alpha_{\mathrm{pos},\max} = \alpha_{\mathrm{neg},\max}$, `∀ p, BernMECBRC4Feasible ... p → 0 < p 0 ∧ 0 < p 1`, `0 < iMECBRCBernoulli4 = H_b(1/2) - F(1/2)`, and `iMECBRC = 0 < iMECBRCCondU`.
- **Adjusted formulations**: [`bernMECBRCExactClosedForm`](Papers/arxiv_2605_09833/ClassificationClosedForm.lean) (`iMECBRCCondU_bernPMF_eq_exactClosedForm`) gives the exact all-regime closed form for `iMECBRCCondU`, and [`bernMECBRCUncondClosedForm`](Papers/arxiv_2605_09833/ClassificationUncondClosedForm.lean) (`iMECBRC_bernPMF_eq_exactClosedForm`) gives the exact all-regime closed form for Definition 2's `iMECBRC`.

## Source & Attribution

- **Title**: *Cross-Domain Lossy Compression via Constrained Minimum Entropy Coupling*
- **Author(s)**: Nam Nguyen, Hassan Tavakoli, An Vuong, Thinh Nguyen, Bella Bose
- **Copyright**: Copyright © 2026 Nam Nguyen, Hassan Tavakoli, An Vuong, Thinh Nguyen, Bella Bose (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.09833 (`arXiv:2605.09833v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancy Notes

- **Formalized scope**: All mathematical definitions, lemmas, theorems, and appendix proofs in Sections II–III and Appendices A–C of `main.tex` (`arXiv:2605.09833v1`), formulated over finite discrete alphabets (`[Fintype]`, `PMF`) and bridged to `ProbabilityTheory.bernoulliMeasure`, `Real.binEntropy`, and `InformationTheory` carriers (`binarySymmetricChannel`, `condEntropyReal`, `mutualInfo`, `pmfShannonEntropyReal`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source statement discrepancies (detailed in `## Formalization Notes`)**:
  - In Theorem 2 / Appendix B, Lemma 1 restricts to $p_U(2) = 0$ ($p_U(1) \ge p_U(2)$), which leaves out the symmetric $d < 0$ ($p_U(1) = 0$) branch at low rates (`bernoulli_pos_branch_suboptimal_counterexample`). The formalization proves both the exact global closed form `iMECBR_bernPMF_eq_max` ($\max(I_{\mathrm{pos}}, I_{\mathrm{neg}})$) and Theorem 2's stated formula in the sufficient high-rate regime (`iMECBR_bernPMF_eq_posClosedForm_of_large_rate`).
  - In Section III.B / Theorem 3 / Appendix C, Definition 2 (Eq. (5)) imposes $H(S \mid Y) \le C$ (`iMECBRC`) whereas Appendix C analyzes the $U$-conditioned relaxation $H(S \mid Y, U) \le C$ (`iMECBRCCondU`, Eq. (10)), and the five-branch piecewise expression in Eq. (4) has overlapping/sign-inverted/empty branch guards and omits the intermediate regime where $a_{\min}(C) > \max(\alpha_{\mathrm{pos},\max}, \alpha_{\mathrm{neg},\max})$ forces both $p_0, p_1 > 0$. The formalization establishes `iMECBRC_le_iMECBRCCondU`, strict optimal-value separation `iMECBRC < iMECBRCCondU` (`iMECBRC_strictly_lt_iMECBRCCondU_pos_counterexample`, `eq_MEC_B_R_C_both_active_positive_counterexample`), the exact all-regime closed form for `iMECBRCCondU` (`iMECBRCCondU_bernPMF_eq_exactClosedForm`), the exact all-regime closed form for Definition 2's `iMECBRC` (`iMECBRC_bernPMF_eq_exactClosedForm`, covering active budgets $C < H_b(m)$ via `bernCondEntropySY`), high-budget/large-rate equivalences (`iMECBRC_bernPMF_eq_iMECBR_of_entropy_le`, `iMECBRC_bernPMF_eq_posClosedForm_of_large_rate_and_budget`), and formal counterexamples documenting every discrepancy against both `iMECBRCBernoulli4` and `iMECBRC` (`ClassificationCounterexamples.lean`, `## Formalization Notes`).
- **Out of scope**: Sections IV–V describe neural architectures (stochastic autoencoder, universal quantization, WGAN training) and empirical experiments on MNIST and SVHN and contain no mathematical theorems.

## Module Structure

| Module | Paper Section / Appendix | Key Declarations |
|:--- |:--- |:--- |
| [ProblemFormulation.lean](Papers/arxiv_2605_09833/ProblemFormulation.lean) | Sections II, III.A (Definition 1, Eqs. (1)–(2)) | `pmfMutualInfo`, `pmfCondEntropy`, `IsMarkovChainPMF`, `MECBFeasible`, `iMECB`, `IsInM`, `MECBRFeasible`, `iMECBR`, `IsInQ`, `MECBRDetFeasible`, `iMECBRDet`, `iMECB_le_iMECBR`, `bernPMF` |
| [DeterministicReduction.lean](Papers/arxiv_2605_09833/DeterministicReduction.lean) | Section III.A (Theorem 1, Eq. (3)), Appendix A | `functionalSeedPMF`, `functional_representation_splitting`, `mecbrFeasible_of_mecbrDetFeasible`, `iMECBRDet_le_iMECBR`, `iMECBR_le_iMECBRDet`, `iMECBR_eq_iMECBRDet` |
| [BernoulliMEC.lean](Papers/arxiv_2605_09833/BernoulliMEC.lean) | Section III.A.1 (Theorem 2), Appendix B (Lemma 1, Eq. (6)) | `bernDetMap`, `boolFunToFin4`, `BernMECBR4Feasible`, `iMECBRBernoulli4`, `iMECBR_bernPMF_eq_iMECBRBernoulli4`, `bernF`, `hasDerivAt_bernF`, `bernF_antitoneOn_nonneg`, `bernF_monotoneOn_nonpos`, `bernMECBR4_reduce_p2_zero`, `bernMECBR4_reduce_p1_zero`, `iMECBR_bernPMF_eq_max`, `iMECBR_bernPMF_eq_posClosedForm_of_large_rate`, `bernoulli_pos_branch_suboptimal_counterexample` |
| [ClassificationFormulation.lean](Papers/arxiv_2605_09833/ClassificationFormulation.lean) | Section III.B (Definition 2, Eq. (5)), Section III.B.1 (Theorem 3 bound), Appendix C (Lemma 2) | `extendWithLabel`, `MECBRCFeasible`, `iMECBRC`, `MECBRCCondUFeasible`, `iMECBRCCondU`, `iMECBRC_le_iMECBRCCondU`, `bscMarginalProb`, `bernClassificationM`, `MECBRCFeasible_imp_binEntropy_le`, `bernEntropy_m_ge_binEntropy_qS1`, `bernEntropy_m_eq_binEntropy_qS1_iff` |
| [ClassificationReduction.lean](Papers/arxiv_2605_09833/ClassificationReduction.lean) | Appendix C (Eq. (10) reduction) | `BernMECBRC4Feasible`, `iMECBRCBernoulli4`, `bern4DetCoupling`, `bern4DetCoupling_mecbrFeasible`, `bern4DetCoupling_condUFeasible`, `bern_mecbr_reduce_to_four`, `iMECBRCCondU_bernPMF_eq_iMECBRCBernoulli4`, `iMECBRC_bernPMF_le_iMECBRCBernoulli4` |
| [ClassificationClosedForm.lean](Papers/arxiv_2605_09833/ClassificationClosedForm.lean) | Section III.B.1 (Theorem 3, Eq. (4)), Appendix C (`iMECBRCCondU` & high-budget) | `bernClassAlphaMin`, `bernClassAlphaPosMax`, `bernClassAlphaNegMax`, `bernClassPosOptD`, `bernClassNegOptE`, `bernMECBRCExactClosedForm`, `iMECBRCBernoulli4_eq_exactClosedForm`, `iMECBRCCondU_bernPMF_eq_exactClosedForm`, `iMECBRC_bernPMF_eq_iMECBR_of_entropy_le`, `iMECBRC_bernPMF_eq_posClosedForm_of_large_rate_and_budget` |
| [ClassificationUncondClosedForm.lean](Papers/arxiv_2605_09833/ClassificationUncondClosedForm.lean) | Section III.B & III.B.1 (Definition 2 / Theorem 3 exact `iMECBRC` across all regimes) | `bernCondEntropySY`, `pmfCondEntropy_SY_bern4DetCoupling`, `BernMECBRC4UncondFeasible`, `iMECBRCBernoulli4Uncond`, `iMECBRC_bernPMF_eq_iMECBRCBernoulli4Uncond`, `bernCondEntropySY_antitoneOn_nonneg`, `bernCondEntropySY_monotoneOn_nonpos`, `bernMECBRCUncondClosedForm`, `iMECBRC_bernPMF_eq_exactClosedForm` |
| [ClassificationCounterexamples.lean](Papers/arxiv_2605_09833/ClassificationCounterexamples.lean) | Section III.B, Eq. (4), Appendix C | `condEntropy_S_given_Y_strictly_gt_given_YU_counterexample`, `iMECBRC_strictly_lt_iMECBRCCondU_pos_counterexample`, `eq_MEC_B_R_C_branch1_suboptimal_counterexample`, `eq_MEC_B_R_C_branch3_printed_guard_infeasible`, `eq_MEC_B_R_C_branch3_suboptimal_counterexample`, `eq_MEC_B_R_C_branch5_guard_empty`, `appendix_c_part2_case4_missing_Hb_qY_counterexample`, `eq_MEC_B_R_C_both_active_positive_counterexample` |
| [../arxiv_2605_09833.lean](Papers/arxiv_2605_09833/) | Public module re-exporting all submodules | Re-exports `ProblemFormulation`, `DeterministicReduction`, `BernoulliMEC`, `ClassificationFormulation`, `ClassificationReduction`, `ClassificationClosedForm`, `ClassificationUncondClosedForm`, `ClassificationCounterexamples` |
