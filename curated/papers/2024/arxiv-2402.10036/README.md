# Predictive Linear Online Tracking for Unknown Targets (`arXiv:2402.10036v1`)

Lean 4 formalization of the mathematical definitions, algorithms, intermediate lemmas, and
regret theorems of *Predictive Linear Online Tracking for Unknown Targets* (`arXiv:2402.10036v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Initial memory window**: `HasBoundedTarget` covers $-p \le t \le T$ and
  `HasBoundedMultiStep` includes $t = -1$ ($1 \le k \le T + 1$), matching the known initial
  regressor $z_{-1}$ (`formulation.tex:6`) and the first $t = k - 1$ step of Algorithm 1.
- **Discrepancies and repairs**: Seven mathematical statement/proof discrepancies in
  `arXiv:2402.10036v1` (affecting Proposition B.1, Appendix B.2, Lemma 4.4, Lemma D.2,
  Theorem D.1 at $T=0$, Theorem 4.5, Lemma C.3 and its Theorem 4.1 invocation, and Corollary 4.2)
  are recorded below with formal counterexamples and sharp amended theorems.

All references below target `arXiv:2402.10036v1` (the source archive).
Every discrepancy listed below is witnessed by a compiling formal counterexample on canonical
`Matrix` / `Fin` types under all standing and local assumptions of the paper in
`Papers/arxiv_2402_10036/Counterexamples.lean` and paired with its amended theorem.

1. **Proposition B.1 (Appendix B.1, `sections/appendices/extra_information.tex:73`;
   also Section 2.2, `sections/formulation.tex:104`) — decay rate interval $\rho \in (0, 1)$ vs. $[0, 1)$**:
   - *Literal claim*: $\rho = \sqrt{1 - \lambda_{\min}(Q) / \lambda_{\max}(X)} \in (0, 1)$.
   - *Discrepancy*: Under `IsWellPosedLQT` (Assumption 2.3), deadbeat systems with $A = 0$ can
     satisfy $\lambda_{\min}(Q) = \lambda_{\max}(X)$, giving $\rho = 0$.
   - *Counterexample*: `counterexample_propRho_not_pos` (`Counterexamples.lean`) exhibits
     $A = 0, B = Q = R = X = 1$ on `Fin 1`, where $\rho = 0 \notin (0, 1)$.
   - *Repair*: `propRho_mem_Ico` proves $\rho \in [0, 1)$ sharply, and `propRho_pos_iff` proves
     $0 < \rho \iff \lambda_{\min}(Q) < \lambda_{\max}(X)$ (`LQTProperties.lean`). In Corollary 4.2,
     `tunedHorizon` handles $\rho = 0$ separately ($W = 1$).

2. **Appendix B.2 (`sections/appendices/extra_information.tex:102`) — converse disturbance
   recursion sign**:
   - *Literal claim*: After setting $w_t = A r_t - r_{t+1}$ (`extra_information.tex:94`), the
     converse construction writes $r_t = w_{t-1} - A r_{t-1}$ with $r_0 = 0$.
   - *Discrepancy*: Solving $w_t = A r_t - r_{t+1}$ for $r_{t+1}$ gives $r_{t+1} = A r_t - w_t$
     (equivalently $r_t = A r_{t-1} - w_{t-1}$); using $w_{t-1} - A r_{t-1}$ flips the sign of
     $A r_t - r_{t+1}$ and alters the LQT tracking objective.
   - *Counterexample*: `counterexample_disturbedLQR_converse_sign` (`Counterexamples.lean`) checks
     $A = 1, w_t = 1$ at $t = 0$: $A r_0 - r_1 = -w_0 \neq w_0$ and the LQT vs. disturbed-LQR
     costs differ ($1 \neq 5$).
   - *Repair*: `disturbedLQRCost_eq_lqtCost` (`LQTProperties.lean`) establishes exact equivalence
     using `targetOfDisturbance` ($r_0 = 0, r_{t+1} = A r_t - w_t$).

3. **Lemma 4.4 (Section 4, `sections/regret_analysis.tex:40-44`) — feedforward
   sign and horizon truncation**:
   - *Literal claim*: For $u_t^\pi = -K(x_t - r_t) + \hat{q}_t$,
     $\mathcal{R}(\pi) = \sum_{t=0}^{T-1} \|\hat{q}_t - q_t(r_{t:W})\|_{R + B^\top X B}^2$.
   - *Discrepancy*: Both the optimal law (Eq. (7), `formulation.tex:87`) and
     Algorithm 2 (Eq. (13), `algorithm.tex:70`, `proofs.tex:373, 384`) use
     $u_t^\pi = -K(x_t - r_t) - \hat{q}_t$, and the comparison feedforward in the regret identity
     is the full-horizon $q_t(r_{t:T})$ (`proofs.tex:384`), not $q_t(r_{t:W})$.
   - *Counterexample*: `counterexample_pdl_sign_and_truncation` (`Counterexamples.lean`) shows
     (a) a causal policy using $+\hat{q}_t$ with $\hat{q}_t = q_t(r_{t:T})$ has
     `dynamicRegret = 4` despite zero feedforward difference, and (b) at $W = 1, T = 2$,
     $q_0(r_{0:1}) = 0 \neq -\frac{2}{9} = q_0(r_{0:2})$.
   - *Repair*: `performance_difference_lemma` (`LQTProperties.lean`) formalizes the exact
     identity for $u_t^\pi = -K(x_t - r_t) - \hat{q}_t$ against `optimalFeedforward` $q_t(r_{t:T})$.
     (In addition, Algorithm 2 line 88 `algorithm.tex:88` writes $r_{t+k-1|t} = 0$ when $t+k > T$
     while the accompanying prose on `algorithm.tex:98` clarifies $r_{t+k|t} = 0$, and
     `proofs.tex:373` writes $\min\{t+W-1, T\}$ while `proofs.tex:396` matches the upper index
     $T - 1$.)

4. **Lemma D.2 (Appendix D.1, `sections/appendices/proofs.tex:226`) —
   $\sqrt{p}$ vs. $\sqrt{n}$ rank factor**:
   - *Literal claim*: The variation term carries coefficient
     $4\sqrt{p} M (\varepsilon + p D_r^2 / (1 - \gamma))$.
   - *Discrepancy*: The proof (`proofs.tex:243-245`) bounds
     $\|\hat{S}_{t+1} - S_{t+1}\|_F \le \sqrt{\mathrm{rank}(\hat{S}_{t+1} - S_{t+1})} \cdot 2M
     \le 2\sqrt{n} M$ (the row dimension is $n$, matching $\beta_1$ in Theorem D.1), which cannot
     in general be replaced by $\sqrt{p}$ when $n > p$.
   - *Counterexample*: `counterexample_lemmaD2_sqrt_p` (`Counterexamples.lean`) constructs an
     explicit instance with $n = 16, p = 1, T = 1, M = D_r = 1, \varepsilon = 10, \gamma = 3/4$
     where the literal $4\sqrt{p}$ RHS equals $-32 < 0$ while the LHS trace term equals $0$.
   - *Repair*: `rls_gradient_inner_product_le` (`PredictionRegret.lean`) proves the bound with the
     proof's $4\sqrt{n} M (\varepsilon + p D_r^2 / (1 - \gamma))$ factor.

5. **Theorem D.1 (Appendix D.1, `sections/appendices/proofs.tex:196`) at $T = 0$ and
   Theorem 4.5 (Section 4, `sections/regret_analysis.tex:58`,
   `sections/appendices/proofs.tex:358`) — squared-loss normalization, $(T + 1)$ factor, and
   multi-step path length**:
   - *Literal claim*: (a) Theorem D.1 asserts the bound with $\beta_2 T \log(1/\gamma)$ for all
     $T \ge 0$ (`proofs.tex:219` simplifies $T + 1 \le 2T$); (b) Theorem 4.5 defines
     $\mathcal{R}_{\mathrm{pred}}^{(k)}$ without the $\frac{1}{2}$ factor of Theorem D.1 yet keeps
     $\beta_1, \beta_4$ from the Appendix D.1 definitions (`regret_analysis.tex:58`,
     `proofs.tex:358`), omits $+1$ in $\beta_2 (T + 1) \log(1/\gamma)$ (`regret_analysis.tex:58`),
     and states the variation term using the operator-norm path length $V_T^k$ summed over
     $t = k, \dots, T - k$.
   - *Discrepancies*:
     - At $T = 0$, $T + 1 \le 2T$ fails ($1 \nleq 0$), leaving the initial step loss uncounted.
     - Dropping $\frac{1}{2}$ from $\mathcal{R}_{\mathrm{pred}}^{(k)}$ multiplies the Theorem D.1
       RHS by $2$: $\beta_2, \beta_3$ cancel the $\frac{1}{2}$ from Lemma D.5, $\beta_1$ doubles
       to $2\beta_1$ (`proofs.tex:495` already inserts this factor of $2$), and the first term
       $2\gamma\varepsilon n M^2$ of $\beta_4$ doubles to $4\gamma\varepsilon n M^2$
       (`rlsBeta4Repaired`). At $k = 1$, $T + 2 - k = T + 1$, so $T + 1$ cannot be replaced by $T$.
     - The proof of Theorem 4.5 sums per-learner one-step RLS bounds (Theorem D.1) over the $k$
       interleaved learners, each contributing a Frobenius-norm path length starting from the
       initial step $t = k - 1$; accordingly, the proof naturally produces the Frobenius-norm
       multi-step path length summed over $t = k - 1, \dots, T - k$ (`multiStepPathLengthFrob`)
       rather than the operator-norm $V_T^k$ over $t = k, \dots, T - k$.
   - *Counterexamples*: `counterexample_thmD1_T_zero` refutes Theorem D.1 at $T = 0$;
     `counterexample_thm45_beta4_unnormalized` refutes literal Theorem 4.5 with `rlsBeta4` at
     $n = p = k = M = D_r = 1, \varepsilon = 1000, T = 10000, \gamma = 1 - 10^{-8}$ ($V_T = 0$),
     even with $T + 1$ in the $\beta_2$ term (`Counterexamples.lean`).
   - *Repairs*: `rls_oneStep_regret_sharp` (valid for all $T \ge 0$ with $T + 1$) and
     `rls_oneStep_regret_le` (for $1 \le T$) in `PredictionRegret.lean`;
     `ar_prediction_regret_le` (using $2\beta_1$, $T + 1$, `rlsBeta4Repaired`, and
     `multiStepPathLengthFrob` in Frobenius norm over $t = k - 1, \dots, T - k$) and
     `ar_prediction_regret_le_of_two_le_k` (recovering $\beta_2 T \log(1/\gamma)$ when $k \ge 2$).

6. **Lemma C.3 proof (`sections/appendices/proofs.tex:124-128, 139, 147`) and Theorem 4.1
   (`sections/regret_analysis.tex:66`, `sections/appendices/proofs.tex:493`, and the Appendix E
   $\alpha_i$ definitions) — omitted leading $S_{t+k+1} - S_{t+k}$ summand and $M^2$ vs.
   $\max(M, 1)^2$**:
   - *Literal claims*: (a) The proof of Lemma C.3 sums only $j = k, \dots, 2$ (`proofs.tex:139,
     147`), omitting the $j = k + 1$ leading term
     $\mathcal{B}^\top (\mathcal{A}_{t+k+1} - \mathcal{A}_{t+k}) \Phi_{t+k|t+1}$ ($S_{t+k+1} -
     S_{t+k}$, the sole summand at $k = 1$, where $\sum_{j=2}^k$ is empty);
     (b) when citing Lemma C.3, `regret_analysis.tex:66` and `proofs.tex:493` write
     $V_T^k \le \sqrt{p} k^2 M^2 V_T$ instead of $\tilde{M}^2 = \max(M, 1)^2$ (and the Appendix E
     $\alpha_i$ definitions propagate $4 c_0^2 \|\Sigma\| \beta_1 \sqrt{p} M^2$ without the factor
     of $2$ from unnormalized $\beta_1$ or $\max(M, 1)^2$).
   - *Counterexamples*: `counterexample_lemmaC3_proof_missing_j1` exhibits $k = 1, t = -1$ where the
     $\sum_{j=2}^k \|S_{t+j} - S_{t+j-1}\|$ sum vanishes while $\|\Delta_{1,-1}\| = 1$;
     `counterexample_perturbation_without_max_one` exhibits $M = 1/2, k = 1, T = 2$ violating
     $V_T^1 \le \sqrt{p} \cdot 1^2 M^2 V_T$ (`Counterexamples.lean`).
   - *Repairs*: `multiStepPathLengthFrob_le` and `multiStepPathLengthOp_le` (`Autoregressive.lean`)
     retain all $k$ telescoping terms and $\max(M, 1)^2$; `plot_dynamic_regret_le`
     (`ControlRegret.lean`) uses `plotAlpha2Repaired` and `plotAlpha5Repaired`.

7. **Corollary 4.2 (Section 4, `sections/regret_analysis.tex:26`,
   `sections/appendices/proofs.tex:517, 528`) — forgetting-factor dimension normalization and
   $\min$ vs. $\max$**:
   - *Literal claims*: $\gamma = 1 - \sqrt{\frac{\max\{V_T, \log^2 T / T\}}{4 M T}}$, justified by
     $V_T \le 2MT$ (`proofs.tex:528`), and
     $\frac{V_T}{1 - \gamma} = \sqrt{4M} \min\{\sqrt{V_T T}, \log T\}$ (`proofs.tex:517`).
   - *Discrepancies*: Since $\|S\|_F \le \sqrt{n} \|S\|$, the Frobenius path length satisfies
     $V_T \le 2\sqrt{n} M T$ (`dynamicsPathLength_le`), so for $n \ge 4$ the denominator $4MT$ can
     make $\gamma \le 0$ ($\gamma < 0$ for $n \ge 5$). Moreover, replacing $V_T$ in the numerator of
     $V_T / (1 - \gamma)$ by $\max\{V_T, \log^2 T / T\}$ yields $\sqrt{4M} \max\{\sqrt{V_T T}, \log T\}$,
     not $\min$. Finally, the horizon $W$ must be rounded up to an integer (`Nat.ceil`) and
     guarded at $\rho = 0$.
   - *Counterexamples*: `counterexample_corollary_forgetting_nonpositive` ($n = 4, \gamma \le 0$),
     `counterexample_corollary_forgetting_neg` ($n = 5, \gamma < 0$), and
     `counterexample_corollary_min_vs_max` ($M = 1, T = 4, V_T = 1$: $4 > 2 \log 4$)
     (`Counterexamples.lean`).
   - *Repairs*: `tunedHorizon`, `tunedForgettingFactor` (with $4\sqrt{n} M T$),
     `plot_tuned_regret_bound`, `plot_tuned_regret_asymptotic`, and
     `plot_tuned_regret_bound_wellPosed` (`ControlRegret.lean`).

## Source & Attribution

- **Title**: *Predictive Linear Online Tracking for Unknown Targets*
- **Author(s)**: Anastasios Tsiamis, Aren Karapetyan, Yueshan Li, Efe C. Balta, John Lygeros
- **Copyright**: Copyright © 2024 Anastasios Tsiamis, Aren Karapetyan, Yueshan Li, Efe C. Balta, John Lygeros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10036 (`arXiv:2402.10036v1`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes 100% of the compiled mathematical theory of `arXiv:2402.10036v1`
  (Sections 1–4 and Appendices B–E in the source archive): problem formulation
  and LQT optimality, Assumptions 2.1–2.4 and Assumption $2.3'$, Algorithms 1–3 (RLS and PLOT)
  with causality, Proposition B.1, disturbed-LQR equivalence, Lemma 4.4, Examples C.1–C.2 and
  Perturbation Lemma C.3, Lemmas D.2–D.5 and Theorem D.1, Theorem 4.5, Lemmas E.1–E.3,
  Theorem 4.1, Corollary 4.2, and a non-degenerate 4-dimensional joint non-vacuity witness
  (`plot_main_theorems_jointly_inhabited`), together with formal counterexamples and repairs for
  all discrepancies documented in [Formalization Notes](#formalization-notes). Sections 5–6 and
  Appendices F–G report numerical simulation studies (including the Naive-RLS simulation baseline)
  and Crazyflie quadrotor hardware experiments without mathematical theorems, and are out of scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2402_10036` (`Papers/arxiv_2402_10036.lean`) | Root module importing and exporting all paper modules |
| `Papers/arxiv_2402_10036/Defs.lean` | Matrix/vector norms, `weightedFrobProj`, AR/ARX companion definitions, `HasBoundedTarget`, `HasBoundedMultiStep`, `lqtCost`, `IsWellPosedLQT`, `IsRelaxedWellPosedLQT`, `CausalPolicy`, `dynamicRegret` |
| `Papers/arxiv_2402_10036/Algorithms.lean` | One-step RLS (Alg. 3), delayed $k$-step RLS (Alg. 1), PLOT controller (Alg. 2) with `plotPolicy_causal`, path lengths ($V_T, L_T, V_T^k$), and explicit constants ($\rho, c_0, \tilde{W}, \beta_i, \alpha_i$) |
| `Papers/arxiv_2402_10036/LQTProperties.lean` | Stabilizing DARE existence/uniqueness, exponential gain decay (Prop. B.1), LQT/disturbed-LQR equivalence (App. B.2), Bellman optimality, RHC optimality, and Performance Difference Lemma (Lem. 4.4) |
| `Papers/arxiv_2402_10036/Autoregressive.lean` | Companion state-space dynamics, mixed Frobenius–operator norm bounds, Perturbation Lemma C.3, ARX reduction, and Examples C.1–C.2 |
| `Papers/arxiv_2402_10036/PredictionRegret.lean` | Weighted Frobenius projection API, Lemmas D.2–D.5, one-step RLS regret (Thm. D.1), multi-learner decomposition, and $k$-step AR prediction regret (Thm. 4.5) |
| `Papers/arxiv_2402_10036/ControlRegret.lean` | Regret decomposition, Lemmas E.1–E.3, Theorem 4.1 (`plot_dynamic_regret_le*`), Corollary 4.2 (`plot_tuned_regret_*`), and 4-state joint non-vacuity witness (`plot_main_theorems_jointly_inhabited`) |
| `Papers/arxiv_2402_10036/Counterexamples.lean` | Genuine-carrier counterexamples on canonical `Matrix`/`Fin` types for every discrepancy in [Formalization Notes](#formalization-notes) |
