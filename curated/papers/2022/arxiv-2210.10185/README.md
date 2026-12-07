# An Adaptive Hybrid Control Algorithm for Sender-Receiver Clock Synchronization (`arXiv:2210.10185v1`)

Lean 4 formalization of Marcello Guarro and Ricardo G. Sanfelice, *An Adaptive Hybrid Control
Algorithm for Sender-Receiver Clock Synchronization* (`arXiv:2210.10185v1`).

## Formalization Notes

All citations below refer to compiled source locations in
`HySendRec_ClockSync.tex` (`arXiv:2210.10185v1`, compiled with
`conf = false` and `HSLreport = true`). Every counterexample and amended statement is formalized
inside `namespace Papers.arxiv_2210_10185` under standard Lean axioms.

1. **Sign convention in the preliminary offset-update display (`HySendRec_ClockSync.tex`, Section 2.1, lines 612–619)**:
   - **Note**: With $\tilde{o} := \tau_i(0) - \tau_k(0)$ and $K_{\tilde{o}} = \tilde{o}$
     from `\eqref{eqn:offset_law1}`, lines 615–618 evaluate
     $\tau_i(t_{j+5}) - (\tau_k(t_{j+5}) - K_{\tilde{o}})$ as $0$ when $a_k = a_i$. Subtracting
     $\tilde{o}$ from $\tau_k$ instead yields $2(\tau_i(0) - \tau_k(0))$. (In Section 4,
     `\eqref{eqn:offset_law2}` reverses the sign of $K_{\tilde{o}}$ so that $\tau_k - K_{\tilde{o}}$
     adds $\tilde{o}$.)
   - **Counterexample and formalization**: `offsetUpdate_erratum` and `offsetCorrection_eq_of_rate_eq`
     (`SenderReceiver.lean`).

2. **Missing inner parentheses in the preliminary clock-rate correction law (`HySendRec_ClockSync.tex`, Section 2.3, `\eqref{eqn:skew_law1}`, lines 658–666)**:
   - **Note**: `\eqref{eqn:skew_law1}` writes
     $K_a = \mu (T_{j+4}^i - T_j^i - T_{j+5}^k - T_{j+1}^k)$ without grouping parentheses around
     $(T_{j+5}^k - T_{j+1}^k)$, leaving an uncancelled $-2\mu(a_k t_{j+1} + \tau_k(0))$ term even
     when $a_i = a_k$. Grouping $(T_{j+5}^k - T_{j+1}^k)$—matching Section 4's
     `\eqref{eqn:skew_law2}`—yields $\mu(2c + 2d)(a_i - a_k)$ as in lines 667–668.
   - **Counterexample and formalization**: `rateCorrectionLiteral_erratum` and `rateCorrection_eq`
     (`SenderReceiver.lean`).

3. **Parenthetical domain equality $C_\varepsilon \cup D_\varepsilon = \mathcal{X}_\varepsilon$ when $c < d$ (`HySendRec_ClockSync.tex`, Section 4.3, Lemma 4.2 , line 1202)**:
   - **Note**: Lemma 4.2 writes $\xi \in C_\varepsilon \cup D_\varepsilon (= \mathcal{X}_\varepsilon)$.
     While equality holds when $c = d$, for $0 < c < d$ any state in $\mathcal{X}_\varepsilon$ with
     $q = 0$ and $\tau \in (c, d]$ lies outside $C_{\varepsilon_1} \cup C_{\varepsilon_2} \cup D_\varepsilon$.
   - **Counterexample and formalization**: `flowUnionJump_ne_stateSet_of_lt`, `flowUnionJump_eq_stateSet_of_eq`,
     `exists_nontrivialSolution_twoAgentError`, and `isComplete_of_isMaximalSolution_twoAgentError`
     (`TwoAgentInvariance.lean`).

4. **Error-coordinate consistency in $\mathcal{H}_\varepsilon$ (`HySendRec_ClockSync.tex`, Section 4.2 lines 1017–1020, Section 4.3 lines 1187 & 1210, and Section 5 Lemma 5.2 lines 1864–1871)**:
   - **Note**: Section 4.2 defines $\mathcal{X}_\varepsilon := \mathbb{R}^2 \times \mathcal{X}$
     with an unconstrained $\mathbb{R}^2$ error factor (used explicitly in Lemmas 4.1 and 4.2),
     whereas Lemma 5.2 substitutes $\tau_i - \tau_k = \varepsilon_\tau$ and $a_i - a_k = \varepsilon_a$.
     Because the discrepancy between $\varepsilon$ and $(\tau_i - \tau_k, a_i - a_k)$ is preserved across
     jumps (including $G_{\varepsilon_6}$), states in $\mathcal{M} \cap D_{\varepsilon_6}$ with
     $\varepsilon \neq (\tau_i - \tau_k, a_i - a_k)$ fail the jump decrease inequality of Lemma 5.2.
   - **Counterexample and formalization**: `lem_V_jumps_inconsistent_counterexample` (`MainTheorem.lean`),
     together with forward invariance of `IsErrorConsistent` (`isForwardInvariant_isErrorConsistent`),
     solution lifting from $\mathcal{H}$ (`isMaximalSolution_liftToErrorState`), and repaired jump
     and attractivity theorems (`lyapFun_jump6_sub_le`, `thm_twoAgent_globallyAttractive`,
     `twoAgent_clock_and_rate_sync`).

5. **Discrete-grid Rayleigh bounds $\alpha_1, \alpha_2$ and flow-inequality denominator (`HySendRec_ClockSync.tex`, Section 5, `\eqref{eqn:v_bounds}`, Lemma 5.1 , `\eqref{eqn:thm_alpha2}`, lines 1577–1601, 1752, 1945)**:
   - **Note**:
     (a) The formulas for $\alpha_2$ (`\eqref{eqn:thm_alpha2}`) and $\alpha_1$ (line 1945) optimize
     $\nu h(\nu) + d(5 - \sigma)$ over the finite set $\nu \in \{0, 1\}, \sigma \in \{0,\dots,5\}$
     rather than $\tau h(q) + d(5 - p)$ over all continuous timer values, which ranges over $[0, 6d]$.
     (b) In Lemma 5.1 (`\eqref{eqn:V_flows}` and line 1752), upper-bounding $\gamma \|\varepsilon\|^2$
     in terms of $V(x_\varepsilon)$ uses $\frac{\gamma}{\alpha_2} V(x_\varepsilon)$ instead of
     $\frac{\gamma}{\alpha_1} V(x_\varepsilon)$ (from $\alpha_1 \|\varepsilon\|^2 \le V(x_\varepsilon)$).
   - **Counterexample and formalization**: `alpha1Paper_counterexample` and `alpha2Paper_counterexample`
     (`MatrixLyapunov.lean`), `lem_V_flows_alpha2_counterexample` (`MainTheorem.lean`), and the
     repaired continuous Rayleigh bounds `lyapMinEig` / `lyapMaxEig` and flow inequality
     `inner_gradient_lyapFun_le_of_mem_flowSet`.

6. **Eigenvalue endpoint for $\sigma$ in Jump Lemmas 5.2 and 6.4 (`HySendRec_ClockSync.tex`, `\eqref{eqn:sigma}` line 1780 and Lemma 6.4 line 2518)**:
   - **Note**: For $J := A_g^\top \exp(T A_f^\top) P \exp(T A_f) A_g - P \prec 0$, quadratic
     decrease $v^\top J v \le -\sigma \|v\|^2$ for all $v \in \mathbb{R}^2$ holds up to
     $-\lambda_{\max}(J) = \lambda_{\min}(-J)$, whereas `\eqref{eqn:sigma}` writes the larger bound
     $-\lambda_{\min}(J) = \lambda_{\max}(-J)$, and line 2518 omits the leading minus sign so the
     interval $(0, \lambda_{\min}(J))$ is empty.
   - **Counterexample and formalization**: `jumpLMI_sigma_paper_counterexample` (`MatrixLyapunov.lean`),
     `lem_V2_jumps_sigma_interval_empty` (`MultiAgentLyapunov.lean`), and `sigmaMax` /
     `jumpLMI_quad_le`.

7. **Antitone fractional power step in Theorem 5.3 (`HySendRec_ClockSync.tex`, , `\eqref{eqn:bound_phi}`, lines 1941 & 2030–2033)**:
   - **Note**: Line 2030 passes from $\eta^{\lfloor j/6 \rfloor}$ to $\eta^{j/6}$ via
     $\lfloor j/6 \rfloor \le j/6$, which reverses the inequality when $0 \le \eta < 1$ because
     $x \mapsto \eta^x$ is nonincreasing. Before the first protocol reset ($j = 5$), the unfloored
     bound can underestimate $|\phi(t, 5)|_{\mathcal{A}_\varepsilon}$ even when $c = d$ ($\gamma = 0$).
   - **Counterexample and formalization**: `thm_unfloored_bound_counterexample` and
     `thm_twoAgent_bound_of_mem_initSet` (`MainTheorem.lean`), retaining $\eta^{\lfloor j/6 \rfloor}$
     while preserving exponential convergence under $\eta^{1/6} \rho < 1$.

8. **Multi-agent round-robin timer horizon, reset guard synchronization, and $\mathcal{M}_4$ delay parameter (`HySendRec_ClockSync.tex`, Section 6, lines 2080–2093, 2220–2265, 2434, 2506, 2578)**:
   - **Note**:
     (a) In an $N$-child round-robin schedule where each 6-message exchange takes $3c + 3d$ and all
     timers satisfy $\dot{\tilde{\tau}}_m = -1$, consecutive updates of node $i$ are separated by
     $N(3c + 3d)$ rather than $3c + 3d$; restricting $\tilde{\tau}_m \in [0, 3c + 3d]$ prevents
     complete solutions for $N \ge 2$.
     (b) Including $\tilde{\tau}_\ell = 0$ in the jump guard $\widetilde{D}_6^i$ causes states whose
     initial timers $\tilde{\tau}$ are out of phase with $(\ell, p, \tau)$ to block at
     $\tau = 0, p = 5$ before reaching $\widetilde{\mathcal{M}}$.
     (c) In Section 6.2 (line 2434), $\mathcal{M}_4$ writes $\rho_i(\tilde{x}_\varepsilon, d)$ for
     $m_2^i$ instead of $\rho_i(\tilde{x}_\varepsilon, c)$ (compare Section 4.3 line 1260).
   - **Counterexample and formalization**: `multiAgent_paperHorizon_not_complete`,
     `multiAgent_unsyncedTimer_deadlock`, and `multiAgent_initSet4_paper_counterexample`
     (`MultiAgentModel.lean`), paired with the repaired $N(3c + 3d)$ horizon (`multiHorizon`),
     phase-synchronized timer invariant (`IsTimerSynced`), Lemmas 6.1–6.4, and Theorem 6.5
     (`thm_multiAgent_globallyAttractive`, `multiAgent_clock_and_rate_sync` in
     `MultiAgentLyapunov.lean`).

9. **Reported jump-LMI matrix in Numerical Examples 7.2 and 7.3 (`HySendRec_ClockSync.tex`, Section 7.1.2–7.1.3, lines 2646–2648 & 2678–2680)**:
   - **Note**: For $c = 0.2, d = 0.5, \mu = 0.3571$ ($T = 6d = 3$), the reported matrix
     $P = \begin{bmatrix} 5.435 & 1.041 \\ 1.041 & 16.0982 \end{bmatrix}$ does not satisfy the
     jump LMI `\eqref{eqn:lyap_cond}` (its $(2, 2)$ Schur term is negative, and $V$ can strictly
     increase across $G_6$). Similarly, Example 7.4's parameters ($N = 2, c = 0.1, d = 0.2, \mu = 0.833$)
     require a matrix $P$ certified at horizon $2(3c + 3d) = 1.8$ rather than Example 7.1's $6d = 1.2$
     matrix.
   - **Counterexample and formalization**: `example72_paper_not_isJumpLyapunovMatrix`,
     `example72_paper_lyapFun_jump6_increase`, `example72_repaired_isJumpLyapunovMatrix`
     ($P = \mathrm{diag}(1, 30)$), `example74_paperMat_not_isJumpLyapunovMatrix`,
     `example74_repaired_isJumpLyapunovMatrix` ($P = \mathrm{diag}(1, 10)$), and
     `example74_multiAgent_sync` (`NumericalExamples.lean`).

## Source & Attribution

- **Title**: *An Adaptive Hybrid Control Algorithm for Sender-Receiver Clock Synchronization*
- **Author(s)**: Marcello Guarro, Ricardo G. Sanfelice
- **Copyright**: Copyright © 2022 Marcello Guarro, Ricardo G. Sanfelice (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.10185 (`arXiv:2210.10185v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2210.10185v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, lemmas, theorems, counterexamples, and numerical certificates live in
`namespace Papers.arxiv_2210_10185` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems or unproved hypotheses.

- **Formalized content**: Compiled Sections 2–7 of `HySendRec_ClockSync.tex` (`conf = false`,
  `HSLreport = true`), including the affine clock model and alternating `(c, d)` sender-receiver
  timestamp protocol, Problem 2.1, the Goebel–Sanfelice–Teel hybrid systems $\mathcal{H}$ and
  $\mathcal{H}_\varepsilon$ on Euclidean spaces (`Dynamics.HybridInclusion`), Lemma 4.1 (Hybrid
  Basic Conditions), Lemma 4.2 (existence of nontrivial solutions and completeness of maximal
  solutions), Lemmas 4.3–4.4 (forward invariance and finite-time entry of the memory-initialization
  set $\mathcal{M}$), Lemmas 5.1–5.2 and Theorem 5.3 (time-varying quadratic Lyapunov analysis,
  quantitative convergence bound, global attractivity, and pairwise clock/rate synchronization),
  Section 6 Lemmas 6.1–6.4 and Theorem 6.5 (leader-follower $N$-child multi-agent hybrid model and
  global attractivity), and Section 7 nominal LMI certificates and multi-agent trajectory
  synchronizations (Examples 7.1–7.4).
- **Empirical simulation scope & statement repairs**: Qualitative simulation plots in Sections
  7.1.2 (random interval propagation delay) and 7.1.3 (injected Gaussian clock-rate noise) are
  numerical illustrations in the preprint without analytical theorems; their reported nominal LMI
  parameters and matrices are formally checked (and repaired where needed) in
  `NumericalExamples.lean`. Several algebraic, eigenvalue-bound, exponent, and round-robin horizon
  discrepancies in `arXiv:2210.10185v1` are documented with compiling counterexamples and sharp
  amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`HySendRec_ClockSync.tex`) | Lean Module | Main Results |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2210_10185/SenderReceiver.lean` | `affineClock`, `exchangeTime`, `offsetCorrection_eq_of_rate_eq`, `mismatchedRate_offset_exchangeTime`, `rateCorrection_eq`, `SolvesClockSyncProblem` |
| Sections 5–6 (`2 × 2` matrix exponentials, Rayleigh bounds, jump LMI) | `Papers/arxiv_2210_10185/MatrixLyapunov.lean` | `exp_smul_driftMat`, `lyapQuad_eq`, `lyapMinEig_pos`, `jumpLMI_quad_le`, `abs_one_sub_mul_gamma2_lt_one_of_isJumpLyapunovMatrix`, `exists_posDef_isJumpLyapunovMatrix` |
| Sections 3 & 4.1–4.3 (`\mathcal{H}`, `\mathcal{H}_\varepsilon`, Lemma 4.1 ) | `Papers/arxiv_2210_10185/HybridModel.lean` | `twoAgentHybridSystem`, `twoAgentErrorHybridSystem`, `infDist_syncSet_eq_norm`, `isMaximalSolution_liftToErrorState`, `satisfiesBasicConditions_twoAgentErrorHybridSystem` |
| Section 4.3 (Lemmas 4.2–4.4: , , ) | `Papers/arxiv_2210_10185/TwoAgentInvariance.lean` | `exists_nontrivialSolution_twoAgentError`, `isComplete_of_isMaximalSolution_twoAgentError`, `isForwardInvariant_initSet`, `eventually_mem_initSet_of_isMaximalSolution` |
| Section 5 (Lemmas 5.1–5.2 & Theorem 5.3: , , ) | `Papers/arxiv_2210_10185/MainTheorem.lean` | `inner_gradient_lyapFun_le_of_mem_flowSet`, `lyapFun_jump6_sub_le`, `thm_twoAgent_bound_of_mem_initSet`, `thm_twoAgent_globallyAttractive`, `twoAgent_clock_and_rate_sync` |
| Section 6.1–6.2 (`\widetilde{\mathcal{H}}`, `\widetilde{\mathcal{H}}_\varepsilon`, Lemmas 6.1–6.2) | `Papers/arxiv_2210_10185/MultiAgentModel.lean` | `multiAgentHybridSystem`, `multiAgentErrorHybridSystem`, `satisfiesBasicConditions_multiAgentErrorHybridSystem`, `isForwardInvariant_multiInitSet`, `eventually_mem_multiInitSet_of_isMaximalSolution` |
| Section 6.3 (Lemmas 6.3–6.4 & Theorem 6.5: , ) | `Papers/arxiv_2210_10185/MultiAgentLyapunov.lean` | `inner_gradient_multiLyapFun_eq_zero`, `multiLyapFun_jump6_sub_le`, `thm_multiAgent_globallyAttractive`, `multiAgent_clock_and_rate_sync` |
| Section 7 (, Examples 7.1–7.4 & intended-domain witnesses) | `Papers/arxiv_2210_10185/NumericalExamples.lean` | `example71_isJumpLyapunovMatrix`, `asymDelay_globallyAttractive_and_sync`, `equalDelay_mismatchedRate_sync`, `example72_repaired_isJumpLyapunovMatrix`, `example74_multiAgent_sync` |
