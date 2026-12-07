# Exponential Convergence of Recursive Least Squares with Forgetting Factor for Multiple-Output Systems (`arXiv:2003.07334v1`)

Complete Lean 4 formalization of Sven Brüggemann and Robert R. Bitmead, *Exponential convergence
of recursive least squares with forgetting factor for multiple-output systems*
(`arXiv:2003.07334v1`).

## Formalization Notes

All items below refer strictly to the compiled source `autosam.tex`
(`arXiv:2003.07334v1`). `%`-commented text and inactive `\iftoggle{proofAutomatica}` branches are
noted only where relevant to compiled statements.

### 1. Quantifier Order in Persistence of Excitation

- **Source location**: `autosam.tex`, Section 2, Definition
   (lines 153–158), `arXiv:2003.07334v1`.
- **Note**: Definition  writes "for some constant $S$ and all $j$ there
  exist positive constants $\alpha$ and $\beta$ such that $0 < \alpha I \le \sum_{i=j}^{j+S}
  \psi_i \psi_i^T \le \beta I < \infty$." Reading the quantifiers literally as
  $\exists S,\ \forall j,\ \exists \alpha > 0,\ \exists \beta > 0$ (`IsPersistentlyExcitingLiteral`)
  permits $\alpha = \alpha(j)$ and $\beta = \beta(j)$ to depend on the window start $j$. On a
  geometrically decaying regressor sequence such as $\psi_k = 2^{-k} I_1$, every single-step window
  ($S = 0$) satisfies the literal condition with $\alpha(j) = \beta(j) = 4^{-j} > 0$, yet the
  RLSFF estimation error remains bounded away from $0$ (`|\tilde\theta_k|^2 \ge 1/25` for all $k$)
  and does not decay exponentially.
- **Counterexamples**:
  - `Papers.arxiv_2003_07334.exists_isPersistentlyExcitingLiteral_not_isPersistentlyExciting`
    (`Papers/arxiv_2003_07334/Errata.lean`): shows `IsPersistentlyExcitingLiteral ψ ∧ ¬
    IsPersistentlyExciting ψ` for $\psi_k = 2^{-k} I_1$.
  - `Papers.arxiv_2003_07334.exists_rlsError_no_exp_decay_of_isPersistentlyExcitingLiteral`
    (`Papers/arxiv_2003_07334/Errata.lean`): verifies all standing RLSFF assumptions
    ($0 < \lambda < 1$, $T > 0$, $P_{-1} > 0$, $y_{k+1} = \psi_k^T \theta$) together with
    `IsPersistentlyExcitingLiteral ψ`, while proving `1 / 25 ≤ |\tilde\theta_k|^2` for all $k$ and
    refuting exponential decay.
- **Formalized statement**: Use uniform persistence of excitation `IsPersistentlyExciting`
  ($\exists S,\ \exists \alpha > 0,\ \exists \beta > 0,\ \forall j$,
  `Papers/arxiv_2003_07334/Defs.lean`), matching the standard definition of persistence of
  excitation used in the proof of .

### 2. Finite-Horizon Regularization Bias and Horizon Index in 

- **Source location**: `autosam.tex`, Section 2, Lemma
   (lines 161–166), `arXiv:2003.07334v1`.
- **Note**: Lemma  states that for $k \ge S$, the RLSFF algorithm
  converges to the value $\theta$ minimizing the unregularized cost
  $\sum_{i=1}^k \lambda^{k-i} |y_i - \psi_{i-1}^T \theta|_{T^{-1}}^2$. Two distinct issues arise at
  finite horizons:
  1. At $k = S$ (when $S > 0$), the unregularized cost sums only $S$ outer products
     $\psi_0, \dots, \psi_{S-1}$, whereas persistence of excitation with window length $S$ bounds
     sums of $S + 1$ consecutive outer products. Taking $\psi_0 = 0$ and $\psi_k = I_1$ for $k \ge 1$
     gives `IsPersistentlyExcitingWith ψ 1 1 2` ($S = 1$), yet at $k = S = 1$ the unregularized
     cost vanishes identically for every candidate $\vartheta$ (so $\theta$ is not the unique
     minimizer) while $\hat\theta_1 \ne \theta$.
  2. Even for $S = 0$ and $\psi_k = I_1$ (where $\theta$ uniquely minimizes `rlsWeightedCost` for
     all $k \ge 1$), the recursive algorithm initialized with $P_{-1} > 0$ actually minimizes the
     $P_{-1}$-regularized objective `rlsRegWeightedCost`
     ($\lambda^k (\vartheta - \theta_0)^T P_{-1}^{-1} (\vartheta - \theta_0) + \sum_{i=1}^k
     \lambda^{k-i} |y_i - \psi_{i-1}^T \vartheta|_{T^{-1}}^2$) at every finite $k$, so
     $\hat\theta_k \ne \theta$ at every finite $k$ (for $\theta_0 \ne \theta$) and $\hat\theta_k \to
     \theta$ asymptotically as $k \to \infty$.
- **Counterexamples**:
  - `Papers.arxiv_2003_07334.exists_pe_unweighted_cost_nonunique_at_S`
    (`Papers/arxiv_2003_07334/Errata.lean`): shows at $k = S = 1$ that `rlsWeightedCost` is
    identically `0` on all $\vartheta$ while `rlsEstimate ... 1 ≠ θ`.
  - `Papers.arxiv_2003_07334.exists_pe_rlsEstimate_ne_unregularized_minimizer`
    (`Papers/arxiv_2003_07334/Errata.lean`): shows for $S = 0$ and $\psi_k = I_1$ that $\theta$
    uniquely minimizes `rlsWeightedCost` for every $k \ge 1$, whereas `rlsEstimate ... k ≠ θ` for
    all $k$ and strictly decreases the regularized cost `rlsRegWeightedCost` relative to $\theta$.
- **Formalized statement**:
  - At every finite horizon $k \in \mathbb{N}$ (for arbitrary outputs $y$), `rlsEstimate` is the
    unique global minimizer of `rlsRegWeightedCost`
    (`isMinOn_rlsRegWeightedCost_iff_eq_rlsEstimate`, `Papers/arxiv_2003_07334/Recursion.lean`).
  - For $k \ge S + 1$ under uniform persistence of excitation and $y_{k+1} = \psi_k^T \theta$, the
    unregularized Gram matrix `rlsGram` is positive definite (`posDef_rlsGram`), $\theta$ is the
    unique global minimizer of `rlsWeightedCost`
    (`isMinOn_rlsWeightedCost_iff_eq_theta_of_posDef`), the discrepancy $\|\hat\theta_k -
    \hat\theta_k^{\mathrm{unreg}}\|^2$ decays as $O(\lambda^{2k})$
    (`dotProduct_self_rlsEstimate_sub_rlsUnregEstimate_le`), and $\hat\theta_k \to \theta$ as
    $k \to \infty$ (`tendsto_rlsEstimate_rlsOutput`).

### 3. Horizon Lower Bound $k \ge S + 1$ in `\eqref{eq:PinvLB}` and Final Display Subscript in 

- **Source location**: `autosam.tex`, Section 2, equation
  `\eqref{eq:PinvLB}` and proof of Theorem  (lines 253–261,
  328), `arXiv:2003.07334v1`.
- **Note**:
  1. Because $P_{k-1}^{-1} = \lambda^k P_{-1}^{-1} + \sum_{i=0}^{k-1} \lambda^{k-1-i} \psi_i
     T^{-1} \psi_i^T$ incorporates $k$ regressor terms $\psi_0, \dots, \psi_{k-1}$, a full PE
     window of $S + 1$ terms requires $k \ge S + 1$ (equivalently $j = k - S \ge 1$ in line 254).
     At $k = S$ with $S = 1$, $\psi_0 = 0$, $\psi_k = I_1$ ($k \ge 1$), $T = I_1$, $\lambda = 1/2$,
     and $P_{-1} = 100 I_1$, we have $P_0^{-1} = 1/200 < 1/3$, violating `\eqref{eq:PinvLB}`, the
     line-254 window sum bound at $j = 0$, and the explicit $\gamma$ bound at $k = S$.
  2. In the final display of the proof (line 328), the right-hand side is printed as
     $\gamma \lambda^k |\tilde\theta_k|^2$ instead of $\gamma \lambda^k |\tilde\theta_0|^2$;
     whenever $\gamma \lambda^k < 1$ and $\tilde\theta_k \ne 0$, $|\tilde\theta_k|^2 \le \gamma
     \lambda^k |\tilde\theta_k|^2$ is false.
- **Counterexamples**:
  - `Papers.arxiv_2003_07334.exists_pe_cov_lower_bound_fails_at_S`
    (`Papers/arxiv_2003_07334/Errata.lean`): refutes `\eqref{eq:PinvLB}`, the $j = 0$ window sum
    inequality, and the explicit-$\gamma$ bound at $k = S = 1$.
  - `Papers.arxiv_2003_07334.exists_exp_decay_rhs_typo_false`
    (`Papers/arxiv_2003_07334/Errata.lean`): refutes $|\tilde\theta_k|^2 \le \gamma \lambda^k
    |\tilde\theta_k|^2$ for every $k \ge 1$ when $T = P_{-1} = \psi_k = I_1$ and $\lambda = 1/2$.
- **Formalized statement**:
  - `rlsCovInv_window_sum_ge`, `rlsCovInv_ge_johnstone_bound`, and `rlsError_exp_bound_explicit`
    (`Papers/arxiv_2003_07334/Convergence.lean`) prove the window sum bound, Johnstone lower bound,
    and explicit-$\gamma$ exponential decay bound $|\tilde\theta_k|^2 \le \gamma_0 \lambda^k
    |\tilde\theta_0|^2$ for all $k \ge S + 1$.
  - `rlsError_exp_convergence` (`Papers/arxiv_2003_07334/Convergence.lean`) combines the $k \ge
    S + 1$ bound with the finite prefix $0 \le k \le S$ (via $P_{k-1}^{-1} \ge \lambda^k
    P_{-1}^{-1} \ge \lambda^S P_{-1}^{-1}$) to obtain $|\tilde\theta_k|^2 \le \gamma \lambda^k
    |\tilde\theta_0|^2$ for all $k \in \mathbb{N}$ (and hence all $k \ge S$).

## Source & Attribution

- **Title**: Exponential convergence of recursive least squares with forgetting factor for
  multiple-output systems
- **Authors**: Sven Brüggemann and Robert R. Bitmead
- **Copyright**: Copyright © 2020 Sven Brüggemann and Robert R. Bitmead (retained under the Creative
  Commons license below)
- **Source**: [https://arxiv.org/abs/2003.07334](https://arxiv.org/abs/2003.07334) (`arXiv:2003.07334v1`,
  version `arXiv:2003.07334v1`; arXiv math.OC, 2020); staged LaTeX source in
  `autosam.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal text at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The licensed material is provided as-is and without warranties, as
  stated in Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2003_07334/` and
  `Papers/arxiv_2003_07334.lean`, together with this `README.md`, are an
  AI-generated formalization adapted from the source preprint: mathematical definitions,
  recursions, lemmas, theorem proofs, bounded-noise stability analysis, and statement-discrepancy
  counterexamples have been translated and formalized in Lean 4. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration in `Papers.arxiv_2003_07334` is proved unconditionally in Lean
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no
  external `megatheorem`s, and no open-conjecture hypotheses.
- **Carriers**: All definitions and theorems are stated on canonical `Mathlib` real matrix and
  vector carriers (`Matrix m n ℝ`, `Matrix n n ℝ`, `Matrix m m ℝ`, `m → ℝ`, `n → ℝ`) with
  Loewner order (`MatrixOrder`) and `Matrix.PosDef` / `Matrix.PosSemidef` predicates over
  arbitrary finite index types `m` and `n`.
- **Formalization notes**: Four minor statement/index discrepancies in the compiled LaTeX
  (`autosam.tex`)—uniform vs. window-dependent persistence-of-excitation quantifier order, finite
  $k = S$ vs. $k \ge S + 1$ excitation-window count, finite-horizon $P_{-1}$-regularization bias
  in the least-squares objective, and the right-hand-side subscript in the final display of the
  main theorem's proof—are documented with compiling Lean counterexamples and sharp repaired
  statements in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2003_07334/Errata.lean).

## Section-to-Module Map

Top-level umbrella: [`Papers/arxiv_2003_07334.lean`](Papers/arxiv_2003_07334/)
(`namespace Papers.arxiv_2003_07334`).

| Module | Source section (`autosam.tex`) | Main declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2003_07334/Defs.lean) | Section 2 definitions, `\eqref{eq:y_k}`– (lines 136–166) | `rlsOutput`, `rlsGainDenomStep`, `rlsGainDenom`, `rlsCovStep`, `rlsCovPrev`, `rlsCov`, `rlsEstimate`, `rlsError`, `rlsWeightedCost`, `rlsRegWeightedCost`, `IsPersistentlyExcitingWith`, `IsPersistentlyExciting`, `IsPersistentlyExcitingLiteral` |
| [`Recursion.lean`](Papers/arxiv_2003_07334/Recursion.lean) | `\eqref{eq:Pk_recursion}`, `\eqref{eq:PinvRecursion}`, and Lemma  (lines 145–166) | `rlsGram`, `rlsCovInv`, `posDef_rlsCovInv`, `posDef_rlsCov`, `posDef_rlsGainDenom`, `rlsCovStep_eq_inv`, `rlsCovPrev_eq_inv_rlsCovInv`, `rlsCov_inv_eq`, `rlsCov_inv_succ`, `rlsInfoVec`, `rlsCovInv_mulVec_rlsEstimate`, `rlsRegWeightedCost_eq_add_quad`, `isMinOn_rlsRegWeightedCost_iff_eq_rlsEstimate`, `posDef_rlsGram`, `isMinOn_rlsWeightedCost_iff_eq_theta_of_posDef`, `tendsto_rlsEstimate_rlsOutput` |
| [`Convergence.lean`](Papers/arxiv_2003_07334/Convergence.lean) | Theorem  and Remark (lines 230–333) | `congruence_minEigenvalue_smul_le`, `rlsCovInv_window_sum_ge`, `rlsCovInv_ge_johnstone_bound`, `rlsError_succ_rlsOutput`, `rlsLyapunov`, `rlsLyapunovCrossMat_eq_zero`, `rlsLyapunov_succ_sub`, `rlsLyapunov_succ_le`, `rlsLyapunov_le_pow_mul_zero`, `rlsError_exp_bound_explicit`, `rlsError_exp_convergence`, `rlsCovInv_mulVec_rlsError_noisy_succ`, `rlsError_bounded_noise_ball` |
| [`Errata.lean`](Papers/arxiv_2003_07334/Errata.lean) | Statement discrepancies in `autosam.tex` (lines 153–166, 253–261, 328) | `exists_isPersistentlyExcitingLiteral_not_isPersistentlyExciting`, `exists_rlsError_no_exp_decay_of_isPersistentlyExcitingLiteral`, `exists_pe_cov_lower_bound_fails_at_S`, `exists_exp_decay_rhs_typo_false`, `exists_pe_unweighted_cost_nonunique_at_S`, `exists_pe_rlsEstimate_ne_unregularized_minimizer` |
| [`Witnesses.lean`](Papers/arxiv_2003_07334/Witnesses.lean) | Intended-domain non-vacuity witness (`2 × 2` MIMO system) | `witnessOutputWeight`, `witnessInitCov`, `witnessRegressor`, `witnessRegressor_isPEWith`, `witnessRegressor_isPE`, `witness_mimo_rls_joint_satisfiability` |

## Intended-Domain Non-Vacuity

`Witnesses.lean` instantiates all main definitions and theorems jointly on a genuine multiple-output
(`Fin 2` parameters, `Fin 2` outputs) system with non-diagonal symmetric positive-definite matrices
$T = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ (`witnessOutputWeight`) and
$P_{-1} = \begin{pmatrix} 3 & 1 \\ 1 & 3 \end{pmatrix}$ (`witnessInitCov`), forgetting factor
$\lambda = 1 / 2$, and alternating rank-1 regressors $\psi_k$ (`witnessRegressor`) that are
singular at every individual step yet satisfy uniform persistence of excitation with window
length $S = 1$ (`witness_mimo_rls_joint_satisfiability`).
