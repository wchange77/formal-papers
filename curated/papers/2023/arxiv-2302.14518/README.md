# Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal Leakage (`arXiv:2302.14518v1`)

Lean 4 formalization of Ibrahim Issa, Amedeo Roberto Esposito, and Michael Gastpar,
*Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal Leakage*
(`arXiv:2302.14518v1`, 2023).

## Scope

Every original definition, lemma, proposition, and theorem in `main.tex`
(up to `\end{document}`) is formalized in Lean 4 and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms (cited background
Theorem 2 of Pensia et al., 2018, stated in Section 2.2 only for comparison with Theorem 4,
is intentionally excluded):

- **Standing measurability and regularity hypotheses**: Formal theorem statements explicitly record the
  regularity conditions tacitly assumed in the paper's integral and conditioning steps: independence of
  the initialization $W_0$ from $(Z_{0:T-1}, S)$, measurability and Lebesgue integrability of the
  outer-ball supremum $w \mapsto \sup_{x \in B_p(0, \eta_t L)} f_t(w - x)$, $0 < \eta_t L$ in
  `thm_l1_gaussian` (note that `thm_gaussian_ml` does not require $0 < \eta_t L$, and
  `thm_l1_gaussian_of_nonneg` removes this positivity hypothesis), and $0 < \sigma$ in `thm_opt_noise`.
- **Theorem 8 Laplace scale parameterization & asymptotic limit**: Theorem 8 (`main.tex:524-534`) is
  formalized under the intended variance-$\sigma_t^2$ scale parameter $b = \sigma_t / \sqrt{2}$
  (`thm_l1_laplace`, `thm_l1_laplace_limit`, `thm_l1_laplace_limsup`, and `thm_l1_laplace_tendsto_le`),
  and the literal scale $b = \sqrt{2} / \sigma_t$ printed in `main.tex:526` is refuted both at the
  single-step bound (`thm_l1_laplace_parameterization_counterexample`) and end-to-end on
  `NoisyIterativeAlgorithm` maximal leakage (`thm_l1_laplace_literal_counterexample`; see
  `## Formalization Notes`).

## Formalization Notes

1. **Laplace scale parameterization & asymptotic limit in Theorem 8 (Section 5.1, `main.tex:524-534`) and Appendix E (`main.tex:766-831`)**:
   - **Compiled statement**: Section 5.1 (`main.tex:523`) defines $X \sim \mathrm{Lap}(\mu, 1/\lambda)$ to have density $f(x) = \frac{\lambda}{2} e^{-\lambda |x - \mu|}$ and variance $2/\lambda^2$ (corresponding to scale parameter $b = 1/\lambda$, so $\mathrm{Lap}(\mu, b)$ has variance $2b^2$). Theorem 8 (`main.tex:526`) then assumes i.i.d. noise components distributed as $\mathrm{Lap}(0, \sqrt{2}/\sigma_t)$ (setting $b = \sqrt{2}/\sigma_t$, i.e., $\lambda = \sigma_t/\sqrt{2}$, which yields componentwise variance $4/\sigma_t^2$). Meanwhile, Equations (42)–(43) (`main.tex:528, 532`) evaluate the bound for rate $\lambda_t = \sqrt{2}/\sigma_t$, i.e., scale parameter $b = \sigma_t/\sqrt{2}$ (`TauCeti.Probability.laplacePDFReal 0 (σ_t / Real.sqrt 2)`), which gives componentwise variance $\sigma_t^2$, whereas Appendix E (`main.tex:831`, *"Re-substituting $\eta_t L$ and $\sigma_t/\sqrt{2}$ for $R_t$ and $\lambda_t$, respectively"*) mistakenly wrote $\lambda_t = \sigma_t/\sqrt{2}$.
   - **Counterexamples**: Under the literal scale $b = \sqrt{2}/\sigma_t$ written in `main.tex:526`, Equation (42) fails: for $d = 1$, $T = 1$, $\eta_0 = 1$, $L = 1$, and $\sigma_0 = 10$, the density $f_0 = \mathrm{Lap}(0, \sqrt{2}/10)$ is symmetric and unimodal, yet its exact single-step leakage term $\log\bigl(f_0(0) V_1(1, 1) + h(1, 1, f_0, 1)\bigr) = \log(1 + 5\sqrt{2})$ strictly exceeds the right-hand side $\log(1 + \sqrt{2}/10)$ of Equation (42) (`thm_l1_laplace_parameterization_counterexample`), and a concrete `NoisyIterativeAlgorithm` witness with `f 0 = productDensity 1 (laplacePDFReal 0 (Real.sqrt 2 / 10))` satisfies `ENNReal.ofReal (Real.log (1 + Real.sqrt 2 / 10)) < InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P)` (`thm_l1_laplace_literal_counterexample`).
   - **Formalization**: Taking $\xi_{t,i} \sim \mathrm{Lap}(0, \sigma_t/\sqrt{2})$ (rate $\lambda_t = \sqrt{2}/\sigma_t$, scale $b = \sigma_t/\sqrt{2}$, componentwise variance $\sigma_t^2$), Equation (42) holds and is proved in [`Papers.arxiv_2302_14518.thm_l1_laplace`](Papers/arxiv_2302_14518/Main.lean). For Equation (43), [`Papers.arxiv_2302_14518.thm_l1_laplace_limit`](Papers/arxiv_2302_14518/Main.lean) proves convergence of the upper-bound sequence (`main.tex:766-774`), [`Papers.arxiv_2302_14518.thm_l1_laplace_limsup`](Papers/arxiv_2302_14518/Main.lean) proves the unconditional $\limsup_{d \to \infty}$ bound on $\mathcal{L}(S^{(d)} \to W^{(d)})$ without assuming the limit exists, and [`Papers.arxiv_2302_14518.thm_l1_laplace_tendsto_le`](Papers/arxiv_2302_14518/Main.lean) yields Equation (43) whenever the limit exists.

2. **Minor typographical omissions in Theorem 9 (Section 5.2, `main.tex:553`) and Appendix F (`main.tex:869-876`)**:
   - Equation (45) (`main.tex:553`) writes $R_t$ in the first numerator (defined as $R_t = \eta_t L$ in Appendix F, `main.tex:836`, rather than in Section 5.2) and writes $(2\pi\sigma^2)^{d/2}$ without the subscript $t$ in the first denominator while writing $(2\pi\sigma_t^2)^{d/2}$ in the second denominator.
   - Appendix F (`main.tex:869`) defines $S(x) := \{w^{d-1} \in \mathbb{R}^{d-1} : \sum_{i=1}^{d-1} w_i \le x\}$ omitting the nonnegativity constraints $w_i \ge 0$ inherited from the positive octant $A_d$, which are required for $S(\tilde{w}_d)$ to be the scaled probability simplex of volume $\tilde{w}_d^{d-1} / (d-1)!$ in step (a) at `main.tex:873`.
   - Both typographical slips are resolved cleanly in [`Papers.arxiv_2302_14518.thm_l1_gaussian`](Papers/arxiv_2302_14518/Main.lean) and [`Papers.arxiv_2302_14518.thm_l1_gaussian_of_nonneg`](Papers/arxiv_2302_14518/Main.lean).

3. **Separate mini-batch space $\mathcal{B}$ vs. dataset coordinate space $\mathcal{Z}$ (Section 2.2, `main.tex:200-204`)**:
   - `main.tex:203` writes $Z_t \subseteq S$ for the mini-batch selected at iteration $t$, where each sample coordinate $S_i \in \mathcal{Z}$ while mini-batches $Z_t \in \mathcal{B}$ may be single elements ($\mathcal{B} = \mathcal{Z}$), fixed-size tuples ($\mathcal{B} = \mathcal{Z}^m$), or variable-size batches.
   - `NoisyIterativeAlgorithm` (`Papers/arxiv_2302_14518/Defs.lean`) explicitly separates `(𝒵 ℬ : Type*)`, typing `S : Ω → (Fin n → 𝒵)`, `Z : Fin T → Ω → ℬ`, and `F : (Fin d → ℝ) → ℬ → (Fin d → ℝ)`. `exists_nondegenerate_noisyIterativeAlgorithm` witnesses this with distinct spaces `𝒵 = ℝ` and `ℬ = Fin 2 → ℝ`.

## Source & Attribution

- **Title**: *Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal Leakage*
- **Author(s)**: Ibrahim Issa, Amedeo Roberto Esposito, Michael Gastpar
- **Copyright**: Copyright © 2023 Ibrahim Issa, Amedeo Roberto Esposito, Michael Gastpar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.14518 (`arXiv:2302.14518v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`PaperLib/InformationTheory/Renyi/MaximalLeakage.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Renyi/MaximalLeakage.lean):
  Reusable library formalization of maximal leakage $\mathcal{L}(X \to Y) = I_\infty(\mu, \kappa)$,
  data processing inequalities, continuous reference-density evaluation, conditional maximal
  leakage $\mathcal{L}(X \to Y \mid Z)$, operational maximum-a-posteriori guessing characterizations,
  two-variable and $n$-variable chain rules (Lemma 1), and Markov
  conditioning reduction.
- [`Papers/arxiv_2302_14518/Defs.lean`](Papers/arxiv_2302_14518/Defs.lean):
  $L_p$ norms, $L_p$-balls and closed-form volumes ($p = 1, 2, \infty$), positive octant $A_d$,
  outer-ball leakage functionals $h(d, p, f, r)$ and $h_+(d, p, f, r)$, monotonicity in $p$,
  empirical/true risk, and the noisy iterative algorithm model (`NoisyIterativeAlgorithm`) with
  separate data coordinate space `𝒵` and mini-batch space `ℬ`, Assumptions 1 and 2, and
  conditional step kernels.
- [`Papers/arxiv_2302_14518/Markov.lean`](Papers/arxiv_2302_14518/Markov.lean):
  Derivation of the Markov conditional independence property (`NoisyIterativeAlgorithm.markov_condDistrib_ae_eq`,
  `NoisyIterativeAlgorithm.markov_condIndepFun`) from Assumption 1 and noise independence
  (Eq. (15), `main.tex:206-215`).
- [`Papers/arxiv_2302_14518/GeneralBound.lean`](Papers/arxiv_2302_14518/GeneralBound.lean):
  Extended-real and real forms of Proposition 3, monotonicity of the
  general maximal-leakage bound in $p \in (0, \infty]$, and the high-probability generalization
  error tail bound for $\sigma^2$-sub-Gaussian losses (Eq. (12), Section 2.1.2).
- [`Papers/arxiv_2302_14518/GaussianL2.lean`](Papers/arxiv_2302_14518/GaussianL2.lean):
  Isotropic Gaussian density, Euclidean shell distance minimization, spherical/Gamma integral
  identities (Theorem 4, Appendix B), and the per-step $L_2$-Gaussian formula.
- [`Papers/arxiv_2302_14518/LInfOptimalNoise.lean`](Papers/arxiv_2302_14518/LInfOptimalNoise.lean):
  Dimensional recurrence and closed-form evaluation for i.i.d. symmetric unimodal noise under
  $L_\infty$-bounded updates (Theorem 6, Appendix C), and optimality of the symmetric uniform distribution
  $\mathcal{U}(-\sigma\sqrt{3}, \sigma\sqrt{3})$ under bounded variance (Theorem 7,
  Appendix D).
- [`Papers/arxiv_2302_14518/L1Bounds.lean`](Papers/arxiv_2302_14518/L1Bounds.lean):
  Laplace distribution variance on `TauCeti.Probability.laplacePDFReal`, $L_1$-ball distance
  minimization (Lemma 12), Laplace recurrence and $d \to \infty$ asymptotic
  limit (Theorem 8, Appendix E), and Euclidean projection lower bound, simplex
  volume, and Gaussian $L_1$ step bound (Theorem 9, Appendix F).
- [`Papers/arxiv_2302_14518/Main.lean`](Papers/arxiv_2302_14518/Main.lean):
  Headline theorems (`thm_gaussian_ml`, `thm_Linf`, `thm_opt_noise`, `thm_l1_laplace`,
  `thm_l1_laplace_limit`, `thm_l1_laplace_limsup`, `thm_l1_laplace_tendsto_le`, `thm_l1_gaussian`),
  high-probability generalization error tail corollaries, joint-satisfiability non-vacuity
  witnesses, and the Theorem 8 Laplace-scale counterexamples.

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration |
|:--- |:--- |
| Definition 10 (Appendix A) | `InformationTheory.maximalLeakage`, `InformationTheory.operationalMaximalLeakage`, `InformationTheory.maximalLeakage_eq_operationalMaximalLeakage` |
| Definition 11 (Appendix A) | `InformationTheory.condMaximalLeakage`, `InformationTheory.operationalCondMaximalLeakage`, `InformationTheory.condMaximalLeakage_eq_operationalCondMaximalLeakage` |
| Lemma 1 (Section 2.1.1) | `InformationTheory.maximalLeakage_compProd_le`, `InformationTheory.maximalLeakage_pi_le` |
| Eq. (15) Markov property (Section 2.2) | `Papers.arxiv_2302_14518.NoisyIterativeAlgorithm.markov_condDistrib_ae_eq`, `Papers.arxiv_2302_14518.NoisyIterativeAlgorithm.markov_condIndepFun` |
| Proposition 3 / Eq. (20) (Section 2.4) | `Papers.arxiv_2302_14518.NoisyIterativeAlgorithm.maximalLeakage_output_le`, `Papers.arxiv_2302_14518.NoisyIterativeAlgorithm.toReal_maximalLeakage_output_le` |
| Eq. (12) generalization tail bound (Section 2.1.2) | `Papers.arxiv_2302_14518.NoisyIterativeAlgorithm.prob_abs_generalizationError_ge_le` |
| Theorem 4 / Eq. (29) (Section 3) | `Papers.arxiv_2302_14518.thm_gaussian_ml`, `Papers.arxiv_2302_14518.thm_gaussian_ml_of_le_two` |
| Theorem 6 / Eq. (36) (Section 4) | `Papers.arxiv_2302_14518.thm_Linf` |
| Theorem 7 (Section 4) | `Papers.arxiv_2302_14518.thm_opt_noise`, `Papers.arxiv_2302_14518.opt_noise_zero_density_ge` |
| Lemma 12 (Appendix E) | `Papers.arxiv_2302_14518.iInf_lpNorm_one_sub_eq` |
| Theorem 8 / Eqs. (42)–(43) (Section 5.1) | `Papers.arxiv_2302_14518.thm_l1_laplace`, `Papers.arxiv_2302_14518.thm_l1_laplace_limit`, `Papers.arxiv_2302_14518.thm_l1_laplace_limsup`, `Papers.arxiv_2302_14518.thm_l1_laplace_tendsto_le` |
| Theorem 9 / Eq. (45) (Section 5.2) | `Papers.arxiv_2302_14518.thm_l1_gaussian`, `Papers.arxiv_2302_14518.thm_l1_gaussian_of_nonneg` |
