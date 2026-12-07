# On the Convergence of Stochastic Gradient Descent in Low-precision Number Formats (`arXiv:2301.01651v1`)

Formalization in Lean 4 (`v4.36.0`) of Matteo Cacciola, Antonio Frangioni, Masoud Asgharian,
Alireza Ghaffari, and Vahid Partovi Nia, *On the Convergence of Stochastic Gradient Descent in
Low-precision Number Formats* (`arXiv:2301.01651v1`, `cs.LG`, 2023).

## Formalization Notes

The notes below record mathematical discrepancies between statements or intermediate derivations
in the compiled source (`main.tex`, `arXiv:2301.01651v1`) and the
statements formalized and proved in Lean 4.

### 1. Attainment of Lemma 7.1 Bound (Corollary 3, `main.tex:749-757`)

- **Compiled statement**: Lemma 7.1 (`main.tex:746`) upper-bounds the
  quadratic objective $F(w, r) = \eta \|g + r\|^2 - 2\langle w, g + r \rangle$ by
  \[
    \max\Bigl\{\eta(1 + R^2) + 2R\sqrt{\eta^2 + C^2 - 2\eta B} - 2B,\; \eta(R^2 - 1)\Bigr\},
  \]
  and Corollary 3 (`main.tex:752`) states that this maximum is attained whenever
  $d \ge 2$.
- **Note**: Whenever $B > \eta$ makes the first branch strictly smaller than
  $\eta(R^2 - 1)$, every feasible point satisfies $F(w, r) \le \text{first branch} < \eta(R^2 - 1)$,
  so the $\max$ is strictly larger than the true optimal value $F^*$.
- **Counterexample**: For $d = 2$, $g = (1, 0)$, $\eta = 1$, $R = \frac{1}{2}$, $B = 10$, and
  $C = 11$ (all standing assumptions $d \ge 2$, $\|g\| = 1$, $\eta > 0$, $0 < R < 1$, $0 < B < C$
  satisfied), the first branch evaluates to $\frac{5}{4} + \sqrt{102} - 20 < -\frac{3}{4} =
  \eta(R^2 - 1)$, so `lemma1PaperBound` is never attained
  (`Papers.arxiv_2301_01651.erratum1_coroptprob_counterexample` in
  `Papers/arxiv_2301_01651/ErrataAndWitnesses.lean`).
- **Resolution**: `Papers.arxiv_2301_01651.exists_feasible_quadObj_eq_sharp` proves that the
  sharp first branch `lemma1SharpBound η R C B` is attained whenever $d \ge 2$ and $0 \le B \le C$,
  and `exists_feasible_quadObj_eq_paper_iff` characterizes attainment of `lemma1PaperBound`.

### 2. Optimal Step Size Candidate $\eta_2$ (Corollary 1, `main.tex:414-421, 1082-1093`)

- **Compiled statement**: Corollary 1 (`main.tex:416-421`) claims that for
  $0 < R < 1$ and $0 < S < c$, $\Gamma(c)$ is minimized over $\eta > 0$ at one of
  $\{\eta_1, \eta_2, \eta_3\}$, where $\eta_2 = \sqrt{S(c - 2S)/(1 - R^2)}$ (`stepSize2Paper`).
- **Note**: In the expansion of the second branch (`main.tex:1082-1083`), the step size
  derived in line 1093 sets the $\frac{1}{\eta}$ coefficient to $\frac{S(c - 2S)}{2}$, whereas
  combining $-\frac{\eta}{2}\frac{S^2}{\eta^2} + \frac{Sc}{\eta}$ gives
  $\frac{-S^2 + 2Sc}{2\eta} = \frac{S(2c - S)}{2\eta}$ (`gammaBound_right_eq`). In addition, when
  $S < c < 2S$, $S(c - 2S) < 0$ renders the radicand in `stepSize2Paper` negative.
- **Counterexample**: At $R = \frac{1}{2}$, $S = 1$, $c = 10$, the repaired candidate
  `stepSize2Sharp R S c` $= \sqrt{76/3}$ achieves a strictly smaller value of `gammaBound` than
  all three paper candidates $\{\eta_1, \eta_2, \eta_3\}$
  (`erratum2_corollary1_counterexample`, with radicand negativity witnessed by
  `erratum2_corollary1_sqrt_neg_witness`).
- **Resolution**: `Papers.arxiv_2301_01651.gammaBound_min_mem_three_points` and `corollary1_sharp`
  establish global optimality in $\{stepSize1\ R\ S,\ stepSize2Sharp\ R\ S\ c,\ stepSize3\ R\ S\ c\}$
  using $\eta_2^* = \sqrt{S(2c - S)/(1 - R^2)}$, together with the boundary regimes $c \le S$
  (`corollary1_le_S`) and $R = 0$ (`corollary1_R_zero`).

### 3. Finite-Iteration Term in Theorem 4.2 (`main.tex:440-447, 1104-1118`)

- **Compiled statement**: Theorem 4.2 (`main.tex:444`) states that
  $\min_{k < K} f(w_k) \le f^* + L\bigl[\Gamma(c_0) + \frac{c_0}{2\eta K}\bigr]^p$ with
  $c_0 = \|w_0 - w^*\|$.
- **Note**: In the appendix induction (`main.tex:1118`), $\|w_{k+1} - w^*\|^2 \le
  \|w_k - w^*\|^2 - 2\eta\delta$ is written with $\|w_k - w^*\|$ unsquared on the right-hand side,
  dropping the square on $c_0^2$ and yielding $c_0 / (2\eta K)$ instead of $c_0^2 / (2\eta K)$.
- **Counterexample**: On $\mathbb{R}^2$ with $f(w) = \|w\|$ ($p = 1$, $L = 1$), $w_0 = (10, 0)$,
  $w^* = (0, 0)$, $\eta = 1$, $K = 1$, $R = \frac{1}{100}$, and $S = 0$, every hypothesis of
  Theorem 4.2 holds, yet $\min_{k < 1} f(w_k) = 10 > 5.59995 = \Gamma(10) + \frac{10}{2}$
  (`erratum3_theorem2_counterexample`).
- **Resolution**: `Papers.arxiv_2301_01651.theorem2_sharp` proves the bound with the quadratic
  horizon term $c_0^2 / (2\eta K)$.

### 4. Sign and Measurability in Lemma 7.3 (`main.tex:1217-1222`)

- **Compiled statement**: Lemma 7.3 (`main.tex:1220`, citing Hu–Yu–Li 2016
  Lemma 2.4) states $\mathbb{E}[\langle \hat{g}(w), w^* - w \rangle \mid \mathcal{F}] \ge
  \bigl((f(w) - f^*)/L\bigr)^{1/p}$ whenever $w \notin \Omega^*$.
- **Note**: The inner-product difference is negated relative to Kiwiel (2001) Lemma 6 and
  Hu–Yu–Li (2016) Lemma 2.4, which require $\langle \hat{g}(w), w - w^* \rangle \ge 0$ (and also
  assume $\mathcal{F}$-measurability of $w$ and integrability of $\langle \hat{g}(w), w - w^*
  \rangle$).
- **Counterexample**: On $\mathbb{R}^2$ with $f(w) = \|w\|$, $w = (1, 0)$, $w^* = 0$, and
  $\hat{g}(w) = (1, 0)$, $\mathbb{E}[\langle \hat{g}(w), w^* - w \rangle \mid \mathcal{F}] = -1
  < 1 = ((f(w) - f^*)/L)^{1/p}$ (`erratum4_lemma2_counterexample`).
- **Resolution**: `Papers.arxiv_2301_01651.hu_lemma24_ae` and `hu_lemma24_condExp` formalize
  the corrected inner product $\langle \hat{g}(w), w - w^* \rangle$ with explicit measurability
  and integrability hypotheses.

### 5. Floating-Point Error Exponent and Iterate Reference (`main.tex:380-383`)

- **Compiled statement**: Section 3.2 (`main.tex:380-383`) asserts that from
  $\|\delta_{1k}\|_\infty \le c\delta_0$ and $\|\delta_{2k}\|_\infty \le \delta_0$, it follows that
  $R^2 \le c\delta_0\|g_k\|$ and $S^2 \le \delta_0\|w_k\|$.
- **Note**: From `norm_hadamardMul_le_of_coord_le`, the sharp Euclidean bounds are
  $\|r_k\| \le c\delta_0\|g_k\|$ and $\|s_k\| \le \delta_0\|w_k - \eta(g_k + r_k)\|$: the printed
  formulas square the left-hand sides without squaring the right-hand sides and substitute $w_k$
  for $w_k - \eta(g_k + r_k)$.
- **Counterexamples**: `erratum5_R_sq_counterexample`, `erratum5_S_sq_counterexample`, and
  `erratum5_S_sq_zero_w_counterexample` witness both discrepancies in $\mathbb{R}^2$ (for example
  at $w = 0$, $\delta_0 \|w\| = 0 < 25 = \|s\|^2$).
- **Resolution**: `Papers.arxiv_2301_01651.norm_hadamardMul_le_of_coord_le` (`Defs.lean`)
  establishes the dimension-free linear bound $\|x \odot \delta\| \le M \|x\|$ when
  $\forall i,\, |\delta_i| \le M$.

### 6. Restarted Sequence and Existence of $y_\delta$ in Theorem 4.3 Proof (`main.tex:1193-1201`)

- **Compiled statement**: In the proof of Theorem 4.3 (`main.tex:1193-1201`), for $\delta > 0$ and
  $\Omega_\delta = \Omega \cap \mathcal{S}_{f,a}$ with
  $a = f^* + L\bigl[\frac{\eta}{2}(1 + V) + \frac{W}{2\eta} + \delta\bigr]^p$, the proof states
  that continuity of $f$ implies the existence of $y_\delta \in \Omega$ with
  $f(y_\delta) = f^* + L\delta^p$, and defines the restarted sequence
  $\tilde{w}_{k+1} = \pi_\Omega[\eta w_k - \eta \hat{g}(\tilde{w}_k)]$ when
  $\tilde{w}_k \notin \Omega_\delta$ and $y_\delta$ otherwise.
- **Note**: Even when $f$ is continuous and quasiconvex and $\Omega$ is compact and convex
  satisfying Hölder growth $(p, L)$, $f^* + L\delta^p$ need not lie in $f(\Omega)$ for all
  $\delta > 0$, so $y_\delta \in \Omega$ need not exist. Moreover, the branch formula
  $\pi_\Omega[\eta w_k - \eta \hat{g}(\tilde{w}_k)]$ mixes $w_k$ (scaled by an extra $\eta$)
  with $\tilde{w}_k$ and omits the noise terms $r_k, s_k$.
- **Counterexample**: On $\mathbb{R}^2$ with $f(w) = \|w\|$ (continuous, quasiconvex, Hölder
  growth $(1, 1)$), $\Omega = \overline{B}(0, 1)$ (compact, convex), and $\delta = 2$,
  $f^* + 1 \cdot \delta^1 = 2$, yet $f(y) \le 1$ for all $y \in \Omega$
  (`Papers.arxiv_2301_01651.erratum6_theorem3_restart_counterexample` in
  `Papers/arxiv_2301_01651/ErrataAndWitnesses.lean`).
- **Resolution**: `Papers.arxiv_2301_01651.theorem3_of_condExp` and `theorem3_of_indep`
  (`Stochastic.lean`) avoid any auxiliary point $y_\delta$ by analyzing the stopped process on the
  tail non-entry events $E_m = \{\omega \mid \forall j \le m,\, A \le f(w_{K+j}(\omega))\}$ and
  applying Robbins–Siegmund (`robbins_siegmund_zero_beta`).

### 7. Subnormal Lower Bound and Rounding Error Sign in Eq. (2) (`main.tex:354-358`)

- **Compiled statement**: Section 3.2 (Eq. (2), `main.tex:354-358`, `arXiv:2301.01651v1`)
  defines $\mathbb{F} = \{\pm m \times \beta^{e-t}: 0 \le m < \beta^t,\, e_{\min} \le e \le
  e_{\max}\}$ without separate subnormal exponents and states that for
  $x \in [\beta^{e_{\min}-t}, \beta^{e_{\max}}(1 - \beta^{-t})]$ (and in particular for
  $x \operatorname{op} y$ with $x, y \in \mathbb{F}$),
  $\mathrm{fl}(x \operatorname{op} y) = (x \operatorname{op} y)(1 + \delta_0)$ with
  $\delta_0 \le \beta^{1-t}$.
- **Discrepancies**:
  1. *Subnormal range*: for $x$ in the subnormal interval
     $[\beta^{e_{\min}-t}, \beta^{e_{\min}-1})$, the minimum spacing in $\mathbb{F}$ is
     $\beta^{e_{\min}-t}$, so relative rounding errors can reach $\Omega(1) > \beta^{1-t}$ even
     for a product $x = a \cdot b$ of two representable numbers $a, b \in \mathbb{F}$. The uniform
     relative-error guarantee $|\delta_0| \le \beta^{1-t}$ holds only on the normal range
     $|x| \in [\beta^{e_{\min}-1}, \beta^{e_{\max}}(1 - \beta^{-t})]$.
  2. *Missing absolute value*: Eq. (2) writes $\delta_0 \le \beta^{1-t}$ without
     $|\cdot|$, which fails to exclude large negative relative errors such as $\delta_0 = -1$.
- **Counterexamples**:
  1. In `bfloat16` ($\beta = 2$, $t = 8$, $e_{\min} = -126$, $e_{\max} = 127$), the representable
     numbers $a = 48 \cdot 2^{-134} \in \mathbb{F}$ and $b = 2^{-5} \in \mathbb{F}$ satisfy
     $x = a b = 3 \cdot 2^{-135} \in [2^{-134}, 2^{127}(1 - 2^{-8})]$, yet every
     $y \in \mathbb{F}$ is a multiple of $2^{-134}$, forcing
     $|y - x| \ge 2^{-135} = \frac{1}{3}|x| > \frac{1}{128}|x|$
     (`Papers.arxiv_2301_01651.erratum7_operror_subnormal_counterexample` in
     `Papers/arxiv_2301_01651/ErrataAndWitnesses.lean`).
  2. For $x = 1 \in \mathbb{F}$ and $y = 0 \in \mathbb{F}$ (with $\beta = 2$, $t = 8$,
     $e_{\min} = -126$, $e_{\max} = 127$), taking $\delta_0 = -1$ satisfies $y = x(1 + \delta_0)$
     and $\delta_0 \le 2^{-7}$, while violating `FloatingPoint.IsFloatRound (floatUnitRoundoff 2 8) 1 0`
     (`Papers.arxiv_2301_01651.erratum7_operror_sign_counterexample`).
- **Resolution**: `Papers.arxiv_2301_01651.exists_mem_floatSystem_isFloatRound` (`Defs.lean`)
  proves relative rounding accuracy `floatUnitRoundoff β t = β ^ (1 - t)` over the repaired
  normal range `(β : ℝ) ^ (eMin - 1) ≤ |x| ≤ (β : ℝ) ^ eMax * (1 - (β : ℝ) ^ (-(t : ℤ)))`,
  and `Papers.arxiv_2301_01651.isFloatRound_of_opError` (`Defs.lean`) enforces the symmetric
  bound `|δ₀| ≤ floatUnitRoundoff β t`.

### 8. Explicit Domain, Totalization, and Stochastic Hypotheses (`main.tex:399-491`)

- **Theorem 4.1 (`main.tex:399-410` $\to$ `Papers.arxiv_2301_01651.theorem1`)**:
  makes explicit `Ω.Nonempty`, `Convex ℝ Ω` (required for non-expansiveness of the convex
  projection $\mathsf{P}_\Omega$, left implicit in Theorem 4.1 though stated in Theorem 4.3 at
  `main.tex:469`), `0 < η` (guarding $S / \eta$), `0 ≤ S`, and `∀ k, g k ≠ 0` (guarding
  normalization $g_k / \|g_k\|$), while relaxing $\|r_k\| < R < 1$ to $\|r_k\| \le R$ and
  omitting unused quasiconvexity beyond quasi-subgradient membership.
- **Corollary 1 and Theorem 4.2 (`main.tex:414-447` $\to$ `corollary1_sharp`, `theorem2_sharp`)**:
  `corollary1_sharp` makes explicit the interior regime `0 < R < 1`, `0 < S < c`, `0 < L`, `0 < p`
  (with boundary regimes handled separately in `corollary1_le_S` and `corollary1_R_zero`);
  `theorem2_sharp` makes explicit `0 < K`, `0 < η`, `0 ≤ S`, and `∀ k, g k ≠ 0`, while relaxing
  $\|r_k\| < R$ to $\|r_k\| \le R$.
- **Theorem 4.3 (`main.tex:468-472` $\to$ `theorem3`, `theorem3_indep`)**:
  makes explicit `0 < η` (guarding $W / (2\eta)$), adaptedness `StronglyAdapted ℱ w` to a
  filtration `ℱ`, initial second-moment integrability `Integrable (fun ω ↦ ‖w 0 ω‖ ^ 2) P`,
  measurability and $L^2$-integrability of $g_k, r_k, s_k$, and either conditional-moment
  martingale-difference conditions (`theorem3` / `theorem3_of_condExp`) or stepwise independence
  of $(r_k, s_k)$ from $\mathcal{F}_k \vee \sigma(g_k)$ together with $\mathbb{E}[\langle r_k, s_k
  \rangle] = 0$ (`theorem3_indep` / `theorem3_of_indep`), while relaxing continuity of $f$ to
  `Measurable f` and variance equalities to upper bounds.
- **Corollary 2 and large-dimension remark (`main.tex:486-491` $\to$ `corollary2`, `stochOptStepSize_tendsto_div`)**:
  `corollary2` makes explicit `0 < d`, `0 < σs`, and `0 < η` (avoiding degenerate $W = 0$ where
  $\eta^* = 0$), and `stochOptStepSize_tendsto_div` makes explicit `0 < σr` and `0 ≤ σs`.

## Source & Attribution

- **Title**: *On the Convergence of Stochastic Gradient Descent in Low-precision Number Formats*
- **Author(s)**: Matteo Cacciola, Antonio Frangioni, Masoud Asgharian, Alireza Ghaffari, Vahid Partovi Nia
- **Copyright**: Copyright © 2023 Matteo Cacciola, Antonio Frangioni, Masoud Asgharian, Alireza Ghaffari, Vahid Partovi Nia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.01651 (`arXiv:2301.01651v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied. See `README.md ## Formalization Notes`.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and proofs from
Sections 3–4 and Supplementary Materials Section 1 of `main.tex`
(`arXiv:2301.01651v1`) are formalized inside `namespace Papers.arxiv_2301_01651` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical MNIST
logistic-regression training runs and neural-network loss-landscape plots in Section 5 and
Supplementary Materials Sections 2–3 lie outside the scope of formal proof, while the exact
analytical radial objective $f(w) = 3\|w\|^{1/5}$ of Section 5.1 is instantiated as joint
deterministic, stochastic, and floating-point witnesses in `ErrataAndWitnesses.lean`.

Seven mathematical discrepancies identified in `arXiv:2301.01651v1` (`main.tex`), together with
the standard domain, convexity, adaptedness, and integrability hypotheses made explicit for
soundness, are documented with compiling counterexamples and adjusted formulations in
`## Formalization Notes`.

## Module Map

- **`Papers/arxiv_2301_01651/Defs.lean`** (Section 3, Section 4):
  deterministic radius bound `gammaBound`, candidate step sizes (`stepSize1`, `stepSize2Paper`,
  `stepSize2Sharp`, `stepSize3`), stochastic radius `stochErrorBound` and `stochOptStepSize`,
  quadratic subproblem `quadObj` / `IsQuadObjFeasible` (`lemma1SharpBound`, `lemma1PaperBound`),
  floating-point set `FloatSystem` (`zero_mem_floatSystem`, `abs_le_of_mem_floatSystem`,
  `exists_mem_floatSystem_isFloatRound`), `floatUnitRoundoff`, low-precision SGD step `fpSgdStep`,
  coordinate rounding `fpSgdStep_coord_isFloatRound`, exact error reformulation
  `fpSgdStep_eq_absError`, and dimension-free norm bound `norm_hadamardMul_le_of_coord_le`.
- **`Papers/arxiv_2301_01651/Deterministic.lean`** (Section 4.1, Supplementary Materials Section 1):
  Lemma 7.1 (`quadObj_le_sharp`, `quadObj_le_paper`), repaired attainment Corollary 3 in dimension
  $d \ge 2$ (`exists_feasible_quadObj_eq_sharp`, `exists_feasible_quadObj_eq_paper_iff`),
  Lemma 7.2 / Kiwiel (2001) Lemma 6 (`kiwiel_lemma6`), one-step descent `det_step_norm_sq_sub_le`,
  Theorem 4.1 (`theorem1`), non-monotonicity witness (`gammaBound_not_mono_eta_witness`),
  amended Corollary 1 (`gammaBound_min_mem_three_points`, `corollary1_sharp`,
  `corollary1_le_S`, `corollary1_R_zero`), amended Theorem 4.2 (`theorem2_sharp`,
  `theorem2_sharp_finset`), and floating-point convergence corollaries (`fpSgdStep_theorem1`,
  `fpSgdStep_theorem2_sharp`).
- **`Papers/arxiv_2301_01651/Stochastic.lean`** (Section 4.2, Supplementary Materials Section 1):
  Definition 4.1 (`unitNoisyQuasiSubgrad_iff`), repaired Lemma 7.3 / Hu–Yu–Li Lemma 2.4
  (`hu_lemma24_ae`, `hu_lemma24_condExp`), Lemma 7.4 / Hu–Yu–Li Lemma 2.5
  (`robbins_siegmund_zero_beta`), Theorem 4.3 under conditional expectation and independence
  hypotheses (`theorem3_of_condExp`, `theorem3_of_indep`, `theorem3`, `theorem3_indep`),
  Corollary 2 (`stochOptStepSize_min`, `stochOptStepSize_min_eq_iff`, `corollary2`), and
  large-dimension limit `stochOptStepSize_tendsto_div`.
- **`Papers/arxiv_2301_01651/ErrataAndWitnesses.lean`**:
  compiling counterexamples for all seven verified discrepancies in `## Formalization Notes` (including
  `erratum7_operror_subnormal_counterexample` and `erratum7_operror_sign_counterexample`) and
  joint intended-domain witnesses (`section5_1_deterministic_witness`,
  `section5_1_stochastic_witness`, and `bfloat16_floatSystem_fpSgdStep_witness`) instantiating
  `FloatSystem`, `fpSgdStep`, `theorem1`, `theorem2_sharp`, `fpSgdStep_theorem1`,
  `fpSgdStep_theorem2_sharp`, and `theorem3_indep` on the Section 5.1 model $f(w) = 3\|w\|^{1/5}$
  over $\mathbb{R}^{40}$.
- **`## Formalization Notes`**: statement discrepancies and repairs for
  `arXiv:2301.01651v1`.

### Supporting Reusable Modules

- **`PaperLib/Optimization/NonsmoothOptimization/QuasiSubgradient.lean`**:
  strict-sublevel characterization of quasiconvexity (`Convex.quasiconvexOn_iff_convex_lt`),
  Greenberg–Pierskalla/Plastria quasi-subdifferential (`Optimization.quasiSubdiff`),
  Hölder growth condition (`Optimization.HasHolderGrowth`), Kiwiel (2001) Lemma 6,
  Hu–Yu–Li (2016) Lemma 2.4 (`Optimization.IsUnitNoisyQuasiSubgrad`,
  `Optimization.le_condExp_inner_sub_of_hasHolderGrowth`), and radial power witnesses.
