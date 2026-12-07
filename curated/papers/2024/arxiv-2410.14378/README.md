# Formalization of `arXiv:2410.14378v1` in Lean 4

Formalization of Rosa M. Fernández-Alcalá, José D. Jiménez-López, Nicolas Le Bihan, and Clive Cheong
Took, *"An Optimal Linear Fusion Estimation Algorithm of Reduced Dimension for T-Proper Systems with
Multiple Packet Dropouts"* (`arXiv:2410.14378v1`, *Sensors* 2023, 23(8), 4047; DOI:
`10.3390/s23084047`) in Lean 4 (`v4.36.0`, `module` system). All results in
`Papers.arxiv_2410_14378` and the companion `PaperLib.Algebra.Multicomplex.Star` module are
verified with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero megatheorems and zero external conjecture hypotheses.

## Formalization Notes

The notes below record three mathematical discrepancies identified while formalizing the compiled
source `template.tex` (`arXiv:2410.14378v1`, *Sensors* 2023,
23(8), 4047) in Lean 4 under standard Lean axioms. For each item below,
`Papers/arxiv-2410.14378/Sharpness.lean` provides a machine-checked counterexample on a genuine
2D multi-sensor `TessarinePacketDropoutModel` instance over `canonicalMeasure` satisfying all
standing assumptions of the paper, and the corresponding theorems in `Augmented.lean`,
`PropernessModel.lean`, `FilterDefs.lean`, `FusionFilter.lean`, and `Invertibility.lean` prove
the amended statements.

---

### 1. Bernoulli Probability Pairing for $\mathbb{T}_2$-Properness in Proposition 1(2), Eq. (7), and Section 5

- **Compiled location (`arXiv:2410.14378v1`)**: `template.tex:519` (Proposition 1(2)),
  `template.tex:551-566` (Eq. (7) and the unnumbered display defining
  $\boldsymbol{\Pi}_a^{(i)}(t), \boldsymbol{\Pi}_b^{(i)}(t)$),
  `template.tex:943, 958-969` (Section 5.1, Cases 6–10), and `template.tex:1025-1032`
  (Section 5.2, Cases 16–20).
- **Literal claim**: Under Definition 1 ($\eta\eta' = \eta''$, $\eta'\eta'' = \eta$,
  $\eta''\eta = -\eta'$) and the involutions $x^* = x_r - \eta x_\eta + \eta' x_{\eta'} -
  \eta'' x_{\eta''}$ and $\bar{\mathbf{x}}(t) = [\mathbf{x}^{\mathsf{T}}, \mathbf{x}^{*\mathsf{T}},
  \mathbf{x}^{\eta\mathsf{T}}, \mathbf{x}^{\eta''\mathsf{T}}]^{\mathsf{T}}$, Proposition 1(2)
  states that joint $\mathbb{T}_2$-properness of $\mathbf{x}(t)$ and $\mathbf{y}^{(i)}(t)$
  follows when the Bernoulli dropout parameters satisfy
  \[
    p_{j,r}^{(i)}(t) = p_{j,\eta}^{(i)}(t), \qquad p_{j,\eta'}^{(i)}(t) = p_{j,\eta''}^{(i)}(t),
  \]
  and Eq. (7) (together with the unnumbered display following it) defines
  $\boldsymbol{\Pi}_2^{(i)}(t)$ with
  $\boldsymbol{\Pi}_a^{(i)}(t) = \mathrm{diag}(p_{j,r}^{(i)}(t) + p_{j,\eta'}^{(i)}(t))$ and
  $\boldsymbol{\Pi}_b^{(i)}(t) = \mathrm{diag}(p_{j,r}^{(i)}(t) - p_{j,\eta'}^{(i)}(t))$ so that
  $\bar{\boldsymbol{\Pi}}_2^{\vec{\boldsymbol{\gamma}}}(t) = [\boldsymbol{\Pi}_2(t), \mathbf{0}]
  = \boldsymbol{\Pi}_2(t)\boldsymbol{\Delta}_2$.
- **Note**: Because $u u^* = 1$ for every tessarine basis unit $u \in \{1, \eta, \eta',
  \eta''\}$, every entry of $\boldsymbol{\mathcal{T}} \mathrm{diag}(p_r, p_\eta, p_{\eta'},
  p_{\eta''}) \boldsymbol{\mathcal{T}}^{\mathsf{H}}$ is purely real
  (`matT_diagonal_matT_conjTranspose_apply` in `Augmented.lean`): its $(0, 2)$ and $(1, 3)$
  block entries equal
  \[
    \frac{1}{4}\bigl(p_r + p_\eta - p_{\eta'} - p_{\eta''}\bigr),
  \]
  and its $(0, 3)$ and $(1, 2)$ block entries equal
  \[
    \frac{1}{4}\bigl(p_r - p_\eta - p_{\eta'} + p_{\eta''}\bigr).
  \]
  All four off-block entries $(0, 2)$, $(0, 3)$, $(1, 2)$, and $(1, 3)$ of
  $\boldsymbol{\mathcal{T}}_2 \mathrm{diag}(p_r, p_\eta, p_{\eta'}, p_{\eta''})
  \boldsymbol{\mathcal{T}}^{\mathsf{H}}$ vanish simultaneously if and only if $p_r = p_{\eta'}$
  and $p_\eta = p_{\eta''}$. Consequently:
  1. Under the paper's literal pairing $p_r = p_\eta$ and $p_{\eta'} = p_{\eta''}$ (Cases 6–10
     and 16–20), the $(0, 2)$ entry equals $\frac{1}{2}(p_r - p_{\eta'})$
     (`matTk_two_diagonal_matT_conjTranspose_entry_zero_two` in `Augmented.lean`), which is
     nonzero whenever $p_r \neq p_{\eta'}$ (evaluating to $-1/20 \neq 0$ for Case 6 with
     $p_r = 1/10$ and $p_{\eta'} = 2/10$). Thus $\bar{\boldsymbol{\Pi}}_2^{\vec{\boldsymbol{\gamma}}}(t)
     = \boldsymbol{\Pi}_2(t)\boldsymbol{\Delta}_2$ fails for **every** $2nR \times 2nR$ matrix
     $\boldsymbol{\Pi}_2(t)$, and $E[\mathbf{y}(2)(\mathbf{y}(1)^{\eta})^*]$ fails to vanish so
     $\mathbf{y}(t)$ is not $\mathbb{T}_2$-proper.
  2. Under the algebraically required pairing $p_r = p_{\eta'}$ and $p_\eta = p_{\eta''}$, all
     four off-block entries $(0, 2)$, $(0, 3)$, $(1, 2)$, and $(1, 3)$ vanish, while the
     $(0, 0)$ and $(1, 1)$ diagonal blocks equal $\frac{1}{2}(p_r + p_\eta)$ and the $(0, 1)$ and
     $(1, 0)$ blocks equal purely real $\frac{1}{2}(p_r - p_\eta)$. Hence the unnumbered display
     following Eq. (7) uses $p_{j,\eta}^{(i)}(t)$ in place of $p_{j,\eta'}^{(i)}(t)$:
     \[
       \boldsymbol{\Pi}_{a}^{(i)}(t) = \mathrm{diag}\bigl(p_{j,r}^{(i)}(t) + p_{j,\eta}^{(i)}(t)\bigr),
       \qquad
       \boldsymbol{\Pi}_{b}^{(i)}(t) = \mathrm{diag}\bigl(p_{j,r}^{(i)}(t) - p_{j,\eta}^{(i)}(t)\bigr),
     \]
     which is real symmetric and therefore Hermitian (`matPi2` and `matPi2_isHermitian` in
     `Augmented.lean`).
- **Counterexample (`Sharpness.lean`)**: `erratum1_prop1_T2_literal_pairing_counterexample` on
  `erratum1Spec.toModel` (a 2D single-sensor model with $\mathbf{x}(0) = \mathbf{0}$,
  $\mathbf{u} = \mathbf{0}$, $\mathbf{F} = \mathbf{0}$, $\vec{\mathbf{R}}(t) = 4\mathbf{I}$, and
  Case 6 probabilities $p_r = p_\eta = 1/10$, $p_{\eta'} = p_{\eta''} = 2/10$) proves that all
  $\mathbb{T}_2$-properness hypotheses on $(\mathbf{x}(0), \mathbf{u}, \bar{\boldsymbol{\Phi}},
  \mathbf{v}, (\mathbf{u}, \mathbf{v}))$ and the literal pairing hold, yet
  `M.matBarPiK 2 _ 2 ((), 0, 0) ((), 2, 0) = -1/20 ≠ 0` (so `M.matBarPiK 2 _ 2 ≠ Pi2 * matDeltaK 2`
  for all `Pi2`, in particular `literalMatPiK2 M 2`) and `¬ IsT2Proper P (M.availObs ())` (via
  the nonzero $(0, 2)$ entry $1/5$ of $\boldsymbol{\Gamma}_{\vec{\mathbf{y}}}(2, 1)$).
- **Formalization**: State Proposition 1(2) (`prop1_joint_T2`) and Theorem 1(2)
  (`theorem1_T2_proper_filter`, `theorem1_T2_proper_filter_of_posDef_noise`) under
  $p_{j,\eta'}^{(i)}(t) = p_{j,r}^{(i)}(t)$ and $p_{j,\eta''}^{(i)}(t) = p_{j,\eta}^{(i)}(t)$
  with purely real `matPi2` having $\boldsymbol{\Pi}_a = \mathrm{diag}(p_r + p_\eta)$ and
  $\boldsymbol{\Pi}_b = \mathrm{diag}(p_r - p_\eta)$
  (`matTk_two_diagonal_matT_conjTranspose_eq`).

---

### 2. State-Properness Necessity on Singular / Zero-Divisor Covariances in Proposition 1(1)–(2)

- **Compiled location (`arXiv:2410.14378v1`)**: `template.tex:489-495` (Proposition 1(1)) and
  `template.tex:501-515` (Proposition 1(2)).
- **Literal claim**: Proposition 1(1) and Proposition 1(2) state unconditional equivalences ("if and
  only if") asserting that if $\mathbf{x}(t)$ is $\mathbb{T}_k$-proper ($k = 1, 2$), then
  $\mathbf{x}(0)$ is $\mathbb{T}_k$-proper, $\mathbf{u}(t)$ is $\mathbb{T}_k$-proper, and
  $\bar{\boldsymbol{\Phi}}(t)$ is $\mathbb{T}_k$-block-diagonal ($\mathbf{F}_2(t) = \mathbf{F}_3(t)
  = \mathbf{F}_4(t) = \mathbf{0}$ for $k = 1$, and $\mathbf{F}_3(t) = \mathbf{F}_4(t) = \mathbf{0}$
  for $k = 2$).
- **Note**: In the commutative non-division algebra $\mathbb{T}$, the state recursion gives
  $\bar{\boldsymbol{\Phi}}(t) \boldsymbol{\Gamma}_{\bar{\mathbf{x}}}(t, t) =
  \boldsymbol{\Gamma}_{\bar{\mathbf{x}}}(t + 1, t)$, so the necessary condition deduced from
  $\mathbb{T}_k$-properness of $\mathbf{x}(t)$ is block-diagonality of the matrix product
  $\bar{\boldsymbol{\Phi}}(t)\boldsymbol{\Gamma}_{\bar{\mathbf{x}}}(t, t)$, not of
  $\bar{\boldsymbol{\Phi}}(t)$ alone when $\boldsymbol{\Gamma}_{\bar{\mathbf{x}}}(t, t)$ is
  singular (e.g., supported on a zero-divisor ideal $e_+\mathbb{T}$ with $e_+ = (1 + \eta')/2$).
- **Counterexample (`Sharpness.lean`)**: `erratum2_prop1_singular_cov_necessity_counterexample` on
  `erratum2Spec.toModel` constructs a 2D model where $\mathbf{x}(0)$ is nonzero and
  $\mathbb{T}_1$-proper with covariance $\boldsymbol{\Gamma}_{\bar{\mathbf{x}}}(0, 0) \neq \mathbf{0}$
  supported on $e_+\mathbb{T}$, $\mathbf{u} = \mathbf{0}$, and $\mathbf{F}_3(0) = e_+\mathbf{I}_2
  \neq \mathbf{0}$. Because $e_+ x(0)^{\eta} = 0$ pointwise, $\mathbf{x}(t) = \mathbf{0}$ for
  all $t \ge 1$, so $\mathbf{x}$ is both $\mathbb{T}_1$-proper and $\mathbb{T}_2$-proper for all
  $t$, while $\bar{\boldsymbol{\Phi}}(0)$ is neither $\mathbb{T}_1$- nor $\mathbb{T}_2$-block-diagonal.
- **Formalization**: Establish unconditional necessity `prop1_state_T1_necessity` and
  `prop1_state_T2_necessity` with `IsBlockDiagTk (barPhi (M.F t) * M.gammaBarX t)`, and establish
  the full equivalences `prop1_state_T1_iff_of_isUnit` and `prop1_state_T2_iff_of_isUnit` under
  the invertibility hypothesis `∀ t, IsUnit (M.gammaBarX t)`.

---

### 3. Initial Boundary at $t = 1$ (and $t = 2$) in Theorem 1 and Appendix A

- **Compiled location (`arXiv:2410.14378v1`)**: `template.tex:674` ($\mathbf{H}_k(t)$),
  `template.tex:693-716` (Eq. (14) and $\boldsymbol{\Psi}_2(t)$),
  `template.tex:731-732` (the unnumbered $\boldsymbol{\Gamma}_{\bar{\mathbf{x}}\vec{\mathbf{y}}}$
  display in Theorem 1), `template.tex:740` (the unnumbered $\boldsymbol{\Gamma}_{\vec{\mathbf{y}}}$
  display in Theorem 1), and Appendix A (`template.tex:1161, 1190`).
- **Literal claim**: Theorem 1 writes uniform formulas for all $t \ge 1$:
  - $\mathbf{H}_k(t) = \mathbf{S}_k(t)\boldsymbol{\Pi}_k(t)\boldsymbol{\Omega}_k^{-1}(t)$,
  - Eq. (14) for $\boldsymbol{\Omega}_k(t)$ with Hadamard covariance
    terms involving $\mathrm{Cov}(\vec{\boldsymbol{\gamma}}^r(t))$ and $\boldsymbol{\Pi}_k(t)
    \boldsymbol{\mathcal{C}}_k \mathbf{P}_k(t|t-1) \boldsymbol{\mathcal{C}}_k^{\mathsf{T}}
    \boldsymbol{\Pi}_k(t)$,
  - $\boldsymbol{\Psi}_2(t) = \boldsymbol{\Upsilon}^{\mathsf{H}}\boldsymbol{\mathcal{C}}
    \bigl(\bar{\boldsymbol{\Phi}}(t-1)\boldsymbol{\Gamma}_{\bar{\mathbf{x}}\vec{\mathbf{y}}}(t-1,t-1)
    + \vec{\mathbf{S}}(t-1)\bar{\boldsymbol{\Pi}}^{\vec{\gamma}}(t-1)\bigr)\boldsymbol{\Upsilon}$
    for $t \ge 2$,
  - and typographically prints $\boldsymbol{\Gamma}_{\bar{\mathbf{x}}}(t,t)$ instead of
    $\boldsymbol{\Gamma}_{\bar{\mathbf{x}}}(1,1)$ on the `t = 1` lines of the unnumbered
    $\boldsymbol{\Gamma}_{\bar{\mathbf{x}}\vec{\mathbf{y}}}$ and
    $\boldsymbol{\Gamma}_{\vec{\mathbf{y}}}$ displays in Theorem 1.
- **Note**: By the model's explicit initialization $\mathbf{y}^{(i)}(1) = \mathbf{z}^{(i)}(1)$
  (`template.tex:418`), the Bernoulli packet-dropout vector $\boldsymbol{\gamma}^{(i)}(1)$ does not
  act on the observation at $t = 1$, so $\bar{\boldsymbol{\mathcal{D}}}^{\vec{\boldsymbol{\gamma}}}(1)$
  is replaced by $\mathbf{I}$ at $t = 1$. Whenever $p_{j,\nu}^{(i)}(1) < 1$ and $\mathbf{S}(1) \neq \mathbf{0}$,
  evaluating the $t \ge 2$ formulas at $t = 1$ (and $t = 2$ for $\boldsymbol{\Psi}_2(2)$) introduces
  spurious factors of $\boldsymbol{\Pi}_k(1)$ and $\bar{\boldsymbol{\Pi}}^{\vec{\gamma}}(1)$,
  producing a suboptimal one-step predictor $\hat{\mathbf{x}}_k^{\mathrm{lit}}(2|1)$ and an
  incorrect innovation covariance $\boldsymbol{\Omega}_k^{\mathrm{lit}}(1)$.
- **Counterexample (`Sharpness.lean`)**: `erratum3_theorem1_boundary_and_gain_counterexample` on
  `erratum3Spec.toModel` (a 2D $\mathbb{T}_1$-proper model with $\mathbf{F} = \mathbf{0}$,
  $\mathbf{u} = \mathbf{v}$ with $\vec{\mathbf{R}}(t) = 4\mathbf{I}$, $\mathbf{S}_1(1) =
  4\boldsymbol{\mathcal{C}}_1^{\mathsf{T}} \neq \mathbf{0}$, and $p = 1/2 < 1$) proves that all
  Theorem 1 hypotheses hold, yet:
  1. `literalOmega1 M = 4 I ≠ 8 I = M.matOmegaK 1 _ M.matPiK1 1 = Γ_{ε₁(1), ε₁(1)}`,
  2. `literalGammaBarXYPrev2 M = 2 𝒞ᵀ ≠ 4 𝒞ᵀ = M.gammaBarXYPrev 2 = Γ_{x̄(2), y⃗(1)}`, and
  3. the unsplit predictor `literalHatX1Pred2 M` fails `IsLLMSProj` and has strictly larger MSE
     than `M.hatXKPred 1 _ M.matPiK1 2` (`1` vs `0` excess MSE).
- **Formalization**: Separate the exact $t = 1$ boundary branches in `FilterDefs.lean` and
  `SecondOrder.lean` ($\mathbf{H}_k(1) = \mathbf{S}_k(1)\boldsymbol{\Omega}_k^{-1}(1)$,
  $\boldsymbol{\Omega}_k(1) = \boldsymbol{\mathcal{C}}_k\mathbf{D}_k(1)\boldsymbol{\mathcal{C}}_k^{\mathsf{T}}
  + \mathbf{R}_k(1)$, $\boldsymbol{\Gamma}_{\bar{\mathbf{x}}\vec{\mathbf{y}}}(2,1) =
  \bar{\boldsymbol{\Phi}}(1)\boldsymbol{\Gamma}_{\bar{\mathbf{x}}\vec{\mathbf{y}}}(1,1) +
  \vec{\mathbf{S}}(1)$, and $\boldsymbol{\Gamma}_{\bar{\mathbf{x}}}(1,1)$ in the $t = 1$ initial
  conditions), while proving in `boundary_formulas_agree_when_prob_one` (`FilterDefs.lean`) that
  all literal formulas coincide identically whenever $p_{j,\nu}^{(i)}(1) = 1$.

## Source & Attribution

- **Title**: *An Optimal Linear Fusion Estimation Algorithm of Reduced Dimension for T-Proper
  Systems with Multiple Packet Dropouts*
- **Author(s)**: Rosa M. Fernández-Alcalá, José D. Jiménez-López, Nicolas Le Bihan, Clive Cheong
  Took
- **Copyright**: Copyright © 2023 Rosa M. Fernández-Alcalá, José D. Jiménez-López, Nicolas Le
  Bihan, Clive Cheong Took (`\copyrightyear{2023}` in `template.tex`)
- **Source**: https://arxiv.org/abs/2410.14378 (`arXiv:2410.14378v1`); DOI:
  https://doi.org/10.3390/s23084047; *Sensors* 2023, 23(8), 4047
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX scope**: Every mathematical definition, remark, proposition, theorem, and appendix
  derivation in the compiled body of `template.tex` (up to
  `\end{document}`, excluding uncompiled comments and `Definitions/journalnames.tex`) is formalized
  faithfully. The empirical benchmark figures (Figures 1–6) and runtime table (Table 1) comparing
  numerical QSL/QSWL vs. $\mathbb{T}_k$-proper execution plots are simulation output artifacts
  rather than mathematical theorems; for the two Section 5 simulation models, `SimulationModels.lean`
  formalizes:
  - **Example 1 (Section 5.1, `template.tex:809-983`)**: a Section-3-compatible 2D (`ι = Fin 2`)
    5-sensor adaptation (`example1T1Spec`, `example1T2Spec`) using the same 5 sensors, transition
    coefficient $F_1 = 0.3 + 0.3\eta + 0.1\eta' + 0.2\eta''$, coupling weights $\alpha$, variances
    $\beta$, and covariance parameters $(a, b, c)$ and $(d, e, f)$, with reversed noise coupling
    $u(t) = u_0(t) + \sum_r \alpha_r v^{(r)}(t)$ (rather than `template.tex:840`'s
    $v^{(i)} = \alpha_i u + w^{(i)}$, which induces nonzero cross-sensor noise covariance contrary
    to Section 3's cross-sensor independence assumption at `template.tex:403`) so $v^{(r)}$ remain
    mutually independent across sensors with covariance $\beta_r I$ while $u_0$ carries $(a, b, c)$
    and $\vec{\mathbf{S}}(t) \neq \mathbf{0}$; additionally `example1T2Spec` sets $F_2 = I_2 \neq 0$
    and uses the repaired Note 1 probability pairing to witness genuine semi-widely linear
    strictly $\mathbb{T}_2$-proper dynamics (`¬ IsT1Proper`).
  - **Example 2 (Section 5.2, `template.tex:985-1047`)**: an exact realization (`example2Model`) of
    the 2D single-sensor motion model with $F_1 = [[1, 0.04], [0, 1]]$, $\mathbf{x}(0) = \mathbf{0}$,
    $\mathbf{u}(t) = [0.0008, 0.04]^{\mathsf{T}}\varpi(t)$, exact real covariances for $\varpi$ and
    $\mathbf{v}$, exact Case 12 ($\mathbb{T}_1$-proper), and amended Case 17 ($\mathbb{T}_2$-proper
    under the Note 1 pairing).
- **Formalization notes repaired (see `## Formalization Notes`)**: Three statement-level discrepancies in the
  compiled preprint were repaired and paired with compiling genuine-carrier counterexamples in
  [`Sharpness.lean`](Papers/arxiv_2410_14378/Sharpness.lean): (1) the $\mathbb{T}_2$-proper Bernoulli pairing in Proposition
  1(2) and Eq. (7) (with the unnumbered display following it), (2) singular-covariance necessity in Proposition
  1(1)–(2), and (3) the $t = 1, 2$ boundary branches in Theorem 1 and Appendix A.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `PaperLib/Algebra/Multicomplex/Star.lean` | Reusable `StarRing`, `StarModule`, Euclidean `InnerProductSpace ℝ`, `BorelSpace`, Parseval identity, and `projℂ` matrix splitting on `Multicomplex ℝ n` |
| [`../arxiv-2410.14378.lean`](Papers/arxiv_2410_14378/) | Root export umbrella for `Papers.arxiv_2410_14378` |
| [`Tessarine.lean`](Papers/arxiv_2410_14378/Tessarine.lean) | Definition 1 ($\mathbb{T} = \mathrm{Multicomplex}\ \mathbb{R}\ 2$), basis $\{1, \eta, \eta', \eta''\}$, Klein four-group conjugations |
| [`Augmented.lean`](Papers/arxiv_2410_14378/Augmented.lean) | Real/augmented vectors, unitary transform $\mathcal{T}$, $\star$ product (Definition 3), reduced-dimension matrices $\mathcal{B}_k, \mathcal{T}_k, \Upsilon_k, \Delta_k, \mathcal{C}_k, \Pi_1, \Pi_2$ |
| [`Properness.lean`](Papers/arxiv_2410_14378/Properness.lean) | $L^2$ tessarine vectors, pseudo-correlations, Hadamard expectation lemmas, Definition 2 ($\mathbb{T}_1$/$\mathbb{T}_2$/cross/joint properness) |
| [`LLMS.lean`](Papers/arxiv_2410_14378/LLMS.lean) | $\mathbb{T}$-linear LLMS projection, MSE optimality, $\mathbb{T}_k$-proper dimension reduction (Remark 1 & Section 3 prose), innovations step |
| [`StateSpace.lean`](Papers/arxiv_2410_14378/StateSpace.lean) | Section 3 multi-sensor packet-dropout model, Remark 3 (`remark00`) moments, causal independence, Remark 5 (`remark1`) reduced-dimension blocks |
| [`SecondOrder.lean`](Papers/arxiv_2410_14378/SecondOrder.lean) | Single-sided independence factorizations and second-order recursions $\Gamma_{\bar{x}}, \Gamma_{\bar{x}\vec{y}}, \Gamma_{\vec{y}}$ |
| [`PropernessModel.lean`](Papers/arxiv_2410_14378/PropernessModel.lean) | Proposition 1 (`prooo`) sufficiency, sharp necessity, invertible `iff`, and repaired joint/cross-sensor properness |
| [`FilterDefs.lean`](Papers/arxiv_2410_14378/FilterDefs.lean) | Recursive filter/predictor operators, Appendix A innovation decomposition, and $p(1) = 1$ boundary unification |
| [`FusionFilter.lean`](Papers/arxiv_2410_14378/FusionFilter.lean) | Theorem 1 (`teo centralized filter`) and Appendix A (`Append1`) proving reduced and full WL LLMS optimality |
| [`Invertibility.lean`](Papers/arxiv_2410_14378/Invertibility.lean) | Positive-definite noise invertibility criterion for $\Omega_k(s)$ and Remark 6 (`r6`) reduced-dimension count |
| [`Examples.lean`](Papers/arxiv_2410_14378/Examples.lean) | Canonical `Measure.infinitePi` multi-sensor realizations and covariance criteria for Section 5 |
| [`SimulationModels.lean`](Papers/arxiv_2410_14378/SimulationModels.lean) | Non-degenerate joint intended-domain witnesses adapting Section 5.1 Example 1 and realizing Section 5.2 Example 2 |
| [`Sharpness.lean`](Papers/arxiv_2410_14378/Sharpness.lean) | Machine-checked counterexamples for all three entries in `## Formalization Notes` |

## Source Correspondence

| Source label (`template.tex`) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity notes | Status |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Definition 1 (`284-294`, `301-311`) | `Tessarine`, `eta`, `etaPrime`, `etaDoublePrime`, `conjAt`, `kleinMul` | $\mathbb{T}$ over $\mathbb{R}$ with units $\{\eta, \eta', \eta''\}$ and conjugations | Exact multiplication table, Euclidean norm identity, Klein $V_4$ involution laws | Canonical `Multicomplex ℝ 2`, `Multicomplex.Star` | Exact algebraic equivalence via bicomplex structure | `FAITHFUL` |
| Augmented transform (`312-324`) & Def 3 (`369-376`) | `realVec`, `augVec`, `matA`, `matT`, `starProd`, `matD`, `augVec_starProd` | Tessarine vector $\mathbf{x} \in \mathbb{T}^\iota$ | $\mathcal{T}^{\mathsf{H}}\mathcal{T} = \mathbf{I}$, $\bar{\mathbf{x}} = 2\mathcal{T}\mathbf{x}^r$, $\overline{\mathbf{x}\star\mathbf{y}} = \mathcal{D}^{\mathbf{x}}\bar{\mathbf{y}}$ | `Matrix`, `Multicomplex.Star`, `Fin 4 × ι` | Polymorphic over any finite index type $\iota$ | `GENERALIZES` |
| Definition 2 (`339-356`), Remark 1 (`358-365`) & Section 3 prose (`579`) | `IsL2`, `IsT1Proper`, `IsT2Proper`, `IsCrossT1Proper`, `IsCrossT2Proper`, `IsJointlyT1Proper`, `IsJointlyT2Proper`, `isLLMSProj_wl_of_proper_blockDiag` | Square-integrable random vectors on probability space $P$ | Exact zero pseudo-cross-correlation equivalences and WL-to-$\mathbb{T}_k$ LLMS projection coincidence | `MemLp · 2 P`, Bochner integral `pseudoCorr`, `IsLLMSProj` | Proved with full block-diagonal characterizations and Pythagorean MSE | `FAITHFUL` |
| State-space model (`386-422`), Remark 2 (`423-425`) & Remark 3 (`remark00`, `427-455`) | `TessarinePacketDropoutModel`, `state`, `availObs`, `realCorr_vecGammaReal`, `indepFun_gammaAt_past_and_signals` | Measurable $L^2$ zero-mean signals, uncorrelated white noises, independent Bernoulli dropouts | Stacked WL dynamics Eqs. (3)–(5), Remark 3 (`remark00`) moments, causal independence | `HasLaw`, `bernoulliMeasure`, `iIndepFun`, `IndepFun` | All standing independence assumptions verified jointly in `CanonicalSensorSpec.toModel` | `FAITHFUL` |
| Proposition 1 (`489-521`), Eq. (6) (`528-566`), Remark 5 (`remark1`, `568-576`) | `prop1_state_T1_of`, `prop1_state_T1_necessity`, `prop1_state_T1_iff_of_isUnit`, `prop1_joint_T1`, `prop1_state_T2_*`, `prop1_joint_T2`, `matBarPiK_one_eq`, `matBarPiK_two_eq` | $\mathbb{T}_k$-properness of $\mathbf{x}(0), \mathbf{u}, \mathbf{v}^{(r)}, (\mathbf{u}, \mathbf{v}^{(r)})$, block-diagonal $\bar{\boldsymbol{\Phi}}$, Bernoulli pairing | Joint/cross properness of $(\mathbf{x}, \mathbf{y}^{(r)})$, invertible `iff`, sharp singular-cov necessity, repaired $\boldsymbol{\Pi}_2$ | `IsBlockDiagBy`, `matUpsilonK`, `matDeltaK`, `matPi1`, `matPi2` | Repairs literal $\mathbb{T}_2$ pairing (`## Formalization Notes` #1) and singular necessity (`## Formalization Notes` #2) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Theorem 1 (`647-768`), Remark 6 (`r6`, `797-802`), Appendix A (`1144-1205`) | `theorem1_centralized_filter_reduced`, `theorem1_T1_proper_filter`, `theorem1_T2_proper_filter`, `theorem1_T1_proper_filter_of_posDef_noise`, `theorem1_T2_proper_filter_of_posDef_noise`, `boundary_formulas_agree_when_prob_one`, `reducedObs_card_eq` | Proposition 1 hypotheses plus invertible $\boldsymbol{\Omega}_k(s)$ (discharged by positive-definite noise + positive $p$) | Full WL LLMS optimality of $\hat{\mathbf{x}}^{\mathbb{T}_k}(t\mid t)$, MSE minimization, exact error covariances, and `k R n` vs `4 R n` dimension count | `extractFirst`, `hatXKPred`, `hatXKFil`, `innovK`, `matOmegaK`, `Multicomplex.matrixMapProjℂ` | Repairs $t = 1, 2$ boundary branch (`## Formalization Notes` #3) and discharges $\boldsymbol{\Omega}_k$ invertibility unconditionally under `R⃗ ⪰ δ I` | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Section 5 Examples 1 & 2 (`809-1047`) | `example1_T1_joint_witness`, `example1_T2_joint_witness`, `example2_motion_T1_witness`, `example2_motion_T2_witness` | Section-3-compatible 2D 5-sensor adaptation of Example 1 (reversed coupling $u = u_0 + \sum_r \alpha_r v^{(r)}$, $F_2 = I_2$ in $\mathbb{T}_2$ witness); exact 2D motion model for Example 2 | Jointly satisfy all hypotheses and conclusions of Proposition 1 and Theorem 1 for all $t \ge 1$ | `canonicalMeasure`, `CanonicalSensorSpec.toModel`, `example2Model` | Non-degenerate intended-domain witnesses (see Scope above for Example 1 adaptations and Note 1 pairing in Case 7 / Case 17) | `FAITHFUL` |

## Verification

Verified on a single frozen commit under scoped `lake build`, `lake exe runLinter`, scoped
`lake exe module-system`, and scoped `lake exe axioms` strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.
