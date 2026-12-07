# Short Time Quaternion Quadratic Phase Fourier Transform and Its Uncertainty Principles (`arXiv:2204.09017v1`)

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source
`QPQWFT_Bivek_5th_Paper.tex` (*Short time quaternion quadratic
phase Fourier transform and its uncertainty principles*, Bivek Gupta and Amit K. Verma,
`arXiv:2204.09017v1`) during formalization, together with explicit Lean 4 counterexamples and the
corrected formal statements.

### 1. Missing $E_l$ Factor in the Kernel Shift Phase Factors (Lemma 4.1)

- **Compiled location**: Section 4.1, Lemma 4.1, Eqs. (30) (line 280) and (32) (line 288).
- **Statement in `arXiv:2204.09017v1`**: For $\wedge_l = (A_l, B_l, C_l, D_l, E_l)$ with
  $B_l \neq 0$, the phase factors $\phi^i_{\wedge_1, r}(k_1, \xi_1)$ and
  $\phi^j_{\wedge_2, r}(k_2, \xi_2)$ in
  $$\mathcal{K}^i_{\wedge_1}(t_1 + r k_1, \xi_1) = \mathcal{K}^i_{\wedge_1}\!\left(t_1, \xi_1 + \frac{2 r k_1 A_1}{B_1}\right) \phi^i_{\wedge_1, r}(k_1, \xi_1)$$
  are stated as
  $$\phi^i_{\wedge_1, r}(k_1, \xi_1) = e^{-i\left(A_1 r^2 k_1^2 + D_1 r k_1 + B_1 r k_1 \xi_1 - \frac{4 r^2 A_1^2 C_1 k_1^2}{B_1^2} - \frac{4 r A_1 C_1 k_1 \xi_1}{B_1} - \frac{2 r A_1 k_1}{B_1}\right)}$$
  (and analogously for $\phi^j_{\wedge_2, r}$), omitting the linear frequency parameter $E_l$ in
  the final term $-\frac{2 r A_l k_l}{B_l}$.
- **Why it fails**: In line 297 of the proof, rewriting
  $E_1 \xi_1 = E_1\!\left(\xi_1 + \frac{2 r A_1 k_1}{B_1}\right) - \frac{2 r A_1 E_1 k_1}{B_1}$
  yields $-\frac{2 r A_1 E_1 k_1}{B_1}$ inside the exponent of $\phi^i_{\wedge_1, r}(k_1, \xi_1)$.
  Whenever $r A_l k_l \neq 0$ and $E_l \neq 1$, the printed formula differs from the true ratio.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2204_09017.lemma4_1_literal_counterexample` in
    `Papers/arxiv_2204_09017/ShortTimeEntropy.lean` exhibits $\wedge_1 = (1, 2, -1, 3, -2)$
    ($E_1 = -2 \neq 0$) at $t_1 = 0$, $r = 1$, $k_1 = 1$, $\xi_1 = 0$, where the real part of
    the left-hand side is $\frac{1}{\sqrt{2\pi}} \cos(-4)$ while the printed right-hand side has
    real part $\frac{1}{\sqrt{2\pi}} \cos(-1)$.
  - Amended definitions and theorems: `phiI`, `phiJ`, `kernelI_add_mul`, and `kernelJ_add_mul` in
    `Papers/arxiv_2204_09017/ShortTime.lean` include the factor $E_l$ in
    $-\frac{2 r A_l E_l k_l}{B_l}$.

### 2. Frequency Shift Variable $\boldsymbol{\xi}'_{\boldsymbol{x}}$ vs. $\boldsymbol{\xi}'_{\boldsymbol{k}}$ in STQQPFT Translation (Theorem 4.2(iv))

- **Compiled location**: Section 4.1, Theorem 4.2(iv) (lines 311–312).
- **Statement in `arXiv:2204.09017v1`**: The translation property of the STQQPFT is stated as
  $$\left(\mathcal{S}^{\wedge_1, \wedge_2}_{\mathbb{H}, g}(\tau_{\boldsymbol{k}} f)\right)(\boldsymbol{x}, \boldsymbol{\xi}) = \phi^i_{\wedge_1, 1}(k_1, \xi_1)\left(\mathcal{S}^{\wedge_1, \wedge_2}_{\mathbb{H}, g} f\right)(\boldsymbol{x} - \boldsymbol{k}, \boldsymbol{\xi}'_{\boldsymbol{x}})\phi^j_{\wedge_2, 1}(k_2, \xi_2),$$
  with $\boldsymbol{\xi}'_{\boldsymbol{x}} = \left(\xi_1 + \frac{2 A_1 x_1}{B_1}, \xi_2 + \frac{2 A_2 x_2}{B_2}\right)$ depending on the spatial evaluation argument $\boldsymbol{x} = (x_1, x_2)$.
- **Why it fails**: Substituting $\boldsymbol{u} = \boldsymbol{t} - \boldsymbol{k}$ into the
  defining integral produces $\mathcal{K}^i_{\wedge_1}(u_1 + k_1, \xi_1)$ and
  $\mathcal{K}^j_{\wedge_2}(u_2 + k_2, \xi_2)$, which by Lemma 4.1 shifts the frequency argument
  by $\left(\frac{2 A_1 k_1}{B_1}, \frac{2 A_2 k_2}{B_2}\right)$ depending on the translation
  vector $\boldsymbol{k} = (k_1, k_2)$ (as indeed appears in lines 327–328 of the paper's proof),
  not $\boldsymbol{x}$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2204_09017.theorem4_2_iv_literal_counterexample` in
    `Papers/arxiv_2204_09017/ShortTimeEntropy.lean` constructs explicit compactly supported box
    signals $f, g \in L^2_{\mathbb{H}}(\mathbb{R}^2) \cap L^\infty_{\mathbb{H}}(\mathbb{R}^2)$
    with $\wedge_1 = (1, 2, 0, 0, 0)$, $\wedge_2 = (0, 1, 0, 0, 0)$, $\boldsymbol{k} = (2, 0)$,
    $\boldsymbol{x} = (0, 0)$, and $\boldsymbol{\xi} = (0, 0)$, proving that the two sides have
    strictly opposite signs.
  - Amended theorem: `stqqpftFun_translate` in `Papers/arxiv_2204_09017/ShortTime.lean` evaluates
    the right-hand side at
    $\left(\xi_1 + \frac{2 A_1 k_1}{B_1}, \xi_2 + \frac{2 A_2 k_2}{B_2}\right)$.

### 3. Sharp $+2\log(2\pi)$ vs. Printed $-2\log(2\pi)$ Constant in Entropy Uncertainty (Theorem 3.3 and Remark 1)

- **Compiled location**: Section 3.2, Theorem 3.3 (Eq. (27)) and Remark 1 (Eq. (28)).
- **Discrepancy**: In Theorem 3.3, Eq. (27) prints $-\,2\log(2\pi)$ in the lower bound
  $$H_\alpha(|f|^2) + H_\beta\!\left(\left|\sqrt{|B_1 B_2|}\left(\mathcal{Q}^{\wedge_1, \wedge_2}_{\mathbb{H}} f\right)(\boldsymbol{\xi})\right|^2\right) \geq -\log|B_1 B_2| - 2\log(2\pi) - \left(\frac{1}{1-\alpha}\log(2\alpha) + \frac{1}{1-\beta}\log(2\beta)\right),$$
  and Remark 1 (Eq. (28), $\alpha \to 1$) prints $\log\!\left(\frac{e^2}{16\pi^2 |B_1 B_2|}\right)$.
  However, in the proof of Theorem 3.3, using $\frac{1}{\alpha} + \frac{1}{\beta} = 2$ gives
  $\left(\frac{1}{\alpha} - \frac{1}{\beta}\right)\frac{\alpha}{1-\alpha} = 2$, so the
  $(2\pi)$ factor in Eq. (26) contributes $+\,2\log(2\pi)$ rather than $-\,2\log(2\pi)$, yielding
  the sharp Shannon limit $\log\!\left(\frac{e^2 \pi^2}{|B_1 B_2|}\right)$ in Remark 1.
  Because $\log(2\pi) > 0$, the sharp bound is strictly stronger than the printed bound.
- **Formalization**: `Papers/arxiv_2204_09017/EntropyQQPFT.lean` proves the sharp bounds in
  `renyiEntropy_qqpft_ge` and `shannonEntropy_qqpft_ge`, and derives the weaker printed bounds
  as immediate corollaries in `renyiEntropy_qqpft_ge_paper` and `shannonEntropy_qqpft_ge_paper`
  (making explicit the implicit PDF normalization $\int_{\mathbb{R}^2} |f(\boldsymbol{t})|^2\,d\boldsymbol{t} = 1$
  and $f \in L^1_{\mathbb{H}}(\mathbb{R}^2)$ for the integral operator `qqpftFun`).

### 4. Explicit Hypotheses $\varepsilon < 1$ and Nontrivial Window in Lieb's Uncertainty Principle (Theorem 4.8 and Corollaries 1–2)

- **Compiled location**: Section 4.3, Theorem 4.8 and Corollaries 4.8.1–4.8.2 (Eqs. (50)–(53)).
- **Clarification**: The paper states $\varepsilon \geq 0$ and requires only that $g$ be a QWF.
  However, if $\varepsilon \geq 1$, any $F \in L^2$ is $\varepsilon$-concentrated on
  $\Omega = \emptyset$ (which has measure $0$), and $(1 - \varepsilon^2)^{q/(q-2)}$ requires
  $1 - \varepsilon^2 > 0$. Likewise, if $g = 0$ a.e., then
  $\mathcal{S}^{\wedge_1, \wedge_2}_{\mathbb{H}, g} f \equiv 0$, which is supported on
  $\Omega = \emptyset$. Accordingly, `lieb_uncertainty_stqqpft_ennreal`,
  `lieb_uncertainty_stqqpft`, `lieb_uncertainty_qqpaf_ennreal`, `lieb_uncertainty_qqpaf`,
  `lieb_uncertainty_qqpwvd_ennreal`, and `lieb_uncertainty_qqpwvd` in
  `Papers/arxiv_2204_09017/LiebUncertainty.lean` make explicit the hypotheses `ε < 1` and
  `IsNontrivialQuatWindowFun g` (`IsQuatWindowFun g ∧ 0 < ∫ t, ‖g t‖ ^ 2`).

## Source & Attribution

- **Title**: *Short time quaternion quadratic phase Fourier transform and its uncertainty principles*
- **Author(s)**: Bivek Gupta, Amit K. Verma
- **Copyright**: Copyright © 2022 Bivek Gupta, Amit K. Verma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.09017 (`arXiv:2204.09017v1`); arXiv eess.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes all mathematical definitions, lemmas, propositions, theorems, and
corollaries of Bivek Gupta and Amit K. Verma, *Short time quaternion quadratic phase Fourier
transform and its uncertainty principles* (`arXiv:2204.09017v1`, compiled from
`QPQWFT_Bivek_5th_Paper.tex`), together with the supporting
sharp Hausdorff–Young theory for the two-sided Quaternionic Fourier Transform in
`PaperLib/Analysis/Fourier/SharpHausdorffYoung/`.

Every theorem in this formalization is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
Two statement-level inaccuracies in Section 4.1 of `arXiv:2204.09017v1` are documented with
explicit Lean counterexamples and amended statements in `## Formalization Notes`.
Section 5 of the paper consists of illustrative numerical/graphical examples and contains no
mathematical theorems.

## Module Map

### Paper Modules (`Papers/arxiv_2204_09017/`)

- `Papers/arxiv_2204_09017.lean` — Top-level umbrella re-exporting all submodules below.
- `Papers/arxiv_2204_09017/Basic.lean` — Quaternion scalar-part commutativity/cyclic lemmas
  (Eq. (3)), quaternionic and real `L²` inner products on `ℝ²` and `ℝ² × ℝ²`
  (Eqs. (8)–(9)), quadratic phase parameter quintuples `QPFTParams`,
  two-sided quadratic phase kernels `kernelI` / `kernelJ`, integral QQPFT (`qqpftFun`) and inverse
  QQPFT (`qqpftInvFun`), and chirp-modulated factorization via the two-sided QFT (Definition 3.1,
  Eqs. (11)–(17)).
- `Papers/arxiv_2204_09017/Parseval.lean` — Coordinate rescaling API, unitary `L²` equivalence
  `qqpftL2Equiv`, `L²` and continuous inversion formulas (`qqpftInvFun_qqpftFun_ae`,
  `qqpftInvFun_qqpftFun_of_continuous`), and Parseval/Plancherel identities (`parseval_qqpftL2`,
  `parseval_qqpftFun`, `norm_sq_qqpftFun`; Theorem 3.2, Eqs. (19)–(20)).
- `Papers/arxiv_2204_09017/EntropyQQPFT.lean` — Sharp Hausdorff–Young inequality (`1 ≤ p ≤ 2`) for
  the QQPFT (`eLpNorm_qqpftFun_le`, `rpow_integral_norm_qqpftFun_le`, Theorem 3.1,
  Eq. (18)), Gaussian saturation (`eLpNorm_qqpftFun_gaussian_eq`), Rényi and Shannon
  entropies (`renyiEntropy`, `shannonEntropy`, Definition 3.2, Eqs. (21)–(22)),
  Rényi entropy uncertainty principle (`renyiEntropy_qqpft_ge`, `renyiEntropy_qqpft_ge_paper`,
  Theorem 3.3, Eq. (27)), and Shannon entropy uncertainty principle
  (`shannonEntropy_qqpft_ge`, `shannonEntropy_qqpft_ge_paper`, Remark 1, Eq. (28)).
- `Papers/arxiv_2204_09017/ShortTime.lean` — Quaternion window functions (`IsQuatWindowFun`,
  `IsNontrivialQuatWindowFun`), Short Time Quaternion Quadratic Phase Fourier Transform
  (`stqqpftFun`, Definition 4.1), kernel translation shift lemma (`phiI`, `phiJ`,
  `kernelI_add_mul`, `kernelJ_add_mul`, Lemma 4.1, Eqs. (29)–(32)), and
  boundedness, linearity, antilinearity, translation, and scaling properties
  (`norm_stqqpftFun_le`, `stqqpftFun_linear_left`, `stqqpftFun_antilinear_right`,
  `stqqpftFun_translate`, `stqqpftFun_scale`, Theorem 4.2(i)–(v)).
- `Papers/arxiv_2204_09017/ShortTimeParseval.lean` — Joint measurability
  (`stronglyMeasurable_stqqpftFun`), `L²(ℝ² × ℝ², ℍ)` membership (`memLp_stqqpftFun_prod`),
  Parseval and energy identities (`parseval_stqqpftFun`, `norm_sq_stqqpftFun`,
  `parseval_stqqpftFun_same_window`, `parseval_stqqpftFun_same_signal`, Theorem 4.3 & Remark,
  Eqs. (36)–(37)), and weak/strong inversion formulas (`stqqpftInvFun`,
  `stqqpft_weak_inversion`, `stqqpft_inversion_ae`, `stqqpft_inversion_of_continuous`,
  Theorem 4.4).
- `Papers/arxiv_2204_09017/AmbiguityWigner.lean` — Quaternion Quadratic Phase Ambiguity Function
  (`qqpafFun`, Definition 4.2), exact relation to STQQPFT (`qqpafFun_eq_stqqpftFun`,
  `norm_qqpafFun_eq_norm_stqqpftFun`, Theorem 4.5), Quaternion Quadratic Phase Wigner–Ville
  Distribution (`qqpwvdFun`, Definition 4.3), exact relation to STQQPFT
  (`qqpwvdFun_eq_stqqpftFun`, `norm_qqpwvdFun_eq_four_mul_norm_stqqpftFun`, Theorem 4.6), and
  phase-space energy identities (`norm_sq_qqpafFun`, `norm_sq_qqpwvdFun`).
- `Papers/arxiv_2204_09017/LiebUncertainty.lean` — Lieb's `L^q` inequality (`2 ≤ q < ∞`) for the
  STQQPFT (`lieb_stqqpft_eLpNorm`, `lieb_stqqpft_rpow_integral`, Lemma 4.7, Eq. (41)),
  `ε`-concentration (`IsEpsConcentrated`, Definition 4.4), Lieb's phase-space uncertainty
  principles and `ε = 0` support measure lower bounds for STQQPFT (`lieb_uncertainty_stqqpft`,
  `support_measure_stqqpft_ge`, Theorem 4.8), QQPAF (`lieb_uncertainty_qqpaf`,
  `support_measure_qqpaf_ge`, Corollary 4.8.1, Eqs. (50)–(51)), and QQPWVD
  (`lieb_uncertainty_qqpwvd`, `support_measure_qqpwvd_ge`, Corollary 4.8.2,
  Eqs. (52)–(53)).
- `Papers/arxiv_2204_09017/ShortTimeEntropy.lean` — Phase-space Shannon entropy uncertainty
  principles for STQQPFT (`stqqpftEntropy`, `entropy_uncertainty_stqqpft`, Theorem 4.9,
  Eq. (54)), QQPAF (`qqpafEntropy`, `entropy_uncertainty_qqpaf`, Corollary 4.9.1,
  Eq. (62)), and QQPWVD (`qqpwvdEntropy`, `entropy_uncertainty_qqpwvd`,
  Corollary 4.9.2, unnumbered/duplicate-label inequality following Eq. (62)), plus explicit
  counterexamples (`lemma4_1_literal_counterexample`, `theorem4_2_iv_literal_counterexample`)
  for Section 4.1.

### Supporting `PaperLib` Modules (`PaperLib/Analysis/Fourier/SharpHausdorffYoung/`)

- `PaperLib/Analysis/Fourier/SharpHausdorffYoung/GaussianHypercontractivity.lean` — Centered 1D
  real Gaussian hypercontractivity (`1 < p ≤ 2 ≤ q`, `1/p + 1/q = 1`) with sharp Babenko–Beckner
  constant.
- `PaperLib/Analysis/Fourier/SharpHausdorffYoung/Multidim.lean` — Sharp Hausdorff–Young
  inequality on `EuclideanSpace ℝ (Fin n)` via tensor-product Minkowski integral inequality.
- `PaperLib/Analysis/Fourier/SharpHausdorffYoung/Quaternion.lean` — Sharp Hausdorff–Young
  inequality and Gaussian saturation for the two-sided Quaternionic Fourier Transform on
  `EuclideanSpace ℝ (Fin 2)`.
