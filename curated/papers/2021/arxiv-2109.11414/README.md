# Blind Super-Resolution of Point Sources via Fast Iterative Hard Thresholding (`arXiv:2109.11414v3`)

Lean 4 formalization of `arXiv:2109.11414v3` (*"Blind Super-resolution of Point Sources via Fast
Iterative Hard Thresholding"*), proving every mathematical definition, operator identity,
concentration lemma, and linear convergence theorem of the paper under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three mathematical discrepancies identified in `main.tex` of
`arXiv:2109.11414v3` (*"Blind Super-resolution of Point Sources via Fast Iterative Hard
Thresholding"*, by Zengying Zhu, Jinchi Chen, and Weiguo Gao, 2022-01-25), together with
self-contained counterexamples compiled under standard Lean axioms in
`Papers/arxiv_2109_11414/ErrataCounterexamples.lean` and the sharp amended statements proved in
`Papers/arxiv_2109_11414/DeterministicConvergence.lean`,
`Papers/arxiv_2109_11414/ConcentrationBounds.lean`, and
`Papers/arxiv_2109_11414/PointSourceRecovery.lean`.

---

### 1. Initialization Error Metric on the Right-Hand Side of Theorem 3.1

- **Source location**: `main.tex` (`arXiv:2109.11414v3`), Section 3, Theorem 3.1, Eq. (3.1) vs.
  Section 5, Eq. (5.6) and the contraction chain Eqs. (5.7)–(5.8).
- **Source statement vs. proof**:
  Eq. (3.1) states the convergence bound in terms of the signal-domain initialization error,
  $$\|\boldsymbol{X}^t - \boldsymbol{X}^\natural\|_{\mathsf{F}} \le \left(\frac{1}{2}\right)^t \|\boldsymbol{X}^0 - \boldsymbol{X}^\natural\|_{\mathsf{F}},$$
  for $\boldsymbol{X}^0 = \mathcal{H}^\dagger \mathcal{T}_r \mathcal{H}(\mathcal{A}^*(\boldsymbol{y}))$.
  However, the proof in Section 5 establishes linear contraction in the lifted matrix space,
  $$\|\boldsymbol{Z}^t - \boldsymbol{Z}^\natural\|_{\mathsf{F}} \le \left(\frac{1}{2}\right)^t \|\boldsymbol{Z}^0 - \boldsymbol{Z}^\natural\|_{\mathsf{F}}$$
  for $\boldsymbol{Z}^0 = \mathcal{T}_r(\mathcal{H}(\mathcal{A}^*(\boldsymbol{y})))$ and
  $\boldsymbol{Z}^\natural = \mathcal{H}(\boldsymbol{X}^\natural)$ (Eqs. (5.7)–(5.8)), and
  transfers the bound to $\boldsymbol{X}^t = \mathcal{H}^\dagger(\boldsymbol{Z}^t)$ via Eq. (5.6):
  $$\|\boldsymbol{X}^t - \boldsymbol{X}^\natural\|_{\mathsf{F}} = \|\mathcal{H}^\dagger(\boldsymbol{Z}^t - \boldsymbol{Z}^\natural)\|_{\mathsf{F}} \le \|\boldsymbol{Z}^t - \boldsymbol{Z}^\natural\|_{\mathsf{F}}.$$
  Because $\mathcal{H}^\dagger = \mathcal{D}^{-2}\mathcal{H}^*$ annihilates the orthogonal
  complement of the Hankel subspace and divides each $i$-th antidiagonal sum by $w_i \in [1, \min(n_1, n_2)]$,
  $\|\boldsymbol{Z}^0 - \boldsymbol{Z}^\natural\|_{\mathsf{F}}$ is not bounded above by
  $\|\boldsymbol{X}^0 - \boldsymbol{X}^\natural\|_{\mathsf{F}}$. Even when $\boldsymbol{X}^0$ is
  very close (or equal) to $\boldsymbol{X}^\natural$, a non-Hankel component in
  $\boldsymbol{Z}^0 - \boldsymbol{Z}^\natural \in \ker(\mathcal{H}^\dagger)$ perturbs the tangent
  space $T_0 = T_{\boldsymbol{Z}^0}$ used in step 2 of Algorithm 1
  ($\boldsymbol{W}^0 = \mathcal{P}_{T_0}\mathcal{H}(\widetilde{\boldsymbol{X}}^0)$), causing the
  next iterate $\boldsymbol{X}^1 = \mathcal{H}^\dagger(\mathcal{T}_r(\boldsymbol{W}^0))$ to deviate
  from $\boldsymbol{X}^\natural$. (For the specific noiseless spectral initialization
  $\boldsymbol{Z}^0 = \mathcal{T}_r(\mathcal{H}(\mathcal{A}^*(\mathcal{A}(\boldsymbol{X}^\natural))))$,
  having $\boldsymbol{X}^0 = \boldsymbol{X}^\natural$ is non-generic, whereas for general noisy or
  random realizations $\|\boldsymbol{Z}^0 - \boldsymbol{Z}^\natural\|_{\mathsf{F}}$ reflects both
  antidiagonal multiplicity weights $\sqrt{w_i}$ and non-Hankel truncation residuals.)
- **Compiled counterexamples**:
  - `Papers.arxiv_2109_11414.erratum_thm31_rhs_counterexample`
    (`Papers/arxiv_2109_11414/ErrataCounterexamples.lean`) constructs on
    $(s, n, n_1, n_2, r) = (1, 6, 3, 4, 2)$ a two-spike unit-PSF point-source ground truth
    $\boldsymbol{X}^\natural = \begin{bmatrix} 1 & 0 & 1 & 0 & 1 & 0 \end{bmatrix}$
    ($\operatorname{rank}(\boldsymbol{Z}^\natural) = 2$, $\sigma_2(\boldsymbol{Z}^\natural) = \sqrt{2}$,
    `IsHankelIncoherent` with $\mu_1 = 3$), unit sensing vectors $\boldsymbol{b}_j = [1]$ ($\mu_0 = 1$,
    with exact tangent-space Local RIP deviation $0$ for every $\varepsilon > 0$), and the rational
    rank-$2$ matrix
    $$\boldsymbol{Z}^0 = \begin{bmatrix} 1 & 1/500 & 1 & 0 \\ -1/500 & 499/500 & -501/250000 & 499/500 \\ 501/500 & 501/250000 & 501/500 & 0 \end{bmatrix},$$
    satisfying Section 5's local convergence basin Eq. (5.2)
    $\|\boldsymbol{Z}^0 - \boldsymbol{Z}^\natural\|_{\mathsf{F}} \le \frac{\sigma_2(\boldsymbol{Z}^\natural)\varepsilon}{16\sqrt{(1+\varepsilon)\mu_0 s}}$
    for every $\varepsilon \in [4/37, 1]$ (including both $\varepsilon = 4/37$ and $\varepsilon = 1/6$)
    together with $\boldsymbol{X}^0 = \mathcal{H}^\dagger(\boldsymbol{Z}^0) = \boldsymbol{X}^\natural$
    ($\|\boldsymbol{X}^0 - \boldsymbol{X}^\natural\|_{\mathsf{F}} = 0$), while one VHL-FIHT iteration
    from $(\boldsymbol{Z}^0, \boldsymbol{X}^0)$ yields $\boldsymbol{X}^1 \ne \boldsymbol{X}^\natural$,
    so $(1/2)^1 \|\boldsymbol{X}^0 - \boldsymbol{X}^\natural\|_{\mathsf{F}} = 0 < \|\boldsymbol{X}^1 - \boldsymbol{X}^\natural\|_{\mathsf{F}}$.
  - `Papers.arxiv_2109_11414.erratum_thm31_spectral_init_rhs_counterexample`
    (`Papers/arxiv_2109_11414/ErrataCounterexamples.lean`) shows on
    $(s, n, n_1, n_2, r) = (1, 4, 2, 3, 1)$ with unit ground truth
    $\boldsymbol{X}^\natural = \begin{bmatrix} 1 & 1 & 1 & 1 \end{bmatrix}$ and
    empirical-isotropic sensing $\boldsymbol{b} = \bigl[\frac{1+3i}{5}, \frac{2+6i}{5}, \frac{2+6i}{5}, \frac{1+3i}{5}\bigr]$
    ($\frac{1}{4}\sum_{j=0}^3 \|\boldsymbol{b}_j\|_2^2 = 1$, $\|\boldsymbol{b}_j\|_2^2 \le 8/5$)
    that the actual VHL-FIHT spectral initialization $\boldsymbol{Z}^0 = \mathcal{T}_1(\mathcal{H}(\mathcal{A}^*(\boldsymbol{y})))$
    (`vhlFihtInitZ`, $\operatorname{rank}(\boldsymbol{Z}^0) = 1$) and
    $\boldsymbol{X}^0 = \mathcal{H}^\dagger(\boldsymbol{Z}^0)$ (`vhlFihtInitX`) satisfy
    $\|\boldsymbol{X}^0 - \boldsymbol{X}^\natural\|_{\mathsf{F}}^2 = 9/50$ and
    $\|\boldsymbol{X}^1 - \boldsymbol{X}^\natural\|_{\mathsf{F}}^2 = 1053/20000$, so
    $(1/2)^1 \|\boldsymbol{X}^0 - \boldsymbol{X}^\natural\|_{\mathsf{F}} < \|\boldsymbol{X}^1 - \boldsymbol{X}^\natural\|_{\mathsf{F}}$
    already at $t = 1$ (without imposing Local RIP).
- **Formalization**: `vhlFiht_deterministic_convergence` (`DeterministicConvergence.lean`),
  `vhlFiht_stochastic_convergence` (`ConcentrationBounds.lean`), and
  `vhlFiht_stochastic_convergence_prob_ge` / `vhlFiht_pointSource_convergence`
  (`PointSourceRecovery.lean`) prove both
  $$\|\boldsymbol{Z}^t - \boldsymbol{Z}^\natural\|_{\mathsf{F}} \le \left(\frac{1}{2}\right)^t \|\boldsymbol{Z}^0 - \boldsymbol{Z}^\natural\|_{\mathsf{F}} \quad\text{and}\quad \|\boldsymbol{X}^t - \boldsymbol{X}^\natural\|_{\mathsf{F}} \le \left(\frac{1}{2}\right)^t \|\boldsymbol{Z}^0 - \boldsymbol{Z}^\natural\|_{\mathsf{F}}$$
  for all $t \ge 0$, matching the exact argument in Section 5.

---

### 2. Initialization Hankel Re-Lifting and Spectral-vs.-Frobenius Norm in Lemma 5.2

- **Source location**: `main.tex` (`arXiv:2109.11414v3`), Section 5, Lemma 5.2 and the $t = 0$
  base case of the contraction induction.
- **Source statement vs. proof**:
  1. Lemma 5.2 writes $\boldsymbol{Z}_0 = \mathcal{H}(\boldsymbol{X}^0)$ where
     $\boldsymbol{X}^0 = \mathcal{H}^\dagger \mathcal{T}_r \mathcal{H}(\mathcal{A}^*(\boldsymbol{y}))$.
     Applying $\mathcal{H}\circ\mathcal{H}^\dagger$ to the rank-$r$ truncated SVD
     $\boldsymbol{Z}^0 = \mathcal{T}_r(\mathcal{H}(\mathcal{A}^*(\boldsymbol{y})))$ averages
     antidiagonals and in general increases matrix rank above $r$, so $\mathcal{H}(\boldsymbol{X}^0)$
     no longer lies on the rank-$r$ manifold where the tangent space $\mathfrak{T}$ in Section 1
     is defined; the rank-$r$ iterate used by Algorithm 1 and Section 5 is
     $\boldsymbol{Z}^0 = \mathcal{T}_r(\mathcal{H}(\mathcal{A}^*(\boldsymbol{y})))$ itself.
  2. Lemma 5.2 states its bound in the spectral norm
     $\|\boldsymbol{Z}^0 - \boldsymbol{Z}^\natural\| \le \frac{\sigma_r(\boldsymbol{Z}^\natural)\varepsilon}{16\sqrt{(1+\varepsilon)\mu_0 s}}$,
     whereas Section 5 invokes Lemma 5.2 directly as the $t = 0$ base case of the Frobenius-norm
     induction hypothesis (Eq. (5.2),
     $\|\boldsymbol{Z}^t - \boldsymbol{Z}^\natural\|_{\mathsf{F}} \le \frac{\sigma_r(\boldsymbol{Z}^\natural)\varepsilon}{16\sqrt{(1+\varepsilon)\mu_0 s}}$).
     For rank-$r$ matrices, $\|\boldsymbol{Z}^0 - \boldsymbol{Z}^\natural\|_{\mathsf{F}}$ can exceed
     $\|\boldsymbol{Z}^0 - \boldsymbol{Z}^\natural\|$ by a factor of $\sqrt{2r}$; since the stated
     sample complexity in Theorem 3.1 and Lemma 5.2 already includes the extra factor of $r$
     ($n \ge C \varepsilon^{-2}\kappa^2 \mu_0^2 \mu_1 s^2 r^2 \log^2(sn)$), it suffices directly for
     both the spectral-norm and Frobenius-norm initialization bounds.
- **Compiled counterexamples**:
  - `Papers.arxiv_2109_11414.erratum_lemma52_hankel_proj_rank_gt`
    (`Papers/arxiv_2109_11414/ErrataCounterexamples.lean`) shows on $(s, n, n_1, n_2, r) = (1, 4, 2, 3, 1)$
    with unit ground truth $\boldsymbol{X}^\natural = \begin{bmatrix} 1 & 1 & 1 & 1 \end{bmatrix}$ and
    Gaussian-rational sensing vectors $\boldsymbol{b} = \bigl[\frac{1+3i}{5}, \frac{2+6i}{5}, \frac{2+6i}{5}, \frac{1+3i}{5}\bigr]$
    ($\frac{1}{4}\sum_{j=0}^3 \|\boldsymbol{b}_j\|_2^2 = 1$) that the spectral initialization
    $\boldsymbol{Z}^0 = \mathcal{T}_1(\mathcal{H}(\mathcal{A}^*(\mathcal{A}(\boldsymbol{X}^\natural)))) = \begin{bmatrix} 1 & 8/5 & 1 \\ 1 & 8/5 & 1 \end{bmatrix}$
    (`vhlFihtInitZ`) satisfies $\operatorname{rank}(\boldsymbol{Z}^0) = 1$, whereas
    $\mathcal{H}(\boldsymbol{X}^0) = \mathcal{H}(\mathcal{H}^\dagger(\boldsymbol{Z}^0)) = \begin{bmatrix} 1 & 13/10 & 13/10 \\ 13/10 & 13/10 & 1 \end{bmatrix} \ne \boldsymbol{Z}^0$
    (`vhlFihtInitX`) has rank $2 > 1$.
  - `Papers.arxiv_2109_11414.erratum_lemma52_frob_exceeds_op` shows that the rank-$1$ matrices
    $\boldsymbol{A} = \operatorname{diag}(1, 0)$ and $\boldsymbol{B} = \operatorname{diag}(0, 1)$
    satisfy $\|\boldsymbol{A} - \boldsymbol{B}\| = 1 < \sqrt{2} = \|\boldsymbol{A} - \boldsymbol{B}\|_{\mathsf{F}}$.
- **Formalization**: `spectral_init_prob_bound` (`ConcentrationBounds.lean`) and
  `spectral_init_prob_ge` (`PointSourceRecovery.lean`) define
  `vhlFihtInitZ` as $\boldsymbol{Z}^0 = \mathcal{T}_r(\mathcal{H}(\mathcal{A}^*(\boldsymbol{y})))$
  and prove that under the paper's stated $O(\varepsilon^{-2}\kappa^2 \mu_0^2 \mu_1 s^2 r^2 \log^2(sn))$
  sample-size condition, *both* $\|\boldsymbol{Z}^0 - \boldsymbol{Z}^\natural\| \le \delta$ and
  $\|\boldsymbol{Z}^0 - \boldsymbol{Z}^\natural\|_{\mathsf{F}} \le \delta$ hold simultaneously with
  probability at least $1 - 8 n^{-2}$.

---

### 3. Contraction Constants and Normalized Hankel Projection in Section 5

- **Source location**: `main.tex` (`arXiv:2109.11414v3`), Section 5, Eqs. (5.5), (5.7)–(5.8), and
  the bounds on $I_2$ and $I_4$.
- **Source statement vs. proof**:
  1. Eq. (5.5) and the definition of $\boldsymbol{W}^t$ write the noiseless lifted step as
     $\boldsymbol{W}^t = \mathcal{P}_{\mathfrak{T}_t}(\boldsymbol{Z}^t - \mathcal{G}\mathcal{A}^*\mathcal{A}\mathcal{G}^*(\boldsymbol{Z}^t - \boldsymbol{Z}^\natural))$,
     implicitly identifying $\mathcal{G}\mathcal{G}^*(\boldsymbol{Z}^t)$ with $\boldsymbol{Z}^t$.
     While $\mathcal{G}\mathcal{G}^*(\boldsymbol{Z}^\natural) = \boldsymbol{Z}^\natural$ holds
     because $\boldsymbol{Z}^\natural = \mathcal{H}(\boldsymbol{X}^\natural)$, the truncated SVD
     iterate $\boldsymbol{Z}^t$ need not lie in $\operatorname{range}(\mathcal{H})$; expanding
     Algorithm 1 verbatim via $\mathcal{H}\mathcal{H}^\dagger = \mathcal{G}\mathcal{G}^*$
     and $\mathcal{D}^{-1}\mathcal{A}^*\mathcal{A}\mathcal{D}^{-1} = \mathcal{A}^*\mathcal{A}\mathcal{D}^{-2}$
     actually gives
     $$\boldsymbol{W}^t = \mathcal{P}_{\mathfrak{T}_t}\bigl(\mathcal{G}\mathcal{G}^*(\boldsymbol{Z}^t) - \mathcal{G}\mathcal{A}^*\mathcal{A}\mathcal{G}^*(\boldsymbol{Z}^t - \boldsymbol{Z}^\natural)\bigr),$$
     which directly yields the decomposition into $I_1 + I_2 + I_3 + I_4$ without requiring
     $\mathcal{G}\mathcal{G}^*(\boldsymbol{Z}^t) = \boldsymbol{Z}^t$.
  2. In the bound on $I_2 = 2\|\mathcal{P}_{\mathfrak{T}_t}(\mathcal{G}\mathcal{G}^* - \mathcal{G}\mathcal{A}^*\mathcal{A}\mathcal{G}^*)\mathcal{P}_{\mathfrak{T}_t}(\boldsymbol{Z}^t - \boldsymbol{Z}^\natural)\|_{\mathsf{F}}$,
     invoking Eq. (5.4) (factor $2\varepsilon$) gives $4\varepsilon\|\boldsymbol{Z}^t - \boldsymbol{Z}^\natural\|_{\mathsf{F}}$
     rather than $2\varepsilon\|\boldsymbol{Z}^t - \boldsymbol{Z}^\natural\|_{\mathsf{F}}$; and in
     $I_4$, combining Eq. (5.3) ($\|\mathcal{A}\mathcal{G}^*\mathcal{P}_{\mathfrak{T}_t}\| \le 3\sqrt{1+\varepsilon}$)
     with $\|\mathcal{A}\| \le \sqrt{\mu_0 s}$ gives
     $6\sqrt{(1+\varepsilon)\mu_0 s}\,\|\boldsymbol{Z}^t - \boldsymbol{Z}^\natural\|_{\mathsf{F}}^2 / \sigma_r(\boldsymbol{Z}^\natural)$.
     With the resulting contraction factor, $\varepsilon = 1/6$ (Eq. (5.8)) gives a factor
     exceeding $2/3 > 1/2$, whereas choosing any $0 < \varepsilon \le 4/37$ restores contraction by
     $\le (37/8)\varepsilon \le 1/2$ without altering the asymptotic sample complexity in Theorem 3.1.
- **Compiled counterexamples**:
  - `Papers.arxiv_2109_11414.erratum_sec5_hankelNormLift_proj_ne_self`
    (`Papers/arxiv_2109_11414/ErrataCounterexamples.lean`) proves on the rank-$1$ spectral
    initialization $\boldsymbol{Z}^0 = \mathcal{T}_1(\mathcal{H}(\mathcal{A}^*(\mathcal{A}(\boldsymbol{X}^\natural))))$
    (`vhlFihtInitZ`) above that $\mathcal{G}(\mathcal{G}^*(\boldsymbol{Z}^0)) \ne \boldsymbol{Z}^0$.
  - `Papers.arxiv_2109_11414.erratum_sec5_contraction_threshold_at_one_sixth` proves that at
    $\varepsilon = 1/6$ and $\mu_0 s = 1$ the corrected Section 5 contraction factor satisfies
    $2/3 < c$ (so $1/2 < c$), while for all $0 < \varepsilon \le 4/37$ and $\mu_0 s \ge 1$ it
    satisfies $c \le (37/8)\varepsilon \le 1/2$.
- **Formalization**: `vhlFihtStepZ_noiseless_eq`, `matrixFrobNorm_vhlFihtStepZ_sub_le`,
  `matrixFrobNorm_vhlFihtStepZ_sub_le_half`, and `vhlFiht_deterministic_convergence`
  (`DeterministicConvergence.lean`) prove the exact noiseless identity with $\mathcal{G}\mathcal{G}^*(\boldsymbol{Z}^t)$
  and establish $1/2$-linear contraction for all $0 < \varepsilon \le 4/37$.

## Source & Attribution

- **Title**: *Blind Super-resolution of Point Sources via Fast Iterative Hard Thresholding*
- **Author(s)**: Zengying Zhu, Jinchi Chen, Weiguo Gao
- **Copyright**: Copyright © 2021 Zengying Zhu, Jinchi Chen, Weiguo Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.11414 (`arXiv:2109.11414v3`, updated 2022-01-25); arXiv cs.IT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Empirical boundary**: Section 4 (*Numerical Simulations*, Figures 1–2) reports empirical
  simulation plots of logarithmic recovery error and noise robustness on randomly generated
  instances and contains no mathematical theorems or propositions. All mathematical definitions,
  assumptions, algorithms, lemmas, and theorems in Sections 1–3 and 5 are formalized, together with
  a concrete multi-spike blind super-resolution witness (`exists_pointSource_vhlFiht_instance`)
  verifying joint satisfiability of all hypotheses.
- **Formalization notes**: Three statement/constant discrepancies in `arXiv:2109.11414v3` (the lifted
  initialization error metric $\|\boldsymbol{Z}^0 - \boldsymbol{Z}^\natural\|_{\mathsf{F}}$ vs.
  $\|\boldsymbol{X}^0 - \boldsymbol{X}^\natural\|_{\mathsf{F}}$ in Theorem 3.1, Hankel re-lifting
  and Frobenius initialization in Lemma 5.2, and the contraction constant threshold
  $0 < \varepsilon \le 4/37$ in Section 5) are documented with compiling counterexamples in
  `## Formalization Notes` and `Papers/arxiv_2109_11414/ErrataCounterexamples.lean`.

## Module Map

All declarations reside in `namespace Papers.arxiv_2109_11414` across the modules under
`Papers/arxiv_2109_11414/`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2109_11414/HankelLift.lean` | Block-row indexing `hankelRowEquiv`, Fourier steering vectors `steeringVec`, multi-spike signal `groundTruthSignal`, Khatri–Rao reindexing `khatriRao` (`Matrix.khatriRao`), vectorized Hankel lift `hankelLift` ($\mathcal{H}$), Frobenius adjoint `hankelAdjoint` ($\mathcal{H}^*$), multiplicity weights `hankelWeight`, diagonal scaling `hankelDiagScale` ($\mathcal{D}$), Moore–Penrose left inverse `hankelPseudoinv` ($\mathcal{H}^\dagger$), normalized lift/adjoint `hankelNormLift` ($\mathcal{G}$) and `hankelNormAdjoint` ($\mathcal{G}^*$), sensing operator `sensingOp` ($\mathcal{A}$) and adjoint `sensingAdjoint` ($\mathcal{A}^*$), and compact SVD interface `IsCompactSVD` with explicit formulas for `Matrix.colProj`, `Matrix.rowProj`, `Matrix.lowRankTangentProj`, and `Matrix.lowRankTangentSubspace`. |
| `Papers/arxiv_2109_11414/DeterministicConvergence.lean` | VHL-FIHT Algorithm 1 with general step size `α : ℝ` (`vhlFihtInitZ`, `vhlFihtInitX`, `vhlFihtStepZWithStep`, `vhlFihtStepXWithStep`, `vhlFihtIterZWithStep`, `vhlFihtIterXWithStep`) and `α = 1` specializations (`vhlFihtStepZ`, `vhlFihtStepX`, `vhlFihtIterZ`, `vhlFihtIterX`), noiseless lifted update identity `vhlFihtStepZ_noiseless_eq`, rank-$r$ tangent-space perturbation bounds (`l2_opNorm_colProj_sub_le`, `l2_opNorm_rowProj_sub_le`, `matrixFrobNorm_lowRankTangentProj_sub_le`), Lemma 5.3 (`norm_sensingOp_hankelNormAdjoint_lowRankTangentProj_le`, `matrixFrobNorm_tangentSensingDeviation_le`), one-step contraction (`matrixFrobNorm_vhlFihtStepZ_sub_le`, `matrixFrobNorm_vhlFihtStepZ_sub_le_half`), and deterministic linear convergence (`vhlFiht_deterministic_convergence`). |
| `Papers/arxiv_2109_11414/MatrixBernstein.lean` | Complex Hermitian and rectangular matrix Bernstein concentration inequalities (`l2_opNorm_realify`, `complex_hermitian_matrix_bernstein_norm`, `complex_rect_matrix_bernstein_norm`, `complex_rect_matrix_bernstein_norm_of_norm_le`), Assumption 3.1 (`IsIsotropicBoundedSensing`, `one_le_mu0_of_isIsotropicBoundedSensing`), and Assumption 3.2 (`IsHankelIncoherent`, `one_le_mu1_of_isHankelIncoherent`). |
| `Papers/arxiv_2109_11414/LocalRIP.lean` | Column decomposition `sub_sensingAdjoint_sensingOp_eq_sum_colMatrix` and Lemma 5.1 tangent-space local restricted isometry concentration bound (`local_rip_prob_bound`). |
| `Papers/arxiv_2109_11414/ConcentrationBounds.lean` | Lemma 5.2 spectral initialization concentration bound in both spectral and Frobenius norms (`spectral_init_prob_bound`) and Theorem 3.1 main stochastic linear convergence guarantee (`vhlFiht_stochastic_convergence`). |
| `Papers/arxiv_2109_11414/PointSourceRecovery.lean` | Exact lifted rank `rank_hankelLift_groundTruthSignal_eq`, constrained least-squares objective `recoveryObjective` and Frobenius gradient expansion `recoveryObjective_add_real_smul` (Eq. (1.6) & Algorithm 1 step 1), `ProbabilityTheory.IsIIDSample` bridge `isIsotropicBoundedSensing_of_isIIDSample`, lower-tail probability forms (`local_rip_prob_ge`, `spectral_init_prob_ge`, `vhlFiht_stochastic_convergence_prob_ge`), specialization `vhlFiht_pointSource_convergence`, and multi-spike joint non-vacuity witness `exists_pointSource_vhlFiht_instance`. |
| `Papers/arxiv_2109_11414/ErrataCounterexamples.lean` | Self-contained counterexamples and sharpness theorems (`erratum_thm31_rhs_counterexample`, `erratum_thm31_spectral_init_rhs_counterexample`, `erratum_lemma52_hankel_proj_rank_gt`, `erratum_lemma52_frob_exceeds_op`, `erratum_sec5_contraction_threshold_at_one_sixth`, `erratum_sec5_hankelNormLift_proj_ne_self`). |

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`, `arXiv:2109.11414v3`) | Lean Declaration(s) |
|:--- |:--- |
| Sec. 1, point-source model $\boldsymbol{X}^\natural$, $\boldsymbol{a}_\tau$, $\mathcal{A}$ (Eqs. (1.1)–(1.4)) | `steeringVec`, `groundTruthSignal`, `sensingOp` |
| Sec. 1, vectorized Hankel lift $\mathcal{H}$ (Eq. (1.5)) | `hankelLift`, `rank_hankelLift_groundTruthSignal_le`, `rank_hankelLift_groundTruthSignal_eq` |
| Sec. 1, constrained least-squares recovery (Eq. (1.6)) | `recoveryObjective`, `isMinOn_recoveryObjective_of_rank_eq`, `recoveryObjective_add_real_smul` |
| Sec. 1, Khatri–Rao factorization of $\mathcal{H}(\boldsymbol{X}^\natural)$ | `khatriRao`, `khatriRao_eq_submatrix`, `hankelLift_groundTruthSignal_eq` |
| Sec. 1, $\mathcal{H}^*$, $\mathcal{D}$, $\mathcal{H}^\dagger$, $\mathcal{A}^*$, $\mathcal{G}$, $\mathcal{G}^*$ | `hankelAdjoint`, `hankelWeight`, `hankelDiagScale`, `hankelPseudoinv`, `hankelPseudoinv_hankelLift`, `sensingAdjoint`, `hankelNormLift`, `hankelNormAdjoint` |
| Sec. 1, rank-$r$ tangent space $\mathfrak{T}$ and projector $\mathcal{P}_{\mathfrak{T}}$ | `IsCompactSVD`, `mem_lowRankTangentSubspace_iff_of_isCompactSVD`, `lowRankTangentProj_eq_of_isCompactSVD` |
| Sec. 2, Algorithm 1 (FIHT-VHL) | `vhlFihtInitZ`, `vhlFihtInitX`, `vhlFihtStepZWithStep`, `vhlFihtStepXWithStep`, `vhlFihtIterZWithStep`, `vhlFihtIterXWithStep`, `vhlFihtStepZ`, `vhlFihtStepX`, `vhlFihtIterZ`, `vhlFihtIterX` |
| Sec. 3, Assumption 3.1 | `IsIsotropicBoundedSensing`, `isIsotropicBoundedSensing_of_isIIDSample`, `one_le_mu0_of_isIsotropicBoundedSensing` |
| Sec. 3, Assumption 3.2 | `IsHankelIncoherent`, `one_le_mu1_of_isHankelIncoherent` |
| Sec. 3, Theorem 3.1 (Eq. (3.1)) | `vhlFiht_stochastic_convergence`, `vhlFiht_stochastic_convergence_prob_ge`, `vhlFiht_pointSource_convergence`, `exists_pointSource_vhlFiht_instance` |
| Sec. 5, Lemma 5.1 (Eq. (5.1)) | `local_rip_prob_bound`, `local_rip_prob_ge` |
| Sec. 5, Lemma 5.2 | `spectral_init_prob_bound`, `spectral_init_prob_ge` |
| Sec. 5, Lemma 5.3 (Eqs. (5.2)–(5.4), Subsec. 5.1) | `norm_sensingOp_hankelNormAdjoint_lowRankTangentProj_le`, `matrixFrobNorm_tangentSensingDeviation_le` |
| Sec. 5, main convergence proof (Eqs. (5.5)–(5.8)) | `vhlFihtStepZ_noiseless_eq`, `matrixFrobNorm_vhlFihtStepZ_sub_le`, `matrixFrobNorm_vhlFihtStepZ_sub_le_half`, `vhlFiht_deterministic_convergence` |
