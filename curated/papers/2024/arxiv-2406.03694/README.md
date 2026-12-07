# Untrained Neural Nets for Snapshot Compressive Imaging: Theory and Algorithms

Lean 4 formalization of the mathematical definitions, high-probability recovery theorems,
mask-density optimization corollaries, concentration lemmas, and iterative projection/bagging
operators of Mengyu Zhao, Xi Chen, Xin Yuan, and Shirin Jalali, *"Untrained Neural Nets for Snapshot
Compressive Imaging: Theory and Algorithms"* (`arXiv:2406.03694v1`).

## Formalization Notes

Source paper: Mengyu Zhao, Xi Chen, Xin Yuan, Shirin Jalali, *"Untrained Neural Nets for Snapshot
Compressive Imaging: Theory and Algorithms"*, `arXiv:2406.03694v1`
(`https://arxiv.org/abs/2406.03694`, 2024).

The items below record statement and proof-step discrepancies observed in `arXiv:2406.03694v1`
together with the corresponding repairs and compiling counterexamples in
`Papers/arxiv_2406_03694/Witnesses.lean`.

1. **Theorem 3.1 (Section 3.2.1): DIP representation error normalization.**
   - *Source text*: Theorem 3.1 writes the DIP approximation hypothesis as
     $\min_{\theta \in [0, 1]^k} \frac{1}{nB} \|\mathbf{x} - g_\theta(\mathbf{u})\|_2 \le \delta$
     (and prints $[0, 1]^p$ once in place of $[0, 1]^k$), whereas Equation `(4)`
     bounds $\frac{1}{\sqrt{nB}}\|\mathbf{x} - \hat{\mathbf{x}}\|_2$ by
     $\delta\sqrt{1 + \frac{Bp}{1-p}} + \dots$, and the proof in Section 6.2 explicitly uses
     $\frac{1}{\sqrt{nB}}\|\mathbf{x} - \tilde{\mathbf{x}}\|_2 \le \delta$.
   - *Counterexample & repair*: Under the unscaled $\frac{1}{nB}$ hypothesis (with all standing
     boundedness and Lipschitz assumptions $\|\mathbf{x}\|_\infty \le \rho / 2$,
     $\|g(\theta)\|_\infty \le \rho / 2$, and $L$-Lipschitz continuity satisfied), Equation `(4)`
     fails at $B = 1$, $n = 2^{32}$, $k = 1$, $p = 1/2$, $\rho = 2$, $L = 0$, $\delta = 1/4$ with
     $g \equiv 0$ and $\mathbf{x} = (1, \dots, 1)$
     (`Papers.arxiv_2406_03694.errata_thm1_unscaled_dip_counterexample`).
     `Papers.arxiv_2406_03694.noiseless_recovery_bound` states the root-mean-square hypothesis
     $\frac{1}{\sqrt{nB}}\|\mathbf{x} - g(\tilde{\theta})\|_2 \le \delta$ matching Section 6.2 and
     Theorems 3.4–3.5.

2. **Corollary 3.2 (Section 3.2.1): Left-hand side $\sqrt{B}$ normalization.**
   - *Source text*: Corollary 3.2 substitutes the frame-count condition Equation `(5)`
     into Theorem 3.1, but prints the left-hand side as
     $\frac{1}{\sqrt{n}}\|\mathbf{x} - \hat{\mathbf{x}}\|_2$ instead of
     $\frac{1}{\sqrt{nB}}\|\mathbf{x} - \hat{\mathbf{x}}\|_2$.
   - *Counterexample & repair*: Without the $\sqrt{B}$ denominator factor, the inequality fails at
     $B = 4$, $n = 2^{32}$, $k = 1$, $p = 1/4$, $\rho = 2$, $L = 0$, $\delta = 1$ with $g \equiv 0$
     and $\mathbf{x} = (1, \dots, 1)$
     (`Papers.arxiv_2406_03694.errata_cor1_2_lhs_scaling_counterexample`).
     `Papers.arxiv_2406_03694.noiseless_frame_bound_corollary` retains the
     $\frac{1}{\sqrt{nB}}\|\mathbf{x} - \hat{\mathbf{x}}\|_2$ normalization of Theorem 3.1.

3. **Corollaries 3.3 and 3.6 (Sections 3.2.1–3.2.2) and Section 6.3: Boundary positivity
   hypotheses and derivative exponent.**
   - *Source text*: Corollary 3.3 and Corollary 3.6 assert that the noiseless and noisy full-signal
     recovery upper bounds are minimized at $p^* < 0.5$ and that the noisy frame-average upper bound
     is minimized at $p^* = 1$, without excluding degenerate zero-parameter boundary cases; in
     Section 6.3, differentiating $\delta\sqrt{1 + Bp/(1-p)}$ prints
     $(1 + \frac{Bp}{1-p})^{-1.5}\frac{B\delta}{(1-p)^2}$ in place of
     $\frac{1}{2}(1 + \frac{Bp}{1-p})^{-0.5}\frac{B\delta}{(1-p)^2}$.
   - *Counterexamples & repair*: At $B = 2$, $n = 256$, $k = 1$ (satisfying Equation `(5)`,
     $B \le \sqrt{n / (k \log_2 n \log_2 \log_2 n)}$), when $\delta = 0$ and $\rho = 1$, both
     full-signal upper bounds attain their global minimum on $(0, 1)$ at $p = 1/2$; when
     $\delta = 1$ and $\rho = \sigma_z = L = 0$, both bounds are strictly increasing on $(0, 1)$ and
     have no minimizer on $(0, 1)$; and when $\delta = \rho = \sigma_z = 0$, the frame-average bound
     is constant on $(0, 1]$ (`Papers.arxiv_2406_03694.errata_cor1_1_boundary_counterexamples` and
     `Papers.arxiv_2406_03694.errata_cor1_1_deriv_typo_counterexample`).
     `Papers.arxiv_2406_03694.noiseless_bound_minimized_lt_half`,
     `Papers.arxiv_2406_03694.noisyUpperBound_minimized_lt_half`, and
     `Papers.arxiv_2406_03694.noisyFrameAvgUpperBound_gt_at_one` state the sharp non-degeneracy
     hypotheses explicitly, while `noisyFrameAvgUpperBound_minimized_at_one` holds unconditionally
     as a non-strict minimum on $(0, 1]$.

4. **Lemma 6.1 (Section 6.1): Degrees-of-freedom parameter in the chi-squared tail bound.**
   - *Source text*: For $Z_1, \dots, Z_n \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$, Lemma 6.1
     prints $\mathbb{P}(\sum_{i=1}^n Z_i^2 \ge m(1 + t)) \le \exp(-\frac{m}{2}(t - \log(1 + t)))$
     with an unbound parameter $m$ in place of $n$ (and $\log$ denoting the natural logarithm).
   - *Counterexample & repair*: At $n = 20$, $m = 1$, and $t = 1$, the printed right-hand side is
     strictly smaller than $\mathbb{P}(\sum_{i=1}^{20} Z_i^2 \ge 2)$
     (`Papers.arxiv_2406_03694.errata_chiSquared_wrong_df_counterexample`).
     `Papers.arxiv_2406_03694.chiSquaredMeasure_tail_le_exp` and
     `Papers.arxiv_2406_03694.chiSquared_tail` prove the bound for $m = n$ with `Real.log`.

5. **Theorem 3.4 & Section 6.4: Chi-squared tail parameter $\varepsilon_{z3}$, square-completion
   coefficient, and quantization cross term.**
   - *Source text*: In Section 6.4, applying Lemma 6.1 with $\varepsilon_{z3} = 1$ gives Chernoff
     exponent $-\frac{n}{2}(1 - \ln 2) \approx -0.1534\,n$ rather than the claimed $-0.3\,n$;
     expanding $2|\langle \mathbf{z}, \mathbf{H}(\mathbf{x} - \hat{\mathbf{x}})\rangle|$ omits the
     factor of $2$ on $\|\mathbf{z}\|_2\|\mathbf{H}(\hat{\mathbf{x}}_q - \hat{\mathbf{x}})\|_2$;
     and completing the square on $(p - p^2)\Delta_q^2 - \sigma_z \varepsilon_{z2}\sqrt{8 h(p)}\,\Delta_q$
     adds $\frac{\sigma_z^2 \varepsilon_{z2}^2 h(p)}{2 p(1-p)}$ instead of
     $\frac{2 \sigma_z^2 \varepsilon_{z2}^2 h(p)}{p(1-p)}$.
   - *Counterexamples & repair*: `Papers.arxiv_2406_03694.errata_noisy_epsZ3_one_rate_counterexample`
     verifies that $\varepsilon_{z3} = 1$ exceeds $e^{-0.3 n}$ for all $n \ge 1$ whereas
     $\varepsilon_{z3} = 2$ gives $(2 - \ln 3)/2 > 0.3$, and
     `Papers.arxiv_2406_03694.errata_noisy_square_completion_counterexample` gives a concrete
     realization ($B = 1, p = 1/2, \sigma_z = 1, \varepsilon_{z2} = 1, \Delta_q = 8$) exceeding the
     printed square-completion bound. `Papers.arxiv_2406_03694.gaussianNoise_norm_sq_tail_lt`,
     `Papers.arxiv_2406_03694.noisy_delta_q_bound`, and
     `Papers.arxiv_2406_03694.noisy_recovery_bound` incorporate $\varepsilon_{z3} = 2$, the factor
     of $2$ in `noisyQuantRem`, the exact square-completion constant, and the $\sqrt{\sigma_z}$
     concentration remainder in `noisyEpsSqrtSeq`.

6. **Section 6.5: Intermediate noise-cross inequality in the proof of Theorem 3.5.**
   - *Source text*: In Section 6.5 (`main.tex`, lines 1101–1115), the intermediate proof step
     bounds the isolated cross term
     $\frac{1}{p\sqrt{B}}\sqrt{(\varepsilon_{z1} + \varepsilon_{z2})\rho\sigma_z\sqrt{8 h(p)}}$
     alone by
     $\frac{1}{p}\sqrt{\frac{2\rho\sigma_z}{B}}\bigl(\frac{k \log_2 \log_2 n}{n} h(p)\bigr)^{1/4}$
     while setting $\upsilon_n = \sqrt{\varepsilon_o + c_n}$.
   - *Counterexample & proof repair*: At $B = 1$, $n = 3$, $k = 1$, $p = 1$, $\rho = 1$,
     $\sigma_z = 1$ ($q = \lceil \log_2 \log_2 3 \rceil = 1$), the isolated cross term strictly
     exceeds the $\sqrt{2}$-prefactor expression
     (`Papers.arxiv_2406_03694.errata_noisy_frame_avg_prefactor_counterexample`). However, Theorem
     3.5 itself **holds verbatim as stated** with the $\sqrt{2}$ prefactor: because $h(p) \le B$
     and Equation `(5)` implies
     $\bigl(\frac{k \log_2 \log_2 n}{n} h(p)\bigr)^{1/4} \le (\log_2 n)^{-1/4}$, absorbing the
     $p$-independent residual $(3 - \sqrt{2})\sqrt{\rho\sigma_z}(\log_2 n)^{-1/4} =
     O((\log_2 n)^{-1/8})$ into $\upsilon_n$ (`Papers.arxiv_2406_03694.noisyUpsilonSeq`) yields
     `Papers.arxiv_2406_03694.noisyFrameAvgUpperBound` and
     `Papers.arxiv_2406_03694.noisy_frame_average_recovery_bound` with the exact $\sqrt{2}$
     prefactor for all $n \ge 3$.

## Source & Attribution

- **Title**: *Untrained Neural Nets for Snapshot Compressive Imaging: Theory and Algorithms*
- **Author(s)**: Mengyu Zhao, Xi Chen, Xin Yuan, Shirin Jalali
- **Copyright**: Copyright © 2024 Mengyu Zhao, Xi Chen, Xin Yuan, Shirin Jalali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03694 (`arXiv:2406.03694v1`); arXiv cs.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, theorems, corollaries, and algorithmic operators of
`arXiv:2406.03694v1` are formalized inside `namespace Papers.arxiv_2406_03694` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms,
megatheorems, or external conjecture hypotheses. Empirical benchmark tables and visual image/video
reconstructions in Section 5 and Appendix A are experimental evaluations rather than mathematical
theorems. Minor statement and proof-step discrepancies in `arXiv:2406.03694v1` and their repairs
are documented in `## Formalization Notes` with compiling counterexamples in `Witnesses.lean`.

## Module Map

- `Papers/arxiv_2406_03694.lean`: Root export module re-exporting all leaf modules of the paper.
- `Papers/arxiv_2406_03694/Basic.lean`: Snapshot Compressive Imaging (SCI) sensing matrix
  `sciMatrix`, Hadamard equivalence `sci_hadamard_eq_mulVec` (using `Matrix.hadamard`), Gram
  identity `sciMatrix_mul_transpose_eq_diagonal`, temporal frame averaging `frameAverage` and
  `repeatedAverage`, Deep Image Prior (DIP) representation hypothesis `DipHypothesis` (on
  `ProbabilityTheory.uniformCubeMeasure` and `EuclideanSpace.unitCube`), scalar Lipschitz predicate
  `IsLipschitzRealFun`, DIP-SCI optimization problem `IsDipSciMinimizer` and existence theorem
  `exists_dipSciMinimizer`, and SCI-BDVP iterative algorithm operators (`gdStep`, `gapStep`,
  `sciMatrix_mulVec_gapStep_eq`, `clipUnit`, `baggedDvpAverage`, `skipFusion`, `sciBdvpStep`,
  `sciBdvpRun`).
- `Papers/arxiv_2406_03694/Estimates.lean`: Uniform $2^{-q}$-dyadic grid quantization `quantGrid` /
  `quantizeCube` on $[0, 1]^k$ (`exists_quantizeCube_close`), binary SCI sensing matrix operator
  norm bounds (`norm_sciMatrix_mulVec_sq_le`, `norm_sciMatrix_mulVec_le_mul`), and base-$2$
  iterated-logarithm estimates (`ceil_logb_two_logb_two_div_le`).
- `Papers/arxiv_2406_03694/Concentration.lean`: Chi-squared Chernoff upper tail bound
  (`chiSquaredMeasure_tail_le_exp`, `chiSquared_tail`), Gaussian noise squared-norm tail bound
  (`gaussianNoise_norm_sq_tail_lt`), Bernoulli-mask expectation and strict Hoeffding upper/lower
  tail bounds (`sciForward_norm_sq_integral_eq`, `sciForward_norm_sq_upper_tail_lt`,
  `sciForward_norm_sq_lower_tail_lt`), and conditionally Gaussian inner-product tail bounds
  (`gaussianNoise_inner_tail`, `gaussianNoise_inner_tail_sci`).
- `Papers/arxiv_2406_03694/Noiseless.lean`: Noise-free DIP-SCI recovery theorem
  (`noiseless_recovery_bound`), frame-count scaling sequence and corollary
  (`noiselessFrameBoundSeq`, `noiselessFrameBoundSeq_isBigO`, `noiseless_frame_bound_corollary`),
  and optimal Bernoulli mask density analysis (`hasDerivAt_noiselessUpperBound`,
  `noiseless_bound_minimized_lt_half`).
- `Papers/arxiv_2406_03694/NoisyCore.lean`: Mask variance polynomial `maskPoly`, noisy concentration
  and quantization parameters (`noisyEps1`, `noisyEps2`, `noisyEpsZ1`, `noisyEpsZ2`, `noisyEpsO`,
  `noisyQuantRem`), joint high-probability good-sample event (`IsNoisyGoodSample`,
  `noisyGoodSample_prob_gt`), and deterministic master quadratic and frame-average recovery
  inequalities (`noisy_master_lower_upper`, `noisy_delta_q_bound`, `noisy_frameAverage_bound_raw`).
- `Papers/arxiv_2406_03694/NoisyBounds.lean`: Explicit $p$-independent noisy remainder sequences
  (`noisyNoiseLead`, `noisyCrossCoeff`, `noisyEpsSqrtSeq`, `noisyGammaSeq`, `noisyUpsilonSeq`),
  $O((\log_2 n)^{-1/8})$ and $o((\log_2 n)^{-1})$ asymptotic bounds (`noisyUpsilonSeq_isBigO`,
  `noisyGammaSeq_isLittleO`), full-signal noisy DIP-SCI recovery theorem (`noisy_recovery_bound`),
  and frame-average noisy DIP-SCI recovery theorem (`noisy_frame_average_recovery_bound`).
- `Papers/arxiv_2406_03694/NoisyMaskOpt.lean`: Optimal mask density for noisy full-signal recovery
  (`hasDerivAt_noisyUpperBound`, `noisyUpperBound_minimized_lt_half`) versus noisy frame-average
  recovery (`noisyFrameAvgUpperBound_strictAntiOn`, `noisyFrameAvgUpperBound_minimized_at_one`,
  `noisyFrameAvgUpperBound_gt_at_one`), together with multi-scale non-overlapping 3D video patch
  extraction, measurement-regularized DVP projection, spatial reassembly, and multi-scale
  bagged-DVP projection (`extractPatchCube`, `sciForward_extractPatch`, `dvpPatchLoss`,
  `exists_dvpPatchMinimizer`, `reassembleScalePatches`, `IsBaggedDvpProjection`,
  `exists_baggedDvpProjection`).
- `Papers/arxiv_2406_03694/Witnesses.lean`: Concrete multi-frame Bernoulli-Gaussian intended-domain
  joint non-vacuity witness (`intended_domain_joint_witness`, at $B = 2$, $n = 65536$, $k = 4$) and
  compiling counterexamples corresponding to `## Formalization Notes`.

## Source Correspondence

| Paper Item (`arXiv:2406.03694v1`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1.2 & Section 3.1 (SCI forward model) | `frameVecEquiv`, `cubeVecEquiv`, `cubeFlatEquiv`, `sciMatrix`, `sciForward`, `sci_hadamard_eq_mulVec`, `sciMatrix_mul_transpose_eq_diagonal` | `Basic.lean` |
| Section 3.2 (DIP hypothesis & Eq. `(3)`) | `DipHypothesis`, `IsDipSciMinimizer`, `exists_dipSciMinimizer` | `Basic.lean` |
| Theorem 3.1 (Section 3.2.1, Eq. `(4)`) | `noiseless_recovery_bound` | `Noiseless.lean` |
| Corollary 3.2 (Section 3.2.1, Eq. `(5)`) | `noiselessFrameBoundSeq_le`, `noiselessFrameBoundSeq_isBigO`, `noiseless_frame_bound_corollary` | `Noiseless.lean` |
| Corollary 3.3 (Section 3.2.1) & Section 6.3 | `hasDerivAt_noiselessUpperBound`, `noiseless_bound_minimized_lt_half` | `Noiseless.lean` |
| Theorem 3.4 (Section 3.2.2) & Section 6.4 | `noisy_recovery_bound`, `noisyEpsSqrtSeq_le`, `noisyGammaSeq_isLittleO` | `NoisyBounds.lean` |
| Theorem 3.5 (Section 3.2.2) & Section 6.5 | `noisy_frame_average_recovery_bound`, `noisyUpsilonSeq_le`, `noisyUpsilonSeq_isBigO` | `NoisyBounds.lean` |
| Corollary 3.6 (Section 3.2.2) | `noisyUpperBound_minimized_lt_half`, `noisyFrameAvgUpperBound_strictAntiOn`, `noisyFrameAvgUpperBound_minimized_at_one`, `noisyFrameAvgUpperBound_gt_at_one` | `NoisyMaskOpt.lean` |
| Section 3.2.2 (Figure 1 triangle inequality) | `frameAverage`, `repeatedAverage`, `norm_sub_le_norm_sub_repeatedAverage_add` | `Basic.lean` |
| Section 4 (Algorithm 1, Figures 2–3) | `gdStep`, `gapStep`, `sciMatrix_mulVec_gapStep_eq`, `clipUnit`, `baggedDvpAverage`, `skipFusion`, `sciBdvpStep`, `sciBdvpRun`, `extractPatchCube`, `dvpPatchLoss`, `exists_dvpPatchMinimizer`, `reassembleScalePatches`, `IsBaggedDvpProjection`, `exists_baggedDvpProjection` | `Basic.lean`, `NoisyMaskOpt.lean` |
| Lemma 6.1 (Section 6.1) | `chiSquaredMeasure_tail_le_exp`, `chiSquared_tail` | `Concentration.lean` |
| Definition 6.1 ($L$-Lipschitz) | `IsLipschitzRealFun`, `isLipschitzRealFun_iff_lipschitzWith` | `Basic.lean` |
