# Compressed Sensing with Deep Image Prior and Learned Regularization (`arXiv:1806.06438v4`)

Lean 4 formalization of Dave Van Veen, Ajil Jalal, Mahdi Soltanolkotabi, Eric Price, Sriram
Vishwanath, and Alexandros G. Dimakis, *Compressed Sensing with Deep Image Prior and Learned
Regularization* (`arXiv:1806.06438v4`, 2018, updated October 2020).

## Source & Attribution

- **Title**: *Compressed Sensing with Deep Image Prior and Learned Regularization*
- **Author(s)**: Dave Van Veen, Ajil Jalal, Mahdi Soltanolkotabi, Eric Price, Sriram Vishwanath, Alexandros G. Dimakis
- **Copyright**: Copyright © 2018 Dave Van Veen, Ajil Jalal, Mahdi Soltanolkotabi, Eric Price, Sriram Vishwanath, Alexandros G. Dimakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1806.06438 (`arXiv:1806.06438v4`); arXiv stat.ML (2018, updated 2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

Every compiled mathematical definition, algorithm, assumption, lemma, and theorem in
`arXiv:1806.06438v4` (`methods.tex`, `theory.tex`, `alg_musig.tex`, and `proofs.tex`) is
formalized inside `namespace Papers.arxiv_1806_06438`.
Section 5 (`experiments.tex`) and Appendix B (`appendix.tex:18-26`) report empirical PyTorch/GPU
image-reconstruction experiments (MNIST, Chest X-Ray, Retinopathy) and tables/plots without
additional mathematical theorems.

Three minor source discrepancies in the appendix proofs (an omitted `√s` offset in the sparse
submatrix Gordon bound at Eq. (14), `proofs.tex:213, 216-219`; omitted regime hypotheses in
Lemma C.2 at `proofs.tex:59-67`; and an over-optimistic intermediate χ² tail at Eq. (16),
`proofs.tex:286-291`, inside the proof of Lemma C.4) are documented in
[Formalization Notes](#formalization-notes) with formal counterexamples and sharp repairs. The
main compressed-sensing convergence theorem (Theorem 4.1, `theory.tex:16-32`) holds as stated for
every row-orthonormal sensing matrix `A ∈ ℝ^{m × n}` (`A Aᵀ = I_m`) with the exact constant
`C = 4.3 × 10^{15}` from `proofs.tex:139`.

## Module & Theorem Map

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_1806_06438.*`) | Module |
| :--- | :--- | :--- | :--- |
| Learned regularization `LR(w)` & `ℓ₂` weight-decay case (Eq. (5)) | `methods.tex:56-62` | `learnedReg`, `learnedReg_zero_one`, `learnedReg_nonneg` | `MethodsAndOpt.lean` |
| Regularized CS-DIP objective & Gaussian MAP equivalence (Eqs. (3)–(4)) | `methods.tex:26-53` | `dipRegObjective`, `gaussLikelihood`, `gaussWeightPrior`, `map_eq_dipRegObjective`, `isMaxOn_posterior_iff_isMinOn_dipRegObjective` | `MethodsAndOpt.lean` |
| Algorithm 1: layerwise `(μ, Σ)` estimation | `alg_musig.tex:1-24` | `algDrawWeights`, `algSampleMat`, `algLayerMean`, `algSampleCov`, `algOutMean`, `algOutCov`, `algSampleCov_eq_centered_sum`, `posSemidef_algOutCov`, `algOut_example_fin_two` | `MethodsAndOpt.lean` |
| Generator (Eq. (7)), CS forward model, Jacobian, Gram identity Eq. (8), segment FTC & GD iterates | `theory.tex:10-22`, `proofs.tex:3-48` | `dipOutput`, `dipResidual`, `dipLoss`, `dipJacobian`, `dipJacobian_mul_transpose`, `dipOutput_sub_eq_integral_dipJacobian`, `dipGdIterate`, `csDipOutput`, `csDipResidual`, `csDipLoss`, `csDipJacobian`, `csDipGdIterate` | `Defs.lean` |
| Assumptions 1–3 & Theorem C.5 (Eqs. (9)–(10), Oymak et al.) | `proofs.tex:88-105` | `Assump1`, `Assump2`, `Assump3`, `metathm`, `metathm_dip`, `metathm_dip_nonvacuous` | `MethodsAndOpt.lean` |
| Lemma C.3 (Spectral norm of Jacobian) | `proofs.tex:68-73, 260-274` | `lemma_spec` | `InitAndSpec.lean` |
| Lemma C.4 (Initial misfit) & Eq. (16) counterexample | `proofs.tex:74-79, 275-304` | `lemma_init`, `not_eq16_chi2_bound` | `InitAndSpec.lean` |
| Lemma D.3, Lemma D.4, and Lemma D.2 (Sign changes) | `proofs.tex:221-259` | `absOrderStat`, `signChangeSet`, `oymak_lemma_c2`, `oymak_lemma_c3`, `lemma_signch_uniform`, `lemma_signch` | `JacobianPerturbation.lean` |
| Lemma C.2 (repaired + overparam regime) & counterexamples | `proofs.tex:59-67, 195-232` | `lemma_pert`, `lemma_pert_of_regime`, `not_proofs_gordon_naive`, `not_lemma_pert_unguarded` | `JacobianPerturbation.lean` |
| Theorem D.1 (Oliveira PSD lower tail) & Lemma C.1 | `proofs.tex:53-58, 143-194` | `theorem_mineigthm`, `lemma_mineig` | `MainTheorem.lean` |
| Theorem 4.1 (Global convergence of CS-DIP GD) & rectangular witness | `theory.tex:16-32`, `proofs.tex:3, 81-140` | `overparamConst`, `DipGdConvergenceBound`, `mainthm_identity`, `mainthm`, `mainthm_exists_const`, `mainthm_nonvacuous` | `MainTheorem.lean` |

## Supporting Reusable Library Modules

Two general, paper-independent probability modules in `PaperLib/` are used and proved entirely
under standard Lean axioms:

- `PaperLib/Probability/PacBayes/PsdLowerTail.lean`: Oliveira's (2013/2016) lower-tail
  inequality for sums of i.i.d. random positive-semidefinite matrices via PAC-Bayes Gaussian
  smoothing (`ProbabilityTheory.oliveira_psd_quadratic_lower_tail_pi`,
  `ProbabilityTheory.oliveira_psd_quadratic_lower_tail`), with non-vacuity and spiky sharpness
  witnesses.
- `PaperLib/Probability/RandomMatrix/GaussianSparseSubmatrix.lean`: `s`-sparse column-submatrix
  Euclidean operator norm (`Matrix.sparseSubmatrixOpNorm`), Sudakov–Fernique expectation bounds,
  Gaussian Lipschitz concentration tails, and nontriviality/sharpness witnesses.

## Formalization Notes

The notes below document minor discrepancies identified in the appendix proofs of
`arXiv:1806.06438v4` during formalization. All discrepancies are locally repairable without
affecting the main convergence result (Theorem 4.1, `theory.tex:16-32`), which holds as stated
for every row-orthonormal sensing matrix `A ∈ ℝ^{m × n}` (`A Aᵀ = I_m`) with the exact explicit
constant `C = 4.3 × 10^{15}` from `proofs.tex:139`. Every counterexample and repair is formally
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Omitted Lower-Order Offset in the Sparse Submatrix Spectral-Norm Bound (Eq. (14), `proofs.tex:213, 216-219`)

- **Compiled source (`arXiv:1806.06438v4`, `proofs.tex:213, 216-219`)**: In the proof of
  Lemma C.2, Eq. (14) claims that for `V ∈ ℝ^{n × d}` with i.i.d. `N(0, 1)` entries,
  $$\sup_{|\mathcal{S}| \le s} \|V_{\mathcal{S}}\| \le 2\sqrt{n} + \sqrt{2 s \log(d/s)}$$
  holds with probability at least `1 - e^{-n/2}` (from `√n + √(2 s log(d/s)) + t` at `t = √n`).
- **Issue**: The bound omits the lower-order `√s` (or `e d / s` inside the logarithm) term. When
  `s = d`, `log(d/s) = 0`, collapsing the threshold to `2√n`, which fails whenever `d` is
  sufficiently larger than `n`.
- **Formal counterexample**: `Papers.arxiv_1806_06438.not_proofs_gordon_naive` (relying on
  `ProbabilityTheory.not_measureReal_sparseSubmatrixOpNorm_gt_naive_le` in
  `PaperLib/Probability/RandomMatrix/GaussianSparseSubmatrix.lean`) proves at `n = 1, d = 16,
  s = 16` that `2√1 + √(2 · 16 · log(16/16)) = 2`, while
  `ℙ(‖V‖_{2,16} > 2) > e^{-1/2}`, refuting the claimed bound.
- **Repair**: `ProbabilityTheory.measureReal_sparseSubmatrixOpNorm_gt_log_le` establishes
  $$\mathbb{P}\!\left(\|V\|_{2,s} > 2\sqrt{n} + \sqrt{2 s \log\frac{d}{s} + \sqrt{\frac{8}{\pi}}\,s\sqrt{\log\frac{d}{s}}}\right) \le e^{-n/2}$$
  for all `1 ≤ s` with `e^{1/2} s ≤ d`, and
  `ProbabilityTheory.measureReal_sparseSubmatrixOpNorm_gt_univ_le` establishes
  $$\mathbb{P}\!\left(\|V\|_{2,s} > 2\sqrt{n} + \sqrt{s} + \sqrt{2 s \log\frac{e d}{s}}\right) \le e^{-n/2}$$
  for all `1 ≤ s ≤ d`.

### 2. Omitted Regime Hypotheses in Lemma C.2 (`proofs.tex:59-67, 227-232`)

- **Compiled source (`arXiv:1806.06438v4`, `proofs.tex:59-67`)**: Lemma C.2 states without
  explicit upper/lower regime constraints on `(2 d R)^{2/3}` relative to `d` that
  $$\|\mathcal{J}(W) - \mathcal{J}(W_0)\| \le \nu\|z\|\left(2\sqrt{n} + \sqrt{6(2 d R)^{2/3}\log\!\left(\frac{d}{3(2 d R)^{2/3}}\right)}\right)$$
  holds uniformly over `‖W - W₀‖ ≤ R` with probability at least
  `1 - e^{-n/2} - e^{-(2 d R)^{2/3}/6}`.
- **Issue**: When `3 (2 d R)^{2/3} = d`, the logarithm equals `log 1 = 0`, reducing the right-hand
  side to `2 ν ‖z‖ √n`, which fails with high probability. In addition, the passage from
  `2 ⌈(2 d R)^{2/3}⌉` to `3 (2 d R)^{2/3}` at `proofs.tex:227` requires `(2 d R)^{2/3}` to be
  bounded away from `0` and sufficiently small relative to `d` to absorb both the ceiling and the
  lower-order submatrix term from Item 1.
- **Formal counterexample**: `Papers.arxiv_1806_06438.not_lemma_pert_unguarded` proves at
  `n = 1, d = 432, k = 1, ν = 1, z = ![1], R = 2` (where `3 (2 d R)^{2/3} = 3 · 144 = 432 = d`,
  so `log 1 = 0` and `pertPaperThreshold 1 432 2 = 2` with no domain degeneracy) that the uniform
  perturbation event has probability strictly less than `1 - e^{-1/2} - e^{-24}`.
- **Repair**: `Papers.arxiv_1806_06438.lemma_pert` proves the sharp logarithmic-regime bound
  (`pertLogThreshold`) for all `1 ≤ s` with `e^{1/2} s ≤ d` (`s = 2 ⌈(2 d R)^{2/3}⌉`), and
  `Papers.arxiv_1806_06438.lemma_pert_of_regime` proves the exact literal paper inequality
  (`pertPaperThreshold`) whenever `100 ≤ (2 d R)^{2/3}` and `1500 (2 d R)^{2/3} ≤ d`. This
  regime holds throughout the Theorem 4.1 setting `d ≥ 4.3 × 10^{15} m`
  (`Papers.arxiv_1806_06438.pert_regime_of_overparam`).

### 3. Intermediate χ² Concentration Step in the Proof of Lemma C.4 (Eq. (16), `proofs.tex:286-291`)

- **Compiled source (`arXiv:1806.06438v4`, `proofs.tex:286-291`)**: Inside the proof of
  Lemma C.4, Eq. (16) claims that for `g ~ N(0, I_n)`, `‖g‖ ≤ √(2 n)` holds with probability
  at least `1 - e^{-n/2}` (and similarly `‖W z‖ ≤ √(2 d) ‖z‖` with probability at least
  `1 - e^{-d/2}`).
- **Issue**: For `g ~ N(0, I_n)`, `ℙ(‖g‖² > 2 n)` decays at the Cramér rate
  `exp(-((1 - log 2)/2) n) ≈ exp(-0.1534 n)`, which is strictly larger than `exp(-n/2)` for all
  `n ≥ 10`.
- **Formal counterexample**: `Papers.arxiv_1806_06438.not_eq16_chi2_bound` proves
  `¬ (ℙ_{g ~ N(0, I_{10})}(‖g‖ ≤ √20) ≥ 1 - e^{-5})`.
- **Repair**: The statement of Lemma C.4 (`proofs.tex:74-79`) itself is valid for all
  `n, d ≥ 1`, because the ReLU nonlinearity halves `𝔼[‖φ(W z)‖²]` compared to `𝔼[‖W z‖²]`.
  `Papers.arxiv_1806_06438.lemma_init` proves the literal statement of Lemma C.4 directly
  for all `n, d ≥ 1` via exact ReLU-squared moment generating function and tangent-Chernoff bounds.

### 4. Minor Typographical Notes

- `proofs.tex:24`: The residual display `r(W) = φ(V φ(W z)) - y` contains an extra outer `φ(`
  compared to `theory.tex:21` and `proofs.tex:279` (`V φ(W z) - y`).
- `proofs.tex:117`: The intermediate equality `(1/2)(√(d/(4n)) + 1)‖y‖ = ν(√d + 2√n)‖z‖` omits
  a factor of `1/√d` in the middle expression; however, the outer inequality
  `β = (‖y‖ / √(8 n)) √(4 n + d) ≥ ν (√d + 2√n) ‖z‖` used by the proof holds for all `d ≥ 16`
  (`Papers.arxiv_1806_06438.beta_ge_spec_bound`).
- `proofs.tex:162`: `\widehat{\Sigma}_k` in the display of Theorem D.1 is a typographical
  slip for `\widehat{\Sigma}_d` (`proofs.tex:158`).
- `proofs.tex:53` vs. `proofs.tex:189`: Lemma C.1 assumes `d ≥ 3828 n`, whereas its proof
  derives `d ≥ 3528 n`; since `3828 ≥ 3528`, the stated theorem is valid as written.
