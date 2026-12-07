module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Oslandsbotn, Zeljko Kereta,
   Valeriya Naumova, Yoav Freund, Alexander Cloninger, "StreaMRAK a Streaming Multi-Resolution
   Adaptive Kernel Algorithm", arXiv:2108.10411 (v1), https://arxiv.org/abs/2108.10411. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10411.KernelPyramid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Matrix.Order

/-!
# Convergence and Band-Limited Contraction for the Laplacian Pyramid (`StreaMRAK`)

This module formalizes the residual recurrence, spectral convergence theorem, Gaussian Schur-product
minimum-eigenvalue monotonicity, and spectrally band-limited subspace contraction for the full-KRR
Laplacian pyramid (LP) estimator of Andreas Oslandsbotn, Željko Kereta, Valeriya Naumova, Yoav
Freund, and Alexander Cloninger, *"StreaMRAK a Streaming Multi-Resolution Adaptive Kernel
Algorithm"* (`arXiv:2108.10411v1`), under standard Lean axioms:

1. **Spectral band-limiting and residual step contraction**: definition of spectrally band-limited
   residual vectors (`IsSpectrallyBandLimited`), Euclidean norm contraction under the KRR residual
   propagation operator (`bandLimited_step_norm_le`), specialization to LP residuals
   (`bandLimited_lpResidual_norm_le`), and a two-node counterexample
   (`bandLimited_corollary_counterexample`) showing that the scalar eigenvalue ratio
   $1 - \varepsilon(l)$ does not satisfy the band-limited strict inequality when the residual is
   orthogonal to the small-eigenvalue eigenspace.
2. **Full-KRR Laplacian pyramid error recurrence, Gaussian eigenvalue monotonicity, and
   convergence**: the per-level contraction factor `lpContractionFactor`, the exact level-shifted
   error propagation identity `lpApprox_error_succ_eq_mat_mulVec`, multi-level convergence bounds
   `lp_krr_convergence` and `lp_krr_convergence_of_minEigenvalue_le`, unconditional Schur-product
   monotonicity $\sigma_{l,n} \le \sigma_{l+1,n}$ of `gaussianLevelKernel`
   (`minEigenvalue_gaussianLevelKernel_mono`, `minEigenvalue_gaussianLevelKernel_le`) yielding the
   unconditional $\prod_{l=0}^L (1 - \varepsilon(l))$ convergence bound
   `lp_krr_gaussian_convergence` for Gaussian pyramids, the two-node Gaussian counterexample
   `lp_eq_5_3_gaussian_counterexample` to the unshifted single-step recurrence, and the two-node
   strictly positive-definite multiscale radial counterexample `lp_thm_5_1_index_counterexample`
   showing that the unshifted product $\prod_{l=0}^L (1 - \varepsilon(l))$ can fail at $L = 1 > 0$
   for non-Gaussian radial kernels.

## Main declarations

* `IsSpectrallyBandLimited`, `isSpectrallyBandLimited_def`, `isSpectrallyBandLimited_iff`,
  `bandLimited_step_norm_le`, `bandLimited_lpResidual_norm_le`,
  `bandLimited_corollary_counterexample`.
* `lpContractionFactor`, `lpContractionFactor_def`, `lpContractionFactor_eq_one_sub`,
  `lpContractionFactor_nonneg`, `lpContractionFactor_lt_one`, `lpContractionFactor_le_one`,
  `lpApprox_error_succ_eq_mat_mulVec`, `lp_krr_convergence`,
  `lp_krr_convergence_of_minEigenvalue_le`, `minEigenvalue_gaussianLevelKernel_mono`,
  `minEigenvalue_gaussianLevelKernel_le`, `lp_krr_gaussian_convergence`,
  `lp_eq_5_3_gaussian_counterexample`, `oscillatoryRadialProfile`, `oscillatoryRadialLevelKernel`,
  `isStrictlyPosDefKernel_oscillatoryRadialLevelKernel`, `lp_thm_5_1_index_counterexample`.

## Source correspondence

`manuscript.tex` and `Appendix.tex` (`arXiv:2108.10411v1`):
* Section 5.3, `Eq. (5.3)` (`manuscript.tex:579`) & `Appendix C`, `Lemma C.2`
  (`Appendix.tex:166-188`): `lpApprox_error_succ_eq_mat_mulVec`,
  `lp_eq_5_3_gaussian_counterexample`.
* Section 5.3, `Theorem 5.1` (`manuscript.tex:583-590`), `Section 2.2`, `Eq. (2.6)` & `Remark 2.1`
  (`manuscript.tex:199-203, 234-240`), & `Appendix C.1` (`Appendix.tex:190-212`):
  `lpContractionFactor`, `lp_krr_convergence`, `lp_krr_convergence_of_minEigenvalue_le`,
  `minEigenvalue_gaussianLevelKernel_mono`, `minEigenvalue_gaussianLevelKernel_le`,
  `lp_krr_gaussian_convergence`, `oscillatoryRadialProfile`, `oscillatoryRadialLevelKernel`,
  `isStrictlyPosDefKernel_oscillatoryRadialLevelKernel`, `lp_thm_5_1_index_counterexample`.
* Section 5.3, `Corollary 5.3` (`manuscript.tex:625-627`) & `Appendix C.3`
  (`Appendix.tex:339-341`): `IsSpectrallyBandLimited`, `bandLimited_step_norm_le`,
  `bandLimited_lpResidual_norm_le`, `bandLimited_corollary_counterexample`.

## Formalization Notes

Two discrepancies in `arXiv:2108.10411v1` Section 5.3 are documented and witnessed in this module
(see `README.md#formalization-notes`, items 1 and 3):
1. **Off-by-one kernel level index in Eq. (5.3) and Theorem 5.1**: `manuscript.tex:579` writes
   $\widehat{f}^{(l+1)}([\mathbf{x}_n]) - f([\mathbf{x}_n]) = (\mathbf{I} - \mathbf{P}_{nn}^{(l)})
   (\widehat{f}^{(l)}([\mathbf{x}_n]) - f([\mathbf{x}_n]))$, and `manuscript.tex:586` concludes
   $\|\widehat{f}^{(L+1)}([\mathbf{x}_n]) - f([\mathbf{x}_n])\| \le \prod_{l=0}^L
   (1 - \varepsilon(l)) \|\widehat{f}^{(0)}([\mathbf{x}_n]) - f([\mathbf{x}_n])\|$ for the radial
   LP estimator of Eq. (2.7). Because $\widehat{f}^{(0)} = s^{(0)}$ already uses $k^{(0)}$ and
   $\widehat{f}^{(l+1)} - \widehat{f}^{(l)} = s^{(l+1)}$ regresses on the residual using
   $k^{(l+1)}$, step $l \to l + 1$ applies $\mathbf{I} - \mathbf{P}_{nn}^{(l+1)}$
   (`lpApprox_error_succ_eq_mat_mulVec`, with Eq. (5.3) refuted on `gaussianLevelKernel` by
   `lp_eq_5_3_gaussian_counterexample`), yielding the exact product $\prod_{l=1}^{L+1}
   (1 - \varepsilon(l))$ (`lp_krr_convergence`). For general strictly positive-definite multiscale
   radial kernels $k^{(l)}(u, v) = \Phi(\|u - v\| / r_l)$ of Eq. (2.6), the unshifted product
   $\prod_{l=0}^L (1 - \varepsilon(l))$ can fail at $L = 1 > 0$ on $n = 2$ distinct points in
   $\mathbb{R}^1$ (`lp_thm_5_1_index_counterexample`). For Remark 2.1's Gaussian multiscale kernel
   `gaussianLevelKernel`, however, Schur-product positivity gives $\sigma_{l,n} \le \sigma_{l+1,n}$
   unconditionally (`minEigenvalue_gaussianLevelKernel_mono`), so Theorem 5.1's unshifted bound
   $\prod_{l=0}^L (1 - \varepsilon(l))$ holds unconditionally without extra hypotheses
   (`lp_krr_gaussian_convergence`).
2. **Misstated scalar eigenvalue inequality in Corollary 5.3**: `manuscript.tex:625–627` states
   that if $\mathbf{d}^{(l)}$ is spectrally band-limited with cutoff $\sigma_{\text{cut-off}}$,
   then $1 - \varepsilon(l) < n\lambda / (n\lambda + \sigma_{\text{cut-off}})$. Because
   $1 - \varepsilon(l) = n\lambda / (n\lambda + \sigma_{l,n})$ depends only on the smallest
   eigenvalue $\sigma_{l,n}$ of $\mathbf{K}_{nn}^{(l)}$, this inequality fails whenever
   $\sigma_{l,n} < \sigma_{\text{cut-off}}$ even if $\mathbf{d}^{(l)}$ is orthogonal to the
   low-eigenvalue eigenspace (`bandLimited_corollary_counterexample`); the valid conclusion is the
   residual norm contraction `bandLimited_step_norm_le` / `bandLimited_lpResidual_norm_le`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2108_10411

/-! ### 1. Spectral Band-Limiting and Residual Step Contraction -/

section SpectralBandLimiting

/-- A vector $d \in \mathbb{R}^n$ is spectrally band-limited with cutoff $\sigma_{\mathrm{cut}}$
with respect to a real symmetric matrix $K$ if $d$ is orthogonal to every eigenvector of $K$
whose eigenvalue is strictly less than $\sigma_{\mathrm{cut}}$. -/
def IsSpectrallyBandLimited {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsHermitian) (σ_cut : ℝ) (d : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, hK.eigenvalues i < σ_cut → ⟪hK.eigenvectorBasis i, WithLp.toLp 2 d⟫_ℝ = 0

/-- Definitional unfolding of `IsSpectrallyBandLimited`. -/
theorem isSpectrallyBandLimited_def {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsHermitian) (σ_cut : ℝ) (d : Fin n → ℝ) :
    IsSpectrallyBandLimited hK σ_cut d =
      (∀ i : Fin n, hK.eigenvalues i < σ_cut → ⟪hK.eigenvectorBasis i, WithLp.toLp 2 d⟫_ℝ = 0) :=
  rfl

/-- Characterization of `IsSpectrallyBandLimited`. -/
@[simp, grind =]
theorem isSpectrallyBandLimited_iff {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsHermitian) (σ_cut : ℝ) (d : Fin n → ℝ) :
    IsSpectrallyBandLimited hK σ_cut d ↔
      ∀ i : Fin n, hK.eigenvalues i < σ_cut → ⟪hK.eigenvectorBasis i, WithLp.toLp 2 d⟫_ℝ = 0 :=
  Iff.rfl

/-- **Band-limited KRR residual step contraction**: if $K \succeq 0$, $\lambda > 0$,
$\sigma_{\mathrm{cut}} \ge 0$, and $d$ is spectrally band-limited with cutoff
$\sigma_{\mathrm{cut}}$, then applying the residual propagation matrix
$I_n - K (K + \lambda n I_n)^{-1}$ contracts the Euclidean norm of $d$ by at most
$\frac{\lambda n}{\lambda n + \sigma_{\mathrm{cut}}}$. -/
theorem bandLimited_step_norm_le {n : ℕ} [NeZero n] {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {lam σ_cut : ℝ} (hlam : 0 < lam) (hσ : 0 ≤ σ_cut)
    {d : Fin n → ℝ} (hband : IsSpectrallyBandLimited hK.isHermitian σ_cut d) :
    ‖(WithLp.toLp 2 ((1 - K * (K + (lam * (n : ℝ)) • 1)⁻¹) *ᵥ d) :
        EuclideanSpace ℝ (Fin n))‖ ≤
      (lam * (n : ℝ) / (lam * (n : ℝ) + σ_cut)) *
        ‖(WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))‖ := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let μ : ℝ := lam * (n : ℝ)
  have hμ_pos : 0 < μ := mul_pos hlam hn_pos
  let M : Matrix (Fin n) (Fin n) ℝ := K + μ • 1
  have hM_pd : M.PosDef := Matrix.posDef_add_smul_one_of_posSemidef hK hμ_pos
  have hM_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit
  have hmat : 1 - K * M⁻¹ = μ • M⁻¹ := by
    have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_unit
    have hexp : M * M⁻¹ = K * M⁻¹ + μ • M⁻¹ := by
      simp [M, Matrix.add_mul]
    rw [hexp] at hmul
    exact (eq_sub_of_add_eq' hmul).symm
  let u : Fin n → ℝ := M⁻¹ *ᵥ d
  let w : Fin n → ℝ := (1 - K * M⁻¹) *ᵥ d
  have hw_eq : w = μ • u := by
    dsimp only [w, u]
    rw [hmat, Matrix.smul_mulVec]
  have hd_eq : d = K *ᵥ u + μ • u := by
    have hMu : M *ᵥ u = d := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
    simpa [M, Matrix.add_mulVec, Matrix.smul_mulVec] using hMu.symm
  let b := hK.isHermitian.eigenvectorBasis
  let σ := hK.isHermitian.eigenvalues
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hK.isHermitian
  have hcoord_le : ∀ i : Fin n,
      ‖⟪b i, (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))⟫_ℝ‖ ^ 2 ≤
        (μ / (μ + σ_cut)) ^ 2 * ‖⟪b i, (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))⟫_ℝ‖ ^ 2 := by
    intro i
    have hσi : 0 ≤ σ i := hK.eigenvalues_nonneg i
    have hden_pos : 0 < σ i + μ := by linarith
    have hK_eig : K.toEuclideanLin (b i) = σ i • b i := by
      apply WithLp.ofLp_injective 2
      simpa [Matrix.toLpLin_apply, b, σ] using hK.isHermitian.mulVec_eigenvectorBasis i
    have hK_inner : ⟪b i, (WithLp.toLp 2 (K *ᵥ u) : EuclideanSpace ℝ (Fin n))⟫_ℝ =
        σ i * ⟪b i, (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
      change ⟪b i, K.toEuclideanLin (WithLp.toLp 2 u)⟫_ℝ = _
      rw [(hsymm (b i) (WithLp.toLp 2 u)).symm, hK_eig, real_inner_smul_left]
    have hd_lp : (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) =
        WithLp.toLp 2 (K *ᵥ u) + μ • WithLp.toLp 2 u := by
      rw [hd_eq]; rfl
    have hw_lp : (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n)) = μ • WithLp.toLp 2 u := by
      rw [hw_eq]; rfl
    have hd_inner : ⟪b i, (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))⟫_ℝ =
        (σ i + μ) * ⟪b i, (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
      rw [hd_lp, inner_add_right, hK_inner, real_inner_smul_right]
      ring
    have hw_inner : ⟪b i, (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))⟫_ℝ =
        μ * ⟪b i, (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
      rw [hw_lp, real_inner_smul_right]
    by_cases hlt : σ i < σ_cut
    · have hd0 : ⟪b i, (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := hband i hlt
      rw [hd_inner] at hd0
      have hu0 : ⟪b i, (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 :=
        (mul_eq_zero.mp hd0).resolve_left hden_pos.ne'
      rw [hw_inner, hu0, mul_zero, norm_zero, zero_pow two_ne_zero]
      positivity
    · push Not at hlt
      have hcut_pos : 0 < μ + σ_cut := by linarith
      have hw_rel : ⟪b i, (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))⟫_ℝ =
          (μ / (σ i + μ)) * ⟪b i, (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
        rw [hw_inner, hd_inner]
        field_simp [hden_pos.ne']
      have hratio_le : μ / (σ i + μ) ≤ μ / (μ + σ_cut) :=
        div_le_div_of_nonneg_left hμ_pos.le hcut_pos (by linarith)
      have hratio_sq : (μ / (σ i + μ)) ^ 2 ≤ (μ / (μ + σ_cut)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hratio_le 2
      rw [hw_rel, norm_mul, Real.norm_of_nonneg (by positivity), mul_pow]
      exact mul_le_mul_of_nonneg_right hratio_sq (sq_nonneg _)
  have hsq : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
      ((μ / (μ + σ_cut)) * ‖(WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))‖) ^ 2 := by
    rw [mul_pow, ← b.sum_sq_norm_inner_right (WithLp.toLp 2 w),
      ← b.sum_sq_norm_inner_right (WithLp.toLp 2 d), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hcoord_le i
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Band-limited Laplacian pyramid residual contraction**: specialization of
`bandLimited_step_norm_le` to consecutive full-KRR Laplacian pyramid residuals `lpResidual`. -/
theorem bandLimited_lpResidual_norm_le {X : Type*} {n : ℕ} [NeZero n]
    {k : ℕ → X → X → ℝ} (x : Fin n → X) (y : Fin n → ℝ)
    {lam σ_cut : ℝ} (hlam : 0 < lam) (hσ : 0 ≤ σ_cut) (l : ℕ)
    (hk : Matrix.PosSemidef (k l))
    (hband : IsSpectrallyBandLimited (posSemidef_krrKernelMatrix hk x).isHermitian
      σ_cut (lpResidual k x y lam l)) :
    ‖(WithLp.toLp 2 (lpResidual k x y lam (l + 1)) : EuclideanSpace ℝ (Fin n))‖ ≤
      (lam * (n : ℝ) / (lam * (n : ℝ) + σ_cut)) *
        ‖(WithLp.toLp 2 (lpResidual k x y lam l) : EuclideanSpace ℝ (Fin n))‖ := by
  rw [lpResidual_succ_eq_mat_mulVec]
  exact bandLimited_step_norm_le (posSemidef_krrKernelMatrix hk x) hlam hσ hband

private lemma minEigenvalue_fin_two_unit_diag {a : ℝ} (ha : 0 ≤ a)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian)
    (h00 : M 0 0 = 1) (h01 : M 0 1 = a) (h10 : M 1 0 = a) (h11 : M 1 1 = 1) :
    hM.minEigenvalue = 1 - a := by
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM
  have htr : M.trace = 2 := by
    rw [Matrix.trace_fin_two, h00, h11]
    norm_num
  have hdet : M.det = 1 - a ^ 2 := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11]
    ring
  have hsq : M.trace ^ 2 - 4 * M.det = (2 * a) ^ 2 := by
    rw [htr, hdet]
    ring
  rw [hM.minEigenvalue_congr rfl (Matrix.isHermitian_iff_isSymm.mpr hsymm),
    Matrix.minEigenvalue_fin_two_of_isSymm hsymm, hsq, Real.sqrt_sq (by positivity), htr]
  ring

/-- **Counterexample to the global scalar eigenvalue inequality under spectral band-limiting**: for
the two-node Gaussian Gram matrix at $D = 1, r_0 = 1, l = 0$ on $x = (0, 1)$, the constant vector
$d = (1, 1)$ is spectrally band-limited with cutoff $\sigma_{\mathrm{cut}} = 1$, yet the smallest
eigenvalue $\sigma_{\min} = 1 - \mathrm{e}^{-1/2} < 1$ satisfies
$\frac{2\lambda}{2\lambda + \sigma_{\min}} > \frac{2\lambda}{2\lambda + 1}$ at $\lambda = 1$. -/
theorem bandLimited_corollary_counterexample :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[(0 : ℝ)], !₂[1]]
    let hK := posSemidef_krrKernelMatrix (posSemidef_gaussianLevelKernel zero_lt_one 0) x
    let d : Fin 2 → ℝ := ![1, 1]
    IsSpectrallyBandLimited hK.isHermitian 1 d ∧
      ¬ ((2 : ℝ) * 1 / (2 * 1 + hK.isHermitian.minEigenvalue) < 2 * 1 / (2 * 1 + 1)) := by
  intro x hK d
  have hdist : ‖x 0 - x 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [x]
  let a : ℝ := Real.exp (-1 / 2)
  have ha_pos : 0 < a := Real.exp_pos _
  have hK00 : krrKernelMatrix (gaussianLevelKernel 1 0) x 0 0 = 1 :=
    gaussianLevelKernel_self 1 0 (x 0)
  have hK11 : krrKernelMatrix (gaussianLevelKernel 1 0) x 1 1 = 1 :=
    gaussianLevelKernel_self 1 0 (x 1)
  have hK01 : krrKernelMatrix (gaussianLevelKernel 1 0) x 0 1 = a := by
    rw [krrKernelMatrix_apply, gaussianLevelKernel_eq_exp zero_lt_one 0 (x 0) (x 1), hdist]
    congr 1
    norm_num
  have hK10 : krrKernelMatrix (gaussianLevelKernel 1 0) x 1 0 = a := by
    rw [krrKernelMatrix_apply, gaussianLevelKernel_symm]
    exact hK01
  refine ⟨?_, ?_⟩
  · intro i hi
    let v : Fin 2 → ℝ := (hK.isHermitian.eigenvectorBasis i).ofLp
    have hmul := hK.isHermitian.mulVec_eigenvectorBasis i
    have hr0 := congrFun hmul 0
    have hr1 := congrFun hmul 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hr0 hr1
    change krrKernelMatrix (gaussianLevelKernel 1 0) x 0 0 * v 0 +
        krrKernelMatrix (gaussianLevelKernel 1 0) x 0 1 * v 1 =
      hK.isHermitian.eigenvalues i * v 0 at hr0
    change krrKernelMatrix (gaussianLevelKernel 1 0) x 1 0 * v 0 +
        krrKernelMatrix (gaussianLevelKernel 1 0) x 1 1 * v 1 =
      hK.isHermitian.eigenvalues i * v 1 at hr1
    rw [hK00, hK01] at hr0
    rw [hK10, hK11] at hr1
    have hsum : (1 + a - hK.isHermitian.eigenvalues i) * (v 0 + v 1) = 0 := by
      linarith
    have hne : 1 + a - hK.isHermitian.eigenvalues i ≠ 0 := by linarith
    have hv01 : v 0 + v 1 = 0 := (mul_eq_zero.mp hsum).resolve_left hne
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, d, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact hv01
  · have hmin : hK.isHermitian.minEigenvalue = 1 - a :=
      minEigenvalue_fin_two_unit_diag ha_pos.le hK.isHermitian hK00 hK01 hK10 hK11
    rw [hmin]
    have hden_pos : 0 < (2 : ℝ) * 1 + (1 - a) := by
      have ha_lt : a < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have hlt : (2 : ℝ) * 1 / (2 * 1 + 1) < (2 : ℝ) * 1 / (2 * 1 + (1 - a)) :=
      div_lt_div_of_pos_left (by norm_num) hden_pos (by linarith)
    exact not_lt.mpr hlt.le

end SpectralBandLimiting

/-! ### 2. Full-KRR Laplacian Pyramid Error Recurrence and Convergence -/

section ResidualRecurrence

/-- Per-level Laplacian pyramid contraction factor
$1 - \varepsilon(l) = \frac{n \lambda}{n \lambda + \sigma_{\min}}$. -/
noncomputable def lpContractionFactor (n : ℕ) (lam σ_min : ℝ) : ℝ :=
  (n : ℝ) * lam / ((n : ℝ) * lam + σ_min)

/-- Definitional unfolding of `lpContractionFactor`. -/
theorem lpContractionFactor_def (n : ℕ) (lam σ_min : ℝ) :
    lpContractionFactor n lam σ_min = (n : ℝ) * lam / ((n : ℝ) * lam + σ_min) :=
  rfl

/-- Complementary form $1 - \frac{\sigma_{\min}}{n \lambda + \sigma_{\min}}$ of
`lpContractionFactor`. -/
theorem lpContractionFactor_eq_one_sub (n : ℕ) {lam σ_min : ℝ}
    (hne : (n : ℝ) * lam + σ_min ≠ 0) :
    lpContractionFactor n lam σ_min = 1 - σ_min / ((n : ℝ) * lam + σ_min) := by
  rw [lpContractionFactor_def]
  field_simp [hne]
  ring

/-- Nonnegativity of `lpContractionFactor` for $\lambda \ge 0$ and $\sigma_{\min} \ge 0$. -/
theorem lpContractionFactor_nonneg (n : ℕ) {lam σ_min : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 ≤ σ_min) :
    0 ≤ lpContractionFactor n lam σ_min := by
  rw [lpContractionFactor_def]
  positivity

/-- Strict contraction `lpContractionFactor n lam σ_min < 1` when $n \ge 1$, $\lambda > 0$,
and $\sigma_{\min} > 0$. -/
theorem lpContractionFactor_lt_one {n : ℕ} [NeZero n] {lam σ_min : ℝ}
    (hlam : 0 < lam) (hσ : 0 < σ_min) :
    lpContractionFactor n lam σ_min < 1 := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [lpContractionFactor_def]
  exact (div_lt_one (by positivity)).mpr (by linarith)

/-- Weak contraction `lpContractionFactor n lam σ_min ≤ 1` when $n \ge 1$, $\lambda > 0$,
and $\sigma_{\min} \ge 0$. -/
theorem lpContractionFactor_le_one {n : ℕ} [NeZero n] {lam σ_min : ℝ}
    (hlam : 0 < lam) (hσ : 0 ≤ σ_min) :
    lpContractionFactor n lam σ_min ≤ 1 := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [lpContractionFactor_def]
  exact (div_le_one (by positivity)).mpr (by linarith)

private lemma lpApprox_sub_eq_neg_lpResidual {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ)
    (x : Fin n → X) (f_vec : Fin n → ℝ) (lam : ℝ) (l : ℕ) :
    (fun i : Fin n ↦ lpApprox k x f_vec lam l (x i) - f_vec i) =
      -lpResidual k x f_vec lam (l + 1) := by
  ext i
  change lpApprox k x f_vec lam l (x i) - f_vec i =
    -(f_vec i - lpApprox k x f_vec lam l (x i))
  ring

/-- **Exact level-shifted error propagation identity**: the sample error vector
$\widehat{f}^{(l+1)}([\mathbf{x}_n]) - \mathbf{y}$ satisfies
$$\widehat{f}^{(l+1)}([\mathbf{x}_n]) - \mathbf{y} =
  \bigl(\mathbf{I}_n - \mathbf{K}_{nn}^{(l+1)}(\mathbf{K}_{nn}^{(l+1)} +
    \lambda n \mathbf{I}_n)^{-1}\bigr)\bigl(\widehat{f}^{(l)}([\mathbf{x}_n]) - \mathbf{y}\bigr),$$
with kernel matrix at level $l + 1$. -/
theorem lpApprox_error_succ_eq_mat_mulVec {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ)
    (x : Fin n → X) (f_vec : Fin n → ℝ) (lam : ℝ) (l : ℕ) :
    (fun i : Fin n ↦ lpApprox k x f_vec lam (l + 1) (x i) - f_vec i) =
      (1 - krrKernelMatrix (k (l + 1)) x * (krrLinearSystemMatrix (k (l + 1)) x lam)⁻¹) *ᵥ
        (fun i : Fin n ↦ lpApprox k x f_vec lam l (x i) - f_vec i) := by
  rw [lpApprox_sub_eq_neg_lpResidual k x f_vec lam (l + 1),
    lpApprox_sub_eq_neg_lpResidual k x f_vec lam l,
    lpResidual_succ_eq_mat_mulVec k x f_vec lam (l + 1), Matrix.mulVec_neg]

private lemma lpResidual_step_norm_le {X : Type*} {n : ℕ} [NeZero n]
    {k : ℕ → X → X → ℝ} (hk : ∀ l, Matrix.PosSemidef (k l))
    (x : Fin n → X) (f_vec : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (l : ℕ) :
    let σ : ℕ → ℝ := fun m ↦ (posSemidef_krrKernelMatrix (hk m) x).isHermitian.minEigenvalue
    ‖(WithLp.toLp 2 (lpResidual k x f_vec lam (l + 1)) : EuclideanSpace ℝ (Fin n))‖ ≤
      lpContractionFactor n lam (σ l) *
        ‖(WithLp.toLp 2 (lpResidual k x f_vec lam l) : EuclideanSpace ℝ (Fin n))‖ := by
  intro σ
  have hKl := posSemidef_krrKernelMatrix (hk l) x
  have hσ_nonneg : 0 ≤ σ l := hKl.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hKl
  have hband : IsSpectrallyBandLimited hKl.isHermitian (σ l) (lpResidual k x f_vec lam l) :=
    fun i hlt ↦ absurd (hKl.isHermitian.minEigenvalue_le_eigenvalues i) hlt.not_ge
  have hstep := bandLimited_lpResidual_norm_le x f_vec hlam hσ_nonneg l (hk l) hband
  simpa only [lpContractionFactor_def, mul_comm lam (n : ℝ)] using hstep

/-- **Multi-level convergence of the full-KRR Laplacian pyramid**: for any sequence of positive
semidefinite kernels $k^{(l)}$, sample design $x$, target vector $f$, and $\lambda > 0$, the
Euclidean training error at level $L + 1$ satisfies both
$$\|\widehat{f}^{(L+1)}([\mathbf{x}_n]) - f\| \le
  \Bigl(\prod_{l=1}^{L+1} (1 - \varepsilon(l))\Bigr) \|\widehat{f}^{(0)}([\mathbf{x}_n]) - f\|$$
and
$$\|\widehat{f}^{(L+1)}([\mathbf{x}_n]) - f\| \le
  \Bigl(\prod_{l=0}^{L+1} (1 - \varepsilon(l))\Bigr) \|f\|.$$ -/
theorem lp_krr_convergence {X : Type*} {n : ℕ} [NeZero n] {k : ℕ → X → X → ℝ}
    (hk : ∀ l, Matrix.PosSemidef (k l)) (x : Fin n → X) (f_vec : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (L : ℕ) :
    let σ : ℕ → ℝ := fun l ↦ (posSemidef_krrKernelMatrix (hk l) x).isHermitian.minEigenvalue
    ‖(WithLp.toLp 2 (fun i ↦ lpApprox k x f_vec lam (L + 1) (x i) - f_vec i) :
        EuclideanSpace ℝ (Fin n))‖ ≤
      (∏ l ∈ Finset.Icc 1 (L + 1), lpContractionFactor n lam (σ l)) *
        ‖(WithLp.toLp 2 (fun i ↦ lpApprox k x f_vec lam 0 (x i) - f_vec i) :
          EuclideanSpace ℝ (Fin n))‖ ∧
    ‖(WithLp.toLp 2 (fun i ↦ lpApprox k x f_vec lam (L + 1) (x i) - f_vec i) :
        EuclideanSpace ℝ (Fin n))‖ ≤
      (∏ l ∈ Finset.range (L + 2), lpContractionFactor n lam (σ l)) *
        ‖(WithLp.toLp 2 f_vec : EuclideanSpace ℝ (Fin n))‖ := by
  intro σ
  have hcf_nonneg : ∀ m : ℕ, 0 ≤ lpContractionFactor n lam (σ m) := by
    intro m
    have hKm := posSemidef_krrKernelMatrix (hk m) x
    exact lpContractionFactor_nonneg n hlam.le
      (hKm.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hKm)
  have herr_norm : ∀ m : ℕ,
      ‖(WithLp.toLp 2 (fun i ↦ lpApprox k x f_vec lam m (x i) - f_vec i) :
          EuclideanSpace ℝ (Fin n))‖ =
        ‖(WithLp.toLp 2 (lpResidual k x f_vec lam (m + 1)) : EuclideanSpace ℝ (Fin n))‖ := by
    intro m
    rw [lpApprox_sub_eq_neg_lpResidual k x f_vec lam m, WithLp.toLp_neg, norm_neg]
  have hres_bound : ∀ M : ℕ,
      ‖(WithLp.toLp 2 (lpResidual k x f_vec lam M) : EuclideanSpace ℝ (Fin n))‖ ≤
        (∏ l ∈ Finset.range M, lpContractionFactor n lam (σ l)) *
          ‖(WithLp.toLp 2 f_vec : EuclideanSpace ℝ (Fin n))‖ := by
    intro M
    induction M with
    | zero => simp [lpResidual_zero]
    | succ m ih =>
      calc ‖(WithLp.toLp 2 (lpResidual k x f_vec lam (m + 1)) : EuclideanSpace ℝ (Fin n))‖
          ≤ lpContractionFactor n lam (σ m) *
              ‖(WithLp.toLp 2 (lpResidual k x f_vec lam m) : EuclideanSpace ℝ (Fin n))‖ :=
            lpResidual_step_norm_le hk x f_vec hlam m
        _ ≤ lpContractionFactor n lam (σ m) *
              ((∏ l ∈ Finset.range m, lpContractionFactor n lam (σ l)) *
                ‖(WithLp.toLp 2 f_vec : EuclideanSpace ℝ (Fin n))‖) :=
            mul_le_mul_of_nonneg_left ih (hcf_nonneg m)
        _ = (∏ l ∈ Finset.range (m + 1), lpContractionFactor n lam (σ l)) *
              ‖(WithLp.toLp 2 f_vec : EuclideanSpace ℝ (Fin n))‖ := by
            rw [Finset.prod_range_succ]
            ring
  have hIcc_bound : ∀ M : ℕ,
      ‖(WithLp.toLp 2 (lpResidual k x f_vec lam (M + 2)) : EuclideanSpace ℝ (Fin n))‖ ≤
        (∏ l ∈ Finset.Icc 1 (M + 1), lpContractionFactor n lam (σ l)) *
          ‖(WithLp.toLp 2 (lpResidual k x f_vec lam 1) : EuclideanSpace ℝ (Fin n))‖ := by
    intro M
    induction M with
    | zero =>
      simpa using lpResidual_step_norm_le hk x f_vec hlam 1
    | succ m ih =>
      have hnotMem : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      have hIcc_eq : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext l
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      calc ‖(WithLp.toLp 2 (lpResidual k x f_vec lam (m + 3)) : EuclideanSpace ℝ (Fin n))‖
          ≤ lpContractionFactor n lam (σ (m + 2)) *
              ‖(WithLp.toLp 2 (lpResidual k x f_vec lam (m + 2)) : EuclideanSpace ℝ (Fin n))‖ :=
            lpResidual_step_norm_le hk x f_vec hlam (m + 2)
        _ ≤ lpContractionFactor n lam (σ (m + 2)) *
              ((∏ l ∈ Finset.Icc 1 (m + 1), lpContractionFactor n lam (σ l)) *
                ‖(WithLp.toLp 2 (lpResidual k x f_vec lam 1) : EuclideanSpace ℝ (Fin n))‖) :=
            mul_le_mul_of_nonneg_left ih (hcf_nonneg (m + 2))
        _ = (∏ l ∈ Finset.Icc 1 (m + 2), lpContractionFactor n lam (σ l)) *
              ‖(WithLp.toLp 2 (lpResidual k x f_vec lam 1) : EuclideanSpace ℝ (Fin n))‖ := by
            rw [hIcc_eq, Finset.prod_insert hnotMem]
            ring
  refine ⟨?_, ?_⟩
  · rw [herr_norm (L + 1), herr_norm 0]
    exact hIcc_bound L
  · rw [herr_norm (L + 1)]
    exact hres_bound (L + 2)

/-- **Monotone-eigenvalue recovery of the $\prod_{l=0}^L$ bound**: whenever
$\sigma_{\min}(\mathbf{K}_{nn}^{(0)}) \le \sigma_{\min}(\mathbf{K}_{nn}^{(L+1)})$, the
contraction factor at level $L + 1$ is bounded by that at level $0$, so the product over
$0 \le l \le L$ also bounds the level-$(L+1)$ training error relative to level $0$. -/
theorem lp_krr_convergence_of_minEigenvalue_le {X : Type*} {n : ℕ} [NeZero n]
    {k : ℕ → X → X → ℝ} (hk : ∀ l, Matrix.PosSemidef (k l))
    (x : Fin n → X) (f_vec : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (L : ℕ)
    (hσ : (posSemidef_krrKernelMatrix (hk 0) x).isHermitian.minEigenvalue ≤
      (posSemidef_krrKernelMatrix (hk (L + 1)) x).isHermitian.minEigenvalue) :
    let σ : ℕ → ℝ := fun l ↦ (posSemidef_krrKernelMatrix (hk l) x).isHermitian.minEigenvalue
    ‖(WithLp.toLp 2 (fun i ↦ lpApprox k x f_vec lam (L + 1) (x i) - f_vec i) :
        EuclideanSpace ℝ (Fin n))‖ ≤
      (∏ l ∈ Finset.range (L + 1), lpContractionFactor n lam (σ l)) *
        ‖(WithLp.toLp 2 (fun i ↦ lpApprox k x f_vec lam 0 (x i) - f_vec i) :
          EuclideanSpace ℝ (Fin n))‖ := by
  intro σ
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hK0 := posSemidef_krrKernelMatrix (hk 0) x
  have hσ0 : 0 ≤ σ 0 := hK0.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hK0
  have hcf_le : lpContractionFactor n lam (σ (L + 1)) ≤ lpContractionFactor n lam (σ 0) := by
    rw [lpContractionFactor_def, lpContractionFactor_def]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hcf_nonneg : ∀ m : ℕ, 0 ≤ lpContractionFactor n lam (σ m) := by
    intro m
    have hKm := posSemidef_krrKernelMatrix (hk m) x
    exact lpContractionFactor_nonneg n hlam.le
      (hKm.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hKm)
  have hprod_le :
      ∏ l ∈ Finset.Icc 1 (L + 1), lpContractionFactor n lam (σ l) ≤
        ∏ l ∈ Finset.range (L + 1), lpContractionFactor n lam (σ l) := by
    have hnotMem1 : L + 1 ∉ Finset.Icc 1 L := by simp
    have hIcc1 : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem0 : (0 : ℕ) ∉ Finset.Icc 1 L := by simp
    have hrange : Finset.range (L + 1) = insert 0 (Finset.Icc 1 L) := by
      ext l
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hIcc1, Finset.prod_insert hnotMem1, hrange, Finset.prod_insert hnotMem0]
    exact mul_le_mul_of_nonneg_right hcf_le (Finset.prod_nonneg fun m _ ↦ hcf_nonneg m)
  exact (lp_krr_convergence hk x f_vec hlam L).1.trans
    (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _))

private lemma minEigenvalue_le_hadamard_of_diag_one {n : ℕ} [NeZero n]
    {A M : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hM : M.PosSemidef)
    (hdiag : ∀ i, M i i = 1) :
    hA.minEigenvalue ≤ (hA.hadamard hM.isHermitian).minEigenvalue := by
  let c : ℝ := hA.minEigenvalue
  have hsub_herm : (A - c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    hA.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))
  have hsub_psd : (A - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsub_herm, fun v ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    exact hA.minEigenvalue_mul_dotProduct_le v
  have hhad_psd : ((A - c • (1 : Matrix (Fin n) (Fin n) ℝ)).hadamard M).PosSemidef :=
    hsub_psd.hadamard hM
  have hhad_eq : (A - c • (1 : Matrix (Fin n) (Fin n) ℝ)).hadamard M =
      A.hadamard M - c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul]
    congr 1
    by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · simp [Matrix.one_apply_ne hij]
  rw [hhad_eq] at hhad_psd
  let hAM := hA.hadamard hM.isHermitian
  obtain ⟨i₀, hi₀⟩ := hAM.isLeast_range_eigenvalues_minEigenvalue.1
  let b := hAM.eigenvectorBasis i₀
  let v : Fin n → ℝ := b.ofLp
  have hv_pos : 0 ≤ star v ⬝ᵥ (A.hadamard M - c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hhad_psd).2 v
  have hmul : (A.hadamard M) *ᵥ v = hAM.minEigenvalue • v := by
    simpa [v, b, hi₀] using hAM.mulVec_eigenvectorBasis i₀
  have hnorm : v ⬝ᵥ v = 1 := by
    have hb : ‖b‖ = 1 := hAM.eigenvectorBasis.orthonormal.1 i₀
    have hsq : ‖b‖ ^ 2 = 1 := by rw [hb, one_pow]
    rwa [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hsq
  simp only [star_trivial, Matrix.sub_mulVec, hmul, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hv_pos
  linarith

/-- **Schur-product minimum-eigenvalue monotonicity for Gaussian level kernels**: for any
$r_0 > 0$, resolution level $l \in \mathbb{N}$, and sample family
$x : \mathrm{Fin}\,n \to \mathbb{R}^D$ ($n \ge 1$), halving the Gaussian bandwidth from $r_l$ to
$r_{l+1} = r_l / 2$ multiplies $\mathbf{K}_{nn}^{(l)}$ entrywise by a unit-diagonal positive
semidefinite Gaussian Gram matrix, so $\sigma_{\min}(\mathbf{K}_{nn}^{(l)}) \le
\sigma_{\min}(\mathbf{K}_{nn}^{(l+1)})$. -/
theorem minEigenvalue_gaussianLevelKernel_mono {D n : ℕ} [NeZero n] {r₀ : ℝ} (hr₀ : 0 < r₀)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (l : ℕ) :
    (posSemidef_krrKernelMatrix (posSemidef_gaussianLevelKernel hr₀ l)
        x).isHermitian.minEigenvalue ≤
      (posSemidef_krrKernelMatrix (posSemidef_gaussianLevelKernel hr₀ (l + 1))
        x).isHermitian.minEigenvalue := by
  let γ : ℝ := (2 * ((2 : ℝ)⁻¹ ^ l * r₀) ^ 2)⁻¹
  have hγ : 0 < γ := by positivity
  have h3γ : 0 < 3 * γ := by positivity
  have hM_psd : (krrKernelMatrix (RadialBasis.gaussianKernel (3 * γ)) x).PosSemidef :=
    posSemidef_krrKernelMatrix (RadialBasis.isStrictlyPosDefKernel_gaussianKernel h3γ).posSemidef x
  have hM_diag : ∀ i : Fin n, krrKernelMatrix (RadialBasis.gaussianKernel (3 * γ)) x i i = 1 :=
    fun i ↦ RadialBasis.gaussianKernel_self (3 * γ) (x i)
  have hKl := posSemidef_krrKernelMatrix (posSemidef_gaussianLevelKernel hr₀ l) x
  have hKl1 := posSemidef_krrKernelMatrix (posSemidef_gaussianLevelKernel hr₀ (l + 1)) x
  have hhad : krrKernelMatrix (gaussianLevelKernel r₀ (l + 1)) x =
      (krrKernelMatrix (gaussianLevelKernel r₀ l) x).hadamard
        (krrKernelMatrix (RadialBasis.gaussianKernel (3 * γ)) x) := by
    ext i j
    simp only [krrKernelMatrix_apply, Matrix.hadamard_apply, gaussianLevelKernel_def,
      RadialBasis.gaussianKernel_def, ← Real.exp_add]
    congr 1
    have hr_ne : ((2 : ℝ)⁻¹ ^ l * r₀) ≠ 0 := by positivity
    dsimp only [γ]
    rw [pow_succ]
    field_simp [hr_ne]
    ring
  rw [Matrix.IsHermitian.minEigenvalue_congr hhad hKl1.isHermitian
    (hKl.isHermitian.hadamard hM_psd.isHermitian)]
  exact minEigenvalue_le_hadamard_of_diag_one hKl.isHermitian hM_psd hM_diag

/-- Transitive minimum-eigenvalue monotonicity $\sigma_{\min}(\mathbf{K}_{nn}^{(l_1)}) \le
\sigma_{\min}(\mathbf{K}_{nn}^{(l_2)})$ for `gaussianLevelKernel r₀` whenever $l_1 \le l_2$. -/
theorem minEigenvalue_gaussianLevelKernel_le {D n : ℕ} [NeZero n] {r₀ : ℝ} (hr₀ : 0 < r₀)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) :
    (posSemidef_krrKernelMatrix (posSemidef_gaussianLevelKernel hr₀ l₁)
        x).isHermitian.minEigenvalue ≤
      (posSemidef_krrKernelMatrix (posSemidef_gaussianLevelKernel hr₀ l₂)
        x).isHermitian.minEigenvalue := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (ih (Nat.le_add_right l₁ k)).trans (minEigenvalue_gaussianLevelKernel_mono hr₀ x (l₁ + k))

/-- **Unconditional multi-scale Gaussian Laplacian pyramid convergence**: for `gaussianLevelKernel`
with $r_0 > 0$, constant regularization $\lambda > 0$, and any $L \in \mathbb{N}$, Schur-product
minimum-eigenvalue monotonicity yields the unshifted product contraction bound
$$\|\widehat{f}^{(L+1)}([\mathbf{x}_n]) - \mathbf{f}\|_2 \le
  \left(\prod_{l=0}^L (1 - \varepsilon(l))\right)
  \|\widehat{f}^{(0)}([\mathbf{x}_n]) - \mathbf{f}\|_2$$
without any auxiliary eigenvalue-ordering hypothesis. -/
theorem lp_krr_gaussian_convergence {D n : ℕ} [NeZero n] {r₀ : ℝ} (hr₀ : 0 < r₀)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (f_vec : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (L : ℕ) :
    let σ : ℕ → ℝ := fun l ↦
      (posSemidef_krrKernelMatrix (posSemidef_gaussianLevelKernel hr₀ l)
        x).isHermitian.minEigenvalue
    ‖(WithLp.toLp 2 (fun i ↦ lpApprox (gaussianLevelKernel r₀) x f_vec lam (L + 1) (x i) -
        f_vec i) : EuclideanSpace ℝ (Fin n))‖ ≤
      (∏ l ∈ Finset.range (L + 1), lpContractionFactor n lam (σ l)) *
        ‖(WithLp.toLp 2 (fun i ↦ lpApprox (gaussianLevelKernel r₀) x f_vec lam 0 (x i) -
            f_vec i) : EuclideanSpace ℝ (Fin n))‖ :=
  lp_krr_convergence_of_minEigenvalue_le (posSemidef_gaussianLevelKernel hr₀) x f_vec hlam L
    (minEigenvalue_gaussianLevelKernel_le hr₀ x (Nat.zero_le (L + 1)))

private lemma finTwo_antisymm_step {X : Type*} (k : X → X → ℝ) (x : Fin 2 → X)
    {a : ℝ} (ha : a < 3)
    (h00 : k (x 0) (x 0) = 1) (h01 : k (x 0) (x 1) = a)
    (h10 : k (x 1) (x 0) = a) (h11 : k (x 1) (x 1) = 1)
    (hpd : (krrLinearSystemMatrix k x 1).PosDef) (c : ℝ) :
    (1 - krrKernelMatrix k x * (krrLinearSystemMatrix k x 1)⁻¹) *ᵥ
        (c • (![1, -1] : Fin 2 → ℝ)) =
      (c * (2 / (3 - a))) • (![1, -1] : Fin 2 → ℝ) := by
  have hunit : IsUnit (krrLinearSystemMatrix k x 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have h3a : (3 : ℝ) - a ≠ 0 := by linarith
  let v : Fin 2 → ℝ := ![(3 - a)⁻¹, -(3 - a)⁻¹]
  have hAv : krrLinearSystemMatrix k x 1 *ᵥ v = ![1, -1] := by
    ext i
    fin_cases i <;>
      · simp [krrLinearSystemMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          h00, h01, h10, h11, v]
        field_simp [h3a]
        ring
  have hinv : (krrLinearSystemMatrix k x 1)⁻¹ *ᵥ (![1, -1] : Fin 2 → ℝ) = v := by
    rw [← hAv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hstep1 : (1 - krrKernelMatrix k x * (krrLinearSystemMatrix k x 1)⁻¹) *ᵥ
      (![1, -1] : Fin 2 → ℝ) = (2 / (3 - a)) • (![1, -1] : Fin 2 → ℝ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hinv]
    ext i
    fin_cases i <;>
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11, v]
        field_simp [h3a]
        ring
  rw [Matrix.mulVec_smul, hstep1, smul_smul, mul_comm c _]

/-- **Gaussian counterexample to the unshifted level-$l$ recurrence**: for $D = 1$, $n = 2$,
$r_0 = 1$, $\lambda = 1$, nodes $x = (0, 1)$, and labels $y = (1, -1)$, the level-1 error vector
$\widehat{f}^{(1)}([\mathbf{x}_2]) - \mathbf{y}$ uses $\mathbf{K}_{nn}^{(1)}$ rather than
$\mathbf{K}_{nn}^{(0)}$. -/
theorem lp_eq_5_3_gaussian_counterexample :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[(0 : ℝ)], !₂[1]]
    let y : Fin 2 → ℝ := ![1, -1]
    (fun i ↦ lpApprox (gaussianLevelKernel 1) x y 1 1 (x i) - y i) ≠
      (1 - krrKernelMatrix (gaussianLevelKernel 1 0) x *
        (krrLinearSystemMatrix (gaussianLevelKernel 1 0) x 1)⁻¹) *ᵥ
        (fun i ↦ lpApprox (gaussianLevelKernel 1) x y 1 0 (x i) - y i) := by
  intro x y heq
  have hdist : ‖x 0 - x 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [x]
  let a₀ : ℝ := Real.exp (-1 / 2)
  let a₁ : ℝ := Real.exp (-2)
  have ha₀_pos : 0 < a₀ := Real.exp_pos _
  have ha₁_pos : 0 < a₁ := Real.exp_pos _
  have ha₀_lt1 : a₀ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have ha₁_lt_a₀ : a₁ < a₀ := Real.exp_lt_exp.mpr (by norm_num)
  have h0_00 : gaussianLevelKernel 1 0 (x 0) (x 0) = 1 := gaussianLevelKernel_self 1 0 (x 0)
  have h0_11 : gaussianLevelKernel 1 0 (x 1) (x 1) = 1 := gaussianLevelKernel_self 1 0 (x 1)
  have h0_01 : gaussianLevelKernel 1 0 (x 0) (x 1) = a₀ := by
    rw [gaussianLevelKernel_eq_exp zero_lt_one 0 (x 0) (x 1), hdist]
    congr 1; norm_num
  have h0_10 : gaussianLevelKernel 1 0 (x 1) (x 0) = a₀ := by
    rw [gaussianLevelKernel_symm, h0_01]
  have h1_00 : gaussianLevelKernel 1 1 (x 0) (x 0) = 1 := gaussianLevelKernel_self 1 1 (x 0)
  have h1_11 : gaussianLevelKernel 1 1 (x 1) (x 1) = 1 := gaussianLevelKernel_self 1 1 (x 1)
  have h1_01 : gaussianLevelKernel 1 1 (x 0) (x 1) = a₁ := by
    rw [gaussianLevelKernel_eq_exp zero_lt_one 1 (x 0) (x 1), hdist]
    congr 1; norm_num
  have h1_10 : gaussianLevelKernel 1 1 (x 1) (x 0) = a₁ := by
    rw [gaussianLevelKernel_symm, h1_01]
  have hpd0 := posDef_krrLinearSystemMatrix (posSemidef_gaussianLevelKernel zero_lt_one 0)
    zero_lt_two x one_pos
  have hpd1 := posDef_krrLinearSystemMatrix (posSemidef_gaussianLevelKernel zero_lt_one 1)
    zero_lt_two x one_pos
  have hy_smul : y = (1 : ℝ) • (![1, -1] : Fin 2 → ℝ) := by simp [y]
  have hres1 : lpResidual (gaussianLevelKernel 1) x y 1 1 =
      (2 / (3 - a₀)) • (![1, -1] : Fin 2 → ℝ) := by
    rw [lpResidual_succ_eq_mat_mulVec, lpResidual_zero, hy_smul]
    simpa using finTwo_antisymm_step (gaussianLevelKernel 1 0) x (by linarith)
      h0_00 h0_01 h0_10 h0_11 hpd0 1
  have herr0 : (fun i : Fin 2 ↦ lpApprox (gaussianLevelKernel 1) x y 1 0 (x i) - y i) =
      (-2 / (3 - a₀)) • (![1, -1] : Fin 2 → ℝ) := by
    ext i
    have hi := congrFun hres1 i
    have hsub : lpApprox (gaussianLevelKernel 1) x y 1 0 (x i) - y i =
        -lpResidual (gaussianLevelKernel 1) x y 1 1 i := by
      change lpApprox (gaussianLevelKernel 1) x y 1 0 (x i) - y i =
        -(y i - lpApprox (gaussianLevelKernel 1) x y 1 0 (x i))
      ring
    rw [hsub, hi]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hlhs : (fun i : Fin 2 ↦ lpApprox (gaussianLevelKernel 1) x y 1 1 (x i) - y i) =
      ((-2 / (3 - a₀)) * (2 / (3 - a₁))) • (![1, -1] : Fin 2 → ℝ) := by
    rw [lpApprox_error_succ_eq_mat_mulVec, herr0]
    exact finTwo_antisymm_step (gaussianLevelKernel 1 1) x (by linarith)
      h1_00 h1_01 h1_10 h1_11 hpd1 (-2 / (3 - a₀))
  have hrhs : (1 - krrKernelMatrix (gaussianLevelKernel 1 0) x *
        (krrLinearSystemMatrix (gaussianLevelKernel 1 0) x 1)⁻¹) *ᵥ
        (fun i ↦ lpApprox (gaussianLevelKernel 1) x y 1 0 (x i) - y i) =
      ((-2 / (3 - a₀)) * (2 / (3 - a₀))) • (![1, -1] : Fin 2 → ℝ) := by
    rw [herr0]
    exact finTwo_antisymm_step (gaussianLevelKernel 1 0) x (by linarith)
      h0_00 h0_01 h0_10 h0_11 hpd0 (-2 / (3 - a₀))
  rw [hlhs, hrhs] at heq
  have h0 := congrFun heq 0
  simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one] at h0
  have h3a₀ : (3 : ℝ) - a₀ ≠ 0 := by linarith
  have h3a₁ : (3 : ℝ) - a₁ ≠ 0 := by linarith
  have hratio_eq : (2 : ℝ) / (3 - a₁) = 2 / (3 - a₀) := by
    have hfactor : (-2 / (3 - a₀)) ≠ 0 := div_ne_zero (by norm_num) h3a₀
    exact mul_left_cancel₀ hfactor h0
  field_simp [h3a₀, h3a₁] at hratio_eq
  linarith

/-- Oscillatory unit-diagonal radial profile
$\Phi(t) = \mathrm{e}^{-t^2 / 32} \cos(\frac{\pi}{2} t) \cos^2(\frac{\pi}{4} t)$ generating a
strictly positive-definite multiscale radial kernel on $\mathbb{R}^1$. -/
noncomputable def oscillatoryRadialProfile (t : ℝ) : ℝ :=
  Real.exp (-t ^ 2 / 32) * Real.cos (Real.pi / 2 * t) * Real.cos (Real.pi / 4 * t) ^ 2

/-- Multiscale radial kernel $k^{(l)}(u, v) = \Phi(\|u - v\| / (2^{-l} r_0))$ on
`EuclideanSpace ℝ (Fin 1)` with dyadic bandwidth $r_l = 2^{-l} r_0$. -/
noncomputable def oscillatoryRadialLevelKernel (r₀ : ℝ) (l : ℕ)
    (u v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  oscillatoryRadialProfile (‖u - v‖ / ((2 : ℝ)⁻¹ ^ l * r₀))

private lemma cosineCoordMatrix_posSemidef {n : ℕ} (a : ℝ) (u : Fin n → ℝ) :
    (Matrix.of fun i j ↦ Real.cos (a * (u i - u j))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    rw [show a * (u j - u i) = -(a * (u i - u j)) by ring, Real.cos_neg]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply]
    have hsum : ∑ i : Fin n, c i * ∑ j : Fin n, Real.cos (a * (u i - u j)) * c j =
        (∑ i : Fin n, c i * Real.cos (a * u i)) ^ 2 +
          (∑ i : Fin n, c i * Real.sin (a * u i)) ^ 2 := by
      have hterm : ∀ i j : Fin n, Real.cos (a * (u i - u j)) =
          Real.cos (a * u i) * Real.cos (a * u j) + Real.sin (a * u i) * Real.sin (a * u j) :=
        fun i j ↦ by rw [mul_sub, Real.cos_sub]
      simp_rw [hterm, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    positivity

private lemma norm_fin_one_eq_abs (u v : EuclideanSpace ℝ (Fin 1)) :
    ‖u - v‖ = |u 0 - v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.sqrt_sq_eq_abs]

/-- Strict positive definiteness of `oscillatoryRadialLevelKernel r₀ l` on
`EuclideanSpace ℝ (Fin 1)` for every $r_0 > 0$ and level $l \in \mathbb{N}$. -/
theorem isStrictlyPosDefKernel_oscillatoryRadialLevelKernel {r₀ : ℝ} (hr₀ : 0 < r₀) (l : ℕ) :
    Matrix.IsStrictlyPosDefKernel (oscillatoryRadialLevelKernel r₀ l) := by
  rw [Matrix.isStrictlyPosDefKernel_iff_forall_posDef]
  intro n x hx
  cases n with
  | zero =>
    refine ⟨?_, fun c hc ↦ False.elim (hc (Subsingleton.elim c 0))⟩
    ext i j; exact Fin.elim0 i
  | succ m =>
    let rl : ℝ := (2 : ℝ)⁻¹ ^ l * r₀
    have hrl : 0 < rl := by positivity
    let γ : ℝ := (32 * rl ^ 2)⁻¹
    have hγ : 0 < γ := by positivity
    let G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j ↦ RadialBasis.gaussianKernel γ (x i) (x j)
    let C₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j ↦ Real.cos (Real.pi / (2 * rl) * (x i 0 - x j 0))
    let C₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j ↦ Real.cos (Real.pi / (4 * rl) * (x i 0 - x j 0))
    have hG_pd : G.PosDef :=
      (RadialBasis.isStrictlyPosDefKernel_gaussianKernel hγ).posDef_of_injective hx
    have hC₁_psd : C₁.PosSemidef := cosineCoordMatrix_posSemidef _ _
    have hC₂_psd : C₂.PosSemidef := cosineCoordMatrix_posSemidef _ _
    have hC₁_diag : ∀ i, C₁ i i = 1 := fun i ↦ by simp [C₁]
    have hC₂_diag : ∀ i, C₂ i i = 1 := fun i ↦ by simp [C₂]
    have ha₁ : 0 ≤ Real.pi / (2 * rl) := by positivity
    have ha₂ : 0 ≤ Real.pi / (4 * rl) := by positivity
    have hK_eq : (Matrix.of fun i j ↦ oscillatoryRadialLevelKernel r₀ l (x i) (x j)) =
        ((G.hadamard C₁).hadamard C₂).hadamard C₂ := by
      ext i j
      simp only [Matrix.of_apply, Matrix.hadamard_apply, oscillatoryRadialLevelKernel,
        oscillatoryRadialProfile, G, C₁, C₂, RadialBasis.gaussianKernel_def]
      have hc1 : Real.cos (Real.pi / 2 * (‖x i - x j‖ / rl)) =
          Real.cos (Real.pi / (2 * rl) * (x i 0 - x j 0)) := by
        rw [show Real.pi / 2 * (‖x i - x j‖ / rl) = Real.pi / (2 * rl) * ‖x i - x j‖ by ring,
          norm_fin_one_eq_abs, ← abs_of_nonneg ha₁, ← abs_mul, Real.cos_abs, abs_of_nonneg ha₁]
      have hc2 : Real.cos (Real.pi / 4 * (‖x i - x j‖ / rl)) =
          Real.cos (Real.pi / (4 * rl) * (x i 0 - x j 0)) := by
        rw [show Real.pi / 4 * (‖x i - x j‖ / rl) = Real.pi / (4 * rl) * ‖x i - x j‖ by ring,
          norm_fin_one_eq_abs, ← abs_of_nonneg ha₂, ← abs_mul, Real.cos_abs, abs_of_nonneg ha₂]
      rw [hc1, hc2]
      have hexp : -((‖x i - x j‖ / rl) ^ 2) / 32 = -(γ * ‖x i - x j‖ ^ 2) := by
        dsimp only [γ]; field_simp [hrl.ne']
      change Real.exp (-((‖x i - x j‖ / rl) ^ 2) / 32) * _ * _ ^ 2 = _
      rw [hexp]
      simp only [sq, mul_assoc, neg_mul]
    rw [hK_eq]
    have hH₁ := hG_pd.isHermitian.hadamard hC₁_psd.isHermitian
    have hH₂ := hH₁.hadamard hC₂_psd.isHermitian
    have hH₃ := hH₂.hadamard hC₂_psd.isHermitian
    have hpos : 0 < hH₃.minEigenvalue :=
      hG_pd.minEigenvalue_pos.trans_le <|
        (minEigenvalue_le_hadamard_of_diag_one hG_pd.isHermitian hC₁_psd hC₁_diag).trans <|
          (minEigenvalue_le_hadamard_of_diag_one hH₁ hC₂_psd hC₂_diag).trans
            (minEigenvalue_le_hadamard_of_diag_one hH₂ hC₂_psd hC₂_diag)
    exact hH₃.posDef_iff_minEigenvalue_pos.mpr hpos

/-- **Radial multiscale counterexample to the unshifted $\prod_{l=0}^L$ product bound**: for the
strictly positive-definite unit-diagonal multiscale radial kernel `oscillatoryRadialLevelKernel 1`
on $n = 2$ distinct points $x = (0, 1) \in \mathbb{R}^1$ with constant regularization
$\lambda = 1 > 0$, target $y = (1, -1)$, and $L = 1 > 0$, the Gram matrices satisfy
$\sigma_{0,2} = \sigma_{1,2} = 1 > 1 - \mathrm{e}^{-1/2} = \sigma_{2,2} > 0$, so the level-2 error
norm exceeds the unshifted product $\bigl(\prod_{l=0}^1 (1 - \varepsilon(l))\bigr)
\|\widehat{f}^{(0)}([\mathbf{x}_2]) - \mathbf{y}\|_2$. -/
theorem lp_thm_5_1_index_counterexample :
    let k := oscillatoryRadialLevelKernel 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[(0 : ℝ)], !₂[1]]
    let y : Fin 2 → ℝ := ![1, -1]
    let L : ℕ := 1
    let hk : ∀ l, Matrix.PosSemidef (k l) :=
      fun l ↦ (isStrictlyPosDefKernel_oscillatoryRadialLevelKernel zero_lt_one l).posSemidef
    let σ : ℕ → ℝ := fun l ↦ (posSemidef_krrKernelMatrix (hk l) x).isHermitian.minEigenvalue
    0 < L ∧ Function.Injective x ∧ (∀ l u, k l u u = 1) ∧ (∀ l, 0 < σ l) ∧
      ¬ (‖(WithLp.toLp 2 (fun i ↦ lpApprox k x y 1 (L + 1) (x i) - y i) :
            EuclideanSpace ℝ (Fin 2))‖ ≤
          (∏ l ∈ Finset.range (L + 1), lpContractionFactor 2 1 (σ l)) *
            ‖(WithLp.toLp 2 (fun i ↦ lpApprox k x y 1 0 (x i) - y i) :
              EuclideanSpace ℝ (Fin 2))‖) := by
  intro k x y L hk σ
  have hx_inj : Function.Injective x := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> simp [x] at h0 ⊢
  have hdiag : ∀ l u, k l u u = 1 := fun l u ↦ by
    simp [k, oscillatoryRadialLevelKernel, oscillatoryRadialProfile]
  have hσ_pos : ∀ l, 0 < σ l := fun l ↦ by
    have hpd : (krrKernelMatrix (k l) x).PosDef :=
      (isStrictlyPosDefKernel_oscillatoryRadialLevelKernel zero_lt_one l).posDef_of_injective hx_inj
    simpa [σ] using hpd.minEigenvalue_pos
  refine ⟨zero_lt_one, hx_inj, hdiag, hσ_pos, fun hle ↦ ?_⟩
  have hdist : ‖x 0 - x 1‖ = 1 := by
    rw [norm_fin_one_eq_abs]
    simp [x]
  have hsymm : ∀ l, k l (x 1) (x 0) = k l (x 0) (x 1) := fun l ↦
    (isStrictlyPosDefKernel_oscillatoryRadialLevelKernel zero_lt_one l).symm (x 1) (x 0)
  have hk0 : k 0 (x 0) (x 1) = 0 := by
    simp [k, oscillatoryRadialLevelKernel, oscillatoryRadialProfile, hdist, Real.cos_pi_div_two]
  have hk1 : k 1 (x 0) (x 1) = 0 := by
    have harg : (1 : ℝ) / ((2 : ℝ)⁻¹ ^ 1 * 1) = 2 := by norm_num
    rw [show k 1 (x 0) (x 1) = oscillatoryRadialProfile (‖x 0 - x 1‖ / ((2 : ℝ)⁻¹ ^ 1 * 1)) from
      rfl, hdist, harg, oscillatoryRadialProfile]
    rw [show Real.pi / 4 * 2 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    ring
  let a₂ : ℝ := Real.exp (-1 / 2)
  have ha₂_pos : 0 < a₂ := Real.exp_pos _
  have ha₂_lt1 : a₂ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hk2 : k 2 (x 0) (x 1) = a₂ := by
    have harg : (1 : ℝ) / ((2 : ℝ)⁻¹ ^ 2 * 1) = 4 := by norm_num
    rw [show k 2 (x 0) (x 1) = oscillatoryRadialProfile (‖x 0 - x 1‖ / ((2 : ℝ)⁻¹ ^ 2 * 1)) from
      rfl, hdist, harg, oscillatoryRadialProfile]
    rw [show Real.pi / 2 * 4 = 2 * Real.pi by ring, Real.cos_two_pi,
      show Real.pi / 4 * 4 = Real.pi by ring, Real.cos_pi,
      show -(4 : ℝ) ^ 2 / 32 = -1 / 2 by norm_num]
    dsimp only [a₂]; ring
  have hσ0 : σ 0 = 1 := by
    simpa [σ] using minEigenvalue_fin_two_unit_diag le_rfl
      (posSemidef_krrKernelMatrix (hk 0) x).isHermitian
      (hdiag 0 (x 0)) hk0 ((hsymm 0).trans hk0) (hdiag 0 (x 1))
  have hσ1 : σ 1 = 1 := by
    simpa [σ] using minEigenvalue_fin_two_unit_diag le_rfl
      (posSemidef_krrKernelMatrix (hk 1) x).isHermitian
      (hdiag 1 (x 0)) hk1 ((hsymm 1).trans hk1) (hdiag 1 (x 1))
  have hpd_sys : ∀ l, (krrLinearSystemMatrix (k l) x 1).PosDef := fun l ↦
    posDef_krrLinearSystemMatrix (hk l) zero_lt_two x one_pos
  have hy_smul : y = (1 : ℝ) • (![1, -1] : Fin 2 → ℝ) := by simp [y]
  have hres1 : lpResidual k x y 1 1 = (2 / 3 : ℝ) • (![1, -1] : Fin 2 → ℝ) := by
    rw [lpResidual_succ_eq_mat_mulVec, lpResidual_zero, hy_smul]
    simpa using finTwo_antisymm_step (k 0) x (by norm_num)
      (hdiag 0 (x 0)) hk0 ((hsymm 0).trans hk0) (hdiag 0 (x 1)) (hpd_sys 0) 1
  have herr0 : (fun i : Fin 2 ↦ lpApprox k x y 1 0 (x i) - y i) =
      (-2 / 3 : ℝ) • (![1, -1] : Fin 2 → ℝ) := by
    ext i
    have hi := congrFun hres1 i
    have hsub : lpApprox k x y 1 0 (x i) - y i = -lpResidual k x y 1 1 i := by
      change lpApprox k x y 1 0 (x i) - y i = -(y i - lpApprox k x y 1 0 (x i)); ring
    rw [hsub, hi]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have herr1 : (fun i : Fin 2 ↦ lpApprox k x y 1 1 (x i) - y i) =
      (-4 / 9 : ℝ) • (![1, -1] : Fin 2 → ℝ) := by
    rw [lpApprox_error_succ_eq_mat_mulVec, herr0, finTwo_antisymm_step (k 1) x (by norm_num)
      (hdiag 1 (x 0)) hk1 ((hsymm 1).trans hk1) (hdiag 1 (x 1)) (hpd_sys 1) (-2 / 3)]
    congr 1
    norm_num
  have herr2 : (fun i : Fin 2 ↦ lpApprox k x y 1 2 (x i) - y i) =
      ((-4 / 9 : ℝ) * (2 / (3 - a₂))) • (![1, -1] : Fin 2 → ℝ) := by
    rw [lpApprox_error_succ_eq_mat_mulVec, herr1]
    exact finTwo_antisymm_step (k 2) x (by linarith)
      (hdiag 2 (x 0)) hk2 ((hsymm 2).trans hk2) (hdiag 2 (x 1)) (hpd_sys 2) (-4 / 9)
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, -1] : Fin 2 → ℝ)
  have hv₀_pos : 0 < ‖v₀‖ := by
    rw [norm_pos_iff]
    intro hv0
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hv0
    simp [v₀] at h0
  have hnorm0 : ‖(WithLp.toLp 2 (fun i ↦ lpApprox k x y 1 0 (x i) - y i) :
      EuclideanSpace ℝ (Fin 2))‖ = (2 / 3 : ℝ) * ‖v₀‖ := by
    rw [herr0, show (WithLp.toLp 2 ((-2 / 3 : ℝ) • (![1, -1] : Fin 2 → ℝ)) :
        EuclideanSpace ℝ (Fin 2)) = (-2 / 3 : ℝ) • v₀ from rfl, norm_smul, Real.norm_eq_abs]
    norm_num
  have hnorm2 : ‖(WithLp.toLp 2 (fun i ↦ lpApprox k x y 1 (L + 1) (x i) - y i) :
      EuclideanSpace ℝ (Fin 2))‖ = ((4 / 9 : ℝ) * (2 / (3 - a₂))) * ‖v₀‖ := by
    change ‖(WithLp.toLp 2 (fun i ↦ lpApprox k x y 1 2 (x i) - y i) :
      EuclideanSpace ℝ (Fin 2))‖ = _
    rw [herr2, show (WithLp.toLp 2 (((-4 / 9 : ℝ) * (2 / (3 - a₂))) • (![1, -1] : Fin 2 → ℝ)) :
        EuclideanSpace ℝ (Fin 2)) = ((-4 / 9 : ℝ) * (2 / (3 - a₂))) • v₀ from rfl,
      norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (show 0 ≤ (2 : ℝ) / (3 - a₂) from div_nonneg zero_le_two (by linarith))]
    norm_num
  have hprod : (∏ l ∈ Finset.range (L + 1), lpContractionFactor 2 1 (σ l)) = 4 / 9 := by
    simp only [L, Finset.prod_range_succ, Finset.prod_range_zero, hσ0, hσ1, lpContractionFactor_def]
    norm_num
  rw [hnorm2, hprod, hnorm0] at hle
  have hscalar : (4 / 9 : ℝ) * (2 / (3 - a₂)) ≤ (4 / 9) * (2 / 3) := by
    nlinarith [hv₀_pos]
  have h3a₂_pos : 0 < (3 : ℝ) - a₂ := by linarith
  have h2div : (2 : ℝ) / 3 < 2 / (3 - a₂) :=
    div_lt_div_of_pos_left zero_lt_two h3a₂_pos (by linarith)
  linarith

end ResidualRecurrence

end Papers.arxiv_2108_10411
