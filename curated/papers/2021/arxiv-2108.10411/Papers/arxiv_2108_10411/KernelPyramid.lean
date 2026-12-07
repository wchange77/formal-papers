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

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Multi-Scale Gaussian Kernels, Kernel Ridge Regression, FALKON, and the Laplacian Pyramid

This module formalizes the kernel-method, Nyström/FALKON subspace regression, streaming rank-$t$
update, recursive Laplacian pyramid, and streaming convergence-criterion foundations of
Oslandsbotn, Kereta, Naumova, Freund, and Cloninger (`arXiv:2108.10411v1`) under standard Lean
axioms:

1. **Multi-scale dyadic Gaussian level kernels**: `gaussianLevelKernel` at base scale $r_0$ and
   resolution level $l \in \mathbb{N}$ with bandwidth $r_l = 2^{-l} r_0$, exponential
   representation, symmetry, unit diagonal, $[0, 1]$ range bounds, strict positive definiteness
   on $\mathbb{R}^D$, positive semidefiniteness, and strict positive definiteness of finite Gram
   matrices at injective sample designs.
2. **Kernel ridge regression (KRR) linear system and RKHS variational equivalence**: Gram matrix
   `krrKernelMatrix`, regularized linear system matrix `krrLinearSystemMatrix`, coefficient vector
   `krrCoeffs`, and predictor `krrEval`, together with strict positive definiteness of the
   regularized system, unique solvability, and equivalence (`krrEstimator_kolmogorov_eq_krrEval`)
   with the global minimizer of `RKHS.krrObjective` in the canonical Kolmogorov reproducing kernel
   Hilbert space `hk.KolmogorovSpace`.
3. **FALKON Nyström subspace regression, preconditioning, and streaming updates**: cross-kernel
   matrix `crossKernelMatrix`, Nyström normal-equation matrix `falkonSystemMatrix`, right-hand side
   `falkonRhs`, preconditioner target `falkonPrecondTarget`, coefficient and evaluation maps
   `falkonCoeffs` / `falkonEval`, positive semidefiniteness and strict positive definiteness,
   equivalence (`falkon_normal_eq_iff_isMinOn`) between the FALKON linear system and global
   minimization of `RKHS.krrObjective` over the Nyström feature span, invertible congruence
   preconditioning (`falkon_precond_iff`), and exact rank-$t$ streaming updates under `Fin.append`.
4. **Recursive Laplacian pyramid estimators (KRR-LP and FALKON-LP)**: residual sequences
   `lpResidual` / `falkonLpResidual`, per-level correction terms `lpCorrection` /
   `falkonLpCorrection`, multi-level approximations `lpApprox` / `falkonLpApprox`, telescoping
   partial-sum identities, residual recurrence relations, and the matrix residual-contraction
   identity.
5. **Streaming sufficient-training-points criterion and non-vacuity witness**:
   `IsSufficientTrainingPoints` combining the sample-cap threshold $n \ge \delta_3$ with the
   matrix $L^\infty$ operator-norm and Euclidean $L^2$ vector-norm stabilization bounds,
   sufficient conditions for sample-count and single-sample rank-1 streaming updates under bounded
   kernels, and a concrete non-vacuity witness on $\mathbb{R}^2$ with $r_0 = 2$ at levels
   $l = 0, 1$.

## Main declarations

* `gaussianLevelKernel`, `gaussianLevelKernel_def`, `gaussianLevelKernel_eq_exp`,
  `gaussianLevelKernel_symm`, `gaussianLevelKernel_self`, `gaussianLevelKernel_pos`,
  `gaussianLevelKernel_le_one`, `abs_gaussianLevelKernel_le_one`,
  `isStrictlyPosDefKernel_gaussianLevelKernel`, `posSemidef_gaussianLevelKernel`,
  `posDef_gaussianLevelKernel_matrix`.
* `krrKernelMatrix`, `krrLinearSystemMatrix`, `krrCoeffs`, `krrEval`,
  `posDef_krrLinearSystemMatrix`, `krrLinearSystemMatrix_mulVec_krrCoeffs`,
  `krrLinearSystemMatrix_mulVec_eq_iff`, `krrEstimator_kolmogorov_eq_krrEval`.
* `crossKernelMatrix`, `falkonSystemMatrix`, `falkonRhs`, `falkonPrecondTarget`,
  `falkonCoeffs`, `falkonEval`, `nystromFeature`, `posSemidef_falkonSystemMatrix`,
  `posDef_falkonSystemMatrix`, `posSemidef_falkonPrecondTarget`, `posDef_falkonPrecondTarget`,
  `falkon_normal_eq_iff_isMinOn`, `falkon_precond_iff`,
  `crossKernelMatrix_transpose_mul_append_apply`, `falkonRhs_append_apply`.
* `lpApprox`, `lpResidual`, `lpCorrection`, `lpApprox_zero`, `lpApprox_succ`, `lpApprox_eq_sum`,
  `lpResidual_zero`, `lpResidual_succ_eq_sub`, `lpResidual_succ_eq_mat_mulVec`,
  `falkonLpApprox`, `falkonLpResidual`, `falkonLpCorrection`, `falkonLpApprox_zero`,
  `falkonLpApprox_succ`, `falkonLpApprox_eq_sum`, `falkonLpResidual_zero`,
  `falkonLpResidual_succ_eq_sub`.
* `IsSufficientTrainingPoints`, `isSufficientTrainingPoints_of_ge`,
  `streaming_step_matrix_norm_le`, `streaming_step_rhs_norm_le`,
  `isSufficientTrainingPoints_of_streaming_step`, `kernelPyramid_finTwo_witness`.

## Source correspondence

`manuscript.tex` and `Appendix.tex` (`arXiv:2108.10411v1`):
* Section 2, `Remark 2.1` (`manuscript.tex:234-240`) & Section 3 (`manuscript.tex:255`):
  `gaussianLevelKernel` and its positivity/regularity properties.
* Section 2 (`manuscript.tex:141-149`) & `Appendix B.2` (`Appendix.tex:122-137`):
  `krrKernelMatrix`, `krrLinearSystemMatrix`, `krrCoeffs`, `krrEval`,
  `posDef_krrLinearSystemMatrix`, `krrLinearSystemMatrix_mulVec_krrCoeffs`,
  `krrEstimator_kolmogorov_eq_krrEval`.
* Section 2, `Eq. (2.2)`–`(2.5)` (`manuscript.tex:154-184`): `crossKernelMatrix`,
  `falkonSystemMatrix`, `falkonRhs`, `falkonPrecondTarget`, `falkon_normal_eq_iff_isMinOn`,
  `falkon_precond_iff`, `crossKernelMatrix_transpose_mul_append_apply`, `falkonRhs_append_apply`.
* Section 2.2, `Eq. (2.6)`–`(2.9)` (`manuscript.tex:206-232`) & `Appendix C`
  (`Appendix.tex:166-188`): `lpApprox`, `lpResidual`, `lpCorrection`, `falkonLpApprox`,
  `falkonLpResidual`, `falkonLpCorrection`, and recursive identities.
* Section 4.2, `Definition 4.1` (`manuscript.tex:431-436`): `IsSufficientTrainingPoints`,
  `isSufficientTrainingPoints_of_ge`, `isSufficientTrainingPoints_of_streaming_step`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Operator NNReal

namespace Papers.arxiv_2108_10411

/-! ### 1. Gaussian Multi-Scale Level Kernels -/

section GaussianLevelKernels

/-- Dyadic multi-scale Gaussian kernel at base radius $r_0$ and resolution level $l \in \mathbb{N}$:
$$k^{(l)}(x, y) = \exp\!\left(-\frac{\|x - y\|^2}{2 (2^{-l} r_0)^2}\right).$$ -/
noncomputable def gaussianLevelKernel {D : ℕ} (r₀ : ℝ) (l : ℕ)
    (x y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  RadialBasis.gaussianKernel (2 * ((2 : ℝ)⁻¹ ^ l * r₀) ^ 2)⁻¹ x y

/-- Definitional unfolding of `gaussianLevelKernel`. -/
theorem gaussianLevelKernel_def {D : ℕ} (r₀ : ℝ) (l : ℕ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    gaussianLevelKernel r₀ l x y =
      RadialBasis.gaussianKernel (2 * ((2 : ℝ)⁻¹ ^ l * r₀) ^ 2)⁻¹ x y := rfl

/-- Explicit exponential representation of `gaussianLevelKernel` for $r_0 > 0$. -/
theorem gaussianLevelKernel_eq_exp {D : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀) (l : ℕ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    gaussianLevelKernel r₀ l x y =
      Real.exp (-‖x - y‖ ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ l * r₀) ^ 2)) := by
  have hden : 2 * ((2 : ℝ)⁻¹ ^ l * r₀) ^ 2 ≠ 0 := by positivity
  rw [gaussianLevelKernel_def, RadialBasis.gaussianKernel_def]
  congr 1
  field_simp [hden]

/-- Symmetry of `gaussianLevelKernel` in its spatial arguments. -/
theorem gaussianLevelKernel_symm {D : ℕ} (r₀ : ℝ) (l : ℕ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    gaussianLevelKernel r₀ l x y = gaussianLevelKernel r₀ l y x :=
  RadialBasis.gaussianKernel_symm _ x y

/-- Diagonal unit evaluation $k^{(l)}(x, x) = 1$ of `gaussianLevelKernel`. -/
@[simp, grind =]
theorem gaussianLevelKernel_self {D : ℕ} (r₀ : ℝ) (l : ℕ)
    (x : EuclideanSpace ℝ (Fin D)) :
    gaussianLevelKernel r₀ l x x = 1 :=
  RadialBasis.gaussianKernel_self _ x

/-- Strict positivity $0 < k^{(l)}(x, y)$ of `gaussianLevelKernel`. -/
theorem gaussianLevelKernel_pos {D : ℕ} (r₀ : ℝ) (l : ℕ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    0 < gaussianLevelKernel r₀ l x y :=
  Real.exp_pos _

/-- Upper bound $k^{(l)}(x, y) \le 1$ for `gaussianLevelKernel`. -/
theorem gaussianLevelKernel_le_one {D : ℕ} (r₀ : ℝ) (l : ℕ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    gaussianLevelKernel r₀ l x y ≤ 1 := by
  rw [gaussianLevelKernel_def, RadialBasis.gaussianKernel_def]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))

/-- Uniform magnitude bound $|k^{(l)}(x, y)| \le 1$ for `gaussianLevelKernel`. -/
theorem abs_gaussianLevelKernel_le_one {D : ℕ} (r₀ : ℝ) (l : ℕ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    |gaussianLevelKernel r₀ l x y| ≤ 1 := by
  rw [abs_of_pos (gaussianLevelKernel_pos r₀ l x y)]
  exact gaussianLevelKernel_le_one r₀ l x y

/-- Strict positive definiteness of `gaussianLevelKernel r₀ l` on $\mathbb{R}^D$ for $r_0 > 0$. -/
theorem isStrictlyPosDefKernel_gaussianLevelKernel {D : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀) (l : ℕ) :
    Matrix.IsStrictlyPosDefKernel (gaussianLevelKernel (D := D) r₀ l) :=
  RadialBasis.isStrictlyPosDefKernel_gaussianKernel (by positivity)

/-- Positive semidefiniteness of `gaussianLevelKernel r₀ l` on $\mathbb{R}^D$ for $r_0 > 0$. -/
theorem posSemidef_gaussianLevelKernel {D : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀) (l : ℕ) :
    Matrix.PosSemidef (gaussianLevelKernel (D := D) r₀ l) :=
  (isStrictlyPosDefKernel_gaussianLevelKernel hr₀ l).posSemidef

/-- Strict positive definiteness of the finite Gram matrix of `gaussianLevelKernel r₀ l` at any
injective node family $x : \iota \to \mathbb{R}^D$ for $r_0 > 0$. -/
theorem posDef_gaussianLevelKernel_matrix {D : ℕ} {ι : Type*} {r₀ : ℝ} (hr₀ : 0 < r₀) (l : ℕ)
    {x : ι → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x) :
    (Matrix.of fun i j ↦ gaussianLevelKernel r₀ l (x i) (x j)).PosDef :=
  (isStrictlyPosDefKernel_gaussianLevelKernel hr₀ l).posDef_of_injective hx

end GaussianLevelKernels

/-! ### 2. Kernel Ridge Regression Linear System and RKHS Variational Equivalence -/

section KernelRidgeRegression

/-- Sample Gram matrix $\mathbf{K}_{nn} = [k(x_i, x_j)]_{i,j \in \mathrm{Fin}\,n}$. -/
def krrKernelMatrix {X : Type*} {n : ℕ} (k : X → X → ℝ) (x : Fin n → X) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ k (x i) (x j)

/-- Definitional unfolding of `krrKernelMatrix`. -/
theorem krrKernelMatrix_def {X : Type*} {n : ℕ} (k : X → X → ℝ) (x : Fin n → X) :
    krrKernelMatrix k x = Matrix.of fun i j ↦ k (x i) (x j) := rfl

/-- Entrywise evaluation of `krrKernelMatrix`. -/
@[simp, grind =]
theorem krrKernelMatrix_apply {X : Type*} {n : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (i j : Fin n) :
    krrKernelMatrix k x i j = k (x i) (x j) := rfl

/-- Positive semidefiniteness of `krrKernelMatrix k x` for any positive-semidefinite kernel $k$. -/
theorem posSemidef_krrKernelMatrix {X : Type*} {n : ℕ} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (x : Fin n → X) :
    (krrKernelMatrix k x).PosSemidef :=
  hk.submatrix x

/-- Strict positive definiteness of `krrKernelMatrix (gaussianLevelKernel r₀ l) x` for $r_0 > 0$
and injective sample points $x$. -/
theorem posDef_krrKernelMatrix_gaussianLevelKernel {D n : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀) (l : ℕ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x) :
    (krrKernelMatrix (gaussianLevelKernel r₀ l) x).PosDef :=
  posDef_gaussianLevelKernel_matrix hr₀ l hx

/-- Regularized KRR system matrix $\mathbf{K}_{nn} + \lambda n \mathbf{I}_n$. -/
def krrLinearSystemMatrix {X : Type*} {n : ℕ} (k : X → X → ℝ) (x : Fin n → X) (lam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  krrKernelMatrix k x + (lam * (n : ℝ)) • 1

/-- Definitional unfolding of `krrLinearSystemMatrix`. -/
theorem krrLinearSystemMatrix_def {X : Type*} {n : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (lam : ℝ) :
    krrLinearSystemMatrix k x lam = krrKernelMatrix k x + (lam * (n : ℝ)) • 1 := rfl

/-- KRR representer coefficient vector
$\boldsymbol{\alpha} = (\mathbf{K}_{nn} + \lambda n \mathbf{I}_n)^{-1} \mathbf{y}$. -/
noncomputable def krrCoeffs {X : Type*} {n : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (lam : ℝ) : Fin n → ℝ :=
  (krrLinearSystemMatrix k x lam)⁻¹ *ᵥ y

/-- Definitional unfolding of `krrCoeffs`. -/
theorem krrCoeffs_def {X : Type*} {n : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (lam : ℝ) :
    krrCoeffs k x y lam = (krrLinearSystemMatrix k x lam)⁻¹ *ᵥ y := rfl

/-- Pointwise evaluation $f(\mathbf{z}) = \sum_{i=1}^n \alpha_i k(\mathbf{z}, \mathbf{x}_i)$ of the
KRR estimator. -/
noncomputable def krrEval {X : Type*} {n : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (lam : ℝ) (z : X) : ℝ :=
  ∑ i : Fin n, krrCoeffs k x y lam i * k z (x i)

/-- Definitional unfolding of `krrEval`. -/
theorem krrEval_def {X : Type*} {n : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (lam : ℝ) (z : X) :
    krrEval k x y lam z = ∑ i : Fin n, krrCoeffs k x y lam i * k z (x i) := rfl

/-- Strict positive definiteness of $\mathbf{K}_{nn} + \lambda n \mathbf{I}_n$ when $k$ is positive
semidefinite, $n > 0$, and $\lambda > 0$. -/
theorem posDef_krrLinearSystemMatrix {X : Type*} {n : ℕ} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (hn : 0 < n) (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    (krrLinearSystemMatrix k x lam).PosDef :=
  Matrix.posDef_add_smul_one_of_posSemidef (posSemidef_krrKernelMatrix hk x)
    (mul_pos hlam (Nat.cast_pos.mpr hn))

/-- Linear-system satisfaction $(\mathbf{K}_{nn} + \lambda n \mathbf{I}_n)\boldsymbol{\alpha} =
\mathbf{y}$ for `krrCoeffs` when $k$ is positive semidefinite, $n > 0$, and $\lambda > 0$. -/
theorem krrLinearSystemMatrix_mulVec_krrCoeffs {X : Type*} {n : ℕ} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (hn : 0 < n) (x : Fin n → X) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    krrLinearSystemMatrix k x lam *ᵥ krrCoeffs k x y lam = y := by
  have hpd := posDef_krrLinearSystemMatrix hk hn x hlam
  rw [krrCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit),
    Matrix.one_mulVec]

/-- Unique solvability characterization
$(\mathbf{K}_{nn} + \lambda n \mathbf{I}_n)\mathbf{c} = \mathbf{y} \iff
\mathbf{c} = \mathrm{krrCoeffs}\ k\ x\ y\ \lambda$. -/
theorem krrLinearSystemMatrix_mulVec_eq_iff {X : Type*} {n : ℕ} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (hn : 0 < n) (x : Fin n → X) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (c : Fin n → ℝ) :
    krrLinearSystemMatrix k x lam *ᵥ c = y ↔ c = krrCoeffs k x y lam := by
  have hpd := posDef_krrLinearSystemMatrix hk hn x hlam
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc ▸ krrLinearSystemMatrix_mulVec_krrCoeffs hk hn x y hlam⟩
  rw [krrCoeffs_def, ← hc, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit),
    Matrix.one_mulVec]

/-- **Variational RKHS minimizer equivalence for KRR**: for any positive-semidefinite kernel $k$,
$n > 0$, and $\lambda > 0$, in the canonical Kolmogorov RKHS $H = \mathrm{KolmogorovSpace}(k)$ the
unique global minimizer $\widehat{f} = \mathrm{RKHS.krrEstimator}\ H\ x\ y\ \lambda$ of
`RKHS.krrObjective H x y lam` admits the representer expansion
$\widehat{f} = \sum_{j=1}^n \alpha_j \Phi(x_j)$ with $\boldsymbol{\alpha} = \mathrm{krrCoeffs}$,
and evaluates pointwise to $\widehat{f}(z) = \mathrm{krrEval}\ k\ x\ y\ \lambda\ z$ for all
$z \in X$. -/
theorem krrEstimator_kolmogorov_eq_krrEval {X : Type*} {n : ℕ} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (hn : 0 < n) (x : Fin n → X) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    let : RKHS ℝ hk.KolmogorovSpace X ℝ := hk.rkhs
    let fHat : hk.KolmogorovSpace := RKHS.krrEstimator hk.KolmogorovSpace x y hlam
    IsMinOn (RKHS.krrObjective hk.KolmogorovSpace x y lam) Set.univ fHat ∧
      (∀ g : hk.KolmogorovSpace,
        IsMinOn (RKHS.krrObjective hk.KolmogorovSpace x y lam) Set.univ g → g = fHat) ∧
      fHat = ∑ j : Fin n, krrCoeffs k x y lam j • hk.kolmogorovFeature (x j) ∧
      ∀ z : X, fHat z = krrEval k x y lam z := by
  intro _ fHat
  let H := hk.KolmogorovSpace
  let α : Fin n → ℝ := krrCoeffs k x y lam
  let g : H := ∑ j : Fin n, α j • hk.kolmogorovFeature (x j)
  have hg_eval (z : X) : g z = ∑ j : Fin n, α j * k z (x j) := by
    rw [hk.rkhs_apply]
    simp only [g, inner_sum, real_inner_smul_right, hk.inner_kolmogorovFeature]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hker_apply (c : ℝ) (z : X) :
      RKHS.kerFun H z c = c • hk.kolmogorovFeature z := by
    calc RKHS.kerFun H z c = RKHS.kerFun H z (c • (1 : ℝ)) := by simp
      _ = c • RKHS.kerFun H z 1 := map_smul _ _ _
      _ = c • hk.kolmogorovFeature z := by rw [hk.rkhs_kerFun_one]
  have hnorm_eq : RKHS.empiricalCovOp H x g + lam • g = RKHS.empiricalRHS H x y := by
    rw [RKHS.empiricalCovOp_apply, RKHS.empiricalRHS_def]
    have hcov_sum :
        (∑ i : Fin n, RKHS.kerFun H (x i) (g (x i))) =
          ∑ i : Fin n, g (x i) • hk.kolmogorovFeature (x i) :=
      Finset.sum_congr rfl fun i _ ↦ hker_apply (g (x i)) (x i)
    have hrhs_sum :
        (∑ i : Fin n, RKHS.kerFun H (x i) (y i)) =
          ∑ i : Fin n, y i • hk.kolmogorovFeature (x i) :=
      Finset.sum_congr rfl fun i _ ↦ hker_apply (y i) (x i)
    have hlam_g :
        lam • g =
          (n : ℝ)⁻¹ • ∑ i : Fin n, ((lam * (n : ℝ)) * α i) • hk.kolmogorovFeature (x i) := by
      simp only [g, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      field_simp [hn_ne]
    rw [hcov_sum, hrhs_sum, hlam_g, ← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul]
    congr 1
    have hsys := congrFun (krrLinearSystemMatrix_mulVec_krrCoeffs hk hn x y hlam) i
    rw [krrLinearSystemMatrix_def, Matrix.mulVec, dotProduct] at hsys
    simp only [Matrix.add_apply, krrKernelMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, add_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib] at hsys
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsys
    rw [hg_eval (x i)]
    calc (∑ j : Fin n, α j * k (x i) (x j)) + lam * (n : ℝ) * α i
        = (∑ j : Fin n, k (x i) (x j) * α j) + lam * (n : ℝ) * α i := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = y i := hsys
  have hf_eq : fHat = g := (RKHS.eq_krrEstimator_of_normal_eq H x y hlam hnorm_eq).symm
  refine ⟨?_, ?_, hf_eq, ?_⟩
  · exact fun g' _ ↦ (RKHS.isLeast_krrObjective H x y hlam).2 ⟨g', rfl⟩
  · exact fun g' hg' ↦ RKHS.eq_krrEstimator_of_isMinOn H x y hlam hg'
  · intro z
    rw [hf_eq, hg_eval z, krrEval_def]

end KernelRidgeRegression

/-! ### 3. FALKON Nyström Subspace Regression, Preconditioning, and Streaming Updates -/

section FalkonNystrom

/-- Column-subsampled cross-kernel matrix
$\mathbf{K}_{nm} = [k(x_i, \tilde{x}_j)]_{i \in \mathrm{Fin}\,n,\, j \in \mathrm{Fin}\,m}$. -/
def crossKernelMatrix {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (xTilde : Fin m → X) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ k (x i) (xTilde j)

/-- Definitional unfolding of `crossKernelMatrix`. -/
theorem crossKernelMatrix_def {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (xTilde : Fin m → X) :
    crossKernelMatrix k x xTilde = Matrix.of fun i j ↦ k (x i) (xTilde j) := rfl

/-- Entrywise evaluation of `crossKernelMatrix`. -/
@[simp, grind =]
theorem crossKernelMatrix_apply {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (xTilde : Fin m → X) (i : Fin n) (j : Fin m) :
    crossKernelMatrix k x xTilde i j = k (x i) (xTilde j) := rfl

/-- FALKON Nyström linear-system matrix
$\mathbf{H} = \mathbf{K}_{nm}^\top \mathbf{K}_{nm} + \lambda n \mathbf{K}_{mm}$. -/
def falkonSystemMatrix {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (xTilde : Fin m → X) (lam : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (crossKernelMatrix k x xTilde)ᵀ * crossKernelMatrix k x xTilde +
    (lam * (n : ℝ)) • krrKernelMatrix k xTilde

/-- Definitional unfolding of `falkonSystemMatrix`. -/
theorem falkonSystemMatrix_def {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (xTilde : Fin m → X) (lam : ℝ) :
    falkonSystemMatrix k x xTilde lam =
      (crossKernelMatrix k x xTilde)ᵀ * crossKernelMatrix k x xTilde +
        (lam * (n : ℝ)) • krrKernelMatrix k xTilde := rfl

/-- FALKON right-hand side vector $\mathbf{z} = \mathbf{K}_{nm}^\top \mathbf{y}$. -/
def falkonRhs {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X) (xTilde : Fin m → X)
    (y : Fin n → ℝ) : Fin m → ℝ :=
  (crossKernelMatrix k x xTilde)ᵀ *ᵥ y

/-- Definitional unfolding of `falkonRhs`. -/
theorem falkonRhs_def {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X) (xTilde : Fin m → X)
    (y : Fin n → ℝ) :
    falkonRhs k x xTilde y = (crossKernelMatrix k x xTilde)ᵀ *ᵥ y := rfl

/-- Entrywise evaluation of `falkonRhs`. -/
@[simp, grind =]
theorem falkonRhs_apply {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X) (xTilde : Fin m → X)
    (y : Fin n → ℝ) (i : Fin m) :
    falkonRhs k x xTilde y i = ∑ q : Fin n, k (x q) (xTilde i) * y q := rfl

/-- FALKON preconditioner target matrix
$\frac{n}{m} \mathbf{K}_{mm}^2 + \lambda n \mathbf{K}_{mm}$ approximating
$\mathbf{K}_{nm}^\top \mathbf{K}_{nm} + \lambda n \mathbf{K}_{mm}$. -/
noncomputable def falkonPrecondTarget {X : Type*} {n m : ℕ} (k : X → X → ℝ) (xTilde : Fin m → X)
    (lam : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ((n : ℝ) / (m : ℝ)) • (krrKernelMatrix k xTilde * krrKernelMatrix k xTilde) +
    (lam * (n : ℝ)) • krrKernelMatrix k xTilde

/-- Definitional unfolding of `falkonPrecondTarget`. -/
theorem falkonPrecondTarget_def {X : Type*} {n m : ℕ} (k : X → X → ℝ) (xTilde : Fin m → X)
    (lam : ℝ) :
    falkonPrecondTarget (n := n) k xTilde lam =
      ((n : ℝ) / (m : ℝ)) • (krrKernelMatrix k xTilde * krrKernelMatrix k xTilde) +
        (lam * (n : ℝ)) • krrKernelMatrix k xTilde := rfl

/-- FALKON Nyström coefficient vector
$\widetilde{\boldsymbol{\alpha}} = \mathbf{H}^{-1} \mathbf{z}$. -/
noncomputable def falkonCoeffs {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (xTilde : Fin m → X) (y : Fin n → ℝ) (lam : ℝ) : Fin m → ℝ :=
  (falkonSystemMatrix k x xTilde lam)⁻¹ *ᵥ falkonRhs k x xTilde y

/-- Definitional unfolding of `falkonCoeffs`. -/
theorem falkonCoeffs_def {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (xTilde : Fin m → X) (y : Fin n → ℝ) (lam : ℝ) :
    falkonCoeffs k x xTilde y lam =
      (falkonSystemMatrix k x xTilde lam)⁻¹ *ᵥ falkonRhs k x xTilde y := rfl

/-- Pointwise evaluation
$\widehat{f}_{n,m,\lambda}(z) = \sum_{j=1}^m \widetilde{\alpha}_j k(z, \tilde{x}_j)$ of the
FALKON estimator. -/
noncomputable def falkonEval {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (xTilde : Fin m → X) (y : Fin n → ℝ) (lam : ℝ) (z : X) : ℝ :=
  ∑ j : Fin m, falkonCoeffs k x xTilde y lam j * k z (xTilde j)

/-- Definitional unfolding of `falkonEval`. -/
theorem falkonEval_def {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (xTilde : Fin m → X) (y : Fin n → ℝ) (lam : ℝ) (z : X) :
    falkonEval k x xTilde y lam z =
      ∑ j : Fin m, falkonCoeffs k x xTilde y lam j * k z (xTilde j) := rfl

/-- Element in the Nyström span $\widetilde{\mathcal{H}}_m = \mathrm{span}\{\Phi(\tilde{x}_j)\}$
of `hk.KolmogorovSpace` parameterized by $\boldsymbol{\alpha} \in \mathbb{R}^m$. -/
noncomputable def nystromFeature {X : Type*} {m : ℕ} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (xTilde : Fin m → X) (α : Fin m → ℝ) : hk.KolmogorovSpace :=
  ∑ j : Fin m, α j • hk.kolmogorovFeature (xTilde j)

/-- Definitional unfolding of `nystromFeature`. -/
theorem nystromFeature_def {X : Type*} {m : ℕ} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (xTilde : Fin m → X) (α : Fin m → ℝ) :
    nystromFeature hk xTilde α = ∑ j : Fin m, α j • hk.kolmogorovFeature (xTilde j) := rfl

/-- Pointwise evaluation of `nystromFeature hk xTilde α` in the Kolmogorov RKHS. -/
theorem nystromFeature_apply {X : Type*} {m : ℕ} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (xTilde : Fin m → X) (α : Fin m → ℝ) (z : X) :
    let : RKHS ℝ hk.KolmogorovSpace X ℝ := hk.rkhs
    nystromFeature hk xTilde α z = ∑ j : Fin m, α j * k z (xTilde j) := by
  intro _
  rw [hk.rkhs_apply]
  simp only [nystromFeature_def, inner_sum, real_inner_smul_right, hk.inner_kolmogorovFeature]

private lemma posSemidef_transpose_mul_self {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    (Aᵀ * A).PosSemidef := by
  have h : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- Positive semidefiniteness of `falkonSystemMatrix k x xTilde lam` when $k$ is positive
semidefinite and $0 \le \lambda n$. -/
theorem posSemidef_falkonSystemMatrix {X : Type*} {n m : ℕ} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (x : Fin n → X) (xTilde : Fin m → X) {lam : ℝ}
    (hlamn : 0 ≤ lam * (n : ℝ)) :
    (falkonSystemMatrix k x xTilde lam).PosSemidef :=
  (posSemidef_transpose_mul_self (crossKernelMatrix k x xTilde)).add
    ((posSemidef_krrKernelMatrix hk xTilde).smul hlamn)

/-- Strict positive definiteness of `falkonSystemMatrix k x xTilde lam` when the landmark Gram
matrix $\mathbf{K}_{mm}$ is positive definite and $0 < \lambda n$. -/
theorem posDef_falkonSystemMatrix {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (xTilde : Fin m → X) (lam : ℝ) (hKmm : (krrKernelMatrix k xTilde).PosDef)
    (hlamn : 0 < lam * (n : ℝ)) :
    (falkonSystemMatrix k x xTilde lam).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_transpose_mul_self (crossKernelMatrix k x xTilde))
    (hKmm.smul hlamn)

/-- Positive semidefiniteness of `falkonPrecondTarget k xTilde lam` when $k$ is positive
semidefinite and $0 \le \lambda n$. -/
theorem posSemidef_falkonPrecondTarget {X : Type*} {n m : ℕ} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (xTilde : Fin m → X) {lam : ℝ} (hlamn : 0 ≤ lam * (n : ℝ)) :
    (falkonPrecondTarget (n := n) k xTilde lam).PosSemidef := by
  have hKmm := posSemidef_krrKernelMatrix hk xTilde
  have hsymm : (krrKernelMatrix k xTilde)ᵀ = krrKernelMatrix k xTilde :=
    (Matrix.isHermitian_iff_isSymm.mp hKmm.isHermitian).eq
  have hsq : (krrKernelMatrix k xTilde * krrKernelMatrix k xTilde).PosSemidef := by
    have h := posSemidef_transpose_mul_self (krrKernelMatrix k xTilde)
    rwa [hsymm] at h
  exact (hsq.smul (by positivity)).add (hKmm.smul hlamn)

/-- Strict positive definiteness of `falkonPrecondTarget k xTilde lam` when $\mathbf{K}_{mm}$ is
positive definite and $0 < \lambda n$. -/
theorem posDef_falkonPrecondTarget {X : Type*} {n m : ℕ} (k : X → X → ℝ) (xTilde : Fin m → X)
    (lam : ℝ) (hKmm : (krrKernelMatrix k xTilde).PosDef) (hlamn : 0 < lam * (n : ℝ)) :
    (falkonPrecondTarget (n := n) k xTilde lam).PosDef := by
  have hsymm : (krrKernelMatrix k xTilde)ᵀ = krrKernelMatrix k xTilde :=
    (Matrix.isHermitian_iff_isSymm.mp hKmm.isHermitian).eq
  have hsq : (krrKernelMatrix k xTilde * krrKernelMatrix k xTilde).PosSemidef := by
    have h := posSemidef_transpose_mul_self (krrKernelMatrix k xTilde)
    rwa [hsymm] at h
  exact Matrix.PosDef.posSemidef_add (hsq.smul (by positivity)) (hKmm.smul hlamn)

/-- Linear-system satisfaction $\mathbf{H} \widetilde{\boldsymbol{\alpha}} = \mathbf{z}$ for
`falkonCoeffs` when $\mathbf{K}_{mm}$ is positive definite and $0 < \lambda n$. -/
theorem falkonSystemMatrix_mulVec_falkonCoeffs {X : Type*} {n m : ℕ} (k : X → X → ℝ)
    (x : Fin n → X) (xTilde : Fin m → X) (y : Fin n → ℝ) (lam : ℝ)
    (hKmm : (krrKernelMatrix k xTilde).PosDef) (hlamn : 0 < lam * (n : ℝ)) :
    falkonSystemMatrix k x xTilde lam *ᵥ falkonCoeffs k x xTilde y lam =
      falkonRhs k x xTilde y := by
  have hpd := posDef_falkonSystemMatrix k x xTilde lam hKmm hlamn
  rw [falkonCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit),
    Matrix.one_mulVec]

/-- **Nyström subspace variational equivalence**: for any positive-semidefinite kernel $k$,
$n > 0$, and $\lambda > 0$, a coefficient vector $\boldsymbol{\alpha} \in \mathbb{R}^m$ solves the
FALKON normal equations
$(\mathbf{K}_{nm}^\top \mathbf{K}_{nm} + \lambda n \mathbf{K}_{mm})\boldsymbol{\alpha} =
\mathbf{K}_{nm}^\top \mathbf{y}$
if and only if `nystromFeature hk xTilde α` minimizes
`RKHS.krrObjective hk.KolmogorovSpace x y lam` over the entire Nyström span
$\widetilde{\mathcal{H}}_m$. -/
theorem falkon_normal_eq_iff_isMinOn {X : Type*} {n m : ℕ} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (hn : 0 < n) (x : Fin n → X) (xTilde : Fin m → X) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (α : Fin m → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace X ℝ := hk.rkhs
    falkonSystemMatrix k x xTilde lam *ᵥ α = falkonRhs k x xTilde y ↔
      IsMinOn (fun β : Fin m → ℝ ↦
        RKHS.krrObjective hk.KolmogorovSpace x y lam (nystromFeature hk xTilde β))
        Set.univ α := by
  intro _
  let H := hk.KolmogorovSpace
  let J : (Fin m → ℝ) → ℝ := fun β ↦ RKHS.krrObjective H x y lam (nystromFeature hk xTilde β)
  let r : Fin m → ℝ := falkonSystemMatrix k x xTilde lam *ᵥ α - falkonRhs k x xTilde y
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsymm : ∀ a b : X, k a b = k b a := fun a b ↦ by
    simpa using (hk.isHermitian.apply b a)
  have hfeat_add : ∀ u v : Fin m → ℝ,
      nystromFeature hk xTilde (u + v) =
        nystromFeature hk xTilde u + nystromFeature hk xTilde v := by
    intro u v
    simp only [nystromFeature_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hfeat_smul : ∀ (c : ℝ) (u : Fin m → ℝ),
      nystromFeature hk xTilde (c • u) = c • nystromFeature hk xTilde u := by
    intro c u
    simp only [nystromFeature_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  have hlin_id : ∀ δ : Fin m → ℝ,
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (nystromFeature hk xTilde α (x i) - y i) * nystromFeature hk xTilde δ (x i) +
        lam * ⟪nystromFeature hk xTilde α, nystromFeature hk xTilde δ⟫_ℝ =
        (n : ℝ)⁻¹ * (δ ⬝ᵥ r) := by
    intro δ
    have hsum1 :
        ∑ i : Fin n, (nystromFeature hk xTilde α (x i) - y i) * nystromFeature hk xTilde δ (x i) =
          δ ⬝ᵥ (((crossKernelMatrix k x xTilde)ᵀ * crossKernelMatrix k x xTilde) *ᵥ α -
            falkonRhs k x xTilde y) := by
      simp only [nystromFeature_apply, dotProduct, Pi.sub_apply, Matrix.mulVec,
        Matrix.mul_apply, Matrix.transpose_apply, crossKernelMatrix_apply, falkonRhs_apply]
      calc ∑ i : Fin n, ((∑ j : Fin m, α j * k (x i) (xTilde j)) - y i) *
              (∑ l : Fin m, δ l * k (x i) (xTilde l))
          = ∑ i : Fin n, ∑ l : Fin m,
              δ l * (k (x i) (xTilde l) * ((∑ j : Fin m, k (x i) (xTilde j) * α j) - y i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hcomm : ∑ j : Fin m, α j * k (x i) (xTilde j) =
                ∑ j : Fin m, k (x i) (xTilde j) * α j :=
              Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
            rw [hcomm]; ring
        _ = ∑ l : Fin m, ∑ i : Fin n,
              δ l * (k (x i) (xTilde l) * ((∑ j : Fin m, k (x i) (xTilde j) * α j) - y i)) :=
            Finset.sum_comm
        _ = ∑ l : Fin m, δ l *
              ((∑ j : Fin m, (∑ i : Fin n, k (x i) (xTilde l) * k (x i) (xTilde j)) * α j) -
                ∑ i : Fin n, k (x i) (xTilde l) * y i) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [← Finset.mul_sum]
            congr 1
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hinner : ⟪nystromFeature hk xTilde α, nystromFeature hk xTilde δ⟫_ℝ =
        δ ⬝ᵥ (krrKernelMatrix k xTilde *ᵥ α) := by
      simp only [nystromFeature_def, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, hk.inner_kolmogorovFeature, dotProduct, Matrix.mulVec,
        krrKernelMatrix_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm (xTilde j) (xTilde l)]
      ring
    rw [hsum1, hinner]
    have hlam_eq : lam = (n : ℝ)⁻¹ * (lam * (n : ℝ)) := by
      field_simp [hn_pos.ne']
    conv_lhs => rw [hlam_eq, mul_assoc, ← mul_add]
    congr 1
    simp only [r, falkonSystemMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hexpand : ∀ δ : Fin m → ℝ,
      J (α + δ) - J α =
        2 * ((n : ℝ)⁻¹ * (δ ⬝ᵥ r)) +
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (nystromFeature hk xTilde δ (x i)) ^ 2 +
            lam * ‖nystromFeature hk xTilde δ‖ ^ 2) := by
    intro δ
    dsimp only [J]
    simp only [hfeat_add, RKHS.krrObjective_def, Real.norm_eq_abs, sq_abs]
    have hsum_sq :
        (∑ i : Fin n, ((nystromFeature hk xTilde α + nystromFeature hk xTilde δ) (x i) - y i) ^ 2) =
          (∑ i : Fin n, (nystromFeature hk xTilde α (x i) - y i) ^ 2) +
            2 * (∑ i : Fin n,
              (nystromFeature hk xTilde α (x i) - y i) * nystromFeature hk xTilde δ (x i)) +
            (∑ i : Fin n, (nystromFeature hk xTilde δ (x i)) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RKHS.coe_add, Pi.add_apply]
      ring
    rw [hsum_sq, norm_add_sq_real, ← hlin_id δ]
    ring
  constructor
  · intro heq β _
    have hr0 : r = 0 := sub_eq_zero.mpr heq
    have hquad_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (nystromFeature hk xTilde (β - α) (x i)) ^ 2 +
        lam * ‖nystromFeature hk xTilde (β - α)‖ ^ 2 := by
      refine add_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) (mul_nonneg hlam.le (sq_nonneg _))
    have hdiff := hexpand (β - α)
    rw [add_sub_cancel, hr0, dotProduct_zero, mul_zero, mul_zero, zero_add] at hdiff
    exact sub_nonneg.mp (hdiff.symm ▸ hquad_nn)
  · intro hmin
    let a : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (nystromFeature hk xTilde r (x i)) ^ 2 +
      lam * ‖nystromFeature hk xTilde r‖ ^ 2
    have ha : 0 ≤ a := add_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) (mul_nonneg hlam.le (sq_nonneg _))
    let b : ℝ := 2 * ((n : ℝ)⁻¹ * (r ⬝ᵥ r))
    have hpoly : ∀ t : ℝ, 0 ≤ b * t + a * t ^ 2 := by
      intro t
      have hle : J α ≤ J (α + t • r) := hmin (Set.mem_univ _)
      have hdiff := hexpand (t • r)
      have hdot : (t • r) ⬝ᵥ r = t * (r ⬝ᵥ r) := by
        simp [dotProduct, Finset.mul_sum, mul_assoc]
      have hq_t :
          (n : ℝ)⁻¹ * ∑ i : Fin n, (nystromFeature hk xTilde (t • r) (x i)) ^ 2 +
            lam * ‖nystromFeature hk xTilde (t • r)‖ ^ 2 = a * t ^ 2 := by
        rw [hfeat_smul]
        have hsum_t : (∑ i : Fin n, ((t • nystromFeature hk xTilde r) (x i)) ^ 2) =
            t ^ 2 * ∑ i : Fin n, (nystromFeature hk xTilde r (x i)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hsum_t, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        dsimp only [a]
        ring
      rw [hdot, hq_t] at hdiff
      have hbt : 2 * ((n : ℝ)⁻¹ * (t * (r ⬝ᵥ r))) = b * t := by dsimp only [b]; ring
      linarith
    have ha1 : 0 < a + 1 := by linarith
    have heval := hpoly (-b / (a + 1))
    have hident : b * (-b / (a + 1)) + a * (-b / (a + 1)) ^ 2 = -(b ^ 2 / (a + 1) ^ 2) := by
      field_simp [ha1.ne']
      ring
    rw [hident] at heval
    have hsq_le : b ^ 2 / (a + 1) ^ 2 ≤ 0 := by linarith
    have hb_sq : b ^ 2 ≤ 0 := by
      have ha1_sq : 0 < (a + 1) ^ 2 := sq_pos_of_pos ha1
      rcases div_nonpos_iff.mp hsq_le with ⟨_, hle⟩ | ⟨hb_sq, _⟩
      · linarith
      · exact hb_sq
    have hb0 : b = 0 := sq_eq_zero_iff.mp (le_antisymm hb_sq (sq_nonneg b))
    have hdot0 : r ⬝ᵥ r = 0 := by
      have h2n : 2 * (n : ℝ)⁻¹ ≠ 0 := mul_ne_zero two_ne_zero (inv_ne_zero hn_pos.ne')
      exact (mul_eq_zero.mp (by simpa [b, mul_assoc] using hb0)).resolve_left h2n
    have hr0 : r = 0 := by
      ext j
      have hsum0 : ∑ i : Fin m, r i * r i = 0 := hdot0
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (r i))).mp hsum0
        j (Finset.mem_univ j)
      exact mul_self_eq_zero.mp hj
    exact sub_eq_zero.mp hr0

/-- **Preconditioned FALKON system equivalence**: for any invertible preconditioner
$\mathbf{B} \in \mathbb{R}^{m \times m}$ (`IsUnit B.det`), solving
$\mathbf{B}^\top \mathbf{H} \mathbf{B} \boldsymbol{\beta} = \mathbf{B}^\top \mathbf{z}$ is
equivalent to solving $\mathbf{H}(\mathbf{B}\boldsymbol{\beta}) = \mathbf{z}$. -/
theorem falkon_precond_iff {X : Type*} {n m : ℕ} (k : X → X → ℝ) (x : Fin n → X)
    (xTilde : Fin m → X) (y : Fin n → ℝ) (lam : ℝ)
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : IsUnit B.det) (β : Fin m → ℝ) :
    (Bᵀ * falkonSystemMatrix k x xTilde lam * B) *ᵥ β = Bᵀ *ᵥ falkonRhs k x xTilde y ↔
      falkonSystemMatrix k x xTilde lam *ᵥ (B *ᵥ β) = falkonRhs k x xTilde y := by
  have hBT : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  have hassoc : (Bᵀ * falkonSystemMatrix k x xTilde lam * B) *ᵥ β =
      Bᵀ *ᵥ (falkonSystemMatrix k x xTilde lam *ᵥ (B *ᵥ β)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hassoc]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (Bᵀ *ᵥ ·) h⟩
  have h1 := congrArg (Bᵀ⁻¹ *ᵥ ·) h
  conv_lhs at h1 => rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Bᵀ hBT, Matrix.one_mulVec]
  conv_rhs at h1 => rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Bᵀ hBT, Matrix.one_mulVec]
  exact h1

/-- **Streaming rank-$t$ update for $\mathbf{K}_{nm}^\top \mathbf{K}_{nm}$**: appending $t$ new
training points `x_new : Fin t → X` adds
$\sum_{q=1}^t k(x_{\mathrm{new}, q}, \tilde{x}_i)\, k(x_{\mathrm{new}, q}, \tilde{x}_j)$ to entry
$(i, j)$. -/
theorem crossKernelMatrix_transpose_mul_append_apply {X : Type*} {n t m : ℕ}
    (k : X → X → ℝ) (x : Fin n → X) (x_new : Fin t → X) (xTilde : Fin m → X)
    (i j : Fin m) :
    ((crossKernelMatrix k (Fin.append x x_new) xTilde)ᵀ *
        crossKernelMatrix k (Fin.append x x_new) xTilde) i j =
      ((crossKernelMatrix k x xTilde)ᵀ * crossKernelMatrix k x xTilde) i j +
        ∑ q : Fin t, k (x_new q) (xTilde i) * k (x_new q) (xTilde j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, crossKernelMatrix_apply]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Matrix form of the rank-$t$ streaming update for $\mathbf{K}_{nm}^\top \mathbf{K}_{nm}$. -/
theorem crossKernelMatrix_transpose_mul_append {X : Type*} {n t m : ℕ}
    (k : X → X → ℝ) (x : Fin n → X) (x_new : Fin t → X) (xTilde : Fin m → X) :
    (crossKernelMatrix k (Fin.append x x_new) xTilde)ᵀ *
        crossKernelMatrix k (Fin.append x x_new) xTilde =
      (crossKernelMatrix k x xTilde)ᵀ * crossKernelMatrix k x xTilde +
        (crossKernelMatrix k x_new xTilde)ᵀ * crossKernelMatrix k x_new xTilde := by
  ext i j
  exact crossKernelMatrix_transpose_mul_append_apply k x x_new xTilde i j

/-- **Streaming rank-$t$ update for $\mathbf{z} = \mathbf{K}_{nm}^\top \mathbf{y}$**: appending $t$
new training pairs `(x_new, y_new)` adds $\sum_{q=1}^t k(x_{\mathrm{new}, q}, \tilde{x}_i)\,
y_{\mathrm{new}, q}$ to the $i$-th coordinate. -/
theorem falkonRhs_append_apply {X : Type*} {n t m : ℕ}
    (k : X → X → ℝ) (x : Fin n → X) (x_new : Fin t → X) (xTilde : Fin m → X)
    (y : Fin n → ℝ) (y_new : Fin t → ℝ) (i : Fin m) :
    falkonRhs k (Fin.append x x_new) xTilde (Fin.append y y_new) i =
      falkonRhs k x xTilde y i + ∑ q : Fin t, k (x_new q) (xTilde i) * y_new q := by
  simp only [falkonRhs_apply]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Vector form of the rank-$t$ streaming update for `falkonRhs`. -/
theorem falkonRhs_append {X : Type*} {n t m : ℕ}
    (k : X → X → ℝ) (x : Fin n → X) (x_new : Fin t → X) (xTilde : Fin m → X)
    (y : Fin n → ℝ) (y_new : Fin t → ℝ) :
    falkonRhs k (Fin.append x x_new) xTilde (Fin.append y y_new) =
      falkonRhs k x xTilde y + falkonRhs k x_new xTilde y_new := by
  ext i
  exact falkonRhs_append_apply k x x_new xTilde y y_new i

end FalkonNystrom

/-! ### 4. Recursive Laplacian Pyramid Estimators (KRR-LP and FALKON-LP) -/

section LaplacianPyramid

/-- Recursive full-KRR Laplacian pyramid estimator $\widehat{f}^{(L)}$ at level $L \in \mathbb{N}$
for a multi-scale kernel family $k : \mathbb{N} \to X \to X \to \mathbb{R}$. -/
noncomputable def lpApprox {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (lam : ℝ) : ℕ → X → ℝ
  | 0, z => krrEval (k 0) x y lam z
  | l + 1, z =>
      lpApprox k x y lam l z +
        krrEval (k (l + 1)) x (fun i ↦ y i - lpApprox k x y lam l (x i)) lam z

/-- Residual vector $\mathbf{d}^{(l)} \in \mathbb{R}^n$ at level $l \in \mathbb{N}$ of the
full-KRR Laplacian pyramid: $\mathbf{d}^{(0)} = \mathbf{y}$ and
$\mathbf{d}^{(l+1)}_i = y_i - \widehat{f}^{(l)}(x_i)$. -/
noncomputable def lpResidual {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (lam : ℝ) : ℕ → (Fin n → ℝ)
  | 0 => y
  | l + 1 => fun i ↦ y i - lpApprox k x y lam l (x i)

/-- Per-level correction term $s^{(l)}(z) = \sum_{i=1}^n \alpha_i^{(l)} k^{(l)}(z, x_i)$ of the
full-KRR Laplacian pyramid, obtained by KRR on the level-$l$ residual $\mathbf{d}^{(l)}$. -/
noncomputable def lpCorrection {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (lam : ℝ) (l : ℕ) (z : X) : ℝ :=
  krrEval (k l) x (lpResidual k x y lam l) lam z

/-- Base-level identity $\widehat{f}^{(0)}(z) = s^{(0)}(z)$ for `lpApprox`. -/
@[simp, grind =]
theorem lpApprox_zero {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (lam : ℝ) (z : X) :
    lpApprox k x y lam 0 z = lpCorrection k x y lam 0 z := rfl

/-- Recursive step $\widehat{f}^{(l+1)}(z) = \widehat{f}^{(l)}(z) + s^{(l+1)}(z)$ for
`lpApprox`. -/
@[simp, grind =]
theorem lpApprox_succ {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (lam : ℝ) (l : ℕ) (z : X) :
    lpApprox k x y lam (l + 1) z =
      lpApprox k x y lam l z + lpCorrection k x y lam (l + 1) z := rfl

/-- Telescoping sum representation $\widehat{f}^{(L)}(z) = \sum_{l=0}^L s^{(l)}(z)$ for
`lpApprox`. -/
theorem lpApprox_eq_sum {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (lam : ℝ) (L : ℕ) (z : X) :
    lpApprox k x y lam L z = ∑ l ∈ Finset.range (L + 1), lpCorrection k x y lam l z := by
  induction L with
  | zero => simp [lpApprox_zero]
  | succ l ih =>
    rw [lpApprox_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]

/-- Initial residual identity $\mathbf{d}^{(0)} = \mathbf{y}$ for `lpResidual`. -/
@[simp, grind =]
theorem lpResidual_zero {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (lam : ℝ) :
    lpResidual k x y lam 0 = y := rfl

/-- Residual update identity $\mathbf{d}^{(l+1)} = \mathbf{d}^{(l)} - s^{(l)}([\mathbf{x}_n])$
for `lpResidual`. -/
theorem lpResidual_succ_eq_sub {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (lam : ℝ) (l : ℕ) :
    lpResidual k x y lam (l + 1) =
      lpResidual k x y lam l - fun i : Fin n ↦ lpCorrection k x y lam l (x i) := by
  ext i
  cases l with
  | zero => rfl
  | succ l' =>
    change y i - (lpApprox k x y lam l' (x i) + lpCorrection k x y lam (l' + 1) (x i)) =
      (y i - lpApprox k x y lam l' (x i)) - lpCorrection k x y lam (l' + 1) (x i)
    ring

/-- Entrywise residual update $\mathbf{d}^{(l+1)}_i = \mathbf{d}^{(l)}_i - s^{(l)}(x_i)$. -/
theorem lpResidual_succ_eq_sub_apply {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (lam : ℝ) (l : ℕ) (i : Fin n) :
    lpResidual k x y lam (l + 1) i =
      lpResidual k x y lam l i - lpCorrection k x y lam l (x i) :=
  congrFun (lpResidual_succ_eq_sub k x y lam l) i

/-- Matrix residual-contraction identity
$\mathbf{d}^{(l+1)} = \bigl(\mathbf{I}_n - \mathbf{K}_{nn}^{(l)}(\mathbf{K}_{nn}^{(l)} +
\lambda n \mathbf{I}_n)^{-1}\bigr)\mathbf{d}^{(l)}$ for the full-KRR Laplacian pyramid. -/
theorem lpResidual_succ_eq_mat_mulVec {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (lam : ℝ) (l : ℕ) :
    lpResidual k x y lam (l + 1) =
      (1 - krrKernelMatrix (k l) x * (krrLinearSystemMatrix (k l) x lam)⁻¹) *ᵥ
        lpResidual k x y lam l := by
  rw [lpResidual_succ_eq_sub]
  ext i
  simp only [Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec, lpCorrection, krrEval_def,
    krrCoeffs_def]
  congr 1
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [krrKernelMatrix_apply, mul_comm]

/-- Recursive FALKON Laplacian pyramid estimator $\widetilde{f}^{(L)}$ at level $L \in \mathbb{N}$
with level-dependent landmark families $\tilde{x}^{(l)} : \mathrm{Fin}\,m^{(l)} \to X$. -/
noncomputable def falkonLpApprox {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) {m : ℕ → ℕ} (xTilde : (l : ℕ) → Fin (m l) → X) (lam : ℝ) : ℕ → X → ℝ
  | 0, z => falkonEval (k 0) x (xTilde 0) y lam z
  | l + 1, z =>
      falkonLpApprox k x y xTilde lam l z +
        falkonEval (k (l + 1)) x (xTilde (l + 1))
          (fun i ↦ y i - falkonLpApprox k x y xTilde lam l (x i)) lam z

/-- Residual vector $\mathbf{d}^{(l)} \in \mathbb{R}^n$ at level $l \in \mathbb{N}$ of the
FALKON Laplacian pyramid. -/
noncomputable def falkonLpResidual {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) {m : ℕ → ℕ} (xTilde : (l : ℕ) → Fin (m l) → X) (lam : ℝ) :
    ℕ → (Fin n → ℝ)
  | 0 => y
  | l + 1 => fun i ↦ y i - falkonLpApprox k x y xTilde lam l (x i)

/-- Per-level FALKON correction term
$s^{(l)}(z) = \sum_{j=1}^{m^{(l)}} \widetilde{\alpha}_j^{(l)} k^{(l)}(z, \tilde{x}_j^{(l)})$
fitted on the level-$l$ residual $\mathbf{d}^{(l)}$. -/
noncomputable def falkonLpCorrection {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) {m : ℕ → ℕ} (xTilde : (l : ℕ) → Fin (m l) → X) (lam : ℝ) (l : ℕ) (z : X) :
    ℝ :=
  falkonEval (k l) x (xTilde l) (falkonLpResidual k x y xTilde lam l) lam z

/-- Base-level identity $\widetilde{f}^{(0)}(z) = s^{(0)}(z)$ for `falkonLpApprox`. -/
@[simp, grind =]
theorem falkonLpApprox_zero {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) {m : ℕ → ℕ} (xTilde : (l : ℕ) → Fin (m l) → X) (lam : ℝ) (z : X) :
    falkonLpApprox k x y xTilde lam 0 z = falkonLpCorrection k x y xTilde lam 0 z := rfl

/-- Recursive step $\widetilde{f}^{(l+1)}(z) = \widetilde{f}^{(l)}(z) + s^{(l+1)}(z)$ for
`falkonLpApprox`. -/
@[simp, grind =]
theorem falkonLpApprox_succ {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) {m : ℕ → ℕ} (xTilde : (l : ℕ) → Fin (m l) → X) (lam : ℝ) (l : ℕ) (z : X) :
    falkonLpApprox k x y xTilde lam (l + 1) z =
      falkonLpApprox k x y xTilde lam l z + falkonLpCorrection k x y xTilde lam (l + 1) z := rfl

/-- Telescoping sum representation $\widetilde{f}^{(L)}(z) = \sum_{l=0}^L s^{(l)}(z)$ for
`falkonLpApprox`. -/
theorem falkonLpApprox_eq_sum {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) {m : ℕ → ℕ} (xTilde : (l : ℕ) → Fin (m l) → X) (lam : ℝ) (L : ℕ) (z : X) :
    falkonLpApprox k x y xTilde lam L z =
      ∑ l ∈ Finset.range (L + 1), falkonLpCorrection k x y xTilde lam l z := by
  induction L with
  | zero => simp [falkonLpApprox_zero]
  | succ l ih =>
    rw [falkonLpApprox_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]

/-- Initial residual identity $\mathbf{d}^{(0)} = \mathbf{y}$ for `falkonLpResidual`. -/
@[simp, grind =]
theorem falkonLpResidual_zero {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) {m : ℕ → ℕ} (xTilde : (l : ℕ) → Fin (m l) → X) (lam : ℝ) :
    falkonLpResidual k x y xTilde lam 0 = y := rfl

/-- Residual update identity $\mathbf{d}^{(l+1)} = \mathbf{d}^{(l)} - s^{(l)}([\mathbf{x}_n])$
for `falkonLpResidual`. -/
theorem falkonLpResidual_succ_eq_sub {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) {m : ℕ → ℕ} (xTilde : (l : ℕ) → Fin (m l) → X) (lam : ℝ) (l : ℕ) :
    falkonLpResidual k x y xTilde lam (l + 1) =
      falkonLpResidual k x y xTilde lam l -
        fun i : Fin n ↦ falkonLpCorrection k x y xTilde lam l (x i) := by
  ext i
  cases l with
  | zero => rfl
  | succ l' =>
    change y i -
        (falkonLpApprox k x y xTilde lam l' (x i) +
          falkonLpCorrection k x y xTilde lam (l' + 1) (x i)) =
      (y i - falkonLpApprox k x y xTilde lam l' (x i)) -
        falkonLpCorrection k x y xTilde lam (l' + 1) (x i)
    ring

/-- Entrywise residual update $\mathbf{d}^{(l+1)}_i = \mathbf{d}^{(l)}_i - s^{(l)}(x_i)$ for
`falkonLpResidual`. -/
theorem falkonLpResidual_succ_eq_sub_apply {X : Type*} {n : ℕ} (k : ℕ → X → X → ℝ)
    (x : Fin n → X) (y : Fin n → ℝ) {m : ℕ → ℕ} (xTilde : (l : ℕ) → Fin (m l) → X) (lam : ℝ)
    (l : ℕ) (i : Fin n) :
    falkonLpResidual k x y xTilde lam (l + 1) i =
      falkonLpResidual k x y xTilde lam l i - falkonLpCorrection k x y xTilde lam l (x i) :=
  congrFun (falkonLpResidual_succ_eq_sub k x y xTilde lam l) i

end LaplacianPyramid

/-! ### 5. Sufficient Training Points Criterion and Non-Vacuity Witness -/

section SufficientTrainingPoints

/-- Streaming sufficient-training-points stopping criterion: either the sample count satisfies
$n \ge \delta_3$, or the single-step normalized matrix and right-hand-side differences satisfy
$\|\mathbf{A}_n / n - \mathbf{A}_{n+1} / (n + 1)\|_\infty \le \delta_1$ (in the matrix $L^\infty$
operator norm) and $\|\mathbf{b}_n / n - \mathbf{b}_{n+1} / (n + 1)\|_2 \le \delta_2$ (in the
Euclidean $L^2$ norm). -/
def IsSufficientTrainingPoints {m : ℕ} (A_n A_next : Matrix (Fin m) (Fin m) ℝ)
    (b_n b_next : Fin m → ℝ) (n : ℕ) (δ₁ δ₂ δ₃ : ℝ) : Prop :=
  (δ₃ ≤ (n : ℝ)) ∨
    (‖(n : ℝ)⁻¹ • A_n - ((n + 1 : ℕ) : ℝ)⁻¹ • A_next‖ ≤ δ₁ ∧
      ‖(WithLp.toLp 2 ((n : ℝ)⁻¹ • b_n - ((n + 1 : ℕ) : ℝ)⁻¹ • b_next) :
        EuclideanSpace ℝ (Fin m))‖ ≤ δ₂)

/-- Definitional unfolding of `IsSufficientTrainingPoints`. -/
theorem isSufficientTrainingPoints_def {m : ℕ} (A_n A_next : Matrix (Fin m) (Fin m) ℝ)
    (b_n b_next : Fin m → ℝ) (n : ℕ) (δ₁ δ₂ δ₃ : ℝ) :
    IsSufficientTrainingPoints A_n A_next b_n b_next n δ₁ δ₂ δ₃ =
      ((δ₃ ≤ (n : ℝ)) ∨
        (‖(n : ℝ)⁻¹ • A_n - ((n + 1 : ℕ) : ℝ)⁻¹ • A_next‖ ≤ δ₁ ∧
          ‖(WithLp.toLp 2 ((n : ℝ)⁻¹ • b_n - ((n + 1 : ℕ) : ℝ)⁻¹ • b_next) :
            EuclideanSpace ℝ (Fin m))‖ ≤ δ₂)) := rfl

/-- Sample-cap sufficiency: whenever $\delta_3 \le n$, `IsSufficientTrainingPoints` holds
immediately. -/
theorem isSufficientTrainingPoints_of_ge {m : ℕ} (A_n A_next : Matrix (Fin m) (Fin m) ℝ)
    (b_n b_next : Fin m → ℝ) {n : ℕ} {δ₁ δ₂ δ₃ : ℝ} (hn : δ₃ ≤ (n : ℝ)) :
    IsSufficientTrainingPoints A_n A_next b_n b_next n δ₁ δ₂ δ₃ :=
  Or.inl hn

private lemma linfty_opNorm_le_card_mul_of_abs_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hentry : ∀ i j : Fin m, |M i j| ≤ ε) :
    ‖M‖ ≤ (m : ℝ) * ε := by
  rw [Matrix.linfty_opNorm_def]
  let ε_nn : ℝ≥0 := ⟨ε, hε⟩
  have hsup : (Finset.univ.sup fun i : Fin m ↦ ∑ j : Fin m, ‖M i j‖₊) ≤ m • ε_nn := by
    refine Finset.sup_le fun i _ ↦ ?_
    calc ∑ j : Fin m, ‖M i j‖₊
        ≤ ∑ _j : Fin m, ε_nn := Finset.sum_le_sum fun j _ ↦
          Subtype.mk_le_mk.mpr
            (by simpa [Real.nnNorm_of_nonneg (abs_nonneg _)] using hentry i j)
      _ = m • ε_nn := by simp
  calc ((Finset.univ.sup fun i : Fin m ↦ ∑ j : Fin m, ‖M i j‖₊ : ℝ≥0) : ℝ)
      ≤ ((m • ε_nn : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hsup
    _ = (m : ℝ) * ε := by rw [NNReal.coe_nsmul, nsmul_eq_mul]; rfl

/-- Single-sample rank-1 streaming matrix stability bound: when $|k(\cdot, \cdot)| \le 1$ and
$n > 0$, appending a new sample `(x_new, y_new)` yields
$\|\mathbf{A}_n / n - \mathbf{A}_{n+1} / (n + 1)\|_\infty \le 2 m / (n + 1)$. -/
theorem streaming_step_matrix_norm_le {X : Type*} {n m : ℕ} (hn : 0 < n)
    {k : X → X → ℝ} (hk_bound : ∀ a b : X, |k a b| ≤ 1)
    (x : Fin n → X) (x_new : X) (xTilde : Fin m → X) :
    let A_n := (crossKernelMatrix k x xTilde)ᵀ * crossKernelMatrix k x xTilde
    let A_next := (crossKernelMatrix k (Fin.append x ![x_new]) xTilde)ᵀ *
      crossKernelMatrix k (Fin.append x ![x_new]) xTilde
    ‖(n : ℝ)⁻¹ • A_n - ((n + 1 : ℕ) : ℝ)⁻¹ • A_next‖ ≤ 2 * (m : ℝ) / ((n : ℝ) + 1) := by
  intro A_n A_next
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : 0 < (n : ℝ) + 1 := by linarith
  have hε : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
  refine (linfty_opNorm_le_card_mul_of_abs_le hε fun i j ↦ ?_).trans_eq (by ring)
  have hupd : A_next i j = A_n i j + k x_new (xTilde i) * k x_new (xTilde j) := by
    simpa [A_n, A_next, Fin.sum_univ_one] using
      crossKernelMatrix_transpose_mul_append_apply k x ![x_new] xTilde i j
  have hAn_le : |A_n i j| ≤ (n : ℝ) := by
    simp only [A_n, Matrix.mul_apply, Matrix.transpose_apply, crossKernelMatrix_apply]
    calc |∑ q : Fin n, k (x q) (xTilde i) * k (x q) (xTilde j)|
        ≤ ∑ q : Fin n, |k (x q) (xTilde i) * k (x q) (xTilde j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [abs_mul]
          exact (mul_le_mul (hk_bound _ _) (hk_bound _ _) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
      _ = (n : ℝ) := by simp
  have hu_le : |k x_new (xTilde i) * k x_new (xTilde j)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hk_bound _ _) (hk_bound _ _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hsplit : ((n : ℝ)⁻¹ • A_n - ((n + 1 : ℕ) : ℝ)⁻¹ • A_next) i j =
      ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * A_n i j -
        ((n : ℝ) + 1)⁻¹ * (k x_new (xTilde i) * k x_new (xTilde j)) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one, hupd]
    field_simp [hn_pos.ne', hn1_pos.ne']
    ring
  rw [hsplit]
  calc |((n : ℝ) * ((n : ℝ) + 1))⁻¹ * A_n i j -
          ((n : ℝ) + 1)⁻¹ * (k x_new (xTilde i) * k x_new (xTilde j))|
      ≤ |((n : ℝ) * ((n : ℝ) + 1))⁻¹ * A_n i j| +
          |((n : ℝ) + 1)⁻¹ * (k x_new (xTilde i) * k x_new (xTilde j))| := abs_sub _ _
    _ = ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * |A_n i j| +
          ((n : ℝ) + 1)⁻¹ * |k x_new (xTilde i) * k x_new (xTilde j)| := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hn_pos hn1_pos)),
          abs_of_pos (inv_pos.mpr hn1_pos)]
    _ ≤ ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * (n : ℝ) + ((n : ℝ) + 1)⁻¹ * 1 := by
        gcongr
    _ = 2 / ((n : ℝ) + 1) := by
        field_simp [hn_pos.ne', hn1_pos.ne']
        ring

/-- Single-sample streaming right-hand-side stability bound: when $|k(\cdot, \cdot)| \le 1$,
$|y_q| \le R$, $|y_{\mathrm{new}}| \le R$ ($R \ge 0$), and $n > 0$,
$\|\mathbf{b}_n / n - \mathbf{b}_{n+1} / (n + 1)\|_2 \le 2 R \sqrt{m} / (n + 1)$. -/
theorem streaming_step_rhs_norm_le {X : Type*} {n m : ℕ} (hn : 0 < n)
    {k : X → X → ℝ} (hk_bound : ∀ a b : X, |k a b| ≤ 1)
    (x : Fin n → X) (x_new : X) (xTilde : Fin m → X)
    (y : Fin n → ℝ) (y_new : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hy : ∀ q : Fin n, |y q| ≤ R) (hy_new : |y_new| ≤ R) :
    let b_n := falkonRhs k x xTilde y
    let b_next := falkonRhs k (Fin.append x ![x_new]) xTilde (Fin.append y ![y_new])
    ‖(WithLp.toLp 2 ((n : ℝ)⁻¹ • b_n - ((n + 1 : ℕ) : ℝ)⁻¹ • b_next) :
      EuclideanSpace ℝ (Fin m))‖ ≤ Real.sqrt (m : ℝ) * (2 * R / ((n : ℝ) + 1)) := by
  intro b_n b_next
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : 0 < (n : ℝ) + 1 := by linarith
  let c : ℝ := 2 * R / ((n : ℝ) + 1)
  have hc : 0 ≤ c := by positivity
  have hcoord : ∀ i : Fin m,
      |((n : ℝ)⁻¹ • b_n - ((n + 1 : ℕ) : ℝ)⁻¹ • b_next) i| ≤ c := by
    intro i
    have hupd : b_next i = b_n i + k x_new (xTilde i) * y_new := by
      simpa [b_n, b_next, Fin.sum_univ_one] using
        falkonRhs_append_apply k x ![x_new] xTilde y ![y_new] i
    have hbn_le : |b_n i| ≤ (n : ℝ) * R := by
      simp only [b_n, falkonRhs_apply]
      calc |∑ q : Fin n, k (x q) (xTilde i) * y q|
          ≤ ∑ q : Fin n, |k (x q) (xTilde i) * y q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q : Fin n, R := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            rw [abs_mul]
            calc |k (x q) (xTilde i)| * |y q| ≤ 1 * R :=
                  mul_le_mul (hk_bound _ _) (hy q) (abs_nonneg _) zero_le_one
              _ = R := one_mul R
        _ = (n : ℝ) * R := by simp
    have hu_le : |k x_new (xTilde i) * y_new| ≤ R := by
      rw [abs_mul]
      calc |k x_new (xTilde i)| * |y_new| ≤ 1 * R :=
            mul_le_mul (hk_bound _ _) hy_new (abs_nonneg _) zero_le_one
        _ = R := one_mul R
    have hsplit : ((n : ℝ)⁻¹ • b_n - ((n + 1 : ℕ) : ℝ)⁻¹ • b_next) i =
        ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * b_n i -
          ((n : ℝ) + 1)⁻¹ * (k x_new (xTilde i) * y_new) := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one, hupd]
      field_simp [hn_pos.ne', hn1_pos.ne']
      ring
    rw [hsplit]
    calc |((n : ℝ) * ((n : ℝ) + 1))⁻¹ * b_n i - ((n : ℝ) + 1)⁻¹ * (k x_new (xTilde i) * y_new)|
        ≤ |((n : ℝ) * ((n : ℝ) + 1))⁻¹ * b_n i| +
            |((n : ℝ) + 1)⁻¹ * (k x_new (xTilde i) * y_new)| := abs_sub _ _
      _ = ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * |b_n i| +
            ((n : ℝ) + 1)⁻¹ * |k x_new (xTilde i) * y_new| := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hn_pos hn1_pos)),
            abs_of_pos (inv_pos.mpr hn1_pos)]
      _ ≤ ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * ((n : ℝ) * R) + ((n : ℝ) + 1)⁻¹ * R := by
          gcongr
      _ = c := by
          dsimp only [c]
          field_simp [hn_pos.ne', hn1_pos.ne']
          ring
  have hsq : ‖(WithLp.toLp 2 ((n : ℝ)⁻¹ • b_n - ((n + 1 : ℕ) : ℝ)⁻¹ • b_next) :
      EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin m, ‖((n : ℝ)⁻¹ • b_n - ((n + 1 : ℕ) : ℝ)⁻¹ • b_next) i‖ ^ 2
        ≤ ∑ _i : Fin m, c ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (m : ℝ) * c ^ 2 := by simp
      _ = (Real.sqrt (m : ℝ) * c) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Single-sample streaming sufficient-training-points theorem**: when $|k(\cdot, \cdot)| \le 1$
(in particular for `gaussianLevelKernel`), $|y_q| \le R$, $|y_{\mathrm{new}}| \le R$ ($R \ge 0$),
and $n > 0$, `IsSufficientTrainingPoints` holds whenever $2 m / (n + 1) \le \delta_1$ and
$2 R \sqrt{m} / (n + 1) \le \delta_2$. -/
theorem isSufficientTrainingPoints_of_streaming_step {X : Type*} {n m : ℕ} (hn : 0 < n)
    {k : X → X → ℝ} (hk_bound : ∀ a b : X, |k a b| ≤ 1)
    (x : Fin n → X) (x_new : X) (xTilde : Fin m → X)
    (y : Fin n → ℝ) (y_new : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hy : ∀ q : Fin n, |y q| ≤ R) (hy_new : |y_new| ≤ R)
    {δ₁ δ₂ δ₃ : ℝ}
    (hδ₁ : 2 * (m : ℝ) / ((n : ℝ) + 1) ≤ δ₁)
    (hδ₂ : Real.sqrt (m : ℝ) * (2 * R / ((n : ℝ) + 1)) ≤ δ₂) :
    IsSufficientTrainingPoints
      ((crossKernelMatrix k x xTilde)ᵀ * crossKernelMatrix k x xTilde)
      ((crossKernelMatrix k (Fin.append x ![x_new]) xTilde)ᵀ *
        crossKernelMatrix k (Fin.append x ![x_new]) xTilde)
      (falkonRhs k x xTilde y)
      (falkonRhs k (Fin.append x ![x_new]) xTilde (Fin.append y ![y_new]))
      n δ₁ δ₂ δ₃ :=
  Or.inr ⟨(streaming_step_matrix_norm_le hn hk_bound x x_new xTilde).trans hδ₁,
    (streaming_step_rhs_norm_le hn hk_bound x x_new xTilde y y_new hR hy hy_new).trans hδ₂⟩

/-- **Concrete non-vacuity witness on $\mathbb{R}^2$**: with $r_0 = 2$ and
`gaussianLevelKernel 2` at resolution levels $l = 0, 1$, two separated sample points
$x_0 = (0, 0), x_1 = (2, 0) \in \mathbb{R}^2$, labels $y = (1, 1)$, regularization $\lambda = 1$,
and streaming update $(x_{\mathrm{new}}, y_{\mathrm{new}}) = ((0, 2), 1)$:
1. the KRR linear system matrices at levels $l = 0, 1$ are strictly positive definite;
2. the FALKON system matrices at levels $l = 0, 1$ are strictly positive definite;
3. the level-1 Laplacian pyramid estimator satisfies the recursive update identity and its
   level-0 approximation at $(0, 0)$ is strictly positive;
4. the streaming convergence criterion `IsSufficientTrainingPoints` holds at $n = 2 < \delta_3 = 10$
   via `isSufficientTrainingPoints_of_streaming_step` with $\delta_1 = 4/3$ and
   $\delta_2 = 2\sqrt{2}/3$. -/
theorem kernelPyramid_finTwo_witness :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[(0 : ℝ), 0], !₂[2, 0]]
    let y : Fin 2 → ℝ := ![1, 1]
    let x_new : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
    let y_new : ℝ := 1
    (krrLinearSystemMatrix (gaussianLevelKernel 2 0) x 1).PosDef ∧
      (krrLinearSystemMatrix (gaussianLevelKernel 2 1) x 1).PosDef ∧
      (falkonSystemMatrix (gaussianLevelKernel 2 0) x x 1).PosDef ∧
      (falkonSystemMatrix (gaussianLevelKernel 2 1) x x 1).PosDef ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        lpApprox (gaussianLevelKernel 2) x y 1 1 z =
          lpApprox (gaussianLevelKernel 2) x y 1 0 z +
            lpCorrection (gaussianLevelKernel 2) x y 1 1 z) ∧
      0 < lpApprox (gaussianLevelKernel 2) x y 1 0 !₂[0, 0] ∧
      IsSufficientTrainingPoints
        ((crossKernelMatrix (gaussianLevelKernel 2 0) x x)ᵀ *
          crossKernelMatrix (gaussianLevelKernel 2 0) x x)
        ((crossKernelMatrix (gaussianLevelKernel 2 0) (Fin.append x ![x_new]) x)ᵀ *
          crossKernelMatrix (gaussianLevelKernel 2 0) (Fin.append x ![x_new]) x)
        (falkonRhs (gaussianLevelKernel 2 0) x x y)
        (falkonRhs (gaussianLevelKernel 2 0) (Fin.append x ![x_new]) x (Fin.append y ![y_new]))
        2 (4 / 3) (2 * Real.sqrt 2 / 3) 10 := by
  intro x y x_new y_new
  have hr₀ : (0 : ℝ) < 2 := zero_lt_two
  have hx_inj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      simp [x] at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      simp [x] at h0
    · rfl
  have hKmm0 : (krrKernelMatrix (gaussianLevelKernel 2 0) x).PosDef :=
    posDef_krrKernelMatrix_gaussianLevelKernel hr₀ 0 hx_inj
  have hKmm1 : (krrKernelMatrix (gaussianLevelKernel 2 1) x).PosDef :=
    posDef_krrKernelMatrix_gaussianLevelKernel hr₀ 1 hx_inj
  refine ⟨posDef_krrLinearSystemMatrix (posSemidef_gaussianLevelKernel hr₀ 0) zero_lt_two x one_pos,
    posDef_krrLinearSystemMatrix (posSemidef_gaussianLevelKernel hr₀ 1) zero_lt_two x one_pos,
    posDef_falkonSystemMatrix (gaussianLevelKernel 2 0) x x 1 hKmm0 (by norm_num),
    posDef_falkonSystemMatrix (gaussianLevelKernel 2 1) x x 1 hKmm1 (by norm_num),
    fun z ↦ lpApprox_succ (gaussianLevelKernel 2) x y 1 0 z,
    ?_,
    ?_⟩
  · have hdist : ‖x 0 - x 1‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x]
      norm_num
    have hk01 : gaussianLevelKernel 2 0 (x 0) (x 1) = Real.exp (-1 / 2) := by
      rw [gaussianLevelKernel_eq_exp hr₀ 0 (x 0) (x 1), hdist]
      congr 1
      norm_num
    have hk10 : gaussianLevelKernel 2 0 (x 1) (x 0) = Real.exp (-1 / 2) := by
      rw [gaussianLevelKernel_symm, hk01]
    have hk00 : gaussianLevelKernel 2 0 (x 0) (x 0) = 1 := gaussianLevelKernel_self 2 0 (x 0)
    have hk11 : gaussianLevelKernel 2 0 (x 1) (x 1) = 1 := gaussianLevelKernel_self 2 0 (x 1)
    let denom : ℝ := 3 + Real.exp (-1 / 2)
    have hdenom_pos : 0 < denom := by positivity
    let c : Fin 2 → ℝ := fun _ ↦ denom⁻¹
    have hmul : krrLinearSystemMatrix (gaussianLevelKernel 2 0) x 1 *ᵥ c = y := by
      have hneg : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
      have h0 : (krrLinearSystemMatrix (gaussianLevelKernel 2 0) x 1 *ᵥ c) 0 = y 0 := by
        rw [krrLinearSystemMatrix_def, Matrix.mulVec, dotProduct]
        simp only [Fin.sum_univ_two, Matrix.add_apply, krrKernelMatrix_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, c, y]
        rw [hk00, hk01]
        norm_num
        rw [hneg]
        calc 3 * denom⁻¹ + Real.exp (-1 / 2) * denom⁻¹
            = denom * denom⁻¹ := by dsimp only [denom]; ring
          _ = 1 := mul_inv_cancel₀ hdenom_pos.ne'
      have h1 : (krrLinearSystemMatrix (gaussianLevelKernel 2 0) x 1 *ᵥ c) 1 = y 1 := by
        rw [krrLinearSystemMatrix_def, Matrix.mulVec, dotProduct]
        simp only [Fin.sum_univ_two, Matrix.add_apply, krrKernelMatrix_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, c, y]
        rw [hk10, hk11]
        norm_num
        rw [hneg]
        calc Real.exp (-1 / 2) * denom⁻¹ + 3 * denom⁻¹
            = denom * denom⁻¹ := by dsimp only [denom]; ring
          _ = 1 := mul_inv_cancel₀ hdenom_pos.ne'
      ext i
      fin_cases i
      · exact h0
      · exact h1
    have hcoeffs : krrCoeffs (gaussianLevelKernel 2 0) x y 1 = c :=
      (krrLinearSystemMatrix_mulVec_eq_iff (posSemidef_gaussianLevelKernel hr₀ 0)
        zero_lt_two x y one_pos c).mp hmul |>.symm
    have hx0 : (!₂[(0 : ℝ), 0]) = x 0 := rfl
    change 0 < krrEval (gaussianLevelKernel 2 0) x y 1 !₂[0, 0]
    rw [krrEval_def, hcoeffs, hx0, Fin.sum_univ_two]
    simp only [c, hk00, hk01, mul_one]
    have hnum_pos : 0 < 1 + Real.exp (-1 / 2) := by positivity
    calc (0 : ℝ) < (1 + Real.exp (-1 / 2)) * denom⁻¹ := mul_pos hnum_pos (inv_pos.mpr hdenom_pos)
      _ = denom⁻¹ + denom⁻¹ * Real.exp (-1 / 2) := by ring
  · refine isSufficientTrainingPoints_of_streaming_step (n := 2) (m := 2) zero_lt_two
      (abs_gaussianLevelKernel_le_one 2 0) x x_new x y y_new zero_le_one
      (fun q ↦ by fin_cases q <;> simp [y]) (by simp [y_new]) ?_ ?_
    · norm_num
    · have heq : Real.sqrt ((2 : ℕ) : ℝ) * (2 * 1 / ((2 : ℝ) + 1)) = 2 * Real.sqrt 2 / 3 := by
        push_cast
        ring
      exact heq.le

end SufficientTrainingPoints

end Papers.arxiv_2108_10411
