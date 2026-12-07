module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiming Guo, Ayush Bhandari, "Blind
   Time-of-Flight Imaging: Sparse Deconvolution on the Continuum with Unknown Kernels",
   arXiv:2411.00893 (v1), https://arxiv.org/abs/2411.00893v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Core Definitions for Blind Time-of-Flight Imaging

Core types, matrix operators, transforms, Strang–Fix conditions, rational spike representations,
and alternating-minimization subproblem objects for `arXiv:2411.00893v1` (Ruiming Guo and Ayush
Bhandari, *Blind Time-of-Flight Imaging: Sparse Deconvolution on the Continuum with Unknown
Kernels*).

## Main declarations

* Roots of unity, DFT/Vandermonde matrices, circular convolution, and signal metrics:
  `xi`, `wMat`, `vMat`, `dftVec`, `circConv`, `gramMatrix`, `mse`, `psnr`.
* Continuous-time ToF image formation, Laplace transform, and Fourier series coefficients:
  `irfKernel`, `srfSignal`, `tofSamples`, `tofSampleVec`, `reflectKernel`, `laplaceTransform`,
  `fourierSeriesCoeff`, `HasBandlimitedFourierSeries`, `HasOneSidedFourierSeries`.
* Strang–Fix exponential-polynomial reproduction and Laplace conditions:
  `HasExpPolyReprod`, `HasFiniteExpReprod`, `SatisfiesStrangFixLaplace`, `expMoments`.
* Rational Dirichlet spike model and Prony filter representations:
  `pronyNodes`, `pronyFilterEval`, `qPolyOfNodes`, `pPolyOfNodes`, `rationalSpikeModel`,
  `modulatedRationalSpikeModel`, `evalPolyVec`.
* Blind deconvolution global objective, P1/P2 subproblem operators, Parseval normalization, and
  KKT saddle-point system: `globalObjective`, `p1InitialEstimate`, `p1Residual`, `invDiagMat`,
  `p1MatA`, `p1MatB`, `p1MatC`, `kktMatrix`, `kktRhs`, `parsevalInner`, `residueAmplitude`,
  `p2LeastSquaresUpdate`, `initKernelEstimate`, `stoppingCriterion`.

## Source correspondence

* Notation (`SBD.tex:193-214`): `xi`, `wMat`, `vMat`, `dftVec`, `gramMatrix`, `mse`.
* Section 2 Image Formation (`SBD.tex:216-256`, `\eqref{eq:ToF measurements}`,
  `\eqref{eq:filtered samples}`): `irfKernel`, `srfSignal`, `tofSamples`, `tofSampleVec`.
* Section 3 Strang–Fix Properties (`SBD.tex:266-421`, `\eqref{eq:reproducing kernel}`,
  `\eqref{eq:Strang-Fix conditions}`, `\eqref{eq:Fourier series}`, `\eqref{eq:C formula}`):
  `reflectKernel`, `laplaceTransform`, `fourierSeriesCoeff`, `HasExpPolyReprod`,
  `HasFiniteExpReprod`, `SatisfiesStrangFixLaplace`, `expMoments`.
* Section 4 Blind Super-Resolved ToF Imaging (`SBD.tex:423-697`, `\eqref{eq:circ model}`,
  `\eqref{eq:global problem}`, `\eqref{eq:linearization}`, `\eqref{eq:matrices}`,
  `\eqref{eq:normalization}`, `\eqref{eq:optimal solution}`, `\eqref{eq:parameter estimates}`,
  `\eqref{eq:opt phi}`, `\eqref{eq:ini}`, `\eqref{eq:stopping criterion}`):
  `circConv`, `pronyNodes`, `pronyFilterEval`, `qPolyOfNodes`, `pPolyOfNodes`,
  `rationalSpikeModel`, `modulatedRationalSpikeModel`, `globalObjective`, `p1InitialEstimate`,
  `p1Residual`, `invDiagMat`, `p1MatA`, `p1MatB`, `p1MatC`, `kktMatrix`, `kktRhs`,
  `parsevalInner`, `residueAmplitude`, `p2LeastSquaresUpdate`, `initKernelEstimate`,
  `stoppingCriterion`, `psnr`.

## Formalization Notes

See `README.md#formalization-notes` for formal disproofs and sharp repairs of discrepancies in
`lemma:moment decomposition` (`SBD.tex:372-421`), `thm:signal model` (`SBD.tex:446-515`), and
the principal-branch delay inversion in `\eqref{eq:parameter estimates}` (`SBD.tex:578`).
-/

public section

namespace Papers.arxiv_2411_00893

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex MeasureTheory

/-! ### 1. Roots of unity, Vandermonde/DFT matrices, circular convolution, and metrics -/

/-- The `n`-th `N`-th root of unity $\xi_N^n = \exp(2\pi i n / N)$. -/
noncomputable def xi (N : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ))

theorem xi_def (N : ℕ) (n : ℤ) :
    xi N n = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ)) := by
  unfold xi; rfl

@[simp]
theorem xi_zero (N : ℕ) : xi N 0 = 1 := by
  simp [xi]

/-- The $N \times M$ DFT/Vandermonde matrix $\mathbf{W}_N^M = [\xi_N^{-n m}]$. -/
noncomputable def wMat (N M : ℕ) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun n m ↦ xi N (-(n.val * m.val : ℤ))

theorem wMat_def (N M : ℕ) :
    wMat N M = Matrix.of fun n m ↦ xi N (-(n.val * m.val : ℤ)) := by
  unfold wMat; rfl

@[simp]
theorem wMat_apply (N M : ℕ) (n : Fin N) (m : Fin M) :
    wMat N M n m = xi N (-(n.val * m.val : ℤ)) := by
  unfold wMat; rfl

/-- The $N \times M$ scaled inverse-DFT Vandermonde matrix
$\mathbf{V}_N^M = \frac{1}{N}[\xi_N^{n m}]$. -/
noncomputable def vMat (N M : ℕ) : Matrix (Fin N) (Fin M) ℂ :=
  ((N : ℂ)⁻¹) • Matrix.of fun n m ↦ xi N (n.val * m.val : ℤ)

theorem vMat_def (N M : ℕ) :
    vMat N M = ((N : ℂ)⁻¹) • Matrix.of fun n m ↦ xi N (n.val * m.val : ℤ) := by
  unfold vMat; rfl

@[simp]
theorem vMat_apply (N M : ℕ) (n : Fin N) (m : Fin M) :
    vMat N M n m = (N : ℂ)⁻¹ * xi N (n.val * m.val : ℤ) := by
  unfold vMat; rfl

/-- The discrete Fourier transform $\widehat{\mathbf{g}} = \mathbf{W}_N^N \mathbf{g}$ of a finite
sequence $\mathbf{g} \in \mathbb{C}^N$. -/
noncomputable def dftVec {N : ℕ} (g : Fin N → ℂ) : Fin N → ℂ :=
  wMat N N *ᵥ g

theorem dftVec_def {N : ℕ} (g : Fin N → ℂ) : dftVec g = wMat N N *ᵥ g := by
  unfold dftVec; rfl

@[simp]
theorem dftVec_apply {N : ℕ} (g : Fin N → ℂ) (m : Fin N) :
    dftVec g m = ∑ n : Fin N, g n * xi N (-(n.val * m.val : ℤ)) := by
  simp [dftVec, Matrix.mulVec, dotProduct, wMat_apply, mul_comm]

/-- Circular convolution $(\mathbf{f} \circledast \mathbf{g})[n] =
\sum_{u=0}^{N-1} f[u] g[(n - u) \bmod N]$ realized as `Matrix.circulant f *ᵥ g`. -/
def circConv {N : ℕ} (f g : Fin N → ℂ) : Fin N → ℂ :=
  Matrix.circulant f *ᵥ g

theorem circConv_def {N : ℕ} (f g : Fin N → ℂ) :
    circConv f g = Matrix.circulant f *ᵥ g := by
  unfold circConv; rfl

@[simp]
theorem circConv_apply {N : ℕ} (f g : Fin N → ℂ) (n : Fin N) :
    circConv f g n = ∑ u : Fin N, f (n - u) * g u := by
  simp [circConv, Matrix.mulVec, dotProduct, Matrix.circulant_apply]

/-- The Gram matrix $\mathscr{G}(\mathbf{G}) = \mathbf{G}^{\mathsf{H}} \mathbf{G}$. -/
def gramMatrix {m n : Type*} [Fintype m] (G : Matrix m n ℂ) : Matrix n n ℂ :=
  Gᴴ * G

theorem gramMatrix_def {m n : Type*} [Fintype m] (G : Matrix m n ℂ) :
    gramMatrix G = Gᴴ * G := by
  unfold gramMatrix; rfl

@[simp]
theorem gramMatrix_apply {m n : Type*} [Fintype m] (G : Matrix m n ℂ) (i j : n) :
    gramMatrix G i j = ∑ k : m, star (G k i) * G k j := by
  simp [gramMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Mean-squared error $\mathscr{E}(\mathbf{x}, \mathbf{y}) =
\frac{1}{N} \sum_{n=0}^{N-1} |x[n] - y[n]|^2$. -/
noncomputable def mse {N : ℕ} (x y : Fin N → ℂ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, ‖x n - y n‖ ^ 2

theorem mse_def {N : ℕ} (x y : Fin N → ℂ) :
    mse x y = (N : ℝ)⁻¹ * ∑ n : Fin N, ‖x n - y n‖ ^ 2 := by
  unfold mse; rfl

/-- Peak signal-to-noise ratio $\mathsf{PSNR}(\mathbf{x}, \mathbf{y}) =
10 \log_{10}(\|\mathbf{x}\|_\infty^2 / \mathscr{E}(\mathbf{x}, \mathbf{y}))$ for `N > 0`. -/
noncomputable def psnr {N : ℕ} [NeZero N] (x y : Fin N → ℂ) : ℝ :=
  10 * Real.logb 10
    ((Finset.univ.sup' Finset.univ_nonempty fun n ↦ ‖x n‖ ^ 2) / mse x y)

theorem psnr_def {N : ℕ} [NeZero N] (x y : Fin N → ℂ) :
    psnr x y = 10 * Real.logb 10
      ((Finset.univ.sup' Finset.univ_nonempty fun n ↦ ‖x n‖ ^ 2) / mse x y) := by
  unfold psnr; rfl

/-! ### 2. Continuous-time ToF image formation, Laplace transform, and Fourier series -/

/-- Effective ToF kernel $\varphi_{\mathbf{r}} = p_{\mathbf{r}} \ast \psi_{\mathbf{r}}$ as the
continuous convolution of the emitted pulse $p_{\mathbf{r}}$ and the instrument response function
$\psi_{\mathbf{r}}$. -/
noncomputable def irfKernel (p ψ : ℝ → ℂ) : ℝ → ℂ :=
  MeasureTheory.convolution p ψ (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume

theorem irfKernel_def (p ψ : ℝ → ℂ) :
    irfKernel p ψ =
      MeasureTheory.convolution p ψ (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume := by
  unfold irfKernel; rfl

/-- Continuous-time ToF signal $g_{\mathbf{r}}(t) = (s_{\mathbf{r}} \ast \varphi_{\mathbf{r}})(t)
= \sum_{k=0}^{K-1} \Gamma_{\mathbf{r}}[k] \varphi_{\mathbf{r}}(t - \tau_{\mathbf{r}}[k])$. -/
def srfSignal {K : ℕ} (Γ : Fin K → ℂ) (τs : Fin K → ℝ) (φ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ k : Fin K, Γ k * φ (t - τs k)

theorem srfSignal_def {K : ℕ} (Γ : Fin K → ℂ) (τs : Fin K → ℝ) (φ : ℝ → ℂ) (t : ℝ) :
    srfSignal Γ τs φ t = ∑ k : Fin K, Γ k * φ (t - τs k) := by
  unfold srfSignal; rfl

/-- Uniform discrete ToF sample at index $n \in \mathbb{Z}$ with sampling period $T$. -/
def tofSamples {K : ℕ} (Γ : Fin K → ℂ) (τs : Fin K → ℝ) (φ : ℝ → ℂ) (T : ℝ) (n : ℤ) : ℂ :=
  srfSignal Γ τs φ ((n : ℝ) * T)

theorem tofSamples_def {K : ℕ} (Γ : Fin K → ℂ) (τs : Fin K → ℝ) (φ : ℝ → ℂ) (T : ℝ) (n : ℤ) :
    tofSamples Γ τs φ T n = ∑ k : Fin K, Γ k * φ ((n : ℝ) * T - τs k) := by
  unfold tofSamples srfSignal; rfl

/-- Finite vector of $N$ uniform ToF samples $g_{\mathbf{r}}[n]$ for $n \in \mathrm{Fin}\, N$. -/
def tofSampleVec {K : ℕ} (N : ℕ) (Γ : Fin K → ℂ) (τs : Fin K → ℝ) (φ : ℝ → ℂ) (T : ℝ) :
    Fin N → ℂ :=
  fun n ↦ tofSamples Γ τs φ T n.val

theorem tofSampleVec_def {K : ℕ} (N : ℕ) (Γ : Fin K → ℂ) (τs : Fin K → ℝ) (φ : ℝ → ℂ)
    (T : ℝ) :
    tofSampleVec N Γ τs φ T = fun n ↦ tofSamples Γ τs φ T n.val := by
  unfold tofSampleVec; rfl

@[simp]
theorem tofSampleVec_apply {K : ℕ} (N : ℕ) (Γ : Fin K → ℂ) (τs : Fin K → ℝ) (φ : ℝ → ℂ)
    (T : ℝ) (n : Fin N) :
    tofSampleVec N Γ τs φ T n = ∑ k : Fin K, Γ k * φ ((n.val : ℝ) * T - τs k) := by
  unfold tofSampleVec tofSamples srfSignal; rfl

/-- Time-reversed kernel $\overline{\varphi}_{\mathbf{r}}(t) = \varphi_{\mathbf{r}}(-t)$. -/
def reflectKernel (φ : ℝ → ℂ) (t : ℝ) : ℂ := φ (-t)

theorem reflectKernel_def (φ : ℝ → ℂ) (t : ℝ) : reflectKernel φ t = φ (-t) := by
  unfold reflectKernel; rfl

@[simp]
theorem reflectKernel_apply (φ : ℝ → ℂ) (t : ℝ) : reflectKernel φ t = φ (-t) := by
  unfold reflectKernel; rfl

/-- One-sided Laplace transform $\mathcal{L}_g(s) = \int_0^\infty g(t) e^{-st} \, dt$. -/
noncomputable def laplaceTransform (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ici (0 : ℝ), g t * Complex.exp (-s * (t : ℂ))

theorem laplaceTransform_def (g : ℝ → ℂ) (s : ℂ) :
    laplaceTransform g s = ∫ t in Set.Ici (0 : ℝ), g t * Complex.exp (-s * (t : ℂ)) := by
  unfold laplaceTransform; rfl

/-- Continuous-time $\tau$-periodic Fourier series coefficient
$\breve{\varphi}_{\mathbf{r}}[m] = \frac{1}{\tau} \int_0^\tau \varphi_{\mathbf{r}}(t)
e^{-2\pi i m t / \tau} \, dt$, backed by Mathlib's `fourierCoeffOn`. -/
noncomputable def fourierSeriesCoeff {τ : ℝ} (hτ : 0 < τ) (φ : ℝ → ℂ) (m : ℤ) : ℂ :=
  fourierCoeffOn hτ φ m

theorem fourierSeriesCoeff_def {τ : ℝ} (hτ : 0 < τ) (φ : ℝ → ℂ) (m : ℤ) :
    fourierSeriesCoeff hτ φ m = fourierCoeffOn hτ φ m := by
  unfold fourierSeriesCoeff; rfl

/-- Bandlimited $\tau$-periodic kernel of bandwidth $L$: continuous, $\tau$-periodic, and
$\breve{\varphi}[m] = 0$ for all $|m| > L$. -/
def HasBandlimitedFourierSeries {τ : ℝ} (hτ : 0 < τ) (φ : ℝ → ℂ) (L : ℕ) : Prop :=
  Continuous φ ∧ (∀ t : ℝ, φ (t + τ) = φ t) ∧
    ∀ m : ℤ, (L : ℤ) < |m| → fourierSeriesCoeff hτ φ m = 0

theorem hasBandlimitedFourierSeries_iff {τ : ℝ} (hτ : 0 < τ) (φ : ℝ → ℂ) (L : ℕ) :
    HasBandlimitedFourierSeries hτ φ L ↔
      Continuous φ ∧ (∀ t : ℝ, φ (t + τ) = φ t) ∧
        ∀ m : ℤ, (L : ℤ) < |m| → fourierSeriesCoeff hτ φ m = 0 := by
  unfold HasBandlimitedFourierSeries; rfl

/-- One-sided (analytic) $N$-truncated Fourier spectrum: continuous, $\tau$-periodic, and all
Fourier coefficients outside $\{0, \dots, N - 1\}$ vanish. -/
def HasOneSidedFourierSeries {τ : ℝ} (hτ : 0 < τ) (φ : ℝ → ℂ) (N : ℕ) : Prop :=
  Continuous φ ∧ (∀ t : ℝ, φ (t + τ) = φ t) ∧
    ∀ m : ℤ, (m < 0 ∨ (N : ℤ) ≤ m) → fourierSeriesCoeff hτ φ m = 0

theorem hasOneSidedFourierSeries_iff {τ : ℝ} (hτ : 0 < τ) (φ : ℝ → ℂ) (N : ℕ) :
    HasOneSidedFourierSeries hτ φ N ↔
      Continuous φ ∧ (∀ t : ℝ, φ (t + τ) = φ t) ∧
        ∀ m : ℤ, (m < 0 ∨ (N : ℤ) ≤ m) → fourierSeriesCoeff hτ φ m = 0 := by
  unfold HasOneSidedFourierSeries; rfl

/-! ### 3. Strang–Fix exponential-polynomial reproduction and moments -/

/-- Generalized Strang–Fix exponential-polynomial reproduction on $\mathbb{R}$:
$t^h e^{-\nu_m t / T} = \sum_{n \in \mathbb{Z}} \mu_{m,n,h} \overline{\varphi}(t - nT)$
with summable integer-shift family for every $(m, h, t)$. -/
def HasExpPolyReprod (φ : ℝ → ℂ) (T : ℝ) {M H : ℕ} (ν : Fin M → ℂ)
    (μ : Fin M → ℤ → Fin H → ℂ) : Prop :=
  ∀ (m : Fin M) (h : Fin H) (t : ℝ),
    HasSum (fun n : ℤ ↦ μ m n h * reflectKernel φ (t - (n : ℝ) * T))
      ((t : ℂ) ^ h.val * Complex.exp (-ν m * (t : ℂ) / (T : ℂ)))

theorem hasExpPolyReprod_iff (φ : ℝ → ℂ) (T : ℝ) {M H : ℕ} (ν : Fin M → ℂ)
    (μ : Fin M → ℤ → Fin H → ℂ) :
    HasExpPolyReprod φ T ν μ ↔
      ∀ (m : Fin M) (h : Fin H) (t : ℝ),
        HasSum (fun n : ℤ ↦ μ m n h * reflectKernel φ (t - (n : ℝ) * T))
          ((t : ℂ) ^ h.val * Complex.exp (-ν m * (t : ℂ) / (T : ℂ))) := by
  unfold HasExpPolyReprod; rfl

/-- Finite-sum exponential reproduction on $[0, \tau)$ (`lemma:moment decomposition`):
$e^{-\nu_m t / T} = \sum_{n=0}^{N-1} \mu_{m,n} \overline{\varphi}(t - nT)$ for $t \in [0, \tau)$.
-/
def HasFiniteExpReprod (φ : ℝ → ℂ) (T τ : ℝ) {M N : ℕ} (ν : Fin M → ℂ)
    (μ : Matrix (Fin M) (Fin N) ℂ) : Prop :=
  ∀ (m : Fin M) (t : ℝ), t ∈ Set.Ico 0 τ →
    Complex.exp (-ν m * (t : ℂ) / (T : ℂ)) =
      ∑ n : Fin N, μ m n * reflectKernel φ (t - (n.val : ℝ) * T)

theorem hasFiniteExpReprod_iff (φ : ℝ → ℂ) (T τ : ℝ) {M N : ℕ} (ν : Fin M → ℂ)
    (μ : Matrix (Fin M) (Fin N) ℂ) :
    HasFiniteExpReprod φ T τ ν μ ↔
      ∀ (m : Fin M) (t : ℝ), t ∈ Set.Ico 0 τ →
        Complex.exp (-ν m * (t : ℂ) / (T : ℂ)) =
          ∑ n : Fin N, μ m n * reflectKernel φ (t - (n.val : ℝ) * T) := by
  unfold HasFiniteExpReprod; rfl

/-- Generalized Laplace Strang–Fix conditions `\eqref{eq:Strang-Fix conditions}`:
$\partial_\nu^{(h)} \mathcal{L}_\varphi(\nu_m) \ne 0$ and
$\partial_\nu^{(h)} \mathcal{L}_\varphi(\nu_m + 2\pi i l / T) = 0$ for $l \ne 0$. -/
def SatisfiesStrangFixLaplace (φ : ℝ → ℂ) (T : ℝ) {M : ℕ} (H : ℕ) (ν : Fin M → ℂ) : Prop :=
  ∀ (m : Fin M) (h : Fin H),
    iteratedDeriv h.val (laplaceTransform φ) (ν m) ≠ 0 ∧
      ∀ l : ℤ, l ≠ 0 →
        iteratedDeriv h.val (laplaceTransform φ)
          (ν m + 2 * Real.pi * Complex.I * (l : ℂ) / (T : ℂ)) = 0

theorem satisfiesStrangFixLaplace_iff (φ : ℝ → ℂ) (T : ℝ) {M : ℕ} (H : ℕ) (ν : Fin M → ℂ) :
    SatisfiesStrangFixLaplace φ T H ν ↔
      ∀ (m : Fin M) (h : Fin H),
        iteratedDeriv h.val (laplaceTransform φ) (ν m) ≠ 0 ∧
          ∀ l : ℤ, l ≠ 0 →
            iteratedDeriv h.val (laplaceTransform φ)
              (ν m + 2 * Real.pi * Complex.I * (l : ℂ) / (T : ℂ)) = 0 := by
  unfold SatisfiesStrangFixLaplace; rfl

/-- Exponential moments $y_{\mathbf{r}}[m] = \sum_{n=0}^{N-1} \mu_{m,n} g_{\mathbf{r}}[n]$. -/
def expMoments {M N : ℕ} (μ : Matrix (Fin M) (Fin N) ℂ) (g : Fin N → ℂ) : Fin M → ℂ :=
  μ *ᵥ g

theorem expMoments_def {M N : ℕ} (μ : Matrix (Fin M) (Fin N) ℂ) (g : Fin N → ℂ) :
    expMoments μ g = μ *ᵥ g := by
  unfold expMoments; rfl

@[simp]
theorem expMoments_apply {M N : ℕ} (μ : Matrix (Fin M) (Fin N) ℂ) (g : Fin N → ℂ) (m : Fin M) :
    expMoments μ g m = ∑ n : Fin N, μ m n * g n := by
  unfold expMoments; rfl

/-! ### 4. Rational Dirichlet spike model and Prony filters -/

/-- Delay nodes $u_k = \exp(-2\pi i \tau_{\mathbf{r}}[k] / \tau)$. -/
noncomputable def pronyNodes {K : ℕ} (τ : ℝ) (τs : Fin K → ℝ) : Fin K → ℂ :=
  fun k ↦ Complex.exp (-2 * Real.pi * Complex.I * (τs k : ℂ) / (τ : ℂ))

theorem pronyNodes_def {K : ℕ} (τ : ℝ) (τs : Fin K → ℝ) :
    pronyNodes τ τs =
      fun k ↦ Complex.exp (-2 * Real.pi * Complex.I * (τs k : ℂ) / (τ : ℂ)) := by
  unfold pronyNodes; rfl

@[simp]
theorem pronyNodes_apply {K : ℕ} (τ : ℝ) (τs : Fin K → ℝ) (k : Fin K) :
    pronyNodes τ τs k = Complex.exp (-2 * Real.pi * Complex.I * (τs k : ℂ) / (τ : ℂ)) := by
  unfold pronyNodes; rfl

/-- Laurent filter evaluation $\mathsf{H}_{\mathbf{r}}(z) = \sum_{l=0}^K h[l] z^{-l}$. -/
noncomputable def pronyFilterEval {K : ℕ} (h : Fin (K + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ l : Fin (K + 1), h l * z ^ (-(l.val : ℤ))

theorem pronyFilterEval_def {K : ℕ} (h : Fin (K + 1) → ℂ) (z : ℂ) :
    pronyFilterEval h z = ∑ l : Fin (K + 1), h l * z ^ (-(l.val : ℤ)) := by
  unfold pronyFilterEval; rfl

/-- Denominator polynomial $\mathsf{Q}_{\mathbf{r}}(z) = \prod_{k=0}^{K-1} (1 - u_k z) \in P_K$. -/
noncomputable def qPolyOfNodes {K : ℕ} (u : Fin K → ℂ) : ℂ[X] :=
  ∏ k : Fin K, (1 - Polynomial.C (u k) * Polynomial.X)

theorem qPolyOfNodes_def {K : ℕ} (u : Fin K → ℂ) :
    qPolyOfNodes u = ∏ k : Fin K, (1 - Polynomial.C (u k) * Polynomial.X) := by
  unfold qPolyOfNodes; rfl

/-- Numerator polynomial $\mathsf{P}_{\mathbf{r}}(z) =
\frac{1}{N} \sum_{k=0}^{K-1} \Gamma[k](1 - u_k^N) \prod_{j \ne k} (1 - u_j z) \in P_{K-1}$. -/
noncomputable def pPolyOfNodes {K : ℕ} (N : ℕ) (Γ u : Fin K → ℂ) : ℂ[X] :=
  ((N : ℂ)⁻¹) • ∑ k : Fin K,
    Polynomial.C (Γ k * (1 - u k ^ N)) *
      ∏ j ∈ Finset.univ.erase k, (1 - Polynomial.C (u j) * Polynomial.X)

theorem pPolyOfNodes_def {K : ℕ} (N : ℕ) (Γ u : Fin K → ℂ) :
    pPolyOfNodes N Γ u = ((N : ℂ)⁻¹) • ∑ k : Fin K,
      Polynomial.C (Γ k * (1 - u k ^ N)) *
        ∏ j ∈ Finset.univ.erase k, (1 - Polynomial.C (u j) * Polynomial.X) := by
  unfold pPolyOfNodes; rfl

/-- Unmodulated rational spike signal $d_{\mathbf{r}}[n] =
\frac{1}{N} \sum_{k=0}^{K-1} \frac{\Gamma[k](1 - u_k^N)}{1 - u_k \xi_N^n}$
from `\eqref{eq:circ model}`. -/
noncomputable def rationalSpikeModel {K : ℕ} (N : ℕ) (Γ u : Fin K → ℂ) (n : Fin N) : ℂ :=
  (N : ℂ)⁻¹ * ∑ k : Fin K, Γ k * (1 - u k ^ N) / (1 - u k * xi N n.val)

theorem rationalSpikeModel_def {K : ℕ} (N : ℕ) (Γ u : Fin K → ℂ) (n : Fin N) :
    rationalSpikeModel N Γ u n =
      (N : ℂ)⁻¹ * ∑ k : Fin K, Γ k * (1 - u k ^ N) / (1 - u k * xi N n.val) := by
  unfold rationalSpikeModel; rfl

/-- Frequency-centered rational spike signal
$d_{\mathbf{r}}^{(M)}[n] = \xi_N^{-Mn} \cdot \frac{1}{N} \sum_{k=0}^{K-1}
\frac{\Gamma[k] u_k^{-M} (1 - u_k^N)}{1 - u_k \xi_N^n}$ over symmetric DFT modes
$\{-M, \dots, N - 1 - M\}$. -/
noncomputable def modulatedRationalSpikeModel {K : ℕ} (N : ℕ) (M : ℤ) (Γ u : Fin K → ℂ)
    (n : Fin N) : ℂ :=
  xi N (-M * (n.val : ℤ)) *
    ((N : ℂ)⁻¹ * ∑ k : Fin K, Γ k * u k ^ (-M) * (1 - u k ^ N) / (1 - u k * xi N n.val))

theorem modulatedRationalSpikeModel_def {K : ℕ} (N : ℕ) (M : ℤ) (Γ u : Fin K → ℂ)
    (n : Fin N) :
    modulatedRationalSpikeModel N M Γ u n = xi N (-M * (n.val : ℤ)) *
      ((N : ℂ)⁻¹ * ∑ k : Fin K, Γ k * u k ^ (-M) * (1 - u k ^ N) / (1 - u k * xi N n.val)) := by
  unfold modulatedRationalSpikeModel; rfl

/-- Evaluation of polynomial coefficient vector $\mathbf{c} \in \mathbb{C}^d$ at $z \in \mathbb{C}$.
-/
def evalPolyVec {d : ℕ} (c : Fin d → ℂ) (z : ℂ) : ℂ :=
  ∑ k : Fin d, c k * z ^ k.val

theorem evalPolyVec_def {d : ℕ} (c : Fin d → ℂ) (z : ℂ) :
    evalPolyVec c z = ∑ k : Fin d, c k * z ^ k.val := by
  unfold evalPolyVec; rfl

@[simp]
theorem evalPolyVec_apply {d : ℕ} (c : Fin d → ℂ) (z : ℂ) :
    evalPolyVec c z = ∑ k : Fin d, c k * z ^ k.val := by
  unfold evalPolyVec; rfl

/-! ### 5. Section 4 alternating minimization, KKT system, and parameter estimates -/

/-- Blind deconvolution data-fidelity objective $\|\mathbf{g}_{\mathbf{r}} -
\boldsymbol{\varphi} \circledast \mathbf{d}\|_2^2$. -/
noncomputable def globalObjective {N : ℕ} (g φ d : Fin N → ℂ) : ℝ :=
  ∑ m : Fin N, ‖g m - circConv φ d m‖ ^ 2

theorem globalObjective_def {N : ℕ} (g φ d : Fin N → ℂ) :
    globalObjective g φ d = ∑ m : Fin N, ‖g m - circConv φ d m‖ ^ 2 := by
  unfold globalObjective; rfl

/-- Initial least-squares spike estimate $\mathbf{d}_{\mathbf{r}}^{[0]} =
\mathscr{G}(\mathbf{T}_{\varphi})^{-1} \mathbf{T}_{\varphi}^{\mathsf{H}}
\mathbf{g}_{\mathbf{r}}$. -/
noncomputable def p1InitialEstimate {N : ℕ} (φ g : Fin N → ℂ) : Fin N → ℂ :=
  (gramMatrix (Matrix.circulant φ))⁻¹ *ᵥ ((Matrix.circulant φ)ᴴ *ᵥ g)

theorem p1InitialEstimate_def {N : ℕ} (φ g : Fin N → ℂ) :
    p1InitialEstimate φ g =
      (gramMatrix (Matrix.circulant φ))⁻¹ *ᵥ ((Matrix.circulant φ)ᴴ *ᵥ g) := by
  unfold p1InitialEstimate; rfl

/-- P1 linearization residue $\mathbf{u}_{\mathbf{r}} =
\mathbf{g}_{\mathbf{r}} - \mathbf{T}_\varphi \mathbf{d}_{\mathbf{r}}^{[0]}$. -/
noncomputable def p1Residual {N : ℕ} (φ g d0 : Fin N → ℂ) : Fin N → ℂ :=
  g - Matrix.circulant φ *ᵥ d0

theorem p1Residual_def {N : ℕ} (φ g d0 : Fin N → ℂ) :
    p1Residual φ g d0 = g - Matrix.circulant φ *ᵥ d0 := by
  unfold p1Residual; rfl

@[simp]
theorem p1Residual_apply {N : ℕ} (φ g d0 : Fin N → ℂ) (m : Fin N) :
    p1Residual φ g d0 m = g m - (Matrix.circulant φ *ᵥ d0) m := by
  unfold p1Residual; rfl

/-- Inverse diagonal weighting matrix $\mathbf{R}_{\mathbf{r}}^{[j]} =
\mathrm{diag}(\mathbf{V}_N^{K+1} \mathbf{q}_{\mathbf{r}}^{[j]})^{-1}$. -/
noncomputable def invDiagMat {N K : ℕ} (q : Fin (K + 1) → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ ((vMat N (K + 1) *ᵥ q) n)⁻¹

theorem invDiagMat_def {N K : ℕ} (q : Fin (K + 1) → ℂ) :
    invDiagMat q = Matrix.diagonal fun n ↦ ((vMat N (K + 1) *ᵥ q) n)⁻¹ := by
  unfold invDiagMat; rfl

@[simp]
theorem invDiagMat_apply {N K : ℕ} (q : Fin (K + 1) → ℂ) (i j : Fin N) :
    invDiagMat q i j = if i = j then ((vMat N (K + 1) *ᵥ q) i)⁻¹ else 0 := by
  unfold invDiagMat; simp [Matrix.diagonal_apply]

/-- Matrix $\mathbf{A}_{\mathbf{r}}^{[j]} =
\mathbf{T}_\varphi \mathbf{R}_{\mathbf{r}}^{[j]} \mathrm{diag}(\mathbf{d}_{\mathbf{r}}^{[0]})
\mathbf{V}_N^{K+1}$. -/
noncomputable def p1MatA {N K : ℕ} (φ d0 : Fin N → ℂ) (q : Fin (K + 1) → ℂ) :
    Matrix (Fin N) (Fin (K + 1)) ℂ :=
  Matrix.circulant φ * invDiagMat q * Matrix.diagonal d0 * vMat N (K + 1)

theorem p1MatA_def {N K : ℕ} (φ d0 : Fin N → ℂ) (q : Fin (K + 1) → ℂ) :
    p1MatA φ d0 q =
      Matrix.circulant φ * invDiagMat q * Matrix.diagonal d0 * vMat N (K + 1) := by
  unfold p1MatA; rfl

/-- Matrix $\mathbf{B}_{\mathbf{r}}^{[j]} =
\mathbf{T}_\varphi \mathbf{R}_{\mathbf{r}}^{[j]} \mathbf{V}_N^K$. -/
noncomputable def p1MatB {N K : ℕ} (φ : Fin N → ℂ) (q : Fin (K + 1) → ℂ) :
    Matrix (Fin N) (Fin K) ℂ :=
  Matrix.circulant φ * invDiagMat q * vMat N K

theorem p1MatB_def {N K : ℕ} (φ : Fin N → ℂ) (q : Fin (K + 1) → ℂ) :
    p1MatB φ q = Matrix.circulant φ * invDiagMat q * vMat N K := by
  unfold p1MatB; rfl

/-- Combined P1 design matrix $\mathbf{C}_{\mathbf{r}}^{[j]} =
[-\mathbf{A}_{\mathbf{r}}^{[j]},\; \mathbf{B}_{\mathbf{r}}^{[j]}]$. -/
noncomputable def p1MatC {N K : ℕ} (φ d0 : Fin N → ℂ) (q : Fin (K + 1) → ℂ) :
    Matrix (Fin N) (Fin (K + 1) ⊕ Fin K) ℂ :=
  Matrix.fromCols (-p1MatA φ d0 q) (p1MatB φ q)

theorem p1MatC_def {N K : ℕ} (φ d0 : Fin N → ℂ) (q : Fin (K + 1) → ℂ) :
    p1MatC φ d0 q = Matrix.fromCols (-p1MatA φ d0 q) (p1MatB φ q) := by
  unfold p1MatC; rfl

@[simp]
theorem p1MatC_inl {N K : ℕ} (φ d0 : Fin N → ℂ) (q : Fin (K + 1) → ℂ)
    (i : Fin N) (j : Fin (K + 1)) :
    p1MatC φ d0 q i (Sum.inl j) = -p1MatA φ d0 q i j := by
  unfold p1MatC; simp

@[simp]
theorem p1MatC_inr {N K : ℕ} (φ d0 : Fin N → ℂ) (q : Fin (K + 1) → ℂ)
    (i : Fin N) (j : Fin K) :
    p1MatC φ d0 q i (Sum.inr j) = p1MatB φ q i j := by
  unfold p1MatC; simp

/-- KKT saddle-point block matrix
$\begin{bmatrix} \mathscr{G}(\mathbf{C}) & \mathbf{X}_0 \\ \mathbf{X}_0^{\mathsf{H}} & 0
\end{bmatrix}$ from `\eqref{eq:optimal solution}`. -/
def kktMatrix {m n : Type*} [Fintype m]
    (C : Matrix m n ℂ) (x0 : n → ℂ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
  Matrix.fromBlocks (gramMatrix C) (Matrix.of fun i (_ : Unit) ↦ x0 i)
    (Matrix.of fun (_ : Unit) j ↦ star (x0 j)) 0

theorem kktMatrix_def {m n : Type*} [Fintype m]
    (C : Matrix m n ℂ) (x0 : n → ℂ) :
    kktMatrix C x0 =
      Matrix.fromBlocks (gramMatrix C) (Matrix.of fun i (_ : Unit) ↦ x0 i)
        (Matrix.of fun (_ : Unit) j ↦ star (x0 j)) 0 := by
  unfold kktMatrix; rfl

/-- Right-hand side vector $\begin{bmatrix} \mathbf{C}^{\mathsf{H}} \mathbf{u} \\ 1 \end{bmatrix}$
of `\eqref{eq:optimal solution}`. -/
def kktRhs {m n : Type*} [Fintype m] (C : Matrix m n ℂ) (u : m → ℂ) : n ⊕ Unit → ℂ :=
  Sum.elim (Cᴴ *ᵥ u) (fun _ ↦ 1)

theorem kktRhs_def {m n : Type*} [Fintype m] (C : Matrix m n ℂ) (u : m → ℂ) :
    kktRhs C u = Sum.elim (Cᴴ *ᵥ u) (fun _ ↦ 1) := by
  unfold kktRhs; rfl

@[simp]
theorem kktRhs_inl {m n : Type*} [Fintype m] (C : Matrix m n ℂ) (u : m → ℂ) (i : n) :
    kktRhs C u (Sum.inl i) = (Cᴴ *ᵥ u) i := by
  unfold kktRhs; rfl

@[simp]
theorem kktRhs_inr {m n : Type*} [Fintype m] (C : Matrix m n ℂ) (u : m → ℂ) (u' : Unit) :
    kktRhs C u (Sum.inr u') = 1 := by
  unfold kktRhs; rfl

/-- Circle normalization integral $\frac{1}{2\pi} \int_0^{2\pi}
(\mathsf{Q}_0(e^{-i\theta}))^* \mathsf{Q}_1(e^{-i\theta}) \, d\theta$ from
`\eqref{eq:normalization}`. -/
noncomputable def parsevalInner {d : ℕ} (q0 q1 : Fin d → ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    star (evalPolyVec q0 (Complex.exp (-Complex.I * (θ : ℂ)))) *
      evalPolyVec q1 (Complex.exp (-Complex.I * (θ : ℂ)))

theorem parsevalInner_def {d : ℕ} (q0 q1 : Fin d → ℂ) :
    parsevalInner q0 q1 = (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      star (evalPolyVec q0 (Complex.exp (-Complex.I * (θ : ℂ)))) *
        evalPolyVec q1 (Complex.exp (-Complex.I * (θ : ℂ))) := by
  unfold parsevalInner; rfl

/-- Residue amplitude formula `\eqref{eq:parameter estimates}`:
$\Gamma_{\mathbf{r}}[k] = -\frac{N u_k \mathsf{P}_{\mathbf{r}}(u_k^{-1})}
{(1 - u_k^N) \mathsf{Q}_{\mathbf{r}}'(u_k^{-1})}$. -/
noncomputable def residueAmplitude (N : ℕ) (P Q : ℂ[X]) (u : ℂ) : ℂ :=
  -(N : ℂ) * u * P.eval u⁻¹ / ((1 - u ^ N) * (Polynomial.derivative Q).eval u⁻¹)

theorem residueAmplitude_def (N : ℕ) (P Q : ℂ[X]) (u : ℂ) :
    residueAmplitude N P Q u =
      -(N : ℂ) * u * P.eval u⁻¹ / ((1 - u ^ N) * (Polynomial.derivative Q).eval u⁻¹) := by
  unfold residueAmplitude; rfl

/-- P2 least-squares kernel update `\eqref{eq:opt phi}`:
$\boldsymbol{\varphi}_{\mathbf{r}} = \mathscr{G}(\mathbf{T}_{\mathbf{d}})^{-1}
\mathbf{T}_{\mathbf{d}}^{\mathsf{H}} \mathbf{g}_{\mathbf{r}}$. -/
noncomputable def p2LeastSquaresUpdate {N : ℕ} (d g : Fin N → ℂ) : Fin N → ℂ :=
  (gramMatrix (Matrix.circulant d))⁻¹ *ᵥ ((Matrix.circulant d)ᴴ *ᵥ g)

theorem p2LeastSquaresUpdate_def {N : ℕ} (d g : Fin N → ℂ) :
    p2LeastSquaresUpdate d g =
      (gramMatrix (Matrix.circulant d))⁻¹ *ᵥ ((Matrix.circulant d)ᴴ *ᵥ g) := by
  unfold p2LeastSquaresUpdate; rfl

/-- Random-phase kernel initialization `\eqref{eq:ini}`:
$\boldsymbol{\varphi}^{[0]} = \mathrm{Re}(\mathbf{V}_N^N
\mathrm{diag}(e^{i\mathbf{w}}) \mathbf{W}_N^N \mathbf{g}_{\mathbf{r}})$. -/
noncomputable def initKernelEstimate {N : ℕ} (w : Fin N → ℝ) (g : Fin N → ℂ) : Fin N → ℝ :=
  fun n ↦ (vMat N N *ᵥ ((Matrix.diagonal fun k ↦ Complex.exp (Complex.I * (w k : ℂ))) *ᵥ
    (wMat N N *ᵥ g))) n |>.re

theorem initKernelEstimate_def {N : ℕ} (w : Fin N → ℝ) (g : Fin N → ℂ) :
    initKernelEstimate w g =
      fun n ↦ (vMat N N *ᵥ ((Matrix.diagonal fun k ↦ Complex.exp (Complex.I * (w k : ℂ))) *ᵥ
        (wMat N N *ᵥ g))) n |>.re := by
  unfold initKernelEstimate; rfl

/-- Algorithm 1 stopping criterion `\eqref{eq:stopping criterion}`:
$\|\mathbf{g}_{\mathbf{r}} - \boldsymbol{\varphi} \circledast \mathbf{d}\|_2 \le \sigma$. -/
def stoppingCriterion {N : ℕ} (g φ d : Fin N → ℂ) (σ : ℝ) : Prop :=
  Real.sqrt (globalObjective g φ d) ≤ σ

theorem stoppingCriterion_iff {N : ℕ} (g φ d : Fin N → ℂ) (σ : ℝ) :
    stoppingCriterion g φ d σ ↔ Real.sqrt (globalObjective g φ d) ≤ σ := by
  unfold stoppingCriterion; rfl

end Papers.arxiv_2411_00893

namespace NumericalAnalysis

open scoped BigOperators Matrix Polynomial

/-- Exponential moment sequence `y(m) = ∑ k, w k * (u k)^m` of Prony nodes `u` and weights `w`. -/
@[expose] def pronyMoment {R : Type*} [CommSemiring R] {K : ℕ}
    (u w : Fin K → R) (m : ℕ) : R :=
  ∑ k : Fin K, w k * u k ^ m

theorem pronyMoment_def {R : Type*} [CommSemiring R] {K : ℕ}
    (u w : Fin K → R) (m : ℕ) :
    pronyMoment u w m = ∑ k : Fin K, w k * u k ^ m := rfl

/-- Monic Prony annihilating polynomial `∏ k, (X - C (u k))`. -/
@[expose] noncomputable def pronyPoly {R : Type*} [CommRing R] {K : ℕ}
    (u : Fin K → R) : Polynomial R :=
  ∏ k : Fin K, (Polynomial.X - Polynomial.C (u k))

theorem pronyPoly_def {R : Type*} [CommRing R] {K : ℕ} (u : Fin K → R) :
    pronyPoly u = ∏ k : Fin K, (Polynomial.X - Polynomial.C (u k)) := rfl

theorem monic_pronyPoly {R : Type*} [CommRing R] {K : ℕ} (u : Fin K → R) :
    (pronyPoly u).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (u k)

theorem natDegree_pronyPoly {R : Type*} [CommRing R] [Nontrivial R] {K : ℕ}
    (u : Fin K → R) : (pronyPoly u).natDegree = K := by
  rw [pronyPoly_def, Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦
    Polynomial.monic_X_sub_C (u k)]
  simp

theorem degree_pronyPoly {R : Type*} [CommRing R] [Nontrivial R] {K : ℕ}
    (u : Fin K → R) : (pronyPoly u).degree = K := by
  rw [Polynomial.degree_eq_natDegree (monic_pronyPoly u).ne_zero, natDegree_pronyPoly]

@[simp]
theorem coeff_pronyPoly_self {R : Type*} [CommRing R] {K : ℕ} (u : Fin K → R) :
    (pronyPoly u).coeff K = 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · simpa only [natDegree_pronyPoly u] using (monic_pronyPoly u).coeff_natDegree

theorem eval_pronyPoly {R : Type*} [CommRing R] {K : ℕ} (u : Fin K → R) (z : R) :
    (pronyPoly u).eval z = ∏ k : Fin K, (z - u k) := by
  simp [pronyPoly_def, Polynomial.eval_prod]

theorem eval_pronyPoly_node {R : Type*} [CommRing R] {K : ℕ}
    (u : Fin K → R) (k : Fin K) :
    (pronyPoly u).eval (u k) = 0 := by
  rw [eval_pronyPoly]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (u k))

theorem isRoot_pronyPoly_iff {R : Type*} [CommRing R] [IsDomain R] {K : ℕ}
    (u : Fin K → R) (z : R) :
    (pronyPoly u).IsRoot z ↔ ∃ k : Fin K, z = u k := by
  simp [Polynomial.IsRoot, eval_pronyPoly, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- Lower `K` coefficients of `pronyPoly u`. -/
@[expose] noncomputable def pronyCoeffVec {R : Type*} [CommRing R] {K : ℕ}
    (u : Fin K → R) : Fin K → R :=
  fun j ↦ (pronyPoly u).coeff j.val

theorem pronyPoly_eq_X_pow_add_sum {R : Type*} [CommRing R] {K : ℕ} (u : Fin K → R) :
    pronyPoly u =
      Polynomial.X ^ K + ∑ k : Fin K, Polynomial.C (pronyCoeffVec u k) * Polynomial.X ^ k.val := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hdeg : (pronyPoly u).natDegree < K + 1 := by rw [natDegree_pronyPoly]; omega
    conv_lhs => rw [Polynomial.as_sum_range' (pronyPoly u) (K + 1) hdeg]
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [Finset.sum_range_succ, coeff_pronyPoly_self, map_one, one_mul, add_comm,
      ← Fin.sum_univ_eq_sum_range]
    rfl

/-- `K × K` Hankel matrix `H_{r, s} = y (r + s)`. -/
@[expose] def hankelMatrix {R : Type*} (K : ℕ) (y : ℕ → R) : Matrix (Fin K) (Fin K) R :=
  Matrix.of fun r s ↦ y (r.val + s.val)

@[simp]
theorem hankelMatrix_apply {R : Type*} (K : ℕ) (y : ℕ → R) (r s : Fin K) :
    hankelMatrix K y r s = y (r.val + s.val) := rfl

/-- Tail moment vector `r ↦ y (K + r)`. -/
@[expose] def hankelTailVec {R : Type*} (K : ℕ) (y : ℕ → R) : Fin K → R :=
  fun r ↦ y (K + r.val)

@[simp]
theorem hankelTailVec_apply {R : Type*} (K : ℕ) (y : ℕ → R) (r : Fin K) :
    hankelTailVec K y r = y (K + r.val) := rfl

/-- Initial moment vector `r ↦ y r`. -/
@[expose] def hankelInitVec {R : Type*} (K : ℕ) (y : ℕ → R) : Fin K → R :=
  fun r ↦ y r.val

@[simp]
theorem hankelInitVec_apply {R : Type*} (K : ℕ) (y : ℕ → R) (r : Fin K) :
    hankelInitVec K y r = y r.val := rfl

/-- Prony annihilation recurrence for exponential moments. -/
theorem sum_pronyPoly_coeff_mul_pronyMoment {R : Type*} [CommRing R] {K : ℕ}
    (u w : Fin K → R) (s : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (pronyPoly u).coeff j * pronyMoment u w (j + s) = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · simp_rw [pronyMoment_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hfac :
        ∑ j ∈ Finset.range (K + 1), (pronyPoly u).coeff j * (w k * u k ^ (j + s)) =
          w k * u k ^ s * ∑ j ∈ Finset.range (K + 1), (pronyPoly u).coeff j * u k ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]
      ring
    rw [hfac, ← Polynomial.eval_eq_sum_range' (by rw [natDegree_pronyPoly]; omega),
      eval_pronyPoly_node, mul_zero]

/-- Hankel linear system satisfied by `pronyCoeffVec u`. -/
theorem hankelMatrix_mulVec_pronyCoeffVec {R : Type*} [CommRing R] {K : ℕ}
    (u w : Fin K → R) :
    hankelMatrix K (pronyMoment u w) *ᵥ pronyCoeffVec u =
      -hankelTailVec K (pronyMoment u w) := by
  ext r
  have hsum := sum_pronyPoly_coeff_mul_pronyMoment u w r.val
  rw [Finset.sum_range_succ, coeff_pronyPoly_self, one_mul, ← Fin.sum_univ_eq_sum_range] at hsum
  have hmul :
      (hankelMatrix K (pronyMoment u w) *ᵥ pronyCoeffVec u) r =
        ∑ s : Fin K, (pronyPoly u).coeff s.val * pronyMoment u w (s.val + r.val) := by
    simp only [Matrix.mulVec, dotProduct, hankelMatrix_apply, pronyCoeffVec]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.add_comm r.val s.val, mul_comm]
  rw [Pi.neg_apply, hankelTailVec_apply, hmul]
  exact eq_neg_of_add_eq_zero_left hsum

/-- Transposed Vandermonde representation of the initial Prony moments. -/
theorem vandermonde_transpose_mulVec_weights {R : Type*} [CommRing R] {K : ℕ}
    (u w : Fin K → R) :
    (Matrix.vandermonde u)ᵀ *ᵥ w = hankelInitVec K (pronyMoment u w) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
    hankelInitVec_apply, pronyMoment_def]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Symmetric Vandermonde–diagonal factorization of the Prony Hankel matrix. -/
private theorem hankelMatrix_pronyMoment_eq {R : Type*} [CommRing R] {K : ℕ}
    (u w : Fin K → R) :
    hankelMatrix K (pronyMoment u w) =
      (Matrix.vandermonde u)ᵀ * Matrix.diagonal w * Matrix.vandermonde u := by
  ext r s
  rw [hankelMatrix_apply, pronyMoment_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply,
    Matrix.vandermonde_apply, pow_add]
  ring

/-- Invertibility characterization of the Prony Hankel matrix over a field. -/
theorem isUnit_hankelMatrix_pronyMoment_iff {F : Type*} [Field F] {K : ℕ}
    (u w : Fin K → F) :
    IsUnit (hankelMatrix K (pronyMoment u w)) ↔ Function.Injective u ∧ ∀ k, w k ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, hankelMatrix_pronyMoment_eq, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal, isUnit_iff_ne_zero]
  simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const,
    Matrix.det_vandermonde_ne_zero_iff]
  tauto

/-- Closed-form Hankel recovery of `pronyCoeffVec u`. -/
theorem neg_inv_hankelMatrix_mulVec_pronyMoment {F : Type*} [Field F] {K : ℕ}
    {u w : Fin K → F} (hu : Function.Injective u) (hw : ∀ k, w k ≠ 0) :
    -(hankelMatrix K (pronyMoment u w))⁻¹ *ᵥ hankelTailVec K (pronyMoment u w) =
      pronyCoeffVec u := by
  have hdet : IsUnit (hankelMatrix K (pronyMoment u w)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_hankelMatrix_pronyMoment_iff u w).mpr ⟨hu, hw⟩)
  calc
    -(hankelMatrix K (pronyMoment u w))⁻¹ *ᵥ hankelTailVec K (pronyMoment u w)
        = (hankelMatrix K (pronyMoment u w))⁻¹ *ᵥ -hankelTailVec K (pronyMoment u w) := by
          rw [Matrix.neg_mulVec, Matrix.mulVec_neg]
    _ = (hankelMatrix K (pronyMoment u w))⁻¹ *ᵥ
          (hankelMatrix K (pronyMoment u w) *ᵥ pronyCoeffVec u) := by
        rw [hankelMatrix_mulVec_pronyCoeffVec]
    _ = ((hankelMatrix K (pronyMoment u w))⁻¹ * hankelMatrix K (pronyMoment u w)) *ᵥ
          pronyCoeffVec u := by
        rw [Matrix.mulVec_mulVec]
    _ = pronyCoeffVec u := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Conversive `2 * K`-moment reconstruction from a Hankel solution `p'` and its roots `u'`. -/
theorem pronyMoment_eq_of_hankel_mulVec {F : Type*} [Field F] {K : ℕ}
    {y : ℕ → F} {p' u' : Fin K → F}
    (hh : hankelMatrix K y *ᵥ p' = -hankelTailVec K y)
    (hpoly : Polynomial.X ^ K + ∑ k : Fin K, Polynomial.C (p' k) * Polynomial.X ^ k.val =
      pronyPoly u')
    (hu' : Function.Injective u') {m : ℕ} (hm : m < 2 * K) :
    pronyMoment u' (((Matrix.vandermonde u')ᵀ)⁻¹ *ᵥ hankelInitVec K y) m = y m := by
  let w' := ((Matrix.vandermonde u')ᵀ)⁻¹ *ᵥ hankelInitVec K y
  have hcoeff : p' = pronyCoeffVec u' := by
    ext j
    have hcj := congrArg (fun P : Polynomial F ↦ P.coeff j.val) hpoly
    have hlt : j.val ≠ K := Nat.ne_of_lt j.isLt
    have hsum :
        (∑ k : Fin K, Polynomial.C (p' k) * Polynomial.X ^ k.val).coeff j.val = p' j := by
      have hmap :
          (∑ k : Fin K, Polynomial.C (p' k) * Polynomial.X ^ k.val).coeff j.val =
            ∑ k : Fin K, (Polynomial.C (p' k) * Polynomial.X ^ k.val).coeff j.val :=
        map_sum (Polynomial.lcoeff F j.val)
          (fun k : Fin K ↦ Polynomial.C (p' k) * Polynomial.X ^ k.val) Finset.univ
      rw [hmap, Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        have : j.val ≠ b.val := fun h ↦ hb (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, hlt, ↓reduceIte, zero_add, hsum] at hcj
    exact hcj
  have hV_det : IsUnit ((Matrix.vandermonde u')ᵀ).det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hu'
  have hinit : ∀ r : Fin K, pronyMoment u' w' r.val = y r.val := fun r ↦ by
    have hmul : (Matrix.vandermonde u')ᵀ *ᵥ w' = hankelInitVec K y := by
      dsimp only [w']
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hV_det, Matrix.one_mulVec]
    have hreq := congrFun ((vandermonde_transpose_mulVec_weights u' w').symm.trans hmul) r
    simpa only [hankelInitVec_apply] using hreq
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hmK : m < K
    · exact hinit ⟨m, hmK⟩
    · have hrlt : m - K < K := by omega
      let r : Fin K := ⟨m - K, hrlt⟩
      have hm_eq : K + r.val = m := by dsimp only [r]; omega
      have hrec_y := congrFun hh r
      have hrec_w := congrFun (hankelMatrix_mulVec_pronyCoeffVec u' w') r
      simp only [Matrix.mulVec, dotProduct, hankelMatrix_apply, Pi.neg_apply,
        hankelTailVec_apply, hm_eq] at hrec_y hrec_w
      have hsum_eq :
          ∑ s : Fin K, pronyMoment u' w' (r.val + s.val) * pronyCoeffVec u' s =
            ∑ s : Fin K, y (r.val + s.val) * p' s := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hcoeff, ih (r.val + s.val) (by dsimp only [r]; omega) (by dsimp only [r]; omega)]
      have hneg : -pronyMoment u' w' m = -y m := by
        rw [← hrec_w, ← hrec_y, hsum_eq]
      exact neg_inj.mp hneg

end NumericalAnalysis

