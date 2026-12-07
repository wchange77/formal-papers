module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Waida, Kimihiro Yamazaki, Atsushi
   Tokuhisa, Mutsuyo Wada, Yuichiro Wada, "Investigating Self-Supervised Image Denoising with
   Denaturation", arXiv:2405.01124 (v1), https://arxiv.org/abs/2405.01124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic

/-!
# Core Definitions for Self-Supervised Image Denoising with Denaturation

Formalizes the mathematical setting, assumptions, time-aware denoising objectives,
Lipschitz hypothesis class, Denatured-Noise2Noise (DN2N) losses, and synthetic Expt. 1
constructions from Hiroki Waida, Kimihiro Yamazaki, Atsushi Tokuhisa, Mutsuyo Wada,
and Yuichiro Wada, *"Investigating Self-Supervised Image Denoising with Denaturation"*
(`arXiv:2405.01124v1`, CC BY 4.0).

## Main declarations

- `Papers.arxiv_2405_01124.denaturationDataAssumption`: Assumption 1 ((A), (B), (C)).
- `Papers.arxiv_2405_01124.populationTimeAwareLoss`,
  `Papers.arxiv_2405_01124.IsPopulationRiskMinimizer`,
  `Papers.arxiv_2405_01124.empiricalTimeAwareLoss`: Equations (2) and (4).
- `Papers.arxiv_2405_01124.lipschitzModelClass`,
  `Papers.arxiv_2405_01124.IsEmpiricalRiskMinimizer`,
  `Papers.arxiv_2405_01124.ermPrediction`,
  `Papers.arxiv_2405_01124.approximationError`,
  `Papers.arxiv_2405_01124.denaturationGap`,
  `Papers.arxiv_2405_01124.uniformLossRadius`,
  `Papers.arxiv_2405_01124.sharpUniformLossRadius`: Section 4.2 ERM definitions on
  `EuclideanSpace.unitCube`.
- `Papers.arxiv_2405_01124.dn2nTransformedPopulationLoss`,
  `Papers.arxiv_2405_01124.dn2nTransformedEmpiricalLoss`,
  `Papers.arxiv_2405_01124.dn2nAveragingPopulationLoss`,
  `Papers.arxiv_2405_01124.dn2nAveragingEmpiricalLoss`,
  `Papers.arxiv_2405_01124.dn2nTotalEmpiricalLoss`,
  `Papers.arxiv_2405_01124.dn2nPrediction`: Section 5 DN2N objectives and estimator.
- `Papers.arxiv_2405_01124.toySlowSpeed`, `Papers.arxiv_2405_01124.toyFastSpeed`,
  `Papers.arxiv_2405_01124.toyCleanRegion`, `Papers.arxiv_2405_01124.toyCleanImage`,
  `Papers.arxiv_2405_01124.poissonGaussianNoiseMeasure`: Section 6.1.1 toy datasets and noise.

## Source correspondence

- Section 2.1 (`subsec:problem setting`) & Section 4.1 (`sec:theoretical analysis`):
  `denaturationDataAssumption` (`assumption:assumptions`).
- Section 3.1 (`eq:time-aware denoising model`): `populationTimeAwareLoss`,
  `IsPopulationRiskMinimizer`.
- Section 4.2 (`eq:empirical time-aware loss`, `thm:non-asymptotic theory`):
  `EuclideanSpace.unitCube`, `lipschitzModelClass`, `empiricalTimeAwareLoss`,
  `IsEmpiricalRiskMinimizer`, `ermPrediction`, `approximationError`, `denaturationGap`,
  `uniformLossRadius`, `sharpUniformLossRadius`.
- Section 5 (`eq:empirical risk`, `eq: prediction formula`):
  `dn2nTransformedPopulationLoss`, `dn2nTransformedEmpiricalLoss`,
  `dn2nAveragingPopulationLoss`, `dn2nAveragingEmpiricalLoss`, `dn2nTotalEmpiricalLoss`,
  `dn2nPrediction`.
- Section 6.1.1 (`eq: denatured image at time t`, `eq: definition of denaturing speed`):
  `toySlowSpeed`, `toyFastSpeed`, `toyCleanRegion`, `toyCleanImage`, `poissonGaussianNoiseMeasure`.

## Formalization notes

None in this definitions module.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01124

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Domain, Time Intervals, and Canonical Euclidean Setting -/

section DomainDefs

/-- Every point of $U = [0, 1]^d$ has Euclidean norm at most $\sqrt{d}$. -/
theorem norm_le_sqrt_of_mem_unitCube {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ EuclideanSpace.unitCube d) : ‖u‖ ≤ √(d : ℝ) := by
  simpa [dist_zero_right] using
    EuclideanSpace.dist_le_sqrt_of_mem_unitCube hu (EuclideanSpace.zero_mem_unitCube d)

/-- The Euclidean-product norm $\sqrt{\|\bm{u}\|_2^2 + t^2}$ used in Theorem 1. -/
def spaceTimeNorm {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  √(‖u‖ ^ 2 + t ^ 2)

theorem spaceTimeNorm_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceTimeNorm u t = √(‖u‖ ^ 2 + t ^ 2) := by rfl

@[simp]
theorem spaceTimeNorm_nonneg {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ spaceTimeNorm u t := by exact Real.sqrt_nonneg _

theorem spaceTimeNorm_le_of_mem_unitCube {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ EuclideanSpace.unitCube d) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    spaceTimeNorm u t ≤ √((√(d : ℝ)) ^ 2 + 1) := by
  rw [spaceTimeNorm_def]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · have h1 := norm_le_sqrt_of_mem_unitCube hu
    nlinarith [norm_nonneg u]
  · nlinarith

end DomainDefs

/-! ### Assumption 1 and Population / Empirical Objectives -/

section AssumptionsAndLosses

/-- Fixed-design data conditions from Assumption 1 (`assumption:assumptions`):
- **(A)** $\bm{y}_t$ is `P`-integrable and $\mathbb{E}[\bm{y}_t \mid \bm{x}_0] = \phi_t(\bm{x}_0)$
  for all $t \in [0, T]$;
- **(B)** $t \mapsto \phi_t(\bm{x})$ is right-continuous at $t = 0$ (within $[0, T]$) for every
  $\bm{x}$;
- **(C)** for $t \ne t'$ in $[0, T]$, $\bm{y}_t$ and $\bm{y}_{t'}$ are independent (conditional
  on the fixed target $\bm{x}_0$). -/
def denaturationDataAssumption {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (T : ℝ) (y : Ω → ℝ → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ y ω t) P ∧ (∫ ω, y ω t ∂P) = φ x₀ t) ∧
  (∀ x : EuclideanSpace ℝ (Fin d), ContinuousWithinAt (φ x) (Ici 0) 0) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T, t ≠ t' →
    IndepFun (fun ω ↦ y ω t) (fun ω ↦ y ω t') P)

theorem denaturationDataAssumption_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (T : ℝ) (y : Ω → ℝ → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    denaturationDataAssumption P T y φ x₀ =
      ((∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ y ω t) P ∧ (∫ ω, y ω t ∂P) = φ x₀ t) ∧
       (∀ x : EuclideanSpace ℝ (Fin d), ContinuousWithinAt (φ x) (Ici 0) 0) ∧
       (∀ t ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T, t ≠ t' →
         IndepFun (fun ω ↦ y ω t) (fun ω ↦ y ω t') P)) := by rfl

/-- The population time-aware denoising loss of Equation (2) (`eq:time-aware denoising model`):
$\mathbb{E}_{\bm{y}, \tau}[\|f(\bm{y}_0, \tau) - \bm{y}_\tau\|_2^2 \mid \bm{x}_0]$. -/
def populationTimeAwareLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (y : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, ‖f (y ω 0) (τ ω) - y ω (τ ω)‖ ^ 2 ∂P

theorem populationTimeAwareLoss_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (y : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    populationTimeAwareLoss P y τ f =
      ∫ ω, ‖f (y ω 0) (τ ω) - y ω (τ ω)‖ ^ 2 ∂P := by rfl

/-- A measurable model $f^*$ minimizes the extended `[0, ∞]` population $L^2$ risk over all
jointly measurable maps $\mathbb{R}^d \times [0, T] \to \mathbb{R}^d$ (with respect to the Borel
$\sigma$-algebra). Using `lintegral` avoids Bochner-integral totalization to `0` on non-$L^2$
competitors. -/
def IsPopulationRiskMinimizer {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (y : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℝ)
    (fStar : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Measurable (Function.uncurry fStar) ∧
  ∀ f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d),
    Measurable (Function.uncurry f) →
    (∫⁻ ω, ENNReal.ofReal (‖fStar (y ω 0) (τ ω) - y ω (τ ω)‖ ^ 2) ∂P) ≤
      ∫⁻ ω, ENNReal.ofReal (‖f (y ω 0) (τ ω) - y ω (τ ω)‖ ^ 2) ∂P

theorem isPopulationRiskMinimizer_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (y : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℝ)
    (fStar : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsPopulationRiskMinimizer P y τ fStar =
      (Measurable (Function.uncurry fStar) ∧
       ∀ f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d),
         Measurable (Function.uncurry f) →
         (∫⁻ ω, ENNReal.ofReal (‖fStar (y ω 0) (τ ω) - y ω (τ ω)‖ ^ 2) ∂P) ≤
           ∫⁻ ω, ENNReal.ofReal (‖f (y ω 0) (τ ω) - y ω (τ ω)‖ ^ 2) ∂P) := by rfl

/-- Empirical time-aware denoising loss of Equation (4) (`eq:empirical time-aware loss`):
$(MN)^{-1} \sum_{j=1}^M \sum_{i=1}^N \|f(\bm{y}_{0,j}, \tau_i) - \bm{y}_{\tau_i, j}\|_2^2$. -/
def empiricalTimeAwareLoss {d M N : ℕ}
    (y0 : Fin M → EuclideanSpace ℝ (Fin d))
    (τ : Fin N → ℝ)
    (yτ : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((M : ℝ) * (N : ℝ))⁻¹ * ∑ j : Fin M, ∑ i : Fin N, ‖f (y0 j) (τ i) - yτ j i‖ ^ 2

theorem empiricalTimeAwareLoss_def {d M N : ℕ}
    (y0 : Fin M → EuclideanSpace ℝ (Fin d))
    (τ : Fin N → ℝ)
    (yτ : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    empiricalTimeAwareLoss y0 τ yτ f =
      ((M : ℝ) * (N : ℝ))⁻¹ * ∑ j : Fin M, ∑ i : Fin N, ‖f (y0 j) (τ i) - yτ j i‖ ^ 2 := by rfl

/-- The coordinatewise $L$-Lipschitz pointed model class $\mathcal{F}$ on $U \times [0, 1]$ from
Theorem 1 (`thm:non-asymptotic theory`): $f(\bm{0}, 0) = \bm{0}$ and
$|f_k(\bm{u}_1, t_1) - f_k(\bm{u}_2, t_2)| \le
L \sqrt{\|\bm{u}_1 - \bm{u}_2\|_2^2 + |t_1 - t_2|^2}$. -/
def lipschitzModelClass (d : ℕ) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :=
  {f | f 0 0 = 0 ∧ ∀ k : Fin d, ∀ u₁ ∈ EuclideanSpace.unitCube d, ∀ u₂ ∈ EuclideanSpace.unitCube d,
    ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
    |f u₁ t₁ k - f u₂ t₂ k| ≤ L * √(‖u₁ - u₂‖ ^ 2 + |t₁ - t₂| ^ 2)}

theorem lipschitzModelClass_def (d : ℕ) (L : ℝ) :
    lipschitzModelClass d L =
      {f | f 0 0 = 0 ∧ ∀ k : Fin d, ∀ u₁ ∈ EuclideanSpace.unitCube d,
        ∀ u₂ ∈ EuclideanSpace.unitCube d, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        |f u₁ t₁ k - f u₂ t₂ k| ≤ L * √(‖u₁ - u₂‖ ^ 2 + |t₁ - t₂| ^ 2)} := by rfl

@[simp]
theorem zero_mem_lipschitzModelClass {d : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) ∈ lipschitzModelClass d L := by
  refine ⟨rfl, fun k _ _ _ _ _ _ _ _ ↦ ?_⟩
  simp only [Pi.zero_apply, PiLp.zero_apply, sub_self, abs_zero]
  exact mul_nonneg hL (Real.sqrt_nonneg _)

/-- Predicate that `fHat` minimizes `empiricalTimeAwareLoss y0 τ yτ` over
`lipschitzModelClass d L`. -/
def IsEmpiricalRiskMinimizer {d M N : ℕ} (L : ℝ)
    (y0 : Fin M → EuclideanSpace ℝ (Fin d)) (τ : Fin N → ℝ)
    (yτ : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (fHat : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  fHat ∈ lipschitzModelClass d L ∧
  ∀ f ∈ lipschitzModelClass d L,
    empiricalTimeAwareLoss y0 τ yτ fHat ≤ empiricalTimeAwareLoss y0 τ yτ f

theorem isEmpiricalRiskMinimizer_def {d M N : ℕ} (L : ℝ)
    (y0 : Fin M → EuclideanSpace ℝ (Fin d)) (τ : Fin N → ℝ)
    (yτ : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (fHat : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsEmpiricalRiskMinimizer L y0 τ yτ fHat =
      (fHat ∈ lipschitzModelClass d L ∧
       ∀ f ∈ lipschitzModelClass d L,
         empiricalTimeAwareLoss y0 τ yτ fHat ≤ empiricalTimeAwareLoss y0 τ yτ f) := by rfl

/-- The ERM clean-image prediction
$\widehat{\bm{x}}_0 = M^{-1} \sum_{j=1}^M \widehat{f}(\bm{y}_{0,j}, 0)$. -/
def ermPrediction {d M : ℕ}
    (y0 : Fin M → EuclideanSpace ℝ (Fin d))
    (fHat : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (M : ℝ)⁻¹ • ∑ j : Fin M, fHat (y0 j) 0

theorem ermPrediction_def {d M : ℕ}
    (y0 : Fin M → EuclideanSpace ℝ (Fin d))
    (fHat : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    ermPrediction y0 fHat = (M : ℝ)⁻¹ • ∑ j : Fin M, fHat (y0 j) 0 := by rfl

/-- Approximation error
$E_{\mathcal{F}} = \inf_{f^* \in \mathcal{F}}
\mathbb{E}[\|f^*(\bm{y}_0, \tau) - \bm{y}_\tau\|_2^2]$. -/
def approximationError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (y : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℝ) (L : ℝ) : ℝ :=
  sInf ((fun f ↦ populationTimeAwareLoss P y τ f) '' lipschitzModelClass d L)

theorem approximationError_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (y : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℝ) (L : ℝ) :
    approximationError P y τ L =
      sInf ((fun f ↦ populationTimeAwareLoss P y τ f) '' lipschitzModelClass d L) := by rfl

/-- Denaturation gap $G_\phi = \|\mathbb{E}_\tau[\phi_\tau(\bm{x}_0)] - \bm{x}_0\|_2^2$. -/
def denaturationGap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (τ : Ω → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖(∫ ω, φ x₀ (τ ω) ∂P) - x₀‖ ^ 2

theorem denaturationGap_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (τ : Ω → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    denaturationGap P φ τ x₀ = ‖(∫ ω, φ x₀ (τ ω) ∂P) - x₀‖ ^ 2 := by rfl

/-- Stated squared loss bound $B = (L \sqrt{B_1^2 + 1} + B_2)^2$ from Theorem 1 and the proof of
Lemma 1 (`lem:uniform boundedness`). -/
def uniformLossRadius (L B₁ B₂ : ℝ) : ℝ :=
  (L * √(B₁ ^ 2 + 1) + B₂) ^ 2

theorem uniformLossRadius_def (L B₁ B₂ : ℝ) :
    uniformLossRadius L B₁ B₂ = (L * √(B₁ ^ 2 + 1) + B₂) ^ 2 := by rfl

/-- Sharp squared loss bound $B_{\mathrm{sharp}} = (L \sqrt{d(B_1^2 + 1)} + B_2)^2$ under
coordinatewise $L$-Lipschitzness on $[0, 1]^d \times [0, 1]$. -/
def sharpUniformLossRadius (d : ℕ) (L B₁ B₂ : ℝ) : ℝ :=
  (L * √((d : ℝ) * (B₁ ^ 2 + 1)) + B₂) ^ 2

theorem sharpUniformLossRadius_def (d : ℕ) (L B₁ B₂ : ℝ) :
    sharpUniformLossRadius d L B₁ B₂ = (L * √((d : ℝ) * (B₁ ^ 2 + 1)) + B₂) ^ 2 := by rfl

@[simp]
theorem sharpUniformLossRadius_nonneg (d : ℕ) (L B₁ B₂ : ℝ) :
    0 ≤ sharpUniformLossRadius d L B₁ B₂ := by exact sq_nonneg _

end AssumptionsAndLosses

/-! ### Section 5: Denatured-Noise2Noise (DN2N) Objectives and Prediction -/

section DN2N

/-- Transformed population loss $\mathcal{L}_D(f)$ of Section 5. -/
def dn2nTransformedPopulationLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (y : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℝ)
    (ε ε' : Ω → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, ‖f (y ω 0 + ε ω) (τ ω) - (y ω (τ ω) + ε' ω)‖ ^ 2 ∂P

theorem dn2nTransformedPopulationLoss_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (y : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℝ)
    (ε ε' : Ω → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    dn2nTransformedPopulationLoss P y τ ε ε' f =
      ∫ ω, ‖f (y ω 0 + ε ω) (τ ω) - (y ω (τ ω) + ε' ω)‖ ^ 2 ∂P := by rfl

/-- Transformed empirical loss $\widehat{\mathcal{L}}_D(f)$ of Equation (5)
(`eq:empirical risk`). -/
def dn2nTransformedEmpiricalLoss {d L_tr M N : ℕ}
    (y0 : Fin M → EuclideanSpace ℝ (Fin d)) (τ : Fin N → ℝ)
    (yτ : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ε ε' : Fin L_tr → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((L_tr : ℝ) * (M : ℝ) * (N : ℝ))⁻¹ *
    ∑ k : Fin L_tr, ∑ j : Fin M, ∑ i : Fin N,
      ‖f (y0 j + ε k) (τ i) - (yτ j i + ε' k)‖ ^ 2

theorem dn2nTransformedEmpiricalLoss_def {d L_tr M N : ℕ}
    (y0 : Fin M → EuclideanSpace ℝ (Fin d)) (τ : Fin N → ℝ)
    (yτ : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ε ε' : Fin L_tr → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    dn2nTransformedEmpiricalLoss y0 τ yτ ε ε' f =
      ((L_tr : ℝ) * (M : ℝ) * (N : ℝ))⁻¹ *
        ∑ k : Fin L_tr, ∑ j : Fin M, ∑ i : Fin N,
          ‖f (y0 j + ε k) (τ i) - (yτ j i + ε' k)‖ ^ 2 := by rfl

/-- Averaging population loss $\mathcal{L}_A(f)$ of Section 5. -/
def dn2nAveragingPopulationLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d M N : ℕ} (y0 : Fin M → Ω → EuclideanSpace ℝ (Fin d))
    (τ : Fin N → Ω → ℝ) (yτ : Fin M → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ε ε' : Ω → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, (M : ℝ)⁻¹ * ∑ j : Fin M,
    ‖(N : ℝ)⁻¹ • ∑ i : Fin N, f (y0 j ω + ε ω) (τ i ω) -
      (N : ℝ)⁻¹ • ∑ i : Fin N, (yτ j i ω + ε' ω)‖ ^ 2 ∂P

theorem dn2nAveragingPopulationLoss_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d M N : ℕ} (y0 : Fin M → Ω → EuclideanSpace ℝ (Fin d))
    (τ : Fin N → Ω → ℝ) (yτ : Fin M → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ε ε' : Ω → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    dn2nAveragingPopulationLoss P y0 τ yτ ε ε' f =
      ∫ ω, (M : ℝ)⁻¹ * ∑ j : Fin M,
        ‖(N : ℝ)⁻¹ • ∑ i : Fin N, f (y0 j ω + ε ω) (τ i ω) -
          (N : ℝ)⁻¹ • ∑ i : Fin N, (yτ j i ω + ε' ω)‖ ^ 2 ∂P := by rfl

/-- Averaging empirical loss $\widehat{\mathcal{L}}_A(f)$ of Section 5. -/
def dn2nAveragingEmpiricalLoss {d L_tr M N : ℕ}
    (y0 : Fin M → EuclideanSpace ℝ (Fin d)) (τ : Fin N → ℝ)
    (yτ : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ε ε' : Fin L_tr → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((L_tr : ℝ) * (M : ℝ))⁻¹ * ∑ k : Fin L_tr, ∑ j : Fin M,
    ‖(N : ℝ)⁻¹ • ∑ i : Fin N, f (y0 j + ε k) (τ i) -
      (N : ℝ)⁻¹ • ∑ i : Fin N, (yτ j i + ε' k)‖ ^ 2

theorem dn2nAveragingEmpiricalLoss_def {d L_tr M N : ℕ}
    (y0 : Fin M → EuclideanSpace ℝ (Fin d)) (τ : Fin N → ℝ)
    (yτ : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ε ε' : Fin L_tr → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    dn2nAveragingEmpiricalLoss y0 τ yτ ε ε' f =
      ((L_tr : ℝ) * (M : ℝ))⁻¹ * ∑ k : Fin L_tr, ∑ j : Fin M,
        ‖(N : ℝ)⁻¹ • ∑ i : Fin N, f (y0 j + ε k) (τ i) -
          (N : ℝ)⁻¹ • ∑ i : Fin N, (yτ j i + ε' k)‖ ^ 2 := by rfl

/-- Total regularized DN2N empirical loss
$\widehat{\mathcal{L}}_T(f) =
\widehat{\mathcal{L}}_D(f) + \frac{\mu}{L M N} \widehat{\mathcal{L}}_A(f)$. -/
def dn2nTotalEmpiricalLoss {d L_tr M N : ℕ} (μ : ℝ)
    (y0 : Fin M → EuclideanSpace ℝ (Fin d)) (τ : Fin N → ℝ)
    (yτ : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ε ε' : Fin L_tr → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  dn2nTransformedEmpiricalLoss y0 τ yτ ε ε' f +
    (μ / ((L_tr : ℝ) * (M : ℝ) * (N : ℝ))) * dn2nAveragingEmpiricalLoss y0 τ yτ ε ε' f

theorem dn2nTotalEmpiricalLoss_def {d L_tr M N : ℕ} (μ : ℝ)
    (y0 : Fin M → EuclideanSpace ℝ (Fin d)) (τ : Fin N → ℝ)
    (yτ : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ε ε' : Fin L_tr → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    dn2nTotalEmpiricalLoss μ y0 τ yτ ε ε' f =
      dn2nTransformedEmpiricalLoss y0 τ yτ ε ε' f +
        (μ / ((L_tr : ℝ) * (M : ℝ) * (N : ℝ))) *
          dn2nAveragingEmpiricalLoss y0 τ yτ ε ε' f := by rfl

/-- DN2N prediction formula of Equation (6) (`eq: prediction formula`):
$\widehat{x}_0 =
\frac{1}{KM} \sum_{i=1}^K \sum_{j=1}^M \widehat{f}(\bm{y}_{0,j} + \bm{\varepsilon}_i, 0)$. -/
def dn2nPrediction {d K M : ℕ}
    (y0 : Fin M → EuclideanSpace ℝ (Fin d)) (ε : Fin K → EuclideanSpace ℝ (Fin d))
    (fHat : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((K : ℝ) * (M : ℝ))⁻¹ • ∑ i : Fin K, ∑ j : Fin M, fHat (y0 j + ε i) 0

theorem dn2nPrediction_def {d K M : ℕ}
    (y0 : Fin M → EuclideanSpace ℝ (Fin d)) (ε : Fin K → EuclideanSpace ℝ (Fin d))
    (fHat : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    dn2nPrediction y0 ε fHat =
      ((K : ℝ) * (M : ℝ))⁻¹ • ∑ i : Fin K, ∑ j : Fin M, fHat (y0 j + ε i) 0 := by rfl

end DN2N

/-! ### Section 6.1.1: Expt. 1 Toy Datasets and Poisson-Gaussian Noise Model -/

section ToyDataset

/-- Slow denaturation speed $q_i$ for $\mathcal{D}_1^{\mathrm{toy}}$ in Equation (8). -/
def toySlowSpeed (N i : ℕ) : ℝ :=
  Real.log (√(i : ℝ) * (√(Real.exp 1) - Real.exp 1) / (N : ℝ) + Real.exp 1)

theorem toySlowSpeed_def (N i : ℕ) :
    toySlowSpeed N i =
      Real.log (√(i : ℝ) * (√(Real.exp 1) - Real.exp 1) / (N : ℝ) + Real.exp 1) := by rfl

/-- Fast denaturation speed $q_i$ for $\mathcal{D}_2^{\mathrm{toy}}$ in Equation (8). -/
def toyFastSpeed (N i : ℕ) : ℝ :=
  Real.exp (-((i : ℝ) ^ (1.1 : ℝ) * Real.log 2 / (N : ℝ)))

theorem toyFastSpeed_def (N i : ℕ) :
    toyFastSpeed N i =
      Real.exp (-((i : ℝ) ^ (1.1 : ℝ) * Real.log 2 / (N : ℝ))) := by rfl

@[simp]
theorem toySlowSpeed_zero (N : ℕ) : toySlowSpeed N 0 = 1 := by
  simp [toySlowSpeed, Real.log_exp]

@[simp]
theorem toyFastSpeed_zero (N : ℕ) : toyFastSpeed N 0 = 1 := by
  simp [toyFastSpeed, Real.zero_rpow (by norm_num : (1.1 : ℝ) ≠ 0)]

/-- Elliptical foreground region $\mathcal{R}_i \subseteq \mathbb{N}^2$ of Equation (7) for
$\ell = 192$. -/
def toyCleanRegion (q : ℝ) : Set (ℕ × ℕ) :=
  {p | (((p.1 : ℝ) - 97) ^ 2 / q ^ 2) + (((p.2 : ℝ) - 97) ^ 2) ≤ (3 / 4 * (192 / 2 : ℝ)) ^ 2}

theorem toyCleanRegion_def (q : ℝ) :
    toyCleanRegion q =
      {p | (((p.1 : ℝ) - 97) ^ 2 / q ^ 2) + (((p.2 : ℝ) - 97) ^ 2) ≤
        (3 / 4 * (192 / 2 : ℝ)) ^ 2} := by rfl

/-- Toy grayscale pixel intensity $x_i(a, b) \in \{75, 175\}$ of Section 6.1.1. -/
def toyCleanImage (q : ℝ) (a b : ℕ) : ℝ :=
  let _ := Classical.propDecidable
  if (a, b) ∈ toyCleanRegion q then 175 else 75

theorem toyCleanImage_def (q : ℝ) (a b : ℕ) :
    toyCleanImage q a b =
      let _ := Classical.propDecidable
      if (a, b) ∈ toyCleanRegion q then 175 else 75 := by rfl

/-- Single-pixel Poisson-Gaussian noise law of Section 6.1.1: $\lambda^{-1} z + \delta$ with
$z \sim \mathrm{Po}(\lambda x)$ and $\delta \sim \mathcal{N}(0, \sigma^2)$. -/
def poissonGaussianNoiseMeasure (lam : ℝ≥0) (x σ : ℝ≥0) : Measure ℝ :=
  ((poissonMeasure (lam * x)).map (fun z : ℕ ↦ (lam : ℝ)⁻¹ * (z : ℝ))).conv
    (gaussianReal 0 (σ ^ 2))

theorem poissonGaussianNoiseMeasure_def (lam : ℝ≥0) (x σ : ℝ≥0) :
    poissonGaussianNoiseMeasure lam x σ =
      ((poissonMeasure (lam * x)).map (fun z : ℕ ↦ (lam : ℝ)⁻¹ * (z : ℝ))).conv
        (gaussianReal 0 (σ ^ 2)) := by rfl

end ToyDataset

end Papers.arxiv_2405_01124
