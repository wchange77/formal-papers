module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.MEstimator.LogDensityStein
public import PaperLib.Statistics.HighDimensional.MEstimator.NonlinearSystem
public import PaperLib.Statistics.HighDimensional.MEstimator.SmoothedDerivatives
public import PaperLib.Statistics.Whitening.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Core Definitions for Unregularized M-Estimator Risk Estimation and Adaptive Tuning

Defines the standing loss, noise, and scale-tuning assumptions (`AsLoss`, `AsNoise`, `AsTuning`),
high-dimensional linear-model data laws and estimators (`iidNoiseMeasure`, `linearModelDataLaw`,
`jacobianTrace`, `mEstimatorResidScore`, `mEstimatorVTrace`, `outOfSampleRisk`,
`estOutOfSampleRisk`), logarithmic tuning grid `logGrid`, and the `pseudoHuberLoss` witness
function.

## Main declarations

- `Papers.arxiv_2312_13257.psiSupNorm`, `Papers.arxiv_2312_13257.AsLoss`,
  `Papers.arxiv_2312_13257.AsNoise`, `Papers.arxiv_2312_13257.AsTuning`.
- `Papers.arxiv_2312_13257.iidNoiseMeasure`, `Papers.arxiv_2312_13257.linearModelDataLaw`,
  `Papers.arxiv_2312_13257.linearModelY`, `Papers.arxiv_2312_13257.jacobianTrace`,
  `Papers.arxiv_2312_13257.mEstimatorResidScore`,
  `Papers.arxiv_2312_13257.mEstimatorVTrace`, `Papers.arxiv_2312_13257.outOfSampleRisk`,
  `Papers.arxiv_2312_13257.estOutOfSampleRisk`.
- `Papers.arxiv_2312_13257.logGrid`,
  `Papers.arxiv_2312_13257.pseudoHuberLoss`.

## Source correspondence

`main.tex` (`arXiv:2312.13257`): lines 493–590, 700–786, 842–852.

## Formalization notes

None in this module (the positive-definiteness condition on `Σ` is formalized in `Invariance.lean`,
`ErrataWitness.lean`, and `README.md`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2312_13257

/-! ### 1. Standing Assumptions (`as:loss`, `as:noise`, `as:tuning`) -/

section Assumptions

/-- Uniform supremum norm `‖deriv ρ‖_∞ = ⨆ x : ℝ, |deriv ρ x|` of the score function `deriv ρ`. -/
def psiSupNorm (ρ : ℝ → ℝ) : ℝ :=
  ⨆ x : ℝ, |deriv ρ x|

theorem psiSupNorm_def (ρ : ℝ → ℝ) :
    psiSupNorm ρ = ⨆ x : ℝ, |deriv ρ x| := by rfl

/-- Nonnegativity of `psiSupNorm ρ`. -/
theorem psiSupNorm_nonneg (ρ : ℝ → ℝ) : 0 ≤ psiSupNorm ρ := by
  rw [psiSupNorm_def]
  exact Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Pointwise bound `|deriv ρ x| ≤ psiSupNorm ρ` when `deriv ρ` is bounded. -/
theorem abs_deriv_le_psiSupNorm {ρ : ℝ → ℝ} (hbdd : BddAbove (Set.range fun x : ℝ ↦ |deriv ρ x|))
    (x : ℝ) : |deriv ρ x| ≤ psiSupNorm ρ := by
  rw [psiSupNorm_def]
  exact le_ciSup hbdd x

/-- Positivity `0 < psiSupNorm ρ` for a convex differentiable loss uniquely minimized at `0`. -/
theorem psiSupNorm_pos_of_strictMinZero {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ρ)
    (hdiff : Differentiable ℝ ρ) (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ |deriv ρ x|)) : 0 < psiSupNorm ρ := by
  have hsl := ConvexOn.slope_le_deriv hconv (mem_univ 0) (mem_univ 1) zero_lt_one (hdiff 1)
  rw [slope_def_field, sub_zero, div_one] at hsl
  have hd1 : 0 < deriv ρ 1 := (sub_pos.2 (hmin 1 one_ne_zero)).trans_le hsl
  exact hd1.trans_le ((le_abs_self _).trans (abs_deriv_le_psiSupNorm hbdd 1))

/-- **Loss regularity assumption (`as:loss`, `main.tex:567-574`)**: `ρ` is convex and
differentiable on `ℝ`, uniquely minimized at `0`, with bounded `1`-Lipschitz score `ψ = deriv ρ`
(`‖ψ‖_lip = 1`) satisfying `∃ η > 0, ∀ᵐ x, η ≤ ψ(x)^2 / ‖ψ‖_∞^2 + ψ'(x)`. -/
structure AsLoss (ρ : ℝ → ℝ) : Prop where
  /-- `ρ` is convex on `ℝ`. -/
  convex : ConvexOn ℝ Set.univ ρ
  /-- `ρ` is differentiable everywhere on `ℝ`. -/
  differentiable : Differentiable ℝ ρ
  /-- `0` is the unique global minimizer of `ρ`. -/
  strictMinZero : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x
  /-- `deriv ρ` is uniformly bounded (`‖ψ‖_∞ < +∞`). -/
  bddDeriv : BddAbove (Set.range fun x : ℝ ↦ |deriv ρ x|)
  /-- `deriv ρ` is `1`-Lipschitz. -/
  lipschitzOne : LipschitzWith 1 (deriv ρ)
  /-- No Lipschitz constant smaller than `1` holds for `deriv ρ` (`‖ψ‖_lip = 1`). -/
  minLipOne : ∀ K : ℝ≥0, LipschitzWith K (deriv ρ) → 1 ≤ K
  /-- Curvature-plus-score lower bound `ψ(x)^2 / ‖ψ‖_∞^2 + ψ'(x) ≥ η > 0` Lebesgue-a.e. -/
  curvatureLowerBound : ∃ η : ℝ, 0 < η ∧
    ∀ᵐ x : ℝ ∂volume, η ≤ (deriv ρ x) ^ 2 / (psiSupNorm ρ) ^ 2 + deriv (deriv ρ) x

/-- Unfolding characterization of `AsLoss`. -/
theorem asLoss_iff {ρ : ℝ → ℝ} :
    AsLoss ρ ↔
      ConvexOn ℝ Set.univ ρ ∧ Differentiable ℝ ρ ∧ (∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x) ∧
      BddAbove (Set.range fun x : ℝ ↦ |deriv ρ x|) ∧ LipschitzWith 1 (deriv ρ) ∧
      (∀ K : ℝ≥0, LipschitzWith K (deriv ρ) → 1 ≤ K) ∧
      (∃ η : ℝ, 0 < η ∧
        ∀ᵐ x : ℝ ∂volume, η ≤ (deriv ρ x) ^ 2 / (psiSupNorm ρ) ^ 2 + deriv (deriv ρ) x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦
    ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Monotonicity of `deriv ρ` under `AsLoss ρ`. -/
theorem AsLoss.monotone_deriv {ρ : ℝ → ℝ} (hρ : AsLoss ρ) : Monotone (deriv ρ) :=
  monotone_deriv_of_convexOn_differentiable hρ.convex hρ.differentiable

/-- Strict positivity of `psiSupNorm ρ` under `AsLoss ρ`. -/
theorem AsLoss.psiSupNorm_pos {ρ : ℝ → ℝ} (hρ : AsLoss ρ) : 0 < psiSupNorm ρ :=
  psiSupNorm_pos_of_strictMinZero hρ.convex hρ.differentiable hρ.strictMinZero hρ.bddDeriv

/-- Pointwise bound `|deriv ρ x| ≤ psiSupNorm ρ` under `AsLoss ρ`. -/
theorem AsLoss.abs_deriv_le {ρ : ℝ → ℝ} (hρ : AsLoss ρ) (x : ℝ) :
    |deriv ρ x| ≤ psiSupNorm ρ :=
  abs_deriv_le_psiSupNorm hρ.bddDeriv x

/-- At the unique minimizer `0`, `deriv ρ 0 = 0`. -/
theorem AsLoss.deriv_zero {ρ : ℝ → ℝ} (hρ : AsLoss ρ) : deriv ρ 0 = 0 := by
  have hmin : IsLocalMin ρ 0 := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · exact le_rfl
    · exact (hρ.strictMinZero x hx).le
  exact hmin.deriv_eq_zero

/-- **Noise regularity assumption (`as:noise`, `main.tex:575-578`)**: `F_eps = F ∗ F_tilde`, where
`F_tilde` is an arbitrary probability measure on `ℝ` and `F = logDensityMeasure φ` is a probability
measure with `φ : ℝ → ℝ` twice continuously differentiable and bounded second derivative. -/
structure AsNoise (F_eps F F_tilde : Measure ℝ) (φ : ℝ → ℝ) : Prop where
  /-- The smooth convolution factor `F` is a probability measure. -/
  isProbF : IsProbabilityMeasure F
  /-- The arbitrary convolution factor `F_tilde` is a probability measure. -/
  isProbTilde : IsProbabilityMeasure F_tilde
  /-- `F` has density `z ↦ exp (-φ z)` with respect to Lebesgue measure. -/
  eq_logDensity : F = logDensityMeasure φ
  /-- `F_eps` is the convolution `F ∗ F_tilde`. -/
  eq_conv : F_eps = F ∗ F_tilde
  /-- The log-density potential `φ` is twice continuously differentiable on `ℝ`. -/
  contDiff_phi : ContDiff ℝ 2 φ
  /-- The second derivative `φ''` is uniformly bounded on `ℝ`. -/
  bdd_second_deriv : BddAbove (Set.range fun x : ℝ ↦ |deriv (deriv φ) x|)

/-- Unfolding characterization of `AsNoise`. -/
theorem asNoise_iff {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} :
    AsNoise F_eps F F_tilde φ ↔
      IsProbabilityMeasure F ∧ IsProbabilityMeasure F_tilde ∧ F = logDensityMeasure φ ∧
      F_eps = F ∗ F_tilde ∧ ContDiff ℝ 2 φ ∧
      BddAbove (Set.range fun x : ℝ ↦ |deriv (deriv φ) x|) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦
    ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- The convolved noise distribution `F_eps` is a probability measure under `AsNoise`. -/
theorem AsNoise.isProbabilityMeasure_F_eps {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ}
    (h : AsNoise F_eps F F_tilde φ) : IsProbabilityMeasure F_eps := by
  have : IsProbabilityMeasure F := h.isProbF
  have : IsProbabilityMeasure F_tilde := h.isProbTilde
  rw [h.eq_conv]
  infer_instance

/-- Under `AsNoise`, `F_eps` has no point masses (`NullSingletonClass F_eps`), hence assigns unit
probability to `{w | w ≠ 0}`. -/
theorem AsNoise.nullSingletonClass_F_eps {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ}
    (h : AsNoise F_eps F F_tilde φ) : NullSingletonClass F_eps := by
  have : IsProbabilityMeasure F_tilde := h.isProbTilde
  rw [h.eq_conv, h.eq_logDensity, logDensityMeasure_def]
  exact nullSingletonClass_withDensity_conv _ F_tilde

/-- Under `AsNoise`, `(F_eps {0}).toReal = 0`. -/
theorem AsNoise.toReal_singleton_zero {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ}
    (h : AsNoise F_eps F F_tilde φ) : (F_eps {0}).toReal = 0 := by
  have : NullSingletonClass F_eps := h.nullSingletonClass_F_eps
  simp

/-- Uniform bound on `|deriv (deriv φ) x|` extracted from `AsNoise`. -/
theorem AsNoise.exists_second_deriv_bound {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ}
    (h : AsNoise F_eps F F_tilde φ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |deriv (deriv φ) x| ≤ B := by
  refine ⟨max 0 (⨆ x : ℝ, |deriv (deriv φ) x|), le_max_left _ _, fun x ↦ ?_⟩
  exact (le_ciSup h.bdd_second_deriv x).trans (le_max_right _ _)

/-- **Adaptive scale-tuning regularity assumption (`as:tuning`, `main.tex:780-786`)**:
`sup_{λ, λ' > 0, λ ≠ λ'} sup_{x ∈ ℝ} |λ ψ(x / λ) - λ' ψ(x / λ')| / |λ - λ'| < +∞`, where
`ψ = deriv ρ`. -/
def AsTuning (ρ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → 0 < lam₂ → lam₁ ≠ lam₂ → ∀ x : ℝ,
    |lam₁ * deriv ρ (x / lam₁) - lam₂ * deriv ρ (x / lam₂)| / |lam₁ - lam₂| ≤ C

theorem asTuning_def (ρ : ℝ → ℝ) :
    AsTuning ρ ↔
      ∃ C : ℝ, ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → 0 < lam₂ → lam₁ ≠ lam₂ → ∀ x : ℝ,
        |lam₁ * deriv ρ (x / lam₁) - lam₂ * deriv ρ (x / lam₂)| / |lam₁ - lam₂| ≤ C :=
  Iff.rfl

/-- Equivalent unquoted Lipschitz-in-`λ` form of `AsTuning` valid for all `λ₁, λ₂ > 0`. -/
theorem asTuning_iff {ρ : ℝ → ℝ} :
    AsTuning ρ ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → 0 < lam₂ → ∀ x : ℝ,
        |lam₁ * deriv ρ (x / lam₁) - lam₂ * deriv ρ (x / lam₂)| ≤ C * |lam₁ - lam₂| := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, le_max_right _ _, fun lam₁ lam₂ h1 h2 x ↦ ?_⟩
    rcases eq_or_ne lam₁ lam₂ with rfl | hne
    · simp
    · have hpos : 0 < |lam₁ - lam₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
      exact (div_le_iff₀ hpos).mp ((hC lam₁ lam₂ h1 h2 hne x).trans (le_max_left _ _))
  · rintro ⟨C, -, hC⟩
    refine ⟨C, fun lam₁ lam₂ h1 h2 hne x ↦ ?_⟩
    have hpos : 0 < |lam₁ - lam₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    exact (div_le_iff₀ hpos).mpr (hC lam₁ lam₂ h1 h2 x)

end Assumptions

/-! ### 2. Data Laws, Estimators, Jacobian Trace, and Risk Quantities -/

section ModelAndEstimators

/-- I.i.d. product noise distribution `F_eps^{⊗ n}` realized on `EuclideanSpace ℝ (Fin n)`. -/
def iidNoiseMeasure (F : Measure ℝ) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin n ↦ F).map (WithLp.equiv 2 (Fin n → ℝ)).symm

theorem iidNoiseMeasure_def (F : Measure ℝ) (n : ℕ) :
    iidNoiseMeasure F n =
      (Measure.pi fun _ : Fin n ↦ F).map (WithLp.equiv 2 (Fin n → ℝ)).symm := by
  rfl

/-- `iidNoiseMeasure F n` is a probability measure whenever `F` is a probability measure. -/
instance instIsProbabilityMeasureIidNoiseMeasure (F : Measure ℝ) [IsProbabilityMeasure F]
    (n : ℕ) : IsProbabilityMeasure (iidNoiseMeasure F n) := by
  rw [iidNoiseMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 (Fin n → ℝ)).aemeasurable).mpr inferInstance

/-- Under `F_eps = F ∗ F_tilde`, `iidNoiseMeasure F_eps n` coincides with
`cgmtNoiseMeasure F_tilde F 1 n`. -/
theorem iidNoiseMeasure_conv_eq_cgmtNoiseMeasure_one (F F_tilde : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure F_tilde] (n : ℕ) :
    iidNoiseMeasure (F ∗ F_tilde) n = cgmtNoiseMeasure F_tilde F 1 n := by
  rw [iidNoiseMeasure_def, cgmtNoiseMeasure_def]
  have h1 : (F_tilde.prod F).map (fun q : ℝ × ℝ ↦ q.1 + (1 : ℝ) * q.2) = F ∗ F_tilde := by
    rw [Measure.conv_comm F F_tilde, Measure.conv]
    simp only [one_mul]
  simp_rw [h1]

/-- At scale `0`, `iidNoiseMeasure F_tilde n` equals `cgmtNoiseMeasure F_tilde F 0 n`. -/
theorem iidNoiseMeasure_eq_cgmtNoiseMeasure_zero (F F_tilde : Measure ℝ)
    [IsProbabilityMeasure F] (n : ℕ) :
    iidNoiseMeasure F_tilde n = cgmtNoiseMeasure F_tilde F 0 n := by
  rw [iidNoiseMeasure_def, cgmtNoiseMeasure_zero]

/-- Joint law of independent design `X ~ matrixNormalMeasure 0 1 Sigma` and noise
`ε ~ iidNoiseMeasure F_eps n`. -/
def linearModelDataLaw {p : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ) (F_eps : Measure ℝ) (n : ℕ) :
    Measure (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) :=
  (TauCeti.Probability.matrixNormalMeasure 0 1 Sigma).prod (iidNoiseMeasure F_eps n)

theorem linearModelDataLaw_def {p : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ) (F_eps : Measure ℝ)
    (n : ℕ) :
    linearModelDataLaw Sigma F_eps n =
      (TauCeti.Probability.matrixNormalMeasure 0 1 Sigma).prod (iidNoiseMeasure F_eps n) := by
  rfl

/-- `linearModelDataLaw Sigma F_eps n` is a probability measure whenever `F_eps` is. -/
instance instIsProbabilityMeasureLinearModelDataLaw {p : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (F_eps : Measure ℝ) [IsProbabilityMeasure F_eps] (n : ℕ) :
    IsProbabilityMeasure (linearModelDataLaw Sigma F_eps n) := by
  rw [linearModelDataLaw_def]
  infer_instance

/-- Response vector `y = X β* + ε` in `EuclideanSpace ℝ (Fin n)`. -/
def linearModelY {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (βStar : EuclideanSpace ℝ (Fin p))
    (ε : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  X.toEuclideanLin βStar + ε

theorem linearModelY_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (βStar : EuclideanSpace ℝ (Fin p))
    (ε : EuclideanSpace ℝ (Fin n)) :
    linearModelY X βStar ε = X.toEuclideanLin βStar + ε := by
  rfl

@[simp]
theorem linearModelY_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (βStar : EuclideanSpace ℝ (Fin p)) (ε : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    linearModelY X βStar ε i = (X.toEuclideanLin βStar) i + ε i := by
  rfl

/-- Trace of the Fréchet derivative `fderiv ℝ f y` as a linear endomorphism of
`EuclideanSpace ℝ (Fin n)`. -/
def jacobianTrace {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ f y).toLinearMap

theorem jacobianTrace_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    jacobianTrace f y =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ f y).toLinearMap := by
  rfl

/-- Coordinatewise trace expansion `jacobianTrace f y = ∑ i, (fderiv ℝ f y (e_i)) i`. -/
theorem jacobianTrace_eq_sum {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    jacobianTrace f y = ∑ i : Fin n, (fderiv ℝ f y (EuclideanSpace.single i 1)).ofLp i := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [jacobianTrace_def, LinearMap.trace_eq_matrix_trace ℝ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_toBasis,
    PiLp.basisFun_repr]

/-- For `f` with `fderiv ℝ f y = Matrix.toEuclideanCLM M`, `jacobianTrace f y = M.trace`. -/
theorem jacobianTrace_eq_matrix_trace {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hf : fderiv ℝ f y = Matrix.toEuclideanCLM (𝕜 := ℝ) M) :
    jacobianTrace f y = M.trace := by
  rw [jacobianTrace_eq_sum, hf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (M.toEuclideanLin (EuclideanSpace.single i 1)).ofLp i = M i i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_single]

/-- Universal bound `|jacobianTrace f y| ≤ n * ‖fderiv ℝ f y‖`. -/
theorem abs_jacobianTrace_le_card_mul_norm {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    |jacobianTrace f y| ≤ (n : ℝ) * ‖fderiv ℝ f y‖ := by
  rw [jacobianTrace_eq_sum]
  calc |∑ i : Fin n, (fderiv ℝ f y (EuclideanSpace.single i 1)).ofLp i|
      ≤ ∑ i : Fin n, |(fderiv ℝ f y (EuclideanSpace.single i 1)).ofLp i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ‖fderiv ℝ f y (EuclideanSpace.single i 1)‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (fderiv ℝ f y (EuclideanSpace.single i 1)) i
    _ ≤ ∑ _ : Fin n, ‖fderiv ℝ f y‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by simp [EuclideanSpace.single]
        exact ((fderiv ℝ f y).le_opNorm _).trans
          (mul_le_of_le_one_right (norm_nonneg _) h1)
    _ = (n : ℝ) * ‖fderiv ℝ f y‖ := by simp

/-- Score residual vector `ψ(y - X β̂(X, y))` in `EuclideanSpace ℝ (Fin n)`. -/
def mEstimatorResidScore {n p : ℕ} (ρ : ℝ → ℝ)
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  vecMap (deriv ρ) (y - X.toEuclideanLin (βHat (X, y)))

theorem mEstimatorResidScore_def {n p : ℕ} (ρ : ℝ → ℝ)
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    mEstimatorResidScore ρ βHat X y =
      vecMap (deriv ρ) (y - X.toEuclideanLin (βHat (X, y))) := by
  rfl

@[simp]
theorem mEstimatorResidScore_apply {n p : ℕ} (ρ : ℝ → ℝ)
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    mEstimatorResidScore ρ βHat X y i = deriv ρ (y i - (X.toEuclideanLin (βHat (X, y))) i) := by
  rfl

/-- Jacobian trace `tr[V] = tr[(∂/∂y) ψ(y - X β̂(X, y))]`. -/
def mEstimatorVTrace {n p : ℕ} (ρ : ℝ → ℝ)
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  jacobianTrace (fun y' ↦ mEstimatorResidScore ρ βHat X y') y

theorem mEstimatorVTrace_def {n p : ℕ} (ρ : ℝ → ℝ)
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    mEstimatorVTrace ρ βHat X y =
      jacobianTrace (fun y' ↦ mEstimatorResidScore ρ βHat X y') y := by
  rfl

/-- True out-of-sample risk `R = ‖Sigma^{1/2} (β̂ - β*)‖²`. -/
def outOfSampleRisk {p : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (βStar βHatVal : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖(Matrix.covSqrt Sigma).toEuclideanLin (βHatVal - βStar)‖ ^ 2

theorem outOfSampleRisk_def {p : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (βStar βHatVal : EuclideanSpace ℝ (Fin p)) :
    outOfSampleRisk Sigma βStar βHatVal =
      ‖(Matrix.covSqrt Sigma).toEuclideanLin (βHatVal - βStar)‖ ^ 2 := by
  rfl

/-- When `Sigma = 1`, `outOfSampleRisk 1 0 h = ‖h‖²`. -/
@[simp]
theorem outOfSampleRisk_one_zero {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) :
    outOfSampleRisk (1 : Matrix (Fin p) (Fin p) ℝ) 0 h = ‖h‖ ^ 2 := by
  have hsq : Matrix.covSqrt (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
    symm
    exact (Matrix.PosSemidef.one.eq_covSqrt_iff Matrix.PosSemidef.one).mpr (Matrix.one_mul 1)
  rw [outOfSampleRisk_def, hsq, sub_zero]
  have h1 : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin h = h := by
    ext i; simp
  rw [h1]

/-- When `Sigma = 0`, `outOfSampleRisk 0 βStar βHatVal = 0`. -/
@[simp]
theorem outOfSampleRisk_zero {p : ℕ} (βStar βHatVal : EuclideanSpace ℝ (Fin p)) :
    outOfSampleRisk (0 : Matrix (Fin p) (Fin p) ℝ) βStar βHatVal = 0 := by
  have hsq : Matrix.covSqrt (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
    symm
    exact (Matrix.PosSemidef.zero.eq_covSqrt_iff Matrix.PosSemidef.zero).mpr (Matrix.zero_mul 0)
  rw [outOfSampleRisk_def, hsq]
  have h0 : (0 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (βHatVal - βStar) = 0 := by
    ext i; simp
  rw [h0, norm_zero, zero_pow two_ne_zero]

/-- Observable out-of-sample risk estimator `R̂ = p ‖ψ(y - X β̂)‖² / tr[V]²`. -/
def estOutOfSampleRisk {n p : ℕ} (ρ : ℝ → ℝ)
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (p : ℝ) * ‖mEstimatorResidScore ρ βHat X y‖ ^ 2 / (mEstimatorVTrace ρ βHat X y) ^ 2

theorem estOutOfSampleRisk_def {n p : ℕ} (ρ : ℝ → ℝ)
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    estOutOfSampleRisk ρ βHat X y =
      (p : ℝ) * ‖mEstimatorResidScore ρ βHat X y‖ ^ 2 / (mEstimatorVTrace ρ βHat X y) ^ 2 := by
  rfl

/-- Ridge-regularized out-of-sample risk estimator in the whitened coordinates `(G, ε)`. -/
def ridgeEstRisk {n p : ℕ} (ρ : ℝ → ℝ) (μ : ℝ)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (p : ℝ) * ‖vecMap (deriv ρ) (ε - G.toEuclideanLin (ridgeMEstimator ρ μ G ε))‖ ^ 2 /
    (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - G.toEuclideanLin (ridgeMEstimator ρ μ G ε'))) ε) ^ 2

theorem ridgeEstRisk_def {n p : ℕ} (ρ : ℝ → ℝ) (μ : ℝ)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    ridgeEstRisk ρ μ G ε =
      (p : ℝ) * ‖vecMap (deriv ρ) (ε - G.toEuclideanLin (ridgeMEstimator ρ μ G ε))‖ ^ 2 /
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - G.toEuclideanLin (ridgeMEstimator ρ μ G ε'))) ε) ^ 2 := by
  rfl

end ModelAndEstimators

/-! ### 3. Logarithmic Grid `I_N` and Pseudo-Huber Witness -/

section GridAndPseudoHuber

/-- Finite log-spaced scale grid
`I_N = {λ_min (λ_max / λ_min) ^ (i / N) : i = 0, ..., N}`. -/
def logGrid (lamMin lamMax : ℝ) (N : ℕ) : Finset ℝ :=
  (Finset.range (N + 1)).image (fun i : ℕ ↦ lamMin * (lamMax / lamMin) ^ ((i : ℝ) / (N : ℝ)))

theorem logGrid_def (lamMin lamMax : ℝ) (N : ℕ) :
    logGrid lamMin lamMax N =
      (Finset.range (N + 1)).image
        (fun i : ℕ ↦ lamMin * (lamMax / lamMin) ^ ((i : ℝ) / (N : ℝ))) := by
  rfl

/-- `logGrid lamMin lamMax N` is always nonempty (`lamMin ∈ logGrid lamMin lamMax N`). -/
theorem nonempty_logGrid (lamMin lamMax : ℝ) (N : ℕ) :
    (logGrid lamMin lamMax N).Nonempty := by
  rw [logGrid_def]
  refine ⟨lamMin, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N), ?_⟩⟩
  simp

/-- When `0 < lamMin ≤ lamMax`, every element of `logGrid lamMin lamMax N` lies in
`[lamMin, lamMax]`. -/
theorem mem_logGrid_subset_Icc {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    (N : ℕ) {lam : ℝ} (hlam : lam ∈ logGrid lamMin lamMax N) : lam ∈ Icc lamMin lamMax := by
  rw [logGrid_def, Finset.mem_image] at hlam
  obtain ⟨i, hi, rfl⟩ := hlam
  rw [Finset.mem_range] at hi
  have hratio : 1 ≤ lamMax / lamMin := (one_le_div hmin).mpr hle
  rcases eq_or_ne N 0 with rfl | hN
  · simp [hle]
  · have hi_le : (i : ℝ) / (N : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).2
      (by exact_mod_cast Nat.lt_succ_iff.mp hi)
    have hi_nn : 0 ≤ (i : ℝ) / (N : ℝ) := by positivity
    refine ⟨?_, ?_⟩
    · calc lamMin = lamMin * 1 := (mul_one _).symm
        _ ≤ lamMin * (lamMax / lamMin) ^ ((i : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hratio hi_nn) hmin.le
    · calc lamMin * (lamMax / lamMin) ^ ((i : ℝ) / (N : ℝ))
          ≤ lamMin * (lamMax / lamMin) ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hratio hi_le) hmin.le
        _ = lamMax := by rw [Real.rpow_one]; field_simp [hmin.ne']

/-- Pseudo-Huber loss `ρ(x) = √(1 + x^2) - 1`. -/
def pseudoHuberLoss (x : ℝ) : ℝ :=
  Real.sqrt (1 + x ^ 2) - 1

theorem pseudoHuberLoss_def (x : ℝ) :
    pseudoHuberLoss x = Real.sqrt (1 + x ^ 2) - 1 := by
  rfl

@[simp]
theorem pseudoHuberLoss_zero : pseudoHuberLoss 0 = 0 := by
  simp [pseudoHuberLoss]

end GridAndPseudoHuber

end Papers.arxiv_2312_13257

end
