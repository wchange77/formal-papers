module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dave Van Veen, Ajil Jalal, Mahdi
   Soltanolkotabi, Eric Price, Sriram Vishwanath, Alexandros G. Dimakis, "Compressed Sensing
   with Deep Image Prior and Learned Regularization", arXiv:1806.06438 (v4),
   https://arxiv.org/abs/1806.06438. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1806_06438.Defs

import PaperLib.Probability.GaussianTail.ChiSquaredTail
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.MatrixNormal.Basic
import TauCeti.Probability.Moments.Pi

/-!
# Spectral Norm of the Jacobian and Initial Misfit Bounds

Formalizes Lemma C.3 (`proofs.tex:68-73, 260-274`) and Lemma C.4 (`proofs.tex:74-79, 275-304`)
from Van Veen, Jalal, Soltanolkotabi, Price, Vishwanath, and Dimakis (*Compressed Sensing with
Deep Image Prior and Learned Regularization*, `arXiv:1806.06438v4`, 2018, updated 2020), together
with a formal counterexample refuting the intermediate χ² step at Eq. (16) (`proofs.tex:286-291`,
`ℙ(‖g‖ ≤ √(2n)) ≥ 1 - e^{-n/2}` for `g ~ N(0, I_n)`, false for `n ≥ 10`), and supplies a direct
ReLU-squared MGF + tangent-Chernoff proof validating Lemma C.4 for all `n, d ≥ 1`.

## Main declarations

* `Papers.arxiv_1806_06438.lemma_spec`: with probability at least `1 - exp (-n / 2)` over
  `V ~ scaledGaussianMatrix n d ν`, `spectralNorm (dipJacobian V z W) ≤ ν * (√d + 2√n) * ‖z‖₂`
  holds simultaneously for all `W` (Lemma C.3).
* `Papers.arxiv_1806_06438.not_eq16_chi2_bound`: explicit `n = 10` counterexample to the
  intermediate χ² concentration step claimed at Eq. (16) (`proofs.tex:286-291`).
* `Papers.arxiv_1806_06438.lemma_init`: faithful proof of Lemma C.4 for all `n, d ≥ 1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_1806_06438

/-! ### 1. Lemma C.3 (Spectral Norm of the Jacobian) -/

section LemmaSpec

private lemma dipJacobian_add_left {n d k : ℕ} (V₁ V₂ : Matrix (Fin n) (Fin d) ℝ)
    (z : Fin k → ℝ) (W : Matrix (Fin d) (Fin k) ℝ) :
    dipJacobian (V₁ + V₂) z W = dipJacobian V₁ z W + dipJacobian V₂ z W := by
  ext i r
  obtain ⟨⟨ℓ, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp [add_mul]

/-- **Lemma C.3** (`proofs.tex:68-73, 260-274`): for `V` with i.i.d. `N(0, ν²)` entries
(`0 ≤ ν`), `spectralNorm (dipJacobian V z W) ≤ ν * (√d + 2√n) * ‖z‖₂` holds uniformly over all
`W ∈ ℝ^{d × k}` with probability at least `1 - exp (-n / 2)`. -/
theorem lemma_spec {n d k : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (z : Fin k → ℝ) :
    (scaledGaussianMatrix n d ν).real
        {V : Matrix (Fin n) (Fin d) ℝ | ∀ W : Matrix (Fin d) (Fin k) ℝ,
          Matrix.spectralNorm (dipJacobian V z W) ≤
            ν * (Real.sqrt d + 2 * Real.sqrt n) * ‖WithLp.toLp 2 z‖} ≥
      1 - Real.exp (-(n : ℝ) / 2) := by
  let Iₙ : Matrix (Fin n) (Fin n) ℝ := 1
  let I_d : Matrix (Fin d) (Fin d) ℝ := 1
  have htail := measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le Iₙ I_d
    (u := Real.sqrt n) (Real.sqrt_nonneg n)
  have hIₙ_norm : ‖Iₙ.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hx : Iₙ.toEuclideanLin x = x := by ext i; simp [Iₙ]
    change ‖Iₙ.toEuclideanLin x‖ ≤ 1 * ‖x‖
    rw [hx, one_mul]
  have hId_norm : ‖I_d.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hx : I_d.toEuclideanLin x = x := by ext i; simp [I_d]
    change ‖I_d.toEuclideanLin x‖ ≤ 1 * ‖x‖
    rw [hx, one_mul]
  have htr_d : (I_dᵀ * I_d).trace = (d : ℝ) := by simp [I_d, Matrix.trace]
  have htr_n : (Iₙᵀ * Iₙ).trace = (n : ℝ) := by simp [Iₙ, Matrix.trace]
  have hbound : ∀ G : Matrix (Fin n) (Fin d) ℝ,
      ‖Iₙ.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (I_dᵀ * I_d).trace +
        Real.sqrt (Iₙᵀ * Iₙ).trace * ‖I_d.toEuclideanLin.toContinuousLinearMap‖ +
        Real.sqrt n * ‖Iₙ.toEuclideanLin.toContinuousLinearMap‖ *
          ‖I_d.toEuclideanLin.toContinuousLinearMap‖ ≤
        Real.sqrt d + 2 * Real.sqrt n := fun _ ↦ by
    rw [htr_d, htr_n]
    have h1 : ‖Iₙ.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt d ≤ 1 * Real.sqrt d :=
      mul_le_mul_of_nonneg_right hIₙ_norm (Real.sqrt_nonneg _)
    have h2 : Real.sqrt n * ‖I_d.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt n * 1 :=
      mul_le_mul_of_nonneg_left hId_norm (Real.sqrt_nonneg _)
    have h3 : Real.sqrt n * ‖Iₙ.toEuclideanLin.toContinuousLinearMap‖ *
        ‖I_d.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt n * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hIₙ_norm (Real.sqrt_nonneg _)) hId_norm
        (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) zero_le_one)
    linarith
  let E_good : Set (Matrix (Fin n) (Fin d) ℝ) :=
    {G | Matrix.spectralNorm G ≤ Real.sqrt d + 2 * Real.sqrt n}
  have hE_meas : MeasurableSet E_good := by
    have hcont : Continuous (fun G : Matrix (Fin n) (Fin d) ℝ ↦ Matrix.spectralNorm G) := by
      simp_rw [Matrix.spectralNorm_def]
      let φ : Matrix (Fin n) (Fin d) ℝ →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
        (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
      exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)
    exact measurableSet_le hcont.measurable measurable_const
  have hbad_sub : {G : Matrix (Fin n) (Fin d) ℝ |
        Real.sqrt d + 2 * Real.sqrt n < Matrix.spectralNorm G} ⊆
      {G | ‖Iₙ.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (I_dᵀ * I_d).trace +
          Real.sqrt (Iₙᵀ * Iₙ).trace * ‖I_d.toEuclideanLin.toContinuousLinearMap‖ +
          Real.sqrt n * ‖Iₙ.toEuclideanLin.toContinuousLinearMap‖ *
            ‖I_d.toEuclideanLin.toContinuousLinearMap‖ <
        ‖(Iₙ * G * I_d).toEuclideanLin.toContinuousLinearMap‖} := fun G hG ↦ by
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [Matrix.spectralNorm_def] at hG
    have hmul : Iₙ * G * I_d = G := by dsimp only [Iₙ, I_d]; rw [Matrix.one_mul, Matrix.mul_one]
    rw [hmul]
    exact (hbound G).trans_lt hG
  have hbad_le : (stdGaussianMatrix n d).real
      {G | Real.sqrt d + 2 * Real.sqrt n < Matrix.spectralNorm G} ≤
      Real.exp (-(n : ℝ) / 2) := by
    have hsq : -Real.sqrt n ^ 2 / 2 = -(n : ℝ) / 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [← hsq]
    exact (measureReal_mono hbad_sub).trans htail
  have hcomp_bad : E_goodᶜ =
      {G : Matrix (Fin n) (Fin d) ℝ | Real.sqrt d + 2 * Real.sqrt n < Matrix.spectralNorm G} := by
    ext G; simp [E_good, not_le]
  have hprob_E : 1 - Real.exp (-(n : ℝ) / 2) ≤ (stdGaussianMatrix n d).real E_good := by
    have h1 := measureReal_compl (μ := stdGaussianMatrix n d) hE_meas
    rw [hcomp_bad, probReal_univ] at h1
    linarith
  let F_good : Set (Matrix (Fin n) (Fin d) ℝ) :=
    {V | ∀ W : Matrix (Fin d) (Fin k) ℝ,
      Matrix.spectralNorm (dipJacobian V z W) ≤
        ν * (Real.sqrt d + 2 * Real.sqrt n) * ‖WithLp.toLp 2 z‖}
  have hscale_sub : E_good ⊆ (fun G : Matrix (Fin n) (Fin d) ℝ ↦ ν • G) ⁻¹' F_good := by
    intro G hG W
    calc Matrix.spectralNorm (dipJacobian (ν • G) z W)
        ≤ ‖WithLp.toLp 2 z‖ * Matrix.spectralNorm (ν • G) := dipJacobian_opNorm_le (ν • G) z W
      _ = ‖WithLp.toLp 2 z‖ * (ν * Matrix.spectralNorm G) := by
          rw [Matrix.spectralNorm_smul, abs_of_nonneg hν]
      _ ≤ ‖WithLp.toLp 2 z‖ * (ν * (Real.sqrt d + 2 * Real.sqrt n)) := by
          gcongr; exact hG
      _ = ν * (Real.sqrt d + 2 * Real.sqrt n) * ‖WithLp.toLp 2 z‖ := by ring
  have hF_meas : MeasurableSet F_good := by
    have hF_eq : F_good = ⋂ W : Matrix (Fin d) (Fin k) ℝ,
        {V | Matrix.spectralNorm (dipJacobian V z W) ≤
          ν * (Real.sqrt d + 2 * Real.sqrt n) * ‖WithLp.toLp 2 z‖} := by
      ext V; simp [F_good]
    rw [hF_eq]
    refine (isClosed_iInter fun W ↦ ?_).measurableSet
    have hcw : Continuous (fun V : Matrix (Fin n) (Fin d) ℝ ↦
        Matrix.spectralNorm (dipJacobian V z W)) := by
      simp_rw [Matrix.spectralNorm_def]
      let L : Matrix (Fin n) (Fin d) ℝ →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin (d * k)) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
        { toFun := fun V ↦ (dipJacobian V z W).toEuclideanLin.toContinuousLinearMap
          map_add' := fun V₁ V₂ ↦ by
            ext x i
            simp [dipJacobian_add_left, Matrix.toLpLin_apply]
          map_smul' := fun c V ↦ by
            ext x i
            simp [dipJacobian_smul_left, Matrix.toLpLin_apply] }
      exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)
    exact isClosed_le hcw continuous_const
  rw [scaledGaussianMatrix_def, Measure.real,
    Measure.map_apply (continuous_const_smul ν).measurable hF_meas]
  exact hprob_E.trans (measureReal_mono hscale_sub)

end LemmaSpec

/-! ### 2. Counterexample to Intermediate Step at Eq. (16) (`proofs.tex:286-291`) -/

section CounterexampleEq16

/-- **Counterexample to Eq. (16)** (`proofs.tex:286-291`): the intermediate Gaussian norm claim
`ℙ_{g ~ N(0, I_n)}(‖g‖ ≤ √(2n)) ≥ 1 - e^{-n/2}` is false already at `n = 10`. -/
theorem not_eq16_chi2_bound :
    ¬ ((stdGaussian (EuclideanSpace ℝ (Fin 10))).real
        {g : EuclideanSpace ℝ (Fin 10) | ‖g‖ ≤ Real.sqrt (2 * 10)} ≥
      1 - Real.exp (-(10 : ℝ) / 2)) := by
  have hlaw : HasLaw (fun g : EuclideanSpace ℝ (Fin 10) ↦ ‖g‖ ^ 2)
      (chiSquaredMeasure (10 : ℝ)) (stdGaussian (EuclideanSpace ℝ (Fin 10))) := by
    simpa [finrank_euclideanSpace_fin] using
      (HasLaw.norm_sq_stdGaussian (E := EuclideanSpace ℝ (Fin 10))
        ⟨aemeasurable_id, Measure.map_id⟩)
  have hmeas_g : MeasurableSet
      {g : EuclideanSpace ℝ (Fin 10) | ‖g‖ ≤ Real.sqrt (2 * 10)} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hset_eq : {g : EuclideanSpace ℝ (Fin 10) | ‖g‖ ≤ Real.sqrt (2 * 10)}ᶜ =
      {g : EuclideanSpace ℝ (Fin 10) | (20 : ℝ) < ‖g‖ ^ 2} := by
    ext g; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    constructor
    · intro h
      have hsq : Real.sqrt (2 * 10) ^ 2 < ‖g‖ ^ 2 :=
        pow_lt_pow_left₀ h (Real.sqrt_nonneg _) two_ne_zero
      rw [Real.sq_sqrt (by norm_num)] at hsq
      linarith
    · intro h
      have hsq : ‖g‖ ^ 2 ≤ Real.sqrt (2 * 10) ^ 2 → False := fun hle ↦ by
        rw [Real.sq_sqrt (by norm_num)] at hle; linarith
      exact not_le.mp fun hle ↦ hsq (pow_le_pow_left₀ (norm_nonneg g) hle 2)
  have htail_eq : (stdGaussian (EuclideanSpace ℝ (Fin 10))).real
        {g : EuclideanSpace ℝ (Fin 10) | (20 : ℝ) < ‖g‖ ^ 2} =
      (chiSquaredMeasure 10).real (Set.Ioi (20 : ℝ)) := by
    rw [Measure.real, Measure.real, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi]
    rfl
  have hchi_gt : Real.exp (-5) < (chiSquaredMeasure 10).real (Set.Ioi (20 : ℝ)) := by
    have : IsProbabilityMeasure (chiSquaredMeasure 10) :=
      isProbabilityMeasure_chiSquaredMeasure (by norm_num)
    have h_meas_Ioo : (chiSquaredMeasure 10).real (Set.Ioo (20 : ℝ) 22) ≤
        (chiSquaredMeasure 10).real (Set.Ioi (20 : ℝ)) :=
      measureReal_mono fun x hx ↦ hx.1
    have hdens : chiSquaredMeasure 10 = volume.withDensity (chiSquaredPDF 10) :=
      chiSquaredMeasure_eq_withDensity (by norm_num)
    have hint : IntegrableOn (chiSquaredPDFReal 10) (Set.Ioo (20 : ℝ) 22) volume := by
      refine IntegrableOn.of_bound measure_Ioo_lt_top
        (measurable_chiSquaredPDFReal 10).aestronglyMeasurable (22 ^ 4 / 768) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx0 : 0 ≤ x := by linarith [hx.1]
      rw [Real.norm_of_nonneg (chiSquaredPDFReal_nonneg (by norm_num) x),
        chiSquaredPDFReal_of_nonneg hx0,
        show x ^ ((10 : ℝ) / 2 - 1) = x ^ (4 : ℕ) by
          rw [show (10 : ℝ) / 2 - 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      norm_num [show (10 : ℝ) / 2 = 5 by norm_num, Real.Gamma_nat_eq_factorial]
      have hexp_le : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
      have hx4_le : x ^ 4 ≤ (22 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx.2.le 4
      have hm := mul_le_mul hx4_le hexp_le (Real.exp_pos (-x / 2)).le (by positivity)
      linarith
    have hval : (chiSquaredMeasure 10).real (Set.Ioo (20 : ℝ) 22) =
        ∫ x in Set.Ioo (20 : ℝ) 22, chiSquaredPDFReal 10 x := by
      rw [hdens, Measure.real_def, withDensity_apply _ measurableSet_Ioo]
      have hpdf : ∀ x ∈ Set.Ioo (20 : ℝ) 22,
          chiSquaredPDF 10 x = ENNReal.ofReal (chiSquaredPDFReal 10 x) :=
        fun x _ ↦ chiSquaredPDF_eq_ofReal 10 x
      rw [setLIntegral_congr_fun measurableSet_Ioo hpdf,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun x ↦ chiSquaredPDFReal_nonneg (by norm_num) x),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ ↦
          chiSquaredPDFReal_nonneg (by norm_num) x)]
    have hlow : (1250 / 3 : ℝ) * Real.exp (-11) ≤
        ∫ x in Set.Ioo (20 : ℝ) 22, chiSquaredPDFReal 10 x := by
      have hconst : ∫ x in Set.Ioo (20 : ℝ) 22, ((1250 / 6 : ℝ) * Real.exp (-11)) =
          (1250 / 3 : ℝ) * Real.exp (-11) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num)]
        ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (by norm_num)) hint measurableSet_Ioo ?_
      intro x hx
      have hx0 : 0 ≤ x := by linarith [hx.1]
      rw [chiSquaredPDFReal_of_nonneg hx0,
        show x ^ ((10 : ℝ) / 2 - 1) = x ^ (4 : ℕ) by
          rw [show (10 : ℝ) / 2 - 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      norm_num [show (10 : ℝ) / 2 = 5 by norm_num, Real.Gamma_nat_eq_factorial]
      have hexp : Real.exp (-11) ≤ Real.exp (-x / 2) :=
        Real.exp_le_exp.mpr (by linarith [hx.2])
      have hx4 : (20 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx.1.le 4
      have hm := mul_le_mul hx4 hexp (Real.exp_pos (-11)).le (by positivity)
      linarith
    have hexp_num : Real.exp (-5) < (1250 / 3 : ℝ) * Real.exp (-11) := by
      have hexp6 : Real.exp 6 < (1250 / 3 : ℝ) := by
        have h1 : Real.exp 1 < (2.72 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
        calc Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
          _ < (2.72 : ℝ) ^ 6 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
          _ < 1250 / 3 := by norm_num
      have hpos : 0 < Real.exp (-11) := Real.exp_pos _
      calc Real.exp (-5) = Real.exp 6 * Real.exp (-11) := by rw [← Real.exp_add]; norm_num
        _ < (1250 / 3 : ℝ) * Real.exp (-11) := mul_lt_mul_of_pos_right hexp6 hpos
    linarith [h_meas_Ioo, hval, hlow, hexp_num]
  intro hge
  have hc := measureReal_compl (μ := stdGaussian (EuclideanSpace ℝ (Fin 10))) hmeas_g
  rw [hset_eq, htail_eq, probReal_univ] at hc
  have hnorm5 : -(10 : ℝ) / 2 = -5 := by norm_num
  rw [hnorm5] at hge
  linarith

end CounterexampleEq16

/-! ### 3. ReLU-Squared MGF, Tangent Chernoff, and Lemma C.4 -/

section LemmaInit

private lemma continuous_relu : Continuous TauCeti.Probability.relu := by
  have heq : TauCeti.Probability.relu = fun x ↦ max x 0 := funext TauCeti.Probability.relu_def
  rw [heq]; exact continuous_id.max continuous_const

private lemma measurable_relu : Measurable TauCeti.Probability.relu :=
  continuous_relu.measurable

/-- ReLU-squared exponential generating factor `M_relu(t) := 1 / 2 + 1 / 2 * (1 - 2 * t)^(-1/2)`. -/
private def reluSqMgfVal (t : ℝ) : ℝ :=
  1 / 2 + 1 / 2 * (1 - 2 * t) ^ (-1 / 2 : ℝ)

private lemma reluSqMgfVal_pos {t : ℝ} (ht : 2 * t < 1) : 0 < reluSqMgfVal t := by
  have hpos : 0 < 1 - 2 * t := by linarith
  have hrpow : 0 < (1 - 2 * t) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
  dsimp only [reluSqMgfVal]; positivity

private lemma gaussianReal_zero_one_map_neg :
    (gaussianReal 0 1).map ((-1 : ℝ) * ·) = gaussianReal 0 1 := by
  rw [gaussianReal_map_const_mul]
  simp

private lemma gaussianReal_zero_one_singleton_zero :
    (gaussianReal 0 1) {(0 : ℝ)} = 0 := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero,
    setIntegral_measure_zero (gaussianPDFReal 0 1) (by simp), ENNReal.ofReal_zero]

private lemma gaussianReal_zero_one_Ioi_zero :
    (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) = 1 / 2 := by
  have hneg : (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) =
      (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) := by
    have hpre : ((-1 : ℝ) * ·) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x; simp
    conv_lhs => rw [← gaussianReal_zero_one_map_neg]
    rw [Measure.real, Measure.map_apply (measurable_const_mul _) measurableSet_Ioi, hpre]
    rfl
  have hIic : (gaussianReal 0 1).real (Set.Iic (0 : ℝ)) =
      (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) := by
    have hdiff : Set.Iio (0 : ℝ) ∪ {(0 : ℝ)} = Set.Iic (0 : ℝ) := by ext x; simp [le_iff_lt_or_eq]
    rw [← hdiff, measureReal_union (by simp) (measurableSet_singleton _)]
    simp [Measure.real, gaussianReal_zero_one_singleton_zero]
  have htot := measureReal_add_measureReal_compl (μ := gaussianReal 0 1)
    (s := Set.Iic (0 : ℝ)) measurableSet_Iic
  have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) := by ext x; simp
  rw [hcompl, probReal_univ] at htot
  linarith

private lemma integrable_exp_relu_sq_gaussianReal {t : ℝ} (ht0 : 0 ≤ t) (ht : 2 * t < 1) :
    Integrable (fun x : ℝ ↦ Real.exp (t * TauCeti.Probability.relu x ^ 2)) (gaussianReal 0 1) := by
  have hmem : t ∈ integrableExpSet (fun x : ℝ ↦ 1 * x ^ 2) (gaussianReal 0 1) := by
    rw [mem_integrableExpSet_mul_sq_gaussianReal_iff]; linarith
  have hdom : Integrable (fun x : ℝ ↦ Real.exp (t * x ^ 2)) (gaussianReal 0 1) := by
    simpa [integrableExpSet, mul_one] using hmem
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (t * TauCeti.Probability.relu x ^ 2)) :=
    (measurable_const.mul (measurable_relu.pow_const 2)).exp
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht0)
  by_cases hx : 0 ≤ x
  · rw [TauCeti.Probability.relu_of_nonneg hx]
  · rw [TauCeti.Probability.relu_of_nonpos (not_le.mp hx).le, zero_pow two_ne_zero]
    exact sq_nonneg x

private lemma integral_exp_relu_sq_gaussianReal {t : ℝ} (ht0 : 0 ≤ t) (ht : 2 * t < 1) :
    ∫ x : ℝ, Real.exp (t * TauCeti.Probability.relu x ^ 2) ∂(gaussianReal 0 1) =
      reluSqMgfVal t := by
  have hint := integrable_exp_relu_sq_gaussianReal ht0 ht
  have hint_sq : Integrable (fun x : ℝ ↦ Real.exp (t * x ^ 2)) (gaussianReal 0 1) := by
    have hmem : t ∈ integrableExpSet (fun x : ℝ ↦ 1 * x ^ 2) (gaussianReal 0 1) := by
      rw [mem_integrableExpSet_mul_sq_gaussianReal_iff]; linarith
    simpa [integrableExpSet, mul_one] using hmem
  have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint
  have hleft : ∫ x in Set.Iic (0 : ℝ), Real.exp (t * TauCeti.Probability.relu x ^ 2)
      ∂(gaussianReal 0 1) = 1 / 2 := by
    have hcon : Set.EqOn (fun x : ℝ ↦ Real.exp (t * TauCeti.Probability.relu x ^ 2))
        (fun _ ↦ (1 : ℝ)) (Set.Iic (0 : ℝ)) := fun x hx ↦ by
      dsimp only; rw [TauCeti.Probability.relu_of_nonpos hx]; simp
    rw [setIntegral_congr_fun measurableSet_Iic hcon, setIntegral_const, smul_eq_mul, mul_one]
    have htot := measureReal_add_measureReal_compl (μ := gaussianReal 0 1)
      (s := Set.Iic (0 : ℝ)) measurableSet_Iic
    have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) := by ext x; simp
    rw [hcompl, gaussianReal_zero_one_Ioi_zero, probReal_univ] at htot
    linarith
  have hright : ∫ x in (Set.Iic (0 : ℝ))ᶜ, Real.exp (t * TauCeti.Probability.relu x ^ 2)
      ∂(gaussianReal 0 1) = 1 / 2 * (1 - 2 * t) ^ (-1 / 2 : ℝ) := by
    have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) := by ext x; simp
    rw [hcompl]
    have hcon : Set.EqOn (fun x : ℝ ↦ Real.exp (t * TauCeti.Probability.relu x ^ 2))
        (fun x ↦ Real.exp (t * x ^ 2)) (Set.Ioi (0 : ℝ)) := fun x hx ↦ by
      dsimp only; rw [TauCeti.Probability.relu_of_nonneg (le_of_lt hx)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcon]
    have hsym : ∫ x in Set.Ioi (0 : ℝ), Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) =
        ∫ x in Set.Iio (0 : ℝ), Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) := by
      have hmap := setIntegral_map (μ := gaussianReal 0 1)
        (f := fun x : ℝ ↦ Real.exp (t * x ^ 2)) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
        ((measurable_const.mul (measurable_id.pow_const 2)).exp.aestronglyMeasurable)
        (measurable_const_mul (-1 : ℝ)).aemeasurable
      have hpre : ((-1 : ℝ) * ·) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext x; simp
      rw [gaussianReal_zero_one_map_neg] at hmap
      rw [hmap, hpre]
      refine setIntegral_congr_fun measurableSet_Iio fun x _ ↦ by ring_nf
    have hIic : ∫ x in Set.Iic (0 : ℝ), Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) =
        ∫ x in Set.Iio (0 : ℝ), Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) := by
      have hdiff : Set.Iio (0 : ℝ) ∪ {(0 : ℝ)} = Set.Iic (0 : ℝ) := by ext x; simp [le_iff_lt_or_eq]
      rw [← hdiff, setIntegral_union (by simp) (measurableSet_singleton _)
        (hint_sq.integrableOn) (hint_sq.integrableOn)]
      have hz : ∫ x in {(0 : ℝ)}, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) = 0 :=
        setIntegral_measure_zero _ gaussianReal_zero_one_singleton_zero
      rw [hz, add_zero]
    have hfull := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint_sq
    rw [hcompl, hIic, ← hsym] at hfull
    have hmgf : ∫ x : ℝ, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) =
        (1 - 2 * t) ^ (-1 / 2 : ℝ) := by
      have hm := mgf_mul_sq_gaussianReal (w := (1 : ℝ)) (t := t) (by linarith)
      simpa [mgf] using hm
    linarith
  rw [← hsplit, hleft, hright, reluSqMgfVal]

private lemma integrable_exp_sum_relu_sq_pi {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht : 2 * t < 1) :
    Integrable (fun g : Fin d → ℝ ↦
        Real.exp (t * ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  have hmem : t ∈ integrableExpSet (fun g : Fin d → ℝ ↦ ∑ ℓ : Fin d, (1 : ℝ) * g ℓ ^ 2)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    rw [mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff]
    intro _; linarith
  have hdom : Integrable (fun g : Fin d → ℝ ↦ Real.exp (t * ∑ ℓ : Fin d, g ℓ ^ 2))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    simpa [integrableExpSet, one_mul] using hmem
  have hmeas : Measurable (fun g : Fin d → ℝ ↦
      Real.exp (t * ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2)) :=
    (measurable_const.mul (Finset.measurable_sum _ fun ℓ _ ↦
      (measurable_relu.comp (measurable_pi_apply ℓ)).pow_const 2)).exp
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ ?_) ht0)
  by_cases h : 0 ≤ g ℓ
  · rw [TauCeti.Probability.relu_of_nonneg h]
  · rw [TauCeti.Probability.relu_of_nonpos (not_le.mp h).le, zero_pow two_ne_zero]
    exact sq_nonneg (g ℓ)

private lemma mgf_sum_relu_sq_pi {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht : 2 * t < 1) :
    ∫ g : Fin d → ℝ, Real.exp (t * ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      reluSqMgfVal t ^ d := by
  have hm := TauCeti.mgf_sum_pi (ι := Fin d) (μ := fun _ ↦ gaussianReal 0 1)
    (fun _ (x : ℝ) ↦ TauCeti.Probability.relu x ^ 2) t
  simp only [mgf] at hm
  have heq : (fun g : Fin d → ℝ ↦
      Real.exp (t * ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2)) =
      fun g ↦ ∏ ℓ : Fin d, Real.exp (t * TauCeti.Probability.relu (g ℓ) ^ 2) := by
    ext g; rw [Finset.mul_sum, Real.exp_sum]
  simpa only [heq, integral_exp_relu_sq_gaussianReal ht0 ht, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using hm

private lemma tangent_chiSquaredPsi_div {u u_t : ℝ} (hu : 0 < u) (hut0 : 0 < u_t)
    (hut4 : u_t ≤ 4) :
    ((4 / u_t - 1 - Real.log (4 / u_t)) / 2 + (2 / u_t ^ 2 - (2 * u_t)⁻¹) * u_t) -
        (2 / u_t ^ 2 - (2 * u_t)⁻¹) * u ≤
      chiSquaredPsi (4 / u) / 2 := by
  let r : ℝ := u_t / u
  have hr : 0 < r := div_pos hut0 hu
  have hlog_le : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr
  have hut_ge : 1 / 2 ≤ 2 / u_t := by
    rw [le_div_iff₀ hut0]
    linarith
  have hsq : 0 ≤ (r - 1) ^ 2 / r := div_nonneg (sq_nonneg _) hr.le
  have hid : chiSquaredPsi (4 / u) / 2 -
      (((4 / u_t - 1 - Real.log (4 / u_t)) / 2 + (2 / u_t ^ 2 - (2 * u_t)⁻¹) * u_t) -
        (2 / u_t ^ 2 - (2 * u_t)⁻¹) * u) =
      (2 / u_t - 1 / 2) * ((r - 1) ^ 2 / r) + (1 / 2) * (r - 1 - Real.log r) := by
    rw [chiSquaredPsi_def]
    have hlog_r : Real.log r = Real.log u_t - Real.log u := Real.log_div hut0.ne' hu.ne'
    have h1 : Real.log (4 / u_t) = Real.log 4 - Real.log u_t := Real.log_div (by norm_num) hut0.ne'
    have h2 : Real.log (4 / u) = Real.log 4 - Real.log u := Real.log_div (by norm_num) hu.ne'
    dsimp only [r]
    rw [hlog_r, h1, h2]
    field_simp [hu.ne', hut0.ne']
    ring
  rw [← sub_nonneg, hid]
  exact add_nonneg (mul_nonneg (by linarith) hsq) (mul_nonneg (by norm_num) (by linarith))

private lemma antitoneOn_h_chi :
    AntitoneOn (fun x : ℝ ↦ (x - 1 - 1 / 2 * Real.log x) / (x * (x - 1))) (Set.Ioi 1) := by
  let h : ℝ → ℝ := fun x ↦ (x - 1 - 1 / 2 * Real.log x) / (x * (x - 1))
  have hderiv : ∀ x ∈ Set.Ioi (1 : ℝ),
      HasDerivAt h ((x - 1 / 2) * (Real.log x - (x - 1)) / (x * (x - 1)) ^ 2) x := by
    intro x hx
    have hx1 : 1 < x := hx
    have hx0 : x ≠ 0 := by linarith
    have hx_sub : x - 1 ≠ 0 := by linarith
    have hnum : HasDerivAt (fun t : ℝ ↦ t - 1 - 1 / 2 * Real.log t) (1 - 1 / 2 * x⁻¹) x :=
      ((hasDerivAt_id x).sub_const 1).sub ((hasDerivAt_log hx0).const_mul (1 / 2))
    have hden : HasDerivAt (fun t : ℝ ↦ t * (t - 1)) (1 * (x - 1) + x * 1) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1)
    convert hnum.div hden (mul_ne_zero hx0 hx_sub) using 1
    field_simp [hx0, hx_sub]
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 1) ?_ ?_ ?_
  · intro x hx
    have hx0 : x ≠ 0 := by linarith [show 1 < x from hx]
    have hx_sub : x - 1 ≠ 0 := by linarith [show 1 < x from hx]
    exact ((continuousAt_id.sub continuousAt_const).sub
      (continuousAt_const.mul (continuousAt_log hx0))).div
      (continuousAt_id.mul (continuousAt_id.sub continuousAt_const))
      (mul_ne_zero hx0 hx_sub) |>.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [(hderiv x hx).deriv]
    have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (sq_nonneg _)

private lemma rpow_neg_half {x : ℝ} (hx : 0 ≤ x) : x ^ (-1 / 2 : ℝ) = (Real.sqrt x)⁻¹ := by
  rw [show (-1 / 2 : ℝ) = -((2 : ℝ)⁻¹) by norm_num, Real.rpow_neg hx,
    Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]

private lemma exp_tail_reluSq_step :
    Real.exp (-(4 * (83 / 200 : ℝ))) * reluSqMgfVal (83 / 200) ≤ Real.exp (-28 / 25) := by
  have h17_sqrt : (4.123 : ℝ) < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrpow : (1 - 2 * (83 / 200 : ℝ)) ^ (-1 / 2 : ℝ) = (Real.sqrt (17 / 100))⁻¹ := by
    rw [show (1 - 2 * (83 / 200 : ℝ)) = (17 / 100 : ℝ) by norm_num, rpow_neg_half (by norm_num)]
  have hsqrt_num : Real.sqrt (17 / 100 : ℝ) = Real.sqrt 17 / 10 := by
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 100 = 10 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hM_le : reluSqMgfVal (83 / 200) < (1713 / 1000 : ℝ) := by
    rw [reluSqMgfVal, hrpow, hsqrt_num, inv_div]
    have hdiv : 10 / Real.sqrt 17 < 10 / 4.123 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) h17_sqrt
    linarith
  have hexp_ge : (1715 / 1000 : ℝ) ≤ Real.exp (54 / 100) := by
    have h := Real.sum_le_exp_of_nonneg (x := (54 / 100 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hM_exp : reluSqMgfVal (83 / 200) ≤ Real.exp (54 / 100) := hM_le.le.trans (by linarith)
  calc Real.exp (-(4 * (83 / 200 : ℝ))) * reluSqMgfVal (83 / 200)
      ≤ Real.exp (-166 / 100) * Real.exp (54 / 100) := by
        rw [show -(4 * (83 / 200 : ℝ)) = (-166 / 100 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left hM_exp (Real.exp_pos _).le
    _ = Real.exp (-28 / 25) := by rw [← Real.exp_add]; congr 1; norm_num

private lemma exp_d_ge_n_bound :
    let u_t : ℝ := 91 / 50
    let B : ℝ := 2 / u_t ^ 2 - (2 * u_t)⁻¹
    let A : ℝ := (4 / u_t - 1 - Real.log (4 / u_t)) / 2 + B * u_t
    Real.exp (-A) * reluSqMgfVal B ≤ Real.exp (-1 / 2) := by
  intro u_t B A
  have hA_eq : A = 4 / u_t - 1 - Real.log (4 / u_t) / 2 := by
    dsimp only [A, B]; field_simp [show u_t ≠ 0 by norm_num]; ring
  have hB_eq : B = 2725 / 8281 := by dsimp only [B, u_t]; norm_num
  have h2831 : (53.207 : ℝ) < Real.sqrt 2831 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hM_lt : reluSqMgfVal B < (135516 / 100000 : ℝ) := by
    rw [reluSqMgfVal, hB_eq, show (1 - 2 * (2725 / 8281 : ℝ)) = 2831 / 91 ^ 2 by norm_num,
      rpow_neg_half (by norm_num), Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num), inv_div]
    have hdiv : 91 / Real.sqrt 2831 < 91 / 53.207 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) h2831
    linarith
  have h4u : Real.sqrt (4 / u_t) < (14825 / 10000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; dsimp only [u_t]; norm_num
  have hprod : reluSqMgfVal B * Real.sqrt (4 / u_t) ≤ (200903 / 100000 : ℝ) := by
    have h0 := mul_lt_mul' hM_lt.le h4u (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have hexp_ge : (200914 / 100000 : ℝ) ≤ Real.exp (127 / 182) := by
    have h := Real.sum_le_exp_of_nonneg (x := (127 / 182 : ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hsqrt_exp : Real.exp (Real.log (4 / u_t) / 2) = Real.sqrt (4 / u_t) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by dsimp only [u_t]; norm_num)]
    ring_nf
  have hle_exp : reluSqMgfVal B ≤ Real.exp (A - 1 / 2) := by
    have h1 : reluSqMgfVal B * Real.sqrt (4 / u_t) ≤ Real.exp (127 / 182) :=
      hprod.trans (by linarith)
    have hpos : 0 < Real.sqrt (4 / u_t) := Real.sqrt_pos.mpr (by dsimp only [u_t]; norm_num)
    calc reluSqMgfVal B
        ≤ Real.exp (127 / 182) / Real.sqrt (4 / u_t) := (le_div_iff₀ hpos).mpr h1
      _ = Real.exp (127 / 182) / Real.exp (Real.log (4 / u_t) / 2) := by rw [hsqrt_exp]
      _ = Real.exp (127 / 182 - Real.log (4 / u_t) / 2) := (Real.exp_sub _ _).symm
      _ = Real.exp (A - 1 / 2) := by rw [hA_eq]; dsimp only [u_t]; congr 1; ring
  calc Real.exp (-A) * reluSqMgfVal B
      ≤ Real.exp (-A) * Real.exp (A - 1 / 2) :=
        mul_le_mul_of_nonneg_left hle_exp (Real.exp_pos _).le
    _ = Real.exp (-1 / 2) := by rw [← Real.exp_add]; congr 1; ring

private lemma mgf_relu_rpow_le {t p : ℝ} (ht0 : 0 ≤ t) (ht : 2 * t < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    reluSqMgfVal (p * t) ≤ reluSqMgfVal t ^ p := by
  have hpt_lt : 2 * (p * t) < 1 := by nlinarith
  rw [← integral_exp_relu_sq_gaussianReal (mul_nonneg hp0.le ht0) hpt_lt,
    ← integral_exp_relu_sq_gaussianReal ht0 ht]
  have hint_t := integrable_exp_relu_sq_gaussianReal ht0 ht
  have hint_pt := integrable_exp_relu_sq_gaussianReal (mul_nonneg hp0.le ht0) hpt_lt
  have hid : (fun x : ℝ ↦ Real.exp (p * t * TauCeti.Probability.relu x ^ 2)) =
      fun x ↦ (Real.exp (t * TauCeti.Probability.relu x ^ 2)) ^ p := by
    ext x; rw [← Real.exp_mul]; ring_nf
  rw [hid]
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y : ℝ ↦ -(y ^ p)) :=
    (Real.concaveOn_rpow hp0.le hp1).neg
  have hcont : ContinuousOn (fun y : ℝ ↦ -(y ^ p)) (Set.Ici (0 : ℝ)) :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr hp0.le)).neg.continuousOn
  have hint_neg : Integrable (fun x : ℝ ↦ -(Real.exp (t * TauCeti.Probability.relu x ^ 2) ^ p))
      (gaussianReal 0 1) := by
    have hn := hint_pt.neg
    rw [hid] at hn
    exact hn
  have hj := hconv.map_integral_le hcont isClosed_Ici
    (ae_of_all _ fun x ↦ (Real.exp_pos _).le) hint_t hint_neg
  simp only [integral_neg] at hj
  linarith

private lemma numeric_s33_logM_le :
    reluSqMgfVal (33 / 100) ≤ Real.exp (306 / 1000) := by
  have h34 : (5.83 : ℝ) < Real.sqrt 34 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrpow : (1 - 2 * (33 / 100 : ℝ)) ^ (-1 / 2 : ℝ) = (Real.sqrt (34 / 100))⁻¹ := by
    rw [show (1 - 2 * (33 / 100 : ℝ)) = 34 / 100 by norm_num, rpow_neg_half (by norm_num)]
  have hsqrt : Real.sqrt (34 / 100 : ℝ) = Real.sqrt 34 / 10 := by
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 100 = 10 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hM : reluSqMgfVal (33 / 100) < (13577 / 10000 : ℝ) := by
    rw [reluSqMgfVal, hrpow, hsqrt, inv_div]
    have hdiv : 10 / Real.sqrt 34 < 10 / 5.83 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) h34
    linarith
  have hexp : (13579 / 10000 : ℝ) ≤ Real.exp (306 / 1000) := by
    have h := Real.sum_le_exp_of_nonneg (x := (306 / 1000 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  linarith

private lemma numeric_log_17_10 :
    Real.log (17 / 10 : ℝ) ≤ 531 / 1000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (531 / 1000 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma numeric_log_165_100 :
    Real.log (165 / 100 : ℝ) ≤ 501 / 1000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (501 / 1000 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma cfc_sqrt_smul_one {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hsq : (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * (c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, sq]
  exact (CFC.sqrt_eq_iff _
    (ha := Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (sq_nonneg c)))
    (hb := Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hc))).mpr hsq

private lemma hasLaw_mulVec_stdGaussianMatrix {d k : ℕ} (z : Fin k → ℝ) :
    HasLaw (fun W : Matrix (Fin d) (Fin k) ℝ ↦ WithLp.toLp 2 (W *ᵥ z))
      (multivariateGaussian 0 ((‖WithLp.toLp 2 z‖ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (stdGaussianMatrix d k) := by
  refine ⟨by fun_prop, ?_⟩
  let colZ : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun j _ ↦ z j
  let I_d : Matrix (Fin d) (Fin d) ℝ := 1
  let I_k : Matrix (Fin k) (Fin k) ℝ := 1
  have hmat : (stdGaussianMatrix d k).map (fun W : Matrix (Fin d) (Fin k) ℝ ↦
      I_d * W * colZ + 0) =
      matrixNormalMeasure 0 (1 : Matrix (Fin d) (Fin d) ℝ) (colZᵀ * I_k * colZ) := by
    rw [stdGaussianMatrix_def]
    convert map_mul_mul_add_matrixNormalMeasure (0 : Matrix (Fin d) (Fin k) ℝ)
      Matrix.PosSemidef.one Matrix.PosSemidef.one I_d colZ 0 using 2 <;>
      simp [I_d]
  have hcolZ : colZᵀ * I_k * colZ = (‖WithLp.toLp 2 z‖ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b
    rw [Fin.eq_zero a, Fin.eq_zero b, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      EuclideanSpace.norm_sq_eq]
    simp [I_k, colZ, Matrix.mul_apply, sq]
  have hU_psd : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hV_psd : (colZᵀ * I_k * colZ).PosSemidef := by
    rw [hcolZ]; exact Matrix.PosSemidef.one.smul (sq_nonneg _)
  have hcol := map_col_matrixNormalMeasure (0 : Matrix (Fin d) (Fin 1) ℝ) hU_psd hV_psd 0
  have heq_f : (fun W : Matrix (Fin d) (Fin k) ℝ ↦ WithLp.toLp 2 (W *ᵥ z)) =
      (fun X : Matrix (Fin d) (Fin 1) ℝ ↦ WithLp.toLp 2 fun i ↦ X i 0) ∘
        (fun W : Matrix (Fin d) (Fin k) ℝ ↦ I_d * W * colZ + 0) := by
    funext W; ext i
    simp [I_d, colZ, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [heq_f, ← Measure.map_map (by fun_prop) (by fun_prop), hmat, hcol, hcolZ]
  congr 1
  ext i j; simp [mul_comm]

private lemma hasLaw_mulVec_scaledGaussianMatrix {n d : ℕ} (ν : ℝ) (u : Fin d → ℝ) :
    HasLaw (fun V : Matrix (Fin n) (Fin d) ℝ ↦ WithLp.toLp 2 (V *ᵥ u))
      (multivariateGaussian 0 ((ν ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2) •
        (1 : Matrix (Fin n) (Fin n) ℝ)))
      (scaledGaussianMatrix n d ν) := by
  refine ⟨by fun_prop, ?_⟩
  let colU : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun j _ ↦ u j
  let Iₙ : Matrix (Fin n) (Fin n) ℝ := 1
  let I_d : Matrix (Fin d) (Fin d) ℝ := 1
  have hU_psd : ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg _)
  have hmat : (scaledGaussianMatrix n d ν).map (fun V : Matrix (Fin n) (Fin d) ℝ ↦
      Iₙ * V * colU + 0) =
      matrixNormalMeasure 0 ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) (colUᵀ * I_d * colU) := by
    rw [scaledGaussianMatrix_eq_matrixNormalMeasure]
    convert map_mul_mul_add_matrixNormalMeasure (0 : Matrix (Fin n) (Fin d) ℝ)
      hU_psd Matrix.PosSemidef.one Iₙ colU 0 using 2 <;>
      simp [Iₙ]
  have hcolU : colUᵀ * I_d * colU = (‖WithLp.toLp 2 u‖ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b
    rw [Fin.eq_zero a, Fin.eq_zero b, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      EuclideanSpace.norm_sq_eq]
    simp [I_d, colU, Matrix.mul_apply, sq]
  have hV_psd : (colUᵀ * I_d * colU).PosSemidef := by
    rw [hcolU]; exact Matrix.PosSemidef.one.smul (sq_nonneg _)
  have hcol := map_col_matrixNormalMeasure (0 : Matrix (Fin n) (Fin 1) ℝ) hU_psd hV_psd 0
  have heq_f : (fun V : Matrix (Fin n) (Fin d) ℝ ↦ WithLp.toLp 2 (V *ᵥ u)) =
      (fun X : Matrix (Fin n) (Fin 1) ℝ ↦ WithLp.toLp 2 fun i ↦ X i 0) ∘
        (fun V : Matrix (Fin n) (Fin d) ℝ ↦ Iₙ * V * colU + 0) := by
    funext V; ext i
    simp [Iₙ, colU, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [heq_f, ← Measure.map_map (by fun_prop) (by fun_prop), hmat, hcol, hcolU]
  congr 1
  ext i j; simp; ring

private lemma map_norm_sq_multivariateGaussian_smul_one {n : ℕ} (v : ℝ≥0) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))).map (fun x ↦ ‖x‖ ^ 2) =
      (chiSquaredMeasure n).map ((v : ℝ) * ·) := by
  have hsqrt : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun g ↦ Real.sqrt (v : ℝ) • g) := by
    have h1 := multivariateGaussian_zero_eq_map_stdGaussian_sqrt (ι := Fin n)
      ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
    have hcfc : CFC.sqrt ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        Real.sqrt (v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      simpa only [Real.sq_sqrt v.coe_nonneg] using
        cfc_sqrt_smul_one (n := n) (Real.sqrt_nonneg (v : ℝ))
    rw [hcfc] at h1
    rw [h1]
    congr 1; funext g; ext i; simp
  rw [hsqrt, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ∘
        (fun g : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (v : ℝ) • g) =
      ((v : ℝ) * ·) ∘ (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖ ^ 2) := by
    funext g
    simp [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt v.coe_nonneg]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  have hlaw : HasLaw (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖ ^ 2)
      (chiSquaredMeasure n) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    simpa [finrank_euclideanSpace_fin] using
      (HasLaw.norm_sq_stdGaussian (E := EuclideanSpace ℝ (Fin n))
        ⟨aemeasurable_id, Measure.map_id⟩)
  rw [hlaw.map_eq]

private lemma map_relu_sq_sum_stdGaussianMatrix {d k : ℕ} {z : Fin k → ℝ} (hz : z ≠ 0) :
    (stdGaussianMatrix d k).map
        (fun W : Matrix (Fin d) (Fin k) ℝ ↦
          ∑ ℓ : Fin d, TauCeti.Probability.relu ((W *ᵥ z) ℓ) ^ 2) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
        (fun g : Fin d → ℝ ↦
          ‖WithLp.toLp 2 z‖ ^ 2 * ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2) := by
  have hz_norm_pos : 0 < ‖WithLp.toLp 2 z‖ := by
    rw [norm_pos_iff]
    exact fun h0 ↦ hz (funext fun j ↦ congrFun (congrArg WithLp.ofLp h0) j)
  have hmg := (hasLaw_mulVec_stdGaussianMatrix (d := d) z).map_eq
  have hsqrt : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((‖WithLp.toLp 2 z‖ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
        (fun g : Fin d → ℝ ↦ ‖WithLp.toLp 2 z‖ • WithLp.toLp 2 g) := by
    have h1 := multivariateGaussian_zero_eq_map_stdGaussian_sqrt (ι := Fin d)
      ((‖WithLp.toLp 2 z‖ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
    rw [cfc_sqrt_smul_one (n := d) (norm_nonneg _), ← map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (by fun_prop)] at h1
    rw [h1]
    congr 1; funext g; ext i; simp
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∑ ℓ : Fin d, TauCeti.Probability.relu (x.ofLp ℓ) ^ 2
  have hφ_meas : Measurable φ := by
    dsimp only [φ]
    refine Finset.measurable_sum _ fun ℓ _ ↦ ?_
    exact (measurable_relu.comp ((measurable_pi_apply ℓ).comp
      (WithLp.measurable_ofLp 2 _))).pow_const 2
  have hcomp1 : (fun W : Matrix (Fin d) (Fin k) ℝ ↦
      ∑ ℓ : Fin d, TauCeti.Probability.relu ((W *ᵥ z) ℓ) ^ 2) =
      φ ∘ (fun W ↦ WithLp.toLp 2 (W *ᵥ z)) := by funext W; rfl
  have hcomp2 : (fun g : Fin d → ℝ ↦
      ‖WithLp.toLp 2 z‖ ^ 2 * ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2) =
      φ ∘ (fun g ↦ ‖WithLp.toLp 2 z‖ • WithLp.toLp 2 g) := by
    funext g
    dsimp only [Function.comp_apply, φ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [TauCeti.Probability.relu_def, TauCeti.Probability.relu_def, ← mul_pow,
      mul_max_of_nonneg (g ℓ) 0 hz_norm_pos.le, mul_zero]
  rw [hcomp1, hcomp2, ← Measure.map_map hφ_meas (by fun_prop), hmg, hsqrt,
    Measure.map_map hφ_meas (by fun_prop)]

private lemma numeric_s33_gamma_one_bound :
    Real.exp (-(6 / 5 - 1 / 2 * Real.log (11 / 5 : ℝ))) * reluSqMgfVal (33 / 100) ≤
      Real.exp (-1 / 2) := by
  have h34 : (5.83095 : ℝ) < Real.sqrt 34 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrpow : (1 - 2 * (33 / 100 : ℝ)) ^ (-1 / 2 : ℝ) = (Real.sqrt (34 / 100))⁻¹ := by
    rw [show (1 - 2 * (33 / 100 : ℝ)) = 34 / 100 by norm_num, rpow_neg_half (by norm_num)]
  have hsqrt34 : Real.sqrt (34 / 100 : ℝ) = Real.sqrt 34 / 10 := by
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 100 = 10 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hM : reluSqMgfVal (33 / 100) < (13575 / 10000 : ℝ) := by
    rw [reluSqMgfVal, hrpow, hsqrt34, inv_div]
    have hdiv : 10 / Real.sqrt 34 < 10 / 5.83095 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) h34
    linarith
  have hsqrt22 : Real.sqrt (11 / 5 : ℝ) < (148324 / 100000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hprod : reluSqMgfVal (33 / 100) * Real.sqrt (11 / 5 : ℝ) ≤ (20136 / 10000 : ℝ) := by
    have h0 := mul_lt_mul' hM.le hsqrt22 (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have hexp7 : (20137 / 10000 : ℝ) ≤ Real.exp (7 / 10) := by
    have h := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hsqrt_exp : Real.exp (Real.log (11 / 5 : ℝ) / 2) = Real.sqrt (11 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have hpos : 0 < Real.sqrt (11 / 5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hle : reluSqMgfVal (33 / 100) ≤ Real.exp (7 / 10 - Real.log (11 / 5 : ℝ) / 2) := by
    calc reluSqMgfVal (33 / 100)
        ≤ Real.exp (7 / 10) / Real.sqrt (11 / 5 : ℝ) :=
          (le_div_iff₀ hpos).mpr (hprod.trans (by linarith))
      _ = Real.exp (7 / 10) / Real.exp (Real.log (11 / 5 : ℝ) / 2) := by rw [hsqrt_exp]
      _ = Real.exp (7 / 10 - Real.log (11 / 5 : ℝ) / 2) := (Real.exp_sub _ _).symm
  calc Real.exp (-(6 / 5 - 1 / 2 * Real.log (11 / 5 : ℝ))) * reluSqMgfVal (33 / 100)
      ≤ Real.exp (-(6 / 5 - 1 / 2 * Real.log (11 / 5 : ℝ))) *
          Real.exp (7 / 10 - Real.log (11 / 5 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-1 / 2) := by rw [← Real.exp_add]; congr 1; ring

private lemma numeric_s33_d2_n5_sum :
    Real.exp (-56 / 25) + Real.exp (-2 * (677 / 1000)) ≤ Real.exp (-1) := by
  have h1 : Real.exp (-(31 / 25 : ℝ)) ≤ 290 / 1000 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (x := (31 / 25 : ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h2 : Real.exp (-(354 / 1000 : ℝ)) ≤ 702 / 1000 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (x := (354 / 1000 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have he1 : Real.exp (-56 / 25 : ℝ) = Real.exp (-(31 / 25 : ℝ)) * Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have he2 : Real.exp (-2 * (677 / 1000 : ℝ)) = Real.exp (-(354 / 1000 : ℝ)) * Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [he1, he2, ← add_mul]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)

private lemma numeric_s33_d3_tail_sum {d : ℕ} (hd : 3 ≤ d) :
    Real.exp (-28 / 25 * (d : ℝ)) + Real.exp (-657 / 1000 * (d : ℝ)) ≤
      Real.exp (-(d : ℝ) / 2) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : Real.exp (-62 / 100 * (d : ℝ)) ≤ 16 / 100 := by
    have hle : Real.exp (-62 / 100 * (d : ℝ)) ≤ Real.exp (-62 / 100 * 3) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp : Real.exp (-62 / 100 * 3 : ℝ) ≤ 16 / 100 := by
      rw [show (-62 / 100 * 3 : ℝ) = -(186 / 100) by norm_num, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have h := Real.sum_le_exp_of_nonneg (x := (186 / 100 : ℝ)) (by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    exact hle.trans hexp
  have h2 : Real.exp (-157 / 1000 * (d : ℝ)) ≤ 625 / 1000 := by
    have hle : Real.exp (-157 / 1000 * (d : ℝ)) ≤ Real.exp (-157 / 1000 * 3) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp : Real.exp (-157 / 1000 * 3 : ℝ) ≤ 625 / 1000 := by
      rw [show (-157 / 1000 * 3 : ℝ) = -(471 / 1000) by norm_num, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have h := Real.sum_le_exp_of_nonneg (x := (471 / 1000 : ℝ)) (by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    exact hle.trans hexp
  have he1 : Real.exp (-28 / 25 * (d : ℝ)) =
      Real.exp (-62 / 100 * (d : ℝ)) * Real.exp (-(d : ℝ) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-657 / 1000 * (d : ℝ)) =
      Real.exp (-157 / 1000 * (d : ℝ)) * Real.exp (-(d : ℝ) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he1, he2, ← add_mul]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)

private lemma core_relu_chi2_bound {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ∫ g : Fin d → ℝ,
        (if 0 < ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2 then
          (chiSquaredMeasure n).real
            (Set.Ioi (4 * (d : ℝ) * (n : ℝ) /
              (∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2)))
         else 0)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ≤
      Real.exp (-(n : ℝ) / 2) + Real.exp (-(d : ℝ) / 2) := by
  let μ_g : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have : IsProbabilityMeasure (chiSquaredMeasure n) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  let X : (Fin d → ℝ) → ℝ := fun g ↦ ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2
  have hX_meas : Measurable X :=
    Finset.measurable_sum _ fun ℓ _ ↦ (measurable_relu.comp (measurable_pi_apply ℓ)).pow_const 2
  let F : (Fin d → ℝ) → ℝ := fun g ↦
    if 0 < X g then (chiSquaredMeasure n).real (Set.Ioi (4 * (d : ℝ) * (n : ℝ) / X g)) else 0
  have hanti_tail : Antitone fun t : ℝ ↦ (chiSquaredMeasure n).real (Set.Ioi t) :=
    fun a b hab ↦ measureReal_mono (Set.Ioi_subset_Ioi hab)
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_const hX_meas)
      (hanti_tail.measurable.comp (measurable_const.div hX_meas)) measurable_const
  have hF_nn : ∀ g, 0 ≤ F g := fun g ↦ by
    dsimp only [F]; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  have hF_le1 : ∀ g, F g ≤ 1 := fun g ↦ by
    dsimp only [F]; split_ifs <;> [exact measureReal_le_one; exact zero_le_one]
  have hF_int : Integrable F μ_g :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (.of_forall fun g ↦ by simpa [Real.norm_of_nonneg (hF_nn g)] using hF_le1 g)
  by_cases hd1 : d = 1
  · subst hd1
    let ind : (Fin 1 → ℝ) → ℝ := fun g ↦ (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ 1) (g 0)
    have hind_int : Integrable ind μ_g :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_Ioi.preimage (measurable_pi_apply 0))
    have hpt : ∀ g : Fin 1 → ℝ, F g ≤ ind g := fun g ↦ by
      by_cases hg0 : 0 < g 0
      · simpa only [ind, Set.indicator_of_mem (Set.mem_Ioi.mpr hg0)] using hF_le1 g
      · have hX0 : X g = 0 := by simp [X, TauCeti.Probability.relu_of_nonpos (not_lt.mp hg0)]
        simp [F, hX0, ind, Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hg0)]
    have hint_eq : ∫ g, ind g ∂μ_g = (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) := by
      have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
      rw [← integral_map hmp.measurable.aemeasurable
        (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable,
        hmp.map_eq, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
    have hhalf_le : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
      rw [show (-1 / 2 : ℝ) = -((2 : ℝ)⁻¹) by norm_num, Real.exp_neg]
      linarith [inv_anti₀ (Real.exp_pos _) hexp.le]
    calc ∫ g, F g ∂μ_g
        ≤ ∫ g, ind g ∂μ_g := integral_mono hF_int hind_int hpt
      _ = 1 / 2 := by rw [hint_eq, gaussianReal_zero_one_Ioi_zero]
      _ ≤ Real.exp (-1 / 2 : ℝ) := hhalf_le
      _ ≤ Real.exp (-(n : ℝ) / 2) + Real.exp (-(1 : ℕ) / 2) := by
          norm_num; exact (Real.exp_pos _).le
  · have hd2 : 2 ≤ d := by omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let E_tail : Set (Fin d → ℝ) := {g | 4 * (d : ℝ) ≤ X g}
    let E_mid : Set (Fin d → ℝ) := {g | 0 < X g ∧ X g < 4 * (d : ℝ)}
    have hEt_meas : MeasurableSet E_tail := measurableSet_le measurable_const hX_meas
    have hEm_meas : MeasurableSet E_mid :=
      (measurableSet_lt measurable_const hX_meas).inter (measurableSet_lt hX_meas measurable_const)
    have hpt_split : ∀ g, F g ≤ E_tail.indicator 1 g + E_mid.indicator F g := fun g ↦ by
      by_cases hXp : 0 < X g
      · by_cases h4 : 4 * (d : ℝ) ≤ X g
        · simp [E_tail, E_mid, h4, not_lt.mpr h4, hF_le1 g]
        · have hlt4 : X g < 4 * (d : ℝ) := not_le.mp h4
          simp [E_tail, E_mid, h4, hXp, hlt4]
      · simp only [F, hXp, ↓reduceIte]
        exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) g)
          (Set.indicator_nonneg (fun _ _ ↦ hF_nn _) g)
    have hterm1 : ∫ g, E_tail.indicator 1 g ∂μ_g ≤ Real.exp (-28 / 25 * (d : ℝ)) := by
      rw [integral_indicator_one hEt_meas]
      have hmark : μ_g.real E_tail ≤
          Real.exp (-(83 / 200 : ℝ) * (4 * (d : ℝ))) *
            ∫ g, Real.exp ((83 / 200 : ℝ) * X g) ∂μ_g := by
        have hint : Integrable (fun g ↦ Real.exp ((83 / 200 : ℝ) * X g)) μ_g :=
          integrable_exp_sum_relu_sq_pi (d := d) (t := 83 / 200) (by norm_num) (by norm_num)
        have hch := mul_meas_ge_le_integral_of_nonneg (μ := μ_g)
          (ae_of_all _ fun g ↦ (Real.exp_pos _).le) hint
          (Real.exp ((83 / 200 : ℝ) * (4 * (d : ℝ))))
        have hsub : E_tail ⊆ {g | Real.exp ((83 / 200 : ℝ) * (4 * (d : ℝ))) ≤
            Real.exp ((83 / 200 : ℝ) * X g)} := fun g hg ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg (by norm_num))
        have hle := (measureReal_mono hsub).trans ((le_div_iff₀' (Real.exp_pos _)).mpr hch)
        rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm] at hle
        simpa only [neg_mul] using hle
      rw [mgf_sum_relu_sq_pi (by norm_num) (by norm_num)] at hmark
      have hexp_d : Real.exp (-(83 / 200 : ℝ) * (4 * (d : ℝ))) * reluSqMgfVal (83 / 200) ^ d =
          (Real.exp (-(4 * (83 / 200 : ℝ))) * reluSqMgfVal (83 / 200)) ^ d := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 1; ring_nf
      calc μ_g.real E_tail
          ≤ (Real.exp (-(4 * (83 / 200 : ℝ))) * reluSqMgfVal (83 / 200)) ^ d := by
            rwa [hexp_d] at hmark
        _ ≤ Real.exp (-28 / 25) ^ d :=
            pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
              (reluSqMgfVal_pos (by norm_num)).le) exp_tail_reluSq_step d
        _ = Real.exp (-28 / 25 * (d : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hmid_gen : ∀ u_t : ℝ, 0 < u_t → u_t ≤ 4 →
        let B := 2 / u_t ^ 2 - (2 * u_t)⁻¹
        let A := (4 / u_t - 1 - Real.log (4 / u_t)) / 2 + B * u_t
        0 ≤ B → 2 * (((n : ℝ) / (d : ℝ)) * B) < 1 →
        ∫ g, E_mid.indicator F g ∂μ_g ≤
          Real.exp (-(n : ℝ) * A) * reluSqMgfVal (((n : ℝ) / (d : ℝ)) * B) ^ d := by
      intro u_t hut0 hut4 B A hB0 hBd
      have hlam_nn : 0 ≤ ((n : ℝ) / (d : ℝ)) * B := mul_nonneg (div_nonneg hn_pos.le hd_pos.le) hB0
      have hint_exp := integrable_exp_sum_relu_sq_pi (d := d) hlam_nn hBd
      have hpt_mid : ∀ g, E_mid.indicator F g ≤
          Real.exp (-(n : ℝ) * A) * Real.exp (((n : ℝ) / (d : ℝ)) * B * X g) := fun g ↦ by
        by_cases hg : g ∈ E_mid
        · simp only [Set.indicator_of_mem hg, F, hg.1, ↓reduceIte]
          let u : ℝ := X g / (d : ℝ)
          have hu0 : 0 < u := div_pos hg.1 hd_pos
          have hu4 : u < 4 := (div_lt_iff₀ hd_pos).mpr hg.2
          have hx_ge1 : 1 ≤ 4 / u := (one_le_div hu0).mpr hu4.le
          have harg : 4 * (d : ℝ) * (n : ℝ) / X g = (n : ℝ) * (4 / u) := by
            dsimp only [u]; field_simp [hd_pos.ne', hg.1.ne']
          rw [harg]
          have hchi := chiSquaredMeasure_Ioi_mul_le hn_pos hx_ge1
          have htan := tangent_chiSquaredPsi_div hu0 hut0 hut4
          have hexp_le : -((n : ℝ) / 2) * chiSquaredPsi (4 / u) ≤
              -(n : ℝ) * A + ((n : ℝ) / (d : ℝ)) * B * X g := by
            have hmul := mul_le_mul_of_nonneg_left htan hn_pos.le
            have hXu : X g = (d : ℝ) * u := by dsimp only [u]; field_simp [hd_pos.ne']
            rw [hXu] at *; dsimp only [A, B] at *; field_simp [hd_pos.ne'] at hmul ⊢; linarith
          calc (chiSquaredMeasure n).real (Set.Ioi ((n : ℝ) * (4 / u)))
              ≤ Real.exp (-((n : ℝ) / 2) * chiSquaredPsi (4 / u)) := hchi
            _ ≤ Real.exp (-(n : ℝ) * A + ((n : ℝ) / (d : ℝ)) * B * X g) :=
                Real.exp_le_exp.mpr hexp_le
            _ = Real.exp (-(n : ℝ) * A) * Real.exp (((n : ℝ) / (d : ℝ)) * B * X g) :=
                Real.exp_add _ _
        · simp only [Set.indicator_of_notMem hg]
          positivity
      calc ∫ g, E_mid.indicator F g ∂μ_g
          ≤ ∫ g, Real.exp (-(n : ℝ) * A) * Real.exp (((n : ℝ) / (d : ℝ)) * B * X g) ∂μ_g :=
            integral_mono (hF_int.indicator hEm_meas) (hint_exp.const_mul _) hpt_mid
        _ = Real.exp (-(n : ℝ) * A) * reluSqMgfVal (((n : ℝ) / (d : ℝ)) * B) ^ d := by
            rw [integral_const_mul, mgf_sum_relu_sq_pi hlam_nn hBd]
    have hint_sum : ∫ g, F g ∂μ_g ≤
        ∫ g, E_tail.indicator 1 g ∂μ_g + ∫ g, E_mid.indicator F g ∂μ_g := by
      have h1 : Integrable (E_tail.indicator (1 : (Fin d → ℝ) → ℝ)) μ_g :=
        (integrable_const (1 : ℝ)).indicator hEt_meas
      have h2 : Integrable (E_mid.indicator F) μ_g := hF_int.indicator hEm_meas
      rw [← integral_add h1 h2]
      exact integral_mono hF_int (h1.add h2) hpt_split
    by_cases hnd : n ≤ d
    · let u_t : ℝ := 91 / 50
      let B : ℝ := 2 / u_t ^ 2 - (2 * u_t)⁻¹
      let A : ℝ := (4 / u_t - 1 - Real.log (4 / u_t)) / 2 + B * u_t
      have hB0 : 0 ≤ B := by dsimp only [B, u_t]; norm_num
      have hB_lt : 2 * B < 1 := by dsimp only [B, u_t]; norm_num
      have hp0 : 0 < (n : ℝ) / (d : ℝ) := div_pos hn_pos hd_pos
      have hp1 : (n : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (Nat.cast_le.mpr hnd)
      have hBd : 2 * (((n : ℝ) / (d : ℝ)) * B) < 1 := by nlinarith
      have hterm2 := hmid_gen u_t (by norm_num) (by norm_num) hB0 hBd
      have hrpow := mgf_relu_rpow_le hB0 hB_lt hp0 hp1
      have hpow_d : reluSqMgfVal (((n : ℝ) / (d : ℝ)) * B) ^ d ≤ reluSqMgfVal B ^ n := by
        have h1 : reluSqMgfVal (((n : ℝ) / (d : ℝ)) * B) ^ (d : ℝ) ≤
            (reluSqMgfVal B ^ ((n : ℝ) / (d : ℝ))) ^ (d : ℝ) :=
          Real.rpow_le_rpow (reluSqMgfVal_pos hBd).le hrpow hd_pos.le
        rw [← Real.rpow_mul (reluSqMgfVal_pos hB_lt).le, div_mul_cancel₀ _ hd_pos.ne',
          Real.rpow_natCast, Real.rpow_natCast] at h1
        exact h1
      have hterm2_n : ∫ g, E_mid.indicator F g ∂μ_g ≤ Real.exp (-(n : ℝ) / 2) := by
        calc ∫ g, E_mid.indicator F g ∂μ_g
            ≤ Real.exp (-(n : ℝ) * A) * reluSqMgfVal B ^ n :=
              hterm2.trans (mul_le_mul_of_nonneg_left hpow_d (Real.exp_pos _).le)
          _ = (Real.exp (-A) * reluSqMgfVal B) ^ n := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 1; ring_nf
          _ ≤ Real.exp (-1 / 2) ^ n :=
              pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
                (reluSqMgfVal_pos hB_lt).le) exp_d_ge_n_bound n
          _ = Real.exp (-(n : ℝ) / 2) := by rw [← Real.exp_nat_mul]; ring_nf
      have hterm1_d : Real.exp (-28 / 25 * (d : ℝ)) ≤ Real.exp (-(d : ℝ) / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith [hint_sum, hterm1, hterm1_d, hterm2_n]
    · have hdn : d < n := Nat.lt_of_not_ge hnd
      let s : ℝ := 33 / 100
      let γ : ℝ := (d : ℝ) / (n : ℝ)
      let b : ℝ := s * γ
      let x : ℝ := (1 + Real.sqrt (1 + 32 * b)) / 2
      let u_t : ℝ := 4 / x
      have hγ0 : 0 < γ := div_pos hd_pos hn_pos
      have hγ1 : γ < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hdn)
      have hb0 : 0 < b := mul_pos (by norm_num) hγ0
      have hb_le : b ≤ 33 / 100 := by dsimp only [b, s]; nlinarith
      have hsq_x : x * (x - 1) = 8 * b := by
        dsimp only [x]; nlinarith [Real.sq_sqrt (show 0 ≤ 1 + 32 * b by linarith)]
      have hx1 : 1 < x := by
        dsimp only [x]
        have h1 : 1 < Real.sqrt (1 + 32 * b) := by rw [Real.lt_sqrt (by norm_num)]; linarith
        linarith
      have hx22 : x ≤ 11 / 5 := by
        dsimp only [x]
        have h1 : Real.sqrt (1 + 32 * b) ≤ 17 / 5 := by
          rw [Real.sqrt_le_left (by norm_num)]; linarith
        linarith
      have hut0 : 0 < u_t := div_pos (by norm_num) (zero_lt_one.trans hx1)
      have hut4 : u_t ≤ 4 := (div_le_iff₀ (zero_lt_one.trans hx1)).mpr (by linarith)
      let B : ℝ := 2 / u_t ^ 2 - (2 * u_t)⁻¹
      let A : ℝ := (4 / u_t - 1 - Real.log (4 / u_t)) / 2 + B * u_t
      have hB_eq : B = b := by
        dsimp only [B, u_t]
        rw [show 2 / (4 / x) ^ 2 - (2 * (4 / x))⁻¹ = x * (x - 1) / 8 by
          field_simp [hut0.ne', (zero_lt_one.trans hx1).ne']; ring, hsq_x]
        ring
      have hB_nd : ((n : ℝ) / (d : ℝ)) * B = s := by
        rw [hB_eq]; dsimp only [b, γ]; field_simp [hd_pos.ne', hn_pos.ne']
      have hA_eq : A = x - 1 - 1 / 2 * Real.log x := by
        have hx_ne : x ≠ 0 := (zero_lt_one.trans hx1).ne'
        have h4x : (4 : ℝ) / (4 / x) = x := by field_simp [hx_ne]
        dsimp only [A, u_t]
        rw [hB_eq, h4x]
        have : 8 * b = x * (x - 1) := hsq_x.symm
        field_simp [hx_ne]; linarith
      have hnA_eq : (n : ℝ) * A =
          (d : ℝ) * (8 * s * ((x - 1 - 1 / 2 * Real.log x) / (x * (x - 1)))) := by
        rw [hA_eq, hsq_x]; dsimp only [b, γ]
        field_simp [hd_pos.ne', hn_pos.ne', hb0.ne', (show s ≠ 0 by dsimp only [s]; norm_num)]
      have hB_nn : 0 ≤ 2 / u_t ^ 2 - (2 * u_t)⁻¹ := by change 0 ≤ B; rw [hB_eq]; exact hb0.le
      have hterm2_raw := hmid_gen u_t hut0 hut4 hB_nn
        (by rw [hB_nd]; dsimp only [s]; norm_num)
      rw [hB_nd] at hterm2_raw
      let H := (x - 1 - 1 / 2 * Real.log x) / (x * (x - 1))
      have hterm2_pow : ∫ g, E_mid.indicator F g ∂μ_g ≤
          (Real.exp (-(8 * s * H)) * reluSqMgfVal s) ^ d := by
        calc ∫ g, E_mid.indicator F g ∂μ_g
            ≤ Real.exp (-(n : ℝ) * A) * reluSqMgfVal s ^ d := hterm2_raw
          _ = Real.exp (-((d : ℝ) * (8 * s * H))) * reluSqMgfVal s ^ d := by
              rw [show -(n : ℝ) * A = -((n : ℝ) * A) by ring, hnA_eq]
          _ = (Real.exp (-(8 * s * H)) * reluSqMgfVal s) ^ d := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 1; ring_nf
      by_cases hn_small : (n : ℝ) ≤ (224 / 100 : ℝ) * (d : ℝ)
      · have hH_ge : (11 / 5 - 1 - 1 / 2 * Real.log (11 / 5 : ℝ)) /
            ((11 / 5 : ℝ) * (11 / 5 - 1)) ≤ H :=
          antitoneOn_h_chi hx1 (by norm_num : (11 / 5 : ℝ) ∈ Set.Ioi 1) hx22
        have h8sH : 6 / 5 - 1 / 2 * Real.log (11 / 5 : ℝ) ≤ 8 * s * H := by
          have := mul_le_mul_of_nonneg_left hH_ge (by dsimp only [s]; norm_num : 0 ≤ 8 * s)
          dsimp only [s] at this
          linarith [show (8 * (33 / 100 : ℝ)) *
            ((11 / 5 - 1 - 1 / 2 * Real.log (11 / 5 : ℝ)) /
              ((11 / 5 : ℝ) * (11 / 5 - 1))) = 6 / 5 - 1 / 2 * Real.log (11 / 5 : ℝ) by ring]
        have hbase : Real.exp (-(8 * s * H)) * reluSqMgfVal s ≤ Real.exp (-1 / 2) :=
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
            (reluSqMgfVal_pos (by dsimp only [s]; norm_num)).le).trans numeric_s33_gamma_one_bound
        have hterm2_d : ∫ g, E_mid.indicator F g ∂μ_g ≤ Real.exp (-(d : ℝ) / 2) :=
          hterm2_pow.trans ((pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
            (reluSqMgfVal_pos (by dsimp only [s]; norm_num)).le) hbase d).trans_eq
            (by rw [← Real.exp_nat_mul]; ring_nf))
        have hterm1_n : Real.exp (-28 / 25 * (d : ℝ)) ≤ Real.exp (-(n : ℝ) / 2) :=
          Real.exp_le_exp.mpr (by linarith)
        change ∫ g, F g ∂μ_g ≤ Real.exp (-(n : ℝ) / 2) + Real.exp (-(d : ℝ) / 2)
        linarith [hint_sum, hterm1, hterm1_n, hterm2_d]
      · have hn_big : (224 / 100 : ℝ) * (d : ℝ) < (n : ℝ) := not_le.mp hn_small
        by_cases hd2_eq : d = 2
        · subst hd2_eq
          have hn5 : (5 : ℝ) ≤ (n : ℝ) := by
            have : (112 / 25 : ℝ) < (n : ℝ) := by norm_num at hn_big; exact hn_big
            have : (5 : ℕ) ≤ n := by
              by_contra hlt
              have hle4 : n ≤ 4 := Nat.lt_succ_iff.mp (not_le.mp hlt)
              have : (n : ℝ) ≤ 4 := by exact_mod_cast hle4
              linarith
            exact_mod_cast this
          have hγ_le : γ ≤ 2 / 5 := by
            dsimp only [γ]; rw [div_le_iff₀ hn_pos]; norm_num; linarith
          have hx_le : x ≤ 165 / 100 := by
            dsimp only [x]
            have hsq : Real.sqrt (1 + 32 * b) ≤ 23 / 10 := by
              rw [Real.sqrt_le_left (by norm_num)]; dsimp only [b, s]; nlinarith [hγ_le]
            linarith
          have hH_ge : (165 / 100 - 1 - 1 / 2 * Real.log (165 / 100 : ℝ)) /
              ((165 / 100 : ℝ) * (165 / 100 - 1)) ≤ H :=
            antitoneOn_h_chi hx1 (by norm_num : (165 / 100 : ℝ) ∈ Set.Ioi 1) hx_le
          have h8sH : 983 / 1000 ≤ 8 * s * H := by
            have hnum : 3995 / 10000 ≤ 165 / 100 - 1 - 1 / 2 * Real.log (165 / 100 : ℝ) := by
              linarith [numeric_log_165_100]
            have hden : 0 < (165 / 100 : ℝ) * (165 / 100 - 1) := by norm_num
            have hdiv := (div_le_div_of_nonneg_right hnum hden.le).trans hH_ge
            have h1 := mul_le_mul_of_nonneg_left hdiv (by dsimp only [s]; norm_num : 0 ≤ 8 * s)
            dsimp only [s] at h1; norm_num at h1 ⊢; linarith
          have hbase : Real.exp (-(8 * s * H)) * reluSqMgfVal s ≤ Real.exp (-677 / 1000) := by
            calc Real.exp (-(8 * s * H)) * reluSqMgfVal s
                ≤ Real.exp (-983 / 1000) * Real.exp (306 / 1000) :=
                  mul_le_mul (Real.exp_le_exp.mpr (by linarith)) numeric_s33_logM_le
                    (reluSqMgfVal_pos (by dsimp only [s]; norm_num)).le (Real.exp_pos _).le
              _ = Real.exp (-677 / 1000) := by rw [← Real.exp_add]; congr 1; norm_num
          have hterm2_d : ∫ g, E_mid.indicator F g ∂μ_g ≤ Real.exp (-2 * (677 / 1000)) :=
            hterm2_pow.trans ((pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
              (reluSqMgfVal_pos (by dsimp only [s]; norm_num)).le) hbase 2).trans_eq
              (by rw [← Real.exp_nat_mul]; congr 1; ring))
          have hd2_exp : Real.exp (-((2 : ℕ) : ℝ) / 2) = Real.exp (-1) := by norm_num
          have ht1 : Real.exp (-28 / 25 * ((2 : ℕ) : ℝ)) = Real.exp (-56 / 25) := by
            congr 1; norm_num
          have hpos_n : 0 ≤ Real.exp (-(n : ℝ) / 2) := (Real.exp_pos _).le
          change ∫ g, F g ∂μ_g ≤ Real.exp (-(n : ℝ) / 2) + Real.exp (-((2 : ℕ) : ℝ) / 2)
          rw [hd2_exp]
          have hbound : ∫ g, F g ∂μ_g ≤ Real.exp (-56 / 25) + Real.exp (-2 * (677 / 1000)) := by
            linarith [hint_sum, hterm1, hterm2_d, ht1]
          linarith [hbound, numeric_s33_d2_n5_sum, hpos_n]
        · have hd3 : 3 ≤ d := by omega
          have hγ_le : γ ≤ 100 / 224 := by
            dsimp only [γ]; rw [div_le_iff₀ hn_pos]; linarith
          have hx_le : x ≤ 17 / 10 := by
            dsimp only [x]
            have hsq : Real.sqrt (1 + 32 * b) ≤ 24 / 10 := by
              rw [Real.sqrt_le_left (by norm_num)]; dsimp only [b, s]; nlinarith [hγ_le]
            linarith
          have hH_ge : (17 / 10 - 1 - 1 / 2 * Real.log (17 / 10 : ℝ)) /
              ((17 / 10 : ℝ) * (17 / 10 - 1)) ≤ H :=
            antitoneOn_h_chi hx1 (by norm_num : (17 / 10 : ℝ) ∈ Set.Ioi 1) hx_le
          have h8sH : 963 / 1000 ≤ 8 * s * H := by
            have hnum : 4345 / 10000 ≤ 17 / 10 - 1 - 1 / 2 * Real.log (17 / 10 : ℝ) := by
              linarith [numeric_log_17_10]
            have hden : 0 < (17 / 10 : ℝ) * (17 / 10 - 1) := by norm_num
            have hdiv := (div_le_div_of_nonneg_right hnum hden.le).trans hH_ge
            have h1 := mul_le_mul_of_nonneg_left hdiv (by dsimp only [s]; norm_num : 0 ≤ 8 * s)
            dsimp only [s] at h1; norm_num at h1 ⊢; linarith
          have hbase : Real.exp (-(8 * s * H)) * reluSqMgfVal s ≤ Real.exp (-657 / 1000) := by
            calc Real.exp (-(8 * s * H)) * reluSqMgfVal s
                ≤ Real.exp (-963 / 1000) * Real.exp (306 / 1000) :=
                  mul_le_mul (Real.exp_le_exp.mpr (by linarith)) numeric_s33_logM_le
                    (reluSqMgfVal_pos (by dsimp only [s]; norm_num)).le (Real.exp_pos _).le
              _ = Real.exp (-657 / 1000) := by rw [← Real.exp_add]; congr 1; norm_num
          have hterm2_d : ∫ g, E_mid.indicator F g ∂μ_g ≤ Real.exp (-657 / 1000 * (d : ℝ)) :=
            hterm2_pow.trans ((pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
              (reluSqMgfVal_pos (by dsimp only [s]; norm_num)).le) hbase d).trans_eq
              (by rw [← Real.exp_nat_mul]; congr 1; ring))
          have hsum_d := numeric_s33_d3_tail_sum hd3
          have hpos_n : 0 ≤ Real.exp (-(n : ℝ) / 2) := (Real.exp_pos _).le
          change ∫ g, F g ∂μ_g ≤ Real.exp (-(n : ℝ) / 2) + Real.exp (-(d : ℝ) / 2)
          linarith [hint_sum, hterm1, hterm2_d, hsum_d, hpos_n]

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Lemma C.4** (`proofs.tex:74-79, 275-304`): with independent
`V ~ scaledGaussianMatrix n d ν` (`ν = ‖y‖₂ / (√(dn) ‖z‖₂)`) and `W ~ stdGaussianMatrix d k`,
the initial residual satisfies `‖V φ(Wz) - y‖₂ ≤ 3 ‖y‖₂` with probability at least
`1 - exp (-n / 2) - exp (-d / 2)` for all `n, d ≥ 1`. -/
theorem lemma_init {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (z : Fin k → ℝ) (y : Fin n → ℝ) :
    let ν : ℝ := (Real.sqrt ((d : ℝ) * (n : ℝ)))⁻¹ *
      (‖WithLp.toLp 2 y‖ / ‖WithLp.toLp 2 z‖)
    ((scaledGaussianMatrix n d ν).prod (stdGaussianMatrix d k)).real
        {p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ |
          ‖WithLp.toLp 2 (dipResidual p.1 z y p.2)‖ ≤ 3 * ‖WithLp.toLp 2 y‖} ≥
      1 - Real.exp (-(n : ℝ) / 2) - Real.exp (-(d : ℝ) / 2) := by
  intro ν
  have : IsProbabilityMeasure (chiSquaredMeasure n) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  let μV := scaledGaussianMatrix n d ν
  let μW := stdGaussianMatrix d k
  let G_good : Set (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ) :=
    {p | ‖WithLp.toLp 2 (dipResidual p.1 z y p.2)‖ ≤ 3 * ‖WithLp.toLp 2 y‖}
  have hnorm_eq : ∀ v : Fin n → ℝ,
      ‖WithLp.toLp 2 v‖ = Real.sqrt (∑ i : Fin n, v i ^ 2) := fun v ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hfst : ∀ i ℓ, Continuous
      (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦ p.1 i ℓ) :=
    fun i ℓ ↦ (continuous_apply ℓ).comp ((continuous_apply i).comp
      (continuous_fst : Continuous
        (fun p : (Fin n → Fin d → ℝ) × Matrix (Fin d) (Fin k) ℝ ↦ p.1)))
  have hsnd : ∀ ℓ j, Continuous
      (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦ p.2 ℓ j) :=
    fun ℓ j ↦ (continuous_apply j).comp ((continuous_apply ℓ).comp
      (continuous_snd : Continuous
        (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin d → Fin k → ℝ) ↦ p.2)))
  have hcont_out : Continuous (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
      ‖WithLp.toLp 2 (dipOutput p.1 z p.2)‖) := by
    simp_rw [hnorm_eq]
    refine continuous_sqrt.comp (continuous_finset_sum_real Finset.univ fun i _ ↦ ?_)
    simp_rw [dipOutput_apply]
    refine (continuous_finset_sum_real Finset.univ fun ℓ _ ↦ ?_).pow 2
    exact (hfst i ℓ).mul (continuous_relu.comp
      (continuous_finset_sum_real Finset.univ fun j _ ↦ (hsnd ℓ j).mul continuous_const))
  have hcont_res : Continuous (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
      ‖WithLp.toLp 2 (dipResidual p.1 z y p.2)‖) := by
    simp_rw [hnorm_eq]
    refine continuous_sqrt.comp (continuous_finset_sum_real Finset.univ fun i _ ↦ ?_)
    simp_rw [dipResidual_apply, dipOutput_apply]
    refine ((continuous_finset_sum_real Finset.univ fun ℓ _ ↦ ?_).sub continuous_const).pow 2
    exact (hfst i ℓ).mul (continuous_relu.comp
      (continuous_finset_sum_real Finset.univ fun j _ ↦ (hsnd ℓ j).mul continuous_const))
  have hG_meas : MeasurableSet G_good := measurableSet_le hcont_res.measurable measurable_const
  change (μV.prod μW).real G_good ≥ _
  by_cases hz : z = 0
  · have hall : G_good = Set.univ := by
      ext ⟨V, W⟩
      simp only [G_good, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hres : WithLp.toLp 2 (dipResidual V z y W) = -WithLp.toLp 2 y := by
        ext i; simp [dipResidual_apply, dipOutput_apply, hz]
      rw [hres, norm_neg]; linarith [norm_nonneg (WithLp.toLp 2 y)]
    rw [hall, probReal_univ]
    linarith [(Real.exp_pos (-(n : ℝ) / 2)).le, (Real.exp_pos (-(d : ℝ) / 2)).le]
  by_cases hy : y = 0
  · have hν0 : ν = 0 := by simp [ν, hy]
    have hdir : μV = Measure.dirac 0 := by dsimp only [μV]; rw [hν0, scaledGaussianMatrix_zero]
    have hres0 : ∀ W : Matrix (Fin d) (Fin k) ℝ, dipResidual (n := n) 0 z 0 W = 0 := fun W ↦ by
      ext i; simp [dipResidual_apply, dipOutput_apply]
    have hprod : (μV.prod μW).real G_good = 1 := by
      rw [hdir, Measure.real_def, Measure.prod_apply hG_meas, lintegral_dirac]
      have hpre : (fun W ↦ ((0 : Matrix (Fin n) (Fin d) ℝ), W)) ⁻¹' G_good = Set.univ := by
        ext W; simp [G_good, hy, hres0 W, WithLp.toLp_zero]
      rw [hpre, measure_univ, ENNReal.toReal_one]
    rw [hprod]
    linarith [(Real.exp_pos (-(n : ℝ) / 2)).le, (Real.exp_pos (-(d : ℝ) / 2)).le]
  have hz_pos : 0 < ‖WithLp.toLp 2 z‖ := by
    rw [norm_pos_iff]
    exact fun h0 ↦ hz (funext fun j ↦ congrFun (congrArg WithLp.ofLp h0) j)
  have hy_pos : 0 < ‖WithLp.toLp 2 y‖ := by
    rw [norm_pos_iff]
    exact fun h0 ↦ hy (funext fun i ↦ congrFun (congrArg WithLp.ofLp h0) i)
  have hbad_compl : G_goodᶜ ⊆
      {p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ |
        2 * ‖WithLp.toLp 2 y‖ < ‖WithLp.toLp 2 (dipOutput p.1 z p.2)‖} := by
    rintro ⟨V, W⟩ hp
    simp only [G_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp ⊢
    have hvec : WithLp.toLp 2 (dipResidual V z y W) =
        WithLp.toLp 2 (dipOutput V z W) - WithLp.toLp 2 y := by
      ext i; simp [dipResidual_apply]
    linarith [hvec ▸ norm_sub_le (WithLp.toLp 2 (dipOutput V z W)) (WithLp.toLp 2 y)]
  let B_bad : Set (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ) :=
    {p | 2 * ‖WithLp.toLp 2 y‖ < ‖WithLp.toLp 2 (dipOutput p.1 z p.2)‖}
  have hB_meas : MeasurableSet B_bad := measurableSet_lt measurable_const hcont_out.measurable
  have hbad_real : (μV.prod μW).real B_bad ≤
      Real.exp (-(n : ℝ) / 2) + Real.exp (-(d : ℝ) / 2) := by
    have hton : (μV.prod μW).real B_bad =
        ∫ W : Matrix (Fin d) (Fin k) ℝ,
          μV.real {V : Matrix (Fin n) (Fin d) ℝ | (V, W) ∈ B_bad} ∂μW := by
      rw [Measure.real_def, Measure.prod_apply_symm hB_meas]
      rw [← integral_toReal (measurable_measure_prodMk_right hB_meas).aemeasurable
        (.of_forall fun _ ↦ measure_lt_top μV _)]
      rfl
    let relSum : Matrix (Fin d) (Fin k) ℝ → ℝ := fun W ↦
      ∑ ℓ : Fin d, TauCeti.Probability.relu ((W *ᵥ z) ℓ) ^ 2
    have hrel_meas : Measurable relSum := by
      dsimp only [relSum]; simp_rw [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun ℓ _ ↦ (measurable_relu.comp
        (Finset.measurable_sum _ fun j _ ↦
          (Matrix.measurable_apply (i := ℓ) (j := j)).mul_const _)).pow_const 2
    have hpi_meas : Measurable (fun g : Fin d → ℝ ↦
        ‖WithLp.toLp 2 z‖ ^ 2 * ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2) :=
      measurable_const.mul (Finset.measurable_sum _ fun ℓ _ ↦
        (measurable_relu.comp (measurable_pi_apply ℓ)).pow_const 2)
    have hslice_le : ∀ W : Matrix (Fin d) (Fin k) ℝ,
        μV.real {V : Matrix (Fin n) (Fin d) ℝ | (V, W) ∈ B_bad} ≤
          if 0 < relSum W then
            (chiSquaredMeasure n).real
              (Set.Ioi (4 * (d : ℝ) * (n : ℝ) * ‖WithLp.toLp 2 z‖ ^ 2 / relSum W))
          else 0 := fun W ↦ by
      let u := TauCeti.Probability.reluVec (W *ᵥ z)
      have hu_norm_sq : ‖WithLp.toLp 2 u‖ ^ 2 = relSum W := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        simp [u, Real.norm_eq_abs, sq_abs]
      by_cases hXp : 0 < relSum W
      · simp only [hXp, ↓reduceIte]
        have hν_pos : 0 < ν := by dsimp only [ν]; positivity
        let σSq : ℝ≥0 := (ν ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2).toNNReal
        have hσ_eq : (σSq : ℝ) = ν ^ 2 * relSum W := by
          simp [σSq, hu_norm_sq, max_eq_left (mul_nonneg (sq_nonneg _) hXp.le)]
        have hσ_pos : 0 < (σSq : ℝ) := by rw [hσ_eq]; positivity
        have hlaw_V : (μV).map (fun V ↦ ‖WithLp.toLp 2 (V *ᵥ u)‖ ^ 2) =
            (chiSquaredMeasure n).map ((σSq : ℝ) * ·) := by
          have h1 := (hasLaw_mulVec_scaledGaussianMatrix (n := n) (d := d) ν u).map_eq
          have hnorm_map := map_norm_sq_multivariateGaussian_smul_one (n := n) σSq
          have hcomp : (fun V : Matrix (Fin n) (Fin d) ℝ ↦ ‖WithLp.toLp 2 (V *ᵥ u)‖ ^ 2) =
              (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ∘
                (fun V ↦ WithLp.toLp 2 (V *ᵥ u)) := rfl
          rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), h1]
          simpa [hσ_eq, hu_norm_sq] using hnorm_map
        have hset_eq : {V : Matrix (Fin n) (Fin d) ℝ | (V, W) ∈ B_bad} =
            (fun V ↦ ‖WithLp.toLp 2 (V *ᵥ u)‖ ^ 2) ⁻¹'
              Set.Ioi (4 * ‖WithLp.toLp 2 y‖ ^ 2) := by
          ext V
          simp only [B_bad, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, dipOutput_def, u]
          constructor <;> intro h
          · have hsq : (2 * ‖WithLp.toLp 2 y‖) ^ 2 < ‖WithLp.toLp 2 (V *ᵥ u)‖ ^ 2 :=
              pow_lt_pow_left₀ h (by positivity) two_ne_zero
            linarith [show (2 * ‖WithLp.toLp 2 y‖) ^ 2 = 4 * ‖WithLp.toLp 2 y‖ ^ 2 by ring]
          · have hsq : (2 * ‖WithLp.toLp 2 y‖) ^ 2 < ‖WithLp.toLp 2 (V *ᵥ u)‖ ^ 2 := by linarith
            exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
        have hthr : 4 * ‖WithLp.toLp 2 y‖ ^ 2 / (σSq : ℝ) =
            4 * (d : ℝ) * (n : ℝ) * ‖WithLp.toLp 2 z‖ ^ 2 / relSum W := by
          rw [hσ_eq]; dsimp only [ν]
          rw [mul_pow, inv_pow,
            Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg n)), div_pow]
          field_simp [hz_pos.ne', hy_pos.ne', hXp.ne',
            (Nat.cast_pos.mpr hd).ne', (Nat.cast_pos.mpr hn).ne']
        have hmeas_norm : Measurable (fun V : Matrix (Fin n) (Fin d) ℝ ↦
            ‖WithLp.toLp 2 (V *ᵥ u)‖ ^ 2) := by fun_prop
        rw [hset_eq, Measure.real, ← Measure.map_apply hmeas_norm measurableSet_Ioi, hlaw_V,
          Measure.map_apply (measurable_const_mul _) measurableSet_Ioi]
        have hpre : ((σSq : ℝ) * ·) ⁻¹' Set.Ioi (4 * ‖WithLp.toLp 2 y‖ ^ 2) =
            Set.Ioi (4 * (d : ℝ) * (n : ℝ) * ‖WithLp.toLp 2 z‖ ^ 2 / relSum W) := by
          ext t
          rw [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioi, ← hthr, div_lt_iff₀' hσ_pos]
        rw [hpre]
        rfl
      · have hX0 : relSum W = 0 := le_antisymm (not_lt.mp hXp)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hu0 : u = 0 := by
          have hnorm0 : ‖WithLp.toLp 2 u‖ ^ 2 = 0 := hu_norm_sq.trans hX0
          have h0 : WithLp.toLp 2 u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
          ext ℓ; exact congrFun (congrArg WithLp.ofLp h0) ℓ
        have hemp : {V : Matrix (Fin n) (Fin d) ℝ | (V, W) ∈ B_bad} = ∅ := by
          ext V
          simp only [B_bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
            dipOutput_def, ← show u = TauCeti.Probability.reluVec (W *ᵥ z) from rfl,
            hu0, Matrix.mulVec_zero, WithLp.toLp_zero, norm_zero]
          positivity
        simp [hXp, hemp]
    let RHS_fn : ℝ → ℝ := fun r ↦
      if 0 < r then
        (chiSquaredMeasure n).real (Set.Ioi (4 * (d : ℝ) * (n : ℝ) * ‖WithLp.toLp 2 z‖ ^ 2 / r))
      else 0
    have hRHS_meas : Measurable RHS_fn := by
      have hanti : Antitone fun t : ℝ ↦ (chiSquaredMeasure n).real (Set.Ioi t) :=
        fun a b hab ↦ measureReal_mono (Set.Ioi_subset_Ioi hab)
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (hanti.measurable.comp (measurable_const.div measurable_id)) measurable_const
    have hRHS_int : Integrable (fun W ↦ RHS_fn (relSum W)) μW := by
      refine Integrable.of_bound (hRHS_meas.comp hrel_meas).aestronglyMeasurable 1
        (.of_forall fun W ↦ ?_)
      dsimp only [RHS_fn]
      split_ifs
      · rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
      · simp
    have hslice_int : Integrable (fun W : Matrix (Fin d) (Fin k) ℝ ↦
        μV.real {V : Matrix (Fin n) (Fin d) ℝ | (V, W) ∈ B_bad}) μW :=
      Integrable.of_bound
        ((measurable_measure_prodMk_right hB_meas).ennreal_toReal.aestronglyMeasurable) 1
        (.of_forall fun W ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hmap_int : ∫ W : Matrix (Fin d) (Fin k) ℝ, RHS_fn (relSum W) ∂μW =
        ∫ g : Fin d → ℝ,
          RHS_fn (‖WithLp.toLp 2 z‖ ^ 2 * ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2)
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
      rw [← integral_map hrel_meas.aemeasurable hRHS_meas.aestronglyMeasurable,
        map_relu_sq_sum_stdGaussianMatrix hz,
        integral_map hpi_meas.aemeasurable hRHS_meas.aestronglyMeasurable]
    have hcancel : ∀ g : Fin d → ℝ,
        RHS_fn (‖WithLp.toLp 2 z‖ ^ 2 * ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2) =
          if 0 < ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2 then
            (chiSquaredMeasure n).real (Set.Ioi (4 * (d : ℝ) * (n : ℝ) /
              (∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2)))
          else 0 := fun g ↦ by
      dsimp only [RHS_fn]
      have hz2 : 0 < ‖WithLp.toLp 2 z‖ ^ 2 := sq_pos_of_pos hz_pos
      have hiff : 0 < ‖WithLp.toLp 2 z‖ ^ 2 *
          ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2 ↔
          0 < ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2 := mul_pos_iff_of_pos_left hz2
      simp only [hiff]
      split_ifs with hp
      · congr 2; field_simp [hz2.ne', hp.ne']
      · rfl
    calc (μV.prod μW).real B_bad
        = ∫ W, μV.real {V | (V, W) ∈ B_bad} ∂μW := hton
      _ ≤ ∫ W, RHS_fn (relSum W) ∂μW := integral_mono hslice_int hRHS_int hslice_le
      _ = ∫ g, RHS_fn (‖WithLp.toLp 2 z‖ ^ 2 *
            ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2)
            ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := hmap_int
      _ = ∫ g, (if 0 < ∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2 then
            (chiSquaredMeasure n).real (Set.Ioi (4 * (d : ℝ) * (n : ℝ) /
              (∑ ℓ : Fin d, TauCeti.Probability.relu (g ℓ) ^ 2)))
          else 0) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
            simp_rw [hcancel]
      _ ≤ Real.exp (-(n : ℝ) / 2) + Real.exp (-(d : ℝ) / 2) := core_relu_chi2_bound hn hd
  have hcomp := measureReal_compl (μ := μV.prod μW) hG_meas
  rw [probReal_univ] at hcomp
  have hmono : (μV.prod μW).real G_goodᶜ ≤ (μV.prod μW).real B_bad :=
    measureReal_mono hbad_compl
  linarith

end LemmaInit

end Papers.arxiv_1806_06438

