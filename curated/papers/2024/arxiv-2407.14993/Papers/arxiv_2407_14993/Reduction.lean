module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.Statistics.HighDimensional.MinimaxRisk
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# General Minimax Reduction Scheme, Noise Shift Laws, and Estimation Losses

Statistical model primitives and general minimax lower-bound reductions for nonparametric
estimation of ordinary differential equations (`arXiv:2407.14993v1`):

1. **Shifted noise laws, quadratic KL condition, Gaussian witness, and product observation laws**:
   `shiftMeasure`, `HasNoiseKLBound`, verification on centered
   nondegenerate multivariate Gaussians `ProbabilityTheory.multivariateGaussian 0 A`, and product
   observation laws `obsLaw` with additive squared-Euclidean KL bounds.
2. **Extended-nonnegative function estimation losses**: `ℝ≥0∞`-valued pointwise, supremum, and
   restricted Lebesgue $L^p$ losses (`pointwiseLoss`, `supLoss`,
   `euclideanLpLoss`), extended-pseudometric laws, and measurability criteria.
3. **General minimax reduction scheme**: two-hypotheses Pinsker reduction, many-hypotheses
   variational Fano reduction, unidentifiable-parameter reduction (`1 / 2` over all estimators and
   `= 1` over constant estimators, paired with a Gaussian counterexample refuting `= 1` for
   observation-dependent estimators), and Markov expectation reduction via
   `liftMonotoneLoss` in both extended-semimetric and `PseudoMetricSpace` forms.
4. **Varshamov–Gilbert hypercube packing**: existence of an `(η / 8)`-separated subset of
   `Fin η → Bool` (`8 ≤ η`) containing `fun _ ↦ false` with at least `2 ^ (η / 8)` nonzero words.

## Main declarations

- `shiftMeasure`, `shiftMeasure_apply`,
  `shiftMeasure_multivariateGaussian`, `HasNoiseKLBound`,
  `centered_multivariateGaussian_zero`,
  `hasNoiseKLBound_multivariateGaussian`,
  `hasNoiseKLBound_multivariateGaussian_one`, `obsLaw`,
  `klDiv_obsLaw_le`, `klDiv_obsLaw_ne_top`,
  `toReal_klDiv_obsLaw_le`.
- `pointwiseLoss`, `measurable_pointwiseLoss`,
  `supLoss`, `measurable_supLoss`,
  `euclideanLpLoss`, `measurable_euclideanLpLoss`,
  `measurable_euclideanLpLoss_of_continuousOn`.
- `reduction_two_hypotheses_estim`, `reduction_two_hypotheses`,
  `reduction_two_hypotheses_dist_estim`,
  `reduction_two_hypotheses_dist`,
  `reduction_many_hypotheses_estim`,
  `reduction_many_hypotheses`,
  `reduction_many_hypotheses_dist_estim`,
  `reduction_many_hypotheses_dist`.
- `reduction_deterministic_estim`, `reduction_deterministic`,
  `reduction_deterministic_const_eq_one`,
  `reduction_deterministic_dist_estim`,
  `reduction_deterministic_dist`,
  `reduction_deterministic_dist_const_eq_one`,
  `not_deterministic_general_eq_one_gaussian`.
- `liftMonotoneLoss`, `liftMonotoneLoss_sq`,
  `reduction_to_expectation`, `reduction_to_expectation_sq`,
  `reduction_to_expectation_dist`,
  `reduction_to_expectation_dist_sq`,
  `exists_varshamovGilbert_hypercube`.

## Source correspondence

From `sec_model.tex` and `sec_app_master.tex` (`arXiv:2407.14993v1`):
- `\label{sec:model}`, `\label{sec:modelDef}` (Notation 2.1(v), Assumption `\assuRef{Noise}`):
  `shiftMeasure`, `shiftMeasure_apply`, `HasNoiseKLBound`, `obsLaw`, `klDiv_obsLaw_le`.
- `\label{rem:noise}` (Remark 2.3(i)): `centered_multivariateGaussian_zero`,
  `hasNoiseKLBound_multivariateGaussian`, `hasNoiseKLBound_multivariateGaussian_one`.
- Section 2.3 (`sec_model.tex`, lines 98–128): `pointwiseLoss`, `supLoss`, `euclideanLpLoss`.
- `\label{sec:app:lower}`, `\label{thm:lower:reduction:two}`:
  `reduction_two_hypotheses_estim`, `reduction_two_hypotheses`,
  `reduction_two_hypotheses_dist_estim`, `reduction_two_hypotheses_dist`.
- `\label{thm:lower:reduction:many}`: `reduction_many_hypotheses_estim`,
  `reduction_many_hypotheses`, `reduction_many_hypotheses_dist_estim`,
  `reduction_many_hypotheses_dist`.
- `\label{thm:lower:deterministic:general}`: `reduction_deterministic_estim`,
  `reduction_deterministic`, `reduction_deterministic_const_eq_one`,
  `reduction_deterministic_dist_estim`, `reduction_deterministic_dist`,
  `reduction_deterministic_dist_const_eq_one`, `not_deterministic_general_eq_one_gaussian`.
- `\label{thm:lower:reduction:expectation}`: `liftMonotoneLoss`, `reduction_to_expectation`,
  `reduction_to_expectation_sq`, `reduction_to_expectation_dist`,
  `reduction_to_expectation_dist_sq`.
- `\label{thm:lower:master}` (`\label{thm:lower:master:lp}`, `sec_app_master.tex`, lines 380–387):
  `exists_varshamovGilbert_hypercube`.

## Formalization Notes

In `sec_app_master.tex` (`arXiv:2407.14993v1`), Lemma B.3 states that when
$\mathbf{P}_{\theta_0} = \mathbf{P}_{\theta_1}$, the minimax tail-error probability
$\inf_{\hat{\theta}} \sup_{\theta^\star \in \Theta} \mathbf{P}_{\theta^\star}(d(\hat{\theta},
\theta^\star) \geq \frac{1}{2} d(\theta_0, \theta_1))$ over all estimators $\hat{\theta}(Y)$ equals
$1$; the proof identifies $\max_{s \in \{0, 1\}} \mathbf{P}_{\theta_s}(A_s)$ with
$\mathbf{P}_{\theta_0}(A_0 \cup A_1)$. While the constant $1$ holds over observation-independent
constant estimators (`reduction_deterministic_const_eq_one`), a measurable
estimator on a diffuse sample space can split the space into two events of probability $1/2$ and
attain worst-case tail probability $1/2 < 1$
(`not_deterministic_general_eq_one_gaussian` on $\mathcal{N}(0, 1)$). The sharp
lower bound valid for all estimators is $1/2$ (`reduction_deterministic`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2407_14993

/-! ### 1. Shift measures, quadratic noise KL bound, Gaussian witness, and product law -/

section ShiftAndNoise

/-- Distribution `v + P` of `v + X` for `X ~ P` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def shiftMeasure {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (P : Measure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (fun x ↦ v + x) P

theorem shiftMeasure_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (P : Measure (EuclideanSpace ℝ (Fin d))) :
    shiftMeasure v P = Measure.map (fun x ↦ v + x) P := by rfl

@[simp, grind =]
theorem shiftMeasure_zero {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) :
    shiftMeasure 0 P = P := by simp [shiftMeasure_def]

@[simp, grind =]
theorem shiftMeasure_add {d : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin d))
    (P : Measure (EuclideanSpace ℝ (Fin d))) :
    shiftMeasure v₁ (shiftMeasure v₂ P) = shiftMeasure (v₁ + v₂) P := by
  rw [shiftMeasure_def, shiftMeasure_def, shiftMeasure_def,
    Measure.map_map (measurable_const_add v₁) (measurable_const_add v₂)]
  congr 1; funext x; exact (add_assoc v₁ v₂ x).symm

/-- Evaluation of a shifted measure on a measurable set `A`: `(v + P)(A) = P({x - v | x ∈ A})`. -/
theorem shiftMeasure_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (P : Measure (EuclideanSpace ℝ (Fin d))) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) : shiftMeasure v P A = P ((fun x ↦ x - v) '' A) := by
  rw [shiftMeasure_def, Measure.map_apply (measurable_const_add v) hA]
  congr 1; ext y; constructor
  · exact fun hy ↦ ⟨v + y, hy, add_sub_cancel_left v y⟩
  · rintro ⟨x, hx, rfl⟩; simpa [add_sub_cancel] using hx

/-- Shifting a probability measure on `EuclideanSpace ℝ (Fin d)` preserves total mass `1`. -/
instance instIsProbabilityMeasureShiftMeasure {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (shiftMeasure v P) := by rw [shiftMeasure_def]; infer_instance

/-- Shifting `multivariateGaussian m A` by `v` shifts its mean to `v + m`. -/
@[simp, grind =]
theorem shiftMeasure_multivariateGaussian {d : ℕ} (v m : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    shiftMeasure v (multivariateGaussian m A) = multivariateGaussian (v + m) A := by
  rw [shiftMeasure_def, multivariateGaussian, multivariateGaussian,
    Measure.map_map (measurable_const_add v) (by fun_prop)]
  congr 1; funext x; exact (add_assoc v m _).symm

/-- Quadratic Kullback–Leibler shift bound on a noise law `P` on `EuclideanSpace ℝ (Fin d)`. -/
def HasNoiseKLBound {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (Cnoise : ℝ) : Prop :=
  0 < Cnoise ∧ ∀ v₁ v₂ : EuclideanSpace ℝ (Fin d),
    klDiv (shiftMeasure v₁ P) (shiftMeasure v₂ P) ≤ ENNReal.ofReal (Cnoise * ‖v₁ - v₂‖ ^ 2)

theorem hasNoiseKLBound_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (Cnoise : ℝ) :
    HasNoiseKLBound P Cnoise = (0 < Cnoise ∧ ∀ v₁ v₂ : EuclideanSpace ℝ (Fin d),
      klDiv (shiftMeasure v₁ P) (shiftMeasure v₂ P) ≤
        ENNReal.ofReal (Cnoise * ‖v₁ - v₂‖ ^ 2)) := by rfl

@[simp, grind =]
theorem hasNoiseKLBound_iff {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} {Cnoise : ℝ} :
    HasNoiseKLBound P Cnoise ↔ 0 < Cnoise ∧ ∀ v₁ v₂ : EuclideanSpace ℝ (Fin d),
      klDiv (shiftMeasure v₁ P) (shiftMeasure v₂ P) ≤
        ENNReal.ofReal (Cnoise * ‖v₁ - v₂‖ ^ 2) := by rw [hasNoiseKLBound_def]

/-- Positivity of `Cnoise` under `HasNoiseKLBound P Cnoise`. -/
theorem HasNoiseKLBound.pos {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} {Cnoise : ℝ}
    (h : HasNoiseKLBound P Cnoise) : 0 < Cnoise := (hasNoiseKLBound_iff.mp h).1

/-- Pairwise shift KL inequality under `HasNoiseKLBound P Cnoise`. -/
theorem HasNoiseKLBound.klDiv_shiftMeasure_le {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    {Cnoise : ℝ} (h : HasNoiseKLBound P Cnoise) (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    klDiv (shiftMeasure v₁ P) (shiftMeasure v₂ P) ≤ ENNReal.ofReal (Cnoise * ‖v₁ - v₂‖ ^ 2) :=
  (hasNoiseKLBound_iff.mp h).2 v₁ v₂

/-- `multivariateGaussian 0 A` is integrable in first moment and has expectation `0`. -/
theorem centered_multivariateGaussian_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (multivariateGaussian 0 A) ∧ ∫ x, x ∂(multivariateGaussian 0 A) = 0 :=
  ⟨IsGaussian.integrable_id, integral_id_multivariateGaussian⟩

private lemma inner_inv_toEuclideanLin_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {eigMin : ℝ} (heig_pos : 0 < eigMin)
    (heig : ∀ v : EuclideanSpace ℝ (Fin d), eigMin * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin A v⟫)
    (u : EuclideanSpace ℝ (Fin d)) : ⟪u, A⁻¹.toEuclideanLin u⟫ ≤ ‖u‖ ^ 2 / eigMin := by
  set w : EuclideanSpace ℝ (Fin d) := A⁻¹.toEuclideanLin u
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hAw : A.toEuclideanLin w = u := by
    ext i
    have h1 := Matrix.ofLp_toLpLin (p := 2) (q := 2) A w
    have h2 := Matrix.ofLp_toLpLin (p := 2) (q := 2) A⁻¹ u
    simp only [Matrix.toLin'_apply] at h1 h2
    exact congrFun (by rw [h1, h2, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]) i
  have hcoerc : eigMin * ‖w‖ ^ 2 ≤ ‖w‖ * ‖u‖ :=
    (heig w).trans ((by rw [hAw] : ⟪w, A.toEuclideanLin w⟫ = ⟪w, u⟫).trans_le
      (real_inner_le_norm w u))
  have hw_le : eigMin * ‖w‖ ≤ ‖u‖ := by
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
    · rw [← hw0, mul_zero]; exact norm_nonneg u
    · nlinarith
  rw [le_div_iff₀ heig_pos]
  calc ⟪u, w⟫ * eigMin ≤ (‖u‖ * ‖w‖) * eigMin :=
        mul_le_mul_of_nonneg_right (real_inner_le_norm u w) heig_pos.le
    _ = ‖u‖ * (eigMin * ‖w‖) := by ring
    _ ≤ ‖u‖ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hw_le (norm_nonneg u)

/-- Centered nondegenerate multivariate Gaussian `multivariateGaussian 0 A` with coercivity bound
`eigMin * ‖v‖ ^ 2 ≤ ⟪v, A v⟫` (`0 < eigMin`) satisfies `HasNoiseKLBound` with `1 / (2 * eigMin)`. -/
theorem hasNoiseKLBound_multivariateGaussian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {eigMin : ℝ} (heig_pos : 0 < eigMin)
    (heig : ∀ v : EuclideanSpace ℝ (Fin d), eigMin * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin A v⟫) :
    HasNoiseKLBound (multivariateGaussian 0 A) (1 / (2 * eigMin)) := by
  rw [hasNoiseKLBound_iff]; refine ⟨by positivity, fun v₁ v₂ ↦ ?_⟩
  rw [shiftMeasure_multivariateGaussian, shiftMeasure_multivariateGaussian, add_zero, add_zero,
    InformationTheory.klDiv_multivariateGaussian_same_cov v₁ v₂ hA]
  refine ENNReal.ofReal_le_ofReal ?_
  have hquad := inner_inv_toEuclideanLin_le hA heig_pos heig (v₂ - v₁)
  rw [norm_sub_rev v₂ v₁] at hquad
  calc (2⁻¹ : ℝ) * ⟪v₂ - v₁, A⁻¹.toEuclideanLin (v₂ - v₁)⟫
      ≤ 2⁻¹ * (‖v₁ - v₂‖ ^ 2 / eigMin) := mul_le_mul_of_nonneg_left hquad (by norm_num)
    _ = 1 / (2 * eigMin) * ‖v₁ - v₂‖ ^ 2 := by ring

/-- Standard multivariate Gaussian `multivariateGaussian 0 1` satisfies `HasNoiseKLBound` with
constant `1 / 2`. -/
theorem hasNoiseKLBound_multivariateGaussian_one (d : ℕ) :
    HasNoiseKLBound (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) (1 / 2) := by
  rw [show (1 / 2 : ℝ) = 1 / (2 * 1) by norm_num]
  refine hasNoiseKLBound_multivariateGaussian Matrix.PosDef.one zero_lt_one fun v ↦ ?_
  have hid : Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
    ext i; have h := Matrix.ofLp_toLpLin (p := 2) (q := 2) (1 : Matrix (Fin d) (Fin d) ℝ) v
    simpa only [Matrix.toLin'_apply, Matrix.one_mulVec] using congrFun h i
  rw [hid, real_inner_self_eq_norm_sq, one_mul]

/-- Independent product observation law `⨂_{k : κ} (u k + P)` on `κ → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def obsLaw {κ : Type*} [Fintype κ] {d : ℕ} (u : κ → EuclideanSpace ℝ (Fin d))
    (P : Measure (EuclideanSpace ℝ (Fin d))) : Measure (κ → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun k ↦ shiftMeasure (u k) P

theorem obsLaw_def {κ : Type*} [Fintype κ] {d : ℕ} (u : κ → EuclideanSpace ℝ (Fin d))
    (P : Measure (EuclideanSpace ℝ (Fin d))) :
    obsLaw u P = Measure.pi fun k ↦ shiftMeasure (u k) P := by rfl

/-- When `P` is a probability measure, `obsLaw u P` is a probability measure. -/
instance instIsProbabilityMeasureObsLaw {κ : Type*} [Fintype κ] {d : ℕ}
    (u : κ → EuclideanSpace ℝ (Fin d)) (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] : IsProbabilityMeasure (obsLaw u P) := by
  rw [obsLaw_def]; infer_instance

/-- Additive squared-Euclidean KL bound between product observation laws under `HasNoiseKLBound`. -/
theorem klDiv_obsLaw_le {κ : Type*} [Fintype κ] {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] {Cnoise : ℝ}
    (hP : HasNoiseKLBound P Cnoise) (u₁ u₂ : κ → EuclideanSpace ℝ (Fin d)) :
    klDiv (obsLaw u₁ P) (obsLaw u₂ P) ≤ ENNReal.ofReal (Cnoise * ∑ k : κ, ‖u₁ k - u₂ k‖ ^ 2) := by
  rw [obsLaw_def, obsLaw_def, InformationTheory.klDiv_pi_eq_sum]
  calc ∑ k : κ, klDiv (shiftMeasure (u₁ k) P) (shiftMeasure (u₂ k) P)
      ≤ ∑ k : κ, ENNReal.ofReal (Cnoise * ‖u₁ k - u₂ k‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hP.klDiv_shiftMeasure_le (u₁ k) (u₂ k)
    _ = ENNReal.ofReal (∑ k : κ, Cnoise * ‖u₁ k - u₂ k‖ ^ 2) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg hP.pos.le (sq_nonneg _)).symm
    _ = ENNReal.ofReal (Cnoise * ∑ k : κ, ‖u₁ k - u₂ k‖ ^ 2) := by rw [Finset.mul_sum]

/-- Finiteness of `klDiv (obsLaw u₁ P) (obsLaw u₂ P)` under `HasNoiseKLBound P Cnoise`. -/
theorem klDiv_obsLaw_ne_top {κ : Type*} [Fintype κ] {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] {Cnoise : ℝ}
    (hP : HasNoiseKLBound P Cnoise) (u₁ u₂ : κ → EuclideanSpace ℝ (Fin d)) :
    klDiv (obsLaw u₁ P) (obsLaw u₂ P) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_obsLaw_le hP u₁ u₂)

/-- Real-valued KL upper bound between product observation laws under `HasNoiseKLBound`. -/
theorem toReal_klDiv_obsLaw_le {κ : Type*} [Fintype κ] {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] {Cnoise : ℝ}
    (hP : HasNoiseKLBound P Cnoise) (u₁ u₂ : κ → EuclideanSpace ℝ (Fin d)) :
    (klDiv (obsLaw u₁ P) (obsLaw u₂ P)).toReal ≤ Cnoise * ∑ k : κ, ‖u₁ k - u₂ k‖ ^ 2 := by
  have hnn : 0 ≤ Cnoise * ∑ k : κ, ‖u₁ k - u₂ k‖ ^ 2 :=
    mul_nonneg hP.pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simpa [ENNReal.toReal_ofReal hnn] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (klDiv_obsLaw_le hP u₁ u₂)

end ShiftAndNoise

/-! ### 2. Extended-nonnegative function estimation losses -/

section EstimationLosses

/-- Extended-nonnegative pointwise Euclidean estimation loss `edist (f x₀) (g x₀)`. -/
noncomputable def pointwiseLoss {α : Type*} {df : ℕ} (x₀ : α)
    (f g : α → EuclideanSpace ℝ (Fin df)) : ℝ≥0∞ := edist (f x₀) (g x₀)

theorem pointwiseLoss_def {α : Type*} {df : ℕ} (x₀ : α) (f g : α → EuclideanSpace ℝ (Fin df)) :
    pointwiseLoss x₀ f g = edist (f x₀) (g x₀) := by rfl

/-- Representation of `pointwiseLoss` as `ENNReal.ofReal ‖f x₀ - g x₀‖`. -/
theorem pointwiseLoss_eq_ofReal_norm {α : Type*} {df : ℕ} (x₀ : α)
    (f g : α → EuclideanSpace ℝ (Fin df)) :
    pointwiseLoss x₀ f g = ENNReal.ofReal ‖f x₀ - g x₀‖ := by
  rw [pointwiseLoss_def, edist_dist, dist_eq_norm]

@[simp, grind =]
theorem pointwiseLoss_self {α : Type*} {df : ℕ} (x₀ : α) (f : α → EuclideanSpace ℝ (Fin df)) :
    pointwiseLoss x₀ f f = 0 := by rw [pointwiseLoss_def, edist_self]

/-- Symmetry of `pointwiseLoss`. -/
theorem pointwiseLoss_comm {α : Type*} {df : ℕ} (x₀ : α) (f g : α → EuclideanSpace ℝ (Fin df)) :
    pointwiseLoss x₀ f g = pointwiseLoss x₀ g f := by
  rw [pointwiseLoss_def, pointwiseLoss_def, edist_comm]

/-- Triangle inequality for `pointwiseLoss`. -/
theorem pointwiseLoss_triangle {α : Type*} {df : ℕ} (x₀ : α)
    (f g h : α → EuclideanSpace ℝ (Fin df)) :
    pointwiseLoss x₀ f h ≤ pointwiseLoss x₀ f g + pointwiseLoss x₀ g h := by
  rw [pointwiseLoss_def, pointwiseLoss_def, pointwiseLoss_def]
  exact edist_triangle (f x₀) (g x₀) (h x₀)

/-- Measurability of `y ↦ pointwiseLoss x₀ (fhat y) f` when `y ↦ fhat y x₀` is measurable. -/
theorem measurable_pointwiseLoss {Obs α : Type*} [MeasurableSpace Obs] {df : ℕ} (x₀ : α)
    (f : α → EuclideanSpace ℝ (Fin df)) (fhat : Obs → α → EuclideanSpace ℝ (Fin df))
    (hfhat : Measurable fun y ↦ fhat y x₀) : Measurable fun y ↦ pointwiseLoss x₀ (fhat y) f := by
  simp_rw [pointwiseLoss_def]
  exact continuous_edist.measurable.comp (hfhat.prodMk measurable_const)

/-- Extended-nonnegative supremum Euclidean estimation loss `⨆ x ∈ X, edist (f x) (g x)`. -/
noncomputable def supLoss {α : Type*} {df : ℕ} (X : Set α)
    (f g : α → EuclideanSpace ℝ (Fin df)) : ℝ≥0∞ := ⨆ x ∈ X, edist (f x) (g x)

theorem supLoss_def {α : Type*} {df : ℕ} (X : Set α) (f g : α → EuclideanSpace ℝ (Fin df)) :
    supLoss X f g = ⨆ x ∈ X, edist (f x) (g x) := by rfl

@[simp, grind =]
theorem supLoss_self {α : Type*} {df : ℕ} (X : Set α) (f : α → EuclideanSpace ℝ (Fin df)) :
    supLoss X f f = 0 := by simp [supLoss_def]

/-- Symmetry of `supLoss`. -/
theorem supLoss_comm {α : Type*} {df : ℕ} (X : Set α) (f g : α → EuclideanSpace ℝ (Fin df)) :
    supLoss X f g = supLoss X g f := by simp_rw [supLoss_def, edist_comm]

/-- Triangle inequality for `supLoss`. -/
theorem supLoss_triangle {α : Type*} {df : ℕ} (X : Set α)
    (f g h : α → EuclideanSpace ℝ (Fin df)) :
    supLoss X f h ≤ supLoss X f g + supLoss X g h := by
  rw [supLoss_def]
  exact iSup₂_le fun x hx ↦ (edist_triangle _ (g x) _).trans
    (add_le_add (le_biSup (fun x ↦ edist (f x) (g x)) hx)
      (le_biSup (fun x ↦ edist (g x) (h x)) hx))

/-- Measurability of `y ↦ supLoss X (fhat y) f` when `f` and every `fhat y` are continuous on `X`
and every pointwise evaluation `y ↦ fhat y x` (`x ∈ X`) is measurable. -/
theorem measurable_supLoss {Obs : Type*} [MeasurableSpace Obs] {dq df : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin dq))}
    {f : EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)}
    {fhat : Obs → EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)}
    (hf : ContinuousOn f X) (hfhat_cont : ∀ y, ContinuousOn (fhat y) X)
    (hfhat_meas : ∀ x ∈ X, Measurable fun y ↦ fhat y x) :
    Measurable fun y ↦ supLoss X (fhat y) f := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hD_count.to_subtype
  have heq : (fun y ↦ supLoss X (fhat y) f) = fun y ↦ ⨆ w : D, edist (fhat y w.1.1) (f w.1.1) := by
    ext y; rw [supLoss_def, iSup_subtype']
    refine le_antisymm (iSup_le fun x ↦ ?_)
      (iSup_le fun w ↦ le_iSup (fun x : X ↦ edist (fhat y x.1) (f x.1)) w.1)
    set φ : X → ℝ≥0∞ := fun z ↦ edist (fhat y z.1) (f z.1)
    have hφ : Continuous φ := continuous_edist.comp
      ((continuousOn_iff_continuous_domRestrict.mp (hfhat_cont y)).prodMk
        (continuousOn_iff_continuous_domRestrict.mp hf))
    exact closure_minimal (fun z hz ↦ le_iSup (fun w : D ↦ φ w.1) ⟨z, hz⟩)
      (isClosed_Iic.preimage hφ) (hD_dense x)
  rw [heq]
  exact Measurable.iSup fun w ↦
    continuous_edist.measurable.comp ((hfhat_meas w.1.1 w.1.2).prodMk measurable_const)

/-- Extended-nonnegative $L^p$ Euclidean estimation loss on `X` under `volume.restrict X`. -/
noncomputable def euclideanLpLoss {dq df : ℕ} (X : Set (EuclideanSpace ℝ (Fin dq))) (p : ℝ)
    (f g : EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)) : ℝ≥0∞ :=
  eLpNorm (fun x ↦ f x - g x) (ENNReal.ofReal p) (volume.restrict X)

theorem euclideanLpLoss_def {dq df : ℕ} (X : Set (EuclideanSpace ℝ (Fin dq))) (p : ℝ)
    (f g : EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)) :
    euclideanLpLoss X p f g =
      eLpNorm (fun x ↦ f x - g x) (ENNReal.ofReal p) (volume.restrict X) := by rfl

@[simp, grind =]
theorem euclideanLpLoss_self {dq df : ℕ} (X : Set (EuclideanSpace ℝ (Fin dq))) (p : ℝ)
    (f : EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)) :
    euclideanLpLoss X p f f = 0 := by simp [euclideanLpLoss_def]

/-- Symmetry of `euclideanLpLoss`. -/
theorem euclideanLpLoss_comm {dq df : ℕ} (X : Set (EuclideanSpace ℝ (Fin dq))) (p : ℝ)
    (f g : EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)) :
    euclideanLpLoss X p f g = euclideanLpLoss X p g f := by
  rw [euclideanLpLoss_def, euclideanLpLoss_def, ← eLpNorm_neg]; congr 1; funext x; simp

/-- Triangle inequality for `euclideanLpLoss` for `1 ≤ p`. -/
theorem euclideanLpLoss_triangle {dq df : ℕ} (X : Set (EuclideanSpace ℝ (Fin dq))) {p : ℝ}
    (hp : 1 ≤ p) (f g h : EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)) :
    euclideanLpLoss X p f h ≤ euclideanLpLoss X p f g + euclideanLpLoss X p g h := by
  rw [euclideanLpLoss_def, euclideanLpLoss_def, euclideanLpLoss_def]
  have hdecomp : (fun x ↦ f x - h x) = (fun x ↦ f x - g x) + fun x ↦ g x - h x := by
    funext x; simp only [Pi.add_apply]; abel
  rw [hdecomp]; exact eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)

/-- Measurability of `y ↦ euclideanLpLoss X p (fhat y) f` for `0 < p` when `f` is measurable and
`Function.uncurry fhat` is jointly measurable. -/
theorem measurable_euclideanLpLoss {Obs : Type*} [MeasurableSpace Obs] {dq df : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin dq))) {p : ℝ} (hp : 0 < p)
    {f : EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)} (hf : Measurable f)
    {fhat : Obs → EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)}
    (hfhat : Measurable (Function.uncurry fhat)) :
    Measurable fun y ↦ euclideanLpLoss X p (fhat y) f := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have heq : (fun y ↦ euclideanLpLoss X p (fhat y) f) =
      fun y ↦ (∫⁻ x, ‖fhat y x - f x‖ₑ ^ p ∂(volume.restrict X)) ^ (1 / p) := by
    ext y
    have hy : Measurable fun x ↦ fhat y x - f x :=
      (hfhat.comp (measurable_const.prodMk measurable_id)).sub hf
    rw [euclideanLpLoss_def, eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hy.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le, eLpNorm'_eq_lintegral_eNorm]
  rw [heq]
  exact (Measurable.lintegral_prod_right
    (((hfhat.sub (hf.comp measurable_snd)).eNorm).pow_const p)).pow_const (1 / p)

/-- Measurability of `y ↦ euclideanLpLoss X p (fhat y) f` for `0 < p` on a measurable domain `X`
when `f` is continuous on `X` and `Function.uncurry fhat` is jointly measurable. -/
theorem measurable_euclideanLpLoss_of_continuousOn {Obs : Type*} [MeasurableSpace Obs] {dq df : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin dq))} (hX : MeasurableSet X) {p : ℝ} (hp : 0 < p)
    {f : EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)} (hf : ContinuousOn f X)
    {fhat : Obs → EuclideanSpace ℝ (Fin dq) → EuclideanSpace ℝ (Fin df)}
    (hfhat : Measurable (Function.uncurry fhat)) :
    Measurable fun y ↦ euclideanLpLoss X p (fhat y) f := by
  have hind_meas : Measurable (X.indicator f) := by
    classical
    have hf_sub : Measurable (X.domRestrict f) :=
      (continuousOn_iff_continuous_domRestrict.mp hf).measurable
    intro B hB
    have hpre : X.indicator f ⁻¹' B = (if (0 : EuclideanSpace ℝ (Fin df)) ∈ B then Xᶜ else ∅) ∪
        Subtype.val '' (X.domRestrict f ⁻¹' B) := by
      ext x; by_cases hx : x ∈ X <;> simp [hx, Set.domRestrict]
    rw [hpre]
    refine MeasurableSet.union ?_
      ((MeasurableEmbedding.subtype_coe hX).measurableSet_image.mpr (hf_sub hB))
    split_ifs <;> [exact hX.compl; exact MeasurableSet.empty]
  have heq : (fun y ↦ euclideanLpLoss X p (fhat y) f) =
      fun y ↦ euclideanLpLoss X p (fhat y) (X.indicator f) := by
    ext y; rw [euclideanLpLoss_def, euclideanLpLoss_def]
    refine eLpNorm_congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' hX]; exact .of_forall fun x hx ↦ by simp [hx]
  rw [heq]; exact measurable_euclideanLpLoss X hp hind_meas hfhat

end EstimationLosses

/-! ### 3. General minimax reduction scheme -/

section PureSeparationHelpers

private lemma compl_ge_subset_of_sep {Y E : Type*} {ρ : E → E → ℝ≥0∞}
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {e₀ e₁ : E} {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (hsep : ENNReal.ofReal d₀ ≤ ρ e₀ e₁) (θhat : Y → E) :
    {y : Y | ENNReal.ofReal (d₀ / 2) ≤ ρ (θhat y) e₀}ᶜ ⊆
      {y : Y | ENNReal.ofReal (d₀ / 2) ≤ ρ (θhat y) e₁} := by
  intro y hy; simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hy ⊢; by_contra! hlt
  have hsum_lt := ENNReal.add_lt_add hy hlt
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum_lt
  exact hsum_lt.not_ge (by rw [hsymm (θhat y) e₀]; exact hsep.trans (htri e₀ (θhat y) e₁))

private lemma event_edist_eq_dist {Y E : Type*} [PseudoMetricSpace E] (s : ℝ)
    (θhat : Y → E) (e : E) :
    {y : Y | ENNReal.ofReal s ≤ edist (θhat y) e} = {y : Y | s ≤ dist (θhat y) e} := by
  ext y; simp [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg]

private lemma event_edist_half_eq {Y E : Type*} [PseudoMetricSpace E] (e₀ e₁ : E)
    (θhat : Y → E) (e : E) :
    {y : Y | ENNReal.ofReal (dist e₀ e₁ / 2) ≤ edist (θhat y) e} =
      {y : Y | (1 / 2 : ℝ) * dist e₀ e₁ ≤ dist (θhat y) e} := by
  rw [event_edist_eq_dist, div_eq_inv_mul, one_div]

end PureSeparationHelpers

section MeasureReductionHelpers

variable {β Y E : Type*} [MeasurableSpace Y]

private lemma bddAbove_measureReal_on {Θ : Set β} {P : β → Measure Y}
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (S : β → Set Y) :
    BddAbove (range fun θ : Θ ↦ (P θ.1).real (S θ.1)) := by
  refine ⟨1, ?_⟩; rintro _ ⟨θ, rfl⟩
  have := hP θ.1 θ.2; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

private lemma bddBelow_iSup_measureReal {Θ : Set β} {P : β → Measure Y}
    (S : (Y → E) → β → Set Y) {Estim : Set (Y → E)} :
    BddBelow (range fun θhat : Estim ↦ ⨆ θ : Θ, (P θ.1).real (S θhat.1 θ.1)) := by
  refine ⟨0, ?_⟩; rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg

private lemma le_iInf_all_of_univ {α : Type*} (e₀ : α) {F : α → ℝ} (hF : ∀ a, 0 ≤ F a) {c : ℝ}
    (h : c ≤ ⨅ a : (univ : Set α), F a.1) : c ≤ ⨅ a : α, F a := by
  have : Nonempty α := ⟨e₀⟩
  have hbdd : BddBelow (range fun b : (univ : Set α) ↦ F b.1) := by
    refine ⟨0, ?_⟩; rintro _ ⟨b, rfl⟩; exact hF b.1
  exact le_ciInf fun a ↦ h.trans (ciInf_le hbdd ⟨a, mem_univ a⟩)

private lemma iInf_iSup_measureReal_congr {Θ : Set β} {P : β → Measure Y}
    {Estim : Set (Y → E)} {S₁ S₂ : (Y → E) → β → Set Y} (hS : ∀ θhat θ, S₁ θhat θ = S₂ θhat θ) :
    (⨅ θhat : Estim, ⨆ θ : Θ, (P θ.1).real (S₁ θhat.1 θ.1)) =
      ⨅ θhat : Estim, ⨆ θ : Θ, (P θ.1).real (S₂ θhat.1 θ.1) :=
  iInf_congr fun θhat ↦ iSup_congr fun θ ↦ congrArg (P θ.1).real (hS θhat.1 θ.1)

private lemma measureReal_toMeasurable (μ : Measure Y) (S : Set Y) :
    μ.real (toMeasurable μ S) = μ.real S := by
  rw [measureReal_def, measureReal_def, measure_toMeasurable]

private lemma one_sub_probTvDist_le_add_unmeasurable (P₀ P₁ : Measure Y)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {A₀ A₁ : Set Y} (hsub : A₀ᶜ ⊆ A₁) :
    1 - probTvDist P₀ P₁ ≤ P₀.real A₀ + P₁.real A₁ := by
  set H : Set Y := toMeasurable P₀ A₀
  have hH_meas : MeasurableSet H := measurableSet_toMeasurable P₀ A₀
  have hH_compl : Hᶜ ⊆ A₁ := (compl_subset_compl.mpr (subset_toMeasurable P₀ A₀)).trans hsub
  have hP₀H : P₀.real H = P₀.real A₀ := measureReal_toMeasurable P₀ A₀
  have hP₁H : 1 - P₁.real H ≤ P₁.real A₁ := by
    rw [← probReal_compl_eq_one_sub hH_meas]; exact measureReal_mono hH_compl
  linarith [abs_measureReal_sub_le_probTvDist P₀ P₁ hH_meas, neg_le_abs (P₀.real H - P₁.real H)]

end MeasureReductionHelpers

section TwoHypotheses

variable {β Y E : Type*} [MeasurableSpace Y]

/-- Two-hypotheses minimax probability lower bound over `Estim` for an extended-nonnegative
symmetric triangle-inequality loss `ρ`, requiring no estimator measurability. -/
theorem reduction_two_hypotheses_estim {ρ : E → E → ℝ≥0∞}
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ)
    (hkl : klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal (1 / 2))
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (hsep : ENNReal.ofReal d₀ ≤ ρ (T θ₀) (T θ₁))
    {Estim : Set (Y → E)} (hEstim : Estim.Nonempty) :
    (1 / 4 : ℝ) ≤ ⨅ θhat : Estim, ⨆ θ : Θ,
      (P θ.1).real {y | ENNReal.ofReal (d₀ / 2) ≤ ρ (θhat.1 y) (T θ.1)} := by
  have := hP θ₀ hθ₀; have := hP θ₁ hθ₁; have : Nonempty Estim := hEstim.to_subtype
  have hfin : klDiv (P θ₁) (P θ₀) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hkl_real : (klDiv (P θ₁) (P θ₀)).toReal ≤ 1 / 2 := by
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
  have htv : probTvDist (P θ₀) (P θ₁) ≤ 1 / 2 := by
    rw [probTvDist_comm]
    exact (probTvDist_le_sqrt_half_klDiv hfin).trans
      ((Real.sqrt_le_sqrt (by linarith : (klDiv (P θ₁) (P θ₀)).toReal / 2 ≤ (1 / 2) ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num)))
  refine le_ciInf fun θhat ↦ ?_
  have hsum := one_sub_probTvDist_le_add_unmeasurable (P θ₀) (P θ₁)
    (compl_ge_subset_of_sep hsymm htri hd₀ hsep θhat.1)
  have hbdd := bddAbove_measureReal_on hP
    (fun θ ↦ {y | ENNReal.ofReal (d₀ / 2) ≤ ρ (θhat.1 y) (T θ)})
  linarith [le_ciSup hbdd ⟨θ₀, hθ₀⟩, le_ciSup hbdd ⟨θ₁, hθ₁⟩]

/-- Two-hypotheses minimax probability lower bound over all functions `θhat : Y → E`. -/
theorem reduction_two_hypotheses {ρ : E → E → ℝ≥0∞}
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ)
    (hkl : klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal (1 / 2))
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (hsep : ENNReal.ofReal d₀ ≤ ρ (T θ₀) (T θ₁)) :
    (1 / 4 : ℝ) ≤ ⨅ θhat : Y → E, ⨆ θ : Θ,
      (P θ.1).real {y | ENNReal.ofReal (d₀ / 2) ≤ ρ (θhat y) (T θ.1)} :=
  le_iInf_all_of_univ (fun _ ↦ T θ₀) (fun _ ↦ Real.iSup_nonneg fun _ ↦ measureReal_nonneg)
    (reduction_two_hypotheses_estim hsymm htri hP T hθ₀ hθ₁ hkl hd₀ hsep ⟨fun _ ↦ T θ₀, mem_univ _⟩)

/-- Pseudometric specialization of `reduction_two_hypotheses_estim` over `Estim`. -/
theorem reduction_two_hypotheses_dist_estim [PseudoMetricSpace E]
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ)
    (hkl : klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal (1 / 2))
    {Estim : Set (Y → E)} (hEstim : Estim.Nonempty) :
    (1 / 4 : ℝ) ≤ ⨅ θhat : Estim, ⨆ θ : Θ,
      (P θ.1).real {y | (1 / 2 : ℝ) * dist (T θ₀) (T θ₁) ≤ dist (θhat.1 y) (T θ.1)} := by
  rw [← iInf_iSup_measureReal_congr fun f θ ↦ event_edist_half_eq (T θ₀) (T θ₁) f (T θ)]
  exact reduction_two_hypotheses_estim edist_comm edist_triangle hP T hθ₀ hθ₁ hkl dist_nonneg
    (by rw [edist_dist]) hEstim

/-- Pseudometric specialization of `reduction_two_hypotheses` over all functions `θhat : Y → E`. -/
theorem reduction_two_hypotheses_dist [PseudoMetricSpace E]
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ)
    (hkl : klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal (1 / 2)) :
    (1 / 4 : ℝ) ≤ ⨅ θhat : Y → E, ⨆ θ : Θ,
      (P θ.1).real {y | (1 / 2 : ℝ) * dist (T θ₀) (T θ₁) ≤ dist (θhat y) (T θ.1)} :=
  le_iInf_all_of_univ (fun _ ↦ T θ₀) (fun _ ↦ Real.iSup_nonneg fun _ ↦ measureReal_nonneg)
    (reduction_two_hypotheses_dist_estim hP T hθ₀ hθ₁ hkl ⟨fun _ ↦ T θ₀, mem_univ _⟩)

end TwoHypotheses

section ManyHypotheses

private lemma many_hypotheses_log_ineq {M : ℕ} (hM : 2 ≤ M) :
    (1 / 3 : ℝ) * Real.log M + Real.log (4 * (M : ℝ)) - Real.log (M + 1 : ℝ) ≤
      (3 / 4 : ℝ) * Real.log (3 * (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_2_3 : 11 * Real.log 2 < 7 * Real.log 3 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) (by norm_num : (2 ^ 11 : ℝ) < 3 ^ 7)
  have hlog_2_3' : 14 * Real.log 2 < 9 * Real.log 3 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) (by norm_num : (2 ^ 14 : ℝ) < 3 ^ 9)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  obtain rfl | hM3 : M = 2 ∨ 3 ≤ M := by omega
  · rw [Nat.cast_ofNat, show (4 : ℝ) * 2 = 2 ^ (3 : ℕ) by norm_num,
      show (2 : ℝ) + 1 = 3 by norm_num, Real.log_pow, Nat.cast_ofNat,
      Real.log_mul (by norm_num) (by norm_num)]; linarith
  obtain rfl | hM4 : M = 3 ∨ 4 ≤ M := by omega
  · rw [Nat.cast_ofNat, show (3 : ℝ) + 1 = 4 by norm_num,
      show (3 : ℝ) * 3 = 3 ^ (2 : ℕ) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  · have hlogM : 2 * Real.log 2 ≤ Real.log M :=
      hlog4 ▸ Real.log_le_log (by norm_num) (by exact_mod_cast hM4)
    have hlog_M1 : Real.log M ≤ Real.log (M + 1 : ℝ) := Real.log_le_log hM_pos (by linarith)
    rw [Real.log_mul (by norm_num) hM_pos.ne', Real.log_mul (by norm_num) hM_pos.ne', hlog4]
    linarith

variable {β Y E : Type*} [MeasurableSpace Y]

/-- Many-hypotheses minimax probability lower bound over `Estim` for an extended-nonnegative
symmetric triangle-inequality loss `ρ`, requiring no estimator measurability. -/
theorem reduction_many_hypotheses_estim {ρ : E → E → ℝ≥0∞}
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {M : ℕ} (hM : 2 ≤ M) {θ : Fin (M + 1) → β} (hθ : ∀ j, θ j ∈ Θ)
    (hfin : ∀ j, klDiv (P (θ j)) (P (θ 0)) ≠ ⊤)
    (hkl : (∑ j : Fin M, (klDiv (P (θ j.succ)) (P (θ 0))).toReal) / (M : ℝ) ≤
      (1 / 3 : ℝ) * Real.log M)
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀)
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → ENNReal.ofReal d₀ ≤ ρ (T (θ j)) (T (θ k)))
    {Estim : Set (Y → E)} (hEstim : Estim.Nonempty) :
    (1 / 4 : ℝ) ≤ ⨅ θhat : Estim, ⨆ θ' : Θ,
      (P θ'.1).real {y | ENNReal.ofReal (d₀ / 2) ≤ ρ (θhat.1 y) (T θ'.1)} := by
  have hP0 : IsProbabilityMeasure (P (θ 0)) := hP (θ 0) (hθ 0)
  have hPj : ∀ j, IsProbabilityMeasure (P (θ j)) := fun j ↦ hP (θ j) (hθ j)
  have : Nonempty Estim := hEstim.to_subtype
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by linarith
  refine le_ciInf fun θhat ↦ ?_
  set s := ENNReal.ofReal (d₀ / 2)
  let B : Fin (M + 1) → Set Y := fun j ↦ {y | ρ (θhat.1 y) (T (θ j)) < s}
  let A : Fin (M + 1) → Set Y := fun j ↦ (toMeasurable (P (θ j)) (B j)ᶜ)ᶜ
  have hA_meas : ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))), MeasurableSet (A j) :=
    fun j _ ↦ (measurableSet_toMeasurable (P (θ j)) (B j)ᶜ).compl
  have hA_sub : ∀ j, A j ⊆ B j := fun j y hy ↦ by
    by_contra hyB; exact hy (subset_toMeasurable (P (θ j)) (B j)ᶜ hyB)
  have hA_disj : ((Finset.univ : Finset (Fin (M + 1))) : Set (Fin (M + 1))).PairwiseDisjoint A := by
    intro j _ k _ hjk; rw [Function.onFun, Set.disjoint_left]; intro y hyj hyk
    have hj : ρ (θhat.1 y) (T (θ j)) < s := hA_sub j hyj
    have hk : ρ (θhat.1 y) (T (θ k)) < s := hA_sub k hyk
    exact hk.not_ge (compl_ge_subset_of_sep hsymm htri hd₀ (hsep j k hjk) θhat.1
      (show y ∈ {z | s ≤ ρ (θhat.1 z) (T (θ j))}ᶜ from not_le.mpr hj))
  set t : ℝ := Real.log (3 * (M : ℝ))
  have ht_pos : 0 < t := Real.log_pos (by linarith)
  have hI2 : 2 ≤ (Finset.univ : Finset (Fin (M + 1))).card := by simp; omega
  have hvar := InformationTheory.mul_avg_measureReal_sub_log_le_avg_klDiv
    (I := (Finset.univ : Finset (Fin (M + 1)))) hI2 hA_disj hA_meas
    (fun j _ ↦ hPj j) (P (θ 0)) (fun j _ ↦ hfin j) ht_pos.le
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hvar
  rw [show Real.exp t + ((M : ℝ) + 1) - 1 = 4 * (M : ℝ) by
    rw [Real.exp_log (by positivity)]; ring] at hvar
  have hd_le : (∑ j : Fin (M + 1), (klDiv (P (θ j)) (P (θ 0))).toReal) / ((M : ℝ) + 1) ≤
      (1 / 3 : ℝ) * Real.log M := by
    rw [Fin.sum_univ_succ, klDiv_self, ENNReal.toReal_zero, zero_add, div_le_iff₀ (by linarith)]
    have hsum_le := (div_le_iff₀ hM_pos).mp hkl
    nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ M)]
  set pBar : ℝ := (∑ j : Fin (M + 1), (P (θ j)).real (A j)) / ((M : ℝ) + 1)
  have hpBar_le : pBar ≤ 3 / 4 :=
    le_of_mul_le_mul_left (by linarith [many_hypotheses_log_ineq hM]) ht_pos
  have herr_eq : ∀ j : Fin (M + 1),
      1 - (P (θ j)).real (A j) = (P (θ j)).real {y | s ≤ ρ (θhat.1 y) (T (θ j))} := fun j ↦ by
    rw [← probReal_compl_eq_one_sub (μ := P (θ j)) (hA_meas j (Finset.mem_univ j)),
      show (A j)ᶜ = toMeasurable (P (θ j)) (B j)ᶜ from compl_compl _, measureReal_toMeasurable]
    congr 1; ext y; simp [B]
  set supErr : ℝ := ⨆ θ' : Θ, (P θ'.1).real {y | s ≤ ρ (θhat.1 y) (T θ'.1)}
  have hbdd := bddAbove_measureReal_on hP (fun θ' ↦ {y | s ≤ ρ (θhat.1 y) (T θ')})
  have hsum_err : ((M : ℝ) + 1) * (1 - pBar) ≤ ((M : ℝ) + 1) * supErr := by
    have h1 : ((M : ℝ) + 1) * (1 - pBar) = ∑ j : Fin (M + 1), (1 - (P (θ j)).real (A j)) := by
      dsimp [pBar]; rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
      field_simp [(show (M : ℝ) + 1 ≠ 0 by positivity)]
    have h2 : ∑ j : Fin (M + 1), (1 - (P (θ j)).real (A j)) ≤ ∑ _j : Fin (M + 1), supErr :=
      Finset.sum_le_sum fun j _ ↦ (herr_eq j).trans_le (le_ciSup hbdd ⟨θ j, hθ j⟩)
    simpa [h1, Nat.cast_add, Nat.cast_one] using h2
  linarith [le_of_mul_le_mul_left hsum_err (by positivity : (0 : ℝ) < (M : ℝ) + 1)]

/-- Many-hypotheses minimax probability lower bound over all functions `θhat : Y → E`. -/
theorem reduction_many_hypotheses {ρ : E → E → ℝ≥0∞}
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {M : ℕ} (hM : 2 ≤ M) {θ : Fin (M + 1) → β} (hθ : ∀ j, θ j ∈ Θ)
    (hfin : ∀ j, klDiv (P (θ j)) (P (θ 0)) ≠ ⊤)
    (hkl : (∑ j : Fin M, (klDiv (P (θ j.succ)) (P (θ 0))).toReal) / (M : ℝ) ≤
      (1 / 3 : ℝ) * Real.log M)
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀)
    (hsep : ∀ j k : Fin (M + 1), j ≠ k → ENNReal.ofReal d₀ ≤ ρ (T (θ j)) (T (θ k))) :
    (1 / 4 : ℝ) ≤ ⨅ θhat : Y → E, ⨆ θ' : Θ,
      (P θ'.1).real {y | ENNReal.ofReal (d₀ / 2) ≤ ρ (θhat y) (T θ'.1)} :=
  le_iInf_all_of_univ (fun _ ↦ T (θ 0)) (fun _ ↦ Real.iSup_nonneg fun _ ↦ measureReal_nonneg)
    (reduction_many_hypotheses_estim hsymm htri hP T hM hθ hfin hkl hd₀ hsep
      ⟨fun _ ↦ T (θ 0), mem_univ _⟩)

/-- Pseudometric specialization of `reduction_many_hypotheses_estim` over `Estim`. -/
theorem reduction_many_hypotheses_dist_estim [PseudoMetricSpace E]
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {M : ℕ} (hM : 2 ≤ M) {θ : Fin (M + 1) → β} (hθ : ∀ j, θ j ∈ Θ)
    (hfin : ∀ j, klDiv (P (θ j)) (P (θ 0)) ≠ ⊤)
    (hkl : (∑ j : Fin M, (klDiv (P (θ j.succ)) (P (θ 0))).toReal) / (M : ℝ) ≤
      (1 / 3 : ℝ) * Real.log M)
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (hsep : ∀ j k : Fin (M + 1), j ≠ k → d₀ ≤ dist (T (θ j)) (T (θ k)))
    {Estim : Set (Y → E)} (hEstim : Estim.Nonempty) :
    (1 / 4 : ℝ) ≤
      ⨅ θhat : Estim, ⨆ θ' : Θ, (P θ'.1).real {y | d₀ / 2 ≤ dist (θhat.1 y) (T θ'.1)} := by
  have hsep_e : ∀ j k : Fin (M + 1), j ≠ k → ENNReal.ofReal d₀ ≤ edist (T (θ j)) (T (θ k)) :=
    fun j k hjk ↦ by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hsep j k hjk)
  rw [← iInf_iSup_measureReal_congr fun f θ' ↦ event_edist_eq_dist (d₀ / 2) f (T θ')]
  exact reduction_many_hypotheses_estim edist_comm edist_triangle hP T hM hθ hfin hkl hd₀
    hsep_e hEstim

/-- Pseudometric specialization of `reduction_many_hypotheses` over all functions `θhat : Y → E`. -/
theorem reduction_many_hypotheses_dist [PseudoMetricSpace E]
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {M : ℕ} (hM : 2 ≤ M) {θ : Fin (M + 1) → β} (hθ : ∀ j, θ j ∈ Θ)
    (hfin : ∀ j, klDiv (P (θ j)) (P (θ 0)) ≠ ⊤)
    (hkl : (∑ j : Fin M, (klDiv (P (θ j.succ)) (P (θ 0))).toReal) / (M : ℝ) ≤
      (1 / 3 : ℝ) * Real.log M)
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (hsep : ∀ j k : Fin (M + 1), j ≠ k → d₀ ≤ dist (T (θ j)) (T (θ k))) :
    (1 / 4 : ℝ) ≤ ⨅ θhat : Y → E, ⨆ θ' : Θ, (P θ'.1).real {y | d₀ / 2 ≤ dist (θhat y) (T θ'.1)} :=
  le_iInf_all_of_univ (fun _ ↦ T (θ 0)) (fun _ ↦ Real.iSup_nonneg fun _ ↦ measureReal_nonneg)
    (reduction_many_hypotheses_dist_estim hP T hM hθ hfin hkl hd₀ hsep
      ⟨fun _ ↦ T (θ 0), mem_univ _⟩)

end ManyHypotheses

section UnidentifiableReduction

variable {β Y E : Type*} [MeasurableSpace Y]

/-- Sharp minimax probability lower bound `1 / 2` under unidentifiability (`P θ₀ = P θ₁`) over any
nonempty estimator class `Estim`. -/
theorem reduction_deterministic_estim {ρ : E → E → ℝ≥0∞}
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) (hPeq : P θ₀ = P θ₁)
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (hsep : ENNReal.ofReal d₀ ≤ ρ (T θ₀) (T θ₁))
    {Estim : Set (Y → E)} (hEstim : Estim.Nonempty) :
    (1 / 2 : ℝ) ≤ ⨅ θhat : Estim, ⨆ θ' : Θ,
      (P θ'.1).real {y | ENNReal.ofReal (d₀ / 2) ≤ ρ (θhat.1 y) (T θ'.1)} := by
  have := hP θ₀ hθ₀; have := hP θ₁ hθ₁; have : Nonempty Estim := hEstim.to_subtype
  refine le_ciInf fun θhat ↦ ?_
  have hsum := one_sub_probTvDist_le_add_unmeasurable (P θ₀) (P θ₁)
    (compl_ge_subset_of_sep hsymm htri hd₀ hsep θhat.1)
  rw [hPeq, probTvDist_self, sub_zero] at hsum
  have hbdd := bddAbove_measureReal_on hP
    (fun θ' ↦ {y | ENNReal.ofReal (d₀ / 2) ≤ ρ (θhat.1 y) (T θ')})
  have h₀ := le_ciSup hbdd ⟨θ₀, hθ₀⟩; rw [hPeq] at h₀
  linarith [le_ciSup hbdd ⟨θ₁, hθ₁⟩]

/-- Sharp minimax probability lower bound `1 / 2` under unidentifiability (`P θ₀ = P θ₁`) over all
functions `θhat : Y → E`. -/
theorem reduction_deterministic {ρ : E → E → ℝ≥0∞}
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) (hPeq : P θ₀ = P θ₁)
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (hsep : ENNReal.ofReal d₀ ≤ ρ (T θ₀) (T θ₁)) :
    (1 / 2 : ℝ) ≤ ⨅ θhat : Y → E, ⨆ θ' : Θ,
      (P θ'.1).real {y | ENNReal.ofReal (d₀ / 2) ≤ ρ (θhat y) (T θ'.1)} :=
  le_iInf_all_of_univ (fun _ ↦ T θ₀) (fun _ ↦ Real.iSup_nonneg fun _ ↦ measureReal_nonneg)
    (reduction_deterministic_estim hsymm htri hP T hθ₀ hθ₁ hPeq hd₀ hsep ⟨fun _ ↦ T θ₀, mem_univ _⟩)

/-- Over constant estimators `range (Function.const Y)`, any two parameters `θ₀, θ₁ ∈ Θ` separated
by `ENNReal.ofReal d₀ ≤ ρ (T θ₀) (T θ₁)` (`0 ≤ d₀`) force exact minimax tail probability `1`. -/
theorem reduction_deterministic_const_eq_one {ρ : E → E → ℝ≥0∞}
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ)
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀) (hsep : ENNReal.ofReal d₀ ≤ ρ (T θ₀) (T θ₁)) :
    let ConstEstim : Set (Y → E) := range (Function.const Y)
    (⨅ θhat : ConstEstim, ⨆ θ' : Θ,
      (P θ'.1).real {y | ENNReal.ofReal (d₀ / 2) ≤ ρ (θhat.1 y) (T θ'.1)}) = 1 := by
  intro ConstEstim; have := hP θ₀ hθ₀; have := hP θ₁ hθ₁
  have : Nonempty ConstEstim := ⟨⟨Function.const Y (T θ₀), T θ₀, rfl⟩⟩
  have : Nonempty Θ := ⟨⟨θ₀, hθ₀⟩⟩
  set s := ENNReal.ofReal (d₀ / 2)
  have hval : ∀ θhat : ConstEstim,
      (⨆ θ' : Θ, (P θ'.1).real {y | s ≤ ρ (θhat.1 y) (T θ'.1)}) = 1 := by
    rintro ⟨f, hf⟩; obtain ⟨e, rfl⟩ := hf; simp only [Function.const_apply]
    have hbdd := bddAbove_measureReal_on hP (fun θ' ↦ {y | s ≤ ρ e (T θ')})
    refine le_antisymm (ciSup_le fun θ' ↦ ?_) ?_
    · have := hP θ'.1 θ'.2; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    · by_cases h0 : s ≤ ρ e (T θ₀)
      · refine le_ciSup_of_le hbdd ⟨θ₀, hθ₀⟩ ?_
        have huniv : {y : Y | s ≤ ρ e (T (⟨θ₀, hθ₀⟩ : Θ).1)} = univ := eq_univ_of_forall fun _ ↦ h0
        rw [huniv, probReal_univ]
      · have h1 : s ≤ ρ e (T θ₁) := by
          by_contra h1
          have hsum_lt := ENNReal.add_lt_add (not_le.mp h0) (not_le.mp h1)
          dsimp [s] at hsum_lt
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum_lt
          exact hsum_lt.not_ge (by rw [hsymm e (T θ₀)]; exact hsep.trans (htri (T θ₀) e (T θ₁)))
        refine le_ciSup_of_le hbdd ⟨θ₁, hθ₁⟩ ?_
        have huniv : {y : Y | s ≤ ρ e (T (⟨θ₁, hθ₁⟩ : Θ).1)} = univ := eq_univ_of_forall fun _ ↦ h1
        rw [huniv, probReal_univ]
  simp_rw [hval, ciInf_const]

/-- Pseudometric specialization of `reduction_deterministic_estim` over `Estim`. -/
theorem reduction_deterministic_dist_estim [PseudoMetricSpace E]
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) (hPeq : P θ₀ = P θ₁)
    {Estim : Set (Y → E)} (hEstim : Estim.Nonempty) :
    (1 / 2 : ℝ) ≤ ⨅ θhat : Estim, ⨆ θ' : Θ,
      (P θ'.1).real {y | (1 / 2 : ℝ) * dist (T θ₀) (T θ₁) ≤ dist (θhat.1 y) (T θ'.1)} := by
  rw [← iInf_iSup_measureReal_congr fun f θ' ↦ event_edist_half_eq (T θ₀) (T θ₁) f (T θ')]
  exact reduction_deterministic_estim edist_comm edist_triangle hP T hθ₀ hθ₁ hPeq dist_nonneg
    (by rw [edist_dist]) hEstim

/-- Pseudometric specialization of `reduction_deterministic` over all functions `θhat : Y → E`. -/
theorem reduction_deterministic_dist [PseudoMetricSpace E]
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) (hPeq : P θ₀ = P θ₁) :
    (1 / 2 : ℝ) ≤ ⨅ θhat : Y → E, ⨆ θ' : Θ,
      (P θ'.1).real {y | (1 / 2 : ℝ) * dist (T θ₀) (T θ₁) ≤ dist (θhat y) (T θ'.1)} :=
  le_iInf_all_of_univ (fun _ ↦ T θ₀) (fun _ ↦ Real.iSup_nonneg fun _ ↦ measureReal_nonneg)
    (reduction_deterministic_dist_estim hP T hθ₀ hθ₁ hPeq ⟨fun _ ↦ T θ₀, mem_univ _⟩)

/-- Pseudometric specialization of `reduction_deterministic_const_eq_one` over constant
estimators. -/
theorem reduction_deterministic_dist_const_eq_one [PseudoMetricSpace E]
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) :
    let ConstEstim : Set (Y → E) := range (Function.const Y)
    (⨅ θhat : ConstEstim, ⨆ θ' : Θ,
      (P θ'.1).real {y | (1 / 2 : ℝ) * dist (T θ₀) (T θ₁) ≤ dist (θhat.1 y) (T θ'.1)}) = 1 := by
  intro ConstEstim
  rw [← iInf_iSup_measureReal_congr fun f θ' ↦ event_edist_half_eq (T θ₀) (T θ₁) f (T θ')]
  exact reduction_deterministic_const_eq_one edist_comm edist_triangle hP T hθ₀ hθ₁ dist_nonneg
    (by rw [edist_dist])

/-- Counterexample on `Θ = {0, 1} ⊆ ℝ` with `P _ = gaussianReal 0 1` (`P 0 = P 1`, `dist 0 1 = 1`):
the measurable estimator `fun y : ℝ ↦ if 0 ≤ y then 1 else 0` achieves worst-case tail probability
`1 / 2`, so the minimax tail probability over both measurable and arbitrary estimators equals
`1 / 2 ≠ 1`. -/
theorem not_deterministic_general_eq_one_gaussian :
    let Θ : Set ℝ := {0, 1}
    let P : ℝ → Measure ℝ := fun _ ↦ gaussianReal 0 1
    let θhat₀ : ℝ → ℝ := fun y ↦ if 0 ≤ y then 1 else 0
    P 0 = P 1 ∧ Measurable θhat₀ ∧
    (⨆ θ : Θ, (P θ.1).real {y | (1 / 2 : ℝ) * dist (0 : ℝ) 1 ≤ dist (θhat₀ y) θ.1}) = 1 / 2 ∧
    (⨅ θhat : {f : ℝ → ℝ | Measurable f}, ⨆ θ : Θ,
      (P θ.1).real {y | (1 / 2 : ℝ) * dist (0 : ℝ) 1 ≤ dist (θhat.1 y) θ.1}) = 1 / 2 ∧
    (⨅ θhat : ℝ → ℝ, ⨆ θ : Θ,
      (P θ.1).real {y | (1 / 2 : ℝ) * dist (0 : ℝ) 1 ≤ dist (θhat y) θ.1}) = 1 / 2 ∧
    (⨅ θhat : ℝ → ℝ, ⨆ θ : Θ,
      (P θ.1).real {y | (1 / 2 : ℝ) * dist (0 : ℝ) 1 ≤ dist (θhat y) θ.1}) ≠ 1 := by
  intro Θ P θhat₀
  have hmeas₀ : Measurable θhat₀ :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hdist01 : dist (0 : ℝ) 1 = 1 := by norm_num [Real.dist_eq]
  have hev0 : {y : ℝ | (1 / 2 : ℝ) * dist (0 : ℝ) 1 ≤ dist (θhat₀ y) 0} = Ici (0 : ℝ) := by
    ext y; by_cases hy : 0 ≤ y
    · simp [θhat₀, hy, hdist01]; norm_num
    · simp [θhat₀, hy, hdist01]
  have hev1 : {y : ℝ | (1 / 2 : ℝ) * dist (0 : ℝ) 1 ≤ dist (θhat₀ y) 1} = Iio (0 : ℝ) := by
    ext y; by_cases hy : 0 ≤ y
    · simp [θhat₀, hy, hdist01, not_lt.mpr hy]
    · simp [θhat₀, hy, hdist01, not_le.mp hy]; norm_num
  have hsing0 : (gaussianReal 0 1) ({0} : Set ℝ) = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact withDensity_absolutelyContinuous volume _ Real.volume_singleton
  have hIci_eq_Iio : (gaussianReal 0 1) (Ici (0 : ℝ)) = (gaussianReal 0 1) (Iio (0 : ℝ)) := by
    have hunion : Ici (0 : ℝ) = ({0} : Set ℝ) ∪ Ioi (0 : ℝ) := by
      ext y; simp [le_iff_eq_or_lt, eq_comm]
    have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := (1 : ℝ≥0))
    rw [hunion, measure_union (disjoint_singleton_left.mpr (lt_irrefl 0)) measurableSet_Ioi,
      hsing0, zero_add, ← hneg, Measure.map_apply measurable_neg measurableSet_Ioi, hneg]
    congr 1; ext y; simp
  have hhalf_Iio : (gaussianReal 0 1).real (Iio (0 : ℝ)) = 1 / 2 := by
    have hcompl := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (s := Iio (0 : ℝ))
      measurableSet_Iio
    rw [compl_Iio] at hcompl
    have heq_r : (gaussianReal 0 1).real (Ici (0 : ℝ)) = (gaussianReal 0 1).real (Iio (0 : ℝ)) := by
      rw [measureReal_def, measureReal_def, hIci_eq_Iio]
    linarith
  have hhalf_Ici : (gaussianReal 0 1).real (Ici (0 : ℝ)) = 1 / 2 := by
    rw [measureReal_def, hIci_eq_Iio, ← measureReal_def, hhalf_Iio]
  have h0_mem : (0 : ℝ) ∈ Θ := by simp [Θ]
  have h1_mem : (1 : ℝ) ∈ Θ := by simp [Θ]
  have : Nonempty Θ := ⟨⟨0, h0_mem⟩⟩
  have hPprob : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ) := fun _ _ ↦ inferInstance
  let ev : (ℝ → ℝ) → ℝ → Set ℝ := fun f θ ↦ {y | (1 / 2 : ℝ) * dist (0 : ℝ) 1 ≤ dist (f y) θ}
  have hsup₀ : (⨆ θ : Θ, (P θ.1).real (ev θhat₀ θ.1)) = 1 / 2 := by
    refine le_antisymm (ciSup_le fun θ ↦ ?_)
      (le_ciSup_of_le (bddAbove_measureReal_on hPprob (ev θhat₀)) ⟨0, h0_mem⟩
        (by rw [show ev θhat₀ 0 = Ici 0 from hev0, hhalf_Ici]))
    rcases θ.2 with h0 | h1
    · rw [show ev θhat₀ θ.1 = Ici 0 by rw [h0]; exact hev0, hhalf_Ici]
    · rw [show ev θhat₀ θ.1 = Iio 0 by rw [mem_singleton_iff.mp h1]; exact hev1, hhalf_Iio]
  have hinf_meas :
      (⨅ θhat : {f : ℝ → ℝ | Measurable f}, ⨆ θ : Θ, (P θ.1).real (ev θhat.1 θ.1)) = 1 / 2 :=
    le_antisymm (ciInf_le_of_le (bddBelow_iSup_measureReal ev) ⟨θhat₀, hmeas₀⟩ hsup₀.le)
      (reduction_deterministic_dist_estim hPprob id h0_mem h1_mem rfl ⟨θhat₀, hmeas₀⟩)
  have hinf_all : (⨅ θhat : ℝ → ℝ, ⨆ θ : Θ, (P θ.1).real (ev θhat θ.1)) = 1 / 2 :=
    le_antisymm
      (ciInf_le_of_le ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
        θhat₀ hsup₀.le)
      (reduction_deterministic_dist hPprob id h0_mem h1_mem rfl)
  exact ⟨rfl, hmeas₀, hsup₀, hinf_meas, hinf_all, by rw [hinf_all]; norm_num⟩

end UnidentifiableReduction

section ExpectationReduction

/-- Extended-nonnegative lifting of `ν : ℝ → ℝ` to `ℝ≥0∞`, mapping `⊤` to `⊤` and finite `z` to
`ENNReal.ofReal (ν z.toReal)`. -/
noncomputable def liftMonotoneLoss (ν : ℝ → ℝ) (z : ℝ≥0∞) : ℝ≥0∞ :=
  if z = ⊤ then ⊤ else ENNReal.ofReal (ν z.toReal)

theorem liftMonotoneLoss_def (ν : ℝ → ℝ) (z : ℝ≥0∞) :
    liftMonotoneLoss ν z = if z = ⊤ then ⊤ else ENNReal.ofReal (ν z.toReal) := by rfl

@[simp, grind =]
theorem liftMonotoneLoss_top (ν : ℝ → ℝ) : liftMonotoneLoss ν ⊤ = ⊤ := by
  simp [liftMonotoneLoss_def]

@[simp, grind =]
theorem liftMonotoneLoss_ofReal {ν : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    liftMonotoneLoss ν (ENNReal.ofReal x) = ENNReal.ofReal (ν x) := by
  simp [liftMonotoneLoss_def, ENNReal.toReal_ofReal hx]

/-- Lifting `u ↦ u ^ 2` via `liftMonotoneLoss` agrees with `z ^ (2 : ℝ)`. -/
@[simp, grind =]
theorem liftMonotoneLoss_sq (z : ℝ≥0∞) : liftMonotoneLoss (fun u ↦ u ^ 2) z = z ^ (2 : ℝ) := by
  by_cases hz : z = ⊤
  · rw [hz, liftMonotoneLoss_top, ENNReal.top_rpow_of_pos two_pos]
  · simp only [liftMonotoneLoss_def, hz, ↓reduceIte]
    conv_rhs => rw [← ENNReal.ofReal_toReal hz]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg zero_le_two, Real.rpow_two]

private lemma monotone_liftMonotoneLoss {ν : ℝ → ℝ} (hν : MonotoneOn ν (Ici 0)) :
    Monotone (liftMonotoneLoss ν) := by
  intro z₁ z₂ hz; by_cases hz₂ : z₂ = ⊤
  · rw [hz₂, liftMonotoneLoss_top]; exact le_top
  · have hz₁ : z₁ ≠ ⊤ := ne_top_of_le_ne_top hz₂ hz
    simp only [liftMonotoneLoss_def, hz₁, hz₂, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal
      (hν ENNReal.toReal_nonneg ENNReal.toReal_nonneg (ENNReal.toReal_mono hz₂ hz))

variable {β Y E : Type*} [MeasurableSpace Y]

/-- Markov reduction from a minimax tail-probability lower bound `p` at threshold `ENNReal.ofReal s`
(`0 ≤ s`, `0 ≤ p`) to a minimax expected-loss lower bound `ENNReal.ofReal (p * ν s)`. -/
theorem reduction_to_expectation {ρ : E → E → ℝ≥0∞}
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) {ν : ℝ → ℝ} (hν : MonotoneOn ν (Ici 0)) (hν0 : 0 ≤ ν 0)
    {Estim : Set (Y → E)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, ∀ θ ∈ Θ, AEMeasurable (fun y ↦ ρ (θhat y) (T θ)) (P θ))
    (hprob : p ≤ ⨅ θhat : Estim, ⨆ θ : Θ,
      (P θ.1).real {y | ENNReal.ofReal s ≤ ρ (θhat.1 y) (T θ.1)}) :
    ENNReal.ofReal (p * ν s) ≤
      ⨅ θhat : Estim, ⨆ θ : Θ, ∫⁻ y, liftMonotoneLoss ν (ρ (θhat.1 y) (T θ.1)) ∂(P θ.1) := by
  have : Nonempty Estim := hEstim.to_subtype
  have hνs : 0 ≤ ν s := hν0.trans (hν (le_refl 0) hs hs)
  refine le_ciInf fun θhat ↦ ?_
  set M : ℝ≥0∞ := ⨆ θ : Θ, ∫⁻ y, liftMonotoneLoss ν (ρ (θhat.1 y) (T θ.1)) ∂(P θ.1)
  have hpt : ∀ θ : Θ,
      ENNReal.ofReal ((P θ.1).real {y | ENNReal.ofReal s ≤ ρ (θhat.1 y) (T θ.1)} * ν s) ≤ M := by
    intro θ; have := hP θ.1 θ.2
    set g : Y → ℝ≥0∞ := fun y ↦ ρ (θhat.1 y) (T θ.1)
    have hfg : AEMeasurable (fun y ↦ liftMonotoneLoss ν (g y)) (P θ.1) :=
      (monotone_liftMonotoneLoss hν).measurable.comp_aemeasurable (hmeas θhat.1 θhat.2 θ.1 θ.2)
    have hsub : {y | ENNReal.ofReal s ≤ g y} ⊆
        {y | ENNReal.ofReal (ν s) ≤ liftMonotoneLoss ν (g y)} :=
      fun y hy ↦ by rw [← liftMonotoneLoss_ofReal hs]; exact monotone_liftMonotoneLoss hν hy
    calc ENNReal.ofReal ((P θ.1).real {y | ENNReal.ofReal s ≤ g y} * ν s)
        = ENNReal.ofReal (ν s) * (P θ.1) {y | ENNReal.ofReal s ≤ g y} := by
          rw [mul_comm, ENNReal.ofReal_mul hνs, ofReal_measureReal (measure_ne_top (P θ.1) _)]
      _ ≤ ENNReal.ofReal (ν s) * (P θ.1) {y | ENNReal.ofReal (ν s) ≤ liftMonotoneLoss ν (g y)} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ y, liftMonotoneLoss ν (g y) ∂(P θ.1) := mul_meas_ge_le_lintegral₀ hfg _
      _ ≤ M := le_iSup (fun θ' : Θ ↦ ∫⁻ y, liftMonotoneLoss ν (ρ (θhat.1 y) (T θ'.1)) ∂(P θ'.1)) θ
  rcases eq_or_lt_of_le hp with rfl | hp_pos; · simp
  rcases eq_or_lt_of_le hνs with hνs0 | hνs_pos; · simp [← hνs0]
  by_cases hM : M = ⊤; · rw [hM]; exact le_top
  let ev : (Y → E) → β → Set Y := fun f θ ↦ {y | ENNReal.ofReal s ≤ ρ (f y) (T θ)}
  have hp_θhat : p ≤ ⨆ θ : Θ, (P θ.1).real (ev θhat.1 θ.1) :=
    hprob.trans (ciInf_le (bddBelow_iSup_measureReal ev) θhat)
  have hΘ_ne : Nonempty Θ := by
    by_contra hΘ; have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    rw [Real.iSup_of_isEmpty] at hp_θhat; linarith
  have hsup_le : (⨆ θ : Θ, (P θ.1).real (ev θhat.1 θ.1)) ≤ M.toReal / ν s :=
    ciSup_le fun θ ↦ (le_div_iff₀ hνs_pos).mpr ((ENNReal.ofReal_le_iff_le_toReal hM).mp (hpt θ))
  exact (ENNReal.ofReal_le_iff_le_toReal hM).mpr ((le_div_iff₀ hνs_pos).mp (hp_θhat.trans hsup_le))

/-- Squared-loss specialization of `reduction_to_expectation`. -/
theorem reduction_to_expectation_sq {ρ : E → E → ℝ≥0∞}
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) {Estim : Set (Y → E)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, ∀ θ ∈ Θ, AEMeasurable (fun y ↦ ρ (θhat y) (T θ)) (P θ))
    (hprob : p ≤ ⨅ θhat : Estim, ⨆ θ : Θ,
      (P θ.1).real {y | ENNReal.ofReal s ≤ ρ (θhat.1 y) (T θ.1)}) :
    ENNReal.ofReal (p * s ^ 2) ≤
      ⨅ θhat : Estim, ⨆ θ : Θ, ∫⁻ y, ρ (θhat.1 y) (T θ.1) ^ (2 : ℝ) ∂(P θ.1) := by
  have hmono : MonotoneOn (fun u : ℝ ↦ u ^ 2) (Ici 0) :=
    fun u hu _ _ huv ↦ pow_le_pow_left₀ hu huv 2
  simpa only [liftMonotoneLoss_sq] using
    reduction_to_expectation hP T hs hp hmono (by norm_num) hEstim hmeas hprob

/-- Pseudometric specialization of `reduction_to_expectation` for `dist`. -/
theorem reduction_to_expectation_dist [PseudoMetricSpace E]
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) {ν : ℝ → ℝ} (hν : MonotoneOn ν (Ici 0)) (hν0 : 0 ≤ ν 0)
    {Estim : Set (Y → E)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, ∀ θ ∈ Θ, AEMeasurable (fun y ↦ dist (θhat y) (T θ)) (P θ))
    (hprob : p ≤ ⨅ θhat : Estim, ⨆ θ : Θ, (P θ.1).real {y | s ≤ dist (θhat.1 y) (T θ.1)}) :
    ENNReal.ofReal (p * ν s) ≤
      ⨅ θhat : Estim, ⨆ θ : Θ, ∫⁻ y, ENNReal.ofReal (ν (dist (θhat.1 y) (T θ.1))) ∂(P θ.1) := by
  have hmeas_e : ∀ θhat ∈ Estim, ∀ θ ∈ Θ, AEMeasurable (fun y ↦ edist (θhat y) (T θ)) (P θ) :=
    fun θhat hθhat θ hθ ↦ by simp_rw [edist_dist]; exact (hmeas θhat hθhat θ hθ).ennreal_ofReal
  have hprob_e : p ≤ ⨅ θhat : Estim, ⨆ θ : Θ,
      (P θ.1).real {y | ENNReal.ofReal s ≤ edist (θhat.1 y) (T θ.1)} := by
    rw [iInf_iSup_measureReal_congr fun f θ ↦ event_edist_eq_dist s f (T θ)]; exact hprob
  have h := reduction_to_expectation hP T hs hp hν hν0 hEstim hmeas_e hprob_e
  simpa only [edist_dist, liftMonotoneLoss_ofReal dist_nonneg] using h

/-- Pseudometric squared-loss specialization of `reduction_to_expectation_dist`. -/
theorem reduction_to_expectation_dist_sq [PseudoMetricSpace E]
    {Θ : Set β} {P : β → Measure Y} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) {Estim : Set (Y → E)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, ∀ θ ∈ Θ, AEMeasurable (fun y ↦ dist (θhat y) (T θ)) (P θ))
    (hprob : p ≤ ⨅ θhat : Estim, ⨆ θ : Θ, (P θ.1).real {y | s ≤ dist (θhat.1 y) (T θ.1)}) :
    ENNReal.ofReal (p * s ^ 2) ≤
      ⨅ θhat : Estim, ⨆ θ : Θ, ∫⁻ y, ENNReal.ofReal (dist (θhat.1 y) (T θ.1) ^ 2) ∂(P θ.1) := by
  have hmono : MonotoneOn (fun u : ℝ ↦ u ^ 2) (Ici 0) :=
    fun u hu _ _ huv ↦ pow_le_pow_left₀ hu huv 2
  exact reduction_to_expectation_dist hP T hs hp hmono (by norm_num) hEstim hmeas hprob

end ExpectationReduction

/-! ### 4. Varshamov–Gilbert hypercube packing -/

section VarshamovGilbertHypercube

private def boolXor {η : ℕ} (u v : Fin η → Bool) : Fin η → Bool := fun i ↦ bne (u i) (v i)

private lemma boolXor_involutive {η : ℕ} (u : Fin η → Bool) :
    Function.Involutive (boolXor u) := fun v ↦ by
  ext i; simp only [boolXor]; cases u i <;> cases v i <;> rfl

private lemma hammingDist_false_boolXor {η : ℕ} (u v : Fin η → Bool) :
    hammingDist (fun _ : Fin η ↦ false) (boolXor u v) = hammingDist u v := by
  simp only [hammingDist]; congr 1; refine Finset.filter_congr fun i _ ↦ ?_
  simp only [boolXor]; cases u i <;> cases v i <;> decide

private lemma sum_pow_inv_seven_hammingDist {η : ℕ} :
    ∑ v : Fin η → Bool, (1 / 7 : ℝ) ^ hammingDist (fun _ : Fin η ↦ false) v = (8 / 7 : ℝ) ^ η := by
  have hterm : ∀ v : Fin η → Bool,
      (1 / 7 : ℝ) ^ hammingDist (fun _ : Fin η ↦ false) v =
        ∏ i : Fin η, if v i then (1 / 7 : ℝ) else 1 := fun v ↦ by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1; simp only [hammingDist]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases v i <;> decide
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin η) (b : Bool) ↦ if b then (1 / 7 : ℝ) else 1),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.sum_bool]
  norm_num

private lemma card_openHammingBall_le {η : ℕ} (u : Fin η → Bool) :
    (((Finset.univ : Finset (Fin η → Bool)).filter
      fun v ↦ (hammingDist u v : ℝ) < (η : ℝ) / 8).card : ℝ) ≤
        (2 : ℝ) ^ ((3 / 4 : ℝ) * (η : ℝ)) := by
  let ball : (Fin η → Bool) → Finset (Fin η → Bool) :=
    fun w ↦ Finset.univ.filter fun v ↦ (hammingDist w v : ℝ) < (η : ℝ) / 8
  have hcard_eq : (ball u).card = (ball fun _ ↦ false).card := by
    refine Finset.card_bij (fun v _ ↦ boolXor u v) ?_
      (fun _ _ _ _ heq ↦ (boolXor_involutive u).injective heq) ?_
    · intro v hv; simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rwa [hammingDist_false_boolXor]
    · intro w hw; refine ⟨boolXor u w, ?_, boolXor_involutive u w⟩
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rwa [← hammingDist_false_boolXor u (boolXor u w), boolXor_involutive u w]
  change ((ball u).card : ℝ) ≤ _; rw [hcard_eq]
  have hpt : ∀ v ∈ ball (fun _ ↦ false),
      (7 : ℝ) ^ (-((η : ℝ) / 8)) ≤ (1 / 7 : ℝ) ^ hammingDist (fun _ ↦ false) v := fun v hv ↦ by
    have hlt : (hammingDist (fun _ ↦ false) v : ℝ) ≤ (η : ℝ) / 8 := (Finset.mem_filter.mp hv).2.le
    calc (7 : ℝ) ^ (-((η : ℝ) / 8))
        ≤ (7 : ℝ) ^ (-(hammingDist (fun _ ↦ false) v : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hlt)
      _ = (1 / 7 : ℝ) ^ hammingDist (fun _ ↦ false) v := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have hsum_ball :
      ((ball fun _ ↦ false).card : ℝ) * (7 : ℝ) ^ (-((η : ℝ) / 8)) ≤ (8 / 7 : ℝ) ^ η := by
    calc ((ball fun _ ↦ false).card : ℝ) * (7 : ℝ) ^ (-((η : ℝ) / 8))
        = ∑ _v ∈ ball (fun _ ↦ false), (7 : ℝ) ^ (-((η : ℝ) / 8)) := by simp
      _ ≤ ∑ v ∈ ball (fun _ ↦ false), (1 / 7 : ℝ) ^ hammingDist (fun _ ↦ false) v :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ v : Fin η → Bool, (1 / 7 : ℝ) ^ hammingDist (fun _ ↦ false) v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = (8 / 7 : ℝ) ^ η := sum_pow_inv_seven_hammingDist
  have hmul : ((ball fun _ ↦ false).card : ℝ) ≤ (8 / 7 : ℝ) ^ η * (7 : ℝ) ^ ((η : ℝ) / 8) := by
    have hcancel : (7 : ℝ) ^ (-((η : ℝ) / 8)) * (7 : ℝ) ^ ((η : ℝ) / 8) = 1 := by
      rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 7) ((η : ℝ) / 8)]
  have hbase : (8 / 7 : ℝ) ^ (8 : ℝ) * 7 ≤ 64 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hrpow_eq : (8 / 7 : ℝ) ^ η * (7 : ℝ) ^ ((η : ℝ) / 8) =
      ((8 / 7 : ℝ) ^ (8 : ℝ) * 7) ^ ((η : ℝ) / 8) := by
    rw [Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_mul (by positivity),
      show (8 : ℝ) * ((η : ℝ) / 8) = (η : ℝ) by ring, Real.rpow_natCast]
  calc ((ball fun _ ↦ false).card : ℝ)
      ≤ ((8 / 7 : ℝ) ^ (8 : ℝ) * 7) ^ ((η : ℝ) / 8) := hmul.trans_eq hrpow_eq
    _ ≤ (64 : ℝ) ^ ((η : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = (2 : ℝ) ^ ((3 / 4 : ℝ) * (η : ℝ)) := by
        rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by
            rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
          ← Real.rpow_mul (by norm_num)]
        congr 1; ring

/-- **Varshamov–Gilbert hypercube packing**: for every dimension `η ≥ 8`, there exists a subset `B`
of `Fin η → Bool` containing `fun _ ↦ false`, whose distinct elements have pairwise Hamming distance
at least `η / 8`, and whose nonzero subset `B.erase (fun _ ↦ false)` has cardinality `M ≥ 2`
satisfying `(2 : ℝ) ^ (η / 8) ≤ M` and `η ≤ 12 * Real.log M`. -/
theorem exists_varshamovGilbert_hypercube {η : ℕ} (hη : 8 ≤ η) :
    ∃ B : Finset (Fin η → Bool), (fun _ ↦ false) ∈ B ∧ 2 ≤ (B.erase (fun _ ↦ false)).card ∧
      (2 : ℝ) ^ ((η : ℝ) / 8) ≤ ((B.erase (fun _ ↦ false)).card : ℝ) ∧
      (η : ℝ) ≤ 12 * Real.log ((B.erase (fun _ ↦ false)).card : ℝ) ∧
      ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (η : ℝ) / 8 ≤ (hammingDist b b' : ℝ) := by
  classical
  set z₀ : Fin η → Bool := fun _ ↦ false
  let U : Finset (Fin η → Bool) := Finset.univ
  let sep : Finset (Finset (Fin η → Bool)) := U.powerset.filter fun A ↦
    z₀ ∈ A ∧ ∀ b ∈ A, ∀ b' ∈ A, b ≠ b' → (η : ℝ) / 8 ≤ (hammingDist b b' : ℝ)
  obtain ⟨B, hB_mem, hB_max⟩ := Finset.exists_max_image sep Finset.card ⟨{z₀}, by
    simp only [sep, U, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      Finset.mem_singleton, true_and]
    exact fun b hb b' hb' hne ↦ absurd (hb.trans hb'.symm) hne⟩
  obtain ⟨hz₀B, hB_sep⟩ := (Finset.mem_filter.mp hB_mem).2
  let ball : (Fin η → Bool) → Finset (Fin η → Bool) :=
    fun u ↦ U.filter fun v ↦ (hammingDist u v : ℝ) < (η : ℝ) / 8
  have hη8 : (8 : ℝ) ≤ η := by exact_mod_cast hη
  have hcov : U ⊆ B.biUnion ball := by
    intro v hv; rw [Finset.mem_biUnion]; by_cases hvB : v ∈ B
    · exact ⟨v, hvB, Finset.mem_filter.mpr ⟨hv, by simp; linarith⟩⟩
    · have hnot : insert v B ∉ sep := fun hmem ↦ by
        have hle := hB_max (insert v B) hmem; rw [Finset.card_insert_of_notMem hvB] at hle; omega
      simp only [sep, U, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        Finset.mem_insert, hz₀B, or_true, true_and, not_forall] at hnot
      obtain ⟨x, hx, y, hy, hxy, hlt⟩ := hnot; push Not at hlt
      rcases hx with rfl | hxB <;> rcases hy with rfl | hyB
      · exact absurd rfl hxy
      · exact ⟨y, hyB, Finset.mem_filter.mpr ⟨hv, by rwa [hammingDist_comm]⟩⟩
      · exact ⟨x, hxB, Finset.mem_filter.mpr ⟨hv, hlt⟩⟩
      · exact absurd hlt.le (not_le_of_gt (lt_of_le_of_ne (hB_sep x hxB y hyB hxy) (by linarith)))
  have hcard_nat : 2 ^ η ≤ ∑ u ∈ B, (ball u).card := by
    rw [← (by simp [U] : U.card = 2 ^ η)]
    exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hcard_real : (2 : ℝ) ^ (η : ℝ) ≤ (B.card : ℝ) * (2 : ℝ) ^ ((3 / 4 : ℝ) * (η : ℝ)) := by
    calc (2 : ℝ) ^ (η : ℝ) = ((2 ^ η : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ∑ u ∈ B, ((ball u).card : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ ∑ _u ∈ B, (2 : ℝ) ^ ((3 / 4 : ℝ) * (η : ℝ)) :=
          Finset.sum_le_sum fun u _ ↦ card_openHammingBall_le u
      _ = (B.card : ℝ) * (2 : ℝ) ^ ((3 / 4 : ℝ) * (η : ℝ)) := by simp
  have hB_ge : (2 : ℝ) ^ ((η : ℝ) / 4) ≤ (B.card : ℝ) := by
    have hsplit : (2 : ℝ) ^ (η : ℝ) =
        (2 : ℝ) ^ ((η : ℝ) / 4) * (2 : ℝ) ^ ((3 / 4 : ℝ) * (η : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((3 / 4 : ℝ) * (η : ℝ))]
  set x : ℝ := (2 : ℝ) ^ ((η : ℝ) / 8)
  have hx_ge_two : 2 ≤ x := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hx_sq : x ^ 2 = (2 : ℝ) ^ ((η : ℝ) / 4) := by
    dsimp [x]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hB_ge_four : 4 ≤ B.card := by exact_mod_cast (show (4 : ℝ) ≤ B.card by nlinarith)
  have herase_real : ((B.erase z₀).card : ℝ) = (B.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hz₀B, Nat.cast_sub (by omega), Nat.cast_one]
  have hx_le_erase : x ≤ ((B.erase z₀).card : ℝ) := by rw [herase_real]; nlinarith
  have hη_le_log : (η : ℝ) ≤ 12 * Real.log ((B.erase z₀).card : ℝ) := by
    have hlog_le : Real.log x ≤ Real.log ((B.erase z₀).card : ℝ) :=
      Real.log_le_log (by linarith) hx_le_erase
    have hlogx : Real.log x = ((η : ℝ) / 8) * Real.log 2 := Real.log_rpow (by norm_num) _
    nlinarith [Real.log_two_gt_d9, Finset.card_erase_of_mem hz₀B]
  exact ⟨B, hz₀B, by rw [Finset.card_erase_of_mem hz₀B]; omega, hx_le_erase, hη_le_log, hB_sep⟩

end VarshamovGilbertHypercube

end Papers.arxiv_2407_14993
