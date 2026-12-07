module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Gaucher, Ephraim Linder, Adam Smith,
   Jonathan Ullman, Lydia Zakynthinou, "A Simple Presentation of Robust Membership Inference
   Attacks", arXiv:2610.36458 (v1), https://arxiv.org/abs/2610.36458v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36458.GaussianPosterior

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Good Realization Set and Score Moments for Gaussian Mean Estimation (`arXiv:2610.36458v1`)

Formalizes the score decompositions, good-realization set (`def:good-set-new`), posterior
disintegration bound `measureReal_gaussianJoint_le_of_posterior`, `G₂`/`G₃`/`G₄` concentration
bounds, and good-realization probability and moment bounds (`lem:good-tuples-new`) from Section 2
and Appendix A of Gaucher, Linder, Smith, Ullman, and Zakynthinou (`arXiv:2610.36458v1`), under
standard Lean axioms.

## Main declarations

- **Score identities**: `avg_inner_sub_eq_inner_sampleMean_sub`,
  `avg_score_eq_inner_sampleMean_sub`, `avg_score_eq_two_terms`,
  `avg_coordScore_eq_inner_sampleMean_sub`, `avg_coordScore_eq_neg_inner_eta_add_inner_r`,
  `sampleMean_sub_gaussianPosteriorMean_eq`, `norm_sampleMean_sub_gaussianPosteriorMean_le`.
- **Good set and high-probability bounds (`def:good-set-new`)**: `gaussianGoodSet`,
  `gaussianGoodSet_def`, `measurableSet_gaussianGoodSet`,
  `measureReal_gaussianJoint_le_of_posterior`, `gaussianMeanMarginal_norm_sampleMean_gt_le`,
  `gaussianMeanMarginal_norm_sampleMean_le_ge`, `gaussianJoint_norm_sampleMean_gt_le`,
  `gaussianPosterior_eta_tail_le`, `gaussianJoint_eta_tail_le`,
  `gaussianPosterior_inner_tail_le`, `gaussianJoint_inner_tail_le`,
  `gaussianGoodSet_prob_and_moments`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36458

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Matrix MatrixOrder NNReal ENNReal Topology Real

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev JointTuple (n d : ℕ) := (Vec d × (Fin n → Vec d)) × Vec d

/-! ### 5. Score decompositions, good set, and moments (`def:good-set-new`) -/

section GoodSetAndMoments

/-- Empirical average of inner products around $\mu$:
$\frac{1}{n}\sum_{i=1}^n \langle v, x_i - \mu \rangle = \langle v, \bar{x} - \mu \rangle$. -/
lemma avg_inner_sub_eq_inner_sampleMean_sub {n d : ℕ} (hn : 0 < n)
    (v μ : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, x i - μ⟫_ℝ = ⟪v, sampleMean x - μ⟫_ℝ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_sum : ∑ i : Fin n, (x i - μ) = ∑ i : Fin n, x i - (n : ℝ) • μ := by
    simp [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
  rw [← inner_sum, h_sum, inner_sub_right, inner_smul_right, mul_sub, ← real_inner_smul_right,
    ← sampleMean_def, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, inner_sub_right]

/-- Unclipped score average identity (`eq:in-case-xbar`). -/
lemma avg_score_eq_inner_sampleMean_sub {n d : ℕ} (hn : 0 < n) {α : ℝ}
    {μ a : EuclideanSpace ℝ (Fin d)} (ha : ‖a - μ‖ ≤ α * √d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, score α μ a (x i) = ⟪a - μ, sampleMean x - μ⟫_ℝ := by
  simp_rw [score_eq_inner_of_norm_le ha]; exact avg_inner_sub_eq_inner_sampleMean_sub hn _ μ x

/-- Two-term posterior decomposition of the `IN` average score (`eq:in-case-two-terms`). -/
lemma avg_score_eq_two_terms {n d : ℕ} (hn : 0 < n) {α ρ : ℝ}
    {μ a : EuclideanSpace ℝ (Fin d)} (ha : ‖a - μ‖ ≤ α * √d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, score α μ a (x i) =
      ‖μ - gaussianPosteriorMean ρ x‖ ^ 2 -
        ⟪a - gaussianPosteriorMean ρ x, μ - gaussianPosteriorMean ρ x⟫_ℝ +
        ⟪a - μ, sampleMean x - gaussianPosteriorMean ρ x⟫_ℝ := by
  let μbar := gaussianPosteriorMean ρ x
  rw [avg_score_eq_inner_sampleMean_sub hn ha x]
  calc ⟪a - μ, sampleMean x - μ⟫_ℝ
      = ⟪(a - μbar) - (μ - μbar), (sampleMean x - μbar) - (μ - μbar)⟫_ℝ := by congr 1 <;> abel
    _ = ⟪μ - μbar, μ - μbar⟫_ℝ - ⟪a - μbar, μ - μbar⟫_ℝ +
          ⟪(a - μbar) - (μ - μbar), sampleMean x - μbar⟫_ℝ := by
          rw [inner_sub_right]; rw [inner_sub_left (a - μbar) (μ - μbar) (μ - μbar)]; ring
    _ = ‖μ - μbar‖ ^ 2 - ⟪a - μbar, μ - μbar⟫_ℝ + ⟪a - μ, sampleMean x - μbar⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq, show (a - μbar) - (μ - μbar) = a - μ by abel]

/-- Coordinate-clipped score average identity (Appendix A). -/
lemma avg_coordScore_eq_inner_sampleMean_sub {n d : ℕ} (hn : 0 < n) (α : ℝ)
    (μ a : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore α μ a (x i) =
      ⟪vecCoordClip α (a - μ), sampleMean x - μ⟫_ℝ := by
  simp_rw [coordScore_def]; exact avg_inner_sub_eq_inner_sampleMean_sub hn _ μ x

/-- Posterior-residual decomposition of the coordinate-clipped `IN` score (Appendix A). -/
lemma avg_coordScore_eq_neg_inner_eta_add_inner_r {n d : ℕ} (hn : 0 < n) (α ρ : ℝ)
    (μ a : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore α μ a (x i) =
      -⟪vecCoordClip α (a - μ), μ - gaussianPosteriorMean ρ x⟫_ℝ +
        ⟪vecCoordClip α (a - μ), sampleMean x - gaussianPosteriorMean ρ x⟫_ℝ := by
  rw [avg_coordScore_eq_inner_sampleMean_sub hn α μ a x,
    show sampleMean x - μ =
      (sampleMean x - gaussianPosteriorMean ρ x) - (μ - gaussianPosteriorMean ρ x) by abel,
    inner_sub_right]
  ring

/-- Algebraic identity for $r = \bar{x} - \bar{\mu}(x) = \frac{1}{\rho^2 n'} \bar{x}$. -/
lemma sampleMean_sub_gaussianPosteriorMean_eq {n d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleMean x - gaussianPosteriorMean ρ x =
      (ρ ^ 2 * gaussianPosteriorPrecision n ρ)⁻¹ • sampleMean x := by
  have hn'_pos : 0 < gaussianPosteriorPrecision n ρ := gaussianPosteriorPrecision_pos n hρ
  rw [gaussianPosteriorMean_def]
  have h_coeff : 1 - (n : ℝ) / gaussianPosteriorPrecision n ρ =
      (ρ ^ 2 * gaussianPosteriorPrecision n ρ)⁻¹ := by
    rw [gaussianPosteriorPrecision_def] at hn'_pos ⊢; field_simp [hρ.ne', hn'_pos.ne']; ring
  ext j; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (sampleMean x j) * h_coeff

/-- Norm bound $\|r\| \le \frac{4\sqrt{d}}{\rho n'}$ under $G_2$. -/
lemma norm_sampleMean_sub_gaussianPosteriorMean_le {n d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ‖sampleMean x‖ ≤ 4 * ρ * √d) :
    ‖sampleMean x - gaussianPosteriorMean ρ x‖ ≤
      4 * √d / (ρ * gaussianPosteriorPrecision n ρ) := by
  have hn'_pos : 0 < gaussianPosteriorPrecision n ρ := gaussianPosteriorPrecision_pos n hρ
  rw [sampleMean_sub_gaussianPosteriorMean_eq hρ, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  calc (ρ ^ 2 * gaussianPosteriorPrecision n ρ)⁻¹ * ‖sampleMean x‖
      ≤ (ρ ^ 2 * gaussianPosteriorPrecision n ρ)⁻¹ * (4 * ρ * √d) :=
        mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (by positivity))
    _ = 4 * √d / (ρ * gaussianPosteriorPrecision n ρ) := by field_simp [hρ.ne', hn'_pos.ne']

/-- Good realization set $G = G_1 \cap G_2 \cap G_3 \cap G_4 \cap G_5$ (`def:good-set-new`). -/
@[expose] def gaussianGoodSet (n d : ℕ) (α ρ : ℝ) :
    Set ((EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d)) :=
  {p | ‖p.2 - p.1.1‖ ≤ α * √d ∧
    ‖sampleMean p.1.2‖ ≤ 4 * ρ * √d ∧
    (1 / 2 : ℝ) * √(d / gaussianPosteriorPrecision n ρ) ≤
        ‖p.1.1 - gaussianPosteriorMean ρ p.1.2‖ ∧
      ‖p.1.1 - gaussianPosteriorMean ρ p.1.2‖ ≤ 2 * √(d / gaussianPosteriorPrecision n ρ) ∧
    ⟪p.2 - gaussianPosteriorMean ρ p.1.2, p.1.1 - gaussianPosteriorMean ρ p.1.2⟫_ℝ ≤
      2 * (α + 2 / √(gaussianPosteriorPrecision n ρ)) * √(d / gaussianPosteriorPrecision n ρ) ∧
    ‖(empCov p.1.1 p.1.2).toEuclideanLin.toContinuousLinearMap‖ ≤ 9 * d / n}

/-- Unfolding formula for `gaussianGoodSet`. -/
lemma gaussianGoodSet_def (n d : ℕ) (α ρ : ℝ) :
    gaussianGoodSet n d α ρ =
      {p | ‖p.2 - p.1.1‖ ≤ α * √d ∧
        ‖sampleMean p.1.2‖ ≤ 4 * ρ * √d ∧
        (1 / 2 : ℝ) * √(d / gaussianPosteriorPrecision n ρ) ≤
            ‖p.1.1 - gaussianPosteriorMean ρ p.1.2‖ ∧
          ‖p.1.1 - gaussianPosteriorMean ρ p.1.2‖ ≤ 2 * √(d / gaussianPosteriorPrecision n ρ) ∧
        ⟪p.2 - gaussianPosteriorMean ρ p.1.2, p.1.1 - gaussianPosteriorMean ρ p.1.2⟫_ℝ ≤
          2 * (α + 2 / √(gaussianPosteriorPrecision n ρ)) *
            √(d / gaussianPosteriorPrecision n ρ) ∧
        ‖(empCov p.1.1 p.1.2).toEuclideanLin.toContinuousLinearMap‖ ≤ 9 * d / n} := rfl

/-- `gaussianGoodSet n d α ρ` is measurable. -/
lemma measurableSet_gaussianGoodSet (n d : ℕ) (α ρ : ℝ) :
    MeasurableSet (gaussianGoodSet n d α ρ) := by
  have hm_am : Measurable (fun p : JointTuple n d ↦ p.2 - p.1.1) :=
    measurable_snd.sub measurable_fst.fst
  have hm_pm : Measurable (fun p : JointTuple n d ↦ gaussianPosteriorMean ρ p.1.2) :=
    (measurable_gaussianPosteriorMean n d ρ).comp measurable_fst.snd
  have hm_emp : Measurable (fun p : JointTuple n d ↦
      (empCov p.1.1 p.1.2).toEuclideanLin.toContinuousLinearMap) :=
    (measurable_empCov_clm n d).comp measurable_fst
  simp only [gaussianGoodSet_def, Set.ofPred_and]
  refine (measurableSet_le (continuous_norm.measurable.comp hm_am) measurable_const).inter ?_
  refine (measurableSet_le (continuous_norm.measurable.comp
      ((measurable_sampleMean n d).comp measurable_fst.snd)) measurable_const).inter ?_
  refine (measurableSet_le measurable_const
      (continuous_norm.measurable.comp (measurable_fst.fst.sub hm_pm))).inter ?_
  refine (measurableSet_le (continuous_norm.measurable.comp (measurable_fst.fst.sub hm_pm))
      measurable_const).inter ?_
  refine (measurableSet_le (continuous_inner.measurable.comp
      ((measurable_snd.sub hm_pm).prodMk (measurable_fst.fst.sub hm_pm))) measurable_const).inter ?_
  exact measurableSet_le (continuous_norm.measurable.comp hm_emp) measurable_const

private lemma inner_one_toEuclideanLin {d : ℕ} (g : Vec d) :
    ⟪g, (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin g⟫_ℝ = ‖g‖ ^ 2 := by
  have : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin g = g := by ext j; simp
  rw [this, real_inner_self_eq_norm_sq]

open scoped Matrix.Norms.L2Operator in
private lemma measureReal_stdGaussian_norm_gt_two_sqrt_le (d : ℕ) :
    (stdGaussian (Vec d)).real {g | 2 * √d < ‖g‖} ≤ Real.exp (-(d : ℝ) / 2) := by
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  have h_op : ‖I‖ ≤ 1 := opNorm_one_le d
  have h_hkz := ProbabilityTheory.measureReal_inner_toEuclideanLin_gt_stdGaussian_le
    (ι := Fin d) Matrix.PosSemidef.one (t := (d : ℝ) / 2) (by positivity)
  have h_sub : {g : Vec d | 2 * √d < ‖g‖} ⊆
      {g | I.trace + 2 * √((I * I).trace * ((d : ℝ) / 2)) + 2 * ‖I‖ * ((d : ℝ) / 2) <
        ⟪g, I.toEuclideanLin g⟫_ℝ} := by
    intro g hg; simp only [Set.mem_ofPred_eq] at hg ⊢
    have h_sq : 4 * (d : ℝ) < ‖g‖ ^ 2 := by
      have hsq := pow_lt_pow_left₀ hg (by positivity) two_ne_zero
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq; linarith
    have h_sqrt_le : 2 * √((d : ℝ) * ((d : ℝ) / 2)) ≤ (3 / 2 : ℝ) * d := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]; nlinarith [sq_nonneg (d : ℝ)]
    have htr : I.trace = (d : ℝ) := by simp [I]
    have htr2 : (I * I).trace = (d : ℝ) := by simp [I]
    have h_op' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_op zero_le_two)
      (by positivity : 0 ≤ (d : ℝ) / 2)
    rw [inner_one_toEuclideanLin, htr, htr2]; linarith
  exact (measureReal_mono h_sub).trans (h_hkz.trans_eq (by congr 1; ring))

private lemma measureReal_stdGaussian_norm_lt_half_sqrt_le (d : ℕ) :
    (stdGaussian (Vec d)).real {g | ‖g‖ < (1 / 2 : ℝ) * √d} ≤ Real.exp (-(d : ℝ) / 8) := by
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  have h_hkz :=
    (HasLaw.id (μ := stdGaussian (Vec d))).measureReal_inner_toEuclideanLin_lt_stdGaussian_le
      Matrix.PosSemidef.one (t := (d : ℝ) / 8) (by positivity)
  have h_sub : {g : Vec d | ‖g‖ < (1 / 2 : ℝ) * √d} ⊆
      {g | ⟪g, I.toEuclideanLin g⟫_ℝ < I.trace - 2 * √((I * I).trace * ((d : ℝ) / 8))} := by
    intro g hg; simp only [Set.mem_ofPred_eq] at hg ⊢
    have h_sq : ‖g‖ ^ 2 < (1 / 4 : ℝ) * d := by
      have hsq := pow_lt_pow_left₀ hg (norm_nonneg _) two_ne_zero
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq; linarith
    have h_sqrt_le : 2 * √((d : ℝ) * ((d : ℝ) / 8)) ≤ (3 / 4 : ℝ) * d := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]; nlinarith [sq_nonneg (d : ℝ)]
    have htr : I.trace = (d : ℝ) := by simp [I]
    have htr2 : (I * I).trace = (d : ℝ) := by simp [I]
    rw [inner_one_toEuclideanLin, htr, htr2]; linarith
  exact (measureReal_mono h_sub).trans (h_hkz.trans_eq (by congr 1; ring))

/-- High-probability $G_2$ upper-tail bound under `gaussianMeanMarginal`:
$\Pr(\|\bar{X}\| > 4 \rho \sqrt{d}) \le e^{-d/2}$ for $0 < n$ and $1 \le \rho$. -/
theorem gaussianMeanMarginal_norm_sampleMean_gt_le {n d : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (gaussianMeanMarginal n d ρ).real {x | 4 * ρ * √d < ‖sampleMean x‖} ≤
      Real.exp (-(d : ℝ) / 2) := by
  let σ : ℝ := √(ρ ^ 2 + (n : ℝ)⁻¹); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_le : σ ≤ 2 * ρ := Real.sqrt_le_iff.mpr ⟨by positivity, by
    have : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    have : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ; nlinarith [sq_nonneg ρ]⟩
  have h_law := gaussianSampleMean_hasLaw (d := d) hn ρ
  have h_scale : multivariateGaussian (0 : Vec d)
      ((ρ ^ 2 + (n : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (stdGaussian (Vec d)).map (fun g ↦ σ • g) := by
    simpa [σ, Real.sq_sqrt (by positivity : 0 ≤ ρ ^ 2 + (n : ℝ)⁻¹)] using
      (TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : Vec d) Matrix.PosSemidef.one 0 σ).symm
  have h_set_meas : MeasurableSet {y : Vec d | 4 * ρ * √d < ‖y‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have h_eq1 : (gaussianMeanMarginal n d ρ).real {x | 4 * ρ * √d < ‖sampleMean x‖} =
      (stdGaussian (Vec d)).real {g | 4 * ρ * √d < ‖σ • g‖} := by
    change (gaussianMeanMarginal n d ρ).real (sampleMean ⁻¹' {y | 4 * ρ * √d < ‖y‖}) = _
    rw [← map_measureReal_apply (measurable_sampleMean n d) h_set_meas, h_law.map_eq, h_scale,
      map_measureReal_apply (continuous_const_smul σ).measurable h_set_meas]; rfl
  rw [h_eq1]
  have h_sub : {g : Vec d | 4 * ρ * √d < ‖σ • g‖} ⊆ {g : Vec d | 2 * √d < ‖g‖} := fun g hg ↦ by
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hσ_pos.le] at hg ⊢
    by_contra hle
    exact absurd (mul_le_mul hσ_le (not_lt.mp hle) (norm_nonneg _) (by positivity)) (by linarith)
  exact (measureReal_mono h_sub).trans (measureReal_stdGaussian_norm_gt_two_sqrt_le d)

/-- Complementary $G_2$ high-probability lower bound:
$1 - e^{-d/2} \le \Pr(\|\bar{X}\| \le 4\rho\sqrt{d})$. -/
theorem gaussianMeanMarginal_norm_sampleMean_le_ge {n d : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    1 - Real.exp (-(d : ℝ) / 2) ≤
      (gaussianMeanMarginal n d ρ).real {x | ‖sampleMean x‖ ≤ 4 * ρ * √d} := by
  have h_gt_meas : MeasurableSet {x : Fin n → Vec d | 4 * ρ * √d < ‖sampleMean x‖} :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp (measurable_sampleMean n d))
  rw [show {x : Fin n → Vec d | ‖sampleMean x‖ ≤ 4 * ρ * √d} =
      {x | 4 * ρ * √d < ‖sampleMean x‖}ᶜ from by ext x; simp,
    probReal_compl_eq_one_sub h_gt_meas]
  linarith [gaussianMeanMarginal_norm_sampleMean_gt_le (d := d) hn hρ]

/-- Joint-measure $G_2$ failure bound: $\Pr((\mu, X, A) \text{ fails } G_2) \le e^{-d/2}$. -/
theorem gaussianJoint_norm_sampleMean_gt_le {n d : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel A] :
    (gaussianJointMeasure n d ρ A).real {p | 4 * ρ * √d < ‖sampleMean p.1.2‖} ≤
      Real.exp (-(d : ℝ) / 2) := by
  have h_fst : (gaussianJointMeasure n d ρ A).map Prod.fst =
      gaussianPriorMeasure d ρ ⊗ₘ gaussianSampleKernel n d := by
    rw [gaussianJointMeasure_def]; exact Measure.fst_compProd _ _
  have h_snd : (gaussianPriorMeasure d ρ ⊗ₘ gaussianSampleKernel n d).map Prod.snd =
      gaussianMeanMarginal n d ρ := by
    rw [← Measure.snd, Measure.snd_compProd, gaussianMeanMarginal_def]
  have h_set_meas : MeasurableSet {x : Fin n → Vec d | 4 * ρ * √d < ‖sampleMean x‖} :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp (measurable_sampleMean n d))
  rw [show {p : JointTuple n d | 4 * ρ * √d < ‖sampleMean p.1.2‖} =
      (Prod.snd ∘ Prod.fst) ⁻¹' {x | 4 * ρ * √d < ‖sampleMean x‖} from rfl,
    ← map_measureReal_apply (measurable_snd.comp measurable_fst) h_set_meas,
    ← Measure.map_map measurable_snd measurable_fst, h_fst, h_snd]
  exact gaussianMeanMarginal_norm_sampleMean_gt_le hn hρ

/-- Posterior $G_3$ failure bound conditioned on $x$. -/
theorem gaussianPosterior_eta_tail_le (n d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (gaussianPosteriorKernel n d ρ x).real
        {μ | ¬ ((1 / 2 : ℝ) * √(d / gaussianPosteriorPrecision n ρ) ≤
            ‖μ - gaussianPosteriorMean ρ x‖ ∧
          ‖μ - gaussianPosteriorMean ρ x‖ ≤ 2 * √(d / gaussianPosteriorPrecision n ρ))} ≤
      2 * Real.exp (-(d : ℝ) / 8) := by
  let n' := gaussianPosteriorPrecision n ρ
  have hn'_pos : 0 < n' := gaussianPosteriorPrecision_pos n hρ
  let s : ℝ := n'⁻¹; have hs_pos : 0 < s := inv_pos.mpr hn'_pos
  let μbar := gaussianPosteriorMean ρ x
  have h_sub_map : (gaussianPosteriorKernel n d ρ x).map (fun μ ↦ μ - μbar) =
      (stdGaussian (Vec d)).map (fun g ↦ √s • g) := by
    rw [gaussianPosteriorKernel_map_sub_eq n d hρ x]
    have h_aff := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : Vec d) Matrix.PosSemidef.one 0 (√s)
    rw [multivariateGaussian_zero_one] at h_aff
    have hfun : (fun z : Vec d ↦ 0 + √s • z) = fun g ↦ √s • g := by funext g; rw [zero_add]
    have hm0 : (0 : Vec d) + √s • 0 = 0 := by simp
    have hs_mat : (√s) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) = n'⁻¹ • 1 := by
      rw [Real.sq_sqrt hs_pos.le]
    rw [hfun, hm0, hs_mat] at h_aff; exact h_aff.symm
  let B : Set (Vec d) := {v | ¬ ((1 / 2 : ℝ) * √(d / n') ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * √(d / n'))}
  have hB_meas : MeasurableSet B :=
    ((measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)).compl
  have h_eq1 : (gaussianPosteriorKernel n d ρ x).real
        {μ | ¬ ((1 / 2 : ℝ) * √(d / n') ≤ ‖μ - μbar‖ ∧ ‖μ - μbar‖ ≤ 2 * √(d / n'))} =
      (stdGaussian (Vec d)).real {g | ‖g‖ < (1 / 2 : ℝ) * √d ∨ 2 * √d < ‖g‖} := by
    have hpre : {μ : Vec d | ¬ ((1 / 2 : ℝ) * √(d / n') ≤ ‖μ - μbar‖ ∧
          ‖μ - μbar‖ ≤ 2 * √(d / n'))} = (fun μ ↦ μ - μbar) ⁻¹' B := rfl
    rw [hpre, ← map_measureReal_apply (measurable_sub_const μbar) hB_meas, h_sub_map,
      map_measureReal_apply (continuous_const_smul (√s)).measurable hB_meas]
    congr 1; ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, not_and, not_le, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), s, div_eq_mul_inv,
      Real.sqrt_mul (Nat.cast_nonneg d), mul_comm (√(d : ℝ)) (√n'⁻¹)]
    have hrt : 0 < √n'⁻¹ := Real.sqrt_pos.mpr hs_pos
    constructor
    · intro h; by_cases h1 : √n'⁻¹ * ‖g‖ < (1 / 2 : ℝ) * (√n'⁻¹ * √d)
      · exact Or.inl (lt_of_mul_lt_mul_left (by linarith) hrt.le)
      · exact Or.inr (lt_of_mul_lt_mul_left (by linarith [h (not_lt.mp h1)]) hrt.le)
    · rintro (h1 | h2)
      · intro _; linarith [mul_lt_mul_of_pos_left h1 hrt]
      · intro _; linarith [mul_lt_mul_of_pos_left h2 hrt]
  rw [h_eq1, show {g : Vec d | ‖g‖ < (1 / 2 : ℝ) * √d ∨ 2 * √d < ‖g‖} =
    {g | ‖g‖ < (1 / 2 : ℝ) * √d} ∪ {g | 2 * √d < ‖g‖} from rfl]
  have h_le2 : (stdGaussian (Vec d)).real {g | 2 * √d < ‖g‖} ≤ Real.exp (-(d : ℝ) / 8) :=
    (measureReal_stdGaussian_norm_gt_two_sqrt_le d).trans
      (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  calc (stdGaussian (Vec d)).real ({g | ‖g‖ < (1 / 2 : ℝ) * √d} ∪ {g | 2 * √d < ‖g‖})
      ≤ (stdGaussian (Vec d)).real {g | ‖g‖ < (1 / 2 : ℝ) * √d} +
        (stdGaussian (Vec d)).real {g | 2 * √d < ‖g‖} := measureReal_union_le _ _
    _ ≤ Real.exp (-(d : ℝ) / 8) + Real.exp (-(d : ℝ) / 8) :=
        add_le_add (measureReal_stdGaussian_norm_lt_half_sqrt_le d) h_le2
    _ = 2 * Real.exp (-(d : ℝ) / 8) := by ring

/-- Uniform posterior disintegration upper bound: if every conditional slice `(x, a)` has
posterior probability at most `C`, then the joint probability under `gaussianJointMeasure` is at
most `C`. -/
lemma measureReal_gaussianJoint_le_of_posterior (n d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel A]
    {s : Set ((EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) {C : ℝ} (hC : 0 ≤ C)
    (h_post : ∀ x a, (gaussianPosteriorKernel n d ρ x).real {μ | ((μ, x), a) ∈ s} ≤ C) :
    (gaussianJointMeasure n d ρ A).real s ≤ C := by
  let e : JointTuple n d ≃ᵐ ((Fin n → Vec d) × Vec d) × Vec d :=
    { toFun := fun p ↦ ((p.1.2, p.2), p.1.1)
      invFun := fun q ↦ ((q.2, q.1.1), q.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := (measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst
      measurable_invFun := (measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd }
  have h_map := map_markovJoint_eq_posterior (gaussianPriorMeasure d ρ) (gaussianSampleKernel n d)
    A (gaussianMeanMarginal n d ρ) (gaussianPosteriorKernel n d ρ)
    (map_swap_gaussianPrior_compProd_sampleKernel n d hρ)
  have hs' : MeasurableSet (e.symm ⁻¹' s) := hs.preimage e.symm.measurable
  rw [Measure.real, show s = e ⁻¹' (e.symm ⁻¹' s) from by ext p; simp,
    ← Measure.map_apply e.measurable hs']
  change ((gaussianJointMeasure n d ρ A).map e (e.symm ⁻¹' s)).toReal ≤ C
  rw [gaussianJointMeasure_def]
  change (((gaussianPriorMeasure d ρ ⊗ₘ gaussianSampleKernel n d) ⊗ₘ
      (A.comap Prod.snd measurable_snd)).map (fun p ↦ ((p.1.2, p.2), p.1.1))
      (e.symm ⁻¹' s)).toReal ≤ C
  rw [h_map, Measure.compProd_apply hs']
  refine ENNReal.toReal_le_of_le_ofReal hC ?_
  calc ∫⁻ r, (gaussianPosteriorKernel n d ρ r.1) (Prod.mk r ⁻¹' (e.symm ⁻¹' s))
        ∂(gaussianMeanMarginal n d ρ ⊗ₘ A)
      ≤ ∫⁻ _, ENNReal.ofReal C ∂(gaussianMeanMarginal n d ρ ⊗ₘ A) := by
        refine lintegral_mono fun r ↦ ?_
        rw [← ofReal_measureReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (h_post r.1 r.2)
    _ = ENNReal.ofReal C := by simp

/-- Joint-measure $G_3$ failure bound: $\Pr((\mu, X, A) \text{ fails } G_3) \le 2 e^{-d/8}$. -/
theorem gaussianJoint_eta_tail_le (n d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel A] :
    (gaussianJointMeasure n d ρ A).real
        {p | ¬ ((1 / 2 : ℝ) * √(d / gaussianPosteriorPrecision n ρ) ≤
            ‖p.1.1 - gaussianPosteriorMean ρ p.1.2‖ ∧
          ‖p.1.1 - gaussianPosteriorMean ρ p.1.2‖ ≤ 2 * √(d / gaussianPosteriorPrecision n ρ))} ≤
      2 * Real.exp (-(d : ℝ) / 8) := by
  have hm_pm : Measurable (fun p : JointTuple n d ↦ gaussianPosteriorMean ρ p.1.2) :=
    (measurable_gaussianPosteriorMean n d ρ).comp measurable_fst.snd
  have hs : MeasurableSet {p : JointTuple n d |
      ¬ ((1 / 2 : ℝ) * √(d / gaussianPosteriorPrecision n ρ) ≤
          ‖p.1.1 - gaussianPosteriorMean ρ p.1.2‖ ∧
        ‖p.1.1 - gaussianPosteriorMean ρ p.1.2‖ ≤ 2 * √(d / gaussianPosteriorPrecision n ρ))} :=
    ((measurableSet_le measurable_const (continuous_norm.measurable.comp
      (measurable_fst.fst.sub hm_pm))).inter
      (measurableSet_le (continuous_norm.measurable.comp
        (measurable_fst.fst.sub hm_pm)) measurable_const)).compl
  exact measureReal_gaussianJoint_le_of_posterior n d hρ A hs (by positivity)
    fun x _ ↦ gaussianPosterior_eta_tail_le n d hρ x

/-- Posterior $G_4$ inner-product tail bound conditioned on $(x, a)$. -/
theorem gaussianPosterior_inner_tail_le (n d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) :
    (gaussianPosteriorKernel n d ρ x).real
        {μ | 2 * ‖a - gaussianPosteriorMean ρ x‖ / √(gaussianPosteriorPrecision n ρ) <
          ⟪a - gaussianPosteriorMean ρ x, μ - gaussianPosteriorMean ρ x⟫_ℝ} ≤
      Real.exp (-2) := by
  let n' := gaussianPosteriorPrecision n ρ
  have hn'_pos : 0 < n' := gaussianPosteriorPrecision_pos n hρ
  let v := a - gaussianPosteriorMean ρ x
  by_cases hv : v = 0
  · rw [show {μ : Vec d | 2 * ‖v‖ / √n' < ⟪v, μ - gaussianPosteriorMean ρ x⟫_ℝ} = ∅ from by
      ext μ; simp [hv], measureReal_empty]
    exact (Real.exp_pos _).le
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hlaw := hasLaw_inner_sub_multivariateGaussian_smul_one
      (gaussianPosteriorMean ρ x) v (inv_nonneg.mpr hn'_pos.le)
    rw [← gaussianPosteriorKernel_apply] at hlaw
    let c : ℝ≥0 := Real.toNNReal n'⁻¹ * ‖v‖₊ ^ 2; let τ : ℝ := 2 * ‖v‖ / √n'
    have h_sub : {μ : Vec d | τ < ⟪v, μ - gaussianPosteriorMean ρ x⟫_ℝ} ⊆
        {μ | τ ≤ ⟪v, μ - gaussianPosteriorMean ρ x⟫_ℝ} :=
      fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)
    have h_tail := (measureReal_mono h_sub).trans
      (measureReal_gaussian_tail_of_hasLaw hlaw le_rfl (by positivity))
    have h_exp : -τ ^ 2 / (2 * (c : ℝ)) = -2 := by
      have hc_eq : (c : ℝ) = n'⁻¹ * ‖v‖ ^ 2 := by
        change (Real.toNNReal n'⁻¹ : ℝ) * ‖v‖ ^ 2 = _
        rw [Real.coe_toNNReal _ (inv_nonneg.mpr hn'_pos.le)]
      rw [hc_eq]; dsimp [τ]; rw [div_pow, mul_pow, Real.sq_sqrt hn'_pos.le]
      field_simp [hn'_pos.ne', hv_pos.ne']
    rwa [h_exp] at h_tail

/-- Joint-measure $G_4$ inner-product failure bound (`≤ exp (-2)`). -/
theorem gaussianJoint_inner_tail_le (n d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel A] :
    (gaussianJointMeasure n d ρ A).real
        {p | 2 * ‖p.2 - gaussianPosteriorMean ρ p.1.2‖ / √(gaussianPosteriorPrecision n ρ) <
          ⟪p.2 - gaussianPosteriorMean ρ p.1.2, p.1.1 - gaussianPosteriorMean ρ p.1.2⟫_ℝ} ≤
      Real.exp (-2) := by
  have hm_pm : Measurable (fun p : JointTuple n d ↦ gaussianPosteriorMean ρ p.1.2) :=
    (measurable_gaussianPosteriorMean n d ρ).comp measurable_fst.snd
  have hm_lhs : Measurable (fun p : JointTuple n d ↦
      2 * ‖p.2 - gaussianPosteriorMean ρ p.1.2‖ / √(gaussianPosteriorPrecision n ρ)) :=
    (measurable_const.mul (continuous_norm.measurable.comp (measurable_snd.sub hm_pm))).div_const _
  have hm_rhs : Measurable (fun p : JointTuple n d ↦
      ⟪p.2 - gaussianPosteriorMean ρ p.1.2, p.1.1 - gaussianPosteriorMean ρ p.1.2⟫_ℝ) :=
    continuous_inner.measurable.comp
      ((measurable_snd.sub hm_pm).prodMk (measurable_fst.fst.sub hm_pm))
  exact measureReal_gaussianJoint_le_of_posterior n d hρ A (measurableSet_lt hm_lhs hm_rhs)
    (Real.exp_pos _).le fun x a ↦ gaussianPosterior_inner_tail_le n d hρ x a

private lemma exp_neg_two_lt_quarter : Real.exp (-2) < (1 / 4 : ℝ) := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith

private lemma four_mul_exp_neg_div_eight_le {d : ℕ} (hd : 64 ≤ d) :
    4 * Real.exp (-(d : ℝ) / 8) ≤ (1 / 64 : ℝ) := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h_inv : Real.exp (-1) < (1 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have hd_real : (64 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h_exp8 : Real.exp (-8) = (Real.exp (-1)) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  calc 4 * Real.exp (-(d : ℝ) / 8) ≤ 4 * Real.exp (-8) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_four
    _ = 4 * (Real.exp (-1)) ^ 8 := by rw [h_exp8]
    _ ≤ 4 * (1 / 2 : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h_inv.le 8) zero_le_four
    _ = (1 / 64 : ℝ) := by norm_num

private lemma gaussianGoodSet_prob_ge {n d : ℕ} (hn : 0 < n) {α ρ : ℝ} (hρ : 0 < ρ)
    (h1_le_ρ : 1 ≤ ρ) (hnd : n ≤ d) (hd64 : 64 ≤ d)
    (A : Kernel (Fin n → Vec d) (Vec d)) [IsMarkovKernel A]
    (hAcc : gaussianAccuracy n d α ρ A) :
    (1 / 8 : ℝ) ≤ (gaussianJointMeasure n d ρ A).real (gaussianGoodSet n d α ρ) := by
  let P := gaussianJointMeasure n d ρ A; let n' := gaussianPosteriorPrecision n ρ
  let E1 : Set (JointTuple n d) := {p | ‖p.2 - p.1.1‖ ≤ α * √d}
  let E2 : Set (JointTuple n d) := {p | ‖sampleMean p.1.2‖ ≤ 4 * ρ * √d}
  let E3 : Set (JointTuple n d) := {p | (1 / 2 : ℝ) * √(d / n') ≤
    ‖p.1.1 - gaussianPosteriorMean ρ p.1.2‖ ∧
    ‖p.1.1 - gaussianPosteriorMean ρ p.1.2‖ ≤ 2 * √(d / n')}
  let E4' : Set (JointTuple n d) := {p | 2 * ‖p.2 - gaussianPosteriorMean ρ p.1.2‖ / √n' <
    ⟪p.2 - gaussianPosteriorMean ρ p.1.2, p.1.1 - gaussianPosteriorMean ρ p.1.2⟫_ℝ}
  let E5 : Set (JointTuple n d) :=
    {p | ‖(empCov p.1.1 p.1.2).toEuclideanLin.toContinuousLinearMap‖ ≤ 9 * d / n}
  have h_sub_compl : (gaussianGoodSet n d α ρ)ᶜ ⊆ E1ᶜ ∪ (E2ᶜ ∪ (E3ᶜ ∪ (E4' ∪ E5ᶜ))) := by
    intro p hp
    by_cases h1 : p ∈ E1; swap; · exact Or.inl h1
    by_cases h2 : p ∈ E2; swap; · exact Or.inr (Or.inl h2)
    by_cases h3 : p ∈ E3; swap; · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4' : p ∈ E4'; · exact Or.inr (Or.inr (Or.inr (Or.inl h4')))
    by_cases h5 : p ∈ E5; swap; · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    have h4_good : ⟪p.2 - gaussianPosteriorMean ρ p.1.2, p.1.1 - gaussianPosteriorMean ρ p.1.2⟫_ℝ ≤
        2 * (α + 2 / √n') * √(d / n') := by
      have h_tri : ‖p.2 - gaussianPosteriorMean ρ p.1.2‖ ≤
          ‖p.2 - p.1.1‖ + ‖p.1.1 - gaussianPosteriorMean ρ p.1.2‖ := by
        simpa [sub_eq_add_neg, add_assoc] using
          norm_add_le (p.2 - p.1.1) (p.1.1 - gaussianPosteriorMean ρ p.1.2)
      have h_norm_le : ‖p.2 - gaussianPosteriorMean ρ p.1.2‖ ≤ (α + 2 / √n') * √d := by
        calc ‖p.2 - gaussianPosteriorMean ρ p.1.2‖
            ≤ ‖p.2 - p.1.1‖ + ‖p.1.1 - gaussianPosteriorMean ρ p.1.2‖ := h_tri
          _ ≤ α * √d + 2 * √(d / n') := add_le_add h1 h3.2
          _ = (α + 2 / √n') * √d := by rw [Real.sqrt_div (Nat.cast_nonneg d)]; ring
      calc ⟪p.2 - gaussianPosteriorMean ρ p.1.2, p.1.1 - gaussianPosteriorMean ρ p.1.2⟫_ℝ
          ≤ 2 * ‖p.2 - gaussianPosteriorMean ρ p.1.2‖ / √n' := not_lt.mp h4'
        _ ≤ 2 * ((α + 2 / √n') * √d) / √n' := by gcongr
        _ = 2 * (α + 2 / √n') * √(d / n') := by rw [Real.sqrt_div (Nat.cast_nonneg d)]; ring
    exact absurd ⟨h1, h2, h3.1, h3.2, h4_good, h5⟩ hp
  have hE1_meas : MeasurableSet E1 :=
    measurableSet_le (continuous_norm.measurable.comp (measurable_snd.sub measurable_fst.fst))
      measurable_const
  have hP1 : P.real E1ᶜ ≤ 1 / 3 := by
    rw [probReal_compl_eq_one_sub hE1_meas]; linarith [(gaussianAccuracy_def n d α ρ A).mp hAcc]
  have h_exp2_le : Real.exp (-(d : ℝ) / 2) ≤ Real.exp (-(d : ℝ) / 8) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hP2 : P.real E2ᶜ ≤ Real.exp (-(d : ℝ) / 8) := by
    rw [show E2ᶜ = {p | 4 * ρ * √d < ‖sampleMean p.1.2‖} from by ext p; simp [E2]]
    exact (gaussianJoint_norm_sampleMean_gt_le hn h1_le_ρ A).trans h_exp2_le
  have hP5 : P.real E5ᶜ ≤ Real.exp (-(d : ℝ) / 8) := by
    rw [show E5ᶜ = {p | 9 * (d : ℝ) / n <
        ‖(empCov p.1.1 p.1.2).toEuclideanLin.toContinuousLinearMap‖} from by ext p; simp [E5]]
    exact (gaussianJoint_empCov_opNorm_tail_le hn hnd ρ A).trans h_exp2_le
  have hU4 := measureReal_union_le (μ := P) E4' E5ᶜ
  have hU3 := (measureReal_union_le (μ := P) E3ᶜ (E4' ∪ E5ᶜ)).trans (add_le_add le_rfl hU4)
  have hU2 := (measureReal_union_le (μ := P) E2ᶜ (E3ᶜ ∪ (E4' ∪ E5ᶜ))).trans (add_le_add le_rfl hU3)
  have hP3 : P.real E3ᶜ ≤ 2 * Real.exp (-(d : ℝ) / 8) := gaussianJoint_eta_tail_le n d hρ A
  have hP4 : P.real E4' ≤ Real.exp (-2) := gaussianJoint_inner_tail_le n d hρ A
  have h_qtr := exp_neg_two_lt_quarter.le
  have h_exp8 := four_mul_exp_neg_div_eight_le hd64
  have h_compl_le : P.real (gaussianGoodSet n d α ρ)ᶜ ≤ (1 / 3 : ℝ) + (1 / 4 : ℝ) + (1 / 64 : ℝ) :=
    calc P.real (gaussianGoodSet n d α ρ)ᶜ
        ≤ P.real (E1ᶜ ∪ (E2ᶜ ∪ (E3ᶜ ∪ (E4' ∪ E5ᶜ)))) := measureReal_mono h_sub_compl
      _ ≤ P.real E1ᶜ + (P.real E2ᶜ + (P.real E3ᶜ + (P.real E4' + P.real E5ᶜ))) :=
          (measureReal_union_le _ _).trans (add_le_add le_rfl hU2)
      _ ≤ (1 / 3 : ℝ) + (Real.exp (-(d : ℝ) / 8) + (2 * Real.exp (-(d : ℝ) / 8) +
          (Real.exp (-2) + Real.exp (-(d : ℝ) / 8)))) := by gcongr
      _ = (1 / 3 : ℝ) + Real.exp (-2) + 4 * Real.exp (-(d : ℝ) / 8) := by ring
      _ ≤ (1 / 3 : ℝ) + (1 / 4 : ℝ) + (1 / 64 : ℝ) := by gcongr
  have h_prob : P.real (gaussianGoodSet n d α ρ) = 1 - P.real (gaussianGoodSet n d α ρ)ᶜ := by
    rw [probReal_compl_eq_one_sub (measurableSet_gaussianGoodSet n d α ρ)]; ring
  linarith

private lemma gaussianGoodSet_score_lower_of_mem {n d : ℕ} (hn : 0 < n) (hd_ge : 4096 ≤ d)
    {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hρ_bd : 4096 * max 1 α ≤ ρ)
    (hd_bd : 4096 * gaussianPosteriorPrecision n ρ * max 1 (α ^ 2) ≤ d)
    {p : JointTuple n d} (hp : p ∈ gaussianGoodSet n d α ρ) :
    (1 / 8 : ℝ) * d / gaussianPosteriorPrecision n ρ ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, score α p.1.1 p.2 (p.1.2 i) := by
  let n' := gaussianPosteriorPrecision n ρ
  have hn'_pos : 0 < n' := gaussianPosteriorPrecision_pos n hρ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rcases hp with ⟨hp1, hp2, hp3l, _, hp4, _⟩
  rw [avg_score_eq_two_terms hn (ρ := ρ) hp1 p.1.2]
  have h_eta_sq : (1 / 4 : ℝ) * (d / n') ≤ ‖p.1.1 - gaussianPosteriorMean ρ p.1.2‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hp3l 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg d) hn'_pos.le)] at hsq; linarith
  have h_err1_a : 2 * α * √(d / n') ≤ (1 / 32 : ℝ) * (d / n') := by
    have h_alpha_le : 4096 * α ^ 2 * n' ≤ d := by
      have := le_trans (mul_le_mul_of_nonneg_left (le_max_right 1 (α ^ 2)) (by positivity)) hd_bd
      nlinarith
    have h_ratio : α * √(n' / d) ≤ 1 / 64 := by
      refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, mul_div_assoc', div_le_iff₀ hd_pos]
      nlinarith
    have h_eq : 2 * α * √(d / n') = 2 * (α * √(n' / d)) * (d / n') := by
      rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_div hn'_pos.le]
      field_simp [Real.sqrt_ne_zero'.mpr hn'_pos, Real.sqrt_ne_zero'.mpr hd_pos]
      rw [Real.sq_sqrt hn'_pos.le, Real.sq_sqrt hd_pos.le]; ring
    rw [h_eq]; nlinarith [div_nonneg (Nat.cast_nonneg d) hn'_pos.le]
  have h_err1_b : 2 * (2 / √n') * √(d / n') ≤ (1 / 16 : ℝ) * (d / n') := by
    have h_sqrt_d : (64 : ℝ) ≤ √d := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]; exact_mod_cast hd_ge
    have h_eq : 2 * (2 / √n') * √(d / n') = (4 / √d) * (d / n') := by
      rw [Real.sqrt_div (Nat.cast_nonneg d)]
      field_simp [Real.sqrt_ne_zero'.mpr hn'_pos, Real.sqrt_ne_zero'.mpr hd_pos]
      rw [Real.sq_sqrt hn'_pos.le, Real.sq_sqrt hd_pos.le]; ring
    rw [h_eq]
    exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)).mpr (by linarith))
      (div_nonneg (Nat.cast_nonneg d) hn'_pos.le)
  have h_err1 : ⟪p.2 - gaussianPosteriorMean ρ p.1.2,
      p.1.1 - gaussianPosteriorMean ρ p.1.2⟫_ℝ ≤ (3 / 32 : ℝ) * (d / n') := by
    have : 2 * (α + 2 / √n') * √(d / n') =
        2 * α * √(d / n') + 2 * (2 / √n') * √(d / n') := by ring
    linarith
  have h_err2 : -((1 / 1024 : ℝ) * (d / n')) ≤
      ⟪p.2 - p.1.1, sampleMean p.1.2 - gaussianPosteriorMean ρ p.1.2⟫_ℝ := by
    have h_cs := abs_real_inner_le_norm (p.2 - p.1.1)
      (sampleMean p.1.2 - gaussianPosteriorMean ρ p.1.2)
    have h_prod : ‖p.2 - p.1.1‖ * ‖sampleMean p.1.2 - gaussianPosteriorMean ρ p.1.2‖ ≤
        (α * √d) * (4 * √d / (ρ * n')) :=
      mul_le_mul hp1 (norm_sampleMean_sub_gaussianPosteriorMean_le hρ hp2)
        (norm_nonneg _) (mul_nonneg hα.le (Real.sqrt_nonneg d))
    have h_eq : (α * √d) * (4 * √d / (ρ * n')) = (4 * α / ρ) * (d / n') := by
      have : √d * √d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
      field_simp [hρ.ne', hn'_pos.ne']; linarith [show 4 * α * (√d * √d) = 4 * α * d by rw [this]]
    have h_ar : 4 * α / ρ ≤ (1 / 1024 : ℝ) := by
      have : 4096 * α ≤ ρ :=
        (mul_le_mul_of_nonneg_left (le_max_right 1 α) (by norm_num)).trans hρ_bd
      rw [div_le_iff₀ hρ]; linarith
    have : -(4 * α / ρ) * (d / n') ≤
        ⟪p.2 - p.1.1, sampleMean p.1.2 - gaussianPosteriorMean ρ p.1.2⟫_ℝ := by
      linarith [(neg_le_of_abs_le h_cs).trans' (neg_le_neg (h_prod.trans_eq h_eq))]
    nlinarith [div_nonneg (Nat.cast_nonneg d) hn'_pos.le]
  have h_final : (1 / 8 : ℝ) * (d / n') ≤
      ‖p.1.1 - gaussianPosteriorMean ρ p.1.2‖ ^ 2 -
        ⟪p.2 - gaussianPosteriorMean ρ p.1.2, p.1.1 - gaussianPosteriorMean ρ p.1.2⟫_ℝ +
        ⟪p.2 - p.1.1, sampleMean p.1.2 - gaussianPosteriorMean ρ p.1.2⟫_ℝ := by
    linarith [div_nonneg (Nat.cast_nonneg d) hn'_pos.le]
  simpa only [mul_div_assoc] using h_final

/-- Good-realization probability lower bound and score first/second moment bounds
(`lem:good-tuples-new`). -/
theorem gaussianGoodSet_prob_and_moments :
    ∃ c C C₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < C₀ ∧
      ∀ (n d : ℕ), 0 < n → ∀ (α ρ : ℝ), 0 < α → 0 < ρ →
        C * max 1 α ≤ ρ →
        C * gaussianPosteriorPrecision n ρ * max 1 (α ^ 2) ≤ d →
        ∀ (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))),
          [IsMarkovKernel A] → gaussianAccuracy n d α ρ A →
          c ≤ (gaussianJointMeasure n d ρ A).real (gaussianGoodSet n d α ρ) ∧
          ∀ p ∈ gaussianGoodSet n d α ρ,
            (c * d / gaussianPosteriorPrecision n ρ ≤
                (n : ℝ)⁻¹ * ∑ i : Fin n, score α p.1.1 p.2 (p.1.2 i) ∧
              (n : ℝ)⁻¹ * ∑ i : Fin n, score α p.1.1 p.2 (p.1.2 i) ≤
                (n : ℝ)⁻¹ * ∑ i : Fin n, max (score α p.1.1 p.2 (p.1.2 i)) 0 ∧
              (n : ℝ)⁻¹ * ∑ i : Fin n, (max (score α p.1.1 p.2 (p.1.2 i)) 0) ^ 2 ≤
                C₀ * α ^ 2 * d ^ 2 / n) := by
  refine ⟨1 / 8, 4096, 9, by norm_num, by norm_num, by norm_num, ?_⟩
  intro n d hn α ρ hα hρ hρ_bd hd_bd A _ hAcc
  have hn'_pos : 0 < gaussianPosteriorPrecision n ρ := gaussianPosteriorPrecision_pos n hρ
  have h1_le_ρ : 1 ≤ ρ := by
    have : 4096 * (1 : ℝ) ≤ 4096 * max 1 α := by gcongr; exact le_max_left 1 α
    linarith
  have hn'_gt_n : (n : ℝ) ≤ gaussianPosteriorPrecision n ρ := by
    rw [gaussianPosteriorPrecision_def]; linarith [sq_nonneg ρ⁻¹]
  have hn_le_d : n ≤ d := by
    have : (1 : ℝ) ≤ max 1 (α ^ 2) := le_max_left 1 (α ^ 2)
    exact_mod_cast (by nlinarith [hn'_pos.le] : (n : ℝ) ≤ d)
  have hd_ge_4096 : 4096 ≤ d := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ max 1 (α ^ 2) := le_max_left 1 (α ^ 2)
    exact_mod_cast (by nlinarith : (4096 : ℝ) ≤ d)
  refine ⟨gaussianGoodSet_prob_ge hn hρ h1_le_ρ hn_le_d (by omega) A hAcc, fun p hp ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨gaussianGoodSet_score_lower_of_mem hn hd_ge_4096 hα hρ hρ_bd hd_bd hp,
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ le_max_left _ 0)
      (inv_nonneg.mpr hn_pos.le), ?_⟩
  rcases hp with ⟨hp1, _, _, _, _, hp5⟩
  have h_term_le : ∀ i : Fin n,
      (max (score α p.1.1 p.2 (p.1.2 i)) 0) ^ 2 ≤ ⟪p.2 - p.1.1, p.1.2 i - p.1.1⟫_ℝ ^ 2 := fun i ↦ by
    rw [score_eq_inner_of_norm_le hp1]
    have h_abs : max ⟪p.2 - p.1.1, p.1.2 i - p.1.1⟫_ℝ 0 ≤ |⟪p.2 - p.1.1, p.1.2 i - p.1.1⟫_ℝ| :=
      max_le (le_abs_self _) (abs_nonneg _)
    simpa [sq_abs] using pow_le_pow_left₀ (le_max_right _ _) h_abs 2
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, (max (score α p.1.1 p.2 (p.1.2 i)) 0) ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪p.2 - p.1.1, p.1.2 i - p.1.1⟫_ℝ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h_term_le i)
          (inv_nonneg.mpr hn_pos.le)
    _ ≤ ‖p.2 - p.1.1‖ ^ 2 * ‖(empCov p.1.1 p.1.2).toEuclideanLin.toContinuousLinearMap‖ :=
        avg_inner_sq_le_norm_sq_mul_opNorm p.1.1 p.1.2 (p.2 - p.1.1)
    _ ≤ (α * √d) ^ 2 * (9 * d / n) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp1 2) hp5 (norm_nonneg _) (by positivity)
    _ = 9 * α ^ 2 * d ^ 2 / n := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring

end GoodSetAndMoments

end Papers.arxiv_2610_36458
