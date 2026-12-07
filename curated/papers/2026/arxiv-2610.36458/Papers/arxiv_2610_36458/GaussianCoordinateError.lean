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

public import Papers.arxiv_2610_36458.GaussianGoodSet

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Coordinatewise Gaussian Error Generalizations (`arXiv:2610.36458v1`)

Formalizes the coordinatewise-accuracy generalizations of the Gaussian differential-privacy lower
bound and membership-inference attack from Section `\label{sec:gauss-generalizations}` and Appendix
`\label{app:many-large-entries}` of Gaucher, Linder, Smith, Ullman, and Zakynthinou
(`arXiv:2610.36458v1`), under standard Lean axioms.

## Main declarations

- **Coordinatewise accuracy (`thm:many-large-entries`)**: `accurateCoordCount`,
  `accurateCoordCount_def`, `accurateCoordCount_cast_eq_sum_indicator`, `accurateCoordCount_le`,
  `measurable_accurateCoordCount_cast`, `measurable_accurateCoordCount`, `gaussianCoordAccuracy`,
  `gaussianCoordAccuracy_def`.
- **Conditional Stein identity and Chebyshev tail (`app:many-large-entries`)**: `coordSteinTerm`,
  `coordSteinTerm_def`, `gaussianPosterior_integral_coordSteinTerm`,
  `gaussianPosterior_coordSteinTerm_lt_le`, `gaussianJoint_coordSteinTerm_lt_le`.
- **Coordinatewise good set and main theorems (`thm:many-large-entries`,
  `sec:gauss-generalizations`)**: `gaussianCoordGoodSet`, `gaussianCoordGoodSet_def`,
  `measurableSet_gaussianCoordGoodSet`, `gaussian_dp_lower_bound_many_large_entries`,
  `gaussian_membership_many_large_entries`, `gaussianCoordAccuracy_sampleMean`,
  `gaussian_coord_theorems_nonvacuous`.

## Source correspondence

From `arxiv-sub-2026-10-26.tex` (`arXiv:2610.36458v1`):

- Section `\label{sec:gauss-generalizations}`: `accurateCoordCount`, `gaussianCoordAccuracy`,
  `gaussian_dp_lower_bound_many_large_entries`,
  `gaussian_membership_many_large_entries`, `gaussianCoordAccuracy_sampleMean`.
- Appendix `\label{app:many-large-entries}`: `coordSteinTerm`,
  `gaussianPosterior_integral_coordSteinTerm`, `gaussianPosterior_coordSteinTerm_lt_le`,
  `gaussianJoint_coordSteinTerm_lt_le`, `gaussianCoordGoodSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36458

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Matrix NNReal ENNReal Topology Real

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev JointTuple (n d : ℕ) := (Vec d × (Fin n → Vec d)) × Vec d

/-! ### 1. Coordinatewise accuracy count and event (`thm:many-large-entries`) -/

section CoordinateAccuracy

/-- Number of coordinates $N = |\{j \in [d] : |a_j - \mu_j| \le \alpha\}|$ estimated within
tolerance $\alpha$ (`thm:many-large-entries`). -/
@[expose] noncomputable def accurateCoordCount {d : ℕ} (α : ℝ)
    (μ a : EuclideanSpace ℝ (Fin d)) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin d ↦ |a j - μ j| ≤ α).card

/-- Unfolding formula for `accurateCoordCount` under `[DecidablePred]`. -/
lemma accurateCoordCount_def {d : ℕ} (α : ℝ) (μ a : EuclideanSpace ℝ (Fin d))
    [DecidablePred fun j : Fin d ↦ |a j - μ j| ≤ α] :
    accurateCoordCount α μ a = (Finset.univ.filter fun j : Fin d ↦ |a j - μ j| ≤ α).card := by
  classical
  simp only [accurateCoordCount]

/-- Real-cast indicator-sum representation
$(N : \mathbb{R}) = \sum_{j=1}^d \mathbf{1}_{\{|t| \le \alpha\}}(a_j - \mu_j)$. -/
lemma accurateCoordCount_cast_eq_sum_indicator {d : ℕ} (α : ℝ)
    (μ a : EuclideanSpace ℝ (Fin d)) :
    (accurateCoordCount α μ a : ℝ) =
      ∑ j : Fin d, {t : ℝ | |t| ≤ α}.indicator (fun _ ↦ (1 : ℝ)) (a j - μ j) := by
  classical
  simp only [accurateCoordCount, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : |a j - μ j| ≤ α <;> simp [hj]

/-- `accurateCoordCount α μ a` never exceeds the ambient dimension $d$. -/
lemma accurateCoordCount_le {d : ℕ} (α : ℝ) (μ a : EuclideanSpace ℝ (Fin d)) :
    accurateCoordCount α μ a ≤ d := by
  classical
  simpa [accurateCoordCount] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin d)) fun j ↦ |a j - μ j| ≤ α)

private lemma measurable_accurateCoordCount_cast_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ) {f g : Ω → Vec d} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω ↦ (accurateCoordCount α (f ω) (g ω) : ℝ) := by
  simp_rw [accurateCoordCount_cast_eq_sum_indicator]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hs : MeasurableSet {t : ℝ | |t| ≤ α} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hj : Measurable fun ω ↦ (g ω) j - (f ω) j :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hg).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hf)
  exact (measurable_const.indicator hs).comp hj

/-- Joint measurability of `(accurateCoordCount α p.1 p.2 : ℝ)` in $(\mu, a)$. -/
lemma measurable_accurateCoordCount_cast {d : ℕ} (α : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (accurateCoordCount α p.1 p.2 : ℝ) :=
  measurable_accurateCoordCount_cast_comp α measurable_fst measurable_snd

/-- Joint measurability of `accurateCoordCount α` in $(\mu, a)$. -/
lemma measurable_accurateCoordCount {d : ℕ} (α : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      accurateCoordCount α p.1 p.2 := by
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : ((fun p : Vec d × Vec d ↦ accurateCoordCount α p.1 p.2) ⁻¹' {k}) =
      (fun p : Vec d × Vec d ↦ (accurateCoordCount α p.1 p.2 : ℝ)) ⁻¹' {(k : ℝ)} := by
    ext p; simp
  rw [hpre]
  exact (measurableSet_singleton (k : ℝ)).preimage (measurable_accurateCoordCount_cast α)

/-- Coordinatewise accuracy condition $\Pr_{\mu, X, A}(N \ge d/2) \ge 1/3$
(`thm:many-large-entries`). -/
@[expose] def gaussianCoordAccuracy (n d : ℕ) (α ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) : Prop :=
  (1 / 3 : ℝ) ≤ (gaussianJointMeasure n d ρ A).real
    {p | (d : ℝ) / 2 ≤ (accurateCoordCount α p.1.1 p.2 : ℝ)}

/-- Unfolding formula for `gaussianCoordAccuracy`. -/
lemma gaussianCoordAccuracy_def (n d : ℕ) (α ρ : ℝ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    gaussianCoordAccuracy n d α ρ A ↔
      (1 / 3 : ℝ) ≤ (gaussianJointMeasure n d ρ A).real
        {p | (d : ℝ) / 2 ≤ (accurateCoordCount α p.1.1 p.2 : ℝ)} := Iff.rfl

end CoordinateAccuracy

/-! ### 2. Conditional Stein identity and variance bound (`app:many-large-entries`) -/

section ConditionalStein

/-- Posterior-residual inner-product term
$S = -\langle [a - \mu]_\alpha, \mu - \bar{\mu}(x) \rangle$ (`app:many-large-entries`). -/
@[expose] noncomputable def coordSteinTerm {n d : ℕ} (α ρ : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -⟪vecCoordClip α (a - μ), μ - gaussianPosteriorMean ρ x⟫_ℝ

/-- Unfolding formula for `coordSteinTerm`. -/
lemma coordSteinTerm_def {n d : ℕ} (α ρ : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d)) :
    coordSteinTerm α ρ μ x a =
      -⟪vecCoordClip α (a - μ), μ - gaussianPosteriorMean ρ x⟫_ℝ := rfl

private lemma measurable_coordSteinTerm_comp {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (α ρ : ℝ)
    {fμ : Ω → Vec d} {fx : Ω → Fin n → Vec d} {fa : Ω → Vec d}
    (hμ : Measurable fμ) (hx : Measurable fx) (ha : Measurable fa) :
    Measurable fun ω ↦ coordSteinTerm α ρ (fμ ω) (fx ω) (fa ω) := by
  simp only [coordSteinTerm_def]
  exact ((continuous_inner (E := Vec d)).measurable.comp
    (((measurable_vecCoordClip α).comp (ha.sub hμ)).prodMk
      (hμ.sub ((measurable_gaussianPosteriorMean n d ρ).comp hx)))).neg

private lemma gaussianPosteriorKernel_eq_map_pi (n d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin n → Vec d) :
    gaussianPosteriorKernel n d ρ x =
      (Measure.pi fun _ : Fin d ↦
          gaussianReal 0 (Real.toNNReal (gaussianPosteriorPrecision n ρ)⁻¹)).map
        (fun y : Fin d → ℝ ↦ gaussianPosteriorMean ρ x + WithLp.toLp 2 y) := by
  let m := gaussianPosteriorMean ρ x
  have hn'_pos : 0 < gaussianPosteriorPrecision n ρ := gaussianPosteriorPrecision_pos n hρ
  have h1 := congrArg (Measure.map fun η : Vec d ↦ m + η)
    (gaussianPosteriorKernel_map_sub_eq n d hρ x)
  rw [Measure.map_map (measurable_const_add m) (measurable_sub_const m),
    show ((fun η : Vec d ↦ m + η) ∘ fun μ : Vec d ↦ μ - m) = id from
      funext fun μ ↦ add_sub_cancel m μ, Measure.map_id,
    multivariateGaussian_smul_one_eq_map_pi d (inv_nonneg.mpr hn'_pos.le),
    Measure.map_map (measurable_const_add m) (WithLp.measurable_toLp 2 _)] at h1
  exact h1

private noncomputable def steinCoordDiff (α : ℝ) (v : ℝ≥0) (aj mj t : ℝ) : ℝ :=
  -coordClip α (aj - (mj + t)) * t -
    (v : ℝ) * {u : ℝ | |u| ≤ α}.indicator (fun _ ↦ (1 : ℝ)) (aj - (mj + t))

private lemma measurable_steinCoordDiff (α : ℝ) (v : ℝ≥0) (aj mj : ℝ) :
    Measurable (steinCoordDiff α v aj mj) := by
  have hsub : Measurable fun t : ℝ ↦ aj - (mj + t) :=
    measurable_const.sub (measurable_const.add measurable_id)
  exact ((((measurable_coordClip α).comp hsub).neg).mul measurable_id).sub
    (measurable_const.mul ((measurable_const.indicator
      (measurableSet_le continuous_abs.measurable measurable_const)).comp hsub))

private lemma memLp_steinCoordDiff {α : ℝ} (hα : 0 ≤ α) (v : ℝ≥0) (aj mj : ℝ) :
    MemLp (steinCoordDiff α v aj mj) 2 (gaussianReal 0 v) := by
  refine (((IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 v)).memLp_two.norm.const_mul α).add
    (memLp_const (v : ℝ))).mono' (measurable_steinCoordDiff α v aj mj).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  dsimp only [steinCoordDiff]; rw [Real.norm_eq_abs]
  have h1 : |-coordClip α (aj - (mj + t)) * t| ≤ α * |t| := by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right (abs_coordClip_le hα _) (abs_nonneg t)
  have h2 : |(v : ℝ) * {u : ℝ | |u| ≤ α}.indicator (fun _ ↦ (1 : ℝ)) (aj - (mj + t))| ≤ (v : ℝ) :=
    by by_cases h : |aj - (mj + t)| ≤ α <;> simp [h, abs_of_nonneg v.coe_nonneg]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma integral_steinCoordDiff_eq_zero {α : ℝ} (hα : 0 < α) {v : ℝ≥0} (hv : 0 < v)
    (aj mj : ℝ) :
    ∫ t : ℝ, steinCoordDiff α v aj mj t ∂gaussianReal 0 v = 0 := by
  have hs : MeasurableSet {t : ℝ | |aj - (mj + t)| ≤ α} :=
    (measurableSet_le continuous_abs.measurable measurable_const).preimage
      (measurable_const.sub (measurable_const.add measurable_id))
  have h1_int : Integrable (fun t : ℝ ↦ -(coordClip α (aj - (mj + t)) * t)) (gaussianReal 0 v) :=
    (((TauCeti.Probability.integrable_abs_gaussianReal 0 v).const_mul α).mono'
      (((measurable_coordClip α).comp
        (measurable_const.sub (measurable_const.add measurable_id))).mul
        measurable_id).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        change ‖coordClip α (aj - (mj + t)) * t‖ ≤ α * |t|
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_coordClip_le hα.le _) (abs_nonneg t))).neg
  have h2_int : Integrable
      (fun t : ℝ ↦ (v : ℝ) * {t : ℝ | |aj - (mj + t)| ≤ α}.indicator (fun _ ↦ (1 : ℝ)) t)
      (gaussianReal 0 v) := ((integrable_const (1 : ℝ)).indicator hs).const_mul (v : ℝ)
  have h_eq : ∀ t : ℝ, steinCoordDiff α v aj mj t = -(coordClip α (aj - (mj + t)) * t) -
      (v : ℝ) * {t : ℝ | |aj - (mj + t)| ≤ α}.indicator (fun _ ↦ (1 : ℝ)) t := fun t ↦ by
    simp [steinCoordDiff, Set.indicator_apply]
  simp_rw [h_eq]
  rw [integral_sub h1_int h2_int, integral_neg,
    integral_coordClip_sub_mul_gaussianReal mj hv aj hα, integral_const_mul,
    integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  ring

private lemma variance_steinCoordDiff_le {α : ℝ} (hα : 0 < α) {v : ℝ≥0} (hv : 0 < v)
    (aj mj : ℝ) :
    Var[steinCoordDiff α v aj mj; gaussianReal 0 v] ≤ 2 * (α ^ 2 * (v : ℝ) + (v : ℝ) ^ 2) := by
  have hmem := memLp_steinCoordDiff hα.le v aj mj
  rw [variance_eq_integral hmem.aemeasurable, integral_steinCoordDiff_eq_zero hα hv aj mj]
  simp_rw [sub_zero]
  have ht2_int : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 v) :=
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 v)).memLp_two.integrable_sq
  calc ∫ t : ℝ, (steinCoordDiff α v aj mj t) ^ 2 ∂gaussianReal 0 v
      ≤ ∫ t : ℝ, (2 * α ^ 2 * t ^ 2 + 2 * (v : ℝ) ^ 2) ∂gaussianReal 0 v := by
        refine integral_mono hmem.integrable_sq
          ((ht2_int.const_mul (2 * α ^ 2)).add (integrable_const _)) fun t ↦ ?_
        let u := -coordClip α (aj - (mj + t)) * t
        let w := (v : ℝ) * {z : ℝ | |z| ≤ α}.indicator (fun _ ↦ (1 : ℝ)) (aj - (mj + t))
        have hu : u ^ 2 ≤ α ^ 2 * t ^ 2 := by
          have hc : (coordClip α (aj - (mj + t))) ^ 2 ≤ α ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_coordClip_le hα.le _) 2
          calc u ^ 2 = (coordClip α (aj - (mj + t))) ^ 2 * t ^ 2 := by dsimp [u]; ring
            _ ≤ α ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg t)
        have hw : w ^ 2 ≤ (v : ℝ) ^ 2 := by
          dsimp [w]; by_cases h : |aj - (mj + t)| ≤ α <;> simp [h, sq_nonneg (v : ℝ)]
        change (u - w) ^ 2 ≤ 2 * α ^ 2 * t ^ 2 + 2 * (v : ℝ) ^ 2
        nlinarith [sq_nonneg (u + w)]
    _ = 2 * (α ^ 2 * (v : ℝ) + (v : ℝ) ^ 2) := by
        rw [integral_add (ht2_int.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul,
          TauCeti.Probability.integral_sq_gaussianReal]
        ring

private lemma sum_steinCoordDiff_eq {n d : ℕ} (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin n → Vec d) (a : Vec d) (y : Fin d → ℝ) :
    ∑ j : Fin d, steinCoordDiff α (Real.toNNReal (gaussianPosteriorPrecision n ρ)⁻¹)
        (a j) ((gaussianPosteriorMean ρ x) j) (y j) =
      coordSteinTerm α ρ (gaussianPosteriorMean ρ x + WithLp.toLp 2 y) x a -
        (accurateCoordCount α (gaussianPosteriorMean ρ x + WithLp.toLp 2 y) a : ℝ) /
          gaussianPosteriorPrecision n ρ := by
  let m := gaussianPosteriorMean ρ x
  let n' := gaussianPosteriorPrecision n ρ
  have hn'_pos : 0 < n' := gaussianPosteriorPrecision_pos n hρ
  have hv_coe : ((Real.toNNReal n'⁻¹ : ℝ≥0) : ℝ) = n'⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr hn'_pos.le)
  have h1 : coordSteinTerm α ρ (m + WithLp.toLp 2 y) x a =
      ∑ j : Fin d, -coordClip α (a j - (m j + y j)) * y j := by
    rw [coordSteinTerm_def, show (m + WithLp.toLp 2 y) - gaussianPosteriorMean ρ x =
      WithLp.toLp 2 y from add_sub_cancel_left m _, PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, vecCoordClip_apply, PiLp.sub_apply,
      PiLp.add_apply]
    change -(y j * coordClip α (a.ofLp j - (m.ofLp j + y j))) =
      -coordClip α (a.ofLp j - (m.ofLp j + y j)) * y j
    ring
  have h2 : (accurateCoordCount α (m + WithLp.toLp 2 y) a : ℝ) / n' =
      ∑ j : Fin d, n'⁻¹ * {u : ℝ | |u| ≤ α}.indicator (fun _ ↦ (1 : ℝ)) (a j - (m j + y j)) := by
    rw [accurateCoordCount_cast_eq_sum_indicator, div_eq_inv_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [steinCoordDiff, hv_coe, n', m]

/-- Conditional Stein identity under `gaussianPosteriorKernel`:
$\mathbb{E}[S \mid X = x, A = a] = \frac{1}{n'} \mathbb{E}[N \mid X = x, A = a]$
(`app:many-large-entries`). -/
theorem gaussianPosterior_integral_coordSteinTerm (n d : ℕ) {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) :
    ∫ μ, coordSteinTerm α ρ μ x a ∂gaussianPosteriorKernel n d ρ x =
      (∫ μ, (accurateCoordCount α μ a : ℝ) ∂gaussianPosteriorKernel n d ρ x) /
        gaussianPosteriorPrecision n ρ := by
  let m := gaussianPosteriorMean ρ x; let n' := gaussianPosteriorPrecision n ρ
  have hn'_pos : 0 < n' := gaussianPosteriorPrecision_pos n hρ
  let v : ℝ≥0 := Real.toNNReal n'⁻¹
  have hv : 0 < v := Real.toNNReal_pos.mpr (inv_pos.mpr hn'_pos)
  let ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
  let φ : (Fin d → ℝ) → Vec d := fun y ↦ m + WithLp.toLp 2 y
  have hφ : Measurable φ := (measurable_const_add m).comp (WithLp.measurable_toLp 2 _)
  have h_post := gaussianPosteriorKernel_eq_map_pi n d hρ x
  have hN_meas : Measurable fun μ : Vec d ↦ (accurateCoordCount α μ a : ℝ) :=
    measurable_accurateCoordCount_cast_comp α measurable_id measurable_const
  have hS_meas : Measurable fun μ : Vec d ↦ coordSteinTerm α ρ μ x a :=
    measurable_coordSteinTerm_comp α ρ measurable_id measurable_const measurable_const
  have hW_int : ∀ j : Fin d,
      Integrable (fun y : Fin d → ℝ ↦ steinCoordDiff α v (a j) (m j) (y j)) ν := fun j ↦
    ((memLp_steinCoordDiff hα.le v (a j) (m j)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 v) j)).integrable one_le_two
  have hdiff_int : Integrable
      (fun y : Fin d → ℝ ↦ coordSteinTerm α ρ (φ y) x a - (accurateCoordCount α (φ y) a : ℝ) / n')
      ν := (integrable_finsetSum Finset.univ fun j _ ↦ hW_int j).congr
    (ae_of_all _ fun y ↦ sum_steinCoordDiff_eq α hρ x a y)
  have hN_int : Integrable (fun y : Fin d → ℝ ↦ (accurateCoordCount α (φ y) a : ℝ) / n') ν :=
    Integrable.of_bound ((hN_meas.comp hφ).div_const n').aestronglyMeasurable (d / n')
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn'_pos.le)]
        exact div_le_div_of_nonneg_right (by exact_mod_cast accurateCoordCount_le α (φ y) a)
          hn'_pos.le)
  have hS_int : Integrable (fun y : Fin d → ℝ ↦ coordSteinTerm α ρ (φ y) x a) ν :=
    (hdiff_int.add hN_int).congr (ae_of_all _ fun _ ↦ sub_add_cancel _ _)
  rw [h_post, integral_map hφ.aemeasurable hS_meas.aestronglyMeasurable,
    integral_map hφ.aemeasurable hN_meas.aestronglyMeasurable, ← integral_div]
  have hzero : ∫ y : Fin d → ℝ,
      (coordSteinTerm α ρ (φ y) x a - (accurateCoordCount α (φ y) a : ℝ) / n') ∂ν = 0 := by
    rw [integral_congr_ae (ae_of_all _ fun y ↦ (sum_steinCoordDiff_eq α hρ x a y).symm),
      integral_finsetSum Finset.univ fun j _ ↦ hW_int j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← integral_map (measurable_pi_apply j).aemeasurable
      (measurable_steinCoordDiff α v (a j) (m j)).aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 v) j).map_eq]
    exact integral_steinCoordDiff_eq_zero hα hv (a j) (m j)
  rw [integral_sub hS_int hN_int] at hzero
  exact sub_eq_zero.mp hzero

/-- Conditional Chebyshev lower-tail bound on `coordSteinTerm`: for $0 < d$, $\alpha > 0$, and
$\rho > 0$,
$\Pr_{\mu \sim \mathrm{Post}(x)}(S < (N - d/4)/n') \le \frac{32(\alpha^2 n' + 1)}{d}$
(`app:many-large-entries`). -/
theorem gaussianPosterior_coordSteinTerm_lt_le (n : ℕ) {d : ℕ} (hd : 0 < d) {α ρ : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) :
    (gaussianPosteriorKernel n d ρ x).real
        {μ | coordSteinTerm α ρ μ x a <
          ((accurateCoordCount α μ a : ℝ) - (d : ℝ) / 4) / gaussianPosteriorPrecision n ρ} ≤
      32 * (α ^ 2 * gaussianPosteriorPrecision n ρ + 1) / d := by
  let m := gaussianPosteriorMean ρ x; let n' := gaussianPosteriorPrecision n ρ
  have hn'_pos : 0 < n' := gaussianPosteriorPrecision_pos n hρ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let v : ℝ≥0 := Real.toNNReal n'⁻¹
  have hv : 0 < v := Real.toNNReal_pos.mpr (inv_pos.mpr hn'_pos)
  have hv_coe : (v : ℝ) = n'⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hn'_pos.le)
  let ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 v
  let φ : (Fin d → ℝ) → Vec d := fun y ↦ m + WithLp.toLp 2 y
  have hφ : Measurable φ := (measurable_const_add m).comp (WithLp.measurable_toLp 2 _)
  let g : Fin d → ℝ → ℝ := fun j ↦ steinCoordDiff α v (a j) (m j)
  let Z : (Fin d → ℝ) → ℝ := ∑ j : Fin d, fun y ↦ g j (y j)
  have hg_mem : ∀ j : Fin d, MemLp (g j) 2 (gaussianReal 0 v) :=
    fun j ↦ memLp_steinCoordDiff hα.le v (a j) (m j)
  have hW_int : ∀ j : Fin d, Integrable (fun y : Fin d → ℝ ↦ g j (y j)) ν := fun j ↦
    ((hg_mem j).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 v) j)).integrable one_le_two
  have hZ_mem : MemLp Z 2 ν :=
    (memLp_finsetSum Finset.univ fun j _ ↦ (hg_mem j).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 v) j)).ae_eq
      (ae_of_all _ fun y ↦ by simp [Z])
  have hZ_mean : ∫ y, Z y ∂ν = 0 := by
    simp_rw [Z, Finset.sum_apply]
    rw [integral_finsetSum Finset.univ fun j _ ↦ hW_int j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← integral_map (measurable_pi_apply j).aemeasurable
      (measurable_steinCoordDiff α v (a j) (m j)).aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 v) j).map_eq]
    exact integral_steinCoordDiff_eq_zero hα hv (a j) (m j)
  have hZ_var : Var[Z; ν] ≤ 2 * (d : ℝ) * (α ^ 2 * n' + 1) / n' ^ 2 := by
    rw [variance_sum_pi hg_mem]
    calc ∑ j : Fin d, Var[g j; gaussianReal 0 v]
        ≤ ∑ _ : Fin d, 2 * (α ^ 2 * (v : ℝ) + (v : ℝ) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ variance_steinCoordDiff_le hα hv (a j) (m j)
      _ = (d : ℝ) * (2 * (α ^ 2 * n'⁻¹ + (n'⁻¹) ^ 2)) := by simp [hv_coe]
      _ = 2 * (d : ℝ) * (α ^ 2 * n' + 1) / n' ^ 2 := by field_simp [hn'_pos.ne']
  let E : Set (Vec d) :=
    {μ | coordSteinTerm α ρ μ x a < ((accurateCoordCount α μ a : ℝ) - (d : ℝ) / 4) / n'}
  have hE_meas : MeasurableSet E := measurableSet_lt
    (measurable_coordSteinTerm_comp α ρ measurable_id measurable_const measurable_const)
    (((measurable_accurateCoordCount_cast_comp α measurable_id measurable_const).sub
      measurable_const).div_const n')
  rw [gaussianPosteriorKernel_eq_map_pi n d hρ x, map_measureReal_apply hφ hE_meas]
  let t : ℝ := (d : ℝ) / (4 * n')
  have ht_pos : 0 < t := div_pos hd_pos (by positivity)
  have h_sub : φ ⁻¹' E ⊆ {y : Fin d → ℝ | t ≤ |Z y - ∫ y', Z y' ∂ν|} := fun y hy ↦ by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E] at hy ⊢
    have hZy : Z y = coordSteinTerm α ρ (φ y) x a - (accurateCoordCount α (φ y) a : ℝ) / n' := by
      simpa [Z, g, φ, m, n'] using sum_steinCoordDiff_eq α hρ x a y
    rw [hZ_mean, sub_zero, hZy]
    have h_eq_t : ((accurateCoordCount α (φ y) a : ℝ) - (d : ℝ) / 4) / n' =
        (accurateCoordCount α (φ y) a : ℝ) / n' - t := by dsimp [t]; field_simp [hn'_pos.ne']
    have hlt : t < -(coordSteinTerm α ρ (φ y) x a - (accurateCoordCount α (φ y) a : ℝ) / n') := by
      linarith
    exact hlt.le.trans (neg_le_abs _)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hZ_mem ht_pos)
  rw [← measureReal_def, ENNReal.toReal_ofReal
    (div_nonneg (variance_nonneg Z ν) (sq_nonneg t))] at hto
  calc ν.real (φ ⁻¹' E)
      ≤ ν.real {y : Fin d → ℝ | t ≤ |Z y - ∫ y', Z y' ∂ν|} := measureReal_mono h_sub
    _ ≤ (2 * (d : ℝ) * (α ^ 2 * n' + 1) / n' ^ 2) / t ^ 2 :=
        hto.trans (div_le_div_of_nonneg_right hZ_var (sq_nonneg t))
    _ = 32 * (α ^ 2 * n' + 1) / d := by dsimp [t]; field_simp [hn'_pos.ne', hd_pos.ne']; ring

/-- Joint-measure Chebyshev bound on `coordSteinTerm`:
$\Pr_{\mu, X, A}(S < (N - d/4)/n') \le \frac{32(\alpha^2 n' + 1)}{d}$
(`app:many-large-entries`). -/
theorem gaussianJoint_coordSteinTerm_lt_le (n : ℕ) {d : ℕ} (hd : 0 < d) {α ρ : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ)
    (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel A] :
    (gaussianJointMeasure n d ρ A).real
        {p | coordSteinTerm α ρ p.1.1 p.1.2 p.2 <
          ((accurateCoordCount α p.1.1 p.2 : ℝ) - (d : ℝ) / 4) /
            gaussianPosteriorPrecision n ρ} ≤
      32 * (α ^ 2 * gaussianPosteriorPrecision n ρ + 1) / d := by
  have hn'_pos : 0 < gaussianPosteriorPrecision n ρ := gaussianPosteriorPrecision_pos n hρ
  have hs : MeasurableSet {p : JointTuple n d |
      coordSteinTerm α ρ p.1.1 p.1.2 p.2 <
        ((accurateCoordCount α p.1.1 p.2 : ℝ) - (d : ℝ) / 4) /
          gaussianPosteriorPrecision n ρ} :=
    measurableSet_lt
      (measurable_coordSteinTerm_comp α ρ measurable_fst.fst measurable_fst.snd measurable_snd)
      (((measurable_accurateCoordCount_cast_comp α measurable_fst.fst measurable_snd).sub
        measurable_const).div_const _)
  exact measureReal_gaussianJoint_le_of_posterior n d hρ A hs (by positivity)
    fun x a ↦ gaussianPosterior_coordSteinTerm_lt_le n hd hα hρ x a

end ConditionalStein

/-! ### 3. Coordinatewise good set, DP lower bound, and membership attack -/

section MainCoordinateTheorems

/-- Coordinatewise good realization set combining $\{N \ge d/2\}$, $G_2$,
$\{S \ge (N - d/4)/n'\}$, and $G_5$ (`app:many-large-entries`, `sec:gauss-generalizations`). -/
@[expose] def gaussianCoordGoodSet (n d : ℕ) (α ρ : ℝ) :
    Set ((EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d)) :=
  {p | (d : ℝ) / 2 ≤ (accurateCoordCount α p.1.1 p.2 : ℝ) ∧
    ‖sampleMean p.1.2‖ ≤ 4 * ρ * √d ∧
    ((accurateCoordCount α p.1.1 p.2 : ℝ) - (d : ℝ) / 4) / gaussianPosteriorPrecision n ρ ≤
      coordSteinTerm α ρ p.1.1 p.1.2 p.2 ∧
    ‖(empCov p.1.1 p.1.2).toEuclideanLin.toContinuousLinearMap‖ ≤ 9 * d / n}

/-- Unfolding formula for `gaussianCoordGoodSet`. -/
lemma gaussianCoordGoodSet_def (n d : ℕ) (α ρ : ℝ) :
    gaussianCoordGoodSet n d α ρ =
      {p | (d : ℝ) / 2 ≤ (accurateCoordCount α p.1.1 p.2 : ℝ) ∧
        ‖sampleMean p.1.2‖ ≤ 4 * ρ * √d ∧
        ((accurateCoordCount α p.1.1 p.2 : ℝ) - (d : ℝ) / 4) / gaussianPosteriorPrecision n ρ ≤
          coordSteinTerm α ρ p.1.1 p.1.2 p.2 ∧
        ‖(empCov p.1.1 p.1.2).toEuclideanLin.toContinuousLinearMap‖ ≤ 9 * d / n} := rfl

/-- `gaussianCoordGoodSet n d α ρ` is measurable. -/
lemma measurableSet_gaussianCoordGoodSet (n d : ℕ) (α ρ : ℝ) :
    MeasurableSet (gaussianCoordGoodSet n d α ρ) := by
  have hm_N : Measurable fun p : JointTuple n d ↦ (accurateCoordCount α p.1.1 p.2 : ℝ) :=
    measurable_accurateCoordCount_cast_comp α measurable_fst.fst measurable_snd
  have hm_emp : Measurable fun p : JointTuple n d ↦
      (empCov p.1.1 p.1.2).toEuclideanLin.toContinuousLinearMap :=
    (measurable_empCov_clm n d).comp measurable_fst
  simp only [gaussianCoordGoodSet_def, Set.ofPred_and]
  refine (measurableSet_le measurable_const hm_N).inter ?_
  refine (measurableSet_le (continuous_norm.measurable.comp
      ((measurable_sampleMean n d).comp measurable_fst.snd)) measurable_const).inter ?_
  refine (measurableSet_le ((hm_N.sub measurable_const).div_const _)
      (measurable_coordSteinTerm_comp α ρ measurable_fst.fst measurable_fst.snd
        measurable_snd)).inter ?_
  exact measurableSet_le (continuous_norm.measurable.comp hm_emp) measurable_const

private lemma exp_neg_half_le_inv_256 {d : ℕ} (hd : 16 ≤ d) :
    Real.exp (-(d : ℝ) / 2) ≤ (1 / 256 : ℝ) := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h_inv : Real.exp (-1) < (1 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have hd_real : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  calc Real.exp (-(d : ℝ) / 2) ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-1)) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (1 / 2 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le h_inv.le 8
    _ = (1 / 256 : ℝ) := by norm_num

private lemma gaussianPosteriorPrecision_le_two_mul {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    gaussianPosteriorPrecision n ρ ≤ 2 * (n : ℝ) := by
  rw [gaussianPosteriorPrecision_def]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
  have hsq : ρ⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr (zero_le_one.trans hρ)]
  linarith

private lemma gaussianCoordGoodSet_prob_ge {n d : ℕ} (hn : 0 < n) {α ρ : ℝ}
    (hα : 0 < α) (hρ_bd : 4096 * max 1 α ≤ ρ) (hd_bd : 4096 * (n + α ^ 2 * n ^ 2) ≤ d)
    (A : Kernel (Fin n → Vec d) (Vec d)) [IsMarkovKernel A]
    (hAcc : gaussianCoordAccuracy n d α ρ A) :
    (1 / 4 : ℝ) ≤ (gaussianJointMeasure n d ρ A).real (gaussianCoordGoodSet n d α ρ) := by
  have h1_le_ρ : 1 ≤ ρ := by
    have : 4096 * (1 : ℝ) ≤ 4096 * max 1 α := by gcongr; exact le_max_left 1 α
    linarith
  have hρ : 0 < ρ := zero_lt_one.trans_le h1_le_ρ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd_4096 : 4096 ≤ d := by exact_mod_cast (by nlinarith [sq_nonneg (α * n)] : (4096 : ℝ) ≤ d)
  have hd : 0 < d := by omega
  have hnd : n ≤ d := by exact_mod_cast (by nlinarith [sq_nonneg (α * n)] : (n : ℝ) ≤ d)
  let P := gaussianJointMeasure n d ρ A
  let n' := gaussianPosteriorPrecision n ρ
  have hn'_le : n' ≤ 2 * (n : ℝ) := gaussianPosteriorPrecision_le_two_mul hn h1_le_ρ
  let E1 : Set (JointTuple n d) := {p | (d : ℝ) / 2 ≤ (accurateCoordCount α p.1.1 p.2 : ℝ)}
  let E2 : Set (JointTuple n d) := {p | ‖sampleMean p.1.2‖ ≤ 4 * ρ * √d}
  let E3 : Set (JointTuple n d) :=
    {p | ((accurateCoordCount α p.1.1 p.2 : ℝ) - (d : ℝ) / 4) / n' ≤
      coordSteinTerm α ρ p.1.1 p.1.2 p.2}
  let E5 : Set (JointTuple n d) :=
    {p | ‖(empCov p.1.1 p.1.2).toEuclideanLin.toContinuousLinearMap‖ ≤ 9 * d / n}
  have h_sub : (gaussianCoordGoodSet n d α ρ)ᶜ ⊆ E1ᶜ ∪ (E2ᶜ ∪ (E3ᶜ ∪ E5ᶜ)) := fun p hp ↦ by
    by_cases h1 : p ∈ E1; swap; · exact Or.inl h1
    by_cases h2 : p ∈ E2; swap; · exact Or.inr (Or.inl h2)
    by_cases h3 : p ∈ E3; swap; · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h5 : p ∈ E5; swap; · exact Or.inr (Or.inr (Or.inr h5))
    exact absurd ⟨h1, h2, h3, h5⟩ hp
  have hP1 : P.real E1ᶜ ≤ 2 / 3 := by
    rw [probReal_compl_eq_one_sub
      (measurableSet_le measurable_const
        (measurable_accurateCoordCount_cast_comp α measurable_fst.fst measurable_snd))]
    linarith [(gaussianCoordAccuracy_def n d α ρ A).mp hAcc]
  have hP2 : P.real E2ᶜ ≤ 1 / 256 := by
    rw [show E2ᶜ = {p | 4 * ρ * √d < ‖sampleMean p.1.2‖} from by ext p; simp [E2]]
    exact (gaussianJoint_norm_sampleMean_gt_le hn h1_le_ρ A).trans
      (exp_neg_half_le_inv_256 (by omega))
  have hP3 : P.real E3ᶜ ≤ 1 / 64 := by
    rw [show E3ᶜ = {p | coordSteinTerm α ρ p.1.1 p.1.2 p.2 <
        ((accurateCoordCount α p.1.1 p.2 : ℝ) - (d : ℝ) / 4) / n'} from by ext p; simp [E3]]
    refine (gaussianJoint_coordSteinTerm_lt_le n hd hα hρ A).trans ?_
    rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h_an : α ^ 2 * n' ≤ 2 * α ^ 2 * (n : ℝ) ^ 2 := by
      calc α ^ 2 * n' ≤ α ^ 2 * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hn'_le (sq_nonneg α)
        _ = 2 * (α ^ 2 * (n : ℝ)) := by ring
        _ ≤ 2 * (α ^ 2 * (n : ℝ) ^ 2) := by gcongr
        _ = 2 * α ^ 2 * (n : ℝ) ^ 2 := by ring
    linarith
  have hP5 : P.real E5ᶜ ≤ 1 / 256 := by
    rw [show E5ᶜ = {p | 9 * (d : ℝ) / n <
        ‖(empCov p.1.1 p.1.2).toEuclideanLin.toContinuousLinearMap‖} from by ext p; simp [E5]]
    exact (gaussianJoint_empCov_opNorm_tail_le hn hnd ρ A).trans
      (exp_neg_half_le_inv_256 (by omega))
  have hU3 := measureReal_union_le (μ := P) E3ᶜ E5ᶜ
  have hU2 := (measureReal_union_le (μ := P) E2ᶜ (E3ᶜ ∪ E5ᶜ)).trans (add_le_add le_rfl hU3)
  have h_compl : P.real (gaussianCoordGoodSet n d α ρ)ᶜ ≤
      (2 / 3 : ℝ) + ((1 / 256 : ℝ) + ((1 / 64 : ℝ) + (1 / 256 : ℝ))) :=
    (measureReal_mono h_sub).trans (((measureReal_union_le _ _).trans (add_le_add le_rfl hU2)).trans
      (by gcongr))
  rw [show P.real (gaussianCoordGoodSet n d α ρ) =
      1 - P.real (gaussianCoordGoodSet n d α ρ)ᶜ by
    rw [probReal_compl_eq_one_sub (measurableSet_gaussianCoordGoodSet n d α ρ)]; ring]
  linarith

private lemma gaussianCoordGoodSet_moments {n d : ℕ} (hn : 0 < n) {α ρ : ℝ}
    (hα : 0 < α) (hρ_bd : 4096 * max 1 α ≤ ρ)
    {p : JointTuple n d} (hp : p ∈ gaussianCoordGoodSet n d α ρ) :
    (1 / 16 : ℝ) * d / n ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore α p.1.1 p.2 (p.1.2 i) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore α p.1.1 p.2 (p.1.2 i) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, max (coordScore α p.1.1 p.2 (p.1.2 i)) 0 ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, (max (coordScore α p.1.1 p.2 (p.1.2 i)) 0) ^ 2 ≤
        9 * α ^ 2 * d ^ 2 / n := by
  have h1_le_ρ : 1 ≤ ρ := by
    have : 4096 * (1 : ℝ) ≤ 4096 * max 1 α := by gcongr; exact le_max_left 1 α
    linarith
  have hρ : 0 < ρ := zero_lt_one.trans_le h1_le_ρ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let n' := gaussianPosteriorPrecision n ρ
  have hn'_pos : 0 < n' := gaussianPosteriorPrecision_pos n hρ
  have hn'_le : n' ≤ 2 * (n : ℝ) := gaussianPosteriorPrecision_le_two_mul hn h1_le_ρ
  rcases hp with ⟨hp1, hp2, hp3, hp5⟩
  refine ⟨?_, mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ le_max_left _ 0)
    (inv_nonneg.mpr hn_pos.le), ?_⟩
  · rw [avg_coordScore_eq_neg_inner_eta_add_inner_r hn α ρ p.1.1 p.2 p.1.2, ← coordSteinTerm_def]
    have hS_ge : (1 / 4 : ℝ) * (d / n') ≤ coordSteinTerm α ρ p.1.1 p.1.2 p.2 := by
      calc (1 / 4 : ℝ) * (d / n') = ((d : ℝ) / 4) / n' := by ring
        _ ≤ ((accurateCoordCount α p.1.1 p.2 : ℝ) - (d : ℝ) / 4) / n' :=
            div_le_div_of_nonneg_right (by linarith) hn'_pos.le
        _ ≤ coordSteinTerm α ρ p.1.1 p.1.2 p.2 := hp3
    have h_cs := abs_real_inner_le_norm (vecCoordClip α (p.2 - p.1.1))
      (sampleMean p.1.2 - gaussianPosteriorMean ρ p.1.2)
    have h_prod : ‖vecCoordClip α (p.2 - p.1.1)‖ *
        ‖sampleMean p.1.2 - gaussianPosteriorMean ρ p.1.2‖ ≤ (4 * α / ρ) * (d / n') := by
      calc _ ≤ (α * √d) * (4 * √d / (ρ * n')) :=
            mul_le_mul (norm_vecCoordClip_le hα.le _)
              (norm_sampleMean_sub_gaussianPosteriorMean_le hρ hp2)
              (norm_nonneg _) (mul_nonneg hα.le (Real.sqrt_nonneg d))
        _ = (4 * α / ρ) * (d / n') := by
            have hsq : √d * √d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
            field_simp [hρ.ne', hn'_pos.ne']
            linarith [show 4 * α * (√d * √d) = 4 * α * d by rw [hsq]]
    have h_ar : 4 * α / ρ ≤ (1 / 8 : ℝ) := by
      have : 4096 * α ≤ ρ :=
        (mul_le_mul_of_nonneg_left (le_max_right 1 α) (by norm_num)).trans hρ_bd
      rw [div_le_iff₀ hρ]; linarith
    have h_r_ge : -((1 / 8 : ℝ) * (d / n')) ≤
        ⟪vecCoordClip α (p.2 - p.1.1), sampleMean p.1.2 - gaussianPosteriorMean ρ p.1.2⟫_ℝ := by
      have : -(4 * α / ρ) * (d / n') ≤
          ⟪vecCoordClip α (p.2 - p.1.1), sampleMean p.1.2 - gaussianPosteriorMean ρ p.1.2⟫_ℝ := by
        linarith [(neg_le_of_abs_le h_cs).trans' (neg_le_neg h_prod)]
      nlinarith [div_nonneg (Nat.cast_nonneg d) hn'_pos.le]
    have h_dn' : (1 / 16 : ℝ) * d / n ≤ (1 / 8 : ℝ) * (d / n') := by
      calc (1 / 16 : ℝ) * d / n = (1 / 8 : ℝ) * ((d : ℝ) / (2 * n)) := by ring
        _ ≤ (1 / 8 : ℝ) * ((d : ℝ) / n') := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Nat.cast_nonneg d) hn'_pos hn'_le) (by norm_num)
    linarith
  · have h_term : ∀ i : Fin n, (max (coordScore α p.1.1 p.2 (p.1.2 i)) 0) ^ 2 ≤
        ⟪vecCoordClip α (p.2 - p.1.1), p.1.2 i - p.1.1⟫_ℝ ^ 2 := fun i ↦ by
      rw [coordScore_def]
      let u := ⟪vecCoordClip α (p.2 - p.1.1), p.1.2 i - p.1.1⟫_ℝ
      have habs : max u 0 ≤ |u| := max_le (le_abs_self u) (abs_nonneg u)
      simpa [u, sq_abs] using pow_le_pow_left₀ (le_max_right u 0) habs 2
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, (max (coordScore α p.1.1 p.2 (p.1.2 i)) 0) ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪vecCoordClip α (p.2 - p.1.1), p.1.2 i - p.1.1⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h_term i)
            (inv_nonneg.mpr hn_pos.le)
      _ ≤ ‖vecCoordClip α (p.2 - p.1.1)‖ ^ 2 *
            ‖(empCov p.1.1 p.1.2).toEuclideanLin.toContinuousLinearMap‖ :=
          avg_inner_sq_le_norm_sq_mul_opNorm p.1.1 p.1.2 (vecCoordClip α (p.2 - p.1.1))
      _ ≤ (α * √d) ^ 2 * (9 * d / n) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_vecCoordClip_le hα.le _) 2)
            hp5 (norm_nonneg _) (by positivity)
      _ = 9 * α ^ 2 * d ^ 2 / n := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring

private lemma min_sum_le_sum_min {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) {B : ℝ}
    (hB : 0 ≤ B) :
    min (∑ i : Fin n, s i) B ≤ ∑ i : Fin n, min (s i) B := by
  by_cases hex : ∃ i : Fin n, B ≤ s i
  · rcases hex with ⟨i₀, hi₀⟩
    exact (min_le_right _ _).trans ((min_eq_right hi₀).symm.trans_le
      (Finset.single_le_sum (fun i _ ↦ le_min (hs i) hB) (Finset.mem_univ i₀)))
  · push Not at hex
    rw [Finset.sum_congr rfl fun i _ ↦ min_eq_left (hex i).le]
    exact min_le_left _ _

private lemma measurable_coordScore_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (α : ℝ)
    {fμ fa fz : Ω → Vec d} (hμ : Measurable fμ) (ha : Measurable fa) (hz : Measurable fz) :
    Measurable fun ω ↦ coordScore α (fμ ω) (fa ω) (fz ω) := by
  simp only [coordScore_def]
  exact (continuous_inner (E := Vec d)).measurable.comp
    (((measurable_vecCoordClip α).comp (ha.sub hμ)).prodMk (hz.sub hμ))

/-- **Gaussian differential privacy lower bound with many large coordinate errors**
(`thm:many-large-entries`): for every $\varepsilon^* > 0$, there exist constants $c, C > 0$ such
that when $\rho \ge C \max(1, \alpha)$ and $d \ge C(n + \alpha^2 n^2)$, no Markov mechanism
satisfying `gaussianCoordAccuracy n d α ρ A` is $(\varepsilon^*, c/n)$-differentially private. -/
theorem gaussian_dp_lower_bound_many_large_entries (εStar : ℝ) (hε : 0 < εStar) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n d : ℕ), 0 < n → ∀ (α ρ : ℝ), 0 < α →
        C * max 1 α ≤ ρ →
        C * (n + α ^ 2 * n ^ 2) ≤ d →
        ∀ (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
          [IsMarkovKernel A], gaussianCoordAccuracy n d α ρ A →
          ¬ InformationTheory.IsDifferentiallyPrivate (fun x ↦ A x) εStar (c / n) := by
  have h1_exp : 1 < Real.exp εStar := Real.one_lt_exp_iff.mpr hε
  let c : ℝ := 1 / 8
  let C : ℝ := 65536 * (Real.exp εStar) ^ 2
  have hC_gt : 65536 < C := by
    dsimp [C]; linarith [one_lt_pow₀ h1_exp two_ne_zero]
  refine ⟨c, C, by norm_num, by linarith, ?_⟩
  intro n d hn α ρ hα hρ_bd hd_bd A _ hAcc hDP
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ_4096 : 4096 * max 1 α ≤ ρ := by nlinarith [le_max_left (1 : ℝ) α]
  have hd_4096 : 4096 * (n + α ^ 2 * n ^ 2) ≤ d := by
    nlinarith [show 0 ≤ (n : ℝ) + α ^ 2 * n ^ 2 by positivity]
  have hd_pos : (0 : ℝ) < d := by nlinarith [sq_nonneg (α * n)]
  let L : ℝ := (1 / 16 : ℝ) * d
  have hL : 0 ≤ L := by positivity
  let F : Vec d → Vec d → Vec d → ℝ := fun a z μ ↦ min (max (coordScore α μ a z) 0) L
  have hF_meas : Measurable fun q : (Vec d × Vec d) × Vec d ↦ F q.1.1 q.1.2 q.2 :=
    ((measurable_coordScore_comp α measurable_snd measurable_fst.fst measurable_fst.snd).max
      measurable_const).min measurable_const
  have hF_bdd : ∀ a z μ, 0 ≤ F a z μ ∧ F a z μ ≤ L := fun _ _ _ ↦
    ⟨le_min (le_max_right _ _) hL, min_le_right _ _⟩
  have hRep := gaussian_replaceOne_le hn ρ A hL hDP hF_meas hF_bdd
  have hOut : gaussianOutExpectation n d ρ A F ≤ α * √d := by
    rw [gaussianOutExpectation_def]
    have h_slice : ∀ p : JointTuple n d,
        ∫ z, F p.2 z p.1.1 ∂multivariateGaussian p.1.1 1 ≤ α * √d := fun p ↦ by
      have hlaw := gaussian_out_coordScore_hasLaw p.1.1 p.2 α
      have hpos_int : Integrable (fun z ↦ max (coordScore α p.1.1 p.2 z) 0)
          (multivariateGaussian p.1.1 1) := by
        have hg : Integrable (fun x : ℝ ↦ max x 0)
            ((multivariateGaussian p.1.1 1).map (fun z ↦ coordScore α p.1.1 p.2 z)) := by
          rw [hlaw.map_eq]
          exact (TauCeti.Probability.integrable_abs_gaussianReal 0 _).mono'
            (continuous_id.max continuous_const).aestronglyMeasurable (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (le_max_right x 0)]
              exact max_le (le_abs_self x) (abs_nonneg x))
        exact (integrable_map_measure (continuous_id.max continuous_const).aestronglyMeasurable
          hlaw.aemeasurable).mp hg
      have hF_int : Integrable (fun z ↦ F p.2 z p.1.1) (multivariateGaussian p.1.1 1) :=
        Integrable.of_bound
          (((measurable_coordScore_comp α measurable_const measurable_const measurable_id).max
            measurable_const).min measurable_const).aestronglyMeasurable L
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg (hF_bdd p.2 z p.1.1).1]; exact (hF_bdd p.2 z p.1.1).2)
      have hsqrt_pi : 1 ≤ √(2 * π) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [Real.two_le_pi]
      calc ∫ z, F p.2 z p.1.1 ∂multivariateGaussian p.1.1 1
          ≤ ∫ z, max (coordScore α p.1.1 p.2 z) 0 ∂multivariateGaussian p.1.1 1 :=
            integral_mono hF_int hpos_int fun z ↦ min_le_left _ _
        _ ≤ α * √d / √(2 * π) := gaussian_out_coordScore_posPart_integral_le p.1.1 p.2 hα.le
        _ ≤ α * √d / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt_pi
        _ = α * √d := div_one _
    exact (integral_mono_of_nonneg
      (ae_of_all _ fun p ↦ integral_nonneg fun z ↦ (hF_bdd p.2 z p.1.1).1)
      (integrable_const (α * √d)) (ae_of_all _ h_slice)).trans_eq (by simp)
  have hIn : (1 / 64 : ℝ) * (d / n) ≤ gaussianInExpectation n d ρ A F := by
    let P := gaussianJointMeasure n d ρ A
    let G := gaussianCoordGoodSet n d α ρ
    have hG_meas : MeasurableSet G := measurableSet_gaussianCoordGoodSet n d α ρ
    have hG_prob : (1 / 4 : ℝ) ≤ P.real G :=
      gaussianCoordGoodSet_prob_ge hn hα hρ_4096 hd_4096 A hAcc
    let g : JointTuple n d → ℝ := fun p ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F p.2 (p.1.2 i) p.1.1
    have hg_meas : Measurable g := measurable_const.mul (Finset.measurable_sum Finset.univ
      fun i _ ↦ (((measurable_coordScore_comp α measurable_fst.fst measurable_snd
        ((measurable_pi_apply i).comp measurable_fst.snd)).max measurable_const).min
        measurable_const))
    have hg_nn : ∀ p, 0 ≤ g p := fun p ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun i _ ↦ (hF_bdd p.2 (p.1.2 i) p.1.1).1)
    have hg_int : Integrable g P := Integrable.of_bound hg_meas.aestronglyMeasurable L
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (hg_nn p)]
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          (hF_bdd p.2 (p.1.2 i) p.1.1).2) (inv_nonneg.mpr hn_pos.le)).trans_eq
          (by simp [hn_pos.ne']))
    have hind_le : ∫ p, G.indicator (fun _ ↦ L / n) p ∂P ≤ ∫ p, g p ∂P := by
      refine integral_mono ((integrable_const _).indicator hG_meas) hg_int fun p ↦ ?_
      by_cases hp : p ∈ G
      · rw [Set.indicator_of_mem hp]
        obtain ⟨hm1, hm2, _⟩ := gaussianCoordGoodSet_moments hn hα hρ_4096 hp
        have hsum_ge : L ≤ ∑ i : Fin n, max (coordScore α p.1.1 p.2 (p.1.2 i)) 0 := by
          have := mul_le_mul_of_nonneg_left (hm1.trans hm2) hn_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
          dsimp [L]
          linarith [show (n : ℝ) * ((1 / 16 : ℝ) * d / n) = (1 / 16 : ℝ) * d by
            field_simp [hn_pos.ne']]
        have htrunc : L ≤ ∑ i : Fin n, F p.2 (p.1.2 i) p.1.1 :=
          (min_eq_right hsum_ge).symm.trans_le (min_sum_le_sum_min (fun i ↦ le_max_right _ _) hL)
        exact (div_eq_inv_mul L n).trans_le (mul_le_mul_of_nonneg_left htrunc (by positivity))
      · rw [Set.indicator_of_notMem hp]; exact hg_nn p
    rw [gaussianInExpectation_def]
    calc (1 / 64 : ℝ) * (d / n) = (1 / 4 : ℝ) * (L / n) := by dsimp [L]; ring
      _ ≤ P.real G * (L / n) := mul_le_mul_of_nonneg_right hG_prob (by positivity)
      _ = ∫ p, G.indicator (fun _ ↦ L / n) p ∂P := by
          rw [integral_indicator hG_meas, setIntegral_const, smul_eq_mul]
      _ ≤ ∫ p, g p ∂P := hind_le
  have hterm1 : Real.exp εStar * (α * √d) ≤ (1 / 256 : ℝ) * (d / n) := by
    have hC_sub : 65536 * (Real.exp εStar) ^ 2 * (α ^ 2 * n ^ 2) ≤ d := by
      have : C * (α ^ 2 * n ^ 2) ≤ C * (n + α ^ 2 * n ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn_pos.le) (by linarith)
      dsimp [C] at this hd_bd; linarith
    have hsq : ((256 * Real.exp εStar * α * n) * √d) ^ 2 ≤ (d : ℝ) ^ 2 := by
      calc ((256 * Real.exp εStar * α * n) * √d) ^ 2
          = 65536 * (Real.exp εStar) ^ 2 * (α ^ 2 * n ^ 2) * (d : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
        _ ≤ (d : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right hC_sub (Nat.cast_nonneg d)
        _ = (d : ℝ) ^ 2 := by ring
    have hlin := (sq_le_sq₀ (by positivity) (Nat.cast_nonneg d)).mp hsq
    calc Real.exp εStar * (α * √d)
        = (256 * Real.exp εStar * α * n * √d) / (256 * n) := by field_simp [hn_pos.ne']
      _ ≤ (d : ℝ) / (256 * n) := div_le_div_of_nonneg_right hlin (by positivity)
      _ = (1 / 256 : ℝ) * (d / n) := by ring
  have hcomb : (1 / 64 : ℝ) * (d / n) ≤ (3 / 256 : ℝ) * (d / n) := by
    calc (1 / 64 : ℝ) * (d / n)
        ≤ Real.exp εStar * gaussianOutExpectation n d ρ A F + (c / n) * L := hIn.trans hRep
      _ ≤ Real.exp εStar * (α * √d) + (c / n) * L :=
          add_le_add (mul_le_mul_of_nonneg_left hOut (Real.exp_pos _).le) le_rfl
      _ ≤ (1 / 256 : ℝ) * (d / n) + (1 / 128 : ℝ) * (d / n) := by
          rw [show (c / n) * L = (1 / 128 : ℝ) * (d / n) by dsimp [c, L]; ring]
          exact add_le_add hterm1 le_rfl
      _ = (3 / 256 : ℝ) * (d / n) := by ring
  linarith [mul_lt_mul_of_pos_right (by norm_num : (3 / 256 : ℝ) < 1 / 64) (div_pos hd_pos hn_pos)]

private lemma memberTest_eq_one_iff_le (τ s : ℝ) : memberTest τ s = 1 ↔ τ ≤ s :=
  ⟨fun h ↦ by by_contra hlt; rw [memberTest_of_gt (not_le.mp hlt)] at h; norm_num at h,
    memberTest_of_le⟩

private lemma le_max_zero_iff_of_pos {τ s : ℝ} (hτ : 0 < τ) : τ ≤ max s 0 ↔ τ ≤ s :=
  ⟨fun h ↦ by
    rcases le_total s 0 with hs | hs
    · rw [max_eq_right hs] at h; exact absurd h (not_le.mpr hτ)
    · rwa [max_eq_left hs] at h,
    fun h ↦ h.trans (le_max_left s 0)⟩

/-- **Robust Gaussian membership inference with many large coordinate errors**
(`sec:gauss-generalizations`): there exist universal constants $c, C > 0$ such that for
$\beta \in (0, 1/2)$, $\rho \ge C \max(1, \alpha)$, and
$d \ge C(n + \alpha^2 n^2 \log(1/\beta))$, the coordinatewise threshold test using `coordScore`
has false-positive rate at most $\beta$, `gaussianCoordGoodSet` has probability at least $c$ under
`gaussianCoordAccuracy`, and every realization in `gaussianCoordGoodSet` positively identifies at
least $\max(1, c / \alpha^2)$ dataset members. -/
theorem gaussian_membership_many_large_entries :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n d : ℕ), 0 < n → ∀ (α ρ : ℝ), 0 < α →
        C * max 1 α ≤ ρ →
        ∀ β : ℝ, 0 < β → β < 1 / 2 →
          C * (n + α ^ 2 * n ^ 2 * Real.log (1 / β)) ≤ d →
          (∀ μ a : EuclideanSpace ℝ (Fin d),
            (multivariateGaussian μ 1).real
                {z | memberTest (gaussThreshold α d β) (coordScore α μ a z) = 1} ≤ β) ∧
          ∀ (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
            [IsMarkovKernel A], gaussianCoordAccuracy n d α ρ A →
              c ≤ (gaussianJointMeasure n d ρ A).real (gaussianCoordGoodSet n d α ρ) ∧
              ∀ μ x a, ((μ, x), a) ∈ gaussianCoordGoodSet n d α ρ →
                max (1 : ℝ) (c / α ^ 2) ≤
                  ((Finset.univ.filter fun i : Fin n ↦
                    memberTest (gaussThreshold α d β) (coordScore α μ a (x i)) = 1).card : ℝ) := by
  let c : ℝ := 1 / 9216; let C : ℝ := 8192
  refine ⟨c, C, by norm_num, by norm_num, ?_⟩
  intro n d hn α ρ hα hρ_bd β hβ0 hβ_lt hd_bd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_gt : (1 / 2 : ℝ) < Real.log (1 / β) :=
    hlog2.trans_lt (Real.log_lt_log (by norm_num) ((lt_one_div (by norm_num) hβ0).mpr hβ_lt))
  have hlog_pos : 0 < Real.log (1 / β) := (by norm_num : (0 : ℝ) < 1 / 2).trans hlog_gt
  have hρ_4096 : 4096 * max 1 α ≤ ρ := by dsimp [C] at hρ_bd; linarith [le_max_left (1 : ℝ) α]
  have hd_4096 : 4096 * (n + α ^ 2 * n ^ 2) ≤ d := by
    dsimp [C] at hd_bd; nlinarith [mul_nonneg (sq_nonneg α) (sq_nonneg (n : ℝ))]
  have hd_pos : (0 : ℝ) < d := by nlinarith [sq_nonneg (α * n)]
  have hτ_pos : 0 < gaussThreshold α d β := by
    rw [gaussThreshold_def]; exact mul_pos hα (Real.sqrt_pos.mpr (by positivity))
  refine ⟨fun μ a ↦ ?_, fun A _ hAcc ↦ ?_⟩
  · let τ := gaussThreshold α d β
    rw [show {z : Vec d | memberTest τ (coordScore α μ a z) = 1} = {z | τ ≤ coordScore α μ a z}
      from by ext z; exact memberTest_eq_one_iff_le τ _]
    refine (gaussian_out_coordScore_tail_le μ a hα (gaussThreshold_nonneg hα.le d β)).trans_eq ?_
    have harg : -τ ^ 2 / (2 * α ^ 2 * d) = -Real.log (1 / β) := by
      dsimp only [τ]; rw [gaussThreshold_def, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hα.ne', hd_pos.ne']
    rw [harg, Real.exp_neg, one_div, Real.exp_log (inv_pos.mpr hβ0), inv_inv]
  · refine ⟨(by norm_num : c ≤ 1 / 4).trans
      (gaussianCoordGoodSet_prob_ge hn hα hρ_4096 hd_4096 A hAcc), fun μ x a hq ↦ ?_⟩
    obtain ⟨hmean, hle_pos, hM₂⟩ := gaussianCoordGoodSet_moments hn hα hρ_4096 hq
    let s : Fin n → ℝ := fun i ↦ max (coordScore α μ a (x i)) 0
    let m : ℝ := (1 / 16 : ℝ) * d / n; let M₂ : ℝ := 9 * α ^ 2 * d ^ 2 / n
    have hτ_le : gaussThreshold α d β ≤ m / 2 := by
      have hdim : 2048 * α ^ 2 * n ^ 2 * Real.log (1 / β) ≤ d := by
        dsimp [C] at hd_bd
        nlinarith [mul_nonneg (sq_nonneg α) (sq_nonneg (n : ℝ)), hn_pos.le, hlog_pos.le]
      refine (sq_le_sq₀ hτ_pos.le (by positivity)).mp ?_
      rw [gaussThreshold_def, mul_pow, Real.sq_sqrt (by positivity)]
      have hscale := mul_le_mul_of_nonneg_left hdim
        (by positivity : 0 ≤ (d : ℝ) / (1024 * (n : ℝ) ^ 2))
      have h1 : (d : ℝ) / (1024 * (n : ℝ) ^ 2) * (2048 * α ^ 2 * n ^ 2 * Real.log (1 / β)) =
          α ^ 2 * (2 * d * Real.log (1 / β)) := by field_simp [hn_pos.ne']; ring
      have h2 : (d : ℝ) / (1024 * (n : ℝ) ^ 2) * d = (m / 2) ^ 2 := by
        dsimp [m]; field_simp [hn_pos.ne']; ring
      linarith
    have hcard := card_ge_max_one_min_of_paleyZygmund hn s
      (m := m) (M₂ := M₂) (q := c / (α ^ 2 * n))
      (by positivity) hτ_le (hmean.trans hle_pos) hM₂ (by positivity) (by positivity)
      (by dsimp [c, m, M₂]; apply le_of_eq; field_simp [hα.ne', hn_pos.ne']; norm_num)
    have hqn : c / (α ^ 2 * n) * (n : ℝ) = c / α ^ 2 := by field_simp [hn_pos.ne']
    have h_cs_n : c / α ^ 2 ≤ (n : ℝ) := by
      have hsum_ge : (n : ℝ) * m ≤ ∑ i : Fin n, s i := by
        have := mul_le_mul_of_nonneg_left (hmean.trans hle_pos) hn_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
      have hsum_sq : ∑ i : Fin n, s i ^ 2 ≤ (n : ℝ) * M₂ := by
        have := mul_le_mul_of_nonneg_left hM₂ hn_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
      have hcs : ((n : ℝ) * m) ^ 2 ≤ (n : ℝ) * ((n : ℝ) * M₂) :=
        (pow_le_pow_left₀ (by positivity) hsum_ge 2).trans
          ((sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := s)).trans
            (by simpa using mul_le_mul_of_nonneg_left hsum_sq hn_pos.le))
      have h_exp : (1 / 256 : ℝ) * (d : ℝ) ^ 2 ≤ 9 * α ^ 2 * n * (d : ℝ) ^ 2 := by
        dsimp [m, M₂] at hcs
        have hL : ((n : ℝ) * ((1 / 16 : ℝ) * d / n)) ^ 2 = (1 / 256 : ℝ) * (d : ℝ) ^ 2 := by
          field_simp [hn_pos.ne']; norm_num
        have hR : (n : ℝ) * ((n : ℝ) * (9 * α ^ 2 * d ^ 2 / n)) = 9 * α ^ 2 * n * (d : ℝ) ^ 2 := by
          field_simp [hn_pos.ne']
        linarith
      have h_an := le_of_mul_le_mul_right h_exp (sq_pos_of_pos hd_pos)
      rw [div_le_iff₀ (sq_pos_of_pos hα)]; dsimp [c]; linarith
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ gaussThreshold α d β ≤ s i) =
        Finset.univ.filter fun i : Fin n ↦
          memberTest (gaussThreshold α d β) (coordScore α μ a (x i)) = 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
      exact (le_max_zero_iff_of_pos hτ_pos).trans (memberTest_eq_one_iff_le _ _).symm
    rwa [hqn, min_eq_left h_cs_n, hfilt] at hcard

/-! ### 4. Empirical-mean instantiation and joint non-vacuity -/

private lemma sampleMean_coord_sq_integral {n d : ℕ} (hn : 0 < n) (μ : Vec d) (j : Fin d) :
    ∫ x, ((sampleMean x) j - μ j) ^ 2 ∂gaussianSampleKernel n d μ = (n : ℝ)⁻¹ ∧
      Integrable (fun x ↦ ((sampleMean x) j - μ j) ^ 2) (gaussianSampleKernel n d μ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let ej : Vec d := EuclideanSpace.single j 1
  have hlaw : HasLaw (fun z : Vec d ↦ z j - μ j) (gaussianReal 0 1) (multivariateGaussian μ 1) := by
    have h := hasLaw_inner_sub_multivariateGaussian_smul_one μ ej zero_le_one
    have h_in : (fun z : Vec d ↦ ⟪ej, z - μ⟫_ℝ) = fun z ↦ z j - μ j := by
      ext z; simp [ej, PiLp.inner_apply]
    have h_v : Real.toNNReal (1 : ℝ) * ‖ej‖₊ ^ 2 = 1 := by simp [ej]
    rwa [one_smul, h_in, h_v] at h
  let g : Vec d → ℝ := fun z ↦ z j - μ j
  have hg_meas : Measurable g :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable).sub measurable_const
  have hg_mem : MemLp g 2 (multivariateGaussian μ 1) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp
      (hlaw.map_eq ▸ (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).memLp_two)
  have hg_mean : ∫ z, g z ∂multivariateGaussian μ 1 = 0 := by
    simpa [g] using hlaw.integral_comp aestronglyMeasurable_id
  have hg_var : Var[g; multivariateGaussian μ 1] = 1 := by
    rw [variance_eq_integral hg_meas.aemeasurable, hg_mean]; simp_rw [sub_zero]
    have := hlaw.integral_comp (f := fun t : ℝ ↦ t ^ 2) (continuous_pow 2).aestronglyMeasurable
    simpa [g, TauCeti.Probability.integral_sq_gaussianReal] using this
  let νx := Measure.pi fun _ : Fin n ↦ multivariateGaussian μ 1
  let S : (Fin n → Vec d) → ℝ := ∑ i : Fin n, fun x ↦ g (x i)
  have hgi_int : ∀ i : Fin n, Integrable (fun x : Fin n → Vec d ↦ g (x i)) νx := fun i ↦
    (hg_mem.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ multivariateGaussian μ 1) i)).integrable one_le_two
  have hS_mem : MemLp S 2 νx :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hg_mem.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ multivariateGaussian μ 1) i)).ae_eq
      (ae_of_all _ fun x ↦ by simp [S])
  have hS_mean : ∫ x, S x ∂νx = 0 := by
    simp_rw [S, Finset.sum_apply]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hgi_int i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← integral_map (measurable_pi_apply i).aemeasurable hg_meas.aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ multivariateGaussian μ 1) i).map_eq]
    exact hg_mean
  have hS_sq : ∫ x, (S x) ^ 2 ∂νx = n := by
    have hv := variance_sum_pi (μ := fun _ : Fin n ↦ multivariateGaussian μ 1) (fun _ ↦ hg_mem)
    rw [show (∑ i : Fin n, fun x : Fin n → Vec d ↦ g (x i)) = S from rfl,
      variance_eq_integral hS_mem.aemeasurable, hS_mean] at hv
    simpa [sub_zero, hg_var] using hv
  have h_eq : (fun x : Fin n → Vec d ↦ ((sampleMean x) j - μ j) ^ 2) =
      fun x ↦ (n : ℝ)⁻¹ ^ 2 * (S x) ^ 2 := by
    ext x; simp only [sampleMean_apply, S, g, Finset.sum_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  rw [gaussianSampleKernel_apply, h_eq]
  refine ⟨?_, hS_mem.integrable_sq.const_mul _⟩
  rw [integral_const_mul, hS_sq]; field_simp [hn_pos.ne']

/-- The deterministic empirical-mean estimator $x \mapsto \bar{x}$ achieves
`gaussianCoordAccuracy n d α ρ` whenever $0 < n$, $0 < d$, $0 < \alpha$, and
$6 \le \alpha^2 n$. -/
theorem gaussianCoordAccuracy_sampleMean {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {α : ℝ}
    (hα : 0 < α) (hαn : 6 ≤ α ^ 2 * n) (ρ : ℝ) :
    gaussianCoordAccuracy n d α ρ
      (Kernel.deterministic sampleMean (measurable_sampleMean n d)) := by
  let A := Kernel.deterministic (sampleMean (n := n) (d := d)) (measurable_sampleMean n d)
  let P := gaussianJointMeasure n d ρ A
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let B : ℝ := α ^ 2 * d / 2
  have hB_pos : 0 < B := by positivity
  let E : Set (JointTuple n d) := {p | (d : ℝ) / 2 ≤ (accurateCoordCount α p.1.1 p.2 : ℝ)}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      (measurable_accurateCoordCount_cast_comp α measurable_fst.fst measurable_snd)
  have h_pt_bad : ∀ μ a : Vec d, (accurateCoordCount α μ a : ℝ) < (d : ℝ) / 2 →
      B < ∑ j : Fin d, (a j - μ j) ^ 2 := fun μ a hlt ↦ by
    have h_part : (accurateCoordCount α μ a : ℝ) +
        ∑ j : Fin d, {t : ℝ | α < |t|}.indicator (fun _ ↦ (1 : ℝ)) (a j - μ j) = (d : ℝ) := by
      rw [accurateCoordCount_cast_eq_sum_indicator, ← Finset.sum_add_distrib]
      calc _ = ∑ _ : Fin d, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
            by_cases hj : |a j - μ j| ≤ α
            · simp [hj, not_lt.mpr hj]
            · simp [hj, not_le.mp hj]
        _ = (d : ℝ) := by simp
    have h_sum : (d : ℝ) / 2 < (∑ j : Fin d, (a j - μ j) ^ 2) / α ^ 2 := by
      calc (d : ℝ) / 2 < ∑ j : Fin d,
            {t : ℝ | α < |t|}.indicator (fun _ ↦ (1 : ℝ)) (a j - μ j) := by linarith
        _ ≤ ∑ j : Fin d, (a j - μ j) ^ 2 / α ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            by_cases hj : a j - μ j ∈ {t : ℝ | α < |t|}
            · rw [Set.indicator_of_mem hj, le_div_iff₀ (sq_pos_of_pos hα), one_mul,
                ← sq_abs (a j - μ j)]
              exact pow_le_pow_left₀ hα.le (Set.mem_ofPred.mp hj).le 2
            · rw [Set.indicator_of_notMem hj]; positivity
        _ = (∑ j : Fin d, (a j - μ j) ^ 2) / α ^ 2 := (Finset.sum_div _ _ _).symm
    rw [lt_div_iff₀ (sq_pos_of_pos hα)] at h_sum; dsimp [B]; linarith
  have h_compl_le : P.real Eᶜ ≤ 1 / 3 := by
    have hEc_int : Integrable (Eᶜ.indicator fun _ ↦ (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hE_meas.compl
    have h_eq : P.real Eᶜ = ∫ μ, ∫ x, ∫ a, Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ((μ, x), a)
        ∂(A x) ∂gaussianSampleKernel n d μ ∂gaussianPriorMeasure d ρ := by
      calc P.real Eᶜ = ∫ p, Eᶜ.indicator (fun _ ↦ (1 : ℝ)) p ∂P :=
            by rw [integral_indicator hE_meas.compl, setIntegral_const, smul_eq_mul, mul_one]
        _ = _ := by
            dsimp only [P]; rw [gaussianJointMeasure_def]
            exact integral_markovJoint (gaussianPriorMeasure d ρ) (gaussianSampleKernel n d) A
              hEc_int
    rw [h_eq]
    have h_μ : ∀ μ : Vec d,
        ∫ x, ∫ a, Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ((μ, x), a) ∂(A x) ∂gaussianSampleKernel n d μ ≤
          1 / 3 := fun μ ↦ by
      simp_rw [show ∀ x : Fin n → Vec d,
          ∫ a, Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ((μ, x), a) ∂(A x) =
            Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ((μ, x), sampleMean x) from fun x ↦ by
              dsimp only [A]; rw [Kernel.deterministic_apply, integral_dirac]]
      have h_int_sum : Integrable
          (fun x : Fin n → Vec d ↦ ∑ j : Fin d, ((sampleMean x) j - μ j) ^ 2)
          (gaussianSampleKernel n d μ) :=
        integrable_finsetSum Finset.univ fun j _ ↦ (sampleMean_coord_sq_integral hn μ j).2
      have h_val_sum : ∫ x, (∑ j : Fin d, ((sampleMean x) j - μ j) ^ 2)
          ∂gaussianSampleKernel n d μ = (d : ℝ) / n := by
        rw [integral_finsetSum Finset.univ fun j _ ↦ (sampleMean_coord_sq_integral hn μ j).2]
        simp_rw [(sampleMean_coord_sq_integral hn μ _).1]
        simp [div_eq_mul_inv]
      let Ex : Set (Fin n → Vec d) := {x | ((μ, x), sampleMean x) ∈ Eᶜ}
      have hEx_meas : MeasurableSet Ex := hE_meas.compl.preimage
        ((measurable_const.prodMk measurable_id).prodMk (measurable_sampleMean n d))
      have hEx_int : Integrable (fun x ↦ Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ((μ, x), sampleMean x))
          (gaussianSampleKernel n d μ) :=
        ((integrable_const (1 : ℝ)).indicator hEx_meas).congr
          (ae_of_all _ fun x ↦ by simp [Ex, Set.indicator_apply])
      have h_markov : B * ∫ x, Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ((μ, x), sampleMean x)
          ∂gaussianSampleKernel n d μ ≤ (d : ℝ) / n := by
        rw [← integral_const_mul, ← h_val_sum]
        refine integral_mono (hEx_int.const_mul B) h_int_sum fun x ↦ ?_
        by_cases hx : ((μ, x), sampleMean x) ∈ Eᶜ
        · rw [Set.indicator_of_mem hx, mul_one]
          exact (h_pt_bad μ (sampleMean x) (by simpa [E] using hx)).le
        · rw [Set.indicator_of_notMem hx, mul_zero]
          exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h_bd : (d : ℝ) / n ≤ B * (1 / 3 : ℝ) := by
        dsimp [B]; rw [div_le_iff₀ hn_pos]
        linarith [mul_le_mul_of_nonneg_right hαn hd_pos.le]
      exact le_of_mul_le_mul_left (h_markov.trans h_bd) hB_pos
    exact (integral_mono_of_nonneg
      (ae_of_all _ fun μ ↦ integral_nonneg fun x ↦ integral_nonneg fun a ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (integrable_const (1 / 3 : ℝ)) (ae_of_all _ h_μ)).trans_eq (by simp)
  rw [gaussianCoordAccuracy_def]
  have hprob : P.real E = 1 - P.real Eᶜ := by rw [probReal_compl_eq_one_sub hE_meas]; ring
  linarith

/-- Joint non-vacuity of the coordinatewise Gaussian hypotheses: for every $\varepsilon^* > 0$,
$\beta \in (0, 1/2)$, and $C_1, C_2 > 0$, there exist $n, d > 0$, $\alpha, \rho > 0$, and a Markov
estimator simultaneously satisfying the regime bounds of
`gaussian_dp_lower_bound_many_large_entries` and `gaussian_membership_many_large_entries` together
with `gaussianCoordAccuracy`. -/
theorem gaussian_coord_theorems_nonvacuous (εStar : ℝ) (hε : 0 < εStar)
    {β : ℝ} (hβ0 : 0 < β) (hβ_lt : β < 1 / 2)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ (n d : ℕ) (α ρ : ℝ)
      (A : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))),
      ∃ (_ : IsMarkovKernel A),
        0 < n ∧ 0 < d ∧ 0 < α ∧ 0 < ρ ∧ 0 < εStar ∧ 0 < β ∧ β < 1 / 2 ∧
        0 < C₁ ∧ 0 < C₂ ∧
        C₁ * max 1 α ≤ ρ ∧ C₁ * (n + α ^ 2 * n ^ 2) ≤ d ∧
        C₂ * max 1 α ≤ ρ ∧ C₂ * (n + α ^ 2 * n ^ 2 * Real.log (1 / β)) ≤ d ∧
        gaussianCoordAccuracy n d α ρ A := by
  let n : ℕ := 6
  let α : ℝ := 1
  let ρ : ℝ := max C₁ C₂
  let B : ℝ := max (C₁ * (n + α ^ 2 * n ^ 2)) (C₂ * (n + α ^ 2 * n ^ 2 * Real.log (1 / β)))
  let d : ℕ := Nat.ceil B + 1
  have hd : 0 < d := Nat.succ_pos _
  refine ⟨n, d, α, ρ, Kernel.deterministic sampleMean (measurable_sampleMean n d),
    inferInstance, by decide, hd, zero_lt_one, lt_max_of_lt_left hC₁, hε, hβ0, hβ_lt,
    hC₁, hC₂, ?_, ?_, ?_, ?_, ?_⟩
  · simp [α, ρ]
  · exact (le_max_left _ _).trans ((Nat.le_ceil B).trans (by exact_mod_cast Nat.le_succ _))
  · simp [α, ρ]
  · exact (le_max_right _ _).trans ((Nat.le_ceil B).trans (by exact_mod_cast Nat.le_succ _))
  · exact gaussianCoordAccuracy_sampleMean (by decide) hd zero_lt_one (by norm_num [α, n]) ρ

end MainCoordinateTheorems

end Papers.arxiv_2610_36458
