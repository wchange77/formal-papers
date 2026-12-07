module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Chung-Yiu Yau, Hoi-To Wai,
   "Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents",
   arXiv:2209.03811 (v1), https://arxiv.org/abs/2209.03811. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03811.Examples

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution

/-!
# Counterexamples for Core, Scalar, and Joint-Deployment Discrepancies (`arXiv:2209.03811v1`)

Formal counterexamples on genuine canonical carriers refuting literal source statements of
compiled discrepancies in Eq. (14) (`main.tex:454`) / `Lemma 3` (`paperC1`), `Lemma 6`
(`main.tex:1172`), Appendix G (`main.tex:1561`), and the Section 4 fixed-point claim
(`main.tex:632`, `main.tex:655`) of Qiang Li, Chung-Yiu Yau, and Hoi-To Wai, *Multi-agent
Performative Prediction with Greedy Deployment and Consensus Seeking Agents* (`arXiv:2209.03811v1`,
2022-09-08). See also `ErrataConvergence.lean` and `ErrataTimeVarying.lean` for Theorem 1
ratio-condition and Appendix F counterexamples.

## Main declarations

* `Papers.arxiv_2209_03811.erratum_lemDescent_paperC1`: refutes `Lemma 3` (`main.tex:528`,
  Eq. (22) at `main.tex:531`) under the literal Eq. (14) constant `paperC1 = repairedC1 / n`
  at `n = 2`, using a globally `1`-strongly convex, `20`-smooth `C¹` objective and Dirac
  performative distributions.
* `Papers.arxiv_2209_03811.erratum_lemAux_p2_gt_one`,
  `Papers.arxiv_2209_03811.erratum_lemAux_p3_le_one`: refute `Lemma 6` (`main.tex:1172-1192`)
  for `p = 2` (`γ₁ > 1`) and `p = 3` (even with `γ₁ ≤ 1`, when `1 / a < γ₁ < 2 / a`).
* `Papers.arxiv_2209_03811.erratum_appendixG_cauchySchwarz`: refutes the unrooted Cauchy--Schwarz
  inequality in Appendix G (`main.tex:1561`).
* `Papers.arxiv_2209_03811.erratum_gaussian_fixedPt_gt_one`: refutes the claim in Section 4
  (`main.tex:632`, `main.tex:655`) that the Gaussian Multi-PS fixed point fails to exist for
  `ε_avg > 1`.

## Source correspondence

* Eq. (14) (`main.tex:454`), `Lemma 3` (`main.tex:531`, Appendix B `main.tex:965-983`), `Lemma 6`
  (`main.tex:1173-1192`), Section 4 (`main.tex:632`, `main.tex:655`), and Appendix G
  (`main.tex:1561`).
-/

public section

open Filter Finset Function Matrix MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MeasureTheory NNReal
  ProbabilityTheory Topology

namespace Papers.arxiv_2209_03811

/-! ### 1. Erratum 1: Extra `1 / n` Factor in `paperC1` (Eq. (14), `Lemma 3`) -/

section ErratumDescentC1

private noncomputable def clampedScale (z : ℝ) : ℝ :=
  if z ≤ -20 then -1 else if z ≤ 20 then z / 20 else 1

private noncomputable def clampedId (t : ℝ) : ℝ :=
  if t ≤ -20 then -20 else if t ≤ 20 then t else 20

private noncomputable def clampedQuad (t : ℝ) : ℝ :=
  if t ≤ -20 then -20 * t - 200 else if t ≤ 20 then t ^ 2 / 2 else 20 * t - 200

private lemma clampedScale_neg (z : ℝ) : clampedScale (-z) = -clampedScale z := by
  dsimp [clampedScale]
  split_ifs <;> linarith

private lemma abs_clampedScale_le_one (z : ℝ) : |clampedScale z| ≤ 1 := by
  rw [abs_le]
  dsimp [clampedScale]
  split_ifs <;> constructor <;> linarith

private lemma abs_clampedScale_sub_le (z z' : ℝ) :
    |clampedScale z - clampedScale z'| ≤ (1 / 20 : ℝ) * |z - z'| := by
  rw [abs_le]
  dsimp [clampedScale]
  rcases le_total z z' with hzz' | hzz'
  · rw [abs_of_nonpos (sub_nonpos.mpr hzz')]
    split_ifs <;> constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hzz')]
    split_ifs <;> constructor <;> linarith

private lemma abs_clampedId_le (t : ℝ) : |clampedId t| ≤ 20 := by
  rw [abs_le]
  dsimp [clampedId]
  split_ifs <;> constructor <;> linarith

private lemma abs_clampedId_sub_le (t t' : ℝ) : |clampedId t - clampedId t'| ≤ |t - t'| := by
  rw [abs_le]
  dsimp [clampedId]
  rcases le_total t t' with htt' | htt'
  · rw [abs_of_nonpos (sub_nonpos.mpr htt')]
    split_ifs <;> constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr htt')]
    split_ifs <;> constructor <;> linarith

private lemma clampedQuad_sub_linear_bounds (s t : ℝ) :
    0 ≤ clampedQuad s - clampedQuad t - clampedId t * (s - t) ∧
      clampedQuad s - clampedQuad t - clampedId t * (s - t) ≤ (s - t) ^ 2 := by
  dsimp [clampedQuad, clampedId]
  split_ifs <;> constructor <;>
    nlinarith [sq_nonneg (s - t), sq_nonneg (s + 20), sq_nonneg (s - 20),
      sq_nonneg (t + 20), sq_nonneg (t - 20), sq_nonneg (s - t + 20), sq_nonneg (s - t - 20)]

private lemma hasDerivAt_clampedQuad (t : ℝ) : HasDerivAt clampedQuad (clampedId t) t := by
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero_norm' (a := fun s : ℝ ↦ ‖s - t‖) ?_ ?_
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), smul_eq_mul]
    have hb := clampedQuad_sub_linear_bounds s t
    have hnorm : |clampedQuad s - clampedQuad t - (s - t) * clampedId t| ≤ (s - t) ^ 2 := by
      have hcomm : (s - t) * clampedId t = clampedId t * (s - t) := mul_comm _ _
      rw [hcomm, abs_of_nonneg (by linarith only [hb.1])]
      linarith only [hb.2]
    rcases eq_or_ne s t with rfl | hne
    · simp
    · have hpos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
      rw [Real.norm_eq_abs]
      calc |s - t|⁻¹ * |clampedQuad s - clampedQuad t - (s - t) * clampedId t|
          ≤ |s - t|⁻¹ * (s - t) ^ 2 :=
            mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (abs_nonneg _))
        _ = |s - t| := by
            rw [← sq_abs (s - t), sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  · have hcont : ContinuousAt (fun s : ℝ ↦ ‖s - t‖) t :=
      (continuous_id.sub continuous_const).norm.continuousAt
    simpa [sub_self, norm_zero] using hcont.tendsto

private noncomputable def errDescentLoss (θ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖θ‖ ^ 2 + 19 * clampedScale z * clampedQuad (θ 0)

private noncomputable def errDescentGrad (θ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  (θ 0 + 19 * clampedScale z * clampedId (θ 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private noncomputable def errDescentDist (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 1)) :
    Measure ℝ :=
  let loc : ℝ := 100 + (1 / 2500 : ℝ) * θ 0
  Measure.dirac (if i = 0 then loc else -loc)

private lemma strongConvexOn_half_normSq :
    StrongConvexOn Set.univ (1 : ℝ) (fun θ : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hzero : (fun θ : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * ‖θ‖ ^ 2 - (1 / 2 : ℝ) * ‖θ‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    ext θ
    ring
  rw [hzero]
  exact convexOn_const 0 convex_univ

/-- **Erratum 1 (Eq. (14) at `main.tex:454`, `Lemma 3` at `main.tex:531`, Appendix B `965-983`)**:
with `paperC1 = repairedC1 / n` as stated in Eq. (14), `Lemma 3` fails at `n = 2` on a
globally `1`-strongly convex, `20`-smooth `C¹` objective with `ε_0 = ε_1 = 1 / 2500`, `δ = 100`,
`σ = 0`, deterministic `P = Measure.dirac ()`, `θps = 0`, and `γ = 10⁻⁶ ≤ μ̃ / c₂`. -/
theorem erratum_lemDescent_paperC1 :
    ∃ (mΩ : MeasurableSpace Unit) (P : Measure Unit) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (W : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (γ : ℕ → ℝ)
      (D : Fin 2 → EuclideanSpace ℝ (Fin 1) → Measure ℝ)
      (ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (θ : ℕ → Fin 2 → Unit → EuclideanSpace ℝ (Fin 1))
      (Zrv : ℕ → Fin 2 → Unit → ℝ)
      (μ L σ δ : ℝ) (ε : Fin 2 → ℝ) (θps : EuclideanSpace ℝ (Fin 1)),
      HasExpectedGradient D ℓ g ∧
        IsExpectedStronglyConvex D ℓ μ ∧
        IsJointlySmoothLoss L ℓ g ∧
        IsAgentSensitive D ε ∧
        HasLinearGrowthSecondMoment D g θps σ ∧
        IsDsgdGdTrajectory P ℱ W γ D g θ Zrv ∧
        avgExpectedGrad D g θps θps = 0 ∧
        0 < δ ∧
        avgSensitivity ε ≤ μ / ((1 + δ) * L) ∧
        W 0 ∈ doublyStochastic ℝ (Fin 2) ∧
        0 ≤ γ 1 ∧
        γ 1 ≤ effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ 2 (maxSensitivity ε) ∧
        ¬ (∫ ω, ‖avgIterate (fun i ↦ θ 1 i ω) - θps‖ ^ 2 ∂P ≤
            (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ 1) *
                ∫ ω, ‖avgIterate (fun i ↦ θ 0 i ω) - θps‖ ^ 2 ∂P +
              (paperC1 L δ (avgSensitivity ε) (maxSensitivity ε) 2 * γ 1 +
                lyapC2 L σ 2 (maxSensitivity ε) * γ 1 ^ 2) *
                ((2 : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P) +
              (2 * σ ^ 2 / (2 : ℝ)) * γ 1 ^ 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let P : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    { seq := fun _ ↦ ⊤
      mono' := fun _ _ _ ↦ le_rfl
      le' := fun _ ↦ le_top }
  let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let γ : ℕ → ℝ := fun _ ↦ (1 : ℝ) / 10 ^ 6
  let ε : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2500
  let loc : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i θ ↦
    if i = 0 then 100 + (1 / 2500 : ℝ) * θ 0 else -(100 + (1 / 2500 : ℝ) * θ 0)
  have hD_eq : ∀ i θ, errDescentDist i θ = Measure.dirac (loc i θ) := fun i θ ↦ by
    fin_cases i <;> rfl
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hfderiv_ell : ∀ (x : EuclideanSpace ℝ (Fin 1)) (z : ℝ),
      HasFDerivAt (fun y ↦ errDescentLoss y z) (innerSL ℝ (errDescentGrad x z)) x := by
    intro x z
    have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        ((1 / 2 : ℝ) • (2 • innerSL ℝ x)) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (1 / 2 : ℝ)
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (innerSL ℝ e₀) x := by
      have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) = fun y ↦ ⟪e₀, y⟫_ℝ := by
        ext y
        simp [e₀, PiLp.inner_apply, PiLp.single_apply]
      rw [heq]
      exact (innerSL ℝ e₀).hasFDerivAt
    have hpsi : HasFDerivAt (fun y ↦ clampedQuad (y 0))
        (clampedId (x 0) • innerSL ℝ e₀) x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := clampedQuad) x (hasDerivAt_clampedQuad (x 0)) hcoord
    have hcomb := hnorm.add (hpsi.const_smul (19 * clampedScale z))
    have heq_f : (fun y ↦ errDescentLoss y z) =
        fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + (19 * clampedScale z) * clampedQuad (y 0) :=
      funext fun y ↦ by dsimp [errDescentLoss]
    rw [heq_f]
    refine hcomb.congr_fderiv ?_
    ext v
    simp only [errDescentGrad, add_apply, smul_apply, nsmul_eq_mul, smul_eq_mul,
      innerSL_apply_apply, e₀, PiLp.inner_apply, Fin.sum_univ_one, Fin.isValue,
      RCLike.inner_apply, conj_trivial, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, mul_one]
    ring
  have hgrad : HasExpectedGradient errDescentDist errDescentLoss errDescentGrad := by
    refine ⟨fun i θbar ↦ by rw [hD_eq]; infer_instance, fun i θ θbar ↦ ?_, fun i θ θbar ↦ ?_,
        fun i θ θbar ↦ ?_⟩
    · rw [hD_eq]
      exact integrable_dirac eNorm_lt_top
    · rw [hD_eq]
      exact integrable_dirac eNorm_lt_top
    · have heq : (fun x ↦ agentExpectedLoss errDescentDist errDescentLoss i x θbar) =
          fun x ↦ errDescentLoss x (loc i θbar) := by
        ext x
        rw [agentExpectedLoss_def, hD_eq, integral_dirac]
      have hexp : expectedGrad errDescentDist errDescentGrad i θ θbar =
          errDescentGrad θ (loc i θbar) := by
        rw [expectedGrad_def, hD_eq, integral_dirac]
      rw [heq, hexp]
      exact hfderiv_ell θ (loc i θbar)
  have havg_eq : ∀ θ θbar : EuclideanSpace ℝ (Fin 1),
      avgExpectedLoss errDescentDist errDescentLoss θ θbar = (1 / 2 : ℝ) * ‖θ‖ ^ 2 := by
    intro θ θbar
    rw [avgExpectedLoss_def, Fin.sum_univ_two, agentExpectedLoss_def, agentExpectedLoss_def,
      hD_eq, hD_eq, integral_dirac, integral_dirac]
    dsimp [errDescentLoss, loc]
    rw [clampedScale_neg]
    ring
  have hsc : IsExpectedStronglyConvex errDescentDist errDescentLoss 1 := by
    refine ⟨zero_lt_one, fun θbar ↦ ?_⟩
    have heq : (fun θ ↦ avgExpectedLoss errDescentDist errDescentLoss θ θbar) =
        fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2 := funext fun θ ↦ havg_eq θ θbar
    rw [heq]
    exact strongConvexOn_half_normSq
  have hsmooth : IsJointlySmoothLoss 20 errDescentLoss errDescentGrad := by
    refine ⟨by norm_num, hfderiv_ell, fun θ θ' z z' ↦ ?_⟩
    dsimp [errDescentGrad]
    rw [← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    have hsplit : (θ 0 + 19 * clampedScale z * clampedId (θ 0)) -
          (θ' 0 + 19 * clampedScale z' * clampedId (θ' 0)) =
        (θ 0 - θ' 0) + 19 * clampedScale z * (clampedId (θ 0) - clampedId (θ' 0)) +
          19 * clampedId (θ' 0) * (clampedScale z - clampedScale z') := by
      ring
    have h1 : |θ 0 - θ' 0| ≤ ‖θ - θ'‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (θ - θ') 0
    have h2 : |19 * clampedScale z * (clampedId (θ 0) - clampedId (θ' 0))| ≤
        19 * ‖θ - θ'‖ := by
      rw [abs_mul, abs_mul, show |(19 : ℝ)| = 19 by norm_num]
      have hsc_le := mul_le_mul (abs_clampedScale_le_one z)
        ((abs_clampedId_sub_le (θ 0) (θ' 0)).trans h1) (abs_nonneg _) zero_le_one
      linarith only [hsc_le]
    have h3 : |19 * clampedId (θ' 0) * (clampedScale z - clampedScale z')| ≤
        19 * dist z z' := by
      rw [abs_mul, abs_mul, show |(19 : ℝ)| = 19 by norm_num, Real.dist_eq]
      have hmul := mul_le_mul (abs_clampedId_le (θ' 0)) (abs_clampedScale_sub_le z z')
        (abs_nonneg _) (by norm_num)
      linarith only [hmul]
    rw [hsplit]
    have htri := abs_add_le
      ((θ 0 - θ' 0) + 19 * clampedScale z * (clampedId (θ 0) - clampedId (θ' 0)))
      (19 * clampedId (θ' 0) * (clampedScale z - clampedScale z'))
    have htri2 := abs_add_le (θ 0 - θ' 0)
      (19 * clampedScale z * (clampedId (θ 0) - clampedId (θ' 0)))
    linarith only [htri, htri2, h1, h2, h3, dist_nonneg (x := z) (y := z')]
  have hsens : IsAgentSensitive errDescentDist ε := by
    intro i
    refine ⟨by norm_num [ε], by norm_num [ε], fun θ θ' ↦ ?_⟩
    rw [hD_eq, hD_eq]
    let a : ℝ := loc i θ' - loc i θ
    have hmap : Measure.dirac (loc i θ') = (Measure.dirac (loc i θ)).map (· + a) := by
      rw [Measure.map_dirac' (by fun_prop : Measurable (· + a))]
      simp [a]
    rw [hmap, TauCeti.wassersteinEDist_map_add_right_eq_enorm measurable_edist le_rfl,
      Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hloc0 : ∀ x, loc 0 x = 100 + (1 / 2500 : ℝ) * x 0 := fun _ ↦ rfl
    have hloc1 : ∀ x, loc 1 x = -(100 + (1 / 2500 : ℝ) * x 0) := fun _ ↦ rfl
    have hloc_diff : |loc i θ' - loc i θ| = (1 / 2500 : ℝ) * |θ' 0 - θ 0| := by
      have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl
      · rw [hloc0, hloc0, show (100 + 1 / 2500 * θ' 0) - (100 + 1 / 2500 * θ 0) =
            (1 / 2500 : ℝ) * (θ' 0 - θ 0) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2500)]
      · rw [hloc1, hloc1, show -(100 + 1 / 2500 * θ' 0) - -(100 + 1 / 2500 * θ 0) =
            -(1 / 2500 : ℝ) * (θ' 0 - θ 0) by ring, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2500)]
    have hproj : |θ' 0 - θ 0| ≤ dist θ θ' := by
      rw [dist_eq_norm, norm_sub_rev]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (θ' - θ) 0
    dsimp [a]
    rw [hloc_diff]
    exact mul_le_mul_of_nonneg_left hproj (by norm_num)
  have hmom : HasLinearGrowthSecondMoment errDescentDist errDescentGrad 0 0 := by
    refine ⟨le_rfl, fun i θ ↦ ?_⟩
    rw [hD_eq]
    refine ⟨integrable_dirac eNorm_lt_top, ?_⟩
    rw [integral_dirac, expectedGrad_def, hD_eq, integral_dirac, sub_self, norm_zero]
    norm_num
  let θ₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![(-9 : ℝ) • e₀, (-11 : ℝ) • e₀]
  let θ : ℕ → Fin 2 → Unit → EuclideanSpace ℝ (Fin 1) :=
    Nat.rec (fun i _ ↦ θ₀ i) fun t prev i _ ↦
      ∑ j : Fin 2, W t i j • prev j () -
        γ (t + 1) • errDescentGrad (prev i ()) (loc i (prev i ()))
  let Zrv : ℕ → Fin 2 → Unit → ℝ :=
    fun t i _ ↦ match t with
      | 0 => 0
      | s + 1 => loc i (θ s i ())
  have htraj : IsDsgdGdTrajectory P ℱ W γ errDescentDist errDescentGrad θ Zrv := by
    refine ⟨fun t i ↦ ?_, fun t i ↦ ?_, fun t i ↦ measurable_const,
      fun t i ↦ Filter.Eventually.of_forall fun u ↦ ?_, fun t ↦ ?_, fun t i u ↦ ?_⟩
    · have hc : θ t i = fun _ ↦ θ t i () := by ext ⟨⟩; rfl
      rw [hc]
      exact stronglyMeasurable_const
    · have hc : θ t i = fun _ ↦ θ t i () := by ext ⟨⟩; rfl
      rw [hc]
      exact memLp_const _
    · rcases u with ⟨⟩
      have hsing : ∀ (ν : Measure Unit), IsProbabilityMeasure ν → ν = Measure.dirac () := by
        intro ν hν
        ext s _
        rcases Set.eq_empty_or_nonempty s with rfl | ⟨_, hu⟩
        · simp
        · have htu : s = Set.univ := by ext x; simp [hu]
          rw [htu, measure_univ, measure_univ]
      have hk : condExpKernel P (ℱ t) () = Measure.dirac () := hsing _ inferInstance
      have hconst : Zrv (t + 1) i = fun _ ↦ Zrv (t + 1) i () := by ext ⟨⟩; rfl
      rw [hk, hconst, Measure.map_dirac' measurable_const, hD_eq]
    · rw [iCondIndepFun, Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      refine Filter.Eventually.of_forall fun u ↦ ?_
      rcases u with ⟨⟩
      classical
      have hprob_k : IsProbabilityMeasure (condExpKernel P (ℱ t) ()) := inferInstance
      have hdirac : ∀ (E : Set Unit),
          condExpKernel P (ℱ t) () E = 1 ∨ condExpKernel P (ℱ t) () E = 0 := by
        intro E
        rcases Set.eq_empty_or_nonempty E with rfl | ⟨_, hu⟩
        · exact Or.inr measure_empty
        · have hE : E = Set.univ := by ext x; simp [hu]
          rw [hE, measure_univ]
          exact Or.inl rfl
      have h_mem : ∀ i, condExpKernel P (ℱ t) () (Zrv (t + 1) i ⁻¹' sets i) =
          if Zrv (t + 1) i () ∈ sets i then 1 else 0 := fun i ↦ by
        rcases hdirac (Zrv (t + 1) i ⁻¹' sets i) with h1 | h0
        · have hne : (Zrv (t + 1) i ⁻¹' sets i).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at h1
            norm_num at h1
          obtain ⟨u', hmem⟩ := hne
          rcases u' with ⟨⟩
          have hmem' : Zrv (t + 1) i () ∈ sets i := hmem
          rw [h1, ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem')]
        · have hnmem : ¬ (Zrv (t + 1) i () ∈ sets i) := by
            intro hm
            have hU : Zrv (t + 1) i ⁻¹' sets i = Set.univ := by ext x; simp [hm]
            rw [hU, measure_univ] at h0
            norm_num at h0
          rw [h0, ite_eq_right_iff.mpr fun h ↦ False.elim (hnmem h)]
      have h_inter : condExpKernel P (ℱ t) () (⋂ i ∈ S, Zrv (t + 1) i ⁻¹' sets i) =
          if ∀ i ∈ S, Zrv (t + 1) i () ∈ sets i then 1 else 0 := by
        by_cases hall : ∀ i ∈ S, Zrv (t + 1) i () ∈ sets i
        · have hU : (⋂ i ∈ S, Zrv (t + 1) i ⁻¹' sets i) = Set.univ := by
            ext x
            rcases x with ⟨⟩
            simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
            exact hall
          rw [hU, measure_univ, ite_eq_left_iff.mpr fun h ↦ False.elim (h hall)]
        · have hE : (⋂ i ∈ S, Zrv (t + 1) i ⁻¹' sets i) = ∅ := by
            ext x
            rcases x with ⟨⟩
            simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            exact hall
          rw [hE, measure_empty, ite_eq_right_iff.mpr fun h ↦ False.elim (hall h)]
      rw [h_inter]
      simp_rw [h_mem]
      by_cases hall : ∀ i ∈ S, Zrv (t + 1) i () ∈ sets i
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hall),
          Finset.prod_eq_one fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (hall i hi))]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hall h)]
        push Not at hall
        obtain ⟨i₀, hi₀, hn0⟩ := hall
        exact (Finset.prod_eq_zero hi₀ (ite_eq_right_iff.mpr fun h ↦ False.elim (hn0 h))).symm
    · rcases u with ⟨⟩
      rfl
  have hθps : avgExpectedGrad errDescentDist errDescentGrad 0 0 = 0 := by
    rw [avgExpectedGrad_def, Fin.sum_univ_two, expectedGrad_def, expectedGrad_def, hD_eq, hD_eq,
      integral_dirac, integral_dirac]
    simp only [errDescentGrad, clampedId]
    norm_num
  have havg_ε : avgSensitivity ε = 1 / 2500 := by
    rw [avgSensitivity_def, Fin.sum_univ_two]
    norm_num [ε]
  have hmax_ε : maxSensitivity ε = 1 / 2500 := by
    rw [maxSensitivity_def]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by norm_num [ε]) ?_
    exact Finset.le_sup' ε (Finset.mem_univ (0 : Fin 2))
  have hμt : effStrongConvexity 1 20 100 (avgSensitivity ε) = 24 / 125 := by
    rw [effStrongConvexity_def, havg_ε]
    norm_num
  have hpc1 : paperC1 20 100 (avgSensitivity ε) (maxSensitivity ε) 2 =
      125 * (2501 / 2500 : ℝ) ^ 2 := by
    rw [paperC1_def, havg_ε, hmax_ε]
    norm_num
  have hc2 : lyapC2 20 0 2 (maxSensitivity ε) = 1600 * (2501 / 2500 : ℝ) ^ 2 := by
    rw [lyapC2_def, hmax_ε]
    norm_num
  have hW0 : W 0 ∈ doublyStochastic ℝ (Fin 2) := OneMemClass.one_mem _
  have hθ0_0 : θ 0 0 () = (-9 : ℝ) • e₀ := rfl
  have hθ0_1 : θ 0 1 () = (-11 : ℝ) • e₀ := rfl
  have havg0 : avgIterate (fun i ↦ θ 0 i ()) = (-10 : ℝ) • e₀ := by
    rw [avgIterate_def, Fin.sum_univ_two, hθ0_0, hθ0_1]
    ext k
    fin_cases k
    simp [e₀]
    norm_num
  have hce0 : ‖consensusError (fun i ↦ θ 0 i ())‖ ^ 2 = 2 := by
    rw [norm_consensusError_sq, Fin.sum_univ_two, havg0, hθ0_0, hθ0_1]
    simp only [← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    norm_num
  have hZ1_0 : loc 0 (θ 0 0 ()) = 100 - 9 / 2500 := by
    have hloc0 : loc 0 (θ 0 0 ()) = 100 + (1 / 2500 : ℝ) * θ 0 0 () 0 := rfl
    rw [hloc0, hθ0_0]
    simp only [PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one]
    norm_num
  have hZ1_1 : loc 1 (θ 0 1 ()) = -100 + 11 / 2500 := by
    have hloc1 : loc 1 (θ 0 1 ()) = -(100 + (1 / 2500 : ℝ) * θ 0 1 () 0) := rfl
    rw [hloc1, hθ0_1]
    simp only [PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one]
    norm_num
  have hphi0 : clampedScale (loc 0 (θ 0 0 ())) = 1 := by
    rw [hZ1_0]
    dsimp [clampedScale]
    split_ifs <;> linarith
  have hphi1 : clampedScale (loc 1 (θ 0 1 ())) = -1 := by
    rw [hZ1_1]
    dsimp [clampedScale]
    split_ifs <;> linarith
  have hc0 : clampedId (θ 0 0 () 0) = -9 := by
    rw [hθ0_0]
    simp only [PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one]
    dsimp [clampedId]
    split_ifs <;> linarith
  have hc1 : clampedId (θ 0 1 () 0) = -11 := by
    rw [hθ0_1]
    simp only [PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one]
    dsimp [clampedId]
    split_ifs <;> linarith
  have hg0 : errDescentGrad (θ 0 0 ()) (loc 0 (θ 0 0 ())) = (-180 : ℝ) • e₀ := by
    dsimp [errDescentGrad]
    rw [hphi0, hc0, hθ0_0]
    simp only [PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one]
    congr 1
    norm_num
  have hg1 : errDescentGrad (θ 0 1 ()) (loc 1 (θ 0 1 ())) = (198 : ℝ) • e₀ := by
    dsimp [errDescentGrad]
    rw [hphi1, hc1, hθ0_1]
    simp only [PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one]
    congr 1
    norm_num
  have havg1 : avgIterate (fun i ↦ θ 1 i ()) = (-(10 + 9 / 10 ^ 6 : ℝ)) • e₀ := by
    have h1_0 : θ 1 0 () =
        θ 0 0 () - γ 1 • errDescentGrad (θ 0 0 ()) (loc 0 (θ 0 0 ())) := by
      have hrec : θ 1 0 () = ∑ j : Fin 2, W 0 0 j • θ 0 j () -
          γ 1 • errDescentGrad (θ 0 0 ()) (loc 0 (θ 0 0 ())) := rfl
      rw [hrec]
      simp [W]
    have h1_1 : θ 1 1 () =
        θ 0 1 () - γ 1 • errDescentGrad (θ 0 1 ()) (loc 1 (θ 0 1 ())) := by
      have hrec : θ 1 1 () = ∑ j : Fin 2, W 0 1 j • θ 0 j () -
          γ 1 • errDescentGrad (θ 0 1 ()) (loc 1 (θ 0 1 ())) := rfl
      rw [hrec]
      simp [W]
    rw [avgIterate_def, Fin.sum_univ_two, h1_0, h1_1, hg0, hg1, hθ0_0, hθ0_1]
    ext k
    fin_cases k
    simp [γ, e₀]
    norm_num
  refine ⟨inferInstance, P, inferInstance, ℱ, W, γ, errDescentDist, errDescentLoss,
    errDescentGrad, θ, Zrv, 1, 20, 0, 100, ε, 0, hgrad, hsc, hsmooth, hsens, hmom, htraj, hθps,
    by norm_num, by rw [havg_ε]; norm_num, hW0, by norm_num [γ], ?_, ?_⟩
  · rw [hμt, hc2]
    norm_num [γ]
  · simp only [P, integral_dirac, sub_zero]
    rw [havg0, havg1, hce0, hμt, hpc1, hc2]
    simp only [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
    norm_num [γ]

end ErratumDescentC1

/-! ### 2. Erratum 2: Lemma 6 Step-Size Recurrence (`main.tex:1172`, Appendix E) -/

section ErratumLemAux

/-- **Erratum 2a (`Lemma 6`, `main.tex:1173-1192`, `p = 2`, `γ_1 > 1`)**:
the literal statement of `Lemma 6` fails at `p = 2, a = 1 / 32, γ_1 = 32, γ_j = 16 (j ≥ 2)`,
and `t = 2`: all hypotheses of `main.tex:1173` hold (`γ_1 = 32 < 64 = 2 / a`), yet the sum is
`20480 > 16384 = (2 / a) γ_2^2`. -/
theorem erratum_lemAux_p2_gt_one :
    ∃ (a : ℝ) (p : ℕ) (γ : ℕ → ℝ) (t : ℕ),
      0 < a ∧ 1 ≤ p ∧ 1 ≤ t ∧
        (∀ j ≥ 1, 0 ≤ γ j) ∧
        (∀ j ≥ 1, γ (j + 1) ≤ γ j) ∧
        γ 1 < 2 / a ∧
        (∀ j ≥ 1, γ j ^ p ≤ (1 + (a / 2) * γ (j + 1) ^ p) * γ (j + 1) ^ p) ∧
        ¬ (∑ j ∈ Finset.Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) t, (1 - γ l * a) ≤
            (2 / a) * γ t ^ p) := by
  let γ : ℕ → ℝ := fun j ↦ if j ≤ 1 then 32 else 16
  refine ⟨1 / 32, 2, γ, 2, by norm_num, by norm_num, by norm_num,
    fun j _ ↦ by dsimp [γ]; split_ifs <;> norm_num,
    fun j hj ↦ by dsimp [γ]; split_ifs <;> linarith,
    by dsimp [γ]; norm_num, fun j hj ↦ ?_, ?_⟩
  · dsimp [γ]
    rcases eq_or_lt_of_le hj with rfl | hgt
    · norm_num
    · split_ifs <;> try omega
      norm_num
  · simp only [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self,
      Finset.sum_singleton, Finset.Icc_eq_empty_of_lt (by norm_num : 2 < 3), Finset.prod_empty,
      mul_one, Finset.prod_singleton]
    dsimp [γ]
    norm_num

/-- **Erratum 2b (`Lemma 6`, `main.tex:1173-1192`, `p = 3`, `γ_1 ≤ 1`)**:
even under `γ_1 ≤ 1`, the literal condition `γ_1 < 2 / a` allows `1 / a < γ_1 < 2 / a`, where
sign-alternating product factors invalidate `Lemma 6`: at `p = 3, a = 99 / 50, γ_1 = 1,
γ_j = 9 / 10` (`j ≥ 2`), and `t = 3`, all literal hypotheses hold yet `S_3 = 0.7545538 > 81 / 110`.
-/
theorem erratum_lemAux_p3_le_one :
    ∃ (a : ℝ) (p : ℕ) (γ : ℕ → ℝ) (t : ℕ),
      0 < a ∧ 1 ≤ p ∧ 1 ≤ t ∧
        (∀ j ≥ 1, 0 ≤ γ j) ∧
        (∀ j ≥ 1, γ (j + 1) ≤ γ j) ∧
        γ 1 ≤ 1 ∧
        γ 1 < 2 / a ∧
        (∀ j ≥ 1, γ j ^ p ≤ (1 + (a / 2) * γ (j + 1) ^ p) * γ (j + 1) ^ p) ∧
        ¬ (∑ j ∈ Finset.Icc 1 t, γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) t, (1 - γ l * a) ≤
            (2 / a) * γ t ^ p) := by
  let γ : ℕ → ℝ := fun j ↦ if j ≤ 1 then 1 else 9 / 10
  refine ⟨99 / 50, 3, γ, 3, by norm_num, by norm_num, by norm_num,
    fun j _ ↦ by dsimp [γ]; split_ifs <;> norm_num,
    fun j hj ↦ by dsimp [γ]; split_ifs <;> first | (norm_num; done) | omega,
    by dsimp [γ]; norm_num, by dsimp [γ]; norm_num, fun j hj ↦ ?_, ?_⟩
  · dsimp [γ]
    rcases eq_or_lt_of_le hj with rfl | hgt
    · norm_num
    · split_ifs <;> try omega
      norm_num
  · simp only [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
      Finset.Icc_eq_empty_of_lt (by norm_num : 3 < 4), Finset.prod_empty, mul_one,
      Finset.prod_Icc_succ_top (by norm_num : 2 ≤ 3), Finset.prod_singleton]
    dsimp [γ]
    norm_num

end ErratumLemAux

/-! ### 3. Erratum 5 & Erratum 6: Appendix G (`L1561`) and Section 4 (`L632`, `L655`) -/

section ErratumAppendixGAndGaussian

/-- **Erratum 5 (`L1561`, Appendix G)**: the literal inequality
`(1 / \sqrt{n}) \sum_{i=1}^n \epsilon_i \le \sum_{i=1}^n \epsilon_i^2` omits the square root on
the right-hand side (`n = 1, ε_0 = 1/2` gives `1/2 > 1/4`). -/
theorem erratum_appendixG_cauchySchwarz :
    ∃ (n : ℕ) (ε : Fin n → ℝ), 0 < n ∧ (∀ i, 0 < ε i) ∧
      ¬ ((Real.sqrt n)⁻¹ * (∑ i : Fin n, ε i) ≤ ∑ i : Fin n, ε i ^ 2) := by
  refine ⟨1, ![1 / 2], by decide, fun _ ↦ by norm_num, ?_⟩
  norm_num

/-- **Erratum 6 (`L632`, `L655`, Section 4)**: contrary to the prose claim that no Multi-PS fixed
point exists whenever `ε_avg ≥ 1`, for `ε_avg > 1` (`ε = ![2]`, `zbar = ![1]`, `n = 1, μ = 1`)
the unique unstable Multi-PS fixed point `θps = z̄ / (1 - ε_avg) = (-1) • e₀` still exists. -/
theorem erratum_gaussian_fixedPt_gt_one :
    ∃ (n : ℕ) (_ : NeZero n) (zbar ε : Fin n → ℝ) (v : ℝ≥0)
      (θps : EuclideanSpace ℝ (Fin 1)),
      0 < n ∧
        (∀ i, 0 < ε i) ∧
        1 < avgSensitivity ε ∧
        HasExpectedGradient (gaussianMeanDist 1 n zbar ε v) (gaussianMeanLoss 1 1)
          (gaussianMeanGrad 1 1) ∧
        IsExpectedStronglyConvex (gaussianMeanDist 1 n zbar ε v) (gaussianMeanLoss 1 1) 1 ∧
        IsJointlySmoothLoss 1 (gaussianMeanLoss 1 1) (gaussianMeanGrad 1 1) ∧
        IsAgentSensitive (gaussianMeanDist 1 n zbar ε v) ε ∧
        avgExpectedGrad (gaussianMeanDist 1 n zbar ε v) (gaussianMeanGrad 1 1) θps θps = 0 := by
  let zbar : Fin 1 → ℝ := ![1]
  let ε : Fin 1 → ℝ := ![2]
  let θps : EuclideanSpace ℝ (Fin 1) := (-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hε : ∀ i : Fin 1, 0 < ε i := fun _ ↦ by norm_num [ε]
  have havg : avgSensitivity ε = 2 := by
    rw [avgSensitivity_def, Fin.sum_univ_one]
    norm_num [ε]
  obtain ⟨hgrad, hsc, hsmooth, hsens, _⟩ :=
    gaussianMean_assumptions (d := 1) (n := 1) zero_lt_one zbar hε 1 θps
  refine ⟨1, inferInstance, zbar, ε, 1, θps, by decide, hε, by rw [havg]; norm_num,
    hgrad, hsc, hsmooth, hsens, ?_⟩
  rw [gaussianMean_fixedPt_iff (d := 1) (n := 1) zero_lt_one zbar (by rw [havg]; norm_num) 1 θps,
    havg]
  dsimp [θps]
  simp [zbar]
  norm_num

end ErratumAppendixGAndGaussian

end Papers.arxiv_2209_03811
