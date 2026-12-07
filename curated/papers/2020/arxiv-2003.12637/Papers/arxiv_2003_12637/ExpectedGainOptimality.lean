module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfaun Noorani, Yagiz Savas, Alec Koppel,
   John Baras, Ufuk Topcu, Brian M. Sadler, "Collaborative Beamforming Under Localization
   Errors: A Discrete Optimization Approach", arXiv:2003.12637 (v2),
   https://arxiv.org/abs/2003.12637. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12637.GainMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2003_12637.GreedyTotalError
import Papers.arxiv_2003_12637.WrappedMoments

/-!
# Expected Beamforming Gain Formula and Global Maximizer Characterization

This module formalizes Proposition 1 (closed-form expected beamforming gain
$\mathbb{E}[G(S, \delta)]$ for arbitrary subsets $S$ and phase adjustments $\delta$),
Proposition 2 (the full if-and-only-if characterization of all global maximizers
$(\overline{S}, \overline{\delta})$ of $\mathbb{E}[G(S, \delta)]$ over $S \subseteq [N]$ and
$\delta \in [0, 2\pi)^N$, together with its `v2` specialization at $\eta = 0$, $\|r_c\| = 1$,
$\lambda_c = C / f_c$), and a supplemental remark showing why using the unwrapped mean rather
than the modulo-$2\pi$ wrapped expectation is essential (`arXiv:2003.12637v2`, standard Lean
axioms).

## Main declarations

- `Papers.arxiv_2003_12637.integral_randomBeamformingGain_eq_of_gaussian`,
  `Papers.arxiv_2003_12637.integral_randomBeamformingGain_eq`:
  Proposition 1 closed-form expected beamforming gain $\mathbb{E}[G(S, \delta)]$ for arbitrary
  $(S, \delta)$ under independent univariate Gaussian phase offsets and in the 3D Gaussian
  localization model.
- `Papers.arxiv_2003_12637.integral_randomBeamformingGain_le_nominal_of_gaussian`,
  `Papers.arxiv_2003_12637.integral_randomBeamformingGain_le_nominal`,
  `Papers.arxiv_2003_12637.integral_randomBeamformingGain_le_nominal_univ_of_gaussian`,
  `Papers.arxiv_2003_12637.integral_randomBeamformingGain_le_nominal_univ`,
  `Papers.arxiv_2003_12637.randomBeamformingGain_wrapTwoPi_eq`,
  `Papers.arxiv_2003_12637.exists_mem_Ico_maximizer_expectedBeamformingGain`:
  fixed-subset and global optimality of $([N], -(\varrho + \eta) \bmod 2\pi) \in [0, 2\pi)^N$.
- `Papers.arxiv_2003_12637.wrapTwoPi_sub_eq_zero_iff`,
  `Papers.arxiv_2003_12637.randomBeamformingGain_phaseOffset_eq_unwrapped`,
  `Papers.arxiv_2003_12637.integral_unwrappedPhaseOffset_eq`,
  `Papers.arxiv_2003_12637.unwrappedPhaseOffset_v2_eq`,
  `Papers.arxiv_2003_12637.unwrappedPhaseMean_v2_eq`,
  `Papers.arxiv_2003_12637.effectiveError_v2_eq`,
  `Papers.arxiv_2003_12637.isGlobalMax_expectedGain_iff_of_gaussian`,
  `Papers.arxiv_2003_12637.isGlobalMax_expectedGain_iff`,
  `Papers.arxiv_2003_12637.isGlobalMax_expectedGain_mem_Ico_iff`,
  `Papers.arxiv_2003_12637.isGlobalMax_expectedGain_iff_v2`:
  Proposition 2 full if-and-only-if characterization of all global maximizers of
  $\mathbb{E}[G(S, \delta)]$ (general model and exact `arXiv:2003.12637v2` specialization with
  $\eta = 0$, $\|r_c\| = 1$, and $\lambda_c = C / f_c$).
- `Papers.arxiv_2003_12637.exists_literalNominalPhase_strict_suboptimal`:
  supplemental 2-agent 3D Gaussian example showing that replacing the unwrapped mean
  $\mathbb{E}[\overline{\zeta}_i]$ by the wrapped linear expectation
  $\mathbb{E}[\overline{\zeta}_i \bmod 2\pi]$ strictly fails to maximize expected beamforming gain.

## Source correspondence

- `problem_statement_conf.tex` (Section III, Equation (4)), `dist_of_phi_conf.tex` (Section IV,
  Equations (6)–(8), Propositions 1 and 2), and `appendices.tex` (Proofs of Propositions 1 and 2).

## Formalization Notes

In `dist_of_phi_conf.tex:25` (Proposition 2, Equation (8)), the alignment condition is printed
with $i$ repeated in the second term instead of $j$; the proof in `appendices.tex:75` uses
$(\theta_i - \theta_j) \bmod 2\pi = 0$ for all $i, j \in [N]$. The theorems
`isGlobalMax_expectedGain_iff`, `isGlobalMax_expectedGain_mem_Ico_iff`, and
`isGlobalMax_expectedGain_iff_v2` formalize the exact pairwise characterization. See `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2003_12637

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

local instance instFactTwoPiPosExpectedGain : Fact (0 < 2 * π) := ⟨mul_pos two_pos pi_pos⟩

/-! ### Expected-Gain Formula (Proposition 1) and Global Maximizers (Proposition 2) -/

section StochasticObjectiveAndErratum

private lemma integral_cos_sub_arbitrary_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {ϱ γ η δ : ι → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal (ϱ i) (γ i).toNNReal) P)
    (hind : iIndepFun X P) (hγ : ∀ i, 0 ≤ γ i) {i j : ι} (hij : i ≠ j) :
    ∫ ω, Real.cos (totalPhase δ (fun k ↦ wrapTwoPi (X k ω)) η i -
        totalPhase δ (fun k ↦ wrapTwoPi (X k ω)) η j) ∂P =
      √(Real.exp (-γ i) * Real.exp (-γ j)) *
        Real.cos ((δ i + ϱ i + η i) - (δ j + ϱ j + η j)) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let Φ : ι → Ω → ℝ := fun a ω ↦ -(ϱ a + η a) + wrapTwoPi (X a ω) + η a
  let θ : ι → ℝ := fun a ↦ δ a + ϱ a + η a
  have hΦ_ind : iIndepFun Φ P := iIndepFun_centeredPhase hind ϱ η
  have hΦ_pair : IndepFun (Φ i) (Φ j) P := hΦ_ind.indepFun hij
  have hcos_meas : ∀ a, AEStronglyMeasurable (fun ω ↦ Real.cos (Φ a ω)) P :=
    fun a ↦ aestronglyMeasurable_comp_centeredWrap (hX a).aemeasurable (ϱ a) (η a)
      Real.continuous_cos.measurable
  have hsin_meas : ∀ a, AEStronglyMeasurable (fun ω ↦ Real.sin (Φ a ω)) P :=
    fun a ↦ aestronglyMeasurable_comp_centeredWrap (hX a).aemeasurable (ϱ a) (η a)
      Real.continuous_sin.measurable
  have hcos_sub_int : Integrable (fun ω ↦ Real.cos (Φ i ω - Φ j ω)) P := by
    have hm : AEStronglyMeasurable (fun ω ↦ Real.cos (Φ i ω - Φ j ω)) P := by
      have heq :
          (fun ω ↦ Real.cos (Φ i ω - Φ j ω)) =
            fun ω ↦ Real.cos (Φ i ω) * Real.cos (Φ j ω) +
              Real.sin (Φ i ω) * Real.sin (Φ j ω) :=
        funext fun ω ↦ Real.cos_sub (Φ i ω) (Φ j ω)
      rw [heq]
      exact ((hcos_meas i).mul (hcos_meas j)).add ((hsin_meas i).mul (hsin_meas j))
    exact integrable_of_aestronglyMeasurable_abs_le hm 1 fun ω ↦ Real.abs_cos_le_one _
  have hsin_sub_int : Integrable (fun ω ↦ Real.sin (Φ i ω - Φ j ω)) P := by
    have hm : AEStronglyMeasurable (fun ω ↦ Real.sin (Φ i ω - Φ j ω)) P := by
      have heq :
          (fun ω ↦ Real.sin (Φ i ω - Φ j ω)) =
            fun ω ↦ Real.sin (Φ i ω) * Real.cos (Φ j ω) -
              Real.cos (Φ i ω) * Real.sin (Φ j ω) :=
        funext fun ω ↦ Real.sin_sub (Φ i ω) (Φ j ω)
      rw [heq]
      exact ((hsin_meas i).mul (hcos_meas j)).sub ((hcos_meas i).mul (hsin_meas j))
    exact integrable_of_aestronglyMeasurable_abs_le hm 1 fun ω ↦ Real.abs_sin_le_one _
  have hcos_sub_eq :
      ∫ ω, Real.cos (Φ i ω - Φ j ω) ∂P = √(Real.exp (-γ i) * Real.exp (-γ j)) := by
    have heq :
        (fun ω ↦ Real.cos (Φ i ω - Φ j ω)) =
          fun ω ↦ Real.cos (Φ i ω) * Real.cos (Φ j ω) +
            Real.sin (Φ i ω) * Real.sin (Φ j ω) :=
      funext fun ω ↦ Real.cos_sub (Φ i ω) (Φ j ω)
    have h1 : Integrable (fun ω ↦ Real.cos (Φ i ω) * Real.cos (Φ j ω)) P :=
      integrable_of_aestronglyMeasurable_abs_le ((hcos_meas i).mul (hcos_meas j)) 1 fun ω ↦
        abs_mul_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    have h2 : Integrable (fun ω ↦ Real.sin (Φ i ω) * Real.sin (Φ j ω)) P :=
      integrable_of_aestronglyMeasurable_abs_le ((hsin_meas i).mul (hsin_meas j)) 1 fun ω ↦
        abs_mul_le_one (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    have hcp :
        ∫ ω, Real.cos (Φ i ω) * Real.cos (Φ j ω) ∂P =
          (∫ ω, Real.cos (Φ i ω) ∂P) * (∫ ω, Real.cos (Φ j ω) ∂P) :=
      (hΦ_pair.comp Real.continuous_cos.measurable
        Real.continuous_cos.measurable).integral_fun_mul_eq_mul_integral
        (hcos_meas i) (hcos_meas j)
    have hsp :
        ∫ ω, Real.sin (Φ i ω) * Real.sin (Φ j ω) ∂P =
          (∫ ω, Real.sin (Φ i ω) ∂P) * (∫ ω, Real.sin (Φ j ω) ∂P) :=
      (hΦ_pair.comp Real.continuous_sin.measurable
        Real.continuous_sin.measurable).integral_fun_mul_eq_mul_integral
        (hsin_meas i) (hsin_meas j)
    rw [heq, integral_add h1 h2, hcp, hsp,
      integral_cos_centeredWrap_eq (hγ i) (hX i) (η i),
      integral_cos_centeredWrap_eq (hγ j) (hX j) (η j),
      integral_sin_centeredWrap_eq (hγ i) (hX i) (η i), zero_mul, add_zero,
      ← Real.sqrt_mul (Real.exp_pos _).le]
  have hsin_sub_eq : ∫ ω, Real.sin (Φ i ω - Φ j ω) ∂P = 0 := by
    have heq :
        (fun ω ↦ Real.sin (Φ i ω - Φ j ω)) =
          fun ω ↦ Real.sin (Φ i ω) * Real.cos (Φ j ω) -
            Real.cos (Φ i ω) * Real.sin (Φ j ω) :=
      funext fun ω ↦ Real.sin_sub (Φ i ω) (Φ j ω)
    have h1 : Integrable (fun ω ↦ Real.sin (Φ i ω) * Real.cos (Φ j ω)) P :=
      integrable_of_aestronglyMeasurable_abs_le ((hsin_meas i).mul (hcos_meas j)) 1 fun ω ↦
        abs_mul_le_one (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    have h2 : Integrable (fun ω ↦ Real.cos (Φ i ω) * Real.sin (Φ j ω)) P :=
      integrable_of_aestronglyMeasurable_abs_le ((hcos_meas i).mul (hsin_meas j)) 1 fun ω ↦
        abs_mul_le_one (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
    have hsp1 :
        ∫ ω, Real.sin (Φ i ω) * Real.cos (Φ j ω) ∂P =
          (∫ ω, Real.sin (Φ i ω) ∂P) * (∫ ω, Real.cos (Φ j ω) ∂P) :=
      (hΦ_pair.comp Real.continuous_sin.measurable
        Real.continuous_cos.measurable).integral_fun_mul_eq_mul_integral
        (hsin_meas i) (hcos_meas j)
    have hsp2 :
        ∫ ω, Real.cos (Φ i ω) * Real.sin (Φ j ω) ∂P =
          (∫ ω, Real.cos (Φ i ω) ∂P) * (∫ ω, Real.sin (Φ j ω) ∂P) :=
      (hΦ_pair.comp Real.continuous_cos.measurable
        Real.continuous_sin.measurable).integral_fun_mul_eq_mul_integral
        (hcos_meas i) (hsin_meas j)
    rw [heq, integral_sub h1 h2, hsp1, hsp2,
      integral_sin_centeredWrap_eq (hγ i) (hX i) (η i),
      integral_sin_centeredWrap_eq (hγ j) (hX j) (η j), zero_mul, mul_zero, sub_zero]
  have hdecomp :
      (fun ω ↦ Real.cos (totalPhase δ (fun k ↦ wrapTwoPi (X k ω)) η i -
          totalPhase δ (fun k ↦ wrapTwoPi (X k ω)) η j)) =
        fun ω ↦ Real.cos (θ i - θ j) * Real.cos (Φ i ω - Φ j ω) -
          Real.sin (θ i - θ j) * Real.sin (Φ i ω - Φ j ω) := by
    ext ω
    have harg :
        totalPhase δ (fun k ↦ wrapTwoPi (X k ω)) η i -
            totalPhase δ (fun k ↦ wrapTwoPi (X k ω)) η j =
          (θ i - θ j) + (Φ i ω - Φ j ω) := by
      simp only [totalPhase_apply, θ, Φ]
      ring
    rw [harg, Real.cos_add]
  rw [hdecomp, integral_sub (hcos_sub_int.const_mul _) (hsin_sub_int.const_mul _),
    integral_const_mul, integral_const_mul, hcos_sub_eq, hsin_sub_eq, mul_zero, sub_zero,
    mul_comm]

/-- Closed-form expected beamforming gain $\mathbb{E}[G(S, \delta)]$ for any subset $S$ and any
phase adjustment vector $\delta$ under independent unwrapped Gaussian phase offsets. -/
theorem integral_randomBeamformingGain_eq_of_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ} {ϱ γ η : ι → ℝ} (S : Finset ι)
    (δ : ι → ℝ) (hX : ∀ i, HasLaw (X i) (gaussianReal (ϱ i) (γ i).toNNReal) P)
    (hind : iIndepFun X P) (hγ : ∀ i, 0 ≤ γ i) :
    ∫ ω, randomBeamformingGain S δ (fun i ω ↦ wrapTwoPi (X i ω)) η ω ∂P =
      (S.card : ℝ) + ∑ i ∈ S, ∑ j ∈ S.erase i,
        √(Real.exp (-γ i) * Real.exp (-γ j)) *
          Real.cos ((δ i + ϱ i + η i) - (δ j + ϱ j + η j)) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let ζ : ι → Ω → ℝ := fun i ω ↦ wrapTwoPi (X i ω)
  have hcos_meas : ∀ i j, AEStronglyMeasurable
      (fun ω ↦ Real.cos (totalPhase δ (fun k ↦ ζ k ω) η i -
        totalPhase δ (fun k ↦ ζ k ω) η j)) P := fun i j ↦ by
    have harg : AEMeasurable (fun ω ↦ totalPhase δ (fun k ↦ ζ k ω) η i -
        totalPhase δ (fun k ↦ ζ k ω) η j) P := by
      simp only [totalPhase_apply, ζ]
      exact ((measurable_const.add measurable_wrapTwoPi).add measurable_const
        |>.comp_aemeasurable (hX i).aemeasurable).sub
        ((measurable_const.add measurable_wrapTwoPi).add measurable_const
          |>.comp_aemeasurable (hX j).aemeasurable)
    exact (Real.continuous_cos.measurable.comp_aemeasurable harg).aestronglyMeasurable
  have hint_ij : ∀ i j, Integrable
      (fun ω ↦ Real.cos (totalPhase δ (fun k ↦ ζ k ω) η i -
        totalPhase δ (fun k ↦ ζ k ω) η j)) P :=
    fun i j ↦ integrable_of_aestronglyMeasurable_abs_le (hcos_meas i j) 1
      fun ω ↦ Real.abs_cos_le_one _
  have hgain (ω : Ω) :
      randomBeamformingGain S δ ζ η ω =
        (S.card : ℝ) + ∑ i ∈ S, ∑ j ∈ S.erase i,
          Real.cos (totalPhase δ (fun k ↦ ζ k ω) η i -
            totalPhase δ (fun k ↦ ζ k ω) η j) := by
    rw [randomBeamformingGain_apply, beamformingGain_def]
    have hrow :
        ∀ i ∈ S,
          ∑ j ∈ S, Real.cos (totalPhase δ (fun k ↦ ζ k ω) η i -
              totalPhase δ (fun k ↦ ζ k ω) η j) =
            1 + ∑ j ∈ S.erase i,
              Real.cos (totalPhase δ (fun k ↦ ζ k ω) η i -
                totalPhase δ (fun k ↦ ζ k ω) η j) := by
      intro i hi
      rw [← Finset.add_sum_erase S _ hi, sub_self, Real.cos_zero]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  have hint_sum :
      Integrable (fun ω ↦ ∑ i ∈ S, ∑ j ∈ S.erase i,
        Real.cos (totalPhase δ (fun k ↦ ζ k ω) η i -
          totalPhase δ (fun k ↦ ζ k ω) η j)) P :=
    integrable_finsetSum S fun i _ ↦ integrable_finsetSum (S.erase i) fun j _ ↦ hint_ij i j
  rw [integral_congr_ae (Filter.Eventually.of_forall hgain),
    integral_add (integrable_const _) hint_sum, integral_const, smul_eq_mul,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_finsetSum S fun i _ ↦ integrable_finsetSum (S.erase i) fun j _ ↦ hint_ij i j]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum (S.erase i) fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact integral_cos_sub_arbitrary_eq hX hind hγ (Finset.ne_of_mem_erase hj).symm

/-- Closed-form expected beamforming gain $\mathbb{E}[G(S, \delta)]$ for any subset $S$ and any
phase adjustment vector $\delta$ in the full 3D Gaussian localization model. -/
theorem integral_randomBeamformingGain_eq {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} {r : ι → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : ι → EuclideanSpace ℝ (Fin 3)} {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : ι → ℝ) (S : Finset ι) (δ : ι → ℝ)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    ∫ ω, randomBeamformingGain S δ (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P =
      (S.card : ℝ) + ∑ i ∈ S, ∑ j ∈ S.erase i,
        √(Real.exp (-effectiveError r_c lam_c (covMat i)) *
            Real.exp (-effectiveError r_c lam_c (covMat j))) *
          Real.cos ((δ i + unwrappedPhaseMean r_c lam_c (μ i) + η i) -
            (δ j + unwrappedPhaseMean r_c lam_c (μ j) + η j)) := by
  rcases hasLaw_unwrappedPhaseOffset_family hr hind hcov hrc hlam with ⟨hX, hindX, hγ, hphase⟩
  rw [hphase]
  exact integral_randomBeamformingGain_eq_of_gaussian S δ hX hindX hγ

/-- Fixed-subset expected gain optimality (`problem_statement_conf.tex`, Equation (4)): for any
fixed subset $S$, the unwrapped-mean nominal phase adjustment $\widetilde{\delta}_i = -(\varrho_i
+ \eta_i)$ maximizes $\mathbb{E}[G(S, \delta)]$ over all $\delta \in \mathbb{R}^\iota$ under
independent unwrapped Gaussian phase offsets. -/
theorem integral_randomBeamformingGain_le_nominal_of_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {ϱ γ η : ι → ℝ} (S : Finset ι)
    (δ : ι → ℝ) (hX : ∀ i, HasLaw (X i) (gaussianReal (ϱ i) (γ i).toNNReal) P)
    (hind : iIndepFun X P) (hγ : ∀ i, 0 ≤ γ i) :
    ∫ ω, randomBeamformingGain S δ (fun i ω ↦ wrapTwoPi (X i ω)) η ω ∂P ≤
      ∫ ω, nominalBeamformingGain S ϱ (fun i ω ↦ wrapTwoPi (X i ω)) η ω ∂P := by
  classical
  rw [integral_randomBeamformingGain_eq_of_gaussian S δ hX hind hγ,
    integral_nominalBeamformingGain_eq_of_gaussian S hX hind hγ, expectedGainClosedForm_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.cos_le_one _)

/-- Fixed-subset expected gain optimality (`problem_statement_conf.tex`, Equation (4)) in the full
3D Gaussian localization model: for any fixed subset $S$, $\delta = \widetilde{\delta}$ maximizes
$\mathbb{E}[G(S, \delta)]$. -/
theorem integral_randomBeamformingGain_le_nominal {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r : ι → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : ι → EuclideanSpace ℝ (Fin 3)} {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : ι → ℝ) (S : Finset ι) (δ : ι → ℝ)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    ∫ ω, randomBeamformingGain S δ (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P ≤
      ∫ ω, nominalBeamformingGain S (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
        (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P := by
  classical
  rcases hasLaw_unwrappedPhaseOffset_family hr hind hcov hrc hlam with ⟨hX, hindX, hγ, hphase⟩
  rw [hphase]
  exact integral_randomBeamformingGain_le_nominal_of_gaussian S δ hX hindX hγ

/-- Global upper bound for Proposition 2 (Equation (4)): under independent unwrapped Gaussian phase
offsets, including all agents $S = [N]$ with the nominal unwrapped-mean phase adjustment
$\widetilde{\delta}_i = -(\varrho_i + \eta_i)$ maximizes $\mathbb{E}[G(S, \delta)]$ over all
subsets $S \subseteq [N]$ and all phase adjustments $\delta \in \mathbb{R}^N$. -/
theorem integral_randomBeamformingGain_le_nominal_univ_of_gaussian {Ω : Type*}
    [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} {X : Fin N → Ω → ℝ} {ϱ γ η : Fin N → ℝ}
    (S : Finset (Fin N)) (δ : Fin N → ℝ)
    (hX : ∀ i, HasLaw (X i) (gaussianReal (ϱ i) (γ i).toNNReal) P)
    (hind : iIndepFun X P) (hγ : ∀ i, 0 ≤ γ i) :
    ∫ ω, randomBeamformingGain S δ (fun i ω ↦ wrapTwoPi (X i ω)) η ω ∂P ≤
      ∫ ω, nominalBeamformingGain Finset.univ ϱ (fun i ω ↦ wrapTwoPi (X i ω)) η ω ∂P := by
  rw [integral_randomBeamformingGain_eq_of_gaussian S δ hX hind hγ,
    integral_nominalBeamformingGain_eq_of_gaussian Finset.univ hX hind hγ]
  have hle :
      (S.card : ℝ) + ∑ i ∈ S, ∑ j ∈ S.erase i, √(Real.exp (-γ i) * Real.exp (-γ j)) *
          Real.cos ((δ i + ϱ i + η i) - (δ j + ϱ j + η j)) ≤
        expectedGainClosedForm γ S := by
    rw [expectedGainClosedForm_def]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.cos_le_one _)
  exact hle.trans (expectedGainClosedForm_mono γ (Finset.subset_univ S))

/-- Global upper bound for Proposition 2 (Equation (4)) in the full 3D Gaussian localization model:
$\mathbb{E}[G(S, \delta)] \le \mathbb{E}[\overline{G}([N])]$ for all $S \subseteq [N]$ and all
$\delta \in \mathbb{R}^N$. -/
theorem integral_randomBeamformingGain_le_nominal_univ {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {r : Fin N → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : Fin N → EuclideanSpace ℝ (Fin 3)} {covMat : Fin N → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : Fin N → ℝ)
    (S : Finset (Fin N)) (δ : Fin N → ℝ)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    ∫ ω, randomBeamformingGain S δ (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P ≤
      ∫ ω, nominalBeamformingGain Finset.univ (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
        (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P := by
  rcases hasLaw_unwrappedPhaseOffset_family hr hind hcov hrc hlam with ⟨hX, hindX, hγ, hphase⟩
  rw [hphase]
  exact integral_randomBeamformingGain_le_nominal_univ_of_gaussian S δ hX hindX hγ

/-- Wrapping a phase adjustment vector modulo $2\pi$ leaves the random beamforming gain unchanged.
-/
theorem randomBeamformingGain_wrapTwoPi_eq {Ω ι : Type*} (S : Finset ι) (δ : ι → ℝ)
    (ζ : ι → Ω → ℝ) (η : ι → ℝ) (ω : Ω) :
    randomBeamformingGain S (fun i ↦ wrapTwoPi (δ i)) ζ η ω =
      randomBeamformingGain S δ ζ η ω := by
  rw [randomBeamformingGain_apply, randomBeamformingGain_apply, beamformingGain_def,
    beamformingGain_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases exists_int_mul_two_pi_wrapTwoPi (δ i) with ⟨ki, hki⟩
  rcases exists_int_mul_two_pi_wrapTwoPi (δ j) with ⟨kj, hkj⟩
  rw [totalPhase_apply, totalPhase_apply, totalPhase_apply, totalPhase_apply, hki, hkj]
  have hdiff :
      δ i + (ki : ℝ) * (2 * π) + ζ i ω + η i - (δ j + (kj : ℝ) * (2 * π) + ζ j ω + η j) =
        (δ i + ζ i ω + η i - (δ j + ζ j ω + η j)) + ((ki - kj : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  rw [hdiff, Real.cos_add_int_mul_two_pi]

/-- Explicit maximizer in $[0, 2\pi)^N$ for Equation (4) in the 3D Gaussian localization model:
$\overline{S} = [N]$ and $\overline{\delta}_i = -(\varrho_i + \eta_i) \bmod 2\pi \in [0, 2\pi)$
achieve the global maximum $\mathbb{E}[\overline{G}([N])]$. -/
theorem exists_mem_Ico_maximizer_expectedBeamformingGain {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {r : Fin N → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : Fin N → EuclideanSpace ℝ (Fin 3)} {covMat : Fin N → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : Fin N → ℝ)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    let ϱ := fun i ↦ unwrappedPhaseMean r_c lam_c (μ i)
    let ζ := fun i ω ↦ phaseOffset r_c lam_c (r i ω)
    let δ_star := fun i ↦ wrapTwoPi (nominalPhase ϱ η i)
    (∀ i, δ_star i ∈ Set.Ico 0 (2 * π)) ∧
      (∀ (S : Finset (Fin N)) (δ : Fin N → ℝ),
        ∫ ω, randomBeamformingGain S δ ζ η ω ∂P ≤
          ∫ ω, randomBeamformingGain Finset.univ δ_star ζ η ω ∂P) ∧
      ∫ ω, randomBeamformingGain Finset.univ δ_star ζ η ω ∂P =
        ∫ ω, nominalBeamformingGain Finset.univ ϱ ζ η ω ∂P := by
  intro ϱ ζ δ_star
  have heq :
      (fun ω ↦ randomBeamformingGain Finset.univ δ_star ζ η ω) =
        fun ω ↦ nominalBeamformingGain Finset.univ ϱ ζ η ω := by
    ext ω
    rw [nominalBeamformingGain_def]
    exact randomBeamformingGain_wrapTwoPi_eq Finset.univ (nominalPhase ϱ η) ζ η ω
  refine ⟨fun i ↦ wrapTwoPi_mem_Ico _, fun S δ ↦ ?_, ?_⟩
  · rw [heq]
    exact integral_randomBeamformingGain_le_nominal_univ η S δ hr hind hcov hrc hlam
  · rw [heq]

private lemma cos_sub_eq_one_iff_coe_addCircle_eq {x y : ℝ} :
    Real.cos (x - y) = 1 ↔ (x : AddCircle (2 * π)) = (y : AddCircle (2 * π)) := by
  rw [Real.cos_eq_one_iff, ← sub_eq_zero (a := (x : AddCircle (2 * π))), ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul]
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hk' : (k : ℝ) * (2 * π) = x - y := by simpa [zsmul_eq_mul] using hk
    linarith

/-- Two real angles agree modulo $2\pi$ in `AddCircle (2 * π)` if and only if
`wrapTwoPi (x - y) = 0`. -/
theorem wrapTwoPi_sub_eq_zero_iff {x y : ℝ} :
    wrapTwoPi (x - y) = 0 ↔ (x : AddCircle (2 * π)) = (y : AddCircle (2 * π)) := by
  constructor
  · intro h
    have hcoe : ((x - y : ℝ) : AddCircle (2 * π)) = 0 := by
      rw [← coe_wrapTwoPi, h, AddCircle.coe_zero]
    rwa [AddCircle.coe_sub, sub_eq_zero] at hcoe
  · intro h
    have hcoe : ((x - y : ℝ) : AddCircle (2 * π)) = ((0 : ℝ) : AddCircle (2 * π)) := by
      rw [AddCircle.coe_sub, h, sub_self, AddCircle.coe_zero]
    rw [wrapTwoPi_def, hcoe, ← wrapTwoPi_def]
    exact wrapTwoPi_zero

/-- Wrapping geometric phase offsets modulo $2\pi$ leaves the random beamforming gain unchanged. -/
theorem randomBeamformingGain_phaseOffset_eq_unwrapped {Ω ι : Type*} (S : Finset ι) (δ : ι → ℝ)
    (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ) (r : ι → Ω → EuclideanSpace ℝ (Fin 3))
    (η : ι → ℝ) (ω : Ω) :
    randomBeamformingGain S δ (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω =
      randomBeamformingGain S δ (fun i ω ↦ unwrappedPhaseOffset r_c lam_c (r i ω)) η ω := by
  rw [randomBeamformingGain_apply, randomBeamformingGain_apply, beamformingGain_def,
    beamformingGain_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases exists_int_mul_two_pi_wrapTwoPi (unwrappedPhaseOffset r_c lam_c (r i ω)) with ⟨ki, hki⟩
  rcases exists_int_mul_two_pi_wrapTwoPi (unwrappedPhaseOffset r_c lam_c (r j ω)) with ⟨kj, hkj⟩
  rw [totalPhase_apply, totalPhase_apply, totalPhase_apply, totalPhase_apply, phaseOffset_apply,
    phaseOffset_apply, hki, hkj]
  have hdiff :
      δ i + (unwrappedPhaseOffset r_c lam_c (r i ω) + (ki : ℝ) * (2 * π)) + η i -
          (δ j + (unwrappedPhaseOffset r_c lam_c (r j ω) + (kj : ℝ) * (2 * π)) + η j) =
        (δ i + unwrappedPhaseOffset r_c lam_c (r i ω) + η i -
          (δ j + unwrappedPhaseOffset r_c lam_c (r j ω) + η j)) +
          ((ki - kj : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  rw [hdiff, Real.cos_add_int_mul_two_pi]

/-- Under $r_i \sim \mathcal{N}(\mu_i, \Sigma_i)$, the expectation of the unwrapped geometric phase
offset equals `unwrappedPhaseMean r_c lam_c μ_i`. -/
theorem integral_unwrappedPhaseOffset_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r_i : Ω → EuclideanSpace ℝ (Fin 3)} {μ_i r_c : EuclideanSpace ℝ (Fin 3)}
    {covMat : Matrix (Fin 3) (Fin 3) ℝ} {lam_c : ℝ}
    (hr : HasLaw r_i (multivariateGaussian μ_i covMat) P) (hcov : covMat.PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    ∫ ω, unwrappedPhaseOffset r_c lam_c (r_i ω) ∂P = unwrappedPhaseMean r_c lam_c μ_i := by
  have hX := hasLaw_unwrappedPhaseOffset hr hcov hrc hlam
  have hmap :
      ∫ ω, unwrappedPhaseOffset r_c lam_c (r_i ω) ∂P =
        ∫ x, x ∂(P.map fun ω ↦ unwrappedPhaseOffset r_c lam_c (r_i ω)) :=
    (integral_map hX.aemeasurable continuous_id.aestronglyMeasurable).symm
  rw [hmap, hX.map_eq, integral_id_gaussianReal]

/-- Specialization of `unwrappedPhaseOffset` to `arXiv:2003.12637v2` Equation (1) with unit client
direction $\|r_c\| = 1$ and $\lambda_c = C / f_c$. -/
theorem unwrappedPhaseOffset_v2_eq {r_c : EuclideanSpace ℝ (Fin 3)} {C f_c : ℝ}
    (r_i : EuclideanSpace ℝ (Fin 3)) (hrc : ‖r_c‖ = 1) (hC : C ≠ 0) (hfc : f_c ≠ 0) :
    unwrappedPhaseOffset r_c (C / f_c) r_i = -(2 * π * f_c / C) * ⟪r_i, r_c⟫_ℝ := by
  rw [unwrappedPhaseOffset_apply, hrc, inv_one, one_smul]
  field_simp [hC, hfc]

/-- Specialization of `unwrappedPhaseMean` to `arXiv:2003.12637v2` with unit client direction
$\|r_c\| = 1$ and $\lambda_c = C / f_c$. -/
theorem unwrappedPhaseMean_v2_eq {r_c : EuclideanSpace ℝ (Fin 3)} {C f_c : ℝ}
    (μ_i : EuclideanSpace ℝ (Fin 3)) (hrc : ‖r_c‖ = 1) (hC : C ≠ 0) (hfc : f_c ≠ 0) :
    unwrappedPhaseMean r_c (C / f_c) μ_i = -(2 * π * f_c / C) * ⟪μ_i, r_c⟫_ℝ := by
  rw [unwrappedPhaseMean_apply, hrc, inv_one, one_smul]
  field_simp [hC, hfc]

/-- Specialization of `effectiveError` to `arXiv:2003.12637v2` Equation (6) with unit client
direction $\|r_c\| = 1$ and $\lambda_c = C / f_c$. -/
theorem effectiveError_v2_eq {r_c : EuclideanSpace ℝ (Fin 3)} {C f_c : ℝ}
    (covMat : Matrix (Fin 3) (Fin 3) ℝ) (hrc : ‖r_c‖ = 1) (hC : C ≠ 0) (hfc : f_c ≠ 0) :
    effectiveError r_c (C / f_c) covMat =
      (4 * π ^ 2 * f_c ^ 2 / C ^ 2) * (r_c.ofLp ⬝ᵥ covMat *ᵥ r_c.ofLp) := by
  rw [effectiveError_apply, hrc, one_pow, one_mul]
  field_simp [hC, hfc]

private lemma expectedGainClosedForm_lt_univ_of_ne_univ {N : ℕ} (γ : Fin N → ℝ)
    {S : Finset (Fin N)} (hS : S ≠ Finset.univ) :
    expectedGainClosedForm γ S < expectedGainClosedForm γ Finset.univ := by
  have hex : ∃ e : Fin N, e ∉ S := by
    by_contra hall
    push Not at hall
    exact hS (Finset.eq_univ_iff_forall.mpr hall)
  rcases hex with ⟨e, he⟩
  have hstep : expectedGainClosedForm γ S + 1 ≤ expectedGainClosedForm γ (insert e S) := by
    rw [expectedGainClosedForm_def, expectedGainClosedForm_def, Finset.card_insert_of_notMem he,
      Nat.cast_add, Nat.cast_one, Finset.sum_insert he, Finset.erase_insert he]
    have hnn1 : 0 ≤ ∑ j ∈ S, √(Real.exp (-γ e) * Real.exp (-γ j)) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hsub :
        ∑ i ∈ S, ∑ j ∈ S.erase i, √(Real.exp (-γ i) * Real.exp (-γ j)) ≤
          ∑ i ∈ S, ∑ j ∈ (insert e S).erase i, √(Real.exp (-γ i) * Real.exp (-γ j)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hei : e ≠ i := fun h ↦ he (h ▸ hi)
      rw [Finset.erase_insert_of_ne hei,
        Finset.sum_insert (fun h ↦ he (Finset.mem_of_mem_erase h))]
      linarith [Real.sqrt_nonneg (Real.exp (-γ i) * Real.exp (-γ e))]
    linarith
  have hmono : expectedGainClosedForm γ (insert e S) ≤ expectedGainClosedForm γ Finset.univ :=
    expectedGainClosedForm_mono γ (Finset.subset_univ _)
  linarith

/-- **Proposition 2 (if-and-only-if characterization, Gaussian phase offsets)**:
Under independent unwrapped Gaussian phase offsets $X_i \sim \mathcal{N}(\varrho_i, \gamma_i)$,
a pair $(S, \delta)$ maximizes $\mathbb{E}[G(S, \delta)]$ over all $S' \subseteq [N]$ and
$\delta' \in \mathbb{R}^N$ if and only if $S = [N]$ and all expected total phases
$\delta_i + \varrho_i + \eta_i$ agree pairwise modulo $2\pi$. -/
theorem isGlobalMax_expectedGain_iff_of_gaussian {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {X : Fin N → Ω → ℝ} {ϱ γ η : Fin N → ℝ} (S : Finset (Fin N))
    (δ : Fin N → ℝ) (hX : ∀ i, HasLaw (X i) (gaussianReal (ϱ i) (γ i).toNNReal) P)
    (hind : iIndepFun X P) (hγ : ∀ i, 0 ≤ γ i) :
    (∀ (S' : Finset (Fin N)) (δ' : Fin N → ℝ),
        ∫ ω, randomBeamformingGain S' δ' (fun i ω ↦ wrapTwoPi (X i ω)) η ω ∂P ≤
          ∫ ω, randomBeamformingGain S δ (fun i ω ↦ wrapTwoPi (X i ω)) η ω ∂P) ↔
      S = Finset.univ ∧
        ∀ i j : Fin N,
          ((δ i + ϱ i + η i : ℝ) : AddCircle (2 * π)) =
            ((δ j + ϱ j + η j : ℝ) : AddCircle (2 * π)) := by
  constructor
  · intro hmax
    have hge_univ :
        expectedGainClosedForm γ Finset.univ ≤
          ∫ ω, randomBeamformingGain S δ (fun i ω ↦ wrapTwoPi (X i ω)) η ω ∂P := by
      have h1 := hmax Finset.univ (nominalPhase ϱ η)
      rwa [← nominalBeamformingGain_def,
        integral_nominalBeamformingGain_eq_of_gaussian Finset.univ hX hind hγ] at h1
    have hle_S :
        ∫ ω, randomBeamformingGain S δ (fun i ω ↦ wrapTwoPi (X i ω)) η ω ∂P ≤
          expectedGainClosedForm γ S := by
      rw [integral_randomBeamformingGain_eq_of_gaussian S δ hX hind hγ, expectedGainClosedForm_def]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.cos_le_one _)
    have hS_univ : S = Finset.univ := by
      by_contra hne
      have hlt := expectedGainClosedForm_lt_univ_of_ne_univ γ hne
      linarith
    refine ⟨hS_univ, fun i j ↦ ?_⟩
    by_cases hij : i = j
    · rw [hij]
    · have heq :
          ∫ ω, randomBeamformingGain Finset.univ δ (fun k ω ↦ wrapTwoPi (X k ω)) η ω ∂P =
            expectedGainClosedForm γ Finset.univ := by
        have hle_univ := hS_univ ▸ hle_S
        have hge := hS_univ ▸ hge_univ
        linarith
      rw [integral_randomBeamformingGain_eq_of_gaussian Finset.univ δ hX hind hγ,
        expectedGainClosedForm_def] at heq
      have hsum_eq :
          ∑ a ∈ (Finset.univ : Finset (Fin N)),
              ∑ b ∈ (Finset.univ : Finset (Fin N)).erase a,
                √(Real.exp (-γ a) * Real.exp (-γ b)) *
                  Real.cos ((δ a + ϱ a + η a) - (δ b + ϱ b + η b)) =
            ∑ a ∈ (Finset.univ : Finset (Fin N)),
              ∑ b ∈ (Finset.univ : Finset (Fin N)).erase a,
                √(Real.exp (-γ a) * Real.exp (-γ b)) := by
        linarith
      have hrow :
          ∀ a ∈ (Finset.univ : Finset (Fin N)),
            ∑ b ∈ (Finset.univ : Finset (Fin N)).erase a,
                √(Real.exp (-γ a) * Real.exp (-γ b)) *
                  Real.cos ((δ a + ϱ a + η a) - (δ b + ϱ b + η b)) =
              ∑ b ∈ (Finset.univ : Finset (Fin N)).erase a,
                √(Real.exp (-γ a) * Real.exp (-γ b)) :=
        (Finset.sum_eq_sum_iff_of_le fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.cos_le_one _)).1 hsum_eq
      have hcol :
          ∀ b ∈ (Finset.univ : Finset (Fin N)).erase i,
            √(Real.exp (-γ i) * Real.exp (-γ b)) *
                Real.cos ((δ i + ϱ i + η i) - (δ b + ϱ b + η b)) =
              √(Real.exp (-γ i) * Real.exp (-γ b)) :=
        (Finset.sum_eq_sum_iff_of_le fun b _ ↦
          mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.cos_le_one _)).1
          (hrow i (Finset.mem_univ i))
      have hij_mem : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      have hterm := hcol j hij_mem
      have hpos : 0 < √(Real.exp (-γ i) * Real.exp (-γ j)) :=
        Real.sqrt_pos.mpr (mul_pos (Real.exp_pos _) (Real.exp_pos _))
      have hcos : Real.cos ((δ i + ϱ i + η i) - (δ j + ϱ j + η j)) = 1 :=
        mul_left_cancel₀ hpos.ne' (by rw [hterm, mul_one])
      exact cos_sub_eq_one_iff_coe_addCircle_eq.1 hcos
  · rintro ⟨rfl, halign⟩ S' δ'
    have hEq :
        ∫ ω, randomBeamformingGain Finset.univ δ (fun i ω ↦ wrapTwoPi (X i ω)) η ω ∂P =
          ∫ ω, nominalBeamformingGain Finset.univ ϱ (fun i ω ↦ wrapTwoPi (X i ω)) η ω ∂P := by
      rw [integral_randomBeamformingGain_eq_of_gaussian Finset.univ δ hX hind hγ,
        integral_nominalBeamformingGain_eq_of_gaussian Finset.univ hX hind hγ,
        expectedGainClosedForm_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cos_sub_eq_one_iff_coe_addCircle_eq.2 (halign i j), mul_one]
    rw [hEq]
    exact integral_randomBeamformingGain_le_nominal_univ_of_gaussian S' δ' hX hind hγ

/-- **Proposition 2 (if-and-only-if characterization, 3D Gaussian localization model)**:
In the 3D Gaussian localization model, a pair $(S, \delta)$ maximizes
$\mathbb{E}[G(S, \delta)]$ over all $S' \subseteq [N]$ and $\delta' \in \mathbb{R}^N$ if and
only if $S = [N]$ and all expected total phases $\delta_i + \varrho_i + \eta_i$ agree pairwise
modulo $2\pi$. -/
theorem isGlobalMax_expectedGain_iff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {r : Fin N → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : Fin N → EuclideanSpace ℝ (Fin 3)} {covMat : Fin N → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : Fin N → ℝ)
    (S : Finset (Fin N)) (δ : Fin N → ℝ)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    (∀ (S' : Finset (Fin N)) (δ' : Fin N → ℝ),
        ∫ ω, randomBeamformingGain S' δ' (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P ≤
          ∫ ω, randomBeamformingGain S δ (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P) ↔
      S = Finset.univ ∧
        ∀ i j : Fin N,
          ((δ i + unwrappedPhaseMean r_c lam_c (μ i) + η i : ℝ) : AddCircle (2 * π)) =
            ((δ j + unwrappedPhaseMean r_c lam_c (μ j) + η j : ℝ) : AddCircle (2 * π)) := by
  rcases hasLaw_unwrappedPhaseOffset_family hr hind hcov hrc hlam with ⟨hX, hindX, hγ, hphase⟩
  simp_rw [hphase]
  exact isGlobalMax_expectedGain_iff_of_gaussian S δ hX hindX hγ

/-- **Proposition 2 (constrained to $\delta \in [0, 2\pi)^N$, 3D Gaussian localization model)**:
A pair $(S, \delta)$ solves Equation (4) (`problem_statement_conf.tex:17-19`) over
$S' \subseteq [N]$ and $\delta' \in [0, 2\pi)^N$ if and only if $S = [N]$,
$\delta \in [0, 2\pi)^N$, and all expected total phases $\delta_i + \varrho_i + \eta_i$ agree
pairwise modulo $2\pi$. -/
theorem isGlobalMax_expectedGain_mem_Ico_iff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {r : Fin N → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : Fin N → EuclideanSpace ℝ (Fin 3)} {covMat : Fin N → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : Fin N → ℝ)
    (S : Finset (Fin N)) (δ : Fin N → ℝ)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    ((∀ i, δ i ∈ Set.Ico 0 (2 * π)) ∧
      ∀ (S' : Finset (Fin N)) (δ' : Fin N → ℝ),
        (∀ i, δ' i ∈ Set.Ico 0 (2 * π)) →
        ∫ ω, randomBeamformingGain S' δ' (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P ≤
          ∫ ω, randomBeamformingGain S δ (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P) ↔
      S = Finset.univ ∧ (∀ i, δ i ∈ Set.Ico 0 (2 * π)) ∧
        ∀ i j : Fin N,
          ((δ i + unwrappedPhaseMean r_c lam_c (μ i) + η i : ℝ) : AddCircle (2 * π)) =
            ((δ j + unwrappedPhaseMean r_c lam_c (μ j) + η j : ℝ) : AddCircle (2 * π)) := by
  have hiff := isGlobalMax_expectedGain_iff η S δ hr hind hcov hrc hlam
  constructor
  · rintro ⟨hδ, hmax⟩
    have hall :
        ∀ (S' : Finset (Fin N)) (δ' : Fin N → ℝ),
          ∫ ω, randomBeamformingGain S' δ' (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P ≤
            ∫ ω, randomBeamformingGain S δ (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P := by
      intro S' δ'
      have hwrap :
          (fun ω ↦ randomBeamformingGain S' (fun i ↦ wrapTwoPi (δ' i))
              (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω) =
            fun ω ↦ randomBeamformingGain S' δ'
              (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω :=
        funext fun ω ↦ randomBeamformingGain_wrapTwoPi_eq S' δ' _ η ω
      rw [← hwrap]
      exact hmax S' (fun i ↦ wrapTwoPi (δ' i)) fun i ↦ wrapTwoPi_mem_Ico (δ' i)
    rcases hiff.mp hall with ⟨hS, halign⟩
    exact ⟨hS, hδ, halign⟩
  · rintro ⟨hS, hδ, halign⟩
    exact ⟨hδ, fun S' δ' _ ↦ hiff.mpr ⟨hS, halign⟩ S' δ'⟩

/-- **Proposition 2 (`arXiv:2003.12637v2` exact specialization)**:
With two-term phases ($\eta = 0$), unit client direction $\|r_c\| = 1$, and wavelength
$\lambda_c = C / f_c$, a pair $(S, \delta)$ solves Equation (4) over $S' \subseteq [N]$ and
$\delta' \in [0, 2\pi)^N$ if and only if $S = [N]$, $\delta \in [0, 2\pi)^N$, and
$((\delta_i + \mathbb{E}[\eta_i^{\mathrm{geo}}]) - (\delta_j + \mathbb{E}[\eta_j^{\mathrm{geo}}]))
\bmod 2\pi = 0$ for all $i, j \in [N]$ (Equation (8), `dist_of_phi_conf.tex:22-27`). -/
theorem isGlobalMax_expectedGain_iff_v2 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {r : Fin N → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : Fin N → EuclideanSpace ℝ (Fin 3)} {covMat : Fin N → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {C f_c : ℝ}
    (S : Finset (Fin N)) (δ : Fin N → ℝ)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : ‖r_c‖ = 1) (hC : C ≠ 0) (hfc : f_c ≠ 0) :
    ((∀ i, δ i ∈ Set.Ico 0 (2 * π)) ∧
      ∀ (S' : Finset (Fin N)) (δ' : Fin N → ℝ),
        (∀ i, δ' i ∈ Set.Ico 0 (2 * π)) →
        ∫ ω, randomBeamformingGain S' δ'
            (fun i ω ↦ unwrappedPhaseOffset r_c (C / f_c) (r i ω)) 0 ω ∂P ≤
          ∫ ω, randomBeamformingGain S δ
            (fun i ω ↦ unwrappedPhaseOffset r_c (C / f_c) (r i ω)) 0 ω ∂P) ↔
      S = Finset.univ ∧ (∀ i, δ i ∈ Set.Ico 0 (2 * π)) ∧
        ∀ i j : Fin N,
          wrapTwoPi ((δ i + ∫ ω, unwrappedPhaseOffset r_c (C / f_c) (r i ω) ∂P) -
            (δ j + ∫ ω, unwrappedPhaseOffset r_c (C / f_c) (r j ω) ∂P)) = 0 := by
  have hrc_ne : r_c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hrc
    exact zero_ne_one hrc
  have hlam_ne : C / f_c ≠ 0 := div_ne_zero hC hfc
  have hbase := isGlobalMax_expectedGain_mem_Ico_iff (η := 0) S δ hr hind hcov hrc_ne hlam_ne
  have hgain_eq :
      ∀ (T : Finset (Fin N)) (φ : Fin N → ℝ),
        (fun ω ↦ randomBeamformingGain T φ
            (fun i ω ↦ unwrappedPhaseOffset r_c (C / f_c) (r i ω)) 0 ω) =
          fun ω ↦ randomBeamformingGain T φ
            (fun i ω ↦ phaseOffset r_c (C / f_c) (r i ω)) 0 ω :=
    fun T φ ↦ funext fun ω ↦
      (randomBeamformingGain_phaseOffset_eq_unwrapped T φ r_c (C / f_c) r 0 ω).symm
  have hmean_eq :
      ∀ i : Fin N,
        ∫ ω, unwrappedPhaseOffset r_c (C / f_c) (r i ω) ∂P =
          unwrappedPhaseMean r_c (C / f_c) (μ i) :=
    fun i ↦ integral_unwrappedPhaseOffset_eq (hr i) (hcov i) hrc_ne hlam_ne
  simp_rw [hgain_eq, hmean_eq, wrapTwoPi_sub_eq_zero_iff]
  simpa only [Pi.zero_apply, add_zero] using hbase

private noncomputable def erratumClient : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]

private noncomputable def erratumMean : Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0 => (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-(π / 2), 0, 0]
  | 1 => 0

private noncomputable def erratumCov : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.diagonal ![4, 0, 0]
  | 1 => 0

private noncomputable def erratumMeasure : Measure (Fin 2 → EuclideanSpace ℝ (Fin 3)) :=
  Measure.pi fun i ↦ multivariateGaussian (erratumMean i) (erratumCov i)

private lemma erratumClient_norm_sq : ‖erratumClient‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [erratumClient, Fin.sum_univ_three]

private lemma erratumClient_norm : ‖erratumClient‖ = 1 := by
  have hsq : ‖erratumClient‖ ^ 2 = 1 ^ 2 := by simpa using erratumClient_norm_sq
  nlinarith [norm_nonneg erratumClient]

private lemma erratumClient_ne_zero : erratumClient ≠ 0 := by
  intro h
  have hn := erratumClient_norm
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

private lemma erratumCov_posSemidef (i : Fin 2) : (erratumCov i).PosSemidef := by
  fin_cases i
  · dsimp only [erratumCov]
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    fin_cases k <;> norm_num
  · simp [erratumCov, Matrix.PosSemidef.zero]

private lemma erratum_effectiveError_zero :
    effectiveError erratumClient (2 * π) (erratumCov 0) = 4 := by
  rw [effectiveError_apply, erratumClient_norm, one_pow, one_mul]
  have hdot : erratumClient.ofLp ⬝ᵥ erratumCov 0 *ᵥ erratumClient.ofLp = 4 := by
    simp [erratumClient, erratumCov, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
  rw [hdot]
  have h2pi : (2 * π) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_pos two_pos pi_pos).ne'
  field_simp [h2pi]
  ring

private lemma erratum_effectiveError_one :
    effectiveError erratumClient (2 * π) (erratumCov 1) = 0 := by
  rw [effectiveError_apply, erratumCov]
  simp

private lemma erratum_unwrappedPhaseMean_zero :
    unwrappedPhaseMean erratumClient (2 * π) (erratumMean 0) = π / 2 := by
  rw [unwrappedPhaseMean_apply, erratumClient_norm, inv_one, one_smul]
  have hinner : ⟪erratumMean 0, erratumClient⟫_ℝ = -(π / 2) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [erratumMean, erratumClient, dotProduct, Fin.sum_univ_three]
  rw [hinner]
  have h2pi : 2 * π ≠ 0 := (mul_pos two_pos pi_pos).ne'
  field_simp [h2pi]

private lemma erratum_unwrappedPhaseMean_one :
    unwrappedPhaseMean erratumClient (2 * π) (erratumMean 1) = 0 := by
  rw [unwrappedPhaseMean_apply, erratumMean, inner_zero_left, mul_zero]

private lemma wrappedNormalPDFReal_four_ge (x : ℝ) :
    0.7 ≤ TauCeti.Probability.wrappedNormalPDFReal ((π / 2 : ℝ) : AddCircle (2 * π)) 4 x := by
  have hsum :=
    (TauCeti.Probability.hasSumUniformly_wrappedNormalPDFReal_coe (v := (4 : ℝ≥0))
      (by norm_num) (π / 2)).hasSum (x := x)
  let f : ℕ → ℝ := fun n ↦
    2 * Real.exp (-((n + 1 : ℝ) ^ 2 * (4 : ℝ≥0) / 2)) * Real.cos ((n + 1 : ℝ) * (x - π / 2))
  let u : ℕ → ℝ := fun n ↦ (2 * Real.exp (-2)) * (Real.exp (-4)) ^ n
  have hexp_neg2 : Real.exp (-2) ≤ 0.1369 := by
    have h1 : Real.exp (-1) < 0.3679 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
    have h2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos (-1)]
  have hexp_neg4 : Real.exp (-4) ≤ 0.0188 := by
    have h4 : Real.exp (-4) = Real.exp (-2) * Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    rw [h4]
    nlinarith [Real.exp_pos (-2)]
  have hu_sum : Summable u :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left _
  have hle_u : ∀ n : ℕ, |f n| ≤ u n := fun n ↦ by
    dsimp [f, u]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      2 * Real.exp (-((n + 1 : ℝ) ^ 2 * ((4 : ℝ≥0) : ℝ) / 2)) *
          |Real.cos ((n + 1 : ℝ) * (x - π / 2))|
        ≤ 2 * Real.exp (-((n + 1 : ℝ) ^ 2 * 4 / 2)) * 1 := by
          gcongr
          · simp
          · exact Real.abs_cos_le_one _
      _ = 2 * Real.exp (-2 * (n + 1 : ℝ) ^ 2) := by
          rw [mul_one]
          congr 2
          ring
      _ ≤ 2 * Real.exp (-2 - 4 * (n : ℝ)) := by
          gcongr 2 * Real.exp ?_
          have hn2 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
          linarith
      _ = 2 * Real.exp (-2) * Real.exp (-4) ^ n := by
          have hpow : Real.exp (-4) ^ n = Real.exp (-(4 * (n : ℝ))) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
          rw [hpow, mul_assoc, ← Real.exp_add]
          congr 2
  have habs_tsum :
      |TauCeti.Probability.wrappedNormalPDFReal ((π / 2 : ℝ) : AddCircle (2 * π)) 4 x - 1| ≤
        ∑' n, u n := by
    rw [← hsum.tsum_eq]
    have hf_abs_sum : Summable (fun n ↦ |f n|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle_u hu_sum
    have hnorm := norm_tsum_le_tsum_norm (f := f)
      (by simpa only [Real.norm_eq_abs] using hf_abs_sum)
    simp only [Real.norm_eq_abs] at hnorm
    exact hnorm.trans (hf_abs_sum.tsum_le_tsum hle_u hu_sum)
  have hu_val : ∑' n, u n = (2 * Real.exp (-2)) / (1 - Real.exp (-4)) := by
    dsimp [u]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith), div_eq_mul_inv]
  have hu_le : ∑' n, u n ≤ 0.3 := by
    rw [hu_val, div_le_iff₀ (by linarith)]
    linarith
  have hbd := (abs_le.mp (habs_tsum.trans hu_le)).1
  linarith

private lemma integral_erratum_zeta_zero_mem_Ioo :
    ∫ ω, phaseOffset erratumClient (2 * π) (ω 0) ∂erratumMeasure ∈
      Set.Ioo (0.525 * π) (1.475 * π) := by
  have : IsProbabilityMeasure erratumMeasure := by
    change IsProbabilityMeasure
      (Measure.pi fun i ↦ multivariateGaussian (erratumMean i) (erratumCov i))
    infer_instance
  have hr0 :
      HasLaw (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦ ω 0)
        (multivariateGaussian (erratumMean 0) (erratumCov 0)) erratumMeasure :=
    (measurePreserving_eval
      (fun i ↦ multivariateGaussian (erratumMean i) (erratumCov i)) 0).hasLaw
  have hX0 :
      HasLaw (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦
          unwrappedPhaseOffset erratumClient (2 * π) (ω 0))
        (gaussianReal (π / 2) 4) erratumMeasure := by
    have hraw := hasLaw_unwrappedPhaseOffset hr0 (erratumCov_posSemidef 0)
      erratumClient_ne_zero (mul_pos two_pos pi_pos).ne'
    rw [erratum_unwrappedPhaseMean_zero, erratum_effectiveError_zero] at hraw
    simpa only [Real.toNNReal_ofNat] using hraw
  let g : ℝ → ℝ := fun y ↦
    (2 * π)⁻¹ * TauCeti.Probability.wrappedNormalPDFReal ((π / 2 : ℝ) : AddCircle (2 * π)) 4 y
  have hmap_eq :
      erratumMeasure.map (fun ω ↦ phaseOffset erratumClient (2 * π) (ω 0)) =
        (volume.restrict (Set.Ico 0 (2 * π))).withDensity fun y ↦ ENNReal.ofReal (g y) := by
    have hphase :
        (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦ phaseOffset erratumClient (2 * π) (ω 0)) =
          wrapTwoPi ∘ fun ω ↦ unwrappedPhaseOffset erratumClient (2 * π) (ω 0) := by
      ext ω; exact phaseOffset_apply erratumClient (2 * π) (ω 0)
    have hmapX :
        erratumMeasure.map (fun ω ↦ unwrappedPhaseOffset erratumClient (2 * π) (ω 0)) =
          volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal (π / 2) 4 x) := by
      rw [hX0.map_eq, gaussianReal_of_var_ne_zero _ (by norm_num)]
      rfl
    rw [hphase, ← AEMeasurable.map_map_of_aemeasurable measurable_wrapTwoPi.aemeasurable
      hX0.aemeasurable, hmapX]
    have hwrapped := map_wrapTwoPi_withDensity (measurable_gaussianPDFReal (π / 2) 4)
      (gaussianPDFReal_nonneg (π / 2) 4) (integrable_gaussianPDFReal (π / 2) 4)
    rw [hwrapped]
    congr 1
    ext y
    rw [wrappedPDF_gaussianPDFReal]
  have hg_cont : Continuous g := by
    have hmk : Continuous (fun y : ℝ ↦ (y : AddCircle (2 * π))) :=
      continuous_quotient_mk'
    exact continuous_const.mul
      ((TauCeti.Probability.continuous_wrappedNormalPDFReal _ _).comp hmk)
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦
    mul_nonneg (inv_nonneg.mpr (mul_pos two_pos pi_pos).le)
      (TauCeti.Probability.wrappedNormalPDFReal_nonneg _ _ _)
  have hg_ge : ∀ y, (2 * π)⁻¹ * 0.7 ≤ g y := fun y ↦
    mul_le_mul_of_nonneg_left (wrappedNormalPDFReal_four_ge y)
      (inv_nonneg.mpr (mul_pos two_pos pi_pos).le)
  have hmeas_zeta :
      AEMeasurable (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦
        phaseOffset erratumClient (2 * π) (ω 0)) erratumMeasure := by
    have hfun :
        (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦ phaseOffset erratumClient (2 * π) (ω 0)) =
          wrapTwoPi ∘ fun ω ↦ unwrappedPhaseOffset erratumClient (2 * π) (ω 0) := by
      ext ω; exact phaseOffset_apply erratumClient (2 * π) (ω 0)
    rw [hfun]
    exact measurable_wrapTwoPi.comp_aemeasurable hX0.aemeasurable
  have hint_g_Icc : IntegrableOn g (Set.Icc 0 (2 * π)) volume :=
    hg_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hint_yg_Icc : IntegrableOn (fun y ↦ g y * y) (Set.Icc 0 (2 * π)) volume :=
    (hg_cont.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  have hint_const_yg_Icc :
      IntegrableOn (fun y ↦ ((2 * π)⁻¹ * 0.7) * y) (Set.Icc 0 (2 * π)) volume :=
    (continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  have hint_const_2piy_Icc :
      IntegrableOn (fun y ↦ ((2 * π)⁻¹ * 0.7) * (2 * π - y)) (Set.Icc 0 (2 * π)) volume :=
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hint_g_2piy_Icc :
      IntegrableOn (fun y ↦ g y * (2 * π - y)) (Set.Icc 0 (2 * π)) volume :=
    (hg_cont.mul (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hIco_eq_Ioc :
      ∀ φ : ℝ → ℝ, ∫ y in Set.Ico 0 (2 * π), φ y = ∫ y in (0 : ℝ)..(2 * π), φ y :=
    fun φ ↦ by
      rw [integral_Ico_eq_integral_Ioc,
        intervalIntegral.integral_of_le (mul_pos two_pos pi_pos).le]
  have hint_zeta_eq :
      ∫ ω, phaseOffset erratumClient (2 * π) (ω 0) ∂erratumMeasure =
        ∫ y in (0 : ℝ)..(2 * π), g y * y := by
    have hmap1 :
        ∫ ω, phaseOffset erratumClient (2 * π) (ω 0) ∂erratumMeasure =
          ∫ y, y ∂(erratumMeasure.map fun ω ↦ phaseOffset erratumClient (2 * π) (ω 0)) :=
      (integral_map hmeas_zeta continuous_id.aestronglyMeasurable).symm
    rw [hmap1, hmap_eq, integral_withDensity_eq_integral_toReal_smul
      hg_cont.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun y ↦ y)]
    simp_rw [ENNReal.toReal_ofReal (hg_nonneg _), smul_eq_mul]
    exact hIco_eq_Ioc fun y ↦ g y * y
  have hg_integral_one : ∫ y in (0 : ℝ)..(2 * π), g y = 1 := by
    have hprob :
        ((volume.restrict (Set.Ico 0 (2 * π))).withDensity
            fun y ↦ ENNReal.ofReal (g y)) Set.univ = 1 := by
      rw [← hmap_eq, Measure.map_apply_of_aemeasurable hmeas_zeta MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
    have hlint :
        ∫⁻ y in Set.Ico 0 (2 * π), ENNReal.ofReal (g y) =
          ENNReal.ofReal (∫ y in Set.Ico 0 (2 * π), g y) :=
      (ofReal_integral_eq_lintegral_ofReal (hint_g_Icc.mono_set Set.Ico_subset_Icc_self)
        (Filter.Eventually.of_forall fun y ↦ hg_nonneg y)).symm
    rw [hlint, ENNReal.ofReal_eq_one] at hprob
    rw [← hIco_eq_Ioc g]
    exact hprob
  have h2pi_le : (0 : ℝ) ≤ 2 * π := (mul_pos two_pos pi_pos).le
  have hlow : 0.7 * π ≤ ∫ y in (0 : ℝ)..(2 * π), g y * y := by
    have hle :
        ∫ y in (0 : ℝ)..(2 * π), ((2 * π)⁻¹ * 0.7) * y ≤
          ∫ y in (0 : ℝ)..(2 * π), g y * y := by
      refine intervalIntegral.integral_mono_on h2pi_le
        ((intervalIntegrable_iff_integrableOn_Icc_of_le h2pi_le).mpr hint_const_yg_Icc)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le h2pi_le).mpr hint_yg_Icc) fun y hy ↦ ?_
      exact mul_le_mul_of_nonneg_right (hg_ge y) hy.1
    have hval : ∫ y in (0 : ℝ)..(2 * π), ((2 * π)⁻¹ * 0.7) * y = 0.7 * π := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      have h2pi : 2 * π ≠ 0 := (mul_pos two_pos pi_pos).ne'
      field_simp [h2pi]
      ring
    linarith
  have hup : ∫ y in (0 : ℝ)..(2 * π), g y * y ≤ 1.3 * π := by
    have hle :
        ∫ y in (0 : ℝ)..(2 * π), ((2 * π)⁻¹ * 0.7) * (2 * π - y) ≤
          ∫ y in (0 : ℝ)..(2 * π), g y * (2 * π - y) := by
      refine intervalIntegral.integral_mono_on h2pi_le
        ((intervalIntegrable_iff_integrableOn_Icc_of_le h2pi_le).mpr hint_const_2piy_Icc)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le h2pi_le).mpr hint_g_2piy_Icc)
        fun y hy ↦ ?_
      exact mul_le_mul_of_nonneg_right (hg_ge y) (sub_nonneg.mpr hy.2)
    have hval1 : ∫ y in (0 : ℝ)..(2 * π), ((2 * π)⁻¹ * 0.7) * (2 * π - y) = 0.7 * π := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const
          (Continuous.intervalIntegrable (u := fun x : ℝ ↦ x) (by fun_prop) 0 (2 * π)),
        intervalIntegral.integral_const, integral_id]
      have h2pi : 2 * π ≠ 0 := (mul_pos two_pos pi_pos).ne'
      simp only [sub_zero, smul_eq_mul]
      field_simp [h2pi]
      ring
    have hval2 :
        ∫ y in (0 : ℝ)..(2 * π), g y * (2 * π - y) =
          2 * π - ∫ y in (0 : ℝ)..(2 * π), g y * y := by
      have hsub :
          (fun y ↦ g y * (2 * π - y)) = fun y ↦ 2 * π * g y - g y * y := by
        ext y; ring
      rw [hsub, intervalIntegral.integral_sub
          (((intervalIntegrable_iff_integrableOn_Icc_of_le h2pi_le).mpr hint_g_Icc).const_mul _)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le h2pi_le).mpr hint_yg_Icc),
        intervalIntegral.integral_const_mul, hg_integral_one, mul_one]
    linarith
  rw [hint_zeta_eq]
  refine ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

private lemma integral_erratum_zeta_one_eq_zero :
    ∫ ω, phaseOffset erratumClient (2 * π) (ω 1) ∂erratumMeasure = 0 := by
  have : IsProbabilityMeasure erratumMeasure := by
    change IsProbabilityMeasure
      (Measure.pi fun i ↦ multivariateGaussian (erratumMean i) (erratumCov i))
    infer_instance
  have hr1 :
      HasLaw (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦ ω 1)
        (multivariateGaussian (erratumMean 1) (erratumCov 1)) erratumMeasure :=
    (measurePreserving_eval
      (fun i ↦ multivariateGaussian (erratumMean i) (erratumCov i)) 1).hasLaw
  have hX1 :
      HasLaw (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦
          unwrappedPhaseOffset erratumClient (2 * π) (ω 1))
        (gaussianReal 0 0) erratumMeasure := by
    have hraw := hasLaw_unwrappedPhaseOffset hr1 (erratumCov_posSemidef 1)
      erratumClient_ne_zero (mul_pos two_pos pi_pos).ne'
    rw [erratum_unwrappedPhaseMean_one, erratum_effectiveError_one, Real.toNNReal_zero] at hraw
    exact hraw
  have hfun :
      (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 3) ↦ phaseOffset erratumClient (2 * π) (ω 1)) =
        fun ω ↦ wrapTwoPi (unwrappedPhaseOffset erratumClient (2 * π) (ω 1)) := by
    ext ω; exact phaseOffset_apply erratumClient (2 * π) (ω 1)
  rw [hfun, ← integral_map hX1.aemeasurable measurable_wrapTwoPi.aestronglyMeasurable,
    hX1.map_eq, gaussianReal_zero_var, integral_dirac wrapTwoPi 0, wrapTwoPi_zero]

/-- **Wrapped-Mean Suboptimality Remark (`literalNominalPhase`)**: On an explicit 2-agent 3D
Gaussian localization model satisfying all standing assumptions ($\Sigma_i \succeq 0$,
$r_c \ne 0$, $\lambda_c \ne 0$, independent $r_i \sim \mathcal{N}(\mu_i, \Sigma_i)$, with
$\varrho_0 = \pi / 2$, $\gamma_0 = 4$, $\varrho_1 = 0$, $\gamma_1 = 0$, $\eta = 0$), replacing
the unwrapped mean $\varrho_i = \mathbb{E}[\overline{\zeta}_i]$ by the linear expectation of the
modulo-$2\pi$ wrapped phase `literalNominalPhase P ζ η`:
1. satisfies $\mathbb{E}[\zeta_0] \in (0.525\pi, 1.475\pi)$ and $\mathbb{E}[\zeta_1] = 0$;
2. strictly fails to maximize expected beamforming gain in Equation (4) (both directly and after
   wrapping modulo $2\pi$ into $[0, 2\pi)^2$); and
3. fails to give agent $0$ a mean-zero wrapped normal total phase law on $\mathrm{AddCircle}(2\pi)$.
-/
theorem exists_literalNominalPhase_strict_suboptimal :
    ∃ (P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 3))) (_ : IsProbabilityMeasure P)
      (r : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3))
      (μ : Fin 2 → EuclideanSpace ℝ (Fin 3)) (covMat : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (r_c : EuclideanSpace ℝ (Fin 3)) (lam_c : ℝ) (η : Fin 2 → ℝ),
      (∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P) ∧
      iIndepFun r P ∧ (∀ i, (covMat i).PosSemidef) ∧ r_c ≠ 0 ∧ lam_c ≠ 0 ∧
      effectiveError r_c lam_c (covMat 0) = 4 ∧
      effectiveError r_c lam_c (covMat 1) = 0 ∧
      unwrappedPhaseMean r_c lam_c (μ 0) = π / 2 ∧
      unwrappedPhaseMean r_c lam_c (μ 1) = 0 ∧
      (∫ ω, phaseOffset r_c lam_c (r 0 ω) ∂P) ∈ Set.Ioo (0.525 * π) (1.475 * π) ∧
      (∫ ω, phaseOffset r_c lam_c (r 1 ω) ∂P) = 0 ∧
      (∫ ω, randomBeamformingGain Finset.univ
          (literalNominalPhase P (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η)
          (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P <
        ∫ ω, nominalBeamformingGain Finset.univ (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
          (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P) ∧
      (∫ ω, randomBeamformingGain Finset.univ
          (fun i ↦ wrapTwoPi
            (literalNominalPhase P (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η i))
          (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P <
        ∫ ω, nominalBeamformingGain Finset.univ (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
          (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P) ∧
      ¬ HasLaw
          (fun ω ↦ ((totalPhase
            (literalNominalPhase P (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η)
            (fun i ↦ phaseOffset r_c lam_c (r i ω)) η 0 : ℝ) : AddCircle (2 * π)))
          (TauCeti.Probability.wrappedNormalMeasure 0
            (effectiveError r_c lam_c (covMat 0)).toNNReal) P := by
  have hP_erratum : IsProbabilityMeasure erratumMeasure := by
    change IsProbabilityMeasure
      (Measure.pi fun i ↦ multivariateGaussian (erratumMean i) (erratumCov i))
    infer_instance
  let P := erratumMeasure
  have hP : IsProbabilityMeasure P := hP_erratum
  let r : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) :=
    fun i ω ↦ ω i
  let η : Fin 2 → ℝ := 0
  let ζ : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 3)) → ℝ :=
    fun i ω ↦ phaseOffset erratumClient (2 * π) (r i ω)
  let ϱ : Fin 2 → ℝ := fun i ↦ unwrappedPhaseMean erratumClient (2 * π) (erratumMean i)
  have hr : ∀ i, HasLaw (r i) (multivariateGaussian (erratumMean i) (erratumCov i)) P :=
    fun i ↦ (measurePreserving_eval
      (fun j ↦ multivariateGaussian (erratumMean j) (erratumCov j)) i).hasLaw
  have hind : iIndepFun r P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlam : (2 * π : ℝ) ≠ 0 := (mul_pos two_pos pi_pos).ne'
  have hζ0 := integral_erratum_zeta_zero_mem_Ioo
  have hζ1 := integral_erratum_zeta_one_eq_zero
  have hdiff_mem : (∫ ω, ζ 0 ω ∂P) - π / 2 ∈ Set.Ioo 0 π := by
    refine ⟨by linarith [hζ0.1, pi_pos], by linarith [hζ0.2, pi_pos]⟩
  have hcos_lt : Real.cos ((∫ ω, ζ 0 ω ∂P) - π / 2) < 1 := by
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hdiff_mem.1.le, hdiff_mem.2.le⟩
      hdiff_mem.1
    simpa [Real.cos_zero] using hlt
  have hsubopt :
      ∫ ω, randomBeamformingGain Finset.univ (literalNominalPhase P ζ η) ζ η ω ∂P <
        ∫ ω, nominalBeamformingGain Finset.univ ϱ ζ η ω ∂P := by
    rw [integral_randomBeamformingGain_eq η Finset.univ (literalNominalPhase P ζ η) hr hind
        erratumCov_posSemidef erratumClient_ne_zero hlam,
      integral_nominalBeamformingGain_eq η Finset.univ hr hind
        erratumCov_posSemidef erratumClient_ne_zero hlam,
      expectedGainClosedForm_def]
    have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    dsimp only [η]
    simp only [Fin.sum_univ_two, herase0, herase1, Finset.sum_singleton, Fin.isValue,
      erratum_effectiveError_zero, erratum_effectiveError_one,
      erratum_unwrappedPhaseMean_zero, erratum_unwrappedPhaseMean_one,
      literalNominalPhase_apply, Pi.zero_apply, add_zero, neg_zero]
    have h0_eq :
        (-(∫ ω, ζ 0 ω ∂P) + π / 2) - -(∫ ω, ζ 1 ω ∂P) =
          -((∫ ω, ζ 0 ω ∂P) - π / 2) := by
      rw [hζ1]
      ring
    have h1_eq :
        -(∫ ω, ζ 1 ω ∂P) - (-(∫ ω, ζ 0 ω ∂P) + π / 2) =
          (∫ ω, ζ 0 ω ∂P) - π / 2 := by
      rw [hζ1]
      ring
    have hcos_eq1 :
        Real.cos ((-(∫ ω, ζ 0 ω ∂P) + π / 2) - -(∫ ω, ζ 1 ω ∂P)) =
          Real.cos ((∫ ω, ζ 0 ω ∂P) - π / 2) := by
      rw [h0_eq, Real.cos_neg]
    have hcos_eq2 :
        Real.cos (-(∫ ω, ζ 1 ω ∂P) - (-(∫ ω, ζ 0 ω ∂P) + π / 2)) =
          Real.cos ((∫ ω, ζ 0 ω ∂P) - π / 2) := by
      rw [h1_eq]
    have hpos : 0 < √(Real.exp (-4) * Real.exp 0) :=
      Real.sqrt_pos.mpr (mul_pos (Real.exp_pos _) (Real.exp_pos _))
    have hsqrt_comm : √(Real.exp 0 * Real.exp (-4)) = √(Real.exp (-4) * Real.exp 0) := by
      rw [mul_comm]
    nlinarith [hcos_lt, hcos_eq1, hcos_eq2, hpos, hsqrt_comm]
  have hsubopt_wrap :
      ∫ ω, randomBeamformingGain Finset.univ (fun i ↦ wrapTwoPi (literalNominalPhase P ζ η i))
          ζ η ω ∂P <
        ∫ ω, nominalBeamformingGain Finset.univ ϱ ζ η ω ∂P := by
    have heq :
        (fun ω ↦ randomBeamformingGain Finset.univ
            (fun i ↦ wrapTwoPi (literalNominalPhase P ζ η i)) ζ η ω) =
          fun ω ↦ randomBeamformingGain Finset.univ (literalNominalPhase P ζ η) ζ η ω := by
      ext ω
      exact randomBeamformingGain_wrapTwoPi_eq Finset.univ (literalNominalPhase P ζ η) ζ η ω
    rw [heq]
    exact hsubopt
  have hnot_law :
      ¬ HasLaw
          (fun ω ↦ ((totalPhase (literalNominalPhase P ζ η) (fun i ↦ ζ i ω) η 0 : ℝ) :
            AddCircle (2 * π)))
          (TauCeti.Probability.wrappedNormalMeasure 0
            (effectiveError erratumClient (2 * π) (erratumCov 0)).toNNReal) P := by
    intro hlaw
    have hX0 :
        HasLaw (fun ω ↦ unwrappedPhaseOffset erratumClient (2 * π) (r 0 ω))
          (gaussianReal (π / 2) 4) P := by
      have hraw := hasLaw_unwrappedPhaseOffset (hr 0) (erratumCov_posSemidef 0)
        erratumClient_ne_zero hlam
      rw [erratum_unwrappedPhaseMean_zero, erratum_effectiveError_zero] at hraw
      simpa only [Real.toNNReal_ofNat] using hraw
    have hactual :
        HasLaw
          (fun ω ↦ ((totalPhase (literalNominalPhase P ζ η) (fun i ↦ ζ i ω) η 0 : ℝ) :
            AddCircle (2 * π)))
          (TauCeti.Probability.wrappedNormalMeasure
            ((π / 2 - ∫ ω, ζ 0 ω ∂P : ℝ) : AddCircle (2 * π)) 4) P := by
      have hadd := hX0.coe_wrappedNormalMeasure.add_const_wrappedNormalMeasure
        ((-(∫ ω, ζ 0 ω ∂P) : ℝ) : AddCircle (2 * π))
      have hm :
          ((π / 2 : ℝ) : AddCircle (2 * π)) + ((-(∫ ω, ζ 0 ω ∂P) : ℝ) : AddCircle (2 * π)) =
            ((π / 2 - ∫ ω, ζ 0 ω ∂P : ℝ) : AddCircle (2 * π)) := by
        rw [← AddCircle.coe_add, sub_eq_add_neg]
      rw [hm] at hadd
      refine hadd.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [totalPhase_apply, literalNominalPhase_apply]
      dsimp only [ζ, η]
      rw [phaseOffset_apply, Pi.zero_apply, add_zero, add_zero, AddCircle.coe_add, coe_wrapTwoPi,
        add_comm]
    have hmeas_eq :
        TauCeti.Probability.wrappedNormalMeasure
            ((π / 2 - ∫ ω, ζ 0 ω ∂P : ℝ) : AddCircle (2 * π)) 4 =
          TauCeti.Probability.wrappedNormalMeasure 0 4 := by
      rw [← hactual.map_eq, hlaw.map_eq, erratum_effectiveError_zero]
      norm_num
    have hfour := congrArg (fun ν : Measure (AddCircle (2 * π)) ↦ ∫ θ, fourier 1 θ ∂ν) hmeas_eq
    simp only [TauCeti.Probability.integral_fourier_wrappedNormalMeasure] at hfour
    have hexp_ne : ((Real.exp (-((4 : ℝ≥0) : ℝ) * ((1 : ℤ) : ℝ) ^ 2 / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hfour1 :
        fourier (T := 2 * π) 1 ((π / 2 - ∫ ω, ζ 0 ω ∂P : ℝ) : AddCircle (2 * π)) =
          fourier (T := 2 * π) 1 (0 : AddCircle (2 * π)) :=
      mul_right_cancel₀ hexp_ne hfour
    have hre := congrArg (fun z : ℂ ↦ z.re) hfour1
    have h0_re : (fourier (T := 2 * π) 1 (0 : AddCircle (2 * π))).re = 1 := by
      simp
    have hx_re :
        (fourier (T := 2 * π) 1 ((π / 2 - ∫ ω, ζ 0 ω ∂P : ℝ) : AddCircle (2 * π))).re =
          Real.cos ((∫ ω, ζ 0 ω ∂P) - π / 2) := by
      rw [fourier_coe_apply]
      have harg :
          2 * ↑π * Complex.I * ↑(1 : ℤ) * ↑(π / 2 - ∫ ω, ζ 0 ω ∂P) / ↑(2 * π) =
            ((π / 2 - ∫ ω, ζ 0 ω ∂P : ℝ) : ℂ) * Complex.I := by
        have h2pi : (2 * (π : ℂ)) ≠ 0 :=
          mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne')
        push_cast
        field_simp [h2pi]
      rw [harg, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg, neg_sub]
    rw [hx_re, h0_re] at hre
    linarith [hcos_lt]
  exact ⟨P, hP, r, erratumMean, erratumCov, erratumClient, 2 * π, η, hr, hind,
    erratumCov_posSemidef, erratumClient_ne_zero, hlam,
    erratum_effectiveError_zero, erratum_effectiveError_one,
    erratum_unwrappedPhaseMean_zero, erratum_unwrappedPhaseMean_one,
    hζ0, hζ1, hsubopt, hsubopt_wrap, hnot_law⟩

end StochasticObjectiveAndErratum

end Papers.arxiv_2003_12637
