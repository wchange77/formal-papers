module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19992.ErratumForcing

import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Omitted Observer Initial-Data Hypotheses and $C^1$ Lifting Counterexamples

Formalizes the counterexamples showing that:
1. Even when all stated compatibility conditions (Equations (11a)–(11d)) hold, omitting
   $\hat{q}_0^{(i)} \in H^2(0, 1)$, left Neumann compatibility $\hat{q}_{0x}^{(i)}(0) =
   u_{0x}^{(i)}(0) - v_{0x}^{(i)}(0)$, or right Robin compatibility $\hat{q}_{0x}^{(i)}(1) =
   -l \hat{q}_0^{(i)}(1)$ prevents $H^2(0, 1) \cap C^1_t$ closed-loop solvability in Theorem
   4.3 (`:808`).
2. Mere $C^1(\mathbb{R}_{\ge 0})$ boundary signals (`:470`) do not yield $C^1([0, \infty); X)$
   lifted forcing in `trackingLiftedFL2` (`prop_4_1_c1_boundary_lifted_forcing_not_c1`).
-/

public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
namespace Papers.arxiv_2605_19992
open TauCeti (Wkp)

local instance instIsFiniteMeasureInterval01_ooe :
    IsFiniteMeasure (volume.restrict (interval01 : Set ℝ)) := ⟨by simp⟩

private lemma integral_mul_eq_scalarL2_inner_ooe {f g : ℝ → ℝ} {u v : ScalarL2}
    (hf : f =ᵐ[volume.restrict (interval01 : Set ℝ)] u)
    (hg : g =ᵐ[volume.restrict (interval01 : Set ℝ)] v) :
    (∫ t in (0 : ℝ)..1, f t * g t) = ⟪u, v⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae <| hf.mp <| hg.mono fun _ hgt hft ↦ by
    simp [hft, hgt, RCLike.inner_apply, mul_comm]

/-- Counterexample showing that the literal assumptions in Section 3.2 (`MAS_arxive_0515.tex:470-
481`) omit $\hat{q}_0^{(i)} \in H^2(0, 1)$: even with zero smooth initial/boundary data satisfying
all stated compatibility conditions (Equations (11a)–(11d)), $\hat{q}_0^{(i)}(x) = |x - 1/2| - 1/2$
lies outside $H^2(0, 1)$. -/
theorem theorem_4_2_omitted_obs_h2_counterexample :
    let qHat₀Fun : Fin 2 → ℝ → ℝ := fun _ x ↦ |x - 1 / 2| - 1 / 2
    SatisfiesCompatibilityConditions erratum3Params 0 0 qHat₀Fun 0 0 0 0 0 ∧
      ¬ MemH2 (toScalarL2 (qHat₀Fun 0)) ∧
      ¬ ∃ qHat₀ : SobolevH201, valH2L qHat₀ = toScalarL2 (qHat₀Fun 0) := by
  intro qHat₀Fun
  have hcc : SatisfiesCompatibilityConditions erratum3Params 0 0 qHat₀Fun 0 0 0 0 0 := by
    have h0 : ∀ j : Fin 2, trackingErrorInit (0 : Fin 2 → ℝ → ℝ) 0 j = 0 := fun j ↦ by
      ext x; simp [trackingErrorInit_def]
    have hq0 : qHat₀Fun 0 0 = 0 := by dsimp only [qHat₀Fun]; norm_num
    exact ⟨fun _ ↦ by dsimp only [qHat₀Fun]; norm_num [trackingErrorInit_def],
      fun i ↦ by simp [h0], rfl, by simp, fun _ ↦ by dsimp only [qHat₀Fun]; norm_num,
      fun _ ↦ by simp⟩
  have hnot : ¬ MemH2 (toScalarL2 (qHat₀Fun 0)) := by
    rintro ⟨w, hw⟩
    have hg : ContinuousOn (qHat₀Fun 0) (Icc 0 1) := by
      dsimp only [qHat₀Fun]; fun_prop
    have hae : (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] qHat₀Fun 0 :=
      hw.trans (toScalarL2_ae_eq hg)
    have hdL : Tendsto (deriv (qHat₀Fun 0)) (𝓝[<] (1 / 2)) (𝓝 (-1)) := by
      have hev : deriv (qHat₀Fun 0) =ᶠ[𝓝[<] (1 / 2)] fun _ ↦ (-1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1 / 2)
        have hloc : qHat₀Fun 0 =ᶠ[𝓝 x] fun y ↦ -(y - 1 / 2) - 1 / 2 := by
          filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
          dsimp only [qHat₀Fun]; rw [abs_of_neg (sub_neg.mpr hy)]
        rw [hloc.deriv_eq]
        exact (((hasDerivAt_id' x).sub_const _).neg.sub_const _).deriv.trans (by ring)
      exact tendsto_const_nhds.congr' hev.symm
    have hdR : Tendsto (deriv (qHat₀Fun 0)) (𝓝[>] (1 / 2)) (𝓝 1) := by
      have hev : deriv (qHat₀Fun 0) =ᶠ[𝓝[>] (1 / 2)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x (hx : 1 / 2 < x)
        have hloc : qHat₀Fun 0 =ᶠ[𝓝 x] fun y ↦ (y - 1 / 2) - 1 / 2 := by
          filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
          dsimp only [qHat₀Fun]; rw [abs_of_pos (sub_pos.mpr hy)]
        rw [hloc.deriv_eq]
        exact (((hasDerivAt_id' x).sub_const _).sub_const _).deriv
      exact tendsto_const_nhds.congr' hev.symm
    exact Wkp.not_exists_value_ae_eq_of_deriv_jump (p := (2 : ℝ≥0∞)) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
      (hg.mono ((Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans Ioo_subset_Icc_self))
      (hg.mono ((Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans Ioo_subset_Icc_self))
      hdL hdR (by norm_num) ⟨w, hae⟩
  exact ⟨hcc, hnot, fun ⟨qHat₀, hq⟩ ↦ hnot ⟨qHat₀, by rw [← valH2L_apply, hq]⟩⟩

/-- Counterexample showing Theorem 4.3 (`MAS_arxive_0515.tex:808`) omits left Neumann compatibility
$\hat{q}_{0x}^{(i)}(0) = u_{0x}^{(i)}(0) - v_{0x}^{(i)}(0)$: even with smooth $H^2$ initial data
satisfying (11a)–(11d) and the right Robin condition, no $C(\mathbb{R}_{\ge 0}; (H^2)^4) \cap
C^1(\mathbb{R}_{\ge 0}; (L^2)^4)$ solution exists. -/
theorem theorem_4_2_omitted_obs_left_bc_counterexample :
    ∃ (qHat₀ : Fin 2 → SobolevH201) (qHat₀Fun : Fin 2 → ℝ → ℝ),
      (∀ i, valH2L (qHat₀ i) = toScalarL2 (qHat₀Fun i)) ∧
      H2CompatibilityConditions erratum3Params 0 0 qHat₀ 0 0 0 0 0 ∧
      SatisfiesCompatibilityConditions erratum3Params 0 0 qHat₀Fun 0 0 0 0 0 ∧
      (∀ i, evalOneDerivH2L (qHat₀ i) = -erratum3Params.l * evalOneH2L (qHat₀ i)) ∧
      ¬ ∃ (u : Fin 2 → ℝ → SobolevH201) (uRef : ℝ → SobolevH201)
        (v qHat : Fin 2 → ℝ → SobolevH201),
        IsH2ClosedLoopSolution erratum3Params u uRef v qHat 0 0 0 0 0 0 0 0 qHat₀ := by
  let φ : ℝ → ℝ := fun x ↦ x - (3 / 4 : ℝ) * x ^ 2
  have hφ : Differentiable ℝ φ := differentiable_id.sub ((differentiable_id.pow 2).const_mul _)
  have hd1 : deriv φ = fun x ↦ 1 - (3 / 2 : ℝ) * x := funext fun x ↦
    (((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).const_mul (3 / 4 : ℝ))).congr_deriv
      (by push_cast; ring)).deriv
  have hφ' : Differentiable ℝ (deriv φ) := by
    rw [hd1]; exact (differentiable_const 1).sub (differentiable_id.const_mul _)
  have hd2 : deriv (deriv φ) = fun _ ↦ (-3 / 2 : ℝ) := by
    rw [hd1]; exact funext fun x ↦ (((hasDerivAt_const x (1 : ℝ)).sub
      ((hasDerivAt_id' x).const_mul (3 / 2 : ℝ))).congr_deriv (by ring)).deriv
  have hφ'' : ContinuousOn (deriv (deriv φ)) (Icc 0 1) := by
    rw [hd2]; exact continuousOn_const
  let w₀ : SobolevH201 := ofC2H2 hφ hφ' hφ''
  have hw₀ := ofC2H2_spec hφ hφ' hφ''
  change valH2L w₀ = toScalarL2 φ ∧ secondDerivH2L w₀ = toScalarL2 (deriv (deriv φ)) ∧
    evalZeroH2L w₀ = φ 0 ∧ evalOneH2L w₀ = φ 1 ∧
    evalZeroDerivH2L w₀ = deriv φ 0 ∧ evalOneDerivH2L w₀ = deriv φ 1 at hw₀
  have hz0 : evalZeroH2L w₀ = 0 := by rw [hw₀.2.2.1]; dsimp only [φ]; ring
  have hz1 : evalOneH2L w₀ = 1 / 4 := by rw [hw₀.2.2.2.1]; dsimp only [φ]; ring
  have hd0_0 : evalZeroDerivH2L w₀ = 1 := by rw [hw₀.2.2.2.2.1, hd1]; ring
  have hd0_1 : evalOneDerivH2L w₀ = -1 / 2 := by rw [hw₀.2.2.2.2.2, hd1]; ring
  let qHat₀ : Fin 2 → SobolevH201 := fun _ ↦ w₀
  let qHat₀Fun : Fin 2 → ℝ → ℝ := fun _ ↦ φ
  have hcc_h2 : H2CompatibilityConditions erratum3Params 0 0 qHat₀ 0 0 0 0 0 :=
    ⟨fun _ ↦ by simp [qHat₀, hz0], fun _ ↦ by simp, by simp, by simp,
     fun _ ↦ by simp [qHat₀, hz0], fun _ ↦ by simp⟩
  have hcc_fun : SatisfiesCompatibilityConditions erratum3Params 0 0 qHat₀Fun 0 0 0 0 0 := by
    have h0 : ∀ j : Fin 2, trackingErrorInit (0 : Fin 2 → ℝ → ℝ) 0 j = 0 := fun j ↦ by
      ext x; simp [trackingErrorInit_def]
    exact ⟨fun _ ↦ by dsimp only [qHat₀Fun, φ]; norm_num [trackingErrorInit_def],
      fun i ↦ by simp [h0], rfl, by simp,
      fun _ ↦ by dsimp only [qHat₀Fun, φ]; norm_num, fun _ ↦ by simp⟩
  refine ⟨qHat₀, qHat₀Fun, fun _ ↦ hw₀.1, hcc_h2, hcc_fun,
    fun _ ↦ by dsimp only [qHat₀]; rw [erratum3Params_l, hd0_1, hz1]; norm_num, ?_⟩
  rintro ⟨u, uRef, v, qHat, hcl⟩
  have heq := eq_on_Ici_of_eq_on_Ioi
    (evalZeroDerivH2L.continuous.comp_continuousOn (hcl.reg_qHat 0).continuousOn_h2)
    ((evalZeroDerivH2L.continuous.comp_continuousOn (hcl.reg_u 0).continuousOn_h2).sub
      (evalZeroDerivH2L.continuous.comp_continuousOn (hcl.reg_v 0).continuousOn_h2))
    (hcl.bc_qHat_left 0) le_rfl
  dsimp only [Function.comp_apply, Pi.sub_apply] at heq
  rw [hcl.ic_qHat 0, hcl.ic_u 0, hcl.ic_v 0] at heq
  simp only [Pi.zero_apply, map_zero, sub_zero, qHat₀, hd0_0] at heq
  norm_num at heq

/-- Counterexample showing Theorem 4.3 (`MAS_arxive_0515.tex:808`) omits right Robin compatibility
$\hat{q}_{0x}^{(i)}(1) = -l \hat{q}_0^{(i)}(1)$: even with smooth $H^2$ initial data satisfying
(11a)–(11d) and the left Neumann condition, no $C(\mathbb{R}_{\ge 0}; (H^2)^4) \cap
C^1(\mathbb{R}_{\ge 0}; (L^2)^4)$ solution exists. -/
theorem theorem_4_2_omitted_obs_right_bc_counterexample :
    ∃ (qHat₀ : Fin 2 → SobolevH201) (qHat₀Fun : Fin 2 → ℝ → ℝ),
      (∀ i, valH2L (qHat₀ i) = toScalarL2 (qHat₀Fun i)) ∧
      H2CompatibilityConditions erratum3Params 0 0 qHat₀ 0 0 0 0 0 ∧
      SatisfiesCompatibilityConditions erratum3Params 0 0 qHat₀Fun 0 0 0 0 0 ∧
      (∀ i, evalZeroDerivH2L (qHat₀ i) = evalZeroDerivH2L (0 - 0)) ∧
      ¬ ∃ (u : Fin 2 → ℝ → SobolevH201) (uRef : ℝ → SobolevH201)
        (v qHat : Fin 2 → ℝ → SobolevH201),
        IsH2ClosedLoopSolution erratum3Params u uRef v qHat 0 0 0 0 0 0 0 0 qHat₀ := by
  let φ : ℝ → ℝ := fun x ↦ x ^ 2
  have hφ : Differentiable ℝ φ := differentiable_id.pow 2
  have hd1 : deriv φ = fun x ↦ 2 * x := funext fun x ↦
    ((hasDerivAt_pow 2 x).congr_deriv (by push_cast; ring)).deriv
  have hφ' : Differentiable ℝ (deriv φ) := by rw [hd1]; exact differentiable_id.const_mul 2
  have hd2 : deriv (deriv φ) = fun _ ↦ 2 := by
    rw [hd1]; exact funext fun x ↦ (((hasDerivAt_id' x).const_mul 2).congr_deriv (by ring)).deriv
  have hφ'' : ContinuousOn (deriv (deriv φ)) (Icc 0 1) := by rw [hd2]; exact continuousOn_const
  let w₀ : SobolevH201 := ofC2H2 hφ hφ' hφ''
  have hw₀ := ofC2H2_spec hφ hφ' hφ''
  change valH2L w₀ = toScalarL2 φ ∧ secondDerivH2L w₀ = toScalarL2 (deriv (deriv φ)) ∧
    evalZeroH2L w₀ = φ 0 ∧ evalOneH2L w₀ = φ 1 ∧
    evalZeroDerivH2L w₀ = deriv φ 0 ∧ evalOneDerivH2L w₀ = deriv φ 1 at hw₀
  have hz0 : evalZeroH2L w₀ = 0 := by rw [hw₀.2.2.1]; dsimp only [φ]; ring
  have hz1 : evalOneH2L w₀ = 1 := by rw [hw₀.2.2.2.1]; dsimp only [φ]; ring
  have hd0_0 : evalZeroDerivH2L w₀ = 0 := by rw [hw₀.2.2.2.2.1, hd1]; ring
  have hd0_1 : evalOneDerivH2L w₀ = 2 := by rw [hw₀.2.2.2.2.2, hd1]; ring
  let qHat₀ : Fin 2 → SobolevH201 := fun _ ↦ w₀
  let qHat₀Fun : Fin 2 → ℝ → ℝ := fun _ ↦ φ
  have hcc_h2 : H2CompatibilityConditions erratum3Params 0 0 qHat₀ 0 0 0 0 0 :=
    ⟨fun _ ↦ by simp [qHat₀, hz0], fun _ ↦ by simp, by simp, by simp,
     fun _ ↦ by simp [qHat₀, hz0], fun _ ↦ by simp⟩
  have hcc_fun : SatisfiesCompatibilityConditions erratum3Params 0 0 qHat₀Fun 0 0 0 0 0 := by
    have h0 : ∀ j : Fin 2, trackingErrorInit (0 : Fin 2 → ℝ → ℝ) 0 j = 0 := fun j ↦ by
      ext x; simp [trackingErrorInit_def]
    exact ⟨fun _ ↦ by dsimp only [qHat₀Fun, φ]; norm_num [trackingErrorInit_def],
      fun i ↦ by simp [h0], rfl, by simp,
      fun _ ↦ by dsimp only [qHat₀Fun, φ]; norm_num, fun _ ↦ by simp⟩
  refine ⟨qHat₀, qHat₀Fun, fun _ ↦ hw₀.1, hcc_h2, hcc_fun,
    fun _ ↦ by simp [qHat₀, hd0_0], ?_⟩
  rintro ⟨u, uRef, v, qHat, hcl⟩
  have heq := eq_on_Ici_of_eq_on_Ioi
    (evalOneDerivH2L.continuous.comp_continuousOn (hcl.reg_qHat 0).continuousOn_h2)
    ((evalOneH2L.continuous.comp_continuousOn (hcl.reg_qHat 0).continuousOn_h2).const_mul
      (-erratum3Params.l))
    (hcl.bc_qHat_right 0) le_rfl
  dsimp only [Function.comp_apply] at heq
  rw [hcl.ic_qHat 0] at heq
  simp only [qHat₀, hd0_1, hz1, erratum3Params_l] at heq
  norm_num at heq

/-- Counterexample showing that $C^1(\mathbb{R}_{\ge 0})$ boundary signals (`MAS_arxive_0515.tex:
470`) do not yield $C^1([0, \infty); X)$ lifted forcing for Proposition 4.2 (`:697`): choosing
$q^{(i)}(t) = \mathrm{sgn}(t - 1)(t - 1)^2 \in C^1([0, \infty))$ gives $q'(t) = 2|t - 1|$,
whose corner at $t = 1$ prevents the quadratic-lifting time derivative in `trackingLiftedFL2`
from being differentiable on `[0, ∞)`. -/
theorem prop_4_1_c1_boundary_lifted_forcing_not_c1 :
    ∃ g : ℝ → ℝ, IsC1Ici g ∧ IsC1OnIci g ∧
      ¬ DifferentiableOn ℝ (trackingLiftedFL2 erratum3Params (fun _ ↦ g) 0 0 0 0) (Ici 0) ∧
      ¬ IsC1OnIci (trackingLiftedFL2 erratum3Params (fun _ ↦ g) 0 0 0 0) := by
  let g : ℝ → ℝ := fun t ↦ if 1 ≤ t then (t - 1) ^ 2 else -(t - 1) ^ 2
  have hg_deriv (t : ℝ) : HasDerivAt g (2 * |t - 1|) t := by
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · have hev : g =ᶠ[𝓝 t] fun s ↦ -(s - 1) ^ 2 := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s (hs : s < 1)
        dsimp only [g]; split_ifs with hp
        · linarith
        · rfl
      have hd : HasDerivAt (fun s ↦ -(s - 1) ^ 2) (2 * |t - 1|) t := by
        rw [abs_of_neg (sub_neg.mpr hlt)]
        exact ((((hasDerivAt_id' t).sub_const 1).pow 2).neg).congr_deriv (by push_cast; ring)
      exact hd.congr_of_eventuallyEq hev
    · rw [sub_self, abs_zero, mul_zero]
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have h0 : g 1 = 0 := by dsimp only [g]; simp
      have hle : ∀ h : ℝ, ‖g (1 + h) - g 1 - 0‖ ≤ ‖h‖ * ‖h‖ := fun h ↦ by
        rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
        dsimp only [g]; split_ifs with hp <;> simp [abs_neg, sq]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      simpa only [smul_zero] using (hle h).trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h))
    · have hev : g =ᶠ[𝓝 t] fun s ↦ (s - 1) ^ 2 := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s (hs : 1 < s)
        dsimp only [g]; split_ifs with hp
        · rfl
        · linarith
      have hd : HasDerivAt (fun s ↦ (s - 1) ^ 2) (2 * |t - 1|) t := by
        rw [abs_of_pos (sub_pos.mpr hgt)]
        exact (((hasDerivAt_id' t).sub_const 1).pow 2).congr_deriv (by push_cast; ring)
      exact hd.congr_of_eventuallyEq hev
  have hg_c1 : IsC1Ici g := by
    have hdiff : Differentiable ℝ g := fun t ↦ (hg_deriv t).differentiableAt
    have hd_eq : deriv g = fun t ↦ 2 * |t - 1| := funext fun t ↦ (hg_deriv t).deriv
    refine ⟨hdiff.continuous.continuousOn, hdiff, ?_⟩
    rw [hd_eq]; fun_prop
  have hg_ici : IsC1OnIci g := isC1OnIci_of_isC1Ici hg_c1
  have hnot :
      ¬ DifferentiableOn ℝ (trackingLiftedFL2 erratum3Params (fun _ ↦ g) 0 0 0 0) (Ici 0) := by
    intro hdiff
    have hdiff_at : DifferentiableAt ℝ
        (trackingLiftedFL2 erratum3Params (fun _ ↦ g) 0 0 0 0) 1 :=
      (hdiff 1 (by norm_num)).differentiableAt (Ici_mem_nhds zero_lt_one)
    let proj0 : StateSpaceL2 2 →L[ℝ] ScalarL2 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ScalarL2) 0).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ScalarL2)).toContinuousLinearMap
    let φ₁ : ScalarL2 := valH2L h2ConstOne
    let lin : StateSpaceL2 2 →L[ℝ] ℝ := (innerSL ℝ φ₁).comp proj0
    have hlin_diff : DifferentiableAt ℝ (fun t ↦
        lin (trackingLiftedFL2 erratum3Params (fun _ ↦ g) 0 0 0 0 t)) 1 :=
      lin.differentiableAt.comp 1 hdiff_at
    have h_inner_11 : ⟪valH2L h2ConstOne, φ₁⟫_ℝ = 1 := by
      have h1 : valH2L h2ConstOne = toScalarL2 (fun _ ↦ (1 : ℝ)) := h2ConstOne_spec.1
      dsimp only [φ₁]
      rw [h1, ← integral_mul_eq_scalarL2_inner_ooe
        (toScalarL2_ae_eq continuousOn_const).symm (toScalarL2_ae_eq continuousOn_const).symm]
      simp
    have h_inner_21 : ⟪valH2L h2QuadBasis, φ₁⟫_ℝ = -1 / 6 := by
      have hqb : ContinuousOn (fun x : ℝ ↦ x ^ 2 - x) (Icc 0 1) := by fun_prop
      have h1 : valH2L h2ConstOne = toScalarL2 (fun _ ↦ (1 : ℝ)) := h2ConstOne_spec.1
      have h2 : valH2L h2QuadBasis = toScalarL2 (fun x ↦ x ^ 2 - x) := h2QuadBasis_spec.1
      dsimp only [φ₁]
      rw [h1, h2, ← integral_mul_eq_scalarL2_inner_ooe
        (toScalarL2_ae_eq hqb).symm (toScalarL2_ae_eq continuousOn_const).symm]
      have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun y ↦ y ^ 3 / 3 - y ^ 2 / 2) ((x ^ 2 - x) * 1) x := fun x _ ↦
        (((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
          (by push_cast; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((((continuous_id.pow 2).sub continuous_id).mul continuous_const).intervalIntegrable 0 1)]
      norm_num
    have hF_ev : (fun t ↦ lin (trackingLiftedFL2 erratum3Params (fun _ ↦ g) 0 0 0 0 t))
        =ᶠ[𝓝 (1 : ℝ)] fun t ↦ (-2 * g t * 1 - g t * (1 + (-1) * (-1 / 6))) -
          (7 / 3) * |t - 1| := by
      filter_upwards [Ici_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hQ : trackingBoundaryQH2 (N := 2) (fun _ ↦ g) 0 0 0 = g :=
        funext fun s ↦ by rw [trackingBoundaryQH2_def]; simp
      have hB : trackingBoundaryB2 erratum3Params (fun _ ↦ g) 0 0 0 0 = fun s ↦ -g s :=
        funext fun s ↦ by
          simp only [trackingBoundaryB2_def, trackingBoundaryQH2_def, erratum3Params_l,
            erratum3Params_k, Pi.zero_apply]
          ring
      have hQ_c1 : IsC1OnIci (trackingBoundaryQH2 (N := 2) (fun _ ↦ g) 0 0 0) := by
        rw [hQ]; exact hg_ici
      have hB_c1 : IsC1OnIci (trackingBoundaryB2 erratum3Params (fun _ ↦ g) 0 0 0 0) := by
        rw [hB]; simpa only [neg_one_smul] using hg_ici.const_smul (-1)
      have htd : timeDerivL2 (trackingLiftH2 erratum3Params (fun _ ↦ g) 0 0 0 0) t =
          (2 * |t - 1|) • valH2L h2ConstOne + (-2 * |t - 1|) • valH2L h2QuadBasis := by
        rw [show trackingLiftH2 erratum3Params (fun _ ↦ g) 0 0 0 0 =
              quadLiftH2 (trackingBoundaryQH2 (N := 2) (fun _ ↦ g) 0 0 0)
                (trackingBoundaryB2 erratum3Params (fun _ ↦ g) 0 0 0 0) from
            funext fun s ↦ trackingLiftH2_def _ _ _ _ _ _ s,
          timeDerivL2_quadLiftH2 hQ_c1 hB_c1 ht, hQ, hB,
          derivWithin_eq_deriv_of_isC1Ici hg_c1 ht, (hg_deriv t).deriv]
        have hng : IsC1Ici (fun s ↦ -g s) := ⟨hg_c1.1.neg, hg_c1.2.1.neg, by
          rw [show deriv (fun s ↦ -g s) = fun s ↦ -(deriv g s) from funext fun s ↦
            (hg_deriv s).neg.deriv.trans (by rw [(hg_deriv s).deriv])]
          exact hg_c1.2.2.neg⟩
        rw [derivWithin_eq_deriv_of_isC1Ici hng ht,
          show deriv (fun s ↦ -g s) t = -(2 * |t - 1|) from (hg_deriv t).neg.deriv]
        ring_nf
      have hval : valH2L (trackingLiftH2 erratum3Params (fun _ ↦ g) 0 0 0 0 t) =
          g t • valH2L h2ConstOne + (-g t) • valH2L h2QuadBasis := by
        rw [trackingLiftH2_def, hQ, hB, quadLiftH2_def, map_add, map_smul, map_smul]
      have hsd : secondDerivH2L (trackingLiftH2 erratum3Params (fun _ ↦ g) 0 0 0 0 t) =
          (-2 * g t) • valH2L h2ConstOne := by
        rw [trackingLiftH2_def, hQ, hB, secondDerivH2L_quadLiftH2]; ring_nf
      have hlin_val : lin (trackingLiftedFL2 erratum3Params (fun _ ↦ g) 0 0 0 0 t) =
          ⟪φ₁, (0 : Fin 2 → ℝ → ScalarL2) 0 t +
            (erratum3Params.α • secondDerivH2L
              (trackingLiftH2 erratum3Params (fun _ ↦ g) 0 0 0 0 t) -
            erratum3Params.lam • valH2L (trackingLiftH2 erratum3Params (fun _ ↦ g) 0 0 0 0 t) -
            timeDerivL2 (trackingLiftH2 erratum3Params (fun _ ↦ g) 0 0 0 0) t)⟫_ℝ := by
        dsimp only [lin, proj0]; rw [trackingLiftedFL2_def]; rfl
      rw [hlin_val, hsd, hval, htd, show (0 : Fin 2 → ℝ → ScalarL2) 0 t = 0 from rfl, zero_add,
        erratum3Params_α, erratum3Params_lam, one_smul, one_smul, real_inner_comm _ φ₁,
        inner_sub_left, inner_sub_left, inner_add_left, inner_add_left, inner_smul_left,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left, conj_trivial,
        conj_trivial, conj_trivial, conj_trivial, conj_trivial, h_inner_11, h_inner_21]
      ring
    have hsmooth : DifferentiableAt ℝ (fun t ↦ -2 * g t * 1 - g t * (1 + (-1) * (-1 / 6))) 1 := by
      have hd := (hg_deriv 1).differentiableAt
      exact ((hd.const_mul (-2)).mul_const 1).sub (hd.mul_const _)
    have habs0 : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      have hdif : DifferentiableAt ℝ (fun t ↦ (7 / 3 : ℝ) * |t - 1|) 1 :=
        (hsmooth.sub (hlin_diff.congr_of_eventuallyEq hF_ev.symm)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by dsimp only [Pi.sub_apply]; ring)
      have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ |t - 1|) 1 :=
        (hdif.const_mul (3 / 7 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by ring)
      have hshift : DifferentiableAt ℝ (fun t : ℝ ↦ t + 1) 0 :=
        differentiableAt_id.add (differentiableAt_const 1)
      have hcomp := (show DifferentiableAt ℝ (fun t : ℝ ↦ |t - 1|) (0 + 1) by
        simpa using h1).comp (0 : ℝ) hshift
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
    have ha := habs0.hasDerivAt
    have haR : HasDerivWithinAt (abs : ℝ → ℝ) (deriv abs 0) (Ici 0) 0 := ha.hasDerivWithinAt
    have haL : HasDerivWithinAt (abs : ℝ → ℝ) (deriv abs 0) (Iic 0) 0 := ha.hasDerivWithinAt
    have hR : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ici 0) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).congr (fun x hx ↦ abs_of_nonneg hx) abs_zero
    have hL : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Iic 0) 0 :=
      ((hasDerivWithinAt_id (0 : ℝ) (Iic 0)).neg).congr (fun x hx ↦ abs_of_nonpos hx)
        (by simp)
    have h1 : deriv (abs : ℝ → ℝ) 0 = 1 :=
      (haR.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hR.derivWithin (uniqueDiffWithinAt_Ici 0))
    have h2 : deriv (abs : ℝ → ℝ) 0 = -1 :=
      (haL.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
        (hL.derivWithin (uniqueDiffWithinAt_Iic 0))
    linarith
  exact ⟨g, hg_c1, hg_ici, hnot, fun h ↦ absurd h.1 hnot⟩

end Papers.arxiv_2605_19992
end
