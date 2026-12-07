module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadyot Bhatnagar, Huan Wang, Caiming Xiong,
   Yu Bai, "Improved Online Conformal Prediction via Strongly Adaptive Online Learning",
   arXiv:2302.07869 (v1), https://arxiv.org/abs/2302.07869. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07869.Defs
public import Papers.arxiv_2302_07869.SAOCPRegret
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Online Conformal Processes and Self-Calibration (`arXiv:2302.07869v1`, Appendix C)

Formalizes the online conformal process setup, regular conditional density assumptions, and the
self-calibration inequality from Appendix C (`Sections/`
`distribution-aware.tex`) on canonical `Mathlib` and `PaperLib` probability carriers:

1. **Online conformal process & conditional quantiles (`distribution-aware.tex:6-34`)**:
   - `OnlineConformalProcess` bundling a filtration `ℱ : Filtration ℕ m₀`, true radii `S`, and
     predicted radii `sHat` satisfying `Measurable (S t)`, `Measurable (sHat t)`,
     `ProbabilityTheory.CondIndepFun (ℱ t) (ℱ.le t) (S t) (sHat t) P`, and a.s. boundedness in
     `Set.Icc 0 D`, together with adapted constructor `OnlineConformalProcess.ofAdapted` and
     concrete instantiation `saocpOnlineConformalProcess` on `saocpPred` / `saocpNormPred`.
   - `condQuantile` defined via `((ProbabilityTheory.condExpKernel P (ℱ t) ω).map (S t)).quantile
     (1 - α)`, with `(ℱ t)`-measurability `measurable_condQuantile` and support bound
     `condQuantile_mem_Icc` (`ae_condQuantile_mem_Icc`).
2. **Regular conditional density assumptions (Assumptions C.1 & C.2, `ass:pdf_ub`, `ass:pdf_lb`,
   `distribution-aware.tex:14-31`)**:
   - `HasCondDensityUB`, `HasCondDensityLB`, `intervalMinDelta`, and conditional CDF Lipschitzness
     plus exact quantile level `condCDF_lipschitz_of_ub`.
3. **Self-calibration inequality (Lemma C.4, `lem:regret_distance`,
   `distribution-aware.tex:59-66,112-135`)**:
   - Proved from scratch via Knight's identity
     (`Statistics.integral_quantileLoss_sub_sub_quantileLoss_sub`): one-measure clipped
     (`s ∈ [0, D]`) and unclipped (`s ∈ [-(D / √3), D + D / √3]`, repairing the missing
     `(1 + 1 / √3) ^ (q - 1)` factor outside `[0, D]`) bounds, lifted via conditional
     disintegration and Jensen's inequality to `lem_regret_distance_clipped` and
     `lem_regret_distance`.

Interval quantile variation (`eqn:interval_variation`) and the main coverage guarantee
(Theorem C.3, `thm:cbce_coverage`) live in `DistributionAware.lean`.
All declarations live strictly in `namespace Papers.arxiv_2302_07869`.
-/

namespace Papers.arxiv_2302_07869

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### 1. Online Conformal Process and Conditional Quantiles (`distribution-aware.tex:6-34`) -/

section OnlineProcess

/-- An online conformal prediction process on a standard Borel probability space `(Ω, m₀, P)` with
radius bound `D` (`distribution-aware.tex:6-8`):
bundles the observation filtration `ℱ`, true radii `S`, and predicted radii `sHat` such that
`S t` and `sHat t` are measurable, `S t` is conditionally independent of `sHat t` given `ℱ t`
(allowing `sHat t` to depend on `ℱ t` and external randomness), and `S t ∈ [0, D]` `P`-a.s. -/
structure OnlineConformalProcess {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : ℝ) where
  /-- Sequential observation filtration `ℱ_t`. -/
  ℱ : Filtration ℕ m₀
  /-- True conformal radius sequence `S_t`. -/
  S : ℕ → Ω → ℝ
  /-- Predicted conformal radius sequence `ŝ_t`. -/
  sHat : ℕ → Ω → ℝ
  /-- Measurability of each true radius `S_t`. -/
  measurable_S : ∀ t, Measurable (S t)
  /-- Measurability of each predicted radius `ŝ_t` (possibly with external randomness). -/
  measurable_sHat : ∀ t, Measurable (sHat t)
  /-- Conditional independence `S_t ⟂ᵢ[ℱ_t; P] ŝ_t` (`distribution-aware.tex:7`). -/
  condIndep : ∀ t, CondIndepFun (ℱ t) (ℱ.le t) (S t) (sHat t) P
  /-- Almost-sure radius bound `S_t ∈ [0, D]` (`prelim.tex:26`). -/
  ae_mem_Icc : ∀ t, ∀ᵐ ω ∂P, S t ω ∈ Set.Icc 0 D

/-- Any `ℱ`-adapted prediction process `sHat` is automatically conditionally independent of `S t`
given `ℱ t` via `ProbabilityTheory.condIndepFun_of_measurable_right`. -/
@[expose] def OnlineConformalProcess.ofAdapted {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {D : ℝ} (ℱ : Filtration ℕ m₀)
    (S sHat : ℕ → Ω → ℝ) (hadapt : Adapted ℱ sHat) (hS : ∀ t, Measurable (S t))
    (hIcc : ∀ t, ∀ᵐ ω ∂P, S t ω ∈ Set.Icc 0 D) : OnlineConformalProcess P D where
  ℱ := ℱ
  S := S
  sHat := sHat
  measurable_S := hS
  measurable_sHat t := (hadapt t).mono (ℱ.le t) le_rfl
  condIndep t := condIndepFun_of_measurable_right (hS t) (hadapt t)
  ae_mem_Icc := hIcc

/-- The `(1 - α)` conditional quantile `s*_t(ω) = Q_{1 - α}(S_t | ℱ_t)(ω)`
(`distribution-aware.tex:28`), defined as the `(1 - α)` lower quantile of the regular conditional
law `(condExpKernel P (ℱ t) ω).map (S t)`. -/
noncomputable def condQuantile {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀) (S : ℕ → Ω → ℝ)
    (α : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ((condExpKernel P (ℱ t) ω).map (S t)).quantile (1 - α)

/-- Unfolding lemma for `condQuantile`. -/
theorem condQuantile_def {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀) (S : ℕ → Ω → ℝ)
    (α : ℝ) (t : ℕ) (ω : Ω) :
    condQuantile P ℱ S α t ω =
      ((condExpKernel P (ℱ t) ω).map (S t)).quantile (1 - α) := by rfl

/-- Pushforward of a probability measure along a measurable map is a probability measure. -/
theorem isProbabilityMeasure_map_of_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [hμ : IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hμ

/-- For `α ∈ (0, 1)` and measurable `S t`, the conditional quantile `condQuantile P ℱ S α t` is
`(ℱ t)`-measurable (`distribution-aware.tex:33`). -/
theorem measurable_condQuantile {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀) {S : ℕ → Ω → ℝ}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ} (hS : Measurable (S t)) :
    Measurable[ℱ t] (condQuantile P ℱ S α t) := by
  let κ : @Kernel Ω ℝ (ℱ t) inferInstance := (condExpKernel P (ℱ t)).map (S t)
  have hκ_meas : @Measurable Ω (Measure ℝ) (ℱ t) inferInstance (fun ω ↦ κ ω) := κ.measurable
  have hκ_prob : ∀ ω, IsProbabilityMeasure (κ ω) := fun ω ↦ by
    have : IsProbabilityMeasure (condExpKernel P (ℱ t) ω) :=
      IsMarkovKernel.isProbabilityMeasure ω
    rw [show κ ω = (condExpKernel P (ℱ t) ω).map (S t) from Kernel.map_apply _ hS ω]
    exact isProbabilityMeasure_map_of_prob hS
  have hfam : @Measurable (Ω × Set.Ioo (0 : ℝ) 1) ℝ ((ℱ t).prod inferInstance) inferInstance
      (fun q ↦ (κ q.1).quantile (q.2 : ℝ)) :=
    @Measure.measurable_quantile_cdf_family Ω (ℱ t) (fun ω ↦ κ ω) hκ_meas hκ_prob
  let lvl : Set.Ioo (0 : ℝ) 1 := ⟨1 - α, ⟨sub_pos.mpr hα1, sub_lt_self 1 hα0⟩⟩
  have hlvl : @Measurable Ω (Ω × Set.Ioo (0 : ℝ) 1) (ℱ t) ((ℱ t).prod inferInstance)
      (fun ω ↦ (ω, lvl)) :=
    (@measurable_id Ω (ℱ t)).prodMk
      (@measurable_const (Set.Ioo (0 : ℝ) 1) Ω inferInstance (ℱ t) lvl)
  have hcomp : Measurable[ℱ t] (fun ω ↦ (κ ω).quantile (lvl : ℝ)) :=
    @Measurable.comp Ω (Ω × Set.Ioo (0 : ℝ) 1) ℝ (ℱ t) ((ℱ t).prod inferInstance) inferInstance
      (fun q ↦ (κ q.1).quantile (q.2 : ℝ)) (fun ω ↦ (ω, lvl)) hfam hlvl
  have heq : condQuantile P ℱ S α t = fun ω ↦ (κ ω).quantile (lvl : ℝ) := by
    ext ω
    simp only [condQuantile_def, κ, lvl, Kernel.map_apply _ hS ω]
  rwa [heq]

/-- Pointwise support bound: when `(condExpKernel P (ℱ t) ω).map (S t)` is a probability measure
supported on `[0, D]` and `α ∈ (0, 1)`, `condQuantile P ℱ S α t ω ∈ [0, D]`. -/
theorem condQuantile_mem_Icc {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀) (S : ℕ → Ω → ℝ)
    {α D : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ} {ω : Ω}
    [IsProbabilityMeasure ((condExpKernel P (ℱ t) ω).map (S t))]
    (hsupp : ∀ᵐ s ∂((condExpKernel P (ℱ t) ω).map (S t)), s ∈ Set.Icc 0 D) :
    condQuantile P ℱ S α t ω ∈ Set.Icc 0 D := by
  rw [condQuantile_def]
  exact Set.ordConnected_Icc.quantile_mem hsupp (sub_pos.mpr hα1) (sub_lt_self 1 hα0)

/-- Almost-sure support bound: if `S t` is measurable and `S t ω ∈ [0, D]` for `P`-a.e. `ω`, then
`condQuantile P ℱ S α t ω ∈ [0, D]` for `P`-a.e. `ω`. -/
theorem ae_condQuantile_mem_Icc {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀) {S : ℕ → Ω → ℝ}
    {α D : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ} (hS : Measurable (S t))
    (hIcc : ∀ᵐ ω ∂P, S t ω ∈ Set.Icc 0 D) :
    ∀ᵐ ω ∂P, condQuantile P ℱ S α t ω ∈ Set.Icc 0 D := by
  have hcomp : ∀ᵐ ω ∂(condExpKernel P (ℱ t) ∘ₘ P.trim (ℱ.le t)), S t ω ∈ Set.Icc 0 D := by
    rwa [condExpKernel_comp_trim (ℱ.le t)]
  have hae_P : ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(condExpKernel P (ℱ t) ω), S t ω' ∈ Set.Icc 0 D :=
    ae_of_ae_trim (ℱ.le t) (Measure.ae_ae_of_ae_comp hcomp)
  filter_upwards [hae_P] with ω hω
  have : IsProbabilityMeasure (condExpKernel P (ℱ t) ω) := IsMarkovKernel.isProbabilityMeasure ω
  have : IsProbabilityMeasure ((condExpKernel P (ℱ t) ω).map (S t)) :=
    isProbabilityMeasure_map_of_prob hS
  have hmap : ∀ᵐ s ∂((condExpKernel P (ℱ t) ω).map (S t)), s ∈ Set.Icc 0 D :=
    (ae_map_iff hS.aemeasurable measurableSet_Icc).mpr hω
  exact condQuantile_mem_Icc P ℱ S hα0 hα1 hmap

/-- Under `S t ω ∈ [0, D]` `P`-a.e. and `α ∈ (0, 1)`, `condQuantile P ℱ S α t` is `P`-integrable. -/
theorem integrable_condQuantile {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀) {S : ℕ → Ω → ℝ}
    {α D : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ} (hS : Measurable (S t))
    (hIcc : ∀ᵐ ω ∂P, S t ω ∈ Set.Icc 0 D) :
    Integrable (condQuantile P ℱ S α t) P := by
  have hm : Measurable (condQuantile P ℱ S α t) :=
    (measurable_condQuantile P ℱ hα0 hα1 hS).mono (ℱ.le t) le_rfl
  refine Integrable.of_bound hm.aestronglyMeasurable |D| ?_
  filter_upwards [ae_condQuantile_mem_Icc P ℱ hα0 hα1 hS hIcc] with ω hω
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [abs_nonneg D, hω.1], hω.2.trans (le_abs_self D)⟩

/-! #### SAOCP Adaptedness, Iterate Bounds, and Process Instantiation -/

private lemma saocpStep_zero_eq (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) :
    saocpStep α D η lossScale ktShift g S 0 =
      { pred := 0, expertPred := fun _ ↦ 0, expertGradSq := fun _ ↦ 0,
        weight := fun _ ↦ 0, sumG := fun _ ↦ 0, sumWG := fun _ ↦ 0 } := rfl

private lemma saocpStep_succ_eq (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) (t : ℕ) :
    saocpStep α D η lossScale ktShift g S (t + 1) =
      let prev := saocpStep α D η lossScale ktShift g S t
      let tNow := t + 1
      let active := activeExperts g tNow
      let sExpBefore : ℕ → ℝ := fun i ↦ if i = tNow then prev.pred else prev.expertPred i
      let gsqBefore : ℕ → ℝ := fun i ↦ if i = tNow then 0 else prev.expertGradSq i
      let wBefore : ℕ → ℝ := fun i ↦ if i = tNow then 0 else prev.weight i
      let sumGBefore : ℕ → ℝ := fun i ↦ if i = tNow then 0 else prev.sumG i
      let sumWGBefore : ℕ → ℝ := fun i ↦ if i = tNow then 0 else prev.sumWG i
      let pNow : ℕ → ℝ := cbceProbFromWeights g tNow wBefore
      let sHatNow : ℝ := if tNow = 1 then 0 else ∑ i ∈ active, pNow i * sExpBefore i
      let lMeta : ℝ := pinballLoss α (S tNow) sHatNow
      let sExpAfter : ℕ → ℝ := fun i ↦
        if i ∈ active then
          let grad := pinballGrad α (S tNow) (sExpBefore i)
          let gsqNew := gsqBefore i + grad ^ 2
          if gsqNew = 0 then sExpBefore i else sExpBefore i - η * grad / Real.sqrt gsqNew
        else sExpBefore i
      let gsqAfter : ℕ → ℝ := fun i ↦
        if i ∈ active then gsqBefore i + (pinballGrad α (S tNow) (sExpBefore i)) ^ 2
        else gsqBefore i
      let gCoin : ℕ → ℝ := fun i ↦
        let diff := (lMeta - pinballLoss α (S tNow) (sExpBefore i)) / lossScale
        if 0 < wBefore i then diff else max diff 0
      let sumGAfter : ℕ → ℝ := fun i ↦
        if i ∈ active then sumGBefore i + gCoin i else sumGBefore i
      let sumWGAfter : ℕ → ℝ := fun i ↦
        if i ∈ active then sumWGBefore i + wBefore i * gCoin i else sumWGBefore i
      let wAfter : ℕ → ℝ := fun i ↦
        if i ∈ active then cbceWeightUpdate ktShift i tNow (sumGAfter i) (sumWGAfter i)
        else wBefore i
      { pred := sHatNow, expertPred := sExpAfter, expertGradSq := gsqAfter,
        weight := wAfter, sumG := sumGAfter, sumWG := sumWGAfter } := rfl

private lemma saocpPred_eq_step (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) (t : ℕ) :
    saocpPred α D η lossScale ktShift g S t = (saocpStep α D η lossScale ktShift g S t).pred := rfl

/-- Unfolding lemma expressing `saocpNormPred` in terms of `saocpPred`. -/
theorem saocpNormPred_def (α D : ℝ) (g : ℕ) (S : ℕ → ℝ) (t : ℕ) :
    saocpNormPred α D g S t =
      saocpPred α D (D / Real.sqrt 3) ((1 + 1 / Real.sqrt 3) * D) 1 g S t := rfl

private lemma cbceProbFromWeights_eq (g t : ℕ) (w : ℕ → ℝ) (i : ℕ) :
    cbceProbFromWeights g t w i =
      if i ∈ activeExperts g t then
        let active := activeExperts g t
        let unnorm := fun j ↦ cbcePrior j * max (w j) 0
        let Zhat := ∑ j ∈ active, unnorm j
        if 0 < Zhat then unnorm i / Zhat
        else cbcePrior i / (∑ j ∈ active, cbcePrior j)
      else 0 := rfl

private lemma cbceWeightUpdate_eq (ktShift i t : ℕ) (sumG sumWG : ℝ) :
    cbceWeightUpdate ktShift i t sumG sumWG =
      (1 / ((t - i + 1 + ktShift : ℕ) : ℝ)) * sumG * (1 + sumWG) := rfl

private lemma measurable_pinballGrad {Ω : Type*} {m : MeasurableSpace Ω} (α : ℝ)
    {S s : Ω → ℝ} (hS : Measurable[m] S) (hs : Measurable[m] s) :
    Measurable[m] (fun ω ↦ pinballGrad α (S ω) (s ω)) := by
  have hm : Measurable[m] (fun ω ↦ miscoverage (S ω) (s ω)) := by
    have hset : MeasurableSet[m] {ω : Ω | s ω < S ω} := measurableSet_lt hs hS
    have heq : (fun ω ↦ miscoverage (S ω) (s ω)) =
        {ω : Ω | s ω < S ω}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases h : s ω < S ω
      · simp [h]
      · simp [h, not_lt.mp h]
    rw [heq]
    exact measurable_const.indicator hset
  have hdef : (fun ω ↦ pinballGrad α (S ω) (s ω)) = fun ω ↦ α - miscoverage (S ω) (s ω) :=
    funext fun ω ↦ pinballGrad_def α (S ω) (s ω)
  rw [hdef]
  exact measurable_const.sub hm

private lemma measurable_cbceProb {Ω : Type*} {m : MeasurableSpace Ω} {w : ℕ → Ω → ℝ}
    (hw : ∀ j, Measurable[m] (w j)) (g t i : ℕ) :
    Measurable[m] (fun ω ↦ cbceProbFromWeights g t (fun j ↦ w j ω) i) := by
  simp_rw [cbceProbFromWeights_eq]
  by_cases hi : i ∈ activeExperts g t
  · simp only [hi, ↓reduceIte]
    have hunnorm (j : ℕ) : Measurable[m] (fun ω ↦ cbcePrior j * max (w j ω) 0) :=
      measurable_const.mul ((hw j).max measurable_const)
    have hZ : Measurable[m] (fun ω ↦ ∑ j ∈ activeExperts g t, cbcePrior j * max (w j ω) 0) :=
      Finset.measurable_sum _ fun j _ ↦ hunnorm j
    exact Measurable.ite (measurableSet_lt measurable_const hZ)
      ((hunnorm i).div hZ) measurable_const
  · simp [hi, measurable_const]

private lemma measurable_saocpStep {Ω : Type*} [m₀ : MeasurableSpace Ω] (ℱ : Filtration ℕ m₀)
    {S : ℕ → Ω → ℝ} (hS_past : ∀ j, 1 ≤ j → Measurable[ℱ (j + 1)] (S j))
    (α D η lossScale : ℝ) (ktShift g n : ℕ) :
    Measurable[ℱ (n + 1)] (fun ω ↦ (saocpStep α D η lossScale ktShift g (S · ω) n).pred) ∧
    (∀ i, Measurable[ℱ (n + 1)]
      (fun ω ↦ (saocpStep α D η lossScale ktShift g (S · ω) n).expertPred i)) ∧
    (∀ i, Measurable[ℱ (n + 1)]
      (fun ω ↦ (saocpStep α D η lossScale ktShift g (S · ω) n).expertGradSq i)) ∧
    (∀ i, Measurable[ℱ (n + 1)]
      (fun ω ↦ (saocpStep α D η lossScale ktShift g (S · ω) n).weight i)) ∧
    (∀ i, Measurable[ℱ (n + 1)]
      (fun ω ↦ (saocpStep α D η lossScale ktShift g (S · ω) n).sumG i)) ∧
    (∀ i, Measurable[ℱ (n + 1)]
      (fun ω ↦ (saocpStep α D η lossScale ktShift g (S · ω) n).sumWG i)) := by
  induction n with
  | zero =>
    simp_rw [saocpStep_zero_eq]
    exact ⟨measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const,
      fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
  | succ t ih =>
    obtain ⟨hpred, hexp, hgsq, hw, hsg, hswg⟩ := ih
    have hle : ℱ (t + 1) ≤ ℱ (t + 2) := ℱ.mono (by omega)
    have hSn : Measurable[ℱ (t + 2)] (S (t + 1)) := hS_past (t + 1) (by omega)
    let sExpB (i : ℕ) (ω : Ω) : ℝ :=
      if i = t + 1 then (saocpStep α D η lossScale ktShift g (S · ω) t).pred
      else (saocpStep α D η lossScale ktShift g (S · ω) t).expertPred i
    let gsqB (i : ℕ) (ω : Ω) : ℝ :=
      if i = t + 1 then 0 else (saocpStep α D η lossScale ktShift g (S · ω) t).expertGradSq i
    let wB (i : ℕ) (ω : Ω) : ℝ :=
      if i = t + 1 then 0 else (saocpStep α D η lossScale ktShift g (S · ω) t).weight i
    let sgB (i : ℕ) (ω : Ω) : ℝ :=
      if i = t + 1 then 0 else (saocpStep α D η lossScale ktShift g (S · ω) t).sumG i
    let swgB (i : ℕ) (ω : Ω) : ℝ :=
      if i = t + 1 then 0 else (saocpStep α D η lossScale ktShift g (S · ω) t).sumWG i
    have hsExpB (i : ℕ) : Measurable[ℱ (t + 1)] (sExpB i) := by
      by_cases hi : i = t + 1 <;> simp [sExpB, hi, hpred, hexp i]
    have hgsqB (i : ℕ) : Measurable[ℱ (t + 1)] (gsqB i) := by
      by_cases hi : i = t + 1 <;> simp [gsqB, hi, measurable_const, hgsq i]
    have hwB (i : ℕ) : Measurable[ℱ (t + 1)] (wB i) := by
      by_cases hi : i = t + 1 <;> simp [wB, hi, measurable_const, hw i]
    have hsgB (i : ℕ) : Measurable[ℱ (t + 1)] (sgB i) := by
      by_cases hi : i = t + 1 <;> simp [sgB, hi, measurable_const, hsg i]
    have hswgB (i : ℕ) : Measurable[ℱ (t + 1)] (swgB i) := by
      by_cases hi : i = t + 1 <;> simp [swgB, hi, measurable_const, hswg i]
    have hsHat : Measurable[ℱ (t + 1)] (fun ω ↦
        if t + 1 = 1 then (0 : ℝ)
        else ∑ i ∈ activeExperts g (t + 1),
          cbceProbFromWeights g (t + 1) (fun j ↦ wB j ω) i * sExpB i ω) := by
      by_cases ht1 : t + 1 = 1
      · simp [ht1, measurable_const]
      · simp only [ht1, ↓reduceIte]
        exact Finset.measurable_sum _ fun i _ ↦ (measurable_cbceProb hwB g (t + 1) i).mul (hsExpB i)
    have hsHat2 := hsHat.mono hle le_rfl
    have hlMeta : Measurable[ℱ (t + 2)] (fun ω ↦ pinballLoss α (S (t + 1) ω)
        (if t + 1 = 1 then (0 : ℝ)
        else ∑ i ∈ activeExperts g (t + 1),
          cbceProbFromWeights g (t + 1) (fun j ↦ wB j ω) i * sExpB i ω)) := by
      simp_rw [pinballLoss_def]
      exact (Statistics.measurable_quantileLoss (1 - α)).comp (hSn.sub hsHat2)
    have hgrad (i : ℕ) : Measurable[ℱ (t + 2)]
        (fun ω ↦ pinballGrad α (S (t + 1) ω) (sExpB i ω)) :=
      measurable_pinballGrad α hSn ((hsExpB i).mono hle le_rfl)
    have hgsqNew (i : ℕ) : Measurable[ℱ (t + 2)]
        (fun ω ↦ gsqB i ω + (pinballGrad α (S (t + 1) ω) (sExpB i ω)) ^ 2) :=
      ((hgsqB i).mono hle le_rfl).add ((hgrad i).pow_const 2)
    have hcoin (i : ℕ) : Measurable[ℱ (t + 2)] (fun ω ↦
        let diff := (pinballLoss α (S (t + 1) ω)
            (if t + 1 = 1 then (0 : ℝ)
            else ∑ k ∈ activeExperts g (t + 1),
              cbceProbFromWeights g (t + 1) (fun j ↦ wB j ω) k * sExpB k ω) -
          pinballLoss α (S (t + 1) ω) (sExpB i ω)) / lossScale
        if 0 < wB i ω then diff else max diff 0) := by
      have hlExp : Measurable[ℱ (t + 2)]
          (fun ω ↦ pinballLoss α (S (t + 1) ω) (sExpB i ω)) := by
        simp_rw [pinballLoss_def]
        exact (Statistics.measurable_quantileLoss (1 - α)).comp
          (hSn.sub ((hsExpB i).mono hle le_rfl))
      have hdiff := (hlMeta.sub hlExp).div_const lossScale
      exact Measurable.ite (measurableSet_lt measurable_const ((hwB i).mono hle le_rfl))
        hdiff (hdiff.max measurable_const)
    simp_rw [saocpStep_succ_eq]
    refine ⟨hsHat2, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi : i ∈ activeExperts g (t + 1)
      · simp only [hi, ↓reduceIte]
        have hsB2 := (hsExpB i).mono hle le_rfl
        have hstep : Measurable[ℱ (t + 2)] (fun ω ↦ sExpB i ω -
            η * pinballGrad α (S (t + 1) ω) (sExpB i ω) /
              Real.sqrt (gsqB i ω + (pinballGrad α (S (t + 1) ω) (sExpB i ω)) ^ 2)) :=
          hsB2.sub (((measurable_const (a := η)).mul (hgrad i)).div
            (Real.continuous_sqrt.measurable.comp (hgsqNew i)))
        exact Measurable.ite (measurableSet_eq_fun (hgsqNew i) measurable_const) hsB2 hstep
      · simp only [hi, ↓reduceIte]; exact (hsExpB i).mono hle le_rfl
    · by_cases hi : i ∈ activeExperts g (t + 1)
      · simp only [hi, ↓reduceIte]; exact hgsqNew i
      · simp only [hi, ↓reduceIte]; exact (hgsqB i).mono hle le_rfl
    · by_cases hi : i ∈ activeExperts g (t + 1)
      · simp only [hi, ↓reduceIte, cbceWeightUpdate_eq]
        have hsgA := ((hsgB i).mono hle le_rfl).add (hcoin i)
        have hswgA := ((hswgB i).mono hle le_rfl).add (((hwB i).mono hle le_rfl).mul (hcoin i))
        exact (measurable_const.mul hsgA).mul (measurable_const.add hswgA)
      · simp only [hi, ↓reduceIte]; exact (hwB i).mono hle le_rfl
    · by_cases hi : i ∈ activeExperts g (t + 1)
      · simp only [hi, ↓reduceIte]; exact ((hsgB i).mono hle le_rfl).add (hcoin i)
      · simp only [hi, ↓reduceIte]; exact (hsgB i).mono hle le_rfl
    · by_cases hi : i ∈ activeExperts g (t + 1)
      · simp only [hi, ↓reduceIte]
        exact ((hswgB i).mono hle le_rfl).add (((hwB i).mono hle le_rfl).mul (hcoin i))
      · simp only [hi, ↓reduceIte]; exact (hswgB i).mono hle le_rfl

/-- Whenever each past true radius `S j` (`j ≥ 1`) is `ℱ (j + 1)`-measurable (matching
`ℱ_t = σ({X_i, ŝ_i, S_i}_{i ≤ t-1}, X_t)` in `distribution-aware.tex:7`), the SAOCP prediction
process `saocpPred` is adapted to `ℱ`. -/
theorem adapted_saocpPred {Ω : Type*} [m₀ : MeasurableSpace Ω] (ℱ : Filtration ℕ m₀)
    {S : ℕ → Ω → ℝ} (hS_past : ∀ j, 1 ≤ j → Measurable[ℱ (j + 1)] (S j))
    (α D η lossScale : ℝ) (ktShift g : ℕ) :
    Adapted ℱ (fun t ω ↦ saocpPred α D η lossScale ktShift g (S · ω) t) := by
  intro t
  rcases t with _ | _ | m
  · dsimp only; simp_rw [saocpPred_zero]; exact measurable_const
  · change Measurable[ℱ 1] (fun ω ↦ saocpPred α D η lossScale ktShift g (S · ω) 1)
    simp_rw [saocpPred_one]; exact measurable_const
  · dsimp only
    have hm := measurable_saocpStep ℱ hS_past α D η lossScale ktShift g (m + 1)
    have hsExpB (i : ℕ) : Measurable[ℱ (m + 2)] (fun ω ↦
        if i = m + 2 then (saocpStep α D η lossScale ktShift g (S · ω) (m + 1)).pred
        else (saocpStep α D η lossScale ktShift g (S · ω) (m + 1)).expertPred i) := by
      by_cases hi : i = m + 2 <;> simp [hi, hm.1, hm.2.1 i]
    have hwB (i : ℕ) : Measurable[ℱ (m + 2)] (fun ω ↦
        if i = m + 2 then (0 : ℝ)
        else (saocpStep α D η lossScale ktShift g (S · ω) (m + 1)).weight i) := by
      by_cases hi : i = m + 2 <;> simp [hi, measurable_const, hm.2.2.2.1 i]
    have hsum : Measurable[ℱ (m + 2)] (fun ω ↦ ∑ i ∈ activeExperts g (m + 2),
        cbceProbFromWeights g (m + 2)
          (fun j ↦ if j = m + 2 then 0
            else (saocpStep α D η lossScale ktShift g (S · ω) (m + 1)).weight j) i *
        (if i = m + 2 then (saocpStep α D η lossScale ktShift g (S · ω) (m + 1)).pred
          else (saocpStep α D η lossScale ktShift g (S · ω) (m + 1)).expertPred i)) :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_cbceProb hwB g (m + 2) i).mul (hsExpB i)
    have heq : (fun ω ↦ saocpPred α D η lossScale ktShift g (S · ω) (m + 2)) =
        fun ω ↦ ∑ i ∈ activeExperts g (m + 2),
          cbceProbFromWeights g (m + 2)
            (fun j ↦ if j = m + 2 then 0
              else (saocpStep α D η lossScale ktShift g (S · ω) (m + 1)).weight j) i *
          (if i = m + 2 then (saocpStep α D η lossScale ktShift g (S · ω) (m + 1)).pred
            else (saocpStep α D η lossScale ktShift g (S · ω) (m + 1)).expertPred i) := by
      ext ω
      rw [saocpPred_eq_step, saocpStep_succ_eq]
      simp
    rw [heq]
    exact hsum

/-- Iterates of `saocpNormPred` at any `t : ℕ` (`0 ≤ t`) lie in `[-(D / √3), D + D / √3]`
whenever `S j ∈ [0, D]` for `1 ≤ j ≤ t`. -/
theorem saocpNormPred_mem_Icc {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 < D)
    {g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {t : ℕ}
    (hS : ∀ j ∈ Finset.Icc 1 t, S j ∈ Set.Icc 0 D) :
    saocpNormPred α D g S t ∈ Set.Icc (-(D / Real.sqrt 3)) (D + D / Real.sqrt 3) := by
  have hη : 0 < D / Real.sqrt 3 := div_pos hD (Real.sqrt_pos.mpr (by norm_num))
  rw [saocpNormPred_def]
  exact saocpPred_mem_Icc_general hα0 hα1 hD.le hη hg hS t le_rfl

/-- Canonical `OnlineConformalProcess` produced by running SAOCP (`saocpPred`) on a sequential
radius process `S` whose past values `S_j` are `ℱ_{j+1}`-measurable. -/
@[expose] noncomputable def saocpOnlineConformalProcess {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀)
    (S : ℕ → Ω → ℝ) (α D η lossScale : ℝ) (ktShift g : ℕ)
    (hS_meas : ∀ t, Measurable (S t))
    (hS_past : ∀ j, 1 ≤ j → Measurable[ℱ (j + 1)] (S j))
    (hS_Icc : ∀ t, ∀ᵐ ω ∂P, S t ω ∈ Set.Icc 0 D) : OnlineConformalProcess P D :=
  OnlineConformalProcess.ofAdapted P ℱ S
    (fun t ω ↦ saocpPred α D η lossScale ktShift g (S · ω) t)
    (adapted_saocpPred ℱ hS_past α D η lossScale ktShift g)
    hS_meas hS_Icc

end OnlineProcess

/-! ### 2. Regular Conditional Density Assumptions (`ass:pdf_ub`, `ass:pdf_lb`) -/

section ConditionalDensities

/-- **Assumption C.1 (`ass:pdf_ub`, `distribution-aware.tex:14-17`)**:
`0 < D`, `0 < L`, and for every `t ∈ [1..T]`, there exists a jointly `(ℱ t).prod borel`-measurable
conditional density `f : Ω → ℝ → ℝ` such that for `P`-a.e. `ω`, the conditional law
`(condExpKernel P (ℱ t) ω).map (S t)` equals `volume.withDensity (fun s ↦ ENNReal.ofReal (f ω s))`
with `0 ≤ f ω s`, `f ω s = 0` outside `[0, D]`, and `f ω s ≤ L / D` on `[0, D]`. -/
def HasCondDensityUB {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀) (S : ℕ → Ω → ℝ)
    (D L : ℝ) (T : ℕ) : Prop :=
  0 < D ∧ 0 < L ∧ ∀ t ∈ Finset.Icc 1 T,
    ∃ f : Ω → ℝ → ℝ,
      @Measurable (Ω × ℝ) ℝ ((ℱ t).prod inferInstance) inferInstance (Function.uncurry f) ∧
      ∀ᵐ ω ∂P,
        (condExpKernel P (ℱ t) ω).map (S t) =
          volume.withDensity (fun s ↦ ENNReal.ofReal (f ω s)) ∧
        (∀ s, 0 ≤ f ω s) ∧
        (∀ s, s ∉ Set.Icc 0 D → f ω s = 0) ∧
        (∀ s ∈ Set.Icc 0 D, f ω s ≤ L / D)

/-- Unfolding lemma for `HasCondDensityUB`. -/
theorem HasCondDensityUB_def {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀) (S : ℕ → Ω → ℝ)
    (D L : ℝ) (T : ℕ) :
    HasCondDensityUB P ℱ S D L T ↔
      0 < D ∧ 0 < L ∧ ∀ t ∈ Finset.Icc 1 T,
        ∃ f : Ω → ℝ → ℝ,
          @Measurable (Ω × ℝ) ℝ ((ℱ t).prod inferInstance) inferInstance (Function.uncurry f) ∧
          ∀ᵐ ω ∂P,
            (condExpKernel P (ℱ t) ω).map (S t) =
              volume.withDensity (fun s ↦ ENNReal.ofReal (f ω s)) ∧
            (∀ s, 0 ≤ f ω s) ∧
            (∀ s, s ∉ Set.Icc 0 D → f ω s = 0) ∧
            (∀ s ∈ Set.Icc 0 D, f ω s ≤ L / D) := Iff.rfl

/-- **Assumption C.2 (`ass:pdf_lb`, `distribution-aware.tex:19-31`)**:
`0 < D`, `0 < b`, `2 ≤ q`, and for every `t ∈ [1..T]`, `0 < Δ t` and there exists a jointly
`(ℱ t).prod borel`-measurable conditional density `f : Ω → ℝ → ℝ` of
`(condExpKernel P (ℱ t) ω).map (S t)` supported on `[0, D]` such that for `P`-a.e. `ω`,
`[s*_t(ω) - Δ_t, s*_t(ω) + Δ_t] ⊆ [0, D]` and
`(2 * b / D) * |2 * (s - s*_t(ω)) / D| ^ (q - 2) ≤ f ω s` on `[s*_t(ω) - Δ_t, s*_t(ω) + Δ_t]`. -/
def HasCondDensityLB {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀) (S : ℕ → Ω → ℝ)
    (α D b q : ℝ) (Δ : ℕ → ℝ) (T : ℕ) : Prop :=
  0 < D ∧ 0 < b ∧ 2 ≤ q ∧ ∀ t ∈ Finset.Icc 1 T, 0 < Δ t ∧
    ∃ f : Ω → ℝ → ℝ,
      @Measurable (Ω × ℝ) ℝ ((ℱ t).prod inferInstance) inferInstance (Function.uncurry f) ∧
      ∀ᵐ ω ∂P,
        (condExpKernel P (ℱ t) ω).map (S t) =
          volume.withDensity (fun s ↦ ENNReal.ofReal (f ω s)) ∧
        (∀ s, 0 ≤ f ω s) ∧
        (∀ s, s ∉ Set.Icc 0 D → f ω s = 0) ∧
        Set.Icc (condQuantile P ℱ S α t ω - Δ t) (condQuantile P ℱ S α t ω + Δ t) ⊆
          Set.Icc 0 D ∧
        (∀ s ∈ Set.Icc (condQuantile P ℱ S α t ω - Δ t) (condQuantile P ℱ S α t ω + Δ t),
          (2 * b / D) * |2 * (s - condQuantile P ℱ S α t ω) / D| ^ (q - 2) ≤ f ω s)

/-- Unfolding lemma for `HasCondDensityLB`. -/
theorem HasCondDensityLB_def {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀) (S : ℕ → Ω → ℝ)
    (α D b q : ℝ) (Δ : ℕ → ℝ) (T : ℕ) :
    HasCondDensityLB P ℱ S α D b q Δ T ↔
      0 < D ∧ 0 < b ∧ 2 ≤ q ∧ ∀ t ∈ Finset.Icc 1 T, 0 < Δ t ∧
        ∃ f : Ω → ℝ → ℝ,
          @Measurable (Ω × ℝ) ℝ ((ℱ t).prod inferInstance) inferInstance (Function.uncurry f) ∧
          ∀ᵐ ω ∂P,
            (condExpKernel P (ℱ t) ω).map (S t) =
              volume.withDensity (fun s ↦ ENNReal.ofReal (f ω s)) ∧
            (∀ s, 0 ≤ f ω s) ∧
            (∀ s, s ∉ Set.Icc 0 D → f ω s = 0) ∧
            Set.Icc (condQuantile P ℱ S α t ω - Δ t) (condQuantile P ℱ S α t ω + Δ t) ⊆
              Set.Icc 0 D ∧
            (∀ s ∈ Set.Icc (condQuantile P ℱ S α t ω - Δ t) (condQuantile P ℱ S α t ω + Δ t),
              (2 * b / D) * |2 * (s - condQuantile P ℱ S α t ω) / D| ^ (q - 2) ≤ f ω s) := Iff.rfl

/-- Minimum radius margin `Δ_I = min {Δ_t : t ∈ [τ..τ + k - 1]}`
(`distribution-aware.tex:45,61`). -/
noncomputable def intervalMinDelta (Δ : ℕ → ℝ) (τ k : ℕ) : ℝ :=
  if hk : (Finset.Icc τ (τ + k - 1)).Nonempty then
    (Finset.Icc τ (τ + k - 1)).inf' hk Δ
  else 0

/-- Unfolding lemma for `intervalMinDelta`. -/
theorem intervalMinDelta_def (Δ : ℕ → ℝ) (τ k : ℕ) :
    intervalMinDelta Δ τ k =
      if hk : (Finset.Icc τ (τ + k - 1)).Nonempty then
        (Finset.Icc τ (τ + k - 1)).inf' hk Δ
      else 0 := by rfl

/-- Positivity of `intervalMinDelta Δ τ k` when `[τ..τ + k - 1] ⊆ [1..T]` is nonempty and each
`Δ t > 0` on `[1..T]`. -/
theorem intervalMinDelta_pos {Δ : ℕ → ℝ} {τ k T : ℕ} (hτ : 1 ≤ τ) (hk : 1 ≤ k)
    (hT : τ + k - 1 ≤ T) (hΔ : ∀ t ∈ Finset.Icc 1 T, 0 < Δ t) :
    0 < intervalMinDelta Δ τ k := by
  have hne : (Finset.Icc τ (τ + k - 1)).Nonempty :=
    ⟨τ, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  rw [intervalMinDelta_def, dite_eq_left hne, Finset.lt_inf'_iff]
  intro t ht
  rw [Finset.mem_Icc] at ht
  exact hΔ t (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Every `t ∈ [τ..τ + k - 1]` satisfies `intervalMinDelta Δ τ k ≤ Δ t`. -/
theorem intervalMinDelta_le {Δ : ℕ → ℝ} {τ k t : ℕ}
    (ht : t ∈ Finset.Icc τ (τ + k - 1)) :
    intervalMinDelta Δ τ k ≤ Δ t := by
  have hne : (Finset.Icc τ (τ + k - 1)).Nonempty := ⟨t, ht⟩
  rw [intervalMinDelta_def, dite_eq_left hne]
  exact Finset.inf'_le Δ ht

/-- **Conditional CDF Lipschitzness and exact quantile level (`distribution-aware.tex:90,109`)**:
For any probability measure `ν = volume.withDensity (fun s ↦ ENNReal.ofReal (g s))` with density
`0 ≤ g ≤ L / D` supported on `[0, D]`, `cdf ν` is `(L / D)`-Lipschitz on `ℝ` and achieves exact
level `cdf ν (ν.quantile (1 - α)) = 1 - α` for `α ∈ (0, 1)`. -/
theorem condCDF_lipschitz_of_ub {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ}
    {D L α : ℝ} (hν : ν = volume.withDensity (fun s ↦ ENNReal.ofReal (g s)))
    (hg_nn : ∀ s, 0 ≤ g s) (hg_supp : ∀ s, s ∉ Set.Icc 0 D → g s = 0)
    (hg_ub : ∀ s ∈ Set.Icc 0 D, g s ≤ L / D) (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ s₁ s₂ : ℝ, |cdf ν s₁ - cdf ν s₂| ≤ (L / D) * |s₁ - s₂|) ∧
      cdf ν (ν.quantile (1 - α)) = 1 - α := by
  have hLD_nn : 0 ≤ L / D := by
    by_cases hD0 : 0 ≤ D
    · exact (hg_nn 0).trans (hg_ub 0 ⟨le_rfl, hD0⟩)
    · exfalso
      have hemp : Set.Icc (0 : ℝ) D = ∅ := Set.Icc_eq_empty hD0
      have hg0 : ∀ s, ENNReal.ofReal (g s) = 0 := fun s ↦ by
        rw [hg_supp s (by simp [hemp]), ENNReal.ofReal_zero]
      have hν0 : ν Set.univ = 0 := by
        rw [hν, withDensity_apply _ MeasurableSet.univ]; simp [hg0]
      exact one_ne_zero (measure_univ.symm.trans hν0)
  have hg_all : ∀ s, g s ≤ L / D := fun s ↦ by
    by_cases hs : s ∈ Set.Icc 0 D
    · exact hg_ub s hs
    · rw [hg_supp s hs]; exact hLD_nn
  have hmono_lip : ∀ a b : ℝ, a ≤ b → cdf ν b - cdf ν a ≤ (L / D) * (b - a) := by
    intro a b hab
    rw [← Measure.measureReal_Ioc_eq_cdf_sub ν hab, measureReal_def]
    have hle : ν (Set.Ioc a b) ≤ ENNReal.ofReal ((L / D) * (b - a)) := by
      rw [hν, withDensity_apply _ measurableSet_Ioc]
      calc ∫⁻ s in Set.Ioc a b, ENNReal.ofReal (g s) ∂volume
          ≤ ∫⁻ _s in Set.Ioc a b, ENNReal.ofReal (L / D) ∂volume :=
            lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (hg_all s)
        _ = ENNReal.ofReal (L / D) * volume (Set.Ioc a b) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ = ENNReal.ofReal ((L / D) * (b - a)) := by
            rw [Real.volume_Ioc, ← ENNReal.ofReal_mul hLD_nn]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hLD_nn (sub_nonneg.mpr hab)))
  have hnoAtoms : NullSingletonClass ν :=
    ⟨fun x ↦ hν ▸ withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩
  refine ⟨fun s₁ s₂ ↦ ?_, Measure.cdf_quantile_of_noAtoms ν (sub_pos.mpr hα1) (sub_lt_self 1 hα0)⟩
  rcases le_total s₁ s₂ with h12 | h21
  · have hnn : 0 ≤ cdf ν s₂ - cdf ν s₁ := sub_nonneg.mpr (monotone_cdf ν h12)
    rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact hmono_lip s₁ s₂ h12
  · have hnn : 0 ≤ cdf ν s₁ - cdf ν s₂ := sub_nonneg.mpr (monotone_cdf ν h21)
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hmono_lip s₂ s₁ h21

end ConditionalDensities

/-! ### 3. Self-Calibration Inequality (`lem:regret_distance`) -/

section SelfCalibration

/-- Any nonnegative measurable Lebesgue density `g` of a probability measure `ν` on `ℝ` is
Lebesgue integrable. -/
theorem integrable_density_of_prob {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ}
    (hν : ν = volume.withDensity (fun s ↦ ENNReal.ofReal (g s)))
    (hg_meas : Measurable g) (hg_nn : ∀ s, 0 ≤ g s) :
    Integrable g volume := by
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  have heq : (fun s ↦ (‖g s‖ₑ : ℝ≥0∞)) = fun s ↦ ENNReal.ofReal (g s) := by
    ext s; rw [Real.eNorm_eq_ofReal (hg_nn s)]
  rw [HasFiniteIntegral, heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← hν, measure_univ]
  exact ENNReal.one_lt_top

/-- If `ν = volume.withDensity (fun s ↦ ENNReal.ofReal (g s))` with `g = 0` outside `[0, D]`, then
`s ∈ [0, D]` for `ν`-a.e. `s`. -/
theorem ae_mem_Icc_of_density_supp {ν : Measure ℝ} {g : ℝ → ℝ} {D : ℝ}
    (hν : ν = volume.withDensity (fun s ↦ ENNReal.ofReal (g s)))
    (hg_supp : ∀ s, s ∉ Set.Icc 0 D → g s = 0) :
    ∀ᵐ s ∂ν, s ∈ Set.Icc 0 D := by
  rw [ae_iff, show {a : ℝ | a ∉ Set.Icc 0 D} = (Set.Icc 0 D)ᶜ from rfl, hν,
    withDensity_apply _ measurableSet_Icc.compl]
  exact setLIntegral_eq_zero measurableSet_Icc.compl fun s hs ↦ by
    simp [hg_supp s hs]

/-- Any probability measure `ν` on `ℝ` supported `ν`-a.e. on `[0, D]` integrates `id`. -/
theorem integrable_id_of_ae_mem_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν] {D : ℝ}
    (hsupp : ∀ᵐ s ∂ν, s ∈ Set.Icc 0 D) :
    Integrable (id : ℝ → ℝ) ν := by
  refine Integrable.of_bound aestronglyMeasurable_id |D| ?_
  filter_upwards [hsupp] with s hs
  rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [abs_nonneg D, hs.1], hs.2.trans (le_abs_self D)⟩

private lemma setIntegral_sub_mul_rpow {m δ q : ℝ} (hq : 2 ≤ q) (hm : 0 < m) :
    ∫ u in Set.Ioc 0 m, (δ - u) * u ^ (q - 2) ∂volume =
      δ * (m ^ (q - 1) / (q - 1)) - m ^ q / q := by
  rw [← intervalIntegral.integral_of_le hm.le]
  have hcongr : Set.EqOn (fun u : ℝ ↦ (δ - u) * u ^ (q - 2))
      (fun u : ℝ ↦ δ * u ^ (q - 2) - u ^ (q - 1)) (Set.uIoc 0 m) := by
    intro u hu
    rw [Set.uIoc_of_le hm.le] at hu
    calc (δ - u) * u ^ (q - 2)
        = δ * u ^ (q - 2) - u ^ (1 : ℝ) * u ^ (q - 2) := by rw [Real.rpow_one]; ring
      _ = δ * u ^ (q - 2) - u ^ (1 + (q - 2)) := by rw [← Real.rpow_add hu.1]
      _ = δ * u ^ (q - 2) - u ^ (q - 1) := by ring_nf
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ hcongr hu)]
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ δ * u ^ (q - 2)) volume 0 m :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 2)).const_mul δ
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (q - 1)) volume 0 m :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 1)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < q - 2)),
    integral_rpow (Or.inl (by linarith : -1 < q - 1))]
  have hq1_pos : (0 : ℝ) < q - 1 := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have he1 : q - 2 + 1 = q - 1 := by ring
  have he2 : q - 1 + 1 = q := by ring
  rw [he1, he2, Real.zero_rpow hq1_pos.ne', Real.zero_rpow hq_pos.ne', sub_zero, sub_zero]

/-- On any bounded interval `Set.Ioc a b`, the product of an integrable density `g` with an affine
function `y ↦ c * y + d` is integrable. -/
theorem integrableOn_mul_linear_Ioc {g : ℝ → ℝ} (hg : Integrable g volume) {a b c d : ℝ} :
    IntegrableOn (fun y ↦ g y * (c * y + d)) (Set.Ioc a b) volume := by
  have hcont : Continuous (fun y : ℝ ↦ c * y + d) := by fun_prop
  have hbd : ∀ᵐ y ∂(volume.restrict (Set.Ioc a b)),
      ‖c * y + d‖ ≤ |c| * max |a| |b| + |d| := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ ?_
    rw [Real.norm_eq_abs]
    have hy_le : |y| ≤ max |a| |b| := by
      rw [abs_le]
      exact ⟨by linarith [hy.1, neg_abs_le a, le_max_left |a| |b|],
        hy.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
    calc |c * y + d| ≤ |c * y| + |d| := abs_add_le _ _
      _ = |c| * |y| + |d| := by rw [abs_mul]
      _ ≤ |c| * max |a| |b| + |d| := by gcongr
  exact hg.integrableOn.mul_bdd hcont.aestronglyMeasurable hbd

/-- **One-measure self-calibration with general outer margin `M ≥ 0`**:
For a probability measure `ν` with density `g ≥ 0` supported on `[0, D]` satisfying the polynomial
lower bound `(2 * b / D) * |2 * (y - s*) / D| ^ (q - 2) ≤ g y` on `[s* - Δ, s* + Δ] ⊆ [0, D]`
around `s* = ν.quantile (1 - α)`, every `s ∈ [-M * D, (1 + M) * D]` satisfies
`|(s - s*) / D| ^ q ≤ (1 + M) ^ (q - 1) * (2 * q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ q *
  ∫ z, (pinballLoss α z s - pinballLoss α z s*) ∂ν`. -/
theorem selfCalibration_oneMeasure_margin {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ}
    {α D b q Δ M s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hb : 0 < b) (hq : 2 ≤ q)
    (hΔ : 0 < Δ) (hM : 0 ≤ M) (hν : ν = volume.withDensity (fun y ↦ ENNReal.ofReal (g y)))
    (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_supp : ∀ y, y ∉ Set.Icc 0 D → g y = 0)
    (hsub : Set.Icc (ν.quantile (1 - α) - Δ) (ν.quantile (1 - α) + Δ) ⊆ Set.Icc 0 D)
    (hg_lb : ∀ y ∈ Set.Icc (ν.quantile (1 - α) - Δ) (ν.quantile (1 - α) + Δ),
      (2 * b / D) * |2 * (y - ν.quantile (1 - α)) / D| ^ (q - 2) ≤ g y)
    (hs : s ∈ Set.Icc (-M * D) ((1 + M) * D)) :
    |(s - ν.quantile (1 - α)) / D| ^ q ≤
      (1 + M) ^ (q - 1) * (2 * q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ q *
        ∫ z, (pinballLoss α z s - pinballLoss α z (ν.quantile (1 - α))) ∂ν := by
  set sStar := ν.quantile (1 - α)
  have hsupp_ae : ∀ᵐ z ∂ν, z ∈ Set.Icc 0 D := ae_mem_Icc_of_density_supp hν hg_supp
  have hsStar_mem : sStar ∈ Set.Icc 0 D :=
    Set.ordConnected_Icc.quantile_mem hsupp_ae (sub_pos.mpr hα1) (sub_lt_self 1 hα0)
  have h2Δ_le_D : 2 * Δ ≤ D := by
    have h1 := (hsub ⟨le_rfl, by linarith⟩).1
    have h2 := (hsub ⟨by linarith, le_rfl⟩).2
    linarith
  have hratio_ge_one : 1 ≤ D / (2 * Δ) := (one_le_div (by positivity)).mpr h2Δ_le_D
  have hnoAtoms : NullSingletonClass ν :=
    ⟨fun x ↦ hν ▸ withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩
  have hcdf_eq : ν.real {z : ℝ | z ≤ sStar} = 1 - α := by
    have h := Measure.cdf_quantile_of_noAtoms ν (sub_pos.mpr hα1) (sub_lt_self 1 hα0)
    rwa [cdf_eq_real] at h
  have hid_int : Integrable (id : ℝ → ℝ) ν := integrable_id_of_ae_mem_Icc hsupp_ae
  have hknight : ∫ z, (pinballLoss α z s - pinballLoss α z sStar) ∂ν =
      ∫ z, (Set.Ioc sStar s).indicator (fun y ↦ s - y) z ∂ν +
        ∫ z, (Set.Ioc s sStar).indicator (fun y ↦ y - s) z ∂ν := by
    simp_rw [pinballLoss_def]
    have hk := Statistics.integral_quantileLoss_sub_sub_quantileLoss_sub hid_int (1 - α) sStar s
    simpa only [id_eq, hcdf_eq, sub_self, mul_zero, zero_add] using hk
  set δ := |s - sStar|
  rcases eq_or_lt_of_le (abs_nonneg (s - sStar)) with hδ0 | hδ_pos
  · have hs_eq : s = sStar := sub_eq_zero.mp (abs_eq_zero.mp hδ0.symm)
    subst hs_eq
    simp [Real.zero_rpow (by linarith : q ≠ 0)]
  · set m := min δ Δ
    have hm_pos : 0 < m := lt_min hδ_pos hΔ
    have hm_le_δ : m ≤ δ := min_le_left _ _
    have hm_le_Δ : m ≤ Δ := min_le_right _ _
    have hg_int : Integrable g volume := integrable_density_of_prob hν hg_meas hg_nn
    have hf_meas : Measurable (fun y ↦ ENNReal.ofReal (g y)) := hg_meas.ennreal_ofReal
    have hf_top : ∀ᵐ y ∂volume, ENNReal.ofReal (g y) < ∞ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    have hexcess_ge :
        (2 * b / D) * (2 / D) ^ (q - 2) * (δ * (m ^ (q - 1) / (q - 1)) - m ^ q / q) ≤
          ∫ z, (pinballLoss α z s - pinballLoss α z sStar) ∂ν := by
      rw [hknight]
      rcases lt_or_ge sStar s with hlt | hle
      · have hδ_eq : δ = s - sStar := abs_of_pos (sub_pos.mpr hlt)
        have hemp : Set.Ioc s sStar = ∅ := Set.Ioc_eq_empty (not_lt.mpr hlt.le)
        rw [hemp, Set.indicator_empty, integral_zero, add_zero, hν,
          integral_withDensity_eq_integral_toReal_smul hf_meas hf_top]
        have hrew : (fun x ↦ (ENNReal.ofReal (g x)).toReal •
            (Set.Ioc sStar s).indicator (fun y ↦ s - y) x) =
            (Set.Ioc sStar s).indicator (fun y ↦ g y * (s - y)) := by
          ext x; rw [ENNReal.toReal_ofReal (hg_nn x), smul_eq_mul]
          by_cases hx : x ∈ Set.Ioc sStar s <;> simp [hx]
        rw [hrew, integral_indicator measurableSet_Ioc]
        have hsub_m : Set.Ioc sStar (sStar + m) ⊆ Set.Ioc sStar s :=
          fun y hy ↦ ⟨hy.1, hy.2.trans (by linarith)⟩
        have hint_upper : IntegrableOn (fun y ↦ g y * (s - y)) (Set.Ioc sStar s) volume := by
          simpa only [neg_one_mul, neg_add_eq_sub] using
            integrableOn_mul_linear_Ioc hg_int (a := sStar) (b := s) (c := -1) (d := s)
        have hstep1 : ∫ y in Set.Ioc sStar (sStar + m), g y * (s - y) ∂volume ≤
            ∫ y in Set.Ioc sStar s, g y * (s - y) ∂volume :=
          setIntegral_mono_set hint_upper
            ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦
              mul_nonneg (hg_nn y) (by linarith [hy.2]))
            hsub_m.eventuallySubset
        have hint_lower : IntegrableOn
            (fun y ↦ (2 * b / D) * (2 / D) ^ (q - 2) * ((s - y) * (y - sStar) ^ (q - 2)))
            (Set.Ioc sStar (sStar + m)) volume := by
          have hcont : ContinuousOn
              (fun y ↦ (2 * b / D) * (2 / D) ^ (q - 2) * ((s - y) * (y - sStar) ^ (q - 2)))
              (Set.Icc sStar (sStar + m)) :=
            ContinuousOn.mul continuousOn_const (ContinuousOn.mul (by fun_prop)
              ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦
                Or.inr (by linarith)))
          exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have hstep2 : ∫ y in Set.Ioc sStar (sStar + m),
              (2 * b / D) * (2 / D) ^ (q - 2) * ((s - y) * (y - sStar) ^ (q - 2)) ∂volume ≤
            ∫ y in Set.Ioc sStar (sStar + m), g y * (s - y) ∂volume := by
          refine setIntegral_mono_on hint_lower (hint_upper.mono_set hsub_m) measurableSet_Ioc
            fun y hy ↦ ?_
          have hy_lb := hg_lb y ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hy_nn : 0 ≤ y - sStar := by linarith [hy.1]
          have hsy_nn : 0 ≤ s - y := by linarith [hy.2]
          have habs : |2 * (y - sStar) / D| ^ (q - 2) =
              (2 / D) ^ (q - 2) * (y - sStar) ^ (q - 2) := by
            rw [show 2 * (y - sStar) / D = (2 / D) * (y - sStar) by ring,
              abs_of_nonneg (mul_nonneg (by positivity) hy_nn),
              Real.mul_rpow (by positivity) hy_nn]
          rw [habs] at hy_lb
          nlinarith
        have hcalc : ∫ y in Set.Ioc sStar (sStar + m),
              (2 * b / D) * (2 / D) ^ (q - 2) * ((s - y) * (y - sStar) ^ (q - 2)) ∂volume =
            (2 * b / D) * (2 / D) ^ (q - 2) * (δ * (m ^ (q - 1) / (q - 1)) - m ^ q / q) := by
          rw [integral_const_mul,
            ← intervalIntegral.integral_of_le (by linarith : sStar ≤ sStar + m)]
          have hrew2 : (fun y ↦ (s - y) * (y - sStar) ^ (q - 2)) =
              fun y ↦ (δ - (y - sStar)) * (y - sStar) ^ (q - 2) := by
            ext y; rw [hδ_eq]; ring
          rw [hrew2,
            intervalIntegral.integral_comp_sub_right (fun u ↦ (δ - u) * u ^ (q - 2)) sStar,
            sub_self, add_sub_cancel_left, intervalIntegral.integral_of_le hm_pos.le,
            setIntegral_sub_mul_rpow hq hm_pos]
        exact hcalc ▸ hstep2.trans hstep1
      · have hlt' : s < sStar := lt_of_le_of_ne hle fun heq ↦ hδ_pos.ne' (by simp [heq])
        have hδ_eq : δ = sStar - s := by
          rw [show δ = |s - sStar| from rfl, abs_sub_comm]
          exact abs_of_pos (sub_pos.mpr hlt')
        have hemp : Set.Ioc sStar s = ∅ := Set.Ioc_eq_empty (not_lt.mpr hle)
        rw [hemp, Set.indicator_empty, integral_zero, zero_add, hν,
          integral_withDensity_eq_integral_toReal_smul hf_meas hf_top]
        have hrew : (fun x ↦ (ENNReal.ofReal (g x)).toReal •
            (Set.Ioc s sStar).indicator (fun y ↦ y - s) x) =
            (Set.Ioc s sStar).indicator (fun y ↦ g y * (y - s)) := by
          ext x; rw [ENNReal.toReal_ofReal (hg_nn x), smul_eq_mul]
          by_cases hx : x ∈ Set.Ioc s sStar <;> simp [hx]
        rw [hrew, integral_indicator measurableSet_Ioc]
        have hsub_m : Set.Ioc (sStar - m) sStar ⊆ Set.Ioc s sStar :=
          fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
        have hint_upper : IntegrableOn (fun y ↦ g y * (y - s)) (Set.Ioc s sStar) volume := by
          simpa only [one_mul, ← sub_eq_add_neg] using
            integrableOn_mul_linear_Ioc hg_int (a := s) (b := sStar) (c := 1) (d := -s)
        have hstep1 : ∫ y in Set.Ioc (sStar - m) sStar, g y * (y - s) ∂volume ≤
            ∫ y in Set.Ioc s sStar, g y * (y - s) ∂volume :=
          setIntegral_mono_set hint_upper
            ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦
              mul_nonneg (hg_nn y) (by linarith [hy.1]))
            hsub_m.eventuallySubset
        have hint_lower : IntegrableOn
            (fun y ↦ (2 * b / D) * (2 / D) ^ (q - 2) * ((y - s) * (sStar - y) ^ (q - 2)))
            (Set.Ioc (sStar - m) sStar) volume := by
          have hcont : ContinuousOn
              (fun y ↦ (2 * b / D) * (2 / D) ^ (q - 2) * ((y - s) * (sStar - y) ^ (q - 2)))
              (Set.Icc (sStar - m) sStar) :=
            ContinuousOn.mul continuousOn_const (ContinuousOn.mul (by fun_prop)
              ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦
                Or.inr (by linarith)))
          exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have hstep2 : ∫ y in Set.Ioc (sStar - m) sStar,
              (2 * b / D) * (2 / D) ^ (q - 2) * ((y - s) * (sStar - y) ^ (q - 2)) ∂volume ≤
            ∫ y in Set.Ioc (sStar - m) sStar, g y * (y - s) ∂volume := by
          refine setIntegral_mono_on hint_lower (hint_upper.mono_set hsub_m) measurableSet_Ioc
            fun y hy ↦ ?_
          have hy_lb := hg_lb y ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hy_nn : 0 ≤ sStar - y := by linarith [hy.2]
          have hys_nn : 0 ≤ y - s := by linarith [hy.1]
          have habs : |2 * (y - sStar) / D| ^ (q - 2) =
              (2 / D) ^ (q - 2) * (sStar - y) ^ (q - 2) := by
            rw [show 2 * (y - sStar) / D = -((2 / D) * (sStar - y)) by ring, abs_neg,
              abs_of_nonneg (mul_nonneg (by positivity) hy_nn),
              Real.mul_rpow (by positivity) hy_nn]
          rw [habs] at hy_lb
          nlinarith
        have hcalc : ∫ y in Set.Ioc (sStar - m) sStar,
              (2 * b / D) * (2 / D) ^ (q - 2) * ((y - s) * (sStar - y) ^ (q - 2)) ∂volume =
            (2 * b / D) * (2 / D) ^ (q - 2) * (δ * (m ^ (q - 1) / (q - 1)) - m ^ q / q) := by
          rw [integral_const_mul,
            ← intervalIntegral.integral_of_le (by linarith : sStar - m ≤ sStar)]
          have hrew2 : (fun y ↦ (y - s) * (sStar - y) ^ (q - 2)) =
              fun y ↦ (δ - (sStar - y)) * (sStar - y) ^ (q - 2) := by
            ext y; rw [hδ_eq]; ring
          rw [hrew2,
            intervalIntegral.integral_comp_sub_left (fun u ↦ (δ - u) * u ^ (q - 2)) sStar,
            sub_self, sub_sub_cancel, intervalIntegral.integral_of_le hm_pos.le,
            setIntegral_sub_mul_rpow hq hm_pos]
        exact hcalc ▸ hstep2.trans hstep1
    have hq1_pos : 0 < q - 1 := by linarith
    have hq_pos : 0 < q := by linarith
    have hcore : δ * m ^ (q - 1) / (q * (q - 1)) ≤ δ * (m ^ (q - 1) / (q - 1)) - m ^ q / q := by
      have hm_q : m ^ q = m * m ^ (q - 1) := by
        calc m ^ q = m ^ (1 + (q - 1)) := by ring_nf
          _ = m ^ (1 : ℝ) * m ^ (q - 1) := Real.rpow_add hm_pos 1 (q - 1)
          _ = m * m ^ (q - 1) := by rw [Real.rpow_one]
      have hdiff : (δ * (m ^ (q - 1) / (q - 1)) - m ^ q / q) - δ * m ^ (q - 1) / (q * (q - 1)) =
          ((δ - m) / q) * m ^ (q - 1) := by
        rw [hm_q]; field_simp [hq1_pos.ne', hq_pos.ne']; ring
      have hnn : 0 ≤ ((δ - m) / q) * m ^ (q - 1) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hm_le_δ) hq_pos.le)
          (Real.rpow_nonneg hm_pos.le _)
      linarith
    have hexcess_ge' :
        (b / (q * (q - 1))) * (2 * m / D) ^ (q - 1) * δ ≤
          ∫ z, (pinballLoss α z s - pinballLoss α z sStar) ∂ν := by
      have hpow_combine : (2 * b / D) * (2 / D) ^ (q - 2) * (δ * m ^ (q - 1) / (q * (q - 1))) =
          (b / (q * (q - 1))) * (2 * m / D) ^ (q - 1) * δ := by
        have h2D_pos : 0 < 2 / D := by positivity
        have h2D : (2 / D) * (2 / D) ^ (q - 2) = (2 / D) ^ (q - 1) := by
          calc (2 / D) * (2 / D) ^ (q - 2) = (2 / D) ^ (1 : ℝ) * (2 / D) ^ (q - 2) := by
                rw [Real.rpow_one]
            _ = (2 / D) ^ (1 + (q - 2)) := (Real.rpow_add h2D_pos 1 (q - 2)).symm
            _ = (2 / D) ^ (q - 1) := by ring_nf
        have h2mD : (2 * m / D) ^ (q - 1) = (2 / D) ^ (q - 1) * m ^ (q - 1) := by
          rw [show 2 * m / D = (2 / D) * m by ring, Real.mul_rpow h2D_pos.le hm_pos.le]
        rw [h2mD, ← h2D]
        field_simp [hD.ne', hq_pos.ne', hq1_pos.ne']
      calc (b / (q * (q - 1))) * (2 * m / D) ^ (q - 1) * δ
          = (2 * b / D) * (2 / D) ^ (q - 2) * (δ * m ^ (q - 1) / (q * (q - 1))) :=
            hpow_combine.symm
        _ ≤ (2 * b / D) * (2 / D) ^ (q - 2) * (δ * (m ^ (q - 1) / (q - 1)) - m ^ q / q) :=
            mul_le_mul_of_nonneg_left hcore (by positivity)
        _ ≤ ∫ z, (pinballLoss α z s - pinballLoss α z sStar) ∂ν := hexcess_ge
    rw [abs_div, abs_of_pos hD]
    have h1M_ge_one : 1 ≤ (1 + M) ^ (q - 1) := Real.one_le_rpow (by linarith) hq1_pos.le
    set E := ∫ z, (pinballLoss α z s - pinballLoss α z sStar) ∂ν
    have hE_nn : 0 ≤ E := le_trans (by positivity) hexcess_ge'
    rcases le_or_gt δ Δ with hδ_le_Δ | hΔ_lt_δ
    · have hm_eq : m = δ := min_eq_left hδ_le_Δ
      rw [hm_eq] at hexcess_ge'
      have h2δ_eq : (2 * δ / D) ^ (q - 1) * δ = D * 2 ^ (q - 1) * (δ / D) ^ q := by
        rw [show 2 * δ / D = 2 * (δ / D) by ring,
          Real.mul_rpow zero_le_two (div_nonneg hδ_pos.le hD.le)]
        calc 2 ^ (q - 1) * (δ / D) ^ (q - 1) * δ
            = D * 2 ^ (q - 1) * ((δ / D) ^ (q - 1) * (δ / D) ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; field_simp [hD.ne']
          _ = D * 2 ^ (q - 1) * (δ / D) ^ (q - 1 + 1) := by
              rw [← Real.rpow_add (div_pos hδ_pos hD)]
          _ = D * 2 ^ (q - 1) * (δ / D) ^ q := by ring_nf
      have hexcess_δ : (b * D * 2 ^ (q - 1) / (q * (q - 1))) * (δ / D) ^ q ≤ E := by
        have hrew : (b / (q * (q - 1))) * (2 * δ / D) ^ (q - 1) * δ =
            (b * D * 2 ^ (q - 1) / (q * (q - 1))) * (δ / D) ^ q := by
          rw [mul_assoc, h2δ_eq]; ring
        rwa [hrew] at hexcess_ge'
      have hpos_c : 0 < b * D * 2 ^ (q - 1) / (q * (q - 1)) := by positivity
      have h1 : (δ / D) ^ q ≤ (q * (q - 1) / (b * D * 2 ^ (q - 1))) * E := by
        calc (δ / D) ^ q
            ≤ E / (b * D * 2 ^ (q - 1) / (q * (q - 1))) :=
              (le_div_iff₀ hpos_c).mpr (by linarith [hexcess_δ])
          _ = (q * (q - 1) / (b * D * 2 ^ (q - 1))) * E := by
              field_simp [hb.ne', hD.ne', hq_pos.ne', hq1_pos.ne']
      have h2pow : 1 ≤ (2 : ℝ) ^ (q - 1) := Real.one_le_rpow one_le_two hq1_pos.le
      have hcoef : q * (q - 1) / (b * D * 2 ^ (q - 1)) ≤
          (1 + M) ^ (q - 1) * (2 * q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ q := by
        have hc1 : q * (q - 1) / (b * D * 2 ^ (q - 1)) ≤ 2 * q * (q - 1) / (b * D) := by
          calc q * (q - 1) / (b * D * 2 ^ (q - 1))
              ≤ q * (q - 1) / (b * D * 1) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (mul_le_mul_of_nonneg_left h2pow (by positivity))
            _ ≤ 2 * q * (q - 1) / (b * D) := by
                rw [mul_one]
                exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        have hdr : 1 ≤ (D / (2 * Δ)) ^ q := Real.one_le_rpow hratio_ge_one hq_pos.le
        calc q * (q - 1) / (b * D * 2 ^ (q - 1))
            ≤ 1 * (2 * q * (q - 1) / (b * D)) * 1 := by linarith
          _ ≤ (1 + M) ^ (q - 1) * (2 * q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ q :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1M_ge_one (by positivity)) hdr
                zero_le_one (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef hE_nn)
    · have hm_eq : m = Δ := min_eq_right hΔ_lt_δ.le
      rw [hm_eq] at hexcess_ge'
      have hδ_le : δ ≤ (1 + M) * D := by
        rw [abs_le]
        exact ⟨by linarith [hs.1, hsStar_mem.2], by linarith [hs.2, hsStar_mem.1]⟩
      have hδD_rpow : (δ / D) ^ (q - 1) ≤ (1 + M) ^ (q - 1) :=
        Real.rpow_le_rpow (div_nonneg hδ_pos.le hD.le) ((div_le_iff₀ hD).mpr hδ_le) hq1_pos.le
      have hinv_pow : (2 * Δ / D) ^ (q - 1) * (D / (2 * Δ)) ^ (q - 1) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          show (2 * Δ / D) * (D / (2 * Δ)) = 1 by field_simp [hD.ne', hΔ.ne'],
          Real.one_rpow]
      have hlin : δ / D ≤ (q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ (q - 1) * E := by
        have hmul := mul_le_mul_of_nonneg_left hexcess_ge'
          (show 0 ≤ (q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ (q - 1) by positivity)
        have hlhs : (q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ (q - 1) *
            ((b / (q * (q - 1))) * (2 * Δ / D) ^ (q - 1) * δ) = δ / D := by
          calc (q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ (q - 1) *
                ((b / (q * (q - 1))) * (2 * Δ / D) ^ (q - 1) * δ)
              = ((q * (q - 1) / (b * D)) * (b / (q * (q - 1))) * δ) *
                  ((2 * Δ / D) ^ (q - 1) * (D / (2 * Δ)) ^ (q - 1)) := by ring
            _ = (δ / D) * 1 := by
                  rw [hinv_pow]; congr 1
                  field_simp [hb.ne', hD.ne', hq_pos.ne', hq1_pos.ne']
            _ = δ / D := mul_one _
        linarith
      have hq_split : (δ / D) ^ q = (δ / D) ^ (q - 1) * (δ / D) := by
        calc (δ / D) ^ q = (δ / D) ^ ((q - 1) + 1) := by ring_nf
          _ = (δ / D) ^ (q - 1) * (δ / D) ^ (1 : ℝ) :=
              Real.rpow_add (div_pos hδ_pos hD) (q - 1) 1
          _ = (δ / D) ^ (q - 1) * (δ / D) := by rw [Real.rpow_one]
      have hdr_le : (D / (2 * Δ)) ^ (q - 1) ≤ (D / (2 * Δ)) ^ q :=
        Real.rpow_le_rpow_of_exponent_le hratio_ge_one (by linarith)
      rw [hq_split]
      calc (δ / D) ^ (q - 1) * (δ / D)
          ≤ (1 + M) ^ (q - 1) *
              ((q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ (q - 1) * E) :=
            mul_le_mul hδD_rpow hlin (div_nonneg hδ_pos.le hD.le) (by positivity)
        _ ≤ (1 + M) ^ (q - 1) * (2 * q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ q * E := by
            have h2 : q * (q - 1) / (b * D) ≤ 2 * q * (q - 1) / (b * D) :=
              div_le_div_of_nonneg_right (by nlinarith) (by positivity)
            have hprod : (q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ (q - 1) ≤
                (2 * q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ q :=
              mul_le_mul h2 hdr_le (by positivity) (by positivity)
            have h := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hprod hE_nn)
              (show 0 ≤ (1 + M) ^ (q - 1) by positivity)
            linarith

/-- **One-measure clipped self-calibration (`distribution-aware.tex:126`)**:
For `s ∈ [0, D]`, `|(s - s*) / D| ^ q ≤ (2 * q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ q *
  ∫ z, (pinballLoss α z s - pinballLoss α z s*) ∂ν`. -/
theorem selfCalibration_oneMeasure_clipped {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ}
    {α D b q Δ s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hb : 0 < b) (hq : 2 ≤ q)
    (hΔ : 0 < Δ) (hν : ν = volume.withDensity (fun y ↦ ENNReal.ofReal (g y)))
    (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_supp : ∀ y, y ∉ Set.Icc 0 D → g y = 0)
    (hsub : Set.Icc (ν.quantile (1 - α) - Δ) (ν.quantile (1 - α) + Δ) ⊆ Set.Icc 0 D)
    (hg_lb : ∀ y ∈ Set.Icc (ν.quantile (1 - α) - Δ) (ν.quantile (1 - α) + Δ),
      (2 * b / D) * |2 * (y - ν.quantile (1 - α)) / D| ^ (q - 2) ≤ g y)
    (hs : s ∈ Set.Icc 0 D) :
    |(s - ν.quantile (1 - α)) / D| ^ q ≤
      (2 * q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ q *
        ∫ z, (pinballLoss α z s - pinballLoss α z (ν.quantile (1 - α))) ∂ν := by
  have hs' : s ∈ Set.Icc (-(0 : ℝ) * D) ((1 + 0) * D) := by simpa using hs
  have h := selfCalibration_oneMeasure_margin hα0 hα1 hD hb hq hΔ le_rfl hν hg_meas hg_nn
    hg_supp hsub hg_lb hs'
  simpa [Real.one_rpow] using h

/-- **One-measure unclipped self-calibration (`s ∈ [-(D / √3), D + D / √3]`)**:
Extends `selfCalibration_oneMeasure_clipped` to the unclipped SF-OGD / SAOCP iterate interval
`[-(D / √3), D + D / √3]` with sharp leading factor `(1 + 1 / √3) ^ (q - 1)`. -/
theorem selfCalibration_oneMeasure_unclipped {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ}
    {α D b q Δ s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hb : 0 < b) (hq : 2 ≤ q)
    (hΔ : 0 < Δ) (hν : ν = volume.withDensity (fun y ↦ ENNReal.ofReal (g y)))
    (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_supp : ∀ y, y ∉ Set.Icc 0 D → g y = 0)
    (hsub : Set.Icc (ν.quantile (1 - α) - Δ) (ν.quantile (1 - α) + Δ) ⊆ Set.Icc 0 D)
    (hg_lb : ∀ y ∈ Set.Icc (ν.quantile (1 - α) - Δ) (ν.quantile (1 - α) + Δ),
      (2 * b / D) * |2 * (y - ν.quantile (1 - α)) / D| ^ (q - 2) ≤ g y)
    (hs : s ∈ Set.Icc (-(D / Real.sqrt 3)) (D + D / Real.sqrt 3)) :
    |(s - ν.quantile (1 - α)) / D| ^ q ≤
      (1 + 1 / Real.sqrt 3) ^ (q - 1) * (2 * q * (q - 1) / (b * D)) * (D / (2 * Δ)) ^ q *
        ∫ z, (pinballLoss α z s - pinballLoss α z (ν.quantile (1 - α))) ∂ν := by
  have hs' : s ∈ Set.Icc (-(1 / Real.sqrt 3) * D) ((1 + 1 / Real.sqrt 3) * D) :=
    ⟨by linarith [hs.1, show -(1 / Real.sqrt 3) * D = -(D / Real.sqrt 3) by ring],
     by linarith [hs.2, show (1 + 1 / Real.sqrt 3) * D = D + D / Real.sqrt 3 by ring]⟩
  exact selfCalibration_oneMeasure_margin hα0 hα1 hD hb hq hΔ (by positivity) hν hg_meas
    hg_nn hg_supp hsub hg_lb hs'

/-- Diagonal disintegration identity for `condExpKernel`: for any `(m.prod m₀)`-measurable
`Φ : Ω × Ω → ℝ` whose diagonal `ω ↦ Φ (ω, ω)` is `P`-integrable, we obtain a.e. inner
integrability, outer `P`-integrability, and
`∫ ω, Φ (ω, ω) ∂P = ∫ ω, (∫ ω', Φ (ω, ω') ∂condExpKernel P m ω) ∂P`. -/
theorem integral_diag_condExpKernel {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {Φ : Ω × Ω → ℝ}
    (hΦ_meas : @Measurable (Ω × Ω) ℝ (m.prod m₀) inferInstance Φ)
    (hΦ_int : Integrable (fun ω ↦ Φ (ω, ω)) P) :
    (∀ᵐ ω ∂P, Integrable (fun ω' ↦ Φ (ω, ω')) (condExpKernel (mΩ := m₀) P m ω)) ∧
      Integrable (fun ω ↦ ∫ ω', Φ (ω, ω') ∂condExpKernel (mΩ := m₀) P m ω) P ∧
      ∫ ω, Φ (ω, ω) ∂P = ∫ ω, (∫ ω', Φ (ω, ω') ∂condExpKernel (mΩ := m₀) P m ω) ∂P := by
  let κ := condExpKernel (mΩ := m₀) P m
  have hdiag_meas : @Measurable Ω (Ω × Ω) m₀ (m.prod m₀) Function.diag :=
    (measurable_id'' hm).prodMk (@measurable_id Ω m₀)
  let μdiag : @Measure (Ω × Ω) (m.prod m₀) :=
    @Measure.map Ω (Ω × Ω) m₀ (m.prod m₀) Function.diag P
  have hdiag_aem := @Measurable.aemeasurable Ω (Ω × Ω) m₀ (m.prod m₀) Function.diag P hdiag_meas
  have hΦ_sm : StronglyMeasurable[m.prod m₀] Φ := hΦ_meas.stronglyMeasurable
  have hΦ_aesm : AEStronglyMeasurable[m.prod m₀] Φ μdiag := hΦ_sm.aestronglyMeasurable
  have hcomp_int_diag : Integrable[m.prod m₀] Φ μdiag :=
    (@integrable_map_measure Ω ℝ m₀ P _ _ (Ω × Ω) (m.prod m₀) Function.diag Φ
      hΦ_aesm hdiag_aem).mpr hΦ_int
  have hcp_eq : (P.trim hm) ⊗ₘ κ = μdiag := compProd_trim_condExpKernel (mΩ := m₀) (μ := P) hm
  have hcp_int : Integrable[m.prod m₀] Φ ((P.trim hm) ⊗ₘ κ) := by
    rw [hcp_eq]; exact hcomp_int_diag
  have hiff := (Measure.integrable_compProd_iff (mα := m) (mβ := m₀)
    hcp_int.aestronglyMeasurable).mp hcp_int
  have hsm_outer : StronglyMeasurable[m] (fun ω ↦ ∫ ω', Φ (ω, ω') ∂κ ω) :=
    StronglyMeasurable.integral_kernel_prod_right' (mα := m) (mβ := m₀) (κ := κ) hΦ_sm
  have hint_trim : Integrable[m] (fun ω ↦ ∫ ω', Φ (ω, ω') ∂κ ω) (P.trim hm) :=
    hiff.2.mono' hsm_outer.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ norm_integral_le_integral_norm _)
  have hint_P : Integrable (fun ω ↦ ∫ ω', Φ (ω, ω') ∂κ ω) P :=
    integrable_of_integrable_trim hm hint_trim
  have heq_trim : ∫ ω, Φ (ω, ω) ∂P =
      ∫ ω, (∫ ω', Φ (ω, ω') ∂κ ω) ∂(P.trim hm) := by
    have hmap := @integral_map Ω ℝ _ _ m₀ P (Ω × Ω) (m.prod m₀) Function.diag
      hdiag_aem Φ hΦ_aesm
    refine hmap.symm.trans ?_
    change ∫ y, Φ y ∂μdiag = _
    rw [← hcp_eq]
    exact Measure.integral_compProd (mα := m) (mβ := m₀) hcp_int
  refine ⟨ae_of_ae_trim hm hiff.1, hint_P, heq_trim.trans (integral_trim hm hsm_outer).symm⟩

/-- Jensen's inequality on a probability space for `x ↦ |x| ^ q` (`q ≥ 1`). -/
private lemma rpow_integral_abs_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hX_int : Integrable (fun ω ↦ |X ω|) P) (hXq_int : Integrable (fun ω ↦ |X ω| ^ q) P) :
    (∫ ω, |X ω| ∂P) ^ q ≤ ∫ ω, |X ω| ^ q ∂P := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ q) := convexOn_rpow hq
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ q) (Set.Ici (0 : ℝ)) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
  exact hconv.map_integral_le hcont isClosed_Ici (ae_of_all _ fun ω ↦ abs_nonneg (X ω))
    hX_int hXq_int

/-- General lifted self-calibration inequality on an interval `I = [τ..τ + k - 1]` with outer
prediction margin `M ≥ 0` (`sHat t ω ∈ [-M * D, (1 + M) * D]` `P`-a.e.). -/
theorem lem_regret_distance_margin {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : ℝ} (proc : OnlineConformalProcess P D)
    {α b q M : ℝ} {Δ : ℕ → ℝ} {τ k T : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M) (hτ : 1 ≤ τ) (hk : 1 ≤ k) (hT : τ + k - 1 ≤ T)
    (hlb : HasCondDensityLB P proc.ℱ proc.S α D b q Δ T)
    (hsHat_mem : ∀ t ∈ Finset.Icc τ (τ + k - 1),
      ∀ᵐ ω ∂P, proc.sHat t ω ∈ Set.Icc (-M * D) ((1 + M) * D)) :
    ∑ t ∈ Finset.Icc τ (τ + k - 1),
        (∫ ω, |(proc.sHat t ω - condQuantile P proc.ℱ proc.S α t ω) / D| ∂P) ^ q ≤
      (1 + M) ^ (q - 1) * (2 * q * (q - 1) / (b * D)) *
        (D / (2 * intervalMinDelta Δ τ k)) ^ q *
        ∑ t ∈ Finset.Icc τ (τ + k - 1),
          ∫ ω, (pinballLoss α (proc.S t ω) (proc.sHat t ω) -
            pinballLoss α (proc.S t ω) (condQuantile P proc.ℱ proc.S α t ω)) ∂P := by
  obtain ⟨hD, hb, hq, hΔ_all⟩ := hlb
  set ΔI := intervalMinDelta Δ τ k
  have hΔI_pos : 0 < ΔI := intervalMinDelta_pos hτ hk hT fun t ht ↦ (hΔ_all t ht).1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have htT : t ∈ Finset.Icc 1 T := by
    rw [Finset.mem_Icc] at ht ⊢; exact ⟨by omega, by omega⟩
  obtain ⟨_, f, hf_meas, hf_ae⟩ := hΔ_all t htT
  have hΔI_le_t : ΔI ≤ Δ t := intervalMinDelta_le ht
  set sStar := condQuantile P proc.ℱ proc.S α t
  have hsStar_ft : Measurable[proc.ℱ t] sStar :=
    measurable_condQuantile P proc.ℱ hα0 hα1 (proc.measurable_S t)
  have hsStar_m0 : Measurable sStar := hsStar_ft.mono (proc.ℱ.le t) le_rfl
  have hsHat_m0 : Measurable (proc.sHat t) := proc.measurable_sHat t
  have hsStar_ae := ae_condQuantile_mem_Icc P proc.ℱ hα0 hα1 (proc.measurable_S t)
    (proc.ae_mem_Icc t)
  have hdiff_bdd : ∀ᵐ ω ∂P, |(proc.sHat t ω - sStar ω) / D| ≤ 1 + M := by
    filter_upwards [hsHat_mem t ht, hsStar_ae] with ω hsh hss
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_le]
    exact ⟨by linarith [hsh.1, hss.2], by linarith [hsh.2, hss.1]⟩
  have hdiff_meas : Measurable (fun ω ↦ |(proc.sHat t ω - sStar ω) / D|) :=
    continuous_abs.measurable.comp ((hsHat_m0.sub hsStar_m0).div_const D)
  have hdiff_int : Integrable (fun ω ↦ |(proc.sHat t ω - sStar ω) / D|) P := by
    refine Integrable.of_bound hdiff_meas.aestronglyMeasurable (1 + M) ?_
    filter_upwards [hdiff_bdd] with ω hω
    rwa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
  have hdiff_q_int : Integrable (fun ω ↦ |(proc.sHat t ω - sStar ω) / D| ^ q) P := by
    have hqm : Measurable (fun ω ↦ |(proc.sHat t ω - sStar ω) / D| ^ q) :=
      hdiff_meas.pow_const q
    refine Integrable.of_bound hqm.aestronglyMeasurable ((1 + M) ^ q) ?_
    filter_upwards [hdiff_bdd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hω (by linarith)
  have hjensen : (∫ ω, |(proc.sHat t ω - sStar ω) / D| ∂P) ^ q ≤
      ∫ ω, |(proc.sHat t ω - sStar ω) / D| ^ q ∂P :=
    rpow_integral_abs_le P (by linarith) hdiff_int hdiff_q_int
  let Ψ : Ω × Ω → ℝ := fun p ↦ |(proc.sHat t p.2 - sStar p.1) / D| ^ q
  have hS2 : @Measurable (Ω × Ω) ℝ ((proc.ℱ t).prod m₀) inferInstance
      (fun p ↦ proc.S t p.2) := (proc.measurable_S t).comp measurable_snd
  have hsh2 : @Measurable (Ω × Ω) ℝ ((proc.ℱ t).prod m₀) inferInstance
      (fun p ↦ proc.sHat t p.2) := hsHat_m0.comp measurable_snd
  have hss1 : @Measurable (Ω × Ω) ℝ ((proc.ℱ t).prod m₀) inferInstance
      (fun p ↦ sStar p.1) := hsStar_ft.comp measurable_fst
  have hΨ_meas : @Measurable (Ω × Ω) ℝ ((proc.ℱ t).prod m₀) inferInstance Ψ :=
    (continuous_abs.measurable.comp ((hsh2.sub hss1).div_const D)).pow_const q
  obtain ⟨hΨ_ae_int, hΨ_ker_int, hΨ_eq_P⟩ :=
    integral_diag_condExpKernel P (proc.ℱ.le t) hΨ_meas hdiff_q_int
  let Φ : Ω × Ω → ℝ := fun p ↦
    pinballLoss α (proc.S t p.2) (proc.sHat t p.2) - pinballLoss α (proc.S t p.2) (sStar p.1)
  have hΦ_meas : @Measurable (Ω × Ω) ℝ ((proc.ℱ t).prod m₀) inferInstance Φ := by
    simp only [Φ, pinballLoss_def]
    exact ((Statistics.measurable_quantileLoss (1 - α)).comp (hS2.sub hsh2)).sub
      ((Statistics.measurable_quantileLoss (1 - α)).comp (hS2.sub hss1))
  have hΦ_diag_int : Integrable (fun ω ↦ Φ (ω, ω)) P := by
    have hm : Measurable (fun ω ↦ Φ (ω, ω)) := by
      simp only [Φ, pinballLoss_def]
      exact ((Statistics.measurable_quantileLoss (1 - α)).comp
        ((proc.measurable_S t).sub hsHat_m0)).sub
        ((Statistics.measurable_quantileLoss (1 - α)).comp ((proc.measurable_S t).sub hsStar_m0))
    refine Integrable.of_bound hm.aestronglyMeasurable ((1 + M) * D) ?_
    filter_upwards [hdiff_bdd] with ω hω
    rw [Real.norm_eq_abs]
    have hlip := abs_pinballLoss_sub_le_of_arg hα0.le hα1.le (proc.S t ω) (proc.sHat t ω) (sStar ω)
    have hω' : |proc.sHat t ω - sStar ω| ≤ (1 + M) * D := by
      rwa [abs_div, abs_of_pos hD, div_le_iff₀ hD] at hω
    exact hlip.trans hω'
  obtain ⟨hΦ_ae_int, hΦ_ker_int, hΦ_eq_P⟩ :=
    integral_diag_condExpKernel P (proc.ℱ.le t) hΦ_meas hΦ_diag_int
  have hsHat_ker_ae :
      ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(condExpKernel P (proc.ℱ t) ω),
        proc.sHat t ω' ∈ Set.Icc (-M * D) ((1 + M) * D) := by
    have hcomp : ∀ᵐ ω ∂(condExpKernel P (proc.ℱ t) ∘ₘ P.trim (proc.ℱ.le t)),
        proc.sHat t ω ∈ Set.Icc (-M * D) ((1 + M) * D) := by
      simpa only [condExpKernel_comp_trim (proc.ℱ.le t)] using hsHat_mem t ht
    exact ae_of_ae_trim (proc.ℱ.le t) (Measure.ae_ae_of_ae_comp hcomp)
  have hindep_ae :
      (condExpKernel P (proc.ℱ t)).map (fun ω' ↦ (proc.S t ω', proc.sHat t ω'))
        =ᵐ[P.trim (proc.ℱ.le t)]
        (condExpKernel P (proc.ℱ t)).map (proc.S t) ×ₖ
          (condExpKernel P (proc.ℱ t)).map (proc.sHat t) :=
    (condIndepFun_iff_map_prod_eq_prod_map_map (proc.measurable_S t) hsHat_m0).mp
      (proc.condIndep t)
  have hindep_P : ∀ᵐ ω ∂P,
      (condExpKernel P (proc.ℱ t) ω).map (fun ω' ↦ (proc.S t ω', proc.sHat t ω')) =
        ((condExpKernel P (proc.ℱ t) ω).map (proc.S t)).prod
          ((condExpKernel P (proc.ℱ t) ω).map (proc.sHat t)) := by
    filter_upwards [ae_of_ae_trim (proc.ℱ.le t) hindep_ae] with ω hω
    simpa [Kernel.map_apply _ ((proc.measurable_S t).prodMk hsHat_m0),
      Kernel.prod_apply, Kernel.map_apply _ (proc.measurable_S t),
      Kernel.map_apply _ hsHat_m0] using hω
  set Ccoef := (1 + M) ^ (q - 1) * (2 * q * (q - 1) / (b * D)) * (D / (2 * ΔI)) ^ q
  have hae_pw : ∀ᵐ ω ∂P,
      ∫ ω', Ψ (ω, ω') ∂condExpKernel P (proc.ℱ t) ω ≤
        Ccoef * ∫ ω', Φ (ω, ω') ∂condExpKernel P (proc.ℱ t) ω := by
    filter_upwards [hf_ae, hindep_P, hsHat_ker_ae, hΨ_ae_int, hΦ_ae_int] with
      ω ⟨hν_eq, hf_nn, hf_supp, hf_sub, hf_lb⟩ hprod hsh_ker_ω hΨ_ω_int hΦ_ω_int
    set κ := condExpKernel P (proc.ℱ t) ω
    have : IsProbabilityMeasure κ := IsMarkovKernel.isProbabilityMeasure ω
    set νS := κ.map (proc.S t)
    set νH := κ.map (proc.sHat t)
    have : IsProbabilityMeasure νS := isProbabilityMeasure_map_of_prob (proc.measurable_S t)
    have : IsProbabilityMeasure νH := isProbabilityMeasure_map_of_prob hsHat_m0
    have hfw_meas : Measurable (f ω) :=
      hf_meas.comp (measurable_const.prodMk measurable_id)
    have hsStar_eq : νS.quantile (1 - α) = sStar ω := (condQuantile_def P proc.ℱ proc.S α t ω).symm
    have hsub_ΔI : Set.Icc (νS.quantile (1 - α) - ΔI) (νS.quantile (1 - α) + ΔI) ⊆ Set.Icc 0 D := by
      rw [hsStar_eq]
      exact (Set.Icc_subset_Icc (by linarith) (by linarith)).trans hf_sub
    have hlb_ΔI : ∀ y ∈ Set.Icc (νS.quantile (1 - α) - ΔI) (νS.quantile (1 - α) + ΔI),
        (2 * b / D) * |2 * (y - νS.quantile (1 - α)) / D| ^ (q - 2) ≤ f ω y :=
      fun y hy ↦ by
        rw [hsStar_eq] at hy ⊢
        exact hf_lb y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hνH_mem : ∀ᵐ x ∂νH, x ∈ Set.Icc (-M * D) ((1 + M) * D) :=
      (ae_map_iff hsHat_m0.aemeasurable measurableSet_Icc).mpr hsh_ker_ω
    let ψ1 : ℝ → ℝ := fun x ↦ |(x - sStar ω) / D| ^ q
    have hψ1_meas : Measurable ψ1 :=
      (continuous_abs.measurable.comp
        ((measurable_id.sub measurable_const).div_const D)).pow_const q
    have hψ1_int : Integrable ψ1 νH :=
      (integrable_map_measure hψ1_meas.aestronglyMeasurable hsHat_m0.aemeasurable).mpr hΨ_ω_int
    have hΨ_map : ∫ ω', Ψ (ω, ω') ∂κ = ∫ x, ψ1 x ∂νH :=
      (integral_map (μ := κ) hsHat_m0.aemeasurable hψ1_meas.aestronglyMeasurable).symm
    let g2 : ℝ × ℝ → ℝ := fun p ↦ pinballLoss α p.1 p.2 - pinballLoss α p.1 (sStar ω)
    have hg2_cont : Continuous g2 := by
      simp only [g2, pinballLoss_def]
      exact ((Statistics.continuous_quantileLoss (1 - α)).comp
        (continuous_fst.sub continuous_snd)).sub
        ((Statistics.continuous_quantileLoss (1 - α)).comp
        (continuous_fst.sub continuous_const))
    have hg2_int_map : Integrable g2 (κ.map fun ω' ↦ (proc.S t ω', proc.sHat t ω')) :=
      (integrable_map_measure hg2_cont.aestronglyMeasurable
        ((proc.measurable_S t).prodMk hsHat_m0).aemeasurable).mpr hΦ_ω_int
    have hg2_int_prod : Integrable g2 (νS.prod νH) := by rwa [hprod] at hg2_int_map
    have hΦ_map : ∫ ω', Φ (ω, ω') ∂κ = ∫ x, (∫ z, g2 (z, x) ∂νS) ∂νH := by
      have hm1 : ∫ ω', Φ (ω, ω') ∂κ =
          ∫ p, g2 p ∂(κ.map fun ω' ↦ (proc.S t ω', proc.sHat t ω')) :=
        (integral_map (μ := κ) ((proc.measurable_S t).prodMk hsHat_m0).aemeasurable
          hg2_cont.aestronglyMeasurable).symm
      rw [hm1, hprod, integral_prod_symm _ hg2_int_prod]
    have hrhs_int : Integrable (fun x ↦ Ccoef * ∫ z, g2 (z, x) ∂νS) νH :=
      hg2_int_prod.integral_prod_right.const_mul Ccoef
    have hone_ae : ∀ᵐ x ∂νH, ψ1 x ≤ Ccoef * ∫ z, g2 (z, x) ∂νS := by
      filter_upwards [hνH_mem] with x hx_mem
      have hone := selfCalibration_oneMeasure_margin hα0 hα1 hD hb hq hΔI_pos hM hν_eq hfw_meas
        hf_nn hf_supp hsub_ΔI hlb_ΔI hx_mem
      rwa [hsStar_eq] at hone
    rw [hΨ_map, hΦ_map, ← integral_const_mul]
    exact integral_mono_ae hψ1_int hrhs_int hone_ae
  calc (∫ ω, |(proc.sHat t ω - sStar ω) / D| ∂P) ^ q
      ≤ ∫ ω, |(proc.sHat t ω - sStar ω) / D| ^ q ∂P := hjensen
    _ = ∫ ω, (∫ ω', Ψ (ω, ω') ∂condExpKernel P (proc.ℱ t) ω) ∂P := hΨ_eq_P
    _ ≤ ∫ ω, Ccoef * (∫ ω', Φ (ω, ω') ∂condExpKernel P (proc.ℱ t) ω) ∂P :=
        integral_mono_ae hΨ_ker_int (hΦ_ker_int.const_mul Ccoef) hae_pw
    _ = Ccoef * ∫ ω, Φ (ω, ω) ∂P := by rw [integral_const_mul, hΦ_eq_P]

/-- **Lemma C.4 — Clipped form (`lem:regret_distance`, `distribution-aware.tex:59-66`)**:
When `proc.sHat t ω ∈ [0, D]` `P`-a.e. on `I = [τ..τ + k - 1]`, the paper's exact coefficient
`(2 * q * (q - 1) / (b * D)) * (D / (2 * Δ_I)) ^ q` holds without extra factors. -/
theorem lem_regret_distance_clipped {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : ℝ} (proc : OnlineConformalProcess P D)
    {α b q : ℝ} {Δ : ℕ → ℝ} {τ k T : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 1 ≤ τ) (hk : 1 ≤ k) (hT : τ + k - 1 ≤ T)
    (hlb : HasCondDensityLB P proc.ℱ proc.S α D b q Δ T)
    (hsHat_mem : ∀ t ∈ Finset.Icc τ (τ + k - 1), ∀ᵐ ω ∂P, proc.sHat t ω ∈ Set.Icc 0 D) :
    ∑ t ∈ Finset.Icc τ (τ + k - 1),
        (∫ ω, |(proc.sHat t ω - condQuantile P proc.ℱ proc.S α t ω) / D| ∂P) ^ q ≤
      (2 * q * (q - 1) / (b * D)) * (D / (2 * intervalMinDelta Δ τ k)) ^ q *
        ∑ t ∈ Finset.Icc τ (τ + k - 1),
          ∫ ω, (pinballLoss α (proc.S t ω) (proc.sHat t ω) -
            pinballLoss α (proc.S t ω) (condQuantile P proc.ℱ proc.S α t ω)) ∂P := by
  have hsHat' : ∀ t ∈ Finset.Icc τ (τ + k - 1),
      ∀ᵐ ω ∂P, proc.sHat t ω ∈ Set.Icc (-(0 : ℝ) * D) ((1 + 0) * D) := by
    intro t ht; filter_upwards [hsHat_mem t ht] with ω hω; simpa using hω
  have h := lem_regret_distance_margin proc hα0 hα1 le_rfl hτ hk hT hlb hsHat'
  simpa [Real.one_rpow] using h

/-- **Lemma C.4 — Unclipped SAOCP form (`lem:regret_distance`, `distribution-aware.tex:59-66`)**:
When `proc.sHat t ω ∈ [-(D / √3), D + D / √3]` `P`-a.e. on `I = [τ..τ + k - 1]` (matching the
iterate range of SF-OGD and SAOCP with `η = D / √3`), the self-calibration bound holds with
repaired leading factor `(1 + 1 / √3) ^ (q - 1)`. -/
theorem lem_regret_distance {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : ℝ} (proc : OnlineConformalProcess P D)
    {α b q : ℝ} {Δ : ℕ → ℝ} {τ k T : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 1 ≤ τ) (hk : 1 ≤ k) (hT : τ + k - 1 ≤ T)
    (hlb : HasCondDensityLB P proc.ℱ proc.S α D b q Δ T)
    (hsHat_mem : ∀ t ∈ Finset.Icc τ (τ + k - 1),
      ∀ᵐ ω ∂P, proc.sHat t ω ∈ Set.Icc (-(D / Real.sqrt 3)) (D + D / Real.sqrt 3)) :
    ∑ t ∈ Finset.Icc τ (τ + k - 1),
        (∫ ω, |(proc.sHat t ω - condQuantile P proc.ℱ proc.S α t ω) / D| ∂P) ^ q ≤
      (1 + 1 / Real.sqrt 3) ^ (q - 1) * (2 * q * (q - 1) / (b * D)) *
        (D / (2 * intervalMinDelta Δ τ k)) ^ q *
        ∑ t ∈ Finset.Icc τ (τ + k - 1),
          ∫ ω, (pinballLoss α (proc.S t ω) (proc.sHat t ω) -
            pinballLoss α (proc.S t ω) (condQuantile P proc.ℱ proc.S α t ω)) ∂P := by
  have hsHat' : ∀ t ∈ Finset.Icc τ (τ + k - 1),
      ∀ᵐ ω ∂P, proc.sHat t ω ∈ Set.Icc (-(1 / Real.sqrt 3) * D) ((1 + 1 / Real.sqrt 3) * D) := by
    intro t ht
    filter_upwards [hsHat_mem t ht] with ω hω
    exact ⟨by linarith [hω.1, show -(1 / Real.sqrt 3) * D = -(D / Real.sqrt 3) by ring],
      by linarith [hω.2, show (1 + 1 / Real.sqrt 3) * D = D + D / Real.sqrt 3 by ring]⟩
  exact lem_regret_distance_margin proc hα0 hα1 (by positivity) hτ hk hT hlb hsHat'

end SelfCalibration

end

end Papers.arxiv_2302_07869
