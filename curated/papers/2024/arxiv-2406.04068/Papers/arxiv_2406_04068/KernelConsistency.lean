module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muthu Chidambaram, Rong Ge, "Reassessing
   How to Compare and Improve the Calibration of Machine Learning Models", arXiv:2406.04068
   (v1), https://arxiv.org/abs/2406.04068v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2406_04068.KLCalibrationBound
public import Papers.arxiv_2406_04068.KernelRegressionUniform

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Consistency of the Plugin Bregman Calibration Estimator (`consistthm`, `consistencyprop`)

This module formalizes Section 4.2 (`consistencyprop`) and Appendix C (`consistthm`,
`\eqref{plugin}`, `\eqref{finalconverge}`) of Chidambaram and Ge (2024) (`arXiv:2406.04068v1`):

1. `pluginBregmanECE`: the 1D Nadaraya–Watson plugin Bregman confidence calibration estimator
   `\eqref{plugin}`, together with `pluginBregmanECE_def` and measurability / a.e. strong
   measurability results (`measurable_pluginBregmanECE`, `aestronglyMeasurable_pluginBregmanECE`).
2. `tendsto_ae_pluginBregmanECE`: almost sure consistency of `pluginBregmanECE` under the infinite
   i.i.d. product measure `Measure.infinitePi`, combining `theoremdevroye_interval_real`, uniform
   continuity of `ψ` on `[0, 1]`, the strong law of large numbers (`strong_law_ae_real`), and
   covariance matching (`integral_fderiv_condExp_eq`).
3. `consistthm` (`\eqref{finalconverge}`) and `consistthm_of_contDiff`: convergence in probability
   (`TendstoInMeasure`) under standard Lean axioms.
4. `consistthm_brier`, `consistthm_kl_bounded_interior`, and `consistencyprop`: concrete
   instantiations for Brier score (`ψ(t) = t^2`), binary KL / logistic loss
   (`binaryEntropyPotential`) on interior subintervals `[a, b] ⊂ (0, 1)`, and the full `[0, 1]`
   support case (`consistencyprop`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_04068

section PluginEstimator

/-- Plugin Bregman confidence calibration estimator `\eqref{plugin}` using the 1D Nadaraya–Watson
kernel regression estimate $\hat{m}_{\sigma}(h(g(x_i)))$:
$$\hat{d}_{\varphi, n} = \frac{1}{n} \sum_{i = 1}^n \Bigl(
  \varphi\bigl(\hat{m}_{\sigma}(h(g(x_i)))\bigr) - \varphi\bigl(h(g(x_i))\bigr)
  - \varphi'\bigl(h(g(x_i))\bigr)\bigl(\mathbf{1}_{y_i = c(g(x_i))} - h(g(x_i))\bigr)\Bigr).$$ -/
@[expose] noncomputable def pluginBregmanECE {α : Type*} {k : ℕ} (ψ : ℝ → ℝ) (K : ℝ → ℝ) (σ : ℝ)
    (g : α → EuclideanSpace ℝ (Fin k)) (c : EuclideanSpace ℝ (Fin k) → Fin k)
    (h : EuclideanSpace ℝ (Fin k) → ℝ) {n : ℕ} (X_s : Fin n → α) (Y_s : Fin n → Fin k) :
    ℝ :=
  let hSamp : Fin n → ℝ := fun i ↦ h (g (X_s i))
  let aSamp : Fin n → ℝ := fun i ↦ if Y_s i = c (g (X_s i)) then 1 else 0
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    (ψ (kernelRegEstimator1D K σ hSamp aSamp (hSamp i)) - ψ (hSamp i) -
      deriv ψ (hSamp i) * (aSamp i - hSamp i))

lemma pluginBregmanECE_def {α : Type*} {k : ℕ} (ψ : ℝ → ℝ) (K : ℝ → ℝ) (σ : ℝ)
    (g : α → EuclideanSpace ℝ (Fin k)) (c : EuclideanSpace ℝ (Fin k) → Fin k)
    (h : EuclideanSpace ℝ (Fin k) → ℝ) {n : ℕ} (X_s : Fin n → α) (Y_s : Fin n → Fin k) :
    pluginBregmanECE ψ K σ g c h X_s Y_s =
      let hSamp : Fin n → ℝ := fun i ↦ h (g (X_s i))
      let aSamp : Fin n → ℝ := fun i ↦ if Y_s i = c (g (X_s i)) then 1 else 0
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (ψ (kernelRegEstimator1D K σ hSamp aSamp (hSamp i)) - ψ (hSamp i) -
          deriv ψ (hSamp i) * (aSamp i - hSamp i)) :=
  rfl

lemma IsPaperKernel1D.nonneg {K : ℝ → ℝ} (hK : IsPaperKernel1D K) (x : ℝ) : 0 ≤ K x := by
  rw [isPaperKernel1D_iff] at hK
  obtain ⟨_, _, hrng, _, _, _, _⟩ := hK
  exact (hrng x).1

lemma IsPaperKernel1D.measurable {K : ℝ → ℝ} (hK : IsPaperKernel1D K) : Measurable K := by
  rw [isPaperKernel1D_iff] at hK
  obtain ⟨L, _, _, heq, hanti, _, _⟩ := hK
  have hL_anti : Antitone (fun r : ℝ ↦ L (max r 0)) := fun r₁ r₂ hr ↦
    hanti (le_max_right r₁ 0) (le_max_right r₂ 0) (max_le_max hr le_rfl)
  have hK_eq : K = fun x : ℝ ↦ L (max |x| 0) := by
    ext x
    rw [heq x, max_eq_left (abs_nonneg x)]
  rw [hK_eq]
  exact hL_anti.measurable.comp continuous_abs.measurable

lemma measurable_kernelRegEstimator1D {n : ℕ} {K : ℝ → ℝ} (hK : Measurable K) (σ : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
      kernelRegEstimator1D K σ p.1 p.2.1 p.2.2) := by
  have heq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
      kernelRegEstimator1D K σ p.1 p.2.1 p.2.2) =
      fun p ↦ if (∑ i : Fin n, K (σ⁻¹ * (p.2.2 - p.1 i))) = 0 then 0
        else (∑ i : Fin n, K (σ⁻¹ * (p.2.2 - p.1 i)) * p.2.1 i) /
          (∑ i : Fin n, K (σ⁻¹ * (p.2.2 - p.1 i))) := by
    ext p
    rw [kernelRegEstimator1D_def, kernelRegDenom1D_def]
  rw [heq]
  have hterm : ∀ i : Fin n,
      Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ K (σ⁻¹ * (p.2.2 - p.1 i))) :=
    fun i ↦ hK.comp (measurable_const.mul
      ((measurable_snd.comp measurable_snd).sub ((measurable_pi_apply i).comp measurable_fst)))
  have hden : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
      ∑ i : Fin n, K (σ⁻¹ * (p.2.2 - p.1 i))) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hterm i
  have hnum : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
      ∑ i : Fin n, K (σ⁻¹ * (p.2.2 - p.1 i)) * p.2.1 i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (hterm i).mul ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  exact Measurable.ite
    (measurableSet_eq_fun hden measurable_const) measurable_const (hnum.div hden)

private lemma measurable_pluginBregmanECE_core {α : Type*} [MeasurableSpace α] {k : ℕ}
    {ψ_est ψ_pt : ℝ → ℝ} (ψ_d : ℝ → ℝ) (hψ_est : Measurable ψ_est)
    (hψ_pt : Measurable ψ_pt) {K : ℝ → ℝ} (hK : Measurable K) (σ : ℝ)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h) (n : ℕ) :
    Measurable (fun p : (Fin n → α) × (Fin n → Fin k) ↦
      let hSamp : Fin n → ℝ := fun i ↦ h (g (p.1 i))
      let aSamp : Fin n → ℝ := fun i ↦ if p.2 i = c (g (p.1 i)) then 1 else 0
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (ψ_est (kernelRegEstimator1D K σ hSamp aSamp (hSamp i)) - ψ_pt (hSamp i) -
          deriv ψ_d (hSamp i) * (aSamp i - hSamp i))) := by
  let hSampFn : (Fin n → α) × (Fin n → Fin k) → Fin n → ℝ := fun p i ↦ h (g (p.1 i))
  let aSampFn : (Fin n → α) × (Fin n → Fin k) → Fin n → ℝ :=
    fun p i ↦ if p.2 i = c (g (p.1 i)) then 1 else 0
  have hh_meas : Measurable hSampFn :=
    measurable_pi_iff.mpr fun i ↦
      hh.comp (hg.comp ((measurable_pi_apply i).comp measurable_fst))
  have ha_meas : Measurable aSampFn := by
    refine measurable_pi_iff.mpr fun i ↦ Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
      (hc.comp (hg.comp ((measurable_pi_apply i).comp measurable_fst)))
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  have hi_h : Measurable (fun p : (Fin n → α) × (Fin n → Fin k) ↦ hSampFn p i) :=
    (measurable_pi_apply i).comp hh_meas
  have hi_a : Measurable (fun p : (Fin n → α) × (Fin n → Fin k) ↦ aSampFn p i) :=
    (measurable_pi_apply i).comp ha_meas
  have hi_est : Measurable (fun p : (Fin n → α) × (Fin n → Fin k) ↦
      kernelRegEstimator1D K σ (hSampFn p) (aSampFn p) (hSampFn p i)) :=
    (measurable_kernelRegEstimator1D hK σ).comp (hh_meas.prodMk (ha_meas.prodMk hi_h))
  exact ((hψ_est.comp hi_est).sub (hψ_pt.comp hi_h)).sub
    (((measurable_deriv ψ_d).comp hi_h).mul (hi_a.sub hi_h))

lemma measurable_pluginBregmanECE {α : Type*} [MeasurableSpace α] {k : ℕ}
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1))
    {K : ℝ → ℝ} (hK : IsPaperKernel1D K) (σ : ℝ)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    (hh_mem : ∀ x, h (g x) ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    Measurable (fun p : (Fin n → α) × (Fin n → Fin k) ↦
      pluginBregmanECE ψ K σ g c h p.1 p.2) := by
  classical
  let ψ_tilde : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).piecewise ψ 0
  have hψ_tilde : Measurable ψ_tilde :=
    ContinuousOn.measurable_piecewise hψ_cont continuousOn_const measurableSet_Icc
  have hcore := measurable_pluginBregmanECE_core ψ hψ_tilde hψ_tilde hK.measurable σ hg hc hh n
  have heq : (fun p : (Fin n → α) × (Fin n → Fin k) ↦
      pluginBregmanECE ψ K σ g c h p.1 p.2) =
      fun p ↦ let hSamp : Fin n → ℝ := fun i ↦ h (g (p.1 i))
        let aSamp : Fin n → ℝ := fun i ↦ if p.2 i = c (g (p.1 i)) then 1 else 0
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (ψ_tilde (kernelRegEstimator1D K σ hSamp aSamp (hSamp i)) - ψ_tilde (hSamp i) -
            deriv ψ (hSamp i) * (aSamp i - hSamp i)) := by
    ext p
    rw [pluginBregmanECE_def]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have ha_mem : ∀ j, (if p.2 j = c (g (p.1 j)) then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 :=
      fun j ↦ by split_ifs <;> norm_num
    have hest_mem : kernelRegEstimator1D K σ (fun j ↦ h (g (p.1 j)))
        (fun j ↦ if p.2 j = c (g (p.1 j)) then (1 : ℝ) else 0) (h (g (p.1 i))) ∈
        Set.Icc (0 : ℝ) 1 :=
      kernelRegEstimator1D_mem_Icc_of_zero_mem hK.nonneg σ _ _ _ ⟨le_rfl, zero_le_one⟩ ha_mem
    have hh_i : h (g (p.1 i)) ∈ Set.Icc (0 : ℝ) 1 := hh_mem (p.1 i)
    dsimp only [ψ_tilde]
    rw [Set.piecewise_eq_of_mem _ _ _ hest_mem, Set.piecewise_eq_of_mem _ _ _ hh_i]
  rw [heq]
  exact hcore

lemma measurable_pluginBregmanECE_of_measurable {α : Type*} [MeasurableSpace α] {k : ℕ}
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {K : ℝ → ℝ} (hK : IsPaperKernel1D K) (σ : ℝ)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h) (n : ℕ) :
    Measurable (fun p : (Fin n → α) × (Fin n → Fin k) ↦
      pluginBregmanECE ψ K σ g c h p.1 p.2) := by
  have hcore := measurable_pluginBregmanECE_core ψ hψ hψ hK.measurable σ hg hc hh n
  have heq : (fun p : (Fin n → α) × (Fin n → Fin k) ↦
      pluginBregmanECE ψ K σ g c h p.1 p.2) =
      fun p ↦ let hSamp : Fin n → ℝ := fun i ↦ h (g (p.1 i))
        let aSamp : Fin n → ℝ := fun i ↦ if p.2 i = c (g (p.1 i)) then 1 else 0
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (ψ (kernelRegEstimator1D K σ hSamp aSamp (hSamp i)) - ψ (hSamp i) -
            deriv ψ (hSamp i) * (aSamp i - hSamp i)) := by
    ext p
    rw [pluginBregmanECE_def]
  rw [heq]
  exact hcore

lemma aestronglyMeasurable_pluginBregmanECE {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    (hH_mem : ∀ᵐ ω ∂μ, h (g (X ω)) ∈ Set.Icc (0 : ℝ) 1)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1))
    {K : ℝ → ℝ} (hK : IsPaperKernel1D K) (σ : ℝ) (n : ℕ) :
    AEStronglyMeasurable (fun ω : ℕ → Ω ↦
      pluginBregmanECE ψ K σ g c h (fun i : Fin n ↦ X (ω i)) (fun i : Fin n ↦ Y (ω i)))
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  classical
  let μ_inf : Measure (ℕ → Ω) := Measure.infinitePi fun _ : ℕ ↦ μ
  let ψ_tilde : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).piecewise ψ 0
  have hψ_tilde : Measurable ψ_tilde :=
    ContinuousOn.measurable_piecewise hψ_cont continuousOn_const measurableSet_Icc
  have hcore := measurable_pluginBregmanECE_core ψ hψ_tilde hψ_tilde hK.measurable σ hg hc hh n
  let samp : (ℕ → Ω) → (Fin n → α) × (Fin n → Fin k) :=
    fun ω ↦ (fun i : Fin n ↦ X (ω i), fun i : Fin n ↦ Y (ω i))
  have hsamp_meas : Measurable samp :=
    Measurable.prodMk
      (measurable_pi_iff.mpr fun i ↦ hX.comp (measurable_pi_apply (i : ℕ)))
      (measurable_pi_iff.mpr fun i ↦ hY.comp (measurable_pi_apply (i : ℕ)))
  have hae_all : ∀ᵐ ω ∂μ_inf, ∀ i : ℕ, h (g (X (ω i))) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    have hmap : μ_inf.map (fun ω : ℕ → Ω ↦ ω i) = μ :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i
    exact (Measure.tendsto_ae_map (measurable_pi_apply i).aemeasurable).eventually (hmap ▸ hH_mem)
  refine ⟨_, (hcore.comp hsamp_meas).stronglyMeasurable, ?_⟩
  filter_upwards [hae_all] with ω hω
  rw [pluginBregmanECE_def]
  dsimp only [Function.comp_apply, samp]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have ha_mem : ∀ j : Fin n,
      (if Y (ω j) = c (g (X (ω j))) then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 :=
    fun j ↦ by split_ifs <;> norm_num
  have hest_mem : kernelRegEstimator1D K σ (fun j ↦ h (g (X (ω j))))
      (fun j ↦ if Y (ω j) = c (g (X (ω j))) then (1 : ℝ) else 0) (h (g (X (ω i)))) ∈
      Set.Icc (0 : ℝ) 1 :=
    kernelRegEstimator1D_mem_Icc_of_zero_mem hK.nonneg σ _ _ _ ⟨le_rfl, zero_le_one⟩ ha_mem
  dsimp only [ψ_tilde]
  rw [Set.piecewise_eq_of_mem _ _ _ hest_mem, Set.piecewise_eq_of_mem _ _ _ (hω i)]

end PluginEstimator

section ConsistencyProofs

private lemma ae_mem_Icc_of_support_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {H : Ω → ℝ} (hH : Measurable H) {a b : ℝ} (hsupp : (μ.map H).support = Set.Icc a b) :
    ∀ᵐ ω ∂μ, H ω ∈ Set.Icc a b := by
  have h1 : ∀ᵐ t ∂(μ.map H), t ∈ Set.Icc a b := by
    rw [← hsupp]
    exact Measure.support_mem_ae
  exact (ae_map_iff hH.aemeasurable measurableSet_Icc).mp h1

private lemma condExp_snd_pushforward_1d {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H A : Ω → ℝ} (hH : Measurable H) (hA : Measurable A)
    (hA_int : Integrable A μ) {a b : ℝ} (hsupp : (μ.map H).support = Set.Icc a b)
    {m_acc : ℝ → ℝ} (hm_meas : Measurable m_acc) (hm_cont : ContinuousOn m_acc (Set.Icc a b))
    (hm_ce : μ[A | MeasurableSpace.comap H inferInstance] =ᵐ[μ] fun ω ↦ m_acc (H ω)) :
    let P_1d : Measure (ℝ × ℝ) := μ.map (fun ω ↦ (H ω, A ω))
    P_1d[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P_1d]
      fun z ↦ m_acc z.1 := by
  intro P_1d
  let φ : Ω → ℝ × ℝ := fun ω ↦ (H ω, A ω)
  have hφ : Measurable φ := hH.prodMk hA
  have hP1d_prob : IsProbabilityMeasure P_1d :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  have hP1d_fst : P_1d.map Prod.fst = μ.map H := Measure.map_map measurable_fst hφ
  have hsupp_P1d : (P_1d.map Prod.fst).support = Set.Icc a b := by rw [hP1d_fst, hsupp]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
  have hz1_mem : ∀ᵐ z ∂P_1d, z.1 ∈ Set.Icc a b :=
    ae_mem_Icc_of_support_eq P_1d measurable_fst hsupp_P1d
  have hm_int : Integrable (fun z : ℝ × ℝ ↦ m_acc z.1) P_1d :=
    (integrable_const M).mono' (hm_meas.comp measurable_fst).aestronglyMeasurable
      (hz1_mem.mono fun z hz ↦ hM z.1 hz)
  have hsnd_int : Integrable Prod.snd P_1d :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable hφ.aemeasurable).mpr hA_int
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hsnd_int
    (fun _ _ _ ↦ hm_int.integrableOn) (fun s hs _ ↦ ?_)
    (hm_meas.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable).symm
  obtain ⟨B, hB, rfl⟩ := hs
  have hpre : φ ⁻¹' (Prod.fst ⁻¹' B) = H ⁻¹' B := rfl
  have hl := setIntegral_map (μ := μ) (measurable_fst hB)
    (hm_meas.comp measurable_fst).aestronglyMeasurable hφ.aemeasurable
  have hr := setIntegral_map (μ := μ) (measurable_fst hB) measurable_snd.aestronglyMeasurable
    hφ.aemeasurable
  rw [hpre] at hl hr
  have hce_set := setIntegral_condExp hH.comap_le hA_int ⟨B, hB, rfl⟩
  have hcongr : ∫ ω in H ⁻¹' B, μ[A | MeasurableSpace.comap H inferInstance] ω ∂μ =
      ∫ ω in H ⁻¹' B, m_acc (H ω) ∂μ :=
    setIntegral_congr_ae (hH hB) (hm_ce.mono fun ω hω _ ↦ hω)
  change ∫ z in Prod.fst ⁻¹' B, m_acc z.1 ∂P_1d = ∫ z in Prod.fst ⁻¹' B, z.2 ∂P_1d
  rw [show (fun z : ℝ × ℝ ↦ m_acc z.1) = m_acc ∘ Prod.fst from rfl, hl, hr]
  exact hcongr.symm.trans hce_set

private lemma mem_Icc_of_tendsto_ae_estimator {Ω : Type*} [MeasurableSpace Ω]
    (μ_inf : Measure (ℕ → Ω)) [IsProbabilityMeasure μ_inf] {K : ℝ → ℝ} (hK : IsPaperKernel1D K)
    {σ : ℕ → ℝ} {H A : Ω → ℝ} (hA_mem : ∀ ω, A ω ∈ Set.Icc (0 : ℝ) 1) {a b : ℝ}
    {m_acc : ℝ → ℝ}
    (hunif : ∀ᵐ ω ∂μ_inf, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.Icc a b,
      |kernelRegEstimator1D K (σ n) (fun i : Fin n ↦ H (ω i)) (fun i : Fin n ↦ A (ω i)) x -
        m_acc x| ≤ ε) :
    ∀ p ∈ Set.Icc a b, m_acc p ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ω₀, hω₀⟩ := hunif.exists
  intro p hp
  have htend : Tendsto (fun n : ℕ ↦ kernelRegEstimator1D K (σ n)
      (fun i : Fin n ↦ H (ω₀ i)) (fun i : Fin n ↦ A (ω₀ i)) p) atTop (𝓝 (m_acc p)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω₀ (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    linarith [hN n hn p hp]
  have hmem : ∀ n : ℕ, kernelRegEstimator1D K (σ n)
      (fun i : Fin n ↦ H (ω₀ i)) (fun i : Fin n ↦ A (ω₀ i)) p ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    kernelRegEstimator1D_mem_Icc_of_zero_mem hK.nonneg (σ n) _ _ p ⟨le_rfl, zero_le_one⟩
      fun i ↦ hA_mem (ω₀ i)
  exact isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall hmem)

private lemma tendsto_plugin_first_term_zero {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1)) {K : ℝ → ℝ} (hK : IsPaperKernel1D K)
    {σ : ℕ → ℝ} {a b : ℝ} {m_acc : ℝ → ℝ}
    (hm_Icc : ∀ p ∈ Set.Icc a b, m_acc p ∈ Set.Icc (0 : ℝ) 1)
    {H_samp A_samp : ℕ → ℝ} (hH_mem : ∀ i, H_samp i ∈ Set.Icc a b)
    (hA_mem : ∀ i, A_samp i ∈ Set.Icc (0 : ℝ) 1)
    (hunif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.Icc a b,
      |kernelRegEstimator1D K (σ n) (fun i : Fin n ↦ H_samp i)
        (fun i : Fin n ↦ A_samp i) x - m_acc x| ≤ ε) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (ψ (kernelRegEstimator1D K (σ n) (fun j : Fin n ↦ H_samp j)
        (fun j : Fin n ↦ A_samp j) (H_samp i)) - ψ (m_acc (H_samp i)))) atTop (𝓝 0) := by
  have hunif_ψ : UniformContinuousOn ψ (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hψ_cont
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp hunif_ψ (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hunif (δ / 2) (half_pos hδ))
  refine ⟨max N₁ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN1_le : N₁ ≤ n := (le_max_left N₁ 1).trans hn
  have hterm : ∀ i : Fin n,
      |ψ (kernelRegEstimator1D K (σ n) (fun j : Fin n ↦ H_samp j)
          (fun j : Fin n ↦ A_samp j) (H_samp i)) - ψ (m_acc (H_samp i))| ≤ ε / 2 := by
    intro i
    have hi_ab : H_samp i ∈ Set.Icc a b := hH_mem i
    have hm_i : m_acc (H_samp i) ∈ Set.Icc (0 : ℝ) 1 := hm_Icc _ hi_ab
    have hest_i : kernelRegEstimator1D K (σ n) (fun j : Fin n ↦ H_samp j)
        (fun j : Fin n ↦ A_samp j) (H_samp i) ∈ Set.Icc (0 : ℝ) 1 :=
      kernelRegEstimator1D_mem_Icc_of_zero_mem hK.nonneg (σ n) _ _ _ ⟨le_rfl, zero_le_one⟩
        fun j ↦ hA_mem j
    have hdist_lt : dist (kernelRegEstimator1D K (σ n) (fun j : Fin n ↦ H_samp j)
        (fun j : Fin n ↦ A_samp j) (H_samp i)) (m_acc (H_samp i)) < δ := by
      rw [Real.dist_eq]
      linarith [hN₁ n hN1_le (H_samp i) hi_ab]
    exact (hδ_spec _ hest_i _ hm_i hdist_lt).le
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hsum_le : |∑ i : Fin n,
      (ψ (kernelRegEstimator1D K (σ n) (fun j : Fin n ↦ H_samp j)
        (fun j : Fin n ↦ A_samp j) (H_samp i)) - ψ (m_acc (H_samp i)))| ≤
      (n : ℝ) * (ε / 2) := by
    calc |∑ i : Fin n,
          (ψ (kernelRegEstimator1D K (σ n) (fun j : Fin n ↦ H_samp j)
            (fun j : Fin n ↦ A_samp j) (H_samp i)) - ψ (m_acc (H_samp i)))|
        ≤ ∑ i : Fin n, |ψ (kernelRegEstimator1D K (σ n) (fun j : Fin n ↦ H_samp j)
            (fun j : Fin n ↦ A_samp j) (H_samp i)) - ψ (m_acc (H_samp i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (ε / 2) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) * (ε / 2) := by simp
  calc (n : ℝ)⁻¹ * |∑ i : Fin n,
        (ψ (kernelRegEstimator1D K (σ n) (fun j : Fin n ↦ H_samp j)
          (fun j : Fin n ↦ A_samp j) (H_samp i)) - ψ (m_acc (H_samp i)))|
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
    _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    _ < ε := half_lt_self hε

private lemma integral_bregman_condExp_eq_expanded {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {H A : Ω → ℝ} (hH : Measurable H)
    (hA : Measurable A) (hA_mem : ∀ ω, A ω ∈ Set.Icc (0 : ℝ) 1)
    (hH_mem : ∀ᵐ ω ∂μ, H ω ∈ Set.Icc (0 : ℝ) 1)
    {m_acc : ℝ → ℝ} (hm_meas : Measurable m_acc)
    (hm_ce : μ[A | MeasurableSpace.comap H inferInstance] =ᵐ[μ] fun ω ↦ m_acc (H ω))
    {ψ ψ_tilde : ℝ → ℝ} (hψ_tilde : Measurable ψ_tilde)
    (hψ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ_tilde t = ψ t)
    {C : ℝ} (hψ_bdd : ∀ t, ‖ψ_tilde t‖ ≤ C)
    (hderiv_int : Integrable (fun ω ↦ deriv ψ (H ω)) μ) :
    ∫ ω, (ψ_tilde (m_acc (H ω)) - ψ_tilde (H ω) - deriv ψ (H ω) * (A ω - H ω)) ∂μ =
      ∫ ω, bregmanDivergence ψ
        (μ[A | MeasurableSpace.comap H inferInstance] ω) (H ω) ∂μ := by
  have hm_σ : MeasurableSpace.comap H inferInstance ≤ ‹MeasurableSpace Ω› := hH.comap_le
  have hA_int : Integrable A μ :=
    Integrable.of_bound hA.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hA_mem ω).1, (hA_mem ω).2])
  have hfW : AEStronglyMeasurable[MeasurableSpace.comap H inferInstance]
      (fun ω ↦ fderiv ℝ ψ (H ω)) μ := by
    have hf_meas : Measurable (fun w : ℝ ↦ fderiv ℝ ψ w) := by
      have heq : (fun w : ℝ ↦ fderiv ℝ ψ w) =
          fun w ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv ψ w) := by
        funext w
        refine ContinuousLinearMap.ext fun u ↦ ?_
        simp [fderiv_eq_smul_deriv, smul_eq_mul]
      rw [heq]
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.measurable.comp
        (measurable_deriv ψ)
    have hf_comap : Measurable[MeasurableSpace.comap H inferInstance]
        (fun ω ↦ fderiv ℝ ψ (H ω)) :=
      hf_meas.comp (measurable_iff_comap_le.mpr le_rfl)
    exact hf_comap.stronglyMeasurable.aestronglyMeasurable
  have hderivA_int : Integrable (fun ω ↦ deriv ψ (H ω) * A ω) μ := by
    have hmul : Integrable (fun ω ↦ A ω * deriv ψ (H ω)) μ :=
      hderiv_int.bdd_mul (c := 1) hA.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hA_mem ω).1, (hA_mem ω).2])
    simpa only [mul_comm] using hmul
  have hfWA_int : Integrable (fun ω ↦ fderiv ℝ ψ (H ω) (A ω)) μ := by
    refine hderivA_int.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  have hderivH_int : Integrable (fun ω ↦ deriv ψ (H ω) * H ω) μ := by
    have hmul : Integrable (fun ω ↦ H ω * deriv ψ (H ω)) μ :=
      hderiv_int.bdd_mul (c := 1) hH.aestronglyMeasurable (hH_mem.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hω.1, hω.2])
    simpa only [mul_comm] using hmul
  have hE_mem : ∀ᵐ ω ∂μ, μ[A | MeasurableSpace.comap H inferInstance] ω ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1).condExp_mem hm_σ hA_int isClosed_Icc (ae_of_all _ hA_mem)
  have hderivE_int : Integrable (fun ω ↦
      deriv ψ (H ω) * μ[A | MeasurableSpace.comap H inferInstance] ω) μ := by
    have hmul : Integrable (fun ω ↦
        μ[A | MeasurableSpace.comap H inferInstance] ω * deriv ψ (H ω)) μ :=
      hderiv_int.bdd_mul (c := 1)
        (stronglyMeasurable_condExp.mono hm_σ).aestronglyMeasurable
        (hE_mem.mono fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hω.1, hω.2])
    simpa only [mul_comm] using hmul
  have hcov := integral_fderiv_condExp_eq hm_σ hfW hA_int hfWA_int
  have hcov_mul : ∫ ω, deriv ψ (H ω) * A ω ∂μ =
      ∫ ω, deriv ψ (H ω) * μ[A | MeasurableSpace.comap H inferInstance] ω ∂μ := by
    simpa only [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm] using hcov
  have hψm_int : Integrable (fun ω ↦ ψ_tilde (m_acc (H ω))) μ :=
    Integrable.of_bound (hψ_tilde.comp (hm_meas.comp hH)).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ hψ_bdd _)
  have hψH_int : Integrable (fun ω ↦ ψ_tilde (H ω)) μ :=
    Integrable.of_bound (hψ_tilde.comp hH).aestronglyMeasurable C (ae_of_all _ fun ω ↦ hψ_bdd _)
  have hψE_int : Integrable (fun ω ↦
      ψ_tilde (μ[A | MeasurableSpace.comap H inferInstance] ω)) μ :=
    Integrable.of_bound
      (hψ_tilde.comp (stronglyMeasurable_condExp.mono hm_σ).measurable).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ hψ_bdd _)
  have hψm_eq_E : ∫ ω, ψ_tilde (m_acc (H ω)) ∂μ =
      ∫ ω, ψ_tilde (μ[A | MeasurableSpace.comap H inferInstance] ω) ∂μ :=
    integral_congr_ae (hm_ce.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  have hdiffA_int : Integrable (fun ω ↦ deriv ψ (H ω) * (A ω - H ω)) μ := by
    have heq : (fun ω ↦ deriv ψ (H ω) * (A ω - H ω)) =
        fun ω ↦ deriv ψ (H ω) * A ω - deriv ψ (H ω) * H ω := by ext ω; ring
    rw [heq]; exact hderivA_int.sub hderivH_int
  have hdiffE_int : Integrable (fun ω ↦
      deriv ψ (H ω) * (μ[A | MeasurableSpace.comap H inferInstance] ω - H ω)) μ := by
    have heq : (fun ω ↦ deriv ψ (H ω) * (μ[A | MeasurableSpace.comap H inferInstance] ω - H ω)) =
        fun ω ↦ deriv ψ (H ω) * μ[A | MeasurableSpace.comap H inferInstance] ω -
          deriv ψ (H ω) * H ω := by ext ω; ring
    rw [heq]; exact hderivE_int.sub hderivH_int
  have hRHS_congr : ∫ ω, bregmanDivergence ψ
      (μ[A | MeasurableSpace.comap H inferInstance] ω) (H ω) ∂μ =
      ∫ ω, (ψ_tilde (μ[A | MeasurableSpace.comap H inferInstance] ω) - ψ_tilde (H ω) -
        deriv ψ (H ω) * (μ[A | MeasurableSpace.comap H inferInstance] ω - H ω)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hE_mem, hH_mem] with ω hEω hHω
    rw [bregmanDivergence_real_eq, hψ_eq _ hEω, hψ_eq _ hHω]
  have hLHS_split : ∫ ω, (ψ_tilde (m_acc (H ω)) - ψ_tilde (H ω) -
      deriv ψ (H ω) * (A ω - H ω)) ∂μ =
      (∫ ω, ψ_tilde (m_acc (H ω)) ∂μ - ∫ ω, ψ_tilde (H ω) ∂μ) -
        (∫ ω, deriv ψ (H ω) * A ω ∂μ - ∫ ω, deriv ψ (H ω) * H ω ∂μ) := by
    have ha := integral_sub (hψm_int.sub hψH_int) hdiffA_int
    have hb := integral_sub hψm_int hψH_int
    have hc := integral_sub hderivA_int hderivH_int
    simp only [Pi.sub_apply] at ha hb hc
    have heq : (fun ω ↦ deriv ψ (H ω) * (A ω - H ω)) =
        fun ω ↦ deriv ψ (H ω) * A ω - deriv ψ (H ω) * H ω := by ext ω; ring
    rw [ha, hb, heq, hc]
  have hRHS_split : ∫ ω, (ψ_tilde (μ[A | MeasurableSpace.comap H inferInstance] ω) -
      ψ_tilde (H ω) - deriv ψ (H ω) * (μ[A | MeasurableSpace.comap H inferInstance] ω - H ω)) ∂μ =
      (∫ ω, ψ_tilde (μ[A | MeasurableSpace.comap H inferInstance] ω) ∂μ -
        ∫ ω, ψ_tilde (H ω) ∂μ) -
        (∫ ω, deriv ψ (H ω) * μ[A | MeasurableSpace.comap H inferInstance] ω ∂μ -
          ∫ ω, deriv ψ (H ω) * H ω ∂μ) := by
    have ha := integral_sub (hψE_int.sub hψH_int) hdiffE_int
    have hb := integral_sub hψE_int hψH_int
    have hc := integral_sub hderivE_int hderivH_int
    simp only [Pi.sub_apply] at ha hb hc
    have heq : (fun ω ↦ deriv ψ (H ω) *
        (μ[A | MeasurableSpace.comap H inferInstance] ω - H ω)) =
        fun ω ↦ deriv ψ (H ω) * μ[A | MeasurableSpace.comap H inferInstance] ω -
          deriv ψ (H ω) * H ω := by ext ω; ring
    rw [ha, hb, heq, hc]
  rw [hRHS_congr, hLHS_split, hRHS_split, hψm_eq_E, hcov_mul]

/-- **Almost sure plugin Bregman ECE consistency** (`\eqref{finalconverge}`): under
`IsPaperKernel1D K`, bandwidth conditions `σ_n → 0` and `n σ_n² / log n → ∞`, interval support
`[a, b] ⊆ [0, 1]` with density bounded below by `c₀ > 0`, continuous conditional accuracy `m_acc`
on `[a, b]`, and a potential `ψ` continuous on `[0, 1]` with `deriv ψ (h(g(X)))` integrable, the
plugin estimator `pluginBregmanECE` converges almost surely under `Measure.infinitePi (fun _ ↦ μ)`
to `𝔼[d_ψ(𝔼[1_{Y = c(g(X))} | h(g(X))], h(g(X)))]`. -/
theorem tendsto_ae_pluginBregmanECE {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    {K : ℝ → ℝ} (hK : IsPaperKernel1D K) {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hσ_tend : Tendsto σ atTop (𝓝 0))
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ 2 / Real.log n) atTop atTop)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hsupp : (μ.map (fun ω ↦ h (g (X ω)))).support = Set.Icc a b)
    {pH : ℝ → ℝ} (hpH_nn : ∀ t, 0 ≤ pH t) (hpH_meas : Measurable pH)
    (hpH_eq : μ.map (fun ω ↦ h (g (X ω))) = volume.withDensity (fun t ↦ ENNReal.ofReal (pH t)))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hpH_lb : ∀ t ∈ Set.Icc a b, c₀ ≤ pH t)
    {m_acc : ℝ → ℝ} (hm_meas : Measurable m_acc) (hm_cont : ContinuousOn m_acc (Set.Icc a b))
    (hm_ce : μ[accuracyIndicator X Y g c |
      MeasurableSpace.comap (fun ω ↦ h (g (X ω))) inferInstance] =ᵐ[μ]
        fun ω ↦ m_acc (h (g (X ω))))
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1))
    (hderiv_int : Integrable (fun ω ↦ deriv ψ (h (g (X ω)))) μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦
        pluginBregmanECE ψ K (σ n) g c h (fun i : Fin n ↦ X (ω i)) (fun i : Fin n ↦ Y (ω i)))
        atTop (𝓝 (∫ ω', bregmanDivergence ψ
          (μ[accuracyIndicator X Y g c |
            MeasurableSpace.comap (fun ω'' ↦ h (g (X ω''))) inferInstance] ω')
          (h (g (X ω'))) ∂μ)) := by
  classical
  let H : Ω → ℝ := fun ω ↦ h (g (X ω))
  let A : Ω → ℝ := accuracyIndicator X Y g c
  have hH : Measurable H := hh.comp (hg.comp hX)
  have hA : Measurable A := measurable_accuracyIndicator hY ((hc.comp hg).comp hX)
  have hA_mem : ∀ ω, A ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦ by
    dsimp [A]; rw [accuracyIndicator_def]; split_ifs <;> norm_num
  have hA_int : Integrable A μ := integrable_accuracyIndicator hY ((hc.comp hg).comp hX)
  let φ : Ω → ℝ × ℝ := fun ω ↦ (H ω, A ω)
  have hφ : Measurable φ := hH.prodMk hA
  let P_1d : Measure (ℝ × ℝ) := μ.map φ
  have hP1d_prob : IsProbabilityMeasure P_1d :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  have hP1d_fst : P_1d.map Prod.fst = μ.map H := Measure.map_map measurable_fst hφ
  have hsupp_P1d : (P_1d.map Prod.fst).support = Set.Icc a b := by rw [hP1d_fst, hsupp]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
  have hz1_mem : ∀ᵐ z ∂P_1d, z.1 ∈ Set.Icc a b :=
    ae_mem_Icc_of_support_eq P_1d measurable_fst hsupp_P1d
  have hz2_mem : ∀ᵐ z ∂P_1d, z.2 ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_iff hφ.aemeasurable (measurableSet_Icc.preimage measurable_snd)).mpr
      (ae_of_all _ fun ω ↦ hA_mem ω)
  have hP1d_ce : P_1d[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P_1d]
      fun z ↦ m_acc z.1 :=
    condExp_snd_pushforward_1d μ hH hA hA_int hsupp hm_meas hm_cont hm_ce
  have hP1d_noise : ∀ᵐ z ∂P_1d, |z.2 - m_acc z.1| ≤ 1 + max M 0 := by
    filter_upwards [hz1_mem, hz2_mem] with z hz1 hz2
    have hm_le : |m_acc z.1| ≤ max M 0 :=
      ((Real.norm_eq_abs _).symm.trans_le (hM z.1 hz1)).trans (le_max_left M 0)
    have hz2_le : |z.2| ≤ 1 := abs_le.mpr ⟨by linarith [hz2.1], hz2.2⟩
    exact (abs_sub z.2 (m_acc z.1)).trans (add_le_add hz2_le hm_le)
  have hP_1d : IsPaperDist1D P_1d := isPaperDist1D_of_interval ⟨a, b, hsupp_P1d⟩ hc₀
    (by positivity) hpH_nn hpH_meas (hP1d_fst.trans hpH_eq) (hsupp_P1d ▸ hpH_lb)
    hm_meas (hsupp_P1d ▸ hm_cont) hP1d_ce hP1d_noise
  obtain ⟨m', _, hm'_cont, hm'_ce, hae_1d⟩ :=
    theoremdevroye_interval_real hK hP_1d hab hsupp_P1d hσ_pos hσ_tend hbw
  have hm'_eq : Set.EqOn m' m_acc (P_1d.map Prod.fst).support :=
    eqOn_support_of_continuousOn_ae_eq P_1d (hsupp_P1d ▸ hm'_cont) (hsupp_P1d ▸ hm_cont)
      (hm'_ce.symm.trans hP1d_ce)
  let μ_inf : Measure (ℕ → Ω) := Measure.infinitePi fun _ : ℕ ↦ μ
  let Φ : (ℕ → Ω) → (ℕ → ℝ × ℝ) := fun ω n ↦ φ (ω n)
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun n ↦ hφ.comp (measurable_pi_apply n)
  have hΦ_map : μ_inf.map Φ = Measure.infinitePi fun _ : ℕ ↦ P_1d :=
    Measure.infinitePi_map_pi (fun _ : ℕ ↦ μ) (fun _ ↦ hφ)
  have hae_unif_1d : ∀ᵐ ω' ∂(Measure.infinitePi fun _ : ℕ ↦ P_1d),
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.Icc a b,
        |kernelRegEstimator1D K (σ n) (fun i : Fin n ↦ (ω' i).1)
          (fun i : Fin n ↦ (ω' i).2) x - m' x| ≤ ε := hae_1d.mono fun _ h ↦ h.1
  have hae_unif : ∀ᵐ ω ∂μ_inf, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.Icc a b,
      |kernelRegEstimator1D K (σ n) (fun i : Fin n ↦ H (ω i))
        (fun i : Fin n ↦ A (ω i)) x - m_acc x| ≤ ε := by
    have h1 := (Measure.tendsto_ae_map hΦ_meas.aemeasurable).eventually (hΦ_map ▸ hae_unif_1d)
    filter_upwards [h1] with ω hω ε hε
    filter_upwards [hω ε hε] with n hn x hx
    have heq_m : m' x = m_acc x := hm'_eq (hsupp_P1d ▸ hx)
    simpa only [Φ, φ, heq_m] using hn x hx
  have hm_Icc : ∀ p ∈ Set.Icc a b, m_acc p ∈ Set.Icc (0 : ℝ) 1 :=
    mem_Icc_of_tendsto_ae_estimator μ_inf hK hA_mem hae_unif
  have hH_mem_ab : ∀ᵐ ω ∂μ, H ω ∈ Set.Icc a b := ae_mem_Icc_of_support_eq μ hH hsupp
  have hH_mem_01 : ∀ᵐ ω ∂μ, H ω ∈ Set.Icc (0 : ℝ) 1 :=
    hH_mem_ab.mono fun _ hω ↦ ⟨ha0.trans hω.1, hω.2.trans hb1⟩
  let ψ_tilde : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).piecewise ψ 0
  have hψ_tilde : Measurable ψ_tilde :=
    ContinuousOn.measurable_piecewise hψ_cont continuousOn_const measurableSet_Icc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont
  have hψ_bdd : ∀ t : ℝ, ‖ψ_tilde t‖ ≤ max C 0 := fun t ↦ by
    dsimp only [ψ_tilde]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.piecewise_eq_of_mem _ _ _ ht]; exact (hC t ht).trans (le_max_left C 0)
    · rw [Set.piecewise_eq_of_notMem _ _ _ ht]; simp
  let f_tilde : Ω → ℝ := fun x ↦
    ψ_tilde (m_acc (H x)) - ψ_tilde (H x) - deriv ψ (H x) * (A x - H x)
  have hf_tilde_meas : Measurable f_tilde :=
    ((hψ_tilde.comp (hm_meas.comp hH)).sub (hψ_tilde.comp hH)).sub
      (((measurable_deriv ψ).comp hH).mul (hA.sub hH))
  have hf_tilde_int : Integrable f_tilde μ := by
    have h1 : Integrable (fun x ↦ ψ_tilde (m_acc (H x))) μ :=
      Integrable.of_bound (hψ_tilde.comp (hm_meas.comp hH)).aestronglyMeasurable (max C 0)
        (ae_of_all _ fun x ↦ hψ_bdd _)
    have h2 : Integrable (fun x ↦ ψ_tilde (H x)) μ :=
      Integrable.of_bound (hψ_tilde.comp hH).aestronglyMeasurable (max C 0)
        (ae_of_all _ fun x ↦ hψ_bdd _)
    have h3 : Integrable (fun x ↦ deriv ψ (H x) * (A x - H x)) μ := by
      have hmul : Integrable (fun x ↦ (A x - H x) * deriv ψ (H x)) μ :=
        hderiv_int.bdd_mul (c := 1) (hA.sub hH).aestronglyMeasurable
          (hH_mem_01.mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_le]
            constructor <;> linarith [(hA_mem x).1, (hA_mem x).2, hx.1, hx.2])
      simpa only [mul_comm] using hmul
    exact (h1.sub h2).sub h3
  let Z_tilde : ℕ → (ℕ → Ω) → ℝ := fun i ω ↦ f_tilde (ω i)
  have hZ_indep : Pairwise (fun i j ↦ Z_tilde i ⟂ᵢ[μ_inf] Z_tilde j) := fun i j hij ↦
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ : ℕ ↦ f_tilde)
      (fun _ ↦ hf_tilde_meas)).indepFun hij
  have hZ_ident_μ : ∀ i : ℕ, IdentDistrib (Z_tilde i) f_tilde μ_inf μ := fun i ↦
    ⟨(hf_tilde_meas.comp (measurable_pi_apply i)).aemeasurable, hf_tilde_meas.aemeasurable, by
      change Measure.map (f_tilde ∘ fun ω : ℕ → Ω ↦ ω i) μ_inf = Measure.map f_tilde μ
      rw [← Measure.map_map hf_tilde_meas (measurable_pi_apply i),
        Measure.infinitePi_map_eval]⟩
  have hZ_ident : ∀ i : ℕ, IdentDistrib (Z_tilde i) (Z_tilde 0) μ_inf μ_inf := fun i ↦
    (hZ_ident_μ i).trans (hZ_ident_μ 0).symm
  have hZ0_int : Integrable (Z_tilde 0) μ_inf := (hZ_ident_μ 0).symm.integrable_snd hf_tilde_int
  have hslln := strong_law_ae_real Z_tilde hZ0_int hZ_indep hZ_ident
  have hZ0_exp : μ_inf[Z_tilde 0] = ∫ x, f_tilde x ∂μ := (hZ_ident_μ 0).integral_eq
  have hint_eq : ∫ x, f_tilde x ∂μ = ∫ ω', bregmanDivergence ψ
      (μ[A | MeasurableSpace.comap H inferInstance] ω') (H ω') ∂μ :=
    integral_bregman_condExp_eq_expanded μ hH hA hA_mem hH_mem_01 hm_meas hm_ce
      hψ_tilde (fun t ht ↦ Set.piecewise_eq_of_mem _ _ _ ht) hψ_bdd hderiv_int
  have hae_all_ab : ∀ᵐ ω ∂μ_inf, ∀ i : ℕ, H (ω i) ∈ Set.Icc a b := by
    rw [ae_all_iff]
    intro i
    have hmap : μ_inf.map (fun ω : ℕ → Ω ↦ ω i) = μ :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i
    exact (Measure.tendsto_ae_map (measurable_pi_apply i).aemeasurable).eventually
      (hmap ▸ hH_mem_ab)
  filter_upwards [hae_unif, hae_all_ab, hslln] with ω hω_unif hω_ab hω_slln
  have hT1 := tendsto_plugin_first_term_zero hψ_cont hK hm_Icc hω_ab
    (fun i ↦ hA_mem (ω i)) hω_unif
  have hT2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f_tilde (ω i))
      atTop (𝓝 (∫ x, f_tilde x ∂μ)) := by
    rw [← hZ0_exp]
    refine hω_slln.congr fun n ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (f := fun i : ℕ ↦ f_tilde (ω i)), div_eq_inv_mul]
  have hsum : Tendsto (fun n : ℕ ↦
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (ψ (kernelRegEstimator1D K (σ n) (fun j : Fin n ↦ H (ω j))
          (fun j : Fin n ↦ A (ω j)) (H (ω i))) - ψ (m_acc (H (ω i))))) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, f_tilde (ω i)) atTop (𝓝 (0 + ∫ x, f_tilde x ∂μ)) :=
    hT1.add hT2
  rw [zero_add, hint_eq] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [pluginBregmanECE_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_ab : H (ω i) ∈ Set.Icc a b := hω_ab i
  have hi_01 : H (ω i) ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hi_ab.1, hi_ab.2.trans hb1⟩
  have hm_01 : m_acc (H (ω i)) ∈ Set.Icc (0 : ℝ) 1 := hm_Icc _ hi_ab
  change (ψ (kernelRegEstimator1D K (σ n) (fun j : Fin n ↦ H (ω j))
      (fun j : Fin n ↦ A (ω j)) (H (ω i))) - ψ (m_acc (H (ω i)))) +
      (ψ_tilde (m_acc (H (ω i))) - ψ_tilde (H (ω i)) -
        deriv ψ (H (ω i)) * (A (ω i) - H (ω i))) =
    ψ (kernelRegEstimator1D K (σ n) (fun j : Fin n ↦ H (ω j))
      (fun j : Fin n ↦ A (ω j)) (H (ω i))) - ψ (H (ω i)) -
      deriv ψ (H (ω i)) * (A (ω i) - H (ω i))
  dsimp only [ψ_tilde]
  rw [Set.piecewise_eq_of_mem _ _ _ hm_01, Set.piecewise_eq_of_mem _ _ _ hi_01]
  ring

/-- **Theorem `consistthm`** (`\eqref{finalconverge}`): under the assumptions of
`tendsto_ae_pluginBregmanECE`, the plugin Bregman calibration estimator `pluginBregmanECE`
converges in probability (`TendstoInMeasure` on `Measure.infinitePi (fun _ ↦ μ)`) to
`𝔼[d_ψ(𝔼[1_{Y = c(g(X))} | h(g(X))], h(g(X)))]`, under standard Lean axioms. -/
theorem consistthm {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    {K : ℝ → ℝ} (hK : IsPaperKernel1D K) {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hσ_tend : Tendsto σ atTop (𝓝 0))
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ 2 / Real.log n) atTop atTop)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hsupp : (μ.map (fun ω ↦ h (g (X ω)))).support = Set.Icc a b)
    {pH : ℝ → ℝ} (hpH_nn : ∀ t, 0 ≤ pH t) (hpH_meas : Measurable pH)
    (hpH_eq : μ.map (fun ω ↦ h (g (X ω))) = volume.withDensity (fun t ↦ ENNReal.ofReal (pH t)))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hpH_lb : ∀ t ∈ Set.Icc a b, c₀ ≤ pH t)
    {m_acc : ℝ → ℝ} (hm_meas : Measurable m_acc) (hm_cont : ContinuousOn m_acc (Set.Icc a b))
    (hm_ce : μ[accuracyIndicator X Y g c |
      MeasurableSpace.comap (fun ω ↦ h (g (X ω))) inferInstance] =ᵐ[μ]
        fun ω ↦ m_acc (h (g (X ω))))
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1))
    (hderiv_int : Integrable (fun ω ↦ deriv ψ (h (g (X ω)))) μ) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ μ)
      (fun n ω ↦ pluginBregmanECE ψ K (σ n) g c h
        (fun i : Fin n ↦ X (ω i)) (fun i : Fin n ↦ Y (ω i)))
      atTop
      (fun _ ↦ ∫ ω', bregmanDivergence ψ
        (μ[accuracyIndicator X Y g c |
          MeasurableSpace.comap (fun ω'' ↦ h (g (X ω''))) inferInstance] ω')
        (h (g (X ω'))) ∂μ) := by
  have hH_mem : ∀ᵐ ω ∂μ, h (g (X ω)) ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_mem_Icc_of_support_eq μ (hh.comp (hg.comp hX)) hsupp).mono
      fun _ hω ↦ ⟨ha0.trans hω.1, hω.2.trans hb1⟩
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun ω : ℕ → Ω ↦
      pluginBregmanECE ψ K (σ n) g c h (fun i : Fin n ↦ X (ω i)) (fun i : Fin n ↦ Y (ω i)))
      (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    fun n ↦ aestronglyMeasurable_pluginBregmanECE μ hX hY hg hc hh hH_mem hψ_cont hK (σ n) n
  exact tendstoInMeasure_of_tendsto_ae hmeas
    (tendsto_ae_pluginBregmanECE μ hX hY hg hc hh hK hσ_pos hσ_tend hbw ha0 hab hb1 hsupp
      hpH_nn hpH_meas hpH_eq hc₀ hpH_lb hm_meas hm_cont hm_ce hψ_cont hderiv_int)

private lemma integrable_deriv_comp_of_contDiffOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {H : Ω → ℝ} (hH : Measurable H)
    (hH_mem : ∀ᵐ ω ∂μ, H ω ∈ Set.Icc (0 : ℝ) 1) {ψ : ℝ → ℝ} {V : Set ℝ}
    (hV : IsOpen V) (hsV : Set.Icc (0 : ℝ) 1 ⊆ V) (hψ_diff : ContDiffOn ℝ 1 ψ V) :
    Integrable (fun ω ↦ deriv ψ (H ω)) μ := by
  have hderiv_cont : ContinuousOn (deriv ψ) (Set.Icc (0 : ℝ) 1) := by
    have hcont : ContinuousOn (fun t ↦ fderiv ℝ ψ t 1) V := by
      have hfd := (hψ_diff.continuousOn_fderivWithin hV.uniqueDiffOn le_rfl).congr fun t ht ↦
        (((hψ_diff.contDiffAt (hV.mem_nhds ht)).differentiableAt one_ne_zero).fderivWithin
          (hV.uniqueDiffWithinAt ht)).symm
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hfd
    refine (hcont.mono hsV).congr fun t _ ↦ ?_
    dsimp only
    rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont
  refine Integrable.of_bound ((measurable_deriv ψ).comp hH).aestronglyMeasurable C ?_
  filter_upwards [hH_mem] with ω hω
  exact hC (H ω) hω

/-- Smooth (`C¹` on an open neighborhood `V ⊇ [0, 1]`) specialization of **Theorem `consistthm`**,
discharging integrability of `deriv ψ (h (g (X ω)))` automatically via compactness of `[0, 1]`. -/
theorem consistthm_of_contDiff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    {K : ℝ → ℝ} (hK : IsPaperKernel1D K) {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hσ_tend : Tendsto σ atTop (𝓝 0))
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ 2 / Real.log n) atTop atTop)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hsupp : (μ.map (fun ω ↦ h (g (X ω)))).support = Set.Icc a b)
    {pH : ℝ → ℝ} (hpH_nn : ∀ t, 0 ≤ pH t) (hpH_meas : Measurable pH)
    (hpH_eq : μ.map (fun ω ↦ h (g (X ω))) = volume.withDensity (fun t ↦ ENNReal.ofReal (pH t)))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hpH_lb : ∀ t ∈ Set.Icc a b, c₀ ≤ pH t)
    {m_acc : ℝ → ℝ} (hm_meas : Measurable m_acc) (hm_cont : ContinuousOn m_acc (Set.Icc a b))
    (hm_ce : μ[accuracyIndicator X Y g c |
      MeasurableSpace.comap (fun ω ↦ h (g (X ω))) inferInstance] =ᵐ[μ]
        fun ω ↦ m_acc (h (g (X ω))))
    {ψ : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) (hsV : Set.Icc (0 : ℝ) 1 ⊆ V)
    (hψ_diff : ContDiffOn ℝ 1 ψ V) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ μ)
      (fun n ω ↦ pluginBregmanECE ψ K (σ n) g c h
        (fun i : Fin n ↦ X (ω i)) (fun i : Fin n ↦ Y (ω i)))
      atTop
      (fun _ ↦ ∫ ω', bregmanDivergence ψ
        (μ[accuracyIndicator X Y g c |
          MeasurableSpace.comap (fun ω'' ↦ h (g (X ω''))) inferInstance] ω')
        (h (g (X ω'))) ∂μ) := by
  have hH_mem : ∀ᵐ ω ∂μ, h (g (X ω)) ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_mem_Icc_of_support_eq μ (hh.comp (hg.comp hX)) hsupp).mono
      fun _ hω ↦ ⟨ha0.trans hω.1, hω.2.trans hb1⟩
  have hderiv_int := integrable_deriv_comp_of_contDiffOn μ (hh.comp (hg.comp hX)) hH_mem
    hV hsV hψ_diff
  exact consistthm μ hX hY hg hc hh hK hσ_pos hσ_tend hbw ha0 hab hb1 hsupp hpH_nn hpH_meas
    hpH_eq hc₀ hpH_lb hm_meas hm_cont hm_ce (hψ_diff.continuousOn.mono hsV) hderiv_int

/-- Brier score (`ψ(t) = t²`) instantiation of `consistthm_of_contDiff`, showing consistency of
the plugin estimator towards the squared $L^2$ confidence calibration error
`confLqECE 2 μ X Y g c h`. -/
theorem consistthm_brier {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    {K : ℝ → ℝ} (hK : IsPaperKernel1D K) {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hσ_tend : Tendsto σ atTop (𝓝 0))
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ 2 / Real.log n) atTop atTop)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hsupp : (μ.map (fun ω ↦ h (g (X ω)))).support = Set.Icc a b)
    {pH : ℝ → ℝ} (hpH_nn : ∀ t, 0 ≤ pH t) (hpH_meas : Measurable pH)
    (hpH_eq : μ.map (fun ω ↦ h (g (X ω))) = volume.withDensity (fun t ↦ ENNReal.ofReal (pH t)))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hpH_lb : ∀ t ∈ Set.Icc a b, c₀ ≤ pH t)
    {m_acc : ℝ → ℝ} (hm_meas : Measurable m_acc) (hm_cont : ContinuousOn m_acc (Set.Icc a b))
    (hm_ce : μ[accuracyIndicator X Y g c |
      MeasurableSpace.comap (fun ω ↦ h (g (X ω))) inferInstance] =ᵐ[μ]
        fun ω ↦ m_acc (h (g (X ω)))) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ μ)
      (fun n ω ↦ pluginBregmanECE (fun t : ℝ ↦ t ^ 2) K (σ n) g c h
        (fun i : Fin n ↦ X (ω i)) (fun i : Fin n ↦ Y (ω i)))
      atTop
      (fun _ ↦ confLqECE 2 μ X Y g c h) := by
  have hdiff : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ 2) Set.univ :=
    (contDiff_id.pow 2).contDiffOn
  have hcons := consistthm_of_contDiff μ hX hY hg hc hh hK hσ_pos hσ_tend hbw ha0 hab hb1 hsupp
    hpH_nn hpH_meas hpH_eq hc₀ hpH_lb hm_meas hm_cont hm_ce isOpen_univ (Set.subset_univ _) hdiff
  have hlim : (∫ ω', bregmanDivergence (fun t : ℝ ↦ t ^ 2)
      (μ[accuracyIndicator X Y g c |
        MeasurableSpace.comap (fun ω'' ↦ h (g (X ω''))) inferInstance] ω')
      (h (g (X ω'))) ∂μ) = confLqECE 2 μ X Y g c h := by
    rw [confLqECE_def]
    refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
    dsimp only
    rw [bregmanDivergence_real_eq, (hasDerivAt_pow 2 (h (g (X ω')))).deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [sq_abs]
    ring
  simpa only [hlim] using hcons

/-- Binary KL / logistic potential (`binaryEntropyPotential`) instantiation of `consistthm` on any
strictly interior confidence interval `[a, b] ⊂ (0, 1)`. -/
theorem consistthm_kl_bounded_interior {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    {K : ℝ → ℝ} (hK : IsPaperKernel1D K) {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hσ_tend : Tendsto σ atTop (𝓝 0))
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ 2 / Real.log n) atTop atTop)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hsupp : (μ.map (fun ω ↦ h (g (X ω)))).support = Set.Icc a b)
    {pH : ℝ → ℝ} (hpH_nn : ∀ t, 0 ≤ pH t) (hpH_meas : Measurable pH)
    (hpH_eq : μ.map (fun ω ↦ h (g (X ω))) = volume.withDensity (fun t ↦ ENNReal.ofReal (pH t)))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hpH_lb : ∀ t ∈ Set.Icc a b, c₀ ≤ pH t)
    {m_acc : ℝ → ℝ} (hm_meas : Measurable m_acc) (hm_cont : ContinuousOn m_acc (Set.Icc a b))
    (hm_ce : μ[accuracyIndicator X Y g c |
      MeasurableSpace.comap (fun ω ↦ h (g (X ω))) inferInstance] =ᵐ[μ]
        fun ω ↦ m_acc (h (g (X ω)))) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ μ)
      (fun n ω ↦ pluginBregmanECE binaryEntropyPotential K (σ n) g c h
        (fun i : Fin n ↦ X (ω i)) (fun i : Fin n ↦ Y (ω i)))
      atTop
      (fun _ ↦ ∫ ω', bregmanDivergence binaryEntropyPotential
        (μ[accuracyIndicator X Y g c |
          MeasurableSpace.comap (fun ω'' ↦ h (g (X ω''))) inferInstance] ω')
        (h (g (X ω'))) ∂μ) := by
  have hH_ab : ∀ᵐ ω ∂μ, h (g (X ω)) ∈ Set.Icc a b :=
    ae_mem_Icc_of_support_eq μ (hh.comp (hg.comp hX)) hsupp
  have hderiv_int : Integrable (fun ω ↦ deriv binaryEntropyPotential (h (g (X ω)))) μ := by
    have hsm : AEStronglyMeasurable
        (fun ω ↦ deriv binaryEntropyPotential (h (g (X ω)))) μ :=
      ((measurable_deriv binaryEntropyPotential).comp (hh.comp (hg.comp hX))).aestronglyMeasurable
    refine Integrable.of_bound hsm ((-Real.log a) + (-Real.log (1 - b))) ?_
    filter_upwards [hH_ab] with ω hω
    have ht0 : 0 < h (g (X ω)) := ha0.trans_le hω.1
    have ht1 : h (g (X ω)) < 1 := hω.2.trans_lt hb1
    rw [(hasDerivAt_binaryEntropyPotential ht0 ht1).deriv, Real.norm_eq_abs]
    have hlog_t_le : |Real.log (h (g (X ω)))| ≤ -Real.log a := by
      have ha_le : Real.log a ≤ Real.log (h (g (X ω))) := Real.log_le_log ha0 hω.1
      have ht_le : Real.log (h (g (X ω))) ≤ 0 := Real.log_nonpos ht0.le ht1.le
      rw [abs_of_nonpos ht_le]
      linarith
    have hlog_1mt_le : |Real.log (1 - h (g (X ω)))| ≤ -Real.log (1 - b) := by
      have h1b_pos : 0 < 1 - b := sub_pos.mpr hb1
      have hb_le : Real.log (1 - b) ≤ Real.log (1 - h (g (X ω))) :=
        Real.log_le_log h1b_pos (sub_le_sub_left hω.2 1)
      have h1t_le : Real.log (1 - h (g (X ω))) ≤ 0 :=
        Real.log_nonpos (sub_nonneg.mpr ht1.le) (sub_le_self 1 ht0.le)
      rw [abs_of_nonpos h1t_le]
      linarith
    exact (abs_sub _ _).trans (add_le_add hlog_t_le hlog_1mt_le)
  exact consistthm μ hX hY hg hc hh hK hσ_pos hσ_tend hbw ha0.le hab hb1.le hsupp hpH_nn
    hpH_meas hpH_eq hc₀ hpH_lb hm_meas hm_cont hm_ce continuousOn_binaryEntropyPotential
    hderiv_int

/-- **Theorem `consistencyprop`** (Section 4.2): full-interval `[0, 1]` specialization of
`consistthm_of_contDiff` when `supp(P_{h(g(X))}) = Set.Icc (0 : ℝ) 1`, under standard Lean
axioms. -/
theorem consistencyprop {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    {K : ℝ → ℝ} (hK : IsPaperKernel1D K) {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hσ_tend : Tendsto σ atTop (𝓝 0))
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ 2 / Real.log n) atTop atTop)
    (hsupp : (μ.map (fun ω ↦ h (g (X ω)))).support = Set.Icc (0 : ℝ) 1)
    {pH : ℝ → ℝ} (hpH_nn : ∀ t, 0 ≤ pH t) (hpH_meas : Measurable pH)
    (hpH_eq : μ.map (fun ω ↦ h (g (X ω))) = volume.withDensity (fun t ↦ ENNReal.ofReal (pH t)))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hpH_lb : ∀ t ∈ Set.Icc (0 : ℝ) 1, c₀ ≤ pH t)
    {m_acc : ℝ → ℝ} (hm_meas : Measurable m_acc)
    (hm_cont : ContinuousOn m_acc (Set.Icc (0 : ℝ) 1))
    (hm_ce : μ[accuracyIndicator X Y g c |
      MeasurableSpace.comap (fun ω ↦ h (g (X ω))) inferInstance] =ᵐ[μ]
        fun ω ↦ m_acc (h (g (X ω))))
    {ψ : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) (hsV : Set.Icc (0 : ℝ) 1 ⊆ V)
    (hψ_diff : ContDiffOn ℝ 1 ψ V) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ μ)
      (fun n ω ↦ pluginBregmanECE ψ K (σ n) g c h
        (fun i : Fin n ↦ X (ω i)) (fun i : Fin n ↦ Y (ω i)))
      atTop
      (fun _ ↦ ∫ ω', bregmanDivergence ψ
        (μ[accuracyIndicator X Y g c |
          MeasurableSpace.comap (fun ω'' ↦ h (g (X ω''))) inferInstance] ω')
        (h (g (X ω'))) ∂μ) :=
  consistthm_of_contDiff μ hX hY hg hc hh hK hσ_pos hσ_tend hbw le_rfl zero_lt_one le_rfl hsupp
    hpH_nn hpH_meas hpH_eq hc₀ hpH_lb hm_meas hm_cont hm_ce hV hsV hψ_diff

end ConsistencyProofs

end Papers.arxiv_2406_04068
