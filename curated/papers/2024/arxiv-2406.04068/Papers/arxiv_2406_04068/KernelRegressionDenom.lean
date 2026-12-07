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

public import PaperLib.Statistics.Nonparametric.Regression
public import Papers.arxiv_2406_04068.KernelVC

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Nadaraya–Watson Kernel Regression Denominator Lower Bound and Uniform Bias Convergence

This module provides the kernel regression definitions, measure-theoretic utilities, uniform
denominator lower bound, and uniform bias convergence used in Appendix C (`sec:calsharpproofs`) of
Chidambaram and Ge (2024) (`arXiv:2406.04068v1`):

1. `kernelRegDenom`, `kernelRegEstimator`, and exact bridges to
   `ProbabilityTheory.nadarayaWatsonDenom` / `ProbabilityTheory.nadarayaWatsonEstimator`.
2. `euclidean1DEquiv` and `measurePreserving_euclidean1DEquiv`: isometric and Lebesgue
   measure-preserving identification between `EuclideanSpace ℝ (Fin 1)` and `ℝ`, plus
   `isAhlforsRegularDist_of_interval` for compact intervals `[a, b]` (`a < b`).
3. `exists_volume_lt_measureReal_lt`: uniform `ε`–`δ` absolute continuity on `volume` for
   `P_X ≪ volume` (guarded via `volume A < ENNReal.ofReal δ` since `volume.real ⊤ = 0`).
4. `eventually_denom_ge_of_ahlfors`, `abs_nw_m_sub_m_le`, and `bias_sup_tendsto_zero`: almost sure
   uniform denominator lower bound `c_den * n * σ_n^d` under `IsAhlforsRegularDist`, and uniform
   convergence of the regression bias under `IsRepairedKernel`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_04068

section KernelRegressionDefs

/-- Nadaraya–Watson kernel denominator $\sum_{i=1}^n K((x - X_i)/\sigma)$ in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def kernelRegDenom {d n : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, K (σ⁻¹ • (x - X i))

lemma kernelRegDenom_def {d n : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    kernelRegDenom K σ X x = ∑ i : Fin n, K (σ⁻¹ • (x - X i)) :=
  rfl

/-- Nadaraya–Watson kernel regression estimator (`\eqref{kernelreg}`) in
`EuclideanSpace ℝ (Fin d)` (guarded to `0` when the denominator vanishes). -/
noncomputable def kernelRegEstimator {d n : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if kernelRegDenom K σ X x = 0 then 0
  else (∑ i : Fin n, K (σ⁻¹ • (x - X i)) * Y i) / kernelRegDenom K σ X x

lemma kernelRegEstimator_def {d n : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelRegEstimator K σ X Y x =
      if kernelRegDenom K σ X x = 0 then 0
      else (∑ i : Fin n, K (σ⁻¹ • (x - X i)) * Y i) / kernelRegDenom K σ X x :=
  rfl

lemma kernelRegDenom_eq_nadarayaWatsonDenom {d n : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ → ℝ} (hK : ∀ z, K z = L ‖z‖)
    {σ : ℝ} (hσ : 0 < σ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelRegDenom K σ X x = nadarayaWatsonDenom L σ X x := by
  rw [kernelRegDenom_def, nadarayaWatsonDenom_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hK, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), ← dist_eq_norm,
    div_eq_inv_mul]

lemma kernelRegEstimator_eq_nadarayaWatsonEstimator {d n : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ → ℝ} (hK : ∀ z, K z = L ‖z‖)
    {σ : ℝ} (hσ : 0 < σ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelRegEstimator K σ X Y x = nadarayaWatsonEstimator L σ X Y x := by
  rw [kernelRegEstimator_def, nadarayaWatsonEstimator_eq_ite,
    kernelRegDenom_eq_nadarayaWatsonDenom hK hσ]
  split_ifs with h0
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hK, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), ← dist_eq_norm,
      div_eq_inv_mul]

lemma le_kernelRegEstimator {d n : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_nn : ∀ z, 0 ≤ K z) (σ : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hne : kernelRegDenom K σ X x ≠ 0) {a : ℝ}
    (ha : ∀ i, a ≤ Y i) :
    a ≤ kernelRegEstimator K σ X Y x := by
  rw [kernelRegEstimator_def]
  simp only [hne, ↓reduceIte]
  have hden_pos : 0 < kernelRegDenom K σ X x :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hK_nn _) hne.symm
  rw [le_div_iff₀ hden_pos, kernelRegDenom_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm a]
  exact mul_le_mul_of_nonneg_left (ha i) (hK_nn _)

lemma kernelRegEstimator_le {d n : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_nn : ∀ z, 0 ≤ K z) (σ : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hne : kernelRegDenom K σ X x ≠ 0) {b : ℝ}
    (hb : ∀ i, Y i ≤ b) :
    kernelRegEstimator K σ X Y x ≤ b := by
  rw [kernelRegEstimator_def]
  simp only [hne, ↓reduceIte]
  have hden_pos : 0 < kernelRegDenom K σ X x :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hK_nn _) hne.symm
  rw [div_le_iff₀ hden_pos, kernelRegDenom_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left (hb i) (hK_nn _)

lemma kernelRegEstimator_mem_Icc_of_zero_mem {d n : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_nn : ∀ z, 0 ≤ K z) (σ : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc a b)
    (hY : ∀ i, Y i ∈ Set.Icc a b) :
    kernelRegEstimator K σ X Y x ∈ Set.Icc a b := by
  by_cases hne : kernelRegDenom K σ X x = 0
  · rw [kernelRegEstimator_def]
    simp only [hne, ↓reduceIte]
    exact h0
  · exact ⟨le_kernelRegEstimator hK_nn σ X Y x hne fun i ↦ (hY i).1,
      kernelRegEstimator_le hK_nn σ X Y x hne fun i ↦ (hY i).2⟩

end KernelRegressionDefs

section Euclidean1DEquiv

/-- Isometric equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
noncomputable def euclidean1DEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  left_inv x := by
    ext i
    rw [Fin.eq_zero i]
  right_inv _ := rfl
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    have h : dist x y = |x 0 - y 0| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    exact (Real.dist_eq _ _).trans h.symm

@[simp]
lemma euclidean1DEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) : euclidean1DEquiv x = x 0 :=
  rfl

@[simp]
lemma euclidean1DEquiv_symm_apply (t : ℝ) (i : Fin 1) : euclidean1DEquiv.symm t i = t :=
  rfl

lemma measurePreserving_euclidean1DEquiv :
    MeasurePreserving euclidean1DEquiv (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume := by
  have heq : (euclidean1DEquiv : EuclideanSpace ℝ (Fin 1) → ℝ) =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ∘ (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm := by
    ext x
    rfl
  rw [heq]
  exact (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_toLp (Fin 1)).symm

lemma measurePreserving_euclidean1DEquiv_symm :
    MeasurePreserving euclidean1DEquiv.symm
      (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  have heq : (euclidean1DEquiv.symm : ℝ → EuclideanSpace ℝ (Fin 1)) =
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
    ext t i
    rfl
  rw [heq]
  exact (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm

/-- Every 1D distribution satisfying `IsPaperDist 1 P` whose support is a nondegenerate compact
interval `euclidean1DEquiv ⁻¹' Set.Icc a b` (`a < b`) automatically satisfies
`IsAhlforsRegularDist 1 P`. -/
theorem isAhlforsRegularDist_of_interval {P : Measure (EuclideanSpace ℝ (Fin 1) × ℝ)}
    (hP : IsPaperDist 1 P) {a b : ℝ} (hab : a < b)
    (hsupp : (P.map Prod.fst).support = euclidean1DEquiv ⁻¹' Set.Icc a b) :
    IsAhlforsRegularDist 1 P := by
  refine ⟨hP, 1, (b - a) / 2, zero_lt_one, by linarith, fun x hx r hr ↦ ?_⟩
  have hx_mem : euclidean1DEquiv x ∈ Set.Icc a b := by
    rwa [hsupp] at hx
  have hpre : euclidean1DEquiv.symm ⁻¹'
      ((P.map Prod.fst).support ∩ Metric.closedBall x r) =
      Set.Icc a b ∩ Metric.closedBall (euclidean1DEquiv x) r := by
    ext t
    simp only [Set.mem_preimage, Set.mem_inter_iff, hsupp, Metric.mem_closedBall,
      euclidean1DEquiv.apply_symm_apply]
    constructor
    · rintro ⟨ht1, ht2⟩
      refine ⟨ht1, ?_⟩
      rw [← euclidean1DEquiv.dist_eq, euclidean1DEquiv.apply_symm_apply] at ht2
      exact ht2
    · rintro ⟨ht1, ht2⟩
      refine ⟨ht1, ?_⟩
      rw [← euclidean1DEquiv.symm.dist_eq t (euclidean1DEquiv x),
        euclidean1DEquiv.symm_apply_apply] at ht2
      exact ht2
  have hmeas_set : MeasurableSet ((P.map Prod.fst).support ∩ Metric.closedBall x r) :=
    (Measure.isClosed_support.measurableSet).inter Metric.isClosed_closedBall.measurableSet
  have hvol_eq : volume ((P.map Prod.fst).support ∩ Metric.closedBall x r) =
      volume (Set.Icc a b ∩ Metric.closedBall (euclidean1DEquiv x) r) := by
    rw [← hpre]
    exact (measurePreserving_euclidean1DEquiv_symm.measure_preimage
      hmeas_set.nullMeasurableSet).symm
  have hr0 : 0 < r := hr.1
  have hrr₀ : r ≤ (b - a) / 2 := hr.2
  have hvol_ge : ENNReal.ofReal r ≤
      volume (Set.Icc a b ∩ Metric.closedBall (euclidean1DEquiv x) r) := by
    by_cases hmid : euclidean1DEquiv x ≤ (a + b) / 2
    · have hsub : Set.Icc (euclidean1DEquiv x) (euclidean1DEquiv x + r) ⊆
          Set.Icc a b ∩ Metric.closedBall (euclidean1DEquiv x) r := by
        intro t ht
        refine ⟨⟨hx_mem.1.trans ht.1, ht.2.trans (by linarith)⟩, ?_⟩
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc ENNReal.ofReal r
          = volume (Set.Icc (euclidean1DEquiv x) (euclidean1DEquiv x + r)) := by
            rw [Real.volume_Icc, add_sub_cancel_left]
        _ ≤ volume (Set.Icc a b ∩ Metric.closedBall (euclidean1DEquiv x) r) :=
            measure_mono hsub
    · have hmid' : (a + b) / 2 < euclidean1DEquiv x := lt_of_not_ge hmid
      have hsub : Set.Icc (euclidean1DEquiv x - r) (euclidean1DEquiv x) ⊆
          Set.Icc a b ∩ Metric.closedBall (euclidean1DEquiv x) r := by
        intro t ht
        refine ⟨⟨(by linarith : a ≤ euclidean1DEquiv x - r).trans ht.1,
          ht.2.trans hx_mem.2⟩, ?_⟩
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc ENNReal.ofReal r
          = volume (Set.Icc (euclidean1DEquiv x - r) (euclidean1DEquiv x)) := by
            rw [Real.volume_Icc, sub_sub_cancel]
        _ ≤ volume (Set.Icc a b ∩ Metric.closedBall (euclidean1DEquiv x) r) :=
            measure_mono hsub
  rw [one_mul, pow_one, Measure.real_def, hvol_eq]
  exact (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top
      (by
        rw [Real.volume_closedBall]
        exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right))).mp hvol_ge

end Euclidean1DEquiv

section InfinitePiAndAbsoluteContinuity

lemma map_infinitePi_prefix_eq_pi {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ P)).map (fun ω (i : Fin n) ↦ ω i) =
      Measure.pi (fun _ : Fin n ↦ P) := by
  have hind : iIndepFun (fun (i : Fin n) (ω : ℕ → α) ↦ ω i)
      (Measure.infinitePi (fun _ : ℕ ↦ P)) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ a ↦ a)
      fun _ ↦ measurable_id).precomp Fin.val_injective
  rw [hind.map_fun_eq_pi_map fun (i : Fin n) ↦
    ((measurable_pi_apply (i : ℕ)).aemeasurable : AEMeasurable (fun ω : ℕ → α ↦ ω i) _)]
  simp [Measure.infinitePi_map_eval]

lemma map_infinitePi_prefix_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsProbabilityMeasure P] {φ : α → β} (hφ : Measurable φ) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ P)).map (fun ω (i : Fin n) ↦ φ (ω i)) =
      Measure.pi (fun _ : Fin n ↦ P.map φ) := by
  have hind : iIndepFun (fun (i : Fin n) (ω : ℕ → α) ↦ φ (ω i))
      (Measure.infinitePi (fun _ : ℕ ↦ P)) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ a ↦ φ a)
      fun _ ↦ hφ).precomp Fin.val_injective
  have hmeas : ∀ i : Fin n,
      AEMeasurable (fun ω : ℕ → α ↦ φ (ω (i : ℕ))) (Measure.infinitePi fun _ : ℕ ↦ P) :=
    fun i ↦ hφ.comp_aemeasurable (measurable_pi_apply (i : ℕ)).aemeasurable
  rw [hind.map_fun_eq_pi_map hmeas]
  congr 1
  funext i
  change (Measure.infinitePi (fun _ : ℕ ↦ P)).map (φ ∘ fun ω : ℕ → α ↦ ω (i : ℕ)) = P.map φ
  rw [← Measure.map_map hφ (measurable_pi_apply (i : ℕ)),
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) (i : ℕ)]

lemma ae_all_mem_support {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), ∀ n : ℕ, (ω n).1 ∈ (P.map Prod.fst).support := by
  rw [ae_all_iff]
  intro n
  have hcomp : (P.map Prod.fst) (P.map Prod.fst).supportᶜ = 0 := Measure.measure_compl_support
  have hm : (Measure.infinitePi fun _ : ℕ ↦ P).map (fun ω ↦ (ω n).1) = P.map Prod.fst := by
    have hmap_n : (Measure.infinitePi fun _ : ℕ ↦ P).map (fun ω ↦ ω n) = P :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) n
    change (Measure.infinitePi fun _ : ℕ ↦ P).map (Prod.fst ∘ fun ω ↦ ω n) = P.map Prod.fst
    rw [← Measure.map_map measurable_fst (measurable_pi_apply n), hmap_n]
  have hmeas_n : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin d) × ℝ ↦ (ω n).1) :=
    measurable_fst.comp (measurable_pi_apply n)
  rw [ae_iff]
  have hpre : {ω : ℕ → EuclideanSpace ℝ (Fin d) × ℝ |
      ¬(ω n).1 ∈ (P.map Prod.fst).support} =
      (fun ω ↦ (ω n).1) ⁻¹' ((P.map Prod.fst).supportᶜ) := rfl
  rw [hpre, ← Measure.map_apply hmeas_n Measure.isClosed_support.measurableSet.compl, hm, hcomp]

/-- Uniform `ε`–`δ` absolute continuity of a density-induced probability measure `P_X ≪ volume`.
Uses `volume A < ENNReal.ofReal δ` (rather than `volume.real A < δ`) to guard against
`volume.real ⊤ = 0`. -/
theorem exists_volume_lt_measureReal_lt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (P_X : Measure α) [IsProbabilityMeasure P_X]
    {p : α → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (hp_meas : Measurable p)
    (hP_eq : P_X = μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A : Set α, MeasurableSet A → μ A < ENNReal.ofReal δ → P_X.real A < ε := by
  have hint_p : Integrable p μ := by
    refine ⟨hp_meas.aestronglyMeasurable, ?_⟩
    have hlt : ∫⁻ x, ‖p x‖ₑ ∂μ < ⊤ := by
      have heq : (fun x ↦ ‖p x‖ₑ) = fun x ↦ ENNReal.ofReal (p x) := by
        ext x
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hp_nn x)]
      rw [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hP_eq,
        measure_univ]
      exact ENNReal.one_lt_top
    exact hlt
  let f : ℕ → α → ℝ := fun n x ↦ {y | (n : ℝ) < p y}.indicator p x
  have hf_meas : ∀ n, AEStronglyMeasurable (f n) μ := fun n ↦
    (hp_meas.indicator (measurableSet_lt measurable_const hp_meas)).aestronglyMeasurable
  have hf_le : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ p x := fun n ↦ ae_of_all μ fun x ↦ by
    dsimp [f]
    by_cases hx : (n : ℝ) < p x
    · rw [Set.indicator_of_mem hx, abs_of_nonneg (hp_nn x)]
    · rw [Set.indicator_of_notMem hx, abs_zero]
      exact hp_nn x
  have hf_tend : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := ae_of_all μ fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (p x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnot : ¬ (n : ℝ) < p x := not_lt.mpr (hN.trans (Nat.cast_le.mpr hn))
    simp [f, hnot]
  have htend := tendsto_integral_of_dominated_convergence p hf_meas hint_p hf_le hf_tend
  rw [integral_zero] at htend
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  have hM_tail : ∫ x in {y | (M + 1 : ℕ) < p y}, p x ∂μ < ε / 2 := by
    have h0 := hM (M + 1) (Nat.le_add_right M 1)
    have hnn : 0 ≤ ∫ x, f (M + 1) x ∂μ := integral_nonneg fun x ↦ by
      dsimp [f]
      by_cases hx : ((M + 1 : ℕ) : ℝ) < p x
      · rw [Set.indicator_of_mem hx]
        exact hp_nn x
      · rw [Set.indicator_of_notMem hx]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
    rw [← integral_indicator (measurableSet_lt measurable_const hp_meas)]
    simpa [f] using h0
  let B : ℝ := ((M + 1 : ℕ) : ℝ)
  have hB : 0 < B := by positivity
  refine ⟨ε / (2 * B), by positivity, fun A hA hμA ↦ ?_⟩
  let A₁ := A ∩ {y | p y ≤ B}
  let A₂ := A ∩ {y | B < p y}
  have hA₁ : MeasurableSet A₁ := hA.inter (measurableSet_le hp_meas measurable_const)
  have hA₂ : MeasurableSet A₂ := hA.inter (measurableSet_lt measurable_const hp_meas)
  have hsub : A ⊆ A₁ ∪ A₂ := fun x hx ↦ by
    rcases le_or_gt (p x) B with hle | hgt
    · exact Or.inl ⟨hx, hle⟩
    · exact Or.inr ⟨hx, hgt⟩
  have hpart₁ : P_X A₁ ≤ ENNReal.ofReal (B * μ.real A) := by
    rw [hP_eq, withDensity_apply _ hA₁]
    have hmono : ∫⁻ x in A₁, ENNReal.ofReal (p x) ∂μ ≤ ∫⁻ _ in A₁, ENNReal.ofReal B ∂μ :=
      setLIntegral_mono' hA₁ fun x hx ↦ ENNReal.ofReal_le_ofReal hx.2
    refine hmono.trans ?_
    rw [setLIntegral_const, ENNReal.ofReal_mul hB.le]
    refine mul_le_mul' le_rfl ?_
    have hfin : μ A ≠ ⊤ := (hμA.trans_le le_top).ne
    calc μ A₁ ≤ μ A := measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal (μ.real A) := by
          rw [Measure.real_def, ENNReal.ofReal_toReal hfin]
  have hpart₁_real : P_X.real A₁ < ε / 2 := by
    have hlt_real : μ.real A < ε / (2 * B) := by
      have hfin : μ A ≠ ⊤ := (hμA.trans_le le_top).ne
      rw [Measure.real_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / (2 * B))]
      exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hμA
    calc P_X.real A₁ ≤ B * μ.real A := by
          rw [Measure.real_def]
          exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB.le measureReal_nonneg) hpart₁
      _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left hlt_real hB
      _ = ε / 2 := by field_simp [hB.ne']
  have hpart₂_real : P_X.real A₂ < ε / 2 := by
    have hsub₂ : A₂ ⊆ {y | B < p y} := Set.inter_subset_right
    have hle₂ : P_X.real A₂ ≤ P_X.real {y | B < p y} := measureReal_mono hsub₂
    have htail_eq : P_X.real {y | B < p y} = ∫ x in {y | B < p y}, p x ∂μ := by
      rw [Measure.real_def, hP_eq, withDensity_apply _ (measurableSet_lt measurable_const hp_meas)]
      have hint_set : IntegrableOn p {y | B < p y} μ := hint_p.integrableOn
      rw [← ofReal_integral_eq_lintegral_ofReal hint_set (ae_of_all _ fun x ↦ hp_nn x),
        ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_lt measurable_const hp_meas)
          fun x _ ↦ hp_nn x)]
    calc P_X.real A₂ ≤ P_X.real {y | B < p y} := hle₂
      _ = ∫ x in {y | B < p y}, p x ∂μ := htail_eq
      _ < ε / 2 := by simpa [B] using hM_tail
  calc P_X.real A ≤ P_X.real (A₁ ∪ A₂) := measureReal_mono hsub
    _ ≤ P_X.real A₁ + P_X.real A₂ := measureReal_union_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hpart₁_real hpart₂_real
    _ = ε := add_halves ε

lemma tendsto_sqrt_log_div_sigma_pow {d : ℕ} {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ (2 * d) / Real.log n) atTop atTop)
    (C : ℝ) :
    Tendsto (fun n : ℕ ↦ √(C * Real.log ((n : ℝ) + 1) / (n : ℝ)) / (σ n) ^ d) atTop (𝓝 0) := by
  by_cases hC_nn : 0 ≤ C
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := max 1 (|C| / ε ^ 2 + 1)
    have hM : 0 < M := by positivity
    obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp hbw (2 * M)
    refine ⟨max N₁ 2, fun n hn ↦ ?_⟩
    have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn₂ : 2 ≤ n := (le_max_right _ _).trans hn
    have hn_real_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hlog_succ_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
      have hsq : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
      calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hbw_n : 2 * M ≤ (n : ℝ) * (σ n) ^ (2 * d) / Real.log n := hN₁ n hn₁
    have hprod_ge : M * Real.log ((n : ℝ) + 1) ≤ (n : ℝ) * (σ n) ^ (2 * d) := by
      have h1 : 2 * M * Real.log (n : ℝ) ≤ (n : ℝ) * (σ n) ^ (2 * d) :=
        (le_div_iff₀ hlog_n_pos).mp hbw_n
      nlinarith [mul_le_mul_of_nonneg_left hlog_succ_le hM.le]
    have hden_pos : 0 < (n : ℝ) * (σ n) ^ (2 * d) := mul_pos hn_pos (pow_pos (hσ_pos n) _)
    have hdiv_sq : C * Real.log ((n : ℝ) + 1) / ((n : ℝ) * (σ n) ^ (2 * d)) ≤ |C| / M := by
      have hC_le : C ≤ |C| := le_abs_self C
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      calc C * Real.log ((n : ℝ) + 1) / ((n : ℝ) * (σ n) ^ (2 * d))
          ≤ |C| * Real.log ((n : ℝ) + 1) / ((n : ℝ) * (σ n) ^ (2 * d)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hlog_nn) hden_pos.le
        _ ≤ |C| * Real.log ((n : ℝ) + 1) / (M * Real.log ((n : ℝ) + 1)) := by
            refine div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) hlog_nn) ?_ hprod_ge
            have hlog1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
            exact mul_pos hM hlog1
        _ = |C| / M := by
            have hlog1 : Real.log ((n : ℝ) + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
            field_simp [hM.ne', hlog1]
    have hCM_lt : |C| / M < ε ^ 2 := by
      have h1 : |C| / ε ^ 2 < M := by
        have : |C| / ε ^ 2 < |C| / ε ^ 2 + 1 := by linarith
        exact this.trans_le (le_max_right _ _)
      exact (div_lt_iff₀ hM).mpr (by
        have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h1
        linarith)
    have hval_nn : 0 ≤ √(C * Real.log ((n : ℝ) + 1) / (n : ℝ)) / (σ n) ^ d :=
      div_nonneg (Real.sqrt_nonneg _) (pow_pos (hσ_pos n) _).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn]
    have hnum_nn : 0 ≤ C * Real.log ((n : ℝ) + 1) / (n : ℝ) :=
      div_nonneg (mul_nonneg hC_nn (Real.log_nonneg (by linarith))) hn_pos.le
    have hsqrt_eq : √(C * Real.log ((n : ℝ) + 1) / (n : ℝ)) / (σ n) ^ d =
        √(C * Real.log ((n : ℝ) + 1) / ((n : ℝ) * (σ n) ^ (2 * d))) := by
      rw [← Real.sqrt_sq (pow_pos (hσ_pos n) d).le, ← Real.sqrt_div hnum_nn]
      congr 1
      rw [div_div, ← pow_mul, mul_comm d 2]
    rw [hsqrt_eq]
    calc √(C * Real.log ((n : ℝ) + 1) / ((n : ℝ) * (σ n) ^ (2 * d)))
        ≤ √(|C| / M) := Real.sqrt_le_sqrt hdiv_sq
      _ < √(ε ^ 2) := Real.sqrt_lt_sqrt (div_nonneg (abs_nonneg C) hM.le) hCM_lt
      _ = ε := Real.sqrt_sq hε.le
  · have hC_le : C ≤ 0 := le_of_not_ge hC_nn
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hnonpos : C * Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC_le hlog_nn)
        (Nat.cast_nonneg n)
    simp [Real.sqrt_eq_zero_of_nonpos hnonpos]

lemma summable_exp_neg_mul_sigma_pow {d : ℕ} {σ : ℕ → ℝ}
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ (2 * d) / Real.log n) atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) * (σ n) ^ (2 * d))) := by
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hbw (2 / c)
  have hle : ∀ n ≥ max N 2,
      Real.exp (-c * (n : ℝ) * (σ n) ^ (2 * d)) ≤ ((n : ℝ) ^ 2)⁻¹ := by
    intro n hn
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
    have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hprod : (2 / c) * Real.log (n : ℝ) ≤ (n : ℝ) * (σ n) ^ (2 * d) :=
      (le_div_iff₀ hlog_pos).mp (hN n hnN)
    have hexp : -(c * (n : ℝ) * (σ n) ^ (2 * d)) ≤ -(2 * Real.log (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hprod hc.le
      have hc2 : c * ((2 / c) * Real.log (n : ℝ)) = 2 * Real.log (n : ℝ) := by
        field_simp [hc.ne']
      linarith
    calc Real.exp (-c * (n : ℝ) * (σ n) ^ (2 * d))
        = Real.exp (-(c * (n : ℝ) * (σ n) ^ (2 * d))) := by ring_nf
      _ ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr hexp
      _ = ((n : ℝ) ^ 2)⁻¹ := by
          rw [Real.exp_neg, show 2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) by
            rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hn_pos 2)]
  have hsum_inv : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  exact (summable_nat_add_iff (max N 2)).mp
    ((hsum_inv.comp_injective (add_left_injective (max N 2))).of_nonneg_of_le
      (fun k ↦ (Real.exp_pos _).le) (fun k ↦ hle (k + max N 2) (Nat.le_add_left _ _)))

end InfinitePiAndAbsoluteContinuity

section DenominatorAndBias

/-- Uniform denominator lower bound (`c_den * n * σ_n^d ≤ kernelRegDenom`) on the support of
`P_X` almost surely under `IsAhlforsRegularDist` and `IsPaperKernel`. -/
theorem eventually_denom_ge_of_ahlfors {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsPaperKernel d K)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hP : IsAhlforsRegularDist d P) {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hσ_tend : Tendsto σ atTop (𝓝 0))
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ (2 * d) / Real.log n) atTop atTop) :
    ∃ c_den > 0, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ (P.map Prod.fst).support,
        c_den * (n : ℝ) * (σ n) ^ d ≤
          kernelRegDenom K (σ n) (fun i : Fin n ↦ (ω i).1) x := by
  obtain ⟨L, Kstar, hrng, hK_eq, hL_anti, _, ustar, hustar_pos, hL_ustar⟩ := hK
  obtain ⟨⟨_, p, m, M, B, c₀, hc₀_pos, _, _, hp_nn, hp_meas, hPX_eq, hp_lb, _⟩,
    c₁, r₀, hc₁_pos, hr₀_pos, hahl⟩ := hP
  let P_X : Measure (EuclideanSpace ℝ (Fin d)) := P.map Prod.fst
  have hP_X_prob : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  let c_low : ℝ := c₀ * c₁ * (ustar / 2) ^ d
  have hc_low : 0 < c_low := by positivity
  let c_den : ℝ := L ustar * (c_low / 2)
  have hc_den : 0 < c_den := by positivity
  refine ⟨c_den, hc_den, ?_⟩
  let μ : Measure (ℕ → EuclideanSpace ℝ (Fin d) × ℝ) := Measure.infinitePi fun _ : ℕ ↦ P
  let D : ℕ → (ℕ → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := fun n ω ↦
    empiricalSupDiscrepancy P_X (indicatorClass (ratClosedBalls d))
      (fun i : Fin n ↦ (ω i).1)
  have hrad_tend : Tendsto (fun n : ℕ ↦
      2 * √(2 * ((d + 2 : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) / (σ n) ^ d)
      atTop (𝓝 0) := by
    have hC : Tendsto (fun n : ℕ ↦
        √((8 * (d + 2 : ℝ) + 8) * Real.log ((n : ℝ) + 1) / (n : ℝ)) / (σ n) ^ d)
        atTop (𝓝 0) :=
      tendsto_sqrt_log_div_sigma_pow hσ_pos hbw _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
      (Eventually.of_forall fun n ↦ div_nonneg
        (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (pow_pos (hσ_pos n) _).le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog2_le : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    refine div_le_div_of_nonneg_right ?_ (pow_pos (hσ_pos n) _).le
    rw [show (2 : ℝ) * √(2 * ((d + 2 : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) =
        √(4 * (2 * ((d + 2 : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ))) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)], mul_div_assoc']
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
    nlinarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hrad_tend (c_low / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hσ_tend (r₀ / (ustar / 2)) (by positivity)
  let N₀ : ℕ := max 1 (max N₁ N₂)
  have htail : ∀ k : ℕ, μ {ω | (c_low / 2) * (σ (k + N₀)) ^ d ≤ D (k + N₀) ω} ≤
      ENNReal.ofReal
        (Real.exp (-2 * ((c_low / 4) ^ 2) * (k + N₀ : ℕ) * (σ (k + N₀)) ^ (2 * d))) := by
    intro k
    let n : ℕ := k + N₀
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans (Nat.le_add_left N₀ k)
    have hnN₁ : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_right 1 _)).trans
      (Nat.le_add_left N₀ k)
    have hrad_lt : 2 * √(2 * (((d + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) ≤
        (c_low / 4) * (σ n) ^ d := by
      have h0 := hN₁ n hnN₁
      have hnn : 0 ≤ 2 * √(2 * ((d + 2 : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) /
          (σ n) ^ d :=
        div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (pow_pos (hσ_pos n) _).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
      push_cast
      exact (div_lt_iff₀ (pow_pos (hσ_pos n) d)).mp h0 |>.le
    let proj : (ℕ → EuclideanSpace ℝ (Fin d) × ℝ) → (Fin n → EuclideanSpace ℝ (Fin d)) :=
      fun ω i ↦ (ω i).1
    have hproj : Measurable proj :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply (i : ℕ))
    let Ev : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
      {x | 2 * √(2 * (((d + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) +
          (c_low / 4) * (σ n) ^ d ≤
        empiricalSupDiscrepancy P_X (indicatorClass (ratClosedBalls d)) x}
    have hEv_meas : MeasurableSet Ev := measurableSet_le measurable_const
      (measurable_empiricalSupDiscrepancy P_X (ratClosedBalls_countable d).indicatorClass
        fun _ hf ↦ measurable_of_mem_indicatorClass
          (fun _ hB ↦ measurableSet_of_mem_ratClosedBalls hB) hf)
    have hsub : {ω | (c_low / 2) * (σ n) ^ d ≤ D n ω} ⊆ proj ⁻¹' Ev := fun ω hω ↦ by
      change (c_low / 2) * (σ n) ^ d ≤
        empiricalSupDiscrepancy P_X (indicatorClass (ratClosedBalls d)) (proj ω) at hω
      change 2 * √(2 * (((d + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) +
          (c_low / 4) * (σ n) ^ d ≤
        empiricalSupDiscrepancy P_X (indicatorClass (ratClosedBalls d)) (proj ω)
      linarith
    have hmap_apply : μ (proj ⁻¹' Ev) = (Measure.pi fun _ : Fin n ↦ P_X) Ev := by
      rw [← Measure.map_apply hproj hEv_meas]
      exact congrFun (congrArg DFunLike.coe
        (map_infinitePi_prefix_map P measurable_fst n)) Ev
    have hvc :=
      (hasVCDimLe_ratClosedBalls d).measureReal_empiricalSupDiscrepancy_indicatorClass_fin_ge_le
        P_X hn1 (ratClosedBalls_countable d) (fun _ hB ↦ measurableSet_of_mem_ratClosedBalls hB)
        (t := (c_low / 4) * (σ n) ^ d) (mul_nonneg (by positivity) (pow_pos (hσ_pos n) _).le)
    have hprob_le : (Measure.pi fun _ : Fin n ↦ P_X) Ev ≤
        ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * ((c_low / 4) * (σ n) ^ d) ^ 2)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ Ev)]
      exact ENNReal.ofReal_le_ofReal hvc
    have hexp_eq : -2 * (n : ℝ) * ((c_low / 4) * (σ n) ^ d) ^ 2 =
        -2 * (c_low / 4) ^ 2 * (n : ℝ) * (σ n) ^ (2 * d) := by
      rw [mul_pow, ← pow_mul, mul_comm d 2]
      ring
    rw [hexp_eq] at hprob_le
    exact (measure_mono hsub).trans (hmap_apply.trans_le hprob_le)
  have hsum_ne_top : (∑' k : ℕ, μ {ω | (c_low / 2) * (σ (k + N₀)) ^ d ≤ D (k + N₀) ω}) ≠ ⊤ := by
    have hsum_exp := summable_exp_neg_mul_sigma_pow hbw (c := 2 * (c_low / 4) ^ 2) (by positivity)
    have hsum_shift : Summable (fun k : ℕ ↦
        Real.exp (-2 * (c_low / 4) ^ 2 * (k + N₀ : ℕ) * (σ (k + N₀)) ^ (2 * d))) := by
      have hsub := hsum_exp.comp_injective (add_left_injective N₀)
      refine hsub.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1
      push_cast
      ring
    have hsum_enn : (∑' k : ℕ, ENNReal.ofReal
        (Real.exp (-2 * (c_low / 4) ^ 2 * (k + N₀ : ℕ) * (σ (k + N₀)) ^ (2 * d)))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hsum_shift]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hsum_enn (tsum_le_tsum htail)
  filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
  rw [eventually_atTop] at hω ⊢
  obtain ⟨K₀, hK₀⟩ := hω
  refine ⟨K₀ + N₀, fun n hn x hx ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (Nat.le_add_left N₀ K₀) hn
  have hnN₂ : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_right 1 _)).trans hnN₀
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hnN₀
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hσn : 0 < σ n := hσ_pos n
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hσ_r₀ : (ustar / 2) * σ n ≤ r₀ := by
    have h0 := hN₂ n hnN₂
    rw [Real.dist_eq, sub_zero, abs_of_pos hσn] at h0
    calc (ustar / 2) * σ n ≤ (ustar / 2) * (r₀ / (ustar / 2)) :=
          mul_le_mul_of_nonneg_left h0.le (by positivity)
      _ = r₀ := by field_simp [hustar_pos.ne']
  have hD_lt : D n ω < (c_low / 2) * (σ n) ^ d := by
    have hsub_eq : (n - N₀) + N₀ = n := Nat.sub_add_cancel hnN₀
    have hk := hK₀ (n - N₀) (by omega)
    rw [hsub_eq] at hk
    exact not_le.mp hk
  obtain ⟨B_rat, hB_rat, hB_sub, hB_sup⟩ :=
    exists_ratClosedBall_subset_ball x (mul_pos hustar_pos hσn)
      (mul_pos (half_pos hustar_pos) hσn)
  have hball_eq : ustar * σ n - (ustar / 2) * σ n = (ustar / 2) * σ n := by ring
  rw [hball_eq] at hB_sub
  have hPX_ball_ge : c_low * (σ n) ^ d ≤
      P_X.real (Metric.closedBall x ((ustar / 2) * σ n)) := by
    have hvol_ge := hahl x hx ((ustar / 2) * σ n) ⟨mul_pos (half_pos hustar_pos) hσn, hσ_r₀⟩
    have hS_meas : MeasurableSet (P_X.support ∩ Metric.closedBall x ((ustar / 2) * σ n)) :=
      Measure.isClosed_support.measurableSet.inter Metric.isClosed_closedBall.measurableSet
    have hPX_enn : ENNReal.ofReal c₀ *
        volume (P_X.support ∩ Metric.closedBall x ((ustar / 2) * σ n)) ≤
        P_X (Metric.closedBall x ((ustar / 2) * σ n)) := by
      calc ENNReal.ofReal c₀ * volume (P_X.support ∩ Metric.closedBall x ((ustar / 2) * σ n))
          = ∫⁻ _ in P_X.support ∩ Metric.closedBall x ((ustar / 2) * σ n),
              ENNReal.ofReal c₀ ∂volume := by rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ y in P_X.support ∩ Metric.closedBall x ((ustar / 2) * σ n),
              ENNReal.ofReal (p y) ∂volume :=
            setLIntegral_mono' hS_meas fun y hy ↦ ENNReal.ofReal_le_ofReal (hp_lb y hy.1)
        _ = P_X (P_X.support ∩ Metric.closedBall x ((ustar / 2) * σ n)) := by
            rw [← withDensity_apply _ hS_meas]
            exact congrFun (congrArg DFunLike.coe hPX_eq.symm) _
        _ ≤ P_X (Metric.closedBall x ((ustar / 2) * σ n)) :=
            measure_mono Set.inter_subset_right
    have hreal_ge : c₀ * volume.real (P_X.support ∩ Metric.closedBall x ((ustar / 2) * σ n)) ≤
        P_X.real (Metric.closedBall x ((ustar / 2) * σ n)) := by
      rw [Measure.real_def, Measure.real_def, ← ENNReal.toReal_ofReal hc₀_pos.le,
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (measure_ne_top P_X _) hPX_enn
    calc c_low * (σ n) ^ d = c₀ * (c₁ * ((ustar / 2) * σ n) ^ d) := by
          rw [mul_pow]; dsimp [c_low]; ring
      _ ≤ c₀ * volume.real (P_X.support ∩ Metric.closedBall x ((ustar / 2) * σ n)) :=
          mul_le_mul_of_nonneg_left hvol_ge hc₀_pos.le
      _ ≤ P_X.real (Metric.closedBall x ((ustar / 2) * σ n)) := hreal_ge
  have hPX_B_ge : c_low * (σ n) ^ d ≤ P_X.real B_rat :=
    hPX_ball_ge.trans (measureReal_mono hB_sub)
  have hint_B : ∫ z, B_rat.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) z ∂P_X = P_X.real B_rat :=
    integral_indicator_one (measurableSet_of_mem_ratClosedBalls hB_rat)
  have hbdd_D : BddAbove ((fun f ↦
      |empiricalExpectation (fun i : Fin n ↦ (ω i).1) f - ∫ z, f z ∂P_X|) ''
        indicatorClass (ratClosedBalls d)) :=
    bddAbove_empiricalSupDiscrepancy_of_osc P_X
      (fun _ hf ↦ (integrable_const (1 : ℝ)).mono'
        (measurable_of_mem_indicatorClass (fun _ hB ↦ measurableSet_of_mem_ratClosedBalls hB)
          hf).aestronglyMeasurable
        (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf z)))
      (fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b) _
  have hdisc := abs_sub_le_empiricalSupDiscrepancy hbdd_D (indicator_mem_indicatorClass hB_rat)
  rw [hint_B] at hdisc
  have hemp_ge : (c_low / 2) * (σ n) ^ d ≤
      empiricalExpectation (fun i : Fin n ↦ (ω i).1)
        (B_rat.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) := by
    have hdiff := (abs_sub_le_iff.mp hdisc).2
    change P_X.real B_rat - empiricalExpectation (fun i : Fin n ↦ (ω i).1)
      (B_rat.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) ≤ D n ω at hdiff
    linarith
  have hsum_ind_ge : (c_low / 2) * (n : ℝ) * (σ n) ^ d ≤
      ∑ i : Fin n, B_rat.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (ω i).1 := by
    rw [empiricalExpectation_def, Fintype.card_fin] at hemp_ge
    have h1 := mul_le_mul_of_nonneg_left hemp_ge hn_pos.le
    rw [← mul_assoc (n : ℝ) (n : ℝ)⁻¹ _, mul_inv_cancel₀ hn_pos.ne', one_mul] at h1
    linarith
  have hdenom_ge : L ustar * ∑ i : Fin n,
        B_rat.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (ω i).1 ≤
      kernelRegDenom K (σ n) (fun i : Fin n ↦ (ω i).1) x := by
    rw [kernelRegDenom_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : (ω i).1 ∈ B_rat
    · rw [Set.indicator_of_mem hi, Pi.one_apply, mul_one, hK_eq]
      have hball_mem : (ω i).1 ∈ Metric.ball x (ustar * σ n) := hB_sup hi
      have hdist_lt : ‖(σ n)⁻¹ • (x - (ω i).1)‖ ≤ ustar := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσn.le), ← dist_eq_norm]
        have hdist : dist x (ω i).1 < ustar * σ n := by
          rw [dist_comm]
          exact Metric.mem_ball.mp hball_mem
        rw [inv_mul_eq_div, div_le_iff₀ hσn]
        exact hdist.le
      exact hL_anti (norm_nonneg _) hustar_pos.le hdist_lt
    · rw [Set.indicator_of_notMem hi, mul_zero]
      exact (hrng ((σ n)⁻¹ • (x - (ω i).1))).1
  exact (mul_le_mul_of_nonneg_left hsum_ind_ge hL_ustar.le).trans hdenom_ge |>.trans_eq' (by ring)

lemma abs_nw_m_sub_m_le {d n : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ → ℝ}
    (hK_nn : ∀ z, 0 ≤ K z) (hK_eq : ∀ z, K z = L ‖z‖) (hL_anti : AntitoneOn L (Set.Ici 0))
    (hL_nn : ∀ u ≥ 0, 0 ≤ L u)
    {σ : ℝ} (hσ : 0 < σ) {S : Set (EuclideanSpace ℝ (Fin d))}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX_mem : ∀ i, X i ∈ S)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hm_bdd : ∀ y ∈ S, |m y| ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx_mem : x ∈ S)
    {c_den : ℝ} (hc_den : 0 < c_den)
    (hden : c_den * (n : ℝ) * σ ^ d ≤ kernelRegDenom K σ X x)
    (hn : 1 ≤ n) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hosc : ∀ y ∈ S, dist x y < δ → |m y - m x| ≤ η) :
    |kernelRegEstimator K σ X (fun i ↦ m (X i)) x - m x| ≤
      η + 2 * M * ((n : ℝ) * L (δ / σ) / (c_den * (n : ℝ) * σ ^ d)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hden_pos : 0 < kernelRegDenom K σ X x :=
    (mul_pos (mul_pos hc_den hn_pos) (pow_pos hσ d)).trans_le hden
  rw [kernelRegEstimator_eq_nadarayaWatsonEstimator hK_eq hσ]
  have hden_nw : nadarayaWatsonDenom L σ X x ≠ 0 := by
    rw [← kernelRegDenom_eq_nadarayaWatsonDenom hK_eq hσ]
    exact hden_pos.ne'
  rw [nadarayaWatsonEstimator_apply, linearSmoother_apply]
  have hw_nn : ∀ i, 0 ≤ nadarayaWatsonWeight L σ X x i := fun i ↦ by
    rw [nadarayaWatsonWeight_of_ne_zero hden_nw]
    have hKi : 0 ≤ L (dist x (X i) / σ) := by
      have : L (dist x (X i) / σ) = K (σ⁻¹ • (x - X i)) := by
        rw [hK_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), ← dist_eq_norm,
          div_eq_inv_mul]
      rw [this]
      exact hK_nn _
    have hden_eq : nadarayaWatsonDenom L σ X x = kernelRegDenom K σ X x :=
      (kernelRegDenom_eq_nadarayaWatsonDenom hK_eq hσ X x).symm
    exact div_nonneg hKi (hden_eq ▸ hden_pos.le)
  have hw_sum : ∑ i, nadarayaWatsonWeight L σ X x i = 1 :=
    sum_nadarayaWatsonWeight_eq_one hden_nw
  have hdiff_eq : ∑ i, nadarayaWatsonWeight L σ X x i * m (X i) - m x =
      ∑ i, nadarayaWatsonWeight L σ X x i * (m (X i) - m x) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  rw [hdiff_eq]
  have hL_den_nn : 0 ≤ L (δ / σ) / (c_den * (n : ℝ) * σ ^ d) :=
    div_nonneg (hL_nn _ (div_nonneg hδ.le hσ.le))
      (mul_pos (mul_pos hc_den hn_pos) (pow_pos hσ d)).le
  have hterm : ∀ i : Fin n,
      |nadarayaWatsonWeight L σ X x i * (m (X i) - m x)| ≤
        nadarayaWatsonWeight L σ X x i * η +
          2 * M * (L (δ / σ) / (c_den * (n : ℝ) * σ ^ d)) := fun i ↦ by
    rw [abs_mul, abs_of_nonneg (hw_nn i)]
    by_cases hfar : δ ≤ dist x (X i)
    · have hdiff_le : |m (X i) - m x| ≤ 2 * M := by
        calc |m (X i) - m x| ≤ |m (X i)| + |m x| := abs_sub _ _
          _ ≤ M + M := add_le_add (hm_bdd _ (hX_mem i)) (hm_bdd _ hx_mem)
          _ = 2 * M := by ring
      have hw_le : nadarayaWatsonWeight L σ X x i ≤ L (δ / σ) / (c_den * (n : ℝ) * σ ^ d) := by
        rw [nadarayaWatsonWeight_of_ne_zero hden_nw,
          ← kernelRegDenom_eq_nadarayaWatsonDenom hK_eq hσ]
        have hL_le : L (dist x (X i) / σ) ≤ L (δ / σ) :=
          hL_anti (div_nonneg hδ.le hσ.le) (div_nonneg dist_nonneg hσ.le)
            (div_le_div_of_nonneg_right hfar hσ.le)
        calc L (dist x (X i) / σ) / kernelRegDenom K σ X x
            ≤ L (δ / σ) / kernelRegDenom K σ X x := div_le_div_of_nonneg_right hL_le hden_pos.le
          _ ≤ L (δ / σ) / (c_den * (n : ℝ) * σ ^ d) :=
              div_le_div_of_nonneg_left (hL_nn _ (div_nonneg hδ.le hσ.le))
                (mul_pos (mul_pos hc_den hn_pos) (pow_pos hσ d)) hden
      have hterm1 : nadarayaWatsonWeight L σ X x i * |m (X i) - m x| ≤
          2 * M * (L (δ / σ) / (c_den * (n : ℝ) * σ ^ d)) := by
        calc nadarayaWatsonWeight L σ X x i * |m (X i) - m x|
            ≤ nadarayaWatsonWeight L σ X x i * (2 * M) :=
              mul_le_mul_of_nonneg_left hdiff_le (hw_nn i)
          _ = 2 * M * nadarayaWatsonWeight L σ X x i := by ring
          _ ≤ 2 * M * (L (δ / σ) / (c_den * (n : ℝ) * σ ^ d)) := by
              have hM_nn : 0 ≤ M := (abs_nonneg (m x)).trans (hm_bdd x hx_mem)
              exact mul_le_mul_of_nonneg_left hw_le (by positivity)
      linarith [mul_nonneg (hw_nn i) hη]
    · have hnear : |m (X i) - m x| ≤ η := hosc (X i) (hX_mem i) (not_le.mp hfar)
      have hM_nn : 0 ≤ M := (abs_nonneg (m x)).trans (hm_bdd x hx_mem)
      calc nadarayaWatsonWeight L σ X x i * |m (X i) - m x|
          ≤ nadarayaWatsonWeight L σ X x i * η := mul_le_mul_of_nonneg_left hnear (hw_nn i)
        _ ≤ nadarayaWatsonWeight L σ X x i * η +
              2 * M * (L (δ / σ) / (c_den * (n : ℝ) * σ ^ d)) := by
            linarith [mul_nonneg (by positivity : 0 ≤ 2 * M) hL_den_nn]
  calc |∑ i : Fin n, nadarayaWatsonWeight L σ X x i * (m (X i) - m x)|
      ≤ ∑ i : Fin n, |nadarayaWatsonWeight L σ X x i * (m (X i) - m x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (nadarayaWatsonWeight L σ X x i * η +
          2 * M * (L (δ / σ) / (c_den * (n : ℝ) * σ ^ d))) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin n, nadarayaWatsonWeight L σ X x i) * η +
          (n : ℝ) * (2 * M * (L (δ / σ) / (c_den * (n : ℝ) * σ ^ d))) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ = η + 2 * M * ((n : ℝ) * L (δ / σ) / (c_den * (n : ℝ) * σ ^ d)) := by
        rw [hw_sum, one_mul]; ring

/-- Almost sure uniform convergence of the Nadaraya–Watson regression bias on `supp(P_X)` under
`IsRepairedKernel d K` (`u^d L(u) → 0`) and `IsAhlforsRegularDist d P`. -/
theorem bias_sup_tendsto_zero {d : ℕ} (hd : 1 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsRepairedKernel d K)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hP : IsAhlforsRegularDist d P) {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hσ_tend : Tendsto σ atTop (𝓝 0))
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ (2 * d) / Real.log n) atTop atTop) :
    ∃ (m : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable m ∧ ContinuousOn m (P.map Prod.fst).support ∧
      (P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P] fun z ↦ m z.1) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P),
        ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ (P.map Prod.fst).support,
          |kernelRegEstimator K (σ n) (fun i : Fin n ↦ (ω i).1)
            (fun i : Fin n ↦ m (ω i).1) x - m x| ≤ ε) := by
  obtain ⟨c_den, hc_den, hden_ae⟩ := eventually_denom_ge_of_ahlfors
    (IsRepairedKernel.toIsPaperKernel hd hK) hP hσ_pos hσ_tend hbw
  obtain ⟨L, Kstar, hrng, hK_eq, hL_anti, hL_tend, _⟩ := hK
  obtain ⟨⟨hcomp, p, m, M, B, c₀, _, hM_nn, _, _, _, _, _, hm_meas, hm_cont, hm_bdd, hm_ce, _⟩,
    _⟩ := hP
  refine ⟨m, hm_meas, hm_cont, hm_ce, ?_⟩
  have hL_nn : ∀ u ≥ 0, 0 ≤ L u := fun u hu ↦ by
    let z : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j : Fin d ↦ if j.val = 0 then u else 0)
    have hz : ‖z‖ = u := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin d, ‖z j‖ ^ 2 = u ^ 2 := by
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · simp [z, Real.norm_eq_abs]
        · intro j _ hj
          have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [z, hj0]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsum, Real.sqrt_sq hu]
    have hk_mem := hrng z
    rw [hK_eq, hz] at hk_mem
    exact hk_mem.1
  have huc := hcomp.uniformContinuousOn_of_continuous hm_cont
  filter_upwards [hden_ae, ae_all_mem_support P] with ω hden_ev hsupp_all ε hε
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  have hdiv_tend : Tendsto (fun n : ℕ ↦ δ / σ n) atTop atTop := by
    have hinv : Tendsto (fun n : ℕ ↦ (σ n)⁻¹) atTop atTop :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hσ_tend
        (Eventually.of_forall hσ_pos)).inv_tendsto_nhdsGT_zero
    simpa [div_eq_mul_inv, mul_comm] using hinv.atTop_mul_const hδ_pos
  have htail_tend : Tendsto (fun n : ℕ ↦
      (2 * M / (c_den * δ ^ d)) * ((δ / σ n) ^ d * L (δ / σ n))) atTop (𝓝 0) := by
    simpa using (hL_tend.comp hdiv_tend).const_mul (2 * M / (c_den * δ ^ d))
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      2 * M * ((n : ℝ) * L (δ / σ n) / (c_den * (n : ℝ) * (σ n) ^ d)) ≤ ε / 2 := by
    have hlt := htail_tend.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [hlt, eventually_ge_atTop 1] with n hn_lt hn1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hσ_ne : (σ n) ^ d ≠ 0 := (pow_pos (hσ_pos n) d).ne'
    have hδ_ne : δ ^ d ≠ 0 := (pow_pos hδ_pos d).ne'
    have heq : 2 * M * ((n : ℝ) * L (δ / σ n) / (c_den * (n : ℝ) * (σ n) ^ d)) =
        (2 * M / (c_den * δ ^ d)) * ((δ / σ n) ^ d * L (δ / σ n)) := by
      rw [div_pow]
      field_simp [hn_ne, hσ_ne, hδ_ne, hc_den.ne']
    rw [heq]
    exact hn_lt.le
  filter_upwards [hden_ev, htail_ev, eventually_ge_atTop 1] with n hden_n htail_n hn1 x hx
  have hbias := abs_nw_m_sub_m_le (fun z ↦ (hrng z).1) hK_eq hL_anti hL_nn (hσ_pos n)
    (fun i ↦ hsupp_all i) hm_bdd hx hc_den (hden_n x hx) hn1 hδ_pos (half_pos hε).le
    fun y hy hdist ↦ by
      have := hδ_uc x hx y hy hdist
      rw [Real.dist_eq, abs_sub_comm] at this
      exact this.le
  linarith

end DenominatorAndBias

end Papers.arxiv_2406_04068
