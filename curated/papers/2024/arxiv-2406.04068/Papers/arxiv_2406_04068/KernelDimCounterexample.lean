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

public import Papers.arxiv_2406_04068.KernelRegressionDenom
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.StrongLaw

/-!
# Dimension-Exponent Counterexample for `theoremdevroye` (Erratum 1, Appendix C)

This module constructs a compiling counterexample showing that the paraphrased version of Devroye
(1978) Theorem 2 (`theoremdevroye`) in Appendix C (`sec:calsharpproofs`, lines 514–539) of
Chidambaram and Ge (2024) (`arXiv:2406.04068v1`) fails in dimension `d = 2` under Assumption
`kernelassumpt` (`IsPaperKernel 2 K`, requiring only `u * L(u) → 0` instead of `u^2 * L(u) → 0`),
even under compact ball support, uniform density bounded away from `0`, zero noise, Ahlfors
regularity (`IsAhlforsRegularDist 2 P`), and bounded continuous regression function `m(x) = ‖x‖`:

1. `dimCeL`, `dimCeK`, `dimCeSigma`, `dimCeBall`, `dimCePX`, `dimCeP`: explicit `d = 2` radial
   power-law kernel `L(u) = (1 + max u 0)^(-3/2)`, bandwidth `σ_n = (n + 1)^(-1/5)`, uniform
   distribution on `closedBall 0 2`, and noiseless target `Y = ‖X‖`.
2. `isProbabilityMeasure_dimCePX`, `isProbabilityMeasure_dimCeP`, `dimCeP_map_fst`,
   `support_dimCePX`: probability-measure, marginal, and support identities.
3. `isPaperKernel_dimCeK`, `not_isRepairedKernel_dimCeK`, `isPaperDist_dimCeP`,
   `isAhlforsRegularDist_dimCeP`, `dimCeSigma_pos`, `tendsto_dimCeSigma_zero`,
   `tendsto_dimCeSigma_bw`: verification of all stated hypotheses of `theoremdevroye` (and
   violation of the repaired `u^2 * L(u) → 0` condition), proved under standard Lean axioms.
4. `dimCe_essSup_eventually_ge`, `dimCe_not_tendsto_zero`, `dimCe_fails_convergence`: almost sure
   persistence of an `L^∞(P_X)` error floor `≥ 1 / 1280` around the origin via the strong law of
   large numbers on the annulus `1 ≤ ‖X‖ ≤ 2` and dyadic shell VC discrepancy bounds on
   `closedBall 0 (1 / 8)`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_04068

section DimCounterexampleDefs

/-- Radial kernel profile $L(u) = (1 + \max(u, 0))^{-3/2}$ satisfying $u L(u) \to 0$ but failing
$u^2 L(u) \to 0$. -/
noncomputable def dimCeL (u : ℝ) : ℝ :=
  (1 + max u 0) ^ (-(3 / 2 : ℝ))

lemma dimCeL_def (u : ℝ) : dimCeL u = (1 + max u 0) ^ (-(3 / 2 : ℝ)) :=
  rfl

private lemma dimCeL_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    dimCeL u = (1 + u) ^ (-(3 / 2 : ℝ)) := by
  rw [dimCeL_def, max_eq_left hu]

private lemma dimCeL_pos (u : ℝ) : 0 < dimCeL u := by
  rw [dimCeL_def]
  exact Real.rpow_pos_of_pos (by linarith [le_max_right u 0]) _

private lemma dimCeL_le_one (u : ℝ) : dimCeL u ≤ 1 := by
  rw [dimCeL_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [le_max_right u 0]) (by norm_num)

/-- Radial `d = 2` counterexample kernel $K(x) = (1 + \|x\|)^{-3/2}$. -/
noncomputable def dimCeK (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dimCeL ‖x‖

lemma dimCeK_def (x : EuclideanSpace ℝ (Fin 2)) : dimCeK x = dimCeL ‖x‖ :=
  rfl

private lemma dimCeK_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < dimCeK x :=
  dimCeL_pos ‖x‖

/-- Counterexample bandwidth sequence $\sigma_n = (n + 1)^{-1/5}$. -/
noncomputable def dimCeSigma (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ))

lemma dimCeSigma_def (n : ℕ) : dimCeSigma n = ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)) :=
  rfl

/-- Compact Euclidean ball $\overline{B}(0, 2) \subseteq \mathbb{R}^2$ supporting $P_X$. -/
noncomputable def dimCeBall : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 2

lemma dimCeBall_def : dimCeBall = Metric.closedBall 0 2 :=
  rfl

private lemma measurableSet_dimCeBall : MeasurableSet dimCeBall :=
  Metric.isClosed_closedBall.measurableSet

/-- Uniform probability measure on `dimCeBall` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def dimCePX : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.withDensity (fun x ↦ let _ := Classical.propDecidable
    ENNReal.ofReal (if x ∈ dimCeBall then (volume.real dimCeBall)⁻¹ else 0))

lemma dimCePX_def :
    dimCePX =
      volume.withDensity (fun x ↦ let _ := Classical.propDecidable
        ENNReal.ofReal (if x ∈ dimCeBall then (volume.real dimCeBall)⁻¹ else 0)) :=
  rfl

/-- Joint noiseless counterexample distribution $P = \mathrm{Law}(X, \|X\|)$ with
$X \sim \mathrm{Unif}(\overline{B}(0, 2))$. -/
noncomputable def dimCeP : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  dimCePX.map (fun x ↦ (x, ‖x‖))

lemma dimCeP_def : dimCeP = dimCePX.map (fun x ↦ (x, ‖x‖)) :=
  rfl

end DimCounterexampleDefs

section MeasureAndKernel

private lemma volume_closedBall_fin_two_eq (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r)]

private lemma volumeReal_closedBall_fin_two (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = r ^ 2 * Real.pi := by
  rw [Measure.real_def, volume_closedBall_fin_two_eq x hr,
    ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg r) Real.pi_pos.le)]

private lemma volume_dimCeBall : volume dimCeBall = ENNReal.ofReal (4 * Real.pi) := by
  rw [dimCeBall_def, volume_closedBall_fin_two_eq 0 (by norm_num)]
  norm_num

private lemma volumeReal_dimCeBall : volume.real dimCeBall = 4 * Real.pi := by
  rw [dimCeBall_def, volumeReal_closedBall_fin_two 0 (by norm_num)]
  norm_num

private lemma volumeReal_dimCeBall_pos : 0 < volume.real dimCeBall := by
  rw [volumeReal_dimCeBall]
  exact mul_pos (by norm_num) Real.pi_pos

private lemma dimCePX_apply_subset_dimCeBall {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ dimCeBall) :
    dimCePX S = ENNReal.ofReal (volume.real dimCeBall)⁻¹ * volume S := by
  rw [dimCePX_def, withDensity_apply _ hS_meas]
  have hcongr : ∀ x ∈ S, (let _ := Classical.propDecidable
      ENNReal.ofReal (if x ∈ dimCeBall then (volume.real dimCeBall)⁻¹ else 0)) =
      ENNReal.ofReal (volume.real dimCeBall)⁻¹ := by
    intro x hx
    have hxb : x ∈ dimCeBall := hS_sub hx
    dsimp only
    simp only [hxb, ↓reduceIte]
  rw [setLIntegral_congr_fun hS_meas hcongr, setLIntegral_const, mul_comm]

private lemma exists_closedBall_subset_dimCeBall_inter (x : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ dimCeBall) {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    ∃ y : EuclideanSpace ℝ (Fin 2),
      Metric.closedBall y (r / 2) ⊆ dimCeBall ∩ Metric.closedBall x r := by
  rw [dimCeBall_def, Metric.mem_closedBall, dist_zero_right] at hx
  by_cases hx1 : ‖x‖ ≤ 1
  · refine ⟨x, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    refine ⟨?_, ?_⟩
    · rw [dimCeBall_def, Metric.mem_closedBall, dist_zero_right]
      have htri : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
        simpa [add_comm] using norm_add_le (z - x) x
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm]
      linarith
  · have hx_pos : 0 < ‖x‖ := zero_lt_one.trans (lt_of_not_ge hx1)
    let t : ℝ := (r / 2) / ‖x‖
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hx_pos).mpr (by linarith)
    let y : EuclideanSpace ℝ (Fin 2) := (1 - t) • x
    refine ⟨y, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hy_norm : ‖y‖ = ‖x‖ - r / 2 := by
      rw [show y = (1 - t) • x from rfl, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
        sub_mul, one_mul, div_mul_cancel₀ _ hx_pos.ne']
    have hyx_norm : ‖y - x‖ = r / 2 := by
      have hyx_eq : y - x = -(t • x) := by
        dsimp [y]
        rw [sub_smul, one_smul, sub_sub_cancel_left]
      rw [hyx_eq, norm_neg, norm_smul, Real.norm_of_nonneg ht0]
      exact div_mul_cancel₀ _ hx_pos.ne'
    refine ⟨?_, ?_⟩
    · rw [dimCeBall_def, Metric.mem_closedBall, dist_zero_right]
      have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa using norm_add_le (z - y) y
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have htri : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by
        simpa [sub_eq_add_neg, add_assoc] using norm_add_le (z - y) (y - x)
      linarith

/-- `dimCePX` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isProbabilityMeasure_dimCePX : IsProbabilityMeasure dimCePX := by
  classical
  refine ⟨?_⟩
  rw [dimCePX_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hind : (fun x ↦ let _ := Classical.propDecidable
      ENNReal.ofReal (if x ∈ dimCeBall then (volume.real dimCeBall)⁻¹ else 0)) =
      dimCeBall.indicator (fun _ ↦ ENNReal.ofReal (volume.real dimCeBall)⁻¹) := by
    ext x
    dsimp only
    by_cases hx : x ∈ dimCeBall
    · simp only [hx, ↓reduceIte, Set.indicator_of_mem]
    · simp only [hx, ↓reduceIte, ENNReal.ofReal_zero, Set.indicator_of_notMem, not_false_eq_true]
  rw [hind, lintegral_indicator measurableSet_dimCeBall, setLIntegral_const,
    volume_dimCeBall, volumeReal_dimCeBall, ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)),
    inv_mul_cancel₀ (mul_pos (by norm_num) Real.pi_pos).ne', ENNReal.ofReal_one]

/-- The first marginal `dimCeP.map Prod.fst` equals `dimCePX`. -/
theorem dimCeP_map_fst : dimCeP.map Prod.fst = dimCePX := by
  have hpair : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, ‖x‖)) :=
    measurable_id.prodMk continuous_norm.measurable
  rw [dimCeP_def, Measure.map_map measurable_fst hpair]
  exact Measure.map_id

/-- `dimCeP` is a probability measure on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem isProbabilityMeasure_dimCeP : IsProbabilityMeasure dimCeP := by
  have hprobPX : IsProbabilityMeasure dimCePX := isProbabilityMeasure_dimCePX
  have hpair : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, ‖x‖)) :=
    measurable_id.prodMk continuous_norm.measurable
  rw [dimCeP_def]
  exact (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).mpr hprobPX

/-- The topological support of `dimCePX` is the closed ball `dimCeBall = closedBall 0 2`. -/
theorem support_dimCePX : dimCePX.support = dimCeBall := by
  refine Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed (μ := dimCePX) Metric.isClosed_closedBall ?_
    rw [mem_ae_iff, dimCePX_def, withDensity_apply _ measurableSet_dimCeBall.compl]
    have hzero : ∀ x ∈ dimCeBallᶜ, (let _ := Classical.propDecidable
        ENNReal.ofReal (if x ∈ dimCeBall then (volume.real dimCeBall)⁻¹ else 0)) = 0 := by
      intro x hx
      have hnot : x ∉ dimCeBall := hx
      dsimp only
      simp only [hnot, ↓reduceIte, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_dimCeBall.compl hzero, lintegral_zero]
  · intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU
    let r : ℝ := min (δ / 2) 2
    have hr0 : 0 < r := lt_min (half_pos hδ_pos) (by norm_num)
    obtain ⟨y, hy_sub⟩ := exists_closedBall_subset_dimCeBall_inter x hx hr0 (min_le_right _ _)
    have hy_U : Metric.closedBall y (r / 2) ⊆ U := by
      refine hy_sub.trans (Set.inter_subset_right.trans ?_)
      exact (Metric.closedBall_subset_ball
        ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))).trans hδ_sub
    have hval := dimCePX_apply_subset_dimCeBall Metric.isClosed_closedBall.measurableSet
      (hy_sub.trans Set.inter_subset_left)
    have hpos_c₀ : 0 < ENNReal.ofReal (volume.real dimCeBall)⁻¹ :=
      ENNReal.ofReal_pos.mpr (inv_pos.mpr volumeReal_dimCeBall_pos)
    have hpos_vol : 0 < volume (Metric.closedBall y (r / 2)) := by
      rw [volume_closedBall_fin_two_eq y (by positivity)]
      exact ENNReal.ofReal_pos.mpr (mul_pos (sq_pos_of_pos (half_pos hr0)) Real.pi_pos)
    exact ((ENNReal.mul_pos hpos_c₀.ne' hpos_vol.ne').trans_eq hval.symm).trans_le
      (measure_mono hy_U)

/-- `dimCeK` satisfies the paper's stated **Assumption `kernelassumpt`** (`IsPaperKernel 2`),
where only `u * L(u) → 0` is required. -/
theorem isPaperKernel_dimCeK : IsPaperKernel 2 dimCeK := by
  refine ⟨dimCeL, 1, fun x ↦ ⟨(dimCeK_pos x).le, dimCeL_le_one ‖x‖⟩, fun _ ↦ rfl, ?_, ?_,
    ⟨1, zero_lt_one, dimCeL_pos 1⟩⟩
  · intro u hu v hv huv
    rw [dimCeL_of_nonneg hu, dimCeL_of_nonneg hv]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp hu])
      (by linarith) (by norm_num)
  · have hupper : Tendsto (fun u : ℝ ↦ (1 + u) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (Filter.tendsto_atTop_add_const_left atTop 1 tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      exact mul_nonneg hu (dimCeL_pos u).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      rw [dimCeL_of_nonneg hu]
      have h1u : 0 < 1 + u := by linarith
      have hpow : (1 + u) * (1 + u) ^ (-(3 / 2 : ℝ)) = (1 + u) ^ (-(1 / 2 : ℝ)) := by
        calc (1 + u) * (1 + u) ^ (-(3 / 2 : ℝ))
            = (1 + u) ^ (1 : ℝ) * (1 + u) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = (1 + u) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add h1u _ _).symm
          _ = (1 + u) ^ (-(1 / 2 : ℝ)) := by norm_num
      calc u * (1 + u) ^ (-(3 / 2 : ℝ))
          ≤ (1 + u) * (1 + u) ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1u.le _)
        _ = (1 + u) ^ (-(1 / 2 : ℝ)) := hpow

/-- `dimCeK` fails the repaired `d = 2` kernel condition (`IsRepairedKernel 2`) because
$u^2 L(u) \sim u^{1/2} \to \infty$. -/
theorem not_isRepairedKernel_dimCeK : ¬ IsRepairedKernel 2 dimCeK := by
  rintro ⟨L, _, _, hK_eq, _, hL_tend, _⟩
  have hL_eval : ∀ u ≥ 0, L u = (1 + u) ^ (-(3 / 2 : ℝ)) := fun u hu ↦ by
    let z : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i.val = 0 then u else 0)
    have hz : ‖z‖ = u := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [z, Real.norm_eq_abs, Real.sqrt_sq hu]
    have hk := hK_eq z
    rw [hz, dimCeK_def, hz, dimCeL_of_nonneg hu] at hk
    exact hk.symm
  have hdiv : Tendsto (fun u : ℝ ↦ (2 : ℝ) ^ (-(3 / 2 : ℝ)) * u ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_atTop
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hle : ∀ᶠ u : ℝ in atTop,
      (2 : ℝ) ^ (-(3 / 2 : ℝ)) * u ^ (1 / 2 : ℝ) ≤ u ^ 2 * L u := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu1
    have hu0 : 0 ≤ u := zero_le_one.trans hu1
    have hu_pos : 0 < u := zero_lt_one.trans_le hu1
    rw [hL_eval u hu0]
    have hbase : (2 * u) ^ (-(3 / 2 : ℝ)) ≤ (1 + u) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have hmul : u ^ 2 * (2 * u) ^ (-(3 / 2 : ℝ)) =
        (2 : ℝ) ^ (-(3 / 2 : ℝ)) * u ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hu0, ← Real.rpow_natCast u 2]
      calc (u ^ (2 : ℝ)) * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * u ^ (-(3 / 2 : ℝ)))
          = (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (u ^ (2 : ℝ) * u ^ (-(3 / 2 : ℝ))) := by ring
        _ = (2 : ℝ) ^ (-(3 / 2 : ℝ)) * u ^ ((2 : ℝ) + -(3 / 2 : ℝ)) := by
            rw [← Real.rpow_add hu_pos]
        _ = (2 : ℝ) ^ (-(3 / 2 : ℝ)) * u ^ (1 / 2 : ℝ) := by norm_num
    exact hmul.symm.trans_le (mul_le_mul_of_nonneg_left hbase (sq_nonneg u))
  have htop : Tendsto (fun u : ℝ ↦ u ^ 2 * L u) atTop atTop := tendsto_atTop_mono' atTop hle hdiv
  obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp htop 1
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL_tend (1 / 2) (by norm_num)
  have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_lt] at h2
  linarith [h2.2]

private lemma ae_snd_eq_norm_dimCeP : ∀ᵐ z ∂dimCeP, z.2 = ‖z.1‖ := by
  have hpair : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, ‖x‖)) :=
    measurable_id.prodMk continuous_norm.measurable
  have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) × ℝ | z.2 = ‖z.1‖} :=
    measurableSet_eq_fun measurable_snd (continuous_norm.measurable.comp measurable_fst)
  rw [dimCeP_def, ae_map_iff hpair.aemeasurable hset]
  exact ae_of_all _ fun _ ↦ rfl

private lemma ae_fst_mem_dimCeBall_dimCeP : ∀ᵐ z ∂dimCeP, z.1 ∈ dimCeBall := by
  have hpair : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, ‖x‖)) :=
    measurable_id.prodMk continuous_norm.measurable
  have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) × ℝ | z.1 ∈ dimCeBall} :=
    measurableSet_dimCeBall.preimage measurable_fst
  rw [dimCeP_def, ae_map_iff hpair.aemeasurable hset]
  have hsupp : ∀ᵐ x ∂dimCePX, x ∈ dimCeBall := by
    rw [← support_dimCePX]
    exact Measure.support_mem_ae
  exact hsupp

/-- `dimCeP` satisfies the paper's stated **Assumption `distassumpt`** (`IsPaperDist 2`). -/
theorem isPaperDist_dimCeP : IsPaperDist 2 dimCeP := by
  classical
  have hprobP : IsProbabilityMeasure dimCeP := isProbabilityMeasure_dimCeP
  have hsupp : (dimCeP.map Prod.fst).support = dimCeBall := by
    rw [dimCeP_map_fst, support_dimCePX]
  refine ⟨?_, (fun x ↦ let _ := Classical.propDecidable
      if x ∈ dimCeBall then (volume.real dimCeBall)⁻¹ else 0),
    (fun x ↦ ‖x‖), 2, 0, (volume.real dimCeBall)⁻¹,
    inv_pos.mpr volumeReal_dimCeBall_pos, by norm_num, le_rfl, ?_, ?_, ?_, ?_,
    continuous_norm.measurable, continuous_norm.continuousOn, ?_, ?_, ?_⟩
  · rw [hsupp, dimCeBall_def]
    exact isCompact_closedBall 0 2
  · intro x
    dsimp only
    by_cases hx : x ∈ dimCeBall
    · simp only [hx, ↓reduceIte]
      exact (inv_pos.mpr volumeReal_dimCeBall_pos).le
    · simp only [hx, ↓reduceIte, le_rfl]
  · exact Measurable.ite measurableSet_dimCeBall measurable_const measurable_const
  · rw [dimCeP_map_fst, dimCePX_def]
  · intro x hx
    rw [hsupp] at hx
    dsimp only
    simp only [hx, ↓reduceIte, le_rfl]
  · intro x hx
    rw [hsupp, dimCeBall_def, Metric.mem_closedBall, dist_zero_right] at hx
    rw [abs_of_nonneg (norm_nonneg x)]
    exact hx
  · have hm : MeasurableSpace.comap (Prod.fst : EuclideanSpace ℝ (Fin 2) × ℝ → _)
        (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin 2))) ≤
        (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
      @Measurable.comap_le (EuclideanSpace ℝ (Fin 2) × ℝ) (EuclideanSpace ℝ (Fin 2))
        inferInstance inferInstance Prod.fst measurable_fst
    have hsm : StronglyMeasurable[MeasurableSpace.comap
        (Prod.fst : EuclideanSpace ℝ (Fin 2) × ℝ → _)
        (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin 2)))]
        (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖z.1‖) :=
      (continuous_norm.measurable.comp
        (@comap_measurable (EuclideanSpace ℝ (Fin 2) × ℝ) (EuclideanSpace ℝ (Fin 2))
          inferInstance Prod.fst)).stronglyMeasurable
    have hint : Integrable (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖z.1‖) dimCeP := by
      refine (integrable_const (2 : ℝ)).mono'
        (continuous_norm.measurable.comp measurable_fst).aestronglyMeasurable ?_
      filter_upwards [ae_fst_mem_dimCeBall_dimCeP] with z hz
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa [dimCeBall_def, Metric.mem_closedBall, dist_zero_right] using hz
    exact (condExp_congr_ae ae_snd_eq_norm_dimCeP).trans
      (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm hsm hint))
  · filter_upwards [ae_snd_eq_norm_dimCeP] with z hz
    simp [hz]

/-- `dimCeP` satisfies the repaired **Assumption `distassumpt`** including Ahlfors regularity
(`IsAhlforsRegularDist 2`). -/
theorem isAhlforsRegularDist_dimCeP : IsAhlforsRegularDist 2 dimCeP := by
  refine ⟨isPaperDist_dimCeP, Real.pi / 4, 2, by positivity, by norm_num, fun x hx r hr ↦ ?_⟩
  rw [dimCeP_map_fst, support_dimCePX] at hx ⊢
  obtain ⟨y, hy⟩ := exists_closedBall_subset_dimCeBall_inter x hx hr.1 hr.2
  have hfin : volume (dimCeBall ∩ Metric.closedBall x r) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_dimCeBall]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_left)
  calc (Real.pi / 4) * r ^ 2
      = (r / 2) ^ 2 * Real.pi := by ring
    _ = volume.real (Metric.closedBall y (r / 2)) :=
        (volumeReal_closedBall_fin_two y (half_pos hr.1).le).symm
    _ ≤ volume.real (dimCeBall ∩ Metric.closedBall x r) := measureReal_mono hy hfin

/-- Every bandwidth `dimCeSigma n` is strictly positive. -/
theorem dimCeSigma_pos (n : ℕ) : 0 < dimCeSigma n := by
  rw [dimCeSigma_def]
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma dimCeSigma_le_one (n : ℕ) : dimCeSigma n ≤ 1 := by
  rw [dimCeSigma_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (by norm_num)

/-- The counterexample bandwidth sequence tends to `0`. -/
theorem tendsto_dimCeSigma_zero : Tendsto dimCeSigma atTop (𝓝 0) := by
  have heq : dimCeSigma = fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := rfl
  rw [heq]
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- The counterexample bandwidth sequence satisfies $n \sigma_n^{2d} / \log n \to \infty$ for
$d = 2$. -/
theorem tendsto_dimCeSigma_bw :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (dimCeSigma n) ^ (2 * 2) / Real.log n) atTop atTop := by
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).tendsto_div_nhds_zero
  have hinv : Tendsto (fun x : ℝ ↦ x ^ (1 / 5 : ℝ) / Real.log x) atTop atTop := by
    have hgt : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 5 : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlo <| by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        exact div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)
    exact hgt.inv_tendsto_nhdsGT_zero.congr fun x ↦ by simp [inv_div]
  have hnat : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(4 / 5 : ℝ)) * ((n : ℝ) ^ (1 / 5 : ℝ) /
      Real.log n)) atTop atTop :=
    (hinv.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (Real.rpow_pos_of_pos (by norm_num) _)
  refine tendsto_atTop_mono' atTop ?_ hnat
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hsig_eq : (dimCeSigma n) ^ (2 * 2) = ((n : ℝ) + 1) ^ (-(4 / 5 : ℝ)) := by
    rw [dimCeSigma_def, ← Real.rpow_natCast _ (2 * 2), ← Real.rpow_mul (by positivity)]
    norm_num
  have hpow_ge : (2 * (n : ℝ)) ^ (-(4 / 5 : ℝ)) ≤ (dimCeSigma n) ^ (2 * 2) := by
    rw [hsig_eq]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hmul_eq : (n : ℝ) * (2 * (n : ℝ)) ^ (-(4 / 5 : ℝ)) =
      (2 : ℝ) ^ (-(4 / 5 : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hn_pos.le]
    calc (n : ℝ) * ((2 : ℝ) ^ (-(4 / 5 : ℝ)) * (n : ℝ) ^ (-(4 / 5 : ℝ)))
        = (2 : ℝ) ^ (-(4 / 5 : ℝ)) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ (-(4 / 5 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) + -(4 / 5 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]
      _ = (2 : ℝ) ^ (-(4 / 5 : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ) := by norm_num
  have hnum_ge : (2 : ℝ) ^ (-(4 / 5 : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ) ≤
      (n : ℝ) * (dimCeSigma n) ^ (2 * 2) := by
    rw [← hmul_eq]
    exact mul_le_mul_of_nonneg_left hpow_ge hn_pos.le
  calc (2 : ℝ) ^ (-(4 / 5 : ℝ)) * ((n : ℝ) ^ (1 / 5 : ℝ) / Real.log n)
      = ((2 : ℝ) ^ (-(4 / 5 : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ)) / Real.log n := by ring
    _ ≤ (n : ℝ) * (dimCeSigma n) ^ (2 * 2) / Real.log n :=
        div_le_div_of_nonneg_right hnum_ge hlog_pos.le

end MeasureAndKernel

section FailureOfUniformConvergence

local instance instIsProbabilityMeasureDimCePX : IsProbabilityMeasure dimCePX :=
  isProbabilityMeasure_dimCePX

local instance instIsProbabilityMeasureDimCeP : IsProbabilityMeasure dimCeP :=
  isProbabilityMeasure_dimCeP

private lemma dimCePX_real_closedBall_le (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    dimCePX.real (Metric.closedBall x r) ≤ (r / 2) ^ 2 := by
  classical
  have hmeas : MeasurableSet (Metric.closedBall x r) := Metric.isClosed_closedBall.measurableSet
  have hc₀ : 0 ≤ (volume.real dimCeBall)⁻¹ := inv_nonneg.mpr volumeReal_dimCeBall_pos.le
  have hle : dimCePX (Metric.closedBall x r) ≤
      ENNReal.ofReal (volume.real dimCeBall)⁻¹ * volume (Metric.closedBall x r) := by
    rw [dimCePX_def, withDensity_apply _ hmeas]
    have hmono : ∫⁻ y in Metric.closedBall x r, (let _ := Classical.propDecidable
          ENNReal.ofReal (if y ∈ dimCeBall then (volume.real dimCeBall)⁻¹ else 0)) ∂volume ≤
        ∫⁻ _ in Metric.closedBall x r, ENNReal.ofReal (volume.real dimCeBall)⁻¹ ∂volume := by
      refine setLIntegral_mono' hmeas fun y _ ↦ ?_
      dsimp only
      refine ENNReal.ofReal_le_ofReal ?_
      split_ifs
      · exact le_rfl
      · exact hc₀
    refine hmono.trans_eq ?_
    rw [setLIntegral_const, mul_comm]
  have hfin : volume (Metric.closedBall x r) ≠ ⊤ := by
    rw [volume_closedBall_fin_two_eq x hr]
    exact ENNReal.ofReal_ne_top
  have hreal : dimCePX.real (Metric.closedBall x r) ≤
      (volume.real dimCeBall)⁻¹ * volume.real (Metric.closedBall x r) := by
    rw [Measure.real_def (s := Metric.closedBall x r),
      Measure.real_def (s := Metric.closedBall x r),
      ← ENNReal.toReal_ofReal hc₀, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
  refine hreal.trans_eq ?_
  rw [volumeReal_dimCeBall, volumeReal_closedBall_fin_two x hr]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi_ne]
  ring

private lemma dimCe_ae_sample_mem_and_eq :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ dimCeP),
      ∀ i : ℕ, (ω i).1 ∈ dimCeBall ∧ (ω i).2 = ‖(ω i).1‖ := by
  rw [ae_all_iff]
  intro i
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ dimCeP).map (fun ω ↦ ω i) = dimCeP :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ dimCeP) i
  have hmem : ∀ᵐ z ∂dimCeP, z.1 ∈ dimCeBall ∧ z.2 = ‖z.1‖ :=
    ae_fst_mem_dimCeBall_dimCeP.and ae_snd_eq_norm_dimCeP
  have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) × ℝ | z.1 ∈ dimCeBall ∧ z.2 = ‖z.1‖} :=
    (Metric.isClosed_closedBall.measurableSet.preimage measurable_fst).inter
      (measurableSet_eq_fun measurable_snd (continuous_norm.measurable.comp measurable_fst))
  rw [ae_iff]
  have hcompl : {ω : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ |
      ¬((ω i).1 ∈ dimCeBall ∧ (ω i).2 = ‖(ω i).1‖)} =
      (fun ω ↦ ω i) ⁻¹' {z | ¬(z.1 ∈ dimCeBall ∧ z.2 = ‖z.1‖)} := rfl
  rw [hcompl, ← Measure.map_apply (measurable_pi_apply i) hset.compl, hmap]
  exact ae_iff.mp hmem

private lemma dimCePX_real_annulus :
    dimCePX.real (dimCeBall \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = 3 / 4 := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := dimCeBall \ Metric.ball 0 1
  have hA_meas : MeasurableSet A :=
    measurableSet_dimCeBall.diff Metric.isOpen_ball.measurableSet
  have hsub_ball : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ dimCeBall := by
    rw [dimCeBall_def]
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hfin_ball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_two]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hvol_ball :
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal Real.pi := by
    rw [EuclideanSpace.volume_ball_fin_two]
    norm_num
  have hvol_A : volume A = ENNReal.ofReal (3 * Real.pi) := by
    change volume (dimCeBall \ Metric.ball 0 1) = _
    rw [measure_sdiff hsub_ball Metric.isOpen_ball.nullMeasurableSet hfin_ball,
      volume_dimCeBall, hvol_ball, ← ENNReal.ofReal_sub _ Real.pi_pos.le]
    congr 1
    ring
  have hPX_A := dimCePX_apply_subset_dimCeBall hA_meas Set.sdiff_subset
  rw [Measure.real_def, hPX_A, hvol_A,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr volumeReal_dimCeBall_pos.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr volumeReal_dimCeBall_pos.le)
      (mul_nonneg (by norm_num) Real.pi_pos.le)), volumeReal_dimCeBall]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi_ne]

private lemma dimCe_slln_annulus :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ dimCeP), ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / 2 ≤ ∑ i : Fin n,
        (dimCeBall \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (ω i).1 := by
  let μ : Measure (ℕ → EuclideanSpace ℝ (Fin 2) × ℝ) := Measure.infinitePi fun _ : ℕ ↦ dimCeP
  let A : Set (EuclideanSpace ℝ (Fin 2)) := dimCeBall \ Metric.ball 0 1
  have hA_meas : MeasurableSet A :=
    measurableSet_dimCeBall.diff Metric.isOpen_ball.measurableSet
  let F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun z ↦ A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z.1
  have hF_meas : Measurable F :=
    (measurable_one.indicator hA_meas).comp measurable_fst
  let Z : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ := fun i ω ↦ F (ω i)
  have hindep : Pairwise (fun i j ↦ Z i ⟂ᵢ[μ] Z j) :=
    fun i j hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ dimCeP)
      (X := fun _ z ↦ F z) fun _ ↦ hF_meas).indepFun hij
  have hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ := fun i ↦ {
    aemeasurable_fst := (hF_meas.comp (measurable_pi_apply i)).aemeasurable
    aemeasurable_snd := (hF_meas.comp (measurable_pi_apply 0)).aemeasurable
    map_eq := by
      change μ.map (F ∘ fun ω ↦ ω i) = μ.map (F ∘ fun ω ↦ ω 0)
      rw [← Measure.map_map hF_meas (measurable_pi_apply i),
        ← Measure.map_map hF_meas (measurable_pi_apply 0),
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ dimCeP) i,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ dimCeP) 0] }
  have hint : Integrable (Z 0) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (hF_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    dsimp [Z, F]
    by_cases hx : (ω 0).1 ∈ A
    · simp [hx]
    · simp [hx]
  have hmean : μ[Z 0] = 3 / 4 := by
    have hmeas0 : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ ↦ (ω 0).1) :=
      measurable_fst.comp (measurable_pi_apply 0)
    have hmap_fst : μ.map (fun ω ↦ (ω 0).1) = dimCePX := by
      change μ.map (Prod.fst ∘ fun ω ↦ ω 0) = dimCePX
      rw [← Measure.map_map measurable_fst (measurable_pi_apply 0),
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ dimCeP) 0, dimCeP_map_fst]
    calc ∫ ω, Z 0 ω ∂μ
        = ∫ x, A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x
            ∂(μ.map (fun ω ↦ (ω 0).1)) :=
          (integral_map hmeas0.aemeasurable
            (measurable_one.indicator hA_meas).aestronglyMeasurable).symm
      _ = ∫ x, A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x ∂dimCePX := by rw [hmap_fst]
      _ = dimCePX.real A := integral_indicator_one hA_meas
      _ = 3 / 4 := dimCePX_real_annulus
  have hslln := strong_law_ae_real Z hint hindep hident
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  have hev_ge : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (∑ i ∈ Finset.range n, Z i ω) / n := by
    have hlt := hω.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 3 / 4))
    filter_upwards [hlt] with n hn
    exact hn.le
  filter_upwards [hev_ge, eventually_ge_atTop 1] with n hge hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmul := (le_div_iff₀ hn_pos).mp hge
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω)]
  linarith

private lemma dimCe_vc_discrepancy_ae :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ dimCeP), ∀ᶠ n : ℕ in atTop,
      empiricalSupDiscrepancy dimCePX (indicatorClass (ratClosedBalls 2))
        (fun i : Fin n ↦ (ω i).1) ≤ (dimCeSigma n) ^ 2 := by
  let μ : Measure (ℕ → EuclideanSpace ℝ (Fin 2) × ℝ) := Measure.infinitePi fun _ : ℕ ↦ dimCeP
  let D : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ := fun n ω ↦
    empiricalSupDiscrepancy dimCePX (indicatorClass (ratClosedBalls 2))
      (fun i : Fin n ↦ (ω i).1)
  have hrad_tend : Tendsto (fun n : ℕ ↦
      2 * √(2 * (((2 + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) /
        (dimCeSigma n) ^ 2) atTop (𝓝 0) := by
    have hC := tendsto_sqrt_log_div_sigma_pow (d := 2) dimCeSigma_pos tendsto_dimCeSigma_bw 40
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
      (Eventually.of_forall fun n ↦ div_nonneg
        (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (sq_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog2_le : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [show (2 : ℝ) * √(2 * (((2 + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) /
        (n : ℝ)) =
        √(4 * (2 * (((2 + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ))) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)], mul_div_assoc']
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
    push_cast
    nlinarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hrad_tend (1 / 2) (by norm_num)
  let N₀ : ℕ := max 1 N₁
  have htail : ∀ k : ℕ, μ {ω | (dimCeSigma (k + N₀)) ^ 2 < D (k + N₀) ω} ≤
      ENNReal.ofReal
        (Real.exp (-(1 / 2) * (k + N₀ : ℕ) * (dimCeSigma (k + N₀)) ^ (2 * 2))) := by
    intro k
    let n : ℕ := k + N₀
    have hn1 : 1 ≤ n := (le_max_left 1 N₁).trans (Nat.le_add_left N₀ k)
    have hnN₁ : N₁ ≤ n := (le_max_right 1 N₁).trans (Nat.le_add_left N₀ k)
    have hrad_le : 2 * √(2 * (((2 + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) /
        (n : ℝ)) ≤ (1 / 2) * (dimCeSigma n) ^ 2 := by
      have h0 := hN₁ n hnN₁
      have hnn : 0 ≤ 2 * √(2 * (((2 + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) /
          (n : ℝ)) / (dimCeSigma n) ^ 2 :=
        div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (sq_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
      exact (div_lt_iff₀ (sq_pos_of_pos (dimCeSigma_pos n))).mp h0 |>.le
    let proj : (ℕ → EuclideanSpace ℝ (Fin 2) × ℝ) → (Fin n → EuclideanSpace ℝ (Fin 2)) :=
      fun ω i ↦ (ω i).1
    have hproj : Measurable proj :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply (i : ℕ))
    let Ev : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
      {x | 2 * √(2 * (((2 + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) +
          (1 / 2) * (dimCeSigma n) ^ 2 ≤
        empiricalSupDiscrepancy dimCePX (indicatorClass (ratClosedBalls 2)) x}
    have hEv_meas : MeasurableSet Ev := measurableSet_le measurable_const
      (measurable_empiricalSupDiscrepancy dimCePX (ratClosedBalls_countable 2).indicatorClass
        fun _ hf ↦ measurable_of_mem_indicatorClass
          (fun _ hB ↦ measurableSet_of_mem_ratClosedBalls hB) hf)
    have hsub : {ω | (dimCeSigma n) ^ 2 < D n ω} ⊆ proj ⁻¹' Ev := fun ω hω ↦ by
      change (dimCeSigma n) ^ 2 <
        empiricalSupDiscrepancy dimCePX (indicatorClass (ratClosedBalls 2)) (proj ω) at hω
      change 2 * √(2 * (((2 + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) +
          (1 / 2) * (dimCeSigma n) ^ 2 ≤
        empiricalSupDiscrepancy dimCePX (indicatorClass (ratClosedBalls 2)) (proj ω)
      linarith
    have hmap_apply : μ (proj ⁻¹' Ev) = (Measure.pi fun _ : Fin n ↦ dimCePX) Ev := by
      rw [← Measure.map_apply hproj hEv_meas]
      have hmap_eq := congrFun (congrArg DFunLike.coe
        (map_infinitePi_prefix_map dimCeP measurable_fst n)) Ev
      rw [dimCeP_map_fst] at hmap_eq
      exact hmap_eq
    have hvc :=
      (hasVCDimLe_ratClosedBalls 2).measureReal_empiricalSupDiscrepancy_indicatorClass_fin_ge_le
        dimCePX hn1 (ratClosedBalls_countable 2)
        (fun _ hB ↦ measurableSet_of_mem_ratClosedBalls hB)
        (t := (1 / 2) * (dimCeSigma n) ^ 2) (mul_nonneg (by norm_num) (sq_nonneg _))
    have hprob_le : (Measure.pi fun _ : Fin n ↦ dimCePX) Ev ≤
        ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * ((1 / 2) * (dimCeSigma n) ^ 2) ^ 2)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ Ev)]
      exact ENNReal.ofReal_le_ofReal hvc
    rw [show -2 * (n : ℝ) * ((1 / 2) * (dimCeSigma n) ^ 2) ^ 2 =
        -(1 / 2) * (n : ℝ) * (dimCeSigma n) ^ (2 * 2) by ring] at hprob_le
    exact (measure_mono hsub).trans (hmap_apply.trans_le hprob_le)
  have hsum_ne_top :
      (∑' k : ℕ, μ {ω | (dimCeSigma (k + N₀)) ^ 2 < D (k + N₀) ω}) ≠ ⊤ := by
    have hsum_exp :=
      summable_exp_neg_mul_sigma_pow (d := 2) tendsto_dimCeSigma_bw (c := 1 / 2) (by norm_num)
    have hsum_shift : Summable (fun k : ℕ ↦
        Real.exp (-(1 / 2) * (k + N₀ : ℕ) * (dimCeSigma (k + N₀)) ^ (2 * 2))) :=
      hsum_exp.comp_injective (add_left_injective N₀)
    have hsum_enn : (∑' k : ℕ, ENNReal.ofReal
        (Real.exp (-(1 / 2) * (k + N₀ : ℕ) * (dimCeSigma (k + N₀)) ^ (2 * 2)))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hsum_shift]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hsum_enn (tsum_le_tsum htail)
  filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
  rw [eventually_atTop] at hω ⊢
  obtain ⟨K₀, hK₀⟩ := hω
  refine ⟨K₀ + N₀, fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (Nat.le_add_left N₀ K₀) hn
  have hsub_eq : (n - N₀) + N₀ = n := Nat.sub_add_cancel hnN₀
  have hk := hK₀ (n - N₀) (by omega)
  rw [hsub_eq] at hk
  exact not_lt.mp hk

private lemma dimCe_num_lower_bound {n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin 2)}
    {Y : Fin n → ℝ} (hX : ∀ i, X i ∈ dimCeBall) (hY : ∀ i, Y i = ‖X i‖)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    (hann : (n : ℝ) / 2 ≤ ∑ i : Fin n,
      (dimCeBall \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall 0 (1 / 8)) :
    (1 / 16 : ℝ) * (n : ℝ) * σ ^ (3 / 2 : ℝ) ≤
      ∑ i : Fin n, dimCeK (σ⁻¹ • (x - X i)) * Y i := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := dimCeBall \ Metric.ball 0 1
  have hterm : ∀ i : Fin n,
      (1 / 8 : ℝ) * σ ^ (3 / 2 : ℝ) * A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) ≤
        dimCeK (σ⁻¹ • (x - X i)) * Y i := fun i ↦ by
    by_cases hi : X i ∈ A
    · rw [Set.indicator_of_mem hi, Pi.one_apply, mul_one]
      have hXi_ball : ‖X i‖ ≤ 2 := by
        simpa [dimCeBall_def, Metric.mem_closedBall, dist_zero_right] using hX i
      have hXi_ge1 : 1 ≤ ‖X i‖ := by
        have hnot : X i ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := hi.2
        simpa [Metric.mem_ball, dist_zero_right] using hnot
      have hx_le : ‖x‖ ≤ 1 / 8 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hdiff_le : ‖x - X i‖ ≤ 3 := (norm_sub_le x (X i)).trans (by linarith)
      have harg_le : ‖σ⁻¹ • (x - X i)‖ ≤ 3 / σ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hdiff_le hσ_pos.le
      have h1_le : 1 + ‖σ⁻¹ • (x - X i)‖ ≤ 4 / σ := by
        have hinv : 1 ≤ 1 / σ := (one_le_div hσ_pos).mpr hσ_le
        linarith [show 1 / σ + 3 / σ = 4 / σ by ring]
      have hK_ge : (4 / σ) ^ (-(3 / 2 : ℝ)) ≤ dimCeK (σ⁻¹ • (x - X i)) := by
        rw [dimCeK_def, dimCeL_of_nonneg (norm_nonneg _)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h1_le (by norm_num)
      have h4 : (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num [Real.rpow_neg]
      have hpow_eq : (4 / σ) ^ (-(3 / 2 : ℝ)) = (1 / 8 : ℝ) * σ ^ (3 / 2 : ℝ) := by
        rw [Real.div_rpow (by norm_num) hσ_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hσ_pos.le, neg_neg, h4]
      rw [hpow_eq] at hK_ge
      calc (1 / 8 : ℝ) * σ ^ (3 / 2 : ℝ)
          ≤ dimCeK (σ⁻¹ • (x - X i)) := hK_ge
        _ = dimCeK (σ⁻¹ • (x - X i)) * 1 := (mul_one _).symm
        _ ≤ dimCeK (σ⁻¹ • (x - X i)) * ‖X i‖ :=
            mul_le_mul_of_nonneg_left hXi_ge1 (dimCeK_pos _).le
        _ = dimCeK (σ⁻¹ • (x - X i)) * Y i := by rw [hY i]
    · rw [Set.indicator_of_notMem hi, mul_zero, hY i]
      exact mul_nonneg (dimCeK_pos _).le (norm_nonneg _)
  calc (1 / 16 : ℝ) * (n : ℝ) * σ ^ (3 / 2 : ℝ)
      = ((1 / 8 : ℝ) * σ ^ (3 / 2 : ℝ)) * ((n : ℝ) / 2) := by ring
    _ ≤ ((1 / 8 : ℝ) * σ ^ (3 / 2 : ℝ)) *
          ∑ i : Fin n, A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) :=
        mul_le_mul_of_nonneg_left hann (by positivity)
    _ = ∑ i : Fin n, (1 / 8 : ℝ) * σ ^ (3 / 2 : ℝ) *
          A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin n, dimCeK (σ⁻¹ • (x - X i)) * Y i := Finset.sum_le_sum fun i _ ↦ hterm i

private lemma exists_dyadic_scale {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1) :
    ∃ K : ℕ, 1 ≤ K ∧ 4 ≤ (2 : ℝ) ^ K * σ ∧ (2 : ℝ) ^ K * σ ≤ 8 := by
  classical
  have hex : ∃ m : ℕ, 4 ≤ (2 : ℝ) ^ m * σ := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (4 / σ) (by norm_num : (1 : ℝ) < 2)
    exact ⟨m, (div_le_iff₀ hσ_pos).mp hm.le⟩
  let K : ℕ := Nat.find hex
  have hK4 : 4 ≤ (2 : ℝ) ^ K * σ := Nat.find_spec hex
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    rw [h0, pow_zero, one_mul] at hK4; linarith
  have hpred_lt : (2 : ℝ) ^ (K - 1) * σ < 4 := by
    by_contra! hge
    exact Nat.find_min hex (Nat.sub_lt hK1 zero_lt_one) hge
  have hK8 : (2 : ℝ) ^ K * σ ≤ 8 := by
    have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
      calc (2 : ℝ) ^ K = (2 : ℝ) ^ ((K - 1) + 1) := by congr 1; omega
        _ = 2 * (2 : ℝ) ^ (K - 1) := by rw [pow_succ', mul_comm]
    rw [hpow, mul_assoc]
    linarith
  exact ⟨K, hK1, hK4, hK8⟩

private lemma dimCeK_dyadic_le {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall 0 (1 / 8)) (hy : y ∈ dimCeBall)
    {σ : ℝ} (hσ_pos : 0 < σ) {K : ℕ} (hK4 : 4 ≤ (2 : ℝ) ^ K * σ) :
    dimCeK (σ⁻¹ • (x - y)) ≤
      (Metric.closedBall x σ).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y +
      ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) *
        (Metric.closedBall x (2 ^ (k + 1) * σ)).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y := by
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) *
      (Metric.closedBall x (2 ^ (k + 1) * σ)).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
  by_cases hnear : dist x y ≤ σ
  · have hy_mem : y ∈ Metric.closedBall x σ := by rwa [Metric.mem_closedBall, dist_comm]
    rw [Set.indicator_of_mem hy_mem, Pi.one_apply]
    linarith [dimCeL_le_one ‖σ⁻¹ • (x - y)‖,
      show dimCeK (σ⁻¹ • (x - y)) = dimCeL ‖σ⁻¹ • (x - y)‖ from rfl]
  · have hgt : σ < dist x y := not_le.mp hnear
    have hx_le : ‖x‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hy_le : ‖y‖ ≤ 2 := by
      simpa [dimCeBall_def, Metric.mem_closedBall, dist_zero_right] using hy
    have hdist_le : dist x y ≤ 3 := by
      rw [dist_eq_norm]
      exact (norm_sub_le x y).trans (by linarith)
    have hdist_lt_K : dist x y ≤ (2 : ℝ) ^ K * σ := hdist_le.trans (by linarith)
    let P : ℕ → Prop := fun m ↦ dist x y ≤ (2 : ℝ) ^ (m + 1) * σ
    have hP_ex : ∃ m : ℕ, P m := ⟨K, hdist_lt_K.trans (by
      rw [pow_succ']
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ K * σ by positivity])⟩
    classical
    let k : ℕ := Nat.find hP_ex
    have hk_spec : dist x y ≤ (2 : ℝ) ^ (k + 1) * σ := Nat.find_spec hP_ex
    have hk_lt_K : k < K := by
      by_contra! hge
      have hK1 : 1 ≤ K := by
        by_contra! hK0
        have hK_eq : K = 0 := by omega
        rw [hK_eq, pow_zero, one_mul] at hK4
        linarith
      have hK_mem : dist x y ≤ (2 : ℝ) ^ ((K - 1) + 1) * σ := by
        rwa [Nat.sub_add_cancel hK1]
      have hk_le : k ≤ K - 1 := Nat.find_min' hP_ex hK_mem
      omega
    have hk_gt : (2 : ℝ) ^ k * σ < dist x y := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · rwa [hk0, pow_zero, one_mul]
      · have hnot : ¬ dist x y ≤ (2 : ℝ) ^ ((k - 1) + 1) * σ :=
          Nat.find_min hP_ex (Nat.sub_lt hk_pos zero_lt_one)
        rw [Nat.sub_add_cancel hk_pos] at hnot
        exact not_le.mp hnot
    have hk_div : (2 : ℝ) ^ k < 1 + ‖σ⁻¹ • (x - y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le),
        ← dist_eq_norm, inv_mul_eq_div]
      linarith [(lt_div_iff₀ hσ_pos).mpr hk_gt]
    have hK_le_term : dimCeK (σ⁻¹ • (x - y)) ≤ ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) := by
      rw [dimCeK_def, dimCeL_of_nonneg (norm_nonneg _)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hk_div.le (by norm_num)
    have hy_mem_k : y ∈ Metric.closedBall x (2 ^ (k + 1) * σ) := by
      rwa [Metric.mem_closedBall, dist_comm]
    have hterm_eq : ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) *
        (Metric.closedBall x (2 ^ (k + 1) * σ)).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y =
        ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) := by
      rw [Set.indicator_of_mem hy_mem_k, Pi.one_apply, mul_one]
    have hsingle : ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) ≤
        ∑ j ∈ Finset.range K, ((2 : ℝ) ^ j) ^ (-(3 / 2 : ℝ)) *
          (Metric.closedBall x (2 ^ (j + 1) * σ)).indicator
            (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y := by
      calc ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ))
          = ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) *
              (Metric.closedBall x (2 ^ (k + 1) * σ)).indicator
                (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y := hterm_eq.symm
        _ ≤ ∑ j ∈ Finset.range K, ((2 : ℝ) ^ j) ^ (-(3 / 2 : ℝ)) *
              (Metric.closedBall x (2 ^ (j + 1) * σ)).indicator
                (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y :=
            Finset.single_le_sum (fun j _ ↦ mul_nonneg
              (Real.rpow_nonneg (pow_nonneg zero_le_two j) (-(3 / 2 : ℝ)))
              (Set.indicator_apply_nonneg (s := Metric.closedBall x (2 ^ (j + 1) * σ))
                fun _ ↦ zero_le_one))
              (Finset.mem_range.mpr hk_lt_K)
    have h0_nn : 0 ≤ (Metric.closedBall x σ).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y :=
      Set.indicator_apply_nonneg fun _ ↦ zero_le_one
    linarith

private lemma dimCe_closedBall_count_le {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} {σ : ℝ}
    (hD : empiricalSupDiscrepancy dimCePX (indicatorClass (ratClosedBalls 2)) X ≤ σ ^ 2)
    (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    ∑ i : Fin n, (Metric.closedBall x r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) ≤
      (n : ℝ) * (r ^ 2 + σ ^ 2) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨B, hB, hsub_B, hB_sub⟩ := exists_ratClosedBall_superset x hr.le hr
  have hsum_le_B : ∑ i : Fin n,
        (Metric.closedBall x r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) ≤
      ∑ i : Fin n, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) :=
    Finset.sum_le_sum fun i _ ↦
      Set.indicator_le_indicator_of_subset hsub_B (fun _ ↦ zero_le_one) _
  have hint_B : ∫ z, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z ∂dimCePX = dimCePX.real B :=
    integral_indicator_one (measurableSet_of_mem_ratClosedBalls hB)
  have hbdd : BddAbove ((fun f ↦
      |empiricalExpectation X f - ∫ z, f z ∂dimCePX|) '' indicatorClass (ratClosedBalls 2)) :=
    bddAbove_empiricalSupDiscrepancy_of_osc dimCePX
      (fun _ hf ↦ (integrable_const (1 : ℝ)).mono'
        (measurable_of_mem_indicatorClass (fun _ hB' ↦ measurableSet_of_mem_ratClosedBalls hB')
          hf).aestronglyMeasurable
        (ae_of_all _ fun z ↦
          (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf z)))
      (fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b) _
  have hdisc :=
    (abs_sub_le_empiricalSupDiscrepancy hbdd (indicator_mem_indicatorClass hB)).trans hD
  rw [hint_B] at hdisc
  have hemp_le : empiricalExpectation X (B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) ≤
      dimCePX.real B + σ ^ 2 := by
    linarith [(abs_sub_le_iff.mp hdisc).1]
  have hPX_B : dimCePX.real B ≤ r ^ 2 := by
    rw [show Metric.closedBall x (r + r) = Metric.closedBall x (2 * r) by congr 1; ring] at hB_sub
    have hle1 : dimCePX.real B ≤ dimCePX.real (Metric.closedBall x (2 * r)) :=
      measureReal_mono hB_sub (measure_ne_top dimCePX _)
    have hle2 : dimCePX.real (Metric.closedBall x (2 * r)) ≤ (2 * r / 2) ^ 2 :=
      dimCePX_real_closedBall_le x (by positivity)
    linarith [show (2 * r / 2) ^ 2 = r ^ 2 by ring]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hemp_eq :
      (n : ℝ) * empiricalExpectation X (B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) =
        ∑ i : Fin n, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) := by
    rw [empiricalExpectation_def, Fintype.card_fin, ← mul_assoc,
      mul_inv_cancel₀ hn_pos.ne', one_mul]
  calc ∑ i : Fin n, (Metric.closedBall x r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i)
      ≤ ∑ i : Fin n, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) := hsum_le_B
    _ = (n : ℝ) * empiricalExpectation X (B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
        hemp_eq.symm
    _ ≤ (n : ℝ) * (dimCePX.real B + σ ^ 2) := mul_le_mul_of_nonneg_left hemp_le hn_pos.le
    _ ≤ (n : ℝ) * (r ^ 2 + σ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hn_pos.le

private lemma sqrt_pow_eq (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (Real.sqrt x) ^ k = Real.sqrt (x ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, Real.sqrt_mul (pow_nonneg hx k)]

private lemma geom_sqrt_two_sum_le (K : ℕ) :
    ∑ k ∈ Finset.range K, (Real.sqrt 2) ^ k ≤ (5 / 2 : ℝ) * (Real.sqrt 2) ^ K := by
  let q : ℝ := Real.sqrt 2
  have hq_sq : q ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq_gt : 1 < q := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hq_lt : q < 3 / 2 := Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
  have hinv_eq : (q - 1) * (q + 1) = 1 := by nlinarith [hq_sq]
  have hgeom : (∑ k ∈ Finset.range K, q ^ k) * (q - 1) = q ^ K - 1 := geom_sum_mul q K
  have hsum_eq : ∑ k ∈ Finset.range K, q ^ k = (q ^ K - 1) * (q + 1) := by
    calc ∑ k ∈ Finset.range K, q ^ k
        = (∑ k ∈ Finset.range K, q ^ k) * ((q - 1) * (q + 1)) := by rw [hinv_eq, mul_one]
      _ = ((∑ k ∈ Finset.range K, q ^ k) * (q - 1)) * (q + 1) := by ring
      _ = (q ^ K - 1) * (q + 1) := by rw [hgeom]
  rw [hsum_eq]
  have hqK_nn : 0 ≤ q ^ K := pow_nonneg (Real.sqrt_nonneg _) _
  calc (q ^ K - 1) * (q + 1)
      ≤ q ^ K * (q + 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ q ^ K * (5 / 2) := mul_le_mul_of_nonneg_left (by linarith) hqK_nn
    _ = (5 / 2 : ℝ) * q ^ K := by ring

private lemma dimCe_denom_upper_bound {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i, X i ∈ dimCeBall)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    (hD : empiricalSupDiscrepancy dimCePX (indicatorClass (ratClosedBalls 2)) X ≤ σ ^ 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall 0 (1 / 8)) :
    0 < kernelRegDenom dimCeK σ X x ∧
      kernelRegDenom dimCeK σ X x ≤ 40 * (n : ℝ) * σ ^ (3 / 2 : ℝ) := by
  have hden_pos : 0 < kernelRegDenom dimCeK σ X x := by
    rw [kernelRegDenom_def]
    have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun i _ ↦ dimCeK_pos _) Finset.univ_nonempty
  refine ⟨hden_pos, ?_⟩
  obtain ⟨K, _, hK4, hK8⟩ := exists_dyadic_scale hσ_pos hσ_le
  have hpoint : ∀ i : Fin n, dimCeK (σ⁻¹ • (x - X i)) ≤
      (Metric.closedBall x σ).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) +
      ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) *
        (Metric.closedBall x (2 ^ (k + 1) * σ)).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) :=
    fun i ↦ dimCeK_dyadic_le hx (hX i) hσ_pos hK4
  have hsum_dyad : kernelRegDenom dimCeK σ X x ≤
      (∑ i : Fin n, (Metric.closedBall x σ).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i)) +
      ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) *
        ∑ i : Fin n, (Metric.closedBall x (2 ^ (k + 1) * σ)).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) := by
    rw [kernelRegDenom_def]
    calc ∑ i : Fin n, dimCeK (σ⁻¹ • (x - X i))
        ≤ ∑ i : Fin n, ((Metric.closedBall x σ).indicator
            (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) +
            ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) *
              (Metric.closedBall x (2 ^ (k + 1) * σ)).indicator
                (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i)) :=
          Finset.sum_le_sum fun i _ ↦ hpoint i
      _ = (∑ i : Fin n, (Metric.closedBall x σ).indicator
            (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i)) +
          ∑ i : Fin n, ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) *
            (Metric.closedBall x (2 ^ (k + 1) * σ)).indicator
              (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) :=
          Finset.sum_add_distrib
      _ = (∑ i : Fin n, (Metric.closedBall x σ).indicator
            (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i)) +
          ∑ k ∈ Finset.range K, ∑ i : Fin n, ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) *
            (Metric.closedBall x (2 ^ (k + 1) * σ)).indicator
              (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) := by
          rw [Finset.sum_comm]
      _ = (∑ i : Fin n, (Metric.closedBall x σ).indicator
            (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i)) +
          ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) *
            ∑ i : Fin n, (Metric.closedBall x (2 ^ (k + 1) * σ)).indicator
              (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum]
  have hsig_sq_le : σ ^ 2 ≤ σ ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast σ 2]
    exact Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le (by norm_num)
  have hterm0 : ∑ i : Fin n, (Metric.closedBall x σ).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) ≤
      2 * (n : ℝ) * σ ^ (3 / 2 : ℝ) := by
    calc ∑ i : Fin n, (Metric.closedBall x σ).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i)
        ≤ (n : ℝ) * (σ ^ 2 + σ ^ 2) := dimCe_closedBall_count_le hn hD x hσ_pos
      _ = 2 * (n : ℝ) * σ ^ 2 := by ring
      _ ≤ 2 * (n : ℝ) * σ ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hsig_sq_le (by positivity)
  have hterm_k : ∀ k ∈ Finset.range K,
      ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) *
        ∑ i : Fin n, (Metric.closedBall x (2 ^ (k + 1) * σ)).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) ≤
        5 * (n : ℝ) * (Real.sqrt 2) ^ k * σ ^ 2 := fun k _ ↦ by
    have hcnt := dimCe_closedBall_count_le hn hD x (by positivity : 0 < 2 ^ (k + 1) * σ)
    have hrad_le : ((2 : ℝ) ^ (k + 1) * σ) ^ 2 + σ ^ 2 ≤ 5 * ((2 : ℝ) ^ k) ^ 2 * σ ^ 2 := by
      have hge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      calc ((2 : ℝ) ^ (k + 1) * σ) ^ 2 + σ ^ 2
          = (4 * ((2 : ℝ) ^ k) ^ 2 + 1) * σ ^ 2 := by rw [pow_succ']; ring
        _ ≤ (5 * ((2 : ℝ) ^ k) ^ 2) * σ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg σ)
        _ = 5 * ((2 : ℝ) ^ k) ^ 2 * σ ^ 2 := by ring
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpow_simp : ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) * ((2 : ℝ) ^ k) ^ 2 = (Real.sqrt 2) ^ k := by
      calc ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) * ((2 : ℝ) ^ k) ^ 2
          = ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) * ((2 : ℝ) ^ k) ^ (2 : ℝ) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ k) 2]; norm_num
        _ = ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ) + (2 : ℝ)) := (Real.rpow_add h2k_pos _ _).symm
        _ = ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) := by norm_num
        _ = Real.sqrt ((2 : ℝ) ^ k) := (Real.sqrt_eq_rpow _).symm
        _ = (Real.sqrt 2) ^ k := (sqrt_pow_eq 2 (by norm_num) k).symm
    calc ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) *
          ∑ i : Fin n, (Metric.closedBall x (2 ^ (k + 1) * σ)).indicator
            (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i)
        ≤ ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) * ((n : ℝ) * (((2 : ℝ) ^ (k + 1) * σ) ^ 2 + σ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcnt (Real.rpow_nonneg h2k_pos.le _)
      _ ≤ ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) * ((n : ℝ) * (5 * ((2 : ℝ) ^ k) ^ 2 * σ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad_le (Nat.cast_nonneg n))
            (Real.rpow_nonneg h2k_pos.le _)
      _ = 5 * (n : ℝ) * (((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) * ((2 : ℝ) ^ k) ^ 2) * σ ^ 2 := by ring
      _ = 5 * (n : ℝ) * (Real.sqrt 2) ^ k * σ ^ 2 := by rw [hpow_simp]
  have hsqrtK_le : (Real.sqrt 2) ^ K * σ ^ 2 ≤ 3 * σ ^ (3 / 2 : ℝ) := by
    have h2K_le : (2 : ℝ) ^ K ≤ 8 / σ := (le_div_iff₀ hσ_pos).mpr hK8
    have hsqrt_le : (Real.sqrt 2) ^ K ≤ 3 / Real.sqrt σ := by
      calc (Real.sqrt 2) ^ K = Real.sqrt ((2 : ℝ) ^ K) := sqrt_pow_eq 2 (by norm_num) K
        _ ≤ Real.sqrt (8 / σ) := Real.sqrt_le_sqrt h2K_le
        _ = Real.sqrt 8 / Real.sqrt σ := Real.sqrt_div (by norm_num) σ
        _ ≤ 3 / Real.sqrt σ := div_le_div_of_nonneg_right
            (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg σ)
    have hsig_div : σ ^ 2 / Real.sqrt σ = σ ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast σ 2, ← Real.rpow_sub hσ_pos]
      norm_num
    calc (Real.sqrt 2) ^ K * σ ^ 2
        ≤ (3 / Real.sqrt σ) * σ ^ 2 := mul_le_mul_of_nonneg_right hsqrt_le (sq_nonneg σ)
      _ = 3 * (σ ^ 2 / Real.sqrt σ) := by ring
      _ = 3 * σ ^ (3 / 2 : ℝ) := by rw [hsig_div]
  have hsum_tail : ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) *
      ∑ i : Fin n, (Metric.closedBall x (2 ^ (k + 1) * σ)).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i) ≤
      (75 / 2 : ℝ) * (n : ℝ) * σ ^ (3 / 2 : ℝ) := by
    calc ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) *
          ∑ i : Fin n, (Metric.closedBall x (2 ^ (k + 1) * σ)).indicator
            (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i)
        ≤ ∑ k ∈ Finset.range K, 5 * (n : ℝ) * (Real.sqrt 2) ^ k * σ ^ 2 :=
          Finset.sum_le_sum hterm_k
      _ = ∑ k ∈ Finset.range K, (5 * (n : ℝ) * σ ^ 2) * (Real.sqrt 2) ^ k :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (5 * (n : ℝ) * σ ^ 2) * ∑ k ∈ Finset.range K, (Real.sqrt 2) ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (5 * (n : ℝ) * σ ^ 2) * ((5 / 2 : ℝ) * (Real.sqrt 2) ^ K) :=
          mul_le_mul_of_nonneg_left (geom_sqrt_two_sum_le K) (by positivity)
      _ = (25 / 2 : ℝ) * (n : ℝ) * ((Real.sqrt 2) ^ K * σ ^ 2) := by ring
      _ ≤ (25 / 2 : ℝ) * (n : ℝ) * (3 * σ ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrtK_le (by positivity)
      _ = (75 / 2 : ℝ) * (n : ℝ) * σ ^ (3 / 2 : ℝ) := by ring
  linarith

private lemma dimCe_estimator_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} {Y : Fin n → ℝ}
    (hX : ∀ i, X i ∈ dimCeBall) (hY : ∀ i, Y i = ‖X i‖)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    (hann : (n : ℝ) / 2 ≤ ∑ i : Fin n,
      (dimCeBall \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (X i))
    (hD : empiricalSupDiscrepancy dimCePX (indicatorClass (ratClosedBalls 2)) X ≤ σ ^ 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall 0 (1 / 8)) :
    (1 / 640 : ℝ) ≤ kernelRegEstimator dimCeK σ X Y x := by
  have hnum := dimCe_num_lower_bound hX hY hσ_pos hσ_le hann hx
  obtain ⟨hden_pos, hden_le⟩ := dimCe_denom_upper_bound hn hX hσ_pos hσ_le hD hx
  rw [kernelRegEstimator_def]
  simp only [hden_pos.ne', ↓reduceIte]
  rw [le_div_iff₀ hden_pos]
  calc (1 / 640 : ℝ) * kernelRegDenom dimCeK σ X x
      ≤ (1 / 640 : ℝ) * (40 * (n : ℝ) * σ ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hden_le (by norm_num)
    _ = (1 / 16 : ℝ) * (n : ℝ) * σ ^ (3 / 2 : ℝ) := by ring
    _ ≤ ∑ i : Fin n, dimCeK (σ⁻¹ • (x - X i)) * Y i := hnum

private lemma dimCe_isBoundedUnder_err {n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin 2)}
    {Y : Fin n → ℝ} (hY : ∀ i, Y i ∈ Set.Icc (0 : ℝ) 2) :
    IsBoundedUnder (· ≤ ·) (ae (dimCeP.map Prod.fst))
      (fun x ↦ |kernelRegEstimator dimCeK (dimCeSigma n) X Y x - ‖x‖|) := by
  refine ⟨2, ?_⟩
  rw [dimCeP_map_fst]
  have hsupp_ae : ∀ᵐ x ∂dimCePX, x ∈ dimCeBall := by
    rw [← support_dimCePX]
    exact Measure.support_mem_ae
  refine hsupp_ae.mono fun x hx ↦ ?_
  have hest_Icc := kernelRegEstimator_mem_Icc_of_zero_mem (fun z ↦ (dimCeK_pos z).le)
    (dimCeSigma n) X Y x ⟨le_rfl, by norm_num⟩ hY
  obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp hest_Icc
  have hx2 : ‖x‖ ≤ 2 := by
    simpa [dimCeBall_def, Metric.mem_closedBall, dist_zero_right] using hx
  have hnx : 0 ≤ ‖x‖ := norm_nonneg x
  simp only [Set.mem_ofPred_eq]
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Almost surely for all sufficiently large `n`, the `L^∞(P_X)` error of the Nadaraya–Watson
estimator with kernel `dimCeK` and bandwidth `dimCeSigma n` stays bounded below by `1 / 1280`. -/
theorem dimCe_essSup_eventually_ge :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ dimCeP),
      ∀ᶠ n : ℕ in atTop,
        (1 / 1280 : ℝ) ≤ essSup (fun x ↦
          |kernelRegEstimator dimCeK (dimCeSigma n)
            (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - ‖x‖|)
          (dimCeP.map Prod.fst) := by
  let B₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (1 / 1280)
  have hB₀_pos : 0 < (dimCeP.map Prod.fst) B₀ := by
    rw [dimCeP_map_fst]
    have hsub : B₀ ⊆ dimCeBall := by
      rw [dimCeBall_def]
      exact Metric.closedBall_subset_closedBall (by norm_num)
    have hval := dimCePX_apply_subset_dimCeBall Metric.isClosed_closedBall.measurableSet hsub
    have hpos1 : 0 < ENNReal.ofReal (volume.real dimCeBall)⁻¹ :=
      ENNReal.ofReal_pos.mpr (inv_pos.mpr volumeReal_dimCeBall_pos)
    have hpos2 : 0 < volume B₀ := by
      dsimp [B₀]
      rw [volume_closedBall_fin_two_eq 0 (by norm_num)]
      exact ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
    rw [hval]
    exact ENNReal.mul_pos hpos1.ne' hpos2.ne'
  filter_upwards [dimCe_ae_sample_mem_and_eq, dimCe_slln_annulus, dimCe_vc_discrepancy_ae]
    with ω hω_mem hω_slln hω_vc
  filter_upwards [hω_slln, hω_vc, eventually_ge_atTop 1] with n hn_slln hn_vc hn1
  have hB₀_ge : ∀ x ∈ B₀, (1 / 1280 : ℝ) ≤
      |kernelRegEstimator dimCeK (dimCeSigma n)
        (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - ‖x‖| := fun x hx ↦ by
    have hx8 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 8) :=
      Metric.closedBall_subset_closedBall (by norm_num) hx
    have hest := dimCe_estimator_lower_bound hn1 (fun i ↦ (hω_mem i).1) (fun i ↦ (hω_mem i).2)
      (dimCeSigma_pos n) (dimCeSigma_le_one n) hn_slln hn_vc hx8
    have hx_norm : ‖x‖ ≤ 1 / 1280 := by
      simpa [B₀, Metric.mem_closedBall, dist_zero_right] using hx
    have hdiff : (1 / 1280 : ℝ) ≤ kernelRegEstimator dimCeK (dimCeSigma n)
        (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - ‖x‖ := by
      linarith
    exact hdiff.trans (le_abs_self _)
  have hY_Icc : ∀ i : Fin n, (ω i).2 ∈ Set.Icc (0 : ℝ) 2 := fun i ↦ by
    rw [(hω_mem i).2]
    have hxi : ‖(ω i).1‖ ≤ 2 := by
      simpa [dimCeBall_def, Metric.mem_closedBall, dist_zero_right] using (hω_mem i).1
    exact ⟨norm_nonneg _, hxi⟩
  by_contra! hlt
  have hae_lt : ∀ᵐ x ∂(dimCeP.map Prod.fst),
      |kernelRegEstimator dimCeK (dimCeSigma n)
        (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - ‖x‖| < 1 / 1280 :=
    ae_lt_of_essSup_lt hlt (dimCe_isBoundedUnder_err hY_Icc)
  have hzero : (dimCeP.map Prod.fst) {x | ¬(|kernelRegEstimator dimCeK (dimCeSigma n)
      (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - ‖x‖| < 1 / 1280)} = 0 :=
    ae_iff.mp hae_lt
  have hsub_null : B₀ ⊆ {x | ¬(|kernelRegEstimator dimCeK (dimCeSigma n)
      (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - ‖x‖| < 1 / 1280)} :=
    fun x hx ↦ not_lt.mpr (hB₀_ge x hx)
  exact hB₀_pos.ne' (measure_mono_null hsub_null hzero)

/-- Almost surely, the `L^∞(P_X)` error of the Nadaraya–Watson estimator with kernel `dimCeK`
and bandwidth `dimCeSigma n` does not converge to `0`. -/
theorem dimCe_not_tendsto_zero :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ dimCeP),
      ¬ Tendsto (fun n : ℕ ↦
        essSup (fun x ↦
          |kernelRegEstimator dimCeK (dimCeSigma n)
            (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - ‖x‖|)
          (dimCeP.map Prod.fst)) atTop (𝓝 0) := by
  filter_upwards [dimCe_essSup_eventually_ge] with ω hω htend
  have hev_lt := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1280))
  obtain ⟨n, hn_ge, hn_lt⟩ := (hω.and hev_lt).exists
  linarith

/-- **Erratum 1 Counterexample (`theoremdevroye` in `d = 2`)**: `dimCeK`, `dimCeP`, and
`dimCeSigma` satisfy every stated hypothesis of `theoremdevroye` (`IsPaperKernel 2 dimCeK`,
`IsAhlforsRegularDist 2 dimCeP`, `0 < dimCeSigma n`, `dimCeSigma → 0`, and
`n * (dimCeSigma n)^(2*2) / log n → ∞`), yet the uniform `L^∞(P_X)` error stays almost surely
bounded below by `1 / 1280` and fails to converge to `0` almost surely. -/
theorem dimCe_fails_convergence :
    IsPaperKernel 2 dimCeK ∧
    IsAhlforsRegularDist 2 dimCeP ∧
    (∀ n, 0 < dimCeSigma n) ∧
    Tendsto dimCeSigma atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (dimCeSigma n) ^ (2 * 2) / Real.log n) atTop atTop ∧
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ dimCeP),
      ∀ᶠ n : ℕ in atTop,
        (1 / 1280 : ℝ) ≤ essSup (fun x ↦
          |kernelRegEstimator dimCeK (dimCeSigma n)
            (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - ‖x‖|)
          (dimCeP.map Prod.fst)) ∧
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ dimCeP),
      ¬ Tendsto (fun n : ℕ ↦
        essSup (fun x ↦
          |kernelRegEstimator dimCeK (dimCeSigma n)
            (fun i : Fin n ↦ (ω i).1) (fun i : Fin n ↦ (ω i).2) x - ‖x‖|)
          (dimCeP.map Prod.fst)) atTop (𝓝 0)) :=
  ⟨isPaperKernel_dimCeK, isAhlforsRegularDist_dimCeP, dimCeSigma_pos, tendsto_dimCeSigma_zero,
    tendsto_dimCeSigma_bw, dimCe_essSup_eventually_ge, dimCe_not_tendsto_zero⟩

end FailureOfUniformConvergence

end Papers.arxiv_2406_04068
