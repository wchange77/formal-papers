module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import PaperLib.InformationTheory.RateDistortion.GaussianExt
public import Papers.arxiv_2606_12876.GaussianSR

import Papers.arxiv_2606_12876.BallCovering
import Papers.arxiv_2606_12876.GaussianTailBound

/-!
# Operational Successive Refinability of Scalar Gaussian Sources

This module proves Theorem 2 of Liza Babaoglu, Shuangyi Chen, and
Ashish Khisti, *"Multi-Bitwidth Quantization for LLMs Using Additive Codebooks"*,
`arXiv:2606.12876v2`, under standard Lean axioms: every centered scalar Gaussian source
`gaussianReal 0 v` (`v : ℝ≥0`) is operationally `K`-stage and two-stage successively refinable
under squared-error distortion across every antitone positive distortion chain, via additive
Euclidean ball-covering codebooks.

## Main results

- `Papers.arxiv_2606_12876.gaussianReal_isSuccessivelyRefinableAcrossChain_of_antitone`
- `Papers.arxiv_2606_12876.gaussianReal_isVectorSourceSuccessivelyRefinable`
- `Papers.arxiv_2606_12876.gaussianReal_isGeneralSourceSuccessivelyRefinable`
-/

public section

namespace Papers.arxiv_2606_12876

open Filter InformationTheory.RateDistortion MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal Topology

/-! ### Part 1: Measurable Index Selection, Second-Moment Integral, and Scalar RD Helpers -/

private noncomputable def findIdxAux {M : ℕ} {X : Type*} (hM : 0 < M)
    (P : Fin M → X → Prop) (x : X) : ℕ → Fin M
  | 0 => ⟨0, hM⟩
  | k + 1 =>
    let _ := Classical.propDecidable
    if hk : k < M then
      if P ⟨k, hk⟩ x then ⟨k, hk⟩ else findIdxAux hM P x k
    else findIdxAux hM P x k

private lemma measurable_findIdxAux {M : ℕ} {X : Type*} [MeasurableSpace X] (hM : 0 < M)
    (P : Fin M → X → Prop) (hP : ∀ m : Fin M, MeasurableSet {x : X | P m x}) :
    ∀ j : ℕ, Measurable (fun x : X ↦ findIdxAux hM P x j)
  | 0 => measurable_const
  | j + 1 => by
    classical
    simp only [findIdxAux]
    split_ifs with hj
    · exact Measurable.ite (hP ⟨j, hj⟩) measurable_const (measurable_findIdxAux hM P hP j)
    · exact measurable_findIdxAux hM P hP j

private lemma findIdxAux_spec {M : ℕ} {X : Type*} (hM : 0 < M)
    (P : Fin M → X → Prop) (x : X) :
    ∀ j : ℕ, (∃ m : Fin M, m.1 < j ∧ P m x) → P (findIdxAux hM P x j) x
  | 0, ⟨m, hm, _⟩ => absurd hm (Nat.not_lt_zero _)
  | j + 1, ⟨m, hm, hPm⟩ => by
    classical
    simp only [findIdxAux]
    split_ifs with hj hPj
    · exact hPj
    · refine findIdxAux_spec hM P x j ⟨m, ?_, hPm⟩
      have hne : m.1 ≠ j := fun heq ↦ by
        have hfin : (⟨j, hj⟩ : Fin M) = m := Fin.ext heq.symm
        exact hPj (hfin ▸ hPm)
      omega
    · refine findIdxAux_spec hM P x j ⟨m, ?_, hPm⟩
      omega

private lemma lintegral_sq_gaussianReal_zero' (v : ℝ≥0) :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 v = ENNReal.ofReal (v : ℝ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      (by simpa only [id_eq] using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    TauCeti.Probability.integral_sq_gaussianReal]
  simp

/-- Expected per-symbol empirical second moment of `n ≥ 1` i.i.d. centered scalar Gaussians
`gaussianReal 0 v` equals `ENNReal.ofReal v`. -/
theorem lintegral_avg_sq_pi_gaussianReal (v : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ w : Fin n → ℝ, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, (w t) ^ 2)
      ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 v) = ENNReal.ofReal (v : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmeas_term : ∀ t : Fin n,
      Measurable (fun w : Fin n → ℝ ↦ ENNReal.ofReal ((w t) ^ 2)) := fun t ↦
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply t).pow_const 2)
  have hrewrite :
      (fun w : Fin n → ℝ ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, (w t) ^ 2)) =
      fun w ↦ ENNReal.ofReal (n : ℝ)⁻¹ * ∑ t : Fin n, ENNReal.ofReal ((w t) ^ 2) := by
    ext w
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  rw [hrewrite, lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun t _ ↦ hmeas_term t),
    lintegral_finsetSum Finset.univ fun t _ ↦ hmeas_term t]
  have hcoord : ∀ t : Fin n,
      ∫⁻ w : Fin n → ℝ, ENNReal.ofReal ((w t) ^ 2)
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 v) = ENNReal.ofReal (v : ℝ) := fun t ↦ by
    have hmap := lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ 2))
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))
      (measurable_pi_apply t) (μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 v)
    rw [(measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 v) t).map_eq] at hmap
    rw [← hmap, lintegral_sq_gaussianReal_zero']
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
    inv_mul_cancel₀ hn_pos.ne', ENNReal.ofReal_one, one_mul]

private lemma rateDistortionBits_gaussianReal_ne_top (v : ℝ≥0) {D' : ℝ} (hD' : 0 < D') :
    rateDistortionBits (gaussianReal 0 v) (fun w w_hat ↦ (w - w_hat) ^ 2) D' ≠ ⊤ := by
  rw [rateDistortionBits_def, rateDistortion_gaussianReal 0 v hD']
  exact ENNReal.div_ne_top ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne'

private lemma toReal_rateDistortionBits_gaussianReal (v : ℝ≥0) {D' : ℝ} (hD' : 0 < D') :
    (rateDistortionBits (gaussianReal 0 v) (fun w w_hat ↦ (w - w_hat) ^ 2) D').toReal =
      if D' < (v : ℝ) then (2 : ℝ)⁻¹ * Real.logb 2 ((v : ℝ) / D') else 0 := by
  rw [toReal_rateDistortionBits, rateDistortion_gaussianReal 0 v hD',
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (posLog_nonneg _))]
  split_ifs with hlt
  · rw [posLog_of_one_le ((one_le_div hD').mpr hlt.le), Real.logb, mul_div_assoc]
  · rw [posLog_of_le_one (div_nonneg v.coe_nonneg hD'.le) ((div_le_one hD').mpr (not_lt.mp hlt)),
      mul_zero, zero_div]

/-- Along any antitone distortion chain where `rateDistortionBits` is finite, every incremental
stage rate is nonnegative. -/
theorem kStageIncrementalRate_nonneg_of_antitone {W W_hat : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat]
    (μ : Measure W) (d : W → W_hat → ℝ) {K : ℕ} {D : Fin K → ℝ}
    (hD_anti : Antitone D) (hfin : ∀ k : Fin K, rateDistortionBits μ d (D k) ≠ ⊤) (k : Fin K) :
    0 ≤ kStageIncrementalRate (fun D' ↦ (rateDistortionBits μ d D').toReal) D k := by
  rw [kStageIncrementalRate_def]
  split_ifs with hk
  · refine sub_nonneg.mpr (ENNReal.toReal_mono (hfin k) (rateDistortionBits_antitone μ d ?_))
    exact hD_anti (Fin.mk_le_mk.mpr (Nat.sub_le k.1 1))
  · exact ENNReal.toReal_nonneg

/-! ### Part 2: Additive Scalar Ball-Covering `K`-Stage Code Construction -/

private structure ScalarStageCB (n : ℕ) where
  M : ℕ
  hM : 1 ≤ M
  vec : Fin M → (Fin n → ℝ)

private noncomputable def scalarEncReconAux (K n : ℕ) (k₀ : Fin K) (v : ℝ≥0) (δ : ℝ)
    (D : Fin K → ℝ) (cb : Fin K → ScalarStageCB n) : ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, _ => 0
  | j + 1, w =>
    let _ := Classical.propDecidable
    let prev := scalarEncReconAux K n k₀ v δ D cb j w
    if hj : j < K then
      if j < k₀.1 then 0
      else if j = k₀.1 then
        if ∑ t : Fin n, (w t) ^ 2 ≤ (n : ℝ) * ((v : ℝ) + δ) then
          (cb k₀).vec (findIdxAux (Nat.lt_of_lt_of_le Nat.zero_lt_one (cb k₀).hM)
            (fun m x ↦ m.1 ≠ 0 ∧ ∑ t : Fin n, (x t - (cb k₀).vec m t) ^ 2 ≤ (n : ℝ) * D k₀)
            w (cb k₀).M)
        else 0
      else
        let k : Fin K := ⟨j, hj⟩
        if ∑ t : Fin n, (w t) ^ 2 ≤ (n : ℝ) * ((v : ℝ) + δ) then
          let m := findIdxAux (Nat.lt_of_lt_of_le Nat.zero_lt_one (cb k).hM)
            (fun m r ↦ ∑ t : Fin n, (r t - (cb k).vec m t) ^ 2 ≤ (n : ℝ) * D k)
            (fun t ↦ w t - prev t) (cb k).M
          fun t ↦ prev t + (cb k).vec m t
        else 0
    else 0

private lemma measurable_scalarEncReconAux (K n : ℕ) (k₀ : Fin K) (v : ℝ≥0) (δ : ℝ)
    (D : Fin K → ℝ) (cb : Fin K → ScalarStageCB n) :
    ∀ j : ℕ, Measurable (scalarEncReconAux K n k₀ v δ D cb j) := by
  classical
  have hpos : ∀ k : Fin K, 0 < (cb k).M := fun k ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (cb k).hM
  have hTyp_meas :
      MeasurableSet {w : Fin n → ℝ | ∑ t : Fin n, (w t) ^ 2 ≤ (n : ℝ) * ((v : ℝ) + δ)} :=
    measurableSet_le (Finset.measurable_sum _ fun t _ ↦ (measurable_pi_apply t).pow_const 2)
      measurable_const
  have hP₀_meas : ∀ m : Fin (cb k₀).M,
      MeasurableSet {w : Fin n → ℝ |
        m.1 ≠ 0 ∧ ∑ t : Fin n, (w t - (cb k₀).vec m t) ^ 2 ≤ (n : ℝ) * D k₀} := fun m ↦
    (MeasurableSet.const _).inter (measurableSet_le
      (Finset.measurable_sum _ fun t _ ↦ ((measurable_pi_apply t).sub measurable_const).pow_const 2)
      measurable_const)
  intro j
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have hfun : scalarEncReconAux K n k₀ v δ D cb (j + 1) = fun w ↦
        if hj : j < K then
          if j < k₀.1 then 0
          else if j = k₀.1 then
            if ∑ t : Fin n, (w t) ^ 2 ≤ (n : ℝ) * ((v : ℝ) + δ) then
              (cb k₀).vec (findIdxAux (hpos k₀)
                (fun m x ↦ m.1 ≠ 0 ∧ ∑ t : Fin n, (x t - (cb k₀).vec m t) ^ 2 ≤ (n : ℝ) * D k₀)
                w (cb k₀).M)
            else 0
          else
            let k : Fin K := ⟨j, hj⟩
            if ∑ t : Fin n, (w t) ^ 2 ≤ (n : ℝ) * ((v : ℝ) + δ) then
              let m := findIdxAux (hpos k)
                (fun m r ↦ ∑ t : Fin n, (r t - (cb k).vec m t) ^ 2 ≤ (n : ℝ) * D k)
                (fun t ↦ w t - scalarEncReconAux K n k₀ v δ D cb j w t) (cb k).M
              fun t ↦ scalarEncReconAux K n k₀ v δ D cb j w t + (cb k).vec m t
            else 0
        else 0 := by
      ext w t
      rw [scalarEncReconAux]
      dsimp only
      split_ifs <;> rfl
    rw [hfun]
    split_ifs with hj hlt hj0
    · exact measurable_const
    · exact Measurable.ite hTyp_meas
        ((measurable_of_countable (cb k₀).vec).comp
          (measurable_findIdxAux (hpos k₀) _ hP₀_meas (cb k₀).M))
        measurable_const
    · let k : Fin K := ⟨j, hj⟩
      have hP_meas : ∀ m : Fin (cb k).M,
          MeasurableSet {r : Fin n → ℝ |
            ∑ t : Fin n, (r t - (cb k).vec m t) ^ 2 ≤ (n : ℝ) * D k} := fun m ↦
        measurableSet_le (Finset.measurable_sum _ fun t _ ↦
          ((measurable_pi_apply t).sub measurable_const).pow_const 2) measurable_const
      have hres : Measurable (fun w : Fin n → ℝ ↦
          fun t : Fin n ↦ w t - scalarEncReconAux K n k₀ v δ D cb j w t) :=
        measurable_pi_iff.mpr fun t ↦
          (measurable_pi_apply t).sub ((measurable_pi_apply t).comp ih)
      have hidx : Measurable (fun w : Fin n → ℝ ↦
          findIdxAux (hpos k)
            (fun m r ↦ ∑ t : Fin n, (r t - (cb k).vec m t) ^ 2 ≤ (n : ℝ) * D k)
            (fun t ↦ w t - scalarEncReconAux K n k₀ v δ D cb j w t) (cb k).M) :=
        (measurable_findIdxAux (hpos k) _ hP_meas (cb k).M).comp hres
      refine Measurable.ite hTyp_meas ?_ measurable_const
      exact measurable_pi_iff.mpr fun t ↦ ((measurable_pi_apply t).comp ih).add
        ((measurable_pi_apply t).comp ((measurable_of_countable (cb k).vec).comp hidx))
    · exact measurable_const

private noncomputable def buildScalarCode (K n : ℕ) (k₀ : Fin K) (v : ℝ≥0) (δ : ℝ)
    (D : Fin K → ℝ) (cb : Fin K → ScalarStageCB n) :
    KStageBlockCode ℝ ℝ K n (fun k ↦ (cb k).M) where
  encode := fun k w ↦
    let _ := Classical.propDecidable
    let hpos := Nat.lt_of_lt_of_le Nat.zero_lt_one (cb k).hM
    if k.1 < k₀.1 then ⟨0, hpos⟩
    else if hk0 : k = k₀ then
      hk0 ▸ (if ∑ t : Fin n, (w t) ^ 2 ≤ (n : ℝ) * ((v : ℝ) + δ) then
        findIdxAux (Nat.lt_of_lt_of_le Nat.zero_lt_one (cb k₀).hM)
          (fun m x ↦ m.1 ≠ 0 ∧ ∑ t : Fin n, (x t - (cb k₀).vec m t) ^ 2 ≤ (n : ℝ) * D k₀)
          w (cb k₀).M
      else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (cb k₀).hM⟩)
    else
      findIdxAux hpos
        (fun m r ↦ ∑ t : Fin n, (r t - (cb k).vec m t) ^ 2 ≤ (n : ℝ) * D k)
        (fun t ↦ w t - scalarEncReconAux K n k₀ v δ D cb k.1 w t) (cb k).M
  measurable_encode := fun k ↦ by
    classical
    have hpos : ∀ j : Fin K, 0 < (cb j).M := fun j ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (cb j).hM
    have hTyp_meas :
        MeasurableSet {w : Fin n → ℝ | ∑ t : Fin n, (w t) ^ 2 ≤ (n : ℝ) * ((v : ℝ) + δ)} :=
      measurableSet_le (Finset.measurable_sum _ fun t _ ↦ (measurable_pi_apply t).pow_const 2)
        measurable_const
    split_ifs with hlt hk0
    · exact measurable_const
    · subst hk0
      have hP₀_meas : ∀ m : Fin (cb k).M,
          MeasurableSet {w : Fin n → ℝ |
            m.1 ≠ 0 ∧ ∑ t : Fin n, (w t - (cb k).vec m t) ^ 2 ≤ (n : ℝ) * D k} := fun m ↦
        (MeasurableSet.const _).inter (measurableSet_le
          (Finset.measurable_sum _ fun t _ ↦
            ((measurable_pi_apply t).sub measurable_const).pow_const 2)
          measurable_const)
      exact Measurable.ite hTyp_meas
        (measurable_findIdxAux (hpos k) _ hP₀_meas (cb k).M) measurable_const
    · have hP_meas : ∀ m : Fin (cb k).M,
          MeasurableSet {r : Fin n → ℝ |
            ∑ t : Fin n, (r t - (cb k).vec m t) ^ 2 ≤ (n : ℝ) * D k} := fun m ↦
        measurableSet_le (Finset.measurable_sum _ fun t _ ↦
          ((measurable_pi_apply t).sub measurable_const).pow_const 2) measurable_const
      have hres : Measurable (fun w : Fin n → ℝ ↦
          fun t : Fin n ↦ w t - scalarEncReconAux K n k₀ v δ D cb k.1 w t) :=
        measurable_pi_iff.mpr fun t ↦
          (measurable_pi_apply t).sub
            ((measurable_pi_apply t).comp (measurable_scalarEncReconAux K n k₀ v δ D cb k.1))
      exact (measurable_findIdxAux (hpos k) _ hP_meas (cb k).M).comp hres
  decode := fun k idx ↦
    if hk : k₀ ≤ k then
      if (idx ⟨k₀, hk⟩).1 = 0 then 0
      else fun t ↦
        ∑ j : {j : Fin K // j ≤ k}, if k₀ ≤ j.1 then (cb j.1).vec (idx j) t else 0
    else 0

private lemma buildScalarCode_spec (K n : ℕ) (k₀ : Fin K) (v : ℝ≥0) (δ : ℝ)
    (D : Fin K → ℝ) (cb : Fin K → ScalarStageCB n)
    (hcov₀ : ∀ w : Fin n → ℝ, ∑ t : Fin n, (w t) ^ 2 ≤ (n : ℝ) * ((v : ℝ) + δ) →
      ∃ m : Fin (cb k₀).M, m.1 ≠ 0 ∧ ∑ t : Fin n, (w t - (cb k₀).vec m t) ^ 2 ≤ (n : ℝ) * D k₀)
    (hcov_step : ∀ k : Fin K, k₀ < k →
      let k' : Fin K := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
      ∀ r : Fin n → ℝ, ∑ t : Fin n, (r t) ^ 2 ≤ (n : ℝ) * D k' →
        ∃ m : Fin (cb k).M, ∑ t : Fin n, (r t - (cb k).vec m t) ^ 2 ≤ (n : ℝ) * D k)
    (w : Fin n → ℝ) :
    (∀ k : Fin K, k < k₀ → (buildScalarCode K n k₀ v δ D cb).reconstruct k w = 0) ∧
    (¬ (∑ t : Fin n, (w t) ^ 2 ≤ (n : ℝ) * ((v : ℝ) + δ)) →
      ∀ k : Fin K, (buildScalarCode K n k₀ v δ D cb).reconstruct k w = 0) ∧
    (∑ t : Fin n, (w t) ^ 2 ≤ (n : ℝ) * ((v : ℝ) + δ) →
      ∀ k : Fin K, k₀ ≤ k →
        ∑ t : Fin n, (w t - (buildScalarCode K n k₀ v δ D cb).reconstruct k w t) ^ 2 ≤
          (n : ℝ) * D k) := by
  classical
  have hpos : ∀ k : Fin K, 0 < (cb k).M := fun k ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (cb k).hM
  let c := buildScalarCode K n k₀ v δ D cb
  let P₀ : Fin (cb k₀).M → (Fin n → ℝ) → Prop := fun m x ↦
    m.1 ≠ 0 ∧ ∑ t : Fin n, (x t - (cb k₀).vec m t) ^ 2 ≤ (n : ℝ) * D k₀
  have hlt_zero : ∀ k : Fin K, k < k₀ → c.reconstruct k w = 0 := fun k hk ↦ by
    ext t
    rw [KStageBlockCode.reconstruct_apply]
    change (if h : k₀ ≤ k then _ else (0 : Fin n → ℝ)) t = 0
    rw [dite_eq_right (not_le.mpr hk)]; rfl
  refine ⟨hlt_zero, ?_, ?_⟩
  · intro hnot k
    by_cases hk : k₀ ≤ k
    · ext t
      rw [KStageBlockCode.reconstruct_apply]
      change (if h : k₀ ≤ k then if (c.encode k₀ w).1 = 0 then (0 : Fin n → ℝ) else _ else 0) t = 0
      rw [dite_eq_left hk]
      have henc0 : (c.encode k₀ w).1 = 0 := by
        dsimp only [c, buildScalarCode]
        simp [hnot]
      rw [ite_eq_left henc0]; rfl
    · exact hlt_zero k (not_le.mp hk)
  · intro htyp
    have hm₀ : P₀ (findIdxAux (hpos k₀) P₀ w (cb k₀).M) w := by
      obtain ⟨m, hm1, hm2⟩ := hcov₀ w htyp
      exact findIdxAux_spec (hpos k₀) P₀ w (cb k₀).M ⟨m, m.2, hm1, hm2⟩
    have henc_k0 : c.encode k₀ w = findIdxAux (hpos k₀) P₀ w (cb k₀).M := by
      dsimp only [c, buildScalarCode]
      simp [P₀, htyp]
    have hrec_eq : ∀ (j : ℕ) (hj : j < K), k₀.1 ≤ j →
        c.reconstruct ⟨j, hj⟩ w =
          (fun t ↦ ∑ m : {m : Fin K // m ≤ ⟨j, hj⟩},
            if k₀ ≤ m.1 then (cb m.1).vec (c.encode m.1 w) t else 0) := fun j hj hj0 ↦ by
      ext t
      rw [KStageBlockCode.reconstruct_apply]
      change (if h : k₀ ≤ ⟨j, hj⟩ then
        if (c.encode k₀ w).1 = 0 then (0 : Fin n → ℝ)
        else fun t ↦ ∑ m : {m : Fin K // m ≤ ⟨j, hj⟩},
          if k₀ ≤ m.1 then (cb m.1).vec (c.encode m.1 w) t else 0
        else 0) t = _
      rw [dite_eq_left (Fin.mk_le_mk.mpr hj0),
        ite_eq_right (by rw [henc_k0]; exact hm₀.1)]
    have henc_gt : ∀ (j : ℕ) (hj : j < K), k₀.1 < j →
        c.encode ⟨j, hj⟩ w = findIdxAux (hpos ⟨j, hj⟩)
          (fun m r ↦ ∑ t : Fin n, (r t - (cb ⟨j, hj⟩).vec m t) ^ 2 ≤ (n : ℝ) * D ⟨j, hj⟩)
          (fun t ↦ w t - scalarEncReconAux K n k₀ v δ D cb j w t) (cb ⟨j, hj⟩).M := by
      intro j hj hgt
      have hne : (⟨j, hj⟩ : Fin K) ≠ k₀ := fun h ↦ by
        have hv : j = k₀.1 := congrArg Fin.val h
        omega
      dsimp only [c, buildScalarCode]
      rw [ite_eq_right (not_lt.mpr hgt.le), dite_eq_right hne]
    suffices hmain : ∀ (j : ℕ) (hj : j < K), k₀.1 ≤ j →
        c.reconstruct ⟨j, hj⟩ w = scalarEncReconAux K n k₀ v δ D cb (j + 1) w ∧
        ∑ t : Fin n, (w t - scalarEncReconAux K n k₀ v δ D cb (j + 1) w t) ^ 2 ≤
          (n : ℝ) * D ⟨j, hj⟩ by
      intro k hk
      obtain ⟨heq, hle⟩ := hmain k.1 k.2 (Fin.le_iff_val_le_val.mp hk)
      have hrec : (buildScalarCode K n k₀ v δ D cb).reconstruct k w =
          scalarEncReconAux K n k₀ v δ D cb (k.1 + 1) w := by
        simpa only [c, Fin.eta] using heq
      rw [hrec]
      simpa only [Fin.eta] using hle
    intro j
    induction j with
    | zero =>
      intro hj hj0
      have hk0_zero : k₀ = ⟨0, hj⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj0)
      have hrec1 : scalarEncReconAux K n k₀ v δ D cb (0 + 1) w =
          (cb k₀).vec (findIdxAux (hpos k₀) P₀ w (cb k₀).M) := by
        rw [scalarEncReconAux]
        rw [dite_eq_left hj, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left htyp]
      refine ⟨?_, ?_⟩
      · rw [hrec_eq 0 hj hj0, hrec1]
        ext t
        have hsub : (Finset.univ : Finset {m : Fin K // m ≤ ⟨0, hj⟩}) =
            {⟨⟨0, hj⟩, le_rfl⟩} := by
          ext ⟨m, hm⟩
          simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, Fin.ext_iff,
            true_iff]
          exact Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp hm)
        rw [hsub, Finset.sum_singleton, ite_eq_left (by rw [hk0_zero]), ← hk0_zero, henc_k0]
      · rw [hrec1, ← hk0_zero]; exact hm₀.2
    | succ j ih =>
      intro hj hj0
      by_cases hj_eq : j + 1 = k₀.1
      · have hk0_eq : k₀ = ⟨j + 1, hj⟩ := Fin.ext hj_eq.symm
        have hrec_s : scalarEncReconAux K n k₀ v δ D cb (j + 1 + 1) w =
            (cb k₀).vec (findIdxAux (hpos k₀) P₀ w (cb k₀).M) := by
          rw [scalarEncReconAux]
          rw [dite_eq_left hj, ite_eq_right (by omega), ite_eq_left hj_eq, ite_eq_left htyp]
        refine ⟨?_, ?_⟩
        · rw [hrec_eq (j + 1) hj hj0, hrec_s]
          ext t
          rw [Finset.sum_eq_single ⟨k₀, hk0_eq.le⟩]
          · rw [ite_eq_left le_rfl, henc_k0]
          · intro b _ hb
            have hlt : b.1 < k₀ :=
              lt_of_le_of_ne (b.2.trans hk0_eq.symm.le) (fun h ↦ hb (Subtype.ext h))
            rw [ite_eq_right (not_le.mpr hlt)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [hrec_s, ← hk0_eq]; exact hm₀.2
      · have hk0_le_j : k₀.1 ≤ j := by omega
        have hj' : j < K := Nat.lt_of_succ_lt hj
        obtain ⟨ih_eq, ih_le⟩ := ih hj' hk0_le_j
        have hgt : k₀.1 < j + 1 := by omega
        have hrec_s : scalarEncReconAux K n k₀ v δ D cb (j + 1 + 1) w = fun t ↦
            scalarEncReconAux K n k₀ v δ D cb (j + 1) w t +
              (cb ⟨j + 1, hj⟩).vec (c.encode ⟨j + 1, hj⟩ w) t := by
          ext t
          rw [scalarEncReconAux]
          dsimp only
          rw [dite_eq_left hj, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left htyp,
            henc_gt (j + 1) hj hgt]
        refine ⟨?_, ?_⟩
        · rw [hrec_eq (j + 1) hj hj0, hrec_s]
          ext t
          have htop : (⟨⟨j + 1, hj⟩, le_rfl⟩ : {m : Fin K // m ≤ ⟨j + 1, hj⟩}) ∈ Finset.univ :=
            Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ htop, ite_eq_left (Fin.mk_le_mk.mpr hj0), add_comm]
          congr 1
          rw [← ih_eq, hrec_eq j hj' hk0_le_j]
          symm
          refine Finset.sum_bij
            (fun (m : {m : Fin K // m ≤ ⟨j, hj'⟩}) _ ↦
              (⟨m.1, m.2.trans (Fin.mk_le_mk.mpr (Nat.le_succ j))⟩ :
                {m : Fin K // m ≤ ⟨j + 1, hj⟩}))
            (fun m _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
              have hval : m.1.1 = j + 1 := congrArg (fun x ↦ x.1.1) h
              have hmle : m.1.1 ≤ j := Fin.le_iff_val_le_val.mp m.2
              omega, Finset.mem_univ _⟩)
            (fun m₁ _ m₂ _ h ↦ Subtype.ext (congrArg (fun x : {m : Fin K // m ≤
              ⟨j + 1, hj⟩} ↦ x.1) h))
            (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
          have hne := (Finset.mem_erase.mp hb).1
          have hb_le : b.1.1 ≤ j := by
            have h1 : b.1.1 ≤ j + 1 := Fin.le_iff_val_le_val.mp b.2
            have h2 : b.1.1 ≠ j + 1 := fun heq ↦ hne (Subtype.ext (Fin.ext heq))
            omega
          exact ⟨⟨b.1, Fin.mk_le_mk.mpr hb_le⟩, Finset.mem_univ _, rfl⟩
        · have hstep := hcov_step ⟨j + 1, hj⟩ (Fin.mk_lt_mk.mpr hgt)
            (fun t ↦ w t - scalarEncReconAux K n k₀ v δ D cb (j + 1) w t) (by simpa using ih_le)
          obtain ⟨m, hm⟩ := hstep
          have hspec := findIdxAux_spec (hpos ⟨j + 1, hj⟩)
            (fun m r ↦ ∑ t : Fin n, (r t - (cb ⟨j + 1, hj⟩).vec m t) ^ 2 ≤ (n : ℝ) * D ⟨j + 1, hj⟩)
            (fun t ↦ w t - scalarEncReconAux K n k₀ v δ D cb (j + 1) w t)
            (cb ⟨j + 1, hj⟩).M ⟨m, m.2, hm⟩
          rw [← henc_gt (j + 1) hj hgt] at hspec
          convert hspec using 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [hrec_s]; ring

/-- **Scalar Gaussian operational `K`-stage successive refinability** (Theorem 2), stated for
any antitone positive distortion chain `D : Fin K → ℝ`. -/
theorem gaussianReal_isSuccessivelyRefinableAcrossChain_of_antitone (v : ℝ≥0) {K : ℕ}
    {D : Fin K → ℝ} (hD_anti : Antitone D) (hD_pos : ∀ k : Fin K, 0 < D k) :
    IsSuccessivelyRefinableAcrossChain (gaussianReal 0 v) (fun w w_hat ↦ (w - w_hat) ^ 2) D := by
  classical
  rw [isSuccessivelyRefinableAcrossChain_iff]
  have hfin : ∀ k : Fin K,
      rateDistortionBits (gaussianReal 0 v) (fun w w_hat ↦ (w - w_hat) ^ 2) (D k) ≠ ⊤ :=
    fun k ↦ rateDistortionBits_gaussianReal_ne_top v (hD_pos k)
  refine ⟨hfin, fun ε hε ↦ ?_⟩
  let R : ℝ → ℝ := fun D' ↦
    (rateDistortionBits (gaussianReal 0 v) (fun w w_hat ↦ (w - w_hat) ^ 2) D').toReal
  have hR_inc_nonneg : ∀ k : Fin K, 0 ≤ kStageIncrementalRate R D k :=
    kStageIncrementalRate_nonneg_of_antitone _ _ hD_anti hfin
  by_cases hact : ∃ k : Fin K, D k < (v : ℝ)
  · have hex_nat : ∃ m : ℕ, ∃ hm : m < K, D ⟨m, hm⟩ < (v : ℝ) := by
      rcases hact with ⟨k, hk⟩; exact ⟨k.1, k.2, hk⟩
    let m₀ : ℕ := Nat.find hex_nat
    have hm₀_spec := Nat.find_spec hex_nat
    let k₀ : Fin K := ⟨m₀, hm₀_spec.1⟩
    have hk₀_lt : D k₀ < (v : ℝ) := hm₀_spec.2
    have hk₀_min : ∀ j : Fin K, j < k₀ → (v : ℝ) ≤ D j := fun j hj ↦ by
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex_nat (Fin.lt_def.mp hj) ⟨j.2, hlt⟩
    have hv_pos : (0 : ℝ) < (v : ℝ) := lt_trans (hD_pos k₀) hk₀_lt
    let δ : ℝ := (v : ℝ) * ((2 : ℝ) ^ (ε k₀ / 2) - 1)
    have hδ_pos : 0 < δ :=
      mul_pos hv_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith [hε k₀])))
    have hvδ_eq : (v : ℝ) + δ = (v : ℝ) * (2 : ℝ) ^ (ε k₀ / 2) := by dsimp only [δ]; ring
    have hR_k0 : kStageIncrementalRate R D k₀ = (2 : ℝ)⁻¹ * Real.logb 2 ((v : ℝ) / D k₀) := by
      rw [kStageIncrementalRate_def]
      split_ifs with hk
      · have hprev_lt : (⟨k₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₀.2⟩ : Fin K) < k₀ := by
          rw [Fin.lt_def]; dsimp only; omega
        have hprev_ge : (v : ℝ) ≤ D ⟨k₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₀.2⟩ :=
          hk₀_min _ hprev_lt
        rw [show R (D k₀) = (2 : ℝ)⁻¹ * Real.logb 2 ((v : ℝ) / D k₀) by
            dsimp only [R]; rw [toReal_rateDistortionBits_gaussianReal v (hD_pos k₀),
              ite_eq_left hk₀_lt],
          show R (D ⟨k₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₀.2⟩) = 0 by
            dsimp only [R]; rw [toReal_rateDistortionBits_gaussianReal v (hD_pos _),
              ite_eq_right (not_lt.mpr hprev_ge)],
          sub_zero]
      · dsimp only [R]; rw [toReal_rateDistortionBits_gaussianReal v (hD_pos k₀),
        ite_eq_left hk₀_lt]
    have hrate_k0 :
        (2 : ℝ)⁻¹ * Real.logb 2 (((v : ℝ) + δ) / D k₀) + ε k₀ / 4 =
          kStageIncrementalRate R D k₀ + ε k₀ / 2 := by
      rw [hvδ_eq, mul_div_right_comm,
        Real.logb_mul (div_pos hv_pos (hD_pos k₀)).ne' (Real.rpow_pos_of_pos two_pos _).ne',
        Real.logb_rpow (by norm_num) (by norm_num), hR_k0]
      ring
    have hev_stage : ∀ k : Fin K, ∀ᶠ n : ℕ in Filter.atTop,
        ∃ cb : ScalarStageCB n,
          (cb.M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (kStageIncrementalRate R D k + ε k)) ∧
          (k = k₀ → ∀ w : Fin n → ℝ, ∑ t : Fin n, (w t) ^ 2 ≤ (n : ℝ) * ((v : ℝ) + δ) →
            ∃ m : Fin cb.M, m.1 ≠ 0 ∧ ∑ t : Fin n, (w t - cb.vec m t) ^ 2 ≤ (n : ℝ) * D k₀) ∧
          (∀ hk : k₀ < k,
            let k' : Fin K := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
            ∀ r : Fin n → ℝ, ∑ t : Fin n, (r t) ^ 2 ≤ (n : ℝ) * D k' →
              ∃ m : Fin cb.M, ∑ t : Fin n, (r t - cb.vec m t) ^ 2 ≤ (n : ℝ) * D k) := fun k ↦ by
      by_cases hk_eq : k = k₀
      · subst k
        have hcov := eventually_exists_sq_ball_covering_pi (hD_pos k₀)
          (lt_trans hk₀_lt (by linarith : (v : ℝ) < (v : ℝ) + δ))
          (by linarith [hε k₀] : 0 < ε k₀ / 4)
        filter_upwards [hcov, Filter.eventually_ge_atTop (Nat.ceil (2 / ε k₀))] with n hcn hn_ge
        rcases hcn with ⟨M_cov, C_cov, hM1, hMle, hcov_ball⟩
        refine ⟨⟨M_cov +
          1, by omega, Fin.cases 0 C_cov⟩, ?_, ?_, fun hlt ↦ absurd hlt (lt_irrefl _)⟩
        · have hn_eps : (1 : ℝ) ≤ (n : ℝ) * (ε k₀ / 2) := by
            have h1 : 2 / ε k₀ ≤ (n : ℝ) := (Nat.le_ceil (2 / ε k₀)).trans (Nat.cast_le.mpr hn_ge)
            have h2 := mul_le_mul_of_nonneg_right h1 (by linarith [hε k₀] : 0 ≤ ε k₀ / 2)
            rwa [show 2 / ε k₀ * (ε k₀ / 2) = 1 by field_simp [(hε k₀).ne']] at h2
          calc
            ((M_cov + 1 : ℕ) : ℝ) = (M_cov : ℝ) + 1 := by push_cast; rfl
            _ ≤ 2 * (M_cov : ℝ) := by linarith [show (1 : ℝ) ≤ (M_cov : ℝ) by exact_mod_cast hM1]
            _ = (2 : ℝ) ^ (1 : ℝ) * (M_cov : ℝ) := by rw [Real.rpow_one]
            _ ≤ (2 : ℝ) ^ ((n : ℝ) * (ε k₀ / 2)) *
                (2 : ℝ) ^ ((n : ℝ) * (kStageIncrementalRate R D k₀ + ε k₀ / 2)) :=
                  mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hn_eps)
                    (hrate_k0 ▸ hMle) (Nat.cast_nonneg _) (by positivity)
            _ = (2 : ℝ) ^ ((n : ℝ) * (kStageIncrementalRate R D k₀ + ε k₀)) := by
                  rw [← Real.rpow_add two_pos]; congr 1; ring
        · intro _ w hw
          obtain ⟨m, hm⟩ := hcov_ball w hw
          exact ⟨m.succ, Nat.succ_ne_zero m.1, by simpa using hm⟩
      · by_cases hk_gt : k₀ < k
        · let k' : Fin K := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
          have hk0_lt_val : k₀.1 < k.1 := Fin.lt_def.mp hk_gt
          have hk'_le : k₀ ≤ k' := Fin.le_iff_val_le_val.mpr (by dsimp only [k']; omega)
          have hDk_le : D k ≤ D k' := hD_anti (Fin.mk_le_mk.mpr (Nat.sub_le k.1 1))
          by_cases hstrict : D k < D k'
          · have hR_k : kStageIncrementalRate R D k = (2 : ℝ)⁻¹ * Real.logb 2 (D k' / D k) := by
              have hk_pos : 0 < k.1 := by omega
              have hDk_lt : D k < (v : ℝ) := (hD_anti hk_gt.le).trans_lt hk₀_lt
              have hDk'_lt : D k' < (v : ℝ) := (hD_anti hk'_le).trans_lt hk₀_lt
              rw [kStageIncrementalRate_of_pos R D hk_pos,
                show R (D k) = (2 : ℝ)⁻¹ * Real.logb 2 ((v : ℝ) / D k) by
                  dsimp only [R]; rw [toReal_rateDistortionBits_gaussianReal v (hD_pos k),
                    ite_eq_left hDk_lt],
                show R (D k') = (2 : ℝ)⁻¹ * Real.logb 2 ((v : ℝ) / D k') by
                  dsimp only [R]; rw [toReal_rateDistortionBits_gaussianReal v (hD_pos k'),
                    ite_eq_left hDk'_lt],
                ← mul_sub, ← Real.logb_div (div_pos hv_pos (hD_pos k)).ne'
                  (div_pos hv_pos (hD_pos k')).ne',
                show (v : ℝ) / D k / ((v : ℝ) / D k') = D k' / D k by
                  field_simp [hv_pos.ne', (hD_pos k).ne', (hD_pos k').ne']]
            filter_upwards [eventually_exists_sq_ball_covering_pi (hD_pos k) hstrict (hε k)]
              with n ⟨M_cov, C_cov, hM1, hMle, hcov_ball⟩
            refine ⟨⟨M_cov, hM1, C_cov⟩, hR_k ▸ hMle, fun h ↦ absurd h hk_eq, fun _ r hr ↦
              hcov_ball r hr⟩
          · have hDeq : D k = D k' := le_antisymm hDk_le (not_lt.mp hstrict)
            filter_upwards with n
            refine ⟨⟨1, le_rfl, fun _ _ ↦ 0⟩, ?_, fun h ↦ absurd h hk_eq, fun _ r hr ↦
              ⟨0, by simpa [hDeq] using hr⟩⟩
            simpa using Real.one_le_rpow (by norm_num)
              (mul_nonneg (Nat.cast_nonneg n) (add_nonneg (hR_inc_nonneg k) (hε k).le))
        · filter_upwards with n
          refine ⟨⟨1, le_rfl, fun _ _ ↦ 0⟩, ?_, fun h ↦ absurd h hk_eq, fun h ↦ absurd h hk_gt⟩
          simpa using Real.one_le_rpow (by norm_num)
            (mul_nonneg (Nat.cast_nonneg n) (add_nonneg (hR_inc_nonneg k) (hε k).le))
    have hev_all := Filter.eventually_all.mpr hev_stage
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_all.and (Filter.eventually_ge_atTop 1))
    let trivCB : ∀ n, Fin K → ScalarStageCB n := fun _ _ ↦ ⟨1, le_rfl, fun _ _ ↦ 0⟩
    let cbAt : ∀ n, Fin K → ScalarStageCB n := fun n k ↦
      if hn : N₀ ≤ n then Classical.choose ((hN₀ n hn).1 k) else trivCB n k
    let M : ℕ → Fin K → ℕ := fun n k ↦ (cbAt n k).M
    let c : ∀ n, KStageBlockCode ℝ ℝ K n (M n) := fun n ↦
      if hn : N₀ ≤ n then buildScalarCode K n k₀ v δ D (cbAt n)
      else
        { encode := fun k _ ↦ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (cbAt n k).hM⟩
          measurable_encode := fun _ ↦ measurable_const
          decode := fun _ _ _ ↦ 0 }
    have hspec_at : ∀ n (hn : N₀ ≤ n) (w : Fin n → ℝ),
        (∀ k : Fin K, k < k₀ → (buildScalarCode K n k₀ v δ D (cbAt n)).reconstruct k w = 0) ∧
        (¬ (∑ t : Fin n, (w t) ^ 2 ≤ (n : ℝ) * ((v : ℝ) + δ)) →
          ∀ k : Fin K, (buildScalarCode K n k₀ v δ D (cbAt n)).reconstruct k w = 0) ∧
        (∑ t : Fin n, (w t) ^ 2 ≤ (n : ℝ) * ((v : ℝ) + δ) →
          ∀ k : Fin K, k₀ ≤ k →
            ∑ t : Fin n, (w t - (buildScalarCode K n k₀ v δ D (cbAt n)).reconstruct k w t) ^ 2 ≤
              (n : ℝ) * D k) := fun n hn w ↦ by
      have hcb_eq : cbAt n = fun j ↦ Classical.choose ((hN₀ n hn).1 j) :=
        funext fun j ↦ by simp only [cbAt, dite_eq_left hn]
      rw [hcb_eq]
      exact buildScalarCode_spec K n k₀ v δ D (fun j ↦ Classical.choose ((hN₀ n hn).1 j))
        ((Classical.choose_spec ((hN₀ n hn).1 k₀)).2.1 rfl)
        (fun j hj ↦ (Classical.choose_spec ((hN₀ n hn).1 j)).2.2 hj) w
    refine ⟨M, c, fun n _ k ↦ (cbAt n k).hM, fun n _ k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hn : N₀ ≤ n
      · simpa only [M, cbAt, dite_eq_left hn] using (Classical.choose_spec ((hN₀ n hn).1 k)).1
      · simp only [M, cbAt, dite_eq_right hn, trivCB, Nat.cast_one]
        exact Real.one_le_rpow (by norm_num)
          (mul_nonneg (Nat.cast_nonneg n) (add_nonneg (hR_inc_nonneg k) (hε k).le))
    · by_cases hk : k₀ ≤ k
      · let tail : ℕ → ℝ≥0∞ := fun n ↦
          ∫⁻ w : Fin n → ℝ,
            Set.indicator {w : Fin n → ℝ | (n : ℝ) * ((v : ℝ) + δ) < ∑ t : Fin n, (w t) ^ 2}
              (fun w ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, (w t) ^ 2)) w
            ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 v)
        have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
            kStageBlockDistortion (gaussianReal 0 v) (fun w w_hat ↦ (w - w_hat) ^ 2) (c n) k ≤
              ENNReal.ofReal (D k) + tail n := by
          filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
          have hn1 : 1 ≤ n := (hN₀ n hn).2
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hpt : ∀ w : Fin n → ℝ,
              ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, (w t - (c n).reconstruct k w t) ^ 2) ≤
                ENNReal.ofReal (D k) +
                  Set.indicator {w : Fin n → ℝ | (n : ℝ) * ((v : ℝ) + δ) < ∑ t : Fin n, (w t) ^ 2}
                    (fun w ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, (w t) ^ 2)) w := fun w ↦ by
            by_cases hw : ∑ t : Fin n, (w t) ^ 2 ≤ (n : ℝ) * ((v : ℝ) + δ)
            · have hbd := (hspec_at n hn w).2.2 hw k hk
              have hbd' : (n : ℝ)⁻¹ * ∑ t : Fin n, (w t - (c n).reconstruct k w t) ^ 2 ≤ D k := by
                have hrec : (c n).reconstruct k w =
                    (buildScalarCode K n k₀ v δ D (cbAt n)).reconstruct k w := by
                  simp only [c, dite_eq_left hn]
                rw [hrec]
                exact (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hn_pos.le)).trans_eq
                  (by field_simp [hn_pos.ne'])
              exact (ENNReal.ofReal_le_ofReal hbd').trans le_self_add
            · have hrec : (c n).reconstruct k w = 0 := by
                simpa only [c, dite_eq_left hn] using (hspec_at n hn w).2.1 hw k
              rw [hrec, Set.indicator_of_mem (not_le.mp hw)]
              simp only [Pi.zero_apply, sub_zero]
              exact le_add_self
          rw [kStageBlockDistortion_def]
          refine (lintegral_mono hpt).trans_eq ?_
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        have htend : Filter.Tendsto (fun n ↦ ENNReal.ofReal (D k) + tail n)
            Filter.atTop (nhds (ENNReal.ofReal (D k))) := by
          simpa only [add_zero] using
            (tendsto_const_nhds.add (tendsto_lintegral_gaussian_sq_avg_tail v hδ_pos))
        exact (Filter.limsup_le_limsup hle_ev).trans_eq htend.limsup_eq
      · have hDk_ge : (v : ℝ) ≤ D k := hk₀_min k (not_le.mp hk)
        have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
            kStageBlockDistortion (gaussianReal 0 v) (fun w w_hat ↦ (w - w_hat) ^ 2) (c n) k ≤
              ENNReal.ofReal (D k) := by
          filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
          have hn1 : 1 ≤ n := (hN₀ n hn).2
          have hzero : ∀ w : Fin n → ℝ, (c n).reconstruct k w = 0 := fun w ↦ by
            simpa only [c, dite_eq_left hn] using (hspec_at n hn w).1 k (not_le.mp hk)
          rw [kStageBlockDistortion_def]
          simp only [hzero, Pi.zero_apply, sub_zero]
          rw [lintegral_avg_sq_pi_gaussianReal v hn1]
          exact ENNReal.ofReal_le_ofReal hDk_ge
        exact (Filter.limsup_le_limsup hle_ev).trans_eq (Filter.limsup_const (ENNReal.ofReal (D k)))
  · push Not at hact
    let c₀ : ∀ n, KStageBlockCode ℝ ℝ K n (fun _ ↦ 1) := fun _ ↦
      { encode := fun _ _ ↦ 0
        measurable_encode := fun _ ↦ measurable_const
        decode := fun _ _ _ ↦ 0 }
    refine ⟨fun _ _ ↦ 1, c₀, fun _ _ _ ↦ le_rfl, fun n _ k ↦ ?_, fun k ↦ ?_⟩
    · simp only [Nat.cast_one]
      exact Real.one_le_rpow (by norm_num)
        (mul_nonneg (Nat.cast_nonneg n) (add_nonneg (hR_inc_nonneg k) (hε k).le))
    · have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
          kStageBlockDistortion (gaussianReal 0 v) (fun w w_hat ↦ (w - w_hat) ^ 2) (c₀ n) k ≤
            ENNReal.ofReal (D k) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        rw [kStageBlockDistortion_def]
        simp only [c₀, KStageBlockCode.reconstruct_apply, sub_zero]
        rw [lintegral_avg_sq_pi_gaussianReal v hn]
        exact ENNReal.ofReal_le_ofReal (hact k)
      exact (Filter.limsup_le_limsup hle_ev).trans_eq (Filter.limsup_const (ENNReal.ofReal (D k)))

/-- **Scalar Gaussian operational `K`-stage successive refinability** across every strictly
decreasing positive distortion chain (Theorem 2). -/
theorem gaussianReal_isVectorSourceSuccessivelyRefinable (v : ℝ≥0) :
    IsVectorSourceSuccessivelyRefinable (gaussianReal 0 v) (fun w w_hat ↦ (w - w_hat) ^ 2) :=
  (isVectorSourceSuccessivelyRefinable_iff _ _).mpr fun _ _ hD_anti hD_pos ↦
    gaussianReal_isSuccessivelyRefinableAcrossChain_of_antitone v hD_anti.antitone hD_pos

/-- **Scalar Gaussian operational two-stage successive refinability** (Theorem 2). -/
theorem gaussianReal_isGeneralSourceSuccessivelyRefinable (v : ℝ≥0) :
    IsGeneralSourceSuccessivelyRefinable (gaussianReal 0 v) (fun w w_hat ↦ (w - w_hat) ^ 2) :=
  isGeneralSourceSuccessivelyRefinable_of_isVectorSourceSuccessivelyRefinable
    (gaussianReal_isVectorSourceSuccessivelyRefinable v)

end Papers.arxiv_2606_12876
