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
public import Papers.arxiv_2606_12876.GaussianSR
public import Papers.arxiv_2606_12876.SakrisonEquivalence
public import Papers.arxiv_2606_12876.WeightedMSESR

import Papers.arxiv_2606_12876.GaussianOperationalSR

/-!
# Operational Successive Refinability of Gaussian Weight Matrices Under WMSE

Completes **Theorem 1** (`\label{thm:WMSE-SR-main}`, Section 4) and **Theorem 5**
(`\label{thm:WMSE-SR}`, Appendix F.2) of Liza Babaoglu, Shuangyi Chen, and Ashish Khisti,
*"Multi-Bitwidth Quantization for LLMs Using Additive Codebooks"*, `arXiv:2606.12876v2`,
operationally on blocks of weight matrices `W^N` under standard Lean axioms, uniformly for
arbitrary deterministic calibration data matrices `X : Matrix κ ν ℝ` (square, tall, wide,
singular, rank-deficient, or zero).

## Main definitions

- `pullbackKStageBlockCode`: Moore–Penrose pullback of a `K`-stage embedded block code on outputs
  `Y = W * X` to a `K`-stage embedded block code on weights `W`.
- `wideWitnessDataMatrix`: concrete wide rank-deficient `2 × 3` calibration matrix witnessing the
  LLM regime `|κ| < |ν|` with a zero output-covariance eigenvalue.

## Main results

- `kStageBlockDistortion_pullbackKStageBlockCode_le`,
  `isSuccessivelyRefinableAcrossChain_wmse_of_outputMSE`,
  `isVectorSourceSuccessivelyRefinable_wmse_of_outputMSE`
- `wmse_output_isSuccessivelyRefinableAcrossChain`,
  `wmse_output_isVectorSourceSuccessivelyRefinable`,
  `wmse_output_isGeneralSourceSuccessivelyRefinable`
- `wmse_isSuccessivelyRefinableAcrossChain`,
  `wmse_isVectorSourceSuccessivelyRefinable`,
  `wmse_isGeneralSourceSuccessivelyRefinable`,
  `wmse_embedded_blockCode_joint_guarantees`
- `exists_fin_two_operational_wmse_sr_witness`,
  `exists_wide_operational_wmse_sr_witness`
-/

public section

noncomputable section

open Filter InformationTheory.RateDistortion Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix NNReal Topology Papers.arxiv_2606_12876

namespace Papers.arxiv_2606_12876

/-! ### 1. `K`-Stage Block-Code Pullback via Moore–Penrose Pseudoinverse -/

section KStagePullback

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

private lemma isProb_map_wmse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance

private lemma measurable_mul_const_wmse {ι' κ' ν' : Type*} [Finite ι'] [Fintype κ'] [Finite ν']
    (X : Matrix κ' ν' ℝ) : Measurable (fun W : Matrix ι' κ' ℝ ↦ W * X) :=
  (continuous_id.matrix_mul continuous_const).measurable

private lemma measurable_pi_mul_wmse {ι' κ' ν' : Type*} [Finite ι'] [Fintype κ'] [Finite ν']
    (X : Matrix κ' ν' ℝ) (n : ℕ) :
    Measurable (fun w : Fin n → Matrix ι' κ' ℝ ↦ fun t : Fin n ↦ w t * X) :=
  measurable_pi_iff.mpr fun t ↦ (measurable_mul_const_wmse X).comp (measurable_pi_apply t)

private lemma wmseDist_eq_rawWMSE (X : Matrix κ ν ℝ) :
    wmseDist (ι := ι) X = fun W W_hat ↦ rawWMSE W W_hat X :=
  funext₂ (wmseDist_def X)

private lemma mseDist_eq_frobeniusSq :
    mseDist (ι := ι) (ν := ν) = fun Y Y_hat ↦ frobeniusSq (Y - Y_hat) :=
  funext₂ mseDist_def

private lemma rateDistortionBits_wmseDist_eq_outputMSE
    (μ_W : Measure (Matrix ι κ ℝ)) [IsProbabilityMeasure μ_W] (X : Matrix κ ν ℝ) (D : ℝ) :
    rateDistortionBits μ_W (wmseDist X) D =
      rateDistortionBits (μ_W.map (· * X)) mseDist D := by
  rw [wmseDist_eq_rawWMSE, mseDist_eq_frobeniusSq]
  exact rateDistortionBits_wmse_eq_rateDistortionBits_outputMSE μ_W X D

/-- Pull back a `K`-stage embedded block source code `c_Y` for the transformed output `Y = W * X`
to a `K`-stage embedded block source code for `W` via the Moore–Penrose pseudoinverse
`pseudoInv X`. -/
def pullbackKStageBlockCode [DecidableEq ν] {K n : ℕ} {M : Fin K → ℕ} (X : Matrix κ ν ℝ)
    (c_Y : KStageBlockCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) K n M) :
    KStageBlockCode (Matrix ι κ ℝ) (Matrix ι κ ℝ) K n M where
  encode k w := c_Y.encode k (fun t ↦ w t * X)
  measurable_encode k := (c_Y.measurable_encode k).comp (measurable_pi_mul_wmse X n)
  decode k idx t := c_Y.decode k idx t * pseudoInv X

/-- Coordinate evaluation of the stage-`k` reconstruction produced by
`pullbackKStageBlockCode X c_Y`. -/
theorem pullbackKStageBlockCode_reconstruct_apply [DecidableEq ν] {K n : ℕ} {M : Fin K → ℕ}
    (X : Matrix κ ν ℝ) (c_Y : KStageBlockCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) K n M)
    (k : Fin K) (w : Fin n → Matrix ι κ ℝ) (t : Fin n) :
    (pullbackKStageBlockCode X c_Y).reconstruct k w t =
      c_Y.reconstruct k (fun s ↦ w s * X) t * pseudoInv X := by
  rw [KStageBlockCode.reconstruct_apply, KStageBlockCode.reconstruct_apply]
  rfl

/-- **Universal `K`-Stage Block-Code Pullback Distortion Bound**: pulling back any `K`-stage
embedded block code `c_Y` for `Y = W * X` via `pseudoInv X` never increases the stage-`k` expected
per-symbol block distortion under `wmseDist X`, for every deterministic matrix `X : Matrix κ ν ℝ`
and every probability measure `μ_W`. -/
theorem kStageBlockDistortion_pullbackKStageBlockCode_le [DecidableEq ν] {K n : ℕ} {M : Fin K → ℕ}
    (μ_W : Measure (Matrix ι κ ℝ)) [IsProbabilityMeasure μ_W] (X : Matrix κ ν ℝ)
    (c_Y : KStageBlockCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) K n M) (k : Fin K) :
    kStageBlockDistortion μ_W (wmseDist X) (pullbackKStageBlockCode X c_Y) k ≤
      kStageBlockDistortion (μ_W.map (· * X)) mseDist c_Y k := by
  let φ : (Fin n → Matrix ι κ ℝ) → (Fin n → Matrix ι ν ℝ) := fun w t ↦ w t * X
  have hφ_meas : Measurable φ := measurable_pi_mul_wmse X n
  have hφ_map : (Measure.pi fun _ : Fin n ↦ μ_W).map φ =
      Measure.pi fun _ : Fin n ↦ μ_W.map (· * X) :=
    Measure.pi_map_pi fun _ ↦ (measurable_mul_const_wmse X).aemeasurable
  have hg_meas : Measurable (fun y : Fin n → Matrix ι ν ℝ ↦
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, mseDist (y t) (c_Y.reconstruct k y t))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
      measurable_mseDist.comp ((measurable_pi_apply t).prodMk
        ((measurable_pi_apply t).comp (c_Y.measurable_reconstruct k)))))
  rw [kStageBlockDistortion_def, kStageBlockDistortion_def, ← hφ_map,
    lintegral_map hg_meas hφ_meas]
  refine lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [wmseDist_def, mseDist_def, pullbackKStageBlockCode_reconstruct_apply]
  exact rawWMSE_pullback_le (w t) (c_Y.reconstruct k (fun s ↦ w s * X) t) X

/-- Operational `K`-stage successive refinability transfers from `(μ_W.map (· * X), mseDist)` to
`(μ_W, wmseDist X)` for every probability measure `μ_W` and every matrix `X : Matrix κ ν ℝ`. -/
theorem isSuccessivelyRefinableAcrossChain_wmse_of_outputMSE
    (μ_W : Measure (Matrix ι κ ℝ)) [IsProbabilityMeasure μ_W] (X : Matrix κ ν ℝ)
    {K : ℕ} {D : Fin K → ℝ}
    (hY : IsSuccessivelyRefinableAcrossChain (μ_W.map (· * X)) mseDist D) :
    IsSuccessivelyRefinableAcrossChain μ_W (wmseDist X) D := by
  classical
  rw [isSuccessivelyRefinableAcrossChain_iff] at hY ⊢
  have hRD : ∀ D' : ℝ,
      rateDistortionBits μ_W (wmseDist X) D' = rateDistortionBits (μ_W.map (· * X)) mseDist D' :=
    rateDistortionBits_wmseDist_eq_outputMSE μ_W X
  refine ⟨fun k ↦ (hRD (D k)).symm ▸ hY.1 k, fun ε hε ↦ ?_⟩
  rcases hY.2 ε hε with ⟨M, c_Y, hpos, hM, hdist⟩
  refine ⟨M, fun n ↦ pullbackKStageBlockCode X (c_Y n), hpos,
    fun n hn k ↦ by simpa [hRD] using hM n hn k, fun k ↦ ?_⟩
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦
    kStageBlockDistortion_pullbackKStageBlockCode_le μ_W X (c_Y n) k)).trans (hdist k)

/-- Operational `K`-stage successive refinability across all strictly decreasing positive
distortion chains transfers from `(μ_W.map (· * X), mseDist)` to `(μ_W, wmseDist X)`. -/
theorem isVectorSourceSuccessivelyRefinable_wmse_of_outputMSE
    (μ_W : Measure (Matrix ι κ ℝ)) [IsProbabilityMeasure μ_W] (X : Matrix κ ν ℝ)
    (hY : IsVectorSourceSuccessivelyRefinable (μ_W.map (· * X)) mseDist) :
    IsVectorSourceSuccessivelyRefinable μ_W (wmseDist X) :=
  (isVectorSourceSuccessivelyRefinable_iff _ _).mpr fun K D hD_anti hD_pos ↦
    isSuccessivelyRefinableAcrossChain_wmse_of_outputMSE μ_W X
      ((isVectorSourceSuccessivelyRefinable_iff _ _).mp hY K D hD_anti hD_pos)

end KStagePullback

/-! ### 2. Operational Successive Refinability of the Transformed Output `Y = W * X` -/

section OutputOperationalSR

variable (ι : Type*) {κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ]

/-- **Transformed Output Operational `K`-Stage Successive Refinability**: under i.i.d. Gaussian
weights `W`, the transformed output `Y = W * X` is operationally `K`-stage successively refinable
under Frobenius MSE across every strictly decreasing positive distortion chain `D`, for every
deterministic matrix `X : Matrix κ ν ℝ`. -/
theorem wmse_output_isSuccessivelyRefinableAcrossChain
    (σ_w : ℝ) (X : Matrix κ ν ℝ) {K : ℕ} {D : Fin K → ℝ}
    (hD_anti : StrictAnti D) (hD_pos : ∀ k : Fin K, 0 < D k) :
    IsSuccessivelyRefinableAcrossChain
      ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X)) mseDist D := by
  classical
  have : IsProbabilityMeasure ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X)) :=
    isProb_map_wmse (measurable_mul_const_wmse X).aemeasurable
  let e : Matrix ι ν ℝ ≃ᵐ EuclideanSpace ℝ (ν × ι) := TauCeti.matrixVecMeasurableEquiv 2
  have hlaw : ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X)).map e =
      multivariateGaussian (0 : EuclideanSpace ℝ (ν × ι)) (outputCovMatrix ι σ_w X) := by
    rw [Measure.map_map e.measurable (measurable_mul_const_wmse X),
      show (⇑e ∘ (· * X)) = fun W : Matrix ι κ ℝ ↦ WithLp.toLp 2 (W * X).vec from by
        ext W p; simp [e, TauCeti.matrixVecMeasurableEquiv_apply]]
    exact map_vec_mul_iidGaussianMatrixMeasure ι σ_w X
  have hd : ∀ Y Y_hat : Matrix ι ν ℝ,
      squaredEuclideanDistortion (e Y) (e Y_hat) = mseDist Y Y_hat := fun Y Y_hat ↦ by
    rw [mseDist_def, squaredEuclideanDistortion_apply, frobeniusSq_eq_norm_toLp_vec_sq,
      Matrix.vec_sub, WithLp.toLp_sub]
    simp [e, TauCeti.matrixVecMeasurableEquiv_apply]
  refine isSuccessivelyRefinableAcrossChain_of_measurableEquiv e e measurable_mseDist hd ?_
  rw [hlaw]
  exact multivariateGaussian_isSuccessivelyRefinableAcrossChain
    (posSemidef_outputCovMatrix ι σ_w X) hD_anti hD_pos

/-- **Transformed Output Operational `K`-Stage Successive Refinability (All Chains)**: `Y = W * X`
is vector-source successively refinable under Frobenius MSE for every deterministic `X`. -/
theorem wmse_output_isVectorSourceSuccessivelyRefinable (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    IsVectorSourceSuccessivelyRefinable
      ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X)) mseDist :=
  (isVectorSourceSuccessivelyRefinable_iff _ _).mpr fun _ _ hD_anti hD_pos ↦
    wmse_output_isSuccessivelyRefinableAcrossChain ι σ_w X hD_anti hD_pos

/-- **Transformed Output Operational Two-Stage Successive Refinability**: `Y = W * X` is
general-source (two-stage) successively refinable under Frobenius MSE for every `X`. -/
theorem wmse_output_isGeneralSourceSuccessivelyRefinable (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    IsGeneralSourceSuccessivelyRefinable
      ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X)) mseDist :=
  isGeneralSourceSuccessivelyRefinable_of_isVectorSourceSuccessivelyRefinable
    (wmse_output_isVectorSourceSuccessivelyRefinable ι σ_w X)

end OutputOperationalSR

/-! ### 3. Headline Theorem 5 & Theorem 1 -/

section HeadlineOperationalWMSE

variable (ι : Type*) {κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ]

/-- **Theorem 5 & Theorem 1 — Operational
`K`-Stage WMSE Successive Refinability Along a Chain**: for an arbitrary deterministic data matrix
`X : Matrix κ ν ℝ` (square, tall, wide, singular, rank-deficient, or zero) and i.i.d. Gaussian
weights `W`, the weight source under `wmseDist X` is operationally `K`-stage successively refinable
across every strictly decreasing positive distortion chain `D`. -/
theorem wmse_isSuccessivelyRefinableAcrossChain
    (σ_w : ℝ) (X : Matrix κ ν ℝ) {K : ℕ} {D : Fin K → ℝ}
    (hD_anti : StrictAnti D) (hD_pos : ∀ k, 0 < D k) :
    IsSuccessivelyRefinableAcrossChain
      (iidGaussianMatrixMeasure ι κ σ_w) (wmseDist X) D :=
  isSuccessivelyRefinableAcrossChain_wmse_of_outputMSE
    (iidGaussianMatrixMeasure ι κ σ_w) X
    (wmse_output_isSuccessivelyRefinableAcrossChain ι σ_w X hD_anti hD_pos)

/-- **Theorem 5 & Theorem 1 — Operational
`K`-Stage WMSE Successive Refinability**: for any deterministic data matrix `X : Matrix κ ν ℝ` and
any variance parameter `σ_w : ℝ`, the i.i.d. Gaussian weight matrix source is operationally
`K`-stage successively refinable under `wmseDist X` across every strictly decreasing positive
distortion chain. -/
theorem wmse_isVectorSourceSuccessivelyRefinable (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    IsVectorSourceSuccessivelyRefinable
      (iidGaussianMatrixMeasure ι κ σ_w) (wmseDist X) :=
  (isVectorSourceSuccessivelyRefinable_iff _ _).mpr fun _ _ hD_anti hD_pos ↦
    wmse_isSuccessivelyRefinableAcrossChain ι σ_w X hD_anti hD_pos

/-- **Theorem 1 — Operational Two-Stage WMSE Successive Refinability**:
for any deterministic data matrix `X : Matrix κ ν ℝ` and any `σ_w : ℝ`, the i.i.d. Gaussian weight
matrix source is operationally two-stage successively refinable under `wmseDist X`. -/
theorem wmse_isGeneralSourceSuccessivelyRefinable (σ_w : ℝ) (X : Matrix κ ν ℝ) :
    IsGeneralSourceSuccessivelyRefinable
      (iidGaussianMatrixMeasure ι κ σ_w) (wmseDist X) :=
  isGeneralSourceSuccessivelyRefinable_of_isVectorSourceSuccessivelyRefinable
    (wmse_isVectorSourceSuccessivelyRefinable ι σ_w X)

/-- **Theorem 5 Full Operational Embedded-Code Joint Guarantees**: for arbitrary `X : Matrix κ ν ℝ`,
`σ_w : ℝ`, strictly decreasing positive `D : Fin K → ℝ`, and positive rate margins `ε : Fin K → ℝ`,
there exists a sequence of `K`-stage embedded block codes on `W^N` simultaneously achieving:
1. positive codebook sizes `M n k ≥ 1` for all `n ≥ 1`,
2. cumulative cardinality bounds matching `rateDistortionBits` up to `∑_{j ≤ k} ε j`,
3. exact equality of WMSE and output Frobenius MSE rate-distortion functions at every stage `D k`,
4. stagewise `limsup` WMSE distortion `≤ ENNReal.ofReal (D k)`, and
5. stagewise `limsup` output Frobenius MSE distortion `≤ ENNReal.ofReal (D k)` for the exact same
   embedded `W^N` code. -/
theorem wmse_embedded_blockCode_joint_guarantees
    (σ_w : ℝ) (X : Matrix κ ν ℝ) {K : ℕ} {D ε : Fin K → ℝ}
    (hD_anti : StrictAnti D) (hD_pos : ∀ k, 0 < D k) (hε : ∀ k, 0 < ε k) :
    ∃ (M : ℕ → Fin K → ℕ)
      (c : ∀ n, KStageBlockCode (Matrix ι κ ℝ) (Matrix ι κ ℝ) K n (M n)),
      (∀ n, 1 ≤ n → ∀ k, 1 ≤ M n k) ∧
      (∀ n, 1 ≤ n → ∀ k,
        ((∏ j ∈ Finset.univ.filter (fun j ↦ j ≤ k), M n j : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) *
            ((rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (wmseDist X) (D k)).toReal +
              ∑ j ∈ Finset.univ.filter (fun j ↦ j ≤ k), ε j))) ∧
      (∀ k,
        rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (wmseDist X) (D k) =
          rateDistortionBits ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X)) mseDist (D k)) ∧
      (∀ k,
        Filter.limsup
            (fun n ↦ kStageBlockDistortion
              (iidGaussianMatrixMeasure ι κ σ_w) (wmseDist X) (c n) k)
            Filter.atTop ≤ ENNReal.ofReal (D k)) ∧
      (∀ k,
        Filter.limsup
            (fun n ↦ ∫⁻ w, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n,
                frobeniusSq (w t * X - (c n).reconstruct k w t * X))
              ∂(Measure.pi fun _ : Fin n ↦ iidGaussianMatrixMeasure ι κ σ_w))
            Filter.atTop ≤ ENNReal.ofReal (D k)) := by
  have hsr := wmse_isSuccessivelyRefinableAcrossChain ι σ_w X hD_anti hD_pos
  rcases hsr.exists_cumulative_cardinality_bound hε with ⟨M, c, hpos, hM, hdist⟩
  refine ⟨M, c, hpos, hM,
    fun k ↦ rateDistortionBits_wmseDist_eq_outputMSE (iidGaussianMatrixMeasure ι κ σ_w) X (D k),
    hdist, fun k ↦ ?_⟩
  have heq : ∀ n : ℕ,
      (∫⁻ w, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n,
          frobeniusSq (w t * X - (c n).reconstruct k w t * X))
        ∂(Measure.pi fun _ : Fin n ↦ iidGaussianMatrixMeasure ι κ σ_w)) =
      kStageBlockDistortion (iidGaussianMatrixMeasure ι κ σ_w) (wmseDist X) (c n) k := by
    intro n
    rw [kStageBlockDistortion_def]
    refine lintegral_congr fun w ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [wmseDist_def, rawWMSE_def, Matrix.sub_mul]
  simpa only [heq] using hdist k

end HeadlineOperationalWMSE

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitnesses

private lemma waterFillComponentRate_le_of_le {μ₂ μ₁ lam_i : ℝ}
    (hμ₂ : 0 < μ₂) (hle : μ₂ ≤ μ₁) :
    waterFillComponentRate μ₁ lam_i ≤ waterFillComponentRate μ₂ lam_i := by
  by_cases h₁ : μ₁ < lam_i
  · have h₂ : μ₂ < lam_i := lt_of_le_of_lt hle h₁
    have hlam : 0 < lam_i := lt_trans hμ₂ h₂
    rw [waterFillComponentRate_of_lt h₁, waterFillComponentRate_of_lt h₂]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hlam (lt_of_lt_of_le hμ₂ hle))
        (div_le_div_of_nonneg_left hlam.le hμ₂ hle)) (by positivity)
  · rw [waterFillComponentRate_of_le (not_lt.mp h₁)]
    exact waterFillComponentRate_nonneg hμ₂

private lemma rateDistortionBits_wmse_pos_and_strictAnti_of_lt_trace
    (ι : Type*) {κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ]
    (σ_w : ℝ) (X : Matrix κ ν ℝ) {D₁ D₂ : ℝ}
    (hD₂_pos : 0 < D₂) (hD_lt : D₂ < D₁) (hD₁_lt : D₁ < (outputCovMatrix ι σ_w X).trace) :
    rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (wmseDist X) D₁ ≠ ⊤ ∧
    rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (wmseDist X) D₂ ≠ ⊤ ∧
    0 < (rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (wmseDist X) D₁).toReal ∧
    (rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (wmseDist X) D₁).toReal <
      (rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (wmseDist X) D₂).toReal := by
  classical
  have hD₁_pos : 0 < D₁ := lt_trans hD₂_pos hD_lt
  have hD₂_le : D₂ ≤ (outputCovMatrix ι σ_w X).trace := (lt_trans hD_lt hD₁_lt).le
  rcases exists_wmseWaterLevel ι σ_w X hD₁_pos hD₁_lt.le with ⟨μ₁, hμ₁_pos, hμ₁_eq⟩
  rcases exists_wmseWaterLevel ι σ_w X hD₂_pos hD₂_le with ⟨μ₂, hμ₂_pos, hμ₂_eq⟩
  have hμ_lt : μ₂ < μ₁ := wmseWaterLevel_lt_of_distortion_lt ι hμ₁_eq hμ₂_eq hD_lt
  have hactive : ∃ p : ν × ι, μ₁ < outputEigenvalues ι σ_w X p := by
    apply exists_lt_of_waterFillTotalDistortion_lt_sum
    rw [← wmseWaterFillDistortion_def, hμ₁_eq, ← trace_outputCovMatrix_eq_sum_outputEigenvalues]
    exact hD₁_lt
  rcases hactive with ⟨p₀, hp₀⟩
  have hlam₀_pos : 0 < outputEigenvalues ι σ_w X p₀ := lt_trans hμ₁_pos hp₀
  have hR₁_pos : 0 < waterFillRate (outputEigenvalues ι σ_w X) μ₁ := by
    rw [waterFillRate_eq_sum_componentRate]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun p _ ↦ waterFillComponentRate_nonneg hμ₁_pos) (Finset.mem_univ p₀))
    rw [waterFillComponentRate_of_lt hp₀]
    exact mul_pos (by positivity) (Real.log_pos ((one_lt_div hμ₁_pos).mpr hp₀))
  have hR_lt : waterFillRate (outputEigenvalues ι σ_w X) μ₁ <
      waterFillRate (outputEigenvalues ι σ_w X) μ₂ := by
    rw [waterFillRate_eq_sum_componentRate, waterFillRate_eq_sum_componentRate]
    refine Finset.sum_lt_sum (fun p _ ↦ waterFillComponentRate_le_of_le hμ₂_pos hμ_lt.le)
      ⟨p₀, Finset.mem_univ p₀, ?_⟩
    rw [waterFillComponentRate_of_lt hp₀, waterFillComponentRate_of_lt (lt_trans hμ_lt hp₀)]
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (div_pos hlam₀_pos hμ₁_pos)
        (div_lt_div_of_pos_left hlam₀_pos hμ₂_pos hμ_lt)) (by positivity)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR₁_bits_pos : 0 < waterFillRateBase2 (outputEigenvalues ι σ_w X) μ₁ := by
    rw [waterFillRateBase2_eq_div_log_two]; exact div_pos hR₁_pos hlog2_pos
  have hR_bits_lt : waterFillRateBase2 (outputEigenvalues ι σ_w X) μ₁ <
      waterFillRateBase2 (outputEigenvalues ι σ_w X) μ₂ := by
    rw [waterFillRateBase2_eq_div_log_two, waterFillRateBase2_eq_div_log_two]
    exact div_lt_div_of_pos_right hR_lt hlog2_pos
  have hEq₁ : rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (wmseDist X) D₁ =
      ENNReal.ofReal (waterFillRateBase2 (outputEigenvalues ι σ_w X) μ₁) := by
    rw [wmseDist_eq_rawWMSE]
    exact rateDistortionBits_wmse_eq_waterFillRateBase2_of_waterLevel
      ι σ_w X hD₁_pos hμ₁_pos (wmseWaterFillDistortion_def ι σ_w X μ₁ ▸ hμ₁_eq)
  have hEq₂ : rateDistortionBits (iidGaussianMatrixMeasure ι κ σ_w) (wmseDist X) D₂ =
      ENNReal.ofReal (waterFillRateBase2 (outputEigenvalues ι σ_w X) μ₂) := by
    rw [wmseDist_eq_rawWMSE]
    exact rateDistortionBits_wmse_eq_waterFillRateBase2_of_waterLevel
      ι σ_w X hD₂_pos hμ₂_pos (wmseWaterFillDistortion_def ι σ_w X μ₂ ▸ hμ₂_eq)
  refine ⟨hEq₁ ▸ ENNReal.ofReal_ne_top, hEq₂ ▸ ENNReal.ofReal_ne_top, ?_, ?_⟩
  · rw [hEq₁, ENNReal.toReal_ofReal hR₁_bits_pos.le]; exact hR₁_bits_pos
  · rw [hEq₁, hEq₂, ENNReal.toReal_ofReal hR₁_bits_pos.le,
      ENNReal.toReal_ofReal (lt_trans hR₁_bits_pos hR_bits_lt).le]
    exact hR_bits_lt

/-- **Concrete Square Non-Scalar Operational WMSE Successive Refinability Witness**:
instantiates `wmse_isVectorSourceSuccessivelyRefinable`,
`wmse_isGeneralSourceSuccessivelyRefinable`, and `wmse_isSuccessivelyRefinableAcrossChain` on
`witnessDataMatrix = Matrix.diagonal ![1, 2]` with `σ_w = 1` and strictly decreasing positive chain
`D = ![6, 3]`, certifying finite, strictly positive, strictly increasing operational bit rates
across the two stages. -/
theorem exists_fin_two_operational_wmse_sr_witness :
    witnessDataMatrix 0 0 ≠ witnessDataMatrix 1 1 ∧
    IsVectorSourceSuccessivelyRefinable
      (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1) (wmseDist witnessDataMatrix) ∧
    IsGeneralSourceSuccessivelyRefinable
      (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1) (wmseDist witnessDataMatrix) ∧
    IsSuccessivelyRefinableAcrossChain
      (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1) (wmseDist witnessDataMatrix) ![6, 3] ∧
    rateDistortionBits (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1)
      (wmseDist witnessDataMatrix) 6 ≠ ⊤ ∧
    rateDistortionBits (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1)
      (wmseDist witnessDataMatrix) 3 ≠ ⊤ ∧
    0 < (rateDistortionBits (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1)
      (wmseDist witnessDataMatrix) 6).toReal ∧
    (rateDistortionBits (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1)
      (wmseDist witnessDataMatrix) 6).toReal <
    (rateDistortionBits (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1)
      (wmseDist witnessDataMatrix) 3).toReal := by
  have hD_anti : StrictAnti (![6, 3] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; norm_num
  have hD_pos : ∀ k : Fin 2, 0 < (![6, 3] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> norm_num
  have hlt_tr : (6 : ℝ) < (outputCovMatrix (Fin 2) 1 witnessDataMatrix).trace := by
    rw [trace_outputCovMatrix_witnessDataMatrix]; norm_num
  rcases rateDistortionBits_wmse_pos_and_strictAnti_of_lt_trace (Fin 2) 1 witnessDataMatrix
      (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 6) hlt_tr with
    ⟨hfin₆, hfin₃, hpos₆, hlt₆₃⟩
  exact ⟨witnessDataMatrix_non_scalar,
    wmse_isVectorSourceSuccessivelyRefinable (Fin 2) 1 witnessDataMatrix,
    wmse_isGeneralSourceSuccessivelyRefinable (Fin 2) 1 witnessDataMatrix,
    wmse_isSuccessivelyRefinableAcrossChain (Fin 2) 1 witnessDataMatrix hD_anti hD_pos,
    hfin₆, hfin₃, hpos₆, hlt₆₃⟩

/-- Concrete wide `2 × 3` calibration data matrix (`|κ| = 2 < 3 = |ν|`, LLM regime) whose Gram
matrix `Xᵀ * X` and output covariance `outputCovMatrix` are rank-deficient (have zero
eigenvalues). -/
def wideWitnessDataMatrix : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 1; 0, 2, 0]

/-- Definitional unfolding of `wideWitnessDataMatrix`. -/
theorem wideWitnessDataMatrix_def :
    wideWitnessDataMatrix = !![1, 0, 1; 0, 2, 0] := by rfl

/-- With `σ_w = 1` and `ι = Fin 2`, the trace of the `6 × 6` transformed output covariance matrix
for `wideWitnessDataMatrix` equals `2 * (1^2 + 1^2 + 2^2) = 12`. -/
@[simp, grind =]
theorem trace_outputCovMatrix_wideWitnessDataMatrix :
    (outputCovMatrix (Fin 2) 1 wideWitnessDataMatrix).trace = 12 := by
  rw [outputCovMatrix_def, wideWitnessDataMatrix_def]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three]
  norm_num

/-- Because `wideWitnessDataMatrix` is wide (`2 × 3`), its `6 × 6` output covariance matrix has a
zero eigenvalue. -/
theorem exists_outputEigenvalues_eq_zero_wideWitnessDataMatrix :
    ∃ p : Fin 3 × Fin 2, outputEigenvalues (Fin 2) 1 wideWitnessDataMatrix p = 0 := by
  by_contra hne
  push Not at hne
  set U := outputEigenBasisMatrix (Fin 2) 1 wideWitnessDataMatrix
  set lam := outputEigenvalues (Fin 2) 1 wideWitnessDataMatrix
  let B : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
    U * Matrix.diagonal (fun p ↦ (lam p)⁻¹) * Uᵀ
  have hdiag : Matrix.diagonal (fun p ↦ (lam p)⁻¹) * Matrix.diagonal lam = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with p
    exact inv_mul_cancel₀ (hne p)
  have hUtU : Uᵀ * U = 1 :=
    outputEigenBasisMatrix_transpose_mul_self (Fin 2) 1 wideWitnessDataMatrix
  have hUUt : U * Uᵀ = 1 :=
    outputEigenBasisMatrix_mul_transpose_self (Fin 2) 1 wideWitnessDataMatrix
  have hBA : B * outputCovMatrix (Fin 2) 1 wideWitnessDataMatrix = 1 := by
    rw [outputCovMatrix_spectral_decomp (Fin 2) 1 wideWitnessDataMatrix]
    change (U * Matrix.diagonal (fun p ↦ (lam p)⁻¹) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) = 1
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), hdiag, hUUt]
  let v : Fin 3 × Fin 2 → ℝ :=
    fun p ↦ if p = (0, 0) then 1 else if p = (2, 0) then -1 else 0
  have hv_ker : outputCovMatrix (Fin 2) 1 wideWitnessDataMatrix *ᵥ v = 0 := by
    ext ⟨j, i⟩
    rw [Matrix.mulVec, dotProduct, outputCovMatrix_def, wideWitnessDataMatrix_def]
    fin_cases j <;> fin_cases i <;>
      simp [v, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply]
  have hv_zero : v = 0 := by
    calc
      v = (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (B * outputCovMatrix (Fin 2) 1 wideWitnessDataMatrix) *ᵥ v := by rw [hBA]
      _ = B *ᵥ (outputCovMatrix (Fin 2) 1 wideWitnessDataMatrix *ᵥ v) :=
            (Matrix.mulVec_mulVec v B _).symm
      _ = 0 := by rw [hv_ker, Matrix.mulVec_zero]
  have h := congrFun hv_zero (0, 0)
  simp [v] at h

/-- **Concrete Wide Rank-Deficient LLM-Regime Operational WMSE Successive Refinability Witness**:
instantiates operational `K`-stage and two-stage WMSE successive refinability on the wide `2 × 3`
matrix `wideWitnessDataMatrix` (where `|κ| = 2 < 3 = |ν|` forces a zero eigenvalue in
`outputCovMatrix`), certifying a non-degenerate 3-stage distortion chain `D = ![9, 6, 3]` with
finite, strictly positive, strictly increasing operational bit rates. -/
theorem exists_wide_operational_wmse_sr_witness :
    (∃ p : Fin 3 × Fin 2, outputEigenvalues (Fin 2) 1 wideWitnessDataMatrix p = 0) ∧
    IsVectorSourceSuccessivelyRefinable
      (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1) (wmseDist wideWitnessDataMatrix) ∧
    IsGeneralSourceSuccessivelyRefinable
      (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1) (wmseDist wideWitnessDataMatrix) ∧
    IsSuccessivelyRefinableAcrossChain
      (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1) (wmseDist wideWitnessDataMatrix) ![9, 6, 3] ∧
    rateDistortionBits (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1)
      (wmseDist wideWitnessDataMatrix) 9 ≠ ⊤ ∧
    rateDistortionBits (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1)
      (wmseDist wideWitnessDataMatrix) 6 ≠ ⊤ ∧
    rateDistortionBits (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1)
      (wmseDist wideWitnessDataMatrix) 3 ≠ ⊤ ∧
    0 < (rateDistortionBits (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1)
      (wmseDist wideWitnessDataMatrix) 9).toReal ∧
    (rateDistortionBits (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1)
      (wmseDist wideWitnessDataMatrix) 9).toReal <
    (rateDistortionBits (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1)
      (wmseDist wideWitnessDataMatrix) 6).toReal ∧
    (rateDistortionBits (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1)
      (wmseDist wideWitnessDataMatrix) 6).toReal <
    (rateDistortionBits (iidGaussianMatrixMeasure (Fin 2) (Fin 2) 1)
      (wmseDist wideWitnessDataMatrix) 3).toReal := by
  have hD_anti : StrictAnti (![9, 6, 3] : Fin 3 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  have hD_pos : ∀ k : Fin 3, 0 < (![9, 6, 3] : Fin 3 → ℝ) k := by
    intro k; fin_cases k <;> norm_num
  have hlt9 : (9 : ℝ) < (outputCovMatrix (Fin 2) 1 wideWitnessDataMatrix).trace := by
    rw [trace_outputCovMatrix_wideWitnessDataMatrix]; norm_num
  have hlt6 : (6 : ℝ) < (outputCovMatrix (Fin 2) 1 wideWitnessDataMatrix).trace := by
    rw [trace_outputCovMatrix_wideWitnessDataMatrix]; norm_num
  rcases rateDistortionBits_wmse_pos_and_strictAnti_of_lt_trace (Fin 2) 1 wideWitnessDataMatrix
      (by norm_num : (0 : ℝ) < 6) (by norm_num : (6 : ℝ) < 9) hlt9 with
    ⟨hfin₉, hfin₆, hpos₉, hlt₉₆⟩
  rcases rateDistortionBits_wmse_pos_and_strictAnti_of_lt_trace (Fin 2) 1 wideWitnessDataMatrix
      (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 6) hlt6 with
    ⟨_, hfin₃, _, hlt₆₃⟩
  exact ⟨exists_outputEigenvalues_eq_zero_wideWitnessDataMatrix,
    wmse_isVectorSourceSuccessivelyRefinable (Fin 2) 1 wideWitnessDataMatrix,
    wmse_isGeneralSourceSuccessivelyRefinable (Fin 2) 1 wideWitnessDataMatrix,
    wmse_isSuccessivelyRefinableAcrossChain (Fin 2) 1 wideWitnessDataMatrix hD_anti hD_pos,
    hfin₉, hfin₆, hfin₃, hpos₉, hlt₉₆, hlt₆₃⟩

end ConcreteWitnesses

end Papers.arxiv_2606_12876
