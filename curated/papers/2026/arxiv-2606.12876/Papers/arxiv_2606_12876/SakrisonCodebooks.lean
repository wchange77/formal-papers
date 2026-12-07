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

public import Papers.arxiv_2606_12876.SakrisonEquivalence

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Sakrison Block-Code Correspondence, Operational Rates, and `HasLaw` Integration

Completes **Theorem 4** (`\label{thm:Sakrison}`, Appendix F.1, lines 1828–2346) of Liza Babaoglu,
Shuangyi Chen, and Ashish Khisti, *"Multi-Bitwidth Quantization for LLMs Using Additive
Codebooks"*, `arXiv:2606.12876v2`, under standard Lean axioms, establishing universal block-code
pullback, square invertible codebook bijection, operational bit-rate equivalence, and `HasLaw`
distortion integration.

## Main definitions

- `pullbackBlockCode`, `pushforwardBlockCode`, `blockCodeEquivOfIsUnitDet`,
  `pushforwardDecoderBlockCode`, `IsOperationalRateBits`

## Main results

- `expectedDistortion_pullbackBlockCode_le`, `isAdmissible_pullbackBlockCode`,
  `rateDistortionBits_wmse_le_rateBits_of_outputCode`,
  `rateDistortionBits_outputMSE_le_rateBits_of_weightCode`,
  `expectedDistortion_pushforwardBlockCode`, `expectedDistortion_pullbackBlockCode_of_isUnit_det`,
  `expectedDistortion_pushforwardDecoderBlockCode`, `isOperationalRateBits_wmse_of_outputMSE`,
  `isOperationalRateBits_wmse_iff_outputMSE_of_isUnit_det`, `expectedWMSE_eq_expectedMSE_hasLaw`,
  `lintegral_rawWMSE_eq_ofReal_expectedWMSE`, `integrable_rawWMSE_zero_of_hasLaw`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix InformationTheory
open InformationTheory.RateDistortion
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2606_12876

namespace Papers.arxiv_2606_12876

section BlockCodeCorrespondence

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

private lemma isProb_map_cb {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → Y} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance

private lemma measurable_mul_const_cb {ι' κ' ν' : Type*} [Finite ι'] [Fintype κ'] [Finite ν']
    (X : Matrix κ' ν' ℝ) : Measurable (fun W : Matrix ι' κ' ℝ ↦ W * X) :=
  (continuous_id.matrix_mul continuous_const).measurable

private lemma measurable_frobeniusSq_pair_cb {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix ι ν ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ frobeniusSq (f a - g a)) := by
  have h : (fun a ↦ frobeniusSq (f a - g a)) =
      Function.uncurry (mseDist (ι := ι) (ν := ν)) ∘ fun a ↦ (f a, g a) :=
    funext fun a ↦ (mseDist_def (f a) (g a)).symm
  rw [h]; exact measurable_mseDist.comp (hf.prodMk hg)

private lemma measurable_rawWMSE_pair_cb {α : Type*} [MeasurableSpace α] (X : Matrix κ ν ℝ)
    {f g : α → Matrix ι κ ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ rawWMSE (f a) (g a) X) := by
  have h : (fun a ↦ rawWMSE (f a) (g a) X) =
      Function.uncurry (wmseDist (ι := ι) X) ∘ fun a ↦ (f a, g a) :=
    funext fun a ↦ (wmseDist_def X (f a) (g a)).symm
  rw [h]; exact (measurable_wmseDist X).comp (hf.prodMk hg)

private lemma measurable_pi_mul {ι' κ' ν' : Type*} [Finite ι'] [Fintype κ'] [Finite ν']
    (X : Matrix κ' ν' ℝ) (L : ℕ) :
    Measurable (fun w : Fin L → Matrix ι' κ' ℝ ↦ fun t : Fin L ↦ w t * X) :=
  Measurable.of_eval fun t ↦ (measurable_mul_const_cb X).comp (measurable_pi_apply t)

/-- Pull back a block source code `C_Y` for `Y = W * X` to a block source code for `W`. -/
def pullbackBlockCode [DecidableEq ν] {M L : ℕ} (X : Matrix κ ν ℝ)
    (C_Y : BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L) :
    BlockSourceCode (Matrix ι κ ℝ) (Matrix ι κ ℝ) M L where
  encode w := C_Y.encode fun t ↦ w t * X
  decode m t := C_Y.decode m t * pseudoInv X
  measurable_encode := C_Y.measurable_encode.comp (measurable_pi_mul X L)

/-- Pulling back a block code preserves its rate in nats. -/
@[simp, grind =] theorem rateNats_pullbackBlockCode [DecidableEq ν] {M L : ℕ} (X : Matrix κ ν ℝ)
    (C_Y : BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L) :
    (pullbackBlockCode X C_Y).rateNats = C_Y.rateNats := by
  rw [BlockSourceCode.rateNats_def, BlockSourceCode.rateNats_def]

/-- Pulling back a block code preserves its rate in bits. -/
@[simp, grind =] theorem rateBits_pullbackBlockCode [DecidableEq ν] {M L : ℕ} (X : Matrix κ ν ℝ)
    (C_Y : BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L) :
    (pullbackBlockCode X C_Y).rateBits = C_Y.rateBits := by
  rw [BlockSourceCode.rateBits_def, BlockSourceCode.rateBits_def]

private lemma map_pi_mul_eq {ι' κ' ν' : Type*} [Finite ι'] [Fintype κ'] [Finite ν']
    (μ_W : Measure (Matrix ι' κ' ℝ)) [IsProbabilityMeasure μ_W]
    (X : Matrix κ' ν' ℝ) (L : ℕ) :
    (Measure.pi fun _ : Fin L ↦ μ_W).map (fun w : Fin L → Matrix ι' κ' ℝ ↦ fun t ↦ w t * X) =
      Measure.pi fun _ : Fin L ↦ μ_W.map (· * X) := by
  have : IsProbabilityMeasure (μ_W.map (· * X)) :=
    isProb_map_cb (measurable_mul_const_cb X).aemeasurable
  exact Measure.pi_map_pi (fun _ : Fin L ↦ (measurable_mul_const_cb X).aemeasurable)

private lemma coord_expectedDistortion_eq_lintegral {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {M L : ℕ} (C : BlockSourceCode α β M L) (μ : Measure α)
    {ρ : α → β → ℝ} (hρ : Measurable (Function.uncurry ρ)) (t : Fin L) :
    expectedDistortion ρ ((Measure.pi fun _ : Fin L ↦ μ).map fun x ↦ (x t, C.reconstruct x t)) =
      ∫⁻ x, ENNReal.ofReal (ρ (x t) (C.reconstruct x t)) ∂(Measure.pi fun _ : Fin L ↦ μ) := by
  have hpair : Measurable (fun x : Fin L → α ↦ (x t, C.reconstruct x t)) :=
    (measurable_pi_apply t).prodMk ((measurable_pi_apply t).comp C.measurable_reconstruct)
  rw [expectedDistortion_def]
  change ∫⁻ p, (ENNReal.ofReal ∘ Function.uncurry ρ) p ∂_ = _
  rw [lintegral_map (ENNReal.measurable_ofReal.comp hρ) hpair]; rfl

private lemma lintegral_map_coord_mse {M L : ℕ} (μ_W : Measure (Matrix ι κ ℝ))
    [IsProbabilityMeasure μ_W] (X : Matrix κ ν ℝ)
    (C : BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L) (t : Fin L) :
    (∫⁻ y, ENNReal.ofReal (frobeniusSq (y t - C.reconstruct y t)) ∂
      (Measure.pi fun _ : Fin L ↦ μ_W.map (· * X))) =
      ∫⁻ w, ENNReal.ofReal (frobeniusSq (w t * X - C.reconstruct (fun s ↦ w s * X) t)) ∂
        (Measure.pi fun _ : Fin L ↦ μ_W) := by
  have hmeas_g : Measurable (fun y : Fin L → Matrix ι ν ℝ ↦
      ENNReal.ofReal (frobeniusSq (y t - C.reconstruct y t))) :=
    ENNReal.measurable_ofReal.comp (measurable_frobeniusSq_pair_cb (measurable_pi_apply t)
      ((measurable_pi_apply t).comp C.measurable_reconstruct))
  rw [← map_pi_mul_eq μ_W X L, lintegral_map hmeas_g (measurable_pi_mul X L)]

/-- **Theorem 4 (Part 3 — Universal Block-Code Pullback Distortion Bound)**. -/
theorem expectedDistortion_pullbackBlockCode_le [DecidableEq ν] {M L : ℕ}
    (μ_W : Measure (Matrix ι κ ℝ)) [IsProbabilityMeasure μ_W] (X : Matrix κ ν ℝ)
    (C_Y : BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L) :
    (pullbackBlockCode X C_Y).expectedDistortion μ_W (fun W W_hat ↦ rawWMSE W W_hat X) ≤
      C_Y.expectedDistortion (μ_W.map (· * X)) (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) := by
  rw [BlockSourceCode.expectedDistortion_def, BlockSourceCode.expectedDistortion_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) bot_le
  rw [coord_expectedDistortion_eq_lintegral _ μ_W
      (measurable_rawWMSE_pair_cb X measurable_fst measurable_snd) t,
    coord_expectedDistortion_eq_lintegral C_Y _
      (measurable_frobeniusSq_pair_cb measurable_fst measurable_snd) t,
    lintegral_map_coord_mse μ_W X C_Y t]
  refine lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal ?_
  rw [BlockSourceCode.reconstruct_apply, BlockSourceCode.reconstruct_apply]
  exact rawWMSE_pullback_le (w t) (C_Y.decode (C_Y.encode fun s ↦ w s * X) t) X

/-- Admissibility is preserved under `pullbackBlockCode`. -/
theorem isAdmissible_pullbackBlockCode [DecidableEq ν] {M L : ℕ}
    (μ_W : Measure (Matrix ι κ ℝ)) [IsProbabilityMeasure μ_W] (X : Matrix κ ν ℝ)
    (C_Y : BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L) {D : ℝ}
    (hadm : C_Y.IsAdmissible (μ_W.map (· * X)) (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) D) :
    (pullbackBlockCode X C_Y).IsAdmissible μ_W (fun W W_hat ↦ rawWMSE W W_hat X) D := by
  rw [BlockSourceCode.isAdmissible_iff] at hadm ⊢
  exact (expectedDistortion_pullbackBlockCode_le μ_W X C_Y).trans hadm

/-- Converse transfer: any admissible `Y`-code upper-bounds the WMSE rate-distortion function. -/
theorem rateDistortionBits_wmse_le_rateBits_of_outputCode {M L : ℕ}
    (hM : 0 < M) (hL : 0 < L)
    (μ_W : Measure (Matrix ι κ ℝ)) [IsProbabilityMeasure μ_W] (X : Matrix κ ν ℝ)
    (C_Y : BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L) {D : ℝ} (hD : 0 ≤ D)
    (hadm : C_Y.IsAdmissible (μ_W.map (· * X)) (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) D) :
    rateDistortionBits μ_W (fun W W_hat ↦ rawWMSE W W_hat X) D ≤ ENNReal.ofReal C_Y.rateBits := by
  classical
  rw [← rateBits_pullbackBlockCode X C_Y]
  exact (pullbackBlockCode X C_Y).rateDistortionBits_le_rateBits hM hL μ_W _ hD
    (isAdmissible_pullbackBlockCode μ_W X C_Y hadm)

/-- Converse transfer: any admissible `W`-code upper-bounds the output-MSE rate-distortion. -/
theorem rateDistortionBits_outputMSE_le_rateBits_of_weightCode {M L : ℕ}
    (hM : 0 < M) (hL : 0 < L)
    (μ_W : Measure (Matrix ι κ ℝ)) [IsProbabilityMeasure μ_W] (X : Matrix κ ν ℝ)
    (C_W : BlockSourceCode (Matrix ι κ ℝ) (Matrix ι κ ℝ) M L) {D : ℝ} (hD : 0 ≤ D)
    (hadm : C_W.IsAdmissible μ_W (fun W W_hat ↦ rawWMSE W W_hat X) D) :
    rateDistortionBits (μ_W.map (· * X)) (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) D ≤
      ENNReal.ofReal C_W.rateBits := by
  rw [← rateDistortionBits_wmse_eq_rateDistortionBits_outputMSE]
  exact C_W.rateDistortionBits_le_rateBits hM hL μ_W _ hD hadm

/-- Push forward a block source code `C_W` for `W` to a `Y`-code when `X` is square. -/
def pushforwardBlockCode [DecidableEq ν] {M L : ℕ} (X : Matrix ν ν ℝ)
    (C_W : BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L) :
    BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L where
  encode y := C_W.encode fun t ↦ y t * X⁻¹
  decode m t := C_W.decode m t * X
  measurable_encode := C_W.measurable_encode.comp (measurable_pi_mul X⁻¹ L)

/-- Pushing forward a block code preserves its rate in bits. -/
@[simp, grind =] theorem rateBits_pushforwardBlockCode [DecidableEq ν] {M L : ℕ} (X : Matrix ν ν ℝ)
    (C_W : BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L) :
    (pushforwardBlockCode X C_W).rateBits = C_W.rateBits := by
  rw [BlockSourceCode.rateBits_def, BlockSourceCode.rateBits_def]

private lemma blockSourceCode_eq_of_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {M L : ℕ} {C₁ C₂ : BlockSourceCode α β M L}
    (henc : C₁.encode = C₂.encode) (hdec : C₁.decode = C₂.decode) : C₁ = C₂ := by
  cases C₁; cases C₂; simp only [BlockSourceCode.mk.injEq]; exact ⟨henc, hdec⟩

private lemma pushforward_pullback_eq [DecidableEq ν] {M L : ℕ} {X : Matrix ν ν ℝ}
    (hX : IsUnit X.det) (C_Y : BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L) :
    pushforwardBlockCode X (pullbackBlockCode X C_Y) = C_Y :=
  blockSourceCode_eq_of_eq
    (funext fun y ↦ congrArg C_Y.encode <| funext fun t ↦ by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul X hX, Matrix.mul_one])
    (funext₂ fun m t ↦ by
      dsimp only [pushforwardBlockCode, pullbackBlockCode]
      rw [pseudoInv_eq_inv_of_isUnit_det hX, Matrix.mul_assoc, Matrix.nonsing_inv_mul X hX,
        Matrix.mul_one])

/-- **Exact Bijection Between `W`-Codes and `Y`-Codes for Square Invertible `X`**. -/
def blockCodeEquivOfIsUnitDet [DecidableEq ν] {M L : ℕ} {X : Matrix ν ν ℝ} (hX : IsUnit X.det) :
    BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L ≃
      BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L where
  toFun := pushforwardBlockCode X
  invFun := pullbackBlockCode X
  left_inv C_W := blockSourceCode_eq_of_eq
    (funext fun w ↦ congrArg C_W.encode <| funext fun t ↦ by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv X hX, Matrix.mul_one])
    (funext₂ fun m t ↦ by
      dsimp only [pullbackBlockCode, pushforwardBlockCode]
      rw [pseudoInv_eq_inv_of_isUnit_det hX, Matrix.mul_assoc, Matrix.mul_nonsing_inv X hX,
        Matrix.mul_one])
  right_inv := pushforward_pullback_eq hX

/-- When `IsUnit X.det`, `pushforwardBlockCode X` preserves expected distortion exactly. -/
theorem expectedDistortion_pushforwardBlockCode [DecidableEq ν] {M L : ℕ}
    (μ_W : Measure (Matrix ι ν ℝ)) [IsProbabilityMeasure μ_W] {X : Matrix ν ν ℝ}
    (hX : IsUnit X.det) (C_W : BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L) :
    (pushforwardBlockCode X C_W).expectedDistortion (μ_W.map (· * X))
        (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) =
      C_W.expectedDistortion μ_W (fun W W_hat ↦ rawWMSE W W_hat X) := by
  rw [BlockSourceCode.expectedDistortion_def, BlockSourceCode.expectedDistortion_def]
  refine congrArg ((L : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [coord_expectedDistortion_eq_lintegral _ _
      (measurable_frobeniusSq_pair_cb measurable_fst measurable_snd) t,
    coord_expectedDistortion_eq_lintegral C_W μ_W
      (measurable_rawWMSE_pair_cb X measurable_fst measurable_snd) t,
    lintegral_map_coord_mse μ_W X (pushforwardBlockCode X C_W) t]
  refine lintegral_congr fun w ↦ ?_
  rw [BlockSourceCode.reconstruct_apply, BlockSourceCode.reconstruct_apply]
  dsimp only [pushforwardBlockCode]
  rw [show (fun s : Fin L ↦ w s * X * X⁻¹) = w from funext fun s ↦ by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv X hX, Matrix.mul_one],
    ← Matrix.sub_mul, rawWMSE_def]

/-- When `IsUnit X.det`, `pullbackBlockCode X` preserves expected distortion exactly. -/
theorem expectedDistortion_pullbackBlockCode_of_isUnit_det [DecidableEq ν] {M L : ℕ}
    (μ_W : Measure (Matrix ι ν ℝ)) [IsProbabilityMeasure μ_W] {X : Matrix ν ν ℝ}
    (hX : IsUnit X.det) (C_Y : BlockSourceCode (Matrix ι ν ℝ) (Matrix ι ν ℝ) M L) :
    (pullbackBlockCode X C_Y).expectedDistortion μ_W (fun W W_hat ↦ rawWMSE W W_hat X) =
      C_Y.expectedDistortion (μ_W.map (· * X)) (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) := by
  have h := expectedDistortion_pushforwardBlockCode μ_W hX (pullbackBlockCode X C_Y)
  rw [pushforward_pullback_eq hX C_Y] at h; exact h.symm

/-- Push forward a `W`-code's decoder by `(· * X)` to a `W`-encoded, `Y`-decoded block code. -/
def pushforwardDecoderBlockCode {M L : ℕ} (X : Matrix κ ν ℝ)
    (C_W : BlockSourceCode (Matrix ι κ ℝ) (Matrix ι κ ℝ) M L) :
    BlockSourceCode (Matrix ι κ ℝ) (Matrix ι ν ℝ) M L where
  encode := C_W.encode
  decode m t := C_W.decode m t * X
  measurable_encode := C_W.measurable_encode

/-- `pushforwardDecoderBlockCode X C_W` preserves expected distortion exactly. -/
theorem expectedDistortion_pushforwardDecoderBlockCode {M L : ℕ}
    (μ_W : Measure (Matrix ι κ ℝ)) (X : Matrix κ ν ℝ)
    (C_W : BlockSourceCode (Matrix ι κ ℝ) (Matrix ι κ ℝ) M L) :
    (pushforwardDecoderBlockCode X C_W).expectedDistortion μ_W
        (fun W Y_hat ↦ frobeniusSq (W * X - Y_hat)) =
      C_W.expectedDistortion μ_W (fun W W_hat ↦ rawWMSE W W_hat X) := by
  rw [BlockSourceCode.expectedDistortion_def, BlockSourceCode.expectedDistortion_def]
  refine congrArg ((L : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [coord_expectedDistortion_eq_lintegral _ μ_W
      (measurable_frobeniusSq_pair_cb ((measurable_mul_const_cb X).comp measurable_fst)
        measurable_snd) t,
    coord_expectedDistortion_eq_lintegral C_W μ_W
      (measurable_rawWMSE_pair_cb X measurable_fst measurable_snd) t]
  refine lintegral_congr fun w ↦ ?_
  rw [BlockSourceCode.reconstruct_apply, BlockSourceCode.reconstruct_apply]
  dsimp only [pushforwardDecoderBlockCode]; rw [← Matrix.sub_mul, rawWMSE_def]

/-- Operational block-code bit-rate achievability at distortion `D`. -/
def IsOperationalRateBits {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ρ : α → β → ℝ) (D R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M L : ℕ, 0 < M ∧ 0 < L ∧
    ∃ C : BlockSourceCode α β M L, C.rateBits < R + ε ∧ C.IsAdmissible μ ρ (D + ε)

/-- Every operationally achievable bit rate for `(Y = W * X, d_MSE)` transfers to `(W, d_WMSE)`. -/
theorem isOperationalRateBits_wmse_of_outputMSE
    (μ_W : Measure (Matrix ι κ ℝ)) [IsProbabilityMeasure μ_W] (X : Matrix κ ν ℝ) (D R : ℝ)
    (hY : IsOperationalRateBits (μ_W.map (· * X)) (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) D R) :
    IsOperationalRateBits μ_W (fun W W_hat ↦ rawWMSE W W_hat X) D R := by
  classical
  intro ε hε; obtain ⟨M, L, hM, hL, C_Y, hrate, hadm⟩ := hY ε hε
  exact ⟨M, L, hM, hL, pullbackBlockCode X C_Y, by rwa [rateBits_pullbackBlockCode],
    isAdmissible_pullbackBlockCode μ_W X C_Y hadm⟩

/-- For square invertible `X`, operational bit-rate achievability is equivalent. -/
theorem isOperationalRateBits_wmse_iff_outputMSE_of_isUnit_det [DecidableEq ν]
    (μ_W : Measure (Matrix ι ν ℝ)) [IsProbabilityMeasure μ_W]
    {X : Matrix ν ν ℝ} (hX : IsUnit X.det) (D R : ℝ) :
    IsOperationalRateBits μ_W (fun W W_hat ↦ rawWMSE W W_hat X) D R ↔
      IsOperationalRateBits (μ_W.map (· * X)) (fun Y Y_hat ↦ frobeniusSq (Y - Y_hat)) D R := by
  refine ⟨fun hW ε hε ↦ ?_, isOperationalRateBits_wmse_of_outputMSE μ_W X D R⟩
  obtain ⟨M, L, hM, hL, C_W, hrate, hadm⟩ := hW ε hε
  refine ⟨M, L, hM, hL, pushforwardBlockCode X C_W, by rwa [rateBits_pushforwardBlockCode], ?_⟩
  rw [BlockSourceCode.isAdmissible_iff, expectedDistortion_pushforwardBlockCode μ_W hX C_W]
  exact (BlockSourceCode.isAdmissible_iff _ _ _ _).mp hadm

/-- **Bochner & Lebesgue Distortion Equivalence for Any Random Matrix `W` with Gaussian Law**. -/
theorem expectedWMSE_eq_expectedMSE_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [DecidableEq κ]
    {P : Measure Ω} {W : Ω → Matrix ι κ ℝ} {σ_w : ℝ}
    (hW : HasLaw W (iidGaussianMatrixMeasure ι κ σ_w) P)
    (W_hat : Ω → Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    HasLaw (fun ω ↦ W ω * X) ((iidGaussianMatrixMeasure ι κ σ_w).map (· * X)) P ∧
      expectedWMSE P W W_hat X =
        expectedMSE P (fun ω ↦ W ω * X) (fun ω ↦ W_hat ω * X) ∧
      (∫⁻ ω, ENNReal.ofReal (rawWMSE (W ω) (W_hat ω) X) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (frobeniusSq (W ω * X - W_hat ω * X)) ∂P := by
  refine ⟨⟨(measurable_mul_const_cb X).comp_aemeasurable hW.aemeasurable, by
      change Measure.map ((fun M : Matrix ι κ ℝ ↦ M * X) ∘ W) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_mul_const_cb X).aemeasurable
        hW.aemeasurable, hW.map_eq]⟩,
    expectedWMSE_eq_expectedMSE_mul P W W_hat X,
    lintegral_congr fun ω ↦ by rw [rawWMSE_def, Matrix.sub_mul]⟩

/-- For integrable `rawWMSE`, Lebesgue expectation equals `ENNReal.ofReal (expectedWMSE ...)`. -/
theorem lintegral_rawWMSE_eq_ofReal_expectedWMSE {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W W_hat : Ω → Matrix ι κ ℝ} {X : Matrix κ ν ℝ}
    (hint : Integrable (fun ω ↦ rawWMSE (W ω) (W_hat ω) X) P) :
    (∫⁻ ω, ENNReal.ofReal (rawWMSE (W ω) (W_hat ω) X) ∂P) =
      ENNReal.ofReal (expectedWMSE P W W_hat X) := by
  rw [expectedWMSE_def]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun ω ↦ rawWMSE_nonneg (W ω) (W_hat ω) X)).symm

/-- Any Gaussian-law random matrix `W` has integrable zero-reconstruction WMSE. -/
theorem integrable_rawWMSE_zero_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [DecidableEq κ] {P : Measure Ω} {W : Ω → Matrix ι κ ℝ} {σ_w : ℝ}
    (hW : HasLaw W (iidGaussianMatrixMeasure ι κ σ_w) P) (X : Matrix κ ν ℝ) :
    Integrable (fun ω ↦ rawWMSE (W ω) 0 X) P := by
  refine (integrable_map_measure
    (measurable_rawWMSE_pair_cb X measurable_id measurable_const).aestronglyMeasurable
    hW.aemeasurable).mp ?_
  change Integrable (fun M : Matrix ι κ ℝ ↦ rawWMSE M 0 X) (P.map W)
  rw [hW.map_eq, show (fun M : Matrix ι κ ℝ ↦ rawWMSE M 0 X) =
    fun M ↦ ∑ i : ι, ∑ k : ν, ((M * X) i k) ^ 2 from by ext M; simp [rawWMSE_def, frobeniusSq_def]]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ ?_
  have hLp : MemLp (fun M : Matrix ι κ ℝ ↦ (M * X) i k) 2 (iidGaussianMatrixMeasure ι κ σ_w) := by
    rw [iidGaussianMatrixMeasure_def, show (fun M : Matrix ι κ ℝ ↦ (M * X) i k) =
      fun M ↦ ∑ j : κ, X j k * M i j from by ext M; simp [Matrix.mul_apply, mul_comm]]
    exact memLp_finsetSum Finset.univ fun j _ ↦
      (TauCeti.Probability.memLp_apply_matrixNormalMeasure _ _ _ i j 2).const_mul (X j k)
  simpa only [Real.norm_eq_abs, sq_abs] using hLp.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)

end BlockCodeCorrespondence

end Papers.arxiv_2606_12876
