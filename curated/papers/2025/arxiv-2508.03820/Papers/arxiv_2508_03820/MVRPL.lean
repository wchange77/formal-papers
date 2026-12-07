/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Abdurakhmon Sadiev, Yury
   Demidovich, Fawaz S Al-Qahtani, Peter Richtárik, "Bernoulli-LoRA: A Theoretical Framework for
   Randomized Low-Rank Adaptation", arXiv:2508.03820 (v1), https://arxiv.org/abs/2508.03820.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03820.MVR

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Bernoulli-LoRA-MVR: Polyak–Łojasiewicz Linear Convergence

Formalizes Theorem `\label{th:B-LORA-MVR-PL}` (Appendix C.3, lines 1679–1713) of
`arXiv_p-lora.tex` (`arXiv:2508.03820v1`):

- **Exact printed PL convergence rate (`mvr_pl`)**: proves linear convergence to the
  variance floor `(b σ^2 / ((2 - b) μ)) * (λ_max^p / λ_min^p)` under stepsize
  `0 < γ ≤ min(1 / (L (1 + √(2 (1 - b)^2 λ_max^p / (b (2 - b))))), b / (2 μ λ_min^p))`,
  combining a telescoping Hilbert-space parallelogram recursion
  (`mvr_est_error_le_parallelogram`) for `0 < b ≤ 1/2` with backward upper-triangular
  variation of constants (`upperTri_recursion_le`) on
  `(\label{lem:descent_lemma_page}, \label{lem:aux_lem_mvr})` for `1/2 < b ≤ 1`.

## Source correspondence

Corresponds to Theorem `\label{th:B-LORA-MVR-PL}`
(`arXiv_p-lora.tex`, lines 1679–1713).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2508_03820

section BernoulliLoraMVRPL

open scoped Matrix.Norms.Frobenius

private lemma lambdaMaxP_le_one_of_proj_mvr {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : matIntegral (fun ω ↦ leftProj (B ω)) P = HbarB)
    (hHA_eq : matIntegral (fun ω ↦ rightProj (A ω)) P = HbarA) :
    lambdaMaxP p HbarB hHB HbarA hHA ≤ 1 := by
  have hBp := matIntegral_proj_isHermitian_posSemidef_le_one (fun ω ↦ leftProj (B ω))
    (matIntegrable_leftProj (P := P) hB) (fun ω ↦ (isHermitian_leftProj (B ω)).isSymm)
    (fun ω ↦ posSemidef_leftProj (B ω)) (fun ω ↦ leftProj_le_one (B ω))
  have hAp := matIntegral_proj_isHermitian_posSemidef_le_one (fun ω ↦ rightProj (A ω))
    (matIntegrable_rightProj (P := P) hA) (fun ω ↦ (isHermitian_rightProj (A ω)).isSymm)
    (fun ω ↦ posSemidef_rightProj (A ω)) (fun ω ↦ rightProj_le_one (A ω))
  have hB1 : matMaxEig HbarB hHB ≤ 1 := by
    rw [← matMaxEig_congr_mvr hBp.1 hHB hHB_eq]
    exact matMaxEig_le_one_of_le_one hBp.1 hBp.2.2
  have hA1 : matMaxEig HbarA hHA ≤ 1 := by
    rw [← matMaxEig_congr_mvr hAp.1 hHA hHA_eq]
    exact matMaxEig_le_one_of_le_one hAp.1 hAp.2.2
  rw [lambdaMaxP_def]
  nlinarith

private lemma sampleVariance_gradXi_le_mvr {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {m n : ℕ} {L σ : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hgradXi_m : Measurable (Function.uncurry gradXi))
    {D : Measure Ξ} [SFinite D] (hbv : BoundedVariance D grad σ gradXi)
    {W : Ω → Matrix (Fin m) (Fin n) ℝ} (hWm : Measurable W) :
    Integrable (fun ω ↦ ∫ x, ‖gradXi x (W ω) - grad (W ω)‖ ^ 2 ∂D) P ∧
      ∫ ω, (∫ x, ‖gradXi x (W ω) - grad (W ω)‖ ^ 2 ∂D) ∂P ≤ σ ^ 2 := by
  have hgrad_m := (measurable_of_hasLipschitzGrad hsmooth).2
  let ψ : Ω × Ξ → ℝ := fun p ↦ ‖gradXi p.2 (W p.1) - grad (W p.1)‖ ^ 2
  have hψ_m : Measurable ψ := by
    have hcomp : ψ = fun p ↦ ‖matToEucl m n (gradXi p.2 (W p.1) - grad (W p.1))‖ ^ 2 := by
      funext p; rw [norm_matToEucl]
    rw [hcomp]
    refine (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp ?_)
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp
      (hgradXi_m.comp (measurable_snd.prodMk (hWm.comp measurable_fst)))).sub
      ((Matrix.measurable_apply (i := i) (j := j)).comp (hgrad_m.comp (hWm.comp measurable_fst)))
  have hint : Integrable (fun ω ↦ ∫ x, ‖gradXi x (W ω) - grad (W ω)‖ ^ 2 ∂D) P := by
    refine Integrable.mono' (integrable_const (σ ^ 2))
      hψ_m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (hbv.2 (W ω)).2.2
  refine ⟨hint, ?_⟩
  have hm := integral_mono hint (integrable_const (σ ^ 2)) fun ω ↦ (hbv.2 (W ω)).2.2
  rwa [integral_const, probReal_univ, one_smul] at hm

private lemma mvr_est_error_pointwise_parallelogram {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {m n : ℕ} {L σ : ℝ}
    {fXi : Ξ → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmoothXi : ∀ x : Ξ, TauCeti.HasLipschitzGrad L (fXi x) (gradXi x))
    (hgradXi_m : Measurable (Function.uncurry gradXi))
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    (hbv : BoundedVariance (P.map ξ) grad σ gradXi)
    {b : ℝ} (hb1 : b ≤ 1) (gPrev wPrev wNext : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, ‖mvrGradUpdate gradXi b gPrev wPrev wNext (ξ ω) - grad wNext‖ ^ 2 ∂P ≤
      (1 - b) ^ 2 * ‖gPrev - grad wPrev‖ ^ 2 + (1 - b) * L ^ 2 * ‖wNext - wPrev‖ ^ 2 +
        b * (∫ x, ‖gradXi x wNext - grad wNext‖ ^ 2 ∂(P.map ξ)) -
        b * (1 - b) * (∫ x, ‖gradXi x wPrev - grad wPrev‖ ^ 2 ∂(P.map ξ)) := by
  let D : Measure Ξ := P.map ξ
  have hD_prob : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr inferInstance
  let φ : Ξ → ℝ := fun x ↦ ‖mvrGradUpdate gradXi b gPrev wPrev wNext x - grad wNext‖ ^ 2
  have hupd_x : Measurable (fun x : Ξ ↦ mvrGradUpdate gradXi b gPrev wPrev wNext x) :=
    (measurable_mvrGradUpdate hgradXi_m b).comp
      ((measurable_const (a := (gPrev, wPrev, wNext))).prodMk measurable_id)
  have hφ_m : Measurable φ := by
    have hcomp : φ = fun x ↦ ‖matToEucl m n
        (mvrGradUpdate gradXi b gPrev wPrev wNext x - grad wNext)‖ ^ 2 := by
      funext x; rw [norm_matToEucl]
    rw [hcomp]
    refine (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp ?_)
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp hupd_x).sub measurable_const
  have hmap_int : ∫ ω, φ (ξ ω) ∂P = ∫ x, φ x ∂D :=
    (integral_map hξ.aemeasurable hφ_m.stronglyMeasurable.aestronglyMeasurable).symm
  change ∫ ω, φ (ξ ω) ∂P ≤ _
  rw [hmap_int]
  have hnext_lp : MatMemLpTwo (fun x ↦ gradXi x wNext) D := (hbv.2 wNext).1
  have hprev_lp : MatMemLpTwo (fun x ↦ gradXi x wPrev) D := (hbv.2 wPrev).1
  have hnext_bar : matIntegral (fun x ↦ gradXi x wNext) D = grad wNext := (hbv.2 wNext).2.1
  have hprev_bar : matIntegral (fun x ↦ gradXi x wPrev) D = grad wPrev := (hbv.2 wPrev).2.1
  let u : Matrix (Fin m) (Fin n) ℝ := (1 - b) • (gPrev - grad wPrev)
  let U₁ : Ξ → Matrix (Fin m) (Fin n) ℝ := fun x ↦ gradXi x wNext - grad wNext
  let U₀ : Ξ → Matrix (Fin m) (Fin n) ℝ := fun x ↦ gradXi x wPrev - grad wPrev
  let Y : Ξ → Matrix (Fin m) (Fin n) ℝ := fun x ↦ U₁ x - (1 - b) • U₀ x
  have hsplit : ∀ x : Ξ, mvrGradUpdate gradXi b gPrev wPrev wNext x - grad wNext = u + Y x := by
    intro x; ext i j
    simp only [mvrGradUpdate_def, Y, U₁, U₀, u, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  have hU1_lp : MatMemLpTwo U₁ D := fun i j ↦ (hnext_lp i j).sub (memLp_const _)
  have hU0_lp : MatMemLpTwo U₀ D := fun i j ↦ (hprev_lp i j).sub (memLp_const _)
  have hY_lp : MatMemLpTwo Y D := fun i j ↦ (hU1_lp i j).sub ((hU0_lp i j).const_mul (1 - b))
  have hY_int : MatIntegrable Y D := hY_lp.matIntegrable
  have hY_bar : matIntegral Y D = 0 := by
    ext i j; rw [matIntegral_apply, Matrix.zero_apply]
    have hU1_0 : ∫ x, U₁ x i j ∂D = 0 := by
      change ∫ x, (gradXi x wNext i j - grad wNext i j) ∂D = 0
      rw [integral_sub (hnext_lp.matIntegrable i j) (integrable_const _), integral_const,
        probReal_univ, one_smul]
      have hn : ∫ x, gradXi x wNext i j ∂D = grad wNext i j := congrFun (congrFun hnext_bar i) j
      rw [hn, sub_self]
    have hU0_0 : ∫ x, U₀ x i j ∂D = 0 := by
      change ∫ x, (gradXi x wPrev i j - grad wPrev i j) ∂D = 0
      rw [integral_sub (hprev_lp.matIntegrable i j) (integrable_const _), integral_const,
        probReal_univ, one_smul]
      have hp : ∫ x, gradXi x wPrev i j ∂D = grad wPrev i j := congrFun (congrFun hprev_bar i) j
      rw [hp, sub_self]
    change ∫ x, (U₁ x i j - (1 - b) * U₀ x i j) ∂D = 0
    rw [integral_sub (hU1_lp.matIntegrable i j) (((hU0_lp i j).const_mul (1 - b)).integrable
        one_le_two), integral_const_mul, hU1_0, hU0_0, mul_zero, sub_zero]
  have hexp : ∀ x : Ξ, φ x = ‖u‖ ^ 2 + 2 * ⟪u, Y x⟫_ℝ + ‖Y x‖ ^ 2 := fun x ↦ by
    dsimp only [φ]; rw [hsplit x, norm_add_sq_real]
  simp_rw [hexp]
  have hi1 : Integrable (fun _ : Ξ ↦ ‖u‖ ^ 2) D := integrable_const _
  have hi2 : Integrable (fun x : Ξ ↦ 2 * ⟪u, Y x⟫_ℝ) D := by
    have hcomp : (fun x : Ξ ↦ ⟪u, Y x⟫_ℝ) =
        fun x ↦ (innerSL ℝ (matToEucl m n u)) (matToEucl m n (Y x)) :=
      funext fun x ↦ (inner_matToEucl u (Y x)).symm
    have hinn : Integrable (fun x : Ξ ↦ ⟪u, Y x⟫_ℝ) D := by
      rw [hcomp]
      exact (innerSL ℝ (matToEucl m n u)).integrable_comp
        (matIntegrable_iff_integrable_matToEucl.mp hY_int)
    exact hinn.const_mul 2
  have hi3 : Integrable (fun x : Ξ ↦ ‖Y x‖ ^ 2) D := MatMemLpTwo.integrable_norm_sq hY_lp
  have h1 : ∫ x, (‖u‖ ^ 2 + 2 * ⟪u, Y x⟫_ℝ + ‖Y x‖ ^ 2) ∂D =
      (∫ x, (‖u‖ ^ 2 + 2 * ⟪u, Y x⟫_ℝ) ∂D) + ∫ x, ‖Y x‖ ^ 2 ∂D :=
    integral_add (hi1.add hi2) hi3
  have h2 : ∫ x, (‖u‖ ^ 2 + 2 * ⟪u, Y x⟫_ℝ) ∂D =
      (∫ _ : Ξ, ‖u‖ ^ 2 ∂D) + ∫ x, 2 * ⟪u, Y x⟫_ℝ ∂D :=
    integral_add hi1 hi2
  rw [h1, h2, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_inner_left_matIntegral u hY_int, hY_bar, inner_zero_right, mul_zero, add_zero]
  have hu_sq : ‖u‖ ^ 2 = (1 - b) ^ 2 * ‖gPrev - grad wPrev‖ ^ 2 := by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hpara : ∀ x : Ξ, ‖Y x‖ ^ 2 =
      b * ‖U₁ x‖ ^ 2 - b * (1 - b) * ‖U₀ x‖ ^ 2 + (1 - b) * ‖U₁ x - U₀ x‖ ^ 2 := fun x ↦ by
    dsimp only [Y]
    have h1 := norm_sub_sq_real (U₁ x) ((1 - b) • U₀ x)
    have h2 := norm_sub_sq_real (U₁ x) (U₀ x)
    have hinn : ⟪U₁ x, (1 - b) • U₀ x⟫_ℝ = (1 - b) * ⟪U₁ x, U₀ x⟫_ℝ := by
      rw [← inner_matToEucl, ← inner_matToEucl, (matToEucl m n).map_smul]
      exact real_inner_smul_right (matToEucl m n (U₁ x)) (matToEucl m n (U₀ x)) (1 - b)
    have hnsm : ‖(1 - b) • U₀ x‖ ^ 2 = (1 - b) ^ 2 * ‖U₀ x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hinn, hnsm] at h1
    nlinarith [h1, h2]
  have hU1_i : Integrable (fun x : Ξ ↦ ‖U₁ x‖ ^ 2) D := MatMemLpTwo.integrable_norm_sq hU1_lp
  have hU0_i : Integrable (fun x : Ξ ↦ ‖U₀ x‖ ^ 2) D := MatMemLpTwo.integrable_norm_sq hU0_lp
  have hV_lp : MatMemLpTwo (fun x ↦ U₁ x - U₀ x) D := fun i j ↦ (hU1_lp i j).sub (hU0_lp i j)
  have hV_i : Integrable (fun x : Ξ ↦ ‖U₁ x - U₀ x‖ ^ 2) D := MatMemLpTwo.integrable_norm_sq hV_lp
  have hY_eq : ∫ x, ‖Y x‖ ^ 2 ∂D = b * (∫ x, ‖U₁ x‖ ^ 2 ∂D) -
      b * (1 - b) * (∫ x, ‖U₀ x‖ ^ 2 ∂D) + (1 - b) * (∫ x, ‖U₁ x - U₀ x‖ ^ 2 ∂D) := by
    simp_rw [hpara]
    have hp1 : ∫ x, (b * ‖U₁ x‖ ^ 2 - b * (1 - b) * ‖U₀ x‖ ^ 2 +
        (1 - b) * ‖U₁ x - U₀ x‖ ^ 2) ∂D =
        (∫ x, (b * ‖U₁ x‖ ^ 2 - b * (1 - b) * ‖U₀ x‖ ^ 2) ∂D) +
          ∫ x, (1 - b) * ‖U₁ x - U₀ x‖ ^ 2 ∂D :=
      integral_add ((hU1_i.const_mul b).sub (hU0_i.const_mul (b * (1 - b))))
        (hV_i.const_mul (1 - b))
    have hp2 : ∫ x, (b * ‖U₁ x‖ ^ 2 - b * (1 - b) * ‖U₀ x‖ ^ 2) ∂D =
        (∫ x, b * ‖U₁ x‖ ^ 2 ∂D) - ∫ x, b * (1 - b) * ‖U₀ x‖ ^ 2 ∂D :=
      integral_sub (hU1_i.const_mul b) (hU0_i.const_mul (b * (1 - b)))
    rw [hp1, hp2, integral_const_mul, integral_const_mul, integral_const_mul]
  let Z : Ξ → Matrix (Fin m) (Fin n) ℝ := fun x ↦ gradXi x wNext - gradXi x wPrev
  let zBar : Matrix (Fin m) (Fin n) ℝ := grad wNext - grad wPrev
  have hZ_lp : MatMemLpTwo Z D := fun i j ↦ (hnext_lp i j).sub (hprev_lp i j)
  have hZ_int : MatIntegrable Z D := hZ_lp.matIntegrable
  have hZ_bar : matIntegral Z D = zBar := by
    ext i j; rw [matIntegral_apply]
    change ∫ x, (gradXi x wNext i j - gradXi x wPrev i j) ∂D = zBar i j
    rw [integral_sub (hnext_lp.matIntegrable i j) (hprev_lp.matIntegrable i j)]
    have hn : ∫ x, gradXi x wNext i j ∂D = grad wNext i j := congrFun (congrFun hnext_bar i) j
    have hp : ∫ x, gradXi x wPrev i j ∂D = grad wPrev i j := congrFun (congrFun hprev_bar i) j
    rw [hn, hp]; rfl
  have hV_eq_Z : ∀ x : Ξ, U₁ x - U₀ x = Z x - zBar := fun x ↦ by
    ext i j; simp only [U₁, U₀, Z, zBar, Matrix.sub_apply]; ring
  have hV_le : ∫ x, ‖U₁ x - U₀ x‖ ^ 2 ∂D ≤ L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
    simp_rw [hV_eq_Z]
    have hexpZ : ∀ x : Ξ, ‖Z x - zBar‖ ^ 2 = ‖Z x‖ ^ 2 - 2 * ⟪zBar, Z x⟫_ℝ + ‖zBar‖ ^ 2 :=
      fun x ↦ by rw [real_inner_comm]; exact norm_sub_sq_real (Z x) zBar
    have hZi1 : Integrable (fun x : Ξ ↦ ‖Z x‖ ^ 2) D := MatMemLpTwo.integrable_norm_sq hZ_lp
    have hZi2 : Integrable (fun x : Ξ ↦ 2 * ⟪zBar, Z x⟫_ℝ) D := by
      have hcomp : (fun x : Ξ ↦ ⟪zBar, Z x⟫_ℝ) =
          fun x ↦ (innerSL ℝ (matToEucl m n zBar)) (matToEucl m n (Z x)) :=
        funext fun x ↦ (inner_matToEucl zBar (Z x)).symm
      have hinn : Integrable (fun x : Ξ ↦ ⟪zBar, Z x⟫_ℝ) D := by
        rw [hcomp]
        exact (innerSL ℝ (matToEucl m n zBar)).integrable_comp
          (matIntegrable_iff_integrable_matToEucl.mp hZ_int)
      exact hinn.const_mul 2
    simp_rw [hexpZ]
    have hz1 : ∫ x, (‖Z x‖ ^ 2 - 2 * ⟪zBar, Z x⟫_ℝ + ‖zBar‖ ^ 2) ∂D =
        (∫ x, (‖Z x‖ ^ 2 - 2 * ⟪zBar, Z x⟫_ℝ) ∂D) + ∫ _ : Ξ, ‖zBar‖ ^ 2 ∂D :=
      integral_add (hZi1.sub hZi2) (integrable_const _)
    have hz2 : ∫ x, (‖Z x‖ ^ 2 - 2 * ⟪zBar, Z x⟫_ℝ) ∂D =
        (∫ x, ‖Z x‖ ^ 2 ∂D) - ∫ x, 2 * ⟪zBar, Z x⟫_ℝ ∂D :=
      integral_sub hZi1 hZi2
    rw [hz1, hz2, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_inner_left_matIntegral zBar hZ_int, hZ_bar, real_inner_self_eq_norm_sq]
    have hZ_lip : ∫ x, ‖Z x‖ ^ 2 ∂D ≤ L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
      have hm := integral_mono hZi1 (integrable_const _) fun x ↦ by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) ((hsmoothXi x).lipschitz wNext wPrev) 2
        rwa [mul_pow] at hsq
      rwa [integral_const, probReal_univ, one_smul] at hm
    linarith [sq_nonneg ‖zBar‖]
  have hmulV := mul_le_mul_of_nonneg_left hV_le (sub_nonneg.mpr hb1)
  linarith [hu_sq, hY_eq, hmulV]

private lemma mvr_est_error_le_parallelogram {Ω Ξ : Type*} {m𝒢 m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm𝒢 : m𝒢 ≤ m₀)
    {m n : ℕ} {L σ : ℝ}
    {fXi : Ξ → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hsmoothXi : ∀ x : Ξ, TauCeti.HasLipschitzGrad L (fXi x) (gradXi x))
    (hgradXi_m : Measurable (Function.uncurry gradXi))
    {gPrev wPrev wNext : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hgPrev_m : Measurable[m𝒢] gPrev) (hwPrev_m : Measurable[m𝒢] wPrev)
    (hwNext_m : Measurable[m𝒢] wNext)
    (hgPrev_lp : MatMemLpTwo gPrev P) (hwPrev_lp : MatMemLpTwo wPrev P)
    (hwNext_lp : MatMemLpTwo wNext P)
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    (hbv : BoundedVariance (P.map ξ) grad σ gradXi)
    (hind : Indep (MeasurableSpace.comap ξ inferInstance) m𝒢 P)
    {b : ℝ} (hb1 : b ≤ 1) :
    ∫ ω, ‖mvrGradUpdate gradXi b (gPrev ω) (wPrev ω) (wNext ω) (ξ ω) -
        grad (wNext ω)‖ ^ 2 ∂P ≤
      (1 - b) ^ 2 * ∫ ω, ‖gPrev ω - grad (wPrev ω)‖ ^ 2 ∂P +
        (1 - b) * L ^ 2 * ∫ ω, ‖wNext ω - wPrev ω‖ ^ 2 ∂P +
        b * (∫ ω, (∫ x, ‖gradXi x (wNext ω) - grad (wNext ω)‖ ^ 2 ∂(P.map ξ)) ∂P) -
        b * (1 - b) * (∫ ω, (∫ x, ‖gradXi x (wPrev ω) - grad (wPrev ω)‖ ^ 2 ∂(P.map ξ)) ∂P) := by
  have _ : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr inferInstance
  let X : Ω → Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin m) (Fin n) ℝ := fun ω ↦ (gPrev ω, wPrev ω, wNext ω)
  have hX : Measurable[m𝒢] X := hgPrev_m.prodMk (hwPrev_m.prodMk hwNext_m)
  let S := (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
    Matrix (Fin m) (Fin n) ℝ) × Ξ
  let φ : S → ℝ := fun z ↦ ‖mvrGradUpdate gradXi b z.1.1 z.1.2.1 z.1.2.2 z.2 - grad z.1.2.2‖ ^ 2
  have hupd_m := measurable_mvrGradUpdate hgradXi_m b
  have hgrad_m := (measurable_of_hasLipschitzGrad hsmooth).2
  have hφ_m : Measurable φ := by
    have hcomp : φ = fun z ↦ ‖matToEucl m n
        (mvrGradUpdate gradXi b z.1.1 z.1.2.1 z.1.2.2 z.2 - grad z.1.2.2)‖ ^ 2 := by
      funext z; rw [norm_matToEucl]
    rw [hcomp]
    have hwNext_z : Measurable (fun z : S ↦ z.1.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    refine (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp ?_)
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp hupd_m).sub
      ((Matrix.measurable_apply (i := i) (j := j)).comp (hgrad_m.comp hwNext_z))
  have hwPrev_m0 : Measurable wPrev := hwPrev_m.mono hm𝒢 le_rfl
  have hwNext_m0 : Measurable wNext := hwNext_m.mono hm𝒢 le_rfl
  let gNext : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦
    mvrGradUpdate gradXi b (gPrev ω) (wPrev ω) (wNext ω) (ξ ω)
  have hgNext_m : Measurable gNext := hupd_m.comp ((hX.mono hm𝒢 le_rfl).prodMk hξ)
  have hgNext_lp : MatMemLpTwo gNext P :=
    matMemLpTwo_mvrGradUpdate_step hsmoothXi hgradXi_m hwPrev_m0 hwNext_m0
      hgPrev_lp hwPrev_lp hwNext_lp hξ hbv b hgNext_m (fun _ ↦ rfl)
  have hgrad_lp_of : ∀ {w : Ω → Matrix (Fin m) (Fin n) ℝ}, Measurable w → MatMemLpTwo w P →
      MatMemLpTwo (fun ω ↦ grad (w ω)) P := fun {w} hwm hwlp ↦ by
    rw [matMemLpTwo_iff_memLp_matToEucl]
    have hw_e := (matMemLpTwo_iff_memLp_matToEucl.mp hwlp).norm.const_mul L
    have hdom : MemLp (fun ω ↦ ‖grad 0‖ + L * ‖matToEucl m n (w ω)‖) 2 P :=
      (memLp_const ‖grad 0‖).add hw_e
    have hm_e := (measurable_matToEucl m n).comp (hgrad_m.comp hwm)
    refine hdom.mono hm_e.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    rw [norm_matToEucl, Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg hsmooth.nonneg (norm_nonneg _))), norm_matToEucl]
    have hsub : grad (w ω) = (grad (w ω) - grad 0) + grad 0 := by abel
    calc
      ‖grad (w ω)‖ = ‖(grad (w ω) - grad 0) + grad 0‖ := by rw [← hsub]
      _ ≤ ‖grad (w ω) - grad 0‖ + ‖grad 0‖ := norm_add_le _ _
      _ ≤ L * ‖w ω - 0‖ + ‖grad 0‖ := by gcongr; exact hsmooth.lipschitz (w ω) 0
      _ = ‖grad 0‖ + L * ‖w ω‖ := by rw [sub_zero]; ring
  have hint : Integrable (fun ω ↦ φ (X ω, ξ ω)) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦
      (hgNext_lp i j).sub (hgrad_lp_of hwNext_m0 hwNext_lp i j))
  have hae := condExp_comp_ae_le_of_indep hm𝒢 hX hξ hind hφ_m.stronglyMeasurable hint fun x ↦ by
    have hpt := mvr_est_error_pointwise_parallelogram hsmoothXi hgradXi_m measurable_id
      (by simpa only [Measure.map_id] using hbv) hb1 x.1 x.2.1 x.2.2
    simpa only [id_eq, Measure.map_id] using hpt
  have hS_next := sampleVariance_gradXi_le_mvr (P := P) hsmooth hgradXi_m hbv hwNext_m0
  have hS_prev := sampleVariance_gradXi_le_mvr (P := P) hsmooth hgradXi_m hbv hwPrev_m0
  have hdiffG_sq : Integrable (fun ω ↦ ‖gPrev ω - grad (wPrev ω)‖ ^ 2) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦
      (hgPrev_lp i j).sub (hgrad_lp_of hwPrev_m0 hwPrev_lp i j))
  have hdiffW_sq : Integrable (fun ω ↦ ‖wNext ω - wPrev ω‖ ^ 2) P :=
    MatMemLpTwo.integrable_norm_sq (fun i j ↦ (hwNext_lp i j).sub (hwPrev_lp i j))
  have hiA : Integrable (fun ω ↦ (1 - b) ^ 2 * ‖gPrev ω - grad (wPrev ω)‖ ^ 2 +
      (1 - b) * L ^ 2 * ‖wNext ω - wPrev ω‖ ^ 2) P :=
    (hdiffG_sq.const_mul ((1 - b) ^ 2)).add (hdiffW_sq.const_mul ((1 - b) * L ^ 2))
  have hiB : Integrable (fun ω ↦ (1 - b) ^ 2 * ‖gPrev ω - grad (wPrev ω)‖ ^ 2 +
      (1 - b) * L ^ 2 * ‖wNext ω - wPrev ω‖ ^ 2 +
      b * ∫ x, ‖gradXi x (wNext ω) - grad (wNext ω)‖ ^ 2 ∂(P.map ξ)) P :=
    hiA.add (hS_next.1.const_mul b)
  have hrhs_int : Integrable (fun ω ↦ (1 - b) ^ 2 * ‖gPrev ω - grad (wPrev ω)‖ ^ 2 +
      (1 - b) * L ^ 2 * ‖wNext ω - wPrev ω‖ ^ 2 +
      b * (∫ x, ‖gradXi x (wNext ω) - grad (wNext ω)‖ ^ 2 ∂(P.map ξ)) -
      b * (1 - b) * (∫ x, ‖gradXi x (wPrev ω) - grad (wPrev ω)‖ ^ 2 ∂(P.map ξ))) P :=
    hiB.sub (hS_prev.1.const_mul (b * (1 - b)))
  have hmono := integral_mono_ae integrable_condExp hrhs_int hae
  rw [integral_condExp hm𝒢, integral_sub hiB (hS_prev.1.const_mul (b * (1 - b))),
    integral_add hiA (hS_next.1.const_mul b),
    integral_add (hdiffG_sq.const_mul ((1 - b) ^ 2)) (hdiffW_sq.const_mul ((1 - b) * L ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  exact hmono

private lemma mvr_pl_step_coeff_case1 {γ L b lamMax r : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (hb0 : 0 < b) (hb_half : b ≤ 1 / 2) (hlam0 : 0 ≤ lamMax) (hlam1 : lamMax ≤ 1)
    (hr_le : r ≤ b / 2)
    (hγ1 : γ ≤ 1 / (L * (1 + √(2 * (1 - b) ^ 2 / (b * (2 - b)) * lamMax)))) :
    (γ * lamMax / 2 / (1 - r - (1 - b) ^ 2)) * (1 - b) * L ^ 2 ≤ 1 / (2 * γ) - L / 2 := by
  have h2b : 0 < 2 - b := by linarith
  have h3b : 0 < 3 - 2 * b := by linarith
  have hden_r : b * (3 - 2 * b) / 2 ≤ 1 - r - (1 - b) ^ 2 := by nlinarith
  have hcE_le : γ * lamMax / 2 / (1 - r - (1 - b) ^ 2) ≤ γ * lamMax / (b * (3 - 2 * b)) := by
    have h1 := div_le_div_of_nonneg_left (div_nonneg (mul_nonneg hγ.le hlam0) zero_le_two)
      (by positivity : 0 < b * (3 - 2 * b) / 2) hden_r
    have heq : γ * lamMax / 2 / (b * (3 - 2 * b) / 2) = γ * lamMax / (b * (3 - 2 * b)) := by
      field_simp [hb0.ne', h3b.ne']
    linarith
  suffices h : (γ * lamMax / (b * (3 - 2 * b))) * (1 - b) * L ^ 2 ≤ 1 / (2 * γ) - L / 2 by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcE_le (by linarith))
      (sq_nonneg L)).trans h
  set S := √(2 * (1 - b) ^ 2 / (b * (2 - b)) * lamMax)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = 2 * (1 - b) ^ 2 / (b * (2 - b)) * lamMax :=
    Real.sq_sqrt (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
      (mul_pos hb0 h2b).le) hlam0)
  have hx_le : γ * L * (1 + S) ≤ 1 := by
    have hm := (le_div_iff₀ (mul_pos hL (by linarith : 0 < 1 + S))).mp hγ1
    linarith
  suffices hquad : 2 * (1 - b) * lamMax / (b * (3 - 2 * b)) * (γ * L) ^ 2 ≤ 1 - γ * L by
    have hdiv := div_le_div_of_nonneg_right hquad (by positivity : 0 ≤ 2 * γ)
    have hlhs : 2 * (1 - b) * lamMax / (b * (3 - 2 * b)) * (γ * L) ^ 2 / (2 * γ) =
        γ * lamMax / (b * (3 - 2 * b)) * (1 - b) * L ^ 2 := by
      field_simp [hγ.ne', hb0.ne', h3b.ne']
    have hrhs : (1 - γ * L) / (2 * γ) = 1 / (2 * γ) - L / 2 := by field_simp [hγ.ne']
    linarith
  have hcoef_le : 2 * (1 - b) * lamMax / (b * (3 - 2 * b)) ≤ S * (1 + S) := by
    have hb1_pos : 0 < 1 - b := by linarith
    have hrew : 2 * (1 - b) * lamMax / (b * (3 - 2 * b)) =
        S ^ 2 * ((2 - b) / ((1 - b) * (3 - 2 * b))) := by
      rw [hS_sq]; field_simp [hb0.ne', h2b.ne', hb1_pos.ne', h3b.ne']
    rw [hrew]
    rcases hS0.eq_or_lt with hS_eq | _
    · rw [← hS_eq]; simp
    · suffices hlin : S * ((2 - b) / ((1 - b) * (3 - 2 * b))) ≤ 1 + S by nlinarith
      rw [← mul_div_assoc, div_le_iff₀ (mul_pos hb1_pos h3b)]
      rcases le_or_gt (-1 + 4 * b - 2 * b ^ 2) 0 with hneg | hpos
      · have : S * (-1 + 4 * b - 2 * b ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS0 hneg
        nlinarith
      · have hb_ge : 1 / 4 ≤ b := by nlinarith
        have hS_le2 : S ≤ 2 := by
          refine (sq_le_sq₀ hS0 zero_le_two).mp ?_
          rw [hS_sq]
          have hlam_le : 2 * (1 - b) ^ 2 / (b * (2 - b)) * lamMax ≤
              2 * (1 - b) ^ 2 / (b * (2 - b)) :=
            mul_le_of_le_one_right (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
              (mul_pos hb0 h2b).le) hlam1
          have hrat : 2 * (1 - b) ^ 2 / (b * (2 - b)) ≤ 4 := by
            rw [div_le_iff₀ (mul_pos hb0 h2b)]
            nlinarith [sq_nonneg (4 * b - 1), hb_ge, hb_half]
          linarith
        nlinarith
  have hx0 : 0 ≤ γ * L := mul_nonneg hγ.le hL.le
  have hmul1 : 2 * (1 - b) * lamMax / (b * (3 - 2 * b)) * (γ * L) ^ 2 ≤
      S * (1 + S) * (γ * L) ^ 2 := mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)
  have hmul2 : S * (1 + S) * (γ * L) ^ 2 ≤ S * (γ * L) := by
    have hprod : (1 + S) * (γ * L) ≤ 1 := by linarith
    calc
      S * (1 + S) * (γ * L) ^ 2 = (S * (γ * L)) * ((1 + S) * (γ * L)) := by ring
      _ ≤ (S * (γ * L)) * 1 := mul_le_mul_of_nonneg_left hprod (mul_nonneg hS0 hx0)
      _ = S * (γ * L) := mul_one _
  linarith

private lemma mvr_pl_step_coeff_case2 {γ L b lamMax r : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (hb_half : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hlam0 : 0 ≤ lamMax) (hlam1 : lamMax ≤ 1)
    (hr_le : r ≤ b / 2)
    (hγ1 : γ ≤ 1 / (L * (1 + √(2 * (1 - b) ^ 2 / (b * (2 - b)) * lamMax)))) :
    (γ * lamMax / 2 / (1 - r - (1 - b) ^ 2)) * (2 * (1 - b) ^ 2 * L ^ 2) ≤
      1 / (2 * γ) - L / 2 := by
  have hb0 : 0 < b := by linarith
  have h2b : 0 < 2 - b := by linarith
  have h3b : 0 < 3 - 2 * b := by linarith
  have hden_r : b * (3 - 2 * b) / 2 ≤ 1 - r - (1 - b) ^ 2 := by nlinarith
  have hcE_le : γ * lamMax / 2 / (1 - r - (1 - b) ^ 2) ≤ γ * lamMax / (b * (3 - 2 * b)) := by
    have h1 := div_le_div_of_nonneg_left (div_nonneg (mul_nonneg hγ.le hlam0) zero_le_two)
      (by positivity : 0 < b * (3 - 2 * b) / 2) hden_r
    have heq : γ * lamMax / 2 / (b * (3 - 2 * b) / 2) = γ * lamMax / (b * (3 - 2 * b)) := by
      field_simp [hb0.ne', h3b.ne']
    linarith
  suffices h : (γ * lamMax / (b * (3 - 2 * b))) * (2 * (1 - b) ^ 2 * L ^ 2) ≤
      1 / (2 * γ) - L / 2 by
    exact (mul_le_mul_of_nonneg_right hcE_le (by positivity)).trans h
  set S := √(2 * (1 - b) ^ 2 / (b * (2 - b)) * lamMax)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = 2 * (1 - b) ^ 2 / (b * (2 - b)) * lamMax :=
    Real.sq_sqrt (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
      (mul_pos hb0 h2b).le) hlam0)
  have hx_le : γ * L * (1 + S) ≤ 1 := by
    have hm := (le_div_iff₀ (mul_pos hL (by linarith : 0 < 1 + S))).mp hγ1
    linarith
  suffices hquad : 4 * (1 - b) ^ 2 * lamMax / (b * (3 - 2 * b)) * (γ * L) ^ 2 ≤ 1 - γ * L by
    have hdiv := div_le_div_of_nonneg_right hquad (by positivity : 0 ≤ 2 * γ)
    have hlhs : 4 * (1 - b) ^ 2 * lamMax / (b * (3 - 2 * b)) * (γ * L) ^ 2 / (2 * γ) =
        (γ * lamMax / (b * (3 - 2 * b))) * (2 * (1 - b) ^ 2 * L ^ 2) := by
      field_simp [hγ.ne', hb0.ne', h3b.ne']; ring
    have hrhs : (1 - γ * L) / (2 * γ) = 1 / (2 * γ) - L / 2 := by field_simp [hγ.ne']
    linarith
  have hcoef_le : 4 * (1 - b) ^ 2 * lamMax / (b * (3 - 2 * b)) ≤ S * (1 + S) := by
    have hrew : 4 * (1 - b) ^ 2 * lamMax / (b * (3 - 2 * b)) =
        S ^ 2 * (2 * (2 - b) / (3 - 2 * b)) := by
      rw [hS_sq]; field_simp [hb0.ne', h2b.ne', h3b.ne']; ring
    rw [hrew]
    rcases hS0.eq_or_lt with hS_eq | _
    · rw [← hS_eq]; simp
    · have hS_le : S ≤ 3 - 2 * b := by
        refine (sq_le_sq₀ hS0 h3b.le).mp ?_
        rw [hS_sq]
        have hlam_le : 2 * (1 - b) ^ 2 / (b * (2 - b)) * lamMax ≤
            2 * (1 - b) ^ 2 / (b * (2 - b)) :=
          mul_le_of_le_one_right (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
            (mul_pos hb0 h2b).le) hlam1
        have hrat : 2 * (1 - b) ^ 2 / (b * (2 - b)) ≤ (3 - 2 * b) ^ 2 := by
          rw [div_le_iff₀ (mul_pos hb0 h2b)]
          have hsos : (3 - 2 * b) ^ 2 * (b * (2 - b)) - 2 * (1 - b) ^ 2 =
              (2 * b - 1) * (2 - b) * (3 - 2 * b) ^ 2 / 2 +
                ((3 - 2 * b) ^ 2 * (2 - b) / 2 - 2 * (1 - b) ^ 2) := by ring
          have ht1 : 0 ≤ (2 * b - 1) * (2 - b) * (3 - 2 * b) ^ 2 / 2 := by
            have : 0 ≤ 2 * b - 1 := by linarith
            positivity
          have ht2 : 0 ≤ (3 - 2 * b) ^ 2 * (2 - b) / 2 - 2 * (1 - b) ^ 2 := by
            have hge2 : 1 ≤ 2 - b := by linarith
            have hge3 : 1 ≤ 3 - 2 * b := by linarith
            have hsq3 : 1 ≤ (3 - 2 * b) ^ 2 := by nlinarith
            have hprod3 : 1 ≤ (3 - 2 * b) ^ 2 * (2 - b) := by nlinarith
            have h1b_le : (1 - b) ^ 2 ≤ 1 / 4 := by nlinarith
            linarith
          linarith
        linarith
      have hlin : S * (2 * (2 - b) / (3 - 2 * b)) ≤ 1 + S := by
        rw [← mul_div_assoc, div_le_iff₀ h3b]; nlinarith
      nlinarith
  have hx0 : 0 ≤ γ * L := mul_nonneg hγ.le hL.le
  have hmul1 : 4 * (1 - b) ^ 2 * lamMax / (b * (3 - 2 * b)) * (γ * L) ^ 2 ≤
      S * (1 + S) * (γ * L) ^ 2 := mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)
  have hmul2 : S * (1 + S) * (γ * L) ^ 2 ≤ S * (γ * L) := by
    have hprod : (1 + S) * (γ * L) ≤ 1 := by linarith
    calc
      S * (1 + S) * (γ * L) ^ 2 = (S * (γ * L)) * ((1 + S) * (γ * L)) := by ring
      _ ≤ (S * (γ * L)) * 1 := mul_le_mul_of_nonneg_left hprod (mul_nonneg hS0 hx0)
      _ = S * (γ * L) := mul_one _
  linarith

private lemma upperTri_recursion_le {F E D : ℕ → ℝ} {ρ q a K₀ d₂ s₂ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hq0 : 0 ≤ q) (hq_lt : q < ρ) (ha0 : 0 ≤ a)
    (hd0 : 0 ≤ d₂) (hs0 : 0 ≤ s₂) (hD0 : ∀ t, 0 ≤ D t) (hK : a / (ρ - q) * d₂ ≤ K₀)
    (hF : ∀ t, F (t + 1) ≤ ρ * F t + a * E t - K₀ * D t)
    (hE : ∀ t, E (t + 1) ≤ q * E t + d₂ * D t + s₂) (T : ℕ) :
    F T ≤ ρ ^ T * F 0 + a * ((ρ ^ T - q ^ T) / (ρ - q)) * E 0 +
      a * s₂ / ((1 - ρ) * (1 - q)) := by
  have hgap : 0 < ρ - q := sub_pos.mpr hq_lt
  let vF : ℕ → ℝ := fun k ↦ ρ ^ k
  let vE : ℕ → ℝ := fun k ↦ a * ((ρ ^ k - q ^ k) / (ρ - q))
  have hvE_nn : ∀ k : ℕ, 0 ≤ vE k := fun k ↦
    mul_nonneg ha0 (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hq0 hq_lt.le k)) hgap.le)
  have hvE_le : ∀ k : ℕ, vE k ≤ a / (ρ - q) * vF k := fun k ↦ by
    dsimp only [vE, vF]
    have hq_nn : 0 ≤ q ^ k := pow_nonneg hq0 k
    have h1 : (ρ ^ k - q ^ k) / (ρ - q) ≤ ρ ^ k / (ρ - q) :=
      div_le_div_of_nonneg_right (by linarith) hgap.le
    have h2 := mul_le_mul_of_nonneg_left h1 ha0
    linarith [show a * (ρ ^ k / (ρ - q)) = a / (ρ - q) * ρ ^ k by ring]
  have hvE_succ : ∀ k : ℕ, vE (k + 1) = a * vF k + q * vE k := fun k ↦ by
    dsimp only [vE, vF]
    have hne : ρ - q ≠ 0 := hgap.ne'
    field_simp [hne]; ring
  have hstep : ∀ k t : ℕ,
      vF k * F (t + 1) + vE k * E (t + 1) ≤
        vF (k + 1) * F t + vE (k + 1) * E t + vE k * s₂ := fun k t ↦ by
    have h1 : vF k * F (t + 1) ≤ vF k * (ρ * F t + a * E t - K₀ * D t) :=
      mul_le_mul_of_nonneg_left (hF t) (pow_nonneg hρ0 k)
    have h2 : vE k * E (t + 1) ≤ vE k * (q * E t + d₂ * D t + s₂) :=
      mul_le_mul_of_nonneg_left (hE t) (hvE_nn k)
    have hD_drop : vE k * d₂ - vF k * K₀ ≤ 0 := by
      have hm1 : vE k * d₂ ≤ (a / (ρ - q) * vF k) * d₂ :=
        mul_le_mul_of_nonneg_right (hvE_le k) hd0
      have hm2 : (a / (ρ - q) * d₂) * vF k ≤ K₀ * vF k :=
        mul_le_mul_of_nonneg_right hK (pow_nonneg hρ0 k)
      linarith [show (a / (ρ - q) * vF k) * d₂ = (a / (ρ - q) * d₂) * vF k by ring]
    have hD_term : (vE k * d₂ - vF k * K₀) * D t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hD_drop (hD0 t)
    have hvF_F : vF (k + 1) * F t = (ρ * vF k) * F t := by
      have hs : vF (k + 1) = ρ * vF k := by dsimp only [vF]; rw [pow_succ']
      rw [hs]
    have hvE_E : vE (k + 1) * E t = (a * vF k + q * vE k) * E t := by
      rw [hvE_succ k]
    have hexp :
        vF k * (ρ * F t + a * E t - K₀ * D t) + vE k * (q * E t + d₂ * D t + s₂) =
          (ρ * vF k) * F t + (a * vF k + q * vE k) * E t + vE k * s₂ +
            (vE k * d₂ - vF k * K₀) * D t := by ring
    linarith [h1, h2, hD_term, hvF_F, hvE_E, hexp]
  have hind : ∀ N : ℕ, F N ≤ vF N * F 0 + vE N * E 0 + ∑ k ∈ Finset.range N, vE k * s₂ := by
    intro N
    have hback : ∀ m : ℕ, m ≤ N →
        F N ≤ vF m * F (N - m) + vE m * E (N - m) + ∑ k ∈ Finset.range m, vE k * s₂ := by
      intro m hm
      induction m with
      | zero => simp [vF, vE]
      | succ m ih =>
        have hm_lt : m < N := Nat.lt_of_succ_le hm
        have hsub : N - m = (N - (m + 1)) + 1 := by omega
        have hih := ih (Nat.le_of_lt hm_lt)
        rw [hsub] at hih
        have hs := hstep m (N - (m + 1))
        rw [Finset.sum_range_succ]
        linarith
    have hfull := hback N le_rfl
    rwa [Nat.sub_self] at hfull
  have hsum_vE : ∑ k ∈ Finset.range T, vE k ≤ a / ((1 - ρ) * (1 - q)) := by
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have h1q : 0 < 1 - q := by linarith
    have hρ_sum : (1 - ρ) * ∑ k ∈ Finset.range T, ρ ^ k = 1 - ρ ^ T := by
      simpa only [mul_comm] using geom_sum_mul_neg ρ T
    have hq_sum : (1 - q) * ∑ k ∈ Finset.range T, q ^ k = 1 - q ^ T := by
      simpa only [mul_comm] using geom_sum_mul_neg q T
    have hsum_eq : ∑ k ∈ Finset.range T, vE k =
        a / (ρ - q) * ((∑ k ∈ Finset.range T, ρ ^ k) - ∑ k ∈ Finset.range T, q ^ k) := by
      dsimp only [vE]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq]
    have hSρ : ∑ k ∈ Finset.range T, ρ ^ k = (1 - ρ ^ T) / (1 - ρ) :=
      eq_div_of_mul_eq h1ρ.ne' (by linarith)
    have hSq : ∑ k ∈ Finset.range T, q ^ k = (1 - q ^ T) / (1 - q) :=
      eq_div_of_mul_eq h1q.ne' (by linarith)
    rw [hSρ, hSq]
    have hdiff_le : (1 - ρ ^ T) / (1 - ρ) - (1 - q ^ T) / (1 - q) ≤
        (ρ - q) / ((1 - ρ) * (1 - q)) := by
      have hsub : (1 - ρ ^ T) / (1 - ρ) - (1 - q ^ T) / (1 - q) -
          (ρ - q) / ((1 - ρ) * (1 - q)) =
          -((1 - q) * ρ ^ T - (1 - ρ) * q ^ T) / ((1 - ρ) * (1 - q)) := by
        field_simp [h1ρ.ne', h1q.ne']; ring
      have hnum_nn : 0 ≤ (1 - q) * ρ ^ T - (1 - ρ) * q ^ T := by
        have h1 : q ^ T ≤ ρ ^ T := pow_le_pow_left₀ hq0 hq_lt.le T
        have h2 : 1 - ρ ≤ 1 - q := by linarith
        nlinarith [pow_nonneg hq0 T]
      have hquot : -((1 - q) * ρ ^ T - (1 - ρ) * q ^ T) / ((1 - ρ) * (1 - q)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos h1ρ h1q).le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff_le (div_nonneg ha0 hgap.le)
    have hrhs : a / (ρ - q) * ((ρ - q) / ((1 - ρ) * (1 - q))) = a / ((1 - ρ) * (1 - q)) := by
      field_simp [hgap.ne', h1ρ.ne', h1q.ne']
    linarith
  have hsum_s2 : ∑ k ∈ Finset.range T, vE k * s₂ ≤ a * s₂ / ((1 - ρ) * (1 - q)) := by
    rw [← Finset.sum_mul]
    have hm := mul_le_mul_of_nonneg_right hsum_vE hs0
    linarith [show a / ((1 - ρ) * (1 - q)) * s₂ = a * s₂ / ((1 - ρ) * (1 - q)) by ring]
  exact (hind T).trans (by dsimp only [vF, vE]; linarith)

/-- Polyak–Łojasiewicz linear convergence for `Bernoulli-LoRA-MVR` (`\label{th:B-LORA-MVR-PL}`,
Appendix C.3 lines 1679–1685; sampling `ξ^t ~ D` identically distributed per Algorithm 5). -/
theorem mvr_pl {m n r : ℕ} [NeZero m] [NeZero n]
    {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {mℱ m𝒢 : ℕ → MeasurableSpace Ω} (hmℱ_le : ∀ t, mℱ t ≤ m𝒢 t) (hm𝒢 : ∀ t, m𝒢 t ≤ m₀)
    {L μ fStar σ γ p b : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {fXi : Ξ → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hsmoothXi : ∀ x : Ξ, TauCeti.HasLipschitzGrad L (fXi x) (gradXi x))
    (hgradXi_m : Measurable (Function.uncurry gradXi))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad) (hL : 0 < L) (hγ : 0 < γ)
    {W G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : ∀ t, Measurable[mℱ t] (W t)) (hGm : ∀ t, Measurable[mℱ t] (G t))
    (hWsucc_m : ∀ t, Measurable[m𝒢 t] (W (t + 1)))
    (hW0_lp : MatMemLpTwo (W 0) P) (hG0_lp : MatMemLpTwo (G 0) P)
    {c : ℕ → Ω → Bool} (hc : ∀ t, Measurable (c t))
    {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ} (hB : ∀ t, Measurable (B t))
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ} (hA : ∀ t, Measurable (A t))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : ∀ t, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t, IndepFun (c t) (B t) P) (hcA : ∀ t, IndepFun (c t) (A t) P)
    (hind_sketch : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ (c t ω, B t ω, A t ω)) inferInstance)
      (mℱ t) P)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian)
    (hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) P = HbarB)
    (hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) P = HbarA)
    (hb0 : 0 < b) (hb1 : b ≤ 1)
    {D : Measure Ξ} {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t))
    (hξ_dist : ∀ t, P.map (ξ t) = D)
    (hbv : BoundedVariance D grad σ gradXi)
    (hind_mvr : ∀ t, Indep (MeasurableSpace.comap (ξ t) inferInstance) (m𝒢 t) P)
    (hWstep : ∀ t ω,
      W (t + 1) ω = bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (G t ω))
    (hGstep : ∀ t ω, G (t + 1) ω =
      mvrGradUpdate gradXi b (G t ω) (W t ω) (W (t + 1) ω) (ξ t ω))
    (hlam : 0 < lambdaMinP p HbarB hHB HbarA hHA)
    (hγ_le : γ ≤ min
      (1 / (L * (1 + √(2 * (1 - b) ^ 2 / (b * (2 - b)) *
        lambdaMaxP p HbarB hHB HbarA hHA))))
      (b / (2 * μ * lambdaMinP p HbarB hHB HbarA hHA)))
    (T : ℕ) :
    ∫ ω, (f (W T ω) - fStar) ∂P ≤
      (1 - γ * μ * lambdaMinP p HbarB hHB HbarA hHA) ^ T *
          ((∫ ω, (f (W 0 ω) - fStar) ∂P) +
            (γ * lambdaMaxP p HbarB hHB HbarA hHA / (b * (2 - b))) *
              ∫ ω, ‖G 0 ω - grad (W 0 ω)‖ ^ 2 ∂P) +
        (b * σ ^ 2 / ((2 - b) * μ)) *
          (lambdaMaxP p HbarB hHB HbarA hHA / lambdaMinP p HbarB hHB HbarA hHA) := by
  have hbv_t : ∀ t, BoundedVariance (P.map (ξ t)) grad σ gradXi := fun t ↦ by
    rw [hξ_dist t]; exact hbv
  have hD_prob : IsProbabilityMeasure D := by
    rw [← hξ_dist 0]
    exact (Measure.isProbabilityMeasure_map_iff (hξ 0).aemeasurable).mpr inferInstance
  let lamMin := lambdaMinP p HbarB hHB HbarA hHA
  let lamMax := lambdaMaxP p HbarB hHB HbarA hHA
  let rRate := γ * μ * lamMin
  have hμ : 0 < μ := hpl.pos
  have h2b_pos : 0 < 2 - b := by linarith
  have hlamMax_nn : 0 ≤ lamMax :=
    lambdaMaxP_nonneg_of_proj_mvr (hc 0) (hB 0) (hA 0) hp0 hp1 (hpc 0) (hcB 0) (hcA 0)
      ((hHB_eq 0).symm ▸ hHB) ((hHA_eq 0).symm ▸ hHA)
      |>.trans_eq (lambdaMaxP_congr_mvr p _ hHB _ hHA (hHB_eq 0) (hHA_eq 0))
  have hlamMax_le1 : lamMax ≤ 1 :=
    lambdaMaxP_le_one_of_proj_mvr (hB 0) (hA 0) hp0 hp1 hHB hHA (hHB_eq 0) (hHA_eq 0)
  have hγ1 := hγ_le.trans (min_le_left _ _)
  have hγ2 := hγ_le.trans (min_le_right _ _)
  have hr_pos : 0 < rRate := mul_pos (mul_pos hγ hμ) hlam
  have hr_le : rRate ≤ b / 2 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * μ * lamMin)).mp hγ2
    dsimp only [rRate]; linarith
  have hr0 : 0 ≤ 1 - rRate := by linarith
  have hr1 : 1 - rRate < 1 := by linarith
  have hgap_pos : 0 < 1 - rRate - (1 - b) ^ 2 := by nlinarith
  have hcE_le_phi : γ * lamMax / 2 / (1 - rRate - (1 - b) ^ 2) ≤ γ * lamMax / (b * (2 - b)) := by
    have hden_ge : b * (2 - b) / 2 ≤ 1 - rRate - (1 - b) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_left (div_nonneg (mul_nonneg hγ.le hlamMax_nn) zero_le_two)
      (by positivity : 0 < b * (2 - b) / 2) hden_ge
    have heq : γ * lamMax / 2 / (b * (2 - b) / 2) = γ * lamMax / (b * (2 - b)) := by
      field_simp [hb0.ne', h2b_pos.ne']
    linarith
  have hcE_nn : 0 ≤ γ * lamMax / 2 / (1 - rRate - (1 - b) ^ 2) :=
    div_nonneg (div_nonneg (mul_nonneg hγ.le hlamMax_nn) zero_le_two) hgap_pos.le
  have hWG := matMemLpTwo_mvr_iter hmℱ_le hm𝒢 hsmoothXi hgradXi_m hWm hGm hW0_lp hG0_lp
    hc hB hA hξ hbv_t hWstep hGstep
  let Fseq : ℕ → ℝ := fun t ↦ ∫ ω, (f (W t ω) - fStar) ∂P
  let Eseq : ℕ → ℝ := fun t ↦ ∫ ω, ‖G t ω - grad (W t ω)‖ ^ 2 ∂P
  let Dseq : ℕ → ℝ := fun t ↦ ∫ ω, ‖W (t + 1) ω - W t ω‖ ^ 2 ∂P
  have hF_step : ∀ t : ℕ,
      Fseq (t + 1) ≤ (1 - rRate) * Fseq t + (γ * lamMax / 2) * Eseq t -
        (1 / (2 * γ) - L / 2) * Dseq t := fun t ↦ by
    have hHBt : (matIntegral (fun ω ↦ leftProj (B t ω)) P).IsHermitian := (hHB_eq t).symm ▸ hHB
    have hHAt : (matIntegral (fun ω ↦ rightProj (A t ω)) P).IsHermitian := (hHA_eq t).symm ▸ hHA
    have hdesc := integral_bernoulliLora_descent_le ((hmℱ_le t).trans (hm𝒢 t)) hsmooth
      hpl.le_apply hγ (hWm t) (hGm t) (hWG t).1 (hWG t).2 (hc t) (hB t) (hA t) hp0 hp1
      (hpc t) (hcB t) (hcA t) (hind_sketch t) hHBt hHAt
    have hWfn_int : Fseq (t + 1) =
        ∫ ω, (f (bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (G t ω)) - fStar) ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; rw [hWstep t ω])
    have hWdiff_int : Dseq t =
        ∫ ω, ‖bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (G t ω) - W t ω‖ ^ 2 ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; rw [hWstep t ω])
    rw [← hWfn_int, ← hWdiff_int, lambdaMinP_congr_mvr p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t),
      lambdaMaxP_congr_mvr p hHBt hHB hHAt hHA (hHB_eq t) (hHA_eq t)] at hdesc
    have hfg := integrable_sub_of_hasLipschitzGrad hsmooth hpl.le_apply (hWG t).1
    have hpl_int : 2 * μ * Fseq t ≤ ∫ ω, ‖grad (W t ω)‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      exact integral_mono (hfg.1.const_mul _) hfg.2.integrable_norm_sq
        fun ω ↦ hpl.two_mul_sub_le_norm_sq (W t ω)
    have hpl_mul := mul_le_mul_of_nonneg_left hpl_int (by positivity : 0 ≤ γ * lamMin / 2)
    dsimp only [Fseq, Eseq, Dseq, rRate] at *
    linarith
  rcases le_or_gt b (1 / 2) with hb_half | hb_half
  · let cE := γ * lamMax / 2 / (1 - rRate - (1 - b) ^ 2)
    let Sseq : ℕ → ℝ := fun t ↦ ∫ ω, (∫ x, ‖gradXi x (W t ω) - grad (W t ω)‖ ^ 2 ∂D) ∂P
    have hS_nn : ∀ t : ℕ, 0 ≤ Sseq t := fun t ↦
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hS_le : ∀ t : ℕ, Sseq t ≤ σ ^ 2 := fun t ↦
      (sampleVariance_gradXi_le_mvr (P := P) hsmooth hgradXi_m hbv
        ((hWm t).mono ((hmℱ_le t).trans (hm𝒢 t)) le_rfl)).2
    have hstep_c1 := mvr_pl_step_coeff_case1 hγ hL hb0 hb_half hlamMax_nn hlamMax_le1 hr_le hγ1
    have hcE_id : γ * lamMax / 2 + cE * (1 - b) ^ 2 = (1 - rRate) * cE := by
      dsimp only [cE]; field_simp [hgap_pos.ne']; ring
    have hFE_step : ∀ t : ℕ,
        Fseq (t + 1) + cE * Eseq (t + 1) ≤
          (1 - rRate) * (Fseq t + cE * Eseq t) +
            cE * b * Sseq (t + 1) - cE * b * (1 - b) * Sseq t := fun t ↦ by
      have herr := mvr_est_error_le_parallelogram (hm𝒢 t) hsmooth hsmoothXi hgradXi_m
        ((hGm t).mono (hmℱ_le t) le_rfl) ((hWm t).mono (hmℱ_le t) le_rfl) (hWsucc_m t)
        (hWG t).2 (hWG t).1 (hWG (t + 1)).1 (hξ t) (hbv_t t) (hind_mvr t) hb1
      have hGfn_int : Eseq (t + 1) =
          ∫ ω, ‖mvrGradUpdate gradXi b (G t ω) (W t ω) (W (t + 1) ω) (ξ t ω) -
            grad (W (t + 1) ω)‖ ^ 2 ∂P :=
        integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; rw [hGstep t ω])
      have hS1_eq : (∫ ω, (∫ x, ‖gradXi x (W (t + 1) ω) - grad (W (t + 1) ω)‖ ^ 2
          ∂(P.map (ξ t))) ∂P) = Sseq (t + 1) := by rw [hξ_dist t]
      have hS0_eq : (∫ ω, (∫ x, ‖gradXi x (W t ω) - grad (W t ω)‖ ^ 2
          ∂(P.map (ξ t))) ∂P) = Sseq t := by rw [hξ_dist t]
      rw [← hGfn_int, hS1_eq, hS0_eq] at herr
      have hEmul : cE * Eseq (t + 1) ≤ cE * ((1 - b) ^ 2 * Eseq t + (1 - b) * L ^ 2 * Dseq t +
          b * Sseq (t + 1) - b * (1 - b) * Sseq t) :=
        mul_le_mul_of_nonneg_left herr hcE_nn
      have hcomb_E :
          (γ * lamMax / 2 + cE * (1 - b) ^ 2) * Eseq t = (1 - rRate) * (cE * Eseq t) := by
        rw [hcE_id, mul_assoc]
      have hD_nn : 0 ≤ Dseq t := integral_nonneg fun _ ↦ sq_nonneg _
      have hD_drop : 0 ≤ (1 / (2 * γ) - L / 2 - cE * (1 - b) * L ^ 2) * Dseq t :=
        mul_nonneg (by dsimp only [cE]; linarith) hD_nn
      have hFt := hF_step t
      have halg :
          ((1 - rRate) * Fseq t + (γ * lamMax / 2) * Eseq t - (1 / (2 * γ) - L / 2) * Dseq t) +
            cE * ((1 - b) ^ 2 * Eseq t + (1 - b) * L ^ 2 * Dseq t +
              b * Sseq (t + 1) - b * (1 - b) * Sseq t) =
          (1 - rRate) * Fseq t + (γ * lamMax / 2 + cE * (1 - b) ^ 2) * Eseq t +
            cE * b * Sseq (t + 1) - cE * b * (1 - b) * Sseq t -
            (1 / (2 * γ) - L / 2 - cE * (1 - b) * L ^ 2) * Dseq t := by ring
      linarith [hFt, hEmul, hcomb_E, hD_drop, halg]
    -- Inductive bound on `Fseq N + cE * Eseq N` with boundary term `cE * b * Sseq N`:
    have hind_FE : ∀ N : ℕ,
        Fseq N + cE * Eseq N ≤
          (1 - rRate) ^ N * (Fseq 0 + cE * Eseq 0) +
            (if N = 0 then 0 else
              cE * b * Sseq N +
                cE * b * (b - rRate) *
                  ∑ t ∈ Finset.range (N - 1), (1 - rRate) ^ (N - 2 - t) * Sseq (t + 1)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rcases Nat.eq_zero_or_pos N with rfl | hN_pos
        · simp only [Nat.zero_add, one_ne_zero, ↓reduceIte, pow_one, tsub_self, Finset.range_zero,
            Finset.sum_empty, mul_zero, add_zero]
          have hs0 := hFE_step 0
          simp only [Nat.zero_add] at hs0
          have hdrop0 : 0 ≤ cE * b * (1 - b) * Sseq 0 :=
            mul_nonneg (mul_nonneg (mul_nonneg hcE_nn hb0.le) (by linarith)) (hS_nn 0)
          linarith
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
          simp only [Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel] at ih ⊢
          have hsub_idx : ∀ x : ℕ, m + 1 + 1 - 2 - x = m - x := fun x ↦ by omega
          simp_rw [hsub_idx]
          have hsub_ih : ∀ t : ℕ, m + 1 - 2 - t = m - 1 - t := fun t ↦ by omega
          simp_rw [hsub_ih] at ih
          have hmul_ih := mul_le_mul_of_nonneg_left ih hr0
          have hs := hFE_step (m + 1)
          have hpow_succ : (1 - rRate) * (1 - rRate) ^ (m + 1) = (1 - rRate) ^ (m + 1 + 1) :=
            (pow_succ' (1 - rRate) (m + 1)).symm
          have hsum_shift :
              (1 - rRate) * ∑ t ∈ Finset.range m, (1 - rRate) ^ (m - 1 - t) * Sseq (t + 1) =
                ∑ t ∈ Finset.range m, (1 - rRate) ^ (m - t) * Sseq (t + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have ht_lt : t < m := Finset.mem_range.mp ht
            have hexp : m - t = (m - 1 - t) + 1 := by omega
            rw [hexp, pow_succ']
            ring
          have hrange_succ :
              ∑ t ∈ Finset.range (m + 1), (1 - rRate) ^ (m - t) * Sseq (t + 1) =
                (∑ t ∈ Finset.range m, (1 - rRate) ^ (m - t) * Sseq (t + 1)) + Sseq (m + 1) := by
            rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
          have hcomb_S :
              (1 - rRate) * (cE * b * Sseq (m + 1) +
                  cE * b * (b - rRate) *
                    ∑ t ∈ Finset.range m, (1 - rRate) ^ (m - 1 - t) * Sseq (t + 1)) -
                cE * b * (1 - b) * Sseq (m + 1) =
              cE * b * (b - rRate) *
                ((1 - rRate) * ∑ t ∈ Finset.range m, (1 - rRate) ^ (m - 1 - t) * Sseq (t + 1) +
                  Sseq (m + 1)) := by ring
          rw [hsum_shift, ← hrange_succ] at hcomb_S
          have hpow_mul : (1 - rRate) * ((1 - rRate) ^ (m + 1) * (Fseq 0 + cE * Eseq 0)) =
              (1 - rRate) ^ (m + 1 + 1) * (Fseq 0 + cE * Eseq 0) := by
            rw [← mul_assoc, hpow_succ]
          linarith [hs, hmul_ih, hcomb_S, hpow_mul]
    have hT_bound : Fseq T ≤ (1 - rRate) ^ T * (Fseq 0 + cE * Eseq 0) +
        cE * b * (b / rRate) * σ ^ 2 := by
      have hET_nn : 0 ≤ cE * Eseq T := mul_nonneg hcE_nn (integral_nonneg fun _ ↦ sq_nonneg _)
      have hmainT := hind_FE T
      rcases Nat.eq_zero_or_pos T with rfl | hT_pos
      · simp only [↓reduceIte, pow_zero, one_mul, add_zero] at hmainT ⊢
        have : 0 ≤ cE * b * (b / rRate) * σ ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg hcE_nn hb0.le) (div_nonneg hb0.le hr_pos.le))
            (sq_nonneg σ)
        linarith
      · simp only [hT_pos.ne', ↓reduceIte] at hmainT
        have hb_sub_nn : 0 ≤ b - rRate := by linarith
        have hsum_le :
            ∑ t ∈ Finset.range (T - 1), (1 - rRate) ^ (T - 2 - t) * Sseq (t + 1) ≤
              σ ^ 2 / rRate := by
          have hpt : ∀ t ∈ Finset.range (T - 1),
              (1 - rRate) ^ (T - 2 - t) * Sseq (t + 1) ≤
                (1 - rRate) ^ (T - 2 - t) * σ ^ 2 := fun t _ ↦
            mul_le_mul_of_nonneg_left (hS_le (t + 1)) (pow_nonneg hr0 _)
          have hs1 := (Finset.sum_le_sum hpt).trans_eq (Finset.sum_mul _ _ (σ ^ 2)).symm
          -- Reflect index `k = T - 2 - t` on `Finset.range (T - 1)`:
          have hrefl : ∑ t ∈ Finset.range (T - 1), (1 - rRate) ^ (T - 2 - t) =
              ∑ k ∈ Finset.range (T - 1), (1 - rRate) ^ k := by
            rcases Nat.eq_zero_or_pos (T - 1) with hT1 | hT1
            · rw [hT1]; simp
            · have hsub2 : ∀ t < T - 1, T - 2 - t = T - 1 - 1 - t := fun t _ ↦ by omega
              calc
                ∑ t ∈ Finset.range (T - 1), (1 - rRate) ^ (T - 2 - t) =
                    ∑ t ∈ Finset.range (T - 1), (1 - rRate) ^ (T - 1 - 1 - t) :=
                  Finset.sum_congr rfl fun t ht ↦ by rw [hsub2 t (Finset.mem_range.mp ht)]
                _ = ∑ k ∈ Finset.range (T - 1), (1 - rRate) ^ k :=
                  Finset.sum_range_reflect (fun k ↦ (1 - rRate) ^ k) (T - 1)
          have hgeom_sum : ∑ k ∈ Finset.range (T - 1), (1 - rRate) ^ k ≤ 1 / rRate := by
            have hgs : rRate * ∑ k ∈ Finset.range (T - 1), (1 - rRate) ^ k =
                1 - (1 - rRate) ^ (T - 1) := by
              have h := geom_sum_mul_neg (1 - rRate) (T - 1)
              have h1r : 1 - (1 - rRate) = rRate := by ring
              rw [h1r, mul_comm] at h
              exact h
            have hle1 : rRate * ∑ k ∈ Finset.range (T - 1), (1 - rRate) ^ k ≤ 1 := by
              linarith [pow_nonneg hr0 (T - 1)]
            exact (le_div_iff₀' hr_pos).mpr hle1
          calc
            ∑ t ∈ Finset.range (T - 1), (1 - rRate) ^ (T - 2 - t) * Sseq (t + 1) ≤
                (∑ t ∈ Finset.range (T - 1), (1 - rRate) ^ (T - 2 - t)) * σ ^ 2 := hs1
            _ = (∑ k ∈ Finset.range (T - 1), (1 - rRate) ^ k) * σ ^ 2 := by rw [hrefl]
            _ ≤ (1 / rRate) * σ ^ 2 := mul_le_mul_of_nonneg_right hgeom_sum (sq_nonneg σ)
            _ = σ ^ 2 / rRate := by ring
        have hS_N : cE * b * Sseq T ≤ cE * b * σ ^ 2 :=
          mul_le_mul_of_nonneg_left (hS_le T) (mul_nonneg hcE_nn hb0.le)
        have hsum_mul : cE * b * (b - rRate) *
            ∑ t ∈ Finset.range (T - 1), (1 - rRate) ^ (T - 2 - t) * Sseq (t + 1) ≤
            cE * b * (b - rRate) * (σ ^ 2 / rRate) :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (mul_nonneg hcE_nn hb0.le) hb_sub_nn)
        have htot_fl : cE * b * σ ^ 2 + cE * b * (b - rRate) * (σ ^ 2 / rRate) =
            cE * b * (b / rRate) * σ ^ 2 := by
          field_simp [hr_pos.ne']; ring
        linarith [hmainT, hET_nn, hS_N, hsum_mul, htot_fl]
    have hinit_le : (1 - rRate) ^ T * (Fseq 0 + cE * Eseq 0) ≤
        (1 - rRate) ^ T * (Fseq 0 + (γ * lamMax / (b * (2 - b))) * Eseq 0) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 T)
      have h1 := mul_le_mul_of_nonneg_right hcE_le_phi
        (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ Eseq 0)
      linarith
    have hfl_le : cE * b * (b / rRate) * σ ^ 2 ≤
        (b * σ ^ 2 / ((2 - b) * μ)) * (lamMax / lamMin) := by
      have h1 : cE * b * (b / rRate) * σ ^ 2 ≤
          (γ * lamMax / (b * (2 - b))) * b * (b / rRate) * σ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcE_le_phi hb0.le) (div_nonneg hb0.le hr_pos.le))
          (sq_nonneg σ)
      have h2 : (γ * lamMax / (b * (2 - b))) * b * (b / rRate) * σ ^ 2 =
          (b * σ ^ 2 / ((2 - b) * μ)) * (lamMax / lamMin) := by
        dsimp only [rRate]
        field_simp [hb0.ne', h2b_pos.ne', hγ.ne', hμ.ne', hlam.ne']
      linarith
    dsimp only [Fseq, Eseq, rRate, lamMin, lamMax] at *
    linarith
  · have hE_step : ∀ t : ℕ,
        Eseq (t + 1) ≤ (1 - b) ^ 2 * Eseq t + (2 * (1 - b) ^ 2 * L ^ 2) * Dseq t +
          2 * b ^ 2 * σ ^ 2 := fun t ↦ by
      have herr := mvr_est_error_le (hm𝒢 t) hsmooth hsmoothXi hgradXi_m
        ((hGm t).mono (hmℱ_le t) le_rfl) ((hWm t).mono (hmℱ_le t) le_rfl) (hWsucc_m t)
        (hWG t).2 (hWG t).1 (hWG (t + 1)).1 (hξ t) (hbv_t t) (hind_mvr t) b
      have hGfn_int : Eseq (t + 1) =
          ∫ ω, ‖mvrGradUpdate gradXi b (G t ω) (W t ω) (W (t + 1) ω) (ξ t ω) -
            grad (W (t + 1) ω)‖ ^ 2 ∂P :=
        integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; rw [hGstep t ω])
      rw [← hGfn_int] at herr
      exact herr
    have hK_c2 := mvr_pl_step_coeff_case2 hγ hL hb_half.le hb1 hlamMax_nn hlamMax_le1 hr_le hγ1
    have hup := upperTri_recursion_le (F := Fseq) (E := Eseq) (D := Dseq)
      (ρ := 1 - rRate) (q := (1 - b) ^ 2) (a := γ * lamMax / 2)
      (K₀ := 1 / (2 * γ) - L / 2) (d₂ := 2 * (1 - b) ^ 2 * L ^ 2) (s₂ := 2 * b ^ 2 * σ ^ 2)
      hr0 hr1 (sq_nonneg _) (by nlinarith : (1 - b) ^ 2 < 1 - rRate)
      (div_nonneg (mul_nonneg hγ.le hlamMax_nn) zero_le_two) (by positivity) (by positivity)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hK_c2 hF_step hE_step T
    have hE0_coeff : γ * lamMax / 2 *
        (((1 - rRate) ^ T - ((1 - b) ^ 2) ^ T) / (1 - rRate - (1 - b) ^ 2)) ≤
        (1 - rRate) ^ T * (γ * lamMax / (b * (2 - b))) := by
      have hqT_nn : 0 ≤ ((1 - b) ^ 2) ^ T := pow_nonneg (sq_nonneg _) T
      have h1 : ((1 - rRate) ^ T - ((1 - b) ^ 2) ^ T) / (1 - rRate - (1 - b) ^ 2) ≤
          (1 - rRate) ^ T / (1 - rRate - (1 - b) ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) hgap_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg hγ.le hlamMax_nn) zero_le_two)
      have h3 := mul_le_mul_of_nonneg_left hcE_le_phi (pow_nonneg hr0 T)
      have heq : γ * lamMax / 2 * ((1 - rRate) ^ T / (1 - rRate - (1 - b) ^ 2)) =
          (1 - rRate) ^ T * (γ * lamMax / 2 / (1 - rRate - (1 - b) ^ 2)) := by ring
      linarith
    have hE0_term := mul_le_mul_of_nonneg_right hE0_coeff (integral_nonneg fun _ ↦ sq_nonneg _
      : 0 ≤ Eseq 0)
    have hfl_eq : γ * lamMax / 2 * (2 * b ^ 2 * σ ^ 2) /
        ((1 - (1 - rRate)) * (1 - (1 - b) ^ 2)) =
        (b * σ ^ 2 / ((2 - b) * μ)) * (lamMax / lamMin) := by
      have hd1 : 1 - (1 - rRate) = γ * μ * lamMin := by dsimp only [rRate]; ring
      have hd2 : 1 - (1 - b) ^ 2 = b * (2 - b) := by ring
      rw [hd1, hd2]
      field_simp [hγ.ne', hμ.ne', hlam.ne', hb0.ne', h2b_pos.ne']
    dsimp only [Fseq, Eseq, rRate, lamMin, lamMax] at *
    linarith

end BernoulliLoraMVRPL

end Papers.arxiv_2508_03820
