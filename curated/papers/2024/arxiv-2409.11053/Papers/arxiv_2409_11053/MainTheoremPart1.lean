module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Peng, Xiaohui Liu, Heng Lian,
   "Functional Adaptive Huber Linear Regression", arXiv:2409.11053,
   https://arxiv.org/abs/2409.11053, DOI: https://doi.org/10.1137/24m171125x. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11053.Step2Coercivity

import Papers.arxiv_2409_11053.CovarianceConc
import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
import TauCeti.Probability.Moments.Chebyshev

/-!
# Functional Adaptive Huber Linear Regression: Main Theorem Part 1 (Convergence in Probability)

Formalizes **Theorem 1, Part 1 (convergence in probability)** from
`manuscript.tex` (lines 124, 196–202, 216–380): explicit
finite-sample constants, fixed-`δ` finite-sample bound (`thm_mainflr_part1_finite`), unified
prediction/$L^2$ error corollary (`thm_mainflr_part1_pred_l2_finite`), asymptotic $O_p(\omega_n)$
rate (`thm_mainflr_part1`, `thm_mainflr_part1_pred_l2`), and the simplified polynomial
effective-dimension bound under Assumption (C) (`thm_mainflr_part1_assumpC_finite`).

## Main declarations

* `Papers.arxiv_2409_11053.flrMainPart1Upper`,
  `Papers.arxiv_2409_11053.flrMainPart1Const`,
  `Papers.arxiv_2409_11053.flrMainPart1Eps`: explicit finite-sample upper-bound factor,
  error constant, and effective-dimension smallness threshold (with `_def` and `_pos` lemmas).
* `Papers.arxiv_2409_11053.thm_mainflr_part1_finite`,
  `Papers.arxiv_2409_11053.thm_mainflr_part1_pred_l2_finite`: fixed-`δ` finite-sample
  bounds in the $(\Gamma + \lambda I)^{1/2}$ norm and unified prediction/$L^2$ norms.
* `Papers.arxiv_2409_11053.thm_mainflr_part1`,
  `Papers.arxiv_2409_11053.thm_mainflr_part1_pred_l2`: asymptotic $O_p(\omega_n)$
  convergence-in-probability theorems.
* `Papers.arxiv_2409_11053.thm_mainflr_part1_assumpC_finite`: finite-sample rate and threshold
  simplification under Assumption (C).

## Source correspondence

From `manuscript.tex` (`arXiv:2409.11053`):
* Lines 124, 196–202, 216–380 (, Step 4 convergence in probability).
-/

public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.AdaptiveHuber Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2409_11053

/-! ### 1. Finite-sample constants and smallness threshold -/

section Constants

/-- Upper-bound multiplier combining saturated smoothness bias, whitened sample covariance
fluctuation (`√2`), and Chebyshev noise tail factor (`√(8 / δ)`). -/
@[expose] noncomputable def flrMainPart1Upper (C_B r opNormΓ δ : ℝ) : ℝ :=
  max (2 * C_B * max 1 (opNormΓ ^ (r - 1 / 2))) (max (Real.sqrt 2) (Real.sqrt (8 / δ)))

/-- Definitional formula for `flrMainPart1Upper`. -/
theorem flrMainPart1Upper_def (C_B r opNormΓ δ : ℝ) :
    flrMainPart1Upper C_B r opNormΓ δ =
      max (2 * C_B * max 1 (opNormΓ ^ (r - 1 / 2))) (max (Real.sqrt 2) (Real.sqrt (8 / δ))) := rfl

/-- Strict positivity of `flrMainPart1Upper`. -/
theorem flrMainPart1Upper_pos (C_B r opNormΓ δ : ℝ) :
    0 < flrMainPart1Upper C_B r opNormΓ δ := by
  rw [flrMainPart1Upper_def]
  exact (Real.sqrt_pos.mpr zero_lt_two).trans_le ((le_max_left _ _).trans (le_max_right _ _))

/-- Explicit finite-sample convergence-in-probability constant `C(δ)` for `thm_mainflr_part1`. -/
@[expose] noncomputable def flrMainPart1Const (C_A C_B r opNormΓ δ : ℝ) : ℝ :=
  2 * (8192 * C_A ^ 6 / 27) * flrMainPart1Upper C_B r opNormΓ δ

/-- Definitional formula for `flrMainPart1Const`. -/
theorem flrMainPart1Const_def (C_A C_B r opNormΓ δ : ℝ) :
    flrMainPart1Const C_A C_B r opNormΓ δ =
      2 * (8192 * C_A ^ 6 / 27) * flrMainPart1Upper C_B r opNormΓ δ := rfl

/-- Strict positivity of `flrMainPart1Const` for `0 < C_A`. -/
theorem flrMainPart1Const_pos {C_A : ℝ} (hCA : 0 < C_A) (C_B r opNormΓ δ : ℝ) :
    0 < flrMainPart1Const C_A C_B r opNormΓ δ := by
  rw [flrMainPart1Const_def]
  exact mul_pos (by positivity) (flrMainPart1Upper_pos C_B r opNormΓ δ)

/-- Explicit effective-dimension ratio threshold `ε(δ)` ensuring `N(λ) / (n λ) ≤ ε(δ)` suffices
for both covariance concentration and the Step 2 Markov empirical-process bound at level `δ / 4`. -/
@[expose] noncomputable def flrMainPart1Eps (C_A opNormΓ trΓ δ : ℝ) : ℝ :=
  min (δ / (4 * C_A ^ 4 * max trΓ 1))
    ((((27 / 4096 : ℝ) / C_A ^ 6) * (δ / 4) / (64 * C_A ^ 2)) ^ 2 / max opNormΓ 1)

/-- Definitional formula for `flrMainPart1Eps`. -/
theorem flrMainPart1Eps_def (C_A opNormΓ trΓ δ : ℝ) :
    flrMainPart1Eps C_A opNormΓ trΓ δ =
      min (δ / (4 * C_A ^ 4 * max trΓ 1))
        ((((27 / 4096 : ℝ) / C_A ^ 6) * (δ / 4) / (64 * C_A ^ 2)) ^ 2 / max opNormΓ 1) := rfl

/-- Strict positivity of `flrMainPart1Eps` for `0 < C_A` and `0 < δ`. -/
theorem flrMainPart1Eps_pos {C_A : ℝ} (hCA : 0 < C_A) (opNormΓ trΓ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < flrMainPart1Eps C_A opNormΓ trΓ δ := by
  rw [flrMainPart1Eps_def]
  exact lt_min (div_pos hδ (by positivity))
    (div_pos (sq_pos_of_pos (by positivity)) (by positivity))

end Constants

/-! ### 2. Private measurability, integrability, and spectral positivity helpers -/

section PrivateHelpers

private lemma map_fst_eq_of_prod_eq' {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [MeasurableSpace H] {P₀ : Measure Ω₀} {P : Measure Ω} {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {X : Ω → H} {ε : Ω → ℝ} (hX₀ε₀ : AEMeasurable (fun ω ↦ (X₀ ω, ε₀ ω)) P₀)
    (hXε : AEMeasurable (fun ω ↦ (X ω, ε ω)) P)
    (hmap : P.map (fun ω ↦ (X ω, ε ω)) = P₀.map (fun ω ↦ (X₀ ω, ε₀ ω))) :
    P.map X = P₀.map X₀ := by
  have hL : (P.map (fun ω ↦ (X ω, ε ω))).map Prod.fst = P.map X := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXε]; rfl
  have hR : (P₀.map (fun ω ↦ (X₀ ω, ε₀ ω))).map Prod.fst = P₀.map X₀ := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hX₀ε₀]; rfl
  rw [← hL, hmap, hR]

private lemma isHilbertSchmidt_of_traceClass_pos' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    Γ.IsHilbertSchmidt := by
  obtain ⟨ι, e, s, _, hs_nn, hs_sum, heig, _, _⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_traceClass_pos hΓ hΓ_tc
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top Γ e,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
    (hs_sum.mul_left (∑' k, s k))
  rw [heig j, norm_smul, Real.norm_of_nonneg (hs_nn j), e.orthonormal.1 j, mul_one, sq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hs_sum.le_tsum j fun k _ ↦ hs_nn k) (hs_nn j)

private lemma norm_average_rankOne_sub_eq' {Ω' H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} (hn : 0 < n) (Γ : H →L[ℝ] H)
    (hΓ_hs : Γ.IsHilbertSchmidt) (A : H →L[ℝ] H) (X : Fin n → Ω' → H) (ω : Ω') :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
        (TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne (X i ω) (X i ω)) -
          TauCeti.HilbertSchmidtOp.postComp A
            (TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt Γ hΓ_hs))‖ =
      (A.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set D : TauCeti.HilbertSchmidtOp ℝ H H :=
    (n : ℝ)⁻¹ • ∑ i : Fin n,
      (TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne (X i ω) (X i ω)) -
        TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt Γ hΓ_hs))
  have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → TauCeti.HilbertSchmidtOp ℝ H H),
      (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := fun s f ↦ by
    simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
      map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
        ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H)) f s
  have hD : D.toContinuousLinearMap = -(A.comp (Γ - flrSampleCov X ω)) := by
    simp only [D, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, hsum,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    ext v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply, neg_apply,
      flrSampleCov_apply, map_add, map_neg, map_smul, map_sum, sub_eq_add_neg, neg_add, neg_neg,
      add_comm, FunLike.coe_smul, Pi.smul_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [← norm_neg D, TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_neg, hD, neg_neg]

private lemma cov_norm_meas_integrable_sq {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {X₀ : Ω₀ → H} {C_A : ℝ} (hA : IsFLRAssumpA P₀ X₀ C_A)
    {X : Fin n → Ω → H} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = P₀.map X₀) (A : H →L[ℝ] H) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    Measurable (fun ω ↦ (A.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm) ∧
      Integrable (fun ω ↦ (A.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm ^ 2) P := by
  intro Γ
  let _ : MeasurableSpace (TauCeti.HilbertSchmidtOp ℝ H H) := borel _
  have _ : BorelSpace (TauCeti.HilbertSchmidtOp ℝ H H) := ⟨rfl⟩
  have hΓ_hs := isHilbertSchmidt_of_traceClass_pos' (centeredCovarianceOperator_nonneg P₀ X₀)
    hA.traceClass_cov
  let S : H → TauCeti.HilbertSchmidtOp ℝ H H :=
    fun x ↦ TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.rankOne x x)
  let G : TauCeti.HilbertSchmidtOp ℝ H H :=
    TauCeti.HilbertSchmidtOp.postComp A (TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt Γ hΓ_hs)
  have hS_cont : Continuous S := (TauCeti.HilbertSchmidtOp.postComp A).continuous.comp
    (TauCeti.HilbertSchmidtOp.continuous_rankOne.comp (continuous_id.prodMk continuous_id))
  let F : Ω → TauCeti.HilbertSchmidtOp ℝ H H := fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, (S (X i ω) - G)
  have hF_meas : Measurable F := (Finset.measurable_sum Finset.univ fun i _ ↦
    (hS_cont.measurable.comp (hX_meas i)).sub measurable_const).const_smul (n : ℝ)⁻¹
  have h_eq (ω : Ω) : (A.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm = ‖F ω‖ :=
    (norm_average_rankOne_sub_eq' hn Γ hΓ_hs A X ω).symm
  have hmeas : Measurable (fun ω ↦ (A.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm) := by
    simp_rw [h_eq]; exact continuous_norm.measurable.comp hF_meas
  refine ⟨hmeas, ?_⟩
  have hX4_int (i : Fin n) : Integrable (fun ω ↦ ‖X i ω‖ ^ 4) P :=
    ((memLp_map_measure_iff aestronglyMeasurable_id (hX_meas i).aemeasurable).mp
      (hX_law i ▸ (memLp_map_measure_iff aestronglyMeasurable_id
        hA.2.1.aestronglyMeasurable.aemeasurable).mpr hA.2.1)).integrable_norm_pow (by norm_num)
  have hdom_int : Integrable (fun ω ↦
      ((n : ℝ)⁻¹) ^ 2 * (n * ∑ i : Fin n, (2 * (‖A‖ ^ 2 * ‖X i ω‖ ^ 4 + ‖G‖ ^ 2)))) P :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ (((hX4_int i).const_mul (‖A‖ ^ 2)).add
      (integrable_const (‖G‖ ^ 2))).const_mul 2).const_mul (n : ℝ)).const_mul _
  refine hdom_int.mono' (hmeas.pow_const 2).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), h_eq ω]
  have hnorm_F : ‖F ω‖ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (‖A‖ * ‖X i ω‖ ^ 2 + ‖G‖) := by
    rw [show F ω = (n : ℝ)⁻¹ • ∑ i : Fin n, (S (X i ω) - G) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hSi : ‖S (X i ω)‖ ≤ ‖A‖ * ‖X i ω‖ ^ 2 :=
      (TauCeti.HilbertSchmidtOp.norm_postComp_apply_le A _).trans_eq
        (by rw [TauCeti.HilbertSchmidtOp.norm_rankOne, sq])
    linarith only [norm_sub_le (S (X i ω)) G, hSi]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖A‖ * ‖X i ω‖ ^ 2 + ‖G‖)
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hterm (i : Fin n) :
      (‖A‖ * ‖X i ω‖ ^ 2 + ‖G‖) ^ 2 ≤ 2 * (‖A‖ ^ 2 * ‖X i ω‖ ^ 4 + ‖G‖ ^ 2) := by
    nlinarith [sq_nonneg (‖A‖ * ‖X i ω‖ ^ 2 - ‖G‖)]
  calc ‖F ω‖ ^ 2 ≤ ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, (‖A‖ * ‖X i ω‖ ^ 2 + ‖G‖)) ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm_F 2
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, (‖A‖ * ‖X i ω‖ ^ 2 + ‖G‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ hterm i) (Nat.cast_nonneg n)) (sq_nonneg _)

private lemma noise_norm_meas_integrable_sq {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P₀ : Measure Ω₀} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X₀ : Ω₀ → H} {C_A : ℝ} (hA : IsFLRAssumpA P₀ X₀ C_A)
    {X : Fin n → Ω → H} {ε : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_law : ∀ i, P.map (X i) = P₀.map X₀) (T : H →L[ℝ] H) {γ : ℝ} (hγ : 0 ≤ γ) :
    let S := fun ω ↦ ‖T ((n : ℝ)⁻¹ • ∑ i : Fin n, flrNoiseResidual P γ (X i) (ε i) ω • X i ω)‖
    Measurable S ∧ Integrable (fun ω ↦ S ω ^ 2) P := by
  intro S
  have hη_meas (i : Fin n) : Measurable (flrNoiseResidual P γ (X i) (ε i)) := by
    rw [show flrNoiseResidual P γ (X i) (ε i) = fun ω ↦ huberDeriv γ (ε i ω) -
        P[fun ω' ↦ huberDeriv γ (ε i ω') | MeasurableSpace.comap (X i) inferInstance] ω from
      funext fun _ ↦ flrNoiseResidual_def ..]
    exact ((lipschitzWith_huberDeriv γ).continuous.measurable.comp (hε_meas i)).sub
      (stronglyMeasurable_condExp.measurable.mono (hX_meas i).comap_le le_rfl)
  have hmeas : Measurable S := continuous_norm.measurable.comp (T.continuous.measurable.comp
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      (hη_meas i).smul (hX_meas i)).const_smul (n : ℝ)⁻¹))
  refine ⟨hmeas, ?_⟩
  have hη_ae : ∀ᵐ ω ∂P, ∀ i : Fin n, |flrNoiseResidual P γ (X i) (ε i) ω| ≤ 2 * γ := by
    rw [ae_all_iff]; intro i
    have h1 : ∀ᵐ ω ∂P, |huberDeriv γ (ε i ω)| ≤ γ := ae_of_all P fun ω ↦ abs_huberDeriv_le hγ _
    filter_upwards [h1, ae_bdd_abs_condExp_of_ae_bdd_abs
      (m := MeasurableSpace.comap (X i) inferInstance) h1] with ω _ _
    rw [flrNoiseResidual_def]
    linarith [abs_sub (huberDeriv γ (ε i ω))
      (P[fun ω' ↦ huberDeriv γ (ε i ω') | MeasurableSpace.comap (X i) inferInstance] ω)]
  have hX2_int (i : Fin n) : Integrable (fun ω ↦ ‖X i ω‖ ^ 2) P :=
    (((memLp_map_measure_iff aestronglyMeasurable_id (hX_meas i).aemeasurable).mp
      (hX_law i ▸ (memLp_map_measure_iff aestronglyMeasurable_id
        hA.2.1.aestronglyMeasurable.aemeasurable).mpr hA.2.1)).mono_exponent
      (by norm_num)).integrable_norm_pow (by norm_num)
  have hdom_int : Integrable (fun ω ↦
      (‖T‖ * (n : ℝ)⁻¹ * (2 * γ)) ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖X i ω‖ ^ 2)) P :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ hX2_int i).const_mul (n : ℝ)).const_mul _
  refine hdom_int.mono' (hmeas.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hη_ae] with ω hηω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hS_le : S ω ≤ (‖T‖ * (n : ℝ)⁻¹ * (2 * γ)) * ∑ i : Fin n, ‖X i ω‖ := by
    have hsum_le : ‖∑ i : Fin n, flrNoiseResidual P γ (X i) (ε i) ω • X i ω‖ ≤
        (2 * γ) * ∑ i : Fin n, ‖X i ω‖ := by
      rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hηω i) (norm_nonneg _)
    calc S ω ≤ ‖T‖ * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, flrNoiseResidual P γ (X i) (ε i) ω • X i ω‖ :=
          T.le_opNorm _
      _ = ‖T‖ * ((n : ℝ)⁻¹ * ‖∑ i : Fin n, flrNoiseResidual P γ (X i) (ε i) ω • X i ω‖) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le
          (inv_nonneg.mpr (Nat.cast_nonneg n))) (norm_nonneg T)).trans_eq (by ring)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖X i ω‖)
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hS_le 2).trans ((by ring :
    ((‖T‖ * (n : ℝ)⁻¹ * (2 * γ)) * ∑ i : Fin n, ‖X i ω‖) ^ 2 =
      (‖T‖ * (n : ℝ)⁻¹ * (2 * γ)) ^ 2 * (∑ i : Fin n, ‖X i ω‖) ^ 2).le.trans
    (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)))

private lemma trace_and_effDim_pos_of_nontrivial {Ω₀ H : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [Nontrivial H] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X₀ : Ω₀ → H} {C_A : ℝ} (hA : IsFLRAssumpA P₀ X₀ C_A) {lam : ℝ} (hlam : 0 < lam) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    0 < ‖Γ‖ ∧ 0 < Γ.operatorTrace ∧ 0 < Γ.effectiveDimension lam := by
  intro Γ
  have hΓ_nn := centeredCovarianceOperator_nonneg P₀ X₀; have hΓ_tc := hA.traceClass_cov
  have hnorm : 0 < ‖Γ‖ := by
    by_contra h0; push Not at h0
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hker : x ∈ LinearMap.ker (Γ : H →ₗ[ℝ] H) := by simp [norm_le_zero_iff.mp h0]
    rw [((isFLRAssumpA_def P₀ X₀ C_A).mp hA).2.2.2.1, Submodule.mem_bot] at hker; exact hx hker
  obtain ⟨ι, e, s, _, hs_nn, hs_sum, heig, htr_eq, hker_iff⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_traceClass_pos hΓ_nn hΓ_tc
  have hs_pos : ∀ j, 0 < s j := hker_iff.mp ((isFLRAssumpA_def P₀ X₀ C_A).mp hA).2.2.2.1
  obtain ⟨j₀⟩ : Nonempty ι := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H); by_contra h; rw [not_nonempty_iff] at h
    exact hx (e.repr.injective (by ext j; exact (h.false j).elim))
  have heff_sum : Summable (fun j : ι ↦ s j / (s j + lam)) :=
    Summable.of_nonneg_of_le (fun j ↦ div_nonneg (hs_nn j) (by linarith [hs_nn j]))
      (fun j ↦ div_le_div_of_nonneg_left (hs_nn j) hlam (by linarith [hs_nn j]))
      (hs_sum.div_const lam)
  refine ⟨hnorm, htr_eq ▸ (hs_pos j₀).trans_le (hs_sum.le_tsum j₀ fun k _ ↦ hs_nn k), ?_⟩
  rw [ContinuousLinearMap.effectiveDimension_eq_tsum hΓ_nn hΓ_tc hlam e s heig]
  exact (div_pos (hs_pos j₀) (by linarith [hs_nn j₀])).trans_le
    (heff_sum.le_tsum j₀ fun k _ ↦ div_nonneg (hs_nn k) (by linarith [hs_nn k]))

private lemma one_sub_measureReal_le_eq_measureReal_lt' {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (t : ℝ) :
    P.real {ω | t < f ω} = 1 - P.real {ω | f ω ≤ t} := by
  have hc := measureReal_compl₀ (hf.aemeasurable.nullMeasurable measurableSet_Iic :
    NullMeasurableSet {ω | f ω ≤ t} P)
  change P.real {ω | f ω ≤ t}ᶜ = P.real Set.univ - P.real {ω | f ω ≤ t} at hc
  rw [show ({ω | f ω ≤ t})ᶜ = {ω | t < f ω} by
      ext; simp only [mem_compl_iff, mem_ofPred_eq, not_le], probReal_univ] at hc
  exact hc

end PrivateHelpers

/-! ### 3. Main Theorem Part 1: Finite-sample, unified L²/prediction, asymptotic, and Assump (C) -/

section MainPart1

variable {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- Finite-sample Part 1 core bound accepting either `C(δ) ω_n ≤ γ` or the asymptotic
`C₀ ω_n ≤ γ` threshold together with `η_noise < (1 / 2) * ((27 / 8192) / C_A ^ 6) * γ`. -/
private theorem thm_mainflr_part1_finite_aux {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {C_A r C_B κ v_κ lam γ δ : ℝ} {n : ℕ} {X : Fin n → Ω → H} {ε y : Fin n → Ω → ℝ} {f₀ : H}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hS : IsFLRSample P X ε y f₀)
    (hmap : ∀ i, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hn : 0 < n) (hlam : 0 < lam) (hδ₀ : 0 < δ)
    (hγ_mom : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    (hγ_rate : flrMainPart1Const C_A C_B r ‖centeredCovarianceOperator (P₀.map X₀)‖ δ *
        flrRate (centeredCovarianceOperator (P₀.map X₀)) n lam γ κ v_κ r ≤ γ ∨
      (flrMainPart1Const C_A C_B r ‖centeredCovarianceOperator (P₀.map X₀)‖ 8 *
          flrRate (centeredCovarianceOperator (P₀.map X₀)) n lam γ κ v_κ r ≤ γ ∧
        Real.sqrt (8 / δ) * Real.sqrt (flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
          (centeredCovarianceOperator (P₀.map X₀)).effectiveDimension lam / n) <
          (1 / 2 : ℝ) * ((27 / 8192 : ℝ) / C_A ^ 6) * γ))
    (heps : (centeredCovarianceOperator (P₀.map X₀)).effectiveDimension lam / ((n : ℝ) * lam) ≤
      flrMainPart1Eps C_A ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace δ) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let C := flrMainPart1Const C_A C_B r ‖Γ‖ δ
    let ω_n := flrRate Γ n lam γ κ v_κ r
    1 - δ ≤ P.real {ω |
        ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (flrHuberEstimator γ lam X y ω - f₀)‖ ≤
          C * ω_n} ∧
      P.real {ω |
        C * ω_n < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (flrHuberEstimator γ lam X y ω - f₀)‖} <
        δ := by
  intro Γ C ω_n
  have hv_pos := flrMomentBound_pos (κ := κ) ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.1
  have hγ_pos : 0 < γ := lt_of_lt_of_le
    (mul_pos two_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) hv_pos) _)) hγ_mom
  have hC_pos := flrMainPart1Const_pos hA.1 C_B r ‖Γ‖ δ
  have hω_pos := flrRate_pos (κ := κ) Γ n r hlam hγ_pos.le
    ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.1.le
  let R : ℝ := C * ω_n; have hR_pos : 0 < R := mul_pos hC_pos hω_pos
  by_cases hNontriv : Nontrivial H
  · have hΓ_nn := centeredCovarianceOperator_nonneg P₀ X₀
    have hΓ_hs := isHilbertSchmidt_of_traceClass_pos' hΓ_nn hA.traceClass_cov
    obtain ⟨hΓ_norm_pos, _, heff_pos⟩ := trace_and_effDim_pos_of_nontrivial hA hlam
    have hX_meas := hS.2.2.1; have hε_meas := hS.2.2.2.1
    have hy_meas (i : Fin n) : Measurable (y i) := by
      rw [hS.1 i]
      exact ((continuous_const.inner continuous_id).measurable.comp (hX_meas i)).add (hε_meas i)
    have hX₀ε₀_meas : AEMeasurable (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)) P₀ :=
      hA.2.1.aestronglyMeasurable.aemeasurable.prodMk
        ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.2.2.1.aestronglyMeasurable.aemeasurable
    have hX_law (i : Fin n) : P.map (X i) = P₀.map X₀ :=
      map_fst_eq_of_prod_eq' hX₀ε₀_meas ((hX_meas i).aemeasurable.prodMk (hε_meas i).aemeasurable)
        (hmap i)
    have hX_indep : iIndepFun X P := hS.2.1.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
    let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
    let Z_cov : Ω → ℝ := fun ω ↦ (T.comp (Γ - flrSampleCov X ω)).hilbertSchmidtNorm
    obtain ⟨_, hZ_cov_sq_int⟩ := cov_norm_meas_integrable_sq hn hA hX_meas hX_law T
    have hcov_mse := prp_ttn_mse_of_law hn hA hX_meas hX_indep hX_law hlam
    let E₁ : Set Ω := {ω | Real.sqrt lam < Z_cov ω}
    have hE₁ : P.real E₁ ≤ δ / 4 := by
      have hcheb := TauCeti.meas_gt_le_div_sq_of_integral_sq_le hZ_cov_sq_int hcov_mse
        (Real.sqrt_pos.mpr hlam)
      rw [Real.sq_sqrt hlam.le] at hcheb
      have hmax_pos : (0 : ℝ) < max Γ.operatorTrace 1 := by positivity
      have hbd : (C_A ^ 4 * Γ.operatorTrace * Γ.effectiveDimension lam / (n : ℝ)) / lam ≤
          δ / 4 := by
        calc _ = C_A ^ 4 * Γ.operatorTrace * (Γ.effectiveDimension lam / ((n : ℝ) * lam)) := by
              ring
          _ ≤ C_A ^ 4 * max Γ.operatorTrace 1 * (δ / (4 * C_A ^ 4 * max Γ.operatorTrace 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hA.1.le 4))
                (heps.trans (min_le_left _ _)) (div_nonneg heff_pos.le (by positivity))
                (mul_nonneg (pow_nonneg hA.1.le 4) hmax_pos.le)
          _ = δ / 4 := by field_simp [hA.1.ne', hmax_pos.ne']
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hcheb.trans (ENNReal.ofReal_le_ofReal hbd))).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    let S_noise : Ω → ℝ := fun ω ↦
      ‖T ((n : ℝ)⁻¹ • ∑ i : Fin n, flrNoiseResidual P γ (X i) (ε i) ω • X i ω)‖
    obtain ⟨_, hS_noise_sq_int⟩ :=
      noise_norm_meas_integrable_sq hA hX_meas hε_meas hX_law T hγ_pos.le
    have hnoise_mse := lem_ep_mse_of_map_eq hA hD hn hlam hγ_pos hX_meas hε_meas hS.2.1 hmap
    let V_noise :=
      flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension lam / n
    have hV_pos : 0 < V_noise := by
      have : 0 < γ ^ (1 - flrCheckKappa κ) := Real.rpow_pos_of_pos hγ_pos _
      positivity
    let η_noise := Real.sqrt (8 / δ) * Real.sqrt V_noise
    have hη_pos : 0 < η_noise :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hV_pos)
    let E₂ : Set Ω := {ω | η_noise < S_noise ω}
    have hE₂ : P.real E₂ ≤ δ / 4 := by
      have hcheb := TauCeti.meas_gt_le_div_sq_of_integral_sq_le hS_noise_sq_int (v := 2 * V_noise)
        (hnoise_mse.trans_eq (by dsimp only [V_noise]; ring)) hη_pos
      have hsq : η_noise ^ 2 = (8 / δ) * V_noise := by
        dsimp only [η_noise]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hV_pos.le]
      rw [show (2 * V_noise) / η_noise ^ 2 = δ / 4 by
          rw [hsq]; field_simp [hV_pos.ne', hδ₀.ne']; ring] at hcheb
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    obtain ⟨D, hDc, hDne, hDsub, hDense⟩ :=
      exists_countable_dense_cfcSqrt_ball Γ lam R hR_pos.le
    let μ₀ : Measure (H × ℝ) := P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))
    let M : ℝ := 4 * C_A ^ 2 * R
    let ℱ : Set (H × ℝ → ℝ) := (flrEmpProcTest γ M) '' D
    let t_ep : ℝ := (1 / 2 : ℝ) * ((27 / 4096 : ℝ) / C_A ^ 6) * min R γ * R
    have hE₃_ex : ∃ E₃ : Set Ω, P.real E₃ ≤ δ / 4 ∧
        ∀ ω ∉ E₃, ‖Γ‖ ≤ lam ∨ empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ (X i ω, ε i ω)) ≤ t_ep := by
      by_cases hle : ‖Γ‖ ≤ lam
      · exact ⟨∅, by simp only [measureReal_empty]; positivity, fun _ _ ↦ Or.inl hle⟩
      · push Not at hle
        have heps₂ : Γ.effectiveDimension lam / ((n : ℝ) * lam) ≤
            (((27 / 4096 : ℝ) / C_A ^ 6) * (δ / 4) / (64 * C_A ^ 2)) ^ 2 / ‖Γ‖ :=
          heps.trans ((min_le_right _ _).trans (div_le_div_of_nonneg_left (sq_nonneg _)
            hΓ_norm_pos (le_max_left ‖Γ‖ 1)))
        have hmark := flr_step2_emp_proc_markov hA hD hn hlam hle hγ_pos hR_pos
          (div_pos hδ₀ (by norm_num)) heps₂ hX_meas hε_meas hS.2.1 hmap hDc hDne hDsub
        have hdisc_meas :
            Measurable (fun ω ↦ empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ (X i ω, ε i ω))) :=
          (measurable_empiricalSupDiscrepancy μ₀ (hDc.image _)
            (fun _ ⟨_, _, h⟩ ↦ h ▸ measurable_flrEmpProcTest hγ_pos.le
              (by dsimp only [M]; positivity) _)).comp
            (measurable_pi_iff.mpr fun i ↦ (hX_meas i).prodMk (hε_meas i))
        let E₃ : Set Ω := {ω | t_ep < empiricalSupDiscrepancy μ₀ ℱ (fun i ↦ (X i ω, ε i ω))}
        have hc := one_sub_measureReal_le_eq_measureReal_lt' (P := P) hdisc_meas t_ep
        exact ⟨E₃, by linarith only [hc, hmark], fun ω hω ↦ Or.inr (not_lt.mp hω)⟩
    obtain ⟨E₃, hE₃, hE₃_good⟩ := hE₃_ex
    have hstep3 := flr_step3_upper hΓ_nn hlam hγ_pos hS hB hD hmap
    let C_B_eff : ℝ := C_B * max 1 (‖Γ‖ ^ (r - 1 / 2))
    let E₄ : Set Ω := {ω | ¬ ∀ u : H,
      |-(2 * lam) * ⟪f₀, u⟫_ℝ + (n : ℝ)⁻¹ * ∑ i : Fin n, huberDeriv γ (ε i ω) * ⟪X i ω, u⟫_ℝ| ≤
        (2 * C_B_eff * lam ^ (flrCheckR r + 1 / 2) +
          flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ) *
            Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖ + S_noise ω) *
          ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖}
    have hE₄ : P.real E₄ = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff]; left; refine ae_iff.mp ?_
      filter_upwards [hstep3] with ω hω
      simpa only [E₄, S_noise, flrNoiseResidual_def, mem_ofPred_eq, not_not] using hω
    let E_err : Set Ω := {ω | R < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
      (flrHuberEstimator γ lam X y ω - f₀)‖}
    have hE_err_sub : E_err ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
      intro ω hω_err; by_contra hnot
      simp only [mem_union, not_or] at hnot
      rcases hnot with ⟨⟨⟨hω₁, hω₂⟩, hω₃⟩, hω₄⟩
      have hZ_le : Z_cov ω ≤ Real.sqrt lam := not_lt.mp hω₁
      have hS_le : S_noise ω ≤ η_noise := not_lt.mp hω₂
      have hstep3_ω := not_not.mp hω₄
      let u : H := flrContractPt Γ lam (flrHuberEstimator γ lam X y ω) f₀ R - f₀
      have hbig : R ≤ ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
          (flrHuberEstimator γ lam X y ω - f₀)‖ := le_of_lt hω_err
      have hu_eq : ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖ = R :=
        norm_cfcSqrt_flrContractPt_sub_eq Γ lam (flrHuberEstimator γ lam X y ω) f₀ hR_pos hbig
      have hcoer := flr_step2_empirical_coercivity hA hD hlam hR_pos hγ_mom hDense ω
        (fun i ↦ congrFun (hS.1 i) ω) hbig (hE₃_good ω hω₃)
      change ((27 / 8192 : ℝ) / C_A ^ 6) * min R γ * R ≤
        -(2 * lam) * ⟪f₀, u⟫_ℝ + (n : ℝ)⁻¹ * ∑ i : Fin n, huberDeriv γ (ε i ω) * ⟪X i ω, u⟫_ℝ
        at hcoer
      have hup_u : -(2 * lam) * ⟪f₀, u⟫_ℝ +
          (n : ℝ)⁻¹ * ∑ i : Fin n, huberDeriv γ (ε i ω) * ⟪X i ω, u⟫_ℝ ≤
          (2 * C_B_eff * lam ^ (flrCheckR r + 1 / 2) +
            flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ) *
              Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖ + S_noise ω) * R := by
        rw [← hu_eq]; exact (le_abs_self _).trans (hstep3_ω u)
      have hhs_neg : (T.comp (flrSampleCov X ω - Γ)).hilbertSchmidtNorm = Z_cov ω := by
        have heq : T.comp (flrSampleCov X ω - Γ) = (-1 : ℝ) • T.comp (Γ - flrSampleCov X ω) := by
          rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub]; module
        rw [heq, ContinuousLinearMap.hilbertSchmidtNorm_smul, norm_neg, norm_one, one_mul]
      have hop_le : Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖ ≤ Real.sqrt 2 := by
        have h1 := opNorm_invSqrt_sampleCov_invSqrt_le hΓ_nn hΓ_hs hlam X ω
        change ‖T.comp ((flrSampleCov X ω).comp T)‖ ≤
          1 + (T.comp (flrSampleCov X ω - Γ)).hilbertSchmidtNorm / Real.sqrt lam at h1
        rw [hhs_neg] at h1
        have hdiv : Z_cov ω / Real.sqrt lam ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hlam)).mpr hZ_le
        exact Real.sqrt_le_sqrt (h1.trans (by linarith))
      let U := flrMainPart1Upper C_B r ‖Γ‖ δ
      have hU : 2 * C_B_eff ≤ U ∧ Real.sqrt 2 ≤ U ∧ Real.sqrt (8 / δ) ≤ U := by
        dsimp only [U, C_B_eff]; rw [flrMainPart1Upper_def, ← mul_assoc]
        exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)⟩
      have hcR_pos : 0 < ((27 / 8192 : ℝ) / C_A ^ 6) * R ^ 2 := by have := hA.1; positivity
      by_cases hR_le : R ≤ γ
      · have hsum_U : 2 * C_B_eff * lam ^ (flrCheckR r + 1 / 2) +
            flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ) *
              Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖ + S_noise ω ≤ U * ω_n := by
          have h1 := mul_le_mul_of_nonneg_right hU.1 (Real.rpow_nonneg hlam.le (flrCheckR r +
            1 / 2))
          have h2 := (mul_le_mul_of_nonneg_left (hop_le.trans hU.2.1)
            (mul_nonneg hv_pos.le (Real.rpow_nonneg hγ_pos.le (-flrCheckKappa κ)))).trans_eq
            (mul_comm _ U)
          have h3 := hS_le.trans (mul_le_mul_of_nonneg_right hU.2.2 (Real.sqrt_nonneg V_noise))
          dsimp only [ω_n]; rw [flrRate_def]; linarith only [h1, h2, h3]
        have hR_eq_U : U * ω_n = (1 / 2 : ℝ) * ((27 / 8192 : ℝ) / C_A ^ 6) * R := by
          dsimp only [R, C, U]; rw [flrMainPart1Const_def]; field_simp [hA.1.ne']
        have hcomb : ((27 / 8192 : ℝ) / C_A ^ 6) * R ^ 2 ≤
            (1 / 2 : ℝ) * ((27 / 8192 : ℝ) / C_A ^ 6) * R ^ 2 := by
          rw [min_eq_left hR_le] at hcoer
          calc ((27 / 8192 : ℝ) / C_A ^ 6) * R ^ 2 = ((27 / 8192 : ℝ) / C_A ^ 6) * R * R := by ring
            _ ≤ _ := (hcoer.trans hup_u).trans (mul_le_mul_of_nonneg_right hsum_U hR_pos.le)
            _ = _ := by rw [hR_eq_U]; ring
        linarith only [hcomb, hcR_pos]
      · have hγ_lt : γ < R := lt_of_not_ge hR_le
        rcases hγ_rate with h_inl | ⟨hC₀_rate, hη_lt⟩
        · exact absurd h_inl hR_le
        · let U₀ := flrMainPart1Upper C_B r ‖Γ‖ 8
          have hU₀ : 2 * C_B_eff ≤ U₀ ∧ Real.sqrt 2 ≤ U₀ := by
            dsimp only [U₀, C_B_eff]; rw [flrMainPart1Upper_def, ← mul_assoc]
            exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _)⟩
          have hU₀_ω : 2 * C_B_eff * lam ^ (flrCheckR r + 1 / 2) +
              flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ) *
                Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖ ≤ U₀ * ω_n := by
            have h1 := mul_le_mul_of_nonneg_right hU₀.1
              (Real.rpow_nonneg hlam.le (flrCheckR r + 1 / 2))
            have h2 := (mul_le_mul_of_nonneg_left (hop_le.trans hU₀.2)
              (mul_nonneg hv_pos.le (Real.rpow_nonneg hγ_pos.le (-flrCheckKappa κ)))).trans_eq
              (mul_comm _ U₀)
            have hU₀_nn : 0 ≤ U₀ := (flrMainPart1Upper_pos C_B r ‖Γ‖ 8).le
            have hsq_nn : 0 ≤ Real.sqrt (flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) *
                Γ.effectiveDimension lam / n) := Real.sqrt_nonneg _
            dsimp only [ω_n]; rw [flrRate_def]
            nlinarith only [h1, h2, hU₀_nn, hsq_nn]
          have hU₀_γ : U₀ * ω_n ≤ (1 / 2 : ℝ) * ((27 / 8192 : ℝ) / C_A ^ 6) * γ := by
            calc U₀ * ω_n
                = (1 / 2 : ℝ) * ((27 / 8192 : ℝ) / C_A ^ 6) *
                    (flrMainPart1Const C_A C_B r ‖Γ‖ 8 * ω_n) := by
                  dsimp only [U₀]; rw [flrMainPart1Const_def]; field_simp [hA.1.ne']
              _ ≤ _ := mul_le_mul_of_nonneg_left hC₀_rate (by have := hA.1; positivity)
          have hsum_lt : 2 * C_B_eff * lam ^ (flrCheckR r + 1 / 2) +
              flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ) *
                Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖ + S_noise ω <
              ((27 / 8192 : ℝ) / C_A ^ 6) * γ := by
            linarith only [hU₀_ω, hU₀_γ, hS_le, hη_lt]
          rw [min_eq_right hγ_lt.le] at hcoer
          have hlt := (hcoer.trans hup_u).trans_lt (mul_lt_mul_of_pos_right hsum_lt hR_pos)
          linarith only [hlt]
    have hE_err_lt : P.real E_err < δ := by
      have hmono := measureReal_mono hE_err_sub (measure_ne_top P _)
      have h34 : P.real E_err ≤ 3 * δ / 4 := by
        linarith only [hmono, measureReal_union_le (μ := P) (E₁ ∪ E₂ ∪ E₃) E₄,
          measureReal_union_le (μ := P) (E₁ ∪ E₂) E₃, measureReal_union_le (μ := P) E₁ E₂,
          hE₁, hE₂, hE₃, hE₄]
      linarith only [h34, hδ₀]
    have hest_meas : Measurable (fun ω ↦
        ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (flrHuberEstimator γ lam X y ω - f₀)‖) :=
      continuous_norm.measurable.comp
        ((CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) : H →L[ℝ] H).continuous.measurable.comp
          ((measurable_flrHuberEstimator hγ_pos.le hlam hX_meas hy_meas).sub measurable_const))
    have hc := one_sub_measureReal_le_eq_measureReal_lt' (P := P) hest_meas R
    change P.real E_err = 1 - P.real {ω | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
      (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ C * ω_n} at hc
    exact ⟨by linarith only [hc, hE_err_lt], hE_err_lt⟩
  · rw [not_nontrivial_iff_subsingleton] at hNontriv
    have h0 (ω : Ω) :
        ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (flrHuberEstimator γ lam X y ω - f₀)‖ = 0 := by
      rw [Subsingleton.elim (flrHuberEstimator γ lam X y ω - f₀) 0, map_zero, norm_zero]
    rw [show {ω | ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
          (flrHuberEstimator γ lam X y ω - f₀)‖ ≤ C * ω_n} = Set.univ from
        Set.eq_univ_iff_forall.mpr fun ω ↦ by simp only [mem_ofPred_eq, h0 ω]; exact hR_pos.le,
      show {ω | C * ω_n < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H))
          (flrHuberEstimator γ lam X y ω - f₀)‖} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun ω ↦ by
          simp only [mem_ofPred_eq, h0 ω]; exact not_lt.mpr hR_pos.le,
      probReal_univ, measureReal_empty]
    exact ⟨by linarith only [hδ₀], hδ₀⟩

/-- **Theorem 1, Part 1 (finite-sample fixed-`δ` bound)**:
under Assumptions (A), (B), (D), `0 < n`, `0 < lam`, `0 < δ`,
`2 (4 v_{\check\kappa})^{1/(1+\check\kappa)} ≤ γ`, `C(δ) ω_n ≤ γ`, and
`N(λ) / (n λ) ≤ ε(δ)`, the penalized adaptive Huber estimator satisfies
`‖(Γ + λ I)^{1/2} (\hat f - f_0)‖ ≤ C(δ) ω_n` with probability at least `1 - δ`. -/
theorem thm_mainflr_part1_finite {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {C_A r C_B κ v_κ lam γ δ : ℝ} {n : ℕ} {X : Fin n → Ω → H} {ε y : Fin n → Ω → ℝ} {f₀ : H}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hS : IsFLRSample P X ε y f₀)
    (hmap : ∀ i, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hn : 0 < n) (hlam : 0 < lam) (hδ₀ : 0 < δ)
    (hγ_mom : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    (hγ_rate : flrMainPart1Const C_A C_B r ‖centeredCovarianceOperator (P₀.map X₀)‖ δ *
        flrRate (centeredCovarianceOperator (P₀.map X₀)) n lam γ κ v_κ r ≤ γ)
    (heps : (centeredCovarianceOperator (P₀.map X₀)).effectiveDimension lam / ((n : ℝ) * lam) ≤
      flrMainPart1Eps C_A ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace δ) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let C := flrMainPart1Const C_A C_B r ‖Γ‖ δ
    let ω_n := flrRate Γ n lam γ κ v_κ r
    1 - δ ≤ P.real {ω |
        ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (flrHuberEstimator γ lam X y ω - f₀)‖ ≤
          C * ω_n} ∧
      P.real {ω |
        C * ω_n < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (flrHuberEstimator γ lam X y ω - f₀)‖} <
        δ :=
  thm_mainflr_part1_finite_aux hA hB hD hS hmap hn hlam hδ₀ hγ_mom (Or.inl hγ_rate) heps

/-- **Unified prediction and `L²` finite-sample corollary (`thm_mainflr_part1_pred_l2_finite`)**:
under the hypotheses of `thm_mainflr_part1_finite`, with probability at least `1 - δ` both the
prediction error `‖Γ^{1/2}(\hat f - f_0)‖` and the $L^2$ error `‖\hat f - f_0‖` satisfy
`‖Γ^{1/2}(\hat f - f_0)‖ ≤ √2 C(δ) ω_n` and `‖\hat f - f_0‖ ≤ √2 C(δ) (ω_n / √λ)`. -/
theorem thm_mainflr_part1_pred_l2_finite {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {C_A r C_B κ v_κ lam γ δ : ℝ} {n : ℕ} {X : Fin n → Ω → H} {ε y : Fin n → Ω → ℝ} {f₀ : H}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hS : IsFLRSample P X ε y f₀)
    (hmap : ∀ i, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hn : 0 < n) (hlam : 0 < lam) (hδ₀ : 0 < δ)
    (hγ_mom : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    (hγ_rate : flrMainPart1Const C_A C_B r ‖centeredCovarianceOperator (P₀.map X₀)‖ δ *
        flrRate (centeredCovarianceOperator (P₀.map X₀)) n lam γ κ v_κ r ≤ γ)
    (heps : (centeredCovarianceOperator (P₀.map X₀)).effectiveDimension lam / ((n : ℝ) * lam) ≤
      flrMainPart1Eps C_A ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace δ) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let C := flrMainPart1Const C_A C_B r ‖Γ‖ δ
    let ω_n := flrRate Γ n lam γ κ v_κ r
    let fhat := flrHuberEstimator γ lam X y
    1 - δ ≤ P.real {ω |
        ‖CFC.sqrt Γ (fhat ω - f₀)‖ ≤ Real.sqrt 2 * C * ω_n ∧
        ‖fhat ω - f₀‖ ≤ Real.sqrt 2 * C * (ω_n / Real.sqrt lam)} ∧
      P.real {ω |
        Real.sqrt 2 * C * ω_n < ‖CFC.sqrt Γ (fhat ω - f₀)‖ ∨
        Real.sqrt 2 * C * (ω_n / Real.sqrt lam) < ‖fhat ω - f₀‖} < δ := by
  intro Γ C ω_n fhat
  obtain ⟨hle, hlt⟩ := thm_mainflr_part1_finite hA hB hD hS hmap hn hlam hδ₀ hγ_mom
    hγ_rate heps
  have hΓ_nn := centeredCovarianceOperator_nonneg P₀ X₀
  have hsqrt_lam : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have himp (ω : Ω)
      (hω : ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ≤ C * ω_n) :
      ‖CFC.sqrt Γ (fhat ω - f₀)‖ ≤ Real.sqrt 2 * C * ω_n ∧
        ‖fhat ω - f₀‖ ≤ Real.sqrt 2 * C * (ω_n / Real.sqrt lam) := by
    have hsum := (norm_cfcSqrt_add_smul_equiv hΓ_nn hlam.le (fhat ω - f₀)).1.trans
      ((mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg 2)).trans_eq (mul_assoc _ _ _).symm)
    refine ⟨by linarith only [hsum, mul_nonneg hsqrt_lam.le (norm_nonneg (fhat ω - f₀))], ?_⟩
    rw [mul_div_assoc', le_div_iff₀' hsqrt_lam]
    linarith only [hsum, norm_nonneg (CFC.sqrt Γ (fhat ω - f₀))]
  refine ⟨hle.trans (measureReal_mono himp (measure_ne_top P _)),
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans_lt hlt⟩
  by_contra hnot; rcases hω with h1 | h2
  · exact not_le_of_gt h1 (himp ω (le_of_not_gt hnot)).1
  · exact not_le_of_gt h2 (himp ω (le_of_not_gt hnot)).2

private lemma eventually_mainflr_part1_bounds' {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A r C_B κ v_κ δ : ℝ} (lam γ : ℕ → ℝ)
    (hA : IsFLRAssumpA P₀ X₀ C_A) (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hδ₀ : 0 < δ)
    (hlam : ∀ᶠ n in atTop, 0 < lam n)
    (hγ_mom : ∀ᶠ n in atTop,
      2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ n)
    (hγ_rate : ∀ᶠ n in atTop,
      flrMainPart1Const C_A C_B r ‖centeredCovarianceOperator (P₀.map X₀)‖ 8 *
        flrRate (centeredCovarianceOperator (P₀.map X₀)) n (lam n) (γ n) κ v_κ r ≤ γ n)
    (heff_tendsto : Tendsto (fun n ↦
      (centeredCovarianceOperator (P₀.map X₀)).effectiveDimension (lam n) / ((n : ℝ) * lam n))
      atTop (𝓝 0)) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    ∀ᶠ n in atTop,
      (flrMainPart1Const C_A C_B r ‖Γ‖ 8 * flrRate Γ n (lam n) (γ n) κ v_κ r ≤ γ n ∧
        Real.sqrt (8 / δ) * Real.sqrt (flrMomentBound κ v_κ * (γ n) ^ (1 - flrCheckKappa κ) *
          Γ.effectiveDimension (lam n) / n) <
          (1 / 2 : ℝ) * ((27 / 8192 : ℝ) / C_A ^ 6) * γ n) ∧
      Γ.effectiveDimension (lam n) / ((n : ℝ) * lam n) ≤
        flrMainPart1Eps C_A ‖Γ‖ Γ.operatorTrace δ := by
  intro Γ
  have hΓ_nn := centeredCovarianceOperator_nonneg P₀ X₀
  have hΓ_tc := hA.traceClass_cov
  have hκ_pos : 0 < flrCheckKappa κ :=
    flrCheckKappa_pos ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).1
  have hv_pos := flrMomentBound_pos (κ := κ) ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.1
  have heps_pos := flrMainPart1Eps_pos hA.1 ‖Γ‖ Γ.operatorTrace hδ₀
  have heff_n_zero : Tendsto (fun n : ℕ ↦ Γ.effectiveDimension (lam n) / (n : ℝ))
      atTop (𝓝 0) := by
    let M : ℝ := max 1 Γ.operatorTrace
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hdom : ∀ᶠ n : ℕ in atTop,
        ‖Γ.effectiveDimension (lam n) / (n : ℝ)‖ ≤
          M * (Γ.effectiveDimension (lam n) / ((n : ℝ) * lam n) + (n : ℝ)⁻¹) := by
      filter_upwards [eventually_ge_atTop 1, hlam] with n hn1 hlamn
      have hn_pos : (0 : ℝ) < n := by positivity
      have heff_nn : 0 ≤ Γ.effectiveDimension (lam n) :=
        ContinuousLinearMap.effectiveDimension_nonneg Γ (lam n)
      have heff_div_nn : 0 ≤ Γ.effectiveDimension (lam n) / ((n : ℝ) * lam n) :=
        div_nonneg heff_nn (mul_nonneg hn_pos.le hlamn.le)
      rw [Real.norm_of_nonneg (div_nonneg heff_nn hn_pos.le)]
      rcases le_or_gt (lam n) 1 with hlam1 | hlam1
      · have h1 : Γ.effectiveDimension (lam n) / (n : ℝ) =
            lam n * (Γ.effectiveDimension (lam n) / ((n : ℝ) * lam n)) := by
          field_simp [hn_pos.ne', hlamn.ne']
        rw [h1]
        exact (mul_le_of_le_one_left heff_div_nn hlam1).trans
          ((le_mul_of_one_le_left heff_div_nn (le_max_left 1 Γ.operatorTrace)).trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hM_pos.le))
      · have htr_le : Γ.effectiveDimension (lam n) ≤ M := by
          calc Γ.effectiveDimension (lam n) ≤ Γ.operatorTrace / lam n :=
                ContinuousLinearMap.effectiveDimension_le_operatorTrace_div hΓ_nn hΓ_tc hlamn
            _ ≤ M / lam n := div_le_div_of_nonneg_right (le_max_right 1 Γ.operatorTrace) hlamn.le
            _ ≤ M := div_le_self hM_pos.le hlam1.le
        exact ((div_le_div_of_nonneg_right htr_le hn_pos.le).trans_eq (div_eq_mul_inv M n)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left heff_div_nn) hM_pos.le)
    have hzero : Tendsto (fun n : ℕ ↦
        M * (Γ.effectiveDimension (lam n) / ((n : ℝ) * lam n) + (n : ℝ)⁻¹)) atTop (𝓝 0) := by
      dsimp only [Γ]
      simpa only [Function.comp_def, add_zero, mul_zero] using (heff_tendsto.add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).const_mul M
    exact squeeze_zero_norm' hdom hzero
  have hsqrt_zero : Tendsto
      (fun n : ℕ ↦ Real.sqrt (2 / δ * (Γ.effectiveDimension (lam n) / (n : ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using
      ((heff_n_zero.const_mul (2 / δ)).sqrt)
  have hc_pos : (0 : ℝ) < (1 / 2 : ℝ) * ((27 / 8192 : ℝ) / C_A ^ 6) := by
    have := hA.1; positivity
  filter_upwards [eventually_ge_atTop 1, hlam, hγ_mom, hγ_rate,
    heff_tendsto.eventually (gt_mem_nhds heps_pos),
    hsqrt_zero.eventually (gt_mem_nhds hc_pos)]
    with n hn1 hlamn hγn hraten hepsn hsqrtn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hv_mom_pos : 0 < flrMomentBound κ v_κ := hv_pos
  have hbase_pos : 0 < (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) :=
    Real.rpow_pos_of_pos (mul_pos (by norm_num) hv_mom_pos) _
  have hγ_pos : 0 < γ n := lt_of_lt_of_le (mul_pos two_pos hbase_pos) hγn
  have hpow_le : 4 * flrMomentBound κ v_κ ≤ (γ n) ^ (1 + flrCheckKappa κ) := by
    have h1 : (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ n :=
      (le_mul_of_one_le_left hbase_pos.le one_le_two).trans hγn
    have h2 := Real.rpow_le_rpow hbase_pos.le h1 (by linarith : 0 ≤ 1 + flrCheckKappa κ)
    rwa [← Real.rpow_mul (mul_nonneg (by norm_num) hv_mom_pos.le),
      inv_mul_cancel₀ (by linarith : 1 + flrCheckKappa κ ≠ 0), Real.rpow_one] at h2
  have hη_le : Real.sqrt (8 / δ) * Real.sqrt (flrMomentBound κ v_κ *
        (γ n) ^ (1 - flrCheckKappa κ) * Γ.effectiveDimension (lam n) / n) ≤
      Real.sqrt (2 / δ * (Γ.effectiveDimension (lam n) / (n : ℝ))) * γ n := by
    have hfrac : flrMomentBound κ v_κ * (γ n) ^ (-(1 + flrCheckKappa κ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg hγ_pos.le, ← div_eq_mul_inv,
        div_le_iff₀ (Real.rpow_pos_of_pos hγ_pos _)]
      linarith
    have hrpow : (γ n) ^ (1 - flrCheckKappa κ) =
        (γ n) ^ (-(1 + flrCheckKappa κ)) * (γ n) ^ 2 := by
      rw [← Real.rpow_natCast (γ n) 2, ← Real.rpow_add hγ_pos]
      congr 1; norm_num; ring
    have heff_nn : 0 ≤ Γ.effectiveDimension (lam n) :=
      ContinuousLinearMap.effectiveDimension_nonneg Γ (lam n)
    have hinside : 8 / δ * (flrMomentBound κ v_κ * (γ n) ^ (1 - flrCheckKappa κ) *
          Γ.effectiveDimension (lam n) / n) ≤
        2 / δ * (Γ.effectiveDimension (lam n) / (n : ℝ)) * (γ n) ^ 2 := by
      rw [hrpow]
      calc 8 / δ * (flrMomentBound κ v_κ * ((γ n) ^ (-(1 + flrCheckKappa κ)) * (γ n) ^ 2) *
              Γ.effectiveDimension (lam n) / n)
          = (8 / δ) * (flrMomentBound κ v_κ * (γ n) ^ (-(1 + flrCheckKappa κ))) *
              (Γ.effectiveDimension (lam n) / (n : ℝ)) * (γ n) ^ 2 := by ring
        _ ≤ (8 / δ) * (1 / 4) * (Γ.effectiveDimension (lam n) / (n : ℝ)) * (γ n) ^ 2 := by
            gcongr
        _ = _ := by ring
    rw [← Real.sqrt_mul (by positivity)]
    exact (Real.sqrt_le_sqrt hinside).trans_eq <| by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hγ_pos.le]
  exact ⟨⟨hraten, hη_le.trans_lt (mul_lt_mul_of_pos_right hsqrtn hγ_pos)⟩, hepsn.le⟩

/-- **Theorem 1, Part 1 (convergence in probability)**:
there exists a universal constant `C₀ > 0` (independent of `δ`, sample spaces, and tuning
sequences) such that for any sequences `(P_n, X_n, ε_n, y_n, lam_n, γ_n)` satisfying
Assumptions (A), (B), (D), `∀ᶠ n, 2 (4 v_{\check\kappa})^{1/(1+\check\kappa)} ≤ γ_n`,
`∀ᶠ n, C₀ * ω_n ≤ γ_n`, and `N(λ_n) / (n λ_n) → 0`, we have
`‖(Γ + λ_n I)^{1/2} (\hat f - f_0)‖ = O_p(ω_n)`. -/
theorem thm_mainflr_part1 {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A r C_B κ v_κ : ℝ} {f₀ : H}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    ∃ C₀ > 0,
      ∀ {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
        (P_n : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P_n n)]
        (X_n : ∀ n, Fin n → Ωs n → H) (ε_n y_n : ∀ n, Fin n → Ωs n → ℝ)
        (lam γ : ℕ → ℝ),
        (∀ᶠ n in atTop, IsFLRSample (P_n n) (X_n n) (ε_n n) (y_n n) f₀) →
        (∀ᶠ n in atTop, ∀ i : Fin n,
          (P_n n).map (fun ω ↦ (X_n n i ω, ε_n n i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))) →
        (∀ᶠ n in atTop, 0 < lam n) →
        (∀ᶠ n in atTop,
          2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ n) →
        (∀ᶠ n in atTop, C₀ * flrRate Γ n (lam n) (γ n) κ v_κ r ≤ γ n) →
        Tendsto (fun n ↦ Γ.effectiveDimension (lam n) / ((n : ℝ) * lam n)) atTop (𝓝 0) →
        ∀ δ : ℝ, 0 < δ → δ < 1 →
          ∃ C > 0, ∀ᶠ n in atTop,
            let ω_n := flrRate Γ n (lam n) (γ n) κ v_κ r
            1 - δ ≤ (P_n n).real {ω |
                ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H))
                  (flrHuberEstimator (γ n) (lam n) (X_n n) (y_n n) ω - f₀)‖ ≤ C * ω_n} ∧
              (P_n n).real {ω |
                C * ω_n < ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H))
                  (flrHuberEstimator (γ n) (lam n) (X_n n) (y_n n) ω - f₀)‖} < δ := by
  intro Γ
  refine ⟨flrMainPart1Const C_A C_B r ‖Γ‖ 8, flrMainPart1Const_pos hA.1 C_B r ‖Γ‖ 8,
    fun P_n _ X_n ε_n y_n lam γ hS hmap hlam hγ_mom hγ_rate heff_tendsto δ hδ₀ _ ↦ ?_⟩
  refine ⟨flrMainPart1Const C_A C_B r ‖Γ‖ δ, flrMainPart1Const_pos hA.1 C_B r ‖Γ‖ δ, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hS, hmap, hlam, hγ_mom,
    eventually_mainflr_part1_bounds' lam γ hA hD hδ₀ hlam hγ_mom hγ_rate heff_tendsto]
    with n hn1 hSn hmapn hlamn hγn hbn
  exact thm_mainflr_part1_finite_aux hA hB hD hSn hmapn hn1 hlamn hδ₀ hγn (Or.inr hbn.1) hbn.2

/-- **Unified asymptotic `O_p` prediction and `L²` error corollary (`thm_mainflr_part1_pred_l2`)**:
under the hypotheses of `thm_mainflr_part1`, we simultaneously have
`‖Γ^{1/2}(\hat f - f_0)‖ = O_p(ω_n)` and `‖\hat f - f_0‖ = O_p(ω_n / √λ_n)`. -/
theorem thm_mainflr_part1_pred_l2 {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A r C_B κ v_κ : ℝ} {f₀ : H}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    ∃ C₀ > 0,
      ∀ {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
        (P_n : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P_n n)]
        (X_n : ∀ n, Fin n → Ωs n → H) (ε_n y_n : ∀ n, Fin n → Ωs n → ℝ)
        (lam γ : ℕ → ℝ),
        (∀ᶠ n in atTop, IsFLRSample (P_n n) (X_n n) (ε_n n) (y_n n) f₀) →
        (∀ᶠ n in atTop, ∀ i : Fin n,
          (P_n n).map (fun ω ↦ (X_n n i ω, ε_n n i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀))) →
        (∀ᶠ n in atTop, 0 < lam n) →
        (∀ᶠ n in atTop,
          2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ n) →
        (∀ᶠ n in atTop, C₀ * flrRate Γ n (lam n) (γ n) κ v_κ r ≤ γ n) →
        Tendsto (fun n ↦ Γ.effectiveDimension (lam n) / ((n : ℝ) * lam n)) atTop (𝓝 0) →
        ∀ δ : ℝ, 0 < δ → δ < 1 →
          ∃ C > 0, ∀ᶠ n in atTop,
            let ω_n := flrRate Γ n (lam n) (γ n) κ v_κ r
            let fhat := flrHuberEstimator (γ n) (lam n) (X_n n) (y_n n)
            1 - δ ≤ (P_n n).real {ω |
                ‖CFC.sqrt Γ (fhat ω - f₀)‖ ≤ C * ω_n ∧
                ‖fhat ω - f₀‖ ≤ C * (ω_n / Real.sqrt (lam n))} ∧
              (P_n n).real {ω |
                C * ω_n < ‖CFC.sqrt Γ (fhat ω - f₀)‖ ∨
                C * (ω_n / Real.sqrt (lam n)) < ‖fhat ω - f₀‖} < δ := by
  intro Γ
  obtain ⟨C₀, hC₀, hpart1⟩ := thm_mainflr_part1 hA hB hD
  refine ⟨C₀, hC₀, fun P_n _ X_n ε_n y_n lam γ hS hmap hlam hγ_mom hγ_rate heff_tendsto δ
      hδ₀ hδ₁ ↦ ?_⟩
  obtain ⟨C, hC_pos, hfin⟩ := hpart1 P_n X_n ε_n y_n lam γ hS hmap hlam hγ_mom hγ_rate
    heff_tendsto δ hδ₀ hδ₁
  refine ⟨Real.sqrt 2 * C, mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC_pos, ?_⟩
  have hΓ_nn := centeredCovarianceOperator_nonneg P₀ X₀
  filter_upwards [hfin, hlam] with n ⟨hle, hlt⟩ hlamn
  set ω_n := flrRate Γ n (lam n) (γ n) κ v_κ r
  set fhat := flrHuberEstimator (γ n) (lam n) (X_n n) (y_n n)
  have hsqrt_lam : 0 < Real.sqrt (lam n) := Real.sqrt_pos.mpr hlamn
  have himp (ω : _)
      (hω : ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H)) (fhat ω - f₀)‖ ≤ C * ω_n) :
      ‖CFC.sqrt Γ (fhat ω - f₀)‖ ≤ Real.sqrt 2 * C * ω_n ∧
        ‖fhat ω - f₀‖ ≤ Real.sqrt 2 * C * (ω_n / Real.sqrt (lam n)) := by
    have hsum := (norm_cfcSqrt_add_smul_equiv hΓ_nn hlamn.le (fhat ω - f₀)).1.trans
      ((mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg 2)).trans_eq (mul_assoc _ _ _).symm)
    refine ⟨by linarith only [hsum, mul_nonneg hsqrt_lam.le (norm_nonneg (fhat ω - f₀))], ?_⟩
    rw [mul_div_assoc', le_div_iff₀' hsqrt_lam]
    linarith only [hsum, norm_nonneg (CFC.sqrt Γ (fhat ω - f₀))]
  refine ⟨hle.trans (measureReal_mono himp (measure_ne_top (P_n n) _)),
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (P_n n) _)).trans_lt hlt⟩
  by_contra hnot; rcases hω with h1 | h2
  · exact not_le_of_gt h1 (himp ω (le_of_not_gt hnot)).1
  · exact not_le_of_gt h2 (himp ω (le_of_not_gt hnot)).2

/-- Specialization of `thm_mainflr_part1` when `ω_n / γ_n → 0`. -/
theorem thm_mainflr_part1_of_rate_div {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (P_n : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P_n n)]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A r C_B κ v_κ : ℝ} {f₀ : H}
    (X_n : ∀ n, Fin n → Ωs n → H) (ε_n y_n : ∀ n, Fin n → Ωs n → ℝ)
    (lam γ : ℕ → ℝ)
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ)
    (hS : ∀ᶠ n in atTop, IsFLRSample (P_n n) (X_n n) (ε_n n) (y_n n) f₀)
    (hmap : ∀ᶠ n in atTop, ∀ i : Fin n,
      (P_n n).map (fun ω ↦ (X_n n i ω, ε_n n i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hlam : ∀ᶠ n in atTop, 0 < lam n)
    (hγ_mom : ∀ᶠ n in atTop,
      2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ n)
    (heff_tendsto : Tendsto (fun n ↦
      (centeredCovarianceOperator (P₀.map X₀)).effectiveDimension (lam n) / ((n : ℝ) * lam n))
      atTop (𝓝 0))
    (hrate_tendsto : Tendsto (fun n ↦
      flrRate (centeredCovarianceOperator (P₀.map X₀)) n (lam n) (γ n) κ v_κ r / γ n)
      atTop (𝓝 0)) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ C > 0, ∀ᶠ n in atTop,
        let ω_n := flrRate Γ n (lam n) (γ n) κ v_κ r
        1 - δ ≤ (P_n n).real {ω |
            ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H))
              (flrHuberEstimator (γ n) (lam n) (X_n n) (y_n n) ω - f₀)‖ ≤ C * ω_n} ∧
          (P_n n).real {ω |
            C * ω_n < ‖CFC.sqrt (Γ + lam n • (1 : H →L[ℝ] H))
              (flrHuberEstimator (γ n) (lam n) (X_n n) (y_n n) ω - f₀)‖} < δ := by
  obtain ⟨C₀, hC₀, hpart1⟩ := thm_mainflr_part1 hA hB hD
  have hv_pos := flrMomentBound_pos (κ := κ) ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.1
  have hγ_rate : ∀ᶠ n in atTop,
      C₀ * flrRate (centeredCovarianceOperator (P₀.map X₀)) n (lam n) (γ n) κ v_κ r ≤ γ n := by
    filter_upwards [hγ_mom, hrate_tendsto.eventually (gt_mem_nhds (inv_pos.mpr hC₀))]
      with n hγn hdivn
    have hγ_pos : 0 < γ n := lt_of_lt_of_le
      (mul_pos two_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) hv_pos) _)) hγn
    have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hγ_pos).mp hdivn) hC₀
    rw [← mul_assoc, mul_inv_cancel₀ hC₀.ne', one_mul] at h1
    exact h1.le
  exact hpart1 P_n X_n ε_n y_n lam γ hS hmap hlam hγ_mom hγ_rate heff_tendsto

/-- Specialization of `thm_mainflr_part1_pred_l2` when `ω_n / γ_n → 0`. -/
theorem thm_mainflr_part1_pred_l2_of_rate_div {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (P_n : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P_n n)]
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {C_A r C_B κ v_κ : ℝ} {f₀ : H}
    (X_n : ∀ n, Fin n → Ωs n → H) (ε_n y_n : ∀ n, Fin n → Ωs n → ℝ)
    (lam γ : ℕ → ℝ)
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ)
    (hS : ∀ᶠ n in atTop, IsFLRSample (P_n n) (X_n n) (ε_n n) (y_n n) f₀)
    (hmap : ∀ᶠ n in atTop, ∀ i : Fin n,
      (P_n n).map (fun ω ↦ (X_n n i ω, ε_n n i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hlam : ∀ᶠ n in atTop, 0 < lam n)
    (hγ_mom : ∀ᶠ n in atTop,
      2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ n)
    (heff_tendsto : Tendsto (fun n ↦
      (centeredCovarianceOperator (P₀.map X₀)).effectiveDimension (lam n) / ((n : ℝ) * lam n))
      atTop (𝓝 0))
    (hrate_tendsto : Tendsto (fun n ↦
      flrRate (centeredCovarianceOperator (P₀.map X₀)) n (lam n) (γ n) κ v_κ r / γ n)
      atTop (𝓝 0)) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ C > 0, ∀ᶠ n in atTop,
        let ω_n := flrRate Γ n (lam n) (γ n) κ v_κ r
        let fhat := flrHuberEstimator (γ n) (lam n) (X_n n) (y_n n)
        1 - δ ≤ (P_n n).real {ω |
            ‖CFC.sqrt Γ (fhat ω - f₀)‖ ≤ C * ω_n ∧
            ‖fhat ω - f₀‖ ≤ C * (ω_n / Real.sqrt (lam n))} ∧
          (P_n n).real {ω |
            C * ω_n < ‖CFC.sqrt Γ (fhat ω - f₀)‖ ∨
            C * (ω_n / Real.sqrt (lam n)) < ‖fhat ω - f₀‖} < δ := by
  obtain ⟨C₀, hC₀, hpart1⟩ := thm_mainflr_part1_pred_l2 hA hB hD
  have hv_pos := flrMomentBound_pos (κ := κ) ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.1
  have hγ_rate : ∀ᶠ n in atTop,
      C₀ * flrRate (centeredCovarianceOperator (P₀.map X₀)) n (lam n) (γ n) κ v_κ r ≤ γ n := by
    filter_upwards [hγ_mom, hrate_tendsto.eventually (gt_mem_nhds (inv_pos.mpr hC₀))]
      with n hγn hdivn
    have hγ_pos : 0 < γ n := lt_of_lt_of_le
      (mul_pos two_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) hv_pos) _)) hγn
    have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hγ_pos).mp hdivn) hC₀
    rw [← mul_assoc, mul_inv_cancel₀ hC₀.ne', one_mul] at h1
    exact h1.le
  exact hpart1 P_n X_n ε_n y_n lam γ hS hmap hlam hγ_mom hγ_rate heff_tendsto

/-- **Finite-sample bound under Assumption (C) (`thm_mainflr_part1_assumpC_finite`)**:
using `(hC : IsFLRAssumpC Γ β C_C)` (`N(λ) ≤ C_C λ^{-β}`), both the effective-dimension
condition `N(λ) / (n λ) ≤ ε(δ)` and the convergence rate `ω_n` simplify explicitly in terms of
`C_C λ^{-β - 1} / n` and `C_C λ^{-β}`. -/
theorem thm_mainflr_part1_assumpC_finite {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {C_A r C_B β C_C κ v_κ lam γ δ : ℝ} {n : ℕ}
    {X : Fin n → Ω → H} {ε y : Fin n → Ω → ℝ} {f₀ : H}
    (hA : IsFLRAssumpA P₀ X₀ C_A)
    (hB : IsFLRAssumpB (centeredCovarianceOperator (P₀.map X₀)) f₀ r C_B)
    (hC : IsFLRAssumpC (centeredCovarianceOperator (P₀.map X₀)) β C_C)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hS : IsFLRSample P X ε y f₀)
    (hmap : ∀ i, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω₀ ↦ (X₀ ω₀, ε₀ ω₀)))
    (hn : 0 < n) (hlam : 0 < lam) (hδ₀ : 0 < δ)
    (hγ_mom : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    (hγ_rate : flrMainPart1Const C_A C_B r ‖centeredCovarianceOperator (P₀.map X₀)‖ δ *
        (Real.sqrt (flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) * (C_C * lam ^ (-β)) / n) +
          lam ^ (flrCheckR r + 1 / 2) + flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ)) ≤ γ)
    (hepsC : C_C * lam ^ (-β - 1) / n ≤
      flrMainPart1Eps C_A ‖centeredCovarianceOperator (P₀.map X₀)‖
        (centeredCovarianceOperator (P₀.map X₀)).operatorTrace δ) :
    let Γ := centeredCovarianceOperator (P₀.map X₀)
    let C := flrMainPart1Const C_A C_B r ‖Γ‖ δ
    let ω_C :=
      Real.sqrt (flrMomentBound κ v_κ * γ ^ (1 - flrCheckKappa κ) * (C_C * lam ^ (-β)) / n) +
        lam ^ (flrCheckR r + 1 / 2) + flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ)
    1 - δ ≤ P.real {ω |
        ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (flrHuberEstimator γ lam X y ω - f₀)‖ ≤
          C * ω_C} ∧
      P.real {ω |
        C * ω_C < ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (flrHuberEstimator γ lam X y ω - f₀)‖} <
        δ := by
  intro Γ C ω_C
  have hv_pos := flrMomentBound_pos (κ := κ) ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.1
  have hγ_pos : 0 < γ := lt_of_lt_of_le
    (mul_pos two_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) hv_pos) _)) hγ_mom
  have hN_le : Γ.effectiveDimension lam ≤ C_C * lam ^ (-β) := hC.2.2.2 lam hlam
  have hrate_le : flrRate Γ n lam γ κ v_κ r ≤ ω_C := by
    rw [flrRate_def]
    have hvar := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le
      (mul_nonneg hv_pos.le (Real.rpow_nonneg hγ_pos.le (1 - flrCheckKappa κ))))
      (Nat.cast_nonneg n))
    linarith only [hvar]
  have heps : Γ.effectiveDimension lam / ((n : ℝ) * lam) ≤
      flrMainPart1Eps C_A ‖Γ‖ Γ.operatorTrace δ := by
    have hpow : lam ^ (-β) * lam⁻¹ = lam ^ (-β - 1) := by
      rw [← Real.rpow_neg_one lam, ← Real.rpow_add hlam, sub_eq_add_neg]
    calc Γ.effectiveDimension lam / ((n : ℝ) * lam)
        ≤ (C_C * lam ^ (-β)) / ((n : ℝ) * lam) :=
          div_le_div_of_nonneg_right hN_le (mul_nonneg (Nat.cast_nonneg n) hlam.le)
      _ = C_C * lam ^ (-β - 1) / n := by rw [← hpow]; ring
      _ ≤ _ := hepsC
  have hC_pos := flrMainPart1Const_pos hA.1 C_B r ‖Γ‖ δ
  obtain ⟨hle, hlt⟩ := thm_mainflr_part1_finite hA hB hD hS hmap hn hlam hδ₀ hγ_mom
    ((mul_le_mul_of_nonneg_left hrate_le hC_pos.le).trans hγ_rate) heps
  have hCω := mul_le_mul_of_nonneg_left hrate_le hC_pos.le
  exact ⟨hle.trans (measureReal_mono (fun ω hω ↦ hω.trans hCω) (measure_ne_top P _)),
    (measureReal_mono (fun ω hω ↦ hCω.trans_lt hω) (measure_ne_top P _)).trans_lt hlt⟩

end MainPart1

end Papers.arxiv_2409_11053
