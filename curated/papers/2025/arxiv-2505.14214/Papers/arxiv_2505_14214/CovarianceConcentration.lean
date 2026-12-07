module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Nicole Mücke, Dimitri
   Meunier, Arthur Gretton, "Regularized least squares learning with heavy-tailed noise is
   minimax optimal", arXiv:2505.14214 (v1), https://arxiv.org/abs/2505.14214. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14214.Defs
public import Papers.arxiv_2505_14214.EffectiveDimDecay

import Papers.arxiv_2505_14214.MiscInequalities
import PaperLib.Probability.Concentration.HilbertPinelis
import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Empirical Covariance Operator Concentration

This module formalizes the empirical covariance operator concentration inequalities and weighted
regularized norm bounds from Appendix C.4 of `arXiv:2505.14214v1`.

## Main declarations

- `empCovOp_sub_covOp_hs_confidence`, `empCovOp_sub_covOp_opNorm_confidence`,
  `empCovOp_inv_prod_le_two_of_hoeffding`: Hoeffding sample-error concentration of the empirical
  covariance operator in Hilbert–Schmidt and operator norms, plus a direct `≤ 2` inverse-product
  regime.
- `invConcFactor`, `invConcFactor_def`, `one_le_invConcFactor`,
  `norm_regInv_comp_reg_le_two_mul_one_add_sq`, `empCovOp_inv_prod_confidence_sharp`,
  `empCovOp_inv_prod_confidence`, `invConcFactor_le_two_of_effDim`,
  `empCovOp_inv_prod_le_four_of_effDim`:
  deterministic Cordes reduction and Bennett empirical-inverse concentration bound.
- `worstCaseC`, `worstCaseC_def`, `invConcFactor_le_two_of_worstCase`,
  `empCovOp_inv_prod_le_four_of_worstCase`, `invConcFactor_le_two_of_alphaChoice`,
  `empCovOp_inv_prod_le_four_of_alphaChoice`: capacity-free worst-case specializations.
- `invConcFactor_le_two_of_evd`, `empCovOp_inv_prod_le_four_of_evd`,
  `invConcFactor_le_ten_of_evd_quarter`, `empCovOp_inv_prod_le_twenty_of_evd_quarter`:
  eigenvalue-decay specializations at confidence `1 - δ` and `1 - δ / 4`.
- `norm_reg_rpow_comp_regInv_rpow_le`, `norm_covOp_rpow_le_of_inv_prod_le`,
  `weighted_norm_concentration_forall`, `weighted_norm_concentration`:
  deterministic and high-probability bounds comparing `‖C_π^s f‖` against `‖(Ĉ_π + α I)^s f‖` for
  `s ∈ [0, 1]`.

## Source correspondence (`arXiv:2505.14214v1`)

- Sample error of empirical covariance operator (`appendix.tex:1942–1949`):
  `empCovOp_sub_covOp_hs_confidence`, `empCovOp_sub_covOp_opNorm_confidence`,
  `empCovOp_inv_prod_le_two_of_hoeffding`.
- `\label{prop:concentration_inverse_product}`, `\label{eq:simplify-inverse-conc}`,
  `\label{eq:concentration_inverse_product}`, `\label{eq:simplify-inverse-conc2}`
  (`appendix.tex:1954–1986`): `invConcFactor`, `norm_regInv_comp_reg_le_two_mul_one_add_sq`,
  `empCovOp_inv_prod_confidence_sharp`, `empCovOp_inv_prod_confidence`,
  `invConcFactor_le_two_of_effDim`, `empCovOp_inv_prod_le_four_of_effDim`.
- `\label{cor:concentration_inverse_product}` and worst-case remark (`appendix.tex:1991–2042`,
  `\label{eq:alpha-coice}` at `content.tex:668–671`): `worstCaseC`,
  `invConcFactor_le_two_of_worstCase`, `empCovOp_inv_prod_le_four_of_worstCase`,
  `invConcFactor_le_two_of_alphaChoice`, `empCovOp_inv_prod_le_four_of_alphaChoice`.
- `\label{cor:concentration_inverse_product_under_evd}` (`appendix.tex:2048–2068`):
  `invConcFactor_le_two_of_evd`, `empCovOp_inv_prod_le_four_of_evd`,
  `invConcFactor_le_ten_of_evd_quarter`, `empCovOp_inv_prod_le_twenty_of_evd_quarter`.
- `\label{lem:concentration_weighted_norm}` (`appendix.tex:2080–2146`):
  `norm_reg_rpow_comp_regInv_rpow_le`, `norm_covOp_rpow_le_of_inv_prod_le`,
  `weighted_norm_concentration_forall`, `weighted_norm_concentration`.

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_14214

open TopologicalSpace MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology BigOperators

/-! ### 1. Hilbert–Schmidt Covariance Helpers and Hoeffding Concentration -/

section CovarianceHoeffding

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X] {π : Measure X} {κ : ℝ}

private noncomputable def covOpHS [IsFiniteMeasure π] (hK : KernelAssumption H π κ) :
    TauCeti.HilbertSchmidtOp ℝ H H :=
  TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (covOp H π hK)
    (by rw [covOp_def]; exact (isHilbertSchmidt_inclusionOp hK).comp_left _)

private theorem toContinuousLinearMap_covOpHS [IsFiniteMeasure π] (hK : KernelAssumption H π κ) :
    (covOpHS hK).toContinuousLinearMap = covOp H π hK := rfl

private theorem toContinuousLinearMap_rankOne_self (u : H) :
    (TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) u u).toContinuousLinearMap =
      InnerProductSpace.rankOne ℝ u u := by
  ext v
  simp [InnerProductSpace.rankOne_apply]

private theorem preComp_rankOne_eq (R : H →L[ℝ] H) (u v : H) :
    TauCeti.HilbertSchmidtOp.preComp R (TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) u v) =
      TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) ((R†) u) v := by
  apply TauCeti.OperatorGauge.Carrier.ext
  ext w
  simp [ContinuousLinearMap.adjoint_inner_left]

private theorem aestronglyMeasurable_rankOneHS [SeparableSpace H] (hK : KernelAssumption H π κ) :
    AEStronglyMeasurable
      (fun x ↦ TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (featureMap H x) (featureMap H x)) π :=
  (TauCeti.HilbertSchmidtOp.continuous_rankOne.comp
    (continuous_id.prodMk continuous_id)).comp_aestronglyMeasurable
      hK.aestronglyMeasurable_featureMap

private theorem integrable_rankOneHS [SeparableSpace H] [IsFiniteMeasure π]
    (hK : KernelAssumption H π κ) :
    Integrable
      (fun x ↦ TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (featureMap H x) (featureMap H x)) π := by
  refine Integrable.of_bound (aestronglyMeasurable_rankOneHS hK) (κ ^ 2) ?_
  filter_upwards [hK.ae_kernel_diag_le] with x hx
  rwa [TauCeti.HilbertSchmidtOp.norm_rankOne, ← sq, norm_featureMap_sq]

private theorem integral_rankOneHS_eq_covOpHS [SeparableSpace H] [IsFiniteMeasure π]
    (hK : KernelAssumption H π κ) :
    ∫ x, TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (featureMap H x) (featureMap H x) ∂π =
      covOpHS hK := by
  apply TauCeti.OperatorGauge.Carrier.ext
  let gHS := (TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H
  let toCLM := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL gHS
  rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (g := gHS),
    toContinuousLinearMap_covOpHS]
  change toCLM (∫ x, _ ∂π) = covOp H π hK
  rw [← toCLM.integral_comp_comm (integrable_rankOneHS hK)]
  have hpoint :
      (fun x ↦ toCLM (TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (featureMap H x)
        (featureMap H x))) =
        fun x ↦ InnerProductSpace.rankOne ℝ (featureMap H x) (featureMap H x) := by
    funext x
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (g := gHS)]
    exact toContinuousLinearMap_rankOne_self (featureMap H x)
  rw [hpoint, ← covOp_eq_integral_rankOne hK]

private theorem norm_covOpHS_le [SeparableSpace H] [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) : ‖covOpHS hK‖ ≤ κ ^ 2 := by
  rw [← integral_rankOneHS_eq_covOpHS hK]
  calc
    ‖∫ x, TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (featureMap H x) (featureMap H x) ∂π‖
        ≤ ∫ x, ‖TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (featureMap H x) (featureMap H x)‖ ∂π :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _x, κ ^ 2 ∂π := by
          refine integral_mono_ae (integrable_rankOneHS hK).norm (integrable_const _) ?_
          filter_upwards [hK.ae_kernel_diag_le] with x hx
          rwa [TauCeti.HilbertSchmidtOp.norm_rankOne, ← sq, norm_featureMap_sq]
    _ = κ ^ 2 := by simp

private theorem toContinuousLinearMap_empCovOp_sub [IsFiniteMeasure π]
    (hK : KernelAssumption H π κ) {n : ℕ} (hn : 0 < n) (xs : Fin n → X) :
    ((n : ℝ)⁻¹ • ∑ i : Fin n,
        (TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (featureMap H (xs i)) (featureMap H (xs i)) -
          covOpHS hK)).toContinuousLinearMap =
      empCovOp H xs - covOp H π hK := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum :
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        (TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (featureMap H (xs i)) (featureMap H (xs i)) -
          covOpHS hK) =
        (n : ℝ)⁻¹ • (∑ i : Fin n,
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (featureMap H (xs i)) (featureMap H (xs i))) -
          covOpHS hK := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ n (covOpHS hK), smul_sub, inv_smul_smul₀ hn_ne]
  rw [hsum]
  let gHS := (TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H
  let toCLM := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL gHS
  rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (g := gHS)]
  change toCLM _ = _
  rw [map_sub, map_smul, map_sum, empCovOp_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (g := gHS)]
    exact toContinuousLinearMap_rankOne_self (featureMap H (xs i))
  · rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (g := gHS),
      toContinuousLinearMap_covOpHS]

private theorem norm_le_hilbertSchmidtNorm_of_isHilbertSchmidt {T : H →L[ℝ] H}
    (hT : T.IsHilbertSchmidt) : ‖T‖ ≤ T.hilbertSchmidtNorm := by
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  exact ContinuousLinearMap.norm_le_hilbertSchmidtNorm T b (hT.hilbertSchmidtEnergy_ne_top b)

private theorem isHilbertSchmidt_empCovOp_sub_covOp [IsFiniteMeasure π]
    (hK : KernelAssumption H π κ) {n : ℕ} (xs : Fin n → X) :
    (empCovOp H xs - covOp H π hK).IsHilbertSchmidt := by
  have hemp : (empCovOp H xs).IsHilbertSchmidt := by
    rw [empCovOp_def]
    refine (ContinuousLinearMap.IsHilbertSchmidt.finset_sum fun i _ ↦ ?_).smul _
    rw [← toContinuousLinearMap_rankOne_self]
    exact ContinuousLinearMap.isHilbertSchmidt_rankOne _ _
  have hcov : (covOp H π hK).IsHilbertSchmidt := by
    rw [covOp_def]; exact (isHilbertSchmidt_inclusionOp hK).comp_left _
  exact hemp.sub hcov

/-- Sample-error concentration of the empirical covariance operator in Hilbert–Schmidt norm:
under `KernelAssumption H π κ`, for `n > 0` and `δ ∈ (0, 1)`,
`‖Ĉ_π - C_π‖_{HS} ≤ 2 κ ^ 2 * √(2 * log (2 / δ) / n)` with probability at least `1 - δ`. -/
theorem empCovOp_sub_covOp_hs_confidence [SeparableSpace H] [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (sampleMeasure π n).real
      {xs | (empCovOp H xs - covOp H π hK).hilbertSchmidtNorm ≤
        2 * κ ^ 2 * √(2 * Real.log (2 / δ) / (n : ℝ))} := by
  let E := TauCeti.HilbertSchmidtOp ℝ H H
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  let P := sampleMeasure π n
  let g : X → E := fun x ↦
    TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (featureMap H x) (featureMap H x) - covOpHS hK
  let ξ : Fin n → (Fin n → X) → E := fun i xs ↦ g (xs i)
  have hg_aem : AEMeasurable g π :=
    (aestronglyMeasurable_rankOneHS hK).sub aestronglyMeasurable_const |>.aemeasurable
  have heval (i : Fin n) : MeasurePreserving (Function.eval i) P π := by
    dsimp [P]
    rw [sampleMeasure_def]
    exact measurePreserving_eval (fun _ : Fin n ↦ π) i
  have hξ_meas (i : Fin n) : AEMeasurable (ξ i) P :=
    hg_aem.comp_quasiMeasurePreserving (heval i).quasiMeasurePreserving
  have hnorm_eq (xs : Fin n → X) :
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i xs‖ =
        (empCovOp H xs - covOp H π hK).hilbertSchmidtNorm := by
    rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
      toContinuousLinearMap_empCovOp_sub hK hn xs]
  have hbound_g : ∀ᵐ x ∂π, ‖g x‖ ≤ 2 * κ ^ 2 := by
    filter_upwards [hK.ae_kernel_diag_le] with x hx
    have h1 : ‖TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (featureMap H x) (featureMap H x)‖ ≤
        κ ^ 2 := by
      rwa [TauCeti.HilbertSchmidtOp.norm_rankOne, ← sq, norm_featureMap_sq]
    have h2 : ‖covOpHS hK‖ ≤ κ ^ 2 := norm_covOpHS_le hK
    dsimp [g]
    linarith [norm_sub_le
      (TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (featureMap H x) (featureMap H x))
      (covOpHS hK)]
  have hξ_bound (i : Fin n) : ∀ᵐ xs ∂P, ‖ξ i xs‖ ≤ 2 * κ ^ 2 :=
    (heval i).quasiMeasurePreserving.ae hbound_g
  rcases hK.kappa_nonneg.eq_or_lt with rfl | hκ_pos
  · have hzero : ∀ᵐ xs ∂P,
        (empCovOp H xs - covOp H π hK).hilbertSchmidtNorm ≤
          2 * (0 : ℝ) ^ 2 * √(2 * Real.log (2 / δ) / (n : ℝ)) := by
      have hall : ∀ᵐ xs ∂P, ∀ i : Fin n, ‖ξ i xs‖ ≤ 0 := by
        rw [ae_all_iff]
        intro i
        filter_upwards [hξ_bound i] with xs hxs
        simpa using hxs
      filter_upwards [hall] with xs hxs
      have hsum0 : (n : ℝ)⁻¹ • ∑ i : Fin n, ξ i xs = 0 := by
        simp [Finset.sum_eq_zero fun i _ ↦ norm_le_zero_iff.mp (hxs i)]
      rw [← hnorm_eq xs, hsum0, norm_zero]
      norm_num
    have h0 : P {xs | (empCovOp H xs - covOp H π hK).hilbertSchmidtNorm ≤
        2 * (0 : ℝ) ^ 2 * √(2 * Real.log (2 / δ) / (n : ℝ))}ᶜ = 0 :=
      ae_iff.mp hzero
    have hP1 : P {xs | (empCovOp H xs - covOp H π hK).hilbertSchmidtNorm ≤
        2 * (0 : ℝ) ^ 2 * √(2 * Real.log (2 / δ) / (n : ℝ))} = 1 :=
      (prob_compl_eq_zero_iff₀ (NullMeasurableSet.of_null h0).of_compl).mp h0
    have h1 : P.real {xs | (empCovOp H xs - covOp H π hK).hilbertSchmidtNorm ≤
        2 * (0 : ℝ) ^ 2 * √(2 * Real.log (2 / δ) / (n : ℝ))} = 1 := by
      rw [Measure.real, hP1, ENNReal.toReal_one]
    linarith [hδ.1]
  · have hξ_indep : iIndepFun ξ P := by
      dsimp [P]
      rw [sampleMeasure_def]
      exact iIndepFun_pi (μ := fun _ : Fin n ↦ π) (X := fun _ ↦ g) (fun _ ↦ hg_aem)
    have hξ_mean (i : Fin n) : ∫ xs, ξ i xs ∂P = 0 := by
      have hmap : ∫ xs, g (xs i) ∂P = ∫ x, g x ∂π := by
        rw [← (heval i).map_eq]
        exact (integral_map (heval i).measurable.aemeasurable
          (by rw [(heval i).map_eq]; exact hg_aem.aestronglyMeasurable)).symm
      change ∫ xs, g (xs i) ∂P = 0
      rw [hmap]
      dsimp [g]
      rw [integral_sub (integrable_rankOneHS hK) (integrable_const _),
        integral_rankOneHS_eq_covOpHS hK, integral_const, probReal_univ, one_smul, sub_self]
    let L : ℝ := 2 * κ ^ 2
    have hL_pos : 0 < L := by positivity
    let t : ℝ := L * √(2 * Real.log (2 / δ) / (n : ℝ))
    have hlog_pos : 0 < Real.log (2 / δ) :=
      Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
    have ht_nn : 0 ≤ t := by positivity
    have hhoeff := hξ_indep.measureReal_norm_average_ge_le_hoeffding hn hξ_meas
      hξ_mean hξ_bound hL_pos ht_nn
    have hexp_eq : 2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * L ^ 2)) = δ := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have ht_sq : t ^ 2 = L ^ 2 * (2 * Real.log (2 / δ) / (n : ℝ)) := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have harg : -(n : ℝ) * t ^ 2 / (2 * L ^ 2) = -Real.log (2 / δ) := by
        rw [ht_sq]; field_simp [hn_pos.ne', hL_pos.ne']
      rw [harg, Real.exp_neg, Real.exp_log (div_pos two_pos hδ.1), inv_div]
      ring
    have htail : P.real {xs | t < ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i xs‖} ≤ δ :=
      (measureReal_mono (show {xs | t < ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i xs‖} ⊆
          {xs | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i xs‖} from fun _ h ↦ by
        change t ≤ _; change t < _ at h; exact le_of_lt h)).trans
        (hhoeff.trans_eq hexp_eq)
    have hf_aem : AEMeasurable (fun xs ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i xs‖) P := by
      have hsum_aem : AEMeasurable (fun xs ↦ ∑ i : Fin n, ξ i xs) P :=
        (Finset.univ.aemeasurable_sum fun i _ ↦ hξ_meas i).congr
          (Eventually.of_forall fun xs ↦ Finset.sum_apply xs Finset.univ ξ)
      exact (by fun_prop : Continuous fun v : E ↦ ‖(n : ℝ)⁻¹ • v‖).measurable.comp_aemeasurable
        hsum_aem
    have hnull : NullMeasurableSet {xs | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i xs‖ ≤ t} P :=
      hf_aem.nullMeasurable measurableSet_Iic
    have hcompl : ({xs | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i xs‖ ≤ t} : Set (Fin n → X))ᶜ =
        {xs | t < ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i xs‖} := by
      ext xs; simp
    have hprob := probReal_compl_eq_one_sub₀ (μ := P) hnull
    rw [hcompl] at hprob
    have hres : 1 - δ ≤ P.real {xs | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i xs‖ ≤ t} := by linarith
    simpa only [hnorm_eq, t, L] using hres

/-- Sample-error concentration of the empirical covariance operator in operator norm:
under `KernelAssumption H π κ`, for `n > 0` and `δ ∈ (0, 1)`,
`‖Ĉ_π - C_π‖ ≤ 2 κ ^ 2 * √(2 * log (2 / δ) / n)` with probability at least `1 - δ`. -/
theorem empCovOp_sub_covOp_opNorm_confidence [SeparableSpace H] [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (sampleMeasure π n).real
      {xs | ‖empCovOp H xs - covOp H π hK‖ ≤
        2 * κ ^ 2 * √(2 * Real.log (2 / δ) / (n : ℝ))} := by
  refine (empCovOp_sub_covOp_hs_confidence hK hn hδ).trans (measureReal_mono fun xs hxs ↦ ?_)
  change (empCovOp H xs - covOp H π hK).hilbertSchmidtNorm ≤
    2 * κ ^ 2 * √(2 * Real.log (2 / δ) / (n : ℝ)) at hxs
  exact (norm_le_hilbertSchmidtNorm_of_isHilbertSchmidt
    (isHilbertSchmidt_empCovOp_sub_covOp hK xs)).trans hxs

private theorem norm_regInv_comp_reg_eq_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C Chat : E →L[ℝ] E} (hC : 0 ≤ C) {α : ℝ}
    (hα : 0 < α) :
    ‖((Chat + α • ContinuousLinearMap.id ℝ E) ^ (-1 : ℝ)) ∘L
        (C + α • ContinuousLinearMap.id ℝ E)‖ =
      ‖(C + α • ContinuousLinearMap.id ℝ E) ∘L
        ((Chat + α • ContinuousLinearMap.id ℝ E) ^ (-1 : ℝ))‖ := by
  let A := C + α • ContinuousLinearMap.id ℝ E
  let B := Chat + α • ContinuousLinearMap.id ℝ E
  have hA_adj : A† = A := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (isStrictlyPositive_add_smul_id hC hα).nonneg).isSelfAdjoint
  have hBinv_adj : (B ^ (-1 : ℝ))† = B ^ (-1 : ℝ) := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg).isSelfAdjoint
  rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint ((B ^ (-1 : ℝ)) ∘L A),
    ContinuousLinearMap.adjoint_comp, hA_adj, hBinv_adj]

/-- Direct Hoeffding inverse-product bound: if `0 < α` and
`4 * √2 * κ ^ 2 * √(log (2 / δ) / n) ≤ α`, then
`‖(Ĉ_π + α I)^{-1} (C_π + α I)‖ ≤ 2` with probability at least `1 - δ`. -/
theorem empCovOp_inv_prod_le_two_of_hoeffding [SeparableSpace H] [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) {n : ℕ} (hn : 0 < n) {δ α : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hcond : 4 * √2 * κ ^ 2 * √(Real.log (2 / δ) / (n : ℝ)) ≤ α) :
    1 - δ ≤ (sampleMeasure π n).real
      {xs | ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
          (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ 2} := by
  refine (empCovOp_sub_covOp_opNorm_confidence hK hn hδ).trans (measureReal_mono fun xs hxs ↦ ?_)
  change ‖empCovOp H xs - covOp H π hK‖ ≤ 2 * κ ^ 2 * √(2 * Real.log (2 / δ) / (n : ℝ)) at hxs
  have hdiff : ‖covOp H π hK - empCovOp H xs‖ ≤ α / 2 := by
    rw [norm_sub_rev]
    have hsqrt : √(2 * Real.log (2 / δ) / (n : ℝ)) =
        √2 * √(Real.log (2 / δ) / (n : ℝ)) := by
      rw [mul_div_assoc, Real.sqrt_mul zero_le_two]
    have hle : 2 * κ ^ 2 * √(2 * Real.log (2 / δ) / (n : ℝ)) ≤ α / 2 := by
      rw [hsqrt]; linarith
    exact hxs.trans hle
  let C := covOp H π hK
  let Chat := empCovOp H xs
  let A := C + α • ContinuousLinearMap.id ℝ H
  let B := Chat + α • ContinuousLinearMap.id ℝ H
  have hAB : A ∘L (B ^ (-1 : ℝ)) =
      ContinuousLinearMap.id ℝ H + (C - Chat) ∘L (B ^ (-1 : ℝ)) := by
    have hsplit : A = B + (C - Chat) := by dsimp [A, B]; abel
    rw [hsplit, ContinuousLinearMap.add_comp,
      comp_rpow_neg_one_add_smul_id (empCovOp_nonneg H xs) hα]
  have hBinv : ‖B ^ (-1 : ℝ)‖ ≤ α⁻¹ := by
    simpa [Real.rpow_neg_one] using
      norm_rpow_neg_add_smul_id_le (empCovOp_nonneg H xs) hα zero_le_one
  change ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
      (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ 2
  rw [norm_regInv_comp_reg_eq_comm (covOp_nonneg hK) hα, hAB]
  calc
    ‖ContinuousLinearMap.id ℝ H + (C - Chat) ∘L (B ^ (-1 : ℝ))‖
        ≤ ‖ContinuousLinearMap.id ℝ H‖ + ‖(C - Chat) ∘L (B ^ (-1 : ℝ))‖ := norm_add_le _ _
    _ ≤ 1 + ‖C - Chat‖ * ‖B ^ (-1 : ℝ)‖ :=
        add_le_add ContinuousLinearMap.norm_id_le (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ 1 + (α / 2) * α⁻¹ :=
        add_le_add le_rfl (mul_le_mul hdiff hBinv (norm_nonneg _) (by positivity))
    _ = 3 / 2 := by field_simp [hα.ne']; ring
    _ ≤ 2 := by norm_num

end CovarianceHoeffding

/-! ### 2. Empirical Inverse Concentration (Bennett Inequality and Cordes Reduction) -/

section InverseProductConcentration

/-- High-probability inverse-product concentration factor `B(n, δ, α)` appearing in the empirical
regularized covariance bound. -/
noncomputable def invConcFactor (κ Nα : ℝ) (n : ℕ) (δ α : ℝ) : ℝ :=
  1 + Real.log (2 / δ) ^ 2 *
    (2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α))) ^ 2

/-- Definitional formula for `invConcFactor`. -/
theorem invConcFactor_def (κ Nα : ℝ) (n : ℕ) (δ α : ℝ) :
    invConcFactor κ Nα n δ α =
      1 + Real.log (2 / δ) ^ 2 *
        (2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α))) ^ 2 := by rfl

/-- `invConcFactor` is always at least `1`. -/
theorem one_le_invConcFactor (κ Nα : ℝ) (n : ℕ) (δ α : ℝ) :
    1 ≤ invConcFactor κ Nα n δ α := by
  rw [invConcFactor_def]
  linarith [mul_nonneg (sq_nonneg (Real.log (2 / δ)))
    (sq_nonneg (2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α))))]

private theorem rpow_neg_one_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Q : E →L[ℝ] E} (hQ : IsStrictlyPositive Q) (s : ℝ) :
    (Q ^ (-1 : ℝ)) ^ s = Q ^ (-s) := by
  rw [CFC.rpow_rpow Q (-1) s hQ, neg_one_mul]

/-- Deterministic operator reduction for the regularized inverse product: for any nonnegative
bounded operators `C, Chat` on a real Hilbert space and `α > 0`,
`‖(Chat + α I)^{-1} (C + α I)‖ ≤ 2 * (1 + θ ^ 2)` where
`θ = α ^ (-1 / 2) * ‖(C - Chat) (C + α I) ^ (-1 / 2)‖`. -/
theorem norm_regInv_comp_reg_le_two_mul_one_add_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C Chat : H →L[ℝ] H} (hC : 0 ≤ C)
    (hChat : 0 ≤ Chat) {α : ℝ} (hα : 0 < α) :
    ‖((Chat + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
        (C + α • ContinuousLinearMap.id ℝ H)‖ ≤
      2 * (1 + (α ^ (-(1 / 2 : ℝ)) *
        ‖(C - Chat) ∘L ((C + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ)))‖) ^ 2) := by
  let A := C + α • ContinuousLinearMap.id ℝ H
  let B := Chat + α • ContinuousLinearMap.id ℝ H
  have hA_sp : IsStrictlyPositive A := isStrictlyPositive_add_smul_id hC hα
  have hB_sp : IsStrictlyPositive B := isStrictlyPositive_add_smul_id hChat hα
  let M : ℝ := ‖A ∘L (B ^ (-1 : ℝ))‖
  let θ : ℝ := α ^ (-(1 / 2 : ℝ)) * ‖(C - Chat) ∘L (A ^ (-(1 / 2 : ℝ)))‖
  have hM_eq : ‖(B ^ (-1 : ℝ)) ∘L A‖ = M := norm_regInv_comp_reg_eq_comm hC hα
  have hB_split : B ^ (-1 : ℝ) = (B ^ (-(1 / 2 : ℝ))) ∘L (B ^ (-(1 / 2 : ℝ))) := by
    have hneg : (-1 : ℝ) = -(1 / 2 : ℝ) + -(1 / 2 : ℝ) := by norm_num
    rw [hneg]; exact CFC.rpow_add hB_sp.isUnit
  have hA_cancel : (A ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ)) = ContinuousLinearMap.id ℝ H :=
    CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) hA_sp
  have hAB : A ∘L (B ^ (-1 : ℝ)) =
      ContinuousLinearMap.id ℝ H +
        ((C - Chat) ∘L (A ^ (-(1 / 2 : ℝ)))) ∘L
          ((A ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ)))) ∘L
          (B ^ (-(1 / 2 : ℝ))) := by
    have h1 : A ∘L (B ^ (-1 : ℝ)) = ContinuousLinearMap.id ℝ H + (C - Chat) ∘L (B ^ (-1 : ℝ)) := by
      have hsplit : A = B + (C - Chat) := by dsimp [A, B]; abel
      rw [hsplit, ContinuousLinearMap.add_comp, comp_rpow_neg_one_add_smul_id hChat hα]
    rw [h1]
    congr 1
    calc
      (C - Chat) ∘L (B ^ (-1 : ℝ))
          = ((C - Chat) ∘L ContinuousLinearMap.id ℝ H) ∘L
              ((B ^ (-(1 / 2 : ℝ))) ∘L (B ^ (-(1 / 2 : ℝ)))) := by
            rw [ContinuousLinearMap.comp_id, ← hB_split]
      _ = ((C - Chat) ∘L ((A ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ)))) ∘L
            ((B ^ (-(1 / 2 : ℝ))) ∘L (B ^ (-(1 / 2 : ℝ)))) := by rw [hA_cancel]
      _ = ((C - Chat) ∘L (A ^ (-(1 / 2 : ℝ)))) ∘L
            ((A ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ)))) ∘L
            (B ^ (-(1 / 2 : ℝ))) := by
            simp only [ContinuousLinearMap.comp_assoc]
  have hcordes : ‖(A ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ)))‖ ≤ √M := by
    rw [← rpow_neg_one_rpow hB_sp (1 / 2 : ℝ), Real.sqrt_eq_rpow]
    exact cordes_inequality_real hA_sp.nonneg CFC.rpow_nonneg (by norm_num)
  have hBhalf : ‖B ^ (-(1 / 2 : ℝ))‖ ≤ α ^ (-(1 / 2 : ℝ)) :=
    norm_rpow_neg_add_smul_id_le hChat hα (by positivity)
  have hM_le : M ≤ 1 + θ * √M := by
    have hnorm_prod :
        ‖((C - Chat) ∘L (A ^ (-(1 / 2 : ℝ)))) ∘L
            ((A ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ)))) ∘L
            (B ^ (-(1 / 2 : ℝ)))‖ ≤ θ * √M := by
      calc
        ‖((C - Chat) ∘L (A ^ (-(1 / 2 : ℝ)))) ∘L
            ((A ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ)))) ∘L
            (B ^ (-(1 / 2 : ℝ)))‖
            ≤ ‖(C - Chat) ∘L (A ^ (-(1 / 2 : ℝ)))‖ *
              ‖((A ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ)))) ∘L (B ^ (-(1 / 2 : ℝ)))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖(C - Chat) ∘L (A ^ (-(1 / 2 : ℝ)))‖ *
              (‖(A ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ)))‖ * ‖B ^ (-(1 / 2 : ℝ))‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ ‖(C - Chat) ∘L (A ^ (-(1 / 2 : ℝ)))‖ * (√M * α ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hcordes hBhalf (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
        _ = θ * √M := by dsimp [θ]; ring
    calc
      M = ‖ContinuousLinearMap.id ℝ H +
            ((C - Chat) ∘L (A ^ (-(1 / 2 : ℝ)))) ∘L
              ((A ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ)))) ∘L
              (B ^ (-(1 / 2 : ℝ)))‖ := by dsimp [M]; rw [hAB]
      _ ≤ ‖ContinuousLinearMap.id ℝ H‖ +
            ‖((C - Chat) ∘L (A ^ (-(1 / 2 : ℝ)))) ∘L
              ((A ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ)))) ∘L
              (B ^ (-(1 / 2 : ℝ)))‖ := norm_add_le _ _
      _ ≤ 1 + θ * √M := add_le_add ContinuousLinearMap.norm_id_le hnorm_prod
  have hamgm : 2 * θ * √M ≤ θ ^ 2 + M := by
    have hsq : 0 ≤ (θ - √M) ^ 2 := sq_nonneg _
    have hM_sq : (√M) ^ 2 = M := Real.sq_sqrt (norm_nonneg _)
    nlinarith
  rw [hM_eq]
  nlinarith [sq_nonneg θ]

/-- Sharp empirical regularized inverse concentration bound: under `KernelAssumption H π κ`,
for `n > 0`, `δ ∈ (0, 1)`, and `α > 0`,
`‖(Ĉ_π + α I)^{-1} (C_π + α I)‖ ≤`
`2 * (1 + (2 κ^2 log(2/δ) / (n α) + √(2 κ^2 Nα log(2/δ) / (n α)))^2)`
with probability at least `1 - δ`. -/
theorem empCovOp_inv_prod_confidence_sharp {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} {κ : ℝ} [SeparableSpace H] [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) {n : ℕ} (hn : 0 < n) {δ α : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) :
    1 - δ ≤ (sampleMeasure π n).real
      {xs | ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
          (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤
        2 * (1 + (2 * κ ^ 2 * Real.log (2 / δ) / ((n : ℝ) * α) +
          √(2 * κ ^ 2 * effectiveDim H π hK α * Real.log (2 / δ) / ((n : ℝ) * α))) ^ 2)} := by
  let E := TauCeti.HilbertSchmidtOp ℝ H H
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  let P := sampleMeasure π n
  let A := covOp H π hK + α • ContinuousLinearMap.id ℝ H
  let S := A ^ (-(1 / 2 : ℝ))
  have hS_adj : S† = S := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg).isSelfAdjoint
  have hS_norm : ‖S‖ ≤ α ^ (-(1 / 2 : ℝ)) :=
    norm_rpow_neg_add_smul_id_le (covOp_nonneg hK) hα (by positivity)
  have hα_half_eq : α ^ (-(1 / 2 : ℝ)) = (√α)⁻¹ := by
    rw [Real.rpow_neg hα.le, ← Real.sqrt_eq_rpow]
  let g : X → E := fun x ↦
    TauCeti.HilbertSchmidtOp.preComp S
      (TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℝ) (featureMap H x) (featureMap H x))
  let ξ : Fin n → (Fin n → X) → E := fun i xs ↦ g (xs i)
  let m : E := TauCeti.HilbertSchmidtOp.preComp S (covOpHS hK)
  have hg_aem : AEMeasurable g π :=
    ((TauCeti.HilbertSchmidtOp.preComp S).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_rankOneHS hK)).aemeasurable
  have heval (i : Fin n) : MeasurePreserving (Function.eval i) P π := by
    dsimp [P]
    rw [sampleMeasure_def]
    exact measurePreserving_eval (fun _ : Fin n ↦ π) i
  have hξ_indep : iIndepFun ξ P := by
    dsimp [P]
    rw [sampleMeasure_def]
    exact iIndepFun_pi (μ := fun _ : Fin n ↦ π) (X := fun _ ↦ g) (fun _ ↦ hg_aem)
  have hξ_meas (i : Fin n) : AEMeasurable (ξ i) P :=
    hg_aem.comp_quasiMeasurePreserving (heval i).quasiMeasurePreserving
  have hξ_mean (i : Fin n) : ∫ xs, ξ i xs ∂P = m := by
    have hmap : ∫ xs, g (xs i) ∂P = ∫ x, g x ∂π := by
      rw [← (heval i).map_eq]
      exact (integral_map (heval i).measurable.aemeasurable
        (by rw [(heval i).map_eq]; exact hg_aem.aestronglyMeasurable)).symm
    change ∫ xs, g (xs i) ∂P = m
    rw [hmap]
    dsimp [g, m]
    rw [(TauCeti.HilbertSchmidtOp.preComp S).integral_comp_comm (integrable_rankOneHS hK),
      integral_rankOneHS_eq_covOpHS hK]
  have hg_norm (x : X) : ‖g x‖ = ‖S (featureMap H x)‖ * ‖featureMap H x‖ := by
    dsimp [g]
    rw [preComp_rankOne_eq, hS_adj, TauCeti.HilbertSchmidtOp.norm_rankOne]
  let L : ℝ := κ ^ 2 / √α
  have hL_nn : 0 ≤ L := by positivity
  have hg_bound : ∀ᵐ x ∂π, ‖g x‖ ≤ L := by
    filter_upwards [hK.ae_norm_featureMap_le] with x hx
    rw [hg_norm x]
    calc
      ‖S (featureMap H x)‖ * ‖featureMap H x‖
          ≤ (‖S‖ * ‖featureMap H x‖) * ‖featureMap H x‖ :=
          mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
      _ ≤ (α ^ (-(1 / 2 : ℝ)) * κ) * κ :=
          mul_le_mul (mul_le_mul hS_norm hx (norm_nonneg _) (Real.rpow_nonneg hα.le _))
            hx (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hα.le _) hK.kappa_nonneg)
      _ = L := by rw [hα_half_eq]; dsimp [L]; ring
  have hξ_bound (i : Fin n) : ∀ᵐ xs ∂P, ‖ξ i xs‖ ≤ L :=
    (heval i).quasiMeasurePreserving.ae hg_bound
  let Nα : ℝ := effectiveDim H π hK α
  have hNα_nn : 0 ≤ Nα := effectiveDim_nonneg hK hα
  let σ : ℝ := κ * √Nα
  have hσ_nn : 0 ≤ σ := mul_nonneg hK.kappa_nonneg (Real.sqrt_nonneg _)
  have hσ_sq : σ ^ 2 = κ ^ 2 * Nα := by
    dsimp [σ]; rw [mul_pow, Real.sq_sqrt hNα_nn]
  have hξ_sq (i : Fin n) : ∫ xs, ‖ξ i xs‖ ^ 2 ∂P ≤ σ ^ 2 := by
    have hmap : ∫ xs, ‖g (xs i)‖ ^ 2 ∂P = ∫ x, ‖g x‖ ^ 2 ∂π := by
      rw [← (heval i).map_eq]
      exact (integral_map (heval i).measurable.aemeasurable
        (by rw [(heval i).map_eq]; exact hg_aem.aestronglyMeasurable.norm.pow 2)).symm
    change ∫ xs, ‖g (xs i)‖ ^ 2 ∂P ≤ σ ^ 2
    rw [hmap, hσ_sq]
    have hg_sq_int : Integrable (fun x ↦ ‖g x‖ ^ 2) π :=
      Integrable.of_bound (hg_aem.aestronglyMeasurable.norm.pow 2) (L ^ 2) (by
        filter_upwards [hg_bound] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
    have hSφ_sq_int : Integrable (fun x ↦ ‖S (featureMap H x)‖ ^ 2) π := by
      refine Integrable.of_bound
        ((S.continuous.comp_aestronglyMeasurable
          hK.aestronglyMeasurable_featureMap).norm.pow 2)
        ((‖S‖ * κ) ^ 2) ?_
      filter_upwards [hK.ae_norm_featureMap_le] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg S))) 2
    calc
      ∫ x, ‖g x‖ ^ 2 ∂π ≤ ∫ x, κ ^ 2 * ‖S (featureMap H x)‖ ^ 2 ∂π := by
        refine integral_mono_ae hg_sq_int (hSφ_sq_int.const_mul _) ?_
        filter_upwards [hK.ae_kernel_diag_le] with x hx
        rw [hg_norm x, mul_pow, mul_comm, norm_featureMap_sq]
        exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = κ ^ 2 * ∫ x, ‖S (featureMap H x)‖ ^ 2 ∂π := integral_const_mul _ _
      _ = κ ^ 2 * Nα := by rw [← effectiveDim_eq_integral hK hα]
  have hbenn := hξ_indep.one_sub_le_measureReal_norm_average_sub_mean_le_bennett hn hξ_meas
    hξ_mean hξ_bound hξ_sq hL_nn hσ_nn hδ.1 hδ.2
  refine hbenn.trans (measureReal_mono fun xs hxs ↦ ?_)
  change ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i xs) - m‖ ≤
    2 * L * Real.log (2 / δ) / (n : ℝ) + √(2 * σ ^ 2 * Real.log (2 / δ) / (n : ℝ)) at hxs
  have hclm_eq :
      ((n : ℝ)⁻¹ • (∑ i : Fin n, ξ i xs) - m).toContinuousLinearMap =
        (empCovOp H xs - covOp H π hK) ∘L S := by
    let gHS := (TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H
    let toCLM := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL gHS
    rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (g := gHS)]
    change toCLM ((n : ℝ)⁻¹ • (∑ i : Fin n, ξ i xs) - m) = _
    rw [map_sub, map_smul, map_sum, empCovOp_def, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.smul_comp]
    congr 1
    · congr 1
      have hsum_comp :
          (∑ i : Fin n,
            InnerProductSpace.rankOne ℝ (featureMap H (xs i)) (featureMap H (xs i))) ∘L S =
            ∑ i : Fin n,
              (InnerProductSpace.rankOne ℝ (featureMap H (xs i)) (featureMap H (xs i))) ∘L S := by
        ext v; simp
      rw [hsum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (g := gHS),
        TauCeti.HilbertSchmidtOp.toContinuousLinearMap_preComp,
        toContinuousLinearMap_rankOne_self]
    · dsimp [m]
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (g := gHS),
        TauCeti.HilbertSchmidtOp.toContinuousLinearMap_preComp, toContinuousLinearMap_covOpHS]
  have hop_le : ‖(covOp H π hK - empCovOp H xs) ∘L S‖ ≤
      ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i xs) - m‖ := by
    rw [← neg_sub (empCovOp H xs) (covOp H π hK), ContinuousLinearMap.neg_comp, norm_neg,
      ← hclm_eq, TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]
    exact norm_le_hilbertSchmidtNorm_of_isHilbertSchmidt
      (((n : ℝ)⁻¹ • (∑ i : Fin n, ξ i xs) - m).isHilbertSchmidt_toContinuousLinearMap)
  have hθ_le :
      α ^ (-(1 / 2 : ℝ)) * ‖(covOp H π hK - empCovOp H xs) ∘L S‖ ≤
        2 * κ ^ 2 * Real.log (2 / δ) / ((n : ℝ) * α) +
          √(2 * κ ^ 2 * Nα * Real.log (2 / δ) / ((n : ℝ) * α)) := by
    have h1 :=
      mul_le_mul_of_nonneg_left (hop_le.trans hxs) (Real.rpow_nonneg hα.le (-(1 / 2 : ℝ)))
    rw [hα_half_eq, mul_add] at h1
    have hsq_ne : √α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hterm1 : (√α)⁻¹ * (2 * L * Real.log (2 / δ) / (n : ℝ)) =
        2 * κ ^ 2 * Real.log (2 / δ) / ((n : ℝ) * α) := by
      dsimp [L]
      field_simp [hsq_ne, hn_ne, hα.ne']
      rw [Real.sq_sqrt hα.le]
      ring
    have hterm2 : (√α)⁻¹ * √(2 * σ ^ 2 * Real.log (2 / δ) / (n : ℝ)) =
        √(2 * κ ^ 2 * Nα * Real.log (2 / δ) / ((n : ℝ) * α)) := by
      conv_lhs => rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr hα.le)]
      congr 1
      rw [hσ_sq]
      field_simp [hα.ne', hn_ne]
    rw [hα_half_eq]
    linarith [h1, hterm1, hterm2]
  have hθ_nn :
      0 ≤ α ^ (-(1 / 2 : ℝ)) * ‖(covOp H π hK - empCovOp H xs) ∘L S‖ := by positivity
  have hsq_le :
      (α ^ (-(1 / 2 : ℝ)) * ‖(covOp H π hK - empCovOp H xs) ∘L S‖) ^ 2 ≤
        (2 * κ ^ 2 * Real.log (2 / δ) / ((n : ℝ) * α) +
          √(2 * κ ^ 2 * Nα * Real.log (2 / δ) / ((n : ℝ) * α))) ^ 2 :=
    pow_le_pow_left₀ hθ_nn hθ_le 2
  change ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
      (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤
    2 * (1 + (2 * κ ^ 2 * Real.log (2 / δ) / ((n : ℝ) * α) +
      √(2 * κ ^ 2 * effectiveDim H π hK α * Real.log (2 / δ) / ((n : ℝ) * α))) ^ 2)
  refine (norm_regInv_comp_reg_le_two_mul_one_add_sq (covOp_nonneg hK)
    (empCovOp_nonneg H xs) hα).trans ?_
  linarith

/-- Empirical regularized inverse concentration bound: under `KernelAssumption H π κ`, for `n > 0`,
`δ ∈ (0, 1)`, and `α > 0`,
`‖(Ĉ_π + α I)^{-1} (C_π + α I)‖ ≤ 2 * invConcFactor κ (effectiveDim H π hK α) n δ α`
with probability at least `1 - δ`. -/
theorem empCovOp_inv_prod_confidence {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} {κ : ℝ} [SeparableSpace H] [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) {n : ℕ} (hn : 0 < n) {δ α : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) :
    1 - δ ≤ (sampleMeasure π n).real
      {xs | ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
          (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤
        2 * invConcFactor κ (effectiveDim H π hK α) n δ α} := by
  refine (empCovOp_inv_prod_confidence_sharp hK hn hδ hα).trans (measureReal_mono fun xs hxs ↦ ?_)
  change ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
      (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤
    2 * (1 + (2 * κ ^ 2 * Real.log (2 / δ) / ((n : ℝ) * α) +
      √(2 * κ ^ 2 * effectiveDim H π hK α * Real.log (2 / δ) / ((n : ℝ) * α))) ^ 2) at hxs
  change ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
      (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤
    2 * invConcFactor κ (effectiveDim H π hK α) n δ α
  have hlog_gt_half : (1 / 2 : ℝ) < Real.log (2 / δ) := by
    have h2 : (2 : ℝ) < 2 / δ := by rw [lt_div_iff₀ hδ.1]; nlinarith [hδ.2]
    have hlt := Real.log_lt_log two_pos h2
    linarith [Real.log_two_gt_d9]
  have hlog_pos : 0 < Real.log (2 / δ) := by linarith
  have hNα_nn : 0 ≤ effectiveDim H π hK α := effectiveDim_nonneg hK hα
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_le :
      √(2 * κ ^ 2 * effectiveDim H π hK α * Real.log (2 / δ) / ((n : ℝ) * α)) ≤
        Real.log (2 / δ) * √(4 * κ ^ 2 * effectiveDim H π hK α / ((n : ℝ) * α)) := by
    conv_rhs => rw [← Real.sqrt_sq hlog_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hrew1 :
        2 * κ ^ 2 * effectiveDim H π hK α * Real.log (2 / δ) / ((n : ℝ) * α) =
          (2 * Real.log (2 / δ)) *
            (κ ^ 2 * effectiveDim H π hK α / ((n : ℝ) * α)) := by ring
    have hrew2 :
        Real.log (2 / δ) ^ 2 * (4 * κ ^ 2 * effectiveDim H π hK α / ((n : ℝ) * α)) =
          (4 * Real.log (2 / δ) ^ 2) *
            (κ ^ 2 * effectiveDim H π hK α / ((n : ℝ) * α)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hsum_le :
      2 * κ ^ 2 * Real.log (2 / δ) / ((n : ℝ) * α) +
        √(2 * κ ^ 2 * effectiveDim H π hK α * Real.log (2 / δ) / ((n : ℝ) * α)) ≤
        Real.log (2 / δ) *
          (2 * κ ^ 2 / ((n : ℝ) * α) +
            √(4 * κ ^ 2 * effectiveDim H π hK α / ((n : ℝ) * α))) := by
    have hterm1 : 2 * κ ^ 2 * Real.log (2 / δ) / ((n : ℝ) * α) =
        Real.log (2 / δ) * (2 * κ ^ 2 / ((n : ℝ) * α)) := by ring
    linarith
  have hsq_le :
      (2 * κ ^ 2 * Real.log (2 / δ) / ((n : ℝ) * α) +
        √(2 * κ ^ 2 * effectiveDim H π hK α * Real.log (2 / δ) / ((n : ℝ) * α))) ^ 2 ≤
        Real.log (2 / δ) ^ 2 *
          (2 * κ ^ 2 / ((n : ℝ) * α) +
            √(4 * κ ^ 2 * effectiveDim H π hK α / ((n : ℝ) * α))) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hsum_le 2
  rw [invConcFactor_def]
  linarith

private theorem empCovOp_inv_prod_le_of_invConcFactor_le {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] {π : Measure X} {κ : ℝ} [SeparableSpace H] [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) {n : ℕ} (hn : 0 < n) {δ α B M : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hB : invConcFactor κ (effectiveDim H π hK α) n δ α ≤ B) (hM : 2 * B ≤ M) :
    1 - δ ≤ (sampleMeasure π n).real
      {xs | ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
          (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ M} := by
  refine (empCovOp_inv_prod_confidence hK hn hδ hα).trans (measureReal_mono fun xs hxs ↦ ?_)
  change ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
      (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤
    2 * invConcFactor κ (effectiveDim H π hK α) n δ α at hxs
  change ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
      (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ M
  linarith

/-- Deterministic simplification of `invConcFactor` under `(n * α)⁻¹ ≤ Nα` and
`16 * max 1 (κ ^ 4) * log (2 / δ) ^ 2 * (Nα / α) ≤ n`. -/
theorem invConcFactor_le_two_of_effDim {κ Nα : ℝ} {n : ℕ} {δ α : ℝ} (hκ : 0 ≤ κ) (hn : 0 < n)
    (hα : 0 < α) (hN1 : ((n : ℝ) * α)⁻¹ ≤ Nα)
    (hN2 : 16 * max 1 (κ ^ 4) * Real.log (2 / δ) ^ 2 * (Nα / α) ≤ (n : ℝ)) :
    invConcFactor κ Nα n δ α ≤ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hna_pos : 0 < (n : ℝ) * α := mul_pos hn_pos hα
  have hNα_nn : 0 ≤ Nα := (inv_nonneg.mpr hna_pos.le).trans hN1
  have hinv_le : ((n : ℝ) * α)⁻¹ ≤ √(Nα / ((n : ℝ) * α)) := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr hna_pos.le)]
    refine Real.sqrt_le_sqrt ?_
    rw [sq, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hN1 (inv_nonneg.mpr hna_pos.le)
  have hsqrt_eq : √(4 * κ ^ 2 * Nα / ((n : ℝ) * α)) = 2 * κ * √(Nα / ((n : ℝ) * α)) := by
    have h1 : 4 * κ ^ 2 * Nα / ((n : ℝ) * α) = (2 * κ) ^ 2 * (Nα / ((n : ℝ) * α)) := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsum_le :
      2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α)) ≤
        2 * κ * (κ + 1) * √(Nα / ((n : ℝ) * α)) := by
    rw [hsqrt_eq, div_eq_mul_inv]
    have hterm1 : 2 * κ ^ 2 * ((n : ℝ) * α)⁻¹ ≤ 2 * κ ^ 2 * √(Nα / ((n : ℝ) * α)) :=
      mul_le_mul_of_nonneg_left hinv_le (by positivity)
    linarith
  have hsq_le :
      (2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α))) ^ 2 ≤
        4 * κ ^ 2 * (κ + 1) ^ 2 * (Nα / ((n : ℝ) * α)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hsum_le 2
    refine h1.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hκ_poly : 4 * κ ^ 2 * (κ + 1) ^ 2 ≤ 16 * max 1 (κ ^ 4) := by
    rcases le_or_gt κ 1 with hκ1 | hκ1
    · have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
      have h1 : 4 * κ ^ 2 * (κ + 1) ^ 2 ≤ 16 := by nlinarith
      exact h1.trans (by linarith [le_max_left (1 : ℝ) (κ ^ 4)])
    · have hle : κ + 1 ≤ 2 * κ := by linarith
      have hsq : (κ + 1) ^ 2 ≤ (2 * κ) ^ 2 := by nlinarith
      have h1 : 4 * κ ^ 2 * (κ + 1) ^ 2 ≤ 16 * κ ^ 4 := by nlinarith [sq_nonneg κ, hsq]
      exact h1.trans (by linarith [le_max_right (1 : ℝ) (κ ^ 4)])
  have hN2_div :
      16 * max 1 (κ ^ 4) * Real.log (2 / δ) ^ 2 * (Nα / ((n : ℝ) * α)) ≤ 1 := by
    have h1 := div_le_one_of_le₀ hN2 hn_pos.le
    refine (le_of_eq ?_).trans h1
    field_simp [hn_pos.ne', hα.ne']
  rw [invConcFactor_def]
  have hprod :
      Real.log (2 / δ) ^ 2 *
        (2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α))) ^ 2 ≤ 1 := by
    calc
      Real.log (2 / δ) ^ 2 *
          (2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α))) ^ 2
          ≤ Real.log (2 / δ) ^ 2 * (4 * κ ^ 2 * (κ + 1) ^ 2 * (Nα / ((n : ℝ) * α))) :=
          mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
      _ = (4 * κ ^ 2 * (κ + 1) ^ 2) *
            (Real.log (2 / δ) ^ 2 * (Nα / ((n : ℝ) * α))) := by ring
      _ ≤ (16 * max 1 (κ ^ 4)) * (Real.log (2 / δ) ^ 2 * (Nα / ((n : ℝ) * α))) :=
          mul_le_mul_of_nonneg_right hκ_poly (by positivity)
      _ = 16 * max 1 (κ ^ 4) * Real.log (2 / δ) ^ 2 * (Nα / ((n : ℝ) * α)) := by ring
      _ ≤ 1 := hN2_div
  linarith

/-- Simplified empirical inverse concentration bound under explicit effective-dimension thresholds:
if `(n * α)⁻¹ ≤ N(α)` and `16 * max 1 (κ ^ 4) * log (2 / δ) ^ 2 * (N(α) / α) ≤ n`, then
`‖(Ĉ_π + α I)^{-1} (C_π + α I)‖ ≤ 4` with probability at least `1 - δ`. -/
theorem empCovOp_inv_prod_le_four_of_effDim {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} {κ : ℝ} [SeparableSpace H] [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) {n : ℕ} (hn : 0 < n) {δ α : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hN1 : ((n : ℝ) * α)⁻¹ ≤ effectiveDim H π hK α)
    (hN2 :
      16 * max 1 (κ ^ 4) * Real.log (2 / δ) ^ 2 * (effectiveDim H π hK α / α) ≤ (n : ℝ)) :
    1 - δ ≤ (sampleMeasure π n).real
      {xs | ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
          (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ 4} := by
  exact empCovOp_inv_prod_le_of_invConcFactor_le hK hn hδ hα
    (invConcFactor_le_two_of_effDim hK.kappa_nonneg hn hα hN1 hN2) (by norm_num)

end InverseProductConcentration

/-! ### 3. Capacity-Free Worst-Case Corollaries -/

section WorstCaseConcentration

/-- Constant `2 * (1 + √c) * max 1 (κ ^ 2)` governing the worst-case empirical inverse threshold. -/
noncomputable def worstCaseC (c κ : ℝ) : ℝ := 2 * (1 + √c) * max 1 (κ ^ 2)

/-- Definitional formula for `worstCaseC`. -/
theorem worstCaseC_def (c κ : ℝ) : worstCaseC c κ = 2 * (1 + √c) * max 1 (κ ^ 2) := by rfl

/-- Deterministic `invConcFactor ≤ 2` bound under a worst-case effective-dimension envelope
`Nα ≤ c * α⁻¹`. -/
theorem invConcFactor_le_two_of_worstCase {κ Nα : ℝ} {n : ℕ} {δ α c : ℝ} (hκ : 0 ≤ κ)
    (hn : 0 < n) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) (hc : 0 < c) (hN : Nα ≤ c * α⁻¹)
    (hcond : worstCaseC c κ * (Real.log (2 / δ) / α) ≤ √(n : ℝ)) :
    invConcFactor κ Nα n δ α ≤ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_le_n : √(n : ℝ) ≤ (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : √(n : ℝ) ≤ √((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq hn_pos.le] at h2
  have hlog_pos : 0 < Real.log (2 / δ) :=
    Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  have hterm1 : 2 * κ ^ 2 / ((n : ℝ) * α) ≤ 2 * max 1 (κ ^ 2) / (√(n : ℝ) * α) := by
    calc
      2 * κ ^ 2 / ((n : ℝ) * α) ≤ 2 * κ ^ 2 / (√(n : ℝ) * α) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hsqrt_n_pos hα)
          (mul_le_mul_of_nonneg_right hsqrt_le_n hα.le)
      _ ≤ 2 * max 1 (κ ^ 2) / (√(n : ℝ) * α) :=
        div_le_div_of_nonneg_right (by linarith [le_max_right (1 : ℝ) (κ ^ 2)]) (by positivity)
  have hκ_le_max : κ ≤ max 1 (κ ^ 2) := by
    rcases le_or_gt κ 1 with h1 | h1
    · exact h1.trans (le_max_left _ _)
    · exact (by nlinarith : κ ≤ κ ^ 2).trans (le_max_right _ _)
  have hterm2 :
      √(4 * κ ^ 2 * Nα / ((n : ℝ) * α)) ≤ 2 * √c * max 1 (κ ^ 2) / (√(n : ℝ) * α) := by
    have h1 : 4 * κ ^ 2 * Nα / ((n : ℝ) * α) ≤ (2 * √c * κ / (√(n : ℝ) * α)) ^ 2 := by
      have hnum : 4 * κ ^ 2 * Nα ≤ 4 * κ ^ 2 * (c * α⁻¹) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
      calc
        4 * κ ^ 2 * Nα / ((n : ℝ) * α) ≤ 4 * κ ^ 2 * (c * α⁻¹) / ((n : ℝ) * α) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        _ = (2 * √c * κ / (√(n : ℝ) * α)) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hn_pos.le]
          field_simp [hα.ne', hn_pos.ne']
          ring
    calc
      √(4 * κ ^ 2 * Nα / ((n : ℝ) * α)) ≤ √((2 * √c * κ / (√(n : ℝ) * α)) ^ 2) :=
        Real.sqrt_le_sqrt h1
      _ = 2 * √c * κ / (√(n : ℝ) * α) := Real.sqrt_sq (by positivity)
      _ ≤ 2 * √c * max 1 (κ ^ 2) / (√(n : ℝ) * α) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hκ_le_max (by positivity)) (by positivity)
  have hsum :
      2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α)) ≤
        worstCaseC c κ / (√(n : ℝ) * α) := by
    have heq :
        2 * max 1 (κ ^ 2) / (√(n : ℝ) * α) + 2 * √c * max 1 (κ ^ 2) / (√(n : ℝ) * α) =
          worstCaseC c κ / (√(n : ℝ) * α) := by
      rw [worstCaseC_def]; ring
    linarith
  have hprod :
      Real.log (2 / δ) *
        (2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α))) ≤ 1 := by
    calc
      Real.log (2 / δ) * (2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α)))
          ≤ Real.log (2 / δ) * (worstCaseC c κ / (√(n : ℝ) * α)) :=
          mul_le_mul_of_nonneg_left hsum hlog_pos.le
      _ = (worstCaseC c κ * (Real.log (2 / δ) / α)) / √(n : ℝ) := by ring
      _ ≤ 1 := (div_le_one hsqrt_n_pos).mpr hcond
  have hsq :
      Real.log (2 / δ) ^ 2 *
        (2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α))) ^ 2 ≤ 1 := by
    rw [← mul_pow]
    have hnn : 0 ≤ Real.log (2 / δ) *
        (2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α))) := by positivity
    nlinarith
  rw [invConcFactor_def]
  linarith

/-- Empirical inverse concentration bound under a worst-case effective-dimension envelope
`N(α) ≤ c * α⁻¹`. -/
theorem empCovOp_inv_prod_le_four_of_worstCase {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} {κ : ℝ} [SeparableSpace H] [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) {n : ℕ} (hn : 0 < n) {δ α c : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) (hc : 0 < c)
    (hN : effectiveDim H π hK α ≤ c * α⁻¹)
    (hcond : worstCaseC c κ * (Real.log (2 / δ) / α) ≤ √(n : ℝ)) :
    1 - δ ≤ (sampleMeasure π n).real
      {xs | ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
          (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ 4} := by
  exact empCovOp_inv_prod_le_of_invConcFactor_le hK hn hδ hα
    (invConcFactor_le_two_of_worstCase hK.kappa_nonneg hn hδ hα hc hN hcond) (by norm_num)

private theorem four_mul_sq_le_alphaChoice_const {κ : ℝ} (hκ : 0 ≤ κ) :
    4 * κ ^ 2 ≤ 2 * (1 + √κ) * max 1 (κ ^ 2) := by
  rcases le_or_gt 1 κ with hκ1 | hκ1
  · have hsqrt1 : 1 ≤ √κ := by simpa using Real.sqrt_le_sqrt hκ1
    have hmax : κ ^ 2 ≤ max 1 (κ ^ 2) := le_max_right _ _
    nlinarith
  · let t : ℝ := √κ
    have ht0 : 0 ≤ t := Real.sqrt_nonneg κ
    have ht_sq : t ^ 2 = κ := Real.sq_sqrt hκ
    have ht1 : t ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hκ1.le
    have hpoly : 0 ≤ 1 + t - 2 * t ^ 4 := by
      have hfac :
          1 + t - 2 * t ^ 4 = (1 - t) * (1 + 2 * t + 2 * t ^ 2 + 2 * t ^ 3) := by ring
      rw [hfac]
      exact mul_nonneg (sub_nonneg.mpr ht1) (by positivity)
    have h1le : 1 ≤ max 1 (κ ^ 2) := le_max_left _ _
    have hκ_sq : κ ^ 2 = t ^ 4 := by rw [← ht_sq]; ring
    nlinarith

/-- Deterministic `invConcFactor ≤ 2` bound under the universal worst-case bound `Nα ≤ κ ^ 2 / α`
and the threshold `2 * (1 + √κ) * max 1 (κ ^ 2) * log (2 / δ) ≤ α * √n`. -/
theorem invConcFactor_le_two_of_alphaChoice {κ Nα : ℝ} {n : ℕ} {δ α : ℝ} (hκ : 0 ≤ κ)
    (hn : 0 < n) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) (hN : Nα ≤ κ ^ 2 / α)
    (hcond : 2 * (1 + √κ) * max 1 (κ ^ 2) * Real.log (2 / δ) ≤ α * √(n : ℝ)) :
    invConcFactor κ Nα n δ α ≤ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_le_n : √(n : ℝ) ≤ (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : √(n : ℝ) ≤ √((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq hn_pos.le] at h2
  have hlog_pos : 0 < Real.log (2 / δ) :=
    Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  have hterm1 : 2 * κ ^ 2 / ((n : ℝ) * α) ≤ 2 * κ ^ 2 / (√(n : ℝ) * α) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hsqrt_n_pos hα)
      (mul_le_mul_of_nonneg_right hsqrt_le_n hα.le)
  have hterm2 : √(4 * κ ^ 2 * Nα / ((n : ℝ) * α)) ≤ 2 * κ ^ 2 / (√(n : ℝ) * α) := by
    have h1 : 4 * κ ^ 2 * Nα / ((n : ℝ) * α) ≤ (2 * κ ^ 2 / (√(n : ℝ) * α)) ^ 2 := by
      calc
        4 * κ ^ 2 * Nα / ((n : ℝ) * α) ≤ 4 * κ ^ 2 * (κ ^ 2 / α) / ((n : ℝ) * α) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by positivity)) (by positivity)
        _ = (2 * κ ^ 2 / (√(n : ℝ) * α)) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
          field_simp [hα.ne', hn_pos.ne']
          ring
    calc
      √(4 * κ ^ 2 * Nα / ((n : ℝ) * α)) ≤ √((2 * κ ^ 2 / (√(n : ℝ) * α)) ^ 2) :=
        Real.sqrt_le_sqrt h1
      _ = 2 * κ ^ 2 / (√(n : ℝ) * α) := Real.sqrt_sq (by positivity)
  have hsum :
      2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α)) ≤
        2 * (1 + √κ) * max 1 (κ ^ 2) / (α * √(n : ℝ)) := by
    have h4 :
        4 * κ ^ 2 / (α * √(n : ℝ)) ≤ 2 * (1 + √κ) * max 1 (κ ^ 2) / (α * √(n : ℝ)) :=
      div_le_div_of_nonneg_right (four_mul_sq_le_alphaChoice_const hκ) (by positivity)
    have hadd : 2 * κ ^ 2 / (√(n : ℝ) * α) + 2 * κ ^ 2 / (√(n : ℝ) * α) =
        4 * κ ^ 2 / (α * √(n : ℝ)) := by ring
    linarith
  have hprod :
      Real.log (2 / δ) *
        (2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α))) ≤ 1 := by
    calc
      Real.log (2 / δ) * (2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α)))
          ≤ Real.log (2 / δ) * (2 * (1 + √κ) * max 1 (κ ^ 2) / (α * √(n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum hlog_pos.le
      _ = (2 * (1 + √κ) * max 1 (κ ^ 2) * Real.log (2 / δ)) / (α * √(n : ℝ)) := by ring
      _ ≤ 1 := (div_le_one (mul_pos hα hsqrt_n_pos)).mpr hcond
  have hsq :
      Real.log (2 / δ) ^ 2 *
        (2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α))) ^ 2 ≤ 1 := by
    rw [← mul_pow]
    have hnn : 0 ≤ Real.log (2 / δ) *
        (2 * κ ^ 2 / ((n : ℝ) * α) + √(4 * κ ^ 2 * Nα / ((n : ℝ) * α))) := by positivity
    nlinarith
  rw [invConcFactor_def]
  linarith

/-- Capacity-free empirical inverse concentration bound under the regularization threshold
`2 * (1 + √κ) * max 1 (κ ^ 2) * log (2 / δ) ≤ α * √n`: with probability at least `1 - δ`,
`‖(Ĉ_π + α I)^{-1} (C_π + α I)‖ ≤ 4`. -/
theorem empCovOp_inv_prod_le_four_of_alphaChoice {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} {κ : ℝ} [SeparableSpace H] [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) {n : ℕ} (hn : 0 < n) {δ α : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hcond : 2 * (1 + √κ) * max 1 (κ ^ 2) * Real.log (2 / δ) ≤ α * √(n : ℝ)) :
    1 - δ ≤ (sampleMeasure π n).real
      {xs | ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
          (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ 4} := by
  exact empCovOp_inv_prod_le_of_invConcFactor_le hK hn hδ hα
    (invConcFactor_le_two_of_alphaChoice hK.kappa_nonneg hn hδ hα
      (effectiveDim_le_div hK hα) hcond) (by norm_num)

end WorstCaseConcentration

/-! ### 4. Empirical Inverse Concentration Under Eigenvalue Decay -/

section EigenvalueDecayConcentration

private theorem sqrt_effDim_term_le_evd {κ Nα Dtilde p α : ℝ} {n : ℕ} (hκ : 0 ≤ κ)
    (hDtilde : 0 < Dtilde) (hn : 0 < n) (hα : 0 < α) (hN : Nα ≤ Dtilde * α ^ (-p)) :
    √(4 * κ ^ 2 * Nα / ((n : ℝ) * α)) ≤
      2 * √Dtilde * κ / (√(n : ℝ) * α ^ ((1 + p) / 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : 4 * κ ^ 2 * Nα / ((n : ℝ) * α) ≤
      (2 * √Dtilde * κ / (√(n : ℝ) * α ^ ((1 + p) / 2))) ^ 2 := by
    calc
      4 * κ ^ 2 * Nα / ((n : ℝ) * α)
          ≤ 4 * κ ^ 2 * (Dtilde * α ^ (-p)) / ((n : ℝ) * α) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by positivity)) (by positivity)
      _ = (2 * √Dtilde * κ / (√(n : ℝ) * α ^ ((1 + p) / 2))) ^ 2 := by
          have hα_sq : (α ^ ((1 + p) / 2)) ^ 2 = α * α ^ p := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hα.le]
            have hexp : (1 + p) / 2 * (2 : ℕ) = 1 + p := by push_cast; ring
            rw [hexp, Real.rpow_add hα, Real.rpow_one]
          rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hDtilde.le,
            Real.sq_sqrt hn_pos.le, hα_sq, Real.rpow_neg hα.le]
          have hαp_ne : α ^ p ≠ 0 := (Real.rpow_pos_of_pos hα p).ne'
          field_simp [hn_pos.ne', hα.ne', hαp_ne]
          ring
  calc
    √(4 * κ ^ 2 * Nα / ((n : ℝ) * α))
        ≤ √((2 * √Dtilde * κ / (√(n : ℝ) * α ^ ((1 + p) / 2))) ^ 2) := Real.sqrt_le_sqrt h1
    _ = 2 * √Dtilde * κ / (√(n : ℝ) * α ^ ((1 + p) / 2)) := Real.sqrt_sq (by positivity)

/-- Deterministic `invConcFactor ≤ 2` bound under polynomial eigenvalue decay. -/
theorem invConcFactor_le_two_of_evd {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} [IsFiniteMeasure π] {κ : ℝ} {hK : KernelAssumption H π κ} {D p : ℝ}
    (hEVD : EigenvalueDecay H π hK D p) {n : ℕ} (hn : 0 < n) {δ α : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hcond : Real.log (2 / δ) * (2 * κ ^ 2 / ((n : ℝ) * α) +
      2 * √(evdEffDimConst D p) * κ / (√(n : ℝ) * α ^ ((1 + p) / 2))) ≤ 1) :
    invConcFactor κ (effectiveDim H π hK α) n δ α ≤ 2 := by
  have hlog_pos : 0 < Real.log (2 / δ) :=
    Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  have hsqrt := sqrt_effDim_term_le_evd hK.kappa_nonneg
    (evdEffDimConst_pos hEVD.D_pos hEVD.p_mem_Ioo) hn hα
    (effectiveDim_le_of_eigenvalueDecay hEVD hα)
  have hprod :
      Real.log (2 / δ) * (2 * κ ^ 2 / ((n : ℝ) * α) +
        √(4 * κ ^ 2 * effectiveDim H π hK α / ((n : ℝ) * α))) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsqrt) hlog_pos.le).trans hcond
  have hnn : 0 ≤ Real.log (2 / δ) * (2 * κ ^ 2 / ((n : ℝ) * α) +
      √(4 * κ ^ 2 * effectiveDim H π hK α / ((n : ℝ) * α))) := by positivity
  rw [invConcFactor_def]
  have hsq :
      Real.log (2 / δ) ^ 2 * (2 * κ ^ 2 / ((n : ℝ) * α) +
        √(4 * κ ^ 2 * effectiveDim H π hK α / ((n : ℝ) * α))) ^ 2 ≤ 1 := by
    rw [← mul_pow]; nlinarith
  linarith

/-- Empirical inverse concentration bound under polynomial eigenvalue decay: with probability at
least `1 - δ`, `‖(Ĉ_π + α I)^{-1} (C_π + α I)‖ ≤ 4`. -/
theorem empCovOp_inv_prod_le_four_of_evd {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} [IsProbabilityMeasure π] [SeparableSpace H] {κ : ℝ}
    {hK : KernelAssumption H π κ} {D p : ℝ} (hEVD : EigenvalueDecay H π hK D p) {n : ℕ}
    (hn : 0 < n) {δ α : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hcond : Real.log (2 / δ) * (2 * κ ^ 2 / ((n : ℝ) * α) +
      2 * √(evdEffDimConst D p) * κ / (√(n : ℝ) * α ^ ((1 + p) / 2))) ≤ 1) :
    1 - δ ≤ (sampleMeasure π n).real
      {xs | ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
          (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ 4} := by
  exact empCovOp_inv_prod_le_of_invConcFactor_le hK hn hδ hα
    (invConcFactor_le_two_of_evd hEVD hn hδ hα hcond) (by norm_num)

/-- Deterministic `invConcFactor ≤ 10` bound at confidence level `1 - δ / 4` under the
`log (2 / δ)` eigenvalue-decay threshold. -/
theorem invConcFactor_le_ten_of_evd_quarter {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} [IsFiniteMeasure π] {κ : ℝ} {hK : KernelAssumption H π κ} {D p : ℝ}
    (hEVD : EigenvalueDecay H π hK D p) {n : ℕ} (hn : 0 < n) {δ α : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hcond : Real.log (2 / δ) * (2 * κ ^ 2 / ((n : ℝ) * α) +
      2 * √(evdEffDimConst D p) * κ / (√(n : ℝ) * α ^ ((1 + p) / 2))) ≤ 1) :
    invConcFactor κ (effectiveDim H π hK α) n (δ / 4) α ≤ 10 := by
  have hlog_gt : Real.log 2 < Real.log (2 / δ) :=
    Real.log_lt_log two_pos (by rw [lt_div_iff₀ hδ.1]; nlinarith [hδ.2])
  have hlog_quarter : Real.log (2 / (δ / 4)) ≤ 3 * Real.log (2 / δ) := by
    have h4 : 2 / (δ / 4) = 2 * 2 * (2 / δ) := by field_simp [hδ.1.ne']; ring
    rw [h4, Real.log_mul (by norm_num) (div_pos two_pos hδ.1).ne',
      Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hlog_pos : 0 < Real.log (2 / (δ / 4)) :=
    Real.log_pos (by rw [one_lt_div (by linarith [hδ.1])]; linarith [hδ.2])
  have hsqrt := sqrt_effDim_term_le_evd hK.kappa_nonneg
    (evdEffDimConst_pos hEVD.D_pos hEVD.p_mem_Ioo) hn hα
    (effectiveDim_le_of_eigenvalueDecay hEVD hα)
  have hprod :
      Real.log (2 / (δ / 4)) * (2 * κ ^ 2 / ((n : ℝ) * α) +
        √(4 * κ ^ 2 * effectiveDim H π hK α / ((n : ℝ) * α))) ≤ 3 := by
    calc
      Real.log (2 / (δ / 4)) * (2 * κ ^ 2 / ((n : ℝ) * α) +
          √(4 * κ ^ 2 * effectiveDim H π hK α / ((n : ℝ) * α)))
          ≤ (3 * Real.log (2 / δ)) * (2 * κ ^ 2 / ((n : ℝ) * α) +
            2 * √(evdEffDimConst D p) * κ / (√(n : ℝ) * α ^ ((1 + p) / 2))) :=
          mul_le_mul hlog_quarter (add_le_add le_rfl hsqrt) (by positivity)
            (by linarith [Real.log_pos one_lt_two])
      _ = 3 * (Real.log (2 / δ) * (2 * κ ^ 2 / ((n : ℝ) * α) +
            2 * √(evdEffDimConst D p) * κ / (√(n : ℝ) * α ^ ((1 + p) / 2)))) := by ring
      _ ≤ 3 := by linarith
  have hnn : 0 ≤ Real.log (2 / (δ / 4)) * (2 * κ ^ 2 / ((n : ℝ) * α) +
      √(4 * κ ^ 2 * effectiveDim H π hK α / ((n : ℝ) * α))) := by positivity
  rw [invConcFactor_def]
  have hsq :
      Real.log (2 / (δ / 4)) ^ 2 * (2 * κ ^ 2 / ((n : ℝ) * α) +
        √(4 * κ ^ 2 * effectiveDim H π hK α / ((n : ℝ) * α))) ^ 2 ≤ 9 := by
    rw [← mul_pow]; nlinarith
  linarith

/-- Empirical inverse concentration bound at confidence `1 - δ / 4` under the `log (2 / δ)`
eigenvalue-decay threshold: with probability at least `1 - δ / 4`,
`‖(Ĉ_π + α I)^{-1} (C_π + α I)‖ ≤ 20`. -/
theorem empCovOp_inv_prod_le_twenty_of_evd_quarter {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} [IsProbabilityMeasure π] [SeparableSpace H] {κ : ℝ}
    {hK : KernelAssumption H π κ} {D p : ℝ} (hEVD : EigenvalueDecay H π hK D p) {n : ℕ}
    (hn : 0 < n) {δ α : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hcond : Real.log (2 / δ) * (2 * κ ^ 2 / ((n : ℝ) * α) +
      2 * √(evdEffDimConst D p) * κ / (√(n : ℝ) * α ^ ((1 + p) / 2))) ≤ 1) :
    1 - δ / 4 ≤ (sampleMeasure π n).real
      {xs | ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
          (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ 20} := by
  exact empCovOp_inv_prod_le_of_invConcFactor_le hK hn
    ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ hα
    (invConcFactor_le_ten_of_evd_quarter hEVD hn hδ hα hcond) (by norm_num)

end EigenvalueDecayConcentration

/-! ### 5. Weighted Regularized Norm Concentration -/

section WeightedNormConcentration

private theorem norm_comp_regInv_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : H →L[ℝ] H} (hC : 0 ≤ C) {α : ℝ} (hα : 0 < α) :
    ‖C ∘L ((C + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ContinuousLinearMap.comp_apply]
  set y : H := ((C + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) x
  have hAy : C y + α • y = x := by
    have h1 := congrFun (congrArg DFunLike.coe (comp_rpow_neg_one_add_smul_id hC hα)) x
    simpa [y] using h1
  have hpos : 0 ≤ ⟪C y, y⟫_ℝ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hC).inner_nonneg_left y
  have hsq : ‖C y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← hAy, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hα.le]
    nlinarith [mul_nonneg hα.le hpos, sq_nonneg (α * ‖y‖)]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- Fractional Cordes transfer bound for regularized positive operators: if `0 ≤ C`, `0 ≤ Chat`,
`α > 0`, `s ∈ [0, 1]`, `0 ≤ M`, and `‖(Chat + α I)^{-1} (C + α I)‖ ≤ M`, then
`‖(C + α I)^s (Chat + α I)^{-s}‖ ≤ M ^ s`. -/
theorem norm_reg_rpow_comp_regInv_rpow_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C Chat : H →L[ℝ] H} (hC : 0 ≤ C)
    (hChat : 0 ≤ Chat) {α s M : ℝ} (hα : 0 < α) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hnorm : ‖((Chat + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
        (C + α • ContinuousLinearMap.id ℝ H)‖ ≤ M) :
    ‖((C + α • ContinuousLinearMap.id ℝ H) ^ s) ∘L
        ((Chat + α • ContinuousLinearMap.id ℝ H) ^ (-s))‖ ≤ M ^ s := by
  let A := C + α • ContinuousLinearMap.id ℝ H
  let B := Chat + α • ContinuousLinearMap.id ℝ H
  have hA_sp : IsStrictlyPositive A := isStrictlyPositive_add_smul_id hC hα
  have hB_sp : IsStrictlyPositive B := isStrictlyPositive_add_smul_id hChat hα
  rw [← rpow_neg_one_rpow hB_sp s]
  calc
    ‖(A ^ s) ∘L ((B ^ (-1 : ℝ)) ^ s)‖
        ≤ ‖A ∘L (B ^ (-1 : ℝ))‖ ^ s :=
        cordes_inequality_real hA_sp.nonneg CFC.rpow_nonneg hs
    _ = ‖(B ^ (-1 : ℝ)) ∘L A‖ ^ s := by rw [norm_regInv_comp_reg_eq_comm hC hα]
    _ ≤ M ^ s := Real.rpow_le_rpow (norm_nonneg _) hnorm hs.1

/-- Deterministic weighted-norm comparison: for nonnegative `C, Chat`, `α > 0`, `s ∈ [0, 1]`,
`0 ≤ M`, if `‖(Chat + α I)^{-1} (C + α I)‖ ≤ M`, then for all `f : H`,
`‖(C ^ s) f‖ ≤ M ^ s * ‖((Chat + α I) ^ s) f‖`. -/
theorem norm_covOp_rpow_le_of_inv_prod_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C Chat : H →L[ℝ] H} (hC : 0 ≤ C)
    (hChat : 0 ≤ Chat) {α s M : ℝ} (hα : 0 < α) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hnorm : ‖((Chat + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
        (C + α • ContinuousLinearMap.id ℝ H)‖ ≤ M) (f : H) :
    ‖(C ^ s) f‖ ≤ M ^ s * ‖((Chat + α • ContinuousLinearMap.id ℝ H) ^ s) f‖ := by
  let A := C + α • ContinuousLinearMap.id ℝ H
  let B := Chat + α • ContinuousLinearMap.id ℝ H
  have hA_sp : IsStrictlyPositive A := isStrictlyPositive_add_smul_id hC hα
  have hB_sp : IsStrictlyPositive B := isStrictlyPositive_add_smul_id hChat hα
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans hnorm
  have hfactor :
      C ^ s = ((C ^ s) ∘L (A ^ (-s))) ∘L ((A ^ s) ∘L (B ^ (-s))) ∘L (B ^ s) := by
    have hA_id : (A ^ (-s)) ∘L (A ^ s) = ContinuousLinearMap.id ℝ H :=
      CFC.rpow_neg_mul_rpow s hA_sp
    have hB_id : (B ^ (-s)) ∘L (B ^ s) = ContinuousLinearMap.id ℝ H :=
      CFC.rpow_neg_mul_rpow s hB_sp
    calc
      C ^ s = (C ^ s) ∘L ContinuousLinearMap.id ℝ H := (ContinuousLinearMap.comp_id _).symm
      _ = (C ^ s) ∘L ((A ^ (-s)) ∘L (A ^ s)) := by rw [hA_id]
      _ = ((C ^ s) ∘L (A ^ (-s))) ∘L ((A ^ s) ∘L ContinuousLinearMap.id ℝ H) := by
          rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_assoc]
      _ = ((C ^ s) ∘L (A ^ (-s))) ∘L ((A ^ s) ∘L ((B ^ (-s)) ∘L (B ^ s))) := by rw [hB_id]
      _ = ((C ^ s) ∘L (A ^ (-s))) ∘L ((A ^ s) ∘L (B ^ (-s))) ∘L (B ^ s) := by
          simp only [ContinuousLinearMap.comp_assoc]
  have hfirst : ‖(C ^ s) ∘L (A ^ (-s))‖ ≤ 1 := by
    rw [← rpow_neg_one_rpow hA_sp s]
    calc
      ‖(C ^ s) ∘L ((A ^ (-1 : ℝ)) ^ s)‖
          ≤ ‖C ∘L (A ^ (-1 : ℝ))‖ ^ s := cordes_inequality_real hC CFC.rpow_nonneg hs
      _ ≤ 1 := Real.rpow_le_one (norm_nonneg _) (norm_comp_regInv_le_one hC hα) hs.1
  have hsecond : ‖(A ^ s) ∘L (B ^ (-s))‖ ≤ M ^ s :=
    norm_reg_rpow_comp_regInv_rpow_le hC hChat hα hs hnorm
  calc
    ‖(C ^ s) f‖
        = ‖((C ^ s) ∘L (A ^ (-s))) (((A ^ s) ∘L (B ^ (-s))) ((B ^ s) f))‖ := by
          conv_lhs => rw [hfactor]
          rfl
    _ ≤ ‖(C ^ s) ∘L (A ^ (-s))‖ * ‖((A ^ s) ∘L (B ^ (-s))) ((B ^ s) f)‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (‖(A ^ s) ∘L (B ^ (-s))‖ * ‖(B ^ s) f‖) :=
          mul_le_mul hfirst (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (M ^ s * ‖(B ^ s) f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsecond (norm_nonneg _)) zero_le_one
    _ = M ^ s * ‖(B ^ s) f‖ := one_mul _

/-- Uniform-in-`(f, s)` concentration of weighted regularized RKHS norms: with probability at least
`1 - δ`, simultaneously for all `f : H` and `s ∈ [0, 1]`,
`‖C_π ^ s f‖ ≤ 2 ^ s * invConcFactor(κ, N(α), n, δ, α) ^ s * ‖(Ĉ_π + α I) ^ s f‖`. -/
theorem weighted_norm_concentration_forall {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} {κ : ℝ} [SeparableSpace H] [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) {n : ℕ} (hn : 0 < n) {δ α : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) :
    1 - δ ≤ (sampleMeasure π n).real
      {xs | ∀ (f : H) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        ‖((covOp H π hK) ^ s) f‖ ≤
          (2 : ℝ) ^ s * (invConcFactor κ (effectiveDim H π hK α) n δ α) ^ s *
            ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ s) f‖} := by
  refine (empCovOp_inv_prod_confidence hK hn hδ hα).trans (measureReal_mono fun xs hxs ↦ ?_)
  change ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
      (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤
    2 * invConcFactor κ (effectiveDim H π hK α) n δ α at hxs
  intro f s hs
  have hB_nn : 0 ≤ invConcFactor κ (effectiveDim H π hK α) n δ α :=
    zero_le_one.trans (one_le_invConcFactor _ _ _ _ _)
  have h :=
    norm_covOp_rpow_le_of_inv_prod_le (covOp_nonneg hK) (empCovOp_nonneg H xs) hα hs hxs f
  rwa [Real.mul_rpow zero_le_two hB_nn] at h

/-- Concentration of the weighted regularized RKHS norm for fixed `f : H` and `s ∈ [0, 1]`:
with probability at least `1 - δ`,
`‖C_π ^ s f‖ ≤ 2 ^ s * invConcFactor(κ, N(α), n, δ, α) ^ s * ‖(Ĉ_π + α I) ^ s f‖`. -/
theorem weighted_norm_concentration {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} {κ : ℝ} [SeparableSpace H] [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) {n : ℕ} (hn : 0 < n) {δ α s : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) (hs : s ∈ Set.Icc (0 : ℝ) 1) (f : H) :
    1 - δ ≤ (sampleMeasure π n).real
      {xs | ‖((covOp H π hK) ^ s) f‖ ≤
        (2 : ℝ) ^ s * (invConcFactor κ (effectiveDim H π hK α) n δ α) ^ s *
          ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ s) f‖} :=
  (weighted_norm_concentration_forall hK hn hδ hα).trans
    (measureReal_mono fun _ hxs ↦ hxs f s hs)

end WeightedNormConcentration

end Papers.arxiv_2505_14214
end
