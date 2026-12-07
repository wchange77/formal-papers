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
public import Papers.arxiv_2505_14214.FukNagaev
public import Papers.arxiv_2505_14214.RidgeEstimates

import Papers.arxiv_2505_14214.CovarianceConcentration
import Papers.arxiv_2505_14214.MiscInequalities
import PaperLib.Probability.Concentration.HilbertPinelis
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Capacity-Dependent Excess Risk Bounds and Optimal Convergence Rates

This module formalizes the capacity-dependent excess risk bounds and optimal convergence rates
from `arXiv:2505.14214v1`, together with a joint intended-domain non-vacuity witness.

## Main Declarations

- `capacityDependentEta`, `capacityDependentEta_def`, `capacityDependentAlpha`,
  `capacityDependentAlpha_def`, `capacityDependentAlpha_pos`, `capacityDependentConst`,
  `capacityDependentConst_def`, `capacityDependentConst_pos`:
  capacity-dependent Fuk–Nagaev tail threshold, optimal regularization schedule, and explicit
  sample- and confidence-independent excess-risk constant.
- `capacityDependent_excess_risk_bound_of_inv_prod`: parametric core excess-risk confidence bound
  conditional on empirical inverse-product concentration `‖(Ĉ_π + α I)^{-1} (C_π + α I)‖ ≤ M_inv`.
- `capacityDependent_excess_risk_bound`: capacity-dependent excess-risk bound involving the
  effective dimension `N(α)` under polynomial eigenvalue decay.
- `capacityDependent_convergence_rates`: minimax optimal convergence rates across all smoothness
  parameters `ν ≥ 1/2`.
- `capacityDependent_convergence_rates_of_bernstein`: minimax optimal convergence rates under the
  conditional Bernstein subexponential noise condition.
- `exists_joint_intended_domain_witness`: explicit infinite-dimensional separable Hilbert RKHS
  jointly satisfying all assumptions and parameter thresholds.

## Source Correspondence (`arXiv:2505.14214v1`)

- Section 4 (`\label{sec:capacity_dependent}`, `content.tex:903–1023`) and Appendix A.3–A.4
  (`appendix.tex:416–876`):
  - `capacityDependentEta`, `capacityDependentAlpha`, `capacityDependent_excess_risk_bound`
    (`\label{prop:excess_risk_capacity_new}`, `content.tex:947–970`, `appendix.tex:416–711`),
  - `capacityDependent_convergence_rates` (`\label{cor:capacity_rates_new}`,
    `content.tex:982–1003`, `appendix.tex:712–876`),
  - `capacityDependent_convergence_rates_of_bernstein` (`content.tex:1005–1023`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_14214

open TopologicalSpace MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology BigOperators

/-! ### 1. Capacity-Dependent Threshold, Regularization Schedule, and Explicit Constant -/

section Definitions

/-- Effective-dimension-aware Fuk–Nagaev tail threshold `η(δ, n, α)`. -/
noncomputable def capacityDependentEta (q n : ℕ) (δ α Nα : ℝ) : ℝ :=
  max ((1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) *
      (1 / (α * Nα)) ^ (((q : ℝ) - 2) / (2 * (q : ℝ))))
    (√(Real.log (8 * fukNagaevC1 q / δ) / (n : ℝ)))

/-- Definitional formula for `capacityDependentEta`. -/
theorem capacityDependentEta_def (q n : ℕ) (δ α Nα : ℝ) :
    capacityDependentEta q n δ α Nα =
      max ((1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) *
          (1 / (α * Nα)) ^ (((q : ℝ) - 2) / (2 * (q : ℝ))))
        (√(Real.log (8 * fukNagaevC1 q / δ) / (n : ℝ))) := by
  rfl

/-- Nonnegativity of `capacityDependentEta`. -/
theorem capacityDependentEta_nonneg (q n : ℕ) (δ α Nα : ℝ) :
    0 ≤ capacityDependentEta q n δ α Nα := by
  rw [capacityDependentEta_def]
  exact le_max_of_le_right (Real.sqrt_nonneg _)

/-- Optimal capacity-dependent regularization schedule `α(n, δ)` for polynomial eigenvalue decay. -/
noncomputable def capacityDependentAlpha (ν p : ℝ) (q n : ℕ) (δ : ℝ) : ℝ :=
  (Real.log (8 * fukNagaevC1 q / δ) / (n : ℝ)) ^ (1 / (2 * min ν 1 + p))

/-- Definitional formula for `capacityDependentAlpha`. -/
theorem capacityDependentAlpha_def (ν p : ℝ) (q n : ℕ) (δ : ℝ) :
    capacityDependentAlpha ν p q n δ =
      (Real.log (8 * fukNagaevC1 q / δ) / (n : ℝ)) ^ (1 / (2 * min ν 1 + p)) := by
  rfl

/-- Strict positivity of `capacityDependentAlpha` for `n > 0` and `δ ∈ (0, 1)`. -/
theorem capacityDependentAlpha_pos (ν p : ℝ) (q : ℕ) {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < capacityDependentAlpha ν p q n δ := by
  rw [capacityDependentAlpha_def]
  have hc1 : 1 ≤ fukNagaevC1 q := one_le_fukNagaevC1 q
  have harg : (1 : ℝ) < 8 * fukNagaevC1 q / δ := by
    rw [one_lt_div hδ.1]
    nlinarith [hδ.2]
  exact Real.rpow_pos_of_pos
    (div_pos (Real.log_pos harg) (Nat.cast_pos.mpr hn)) _

/-- Explicit `(n, δ, α)`-independent constant in the parametric capacity-dependent risk bound. -/
noncomputable def capacityDependentConst (M_inv κ ν R σ Q : ℝ) (q : ℕ) : ℝ :=
  max ((2 * M_inv + 1) * R * qualFactor κ ν)
    (max (M_inv * (4 * κ * R * κ ^ (2 * ν)))
      (max (M_inv * (2 * √2 * R * κ ^ (2 * ν)))
        (M_inv * max ((8 * fukNagaevC1 q * Q * κ ^ (q - 2)) ^ ((1 : ℝ) / (q : ℝ)))
          (σ / √(fukNagaevC2 q)))))

/-- Definitional formula for `capacityDependentConst`. -/
theorem capacityDependentConst_def (M_inv κ ν R σ Q : ℝ) (q : ℕ) :
    capacityDependentConst M_inv κ ν R σ Q q =
      max ((2 * M_inv + 1) * R * qualFactor κ ν)
        (max (M_inv * (4 * κ * R * κ ^ (2 * ν)))
          (max (M_inv * (2 * √2 * R * κ ^ (2 * ν)))
            (M_inv * max ((8 * fukNagaevC1 q * Q * κ ^ (q - 2)) ^ ((1 : ℝ) / (q : ℝ)))
              (σ / √(fukNagaevC2 q))))) := by
  rfl

/-- Strict positivity of `capacityDependentConst` when `1 ≤ M_inv` and `0 < R`. -/
theorem capacityDependentConst_pos {M_inv : ℝ} (hM : 1 ≤ M_inv) (κ ν : ℝ) {R : ℝ}
    (hR : 0 < R) (σ Q : ℝ) (q : ℕ) :
    0 < capacityDependentConst M_inv κ ν R σ Q q := by
  rw [capacityDependentConst_def]
  have hq_pos : 0 < qualFactor κ ν := qualFactor_pos κ ν
  have h1 : 0 < (2 * M_inv + 1) * R * qualFactor κ ν := by
    refine mul_pos (mul_pos (by linarith) hR) hq_pos
  exact h1.trans_le (le_max_left _ _)

end Definitions

/-! ### 2. Core Decomposition and Proposition 4.3 (`prop:excess_risk_capacity_new`) -/

section CoreAndProp43

private theorem norm_inclusionOp_regInv_le {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} [IsFiniteMeasure π] {κ : ℝ} (hK : KernelAssumption H π κ)
    {n : ℕ} (xs : Fin n → X) {α M_inv : ℝ} (hα : 0 < α) (hM : 0 ≤ M_inv)
    (hinv : ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
        (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ M_inv)
    (v : H) :
    ‖inclusionOp H π hK (((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) v)‖ ≤
      M_inv * ‖((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ))) v‖ := by
  let C := covOp H π hK
  let Chat := empCovOp H xs
  let A := C + α • ContinuousLinearMap.id ℝ H
  let B := Chat + α • ContinuousLinearMap.id ℝ H
  have hA_sp : IsStrictlyPositive A := isStrictlyPositive_add_smul_id (covOp_nonneg hK) hα
  have hB_sp : IsStrictlyPositive B := isStrictlyPositive_add_smul_id (empCovOp_nonneg H xs) hα
  have hs : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1 : ‖inclusionOp H π hK ((B ^ (-1 : ℝ)) v)‖ ≤
      M_inv ^ (1 / 2 : ℝ) * ‖(B ^ (1 / 2 : ℝ)) ((B ^ (-1 : ℝ)) v)‖ := by
    rw [norm_inclusionOp_apply_eq_norm_covOp_sqrt hK]
    exact norm_covOp_rpow_le_of_inv_prod_le (covOp_nonneg hK) (empCovOp_nonneg H xs) hα hs hinv
      ((B ^ (-1 : ℝ)) v)
  have hB_comp : (B ^ (1 / 2 : ℝ)) ∘L (B ^ (-1 : ℝ)) = B ^ (-(1 / 2 : ℝ)) := by
    have h := (CFC.rpow_add (x := (1 / 2 : ℝ)) (y := (-1 : ℝ)) hB_sp.isUnit).symm
    norm_num at h
    exact h
  have hA_id : (A ^ (1 / 2 : ℝ)) ∘L (A ^ (-(1 / 2 : ℝ))) = ContinuousLinearMap.id ℝ H :=
    CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hA_sp
  have hB_eq : (B ^ (1 / 2 : ℝ)) ((B ^ (-1 : ℝ)) v) =
      ((B ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))) ((A ^ (-(1 / 2 : ℝ))) v) := by
    calc
      (B ^ (1 / 2 : ℝ)) ((B ^ (-1 : ℝ)) v)
          = ((B ^ (1 / 2 : ℝ)) ∘L (B ^ (-1 : ℝ))) v := (ContinuousLinearMap.comp_apply _ _ _).symm
      _ = (B ^ (-(1 / 2 : ℝ))) v := by rw [hB_comp]
      _ = ((B ^ (-(1 / 2 : ℝ))) ∘L ContinuousLinearMap.id ℝ H) v := by
          rw [ContinuousLinearMap.comp_id]
      _ = ((B ^ (-(1 / 2 : ℝ))) ∘L ((A ^ (1 / 2 : ℝ)) ∘L (A ^ (-(1 / 2 : ℝ))))) v := by
          rw [hA_id]
      _ = ((B ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))) ((A ^ (-(1 / 2 : ℝ))) v) := by
          rw [← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_apply]
  have hA_nn : (0 : H →L[ℝ] H) ≤ A ^ (1 / 2 : ℝ) := CFC.rpow_nonneg
  have hB_nn : (0 : H →L[ℝ] H) ≤ B ^ (-(1 / 2 : ℝ)) := CFC.rpow_nonneg
  have hAdj : ((A ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ))))† =
      (B ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ)) := by
    have hA_adj : (A ^ (1 / 2 : ℝ))† = A ^ (1 / 2 : ℝ) :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hA_nn).isSelfAdjoint
    have hB_adj : (B ^ (-(1 / 2 : ℝ)))† = B ^ (-(1 / 2 : ℝ)) :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hB_nn).isSelfAdjoint
    rw [ContinuousLinearMap.adjoint_comp, hA_adj, hB_adj]
  have hnorm_half : ‖(B ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))‖ ≤ M_inv ^ (1 / 2 : ℝ) := by
    rw [← hAdj, LinearIsometryEquiv.norm_map]
    exact norm_reg_rpow_comp_regInv_rpow_le (covOp_nonneg hK) (empCovOp_nonneg H xs) hα hs hinv
  have h2 : ‖(B ^ (1 / 2 : ℝ)) ((B ^ (-1 : ℝ)) v)‖ ≤
      M_inv ^ (1 / 2 : ℝ) * ‖(A ^ (-(1 / 2 : ℝ))) v‖ := by
    rw [hB_eq]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hnorm_half (norm_nonneg _))
  calc
    ‖inclusionOp H π hK ((B ^ (-1 : ℝ)) v)‖
        ≤ M_inv ^ (1 / 2 : ℝ) * ‖(B ^ (1 / 2 : ℝ)) ((B ^ (-1 : ℝ)) v)‖ := h1
    _ ≤ M_inv ^ (1 / 2 : ℝ) * (M_inv ^ (1 / 2 : ℝ) * ‖(A ^ (-(1 / 2 : ℝ))) v‖) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hM _)
    _ = (M_inv ^ (1 / 2 : ℝ) * M_inv ^ (1 / 2 : ℝ)) * ‖(A ^ (-(1 / 2 : ℝ))) v‖ := by ring
    _ = M_inv * ‖(A ^ (-(1 / 2 : ℝ))) v‖ := by
        rw [← Real.rpow_add_of_nonneg hM (by norm_num) (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]

private theorem ae_abs_fStar_le {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {κ : ℝ} {hK : KernelAssumption H π κ} {fStar : X → ℝ}
    {ν R : ℝ} (hS : SourceCondition H π hK fStar ν R) :
    ∀ᵐ x ∂π, |fStar x| ≤ R * κ ^ (2 * ν) := by
  obtain ⟨hf2, hsrc⟩ := ((sourceCondition_iff hK fStar ν R).mp hS).2.2
  obtain ⟨h, hh_eq, hh_norm⟩ := exists_inclusionOp_eq_of_mem_sourceSet hK hS.nu_ge_half hsrc
  filter_upwards [hf2.coeFn_toLp, hh_eq ▸ inclusionOp_ae_eq hK h,
    hK.ae_abs_apply_le h] with x hx1 hx2 hx3
  rw [← hx1, hx2]
  have hmul : κ * ‖h‖ ≤ κ * (κ ^ (2 * ν - 1) * R) :=
    mul_le_mul_of_nonneg_left hh_norm hK.kappa_nonneg
  refine hx3.trans (hmul.trans_eq ?_)
  rcases hK.kappa_nonneg.eq_or_lt with rfl | hκ_pos
  · have h2ν : 2 * ν ≠ 0 := by linarith [hS.nu_ge_half]
    simp [Real.zero_rpow h2ν]
  · conv_lhs => lhs; rw [← Real.rpow_one κ]
    rw [← mul_assoc, ← Real.rpow_add hκ_pos]
    have hexp : (1 : ℝ) + (2 * ν - 1) = 2 * ν := by ring
    rw [hexp, mul_comm]

private theorem ae_abs_sub_popRidgeSol_le {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} [IsProbabilityMeasure π] {κ : ℝ} {hK : KernelAssumption H π κ}
    {fStar : X → ℝ} {ν R : ℝ} (hS : SourceCondition H π hK fStar ν R) {α : ℝ} (hα : 0 < α) :
    ∀ᵐ x ∂π, |fStar x - popRidgeSol H π hK (hS.memLp_two.toLp fStar) α x| ≤
      2 * R * κ ^ (2 * ν) := by
  filter_upwards [ae_abs_fStar_le hS, ae_abs_popRidgeSol_apply_le hS hα] with x hx1 hx2
  exact (abs_sub _ _).trans (by linarith)

private theorem integral_eval_sampleMeasure {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (i : Fin n) {φ : Ω → E} (hφ : AEStronglyMeasurable φ P) :
    ∫ ω, φ (ω i) ∂(sampleMeasure P n) = ∫ ω₀, φ ω₀ ∂P := by
  have heval : MeasurePreserving (Function.eval i) (sampleMeasure P n) P := by
    rw [sampleMeasure_def]; exact measurePreserving_eval (fun _ : Fin n ↦ P) i
  have hmap_i : Measure.map (Function.eval i) (sampleMeasure P n) = P := heval.map_eq
  have hφ' : AEStronglyMeasurable φ (Measure.map (Function.eval i) (sampleMeasure P n)) := by
    rw [hmap_i]; exact hφ
  calc
    ∫ ω, φ (ω i) ∂(sampleMeasure P n) =
        ∫ ω₀, φ ω₀ ∂Measure.map (Function.eval i) (sampleMeasure P n) :=
      (integral_map heval.measurable.aemeasurable hφ').symm
    _ = ∫ ω₀, φ ω₀ ∂P := by rw [hmap_i]

private theorem event_I11_confidence {H X Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π : Measure X} [IsProbabilityMeasure π] {covar : Ω → X} (hcovar : Measurable covar)
    (hmap : Measure.map covar P = π) {κ : ℝ} {hK : KernelAssumption H π κ}
    {fStar : X → ℝ} {ν R : ℝ} (hS : SourceCondition H π hK fStar ν R)
    {n : ℕ} (hn : 0 < n) {δ α : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) :
    1 - δ / 4 ≤ (sampleMeasure P n).real {ω |
      ‖((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ)))
          ((empInclusionAdj H (sampleCovars covar ω) fStar -
            empCovOp H (sampleCovars covar ω) (popRidgeSol H π hK (hS.memLp_two.toLp fStar) α)) -
            (((inclusionOp H π hK)†) (hS.memLp_two.toLp fStar) -
              covOp H π hK (popRidgeSol H π hK (hS.memLp_two.toLp fStar) α)))‖ ≤
        (4 * κ * R * κ ^ (2 * ν)) * (Real.log (8 / δ) / (√α * (n : ℝ))) +
          (2 * √2 * R * κ ^ (2 * ν)) *
            √(effectiveDim H π hK α * Real.log (8 / δ) / (n : ℝ))} := by
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let S := (covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ))
  let fα := popRidgeSol H π hK (hS.memLp_two.toLp fStar) α
  let g : X → H := fun x ↦ S ((fStar x - fα x) • featureMap H x)
  let h : Ω → H := fun ω₀ ↦ g (covar ω₀)
  let ξ : Fin n → (Fin n → Ω) → H := fun i ω ↦ h (ω i)
  let m : H := ∫ x, g x ∂π
  have hS_norm : ‖S‖ ≤ (√α)⁻¹ := by
    dsimp only [S]
    simpa [Real.rpow_neg hα.le, Real.sqrt_eq_rpow] using
      norm_rpow_neg_add_smul_id_le (covOp_nonneg hK) hα (s := 1 / 2) (by norm_num)
  have hg_asm : AEStronglyMeasurable g π := by
    have hf_asm : AEStronglyMeasurable (fun x ↦ fStar x - fα x) π :=
      hS.memLp_two.aestronglyMeasurable.sub (hK.aestronglyMeasurable_apply fα)
    exact S.continuous.comp_aestronglyMeasurable
      (hf_asm.smul hK.aestronglyMeasurable_featureMap)
  have hh_asm : AEStronglyMeasurable h P :=
    (hmap ▸ hg_asm).comp_aemeasurable hcovar.aemeasurable
  have hh_aem : AEMeasurable h P := hh_asm.aemeasurable
  have heval (i : Fin n) : MeasurePreserving (Function.eval i) (sampleMeasure P n) P := by
    rw [sampleMeasure_def]
    exact measurePreserving_eval (fun _ : Fin n ↦ P) i
  have hξ_indep : iIndepFun ξ (sampleMeasure P n) := by
    rw [sampleMeasure_def]
    exact iIndepFun_pi (μ := fun _ : Fin n ↦ P) (X := fun _ ↦ h) (fun _ ↦ hh_aem)
  have hξ_meas (i : Fin n) : AEMeasurable (ξ i) (sampleMeasure P n) :=
    hh_aem.comp_quasiMeasurePreserving (heval i).quasiMeasurePreserving
  let M_diff : ℝ := 2 * R * κ ^ (2 * ν)
  have hM_diff_nn : 0 ≤ M_diff :=
    mul_nonneg (mul_nonneg zero_le_two hS.R_pos.le) (Real.rpow_nonneg hK.kappa_nonneg _)
  let L : ℝ := M_diff * κ / √α
  have hL_nn : 0 ≤ L := div_nonneg (mul_nonneg hM_diff_nn hK.kappa_nonneg) (Real.sqrt_nonneg _)
  have hg_bound : ∀ᵐ x ∂π, ‖g x‖ ≤ L := by
    filter_upwards [ae_abs_sub_popRidgeSol_le hS hα, hK.ae_norm_featureMap_le] with x hx1 hx2
    dsimp [g]
    calc
      ‖S ((fStar x - fα x) • featureMap H x)‖
          ≤ ‖S‖ * ‖(fStar x - fα x) • featureMap H x‖ := S.le_opNorm _
      _ = ‖S‖ * (|fStar x - fα x| * ‖featureMap H x‖) := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (√α)⁻¹ * (M_diff * κ) :=
          mul_le_mul hS_norm (mul_le_mul hx1 hx2 (norm_nonneg _) hM_diff_nn)
            (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity)
      _ = L := by dsimp [L]; ring
  have hg_int : Integrable g π := Integrable.of_bound hg_asm L hg_bound
  have hξ_bound (i : Fin n) : ∀ᵐ ω ∂(sampleMeasure P n), ‖ξ i ω‖ ≤ L := by
    have hh_bdd : ∀ᵐ ω₀ ∂P, ‖h ω₀‖ ≤ L := by
      have hg_bound' : ∀ᵐ x ∂P.map covar, ‖g x‖ ≤ L := by rwa [hmap]
      exact ae_of_ae_map hcovar.aemeasurable hg_bound'
    exact (heval i).quasiMeasurePreserving.ae hh_bdd
  have hξ_mean (i : Fin n) : ∫ ω, ξ i ω ∂(sampleMeasure P n) = m := by
    dsimp only [ξ, m]
    rw [integral_eval_sampleMeasure i hh_asm, ← hmap]
    exact (integral_map hcovar.aemeasurable (by rw [hmap]; exact hg_asm)).symm
  let Nα : ℝ := effectiveDim H π hK α
  have hNα_nn : 0 ≤ Nα := effectiveDim_nonneg hK hα
  let σ₁ : ℝ := M_diff * √Nα
  have hσ₁_nn : 0 ≤ σ₁ := mul_nonneg hM_diff_nn (Real.sqrt_nonneg _)
  have hσ₁_sq : σ₁ ^ 2 = M_diff ^ 2 * Nα := by dsimp [σ₁]; rw [mul_pow, Real.sq_sqrt hNα_nn]
  have hξ_sq (i : Fin n) : ∫ ω, ‖ξ i ω‖ ^ 2 ∂(sampleMeasure P n) ≤ σ₁ ^ 2 := by
    have h1 : ∫ ω, ‖ξ i ω‖ ^ 2 ∂(sampleMeasure P n) = ∫ x, ‖g x‖ ^ 2 ∂π := by
      have hh2 : AEStronglyMeasurable (fun ω₀ ↦ ‖h ω₀‖ ^ 2) P := hh_asm.norm.pow 2
      have hg2 : AEStronglyMeasurable (fun x ↦ ‖g x‖ ^ 2) π := hg_asm.norm.pow 2
      dsimp only [ξ]
      rw [integral_eval_sampleMeasure i hh2, ← hmap]
      exact (integral_map hcovar.aemeasurable (by rw [hmap]; exact hg2)).symm
    rw [h1, hσ₁_sq]
    have hg_sq_int : Integrable (fun x ↦ ‖g x‖ ^ 2) π :=
      Integrable.of_bound (hg_asm.norm.pow 2) (L ^ 2) (by
        filter_upwards [hg_bound] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
    have hSφ_sq_int : Integrable (fun x ↦ ‖S (featureMap H x)‖ ^ 2) π := by
      refine Integrable.of_bound
        ((S.continuous.comp_aestronglyMeasurable hK.aestronglyMeasurable_featureMap).norm.pow 2)
        ((‖S‖ * κ) ^ 2) ?_
      filter_upwards [hK.ae_norm_featureMap_le] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg S))) 2
    calc
      ∫ x, ‖g x‖ ^ 2 ∂π ≤ ∫ x, M_diff ^ 2 * ‖S (featureMap H x)‖ ^ 2 ∂π := by
        refine integral_mono_ae hg_sq_int (hSφ_sq_int.const_mul _) ?_
        filter_upwards [ae_abs_sub_popRidgeSol_le hS hα] with x hx
        dsimp [g]; rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _)
      _ = M_diff ^ 2 * ∫ x, ‖S (featureMap H x)‖ ^ 2 ∂π := integral_const_mul _ _
      _ = M_diff ^ 2 * Nα := by rw [← effectiveDim_eq_integral hK hα]
  have hbenn := hξ_indep.one_sub_le_measureReal_norm_average_sub_mean_le_bennett hn hξ_meas
    (δ := δ / 4) hξ_mean hξ_bound hξ_sq hL_nn hσ₁_nn (by linarith [hδ.1]) (by linarith [hδ.2])
  have hm_eq : m = S (((inclusionOp H π hK)†) (hS.memLp_two.toLp fStar) - covOp H π hK fα) := by
    dsimp [m, g]
    rw [S.integral_comp_comm, integral_sub_smul_featureMap_eq hK hS.memLp_two fα]
    refine Integrable.of_bound ((hS.memLp_two.aestronglyMeasurable.sub
      (hK.aestronglyMeasurable_apply fα)).smul hK.aestronglyMeasurable_featureMap) (M_diff * κ) ?_
    filter_upwards [ae_abs_sub_popRidgeSol_le hS hα, hK.ae_norm_featureMap_le] with x hx1 hx2
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hx1 hx2 (norm_nonneg _) hM_diff_nn
  have hsum_eq (ω : Fin n → Ω) :
      (n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m =
        S ((empInclusionAdj H (sampleCovars covar ω) fStar -
            empCovOp H (sampleCovars covar ω) fα) -
          (((inclusionOp H π hK)†) (hS.memLp_two.toLp fStar) - covOp H π hK fα)) := by
    rw [empInclusionAdj_sub_empCovOp_eq, map_sub, ← hm_eq, map_smul, map_sum]
    dsimp only [ξ, h, g]; simp_rw [sampleCovars_apply]
  have hbound_eq :
      2 * L * Real.log (2 / (δ / 4)) / (n : ℝ) +
          √(2 * σ₁ ^ 2 * Real.log (2 / (δ / 4)) / (n : ℝ)) =
        (4 * κ * R * κ ^ (2 * ν)) * (Real.log (8 / δ) / (√α * (n : ℝ))) +
          (2 * √2 * R * κ ^ (2 * ν)) * √(Nα * Real.log (8 / δ) / (n : ℝ)) := by
    rw [show 2 / (δ / 4) = 8 / δ by field_simp [hδ.1.ne']; ring, hσ₁_sq]
    have h1 : 2 * L * Real.log (8 / δ) / (n : ℝ) =
        (4 * κ * R * κ ^ (2 * ν)) * (Real.log (8 / δ) / (√α * (n : ℝ))) := by
      dsimp [L, M_diff]; ring
    have h2 : √(2 * (M_diff ^ 2 * Nα) * Real.log (8 / δ) / (n : ℝ)) =
        (2 * √2 * R * κ ^ (2 * ν)) * √(Nα * Real.log (8 / δ) / (n : ℝ)) := by
      rw [show 2 * (M_diff ^ 2 * Nα) * Real.log (8 / δ) / (n : ℝ) =
          (2 * M_diff ^ 2) * (Nα * Real.log (8 / δ) / (n : ℝ)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hM_diff_nn]
      dsimp [M_diff]; ring
    rw [h1, h2]
  refine hbenn.trans (measureReal_mono fun ω hω ↦ ?_)
  change ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ξ i ω) - m‖ ≤ _ at hω
  rwa [hsum_eq ω, hbound_eq] at hω

private theorem event_I12_confidence {H X Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π : Measure X} [IsProbabilityMeasure π] {covar : Ω → X} {ε : Ω → ℝ}
    {σ Q : ℝ} {q : ℕ} (hMom : MomentCondition P covar ε σ Q q)
    (hmap : Measure.map covar P = π) {κ : ℝ} (hK : KernelAssumption H π κ)
    {n : ℕ} (hn : 0 < n) {δ α : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) :
    1 - δ / 4 ≤ (sampleMeasure P n).real {ω |
      ‖((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ)))
          ((n : ℝ)⁻¹ • ∑ i : Fin n, ε (ω i) • featureMap H (covar (ω i)))‖ ≤
        max ((8 * fukNagaevC1 q * Q * κ ^ (q - 2)) ^ ((1 : ℝ) / (q : ℝ)))
            (σ / √(fukNagaevC2 q)) *
          (√(effectiveDim H π hK α) *
            capacityDependentEta q n δ α (effectiveDim H π hK α))} := by
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let S := (covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ))
  let v : X → H := fun x ↦ S (featureMap H x)
  let h : Ω → H := fun ω₀ ↦ ε ω₀ • v (covar ω₀)
  let ζ : Fin n → (Fin n → Ω) → H := fun i ω ↦ h (ω i)
  have hS_norm : ‖S‖ ≤ (√α)⁻¹ := by
    dsimp only [S]
    simpa [Real.rpow_neg hα.le, Real.sqrt_eq_rpow] using
      norm_rpow_neg_add_smul_id_le (covOp_nonneg hK) hα (s := 1 / 2) (by norm_num)
  have hv_asm : AEStronglyMeasurable v π :=
    S.continuous.comp_aestronglyMeasurable hK.aestronglyMeasurable_featureMap
  have hv_bdd : ∀ᵐ x ∂π, ‖v x‖ ≤ κ / √α := by
    filter_upwards [hK.ae_norm_featureMap_le] with x hx
    calc
      ‖v x‖ ≤ ‖S‖ * ‖featureMap H x‖ := S.le_opNorm _
      _ ≤ (√α)⁻¹ * κ := mul_le_mul hS_norm hx (norm_nonneg _) (by positivity)
      _ = κ / √α := by ring
  have hh_asm : AEStronglyMeasurable h P := aestronglyMeasurable_noise_smul hMom hmap hv_asm
  have hh_aem : AEMeasurable h P := hh_asm.aemeasurable
  have hh_mem : MemLp h q P := memLp_noise_smul hMom hmap hv_asm hv_bdd
  have hh_mean : ∫ ω₀, h ω₀ ∂P = 0 := integral_noise_smul_eq_zero hMom hmap hv_asm hv_bdd
  have heval (i : Fin n) : MeasurePreserving (Function.eval i) (sampleMeasure P n) P := by
    rw [sampleMeasure_def]
    exact measurePreserving_eval (fun _ : Fin n ↦ P) i
  have hζ_indep : iIndepFun ζ (sampleMeasure P n) := by
    rw [sampleMeasure_def]
    exact iIndepFun_pi (μ := fun _ : Fin n ↦ P) (X := fun _ ↦ h) (fun _ ↦ hh_aem)
  have hζ_meas (i : Fin n) : AEMeasurable (ζ i) (sampleMeasure P n) :=
    hh_aem.comp_quasiMeasurePreserving (heval i).quasiMeasurePreserving
  have hζ_mem (i : Fin n) : MemLp (ζ i) q (sampleMeasure P n) :=
    hh_mem.comp_measurePreserving (heval i)
  have hζ_mean (i : Fin n) : ∫ ω, ζ i ω ∂(sampleMeasure P n) = 0 := by
    dsimp only [ζ]
    rw [integral_eval_sampleMeasure i hh_asm, hh_mean]
  let Nα : ℝ := effectiveDim H π hK α
  have hNα_nn : 0 ≤ Nα := effectiveDim_nonneg hK hα
  have hNα_eq : Nα = ∫ x, ‖v x‖ ^ 2 ∂π := effectiveDim_eq_integral hK hα
  let σ₂ : ℝ := σ * √Nα
  have hσ₂_nn : 0 ≤ σ₂ := mul_nonneg hMom.sigma_pos.le (Real.sqrt_nonneg _)
  have hσ₂_sq : σ₂ ^ 2 = σ ^ 2 * Nα := by dsimp [σ₂]; rw [mul_pow, Real.sq_sqrt hNα_nn]
  have hζ_sq (i : Fin n) : ∫ ω, ‖ζ i ω‖ ^ 2 ∂(sampleMeasure P n) ≤ σ₂ ^ 2 := by
    have hh2 : AEStronglyMeasurable (fun ω₀ ↦ ‖h ω₀‖ ^ 2) P := hh_asm.norm.pow 2
    dsimp only [ζ]
    rw [integral_eval_sampleMeasure i hh2, hσ₂_sq, hNα_eq]
    exact integral_norm_noise_smul_sq_le hMom hmap hv_asm hv_bdd
  let Q₂ : ℝ := Q * (κ / √α) ^ (q - 2) * Nα
  have hQ₂_nn : 0 ≤ Q₂ := mul_nonneg (mul_nonneg hMom.Q_pos.le (pow_nonneg
    (div_nonneg hK.kappa_nonneg (Real.sqrt_nonneg _)) _)) hNα_nn
  have hζ_q (i : Fin n) : ∫ ω, ‖ζ i ω‖ ^ q ∂(sampleMeasure P n) ≤ Q₂ := by
    have hv2_int : Integrable (fun x ↦ ‖v x‖ ^ 2) π :=
      Integrable.of_bound (hv_asm.norm.pow 2) ((κ / √α) ^ 2) (by
        filter_upwards [hv_bdd] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
    have hvq_int : Integrable (fun x ↦ ‖v x‖ ^ q) π :=
      Integrable.of_bound (hv_asm.norm.pow q) ((κ / √α) ^ q) (by
        filter_upwards [hv_bdd] with x hx
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hx q)
    have hv_pow_le : ∫ x, ‖v x‖ ^ q ∂π ≤ (κ / √α) ^ (q - 2) * Nα := by
      rw [hNα_eq, ← integral_const_mul]
      refine integral_mono_ae hvq_int (hv2_int.const_mul _) ?_
      filter_upwards [hv_bdd] with x hx
      conv_lhs => rw [show q = (q - 2) + 2 by have := hMom.three_le_q; omega, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx _) (sq_nonneg _)
    calc
      ∫ ω, ‖ζ i ω‖ ^ q ∂(sampleMeasure P n) = ∫ ω₀, ‖h ω₀‖ ^ q ∂P :=
        integral_eval_sampleMeasure i (hh_asm.norm.pow q)
      _ ≤ Q * ∫ x, ‖v x‖ ^ q ∂π := integral_norm_noise_smul_pow_le hMom hmap hv_asm hv_bdd
      _ ≤ Q * ((κ / √α) ^ (q - 2) * Nα) := mul_le_mul_of_nonneg_left hv_pow_le hMom.Q_pos.le
      _ = Q₂ := by ring
  have hfn := hilbert_fukNagaev_confidence_of_nonneg hn hMom.three_le_q hζ_indep hζ_meas hζ_mem
    hζ_mean hσ₂_nn hQ₂_nn (δ := δ / 4) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ hζ_sq hζ_q
  have hsum_eq (ω : Fin n → Ω) :
      (n : ℝ)⁻¹ • ∑ i : Fin n, ζ i ω =
        S ((n : ℝ)⁻¹ • ∑ i : Fin n, ε (ω i) • featureMap H (covar (ω i))) := by
    rw [map_smul, map_sum]
    exact congrArg ((n : ℝ)⁻¹ • ·)
      (Finset.sum_congr rfl fun i _ ↦ by dsimp [ζ, h, v]; rw [map_smul])
  let C12 : ℝ :=
    max ((8 * fukNagaevC1 q * Q * κ ^ (q - 2)) ^ ((1 : ℝ) / (q : ℝ))) (σ / √(fukNagaevC2 q))
  have hC12_nn : 0 ≤ C12 :=
    le_max_of_le_right (div_nonneg hMom.sigma_pos.le (Real.sqrt_nonneg _))
  have hlog_eq : Real.log (2 * fukNagaevC1 q / (δ / 4)) = Real.log (8 * fukNagaevC1 q / δ) := by
    congr 1; field_simp [hδ.1.ne']; ring
  have htau_le :
      max ((2 * fukNagaevC1 q * Q₂ / ((δ / 4) * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)))
          (σ₂ * √(Real.log (2 * fukNagaevC1 q / (δ / 4)) / (fukNagaevC2 q * (n : ℝ)))) ≤
        C12 * (√Nα * capacityDependentEta q n δ α Nα) := by
    rw [capacityDependentEta_def]
    rcases hNα_nn.eq_or_lt with hN0 | hN_pos
    · have hQ₂0 : Q₂ = 0 := by dsimp [Q₂]; rw [← hN0, mul_zero]
      have hσ₂0 : σ₂ = 0 := by dsimp [σ₂]; rw [← hN0, Real.sqrt_zero, mul_zero]
      have hq_inv_ne : ((q : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by
        exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hMom.three_le_q).ne')
      rw [← hN0, hQ₂0, hσ₂0]
      simp [Real.zero_rpow hq_inv_ne]
    · have hq_pos : (0 : ℝ) < (q : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hMom.three_le_q)
      have hsubg_le :
          σ₂ * √(Real.log (2 * fukNagaevC1 q / (δ / 4)) / (fukNagaevC2 q * (n : ℝ))) ≤
            C12 * (√Nα * √(Real.log (8 * fukNagaevC1 q / δ) / (n : ℝ))) := by
        rw [hlog_eq]
        have hrew :
            σ₂ * √(Real.log (8 * fukNagaevC1 q / δ) / (fukNagaevC2 q * (n : ℝ))) =
              (σ / √(fukNagaevC2 q)) * (√Nα * √(Real.log (8 * fukNagaevC1 q / δ) / (n : ℝ))) := by
          dsimp [σ₂]
          rw [show Real.log (8 * fukNagaevC1 q / δ) / (fukNagaevC2 q * (n : ℝ)) =
              (fukNagaevC2 q)⁻¹ * (Real.log (8 * fukNagaevC1 q / δ) / (n : ℝ)) by ring,
            Real.sqrt_mul (inv_nonneg.mpr (fukNagaevC2_pos q).le), Real.sqrt_inv]
          ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hpoly_le :
          (2 * fukNagaevC1 q * Q₂ / ((δ / 4) * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) ≤
            C12 * (√Nα * ((1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) *
              (1 / (α * Nα)) ^ (((q : ℝ) - 2) / (2 * (q : ℝ))))) := by
        have hc1_nn : 0 ≤ fukNagaevC1 q := zero_le_one.trans (one_le_fukNagaevC1 q)
        have hA_nn : 0 ≤ 8 * fukNagaevC1 q * Q * κ ^ (q - 2) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc1_nn) hMom.Q_pos.le)
            (pow_nonneg hK.kappa_nonneg _)
        have hB_nn : 0 ≤ 1 / (δ * (n : ℝ) ^ (q - 1)) :=
          div_nonneg zero_le_one (mul_nonneg hδ.1.le (pow_nonneg (Nat.cast_nonneg n) _))
        have hinv_alpha_nn : 0 ≤ 1 / α := div_nonneg zero_le_one hα.le
        have hC_nn : 0 ≤ (1 / α) ^ (((q : ℝ) - 2) / 2) := Real.rpow_nonneg hinv_alpha_nn _
        have hfrac_rew :
            2 * fukNagaevC1 q * Q₂ / ((δ / 4) * (n : ℝ) ^ (q - 1)) =
              (8 * fukNagaevC1 q * Q * κ ^ (q - 2)) * (1 / (δ * (n : ℝ) ^ (q - 1))) *
                ((1 / α) ^ (((q : ℝ) - 2) / 2) * Nα) := by
          dsimp [Q₂]
          have hpow_alpha : (κ / √α) ^ (q - 2) = κ ^ (q - 2) * (1 / α) ^ (((q : ℝ) - 2) / 2) := by
            rw [div_pow, div_eq_mul_inv]
            congr 1
            rw [one_div α, Real.inv_rpow hα.le, ← Real.rpow_neg hα.le, ← inv_pow,
              Real.sqrt_eq_rpow, ← Real.rpow_neg hα.le, ← Real.rpow_natCast (α ^ _),
              ← Real.rpow_mul hα.le]
            congr 1
            have hq2 : 2 ≤ q := le_trans (by decide : 2 ≤ 3) hMom.three_le_q
            rw [Nat.cast_sub hq2, Nat.cast_ofNat]; ring
          rw [hpow_alpha]
          field_simp [hδ.1.ne']
          ring
        rw [hfrac_rew,
          Real.mul_rpow (mul_nonneg hA_nn hB_nn) (mul_nonneg hC_nn hN_pos.le),
          Real.mul_rpow hA_nn hB_nn,
          Real.mul_rpow hC_nn hN_pos.le]
        have hN_split : Nα ^ ((1 : ℝ) / (q : ℝ)) =
            √Nα * (1 / Nα) ^ (((q : ℝ) - 2) / (2 * (q : ℝ))) := by
          rw [Real.sqrt_eq_rpow, one_div Nα, Real.inv_rpow hN_pos.le,
            ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
          congr 1
          field_simp [hq_pos.ne']
          ring
        have hα_exp :
            ((1 / α) ^ (((q : ℝ) - 2) / 2)) ^ ((1 : ℝ) / (q : ℝ)) =
              (1 / α) ^ (((q : ℝ) - 2) / (2 * (q : ℝ))) := by
          rw [← Real.rpow_mul hinv_alpha_nn]
          congr 1; ring
        have hαN_prod :
            (1 / α) ^ (((q : ℝ) - 2) / (2 * (q : ℝ))) *
                (1 / Nα) ^ (((q : ℝ) - 2) / (2 * (q : ℝ))) =
              (1 / (α * Nα)) ^ (((q : ℝ) - 2) / (2 * (q : ℝ))) := by
          rw [← Real.mul_rpow hinv_alpha_nn (div_nonneg zero_le_one hN_pos.le),
            one_div_mul_one_div]
        rw [hN_split, hα_exp]
        have hrew2 :
            (8 * fukNagaevC1 q * Q * κ ^ (q - 2)) ^ ((1 : ℝ) / (q : ℝ)) *
                (1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) *
                ((1 / α) ^ (((q : ℝ) - 2) / (2 * (q : ℝ))) *
                  (√Nα * (1 / Nα) ^ (((q : ℝ) - 2) / (2 * (q : ℝ))))) =
              (8 * fukNagaevC1 q * Q * κ ^ (q - 2)) ^ ((1 : ℝ) / (q : ℝ)) *
                (√Nα * ((1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) *
                  (1 / (α * Nα)) ^ (((q : ℝ) - 2) / (2 * (q : ℝ))))) := by
          rw [← hαN_prod]; ring
        rw [hrew2]
        have hrhs_nn : 0 ≤ √Nα * ((1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) *
            (1 / (α * Nα)) ^ (((q : ℝ) - 2) / (2 * (q : ℝ)))) :=
          mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.rpow_nonneg hB_nn _)
            (Real.rpow_nonneg (div_nonneg zero_le_one (mul_nonneg hα.le hN_pos.le)) _))
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs_nn
      rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_max_of_nonneg _ _ hC12_nn]
      exact max_le_max hpoly_le hsubg_le
  refine hfn.trans (measureReal_mono fun ω hω ↦ ?_)
  change ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ζ i ω‖ ≤ _ at hω
  rw [hsum_eq ω] at hω
  exact hω.trans htau_le

private theorem aestronglyMeasurable_avg_eval {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {φ : Ω → E} (hφ : AEStronglyMeasurable φ P) :
    AEStronglyMeasurable (fun ω : Fin n → Ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, φ (ω i))
      (sampleMeasure P n) := by
  have hterm (i : Fin n) : AEStronglyMeasurable (fun ω : Fin n → Ω ↦ φ (ω i))
      (sampleMeasure P n) := by
    have heval : MeasurePreserving (Function.eval i) (sampleMeasure P n) P := by
      rw [sampleMeasure_def]; exact measurePreserving_eval (fun _ : Fin n ↦ P) i
    exact hφ.comp_quasiMeasurePreserving heval.quasiMeasurePreserving
  exact ((Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ hterm i).congr
    (Filter.Eventually.of_forall fun ω ↦ Finset.sum_apply ω Finset.univ _)).const_smul _

/-- Parametric core excess-risk confidence bound conditional on empirical inverse-product
concentration `‖(Ĉ_π + α I)^{-1} (C_π + α I)‖ ≤ M_inv`. -/
theorem capacityDependent_excess_risk_bound_of_inv_prod {H X Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [RKHS ℝ H X ℝ] [MeasurableSpace X] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : Measure X} [IsProbabilityMeasure π]
    {covar : Ω → X} {ε : Ω → ℝ} {κ σ Q ν R : ℝ} {q : ℕ}
    {hK : KernelAssumption H π κ}
    (hMom : MomentCondition P covar ε σ Q q)
    {fStar : X → ℝ} (hS : SourceCondition H π hK fStar ν R)
    (hmap : Measure.map covar P = π) {M_inv : ℝ} (hM : 1 ≤ M_inv)
    {n : ℕ} (hn : 0 < n) {δ α : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (h_inv : 1 - δ / 4 ≤ (sampleMeasure π n).real {xs : Fin n → X |
      ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
          (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ M_inv}) :
    1 - δ ≤ (sampleMeasure P n).real {ω |
      ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
          (sampleResponses covar fStar ε ω) α) - hS.memLp_two.toLp fStar‖ ≤
        capacityDependentConst M_inv κ ν R σ Q q *
          (α ^ min ν 1 + Real.log (8 / δ) / (√α * (n : ℝ)) +
            √(effectiveDim H π hK α * Real.log (8 / δ) / (n : ℝ)) +
            √(effectiveDim H π hK α) *
              capacityDependentEta q n δ α (effectiveDim H π hK α))} := by
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let S := (covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ))
  let fStarLp := hS.memLp_two.toLp fStar
  let fα := popRidgeSol H π hK fStarLp α
  let S_inv : Set (Fin n → X) := {xs |
    ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
        (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ M_inv}
  let E₁ : Set (Fin n → Ω) := sampleCovars covar ⁻¹' S_inv
  have hE₁ : 1 - δ / 4 ≤ (sampleMeasure P n).real E₁ :=
    le_measureReal_preimage_sampleCovars hMom.measurable_covar hmap
      (nullMeasurableSet_empCovOp_inv_prod_le hK hα _ M_inv) h_inv
  let τ₁ : ℝ :=
    (4 * κ * R * κ ^ (2 * ν)) * (Real.log (8 / δ) / (√α * (n : ℝ))) +
      (2 * √2 * R * κ ^ (2 * ν)) * √(effectiveDim H π hK α * Real.log (8 / δ) / (n : ℝ))
  let F₁ : (Fin n → Ω) → H := fun ω ↦
    S ((empInclusionAdj H (sampleCovars covar ω) fStar - empCovOp H (sampleCovars covar ω) fα) -
      (((inclusionOp H π hK)†) fStarLp - covOp H π hK fα))
  let E₂ : Set (Fin n → Ω) := {ω | ‖F₁ ω‖ ≤ τ₁}
  have hE₂ : 1 - δ / 4 ≤ (sampleMeasure P n).real E₂ :=
    event_I11_confidence hMom.measurable_covar hmap hS hn hδ hα
  let τ₂ : ℝ :=
    max ((8 * fukNagaevC1 q * Q * κ ^ (q - 2)) ^ ((1 : ℝ) / (q : ℝ))) (σ / √(fukNagaevC2 q)) *
      (√(effectiveDim H π hK α) * capacityDependentEta q n δ α (effectiveDim H π hK α))
  let F₂ : (Fin n → Ω) → H := fun ω ↦
    S ((n : ℝ)⁻¹ • ∑ i : Fin n, ε (ω i) • featureMap H (covar (ω i)))
  let E₃ : Set (Fin n → Ω) := {ω | ‖F₂ ω‖ ≤ τ₂}
  have hE₃ : 1 - δ / 4 ≤ (sampleMeasure P n).real E₃ :=
    event_I12_confidence hMom hmap hK hn hδ hα
  have hF₁_asm : AEStronglyMeasurable F₁ (sampleMeasure P n) := by
    have h1 : AEStronglyMeasurable (fun x ↦ (fStar x - fα x) • featureMap H x) π :=
      (hS.memLp_two.aestronglyMeasurable.sub (hK.aestronglyMeasurable_apply fα)).smul
        hK.aestronglyMeasurable_featureMap
    have hsum := aestronglyMeasurable_avg_eval (n := n)
      ((hmap ▸ h1).comp_aemeasurable hMom.measurable_covar.aemeasurable)
    have hF₁_eq : F₁ = fun ω ↦ S (((n : ℝ)⁻¹ • ∑ i : Fin n,
        (fStar (covar (ω i)) - fα (covar (ω i))) • featureMap H (covar (ω i))) -
        (((inclusionOp H π hK)†) fStarLp - covOp H π hK fα)) := by
      funext ω; dsimp [F₁]; rw [empInclusionAdj_sub_empCovOp_eq]; simp_rw [sampleCovars_apply]
    rw [hF₁_eq]
    exact S.continuous.comp_aestronglyMeasurable (hsum.sub aestronglyMeasurable_const)
  have hF₂_asm : AEStronglyMeasurable F₂ (sampleMeasure P n) :=
    S.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_avg_eval (n := n)
      (aestronglyMeasurable_noise_smul hMom hmap hK.aestronglyMeasurable_featureMap))
  have hinter := one_sub_le_measureReal_inter_three (nullMeasurableSet_norm_le hF₁_asm τ₁)
    (nullMeasurableSet_norm_le hF₂_asm τ₂) hE₁ hE₂ hE₃
  have hδ_le : 1 - δ ≤ 1 - (δ / 4 + δ / 4 + δ / 4) := by linarith [hδ.1]
  refine (hδ_le.trans hinter).trans (measureReal_mono fun ω ⟨⟨hω1, hω2⟩, hω3⟩ ↦ ?_)
  change ‖((empCovOp H (sampleCovars covar ω) + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
      (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ M_inv at hω1
  change ‖F₁ ω‖ ≤ τ₁ at hω2
  change ‖F₂ ω‖ ≤ τ₂ at hω3
  let xs := sampleCovars covar ω
  let ys := sampleResponses covar fStar ε ω
  let fhat := empRidgeSol H xs ys α
  have hM_nn : 0 ≤ M_inv := zero_le_one.trans hM
  have hys : ∀ i, ys i = fStar (xs i) + ε (ω i) := by
    intro i; dsimp only [ys, xs]; rw [sampleResponses_apply, sampleCovars_apply]
  have hsplit_eq := empRidgeSol_sub_popRidgeSol_eq_split hK fStarLp xs ys hα
  have hinc_split : inclusionOp H π hK (fhat - fα) =
      inclusionOp H π hK (((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ))
          (empRhs H xs ys - empCovOp H xs fα)) -
        inclusionOp H π hK (((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ))
          (α • fα)) := by
    rw [show fhat - fα =
        ((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ))
            (empRhs H xs ys - empCovOp H xs fα) -
          α • ((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) fα from hsplit_eq,
      map_sub, ← map_smul, map_sub]
  have hI13_bound :
      ‖S (((inclusionOp H π hK)†) fStarLp - covOp H π hK fα)‖ ≤
        R * qualFactor κ ν * α ^ min ν 1 := by
    rw [adjoint_inclusionOp_sub_covOp_popRidgeSol_eq hK fStarLp hα, map_smul]
    exact norm_regCovOp_inv_sqrt_smul_popRidgeSol_le hS hα
  have hI2_bound :
      ‖inclusionOp H π hK (((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ))
          (α • fα))‖ ≤
        M_inv * (R * qualFactor κ ν * α ^ min ν 1) := by
    refine (norm_inclusionOp_regInv_le hK xs hα hM_nn hω1 (α • fα)).trans ?_
    rw [map_smul]
    exact mul_le_mul_of_nonneg_left (norm_regCovOp_inv_sqrt_smul_popRidgeSol_le hS hα) hM_nn
  have hS_rhs_eq :
      S (empRhs H xs ys - empCovOp H xs fα) =
        F₁ ω + F₂ ω + S (((inclusionOp H π hK)†) fStarLp - covOp H π hK fα) := by
    have hrhs : empRhs H xs ys - empCovOp H xs fα =
        ((empInclusionAdj H xs fStar - empCovOp H xs fα) -
            (((inclusionOp H π hK)†) fStarLp - covOp H π hK fα)) +
          ((n : ℝ)⁻¹ • ∑ i : Fin n, ε (ω i) • featureMap H (xs i)) +
          (((inclusionOp H π hK)†) fStarLp - covOp H π hK fα) := by
      rw [empRhs_decomp H xs ys (fun i ↦ ε (ω i)) fStar hys]
      abel
    rw [hrhs, map_add, map_add]
    dsimp only [F₁, F₂, xs]
    simp_rw [sampleCovars_apply]
  have hI1_bound :
      ‖inclusionOp H π hK (((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ))
          (empRhs H xs ys - empCovOp H xs fα))‖ ≤
        M_inv * (τ₁ + τ₂ + R * qualFactor κ ν * α ^ min ν 1) := by
    refine (norm_inclusionOp_regInv_le hK xs hα hM_nn hω1 _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM_nn
    rw [hS_rhs_eq]
    linarith [norm_add_le (F₁ ω + F₂ ω) (S (((inclusionOp H π hK)†) fStarLp - covOp H π hK fα)),
      norm_add_le (F₁ ω) (F₂ ω), hω2, hω3, hI13_bound]
  have hvar_bound : ‖inclusionOp H π hK (fhat - fα)‖ ≤
      M_inv * (τ₁ + τ₂ + R * qualFactor κ ν * α ^ min ν 1) +
        M_inv * (R * qualFactor κ ν * α ^ min ν 1) :=
    hinc_split ▸ (norm_sub_le _ _).trans (add_le_add hI1_bound hI2_bound)
  have htot : ‖inclusionOp H π hK fhat - fStarLp‖ ≤
      (2 * M_inv + 1) * R * qualFactor κ ν * α ^ min ν 1 + M_inv * τ₁ + M_inv * τ₂ := by
    rw [show inclusionOp H π hK fhat - fStarLp =
      inclusionOp H π hK (fhat - fα) + (inclusionOp H π hK fα - fStarLp) by rw [map_sub]; abel]
    linarith [norm_add_le (inclusionOp H π hK (fhat - fα)) (inclusionOp H π hK fα - fStarLp),
      hvar_bound, norm_inclusionOp_popRidgeSol_sub_le hS hα]
  let c := capacityDependentConst M_inv κ ν R σ Q q
  have hlog8 : 0 ≤ Real.log (8 / δ) :=
    (Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])).le
  have ht1 : (2 * M_inv + 1) * R * qualFactor κ ν * α ^ min ν 1 ≤ c * α ^ min ν 1 :=
    mul_le_mul_of_nonneg_right
      (by dsimp [c]; rw [capacityDependentConst_def]; exact le_max_left _ _)
      (Real.rpow_nonneg hα.le _)
  have ht2 : M_inv * ((4 * κ * R * κ ^ (2 * ν)) * (Real.log (8 / δ) / (√α * (n : ℝ)))) ≤
      c * (Real.log (8 / δ) / (√α * (n : ℝ))) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by dsimp [c]; rw [capacityDependentConst_def]; exact le_max_of_le_right (le_max_left _ _))
      (div_nonneg hlog8 (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))
  have ht3 : M_inv * ((2 * √2 * R * κ ^ (2 * ν)) *
        √(effectiveDim H π hK α * Real.log (8 / δ) / (n : ℝ))) ≤
      c * √(effectiveDim H π hK α * Real.log (8 / δ) / (n : ℝ)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      dsimp [c]; rw [capacityDependentConst_def]
      exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) (Real.sqrt_nonneg _)
  have ht4 : M_inv * τ₂ ≤
      c * (√(effectiveDim H π hK α) * capacityDependentEta q n δ α (effectiveDim H π hK α)) := by
    dsimp [τ₂]; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      dsimp [c]; rw [capacityDependentConst_def]
      exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
      (mul_nonneg (Real.sqrt_nonneg _) (capacityDependentEta_nonneg q n δ α _))
  dsimp [τ₁] at htot; exact htot.trans (by linarith [ht1, ht2, ht3, ht4])

/-- Capacity-dependent excess-risk confidence bound under polynomial eigenvalue decay and the
effective-dimension regularization threshold. -/
theorem capacityDependent_excess_risk_bound {H X Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [RKHS ℝ H X ℝ] [MeasurableSpace X] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : Measure X} [IsProbabilityMeasure π]
    {covar : Ω → X} {ε : Ω → ℝ} {κ σ Q ν R D p : ℝ} {q : ℕ}
    {hK : KernelAssumption H π κ}
    (hMom : MomentCondition P covar ε σ Q q)
    {fStar : X → ℝ} (hS : SourceCondition H π hK fStar ν R)
    (hEVD : EigenvalueDecay H π hK D p) (hmap : Measure.map covar P = π) :
    ∃ c > 0, ∀ {n : ℕ} {δ α : ℝ}, 0 < n → δ ∈ Set.Ioo (0 : ℝ) 1 → 0 < α →
      Real.log (2 / δ) * (2 * κ ^ 2 / ((n : ℝ) * α) +
        2 * √(evdEffDimConst D p) * κ / (√(n : ℝ) * α ^ ((1 + p) / 2))) ≤ 1 →
      1 - δ ≤ (sampleMeasure P n).real {ω |
        ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
            (sampleResponses covar fStar ε ω) α) - hS.memLp_two.toLp fStar‖ ≤
          c * (α ^ min ν 1 + Real.log (8 / δ) / (√α * (n : ℝ)) +
            √(effectiveDim H π hK α * Real.log (8 / δ) / (n : ℝ)) +
            √(effectiveDim H π hK α) *
              capacityDependentEta q n δ α (effectiveDim H π hK α))} := by
  refine ⟨capacityDependentConst 20 κ ν R σ Q q,
    capacityDependentConst_pos (by norm_num) κ ν hS.R_pos σ Q q, ?_⟩
  intro n δ α hn hδ hα hcond
  exact capacityDependent_excess_risk_bound_of_inv_prod hMom hS hmap (by norm_num) hn hδ hα
    (empCovOp_inv_prod_le_twenty_of_evd_quarter hEVD hn hδ hα hcond)

end CoreAndProp43

/-! ### 3. Minimax Optimal Convergence Rates -/

section ConvergenceRates

private theorem exists_nat_rpow_ge_const {e C : ℝ} (he : 0 < e) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, C ≤ (n : ℝ) ^ e := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp ht C)
  exact ⟨max N 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1),
    fun n hn ↦ hN n ((le_max_left N 1).trans hn)⟩

private theorem exists_nat_rpow_neg_mul_le_one {e C : ℝ} (he : 0 < e) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, C * (n : ℝ) ^ (-e) ≤ 1 := by
  have ht : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-e)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds one_pos))
  exact ⟨max N 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1),
    fun n hn ↦ (hN n ((le_max_left N 1).trans hn)).le⟩

/-- Minimax optimal capacity-dependent convergence rates under heavy-tailed polynomial moment
noise, Hölder source smoothness `ν ≥ 1/2`, and polynomial eigenvalue decay (`p ∈ (0, 1)`),
uniformly across all `ν ≥ 1/2` including the boundary `ν = 1/2`. -/
theorem capacityDependent_convergence_rates {H X Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [RKHS ℝ H X ℝ] [MeasurableSpace X] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : Measure X} [IsProbabilityMeasure π]
    {covar : Ω → X} {ε : Ω → ℝ} {κ σ Q ν R D p : ℝ} {q : ℕ}
    {hK : KernelAssumption H π κ}
    (hMom : MomentCondition P covar ε σ Q q)
    {fStar : X → ℝ} (hS : SourceCondition H π hK fStar ν R)
    (hEVD : EigenvalueDecay H π hK D p) (hmap : Measure.map covar P = π) :
    ∃ c > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
      1 - δ ≤ (sampleMeasure P n).real {ω |
        ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
            (sampleResponses covar fStar ε ω) (capacityDependentAlpha ν p q n δ)) -
          hS.memLp_two.toLp fStar‖ ≤
          c * (Real.log (8 * fukNagaevC1 q / δ) / (n : ℝ)) ^
            (min ν 1 / (2 * min ν 1 + p))} := by
  let m : ℝ := min ν 1
  have hm_half : (1 / 2 : ℝ) ≤ m := le_min hS.nu_ge_half (by norm_num)
  let r : ℝ := 2 * m + p
  have hr_gt1 : 1 < r := by dsimp [r]; linarith [hEVD.p_pos]
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hr_ne : 2 * m + p ≠ 0 := hr_pos.ne'
  let Dtilde : ℝ := evdEffDimConst D p
  have hDtilde : 0 < Dtilde := evdEffDimConst_pos hEVD.D_pos hEVD.p_mem_Ioo
  let M_inv : ℝ := 2 * (1 + (1 + √(2 * κ ^ 2 * Dtilde)) ^ 2)
  have hM_inv : 1 ≤ M_inv := by linarith [sq_nonneg (1 + √(2 * κ ^ 2 * Dtilde))]
  let c₀ : ℝ := capacityDependentConst M_inv κ ν R σ Q q
  let c_fac : ℝ := 2 + √Dtilde + max 1 (√Dtilde)
  have hc₀_pos : 0 < c₀ := capacityDependentConst_pos hM_inv κ ν hS.R_pos σ Q q
  have hc_fac_pos : 0 < c_fac := by
    linarith [le_max_left (1 : ℝ) (√Dtilde), Real.sqrt_nonneg Dtilde]
  refine ⟨c₀ * c_fac, mul_pos hc₀_pos hc_fac_pos, fun δ hδ ↦ ?_⟩
  let L : ℝ := Real.log (8 * fukNagaevC1 q / δ)
  have hL_gt1 : 1 < L := by
    have h8 : (8 : ℝ) < 8 * fukNagaevC1 q / δ := by
      rw [lt_div_iff₀ hδ.1]; nlinarith [one_le_fukNagaevC1 q, hδ.2]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      ((lt_trans (by linarith [Real.exp_one_lt_d9]) h8))
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hlog8_pos : 0 < Real.log (8 / δ) :=
    Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  have hlog8_le_L : Real.log (8 / δ) ≤ L := Real.log_le_log (div_pos (by norm_num) hδ.1)
    (div_le_div_of_nonneg_right (by linarith [one_le_fukNagaevC1 q]) hδ.1.le)
  obtain ⟨n₁, _, hn₁⟩ := exists_nat_rpow_ge_const (e := 1 - 1 / r)
    (C := 2 * κ ^ 2 * Real.log (8 / δ) / L ^ (1 / r))
    (sub_pos.mpr ((div_lt_one hr_pos).mpr hr_gt1))
  obtain ⟨n₂, _, hn₂⟩ := exists_nat_rpow_ge_const
    (e := if m = 1 / 2 then 1 else (2 * m - 1) / r) (C := L ^ (1 - (1 + p) / r))
    (by split_ifs with hm; exacts [one_pos,
      div_pos (by linarith [lt_of_le_of_ne hm_half (Ne.symm hm)]) hr_pos])
  have hq3 : 3 ≤ q := hMom.three_le_q
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hq3)
  let ε_exp : ℝ := ((q : ℝ) - 2) * (2 * m + 2 * p - 1) / (2 * (q : ℝ) * r)
  have hq3' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hε_exp : 0 < ε_exp :=
    div_pos (mul_pos (by linarith) (by linarith [hEVD.p_pos])) (by positivity)
  let C_poly : ℝ := (Dtilde / δ) ^ ((1 : ℝ) / (q : ℝ)) *
    L ^ (-(((q : ℝ) - 2 + 2 * p) / (2 * (q : ℝ) * r)) - m / r)
  obtain ⟨n₄, _, hn₄⟩ := exists_nat_rpow_neg_mul_le_one (C := C_poly) hε_exp
  let n₀ : ℕ := max n₁ (max n₂ (max (Nat.ceil L + 1) n₄))
  refine ⟨n₀, fun n hn₀ hn_pos ↦ ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn₀
  have hn2 : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn₀
  have hL_le_n : L ≤ (n : ℝ) := (Nat.le_ceil L).trans (by
    exact_mod_cast (show Nat.ceil L ≤ n by
      have := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn₀
      omega))
  have hn4 : n₄ ≤ n :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn₀
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let α : ℝ := capacityDependentAlpha ν p q n δ
  have hα_pos : 0 < α := capacityDependentAlpha_pos ν p q hn_pos hδ
  have hα_eq : α = (L / (n : ℝ)) ^ (1 / r) := rfl
  have hα_le_one : L / (n : ℝ) ≤ 1 := (div_le_one hn_real).mpr hL_le_n
  have hnα_eq : (n : ℝ) * α = L ^ (1 / r) * (n : ℝ) ^ (1 - 1 / r) := by
    rw [hα_eq, Real.div_rpow hL_pos.le hn_real.le, div_eq_mul_inv, ← Real.rpow_neg hn_real.le,
      mul_left_comm]
    conv_lhs => rhs; lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_real, ← sub_eq_add_neg]
  have htermA_le : 2 * κ ^ 2 * Real.log (8 / δ) / ((n : ℝ) * α) ≤ 1 := by
    rw [hnα_eq, div_le_one (mul_pos (Real.rpow_pos_of_pos hL_pos _)
      (Real.rpow_pos_of_pos hn_real _))]
    have h := hn₁ n hn1
    rwa [div_le_iff₀ (Real.rpow_pos_of_pos hL_pos _), mul_comm _ (L ^ (1 / r))] at h
  have hnαp_eq : (n : ℝ) * α ^ (1 + p) = L ^ ((1 + p) / r) * (n : ℝ) ^ ((2 * m - 1) / r) := by
    rw [hα_eq, ← Real.rpow_mul (div_nonneg hL_pos.le hn_real.le),
      Real.div_rpow hL_pos.le hn_real.le, div_eq_mul_inv, ← Real.rpow_neg hn_real.le,
      show 1 / r * (1 + p) = (1 + p) / r by ring, mul_left_comm]
    conv_lhs => rhs; lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_real]
    congr 2; dsimp [r]; field_simp [hr_ne]; ring
  have hlog8_le_nαp : Real.log (8 / δ) ≤ (n : ℝ) * α ^ (1 + p) := by
    refine hlog8_le_L.trans ?_; rw [hnαp_eq]
    by_cases hm : m = 1 / 2
    · rw [show (2 * m - 1) / r = 0 by rw [hm]; norm_num,
        show (1 + p) / r = 1 by
          dsimp [r]; rw [hm, show 2 * (1 / 2 : ℝ) + p = 1 + p by ring]
          exact div_self (by linarith [hEVD.p_pos]),
        Real.rpow_one, Real.rpow_zero, mul_one]
    · have hpow_ge := hn₂ n hn2; simp only [hm, ↓reduceIte] at hpow_ge
      have hmul := mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_pos_of_pos hL_pos ((1 + p) / r)).le
      rwa [← Real.rpow_add hL_pos, add_sub_cancel, Real.rpow_one] at hmul
  let Nα : ℝ := effectiveDim H π hK α
  have hNα_nn : 0 ≤ Nα := effectiveDim_nonneg hK hα_pos
  have hNα_le : Nα ≤ Dtilde * α ^ (-p) := effectiveDim_le_of_eigenvalueDecay hEVD hα_pos
  have htermB_le :
      √(2 * κ ^ 2 * Nα * Real.log (8 / δ) / ((n : ℝ) * α)) ≤ √(2 * κ ^ 2 * Dtilde) := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : 2 * κ ^ 2 * Nα * Real.log (8 / δ) / ((n : ℝ) * α) ≤
        2 * κ ^ 2 * (Dtilde * α ^ (-p)) * ((n : ℝ) * α ^ (1 + p)) / ((n : ℝ) * α) :=
      div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hNα_le (by positivity))
        hlog8_le_nαp hlog8_pos.le (by positivity)) (by positivity)
    refine h1.trans_eq ?_
    have hαp : α ^ (-p) * α ^ (1 + p) = α := by
      rw [← Real.rpow_add hα_pos, show -p + (1 + p) = 1 by ring, Real.rpow_one]
    rw [show 2 * κ ^ 2 * (Dtilde * α ^ (-p)) * ((n : ℝ) * α ^ (1 + p)) / ((n : ℝ) * α) =
        (2 * κ ^ 2 * Dtilde) * ((n : ℝ) * (α ^ (-p) * α ^ (1 + p))) / ((n : ℝ) * α) by ring,
      hαp, mul_div_cancel_right₀ _ (mul_pos hn_real hα_pos).ne']
  have hinv_quarter : 1 - δ / 4 ≤ (sampleMeasure π n).real {xs : Fin n → X |
      ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
          (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ M_inv} := by
    have hsharp := empCovOp_inv_prod_confidence_sharp hK hn_pos (δ := δ / 4)
      ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ hα_pos
    rw [show 2 / (δ / 4) = 8 / δ by field_simp [hδ.1.ne']; ring] at hsharp
    refine hsharp.trans (measureReal_mono fun xs hxs ↦ ?_)
    change ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
        (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ _ at hxs
    change ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L
        (covOp H π hK + α • ContinuousLinearMap.id ℝ H)‖ ≤ M_inv
    have hsq := pow_le_pow_left₀ (by positivity) (add_le_add htermA_le htermB_le) 2
    dsimp [M_inv]; linarith
  have hcore := capacityDependent_excess_risk_bound_of_inv_prod hMom hS hmap hM_inv hn_pos hδ
    hα_pos hinv_quarter
  let rate : ℝ := (L / (n : ℝ)) ^ (m / r)
  have hrate_nn : 0 ≤ rate := Real.rpow_nonneg (div_nonneg hL_pos.le hn_real.le) _
  have hterm1_eq : α ^ m = rate := by
    rw [hα_eq, ← Real.rpow_mul (div_nonneg hL_pos.le hn_real.le)]; congr 1; ring
  have hterm2_le : Real.log (8 / δ) / (√α * (n : ℝ)) ≤ rate := by
    have hdiv_le : Real.log (8 / δ) / (√α * (n : ℝ)) ≤ (L / (n : ℝ)) / √α := by
      rw [div_div, mul_comm (n : ℝ) (√α)]
      exact div_le_div_of_nonneg_right hlog8_le_L (by positivity)
    have hrew : (L / (n : ℝ)) / √α = (L / (n : ℝ)) ^ ((2 * m + p - 1 / 2) / r) := by
      rw [hα_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hL_pos.le hn_real.le),
        div_eq_mul_inv, ← Real.rpow_neg (div_nonneg hL_pos.le hn_real.le)]
      conv_lhs => lhs; rw [← Real.rpow_one (L / (n : ℝ))]
      rw [← Real.rpow_add (div_pos hL_pos hn_real)]
      congr 1; dsimp [r]; field_simp [hr_ne]; ring
    exact hdiv_le.trans (hrew ▸ Real.rpow_le_rpow_of_exponent_ge (div_pos hL_pos hn_real)
      hα_le_one (div_le_div_of_nonneg_right (by linarith [hEVD.p_pos]) hr_pos.le))
  have hsubg_eta_le : √Nα * √(L / (n : ℝ)) ≤ √Dtilde * rate := by
    rw [← Real.sqrt_mul hNα_nn]
    have hinner : Nα * (L / (n : ℝ)) ≤ Dtilde * (L / (n : ℝ)) ^ (2 * m / r) := by
      refine (mul_le_mul_of_nonneg_right hNα_le (div_nonneg hL_pos.le hn_real.le)).trans_eq ?_
      rw [hα_eq, ← Real.rpow_mul (div_nonneg hL_pos.le hn_real.le),
        show 1 / r * -p = -(p / r) by ring, mul_assoc]
      conv_lhs => rhs; rhs; rw [← Real.rpow_one (L / (n : ℝ))]
      rw [← Real.rpow_add (div_pos hL_pos hn_real)]
      congr 2; dsimp [r]; field_simp [hr_ne]; ring
    refine (Real.sqrt_le_sqrt hinner).trans_eq ?_
    rw [Real.sqrt_mul hDtilde.le, Real.sqrt_eq_rpow ((L / (n : ℝ)) ^ (2 * m / r)),
      ← Real.rpow_mul (div_nonneg hL_pos.le hn_real.le),
      show (2 * m / r) * (1 / 2 : ℝ) = m / r by ring]
  have hterm3_le : √(Nα * Real.log (8 / δ) / (n : ℝ)) ≤ √Dtilde * rate := by
    refine le_trans ?_ hsubg_eta_le
    rw [← Real.sqrt_mul hNα_nn, mul_div_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hlog8_le_L hn_real.le) hNα_nn)
  have hpoly_eta_le : √Nα * ((1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) *
      (1 / (α * Nα)) ^ (((q : ℝ) - 2) / (2 * (q : ℝ)))) ≤ rate := by
    rcases hNα_nn.eq_or_lt with hN0 | hN_pos
    · rw [← hN0, Real.sqrt_zero, zero_mul]; exact hrate_nn
    · have hN_split : √Nα * (1 / (α * Nα)) ^ (((q : ℝ) - 2) / (2 * (q : ℝ))) =
          Nα ^ ((1 : ℝ) / (q : ℝ)) * α ^ (-(((q : ℝ) - 2) / (2 * (q : ℝ)))) := by
        rw [show (1 / (α * Nα) : ℝ) = α⁻¹ * Nα⁻¹ by ring,
          Real.mul_rpow (inv_nonneg.mpr hα_pos.le) (inv_nonneg.mpr hN_pos.le), Real.sqrt_eq_rpow,
          Real.inv_rpow hN_pos.le, Real.inv_rpow hα_pos.le, ← Real.rpow_neg hN_pos.le,
          ← Real.rpow_neg hα_pos.le, mul_left_comm, ← Real.rpow_add hN_pos, mul_comm (α ^ _)]
        congr 2; field_simp [hq_pos.ne']; ring
      have hNq_le : Nα ^ ((1 : ℝ) / (q : ℝ)) ≤
          Dtilde ^ ((1 : ℝ) / (q : ℝ)) * α ^ (-(p / (q : ℝ))) := by
        refine (Real.rpow_le_rpow hN_pos.le hNα_le (by positivity)).trans_eq ?_
        rw [Real.mul_rpow hDtilde.le (Real.rpow_nonneg hα_pos.le _), ← Real.rpow_mul hα_pos.le]
        congr 2; ring
      have hα_comb : α ^ (-(p / (q : ℝ))) * α ^ (-(((q : ℝ) - 2) / (2 * (q : ℝ)))) =
          L ^ (-(((q : ℝ) - 2 + 2 * p) / (2 * (q : ℝ) * r))) *
            (n : ℝ) ^ (((q : ℝ) - 2 + 2 * p) / (2 * (q : ℝ) * r)) := by
        rw [← Real.rpow_add hα_pos, hα_eq, ← Real.rpow_mul (div_nonneg hL_pos.le hn_real.le),
          Real.div_rpow hL_pos.le hn_real.le, div_eq_mul_inv, ← Real.rpow_neg hn_real.le,
          show (1 / r) * (-(p / (q : ℝ)) + -(((q : ℝ) - 2) / (2 * (q : ℝ)))) =
            -(((q : ℝ) - 2 + 2 * p) / (2 * (q : ℝ) * r)) by
            field_simp [hq_pos.ne', hr_pos.ne']; ring, neg_neg]
      have hδn_eq : (1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) =
          (1 / δ) ^ ((1 : ℝ) / (q : ℝ)) * (n : ℝ) ^ (-(((q : ℝ) - 1) / (q : ℝ))) := by
        rw [show (1 / (δ * (n : ℝ) ^ (q - 1)) : ℝ) = (1 / δ) * (1 / (n : ℝ) ^ (q - 1)) by ring,
          Real.mul_rpow (one_div_nonneg.mpr hδ.1.le) (by positivity), one_div ((n : ℝ) ^ (q - 1)),
          Real.inv_rpow (by positivity), ← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul hn_real.le,
          ← Real.rpow_neg hn_real.le, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        congr 2; ring
      have hDδ_eq : (1 / δ) ^ ((1 : ℝ) / (q : ℝ)) * Dtilde ^ ((1 : ℝ) / (q : ℝ)) =
          (Dtilde / δ) ^ ((1 : ℝ) / (q : ℝ)) := by
        rw [← Real.mul_rpow (one_div_nonneg.mpr hδ.1.le) hDtilde.le]; congr 1; ring
      have hprod_le : √Nα * ((1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) *
          (1 / (α * Nα)) ^ (((q : ℝ) - 2) / (2 * (q : ℝ)))) ≤
          C_poly * (n : ℝ) ^ (-ε_exp) * rate := by
        have hrate_split : rate = L ^ (m / r) * (n : ℝ) ^ (-(m / r)) := by
          dsimp [rate]; rw [Real.div_rpow hL_pos.le hn_real.le, div_eq_mul_inv,
            ← Real.rpow_neg hn_real.le]
        have hL_comb : L ^ (-(((q : ℝ) - 2 + 2 * p) / (2 * (q : ℝ) * r)) - m / r) *
            L ^ (m / r) = L ^ (-(((q : ℝ) - 2 + 2 * p) / (2 * (q : ℝ) * r))) := by
          rw [← Real.rpow_add hL_pos]; congr 1; ring
        have hn_comb : (n : ℝ) ^ (-ε_exp) * (n : ℝ) ^ (-(m / r)) =
            (n : ℝ) ^ (-(((q : ℝ) - 1) / (q : ℝ))) *
              (n : ℝ) ^ (((q : ℝ) - 2 + 2 * p) / (2 * (q : ℝ) * r)) := by
          rw [← Real.rpow_add hn_real, ← Real.rpow_add hn_real]
          congr 1; dsimp [ε_exp, r]; field_simp [hq_pos.ne', hr_ne]; ring
        have hδn_nn : 0 ≤ 1 / (δ * (n : ℝ) ^ (q - 1)) :=
          div_nonneg zero_le_one (mul_nonneg hδ.1.le (pow_nonneg hn_real.le _))
        calc
          √Nα * ((1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) *
              (1 / (α * Nα)) ^ (((q : ℝ) - 2) / (2 * (q : ℝ))))
              = (1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) *
                  (Nα ^ ((1 : ℝ) / (q : ℝ)) * α ^ (-(((q : ℝ) - 2) / (2 * (q : ℝ))))) := by
                rw [← hN_split]; ring
          _ ≤ (1 / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / (q : ℝ)) *
                ((Dtilde ^ ((1 : ℝ) / (q : ℝ)) * α ^ (-(p / (q : ℝ)))) *
                  α ^ (-(((q : ℝ) - 2) / (2 * (q : ℝ))))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hNq_le (Real.rpow_nonneg hα_pos.le _))
                  (Real.rpow_nonneg hδn_nn _)
          _ = C_poly * (n : ℝ) ^ (-ε_exp) * rate := by
                rw [mul_assoc (Dtilde ^ _), hα_comb, hδn_eq, hrate_split]
                calc
                  (1 / δ) ^ ((1 : ℝ) / (q : ℝ)) * (n : ℝ) ^ (-(((q : ℝ) - 1) / (q : ℝ))) *
                      (Dtilde ^ ((1 : ℝ) / (q : ℝ)) *
                        (L ^ (-(((q : ℝ) - 2 + 2 * p) / (2 * (q : ℝ) * r))) *
                          (n : ℝ) ^ (((q : ℝ) - 2 + 2 * p) / (2 * (q : ℝ) * r))))
                      = ((1 / δ) ^ ((1 : ℝ) / (q : ℝ)) * Dtilde ^ ((1 : ℝ) / (q : ℝ))) *
                          L ^ (-(((q : ℝ) - 2 + 2 * p) / (2 * (q : ℝ) * r))) *
                          ((n : ℝ) ^ (-(((q : ℝ) - 1) / (q : ℝ))) *
                            (n : ℝ) ^ (((q : ℝ) - 2 + 2 * p) / (2 * (q : ℝ) * r))) := by ring
                  _ = C_poly * (n : ℝ) ^ (-ε_exp) * (L ^ (m / r) * (n : ℝ) ^ (-(m / r))) := by
                        rw [hDδ_eq, ← hL_comb, ← hn_comb]; dsimp [C_poly]; ring
      exact hprod_le.trans ((mul_le_mul_of_nonneg_right (hn₄ n hn4) hrate_nn).trans_eq (one_mul _))
  have hterm4_le : √Nα * capacityDependentEta q n δ α Nα ≤ max 1 (√Dtilde) * rate := by
    rw [capacityDependentEta_def, mul_max_of_nonneg _ _ (Real.sqrt_nonneg _)]
    exact max_le (hpoly_eta_le.trans (le_mul_of_one_le_left hrate_nn (le_max_left _ _)))
      (hsubg_eta_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hrate_nn))
  refine hcore.trans (measureReal_mono fun ω hω ↦ ?_)
  change ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
      (sampleResponses covar fStar ε ω) α) - hS.memLp_two.toLp fStar‖ ≤ _ at hω
  change ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
      (sampleResponses covar fStar ε ω) α) - hS.memLp_two.toLp fStar‖ ≤ (c₀ * c_fac) * rate
  refine hω.trans ?_
  rw [mul_assoc c₀ c_fac rate]
  refine mul_le_mul_of_nonneg_left ?_ hc₀_pos.le
  change α ^ m + Real.log (8 / δ) / (√α * (n : ℝ)) + √(Nα * Real.log (8 / δ) / (n : ℝ)) +
      √Nα * capacityDependentEta q n δ α Nα ≤ c_fac * rate
  dsimp only [c_fac]; linarith [hterm1_eq, hterm2_le, hterm3_le, hterm4_le]

/-- Minimax optimal capacity-dependent convergence rates under the subexponential conditional
Bernstein noise condition (`BernsteinCondition`), via `q = 3`. -/
theorem capacityDependent_convergence_rates_of_bernstein {H X Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [RKHS ℝ H X ℝ] [MeasurableSpace X] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : Measure X} [IsProbabilityMeasure π]
    {covar : Ω → X} {ε : Ω → ℝ} {κ σ B ν R D p : ℝ}
    {hK : KernelAssumption H π κ}
    (hB : BernsteinCondition P covar ε σ B)
    {fStar : X → ℝ} (hS : SourceCondition H π hK fStar ν R)
    (hEVD : EigenvalueDecay H π hK D p) (hmap : Measure.map covar P = π) :
    ∃ c > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
      1 - δ ≤ (sampleMeasure P n).real {ω |
        ‖inclusionOp H π hK (empRidgeSol H (sampleCovars covar ω)
            (sampleResponses covar fStar ε ω) (capacityDependentAlpha ν p 3 n δ)) -
          hS.memLp_two.toLp fStar‖ ≤
          c * (Real.log (8 * fukNagaevC1 3 / δ) / (n : ℝ)) ^
            (min ν 1 / (2 * min ν 1 + p))} :=
  capacityDependent_convergence_rates (hB.momentCondition (by decide : 3 ≤ 3)) hS hEVD hmap

end ConvergenceRates

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section Witness

private structure WitnessH where
  val : lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable instance : Zero WitnessH := ⟨⟨0⟩⟩
private noncomputable instance : Add WitnessH := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
private noncomputable instance : Neg WitnessH := ⟨fun x ↦ ⟨-x.val⟩⟩
private noncomputable instance : Sub WitnessH := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
private noncomputable instance : SMul ℕ WitnessH := ⟨fun c x ↦ ⟨c • x.val⟩⟩
private noncomputable instance : SMul ℤ WitnessH := ⟨fun c x ↦ ⟨c • x.val⟩⟩
private noncomputable instance : SMul ℝ WitnessH := ⟨fun c x ↦ ⟨c • x.val⟩⟩

private theorem witnessH_val_inj : Function.Injective WitnessH.val :=
  fun ⟨_⟩ ⟨_⟩ h ↦ by cases h; rfl

private noncomputable instance : AddCommGroup WitnessH :=
  witnessH_val_inj.addCommGroup WitnessH.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private noncomputable instance : Module ℝ WitnessH :=
  witnessH_val_inj.module ℝ ⟨⟨WitnessH.val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

private noncomputable def witnessHToLpL : WitnessH →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨⟨WitnessH.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private noncomputable instance : NormedAddCommGroup WitnessH :=
  NormedAddCommGroup.induced WitnessH _ witnessHToLpL witnessH_val_inj

private noncomputable instance : InnerProductSpace ℝ WitnessH :=
  InnerProductSpace.induced witnessHToLpL

private noncomputable def witnessToLpLI : WitnessH ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun := WitnessH.val
  invFun := WitnessH.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private noncomputable def witnessToLpCLM : WitnessH →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨witnessHToLpL, witnessToLpLI.isometry.continuous⟩

private instance : CompleteSpace WitnessH :=
  witnessToLpLI.toIsometryEquiv.completeSpace_iff.mpr inferInstance

private instance : SeparableSpace WitnessH := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  exact witnessToLpLI.symm.surjective.denseRange.separableSpace
    witnessToLpLI.symm.isometry.continuous

private noncomputable instance : RKHS ℝ WitnessH ℕ ℝ where
  coeCLM := ContinuousLinearMap.pi fun i : ℕ ↦
    ((1 / 2 : ℝ) ^ (i + 1)) • ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i).comp witnessToLpCLM)
  coeCLM_injective := by
    intro f g hfg
    apply witnessH_val_inj; ext i
    have hi := congr_fun hfg i
    simp only [ContinuousLinearMap.coe_pi', smul_apply, ContinuousLinearMap.comp_apply,
      lp.evalCLM_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hi

/-- Joint intended-domain non-vacuity witness: an explicit infinite-dimensional separable real
Hilbert RKHS (`ℓ²(ℕ)` with decaying coordinate evaluation), geometric covariate distribution,
Rademacher noise on `ℕ × Bool`, nonzero target in `Ω(1, 1)`, polynomial eigenvalue decay, and
concrete `(n, δ, α) = (400, 1 / 2, 1)` jointly satisfying all assumptions and thresholds. -/
theorem exists_joint_intended_domain_witness :
    ∃ (H X Ω : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (_ : RKHS ℝ H X ℝ)
      (_ : MeasurableSpace X) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (π : Measure X) (_ : IsProbabilityMeasure π)
      (covar : Ω → X) (ε : Ω → ℝ) (fStar : X → ℝ)
      (κ σ Q ν R D p : ℝ) (q n : ℕ) (δ α : ℝ)
      (_ : KernelAssumption H π κ),
      ¬ Module.Finite ℝ H ∧
      fStar ≠ 0 ∧ ε ≠ 0 ∧
      MomentCondition P covar ε σ Q q ∧
      SourceCondition H π ‹KernelAssumption H π κ› fStar ν R ∧
      EigenvalueDecay H π ‹KernelAssumption H π κ› D p ∧
      Measure.map covar P = π ∧
      0 < n ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < α ∧
      Real.log (2 / δ) * (2 * κ ^ 2 / ((n : ℝ) * α) +
        2 * √(evdEffDimConst D p) * κ / (√(n : ℝ) * α ^ ((1 + p) / 2))) ≤ 1 ∧
      2 * (1 + √κ) * max 1 (κ ^ 2) * Real.log (6 / δ) ≤ α * √(n : ℝ) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hpHalf_ne : pHalf ≠ 0 := by simp [pHalf, Subtype.ext_iff]
  let π : Measure ℕ := ProbabilityTheory.geometricMeasure pHalf
  let μB : Measure Bool := ProbabilityTheory.bernoulliMeasure true false pHalf
  let P : Measure (ℕ × Bool) := π.prod μB
  let covar : ℕ × Bool → ℕ := Prod.fst
  let ε : ℕ × Bool → ℝ := fun ω ↦ if ω.2 then 1 else -1
  let fStar : ℕ → ℝ := fun k ↦ if k = 0 then (1 / 16 : ℝ) else 0
  let e : ℕ → WitnessH := fun k ↦ witnessToLpLI.symm (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1)
  have he_apply (k m : ℕ) : (e k : ℕ → ℝ) m = if m = k then (1 / 2 : ℝ) ^ (k + 1) else 0 := by
    change ((1 / 2 : ℝ) ^ (m + 1)) * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ) m) = _
    rw [lp.single_apply, Pi.single_apply]
    split_ifs with h <;> simp [h]
  have hfeat (i : ℕ) : featureMap WitnessH i =
      witnessToLpLI.symm (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i ((1 / 2 : ℝ) ^ (i + 1))) := by
    apply ext_inner_left ℝ; intro f
    rw [inner_featureMap]
    change f i = ⟪f.val, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i ((1 / 2 : ℝ) ^ (i + 1))⟫_ℝ
    rw [lp.inner_single_right]; rfl
  have hK : KernelAssumption WitnessH π 1 := by
    rw [kernelAssumption_iff]
    refine ⟨zero_le_one, Filter.Eventually.of_forall fun _ ↦ measurable_of_countable _, ?_⟩
    filter_upwards with i
    rw [← norm_featureMap_sq, hfeat i, witnessToLpLI.symm.norm_map, lp.norm_single (by norm_num),
      Real.norm_of_nonneg (by positivity), one_pow]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hInf : ¬ Module.Finite ℝ WitnessH := by
    intro _
    exact Module.Finite.not_linearIndependent_of_infinite e (LinearIndependent.of_comp
      witnessHToLpL (by rw [show witnessHToLpL ∘ e = fun i : ℕ ↦
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 from rfl]; exact lp.linearIndependent_single_one))
  have hmap : Measure.map covar P = π := by
    rw [show covar = Prod.fst from rfl, show P = π.prod μB from rfl,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hfStar_ne : fStar ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; norm_num [fStar] at this
  have hε_ne : ε ≠ 0 := fun h0 ↦ by have := congr_fun h0 (0, true); norm_num [ε] at this
  have hMom : MomentCondition P covar ε 2 2 3 := by
    rw [momentCondition_iff]
    have hε_meas : Measurable ε :=
      (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp measurable_snd
    have hε_mem : MemLp ε (3 : ℕ) P := MemLp.of_bound hε_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by dsimp [ε]; split_ifs <;> norm_num)
    have hcond0 : P[ε | MeasurableSpace.comap covar inferInstance] =ᵐ[P] 0 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le
        (hε_mem.integrable (by norm_num)) (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
        stronglyMeasurable_zero.aestronglyMeasurable).symm
      rcases hs with ⟨t, _, rfl⟩
      rw [show (Prod.fst : ℕ × Bool → ℕ) ⁻¹' t = t ×ˢ (Set.univ : Set Bool) by ext ⟨_, _⟩; simp,
        show (fun ω : ℕ × Bool ↦ ε ω) = fun ω ↦ (fun _ : ℕ ↦ (1 : ℝ)) ω.1 *
            (fun b : Bool ↦ if b then (1 : ℝ) else -1) ω.2 by ext ω; simp [ε],
        show P = π.prod μB from rfl,
        setIntegral_prod_mul (fun _ : ℕ ↦ (1 : ℝ)) (fun b : Bool ↦ if b then (1 : ℝ) else -1),
        setIntegral_univ, ProbabilityTheory.integral_bernoulliMeasure]
      simp [pHalf]; norm_num
    refine ⟨by norm_num, by norm_num, le_rfl, measurable_fst, hε_mem, hcond0, ?_, ?_⟩
    · rw [show (fun ω : ℕ × Bool ↦ (ε ω) ^ 2) = fun _ ↦ (1 : ℝ) from
        funext fun ω ↦ by dsimp [ε]; split_ifs <;> norm_num, condExp_const measurable_fst.comap_le]
      exact Filter.Eventually.of_forall fun _ ↦ by norm_num
    · rw [show (fun ω : ℕ × Bool ↦ |ε ω| ^ 3) = fun _ ↦ (1 : ℝ) from
        funext fun ω ↦ by dsimp [ε]; split_ifs <;> norm_num, condExp_const measurable_fst.comap_le]
      exact Filter.Eventually.of_forall fun _ ↦ by norm_num
  have hint_pi (k : ℕ) (φ : ℕ → ℝ) :
      ∫ m, (e k : ℕ → ℝ) m * φ m ∂π = (1 / 2 : ℝ) ^ (2 * k + 2) * φ k := by
    have h1 : (1 - (pHalf : ℝ)) = 1 / 2 := by dsimp [pHalf]; norm_num
    rw [ProbabilityTheory.integral_geometricMeasure hpHalf_ne,
      tsum_eq_single k (fun m hm ↦ by simp [he_apply k m, hm]),
      smul_eq_mul, h1, show (pHalf : ℝ) = 1 / 2 from rfl, he_apply k k]
    simp; ring
  have hcov_e (k : ℕ) : covOp WitnessH π hK (e k) = ((1 / 8 : ℝ) ^ (k + 1)) • e k := by
    apply ext_inner_right ℝ; intro f
    rw [inner_covOp hK (e k) f, hint_pi k (f : ℕ → ℝ), inner_smul_left, RCLike.conj_to_real]
    have hef : ⟪e k, f⟫_ℝ = f.val k := by
      change ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1, f.val⟫_ℝ = _; rw [lp.inner_single_left]; simp
    have hf_k : (f : ℕ → ℝ) k = (1 / 2 : ℝ) ^ (k + 1) * f.val k := rfl
    rw [hef, hf_k, show (1 / 8 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (2 * k + 2) * (1 / 2 : ℝ) ^ (k + 1)
      by rw [← pow_add, show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 by norm_num, ← pow_mul]; congr 1; ring]
    ring
  have hS : SourceCondition WitnessH π hK fStar 1 1 := by
    have hfStar_eq : fStar = ⇑((1 / 8 : ℝ) • e 0) := funext fun k ↦ by
      simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, he_apply 0 k]
      dsimp [fStar]; split_ifs <;> norm_num
    have hfStar_mem : MemLp fStar 2 π := hfStar_eq ▸ hK.memLp_two ((1 / 8 : ℝ) • e 0)
    rw [sourceCondition_iff]; refine ⟨by norm_num, one_pos, hfStar_mem, ?_⟩
    rw [mem_sourceSet_iff]; refine ⟨inclusionOp WitnessH π hK (e 0), ?_, ?_⟩
    · refine (norm_inclusionOp_apply_le hK (e 0)).trans_eq ?_
      dsimp [e]; rw [one_mul, witnessToLpLI.symm.norm_map, lp.norm_single (by norm_num), norm_one]
    · rw [CFC.rpow_one _ (integralOp_nonneg hK), integralOp_apply,
        ← covOp_apply_eq_adjoint_inclusionOp, hcov_e 0, pow_one]
      apply Lp.ext
      filter_upwards [hfStar_mem.coeFn_toLp, inclusionOp_ae_eq hK ((1 / 8 : ℝ) • e 0)] with k h1 h2
      rw [h1, h2, hfStar_eq]
  have hEVD : EigenvalueDecay WitnessH π hK 1 (1 / 2) := by
    let u : ℕ → Lp ℝ 2 π := fun k ↦
      ((2 : ℝ) ^ (k + 1) * √((2 : ℝ) ^ (k + 1))) • inclusionOp WitnessH π hK (e k)
    have hinner_e (i j : ℕ) : ⟪inclusionOp WitnessH π hK (e i),
        inclusionOp WitnessH π hK (e j)⟫_ℝ = if i = j then (1 / 8 : ℝ) ^ (i + 1) else 0 := by
      rw [inner_inclusionOp_right, integral_congr_ae (by
        filter_upwards [inclusionOp_ae_eq hK (e j)] with m hm; rw [hm]), hint_pi i, he_apply j i]
      split_ifs with hij
      · subst hij; rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 by norm_num, ← pow_mul, ← pow_add]
        congr 1; ring
      · rw [mul_zero]
    have hu_ortho : Orthonormal ℝ u := by
      refine orthonormal_iff_ite.mpr fun i j ↦ ?_; dsimp [u]
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hinner_e i j]
      split_ifs with hij
      · subst hij
        have hsq : ((2 : ℝ) ^ (i + 1) * √((2 : ℝ) ^ (i + 1))) *
            ((2 : ℝ) ^ (i + 1) * √((2 : ℝ) ^ (i + 1))) = (8 : ℝ) ^ (i + 1) := by
          rw [← sq, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_add,
            show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]; congr 1; ring
        rw [← mul_assoc, hsq, one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))]
      · simp
    have hu_bot : (Submodule.span ℝ (Set.range u))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro g hg
      have hg0 (k : ℕ) : (g : ℕ → ℝ) k = 0 := by
        have h1 : ⟪u k, g⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self k)) hg
        rw [inner_smul_left, RCLike.conj_to_real, inner_inclusionOp_right, hint_pi k] at h1
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by positivity))).resolve_left
          (by positivity)
      exact Lp.ext (Filter.EventuallyEq.trans (ae_of_all π hg0) (Lp.coeFn_zero ℝ 2 π).symm)
    let b : HilbertBasis ℕ ℝ (Lp ℝ 2 π) := HilbertBasis.mkOfOrthogonalEqBot hu_ortho hu_bot
    have hTb (k : ℕ) : integralOp WitnessH π hK (b k) = ((1 / 8 : ℝ) ^ (k + 1)) • b k := by
      rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; dsimp [u]
      rw [map_smul, integralOp_apply, ← covOp_apply_eq_adjoint_inclusionOp, hcov_e k, map_smul,
        smul_comm]
    have hpair : Pairwise fun i j ↦
        ⟪integralOp WitnessH π hK (b i), integralOp WitnessH π hK (b j)⟫_ℝ = 0 := by
      intro i j hij
      rw [hTb i, hTb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij]; simp
    rw [eigenvalueDecay_iff]; refine ⟨one_pos, by norm_num, fun i ↦ ?_⟩
    have hsing : ((integralOp WitnessH π hK).singularValue i : ℝ) ≤ (1 / 8 : ℝ) ^ (i + 1) := by
      have h0 : (integralOp WitnessH π hK).singularValue i ≤
          (⟨(1 / 8 : ℝ) ^ (i + 1), by positivity⟩ : ℝ≥0) :=
        b.singularValue_le_of_pairwise_inner_eq_zero hpair (s := Finset.range i)
          (by simp) fun k hk ↦ by
          rw [hTb k, norm_smul, Real.norm_of_nonneg (by positivity), b.orthonormal.1 k, mul_one]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (by simp [Finset.mem_range] at hk; omega)
      exact_mod_cast h0
    have hpoly_nat (m : ℕ) : (m + 1) ^ 2 ≤ 8 ^ (m + 1) := by
      induction m with
      | zero => norm_num
      | succ m ih =>
        calc
          (m + 1 + 1) ^ 2 ≤ (2 * (m + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * (m + 1) ^ 2 := by ring
          _ ≤ 8 * 8 ^ (m + 1) := by omega
          _ = 8 ^ (m + 1 + 1) := by rw [pow_succ' 8 (m + 1)]
    refine hsing.trans ?_
    rw [one_mul, show -(1 / (1 / 2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (by exact_mod_cast hpoly_nat i)
  have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog4 : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
  have hlog12 : Real.log (6 / (1 / 2 : ℝ)) ≤ 4 := by
    have h16 : Real.log 12 ≤ Real.log ((2 : ℝ) ^ 4) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h16; norm_num at h16 ⊢; linarith
  have hsqrt400 : √(400 : ℝ) = 20 := by
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2 : √(2 : ℝ) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcond1 : Real.log (2 / (1 / 2 : ℝ)) * (2 * (1 : ℝ) ^ 2 / ((400 : ℕ) * (1 : ℝ)) +
      2 * √(evdEffDimConst 1 (1 / 2)) * 1 /
        (√((400 : ℕ) : ℝ) * (1 : ℝ) ^ ((1 + (1 / 2 : ℝ)) / 2))) ≤ 1 := by
    rw [show evdEffDimConst 1 (1 / 2) = 2 by rw [evdEffDimConst_def]; norm_num,
      Real.one_rpow, show ((400 : ℕ) : ℝ) = 400 by norm_num, hsqrt400]
    norm_num; have hnn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); nlinarith
  have hcond2 : 2 * (1 + √(1 : ℝ)) * max 1 ((1 : ℝ) ^ 2) * Real.log (6 / (1 / 2 : ℝ)) ≤
      (1 : ℝ) * √((400 : ℕ) : ℝ) := by
    rw [show ((400 : ℕ) : ℝ) = 400 by norm_num, hsqrt400]; norm_num at *; linarith
  refine ⟨WitnessH, ℕ, ℕ × Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, P, inferInstance, π, inferInstance,
    covar, ε, fStar, 1, 2, 2, 1, 1, 1, 1 / 2, 3, 400, 1 / 2, 1, hK,
    hInf, hfStar_ne, hε_ne, hMom, hS, hEVD, hmap, by decide, ⟨by norm_num, by norm_num⟩,
    one_pos, hcond1, hcond2⟩

end Witness

end Papers.arxiv_2505_14214
end
