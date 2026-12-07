module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Zozoulenko, Daniel Falkowski, Thomas
   Cass, Lukas Gonon, "Affine-invariant Cubic Newton with Weak Learners", arXiv:2610.33516 (v1),
   https://arxiv.org/abs/2610.33516. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_33516.Defs
public import Papers.arxiv_2610_33516.EmpiricalSpace

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semi-Strong Self-Concordance, Cubic Taylor Bound, and Empirical Risk Inheritance

This module establishes the analytical properties of semi-strongly self-concordant (SSC) loss
functions on general real Hilbert spaces and on the empirical boosting space `EmpiricalVec n`,
proved under standard Lean axioms without finite-dimensionality or `C³` assumptions:

1. **Operator Loewner comparisons and Hessian continuity**: characterization of scalar Loewner
   inequalities via quadratic forms, operator-norm control via `sqrtOp` and `affOpNorm`, and
   global continuity (`Continuous (TauCeti.hessianOperator L)`) and `C²` regularity
   (`ContDiff ℝ 2 L`) of any SSC loss.
2. **Affine-invariant cubic Taylor bound**: the second-order Taylor remainder of an SSC loss is
   bounded in absolute value by `(cSsc / 6) * hessianNorm (TauCeti.hessianOperator L F) f ^ 3`,
   yielding global cubic upper and lower bounds.
3. **Gradient integral representation and Dikin Hessian Loewner sandwich**: integral formula for
   `∇ L (F + s) - ∇ L F` and two-sided Loewner sandwich bounds between `H_F` and `H_{F + s}`
   whenever `cSsc * hessianNorm H_F s < 1`, together with dual Hessian norm control.
4. **One-dimensional SSC characterization and empirical risk inheritance**: exact scalar
   reformulation of SSC on `ℝ` and inheritance of SSC by the empirical risk
   `L(F) = n⁻¹ ∑ i, l i (F.ofFun i)` with constant `√n * c_l`.

## Main declarations

* `Papers.«arxiv-2610.33516».le_smul_iff_forall_inner_le` and
  `Papers.«arxiv-2610.33516».smul_le_iff_forall_inner_le`: Loewner order scalar comparisons.
* `Papers.«arxiv-2610.33516».norm_sub_le_norm_sqrtOp_sq_mul_affOpNorm`: operator norm bound from
  `affOpNorm`.
* `Papers.«arxiv-2610.33516».IsSemiStronglySelfConcordant.continuous_hessianOperator`,
  `Papers.«arxiv-2610.33516».IsSemiStronglySelfConcordant.continuous_fderiv_fderiv`, and
  `Papers.«arxiv-2610.33516».IsSemiStronglySelfConcordant.contDiff`: continuity and `C²`
  regularity of SSC losses.
* `Papers.«arxiv-2610.33516».cubic_taylor_bound`,
  `Papers.«arxiv-2610.33516».le_add_quadraticModel_add_cubic`, and
  `Papers.«arxiv-2610.33516».sub_le_quadraticModel_add_cubic`: affine-invariant cubic Taylor
  bounds.
* `Papers.«arxiv-2610.33516».grad_sub_eq_integral_hessian`,
  `Papers.«arxiv-2610.33516».hessian_loewner_sandwich_of_ssc`,
  `Papers.«arxiv-2610.33516».hessianDualNorm_le_of_ssc`, and
  `Papers.«arxiv-2610.33516».lemma_SC_hess_ineq`: gradient integral identity and Dikin Hessian
  sandwich bounds.
* `Papers.«arxiv-2610.33516».isSemiStronglySelfConcordant_real_iff` and
  `Papers.«arxiv-2610.33516».isSemiStronglySelfConcordant_empiricalRisk`: 1D SSC equivalence and
  empirical risk SSC inheritance.
* `Papers.«arxiv-2610.33516».IsSemiStronglySelfConcordant.comp_add_right`,
  `Papers.«arxiv-2610.33516».isSemiStronglySelfConcordant_cos_add_sq`, and
  `Papers.«arxiv-2610.33516».isSemiStronglySelfConcordant_empirical_cos_sub_add_sq`: translation
  invariance and non-quadratic SSC benchmarks on `ℝ` and `EmpiricalVec n`.

## Source correspondence

Read against `references.tex` (`arXiv:2610.33516v1`):

* Section 3.1 (`\label{cubic-taylor-bound}`): `cubic_taylor_bound`,
  `le_add_quadraticModel_add_cubic`, `sub_le_quadraticModel_add_cubic`, `sub_le_cubicModel`.
* Appendix B.6 (`\label{lemma:SC-hess-ineq}`): `grad_sub_eq_integral_hessian`,
  `hessian_loewner_sandwich_of_ssc`, `hessian_loewner_sandwich_symm_of_ssc`,
  `hessianDualNorm_le_of_ssc`, `lemma_SC_hess_ineq`, `lemma_SC_hess_ineq_of_le`.
* Section 4.1 & Appendix C (`\label{lem:ssc_1d}`, `\label{thm:ssc_inheritance}`):
  `isSemiStronglySelfConcordant_real_iff`, `isSemiStronglySelfConcordant_real_of_deriv2_pos`,
  `isSemiStronglySelfConcordant_empiricalRisk`, `exists_isSemiStronglySelfConcordant_empiricalRisk`.

## Formalization notes

None.
-/

open Filter InnerProductSpace Set Topology
open scoped Gradient NNReal

noncomputable section

namespace Papers.arxiv_2610_33516

section OperatorOrderAndContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Loewner upper scalar comparison `H₁ ≤ c • H₀` characterized via quadratic forms. -/
public theorem le_smul_iff_forall_inner_le {H₀ H₁ : E →L[ℝ] E} (hH₀ : IsStrictlyPositive H₀)
    (hH₁ : IsStrictlyPositive H₁) {c : ℝ} (hc : 0 < c) :
    H₁ ≤ c • H₀ ↔ ∀ v, ⟪H₁ v, v⟫_ℝ ≤ c * ⟪H₀ v, v⟫_ℝ := by
  have hSA : IsSelfAdjoint (c • H₀ - H₁) := (hH₀.smul hc).isSelfAdjoint.sub hH₁.isSelfAdjoint
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  simp only [hSA, true_and, sub_apply, smul_apply, inner_sub_left, real_inner_smul_left,
    sub_nonneg]

/-- Loewner lower scalar comparison `c • H₀ ≤ H₁` characterized via quadratic forms. -/
public theorem smul_le_iff_forall_inner_le {H₀ H₁ : E →L[ℝ] E} (hH₀ : IsStrictlyPositive H₀)
    (hH₁ : IsStrictlyPositive H₁) {c : ℝ} (hc : 0 < c) :
    c • H₀ ≤ H₁ ↔ ∀ v, c * ⟪H₀ v, v⟫_ℝ ≤ ⟪H₁ v, v⟫_ℝ := by
  have hSA : IsSelfAdjoint (H₁ - c • H₀) := hH₁.isSelfAdjoint.sub (hH₀.smul hc).isSelfAdjoint
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  simp only [hSA, true_and, sub_apply, smul_apply, inner_sub_left, real_inner_smul_left,
    sub_nonneg]

/-- Factorization of `H₁ - H₀` through `sqrtOp H₀` and `invSqrtOp H₀`. -/
public theorem sub_eq_sqrtOp_comp_affOp_comp_sqrtOp {H₀ : E →L[ℝ] E} (hH₀ : IsStrictlyPositive H₀)
    (H₁ : E →L[ℝ] E) :
    H₁ - H₀ = sqrtOp H₀ ∘L (invSqrtOp H₀ ∘L (H₁ - H₀) ∘L invSqrtOp H₀) ∘L sqrtOp H₀ := by
  calc
    H₁ - H₀ = (1 : E →L[ℝ] E) ∘L (H₁ - H₀) ∘L (1 : E →L[ℝ] E) := by ext v; simp
    _ = (sqrtOp H₀ ∘L invSqrtOp H₀) ∘L (H₁ - H₀) ∘L (invSqrtOp H₀ ∘L sqrtOp H₀) := by
        rw [sqrtOp_comp_invSqrtOp hH₀, invSqrtOp_comp_sqrtOp hH₀]
    _ = sqrtOp H₀ ∘L (invSqrtOp H₀ ∘L (H₁ - H₀) ∘L invSqrtOp H₀) ∘L sqrtOp H₀ := by
        ext v; simp

/-- Operator-norm difference bound `‖H₁ - H₀‖ ≤ ‖sqrtOp H₀‖ ^ 2 * affOpNorm H₀ (H₁ - H₀)`. -/
public theorem norm_sub_le_norm_sqrtOp_sq_mul_affOpNorm {H₀ : E →L[ℝ] E}
    (hH₀ : IsStrictlyPositive H₀) (H₁ : E →L[ℝ] E) :
    ‖H₁ - H₀‖ ≤ ‖sqrtOp H₀‖ ^ 2 * affOpNorm H₀ (H₁ - H₀) := by
  rw [affOpNorm_def]
  set M := invSqrtOp H₀ ∘L (H₁ - H₀) ∘L invSqrtOp H₀
  have h1 : ‖sqrtOp H₀ ∘L M ∘L sqrtOp H₀‖ ≤ ‖sqrtOp H₀‖ * ‖M ∘L sqrtOp H₀‖ :=
    (sqrtOp H₀).opNorm_comp_le _
  have h2 : ‖M ∘L sqrtOp H₀‖ ≤ ‖M‖ * ‖sqrtOp H₀‖ := M.opNorm_comp_le _
  conv_lhs => rw [sub_eq_sqrtOp_comp_affOp_comp_sqrtOp hH₀ H₁]
  calc
    ‖sqrtOp H₀ ∘L M ∘L sqrtOp H₀‖ ≤ ‖sqrtOp H₀‖ * (‖M‖ * ‖sqrtOp H₀‖) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ = ‖sqrtOp H₀‖ ^ 2 * ‖M‖ := by ring

/-- Pointwise Lipschitz bound for the Hessian operator of an SSC loss around any base point. -/
public theorem IsSemiStronglySelfConcordant.norm_hessianOperator_sub_le {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (F x : E) :
    ‖TauCeti.hessianOperator L x - TauCeti.hessianOperator L F‖ ≤
      cSsc * ‖sqrtOp (TauCeti.hessianOperator L F)‖ ^ 3 * ‖x - F‖ := by
  let H_F := TauCeti.hessianOperator L F
  let H_x := TauCeti.hessianOperator L x
  have hH_F : IsStrictlyPositive H_F := hL.isStrictlyPositive_hessian F
  have h1 : ‖H_x - H_F‖ ≤ ‖sqrtOp H_F‖ ^ 2 * affOpNorm H_F (H_x - H_F) :=
    norm_sub_le_norm_sqrtOp_sq_mul_affOpNorm hH_F H_x
  have h2 : affOpNorm H_F (H_x - H_F) ≤ cSsc * hessianNorm H_F (x - F) := by
    have hx : F + (x - F) = x := add_sub_cancel F x
    simpa only [H_x, H_F, hx] using hL.affOpNorm_hessian_sub_le F (x - F)
  have h3 : hessianNorm H_F (x - F) ≤ ‖sqrtOp H_F‖ * ‖x - F‖ := by
    rw [hessianNorm_eq_norm_sqrtOp hH_F]
    exact (sqrtOp H_F).le_opNorm (x - F)
  have h23 : affOpNorm H_F (H_x - H_F) ≤ cSsc * (‖sqrtOp H_F‖ * ‖x - F‖) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 hL.pos.le)
  calc
    ‖H_x - H_F‖ ≤ ‖sqrtOp H_F‖ ^ 2 * (cSsc * (‖sqrtOp H_F‖ * ‖x - F‖)) :=
      h1.trans (mul_le_mul_of_nonneg_left h23 (sq_nonneg _))
    _ = cSsc * ‖sqrtOp H_F‖ ^ 3 * ‖x - F‖ := by ring

/-- The Hessian operator field `TauCeti.hessianOperator L` of any SSC loss is continuous. -/
public theorem IsSemiStronglySelfConcordant.continuous_hessianOperator {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) :
    Continuous (TauCeti.hessianOperator L) := by
  rw [continuous_iff_continuousAt]
  intro F
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : ℝ := cSsc * ‖sqrtOp (TauCeti.hessianOperator L F)‖ ^ 3 + 1
  have hK : 0 < K :=
    add_pos_of_nonneg_of_pos (mul_nonneg hL.pos.le (pow_nonneg (norm_nonneg _) 3)) zero_lt_one
  refine ⟨ε / K, div_pos hε hK, fun {x} hx ↦ ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hlip := hL.norm_hessianOperator_sub_le F x
  have hle : cSsc * ‖sqrtOp (TauCeti.hessianOperator L F)‖ ^ 3 * ‖x - F‖ ≤ K * ‖x - F‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    dsimp only [K]
    linarith
  calc
    ‖TauCeti.hessianOperator L x - TauCeti.hessianOperator L F‖ ≤ K * ‖x - F‖ := hlip.trans hle
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hx hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- The second Fréchet derivative `fderiv ℝ (fderiv ℝ L)` of any SSC loss is continuous. -/
public theorem IsSemiStronglySelfConcordant.continuous_fderiv_fderiv {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) :
    Continuous (fderiv ℝ (fderiv ℝ L)) := by
  let e : E →L[ℝ] (E →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have heq : fderiv ℝ (fderiv ℝ L) = fun x ↦ e ∘L TauCeti.hessianOperator L x :=
    funext fun x ↦ (TauCeti.toDual_hessianOperator L x).symm
  rw [heq]
  exact (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ) e).continuous.comp
    hL.continuous_hessianOperator

/-- Every SSC loss is `C²` (`ContDiff ℝ 2 L`) on the ambient Hilbert space. -/
public theorem IsSemiStronglySelfConcordant.contDiff {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) :
    ContDiff ℝ 2 L := by
  have h1 : ContDiff ℝ (1 + 1 : WithTop ℕ∞) L := by
    rw [contDiff_succ_iff_fderiv]
    refine ⟨hL.differentiable, by simp, ?_⟩
    have h0 : ContDiff ℝ (0 + 1 : WithTop ℕ∞) (fderiv ℝ L) := by
      rw [contDiff_succ_iff_fderiv]
      refine ⟨?_, by simp, ?_⟩
      · let e : E →L[ℝ] (E →L[ℝ] ℝ) :=
          (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
        have hfun : fderiv ℝ L = fun x ↦ e (∇ L x) :=
          funext fun x ↦ (toDual_gradient (f := L) (x := x)).symm
        rw [hfun]
        exact e.differentiable.comp hL.differentiable_grad
      · simpa only [zero_add, contDiff_zero] using hL.continuous_fderiv_fderiv
    simpa only [zero_add] using h0
  simpa only [one_add_one_eq_two] using h1

/-- Every SSC loss is `C²` on `Set.univ`. -/
public theorem IsSemiStronglySelfConcordant.contDiffOn_univ {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) :
    ContDiffOn ℝ 2 L Set.univ :=
  hL.contDiff.contDiffOn

end OperatorOrderAndContinuity

section CubicTaylorBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma integral_one_sub_mul_unit :
    ∫ s in (0 : ℝ)..1, (1 - s) * s = 1 / 6 := by
  have heq : (fun s : ℝ ↦ (1 - s) * s) = fun s : ℝ ↦ s - s ^ 2 := by ext s; ring
  rw [heq, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun s : ℝ ↦ s).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2).intervalIntegrable 0 1),
    integral_id, integral_pow]
  norm_num

private lemma integral_one_sub_unit' :
    ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun s : ℝ ↦ s).intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul, sub_zero, mul_one]
  norm_num

/-- **Affine-invariant cubic Taylor bound**: for an SSC loss `L`, the second-order Taylor error
around `F` in direction `f` is bounded by
`(cSsc / 6) * hessianNorm (TauCeti.hessianOperator L F) f ^ 3`. -/
public theorem cubic_taylor_bound {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (F f : E) :
    |L (F + f) - L F - quadraticModel (TauCeti.hessianOperator L F) (∇ L F) f| ≤
      (cSsc / 6) * hessianNorm (TauCeti.hessianOperator L F) f ^ 3 := by
  let H_F := TauCeti.hessianOperator L F
  have hH_F : IsStrictlyPositive H_F := hL.isStrictlyPositive_hessian F
  have hrem := Convex.taylorRemainder_eq_integral_fderiv_fderiv isOpen_univ hL.contDiffOn_univ
    (x := F + f) (y := F) (Set.subset_univ _)
  have hfderiv_grad : fderiv ℝ L F f = ⟪f, ∇ L F⟫_ℝ := by
    rw [← toDual_gradient (f := L) (x := F), InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hrem_lhs :
      Convex.taylorRemainder L (F + f) F = L (F + f) - L F - ⟪f, ∇ L F⟫_ℝ := by
    rw [Convex.taylorRemainder_def, add_sub_cancel_left, hfderiv_grad]
  have hrem_rhs :
      (∫ s in (0 : ℝ)..1,
        (1 - s) • fderiv ℝ (fderiv ℝ L) (F + s • ((F + f) - F)) ((F + f) - F) ((F + f) - F)) =
      ∫ s in (0 : ℝ)..1, (1 - s) * ⟪f, TauCeti.hessianOperator L (F + s • f) f⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [add_sub_cancel_left, smul_eq_mul, ← TauCeti.inner_hessianOperator_left L (F + s • f) f f,
      real_inner_comm]
  have hquad_int :
      (1 / 2 : ℝ) * hessianInner H_F f f =
        ∫ s in (0 : ℝ)..1, (1 - s) * ⟪f, H_F f⟫_ℝ := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_unit', hessianInner_def]
  have hint1 :
      IntervalIntegrable
        (fun s : ℝ ↦ (1 - s) * ⟪f, TauCeti.hessianOperator L (F + s • f) f⟫_ℝ)
        MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hcont : Continuous fun s : ℝ ↦ TauCeti.hessianOperator L (F + s • f) f :=
      (ContinuousLinearMap.apply ℝ E f).continuous.comp
        (hL.continuous_hessianOperator.comp (by fun_prop))
    exact (continuous_const.sub continuous_id).mul (continuous_const.inner hcont)
  have hint2 :
      IntervalIntegrable (fun s : ℝ ↦ (1 - s) * ⟪f, H_F f⟫_ℝ) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hdiff :
      L (F + f) - L F - quadraticModel H_F (∇ L F) f =
        ∫ s in (0 : ℝ)..1,
          (1 - s) * ⟪f, (TauCeti.hessianOperator L (F + s • f) - H_F) f⟫_ℝ := by
    rw [quadraticModel_def, sub_add_eq_sub_sub, ← hrem_lhs, hrem, hrem_rhs, hquad_int,
      ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [sub_apply, inner_sub_right, mul_sub]
  rw [hdiff, ← Real.norm_eq_abs]
  have hbound :
      ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        ‖(1 - s) * ⟪f, (TauCeti.hessianOperator L (F + s • f) - H_F) f⟫_ℝ‖ ≤
          (cSsc * hessianNorm H_F f ^ 3) * ((1 - s) * s) := by
    intro s hs
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1s]
    have hbilin :
        |⟪f, (TauCeti.hessianOperator L (F + s • f) - H_F) f⟫_ℝ| ≤
          affOpNorm H_F (TauCeti.hessianOperator L (F + s • f) - H_F) *
            hessianNorm H_F f * hessianNorm H_F f :=
      abs_inner_apply_le_affOpNorm hH_F _ f f
    have hssc :
        affOpNorm H_F (TauCeti.hessianOperator L (F + s • f) - H_F) ≤
          cSsc * (s * hessianNorm H_F f) := by
      have h := hL.affOpNorm_hessian_sub_le F (s • f)
      rwa [hessianNorm_smul H_F s f, abs_of_pos hs.1] at h
    have hinner_le :
        |⟪f, (TauCeti.hessianOperator L (F + s • f) - H_F) f⟫_ℝ| ≤
          cSsc * s * hessianNorm H_F f ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hssc (hessianNorm_nonneg H_F f))
        (hessianNorm_nonneg H_F f)
      calc
        |⟪f, (TauCeti.hessianOperator L (F + s • f) - H_F) f⟫_ℝ|
            ≤ cSsc * (s * hessianNorm H_F f) * hessianNorm H_F f * hessianNorm H_F f :=
          hbilin.trans hmul
        _ = cSsc * s * hessianNorm H_F f ^ 3 := by ring
    calc
      (1 - s) * |⟪f, (TauCeti.hessianOperator L (F + s • f) - H_F) f⟫_ℝ|
          ≤ (1 - s) * (cSsc * s * hessianNorm H_F f ^ 3) :=
        mul_le_mul_of_nonneg_left hinner_le h1s
      _ = (cSsc * hessianNorm H_F f ^ 3) * ((1 - s) * s) := by ring
  have hint_rhs :
      IntervalIntegrable (fun s : ℝ ↦ (cSsc * hessianNorm H_F f ^ 3) * ((1 - s) * s))
        MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_const.mul ((continuous_const.sub continuous_id).mul continuous_id)
  calc
    ‖∫ s in (0 : ℝ)..1,
        (1 - s) * ⟪f, (TauCeti.hessianOperator L (F + s • f) - H_F) f⟫_ℝ‖
        ≤ ∫ s in (0 : ℝ)..1, (cSsc * hessianNorm H_F f ^ 3) * ((1 - s) * s) :=
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall hbound) hint_rhs
    _ = (cSsc * hessianNorm H_F f ^ 3) * ∫ s in (0 : ℝ)..1, (1 - s) * s :=
      intervalIntegral.integral_const_mul _ _
    _ = (cSsc / 6) * hessianNorm H_F f ^ 3 := by rw [integral_one_sub_mul_unit]; ring

/-- Global cubic upper bound
`L (F + f) ≤ L F + cubicModel (TauCeti.hessianOperator L F) (∇ L F) cSsc f`. -/
public theorem le_add_quadraticModel_add_cubic {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (F f : E) :
    L (F + f) ≤ L F + cubicModel (TauCeti.hessianOperator L F) (∇ L F) cSsc f := by
  have h := (abs_le.mp (cubic_taylor_bound hL F f)).2
  rw [cubicModel_def]
  linarith

/-- Global cubic lower bound on `L (F + f)`. -/
public theorem sub_le_quadraticModel_add_cubic {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (F f : E) :
    L F + quadraticModel (TauCeti.hessianOperator L F) (∇ L F) f -
        (cSsc / 6) * hessianNorm (TauCeti.hessianOperator L F) f ^ 3 ≤
      L (F + f) := by
  have h := (abs_le.mp (cubic_taylor_bound hL F f)).1
  linarith

/-- Increment form of the global cubic upper bound `L (F + f) - L F ≤ cubicModel ...`. -/
public theorem sub_le_cubicModel {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (F f : E) :
    L (F + f) - L F ≤ cubicModel (TauCeti.hessianOperator L F) (∇ L F) cSsc f := by
  linarith [le_add_quadraticModel_add_cubic hL F f]

end CubicTaylorBound

section DikinHessianSandwich

private lemma ringInverse_eq_of_mul_eq_one {R : Type*} [MonoidWithZero R] (a b : R)
    (hab : a * b = 1) (hba : b * a = 1) : Ring.inverse a = b :=
  Ring.inverse_unit ⟨a, b, hab, hba⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma inner_apply_left_of_isSelfAdjoint' {H : E →L[ℝ] E} (hH : IsSelfAdjoint H)
    (u v : E) : ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ := hH.isSymmetric u v

/-- Fundamental-theorem-of-calculus representation of the gradient increment along a segment. -/
public theorem grad_sub_eq_integral_hessian {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (F s : E) :
    ∇ L (F + s) - ∇ L F = ∫ t in (0 : ℝ)..1, TauCeti.hessianOperator L (F + t • s) s := by
  have hderiv :
      ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ ↦ ∇ L (F + τ • s)) (TauCeti.hessianOperator L (F + t • s) s) t := by
    intro t _
    have hγ : HasDerivAt (fun τ : ℝ ↦ F + τ • s) s t := by
      simpa using ((hasDerivAt_id t).smul_const s).const_add F
    exact (hL.contDiff.contDiffAt (x := F + t • s)).hasDerivAt_gradient_comp hγ
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ TauCeti.hessianOperator L (F + t • s) s)
        MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (ContinuousLinearMap.apply ℝ E s).continuous.comp
      (hL.continuous_hessianOperator.comp (by fun_prop))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa using hftc.symm

/-- Two-sided Loewner sandwich between `H_F` and `H_{F + s}` inside the Dikin unit ball. -/
public theorem hessian_loewner_sandwich_of_ssc {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (F s : E)
    (hr : cSsc * hessianNorm (TauCeti.hessianOperator L F) s < 1) :
    (1 - cSsc * hessianNorm (TauCeti.hessianOperator L F) s) ^ 2 •
        TauCeti.hessianOperator L (F + s) ≤
      TauCeti.hessianOperator L F ∧
    TauCeti.hessianOperator L F ≤
      (1 - cSsc * hessianNorm (TauCeti.hessianOperator L F) s) ^ (-2 : ℤ) •
        TauCeti.hessianOperator L (F + s) := by
  let H₀ := TauCeti.hessianOperator L F
  let H₁ := TauCeti.hessianOperator L (F + s)
  let r := cSsc * hessianNorm H₀ s
  have hH₀ : IsStrictlyPositive H₀ := hL.isStrictlyPositive_hessian F
  have hH₁ : IsStrictlyPositive H₁ := hL.isStrictlyPositive_hessian (F + s)
  have hr0 : 0 ≤ r := mul_nonneg hL.pos.le (hessianNorm_nonneg H₀ s)
  have hr1 : r < 1 := hr
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1r_le : 1 - r ≤ 1 := sub_le_self 1 hr0
  let T : E →L[ℝ] E := invSqrtOp H₀ ∘L H₁ ∘L invSqrtOp H₀
  have hI : invSqrtOp H₀ ∘L H₀ ∘L invSqrtOp H₀ = 1 := by
    rw [← ContinuousLinearMap.comp_assoc, invSqrtOp_comp_H hH₀, sqrtOp_comp_invSqrtOp hH₀]
  have hT_sub : T - 1 = invSqrtOp H₀ ∘L (H₁ - H₀) ∘L invSqrtOp H₀ := by
    rw [← hI]
    ext v
    simp [T]
  have hT_norm : ‖T - 1‖ ≤ r := by
    rw [hT_sub, ← affOpNorm_def]
    exact hL.affOpNorm_hessian_sub_le F s
  have hquad : ∀ v : E, |⟪H₁ v, v⟫_ℝ - ⟪H₀ v, v⟫_ℝ| ≤ r * ⟪H₀ v, v⟫_ℝ := by
    intro v
    let w := sqrtOp H₀ v
    have hTw : ⟪T w, w⟫_ℝ = ⟪H₁ v, v⟫_ℝ := by
      simp only [T, w, ContinuousLinearMap.comp_apply, invSqrtOp_sqrtOp_apply hH₀ v]
      rw [inner_apply_left_of_isSelfAdjoint' (isSelfAdjoint_invSqrtOp H₀) (H₁ v) (sqrtOp H₀ v),
        invSqrtOp_sqrtOp_apply hH₀ v]
    have h1w : ⟪(1 : E →L[ℝ] E) w, w⟫_ℝ = ⟪H₀ v, v⟫_ℝ := by
      simp only [one_apply_eq_self, w]
      rw [inner_apply_left_of_isSelfAdjoint' (isSelfAdjoint_sqrtOp H₀) v (sqrtOp H₀ v),
        sqrtOp_sqrtOp_apply hH₀ v, real_inner_comm]
    have hw_sq : ‖w‖ ^ 2 = ⟪H₀ v, v⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      simpa only [one_apply_eq_self] using h1w
    have hsub_inner : ⟪H₁ v, v⟫_ℝ - ⟪H₀ v, v⟫_ℝ = ⟪(T - 1) w, w⟫_ℝ := by
      rw [sub_apply, inner_sub_left, hTw, h1w]
    rw [hsub_inner]
    calc
      |⟪(T - 1) w, w⟫_ℝ| ≤ ‖(T - 1) w‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖T - 1‖ * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right ((T - 1).le_opNorm w) (norm_nonneg w)
      _ = ‖T - 1‖ * ‖w‖ ^ 2 := by ring
      _ ≤ r * ⟪H₀ v, v⟫_ℝ := by
        rw [hw_sq]
        exact mul_le_mul_of_nonneg_right hT_norm (inner_H_nonneg hH₀ v)
  have h1r_sq_le : (1 - r) ^ 2 ≤ 1 - r := by
    calc
      (1 - r) ^ 2 = (1 - r) * (1 - r) := sq _
      _ ≤ 1 * (1 - r) := mul_le_mul_of_nonneg_right h1r_le h1r_pos.le
      _ = 1 - r := one_mul _
  have h1r_le_zpow : 1 + r ≤ (1 - r) ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat]
    have hprod : (1 + r) * (1 - r) ^ 2 ≤ 1 := by
      have hid : 1 - (1 + r) * (1 - r) ^ 2 = r * (1 + r * (1 - r)) := by ring
      have hpos : 0 ≤ r * (1 + r * (1 - r)) :=
        mul_nonneg hr0 (add_nonneg zero_le_one (mul_nonneg hr0 h1r_pos.le))
      linarith
    have h := (le_inv_mul_iff₀ (sq_pos_of_pos h1r_pos)).mpr (by simpa [mul_comm] using hprod)
    rwa [mul_one] at h
  have hsq_pos : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1r_pos
  have hzpow_pos : 0 < (1 - r) ^ (-2 : ℤ) := zpow_pos h1r_pos _
  have hinv_cancel : (1 - r) ^ 2 * (1 - r) ^ (-2 : ℤ) = 1 := by
    rw [zpow_neg, zpow_ofNat, mul_inv_cancel₀ hsq_pos.ne']
  have hlower_H₀ : ∀ v : E, (1 - r) ^ 2 * ⟪H₀ v, v⟫_ℝ ≤ ⟪H₁ v, v⟫_ℝ := by
    intro v
    have h := (abs_le.mp (hquad v)).1
    have h1 : (1 - r) * ⟪H₀ v, v⟫_ℝ ≤ ⟪H₁ v, v⟫_ℝ := by linarith
    exact (mul_le_mul_of_nonneg_right h1r_sq_le (inner_H_nonneg hH₀ v)).trans h1
  have hupper_H₀ : ∀ v : E, ⟪H₁ v, v⟫_ℝ ≤ (1 - r) ^ (-2 : ℤ) * ⟪H₀ v, v⟫_ℝ := by
    intro v
    have h := (abs_le.mp (hquad v)).2
    have h1 : ⟪H₁ v, v⟫_ℝ ≤ (1 + r) * ⟪H₀ v, v⟫_ℝ := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h1r_le_zpow (inner_H_nonneg hH₀ v))
  refine ⟨?_, ?_⟩
  · rw [smul_le_iff_forall_inner_le hH₁ hH₀ hsq_pos]
    intro v
    have hm := mul_le_mul_of_nonneg_left (hupper_H₀ v) hsq_pos.le
    rwa [← mul_assoc, hinv_cancel, one_mul] at hm
  · rw [le_smul_iff_forall_inner_le hH₁ hH₀ hzpow_pos]
    intro v
    have hm := mul_le_mul_of_nonneg_left (hlower_H₀ v) hzpow_pos.le
    rwa [← mul_assoc, mul_comm ((1 - r) ^ (-2 : ℤ)), hinv_cancel, one_mul] at hm

private lemma loewner_sandwich_symm {H₀ H₁ : E →L[ℝ] E} (hH₀ : IsStrictlyPositive H₀)
    (hH₁ : IsStrictlyPositive H₁) {r : ℝ} (hr : r < 1)
    (h1 : (1 - r) ^ 2 • H₁ ≤ H₀) (h2 : H₀ ≤ (1 - r) ^ (-2 : ℤ) • H₁) :
    (1 - r) ^ 2 • H₀ ≤ H₁ ∧ H₁ ≤ (1 - r) ^ (-2 : ℤ) • H₀ := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr
  have hsq_pos : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1r_pos
  have hzpow_pos : 0 < (1 - r) ^ (-2 : ℤ) := zpow_pos h1r_pos _
  have hinv_cancel : (1 - r) ^ 2 * (1 - r) ^ (-2 : ℤ) = 1 := by
    rw [zpow_neg, zpow_ofNat, mul_inv_cancel₀ hsq_pos.ne']
  refine ⟨?_, ?_⟩
  · rw [smul_le_iff_forall_inner_le hH₀ hH₁ hsq_pos]
    intro v
    have hv := (le_smul_iff_forall_inner_le hH₁ hH₀ hzpow_pos).mp h2 v
    have hm := mul_le_mul_of_nonneg_left hv hsq_pos.le
    rwa [← mul_assoc, hinv_cancel, one_mul] at hm
  · rw [le_smul_iff_forall_inner_le hH₀ hH₁ hzpow_pos]
    intro v
    have hv := (smul_le_iff_forall_inner_le hH₁ hH₀ hsq_pos).mp h1 v
    have hm := mul_le_mul_of_nonneg_left hv hzpow_pos.le
    rwa [← mul_assoc, mul_comm ((1 - r) ^ (-2 : ℤ)), hinv_cancel, one_mul] at hm

/-- Symmetric two-sided Loewner sandwich `(1 - r) ^ 2 • H_F ≤ H_{F + s} ≤ (1 - r) ^ (-2) • H_F`.
-/
public theorem hessian_loewner_sandwich_symm_of_ssc {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (F s : E)
    (hr : cSsc * hessianNorm (TauCeti.hessianOperator L F) s < 1) :
    (1 - cSsc * hessianNorm (TauCeti.hessianOperator L F) s) ^ 2 •
        TauCeti.hessianOperator L F ≤
      TauCeti.hessianOperator L (F + s) ∧
    TauCeti.hessianOperator L (F + s) ≤
      (1 - cSsc * hessianNorm (TauCeti.hessianOperator L F) s) ^ (-2 : ℤ) •
        TauCeti.hessianOperator L F := by
  obtain ⟨h1, h2⟩ := hessian_loewner_sandwich_of_ssc hL F s hr
  exact loewner_sandwich_symm (hL.isStrictlyPositive_hessian F)
    (hL.isStrictlyPositive_hessian (F + s)) hr h1 h2

private lemma hessianDualNorm_le_of_smul_le {H₀ H₁ : E →L[ℝ] E} (hH₀ : IsStrictlyPositive H₀)
    (hH₁ : IsStrictlyPositive H₁) {c : ℝ} (hc : 0 < c) (hle : c ^ 2 • H₀ ≤ H₁) (u : E) :
    hessianDualNorm H₁ u ≤ c⁻¹ * hessianDualNorm H₀ u := by
  have hsq_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have hquad : ∀ v : E, ⟪(c ^ 2 • H₀) v, v⟫_ℝ ≤ ⟪H₁ v, v⟫_ℝ := by
    intro v
    rw [smul_apply, real_inner_smul_left]
    exact (smul_le_iff_forall_inner_le hH₀ hH₁ hsq_pos).mp hle v
  have hinv := loewner_inv_quadratic_le (hH₀.smul hsq_pos) hH₁ hquad u
  have hinv_smul : Ring.inverse (c ^ 2 • H₀) = (c ^ 2)⁻¹ • Ring.inverse H₀ := by
    refine ringInverse_eq_of_mul_eq_one _ _ ?_ ?_
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hsq_pos.ne', one_smul, ContinuousLinearMap.mul_def,
        H_comp_inverse hH₀]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hsq_pos.ne', one_smul, ContinuousLinearMap.mul_def,
        inverse_comp_H hH₀]
  rw [hinv_smul, smul_apply, real_inner_smul_left] at hinv
  have hsym₁ : ⟪u, Ring.inverse H₁ u⟫_ℝ = ⟪Ring.inverse H₁ u, u⟫_ℝ := real_inner_comm _ _
  have hsym₀ : ⟪u, Ring.inverse H₀ u⟫_ℝ = ⟪Ring.inverse H₀ u, u⟫_ℝ := real_inner_comm _ _
  rw [hessianDualNorm_def, hessianDualNorm_def, hessianInner_def, hessianInner_def, hsym₁, hsym₀]
  calc
    Real.sqrt ⟪Ring.inverse H₁ u, u⟫_ℝ ≤ Real.sqrt ((c ^ 2)⁻¹ * ⟪Ring.inverse H₀ u, u⟫_ℝ) :=
      Real.sqrt_le_sqrt hinv
    _ = Real.sqrt ((c⁻¹) ^ 2) * Real.sqrt ⟪Ring.inverse H₀ u, u⟫_ℝ := by
      rw [inv_pow, Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _))]
    _ = c⁻¹ * Real.sqrt ⟪Ring.inverse H₀ u, u⟫_ℝ := by
      rw [Real.sqrt_sq (inv_nonneg.mpr hc.le)]

/-- Dual Hessian norm comparison `‖u‖_{H_{F + s}}^* ≤ (1 - cSsc * ‖s‖_{H_F})⁻¹ * ‖u‖_{H_F}^*`
inside the Dikin unit ball. -/
public theorem hessianDualNorm_le_of_ssc {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (F s : E)
    (hr : cSsc * hessianNorm (TauCeti.hessianOperator L F) s < 1) (u : E) :
    hessianDualNorm (TauCeti.hessianOperator L (F + s)) u ≤
      (1 - cSsc * hessianNorm (TauCeti.hessianOperator L F) s)⁻¹ *
        hessianDualNorm (TauCeti.hessianOperator L F) u :=
  hessianDualNorm_le_of_smul_le (hL.isStrictlyPositive_hessian F)
    (hL.isStrictlyPositive_hessian (F + s)) (sub_pos.mpr hr)
    (hessian_loewner_sandwich_symm_of_ssc hL F s hr).1 u

/-- Dikin Hessian Loewner sandwich along a damped weak-Newton step `s = η • (α • f_wN)`. -/
public theorem lemma_SC_hess_ineq {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (F g f_wN : E) {η α : ℝ} (hη : 0 ≤ η)
    (hα : 0 ≤ α)
    (hnorm : hessianNorm (TauCeti.hessianOperator L F) f_wN =
      directionalImprovement (TauCeti.hessianOperator L F) g f_wN)
    (hr : cSsc * η * α * directionalImprovement (TauCeti.hessianOperator L F) g f_wN < 1) :
    (1 - cSsc * η * α * directionalImprovement (TauCeti.hessianOperator L F) g f_wN) ^ 2 •
        TauCeti.hessianOperator L (F + η • (α • f_wN)) ≤
      TauCeti.hessianOperator L F ∧
    TauCeti.hessianOperator L F ≤
      (1 - cSsc * η * α * directionalImprovement (TauCeti.hessianOperator L F) g f_wN) ^ (-2 : ℤ) •
        TauCeti.hessianOperator L (F + η • (α • f_wN)) := by
  have hstep :
      cSsc * hessianNorm (TauCeti.hessianOperator L F) (η • (α • f_wN)) =
        cSsc * η * α * directionalImprovement (TauCeti.hessianOperator L F) g f_wN := by
    rw [hessianNorm_smul, hessianNorm_smul, abs_of_nonneg hη, abs_of_nonneg hα, hnorm]
    ring
  have hr' : cSsc * hessianNorm (TauCeti.hessianOperator L F) (η • (α • f_wN)) < 1 := by
    rwa [hstep]
  simpa only [hstep] using hessian_loewner_sandwich_of_ssc hL F (η • (α • f_wN)) hr'

omit [CompleteSpace E] in
private lemma step_param_le_of_le {H₀ : E →L[ℝ] E} {g f_wN : E} {cSsc cEst η α : ℝ}
    (hc : cSsc ≤ cEst) (hη : 0 ≤ η) (hα : 0 ≤ α)
    (hnorm : hessianNorm H₀ f_wN = directionalImprovement H₀ g f_wN) :
    cSsc * η * α * directionalImprovement H₀ g f_wN ≤
      cEst * η * α * directionalImprovement H₀ g f_wN := by
  have hδ : 0 ≤ directionalImprovement H₀ g f_wN := hnorm ▸ hessianNorm_nonneg H₀ f_wN
  have hηαδ : 0 ≤ η * α * directionalImprovement H₀ g f_wN :=
    mul_nonneg (mul_nonneg hη hα) hδ
  calc
    cSsc * η * α * directionalImprovement H₀ g f_wN
        = cSsc * (η * α * directionalImprovement H₀ g f_wN) := by ring
    _ ≤ cEst * (η * α * directionalImprovement H₀ g f_wN) :=
        mul_le_mul_of_nonneg_right hc hηαδ
    _ = cEst * η * α * directionalImprovement H₀ g f_wN := by ring

/-- Dikin Hessian Loewner sandwich along `η • (α • f_wN)` using an upper smoothness estimate
`cEst ≥ cSsc`. -/
public theorem lemma_SC_hess_ineq_of_le {L : E → ℝ} {cSsc cEst : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (hc : cSsc ≤ cEst) (F g f_wN : E) {η α : ℝ}
    (hη : 0 ≤ η) (hα : 0 ≤ α)
    (hnorm : hessianNorm (TauCeti.hessianOperator L F) f_wN =
      directionalImprovement (TauCeti.hessianOperator L F) g f_wN)
    (hr : cEst * η * α * directionalImprovement (TauCeti.hessianOperator L F) g f_wN < 1) :
    (1 - cEst * η * α * directionalImprovement (TauCeti.hessianOperator L F) g f_wN) ^ 2 •
        TauCeti.hessianOperator L (F + η • (α • f_wN)) ≤
      TauCeti.hessianOperator L F ∧
    TauCeti.hessianOperator L F ≤
      (1 - cEst * η * α * directionalImprovement (TauCeti.hessianOperator L F) g f_wN) ^ (-2 : ℤ) •
        TauCeti.hessianOperator L (F + η • (α • f_wN)) := by
  let H₀ := TauCeti.hessianOperator L F
  let H₁ := TauCeti.hessianOperator L (F + η • (α • f_wN))
  let δ := directionalImprovement H₀ g f_wN
  have hle_r : cSsc * η * α * δ ≤ cEst * η * α * δ :=
    step_param_le_of_le hc hη hα hnorm
  have hr_ssc : cSsc * η * α * δ < 1 := hle_r.trans_lt hr
  obtain ⟨h1, h2⟩ := lemma_SC_hess_ineq hL F g f_wN hη hα hnorm hr_ssc
  have hH₀ : IsStrictlyPositive H₀ := hL.isStrictlyPositive_hessian F
  have hH₁ : IsStrictlyPositive H₁ := hL.isStrictlyPositive_hessian (F + η • (α • f_wN))
  have hpos_est : 0 < 1 - cEst * η * α * δ := sub_pos.mpr hr
  have hpos_ssc : 0 < 1 - cSsc * η * α * δ := sub_pos.mpr hr_ssc
  have hsub_le : 1 - cEst * η * α * δ ≤ 1 - cSsc * η * α * δ := by linarith
  have hsq_le : (1 - cEst * η * α * δ) ^ 2 ≤ (1 - cSsc * η * α * δ) ^ 2 :=
    pow_le_pow_left₀ hpos_est.le hsub_le 2
  have hzpow_le : (1 - cSsc * η * α * δ) ^ (-2 : ℤ) ≤ (1 - cEst * η * α * δ) ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
    exact inv_anti₀ (sq_pos_of_pos hpos_est) hsq_le
  refine ⟨?_, ?_⟩
  · rw [smul_le_iff_forall_inner_le hH₁ hH₀ (sq_pos_of_pos hpos_est)]
    intro v
    have hv := (smul_le_iff_forall_inner_le hH₁ hH₀ (sq_pos_of_pos hpos_ssc)).mp h1 v
    exact (mul_le_mul_of_nonneg_right hsq_le (inner_H_nonneg hH₁ v)).trans hv
  · rw [le_smul_iff_forall_inner_le hH₁ hH₀ (zpow_pos hpos_est _)]
    intro v
    have hv := (le_smul_iff_forall_inner_le hH₁ hH₀ (zpow_pos hpos_ssc _)).mp h2 v
    exact hv.trans (mul_le_mul_of_nonneg_right hzpow_le (inner_H_nonneg hH₁ v))

/-- Dual Hessian norm bound along `η • (α • f_wN)` using an upper smoothness estimate `cEst ≥ cSsc`.
-/
public theorem hessianDualNorm_le_of_SC_hess_ineq {L : E → ℝ} {cSsc cEst : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (hc : cSsc ≤ cEst) (F g f_wN : E) {η α : ℝ}
    (hη : 0 ≤ η) (hα : 0 ≤ α)
    (hnorm : hessianNorm (TauCeti.hessianOperator L F) f_wN =
      directionalImprovement (TauCeti.hessianOperator L F) g f_wN)
    (hr : cEst * η * α * directionalImprovement (TauCeti.hessianOperator L F) g f_wN < 1)
    (u : E) :
    hessianDualNorm (TauCeti.hessianOperator L (F + η • (α • f_wN))) u ≤
      (1 - cEst * η * α * directionalImprovement (TauCeti.hessianOperator L F) g f_wN)⁻¹ *
        hessianDualNorm (TauCeti.hessianOperator L F) u := by
  obtain ⟨h1, h2⟩ := lemma_SC_hess_ineq_of_le hL hc F g f_wN hη hα hnorm hr
  have hsym := (loewner_sandwich_symm (hL.isStrictlyPositive_hessian F)
    (hL.isStrictlyPositive_hessian (F + η • (α • f_wN))) hr h1 h2).1
  exact hessianDualNorm_le_of_smul_le (hL.isStrictlyPositive_hessian F)
    (hL.isStrictlyPositive_hessian (F + η • (α • f_wN))) (sub_pos.mpr hr) hsym u

end DikinHessianSandwich

section OneDimensionalAndEmpiricalSSC

private lemma isSelfAdjoint_smul_one_real (c : ℝ) :
    IsSelfAdjoint (c • (1 : ℝ →L[ℝ] ℝ)) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro u v
  simp only [ContinuousLinearMap.coe_coe, smul_apply, one_apply_eq_self, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma isStrictlyPositive_smul_one_real {c : ℝ} (hc : 0 < c) :
    IsStrictlyPositive (c • (1 : ℝ →L[ℝ] ℝ)) := by
  refine isStrictlyPositive_of_coercive (isSelfAdjoint_smul_one_real c) hc fun v ↦ ?_
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs]
  linarith [show c * v ^ 2 = v * (c * v) by ring]

private lemma isStrictlyPositive_smul_one_real_iff (c : ℝ) :
    IsStrictlyPositive (c • (1 : ℝ →L[ℝ] ℝ)) ↔ 0 < c := by
  refine ⟨fun h ↦ ?_, isStrictlyPositive_smul_one_real⟩
  have hpos := inner_H_pos h (v := (1 : ℝ)) one_ne_zero
  simpa only [smul_apply, one_apply_eq_self, smul_eq_mul, RCLike.inner_apply, conj_trivial,
    mul_one, one_mul] using hpos

private lemma sqrtOp_smul_one_real {c : ℝ} (hc : 0 ≤ c) :
    sqrtOp (c • (1 : ℝ →L[ℝ] ℝ)) = Real.sqrt c • (1 : ℝ →L[ℝ] ℝ) := by
  rw [sqrtOp_def]
  refine CFC.sqrt_unique ?_ ?_
  · apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
      one_apply_eq_self, smul_eq_mul]
    calc
      Real.sqrt c * (Real.sqrt c * v) = (Real.sqrt c * Real.sqrt c) * v := by ring
      _ = c * v := by rw [Real.mul_self_sqrt hc]
  · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    refine ⟨isSelfAdjoint_smul_one_real (Real.sqrt c), fun v ↦ ?_⟩
    simp only [smul_apply, one_apply_eq_self, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have hsq : 0 ≤ v * v := mul_self_nonneg v
    calc
      0 ≤ Real.sqrt c * (v * v) := mul_nonneg (Real.sqrt_nonneg c) hsq
      _ = v * (Real.sqrt c * v) := by ring

private lemma invSqrtOp_smul_one_real {c : ℝ} (hc : 0 < c) :
    invSqrtOp (c • (1 : ℝ →L[ℝ] ℝ)) = (Real.sqrt c)⁻¹ • (1 : ℝ →L[ℝ] ℝ) := by
  have hH : IsStrictlyPositive (c • (1 : ℝ →L[ℝ] ℝ)) := isStrictlyPositive_smul_one_real hc
  have hsqrt : sqrtOp (c • (1 : ℝ →L[ℝ] ℝ)) = Real.sqrt c • (1 : ℝ →L[ℝ] ℝ) :=
    sqrtOp_smul_one_real hc.le
  have hsqrt_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hinv_sqrt : Ring.inverse (sqrtOp (c • (1 : ℝ →L[ℝ] ℝ))) = invSqrtOp (c • (1 : ℝ →L[ℝ] ℝ)) :=
    ringInverse_eq_of_mul_eq_one _ _
      (by rw [ContinuousLinearMap.mul_def, sqrtOp_comp_invSqrtOp hH])
      (by rw [ContinuousLinearMap.mul_def, invSqrtOp_comp_sqrtOp hH])
  rw [← hinv_sqrt, hsqrt]
  refine ringInverse_eq_of_mul_eq_one _ _ ?_ ?_
  · apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
      one_apply_eq_self, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  · apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
      one_apply_eq_self, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]

private lemma hessianOperator_real_eq (l : ℝ → ℝ) (x : ℝ) :
    TauCeti.hessianOperator l x = deriv (deriv l) x • (1 : ℝ →L[ℝ] ℝ) := by
  rw [← TauCeti.fderiv_gradient l x]
  have hgrad : ∇ l = deriv l := funext fun y ↦ gradient_eq_deriv'
  rw [hgrad]
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul]
  have hv : v = v • (1 : ℝ) := by simp
  conv_lhs => rw [hv]
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

private lemma affOpNorm_smul_one_real {c : ℝ} (hc : 0 < c) (a : ℝ) :
    affOpNorm (c • (1 : ℝ →L[ℝ] ℝ)) (a • (1 : ℝ →L[ℝ] ℝ)) = |a| / c := by
  rw [affOpNorm_def, invSqrtOp_smul_one_real hc]
  have hcomp :
      ((Real.sqrt c)⁻¹ • (1 : ℝ →L[ℝ] ℝ)) ∘L (a • (1 : ℝ →L[ℝ] ℝ)) ∘L
        ((Real.sqrt c)⁻¹ • (1 : ℝ →L[ℝ] ℝ)) =
      (a / c) • (1 : ℝ →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_eq_mul]
    have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
    calc
      (Real.sqrt c)⁻¹ * (a * ((Real.sqrt c)⁻¹ * v))
          = a * ((Real.sqrt c * Real.sqrt c)⁻¹ * v) := by rw [mul_inv]; ring
      _ = (a / c) * v := by rw [hsq, div_eq_mul_inv]; ring
  rw [hcomp, norm_smul, Real.norm_eq_abs, norm_one, mul_one, abs_div, abs_of_pos hc]

private lemma hessianNorm_smul_one_real (c t : ℝ) :
    hessianNorm (c • (1 : ℝ →L[ℝ] ℝ)) t = |t| * Real.sqrt c := by
  rw [hessianNorm_def, hessianInner_def]
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hsq : c * t * t = t ^ 2 * c := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

/-- **One-dimensional SSC characterization**: for a twice-differentiable scalar function `l : ℝ → ℝ`
with `l''(x) > 0`, semi-strong self-concordance is equivalent to convexity together with
`|l''(z + t) - l''(z)| / l''(z) ≤ c_l * |t| * √(l''(z))`. -/
public theorem isSemiStronglySelfConcordant_real_iff {l : ℝ → ℝ}
    (hd1 : ∀ x, DifferentiableAt ℝ l x) (hd2 : ∀ x, DifferentiableAt ℝ (deriv l) x)
    (hpos : ∀ x, 0 < deriv (deriv l) x) {c_l : ℝ} (hc : 0 < c_l) :
    IsSemiStronglySelfConcordant l c_l ↔
      ConvexOn ℝ Set.univ l ∧
        ∀ z t : ℝ,
          |deriv (deriv l) (z + t) - deriv (deriv l) z| / deriv (deriv l) z ≤
            c_l * |t| * Real.sqrt (deriv (deriv l) z) := by
  have hgrad : ∇ l = deriv l := funext fun y ↦ gradient_eq_deriv'
  have hH_pos : ∀ x, IsStrictlyPositive (TauCeti.hessianOperator l x) := fun x ↦ by
    rw [hessianOperator_real_eq]
    exact isStrictlyPositive_smul_one_real (hpos x)
  have hineq_iff :
      (∀ z t : ℝ,
        affOpNorm (TauCeti.hessianOperator l z)
          (TauCeti.hessianOperator l (z + t) - TauCeti.hessianOperator l z) ≤
          c_l * hessianNorm (TauCeti.hessianOperator l z) t) ↔
      (∀ z t : ℝ,
        |deriv (deriv l) (z + t) - deriv (deriv l) z| / deriv (deriv l) z ≤
          c_l * |t| * Real.sqrt (deriv (deriv l) z)) := by
    refine forall₂_congr fun z t ↦ ?_
    rw [hessianOperator_real_eq l (z + t), hessianOperator_real_eq l z, ← sub_smul,
      affOpNorm_smul_one_real (hpos z), hessianNorm_smul_one_real, mul_assoc]
  rw [isSemiStronglySelfConcordant_def, hgrad, hineq_iff]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2.2.2.2⟩,
    fun ⟨hconv, hineq⟩ ↦ ⟨hc, hconv, hd1, hd2, hH_pos, hineq⟩⟩

/-- One-dimensional SSC sufficiency from positive second derivative without an explicit convexity
hypothesis. -/
public theorem isSemiStronglySelfConcordant_real_of_deriv2_pos {l : ℝ → ℝ}
    (hd1 : ∀ x, DifferentiableAt ℝ l x) (hd2 : ∀ x, DifferentiableAt ℝ (deriv l) x)
    (hpos : ∀ x, 0 < deriv (deriv l) x) {c_l : ℝ} (hc : 0 < c_l)
    (hssc : ∀ z t : ℝ,
      |deriv (deriv l) (z + t) - deriv (deriv l) z| / deriv (deriv l) z ≤
        c_l * |t| * Real.sqrt (deriv (deriv l) z)) :
    IsSemiStronglySelfConcordant l c_l := by
  have hconv : ConvexOn ℝ Set.univ l :=
    convexOn_of_deriv2_nonneg' convex_univ
      (fun x _ ↦ (hd1 x).differentiableWithinAt)
      (fun x _ ↦ (hd2 x).differentiableWithinAt)
      (fun x _ ↦ (hpos x).le)
  exact (isSemiStronglySelfConcordant_real_iff hd1 hd2 hpos hc).mpr ⟨hconv, hssc⟩

section EmpiricalRisk

private def coordCLM {n : ℕ} (i : Fin n) : EmpiricalVec n →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.ofFun i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt n)
    (fun u ↦ by
      rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg u)),
        sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), norm_sq_eq]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Fin.elim0 i
      · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
        exact Finset.single_le_sum (f := fun j : Fin n ↦ u.ofFun j ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma coordCLM_apply {n : ℕ} (i : Fin n) (u : EmpiricalVec n) :
    coordCLM i u = u.ofFun i := rfl

private def basisVec {n : ℕ} (i : Fin n) : EmpiricalVec n :=
  ⟨Pi.single (M := fun _ : Fin n ↦ ℝ) i 1⟩

private lemma basisVec_ofFun {n : ℕ} (i j : Fin n) :
    (basisVec i).ofFun j = if j = i then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

private lemma empiricalVec_eq_sum_basisVec {n : ℕ} (u : EmpiricalVec n) :
    u = ∑ i : Fin n, u.ofFun i • basisVec i := by
  ext j
  have hmap : (∑ i : Fin n, u.ofFun i • basisVec i).ofFun j =
      ∑ i : Fin n, (u.ofFun i • basisVec i).ofFun j :=
    map_sum (coordCLM j) (fun i ↦ u.ofFun i • basisVec i) Finset.univ
  rw [hmap]
  simp [basisVec_ofFun]

private def diagOp {n : ℕ} (d : Fin n → ℝ) : EmpiricalVec n →L[ℝ] EmpiricalVec n :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun i ↦ d i * u.ofFun i⟩
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c u ↦ by ext i; simp; ring }
    (∑ i : Fin n, |d i|)
    (fun u ↦ by
      have hM : 0 ≤ ∑ i : Fin n, |d i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg u)), mul_pow, norm_sq_eq,
        norm_sq_eq, mul_left_comm ((∑ i, |d i|) ^ 2) (n : ℝ)⁻¹ _]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : |d i| ≤ ∑ j : Fin n, |d j| :=
        Finset.single_le_sum (f := fun j : Fin n ↦ |d j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
      have hi2 : d i ^ 2 ≤ (∑ j : Fin n, |d j|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      calc
        (d i * u.ofFun i) ^ 2 = d i ^ 2 * u.ofFun i ^ 2 := by ring
        _ ≤ (∑ j : Fin n, |d j|) ^ 2 * u.ofFun i ^ 2 :=
          mul_le_mul_of_nonneg_right hi2 (sq_nonneg _))

private lemma diagOp_apply_ofFun {n : ℕ} (d : Fin n → ℝ) (u : EmpiricalVec n) (i : Fin n) :
    (diagOp d u).ofFun i = d i * u.ofFun i := rfl

private lemma diagOp_one {n : ℕ} :
    diagOp (fun _ : Fin n ↦ (1 : ℝ)) = (1 : EmpiricalVec n →L[ℝ] EmpiricalVec n) := by
  ext u i
  simp [diagOp_apply_ofFun]

private lemma diagOp_sub {n : ℕ} (d₁ d₂ : Fin n → ℝ) :
    diagOp (fun i ↦ d₁ i - d₂ i) = diagOp d₁ - diagOp d₂ := by
  ext u i
  simp [diagOp_apply_ofFun, sub_mul]

private lemma diagOp_comp {n : ℕ} (d₁ d₂ : Fin n → ℝ) :
    diagOp d₁ ∘L diagOp d₂ = diagOp (fun i ↦ d₁ i * d₂ i) := by
  ext u i
  simp [diagOp_apply_ofFun, mul_assoc]

private lemma isSelfAdjoint_diagOp {n : ℕ} (d : Fin n → ℝ) :
    IsSelfAdjoint (diagOp d) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro u v
  simp only [ContinuousLinearMap.coe_coe, inner_eq, diagOp_apply_ofFun]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma nonneg_diagOp_of_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    0 ≤ diagOp d := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_diagOp d, fun u ↦ ?_⟩
  rw [inner_eq]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [diagOp_apply_ofFun]
  have hsq : 0 ≤ u.ofFun i * u.ofFun i := mul_self_nonneg _
  calc
    0 ≤ d i * (u.ofFun i * u.ofFun i) := mul_nonneg (hd i) hsq
    _ = d i * u.ofFun i * u.ofFun i := by ring

private lemma isStrictlyPositive_diagOp {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) : IsStrictlyPositive (diagOp d) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let μ := Finset.univ.inf' hne d
  have hμ : 0 < μ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hd i
  refine isStrictlyPositive_of_coercive (isSelfAdjoint_diagOp d) hμ fun u ↦ ?_
  rw [norm_sq_eq, inner_eq, mul_left_comm μ (n : ℝ)⁻¹ _]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [diagOp_apply_ofFun]
  have hμi : μ ≤ d i := Finset.inf'_le d (Finset.mem_univ i)
  calc
    μ * u.ofFun i ^ 2 ≤ d i * u.ofFun i ^ 2 := mul_le_mul_of_nonneg_right hμi (sq_nonneg _)
    _ = d i * u.ofFun i * u.ofFun i := by ring

private lemma sqrtOp_diagOp {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    sqrtOp (diagOp d) = diagOp (fun i ↦ Real.sqrt (d i)) := by
  rw [sqrtOp_def]
  refine CFC.sqrt_unique ?_ (nonneg_diagOp_of_nonneg fun i ↦ Real.sqrt_nonneg (d i))
  rw [ContinuousLinearMap.mul_def, diagOp_comp]
  congr 1
  ext i
  exact Real.mul_self_sqrt (hd i)

private lemma invSqrtOp_diagOp {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    invSqrtOp (diagOp d) = diagOp (fun i ↦ (Real.sqrt (d i))⁻¹) := by
  have hH : IsStrictlyPositive (diagOp d) := isStrictlyPositive_diagOp hn hd
  have hsqrt : sqrtOp (diagOp d) = diagOp (fun i ↦ Real.sqrt (d i)) :=
    sqrtOp_diagOp fun i ↦ (hd i).le
  have hinv_sqrt : Ring.inverse (sqrtOp (diagOp d)) = invSqrtOp (diagOp d) :=
    ringInverse_eq_of_mul_eq_one _ _
      (by rw [ContinuousLinearMap.mul_def, sqrtOp_comp_invSqrtOp hH])
      (by rw [ContinuousLinearMap.mul_def, invSqrtOp_comp_sqrtOp hH])
  rw [← hinv_sqrt, hsqrt]
  refine ringInverse_eq_of_mul_eq_one _ _ ?_ ?_
  · rw [ContinuousLinearMap.mul_def, diagOp_comp, ← diagOp_one]
    congr 1
    ext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'
  · rw [ContinuousLinearMap.mul_def, diagOp_comp, ← diagOp_one]
    congr 1
    ext i
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'

private lemma norm_diagOp {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) :
    ‖diagOp d‖ = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |d i|) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M := Finset.univ.sup' hne (fun i ↦ |d i|)
  have hM : 0 ≤ M :=
    (abs_nonneg (d ⟨0, hn⟩)).trans (Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ ⟨0, hn⟩))
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hM fun u ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg u)), mul_pow, norm_sq_eq,
      norm_sq_eq, mul_left_comm (M ^ 2) (n : ℝ)⁻¹ _]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [diagOp_apply_ofFun]
    have hi : |d i| ≤ M := Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i)
    have hi2 : d i ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    calc
      (d i * u.ofFun i) ^ 2 = d i ^ 2 * u.ofFun i ^ 2 := by ring
      _ ≤ M ^ 2 * u.ofFun i ^ 2 := mul_le_mul_of_nonneg_right hi2 (sq_nonneg _)
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    let ei := basisVec i
    have hei_sq : ‖ei‖ ^ 2 = (n : ℝ)⁻¹ := by
      rw [norm_sq_eq]
      have hsum : ∑ j : Fin n, ei.ofFun j ^ 2 = 1 := by
        simp [ei, basisVec_ofFun]
      rw [hsum, mul_one]
    have hei_ne : ‖ei‖ ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hei_sq
      exact (inv_pos.mpr (Nat.cast_pos.mpr hn)).ne' hei_sq.symm
    have hei_pos : 0 < ‖ei‖ := lt_of_le_of_ne (norm_nonneg ei) hei_ne.symm
    have hdiag_ei : diagOp d ei = d i • ei := by
      ext j
      simp only [diagOp_apply_ofFun, smul_ofFun, ei, basisVec_ofFun]
      split_ifs with hji
      · subst hji; ring
      · simp
    have hle := (diagOp d).le_opNorm ei
    rw [hdiag_ei, norm_smul, Real.norm_eq_abs] at hle
    exact le_of_mul_le_mul_right hle hei_pos

private lemma affOpNorm_diagOp {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (Δ : Fin n → ℝ) :
    affOpNorm (diagOp d) (diagOp Δ) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |Δ i| / d i) := by
  rw [affOpNorm_def, invSqrtOp_diagOp hn hd, diagOp_comp, diagOp_comp, norm_diagOp hn]
  refine Finset.sup'_congr _ rfl fun i _ ↦ ?_
  have hsq : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt (hd i).le
  have heq : (Real.sqrt (d i))⁻¹ * (Δ i * (Real.sqrt (d i))⁻¹) = Δ i / d i := by
    calc
      (Real.sqrt (d i))⁻¹ * (Δ i * (Real.sqrt (d i))⁻¹)
          = Δ i * ((Real.sqrt (d i) * Real.sqrt (d i))⁻¹) := by rw [mul_inv]; ring
      _ = Δ i / d i := by rw [hsq, div_eq_mul_inv]
  rw [heq, abs_div, abs_of_pos (hd i)]

private lemma hasGradientAt_empiricalRisk {n : ℕ} (l : Fin n → ℝ → ℝ)
    (hd1 : ∀ i x, DifferentiableAt ℝ (l i) x) (F : EmpiricalVec n) :
    HasGradientAt (fun G : EmpiricalVec n ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, l i (G.ofFun i))
      ⟨fun i ↦ deriv (l i) (F.ofFun i)⟩ F := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm :
      ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasFDerivAt (fun G : EmpiricalVec n ↦ l i (G.ofFun i))
          ((deriv (l i) (F.ofFun i)) • coordCLM i) F := by
    intro i _
    have hli : HasFDerivAt (l i) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv (l i) (F.ofFun i))) (F.ofFun i) :=
      (hd1 i (F.ofFun i)).hasDerivAt.hasFDerivAt
    have heq :
        (deriv (l i) (F.ofFun i)) • coordCLM i =
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (deriv (l i) (F.ofFun i)) ∘L coordCLM i := by
      ext v
      simp [coordCLM_apply, mul_comm]
    rw [heq]
    exact hli.comp F (coordCLM i).hasFDerivAt
  have hsum :
      HasFDerivAt (fun G : EmpiricalVec n ↦ ∑ i : Fin n, l i (G.ofFun i))
        (∑ i : Fin n, (deriv (l i) (F.ofFun i)) • coordCLM i) F := by
    convert HasFDerivAt.sum hterm using 1
    ext G
    simp
  have hsmul :
      HasFDerivAt (fun G : EmpiricalVec n ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, l i (G.ofFun i))
        ((n : ℝ)⁻¹ • ∑ i : Fin n, (deriv (l i) (F.ofFun i)) • coordCLM i) F :=
    hsum.const_smul (n : ℝ)⁻¹
  convert hsmul using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_eq, smul_apply, sum_apply,
    smul_eq_mul, coordCLM_apply]

private lemma hasFDerivAt_gradient_empiricalRisk {n : ℕ} (l : Fin n → ℝ → ℝ)
    (hd1 : ∀ i x, DifferentiableAt ℝ (l i) x)
    (hd2 : ∀ i x, DifferentiableAt ℝ (deriv (l i)) x) (F : EmpiricalVec n) :
    HasFDerivAt (∇ fun G : EmpiricalVec n ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, l i (G.ofFun i))
      (diagOp fun i ↦ deriv (deriv (l i)) (F.ofFun i)) F := by
  have hgrad_fun :
      (∇ fun G : EmpiricalVec n ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, l i (G.ofFun i)) =
        fun G : EmpiricalVec n ↦ ∑ i : Fin n, deriv (l i) (G.ofFun i) • basisVec i := by
    funext G
    rw [(hasGradientAt_empiricalRisk l hd1 G).gradient]
    exact empiricalVec_eq_sum_basisVec ⟨fun i ↦ deriv (l i) (G.ofFun i)⟩
  rw [hgrad_fun]
  have hterm :
      ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasFDerivAt (fun G : EmpiricalVec n ↦ deriv (l i) (G.ofFun i) • basisVec i)
          ((deriv (deriv (l i)) (F.ofFun i) • coordCLM i).smulRight (basisVec i)) F := by
    intro i _
    have hdi : HasFDerivAt (deriv (l i)) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv (deriv (l i)) (F.ofFun i))) (F.ofFun i) :=
      (hd2 i (F.ofFun i)).hasDerivAt.hasFDerivAt
    have heq :
        deriv (deriv (l i)) (F.ofFun i) • coordCLM i =
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (deriv (deriv (l i)) (F.ofFun i)) ∘L coordCLM i := by
      ext v
      simp [coordCLM_apply, mul_comm]
    have hcomp : HasFDerivAt (fun G : EmpiricalVec n ↦ deriv (l i) (G.ofFun i))
        (deriv (deriv (l i)) (F.ofFun i) • coordCLM i) F := by
      rw [heq]
      exact hdi.comp F (coordCLM i).hasFDerivAt
    exact hcomp.smul_const (basisVec i)
  have hsum :
      HasFDerivAt (fun G : EmpiricalVec n ↦ ∑ i : Fin n, deriv (l i) (G.ofFun i) • basisVec i)
        (∑ i : Fin n, (deriv (deriv (l i)) (F.ofFun i) • coordCLM i).smulRight (basisVec i)) F := by
    convert HasFDerivAt.sum hterm using 1
    ext G
    simp only [Finset.sum_apply]
  convert hsum using 1
  ext v j
  have hmap :
      ((∑ i : Fin n,
          (deriv (deriv (l i)) (F.ofFun i) • coordCLM i).smulRight (basisVec i)) v).ofFun j =
        ∑ i : Fin n,
          (((deriv (deriv (l i)) (F.ofFun i) • coordCLM i).smulRight (basisVec i)) v).ofFun j := by
    rw [sum_apply]
    exact map_sum (coordCLM j) _ Finset.univ
  rw [diagOp_apply_ofFun, hmap]
  simp [coordCLM_apply, basisVec_ofFun]

/-- **SSC inheritance for empirical risks**: if each scalar sample loss `l i` is SSC with
constant `c_l`, then the empirical risk `L(F) = n⁻¹ ∑ i, l i (F.ofFun i)` on `EmpiricalVec n`
(`n > 0`) is SSC with constant `√n * c_l`. -/
public theorem isSemiStronglySelfConcordant_empiricalRisk {n : ℕ} (hn : 0 < n)
    (l : Fin n → ℝ → ℝ) (c_l : ℝ) (hl : ∀ i, IsSemiStronglySelfConcordant (l i) c_l) :
    IsSemiStronglySelfConcordant
      (fun F : EmpiricalVec n ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, l i (F.ofFun i))
      (Real.sqrt n * c_l) := by
  let L : EmpiricalVec n → ℝ := fun F ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, l i (F.ofFun i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hc_pos : 0 < c_l := (hl ⟨0, hn⟩).pos
  have hd1 : ∀ i x, DifferentiableAt ℝ (l i) x := fun i x ↦ (hl i).differentiableAt x
  have hd2 : ∀ i x, DifferentiableAt ℝ (deriv (l i)) x := fun i x ↦ by
    have h := (hl i).differentiableAt_grad x
    rwa [show ∇ (l i) = deriv (l i) from funext fun _ ↦ gradient_eq_deriv'] at h
  have hd2_pos : ∀ i x, 0 < deriv (deriv (l i)) x := fun i x ↦ by
    have hH := (hl i).isStrictlyPositive_hessian x
    rwa [hessianOperator_real_eq, isStrictlyPositive_smul_one_real_iff] at hH
  have h1d :
      ∀ i z t,
        |deriv (deriv (l i)) (z + t) - deriv (deriv (l i)) z| / deriv (deriv (l i)) z ≤
          c_l * |t| * Real.sqrt (deriv (deriv (l i)) z) := fun i ↦
    ((isSemiStronglySelfConcordant_real_iff (hd1 i) (hd2 i) (hd2_pos i) hc_pos).mp (hl i)).2
  have hhess :
      ∀ F : EmpiricalVec n,
        TauCeti.hessianOperator L F = diagOp fun i ↦ deriv (deriv (l i)) (F.ofFun i) := by
    intro F
    rw [← TauCeti.fderiv_gradient L F]
    exact (hasFDerivAt_gradient_empiricalRisk l hd1 hd2 F).fderiv
  refine ⟨mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hc_pos, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun F _ G _ a b ha hb hab ↦ ?_⟩
    dsimp only [L]
    calc
      (n : ℝ)⁻¹ * ∑ i : Fin n, l i ((a • F + b • G).ofFun i)
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (a * l i (F.ofFun i) + b * l i (G.ofFun i)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
            simpa [add_ofFun, smul_ofFun] using
              (hl i).convexOn.2 (Set.mem_univ (F.ofFun i)) (Set.mem_univ (G.ofFun i)) ha hb hab
      _ = a * ((n : ℝ)⁻¹ * ∑ i : Fin n, l i (F.ofFun i)) +
            b * ((n : ℝ)⁻¹ * ∑ i : Fin n, l i (G.ofFun i)) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
              (Finset.sum_congr rfl fun i _ ↦ ?_) <;> ring
  · intro F
    exact (hasGradientAt_empiricalRisk l hd1 F).differentiableAt
  · intro F
    exact (hasFDerivAt_gradient_empiricalRisk l hd1 hd2 F).differentiableAt
  · intro F
    rw [hhess F]
    exact isStrictlyPositive_diagOp hn fun i ↦ hd2_pos i (F.ofFun i)
  · intro F f
    let dF : Fin n → ℝ := fun i ↦ deriv (deriv (l i)) (F.ofFun i)
    let dFf : Fin n → ℝ := fun i ↦ deriv (deriv (l i)) ((F + f).ofFun i)
    have hdF_pos : ∀ i, 0 < dF i := fun i ↦ hd2_pos i (F.ofFun i)
    conv_lhs => rw [hhess (F + f), hhess F, ← diagOp_sub, affOpNorm_diagOp hn hdF_pos]
    refine Finset.sup'_le hne _ fun i _ ↦ ?_
    have hi1 :
        |dFf i - dF i| / dF i ≤ c_l * |f.ofFun i| * Real.sqrt (dF i) := by
      simpa only [dFf, dF, add_ofFun] using h1d i (F.ofFun i) (f.ofFun i)
    have hnorm_sq :
        (|f.ofFun i| * Real.sqrt (dF i)) ^ 2 ≤
          (Real.sqrt n * hessianNorm (TauCeti.hessianOperator L F) f) ^ 2 := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hH_sp : IsStrictlyPositive (TauCeti.hessianOperator L F) := by
        rw [hhess F]
        exact isStrictlyPositive_diagOp hn hdF_pos
      rw [mul_pow, sq_abs, Real.sq_sqrt (hdF_pos i).le, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg n), hessianNorm_sq hH_sp f, hessianInner_def, hhess F,
        inner_eq, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      have hterm_le :
          dF i * f.ofFun i ^ 2 ≤ ∑ j : Fin n, f.ofFun j * (diagOp dF f).ofFun j := by
        have hsing := Finset.single_le_sum
          (f := fun j : Fin n ↦ dF j * f.ofFun j ^ 2)
          (fun j _ ↦ mul_nonneg (hdF_pos j).le (sq_nonneg _)) (Finset.mem_univ i)
        refine hsing.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [diagOp_apply_ofFun]
        ring
      linarith
    have hnorm_le :
        |f.ofFun i| * Real.sqrt (dF i) ≤
          Real.sqrt n * hessianNorm (TauCeti.hessianOperator L F) f := by
      rw [← sq_le_sq₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (hessianNorm_nonneg _ _))]
      exact hnorm_sq
    calc
      |dFf i - dF i| / dF i ≤ c_l * (|f.ofFun i| * Real.sqrt (dF i)) := by
        linarith [show c_l * |f.ofFun i| * Real.sqrt (dF i) =
          c_l * (|f.ofFun i| * Real.sqrt (dF i)) by ring]
      _ ≤ c_l * (Real.sqrt n * hessianNorm (TauCeti.hessianOperator L F) f) :=
        mul_le_mul_of_nonneg_left hnorm_le hc_pos.le
      _ = (Real.sqrt n * c_l) * hessianNorm (TauCeti.hessianOperator L F) f := by ring

/-- Existential form of SSC inheritance stating `C_{ssc}(L) ≤ √n * c_l`. -/
public theorem exists_isSemiStronglySelfConcordant_empiricalRisk {n : ℕ} (hn : 0 < n)
    (l : Fin n → ℝ → ℝ) (c_l : ℝ) (hl : ∀ i, IsSemiStronglySelfConcordant (l i) c_l) :
    ∃ cSsc ≤ Real.sqrt n * c_l,
      IsSemiStronglySelfConcordant
        (fun F : EmpiricalVec n ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, l i (F.ofFun i)) cSsc :=
  ⟨Real.sqrt n * c_l, le_rfl, isSemiStronglySelfConcordant_empiricalRisk hn l c_l hl⟩

end EmpiricalRisk

section BenchmarkExamples

/-- Translation invariance of semi-strong self-concordance on any real Hilbert space. -/
public theorem IsSemiStronglySelfConcordant.comp_add_right
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : E → ℝ} {cSsc : ℝ} (hL : IsSemiStronglySelfConcordant L cSsc) (c : E) :
    IsSemiStronglySelfConcordant (fun x : E ↦ L (x + c)) cSsc := by
  let Lc : E → ℝ := fun x ↦ L (x + c)
  have hshift : ∀ x : E, HasFDerivAt (fun y : E ↦ y + c) (ContinuousLinearMap.id ℝ E) x :=
    fun x ↦ (hasFDerivAt_id x).add_const c
  have hgrad_at : ∀ x : E, HasGradientAt Lc (∇ L (x + c)) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (hL.hasGradientAt (x + c)).hasFDerivAt.comp x (hshift x)
    rwa [ContinuousLinearMap.comp_id] at h1
  have hgrad_fun : ∇ Lc = fun x : E ↦ ∇ L (x + c) :=
    funext fun x ↦ (hgrad_at x).gradient
  have hfderiv_grad :
      ∀ x : E, HasFDerivAt (∇ Lc) (TauCeti.hessianOperator L (x + c)) x := by
    intro x
    rw [hgrad_fun]
    have h1 := (hL.hasFDerivAt_grad (x + c)).comp x (hshift x)
    rwa [ContinuousLinearMap.comp_id] at h1
  have hhess : ∀ x : E, TauCeti.hessianOperator Lc x = TauCeti.hessianOperator L (x + c) := by
    intro x
    rw [← TauCeti.fderiv_gradient Lc x]
    exact (hfderiv_grad x).fderiv
  refine ⟨hL.pos, ?_, fun x ↦ (hgrad_at x).differentiableAt,
    fun x ↦ (hfderiv_grad x).differentiableAt,
    fun x ↦ by rw [hhess x]; exact hL.isStrictlyPositive_hessian (x + c), ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [Lc]
    have hcomb : a • x + b • y + c = a • (x + c) + b • (y + c) := by
      calc
        a • x + b • y + c = a • x + b • y + (a + b) • c := by rw [hab, one_smul]
        _ = a • (x + c) + b • (y + c) := by rw [add_smul, smul_add, smul_add]; abel
    rw [hcomb]
    exact hL.convexOn.2 (Set.mem_univ (x + c)) (Set.mem_univ (y + c)) ha hb hab
  · intro F f
    rw [hhess (F + f), hhess F, add_right_comm F f c]
    exact hL.affOpNorm_hessian_sub_le (F + c) f

/-- Non-quadratic scalar benchmark: `z ↦ Real.cos z + z ^ 2` is SSC on `ℝ` with constant `1`. -/
public theorem isSemiStronglySelfConcordant_cos_add_sq :
    IsSemiStronglySelfConcordant (fun z : ℝ ↦ Real.cos z + z ^ 2) 1 := by
  let l : ℝ → ℝ := fun z ↦ Real.cos z + z ^ 2
  have hd1_has : ∀ z : ℝ, HasDerivAt l (-Real.sin z + 2 * z) z := by
    intro z
    convert (Real.hasDerivAt_cos z).add (hasDerivAt_pow 2 z) using 1
    ring
  have hd1 : ∀ z : ℝ, DifferentiableAt ℝ l z := fun z ↦ (hd1_has z).differentiableAt
  have hderiv1 : deriv l = fun z : ℝ ↦ -Real.sin z + 2 * z :=
    funext fun z ↦ (hd1_has z).deriv
  have hd2_has : ∀ z : ℝ, HasDerivAt (deriv l) (2 - Real.cos z) z := by
    intro z
    rw [hderiv1]
    have hsum := (Real.hasDerivAt_sin z).neg.add ((hasDerivAt_id' z).const_mul (2 : ℝ))
    have hfun : (fun w : ℝ ↦ -Real.sin w + 2 * w) =
        ((fun w : ℝ ↦ -Real.sin w) + fun w : ℝ ↦ 2 * w) := rfl
    rw [hfun]
    convert hsum using 1
    ring
  have hd2 : ∀ z : ℝ, DifferentiableAt ℝ (deriv l) z := fun z ↦ (hd2_has z).differentiableAt
  have hderiv2 : deriv (deriv l) = fun z : ℝ ↦ 2 - Real.cos z :=
    funext fun z ↦ (hd2_has z).deriv
  have hge1 : ∀ z : ℝ, 1 ≤ deriv (deriv l) z := fun z ↦ by
    rw [hderiv2]
    linarith [Real.cos_le_one z]
  refine isSemiStronglySelfConcordant_real_of_deriv2_pos hd1 hd2
    (fun z ↦ zero_lt_one.trans_le (hge1 z)) zero_lt_one fun z t ↦ ?_
  have hpos_z : 0 < deriv (deriv l) z := zero_lt_one.trans_le (hge1 z)
  have hnum : |deriv (deriv l) (z + t) - deriv (deriv l) z| ≤ |t| := by
    rw [hderiv2]
    have hdiff : (2 - Real.cos (z + t)) - (2 - Real.cos z) = Real.cos z - Real.cos (z + t) := by
      ring
    rw [hdiff]
    calc
      |Real.cos z - Real.cos (z + t)| ≤ |z - (z + t)| := Real.abs_cos_sub_cos_le z (z + t)
      _ = |t| := by rw [show z - (z + t) = -t by ring, abs_neg]
  have hdiv_le : |deriv (deriv l) (z + t) - deriv (deriv l) z| / deriv (deriv l) z ≤ |t| := by
    rw [div_le_iff₀ hpos_z]
    calc
      |deriv (deriv l) (z + t) - deriv (deriv l) z| ≤ |t| := hnum
      _ = |t| * 1 := (mul_one _).symm
      _ ≤ |t| * deriv (deriv l) z := mul_le_mul_of_nonneg_left (hge1 z) (abs_nonneg t)
  have hsqrt_ge : 1 ≤ Real.sqrt (deriv (deriv l) z) := Real.one_le_sqrt.mpr (hge1 z)
  calc
    |deriv (deriv l) (z + t) - deriv (deriv l) z| / deriv (deriv l) z ≤ |t| := hdiv_le
    _ = 1 * |t| * 1 := by ring
    _ ≤ 1 * |t| * Real.sqrt (deriv (deriv l) z) :=
      mul_le_mul_of_nonneg_left hsqrt_ge (mul_nonneg zero_le_one (abs_nonneg t))

/-- Non-quadratic empirical risk benchmark on `EmpiricalVec n` (`n > 0`): the shifted
cosine-plus-quadratic empirical risk is SSC with constant `√n`. -/
public theorem isSemiStronglySelfConcordant_empirical_cos_sub_add_sq {n : ℕ} (hn : 0 < n)
    (y : Fin n → ℝ) :
    IsSemiStronglySelfConcordant
      (fun F : EmpiricalVec n ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, (Real.cos (F.ofFun i - y i) + (F.ofFun i - y i) ^ 2))
      (Real.sqrt n) := by
  have hbase : ∀ i : Fin n,
      IsSemiStronglySelfConcordant (fun z : ℝ ↦ Real.cos (z - y i) + (z - y i) ^ 2) 1 := by
    intro i
    simpa only [sub_eq_add_neg] using isSemiStronglySelfConcordant_cos_add_sq.comp_add_right (-y i)
  simpa only [mul_one] using isSemiStronglySelfConcordant_empiricalRisk hn
    (fun i z ↦ Real.cos (z - y i) + (z - y i) ^ 2) 1 hbase

end BenchmarkExamples

end OneDimensionalAndEmpiricalSSC

end Papers.arxiv_2610_33516
