module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Pavlov, Iman Shames, Chris Manzie,
   "Interior Point Differential Dynamic Programming", arXiv:2004.12710 (v1),
   https://arxiv.org/abs/2004.12710v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_12710.NonVacuity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Counterexamples for $C^3$ Regularity in Theorems 2 and 3

Formal counterexamples demonstrating that the $C^2$ regularity stated in Section 2 and Theorems 2
and 3 (`ms.tex` lines 179, 189, 450, 627) does not suffice for local quadratic convergence of
Feasible-IPDDP (`counterexample_thm2_requires_C3`) or Infeasible-IPDDP
(`counterexample_thm3_requires_C3`): the 1-stage optimal control problem `problemC2` has
$q(x, u) = \frac{1}{2} u^2 + \frac{2}{5} u^2 \sqrt{|u|} \in C^2 \setminus C^3$, satisfies
Assumption 1 at $\mu = 0$, strict feasibility, $F(w^\star, 1) = 0$, and Assumption 2 everywhere,
yet produces undamped forward steps with $\|w^+ - w^\star\| = \Theta(\|w - w^\star\|^{3/2})$.

## Main declarations

- `Papers.arxiv_2004_12710.phiC2`
- `Papers.arxiv_2004_12710.problemC2`
- `Papers.arxiv_2004_12710.counterexample_thm2_requires_C3`
- `Papers.arxiv_2004_12710.counterexample_thm3_requires_C3`
-/

@[expose] public section

open Matrix Finset Filter Set
open scoped BigOperators Topology ContDiff

namespace Papers.arxiv_2004_12710

open OptimalControlProblem

/-- Scalar perturbation function $\phi(u) = \frac{2}{5} u^2 \sqrt{|u|}$, which is $C^2$ everywhere
with $\phi'(u) = u \sqrt{|u|}$ and $\phi''(u) = \frac{3}{2} \sqrt{|u|}$ (not $C^3$ at $0$). -/
noncomputable def phiC2 (u : ℝ) : ℝ := (2 / 5 : ℝ) * u ^ 2 * Real.sqrt |u|

private lemma hasDerivAt_phiC2 (u : ℝ) : HasDerivAt phiC2 (u * Real.sqrt |u|) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hfilt : phiC2 =ᶠ[𝓝 u] fun t ↦ (2 / 5 : ℝ) * t ^ 2 * Real.sqrt (-t) := by
      filter_upwards [Iio_mem_nhds hu] with t ht
      simp [phiC2, abs_of_neg ht]
    have h_ev : HasDerivAt (fun t ↦ (2 / 5 : ℝ) * t ^ 2 * Real.sqrt (-t))
        ((2 / 5 : ℝ) * (2 * u) * Real.sqrt (-u) +
          (2 / 5 : ℝ) * u ^ 2 * (-1 / (2 * Real.sqrt (-u)))) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (2 / 5 : ℝ) * t ^ 2) ((2 / 5 : ℝ) * (2 * u)) u := by
        simpa [pow_one, mul_assoc] using ((hasDerivAt_id u).pow 2).const_mul (2 / 5 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-t)) (-1 / (2 * Real.sqrt (-u))) u := by
        simpa [Function.comp_def, div_eq_mul_inv] using
          (Real.hasDerivAt_sqrt (neg_pos.mpr hu).ne').comp u (hasDerivAt_neg u)
      exact h1.mul h2
    have hval : (2 / 5 : ℝ) * (2 * u) * Real.sqrt (-u) +
        (2 / 5 : ℝ) * u ^ 2 * (-1 / (2 * Real.sqrt (-u))) = u * Real.sqrt |u| := by
      have hsq : Real.sqrt (-u) * Real.sqrt (-u) = -u := Real.mul_self_sqrt (neg_pos.mpr hu).le
      have hne : Real.sqrt (-u) ≠ 0 := Real.sqrt_ne_zero'.mpr (neg_pos.mpr hu)
      rw [abs_of_neg hu]; field_simp; nlinarith
    exact (h_ev.congr_of_eventuallyEq hfilt).congr_deriv hval
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have heq : (fun t : ℝ ↦ t⁻¹ • (phiC2 (0 + t) - phiC2 0)) =ᶠ[𝓝[≠] 0]
        fun t ↦ (2 / 5 : ℝ) * t * Real.sqrt |t| := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [zero_add, phiC2, smul_eq_mul, abs_zero, Real.sqrt_zero, mul_zero, sub_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      field_simp [ht]
    refine Filter.Tendsto.congr' heq.symm ?_
    have hcont : Continuous fun t : ℝ ↦ (2 / 5 : ℝ) * t * Real.sqrt |t| := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · have hfilt : phiC2 =ᶠ[𝓝 u] fun t ↦ (2 / 5 : ℝ) * t ^ 2 * Real.sqrt t := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      simp [phiC2, abs_of_pos ht]
    have h_ev : HasDerivAt (fun t ↦ (2 / 5 : ℝ) * t ^ 2 * Real.sqrt t)
        ((2 / 5 : ℝ) * (2 * u) * Real.sqrt u +
          (2 / 5 : ℝ) * u ^ 2 * (1 / (2 * Real.sqrt u))) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (2 / 5 : ℝ) * t ^ 2) ((2 / 5 : ℝ) * (2 * u)) u := by
        simpa [pow_one, mul_assoc] using ((hasDerivAt_id u).pow 2).const_mul (2 / 5 : ℝ)
      exact h1.mul (Real.hasDerivAt_sqrt hu.ne')
    have hval : (2 / 5 : ℝ) * (2 * u) * Real.sqrt u +
        (2 / 5 : ℝ) * u ^ 2 * (1 / (2 * Real.sqrt u)) = u * Real.sqrt |u| := by
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
      have hne : Real.sqrt u ≠ 0 := Real.sqrt_ne_zero'.mpr hu
      rw [abs_of_pos hu]; field_simp; nlinarith
    exact (h_ev.congr_of_eventuallyEq hfilt).congr_deriv hval

private lemma hasDerivAt_phiC2' (u : ℝ) :
    HasDerivAt (fun t ↦ t * Real.sqrt |t|) ((3 / 2 : ℝ) * Real.sqrt |u|) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hfilt : (fun t ↦ t * Real.sqrt |t|) =ᶠ[𝓝 u] fun t ↦ t * Real.sqrt (-t) := by
      filter_upwards [Iio_mem_nhds hu] with t ht
      simp [abs_of_neg ht]
    have h_ev : HasDerivAt (fun t ↦ t * Real.sqrt (-t))
        (1 * Real.sqrt (-u) + u * (-1 / (2 * Real.sqrt (-u)))) u := by
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-t)) (-1 / (2 * Real.sqrt (-u))) u := by
        simpa [Function.comp_def, div_eq_mul_inv] using
          (Real.hasDerivAt_sqrt (neg_pos.mpr hu).ne').comp u (hasDerivAt_neg u)
      exact (hasDerivAt_id u).mul h2
    have hval : 1 * Real.sqrt (-u) + u * (-1 / (2 * Real.sqrt (-u))) =
        (3 / 2 : ℝ) * Real.sqrt |u| := by
      have hsq : Real.sqrt (-u) * Real.sqrt (-u) = -u := Real.mul_self_sqrt (neg_pos.mpr hu).le
      have hne : Real.sqrt (-u) ≠ 0 := Real.sqrt_ne_zero'.mpr (neg_pos.mpr hu)
      rw [abs_of_neg hu]; field_simp; nlinarith
    exact (h_ev.congr_of_eventuallyEq hfilt).congr_deriv hval
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have heq : (fun t : ℝ ↦ t⁻¹ • ((0 + t) * Real.sqrt |0 + t| - 0 * Real.sqrt |0|)) =ᶠ[𝓝[≠] 0]
        fun t ↦ Real.sqrt |t| := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [smul_eq_mul, inv_mul_cancel_left₀ ht]
    refine Filter.Tendsto.congr' heq.symm ?_
    have hcont : Continuous fun t : ℝ ↦ Real.sqrt |t| := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · have hfilt : (fun t ↦ t * Real.sqrt |t|) =ᶠ[𝓝 u] fun t ↦ t * Real.sqrt t := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      simp [abs_of_pos ht]
    have h_ev : HasDerivAt (fun t ↦ t * Real.sqrt t)
        (1 * Real.sqrt u + u * (1 / (2 * Real.sqrt u))) u :=
      (hasDerivAt_id u).mul (Real.hasDerivAt_sqrt hu.ne')
    have hval : 1 * Real.sqrt u + u * (1 / (2 * Real.sqrt u)) = (3 / 2 : ℝ) * Real.sqrt |u| := by
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
      have hne : Real.sqrt u ≠ 0 := Real.sqrt_ne_zero'.mpr hu
      rw [abs_of_pos hu]; field_simp; nlinarith
    exact (h_ev.congr_of_eventuallyEq hfilt).congr_deriv hval

private lemma contDiff_two_phiC2 : ContDiff ℝ 2 phiC2 := by
  have hd1 : Differentiable ℝ phiC2 := fun u ↦ (hasDerivAt_phiC2 u).differentiableAt
  have hd2 : Differentiable ℝ (deriv phiC2) := by
    rw [show deriv phiC2 = fun u ↦ u * Real.sqrt |u| from funext fun u ↦ (hasDerivAt_phiC2 u).deriv]
    exact fun u ↦ (hasDerivAt_phiC2' u).differentiableAt
  have hderiv2 : deriv (deriv phiC2) = fun u ↦ (3 / 2 : ℝ) * Real.sqrt |u| := by
    rw [show deriv phiC2 = fun u ↦ u * Real.sqrt |u| from funext fun u ↦ (hasDerivAt_phiC2 u).deriv]
    exact funext fun u ↦ (hasDerivAt_phiC2' u).deriv
  have hcont1 : ContDiff ℝ 1 (deriv phiC2) :=
    contDiff_one_iff_deriv.2 ⟨hd2, by rw [hderiv2]; fun_prop⟩
  exact contDiff_succ_iff_deriv.2 ⟨hd1, by simp, hcont1⟩

/-- $C^2$ (non-$C^3$) 1-stage optimal control problem ($n = m = l = N = 1$) with $f(x, u) = 0$,
$c(x, u) = -1$, $p(x) = 0$, and $q(x, u) = \frac{1}{2} u^2 + \frac{2}{5} u^2 \sqrt{|u|}$. -/
noncomputable def problemC2 : OptimalControlProblem 1 1 1 1 where
  f := fun _ _ _ ↦ 0
  c := fun _ _ _ ↦ -1
  q := fun _ u ↦ (1 / 2 : ℝ) * (u 0) ^ 2 + phiC2 (u 0)
  p := fun _ ↦ 0

private lemma problemC2_isC2 : problemC2.IsC2 := by
  refine ⟨contDiff_const, contDiff_const, ?_, contDiff_const⟩
  change ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
    (1 / 2 : ℝ) * (projU1 p) ^ 2 + phiC2 (projU1 p))
  exact ((projU1.contDiff.pow 2).const_smul (1 / 2 : ℝ)).add
    (contDiff_two_phiC2.comp projU1.contDiff)

private lemma problemC2_q_derivs (x u : Fin 1 → ℝ) :
    partialGradU problemC2.q x u = (fun _ ↦ u 0 + u 0 * Real.sqrt |u 0|) ∧
      partialHessUU problemC2.q x u =
        Matrix.of (fun _ _ ↦ 1 + (3 / 2 : ℝ) * Real.sqrt |u 0|) := by
  have hq1 : ∀ p : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      HasFDerivAt (Function.uncurry problemC2.q)
        ((0 : ℝ) • projX1 + (p.2 0 + p.2 0 * Real.sqrt |p.2 0|) • projU1) p := fun p ↦ by
    have h1 := ((projU1.hasFDerivAt (x := p)).pow 2).const_smul (1 / 2 : ℝ)
    have h2 := (hasDerivAt_phiC2 (p.2 0)).comp_hasFDerivAt p projU1.hasFDerivAt
    refine (h1.add h2).congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩; simp [projU1_apply]; ring
  have hq2 : HasFDerivAt (fderiv ℝ (Function.uncurry problemC2.q))
      (((0 : ℝ) • projX1 + (0 : ℝ) • projU1).smulRight projX1 +
        ((0 : ℝ) • projX1 + (1 + (3 / 2 : ℝ) * Real.sqrt |u 0|) • projU1).smulRight projU1)
      (x, u) := by
    rw [show fderiv ℝ (Function.uncurry problemC2.q) =
      fun p ↦ (p.2 0 + p.2 0 * Real.sqrt |p.2 0|) • projU1 from
      funext fun p ↦ by simpa [zero_smul, zero_add] using (hq1 p).fderiv]
    have hd : HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0 + p.2 0 * Real.sqrt |p.2 0|)
        ((1 + (3 / 2 : ℝ) * Real.sqrt |u 0|) • projU1) (x, u) := by
      have ha := projU1.hasFDerivAt (x := (x, u))
      have hb := (hasDerivAt_phiC2' (u 0)).comp_hasFDerivAt (x, u) projU1.hasFDerivAt
      refine (ha.add hb).congr_fderiv ?_
      rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩; simp [projU1_apply]; ring
    refine (hd.smul_const projU1).congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨w1, w2⟩
    simp [projU1_apply]
  obtain ⟨_, hgu⟩ := partialGrad1_eq (hq1 (x, u))
  obtain ⟨_, _, huu⟩ := partialHess1_eq hq2
  exact ⟨hgu, huu⟩

private lemma problemC2_zero_derivs (x u : Fin 1 → ℝ) :
    gradVec problemC2.p x = 0 ∧ hessianMat problemC2.p x = 0 ∧
      jacobianX problemC2.c x u = 0 ∧ jacobianU problemC2.c x u = 0 ∧
      tensorXX problemC2.c x u = 0 ∧ tensorUU problemC2.c x u = 0 ∧
      jacobianX problemC2.f x u = 0 ∧ jacobianU problemC2.f x u = 0 ∧
      tensorXX problemC2.f x u = 0 ∧ tensorUU problemC2.f x u = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; simp [gradVec_apply, problemC2]
  · ext i j; simp [hessianMat_apply, problemC2]
  · ext a i; simp [jacobianX_apply, problemC2, Function.uncurry_def]
  · ext a j; simp [jacobianU_apply, problemC2, Function.uncurry_def]
  · ext a i j; simp [tensorXX_apply, partialHessXX_apply, problemC2, Function.uncurry_def]
  · ext a j l; simp [tensorUU_apply, partialHessUU_apply, problemC2, Function.uncurry_def]
  · ext a i; simp [jacobianX_apply, problemC2, Function.uncurry_def]
  · ext a j; simp [jacobianU_apply, problemC2, Function.uncurry_def]
  · ext a i j; simp [tensorXX_apply, partialHessXX_apply, problemC2, Function.uncurry_def]
  · ext a j l; simp [tensorUU_apply, partialHessUU_apply, problemC2, Function.uncurry_def]

private lemma problemC2_step_u {u0 s0 y0 : ℝ} (hy0 : 0 < y0) :
    let uVec : Fin 1 → ℝ := fun _ ↦ u0
    let Q := problemC2.stageQModel 0 uVec (fun _ ↦ s0) 0 0
    (feasHatQOfQ Q (fun _ ↦ s0) (problemC2.compResidual 1 0 uVec (fun _ ↦ s0))).hatQuu =
        Matrix.of (fun _ _ ↦ 1 + (3 / 2 : ℝ) * Real.sqrt |u0|) ∧
      (feasCoeffsOfQ Q (fun _ ↦ s0)
        (problemC2.compResidual 1 0 uVec (fun _ ↦ s0))).alpha 0 =
        -(u0 + u0 * Real.sqrt |u0|) / (1 + (3 / 2 : ℝ) * Real.sqrt |u0|) ∧
      (infeasHatQOfQ Q (fun _ ↦ s0) (fun _ ↦ y0) (infeasElimResidual (fun _ ↦ s0)
        (problemC2.primalResidual 0 uVec (fun _ ↦ y0))
        (dualResidual 1 (fun _ ↦ s0) (fun _ ↦ y0)))).hatQuu =
        Matrix.of (fun _ _ ↦ 1 + (3 / 2 : ℝ) * Real.sqrt |u0|) ∧
      (infeasCoeffsOfQ Q (fun _ ↦ s0) (fun _ ↦ y0)
        (problemC2.primalResidual 0 uVec (fun _ ↦ y0))
        (dualResidual 1 (fun _ ↦ s0) (fun _ ↦ y0))).alpha 0 =
        -(u0 + u0 * Real.sqrt |u0|) / (1 + (3 / 2 : ℝ) * Real.sqrt |u0|) := by
  intro uVec Q
  have hC2 := problemC2_isC2
  have hZ := problemC2_zero_derivs 0 uVec
  obtain ⟨hqu, hquu⟩ := problemC2_q_derivs 0 uVec
  have hq1 := hC2.2.2.1.differentiable (by norm_num) (0, uVec)
  have hc1 := hC2.2.1.differentiable (by norm_num) (0, uVec)
  have hQu : Q.Qu = fun _ ↦ u0 + u0 * Real.sqrt |u0| := by
    ext i; simp [Q, stageQModel, problemC2.stageLagrangianU_eq _ hq1 hc1, hqu, hZ.2.2.2.1,
      hZ.2.2.2.2.2.2.2.1]; rfl
  have hQuu : Q.Quu = Matrix.of (fun _ _ ↦ 1 + (3 / 2 : ℝ) * Real.sqrt |u0|) := by
    rw [show Q.Quu = (problemC2.stageQModel 0 uVec (fun _ ↦ s0) 0 0).Quu from rfl, stageQModel_Quu,
      problemC2.stageLagrangianUU_eq hC2, hquu, hZ.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.1,
      hZ.2.2.2.2.2.2.2.2.2]
    ext i j; simp; rfl
  have hQsu : Q.Qsu = 0 := hZ.2.2.2.1
  have hQus : Q.Qus = 0 := by rw [StageQModel.Qus_def, hQsu]; simp
  have hQs : Q.Qs = fun _ ↦ -1 := rfl
  have hH_f : (feasHatQOfQ Q (fun _ ↦ s0)
      (problemC2.compResidual 1 0 uVec (fun _ ↦ s0))).hatQuu =
      Matrix.of (fun _ _ ↦ 1 + (3 / 2 : ℝ) * Real.sqrt |u0|) := by
    simp [feasHatQOfQ_def, hQus, hQuu]
  have hH_i : (infeasHatQOfQ Q (fun _ ↦ s0) (fun _ ↦ y0)
      (infeasElimResidual (fun _ ↦ s0) (problemC2.primalResidual 0 uVec (fun _ ↦ y0))
        (dualResidual 1 (fun _ ↦ s0) (fun _ ↦ y0)))).hatQuu =
      Matrix.of (fun _ _ ↦ 1 + (3 / 2 : ℝ) * Real.sqrt |u0|) := by
    simp [infeasHatQOfQ, hQus, hQuu]
  have hpos : 0 < 1 + (3 / 2 : ℝ) * Real.sqrt |u0| := by linarith [Real.sqrt_nonneg |u0|]
  have hdenom : (1 + (3 / 2 : ℝ) * Real.sqrt |u0|) ≠ 0 := hpos.ne'
  have hinv_H : (Matrix.of (fun _ _ : Fin 1 ↦ 1 + (3 / 2 : ℝ) * Real.sqrt |u0|))⁻¹ =
      Matrix.of (fun _ _ ↦ (1 + (3 / 2 : ℝ) * Real.sqrt |u0|)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.mul_apply, mul_inv_cancel₀ hdenom]
  have hC_unit : IsUnit (diagMat Q.Qs) := by
    rw [hQs]; exact (isUnit_diagMat_iff _).2 fun _ ↦ by norm_num
  have hH_f_pd : (feasHatQOfQ Q (fun _ ↦ s0)
      (problemC2.compResidual 1 0 uVec (fun _ ↦ s0))).hatQuu.PosDef := by
    rw [hH_f, posDef_fin1_iff]; exact hpos
  have hH_i_pd : (infeasHatQOfQ Q (fun _ ↦ s0) (fun _ ↦ y0)
      (infeasElimResidual (fun _ ↦ s0) (problemC2.primalResidual 0 uVec (fun _ ↦ y0))
        (dualResidual 1 (fun _ ↦ s0) (fun _ ↦ y0)))).hatQuu.PosDef := by
    rw [hH_i, posDef_fin1_iff]; exact hpos
  have halpha_f : (feasCoeffsOfQ Q (fun _ ↦ s0)
      (problemC2.compResidual 1 0 uVec (fun _ ↦ s0))).alpha 0 =
      -(u0 + u0 * Real.sqrt |u0|) / (1 + (3 / 2 : ℝ) * Real.sqrt |u0|) := by
    rw [feasCoeffsOfQ_alpha_eq hC_unit hH_f_pd.isUnit, hH_f, hinv_H, feasHatQOfQ_def]
    simp [hQus, hQu, mulVec, dotProduct, div_eq_mul_inv]; ring
  have halpha_i : (infeasCoeffsOfQ Q (fun _ ↦ s0) (fun _ ↦ y0)
      (problemC2.primalResidual 0 uVec (fun _ ↦ y0))
      (dualResidual 1 (fun _ ↦ s0) (fun _ ↦ y0))).alpha 0 =
      -(u0 + u0 * Real.sqrt |u0|) / (1 + (3 / 2 : ℝ) * Real.sqrt |u0|) := by
    rw [infeasCoeffsOfQ_alpha_eq Q _ _ _ _ (fun _ ↦ hy0) hH_i_pd, hH_i, hinv_H, infeasHatQOfQ]
    simp [hQus, hQu, mulVec, dotProduct, div_eq_mul_inv]; ring
  exact ⟨hH_f, halpha_f, hH_i, halpha_i⟩

/-- **Erratum 1 (Feasible-IPDDP, `ms.tex` lines 179, 189, 449–469)**: Under $C^2$ regularity alone
(even with strict primal-dual feasibility of $w$ and $w^+$, $F(w^\star, 1) = 0$, Assumption 2 at
both $w^\star$ and every iterate $w$, and Assumption 1 at $\mu = 0$), Theorem 2 fails: `problemC2`
has $u^+ - u^\star = \Theta(|u|^{3/2})$. -/
theorem counterexample_thm2_requires_C3 :
    let wStar : FeasTuple 1 1 1 1 := (0, 0, fun _ _ ↦ 1)
    problemC2.IsC2 ∧
    problemC2.IsStrictPrimalDualFeasible wStar ∧
    problemC2.feasStationarityMap 1 wStar = 0 ∧
    problemC2.SatisfiesAssumption2Feas 1 wStar ∧
    problemC2.SatisfiesAssumption1 0 0 0 0 0 ∧
    ¬ ∃ M ≥ 0, ∃ ε > 0, ∀ w : FeasTuple 1 1 1 1,
      problemC2.IsStrictPrimalDualFeasible w → problemC2.SatisfiesAssumption2Feas 1 w →
      w.x 0 = wStar.x 0 → ‖w - wStar‖ ≤ ε →
      let wPlus := problemC2.feasForwardPass 1 w
      problemC2.IsStrictPrimalDualFeasible wPlus →
        ‖wPlus - wStar‖ ≤ M * ‖w - wStar‖ ^ 2 := by
  intro wStar
  have hC2 := problemC2_isC2
  have hZ := problemC2_zero_derivs 0 0
  have hstep0 := problemC2_step_u zero_lt_one (u0 := 0) (s0 := 1)
  have hV1f : problemC2.feasValueModel 1 wStar (Fin.last 1) = (0, 0) := by
    rw [feasValueModel_last]
    exact Prod.ext (by simpa [wStar] using hZ.1) (by simpa [wStar] using hZ.2.1)
  have hQ0 := (problemC2_q_derivs 0 0).1
  have hstat : problemC2.feasStationarityMap 1 wStar = 0 := by
    rw [feasStationarityMap_eq_zero_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [Fin.eq_zero t, feasQ_def, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV1f]
      have hq1 := hC2.2.2.1.differentiable (by norm_num) (0, 0)
      have hc1 := hC2.2.1.differentiable (by norm_num) (0, 0)
      ext i; simp [stageQModel, wStar, problemC2.stageLagrangianU_eq _ hq1 hc1, hQ0, hZ.2.2.2.1,
        hZ.2.2.2.2.2.2.2.1]
    · ext i; simp [wStar, compResidual_apply, problemC2]
  have has2 : problemC2.SatisfiesAssumption2Feas 1 wStar := by
    rw [satisfiesAssumption2Feas_iff]
    intro t
    rw [Fin.eq_zero t, feasHatQ_def, feasQ_def, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV1f]
    have hst : (feasHatQOfQ (problemC2.stageQModel 0 0 (fun _ ↦ 1) 0 0) (fun _ ↦ 1)
        (problemC2.compResidual 1 0 0 (fun _ ↦ 1))).hatQuu =
        Matrix.of (fun _ _ ↦ 1 + (3 / 2 : ℝ) * Real.sqrt |0|) := hstep0.1
    have hq : (feasHatQOfQ (problemC2.stageQModel 0 0 (fun _ ↦ 1) 0 0) (fun _ ↦ 1)
        (problemC2.compResidual 1 0 0 (fun _ ↦ 1))).hatQuu.PosDef := by
      rw [hst, posDef_fin1_iff]; norm_num
    simpa [wStar] using hq
  have has1 : problemC2.SatisfiesAssumption1 0 0 0 0 0 := by
    have hq1 := hC2.2.2.1.differentiable (by norm_num) (0, 0)
    have hc1 := hC2.2.1.differentiable (by norm_num) (0, 0)
    have hq_0 := problemC2_q_derivs 0 0
    have hlX : problemC2.stageLagrangianX 0 0 0 = 0 := by
      rw [problemC2.stageLagrangianX_eq 0 hq1 hc1, hZ.2.2.1]
      have h1 := ((projU1.hasFDerivAt (x := (0, 0))).pow 2).const_smul (1 / 2 : ℝ)
      have h2 := (hasDerivAt_phiC2 0).comp_hasFDerivAt (0, 0) projU1.hasFDerivAt
      have hfd : HasFDerivAt (Function.uncurry problemC2.q)
          ((0 : ℝ) • projX1 + (0 : ℝ) • projU1) (0, 0) := by
        refine (h1.add h2).congr_fderiv ?_
        rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩; simp [projU1_apply]
      have h0 : partialGradX problemC2.q 0 0 = fun _ ↦ (0 : ℝ) := (partialGrad1_eq hfd).1
      ext i; simp [h0]
    have hlU : problemC2.stageLagrangianU 0 0 0 = 0 := by
      rw [problemC2.stageLagrangianU_eq 0 hq1 hc1, hq_0.1, hZ.2.2.2.1]; ext i; simp
    have hlUU : problemC2.stageLagrangianUU 0 0 0 = Matrix.of (fun _ _ ↦ 1) := by
      rw [problemC2.stageLagrangianUU_eq hC2, hq_0.2, hZ.2.2.2.2.2.1]; ext i j; simp
    refine ⟨?_, fun _ _ ↦ by simp [problemC2], fun dx du hcrit hne ↦ ?_⟩
    · rw [isKKT_iff, isPerturbedKKT_iff]
      refine ⟨fun _ ↦ by simp [gradLagrangianX_def, hlX, hZ.2.2.2.2.2.2.1],
        by simp [gradLagrangianXN_def, hZ.1],
        fun _ ↦ by simp [gradLagrangianU_def, hlU, hZ.2.2.2.2.2.2.2.1],
        by simp [gradLagrangianLambda0_def],
        fun _ ↦ by ext i; simp [gradLagrangianLambdaSucc_def, problemC2],
        fun _ ↦ by ext i; simp [compResidual_apply],
        fun _ _ ↦ by simp [problemC2], fun _ ↦ le_rfl⟩
    · have hdx0 : dx = 0 := funext fun t ↦ by
        fin_cases t
        · exact hcrit.1
        · change dx (0 : Fin 1).succ = 0
          rw [hcrit.2.1 0, show (0 : Fin 2 → Fin 1 → ℝ) (0 : Fin 1).castSucc = 0 from rfl,
            show (0 : Fin 1 → Fin 1 → ℝ) 0 = 0 from rfl,
            hZ.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.1]; simp
      have hdu : du ≠ 0 := hne.elim (fun h ↦ absurd hdx0 h) id
      have hdu0 : du 0 0 ≠ 0 := fun h0 ↦ hdu (funext fun t ↦ funext fun i ↦ by
        rw [Fin.eq_zero t, Fin.eq_zero i]; exact h0)
      rw [lagrangianQuadForm_def, hdx0]
      suffices du 0 0 ≠ 0 by simpa [hlUU, dotProduct, Matrix.mulVec]
      exact hdu0
  refine ⟨hC2, ⟨fun _ _ ↦ by simp [problemC2], fun _ _ ↦ zero_lt_one,
      fun _ ↦ by ext i; simp [problemC2, wStar]⟩, hstat, has2, has1, ?_⟩
  rintro ⟨M, hM0, ε, hε, hconv⟩
  let δ : ℝ := min ε (min 1 (1 / (100 * (M + 1) ^ 2)))
  have hδ : 0 < δ := lt_min hε (lt_min zero_lt_one (by positivity))
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_M : Real.sqrt δ ≤ 1 / (10 * (M + 1)) := by
    have hle : δ ≤ (1 / (10 * (M + 1))) ^ 2 := by
      refine ((min_le_right _ _).trans (min_le_right _ _)).trans_eq ?_
      simp only [one_div, inv_pow]; ring
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  let w : FeasTuple 1 1 1 1 := (0, fun _ _ ↦ δ, fun _ _ ↦ 1)
  have hnorm_w : ‖w - wStar‖ = δ := by
    change max ‖(0 : Fin 2 → Fin 1 → ℝ) - 0‖
      (max ‖(fun _ _ : Fin 1 ↦ δ) - 0‖ ‖(fun _ _ : Fin 1 ↦ (1 : ℝ)) - fun _ _ ↦ 1‖) = δ
    simp [hδ.le]
  have hw_strict : problemC2.IsStrictPrimalDualFeasible w :=
    ⟨fun _ _ ↦ by simp [problemC2], fun _ _ ↦ zero_lt_one,
      fun _ ↦ by ext i; simp [problemC2, w]⟩
  have hV1w : problemC2.feasValueModel 1 w (Fin.last 1) = (0, 0) := by
    rw [feasValueModel_last]
    exact Prod.ext (by simpa [w] using hZ.1) (by simpa [w] using hZ.2.1)
  have hw_as2 : problemC2.SatisfiesAssumption2Feas 1 w := by
    rw [satisfiesAssumption2Feas_iff]
    intro t
    rw [Fin.eq_zero t, feasHatQ_def, feasQ_def, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV1w]
    have hst := (problemC2_step_u zero_lt_one (u0 := δ) (s0 := 1)).1
    change (feasHatQOfQ (problemC2.stageQModel 0 (fun _ ↦ δ) (fun _ ↦ 1) 0 0) (fun _ ↦ 1)
      (problemC2.compResidual 1 0 (fun _ ↦ δ) (fun _ ↦ 1))).hatQuu.PosDef
    rw [hst, posDef_fin1_iff]
    simp only [Matrix.of_apply]
    linarith [Real.sqrt_nonneg |δ|]
  have hfp := problemC2.feasForwardPass_eq 1 w
  have hwPlus_strict : problemC2.IsStrictPrimalDualFeasible (problemC2.feasForwardPass 1 w) := by
    have hbw : (problemC2.feasForwardPass 1 w).x 0 - w.x 0 = 0 := by rw [hfp.1, sub_self]
    refine ⟨fun _ _ ↦ by simp [problemC2], fun t i ↦ ?_, hfp.2.2.2⟩
    rw [Fin.eq_zero t, Fin.eq_zero i, hfp.2.2.1 0, feasDualPolicy_def,
      show (0 : Fin 1).castSucc = 0 from rfl, hbw, Matrix.mulVec_zero, add_zero, one_smul]
    have hC_unit : IsUnit (diagMat (problemC2.feasQ 1 w 0).Qs) := by
      change IsUnit (diagMat (problemC2.c (w.x 0) (w.u 0)))
      exact (isUnit_diagMat_iff _).2 fun _ ↦ by simp [problemC2]
    have hH_unit : IsUnit (problemC2.feasHatQ 1 w 0).hatQuu :=
      ((satisfiesAssumption2Feas_iff _ _ _).1 hw_as2 0).isUnit
    have heta := feasCoeffsOfQ_eta_eq hC_unit hH_unit
    have hr0 : problemC2.compResidual 1 (w.x 0) (w.u 0) (w.s 0) = 0 := by
      ext j; simp [problemC2, w, compResidual_apply]
    have hQsu0 : (problemC2.feasQ 1 w 0).Qsu = 0 := (problemC2_zero_derivs (w.x 0) (w.u 0)).2.2.2.1
    change w.s 0 0 + (problemC2.feasCoeffs 1 w 0).eta 0 > 0
    rw [show (0 : Fin 1).castSucc = 0 from rfl] at heta
    rw [feasCoeffs_def, show (0 : Fin 1).castSucc = 0 from rfl, heta, hr0, hQsu0]
    simp [w]
  have hquad := hconv w hw_strict hw_as2 rfl (hnorm_w ▸ min_le_left _ _) hwPlus_strict
  have hstepw := problemC2_step_u zero_lt_one (u0 := δ) (s0 := 1)
  have hwu : (problemC2.feasForwardPass 1 w).u 0 0 =
      ((1 / 2 : ℝ) * δ * Real.sqrt δ) / (1 + (3 / 2 : ℝ) * Real.sqrt δ) := by
    rw [hfp.2.1 0, feasControlPolicy_def, feasCoeffs_def, feasQ_def,
      show (0 : Fin 1).succ = Fin.last 1 from rfl, hV1w]
    have hbw : (problemC2.feasForwardPass 1 w).x 0 - w.x 0 = 0 := by rw [hfp.1, sub_self]
    have hx0' : w.x 0 = 0 := rfl
    have hu0' : w.u 0 = fun _ ↦ δ := rfl
    have hs0' : w.s 0 = fun _ ↦ 1 := rfl
    rw [show (0 : Fin 1).castSucc = 0 from rfl, hbw, Matrix.mulVec_zero, add_zero, one_smul,
      Pi.add_apply, hx0', hu0', hs0']
    dsimp only
    have ha := hstepw.2.1
    rw [abs_of_pos hδ] at ha
    rw [ha]
    have hden : 1 + (3 / 2 : ℝ) * Real.sqrt δ ≠ 0 := by positivity
    field_simp; ring
  have hnorm_plus : ((1 / 5 : ℝ) * δ * Real.sqrt δ) ≤ ‖problemC2.feasForwardPass 1 w - wStar‖ := by
    have hcomp : ‖(problemC2.feasForwardPass 1 w - wStar).u 0 0‖ ≤
        ‖problemC2.feasForwardPass 1 w - wStar‖ :=
      (norm_le_pi_norm ((problemC2.feasForwardPass 1 w - wStar).u 0) 0).trans
        ((norm_le_pi_norm (problemC2.feasForwardPass 1 w - wStar).u 0).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
    change |(problemC2.feasForwardPass 1 w).u 0 0 - 0| ≤ _ at hcomp
    rw [sub_zero] at hcomp
    have hval : ((1 / 5 : ℝ) * δ * Real.sqrt δ) ≤ |(problemC2.feasForwardPass 1 w).u 0 0| := by
      rw [hwu, abs_of_nonneg (by positivity)]
      have hden_le : 1 + (3 / 2 : ℝ) * Real.sqrt δ ≤ 5 / 2 := by
        linarith [Real.sqrt_le_one.2 hδ1]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hδ.le (Real.sqrt_nonneg δ)]
    exact hval.trans hcomp
  have hM_lt : M * δ ^ 2 < (1 / 5 : ℝ) * δ * Real.sqrt δ := by
    have hsq_r : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
    have hM_small : M * Real.sqrt δ < 1 / 5 := by
      have : M * Real.sqrt δ ≤ M / (10 * (M + 1)) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hδ_M hM0
      have : M / (10 * (M + 1)) < 1 / 5 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    calc M * δ ^ 2 = (M * Real.sqrt δ) * (δ * Real.sqrt δ) := by
          rw [mul_assoc, ← mul_assoc (Real.sqrt δ) δ, mul_comm (Real.sqrt δ) δ,
            mul_assoc, hsq_r, sq]
      _ < (1 / 5 : ℝ) * (δ * Real.sqrt δ) :=
          mul_lt_mul_of_pos_right hM_small (mul_pos hδ (Real.sqrt_pos.2 hδ))
      _ = (1 / 5 : ℝ) * δ * Real.sqrt δ := by ring
  rw [hnorm_w] at hquad
  linarith

/-- **Erratum 1 (Infeasible-IPDDP, `ms.tex` lines 179, 189, 626–648)**: On `problemC2`, Theorem 3
likewise fails under $C^2$ regularity alone even with Assumption 2 at both $w^\star$ and every
iterate $w$, and Assumption 1 at $\mu = 0$. -/
theorem counterexample_thm3_requires_C3 :
    let wStar : InfeasTuple 1 1 1 1 := (0, 0, fun _ _ ↦ 1, fun _ _ ↦ 1)
    problemC2.IsC2 ∧
    problemC2.IsStrictDualFeasible wStar ∧
    problemC2.infeasStationarityMap 1 wStar = 0 ∧
    problemC2.SatisfiesAssumption2Infeas 1 wStar ∧
    problemC2.SatisfiesAssumption1 0 0 0 0 0 ∧
    ¬ ∃ M ≥ 0, ∃ ε > 0, ∀ w : InfeasTuple 1 1 1 1,
      problemC2.IsStrictDualFeasible w → problemC2.SatisfiesAssumption2Infeas 1 w →
      w.x 0 = wStar.x 0 → ‖w - wStar‖ ≤ ε →
      let wPlus := problemC2.infeasForwardPass 1 w
      problemC2.IsStrictDualFeasible wPlus →
        ‖wPlus - wStar‖ ≤ M * ‖w - wStar‖ ^ 2 := by
  intro wStar
  have hC2 := problemC2_isC2
  have hZ := problemC2_zero_derivs 0 0
  have hIQ : ∀ x u s vx vxx, problemC2.infeasStageQModel x u s vx vxx =
      problemC2.stageQModel x u s vx vxx := fun _ _ _ _ _ ↦ rfl
  have hstep0 := problemC2_step_u zero_lt_one (u0 := 0) (s0 := 1) (y0 := 1)
  have hV1i : problemC2.infeasValueModel 1 wStar (Fin.last 1) = (0, 0) := by
    rw [infeasValueModel_last]
    exact Prod.ext (by simpa [wStar] using hZ.1) (by simpa [wStar] using hZ.2.1)
  have hQ0 := (problemC2_q_derivs 0 0).1
  have hstat : problemC2.infeasStationarityMap 1 wStar = 0 := by
    rw [infeasStationarityMap_eq_zero_iff]
    refine ⟨fun t ↦ ?_, fun _ ↦ by ext i; simp [wStar, primalResidual_apply, problemC2],
      fun _ ↦ by ext i; simp [wStar, dualResidual_apply]⟩
    rw [Fin.eq_zero t, infeasQ, hIQ, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV1i]
    have hq1 := hC2.2.2.1.differentiable (by norm_num) (0, 0)
    have hc1 := hC2.2.1.differentiable (by norm_num) (0, 0)
    ext i; simp [stageQModel, wStar, problemC2.stageLagrangianU_eq _ hq1 hc1, hQ0, hZ.2.2.2.1,
      hZ.2.2.2.2.2.2.2.1]
  have has2 : problemC2.SatisfiesAssumption2Infeas 1 wStar := by
    rw [satisfiesAssumption2Infeas_iff]
    intro t
    rw [Fin.eq_zero t, infeasHatQ, infeasQ, hIQ, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV1i]
    have hst : (infeasHatQOfQ (problemC2.stageQModel 0 0 (fun _ ↦ 1) 0 0) (fun _ ↦ 1) (fun _ ↦ 1)
        (infeasElimResidual (fun _ ↦ 1) (problemC2.primalResidual 0 0 (fun _ ↦ 1))
          (dualResidual 1 (fun _ ↦ 1) (fun _ ↦ 1)))).hatQuu =
        Matrix.of (fun _ _ ↦ 1 + (3 / 2 : ℝ) * Real.sqrt |0|) := hstep0.2.2.1
    have hq : (infeasHatQOfQ (problemC2.stageQModel 0 0 (fun _ ↦ 1) 0 0) (fun _ ↦ 1) (fun _ ↦ 1)
        (infeasElimResidual (fun _ ↦ 1) (problemC2.primalResidual 0 0 (fun _ ↦ 1))
          (dualResidual 1 (fun _ ↦ 1) (fun _ ↦ 1)))).hatQuu.PosDef := by
      rw [hst, posDef_fin1_iff]; norm_num
    simpa [wStar] using hq
  refine ⟨hC2, ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one,
      fun _ ↦ by ext i; simp [problemC2, wStar]⟩, hstat, has2,
      counterexample_thm2_requires_C3.2.2.2.2.1, ?_⟩
  rintro ⟨M, hM0, ε, hε, hconv⟩
  let δ : ℝ := min ε (min 1 (1 / (100 * (M + 1) ^ 2)))
  have hδ : 0 < δ := lt_min hε (lt_min zero_lt_one (by positivity))
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_M : Real.sqrt δ ≤ 1 / (10 * (M + 1)) := by
    have hle : δ ≤ (1 / (10 * (M + 1))) ^ 2 := by
      refine ((min_le_right _ _).trans (min_le_right _ _)).trans_eq ?_
      simp only [one_div, inv_pow]; ring
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  let w : InfeasTuple 1 1 1 1 := (0, fun _ _ ↦ δ, fun _ _ ↦ 1, fun _ _ ↦ 1)
  have hnorm_w : ‖w - wStar‖ = δ := by
    change max ‖(0 : Fin 2 → Fin 1 → ℝ) - 0‖ (max ‖(fun _ _ : Fin 1 ↦ δ) - 0‖
      (max ‖(fun _ _ : Fin 1 ↦ (1 : ℝ)) - fun _ _ ↦ 1‖
        ‖(fun _ _ : Fin 1 ↦ (1 : ℝ)) - fun _ _ ↦ 1‖)) = δ
    simp [hδ.le]
  have hw_strict : problemC2.IsStrictDualFeasible w :=
    ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ ↦ by ext i; simp [problemC2, w]⟩
  have hV1w : problemC2.infeasValueModel 1 w (Fin.last 1) = (0, 0) := by
    rw [infeasValueModel_last]
    exact Prod.ext (by simpa [w] using hZ.1) (by simpa [w] using hZ.2.1)
  have hw_as2 : problemC2.SatisfiesAssumption2Infeas 1 w := by
    rw [satisfiesAssumption2Infeas_iff]
    intro t
    rw [Fin.eq_zero t, infeasHatQ, infeasQ, hIQ, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV1w]
    have hst := (problemC2_step_u zero_lt_one (u0 := δ) (s0 := 1) (y0 := 1)).2.2.1
    change (infeasHatQOfQ (problemC2.stageQModel 0 (fun _ ↦ δ) (fun _ ↦ 1) 0 0) (fun _ ↦ 1)
      (fun _ ↦ 1) (infeasElimResidual (fun _ ↦ 1)
        (problemC2.primalResidual 0 (fun _ ↦ δ) (fun _ ↦ 1))
        (dualResidual 1 (fun _ ↦ 1) (fun _ ↦ 1)))).hatQuu.PosDef
    rw [hst, posDef_fin1_iff]; simp only [Matrix.of_apply]; linarith [Real.sqrt_nonneg |δ|]
  have hfp := problemC2.infeasForwardPass_eq 1 w
  have hwPlus_strict : problemC2.IsStrictDualFeasible (problemC2.infeasForwardPass 1 w) := by
    have hunit : IsUnit (infeasSystemMatrix (problemC2.infeasQ 1 w 0) (w.s 0) (w.y 0)) :=
      isUnit_infeasSystemMatrix _
        (rhat := infeasElimResidual (w.y 0)
          (problemC2.primalResidual (w.x 0) (w.u 0) (w.y 0))
          (dualResidual 1 (w.s 0) (w.y 0))) (fun _ ↦ zero_lt_one)
        ((satisfiesAssumption2Infeas_iff _ _ _).1 hw_as2 0)
    have hrp : problemC2.primalResidual (w.x 0) (w.u 0) (w.y 0) = 0 := by
      ext j; simp [problemC2, w, primalResidual_apply]
    have hrd : dualResidual 1 (w.s 0) (w.y 0) = 0 := by
      ext j; simp [w, dualResidual_apply]
    have hQsu0 : (problemC2.infeasQ 1 w 0).Qsu = 0 :=
      (problemC2_zero_derivs (w.x 0) (w.u 0)).2.2.2.1
    have hbw : (problemC2.infeasForwardPass 1 w).x 0 - w.x 0 = 0 := by rw [hfp.1, sub_self]
    refine ⟨fun t i ↦ ?_, fun t i ↦ ?_, hfp.2.2.2.2⟩
    · rw [Fin.eq_zero t, Fin.eq_zero i, hfp.2.2.1 0, infeasDualPolicy,
        show (0 : Fin 1).castSucc = 0 from rfl, hbw, Matrix.mulVec_zero, add_zero, one_smul]
      have heta := infeasCoeffsOfQ_eta_eq (problemC2.infeasQ 1 w 0) (w.s 0) (w.y 0)
        (problemC2.primalResidual (w.x 0) (w.u 0) (w.y 0)) (dualResidual 1 (w.s 0) (w.y 0))
        (fun _ ↦ zero_lt_one) hunit
      change w.s 0 0 + (problemC2.infeasCoeffs 1 w 0).eta 0 > 0
      rw [infeasCoeffs, show (0 : Fin 1).castSucc = 0 from rfl, heta, hrp, hrd, hQsu0]
      simp [w, infeasElimResidual_def]
    · rw [Fin.eq_zero t, Fin.eq_zero i, hfp.2.2.2.1 0, infeasSlackPolicy,
        show (0 : Fin 1).castSucc = 0 from rfl, hbw, Matrix.mulVec_zero, add_zero, one_smul]
      have hchi := infeasCoeffsOfQ_chi_eq (problemC2.infeasQ 1 w 0) (w.s 0) (w.y 0)
        (problemC2.primalResidual (w.x 0) (w.u 0) (w.y 0)) (dualResidual 1 (w.s 0) (w.y 0)) hunit
      change w.y 0 0 + (problemC2.infeasCoeffs 1 w 0).chi 0 > 0
      rw [infeasCoeffs, show (0 : Fin 1).castSucc = 0 from rfl, hchi, hrp, hQsu0]
      simp [w]
  have hquad := hconv w hw_strict hw_as2 rfl (hnorm_w ▸ min_le_left _ _) hwPlus_strict
  have hstepw := problemC2_step_u zero_lt_one (u0 := δ) (s0 := 1) (y0 := 1)
  have hwu : (problemC2.infeasForwardPass 1 w).u 0 0 =
      ((1 / 2 : ℝ) * δ * Real.sqrt δ) / (1 + (3 / 2 : ℝ) * Real.sqrt δ) := by
    rw [hfp.2.1 0, infeasControlPolicy, infeasCoeffs, infeasQ, hIQ,
      show (0 : Fin 1).succ = Fin.last 1 from rfl, hV1w]
    have hbw : (problemC2.infeasForwardPass 1 w).x 0 - w.x 0 = 0 := by rw [hfp.1, sub_self]
    have hx0' : w.x 0 = 0 := rfl
    have hu0' : w.u 0 = fun _ ↦ δ := rfl
    have hs0' : w.s 0 = fun _ ↦ 1 := rfl
    have hy0' : w.y 0 = fun _ ↦ 1 := rfl
    rw [show (0 : Fin 1).castSucc = 0 from rfl, hbw, Matrix.mulVec_zero, add_zero, one_smul,
      Pi.add_apply, hx0', hu0', hs0', hy0']
    dsimp only
    have ha := hstepw.2.2.2
    rw [abs_of_pos hδ] at ha
    rw [ha]
    have hden : 1 + (3 / 2 : ℝ) * Real.sqrt δ ≠ 0 := by positivity
    field_simp; ring
  have hnorm_plus :
      ((1 / 5 : ℝ) * δ * Real.sqrt δ) ≤ ‖problemC2.infeasForwardPass 1 w - wStar‖ := by
    have hcomp : ‖(problemC2.infeasForwardPass 1 w - wStar).u 0 0‖ ≤
        ‖problemC2.infeasForwardPass 1 w - wStar‖ :=
      (norm_le_pi_norm ((problemC2.infeasForwardPass 1 w - wStar).u 0) 0).trans
        ((norm_le_pi_norm (problemC2.infeasForwardPass 1 w - wStar).u 0).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
    change |(problemC2.infeasForwardPass 1 w).u 0 0 - 0| ≤ _ at hcomp
    rw [sub_zero] at hcomp
    have hval : ((1 / 5 : ℝ) * δ * Real.sqrt δ) ≤ |(problemC2.infeasForwardPass 1 w).u 0 0| := by
      rw [hwu, abs_of_nonneg (by positivity)]
      have hden_le : 1 + (3 / 2 : ℝ) * Real.sqrt δ ≤ 5 / 2 := by
        linarith [Real.sqrt_le_one.2 hδ1]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hδ.le (Real.sqrt_nonneg δ)]
    exact hval.trans hcomp
  have hM_lt : M * δ ^ 2 < (1 / 5 : ℝ) * δ * Real.sqrt δ := by
    have hsq_r : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
    have hM_small : M * Real.sqrt δ < 1 / 5 := by
      have : M * Real.sqrt δ ≤ M / (10 * (M + 1)) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hδ_M hM0
      have : M / (10 * (M + 1)) < 1 / 5 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    calc M * δ ^ 2 = (M * Real.sqrt δ) * (δ * Real.sqrt δ) := by
          rw [mul_assoc, ← mul_assoc (Real.sqrt δ) δ, mul_comm (Real.sqrt δ) δ,
            mul_assoc, hsq_r, sq]
      _ < (1 / 5 : ℝ) * (δ * Real.sqrt δ) :=
          mul_lt_mul_of_pos_right hM_small (mul_pos hδ (Real.sqrt_pos.2 hδ))
      _ = (1 / 5 : ℝ) * δ * Real.sqrt δ := by ring
  rw [hnorm_w] at hquad
  linarith

end Papers.arxiv_2004_12710
