module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Mayuresh Patil, and Craig Woolsey,
"Hermite-based, One-step, Variational and Galerkin Time Integrators for Mechanical Systems",
arXiv:2201.07327 (v1), https://arxiv.org/abs/2201.07327. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Variational.EulerLagrange
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variational Mechanics, Forced Discrete Mechanics, and Galerkin Time-Stepping Foundations

Formalization of Section 2 ("Background") of Harsh Sharma, Mayuresh Patil, and Craig Woolsey,
*Hermite-based, One-step, Variational and Galerkin Time Integrators for Mechanical Systems*
(`arXiv:2201.07327v1`, `main.tex`, lines 100–197):

1. **Continuous-time Lagrange–d'Alembert principle & forced Euler–Lagrange equations**:
   `autonomousAction`, `virtualWork`, `forcedELFunctional`, integration-by-parts first variation,
   Hilbert-space equivalence (`↔`) via `TauCeti.fundamental_lemma_calculus_of_variations_iff`, and
   `separableLagrangian` / `separableResidual` / `christoffelCovector` mass-matrix analysis.
2. **Forced discrete variational mechanics** (Subsection 2.1): `discreteVirtualWork`,
   `IsForcedDiscreteEulerLagrange`, `forcedDiscreteMomentumMinus`, `forcedDiscreteMomentumPlus`,
   discrete Lagrange–d'Alembert equivalence (`↔`), momentum-matching equivalence (`↔`), conservative
   `@[simp]` reductions, and scalar `ℝ` specializations.
3. **Abstract Petrov–Galerkin / Bubnov–Galerkin weak forms & `C⁰` ODE time-stepping** (2.2):
   `IsWeakSolution`, `IsPetrovGalerkinSolution`, orthogonality, Lax–Milgram well-posedness and Céa
   quasi-optimality via `IsCoercive.galerkinSolution`, finite-basis linear system equivalence, and
   multi-step continuous-Galerkin ODE integration (`odeResidual`, `subintervalPairing`,
   `IsContinuousGalerkinODESolution`, `globalPiecewiseApprox`, global `C⁰` continuity, and exact
   linear-decay `cG(1)` amplification).

## Main declarations

* Continuous mechanics: `autonomousAction`, `virtualWork`, `forcedELFunctional`,
  `hasDerivAt_autonomousAction`, `lagrangeDAlembert_variation_eq_integral_forcedELFunctional`,
  `lagrangeDAlembert_iff_forcedELFunctional_eq_zero`, `separableLagrangian`, `separableResidual`,
  `christoffelCovector`, `neg_forcedELFunctional_separableLagrangian`,
  `neg_forcedELFunctional_separableLagrangian_const_mass`,
  `forcedELFunctional_separableLagrangian_const_mass_eq_zero_iff`,
  `separableLagrangian_varying_mass_counterexample`.
* Forced discrete mechanics: `discreteVirtualWork`, `IsForcedDiscreteEulerLagrange`,
  `forcedDiscreteMomentumMinus`, `forcedDiscreteMomentumPlus`,
  `discreteLagrangeDAlembert_iff_isForcedDiscreteEulerLagrange`,
  `isForcedDiscreteEulerLagrange_iff_exists_momentum`, `scalarDiscreteVirtualWork`,
  `IsScalarForcedDiscreteEulerLagrange`, `scalarForcedDiscreteMomentumMinus`,
  `scalarForcedDiscreteMomentumPlus`,
  `discreteLagrangeDAlembert_iff_isScalarForcedDiscreteEulerLagrange`,
  `isScalarForcedDiscreteEulerLagrange_iff_exists_momentum`,
  `isScalarForcedDiscreteEulerLagrange_constantForce_parabola`.
* Galerkin & ODE time-stepping: `IsWeakSolution`, `IsPetrovGalerkinSolution`,
  `petrovGalerkin_orthogonality`, `existsUnique_isWeakSolution`,
  `existsUnique_isPetrovGalerkinSolution`,
  `norm_sub_le_of_isWeakSolution_of_isPetrovGalerkinSolution`, `petrovGalerkinMatrix`,
  `galerkinLoadVec`, `isPetrovGalerkinSolution_sum_iff_mulVec_eq`, `odeResidual`,
  `subintervalPairing`, `timeGridNode`, `localTrialApprox`, `globalPiecewiseApprox`,
  `IsContinuousGalerkinODESolution`, `continuousOn_globalPiecewiseApprox`,
  `exists_continuousGalerkinODESolution_linearDecay`.

## Source correspondence

* `main.tex` (, lines 100–197):
  * ,  (lines 105–120): `autonomousAction`, `virtualWork`,
    `forcedELFunctional`, `lagrangeDAlembert_iff_forcedELFunctional_eq_zero`,
    `separableLagrangian`, `separableResidual`, `christoffelCovector`,
    `neg_forcedELFunctional_separableLagrangian`,
    `forcedELFunctional_separableLagrangian_const_mass_eq_zero_iff`.
  * , ,  (lines 122–160):
    `discreteVirtualWork`, `IsForcedDiscreteEulerLagrange`, `forcedDiscreteMomentumMinus`,
    `forcedDiscreteMomentumPlus`, `discreteLagrangeDAlembert_iff_isForcedDiscreteEulerLagrange`,
    `isForcedDiscreteEulerLagrange_iff_exists_momentum`.
  * ,  and ODE continuous Galerkin (lines 162–197):
    `IsWeakSolution`, `IsPetrovGalerkinSolution`, `existsUnique_isPetrovGalerkinSolution`,
    `isPetrovGalerkinSolution_sum_iff_mulVec_eq`, `odeResidual`, `subintervalPairing`,
    `IsContinuousGalerkinODESolution`, `continuousOn_globalPiecewiseApprox`.

## Formalization Notes

* In `arXiv:2201.07327v1`, Section 2, line 118, $L(\mathbf{q}, \dot{\mathbf{q}}) =
  \frac{1}{2}\dot{\mathbf{q}}^\top \mathbb{M}(\mathbf{q})\dot{\mathbf{q}} - U(\mathbf{q})$ is
  referred to as separable with equations of motion $\mathbb{M}(\mathbf{q})\ddot{\mathbf{q}} +
  \partial_{\mathbf{q}} U(\mathbf{q}) - \mathbf{f}_L(\mathbf{q}, \dot{\mathbf{q}}) = \mathbf{0}$.
  A Lagrangian is separable when $\mathbb{M}$ is constant in $\mathbf{q}$ (as in every example of
  Sections 4–5); for position-dependent $\mathbb{M}(\mathbf{q})$, the Euler–Lagrange equation
  additionally contains the velocity-quadratic Christoffel term $\dot{\mathbb{M}}(\mathbf{q})
  \dot{\mathbf{q}} - \frac{1}{2}\partial_{\mathbf{q}}(\dot{\mathbf{q}}^\top \mathbb{M}(\mathbf{q})
  \dot{\mathbf{q}})$ (`neg_forcedELFunctional_separableLagrangian`,
  `separableLagrangian_varying_mass_counterexample`).
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Topology

namespace Papers.arxiv_2201_07327

open VariationalIntegrator

/-! ### 1. Continuous-Time Lagrange–d'Alembert Principle and Forced Euler–Lagrange Equations -/

section ContinuousLagrangeDAlembert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Autonomous action $\int_{t_{\mathrm{i}}}^{t_{\mathrm{f}}} L(q(t), \dot{q}(t))\,\mathrm{d}t$,
bridged to `TauCeti.lagrangianAction`. -/
noncomputable def autonomousAction (L : E × E → ℝ) (q : ℝ → E) (ti tf : ℝ) : ℝ :=
  TauCeti.lagrangianAction (fun _ ↦ L) q ti tf
theorem autonomousAction_def (L : E × E → ℝ) (q : ℝ → E) (ti tf : ℝ) :
    autonomousAction L q ti tf = ∫ t in ti..tf, L (q t, deriv q t) := by
  exact TauCeti.lagrangianAction_def (fun _ ↦ L) q ti tf
@[simp, grind =] theorem autonomousAction_same (L : E × E → ℝ) (q : ℝ → E) (t : ℝ) :
    autonomousAction L q t t = 0 := by exact TauCeti.lagrangianAction_same (fun _ ↦ L) q t
@[simp, grind =] theorem autonomousAction_zero_left (q : ℝ → E) (ti tf : ℝ) :
    autonomousAction 0 q ti tf = 0 := by simp [autonomousAction_def]
/-- `autonomousAction` agrees with `TauCeti.intervalAction` whenever `ti ≤ tf`. -/
theorem autonomousAction_eq_intervalAction (L : E × E → ℝ) (q : ℝ → E) {ti tf : ℝ} (ht : ti ≤ tf) :
    autonomousAction L q ti tf =
      TauCeti.intervalAction (fun p : ℝ × E × E ↦ L (p.2.1, p.2.2)) q ti tf := by
  exact (TauCeti.intervalAction_eq_lagrangianAction
    (fun p : ℝ × E × E ↦ L (p.2.1, p.2.2)) q ht).symm

/-- Continuous virtual work $\int_{t_{\mathrm{i}}}^{t_{\mathrm{f}}} \langle f_L(q(t), \dot{q}(t)),
\delta q(t) \rangle\,\mathrm{d}t$ along a variation `δq : ℝ → E`. -/
noncomputable def virtualWork (fL : E × E → E) (q δq : ℝ → E) (ti tf : ℝ) : ℝ :=
  ∫ t in ti..tf, ⟪fL (q t, deriv q t), δq t⟫_ℝ
theorem virtualWork_def (fL : E × E → E) (q δq : ℝ → E) (ti tf : ℝ) :
    virtualWork fL q δq ti tf = ∫ t in ti..tf, ⟪fL (q t, deriv q t), δq t⟫_ℝ := by rfl
@[simp, grind =] theorem virtualWork_same (fL : E × E → E) (q δq : ℝ → E) (t : ℝ) :
    virtualWork fL q δq t t = 0 := by simp [virtualWork_def]
@[simp, grind =] theorem virtualWork_zero_force (q δq : ℝ → E) (ti tf : ℝ) :
    virtualWork 0 q δq ti tf = 0 := by simp [virtualWork_def]
@[simp, grind =] theorem virtualWork_zero_var (fL : E × E → E) (q : ℝ → E) (ti tf : ℝ) :
    virtualWork fL q 0 ti tf = 0 := by simp [virtualWork_def]
@[simp, grind =] theorem virtualWork_smul_var (fL : E × E → E) (q : ℝ → E) (c : ℝ) (δq : ℝ → E)
    (ti tf : ℝ) : virtualWork fL q (c • δq) ti tf = c * virtualWork fL q δq ti tf := by
  rw [virtualWork_def, virtualWork_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by simp [real_inner_smul_right]

/-- Forced Euler–Lagrange covector residual $\partial_q L(q(t), \dot{q}(t)) -
\frac{\mathrm{d}}{\mathrm{d}t}\partial_{\dot{q}} L(q(t), \dot{q}(t)) +
\langle f_L(q(t), \dot{q}(t)), \cdot \rangle \in E^*$. -/
noncomputable def forcedELFunctional (L : E × E → ℝ) (fL : E × E → E) (q : ℝ → E)
    (t : ℝ) : StrongDual ℝ E :=
  fderiv ℝ (fun x ↦ L (x, deriv q t)) (q t) -
    deriv (fun s ↦ fderiv ℝ (fun v ↦ L (q s, v)) (deriv q s)) t + innerSL ℝ (fL (q t, deriv q t))
theorem forcedELFunctional_def (L : E × E → ℝ) (fL : E × E → E) (q : ℝ → E) (t : ℝ) :
    forcedELFunctional L fL q t = fderiv ℝ (fun x ↦ L (x, deriv q t)) (q t) -
      deriv (fun s ↦ fderiv ℝ (fun v ↦ L (q s, v)) (deriv q s)) t +
      innerSL ℝ (fL (q t, deriv q t)) := by rfl
@[simp, grind =] theorem forcedELFunctional_apply (L : E × E → ℝ) (fL : E × E → E) (q : ℝ → E)
    (t : ℝ) (w : E) : forcedELFunctional L fL q t w =
      fderiv ℝ (fun x ↦ L (x, deriv q t)) (q t) w -
        deriv (fun s ↦ fderiv ℝ (fun v ↦ L (q s, v)) (deriv q s)) t w +
        ⟪fL (q t, deriv q t), w⟫_ℝ := by rfl
@[simp, grind =] theorem forcedELFunctional_zero_force (L : E × E → ℝ) (q : ℝ → E) (t : ℝ) :
    forcedELFunctional L 0 q t = fderiv ℝ (fun x ↦ L (x, deriv q t)) (q t) -
      deriv (fun s ↦ fderiv ℝ (fun v ↦ L (q s, v)) (deriv q s)) t := by
  simp [forcedELFunctional_def]

private theorem continuousAt_deriv_of_contDiffAt_one {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {t : ℝ} (hg : ContDiffAt ℝ 1 g t) : ContinuousAt (deriv g) t :=
  (((hg.fderiv_right (m := 0) le_rfl).continuousAt).clm_apply continuousAt_const).congr
    (Eventually.of_forall fun _ ↦ fderiv_apply_one_eq_deriv)
private theorem fderiv_prod_split {L : E × E → ℝ} {q₀ v₀ : E} (hL : DifferentiableAt ℝ L (q₀, v₀))
    (δq δv : E) : fderiv ℝ L (q₀, v₀) (δq, δv) =
      fderiv ℝ (fun x ↦ L (x, v₀)) q₀ δq + fderiv ℝ (fun v ↦ L (q₀, v)) v₀ δv := by
  have h1 : HasFDerivAt (fun x ↦ L (x, v₀)) ((fderiv ℝ L (q₀, v₀)).comp (inl ℝ E E)) q₀ :=
    hL.hasFDerivAt.comp q₀ ((hasFDerivAt_id (𝕜 := ℝ) q₀).prodMk (hasFDerivAt_const v₀ q₀))
  have h2 : HasFDerivAt (fun v ↦ L (q₀, v)) ((fderiv ℝ L (q₀, v₀)).comp (inr ℝ E E)) v₀ :=
    hL.hasFDerivAt.comp v₀ ((hasFDerivAt_const q₀ v₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) v₀))
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    inl_apply, inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
private theorem continuousOn_fderiv_position {L : E × E → ℝ} {q : ℝ → E} {ti tf : ℝ}
    (hL : ContDiff ℝ 1 L) (hq : ∀ t ∈ Icc ti tf, ContDiffAt ℝ 1 q t) :
    ContinuousOn (fun t ↦ fderiv ℝ (fun x ↦ L (x, deriv q t)) (q t)) (Icc ti tf) := by
  have hjet : ContinuousOn (fun t ↦ (q t, deriv q t)) (Icc ti tf) := fun t ht ↦
    ((hq t ht).continuousAt.prodMk
      (continuousAt_deriv_of_contDiffAt_one (hq t ht))).continuousWithinAt
  have hcomp : Continuous (fun p : E × E ↦ (fderiv ℝ L p).comp (inl ℝ E E)) :=
    ((compL ℝ E (E × E) ℝ).flip (inl ℝ E E)).continuous.comp (hL.continuous_fderiv one_ne_zero)
  exact (hcomp.comp_continuousOn hjet).congr fun t _ ↦
    ((hL.differentiable one_ne_zero (q t, deriv q t)).hasFDerivAt.comp (q t)
      ((hasFDerivAt_id (𝕜 := ℝ) (q t)).prodMk (hasFDerivAt_const (deriv q t) (q t)))).fderiv

/-- **First variation of `autonomousAction` with integration by parts.** For `ti < tf`, a `C¹`
Lagrangian `L`, a `C¹` curve `q` on `[ti, tf]` with `C¹` momentum curve, and any `C¹` variation
`δq` on `[ti, tf]`, the action variation equals endpoint momentum pairings plus the integrated
Euler–Lagrange expression. -/
theorem hasDerivAt_autonomousAction {L : E × E → ℝ} {q δq : ℝ → E} {ti tf : ℝ} (hti : ti < tf)
    (hL : ContDiff ℝ 1 L) (hq : ∀ t ∈ Icc ti tf, ContDiffAt ℝ 1 q t)
    (hp : ∀ t ∈ Icc ti tf, ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ (fun v ↦ L (q s, v)) (deriv q s)) t)
    (hδq : ContDiffOn ℝ 1 δq (Icc ti tf)) :
    HasDerivAt (fun ε : ℝ ↦ autonomousAction L (fun t ↦ q t + ε • δq t) ti tf)
      (fderiv ℝ (fun v ↦ L (q tf, v)) (deriv q tf) (δq tf) -
        fderiv ℝ (fun v ↦ L (q ti, v)) (deriv q ti) (δq ti) +
        ∫ t in ti..tf, (fderiv ℝ (fun x ↦ L (x, deriv q t)) (q t) -
          deriv (fun s ↦ fderiv ℝ (fun v ↦ L (q s, v)) (deriv q s)) t) (δq t)) 0 := by
  let δq' := derivWithin δq (Icc ti tf)
  let F : ℝ → ℝ → ℝ := fun ε t ↦ L (q t + ε • δq t, deriv q t + ε • δq' t)
  let F' : ℝ → ℝ → ℝ := fun ε t ↦
    fderiv ℝ L (q t + ε • δq t, deriv q t + ε • δq' t) (δq t, δq' t)
  have hq_cont : ContinuousOn q (Icc ti tf) := fun t ht ↦ (hq t ht).continuousAt.continuousWithinAt
  have hq'_cont : ContinuousOn (deriv q) (Icc ti tf) :=
    fun t ht ↦ (continuousAt_deriv_of_contDiffAt_one (hq t ht)).continuousWithinAt
  have hδq'_cont : ContinuousOn δq' (Icc ti tf) :=
    hδq.continuousOn_derivWithin (uniqueDiffOn_Icc hti) le_rfl
  have hF'_cont : ContinuousOn F'.uncurry (Icc (-1 : ℝ) 1 ×ˢ Icc ti tf) := by
    have hsnd : MapsTo Prod.snd (Icc (-1 : ℝ) 1 ×ˢ Icc ti tf) (Icc ti tf) := fun _ hx ↦ hx.2
    have hq_p := hq_cont.comp continuousOn_snd hsnd
    have hq'_p := hq'_cont.comp continuousOn_snd hsnd
    have hδq_p := hδq.continuousOn.comp continuousOn_snd hsnd
    have hδq'_p := hδq'_cont.comp continuousOn_snd hsnd
    exact (((hL.continuous_fderiv one_ne_zero).comp_continuousOn
      ((hq_p.add (continuousOn_fst.smul hδq_p)).prodMk
        (hq'_p.add (continuousOn_fst.smul hδq'_p)))).clm_apply (hδq_p.prodMk hδq'_p))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_cont.norm
  have hF_int : ∀ ε : ℝ, IntervalIntegrable (F ε) volume ti tf := fun ε ↦
    (hL.continuous.comp_continuousOn
      ((hq_cont.add (continuousOn_const.smul hδq.continuousOn)).prodMk
        (hq'_cont.add (continuousOn_const.smul hδq'_cont)))).intervalIntegrable_of_Icc hti.le
  have hF'0_int : IntervalIntegrable (F' 0) volume ti tf :=
    (hF'_cont.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
      fun _ ht ↦ ⟨⟨by norm_num, by norm_num⟩, ht⟩).intervalIntegrable_of_Icc hti.le
  have hline : ∀ t ε, HasDerivAt (fun r : ℝ ↦ F r t) (F' ε t) ε := fun t ε ↦
    (hL.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε
      (by simpa using ((hasDerivAt_id ε).smul_const (δq t, δq' t)).const_add (q t, deriv q t))
  have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Icc (-1 : ℝ) 1) (bound := fun _ ↦ B)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun ε ↦ by
      simpa only [uIoc_of_le hti.le] using (hF_int ε).1.aestronglyMeasurable)
    (hF_int 0) (by simpa only [uIoc_of_le hti.le] using hF'0_int.1.aestronglyMeasurable)
    (Eventually.of_forall fun t ht ε hε ↦ by
      rw [uIoc_of_le hti.le] at ht
      exact hB (mem_image_of_mem (fun x : ℝ × ℝ ↦ ‖F'.uncurry x‖)
        (mk_mem_prod hε (Ioc_subset_Icc_self ht))))
    intervalIntegrable_const (Eventually.of_forall fun t _ ε _ ↦ hline t ε)).2
  have hact_eq : (fun ε : ℝ ↦ ∫ t in ti..tf, F ε t) =
      fun ε : ℝ ↦ autonomousAction L (fun t ↦ q t + ε • δq t) ti tf := by
    ext ε; rw [autonomousAction_def]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(Ioo_ae_eq_Ioc : (Ioo ti tf : Set ℝ) =ᵐ[volume] Ioc ti tf).mem_iff]
      with t ht htIoc
    rw [uIoc_of_le hti.le] at htIoc
    have htIoo := ht.2 htIoc; have htIcc := Ioo_subset_Icc_self htIoo
    have hq_d := ((hq t htIcc).differentiableAt one_ne_zero).hasDerivAt
    have hδq_d := ((hδq.differentiableOn one_ne_zero t htIcc).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds htIoo.1 htIoo.2)
    have hsum_d : deriv (fun r ↦ q r + ε • δq r) t = deriv q t + ε • δq' t :=
      (hq_d.fun_add (hδq_d.const_smul ε)).deriv
    dsimp only [F]; rw [hsum_d]
  rw [hact_eq] at hdom; refine hdom.congr_deriv ?_
  let p : ℝ → StrongDual ℝ E := fun s ↦ fderiv ℝ (fun v ↦ L (q s, v)) (deriv q s)
  have hp_cont : ContinuousOn p (Icc ti tf) := fun t ht ↦ (hp t ht).continuousAt.continuousWithinAt
  have hp'_cont : ContinuousOn (deriv p) (Icc ti tf) :=
    fun t ht ↦ (continuousAt_deriv_of_contDiffAt_one (hp t ht)).continuousWithinAt
  have hEL_int : IntervalIntegrable
      (fun t ↦ (fderiv ℝ (fun x ↦ L (x, deriv q t)) (q t) - deriv p t) (δq t)) volume ti tf :=
    (((continuousOn_fderiv_position hL hq).sub hp'_cont).clm_apply
      hδq.continuousOn).intervalIntegrable_of_Icc hti.le
  have hibp_int : IntervalIntegrable
      (fun t ↦ deriv p t (δq t) + p t (δq' t)) volume ti tf :=
    ((hp'_cont.clm_apply hδq.continuousOn).add
      (hp_cont.clm_apply hδq'_cont)).intervalIntegrable_of_Icc hti.le
  have hFTC : ∀ t ∈ Ioo ti tf,
      HasDerivAt (fun s ↦ p s (δq s)) (deriv p t (δq t) + p t (δq' t)) t := fun t ht ↦
    ((hp t (Ioo_subset_Icc_self ht)).differentiableAt one_ne_zero).hasDerivAt.clm_apply
      (((hδq.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hti.le
    (hp_cont.clm_apply hδq.continuousOn) hFTC hibp_int
  have hsplit : (∫ t in ti..tf, F' 0 t) =
      ∫ t in ti..tf, ((fderiv ℝ (fun x ↦ L (x, deriv q t)) (q t) - deriv p t) (δq t) +
        (deriv p t (δq t) + p t (δq' t))) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      simp only [F', zero_smul, add_zero, sub_apply]
      rw [fderiv_prod_split (hL.differentiable one_ne_zero (q t, deriv q t)) (δq t) (δq' t)]; ring
  rw [hsplit, intervalIntegral.integral_add hEL_int hibp_int, hibp]; ring

/-- Fixed-endpoint specialization of `hasDerivAt_autonomousAction` (`δq ti = 0`, `δq tf = 0`). -/
theorem hasDerivAt_autonomousAction_fixed_endpoints {L : E × E → ℝ} {q δq : ℝ → E} {ti tf : ℝ}
    (hti : ti < tf) (hL : ContDiff ℝ 1 L) (hq : ∀ t ∈ Icc ti tf, ContDiffAt ℝ 1 q t)
    (hp : ∀ t ∈ Icc ti tf, ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ (fun v ↦ L (q s, v)) (deriv q s)) t)
    (hδq : ContDiffOn ℝ 1 δq (Icc ti tf)) (hδq_ti : δq ti = 0) (hδq_tf : δq tf = 0) :
    HasDerivAt (fun ε : ℝ ↦ autonomousAction L (fun t ↦ q t + ε • δq t) ti tf)
      (∫ t in ti..tf, (fderiv ℝ (fun x ↦ L (x, deriv q t)) (q t) -
        deriv (fun s ↦ fderiv ℝ (fun v ↦ L (q s, v)) (deriv q s)) t) (δq t)) 0 := by
  have h := hasDerivAt_autonomousAction hti hL hq hp hδq
  rw [hδq_ti, hδq_tf, map_zero, map_zero, sub_zero, zero_add] at h; exact h

/-- **Integration-by-parts identity for the Lagrange–d'Alembert variation.** Along any `C¹`
variation `δq` on `[ti, tf]` (`ti < tf`) vanishing at `ti` and `tf`, the action variation plus
`virtualWork` equals `∫ t in ti..tf, forcedELFunctional L fL q t (δq t)`. -/
theorem lagrangeDAlembert_variation_eq_integral_forcedELFunctional {L : E × E → ℝ}
    {fL : E × E → E} {q δq : ℝ → E} {ti tf : ℝ} (hti : ti < tf) (hL : ContDiff ℝ 1 L)
    (hq : ∀ t ∈ Icc ti tf, ContDiffAt ℝ 1 q t)
    (hp : ∀ t ∈ Icc ti tf, ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ (fun v ↦ L (q s, v)) (deriv q s)) t)
    (hfL : ContinuousOn (fun t ↦ fL (q t, deriv q t)) (Icc ti tf))
    (hδq : ContDiffOn ℝ 1 δq (Icc ti tf)) (hδq_ti : δq ti = 0) (hδq_tf : δq tf = 0) :
    deriv (fun ε : ℝ ↦ autonomousAction L (fun t ↦ q t + ε • δq t) ti tf) 0 +
        virtualWork fL q δq ti tf = ∫ t in ti..tf, forcedELFunctional L fL q t (δq t) := by
  rw [(hasDerivAt_autonomousAction_fixed_endpoints hti hL hq hp hδq hδq_ti hδq_tf).deriv,
    virtualWork_def]
  have hp'_cont : ContinuousOn
      (deriv (fun s ↦ fderiv ℝ (fun v ↦ L (q s, v)) (deriv q s))) (Icc ti tf) :=
    fun t ht ↦ (continuousAt_deriv_of_contDiffAt_one (hp t ht)).continuousWithinAt
  have hint₁ : IntervalIntegrable (fun t ↦ (fderiv ℝ (fun x ↦ L (x, deriv q t)) (q t) -
      deriv (fun s ↦ fderiv ℝ (fun v ↦ L (q s, v)) (deriv q s)) t) (δq t)) volume ti tf :=
    (((continuousOn_fderiv_position hL hq).sub hp'_cont).clm_apply
      hδq.continuousOn).intervalIntegrable_of_Icc hti.le
  have hint₂ : IntervalIntegrable (fun t ↦ ⟪fL (q t, deriv q t), δq t⟫_ℝ) volume ti tf :=
    (hfL.inner hδq.continuousOn).intervalIntegrable_of_Icc hti.le
  rw [← intervalIntegral.integral_add hint₁ hint₂]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [forcedELFunctional_apply, sub_apply]

/-- **Continuous Lagrange–d'Alembert Principle (`↔`).** On a real Hilbert space `E`, for `ti < tf`,
a `C¹` Lagrangian `L`, a `C¹` trajectory `q` on `[ti, tf]` with `C¹` momentum curve, and continuous
external force along `q`, the Lagrange–d'Alembert variation vanishes for all fixed-endpoint `C¹`
variations on `[ti, tf]` iff `forcedELFunctional L fL q t = 0` for all `t ∈ Icc ti tf`. -/
theorem lagrangeDAlembert_iff_forcedELFunctional_eq_zero [CompleteSpace E] {L : E × E → ℝ}
    {fL : E × E → E} {q : ℝ → E} {ti tf : ℝ} (hti : ti < tf) (hL : ContDiff ℝ 1 L)
    (hq : ∀ t ∈ Icc ti tf, ContDiffAt ℝ 1 q t)
    (hp : ∀ t ∈ Icc ti tf, ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ (fun v ↦ L (q s, v)) (deriv q s)) t)
    (hfL : ContinuousOn (fun t ↦ fL (q t, deriv q t)) (Icc ti tf)) :
    (∀ δq : ℝ → E, ContDiffOn ℝ 1 δq (Icc ti tf) → δq ti = 0 → δq tf = 0 →
      deriv (fun ε : ℝ ↦ autonomousAction L (fun t ↦ q t + ε • δq t) ti tf) 0 +
        virtualWork fL q δq ti tf = 0) ↔ ∀ t ∈ Icc ti tf, forcedELFunctional L fL q t = 0 := by
  let R : ℝ → E := fun t ↦ (InnerProductSpace.toDual ℝ E).symm (forcedELFunctional L fL q t)
  have hp'_cont : ContinuousOn
      (deriv (fun s ↦ fderiv ℝ (fun v ↦ L (q s, v)) (deriv q s))) (Icc ti tf) :=
    fun t ht ↦ (continuousAt_deriv_of_contDiffAt_one (hp t ht)).continuousWithinAt
  have hR_cont : ContinuousOn R (Icc ti tf) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (((continuousOn_fderiv_position hL hq).sub hp'_cont).add
        ((innerSL ℝ).continuous.comp_continuousOn hfL))
  refine ⟨fun h t ht ↦ ?_, fun h δq hδq hti0 htf0 ↦ ?_⟩
  · have h0 := (TauCeti.fundamental_lemma_calculus_of_variations_iff hti hR_cont).1
      (fun δq hδq hti0 htf0 ↦ by
        rw [← h δq hδq hti0 htf0,
          lagrangeDAlembert_variation_eq_integral_forcedELFunctional hti hL hq hp hfL hδq hti0 htf0]
        exact intervalIntegral.integral_congr fun s _ ↦ by simp [R]) t ht
    exact (LinearIsometryEquiv.map_eq_zero_iff (InnerProductSpace.toDual ℝ E).symm).1 h0
  · rw [lagrangeDAlembert_variation_eq_integral_forcedELFunctional hti hL hq hp hfL hδq hti0 htf0,
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
        (uIcc_of_le hti.le ▸ fun t ht ↦ by simp [h t ht]), intervalIntegral.integral_zero]
end ContinuousLagrangeDAlembert

/-! ### 2. Kinetic-Minus-Potential Mechanical Lagrangians and Mass-Matrix Analysis -/

section SeparableMechanicalSystem
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mechanical Lagrangian $L(q, v) = \frac{1}{2}\langle v, M(q)v \rangle - U(q)$. -/
noncomputable def separableLagrangian (M : E → E →L[ℝ] E) (U : E → ℝ) (qv : E × E) : ℝ :=
  (1 / 2 : ℝ) * ⟪qv.2, M qv.1 qv.2⟫_ℝ - U qv.1
theorem separableLagrangian_def (M : E → E →L[ℝ] E) (U : E → ℝ) (qv : E × E) :
    separableLagrangian M U qv = (1 / 2 : ℝ) * ⟪qv.2, M qv.1 qv.2⟫_ℝ - U qv.1 := by rfl
@[simp, grind =] theorem separableLagrangian_apply (M : E → E →L[ℝ] E) (U : E → ℝ) (q v : E) :
    separableLagrangian M U (q, v) = (1 / 2 : ℝ) * ⟪v, M q v⟫_ℝ - U q := by rfl

/-- Mechanical residual vector $M(q)\ddot{q} + \nabla U(q) - f_L(q, \dot{q})$. -/
def separableResidual (M : E → E →L[ℝ] E) (gradU : E → E) (fL : E × E → E) (q q' q'' : E) : E :=
  M q q'' + gradU q - fL (q, q')
theorem separableResidual_def (M : E → E →L[ℝ] E) (gradU : E → E) (fL : E × E → E) (q q' q'' : E) :
    separableResidual M gradU fL q q' q'' = M q q'' + gradU q - fL (q, q') := by rfl
@[simp, grind =] theorem separableResidual_zero_force (M : E → E →L[ℝ] E) (gradU : E → E)
    (q q' q'' : E) : separableResidual M gradU 0 q q' q'' = M q q'' + gradU q := by
  simp [separableResidual_def]

/-- Velocity-quadratic **Christoffel covector**
$w \mapsto \langle (\mathrm{D}M(q)\dot{q})\dot{q}, w \rangle - \frac{1}{2}\langle \dot{q},
(\mathrm{D}M(q)w)\dot{q} \rangle$ for position-dependent mass `M : E → E →L[ℝ] E`. -/
noncomputable def christoffelCovector (M : E → E →L[ℝ] E) (q q' : E) : StrongDual ℝ E :=
  innerSL ℝ (fderiv ℝ M q q' q') - (1 / 2 : ℝ) • ((innerSL ℝ q').comp ((fderiv ℝ M q).flip q'))
theorem christoffelCovector_def (M : E → E →L[ℝ] E) (q q' : E) :
    christoffelCovector M q q' = innerSL ℝ (fderiv ℝ M q q' q') -
      (1 / 2 : ℝ) • ((innerSL ℝ q').comp ((fderiv ℝ M q).flip q')) := by rfl
@[simp, grind =] theorem christoffelCovector_apply (M : E → E →L[ℝ] E) (q q' w : E) :
    christoffelCovector M q q' w =
      ⟪fderiv ℝ M q q' q', w⟫_ℝ - (1 / 2 : ℝ) * ⟪q', fderiv ℝ M q w q'⟫_ℝ := by rfl
theorem christoffelCovector_const (M₀ : E →L[ℝ] E) (q q' : E) :
    christoffelCovector (fun _ : E ↦ M₀) q q' = 0 := by ext w; simp [christoffelCovector_apply]

/-- Velocity Fréchet derivative $\partial_v L(q, v) = \langle M(q)v, \cdot \rangle$ for pointwise
self-adjoint `M`. -/
theorem fderiv_velocity_separableLagrangian {M : E → E →L[ℝ] E} (U : E → ℝ)
    (hM_symm : ∀ x u w : E, ⟪u, M x w⟫_ℝ = ⟪M x u, w⟫_ℝ) (q v : E) :
    fderiv ℝ (fun w ↦ separableLagrangian M U (q, w)) v = innerSL ℝ (M q v) := by
  have hquad : HasFDerivAt (fun w : E ↦ ⟪w, M q w⟫_ℝ) ((2 : ℝ) • innerSL ℝ (M q v)) v :=
    ((hasFDerivAt_id (𝕜 := ℝ) v).inner ℝ (M q).hasFDerivAt).congr_fderiv (by
      ext w; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
        smul_eq_mul, id_eq]; rw [hM_symm q v w, real_inner_comm w (M q v)]; ring)
  exact (((hquad.const_mul (1 / 2 : ℝ)).sub (hasFDerivAt_const (U q) v)).congr_fderiv
    (by ext w; simp)).fderiv

/-- Position Fréchet derivative $\partial_q L(q, v)$ for `separableLagrangian M U`. -/
theorem fderiv_position_separableLagrangian {M : E → E →L[ℝ] E} {U : E → ℝ} {gradU : E → E}
    {q : E} (v : E) (hM : DifferentiableAt ℝ M q) (hU : HasFDerivAt U (innerSL ℝ (gradU q)) q) :
    fderiv ℝ (fun x ↦ separableLagrangian M U (x, v)) q =
      (1 / 2 : ℝ) • ((innerSL ℝ v).comp ((fderiv ℝ M q).flip v)) - innerSL ℝ (gradU q) := by
  have hMv : HasFDerivAt (fun x : E ↦ M x v) ((fderiv ℝ M q).flip v) q := by
    simpa only [comp_zero, zero_add] using hM.hasFDerivAt.clm_apply (hasFDerivAt_const v q)
  exact ((by simpa using ((innerSL ℝ v).hasFDerivAt.comp q hMv).const_mul (1 / 2 : ℝ) :
    HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * ⟪v, M x v⟫_ℝ) _ q).sub hU).fderiv

/-- **General Euler–Lagrange identity for `separableLagrangian M U` (position-dependent mass).** -/
theorem neg_forcedELFunctional_separableLagrangian {M : E → E →L[ℝ] E} {U : E → ℝ}
    {gradU : E → E} (fL : E × E → E) {q : ℝ → E} {t : ℝ}
    (hM_symm : ∀ x u w : E, ⟪u, M x w⟫_ℝ = ⟪M x u, w⟫_ℝ) (hM_diff : DifferentiableAt ℝ M (q t))
    (hU : HasFDerivAt U (innerSL ℝ (gradU (q t))) (q t))
    (hq : DifferentiableAt ℝ q t) (hq' : DifferentiableAt ℝ (deriv q) t) :
    -forcedELFunctional (separableLagrangian M U) fL q t =
      innerSL ℝ (separableResidual M gradU fL (q t) (deriv q t) (deriv (deriv q) t)) +
        christoffelCovector M (q t) (deriv q t) := by
  have hmom_eq : (fun s ↦ fderiv ℝ (fun v ↦ separableLagrangian M U (q s, v)) (deriv q s)) =
      fun s ↦ innerSL ℝ (M (q s) (deriv q s)) :=
    funext fun s ↦ fderiv_velocity_separableLagrangian U hM_symm (q s) (deriv q s)
  have hMq : HasDerivAt (fun s ↦ M (q s)) (fderiv ℝ M (q t) (deriv q t)) t :=
    hM_diff.hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt
  have hMqq' := hMq.clm_apply hq'.hasDerivAt
  have hmom_deriv : HasDerivAt (fun s ↦ innerSL ℝ (M (q s) (deriv q s)))
      (innerSL ℝ (fderiv ℝ M (q t) (deriv q t) (deriv q t) + M (q t) (deriv (deriv q) t))) t :=
    (innerSL ℝ).hasFDerivAt.comp_hasDerivAt t hMqq'
  ext w; rw [neg_apply, forcedELFunctional_apply, hmom_eq, hmom_deriv.deriv,
    fderiv_position_separableLagrangian (deriv q t) hM_diff hU]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, innerSL_apply_apply, smul_eq_mul, separableResidual_def,
    christoffelCovector_apply, inner_add_left, inner_sub_left]; ring

/-- `-forcedELFunctional` equals `innerSL ℝ (separableResidual ...)` iff `christoffelCovector = 0`.
-/
theorem neg_forcedELFunctional_eq_separableResidual_iff {M : E → E →L[ℝ] E} {U : E → ℝ}
    {gradU : E → E} (fL : E × E → E) {q : ℝ → E} {t : ℝ}
    (hM_symm : ∀ x u w : E, ⟪u, M x w⟫_ℝ = ⟪M x u, w⟫_ℝ) (hM_diff : DifferentiableAt ℝ M (q t))
    (hU : HasFDerivAt U (innerSL ℝ (gradU (q t))) (q t))
    (hq : DifferentiableAt ℝ q t) (hq' : DifferentiableAt ℝ (deriv q) t) :
    -forcedELFunctional (separableLagrangian M U) fL q t =
        innerSL ℝ (separableResidual M gradU fL (q t) (deriv q t) (deriv (deriv q) t)) ↔
      christoffelCovector M (q t) (deriv q t) = 0 := by
  rw [neg_forcedELFunctional_separableLagrangian fL hM_symm hM_diff hU hq hq', add_eq_left]

/-- **Constant-mass separable Euler–Lagrange identity.** -/
theorem neg_forcedELFunctional_separableLagrangian_const_mass {M₀ : E →L[ℝ] E} {U : E → ℝ}
    {gradU : E → E} (fL : E × E → E) {q : ℝ → E} {t : ℝ}
    (hM₀ : ∀ u w : E, ⟪u, M₀ w⟫_ℝ = ⟪M₀ u, w⟫_ℝ)
    (hU : HasFDerivAt U (innerSL ℝ (gradU (q t))) (q t))
    (hq : DifferentiableAt ℝ q t) (hq' : DifferentiableAt ℝ (deriv q) t) :
    -forcedELFunctional (separableLagrangian (fun _ ↦ M₀) U) fL q t =
      innerSL ℝ (separableResidual (fun _ ↦ M₀) gradU fL (q t) (deriv q t) (deriv (deriv q) t)) :=
  by rw [neg_forcedELFunctional_separableLagrangian fL (fun _ ↦ hM₀) (differentiableAt_const M₀)
      hU hq hq', christoffelCovector_const, add_zero]

/-- **Constant-mass forced Euler–Lagrange equation (`↔`).** -/
theorem forcedELFunctional_separableLagrangian_const_mass_eq_zero_iff {M₀ : E →L[ℝ] E}
    {U : E → ℝ} {gradU : E → E} (fL : E × E → E) {q : ℝ → E} {t : ℝ}
    (hM₀ : ∀ u w : E, ⟪u, M₀ w⟫_ℝ = ⟪M₀ u, w⟫_ℝ)
    (hU : HasFDerivAt U (innerSL ℝ (gradU (q t))) (q t))
    (hq : DifferentiableAt ℝ q t) (hq' : DifferentiableAt ℝ (deriv q) t) :
    forcedELFunctional (separableLagrangian (fun _ ↦ M₀) U) fL q t = 0 ↔
      M₀ (deriv (deriv q) t) + gradU (q t) - fL (q t, deriv q t) = 0 := by
  rw [← neg_eq_zero, neg_forcedELFunctional_separableLagrangian_const_mass fL hM₀ hU hq hq',
    separableResidual_def]
  refine ⟨fun h ↦ inner_self_eq_zero (𝕜 := ℝ).1 ?_, fun h ↦ by rw [h, map_zero]⟩
  have happ := DFunLike.congr_fun h (M₀ (deriv (deriv q) t) + gradU (q t) - fL (q t, deriv q t))
  rwa [innerSL_apply_apply, zero_apply] at happ

/-- **Smooth positive-definite 1D counterexample for position-dependent mass**: for
`M(q) = (1 + q ^ 2) • id` on `ℝ`, `U = 0`, `fL = 0`, and `q(t) = t` at `t = 1`,
`separableResidual` vanishes while `-forcedELFunctional (separableLagrangian M 0) 0 q 1 1 = 1`. -/
theorem separableLagrangian_varying_mass_counterexample :
    let M : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ (1 + x ^ 2) • ContinuousLinearMap.id ℝ ℝ
    let q : ℝ → ℝ := fun t ↦ t
    (∀ x v : ℝ, v ≠ 0 → 0 < ⟪v, M x v⟫_ℝ) ∧ (∀ x u w : ℝ, ⟪u, M x w⟫_ℝ = ⟪M x u, w⟫_ℝ) ∧
    ContDiff ℝ ∞ M ∧ separableResidual M 0 0 (q 1) (deriv q 1) (deriv (deriv q) 1) = 0 ∧
    (-forcedELFunctional (separableLagrangian M (fun _ ↦ 0)) 0 q 1) 1 = 1 ∧
    forcedELFunctional (separableLagrangian M (fun _ ↦ 0)) 0 q 1 ≠ 0 := by
  intro M q
  have hpos : ∀ x v : ℝ, v ≠ 0 → 0 < ⟪v, M x v⟫_ℝ := fun x v hv ↦ by
    change 0 < (1 + x ^ 2) * v * v
    linarith [mul_pos (by positivity : 0 < 1 + x ^ 2) (mul_self_pos.2 hv)]
  have hsymm : ∀ x u w : ℝ, ⟪u, M x w⟫_ℝ = ⟪M x u, w⟫_ℝ := fun x u w ↦ by simp [M]; ring
  have hM_fderiv : HasFDerivAt M
      ((2 : ℝ) • smulRight (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)) 1 := by
    have hd : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) 2 1 := by
      simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_pow 2 (1 : ℝ))
    have hpoly : HasFDerivAt (fun x : ℝ ↦ 1 + x ^ 2) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 :=
      hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring (by simp))
    let S : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
      smulRight (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
    have hcomp : HasFDerivAt (fun x : ℝ ↦ S (1 + x ^ 2))
        (S.comp ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) 1 := S.hasFDerivAt.comp 1 hpoly
    exact hcomp.congr_fderiv (by
      refine ContinuousLinearMap.ext fun dx ↦ ContinuousLinearMap.ext fun v ↦ ?_
      simp [S, mul_comm])
  have hq1 : q 1 = 1 := rfl
  have hq' : deriv q = fun _ : ℝ ↦ 1 := funext fun t ↦ (hasDerivAt_id' t).deriv
  have hres : separableResidual M 0 0 (q 1) (deriv q 1) (deriv (deriv q) 1) = 0 := by
    simp [separableResidual_def, M, q, hq']
  have hU0 : HasFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (innerSL ℝ ((0 : ℝ → ℝ) (q 1))) (q 1) := by
    simpa using hasFDerivAt_const (0 : ℝ) (q 1)
  have hval : (-forcedELFunctional (separableLagrangian M (fun _ ↦ 0)) 0 q 1) 1 = 1 := by
    have hneg := neg_forcedELFunctional_separableLagrangian (M := M) (U := fun _ : ℝ ↦ 0)
      (gradU := (0 : ℝ → ℝ)) (0 : ℝ × ℝ → ℝ) (q := q) (t := 1) hsymm
      (hq1 ▸ hM_fderiv.differentiableAt) hU0 (hasDerivAt_id' 1).differentiableAt
      (by rw [hq']; exact differentiableAt_const 1)
    have happ := DFunLike.congr_fun hneg 1
    rw [hres, map_zero, zero_add, christoffelCovector_apply, hq1, hq', hM_fderiv.fderiv] at happ
    simp only [smul_apply, smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial] at happ; linarith
  refine ⟨hpos, hsymm, (contDiff_const.add (contDiff_id.pow 2)).smul contDiff_const, hres, hval,
    fun h0 ↦ ?_⟩
  rw [h0, neg_zero, zero_apply] at hval; norm_num at hval
end SeparableMechanicalSystem

/-! ### 3. Forced Discrete Variational Mechanics (Subsection 2.1) -/

section ForcedDiscreteMechanics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-point discrete virtual work $\sum_{k=0}^{N-1}[f_{\mathrm{d}}^+(q_k, q_{k+1})\cdot
\delta q_{k+1} + f_{\mathrm{d}}^-(q_k, q_{k+1})\cdot\delta q_k]$. -/
def discreteVirtualWork (fdMinus fdPlus : E → E → StrongDual ℝ E) {N : ℕ}
    (q δq : Fin (N + 1) → E) : ℝ :=
  ∑ k : Fin N, (fdPlus (q k.castSucc) (q k.succ) (δq k.succ) +
    fdMinus (q k.castSucc) (q k.succ) (δq k.castSucc))
theorem discreteVirtualWork_def (fdMinus fdPlus : E → E → StrongDual ℝ E) {N : ℕ}
    (q δq : Fin (N + 1) → E) : discreteVirtualWork fdMinus fdPlus q δq = ∑ k : Fin N,
      (fdPlus (q k.castSucc) (q k.succ) (δq k.succ) +
        fdMinus (q k.castSucc) (q k.succ) (δq k.castSucc)) := by rfl
@[simp, grind =] theorem discreteVirtualWork_zero_steps (fdMinus fdPlus : E → E → StrongDual ℝ E)
    (q δq : Fin 1 → E) : discreteVirtualWork fdMinus fdPlus q δq = 0 := by
  simp [discreteVirtualWork_def]
@[simp, grind =] theorem discreteVirtualWork_zero_forces {N : ℕ} (q δq : Fin (N + 1) → E) :
    discreteVirtualWork (0 : E → E → StrongDual ℝ E) 0 q δq = 0 := by simp [discreteVirtualWork_def]
@[simp, grind =] theorem discreteVirtualWork_zero_var (fdMinus fdPlus : E → E → StrongDual ℝ E)
    {N : ℕ} (q : Fin (N + 1) → E) : discreteVirtualWork fdMinus fdPlus q 0 = 0 := by
  simp [discreteVirtualWork_def]

/-- Summation by parts for `discreteVirtualWork` on `N + 1` panels. -/
theorem discreteVirtualWork_eq_boundary_add_interior (fdMinus fdPlus : E → E → StrongDual ℝ E)
    {N : ℕ} (q δq : Fin (N + 2) → E) :
    discreteVirtualWork fdMinus fdPlus q δq = fdMinus (q 0) (q 1) (δq 0) +
      fdPlus (q (Fin.last N).castSucc) (q (Fin.last (N + 1))) (δq (Fin.last (N + 1))) +
      ∑ k : Fin N, (fdPlus (q k.castSucc.castSucc) (q k.castSucc.succ) +
        fdMinus (q k.castSucc.succ) (q k.succ.succ)) (δq k.castSucc.succ) := by
  rw [discreteVirtualWork_def, Finset.sum_add_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hsum : (∑ k : Fin N, fdPlus (q k.castSucc.castSucc) (q k.castSucc.succ)
        (δq k.castSucc.succ)) +
      (∑ k : Fin N, fdMinus (q k.succ.castSucc) (q k.succ.succ) (δq k.succ.castSucc)) =
      ∑ k : Fin N, (fdPlus (q k.castSucc.castSucc) (q k.castSucc.succ) +
        fdMinus (q k.castSucc.succ) (q k.succ.succ)) (δq k.castSucc.succ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Fin.succ_castSucc, add_apply]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_last]; linarith

/-- **Forced discrete Euler–Lagrange equations** on interior nodes `q_{j+1}`. -/
def IsForcedDiscreteEulerLagrange (Ld : E → E → ℝ) (fdMinus fdPlus : E → E → StrongDual ℝ E)
    {N : ℕ} (q : Fin (N + 1) → E) : Prop :=
  ∀ (j : Fin N) (hj : j.1 + 1 < N), fderiv ℝ (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
    fderiv ℝ (fun x ↦ Ld x (q ⟨j.1 + 2, by omega⟩)) (q j.succ) +
    fdPlus (q j.castSucc) (q j.succ) + fdMinus (q j.succ) (q ⟨j.1 + 2, by omega⟩) = 0
theorem isForcedDiscreteEulerLagrange_def (Ld : E → E → ℝ)
    (fdMinus fdPlus : E → E → StrongDual ℝ E) {N : ℕ} (q : Fin (N + 1) → E) :
    IsForcedDiscreteEulerLagrange Ld fdMinus fdPlus q = ∀ (j : Fin N) (hj : j.1 + 1 < N),
      fderiv ℝ (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
        fderiv ℝ (fun x ↦ Ld x (q ⟨j.1 + 2, by omega⟩)) (q j.succ) +
        fdPlus (q j.castSucc) (q j.succ) + fdMinus (q j.succ) (q ⟨j.1 + 2, by omega⟩) = 0 := by rfl
@[simp, grind =] theorem isForcedDiscreteEulerLagrange_iff {Ld : E → E → ℝ}
    {fdMinus fdPlus : E → E → StrongDual ℝ E} {N : ℕ} {q : Fin (N + 1) → E} :
    IsForcedDiscreteEulerLagrange Ld fdMinus fdPlus q ↔ ∀ (j : Fin N) (hj : j.1 + 1 < N),
      fderiv ℝ (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
        fderiv ℝ (fun x ↦ Ld x (q ⟨j.1 + 2, by omega⟩)) (q j.succ) +
        fdPlus (q j.castSucc) (q j.succ) + fdMinus (q j.succ) (q ⟨j.1 + 2, by omega⟩) = 0 := by rfl
/-- With zero discrete forces, `IsForcedDiscreteEulerLagrange` reduces to `IsDiscreteEulerLagrange`.
-/
@[grind =] theorem isForcedDiscreteEulerLagrange_zero_forces (Ld : E → E → ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) :
    IsForcedDiscreteEulerLagrange Ld 0 0 q ↔ IsDiscreteEulerLagrange Ld q := by
  simp [isForcedDiscreteEulerLagrange_iff, isDiscreteEulerLagrange_iff]

/-- Forced left discrete Legendre transform $-\mathrm{D}_1 L_{\mathrm{d}}(q_0, q_1) -
f_{\mathrm{d}}^-(q_0, q_1)$. -/
noncomputable def forcedDiscreteMomentumMinus (Ld : E → E → ℝ)
    (fdMinus : E → E → StrongDual ℝ E) (q₀ q₁ : E) : StrongDual ℝ E :=
  discreteMomentumMinus Ld q₀ q₁ - fdMinus q₀ q₁
theorem forcedDiscreteMomentumMinus_def (Ld : E → E → ℝ) (fdMinus : E → E → StrongDual ℝ E)
    (q₀ q₁ : E) : forcedDiscreteMomentumMinus Ld fdMinus q₀ q₁ =
      discreteMomentumMinus Ld q₀ q₁ - fdMinus q₀ q₁ := by rfl
@[simp, grind =] theorem forcedDiscreteMomentumMinus_apply (Ld : E → E → ℝ)
    (fdMinus : E → E → StrongDual ℝ E) (q₀ q₁ v : E) :
    forcedDiscreteMomentumMinus Ld fdMinus q₀ q₁ v =
      -fderiv ℝ (fun x ↦ Ld x q₁) q₀ v - fdMinus q₀ q₁ v := by rfl
@[simp, grind =] theorem forcedDiscreteMomentumMinus_zero_force (Ld : E → E → ℝ) (q₀ q₁ : E) :
    forcedDiscreteMomentumMinus Ld 0 q₀ q₁ = discreteMomentumMinus Ld q₀ q₁ := by
  simp [forcedDiscreteMomentumMinus_def]

/-- Forced right discrete Legendre transform $\mathrm{D}_2 L_{\mathrm{d}}(q_0, q_1) +
f_{\mathrm{d}}^+(q_0, q_1)$. -/
noncomputable def forcedDiscreteMomentumPlus (Ld : E → E → ℝ)
    (fdPlus : E → E → StrongDual ℝ E) (q₀ q₁ : E) : StrongDual ℝ E :=
  discreteMomentumPlus Ld q₀ q₁ + fdPlus q₀ q₁
theorem forcedDiscreteMomentumPlus_def (Ld : E → E → ℝ) (fdPlus : E → E → StrongDual ℝ E)
    (q₀ q₁ : E) : forcedDiscreteMomentumPlus Ld fdPlus q₀ q₁ =
      discreteMomentumPlus Ld q₀ q₁ + fdPlus q₀ q₁ := by rfl
@[simp, grind =] theorem forcedDiscreteMomentumPlus_apply (Ld : E → E → ℝ)
    (fdPlus : E → E → StrongDual ℝ E) (q₀ q₁ v : E) :
    forcedDiscreteMomentumPlus Ld fdPlus q₀ q₁ v =
      fderiv ℝ (fun y ↦ Ld q₀ y) q₁ v + fdPlus q₀ q₁ v := by rfl
@[simp, grind =] theorem forcedDiscreteMomentumPlus_zero_force (Ld : E → E → ℝ) (q₀ q₁ : E) :
    forcedDiscreteMomentumPlus Ld 0 q₀ q₁ = discreteMomentumPlus Ld q₀ q₁ := by
  simp [forcedDiscreteMomentumPlus_def]

/-- Exact first variation of `discreteActionSum` plus `discreteVirtualWork` on `N + 1` panels. -/
theorem hasDerivAt_forcedDiscreteActionSum {Ld : E → E → ℝ}
    (fdMinus fdPlus : E → E → StrongDual ℝ E) {N : ℕ} (q δq : Fin (N + 2) → E)
    (hLd : ∀ j : Fin (N + 1), DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i) +
        ε * discreteVirtualWork fdMinus fdPlus q δq)
      (-forcedDiscreteMomentumMinus Ld fdMinus (q 0) (q 1) (δq 0) +
        forcedDiscreteMomentumPlus Ld fdPlus (q (Fin.last N).castSucc) (q (Fin.last (N + 1)))
          (δq (Fin.last (N + 1))) +
        ∑ k : Fin N, (fderiv ℝ (fun y ↦ Ld (q k.castSucc.castSucc) y) (q k.castSucc.succ) +
          fderiv ℝ (fun x ↦ Ld x (q k.succ.succ)) (q k.castSucc.succ) +
          fdPlus (q k.castSucc.castSucc) (q k.castSucc.succ) +
          fdMinus (q k.castSucc.succ) (q k.succ.succ)) (δq k.castSucc.succ)) 0 := by
  have hwork : HasDerivAt (fun ε : ℝ ↦ ε * discreteVirtualWork fdMinus fdPlus q δq)
      (discreteVirtualWork fdMinus fdPlus q δq) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (discreteVirtualWork fdMinus fdPlus q δq)
  refine ((hasDerivAt_discreteActionSum q δq hLd).add hwork).congr_deriv ?_
  rw [discreteVirtualWork_eq_boundary_add_interior]
  simp only [forcedDiscreteMomentumMinus_apply, forcedDiscreteMomentumPlus_apply,
    discreteMomentumMinus_apply, discreteMomentumPlus_apply]
  have hsum : (∑ k : Fin N, (fderiv ℝ (fun y ↦ Ld (q k.castSucc.castSucc) y) (q k.castSucc.succ) +
        fderiv ℝ (fun x ↦ Ld x (q k.succ.succ)) (q k.castSucc.succ)) (δq k.castSucc.succ)) +
      (∑ k : Fin N, (fdPlus (q k.castSucc.castSucc) (q k.castSucc.succ) +
        fdMinus (q k.castSucc.succ) (q k.succ.succ)) (δq k.castSucc.succ)) =
      ∑ k : Fin N, (fderiv ℝ (fun y ↦ Ld (q k.castSucc.castSucc) y) (q k.castSucc.succ) +
        fderiv ℝ (fun x ↦ Ld x (q k.succ.succ)) (q k.castSucc.succ) +
        fdPlus (q k.castSucc.castSucc) (q k.castSucc.succ) +
        fdMinus (q k.castSucc.succ) (q k.succ.succ)) (δq k.castSucc.succ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [add_apply]; ring
  linarith

/-- Fixed-endpoint specialization of `hasDerivAt_forcedDiscreteActionSum`. -/
theorem hasDerivAt_forcedDiscreteActionSum_of_isFixedEndpointVariation {Ld : E → E → ℝ}
    (fdMinus fdPlus : E → E → StrongDual ℝ E) {N : ℕ} (q δq : Fin (N + 2) → E)
    (hLd : ∀ j : Fin (N + 1), DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ))
    (hfix : IsFixedEndpointVariation δq) :
    HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i) +
        ε * discreteVirtualWork fdMinus fdPlus q δq)
      (∑ k : Fin N, (fderiv ℝ (fun y ↦ Ld (q k.castSucc.castSucc) y) (q k.castSucc.succ) +
        fderiv ℝ (fun x ↦ Ld x (q k.succ.succ)) (q k.castSucc.succ) +
        fdPlus (q k.castSucc.castSucc) (q k.castSucc.succ) +
        fdMinus (q k.castSucc.succ) (q k.succ.succ)) (δq k.castSucc.succ)) 0 := by
  have h := hasDerivAt_forcedDiscreteActionSum fdMinus fdPlus q δq hLd
  rw [hfix.1, hfix.2, map_zero, map_zero, neg_zero, add_zero, zero_add] at h; exact h

/-- **Discrete Lagrange–d'Alembert Principle (`↔`).** Stationarity of `discreteActionSum` plus
`discreteVirtualWork` over all fixed-endpoint variations is equivalent to
`IsForcedDiscreteEulerLagrange`. -/
theorem discreteLagrangeDAlembert_iff_isForcedDiscreteEulerLagrange {Ld : E → E → ℝ}
    {fdMinus fdPlus : E → E → StrongDual ℝ E} {N : ℕ} {q : Fin (N + 1) → E}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    (∀ δq : Fin (N + 1) → E, IsFixedEndpointVariation δq →
      HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i) +
        ε * discreteVirtualWork fdMinus fdPlus q δq) 0 0) ↔
      IsForcedDiscreteEulerLagrange Ld fdMinus fdPlus q := by
  cases N with
  | zero => exact ⟨fun _ j _ ↦ Fin.elim0 j, fun _ _ _ ↦ by simpa using hasDerivAt_const 0 (0 : ℝ)⟩
  | succ M =>
    constructor
    · intro hstat j hj; ext v
      have hfix : IsFixedEndpointVariation (Pi.single j.succ v : Fin (M + 2) → E) :=
        isFixedEndpointVariation_single (by simp [Fin.val_succ])
          (by simpa [Fin.val_succ] using hj) v
      have heq := (hasDerivAt_forcedDiscreteActionSum_of_isFixedEndpointVariation fdMinus fdPlus
        q (Pi.single j.succ v) hLd hfix).unique (hstat (Pi.single j.succ v) hfix)
      let k₀ : Fin M := ⟨j.1, by omega⟩
      rw [Finset.sum_eq_single k₀
        (fun k _ hk ↦ by
          have hne : k.castSucc.succ ≠ j.succ := fun h ↦
            hk (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          rw [Pi.single_eq_of_ne hne, map_zero])
        (fun hk0 ↦ absurd (Finset.mem_univ k₀) hk0),
        (Fin.ext rfl : k₀.castSucc.succ = j.succ), Pi.single_eq_same] at heq
      simpa [(Fin.ext rfl : k₀.castSucc = j),
        (Fin.ext rfl : k₀.succ.succ = (⟨j.1 + 2, by omega⟩ : Fin (M + 2)))] using heq
    · intro hel δq hfix
      refine (hasDerivAt_forcedDiscreteActionSum_of_isFixedEndpointVariation fdMinus fdPlus
        q δq hLd hfix).congr_deriv (Finset.sum_eq_zero fun k _ ↦ ?_)
      have hk := hel k.castSucc (Nat.succ_lt_succ k.isLt)
      have hidx : (⟨k.castSucc.1 + 2, Nat.add_lt_add_right k.isLt 2⟩ : Fin (M + 2)) =
          k.succ.succ := Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ])
      rw [hidx] at hk; rw [hk, zero_apply]

/-- **Equivalence with time-marching forced discrete momentum equations (`↔`).** -/
theorem isForcedDiscreteEulerLagrange_iff_exists_momentum (Ld : E → E → ℝ)
    (fdMinus fdPlus : E → E → StrongDual ℝ E) {N : ℕ} (q : Fin (N + 1) → E) :
    IsForcedDiscreteEulerLagrange Ld fdMinus fdPlus q ↔
      ∃ p : Fin (N + 1) → StrongDual ℝ E, ∀ j : Fin N,
        p j.castSucc = forcedDiscreteMomentumMinus Ld fdMinus (q j.castSucc) (q j.succ) ∧
        p j.succ = forcedDiscreteMomentumPlus Ld fdPlus (q j.castSucc) (q j.succ) := by
  have hmatch_iff : IsForcedDiscreteEulerLagrange Ld fdMinus fdPlus q ↔
      ∀ (j : Fin N) (hj : j.1 + 1 < N),
        forcedDiscreteMomentumPlus Ld fdPlus (q j.castSucc) (q j.succ) =
          forcedDiscreteMomentumMinus Ld fdMinus (q j.succ) (q ⟨j.1 + 2, by omega⟩) := by
    simp only [isForcedDiscreteEulerLagrange_iff, forcedDiscreteMomentumPlus_def,
      forcedDiscreteMomentumMinus_def, discreteMomentumPlus_def, discreteMomentumMinus_def]
    refine forall₂_congr fun _ _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      (ext v; have hv := DFunLike.congr_fun h v
       simp only [add_apply, sub_apply, neg_apply, zero_apply] at hv ⊢; linarith)
  rw [hmatch_iff]
  let mMinus : Fin N → StrongDual ℝ E :=
    fun j ↦ forcedDiscreteMomentumMinus Ld fdMinus (q j.castSucc) (q j.succ)
  let mPlus : Fin N → StrongDual ℝ E :=
    fun j ↦ forcedDiscreteMomentumPlus Ld fdPlus (q j.castSucc) (q j.succ)
  refine ⟨fun hmatch ↦ ⟨fun i ↦ if hi : i.1 < N then mMinus ⟨i.1, hi⟩
      else if hN : 0 < N then mPlus ⟨N - 1, by omega⟩ else 0,
      fun j ↦ ⟨by simp only [Fin.val_castSucc, j.2, ↓reduceDIte, Fin.eta]; rfl, ?_⟩⟩,
    fun ⟨p, hp⟩ j hj ↦ ?_⟩
  · by_cases hj : j.1 + 1 < N
    · simp only [Fin.val_succ, hj, ↓reduceDIte]; exact (hmatch j hj).symm
    · have hN : 0 < N := by have := j.isLt; omega
      have hjN : j.1 = N - 1 := by have := j.isLt; omega
      simp only [Fin.val_succ, hj, ↓reduceDIte, hN]; congr 1; exact Fin.ext hjN.symm
  · let j' : Fin N := ⟨j.1 + 1, hj⟩
    exact (hp j).2.symm.trans ((Fin.ext rfl : j'.castSucc = j.succ) ▸ (hp j').1)
end ForcedDiscreteMechanics

section ScalarForcedDiscrete
/-- Scalar two-point discrete virtual work on `ℝ`. -/
def scalarDiscreteVirtualWork (fdMinus fdPlus : ℝ → ℝ → ℝ) {N : ℕ} (q δq : Fin (N + 1) → ℝ) : ℝ :=
  ∑ k : Fin N, (fdPlus (q k.castSucc) (q k.succ) * δq k.succ +
    fdMinus (q k.castSucc) (q k.succ) * δq k.castSucc)
theorem scalarDiscreteVirtualWork_def (fdMinus fdPlus : ℝ → ℝ → ℝ) {N : ℕ}
    (q δq : Fin (N + 1) → ℝ) : scalarDiscreteVirtualWork fdMinus fdPlus q δq = ∑ k : Fin N,
      (fdPlus (q k.castSucc) (q k.succ) * δq k.succ +
        fdMinus (q k.castSucc) (q k.succ) * δq k.castSucc) := by rfl
/-- Scalar forced discrete Euler–Lagrange equations on `ℝ`. -/
def IsScalarForcedDiscreteEulerLagrange (Ld fdMinus fdPlus : ℝ → ℝ → ℝ) {N : ℕ}
    (q : Fin (N + 1) → ℝ) : Prop :=
  ∀ (j : Fin N) (hj : j.1 + 1 < N), deriv (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
    deriv (fun x ↦ Ld x (q ⟨j.1 + 2, by omega⟩)) (q j.succ) +
    fdPlus (q j.castSucc) (q j.succ) + fdMinus (q j.succ) (q ⟨j.1 + 2, by omega⟩) = 0
@[simp, grind =] theorem isScalarForcedDiscreteEulerLagrange_iff {Ld fdMinus fdPlus : ℝ → ℝ → ℝ}
    {N : ℕ} {q : Fin (N + 1) → ℝ} : IsScalarForcedDiscreteEulerLagrange Ld fdMinus fdPlus q ↔
      ∀ (j : Fin N) (hj : j.1 + 1 < N), deriv (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
        deriv (fun x ↦ Ld x (q ⟨j.1 + 2, by omega⟩)) (q j.succ) + fdPlus (q j.castSucc) (q j.succ) +
        fdMinus (q j.succ) (q ⟨j.1 + 2, by omega⟩) = 0 := by rfl
/-- With zero scalar discrete forces, `IsScalarForcedDiscreteEulerLagrange` reduces to
`IsScalarDiscreteEulerLagrange`. -/
@[grind =] theorem isScalarForcedDiscreteEulerLagrange_zero_forces (Ld : ℝ → ℝ → ℝ) {N : ℕ}
    (q : Fin (N + 1) → ℝ) :
    IsScalarForcedDiscreteEulerLagrange Ld 0 0 q ↔ IsScalarDiscreteEulerLagrange Ld q := by
  simp [isScalarForcedDiscreteEulerLagrange_iff, isScalarDiscreteEulerLagrange_iff]
/-- Scalar forced left discrete momentum $-\partial_1 L_{\mathrm{d}}(q_0, q_1) -
f_{\mathrm{d}}^-(q_0, q_1)$. -/
noncomputable def scalarForcedDiscreteMomentumMinus (Ld fdMinus : ℝ → ℝ → ℝ) (q₀ q₁ : ℝ) : ℝ :=
  scalarDiscreteMomentumMinus Ld q₀ q₁ - fdMinus q₀ q₁
theorem scalarForcedDiscreteMomentumMinus_def (Ld fdMinus : ℝ → ℝ → ℝ) (q₀ q₁ : ℝ) :
    scalarForcedDiscreteMomentumMinus Ld fdMinus q₀ q₁ =
      scalarDiscreteMomentumMinus Ld q₀ q₁ - fdMinus q₀ q₁ := by rfl
@[simp, grind =] theorem scalarForcedDiscreteMomentumMinus_zero_force (Ld : ℝ → ℝ → ℝ)
    (q₀ q₁ : ℝ) : scalarForcedDiscreteMomentumMinus Ld 0 q₀ q₁ =
      scalarDiscreteMomentumMinus Ld q₀ q₁ := by simp [scalarForcedDiscreteMomentumMinus_def]
/-- Scalar forced right discrete momentum $\partial_2 L_{\mathrm{d}}(q_0, q_1) +
f_{\mathrm{d}}^+(q_0, q_1)$. -/
noncomputable def scalarForcedDiscreteMomentumPlus (Ld fdPlus : ℝ → ℝ → ℝ) (q₀ q₁ : ℝ) : ℝ :=
  scalarDiscreteMomentumPlus Ld q₀ q₁ + fdPlus q₀ q₁
theorem scalarForcedDiscreteMomentumPlus_def (Ld fdPlus : ℝ → ℝ → ℝ) (q₀ q₁ : ℝ) :
    scalarForcedDiscreteMomentumPlus Ld fdPlus q₀ q₁ =
      scalarDiscreteMomentumPlus Ld q₀ q₁ + fdPlus q₀ q₁ := by rfl
@[simp, grind =] theorem scalarForcedDiscreteMomentumPlus_zero_force (Ld : ℝ → ℝ → ℝ)
    (q₀ q₁ : ℝ) : scalarForcedDiscreteMomentumPlus Ld 0 q₀ q₁ =
      scalarDiscreteMomentumPlus Ld q₀ q₁ := by simp [scalarForcedDiscreteMomentumPlus_def]

/-- Equivalence between `IsForcedDiscreteEulerLagrange` and `IsScalarForcedDiscreteEulerLagrange`.
-/
theorem isForcedDiscreteEulerLagrange_iff_isScalarForcedDiscreteEulerLagrange
    (Ld fdMinus fdPlus : ℝ → ℝ → ℝ) {N : ℕ} (q : Fin (N + 1) → ℝ) :
    IsForcedDiscreteEulerLagrange Ld (fun x y ↦ innerSL ℝ (fdMinus x y))
        (fun x y ↦ innerSL ℝ (fdPlus x y)) q ↔
      IsScalarForcedDiscreteEulerLagrange Ld fdMinus fdPlus q := by
  simp only [isForcedDiscreteEulerLagrange_iff, isScalarForcedDiscreteEulerLagrange_iff]
  refine forall₂_congr fun _ _ ↦
    ⟨fun h ↦ by simpa [fderiv_apply_one_eq_deriv] using DFunLike.congr_fun h 1,
      fun h ↦ ContinuousLinearMap.ext_ring (by simpa [fderiv_apply_one_eq_deriv] using h)⟩

/-- Scalar **Discrete Lagrange–d'Alembert Principle (`↔`)** on `ℝ`. -/
theorem discreteLagrangeDAlembert_iff_isScalarForcedDiscreteEulerLagrange
    {Ld fdMinus fdPlus : ℝ → ℝ → ℝ} {N : ℕ} {q : Fin (N + 1) → ℝ}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    (∀ δq : Fin (N + 1) → ℝ, IsFixedEndpointVariation δq →
      HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i) +
        ε * scalarDiscreteVirtualWork fdMinus fdPlus q δq) 0 0) ↔
      IsScalarForcedDiscreteEulerLagrange Ld fdMinus fdPlus q := by
  have hwork_eq : ∀ δq : Fin (N + 1) → ℝ, scalarDiscreteVirtualWork fdMinus fdPlus q δq =
      discreteVirtualWork (fun x y ↦ innerSL ℝ (fdMinus x y))
        (fun x y ↦ innerSL ℝ (fdPlus x y)) q δq := fun _ ↦ by
    simp [scalarDiscreteVirtualWork_def, discreteVirtualWork_def, mul_comm]
  simp_rw [hwork_eq]
  exact (discreteLagrangeDAlembert_iff_isForcedDiscreteEulerLagrange hLd).trans
    (isForcedDiscreteEulerLagrange_iff_isScalarForcedDiscreteEulerLagrange Ld fdMinus fdPlus q)

/-- Scalar equivalence between `IsScalarForcedDiscreteEulerLagrange` and momentum time-marching. -/
theorem isScalarForcedDiscreteEulerLagrange_iff_exists_momentum (Ld fdMinus fdPlus : ℝ → ℝ → ℝ)
    {N : ℕ} (q : Fin (N + 1) → ℝ) : IsScalarForcedDiscreteEulerLagrange Ld fdMinus fdPlus q ↔
      ∃ p : Fin (N + 1) → ℝ, ∀ j : Fin N,
        p j.castSucc = scalarForcedDiscreteMomentumMinus Ld fdMinus (q j.castSucc) (q j.succ) ∧
        p j.succ = scalarForcedDiscreteMomentumPlus Ld fdPlus (q j.castSucc) (q j.succ) := by
  rw [← isForcedDiscreteEulerLagrange_iff_isScalarForcedDiscreteEulerLagrange,
    isForcedDiscreteEulerLagrange_iff_exists_momentum]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨fun i ↦ p i 1, fun j ↦ ?_⟩,
    fun ⟨p, hp⟩ ↦ ⟨fun i ↦ innerSL ℝ (p i), fun j ↦ ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hp j
    exact ⟨by simpa [forcedDiscreteMomentumMinus_apply, scalarForcedDiscreteMomentumMinus_def,
        scalarDiscreteMomentumMinus_def, fderiv_apply_one_eq_deriv] using DFunLike.congr_fun h1 1,
      by simpa [forcedDiscreteMomentumPlus_apply, scalarForcedDiscreteMomentumPlus_def,
        scalarDiscreteMomentumPlus_def, fderiv_apply_one_eq_deriv] using DFunLike.congr_fun h2 1⟩
  · obtain ⟨h1, h2⟩ := hp j
    exact ⟨ContinuousLinearMap.ext_ring (by
        simpa [forcedDiscreteMomentumMinus_apply, scalarForcedDiscreteMomentumMinus_def,
          scalarDiscreteMomentumMinus_def, fderiv_apply_one_eq_deriv] using h1),
      ContinuousLinearMap.ext_ring (by
        simpa [forcedDiscreteMomentumPlus_apply, scalarForcedDiscreteMomentumPlus_def,
          scalarDiscreteMomentumPlus_def, fderiv_apply_one_eq_deriv] using h2)⟩

/-- **Non-vacuity benchmark for forced discrete mechanics**: under constant external force `F` with
trapezoidal discrete forces `(dt / 2) * F` and free-particle discrete Lagrangian
`Ld(q₀, q₁) = (m / (2 * dt)) * (q₁ - q₀) ^ 2` (`m ≠ 0`, `dt ≠ 0`), the parabolic trajectory
`q_k = (F / (2 * m)) * (k * dt) ^ 2` satisfies `IsScalarForcedDiscreteEulerLagrange`. -/
theorem isScalarForcedDiscreteEulerLagrange_constantForce_parabola {m dt F : ℝ} (hm : m ≠ 0)
    (hdt : dt ≠ 0) (N : ℕ) :
    IsScalarForcedDiscreteEulerLagrange (fun q₀ q₁ ↦ (m / (2 * dt)) * (q₁ - q₀) ^ 2)
      (fun _ _ ↦ (dt / 2) * F) (fun _ _ ↦ (dt / 2) * F)
      (fun k : Fin (N + 1) ↦ (F / (2 * m)) * ((k.1 : ℝ) * dt) ^ 2) := by
  rw [isScalarForcedDiscreteEulerLagrange_iff]; intro j hj
  let q : Fin (N + 1) → ℝ := fun k ↦ (F / (2 * m)) * ((k.1 : ℝ) * dt) ^ 2
  have hd1 : HasDerivAt (fun y : ℝ ↦ (m / (2 * dt)) * (y - q j.castSucc) ^ 2)
      ((m / dt) * (q j.succ - q j.castSucc)) (q j.succ) :=
    ((((hasDerivAt_id' (q j.succ)).sub_const (q j.castSucc)).pow 2).const_mul
      (m / (2 * dt))).congr_deriv (by field_simp [hdt]; ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (m / (2 * dt)) * (q ⟨j.1 + 2, by omega⟩ - x) ^ 2)
      (-(m / dt) * (q ⟨j.1 + 2, by omega⟩ - q j.succ)) (q j.succ) := by
    have hsub : HasDerivAt (fun x : ℝ ↦ q ⟨j.1 + 2, by omega⟩ - x) (-1) (q j.succ) := by
      simpa using (hasDerivAt_const (q j.succ) (q ⟨j.1 + 2, by omega⟩)).fun_sub
        (hasDerivAt_id' (q j.succ))
    exact ((hsub.pow 2).const_mul (m / (2 * dt))).congr_deriv (by field_simp [hdt]; ring)
  rw [hd1.deriv, hd2.deriv]
  simp only [q, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  field_simp [hm, hdt]; ring
end ScalarForcedDiscrete

/-! ### 4. Abstract Weak Formulation and Petrov–Galerkin / Bubnov–Galerkin Projection (2.2) -/

section AbstractGalerkin
section GeneralSpaces
variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- **Abstract weak problem**: `u : U` solves `a u v = ℓ v` for every `v : V`. -/
def IsWeakSolution (a : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) : Prop :=
  ∀ v : V, a u v = ℓ v
theorem isWeakSolution_def (a : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) :
    IsWeakSolution a ℓ u = ∀ v : V, a u v = ℓ v := by rfl
@[simp, grind =] theorem isWeakSolution_iff {a : U →L[ℝ] V →L[ℝ] ℝ} {ℓ : StrongDual ℝ V} {u : U} :
    IsWeakSolution a ℓ u ↔ ∀ v : V, a u v = ℓ v := by rfl

/-- **Abstract Petrov–Galerkin problem**: `un ∈ Un` solves `a un vn = ℓ vn` for all `vn ∈ Vn`. -/
def IsPetrovGalerkinSolution (a : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V)
    (Un : Submodule ℝ U) (Vn : Submodule ℝ V) (un : U) : Prop :=
  un ∈ Un ∧ ∀ vn ∈ Vn, a un vn = ℓ vn
theorem isPetrovGalerkinSolution_def (a : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V)
    (Un : Submodule ℝ U) (Vn : Submodule ℝ V) (un : U) :
    IsPetrovGalerkinSolution a ℓ Un Vn un = (un ∈ Un ∧ ∀ vn ∈ Vn, a un vn = ℓ vn) := by rfl
@[simp, grind =] theorem isPetrovGalerkinSolution_iff {a : U →L[ℝ] V →L[ℝ] ℝ}
    {ℓ : StrongDual ℝ V} {Un : Submodule ℝ U} {Vn : Submodule ℝ V} {un : U} :
    IsPetrovGalerkinSolution a ℓ Un Vn un ↔ un ∈ Un ∧ ∀ vn ∈ Vn, a un vn = ℓ vn := by rfl
/-- On the full spaces `⊤`, `IsPetrovGalerkinSolution` coincides with `IsWeakSolution`. -/
@[grind =] theorem isPetrovGalerkinSolution_top (a : U →L[ℝ] V →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ V) (u : U) : IsPetrovGalerkinSolution a ℓ ⊤ ⊤ u ↔ IsWeakSolution a ℓ u := by
  simp [isPetrovGalerkinSolution_iff, isWeakSolution_iff]
/-- **Petrov–Galerkin orthogonality**: `a (u - un) vn = 0` for all `vn ∈ Vn`. -/
theorem petrovGalerkin_orthogonality {a : U →L[ℝ] V →L[ℝ] ℝ} {ℓ : StrongDual ℝ V}
    {Un : Submodule ℝ U} {Vn : Submodule ℝ V} {u un : U}
    (hu : IsWeakSolution a ℓ u) (hun : IsPetrovGalerkinSolution a ℓ Un Vn un)
    {vn : V} (hvn : vn ∈ Vn) : a (u - un) vn = 0 := by
  rw [map_sub, sub_apply, hu vn, hun.2 vn hvn, sub_self]

/-- **Petrov–Galerkin stiffness matrix** $K_{i, j} = a(\varphi_j, \psi_i)$. -/
def petrovGalerkinMatrix {ι κ : Type*} (a : U →L[ℝ] V →L[ℝ] ℝ) (φ : ι → U) (ψ : κ → V) :
    Matrix κ ι ℝ := Matrix.of fun i j ↦ a (φ j) (ψ i)
theorem petrovGalerkinMatrix_def {ι κ : Type*} (a : U →L[ℝ] V →L[ℝ] ℝ) (φ : ι → U) (ψ : κ → V) :
    petrovGalerkinMatrix a φ ψ = Matrix.of fun i j ↦ a (φ j) (ψ i) := by rfl
@[simp, grind =] theorem petrovGalerkinMatrix_apply {ι κ : Type*} (a : U →L[ℝ] V →L[ℝ] ℝ)
    (φ : ι → U) (ψ : κ → V) (i : κ) (j : ι) :
    petrovGalerkinMatrix a φ ψ i j = a (φ j) (ψ i) := by rfl
/-- **Galerkin load vector** $b_i = \ell(\psi_i)$. -/
def galerkinLoadVec {κ : Type*} (ℓ : StrongDual ℝ V) (ψ : κ → V) : κ → ℝ := fun i ↦ ℓ (ψ i)
theorem galerkinLoadVec_def {κ : Type*} (ℓ : StrongDual ℝ V) (ψ : κ → V) :
    galerkinLoadVec ℓ ψ = fun i ↦ ℓ (ψ i) := by rfl
@[simp, grind =] theorem galerkinLoadVec_apply {κ : Type*} (ℓ : StrongDual ℝ V) (ψ : κ → V)
    (i : κ) : galerkinLoadVec ℓ ψ i = ℓ (ψ i) := by rfl

/-- **Finite-basis algebraic equivalence (`↔`).** `∑ j, c j • φ j` solves
`IsPetrovGalerkinSolution` on `(span φ, span ψ)` iff
`(petrovGalerkinMatrix a φ ψ).mulVec c = galerkinLoadVec ℓ ψ`. -/
theorem isPetrovGalerkinSolution_sum_iff_mulVec_eq {ι κ : Type*} [Fintype ι]
    (a : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (φ : ι → U) (ψ : κ → V) (c : ι → ℝ) :
    IsPetrovGalerkinSolution a ℓ (Submodule.span ℝ (Set.range φ))
        (Submodule.span ℝ (Set.range ψ)) (∑ j : ι, c j • φ j) ↔
      (petrovGalerkinMatrix a φ ψ).mulVec c = galerkinLoadVec ℓ ψ := by
  have hmem : (∑ j : ι, c j • φ j) ∈ Submodule.span ℝ (Set.range φ) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)
  have hmul : ∀ i : κ, a (∑ j : ι, c j • φ j) (ψ i) = (petrovGalerkinMatrix a φ ψ).mulVec c i :=
    fun i ↦ by simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, petrovGalerkinMatrix_apply, mul_comm]
  rw [isPetrovGalerkinSolution_iff, and_iff_right hmem, funext_iff]
  constructor
  · intro h i; rw [← hmul i, galerkinLoadVec_apply]; exact h (ψ i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro h vn hvn
    induction hvn using Submodule.span_induction with
    | mem _ hw => rcases hw with ⟨i, rfl⟩; rw [hmul i, h i, galerkinLoadVec_apply]
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul _ _ _ hx => rw [map_smul, map_smul, hx]
end GeneralSpaces

section CoerciveHilbert
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a : V →L[ℝ] V →L[ℝ] ℝ}

/-- Characterization of `IsWeakSolution` via `IsCoercive.solutionOfFunctional`. -/
theorem isWeakSolution_iff_eq_solutionOfFunctional [CompleteSpace V] (ha : IsCoercive a)
    (ℓ : StrongDual ℝ V) (u : V) : IsWeakSolution a ℓ u ↔ u = ha.solutionOfFunctional ℓ :=
  ⟨fun hu ↦ ha.eq_solutionOfFunctional hu,
    fun h ↦ isWeakSolution_iff.2 (h ▸ ha.apply_solutionOfFunctional_eq ℓ)⟩
/-- **Lax–Milgram well-posedness of `IsWeakSolution`** on a real Hilbert space `V`. -/
theorem existsUnique_isWeakSolution [CompleteSpace V] (ha : IsCoercive a) (ℓ : StrongDual ℝ V) :
    ∃! u : V, IsWeakSolution a ℓ u := by
  simpa only [isWeakSolution_iff] using ha.existsUnique_forall_eq ℓ
/-- Characterization of Bubnov–Galerkin `IsPetrovGalerkinSolution` via `ha.galerkinSolution`. -/
theorem isPetrovGalerkinSolution_iff_eq_galerkinSolution (ha : IsCoercive a)
    (W : Submodule ℝ V) [CompleteSpace W] (ℓ : StrongDual ℝ V) (un : V) :
    IsPetrovGalerkinSolution a ℓ W W un ↔ un = (ha.galerkinSolution W ℓ : V) := by
  rw [isPetrovGalerkinSolution_iff]
  exact ⟨fun ⟨hunW, hun⟩ ↦ congrArg Subtype.val (ha.eq_galerkinSolution W (u_W := ⟨un, hunW⟩) hun),
    fun h ↦ h ▸ ⟨(ha.galerkinSolution W ℓ).2, fun _ hw ↦ ha.apply_galerkinSolution_eq W ℓ hw⟩⟩
/-- **Well-posedness of the Bubnov–Galerkin problem** on any complete subspace `W` of `V`. -/
theorem existsUnique_isPetrovGalerkinSolution (ha : IsCoercive a) (W : Submodule ℝ V)
    [CompleteSpace W] (ℓ : StrongDual ℝ V) : ∃! un : V, IsPetrovGalerkinSolution a ℓ W W un := by
  simpa only [isPetrovGalerkinSolution_iff] using ha.existsUnique_mem_forall_eq W ℓ
/-- **Céa's quasi-optimality bound** between `IsWeakSolution` and `IsPetrovGalerkinSolution`. -/
theorem norm_sub_le_of_isWeakSolution_of_isPetrovGalerkinSolution [CompleteSpace V]
    (ha : IsCoercive a) (W : Submodule ℝ V) [CompleteSpace W] {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) {ℓ : StrongDual ℝ V} {u un : V}
    (hu : IsWeakSolution a ℓ u) (hun : IsPetrovGalerkinSolution a ℓ W W un)
    {w : V} (hw : w ∈ W) : ‖u - un‖ ≤ (‖a‖ / α) * ‖u - w‖ := by
  rw [(isWeakSolution_iff_eq_solutionOfFunctional ha ℓ u).1 hu,
    (isPetrovGalerkinSolution_iff_eq_galerkinSolution ha W ℓ un).1 hun,
    ha.coe_galerkinSolution_eq_galerkinProjector W ℓ]
  exact ha.norm_sub_galerkinProjector_le W hα hcoer (ha.solutionOfFunctional ℓ) hw
end CoerciveHilbert
end AbstractGalerkin

/-! ### 5. Continuous-Galerkin Piecewise Polynomial ODE Time-Stepping (Subsection 2.2) -/

section ContinuousGalerkinODE
section PiecewiseDefs
/-- Uniform time-grid node $t_k = t_0 + k \Delta t$. -/
def timeGridNode (t₀ dt : ℝ) (k : ℕ) : ℝ := t₀ + (k : ℝ) * dt
theorem timeGridNode_def (t₀ dt : ℝ) (k : ℕ) : timeGridNode t₀ dt k = t₀ + (k : ℝ) * dt := by rfl
@[simp, grind =] theorem timeGridNode_zero (t₀ dt : ℝ) : timeGridNode t₀ dt 0 = t₀ := by
  simp [timeGridNode_def]
theorem timeGridNode_succ (t₀ dt : ℝ) (k : ℕ) :
    timeGridNode t₀ dt (k + 1) = timeGridNode t₀ dt k + dt := by
  simp only [timeGridNode_def, Nat.cast_add, Nat.cast_one]; ring
theorem timeGridNode_mono {t₀ dt : ℝ} (hdt : 0 ≤ dt) {j k : ℕ} (hjk : j ≤ k) :
    timeGridNode t₀ dt j ≤ timeGridNode t₀ dt k := by
  rw [timeGridNode_def, timeGridNode_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hjk) hdt) t₀
theorem strictMono_timeGridNode (t₀ : ℝ) {dt : ℝ} (hdt : 0 < dt) :
    StrictMono (timeGridNode t₀ dt) := fun _ _ hjk ↦ by
  rw [timeGridNode_def, timeGridNode_def]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hjk) hdt) t₀
/-- Global piecewise trajectory assembled from subinterval approximations `yd : Fin N → ℝ → E`. -/
noncomputable def globalPiecewiseApprox {E : Type*} [Zero E] (t₀ dt : ℝ) :
    {N : ℕ} → (Fin N → ℝ → E) → ℝ → E
  | 0, _, _ => 0
  | 1, yd, t => yd 0 t
  | N + 2, yd, t => if t ≤ timeGridNode t₀ dt (N + 1) then
      globalPiecewiseApprox t₀ dt (fun k : Fin (N + 1) ↦ yd k.castSucc) t
    else yd (Fin.last (N + 1)) t
@[simp, grind =] theorem globalPiecewiseApprox_zero {E : Type*} [Zero E] (t₀ dt : ℝ)
    (yd : Fin 0 → ℝ → E) (t : ℝ) : globalPiecewiseApprox t₀ dt yd t = 0 := by rfl
@[simp, grind =] theorem globalPiecewiseApprox_one {E : Type*} [Zero E] (t₀ dt : ℝ)
    (yd : Fin 1 → ℝ → E) (t : ℝ) : globalPiecewiseApprox t₀ dt yd t = yd 0 t := by rfl
end PiecewiseDefs

section NormedODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order autonomous ODE residual $\mathbf{R}(y, \dot{y})(t) = \dot{y}(t) - f(y(t))$. -/
noncomputable def odeResidual (f : E → E) (y : ℝ → E) (t : ℝ) : E := deriv y t - f (y t)
theorem odeResidual_def (f : E → E) (y : ℝ → E) (t : ℝ) :
    odeResidual f y t = deriv y t - f (y t) := by rfl
@[simp, grind =] theorem odeResidual_eq_zero_iff (f : E → E) (y : ℝ → E) (t : ℝ) :
    odeResidual f y t = 0 ↔ deriv y t = f (y t) := by rw [odeResidual_def, sub_eq_zero]
/-- Subinterval $L^2(t_k, t_{k+1})$ weighted residual integral $\int_{t_k}^{t_{k+1}} w(t)\cdot R(t)
\,\mathrm{d}t$. -/
noncomputable def subintervalPairing (R : ℝ → E) (w : ℝ → ℝ) (tk tk1 : ℝ) : E :=
  ∫ t in tk..tk1, w t • R t
theorem subintervalPairing_def (R : ℝ → E) (w : ℝ → ℝ) (tk tk1 : ℝ) :
    subintervalPairing R w tk tk1 = ∫ t in tk..tk1, w t • R t := by rfl
@[simp, grind =] theorem subintervalPairing_same (R : ℝ → E) (w : ℝ → ℝ) (t : ℝ) :
    subintervalPairing R w t t = 0 := by simp [subintervalPairing_def]
@[simp, grind =] theorem subintervalPairing_zero_left (w : ℝ → ℝ) (tk tk1 : ℝ) :
    subintervalPairing (0 : ℝ → E) w tk tk1 = 0 := by simp [subintervalPairing_def]
@[simp, grind =] theorem subintervalPairing_zero_right (R : ℝ → E) (tk tk1 : ℝ) :
    subintervalPairing R 0 tk tk1 = 0 := by simp [subintervalPairing_def]
/-- On `ℝ`, `subintervalPairing v w tk tk1` coincides with $\int_{t_k}^{t_{k+1}} v(t)w(t)\,
\mathrm{d}t$. -/
@[simp, grind =] theorem subintervalPairing_real_eq (v w : ℝ → ℝ) (tk tk1 : ℝ) :
    subintervalPairing v w tk tk1 = ∫ t in tk..tk1, v t * w t := by
  rw [subintervalPairing_def]; exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
/-- Local trial expansion $\sum_{i=0}^{n} \Phi_i(t) \cdot b_i$ over one subinterval. -/
def localTrialApprox {n : ℕ} (Φ : Fin (n + 1) → ℝ → ℝ) (b : Fin (n + 1) → E) (t : ℝ) : E :=
  ∑ i : Fin (n + 1), Φ i t • b i
theorem localTrialApprox_def {n : ℕ} (Φ : Fin (n + 1) → ℝ → ℝ) (b : Fin (n + 1) → E) (t : ℝ) :
    localTrialApprox Φ b t = ∑ i : Fin (n + 1), Φ i t • b i := by rfl
@[simp, grind =] theorem localTrialApprox_zero_coeffs {n : ℕ} (Φ : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    localTrialApprox Φ (0 : Fin (n + 1) → E) t = 0 := by simp [localTrialApprox_def]

/-- Multi-step **continuous-Galerkin ODE time-stepping system** with `C⁰` interface gluing and
subinterval residual orthogonality against `Φ k j.succ`. -/
structure IsContinuousGalerkinODESolution (f : E → E) (y₀ : E) (t₀ dt : ℝ) {N n : ℕ}
    (Φ : Fin N → Fin (n + 1) → ℝ → ℝ) (yd : Fin N → ℝ → E) : Prop where
  /-- Each `yd k` lies in the local trial span of `Φ k`. -/
  exists_coeffs : ∀ k : Fin N, ∃ b : Fin (n + 1) → E, yd k = localTrialApprox (Φ k) b
  /-- Initial condition at `t₀` when `0 < N`. -/
  init_eq : ∀ hN : 0 < N, yd ⟨0, hN⟩ t₀ = y₀
  /-- `C⁰` continuity gluing across every interior grid interface `t_{k+1}`. -/
  interface_eq : ∀ (k : Fin N) (hk : k.1 + 1 < N),
    yd ⟨k.1 + 1, hk⟩ (timeGridNode t₀ dt (k.1 + 1)) = yd k (timeGridNode t₀ dt (k.1 + 1))
  /-- Weighted residual orthogonality on `[t_k, t_{k+1}]` against `Φ k j.succ`. -/
  residual_orthog : ∀ (k : Fin N) (j : Fin n),
    subintervalPairing (odeResidual f (yd k)) (Φ k j.succ)
      (timeGridNode t₀ dt k.1) (timeGridNode t₀ dt (k.1 + 1)) = 0
end NormedODE

section TopologicalODE
variable {E : Type*} [Zero E]

/-- Under interface gluing (`0 ≤ dt`), `globalPiecewiseApprox t₀ dt yd` agrees with `yd k` on every
closed subinterval `[t_k, t_{k+1}]`. -/
theorem globalPiecewiseApprox_eq_of_mem_Icc {t₀ dt : ℝ} (hdt : 0 ≤ dt) :
    ∀ {N : ℕ} {yd : Fin N → ℝ → E},
      (∀ (k : Fin N) (hk : k.1 + 1 < N),
        yd ⟨k.1 + 1, hk⟩ (timeGridNode t₀ dt (k.1 + 1)) = yd k (timeGridNode t₀ dt (k.1 + 1))) →
      ∀ (k : Fin N) {t : ℝ}, t ∈ Icc (timeGridNode t₀ dt k.1) (timeGridNode t₀ dt (k.1 + 1)) →
        globalPiecewiseApprox t₀ dt yd t = yd k t
  | 0, _, _, k, _, _ => Fin.elim0 k
  | 1, yd, _, k, _, _ => by rw [Subsingleton.elim k 0]; rfl
  | N + 2, yd, hglue, k, t, ht => by
    dsimp [globalPiecewiseApprox]
    by_cases hk : k.1 < N + 1
    · simp only [ht.2.trans (timeGridNode_mono hdt (Nat.succ_le_of_lt hk)), ↓reduceIte]
      exact (globalPiecewiseApprox_eq_of_mem_Icc hdt (yd := fun j : Fin (N + 1) ↦ yd j.castSucc)
        (fun j hj ↦ hglue j.castSucc (Nat.lt_succ_of_lt hj)) ⟨k.1, hk⟩ ht).trans
        (congrArg (fun i ↦ yd i t) (Fin.ext rfl))
    · have hklast : k = Fin.last (N + 1) := by ext; simp only [Fin.val_last]; have := k.isLt; omega
      subst hklast; simp only [Fin.val_last] at ht
      by_cases htle : t ≤ timeGridNode t₀ dt (N + 1)
      · simp only [htle, ↓reduceIte]; rw [le_antisymm htle ht.1,
          globalPiecewiseApprox_eq_of_mem_Icc hdt (yd := fun j : Fin (N + 1) ↦ yd j.castSucc)
            (fun j hj ↦ hglue j.castSucc (Nat.lt_succ_of_lt hj)) (Fin.last N)
            ⟨timeGridNode_mono hdt (Nat.le_succ N), le_rfl⟩]
        exact (hglue ⟨N, Nat.lt_add_of_pos_right zero_lt_two⟩ (Nat.lt_succ_self (N + 1))).symm
      · simp only [htle, ↓reduceIte]

/-- **Global `C⁰` Continuity Theorem for Piecewise Galerkin Trajectories.** -/
theorem continuousOn_globalPiecewiseApprox [TopologicalSpace E] {t₀ dt : ℝ} (hdt : 0 ≤ dt) :
    ∀ {N : ℕ} {yd : Fin N → ℝ → E},
      (∀ (k : Fin N) (hk : k.1 + 1 < N),
        yd ⟨k.1 + 1, hk⟩ (timeGridNode t₀ dt (k.1 + 1)) = yd k (timeGridNode t₀ dt (k.1 + 1))) →
      (∀ k : Fin N, ContinuousOn (yd k)
        (Icc (timeGridNode t₀ dt k.1) (timeGridNode t₀ dt (k.1 + 1)))) →
      ContinuousOn (globalPiecewiseApprox t₀ dt yd) (Icc t₀ (timeGridNode t₀ dt N))
  | 0, _, _, _ => continuousOn_const
  | 1, yd, _, hcont => by simpa [globalPiecewiseApprox, timeGridNode_zero] using hcont 0
  | N + 2, yd, hglue, hcont => by
    classical
    let c := timeGridNode t₀ dt (N + 1); let yd' : Fin (N + 1) → ℝ → E := fun j ↦ yd j.castSucc
    have hglue' : ∀ (j : Fin (N + 1)) (hj : j.1 + 1 < N + 1),
        yd' ⟨j.1 + 1, hj⟩ (timeGridNode t₀ dt (j.1 + 1)) = yd' j (timeGridNode t₀ dt (j.1 + 1)) :=
      fun j hj ↦ hglue j.castSucc (Nat.lt_succ_of_lt hj)
    have ih := continuousOn_globalPiecewiseApprox hdt hglue' fun j ↦ hcont j.castSucc
    have hlast := hcont (Fin.last (N + 1)); simp only [Fin.val_last] at hlast
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_if_le continuous_subtype_val continuous_const
      (ih.comp continuous_subtype_val.continuousOn fun x hx ↦ ⟨x.2.1, hx⟩)
      (hlast.comp continuous_subtype_val.continuousOn fun x hx ↦ ⟨hx, x.2.2⟩) fun x hxc ↦ ?_
    change globalPiecewiseApprox t₀ dt yd' x.1 = yd (Fin.last (N + 1)) x.1
    rw [hxc, globalPiecewiseApprox_eq_of_mem_Icc hdt hglue' (Fin.last N)
      ⟨timeGridNode_mono hdt (Nat.le_succ N), le_rfl⟩]
    exact (hglue ⟨N, Nat.lt_add_of_pos_right zero_lt_two⟩ (Nat.lt_succ_self (N + 1))).symm
end TopologicalODE

/-- For `0 ≤ dt` and `0 < N`, `globalPiecewiseApprox` satisfies the initial condition `y₀` at `t₀`.
-/
theorem IsContinuousGalerkinODESolution.globalPiecewiseApprox_init {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {y₀ : E} {t₀ dt : ℝ} {N n : ℕ}
    {Φ : Fin N → Fin (n + 1) → ℝ → ℝ} {yd : Fin N → ℝ → E}
    (hsol : IsContinuousGalerkinODESolution f y₀ t₀ dt Φ yd) (hdt : 0 ≤ dt) (hN : 0 < N) :
    globalPiecewiseApprox t₀ dt yd t₀ = y₀ := by
  have ht0 : t₀ ∈ Icc (timeGridNode t₀ dt 0) (timeGridNode t₀ dt 1) := by
    rw [timeGridNode_zero, timeGridNode_succ, timeGridNode_zero]
    exact ⟨le_rfl, le_add_of_nonneg_right hdt⟩
  rw [globalPiecewiseApprox_eq_of_mem_Icc hdt hsol.interface_eq ⟨0, hN⟩ ht0]; exact hsol.init_eq hN

/-- **Non-vacuity and exact `cG(1)` amplification factor for `y' = -λ y`** (`dt > 0`, `lam ≥ 0`). -/
theorem exists_continuousGalerkinODESolution_linearDecay (t₀ : ℝ) {dt lam : ℝ} (hdt : 0 < dt)
    (hlam : 0 ≤ lam) (y₀ : ℝ) (N : ℕ) :
    let Φ : Fin N → Fin 2 → ℝ → ℝ := fun k i t ↦ if i = 0 then 1 else t - timeGridNode t₀ dt k.1
    let r : ℝ := (3 - lam * dt) / (3 + 2 * lam * dt)
    ∃ yd : Fin N → ℝ → ℝ, IsContinuousGalerkinODESolution (fun y ↦ -lam * y) y₀ t₀ dt Φ yd ∧
      ContinuousOn (globalPiecewiseApprox t₀ dt yd) (Icc t₀ (timeGridNode t₀ dt N)) ∧
      ∀ k : Fin N, yd k (timeGridNode t₀ dt (k.1 + 1)) = r ^ (k.1 + 1) * y₀ := by
  intro Φ r; have hden : 3 + 2 * lam * dt ≠ 0 := by positivity
  let b : Fin N → Fin 2 → ℝ := fun k i ↦
    if i = 0 then r ^ k.1 * y₀ else (-3 * lam / (3 + 2 * lam * dt)) * (r ^ k.1 * y₀)
  let yd : Fin N → ℝ → ℝ := fun k ↦ localTrialApprox (Φ k) (b k)
  have hyd_eq : ∀ (k : Fin N) (t : ℝ), yd k t = r ^ k.1 * y₀ +
      (t - timeGridNode t₀ dt k.1) * ((-3 * lam / (3 + 2 * lam * dt)) * (r ^ k.1 * y₀)) :=
    fun k t ↦ by simp [yd, localTrialApprox_def, Fin.sum_univ_two, Φ, b]
  have hyd_left : ∀ k : Fin N, yd k (timeGridNode t₀ dt k.1) = r ^ k.1 * y₀ := fun k ↦ by
    rw [hyd_eq, sub_self, zero_mul, add_zero]
  have hyd_right : ∀ k : Fin N, yd k (timeGridNode t₀ dt (k.1 + 1)) = r ^ (k.1 + 1) * y₀ :=
    fun k ↦ by
      rw [hyd_eq, timeGridNode_succ, add_sub_cancel_left, pow_succ']; dsimp [r]
      field_simp [hden]; ring
  have hglue : ∀ (k : Fin N) (hk : k.1 + 1 < N),
      yd ⟨k.1 + 1, hk⟩ (timeGridNode t₀ dt (k.1 + 1)) = yd k (timeGridNode t₀ dt (k.1 + 1)) :=
    fun k hk ↦ by rw [hyd_left ⟨k.1 + 1, hk⟩, hyd_right k]
  refine ⟨yd, ⟨fun k ↦ ⟨b k, rfl⟩, fun hN ↦ by simpa using hyd_left ⟨0, hN⟩, hglue, ?_⟩, ?_,
    hyd_right⟩
  · intro k j; rw [Subsingleton.elim j 0, subintervalPairing_real_eq]
    let tk := timeGridNode t₀ dt k.1; let a₀ := r ^ k.1 * y₀
    let a₁ := (-3 * lam / (3 + 2 * lam * dt)) * a₀
    have hderiv : ∀ t : ℝ, deriv (yd k) t = a₁ := fun t ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ a₀ + (s - tk) * a₁) a₁ t := by
        simpa using (((hasDerivAt_id' t).sub_const tk).mul_const a₁).const_add a₀
      have heq : yd k = fun s : ℝ ↦ a₀ + (s - tk) * a₁ := funext (hyd_eq k)
      rw [heq]; exact hd.deriv
    let P : ℝ → ℝ := fun t ↦ ((a₁ + lam * a₀) / 2) * (t - tk) ^ 2 + (lam * a₁ / 3) * (t - tk) ^ 3
    have hP : ∀ t ∈ uIcc tk (timeGridNode t₀ dt (k.1 + 1)),
        HasDerivAt P (odeResidual (fun y ↦ -lam * y) (yd k) t * Φ k (0 : Fin 1).succ t) t := by
      intro t _
      have hd2 : HasDerivAt (fun s : ℝ ↦ ((a₁ + lam * a₀) / 2) * (s - tk) ^ 2)
          ((a₁ + lam * a₀) * (t - tk)) t :=
        ((((hasDerivAt_id' t).sub_const tk).pow 2).const_mul
          ((a₁ + lam * a₀) / 2)).congr_deriv (by ring)
      have hd3 : HasDerivAt (fun s : ℝ ↦ (lam * a₁ / 3) * (s - tk) ^ 3)
          (lam * a₁ * (t - tk) ^ 2) t :=
        ((((hasDerivAt_id' t).sub_const tk).pow 3).const_mul
          (lam * a₁ / 3)).congr_deriv (by ring)
      refine (hd2.add hd3).congr_deriv ?_
      simp only [odeResidual_def, hderiv t, hyd_eq k t, Φ, Fin.succ_zero_eq_one, one_ne_zero,
        ↓reduceIte]; change _ = (a₁ - -lam * (a₀ + (t - tk) * a₁)) * (t - tk); ring
    have hcont : Continuous
        (fun t ↦ odeResidual (fun y ↦ -lam * y) (yd k) t * Φ k (0 : Fin 1).succ t) := by
      have heq : (fun t ↦ odeResidual (fun y ↦ -lam * y) (yd k) t * Φ k (0 : Fin 1).succ t) =
          fun t ↦ (a₁ - -lam * (a₀ + (t - tk) * a₁)) * (t - tk) := by
        ext t; simp only [odeResidual_def, hderiv t, hyd_eq k t, Φ, Fin.succ_zero_eq_one,
          one_ne_zero, ↓reduceIte]; rfl
      rw [heq]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP (hcont.intervalIntegrable _ _)]
    simp only [P, tk, timeGridNode_succ, add_sub_cancel_left, sub_self, a₁]; field_simp [hden]; ring
  · refine continuousOn_globalPiecewiseApprox hdt.le hglue fun k ↦ ?_
    have heq : yd k = fun t ↦ r ^ k.1 * y₀ +
        (t - timeGridNode t₀ dt k.1) * ((-3 * lam / (3 + 2 * lam * dt)) * (r ^ k.1 * y₀)) :=
      funext (hyd_eq k)
    have hcont : Continuous (yd k) := by rw [heq]; fun_prop
    exact hcont.continuousOn
end ContinuousGalerkinODE

end Papers.arxiv_2201_07327
