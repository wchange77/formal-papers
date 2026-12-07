/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Mazgouri, A. El Ayoubi, "On the
   stability of second order parametric ordinary differential equations and applications",
   arXiv:2401.11593, https://arxiv.org/abs/2401.11593. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Preliminaries for Second-Order Parametric ODE Stability

Mathematical preliminaries for Z. Mazgouri and A. El Ayoubi, *On the stability of second order
parametric ordinary differential equations and applications* (`arXiv:2401.11593`, Section 2):

1. **Carathéodory conditions and first-order Cauchy problems**:
   `IsL1CaratheodoryOn`, `IsFirstOrderSol`,
   `uniqueness_firstOrderCauchy_of_l1_lipschitz`, and
   `existsUnique_firstOrderCauchy_of_caratheodoryLipschitz`.
2. **Second-order Cauchy problems and state-space augmentation**:
   `IsSecondOrderSol`, `firstOrderLift`, `isSecondOrderSol_iff_firstOrderSol`, and
   `existsUnique_secondOrderCauchy_of_caratheodoryLipschitz` (Section 2 corollary).
3. **Perov's nonlinear integral inequality**:
   `perov_inequality` (`\label{3}`, Mitrinović–Pečarić–Fink 1991, Theorem 1, p. 360).
4. **Energy-dissipation integral inequality**:
   `integral_norm_mul_norm_deriv_le`.

## Main declarations

* `Papers.arxiv_2401_11593.IsL1CaratheodoryOn`, `isL1CaratheodoryOn_def`, `isL1CaratheodoryOn_iff`
* `Papers.arxiv_2401_11593.IsFirstOrderSol`, `isFirstOrderSol_def`, `isFirstOrderSol_iff`
* `Papers.arxiv_2401_11593.uniqueness_firstOrderCauchy_of_l1_lipschitz`
* `Papers.arxiv_2401_11593.existsUnique_firstOrderCauchy_of_caratheodoryLipschitz`
* `Papers.arxiv_2401_11593.IsSecondOrderSol`, `isSecondOrderSol_def`, `isSecondOrderSol_iff`
* `Papers.arxiv_2401_11593.firstOrderLift`, `firstOrderLift_def`, `firstOrderLift_apply`
* `Papers.arxiv_2401_11593.isSecondOrderSol_iff_firstOrderSol`
* `Papers.arxiv_2401_11593.existsUnique_secondOrderCauchy_of_caratheodoryLipschitz`
* `Papers.arxiv_2401_11593.perov_inequality`
* `Papers.arxiv_2401_11593.integral_norm_mul_norm_deriv_le`

## Source correspondence

* `ME-Stability_of_ODE.tex` (`arXiv:2401.11593`, Section 2):
  - `\label{1}` (lines 165–180): `IsL1CaratheodoryOn`,
    `existsUnique_firstOrderCauchy_of_caratheodoryLipschitz`.
  - `\label{2}` (lines 182–187): `uniqueness_firstOrderCauchy_of_l1_lipschitz`.
  - Section 2 Corollary (lines 194–223): `firstOrderLift`, `IsSecondOrderSol`,
    `isSecondOrderSol_iff_firstOrderSol`,
    `existsUnique_secondOrderCauchy_of_caratheodoryLipschitz`.
  - `\label{3}` (lines 235–245): `perov_inequality`.
  - `\label{lm1}` (lines 249–265): `integral_norm_mul_norm_deriv_le`.

## Formalization Notes

* In `\label{1}` (`ME-Stability_of_ODE.tex`, lines 177–180), an $L^1$-Carathéodory right-hand side
  without a spatial Lipschitz bound guarantees existence rather than uniqueness; uniqueness holds
  under the integrable spatial Lipschitz condition of `\label{2}` (`ODE.IsCaratheodoryLipschitzOn`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2401_11593

/-! ### Section 2.1: $L^1$-Carathéodory functions and first-order Cauchy problems -/

section FirstOrderCauchy

variable {E : Type*} [NormedAddCommGroup E]

/-- A vector field `g : ℝ → E → E` satisfies the **$L^1$-Carathéodory conditions** on
`[0, T] × U` if:
1. for each `x ∈ U`, `t ↦ g t x` is strongly measurable on `[0, T]`;
2. for a.e. `t ∈ [0, T]`, `x ↦ g t x` is continuous on `U`;
3. there exists an integrable function `m : ℝ → ℝ` on `[0, T]` with `0 ≤ m` a.e. such that
   `‖g t x‖ ≤ m t` for all `x ∈ U` and a.e. `t ∈ [0, T]`. -/
def IsL1CaratheodoryOn (g : ℝ → E → E) (T : ℝ) (U : Set E) : Prop :=
  (∀ x ∈ U, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Icc 0 T))) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), ContinuousOn (g t) U) ∧
  ∃ m : ℝ → ℝ, IntegrableOn m (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ m t) ∧
    ∀ x ∈ U, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖g t x‖ ≤ m t

/-- Definitional unfolding of `IsL1CaratheodoryOn`. -/
theorem isL1CaratheodoryOn_def (g : ℝ → E → E) (T : ℝ) (U : Set E) :
    IsL1CaratheodoryOn g T U =
      ((∀ x ∈ U, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Icc 0 T))) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ContinuousOn (g t) U) ∧
      ∃ m : ℝ → ℝ, IntegrableOn m (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ m t) ∧
        ∀ x ∈ U, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖g t x‖ ≤ m t) :=
  rfl

/-- Characterization of `IsL1CaratheodoryOn`. -/
@[simp, grind =]
theorem isL1CaratheodoryOn_iff {g : ℝ → E → E} {T : ℝ} {U : Set E} :
    IsL1CaratheodoryOn g T U ↔
      (∀ x ∈ U, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Icc 0 T))) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ContinuousOn (g t) U) ∧
      ∃ m : ℝ → ℝ, IntegrableOn m (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ m t) ∧
        ∀ x ∈ U, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖g t x‖ ≤ m t :=
  Iff.rfl

variable [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **Carathéodory solution** on `[0, T]` to the first-order Cauchy
problem `ẋ(t) = g(t, x(t))`, `x(0) = x₀`, if `x` is absolutely continuous on `[0, T]`,
`x 0 = x₀`, and `HasDerivAt x (g t (x t)) t` for a.e. `t ∈ [0, T]`. -/
def IsFirstOrderSol (g : ℝ → E → E) (T : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval x 0 T ∧
  x 0 = x₀ ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (g t (x t)) t

/-- Definitional unfolding of `IsFirstOrderSol`. -/
theorem isFirstOrderSol_def (g : ℝ → E → E) (T : ℝ) (x₀ : E) (x : ℝ → E) :
    IsFirstOrderSol g T x₀ x =
      (AbsolutelyContinuousOnInterval x 0 T ∧
      x 0 = x₀ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (g t (x t)) t) :=
  rfl

/-- Characterization of `IsFirstOrderSol`. -/
@[simp, grind =]
theorem isFirstOrderSol_iff {g : ℝ → E → E} {T : ℝ} {x₀ : E} {x : ℝ → E} :
    IsFirstOrderSol g T x₀ x ↔
      AbsolutelyContinuousOnInterval x 0 T ∧
      x 0 = x₀ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (g t (x t)) t :=
  Iff.rfl

/-- **Uniqueness for first-order Carathéodory Cauchy problems**.
If `0 ≤ T`, `l ∈ L¹([0, T])` is a.e. nonnegative, and `‖g t x - g t y‖ ≤ l t * ‖x - y‖` for all
`x, y ∈ U` and a.e. `t ∈ [0, T]`, then any two Carathéodory solutions `x, y` of `S(g, x₀)`
remaining in `U` on `[0, T]` with integrable compositions `t ↦ g t (x t)` and `t ↦ g t (y t)`
coincide on `[0, T]`. -/
theorem uniqueness_firstOrderCauchy_of_l1_lipschitz [CompleteSpace E]
    {g : ℝ → E → E} {T : ℝ} {U : Set E} {l : ℝ → ℝ} {x₀ y₀ : E}
    (hT : 0 ≤ T) (hl : IntegrableOn l (Icc 0 T))
    (hl₀ : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ l t)
    (hlip : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x ∈ U, ∀ y ∈ U, ‖g t x - g t y‖ ≤ l t * ‖x - y‖)
    {x y : ℝ → E} (hx : IsFirstOrderSol g T x₀ x) (hy : IsFirstOrderSol g T y₀ y)
    (hx₀ : x₀ = y₀)
    (hxU : ∀ t ∈ Icc 0 T, x t ∈ U) (hyU : ∀ t ∈ Icc 0 T, y t ∈ U)
    (hgx : IntegrableOn (fun t ↦ g t (x t)) (Icc 0 T))
    (hgy : IntegrableOn (fun t ↦ g t (y t)) (Icc 0 T)) :
    EqOn x y (Icc 0 T) := by
  have hx_int : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in 0..t, g s (x s) := by
    have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hgx).mp ⟨hx.1, hx.2.2⟩
    intro t ht
    simpa only [hx.2.1] using h t ht
  have hy_int : ∀ t ∈ Icc 0 T, y t = y₀ + ∫ s in 0..t, g s (y s) := by
    have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hgy).mp ⟨hy.1, hy.2.2⟩
    intro t ht
    simpa only [hy.2.1] using h t ht
  have hx_c : ContinuousOn x (Icc 0 T) := uIcc_of_le hT ▸ hx.1.continuousOn'
  have hy_c : ContinuousOn y (Icc 0 T) := uIcc_of_le hT ▸ hy.1.continuousOn'
  have hdiff_cont : ContinuousOn (fun t ↦ ‖x t - y t‖) (Icc 0 T) := (hx_c.sub hy_c).norm
  have hgron : ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ 0 + ∫ s in 0..t, l s * ‖x s - y s‖ := by
    intro t ht
    rw [zero_add, hx_int t ht, hy_int t ht, hx₀, add_sub_add_left_eq_sub]
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hix := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hgx.mono_set hsub)
    have hiy := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hgy.mono_set hsub)
    rw [← intervalIntegral.integral_sub hix hiy]
    have hidom : IntervalIntegrable (fun s ↦ l s * ‖x s - y s‖) volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdiff_cont
      refine ((hl.mono_set hsub).norm.mul_const (max M 0)).mono'
        ((hl.mono_set hsub).aestronglyMeasurable.mul
          ((hdiff_cont.mono hsub).aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((hM s (hsub hs)).trans (le_max_left M 0)) (norm_nonneg _)
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hidom
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hlip] with s hs hst
    have hsb : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
    exact hs hsb (x s) (hxU s hsb) (y s) (hyU s hsb)
  have hbound := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    hdiff_cont hl hl₀ hgron
  intro t ht
  have h0 : ‖x t - y t‖ ≤ 0 := by simpa only [zero_mul] using hbound t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- **Global existence and uniqueness for first-order $L^1$-Carathéodory–Lipschitz Cauchy
problems** (`\label{1}`–`\label{2}`). -/
theorem existsUnique_firstOrderCauchy_of_caratheodoryLipschitz [CompleteSpace E]
    {g : ℝ → E → E} {T : ℝ} {l : ℝ → ℝ}
    (hg : ODE.IsCaratheodoryLipschitzOn g 0 T l) (x₀ : E) :
    ∃ x : ℝ → E, IsFirstOrderSol g T x₀ x ∧
      ∀ y : ℝ → E, IsFirstOrderSol g T x₀ y → EqOn y x (Icc 0 T) := by
  refine ⟨hg.forwardSol x₀, ⟨hg.absolutelyContinuousOnInterval_forwardSol x₀,
    hg.forwardSol_initial x₀, hg.ae_hasDerivAt_forwardSol x₀⟩, ?_⟩
  intro y hy
  have hy_c : ContinuousOn y (Icc 0 T) := uIcc_of_le hg.le ▸ hy.1.continuousOn'
  have hy_int : ∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in 0..t, g s (y s) := by
    have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hg.le (hg.integrableOn_comp hy_c)).mp ⟨hy.1, hy.2.2⟩
    intro t ht
    simpa only [hy.2.1] using h t ht
  exact hg.eqOn_forwardSol_of_eq_add_intervalIntegral hy_c hy_int

end FirstOrderCauchy

/-! ### Section 2.2: Second-order Cauchy problems and state-space augmentation -/

section FirstOrderLiftDef

variable {E : Type*}

/-- First-order state-space lift `f̃(t, (x, y)) = (y, f(t, x, y))` on `WithLp 2 (E × E)`. -/
def firstOrderLift (f : ℝ → E → E → E) (t : ℝ) (u : WithLp 2 (E × E)) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (u.ofLp.2, f t u.ofLp.1 u.ofLp.2)

/-- Definitional unfolding of `firstOrderLift`. -/
theorem firstOrderLift_def (f : ℝ → E → E → E) (t : ℝ) (u : WithLp 2 (E × E)) :
    firstOrderLift f t u = WithLp.toLp 2 (u.ofLp.2, f t u.ofLp.1 u.ofLp.2) :=
  rfl

/-- Coordinate evaluation of `firstOrderLift`. -/
@[simp, grind =]
theorem firstOrderLift_apply (f : ℝ → E → E → E) (t : ℝ) (x y : E) :
    firstOrderLift f t (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (y, f t x y) :=
  rfl

end FirstOrderLiftDef

section SecondOrderCauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **strong / Carathéodory solution** on `[0, T]` to the second-order
Cauchy problem `ẍ(t) = f(t, x(t), ẋ(t))`, `x(0) = x₀`, `ẋ(0) = v₀`, with velocity curve
`v : ℝ → E`, if `x` and `v` are absolutely continuous on `[0, T]`, `x 0 = x₀`, `v 0 = v₀`,
`HasDerivAt x (v t) t` for a.e. `t ∈ [0, T]`, and `HasDerivAt v (f t (x t) (v t)) t` for a.e.
`t ∈ [0, T]`. -/
def IsSecondOrderSol (f : ℝ → E → E → E) (T : ℝ) (x₀ v₀ : E) (x v : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval x 0 T ∧
  AbsolutelyContinuousOnInterval v 0 T ∧
  x 0 = x₀ ∧
  v 0 = v₀ ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (v t) t) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt v (f t (x t) (v t)) t)

/-- Definitional unfolding of `IsSecondOrderSol`. -/
theorem isSecondOrderSol_def (f : ℝ → E → E → E) (T : ℝ) (x₀ v₀ : E) (x v : ℝ → E) :
    IsSecondOrderSol f T x₀ v₀ x v =
      (AbsolutelyContinuousOnInterval x 0 T ∧
      AbsolutelyContinuousOnInterval v 0 T ∧
      x 0 = x₀ ∧
      v 0 = v₀ ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (v t) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt v (f t (x t) (v t)) t)) :=
  rfl

/-- Characterization of `IsSecondOrderSol`. -/
@[simp, grind =]
theorem isSecondOrderSol_iff {f : ℝ → E → E → E} {T : ℝ} {x₀ v₀ : E} {x v : ℝ → E} :
    IsSecondOrderSol f T x₀ v₀ x v ↔
      AbsolutelyContinuousOnInterval x 0 T ∧
      AbsolutelyContinuousOnInterval v 0 T ∧
      x 0 = x₀ ∧
      v 0 = v₀ ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (v t) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt v (f t (x t) (v t)) t) :=
  Iff.rfl

/-- Equivalence between second-order solutions `(x, v)` of `S(f, x₀, v₀)` and first-order
solutions `t ↦ WithLp.toLp 2 (x t, v t)` of `S(firstOrderLift f, (x₀, v₀))`. -/
theorem isSecondOrderSol_iff_firstOrderSol {f : ℝ → E → E → E} {T : ℝ} {x₀ v₀ : E}
    {x v : ℝ → E} :
    IsSecondOrderSol f T x₀ v₀ x v ↔
      IsFirstOrderSol (firstOrderLift f) T (WithLp.toLp 2 (x₀, v₀))
        (fun t ↦ WithLp.toLp 2 (x t, v t)) := by
  let e : WithLp 2 (E × E) ≃L[ℝ] E × E := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  have he_ac : AbsolutelyContinuousOnInterval (fun t ↦ WithLp.toLp 2 (x t, v t)) 0 T ↔
      AbsolutelyContinuousOnInterval x 0 T ∧ AbsolutelyContinuousOnInterval v 0 T := by
    constructor
    · intro h
      exact ⟨((ContinuousLinearMap.fst ℝ E E).comp
          e.toContinuousLinearMap).lipschitzWith.comp_absolutelyContinuousOnInterval h,
        ((ContinuousLinearMap.snd ℝ E E).comp
          e.toContinuousLinearMap).lipschitzWith.comp_absolutelyContinuousOnInterval h⟩
    · rintro ⟨hx, hv⟩
      exact e.symm.lipschitzWith.comp_absolutelyContinuousOnInterval (hx.prodMk hv)
  have he_init : WithLp.toLp 2 (x 0, v 0) = WithLp.toLp 2 (x₀, v₀) ↔ x 0 = x₀ ∧ v 0 = v₀ := by
    simp [WithLp.toLp.injEq, Prod.mk.injEq]
  have he_deriv :
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (fun s ↦ WithLp.toLp 2 (x s, v s))
          (firstOrderLift f t (WithLp.toLp 2 (x t, v t))) t) ↔
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (v t) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt v (f t (x t) (v t)) t) := by
    rw [← eventually_and]
    refine eventually_congr (Eventually.of_forall fun t ↦ ?_)
    constructor
    · intro h
      have h' := e.hasFDerivAt.comp_hasDerivAt t h
      exact ⟨(hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E)).comp_hasDerivAt t h',
        (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E)).comp_hasDerivAt t h'⟩
    · rintro ⟨hx, hv⟩
      exact e.symm.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hv)
  simp only [isSecondOrderSol_iff, isFirstOrderSol_iff, he_ac, he_init, he_deriv]
  tauto

/-- **Global existence and uniqueness for second-order Carathéodory–Lipschitz Cauchy problems**
(Section 2 corollary). -/
theorem existsUnique_secondOrderCauchy_of_caratheodoryLipschitz [CompleteSpace E]
    {f : ℝ → E → E → E} {T : ℝ} {l : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (firstOrderLift f) 0 T l) (x₀ v₀ : E) :
    ∃ x v : ℝ → E, IsSecondOrderSol f T x₀ v₀ x v ∧
      ∀ x' v' : ℝ → E, IsSecondOrderSol f T x₀ v₀ x' v' →
        EqOn x' x (Icc 0 T) ∧ EqOn v' v (Icc 0 T) := by
  obtain ⟨u, hu_sol, hu_uniq⟩ :=
    existsUnique_firstOrderCauchy_of_caratheodoryLipschitz hf (WithLp.toLp 2 (x₀, v₀))
  let x : ℝ → E := fun t ↦ (u t).ofLp.1
  let v : ℝ → E := fun t ↦ (u t).ofLp.2
  have hu_eq : (fun t ↦ WithLp.toLp 2 (x t, v t)) = u := by
    funext t; rfl
  have hxv_sol : IsSecondOrderSol f T x₀ v₀ x v :=
    isSecondOrderSol_iff_firstOrderSol.mpr (hu_eq ▸ hu_sol)
  refine ⟨x, v, hxv_sol, fun x' v' hxv' ↦ ?_⟩
  have hu' := hu_uniq (fun t ↦ WithLp.toLp 2 (x' t, v' t))
    (isSecondOrderSol_iff_firstOrderSol.mp hxv')
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact congrArg (fun z : WithLp 2 (E × E) ↦ z.ofLp.1) (hu' ht)
  · exact congrArg (fun z : WithLp 2 (E × E) ↦ z.ofLp.2) (hu' ht)

end SecondOrderCauchy

/-! ### Section 2.3: Perov's nonlinear integral inequality -/

section PerovInequality

private lemma perov_inequality_of_pos {u a b : ℝ → ℝ} {t₀ T c α : ℝ}
    (ht₀ : t₀ ≤ T) (hc : 0 < c) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hu : ContinuousOn u (Icc t₀ T)) (hu₀ : ∀ t ∈ Icc t₀ T, 0 ≤ u t)
    (ha : ContinuousOn a (Icc t₀ T)) (ha₀ : ∀ t ∈ Icc t₀ T, 0 ≤ a t)
    (hb : ContinuousOn b (Icc t₀ T)) (hb₀ : ∀ t ∈ Icc t₀ T, 0 ≤ b t)
    (hle : ∀ t ∈ Icc t₀ T, u t ≤ c + ∫ s in t₀..t, (a s * u s + b s * u s ^ α)) :
    ∀ t ∈ Icc t₀ T, u t ≤
      (c ^ (1 - α) * Real.exp ((1 - α) * ∫ s in t₀..t, a s) +
        (1 - α) * ∫ s in t₀..t, b s * Real.exp ((1 - α) * ∫ r in s..t, a r)) ^ (1 - α)⁻¹ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have h1α_ne : 1 - α ≠ 0 := h1α.ne'
  let g : ℝ → ℝ := fun s ↦ a s * u s + b s * u s ^ α
  have hg_cont : ContinuousOn g (Icc t₀ T) :=
    (ha.mul hu).add (hb.mul (hu.rpow_const fun _ _ ↦ Or.inr hα₀))
  have hg₀ : ∀ s ∈ Icc t₀ T, 0 ≤ g s := fun s hs ↦
    add_nonneg (mul_nonneg (ha₀ s hs) (hu₀ s hs))
      (mul_nonneg (hb₀ s hs) (Real.rpow_nonneg (hu₀ s hs) α))
  let V : ℝ → ℝ := fun t ↦ c + ∫ s in t₀..t, g s
  have hV_cont : ContinuousOn V (Icc t₀ T) :=
    (continuousOn_const (c := c)).add
      (uIcc_of_le ht₀ ▸ intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le ht₀ ▸ hg_cont.integrableOn_Icc))
  have hV_ge_c : ∀ t ∈ Icc t₀ T, c ≤ V t := fun t ht ↦
    le_add_of_nonneg_right <|
      intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hg₀ s ⟨hs.1, hs.2.trans ht.2⟩
  have hV_pos : ∀ t ∈ Icc t₀ T, 0 < V t := fun t ht ↦ hc.trans_le (hV_ge_c t ht)
  have hu_le_V : ∀ t ∈ Icc t₀ T, u t ≤ V t := hle
  let A : ℝ → ℝ := fun t ↦ (1 - α) * ∫ s in t₀..t, a s
  have hA_cont : ContinuousOn A (Icc t₀ T) :=
    continuousOn_const.mul
      (uIcc_of_le ht₀ ▸ intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le ht₀ ▸ ha.integrableOn_Icc))
  let h : ℝ → ℝ := fun s ↦ (1 - α) * b s * Real.exp (-A s)
  have hh_cont : ContinuousOn h (Icc t₀ T) :=
    (continuousOn_const.mul hb).mul (Real.continuous_exp.comp_continuousOn hA_cont.neg)
  let F : ℝ → ℝ := fun t ↦ Real.exp (-A t) * V t ^ (1 - α) - ∫ s in t₀..t, h s
  have hF_cont : ContinuousOn F (Icc t₀ T) := by
    have hVpow : ContinuousOn (fun t ↦ V t ^ (1 - α)) (Icc t₀ T) :=
      hV_cont.rpow_const fun t ht ↦ Or.inl (hV_pos t ht).ne'
    have hHint : ContinuousOn (fun t ↦ ∫ s in t₀..t, h s) (Icc t₀ T) :=
      uIcc_of_le ht₀ ▸ intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le ht₀ ▸ hh_cont.integrableOn_Icc)
    exact ((Real.continuous_exp.comp_continuousOn hA_cont.neg).mul hVpow).sub hHint
  intro t ht
  have hsub_t : Icc t₀ t ⊆ Icc t₀ T := Icc_subset_Icc_right ht.2
  have hF_deriv : ∀ s ∈ Ioo t₀ t,
      HasDerivAt F (Real.exp (-A s) *
        ((1 - α) * V s ^ (-α) * g s - (1 - α) * a s * V s ^ (1 - α) - (1 - α) * b s)) s := by
    intro s hs
    have hs_mem : s ∈ Icc t₀ T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hs_oo : s ∈ Ioo t₀ T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hdV : HasDerivAt V (g s) s := by
      refine (intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr ht₀) hs_mem)).intervalIntegrable)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_cont.mono Ioo_subset_Icc_self)
          s hs_oo)
        ((hg_cont.mono Ioo_subset_Icc_self).continuousAt
          (Ioo_mem_nhds hs_oo.1 hs_oo.2))).const_add c
    have hdVpow : HasDerivAt (fun r ↦ V r ^ (1 - α))
        ((1 - α) * V s ^ (-α) * g s) s := by
      have hpow := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl (hV_pos s hs_mem).ne')).comp
        s hdV
      exact hpow.congr_deriv (by rw [sub_sub_cancel_left])
    have hdA : HasDerivAt A ((1 - α) * a s) s := by
      refine (intervalIntegral.integral_hasDerivAt_right
        ((ha.mono (uIcc_subset_Icc (left_mem_Icc.mpr ht₀) hs_mem)).intervalIntegrable)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (ha.mono Ioo_subset_Icc_self)
          s hs_oo)
        ((ha.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hs_oo.1 hs_oo.2))).const_mul
        (1 - α)
    have hdh : HasDerivAt (fun r ↦ ∫ τ in t₀..r, h τ) (h s) s :=
      intervalIntegral.integral_hasDerivAt_right
        ((hh_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr ht₀) hs_mem)).intervalIntegrable)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hh_cont.mono Ioo_subset_Icc_self)
          s hs_oo)
        ((hh_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hs_oo.1 hs_oo.2))
    refine (((hdA.neg.exp).mul hdVpow).sub hdh).congr_deriv ?_
    dsimp only [h, Pi.neg_apply]
    ring
  have hFt_le : F t ≤ F t₀ := by
    refine image_le_of_deriv_right_le_deriv_boundary
      (f' := fun s ↦ Real.exp (-A s) *
        ((1 - α) * V s ^ (-α) * g s - (1 - α) * a s * V s ^ (1 - α) - (1 - α) * b s))
      (B := fun _ ↦ F t₀) (B' := fun _ ↦ 0)
      (hF_cont.mono hsub_t) ?_ le_rfl continuousOn_const
      (fun s _ ↦ hasDerivWithinAt_const s (Ici s) (F t₀)) ?_ (right_mem_Icc.mpr ht.1)
    · intro s hs
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · have hs_oo : t₀ ∈ Icc t₀ T := left_mem_Icc.mpr ht₀
        have hdV : HasDerivWithinAt V (g t₀) (Ici t₀) t₀ := by
          have hmem : Icc t₀ T ∈ 𝓝[>] t₀ := Icc_mem_nhdsGT_of_mem ⟨le_rfl, hs.2.trans_le ht.2⟩
          refine (intervalIntegral.integral_hasDerivWithinAt_right
            ((hg_cont.mono (uIcc_subset_Icc hs_oo hs_oo)).intervalIntegrable)
            ((hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t₀).filter_mono
              (nhdsWithin_le_of_mem hmem))
            ((hg_cont t₀ hs_oo).mono_of_mem_nhdsWithin hmem)).const_add c
        have hdVpow : HasDerivWithinAt (fun r ↦ V r ^ (1 - α))
            ((1 - α) * V t₀ ^ (-α) * g t₀) (Ici t₀) t₀ := by
          have hpow := (Real.hasDerivAt_rpow_const (p := 1 - α)
            (Or.inl (hV_pos t₀ hs_oo).ne')).comp_hasDerivWithinAt t₀ hdV
          exact hpow.congr_deriv (by rw [sub_sub_cancel_left])
        have hdA : HasDerivWithinAt A ((1 - α) * a t₀) (Ici t₀) t₀ := by
          have hmem : Icc t₀ T ∈ 𝓝[>] t₀ := Icc_mem_nhdsGT_of_mem ⟨le_rfl, hs.2.trans_le ht.2⟩
          refine (intervalIntegral.integral_hasDerivWithinAt_right
            ((ha.mono (uIcc_subset_Icc hs_oo hs_oo)).intervalIntegrable)
            ((ha.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t₀).filter_mono
              (nhdsWithin_le_of_mem hmem))
            ((ha t₀ hs_oo).mono_of_mem_nhdsWithin hmem)).const_mul (1 - α)
        have hdh : HasDerivWithinAt (fun r ↦ ∫ τ in t₀..r, h τ) (h t₀) (Ici t₀) t₀ := by
          have hmem : Icc t₀ T ∈ 𝓝[>] t₀ := Icc_mem_nhdsGT_of_mem ⟨le_rfl, hs.2.trans_le ht.2⟩
          exact intervalIntegral.integral_hasDerivWithinAt_right
            ((hh_cont.mono (uIcc_subset_Icc hs_oo hs_oo)).intervalIntegrable)
            ((hh_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t₀).filter_mono
              (nhdsWithin_le_of_mem hmem))
            ((hh_cont t₀ hs_oo).mono_of_mem_nhdsWithin hmem)
        refine (((hdA.neg.exp).mul hdVpow).sub hdh).congr_deriv ?_
        dsimp only [h, Pi.neg_apply]; ring
      · exact (hF_deriv s ⟨hs_pos, hs.2⟩).hasDerivWithinAt
    · intro s hs
      have hs_mem : s ∈ Icc t₀ T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hVs_pos : 0 < V s := hV_pos s hs_mem
      have hu_rpow : u s ^ α ≤ V s ^ α :=
        Real.rpow_le_rpow (hu₀ s hs_mem) (hu_le_V s hs_mem) hα₀
      have hg_le : g s ≤ a s * V s + b s * V s ^ α :=
        add_le_add (mul_le_mul_of_nonneg_left (hu_le_V s hs_mem) (ha₀ s hs_mem))
          (mul_le_mul_of_nonneg_left hu_rpow (hb₀ s hs_mem))
      have hfac_nonneg : 0 ≤ (1 - α) * V s ^ (-α) :=
        mul_nonneg h1α.le (Real.rpow_nonneg hVs_pos.le (-α))
      have hmul := mul_le_mul_of_nonneg_left hg_le hfac_nonneg
      have hident : (1 - α) * V s ^ (-α) * (a s * V s + b s * V s ^ α) =
          (1 - α) * a s * V s ^ (1 - α) + (1 - α) * b s := by
        have h1 : V s ^ (-α) * V s = V s ^ (1 - α) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (V s)]
          rw [← Real.rpow_add hVs_pos, neg_add_eq_sub]
        have h2 : V s ^ (-α) * V s ^ α = 1 := by
          rw [← Real.rpow_add hVs_pos, neg_add_cancel, Real.rpow_zero]
        calc (1 - α) * V s ^ (-α) * (a s * V s + b s * V s ^ α)
          _ = (1 - α) * a s * (V s ^ (-α) * V s) + (1 - α) * b s * (V s ^ (-α) * V s ^ α) := by
              ring
          _ = (1 - α) * a s * V s ^ (1 - α) + (1 - α) * b s := by rw [h1, h2, mul_one]
      have hbrack :
          (1 - α) * V s ^ (-α) * g s - (1 - α) * a s * V s ^ (1 - α) - (1 - α) * b s ≤ 0 := by
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hbrack
  have hFt₀ : F t₀ = c ^ (1 - α) := by
    simp [F, A, V, h]
  rw [hFt₀] at hFt_le
  have hVpow_le : V t ^ (1 - α) ≤
      c ^ (1 - α) * Real.exp (A t) + ∫ s in t₀..t, Real.exp (A t) * h s := by
    have hmul := mul_le_mul_of_nonneg_left hFt_le (Real.exp_pos (A t)).le
    have hlhs : Real.exp (A t) * F t =
        V t ^ (1 - α) - ∫ s in t₀..t, Real.exp (A t) * h s := by
      dsimp only [F]
      rw [mul_sub, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
        intervalIntegral.integral_const_mul]
    linarith
  have hint_eq : (∫ s in t₀..t, Real.exp (A t) * h s) =
      (1 - α) * ∫ s in t₀..t, b s * Real.exp ((1 - α) * ∫ r in s..t, a r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hsub := intervalIntegral.integral_interval_sub_left
      ((ha.mono (uIcc_subset_Icc (left_mem_Icc.mpr ht₀) ht)).intervalIntegrable (μ := volume))
      ((ha.mono
        (uIcc_subset_Icc (left_mem_Icc.mpr ht₀) ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable
        (μ := volume))
    dsimp only [h, A]
    rw [← hsub, mul_sub]
    simp only [sub_eq_add_neg, Real.exp_add]
    ring
  rw [hint_eq] at hVpow_le
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg (hV_pos t ht).le (1 - α))
    hVpow_le (inv_nonneg.mpr h1α.le)
  rw [← Real.rpow_mul (hV_pos t ht).le, mul_inv_cancel₀ h1α_ne, Real.rpow_one] at hfinal
  exact (hu_le_V t ht).trans hfinal

/-- **Perov's nonlinear integral inequality** (`\label{3}`, Mitrinović–Pečarić–Fink 1991,
Theorem 1, p. 360). If `u, a, b` are continuous and nonnegative on `[t₀, T]`, `c ≥ 0`, `0 ≤ α < 1`,
and `u(t) ≤ c + ∫ s in t₀..t, (a(s) u(s) + b(s) u(s)^α)` for all `t ∈ [t₀, T]`, then
`u(t) ≤ (c^(1 - α) exp((1 - α) ∫_{t₀}^t a(s) ds) +`
`(1 - α) ∫_{t₀}^t b(s) exp((1 - α) ∫_s^t a(r) dr) ds)^(1/(1 - α))`. -/
theorem perov_inequality {u a b : ℝ → ℝ} {t₀ T c α : ℝ}
    (ht₀ : t₀ ≤ T) (hc : 0 ≤ c) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hu : ContinuousOn u (Icc t₀ T)) (hu₀ : ∀ t ∈ Icc t₀ T, 0 ≤ u t)
    (ha : ContinuousOn a (Icc t₀ T)) (ha₀ : ∀ t ∈ Icc t₀ T, 0 ≤ a t)
    (hb : ContinuousOn b (Icc t₀ T)) (hb₀ : ∀ t ∈ Icc t₀ T, 0 ≤ b t)
    (hle : ∀ t ∈ Icc t₀ T, u t ≤ c + ∫ s in t₀..t, (a s * u s + b s * u s ^ α)) :
    ∀ t ∈ Icc t₀ T, u t ≤
      (c ^ (1 - α) * Real.exp ((1 - α) * ∫ s in t₀..t, a s) +
        (1 - α) * ∫ s in t₀..t, b s * Real.exp ((1 - α) * ∫ r in s..t, a r)) ^ (1 - α)⁻¹ := by
  intro t ht
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  let E₁ : ℝ := Real.exp ((1 - α) * ∫ s in t₀..t, a s)
  let E₂ : ℝ := (1 - α) * ∫ s in t₀..t, b s * Real.exp ((1 - α) * ∫ r in s..t, a r)
  let Φ : ℝ → ℝ := fun x ↦ (x ^ (1 - α) * E₁ + E₂) ^ (1 - α)⁻¹
  have hΦ_cont : ContinuousAt Φ c := by
    refine ContinuousAt.rpow_const ?_ (Or.inr (inv_nonneg.mpr h1α.le))
    exact ((continuousAt_id.rpow_const (Or.inr h1α.le)).mul continuousAt_const).add
      continuousAt_const
  have hshift : Tendsto (fun ε : ℝ ↦ c + ε) (𝓝[>] 0) (𝓝 c) := by
    have h0 : Tendsto (fun ε : ℝ ↦ c + ε) (𝓝 0) (𝓝 c) := by
      simpa only [add_zero] using ((continuous_const_add c).continuousAt (x := (0 : ℝ))).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (hΦ_cont.tendsto.comp hshift) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact perov_inequality_of_pos ht₀ (by linarith : 0 < c + ε) hα₀ hα₁ hu hu₀ ha ha₀ hb hb₀
    (fun s hs ↦ (hle s hs).trans (by linarith)) t ht

end PerovInequality

/-! ### Section 2.4: Energy-dissipation integral inequality -/

section EnergyLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Energy-dissipation integral inequality**.
If `f : ℝ → E` is `C¹` on `[0, T]` with `f 0 = 0`, then for every `t ∈ [0, T]`,
`∫ s in 0..t, ‖f s‖ * ‖deriv f s‖ ≤ (t / 2) * ∫ s in 0..t, ‖deriv f s‖ ^ 2`. -/
theorem integral_norm_mul_norm_deriv_le {f : ℝ → E} {T : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T)) (hf₀ : f 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in 0..t, ‖f s‖ * ‖deriv f s‖) ≤ (t / 2) * ∫ s in 0..t, ‖deriv f s‖ ^ 2 := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  have hT : 0 < T := ht_pos.trans_le ht.2
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hf_diff_Ioo : ∀ s ∈ Ioo 0 T, HasDerivAt f (deriv f s) s := fun s hs ↦
    ((hf s (Ioo_subset_Icc_self hs)).differentiableWithinAt one_ne_zero).differentiableAt
      (Icc_mem_nhds hs.1 hs.2) |>.hasDerivAt
  let v : ℝ → E := derivWithin f (Icc 0 T)
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hv_eq_Ioo : ∀ s ∈ Ioo 0 T, v s = deriv f s := fun s hs ↦
    (hf_diff_Ioo s hs).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hT) s (Ioo_subset_Icc_self hs))
  have hv_norm_int : IntervalIntegrable (fun s ↦ ‖v s‖) volume 0 t :=
    (hv_cont.norm.mono hsub).intervalIntegrable_of_Icc ht.1
  have hv_sq_int : IntervalIntegrable (fun s ↦ ‖v s‖ ^ 2) volume 0 t :=
    ((hv_cont.norm.pow 2).mono hsub).intervalIntegrable_of_Icc ht.1
  let g : ℝ → ℝ := fun r ↦ ∫ s in 0..r, ‖v s‖
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    uIcc_of_le ht.1 ▸ intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le ht.1 ▸ (hv_cont.norm.mono hsub).integrableOn_Icc)
  have hg_deriv_Ioo : ∀ s ∈ Ioo 0 t, HasDerivAt g ‖v s‖ s := by
    intro s hs
    have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hcont_at : ContinuousAt (fun r ↦ ‖v r‖) s :=
      (hv_cont.norm.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hs_oo.1 hs_oo.2)
    exact intervalIntegral.integral_hasDerivAt_right
      (hv_norm_int.mono_set (uIcc_of_le hs.1.le ▸ uIcc_of_le ht.1 ▸ Icc_subset_Icc_right hs.2.le))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hv_cont.norm.mono Ioo_subset_Icc_self) s hs_oo)
      hcont_at
  have hf_le_g : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ g s := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simp [g, hf₀]
    have hftc : (∫ r in 0..s, v r) = f s - f 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hf.continuousOn.mono (Icc_subset_Icc_right (hs.2.trans ht.2)))
        (fun r hr ↦ ?_)
        ((hv_cont.mono (Icc_subset_Icc_right (hs.2.trans ht.2))).intervalIntegrable_of_Icc hs.1)
      have hr_oo : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le (hs.2.trans ht.2)⟩
      rw [hv_eq_Ioo r hr_oo]
      exact hf_diff_Ioo r hr_oo
    rw [hf₀, sub_zero] at hftc
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm hs.1
  have hne_t : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
  have hcongr_lhs : (∫ s in 0..t, ‖f s‖ * ‖deriv f s‖) = ∫ s in 0..t, ‖f s‖ * ‖v s‖ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne_t] with s hst hs
    rw [uIoc_of_le ht.1] at hs
    have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hst).trans_le ht.2⟩
    rw [hv_eq_Ioo s hs_oo]
  have hcongr_rhs : (∫ s in 0..t, ‖deriv f s‖ ^ 2) = ∫ s in 0..t, ‖v s‖ ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne_t] with s hst hs
    rw [uIoc_of_le ht.1] at hs
    have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hst).trans_le ht.2⟩
    rw [hv_eq_Ioo s hs_oo]
  rw [hcongr_lhs, hcongr_rhs]
  have h1 : (∫ s in 0..t, ‖f s‖ * ‖v s‖) ≤ ∫ s in 0..t, g s * ‖v s‖ := by
    refine intervalIntegral.integral_mono_on ht.1
      (((hf.continuousOn.norm.mul hv_cont.norm).mono hsub).intervalIntegrable_of_Icc ht.1)
      ((hg_cont.mul (hv_cont.norm.mono hsub)).intervalIntegrable_of_Icc ht.1) fun s hs ↦
      mul_le_mul_of_nonneg_right (hf_le_g s hs) (norm_nonneg _)
  have h2 : (∫ s in 0..t, g s * ‖v s‖) = g t ^ 2 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hg_cont.mul hg_cont).div_const 2)
      (fun s hs ↦ (((hg_deriv_Ioo s hs).mul (hg_deriv_Ioo s hs)).div_const 2).congr_deriv
        (by simp only [Pi.mul_apply]; ring))
      ((hg_cont.mul (hv_cont.norm.mono hsub)).intervalIntegrable_of_Icc ht.1)
    simpa [g, sq] using hftc
  have h3 : g t ^ 2 ≤ t * ∫ s in 0..t, ‖v s‖ ^ 2 := by
    have hquad_nn : 0 ≤ ∫ s in 0..t, (t * ‖v s‖ - g t) ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
    have hquad_eq : (∫ s in 0..t, (t * ‖v s‖ - g t) ^ 2) =
        t * (t * (∫ s in 0..t, ‖v s‖ ^ 2) - g t ^ 2) := by
      have hi1 : IntervalIntegrable (fun s ↦ t ^ 2 * ‖v s‖ ^ 2) volume 0 t :=
        hv_sq_int.const_mul (t ^ 2)
      have hi2 : IntervalIntegrable (fun s ↦ 2 * t * g t * ‖v s‖) volume 0 t :=
        hv_norm_int.const_mul (2 * t * g t)
      have hi3 : IntervalIntegrable (fun _ : ℝ ↦ g t ^ 2) volume 0 t :=
        intervalIntegrable_const
      have hexp : (fun s ↦ (t * ‖v s‖ - g t) ^ 2) =
          fun s ↦ t ^ 2 * ‖v s‖ ^ 2 - 2 * t * g t * ‖v s‖ + g t ^ 2 := by
        funext s; ring
      rw [hexp, intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero]
      change t ^ 2 * (∫ s in 0..t, ‖v s‖ ^ 2) - 2 * t * g t * g t + t * g t ^ 2 = _
      ring
    rw [hquad_eq] at hquad_nn
    have hfac := nonneg_of_mul_nonneg_right hquad_nn ht_pos
    linarith
  linarith

end EnergyLemma

end Papers.arxiv_2401_11593
