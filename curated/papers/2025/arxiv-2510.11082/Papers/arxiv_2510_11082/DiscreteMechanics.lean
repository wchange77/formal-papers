module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Hariz, Sina Ober-Blöbaum, Fernando
   Jimenez, "On Runge-Kutta convolution quadrature based fractional variational integrators",
   arXiv:2510.11082 (v1), https://arxiv.org/abs/2510.11082. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.EulerLagrange
public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous and Two-Point Discrete Lagrangian Mechanics

Formalization of Sections 2.1 and 2.2 ("Lagrangian Hamilton's Principle" and "Discrete
Lagrangian Hamilton's Principle") of Belgacem, Ober-Blöbaum, and Jiménez (`arXiv:2510.11082v1`),
developing continuous autonomous Lagrangian mechanics and two-point discrete variational
mechanics in Riesz gradient form on real Hilbert spaces and `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* Continuous autonomous Hamilton's principle (Section 2.1):
  `Papers.«arxiv-2510.11082».autonomousAction`,
  `Papers.«arxiv-2510.11082».autonomousAction_eq_intervalAction`,
  `Papers.«arxiv-2510.11082».lagrangianPosGrad`,
  `Papers.«arxiv-2510.11082».lagrangianVelGrad`,
  `Papers.«arxiv-2510.11082».IsAutonomousEulerLagrange`,
  `Papers.«arxiv-2510.11082».hasDerivAt_autonomousAction`,
  `Papers.«arxiv-2510.11082».isStationary_autonomousAction_c1_iff_eulerLagrange`,
  `Papers.«arxiv-2510.11082».isStationary_autonomousAction_iff_eulerLagrange_hilbert`,
  `Papers.«arxiv-2510.11082».isStationary_autonomousAction_iff_eulerLagrange`.
* Two-point discrete Hamilton's principle in Riesz slot-gradient form (Section 2.2):
  `Papers.«arxiv-2510.11082».discreteSlotGrad₁`,
  `Papers.«arxiv-2510.11082».discreteSlotGrad₁_def`,
  `Papers.«arxiv-2510.11082».discreteSlotGrad₂`,
  `Papers.«arxiv-2510.11082».discreteSlotGrad₂_def`,
  `toDual_symm_discreteMomentumMinus`,
  `toDual_symm_discreteMomentumPlus`,
  `Papers.«arxiv-2510.11082».isDiscreteEulerLagrange_iff_slotGrad_eq_zero`,
  `Papers.«arxiv-2510.11082».isStationary_discreteActionSum_iff_slotGrad_eq_zero`.

## Source correspondence

Read against `main_RKCQ.tex` (`arXiv:2510.11082v1`), Sections 2.1–2.2
(`\label{Disc_Lag_Mech}`, lines 183–223):

* Section 2.1 (`\label{ContAc}`, `\label{EL}`, lines 187–203):
  `Papers.«arxiv-2510.11082».autonomousAction`,
  `Papers.«arxiv-2510.11082».autonomousAction_eq_intervalAction`,
  `Papers.«arxiv-2510.11082».lagrangianPosGrad`,
  `Papers.«arxiv-2510.11082».lagrangianVelGrad`,
  `Papers.«arxiv-2510.11082».IsAutonomousEulerLagrange`,
  `Papers.«arxiv-2510.11082».isStationary_autonomousAction_iff_eulerLagrange`.
* Section 2.2 (`\label{Disc}`, `\label{TwoPointsApprox}`, `\label{DEL}`, lines 204–223):
  `Papers.«arxiv-2510.11082».discreteSlotGrad₁`,
  `Papers.«arxiv-2510.11082».discreteSlotGrad₂`,
  `Papers.«arxiv-2510.11082».isDiscreteEulerLagrange_iff_slotGrad_eq_zero`,
  `Papers.«arxiv-2510.11082».isStationary_discreteActionSum_iff_slotGrad_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2510_11082

open ContinuousLinearMap Filter Function MeasureTheory Set VariationalIntegrator
open scoped ContDiff Interval InnerProductSpace Topology

/-! ### 1. Continuous Autonomous Lagrangian Hamilton's Principle (Section 2.1) -/

section ContinuousAction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integral_congr_Icc {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, f t = g t) : (∫ t in a..b, f t) = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr (uIcc_of_le hab ▸ h)

/-- Continuous autonomous Lagrangian action `∫ t in 0..T, L (q t, derivWithin q (Icc 0 T) t)`
over `[0, T]`. -/
noncomputable def autonomousAction (L : E × E → ℝ) (T : ℝ) (q : ℝ → E) : ℝ :=
  ∫ t in (0 : ℝ)..T, L (q t, derivWithin q (Icc 0 T) t)

/-- Unfolding lemma for `autonomousAction`. -/
theorem autonomousAction_def (L : E × E → ℝ) (T : ℝ) (q : ℝ → E) :
    autonomousAction L T q = ∫ t in (0 : ℝ)..T, L (q t, derivWithin q (Icc 0 T) t) := rfl

@[simp, grind =] theorem autonomousAction_zero_horizon (L : E × E → ℝ) (q : ℝ → E) :
    autonomousAction L 0 q = 0 := intervalIntegral.integral_same

@[simp, grind =] theorem autonomousAction_zero_lagrangian (T : ℝ) (q : ℝ → E) :
    autonomousAction (0 : E × E → ℝ) T q = 0 := intervalIntegral.integral_zero

/-- Bridge identifying `autonomousAction` with `TauCeti.intervalAction` for `p ↦ L p.2`. -/
theorem autonomousAction_eq_intervalAction (L : E × E → ℝ) (T : ℝ) (q : ℝ → E) :
    autonomousAction L T q = TauCeti.intervalAction (fun p : ℝ × E × E ↦ L p.2) q 0 T := by
  rw [autonomousAction_def, TauCeti.intervalAction_def]

/-- For `0 ≤ T`, `autonomousAction` agrees with `TauCeti.lagrangianAction`. -/
theorem autonomousAction_eq_lagrangianAction (L : E × E → ℝ) {T : ℝ} (hT : 0 ≤ T) (q : ℝ → E) :
    autonomousAction L T q = TauCeti.lagrangianAction (fun _ ↦ L) q 0 T := by
  rw [autonomousAction_eq_intervalAction, TauCeti.intervalAction_eq_lagrangianAction _ _ hT]
end ContinuousAction

section InnerIntegrationByParts
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem integral_inner_derivWithin_add_eq_sub {T : ℝ} (hT : 0 < T) {F η : ℝ → E}
    (hF : ContDiffOn ℝ 1 F (Icc 0 T)) (hη : ContDiffOn ℝ 1 η (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, (⟪derivWithin F (Icc 0 T) t, η t⟫_ℝ +
      ⟪F t, derivWithin η (Icc 0 T) t⟫_ℝ)) = ⟪F T, η T⟫_ℝ - ⟪F 0, η 0⟫_ℝ := by
  have hu := uniqueDiffOn_Icc hT
  have hFd := hF.differentiableOn one_ne_zero; have hηd := hη.differentiableOn one_ne_zero
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ ⟪F s, η s⟫_ℝ)
      (⟪derivWithin F (Icc 0 T) t, η t⟫_ℝ + ⟪F t, derivWithin η (Icc 0 T) t⟫_ℝ) t := fun t ht ↦ by
    simpa only [add_comm] using ((hFd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.inner ℝ
      (hηd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hint : IntervalIntegrable
      (fun t ↦ ⟪derivWithin F (Icc 0 T) t, η t⟫_ℝ + ⟪F t, derivWithin η (Icc 0 T) t⟫_ℝ)
      volume 0 T := (((hF.continuousOn_derivWithin hu le_rfl).inner hη.continuousOn).add
    (hF.continuousOn.inner (hη.continuousOn_derivWithin hu le_rfl))).intervalIntegrable_of_Icc
      hT.le
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (hF.continuousOn.inner hη.continuousOn) hderiv hint
end InnerIntegrationByParts

section ContinuousGradientsAndEulerLagrange
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Riesz partial gradient `∂L/∂q` of an autonomous Lagrangian `L : E × E → ℝ` on a real Hilbert
space `E`. -/
noncomputable def lagrangianPosGrad (L : E × E → ℝ) (p : E × E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x ↦ L (x, p.2)) p.1)

/-- Unfolding lemma for `lagrangianPosGrad`. -/
theorem lagrangianPosGrad_def (L : E × E → ℝ) (p : E × E) :
    lagrangianPosGrad L p =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x ↦ L (x, p.2)) p.1) := rfl

@[simp, grind =] theorem inner_lagrangianPosGrad_left (L : E × E → ℝ) (p : E × E) (δq : E) :
    ⟪lagrangianPosGrad L p, δq⟫_ℝ = fderiv ℝ (fun x ↦ L (x, p.2)) p.1 δq :=
  InnerProductSpace.toDual_symm_apply

@[simp, grind =] theorem inner_lagrangianPosGrad_right (L : E × E → ℝ) (p : E × E) (δq : E) :
    ⟪δq, lagrangianPosGrad L p⟫_ℝ = fderiv ℝ (fun x ↦ L (x, p.2)) p.1 δq := by
  rw [real_inner_comm, inner_lagrangianPosGrad_left]

/-- Riesz partial gradient `∂L/∂v` of an autonomous Lagrangian `L : E × E → ℝ` on a real Hilbert
space `E`. -/
noncomputable def lagrangianVelGrad (L : E × E → ℝ) (p : E × E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun w ↦ L (p.1, w)) p.2)

/-- Unfolding lemma for `lagrangianVelGrad`. -/
theorem lagrangianVelGrad_def (L : E × E → ℝ) (p : E × E) :
    lagrangianVelGrad L p =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun w ↦ L (p.1, w)) p.2) := rfl

@[simp, grind =] theorem inner_lagrangianVelGrad_left (L : E × E → ℝ) (p : E × E) (δv : E) :
    ⟪lagrangianVelGrad L p, δv⟫_ℝ = fderiv ℝ (fun w ↦ L (p.1, w)) p.2 δv :=
  InnerProductSpace.toDual_symm_apply

@[simp, grind =] theorem inner_lagrangianVelGrad_right (L : E × E → ℝ) (p : E × E) (δv : E) :
    ⟪δv, lagrangianVelGrad L p⟫_ℝ = fderiv ℝ (fun w ↦ L (p.1, w)) p.2 δv := by
  rw [real_inner_comm, inner_lagrangianVelGrad_left]

/-- Joint Fréchet derivative representation of `L` via `lagrangianPosGrad` and
`lagrangianVelGrad`. -/
theorem hasFDerivAt_lagrangian_coprod {L : E × E → ℝ} {q v : E}
    (hL : DifferentiableAt ℝ L (q, v)) :
    HasFDerivAt L
      ((innerSL ℝ (lagrangianPosGrad L (q, v))).coprod (innerSL ℝ (lagrangianVelGrad L (q, v))))
      (q, v) := by
  have hf1 : HasFDerivAt (fun x ↦ L (x, v))
      ((fderiv ℝ L (q, v)).comp (ContinuousLinearMap.inl ℝ E E)) q :=
    hL.hasFDerivAt.comp q ((hasFDerivAt_id q).prodMk (hasFDerivAt_const v q))
  have hf2 : HasFDerivAt (fun w ↦ L (q, w))
      ((fderiv ℝ L (q, v)).comp (ContinuousLinearMap.inr ℝ E E)) v :=
    hL.hasFDerivAt.comp v ((hasFDerivAt_const q v).prodMk (hasFDerivAt_id v))
  refine hL.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨δq, δv⟩ ↦ ?_)
  simp only [coprod_apply, innerSL_apply_apply, inner_lagrangianPosGrad_left,
    inner_lagrangianVelGrad_left, hf1.fderiv, hf2.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]

/-- If `L` is `C^{n+1}`, then `lagrangianPosGrad L` is `C^n`. -/
theorem contDiff_lagrangianPosGrad {L : E × E → ℝ} {n : ℕ} (hL : ContDiff ℝ (n + 1) L) :
    ContDiff ℝ n (lagrangianPosGrad L) := by
  have hd : Differentiable ℝ L := hL.differentiable (by positivity)
  have heq : lagrangianPosGrad L = fun p ↦ (InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ L p).comp (ContinuousLinearMap.inl ℝ E E)) := by
    ext p : 1; rw [lagrangianPosGrad_def]
    exact congrArg _ ((hd p).hasFDerivAt.comp p.1
      ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))).fderiv
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
    ((hL.fderiv_right (m := n) (by norm_cast)).clm_comp contDiff_const)

/-- If `L` is `C^{n+1}`, then `lagrangianVelGrad L` is `C^n`. -/
theorem contDiff_lagrangianVelGrad {L : E × E → ℝ} {n : ℕ} (hL : ContDiff ℝ (n + 1) L) :
    ContDiff ℝ n (lagrangianVelGrad L) := by
  have hd : Differentiable ℝ L := hL.differentiable (by positivity)
  have heq : lagrangianVelGrad L = fun p ↦ (InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ L p).comp (ContinuousLinearMap.inr ℝ E E)) := by
    ext p : 1; rw [lagrangianVelGrad_def]
    exact congrArg _ ((hd p).hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
    ((hL.fderiv_right (m := n) (by norm_cast)).clm_comp contDiff_const)

/-- Continuity of `lagrangianPosGrad` for a `C¹` autonomous Lagrangian `L`. -/
theorem continuous_lagrangianPosGrad {L : E × E → ℝ} (hL : ContDiff ℝ 1 L) :
    Continuous (lagrangianPosGrad L) :=
  (contDiff_lagrangianPosGrad (n := 0) (by simpa using hL)).continuous

/-- Continuity of `lagrangianVelGrad` for a `C¹` autonomous Lagrangian `L`. -/
theorem continuous_lagrangianVelGrad {L : E × E → ℝ} (hL : ContDiff ℝ 1 L) :
    Continuous (lagrangianVelGrad L) :=
  (contDiff_lagrangianVelGrad (n := 0) (by simpa using hL)).continuous

/-- Autonomous Euler–Lagrange equation `(d/dt)(∂L/∂v(q(t), q'(t))) - ∂L/∂q(q(t), q'(t)) = 0`
on `[0, T]`. -/
def IsAutonomousEulerLagrange (L : E × E → ℝ) (T : ℝ) (q : ℝ → E) : Prop :=
  ∀ t ∈ Icc 0 T,
    derivWithin (fun s ↦ lagrangianVelGrad L (q s, derivWithin q (Icc 0 T) s)) (Icc 0 T) t -
      lagrangianPosGrad L (q t, derivWithin q (Icc 0 T) t) = 0

/-- Unfolding lemma for `IsAutonomousEulerLagrange`. -/
theorem isAutonomousEulerLagrange_def (L : E × E → ℝ) (T : ℝ) (q : ℝ → E) :
    IsAutonomousEulerLagrange L T q = (∀ t ∈ Icc 0 T,
      derivWithin (fun s ↦ lagrangianVelGrad L (q s, derivWithin q (Icc 0 T) s)) (Icc 0 T) t -
        lagrangianPosGrad L (q t, derivWithin q (Icc 0 T) t) = 0) := rfl

@[simp, grind =] theorem isAutonomousEulerLagrange_iff {L : E × E → ℝ} {T : ℝ} {q : ℝ → E} :
    IsAutonomousEulerLagrange L T q ↔ ∀ t ∈ Icc 0 T,
      derivWithin (fun s ↦ lagrangianVelGrad L (q s, derivWithin q (Icc 0 T) s)) (Icc 0 T) t -
        lagrangianPosGrad L (q t, derivWithin q (Icc 0 T) t) = 0 := Iff.rfl

/-- On `Ioo 0 T`, `IsAutonomousEulerLagrange` reduces to ordinary derivatives `deriv`. -/
theorem IsAutonomousEulerLagrange.deriv_eq_of_mem_Ioo {L : E × E → ℝ} {T : ℝ} {q : ℝ → E}
    (hEL : IsAutonomousEulerLagrange L T q) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (fun s ↦ lagrangianVelGrad L (q s, deriv q s)) t -
      lagrangianPosGrad L (q t, deriv q t) = 0 := by
  have hq_ev : (fun s ↦ derivWithin q (Icc 0 T) s) =ᶠ[𝓝 t] deriv q := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  have hp_ev : (fun s ↦ lagrangianVelGrad L (q s, derivWithin q (Icc 0 T) s)) =ᶠ[𝓝 t]
      fun s ↦ lagrangianVelGrad L (q s, deriv q s) :=
    hq_ev.mono fun s hs ↦ congrArg (fun v ↦ lagrangianVelGrad L (q s, v)) hs
  have h1 : derivWithin (fun s ↦ lagrangianVelGrad L (q s, derivWithin q (Icc 0 T) s))
      (Icc 0 T) t = deriv (fun s ↦ lagrangianVelGrad L (q s, deriv q s)) t := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hp_ev.deriv_eq]
  rw [← h1, ← hq_ev.self_of_nhds]; exact hEL t (Ioo_subset_Icc_self ht)

/-- First variation of `autonomousAction` for a `C¹` Lagrangian `L` along `C¹` curves `q, δq` on
`[0, T]` (`0 < T`), bridged directly to `TauCeti.firstVariation`. -/
theorem hasDerivAt_autonomousAction {L : E × E → ℝ} {T : ℝ} {q δq : ℝ → E} (hT : 0 < T)
    (hL : ContDiff ℝ 1 L) (hq : ContDiffOn ℝ 1 q (Icc 0 T))
    (hδq : ContDiffOn ℝ 1 δq (Icc 0 T)) :
    HasDerivAt (fun ε : ℝ ↦ autonomousAction L T (fun t ↦ q t + ε • δq t))
      (TauCeti.firstVariation (fun p : ℝ × E × E ↦ lagrangianPosGrad L p.2)
        (fun p : ℝ × E × E ↦ lagrangianVelGrad L p.2) q δq 0 T) 0 := by
  simp_rw [autonomousAction_eq_intervalAction]
  exact TauCeti.hasDerivAt_intervalAction_of_continuous hT (hL.continuous.comp continuous_snd)
    ((continuous_lagrangianPosGrad hL).comp continuous_snd)
    ((continuous_lagrangianVelGrad hL).comp continuous_snd)
    (fun _ _ x v ↦ hasFDerivAt_lagrangian_coprod (hL.differentiable one_ne_zero (x, v))) hq hδq

/-- Continuous Hamilton's principle (`C¹` formulation) on a real Hilbert space `E`. -/
theorem isStationary_autonomousAction_c1_iff_eulerLagrange {L : E × E → ℝ} {T : ℝ} {q : ℝ → E}
    (hT : 0 < T) (hL : ContDiff ℝ 1 L) (hq : ContDiffOn ℝ 1 q (Icc 0 T)) :
    (∀ δq : ℝ → E, ContDiffOn ℝ 1 δq (Icc 0 T) → δq 0 = 0 → δq T = 0 →
      HasDerivAt (fun ε : ℝ ↦ autonomousAction L T (fun t ↦ q t + ε • δq t)) 0 0) ↔
      ContDiffOn ℝ 1 (fun t ↦ lagrangianVelGrad L (q t, derivWithin q (Icc 0 T) t)) (Icc 0 T) ∧
        IsAutonomousEulerLagrange L T q := by
  let Gq : ℝ × E × E → E := fun p ↦ lagrangianPosGrad L p.2
  let Gv : ℝ × E × E → E := fun p ↦ lagrangianVelGrad L p.2
  have hGq : Continuous Gq := (continuous_lagrangianPosGrad hL).comp continuous_snd
  have hGv : Continuous Gv := (continuous_lagrangianVelGrad hL).comp continuous_snd
  constructor
  · intro hstat
    obtain ⟨hp, hEL⟩ := TauCeti.contDiffOn_momentum_and_eulerLagrange hT hGq hGv hq
      fun η hη hη0 hηT ↦ (hasDerivAt_autonomousAction hT hL hq hη).unique (hstat η hη hη0 hηT)
    exact ⟨hp, fun t ht ↦ sub_eq_zero.mpr (hEL t ht)⟩
  · rintro ⟨hp, hEL⟩ δq hδq hδq0 hδqT
    have hderiv := hasDerivAt_autonomousAction hT hL hq hδq
    suffices hfv0 : TauCeti.firstVariation Gq Gv q δq 0 T = 0 by rwa [hfv0] at hderiv
    have hftc := integral_inner_derivWithin_add_eq_sub hT hp hδq
    rw [hδq0, hδqT, inner_zero_right, inner_zero_right, sub_self] at hftc
    rw [TauCeti.firstVariation_def]
    refine Eq.trans (integral_congr_Icc hT.le fun t ht ↦ ?_) hftc
    dsimp only [Gq, Gv]
    rw [← sub_eq_zero.mp (hEL t ht)]

private theorem fundamental_lemma_c2_iff {T : ℝ} (hT : 0 < T) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) :
    (∀ η : ℝ → E, ContDiffOn ℝ 2 η (Icc 0 T) → η 0 = 0 → η T = 0 →
      ∫ t in (0 : ℝ)..T, ⟪f t, η t⟫_ℝ = 0) ↔ ∀ t ∈ Icc 0 T, f t = 0 := by
  have hu := uniqueDiffOn_Icc hT
  have hprim : ∀ {g : ℝ → E}, ContinuousOn g (Icc 0 T) →
      ContDiffOn ℝ 1 (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, derivWithin (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (Icc 0 T) t = g t := by
    intro g hg
    have hd : ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (g t) (Icc 0 T) t := fun t ht ↦ by
      have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right
        ((hg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)
    have hdw : ∀ t ∈ Icc 0 T, derivWithin (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (Icc 0 T) t = g t :=
      fun t ht ↦ (hd t ht).derivWithin (hu t ht)
    exact ⟨(contDiffOn_one_iff_derivWithin hu).2
      ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, hg.congr fun t ht ↦ hdw t ht⟩, hdw⟩
  constructor
  · intro h
    let F : ℝ → E := fun x ↦ ∫ s in (0 : ℝ)..x, f s
    have hF : ContDiffOn ℝ 1 F (Icc 0 T) := (hprim hf).1
    have hF' : ∀ t ∈ Icc 0 T, derivWithin F (Icc 0 T) t = f t := (hprim hf).2
    set c : E := T⁻¹ • ∫ s in (0 : ℝ)..T, F s
    have hFc : ContinuousOn (fun s ↦ F s - c) (Icc 0 T) := hF.continuousOn.sub continuousOn_const
    let η : ℝ → E := fun x ↦ ∫ s in (0 : ℝ)..x, (F s - c)
    have hη1 : ContDiffOn ℝ 1 η (Icc 0 T) := (hprim hFc).1
    have hη' : ∀ t ∈ Icc 0 T, derivWithin η (Icc 0 T) t = F t - c := (hprim hFc).2
    have hη2 : ContDiffOn ℝ 2 η (Icc 0 T) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hu]
      exact ⟨hη1.differentiableOn one_ne_zero, by simp,
        (hF.sub contDiffOn_const).congr fun t ht ↦ hη' t ht⟩
    have hη0 : η 0 = 0 := intervalIntegral.integral_same
    have hηT : η T = 0 := by
      dsimp only [η]
      rw [intervalIntegral.integral_sub (hF.continuousOn.intervalIntegrable_of_Icc hT.le)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero,
        smul_inv_smul₀ hT.ne', sub_self]
    have hibp : (∫ t in (0 : ℝ)..T, ⟪F t, F t - c⟫_ℝ) = 0 := by
      have hstep := integral_inner_derivWithin_add_eq_sub hT hF hη1
      have hcongr : (∫ t in (0 : ℝ)..T, (⟪derivWithin F (Icc 0 T) t, η t⟫_ℝ +
          ⟪F t, derivWithin η (Icc 0 T) t⟫_ℝ)) =
          ∫ t in (0 : ℝ)..T, (⟪f t, η t⟫_ℝ + ⟪F t, F t - c⟫_ℝ) :=
        integral_congr_Icc hT.le fun t ht ↦ by rw [hF' t ht, hη' t ht]
      rw [hcongr, hη0, hηT, inner_zero_right, inner_zero_right, sub_self,
        intervalIntegral.integral_add ((hf.inner hη1.continuousOn).intervalIntegrable_of_Icc hT.le)
          ((hF.continuousOn.inner hFc).intervalIntegrable_of_Icc hT.le),
        h η hη2 hη0 hηT, zero_add] at hstep
      exact hstep
    have hc0 : (∫ t in (0 : ℝ)..T, ⟪c, F t - c⟫_ℝ) = 0 := by
      have hstep := integral_inner_derivWithin_add_eq_sub hT (contDiffOn_const (c := c)) hη1
      have hcongr : (∫ t in (0 : ℝ)..T, (⟪derivWithin (fun _ : ℝ ↦ c) (Icc 0 T) t, η t⟫_ℝ +
          ⟪c, derivWithin η (Icc 0 T) t⟫_ℝ)) = ∫ t in (0 : ℝ)..T, ⟪c, F t - c⟫_ℝ :=
        integral_congr_Icc hT.le fun t ht ↦ by rw [hη' t ht]; simp
      rwa [hcongr, hη0, hηT, inner_zero_right, sub_self] at hstep
    have hnorm : ∫ t in (0 : ℝ)..T, ‖F t - c‖ ^ 2 = 0 := by
      have hsub : ∫ t in (0 : ℝ)..T, (⟪F t, F t - c⟫_ℝ - ⟪c, F t - c⟫_ℝ) = 0 := by
        rw [intervalIntegral.integral_sub
          ((hF.continuousOn.inner hFc).intervalIntegrable_of_Icc hT.le)
          ((continuousOn_const.inner hFc).intervalIntegrable_of_Icc hT.le), hibp, hc0, sub_self]
      refine Eq.trans (integral_congr_Icc hT.le fun t _ ↦ ?_) hsub
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have hFc_eq : ∀ t ∈ Icc 0 T, F t = c := fun t ht ↦ by
      by_contra hne
      linarith [intervalIntegral.integral_pos hT (f := fun s ↦ ‖F s - c‖ ^ 2) (hFc.norm.pow 2)
        (fun _ _ ↦ sq_nonneg _) ⟨t, ht, pow_pos (norm_sub_pos_iff.2 hne) 2⟩]
    intro t ht
    rw [← hF' t ht, Filter.EventuallyEq.derivWithin_eq
      (eventually_nhdsWithin_of_forall fun s hs ↦ hFc_eq s hs) (hFc_eq t ht)]; simp
  · intro hf0 η _ _ _
    rw [integral_congr_Icc hT.le (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by simp [hf0 t ht],
      intervalIntegral.integral_zero]

/-- Continuous Hamilton's principle (`C²` formulation) on a real Hilbert space `E`. -/
theorem isStationary_autonomousAction_iff_eulerLagrange_hilbert {L : E × E → ℝ} {T : ℝ}
    {q : ℝ → E} (hT : 0 < T) (hL : ContDiff ℝ 2 L) (hq : ContDiffOn ℝ 2 q (Icc 0 T)) :
    (∀ δq : ℝ → E, ContDiffOn ℝ 2 δq (Icc 0 T) → δq 0 = 0 → δq T = 0 →
      HasDerivAt (fun ε : ℝ ↦ autonomousAction L T (fun t ↦ q t + ε • δq t)) 0 0) ↔
      IsAutonomousEulerLagrange L T q := by
  have hu := uniqueDiffOn_Icc hT
  have hL1 : ContDiff ℝ 1 L := hL.of_le one_le_two
  have hq1 : ContDiffOn ℝ 1 q (Icc 0 T) := hq.of_le one_le_two
  have hL_succ : ContDiff ℝ ((1 : ℕ) + 1) L := hL
  let P : ℝ → E := fun t ↦ lagrangianVelGrad L (q t, derivWithin q (Icc 0 T) t)
  have hP : ContDiffOn ℝ 1 P (Icc 0 T) := (contDiff_lagrangianVelGrad hL_succ).comp_contDiffOn
    (hq1.prodMk (hq.derivWithin hu (by norm_num)))
  let R : ℝ → E := fun t ↦
    derivWithin P (Icc 0 T) t - lagrangianPosGrad L (q t, derivWithin q (Icc 0 T) t)
  have hR_cont : ContinuousOn R (Icc 0 T) := (hP.continuousOn_derivWithin hu le_rfl).sub
    ((continuous_lagrangianPosGrad hL1).comp_continuousOn
      (hq1.continuousOn.prodMk (hq1.continuousOn_derivWithin hu le_rfl)))
  constructor
  · intro hstat; refine (fundamental_lemma_c2_iff hT hR_cont).1 fun η hη hη0 hηT ↦ ?_
    have hη1 : ContDiffOn ℝ 1 η (Icc 0 T) := hη.of_le one_le_two
    have hfv0 := (hasDerivAt_autonomousAction hT hL1 hq1 hη1).unique (hstat η hη hη0 hηT)
    have hint_p' := ((hP.continuousOn_derivWithin hu le_rfl).inner (𝕜 := ℝ)
      hη1.continuousOn).intervalIntegrable_of_Icc (μ := volume) hT.le
    have hint_p := (hP.continuousOn.inner (𝕜 := ℝ)
      (hη1.continuousOn_derivWithin hu le_rfl)).intervalIntegrable_of_Icc (μ := volume) hT.le
    have hint_q : IntervalIntegrable
        (fun t ↦ ⟪lagrangianPosGrad L (q t, derivWithin q (Icc 0 T) t), η t⟫_ℝ) volume 0 T :=
      (((continuous_lagrangianPosGrad hL1).comp_continuousOn
        (hq1.continuousOn.prodMk (hq1.continuousOn_derivWithin hu le_rfl))).inner (𝕜 := ℝ)
          hη1.continuousOn).intervalIntegrable_of_Icc hT.le
    have hftc := integral_inner_derivWithin_add_eq_sub hT hP hη1
    rw [hη0, hηT, inner_zero_right, inner_zero_right, sub_self,
      intervalIntegral.integral_add hint_p' hint_p] at hftc
    rw [TauCeti.firstVariation_def] at hfv0; dsimp only at hfv0
    rw [intervalIntegral.integral_add hint_q hint_p] at hfv0
    have hsub : ∫ t in (0 : ℝ)..T, ⟪R t, η t⟫_ℝ =
        (∫ t in (0 : ℝ)..T, ⟪derivWithin P (Icc 0 T) t, η t⟫_ℝ) -
          ∫ t in (0 : ℝ)..T, ⟪lagrangianPosGrad L (q t, derivWithin q (Icc 0 T) t), η t⟫_ℝ := by
      rw [← intervalIntegral.integral_sub hint_p' hint_q]
      exact intervalIntegral.integral_congr fun t _ ↦ inner_sub_left _ _ _
    linarith
  · intro hEL δq hδq hδq0 hδqT
    exact (isStationary_autonomousAction_c1_iff_eulerLagrange hT hL1 hq1).2 ⟨hP, hEL⟩
      δq (hδq.of_le one_le_two) hδq0 hδqT

/-- Continuous Hamilton's principle on `EuclideanSpace ℝ (Fin d)`: for `0 < T`, a `C²` autonomous
Lagrangian `L`, and a `C²` trajectory `q` on `[0, T]`, `autonomousAction` is stationary under all
`C²` fixed-endpoint variations `δq` (`δq 0 = 0`, `δq T = 0`) if and only if
`IsAutonomousEulerLagrange L T q` holds. -/
theorem isStationary_autonomousAction_iff_eulerLagrange {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 < T) (hL : ContDiff ℝ 2 L)
    (hq : ContDiffOn ℝ 2 q (Icc 0 T)) :
    (∀ δq : ℝ → EuclideanSpace ℝ (Fin d), ContDiffOn ℝ 2 δq (Icc 0 T) →
      δq 0 = 0 → δq T = 0 →
      HasDerivAt (fun ε : ℝ ↦ autonomousAction L T (fun t ↦ q t + ε • δq t)) 0 0) ↔
      IsAutonomousEulerLagrange L T q :=
  isStationary_autonomousAction_iff_eulerLagrange_hilbert hT hL hq
end ContinuousGradientsAndEulerLagrange

/-! ### 2. Two-Point Discrete Hamilton's Principle in Riesz Gradient Form (Section 2.2) -/

section TwoPointRieszGradients
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-slot Riesz gradient `D₁ L_d(q₀, q₁) ∈ E` of a two-point discrete Lagrangian
`Ld : E → E → ℝ`. -/
noncomputable def discreteSlotGrad₁ (Ld : E → E → ℝ) (p : E × E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x ↦ Ld x p.2) p.1)

/-- Unfolding lemma for `discreteSlotGrad₁`. -/
theorem discreteSlotGrad₁_def (Ld : E → E → ℝ) (p : E × E) :
    discreteSlotGrad₁ Ld p =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x ↦ Ld x p.2) p.1) := rfl

@[simp, grind =] theorem inner_discreteSlotGrad₁_left (Ld : E → E → ℝ) (p : E × E) (v : E) :
    ⟪discreteSlotGrad₁ Ld p, v⟫_ℝ = fderiv ℝ (fun x ↦ Ld x p.2) p.1 v :=
  InnerProductSpace.toDual_symm_apply

@[simp, grind =] theorem inner_discreteSlotGrad₁_right (Ld : E → E → ℝ) (p : E × E) (v : E) :
    ⟪v, discreteSlotGrad₁ Ld p⟫_ℝ = fderiv ℝ (fun x ↦ Ld x p.2) p.1 v := by
  rw [real_inner_comm, inner_discreteSlotGrad₁_left]

/-- Second-slot Riesz gradient `D₂ L_d(q₀, q₁) ∈ E` of a two-point discrete Lagrangian
`Ld : E → E → ℝ`. -/
noncomputable def discreteSlotGrad₂ (Ld : E → E → ℝ) (p : E × E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ Ld p.1 y) p.2)

/-- Unfolding lemma for `discreteSlotGrad₂`. -/
theorem discreteSlotGrad₂_def (Ld : E → E → ℝ) (p : E × E) :
    discreteSlotGrad₂ Ld p =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ Ld p.1 y) p.2) := rfl

@[simp, grind =] theorem inner_discreteSlotGrad₂_left (Ld : E → E → ℝ) (p : E × E) (v : E) :
    ⟪discreteSlotGrad₂ Ld p, v⟫_ℝ = fderiv ℝ (fun y ↦ Ld p.1 y) p.2 v :=
  InnerProductSpace.toDual_symm_apply

@[simp, grind =] theorem inner_discreteSlotGrad₂_right (Ld : E → E → ℝ) (p : E × E) (v : E) :
    ⟪v, discreteSlotGrad₂ Ld p⟫_ℝ = fderiv ℝ (fun y ↦ Ld p.1 y) p.2 v := by
  rw [real_inner_comm, inner_discreteSlotGrad₂_left]

/-- Riesz dual identification of `discreteMomentumMinus` with `-discreteSlotGrad₁`. -/
theorem toDual_symm_discreteMomentumMinus (Ld : E → E → ℝ) (q₀ q₁ : E) :
    (InnerProductSpace.toDual ℝ E).symm (discreteMomentumMinus Ld q₀ q₁) =
      -discreteSlotGrad₁ Ld (q₀, q₁) := by
  rw [discreteMomentumMinus_def, map_neg, discreteSlotGrad₁_def]

/-- Riesz dual identification of `discreteMomentumPlus` with `discreteSlotGrad₂`. -/
theorem toDual_symm_discreteMomentumPlus (Ld : E → E → ℝ) (q₀ q₁ : E) :
    (InnerProductSpace.toDual ℝ E).symm (discreteMomentumPlus Ld q₀ q₁) =
      discreteSlotGrad₂ Ld (q₀, q₁) := by
  rw [discreteMomentumPlus_def, discreteSlotGrad₂_def]

/-- Equivalence between `IsDiscreteEulerLagrange Ld q` and the Riesz slot-gradient discrete
Euler–Lagrange equations `D₂ L_d(q_{k-1}, q_k) + D₁ L_d(q_k, q_{k+1}) = 0`. -/
theorem isDiscreteEulerLagrange_iff_slotGrad_eq_zero (Ld : E → E → ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) :
    IsDiscreteEulerLagrange Ld q ↔
      ∀ (j : Fin N) (hj : j.1 + 1 < N),
        discreteSlotGrad₂ Ld (q j.castSucc, q j.succ) +
          discreteSlotGrad₁ Ld (q j.succ, q ⟨j.1 + 2, by omega⟩) = 0 := by
  rw [isDiscreteEulerLagrange_iff]
  refine forall₂_congr fun j hj ↦ ?_
  rw [← (InnerProductSpace.toDual ℝ E).symm.map_eq_zero_iff, map_add, discreteSlotGrad₂_def,
    discreteSlotGrad₁_def]

/-- Two-point discrete Hamilton's principle in Riesz slot-gradient form on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isStationary_discreteActionSum_iff_slotGrad_eq_zero {d N : ℕ}
    {Ld : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : Fin (N + 1) → EuclideanSpace ℝ (Fin d)}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    (∀ δq : Fin (N + 1) → EuclideanSpace ℝ (Fin d), IsFixedEndpointVariation δq →
      HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i)) 0 0) ↔
      ∀ (j : Fin N) (hj : j.1 + 1 < N),
        discreteSlotGrad₂ Ld (q j.castSucc, q j.succ) +
          discreteSlotGrad₁ Ld (q j.succ, q ⟨j.1 + 2, by omega⟩) = 0 :=
  (isStationary_discreteActionSum_iff_isDiscreteEulerLagrange hLd).trans
    (isDiscreteEulerLagrange_iff_slotGrad_eq_zero Ld q)
end TwoPointRieszGradients

end Papers.arxiv_2510_11082
