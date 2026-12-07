module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luan Yang, Jingdong Zhang, Qunxi Zhu, Wei
   Lin, "Neural Event-Triggered Control with Optimal Scheduling", arXiv:2507.14653,
   https://arxiv.org/abs/2507.14653. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14653.Basic
public import Papers.arxiv_2507_14653.InterEventTime
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stability Projection Operator and Repaired Lipschitz Continuity

Formalizes the analytical stability projection operator, Euclidean nearest-point properties,
repaired global Lipschitz continuity on convex domains, and event-triggered stability and
dwell-time guarantees from Section 4 and Appendix A.1.4 of Luan Yang, Jingdong Zhang, Qunxi Zhu,
and Wei Lin, *Neural Event-Triggered Control with Optimal Scheduling* (`arXiv:2507.14653`), under
standard Lean axioms.

## Main declarations

* `affineControlField`, `affineControlField_lipschitz`,
  `etcStepField_affineControlField_lipschitzWith`, `stabilizingControllers`,
  `mem_stabilizingControllers_iff`, `stabilizingControllers_inter_field`.
* `stabProj`, `stabProj_zero`, `stabProj_eq_self_of_le`, `stabProj_eq_self`, `stabProj_idem`,
  `stabProj_mem_stabilizingControllers_of_ne`, `stabProj_mem_stabilizingControllers`,
  `stabProj_mem_stabilizingControllers_of_grad_lower`, `norm_sq_add_norm_sq_le_of_mem_halfspace`,
  `norm_sub_stabProj_le`.
* `stabProjLipBound`, `stabProjLipBound_nonneg`, `lipschitzOnWith_stabProj`.
* `stabProj_exp_decay_of_eventFunc1`, `stabProj_paperTau_pos`,
  `stabProj_eventFunc1_neg_of_lt_paperTau`, `stabProj_paperTau_le_firstTriggerTime`,
  `stabProj_hasMinInterEventTime_eventFunc1`, `stabProj_etcSwitchTrajectory_stability_and_dwell`.

## Source correspondence

* Section 4, Theorem 4.1 & Appendix A.1.4 (Theorem A.3): `affineControlField`,
  `stabilizingControllers`, `stabProj`, `stabProj_mem_stabilizingControllers`,
  `norm_sub_stabProj_le`, `stabProjLipBound`, `lipschitzOnWith_stabProj`,
  `stabProj_exp_decay_of_eventFunc1`, `stabProj_hasMinInterEventTime_eventFunc1`,
  `stabProj_etcSwitchTrajectory_stability_and_dwell`.

## Formalization Notes

* Section 4 & Appendix A.1.4:
  1. The displayed formula for $\pi(\mathbf{u}, \mathcal{U}(V))$ writes
     $\max(0, \mathcal{L}_{\mathbf{f}_{\mathbf{u}}} V - V)$ in the numerator, whereas the
     proof and invariance $\pi(\mathbf{u}, \mathcal{U}(V)) \in \mathcal{U}(V)$ require
     $\max(0, \mathcal{L}_{\mathbf{f}_{\mathbf{u}}} V + V)$ (counterexample
     `erratum2_counterexample_fin2` in `OptimalScheduling.lean`).
  2. The theorem states that $\pi(\mathbf{u}, \mathcal{U}(V))$ is Lipschitz continuous on
     $\mathcal{D}$ if and only if $\mathcal{D}$ is bounded. Neither implication holds without
     additional hypotheses: under linear gradient coercivity
     $c_1 \|\mathbf{x}\| \le \|\nabla V(\mathbf{x})\|$ with Lipschitz $\mathbf{f}_0$,
     $\mathbf{u}$, and $\nabla V$ vanishing at $\mathbf{0}$, $\pi(\mathbf{u}, \mathcal{U}(V))$
     is globally Lipschitz on any convex $\mathcal{D} \ni \mathbf{0}$, even unbounded
     (`lipschitzOnWith_stabProj`, `erratum3_counterexample_fin2`); conversely, on a bounded
     open convex domain $\mathcal{D} \ni \mathbf{0}$, boundedness alone does not imply
     Lipschitz continuity when $\|\nabla V(\mathbf{x})\| / \|\mathbf{x}\|$ degenerates near
     $\mathbf{0}$ (`erratum4_counterexample_fin2`).
  3. While `stabProj_exp_decay_of_eventFunc1` holds for any coercivity exponent $p > 0$
     ($c_2 \|\mathbf{x}\|^p \le V(\mathbf{x})$), the `eventFunc1` dwell-time theorems
     `stabProj_hasMinInterEventTime_eventFunc1` and
     `stabProj_etcSwitchTrajectory_stability_and_dwell` specialize to quadratic coercivity $p = 2$
     ($c_2 \|\mathbf{x}\|^2 \le V(\mathbf{x})$, matching Eq. (6)), which is mathematically required
     alongside Lipschitz $\nabla V$ (vanishing at $0$) and linear gradient coercivity
     $c_1 \|\mathbf{x}\| \le \|\nabla V(\mathbf{x})\|$.
-/

public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_14653

/-! ## 1. Affine Actuator Field and Stabilizing Controller Space -/

section AffineActuator

/-- Control-affine vector field `f₀ x + u`. -/
@[expose, nolint defsWithUnderscore]
def affineControlField {E : Type*} [Add E] (f₀ : E → E) (x u : E) : E := f₀ x + u

lemma affineControlField_def {E : Type*} [Add E] (f₀ : E → E) (x u : E) :
    affineControlField f₀ x u = f₀ x + u := rfl

@[simp, grind =]
theorem affineControlField_apply {E : Type*} [Add E] (f₀ : E → E) (x u : E) :
    affineControlField f₀ x u = f₀ x + u := rfl

/-- Joint `(x, u)`-Lipschitz estimate on `D` for `affineControlField f₀`. -/
theorem affineControlField_lipschitz {E : Type*} [SeminormedAddCommGroup E] {f₀ : E → E}
    {D : Set E} {lf₀ : ℝ} (hf₀ : ∀ x' ∈ D, ∀ x ∈ D, ‖f₀ x' - f₀ x‖ ≤ lf₀ * ‖x' - x‖) :
    ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_,
      ‖affineControlField f₀ x' u' - affineControlField f₀ x u_‖ ≤
        max lf₀ 1 * (‖x' - x‖ + ‖u' - u_‖) := by
  intro x' hx' x hx u' u_
  have h1 : ‖f₀ x' - f₀ x‖ ≤ lf₀ * ‖x' - x‖ := hf₀ x' hx' x hx
  have h2 : lf₀ * ‖x' - x‖ ≤ max lf₀ 1 * ‖x' - x‖ :=
    mul_le_mul_of_nonneg_right (le_max_left lf₀ 1) (norm_nonneg _)
  have h3 : ‖u' - u_‖ ≤ max lf₀ 1 * ‖u' - u_‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (le_max_right lf₀ 1)
  calc ‖affineControlField f₀ x' u' - affineControlField f₀ x u_‖
      = ‖(f₀ x' - f₀ x) + (u' - u_)‖ := by
        simp only [affineControlField_apply]; congr 1; abel
    _ ≤ ‖f₀ x' - f₀ x‖ + ‖u' - u_‖ := norm_add_le _ _
    _ ≤ max lf₀ 1 * ‖x' - x‖ + max lf₀ 1 * ‖u' - u_‖ := add_le_add (h1.trans h2) h3
    _ = max lf₀ 1 * (‖x' - x‖ + ‖u' - u_‖) := by ring

/-- Global `LipschitzWith` of frozen-control step fields `etcStepField (affineControlField f₀)`. -/
theorem etcStepField_affineControlField_lipschitzWith {E : Type*} [SeminormedAddCommGroup E]
    {f₀ : E → E} (u : E → E) {K : ℝ≥0} (hf₀ : LipschitzWith K f₀) (xHold : E) :
    LipschitzWith K (etcStepField (affineControlField f₀) u xHold) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    simpa only [etcStepField_apply, affineControlField_apply, dist_eq_norm,
      add_sub_add_right_eq_sub] using hf₀.dist_le_mul y₁ y₂

/-- Space of exponentially stabilizing controllers `{u | ∀ x ∈ D, ⟪∇V x, f₀ x + u x⟫ + V x ≤ 0}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stabilizingControllers {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f₀ : E → E) (V : E → ℝ) (D : Set E) :
    Set (E → E) :=
  {u | ∀ x ∈ D, ⟪gradient V x, f₀ x + u x⟫ + V x ≤ 0}

lemma stabilizingControllers_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f₀ : E → E) (V : E → ℝ) (D : Set E) :
    stabilizingControllers f₀ V D =
      {u | ∀ x ∈ D, ⟪gradient V x, f₀ x + u x⟫ + V x ≤ 0} := rfl

@[simp, grind =]
theorem mem_stabilizingControllers_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f₀ : E → E} {V : E → ℝ} {D : Set E}
    {u : E → E} :
    u ∈ stabilizingControllers f₀ V D ↔
      ∀ x ∈ D, ⟪gradient V x, f₀ x + u x⟫ + V x ≤ 0 := Iff.rfl

/-- Membership in `stabilizingControllers` expressed using `affineControlField`. -/
theorem stabilizingControllers_inter_field {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f₀ : E → E} {V : E → ℝ} {D : Set E}
    {u : E → E} (hu : u ∈ stabilizingControllers f₀ V D) {x : E} (hx : x ∈ D) :
    ⟪gradient V x, affineControlField f₀ x (u x)⟫ + V x ≤ 0 := by
  simpa only [affineControlField_apply] using hu x hx

end AffineActuator

/-! ## 2. Stability Projection Operator and Euclidean Nearest-Point Properties -/

section ProjectionOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Repaired analytical projection operator onto the pointwise stabilizing half-space
`⟪∇V x, f₀ x + w⟫ + V x ≤ 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stabProj (f₀ : E → E) (V : E → ℝ) (u : E → E) (x : E) : E :=
  u x - (max 0 (⟪gradient V x, f₀ x + u x⟫ + V x) / ‖gradient V x‖ ^ 2) • gradient V x

lemma stabProj_def (f₀ : E → E) (V : E → ℝ) (u : E → E) (x : E) :
    stabProj f₀ V u x =
      u x - (max 0 (⟪gradient V x, f₀ x + u x⟫ + V x) / ‖gradient V x‖ ^ 2) • gradient V x := rfl

@[simp, grind =]
theorem stabProj_apply (f₀ : E → E) (V : E → ℝ) (u : E → E) (x : E) :
    stabProj f₀ V u x =
      u x - (max 0 (⟪gradient V x, f₀ x + u x⟫ + V x) / ‖gradient V x‖ ^ 2) • gradient V x := rfl

/-- `stabProj f₀ V u` vanishes at the origin whenever `f₀ 0 = 0`, `u 0 = 0`, and `V 0 = 0`. -/
theorem stabProj_zero {f₀ : E → E} {V : E → ℝ} {u : E → E}
    (hf₀ : f₀ 0 = 0) (hu : u 0 = 0) (hV : V 0 = 0) :
    stabProj f₀ V u 0 = 0 := by
  simp [stabProj_apply, hf₀, hu, hV]

/-- Pointwise invariance of `stabProj` whenever `⟪∇V x, f₀ x + u x⟫ + V x ≤ 0`. -/
theorem stabProj_eq_self_of_le {f₀ : E → E} {V : E → ℝ} {u : E → E} {x : E}
    (hx : ⟪gradient V x, f₀ x + u x⟫ + V x ≤ 0) :
    stabProj f₀ V u x = u x := by
  rw [stabProj_apply, max_eq_left hx, zero_div, zero_smul, sub_zero]

/-- On `D`, `stabProj` acts as the identity on every controller in `stabilizingControllers`. -/
theorem stabProj_eq_self {f₀ : E → E} {V : E → ℝ} {D : Set E} {u : E → E}
    (hu : u ∈ stabilizingControllers f₀ V D) :
    ∀ x ∈ D, stabProj f₀ V u x = u x := fun _ hx ↦
  stabProj_eq_self_of_le (hu _ hx)

private lemma inner_stabProj_le_of_ne {f₀ : E → E} {V : E → ℝ} {u : E → E} {x : E}
    (hg : gradient V x ≠ 0) :
    ⟪gradient V x, f₀ x + stabProj f₀ V u x⟫ + V x ≤ 0 := by
  have hgn : ‖gradient V x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  rw [stabProj_apply, show f₀ x + (u x - (max 0 (⟪gradient V x, f₀ x + u x⟫ + V x) /
      ‖gradient V x‖ ^ 2) • gradient V x) = (f₀ x + u x) -
      (max 0 (⟪gradient V x, f₀ x + u x⟫ + V x) / ‖gradient V x‖ ^ 2) • gradient V x by abel,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hgn]
  linarith [le_max_right 0 (⟪gradient V x, f₀ x + u x⟫ + V x)]

/-- Unconditional idempotence of `stabProj`. -/
theorem stabProj_idem (f₀ : E → E) (V : E → ℝ) (u : E → E) :
    ∀ x, stabProj f₀ V (stabProj f₀ V u) x = stabProj f₀ V u x := fun x ↦ by
  by_cases hg : gradient V x = 0
  · simp [stabProj_apply, hg]
  · exact stabProj_eq_self_of_le (inner_stabProj_le_of_ne hg)

/-- `stabProj f₀ V u` lies in `stabilizingControllers f₀ V D` whenever any zero-gradient point in
`D` already satisfies `⟪∇V x, f₀ x + u x⟫ + V x ≤ 0`. -/
theorem stabProj_mem_stabilizingControllers_of_ne {f₀ : E → E} {V : E → ℝ} {D : Set E}
    {u : E → E} (hzero : ∀ x ∈ D, gradient V x = 0 → ⟪gradient V x, f₀ x + u x⟫ + V x ≤ 0) :
    stabProj f₀ V u ∈ stabilizingControllers f₀ V D := fun x hx ↦ by
  by_cases hg : gradient V x = 0
  · simpa only [stabProj_apply, hg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, zero_smul, sub_zero] using hzero x hx hg
  · exact inner_stabProj_le_of_ne hg

/-- Membership of `stabProj f₀ V u` in `stabilizingControllers f₀ V D` when `∇V` only possibly
vanishes at `0`. -/
theorem stabProj_mem_stabilizingControllers {f₀ : E → E} {V : E → ℝ} {D : Set E} {u : E → E}
    (hgrad : ∀ x ∈ D \ {0}, gradient V x ≠ 0)
    (h0 : (0 : E) ∈ D → ⟪gradient V 0, f₀ 0 + u 0⟫ + V 0 ≤ 0) :
    stabProj f₀ V u ∈ stabilizingControllers f₀ V D :=
  stabProj_mem_stabilizingControllers_of_ne fun x hx hxg ↦ by
    by_cases hx0 : x = 0
    · subst hx0; exact h0 hx
    · exact absurd hxg (hgrad x ⟨hx, hx0⟩)

/-- Membership of `stabProj f₀ V u` in `stabilizingControllers f₀ V D` under linear gradient
coercivity `c₁ * ‖x‖ ≤ ‖∇V x‖` and origin vanishing `f₀ 0 = 0`, `u 0 = 0`, `V 0 = 0`. -/
theorem stabProj_mem_stabilizingControllers_of_grad_lower {f₀ : E → E} {V : E → ℝ} {D : Set E}
    {u : E → E} {c₁ : ℝ} (hc₁ : 0 < c₁) (hf₀ : f₀ 0 = 0) (hu : u 0 = 0) (hV0 : V 0 = 0)
    (hgrad_low : ∀ x ∈ D, c₁ * ‖x‖ ≤ ‖gradient V x‖) :
    stabProj f₀ V u ∈ stabilizingControllers f₀ V D :=
  stabProj_mem_stabilizingControllers
    (fun x hx hxg ↦ by
      have hpos : 0 < c₁ * ‖x‖ := mul_pos hc₁ (norm_pos_iff.mpr hx.2)
      have hle := hgrad_low x hx.1
      rw [hxg, norm_zero] at hle
      linarith)
    (fun _ ↦ by simp [hf₀, hu, hV0])

/-- Pointwise Pythagorean inequality for Euclidean projection onto the stabilizing half-space. -/
theorem norm_sq_add_norm_sq_le_of_mem_halfspace {f₀ : E → E} {V : E → ℝ} {u : E → E} {x w : E}
    (hw : ⟪gradient V x, f₀ x + w⟫ + V x ≤ 0) :
    ‖u x - stabProj f₀ V u x‖ ^ 2 + ‖stabProj f₀ V u x - w‖ ^ 2 ≤ ‖u x - w‖ ^ 2 := by
  by_cases hg : gradient V x = 0
  · simp [stabProj_apply, hg]
  · set a := ⟪gradient V x, f₀ x + u x⟫ + V x
    rcases le_or_gt a 0 with ha | ha
    · have hp : stabProj f₀ V u x = u x := stabProj_eq_self_of_le ha
      rw [hp, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    · have hgn : ‖gradient V x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
      have hp_eq : ⟪gradient V x, f₀ x + stabProj f₀ V u x⟫ + V x = 0 := by
        rw [stabProj_apply, max_eq_right ha.le,
          show f₀ x + (u x - (a / ‖gradient V x‖ ^ 2) • gradient V x) =
            (f₀ x + u x) - (a / ‖gradient V x‖ ^ 2) • gradient V x by abel,
          inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hgn]
        dsimp [a]; ring
      have hinner_ge : 0 ≤ ⟪gradient V x, stabProj f₀ V u x - w⟫ := by
        have hdiff : ⟪gradient V x, stabProj f₀ V u x - w⟫ =
            (⟪gradient V x, f₀ x + stabProj f₀ V u x⟫ + V x) -
              (⟪gradient V x, f₀ x + w⟫ + V x) := by
          rw [show stabProj f₀ V u x - w = (f₀ x + stabProj f₀ V u x) - (f₀ x + w) by abel,
            inner_sub_right]
          ring
        linarith
      have hcoeff : 0 ≤ max 0 a / ‖gradient V x‖ ^ 2 := div_nonneg (le_max_left _ _) (sq_nonneg _)
      have horth : 0 ≤ ⟪u x - stabProj f₀ V u x, stabProj f₀ V u x - w⟫ := by
        rw [stabProj_apply, sub_sub_cancel, inner_smul_left, starRingEnd_apply, star_trivial]
        exact mul_nonneg hcoeff hinner_ge
      have hsq : ‖u x - w‖ ^ 2 =
          ‖u x - stabProj f₀ V u x‖ ^ 2 +
            2 * ⟪u x - stabProj f₀ V u x, stabProj f₀ V u x - w⟫ +
            ‖stabProj f₀ V u x - w‖ ^ 2 := by
        simpa only [sub_add_sub_cancel] using
          norm_add_sq_real (u x - stabProj f₀ V u x) (stabProj f₀ V u x - w)
      linarith

/-- Pointwise Euclidean nearest-point property of `stabProj` onto the stabilizing half-space. -/
theorem norm_sub_stabProj_le {f₀ : E → E} {V : E → ℝ} {u : E → E} {x w : E}
    (hw : ⟪gradient V x, f₀ x + w⟫ + V x ≤ 0) :
    ‖u x - stabProj f₀ V u x‖ ≤ ‖u x - w‖ := by
  have hpy := norm_sq_add_norm_sq_le_of_mem_halfspace (u := u) hw
  have hsq : ‖u x - stabProj f₀ V u x‖ ^ 2 ≤ ‖u x - w‖ ^ 2 := by
    linarith [sq_nonneg ‖stabProj f₀ V u x - w‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

end ProjectionOperator

/-! ## 3. Repaired Global Lipschitz Continuity on Convex Domains -/

section LipschitzProjection

/-- Explicit global Lipschitz bound for `stabProj f₀ V u` on any convex domain containing `0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stabProjLipBound (L_f₀ L_u L_g c₁ : ℝ) : ℝ :=
  L_u + 3 * (L_f₀ + L_u + L_g / c₁) +
    8 * (L_g / c₁) * (L_f₀ + L_u) + 6 * (L_g / c₁) ^ 2

lemma stabProjLipBound_def (L_f₀ L_u L_g c₁ : ℝ) :
    stabProjLipBound L_f₀ L_u L_g c₁ =
      L_u + 3 * (L_f₀ + L_u + L_g / c₁) +
        8 * (L_g / c₁) * (L_f₀ + L_u) + 6 * (L_g / c₁) ^ 2 := rfl

@[simp, grind =]
theorem stabProjLipBound_apply (L_f₀ L_u L_g c₁ : ℝ) :
    stabProjLipBound L_f₀ L_u L_g c₁ =
      L_u + 3 * (L_f₀ + L_u + L_g / c₁) +
        8 * (L_g / c₁) * (L_f₀ + L_u) + 6 * (L_g / c₁) ^ 2 := rfl

/-- Nonnegativity of `stabProjLipBound` for nonnegative Lipschitz bounds and `0 ≤ c₁`. -/
theorem stabProjLipBound_nonneg {L_f₀ L_u L_g c₁ : ℝ}
    (hLf₀ : 0 ≤ L_f₀) (hLu : 0 ≤ L_u) (hLg : 0 ≤ L_g) (hc₁ : 0 ≤ c₁) :
    0 ≤ stabProjLipBound L_f₀ L_u L_g c₁ := by
  rw [stabProjLipBound_apply]
  positivity

private lemma abs_sub_le_of_convex_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {D : Set E} {V : E → ℝ} {L_g : ℝ≥0}
    (hD : Convex ℝ D) (h0D : (0 : E) ∈ D) (hg0 : gradient V 0 = 0)
    (hV : ∀ z ∈ D, DifferentiableAt ℝ V z) (hg : LipschitzOnWith L_g (gradient V) D)
    {a b : E} (ha : a ∈ D) (hb : b ∈ D) :
    |V b - V a| ≤ (L_g : ℝ) * max ‖a‖ ‖b‖ * ‖b - a‖ := by
  have hseg_sub : segment ℝ a b ⊆ D := hD.segment_subset ha hb
  have hf : ∀ z ∈ segment ℝ a b,
      HasFDerivWithinAt V (InnerProductSpace.toDual ℝ E (gradient V z)) (segment ℝ a b) z :=
    fun z hz ↦ (hV z (hseg_sub hz)).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have hbound : ∀ z ∈ segment ℝ a b,
      ‖InnerProductSpace.toDual ℝ E (gradient V z)‖ ≤ (L_g : ℝ) * max ‖a‖ ‖b‖ := by
    intro z hz
    rw [(InnerProductSpace.toDual ℝ E).norm_map]
    have hgz : ‖gradient V z‖ ≤ (L_g : ℝ) * ‖z‖ := by
      simpa only [hg0, dist_zero_right] using hg.dist_le_mul z (hseg_sub hz) 0 h0D
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
    have hz_le : ‖α • a + β • b‖ ≤ max ‖a‖ ‖b‖ := by
      calc ‖α • a + β • b‖ ≤ ‖α • a‖ + ‖β • b‖ := norm_add_le _ _
        _ = α * ‖a‖ + β * ‖b‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
        _ ≤ α * max ‖a‖ ‖b‖ + β * max ‖a‖ ‖b‖ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        _ = max ‖a‖ ‖b‖ := by rw [← add_mul, hαβ, one_mul]
    exact hgz.trans (mul_le_mul_of_nonneg_left hz_le L_g.coe_nonneg)
  simpa only [Real.norm_eq_abs] using
    (convex_segment a b).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hf hbound (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)

private lemma norm_unit_sub_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : E} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) :
    ‖‖g₁‖⁻¹ • g₁ - ‖g₂‖⁻¹ • g₂‖ ≤ 2 * ‖g₁ - g₂‖ / ‖g₁‖ := by
  have hn₁ : 0 < ‖g₁‖ := norm_pos_iff.mpr hg₁
  have hn₂ : 0 < ‖g₂‖ := norm_pos_iff.mpr hg₂
  have hid : ‖g₁‖⁻¹ • g₁ - ‖g₂‖⁻¹ • g₂ =
      ‖g₁‖⁻¹ • (g₁ - g₂) + (‖g₁‖⁻¹ - ‖g₂‖⁻¹) • g₂ := by
    rw [smul_sub, sub_smul]; abel
  rw [hid]
  have h1 : ‖‖g₁‖⁻¹ • (g₁ - g₂)‖ = ‖g₁ - g₂‖ / ‖g₁‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn₁.le), inv_mul_eq_div]
  have h2 : ‖(‖g₁‖⁻¹ - ‖g₂‖⁻¹) • g₂‖ ≤ ‖g₁ - g₂‖ / ‖g₁‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      show ‖g₁‖⁻¹ - ‖g₂‖⁻¹ = (‖g₂‖ - ‖g₁‖) / (‖g₁‖ * ‖g₂‖) by
        field_simp [hn₁.ne', hn₂.ne'],
      abs_div, abs_of_pos (mul_pos hn₁ hn₂), div_mul_eq_mul_div,
      show |‖g₂‖ - ‖g₁‖| * ‖g₂‖ / (‖g₁‖ * ‖g₂‖) = |‖g₂‖ - ‖g₁‖| / ‖g₁‖ by
        field_simp [hn₁.ne', hn₂.ne']]
    exact div_le_div_of_nonneg_right
      ((abs_norm_sub_norm_le g₂ g₁).trans_eq (norm_sub_rev g₂ g₁)) hn₁.le
  calc ‖‖g₁‖⁻¹ • (g₁ - g₂) + (‖g₁‖⁻¹ - ‖g₂‖⁻¹) • g₂‖
      ≤ ‖‖g₁‖⁻¹ • (g₁ - g₂)‖ + ‖(‖g₁‖⁻¹ - ‖g₂‖⁻¹) • g₂‖ := norm_add_le _ _
    _ ≤ ‖g₁ - g₂‖ / ‖g₁‖ + ‖g₁ - g₂‖ / ‖g₁‖ := add_le_add h1.le h2
    _ = 2 * ‖g₁ - g₂‖ / ‖g₁‖ := by ring

private lemma norm_projTerm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {D : Set E} {f₀ u : E → E} {V : E → ℝ} {L_f₀ L_u L_g : ℝ≥0} {c₁ : ℝ}
    (hD : Convex ℝ D) (h0D : (0 : E) ∈ D) (hf₀_0 : f₀ 0 = 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0)
    (hg0 : gradient V 0 = 0) (hV : ∀ z ∈ D, DifferentiableAt ℝ V z)
    (hf₀ : LipschitzOnWith L_f₀ f₀ D) (hu : LipschitzOnWith L_u u D)
    (hg : LipschitzOnWith L_g (gradient V) D) (hc₁ : 0 < c₁)
    (hgrad_low : ∀ z ∈ D, c₁ * ‖z‖ ≤ ‖gradient V z‖) {z : E} (hz : z ∈ D) :
    ‖(max 0 (⟪gradient V z, f₀ z + u z⟫ + V z) / ‖gradient V z‖ ^ 2) • gradient V z‖ ≤
      ((L_f₀ : ℝ) + (L_u : ℝ) + (L_g : ℝ) / c₁) * ‖z‖ := by
  by_cases hz0 : z = 0
  · subst hz0; simp [hf₀_0, hu0, hV0]
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hgz_pos : 0 < ‖gradient V z‖ := lt_of_lt_of_le (mul_pos hc₁ hzn) (hgrad_low z hz)
    have hnorm :
        ‖(max 0 (⟪gradient V z, f₀ z + u z⟫ + V z) / ‖gradient V z‖ ^ 2) • gradient V z‖ =
          max 0 (⟪gradient V z, f₀ z + u z⟫ + V z) / ‖gradient V z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_max_left _ _) (sq_nonneg _)),
        sq, div_mul_eq_div_div, div_mul_cancel₀ _ hgz_pos.ne']
    have hfu : ‖f₀ z + u z‖ ≤ ((L_f₀ : ℝ) + (L_u : ℝ)) * ‖z‖ := by
      have hf1 : ‖f₀ z‖ ≤ (L_f₀ : ℝ) * ‖z‖ := by
        simpa only [hf₀_0, dist_zero_right] using hf₀.dist_le_mul z hz 0 h0D
      have hu1 : ‖u z‖ ≤ (L_u : ℝ) * ‖z‖ := by
        simpa only [hu0, dist_zero_right] using hu.dist_le_mul z hz 0 h0D
      calc ‖f₀ z + u z‖ ≤ ‖f₀ z‖ + ‖u z‖ := norm_add_le _ _
        _ ≤ (L_f₀ : ℝ) * ‖z‖ + (L_u : ℝ) * ‖z‖ := add_le_add hf1 hu1
        _ = ((L_f₀ : ℝ) + (L_u : ℝ)) * ‖z‖ := by ring
    have hVz : |V z| ≤ (L_g : ℝ) * ‖z‖ ^ 2 := by
      have hm := abs_sub_le_of_convex_gradient hD h0D hg0 hV hg h0D hz
      rw [hV0, sub_zero, norm_zero, max_eq_right (norm_nonneg z), sub_zero, mul_assoc, ← sq] at hm
      exact hm
    have ha_le : ⟪gradient V z, f₀ z + u z⟫ + V z ≤
        ‖gradient V z‖ * (((L_f₀ : ℝ) + (L_u : ℝ)) * ‖z‖) + (L_g : ℝ) * ‖z‖ ^ 2 := by
      have hcs : ⟪gradient V z, f₀ z + u z⟫ ≤ ‖gradient V z‖ * ‖f₀ z + u z‖ :=
        real_inner_le_norm _ _
      have h1 : ‖gradient V z‖ * ‖f₀ z + u z‖ ≤ ‖gradient V z‖ * (((L_f₀ : ℝ) + (L_u : ℝ)) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hfu hgz_pos.le
      linarith [(abs_le.mp hVz).2]
    have hb_le : max 0 (⟪gradient V z, f₀ z + u z⟫ + V z) ≤
        ‖gradient V z‖ * (((L_f₀ : ℝ) + (L_u : ℝ)) * ‖z‖) + (L_g : ℝ) * ‖z‖ ^ 2 :=
      max_le (by positivity) ha_le
    rw [hnorm]
    calc max 0 (⟪gradient V z, f₀ z + u z⟫ + V z) / ‖gradient V z‖
        ≤ (‖gradient V z‖ * (((L_f₀ : ℝ) + (L_u : ℝ)) * ‖z‖) + (L_g : ℝ) * ‖z‖ ^ 2) /
            ‖gradient V z‖ := div_le_div_of_nonneg_right hb_le hgz_pos.le
      _ = ((L_f₀ : ℝ) + (L_u : ℝ)) * ‖z‖ + ((L_g : ℝ) * ‖z‖ ^ 2) / ‖gradient V z‖ := by
          rw [add_div, mul_div_cancel_left₀ _ hgz_pos.ne']
      _ ≤ ((L_f₀ : ℝ) + (L_u : ℝ)) * ‖z‖ + ((L_g : ℝ) * ‖z‖ ^ 2) / (c₁ * ‖z‖) := by
          gcongr; exact hgrad_low z hz
      _ = ((L_f₀ : ℝ) + (L_u : ℝ) + (L_g : ℝ) / c₁) * ‖z‖ := by
          field_simp [hc₁.ne', hzn.ne']

/-- **Repaired global Lipschitz theorem for `stabProj`**: on any convex `D ∋ 0` (bounded or
unbounded), `stabProj f₀ V u` is globally Lipschitz on `D` with explicit constant
`stabProjLipBound L_f₀ L_u L_g c₁` whenever `f₀`, `u`, `∇V` are Lipschitz on `D`, vanish at `0`
along with `V 0 = 0`, `V` is differentiable on `D`, and `c₁ * ‖x‖ ≤ ‖∇V x‖` on `D`. -/
theorem lipschitzOnWith_stabProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {D : Set E} {f₀ u : E → E} {V : E → ℝ} {L_f₀ L_u L_g : ℝ≥0} {c₁ : ℝ}
    (hD : Convex ℝ D) (h0D : (0 : E) ∈ D) (hf₀_0 : f₀ 0 = 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0)
    (hg0 : gradient V 0 = 0) (hV : ∀ x ∈ D, DifferentiableAt ℝ V x)
    (hf₀ : LipschitzOnWith L_f₀ f₀ D) (hu : LipschitzOnWith L_u u D)
    (hg : LipschitzOnWith L_g (gradient V) D) (hc₁ : 0 < c₁)
    (hgrad_low : ∀ x ∈ D, c₁ * ‖x‖ ≤ ‖gradient V x‖) :
    LipschitzOnWith (Real.toNNReal (stabProjLipBound L_f₀ L_u L_g c₁)) (stabProj f₀ V u) D := by
  have hB_nn : 0 ≤ stabProjLipBound L_f₀ L_u L_g c₁ :=
    stabProjLipBound_nonneg L_f₀.coe_nonneg L_u.coe_nonneg L_g.coe_nonneg hc₁.le
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ hB_nn, dist_eq_norm, dist_eq_norm]
  let g := gradient V
  let M : ℝ := (L_f₀ : ℝ) + (L_u : ℝ)
  let q : ℝ := (L_g : ℝ) / c₁
  let P : E → E := fun z ↦
    (max 0 (⟪g z, f₀ z + u z⟫ + V z) / ‖g z‖ ^ 2) • g z
  have hP_le : ∀ z ∈ D, ‖P z‖ ≤ (M + q) * ‖z‖ := fun z hz ↦
    norm_projTerm_le hD h0D hf₀_0 hu0 hV0 hg0 hV hf₀ hu hg hc₁ hgrad_low hz
  have hsymm : ∀ a ∈ D, ∀ b ∈ D, ‖a‖ ≤ ‖b‖ →
      ‖P a - P b‖ ≤ (3 * (M + q) + 8 * q * M + 6 * q ^ 2) * ‖a - b‖ := by
    intro a ha b hb hab
    rcases le_or_gt ‖a‖ ((1 / 2 : ℝ) * ‖b‖) with hhalf | hhalf
    · have hbn : ‖b‖ ≤ 2 * ‖a - b‖ := by
        have htri : ‖b‖ - ‖a‖ ≤ ‖a - b‖ :=
          (norm_sub_norm_le b a).trans_eq (norm_sub_rev b a)
        linarith
      have han : ‖a‖ ≤ ‖a - b‖ := by linarith
      calc ‖P a - P b‖ ≤ ‖P a‖ + ‖P b‖ := norm_sub_le _ _
        _ ≤ (M + q) * ‖a‖ + (M + q) * ‖b‖ := add_le_add (hP_le a ha) (hP_le b hb)
        _ ≤ (M + q) * ‖a - b‖ + (M + q) * (2 * ‖a - b‖) := by gcongr
        _ = 3 * (M + q) * ‖a - b‖ := by ring
        _ ≤ (3 * (M + q) + 8 * q * M + 6 * q ^ 2) * ‖a - b‖ := by
          have h0 : 0 ≤ (8 * q * M + 6 * q ^ 2) * ‖a - b‖ := by positivity
          linarith
    · have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt (by positivity) hhalf
      have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le ha_pos hab
      have hga_pos : 0 < ‖g a‖ := lt_of_lt_of_le (mul_pos hc₁ ha_pos) (hgrad_low a ha)
      have hgb_pos : 0 < ‖g b‖ := lt_of_lt_of_le (mul_pos hc₁ hb_pos) (hgrad_low b hb)
      have hga_ne : g a ≠ 0 := norm_ne_zero_iff.mp hga_pos.ne'
      have hgb_ne : g b ≠ 0 := norm_ne_zero_iff.mp hgb_pos.ne'
      have hb_lt_2a : ‖b‖ ≤ 2 * ‖a‖ := by linarith
      let gHat : E → E := fun z ↦ ‖g z‖⁻¹ • g z
      let α : E → ℝ := fun z ↦ (⟪g z, f₀ z + u z⟫ + V z) / ‖g z‖
      let r : E → ℝ := fun z ↦ max 0 (⟪g z, f₀ z + u z⟫ + V z) / ‖g z‖
      have hr_eq : ∀ z : E, 0 < ‖g z‖ → r z = max 0 (α z) := fun z hgz ↦ by
        dsimp only [r, α]
        rcases le_total 0 (⟪g z, f₀ z + u z⟫ + V z) with h | h
        · rw [max_eq_right h, max_eq_right (div_nonneg h hgz.le)]
        · rw [max_eq_left h, zero_div, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hgz.le)]
      have hP_eq : ∀ z : E, P z = r z • gHat z := fun z ↦ by
        dsimp only [P, r, gHat]
        rw [smul_smul, sq, div_mul_eq_div_div, div_eq_mul_inv]
      have hgHat_norm : ‖gHat a‖ = 1 := by
        dsimp only [gHat]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hga_pos.le), inv_mul_cancel₀ hga_pos.ne']
      have hg_lip : ‖g a - g b‖ ≤ (L_g : ℝ) * ‖a - b‖ := by
        simpa only [dist_eq_norm] using hg.dist_le_mul a ha b hb
      have hgHat_diff : ‖gHat a - gHat b‖ ≤ 2 * q * (‖a - b‖ / ‖a‖) := by
        have h1 := norm_unit_sub_unit_le hga_ne hgb_ne
        have h2 : 2 * ‖g a - g b‖ / ‖g a‖ ≤ 2 * ((L_g : ℝ) * ‖a - b‖) / (c₁ * ‖a‖) := by
          gcongr; exact hgrad_low a ha
        calc ‖gHat a - gHat b‖ ≤ 2 * ‖g a - g b‖ / ‖g a‖ := h1
          _ ≤ 2 * ((L_g : ℝ) * ‖a - b‖) / (c₁ * ‖a‖) := h2
          _ = 2 * q * (‖a - b‖ / ‖a‖) := by dsimp only [q]; ring
      have hrb_le : 0 ≤ r b ∧ r b ≤ (M + q) * ‖b‖ := by
        have hPb : ‖P b‖ = r b := by
          dsimp only [P, r]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_max_left _ _) (sq_nonneg _)),
            sq, div_mul_eq_div_div, div_mul_cancel₀ _ hgb_pos.ne']
        exact ⟨hPb ▸ norm_nonneg _, hPb ▸ hP_le b hb⟩
      have hterm2 : r b * ‖gHat a - gHat b‖ ≤ (4 * q * M + 4 * q ^ 2) * ‖a - b‖ := by
        have h1 : r b * ‖gHat a - gHat b‖ ≤ ((M + q) * ‖b‖) * (2 * q * (‖a - b‖ / ‖a‖)) :=
          mul_le_mul hrb_le.2 hgHat_diff (norm_nonneg _) (by positivity)
        have h2 : ((M + q) * ‖b‖) * (2 * q * (‖a - b‖ / ‖a‖)) =
            (2 * q * (M + q) * ‖a - b‖) * (‖b‖ / ‖a‖) := by ring
        have hba : ‖b‖ / ‖a‖ ≤ 2 := (div_le_iff₀ ha_pos).mpr hb_lt_2a
        have h3 : (2 * q * (M + q) * ‖a - b‖) * (‖b‖ / ‖a‖) ≤
            (2 * q * (M + q) * ‖a - b‖) * 2 :=
          mul_le_mul_of_nonneg_left hba (by positivity)
        calc r b * ‖gHat a - gHat b‖ ≤ (2 * q * (M + q) * ‖a - b‖) * 2 :=
              h1.trans (h2 ▸ h3)
          _ = (4 * q * M + 4 * q ^ 2) * ‖a - b‖ := by ring
      have hα_split : ∀ z : E, 0 < ‖g z‖ →
          α z = ⟪gHat z, f₀ z + u z⟫ + V z / ‖g z‖ := fun z hgz ↦ by
        dsimp only [α, gHat]
        rw [inner_smul_left, starRingEnd_apply, star_trivial]
        field_simp [hgz.ne']
      have hinner_diff :
          |⟪gHat a, f₀ a + u a⟫ - ⟪gHat b, f₀ b + u b⟫| ≤ (M + 4 * q * M) * ‖a - b‖ := by
        have hid : ⟪gHat a, f₀ a + u a⟫ - ⟪gHat b, f₀ b + u b⟫ =
            ⟪gHat a, (f₀ a - f₀ b) + (u a - u b)⟫ + ⟪gHat a - gHat b, f₀ b + u b⟫ := by
          rw [show (f₀ a - f₀ b) + (u a - u b) = (f₀ a + u a) - (f₀ b + u b) by abel,
            inner_sub_right, inner_sub_left]; ring
        have hpart1 : |⟪gHat a, (f₀ a - f₀ b) + (u a - u b)⟫| ≤ M * ‖a - b‖ := by
          have hf1 : ‖f₀ a - f₀ b‖ ≤ (L_f₀ : ℝ) * ‖a - b‖ := by
            simpa only [dist_eq_norm] using hf₀.dist_le_mul a ha b hb
          have hu1 : ‖u a - u b‖ ≤ (L_u : ℝ) * ‖a - b‖ := by
            simpa only [dist_eq_norm] using hu.dist_le_mul a ha b hb
          calc |⟪gHat a, (f₀ a - f₀ b) + (u a - u b)⟫|
              ≤ ‖gHat a‖ * ‖(f₀ a - f₀ b) + (u a - u b)‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * (‖f₀ a - f₀ b‖ + ‖u a - u b‖) := by
              rw [hgHat_norm]; gcongr; exact norm_add_le _ _
            _ ≤ ((L_f₀ : ℝ) * ‖a - b‖ + (L_u : ℝ) * ‖a - b‖) := by
              rw [one_mul]; exact add_le_add hf1 hu1
            _ = M * ‖a - b‖ := by dsimp only [M]; ring
        have hfub : ‖f₀ b + u b‖ ≤ M * ‖b‖ := by
          have hf1 : ‖f₀ b‖ ≤ (L_f₀ : ℝ) * ‖b‖ := by
            simpa only [hf₀_0, dist_zero_right] using hf₀.dist_le_mul b hb 0 h0D
          have hu1 : ‖u b‖ ≤ (L_u : ℝ) * ‖b‖ := by
            simpa only [hu0, dist_zero_right] using hu.dist_le_mul b hb 0 h0D
          calc ‖f₀ b + u b‖ ≤ ‖f₀ b‖ + ‖u b‖ := norm_add_le _ _
            _ ≤ (L_f₀ : ℝ) * ‖b‖ + (L_u : ℝ) * ‖b‖ := add_le_add hf1 hu1
            _ = M * ‖b‖ := by dsimp only [M]; ring
        have hpart2 : |⟪gHat a - gHat b, f₀ b + u b⟫| ≤ 4 * q * M * ‖a - b‖ := by
          have h1 : |⟪gHat a - gHat b, f₀ b + u b⟫| ≤ ‖gHat a - gHat b‖ * ‖f₀ b + u b‖ :=
            abs_real_inner_le_norm _ _
          have h2 : ‖gHat a - gHat b‖ * ‖f₀ b + u b‖ ≤ (2 * q * (‖a - b‖ / ‖a‖)) * (M * ‖b‖) :=
            mul_le_mul hgHat_diff hfub (norm_nonneg _) (by positivity)
          have h3 : (2 * q * (‖a - b‖ / ‖a‖)) * (M * ‖b‖) =
              (2 * q * M * ‖a - b‖) * (‖b‖ / ‖a‖) := by ring
          have hba : ‖b‖ / ‖a‖ ≤ 2 := (div_le_iff₀ ha_pos).mpr hb_lt_2a
          have h4 : (2 * q * M * ‖a - b‖) * (‖b‖ / ‖a‖) ≤ (2 * q * M * ‖a - b‖) * 2 :=
            mul_le_mul_of_nonneg_left hba (by positivity)
          linarith
        rw [hid]
        exact (abs_add_le _ _).trans (by linarith)
      have hV_diff : |V a / ‖g a‖ - V b / ‖g b‖| ≤ (2 * q + 2 * q ^ 2) * ‖a - b‖ := by
        have hid : V a / ‖g a‖ - V b / ‖g b‖ =
            (V a - V b) / ‖g a‖ + V b * (‖g b‖ - ‖g a‖) / (‖g a‖ * ‖g b‖) := by
          field_simp [hga_pos.ne', hgb_pos.ne']; ring
        have hVab : |V a - V b| ≤ (L_g : ℝ) * ‖b‖ * ‖a - b‖ := by
          have hm := abs_sub_le_of_convex_gradient hD h0D hg0 hV hg hb ha
          rwa [max_eq_left hab] at hm
        have hVb : |V b| ≤ (L_g : ℝ) * ‖b‖ ^ 2 := by
          have hm := abs_sub_le_of_convex_gradient hD h0D hg0 hV hg h0D hb
          rw [hV0, sub_zero, norm_zero, max_eq_right (norm_nonneg b), sub_zero, mul_assoc,
            ← sq] at hm
          exact hm
        have hba : ‖b‖ / ‖a‖ ≤ 2 := (div_le_iff₀ ha_pos).mpr hb_lt_2a
        have hp1 : |(V a - V b) / ‖g a‖| ≤ 2 * q * ‖a - b‖ := by
          rw [abs_div, abs_of_pos hga_pos]
          calc |V a - V b| / ‖g a‖ ≤ ((L_g : ℝ) * ‖b‖ * ‖a - b‖) / (c₁ * ‖a‖) := by
                gcongr; exact hgrad_low a ha
            _ = (q * ‖a - b‖) * (‖b‖ / ‖a‖) := by dsimp only [q]; ring
            _ ≤ (q * ‖a - b‖) * 2 := mul_le_mul_of_nonneg_left hba (by positivity)
            _ = 2 * q * ‖a - b‖ := by ring
        have hp2 : |V b * (‖g b‖ - ‖g a‖) / (‖g a‖ * ‖g b‖)| ≤ 2 * q ^ 2 * ‖a - b‖ := by
          rw [abs_div, abs_mul, abs_of_pos (mul_pos hga_pos hgb_pos)]
          have hg_sub : |‖g b‖ - ‖g a‖| ≤ (L_g : ℝ) * ‖a - b‖ :=
            (abs_norm_sub_norm_le (g b) (g a)).trans ((norm_sub_rev (g b) (g a)).symm ▸ hg_lip)
          have hnum : |V b| * |‖g b‖ - ‖g a‖| ≤ ((L_g : ℝ) * ‖b‖ ^ 2) * ((L_g : ℝ) * ‖a - b‖) :=
            mul_le_mul hVb hg_sub (abs_nonneg _) (by positivity)
          have hden : (c₁ * ‖a‖) * (c₁ * ‖b‖) ≤ ‖g a‖ * ‖g b‖ :=
            mul_le_mul (hgrad_low a ha) (hgrad_low b hb) (by positivity) hga_pos.le
          calc |V b| * |‖g b‖ - ‖g a‖| / (‖g a‖ * ‖g b‖)
              ≤ (((L_g : ℝ) * ‖b‖ ^ 2) * ((L_g : ℝ) * ‖a - b‖)) / ((c₁ * ‖a‖) * (c₁ * ‖b‖)) :=
                div_le_div₀ (by positivity) hnum (by positivity) hden
            _ = (q ^ 2 * ‖a - b‖) * (‖b‖ / ‖a‖) := by
                dsimp only [q]; field_simp [hc₁.ne', ha_pos.ne', hb_pos.ne']
            _ ≤ (q ^ 2 * ‖a - b‖) * 2 := mul_le_mul_of_nonneg_left hba (by positivity)
            _ = 2 * q ^ 2 * ‖a - b‖ := by ring
        rw [hid]
        exact (abs_add_le _ _).trans (by linarith)
      have hr_diff : |r a - r b| ≤ (M + 2 * q + 4 * q * M + 2 * q ^ 2) * ‖a - b‖ := by
        rw [hr_eq a hga_pos, hr_eq b hgb_pos]
        have hmax : |max 0 (α a) - max 0 (α b)| ≤ |α a - α b| := by
          rcases le_total 0 (α a) with ha0 | ha0 <;> rcases le_total 0 (α b) with hb0 | hb0
          · rw [max_eq_right ha0, max_eq_right hb0]
          · rw [max_eq_right ha0, max_eq_left hb0, sub_zero, abs_of_nonneg ha0,
              abs_of_nonneg (sub_nonneg.mpr (hb0.trans ha0))]; linarith
          · rw [max_eq_left ha0, max_eq_right hb0, zero_sub, abs_neg, abs_of_nonneg hb0,
              abs_of_nonpos (sub_nonpos.mpr (ha0.trans hb0))]; linarith
          · rw [max_eq_left ha0, max_eq_left hb0, sub_self, abs_zero]; exact abs_nonneg _
        have hα_diff : |α a - α b| ≤ (M + 2 * q + 4 * q * M + 2 * q ^ 2) * ‖a - b‖ := by
          rw [hα_split a hga_pos, hα_split b hgb_pos,
            show ⟪gHat a, f₀ a + u a⟫ + V a / ‖g a‖ - (⟪gHat b, f₀ b + u b⟫ + V b / ‖g b‖) =
              (⟪gHat a, f₀ a + u a⟫ - ⟪gHat b, f₀ b + u b⟫) + (V a / ‖g a‖ - V b / ‖g b‖) by ring]
          exact (abs_add_le _ _).trans (by linarith)
        exact hmax.trans hα_diff
      have hterm1 : ‖(r a - r b) • gHat a‖ ≤ (M + 2 * q + 4 * q * M + 2 * q ^ 2) * ‖a - b‖ := by
        rw [norm_smul, hgHat_norm, mul_one, Real.norm_eq_abs]; exact hr_diff
      have hsplit : P a - P b = (r a - r b) • gHat a + r b • (gHat a - gHat b) := by
        rw [hP_eq a, hP_eq b, sub_smul, smul_sub]; abel
      have hterm2' : ‖r b • (gHat a - gHat b)‖ ≤ (4 * q * M + 4 * q ^ 2) * ‖a - b‖ := by
        rw [norm_smul, Real.norm_of_nonneg hrb_le.1]; exact hterm2
      calc ‖P a - P b‖ ≤ ‖(r a - r b) • gHat a‖ + ‖r b • (gHat a - gHat b)‖ :=
            hsplit ▸ norm_add_le _ _
        _ ≤ (M + 2 * q + 8 * q * M + 6 * q ^ 2) * ‖a - b‖ := by linarith
        _ ≤ (3 * (M + q) + 8 * q * M + 6 * q ^ 2) * ‖a - b‖ := by
            have h0 : 0 ≤ (2 * M + q) * ‖a - b‖ := by positivity
            linarith
  have hP_symm : ‖P x - P y‖ ≤ (3 * (M + q) + 8 * q * M + 6 * q ^ 2) * ‖x - y‖ := by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · exact hsymm x hx y hy hxy
    · rw [norm_sub_rev (P x) (P y), norm_sub_rev x y]; exact hsymm y hy x hx hyx
  have hu_lip : ‖u x - u y‖ ≤ (L_u : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hu.dist_le_mul x hx y hy
  have hdiff : stabProj f₀ V u x - stabProj f₀ V u y = (u x - u y) - (P x - P y) := by
    simp only [stabProj_apply, P, g]; abel
  calc ‖stabProj f₀ V u x - stabProj f₀ V u y‖
      ≤ ‖u x - u y‖ + ‖P x - P y‖ := hdiff ▸ norm_sub_le _ _
    _ ≤ (L_u : ℝ) * ‖x - y‖ + (3 * (M + q) + 8 * q * M + 6 * q ^ 2) * ‖x - y‖ :=
        add_le_add hu_lip hP_symm
    _ = stabProjLipBound L_f₀ L_u L_g c₁ * ‖x - y‖ := by
        rw [stabProjLipBound_apply]; dsimp only [M, q]; ring

end LipschitzProjection

/-! ## 4. Event-Triggered Exponential Decay and Positive Dwell Time -/

section StabilityAndDwell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Exponential Lyapunov and norm decay under `stabProj` and `eventFunc1`**: any piecewise ZOH
trajectory staying in open `D` with `eventFunc1 ≤ 0` and power lower bound `c₂ * ‖z‖ ^ p ≤ V z`
(`0 < c₂`, `0 < p`) decays at Lyapunov rate `1 - σ`, norm rate `(1 - σ) / p`, and converges to `0`
when `σ < 1`. -/
theorem stabProj_exp_decay_of_eventFunc1 {D : Set E} (hD : IsOpen D) {f₀ u : E → E}
    {V : E → ℝ} {c₂ p σ t₀ : ℝ} (hc₂ : 0 < c₂) (hp : 0 < p) (hV : DifferentiableOn ℝ V D)
    (hVlow : ∀ z ∈ D, c₂ * ‖z‖ ^ p ≤ V z)
    (hzero : ∀ x ∈ D, gradient V x = 0 → ⟪gradient V x, f₀ x + u x⟫ + V x ≤ 0)
    {ts : ℕ → ℝ} (ht_mono : Monotone ts) (ht_top : Tendsto ts atTop atTop) (ht₀ : ts 0 = t₀)
    {x : ℝ → E} (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      HasDerivWithinAt x (affineControlField f₀ (x t) (stabProj f₀ V u (x (ts k)))) (Ici t) t)
    (hevent : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ (x t) (x (ts k) - x t) ≤ 0) :
    (∀ t ≥ t₀, V (x t) ≤ V (x t₀) * Real.exp (-(1 - σ) * (t - t₀)) ∧
      ‖x t‖ ≤ (V (x t₀) / c₂) ^ ((1 : ℝ) / p) * Real.exp (-((1 - σ) / p) * (t - t₀))) ∧
      (σ < 1 → Tendsto x atTop (𝓝 0)) := by
  have hmem := stabProj_mem_stabilizingControllers_of_ne hzero
  have hVstab : ∀ z ∈ D, ⟪gradient V z, affineControlField f₀ z (stabProj f₀ V u z)⟫ ≤ -V z :=
    fun z hz ↦ by linarith [stabilizingControllers_inter_field hmem hz]
  exact ⟨exp_decay_etc_of_eventFunc1 hD hc₂ hp hV hVlow hVstab ht_mono ht_top ht₀ hx_cont hxD hx
      hevent,
    fun hσ ↦ tendsto_zero_etc_of_eventFunc1 hD hc₂ hp hσ hV hVlow hVstab ht_mono ht_top ht₀ hx_cont
      hxD hx hevent⟩

/-- Strict positivity of the dwell-time lower bound `paperTau lf lu P` associated with
`stabProj`. -/
theorem stabProj_paperTau_pos (L_f₀ L_u L_g : ℝ≥0) {c₁ c₂ σ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hσ : 0 < σ) :
    let lf := max (L_f₀ : ℝ) 1
    let lu := stabProjLipBound L_f₀ L_u L_g c₁
    let P := ((L_g : ℝ) * lu + 1) / (σ * c₂)
    0 < paperTau lf lu P := by
  dsimp only
  have hlf : 0 < max (L_f₀ : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlu : 0 ≤ stabProjLipBound L_f₀ L_u L_g c₁ :=
    stabProjLipBound_nonneg L_f₀.coe_nonneg L_u.coe_nonneg L_g.coe_nonneg hc₁.le
  have hP : 0 < ((L_g : ℝ) * stabProjLipBound L_f₀ L_u L_g c₁ + 1) / (σ * c₂) := by positivity
  exact paperTau_pos hlf hlu hP

private lemma apply_firstTriggerTime_eq_zero {E' : Type*} [Sub E'] {h : E' → E' → ℝ} {x : ℝ → E'}
    {t₀ : ℝ} (hS : {t : ℝ | t₀ < t ∧ h (x t) (x t₀ - x t) = 0}.Nonempty)
    (hcont : ContinuousWithinAt (fun t ↦ h (x t) (x t₀ - x t)) (Ici t₀)
      (firstTriggerTime h x t₀)) :
    h (x (firstTriggerTime h x t₀)) (x t₀ - x (firstTriggerTime h x t₀)) = 0 := by
  let S : Set ℝ := {t : ℝ | t₀ < t ∧ h (x t) (x t₀ - x t) = 0}
  let t₁ := firstTriggerTime h x t₀
  have ht₁_eq : t₁ = sInf S := firstTriggerTime_def h x t₀
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hcont (isOpen_compl_singleton.mem_nhds hne))
  obtain ⟨t, htS, hlt⟩ := exists_lt_of_csInf_lt hS (ht₁_eq ▸ lt_add_of_pos_right t₁ hδ)
  have ht₁_le : t₁ ≤ t := ht₁_eq ▸ csInf_le ⟨t₀, fun _ hs ↦ hs.1.le⟩ htS
  have hmem : t ∈ Metric.ball t₁ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₁_le)]; linarith
  exact hball ⟨hmem, htS.1.le⟩ htS.2

private lemma continuousOn_eventFunc1_stabProj {D : Set E} {f₀ u : E → E} {V : E → ℝ}
    {L_f₀ L_u L_g : ℝ≥0} {c₁ t₀ : ℝ} (σ : ℝ) {x : ℝ → E} (hD : Convex ℝ D) (h0D : (0 : E) ∈ D)
    (hf₀_0 : f₀ 0 = 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0) (hg0 : gradient V 0 = 0)
    (hV : ∀ z ∈ D, DifferentiableAt ℝ V z) (hf₀ : LipschitzOnWith L_f₀ f₀ D)
    (hu : LipschitzOnWith L_u u D) (hg : LipschitzOnWith L_g (gradient V) D) (hc₁ : 0 < c₁)
    (hgrad_low : ∀ z ∈ D, c₁ * ‖z‖ ≤ ‖gradient V z‖) (hx_cont : ContinuousOn x (Ici t₀))
    (hxD : ∀ t ≥ t₀, x t ∈ D) :
    ContinuousOn
      (fun t ↦ eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ (x t) (x t₀ - x t))
      (Ici t₀) := by
  have hproj_cont : ContinuousOn (stabProj f₀ V u) D :=
    (lipschitzOnWith_stabProj hD h0D hf₀_0 hu0 hV0 hg0 hV hf₀ hu hg hc₁ hgrad_low).continuousOn
  have hV_cont : ContinuousOn V D := fun z hz ↦ (hV z hz).continuousAt.continuousWithinAt
  have hfx_cont : ContinuousOn (fun t ↦ affineControlField f₀ (x t) (stabProj f₀ V u (x t)))
      (Ici t₀) := by
    change ContinuousOn (fun t ↦ f₀ (x t) + stabProj f₀ V u (x t)) (Ici t₀)
    exact (hf₀.continuousOn.comp hx_cont hxD).add (hproj_cont.comp hx_cont hxD)
  have hf0_cont : ContinuousOn (fun t ↦ affineControlField f₀ (x t) (stabProj f₀ V u (x t₀)))
      (Ici t₀) := by
    change ContinuousOn (fun t ↦ f₀ (x t) + stabProj f₀ V u (x t₀)) (Ici t₀)
    exact (hf₀.continuousOn.comp hx_cont hxD).add continuousOn_const
  have hinner : ContinuousOn
      (fun t ↦ ⟪gradient V (x t), affineControlField f₀ (x t) (stabProj f₀ V u (x t₀)) -
        affineControlField f₀ (x t) (stabProj f₀ V u (x t))⟫) (Ici t₀) :=
    continuous_inner.comp_continuousOn
      ((hg.continuousOn.comp hx_cont hxD).prodMk (hf0_cont.sub hfx_cont))
  rw [show (fun t ↦ eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ (x t)
        (x t₀ - x t)) = fun t ↦ ⟪gradient V (x t),
          affineControlField f₀ (x t) (stabProj f₀ V u (x t₀)) -
            affineControlField f₀ (x t) (stabProj f₀ V u (x t))⟫ - σ * V (x t) from
    funext fun t ↦ by rw [eventFunc1_apply, add_sub_cancel]]
  exact hinner.sub (continuousOn_const.mul (hV_cont.comp hx_cont hxD))

private lemma eventFunc1_neg_of_riccati_point {D : Set E} {f₀ u : E → E} {V : E → ℝ}
    {L_g : ℝ≥0} {lu c₂ σ : ℝ} (h0D : (0 : E) ∈ D) (hg0 : gradient V 0 = 0)
    (hg : LipschitzOnWith L_g (gradient V) D) (hlu : 0 ≤ lu)
    (hproj_lip : ∀ x' ∈ D, ∀ x ∈ D, ‖stabProj f₀ V u x' - stabProj f₀ V u x‖ ≤ lu * ‖x' - x‖)
    (hc₂ : 0 < c₂) (hVlow : ∀ z ∈ D, c₂ * ‖z‖ ^ 2 ≤ V z) (hσ : 0 < σ)
    {xt xt₀ : E} (hxtD : xt ∈ D) (hxt₀D : xt₀ ∈ D) (hpos : 0 < ‖xt‖)
    (herr : ‖xt₀ - xt‖ < (1 / (((L_g : ℝ) * lu + 1) / (σ * c₂))) * ‖xt‖) :
    eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ xt (xt₀ - xt) < 0 := by
  let P : ℝ := ((L_g : ℝ) * lu + 1) / (σ * c₂)
  have hP_pos : 0 < P := by positivity
  have hgrad_bd : ‖gradient V xt‖ ≤ (L_g : ℝ) * ‖xt‖ := by
    simpa only [hg0, dist_zero_right] using hg.dist_le_mul xt hxtD 0 h0D
  have hdiff : affineControlField f₀ xt (stabProj f₀ V u (xt + (xt₀ - xt))) -
      affineControlField f₀ xt (stabProj f₀ V u xt) =
      stabProj f₀ V u xt₀ - stabProj f₀ V u xt := by
    rw [add_sub_cancel, affineControlField_apply, affineControlField_apply, add_sub_add_left_eq_sub]
  have hinner : ⟪gradient V xt, stabProj f₀ V u xt₀ - stabProj f₀ V u xt⟫ ≤
      (L_g : ℝ) * lu * ‖xt‖ * ‖xt₀ - xt‖ := by
    calc ⟪gradient V xt, stabProj f₀ V u xt₀ - stabProj f₀ V u xt⟫
        ≤ ‖gradient V xt‖ * ‖stabProj f₀ V u xt₀ - stabProj f₀ V u xt‖ := real_inner_le_norm _ _
      _ ≤ ((L_g : ℝ) * ‖xt‖) * (lu * ‖xt₀ - xt‖) :=
          mul_le_mul hgrad_bd (hproj_lip xt₀ hxt₀D xt hxtD) (norm_nonneg _)
            (mul_nonneg L_g.coe_nonneg hpos.le)
      _ = (L_g : ℝ) * lu * ‖xt‖ * ‖xt₀ - xt‖ := by ring
  have hlt_sq : (L_g : ℝ) * lu * ‖xt‖ * ‖xt₀ - xt‖ < σ * (c₂ * ‖xt‖ ^ 2) := by
    have h1 : (L_g : ℝ) * lu * ‖xt‖ * ‖xt₀ - xt‖ ≤ (L_g : ℝ) * lu * ‖xt‖ * ((1 / P) * ‖xt‖) :=
      mul_le_mul_of_nonneg_left herr.le (mul_nonneg (mul_nonneg L_g.coe_nonneg hlu) hpos.le)
    have h2 : (L_g : ℝ) * lu * ‖xt‖ * ((1 / P) * ‖xt‖) = (((L_g : ℝ) * lu) / P) * ‖xt‖ ^ 2 := by
      ring
    have h3 : (((L_g : ℝ) * lu) / P) * ‖xt‖ ^ 2 < (((L_g : ℝ) * lu + 1) / P) * ‖xt‖ ^ 2 :=
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hP_pos) (sq_pos_of_pos hpos)
    have h4 : (((L_g : ℝ) * lu + 1) / P) * ‖xt‖ ^ 2 = σ * (c₂ * ‖xt‖ ^ 2) := by
      dsimp only [P]; field_simp [hσ.ne', hc₂.ne']
    linarith
  have hV_bd : σ * (c₂ * ‖xt‖ ^ 2) ≤ σ * V xt := mul_le_mul_of_nonneg_left (hVlow xt hxtD) hσ.le
  rw [eventFunc1_apply, hdiff]
  linarith

/-- Strict negativity of `eventFunc1` for `stabProj` before `t₀ + paperTau lf lu P`. -/
theorem stabProj_eventFunc1_neg_of_lt_paperTau {D : Set E} {f₀ u : E → E} {V : E → ℝ}
    {L_f₀ L_u L_g : ℝ≥0} {c₁ c₂ σ t₀ : ℝ} {x : ℝ → E}
    (hD : Convex ℝ D) (h0D : (0 : E) ∈ D) (hf₀_0 : f₀ 0 = 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0)
    (hg0 : gradient V 0 = 0) (hV : ∀ z ∈ D, DifferentiableAt ℝ V z)
    (hf₀ : LipschitzOnWith L_f₀ f₀ D) (hu : LipschitzOnWith L_u u D)
    (hg : LipschitzOnWith L_g (gradient V) D) (hc₁ : 0 < c₁)
    (hgrad_low : ∀ z ∈ D, c₁ * ‖z‖ ≤ ‖gradient V z‖) (hc₂ : 0 < c₂)
    (hVlow : ∀ z ∈ D, c₂ * ‖z‖ ^ 2 ≤ V z) (hσ : 0 < σ)
    (hx_cont : ContinuousOn x (Ico t₀ (t₀ + paperTau (max (L_f₀ : ℝ) 1)
      (stabProjLipBound L_f₀ L_u L_g c₁)
      (((L_g : ℝ) * stabProjLipBound L_f₀ L_u L_g c₁ + 1) / (σ * c₂)))))
    (hxD : ∀ t ∈ Ico t₀ (t₀ + paperTau (max (L_f₀ : ℝ) 1)
      (stabProjLipBound L_f₀ L_u L_g c₁)
      (((L_g : ℝ) * stabProjLipBound L_f₀ L_u L_g c₁ + 1) / (σ * c₂))), x t ∈ D)
    (hx₀ : x t₀ ≠ 0)
    (hx : ∀ t ∈ Ico t₀ (t₀ + paperTau (max (L_f₀ : ℝ) 1)
      (stabProjLipBound L_f₀ L_u L_g c₁)
      (((L_g : ℝ) * stabProjLipBound L_f₀ L_u L_g c₁ + 1) / (σ * c₂))),
      HasDerivWithinAt x (affineControlField f₀ (x t) (stabProj f₀ V u (x t₀))) (Ici t) t)
    {t : ℝ}
    (ht : t ∈ Ico t₀ (t₀ + paperTau (max (L_f₀ : ℝ) 1)
      (stabProjLipBound L_f₀ L_u L_g c₁)
      (((L_g : ℝ) * stabProjLipBound L_f₀ L_u L_g c₁ + 1) / (σ * c₂)))) :
    eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ (x t) (x t₀ - x t) < 0 := by
  let lf := max (L_f₀ : ℝ) 1
  let lu := stabProjLipBound L_f₀ L_u L_g c₁
  let P := ((L_g : ℝ) * lu + 1) / (σ * c₂)
  have hlf : 0 < lf := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlu : 0 ≤ lu := stabProjLipBound_nonneg L_f₀.coe_nonneg L_u.coe_nonneg L_g.coe_nonneg hc₁.le
  have hP : 0 < P := by positivity
  have hproj_lip : ∀ x' ∈ D, ∀ x ∈ D, ‖stabProj f₀ V u x' - stabProj f₀ V u x‖ ≤ lu * ‖x' - x‖ :=
    fun x' hx' x hx ↦ by
      have hl := (lipschitzOnWith_stabProj hD h0D hf₀_0 hu0 hV0 hg0 hV hf₀ hu hg hc₁
        hgrad_low).dist_le_mul x' hx' x hx
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hlu] at hl
      exact hl
  have hsub : Icc t₀ t ⊆ Ico t₀ (t₀ + paperTau lf lu P) := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hcomp := interEvent_riccati_comparison (D := D) (f := affineControlField f₀)
    (u := stabProj f₀ V u) (lf := lf) (lu := lu) (P := P) (t₀ := t₀) (Δ := t - t₀)
    h0D (by simp [hf₀_0]) (stabProj_zero hf₀_0 hu0 hV0) hlf hlu hP
    (affineControlField_lipschitz fun x' hx' x hx ↦ by
      simpa only [dist_eq_norm] using hf₀.dist_le_mul x' hx' x hx)
    hproj_lip (sub_nonneg.mpr ht.1) (by linarith [ht.2])
    (by simpa only [add_sub_cancel] using hx_cont.mono hsub)
    (fun s hs ↦ hxD s (hsub (by simpa only [add_sub_cancel] using hs))) hx₀
    (fun s hs ↦ hx s (hsub (Ico_subset_Icc_self (by simpa only [add_sub_cancel] using hs))))
    (t := t) (by simpa only [add_sub_cancel] using ⟨ht.1, le_rfl⟩)
  exact eventFunc1_neg_of_riccati_point h0D hg0 hg hlu hproj_lip hc₂ hVlow hσ (hxD t ht)
    (hxD t₀ ⟨le_rfl, lt_add_of_pos_right t₀ (stabProj_paperTau_pos L_f₀ L_u L_g hc₁ hc₂ hσ)⟩)
    hcomp.1 hcomp.2

/-- Lower bound `paperTau lf lu P` on the first triggering time of `eventFunc1` under `stabProj`. -/
theorem stabProj_paperTau_le_firstTriggerTime {D : Set E} {f₀ u : E → E} {V : E → ℝ}
    {L_f₀ L_u L_g : ℝ≥0} {c₁ c₂ σ t₀ : ℝ} {x : ℝ → E}
    (hD : Convex ℝ D) (h0D : (0 : E) ∈ D) (hf₀_0 : f₀ 0 = 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0)
    (hg0 : gradient V 0 = 0) (hV : ∀ z ∈ D, DifferentiableAt ℝ V z)
    (hf₀ : LipschitzOnWith L_f₀ f₀ D) (hu : LipschitzOnWith L_u u D)
    (hg : LipschitzOnWith L_g (gradient V) D) (hc₁ : 0 < c₁)
    (hgrad_low : ∀ z ∈ D, c₁ * ‖z‖ ≤ ‖gradient V z‖) (hc₂ : 0 < c₂)
    (hVlow : ∀ z ∈ D, c₂ * ‖z‖ ^ 2 ≤ V z) (hσ : 0 < σ)
    (hS : {t : ℝ | t₀ < t ∧
      eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ (x t) (x t₀ - x t) = 0}.Nonempty)
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D) (hx₀ : x t₀ ≠ 0)
    (hx : ∀ t ∈ Ico t₀ (firstTriggerTime
        (eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ) x t₀),
      HasDerivWithinAt x (affineControlField f₀ (x t) (stabProj f₀ V u (x t₀))) (Ici t) t) :
    t₀ + paperTau (max (L_f₀ : ℝ) 1) (stabProjLipBound L_f₀ L_u L_g c₁)
        (((L_g : ℝ) * stabProjLipBound L_f₀ L_u L_g c₁ + 1) / (σ * c₂)) ≤
      firstTriggerTime (eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ) x t₀ := by
  let lf := max (L_f₀ : ℝ) 1
  let lu := stabProjLipBound L_f₀ L_u L_g c₁
  let P := ((L_g : ℝ) * lu + 1) / (σ * c₂)
  let t₁ := firstTriggerTime (eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ) x t₀
  have ht₀_le : t₀ ≤ t₁ := by
    change t₀ ≤ firstTriggerTime _ x t₀
    rw [firstTriggerTime_def]; exact le_csInf hS fun _ ht ↦ ht.1.le
  have hcont := continuousOn_eventFunc1_stabProj σ hD h0D hf₀_0 hu0 hV0 hg0 hV hf₀ hu hg hc₁
    hgrad_low hx_cont hxD
  have hzero := apply_firstTriggerTime_eq_zero hS (hcont t₁ ht₀_le)
  by_contra hlt
  have hlf : 0 < lf := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlu : 0 ≤ lu := stabProjLipBound_nonneg L_f₀.coe_nonneg L_u.coe_nonneg L_g.coe_nonneg hc₁.le
  have hP : 0 < P := by positivity
  have hproj_lip : ∀ x' ∈ D, ∀ x ∈ D, ‖stabProj f₀ V u x' - stabProj f₀ V u x‖ ≤ lu * ‖x' - x‖ :=
    fun x' hx' x hx ↦ by
      have hl := (lipschitzOnWith_stabProj hD h0D hf₀_0 hu0 hV0 hg0 hV hf₀ hu hg hc₁
        hgrad_low).dist_le_mul x' hx' x hx
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hlu] at hl
      exact hl
  have hcomp := interEvent_riccati_comparison (D := D) (f := affineControlField f₀)
    (u := stabProj f₀ V u) (lf := lf) (lu := lu) (P := P) (t₀ := t₀) (Δ := t₁ - t₀)
    h0D (by simp [hf₀_0]) (stabProj_zero hf₀_0 hu0 hV0) hlf hlu hP
    (affineControlField_lipschitz fun x' hx' x hx ↦ by
      simpa only [dist_eq_norm] using hf₀.dist_le_mul x' hx' x hx)
    hproj_lip (sub_nonneg.mpr ht₀_le) (by linarith [not_le.mp hlt])
    (by simpa only [add_sub_cancel] using hx_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hxD s hs.1) hx₀
    (fun s hs ↦ hx s (by simpa only [add_sub_cancel] using hs))
    (t := t₁) (by simpa only [add_sub_cancel] using ⟨ht₀_le, le_rfl⟩)
  have hneg := eventFunc1_neg_of_riccati_point h0D hg0 hg hlu hproj_lip hc₂ hVlow hσ
    (hxD t₁ ht₀_le) (hxD t₀ le_rfl) hcomp.1 hcomp.2
  linarith

private lemma forall_ne_zero_of_isTriggeredSchedule_eventFunc1 {D : Set E} {f₀ u : E → E}
    {V : E → ℝ} {L_f₀ : ℝ≥0} {σ t₀ : ℝ} {x : ℝ → E} {ts : ℕ → ℝ}
    (h0D : (0 : E) ∈ D) (hf₀_0 : f₀ 0 = 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0)
    (hf₀ : LipschitzOnWith L_f₀ f₀ D)
    (hts : IsTriggeredSchedule (eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ) x ts t₀)
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      HasDerivWithinAt x (affineControlField f₀ (x t) (stabProj f₀ V u (x (ts k)))) (Ici t) t) :
    ∀ k : ℕ, x (ts k) ≠ 0 := fun k hxk ↦ by
  have hk_lt : ts k < ts (k + 1) := hts.2.1 (Nat.lt_succ_self k)
  have hk0 : t₀ ≤ ts k := hts.1 ▸ hts.2.1.monotone (Nat.zero_le k)
  let b := (ts k + ts (k + 1)) / 2
  have hkb : ts k < b := by dsimp only [b]; linarith
  have hb_lt : b < ts (k + 1) := by dsimp only [b]; linarith
  have hsub : Icc (ts k) b ⊆ Ici t₀ := fun _ hs ↦ hk0.trans hs.1
  have hnorm_cont : ContinuousOn (fun s ↦ ‖x s‖ ^ 2) (Icc (ts k) b) :=
    (hx_cont.mono hsub).norm.pow 2
  have hnorm_d : ∀ s ∈ Ico (ts k) b,
      HasDerivWithinAt (fun r ↦ ‖x r‖ ^ 2) (2 * ⟪x s, f₀ (x s)⟫) (Ici s) s := fun s hs ↦ by
    have hxs := hx k s ⟨hs.1, hs.2.trans hb_lt⟩
    rw [hxk, stabProj_zero hf₀_0 hu0 hV0, affineControlField_apply, add_zero] at hxs
    exact ODE.hasDerivWithinAt_norm_sq hxs
  have hnorm_le : ∀ s ∈ Ico (ts k) b,
      2 * ⟪x s, f₀ (x s)⟫ ≤ -(-(2 * (L_f₀ : ℝ))) * ‖x s‖ ^ 2 := fun s hs ↦ by
    have hsD : x s ∈ D := hxD s (hk0.trans hs.1)
    have hf₀_bd : ‖f₀ (x s)‖ ≤ (L_f₀ : ℝ) * ‖x s‖ := by
      simpa only [hf₀_0, dist_zero_right] using hf₀.dist_le_mul (x s) hsD 0 h0D
    have h1 : ⟪x s, f₀ (x s)⟫ ≤ ‖x s‖ * ‖f₀ (x s)‖ := real_inner_le_norm _ _
    have h2 : ‖x s‖ * ‖f₀ (x s)‖ ≤ (L_f₀ : ℝ) * ‖x s‖ ^ 2 := by
      calc ‖x s‖ * ‖f₀ (x s)‖ ≤ ‖x s‖ * ((L_f₀ : ℝ) * ‖x s‖) :=
            mul_le_mul_of_nonneg_left hf₀_bd (norm_nonneg _)
        _ = (L_f₀ : ℝ) * ‖x s‖ ^ 2 := by ring
    linarith
  have hxb_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hnorm_cont hnorm_d hnorm_le
    ⟨hkb.le, le_rfl⟩
  rw [hxk, norm_zero, zero_pow two_ne_zero, zero_mul] at hxb_le
  have hxb : x b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hxb_le (sq_nonneg _)))
  have hev : eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ (x b)
      (x (ts k) - x b) = 0 := by
    rw [hxb, hxk, sub_zero, eventFunc1_zero_error, hV0, mul_zero, neg_zero]
  obtain ⟨_, heq⟩ := hts.2.2.2 k
  have hbdd : BddBelow {t : ℝ | ts k < t ∧
      eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ (x t) (x (ts k) - x t) = 0} :=
    ⟨ts k, fun _ hm ↦ hm.1.le⟩
  have hle : ts (k + 1) ≤ b := by
    rw [heq, firstTriggerTime_def]
    exact csInf_le hbdd ⟨hkb, hev⟩
  linarith

/-- Uniform positive minimum inter-event time `paperTau lf lu P` for any triggered schedule of
`eventFunc1` under `stabProj`. -/
theorem stabProj_hasMinInterEventTime_eventFunc1 {D : Set E} {f₀ u : E → E} {V : E → ℝ}
    {L_f₀ L_u L_g : ℝ≥0} {c₁ c₂ σ t₀ : ℝ} {x : ℝ → E} {ts : ℕ → ℝ}
    (hD : Convex ℝ D) (h0D : (0 : E) ∈ D) (hf₀_0 : f₀ 0 = 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0)
    (hg0 : gradient V 0 = 0) (hV : ∀ z ∈ D, DifferentiableAt ℝ V z)
    (hf₀ : LipschitzOnWith L_f₀ f₀ D) (hu : LipschitzOnWith L_u u D)
    (hg : LipschitzOnWith L_g (gradient V) D) (hc₁ : 0 < c₁)
    (hgrad_low : ∀ z ∈ D, c₁ * ‖z‖ ≤ ‖gradient V z‖) (hc₂ : 0 < c₂)
    (hVlow : ∀ z ∈ D, c₂ * ‖z‖ ^ 2 ≤ V z) (hσ : 0 < σ)
    (hts : IsTriggeredSchedule (eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ) x ts t₀)
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      HasDerivWithinAt x (affineControlField f₀ (x t) (stabProj f₀ V u (x (ts k)))) (Ici t) t) :
    0 < paperTau (max (L_f₀ : ℝ) 1) (stabProjLipBound L_f₀ L_u L_g c₁)
        (((L_g : ℝ) * stabProjLipBound L_f₀ L_u L_g c₁ + 1) / (σ * c₂)) ∧
      HasMinInterEventTime ts (paperTau (max (L_f₀ : ℝ) 1) (stabProjLipBound L_f₀ L_u L_g c₁)
        (((L_g : ℝ) * stabProjLipBound L_f₀ L_u L_g c₁ + 1) / (σ * c₂))) := by
  have hne_k := forall_ne_zero_of_isTriggeredSchedule_eventFunc1 h0D hf₀_0 hu0 hV0 hf₀ hts hx_cont
    hxD hx
  refine ⟨stabProj_paperTau_pos L_f₀ L_u L_g hc₁ hc₂ hσ, fun k ↦ ?_⟩
  obtain ⟨hS, heq⟩ := hts.2.2.2 k
  have hk0 : t₀ ≤ ts k := hts.1 ▸ hts.2.1.monotone (Nat.zero_le k)
  have hstep := stabProj_paperTau_le_firstTriggerTime hD h0D hf₀_0 hu0 hV0 hg0 hV hf₀ hu hg hc₁
    hgrad_low hc₂ hVlow hσ hS (hx_cont.mono (Ici_subset_Ici.mpr hk0))
    (fun t ht ↦ hxD t (hk0.trans ht)) (hne_k k) fun t ht ↦ hx k t (heq ▸ ht)
  linarith

/-- **End-to-end stability and dwell-time theorem for `etcSwitchTrajectory` under `stabProj`**:
combines `(1 - σ)` exponential Lyapunov decay, `(1 - σ) / 2` norm decay, asymptotic convergence
to `0`, and positive minimum inter-event time `paperTau lf lu P`. -/
theorem stabProj_etcSwitchTrajectory_stability_and_dwell {D : Set E} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (h0D : (0 : E) ∈ D) {f₀ u : E → E} {V : E → ℝ}
    {L_f₀ L_u L_g : ℝ≥0} {c₁ c₂ σ : ℝ}
    (hf₀_0 : f₀ 0 = 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0) (hg0 : gradient V 0 = 0)
    (hV : ∀ z ∈ D, DifferentiableAt ℝ V z) (hf₀ : LipschitzOnWith L_f₀ f₀ D)
    (hu : LipschitzOnWith L_u u D) (hg : LipschitzOnWith L_g (gradient V) D)
    (hc₁ : 0 < c₁) (hgrad_low : ∀ z ∈ D, c₁ * ‖z‖ ≤ ‖gradient V z‖)
    (hc₂ : 0 < c₂) (hVlow : ∀ z ∈ D, c₂ * ‖z‖ ^ 2 ≤ V z) (hσ_pos : 0 < σ) (hσ_lt : σ < 1)
    {ts : ℕ → ℝ} {K : ℝ≥0}
    (hvf : ∀ xHold : E,
      LipschitzWith K (etcStepField (affineControlField f₀) (stabProj f₀ V u) xHold))
    {x₀ : E}
    (hts : IsTriggeredSchedule (eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ)
      (etcSwitchTrajectory (affineControlField f₀) (stabProj f₀ V u) ts hvf x₀) ts 0)
    (hxD : ∀ t ≥ (0 : ℝ),
      etcSwitchTrajectory (affineControlField f₀) (stabProj f₀ V u) ts hvf x₀ t ∈ D) :
    let x := etcSwitchTrajectory (affineControlField f₀) (stabProj f₀ V u) ts hvf x₀
    let lf := max (L_f₀ : ℝ) 1
    let lu := stabProjLipBound L_f₀ L_u L_g c₁
    let P := ((L_g : ℝ) * lu + 1) / (σ * c₂)
    (∀ t ≥ (0 : ℝ), V (x t) ≤ V x₀ * Real.exp (-(1 - σ) * t) ∧
      ‖x t‖ ≤ (V x₀ / c₂) ^ ((1 : ℝ) / 2) * Real.exp (-((1 - σ) / 2) * t)) ∧
      Tendsto x atTop (𝓝 0) ∧ 0 < paperTau lf lu P ∧
      HasMinInterEventTime ts (paperTau lf lu P) := by
  let x := etcSwitchTrajectory (affineControlField f₀) (stabProj f₀ V u) ts hvf x₀
  have hx_cont : ContinuousOn x (Ici 0) :=
    (etcSwitchTrajectory_continuous hts.1 hts.2.1 hts.2.2.1 _ _ hvf x₀).continuousOn
  have hx_deriv : ∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      HasDerivWithinAt x (affineControlField f₀ (x t) (stabProj f₀ V u (x (ts k)))) (Ici t) t :=
    fun _ _ ht ↦ etcSwitchTrajectory_hasDerivWithinAt hts.2.1 _ _ hvf x₀ ht
  have hne_k := forall_ne_zero_of_isTriggeredSchedule_eventFunc1 h0D hf₀_0 hu0 hV0 hf₀ hts
    hx_cont hxD hx_deriv
  have hevent : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ (x t) (x (ts k) - x t) ≤ 0 := by
    intro k t ht
    obtain ⟨_, heq⟩ := hts.2.2.2 k
    have hk0 : 0 ≤ ts k := hts.1 ▸ hts.2.1.monotone (Nat.zero_le k)
    have hV_pos : 0 < V (x (ts k)) := lt_of_lt_of_le
      (mul_pos hc₂ (sq_pos_of_pos (norm_pos_iff.mpr (hne_k k)))) (hVlow (x (ts k)) (hxD (ts k) hk0))
    have hinit : eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ (x (ts k))
        (x (ts k) - x (ts k)) < 0 := by
      rw [sub_self, eventFunc1_zero_error]; exact neg_lt_zero.mpr (mul_pos hσ_pos hV_pos)
    have hcont_Ici := continuousOn_eventFunc1_stabProj σ hD_conv h0D hf₀_0 hu0 hV0 hg0 hV hf₀ hu hg
      hc₁ hgrad_low (hx_cont.mono (Ici_subset_Ici.mpr hk0)) (fun s hs ↦ hxD s (hk0.trans hs))
    have hcont_k : ContinuousOn
        (fun s ↦ eventFunc1 V (affineControlField f₀) (stabProj f₀ V u) σ (x s) (x (ts k) - x s))
        (Ico (ts k) (ts (k + 1))) := hcont_Ici.mono Ico_subset_Ici_self
    exact (lt_zero_on_Ico_of_firstTriggerTime (heq ▸ hcont_k) hinit t (heq ▸ ht)).le
  have hdec := stabProj_exp_decay_of_eventFunc1 hD_open hc₂ (by norm_num : (0 : ℝ) < 2)
    (fun z hz ↦ (hV z hz).differentiableWithinAt)
    (fun z hz ↦ by simpa only [Real.rpow_two] using hVlow z hz)
    (fun z hz hgz ↦ by
      by_cases hz0 : z = 0
      · subst hz0; simp [hf₀_0, hu0, hV0]
      · have hle := hgrad_low z hz
        rw [hgz, norm_zero] at hle
        exact absurd (norm_pos_iff.mpr hz0) (not_lt.mpr (by nlinarith)))
    hts.2.1.monotone hts.2.2.1 hts.1 hx_cont hxD hx_deriv hevent
  have hdwell := stabProj_hasMinInterEventTime_eventFunc1 hD_conv h0D hf₀_0 hu0 hV0 hg0 hV hf₀ hu hg
    hc₁ hgrad_low hc₂ hVlow hσ_pos hts hx_cont hxD hx_deriv
  refine ⟨fun t ht ↦ ?_, hdec.2 hσ_lt, hdwell.1, hdwell.2⟩
  simpa only [x, etcSwitchTrajectory_zero hts.1 hts.2.1, sub_zero] using hdec.1 t ht

end StabilityAndDwell

end Papers.arxiv_2507_14653
