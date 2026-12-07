module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16537.Defs
public import Papers.arxiv_2103_16537.SchemeFrameworkCore
public import Papers.arxiv_2103_16537.SchemeFrameworkDu
public import Papers.arxiv_2103_16537.SchemeFrameworkQuad
public import Papers.arxiv_2103_16537.ProposedSchemesPart1

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Proposed $D(u^2)$ Schemes $V_1$ and $V_\infty$

Concrete monotone closed-form $D(u^2)$-based schemes $V_1$ and $V_\infty$, optimal-direction
attainment, and counterexamples to typographical errors in Section 5.2 of `arXiv:2103.16537`.
Part 1 (`linCellInterp`, $U_1$, $U_\infty$) is in `ProposedSchemesPart1`, and filtered and
central-difference schemes are in `FilteredAndCentralSchemes`.

## Main declarations

* `Papers.arxiv_2103_16537.v1StepVal`, `v1AlphaOpt`, `duSqSchemeRhs_quadLinCell_lp1`,
  `duSqSchemeOp_quadLinCell_lp1`, `v1StepValPaper_erratum`, `v1ResidualPaper_ne`,
  `v1AlphaPaper_not_optimal`: closed-form $D(u^2)$ scheme $V_1$, optimal direction attainment, and
  `(eq:v1)` erratum counterexamples.
* `Papers.arxiv_2103_16537.vInfStepVal`, `vInfAlphaOpt`, `duSqSchemeRhs_quadLinCell_lpTop`,
  `duSqSchemeOp_quadLinCell_lpTop`, `vInfStepValPaper_cond_erratum`,
  `vInfStepValPaper_boundary_erratum`, `vInfAlphaPaper_not_optimal`: closed-form $D(u^2)$ scheme
  $V_\infty$, optimal direction attainment, and `(eq:vinf)` erratum counterexamples.

## Source correspondence

* `chapters/dphjb.tex`: `\label{se:proposed}`, `\label{eq:vinf}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal Gradient NNReal

/-! ### Section 3: Explicit $D(u^2)$ Schemes $V_1$ and $V_\infty$ -/

/-- On any $\ell^r$ direction sphere ($1 \le r \le \infty$), `quadSqrtInterp linCellInterp` squares
back to `linCellInterp` evaluated on $u^2$. -/
theorem quadSqrtInterp_linCell_sq {r : ℝ≥0∞} (hr : 1 ≤ r) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) {α : EuclideanSpace ℝ (Fin 2)}
    (hα : α ∈ lpDirectionSphere r 1) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (quadSqrtInterp linCellInterp N x α u) ^ 2 = linCellInterp N x α (fun z ↦ (u z) ^ 2) := by
  obtain ⟨_, h0', _, h1', hsum⟩ := lpDirectionSphere_bounds hr hα
  have hnn : 0 ≤ linCellInterp N x α (fun z ↦ (u z) ^ 2) := by
    rw [linCellInterp_apply]
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg (by linarith) (sq_nonneg _))) (mul_nonneg (by linarith) (sq_nonneg _))
  rw [quadSqrtInterp_def, max_eq_left hnn, Real.sq_sqrt hnn]

private lemma quad_rhs_eq_iff_of_pos {B L t : ℝ} (hL : 0 ≤ L) (ht : 0 < t) :
    B + Real.sqrt (B ^ 2 + L) = t ↔ L + 2 * t * B = t ^ 2 := by
  constructor
  · intro heq
    have h2 := congrArg (· ^ 2) (show Real.sqrt (B ^ 2 + L) = t - B by linarith)
    rw [Real.sq_sqrt (by positivity)] at h2; linarith
  · intro heq
    have h2B : B ≤ t := by nlinarith [sq_pos_of_pos ht]
    have hsr : Real.sqrt (B ^ 2 + L) = t - B := by
      rw [show B ^ 2 + L = (t - B) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
    linarith

private lemma quad_rhs_lt_iff_of_pos {B L t : ℝ} (hL : 0 ≤ L) (ht : 0 < t) :
    B + Real.sqrt (B ^ 2 + L) < t ↔ L + 2 * t * B < t ^ 2 := by
  constructor
  · intro hlt
    have h2 : (Real.sqrt (B ^ 2 + L)) ^ 2 < (t - B) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (B ^ 2 + L)]
    rw [Real.sq_sqrt (by positivity)] at h2; linarith
  · intro hlt
    have h2B : B < t := by nlinarith [sq_pos_of_pos ht]
    have hsr : Real.sqrt (B ^ 2 + L) < t - B :=
      (Real.sqrt_lt' (by linarith)).mpr (by linarith)
    linarith

private lemma duSqSchemeOp_mul_gridStep_eq {r : ℝ≥0∞} (hr : 1 ≤ r)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    2 * t * gridStep N *
        duSqSchemeOp (lpDirectionSphere r 1) f (quadSqrtInterp linCellInterp) N x t u =
      duSchemeRhs (lpDirectionSphere r 1) (fun z ↦ 2 * t * f z) linCellInterp N x
        (fun z ↦ (u z) ^ 2) - t ^ 2 := by
  have hh := gridStep_pos hN
  have hc : 0 < 2 * t * gridStep N := by positivity
  have hAne := (isCompactDirectionSet_lpDirectionSphere hr).nonempty
  set h := gridStep N
  set M := (u (x - vec2 h h)) ^ 2 + (u (x - vec2 0 h)) ^ 2 + (u (x - vec2 h 0)) ^ 2 +
    h * |2 * t * f x|
  have hterm (α : EuclideanSpace ℝ (Fin 2)) (hα : α ∈ lpDirectionSphere r 1) :
      ((quadSqrtInterp linCellInterp N x α u) ^ 2 - t ^ 2) / (2 * t * h) +
        f x * Real.sqrt (α 0 * α 1) =
      (linCellInterp N x α (fun z ↦ (u z) ^ 2) +
        h * (2 * t * f x) * Real.sqrt (α 0 * α 1) - t ^ 2) / (2 * t * h) := by
    rw [quadSqrtInterp_linCell_sq hr N x hα u]; field_simp [ht.ne', hh.ne']; ring
  have hpt_le (α : EuclideanSpace ℝ (Fin 2)) (hα : α ∈ lpDirectionSphere r 1) :
      linCellInterp N x α (fun z ↦ (u z) ^ 2) +
        h * (2 * t * f x) * Real.sqrt (α 0 * α 1) ≤ M := by
    obtain ⟨ha0, _, ha1, _, hsum⟩ := lpDirectionSphere_bounds hr hα
    have hL : linCellInterp N x α (fun z ↦ (u z) ^ 2) ≤
        (u (x - vec2 h h)) ^ 2 + (u (x - vec2 0 h)) ^ 2 + (u (x - vec2 h 0)) ^ 2 := by
      rw [linCellInterp_apply]
      nlinarith [sq_nonneg (u (x - vec2 h h)), sq_nonneg (u (x - vec2 0 h)),
        sq_nonneg (u (x - vec2 h 0))]
    have hsqrt : Real.sqrt (α 0 * α 1) ≤ 1 :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq Real.sqrt_one
    have hf_le : h * (2 * t * f x) * Real.sqrt (α 0 * α 1) ≤ h * |2 * t * f x| := by
      have h1 : (2 * t * f x) * Real.sqrt (α 0 * α 1) ≤ |2 * t * f x| :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (abs_nonneg _) hsqrt)
      nlinarith [mul_le_mul_of_nonneg_left h1 hh.le]
    dsimp [M]; linarith
  have hbdd_rhs : BddAbove ((fun α ↦ linCellInterp N x α (fun z ↦ (u z) ^ 2) +
      h * (2 * t * f x) * Real.sqrt (α 0 * α 1)) '' lpDirectionSphere r 1) :=
    ⟨M, by rintro _ ⟨α, hα, rfl⟩; exact hpt_le α hα⟩
  have hbdd_op : BddAbove ((fun α ↦ ((quadSqrtInterp linCellInterp N x α u) ^ 2 - t ^ 2) /
      (2 * t * h) + f x * Real.sqrt (α 0 * α 1)) '' lpDirectionSphere r 1) := by
    refine ⟨(M - t ^ 2) / (2 * t * h), ?_⟩; rintro _ ⟨α, hα, rfl⟩; dsimp only
    rw [hterm α hα]; exact div_le_div_of_nonneg_right (sub_le_sub_right (hpt_le α hα) _) hc.le
  rw [duSqSchemeOp_def, duSchemeRhs_def]
  have heq : sSup ((fun α ↦ ((quadSqrtInterp linCellInterp N x α u) ^ 2 - t ^ 2) /
        (2 * t * h) + f x * Real.sqrt (α 0 * α 1)) '' lpDirectionSphere r 1) =
      (sSup ((fun α ↦ linCellInterp N x α (fun z ↦ (u z) ^ 2) +
        h * (2 * t * f x) * Real.sqrt (α 0 * α 1)) '' lpDirectionSphere r 1) - t ^ 2) /
        (2 * t * h) := by
    refine le_antisymm (csSup_le (hAne.image _) ?_) ?_
    · rintro _ ⟨α, hα, rfl⟩; dsimp only; rw [hterm α hα]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (le_csSup hbdd_rhs ⟨α, hα, rfl⟩) _) hc.le
    · rw [div_le_iff₀ hc, sub_le_iff_le_add]
      refine csSup_le (hAne.image _) ?_
      rintro _ ⟨α, hα, rfl⟩; dsimp only
      have hle := le_csSup hbdd_op ⟨α, hα, rfl⟩; dsimp only at hle
      rw [hterm α hα, div_le_iff₀ hc] at hle; linarith
  simp_rw [show ∀ a : EuclideanSpace ℝ (Fin 2),
      gridStep N * (2 * t * f x) * Real.sqrt (a 0 * a 1) =
        h * (2 * t * f x) * Real.sqrt (a 0 * a 1) by intro a; rfl]
  rw [heq]; field_simp [hc.ne']

private lemma duSqSchemeRhs_eq_sqrt_of_duSchemeRhs {r : ℝ≥0∞} (hr : 1 ≤ r)
    {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)}
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : 0 ≤ f x) {V : ℝ} (hV : 0 < V)
    (hdu : duSchemeRhs (lpDirectionSphere r 1) (fun z ↦ 2 * Real.sqrt V * f z)
      linCellInterp N x (fun z ↦ (u z) ^ 2) = V) :
    duSqSchemeRhs (lpDirectionSphere r 1) f (quadSqrtInterp linCellInterp) N x u =
      Real.sqrt V := by
  have ht : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have hop := duSqSchemeOp_mul_gridStep_eq hr f hN x ht u
  rw [hdu, Real.sq_sqrt hV.le, sub_self] at hop
  have hop0 : duSqSchemeOp (lpDirectionSphere r 1) f (quadSqrtInterp linCellInterp)
      N x (Real.sqrt V) u = 0 := by
    rcases mul_eq_zero.mp hop with hc0 | h0
    · linarith [show 0 < 2 * Real.sqrt V * gridStep N by have := gridStep_pos hN; positivity]
    · exact h0
  set h := gridStep N
  set M := Real.sqrt ((u (x - vec2 h h)) ^ 2 + (u (x - vec2 0 h)) ^ 2 +
    (u (x - vec2 h 0)) ^ 2)
  have hbd : ∀ α ∈ lpDirectionSphere r 1, |quadSqrtInterp linCellInterp N x α u| ≤ M := by
    intro α hα
    rw [abs_of_nonneg (quadSqrtInterp_nonneg _ _ _ _ _),
      ← Real.sqrt_sq (quadSqrtInterp_nonneg _ _ _ _ _)]
    obtain ⟨_, _, _, _, _⟩ := lpDirectionSphere_bounds hr hα
    refine Real.sqrt_le_sqrt ?_
    rw [quadSqrtInterp_linCell_sq hr N x hα u, linCellInterp_apply]
    nlinarith [sq_nonneg (u (x - vec2 h h)), sq_nonneg (u (x - vec2 0 h)),
      sq_nonneg (u (x - vec2 h 0))]
  exact ((duSqSchemeOp_eq_zero_iff (isCompactDirectionSet_lpDirectionSphere hr) f hN ht hf u
    (Real.sqrt_nonneg _) hbd).mp hop0).symm

private lemma duSq_term_eq_sqrt_of_du_eq {r : ℝ≥0∞} (hr : 1 ≤ r)
    (N : ℕ) {x α : EuclideanSpace ℝ (Fin 2)} (hα : α ∈ lpDirectionSphere r 1)
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} {V : ℝ} (hV : 0 < V)
    (hdu : linCellInterp N x α (fun z ↦ (u z) ^ 2) +
      gridStep N * (2 * Real.sqrt V * f x) * Real.sqrt (α 0 * α 1) = V) :
    gridStep N * f x * Real.sqrt (α 0 * α 1) +
      Real.sqrt ((gridStep N * f x) ^ 2 * (α 0 * α 1) +
        (quadSqrtInterp linCellInterp N x α u) ^ 2) = Real.sqrt V := by
  obtain ⟨ha0, _, ha1, _, _⟩ := lpDirectionSphere_bounds hr hα
  have hsq := quadSqrtInterp_linCell_sq hr N x hα u
  have hL : 0 ≤ linCellInterp N x α (fun z ↦ (u z) ^ 2) := hsq ▸ sq_nonneg _
  have hprod_sq : (gridStep N * f x * Real.sqrt (α 0 * α 1)) ^ 2 =
      (gridStep N * f x) ^ 2 * (α 0 * α 1) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha0 ha1)]
  rw [← hprod_sq, hsq]
  refine (quad_rhs_eq_iff_of_pos hL (Real.sqrt_pos.mpr hV)).mpr ?_
  rw [Real.sq_sqrt hV.le]; linarith

private lemma duSqSchemeRhs_eq_zero_of_term_eq_zero {r : ℝ≥0∞} (hr : 1 ≤ r) (N : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hzero : ∀ α ∈ lpDirectionSphere r 1, gridStep N * f x * Real.sqrt (α 0 * α 1) +
      Real.sqrt ((gridStep N * f x) ^ 2 * (α 0 * α 1) +
        (quadSqrtInterp linCellInterp N x α u) ^ 2) = 0) :
    duSqSchemeRhs (lpDirectionSphere r 1) f (quadSqrtInterp linCellInterp) N x u = 0 := by
  have hz : ∀ α ∈ lpDirectionSphere r 1, gridStep N * f x * Real.sqrt (α 0 * α 1) +
      Real.sqrt ((gridStep N) ^ 2 * (f x) ^ 2 * (α 0 * α 1) +
        (quadSqrtInterp linCellInterp N x α u) ^ 2) = 0 := fun α hα ↦ by
    simpa only [mul_pow] using hzero α hα
  rw [duSqSchemeRhs_def]
  refine le_antisymm (csSup_le ((isCompactDirectionSet_lpDirectionSphere hr).nonempty.image _)
    (by rintro _ ⟨α, hα, rfl⟩; exact (hz α hα).le)) ?_
  obtain ⟨α₀, hα₀⟩ := (isCompactDirectionSet_lpDirectionSphere hr).nonempty
  exact le_csSup ⟨0, by rintro _ ⟨α, hα, rfl⟩; exact (hz α hα).le⟩ ⟨α₀, hα₀, hz α₀ hα₀⟩

/-- Closed-form update value $V_1(v_0^1, v_1^0, h f)$ for the $D(u^2)$-based scheme on $A_1(1)$
(restoring the `+` sign in $2(v_0^1 + v_1^0)(hf)^2$). -/
def v1StepVal (v01 v10 hf : ℝ) : ℝ :=
  1 / 2 * (v01 + v10 + hf ^ 2 + Real.sqrt ((v01 - v10) ^ 2 + 2 * (v01 + v10) * hf ^ 2 + hf ^ 4))

/-- Definitional unfolding of `v1StepVal`. -/
theorem v1StepVal_def (v01 v10 hf : ℝ) :
    v1StepVal v01 v10 hf =
      1 / 2 * (v01 + v10 + hf ^ 2 +
        Real.sqrt ((v01 - v10) ^ 2 + 2 * (v01 + v10) * hf ^ 2 + hf ^ 4)) := by rfl

theorem v1StepVal_nonneg {v01 v10 : ℝ} (hv01 : 0 ≤ v01) (hv10 : 0 ≤ v10) (hf : ℝ) :
    0 ≤ v1StepVal v01 v10 hf := by
  rw [v1StepVal_def]
  nlinarith [Real.sqrt_nonneg ((v01 - v10) ^ 2 + 2 * (v01 + v10) * hf ^ 2 + hf ^ 4), sq_nonneg hf]

theorem u1StepVal_v1StepVal_eq {v01 v10 hf : ℝ} (hv01 : 0 ≤ v01) (hv10 : 0 ≤ v10) :
    u1StepVal v01 v10 (2 * Real.sqrt (v1StepVal v01 v10 hf) * hf) = v1StepVal v01 v10 hf := by
  set V := v1StepVal v01 v10 hf
  have hV := v1StepVal_nonneg hv01 hv10 hf
  set D := (v01 - v10) ^ 2 + 2 * (v01 + v10) * hf ^ 2 + hf ^ 4
  have hD : 0 ≤ D := by positivity
  have hdiff : 2 * V - (v01 + v10) = hf ^ 2 + Real.sqrt D := by
    dsimp [V, D]; rw [v1StepVal_def]; ring
  have hsq : (2 * V - (v01 + v10)) ^ 2 = (v01 - v10) ^ 2 + (2 * Real.sqrt V * hf) ^ 2 := by
    rw [hdiff]
    calc (hf ^ 2 + Real.sqrt D) ^ 2
        = hf ^ 4 + 2 * hf ^ 2 * Real.sqrt D + (Real.sqrt D) ^ 2 := by ring
      _ = hf ^ 4 + 2 * hf ^ 2 * Real.sqrt D + D := by rw [Real.sq_sqrt hD]
      _ = (v01 - v10) ^ 2 + 4 * V * hf ^ 2 := by dsimp [V, D]; rw [v1StepVal_def]; ring
      _ = (v01 - v10) ^ 2 + (2 * Real.sqrt V * hf) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hV]; ring
  have hnn : 0 ≤ 2 * V - (v01 + v10) := by rw [hdiff]; positivity
  rw [u1StepVal_def, ← hsq, Real.sqrt_sq hnn]; ring

/-- Optimal direction $\bm\alpha^*$ attaining the $V_1$ supremum on $A_1(1)$ (restoring `v_1^0`
and the square root in the denominator of `(eq:v1)`). -/
def v1AlphaOpt (v01 v10 v11 hf : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let d := Real.sqrt ((v01 - v10) ^ 2 + 4 * v11 * hf ^ 2)
  vec2 (1 / 2 * (1 + (v01 - v10) / d)) (1 / 2 * (1 - (v01 - v10) / d))

/-- Definitional unfolding of `v1AlphaOpt`. -/
theorem v1AlphaOpt_def (v01 v10 v11 hf : ℝ) :
    v1AlphaOpt v01 v10 v11 hf =
      let d := Real.sqrt ((v01 - v10) ^ 2 + 4 * v11 * hf ^ 2)
      vec2 (1 / 2 * (1 + (v01 - v10) / d)) (1 / 2 * (1 - (v01 - v10) / d)) := by rfl

theorem v1AlphaOpt_eq_u1AlphaOpt (v01 v10 : ℝ) {v11 : ℝ} (hv11 : 0 ≤ v11) (hf : ℝ) :
    v1AlphaOpt v01 v10 v11 hf = u1AlphaOpt v01 v10 (2 * Real.sqrt v11 * hf) := by
  rw [v1AlphaOpt_def, u1AlphaOpt_def,
    show (2 * Real.sqrt v11 * hf) ^ 2 = 4 * v11 * hf ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hv11]; ring]

/-- When $v_1^1 \ge 0$, `v1AlphaOpt` always lies in `lpDirectionSphere 1 1`. -/
theorem v1AlphaOpt_mem_lpDirectionSphere (v01 v10 : ℝ) {v11 : ℝ} (hv11 : 0 ≤ v11) (hf : ℝ) :
    v1AlphaOpt v01 v10 v11 hf ∈ lpDirectionSphere 1 1 := by
  rw [v1AlphaOpt_eq_u1AlphaOpt v01 v10 hv11 hf]; exact u1AlphaOpt_mem_lpDirectionSphere _ _ _

/-- Closed-form characterisation of `duSqSchemeRhs` and attainment at `v1AlphaOpt` for the $V_1$
scheme on $A_1(1)$. -/
theorem duSqSchemeRhs_quadLinCell_lp1 {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)}
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : 0 ≤ f x) :
    let v01 := (u (x - vec2 (gridStep N) 0)) ^ 2
    let v10 := (u (x - vec2 0 (gridStep N))) ^ 2
    let hfVal := gridStep N * f x
    let V := v1StepVal v01 v10 hfVal
    (duSqSchemeRhs (lpDirectionSphere 1 1) f (quadSqrtInterp linCellInterp) N x u) ^ 2 = V ∧
    duSqSchemeRhs (lpDirectionSphere 1 1) f (quadSqrtInterp linCellInterp) N x u = Real.sqrt V ∧
    v1AlphaOpt v01 v10 V hfVal ∈ lpDirectionSphere 1 1 ∧
    hfVal * Real.sqrt (v1AlphaOpt v01 v10 V hfVal 0 * v1AlphaOpt v01 v10 V hfVal 1) +
      Real.sqrt (hfVal ^ 2 * (v1AlphaOpt v01 v10 V hfVal 0 * v1AlphaOpt v01 v10 V hfVal 1) +
        (quadSqrtInterp linCellInterp N x (v1AlphaOpt v01 v10 V hfVal) u) ^ 2) =
      Real.sqrt V := by
  intro v01 v10 hfVal V
  have hV_nn := v1StepVal_nonneg (sq_nonneg (u (x - vec2 (gridStep N) 0)))
    (sq_nonneg (u (x - vec2 0 (gridStep N)))) hfVal
  have hmem := v1AlphaOpt_mem_lpDirectionSphere v01 v10 hV_nn hfVal
  by_cases hV0 : V = 0
  · have hsr0 := Real.sqrt_nonneg ((v01 - v10) ^ 2 + 2 * (v01 + v10) * hfVal ^ 2 + hfVal ^ 4)
    have hVun : v1StepVal v01 v10 hfVal = 0 := hV0
    rw [v1StepVal_def] at hVun
    have hv01_0 : v01 = 0 := by nlinarith [sq_nonneg (u (x - vec2 0 (gridStep N))), sq_nonneg hfVal]
    have hv10_0 : v10 = 0 := by nlinarith [sq_nonneg (u (x - vec2 (gridStep N) 0)), sq_nonneg hfVal]
    have hhf_0 : hfVal = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hzero : ∀ α ∈ lpDirectionSphere 1 1,
        gridStep N * f x * Real.sqrt (α 0 * α 1) +
          Real.sqrt ((gridStep N * f x) ^ 2 * (α 0 * α 1) +
            (quadSqrtInterp linCellInterp N x α u) ^ 2) = 0 := fun α hα ↦ by
      rw [quadSqrtInterp_linCell_sq le_rfl N x hα u,
        linCellInterp_eq_of_mem_lp1 hα (fun z ↦ (u z) ^ 2)]
      change hfVal * Real.sqrt (α 0 * α 1) +
        Real.sqrt (hfVal ^ 2 * (α 0 * α 1) + (α 0 * v01 + α 1 * v10)) = 0
      rw [hv01_0, hv10_0, hhf_0]; simp
    have hrhs0 := duSqSchemeRhs_eq_zero_of_term_eq_zero le_rfl N hzero
    have hzero_opt := hzero _ hmem
    refine ⟨?_, ?_, hmem, ?_⟩
    · rw [hrhs0, hV0]; norm_num
    · rw [hrhs0, hV0, Real.sqrt_zero]
    · rw [show Real.sqrt V = 0 by rw [hV0, Real.sqrt_zero]]
      exact hzero_opt
  · have hV : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    have hdu := duSchemeRhs_linCell_lp1 hN (x := x) (f := fun z ↦ 2 * Real.sqrt V * f z)
      (u := fun z ↦ (u z) ^ 2) (by positivity)
    have hmul_eq : gridStep N * (2 * Real.sqrt V * f x) = 2 * Real.sqrt V * hfVal := by
      dsimp [hfVal]; ring
    have hdu_val : duSchemeRhs (lpDirectionSphere 1 1) (fun z ↦ 2 * Real.sqrt V * f z)
        linCellInterp N x (fun z ↦ (u z) ^ 2) = V := by
      rw [hdu.1]
      change u1StepVal v01 v10 (gridStep N * (2 * Real.sqrt V * f x)) = V
      rw [hmul_eq]; exact u1StepVal_v1StepVal_eq (sq_nonneg _) (sq_nonneg _)
    have hrhs := duSqSchemeRhs_eq_sqrt_of_duSchemeRhs le_rfl hN hf hV hdu_val
    have hatt : linCellInterp N x (v1AlphaOpt v01 v10 V hfVal) (fun z ↦ (u z) ^ 2) +
        gridStep N * (2 * Real.sqrt V * f x) *
          Real.sqrt (v1AlphaOpt v01 v10 V hfVal 0 * v1AlphaOpt v01 v10 V hfVal 1) = V := by
      rw [v1AlphaOpt_eq_u1AlphaOpt v01 v10 hV.le hfVal, ← hmul_eq]
      have h3 := hdu.2.2.1
      change linCellInterp N x (u1AlphaOpt v01 v10 (gridStep N * (2 * Real.sqrt V * f x)))
        (fun z ↦ (u z) ^ 2) + gridStep N * (2 * Real.sqrt V * f x) * _ =
        u1StepVal v01 v10 (gridStep N * (2 * Real.sqrt V * f x)) at h3
      rw [h3, hmul_eq]; exact u1StepVal_v1StepVal_eq (sq_nonneg _) (sq_nonneg _)
    exact ⟨by rw [hrhs, Real.sq_sqrt hV.le], hrhs, hmem,
      duSq_term_eq_sqrt_of_du_eq le_rfl N hmem hV hatt⟩

/-- Repaired $D(u^2)$ residual equation `(eq:v1)` for $u(x) > 0$, restoring the factor $4 v_1^1$
and the overall sign. -/
theorem duSqSchemeOp_quadLinCell_lp1 {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)}
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : 0 < u x) (hf : 0 ≤ f x) :
    let v01 := (u (x - vec2 (gridStep N) 0)) ^ 2
    let v10 := (u (x - vec2 0 (gridStep N))) ^ 2
    let v11 := (u x) ^ 2
    let hfVal := gridStep N * f x
    2 * gridStep N * u x *
        duSqSchemeOp (lpDirectionSphere 1 1) f (quadSqrtInterp linCellInterp) N x (u x) u =
      1 / 2 * (v01 + v10 + Real.sqrt ((v01 - v10) ^ 2 + 4 * v11 * hfVal ^ 2)) - v11 := by
  intro v01 v10 v11 hfVal
  have hop := duSqSchemeOp_mul_gridStep_eq le_rfl f hN x hu u
  have hdu := (duSchemeRhs_linCell_lp1 hN (x := x) (f := fun z ↦ 2 * u x * f z)
    (u := fun z ↦ (u z) ^ 2) (by positivity)).1
  rw [hdu, u1StepVal_def] at hop
  rw [show (gridStep N * (2 * u x * f x)) ^ 2 = 4 * v11 * hfVal ^ 2 by dsimp [v11, hfVal]; ring]
    at hop
  change 2 * u x * gridStep N * _ = _ at hop; linarith

/-- Paper's $V_1$ step formula in `(eq:v1)` with typographical sign $2(v_0^1 - v_1^0)$. -/
def v1StepValPaper (v01 v10 hf : ℝ) : ℝ :=
  1 / 2 * (v01 + v10 + hf ^ 2 + Real.sqrt ((v01 - v10) ^ 2 + 2 * (v01 - v10) * hf ^ 2 + hf ^ 4))

/-- Definitional unfolding of `v1StepValPaper`. -/
theorem v1StepValPaper_def (v01 v10 hf : ℝ) :
    v1StepValPaper v01 v10 hf =
      1 / 2 * (v01 + v10 + hf ^ 2 +
        Real.sqrt ((v01 - v10) ^ 2 + 2 * (v01 - v10) * hf ^ 2 + hf ^ 4)) := by rfl

/-- Erratum witness for the `(eq:v1)` update formula: at $(v_0^1, v_1^0, hf) = (4, 1, 1/2)$, the
paper's `2(v01 - v10)` expression gives $17/4$, which differs from the true squared RHS
`v1StepVal 4 1 (1/2)` and fails the fixed-point equation `u1StepVal`. -/
theorem v1StepValPaper_erratum :
    let x := vec2 (1 : ℝ) 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 2
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 2 - z 0
    v1StepValPaper 4 1 (1 / 2) = 17 / 4 ∧
    v1StepValPaper 4 1 (1 / 2) <
      (duSqSchemeRhs (lpDirectionSphere 1 1) f (quadSqrtInterp linCellInterp) 1 x u) ^ 2 ∧
    u1StepVal 4 1 (2 * Real.sqrt (v1StepValPaper 4 1 (1 / 2)) * (1 / 2)) ≠
      v1StepValPaper 4 1 (1 / 2) := by
  intro x f u
  have hu01 : u (x - vec2 (gridStep 1) 0) = 2 := by simp [u, x, gridStep_def]
  have hu10 : u (x - vec2 0 (gridStep 1)) = 1 := by simp [u, x, gridStep_def]; norm_num
  have hpap : v1StepValPaper 4 1 (1 / 2) = 17 / 4 := by
    rw [v1StepValPaper_def,
      show ((4 - 1 : ℝ) ^ 2 + 2 * (4 - 1) * (1 / 2) ^ 2 + (1 / 2) ^ 4) = (13 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hrhs := (duSqSchemeRhs_quadLinCell_lp1 (N := 1) le_rfl (x := x) (f := f) (u := u)
    (by norm_num [f])).1
  rw [hu01, hu10] at hrhs
  simp only [gridStep_def, Nat.cast_one, div_one, one_mul, f] at hrhs
  have hlt : 17 / 4 < v1StepVal 4 1 (1 / 2) := by
    rw [v1StepVal_def]
    have hsr : (13 / 4 : ℝ) < Real.sqrt ((4 - 1) ^ 2 + 2 * (4 + 1) * (1 / 2) ^ 2 + (1 / 2) ^ 4) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  refine ⟨hpap, by rw [hpap, hrhs]; norm_num at hlt ⊢; exact hlt, ?_⟩
  rw [hpap, u1StepVal_def]; intro heq
  have hsr : Real.sqrt ((4 - 1 : ℝ) ^ 2 + (2 * Real.sqrt (17 / 4) * (1 / 2)) ^ 2) = 7 / 2 := by
    linarith
  have hsq := congrArg (· ^ 2) hsr
  rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Erratum witness for the residual equation in `(eq:v1)`: the paper's expression
`v11 - 1/2*(v01 + v10 + √((v01 - v10)^2 + (hf)^2))` differs from both signs of
`2 * h * √v11 * duSqSchemeOp`. -/
theorem v1ResidualPaper_ne :
    let x := vec2 (1 : ℝ) 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 1 + z 1
    let pap := (u x) ^ 2 - 1 / 2 * ((u (x - vec2 (gridStep 1) 0)) ^ 2 +
      (u (x - vec2 0 (gridStep 1))) ^ 2 + Real.sqrt (((u (x - vec2 (gridStep 1) 0)) ^ 2 -
        (u (x - vec2 0 (gridStep 1))) ^ 2) ^ 2 + (gridStep 1 * f x) ^ 2))
    let op := 2 * gridStep 1 * u x *
      duSqSchemeOp (lpDirectionSphere 1 1) f (quadSqrtInterp linCellInterp) 1 x (u x) u
    pap ≠ op ∧ pap ≠ -op := by
  intro x f u pap op
  have hu01 : u (x - vec2 (gridStep 1) 0) = 2 := by simp [u, x, gridStep_def]; norm_num
  have hu10 : u (x - vec2 0 (gridStep 1)) = 1 := by simp [u, x, gridStep_def]
  have hux : u x = 2 := by simp [u, x]; norm_num
  have hop := duSqSchemeOp_quadLinCell_lp1 (N := 1) le_rfl (x := x) (f := f) (u := u)
    (by norm_num [hux]) (by norm_num [f])
  have hop1 : op = 1 := by
    dsimp [op]; rw [hop, hu01, hu10, hux]
    simp only [gridStep_def, Nat.cast_one, div_one, one_mul, f]
    rw [show ((2 : ℝ) ^ 2 - 1 ^ 2) ^ 2 + 4 * 2 ^ 2 * 1 ^ 2 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hpap : pap = 4 - 1 / 2 * (5 + Real.sqrt 10) := by
    dsimp [pap]; rw [hu01, hu10, hux]
    simp only [gridStep_def, Nat.cast_one, div_one, one_mul, f]; norm_num
  have h10_gt : (3 : ℝ) < Real.sqrt 10 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h10_lt : Real.sqrt 10 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [hpap, hop1]; exact ⟨by linarith, by linarith⟩

/-- Paper's candidate optimal direction in `(eq:v1)` and `(eq:scheme22nd)` with `v01 - u10` and
omitted square root in the denominator. -/
def v1AlphaPaper (v01 v10 u10 v11 hf : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let d2 := (v01 - v10) ^ 2 + 4 * v11 * hf ^ 2
  vec2 (1 / 2 * (1 + (v01 - u10) / d2)) (1 / 2 * (1 - (v01 - u10) / d2))

/-- Definitional unfolding of `v1AlphaPaper`. -/
theorem v1AlphaPaper_def (v01 v10 u10 v11 hf : ℝ) :
    v1AlphaPaper v01 v10 u10 v11 hf =
      let d2 := (v01 - v10) ^ 2 + 4 * v11 * hf ^ 2
      vec2 (1 / 2 * (1 + (v01 - u10) / d2)) (1 / 2 * (1 - (v01 - u10) / d2)) := by rfl

/-- Erratum witness for `α*` in `(eq:v1)`: at $(u_0^1, u_1^0, hf) = (4, 3, 12/5)$ ($v_1^1 = 25$),
`v1AlphaPaper` yields a feasible direction in $A_1(1)$ strictly suboptimal for `duSqSchemeRhs`. -/
theorem v1AlphaPaper_not_optimal :
    let x := vec2 (1 : ℝ) 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 12 / 5
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 4 - z 0
    let α := v1AlphaPaper 16 9 3 25 (12 / 5)
    α ∈ lpDirectionSphere 1 1 ∧
    gridStep 1 * f x * Real.sqrt (α 0 * α 1) +
      Real.sqrt ((gridStep 1 * f x) ^ 2 * (α 0 * α 1) +
        (quadSqrtInterp linCellInterp 1 x α u) ^ 2) <
      duSqSchemeRhs (lpDirectionSphere 1 1) f (quadSqrtInterp linCellInterp) 1 x u := by
  intro x f u α
  have hu01 : u (x - vec2 (gridStep 1) 0) = 4 := by simp [u, x, gridStep_def]
  have hu10 : u (x - vec2 0 (gridStep 1)) = 3 := by simp [u, x, gridStep_def]; norm_num
  have hα_eq : α = vec2 (319 / 625) (306 / 625) := by
    ext i; fin_cases i <;> simp [α, v1AlphaPaper_def] <;> norm_num
  have hmem : α ∈ lpDirectionSphere 1 1 := by
    rw [hα_eq, mem_lpDirectionSphere_iff, mem_nonnegQuadrant_iff, PiLp.norm_eq_of_L1,
      Fin.sum_univ_two]
    simp only [vec2_zero_apply, vec2_one_apply, Real.norm_eq_abs]; norm_num
  have hrhs := (duSqSchemeRhs_quadLinCell_lp1 (N := 1) le_rfl (x := x) (f := f) (u := u)
    (by norm_num [f])).2.1
  rw [hu01, hu10] at hrhs
  simp only [gridStep_def, Nat.cast_one, div_one, one_mul, f] at hrhs
  have hV25 : v1StepVal (4 ^ 2) (3 ^ 2) (12 / 5) = 25 := by
    rw [v1StepVal_def,
      show ((4 ^ 2 - 3 ^ 2 : ℝ) ^ 2 + 2 * (4 ^ 2 + 3 ^ 2) * (12 / 5) ^ 2 + (12 / 5) ^ 4) =
        (481 / 25) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hV25, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hrhs
  refine ⟨hmem, ?_⟩; rw [hrhs]
  have hsq : (quadSqrtInterp linCellInterp 1 x α u) ^ 2 = 7858 / 625 := by
    rw [quadSqrtInterp_linCell_sq le_rfl 1 x hmem (fun z ↦ u z),
      linCellInterp_eq_of_mem_lp1 hmem (fun z ↦ (u z) ^ 2)]
    dsimp only; rw [hu01, hu10, hα_eq]; simp; norm_num
  have hprod_sq : (gridStep 1 * f x * Real.sqrt (α 0 * α 1)) ^ 2 =
      (gridStep 1 * f x) ^ 2 * (α 0 * α 1) := by
    rw [mul_pow, Real.sq_sqrt (by rw [hα_eq]; simp; norm_num)]
  rw [← hprod_sq, hsq]
  refine (quad_rhs_lt_iff_of_pos (by norm_num) (by norm_num)).mpr ?_
  have hs_lt : Real.sqrt (α 0 * α 1) < 313 / 625 := by
    rw [hα_eq]; simp only [vec2_zero_apply, vec2_one_apply]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  simp only [gridStep_def, Nat.cast_one, div_one, one_mul, f]; nlinarith

/-- Closed-form update value $V_\infty(v_0^0, v_0^1, v_1^0, h f)$ for the $D(u^2)$-based scheme on
$A_\infty(1)$ (restoring `(hf)^2` in the branch condition and `(hf + √(hf^2 + v00))^2` on the
boundary branch). -/
def vInfStepVal (v00 v01 v10 hf : ℝ) : ℝ :=
  let vstar := max v01 v10
  if (vstar - v00) * (vstar - v00 - hf ^ 2) > vstar * hf ^ 2 ∧ hf ^ 2 < vstar - v00 then
    vstar * (vstar - v00) / (vstar - v00 - hf ^ 2)
  else
    (hf + Real.sqrt (hf ^ 2 + v00)) ^ 2

/-- Definitional unfolding of `vInfStepVal`. -/
theorem vInfStepVal_def (v00 v01 v10 hf : ℝ) :
    vInfStepVal v00 v01 v10 hf =
      let vstar := max v01 v10
      if (vstar - v00) * (vstar - v00 - hf ^ 2) > vstar * hf ^ 2 ∧ hf ^ 2 < vstar - v00 then
        vstar * (vstar - v00) / (vstar - v00 - hf ^ 2)
      else
        (hf + Real.sqrt (hf ^ 2 + v00)) ^ 2 := by rfl

theorem vInfStepVal_nonneg (v00 : ℝ) {v01 : ℝ} (hv01 : 0 ≤ v01) (v10 hf : ℝ) :
    0 ≤ vInfStepVal v00 v01 v10 hf := by
  rw [vInfStepVal_def]; dsimp only; split_ifs with h
  · exact div_nonneg (mul_nonneg (le_max_of_le_left hv01)
      (lt_of_le_of_lt (sq_nonneg hf) h.2).le) (sub_pos.mpr h.2).le
  · exact sq_nonneg _

theorem uInfStepVal_vInfStepVal_eq {v00 v01 v10 hf : ℝ}
    (hv00 : 0 ≤ v00) (hv01 : 0 ≤ v01) (hhf : 0 ≤ hf) :
    uInfStepVal v00 v01 v10 (2 * Real.sqrt (vInfStepVal v00 v01 v10 hf) * hf) =
      vInfStepVal v00 v01 v10 hf := by
  rw [vInfStepVal_def, uInfStepVal_def]
  set vstar := max v01 v10; set D := vstar - v00
  have hvstar : 0 ≤ vstar := le_max_of_le_left hv01
  dsimp only; split_ifs with h1 h2 h3
  · have hD : 0 < D := lt_of_le_of_lt (sq_nonneg hf) h1.2
    have hE : 0 < D - hf ^ 2 := sub_pos.mpr h1.2
    set V := vstar * D / (D - hf ^ 2)
    have hV : 0 ≤ V := div_nonneg (mul_nonneg hvstar hD.le) hE.le
    rw [mul_pow, mul_pow, Real.sq_sqrt hV]
    dsimp [V, D] at hD hE ⊢; field_simp [hD.ne', hE.ne']; ring
  · exfalso
    have hD : 0 < D := lt_of_le_of_lt (sq_nonneg hf) h1.2
    have hE : 0 < D - hf ^ 2 := sub_pos.mpr h1.2
    set V := vstar * D / (D - hf ^ 2)
    have hV : 0 ≤ V := div_nonneg (mul_nonneg hvstar hD.le) hE.le
    have hle : 2 * D ≤ |2 * Real.sqrt V * hf| := by linarith
    rw [abs_of_nonneg (by positivity)] at hle
    have hsq : D ^ 2 ≤ (Real.sqrt V * hf) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt hV] at hsq
    have hmul : D ^ 2 * (D - hf ^ 2) ≤ vstar * D * hf ^ 2 := by
      have h1' := mul_le_mul_of_nonneg_right hsq hE.le
      rwa [show V * hf ^ 2 * (D - hf ^ 2) = vstar * D * hf ^ 2 by
        dsimp [V]; field_simp [hE.ne']] at h1'
    nlinarith [h1.1]
  · exfalso
    set R := hf + Real.sqrt (hf ^ 2 + v00)
    have hR : 0 ≤ R := by positivity
    rw [Real.sqrt_sq hR, abs_of_nonneg (by positivity)] at h3
    have hDgt : R * hf < D := by linarith
    have hhf_lt : hf ^ 2 < D := by
      have : hf * hf ≤ R * hf := mul_le_mul_of_nonneg_right
        (by dsimp [R]; linarith [Real.sqrt_nonneg (hf ^ 2 + v00)]) hhf
      linarith
    have hcond : D * (D - hf ^ 2) ≤ vstar * hf ^ 2 := by by_contra! hgt; exact h1 ⟨hgt, hhf_lt⟩
    have h1' : (D - hf ^ 2) ^ 2 ≤ (hf * Real.sqrt (hf ^ 2 + v00)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [show vstar = v00 + D by dsimp [D]; ring] at hcond; linarith
    have h2' := (abs_le_of_sq_le_sq' h1' (mul_nonneg hhf (Real.sqrt_nonneg _))).2
    dsimp [R] at hDgt; linarith
  · set R := hf + Real.sqrt (hf ^ 2 + v00)
    rw [Real.sqrt_sq (by dsimp [R]; positivity)]
    have hs2 : (Real.sqrt (hf ^ 2 + v00)) ^ 2 = hf ^ 2 + v00 := Real.sq_sqrt (by positivity)
    calc v00 + 2 * R * hf = hf ^ 2 + 2 * hf * Real.sqrt (hf ^ 2 + v00) + (hf ^ 2 + v00) := by
          dsimp [R]; ring
      _ = (hf + Real.sqrt (hf ^ 2 + v00)) ^ 2 := by rw [add_sq, hs2]

/-- Optimal direction $\bm\alpha^*$ attaining the $V_\infty$ supremum on $A_\infty(1)$ (restoring
the square on the off-diagonal ratio in `(eq:vinf)`). -/
def vInfAlphaOpt (v00 v01 v10 v11 hf : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if v01 ≥ v10 ∧ v01 - v00 > Real.sqrt v11 * |hf| then
    vec2 1 ((Real.sqrt v11 * hf / (v01 - v00)) ^ 2)
  else if v10 > v01 ∧ v10 - v00 > Real.sqrt v11 * |hf| then
    vec2 ((Real.sqrt v11 * hf / (v10 - v00)) ^ 2) 1
  else
    vec2 1 1

/-- Definitional unfolding of `vInfAlphaOpt`. -/
theorem vInfAlphaOpt_def (v00 v01 v10 v11 hf : ℝ) :
    vInfAlphaOpt v00 v01 v10 v11 hf =
      if v01 ≥ v10 ∧ v01 - v00 > Real.sqrt v11 * |hf| then
        vec2 1 ((Real.sqrt v11 * hf / (v01 - v00)) ^ 2)
      else if v10 > v01 ∧ v10 - v00 > Real.sqrt v11 * |hf| then
        vec2 ((Real.sqrt v11 * hf / (v10 - v00)) ^ 2) 1
      else
        vec2 1 1 := by rfl

theorem vInfAlphaOpt_eq_uInfAlphaOpt (v00 v01 v10 v11 hf : ℝ) :
    vInfAlphaOpt v00 v01 v10 v11 hf = uInfAlphaOpt v00 v01 v10 (2 * Real.sqrt v11 * hf) := by
  have hab : |2 * Real.sqrt v11 * hf| = 2 * (Real.sqrt v11 * |hf|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (Real.sqrt_nonneg _)]; ring
  rw [vInfAlphaOpt_def, uInfAlphaOpt_def, hab]
  have hc1 : (v01 ≥ v10 ∧ v01 - v00 > Real.sqrt v11 * |hf|) ↔
      (v01 ≥ v10 ∧ 2 * (v01 - v00) > 2 * (Real.sqrt v11 * |hf|)) :=
    and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hc2 : (v10 > v01 ∧ v10 - v00 > Real.sqrt v11 * |hf|) ↔
      (v10 > v01 ∧ 2 * (v10 - v00) > 2 * (Real.sqrt v11 * |hf|)) :=
    and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp only [hc1, hc2]
  rw [show 2 * Real.sqrt v11 * hf / (2 * (v01 - v00)) = Real.sqrt v11 * hf / (v01 - v00) by
    rw [show 2 * Real.sqrt v11 * hf = 2 * (Real.sqrt v11 * hf) by ring,
      mul_div_mul_left _ _ two_ne_zero],
    show 2 * Real.sqrt v11 * hf / (2 * (v10 - v00)) = Real.sqrt v11 * hf / (v10 - v00) by
      rw [show 2 * Real.sqrt v11 * hf = 2 * (Real.sqrt v11 * hf) by ring,
        mul_div_mul_left _ _ two_ne_zero]]

/-- The optimal direction `vInfAlphaOpt` always lies in `lpDirectionSphere ⊤ 1`. -/
theorem vInfAlphaOpt_mem_lpDirectionSphere (v00 v01 v10 v11 hf : ℝ) :
    vInfAlphaOpt v00 v01 v10 v11 hf ∈ lpDirectionSphere ⊤ 1 := by
  rw [vInfAlphaOpt_eq_uInfAlphaOpt]; exact uInfAlphaOpt_mem_lpDirectionSphere _ _ _ _

/-- Closed-form characterisation of `duSqSchemeRhs` and attainment at `vInfAlphaOpt` for the
$V_\infty$ scheme on $A_\infty(1)$. -/
theorem duSqSchemeRhs_quadLinCell_lpTop {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)}
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : 0 ≤ f x) :
    let v00 := (u (x - vec2 (gridStep N) (gridStep N))) ^ 2
    let v01 := (u (x - vec2 (gridStep N) 0)) ^ 2
    let v10 := (u (x - vec2 0 (gridStep N))) ^ 2
    let hfVal := gridStep N * f x
    let V := vInfStepVal v00 v01 v10 hfVal
    (duSqSchemeRhs (lpDirectionSphere ⊤ 1) f (quadSqrtInterp linCellInterp) N x u) ^ 2 = V ∧
    duSqSchemeRhs (lpDirectionSphere ⊤ 1) f (quadSqrtInterp linCellInterp) N x u = Real.sqrt V ∧
    vInfAlphaOpt v00 v01 v10 V hfVal ∈ lpDirectionSphere ⊤ 1 ∧
    hfVal * Real.sqrt (vInfAlphaOpt v00 v01 v10 V hfVal 0 *
        vInfAlphaOpt v00 v01 v10 V hfVal 1) +
      Real.sqrt (hfVal ^ 2 * (vInfAlphaOpt v00 v01 v10 V hfVal 0 *
          vInfAlphaOpt v00 v01 v10 V hfVal 1) +
        (quadSqrtInterp linCellInterp N x (vInfAlphaOpt v00 v01 v10 V hfVal) u) ^ 2) =
      Real.sqrt V := by
  intro v00 v01 v10 hfVal V
  have hh := gridStep_pos hN
  have hV_nn := vInfStepVal_nonneg v00 (sq_nonneg (u (x - vec2 (gridStep N) 0))) v10 hfVal
  have hmem := vInfAlphaOpt_mem_lpDirectionSphere v00 v01 v10 V hfVal
  by_cases hV0 : V = 0
  · have hv_all : v00 = 0 ∧ v01 = 0 ∧ v10 = 0 ∧ hfVal = 0 := by
      dsimp [V] at hV0; rw [vInfStepVal_def] at hV0; dsimp only at hV0
      split_ifs at hV0 with h
      · have hD : 0 < max v01 v10 - v00 := lt_of_le_of_lt (sq_nonneg hfVal) h.2
        have hE : 0 < max v01 v10 - v00 - hfVal ^ 2 := sub_pos.mpr h.2
        rcases div_eq_zero_iff.mp hV0 with hm | hE0
        · rcases mul_eq_zero.mp hm with hvs0 | hD0
          · linarith [sq_nonneg (u (x - vec2 (gridStep N) (gridStep N)))]
          · linarith
        · linarith
      · have hR0 : hfVal + Real.sqrt (hfVal ^ 2 + v00) = 0 := sq_eq_zero_iff.mp hV0
        have hhf0 : hfVal = 0 := by
          nlinarith [mul_nonneg hh.le hf, Real.sqrt_nonneg (hfVal ^ 2 + v00)]
        have hs0 : Real.sqrt (hfVal ^ 2 + v00) = 0 := by linarith
        have hv00_0 : v00 = 0 := by
          have hsq0 := congrArg (· ^ 2) hs0
          rw [Real.sq_sqrt (by positivity), hhf0] at hsq0; linarith
        have hvs_le : max v01 v10 ≤ 0 := by
          by_contra! hgt
          exact h ⟨by rw [hv00_0, hhf0]; nlinarith, by rw [hv00_0, hhf0]; linarith⟩
        exact ⟨hv00_0, le_antisymm (le_trans (le_max_left _ _) hvs_le) (sq_nonneg _),
          le_antisymm (le_trans (le_max_right _ _) hvs_le) (sq_nonneg _), hhf0⟩
    rcases hv_all with ⟨hv00_0, hv01_0, hv10_0, hhf_0⟩
    have hzero : ∀ α ∈ lpDirectionSphere ⊤ 1,
        gridStep N * f x * Real.sqrt (α 0 * α 1) +
          Real.sqrt ((gridStep N * f x) ^ 2 * (α 0 * α 1) +
            (quadSqrtInterp linCellInterp N x α u) ^ 2) = 0 := fun α hα ↦ by
      rw [quadSqrtInterp_linCell_sq le_top N x hα u, linCellInterp_apply]
      change hfVal * Real.sqrt (α 0 * α 1) + Real.sqrt (hfVal ^ 2 * (α 0 * α 1) +
        ((α 0 + α 1 - 1) * v00 + (1 - α 0) * v10 + (1 - α 1) * v01)) = 0
      rw [hv00_0, hv01_0, hv10_0, hhf_0]; simp
    have hrhs0 := duSqSchemeRhs_eq_zero_of_term_eq_zero le_top N hzero
    have hzero_opt := hzero _ hmem
    refine ⟨?_, ?_, hmem, ?_⟩
    · rw [hrhs0, hV0]; norm_num
    · rw [hrhs0, hV0, Real.sqrt_zero]
    · rw [show Real.sqrt V = 0 by rw [hV0, Real.sqrt_zero]]
      exact hzero_opt
  · have hV : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    have hdu := duSchemeRhs_linCell_lpTop hN (x := x) (f := fun z ↦ 2 * Real.sqrt V * f z)
      (u := fun z ↦ (u z) ^ 2) (by positivity)
    have hmul_eq : gridStep N * (2 * Real.sqrt V * f x) = 2 * Real.sqrt V * hfVal := by
      dsimp [hfVal]; ring
    have hdu_val : duSchemeRhs (lpDirectionSphere ⊤ 1) (fun z ↦ 2 * Real.sqrt V * f z)
        linCellInterp N x (fun z ↦ (u z) ^ 2) = V := by
      rw [hdu.1]; change uInfStepVal v00 v01 v10 (gridStep N * (2 * Real.sqrt V * f x)) = V
      rw [hmul_eq]
      exact uInfStepVal_vInfStepVal_eq (sq_nonneg _) (sq_nonneg _) (mul_nonneg hh.le hf)
    have hrhs := duSqSchemeRhs_eq_sqrt_of_duSchemeRhs le_top hN hf hV hdu_val
    have hatt : linCellInterp N x (vInfAlphaOpt v00 v01 v10 V hfVal) (fun z ↦ (u z) ^ 2) +
        gridStep N * (2 * Real.sqrt V * f x) *
          Real.sqrt (vInfAlphaOpt v00 v01 v10 V hfVal 0 * vInfAlphaOpt v00 v01 v10 V hfVal 1) =
        V := by
      rw [vInfAlphaOpt_eq_uInfAlphaOpt, ← hmul_eq]
      have h3 := hdu.2.2.1
      change linCellInterp N x (uInfAlphaOpt v00 v01 v10 (gridStep N * (2 * Real.sqrt V * f x)))
        (fun z ↦ (u z) ^ 2) + gridStep N * (2 * Real.sqrt V * f x) * _ =
        uInfStepVal v00 v01 v10 (gridStep N * (2 * Real.sqrt V * f x)) at h3
      rw [h3, hmul_eq]
      exact uInfStepVal_vInfStepVal_eq (sq_nonneg _) (sq_nonneg _) (mul_nonneg hh.le hf)
    exact ⟨by rw [hrhs, Real.sq_sqrt hV.le], hrhs, hmem,
      duSq_term_eq_sqrt_of_du_eq le_top N hmem hV hatt⟩

/-- Repaired $D(u^2)$ residual equation `(eq:vinf)` for $u(x) > 0$, restoring the factor $2 u(x)$
on the boundary branch and the overall sign. -/
theorem duSqSchemeOp_quadLinCell_lpTop {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)}
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : 0 < u x) (hf : 0 ≤ f x) :
    let v00 := (u (x - vec2 (gridStep N) (gridStep N))) ^ 2
    let v01 := (u (x - vec2 (gridStep N) 0)) ^ 2
    let v10 := (u (x - vec2 0 (gridStep N))) ^ 2
    let v11 := (u x) ^ 2
    let hfVal := gridStep N * f x
    let vstar := max v01 v10
    2 * gridStep N * u x *
        duSqSchemeOp (lpDirectionSphere ⊤ 1) f (quadSqrtInterp linCellInterp) N x (u x) u =
      (if vstar - v00 > u x * hfVal then vstar + v11 * hfVal ^ 2 / (vstar - v00)
       else v00 + 2 * u x * hfVal) - v11 := by
  intro v00 v01 v10 v11 hfVal vstar
  have hop := duSqSchemeOp_mul_gridStep_eq le_top f hN x hu u
  have hdu := (duSchemeRhs_linCell_lpTop hN (x := x) (f := fun z ↦ 2 * u x * f z)
    (u := fun z ↦ (u z) ^ 2) (by positivity)).1
  rw [hdu, uInfStepVal_def] at hop
  change 2 * u x * gridStep N * _ = _ at hop
  have hcond : (2 * (vstar - v00) > |gridStep N * (2 * u x * f x)|) ↔
      (vstar - v00 > u x * hfVal) := by
    rw [abs_of_nonneg (mul_nonneg (gridStep_nonneg N) (by positivity))]
    dsimp [hfVal]; constructor <;> intro h <;> linarith
  have hbr : (if 2 * (vstar - v00) > |gridStep N * (2 * u x * f x)| then
      vstar + (gridStep N * (2 * u x * f x)) ^ 2 / (4 * (vstar - v00))
      else v00 + gridStep N * (2 * u x * f x)) =
      (if vstar - v00 > u x * hfVal then vstar + v11 * hfVal ^ 2 / (vstar - v00)
       else v00 + 2 * u x * hfVal) := by
    split_ifs with h1 h2 h3
    · have hD : 0 < vstar - v00 := by linarith [abs_nonneg (gridStep N * (2 * u x * f x))]
      rw [show (gridStep N * (2 * u x * f x)) ^ 2 / (4 * (vstar - v00)) =
        v11 * hfVal ^ 2 / (vstar - v00) by dsimp [v11, hfVal]; field_simp [hD.ne']; ring]
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h3) h1
    · dsimp [hfVal]; ring
  rw [← hbr]; linarith

/-- Paper's $V_\infty$ step formula in `(eq:vinf)` with unsquared `hf` in the branch condition
and `u00 + hf` on the boundary branch. -/
def vInfStepValPaper (u00 v00 v01 v10 hf : ℝ) : ℝ :=
  let vstar := max v01 v10
  if (vstar - v00) * (vstar - v00 - hf ^ 2) > vstar * hf then
    vstar * (vstar - v00) / (vstar - v00 - hf ^ 2)
  else
    u00 + hf

/-- Definitional unfolding of `vInfStepValPaper`. -/
theorem vInfStepValPaper_def (u00 v00 v01 v10 hf : ℝ) :
    vInfStepValPaper u00 v00 v01 v10 hf =
      let vstar := max v01 v10
      if (vstar - v00) * (vstar - v00 - hf ^ 2) > vstar * hf then
        vstar * (vstar - v00) / (vstar - v00 - hf ^ 2)
      else
        u00 + hf := by rfl

/-- Erratum witness for the branch condition in `(eq:vinf)`: at $(u_0^0, u_0^1, u_1^0, hf) =
(2, 5/2, 5/2, 7/10)$, the paper's `> vstar * hf` selects the boundary branch $27/10$, whereas
`(duSqSchemeRhs ...)^2 = 5625/704`. -/
theorem vInfStepValPaper_cond_erratum :
    let x := vec2 (1 : ℝ) 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 7 / 10
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 2 + 1 / 2 * (z 0 + z 1) - 1 / 2 * z 0 * z 1
    vInfStepValPaper 2 4 (25 / 4) (25 / 4) (7 / 10) = 27 / 10 ∧
    (duSqSchemeRhs (lpDirectionSphere ⊤ 1) f (quadSqrtInterp linCellInterp) 1 x u) ^ 2 =
      5625 / 704 := by
  intro x f u
  have hu00 : u (x - vec2 (gridStep 1) (gridStep 1)) = 2 := by simp [u, x, gridStep_def]
  have hu01 : u (x - vec2 (gridStep 1) 0) = 5 / 2 := by simp [u, x, gridStep_def]; norm_num
  have hu10 : u (x - vec2 0 (gridStep 1)) = 5 / 2 := by simp [u, x, gridStep_def]; norm_num
  have hpap : vInfStepValPaper 2 4 (25 / 4) (25 / 4) (7 / 10) = 27 / 10 := by
    rw [vInfStepValPaper_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]; norm_num
  have hrhs := (duSqSchemeRhs_quadLinCell_lpTop (N := 1) le_rfl (x := x) (f := f) (u := u)
    (by norm_num [f])).1
  rw [hu00, hu01, hu10] at hrhs
  simp only [gridStep_def, Nat.cast_one, div_one, one_mul, f] at hrhs
  have hval : vInfStepVal (2 ^ 2) ((5 / 2) ^ 2) ((5 / 2) ^ 2) (7 / 10) = 5625 / 704 := by
    rw [vInfStepVal_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (And.intro (by norm_num) (by norm_num)) h]; norm_num
  exact ⟨hpap, hrhs.trans hval⟩

/-- Erratum witness for the boundary branch and residual formula in `(eq:vinf)`: at
$(u_0^0, u_0^1, u_1^0, u_1^1, hf) = (1, 1, 1, 1, 1)$, the paper gives $v_1^1 = 2$ and residual
`-1`, whereas `(duSqSchemeRhs ...)^2 = (1 + √2)^2` and `2 * h * u * duSqSchemeOp = 2` (so even
with reversed residual sign `-2 ≠ -1`). -/
theorem vInfStepValPaper_boundary_erratum :
    let x := vec2 (1 : ℝ) 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let papRes := (u x) ^ 2 - ((u (x - vec2 (gridStep 1) (gridStep 1))) ^ 2 + gridStep 1 * f x)
    let op := 2 * gridStep 1 * u x *
      duSqSchemeOp (lpDirectionSphere ⊤ 1) f (quadSqrtInterp linCellInterp) 1 x (u x) u
    vInfStepValPaper 1 1 1 1 1 = 2 ∧
    (duSqSchemeRhs (lpDirectionSphere ⊤ 1) f (quadSqrtInterp linCellInterp) 1 x u) ^ 2 =
      (1 + Real.sqrt 2) ^ 2 ∧
    papRes ≠ op ∧ papRes ≠ -op ∧ op = 2 := by
  intro x f u papRes op
  have hpap : vInfStepValPaper 1 1 1 1 1 = 2 := by
    rw [vInfStepValPaper_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]; norm_num
  have hrhs := (duSqSchemeRhs_quadLinCell_lpTop (N := 1) le_rfl (x := x) (f := f) (u := u)
    (by norm_num [f])).1
  have hop := duSqSchemeOp_quadLinCell_lpTop (N := 1) le_rfl (x := x) (f := f) (u := u)
    (by norm_num [u]) (by norm_num [f])
  simp only [gridStep_def, Nat.cast_one, div_one, one_mul, f, u] at hrhs hop
  rw [vInfStepVal_def] at hrhs; dsimp only at hrhs
  rw [ite_eq_right_iff.mpr fun h ↦ by simp only [one_pow, max_self, sub_self] at h; norm_num at h]
    at hrhs
  norm_num at hrhs hop
  have hpapRes : papRes = -1 := by
    dsimp [papRes, u, f]; simp only [gridStep_def, Nat.cast_one, div_one]; norm_num
  have hop2 : op = 2 := by
    dsimp [op, u]; simp only [gridStep_def, Nat.cast_one, div_one]; rw [hop]; norm_num
  rw [hpapRes, hop2]; exact ⟨hpap, hrhs, by norm_num, by norm_num, rfl⟩

/-- Paper's candidate optimal direction in `(eq:vinf)` omitting the square on the ratio. -/
def vInfAlphaPaper (v00 v01 v10 v11 hf : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if v01 ≥ v10 ∧ v01 - v00 > Real.sqrt v11 * |hf| then
    vec2 1 (Real.sqrt v11 * hf / (v01 - v00))
  else if v10 > v01 ∧ v10 - v00 > Real.sqrt v11 * |hf| then
    vec2 (Real.sqrt v11 * hf / (v10 - v00)) 1
  else
    vec2 1 1

/-- Definitional unfolding of `vInfAlphaPaper`. -/
theorem vInfAlphaPaper_def (v00 v01 v10 v11 hf : ℝ) :
    vInfAlphaPaper v00 v01 v10 v11 hf =
      if v01 ≥ v10 ∧ v01 - v00 > Real.sqrt v11 * |hf| then
        vec2 1 (Real.sqrt v11 * hf / (v01 - v00))
      else if v10 > v01 ∧ v10 - v00 > Real.sqrt v11 * |hf| then
        vec2 (Real.sqrt v11 * hf / (v10 - v00)) 1
      else
        vec2 1 1 := by rfl

/-- Erratum witness for `α*` in `(eq:vinf)`: at $(u_0^0, u_0^1, u_1^0, hf) = (0, 5, 0, 3)$
($v_1^1 = 625/16$), `vInfAlphaPaper` gives $(1, 3/4) \in A_\infty(1)$, strictly suboptimal for
`duSqSchemeRhs`. -/
theorem vInfAlphaPaper_not_optimal :
    let x := vec2 (1 : ℝ) 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 3
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 5 * (1 - z 0) * z 1
    let α := vInfAlphaPaper 0 25 0 (625 / 16) 3
    α ∈ lpDirectionSphere ⊤ 1 ∧
    gridStep 1 * f x * Real.sqrt (α 0 * α 1) +
      Real.sqrt ((gridStep 1 * f x) ^ 2 * (α 0 * α 1) +
        (quadSqrtInterp linCellInterp 1 x α u) ^ 2) <
      duSqSchemeRhs (lpDirectionSphere ⊤ 1) f (quadSqrtInterp linCellInterp) 1 x u := by
  intro x f u α
  have hu00 : u (x - vec2 (gridStep 1) (gridStep 1)) = 0 := by simp [u, x, gridStep_def]
  have hu01 : u (x - vec2 (gridStep 1) 0) = 5 := by simp [u, x, gridStep_def]
  have hu10 : u (x - vec2 0 (gridStep 1)) = 0 := by simp [u, x, gridStep_def]
  have hα_eq : α = vec2 1 (3 / 4) := by
    have hsr : Real.sqrt (625 / 16 : ℝ) = 25 / 4 := by
      rw [show (625 / 16 : ℝ) = (25 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp [α]; rw [vInfAlphaPaper_def, hsr, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (And.intro (by norm_num) (by norm_num)) h]
    ext i; fin_cases i
    · simp
    · simp; norm_num
  have hmem : α ∈ lpDirectionSphere ⊤ 1 := by rw [hα_eq, mem_lpDirectionSphere_top_iff]; norm_num
  have hrhs := (duSqSchemeRhs_quadLinCell_lpTop (N := 1) le_rfl (x := x) (f := f) (u := u)
    (by norm_num [f])).2.1
  rw [hu00, hu01, hu10] at hrhs
  simp only [gridStep_def, Nat.cast_one, div_one, one_mul, f] at hrhs
  have hV : vInfStepVal (0 ^ 2) (5 ^ 2) (0 ^ 2) 3 = 625 / 16 := by
    rw [vInfStepVal_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (And.intro (by norm_num) (by norm_num)) h]; norm_num
  rw [hV, show (625 / 16 : ℝ) = (25 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hrhs
  refine ⟨hmem, ?_⟩; rw [hrhs]
  have hsq : (quadSqrtInterp linCellInterp 1 x α u) ^ 2 = 25 / 4 := by
    rw [quadSqrtInterp_linCell_sq le_top 1 x hmem (fun z ↦ u z), linCellInterp_apply]
    dsimp only; rw [hu00, hu01, hu10, hα_eq]; simp; norm_num
  have hprod_sq : (gridStep 1 * f x * Real.sqrt (α 0 * α 1)) ^ 2 =
      (gridStep 1 * f x) ^ 2 * (α 0 * α 1) := by
    rw [mul_pow, Real.sq_sqrt (by rw [hα_eq]; simp; norm_num)]
  rw [← hprod_sq, hsq]
  refine (quad_rhs_lt_iff_of_pos (by norm_num) (by norm_num)).mpr ?_
  have hs_lt : Real.sqrt (α 0 * α 1) < 7 / 8 := by
    rw [hα_eq]; simp only [vec2_zero_apply, vec2_one_apply]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  simp only [gridStep_def, Nat.cast_one, div_one, one_mul, f]; nlinarith

end Papers.arxiv_2103_16537
