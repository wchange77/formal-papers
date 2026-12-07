module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Li, "Guaranteed Fast Implementation of
   the Split Covariance Intersection Filter: Nested Newton Method Thanks to the Fourth-Order
   Convexity of w-Optimization", arXiv:2606.09505 (v1), https://arxiv.org/abs/2606.09505v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_09505.FourthOrderConvexity
public import Papers.arxiv_2606_09505.NestedNewton
public import Papers.arxiv_2606_09505.NestedNewtonConvergence
public import Papers.arxiv_2606_09505.ProblemSetup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Papers.arxiv_2606_09505.MatrixCalculus
import Papers.arxiv_2606_09505.VariableTransformations

/-!
# Guaranteed Fast Split CIF $w$-Optimization via the Nested Newton Method

Formalization of Subsection 4.3 (`Discussion`, substituting `\ln \det P(w)` into the Nested Newton
iteration `\label{eq:nested_newton}` on any bracketing subinterval `[w_a, w_b] ⊂ (0, 1)`) and
global optimality on `(0, 1)` of Hao Li, *"Guaranteed Fast Implementation of the Split Covariance
Intersection Filter: Nested Newton Method Thanks to the Fourth-Order Convexity of
$w$-Optimization"*, `arXiv:2606.09505v1`.

## Main declarations

* Smoothness and global convexity of `splitCovLogDet` on `(0, 1)`:
  `contDiffAt_splitCovLogDet`, `contDiffOn_splitCovLogDet`, `convexOn_splitCovLogDet`, and
  `isMinOn_splitCovLogDet_and_det_of_deriv_eq_zero`.
* Guaranteed Nested Newton bracketing, convergence, and a posteriori accuracy bounds for Split
  CIF $w$-optimization (Subsection 4.3):
  `splitCov_nestedNewtonIter_nested`, `tendsto_splitCov_nestedNewtonIter_globalMin`, and
  `SplitCovariance.tendsto_nestedNewtonIter_globalMin`.
* Non-trivial intended-domain witness on `sampleSplitCovariance : SplitCovariance (Fin 2)`:
  `sampleSplitCovariance_second_and_fourth_order_convex`.

## Source correspondence

* `LI_Hao_EFISCIF.tex` (Subsection 4.3 & Section 2):
  * `\label{eq:wopt_org}` & `\label{eq:wopt}`: `isMinOn_splitCovLogDet_and_det_of_deriv_eq_zero`.
  * Subsection 4.3 (`Discussion`, substituting `\ln \det P(w)` into `\label{eq:nested_newton}`):
    `splitCov_nestedNewtonIter_nested`, `tendsto_splitCov_nestedNewtonIter_globalMin`,
    `SplitCovariance.tendsto_nestedNewtonIter_globalMin`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_09505

open Filter Matrix Topology

/-! ### Smoothness and Global Convexity of the Split CIF Objective on `(0, 1)` -/

section SmoothnessAndGlobalConvexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eqOn_splitCovLogDet
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef) :
    Set.EqOn (splitCovLogDet P₁d P₁i P₂d P₂i)
      (fun t ↦ Real.log (splitCovPrimary P₁d P₁i t).det +
        Real.log (splitCovSecondary P₂d P₂i t).det -
        Real.log (splitCovSum P₁d P₁i P₂d P₂i t).det)
      (Set.Ioo (0 : ℝ) 1) := by
  intro t ht
  rw [splitCovLogDet_eq_log_det, splitCovFused_def]
  exact log_det_fusedMatrix_eq (h₁ t ht) (h₂ t ht)

/-- Smoothness (`ContDiffAt ℝ n`) of `splitCovLogDet P₁d P₁i P₂d P₂i` at every `w ∈ (0, 1)`. -/
theorem contDiffAt_splitCovLogDet {n : WithTop ℕ∞}
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef) :
    ContDiffAt ℝ n (splitCovLogDet P₁d P₁i P₂d P₂i) w := by
  have hc₁ : ContDiffAt ℝ n (fun t ↦ Real.log (splitCovPrimary P₁d P₁i t).det) w :=
    contDiffAt_log_det (contDiffAt_splitCovPrimary P₁d P₁i hw.1.ne') (h₁ w hw)
  have hc₂ : ContDiffAt ℝ n (fun t ↦ Real.log (splitCovSecondary P₂d P₂i t).det) w :=
    contDiffAt_log_det (contDiffAt_splitCovSecondary P₂d P₂i hw.2.ne) (h₂ w hw)
  have hc₃ : ContDiffAt ℝ n (fun t ↦ Real.log (splitCovSum P₁d P₁i P₂d P₂i t).det) w :=
    contDiffAt_log_det (contDiffAt_splitCovSum P₁d P₁i P₂d P₂i hw) ((h₁ w hw).add (h₂ w hw))
  exact ((hc₁.add hc₂).sub hc₃).congr_of_eventuallyEq
    ((eqOn_splitCovLogDet h₁ h₂).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hw))

/-- Smoothness (`ContDiffOn ℝ n`) of `splitCovLogDet P₁d P₁i P₂d P₂i` on `(0, 1)`. -/
theorem contDiffOn_splitCovLogDet {n : WithTop ℕ∞}
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef) :
    ContDiffOn ℝ n (splitCovLogDet P₁d P₁i P₂d P₂i) (Set.Ioo (0 : ℝ) 1) :=
  fun _ hw ↦ (contDiffAt_splitCovLogDet hw h₁ h₂).contDiffWithinAt

/-- Global convexity of `splitCovLogDet P₁d P₁i P₂d P₂i` on `(0, 1)` deduced from its
unconditional second-order convexity (`eq:convexC2`). -/
theorem convexOn_splitCovLogDet
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef)
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef) :
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (splitCovLogDet P₁d P₁i P₂d P₂i) :=
  convexOn_of_isSecondOrderConvexOn (convex_Ioo 0 1)
    (fun t ht ↦ ((contDiffAt_splitCovLogDet (n := 1) ht h₁ h₂).differentiableAt
      one_ne_zero).differentiableWithinAt)
    (fun t ht ↦ (((contDiffAt_splitCovLogDet (n := 2) ht h₁ h₂).derivWithin
      (by norm_cast)).differentiableAt one_ne_zero).differentiableWithinAt)
    (isSecondOrderConvexOn_splitCovLogDet h₁d h₁i h₂d h₂i h₁ h₂)

private lemma monotoneOn_deriv_splitCovLogDet
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef)
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef) :
    MonotoneOn (deriv (splitCovLogDet P₁d P₁i P₂d P₂i)) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hsub : Set.Icc x y ⊆ Set.Ioo (0 : ℝ) 1 := Set.Icc_subset_Ioo hx.1 hy.2
  exact monotoneOn_deriv_of_isSecondOrderConvexOn
    (fun t ht ↦ contDiffAt_splitCovLogDet (hsub ht) h₁ h₂)
    (IsOrderConvexOn.mono (isSecondOrderConvexOn_splitCovLogDet h₁d h₁i h₂d h₂i h₁ h₂) hsub)
    ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

/-- First-order global optimality on `(0, 1)` for both `splitCovLogDet` (`eq:wopt`) and
`splitCovDet` (`eq:wopt_org`): any interior stationary point `wStar ∈ (0, 1)` with
`deriv (splitCovLogDet ...) wStar = 0` is a global minimizer on `(0, 1)`. -/
theorem isMinOn_splitCovLogDet_and_det_of_deriv_eq_zero
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {wStar : ℝ}
    (hwStar : wStar ∈ Set.Ioo (0 : ℝ) 1)
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef)
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef)
    (hroot : deriv (splitCovLogDet P₁d P₁i P₂d P₂i) wStar = 0) :
    IsMinOn (splitCovLogDet P₁d P₁i P₂d P₂i) (Set.Ioo (0 : ℝ) 1) wStar ∧
    IsMinOn (splitCovDet P₁d P₁i P₂d P₂i) (Set.Ioo (0 : ℝ) 1) wStar := by
  let f := splitCovLogDet P₁d P₁i P₂d P₂i
  have hmono_d : MonotoneOn (deriv f) (Set.Ioo (0 : ℝ) 1) :=
    monotoneOn_deriv_splitCovLogDet h₁d h₁i h₂d h₂i h₁ h₂
  have hmin_logDet : IsMinOn f (Set.Ioo (0 : ℝ) 1) wStar := by
    intro w hw
    rcases le_total w wStar with hle | hge
    · have hsub : Set.Icc w wStar ⊆ Set.Ioo (0 : ℝ) 1 :=
        Set.Icc_subset_Ioo hw.1 hwStar.2
      have hanti : AntitoneOn f (Set.Icc w wStar) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc w wStar)
          (fun t ht ↦ (contDiffAt_splitCovLogDet (n := 1) (hsub ht)
            h₁ h₂).continuousAt.continuousWithinAt)
          (fun t ht ↦ ((contDiffAt_splitCovLogDet (n := 1) (hsub (interior_subset ht))
            h₁ h₂).differentiableAt one_ne_zero).differentiableWithinAt)
          (fun t ht ↦ ?_)
        have ht_le : deriv f t ≤ deriv f wStar :=
          hmono_d (hsub (interior_subset ht)) hwStar (interior_subset ht).2
        linarith
      exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    · have hsub : Set.Icc wStar w ⊆ Set.Ioo (0 : ℝ) 1 :=
        Set.Icc_subset_Ioo hwStar.1 hw.2
      have hmono : MonotoneOn f (Set.Icc wStar w) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc wStar w)
          (fun t ht ↦ (contDiffAt_splitCovLogDet (n := 1) (hsub ht)
            h₁ h₂).continuousAt.continuousWithinAt)
          (fun t ht ↦ ((contDiffAt_splitCovLogDet (n := 1) (hsub (interior_subset ht))
            h₁ h₂).differentiableAt one_ne_zero).differentiableWithinAt)
          (fun t ht ↦ ?_)
        have ht_ge : deriv f wStar ≤ deriv f t :=
          hmono_d hwStar (hsub (interior_subset ht)) (interior_subset ht).1
        linarith
      exact hmono ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
  exact ⟨hmin_logDet, (isMinOn_splitCovDet_iff_logDet hwStar h₁ h₂).mpr hmin_logDet⟩

end SmoothnessAndGlobalConvexity

/-! ### Nested Newton Method Applied to Split CIF $w$-Optimization (Subsection 4.3) -/

section SplitCIFNestedNewton

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Guaranteed nestedness, global optimality certification, and a posteriori width bounds when
applying the Nested Newton iteration (`eq:nested_newton`) to `splitCovLogDet` on any bracketing
subinterval `[w_a, w_b] ⊂ (0, 1)` (`Subsection 4.3`). -/
theorem splitCov_nestedNewtonIter_nested
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w_a w_b : ℝ}
    (hwa : 0 < w_a) (hwab : w_a < w_b) (hwb : w_b < 1)
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef)
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef)
    (ha0 : deriv (splitCovLogDet P₁d P₁i P₂d P₂i) w_a < 0)
    (hb0 : 0 < deriv (splitCovLogDet P₁d P₁i P₂d P₂i) w_b) (m : ℕ) :
    let f := splitCovLogDet P₁d P₁i P₂d P₂i
    let a_m := (nestedNewtonIter f (w_a, w_b) m).1
    let b_m := (nestedNewtonIter f (w_a, w_b) m).2
    Set.Icc a_m b_m ⊆ Set.Icc w_a w_b ∧
    Set.Icc a_m b_m ⊆ Set.Ioo (0 : ℝ) 1 ∧
    ∀ wStar ∈ Set.Icc w_a w_b, deriv f wStar = 0 →
      wStar ∈ Set.Icc a_m b_m ∧
      |a_m - wStar| ≤ b_m - a_m ∧
      |b_m - wStar| ≤ b_m - a_m ∧
      IsMinOn f (Set.Ioo (0 : ℝ) 1) wStar ∧
      IsMinOn (splitCovDet P₁d P₁i P₂d P₂i) (Set.Ioo (0 : ℝ) 1) wStar := by
  intro f a_m b_m
  have hsub : Set.Icc w_a w_b ⊆ Set.Ioo (0 : ℝ) 1 := Set.Icc_subset_Ioo hwa hwb
  have hC4 : ∀ t ∈ Set.Icc w_a w_b, ContDiffAt ℝ 4 f t :=
    fun t ht ↦ contDiffAt_splitCovLogDet (hsub ht) h₁ h₂
  have h2 : IsSecondOrderConvexOn f (Set.Icc w_a w_b) :=
    IsOrderConvexOn.mono (isSecondOrderConvexOn_splitCovLogDet h₁d h₁i h₂d h₂i h₁ h₂) hsub
  have h4 : IsFourthOrderConvexOn f (Set.Icc w_a w_b) :=
    IsOrderConvexOn.mono (isFourthOrderConvexOn_splitCovLogDet h₁d h₁i h₂d h₂i h₁ h₂) hsub
  have hnest := nestedNewtonIter_nested hwab ha0 hb0 hC4 h2 h4 m
  have herr := abs_sub_root_le_width hwab ha0 hb0 hC4 h2 h4 m
  have hIcc_sub : Set.Icc a_m b_m ⊆ Set.Icc w_a w_b :=
    fun t ht ↦ ⟨hnest.1.trans ht.1, ht.2.trans hnest.2.2.2.1⟩
  refine ⟨hIcc_sub, hIcc_sub.trans hsub, fun wStar hwStar hroot ↦ ?_⟩
  obtain ⟨hmin_log, hmin_det⟩ :=
    isMinOn_splitCovLogDet_and_det_of_deriv_eq_zero (hsub hwStar) h₁d h₁i h₂d h₂i h₁ h₂ hroot
  obtain ⟨he1, he2⟩ := herr wStar hwStar hroot
  exact ⟨hnest.2.2.2.2.2.2 wStar hwStar hroot, he1, he2, hmin_log, hmin_det⟩

/-- Guaranteed convergence of the Nested Newton method for the Split CIF $w$-optimization
problem (`Subsection 4.3`): when `d²/dw² ln det P(w) > 0` on `(w_a, w_b) ⊂ (0, 1)` and
`d/dw ln det P(w_a) < 0 < d/dw ln det P(w_b)`, both Nested Newton endpoint sequences converge to
the unique global minimizer `wStar ∈ (w_a, w_b)` of `ln det P(w)` (`eq:wopt`) and `det P(w)`
(`eq:wopt_org`) on `(0, 1)`. -/
theorem tendsto_splitCov_nestedNewtonIter_globalMin
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w_a w_b : ℝ}
    (hwa : 0 < w_a) (hwab : w_a < w_b) (hwb : w_b < 1)
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef)
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef)
    (ha0 : deriv (splitCovLogDet P₁d P₁i P₂d P₂i) w_a < 0)
    (hb0 : 0 < deriv (splitCovLogDet P₁d P₁i P₂d P₂i) w_b)
    (hpos2 : ∀ t ∈ Set.Ioo w_a w_b,
      0 < iteratedDeriv 2 (splitCovLogDet P₁d P₁i P₂d P₂i) t) :
    let f := splitCovLogDet P₁d P₁i P₂d P₂i
    ∃ wStar ∈ Set.Ioo w_a w_b,
      IsMinOn f (Set.Ioo (0 : ℝ) 1) wStar ∧
      IsMinOn (splitCovDet P₁d P₁i P₂d P₂i) (Set.Ioo (0 : ℝ) 1) wStar ∧
      (∀ w ∈ Set.Ioo (0 : ℝ) 1, IsMinOn f (Set.Ioo (0 : ℝ) 1) w → w = wStar) ∧
      Tendsto (fun m ↦ (nestedNewtonIter f (w_a, w_b) m).1) atTop (𝓝 wStar) ∧
      Tendsto (fun m ↦ (nestedNewtonIter f (w_a, w_b) m).2) atTop (𝓝 wStar) := by
  intro f
  have hsub : Set.Icc w_a w_b ⊆ Set.Ioo (0 : ℝ) 1 := Set.Icc_subset_Ioo hwa hwb
  have hC4 : ∀ t ∈ Set.Icc w_a w_b, ContDiffAt ℝ 4 f t :=
    fun t ht ↦ contDiffAt_splitCovLogDet (hsub ht) h₁ h₂
  have h2 : IsSecondOrderConvexOn f (Set.Icc w_a w_b) :=
    IsOrderConvexOn.mono (isSecondOrderConvexOn_splitCovLogDet h₁d h₁i h₂d h₂i h₁ h₂) hsub
  have h4 : IsFourthOrderConvexOn f (Set.Icc w_a w_b) :=
    IsOrderConvexOn.mono (isFourthOrderConvexOn_splitCovLogDet h₁d h₁i h₂d h₂i h₁ h₂) hsub
  obtain ⟨wStar, hwStar, hmin_icc, huniq_icc, htend_a, htend_b⟩ :=
    tendsto_nestedNewtonIter_eq_of_pos_second_deriv hwab ha0 hb0 hC4 h2 h4 hpos2
  have hroot : deriv f wStar = 0 :=
    (hmin_icc.isLocalMin (Icc_mem_nhds hwStar.1 hwStar.2)).deriv_eq_zero
  obtain ⟨hmin_log, hmin_det⟩ :=
    isMinOn_splitCovLogDet_and_det_of_deriv_eq_zero
      (hsub (Set.Ioo_subset_Icc_self hwStar)) h₁d h₁i h₂d h₂i h₁ h₂ hroot
  refine ⟨wStar, hwStar, hmin_log, hmin_det, fun w hw hminw ↦ ?_, htend_a, htend_b⟩
  have hroot_w : deriv f w = 0 :=
    (hminw.isLocalMin (isOpen_Ioo.mem_nhds hw)).deriv_eq_zero
  have hmono_d : MonotoneOn (deriv f) (Set.Ioo (0 : ℝ) 1) :=
    monotoneOn_deriv_splitCovLogDet h₁d h₁i h₂d h₂i h₁ h₂
  have hw_icc : w ∈ Set.Icc w_a w_b := by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hle := hmono_d hw ⟨hwa, hwab.trans hwb⟩ hlt.le
      linarith
    · by_contra hgt
      push Not at hgt
      have hge := hmono_d ⟨hwa.trans hwab, hwb⟩ hw hgt.le
      linarith
  exact huniq_icc w hw_icc (fun t ht ↦ hminw (hsub ht))

/-- Dot-notation Nested Newton convergence theorem on `SplitCovariance`. -/
theorem SplitCovariance.tendsto_nestedNewtonIter_globalMin (C : SplitCovariance ι)
    {w_a w_b : ℝ} (hwa : 0 < w_a) (hwab : w_a < w_b) (hwb : w_b < 1)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (C.primary t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (C.secondary t).PosDef)
    (ha0 : deriv C.logDet w_a < 0) (hb0 : 0 < deriv C.logDet w_b)
    (hpos2 : ∀ t ∈ Set.Ioo w_a w_b, 0 < iteratedDeriv 2 C.logDet t) :
    ∃ wStar ∈ Set.Ioo w_a w_b,
      IsMinOn C.logDet (Set.Ioo (0 : ℝ) 1) wStar ∧
      IsMinOn C.det (Set.Ioo (0 : ℝ) 1) wStar ∧
      (∀ w ∈ Set.Ioo (0 : ℝ) 1, IsMinOn C.logDet (Set.Ioo (0 : ℝ) 1) w → w = wStar) ∧
      Tendsto (fun m ↦ (nestedNewtonIter C.logDet (w_a, w_b) m).1) atTop (𝓝 wStar) ∧
      Tendsto (fun m ↦ (nestedNewtonIter C.logDet (w_a, w_b) m).2) atTop (𝓝 wStar) :=
  tendsto_splitCov_nestedNewtonIter_globalMin hwa hwab hwb
    C.posSemidef₁d C.posSemidef₁i C.posSemidef₂d C.posSemidef₂i h₁ h₂ ha0 hb0 hpos2

end SplitCIFNestedNewton

/-! ### Non-Vacuous Instantiation on `sampleSplitCovariance` -/

section ConcreteWitness

/-- Non-vacuous intended-domain witness: `sampleSplitCovariance : SplitCovariance (Fin 2)` has
positive definite `primary` and `secondary` covariances on `(0, 1)`, and its log-determinant
objective satisfies second-order convexity, fourth-order convexity, and standard convexity on
`(0, 1)`. -/
theorem sampleSplitCovariance_second_and_fourth_order_convex :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, (sampleSplitCovariance.primary t).PosDef) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, (sampleSplitCovariance.secondary t).PosDef) ∧
    IsSecondOrderConvexOn sampleSplitCovariance.logDet (Set.Ioo (0 : ℝ) 1) ∧
    IsFourthOrderConvexOn sampleSplitCovariance.logDet (Set.Ioo (0 : ℝ) 1) ∧
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) sampleSplitCovariance.logDet := by
  have h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (sampleSplitCovariance.primary t).PosDef :=
    fun _ ht ↦ sampleSplitCovariance.posDef_primary_of_indep Matrix.PosDef.one ht
  have h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (sampleSplitCovariance.secondary t).PosDef :=
    fun _ ht ↦ sampleSplitCovariance.posDef_secondary_of_indep Matrix.PosDef.one ht
  exact ⟨h₁, h₂,
    sampleSplitCovariance.isSecondOrderConvexOn_logDet h₁ h₂,
    sampleSplitCovariance.isFourthOrderConvexOn_logDet h₁ h₂,
    convexOn_splitCovLogDet sampleSplitCovariance.posSemidef₁d sampleSplitCovariance.posSemidef₁i
      sampleSplitCovariance.posSemidef₂d sampleSplitCovariance.posSemidef₂i h₁ h₂⟩

end ConcreteWitness

end Papers.arxiv_2606_09505
