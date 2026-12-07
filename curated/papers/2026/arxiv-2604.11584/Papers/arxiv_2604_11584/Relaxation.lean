module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Meng, Andrés Gómez, Rahul Mazumder,
   "Computation of Least Trimmed Squares: A Branch-and-Bound framework with Hyperplane
   Arrangement Enhancements", arXiv:2604.11584 (v1), https://arxiv.org/abs/2604.11584. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2604_11584.ConvexHull

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Projected Perspective Relaxation and Complementarity

This module formalizes the projected $\beta$-space relaxation $f_R(\beta; \ell^\pm, u^\pm)$, the
separable 1D subproblem $\phi(r; \ell^-, \ell^+, u^-, u^+, d)$, its joint convexity under
$\widetilde{\Sigma}_d \succeq 0$, and its strict-complementarity lemma for penalized Least Trimmed
Squares (LTS) regression under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_11584.phi1D`, `Papers.arxiv_2604_11584.fR`,
  `Papers.arxiv_2604_11584.prop_fR_separable`,
  `Papers.arxiv_2604_11584.convexOn_fR_of_posSemidef`,
  `Papers.arxiv_2604_11584.convexOn_fR_minEigWeight`: $\beta$-space projection
  $f_R(\beta; \ell^\pm, u^\pm)$, its separability, convexity whenever $\widetilde{\Sigma}_d \succeq
  0$, and strong convexity under the minimum eigenvalue diagonal weight `minEigWeight`.
* `Papers.arxiv_2604_11584.lem_complementarity`,
  `Papers.arxiv_2604_11584.lem_complementarity_relax_at_beta`,
  `Papers.arxiv_2604_11584.lem_complementarity_relax`: strict-complementarity reduction
  $w^+ w^- = z^+ z^- = 0$ at any finite optimal solution of the 1D subproblem and of the
  $n$-dimensional node continuous relaxation `(11)` (`eq:LTS_perspHA_relax`).

## Source correspondence

Read against `Sections/Optimization.tex` (lines 18–55) and
`Sections/appendix.tex` (lines 43–83):
* `Optimization.tex`, `prop:fR_separable` (Proposition 6, lines 38–53): `phi1D`, `fR`,
  `prop_fR_separable`, `convexOn_fR_of_posSemidef`, `convexOn_fR_minEigWeight`.
* `appendix.tex`, `lem:complementarity` (Lemma 1, lines 46–82): `lem_complementarity`,
  `lem_complementarity_relax_at_beta`, `lem_complementarity_relax`.

## Formalization Notes

* In `Sections/Optimization.tex` lines 14 and 24, the domain constraint writes
  $w, w^-, w^+ \in \mathbb{R}_+^n$ instead of $w \in \mathbb{R}^n$, $w^-, w^+ \in \mathbb{R}_+^n$
  (`README.md#formalization-notes` §2; counterexample in `AlgorithmsAndWitnesses.lean`). Here
  $w \in \mathbb{R}^n$ is
  unrestricted in sign while $w^-, w^+ \ge 0$.
-/

public section
noncomputable section

open Set Filter
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2604_11584

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_coe_mul_add {c : ℝ} (hc : 0 ≤ c) (a b : EReal) :
    (c : EReal) * (a + b) = (c : EReal) * a + (c : EReal) * b :=
  EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc) (EReal.coe_ne_top c) a b

/-! ### 1D subproblem $\phi(r; \ell^-, \ell^+, u^-, u^+, d)$ and projection $f_R$ -/

/-- One-dimensional subproblem objective inside `phi1D`. -/
def phi1DObj (r μ d wM wP zM zP : ℝ) : EReal :=
  (((1 / 2 : ℝ) * (r - wP + wM) ^ 2 + μ * (zM + zP) - d * (wP - wM) ^ 2 : ℝ) : EReal) +
    (d : EReal) * perspSq wP zP + (d : EReal) * perspSq wM zM

theorem phi1DObj_def (r μ d wM wP zM zP : ℝ) :
    phi1DObj r μ d wM wP zM zP =
      (((1 / 2 : ℝ) * (r - wP + wM) ^ 2 + μ * (zM + zP) - d * (wP - wM) ^ 2 : ℝ) : EReal) +
        (d : EReal) * perspSq wP zP + (d : EReal) * perspSq wM zM := by rfl

/-- Feasibility predicate for `phi1D`. -/
@[expose]
def IsPhi1DFeasible (r μ lM lP uM uP wM wP zM zP : ℝ) : Prop :=
  0 ≤ wM ∧ 0 ≤ wP ∧
    Real.sqrt (2 * μ) * zM ≤ wM ∧ Real.sqrt (2 * μ) * zP ≤ wP ∧
    |r - wP + wM| ≤ Real.sqrt (2 * μ) * (1 - zM - zP) ∧
    lM ≤ zM ∧ zM ≤ uM ∧ lP ≤ zP ∧ zP ≤ uP ∧ 0 ≤ zM ∧ 0 ≤ zP ∧ zM + zP ≤ 1

/-- Unconstrained-band feasibility predicate (without `|r - wP + wM| ≤ √(2μ)(1 - zM - zP)`). -/
@[expose]
def IsPhi1DNoBandFeasible (μ lM lP uM uP wM wP zM zP : ℝ) : Prop :=
  0 ≤ wM ∧ 0 ≤ wP ∧
    Real.sqrt (2 * μ) * zM ≤ wM ∧ Real.sqrt (2 * μ) * zP ≤ wP ∧
    lM ≤ zM ∧ zM ≤ uM ∧ lP ≤ zP ∧ zP ≤ uP ∧ 0 ≤ zM ∧ 0 ≤ zP ∧ zM + zP ≤ 1

theorem IsPhi1DFeasible.noBand {r μ lM lP uM uP wM wP zM zP : ℝ}
    (h : IsPhi1DFeasible r μ lM lP uM uP wM wP zM zP) :
    IsPhi1DNoBandFeasible μ lM lP uM uP wM wP zM zP :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- One-dimensional projected subproblem value `φ(r; lM, lP, uM, uP, d) : EReal`. -/
def phi1D (r μ lM lP uM uP d : ℝ) : EReal :=
  sInf {v : EReal | ∃ wM wP zM zP, IsPhi1DFeasible r μ lM lP uM uP wM wP zM zP ∧
    v = phi1DObj r μ d wM wP zM zP}

theorem phi1D_def (r μ lM lP uM uP d : ℝ) :
    phi1D r μ lM lP uM uP d =
      sInf {v : EReal | ∃ wM wP zM zP, IsPhi1DFeasible r μ lM lP uM uP wM wP zM zP ∧
        v = phi1DObj r μ d wM wP zM zP} := by rfl

/-- Projected relaxation `f_R(β; lM, lP, uM, uP) : EReal` in `β`-space. -/
def fR {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (lM lP uM uP d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) : EReal :=
  (((lam / 2) * ‖β‖ ^ 2 : ℝ) : EReal) +
    ∑ i, phi1D (residual X y β i) μ (lM i) (lP i) (uM i) (uP i) (d i)

theorem fR_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (lM lP uM uP d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    fR X y lam μ lM lP uM uP d β =
      (((lam / 2) * ‖β‖ ^ 2 : ℝ) : EReal) +
        ∑ i, phi1D (residual X y β i) μ (lM i) (lP i) (uM i) (uP i) (d i) := by rfl

private lemma real_persp_quad_sub_nonneg {d wM wP zM zP tM tP : ℝ} (hd0 : 0 ≤ d)
    (hzM : 0 ≤ zM) (hzP : 0 ≤ zP) (hzsum : zM + zP ≤ 1)
    (htM : wM ^ 2 ≤ tM * zM) (htP : wP ^ 2 ≤ tP * zP) (htM0 : 0 ≤ tM) (htP0 : 0 ≤ tP) :
    d * (wP - wM) ^ 2 ≤ d * tP + d * tM ∧
      (1 / 2 : ℝ) * (wP - wM) ^ 2 ≤ (1 / 2 : ℝ) * (tP + tM) := by
  have hsq : (wP - wM) ^ 2 ≤ tP + tM := by
    have hcs : (wP - wM) ^ 2 ≤ (tP + tM) * (zP + zM) := by
      have hsub : 0 ≤ tP * zM + tM * zP - 2 * |wP * wM| := by
        have hmul : (wP * wM) ^ 2 ≤ (tP * zM) * (tM * zP) := by
          calc (wP * wM) ^ 2 = wP ^ 2 * wM ^ 2 := by ring
            _ ≤ (tP * zP) * (tM * zM) := mul_le_mul htP htM (sq_nonneg _) (mul_nonneg htP0 hzP)
            _ = (tP * zM) * (tM * zP) := by ring
        have habs : |wP * wM| ≤ Real.sqrt ((tP * zM) * (tM * zP)) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hmul
        have ham : 2 * Real.sqrt ((tP * zM) * (tM * zP)) ≤ tP * zM + tM * zP := by
          calc 2 * Real.sqrt ((tP * zM) * (tM * zP))
              = 2 * (Real.sqrt (tP * zM) * Real.sqrt (tM * zP)) := by
                rw [Real.sqrt_mul (mul_nonneg htP0 hzM)]
            _ = 2 * Real.sqrt (tP * zM) * Real.sqrt (tM * zP) := by ring
            _ ≤ tP * zM + tM * zP := by
                have := two_mul_le_add_sq (Real.sqrt (tP * zM)) (Real.sqrt (tM * zP))
                rwa [Real.sq_sqrt (mul_nonneg htP0 hzM), Real.sq_sqrt (mul_nonneg htM0 hzP)] at this
        linarith
      have hneg : -2 * (wP * wM) ≤ 2 * |wP * wM| := by
        linarith [neg_abs_le (wP * wM)]
      calc (wP - wM) ^ 2 = wP ^ 2 - 2 * (wP * wM) + wM ^ 2 := by ring
        _ ≤ tP * zP + 2 * |wP * wM| + tM * zM := by linarith [htP, htM, hneg]
        _ ≤ tP * zP + (tP * zM + tM * zP) + tM * zM := by linarith [hsub]
        _ = (tP + tM) * (zP + zM) := by ring
    exact hcs.trans (mul_le_of_le_one_right (add_nonneg htP0 htM0) (by linarith))
  exact ⟨(mul_le_mul_of_nonneg_left hsq hd0).trans_eq (mul_add _ _ _), by linarith⟩

theorem phi1DObj_nonneg {r μ d wM wP zM zP : ℝ} (hμ : 0 ≤ μ) (hd0 : 0 ≤ d)
    (hzM : 0 ≤ zM) (hzP : 0 ≤ zP) (hzsum : zM + zP ≤ 1) :
    0 ≤ phi1DObj r μ d wM wP zM zP := by
  by_cases hP : perspSq wP zP = ⊤
  · rw [phi1DObj_def]
    by_cases hdp : d = 0
    · simp only [hdp, EReal.coe_zero, zero_mul, add_zero]
      exact EReal.coe_nonneg.mpr
        (by nlinarith [sq_nonneg (r - wP + wM), mul_nonneg hμ (add_nonneg hzM hzP)])
    · have hdp_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hdp)
      rw [hP, EReal.coe_mul_top_of_pos hdp_pos, EReal.coe_add_top,
        EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
          (EReal.mul_nonneg (EReal.coe_nonneg.mpr hd0) (perspSq_nonneg _ _)))]
      exact le_top
  by_cases hM : perspSq wM zM = ⊤
  · rw [phi1DObj_def]
    by_cases hdp : d = 0
    · simp only [hdp, EReal.coe_zero, zero_mul, add_zero]
      exact EReal.coe_nonneg.mpr
        (by nlinarith [sq_nonneg (r - wP + wM), mul_nonneg hμ (add_nonneg hzM hzP)])
    · have hdp_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hdp)
      rw [hM, EReal.coe_mul_top_of_pos hdp_pos, EReal.add_top_of_ne_bot]
      · exact le_top
      · exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _,
          ne_bot_of_le_ne_bot EReal.zero_ne_bot
            (EReal.mul_nonneg (EReal.coe_nonneg.mpr hd0) (perspSq_nonneg _ _))⟩
  let tP : ℝ := if zP = 0 then 0 else wP ^ 2 / zP
  let tM : ℝ := if zM = 0 then 0 else wM ^ 2 / zM
  have hP_eq : perspSq wP zP = (tP : EReal) := by
    rcases eq_or_lt_of_le hzP with rfl | hzP_pos
    · have hwP0 : wP = 0 := by by_contra hne; exact hP (perspSq_zero_right_of_ne hne)
      simp [tP, hwP0]
    · simp [tP, hzP_pos.ne', perspSq_of_pos hzP_pos]
  have hM_eq : perspSq wM zM = (tM : EReal) := by
    rcases eq_or_lt_of_le hzM with rfl | hzM_pos
    · have hwM0 : wM = 0 := by by_contra hne; exact hM (perspSq_zero_right_of_ne hne)
      simp [tM, hwM0]
    · simp [tM, hzM_pos.ne', perspSq_of_pos hzM_pos]
  have htP_nn : 0 ≤ tP := by dsimp only [tP]; split_ifs <;> first | exact le_rfl | positivity
  have htM_nn : 0 ≤ tM := by dsimp only [tM]; split_ifs <;> first | exact le_rfl | positivity
  have htP_sq : wP ^ 2 ≤ tP * zP := by
    rcases eq_or_lt_of_le hzP with rfl | hzP_pos
    · have hwP0 : wP = 0 := by by_contra hne; exact hP (perspSq_zero_right_of_ne hne)
      simp [hwP0]
    · dsimp only [tP]; simp [hzP_pos.ne']
  have htM_sq : wM ^ 2 ≤ tM * zM := by
    rcases eq_or_lt_of_le hzM with rfl | hzM_pos
    · have hwM0 : wM = 0 := by by_contra hne; exact hM (perspSq_zero_right_of_ne hne)
      simp [hwM0]
    · dsimp only [tM]; simp [hzM_pos.ne']
  have hreal_bd := (real_persp_quad_sub_nonneg hd0 hzM hzP hzsum htM_sq htP_sq htM_nn htP_nn).1
  rw [phi1DObj_def, hP_eq, hM_eq]
  norm_cast
  nlinarith [sq_nonneg (r - wP + wM), mul_nonneg hμ (add_nonneg hzM hzP), hreal_bd]

theorem phi1D_nonneg {r μ lM lP uM uP d : ℝ} (hμ : 0 ≤ μ) (hd0 : 0 ≤ d) :
    0 ≤ phi1D r μ lM lP uM uP d := by
  refine le_sInf fun v ⟨wM, wP, zM, zP, hf, hv⟩ ↦ ?_
  rw [hv]
  exact phi1DObj_nonneg hμ hd0 hf.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.1
    hf.2.2.2.2.2.2.2.2.2.2.2

private lemma perspHAObj_eq_sum_phi1DObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (w z wM wP zM zP : Fin n → ℝ) (hz : ∀ i, z i = zP i + zM i)
    (hw : ∀ i, w i = wP i - wM i) :
    perspHAObj X y lam μ d β w z wM wP zM zP =
      (((lam / 2) * ‖β‖ ^ 2 : ℝ) : EReal) +
        ∑ i, phi1DObj (residual X y β i) μ (d i) (wM i) (wP i) (zM i) (zP i) := by
  have hreal : tildeQuadPart X y lam d β w + ∑ i, μ * z i =
      (lam / 2) * ‖β‖ ^ 2 +
        ∑ i, ((1 / 2 : ℝ) * (residual X y β i - wP i + wM i) ^ 2 +
          μ * (zM i + zP i) - d i * (wP i - wM i) ^ 2) := by
    have hw_eq : ∀ i, (residual X y β i - w i) ^ 2 = (residual X y β i - wP i + wM i) ^ 2 :=
      fun i ↦ by rw [hw i]; ring
    have hq := tildeQuadPart_add_sum_sq X y lam d β w
    have hzw : ∑ i, μ * z i = ∑ i, μ * (zM i + zP i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hz i, add_comm]
    have hsw : ∑ i, d i * (w i) ^ 2 = ∑ i, d i * (wP i - wM i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hw i]
    have hres : (1 / 2 : ℝ) * ∑ i, (residual X y β i - w i) ^ 2 =
        ∑ i, (1 / 2 : ℝ) * (residual X y β i - wP i + wM i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_eq i]
    have hsub1 : ∑ i, ((1 / 2 : ℝ) * (residual X y β i - wP i + wM i) ^ 2 +
          μ * (zM i + zP i) - d i * (wP i - wM i) ^ 2) =
        ∑ i, (1 / 2 : ℝ) * (residual X y β i - wP i + wM i) ^ 2 + ∑ i, μ * (zM i + zP i) -
          ∑ i, d i * (wP i - wM i) ^ 2 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith [hq, hzw, hsw, hres, hsub1]
  have hsum_persp : ∑ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wP i) (zP i) +
        (d i : EReal) * perspSq (wM i) (zM i)) =
      ((∑ i, μ * z i : ℝ) : EReal) +
        ∑ i, ((d i : EReal) * perspSq (wP i) (zP i) + (d i : EReal) * perspSq (wM i) (zM i)) := by
    simp only [add_assoc]
    rw [Finset.sum_add_distrib, ereal_coe_sum]
  have hsum_phi : ∑ i, phi1DObj (residual X y β i) μ (d i) (wM i) (wP i) (zM i) (zP i) =
      ((∑ i, ((1 / 2 : ℝ) * (residual X y β i - wP i + wM i) ^ 2 +
        μ * (zM i + zP i) - d i * (wP i - wM i) ^ 2) : ℝ) : EReal) +
        ∑ i, ((d i : EReal) * perspSq (wP i) (zP i) + (d i : EReal) * perspSq (wM i) (zM i)) := by
    simp only [phi1DObj_def, add_assoc]
    rw [Finset.sum_add_distrib, ereal_coe_sum]
  rw [perspHAObj_def, hsum_persp, hsum_phi]
  have h1 : (tildeQuadPart X y lam d β w : EReal) + ((∑ i, μ * z i : ℝ) : EReal) =
      (((lam / 2) * ‖β‖ ^ 2 : ℝ) : EReal) +
        ((∑ i, ((1 / 2 : ℝ) * (residual X y β i - wP i + wM i) ^ 2 +
          μ * (zM i + zP i) - d i * (wP i - wM i) ^ 2) : ℝ) : EReal) := by
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    exact hreal
  simp only [← add_assoc, h1]

private lemma ereal_sInf_add_coe_left' {a : ℝ} (S : Set EReal) :
    (a : EReal) + sInf S = sInf ((fun v ↦ (a : EReal) + v) '' S) := by
  apply le_antisymm
  · rw [le_sInf_iff]
    rintro _ ⟨v, hv, rfl⟩
    exact add_le_add (le_refl _) (sInf_le hv)
  · have hsub : ∀ v ∈ S, sInf ((fun w ↦ (a : EReal) + w) '' S) + ((-a : ℝ) : EReal) ≤ v := by
      intro v hv
      have h1 := add_le_add (sInf_le (Set.mem_image_of_mem (fun w ↦ (a : EReal) + w) hv))
        (le_refl ((-a : ℝ) : EReal))
      have h2 : ((a : EReal) + v) + ((-a : ℝ) : EReal) = v := by
        rw [add_comm (a : EReal) v, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero,
          add_zero]
      rwa [h2] at h1
    have hinf : sInf ((fun w ↦ (a : EReal) + w) '' S) + ((-a : ℝ) : EReal) ≤ sInf S :=
      le_sInf hsub
    have h3 := add_le_add (le_refl (a : EReal)) hinf
    have h4 : (a : EReal) + (sInf ((fun w ↦ (a : EReal) + w) '' S) + ((-a : ℝ) : EReal)) =
        sInf ((fun w ↦ (a : EReal) + w) '' S) := by
      rw [add_comm (a : EReal) _, add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero,
        add_zero]
    rwa [h4] at h3

/-- Separability of the projected relaxation `f_R(β; lM, lP, uM, uP)`: it equals the infimum of
`perspHAObj` over all relaxed tuples `(w, z, wMinus, wPlus, zMinus, zPlus)` satisfying the node
box bounds `lM ≤ zMinus ≤ uM`, `lP ≤ zPlus ≤ uP`. -/
theorem prop_fR_separable {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (hμ : 0 ≤ μ) (lM lP uM uP d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (β : EuclideanSpace ℝ (Fin p)) :
    fR X y lam μ lM lP uM uP d β =
      sInf {v : EReal | ∃ w z wM wP zM zP : Fin n → ℝ,
        IsPerspHARelaxFeasible X y μ β w z wM wP zM zP ∧
          (∀ i, lM i ≤ zM i ∧ zM i ≤ uM i ∧ lP i ≤ zP i ∧ zP i ≤ uP i) ∧
          v = perspHAObj X y lam μ d β w z wM wP zM zP} := by
  classical
  let S : Fin n → Set EReal := fun i ↦
    {v : EReal | ∃ wM wP zM zP,
      IsPhi1DFeasible (residual X y β i) μ (lM i) (lP i) (uM i) (uP i) wM wP zM zP ∧
        v = phi1DObj (residual X y β i) μ (d i) wM wP zM zP}
  have hS_nn : ∀ i, ∀ v ∈ S i, 0 ≤ v := fun i v ⟨wM, wP, zM, zP, hf, hv⟩ ↦ by
    rw [hv]; exact phi1DObj_nonneg hμ (hd i) hf.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.1
      hf.2.2.2.2.2.2.2.2.2.2.2
  have hsum_sInf : ∑ i : Fin n, sInf (S i) =
      sInf {v : EReal | ∃ f : Fin n → EReal, (∀ i, f i ∈ S i) ∧ v = ∑ i, f i} := by
    apply le_antisymm
    · rw [le_sInf_iff]
      rintro _ ⟨f, hf, rfl⟩
      exact Finset.sum_le_sum fun i _ ↦ sInf_le (hf i)
    · by_cases hne : ∃ i, S i = ∅
      · obtain ⟨i₀, hi₀⟩ := hne
        have htop_i : sInf (S i₀) = ⊤ := by rw [hi₀, sInf_empty]
        have hbig : ∑ i : Fin n, sInf (S i) = ⊤ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), htop_i]
          refine EReal.top_add_of_ne_bot ?_
          have h0 : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, sInf (S i) :=
            Finset.sum_nonneg fun i _ ↦ le_sInf fun v hv ↦ hS_nn i v hv
          exact ne_bot_of_le_ne_bot EReal.zero_ne_bot h0
        rw [hbig]; exact le_top
      push Not at hne
      by_cases htop : ∃ i, sInf (S i) = ⊤
      · obtain ⟨i₀, hi₀⟩ := htop
        have hbig : ∑ i : Fin n, sInf (S i) = ⊤ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀]
          refine EReal.top_add_of_ne_bot ?_
          have h0 : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, sInf (S i) :=
            Finset.sum_nonneg fun i _ ↦ le_sInf fun v hv ↦ hS_nn i v hv
          exact ne_bot_of_le_ne_bot EReal.zero_ne_bot h0
        rw [hbig]; exact le_top
      push Not at htop
      have hne_bot : ∀ i, sInf (S i) ≠ ⊥ := fun i ↦
        ne_bot_of_le_ne_bot EReal.zero_ne_bot (le_sInf fun v hv ↦ hS_nn i v hv)
      let a : Fin n → ℝ := fun i ↦ (sInf (S i)).toReal
      have ha_eq : ∀ i, sInf (S i) = (a i : EReal) :=
        fun i ↦ (EReal.coe_toReal (htop i) (hne_bot i)).symm
      have hsum_real : ∑ i : Fin n, sInf (S i) = ((∑ i, a i : ℝ) : EReal) := by
        simp_rw [ha_eq, ereal_coe_sum]
      rw [hsum_real]
      by_contra! hlt
      obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
      have hpos_diff : 0 < r - ∑ i, a i := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr1)
      let δ : ℝ := (r - ∑ i, a i) / (n + 1)
      have hδ_pos : 0 < δ := div_pos hpos_diff (by positivity)
      have hpick : ∀ i, ∃ v ∈ S i, v < ((a i + δ : ℝ) : EReal) := fun i ↦ by
        by_contra! hge
        have hle : ((a i + δ : ℝ) : EReal) ≤ sInf (S i) := le_sInf hge
        rw [ha_eq i, EReal.coe_le_coe_iff] at hle
        linarith
      choose f hfS hf_lt using hpick
      have hmem : (∑ i, f i) ∈
          {v : EReal | ∃ f : Fin n → EReal, (∀ i, f i ∈ S i) ∧ v = ∑ i, f i} :=
        ⟨f, hfS, rfl⟩
      have hsum_lt : ∑ i, f i < (r : EReal) := by
        have hle_sum : ∑ i, f i ≤ ∑ i, ((a i + δ : ℝ) : EReal) :=
          Finset.sum_le_sum fun i _ ↦ (hf_lt i).le
        rw [ereal_coe_sum] at hle_sum
        refine hle_sum.trans_lt ?_
        rw [EReal.coe_lt_coe_iff, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hnd : (n : ℝ) * δ < r - ∑ i, a i := by
          dsimp only [δ]
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hn1]
          nlinarith
        linarith
      exact not_le_of_gt (hsum_lt.trans hr2) (sInf_le hmem)
  rw [fR, show (∑ i, phi1D (residual X y β i) μ (lM i) (lP i) (uM i) (uP i) (d i)) =
      ∑ i, sInf (S i) from rfl, hsum_sInf, ereal_sInf_add_coe_left']
  congr 1; ext v; constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    choose wM wP zM zP hfeas_i hf_eq using hf
    let w : Fin n → ℝ := fun i ↦ wP i - wM i
    let z : Fin n → ℝ := fun i ↦ zP i + zM i
    refine ⟨w, z, wM, wP, zM, zP, ⟨fun i ↦ ?_, fun i ↦ ⟨(hfeas_i i).1, (hfeas_i i).2.1⟩,
      fun i ↦ ⟨(hfeas_i i).2.2.1, (hfeas_i i).2.2.2.1⟩,
      fun i ↦ ?_, fun i ↦ ⟨rfl, rfl⟩⟩, fun i ↦ ⟨(hfeas_i i).2.2.2.2.2.1,
        (hfeas_i i).2.2.2.2.2.2.1, (hfeas_i i).2.2.2.2.2.2.2.1,
        (hfeas_i i).2.2.2.2.2.2.2.2.1⟩, ?_⟩
    · refine ⟨⟨by linarith [(hfeas_i i).2.2.2.2.2.2.2.2.2.1, (hfeas_i i).2.2.2.2.2.2.2.2.2.2.1],
        by linarith [(hfeas_i i).2.2.2.2.2.2.2.2.2.2.2]⟩,
        ⟨(hfeas_i i).2.2.2.2.2.2.2.2.2.1, by linarith [(hfeas_i i).2.2.2.2.2.2.2.2.2.2.1,
          (hfeas_i i).2.2.2.2.2.2.2.2.2.2.2]⟩,
        ⟨(hfeas_i i).2.2.2.2.2.2.2.2.2.2.1, by linarith [(hfeas_i i).2.2.2.2.2.2.2.2.2.1,
          (hfeas_i i).2.2.2.2.2.2.2.2.2.2.2]⟩⟩
    · have h5 := (hfeas_i i).2.2.2.2.1
      have hw_rw : residual X y β i - w i = residual X y β i - wP i + wM i := by dsimp [w]; ring
      rwa [hw_rw]
    · rw [perspHAObj_eq_sum_phi1DObj X y lam μ d β w z wM wP zM zP (fun _ ↦ rfl) (fun _ ↦ rfl)]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ hf_eq i
  · rintro ⟨w, z, wM, wP, zM, zP, ⟨hz_rng, hw_nn, hlin, habs, heq⟩, hbox, rfl⟩
    refine ⟨∑ i, phi1DObj (residual X y β i) μ (d i) (wM i) (wP i) (zM i) (zP i), ?_, ?_⟩
    · refine ⟨fun i ↦ phi1DObj (residual X y β i) μ (d i) (wM i) (wP i) (zM i) (zP i),
        fun i ↦ ?_, rfl⟩
      refine ⟨wM i, wP i, zM i, zP i, ⟨(hw_nn i).1, (hw_nn i).2, (hlin i).1, (hlin i).2, ?_,
        (hbox i).1, (hbox i).2.1, (hbox i).2.2.1, (hbox i).2.2.2, (hz_rng i).2.1.1,
        (hz_rng i).2.2.1, ?_⟩, rfl⟩
      · have h5 := habs i
        have hw_rw : residual X y β i - wP i + wM i = residual X y β i - w i := by
          rw [(heq i).2]; ring
        rwa [hw_rw]
      · linarith [(heq i).1, (hz_rng i).1.2]
    · exact (perspHAObj_eq_sum_phi1DObj X y lam μ d β w z wM wP zM zP
        (fun i ↦ (heq i).1) (fun i ↦ (heq i).2)).symm

/-! ### Convexity of `fR` under `minEigWeight` (`prop:fR_separable` part 2) -/

private lemma posSemidef_shiftedTildeSigma_aux {n p : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin p) ℝ)
    {lam tildeLam : ℝ} (hlt : tildeLam < lam) :
    (Matrix.fromBlocks (Xᵀ * X + (lam - tildeLam) • 1) Xᵀ X
      (1 - Matrix.diagonal (fun i ↦ 2 * minEigWeight X lam tildeLam i))).PosSemidef := by
  have hA_pd := posDef_ridgeGramMatrix X (sub_pos.mpr hlt)
  rw [ridgeGramMatrix_def] at hA_pd
  let _ : Invertible (Xᵀ * X + (lam - tildeLam) • (1 : Matrix (Fin p) (Fin p) ℝ)) :=
    hA_pd.isUnit.invertible
  have hblk_eq : Matrix.fromBlocks (Xᵀ * X + (lam - tildeLam) • 1) Xᵀ X
      (1 - Matrix.diagonal (fun i ↦ 2 * minEigWeight X lam tildeLam i)) =
      Matrix.fromBlocks (Xᵀ * X + (lam - tildeLam) • 1) Xᵀ (Xᵀ)ᴴ
        (1 - Matrix.diagonal (fun i ↦ 2 * minEigWeight X lam tildeLam i)) := by simp
  rw [hblk_eq, Matrix.PosDef.fromBlocks₁₁ Xᵀ _ hA_pd]
  have hdiag_eq : (1 : Matrix (Fin n) (Fin n) ℝ) -
      Matrix.diagonal (fun i ↦ 2 * minEigWeight X lam tildeLam i) -
      (Xᵀ)ᴴ * (Xᵀ * X + (lam - tildeLam) • 1)⁻¹ * Xᵀ =
      schurArgMatrix X lam tildeLam - schurMinEig X lam tildeLam • 1 := by
    ext i j; by_cases hij : i = j
    · simp [schurArgMatrix_def, hij]; ring
    · simp [schurArgMatrix_def, hij]
  rw [hdiag_eq]; exact posSemidef_schurArgMatrix_sub_schurMinEig X lam tildeLam

theorem convexOn_joint_shifted_tildeQuadPart {n p : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {lam tildeLam : ℝ} (hlt : tildeLam < lam) :
    ConvexOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin p) × (Fin n → ℝ) ↦
      tildeQuadPart X y lam (minEigWeight X lam tildeLam) q.1 q.2 -
        (tildeLam / 2) * ‖q.1‖ ^ 2) := by
  have hM := posSemidef_shiftedTildeSigma_aux X hlt
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  let M := Matrix.fromBlocks (Xᵀ * X + (lam - tildeLam) • 1) Xᵀ X
    (1 - Matrix.diagonal (fun i ↦ 2 * minEigWeight X lam tildeLam i))
  let u : Fin p ⊕ Fin n → ℝ := q₁.1.ofLp ⊕ᵥ q₁.2
  let v : Fin p ⊕ Fin n → ℝ := q₂.1.ofLp ⊕ᵥ q₂.2
  have hcomb : ((a • q₁.1 + b • q₂.1).ofLp ⊕ᵥ (a • q₁.2 + b • q₂.2)) = a • u + b • v := by
    ext k; rcases k with j | i <;> simp [u, v]
  have hsymm : dotProduct u (M *ᵥ v) = dotProduct v (M *ᵥ u) := by
    have hMT : Mᵀ = M := hM.isHermitian.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, dotProduct_comm]
  have hdiff_nn : 0 ≤ dotProduct (u - v) (M *ᵥ (u - v)) := by
    simpa [M] using hM.dotProduct_mulVec_nonneg (u - v)
  have hexp : dotProduct (a • u + b • v) (M *ᵥ (a • u + b • v)) =
      a ^ 2 * dotProduct u (M *ᵥ u) + 2 * a * b * dotProduct u (M *ᵥ v) +
        b ^ 2 * dotProduct v (M *ᵥ v) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      add_dotProduct, smul_dotProduct, smul_eq_mul, hsymm]; ring
  have hdiff_eq : dotProduct (u - v) (M *ᵥ (u - v)) =
      dotProduct u (M *ᵥ u) - 2 * dotProduct u (M *ᵥ v) + dotProduct v (M *ᵥ v) := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsymm]; ring
  have hquad_le : (1 / 2 : ℝ) * dotProduct (a • u + b • v) (M *ᵥ (a • u + b • v)) ≤
      a * ((1 / 2 : ℝ) * dotProduct u (M *ᵥ u)) + b * ((1 / 2 : ℝ) * dotProduct v (M *ᵥ v)) := by
    have hlin : a * ((1 / 2 : ℝ) * dotProduct u (M *ᵥ u)) +
        b * ((1 / 2 : ℝ) * dotProduct v (M *ᵥ v)) -
        (1 / 2 : ℝ) * dotProduct (a • u + b • v) (M *ᵥ (a • u + b • v)) =
        (1 / 2 : ℝ) * a * b * dotProduct (u - v) (M *ᵥ (u - v)) := by
      rw [hexp, hdiff_eq, show a = 1 - b by linarith, show b = 1 - (1 - b) by linarith]
      ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * a * b * dotProduct (u - v) (M *ᵥ (u - v)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ha) hb) hdiff_nn
    linarith
  have hrew : ∀ q : EuclideanSpace ℝ (Fin p) × (Fin n → ℝ),
      tildeQuadPart X y lam (minEigWeight X lam tildeLam) q.1 q.2 - (tildeLam / 2) * ‖q.1‖ ^ 2 =
        (1 / 2 : ℝ) * (∑ i, (y i) ^ 2) - ∑ i, y i * (⟪rowVec X i, q.1⟫_ℝ + q.2 i) +
          (1 / 2 : ℝ) * dotProduct (q.1.ofLp ⊕ᵥ q.2) (M *ᵥ (q.1.ofLp ⊕ᵥ q.2)) := by
    intro q
    rw [tildeQuadPart_def, tildeSigmaMatrix_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
      sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim, ← dotProduct_ofLp_self]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  dsimp only
  rw [hrew (a • q₁ + b • q₂), hrew q₁, hrew q₂]
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  rw [hcomb]
  have haff : a * ((1 / 2 : ℝ) * (∑ i, (y i) ^ 2) - ∑ i, y i * (⟪rowVec X i, q₁.1⟫_ℝ + q₁.2 i)) +
      b * ((1 / 2 : ℝ) * (∑ i, (y i) ^ 2) - ∑ i, y i * (⟪rowVec X i, q₂.1⟫_ℝ + q₂.2 i)) =
      (1 / 2 : ℝ) * (∑ i, (y i) ^ 2) -
        ∑ i, y i * (⟪rowVec X i, a • q₁.1 + b • q₂.1⟫_ℝ + (a • q₁.2 + b • q₂.2) i) := by
    simp only [inner_add_right, real_inner_smul_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc : a * ((1 / 2 : ℝ) * ∑ i, (y i) ^ 2) + b * ((1 / 2 : ℝ) * ∑ i, (y i) ^ 2) =
        (1 / 2 : ℝ) * ∑ i, (y i) ^ 2 := by rw [← add_mul, hab, one_mul]
    have hs : a * ∑ i, y i * (⟪rowVec X i, q₁.1⟫_ℝ + q₁.2 i) +
        b * ∑ i, y i * (⟪rowVec X i, q₂.1⟫_ℝ + q₂.2 i) =
        ∑ i, y i * (a * ⟪rowVec X i, q₁.1⟫_ℝ + b * ⟪rowVec X i, q₂.1⟫_ℝ +
          (a * q₁.2 i + b * q₂.2 i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hc, hs]
  linarith [hquad_le, haff]

/-- Real-valued finite counterpart of `perspHAObj` when `zP = 0 → wP = 0` and `zM = 0 → wM = 0`. -/
def perspHAObjReal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (w z wM wP zM zP : Fin n → ℝ) : ℝ :=
  tildeQuadPart X y lam d β w +
    ∑ i, (μ * z i + d i * (if zP i = 0 then 0 else (wP i) ^ 2 / zP i) +
      d i * (if zM i = 0 then 0 else (wM i) ^ 2 / zM i))

theorem perspHAObjReal_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (w z wM wP zM zP : Fin n → ℝ) :
    perspHAObjReal X y lam μ d β w z wM wP zM zP =
      tildeQuadPart X y lam d β w +
        ∑ i, (μ * z i + d i * (if zP i = 0 then 0 else (wP i) ^ 2 / zP i) +
          d i * (if zM i = 0 then 0 else (wM i) ^ 2 / zM i)) := by rfl

theorem perspHAObj_eq_coe_real {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (w z wM wP zM zP : Fin n → ℝ) (hzP : ∀ i, 0 ≤ zP i) (hzM : ∀ i, 0 ≤ zM i)
    (hP : ∀ i, zP i = 0 → wP i = 0) (hM : ∀ i, zM i = 0 → wM i = 0) :
    perspHAObj X y lam μ d β w z wM wP zM zP =
      (perspHAObjReal X y lam μ d β w z wM wP zM zP : EReal) := by
  have htP : ∀ i, perspSq (wP i) (zP i) =
      ((if zP i = 0 then 0 else (wP i) ^ 2 / zP i : ℝ) : EReal) := fun i ↦ by
    rcases eq_or_lt_of_le (hzP i) with h0 | hpos
    · simp [← h0, hP i h0.symm]
    · simp [hpos.ne', perspSq_of_pos hpos]
  have htM : ∀ i, perspSq (wM i) (zM i) =
      ((if zM i = 0 then 0 else (wM i) ^ 2 / zM i : ℝ) : EReal) := fun i ↦ by
    rcases eq_or_lt_of_le (hzM i) with h0 | hpos
    · simp [← h0, hM i h0.symm]
    · simp [hpos.ne', perspSq_of_pos hpos]
  rw [perspHAObj_def, perspHAObjReal, EReal.coe_add]
  congr 1; rw [← ereal_coe_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [htP i, htM i]
  norm_cast

private lemma quad_le_mul_convex_aux {w₁ w₂ t₁ t₂ z₁ z₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht₁ : 0 ≤ t₁) (hz₁ : 0 ≤ z₁) (ht₂ : 0 ≤ t₂) (hz₂ : 0 ≤ z₂)
    (h1 : w₁ ^ 2 ≤ t₁ * z₁) (h2 : w₂ ^ 2 ≤ t₂ * z₂) :
    (a * w₁ + b * w₂) ^ 2 ≤ (a * t₁ + b * t₂) * (a * z₁ + b * z₂) := by
  have hprod : (w₁ * w₂) ^ 2 ≤ (t₁ * z₂) * (t₂ * z₁) := by
    calc (w₁ * w₂) ^ 2 = w₁ ^ 2 * w₂ ^ 2 := by ring
      _ ≤ (t₁ * z₁) * (t₂ * z₂) := mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg ht₁ hz₁)
      _ = (t₁ * z₂) * (t₂ * z₁) := by ring
  have hcs : 2 * (w₁ * w₂) ≤ t₁ * z₂ + t₂ * z₁ := by
    have hsq : (t₁ * z₂ - t₂ * z₁) ^ 2 ≥ 0 := sq_nonneg _
    have h4 : 4 * (w₁ * w₂) ^ 2 ≤ (t₁ * z₂ + t₂ * z₁) ^ 2 := by linarith
    have h2' : (2 * (w₁ * w₂)) ^ 2 ≤ (t₁ * z₂ + t₂ * z₁) ^ 2 := by linarith
    exact le_of_sq_le_sq h2' (add_nonneg (mul_nonneg ht₁ hz₂) (mul_nonneg ht₂ hz₁))
  have hcross : 2 * (a * b) * (w₁ * w₂) ≤ a * b * (t₁ * z₂ + t₂ * z₁) := by
    have := mul_le_mul_of_nonneg_left hcs (mul_nonneg ha hb); linarith
  have h1' := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
  have h2' := mul_le_mul_of_nonneg_left h2 (sq_nonneg b)
  linarith [show (a * w₁ + b * w₂) ^ 2 = a ^ 2 * w₁ ^ 2 + 2 * (a * b) * (w₁ * w₂) + b ^ 2 * w₂ ^ 2
    by ring, show (a * t₁ + b * t₂) * (a * z₁ + b * z₂) =
      a ^ 2 * (t₁ * z₁) + a * b * (t₁ * z₂ + t₂ * z₁) + b ^ 2 * (t₂ * z₂) by ring]

theorem realPersp_convex_step {a b w₁ z₁ w₂ z₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hw₁ : z₁ = 0 → w₁ = 0) (hw₂ : z₂ = 0 → w₂ = 0) :
    (if a * z₁ + b * z₂ = 0 then 0 else (a * w₁ + b * w₂) ^ 2 / (a * z₁ + b * z₂)) ≤
      a * (if z₁ = 0 then 0 else w₁ ^ 2 / z₁) + b * (if z₂ = 0 then 0 else w₂ ^ 2 / z₂) := by
  let t₁ : ℝ := if z₁ = 0 then 0 else w₁ ^ 2 / z₁
  let t₂ : ℝ := if z₂ = 0 then 0 else w₂ ^ 2 / z₂
  have ht₁_nn : 0 ≤ t₁ := by dsimp only [t₁]; split_ifs <;> first | exact le_rfl | positivity
  have ht₂_nn : 0 ≤ t₂ := by dsimp only [t₂]; split_ifs <;> first | exact le_rfl | positivity
  have hsq₁ : w₁ ^ 2 ≤ t₁ * z₁ := by
    rcases eq_or_lt_of_le hz₁ with h0 | hp
    · simp [← h0, hw₁ h0.symm]
    · dsimp only [t₁]; simp [hp.ne']
  have hsq₂ : w₂ ^ 2 ≤ t₂ * z₂ := by
    rcases eq_or_lt_of_le hz₂ with h0 | hp
    · simp [← h0, hw₂ h0.symm]
    · dsimp only [t₂]; simp [hp.ne']
  have hquad := quad_le_mul_convex_aux ha hb ht₁_nn hz₁ ht₂_nn hz₂ hsq₁ hsq₂
  by_cases hcomb : a * z₁ + b * z₂ = 0
  · simp only [hcomb, ↓reduceIte]; positivity
  · simp only [hcomb, ↓reduceIte]
    have hpos : 0 < a * z₁ + b * z₂ :=
      lt_of_le_of_ne (add_nonneg (mul_nonneg ha hz₁) (mul_nonneg hb hz₂)) (Ne.symm hcomb)
    exact (div_le_iff₀ hpos).mpr hquad

/-- Epigraph perspective upper bound on `(wP - wM)^2` in terms of `if z = 0 then 0 else w^2 / z`
when `0 ≤ zM`, `0 ≤ zP`, `zM + zP ≤ 1`, and `z = 0 → w = 0`. -/
theorem real_persp_quad_sub_nonneg_shared {d wM wP zM zP : ℝ} (hd0 : 0 ≤ d)
    (hzM : 0 ≤ zM) (hzP : 0 ≤ zP) (hzsum : zM + zP ≤ 1)
    (hM0 : zM = 0 → wM = 0) (hP0 : zP = 0 → wP = 0) :
    d * (wP - wM) ^ 2 ≤
        d * (if zP = 0 then 0 else wP ^ 2 / zP) + d * (if zM = 0 then 0 else wM ^ 2 / zM) ∧
      (1 / 2 : ℝ) * (wP - wM) ^ 2 ≤
        (1 / 2 : ℝ) *
          ((if zP = 0 then 0 else wP ^ 2 / zP) + (if zM = 0 then 0 else wM ^ 2 / zM)) := by
  let tP := if zP = 0 then 0 else wP ^ 2 / zP
  let tM := if zM = 0 then 0 else wM ^ 2 / zM
  have htP_nn : 0 ≤ tP := by dsimp only [tP]; split_ifs <;> first | exact le_rfl | positivity
  have htM_nn : 0 ≤ tM := by dsimp only [tM]; split_ifs <;> first | exact le_rfl | positivity
  have hsqP : wP ^ 2 ≤ tP * zP := by
    rcases eq_or_lt_of_le hzP with h0 | hp
    · simp [← h0, hP0 h0.symm]
    · dsimp only [tP]; simp [hp.ne']
  have hsqM : wM ^ 2 ≤ tM * zM := by
    rcases eq_or_lt_of_le hzM with h0 | hp
    · simp [← h0, hM0 h0.symm]
    · dsimp only [tM]; simp [hp.ne']
  exact real_persp_quad_sub_nonneg hd0 hzM hzP hzsum hsqM hsqP htM_nn htP_nn

/-- Strong convexity of `β ↦ (fR ... β).toReal` with modulus `tildeLam` on its effective domain
`{β | fR ... β < ⊤}`. -/
theorem convexOn_fR_minEigWeight {n p : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) {lam tildeLam μ : ℝ} (hμ : 0 ≤ μ) (hpos : 0 < tildeLam)
    (hlt : tildeLam < lam) (lM lP uM uP : Fin n → ℝ) :
    let d := minEigWeight X lam tildeLam
    let dom := {β : EuclideanSpace ℝ (Fin p) | fR X y lam μ lM lP uM uP d β < ⊤}
    Convex ℝ dom ∧
      StrongConvexOn dom tildeLam (fun β ↦ (fR X y lam μ lM lP uM uP d β).toReal) := by
  intro d dom
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ (minEigWeight_pos X hlt i).le
  have hf_nn : ∀ β, 0 ≤ fR X y lam μ lM lP uM uP d β := fun β ↦ by
    rw [fR]
    have h1 : (0 : EReal) ≤ (((lam / 2) * ‖β‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (by have : 0 < lam := hpos.trans hlt; positivity)
    have h2 : (0 : EReal) ≤ ∑ i, phi1D (residual X y β i) μ (lM i) (lP i) (uM i) (uP i) (d i) :=
      Finset.sum_nonneg fun i _ ↦ phi1D_nonneg hμ (hd_nn i)
    exact add_nonneg h1 h2
  have hne_bot : ∀ β, fR X y lam μ lM lP uM uP d β ≠ ⊥ :=
    fun β ↦ ne_bot_of_le_ne_bot EReal.zero_ne_bot (hf_nn β)
  have hcomb : ∀ β₁ ∈ dom, ∀ β₂ ∈ dom, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • β₁ + b • β₂ ∈ dom ∧
        (fR X y lam μ lM lP uM uP d (a • β₁ + b • β₂)).toReal ≤
          a * (fR X y lam μ lM lP uM uP d β₁).toReal +
            b * (fR X y lam μ lM lP uM uP d β₂).toReal -
            tildeLam / 2 * a * b * ‖β₁ - β₂‖ ^ 2 := by
    intro β₁ h1 β₂ h2 a b ha hb hab
    have hstep : ∀ ε > 0, fR X y lam μ lM lP uM uP d (a • β₁ + b • β₂) ≤
        ((a * (fR X y lam μ lM lP uM uP d β₁).toReal +
          b * (fR X y lam μ lM lP uM uP d β₂).toReal -
          tildeLam / 2 * a * b * ‖β₁ - β₂‖ ^ 2 + ε : ℝ) : EReal) := by
      intro ε hε
      have hpick : ∀ β ∈ dom, ∃ w z wM wP zM zP,
          IsPerspHARelaxFeasible X y μ β w z wM wP zM zP ∧
            (∀ i, lM i ≤ zM i ∧ zM i ≤ uM i ∧ lP i ≤ zP i ∧ zP i ≤ uP i) ∧
            (∀ i, zP i = 0 → wP i = 0) ∧ (∀ i, zM i = 0 → wM i = 0) ∧
            (perspHAObjReal X y lam μ d β w z wM wP zM zP : EReal) <
              fR X y lam μ lM lP uM uP d β + ((ε / 2 : ℝ) : EReal) := by
        intro β hβ
        have hf_eq := prop_fR_separable X y lam μ hμ lM lP uM uP d hd_nn β
        have hlt_top : fR X y lam μ lM lP uM uP d β <
            fR X y lam μ lM lP uM uP d β + ((ε / 2 : ℝ) : EReal) := by
          rw [← EReal.coe_toReal hβ.ne (hne_bot β), ← EReal.coe_add, EReal.coe_lt_coe_iff]
          linarith
        conv_lhs at hlt_top => rw [hf_eq]
        obtain ⟨v, ⟨w, z, wM, wP, zM, zP, hfeas, hbox, rfl⟩, hv⟩ := sInf_lt_iff.mp hlt_top
        have hv_ne_top : perspHAObj X y lam μ d β w z wM wP zM zP ≠ ⊤ := by
          have htop_r : fR X y lam μ lM lP uM uP d β + ((ε / 2 : ℝ) : EReal) < ⊤ :=
            EReal.add_lt_top hβ.ne (EReal.coe_ne_top _)
          exact (hv.trans htop_r).ne
        have hP0 : ∀ i, zP i = 0 → wP i = 0 := fun i hz0 ↦ by
          by_contra hne
          have htop_i : (d i : EReal) * perspSq (wP i) (zP i) = ⊤ := by
            rw [hz0, perspSq_zero_right_of_ne hne,
              EReal.coe_mul_top_of_pos (minEigWeight_pos X hlt i)]
          have hle_i : (d i : EReal) * perspSq (wP i) (zP i) ≤
              perspHAObj X y lam μ d β w z wM wP zM zP := by
            rw [perspHAObj_eq_sum_phi1DObj X y lam μ d β w z wM wP zM zP
              (fun j ↦ (hfeas.2.2.2.2 j).1) (fun j ↦ (hfeas.2.2.2.2 j).2)]
            have hsingle : (d i : EReal) * perspSq (wP i) (zP i) ≤
                phi1DObj (residual X y β i) μ (d i) (wM i) (wP i) (zM i) (zP i) := by
              rw [phi1DObj_def, htop_i, EReal.coe_add_top, EReal.top_add_of_ne_bot
                (ne_bot_of_le_ne_bot EReal.zero_ne_bot
                  (EReal.mul_nonneg (EReal.coe_nonneg.mpr (hd_nn i)) (perspSq_nonneg _ _)))]
            have hsum_le : phi1DObj (residual X y β i) μ (d i) (wM i) (wP i) (zM i) (zP i) ≤
                ∑ j, phi1DObj (residual X y β j) μ (d j) (wM j) (wP j) (zM j) (zP j) := by
              refine Finset.single_le_sum
                (f := fun j ↦ phi1DObj (residual X y β j) μ (d j) (wM j) (wP j) (zM j) (zP j))
                (fun j _ ↦ ?_) (Finset.mem_univ i)
              exact phi1DObj_nonneg hμ (hd_nn j) (hfeas.1 j).2.1.1 (hfeas.1 j).2.2.1
                (by linarith [(hfeas.2.2.2.2 j).1, (hfeas.1 j).1.2])
            exact hsingle.trans (hsum_le.trans (le_add_of_nonneg_left (EReal.coe_nonneg.mpr
              (by have : 0 < lam := hpos.trans hlt; positivity))))
          rw [htop_i] at hle_i; exact hv_ne_top (top_le_iff.mp hle_i)
        have hM0 : ∀ i, zM i = 0 → wM i = 0 := fun i hz0 ↦ by
          by_contra hne
          have htop_i : (d i : EReal) * perspSq (wM i) (zM i) = ⊤ := by
            rw [hz0, perspSq_zero_right_of_ne hne,
              EReal.coe_mul_top_of_pos (minEigWeight_pos X hlt i)]
          have hle_i : (d i : EReal) * perspSq (wM i) (zM i) ≤
              perspHAObj X y lam μ d β w z wM wP zM zP := by
            rw [perspHAObj_eq_sum_phi1DObj X y lam μ d β w z wM wP zM zP
              (fun j ↦ (hfeas.2.2.2.2 j).1) (fun j ↦ (hfeas.2.2.2.2 j).2)]
            have hsingle : (d i : EReal) * perspSq (wM i) (zM i) ≤
                phi1DObj (residual X y β i) μ (d i) (wM i) (wP i) (zM i) (zP i) := by
              rw [phi1DObj_def, htop_i, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
                ⟨EReal.coe_ne_bot _, ne_bot_of_le_ne_bot EReal.zero_ne_bot
                  (EReal.mul_nonneg (EReal.coe_nonneg.mpr (hd_nn i)) (perspSq_nonneg _ _))⟩)]
            have hsum_le : phi1DObj (residual X y β i) μ (d i) (wM i) (wP i) (zM i) (zP i) ≤
                ∑ j, phi1DObj (residual X y β j) μ (d j) (wM j) (wP j) (zM j) (zP j) := by
              refine Finset.single_le_sum
                (f := fun j ↦ phi1DObj (residual X y β j) μ (d j) (wM j) (wP j) (zM j) (zP j))
                (fun j _ ↦ ?_) (Finset.mem_univ i)
              exact phi1DObj_nonneg hμ (hd_nn j) (hfeas.1 j).2.1.1 (hfeas.1 j).2.2.1
                (by linarith [(hfeas.2.2.2.2 j).1, (hfeas.1 j).1.2])
            exact hsingle.trans (hsum_le.trans (le_add_of_nonneg_left (EReal.coe_nonneg.mpr
              (by have : 0 < lam := hpos.trans hlt; positivity))))
          rw [htop_i] at hle_i; exact hv_ne_top (top_le_iff.mp hle_i)
        rw [perspHAObj_eq_coe_real X y lam μ d β w z wM wP zM zP
          (fun i ↦ (hfeas.1 i).2.2.1) (fun i ↦ (hfeas.1 i).2.1.1) hP0 hM0] at hv
        exact ⟨w, z, wM, wP, zM, zP, hfeas, hbox, hP0, hM0, hv⟩
      obtain ⟨w₁, z₁, wM₁, wP₁, zM₁, zP₁, hfeas₁, hbox₁, hP₁, hM₁, hlt₁⟩ := hpick β₁ h1
      obtain ⟨w₂, z₂, wM₂, wP₂, zM₂, zP₂, hfeas₂, hbox₂, hP₂, hM₂, hlt₂⟩ := hpick β₂ h2
      let w := a • w₁ + b • w₂
      let z := a • z₁ + b • z₂
      let wM := a • wM₁ + b • wM₂
      let wP := a • wP₁ + b • wP₂
      let zM := a • zM₁ + b • zM₂
      let zP := a • zP₁ + b • zP₂
      have hfeas_c : IsPerspHARelaxFeasible X y μ (a • β₁ + b • β₂) w z wM wP zM zP :=
        ⟨fun i ↦ by
          simp only [z, zM, zP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact ⟨⟨by nlinarith [(hfeas₁.1 i).1.1, (hfeas₂.1 i).1.1],
            by nlinarith [(hfeas₁.1 i).1.2, (hfeas₂.1 i).1.2]⟩,
            ⟨by nlinarith [(hfeas₁.1 i).2.1.1, (hfeas₂.1 i).2.1.1],
              by nlinarith [(hfeas₁.1 i).2.1.2, (hfeas₂.1 i).2.1.2]⟩,
            ⟨by nlinarith [(hfeas₁.1 i).2.2.1, (hfeas₂.1 i).2.2.1],
              by nlinarith [(hfeas₁.1 i).2.2.2, (hfeas₂.1 i).2.2.2]⟩⟩,
          fun i ↦ by
            simp only [wM, wP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact ⟨by nlinarith [(hfeas₁.2.1 i).1, (hfeas₂.2.1 i).1],
              by nlinarith [(hfeas₁.2.1 i).2, (hfeas₂.2.1 i).2]⟩,
          fun i ↦ by
            simp only [wM, wP, zM, zP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact ⟨by nlinarith [(hfeas₁.2.2.1 i).1, (hfeas₂.2.2.1 i).1],
              by nlinarith [(hfeas₁.2.2.1 i).2, (hfeas₂.2.2.1 i).2]⟩,
          fun i ↦ by
            have hr_eq : residual X y (a • β₁ + b • β₂) i - w i =
                a * (residual X y β₁ i - w₁ i) + b * (residual X y β₂ i - w₂ i) := by
              simp only [residual_def, inner_add_right, real_inner_smul_right, w, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul]
              calc y i - (a * ⟪rowVec X i, β₁⟫_ℝ + b * ⟪rowVec X i, β₂⟫_ℝ) -
                    (a * w₁ i + b * w₂ i)
                  = (a + b) * y i - (a * ⟪rowVec X i, β₁⟫_ℝ + b * ⟪rowVec X i, β₂⟫_ℝ) -
                      (a * w₁ i + b * w₂ i) := by rw [hab, one_mul]
                _ = a * (y i - ⟪rowVec X i, β₁⟫_ℝ - w₁ i) +
                      b * (y i - ⟪rowVec X i, β₂⟫_ℝ - w₂ i) := by ring
            rw [hr_eq]
            calc |a * (residual X y β₁ i - w₁ i) + b * (residual X y β₂ i - w₂ i)|
                ≤ |a * (residual X y β₁ i - w₁ i)| + |b * (residual X y β₂ i - w₂ i)| :=
                  abs_add_le _ _
              _ = a * |residual X y β₁ i - w₁ i| + b * |residual X y β₂ i - w₂ i| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
              _ ≤ a * (Real.sqrt (2 * μ) * (1 - zM₁ i - zP₁ i)) +
                    b * (Real.sqrt (2 * μ) * (1 - zM₂ i - zP₂ i)) :=
                  add_le_add (mul_le_mul_of_nonneg_left (hfeas₁.2.2.2.1 i) ha)
                    (mul_le_mul_of_nonneg_left (hfeas₂.2.2.2.1 i) hb)
              _ = Real.sqrt (2 * μ) * (1 - zM i - zP i) := by
                  simp only [zM, zP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                  calc a * (Real.sqrt (2 * μ) * (1 - zM₁ i - zP₁ i)) +
                        b * (Real.sqrt (2 * μ) * (1 - zM₂ i - zP₂ i))
                      = Real.sqrt (2 * μ) * ((a + b) - (a * zM₁ i + b * zM₂ i) -
                          (a * zP₁ i + b * zP₂ i)) := by ring
                    _ = Real.sqrt (2 * μ) * (1 - (a * zM₁ i + b * zM₂ i) -
                          (a * zP₁ i + b * zP₂ i)) := by rw [hab],
          fun i ↦ ⟨by simp [z, zP, zM, (hfeas₁.2.2.2.2 i).1, (hfeas₂.2.2.2.2 i).1]; ring,
            by simp [w, wP, wM, (hfeas₁.2.2.2.2 i).2, (hfeas₂.2.2.2.2 i).2]; ring⟩⟩
      have hbox_c : ∀ i, lM i ≤ zM i ∧ zM i ≤ uM i ∧ lP i ≤ zP i ∧ zP i ≤ uP i := fun i ↦ by
        simp only [zM, zP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ⟨?_, ?_, ?_, ?_⟩
        · calc lM i = a * lM i + b * lM i := by rw [← add_mul, hab, one_mul]
            _ ≤ a * zM₁ i + b * zM₂ i :=
                add_le_add (mul_le_mul_of_nonneg_left (hbox₁ i).1 ha)
                  (mul_le_mul_of_nonneg_left (hbox₂ i).1 hb)
        · calc a * zM₁ i + b * zM₂ i ≤ a * uM i + b * uM i :=
                add_le_add (mul_le_mul_of_nonneg_left (hbox₁ i).2.1 ha)
                  (mul_le_mul_of_nonneg_left (hbox₂ i).2.1 hb)
            _ = uM i := by rw [← add_mul, hab, one_mul]
        · calc lP i = a * lP i + b * lP i := by rw [← add_mul, hab, one_mul]
            _ ≤ a * zP₁ i + b * zP₂ i :=
                add_le_add (mul_le_mul_of_nonneg_left (hbox₁ i).2.2.1 ha)
                  (mul_le_mul_of_nonneg_left (hbox₂ i).2.2.1 hb)
        · calc a * zP₁ i + b * zP₂ i ≤ a * uP i + b * uP i :=
                add_le_add (mul_le_mul_of_nonneg_left (hbox₁ i).2.2.2 ha)
                  (mul_le_mul_of_nonneg_left (hbox₂ i).2.2.2 hb)
            _ = uP i := by rw [← add_mul, hab, one_mul]
      have hPc : ∀ i, zP i = 0 → wP i = 0 := fun i hz0 ↦ by
        simp only [zP, wP, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz0 ⊢
        have hza : a * zP₁ i = 0 := by nlinarith [(hfeas₁.1 i).2.2.1, (hfeas₂.1 i).2.2.1]
        have hzb : b * zP₂ i = 0 := by nlinarith [(hfeas₁.1 i).2.2.1, (hfeas₂.1 i).2.2.1]
        rcases mul_eq_zero.mp hza with rfl | h0 <;> rcases mul_eq_zero.mp hzb with rfl | h0' <;>
          simp_all [hP₁ i, hP₂ i]
      have hMc : ∀ i, zM i = 0 → wM i = 0 := fun i hz0 ↦ by
        simp only [zM, wM, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz0 ⊢
        have hza : a * zM₁ i = 0 := by nlinarith [(hfeas₁.1 i).2.1.1, (hfeas₂.1 i).2.1.1]
        have hzb : b * zM₂ i = 0 := by nlinarith [(hfeas₁.1 i).2.1.1, (hfeas₂.1 i).2.1.1]
        rcases mul_eq_zero.mp hza with rfl | h0 <;> rcases mul_eq_zero.mp hzb with rfl | h0' <;>
          simp_all [hM₁ i, hM₂ i]
      have hsc_tq := (convexOn_joint_shifted_tildeQuadPart X y hlt).2 (mem_univ (β₁, w₁))
        (mem_univ (β₂, w₂)) ha hb hab
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hsc_tq
      have hnorm_id : tildeLam / 2 * ‖a • β₁ + b • β₂‖ ^ 2 =
          a * (tildeLam / 2 * ‖β₁‖ ^ 2) + b * (tildeLam / 2 * ‖β₂‖ ^ 2) -
            tildeLam / 2 * a * b * ‖β₁ - β₂‖ ^ 2 := by
        have hnorm : ‖a • β₁ + b • β₂‖ ^ 2 =
            a * ‖β₁‖ ^ 2 + b * ‖β₂‖ ^ 2 - a * b * ‖β₁ - β₂‖ ^ 2 := by
          simp only [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left,
            real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
            abs_of_nonneg hb, mul_pow]
          have h1a : a - a ^ 2 = a * b := by nlinarith
          have h1b : b - b ^ 2 = a * b := by nlinarith
          nlinarith
        rw [hnorm]; ring
      have hpersp_c : perspHAObjReal X y lam μ d (a • β₁ + b • β₂) w z wM wP zM zP ≤
          a * perspHAObjReal X y lam μ d β₁ w₁ z₁ wM₁ wP₁ zM₁ zP₁ +
            b * perspHAObjReal X y lam μ d β₂ w₂ z₂ wM₂ wP₂ zM₂ zP₂ -
            tildeLam / 2 * a * b * ‖β₁ - β₂‖ ^ 2 := by
        have hsum_le : ∑ i, (μ * z i + d i * (if zP i = 0 then 0 else (wP i) ^ 2 / zP i) +
              d i * (if zM i = 0 then 0 else (wM i) ^ 2 / zM i)) ≤
            a * ∑ i, (μ * z₁ i + d i * (if zP₁ i = 0 then 0 else (wP₁ i) ^ 2 / zP₁ i) +
              d i * (if zM₁ i = 0 then 0 else (wM₁ i) ^ 2 / zM₁ i)) +
            b * ∑ i, (μ * z₂ i + d i * (if zP₂ i = 0 then 0 else (wP₂ i) ^ 2 / zP₂ i) +
              d i * (if zM₂ i = 0 then 0 else (wM₂ i) ^ 2 / zM₂ i)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hzp_c := realPersp_convex_step ha hb (hfeas₁.1 i).2.2.1 (hfeas₂.1 i).2.2.1
            (hP₁ i) (hP₂ i)
          have hzm_c := realPersp_convex_step ha hb (hfeas₁.1 i).2.1.1 (hfeas₂.1 i).2.1.1
            (hM₁ i) (hM₂ i)
          have hz_lin : μ * z i = a * (μ * z₁ i) + b * (μ * z₂ i) := by
            simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          have hdi : 0 ≤ d i := hd_nn i
          have h1 := mul_le_mul_of_nonneg_left hzp_c hdi
          have h2 := mul_le_mul_of_nonneg_left hzm_c hdi
          simp only [zP, zM, wP, wM, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
          linarith [hz_lin, h1, h2]
        dsimp only [perspHAObjReal]
        linarith [hsc_tq, hnorm_id, hsum_le]
      have hcoe_lt : ∀ {β} {r : ℝ},
          (r : EReal) < fR X y lam μ lM lP uM uP d β + ((ε / 2 : ℝ) : EReal) →
          β ∈ dom → r < (fR X y lam μ lM lP uM uP d β).toReal + ε / 2 := by
        intro β r hlt hdom
        rw [← EReal.coe_toReal hdom.ne (hne_bot β), ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt
        exact hlt
      have hr₁ := hcoe_lt hlt₁ h1
      have hr₂ := hcoe_lt hlt₂ h2
      have hle_fR : fR X y lam μ lM lP uM uP d (a • β₁ + b • β₂) ≤
          (perspHAObjReal X y lam μ d (a • β₁ + b • β₂) w z wM wP zM zP : EReal) := by
        rw [prop_fR_separable X y lam μ hμ lM lP uM uP d hd_nn,
          ← perspHAObj_eq_coe_real X y lam μ d (a • β₁ + b • β₂) w z wM wP zM zP
            (fun i ↦ (hfeas_c.1 i).2.2.1) (fun i ↦ (hfeas_c.1 i).2.1.1) hPc hMc]
        exact sInf_le ⟨w, z, wM, wP, zM, zP, hfeas_c, hbox_c, rfl⟩
      refine hle_fR.trans (EReal.coe_le_coe_iff.mpr ?_)
      nlinarith [hpersp_c, hr₁, hr₂]
    have hle1 := hstep 1 zero_lt_one
    have hdom_comb : a • β₁ + b • β₂ ∈ dom := hle1.trans_lt (EReal.coe_lt_top _)
    refine ⟨hdom_comb, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    have hle := hstep ε hε
    rw [← EReal.coe_toReal hdom_comb.ne (hne_bot _), EReal.coe_le_coe_iff] at hle
    exact hle
  refine ⟨fun β₁ h1 β₂ h2 a b ha hb hab ↦ (hcomb β₁ h1 β₂ h2 a b ha hb hab).1,
    fun β₁ h1 β₂ h2 a b ha hb hab ↦ (hcomb β₁ h1 β₂ h2 a b ha hb hab).1,
    fun β₁ h1 β₂ h2 a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h := (hcomb β₁ h1 β₂ h2 a b ha hb hab).2
  linarith

private lemma convexOn_joint_tildeQuadPart_of_posSemidef {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {lam : ℝ} {d : Fin n → ℝ}
    (hpsd : (tildeSigmaMatrix X lam d).PosSemidef) :
    ConvexOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin p) × (Fin n → ℝ) ↦
      tildeQuadPart X y lam d q.1 q.2) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  let M := tildeSigmaMatrix X lam d
  let u : Fin p ⊕ Fin n → ℝ := q₁.1.ofLp ⊕ᵥ q₁.2
  let v : Fin p ⊕ Fin n → ℝ := q₂.1.ofLp ⊕ᵥ q₂.2
  have hcomb : ((a • q₁.1 + b • q₂.1).ofLp ⊕ᵥ (a • q₁.2 + b • q₂.2)) = a • u + b • v := by
    ext k; rcases k with j | i <;> simp [u, v]
  have hsymm : dotProduct u (M *ᵥ v) = dotProduct v (M *ᵥ u) := by
    have hMT : Mᵀ = M := hpsd.isHermitian.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, dotProduct_comm]
  have hdiff_nn : 0 ≤ dotProduct (u - v) (M *ᵥ (u - v)) := by
    simpa [M] using hpsd.dotProduct_mulVec_nonneg (u - v)
  have hexp : dotProduct (a • u + b • v) (M *ᵥ (a • u + b • v)) =
      a ^ 2 * dotProduct u (M *ᵥ u) + 2 * a * b * dotProduct u (M *ᵥ v) +
        b ^ 2 * dotProduct v (M *ᵥ v) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      add_dotProduct, smul_dotProduct, smul_eq_mul, hsymm]; ring
  have hdiff_eq : dotProduct (u - v) (M *ᵥ (u - v)) =
      dotProduct u (M *ᵥ u) - 2 * dotProduct u (M *ᵥ v) + dotProduct v (M *ᵥ v) := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsymm]; ring
  have hquad_le : (1 / 2 : ℝ) * dotProduct (a • u + b • v) (M *ᵥ (a • u + b • v)) ≤
      a * ((1 / 2 : ℝ) * dotProduct u (M *ᵥ u)) + b * ((1 / 2 : ℝ) * dotProduct v (M *ᵥ v)) := by
    have hlin : a * ((1 / 2 : ℝ) * dotProduct u (M *ᵥ u)) +
        b * ((1 / 2 : ℝ) * dotProduct v (M *ᵥ v)) -
        (1 / 2 : ℝ) * dotProduct (a • u + b • v) (M *ᵥ (a • u + b • v)) =
        (1 / 2 : ℝ) * a * b * dotProduct (u - v) (M *ᵥ (u - v)) := by
      rw [hexp, hdiff_eq, show a = 1 - b by linarith, show b = 1 - (1 - b) by linarith]
      ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * a * b * dotProduct (u - v) (M *ᵥ (u - v)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ha) hb) hdiff_nn
    linarith
  dsimp only
  simp only [tildeQuadPart_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul]
  rw [hcomb]
  have haff : a * ((1 / 2 : ℝ) * (∑ i, (y i) ^ 2) - ∑ i, y i * (⟪rowVec X i, q₁.1⟫_ℝ + q₁.2 i)) +
      b * ((1 / 2 : ℝ) * (∑ i, (y i) ^ 2) - ∑ i, y i * (⟪rowVec X i, q₂.1⟫_ℝ + q₂.2 i)) =
      (1 / 2 : ℝ) * (∑ i, (y i) ^ 2) -
        ∑ i, y i * (⟪rowVec X i, a • q₁.1 + b • q₂.1⟫_ℝ + (a • q₁.2 + b • q₂.2) i) := by
    simp only [inner_add_right, real_inner_smul_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc : a * ((1 / 2 : ℝ) * ∑ i, (y i) ^ 2) + b * ((1 / 2 : ℝ) * ∑ i, (y i) ^ 2) =
        (1 / 2 : ℝ) * ∑ i, (y i) ^ 2 := by rw [← add_mul, hab, one_mul]
    have hs : a * ∑ i, y i * (⟪rowVec X i, q₁.1⟫_ℝ + q₁.2 i) +
        b * ∑ i, y i * (⟪rowVec X i, q₂.1⟫_ℝ + q₂.2 i) =
        ∑ i, y i * (a * ⟪rowVec X i, q₁.1⟫_ℝ + b * ⟪rowVec X i, q₂.1⟫_ℝ +
          (a * q₁.2 i + b * q₂.2 i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hc, hs]
  dsimp only [M] at hquad_le
  linarith [hquad_le, haff]

private lemma perspHAObj_eq_coe_real_of_d_ne_zero {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (w z wM wP zM zP : Fin n → ℝ) (hzP : ∀ i, 0 ≤ zP i) (hzM : ∀ i, 0 ≤ zM i)
    (hP : ∀ i, d i ≠ 0 → zP i = 0 → wP i = 0) (hM : ∀ i, d i ≠ 0 → zM i = 0 → wM i = 0) :
    perspHAObj X y lam μ d β w z wM wP zM zP =
      (perspHAObjReal X y lam μ d β w z wM wP zM zP : EReal) := by
  have htP : ∀ i, (d i : EReal) * perspSq (wP i) (zP i) =
      ((d i * (if zP i = 0 then 0 else (wP i) ^ 2 / zP i) : ℝ) : EReal) := fun i ↦ by
    by_cases hdi : d i = 0
    · simp [hdi]
    · rcases eq_or_lt_of_le (hzP i) with h0 | hpos
      · simp [← h0, hP i hdi h0.symm]
      · simp [hpos.ne', perspSq_of_pos hpos, EReal.coe_mul]
  have htM : ∀ i, (d i : EReal) * perspSq (wM i) (zM i) =
      ((d i * (if zM i = 0 then 0 else (wM i) ^ 2 / zM i) : ℝ) : EReal) := fun i ↦ by
    by_cases hdi : d i = 0
    · simp [hdi]
    · rcases eq_or_lt_of_le (hzM i) with h0 | hpos
      · simp [← h0, hM i hdi h0.symm]
      · simp [hpos.ne', perspSq_of_pos hpos, EReal.coe_mul]
  rw [perspHAObj_def, perspHAObjReal, EReal.coe_add]
  congr 1; rw [← ereal_coe_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [htP i, htM i]
  norm_cast

/-- Convexity of `β ↦ (fR X y lam μ lM lP uM uP d β).toReal` on its effective domain whenever
`0 ≤ μ`, `∀ i, 0 ≤ d i`, and `tildeSigmaMatrix X lam d` is positive semidefinite. -/
theorem convexOn_fR_of_posSemidef {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) {lam μ : ℝ} (hμ : 0 ≤ μ) (lM lP uM uP : Fin n → ℝ)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (hpsd : (tildeSigmaMatrix X lam d).PosSemidef) :
    let dom := {β : EuclideanSpace ℝ (Fin p) | fR X y lam μ lM lP uM uP d β < ⊤}
    Convex ℝ dom ∧
      ConvexOn ℝ dom (fun β ↦ (fR X y lam μ lM lP uM uP d β).toReal) := by
  intro dom
  have hne_bot : ∀ β, fR X y lam μ lM lP uM uP d β ≠ ⊥ := fun β ↦ by
    rw [fR]
    have h2 : (0 : EReal) ≤ ∑ i, phi1D (residual X y β i) μ (lM i) (lP i) (uM i) (uP i) (d i) :=
      Finset.sum_nonneg fun i _ ↦ phi1D_nonneg hμ (hd i)
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_add_of_nonneg_right h2)
  have hcomb : ∀ β₁ ∈ dom, ∀ β₂ ∈ dom, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • β₁ + b • β₂ ∈ dom ∧
        (fR X y lam μ lM lP uM uP d (a • β₁ + b • β₂)).toReal ≤
          a * (fR X y lam μ lM lP uM uP d β₁).toReal +
            b * (fR X y lam μ lM lP uM uP d β₂).toReal := by
    intro β₁ h1 β₂ h2 a b ha hb hab
    have hstep : ∀ ε > 0, fR X y lam μ lM lP uM uP d (a • β₁ + b • β₂) ≤
        ((a * (fR X y lam μ lM lP uM uP d β₁).toReal +
          b * (fR X y lam μ lM lP uM uP d β₂).toReal + ε : ℝ) : EReal) := by
      intro ε hε
      have hpick : ∀ β ∈ dom, ∃ w z wM wP zM zP,
          IsPerspHARelaxFeasible X y μ β w z wM wP zM zP ∧
            (∀ i, lM i ≤ zM i ∧ zM i ≤ uM i ∧ lP i ≤ zP i ∧ zP i ≤ uP i) ∧
            (∀ i, d i ≠ 0 → zP i = 0 → wP i = 0) ∧
            (∀ i, d i ≠ 0 → zM i = 0 → wM i = 0) ∧
            (perspHAObjReal X y lam μ d β w z wM wP zM zP : EReal) <
              fR X y lam μ lM lP uM uP d β + ((ε / 2 : ℝ) : EReal) := by
        intro β hβ
        have hf_eq := prop_fR_separable X y lam μ hμ lM lP uM uP d hd β
        have hlt_top : fR X y lam μ lM lP uM uP d β <
            fR X y lam μ lM lP uM uP d β + ((ε / 2 : ℝ) : EReal) := by
          rw [← EReal.coe_toReal hβ.ne (hne_bot β), ← EReal.coe_add, EReal.coe_lt_coe_iff]
          linarith
        conv_lhs at hlt_top => rw [hf_eq]
        obtain ⟨v, ⟨w, z, wM, wP, zM, zP, hfeas, hbox, rfl⟩, hv⟩ := sInf_lt_iff.mp hlt_top
        have hv_ne_top : perspHAObj X y lam μ d β w z wM wP zM zP ≠ ⊤ := by
          have htop_r : fR X y lam μ lM lP uM uP d β + ((ε / 2 : ℝ) : EReal) < ⊤ :=
            EReal.add_lt_top hβ.ne (EReal.coe_ne_top _)
          exact (hv.trans htop_r).ne
        have hP0 : ∀ i, d i ≠ 0 → zP i = 0 → wP i = 0 := fun i hdi hz0 ↦ by
          by_contra hne
          have hdi_pos : 0 < d i := lt_of_le_of_ne (hd i) hdi.symm
          have htop_i : (d i : EReal) * perspSq (wP i) (zP i) = ⊤ := by
            rw [hz0, perspSq_zero_right_of_ne hne, EReal.coe_mul_top_of_pos hdi_pos]
          have hphi_top : phi1DObj (residual X y β i) μ (d i) (wM i) (wP i) (zM i) (zP i) = ⊤ := by
            rw [phi1DObj_def, htop_i, EReal.coe_add_top, EReal.top_add_of_ne_bot
              (ne_bot_of_le_ne_bot EReal.zero_ne_bot
                (EReal.mul_nonneg (EReal.coe_nonneg.mpr (hd i)) (perspSq_nonneg _ _)))]
          have hsum_top : ∑ j, phi1DObj (residual X y β j) μ (d j) (wM j) (wP j) (zM j) (zP j) =
              ⊤ := by
            refine top_le_iff.mp (hphi_top ▸ Finset.single_le_sum
              (f := fun j ↦ phi1DObj (residual X y β j) μ (d j) (wM j) (wP j) (zM j) (zP j))
              (fun j _ ↦ ?_) (Finset.mem_univ i))
            exact phi1DObj_nonneg hμ (hd j) (hfeas.1 j).2.1.1 (hfeas.1 j).2.2.1
              (by linarith [(hfeas.2.2.2.2 j).1, (hfeas.1 j).1.2])
          have hobj_top : perspHAObj X y lam μ d β w z wM wP zM zP = ⊤ := by
            rw [perspHAObj_eq_sum_phi1DObj X y lam μ d β w z wM wP zM zP
              (fun j ↦ (hfeas.2.2.2.2 j).1) (fun j ↦ (hfeas.2.2.2.2 j).2), hsum_top,
              EReal.coe_add_top]
          exact hv_ne_top hobj_top
        have hM0 : ∀ i, d i ≠ 0 → zM i = 0 → wM i = 0 := fun i hdi hz0 ↦ by
          by_contra hne
          have hdi_pos : 0 < d i := lt_of_le_of_ne (hd i) hdi.symm
          have htop_i : (d i : EReal) * perspSq (wM i) (zM i) = ⊤ := by
            rw [hz0, perspSq_zero_right_of_ne hne, EReal.coe_mul_top_of_pos hdi_pos]
          have hphi_top : phi1DObj (residual X y β i) μ (d i) (wM i) (wP i) (zM i) (zP i) = ⊤ := by
            rw [phi1DObj_def, htop_i, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
              ⟨EReal.coe_ne_bot _, ne_bot_of_le_ne_bot EReal.zero_ne_bot
                (EReal.mul_nonneg (EReal.coe_nonneg.mpr (hd i)) (perspSq_nonneg _ _))⟩)]
          have hsum_top : ∑ j, phi1DObj (residual X y β j) μ (d j) (wM j) (wP j) (zM j) (zP j) =
              ⊤ := by
            refine top_le_iff.mp (hphi_top ▸ Finset.single_le_sum
              (f := fun j ↦ phi1DObj (residual X y β j) μ (d j) (wM j) (wP j) (zM j) (zP j))
              (fun j _ ↦ ?_) (Finset.mem_univ i))
            exact phi1DObj_nonneg hμ (hd j) (hfeas.1 j).2.1.1 (hfeas.1 j).2.2.1
              (by linarith [(hfeas.2.2.2.2 j).1, (hfeas.1 j).1.2])
          have hobj_top : perspHAObj X y lam μ d β w z wM wP zM zP = ⊤ := by
            rw [perspHAObj_eq_sum_phi1DObj X y lam μ d β w z wM wP zM zP
              (fun j ↦ (hfeas.2.2.2.2 j).1) (fun j ↦ (hfeas.2.2.2.2 j).2), hsum_top,
              EReal.coe_add_top]
          exact hv_ne_top hobj_top
        rw [perspHAObj_eq_coe_real_of_d_ne_zero X y lam μ d β w z wM wP zM zP
          (fun i ↦ (hfeas.1 i).2.2.1) (fun i ↦ (hfeas.1 i).2.1.1) hP0 hM0] at hv
        exact ⟨w, z, wM, wP, zM, zP, hfeas, hbox, hP0, hM0, hv⟩
      obtain ⟨w₁, z₁, wM₁, wP₁, zM₁, zP₁, hfeas₁, hbox₁, hP₁, hM₁, hlt₁⟩ := hpick β₁ h1
      obtain ⟨w₂, z₂, wM₂, wP₂, zM₂, zP₂, hfeas₂, hbox₂, hP₂, hM₂, hlt₂⟩ := hpick β₂ h2
      let w := a • w₁ + b • w₂
      let z := a • z₁ + b • z₂
      let wM := a • wM₁ + b • wM₂
      let wP := a • wP₁ + b • wP₂
      let zM := a • zM₁ + b • zM₂
      let zP := a • zP₁ + b • zP₂
      have hfeas_c : IsPerspHARelaxFeasible X y μ (a • β₁ + b • β₂) w z wM wP zM zP :=
        ⟨fun i ↦ by
          simp only [z, zM, zP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact ⟨⟨by nlinarith [(hfeas₁.1 i).1.1, (hfeas₂.1 i).1.1],
            by nlinarith [(hfeas₁.1 i).1.2, (hfeas₂.1 i).1.2]⟩,
            ⟨by nlinarith [(hfeas₁.1 i).2.1.1, (hfeas₂.1 i).2.1.1],
              by nlinarith [(hfeas₁.1 i).2.1.2, (hfeas₂.1 i).2.1.2]⟩,
            ⟨by nlinarith [(hfeas₁.1 i).2.2.1, (hfeas₂.1 i).2.2.1],
              by nlinarith [(hfeas₁.1 i).2.2.2, (hfeas₂.1 i).2.2.2]⟩⟩,
          fun i ↦ by
            simp only [wM, wP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact ⟨by nlinarith [(hfeas₁.2.1 i).1, (hfeas₂.2.1 i).1],
              by nlinarith [(hfeas₁.2.1 i).2, (hfeas₂.2.1 i).2]⟩,
          fun i ↦ by
            simp only [wM, wP, zM, zP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact ⟨by nlinarith [(hfeas₁.2.2.1 i).1, (hfeas₂.2.2.1 i).1],
              by nlinarith [(hfeas₁.2.2.1 i).2, (hfeas₂.2.2.1 i).2]⟩,
          fun i ↦ by
            have hr_eq : residual X y (a • β₁ + b • β₂) i - w i =
                a * (residual X y β₁ i - w₁ i) + b * (residual X y β₂ i - w₂ i) := by
              simp only [residual_def, inner_add_right, real_inner_smul_right, w, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul]
              calc y i - (a * ⟪rowVec X i, β₁⟫_ℝ + b * ⟪rowVec X i, β₂⟫_ℝ) -
                    (a * w₁ i + b * w₂ i)
                  = (a + b) * y i - (a * ⟪rowVec X i, β₁⟫_ℝ + b * ⟪rowVec X i, β₂⟫_ℝ) -
                      (a * w₁ i + b * w₂ i) := by rw [hab, one_mul]
                _ = a * (y i - ⟪rowVec X i, β₁⟫_ℝ - w₁ i) +
                      b * (y i - ⟪rowVec X i, β₂⟫_ℝ - w₂ i) := by ring
            rw [hr_eq]
            calc |a * (residual X y β₁ i - w₁ i) + b * (residual X y β₂ i - w₂ i)|
                ≤ |a * (residual X y β₁ i - w₁ i)| + |b * (residual X y β₂ i - w₂ i)| :=
                  abs_add_le _ _
              _ = a * |residual X y β₁ i - w₁ i| + b * |residual X y β₂ i - w₂ i| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
              _ ≤ a * (Real.sqrt (2 * μ) * (1 - zM₁ i - zP₁ i)) +
                    b * (Real.sqrt (2 * μ) * (1 - zM₂ i - zP₂ i)) :=
                  add_le_add (mul_le_mul_of_nonneg_left (hfeas₁.2.2.2.1 i) ha)
                    (mul_le_mul_of_nonneg_left (hfeas₂.2.2.2.1 i) hb)
              _ = Real.sqrt (2 * μ) * (1 - zM i - zP i) := by
                  simp only [zM, zP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                  calc a * (Real.sqrt (2 * μ) * (1 - zM₁ i - zP₁ i)) +
                        b * (Real.sqrt (2 * μ) * (1 - zM₂ i - zP₂ i))
                      = Real.sqrt (2 * μ) * ((a + b) - (a * zM₁ i + b * zM₂ i) -
                          (a * zP₁ i + b * zP₂ i)) := by ring
                    _ = Real.sqrt (2 * μ) * (1 - (a * zM₁ i + b * zM₂ i) -
                          (a * zP₁ i + b * zP₂ i)) := by rw [hab],
          fun i ↦ ⟨by simp [z, zP, zM, (hfeas₁.2.2.2.2 i).1, (hfeas₂.2.2.2.2 i).1]; ring,
            by simp [w, wP, wM, (hfeas₁.2.2.2.2 i).2, (hfeas₂.2.2.2.2 i).2]; ring⟩⟩
      have hbox_c : ∀ i, lM i ≤ zM i ∧ zM i ≤ uM i ∧ lP i ≤ zP i ∧ zP i ≤ uP i := fun i ↦ by
        simp only [zM, zP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ⟨?_, ?_, ?_, ?_⟩
        · calc lM i = a * lM i + b * lM i := by rw [← add_mul, hab, one_mul]
            _ ≤ a * zM₁ i + b * zM₂ i :=
                add_le_add (mul_le_mul_of_nonneg_left (hbox₁ i).1 ha)
                  (mul_le_mul_of_nonneg_left (hbox₂ i).1 hb)
        · calc a * zM₁ i + b * zM₂ i ≤ a * uM i + b * uM i :=
                add_le_add (mul_le_mul_of_nonneg_left (hbox₁ i).2.1 ha)
                  (mul_le_mul_of_nonneg_left (hbox₂ i).2.1 hb)
            _ = uM i := by rw [← add_mul, hab, one_mul]
        · calc lP i = a * lP i + b * lP i := by rw [← add_mul, hab, one_mul]
            _ ≤ a * zP₁ i + b * zP₂ i :=
                add_le_add (mul_le_mul_of_nonneg_left (hbox₁ i).2.2.1 ha)
                  (mul_le_mul_of_nonneg_left (hbox₂ i).2.2.1 hb)
        · calc a * zP₁ i + b * zP₂ i ≤ a * uP i + b * uP i :=
                add_le_add (mul_le_mul_of_nonneg_left (hbox₁ i).2.2.2 ha)
                  (mul_le_mul_of_nonneg_left (hbox₂ i).2.2.2 hb)
            _ = uP i := by rw [← add_mul, hab, one_mul]
      have hPc : ∀ i, d i ≠ 0 → zP i = 0 → wP i = 0 := fun i hdi hz0 ↦ by
        simp only [zP, wP, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz0 ⊢
        have hza : a * zP₁ i = 0 := by nlinarith [(hfeas₁.1 i).2.2.1, (hfeas₂.1 i).2.2.1]
        have hzb : b * zP₂ i = 0 := by nlinarith [(hfeas₁.1 i).2.2.1, (hfeas₂.1 i).2.2.1]
        rcases mul_eq_zero.mp hza with rfl | h0 <;> rcases mul_eq_zero.mp hzb with rfl | h0' <;>
          simp_all [hP₁ i hdi, hP₂ i hdi]
      have hMc : ∀ i, d i ≠ 0 → zM i = 0 → wM i = 0 := fun i hdi hz0 ↦ by
        simp only [zM, wM, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz0 ⊢
        have hza : a * zM₁ i = 0 := by nlinarith [(hfeas₁.1 i).2.1.1, (hfeas₂.1 i).2.1.1]
        have hzb : b * zM₂ i = 0 := by nlinarith [(hfeas₁.1 i).2.1.1, (hfeas₂.1 i).2.1.1]
        rcases mul_eq_zero.mp hza with rfl | h0 <;> rcases mul_eq_zero.mp hzb with rfl | h0' <;>
          simp_all [hM₁ i hdi, hM₂ i hdi]
      have hsc_tq := (convexOn_joint_tildeQuadPart_of_posSemidef X y hpsd).2 (mem_univ (β₁, w₁))
        (mem_univ (β₂, w₂)) ha hb hab
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hsc_tq
      have hpersp_c : perspHAObjReal X y lam μ d (a • β₁ + b • β₂) w z wM wP zM zP ≤
          a * perspHAObjReal X y lam μ d β₁ w₁ z₁ wM₁ wP₁ zM₁ zP₁ +
            b * perspHAObjReal X y lam μ d β₂ w₂ z₂ wM₂ wP₂ zM₂ zP₂ := by
        have hsum_le : ∑ i, (μ * z i + d i * (if zP i = 0 then 0 else (wP i) ^ 2 / zP i) +
              d i * (if zM i = 0 then 0 else (wM i) ^ 2 / zM i)) ≤
            a * ∑ i, (μ * z₁ i + d i * (if zP₁ i = 0 then 0 else (wP₁ i) ^ 2 / zP₁ i) +
              d i * (if zM₁ i = 0 then 0 else (wM₁ i) ^ 2 / zM₁ i)) +
            b * ∑ i, (μ * z₂ i + d i * (if zP₂ i = 0 then 0 else (wP₂ i) ^ 2 / zP₂ i) +
              d i * (if zM₂ i = 0 then 0 else (wM₂ i) ^ 2 / zM₂ i)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hz_lin : μ * z i = a * (μ * z₁ i) + b * (μ * z₂ i) := by
            simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rcases eq_or_lt_of_le (hd i) with hdi0 | hdi_pos
          · simp only [← hdi0, zero_mul, add_zero]; linarith
          · have hzp_c := realPersp_convex_step ha hb (hfeas₁.1 i).2.2.1 (hfeas₂.1 i).2.2.1
              (hP₁ i hdi_pos.ne') (hP₂ i hdi_pos.ne')
            have hzm_c := realPersp_convex_step ha hb (hfeas₁.1 i).2.1.1 (hfeas₂.1 i).2.1.1
              (hM₁ i hdi_pos.ne') (hM₂ i hdi_pos.ne')
            have h1 := mul_le_mul_of_nonneg_left hzp_c hdi_pos.le
            have h2 := mul_le_mul_of_nonneg_left hzm_c hdi_pos.le
            simp only [zP, zM, wP, wM, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
            linarith [hz_lin, h1, h2]
        dsimp only [perspHAObjReal]
        linarith [hsc_tq, hsum_le]
      have hcoe_lt : ∀ {β} {r : ℝ},
          (r : EReal) < fR X y lam μ lM lP uM uP d β + ((ε / 2 : ℝ) : EReal) →
          β ∈ dom → r < (fR X y lam μ lM lP uM uP d β).toReal + ε / 2 := by
        intro β r hlt hdom
        rw [← EReal.coe_toReal hdom.ne (hne_bot β), ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt
        exact hlt
      have hr₁ := hcoe_lt hlt₁ h1
      have hr₂ := hcoe_lt hlt₂ h2
      have hle_fR : fR X y lam μ lM lP uM uP d (a • β₁ + b • β₂) ≤
          (perspHAObjReal X y lam μ d (a • β₁ + b • β₂) w z wM wP zM zP : EReal) := by
        rw [prop_fR_separable X y lam μ hμ lM lP uM uP d hd,
          ← perspHAObj_eq_coe_real_of_d_ne_zero X y lam μ d (a • β₁ + b • β₂) w z wM wP zM zP
            (fun i ↦ (hfeas_c.1 i).2.2.1) (fun i ↦ (hfeas_c.1 i).2.1.1) hPc hMc]
        exact sInf_le ⟨w, z, wM, wP, zM, zP, hfeas_c, hbox_c, rfl⟩
      refine hle_fR.trans (EReal.coe_le_coe_iff.mpr ?_)
      nlinarith [hpersp_c, hr₁, hr₂]
    have hle1 := hstep 1 zero_lt_one
    have hdom_comb : a • β₁ + b • β₂ ∈ dom := hle1.trans_lt (EReal.coe_lt_top _)
    refine ⟨hdom_comb, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    have hle := hstep ε hε
    rw [← EReal.coe_toReal hdom_comb.ne (hne_bot _), EReal.coe_le_coe_iff] at hle
    exact hle
  refine ⟨fun β₁ h1 β₂ h2 a b ha hb hab ↦ (hcomb β₁ h1 β₂ h2 a b ha hb hab).1,
    fun β₁ h1 β₂ h2 a b ha hb hab ↦ (hcomb β₁ h1 β₂ h2 a b ha hb hab).1,
    fun β₁ h1 β₂ h2 a b ha hb hab ↦ ?_⟩
  simpa [smul_eq_mul] using (hcomb β₁ h1 β₂ h2 a b ha hb hab).2

/-! ### Complementarity (`lem:complementarity`) -/

/-- Strict complementarity: for any feasible minimizer `(wM, wP, zM, zP)` of the 1D subproblem
`phi1D` with `d > 0`, `μ > 0`, binary node bounds `lM, lP ∈ {0, 1}`, and finite objective value,
`wM * wP = 0 ∧ zM * zP = 0`. -/
theorem lem_complementarity {r μ lM lP uM uP d wM wP zM zP : ℝ}
    (hμ : 0 < μ) (hd : 0 < d) (hlM : lM = 0 ∨ lM = 1) (hlP : lP = 0 ∨ lP = 1)
    (hfeas : IsPhi1DFeasible r μ lM lP uM uP wM wP zM zP)
    (hfin : phi1DObj r μ d wM wP zM zP ≠ ⊤)
    (hopt : ∀ wM' wP' zM' zP', IsPhi1DFeasible r μ lM lP uM uP wM' wP' zM' zP' →
      phi1DObj r μ d wM wP zM zP ≤ phi1DObj r μ d wM' wP' zM' zP') :
    wM * wP = 0 ∧ zM * zP = 0 := by
  have hP_ne_top : perspSq wP zP ≠ ⊤ := by
    intro htop
    have h1 : phi1DObj r μ d wM wP zM zP = ⊤ := by
      rw [phi1DObj_def, htop, EReal.coe_mul_top_of_pos hd, EReal.coe_add_top,
        EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
          (EReal.mul_nonneg (EReal.coe_nonneg.mpr hd.le) (perspSq_nonneg _ _)))]
    exact hfin h1
  have hM_ne_top : perspSq wM zM ≠ ⊤ := by
    intro htop
    have h1 : phi1DObj r μ d wM wP zM zP = ⊤ := by
      rw [phi1DObj_def, htop, EReal.coe_mul_top_of_pos hd, EReal.add_top_of_ne_bot]
      exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _,
        ne_bot_of_le_ne_bot EReal.zero_ne_bot
          (EReal.mul_nonneg (EReal.coe_nonneg.mpr hd.le) (perspSq_nonneg _ _))⟩
    exact hfin h1
  by_cases hz : zM = 0 ∨ zP = 0
  · rcases hz with hzM | hzP
    · have hwM : wM = 0 := by by_contra hne; exact hM_ne_top (hzM ▸ perspSq_zero_right_of_ne hne)
      simp [hzM, hwM]
    · have hwP : wP = 0 := by by_contra hne; exact hP_ne_top (hzP ▸ perspSq_zero_right_of_ne hne)
      simp [hzP, hwP]
  · push Not at hz
    exfalso
    have hzM_pos : 0 < zM := lt_of_le_of_ne hfeas.2.2.2.2.2.2.2.2.2.1 (Ne.symm hz.1)
    have hzP_pos : 0 < zP := lt_of_le_of_ne hfeas.2.2.2.2.2.2.2.2.2.2.1 (Ne.symm hz.2)
    have hsqrt : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by positivity)
    have hwM_pos : 0 < wM := lt_of_lt_of_le (mul_pos hsqrt hzM_pos) hfeas.2.2.1
    have hwP_pos : 0 < wP := lt_of_lt_of_le (mul_pos hsqrt hzP_pos) hfeas.2.2.2.1
    have hlM0 : lM = 0 := by
      rcases hlM with rfl | rfl
      · rfl
      · exfalso; linarith [hfeas.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.2.2.2]
    have hlP0 : lP = 0 := by
      rcases hlP with rfl | rfl
      · rfl
      · exfalso; linarith [hfeas.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.2.2.2]
    let δ : ℝ := (1 / 2 : ℝ) * min 1 (wM / wP)
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt1 : δ < 1 := by
      have : min 1 (wM / wP) ≤ 1 := min_le_left _ _
      dsimp only [δ]; linarith
    have hδ_w_lt1 : δ * wP / wM < 1 := by
      have : δ ≤ (1 / 2 : ℝ) * (wM / wP) := by
        dsimp only [δ]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      rw [div_lt_one hwM_pos]
      calc δ * wP ≤ ((1 / 2 : ℝ) * (wM / wP)) * wP := mul_le_mul_of_nonneg_right this hwP_pos.le
        _ = (1 / 2 : ℝ) * wM := by field_simp [hwP_pos.ne']
        _ < wM := by linarith
    let α : ℝ := 1 - δ
    let β : ℝ := 1 - δ * wP / wM
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have hα_lt1 : α < 1 := by dsimp [α]; linarith
    have hβ_pos : 0 < β := by dsimp [β]; linarith
    have hβ_lt1 : β < 1 := by
      have hpos_q : 0 < δ * wP / wM := by positivity
      dsimp [β]; linarith
    have hdiff_eq : α * wP - β * wM = wP - wM := by
      dsimp only [α, β]; field_simp [hwM_pos.ne']; ring
    have hz_lt : β * zM + α * zP < zM + zP := by nlinarith
    have hfeas' : IsPhi1DFeasible r μ lM lP uM uP (β * wM) (α * wP) (β * zM) (α * zP) := by
      refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by positivity,
        by positivity, by linarith [hfeas.2.2.2.2.2.2.2.2.2.2.2]⟩
      · calc Real.sqrt (2 * μ) * (β * zM) = β * (Real.sqrt (2 * μ) * zM) := by ring
          _ ≤ β * wM := mul_le_mul_of_nonneg_left hfeas.2.2.1 hβ_pos.le
      · calc Real.sqrt (2 * μ) * (α * zP) = α * (Real.sqrt (2 * μ) * zP) := by ring
          _ ≤ α * wP := mul_le_mul_of_nonneg_left hfeas.2.2.2.1 hα_pos.le
      · have hrw : r - α * wP + β * wM = r - wP + wM := by linarith
        rw [hrw]
        calc |r - wP + wM| ≤ Real.sqrt (2 * μ) * (1 - zM - zP) := hfeas.2.2.2.2.1
          _ ≤ Real.sqrt (2 * μ) * (1 - β * zM - α * zP) :=
            mul_le_mul_of_nonneg_left (by linarith) hsqrt.le
      · rw [hlM0]; positivity
      · exact (mul_le_of_le_one_left hzM_pos.le hβ_lt1.le).trans hfeas.2.2.2.2.2.2.1
      · rw [hlP0]; positivity
      · exact (mul_le_of_le_one_left hzP_pos.le hα_lt1.le).trans hfeas.2.2.2.2.2.2.2.2.1
    have hcmp := hopt (β * wM) (α * wP) (β * zM) (α * zP) hfeas'
    rw [phi1DObj_def, phi1DObj_def, perspSq_of_pos hzP_pos, perspSq_of_pos hzM_pos,
      perspSq_of_pos (mul_pos hα_pos hzP_pos), perspSq_of_pos (mul_pos hβ_pos hzM_pos)] at hcmp
    norm_cast at hcmp
    have hsq1 : (r - α * wP + β * wM) ^ 2 = (r - wP + wM) ^ 2 := by
      rw [show r - α * wP + β * wM = r - wP + wM by linarith]
    have hsq2 : (α * wP - β * wM) ^ 2 = (wP - wM) ^ 2 := by rw [hdiff_eq]
    have hp1 : d * ((α * wP) ^ 2 / (α * zP)) = α * (d * (wP ^ 2 / zP)) := by
      field_simp [hα_pos.ne', hzP_pos.ne']
    have hp2 : d * ((β * wM) ^ 2 / (β * zM)) = β * (d * (wM ^ 2 / zM)) := by
      field_simp [hβ_pos.ne', hzM_pos.ne']
    rw [hsq1, hsq2, hp1, hp2] at hcmp
    have hstrict : (β * zM + α * zP) * μ < (zM + zP) * μ :=
      mul_lt_mul_of_pos_right hz_lt hμ
    have htP_lt : α * (d * (wP ^ 2 / zP)) < d * (wP ^ 2 / zP) := by
      have : 0 < d * (wP ^ 2 / zP) := by positivity
      nlinarith
    have htM_lt : β * (d * (wM ^ 2 / zM)) < d * (wM ^ 2 / zM) := by
      have : 0 < d * (wM ^ 2 / zM) := by positivity
      nlinarith
    linarith

/-- Multi-dimensional strict complementarity (`lem:complementarity`) at fixed `β` for optimal
`(w, z, wM, wP, zM, zP)` of the node continuous relaxation `(11)` (`eq:LTS_perspHA_relax`) with
binary lower bounds `lM i, lP i ∈ {0, 1}`. -/
theorem lem_complementarity_relax_at_beta {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) {μ : ℝ} (hμ : 0 < μ) {lM lP uM uP d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) (hlM : ∀ i, lM i = 0 ∨ lM i = 1) (hlP : ∀ i, lP i = 0 ∨ lP i = 1)
    {β : EuclideanSpace ℝ (Fin p)} {w z wM wP zM zP : Fin n → ℝ}
    (hfeas : IsPerspHARelaxFeasible X y μ β w z wM wP zM zP)
    (hbox : ∀ i, lM i ≤ zM i ∧ zM i ≤ uM i ∧ lP i ≤ zP i ∧ zP i ≤ uP i)
    (hfin : perspHAObj X y lam μ d β w z wM wP zM zP ≠ ⊤)
    (hopt : ∀ w' z' wM' wP' zM' zP',
      IsPerspHARelaxFeasible X y μ β w' z' wM' wP' zM' zP' →
      (∀ i, lM i ≤ zM' i ∧ zM' i ≤ uM i ∧ lP i ≤ zP' i ∧ zP' i ≤ uP i) →
        perspHAObj X y lam μ d β w z wM wP zM zP ≤
          perspHAObj X y lam μ d β w' z' wM' wP' zM' zP') :
    ∀ i, wM i * wP i = 0 ∧ zM i * zP i = 0 := by
  classical
  have hphi_nn : ∀ j, 0 ≤ phi1DObj (residual X y β j) μ (d j) (wM j) (wP j) (zM j) (zP j) :=
    fun j ↦ phi1DObj_nonneg hμ.le (hd j).le (hfeas.1 j).2.1.1 (hfeas.1 j).2.2.1
      (by linarith [(hfeas.2.2.2.2 j).1, (hfeas.1 j).1.2])
  have hphi_fin : ∀ j, phi1DObj (residual X y β j) μ (d j) (wM j) (wP j) (zM j) (zP j) ≠ ⊤ := by
    intro j htop
    apply hfin
    rw [perspHAObj_eq_sum_phi1DObj X y lam μ d β w z wM wP zM zP
      (fun k ↦ (hfeas.2.2.2.2 k).1) (fun k ↦ (hfeas.2.2.2.2 k).2)]
    have hs : ∑ k, phi1DObj (residual X y β k) μ (d k) (wM k) (wP k) (zM k) (zP k) = ⊤ :=
      top_le_iff.mp (htop ▸ Finset.single_le_sum (fun k _ ↦ hphi_nn k) (Finset.mem_univ j))
    rw [hs, EReal.coe_add_top]
  intro i
  have hfeas_i : IsPhi1DFeasible (residual X y β i) μ (lM i) (lP i) (uM i) (uP i)
      (wM i) (wP i) (zM i) (zP i) :=
    ⟨(hfeas.2.1 i).1, (hfeas.2.1 i).2, (hfeas.2.2.1 i).1, (hfeas.2.2.1 i).2,
      by rw [show residual X y β i - wP i + wM i = residual X y β i - w i by
        rw [(hfeas.2.2.2.2 i).2]; ring]; exact hfeas.2.2.2.1 i,
      (hbox i).1, (hbox i).2.1, (hbox i).2.2.1, (hbox i).2.2.2,
      (hfeas.1 i).2.1.1, (hfeas.1 i).2.2.1,
      by linarith [(hfeas.2.2.2.2 i).1, (hfeas.1 i).1.2]⟩
  refine lem_complementarity hμ (hd i) (hlM i) (hlP i) hfeas_i (hphi_fin i) ?_
  intro wM' wP' zM' zP' hf'
  by_cases htop' : phi1DObj (residual X y β i) μ (d i) wM' wP' zM' zP' = ⊤
  · rw [htop']; exact le_top
  let wM'' := Function.update wM i wM'
  let wP'' := Function.update wP i wP'
  let zM'' := Function.update zM i zM'
  let zP'' := Function.update zP i zP'
  let w'' : Fin n → ℝ := fun j ↦ wP'' j - wM'' j
  let z'' : Fin n → ℝ := fun j ↦ zP'' j + zM'' j
  have hfeas'' : IsPerspHARelaxFeasible X y μ β w'' z'' wM'' wP'' zM'' zP'' := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
    all_goals by_cases hj : j = i
    · subst hj; simp only [z'', zP'', zM'', Function.update_self]
      exact ⟨⟨by linarith [hf'.2.2.2.2.2.2.2.2.2.1, hf'.2.2.2.2.2.2.2.2.2.2.1],
        by linarith [hf'.2.2.2.2.2.2.2.2.2.2.2]⟩,
        ⟨hf'.2.2.2.2.2.2.2.2.2.1,
          by linarith [hf'.2.2.2.2.2.2.2.2.2.2.1, hf'.2.2.2.2.2.2.2.2.2.2.2]⟩,
        ⟨hf'.2.2.2.2.2.2.2.2.2.2.1,
          by linarith [hf'.2.2.2.2.2.2.2.2.2.1, hf'.2.2.2.2.2.2.2.2.2.2.2]⟩⟩
    · simp only [z'', zP'', zM'', Function.update_of_ne hj, ← (hfeas.2.2.2.2 j).1]; exact hfeas.1 j
    · subst hj; simp [wM'', wP'', hf'.1, hf'.2.1]
    · simp only [wM'', wP'', Function.update_of_ne hj]; exact hfeas.2.1 j
    · subst hj; simp only [wM'', wP'', zM'', zP'', Function.update_self]
      exact ⟨hf'.2.2.1, hf'.2.2.2.1⟩
    · simp only [wM'', wP'', zM'', zP'', Function.update_of_ne hj]; exact hfeas.2.2.1 j
    · subst hj; simp only [w'', wP'', wM'', zM'', zP'', Function.update_self]
      simpa [sub_eq_add_neg, add_comm (-wP'), add_assoc] using hf'.2.2.2.2.1
    · simp only [w'', wP'', wM'', zM'', zP'', Function.update_of_ne hj, ← (hfeas.2.2.2.2 j).2]
      exact hfeas.2.2.2.1 j
  have hbox'' : ∀ j, lM j ≤ zM'' j ∧ zM'' j ≤ uM j ∧ lP j ≤ zP'' j ∧ zP'' j ≤ uP j := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [zM'', zP'', hf'.2.2.2.2.2.1, hf'.2.2.2.2.2.2.1,
        hf'.2.2.2.2.2.2.2.1, hf'.2.2.2.2.2.2.2.2.1]
    · simp only [zM'', zP'', Function.update_of_ne hj]; exact hbox j
  have hcmp := hopt w'' z'' wM'' wP'' zM'' zP'' hfeas'' hbox''
  rw [perspHAObj_eq_sum_phi1DObj X y lam μ d β w z wM wP zM zP
      (fun j ↦ (hfeas.2.2.2.2 j).1) (fun j ↦ (hfeas.2.2.2.2 j).2),
    perspHAObj_eq_sum_phi1DObj X y lam μ d β w'' z'' wM'' wP'' zM'' zP''
      (fun _ ↦ rfl) (fun _ ↦ rfl)] at hcmp
  let F : Fin n → EReal := fun j ↦
    phi1DObj (residual X y β j) μ (d j) (wM j) (wP j) (zM j) (zP j)
  let F' : Fin n → EReal := fun j ↦
    phi1DObj (residual X y β j) μ (d j) (wM'' j) (wP'' j) (zM'' j) (zP'' j)
  have hF_coe : ∀ j, F j = ((F j).toReal : EReal) := fun j ↦
    (EReal.coe_toReal (hphi_fin j) (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hphi_nn j))).symm
  have hF'_coe : ∀ j, F' j = ((F' j).toReal : EReal) := fun j ↦ by
    by_cases hj : j = i
    · subst hj
      have hnn' : 0 ≤ F' j := by
        simpa [F', wM'', wP'', zM'', zP''] using phi1DObj_nonneg hμ.le (hd j).le
          hf'.2.2.2.2.2.2.2.2.2.1 hf'.2.2.2.2.2.2.2.2.2.2.1 hf'.2.2.2.2.2.2.2.2.2.2.2
      have hfin' : F' j ≠ ⊤ := by simpa [F', wM'', wP'', zM'', zP''] using htop'
      exact (EReal.coe_toReal hfin' (ne_bot_of_le_ne_bot EReal.zero_ne_bot hnn')).symm
    · have heq : F' j = F j := by simp [F', F, wM'', wP'', zM'', zP'', Function.update_of_ne hj]
      rw [heq]; exact hF_coe j
  change (((lam / 2) * ‖β‖ ^ 2 : ℝ) : EReal) + ∑ j, F j ≤
    (((lam / 2) * ‖β‖ ^ 2 : ℝ) : EReal) + ∑ j, F' j at hcmp
  rw [Finset.sum_congr rfl fun j _ ↦ hF_coe j, Finset.sum_congr rfl fun j _ ↦ hF'_coe j,
    ereal_coe_sum, ereal_coe_sum, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hcmp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hcmp
  have her : ∑ j ∈ Finset.univ.erase i, (F' j).toReal =
      ∑ j ∈ Finset.univ.erase i, (F j).toReal :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [F', F, wM'', wP'', zM'', zP'', Function.update_of_ne hne]
  rw [her] at hcmp
  have hle_real : (F i).toReal ≤ (F' i).toReal := by linarith
  have hFi : F' i = phi1DObj (residual X y β i) μ (d i) wM' wP' zM' zP' := by
    simp [F', wM'', wP'', zM'', zP'']
  rw [← hFi]
  change F i ≤ F' i
  rw [hF_coe i, hF'_coe i, EReal.coe_le_coe_iff]
  exact hle_real

/-- Multi-dimensional strict complementarity (`lem:complementarity`) for optimal solutions of
the node continuous relaxation `(11)` (`eq:LTS_perspHA_relax`) with binary lower bounds
`lM i, lP i ∈ {0, 1}`. -/
theorem lem_complementarity_relax {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) {μ : ℝ} (hμ : 0 < μ) {lM lP uM uP d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (hlM : ∀ i, lM i = 0 ∨ lM i = 1) (hlP : ∀ i, lP i = 0 ∨ lP i = 1)
    {β : EuclideanSpace ℝ (Fin p)} {w z wM wP zM zP : Fin n → ℝ}
    (hfeas : IsPerspHARelaxFeasible X y μ β w z wM wP zM zP)
    (hbox : ∀ i, lM i ≤ zM i ∧ zM i ≤ uM i ∧ lP i ≤ zP i ∧ zP i ≤ uP i)
    (hfin : perspHAObj X y lam μ d β w z wM wP zM zP ≠ ⊤)
    (hopt : ∀ β' w' z' wM' wP' zM' zP',
      IsPerspHARelaxFeasible X y μ β' w' z' wM' wP' zM' zP' →
      (∀ i, lM i ≤ zM' i ∧ zM' i ≤ uM i ∧ lP i ≤ zP' i ∧ zP' i ≤ uP i) →
        perspHAObj X y lam μ d β w z wM wP zM zP ≤
          perspHAObj X y lam μ d β' w' z' wM' wP' zM' zP') :
    ∀ i, wM i * wP i = 0 ∧ zM i * zP i = 0 :=
  lem_complementarity_relax_at_beta X y lam hμ hd hlM hlP hfeas hbox hfin
    (fun w' z' wM' wP' zM' zP' hf hb ↦ hopt β w' z' wM' wP' zM' zP' hf hb)

attribute [nolint defsWithUnderscore] IsPhi1DFeasible IsPhi1DNoBandFeasible fR perspHAObjReal
  phi1D phi1DObj

end Papers.arxiv_2604_11584
