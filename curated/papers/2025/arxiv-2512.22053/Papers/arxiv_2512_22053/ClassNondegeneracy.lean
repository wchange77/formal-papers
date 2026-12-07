/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. Shalgin, "Local identifiability of a
   parameter function in a system of differential equations", arXiv:2512.22053v1,
   https://arxiv.org/abs/2512.22053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22053.GramClassH
public import Papers.arxiv_2512_22053.OperatorL1Norms

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Analysis.Matrix.EntrywiseOpNorm

/-!
# Perturbation Stability and Infinite-Dimensionality of $K(\tau, \theta)$ and $H(\tau, \theta)$

This module establishes pointwise decay bounds, perturbation stability across all four boundary
configurations, and nondegeneracy with infinite-dimensional perturbation families for the
subinterval parameter classes $K(\tau, \theta)$ (`Papers.arxiv_2512_22053.InKInterval`) and
$H(\tau, \theta)$ (`Papers.arxiv_2512_22053.InHInterval`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Pointwise decay sufficient conditions**:
   `Papers.arxiv_2512_22053.norm_dmat_sub_le_of_left_pow_bound` and
   `Papers.arxiv_2512_22053.norm_dmat_sub_le_of_right_pow_bound` deduce the weighted Jacobian
   endpoint inequalities for $\mathcal{D}(t)(p(t) - p_0(t))$ from power-law decay of $p(t) - p_0(t)$
   near $\tau$ or $\theta$.
2. **Perturbation stability of $K(\tau, \theta)$ and $H(\tau, \theta)$**:
   `Papers.arxiv_2512_22053.inKInterval_add_of_perturbation`,
   `Papers.arxiv_2512_22053.inKInterval_add_of_l1NormOn_le_min`,
   `Papers.arxiv_2512_22053.inHInterval_add_of_perturbation`, and
   `Papers.arxiv_2512_22053.inHInterval_add_of_l1NormOn_le_min` prove that $p + q$ stays inside
   $K(\tau, \theta)$ and $H(\tau, \theta)$ (with rescaled constants $\alpha' \le \alpha / 4$,
   $\beta' \le \beta / 4$, $\gamma' \le \gamma$, $\kappa' \ge 4 \kappa$) across all four endpoint
   cases $(K_1)$–$(K_4)$ and $(H_1)$–$(H_4)$.
3. **Subinterval seeds, polynomial mode radii, and infinite-dimensional families**:
   `Papers.arxiv_2512_22053.exists_seed_with_support_in_interior`,
   `Papers.arxiv_2512_22053.exists_radius_for_poly_mode`,
   `Papers.arxiv_2512_22053.exists_infiniteDimensional_family_inKInterval`, and
   `Papers.arxiv_2512_22053.exists_infiniteDimensional_family_inHInterval` construct compactly
   supported interior $C^1$ seeds and infinite-dimensional perturbation families on each partition
   subinterval $[\tau_k, \tau_{k+1}]$. Global intersection families in $\mathcal{P}_K$ and
   $\mathcal{P}_H$ are assembled in `Papers.arxiv_2512_22053.GlobalClassNondegeneracy`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2512_22053`:

* `exists_seed_with_support_in_interior`, `exists_radius_for_poly_mode`.
* `norm_dmat_sub_le_of_left_pow_bound`, `norm_dmat_sub_le_of_right_pow_bound`.
* `inKInterval_add_of_perturbation`, `inKInterval_add_of_l1NormOn_le_min`.
* `inHInterval_add_of_perturbation`, `inHInterval_add_of_l1NormOn_le_min`.
* `exists_infiniteDimensional_family_inKInterval`,
  `exists_infiniteDimensional_family_inHInterval`.

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Lines 255–274: nondegeneracy of $K(\tau, \theta)$ and sufficient endpoint power-law bounds.
  * Lines 275–331: perturbation stability and
    subinterval infinite-dimensionality of $K(\tau, \theta)$ across $(K_1)$–$(K_4)$.
  * Lines 626–628 (Remark 2): analogous perturbation stability and subinterval
    infinite-dimensionality for $H(\tau_k, \tau_{k+1})$.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ContDiff Matrix InnerProductSpace

namespace Papers.arxiv_2512_22053

section InternalHelpers

private lemma toEuclideanLin_mul_apply {m k r : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

section L2OpHelpers

open scoped Matrix.Norms.L2Operator

private lemma l2Op_continuousOn_of_entry_continuousOn {m k : ℕ} {S : Set ℝ}
    {M : ℝ → Matrix (Fin m) (Fin k) ℝ} (hM : ∀ i j, ContinuousOn (fun s ↦ M s i j) S) :
    ContinuousOn M S := by
  intro s₀ hs₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  let C := Real.sqrt m * Real.sqrt k + 1; let δ' := ε / (2 * C)
  have hδ' : 0 < δ' := by positivity
  have hmem : ∀ p : Fin m × Fin k, ∀ᶠ s in 𝓝[S] s₀, ‖M s p.1 p.2 - M s₀ p.1 p.2‖ ≤ δ' :=
    fun ⟨i, j⟩ ↦ (Metric.tendsto_nhds.mp (hM i j s₀ hs₀) δ' hδ').mono fun _ hs ↦
      (Real.dist_eq _ _ ▸ hs).le
  filter_upwards [Filter.eventually_all.mpr hmem] with s hs
  rw [dist_eq_norm, Matrix.l2_opNorm_def]
  have hop :
      ‖(M s - M s₀).toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt m * δ' * Real.sqrt k :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
      rw [LinearMap.coe_toContinuousLinearMap']
      simpa [Fintype.card_fin] using
        Matrix.norm_toEuclideanLin_le_of_entry_le (A := M s - M s₀) (fun i j ↦ hs (i, j)) x
  have hfrac : (Real.sqrt m * Real.sqrt k) / (2 * C) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [show 0 ≤ Real.sqrt m * Real.sqrt k by positivity]
  exact hop.trans_lt (by
    rw [show Real.sqrt m * δ' * Real.sqrt k = (Real.sqrt m * Real.sqrt k) / (2 * C) * ε from by
      simp only [δ']; ring]
    nlinarith)

private lemma norm_dmat_toEuclideanLin_le_supNormOn {n l : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}
    {τ θ t : ℝ} (hτ : 0 ≤ τ) (hθ : θ ≤ T) (ht : t ∈ Set.Icc τ θ)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (v : EuclideanSpace ℝ (Fin l)) :
    ‖(dmat f D x₀ T p₀ t).toEuclideanLin v‖ ≤ supNormOn τ θ (dmat f D x₀ T p₀) * ‖v‖ := by
  have hd_l2 : ContinuousOn (dmat f D x₀ T p₀) (Set.Icc τ θ) :=
    l2Op_continuousOn_of_entry_continuousOn fun i j ↦ continuousOn_pi.mp (continuousOn_pi.mp
      ((continuousOn_dmat hf hp₀ hx₀).mono (Set.Icc_subset_Icc hτ hθ)) i) j
  have hop : ‖(dmat f D x₀ T p₀ t).toEuclideanLin v‖ ≤ ‖dmat f D x₀ T p₀ t‖ * ‖v‖ := by
    simpa [Matrix.toLpLin_apply] using (dmat f D x₀ T p₀ t).l2_opNorm_mulVec v
  exact hop.trans (mul_le_mul_of_nonneg_right (norm_le_supNormOn ht hd_l2) (norm_nonneg v))

end L2OpHelpers

private lemma perturb_core_bounds {n l : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}
    {τ θ α β α' β' : ℝ} {p q : ℝ → EuclideanSpace ℝ (Fin l)}
    (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hp_c1 : ContDiffOn ℝ 1 p (Set.Icc 0 T)) (hq_c1 : ContDiffOn ℝ 1 q (Set.Icc 0 T))
    (hα : 0 < α) (hβ : 0 < β)
    (hp_l1 : α * supNormOn τ θ (fun t ↦ p t - p₀ t) ≤ l1NormOn τ θ (fun t ↦ p t - p₀ t))
    (hp_psi : β * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) ≤
      ‖psiOp f D x₀ T p₀ τ θ (fun t ↦ p t - p₀ t)‖)
    (hq_sup : supNormOn τ θ q ≤ (1 / 2 : ℝ) * supNormOn τ θ (fun t ↦ p t - p₀ t))
    (hq_psi : psiL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ q ≤
      (β / 2) * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)))
    (hq_dmat : dmatL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ q ≤
      l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)))
    (hq_l1 : l1NormOn τ θ q ≤ (α / 2) * supNormOn τ θ (fun t ↦ p t - p₀ t))
    (hα'_le : α' ≤ α / 4) (hβ'_le : β' ≤ β / 4) :
    α' * supNormOn τ θ (fun t ↦ (p + q) t - p₀ t) ≤
        l1NormOn τ θ (fun t ↦ (p + q) t - p₀ t) ∧
      β' * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin ((p + q) t - p₀ t)) ≤
        ‖psiOp f D x₀ T p₀ τ θ (fun t ↦ (p + q) t - p₀ t)‖ ∧
      (1 / 2 : ℝ) * supNormOn τ θ (fun t ↦ p t - p₀ t) ≤
        supNormOn τ θ (fun t ↦ (p + q) t - p₀ t) := by
  have hsubIcc : Set.Icc τ θ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hτ hθ
  have hdp_cont : ContinuousOn (fun t ↦ p t - p₀ t) (Set.Icc τ θ) :=
    (hp_c1.continuousOn.sub hp₀.continuousOn).mono hsubIcc
  have hq_cont : ContinuousOn q (Set.Icc τ θ) := hq_c1.continuousOn.mono hsubIcc
  have hd_cont : ContinuousOn (dmat f D x₀ T p₀) (Set.Icc τ θ) :=
    (continuousOn_dmat hf hp₀.continuousOn hx₀).mono hsubIcc
  have hadd_eq : (fun t ↦ (p + q) t - p₀ t) = (fun t ↦ p t - p₀ t) + q := by
    ext t i; simp [add_sub_right_comm]
  have hDadd_eq : (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin ((p + q) t - p₀ t)) =
      (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) +
        (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (q t)) := by
    ext t i
    have hpt : (p + q) t - p₀ t = (p t - p₀ t) + q t := by ext j; simp [add_sub_right_comm]
    rw [hpt, map_add]; rfl
  have hl1_low : (α / 2) * supNormOn τ θ (fun t ↦ p t - p₀ t) ≤
      l1NormOn τ θ (fun t ↦ (p + q) t - p₀ t) := by
    have hrev := l1NormOn_sub_l1NormOn_le hτθ hdp_cont hq_cont.neg
    rw [l1NormOn_neg, sub_neg_eq_add] at hrev; rw [hadd_eq]; linarith
  have hsup_up : α' * supNormOn τ θ (fun t ↦ (p + q) t - p₀ t) ≤
      (α / 2) * supNormOn τ θ (fun t ↦ p t - p₀ t) := by
    have htri : supNormOn τ θ (fun t ↦ (p + q) t - p₀ t) ≤
        supNormOn τ θ (fun t ↦ p t - p₀ t) + supNormOn τ θ q := by
      rw [hadd_eq]; exact supNormOn_add_le hτθ hdp_cont hq_cont
    have hnn := supNormOn_nonneg hτθ (fun t ↦ (p + q) t - p₀ t)
    calc α' * supNormOn τ θ (fun t ↦ (p + q) t - p₀ t)
        ≤ (α / 4) * supNormOn τ θ (fun t ↦ (p + q) t - p₀ t) :=
          mul_le_mul_of_nonneg_right hα'_le hnn
      _ ≤ (α / 4) * (supNormOn τ θ (fun t ↦ p t - p₀ t) + supNormOn τ θ q) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ ≤ (α / 2) * supNormOn τ θ (fun t ↦ p t - p₀ t) := by nlinarith
  have hpsi_low : (β / 2) * l1NormOn τ θ
        (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) ≤
      ‖psiOp f D x₀ T p₀ τ θ (fun t ↦ (p + q) t - p₀ t)‖ := by
    rw [hadd_eq, psiOp_add hτ hτθ hθ hf hp₀.continuousOn hx₀ hdp_cont hq_cont]
    have hrev := norm_sub_norm_le
      (psiOp f D x₀ T p₀ τ θ (fun t ↦ p t - p₀ t)) (-psiOp f D x₀ T p₀ τ θ q)
    simp only [sub_neg_eq_add, norm_neg] at hrev
    have hop := norm_psiOp_le_psiL1Norm_mul hτ hτθ hθ hf hp₀.continuousOn hx₀ hq_cont
    linarith
  have hpsi_up : β' * l1NormOn τ θ
        (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin ((p + q) t - p₀ t)) ≤
      (β / 2) * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) := by
    have htri : l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin ((p + q) t - p₀ t)) ≤
        l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) +
          l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (q t)) := by
      rw [hDadd_eq]
      exact l1NormOn_add_le hτθ (continuousOn_matrix_toEuclideanLin_apply hd_cont hdp_cont)
        (continuousOn_matrix_toEuclideanLin_apply hd_cont hq_cont)
    have hop := l1NormOn_dmat_le_dmatL1Norm_mul hτ hτθ hθ hf hp₀.continuousOn hx₀ hq_cont
    have hnn := l1NormOn_nonneg hτθ
      (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin ((p + q) t - p₀ t))
    calc β' * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin ((p + q) t - p₀ t))
        ≤ (β / 4) * l1NormOn τ θ
            (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin ((p + q) t - p₀ t)) :=
          mul_le_mul_of_nonneg_right hβ'_le hnn
      _ ≤ (β / 4) * (l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) +
            dmatL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ q) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (β / 2) * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) := by
          nlinarith
  have hsup_low : (1 / 2 : ℝ) * supNormOn τ θ (fun t ↦ p t - p₀ t) ≤
      supNormOn τ θ (fun t ↦ (p + q) t - p₀ t) := by
    have hrev := supNormOn_sub_supNormOn_le hτθ hdp_cont hq_cont.neg
    rw [supNormOn_neg, sub_neg_eq_add] at hrev; rw [hadd_eq]; linarith
  exact ⟨hsup_up.trans hl1_low, hpsi_up.trans hpsi_low, hsup_low⟩

private lemma perturb_endpoint_bound {n l : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}
    {τ θ κ κ' w t : ℝ} {p q : ℝ → EuclideanSpace ℝ (Fin l)}
    (hw : 0 ≤ w) (hκ_le : 4 * κ ≤ κ')
    (hsup_low : (1 / 2 : ℝ) * supNormOn τ θ (fun s ↦ p s - p₀ s) ≤
      supNormOn τ θ (fun s ↦ (p + q) s - p₀ s))
    (hp_bd : ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
      κ * w * supNormOn τ θ (fun s ↦ p s - p₀ s))
    (hq_bd : ‖(dmat f D x₀ T p₀ t).toEuclideanLin (q t)‖ ≤
      κ * w * supNormOn τ θ (fun s ↦ p s - p₀ s))
    (hκ_nn : 0 ≤ κ) (hsup_nn : 0 ≤ supNormOn τ θ (fun s ↦ (p + q) s - p₀ s)) :
    ‖(dmat f D x₀ T p₀ t).toEuclideanLin ((p + q) t - p₀ t)‖ ≤
      κ' * w * supNormOn τ θ (fun s ↦ (p + q) s - p₀ s) := by
  have hpt : (p + q) t - p₀ t = (p t - p₀ t) + q t := by ext j; simp [add_sub_right_comm]
  rw [hpt, map_add]
  have htri := norm_add_le ((dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t))
    ((dmat f D x₀ T p₀ t).toEuclideanLin (q t))
  have hmul : 0 ≤ 4 * κ * w := by positivity
  have hwnn : 0 ≤ w * supNormOn τ θ (fun s ↦ (p + q) s - p₀ s) := mul_nonneg hw hsup_nn
  nlinarith

private lemma contDiff_sq_max_zero : ContDiff ℝ 1 (fun u : ℝ ↦ (max 0 u) ^ 2) := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ 2) (2 * max 0 u) u := by
    intro u
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · have hev : (fun x : ℝ ↦ (max 0 x) ^ 2) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isOpen_gt' (0 : ℝ)).mem_nhds hneg) fun x hx ↦ by
          simp [max_eq_left (le_of_lt hx)]
      simpa [max_eq_left hneg.le] using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_isLittleO]
      simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      simp only [smul_eq_mul, mul_zero, sub_zero, Real.norm_eq_abs]
      rw [abs_pow, sq]
      have hmax : |max 0 x| ≤ |x| := by
        rcases le_total 0 x with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, abs_zero]; exact abs_nonneg x
      calc |max 0 x| * |max 0 x| ≤ |x| * |x| := mul_le_mul hmax hmax (abs_nonneg _) (abs_nonneg _)
        _ ≤ c * |x| := mul_le_mul_of_nonneg_right hx.le (abs_nonneg x)
    · have hev : (fun x : ℝ ↦ (max 0 x) ^ 2) =ᶠ[𝓝 u] fun x ↦ x ^ 2 :=
        Filter.eventually_of_mem ((isOpen_lt' (0 : ℝ)).mem_nhds hpos) fun x hx ↦ by
          simp [max_eq_right (le_of_lt hx)]
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      simpa [max_eq_right hpos.le] using hd.congr_of_eventuallyEq hev
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hderiv u).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ ↦ (max 0 x) ^ 2) = fun u ↦ 2 * max 0 u from
    funext fun u ↦ (hderiv u).deriv]
  exact continuous_const.mul (continuous_const.max continuous_id)

private lemma exists_c1_bump {τ θ s₀ δ : ℝ} (hτθ : τ < θ) (hδ : 0 < δ)
    (hsub : Set.Icc (s₀ - δ) (s₀ + δ) ⊆ Set.Ioo τ θ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ (∀ s, 0 ≤ φ s) ∧ 0 < φ s₀ ∧
      (∀ s ∉ Set.Icc (s₀ - δ) (s₀ + δ), φ s = 0) ∧ (∫ s in τ..θ, φ s = 1) := by
  let ψ : ℝ → ℝ := fun s ↦ (max 0 (δ ^ 2 - (s - s₀) ^ 2)) ^ 2
  have hψ_c1 : ContDiff ℝ 1 ψ :=
    contDiff_sq_max_zero.comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2))
  have hψ_s₀ : 0 < ψ s₀ := by
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    simp [ψ, max_eq_right hδ2.le, hδ2]
  have hψ_zero : ∀ s ∉ Set.Icc (s₀ - δ) (s₀ + δ), ψ s = 0 := fun s hs ↦ by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    have hsq : δ ^ 2 - (s - s₀) ^ 2 ≤ 0 := by rcases hs with h1 | h2 <;> nlinarith
    simp [ψ, max_eq_left hsq]
  have hI_pos : 0 < ∫ s in τ..θ, ψ s :=
    intervalIntegral.integral_pos hτθ hψ_c1.continuous.continuousOn (fun _ _ ↦ sq_nonneg _)
      ⟨s₀, Set.Ioo_subset_Icc_self (hsub ⟨by linarith, by linarith⟩), hψ_s₀⟩
  let φ := fun s ↦ (∫ u in τ..θ, ψ u)⁻¹ * ψ s
  refine ⟨φ, contDiff_const.mul hψ_c1, fun s ↦ mul_nonneg (inv_nonneg.mpr hI_pos.le) (sq_nonneg _),
    mul_pos (inv_pos.mpr hI_pos) hψ_s₀, fun s hs ↦ by simp [φ, hψ_zero s hs], ?_⟩
  simp only [φ, intervalIntegral.integral_const_mul]; exact inv_mul_cancel₀ hI_pos.ne'

private lemma linearIndependent_poly_weight_smul {l : ℕ} {τ θ : ℝ} (hτθ : τ < θ) (ν : ℕ)
    {v₀ : EuclideanSpace ℝ (Fin l)} (hv₀ : v₀ ≠ 0) :
    LinearIndependent ℝ (fun (m : ℕ) (t : Set.Icc τ θ) ↦
      ((t.1 - τ) ^ (ν + 1) * (θ - t.1) ^ (ν + 1) * (t.1 - τ) ^ m) • v₀) := by
  rw [linearIndependent_iff']; intro s c hsum m hm; by_contra hcm
  let P : Polynomial ℝ := ∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hcoeff : P.coeff m = 0 := by rw [hP0, Polynomial.coeff_zero]
    rw [show P.coeff m = ∑ k ∈ s, (Polynomial.C (c k) * Polynomial.X ^ k).coeff m from by
      change (Polynomial.lcoeff ℝ m) (∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k) = _
      exact map_sum (Polynomial.lcoeff ℝ m) _ s] at hcoeff
    have hterm : (∑ k ∈ s, (Polynomial.C (c k) * Polynomial.X ^ k).coeff m) = c m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm.symm]
      · intro hnot; exact (hnot hm).elim
    rw [hterm] at hcoeff; exact hcm hcoeff
  have hroot : ∀ t ∈ Set.Ioo τ θ, P.IsRoot (t - τ) := by
    intro t ht
    have heval := congrFun hsum ⟨t, ht.1.le, ht.2.le⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at heval
    have hcomb : (∑ k ∈ s, c k • (((t - τ) ^ (ν + 1) * (θ - t) ^ (ν + 1) *
        (t - τ) ^ k) • v₀)) =
        (((t - τ) ^ (ν + 1) * (θ - t) ^ (ν + 1)) * P.eval (t - τ)) • v₀ := by
      simp only [smul_smul, ← Finset.sum_smul]; congr 1
      rw [show P.eval (t - τ) = ∑ k ∈ s, c k * (t - τ) ^ k from by
        change (Polynomial.evalRingHom (t - τ)) P = _
        simp [P, map_sum, map_mul, map_pow], Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcomb, smul_eq_zero] at heval
    have hsc := heval.resolve_right hv₀
    have hw_ne : (t - τ) ^ (ν + 1) * (θ - t) ^ (ν + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (sub_pos.mpr ht.1).ne') (pow_ne_zero _ (sub_pos.mpr ht.2).ne')
    exact (mul_eq_zero.mp hsc).resolve_left hw_ne
  have hsub : (fun t ↦ t - τ) '' Set.Ioo τ θ ⊆ (P.roots.toFinset : Set ℝ) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    exact hroot t ht
  exact ((Set.Ioo_infinite hτθ).image (sub_left_injective.injOn))
    ((P.roots.toFinset.finite_toSet).subset hsub)

/-- On any subinterval $[\tau, \theta] \subseteq [0, T]$ where $\ker \mathcal{D}(s) = \{0\}$ on
$(\tau, \theta)$, there exists a $C^1$ parameter $p_1$ such that $p_1 - p_0$ is supported strictly
inside $(\tau + \gamma, \theta - \gamma) \subset (\tau, \theta)$, vanishes outside $(\tau, \theta)$,
and satisfies positive supremum, $L^1$, and variational-operator lower bounds. -/
theorem exists_seed_with_support_in_interior {n l : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}
    {τ θ : ℝ} (hτ : 0 ≤ τ) (hτθ : τ < θ) (hθ : θ ≤ T) (hl : 0 < l)
    (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hker : ∀ s ∈ Set.Ioo τ θ, LinearMap.ker (dmat f D x₀ T p₀ s).toEuclideanLin = ⊥) :
    ∃ (p₁ : ℝ → EuclideanSpace ℝ (Fin l)) (α β γ : ℝ),
      ContDiffOn ℝ 1 p₁ (Set.Icc 0 T) ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧ γ ≤ 1 ∧
      0 < supNormOn τ θ (fun t ↦ p₁ t - p₀ t) ∧
      0 < l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)) ∧
      α * supNormOn τ θ (fun t ↦ p₁ t - p₀ t) ≤ l1NormOn τ θ (fun t ↦ p₁ t - p₀ t) ∧
      β * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)) ≤
        ‖psiOp f D x₀ T p₀ τ θ (fun t ↦ p₁ t - p₀ t)‖ ∧
      (∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ, p₁ t - p₀ t = 0) ∧
      (∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ, p₁ t - p₀ t = 0) ∧
      (∀ t ∉ Set.Ioo τ θ, p₁ t - p₀ t = 0) := by
  have hT : 0 ≤ T := hτ.trans (hτθ.le.trans hθ)
  let s₀ := (τ + θ) / 2
  have hs₀ : s₀ ∈ Set.Ioo τ θ := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  let v₀ : EuclideanSpace ℝ (Fin l) := EuclideanSpace.single (⟨0, hl⟩ : Fin l) (1 : ℝ)
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀, PiLp.norm_single]
  have hv₀_ne : v₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hv₀_norm; exact zero_ne_one hv₀_norm
  have hDv₀_ne : (dmat f D x₀ T p₀ s₀).toEuclideanLin v₀ ≠ 0 := fun h0 ↦ by
    have hmem : v₀ ∈ LinearMap.ker (dmat f D x₀ T p₀ s₀).toEuclideanLin := LinearMap.mem_ker.mpr h0
    rw [hker s₀ hs₀, Submodule.mem_bot] at hmem; exact hv₀_ne hmem
  let g := fun s ↦ ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin
    ((dmat f D x₀ T p₀ s).toEuclideanLin v₀)
  have hg_cont : ContinuousOn g (Set.Icc τ θ) :=
    continuousOn_matrix_toEuclideanLin_apply (continuousOn_fundamentalMatrix_inv hT hf
      hp₀.continuousOn hx₀) (continuousOn_matrix_toEuclideanLin_apply
      ((continuousOn_dmat hf hp₀.continuousOn hx₀).mono (Set.Icc_subset_Icc hτ hθ))
      continuousOn_const)
  let w₀ := g s₀
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    have hmul := congrArg (fundamentalMatrix f D x₀ T p₀ τ s₀).toEuclideanLin h0
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (isUnit_fundamentalMatrix hT hf hp₀.continuousOn hx₀ τ s₀)),
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply,
      map_zero] at hmul
    exact hDv₀_ne hmul
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  have hinner_eq : (fun s ↦ ⟪g s, w₀⟫_ℝ) = fun s ↦ innerSL ℝ w₀ (g s) := by
    ext s; simp [real_inner_comm]
  have hinner_cont : ContinuousAt (fun s ↦ ⟪g s, w₀⟫_ℝ) s₀ := by
    rw [hinner_eq]
    exact (innerSL ℝ w₀).continuous.continuousAt.comp
      (hg_cont.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2))
  have hinner_s₀ : ‖w₀‖ ^ 2 / 2 < ⟪g s₀, w₀⟫_ℝ := by
    rw [show g s₀ = w₀ from rfl, real_inner_self_eq_norm_sq]; nlinarith
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_Ioo.mem_nhds hs₀)
    ((hinner_cont.eventually (lt_mem_nhds hinner_s₀)).mono fun _ h ↦ h.le))
  let δ := min (r / 2) ((θ - τ) / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (by linarith)
  have hδ_le_r2 : δ ≤ r / 2 := min_le_left _ _
  have hδ_le_q : δ ≤ (θ - τ) / 4 := min_le_right _ _
  have hsub_Ioo : Set.Icc (s₀ - δ) (s₀ + δ) ⊆ Set.Ioo τ θ := fun s hs ↦
    ⟨by dsimp [s₀] at hs; linarith [hs.1, hδ_le_q], by dsimp [s₀] at hs; linarith [hs.2, hδ_le_q]⟩
  obtain ⟨φ, hφ_c1, hφ_nn, hφ_s₀, hφ_zero, hφ_int⟩ := exists_c1_bump hτθ hδ_pos hsub_Ioo
  let u : ℝ → EuclideanSpace ℝ (Fin l) := fun s ↦ φ s • v₀
  let p₁ : ℝ → EuclideanSpace ℝ (Fin l) := fun s ↦ p₀ s + u s
  have hsub_eq : (fun s ↦ p₁ s - p₀ s) = u := by ext s i; simp [p₁]
  have hu_c1 : ContDiff ℝ 1 u := hφ_c1.smul contDiff_const
  have hsup_pos : 0 < supNormOn τ θ (fun t ↦ p₁ t - p₀ t) := by
    rw [hsub_eq, supNormOn_pos_iff hτθ.le hu_c1.continuous.continuousOn]
    exact ⟨s₀, Set.Ioo_subset_Icc_self hs₀, smul_ne_zero hφ_s₀.ne' hv₀_ne⟩
  have hl1_eq_one : l1NormOn τ θ u = 1 := by
    rw [l1NormOn_def, show (fun s ↦ ‖u s‖) = φ from by
      ext s; rw [norm_smul, hv₀_norm, mul_one, Real.norm_of_nonneg (hφ_nn s)], hφ_int]
  have hinner_comm : ⟪psiOp f D x₀ T p₀ τ θ u, w₀⟫_ℝ = ∫ s in τ..θ, φ s * ⟪g s, w₀⟫_ℝ := by
    rw [show psiOp f D x₀ T p₀ τ θ u = ∫ s in τ..θ, φ s • g s from by
      rw [psiOp_def]; exact intervalIntegral.integral_congr fun s _ ↦ by simp [u, g, map_smul],
      real_inner_comm]
    have hc := (innerSL ℝ w₀).intervalIntegral_comp_comm
      ((hφ_c1.continuous.continuousOn.smul hg_cont).intervalIntegrable_of_Icc
        (μ := MeasureTheory.volume) hτθ.le)
    refine hc.symm.trans (intervalIntegral.integral_congr fun s _ ↦ ?_); simp [real_inner_comm]
  have hlow : ‖w₀‖ ^ 2 / 2 ≤ ⟪psiOp f D x₀ T p₀ τ θ u, w₀⟫_ℝ := by
    rw [hinner_comm]
    have hginner_cont : ContinuousOn (fun s ↦ ⟪g s, w₀⟫_ℝ) (Set.Icc τ θ) := by
      rw [hinner_eq]; exact (innerSL ℝ w₀).continuous.comp_continuousOn hg_cont
    calc ‖w₀‖ ^ 2 / 2 = (∫ s in τ..θ, φ s) * (‖w₀‖ ^ 2 / 2) := by rw [hφ_int, one_mul]
      _ = ∫ s in τ..θ, φ s * (‖w₀‖ ^ 2 / 2) := by rw [intervalIntegral.integral_mul_const]
      _ ≤ ∫ s in τ..θ, φ s * ⟪g s, w₀⟫_ℝ := intervalIntegral.integral_mono_on hτθ.le
          ((hφ_c1.continuous.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc hτθ.le)
          ((hφ_c1.continuous.continuousOn.mul hginner_cont).intervalIntegrable_of_Icc hτθ.le)
          fun s _ ↦ by
            by_cases hs_in : s ∈ Set.Icc (s₀ - δ) (s₀ + δ)
            · exact mul_le_mul_of_nonneg_left (hr_sub (Metric.mem_ball.mpr (by
                rw [Real.dist_eq, abs_lt]
                constructor <;> linarith [hs_in.1, hs_in.2, hδ_le_r2]))).2 (hφ_nn s)
            · simp [hφ_zero s hs_in]
  have hpsi_pos : 0 < ‖psiOp f D x₀ T p₀ τ θ (fun t ↦ p₁ t - p₀ t)‖ := by
    rw [hsub_eq]
    exact pos_of_mul_pos_left
      (lt_of_lt_of_le (by positivity) (hlow.trans (real_inner_le_norm _ _))) (norm_nonneg w₀)
  have hl1D_pos : 0 < l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)) := by
    rw [l1NormOn_def]
    refine intervalIntegral.integral_pos hτθ (continuousOn_matrix_toEuclideanLin_apply
      ((continuousOn_dmat hf hp₀.continuousOn hx₀).mono (Set.Icc_subset_Icc hτ hθ))
      (by rw [hsub_eq]; exact hu_c1.continuous.continuousOn)).norm
      (fun _ _ ↦ norm_nonneg _) ⟨s₀, Set.Ioo_subset_Icc_self hs₀, ?_⟩
    change 0 < ‖(dmat f D x₀ T p₀ s₀).toEuclideanLin (p₁ s₀ - p₀ s₀)‖
    rw [show p₁ s₀ - p₀ s₀ = φ s₀ • v₀ from by simp [p₁, u], map_smul, norm_smul,
      Real.norm_of_nonneg (hφ_nn s₀)]
    exact mul_pos hφ_s₀ (norm_pos_iff.mpr hDv₀_ne)
  let α : ℝ := 1 / supNormOn τ θ (fun t ↦ p₁ t - p₀ t)
  let β : ℝ := ‖psiOp f D x₀ T p₀ τ θ (fun t ↦ p₁ t - p₀ t)‖ /
    l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t))
  let γ : ℝ := min ((θ - τ) / 8) 1
  have hγ_le_8 : γ ≤ (θ - τ) / 8 := min_le_left _ _
  refine ⟨p₁, α, β, γ, hp₀.add hu_c1.contDiffOn, div_pos one_pos hsup_pos,
    div_pos hpsi_pos hl1D_pos, lt_min (by linarith) one_pos, min_le_right _ _, hsup_pos, hl1D_pos,
    ?_, ?_, ?_, ?_, ?_⟩
  · have hne : supNormOn τ θ (fun t ↦ p₁ t - p₀ t) ≠ 0 := hsup_pos.ne'
    change (1 / supNormOn τ θ (fun t ↦ p₁ t - p₀ t)) * supNormOn τ θ (fun t ↦ p₁ t - p₀ t) ≤ _
    rw [div_mul_cancel₀ _ hne, hsub_eq, hl1_eq_one]
  · change (‖psiOp f D x₀ T p₀ τ θ (fun t ↦ p₁ t - p₀ t)‖ / _) * _ ≤ _
    rw [div_mul_cancel₀ _ hl1D_pos.ne']
  · intro t ht
    rw [show p₁ t - p₀ t = φ t • v₀ from by simp [p₁, u]]
    have hnot : t ∉ Set.Icc (s₀ - δ) (s₀ + δ) := fun hin ↦ by
      dsimp [s₀] at hin; linarith [ht.1.2, hin.1, hδ_le_q, hγ_le_8]
    simp [hφ_zero t hnot]
  · intro t ht
    rw [show p₁ t - p₀ t = φ t • v₀ from by simp [p₁, u]]
    have hnot : t ∉ Set.Icc (s₀ - δ) (s₀ + δ) := fun hin ↦ by
      dsimp [s₀] at hin; linarith [ht.1.1, hin.2, hδ_le_q, hγ_le_8]
    simp [hφ_zero t hnot]
  · intro t ht
    rw [show p₁ t - p₀ t = φ t • v₀ from by simp [p₁, u]]
    simp [hφ_zero t fun hin ↦ ht (hsub_Ioo hin)]

private lemma poly_mode_norm_bound {l : ℕ} {τ θ t : ℝ} {ν m : ℕ} {v₀ : EuclideanSpace ℝ (Fin l)}
    (ht : t ∈ Set.Icc τ θ) :
    let q_t := ((t - τ) ^ (ν + 1) * (θ - t) ^ (ν + 1) * (t - τ) ^ m) • v₀
    let C := (θ - τ) ^ (ν + 2 + m) * ‖v₀‖
    ‖q_t‖ ≤ (t - τ) ^ ν * C ∧ ‖q_t‖ ≤ (θ - t) ^ ν * C := by
  intro q_t C
  have h1 : 0 ≤ t - τ := sub_nonneg.mpr ht.1
  have h2 : 0 ≤ θ - t := sub_nonneg.mpr ht.2
  have h1_le : t - τ ≤ θ - τ := by linarith [ht.2]
  have h2_le : θ - t ≤ θ - τ := by linarith [ht.1]
  have hlen : 0 ≤ θ - τ := by linarith
  have hsc_nn : 0 ≤ (t - τ) ^ (ν + 1) * (θ - t) ^ (ν + 1) * (t - τ) ^ m := by positivity
  have hnorm : ‖q_t‖ = ((t - τ) ^ (ν + 1) * (θ - t) ^ (ν + 1) * (t - τ) ^ m) * ‖v₀‖ := by
    simp only [q_t, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc_nn]
  rw [hnorm]
  constructor
  · rw [show (t - τ) ^ (ν + 1) * (θ - t) ^ (ν + 1) * (t - τ) ^ m =
        (t - τ) ^ ν * ((t - τ) ^ 1 * (θ - t) ^ (ν + 1) * (t - τ) ^ m) from by
      rw [pow_succ, pow_one]; ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v₀))
      (pow_nonneg h1 ν)
    have hmul := mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ h1 h1_le 1) (pow_le_pow_left₀ h2 h2_le (ν + 1))
        (by positivity) (by positivity))
      (pow_le_pow_left₀ h1 h1_le m) (by positivity) (by positivity)
    exact hmul.trans_eq (by rw [← pow_add, ← pow_add]; congr 1; omega)
  · rw [show (t - τ) ^ (ν + 1) * (θ - t) ^ (ν + 1) * (t - τ) ^ m =
        (θ - t) ^ ν * ((t - τ) ^ (ν + 1) * (θ - t) ^ 1 * (t - τ) ^ m) from by
      rw [pow_succ (θ - t), pow_one]; ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v₀))
      (pow_nonneg h2 ν)
    have hmul := mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ h1 h1_le (ν + 1)) (pow_le_pow_left₀ h2 h2_le 1)
        (by positivity) (by positivity))
      (pow_le_pow_left₀ h1 h1_le m) (by positivity) (by positivity)
    exact hmul.trans_eq (by rw [← pow_add, ← pow_add])

/-- For each weighted polynomial mode $q(t) = (t - \tau)^{\nu + 1} (\theta - t)^{\nu + 1}
(t - \tau)^m v_0$ on $[\tau, \theta]$, there exists a positive scalar radius $r > 0$ such that
$c \cdot q$ satisfies all supremum, $L^1$, operator-$L^1$, and endpoint power-law perturbation
bounds relative to a nontrivial seed $p_1$ whenever $|c| \le r$. -/
theorem exists_radius_for_poly_mode {n l : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}
    {τ θ α β γ κ : ℝ} {ν m : ℕ} {p₁ : ℝ → EuclideanSpace ℝ (Fin l)}
    {v₀ : EuclideanSpace ℝ (Fin l)}
    (hτ : 0 ≤ τ) (hτθ : τ < θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hα : 0 < α) (hβ : 0 < β) (hκ : 0 < κ)
    (hsup_pos : 0 < supNormOn τ θ (fun t ↦ p₁ t - p₀ t))
    (hl1D_pos : 0 < l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t))) :
    let q : ℝ → EuclideanSpace ℝ (Fin l) :=
      fun t ↦ ((t - τ) ^ (ν + 1) * (θ - t) ^ (ν + 1) * (t - τ) ^ m) • v₀
    ∃ r > 0, ∀ c : ℝ, |c| ≤ r →
      supNormOn τ θ (c • q) ≤ (1 / 2 : ℝ) * supNormOn τ θ (fun t ↦ p₁ t - p₀ t) ∧
      psiL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ (c • q) ≤
        (β / 2) * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)) ∧
      dmatL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ (c • q) ≤
        l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)) ∧
      l1NormOn τ θ (c • q) ≤ (α / 2) * supNormOn τ θ (fun t ↦ p₁ t - p₀ t) ∧
      (∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin ((c • q) t)‖ ≤
          κ * (t - τ) ^ ν * supNormOn τ θ (fun s ↦ p₁ s - p₀ s)) ∧
      (∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin ((c • q) t)‖ ≤
          κ * (θ - t) ^ ν * supNormOn τ θ (fun s ↦ p₁ s - p₀ s)) := by
  open scoped Matrix.Norms.L2Operator in
  intro q
  set S := supNormOn τ θ (fun t ↦ p₁ t - p₀ t)
  set L := l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t))
  set M_D := supNormOn τ θ (dmat f D x₀ T p₀)
  have hM_D_nn : 0 ≤ M_D := supNormOn_nonneg hτθ.le _
  have hlen_pos : 0 < θ - τ := sub_pos.mpr hτθ
  have hpsi_nn := psiL1Norm_nonneg hτ hτθ.le hθ hf hp₀.continuousOn hx₀
  have hdmat_nn := dmatL1Norm_nonneg hτ hτθ.le hθ hf hp₀.continuousOn hx₀
  set K_sup := supNormOn τ θ q + 1; set K_l1 := l1NormOn τ θ q + 1
  set C_poly := (θ - τ) ^ (ν + 2 + m) * ‖v₀‖
  have hK_sup_pos : 0 < K_sup := by linarith [supNormOn_nonneg hτθ.le q]
  have hK_l1_pos : 0 < K_l1 := by linarith [l1NormOn_nonneg hτθ.le q]
  have hC_poly_nn : 0 ≤ C_poly := by positivity
  set r₁ := ((1 / 2 : ℝ) * S) / K_sup
  set r₂ := ((β / 2) * L) / ((psiL1Norm f D x₀ T p₀ τ θ + 1) * K_l1)
  set r₃ := L / ((dmatL1Norm f D x₀ T p₀ τ θ + 1) * K_l1)
  set r₄ := ((α / 2) * S) / K_l1; set r₅ := (κ * S) / (M_D * C_poly + 1)
  let r := min r₁ (min r₂ (min r₃ (min r₄ r₅)))
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  refine ⟨r, hr_pos, fun c hc ↦ ?_⟩
  have hc₁ : |c| ≤ r₁ := hc.trans (min_le_left _ _)
  have hc₂ : |c| ≤ r₂ := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc₃ : |c| ≤ r₃ :=
    hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc₄ : |c| ≤ r₄ := hc.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hc₅ : |c| ≤ r₅ := hc.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hbd_pt : ∀ {t w : ℝ}, t ∈ Set.Icc τ θ → 0 ≤ w → ‖q t‖ ≤ w * C_poly →
      ‖(dmat f D x₀ T p₀ t).toEuclideanLin ((c • q) t)‖ ≤ κ * w * S := fun {t w} ht hw hqt ↦ by
    have hden : 0 < M_D * C_poly + 1 := by positivity
    calc ‖(dmat f D x₀ T p₀ t).toEuclideanLin ((c • q) t)‖
        ≤ M_D * ‖(c • q) t‖ :=
          norm_dmat_toEuclideanLin_le_supNormOn hτ hθ ht hf hp₀.continuousOn hx₀ ((c • q) t)
      _ = M_D * (|c| * ‖q t‖) := by simp [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      _ ≤ M_D * (|c| * (w * C_poly)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqt (abs_nonneg c)) hM_D_nn
      _ = (|c| * (M_D * C_poly)) * w := by ring
      _ ≤ (r₅ * (M_D * C_poly + 1)) * w := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)).trans
            (mul_le_mul_of_nonneg_right hc₅ hden.le)) hw
      _ = κ * w * S := by rw [div_mul_cancel₀ _ hden.ne']; ring
  refine ⟨?_, ?_, ?_, ?_,
    fun t ht ↦ hbd_pt ht.2 (pow_nonneg (sub_nonneg.mpr ht.2.1) ν) (poly_mode_norm_bound ht.2).1,
    fun t ht ↦ hbd_pt ht.2 (pow_nonneg (sub_nonneg.mpr ht.2.2) ν) (poly_mode_norm_bound ht.2).2⟩
  · rw [supNormOn_smul]
    calc |c| * supNormOn τ θ q ≤ r₁ * K_sup :=
          (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)).trans
            (mul_le_mul_of_nonneg_right hc₁ hK_sup_pos.le)
      _ = (1 / 2 : ℝ) * S := div_mul_cancel₀ _ hK_sup_pos.ne'
  · rw [l1NormOn_smul]
    have hden : 0 < (psiL1Norm f D x₀ T p₀ τ θ + 1) * K_l1 := by positivity
    calc psiL1Norm f D x₀ T p₀ τ θ * (|c| * l1NormOn τ θ q)
        = |c| * (psiL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ q) := by ring
      _ ≤ r₂ * ((psiL1Norm f D x₀ T p₀ τ θ + 1) * K_l1) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith)
            (l1NormOn_nonneg hτθ.le q) (by linarith)) (abs_nonneg c)).trans
            (mul_le_mul_of_nonneg_right hc₂ hden.le)
      _ = (β / 2) * L := div_mul_cancel₀ _ hden.ne'
  · rw [l1NormOn_smul]
    have hden : 0 < (dmatL1Norm f D x₀ T p₀ τ θ + 1) * K_l1 := by positivity
    calc dmatL1Norm f D x₀ T p₀ τ θ * (|c| * l1NormOn τ θ q)
        = |c| * (dmatL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ q) := by ring
      _ ≤ r₃ * ((dmatL1Norm f D x₀ T p₀ τ θ + 1) * K_l1) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith)
            (l1NormOn_nonneg hτθ.le q) (by linarith)) (abs_nonneg c)).trans
            (mul_le_mul_of_nonneg_right hc₃ hden.le)
      _ = L := div_mul_cancel₀ _ hden.ne'
  · rw [l1NormOn_smul]
    calc |c| * l1NormOn τ θ q ≤ r₄ * K_l1 :=
          (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)).trans
            (mul_le_mul_of_nonneg_right hc₄ hK_l1_pos.le)
      _ = (α / 2) * S := div_mul_cancel₀ _ hK_l1_pos.ne'

private lemma zeroPartition_endpoint_cases_local {g : ℝ → ℝ} {T : ℝ}
    (hs : (interiorZeros g T).Finite) (k : Fin (zeroPartitionCount g T + 1)) :
    (g (zeroPartition g T k.castSucc) = 0 ∨ zeroPartition g T k.castSucc = 0) ∧
      (g (zeroPartition g T k.succ) = 0 ∨ zeroPartition g T k.succ = T) := by
  refine ⟨?_, ?_⟩
  · by_cases hk0 : k.val = 0
    · right; have hk : k.castSucc = 0 := Fin.ext hk0; rw [hk, zeroPartition_zero]
    · left
      have hmem := zeroPartition_mem_interiorZeros hs (j := k.castSucc)
        (by simpa using hk0) (by have := k.isLt; simp; omega)
      exact (mem_interiorZeros_iff.mp hmem).2
  · by_cases hklast : k.val = zeroPartitionCount g T
    · right
      have hk : k.succ = Fin.last (zeroPartitionCount g T + 1) := by ext; simp [hklast]
      rw [hk, zeroPartition_last]
    · left
      have hmem := zeroPartition_mem_interiorZeros hs (j := k.succ)
        (by simp) (by have := k.isLt; simp; omega)
      exact (mem_interiorZeros_iff.mp hmem).2

private lemma l1_min_to_product_bounds {q_l1 S L ψ d α β : ℝ}
    (hψ : 0 < ψ) (hd : 0 < d)
    (hmin : q_l1 ≤ min ((β * L) / (2 * ψ)) (min (L / d) ((α / 2) * S))) :
    ψ * q_l1 ≤ (β / 2) * L ∧ d * q_l1 ≤ L ∧ q_l1 ≤ (α / 2) * S := by
  have h1 := (le_div_iff₀ (by positivity : 0 < 2 * ψ)).mp (hmin.trans (min_le_left _ _))
  have h2 := (le_div_iff₀ hd).mp (hmin.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 := hmin.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨by linarith, by linarith, h3⟩

end InternalHelpers

/-! ## 1. Sufficient Pointwise Endpoint Decay Conditions -/

section EndpointPowerBounds

open scoped Matrix.Norms.L2Operator

variable {n l : ℕ}
  {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
  {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}

/-- Sufficient pointwise power-law decay near the left endpoint $\tau$: if
$\|p(t) - p_0(t)\| \le \kappa_0 (t - \tau)^\nu$ on $[\tau, \tau + \gamma) \cap [\tau, \theta]$ and
$\kappa \ge \kappa_0 \sup_{s \in [\tau, \theta]} \|\mathcal{D}(s)\| / \|p - p_0\|_{\tau, \theta}$
(with respect to the Euclidean $\ell^2$ operator norm), then
$\|\mathcal{D}(t)(p(t) - p_0(t))\| \le \kappa (t - \tau)^\nu \|p - p_0\|_{\tau, \theta}$
for all $t \in [\tau, \tau + \gamma) \cap [\tau, \theta]$. -/
theorem norm_dmat_sub_le_of_left_pow_bound {τ θ γ κ₀ κ : ℝ} {ν : ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin l)}
    (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hsup_pos : 0 < supNormOn τ θ (fun s ↦ p s - p₀ s))
    (hκ : (κ₀ * supNormOn τ θ (dmat f D x₀ T p₀)) / supNormOn τ θ (fun s ↦ p s - p₀ s) ≤ κ)
    (hpt : ∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ, ‖p t - p₀ t‖ ≤ κ₀ * (t - τ) ^ ν)
    {t : ℝ} (ht : t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ) :
    ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
      κ * (t - τ) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s) := by
  have hM_nn : 0 ≤ supNormOn τ θ (dmat f D x₀ T p₀) := supNormOn_nonneg hτθ _
  have hpow_nn : 0 ≤ (t - τ) ^ ν := pow_nonneg (sub_nonneg.mpr ht.2.1) ν
  have hκ_mul := (div_le_iff₀ hsup_pos).mp hκ
  calc ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖
      ≤ supNormOn τ θ (dmat f D x₀ T p₀) * ‖p t - p₀ t‖ :=
        norm_dmat_toEuclideanLin_le_supNormOn hτ hθ ht.2 hf hp₀ hx₀ (p t - p₀ t)
    _ ≤ supNormOn τ θ (dmat f D x₀ T p₀) * (κ₀ * (t - τ) ^ ν) :=
        mul_le_mul_of_nonneg_left (hpt t ht) hM_nn
    _ = (κ₀ * supNormOn τ θ (dmat f D x₀ T p₀)) * (t - τ) ^ ν := by ring
    _ ≤ (κ * supNormOn τ θ (fun s ↦ p s - p₀ s)) * (t - τ) ^ ν :=
        mul_le_mul_of_nonneg_right hκ_mul hpow_nn
    _ = κ * (t - τ) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s) := by ring

/-- Sufficient pointwise power-law decay near the right endpoint $\theta$: if
$\|p(t) - p_0(t)\| \le \kappa_0 (\theta - t)^\nu$ on $(\theta - \gamma, \theta] \cap [\tau, \theta]$
and
$\kappa \ge \kappa_0 \sup_{s \in [\tau, \theta]} \|\mathcal{D}(s)\| / \|p - p_0\|_{\tau, \theta}$
(with respect to the Euclidean $\ell^2$ operator norm), then
$\|\mathcal{D}(t)(p(t) - p_0(t))\| \le \kappa (\theta - t)^\nu \|p - p_0\|_{\tau, \theta}$
for all $t \in (\theta - \gamma, \theta] \cap [\tau, \theta]$. -/
theorem norm_dmat_sub_le_of_right_pow_bound {τ θ γ κ₀ κ : ℝ} {ν : ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin l)}
    (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hsup_pos : 0 < supNormOn τ θ (fun s ↦ p s - p₀ s))
    (hκ : (κ₀ * supNormOn τ θ (dmat f D x₀ T p₀)) / supNormOn τ θ (fun s ↦ p s - p₀ s) ≤ κ)
    (hpt : ∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ, ‖p t - p₀ t‖ ≤ κ₀ * (θ - t) ^ ν)
    {t : ℝ} (ht : t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ) :
    ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
      κ * (θ - t) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s) := by
  have hM_nn : 0 ≤ supNormOn τ θ (dmat f D x₀ T p₀) := supNormOn_nonneg hτθ _
  have hpow_nn : 0 ≤ (θ - t) ^ ν := pow_nonneg (sub_nonneg.mpr ht.2.2) ν
  have hκ_mul := (div_le_iff₀ hsup_pos).mp hκ
  calc ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖
      ≤ supNormOn τ θ (dmat f D x₀ T p₀) * ‖p t - p₀ t‖ :=
        norm_dmat_toEuclideanLin_le_supNormOn hτ hθ ht.2 hf hp₀ hx₀ (p t - p₀ t)
    _ ≤ supNormOn τ θ (dmat f D x₀ T p₀) * (κ₀ * (θ - t) ^ ν) :=
        mul_le_mul_of_nonneg_left (hpt t ht) hM_nn
    _ = (κ₀ * supNormOn τ θ (dmat f D x₀ T p₀)) * (θ - t) ^ ν := by ring
    _ ≤ (κ * supNormOn τ θ (fun s ↦ p s - p₀ s)) * (θ - t) ^ ν :=
        mul_le_mul_of_nonneg_right hκ_mul hpow_nn
    _ = κ * (θ - t) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s) := by ring

end EndpointPowerBounds

/-! ## 2. Perturbation Stability of $K(\tau, \theta)$ Across All Four Cases -/

section PerturbationK

variable {n : ℕ}
  {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
  {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin n)}

/-- Perturbation stability of `Papers.arxiv_2512_22053.InKInterval` across all four endpoint
configurations $(K_1)$–$(K_4)$: if $p$ belongs to $K(\tau, \theta)$ with parameters
$(\alpha, \beta, \gamma, \kappa)$ and a $C^1$ perturbation $q$ obeys the small-norm and endpoint
bounds with $0 < \gamma' \le \gamma$, then $p + q$ belongs to $K(\tau, \theta)$ with any positive
constants satisfying $\alpha' \le \alpha / 4$, $\beta' \le \beta / 4$, and
$4 \kappa \le \kappa'$. -/
theorem inKInterval_add_of_perturbation {τ θ α β γ κ α' β' γ' κ' : ℝ} {ν : ℕ}
    {p q : ℝ → EuclideanSpace ℝ (Fin n)}
    (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hp : InKInterval f D x₀ T p₀ τ θ ν α β γ κ p)
    (hq : ContDiffOn ℝ 1 q (Set.Icc 0 T))
    (hq_sup : supNormOn τ θ q ≤ (1 / 2 : ℝ) * supNormOn τ θ (fun t ↦ p t - p₀ t))
    (hq_psi : psiL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ q ≤
      (β / 2) * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)))
    (hq_dmat : dmatL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ q ≤
      l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)))
    (hq_l1 : l1NormOn τ θ q ≤ (α / 2) * supNormOn τ θ (fun t ↦ p t - p₀ t))
    (hγ' : 0 < γ' ∧ γ' ≤ γ)
    (hq_left : (dmat f D x₀ T p₀ τ).det = 0 →
      ∀ t ∈ Set.Ico τ (τ + γ') ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (q t)‖ ≤
          κ * (t - τ) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s))
    (hq_right : (dmat f D x₀ T p₀ θ).det = 0 →
      ∀ t ∈ Set.Ioc (θ - γ') θ ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (q t)‖ ≤
          κ * (θ - t) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s))
    (hα' : 0 < α') (hα'_le : α' ≤ α / 4) (hβ' : 0 < β') (hβ'_le : β' ≤ β / 4)
    (hκ'_ge : 4 * κ ≤ κ') :
    InKInterval f D x₀ T p₀ τ θ ν α' β' γ' κ' (p + q) := by
  rw [inKInterval_iff] at hp ⊢
  rcases hp with ⟨hp_c1, hα, hβ, hp_l1, hp_psi, hcases⟩
  obtain ⟨hl1_new, hpsi_new, hsup_low⟩ :=
    perturb_core_bounds hτ hτθ hθ hf hp₀ hx₀ hp_c1 hq hα hβ hp_l1 hp_psi
      hq_sup hq_psi hq_dmat hq_l1 hα'_le hβ'_le
  have hsup_nn := supNormOn_nonneg hτθ (fun s ↦ (p + q) s - p₀ s)
  refine ⟨hp_c1.add hq, hα', hβ', hl1_new, hpsi_new, ?_⟩
  rcases hcases with ⟨hτd, hθd, _, hκ, hpl, hpr⟩ | ⟨hτ0, hτd, hθd, _, hκ, hpr⟩ |
    ⟨hθT, hτd, hθd, _, hκ, hpl⟩ | ⟨hτ0, hθT, hτd, hθd⟩
  · exact Or.inl ⟨hτd, hθd, hγ'.1, by linarith,
      fun t ht ↦ perturb_endpoint_bound (pow_nonneg (sub_nonneg.mpr ht.2.1) ν) hκ'_ge hsup_low
        (hpl t ⟨⟨ht.1.1, lt_of_lt_of_le ht.1.2 (by linarith [hγ'.2])⟩, ht.2⟩)
        (hq_left hτd t ht) hκ.le hsup_nn,
      fun t ht ↦ perturb_endpoint_bound (pow_nonneg (sub_nonneg.mpr ht.2.2) ν) hκ'_ge hsup_low
        (hpr t ⟨⟨lt_of_le_of_lt (by linarith [hγ'.2]) ht.1.1, ht.1.2⟩, ht.2⟩)
        (hq_right hθd t ht) hκ.le hsup_nn⟩
  · exact Or.inr (Or.inl ⟨hτ0, hτd, hθd, hγ'.1, by linarith,
      fun t ht ↦ perturb_endpoint_bound (pow_nonneg (sub_nonneg.mpr ht.2.2) ν) hκ'_ge hsup_low
        (hpr t ⟨⟨lt_of_le_of_lt (by linarith [hγ'.2]) ht.1.1, ht.1.2⟩, ht.2⟩)
        (hq_right hθd t ht) hκ.le hsup_nn⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hθT, hτd, hθd, hγ'.1, by linarith,
      fun t ht ↦ perturb_endpoint_bound (pow_nonneg (sub_nonneg.mpr ht.2.1) ν) hκ'_ge hsup_low
        (hpl t ⟨⟨ht.1.1, lt_of_lt_of_le ht.1.2 (by linarith [hγ'.2])⟩, ht.2⟩)
        (hq_left hτd t ht) hκ.le hsup_nn⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hτ0, hθT, hτd, hθd⟩))

/-- Quotient-minimum perturbation stability corollary for `Papers.arxiv_2512_22053.InKInterval`
matching the explicit three-way minimum condition on `l1NormOn τ θ q` when `psiL1Norm` and
`dmatL1Norm` are strictly positive. -/
theorem inKInterval_add_of_l1NormOn_le_min {τ θ α β γ κ α' β' γ' κ' : ℝ} {ν : ℕ}
    {p q : ℝ → EuclideanSpace ℝ (Fin n)}
    (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hpsi_pos : 0 < psiL1Norm f D x₀ T p₀ τ θ) (hdmat_pos : 0 < dmatL1Norm f D x₀ T p₀ τ θ)
    (hp : InKInterval f D x₀ T p₀ τ θ ν α β γ κ p)
    (hq : ContDiffOn ℝ 1 q (Set.Icc 0 T))
    (hq_sup : supNormOn τ θ q ≤ (1 / 2 : ℝ) * supNormOn τ θ (fun t ↦ p t - p₀ t))
    (hq_min : l1NormOn τ θ q ≤ min
      ((β * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t))) /
        (2 * psiL1Norm f D x₀ T p₀ τ θ))
      (min (l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) /
        dmatL1Norm f D x₀ T p₀ τ θ)
        ((α / 2) * supNormOn τ θ (fun t ↦ p t - p₀ t))))
    (hγ' : 0 < γ' ∧ γ' ≤ γ)
    (hq_left : (dmat f D x₀ T p₀ τ).det = 0 →
      ∀ t ∈ Set.Ico τ (τ + γ') ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (q t)‖ ≤
          κ * (t - τ) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s))
    (hq_right : (dmat f D x₀ T p₀ θ).det = 0 →
      ∀ t ∈ Set.Ioc (θ - γ') θ ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (q t)‖ ≤
          κ * (θ - t) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s))
    (hα' : 0 < α') (hα'_le : α' ≤ α / 4) (hβ' : 0 < β') (hβ'_le : β' ≤ β / 4)
    (hκ'_ge : 4 * κ ≤ κ') :
    InKInterval f D x₀ T p₀ τ θ ν α' β' γ' κ' (p + q) := by
  obtain ⟨hq_psi, hq_dmat, hq_l1⟩ := l1_min_to_product_bounds hpsi_pos hdmat_pos hq_min
  exact inKInterval_add_of_perturbation hτ hτθ hθ hf hp₀ hx₀ hp hq hq_sup hq_psi hq_dmat hq_l1
    hγ' hq_left hq_right hα' hα'_le hβ' hβ'_le hκ'_ge

end PerturbationK

/-! ## 3. Perturbation Stability of $H(\tau, \theta)$ Across All Four Cases -/

section PerturbationH

variable {n l : ℕ}
  {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
  {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}

/-- Perturbation stability of `Papers.arxiv_2512_22053.InHInterval` across all four endpoint
configurations $(H_1)$–$(H_4)$: if $p$ belongs to $H(\tau, \theta)$ with parameters
$(\alpha, \beta, \gamma, \kappa)$ and a $C^1$ perturbation $q$ obeys the small-norm and linear
endpoint bounds with $0 < \gamma' \le \gamma$, then $p + q$ belongs to $H(\tau, \theta)$ with any
positive constants satisfying $\alpha' \le \alpha / 4$, $\beta' \le \beta / 4$, and
$4 \kappa \le \kappa'$. -/
theorem inHInterval_add_of_perturbation {τ θ α β γ κ α' β' γ' κ' : ℝ}
    {p q : ℝ → EuclideanSpace ℝ (Fin l)}
    (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hp : InHInterval f D x₀ T p₀ τ θ α β γ κ p)
    (hq : ContDiffOn ℝ 1 q (Set.Icc 0 T))
    (hq_sup : supNormOn τ θ q ≤ (1 / 2 : ℝ) * supNormOn τ θ (fun t ↦ p t - p₀ t))
    (hq_psi : psiL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ q ≤
      (β / 2) * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)))
    (hq_dmat : dmatL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ q ≤
      l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)))
    (hq_l1 : l1NormOn τ θ q ≤ (α / 2) * supNormOn τ θ (fun t ↦ p t - p₀ t))
    (hγ' : 0 < γ' ∧ γ' ≤ γ)
    (hq_left : (bmat f D x₀ T p₀ τ).det = 0 →
      ∀ t ∈ Set.Ico τ (τ + γ') ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (q t)‖ ≤
          κ * (t - τ) * supNormOn τ θ (fun s ↦ p s - p₀ s))
    (hq_right : (bmat f D x₀ T p₀ θ).det = 0 →
      ∀ t ∈ Set.Ioc (θ - γ') θ ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (q t)‖ ≤
          κ * (θ - t) * supNormOn τ θ (fun s ↦ p s - p₀ s))
    (hα' : 0 < α') (hα'_le : α' ≤ α / 4) (hβ' : 0 < β') (hβ'_le : β' ≤ β / 4)
    (hκ'_ge : 4 * κ ≤ κ') :
    InHInterval f D x₀ T p₀ τ θ α' β' γ' κ' (p + q) := by
  rw [inHInterval_iff] at hp ⊢
  rcases hp with ⟨hp_c1, hα, hβ, hp_l1, hp_psi, hcases⟩
  obtain ⟨hl1_new, hpsi_new, hsup_low⟩ :=
    perturb_core_bounds hτ hτθ hθ hf hp₀ hx₀ hp_c1 hq hα hβ hp_l1 hp_psi
      hq_sup hq_psi hq_dmat hq_l1 hα'_le hβ'_le
  have hsup_nn := supNormOn_nonneg hτθ (fun s ↦ (p + q) s - p₀ s)
  refine ⟨hp_c1.add hq, hα', hβ', hl1_new, hpsi_new, ?_⟩
  rcases hcases with ⟨hτd, hθd, _, hκ, hpl, hpr⟩ | ⟨hτ0, hτd, hθd, _, hκ, hpr⟩ |
    ⟨hθT, hτd, hθd, _, hκ, hpl⟩ | ⟨hτ0, hθT, hτd, hθd⟩
  · exact Or.inl ⟨hτd, hθd, hγ'.1, by linarith,
      fun t ht ↦ perturb_endpoint_bound (sub_nonneg.mpr ht.2.1) hκ'_ge hsup_low
        (hpl t ⟨⟨ht.1.1, lt_of_lt_of_le ht.1.2 (by linarith [hγ'.2])⟩, ht.2⟩)
        (hq_left hτd t ht) hκ.le hsup_nn,
      fun t ht ↦ perturb_endpoint_bound (sub_nonneg.mpr ht.2.2) hκ'_ge hsup_low
        (hpr t ⟨⟨lt_of_le_of_lt (by linarith [hγ'.2]) ht.1.1, ht.1.2⟩, ht.2⟩)
        (hq_right hθd t ht) hκ.le hsup_nn⟩
  · exact Or.inr (Or.inl ⟨hτ0, hτd, hθd, hγ'.1, by linarith,
      fun t ht ↦ perturb_endpoint_bound (sub_nonneg.mpr ht.2.2) hκ'_ge hsup_low
        (hpr t ⟨⟨lt_of_le_of_lt (by linarith [hγ'.2]) ht.1.1, ht.1.2⟩, ht.2⟩)
        (hq_right hθd t ht) hκ.le hsup_nn⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hθT, hτd, hθd, hγ'.1, by linarith,
      fun t ht ↦ perturb_endpoint_bound (sub_nonneg.mpr ht.2.1) hκ'_ge hsup_low
        (hpl t ⟨⟨ht.1.1, lt_of_lt_of_le ht.1.2 (by linarith [hγ'.2])⟩, ht.2⟩)
        (hq_left hτd t ht) hκ.le hsup_nn⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hτ0, hθT, hτd, hθd⟩))

/-- Quotient-minimum perturbation stability corollary for `Papers.arxiv_2512_22053.InHInterval`
when `psiL1Norm` and `dmatL1Norm` are strictly positive. -/
theorem inHInterval_add_of_l1NormOn_le_min {τ θ α β γ κ α' β' γ' κ' : ℝ}
    {p q : ℝ → EuclideanSpace ℝ (Fin l)}
    (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hpsi_pos : 0 < psiL1Norm f D x₀ T p₀ τ θ) (hdmat_pos : 0 < dmatL1Norm f D x₀ T p₀ τ θ)
    (hp : InHInterval f D x₀ T p₀ τ θ α β γ κ p)
    (hq : ContDiffOn ℝ 1 q (Set.Icc 0 T))
    (hq_sup : supNormOn τ θ q ≤ (1 / 2 : ℝ) * supNormOn τ θ (fun t ↦ p t - p₀ t))
    (hq_min : l1NormOn τ θ q ≤ min
      ((β * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t))) /
        (2 * psiL1Norm f D x₀ T p₀ τ θ))
      (min (l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) /
        dmatL1Norm f D x₀ T p₀ τ θ)
        ((α / 2) * supNormOn τ θ (fun t ↦ p t - p₀ t))))
    (hγ' : 0 < γ' ∧ γ' ≤ γ)
    (hq_left : (bmat f D x₀ T p₀ τ).det = 0 →
      ∀ t ∈ Set.Ico τ (τ + γ') ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (q t)‖ ≤
          κ * (t - τ) * supNormOn τ θ (fun s ↦ p s - p₀ s))
    (hq_right : (bmat f D x₀ T p₀ θ).det = 0 →
      ∀ t ∈ Set.Ioc (θ - γ') θ ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (q t)‖ ≤
          κ * (θ - t) * supNormOn τ θ (fun s ↦ p s - p₀ s))
    (hα' : 0 < α') (hα'_le : α' ≤ α / 4) (hβ' : 0 < β') (hβ'_le : β' ≤ β / 4)
    (hκ'_ge : 4 * κ ≤ κ') :
    InHInterval f D x₀ T p₀ τ θ α' β' γ' κ' (p + q) := by
  obtain ⟨hq_psi, hq_dmat, hq_l1⟩ := l1_min_to_product_bounds hpsi_pos hdmat_pos hq_min
  exact inHInterval_add_of_perturbation hτ hτθ hθ hf hp₀ hx₀ hp hq hq_sup hq_psi hq_dmat hq_l1
    hγ' hq_left hq_right hα' hα'_le hβ' hβ'_le hκ'_ge

end PerturbationH

/-! ## 4. Nondegeneracy and Infinite-Dimensional Families -/

section InfiniteDimensionalFamilies

/-- Nondegeneracy and infinite-dimensionality of each partition interval class
$K(\tau_k, \tau_{k+1})$: for any regular system in `Papers.arxiv_2512_22053.InClassK` with
`0 < T` and `[NeZero n]`, on each subinterval $[\tau_k, \tau_{k+1}]$ there exist positive
constants $(\alpha, \beta, \gamma, \kappa)$, a nontrivial $C^1$ seed $p_1$ in
$K(\tau_k, \tau_{k+1})$, a sequence $q : \mathbb{N} \to (\mathbb{R} \to \mathbb{R}^n)$ of
$C^1$ perturbations whose restrictions to $[\tau_k, \tau_{k+1}]$ are linearly independent over
$\mathbb{R}$, and positive radii $r : \mathbb{N} \to \mathbb{R}$ such that $p_1 + c \cdot q_m$
lies in $K(\tau_k, \tau_{k+1})$ with parameters $(\alpha / 4, \beta / 4, \gamma, 4 \kappa)$ for
all $m \in \mathbb{N}$ and $|c| \le r_m$. -/
theorem exists_infiniteDimensional_family_inKInterval {n : ℕ} [NeZero n]
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 < T) (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (hK : InClassK f D x₀ T p₀)
    (k : Fin (thetaKCount f D x₀ T p₀ + 1)) :
    let τ := tauK f D x₀ T p₀ k.castSucc
    let θ := tauK f D x₀ T p₀ k.succ
    let ν := max (varthetaK f D x₀ T p₀ k.castSucc) (varthetaK f D x₀ T p₀ k.succ)
    ∃ (α β γ κ : ℝ) (p₁ : ℝ → EuclideanSpace ℝ (Fin n))
      (q : ℕ → (ℝ → EuclideanSpace ℝ (Fin n))) (r : ℕ → ℝ),
      0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < κ ∧
      0 < supNormOn τ θ (fun t ↦ p₁ t - p₀ t) ∧
      InKInterval f D x₀ T p₀ τ θ ν α β γ κ p₁ ∧
      (∀ m, ContDiffOn ℝ 1 (q m) (Set.Icc 0 T)) ∧
      LinearIndependent ℝ (fun (m : ℕ) (t : Set.Icc τ θ) ↦ q m t) ∧
      (∀ m, 0 < r m) ∧
      (∀ m c, |c| ≤ r m →
        InKInterval f D x₀ T p₀ τ θ ν (α / 4) (β / 4) γ (4 * κ) (p₁ + c • q m)) := by
  intro τ θ ν
  have hτ_mem : τ ∈ Set.Icc 0 T := tauK_mem_Icc hT.le k.castSucc
  have hθ_mem : θ ∈ Set.Icc 0 T := tauK_mem_Icc hT.le k.succ
  have hτθ : τ < θ := tauK_castSucc_lt_succ hT k
  have hker : ∀ s ∈ Set.Ioo τ θ, LinearMap.ker (dmat f D x₀ T p₀ s).toEuclideanLin = ⊥ := by
    intro s hs
    rw [ker_toEuclideanLin_eq_bot_iff_det_transpose_mul_self_ne_zero, det_transpose_mul_self_sq]
    exact pow_ne_zero 2 (det_dmat_ne_zero_on_Ioo_tauK hT hf hp₀.continuousOn hx₀ hK k hs)
  obtain ⟨p₁, α, β, γ, hp₁_c1, hα, hβ, hγ, -, hsup_pos, hl1D_pos, hp₁_l1, hp₁_psi, hzero_l,
    hzero_r, -⟩ := exists_seed_with_support_in_interior hτ_mem.1 hτθ hθ_mem.2 (NeZero.pos n) hf
    hp₀ hx₀ hker
  have hp₁_inK : InKInterval f D x₀ T p₀ τ θ ν α β γ 1 p₁ := by
    rw [inKInterval_iff]; refine ⟨hp₁_c1, hα, hβ, hp₁_l1, hp₁_psi, ?_⟩
    have hend := zeroPartition_endpoint_cases_local
      (hK.finite_interiorZeros hf hp₀.continuousOn hx₀) (k.cast (by rw [thetaKCount_def]))
    have hleft : (dmat f D x₀ T p₀ τ).det = 0 ∨ τ = 0 := by
      have hc : k.castSucc.cast (by rw [thetaKCount_def]) =
          (k.cast (by rw [thetaKCount_def])).castSucc := rfl
      simpa only [τ, tauK_apply, hc] using hend.1
    have hright : (dmat f D x₀ T p₀ θ).det = 0 ∨ θ = T := by
      have hc : k.succ.cast (by rw [thetaKCount_def]) =
          (k.cast (by rw [thetaKCount_def])).succ := rfl
      simpa only [θ, tauK_apply, hc] using hend.2
    have hpl : ∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)‖ ≤
          1 * (t - τ) ^ ν * supNormOn τ θ (fun s ↦ p₁ s - p₀ s) := fun t ht ↦ by
      rw [hzero_l t ht, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (sub_nonneg.mpr ht.2.1) ν)) hsup_pos.le
    have hpr : ∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)‖ ≤
          1 * (θ - t) ^ ν * supNormOn τ θ (fun s ↦ p₁ s - p₀ s) := fun t ht ↦ by
      rw [hzero_r t ht, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (sub_nonneg.mpr ht.2.2) ν)) hsup_pos.le
    by_cases hτdet : (dmat f D x₀ T p₀ τ).det = 0
    · by_cases hθdet : (dmat f D x₀ T p₀ θ).det = 0
      · exact Or.inl ⟨hτdet, hθdet, hγ, one_pos, hpl, hpr⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hright.resolve_left hθdet, hτdet, hθdet, hγ, one_pos, hpl⟩))
    · by_cases hθdet : (dmat f D x₀ T p₀ θ).det = 0
      · exact Or.inr (Or.inl ⟨hleft.resolve_left hτdet, hτdet, hθdet, hγ, one_pos, hpr⟩)
      · exact Or.inr (Or.inr (Or.inr
          ⟨hleft.resolve_left hτdet, hright.resolve_left hθdet, hτdet, hθdet⟩))
  let v₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h1 : ‖v₀‖ = 1 := by simp [v₀, PiLp.norm_single]
    rw [h0, norm_zero] at h1; exact zero_ne_one h1
  let q : ℕ → (ℝ → EuclideanSpace ℝ (Fin n)) :=
    fun m t ↦ ((t - τ) ^ (ν + 1) * (θ - t) ^ (ν + 1) * (t - τ) ^ m) • v₀
  have hq_c1 : ∀ m, ContDiffOn ℝ 1 (q m) (Set.Icc 0 T) := fun m ↦
    ((((contDiff_id.sub contDiff_const).pow (ν + 1)).mul
      ((contDiff_const.sub contDiff_id).pow (ν + 1))).mul
        ((contDiff_id.sub contDiff_const).pow m)).smul contDiff_const |>.contDiffOn
  choose r hr_pos hr_spec using fun m : ℕ ↦
    exists_radius_for_poly_mode (γ := γ) (ν := ν) (m := m) (v₀ := v₀)
      hτ_mem.1 hτθ hθ_mem.2 hf hp₀ hx₀ hα hβ one_pos hsup_pos hl1D_pos
  refine ⟨α, β, γ, 1, p₁, q, r, hα, hβ, hγ, one_pos, hsup_pos, hp₁_inK, hq_c1,
    linearIndependent_poly_weight_smul hτθ ν hv₀_ne, hr_pos, fun m c hc ↦ ?_⟩
  obtain ⟨hsup_q, hpsi_q, hdmat_q, hl1_q, hl_q, hr_q⟩ := hr_spec m c hc
  exact inKInterval_add_of_perturbation hτ_mem.1 hτθ.le hθ_mem.2 hf hp₀ hx₀ hp₁_inK
    (contDiffOn_const.smul (hq_c1 m)) hsup_q hpsi_q hdmat_q hl1_q ⟨hγ, le_rfl⟩
    (fun _ ↦ hl_q) (fun _ ↦ hr_q) (by positivity) le_rfl (by positivity) le_rfl le_rfl

/-- Nondegeneracy and infinite-dimensionality of each partition interval class
$H(\tau_k, \tau_{k+1})$: for any regular system in `Papers.arxiv_2512_22053.InClassH` with
`0 < T` and `[NeZero l]`, on each subinterval $[\tau_k, \tau_{k+1}]$ there exist positive
constants $(\alpha, \beta, \gamma, \kappa)$, a nontrivial $C^1$ seed $p_1$ in
$H(\tau_k, \tau_{k+1})$, a sequence $q : \mathbb{N} \to (\mathbb{R} \to \mathbb{R}^l)$ of
$C^1$ perturbations whose restrictions to $[\tau_k, \tau_{k+1}]$ are linearly independent over
$\mathbb{R}$, and positive radii $r : \mathbb{N} \to \mathbb{R}$ such that $p_1 + c \cdot q_m$
lies in $H(\tau_k, \tau_{k+1})$ with parameters $(\alpha / 4, \beta / 4, \gamma, 4 \kappa)$ for
all $m \in \mathbb{N}$ and $|c| \le r_m$. -/
theorem exists_infiniteDimensional_family_inHInterval {n l : ℕ} [NeZero l]
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}
    (hT : 0 < T) (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (hH : InClassH f D x₀ T p₀)
    (k : Fin (thetaHCount f D x₀ T p₀ + 1)) :
    let τ := tauH f D x₀ T p₀ k.castSucc
    let θ := tauH f D x₀ T p₀ k.succ
    ∃ (α β γ κ : ℝ) (p₁ : ℝ → EuclideanSpace ℝ (Fin l))
      (q : ℕ → (ℝ → EuclideanSpace ℝ (Fin l))) (r : ℕ → ℝ),
      0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < κ ∧
      0 < supNormOn τ θ (fun t ↦ p₁ t - p₀ t) ∧
      InHInterval f D x₀ T p₀ τ θ α β γ κ p₁ ∧
      (∀ m, ContDiffOn ℝ 1 (q m) (Set.Icc 0 T)) ∧
      LinearIndependent ℝ (fun (m : ℕ) (t : Set.Icc τ θ) ↦ q m t) ∧
      (∀ m, 0 < r m) ∧
      (∀ m c, |c| ≤ r m →
        InHInterval f D x₀ T p₀ τ θ (α / 4) (β / 4) γ (4 * κ) (p₁ + c • q m)) := by
  intro τ θ
  have hτ_mem : τ ∈ Set.Icc 0 T := tauH_mem_Icc hT.le k.castSucc
  have hθ_mem : θ ∈ Set.Icc 0 T := tauH_mem_Icc hT.le k.succ
  have hτθ : τ < θ := tauH_castSucc_lt_succ hT k
  have hker : ∀ s ∈ Set.Ioo τ θ, LinearMap.ker (dmat f D x₀ T p₀ s).toEuclideanLin = ⊥ := by
    intro s hs
    rw [ker_toEuclideanLin_eq_bot_iff_det_transpose_mul_self_ne_zero, ← bmat_def]
    exact det_bmat_ne_zero_on_Ioo_tauH hT hf hp₀.continuousOn hx₀ hH k hs
  obtain ⟨p₁, α, β, γ, hp₁_c1, hα, hβ, hγ, -, hsup_pos, hl1D_pos, hp₁_l1, hp₁_psi, hzero_l,
    hzero_r, -⟩ := exists_seed_with_support_in_interior hτ_mem.1 hτθ hθ_mem.2 (NeZero.pos l) hf
    hp₀ hx₀ hker
  have hp₁_inH : InHInterval f D x₀ T p₀ τ θ α β γ 1 p₁ := by
    rw [inHInterval_iff]; refine ⟨hp₁_c1, hα, hβ, hp₁_l1, hp₁_psi, ?_⟩
    have hend := zeroPartition_endpoint_cases_local
      (hH.finite_interiorZeros hf hp₀.continuousOn hx₀) (k.cast (by rw [thetaHCount_def]))
    have hleft : (bmat f D x₀ T p₀ τ).det = 0 ∨ τ = 0 := by
      have hc : k.castSucc.cast (by rw [thetaHCount_def]) =
          (k.cast (by rw [thetaHCount_def])).castSucc := rfl
      simpa only [τ, tauH_apply, hc] using hend.1
    have hright : (bmat f D x₀ T p₀ θ).det = 0 ∨ θ = T := by
      have hc : k.succ.cast (by rw [thetaHCount_def]) =
          (k.cast (by rw [thetaHCount_def])).succ := rfl
      simpa only [θ, tauH_apply, hc] using hend.2
    have hpl : ∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)‖ ≤
          1 * (t - τ) * supNormOn τ θ (fun s ↦ p₁ s - p₀ s) := fun t ht ↦ by
      rw [hzero_l t ht, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (sub_nonneg.mpr ht.2.1)) hsup_pos.le
    have hpr : ∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)‖ ≤
          1 * (θ - t) * supNormOn τ θ (fun s ↦ p₁ s - p₀ s) := fun t ht ↦ by
      rw [hzero_r t ht, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (sub_nonneg.mpr ht.2.2)) hsup_pos.le
    by_cases hτdet : (bmat f D x₀ T p₀ τ).det = 0
    · by_cases hθdet : (bmat f D x₀ T p₀ θ).det = 0
      · exact Or.inl ⟨hτdet, hθdet, hγ, one_pos, hpl, hpr⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hright.resolve_left hθdet, hτdet, hθdet, hγ, one_pos, hpl⟩))
    · by_cases hθdet : (bmat f D x₀ T p₀ θ).det = 0
      · exact Or.inr (Or.inl ⟨hleft.resolve_left hτdet, hτdet, hθdet, hγ, one_pos, hpr⟩)
      · exact Or.inr (Or.inr (Or.inr
          ⟨hleft.resolve_left hτdet, hright.resolve_left hθdet, hτdet, hθdet⟩))
  let v₀ : EuclideanSpace ℝ (Fin l) := EuclideanSpace.single (0 : Fin l) (1 : ℝ)
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h1 : ‖v₀‖ = 1 := by simp [v₀, PiLp.norm_single]
    rw [h0, norm_zero] at h1; exact zero_ne_one h1
  let q : ℕ → (ℝ → EuclideanSpace ℝ (Fin l)) :=
    fun m t ↦ ((t - τ) ^ (1 + 1) * (θ - t) ^ (1 + 1) * (t - τ) ^ m) • v₀
  have hq_c1 : ∀ m, ContDiffOn ℝ 1 (q m) (Set.Icc 0 T) := fun m ↦
    ((((contDiff_id.sub contDiff_const).pow 2).mul
      ((contDiff_const.sub contDiff_id).pow 2)).mul
        ((contDiff_id.sub contDiff_const).pow m)).smul contDiff_const |>.contDiffOn
  choose r hr_pos hr_spec using fun m : ℕ ↦
    exists_radius_for_poly_mode (γ := γ) (ν := 1) (m := m) (v₀ := v₀)
      hτ_mem.1 hτθ hθ_mem.2 hf hp₀ hx₀ hα hβ one_pos hsup_pos hl1D_pos
  refine ⟨α, β, γ, 1, p₁, q, r, hα, hβ, hγ, one_pos, hsup_pos, hp₁_inH, hq_c1,
    linearIndependent_poly_weight_smul hτθ 1 hv₀_ne, hr_pos, fun m c hc ↦ ?_⟩
  obtain ⟨hsup_q, hpsi_q, hdmat_q, hl1_q, hl_q, hr_q⟩ := hr_spec m c hc
  exact inHInterval_add_of_perturbation hτ_mem.1 hτθ.le hθ_mem.2 hf hp₀ hx₀ hp₁_inH
    (contDiffOn_const.smul (hq_c1 m)) hsup_q hpsi_q hdmat_q hl1_q ⟨hγ, le_rfl⟩
    (fun _ t ht ↦ by simpa only [pow_one] using hl_q t ht)
    (fun _ t ht ↦ by simpa only [pow_one] using hr_q t ht)
    (by positivity) le_rfl (by positivity) le_rfl le_rfl

end InfiniteDimensionalFamilies

end Papers.arxiv_2512_22053
