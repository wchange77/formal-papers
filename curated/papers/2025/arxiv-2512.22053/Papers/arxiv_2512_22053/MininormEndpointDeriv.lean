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

public import Papers.arxiv_2512_22053.MatrixMininorm
public import Papers.arxiv_2512_22053.MininormSpectralDeriv

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Endpoint Differentiability of the Matrix Mininorm

This module proves endpoint $C^1$-regularity and quantitative one-sided derivative formulas for
the Euclidean matrix mininorm $\mu(A(t)) = \min_{\|v\|_2 = 1} \|A(t) v\|_2$ at second-order
determinant degeneracies of the Gram matrix $B(t) = A(t)^T A(t)$ (`arXiv:2512.22053v1`,
`main.tex`), under standard Lean axioms:

1. **Left-endpoint $C^1$-regularity and right derivative**:
   `Papers.arxiv_2512_22053.contDiffOn_mininorm_of_det_asymp_left` shows that if $A$ is $C^1$ on
   $[a, b]$, $B(t)$ is nonsingular on $(a, b)$, $\det B(a) = 0$, and
   $\det B(t) = h_a^2 (t - a)^2 + o((t - a)^2)$ as $t \to a^+$ with $h_a > 0$, then
   $t \mapsto \mu(A(t))$ is $C^1$ on $[a, a + \delta]$ for some $\delta > 0$ with right derivative
   $h_a / \sqrt{\Lambda_a}$ at $a$, where $\Lambda_a$ is the product of the nonzero eigenvalues of
   $B(a)$.
2. **Right-endpoint $C^1$-regularity and left derivative**:
   `Papers.arxiv_2512_22053.contDiffOn_mininorm_of_det_asymp_right` deduces the symmetric
   statement on $[b - \delta, b]$ with left derivative $-h_b / \sqrt{\Lambda_b}$ at $b$ via time
   reversal $t \mapsto a + b - t$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2512_22053`:

* `contDiffOn_mininorm_of_det_asymp_left`
* `contDiffOn_mininorm_of_det_asymp_right`

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Lines 675–757: `contDiffOn_mininorm_of_det_asymp_left`,
    `contDiffOn_mininorm_of_det_asymp_right`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Papers.arxiv_2512_22053

section EndpointDeriv

private lemma tendsto_det_div_sq_of_hasZeroAsymp {l : ℕ} {B : ℝ → Matrix (Fin l) (Fin l) ℝ}
    {a b h_a : ℝ} (hab : a < b)
    (ha_asymp : HasZeroAsympOrder (fun t ↦ (B t).det) a 2 (h_a ^ 2) (Set.Icc a b)) :
    Tendsto (fun t ↦ (B t).det / (t - a) ^ 2) (𝓝[>] a) (𝓝 (h_a ^ 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hbound : {x : ℝ | ‖(B (a + x)).det - h_a ^ 2 * x ^ 2‖ ≤ (ε / 2) * ‖x ^ 2‖} ∈
      𝓝[{u : ℝ | a + u ∈ Set.Icc a b}] 0 :=
    (hasZeroAsympOrder_iff.mp ha_asymp).bound (half_pos hε)
  rw [Metric.mem_nhdsWithin_iff] at hbound
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hbound
  refine ⟨min δ₀ (b - a), lt_min hδ₀_pos (sub_pos.mpr hab), fun t ht_gt ht_dist ↦ ?_⟩
  have ht_pos : 0 < t - a := sub_pos.mpr (Set.mem_Ioi.mp ht_gt)
  have ht_lt_δ : t - a < δ₀ :=
    lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_dist)
      (min_le_left δ₀ (b - a))
  have ht_lt_ba : t - a < b - a :=
    lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_dist)
      (min_le_right δ₀ (b - a))
  have hu_ball : t - a ∈ Metric.ball (0 : ℝ) δ₀ := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht_pos] using ht_lt_δ
  have hu_S : t - a ∈ {u : ℝ | a + u ∈ Set.Icc a b} := by
    change a + (t - a) ∈ Set.Icc a b
    exact ⟨by linarith, by linarith⟩
  have h_ineq : ‖(B (a + (t - a))).det - h_a ^ 2 * (t - a) ^ 2‖ ≤
      (ε / 2) * ‖(t - a) ^ 2‖ := hδ₀ ⟨hu_ball, hu_S⟩
  have hsq_pos : 0 < (t - a) ^ 2 := pow_pos ht_pos 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsq_pos, show a + (t - a) = t by ring]
    at h_ineq
  rw [Real.dist_eq, show (B t).det / (t - a) ^ 2 - h_a ^ 2 =
      ((B t).det - h_a ^ 2 * (t - a) ^ 2) / (t - a) ^ 2 by field_simp,
    abs_div, abs_of_pos hsq_pos]
  exact ((div_le_iff₀ hsq_pos).mpr h_ineq).trans_lt (half_lt_self hε)

private lemma continuousOn_intervalIntegral_shift {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {a ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContinuousOn f (Set.Ioo (a - ρ) (a + ρ))) :
    ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..1, f (a + u * (t - a)))
      (Set.Ioo (a - ρ) (a + ρ)) := by
  intro t₀ ht₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t₀ ht₀
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hball_sub : Metric.closedBall t₀ r' ⊆ Set.Ioo (a - ρ) (a + ρ) :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  let Kset : Set (ℝ × ℝ) := Metric.closedBall t₀ r' ×ˢ Set.Icc (0 : ℝ) 1
  have ha_mem : a ∈ Set.Ioo (a - ρ) (a + ρ) := ⟨by linarith, by linarith⟩
  have hK_maps : Set.MapsTo (fun p : ℝ × ℝ ↦ a + p.2 * (p.1 - a)) Kset
      (Set.Ioo (a - ρ) (a + ρ)) := by
    rintro ⟨t, u⟩ ⟨ht_ball, hu_Icc⟩
    have hpt := (convex_Ioo (a - ρ) (a + ρ)).add_smul_sub_mem ha_mem (hball_sub ht_ball) hu_Icc
    simpa [smul_eq_mul] using hpt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ r').prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ a + p.2 * (p.1 - a)).continuousOn hK_maps)
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      MeasureTheory.AEStronglyMeasurable (fun u ↦ f (a + u * (t - a)))
        (MeasureTheory.volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [Metric.closedBall_mem_nhds t₀ hr'_pos] with t ht
    have hslice : ContinuousOn (fun u ↦ f (a + u * (t - a))) (Set.Icc 0 1) :=
      hf.comp (by fun_prop : Continuous fun u : ℝ ↦ a + u * (t - a)).continuousOn
        fun u hu ↦ hK_maps (Set.mk_mem_prod ht hu)
    rw [Set.uIoc_of_le zero_le_one]
    exact (hslice.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᶠ t in 𝓝 t₀, ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.uIoc 0 1 →
      ‖f (a + u * (t - a))‖ ≤ C := by
    filter_upwards [Metric.closedBall_mem_nhds t₀ hr'_pos] with t ht
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    exact hC (t, u) ⟨ht, Set.Ioc_subset_Icc_self hu⟩
  have h_cont : ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.uIoc 0 1 →
      ContinuousAt (fun t ↦ f (a + u * (t - a))) t₀ := by
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hmem_pt : a + u * (t₀ - a) ∈ Set.Ioo (a - ρ) (a + ρ) :=
      hK_maps (Set.mk_mem_prod (Metric.mem_closedBall_self hr'_pos.le)
        (Set.Ioc_subset_Icc_self hu))
    have hshift : Continuous (fun t : ℝ ↦ a + u * (t - a)) := by fun_prop
    exact ContinuousAt.comp (g := f) (hf.continuousAt (isOpen_Ioo.mem_nhds hmem_pt))
      (hshift.continuousAt (x := t₀))
  exact (intervalIntegral.continuousAt_of_dominated_interval hF_meas h_bound
    intervalIntegrable_const h_cont).continuousWithinAt

private lemma contDiffOn_norm_of_factor_Icc {n : ℕ} {a δ ρ : ℝ} (hδ : 0 < δ) (hδρ : δ < ρ)
    {w w₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hw_cd : ContDiffOn ℝ 1 w (Set.Ioo (a - ρ) (a + ρ)))
    (hw₀_cont : ContinuousOn w₀ (Set.Icc a (a + δ)))
    (hw_factor : ∀ t ∈ Set.Icc a (a + δ), w t = (t - a) • w₀ t)
    (hw₀_ne : ∀ t ∈ Set.Icc a (a + δ), w₀ t ≠ 0)
    (hw₀_a : w₀ a = deriv w a)
    (hwt_ne : ∀ t ∈ Set.Ioo a (a + δ), w t ≠ 0) :
    ContDiffOn ℝ 1 (fun t ↦ ‖w t‖) (Set.Icc a (a + δ)) ∧
      HasDerivWithinAt (fun t ↦ ‖w t‖) ‖deriv w a‖ (Set.Icc a (a + δ)) a := by
  have hIcc_sub_Ioo : Set.Icc a (a + δ) ⊆ Set.Ioo (a - ρ) (a + ρ) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hw_deriv_cont : ContinuousOn (deriv w) (Set.Ioo (a - ρ) (a + ρ)) :=
    hw_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  let g : ℝ → ℝ := fun t ↦ ⟪‖w₀ t‖⁻¹ • w₀ t, deriv w t⟫_ℝ
  have hg_cont : ContinuousOn g (Set.Icc a (a + δ)) := by
    have hinv : ContinuousOn (fun t ↦ ‖w₀ t‖⁻¹) (Set.Icc a (a + δ)) :=
      hw₀_cont.norm.inv₀ fun t ht ↦ norm_ne_zero_iff.mpr (hw₀_ne t ht)
    exact (hinv.smul hw₀_cont).inner (hw_deriv_cont.mono hIcc_sub_Ioo)
  have hf_cont : ContinuousOn (fun t ↦ ‖w t‖) (Set.Icc a (a + δ)) :=
    (hw_cd.continuousOn.mono hIcc_sub_Ioo).norm
  have hf_deriv : ∀ t ∈ Set.Ioo a (a + δ), HasDerivAt (fun s ↦ ‖w s‖) (g t) t := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc a (a + δ) := Set.Ioo_subset_Icc_self ht
    have ht_Ioo : t ∈ Set.Ioo (a - ρ) (a + ρ) := hIcc_sub_Ioo ht_Icc
    have hw_at : HasDerivAt w (deriv w t) t :=
      ((hw_cd.differentiableOn one_ne_zero t ht_Ioo).differentiableAt
        (isOpen_Ioo.mem_nhds ht_Ioo)).hasDerivAt
    have hwt_pos : 0 < t - a := sub_pos.mpr ht.1
    have hsq : HasDerivAt (fun s ↦ ‖w s‖ ^ 2) (2 * ⟪w t, deriv w t⟫_ℝ) t := hw_at.norm_sq
    have hsqrt := hsq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hwt_ne t ht)))
    have hnorm_deriv : HasDerivAt (fun s ↦ ‖w s‖) (⟪w t, deriv w t⟫_ℝ / ‖w t‖) t := by
      simp_rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
      have hsimp : (2 * ⟪w t, deriv w t⟫_ℝ) / (2 * ‖w t‖) = ⟪w t, deriv w t⟫_ℝ / ‖w t‖ :=
        mul_div_mul_left _ _ two_ne_zero
      rwa [hsimp] at hsqrt
    have hg_eq : ⟪w t, deriv w t⟫_ℝ / ‖w t‖ = g t := by
      rw [hw_factor t ht_Icc, norm_smul, Real.norm_of_nonneg hwt_pos.le, real_inner_smul_left]
      simp only [g, real_inner_smul_left]
      field_simp [hwt_pos.ne', norm_ne_zero_iff.mpr (hw₀_ne t ht_Icc)]
    rwa [hg_eq] at hnorm_deriv
  let J : ℕ → ℝ → ℝ := fun k ↦ match k with
    | 0 => fun t ↦ ‖w t‖
    | _ => g
  have hcd : ContDiffOn ℝ 1 (fun t ↦ ‖w t‖) (Set.Icc a (a + δ)) := by
    refine TauCeti.contDiffOn_Icc_of_continuous_jet (J := J)
      (fun _ _ ↦ rfl) (fun j hj ↦ ?_) (fun j hj t ht ↦ ?_)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · exact hf_cont
      · exact hg_cont
    · have hj0 : j = 0 := by omega
      subst hj0
      exact hf_deriv t ht
  have ha_mem : a ∈ Set.Icc a (a + δ) := Set.left_mem_Icc.mpr (by linarith)
  have hderiv_a := TauCeti.hasDerivWithinAt_Icc_of_continuousOn hf_cont hg_cont hf_deriv ha_mem
  have hga : g a = ‖deriv w a‖ := by
    have hne : ‖deriv w a‖ ≠ 0 := norm_ne_zero_iff.mpr (hw₀_a ▸ hw₀_ne a ha_mem)
    simp only [g, hw₀_a, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hne]
  exact ⟨hcd, hga ▸ hderiv_a⟩

private lemma tendsto_eigenvalues₀_at {l : ℕ} [NeZero l] {a : ℝ}
    {extB : ℝ → Matrix (Fin l) (Fin l) ℝ}
    (hextB_cd : ∀ i j, ContDiff ℝ 1 (fun t ↦ extB t i j))
    (hBt : ∀ t, (extB t).IsHermitian)
    (j : Fin (Fintype.card (Fin l))) :
    Tendsto (fun t ↦ (hBt t).eigenvalues₀ j) (𝓝 a) (𝓝 ((hBt a).eigenvalues₀ j)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl_pos_r : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hentry_ev : ∀ᶠ t in 𝓝 a, ∀ i k, |extB t i k - extB a i k| ≤ ε / (2 * l) := by
    have hfin : ∀ p : Fin l × Fin l, ∀ᶠ t in 𝓝 a,
        |extB t p.1 p.2 - extB a p.1 p.2| < ε / (2 * l) := fun p ↦
      (((hextB_cd p.1 p.2).continuous.sub continuous_const).abs.continuousAt).eventually_lt
        continuousAt_const (by rw [Pi.sub_apply, sub_self, abs_zero]; positivity)
    rw [← Filter.eventually_all] at hfin
    exact hfin.mono fun t ht i k ↦ (ht (i, k)).le
  filter_upwards [hentry_ev] with t ht
  rw [Real.dist_eq]
  have hweyl := (hBt t).abs_eigenvalues₀_sub_le_of_entry_le (hBt a)
    (fun i k ↦ by simpa only [Real.norm_eq_abs] using ht i k) j
  rw [Fintype.card_fin] at hweyl
  have hlt_ε : (l : ℝ) * (ε / (2 * l)) < ε := by
    rw [show (l : ℝ) * (ε / (2 * l)) = ε / 2 by field_simp]
    exact half_lt_self hε
  exact hweyl.trans_lt hlt_ε

private lemma det_eq_prod_eigenvalues₀_split {l : ℕ} [NeZero l]
    {M : Matrix (Fin l) (Fin l) ℝ} (hM : M.IsHermitian) :
    M.det = (∏ i : Fin (l - 1), hM.eigenvalues₀
      ⟨i.val, (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le l 1)).trans_eq (Fintype.card_fin l).symm⟩) *
      hM.eigenvalues₀ ⟨Fintype.card (Fin l) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let e : Fin (Fintype.card (Fin l)) ≃ Fin l :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin l)))
  have hprod : M.det = ∏ i : Fin (Fintype.card (Fin l)), hM.eigenvalues₀ i := by
    have h1 := hM.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [h1, ← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [e]
  let e' : Fin (l - 1 + 1) ≃ Fin (Fintype.card (Fin l)) :=
    finCongr (by rw [Fintype.card_fin, Nat.sub_add_cancel (NeZero.pos l)])
  rw [hprod, ← Equiv.prod_comp e', Fin.prod_univ_castSucc]
  congr 2
  ext
  simp [e', Fintype.card_fin]

private lemma eigenvalue_eq_minEigenvalue_of_gap {l : ℕ} [NeZero l]
    {M : Matrix (Fin l) (Fin l) ℝ} (hM : M.IsHermitian) {lam c : ℝ}
    {q : EuclideanSpace ℝ (Fin l)} (hq : ‖q‖ = 1)
    (heig : M.toEuclideanLin q = lam • q)
    (hlam_lt : lam < c / 2)
    (hgap : ∀ j : Fin (Fintype.card (Fin l)), j.val < l - 1 → c / 2 < hM.eigenvalues₀ j) :
    lam = Matrix.minEigenvalue M := by
  let e : Fin (Fintype.card (Fin l)) ≃ Fin l :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin l)))
  have hqt_ne : q ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hq; exact zero_ne_one hq
  have hbasis_ne : ∃ k : Fin l, ⟪hM.eigenvectorBasis k, q⟫_ℝ ≠ 0 := by
    by_contra h_all; push Not at h_all; apply hqt_ne
    apply hM.eigenvectorBasis.repr.injective; ext k
    rw [map_zero, PiLp.zero_apply, hM.eigenvectorBasis.repr_apply_apply]; exact h_all k
  obtain ⟨k, hk_ne⟩ := hbasis_ne
  have hmul :
      lam * ⟪hM.eigenvectorBasis k, q⟫_ℝ = hM.eigenvalues k * ⟪hM.eigenvectorBasis k, q⟫_ℝ :=
    calc lam * ⟪hM.eigenvectorBasis k, q⟫_ℝ
        = ⟪hM.eigenvectorBasis k, lam • q⟫_ℝ := (real_inner_smul_right _ _ _).symm
      _ = ⟪hM.eigenvectorBasis k, M.toEuclideanLin q⟫_ℝ := by rw [heig]
      _ = ⟪M.toEuclideanLin (hM.eigenvectorBasis k), q⟫_ℝ :=
          ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) _ _).symm
      _ = hM.eigenvalues k * ⟪hM.eigenvectorBasis k, q⟫_ℝ := by
          rw [toEuclideanLin_eigenvectorBasis hM k, real_inner_smul_left]
  have hlam_j : lam = hM.eigenvalues₀ (e.symm k) := by
    rw [← hM.eigenvalues_apply_equivOfCardEq (e.symm k)]
    simpa [e] using mul_right_cancel₀ hk_ne hmul
  have hnot_lt : ¬ (e.symm k).val < l - 1 := fun hlt ↦ by linarith [hlam_lt, hgap (e.symm k) hlt]
  have hlt_l : (e.symm k).val < l := lt_of_lt_of_eq (e.symm k).isLt (Fintype.card_fin l)
  have hj_last : e.symm k =
      ⟨Fintype.card (Fin l) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    apply Fin.ext; dsimp; have hcf := Fintype.card_fin l; omega
  rw [hlam_j, hj_last, Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hM,
    hM.minEigenvalue_eq_eigenvalues₀_last]

private lemma deriv_norm_eigenbranch_at {n : ℕ} {a b ρ h_a : ℝ} (hab : a < b) (hρ : 0 < ρ)
    (hh_a : 0 < h_a) {w : ℝ → EuclideanSpace ℝ (Fin n)} {g Λ_fn : ℝ → ℝ}
    (hw_cd : ContDiffOn ℝ 1 w (Set.Ioo (a - ρ) (a + ρ))) (hwa : w a = 0)
    (hlim_g : Tendsto (fun t ↦ g t / (t - a) ^ 2) (𝓝[>] a) (𝓝 (h_a ^ 2)))
    (hΛ_cont : ContinuousAt Λ_fn a) (hΛ_pos : 0 < Λ_fn a)
    (hrel : ∀ t ∈ Set.Ioo a (min b (a + ρ)), Λ_fn t ≠ 0 ∧ g t = Λ_fn t * ‖w t‖ ^ 2) :
    ‖deriv w a‖ = h_a / Real.sqrt (Λ_fn a) ∧ deriv w a ≠ 0 := by
  have hlim_ratio : Tendsto (fun t ↦ g t / (t - a) ^ 2 / Λ_fn t)
      (𝓝[>] a) (𝓝 (h_a ^ 2 / Λ_fn a)) :=
    hlim_g.div (hΛ_cont.tendsto.mono_left nhdsWithin_le_nhds) hΛ_pos.ne'
  have hcongr_w : (fun t ↦ g t / (t - a) ^ 2 / Λ_fn t) =ᶠ[𝓝[>] a]
      (fun t ↦ ‖(t - a)⁻¹ • w t‖ ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hab (lt_add_of_pos_right a hρ))] with t ht
    obtain ⟨hΛ_ne, hg_eq⟩ := hrel t ht
    have ht_pos : 0 < t - a := sub_pos.mpr ht.1
    rw [hg_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), mul_pow, inv_pow]
    field_simp [hΛ_ne, ht_pos.ne']
  have hw_diff_a : HasDerivAt w (deriv w a) a := by
    have ha_Ioo : a ∈ Set.Ioo (a - ρ) (a + ρ) := ⟨by linarith, by linarith⟩
    exact ((hw_cd.differentiableOn one_ne_zero a ha_Ioo).differentiableAt
      (isOpen_Ioo.mem_nhds ha_Ioo)).hasDerivAt
  have hlim_slope : Tendsto (fun t ↦ (t - a)⁻¹ • w t) (𝓝[>] a) (𝓝 (deriv w a)) := by
    have htend_sub : Tendsto (fun t : ℝ ↦ t - a) (𝓝 a) (𝓝 0) := by
      simpa only [id_eq, sub_self] using
        (tendsto_id.sub tendsto_const_nhds : Tendsto (fun t : ℝ ↦ id t - a) (𝓝 a) (𝓝 (a - a)))
    have hmap : Tendsto (fun t ↦ t - a) (𝓝[>] a) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend_sub.mono_left nhdsWithin_le_nhds,
        eventually_mem_set.mpr (Filter.Eventually.mono self_mem_nhdsWithin fun _ ht ↦
          sub_pos.mpr ht)⟩
    exact (hw_diff_a.tendsto_slope_zero_right.comp hmap).congr fun t ↦ by simp [hwa]
  have heq_sq : ‖deriv w a‖ ^ 2 = h_a ^ 2 / Λ_fn a :=
    tendsto_nhds_unique ((continuous_norm.pow 2).continuousAt.tendsto.comp hlim_slope)
      (hlim_ratio.congr' hcongr_w)
  have hnorm_eq : ‖deriv w a‖ = h_a / Real.sqrt (Λ_fn a) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      (heq_sq.trans (by rw [div_pow, Real.sq_sqrt hΛ_pos.le]))
  refine ⟨hnorm_eq, fun h0 ↦ ?_⟩
  have hpos : 0 < h_a / Real.sqrt (Λ_fn a) := div_pos hh_a (Real.sqrt_pos.mpr hΛ_pos)
  rw [h0, norm_zero] at hnorm_eq
  linarith

private lemma mininorm_eigenbranch_near_left {n l : ℕ} [NeZero l] (hle : l ≤ n)
    {a b : ℝ} (hab : a < b) {A extA : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hext_cd : ∀ i j, ContDiff ℝ 1 (fun t ↦ extA t i j))
    (hext_eq : ∀ t ∈ Set.Icc a b, extA t = A t)
    (ha_zero : ((A a)ᵀ * A a).det = 0) {h_a : ℝ} (hh_a : 0 < h_a)
    (ha_asymp : HasZeroAsympOrder (fun t ↦ ((A t)ᵀ * A t).det) a 2 (h_a ^ 2)
      (Set.Icc a b)) :
    ∃ (ρ : ℝ) (w : ℝ → EuclideanSpace ℝ (Fin n)), 0 < ρ ∧
      ContDiffOn ℝ 1 w (Set.Ioo (a - ρ) (a + ρ)) ∧ w a = 0 ∧
      (∀ t ∈ Set.Icc a b ∩ Set.Ioo (a - ρ) (a + ρ), ‖w t‖ = mininorm (A t)) ∧
      ‖deriv w a‖ = h_a / Real.sqrt (nonzeroEigenvalueProd ((A a)ᵀ * A a)
        (posSemidef_transpose_mul_self_rect (A a)).isHermitian) ∧
      deriv w a ≠ 0 := by
  classical
  let B : ℝ → Matrix (Fin l) (Fin l) ℝ := fun t ↦ (A t)ᵀ * A t
  have hBa : (B a).IsHermitian := (posSemidef_transpose_mul_self_rect (A a)).isHermitian
  have hpsd_a : (B a).PosSemidef := posSemidef_transpose_mul_self_rect (A a)
  let extB : ℝ → Matrix (Fin l) (Fin l) ℝ := fun t ↦ (extA t)ᵀ * extA t
  have hextB_cd : ∀ i j, ContDiff ℝ 1 (fun t ↦ extB t i j) := fun i j ↦ by
    simp only [extB, Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiff.sum fun k _ ↦ (hext_cd k i).mul (hext_cd k j)
  have hextB_eq : ∀ t ∈ Set.Icc a b, extB t = B t := fun t ht ↦ by simp [extB, B, hext_eq t ht]
  obtain ⟨hlast_zero, hne_init⟩ := simple_zero_eigenvalue_of_det_asymp hle hab hext_cd hext_eq
    ha_zero hh_a ha_asymp
  have hextBa_eq : extB a = B a := hextB_eq a (Set.left_mem_Icc.mpr hab.le)
  have hBa_ext : (extB a).IsHermitian := hextBa_eq ▸ hBa
  obtain ⟨U, lam, q, hU_open, haU, hlam_cd, hq_cd, hlam_a, hq_a_ext, hpair⟩ :=
    exists_implicit_eigenpair_of_simple_zero hextB_cd hBa_ext
      (by simpa [hextBa_eq] using hlast_zero) (by simpa [hextBa_eq] using hne_init)
  let hl_last : l - 1 < Fintype.card (Fin l) :=
    (Nat.sub_lt (NeZero.pos l) one_pos).trans_eq (Fintype.card_fin l).symm
  let e : Fin (Fintype.card (Fin l)) ≃ Fin l :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin l)))
  let v₀ : EuclideanSpace ℝ (Fin l) := hBa.eigenvectorBasis (e ⟨l - 1, hl_last⟩)
  have hq_a : q a = v₀ := by simpa [v₀, hextBa_eq] using hq_a_ext
  have hv₀_ker : (B a).toEuclideanLin v₀ = 0 := by
    have hi_eig : hBa.eigenvalues (e ⟨l - 1, hl_last⟩) = 0 := by simpa [e] using hlast_zero
    rw [toEuclideanLin_eigenvectorBasis hBa (e ⟨l - 1, hl_last⟩), hi_eig, zero_smul]
  have hBt : ∀ t, (extB t).IsHermitian :=
    fun t ↦ (posSemidef_transpose_mul_self_rect (extA t)).isHermitian
  have heig_congr : ∀ i, (hBt a).eigenvalues₀ i = hBa.eigenvalues₀ i := fun i ↦ by
    have h0 := (hBt a).abs_eigenvalues₀_sub_le_of_entry_le hBa
      (fun r s ↦ by rw [hextBa_eq, sub_self, norm_zero]) i
    rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at h0
  let c : ℝ := if hl2 : 2 ≤ l then
    hBa.eigenvalues₀ ⟨l - 2, (by omega : l - 2 < l).trans_eq (Fintype.card_fin l).symm⟩ else 1
  have hc_pos : 0 < c := by
    by_cases hl2 : 2 ≤ l
    · simp only [c, hl2, ↓reduceDIte]
      exact lt_of_le_of_ne (hpsd_a.eigenvalues₀_nonneg _) (hne_init _ (by dsimp; omega)).symm
    · simp [c, hl2]
  let Λ_fn : ℝ → ℝ := fun t ↦ ∏ i : Fin (l - 1), (hBt t).eigenvalues₀
    ⟨i.val, (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le l 1)).trans_eq (Fintype.card_fin l).symm⟩
  have hΛ_a : Λ_fn a = nonzeroEigenvalueProd (B a) hBa := by
    simp only [Λ_fn, heig_congr]
    exact (nonzeroEigenvalueProd_eq_prod_of_simple_zero hpsd_a hlast_zero hne_init).symm
  have hΛ_pos : 0 < Λ_fn a := hΛ_a ▸ nonzeroEigenvalueProd_pos hpsd_a
  have hΛ_cont : ContinuousAt Λ_fn a := by
    change Tendsto (fun t ↦ ∏ i ∈ Finset.univ, (hBt t).eigenvalues₀ _) (𝓝 a)
      (𝓝 (∏ i ∈ Finset.univ, (hBt a).eigenvalues₀ _))
    induction (Finset.univ : Finset (Fin (l - 1))) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (tendsto_eigenvalues₀_at hextB_cd hBt _).mul ih
  have hlam_cont : ContinuousAt lam a := hlam_cd.continuousOn.continuousAt (hU_open.mem_nhds haU)
  have h_all_ev : ∀ᶠ t in 𝓝 a, t ∈ U ∧ lam t < c / 2 ∧
      (∀ j : Fin (Fintype.card (Fin l)), j.val < l - 1 → c / 2 < (hBt t).eigenvalues₀ j) ∧
      0 < Λ_fn t := by
    have hU_ev : ∀ᶠ t in 𝓝 a, t ∈ U := hU_open.mem_nhds haU
    have h3 : ∀ᶠ t in 𝓝 a, ∀ j : Fin (Fintype.card (Fin l)),
        j.val < l - 1 → c / 2 < (hBt t).eigenvalues₀ j := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj : j.val < l - 1
      · have hc_le : c ≤ (hBt a).eigenvalues₀ j := by
          have hl2 : 2 ≤ l := by omega
          rw [heig_congr]; simp only [c, hl2, ↓reduceDIte]
          exact hBa.eigenvalues₀_antitone (by change j.val ≤ l - 2; omega)
        exact ((tendsto_eigenvalues₀_at hextB_cd hBt j).eventually (Ioi_mem_nhds
          ((half_lt_self hc_pos).trans_le hc_le))).mono fun _ ht _ ↦ ht
      · exact Filter.Eventually.of_forall fun _ hcontra ↦ False.elim (hj hcontra)
    exact hU_ev.and
      ((hlam_cont.eventually_lt continuousAt_const (by rw [hlam_a]; exact half_pos hc_pos)).and
        (h3.and (hΛ_cont.eventually (Ioi_mem_nhds hΛ_pos))))
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.mem_nhds_iff.mp h_all_ev
  have hball_eq : Metric.ball a ρ = Set.Ioo (a - ρ) (a + ρ) := by
    ext t; simp only [Metric.mem_ball, Real.dist_eq, abs_lt, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hIoo_sub_U : Set.Ioo (a - ρ) (a + ρ) ⊆ U := fun t ht ↦ (hρ (hball_eq ▸ ht)).1
  have hlam_eq_minEig : ∀ t ∈ Set.Ioo (a - ρ) (a + ρ), lam t = Matrix.minEigenvalue (extB t) :=
    fun t ht ↦ let hspec := hρ (hball_eq ▸ ht); let hp := hpair t (hIoo_sub_U ht)
      eigenvalue_eq_minEigenvalue_of_gap (hBt t) hp.2 hp.1 hspec.2.1 hspec.2.2.1
  have hdet_eq : ∀ t ∈ Set.Ioo (a - ρ) (a + ρ), (extB t).det = Λ_fn t * lam t := fun t ht ↦ by
    rw [det_eq_prod_eigenvalues₀_split (hBt t), hlam_eq_minEig t ht,
      Matrix.minEigenvalue_eq_isHermitian_minEigenvalue (hBt t),
      (hBt t).minEigenvalue_eq_eigenvalues₀_last]
  let w : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ (LinearMap.toContinuousLinearMap (extA t).toEuclideanLin) (q t)
  have hw_cd : ContDiffOn ℝ 1 w (Set.Ioo (a - ρ) (a + ρ)) :=
    ((contDiff_toEuclideanCLM_rect hext_cd).contDiffOn.mono (Set.subset_univ _)).clm_apply
      (hq_cd.mono hIoo_sub_U)
  have hwa : w a = 0 := by
    have hnorm_sq : ‖w a‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪(extA a).toEuclideanLin (q a), (extA a).toEuclideanLin (q a)⟫_ℝ = 0
      rw [hext_eq a (Set.left_mem_Icc.mpr hab.le), hq_a,
        inner_toEuclideanLin_transpose_mul_self (A a) v₀ v₀, hv₀_ker, inner_zero_right]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  have hw_norm_eq : ∀ t ∈ Set.Icc a b ∩ Set.Ioo (a - ρ) (a + ρ),
      ‖w t‖ = mininorm (A t) := fun t ⟨ht_Icc, ht_Ioo⟩ ↦ by
    have hsq : ‖w t‖ ^ 2 = mininorm (A t) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪(extA t).toEuclideanLin (q t), (extA t).toEuclideanLin (q t)⟫_ℝ = mininorm (A t) ^ 2
      have hpair_t := hpair t (hIoo_sub_U ht_Ioo)
      rw [hext_eq t ht_Icc, inner_toEuclideanLin_transpose_mul_self (A t) (q t) (q t),
        show (A t)ᵀ * A t = extB t from (hextB_eq t ht_Icc).symm, hpair_t.1,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hpair_t.2, one_pow, mul_one,
        hlam_eq_minEig t ht_Ioo, hextB_eq t ht_Icc, ← mininorm_sq_eq_minEigenvalue (A t)]
    exact (sq_eq_sq₀ (norm_nonneg _) (mininorm_nonneg _)).mp hsq
  have hrel : ∀ t ∈ Set.Ioo a (min b (a + ρ)),
      Λ_fn t ≠ 0 ∧ (B t).det = Λ_fn t * ‖w t‖ ^ 2 := fun t ht ↦ by
    have ht_Icc : t ∈ Set.Icc a b := ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩
    have ht_Ioo : t ∈ Set.Ioo (a - ρ) (a + ρ) :=
      ⟨by linarith [ht.1], ht.2.trans_le (min_le_right _ _)⟩
    refine ⟨(hρ (hball_eq ▸ ht_Ioo)).2.2.2.ne', ?_⟩
    rw [← hextB_eq t ht_Icc, hdet_eq t ht_Ioo, hw_norm_eq t ⟨ht_Icc, ht_Ioo⟩,
      mininorm_sq_eq_minEigenvalue (A t),
      show (A t)ᵀ * A t = extB t from (hextB_eq t ht_Icc).symm, ← hlam_eq_minEig t ht_Ioo]
  obtain ⟨hw_deriv_norm, hw_deriv_ne⟩ := deriv_norm_eigenbranch_at hab hρ_pos hh_a hw_cd hwa
    (tendsto_det_div_sq_of_hasZeroAsymp (B := B) hab ha_asymp) hΛ_cont hΛ_pos hrel
  exact ⟨ρ, w, hρ_pos, hw_cd, hwa, hw_norm_eq, hΛ_a ▸ hw_deriv_norm, hw_deriv_ne⟩

/-- Left-endpoint differentiability and quantitative one-sided derivative of `mininorm`:
when `A` is `C¹` on `[a, b]`, `(A t)ᵀ * A t` is nonsingular on `(a, b)`, and
`det ((A t)ᵀ * A t) = h_a ^ 2 * (t - a) ^ 2 + o((t - a) ^ 2)` at `a` with `h_a > 0`,
`t ↦ mininorm (A t)` is `C¹` on `[a, a + δ]` for some `δ > 0` with right derivative
`h_a / Real.sqrt (nonzeroEigenvalueProd ((A a)ᵀ * A a) _)` at `a`. -/
theorem contDiffOn_mininorm_of_det_asymp_left
    {n l : ℕ} [NeZero l] (hle : l ≤ n) {a b : ℝ} (hab : a < b)
    {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun t ↦ A t i j) (Set.Icc a b))
    (hB_nz : ∀ t ∈ Set.Ioo a b, ((A t)ᵀ * A t).det ≠ 0)
    (ha_zero : ((A a)ᵀ * A a).det = 0)
    {h_a : ℝ} (hh_a : 0 < h_a)
    (ha_asymp : HasZeroAsympOrder (fun t ↦ ((A t)ᵀ * A t).det) a 2 (h_a ^ 2)
      (Set.Icc a b)) :
    ∃ δ > 0, a + δ ≤ b ∧
      ContDiffOn ℝ 1 (fun t ↦ mininorm (A t)) (Set.Icc a (a + δ)) ∧
      HasDerivWithinAt (fun t ↦ mininorm (A t))
        (h_a / Real.sqrt (nonzeroEigenvalueProd ((A a)ᵀ * A a)
          (posSemidef_transpose_mul_self_rect (A a)).isHermitian))
        (Set.Icc a b) a := by
  classical
  choose extA_entry hextA_cd hextA_eq using
    fun i j ↦ exists_contDiff_extension_Icc hab (hA i j)
  let extA : ℝ → Matrix (Fin n) (Fin l) ℝ := fun t ↦ Matrix.of fun i j ↦ extA_entry i j t
  have hextA_eq' : ∀ t ∈ Set.Icc a b, extA t = A t := fun t ht ↦ by
    ext i j; exact hextA_eq i j ht
  obtain ⟨ρ, w, hρ_pos, hw_cd, hwa, hw_norm_eq, hw_deriv_norm, hw_deriv_ne⟩ :=
    mininorm_eigenbranch_near_left hle hab hextA_cd hextA_eq' ha_zero hh_a ha_asymp
  let w₀ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    ∫ u in (0 : ℝ)..1, deriv w (a + u * (t - a))
  have hw_deriv_cont : ContinuousOn (deriv w) (Set.Ioo (a - ρ) (a + ρ)) :=
    hw_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hw₀_cont : ContinuousOn w₀ (Set.Ioo (a - ρ) (a + ρ)) :=
    continuousOn_intervalIntegral_shift hρ_pos hw_deriv_cont
  have hw₀_a : w₀ a = deriv w a := by simp [w₀]
  have hw₀_ne_ev : ∀ᶠ t in 𝓝 a, w₀ t ≠ 0 := by
    have ha_Ioo : a ∈ Set.Ioo (a - ρ) (a + ρ) := ⟨by linarith, by linarith⟩
    exact (hw₀_cont.continuousAt (isOpen_Ioo.mem_nhds ha_Ioo)).eventually_ne
      (by simpa [hw₀_a] using hw_deriv_ne)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.mem_nhds_iff.mp hw₀_ne_ev
  let δ : ℝ := (1 / 2 : ℝ) * min (b - a) (min ρ ρ₁)
  have hδ_pos : 0 < δ := by have : 0 < b - a := sub_pos.mpr hab; positivity
  have hδ_le_ba : a + δ ≤ b := by
    have h1 : δ ≤ (1 / 2 : ℝ) * (b - a) :=
      mul_le_mul_of_nonneg_left (min_le_left (b - a) (min ρ ρ₁)) (by norm_num)
    linarith [sub_pos.mpr hab]
  have hδ_lt_ρ : δ < ρ := by
    have h1 : δ ≤ (1 / 2 : ℝ) * ρ :=
      mul_le_mul_of_nonneg_left ((min_le_right (b - a) (min ρ ρ₁)).trans (min_le_left ρ ρ₁))
        (by norm_num)
    linarith
  have hδ_lt_ρ₁ : δ < ρ₁ := by
    have h1 : δ ≤ (1 / 2 : ℝ) * ρ₁ :=
      mul_le_mul_of_nonneg_left ((min_le_right (b - a) (min ρ ρ₁)).trans (min_le_right ρ ρ₁))
        (by norm_num)
    linarith
  have hIcc_sub_Ioo : Set.Icc a (a + δ) ⊆ Set.Ioo (a - ρ) (a + ρ) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_sub_Icc : Set.Icc a (a + δ) ⊆ Set.Icc a b := fun t ht ↦ ⟨ht.1, ht.2.trans hδ_le_ba⟩
  have hw₀_ne : ∀ t ∈ Set.Icc a (a + δ), w₀ t ≠ 0 := fun t ht ↦ by
    refine hρ₁ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have hw_factor : ∀ t ∈ Set.Icc a (a + δ), w t = (t - a) • w₀ t := fun t ht ↦ by
    have ha_Ioo : a ∈ Set.Ioo (a - ρ) (a + ρ) := ⟨by linarith, by linarith⟩
    have hpt_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, a + u * (t - a) ∈ Set.Ioo (a - ρ) (a + ρ) :=
      fun u hu ↦ by simpa [smul_eq_mul] using
        (convex_Ioo (a - ρ) (a + ρ)).add_smul_sub_mem ha_Ioo (hIcc_sub_Ioo ht) hu
    have hγ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ w (a + s * (t - a))) ((t - a) • deriv w (a + u * (t - a))) u :=
      fun u hu ↦ by
        have hw_at := ((hw_cd.differentiableOn one_ne_zero _ (hpt_mem u hu)).differentiableAt
          (isOpen_Ioo.mem_nhds (hpt_mem u hu))).hasDerivAt
        have hlin : HasDerivAt (fun s : ℝ ↦ a + s * (t - a)) (t - a) u := by
          simpa using ((hasDerivAt_id u).mul_const (t - a)).const_add a
        exact hw_at.scomp u hlin
    have hγ_cont : ContinuousOn (fun u ↦ (t - a) • deriv w (a + u * (t - a))) (Set.Icc 0 1) :=
      (continuousOn_const (c := t - a)).smul (hw_deriv_cont.comp
        (by fun_prop : Continuous fun u : ℝ ↦ a + u * (t - a)).continuousOn hpt_mem)
    rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hγ_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hγ_deriv u (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hu))
      hγ_cont.intervalIntegrable
    simp only [one_mul, add_sub_cancel, zero_mul, add_zero, hwa, sub_zero] at hftc
    rw [← hftc]; dsimp only [w₀]; rw [← intervalIntegral.integral_smul]
  have hwt_ne : ∀ t ∈ Set.Ioo a (a + δ), w t ≠ 0 := fun t ht h0 ↦ by
    have hIcc_t : t ∈ Set.Icc a (a + δ) := Set.Ioo_subset_Icc_self ht
    have hpos_μ : 0 < mininorm (A t) :=
      (mininorm_pos_iff_det_transpose_mul_self_ne_zero (A t)).mpr
        (hB_nz t ⟨ht.1, ht.2.trans_le hδ_le_ba⟩)
    rw [← hw_norm_eq t ⟨hIcc_sub_Icc hIcc_t, hIcc_sub_Ioo hIcc_t⟩, h0, norm_zero] at hpos_μ
    exact hpos_μ.false
  obtain ⟨hcd_norm, hderiv_norm⟩ := contDiffOn_norm_of_factor_Icc hδ_pos hδ_lt_ρ hw_cd
    (hw₀_cont.mono hIcc_sub_Ioo) hw_factor hw₀_ne hw₀_a hwt_ne
  have heq_on_δ : Set.EqOn (fun t ↦ mininorm (A t)) (fun t ↦ ‖w t‖) (Set.Icc a (a + δ)) :=
    fun t ht ↦ (hw_norm_eq t ⟨hIcc_sub_Icc ht, hIcc_sub_Ioo ht⟩).symm
  refine ⟨δ, hδ_pos, hδ_le_ba, hcd_norm.congr heq_on_δ, ?_⟩
  have hwithin_δ : HasDerivWithinAt (fun t ↦ mininorm (A t)) ‖deriv w a‖
      (Set.Icc a (a + δ)) a :=
    hderiv_norm.congr heq_on_δ (heq_on_δ (Set.left_mem_Icc.mpr (by linarith)))
  have hnhds : Set.Icc a (a + δ) ∈ 𝓝[Set.Icc a b] a := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio (a + δ), isOpen_Iio, Set.mem_Iio.mpr (by linarith),
      fun t ht ↦ ⟨ht.2.1, (Set.mem_Iio.mp ht.1).le⟩⟩
  rw [hw_deriv_norm] at hwithin_δ
  exact hwithin_δ.mono_of_mem_nhdsWithin hnhds

private lemma hasZeroAsympOrder_time_rev {g : ℝ → ℝ} {a b : ℝ} {ν : ℕ} {h : ℝ}
    (hasymp : HasZeroAsympOrder g b ν h (Set.Icc a b)) :
    HasZeroAsympOrder (fun t ↦ g (a + b - t)) a ν ((-1 : ℝ) ^ ν * h) (Set.Icc a b) := by
  rw [hasZeroAsympOrder_iff] at hasymp ⊢
  have hneg : Continuous (fun u : ℝ ↦ -u) := continuous_neg
  have htend : Tendsto (fun u : ℝ ↦ -u) (𝓝[{u : ℝ | a + u ∈ Set.Icc a b}] 0)
      (𝓝[{s : ℝ | b + s ∈ Set.Icc a b}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [neg_zero] using (hneg.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hcomp := hasymp.comp_tendsto htend
  have hpow : (fun u : ℝ ↦ (-u) ^ ν) =O[𝓝[{u : ℝ | a + u ∈ Set.Icc a b}] 0] (fun u ↦ u ^ ν) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun u ↦ ?_)
    simp [Real.norm_eq_abs]
  refine (hcomp.trans_isBigO hpow).congr (fun u ↦ ?_) (fun _ ↦ rfl)
  dsimp only [Function.comp_def]
  have h1 : a + b - (a + u) = b + (-u) := by ring
  have h2 : (-u) ^ ν = (-1 : ℝ) ^ ν * u ^ ν := by rw [← mul_pow]; ring
  rw [h1, h2]
  ring

/-- Right-endpoint differentiability and quantitative one-sided derivative of `mininorm`:
when `A` is `C¹` on `[a, b]`, `(A t)ᵀ * A t` is nonsingular on `(a, b)`, and
`det ((A t)ᵀ * A t) = h_b ^ 2 * (b - t) ^ 2 + o((b - t) ^ 2)` at `b` with `h_b > 0`,
`t ↦ mininorm (A t)` is `C¹` on `[b - δ, b]` for some `δ > 0` with left derivative
`-(h_b / Real.sqrt (nonzeroEigenvalueProd ((A b)ᵀ * A b) _))` at `b`. -/
theorem contDiffOn_mininorm_of_det_asymp_right
    {n l : ℕ} [NeZero l] (hle : l ≤ n) {a b : ℝ} (hab : a < b)
    {A : ℝ → Matrix (Fin n) (Fin l) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun t ↦ A t i j) (Set.Icc a b))
    (hB_nz : ∀ t ∈ Set.Ioo a b, ((A t)ᵀ * A t).det ≠ 0)
    (hb_zero : ((A b)ᵀ * A b).det = 0)
    {h_b : ℝ} (hh_b : 0 < h_b)
    (hb_asymp : HasZeroAsympOrder (fun t ↦ ((A t)ᵀ * A t).det) b 2 (h_b ^ 2)
      (Set.Icc a b)) :
    ∃ δ > 0, a ≤ b - δ ∧
      ContDiffOn ℝ 1 (fun t ↦ mininorm (A t)) (Set.Icc (b - δ) b) ∧
      HasDerivWithinAt (fun t ↦ mininorm (A t))
        (-(h_b / Real.sqrt (nonzeroEigenvalueProd ((A b)ᵀ * A b)
          (posSemidef_transpose_mul_self_rect (A b)).isHermitian)))
        (Set.Icc a b) b := by
  let φ : ℝ → ℝ := fun t ↦ a + b - t
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_const.sub contDiff_id
  have hφ_maps_Icc : Set.MapsTo φ (Set.Icc a b) (Set.Icc a b) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let Arev : ℝ → Matrix (Fin n) (Fin l) ℝ := fun t ↦ A (φ t)
  have hArev_cd : ∀ i j, ContDiffOn ℝ 1 (fun t ↦ Arev t i j) (Set.Icc a b) := fun i j ↦
    (hA i j).comp hφ_cd.contDiffOn hφ_maps_Icc
  have hBrev_nz : ∀ t ∈ Set.Ioo a b, ((Arev t)ᵀ * Arev t).det ≠ 0 := fun t ht ↦
    hB_nz (φ t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have ha_rev_zero : ((Arev a)ᵀ * Arev a).det = 0 := by
    simpa [Arev, φ] using hb_zero
  have ha_rev_asymp : HasZeroAsympOrder (fun t ↦ ((Arev t)ᵀ * Arev t).det) a 2 (h_b ^ 2)
      (Set.Icc a b) := by
    have h := hasZeroAsympOrder_time_rev hb_asymp
    simpa [Arev, φ] using h
  obtain ⟨δ, hδ_pos, hδ_le, hcd_rev, hderiv_rev⟩ :=
    contDiffOn_mininorm_of_det_asymp_left hle hab hArev_cd hBrev_nz ha_rev_zero hh_b ha_rev_asymp
  have hφ_maps_δ : Set.MapsTo φ (Set.Icc (b - δ) b) (Set.Icc a (a + δ)) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcomp_eq : (fun t ↦ mininorm (Arev (φ t))) = fun t ↦ mininorm (A t) := by
    ext t
    simp [Arev, φ]
  refine ⟨δ, hδ_pos, by linarith, ?_, ?_⟩
  · have hcd := hcd_rev.comp hφ_cd.contDiffOn hφ_maps_δ
    simpa only [Function.comp_def, hcomp_eq] using hcd
  · have hφ_deriv : HasDerivWithinAt φ (-1) (Set.Icc a b) b := by
      simpa using ((hasDerivAt_id b).const_sub (a + b)).hasDerivWithinAt
    have hφ_a : φ a = b := by simp [φ]
    have hφ_b : φ b = a := by simp [φ]
    have hderiv_rev' : HasDerivWithinAt (fun t ↦ mininorm (Arev t))
        (h_b / Real.sqrt (nonzeroEigenvalueProd ((A b)ᵀ * A b)
          (posSemidef_transpose_mul_self_rect (A b)).isHermitian))
        (Set.Icc a b) (φ b) := by
      rw [hφ_b]; convert hderiv_rev using 2; simp [Arev, hφ_a]
    simpa [Function.comp_def, hcomp_eq, mul_neg_one] using
      hderiv_rev'.comp b hφ_deriv hφ_maps_Icc

end EndpointDeriv

end Papers.arxiv_2512_22053
