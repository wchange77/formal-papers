module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_19992.ClosedLoop

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.ExtrClosure

/-!
# Parabolic Comparison Principles and Stampacchia Generalized Lyapunov Functions

This module formalizes the parabolic comparison bounds and the Stampacchia truncation functions
underlying the Generalized Lyapunov Method (GLM) in Section 5 of Yongchun Bi, Jun Zheng, Guchuan
Zhu, and Jiye Zhang, *Robust synchronization for multi-agent systems governed by PDEs with
observable and unobservable disturbances* (`arXiv:2605.19992v1`):

1. **Neumann–Robin comparison bound**: weighted $C([0,1])$ comparison estimate
   `observer_error_weighted_max_bound` on $\overline{Q}_T$ for the observer estimation error
   equation (Equation (34)).
2. **Stampacchia truncation functions**: `stampacchiaG` ($g(\theta) = \max(\theta, 0)^s$) and
   `stampacchiaCapG` ($G(\theta) = \int_0^\theta g(\tau)\,\mathrm{d}\tau$), with sign/zero
   properties, $C^1$ regularity (`hasDerivAt_stampacchiaCapG`), and GLM boundary/in-domain
   dissipative pointwise bounds.
3. **Mixed Dirichlet–Robin comparison bound**: weighted $C([0,1])$ estimate
   `mixed_dirichlet_robin_weighted_bound` for nonhomogeneous parabolic PDEs with Dirichlet control
   at $x = 0$ and Robin coupling at $x = 1$ (Equations (44)–(45)).

## Main declarations

* `Papers.arxiv_2605_19992.observer_error_weighted_max_bound`
* `Papers.arxiv_2605_19992.stampacchiaG`, `Papers.arxiv_2605_19992.stampacchiaCapG`
* `Papers.arxiv_2605_19992.hasDerivAt_stampacchiaCapG`
* `Papers.arxiv_2605_19992.mixed_dirichlet_robin_weighted_bound`

## Source correspondence

* `MAS_arxive_0515.tex`, Section 5.1
  and Section 5.2 (Generalized Lyapunov Method, Equations (41)–(45)).

## Formalization Notes

None in this module (see `Papers.arxiv_2605_19992.ExamplesAndErrata` and
`README.md#formalization-notes`).
-/

public section

noncomputable section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2605_19992

/-! ### Section 1: One-dimensional extremum derivative lemmas and Neumann–Robin barrier -/

private lemma abs_exp_mul_le_normC0T (T σ : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    |Real.exp (σ * s) * g s| ≤ normC0T T (fun t ↦ Real.exp (σ * t) * g t) :=
  abs_le_normC0T
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hg.mono fun _ ht ↦ ht.1)) hs

private lemma continuousOn_exp_mul_qBarTau (T σ : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) qBarInfty) :
    ContinuousOn (Function.uncurry (fun x s ↦ Real.exp (σ * s) * f x s)) (qBarTau T) :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul
    (hf.mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩)

private lemma deriv_nonpos_of_max_left {a b d : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hd : HasDerivWithinAt g d (Icc a b) a) (hmax : ∀ x ∈ Icc a b, g x ≤ g a) :
    d ≤ 0 := by
  have hmem : Ioo a b ∈ 𝓝[>] a :=
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hab, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hmem_diff : Icc a b \ {a} ∈ 𝓝[>] a :=
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hab, fun _ hx ↦ ⟨⟨hx.2.le, hx.1.le⟩, hx.2.ne'⟩⟩
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem_diff))
  refine le_of_tendsto hslope ?_
  filter_upwards [hmem] with x hx; rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax x ⟨hx.1.le, hx.2.le⟩))
    (sub_pos.mpr hx.1).le

private lemma deriv_nonneg_of_max_right {a b d : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hd : HasDerivWithinAt g d (Icc a b) b) (hmax : ∀ x ∈ Icc a b, g x ≤ g b) :
    0 ≤ d := by
  have hmem : Ioo a b ∈ 𝓝[<] b :=
    mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hab, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
  have hmem_diff : Icc a b \ {b} ∈ 𝓝[<] b :=
    mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hab, fun _ hx ↦ ⟨⟨hx.1.le, hx.2.le⟩, hx.2.ne⟩⟩
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem_diff))
  refine ge_of_tendsto hslope ?_
  filter_upwards [hmem] with x hx; rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax x ⟨hx.1.le, hx.2.le⟩))
    (sub_neg.mpr hx.2).le

private lemma deriv_eq_zero_and_deriv2_nonpos_of_max_interior {a b x₀ d2 : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) {g : ℝ → ℝ} (hd1 : DifferentiableOn ℝ g (Icc a b))
    (hd2 : HasDerivWithinAt (derivWithin g (Icc a b)) d2 (Icc a b) x₀)
    (hmax : ∀ x ∈ Icc a b, g x ≤ g x₀) :
    derivWithin g (Icc a b) x₀ = 0 ∧ d2 ≤ 0 := by
  have hloc : IsLocalMax g x₀ := by
    filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with x hx
    exact hmax x ⟨hx.1.le, hx.2.le⟩
  have hd0 : derivWithin g (Icc a b) x₀ = 0 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx₀.1 hx₀.2)]
    exact hloc.deriv_eq_zero
  refine ⟨hd0, ?_⟩
  by_contra hpos; push Not at hpos
  have hd2_at : HasDerivAt (derivWithin g (Icc a b)) d2 x₀ :=
    hd2.hasDerivAt (Icc_mem_nhds hx₀.1 hx₀.2)
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp hd2_at).2
  have hEv1 : ∀ᶠ x in 𝓝[>] x₀, 0 < slope (derivWithin g (Icc a b)) x₀ x :=
    hslope.eventually (lt_mem_nhds hpos)
  have hEv2 : Ioo a b ∈ 𝓝[>] x₀ := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx₀.1 hx₀.2)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hEv1.and hEv2)
  let x₁ := x₀ + ε / 2
  have hx₀x₁ : x₀ < x₁ := by dsimp [x₁]; linarith
  have hx₁_mem : x₁ ∈ Metric.ball x₀ ε ∩ Ioi x₀ := by
    refine ⟨Metric.mem_ball.mpr ?_, hx₀x₁⟩
    rw [Real.dist_eq, show x₁ - x₀ = ε / 2 by dsimp [x₁]; ring, abs_of_pos (half_pos hε)]; linarith
  have hx₁_Ioo : x₁ ∈ Ioo a b := (hball hx₁_mem).2
  have hsub : Icc x₀ x₁ ⊆ Icc a b := fun y hy ↦
    ⟨hx₀.1.le.trans hy.1, hy.2.trans hx₁_Ioo.2.le⟩
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hx₀x₁ (hd1.continuousOn.mono hsub)
    (hd1.mono (Ioo_subset_Icc_self.trans hsub))
  have hc_mem : c ∈ Metric.ball x₀ ε ∩ Ioi x₀ := by
    refine ⟨Metric.mem_ball.mpr ?_, hc.1⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    have : c < x₀ + ε / 2 := hc.2
    linarith
  have hc_pos : 0 < slope (derivWithin g (Icc a b)) x₀ c := (hball hc_mem).1
  rw [slope_def_field, hd0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hc.1)] at hc_pos
  have hc_Ioo : c ∈ Ioo a b := ⟨hx₀.1.trans hc.1, hc.2.trans hx₁_Ioo.2⟩
  have hderiv_nonpos : derivWithin g (Icc a b) c ≤ 0 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2), hmv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax x₁ ⟨hx₁_Ioo.1.le, hx₁_Ioo.2.le⟩))
      (sub_pos.mpr hx₀x₁).le
  linarith

private lemma observer_error_upper_barrier {N : ℕ} (P : MASParams N)
    {qTilde f : ℝ → ℝ → ℝ} {qTilde₀ : ℝ → ℝ}
    (hsol : IsObserverErrorSolution P qTilde f qTilde₀)
    (hf : ContinuousOn (Function.uncurry f) qBarInfty)
    {σ T : ℝ} (hσ : σ < P.lam) (hT : 0 ≤ T)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) T) :
    Real.exp (σ * t) * qTilde x t ≤
      normC01 qTilde₀ +
        (1 / (P.lam - σ)) * normCQt T (fun y s ↦ Real.exp (σ * s) * f y s) := by
  let M : ℝ := normC01 qTilde₀ +
    (1 / (P.lam - σ)) * normCQt T (fun y s ↦ Real.exp (σ * s) * f y s)
  have hlamσ : 0 < P.lam - σ := sub_pos.mpr hσ
  have hq0_cont : ContinuousOn qTilde₀ (Icc 0 1) :=
    (hsol.regularity.continuousOn_slice le_rfl).congr fun y hy ↦ (hsol.ic y hy).symm
  have hwf_cont := continuousOn_exp_mul_qBarTau T σ hf
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let C : ℝ := 2 * P.α / (P.lam - σ) + 1
  have hC_pos : 0 < C := add_pos (div_pos (mul_pos zero_lt_two P.α_pos) hlamσ) zero_lt_one
  let δ : ℝ := ε / C
  have hδ_pos : 0 < δ := div_pos hε hC_pos
  let w : ℝ → ℝ → ℝ := fun y s ↦ Real.exp (σ * s) * qTilde y s + δ * (y - y ^ 2)
  have hw_cont : ContinuousOn (Function.uncurry w) (qBarTau T) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul
      (hsol.regularity.continuousOn_qBarTau T)).add
      (continuous_const.mul (continuous_fst.sub (continuous_fst.pow 2))).continuousOn
  obtain ⟨⟨x₀, t₀⟩, ⟨hx₀, ht₀⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((Set.nonempty_Icc.mpr zero_le_one).prod (Set.nonempty_Icc.mpr hT)) hw_cont
  have hmax_pt : ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T, w y s ≤ w x₀ t₀ :=
    fun y hy s hs ↦ isMaxOn_iff.mp hmax (y, s) ⟨hy, hs⟩
  have hw_le_w0 : Real.exp (σ * t) * qTilde x t ≤ w x₀ t₀ := by
    have hq_nn : 0 ≤ x - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact (by dsimp [w]; linarith [mul_nonneg hδ_pos.le hq_nn] :
      Real.exp (σ * t) * qTilde x t ≤ w x t).trans (hmax_pt x hx t ht)
  have hpoly_d1 : ∀ y : ℝ, HasDerivAt (fun z ↦ δ * (z - z ^ 2)) (δ * (1 - 2 * y)) y := fun y ↦ by
    simpa [pow_one] using ((hasDerivAt_id y).sub (hasDerivAt_pow 2 y)).const_mul δ
  have hw_deriv_x : ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 → ∀ {s : ℝ}, 0 ≤ s →
      HasDerivWithinAt (fun z ↦ w z s)
        (Real.exp (σ * s) * partialX qTilde y s + δ * (1 - 2 * y)) (Icc 0 1) y :=
    fun {y} hy {s} hs ↦
      (((hsol.regularity.hasDerivWithinAt_x hy hs).const_mul (Real.exp (σ * s))).add
        (hpoly_d1 y).hasDerivWithinAt)
  have hw_bound : w x₀ t₀ ≤ M + C * δ := by
    have hq_le1 : x₀ - x₀ ^ 2 ≤ 1 := by nlinarith [hx₀.1, hx₀.2]
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
    · have h1 := (le_abs_self _).trans (abs_le_normC01 hq0_cont hx₀)
      have h2 : normC01 qTilde₀ ≤ M := by
        dsimp [M]; linarith [mul_nonneg (div_nonneg zero_le_one hlamσ.le)
          (normCQt_nonneg T (fun y s ↦ Real.exp (σ * s) * f y s))]
      have h3 : w x₀ 0 = qTilde₀ x₀ + δ * (x₀ - x₀ ^ 2) := by
        dsimp [w]; rw [mul_zero, Real.exp_zero, one_mul, hsol.ic x₀ hx₀]
      have hC1 : 1 ≤ C := by dsimp [C]; linarith [div_pos (mul_pos zero_lt_two P.α_pos) hlamσ]
      nlinarith
    · rcases eq_or_lt_of_le hx₀.1 with rfl | hx₀_pos
      · have hd_le := deriv_nonpos_of_max_left zero_lt_one
          (hw_deriv_x ⟨le_rfl, zero_le_one⟩ ht₀.1) (fun y hy ↦ hmax_pt y hy t₀ ht₀)
        rw [hsol.bc_left t₀ ht₀_pos] at hd_le; linarith
      · rcases eq_or_lt_of_le hx₀.2 with rfl | hx₀_lt1
        · have hd_ge := deriv_nonneg_of_max_right zero_lt_one
            (hw_deriv_x ⟨zero_le_one, le_rfl⟩ ht₀.1) (fun y hy ↦ hmax_pt y hy t₀ ht₀)
          rw [hsol.bc_right t₀ ht₀_pos] at hd_ge
          have hw1 : w 1 t₀ = Real.exp (σ * t₀) * qTilde 1 t₀ := by dsimp [w]; ring
          have hq1_neg : Real.exp (σ * t₀) * qTilde 1 t₀ < 0 :=
            neg_pos.mp (pos_of_mul_pos_right (by linarith) P.l_pos.le)
          have hM_nn : 0 ≤ M := add_nonneg (normC01_nonneg _)
            (mul_nonneg (div_nonneg zero_le_one hlamσ.le) (normCQt_nonneg _ _))
          linarith [mul_nonneg hC_pos.le hδ_pos.le]
        · have h1 : HasDerivAt (fun s ↦ Real.exp (σ * s)) (Real.exp (σ * t₀) * σ) t₀ :=
            ((hasDerivAt_id t₀).const_mul σ).exp.congr_deriv (by simp [id])
          have h2 : HasDerivWithinAt (fun s ↦ qTilde x₀ s) (partialT qTilde x₀ t₀) (Ici 0) t₀ :=
            hsol.regularity.hasDerivWithinAt_t hx₀ ht₀.1
          have hw_t : HasDerivWithinAt (fun s ↦ w x₀ s)
              (Real.exp (σ * t₀) * (σ * qTilde x₀ t₀ + partialT qTilde x₀ t₀)) (Icc 0 t₀) t₀ :=
            (((h1.hasDerivWithinAt.mul h2).mono Icc_subset_Ici_self).add
              (hasDerivAt_const t₀ (δ * (x₀ - x₀ ^ 2))).hasDerivWithinAt).congr_deriv (by ring)
          have hdt_ge := deriv_nonneg_of_max_right ht₀_pos hw_t
            (fun s hs ↦ hmax_pt x₀ hx₀ s ⟨hs.1, hs.2.trans ht₀.2⟩)
          have hw_d1_eq : Set.EqOn (derivWithin (fun z ↦ w z t₀) (Icc 0 1))
              (fun y ↦ Real.exp (σ * t₀) * partialX qTilde y t₀ + δ * (1 - 2 * y))
              (Icc 0 1) := fun y hy ↦
            (hw_deriv_x hy ht₀.1).derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)
          have hw_d2_at : HasDerivWithinAt (derivWithin (fun z ↦ w z t₀) (Icc 0 1))
              (Real.exp (σ * t₀) * partialXX qTilde x₀ t₀ - 2 * δ) (Icc 0 1) x₀ := by
            have hq2 :=
              (hsol.regularity.hasDerivWithinAt_xx hx₀ ht₀.1).const_mul (Real.exp (σ * t₀))
            have hp2 : HasDerivAt (fun y ↦ δ * (1 - 2 * y)) (δ * (0 - 2 * 1)) x₀ :=
              (((hasDerivAt_const x₀ (1 : ℝ)).sub
                ((hasDerivAt_id x₀).const_mul (2 : ℝ))).const_mul δ)
            exact ((hq2.add hp2.hasDerivWithinAt).congr_deriv (by ring)).congr
              hw_d1_eq (hw_d1_eq hx₀)
          have h_int := deriv_eq_zero_and_deriv2_nonpos_of_max_interior ⟨hx₀_pos, hx₀_lt1⟩
            (fun y hy ↦ (hw_deriv_x hy ht₀.1).differentiableWithinAt) hw_d2_at
            (fun y hy ↦ hmax_pt y hy t₀ ht₀)
          have hdxx_le : Real.exp (σ * t₀) * partialXX qTilde x₀ t₀ ≤ 2 * δ := by
            linarith [h_int.2]
          have hpde := hsol.pde x₀ ⟨hx₀_pos, hx₀_lt1⟩ t₀ ht₀_pos
          have hf_le := (le_abs_self _).trans (abs_le_normCQt hwf_cont hx₀ ht₀)
          have h_ineq : (P.lam - σ) * (Real.exp (σ * t₀) * qTilde x₀ t₀) ≤
              2 * P.α * δ + normCQt T (fun y s ↦ Real.exp (σ * s) * f y s) := by
            rw [hpde] at hdt_ge; nlinarith [P.α_pos, hdxx_le, hf_le]
          rw [← le_div_iff₀' hlamσ] at h_ineq
          have hM_ge :
              (1 / (P.lam - σ)) * normCQt T (fun y s ↦ Real.exp (σ * s) * f y s) ≤ M := by
            dsimp [M]; linarith [normC01_nonneg qTilde₀]
          dsimp [w, C]
          linarith [show (2 * P.α * δ + normCQt T (fun y s ↦ Real.exp (σ * s) * f y s)) /
            (P.lam - σ) = (1 / (P.lam - σ)) * normCQt T (fun y s ↦ Real.exp (σ * s) * f y s) +
            (2 * P.α / (P.lam - σ)) * δ by ring, mul_le_mul_of_nonneg_left hq_le1 hδ_pos.le]
  linarith [mul_div_cancel₀ ε hC_pos.ne']

private lemma IsObserverErrorSolution.neg {N : ℕ} {P : MASParams N}
    {qTilde f : ℝ → ℝ → ℝ} {qTilde₀ : ℝ → ℝ}
    (hsol : IsObserverErrorSolution P qTilde f qTilde₀) :
    IsObserverErrorSolution P (fun x t ↦ -qTilde x t) (fun x t ↦ -f x t)
      (fun x ↦ -qTilde₀ x) where
  regularity := hsol.regularity.neg
  pde x hx t ht := by rw [partialT_neg, partialXX_neg, hsol.pde x hx t ht]; ring
  bc_left t ht := by rw [partialX_neg, hsol.bc_left t ht, neg_zero]
  bc_right t ht := by rw [partialX_neg, hsol.bc_right t ht]; ring
  ic x hx := by rw [hsol.ic x hx]

/-- Classical parabolic comparison bound for the observer estimation error equation
(Equation (34)). -/
theorem observer_error_weighted_max_bound {N : ℕ} (P : MASParams N)
    {qTilde f : ℝ → ℝ → ℝ} {qTilde₀ : ℝ → ℝ}
    (hsol : IsObserverErrorSolution P qTilde f qTilde₀)
    (hf : ContinuousOn (Function.uncurry f) qBarInfty)
    {σ t : ℝ} (hσ : σ < P.lam) (ht : 0 ≤ t) :
    normC01 (fun x ↦ Real.exp (σ * t) * qTilde x t) ≤
      normC01 qTilde₀ +
        (1 / (P.lam - σ)) * normCQt t (fun y s ↦ Real.exp (σ * s) * f y s) := by
  apply normC01_le; intro x hx; rw [abs_le]
  have hup := observer_error_upper_barrier P hsol hf hσ ht hx ⟨ht, le_rfl⟩
  have hlow := observer_error_upper_barrier P hsol.neg (f := fun x s ↦ -f x s) hf.neg hσ ht hx
    ⟨ht, le_rfl⟩
  have hneg_f : normCQt t (fun y s ↦ Real.exp (σ * s) * -f y s) =
      normCQt t (fun y s ↦ Real.exp (σ * s) * f y s) := by simp [mul_neg]
  rw [normC01_neg, hneg_f] at hlow
  exact ⟨by linarith, hup⟩

/-! ### Section 2: Stampacchia truncation functions and mixed Dirichlet–Robin barrier -/

/-- The Stampacchia truncation function $g(\theta) := \theta^s$ for $\theta \ge 0$ and $0$ for
$\theta < 0$ (Section 5.2, Step 1, Equation (41a)). -/
def stampacchiaG (s : ℝ) (θ : ℝ) : ℝ := if 0 ≤ θ then θ ^ s else 0

/-- The integrated Stampacchia truncation function
$G(\theta) := \int_0^\theta g(\tau)\,\mathrm{d}\tau = \frac{\theta^{s+1}}{s+1}$ for $\theta \ge 0$
and $0$ for $\theta < 0$ (Section 5.2, Step 1, Equation (41b)). -/
def stampacchiaCapG (s : ℝ) (θ : ℝ) : ℝ := if 0 ≤ θ then θ ^ (s + 1) / (s + 1) else 0

theorem stampacchiaG_def (s θ : ℝ) : stampacchiaG s θ = if 0 ≤ θ then θ ^ s else 0 := by
  unfold stampacchiaG; rfl

theorem stampacchiaCapG_def (s θ : ℝ) :
    stampacchiaCapG s θ = if 0 ≤ θ then θ ^ (s + 1) / (s + 1) else 0 := by
  unfold stampacchiaCapG; rfl

theorem stampacchiaG_nonneg (s θ : ℝ) : 0 ≤ stampacchiaG s θ := by
  dsimp [stampacchiaG]; split_ifs with h
  · exact Real.rpow_nonneg h s
  · exact le_rfl

theorem stampacchiaCapG_nonneg {s : ℝ} (hs : 1 < s) (θ : ℝ) : 0 ≤ stampacchiaCapG s θ := by
  dsimp [stampacchiaCapG]; split_ifs with h
  · exact div_nonneg (Real.rpow_nonneg h (s + 1)) (by linarith)
  · exact le_rfl

theorem stampacchiaG_eq_zero_of_nonpos {s : ℝ} (hs : 1 < s) {θ : ℝ} (hθ : θ ≤ 0) :
    stampacchiaG s θ = 0 := by
  dsimp [stampacchiaG]; split_ifs with h
  · rw [le_antisymm hθ h, Real.zero_rpow (by linarith)]
  · rfl

theorem stampacchiaCapG_eq_zero_iff {s : ℝ} (hs : 1 < s) (θ : ℝ) :
    stampacchiaCapG s θ = 0 ↔ θ ≤ 0 := by
  dsimp [stampacchiaCapG]; split_ifs with h
  · refine ⟨fun h0 ↦ ?_,
      fun hle ↦ by rw [le_antisymm hle h, Real.zero_rpow (by linarith), zero_div]⟩
    have hpow : θ ^ (s + 1) = 0 := (div_eq_zero_iff.mp h0).resolve_right (by linarith)
    by_contra hpos; push Not at hpos
    exact (Real.rpow_pos_of_pos hpos (s + 1)).ne' hpow
  · push Not at h; exact ⟨fun _ ↦ h.le, fun _ ↦ rfl⟩

/-- Differentiability of the Stampacchia potential $G'(\theta) = g(\theta)$ for $s > 1$. -/
theorem hasDerivAt_stampacchiaCapG {s : ℝ} (hs : 1 < s) (θ : ℝ) :
    HasDerivAt (stampacchiaCapG s) (stampacchiaG s θ) θ := by
  rcases lt_trichotomy θ 0 with hneg | rfl | hpos
  · have hev : stampacchiaCapG s =ᶠ[𝓝 θ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hneg] with y hy
      dsimp [stampacchiaCapG]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)
    rw [stampacchiaG_eq_zero_of_nonpos hs hneg.le]
    exact (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [stampacchiaG_eq_zero_of_nonpos hs le_rfl, hasDerivAt_iff_tendsto_slope]
    have hlim_r : Tendsto (slope (stampacchiaCapG s) 0) (𝓝[>] 0) (𝓝 0) := by
      have hpow : Tendsto (fun y : ℝ ↦ y ^ s / (s + 1)) (𝓝[>] 0) (𝓝 (0 / (s + 1))) := by
        refine Tendsto.div_const ?_ (s + 1)
        simpa [Real.zero_rpow (by linarith : s ≠ 0)] using
          ((Real.continuous_rpow_const (by linarith : 0 ≤ s)).tendsto 0).mono_left
            nhdsWithin_le_nhds
      rw [zero_div] at hpow
      refine hpow.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : (0 : ℝ) < y)
      rw [slope_def_field, stampacchiaCapG_def, stampacchiaCapG_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hy.le h),
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
        Real.zero_rpow (by linarith), zero_div, sub_zero, sub_zero,
        div_div, mul_comm (s + 1) y, ← div_div]
      congr 1
      have : y ^ (s + 1) = y ^ s * y := Real.rpow_add_one hy.ne' s
      rw [this, mul_div_cancel_right₀ _ hy.ne']
    have hlim_l : Tendsto (slope (stampacchiaCapG s) 0) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
      rw [slope_def_field, stampacchiaCapG_def, stampacchiaCapG_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy)),
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
        Real.zero_rpow (by linarith), zero_div, sub_zero, zero_div]
    rw [← nhdsLT_sup_nhdsGT]
    exact hlim_l.sup hlim_r
  · have hev : stampacchiaCapG s =ᶠ[𝓝 θ] fun y ↦ y ^ (s + 1) / (s + 1) := by
      filter_upwards [Ioi_mem_nhds hpos] with y hy
      dsimp [stampacchiaCapG]; exact ite_eq_left_iff.mpr fun h ↦ absurd hy.le h
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ (s + 1) / (s + 1)) (θ ^ s) θ := by
      have hr := (Real.hasDerivAt_rpow_const (p := s + 1) (Or.inl hpos.ne')).div_const (s + 1)
      have hs1 : s + 1 ≠ 0 := by linarith
      refine hr.congr_deriv ?_
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hs1]
    rw [stampacchiaG_def, ite_eq_left_iff.mpr fun h ↦ absurd hpos.le h]
    exact hd.congr_of_eventuallyEq hev

private lemma stampacchia_I1_nonpos {s α l u1 b1 m : ℝ} (hs : 1 < s) (hα : 0 < α) (hl : 0 < l)
    (hm : |b1| / l ≤ m) :
    α * stampacchiaG s (u1 - m) * (-l * u1 + b1) ≤ 0 := by
  rcases le_or_gt u1 m with hle | hgt
  · rw [stampacchiaG_eq_zero_of_nonpos hs (sub_nonpos.mpr hle)]; ring_nf; exact le_rfl
  · have h1 : |b1| ≤ m * l := (div_le_iff₀ hl).mp hm
    have h2 : b1 ≤ |b1| := le_abs_self b1
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hα.le (stampacchiaG_nonneg s (u1 - m))) (by nlinarith)

private lemma stampacchia_I2_eq_zero {s α u0 ux0 m : ℝ} (hs : 1 < s) (hm : u0 ≤ m) :
    -α * stampacchiaG s (u0 - m) * ux0 = 0 := by
  rw [stampacchiaG_eq_zero_of_nonpos hs (sub_nonpos.mpr hm)]; ring

private lemma stampacchia_I4_nonpos {s c u f m : ℝ} (hs : 1 < s) (hc : 0 < c) (hm : |f| / c ≤ m) :
    stampacchiaG s (u - m) * (-c * u + f) ≤ 0 := by
  rcases le_or_gt u m with hle | hgt
  · rw [stampacchiaG_eq_zero_of_nonpos hs (sub_nonpos.mpr hle), zero_mul]
  · have h1 : |f| ≤ m * c := (div_le_iff₀ hc).mp hm
    have h2 : f ≤ |f| := le_abs_self f
    exact mul_nonpos_of_nonneg_of_nonpos (stampacchiaG_nonneg s (u - m)) (by nlinarith)

/-- Generalized Lyapunov pointwise boundary and interior dissipation identity for Stampacchia
truncations (Equation (43) in Section 5.2). -/
theorem stampacchia_glm_pointwise_dissipation {s α c l u0 u1 ux0 f b1 m : ℝ}
    (hs : 1 < s) (hα : 0 < α) (hc : 0 < c) (hl : 0 < l)
    (hm0 : u0 ≤ m) (hmb : |b1| / l ≤ m) (hmf : |f| / c ≤ m) (xval : ℝ) :
    α * stampacchiaG s (u1 - m) * (-l * u1 + b1) -
      α * stampacchiaG s (u0 - m) * ux0 +
      stampacchiaG s (xval - m) * (-c * xval + f) ≤ 0 := by
  have h1 := stampacchia_I1_nonpos hs hα hl hmb (u1 := u1)
  have h2 := stampacchia_I2_eq_zero hs (α := α) (ux0 := ux0) hm0
  have h4 := stampacchia_I4_nonpos hs hc hmf (u := xval)
  linarith

private lemma mixed_dirichlet_robin_upper_barrier {N : ℕ} (P : MASParams N)
    {u f : ℝ → ℝ → ℝ} {b₀ b₁ u₀ : ℝ → ℝ}
    (hu : IsClassicalParabolicField u)
    (hf : ContinuousOn (Function.uncurry f) qBarInfty)
    (hb₀ : ContinuousOn b₀ (Ici 0)) (hb₁ : ContinuousOn b₁ (Ici 0))
    (hpde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
      partialT u x t = P.α * partialXX u x t - P.lam * u x t + f x t)
    (hbc_left : ∀ t : ℝ, 0 < t → u 0 t = b₀ t)
    (hbc_right : ∀ t : ℝ, 0 < t → partialX u 1 t = -P.l * u 1 t + b₁ t)
    (hic : ∀ x ∈ Icc (0 : ℝ) 1, u x 0 = u₀ x)
    {σ T : ℝ} (hσ : σ < P.lam) (hT : 0 ≤ T)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) T) :
    Real.exp (σ * t) * u x t ≤
      normC01 u₀ +
        (1 / (P.lam - σ)) * normCQt T (fun y s ↦ Real.exp (σ * s) * f y s) +
        (1 / P.l) * normC0T T (fun s ↦ Real.exp (σ * s) * b₁ s) +
        normC0T T (fun s ↦ Real.exp (σ * s) * b₀ s) := by
  let M₀ : ℝ := normC01 u₀
  let Mf : ℝ := (1 / (P.lam - σ)) * normCQt T (fun y s ↦ Real.exp (σ * s) * f y s)
  let Mb₁ : ℝ := (1 / P.l) * normC0T T (fun s ↦ Real.exp (σ * s) * b₁ s)
  let Mb₀ : ℝ := normC0T T (fun s ↦ Real.exp (σ * s) * b₀ s)
  let M : ℝ := M₀ + Mf + Mb₁ + Mb₀
  have hlamσ : 0 < P.lam - σ := sub_pos.mpr hσ
  have hM₀_nn : 0 ≤ M₀ := normC01_nonneg u₀
  have hMf_nn : 0 ≤ Mf := mul_nonneg (div_nonneg zero_le_one hlamσ.le) (normCQt_nonneg _ _)
  have hMb₁_nn : 0 ≤ Mb₁ := mul_nonneg (div_nonneg zero_le_one P.l_pos.le) (normC0T_nonneg _ _)
  have hMb₀_nn : 0 ≤ Mb₀ := normC0T_nonneg _ _
  have hu0_cont : ContinuousOn u₀ (Icc 0 1) :=
    (hu.continuousOn_slice le_rfl).congr fun y hy ↦ (hic y hy).symm
  have hwf_cont := continuousOn_exp_mul_qBarTau T σ hf
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let C : ℝ := 2 * P.α / (P.lam - σ) + 1
  have hC_pos : 0 < C := add_pos (div_pos (mul_pos zero_lt_two P.α_pos) hlamσ) zero_lt_one
  let δ : ℝ := ε / C
  have hδ_pos : 0 < δ := div_pos hε hC_pos
  let w : ℝ → ℝ → ℝ := fun y s ↦ Real.exp (σ * s) * u y s - δ * y ^ 2
  have hw_cont : ContinuousOn (Function.uncurry w) (qBarTau T) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul
      (hu.continuousOn_qBarTau T)).sub
      (continuous_const.mul (continuous_fst.pow 2)).continuousOn
  obtain ⟨⟨x₀, t₀⟩, ⟨hx₀, ht₀⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((Set.nonempty_Icc.mpr zero_le_one).prod (Set.nonempty_Icc.mpr hT)) hw_cont
  have hmax_pt : ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T, w y s ≤ w x₀ t₀ :=
    fun y hy s hs ↦ isMaxOn_iff.mp hmax (y, s) ⟨hy, hs⟩
  have hw_le_w0 : Real.exp (σ * t) * u x t ≤ w x₀ t₀ + δ := by
    have h1 : w x t ≤ w x₀ t₀ := hmax_pt x hx t ht
    have hx_sq_le : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    dsimp [w] at h1; nlinarith [hδ_pos, hx_sq_le]
  have hpoly_d1 : ∀ y : ℝ, HasDerivAt (fun z ↦ δ * z ^ 2) (2 * δ * y) y := fun y ↦ by
    simpa [pow_one, (by ring : δ * (2 * y) = 2 * δ * y)] using (hasDerivAt_pow 2 y).const_mul δ
  have hw_deriv_x : ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 → ∀ {s : ℝ}, 0 ≤ s →
      HasDerivWithinAt (fun z ↦ w z s)
        (Real.exp (σ * s) * partialX u y s - 2 * δ * y) (Icc 0 1) y :=
    fun {y} hy {s} hs ↦
      (((hu.hasDerivWithinAt_x hy hs).const_mul (Real.exp (σ * s))).sub
        (hpoly_d1 _).hasDerivWithinAt)
  have hw_bound : w x₀ t₀ ≤ M + (2 * P.α / (P.lam - σ)) * δ := by
    have hδ_term_nn : 0 ≤ (2 * P.α / (P.lam - σ)) * δ :=
      mul_nonneg (div_pos (mul_pos zero_lt_two P.α_pos) hlamσ).le hδ_pos.le
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
    · have h1 : u₀ x₀ ≤ M₀ := (le_abs_self _).trans (abs_le_normC01 hu0_cont hx₀)
      have h2 : w x₀ 0 ≤ u₀ x₀ := by
        dsimp [w]; rw [mul_zero, Real.exp_zero, one_mul, hic x₀ hx₀]
        nlinarith [hδ_pos, sq_nonneg x₀]
      dsimp [M]; linarith
    · rcases eq_or_lt_of_le hx₀.1 with rfl | hx₀_pos
      · have h1 : w 0 t₀ = Real.exp (σ * t₀) * b₀ t₀ := by
          dsimp [w]; rw [hbc_left t₀ ht₀_pos]; ring
        have h2 : Real.exp (σ * t₀) * b₀ t₀ ≤ Mb₀ :=
          (le_abs_self _).trans (abs_exp_mul_le_normC0T T σ hb₀ ht₀)
        dsimp [M]; linarith
      · rcases eq_or_lt_of_le hx₀.2 with rfl | hx₀_lt1
        · have hd_ge := deriv_nonneg_of_max_right zero_lt_one
            (hw_deriv_x ⟨zero_le_one, le_rfl⟩ ht₀.1) (fun y hy ↦ hmax_pt y hy t₀ ht₀)
          rw [hbc_right t₀ ht₀_pos] at hd_ge
          have hb1_le := (le_abs_self _).trans (abs_exp_mul_le_normC0T T σ hb₁ ht₀)
          have hu1_div : Real.exp (σ * t₀) * u 1 t₀ ≤ Mb₁ := by
            dsimp [Mb₁]; rw [one_div_mul_eq_div, le_div_iff₀' P.l_pos]; linarith
          have hw1 : w 1 t₀ ≤ Real.exp (σ * t₀) * u 1 t₀ := by dsimp [w]; linarith
          dsimp [M]; linarith
        · have h1 : HasDerivAt (fun s ↦ Real.exp (σ * s)) (Real.exp (σ * t₀) * σ) t₀ :=
            ((hasDerivAt_id t₀).const_mul σ).exp.congr_deriv (by simp [id])
          have h2 : HasDerivWithinAt (fun s ↦ u x₀ s) (partialT u x₀ t₀) (Ici 0) t₀ :=
            hu.hasDerivWithinAt_t hx₀ ht₀.1
          have hw_t : HasDerivWithinAt (fun s ↦ w x₀ s)
              (Real.exp (σ * t₀) * (σ * u x₀ t₀ + partialT u x₀ t₀)) (Icc 0 t₀) t₀ :=
            (((h1.hasDerivWithinAt.mul h2).mono Icc_subset_Ici_self).sub
              (hasDerivAt_const t₀ (δ * x₀ ^ 2)).hasDerivWithinAt).congr_deriv (by ring)
          have hdt_ge := deriv_nonneg_of_max_right ht₀_pos hw_t
            (fun s hs ↦ hmax_pt x₀ hx₀ s ⟨hs.1, hs.2.trans ht₀.2⟩)
          have hw_d1_eq : Set.EqOn (derivWithin (fun z ↦ w z t₀) (Icc 0 1))
              (fun y ↦ Real.exp (σ * t₀) * partialX u y t₀ - 2 * δ * y)
              (Icc 0 1) := fun y hy ↦
            (hw_deriv_x hy ht₀.1).derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)
          have hw_d2_at : HasDerivWithinAt (derivWithin (fun z ↦ w z t₀) (Icc 0 1))
              (Real.exp (σ * t₀) * partialXX u x₀ t₀ - 2 * δ) (Icc 0 1) x₀ := by
            have hq2 := (hu.hasDerivWithinAt_xx hx₀ ht₀.1).const_mul (Real.exp (σ * t₀))
            have hp2 : HasDerivAt (fun y ↦ 2 * δ * y) (2 * δ) x₀ := by
              simpa using (hasDerivAt_id x₀).const_mul (2 * δ)
            exact (hq2.sub hp2.hasDerivWithinAt).congr hw_d1_eq (hw_d1_eq hx₀)
          have h_int := deriv_eq_zero_and_deriv2_nonpos_of_max_interior ⟨hx₀_pos, hx₀_lt1⟩
            (fun y hy ↦ (hw_deriv_x hy ht₀.1).differentiableWithinAt) hw_d2_at
            (fun y hy ↦ hmax_pt y hy t₀ ht₀)
          have hdxx_le : Real.exp (σ * t₀) * partialXX u x₀ t₀ ≤ 2 * δ := by
            linarith [h_int.2]
          have hpde0 := hpde x₀ ⟨hx₀_pos, hx₀_lt1⟩ t₀ ht₀_pos
          have hf_le := (le_abs_self _).trans (abs_le_normCQt hwf_cont hx₀ ht₀)
          have h_ineq : (P.lam - σ) * (Real.exp (σ * t₀) * u x₀ t₀) ≤
              2 * P.α * δ + normCQt T (fun y s ↦ Real.exp (σ * s) * f y s) := by
            rw [hpde0] at hdt_ge; nlinarith [P.α_pos, hdxx_le, hf_le]
          rw [← le_div_iff₀' hlamσ] at h_ineq
          have hw_le_u : w x₀ t₀ ≤ Real.exp (σ * t₀) * u x₀ t₀ := by
            dsimp [w]; nlinarith [hδ_pos, sq_nonneg x₀]
          dsimp [M]
          linarith [show (2 * P.α * δ + normCQt T (fun y s ↦ Real.exp (σ * s) * f y s)) /
            (P.lam - σ) = Mf + (2 * P.α / (P.lam - σ)) * δ by dsimp [Mf]; ring]
  have hCδ : C * δ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have hC_expand : (2 * P.α / (P.lam - σ)) * δ + δ = C * δ := by dsimp [C]; ring
  linarith

/-- Parabolic comparison principle for mixed Dirichlet–Robin boundary conditions (Section 5.2,
Equations (44)–(45)). -/
theorem mixed_dirichlet_robin_weighted_bound {N : ℕ} (P : MASParams N)
    {u f : ℝ → ℝ → ℝ} {b₀ b₁ u₀ : ℝ → ℝ}
    (hu : IsClassicalParabolicField u)
    (hf : ContinuousOn (Function.uncurry f) qBarInfty)
    (hb₀ : ContinuousOn b₀ (Ici 0)) (hb₁ : ContinuousOn b₁ (Ici 0))
    (hpde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
      partialT u x t = P.α * partialXX u x t - P.lam * u x t + f x t)
    (hbc_left : ∀ t : ℝ, 0 < t → u 0 t = b₀ t)
    (hbc_right : ∀ t : ℝ, 0 < t → partialX u 1 t = -P.l * u 1 t + b₁ t)
    (hic : ∀ x ∈ Icc (0 : ℝ) 1, u x 0 = u₀ x)
    {σ t T : ℝ} (hσ : σ < P.lam) (ht : t ∈ Icc (0 : ℝ) T) :
    normC01 (fun x ↦ Real.exp (σ * t) * u x t) ≤
      normC01 u₀ +
        (1 / (P.lam - σ)) * normCQt T (fun y s ↦ Real.exp (σ * s) * f y s) +
        (1 / P.l) * normC0T T (fun s ↦ Real.exp (σ * s) * b₁ s) +
        normC0T T (fun s ↦ Real.exp (σ * s) * b₀ s) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  apply normC01_le; intro x hx; rw [abs_le]
  have hup := mixed_dirichlet_robin_upper_barrier P hu hf hb₀ hb₁ hpde hbc_left hbc_right hic
    hσ hT hx ht
  have hlow := mixed_dirichlet_robin_upper_barrier P
    (u := fun y s ↦ -u y s) (f := fun y s ↦ -f y s)
    (b₀ := fun s ↦ -b₀ s) (b₁ := fun s ↦ -b₁ s) (u₀ := fun y ↦ -u₀ y)
    hu.neg hf.neg hb₀.neg hb₁.neg
    (fun y hy s hs ↦ by rw [partialT_neg, partialXX_neg, hpde y hy s hs]; ring)
    (fun s hs ↦ by rw [hbc_left s hs])
    (fun s hs ↦ by rw [partialX_neg, hbc_right s hs]; ring)
    (fun y hy ↦ by rw [hic y hy])
    hσ hT hx ht
  have hneg_f : normCQt T (fun y s ↦ Real.exp (σ * s) * -f y s) =
      normCQt T (fun y s ↦ Real.exp (σ * s) * f y s) := by simp [mul_neg]
  have hneg_b1 : normC0T T (fun s ↦ Real.exp (σ * s) * -b₁ s) =
      normC0T T (fun s ↦ Real.exp (σ * s) * b₁ s) := by simp [mul_neg]
  have hneg_b0 : normC0T T (fun s ↦ Real.exp (σ * s) * -b₀ s) =
      normC0T T (fun s ↦ Real.exp (σ * s) * b₀ s) := by simp [mul_neg]
  rw [normC01_neg, hneg_f, hneg_b1, hneg_b0] at hlow
  exact ⟨by linarith, hup⟩

attribute [nolint defsWithUnderscore] stampacchiaG stampacchiaCapG

end Papers.arxiv_2605_19992

end
