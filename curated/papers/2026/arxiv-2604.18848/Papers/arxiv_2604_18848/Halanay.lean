module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Jan Haskovec, Cristina
   Pignotti, "Consensus and flocking with transmission and reaction delays", arXiv:2604.18848,
   https://arxiv.org/abs/2604.18848, DOI: https://doi.org/10.1016/j.nonrwa.2026.104776. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DelayDifferential.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.CantorFunction

/-!
# Appendix A: Grönwall--Halanay Distributed-Delay Inequality and Characteristic Rate

Formalizes the characteristic equation `\eqref{Gamma}`, the uniqueness and monotonicity remark
following `\label{prop:Halanay}`, the finite-horizon and global distributed-delay Halanay
inequality strengthened with local absolute continuity on `[2τ, ∞)`, and
a Cantor-function counterexample demonstrating that almost-everywhere differentiability alone is
insufficient without absolute continuity.

## Main declarations

* `Papers.arxiv_2604_18848.distHalanayCharFun`: characteristic function
  $x \mapsto e^{x\tau}(e^{x\tau}\alpha + \gamma) + x$.
* `Papers.arxiv_2604_18848.distHalanayRate`: unique solution $\Gamma \in (0, \eta)$ of
  `\eqref{Gamma}`.
* `Papers.arxiv_2604_18848.halanay_distributed_Icc`: finite-horizon distributed-delay Halanay
  inequality on `[0, T]`.
* `Papers.arxiv_2604_18848.halanay_distributed`: global distributed-delay Halanay inequality on
  `[0, ∞)` for functions locally absolutely continuous on `[2τ, ∞)`.
* `Papers.arxiv_2604_18848.halanay_without_AC_counterexample`: counterexample to the literal
  statement of `\label{prop:Halanay}` when local absolute continuity is omitted.
* `Papers.arxiv_2604_18848.not_literal_prop_Halanay`: explicit negation of the universally
  quantified literal `\label{prop:Halanay}` statement without local absolute continuity.

## Source correspondence

* `TransReactDelay_April_20_2026.tex`, Appendix `\label{appA}`:
  `\label{prop:Halanay}`, `\eqref{eq:Halanay}`, `\eqref{udecay}`, `\eqref{Gamma}`, and the
  characteristic-root remark.

## Formalization notes

* `\label{prop:Halanay}` assumes only continuity on `[0, ∞)` and almost-everywhere
  differentiability on `(2τ, ∞)`, omitting local absolute continuity; `TauCeti.cantorFunction`
  yields an explicit counterexample (`halanay_without_AC_counterexample`,
  `not_literal_prop_Halanay`).
-/

public section

namespace Papers.arxiv_2604_18848

open Filter MeasureTheory Set Topology

/-! ### 1. Characteristic Equation `\eqref{Gamma}` and Decay Rate -/

section CharacteristicRate

/-- Characteristic function $f_\tau(x) := e^{x\tau}(e^{x\tau}\alpha + \gamma) + x$ appearing in
`\eqref{Gamma}`. -/
noncomputable def distHalanayCharFun (τ α γ x : ℝ) : ℝ :=
  Real.exp (x * τ) * (Real.exp (x * τ) * α + γ) + x

/-- Definitional unfolding of `distHalanayCharFun`. -/
theorem distHalanayCharFun_def (τ α γ x : ℝ) :
    distHalanayCharFun τ α γ x = Real.exp (x * τ) * (Real.exp (x * τ) * α + γ) + x := by
  rfl

@[simp]
theorem distHalanayCharFun_zero (τ α γ : ℝ) : distHalanayCharFun τ α γ 0 = α + γ := by
  simp [distHalanayCharFun_def]

theorem continuous_distHalanayCharFun (τ α γ : ℝ) :
    Continuous (distHalanayCharFun τ α γ) := by
  unfold distHalanayCharFun
  fun_prop

theorem strictMono_distHalanayCharFun {τ α γ : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) :
    StrictMono (distHalanayCharFun τ α γ) := by
  intro x y hxy
  rw [distHalanayCharFun_def, distHalanayCharFun_def]
  have hexp : Real.exp (x * τ) ≤ Real.exp (y * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy.le hτ)
  have h1 : Real.exp (x * τ) * α + γ ≤ Real.exp (y * τ) * α + γ :=
    add_le_add_left (mul_le_mul_of_nonneg_right hexp hα) γ
  have h2 : Real.exp (x * τ) * (Real.exp (x * τ) * α + γ) ≤
      Real.exp (y * τ) * (Real.exp (y * τ) * α + γ) :=
    mul_le_mul hexp h1 (add_nonneg (mul_nonneg (Real.exp_pos _).le hα) hγ) (Real.exp_pos _).le
  linarith

theorem id_lt_distHalanayCharFun {τ α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 < γ) (x : ℝ) :
    x < distHalanayCharFun τ α γ x := by
  rw [distHalanayCharFun_def]
  have hpos : 0 < Real.exp (x * τ) * (Real.exp (x * τ) * α + γ) :=
    mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le hα) hγ)
  linarith

/-- Existence and uniqueness of $\Gamma \in (0, \eta)$ solving `\eqref{Gamma}` whenever
$\tau \ge 0$, $\alpha \ge 0$, $\gamma > 0$, and $\alpha + \gamma < \eta$. -/
theorem existsUnique_distHalanayCharFun_eq {τ α γ η : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hγ : 0 < γ)
    (hcond : α + γ < η) :
    ∃! Γ : ℝ, Γ ∈ Set.Ioo 0 η ∧ distHalanayCharFun τ α γ Γ = η := by
  have h0_lt : distHalanayCharFun τ α γ 0 < η := by simpa using hcond
  have hη_pos : 0 < η := by linarith [hα, hγ]
  have hη_gt : η < distHalanayCharFun τ α γ η := id_lt_distHalanayCharFun hα hγ η
  have hcont : ContinuousOn (distHalanayCharFun τ α γ) (Set.Icc 0 η) :=
    (continuous_distHalanayCharFun τ α γ).continuousOn
  have hmem : η ∈ Set.Icc (distHalanayCharFun τ α γ 0) (distHalanayCharFun τ α γ η) :=
    ⟨h0_lt.le, hη_gt.le⟩
  obtain ⟨Γ, hΓ_Icc, hΓ_eq⟩ := intermediate_value_Icc hη_pos.le hcont hmem
  have hΓ_ne0 : Γ ≠ 0 := by intro h; rw [h, distHalanayCharFun_zero] at hΓ_eq; linarith
  have hΓ_neη : Γ ≠ η := by intro h; rw [h] at hΓ_eq; linarith
  have hΓ_Ioo : Γ ∈ Set.Ioo 0 η :=
    ⟨lt_of_le_of_ne hΓ_Icc.1 hΓ_ne0.symm, lt_of_le_of_ne hΓ_Icc.2 hΓ_neη⟩
  refine ⟨Γ, ⟨hΓ_Ioo, hΓ_eq⟩, fun Γ' ⟨_, hΓ'_eq⟩ ↦ ?_⟩
  exact (strictMono_distHalanayCharFun hτ hα hγ.le).injective (hΓ'_eq.trans hΓ_eq.symm)

/-- Unique characteristic rate $\Gamma \in (0, \eta)$ solving `\eqref{Gamma}`. -/
noncomputable def distHalanayRate (τ α γ η : ℝ) : ℝ :=
  sSup {x : ℝ | distHalanayCharFun τ α γ x ≤ η}

/-- Definitional unfolding of `distHalanayRate`. -/
theorem distHalanayRate_def (τ α γ η : ℝ) :
    distHalanayRate τ α γ η = sSup {x : ℝ | distHalanayCharFun τ α γ x ≤ η} := by
  rfl

/-- `distHalanayRate` satisfies the characteristic equation `\eqref{Gamma}` and lies in `(0, η)`. -/
theorem distHalanayRate_spec {τ α γ η : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hγ : 0 < γ)
    (hcond : α + γ < η) :
    distHalanayRate τ α γ η ∈ Set.Ioo 0 η ∧
      distHalanayCharFun τ α γ (distHalanayRate τ α γ η) = η := by
  obtain ⟨Γ, ⟨hΓ_Ioo, hΓ_eq⟩, _⟩ := existsUnique_distHalanayCharFun_eq hτ hα hγ hcond
  have hmono := strictMono_distHalanayCharFun hτ hα hγ.le
  have hset : {x : ℝ | distHalanayCharFun τ α γ x ≤ η} = Set.Iic Γ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    rw [← hΓ_eq]
    exact hmono.le_iff_le
  have hrate : distHalanayRate τ α γ η = Γ := by
    rw [distHalanayRate_def, hset, csSup_Iic]
  rw [hrate]
  exact ⟨hΓ_Ioo, hΓ_eq⟩

theorem distHalanayRate_pos {τ α γ η : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hγ : 0 < γ)
    (hcond : α + γ < η) : 0 < distHalanayRate τ α γ η :=
  (distHalanayRate_spec hτ hα hγ hcond).1.1

theorem distHalanayCharFun_distHalanayRate {τ α γ η : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hγ : 0 < γ)
    (hcond : α + γ < η) : distHalanayCharFun τ α γ (distHalanayRate τ α γ η) = η :=
  (distHalanayRate_spec hτ hα hγ hcond).2

/-- Monotonicity comparison for `\eqref{Gamma}`: if `distHalanayCharFun τ α γ C ≤ η`, then
`C ≤ distHalanayRate τ α γ η`. -/
theorem le_distHalanayRate_of_charFun_le {τ α γ η C : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hγ : 0 < γ)
    (hcond : α + γ < η) (hC : distHalanayCharFun τ α γ C ≤ η) :
    C ≤ distHalanayRate τ α γ η := by
  have hmono := strictMono_distHalanayCharFun hτ hα hγ.le
  rw [← distHalanayCharFun_distHalanayRate hτ hα hγ hcond] at hC
  exact hmono.le_iff_le.mp hC

end CharacteristicRate

/-! ### 2. Distributed-Delay Halanay Inequality (Repaired with Local AC) -/

section DistributedHalanay

private lemma exp_sub_one_lt_mul_exp {x : ℝ} (hx : 0 < x) :
    Real.exp x - 1 < x * Real.exp x := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  have hmul : (-x + 1) * Real.exp x < Real.exp (-x) * Real.exp x :=
    mul_lt_mul_of_pos_right h (Real.exp_pos x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

private lemma halanay_strict_barrier {u : ℝ → ℝ} {T τ α γ η M ε Γ' : ℝ}
    (hτ : 0 < τ) (hα : 0 ≤ α) (hγ : 0 < γ)
    (hΓ' : 0 < Γ') (hchar : distHalanayCharFun τ α γ Γ' < η)
    (hT : 2 * τ ≤ T) (hM : 0 ≤ M) (hε : 0 < ε)
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hu_init : ∀ s ∈ Set.Icc 0 (2 * τ), u s ≤ M)
    (hu_ac : AbsolutelyContinuousOnInterval u (2 * τ) T)
    (hu_ineq : ∀ᵐ t ∂volume.restrict (Set.Ioo (2 * τ) T), deriv u t ≤
      (α / τ) * (∫ s in (t - τ)..t, u (s - τ)) + γ * u (t - τ) - η * u t) :
    ∀ t ∈ Set.Icc (2 * τ) T, u t ≤ (M + ε) * Real.exp (-Γ' * (t - 2 * τ)) := by
  let K : ℝ := M + ε
  have hK_pos : 0 < K := by dsimp [K]; linarith
  let w : ℝ → ℝ := fun t ↦ K * Real.exp (-Γ' * (t - 2 * τ))
  have hw_cont : Continuous w :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub
      continuous_const)))
  by_contra! hnot
  obtain ⟨t₀, ht₀, hgt₀⟩ := hnot
  let S : Set ℝ := {t ∈ Set.Icc (2 * τ) T | w t < u t}
  have hS_ne : S.Nonempty := ⟨t₀, ht₀, hgt₀⟩
  have hS_bdd : BddBelow S := ⟨2 * τ, fun _ ht ↦ ht.1.1⟩
  let tStar : ℝ := sInf S
  have htStar_ge : 2 * τ ≤ tStar := le_csInf hS_ne fun _ ht ↦ ht.1.1
  have htStar_le : tStar ≤ T := (csInf_le hS_bdd ⟨ht₀, hgt₀⟩).trans ht₀.2
  have htStar_mem : tStar ∈ Set.Icc (2 * τ) T := ⟨htStar_ge, htStar_le⟩
  have hu_le_w_tail : ∀ t ∈ Set.Ico (2 * τ) tStar, u t ≤ w t := fun t ⟨h1, h2⟩ ↦ by
    by_contra! hgt
    exact not_le_of_gt h2 (csInf_le hS_bdd ⟨⟨h1, h2.le.trans htStar_le⟩, hgt⟩)
  have hu_2τ : u (2 * τ) < w (2 * τ) := by
    have h1 : u (2 * τ) ≤ M := hu_init (2 * τ) ⟨by linarith, le_rfl⟩
    dsimp [w, K]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    linarith
  have htStar_gt : 2 * τ < tStar := by
    refine lt_of_le_of_ne htStar_ge fun heq ↦ ?_
    have hev : ∀ᶠ t in 𝓝[Set.Icc (2 * τ) T] (2 * τ), u t < w t := by
      have hc : ContinuousWithinAt (fun t ↦ u t - w t) (Set.Icc (2 * τ) T) (2 * τ) :=
        (hu_cont.mono (Icc_subset_Icc_left (by linarith)) (2 * τ) ⟨le_rfl, hT⟩).sub
          hw_cont.continuousAt.continuousWithinAt
      have h0 : u (2 * τ) - w (2 * τ) < 0 := sub_neg.mpr hu_2τ
      exact (hc.eventually (gt_mem_nhds h0)).mono fun t ht ↦ sub_neg.mp ht
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    have hlt_inf : sInf S < 2 * τ + δ := by
      change tStar < 2 * τ + δ
      linarith [heq]
    obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt hS_ne hlt_inf
    have hy_ge : 2 * τ ≤ y := hyS.1.1
    have hy_ball : y ∈ Metric.ball (2 * τ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_ge)]
      linarith
    exact not_lt_of_gt hyS.2 (hball ⟨hy_ball, hyS.1⟩)
  have hu_tStar_le : u tStar ≤ w tStar := by
    have htend : Tendsto (fun t ↦ u t - w t) (𝓝[<] tStar) (𝓝 (u tStar - w tStar)) := by
      have hc : ContinuousWithinAt (fun t ↦ u t - w t) (Set.Icc (2 * τ) T) tStar :=
        (hu_cont.mono (Icc_subset_Icc_left (by linarith)) tStar htStar_mem).sub
          hw_cont.continuousAt.continuousWithinAt
      exact hc.mono_left (nhdsWithin_le_iff.mpr <| mem_of_superset (Ioo_mem_nhdsLT htStar_gt)
        fun t ht ↦ ⟨ht.1.le, ht.2.le.trans htStar_le⟩)
    have hle0 : u tStar - w tStar ≤ 0 := by
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT htStar_gt] with t ht
      exact sub_nonpos.mpr (hu_le_w_tail t ⟨ht.1.le, ht.2⟩)
    linarith
  have hw_le_u_tStar : w tStar ≤ u tStar := by
    by_contra! hlt
    have hev : ∀ᶠ t in 𝓝[Set.Icc (2 * τ) T] tStar, u t < w t := by
      have hc : ContinuousWithinAt (fun t ↦ u t - w t) (Set.Icc (2 * τ) T) tStar :=
        (hu_cont.mono (Icc_subset_Icc_left (by linarith)) tStar htStar_mem).sub
          hw_cont.continuousAt.continuousWithinAt
      exact (hc.eventually (gt_mem_nhds (sub_neg.mpr hlt))).mono fun t ht ↦ sub_neg.mp ht
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right tStar hδ)
    have hy_ge : tStar ≤ y := csInf_le hS_bdd hyS
    have hy_ball : y ∈ Metric.ball tStar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_ge)]
      linarith
    exact not_lt_of_gt hyS.2 (hball ⟨hy_ball, hyS.1⟩)
  have hu_tStar : u tStar = w tStar := le_antisymm hu_tStar_le hw_le_u_tStar
  have hu_le_w_all : ∀ s ∈ Set.Icc 0 tStar, u s ≤ w s := by
    intro s ⟨hs0, hst⟩
    rcases le_total s (2 * τ) with hs2 | h2s
    · have hexp1 : 1 ≤ Real.exp (-Γ' * (s - 2 * τ)) :=
        Real.one_le_exp
          (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hΓ'.le) (sub_nonpos.mpr hs2))
      have h1 : u s ≤ M := hu_init s ⟨hs0, hs2⟩
      have h2 : M ≤ K := by dsimp [K]; linarith
      calc
        u s ≤ K := h1.trans h2
        _ = K * 1 := (mul_one K).symm
        _ ≤ K * Real.exp (-Γ' * (s - 2 * τ)) := mul_le_mul_of_nonneg_left hexp1 hK_pos.le
    · rcases eq_or_lt_of_le hst with rfl | hlt
      · exact hu_tStar_le
      · exact hu_le_w_tail s ⟨h2s, hlt⟩
  let R : ℝ → ℝ := fun t ↦
    (α / τ) * (∫ s in (t - τ)..t, u (s - τ)) + γ * u (t - τ) - η * u t
  have hw_tStar_pos : 0 < w tStar := mul_pos hK_pos (Real.exp_pos _)
  have hR_tStar_lt : R tStar < -Γ' * w tStar := by
    have hint_le : ∫ s in (tStar - τ)..tStar, u (s - τ) ≤ ∫ s in (tStar - τ)..tStar, w (s - τ) := by
      have hu_sub_cont : ContinuousOn (fun s ↦ u (s - τ)) (Set.Icc (tStar - τ) tStar) := by
        refine hu_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦ ?_
        exact ⟨by linarith [hs.1, htStar_gt], by linarith [hs.2, htStar_le]⟩
      have hw_sub_cont : ContinuousOn (fun s ↦ w (s - τ)) (Set.Icc (tStar - τ) tStar) :=
        (hw_cont.comp (continuous_id.sub continuous_const)).continuousOn
      refine intervalIntegral.integral_mono_on (by linarith)
        (hu_sub_cont.intervalIntegrable_of_Icc (by linarith))
        (hw_sub_cont.intervalIntegrable_of_Icc (by linarith)) fun s hs ↦ ?_
      exact hu_le_w_all (s - τ) ⟨by linarith [hs.1, htStar_gt], by linarith [hs.2]⟩
    have hint_w : ∫ s in (tStar - τ)..tStar, w (s - τ) =
        w tStar * Real.exp (Γ' * τ) * (Real.exp (Γ' * τ) - 1) / Γ' := by
      have hderiv : ∀ s ∈ Set.uIcc (tStar - τ) tStar,
          HasDerivAt (fun r ↦ -(K * Real.exp (-Γ' * ((r - τ) - 2 * τ)) / Γ')) (w (s - τ)) s := by
        intro s _
        have h1 : HasDerivAt (fun r ↦ -Γ' * ((r - τ) - 2 * τ)) (-Γ') s := by
          have := ((hasDerivAt_id s).sub_const τ).sub_const (2 * τ)
          simpa using this.const_mul (-Γ')
        have h2 : HasDerivAt (fun r ↦ -(K * Real.exp (-Γ' * ((r - τ) - 2 * τ)) / Γ'))
            (-(K * (Real.exp (-Γ' * ((s - τ) - 2 * τ)) * (-Γ')) / Γ')) s :=
          (((h1.exp).const_mul K).div_const Γ').neg
        refine h2.congr_deriv ?_
        dsimp [w]
        field_simp [hΓ'.ne']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hw_cont.comp (continuous_id.sub continuous_const)).continuousOn.intervalIntegrable_of_Icc
          (by linarith))
      rw [hftc]
      dsimp [w]
      have he1 : Real.exp (-Γ' * (tStar - τ - 2 * τ)) =
          Real.exp (-Γ' * (tStar - 2 * τ)) * Real.exp (Γ' * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-Γ' * (tStar - τ - τ - 2 * τ)) =
          Real.exp (-Γ' * (tStar - 2 * τ)) * Real.exp (Γ' * τ) * Real.exp (Γ' * τ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [he1, he2]
      field_simp [hΓ'.ne']
      ring
    have hw_shift : w (tStar - τ) = w tStar * Real.exp (Γ' * τ) := by
      dsimp [w]
      have he : Real.exp (-Γ' * (tStar - τ - 2 * τ)) =
          Real.exp (-Γ' * (tStar - 2 * τ)) * Real.exp (Γ' * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he]
      ring
    have hexp_strict : (Real.exp (Γ' * τ) - 1) < (Γ' * τ) * Real.exp (Γ' * τ) :=
      exp_sub_one_lt_mul_exp (mul_pos hΓ' hτ)
    have hcoeff_le : (α / τ) * (w tStar * Real.exp (Γ' * τ) * (Real.exp (Γ' * τ) - 1) / Γ') ≤
        α * Real.exp (2 * (Γ' * τ)) * w tStar := by
      have hnonneg : 0 ≤ α / (τ * Γ') * w tStar * Real.exp (Γ' * τ) := by positivity
      have h1 : α / (τ * Γ') * w tStar * Real.exp (Γ' * τ) * (Real.exp (Γ' * τ) - 1) ≤
          α / (τ * Γ') * w tStar * Real.exp (Γ' * τ) * ((Γ' * τ) * Real.exp (Γ' * τ)) :=
        mul_le_mul_of_nonneg_left hexp_strict.le hnonneg
      have h2 : α / (τ * Γ') * w tStar * Real.exp (Γ' * τ) * ((Γ' * τ) * Real.exp (Γ' * τ)) =
          α * Real.exp (2 * (Γ' * τ)) * w tStar := by
        rw [show (2 : ℝ) * (Γ' * τ) = Γ' * τ + Γ' * τ by ring, Real.exp_add]
        field_simp [hτ.ne', hΓ'.ne']
      calc
        (α / τ) * (w tStar * Real.exp (Γ' * τ) * (Real.exp (Γ' * τ) - 1) / Γ')
          = α / (τ * Γ') * w tStar * Real.exp (Γ' * τ) * (Real.exp (Γ' * τ) - 1) := by ring
        _ ≤ α * Real.exp (2 * (Γ' * τ)) * w tStar := h1.trans_eq h2
    have hu_shift : u (tStar - τ) ≤ w (tStar - τ) :=
      hu_le_w_all (tStar - τ) ⟨by linarith, by linarith⟩
    have hterm1 : (α / τ) * (∫ s in (tStar - τ)..tStar, u (s - τ)) ≤
        α * Real.exp (2 * (Γ' * τ)) * w tStar := by
      calc
        (α / τ) * (∫ s in (tStar - τ)..tStar, u (s - τ))
          ≤ (α / τ) * (∫ s in (tStar - τ)..tStar, w (s - τ)) :=
            mul_le_mul_of_nonneg_left hint_le (div_nonneg hα hτ.le)
        _ = (α / τ) * (w tStar * Real.exp (Γ' * τ) * (Real.exp (Γ' * τ) - 1) / Γ') := by
            rw [hint_w]
        _ ≤ α * Real.exp (2 * (Γ' * τ)) * w tStar := hcoeff_le
    have hterm2 : γ * u (tStar - τ) ≤ γ * (w tStar * Real.exp (Γ' * τ)) := by
      rw [← hw_shift]
      exact mul_le_mul_of_nonneg_left hu_shift hγ.le
    have hre : Real.exp (2 * (Γ' * τ)) = Real.exp (Γ' * τ) * Real.exp (Γ' * τ) := by
      rw [show (2 : ℝ) * (Γ' * τ) = Γ' * τ + Γ' * τ by ring, Real.exp_add]
    have hcomb : R tStar ≤
        (Real.exp (Γ' * τ) * (Real.exp (Γ' * τ) * α + γ) - η) * w tStar := by
      dsimp [R]
      rw [hu_tStar]
      calc
        (α / τ) * (∫ s in (tStar - τ)..tStar, u (s - τ)) + γ * u (tStar - τ) - η * w tStar
          ≤ α * Real.exp (2 * (Γ' * τ)) * w tStar + γ * (w tStar * Real.exp (Γ' * τ)) -
              η * w tStar := by linarith
        _ = (Real.exp (Γ' * τ) * (Real.exp (Γ' * τ) * α + γ) - η) * w tStar := by
              rw [hre]; ring
    have hstrict : (Real.exp (Γ' * τ) * (Real.exp (Γ' * τ) * α + γ) - η) * w tStar <
        -Γ' * w tStar := by
      have hdiff : Real.exp (Γ' * τ) * (Real.exp (Γ' * τ) * α + γ) - η < -Γ' := by
        rw [distHalanayCharFun_def] at hchar
        linarith
      exact mul_lt_mul_of_pos_right hdiff hw_tStar_pos
    exact hcomb.trans_lt hstrict
  have hR_cont : ContinuousOn R (Set.Icc (2 * τ) tStar) := by
    have hcomp_t : ContinuousOn (fun t ↦ u (t - τ)) (Set.Icc (2 * τ) tStar) :=
      hu_cont.comp (continuousOn_id.sub continuousOn_const) fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2, htStar_le]⟩
    have hcomp_u : ContinuousOn u (Set.Icc (2 * τ) tStar) :=
      hu_cont.mono fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans htStar_le⟩
    have hint_cont : ContinuousOn (fun t ↦ ∫ s in (t - τ)..t, u (s - τ))
        (Set.Icc (2 * τ) tStar) := by
      have hg_cont : ContinuousOn (fun s ↦ u (s - τ)) (Set.Icc τ tStar) :=
        hu_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2, htStar_le]⟩
      have hInt : IntervalIntegrable (fun s ↦ u (s - τ)) volume τ tStar :=
        hg_cont.intervalIntegrable_of_Icc (by linarith [htStar_gt])
      have hF_cont : ContinuousOn (fun r ↦ ∫ s in τ..r, u (s - τ)) (Set.Icc τ tStar) := by
        have h1 := (hInt.absolutelyContinuousOnInterval_intervalIntegral
          (left_mem_uIcc)).continuousOn
        rwa [uIcc_of_le (by linarith [htStar_gt])] at h1
      have heq : EqOn (fun t ↦ ∫ s in (t - τ)..t, u (s - τ))
          (fun t ↦ (∫ s in τ..t, u (s - τ)) - ∫ s in τ..(t - τ), u (s - τ))
          (Set.Icc (2 * τ) tStar) := by
        intro t ht
        have hsub : uIcc τ t ⊆ uIcc τ tStar := by
          rw [uIcc_of_le (by linarith [ht.1]), uIcc_of_le (by linarith [htStar_gt])]
          exact Icc_subset_Icc_right ht.2
        have h1 := hInt.mono_set hsub
        have hsub2 : uIcc (t - τ) t ⊆ uIcc τ t := by
          rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith [ht.1])]
          exact Icc_subset_Icc_left (by linarith [ht.1])
        have hsub3 : uIcc τ (t - τ) ⊆ uIcc τ t := by
          rw [uIcc_of_le (by linarith [ht.1]), uIcc_of_le (by linarith [ht.1])]
          exact Icc_subset_Icc_right (by linarith)
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (h1.mono_set hsub3) (h1.mono_set hsub2)]
      refine ContinuousOn.congr ?_ heq
      exact (hF_cont.mono (Icc_subset_Icc_left (by linarith))).sub
        (hF_cont.comp (continuousOn_id.sub continuousOn_const) fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact ((continuousOn_const.mul hint_cont).add (continuousOn_const.mul hcomp_t)).sub
      (continuousOn_const.mul hcomp_u)
  have hev_lt : ∀ᶠ t in 𝓝[Set.Icc (2 * τ) tStar] tStar, R t < -Γ' * w t := by
    have hc : ContinuousWithinAt (fun t ↦ R t - (-Γ' * w t)) (Set.Icc (2 * τ) tStar) tStar :=
      (hR_cont tStar ⟨htStar_gt.le, le_rfl⟩).sub
        (continuous_const.mul hw_cont).continuousAt.continuousWithinAt
    exact (hc.eventually (gt_mem_nhds (sub_neg.mpr hR_tStar_lt))).mono fun t ht ↦ sub_neg.mp ht
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev_lt
  let t₁ : ℝ := max (2 * τ) (tStar - δ / 2)
  have ht₁_ge : 2 * τ ≤ t₁ := le_max_left _ _
  have ht₁_lt : t₁ < tStar := max_lt htStar_gt (by linarith)
  have hIcc_sub : Set.Icc t₁ tStar ⊆ Set.Icc (2 * τ) T :=
    Icc_subset_Icc ht₁_ge htStar_le
  have hR_le_on : ∀ t ∈ Set.Icc t₁ tStar, R t ≤ -Γ' * w t := by
    intro t ht
    have ht_ball : t ∈ Metric.ball tStar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr ht.2)]
      have : tStar - δ / 2 ≤ t := (le_max_right _ _).trans ht.1
      linarith
    exact (hball ⟨ht_ball, ⟨ht₁_ge.trans ht.1, ht.2⟩⟩).le
  have hu_ac_sub : AbsolutelyContinuousOnInterval u t₁ tStar := by
    refine hu_ac.mono ?_
    rw [uIcc_of_le ht₁_lt.le, uIcc_of_le hT]
    exact hIcc_sub
  have hw_deriv : ∀ t ∈ Set.uIcc t₁ tStar, HasDerivAt w (-Γ' * w t) t := by
    intro t _
    have h1 : HasDerivAt (fun s ↦ -Γ' * (s - 2 * τ)) (-Γ') t := by
      simpa using ((hasDerivAt_id t).sub_const (2 * τ)).const_mul (-Γ')
    exact ((h1.exp).const_mul K).congr_deriv (by dsimp [w]; ring)
  have hw_int : IntervalIntegrable (fun t ↦ -Γ' * w t) volume t₁ tStar :=
    (continuous_const.mul hw_cont).intervalIntegrable t₁ tStar
  have hR_int : IntervalIntegrable R volume t₁ tStar :=
    (hR_cont.mono (Icc_subset_Icc_left ht₁_ge)).intervalIntegrable_of_Icc ht₁_lt.le
  have hae_le : ∀ᵐ t ∂volume.restrict (Set.Icc t₁ tStar), deriv u t ≤ R t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hae_all : ∀ᵐ t ∂volume, t ∈ Set.Ioo (2 * τ) T → deriv u t ≤ R t :=
      (ae_restrict_iff' measurableSet_Ioo).mp hu_ineq
    have hne_start : ∀ᵐ t ∂volume, t ≠ t₁ := compl_mem_ae_iff.mpr (measure_singleton t₁)
    have hne_end : ∀ᵐ t ∂volume, t ≠ tStar := compl_mem_ae_iff.mpr (measure_singleton tStar)
    filter_upwards [hae_all, hne_start, hne_end] with t hdu hne1 hne2 ht_icc
    have ht_gt : t₁ < t := lt_of_le_of_ne ht_icc.1 hne1.symm
    have ht_lt : t < tStar := lt_of_le_of_ne ht_icc.2 hne2
    exact hdu ⟨lt_of_le_of_lt ht₁_ge ht_gt, ht_lt.trans_le htStar_le⟩
  have hint_du_le : ∫ t in t₁..tStar, deriv u t ≤ ∫ t in t₁..tStar, R t :=
    intervalIntegral.integral_mono_ae_restrict ht₁_lt.le
      hu_ac_sub.intervalIntegrable_deriv hR_int hae_le
  have hu_t₁ : u t₁ ≤ w t₁ := hu_le_w_tail t₁ ⟨ht₁_ge, ht₁_lt⟩
  have hStrictPos : 0 < ∫ t in t₁..tStar, (-Γ' * w t - R t) := by
    refine intervalIntegral.integral_pos ht₁_lt
      ((continuous_const.mul hw_cont).continuousOn.sub
        (hR_cont.mono (Icc_subset_Icc_left ht₁_ge)))
      (fun t ht ↦ sub_nonneg.mpr (hR_le_on t (Ioc_subset_Icc_self ht)))
      ⟨tStar, right_mem_Icc.mpr ht₁_lt.le, sub_pos.mpr hR_tStar_lt⟩
  have hR_le_int : ∫ t in t₁..tStar, R t < ∫ t in t₁..tStar, (-Γ' * w t) := by
    rw [intervalIntegral.integral_sub hw_int hR_int] at hStrictPos
    linarith
  have hu_strict : u tStar - u t₁ < w tStar - w t₁ := by
    rw [← hu_ac_sub.integral_deriv_eq_sub,
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt hw_deriv hw_int]
    exact lt_of_le_of_lt hint_du_le hR_le_int
  linarith

/-- **Finite-horizon distributed-delay Halanay inequality (`\label{prop:Halanay}` on `[0, T]`)**:
under `0 < τ`, `0 ≤ α`, `0 < γ`, `α + γ < η`, if `u` is continuous on `[0, T]`, bounded by
`M ≥ 0` on `[0, 2τ]`, locally absolutely continuous on `[2τ, T]`, and satisfies `\eqref{eq:Halanay}`
almost everywhere on `(2τ, T)`, then `u t ≤ M * exp (-Γ * (t - 2τ))` for all `t ∈ [2τ, T]`, where
`Γ = distHalanayRate τ α γ η`. -/
theorem halanay_distributed_Icc {u : ℝ → ℝ} {T τ α γ η M : ℝ}
    (hτ : 0 < τ) (hα : 0 ≤ α) (hγ : 0 < γ) (hcond : α + γ < η)
    (hT : 2 * τ ≤ T) (hM : 0 ≤ M)
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hu_init : ∀ s ∈ Set.Icc 0 (2 * τ), u s ≤ M)
    (hu_ac : AbsolutelyContinuousOnInterval u (2 * τ) T)
    (hu_ineq : ∀ᵐ t ∂volume.restrict (Set.Ioo (2 * τ) T), deriv u t ≤
      (α / τ) * (∫ s in (t - τ)..t, u (s - τ)) + γ * u (t - τ) - η * u t) :
    ∀ t ∈ Set.Icc (2 * τ) T, u t ≤ M * Real.exp (-distHalanayRate τ α γ η * (t - 2 * τ)) := by
  let Γ := distHalanayRate τ α γ η
  have hΓ_pos : 0 < Γ := distHalanayRate_pos hτ.le hα hγ hcond
  have hΓ_eq : distHalanayCharFun τ α γ Γ = η :=
    distHalanayCharFun_distHalanayRate hτ.le hα hγ hcond
  have hmono := strictMono_distHalanayCharFun hτ.le hα hγ.le
  have hsub : ∀ Γ' ∈ Set.Ioo (0 : ℝ) Γ, ∀ t ∈ Set.Icc (2 * τ) T,
      u t ≤ M * Real.exp (-Γ' * (t - 2 * τ)) := by
    intro Γ' ⟨hΓ'0, hΓ'lt⟩ t ht
    have hchar : distHalanayCharFun τ α γ Γ' < η := hΓ_eq ▸ hmono hΓ'lt
    have hdiv : u t / Real.exp (-Γ' * (t - 2 * τ)) ≤ M := le_of_forall_pos_le_add fun ε hε ↦
      (div_le_iff₀ (Real.exp_pos _)).mpr
        (halanay_strict_barrier hτ hα hγ hΓ'0 hchar hT hM hε hu_cont hu_init hu_ac hu_ineq t ht)
    exact (div_le_iff₀ (Real.exp_pos _)).mp hdiv
  intro t ht
  have htend : Tendsto (fun Γ' : ℝ ↦ M * Real.exp (-Γ' * (t - 2 * τ))) (𝓝[<] Γ)
      (𝓝 (M * Real.exp (-Γ * (t - 2 * τ)))) :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_neg.mul continuous_const))).tendsto
      Γ).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend <| by
    filter_upwards [Ioo_mem_nhdsLT hΓ_pos] with Γ' hΓ'
    exact hsub Γ' hΓ' t ht

/-- **Global distributed-delay Halanay inequality**:
under `0 < τ`, `0 ≤ α`, `0 < γ`, `α + γ < η`, if `u : ℝ → ℝ` is continuous on `[0, ∞)`,
locally absolutely continuous on `[2τ, ∞)`, and satisfies `\eqref{eq:Halanay}` almost everywhere on
`(2τ, ∞)`, then for all `t ≥ 2τ`,
`u t ≤ sSup (u '' Set.Icc 0 (2 * τ)) * exp (-distHalanayRate τ α γ η * (t - 2τ))`. -/
theorem halanay_distributed {u : ℝ → ℝ} {τ α γ η : ℝ}
    (hτ : 0 < τ) (hα : 0 ≤ α) (hγ : 0 < γ) (hcond : α + γ < η)
    (hu_nonneg : ∀ t ≥ 0, 0 ≤ u t)
    (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_ac : ODE.IsLocallyACOnIci u (2 * τ))
    (hu_ineq : ∀ᵐ t ∂volume.restrict (Set.Ioi (2 * τ)), deriv u t ≤
      (α / τ) * (∫ s in (t - τ)..t, u (s - τ)) + γ * u (t - τ) - η * u t) :
    ∀ t ≥ 2 * τ,
      u t ≤ sSup (u '' Set.Icc 0 (2 * τ)) * Real.exp (-distHalanayRate τ α γ η * (t - 2 * τ)) := by
  let M : ℝ := sSup (u '' Set.Icc 0 (2 * τ))
  have hcomp : IsCompact (u '' Set.Icc 0 (2 * τ)) :=
    isCompact_Icc.image_of_continuousOn (hu_cont.mono fun _ h ↦ h.1)
  have hu_init : ∀ s ∈ Set.Icc 0 (2 * τ), u s ≤ M := fun s hs ↦
    le_csSup hcomp.bddAbove (⟨s, hs, rfl⟩ : u s ∈ u '' Set.Icc 0 (2 * τ))
  have hM : 0 ≤ M := (hu_nonneg 0 le_rfl).trans (hu_init 0 ⟨le_rfl, by linarith⟩)
  intro t ht
  have hT : 2 * τ ≤ t := ht
  have hae_T : ∀ᵐ r ∂volume.restrict (Set.Ioo (2 * τ) t), deriv u r ≤
      (α / τ) * (∫ s in (r - τ)..r, u (s - τ)) + γ * u (r - τ) - η * u r :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hu_ineq
  exact halanay_distributed_Icc hτ hα hγ hcond hT hM
    (hu_cont.mono fun _ h ↦ h.1) hu_init (hu_ac le_rfl hT) hae_T t ⟨ht, le_rfl⟩

end DistributedHalanay

/-! ### 3. Counterexample to Literal `\label{prop:Halanay}` Without Local AC -/

section Counterexample

private noncomputable def halanayCantorCounterexample (t : ℝ) : ℝ :=
  if t ≤ 2 then 1
  else if t ≤ 2 + (1 / 100 : ℝ) then
    1 + 4 * TauCeti.cantorFunction (100 * (t - 2)) - 50 * (t - 2)
  else
    (9 / 2 : ℝ) * Real.exp (-(t - (2 + (1 / 100 : ℝ))))

private lemma halanayCantorCounterexample_of_le {t : ℝ} (ht : t ≤ 2) :
    halanayCantorCounterexample t = 1 := by
  dsimp [halanayCantorCounterexample]
  split_ifs <;> rfl

private lemma halanayCantorCounterexample_of_Ioc {t : ℝ} (ht1 : 2 < t)
    (ht2 : t ≤ 2 + (1 / 100 : ℝ)) :
    halanayCantorCounterexample t =
      1 + 4 * TauCeti.cantorFunction (100 * (t - 2)) - 50 * (t - 2) := by
  dsimp [halanayCantorCounterexample]
  split_ifs <;> linarith

private lemma halanayCantorCounterexample_of_gt {t : ℝ} (ht : 2 + (1 / 100 : ℝ) < t) :
    halanayCantorCounterexample t =
      (9 / 2 : ℝ) * Real.exp (-(t - (2 + (1 / 100 : ℝ)))) := by
  dsimp [halanayCantorCounterexample]
  split_ifs <;> linarith

private lemma continuous_halanayCantorCounterexample :
    Continuous halanayCantorCounterexample := by
  have hg : Continuous
      (fun t : ℝ ↦ 1 + 4 * TauCeti.cantorFunction (100 * (t - 2)) - 50 * (t - 2)) :=
    (continuous_const.add (continuous_const.mul (TauCeti.continuous_cantorFunction.comp
      (continuous_const.mul (continuous_id.sub continuous_const))))).sub
        (continuous_const.mul (continuous_id.sub continuous_const))
  have hh : Continuous (fun t : ℝ ↦ (9 / 2 : ℝ) * Real.exp (-(t - (2 + (1 / 100 : ℝ))))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg)
  have h2 : Continuous (fun t : ℝ ↦
      if t ≤ 2 + (1 / 100 : ℝ) then
        1 + 4 * TauCeti.cantorFunction (100 * (t - 2)) - 50 * (t - 2)
      else (9 / 2 : ℝ) * Real.exp (-(t - (2 + (1 / 100 : ℝ))))) := by
    refine Continuous.if_le hg hh continuous_id continuous_const fun t ht ↦ ?_
    have hy : 100 * (t - 2) = 1 := by linarith
    rw [hy, TauCeti.cantorFunction_one]
    have hexp : -(t - (2 + (1 / 100 : ℝ))) = 0 := by linarith
    rw [hexp, Real.exp_zero]
    linarith
  change Continuous (fun t : ℝ ↦ if t ≤ 2 then 1 else
    if t ≤ 2 + (1 / 100 : ℝ) then
      1 + 4 * TauCeti.cantorFunction (100 * (t - 2)) - 50 * (t - 2)
    else (9 / 2 : ℝ) * Real.exp (-(t - (2 + (1 / 100 : ℝ)))))
  refine Continuous.if_le continuous_const h2 continuous_id continuous_const fun t ht ↦ ?_
  have hle : t ≤ 2 + (1 / 100 : ℝ) := by linarith
  simp only [hle, ↓reduceIte]
  have hy : 100 * (t - 2) = 0 := by linarith
  rw [hy, TauCeti.cantorFunction_zero]
  linarith

private lemma halanayCantorCounterexample_pos (t : ℝ) :
    0 < halanayCantorCounterexample t := by
  dsimp [halanayCantorCounterexample]
  split_ifs with h1 h2
  · norm_num
  · have hc0 := TauCeti.cantorFunction_nonneg (100 * (t - 2))
    linarith
  · positivity

private lemma halanayCantorCounterexample_le_five_of_Ioc {t : ℝ} (ht1 : 2 < t)
    (ht2 : t ≤ 2 + (1 / 100 : ℝ)) : halanayCantorCounterexample t ≤ 5 := by
  rw [halanayCantorCounterexample_of_Ioc ht1 ht2]
  have hc1 := TauCeti.cantorFunction_le_one (100 * (t - 2))
  linarith

private lemma ae_hasDerivAt_halanayCantorCounterexample :
    ∀ᵐ t ∂volume.restrict (Set.Ioi 2),
      HasDerivAt halanayCantorCounterexample
        (if t < 2 + (1 / 100 : ℝ) then -50
         else -((9 / 2 : ℝ) * Real.exp (-(t - (2 + (1 / 100 : ℝ)))))) t := by
  have hmap : QuasiMeasurePreserving (fun s : ℝ ↦ 100 * (s - 2)) volume volume := by
    have h1 : QuasiMeasurePreserving (fun x : ℝ ↦ (100 : ℝ) • x) volume volume :=
      Measure.quasiMeasurePreserving_smul (μ := volume) (by norm_num : (100 : ℝ) ≠ 0)
    have h2 : QuasiMeasurePreserving (fun s : ℝ ↦ s + (-2 : ℝ)) volume volume :=
      quasiMeasurePreserving_add_right volume (-2 : ℝ)
    simpa [Function.comp_def, smul_eq_mul, sub_eq_add_neg] using h1.comp h2
  have hae_c : ∀ᵐ t ∂volume, HasDerivAt TauCeti.cantorFunction 0 (100 * (t - 2)) :=
    hmap.ae TauCeti.ae_hasDerivAt_cantorFunction
  have hne : ∀ᵐ t ∂volume, t ≠ 2 + (1 / 100 : ℝ) :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hae_c, hne] with t hdc ht_ne ht2
  rcases lt_or_gt_of_ne ht_ne with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have hev : halanayCantorCounterexample =ᶠ[𝓝 t]
        fun s : ℝ ↦ 1 + 4 * TauCeti.cantorFunction (100 * (s - 2)) - 50 * (s - 2) := by
      have hmem : Set.Ioo 2 (2 + (1 / 100 : ℝ)) ∈ 𝓝 t := Ioo_mem_nhds ht2 hlt
      filter_upwards [hmem] with s hs
      exact halanayCantorCounterexample_of_Ioc hs.1 hs.2.le
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd_aff : HasDerivAt (fun s : ℝ ↦ 100 * (s - 2)) 100 t := by
      simpa using ((hasDerivAt_id t).sub_const 2).const_mul 100
    have hd_comp : HasDerivAt (fun s : ℝ ↦ TauCeti.cantorFunction (100 * (s - 2))) (0 * 100) t :=
      hdc.comp t hd_aff
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 50 * (s - 2)) 50 t := by
      simpa using ((hasDerivAt_id t).sub_const 2).const_mul 50
    have hd_all : HasDerivAt
        (fun s : ℝ ↦ 1 + 4 * TauCeti.cantorFunction (100 * (s - 2)) - 50 * (s - 2))
        (4 * (0 * 100) - 50) t :=
      ((hd_comp.const_mul 4).const_add 1).sub hd_lin
    exact hd_all.congr_deriv (by norm_num)
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    have hev : halanayCantorCounterexample =ᶠ[𝓝 t]
        fun s : ℝ ↦ (9 / 2 : ℝ) * Real.exp (-(s - (2 + (1 / 100 : ℝ)))) := by
      have hmem : Set.Ioi (2 + (1 / 100 : ℝ)) ∈ 𝓝 t := Ioi_mem_nhds hgt
      filter_upwards [hmem] with s hs
      exact halanayCantorCounterexample_of_gt hs
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd_aff : HasDerivAt (fun s : ℝ ↦ -(s - (2 + (1 / 100 : ℝ)))) (-1) t := by
      simpa [neg_sub] using ((hasDerivAt_id t).const_sub (2 + (1 / 100 : ℝ)))
    exact (hd_aff.exp.const_mul (9 / 2 : ℝ)).congr_deriv (by ring)

/-- **Counterexample to literal `\label{prop:Halanay}` without absolute continuity**:
with $\tau = 1$, $\alpha = 1/4$, $\gamma = 1/4$, $\eta = 1$ ($\alpha + \gamma = 1/2 < 1$), there
exists a continuous function $u : [0, \infty) \to \mathbb{R}$ differentiable almost everywhere on
$(2\tau, \infty)$ satisfying `\eqref{eq:Halanay}` almost everywhere on $(2\tau, \infty)$ (with
$u(t) > 0$ everywhere), yet $u(3) > \left(\max_{s \in [0, 2]} u(s)\right)
e^{-\Gamma(3 - 2)}$. -/
theorem halanay_without_AC_counterexample :
    ∃ u : ℝ → ℝ,
      ContinuousOn u (Set.Ici 0) ∧
      (∀ t ≥ 0, 0 < u t) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioi 2), DifferentiableAt ℝ u t) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioi 2), deriv u t ≤
        ((1 / 4 : ℝ) / 1) * (∫ s in (t - 1)..t, u (s - 1)) +
          (1 / 4 : ℝ) * u (t - 1) - 1 * u t) ∧
      sSup (u '' Set.Icc 0 2) * Real.exp (-distHalanayRate 1 (1 / 4) (1 / 4) 1 * (3 - 2)) <
        u 3 := by
  let u := halanayCantorCounterexample
  have hu_cont : Continuous u := continuous_halanayCantorCounterexample
  have hu_pos : ∀ t ≥ 0, 0 < u t := fun t _ ↦ halanayCantorCounterexample_pos t
  refine ⟨u, hu_cont.continuousOn, hu_pos, ?_, ?_, ?_⟩
  · filter_upwards [ae_hasDerivAt_halanayCantorCounterexample] with t hdt
    exact hdt.differentiableAt
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
      ae_hasDerivAt_halanayCantorCounterexample] with t hdt ht2
    have hdt' := hdt ht2
    rw [hdt'.deriv]
    have ht2' : 2 < t := ht2
    have hint_nonneg : 0 ≤ ∫ s in (t - 1)..t, u (s - 1) :=
      intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
        (hu_pos (s - 1) (by linarith [hs.1, ht2'])).le
    have hut1_pos : 0 < u (t - 1) := hu_pos (t - 1) (by linarith)
    split_ifs with hlt
    · have hu_le : u t ≤ 5 := halanayCantorCounterexample_le_five_of_Ioc ht2' hlt.le
      linarith
    · have hge : 2 + (1 / 100 : ℝ) ≤ t := not_lt.mp hlt
      have hut_eq : u t = (9 / 2 : ℝ) * Real.exp (-(t - (2 + (1 / 100 : ℝ)))) := by
        rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [show u (2 + (1 / 100 : ℝ)) = halanayCantorCounterexample (2 + (1 / 100 : ℝ)) from rfl,
            halanayCantorCounterexample_of_Ioc (by norm_num) le_rfl]
          have hy : 100 * (2 + (1 / 100 : ℝ) - 2) = 1 := by norm_num
          rw [hy, TauCeti.cantorFunction_one]
          norm_num
        · exact halanayCantorCounterexample_of_gt hgt
      rw [← hut_eq]
      linarith
  · have himg : u '' Set.Icc 0 2 = {1} := by
      ext y
      simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, ⟨_, ht2⟩, rfl⟩
        exact halanayCantorCounterexample_of_le ht2
      · rintro rfl
        exact ⟨0, ⟨le_rfl, by norm_num⟩, halanayCantorCounterexample_of_le (by norm_num)⟩
    rw [himg, csSup_singleton, one_mul]
    have hrate_pos : 0 < distHalanayRate 1 (1 / 4) (1 / 4) 1 :=
      distHalanayRate_pos zero_le_one (by norm_num) (by norm_num) (by norm_num)
    have hexp_lt_one : Real.exp (-distHalanayRate 1 (1 / 4) (1 / 4) 1 * (3 - 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    have hu3 : u 3 = (9 / 2 : ℝ) * Real.exp (-99 / 100) := by
      rw [show u 3 = halanayCantorCounterexample 3 from rfl,
        halanayCantorCounterexample_of_gt (by norm_num)]
      congr 1
      norm_num
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hexp_lb : (1 / 4 : ℝ) ≤ Real.exp (-99 / 100) := by
      have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
        have hmul : (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) :=
          mul_le_mul hexp_half hexp_half (by norm_num) (by positivity)
        rw [← Real.exp_add] at hmul
        norm_num at hmul ⊢
        exact hmul
      exact hsq.trans (Real.exp_le_exp.mpr (by norm_num))
    rw [hu3]
    linarith

/-- **Negation of literal `\label{prop:Halanay}` without local absolute continuity**: the
universally quantified distributed-delay Halanay inequality fails when `u` is only assumed
continuous on `[0, ∞)` and differentiable almost everywhere on `(2τ, ∞)`. -/
theorem not_literal_prop_Halanay :
    ¬ (∀ (τ α γ η : ℝ) (u : ℝ → ℝ),
      0 < τ → 0 < α → 0 < γ → 0 < η → α + γ < η →
      (∀ t ≥ 0, 0 ≤ u t) →
      ContinuousOn u (Set.Ici 0) →
      (∀ᵐ t ∂volume.restrict (Set.Ioi (2 * τ)), DifferentiableAt ℝ u t) →
      (∀ᵐ t ∂volume.restrict (Set.Ioi (2 * τ)), deriv u t ≤
        (α / τ) * (∫ s in (t - τ)..t, u (s - τ)) + γ * u (t - τ) - η * u t) →
      ∀ t ≥ 2 * τ,
        u t ≤ sSup (u '' Set.Icc 0 (2 * τ)) *
          Real.exp (-distHalanayRate τ α γ η * (t - 2 * τ))) := by
  intro h
  obtain ⟨u, hu_cont, hu_pos, hu_diff, hu_ineq, hu_gt⟩ := halanay_without_AC_counterexample
  have hle := h 1 (1 / 4) (1 / 4) 1 u (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun t ht ↦ (hu_pos t ht).le) hu_cont (by simpa using hu_diff)
    (by simpa using hu_ineq) 3 (by norm_num)
  norm_num at hle hu_gt
  linarith

end Counterexample

end Papers.arxiv_2604_18848
