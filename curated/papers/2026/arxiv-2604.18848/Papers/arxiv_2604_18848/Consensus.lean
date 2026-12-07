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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2604_18848.Auxiliary
public import Papers.arxiv_2604_18848.BlockOscillation
public import Papers.arxiv_2604_18848.Halanay
public import Papers.arxiv_2604_18848.ToyModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymptotic Consensus for Delayed Hegselmann--Krause Systems

Formalizes Section 3.3, Theorem 1.1, the
Section 1 remarks on nonmonotone influence functions, the linear Lambert-$W$ threshold, and
small-delay satisfiability, together with a non-degenerate concrete non-vacuity witness for
`arXiv:2604.18848v1` under standard Lean axioms (building on global existence and uniqueness on
`[-\tau, \infty)` proved in `Papers.arxiv_2604_18848.WellPosedness` via
`exists_firstOrderDelaySol` and `eqOn_firstOrderDelaySol`).

## Main declarations

* `consensus_of_firstOrderDelaySol`: Theorem 1.1, proving exponential decay of
  `Dynamics.configDiam x` at the
  Halanay characteristic rate `distHalanayRate` and asymptotic consensus
  `Dynamics.ConvergesToConsensus x` (with global well-posedness established in
  `Papers.arxiv_2604_18848.WellPosedness` via `exists_firstOrderDelaySol` and
  `eqOn_firstOrderDelaySol`).
* `Papers.arxiv_2604_18848.consensus_of_nonmonotone_influenceFn`: Section 1 rearrangement remark
  extending Theorem 1.1 to continuous positive influence functions bounded by `1` without
  monotonicity via `nonincRearrangement ψ`.
* `Papers.arxiv_2604_18848.consensus_linear_of_lambertW`: Section 1 specialization to the
  linear case `ψ = fun _ ↦ 1` below the Lambert-$W$ threshold
  `τ < (1 / 2) * (1 - Real.lambertW (Real.exp 1 / 2))`.
* `Papers.arxiv_2604_18848.exists_consensus_params_of_influenceFn`: Section 1 small-delay
  satisfiability of `\eqref{cond:beta}` and `\eqref{condition}` for any `IsInfluenceFn ψ`,
  `D ≥ 0`, and `β > 0`.
* `Papers.arxiv_2604_18848.consensus_nonvacuity`: non-degenerate two-agent witness in
  `EuclideanSpace ℝ (Fin 2)` with `0 < σ < τ`, `0 < Dynamics.windowDiam x0 τ 0`, and all
  hypotheses of Theorem 1.1 satisfied.

## Source correspondence

* `TransReactDelay_April_20_2026.tex`: Section 1 (`\label{thm:consensus}`, `\eqref{cond:beta}`,
  `\eqref{condition}`, well-posedness line 182 via `exists_firstOrderDelaySol` and
  `eqOn_firstOrderDelaySol` in `WellPosedness`, rearrangement remark lines 165--169, Lambert-$W$
  remark lines 229--243, small-delay satisfiability lines 244--246) and Section 3.3.

## Formalization notes

None (all results in this file hold as stated under the standing hypotheses `0 < σ ≤ τ`, `N ≥ 2`,
and `IsInfluenceFn ψ`, where `0 < σ` is required for well-definedness of
$K = \lceil 2\tau/\sigma \rceil$ and the continuity barrier in `\label{subsec:consensus}` uses
additive slack $M_0 + \delta$ so that the barrier remains strictly above $M_0$ when
$\mathcal{D}^0_x = 0$).
-/

public section

namespace Papers.arxiv_2604_18848

open Filter MeasureTheory PaperLib Set Topology

/-! ### 1. Basic Comparison Constant and Continuity Helpers -/

section Helpers

private lemma one_sub_one_add_mul_exp_neg_nonneg {u : ℝ} :
    0 ≤ 1 - (1 + u) * Real.exp (-u) := by
  have hle : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-u)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

private lemma calZSeq_nonneg {σ β τ : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) (K : ℕ) :
    0 ≤ calZSeq σ β τ K := by
  rw [calZSeq_def]
  have hZ1 : 0 ≤ ZSeq σ K := ZSeq_nonneg hσ K
  have hZ2 : 0 ≤ ZSeq σ (K - 1) := ZSeq_nonneg hσ (K - 1)
  have hexp : 0 ≤ 1 - (1 + 2 * τ) * Real.exp (-2 * τ) := by
    rw [show -2 * τ = -(2 * τ) by ring]
    exact one_sub_one_add_mul_exp_neg_nonneg
  nlinarith [mul_nonneg hZ2 hβ.le]

private lemma continuous_ZSeq (k : ℕ) : Continuous (fun σ : ℝ ↦ ZSeq σ k) := by
  induction k using Nat.twoStepInduction with
  | zero =>
      simp_rw [ZSeq_zero]
      exact continuous_const
  | one =>
      simp_rw [ZSeq_one]
      exact continuous_const.mul (continuous_const.add continuous_id)
  | more k ih0 ih1 =>
      simp_rw [ZSeq_succ_succ]
      exact (continuous_const.add continuous_id).mul ((continuous_const.mul ih1).sub ih0)

private lemma minCommRate_eq_minWeight {N : ℕ} [NeZero N] {E : Type*} [SeminormedAddCommGroup E]
    (ψ : ℝ → ℝ) (x : Fin N → ℝ → E) (σ τ t : ℝ) :
    minCommRate N ψ x σ τ t = minWeight (commRate N ψ x σ τ) t := by
  rw [minCommRate_def, minWeight_def]

end Helpers

/-! ### 2. Core Consensus Barrier Argument and Theorem 1.1 -/

section ConsensusMain

private theorem consensus_core
    {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ β : ℝ} {x dx : Fin N → ℝ → E}
    (hx : IsDelayedInteractionSol N a σ τ x dx)
    {Ψ : ℝ → ℝ} (hΨ_cont : ContinuousOn Ψ (Set.Ici 0))
    (ha_lower : ∀ (M t : ℝ), 0 ≤ t →
      (∀ i j : Fin N, ‖x i (t - σ) - x j (t - τ)‖ ≤ M) →
      (1 / ((N : ℝ) - 1)) * Ψ M ≤ minWeight a t)
    (hσ : 0 < σ) (hστ : σ ≤ τ) (hβ : 0 < β)
    (hβ_cond : 4 * τ ≤ β * (2 * Real.exp (-2 * τ) - 1))
    (hcond : 4 * τ + β * (1 - Real.exp (-2 * τ)) <
      Ψ ((1 + τ - σ + β⁻¹ * Real.exp (2 * τ)) *
        calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam x τ 0)) :
    Dynamics.ConvergesToConsensus x ∧
      ∀ t ≥ 2 * τ,
        Dynamics.configDiam x t ≤
          calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam x τ 0 *
            Real.exp (-distHalanayRate τ (4 * τ) (β * (1 - Real.exp (-2 * τ)))
              (Ψ ((1 + τ - σ + β⁻¹ * Real.exp (2 * τ)) *
                calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam x τ 0)) *
              (t - 2 * τ)) := by
  let K : ℕ := Nat.ceil (2 * τ / σ)
  have hτ : 0 < τ := hσ.trans_le hστ
  have hK : 2 * τ ≤ (K : ℝ) * σ := (div_le_iff₀ hσ).mp (Nat.le_ceil _)
  have hD0 : 0 ≤ Dynamics.windowDiam x τ 0 := Dynamics.windowDiam_nonneg x τ 0
  let M₀ : ℝ := calZSeq σ β τ K * Dynamics.windowDiam x τ 0
  have hM₀ : 0 ≤ M₀ := mul_nonneg (calZSeq_nonneg hσ.le hβ K) hD0
  let F : ℝ → ℝ := lkFunctional x β τ
  have hF_nonneg : ∀ t ≥ 0, 0 ≤ F t := fun t ht ↦
    (Dynamics.configDiam_nonneg x t).trans (hx.configDiam_le_lkFunctional hβ.le ht)
  have hF_cont : ContinuousOn F (Set.Ici 0) := (hx.locallyAC_lkFunctional β).continuousOn
  have hF_init : ∀ t ∈ Set.Icc 0 (2 * τ), F t ≤ M₀ := fun t ht ↦
    lkFunctional_le_calZSeq hN hx hσ hβ K hK ht
  let α : ℝ := 4 * τ
  let γ : ℝ := β * (1 - Real.exp (-2 * τ))
  have hα : 0 ≤ α := by positivity
  have hγ : 0 < γ := mul_pos hβ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hβτ : 2 * β * Real.exp (-2 * τ) - 4 * τ - β ≥ 0 := by linarith
  let c : ℝ := 1 + τ - σ + β⁻¹ * Real.exp (2 * τ)
  have hc : 0 < c := by
    have hpos : 0 < β⁻¹ * Real.exp (2 * τ) := mul_pos (inv_pos.mpr hβ) (Real.exp_pos _)
    dsimp [c]
    linarith
  have hcM₀_eq :
      c * M₀ =
        (1 + τ - σ + β⁻¹ * Real.exp (2 * τ)) * calZSeq σ β τ (Nat.ceil (2 * τ / σ)) *
          Dynamics.windowDiam x τ 0 := by
    dsimp [c, M₀, K]
    ring
  have hcond' : α + γ < Ψ (c * M₀) := by
    dsimp [α, γ]
    rw [hcM₀_eq]
    exact hcond
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h_delay_bound : ∀ {t M : ℝ}, 2 * τ < t → 0 ≤ M →
      (∀ s ∈ Set.Ico 0 t, F s ≤ M) →
      ∀ i j : Fin N, ‖x i (t - σ) - x j (t - τ)‖ ≤ c * M := by
    intro t M ht hM hFM i j
    rw [norm_sub_rev]
    have hsep := norm_sub_delayed_le hN hx hβ i j ht.le
    have hd1 : Dynamics.configDiam x (t - τ) ≤ M :=
      (hx.configDiam_le_lkFunctional hβ.le (by linarith)).trans
        (hFM (t - τ) ⟨by linarith, by linarith⟩)
    have hd3 : lkFunctional x β τ (t - σ) ≤ M := hFM (t - σ) ⟨by linarith, by linarith⟩
    have htτσ : t - τ ≤ t - σ := sub_le_sub_left hστ t
    have hint : ∫ s in (t - τ)..(t - σ), Dynamics.configDiam x (s - τ) ≤ (τ - σ) * M := by
      have hint_int := hx.intervalIntegrable_configDiam_sub (by linarith : 0 ≤ t - τ) htτσ
      calc
        ∫ s in (t - τ)..(t - σ), Dynamics.configDiam x (s - τ)
          ≤ ∫ _s in (t - τ)..(t - σ), M :=
            intervalIntegral.integral_mono_on htτσ hint_int intervalIntegrable_const fun s hs ↦
              (hx.configDiam_le_lkFunctional hβ.le (by linarith [hs.1])).trans
                (hFM (s - τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        _ = (τ - σ) * M := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            have hlen : (t - σ) - (t - τ) = τ - σ := by ring
            rw [hlen]
    have hinv_exp : 0 ≤ β⁻¹ * Real.exp (2 * τ) := by positivity
    calc
      ‖x j (t - τ) - x i (t - σ)‖
        ≤ Dynamics.configDiam x (t - τ) +
            (∫ s in (t - τ)..(t - σ), Dynamics.configDiam x (s - τ)) +
            β⁻¹ * Real.exp (2 * τ) * lkFunctional x β τ (t - σ) := hsep
      _ ≤ M + (τ - σ) * M + β⁻¹ * Real.exp (2 * τ) * M := by
          gcongr
      _ = c * M := by dsimp [c]; ring
  have h_barrier : ∀ {δ : ℝ}, 0 < δ → α + γ < Ψ (c * (M₀ + δ)) → ∀ t ≥ 0, F t ≤ M₀ + δ := by
    intro δ hδ hcond_δ
    let η_δ : ℝ := Ψ (c * (M₀ + δ))
    by_contra! hnot
    obtain ⟨t₀, ht₀0, ht₀_gt⟩ := hnot
    have ht₀_ge : 2 * τ ≤ t₀ := by
      by_contra! ht₀_lt
      have hle := hF_init t₀ ⟨ht₀0, ht₀_lt.le⟩
      linarith
    let S : Set ℝ := {t : ℝ | 2 * τ ≤ t ∧ M₀ + δ ≤ F t}
    have hS_ne : S.Nonempty := ⟨t₀, ht₀_ge, ht₀_gt.le⟩
    have hS_bdd : BddBelow S := ⟨2 * τ, fun _ ht ↦ ht.1⟩
    have hS_closed : IsClosed S := by
      change IsClosed (Set.Ici (2 * τ) ∩ F ⁻¹' Set.Ici (M₀ + δ))
      exact (hF_cont.mono (Set.Ici_subset_Ici.mpr (by linarith))).preimage_isClosed_of_isClosed
        isClosed_Ici isClosed_Ici
    let T : ℝ := sInf S
    have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hT_ge : 2 * τ ≤ T := hT_mem.1
    have hFT_ge : M₀ + δ ≤ F T := hT_mem.2
    have hT_gt : 2 * τ < T := by
      refine lt_of_le_of_ne hT_ge fun hEq ↦ ?_
      have h2τ := hF_init (2 * τ) ⟨by linarith, le_rfl⟩
      rw [← hEq] at hFT_ge
      linarith
    have hF_below_T : ∀ s ∈ Set.Ico 0 T, F s ≤ M₀ + δ := by
      intro s ⟨hs0, hsT⟩
      rcases le_or_gt s (2 * τ) with hs2τ | h2τs
      · exact (hF_init s ⟨hs0, hs2τ⟩).trans (by linarith)
      · by_contra! hgt
        exact not_le_of_gt hsT (csInf_le hS_bdd ⟨h2τs.le, hgt.le⟩)
    have hae_deriv : ∀ᵐ t ∂volume.restrict (Set.Ioo (2 * τ) T), deriv F t ≤
        (α / τ) * (∫ s in (t - τ)..t, F (s - τ)) + γ * F (t - τ) - η_δ * F t := by
      have hlem := ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioi_self : Set.Ioo (2 * τ) T ⊆ Set.Ioi (2 * τ))
        (ae_deriv_lkFunctional_le hN hx hβ hβτ)
      rw [ae_restrict_iff' measurableSet_Ioo] at hlem ⊢
      filter_upwards [hlem] with t ht ht_mem
      have ht_res := ht ht_mem
      have hpair : ∀ i j : Fin N, ‖x i (t - σ) - x j (t - τ)‖ ≤ c * (M₀ + δ) :=
        h_delay_bound ht_mem.1 (by linarith) fun s hs ↦ hF_below_T s ⟨hs.1, hs.2.trans ht_mem.2⟩
      have hamin := ha_lower (c * (M₀ + δ)) t (by linarith [ht_mem.1]) hpair
      have hN_min : η_δ ≤ ((N : ℝ) - 1) * minWeight a t := by
        have hmul := mul_le_mul_of_nonneg_left hamin hN1_pos.le
        have hcancel : ((N : ℝ) - 1) * (1 / ((N : ℝ) - 1) * η_δ) = η_δ := by
          field_simp [hN1_pos.ne']
        linarith
      have hFt : 0 ≤ F t := hF_nonneg t (by linarith [ht_mem.1])
      have h_coeff : -(((N : ℝ) - 1) * minWeight a t) * F t ≤ -η_δ * F t :=
        mul_le_mul_of_nonneg_right (neg_le_neg hN_min) hFt
      have hα_div : α / τ = 4 := by dsimp [α]; field_simp [hτ.ne']
      rw [hα_div]
      change deriv F t ≤ 4 * (∫ s in (t - τ)..t, F (s - τ)) -
        ((N : ℝ) - 1) * minWeight a t * F t + γ * F (t - τ) at ht_res
      linarith
    have hdec := halanay_distributed_Icc hτ hα hγ hcond_δ hT_ge hM₀
      (hF_cont.mono fun _ hs ↦ hs.1) hF_init ((hx.locallyAC_lkFunctional β) (by linarith) hT_ge)
      hae_deriv T ⟨hT_ge, le_rfl⟩
    have hexp_le : Real.exp (-distHalanayRate τ α γ η_δ * (T - 2 * τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (distHalanayRate_pos hτ.le hα hγ hcond_δ).le) (sub_nonneg.mpr hT_ge))
    have hFT_le : F T ≤ M₀ := hdec.trans (mul_le_of_le_one_right hM₀ hexp_le)
    linarith
  have hF_le_M₀ : ∀ t ≥ 0, F t ≤ M₀ := by
    have hcM₀ : 0 ≤ c * M₀ := mul_nonneg hc.le hM₀
    have hcwa : ContinuousWithinAt Ψ (Set.Ici 0) (c * M₀) := hΨ_cont (c * M₀) hcM₀
    obtain ⟨ε_u, hε_u_pos, hball⟩ :=
      Metric.continuousWithinAt_iff.mp hcwa (Ψ (c * M₀) - (α + γ)) (sub_pos.mpr hcond')
    let δ₀ : ℝ := ε_u / (2 * c)
    have hδ₀ : 0 < δ₀ := div_pos hε_u_pos (by linarith)
    have h_small : ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → α + γ < Ψ (c * (M₀ + δ)) := by
      intro δ hδ hδ_le
      have hu_mem : c * (M₀ + δ) ∈ Set.Ici 0 := mul_nonneg hc.le (by linarith)
      have hu_dist : dist (c * (M₀ + δ)) (c * M₀) < ε_u := by
        rw [Real.dist_eq, show c * (M₀ + δ) - c * M₀ = c * δ by ring,
          abs_of_pos (mul_pos hc hδ)]
        have h1 : c * δ ≤ c * δ₀ := mul_le_mul_of_nonneg_left hδ_le hc.le
        have h2 : c * δ₀ = ε_u / 2 := by dsimp [δ₀]; field_simp [hc.ne']
        linarith
      have hΨ_dist := hball hu_mem hu_dist
      rw [Real.dist_eq] at hΨ_dist
      linarith [(abs_lt.mp hΨ_dist).1]
    intro t ht
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmin_pos : 0 < min δ₀ ε := lt_min hδ₀ hε
    exact (h_barrier hmin_pos (h_small hmin_pos (min_le_left _ _)) t ht).trans
      (by linarith [min_le_right δ₀ ε])
  let η₀ : ℝ := Ψ (c * M₀)
  have hη₀_eq :
      η₀ =
        Ψ ((1 + τ - σ + β⁻¹ * Real.exp (2 * τ)) * calZSeq σ β τ (Nat.ceil (2 * τ / σ)) *
          Dynamics.windowDiam x τ 0) := by
    dsimp [η₀]
    rw [hcM₀_eq]
  have hae_global : ∀ᵐ t ∂volume.restrict (Set.Ioi (2 * τ)), deriv F t ≤
      (α / τ) * (∫ s in (t - τ)..t, F (s - τ)) + γ * F (t - τ) - η₀ * F t := by
    have hlem := ae_deriv_lkFunctional_le hN hx hβ hβτ
    rw [ae_restrict_iff' measurableSet_Ioi] at hlem ⊢
    filter_upwards [hlem] with t ht ht2τ
    have ht_res := ht ht2τ
    have hpair : ∀ i j : Fin N, ‖x i (t - σ) - x j (t - τ)‖ ≤ c * M₀ :=
      h_delay_bound ht2τ hM₀ fun s hs ↦ hF_le_M₀ s hs.1
    have hamin := ha_lower (c * M₀) t (by linarith [show 2 * τ < t from ht2τ]) hpair
    have hN_min : η₀ ≤ ((N : ℝ) - 1) * minWeight a t := by
      have hmul := mul_le_mul_of_nonneg_left hamin hN1_pos.le
      have hcancel : ((N : ℝ) - 1) * (1 / ((N : ℝ) - 1) * η₀) = η₀ := by
        field_simp [hN1_pos.ne']
      linarith
    have hFt : 0 ≤ F t := hF_nonneg t (by linarith [show 2 * τ < t from ht2τ])
    have h_coeff : -(((N : ℝ) - 1) * minWeight a t) * F t ≤ -η₀ * F t :=
      mul_le_mul_of_nonneg_right (neg_le_neg hN_min) hFt
    have hα_div : α / τ = 4 := by dsimp [α]; field_simp [hτ.ne']
    rw [hα_div]
    change deriv F t ≤ 4 * (∫ s in (t - τ)..t, F (s - τ)) -
      ((N : ℝ) - 1) * minWeight a t * F t + γ * F (t - τ) at ht_res
    linarith
  have hglobal := halanay_distributed hτ hα hγ hcond' hF_nonneg hF_cont
    ((hx.locallyAC_lkFunctional β).mono (by linarith)) hae_global
  have hsSup_le : sSup (F '' Set.Icc 0 (2 * τ)) ≤ M₀ := by
    refine csSup_le ⟨F 0, 0, ⟨le_rfl, by linarith⟩, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hF_init s hs
  have hexp_bound : ∀ t ≥ 2 * τ,
      Dynamics.configDiam x t ≤ M₀ * Real.exp (-distHalanayRate τ α γ η₀ * (t - 2 * τ)) := by
    intro t ht
    have h1 := hx.configDiam_le_lkFunctional hβ.le (by linarith)
    have h2 := hglobal t ht
    have h3 : sSup (F '' Set.Icc 0 (2 * τ)) * Real.exp (-distHalanayRate τ α γ η₀ * (t - 2 * τ)) ≤
        M₀ * Real.exp (-distHalanayRate τ α γ η₀ * (t - 2 * τ)) :=
      mul_le_mul_of_nonneg_right hsSup_le (Real.exp_pos _).le
    exact h1.trans (h2.trans h3)
  have hconv := Dynamics.convergesToConsensus_of_le_mul_exp
    (distHalanayRate_pos hτ.le hα hγ hcond') hexp_bound
  refine ⟨hconv, fun t ht ↦ ?_⟩
  rw [← hη₀_eq]
  exact hexp_bound t ht

/-- Global asymptotic consensus for delayed Hegselmann--Krause systems: under
$0 < \sigma \le \tau$, $\beta > 0$ satisfying `4 * τ ≤ β * (2 * Real.exp (-2 * τ) - 1)`, and
the small-delay influence threshold, any global solution `IsFirstOrderDelaySol N ψ σ τ x0 x`
converges exponentially to global consensus at the Halanay characteristic rate
`distHalanayRate`. -/
theorem consensus_of_firstOrderDelaySol
    {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ) {σ τ β : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ) (hβ : 0 < β)
    (hβ_cond : 4 * τ ≤ β * (2 * Real.exp (-2 * τ) - 1))
    {x0 x : Fin N → ℝ → E} (hx : IsFirstOrderDelaySol N ψ σ τ x0 x)
    (hcond : 4 * τ + β * (1 - Real.exp (-2 * τ)) <
      ψ ((1 + τ - σ + β⁻¹ * Real.exp (2 * τ)) *
        calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam x0 τ 0)) :
    Dynamics.ConvergesToConsensus x ∧
      ∀ t ≥ 2 * τ,
        Dynamics.configDiam x t ≤
          calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam x0 τ 0 *
            Real.exp (-distHalanayRate τ (4 * τ) (β * (1 - Real.exp (-2 * τ)))
              (ψ ((1 + τ - σ + β⁻¹ * Real.exp (2 * τ)) *
                calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam x0 τ 0)) *
              (t - 2 * τ)) := by
  have hwd : Dynamics.windowDiam x τ 0 = Dynamics.windowDiam x0 τ 0 :=
    windowDiam_zero_eq_of_eqOn fun i _ ht ↦ hx.eqOn_init i ht
  rw [← hwd]
  refine consensus_core hN (hx.toDelayedInteractionSol hN hψ) hψ.continuousOn
    (fun M t _ hpair ↦ ?_) hσ hστ hβ hβ_cond (hwd ▸ hcond)
  rw [← minCommRate_eq_minWeight ψ x σ τ t]
  exact le_minCommRate_of_bound hN hψ hpair

end ConsensusMain

/-! ### 3. Section 1 Remarks: Nonmonotone Influence, Lambert-W Threshold, and Satisfiability -/

section Remarks

private lemma continuousOn_sum_finset {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E) (S : Set ℝ) (hf : ∀ j ∈ s, ContinuousOn (f j) S) :
    ContinuousOn (fun t ↦ ∑ j ∈ s, f j t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      have h1 : ContinuousOn (f a) S := hf a (Finset.mem_insert_self a s)
      have h2 : ContinuousOn (fun t ↦ ∑ j ∈ s, f j t) S :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simp_rw [Finset.sum_insert ha]
      exact h1.add h2

private lemma isDelayedInteractionSol_of_nonmonotone
    {N : ℕ} (hN : 2 ≤ N) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0))
    (hpos : ∀ u ≥ 0, 0 < ψ u) (hle : ∀ u ≥ 0, ψ u ≤ 1)
    {σ τ : ℝ} {x0 x : Fin N → ℝ → E} (hx : IsFirstOrderDelaySol N ψ σ τ x0 x) :
    IsDelayedInteractionSol N (commRate N ψ x σ τ) σ τ x
      (fun i t ↦ ∑ j ∈ Finset.univ.erase i,
        commRate N ψ x σ τ i j t • (x j (t - τ) - x i (t - σ))) := by
  rw [isFirstOrderDelaySol_iff] at hx
  rcases hx with ⟨hσ, hστ, _, hx_cont, _, hx_deriv⟩
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have ha_cont : ∀ i j, ContinuousOn (commRate N ψ x σ τ i j) (Set.Ici 0) := by
    intro i j
    have hdiff_cont : ContinuousOn (fun t : ℝ ↦ x i (t - σ) - x j (t - τ)) (Set.Ici 0) :=
      ((hx_cont i).comp ((continuous_id.sub continuous_const).continuousOn)
        fun t ht ↦ show -τ ≤ t - σ by linarith [show 0 ≤ t from ht]).sub
        ((hx_cont j).comp ((continuous_id.sub continuous_const).continuousOn)
          fun t ht ↦ show -τ ≤ t - τ by linarith [show 0 ≤ t from ht])
    have hcomm_eq : commRate N ψ x σ τ i j =
        fun t ↦ (1 / ((N : ℝ) - 1)) * ψ ‖x i (t - σ) - x j (t - τ)‖ := by
      ext t; exact commRate_def N ψ x σ τ i j t
    rw [hcomm_eq]
    exact continuousOn_const.mul (hcont.comp hdiff_cont.norm fun t _ ↦ norm_nonneg _)
  rw [isDelayedInteractionSol_iff]
  refine ⟨hσ, hστ, hx_cont, ?_, ?_, hx_deriv, fun _ _ _ ↦ rfl⟩
  · intro i
    refine continuousOn_sum_finset _ _ _ fun j _ ↦ (ha_cont i j).smul ?_
    refine ((hx_cont j).comp ((continuous_id.sub continuous_const).continuousOn)
      fun t ht ↦ ?_).sub
      ((hx_cont i).comp ((continuous_id.sub continuous_const).continuousOn)
        fun t ht ↦ ?_)
    · exact show -τ ≤ t - τ by linarith [show 0 ≤ t from ht]
    · exact show -τ ≤ t - σ by linarith [show 0 ≤ t from ht]
  · intro i j t _
    rw [commRate_def]
    constructor
    · exact mul_nonneg (one_div_pos.mpr hN1_pos).le (hpos _ (norm_nonneg _)).le
    · simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hle _ (norm_nonneg _)) (one_div_pos.mpr hN1_pos).le

/-- Nonmonotone-influence consensus theorem: exponential convergence to global consensus remains
valid without monotonicity of `ψ` provided the smallness threshold holds for its nonincreasing
rearrangement `nonincRearrangement ψ`. -/
theorem consensus_of_nonmonotone_influenceFn
    {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0))
    (hpos : ∀ u ≥ 0, 0 < ψ u) (hle : ∀ u ≥ 0, ψ u ≤ 1)
    {σ τ β : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ) (hβ : 0 < β)
    (hβ_cond : 4 * τ ≤ β * (2 * Real.exp (-2 * τ) - 1))
    {x0 x : Fin N → ℝ → E} (hx : IsFirstOrderDelaySol N ψ σ τ x0 x)
    (hcond : 4 * τ + β * (1 - Real.exp (-2 * τ)) <
      nonincRearrangement ψ ((1 + τ - σ + β⁻¹ * Real.exp (2 * τ)) *
        calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam x0 τ 0)) :
    Dynamics.ConvergesToConsensus x ∧
      ∀ t ≥ 2 * τ,
        Dynamics.configDiam x t ≤
          calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam x0 τ 0 *
            Real.exp (-distHalanayRate τ (4 * τ) (β * (1 - Real.exp (-2 * τ)))
              (nonincRearrangement ψ ((1 + τ - σ + β⁻¹ * Real.exp (2 * τ)) *
                calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam x0 τ 0)) *
              (t - 2 * τ)) := by
  have hΨ : IsInfluenceFn (nonincRearrangement ψ) :=
    isInfluenceFn_nonincRearrangement hcont hpos hle
  have hwd : Dynamics.windowDiam x τ 0 = Dynamics.windowDiam x0 τ 0 :=
    windowDiam_zero_eq_of_eqOn fun i _ ht ↦ hx.eqOn_init i ht
  have ha_lower : ∀ (M t : ℝ), 0 ≤ t →
      (∀ i j : Fin N, ‖x i (t - σ) - x j (t - τ)‖ ≤ M) →
      (1 / ((N : ℝ) - 1)) * nonincRearrangement ψ M ≤ minWeight (commRate N ψ x σ τ) t := by
    intro M t _ hpair
    have hM : 0 ≤ M := (norm_nonneg _).trans (hpair 0 0)
    have hN1 : (0 : ℝ) ≤ 1 / ((N : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      exact div_nonneg zero_le_one (by linarith)
    rw [minWeight_def]
    refine Finset.le_inf' _ _ fun p _ ↦ ?_
    rw [commRate_def]
    have hΨ_le := (hΨ.antitoneOn (norm_nonneg _) hM (hpair p.1 p.2)).trans
      (nonincRearrangement_le hcont (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left hΨ_le hN1
  rw [← hwd]
  exact consensus_core hN (isDelayedInteractionSol_of_nonmonotone hN hcont hpos hle hx)
    hΨ.continuousOn ha_lower hσ hστ hβ hβ_cond (hwd ▸ hcond)

/-- Linear Lambert-$W$ consensus threshold: when `ψ ≡ 1`, choosing the minimal weight
`β = 4 * τ / (2 * Real.exp (-2 * τ) - 1)` yields exponential asymptotic consensus for every
`0 < σ ≤ τ < (1 / 2) * (1 - Real.lambertW (Real.exp 1 / 2))`, independently of `x0`. -/
theorem consensus_linear_of_lambertW
    {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ)
    (hτ : τ < (1 / 2) * (1 - Real.lambertW (Real.exp 1 / 2)))
    {x0 x : Fin N → ℝ → E} (hx : IsFirstOrderDelaySol N (fun _ ↦ 1) σ τ x0 x) :
    Dynamics.ConvergesToConsensus x ∧
      ∀ t ≥ 2 * τ,
        Dynamics.configDiam x t ≤
          calZSeq σ (4 * τ / (2 * Real.exp (-2 * τ) - 1)) τ (Nat.ceil (2 * τ / σ)) *
            Dynamics.windowDiam x0 τ 0 *
            Real.exp (-distHalanayRate τ (4 * τ)
              ((4 * τ / (2 * Real.exp (-2 * τ) - 1)) * (1 - Real.exp (-2 * τ))) 1 *
              (t - 2 * τ)) := by
  have hτ_pos : 0 < τ := hσ.trans_le hστ
  have hτ_log : τ < Real.log 2 / 2 := hτ.trans half_one_sub_lambertW_mem_Ioo.2
  have hexp_lt : Real.exp (2 * τ) < 2 := by
    have h := Real.exp_lt_exp.mpr (by linarith : 2 * τ < Real.log 2)
    rwa [Real.exp_log two_pos] at h
  have hden : 0 < 2 * Real.exp (-2 * τ) - 1 := by
    rw [show -2 * τ = -(2 * τ) by ring, Real.exp_neg, ← div_eq_mul_inv, sub_pos,
      one_lt_div (Real.exp_pos _)]
    exact hexp_lt
  let β : ℝ := 4 * τ / (2 * Real.exp (-2 * τ) - 1)
  have hβ : 0 < β := div_pos (by linarith) hden
  have hβ_eq : β * (2 * Real.exp (-2 * τ) - 1) = 4 * τ := by
    dsimp [β]
    exact div_mul_cancel₀ _ hden.ne'
  have hβ_cond : 4 * τ ≤ β * (2 * Real.exp (-2 * τ) - 1) := hβ_eq.ge
  have hψ : IsInfluenceFn (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [isInfluenceFn_iff]
    exact ⟨continuousOn_const, fun _ _ ↦ zero_lt_one, fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have hcond_eq :
      4 * τ + β * (1 - Real.exp (-2 * τ)) =
        4 * τ * Real.exp (-2 * τ) / (2 * Real.exp (-2 * τ) - 1) := by
    refine (eq_div_iff hden.ne').mpr ?_
    calc
      (4 * τ + β * (1 - Real.exp (-2 * τ))) * (2 * Real.exp (-2 * τ) - 1)
        = 4 * τ * (2 * Real.exp (-2 * τ) - 1) +
            β * (2 * Real.exp (-2 * τ) - 1) * (1 - Real.exp (-2 * τ)) := by ring
      _ = 4 * τ * (2 * Real.exp (-2 * τ) - 1) + 4 * τ * (1 - Real.exp (-2 * τ)) := by
            rw [hβ_eq]
      _ = 4 * τ * Real.exp (-2 * τ) := by ring
  have hcond : 4 * τ + β * (1 - Real.exp (-2 * τ)) < 1 :=
    hcond_eq ▸ (linear_consensus_lambertW_iff hτ_pos hτ_log).mpr hτ
  exact consensus_of_firstOrderDelaySol hN hψ hσ hστ hβ hβ_cond hx hcond

/-- Small-delay satisfiability: for any admissible influence function `ψ`, initial diameter
bound `D ≥ 0`, and `β > 0`, choosing `σ = τ / 2` with `τ > 0` sufficiently small satisfies both
delay smallness inequalities. -/
theorem exists_consensus_params_of_influenceFn
    {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ) {D β : ℝ} (hD : 0 ≤ D) (hβ : 0 < β) :
    ∃ σ τ : ℝ, 0 < σ ∧ σ < τ ∧
      4 * τ ≤ β * (2 * Real.exp (-2 * τ) - 1) ∧
      4 * τ + β * (1 - Real.exp (-2 * τ)) <
        ψ ((1 + τ - σ + β⁻¹ * Real.exp (2 * τ)) *
          calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * D) := by
  let g : ℝ → ℝ := fun t ↦
    (1 + t - t / 2 + β⁻¹ * Real.exp (2 * t)) * calZSeq (t / 2) β t 4 * D
  let lhs : ℝ → ℝ := fun t ↦ 4 * t + β * (1 - Real.exp (-2 * t))
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun t : ℝ ↦ 1 + t - t / 2 + β⁻¹ * Real.exp (2 * t)) :=
      ((continuous_const.add continuous_id).sub (continuous_id.div_const 2)).add
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have h2 : Continuous (fun t : ℝ ↦ calZSeq (t / 2) β t 4) := by
      simp_rw [calZSeq_def]
      exact ((continuous_ZSeq 4).comp (continuous_id.div_const 2)).add
        ((((continuous_ZSeq 3).comp (continuous_id.div_const 2)).mul continuous_const).mul
          (continuous_const.sub ((continuous_const.add (continuous_const.mul continuous_id)).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)))))
    exact (h1.mul h2).mul continuous_const
  have hg_nonneg : ∀ t ≥ 0, 0 ≤ g t := fun t ht ↦ by
    have h1 : 0 ≤ 1 + t - t / 2 + β⁻¹ * Real.exp (2 * t) := by
      have : 0 ≤ β⁻¹ * Real.exp (2 * t) := by positivity
      linarith
    exact mul_nonneg (mul_nonneg h1 (calZSeq_nonneg (by linarith) hβ 4)) hD
  have hlhs_cont : Continuous lhs :=
    (continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))))
  have hcond0 : 0 < ψ (g 0) - lhs 0 := by
    have hlhs0 : lhs 0 = 0 := by simp [lhs]
    rw [hlhs0, sub_zero]
    exact hψ.pos (hg_nonneg 0 le_rfl)
  have hcont_diff : ContinuousWithinAt (fun t ↦ ψ (g t) - lhs t) (Set.Ici 0) 0 :=
    ((hψ.continuousOn (g 0) (hg_nonneg 0 le_rfl)).comp hg_cont.continuousWithinAt
      fun t ht ↦ hg_nonneg t ht).sub hlhs_cont.continuousAt.continuousWithinAt
  have hev1 : ∀ᶠ t in 𝓝[Set.Ici 0] 0, 0 < ψ (g t) - lhs t :=
    hcont_diff.eventually (lt_mem_nhds hcond0)
  let bfun : ℝ → ℝ := fun t ↦ β * (2 * Real.exp (-2 * t) - 1) - 4 * t
  have hbfun_cont : Continuous bfun :=
    (continuous_const.mul ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).sub continuous_const)).sub
      (continuous_const.mul continuous_id)
  have hbfun0 : 0 < bfun 0 := by simpa [bfun] using hβ
  have hev2 : ∀ᶠ t in 𝓝[Set.Ici 0] 0, 0 < bfun t :=
    (hbfun_cont.continuousAt.eventually (lt_mem_nhds hbfun0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hev1.and hev2)
  let τ : ℝ := δ / 2
  let σ : ℝ := τ / 2
  have hτ_pos : 0 < τ := half_pos hδ_pos
  have hσ_pos : 0 < σ := half_pos hτ_pos
  have hτ_mem : τ ∈ Metric.ball 0 δ ∩ Set.Ici 0 := by
    refine ⟨?_, hτ_pos.le⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ_pos.le]
    dsimp [τ]; linarith
  obtain ⟨h1, h2⟩ := hball hτ_mem
  have hceil : Nat.ceil (2 * τ / σ) = 4 := by
    have hdiv : 2 * τ / σ = 4 := by dsimp [σ]; field_simp [hτ_pos.ne']; ring
    rw [hdiv]
    norm_num
  refine ⟨σ, τ, hσ_pos, by dsimp [σ]; linarith, ?_, ?_⟩
  · dsimp [bfun] at h2; linarith
  · rw [hceil]
    dsimp [g, lhs, σ] at h1
    linarith

end Remarks

/-! ### 4. Concrete Non-Vacuity Witness -/

section NonVacuity

private lemma nonvacuity_witness_deriv (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s) • (EuclideanSpace.single 0 1 :
        EuclideanSpace ℝ (Fin 2)))
      ((-r * Real.exp (-r * t)) • (EuclideanSpace.single 0 1 :
        EuclideanSpace ℝ (Fin 2))) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s)) (-r * Real.exp (-r * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -r * s) (-r) t := by
      simpa using (hasDerivAt_id t).const_mul (-r)
    exact (hlin.exp).congr_deriv (by ring)
  exact hexp.smul_const _

/-- Non-degenerate concrete non-vacuity witness for `consensus_of_firstOrderDelaySol`:
two agents in `EuclideanSpace ℝ (Fin 2)` with constant influence `ψ ≡ 1`, delays
`σ = (2 / 5) * log (6 / 5) < τ = (2 / 5) * log (13 / 10)`, `β = 1`, positive initial diameter
`0 < Dynamics.windowDiam x0 τ 0`, and exponentially decaying antipodal solutions
`x 0 t = exp (-5t/2) e₀`, `x 1 t = -exp (-5t/2) e₀` satisfying the smallness conditions and
`Dynamics.ConvergesToConsensus x`. -/
theorem consensus_nonvacuity :
    ∃ (ψ : ℝ → ℝ) (σ τ β : ℝ) (x0 x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)),
      IsInfluenceFn ψ ∧ 0 < σ ∧ σ < τ ∧ 0 < β ∧
      0 < Dynamics.windowDiam x0 τ 0 ∧
      4 * τ ≤ β * (2 * Real.exp (-2 * τ) - 1) ∧
      IsFirstOrderDelaySol 2 ψ σ τ x0 x ∧
      4 * τ + β * (1 - Real.exp (-2 * τ)) <
        ψ ((1 + τ - σ + β⁻¹ * Real.exp (2 * τ)) *
          calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam x0 τ 0) ∧
      Dynamics.ConvergesToConsensus x := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let ψ : ℝ → ℝ := fun _ ↦ 1
  let σ : ℝ := (2 / 5 : ℝ) * Real.log (6 / 5)
  let τ : ℝ := (2 / 5 : ℝ) * Real.log (13 / 10)
  let β : ℝ := 1
  let x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t ↦
    if i = 0 then Real.exp (-(5 / 2 : ℝ) * t) • e₀
    else -Real.exp (-(5 / 2 : ℝ) * t) • e₀
  have hψ : IsInfluenceFn ψ := by
    rw [isInfluenceFn_iff]
    exact ⟨continuousOn_const, fun _ _ ↦ zero_lt_one, fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have hσ : 0 < σ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hστ : σ < τ :=
    mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  have hβ : 0 < β := one_pos
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [show e₀ = PiLp.single 2 (0 : Fin 2) (1 : ℝ) from rfl, PiLp.norm_single]
    norm_num
  have hx_cont : ∀ i : Fin 2, Continuous (x i) := by
    intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · change Continuous fun t : ℝ ↦
        if (0 : Fin 2) = 0 then Real.exp (-(5 / 2 : ℝ) * t) • e₀
        else -Real.exp (-(5 / 2 : ℝ) * t) • e₀
      simp only [↓reduceIte]
      exact (Real.continuous_exp.comp
        ((continuous_const : Continuous fun _ : ℝ ↦ -(5 / 2 : ℝ)).mul continuous_id)).smul
        continuous_const
    · change Continuous fun t : ℝ ↦
        if (1 : Fin 2) = 0 then Real.exp (-(5 / 2 : ℝ) * t) • e₀
        else -Real.exp (-(5 / 2 : ℝ) * t) • e₀
      simp only [one_ne_zero, ↓reduceIte]
      exact (Real.continuous_exp.comp
        ((continuous_const : Continuous fun _ : ℝ ↦ -(5 / 2 : ℝ)).mul continuous_id)).neg.smul
        (continuous_const : Continuous fun _ : ℝ ↦ e₀)
  have hD0 : 0 < Dynamics.windowDiam x τ 0 := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (-τ) 0 := ⟨by linarith, le_rfl⟩
    have hdiff : x 0 0 - x 1 0 = (2 : ℝ) • e₀ := by
      simp only [x, one_ne_zero, ↓reduceIte, mul_zero, Real.exp_zero]
      rw [one_smul, neg_smul, one_smul, sub_neg_eq_add, ← two_smul ℝ e₀]
    have hnorm : ‖x 0 0 - x 1 0‖ = 2 := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
    have hle : ‖x 0 0 - x 1 0‖ ≤ Dynamics.windowDiam x τ 0 :=
      norm_sub_le_windowDiam_zero (fun i ↦ (hx_cont i).continuousOn) 0 1 h0mem h0mem
    linarith
  have hlog_ub : Real.log (13 / 10) ≤ 3 / 10 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 13 / 10)
    linarith
  have hτ_ub : τ ≤ 3 / 25 := by
    dsimp [τ]; linarith
  have hexp_lb : 19 / 25 ≤ Real.exp (-2 * τ) := by
    have h := Real.add_one_le_exp (-2 * τ)
    linarith
  have hβ_cond : 4 * τ ≤ β * (2 * Real.exp (-2 * τ) - 1) := by
    dsimp [β]; linarith
  have hcond : 4 * τ + β * (1 - Real.exp (-2 * τ)) <
      ψ ((1 + τ - σ + β⁻¹ * Real.exp (2 * τ)) *
        calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam x τ 0) := by
    dsimp [ψ, β]; linarith
  have hx_sol : IsFirstOrderDelaySol 2 ψ σ τ x x := by
    rw [isFirstOrderDelaySol_iff]
    refine ⟨hσ.le, hστ.le, fun i ↦ (hx_cont i).continuousOn, fun i ↦ (hx_cont i).continuousOn,
      fun _ _ _ ↦ rfl, fun i t _ ↦ ?_⟩
    have hrate : ∀ j k : Fin 2, commRate 2 ψ x σ τ j k t = 1 := fun j k ↦ by
      simp [commRate_def, ψ]; norm_num
    have hexp_σ : Real.exp ((5 / 2 : ℝ) * σ) = 6 / 5 := by
      have harg : (5 / 2 : ℝ) * σ = Real.log (6 / 5) := by dsimp [σ]; ring
      rw [harg, Real.exp_log (by norm_num)]
    have hexp_τ : Real.exp ((5 / 2 : ℝ) * τ) = 13 / 10 := by
      have harg : (5 / 2 : ℝ) * τ = Real.log (13 / 10) := by dsimp [τ]; ring
      rw [harg, Real.exp_log (by norm_num)]
    have hexp_shift_τ : Real.exp (-(5 / 2 : ℝ) * (t - τ)) =
        Real.exp (-(5 / 2 : ℝ) * t) * Real.exp ((5 / 2 : ℝ) * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_shift_σ : Real.exp (-(5 / 2 : ℝ) * (t - σ)) =
        Real.exp (-(5 / 2 : ℝ) * t) * Real.exp ((5 / 2 : ℝ) * σ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [herase, Finset.sum_singleton, hrate, one_smul]
      have hd := nonvacuity_witness_deriv (5 / 2 : ℝ) t
      have hrhs : x 1 (t - τ) - x 0 (t - σ) =
          (-(5 / 2 : ℝ) * Real.exp (-(5 / 2 : ℝ) * t)) • e₀ := by
        simp only [x, one_ne_zero, ↓reduceIte]
        rw [hexp_shift_τ, hexp_shift_σ, hexp_τ, hexp_σ, ← sub_smul]
        congr 1
        ring
      have hx0_eq : x 0 = fun s : ℝ ↦ Real.exp (-(5 / 2 : ℝ) * s) • e₀ := by
        ext s; simp [x]
      rw [hrhs, hx0_eq]
      exact hd
    · have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [herase, Finset.sum_singleton, hrate, one_smul]
      have hd := (nonvacuity_witness_deriv (5 / 2 : ℝ) t).neg
      have hrhs : x 0 (t - τ) - x 1 (t - σ) =
          (-(-(5 / 2 : ℝ) * Real.exp (-(5 / 2 : ℝ) * t))) • e₀ := by
        simp only [x, one_ne_zero, ↓reduceIte]
        rw [hexp_shift_τ, hexp_shift_σ, hexp_τ, hexp_σ, ← sub_smul]
        congr 1
        ring
      have hx1_eq : x 1 = fun s : ℝ ↦ -(Real.exp (-(5 / 2 : ℝ) * s) • e₀) := by
        ext s; simp [x]
      rw [hrhs, hx1_eq, neg_smul]
      exact hd
  obtain ⟨hconv, _⟩ :=
    consensus_of_firstOrderDelaySol (by omega : 2 ≤ 2) hψ hσ hστ.le hβ hβ_cond hx_sol hcond
  exact ⟨ψ, σ, τ, β, x, x, hψ, hσ, hστ, hβ, hD0, hβ_cond, hx_sol, hcond, hconv⟩

end NonVacuity

end Papers.arxiv_2604_18848
