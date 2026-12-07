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
public import Papers.arxiv_2604_18848.FlockingLemmas
public import Papers.arxiv_2604_18848.Halanay

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Flocking for the Delayed Cucker--Smale Model

Formalization of **Theorem 1.2**, the Section 1 nonincreasing-rearrangement
and power-law influence remarks, and a non-degenerate non-vacuity witness in `arXiv:2604.18848`,
building on Section 4 velocity/position estimates (`Papers.arxiv_2604_18848.FlockingLemmas`) and
global Cucker--Smale well-posedness (`Papers.arxiv_2604_18848.WellPosedness`).

## Main declarations

* `flocking_of_secondOrderDelaySol`: **Theorem 1.2**, establishing bounded position diameter,
  asymptotic flocking, and
  exponential decay of the velocity diameter at rate `C` for `t ≥ 2 * τ`.
* `Papers.arxiv_2604_18848.flocking_of_nonmonotone_influenceFn`: Section 1 variant for
  continuous positive influence functions bounded by `1` via `nonincRearrangement`.
* `Papers.arxiv_2604_18848.exists_flocking_rate_of_pow_influenceFn`: Section 1 remark for
  Cucker--Smale power-law weights `ψ(s) = (1 + s) ^ (-α)` with `0 ≤ α < 1`.
* `Papers.arxiv_2604_18848.flocking_nonvacuity`: non-degenerate concrete witness with `N = 2`,
  `0 < σ < τ`, strictly positive initial diameters, and all hypotheses of Theorem 1.2 verified.

## Source correspondence

* `TransReactDelay_April_20_2026.tex`: Section 1 (`\label{def:flocking}`,
  nonincreasing rearrangement lines 166--169, power-law remark lines 331--334) and Section 4.1.

## Formalization notes

None (all results in this file hold as stated under the standing hypotheses `0 < σ ≤ τ`, `N ≥ 2`,
and `IsInfluenceFn ψ`, with `DD^0_v = 0` handled explicitly alongside `DD^0_v > 0` in the proof
of Theorem 1.2).
-/

public section

namespace Papers.arxiv_2604_18848

open Filter MeasureTheory PaperLib Set Topology

/-! ### 1. Main Flocking Theorem (Theorem 1.2) and Section 1 Variants -/

section FlockingTheorem

variable {N : ℕ} [NeZero N] {E : Type*}

omit [NeZero N] in
private lemma integral_exp_neg_mul_sub {C c a b : ℝ} (hC : C ≠ 0) :
    ∫ s in a..b, Real.exp (-C * (s - c)) =
      (Real.exp (-C * (a - c)) - Real.exp (-C * (b - c))) / C := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun u ↦ -Real.exp (-C * (u - c)) / C) (Real.exp (-C * (s - c))) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ -C * (u - c)) (-C) s := by
      simpa using ((hasDerivAt_id' s).sub_const c).const_mul (-C)
    exact ((h1.exp.neg).div_const C).congr_deriv (by field_simp [hC])
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s ↦ Real.exp (-C * (s - c))).intervalIntegrable a b)
  rw [heval]
  ring

private lemma flocking_core (hN : 2 ≤ N)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0))
    (hpos : ∀ u ≥ 0, 0 < ψ u) (hle : ∀ u ≥ 0, ψ u ≤ 1)
    {σ τ β C B η : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ) (hβ : 0 < β) (hC : 0 < C)
    (hβ_cond : 4 * τ ≤ β * (2 * Real.exp (-2 * τ) - 1))
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v)
    (hB_eq : B = Dynamics.windowDiam x0 τ 0 +
      calWSeq σ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0 +
      (Real.exp (C * τ) / C) * (1 + β⁻¹ * Real.exp (2 * τ + C * σ) +
        Real.exp (C * τ) * (τ - σ)) *
        calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0)
    (hη_char : Real.exp (C * τ) * (4 * τ * Real.exp (C * τ) + β * (1 - Real.exp (-2 * τ))) +
      C ≤ η)
    (hη_lower : ∀ t ≥ 2 * τ,
      (∀ i j : Fin N, ‖x i (t - σ) - x j (t - τ)‖ ≤ B) →
      η ≤ ((N : ℝ) - 1) * minCommRate N ψ x σ τ t) :
    IsFlocking x v ∧ ∀ t ≥ 2 * τ,
      Dynamics.configDiam v t ≤
        calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0 *
          Real.exp (-C * (t - 2 * τ)) := by
  have hτ : 0 < τ := hσ.trans_le hστ
  let K : ℕ := Nat.ceil (2 * τ / σ)
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (by linarith) hσ)).ne'
  have hK : 2 * τ ≤ (K : ℝ) * σ := (div_le_iff₀ hσ).mp (Nat.le_ceil _)
  have hz := toDelayedInteractionSol_of_nonmonotone hN hcont hpos hle hcs
  have hwd_v : Dynamics.windowDiam v τ 0 = Dynamics.windowDiam v0 τ 0 :=
    windowDiam_zero_eq_of_eqOn fun i s hs ↦ (hcs.eqOn_init i hs).2
  have hDDv0_nonneg : 0 ≤ Dynamics.windowDiam v0 τ 0 := Dynamics.windowDiam_nonneg v0 τ 0
  rcases hDDv0_nonneg.eq_or_lt with hDDv0_zero | hDDv0_pos
  · have hv_osc0 : ∀ k : ℕ, blockOsc v σ τ k = 0 := fun k ↦
      le_antisymm ((blockOsc_le_ZSeq_mul hN hz k).trans
        (by rw [hwd_v, ← hDDv0_zero, mul_zero])) (blockOsc_nonneg v σ τ k)
    have hv_diam0 : ∀ t ≥ 0, Dynamics.configDiam v t = 0 := fun t ht ↦ by
      let k : ℕ := Nat.floor (t / σ)
      have hk1 : (k : ℝ) ≤ t / σ := Nat.floor_le (div_nonneg ht hσ.le)
      have hk2 : t / σ < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / σ)
      have ht_mem : t ∈ Set.Icc ((k : ℝ) * σ) (((k + 1 : ℕ) : ℝ) * σ) := by
        refine ⟨(le_div_iff₀ hσ).mp hk1, ?_⟩
        push_cast; exact ((div_lt_iff₀ hσ).mp hk2).le
      refine le_antisymm (Dynamics.configDiam_le_iff.mpr fun i j ↦ ?_)
        (Dynamics.configDiam_nonneg v t)
      have hosc : ‖v i t - v j t‖ ≤ blockOsc v σ τ (k + 1) :=
        norm_sub_le_blockOsc_succ hσ.le hτ.le hcs.continuousOn_vel k i j
          ⟨by linarith [ht, hτ], ht_mem.2⟩ ht_mem
      rwa [hv_osc0 (k + 1)] at hosc
    have hpos_diam : ∀ t ≥ 0, Dynamics.configDiam x t ≤ Dynamics.configDiam x 0 := fun t ht ↦ by
      rw [Dynamics.configDiam_le_iff]; intro i j
      have hcont_sub : ContinuousOn (fun s ↦ x i s - x j s) (Set.Icc 0 t) :=
        ((hcs.continuousOn_pos i).mono fun s hs ↦ by change -τ ≤ s; linarith [hs.1, hτ]).sub
          ((hcs.continuousOn_pos j).mono fun s hs ↦ by change -τ ≤ s; linarith [hs.1, hτ])
      have hint_sub : IntervalIntegrable (fun s ↦ v i s - v j s) volume 0 t :=
        (((hcs.continuousOn_vel i).mono fun s hs ↦ by change -τ ≤ s; linarith [hs.1, hτ]).sub
          ((hcs.continuousOn_vel j).mono fun s hs ↦ by
            change -τ ≤ s; linarith [hs.1, hτ])).intervalIntegrable_of_Icc ht
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_sub
        (fun s hs ↦ (hcs.hasDerivAt_pos i hs.1).sub (hcs.hasDerivAt_pos j hs.1)) hint_sub
      have hnorm_zero : ∫ s in 0..t, ‖v i s - v j s‖ ≤ 0 := by
        calc
          ∫ s in 0..t, ‖v i s - v j s‖ ≤ ∫ _s in 0..t, (0 : ℝ) :=
            intervalIntegral.integral_mono_on ht hint_sub.norm intervalIntegrable_const
              fun s hs ↦ (Dynamics.norm_sub_le_configDiam v s i j).trans
                (by rw [hv_diam0 s hs.1])
          _ = 0 := by simp
      have h_eq : x i t - x j t = (x i 0 - x j 0) + ∫ s in 0..t, (v i s - v j s) := by
        rw [hftc]; abel
      have htri : ‖x i t - x j t‖ ≤ ‖x i 0 - x j 0‖ + ∫ s in 0..t, ‖v i s - v j s‖ := by
        rw [h_eq]; exact (norm_add_le _ _).trans (by
          gcongr; exact intervalIntegral.norm_integral_le_integral_norm ht)
      linarith [Dynamics.norm_sub_le_configDiam x 0 i j]
    rw [isFlocking_iff]
    refine ⟨⟨⟨Dynamics.configDiam x 0, ?_⟩, ?_⟩, fun t ht ↦ ?_⟩
    · rintro _ ⟨t, ht, rfl⟩; exact hpos_diam t ht
    · exact Dynamics.convergesToConsensus_of_le_mul_exp hC (C := 0) (t₀ := 0) (t₁ := 0)
        fun t ht ↦ by rw [hv_diam0 t ht, zero_mul]
    · rw [hv_diam0 t (by linarith), ← hDDv0_zero, mul_zero, zero_mul]
  · let W₀ : ℝ := Dynamics.windowDiam x0 τ 0 + calWSeq σ K * Dynamics.windowDiam v0 τ 0
    let M : ℝ := calZSeq σ β τ K * Dynamics.windowDiam v0 τ 0
    have hZ_ge1 : 1 ≤ calZSeq σ β τ K := by
      rw [calZSeq_def]
      have hZ1 : 1 ≤ ZSeq σ K := by
        simpa [ZSeq_zero] using ZSeq_mono hσ.le (Nat.zero_le K)
      have hZ2 : 0 ≤ ZSeq σ (K - 1) := ZSeq_nonneg hσ.le (K - 1)
      have h_exp : (1 + 2 * τ) * Real.exp (-2 * τ) ≤ 1 := by
        have h1 : 1 + 2 * τ ≤ Real.exp (2 * τ) := by linarith [Real.add_one_le_exp (2 * τ)]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2 * τ)).le
        have hexp1 : Real.exp (2 * τ) * Real.exp (-2 * τ) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        linarith
      have hfac_nonneg : 0 ≤ ZSeq σ (K - 1) * β := mul_nonneg hZ2 hβ.le
      linarith [mul_nonneg hfac_nonneg (sub_nonneg.mpr h_exp)]
    have hM_pos : 0 < M := mul_pos (by linarith) hDDv0_pos
    have h_factor_gt1 : 1 < 1 + β⁻¹ * Real.exp (2 * τ + C * σ) +
        Real.exp (C * τ) * (τ - σ) := by
      have h1 : 0 < β⁻¹ * Real.exp (2 * τ + C * σ) :=
        mul_pos (inv_pos.mpr hβ) (Real.exp_pos _)
      have h2 : 0 ≤ Real.exp (C * τ) * (τ - σ) :=
        mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hστ)
      linarith
    have hW₀_lt : W₀ < B := by
      have hinc : 0 < (Real.exp (C * τ) / C) * (1 + β⁻¹ * Real.exp (2 * τ + C * σ) +
          Real.exp (C * τ) * (τ - σ)) * M :=
        mul_pos (mul_pos (div_pos (Real.exp_pos _) hC) (by linarith)) hM_pos
      dsimp only [W₀, M] at hinc ⊢; linarith
    have hB_eq' : B = W₀ + (Real.exp (C * τ) / C) * (1 + β⁻¹ * Real.exp (2 * τ + C * σ) +
        Real.exp (C * τ) * (τ - σ)) * M := by
      dsimp only [W₀, M]; linarith
    let α : ℝ := 4 * τ
    let γ : ℝ := β * (1 - Real.exp (-2 * τ))
    have hα_nonneg : 0 ≤ α := by dsimp only [α]; linarith
    have hγ_pos : 0 < γ := mul_pos hβ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    have hdist_le : distHalanayCharFun τ α γ C ≤ η := by
      rw [distHalanayCharFun_def]; dsimp only [α, γ]; linarith
    have hαγ_lt : α + γ < η := by
      have h0 : distHalanayCharFun τ α γ 0 < distHalanayCharFun τ α γ C :=
        strictMono_distHalanayCharFun hτ.le hα_nonneg hγ_pos.le hC
      rw [distHalanayCharFun_zero] at h0; exact h0.trans_le hdist_le
    have hC_le_Γ : C ≤ distHalanayRate τ α γ η :=
      le_distHalanayRate_of_charFun_le hτ.le hα_nonneg hγ_pos hαγ_lt hdist_le
    have hβτ : 2 * β * Real.exp (-2 * τ) - 4 * τ - β ≥ 0 := by linarith
    have hG_init : ∀ s ∈ Set.Icc 0 (2 * τ), lkFunctional v β τ s ≤ M := fun s hs ↦ by
      dsimp only [M]; rw [← hwd_v]; exact lkFunctional_le_calZSeq hN hz hσ hβ K hK hs
    have hG_ae : ∀ᵐ t ∂volume.restrict (Set.Ioi (2 * τ)),
        deriv (lkFunctional v β τ) t ≤
          (α / τ) * (∫ s in (t - τ)..t, lkFunctional v β τ (s - τ)) -
            ((N : ℝ) - 1) * minCommRate N ψ x σ τ t * lkFunctional v β τ t +
            γ * lkFunctional v β τ (t - τ) := by
      have hlem := ae_deriv_lkFunctional_le hN hz hβ hβτ
      rw [ae_restrict_iff' measurableSet_Ioi] at hlem ⊢
      filter_upwards [hlem] with t ht ht2τ
      have h1 := ht ht2τ
      have h4 : α / τ = 4 := by dsimp only [α]; field_simp [hτ.ne']
      rw [minWeight_def] at h1
      rw [h4, minCommRate_def]; exact h1
    have hpos_2τ : ∀ i j : Fin N, ‖x j τ - x i (2 * τ - σ)‖ ≤ W₀ := fun i j ↦
      norm_pos_sub_delayed_at_two_tau_le_aux hN hcont hpos hle hσ hcs i j hK1 hK
    have h_no_esc := flocking_no_escape hN hcont hpos hle hσ hστ hβ hC hM_pos hW₀_lt
      hα_nonneg hγ_pos hαγ_lt hC_le_Γ hB_eq' hcs hz hpos_2τ hG_init hG_ae hη_lower
    have hae_global : ∀ᵐ t ∂volume.restrict (Set.Ioi (2 * τ)),
        deriv (lkFunctional v β τ) t ≤
          (α / τ) * (∫ s in (t - τ)..t, lkFunctional v β τ (s - τ)) +
            γ * lkFunctional v β τ (t - τ) - η * lkFunctional v β τ t := by
      rw [ae_restrict_iff' measurableSet_Ioi] at hG_ae ⊢
      filter_upwards [hG_ae] with t ht ht2τ
      have h1 := ht ht2τ
      have hbound_t : ∀ i j : Fin N, ‖x i (t - σ) - x j (t - τ)‖ ≤ B := fun i j ↦ by
        rw [norm_sub_rev]; exact (h_no_esc t ht2τ.le i j).le
      have hη_t := hη_lower t ht2τ.le hbound_t
      have hG_nonneg : 0 ≤ lkFunctional v β τ t :=
        (Dynamics.configDiam_nonneg v t).trans
          (hz.configDiam_le_lkFunctional hβ.le (by linarith [show 2 * τ < t from ht2τ, hτ]))
      have hmul : η * lkFunctional v β τ t ≤
          ((N : ℝ) - 1) * minCommRate N ψ x σ τ t * lkFunctional v β τ t :=
        mul_le_mul_of_nonneg_right hη_t hG_nonneg
      linarith
    have h_hal := halanay_distributed hτ hα_nonneg hγ_pos hαγ_lt
      (fun t ht ↦ (Dynamics.configDiam_nonneg v t).trans (hz.configDiam_le_lkFunctional hβ.le ht))
      (hz.locallyAC_lkFunctional β).continuousOn
      ((hz.locallyAC_lkFunctional β).mono (by linarith [hτ])) hae_global
    have hsSup_le : sSup (lkFunctional v β τ '' Set.Icc 0 (2 * τ)) ≤ M := by
      refine csSup_le ⟨lkFunctional v β τ 0, 0, ⟨le_rfl, by linarith⟩, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩; exact hG_init s hs
    have hv_decay : ∀ t ≥ 2 * τ, Dynamics.configDiam v t ≤ M * Real.exp (-C * (t - 2 * τ)) := by
      intro t ht
      have hexp_le : Real.exp (-distHalanayRate τ α γ η * (t - 2 * τ)) ≤
          Real.exp (-C * (t - 2 * τ)) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg hC_le_Γ) (sub_nonneg.mpr ht))
      calc
        Dynamics.configDiam v t ≤ lkFunctional v β τ t :=
          hz.configDiam_le_lkFunctional hβ.le (by linarith [ht, hτ])
        _ ≤ sSup (lkFunctional v β τ '' Set.Icc 0 (2 * τ)) *
            Real.exp (-distHalanayRate τ α γ η * (t - 2 * τ)) := h_hal t ht
        _ ≤ M * Real.exp (-C * (t - 2 * τ)) :=
            mul_le_mul hsSup_le hexp_le (Real.exp_pos _).le hM_pos.le
    have hv_all : ∀ t ≥ 0, Dynamics.configDiam v t ≤ M * Real.exp (-C * (t - 2 * τ)) := by
      intro t ht
      rcases le_total t (2 * τ) with ht2 | h2t
      · have hexp1 : 1 ≤ Real.exp (-C * (t - 2 * τ)) :=
          Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hC.le)
            (sub_nonpos.mpr ht2))
        calc
          Dynamics.configDiam v t ≤ lkFunctional v β τ t := hz.configDiam_le_lkFunctional hβ.le ht
          _ ≤ M := hG_init t ⟨ht, ht2⟩
          _ = M * 1 := (mul_one M).symm
          _ ≤ M * Real.exp (-C * (t - 2 * τ)) := mul_le_mul_of_nonneg_left hexp1 hM_pos.le
      · exact hv_decay t h2t
    have hx_bound : ∀ t ≥ 0, Dynamics.configDiam x t ≤
        Dynamics.configDiam x 0 + (Real.exp (2 * C * τ) / C) * M := fun t ht ↦ by
      rw [Dynamics.configDiam_le_iff]; intro i j
      have hcont_sub : ContinuousOn (fun s ↦ x i s - x j s) (Set.Icc 0 t) :=
        ((hcs.continuousOn_pos i).mono fun s hs ↦ by change -τ ≤ s; linarith [hs.1, hτ]).sub
          ((hcs.continuousOn_pos j).mono fun s hs ↦ by change -τ ≤ s; linarith [hs.1, hτ])
      have hint_sub : IntervalIntegrable (fun s ↦ v i s - v j s) volume 0 t :=
        (((hcs.continuousOn_vel i).mono fun s hs ↦ by change -τ ≤ s; linarith [hs.1, hτ]).sub
          ((hcs.continuousOn_vel j).mono fun s hs ↦ by
            change -τ ≤ s; linarith [hs.1, hτ])).intervalIntegrable_of_Icc ht
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_sub
        (fun s hs ↦ (hcs.hasDerivAt_pos i hs.1).sub (hcs.hasDerivAt_pos j hs.1)) hint_sub
      have h_eq : x i t - x j t = (x i 0 - x j 0) + ∫ s in 0..t, (v i s - v j s) := by
        rw [hftc]; abel
      have hnorm_int : ∫ s in 0..t, ‖v i s - v j s‖ ≤ (Real.exp (2 * C * τ) / C) * M := by
        have h_mono : ∫ s in 0..t, ‖v i s - v j s‖ ≤
            ∫ s in 0..t, M * Real.exp (-C * (s - 2 * τ)) :=
          intervalIntegral.integral_mono_on ht hint_sub.norm
            ((by fun_prop : Continuous fun s ↦ M * Real.exp (-C * (s - 2 * τ))).intervalIntegrable
              _ _) fun s hs ↦ (Dynamics.norm_sub_le_configDiam v s i j).trans (hv_all s hs.1)
        have h_eq_int : ∫ s in 0..t, M * Real.exp (-C * (s - 2 * τ)) =
            M * ((Real.exp (2 * C * τ) - Real.exp (-C * (t - 2 * τ))) / C) := by
          rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_sub hC.ne']
          have h1 : Real.exp (-C * (0 - 2 * τ)) = Real.exp (2 * C * τ) := by congr 1; ring
          rw [h1]
        have h_sub_le : (Real.exp (2 * C * τ) - Real.exp (-C * (t - 2 * τ))) / C ≤
            Real.exp (2 * C * τ) / C :=
          div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-C * (t - 2 * τ))]) hC.le
        calc
          ∫ s in 0..t, ‖v i s - v j s‖
            ≤ M * ((Real.exp (2 * C * τ) - Real.exp (-C * (t - 2 * τ))) / C) :=
              h_mono.trans_eq h_eq_int
          _ ≤ M * (Real.exp (2 * C * τ) / C) := mul_le_mul_of_nonneg_left h_sub_le hM_pos.le
          _ = (Real.exp (2 * C * τ) / C) * M := by ring
      have htri : ‖x i t - x j t‖ ≤ ‖x i 0 - x j 0‖ + ∫ s in 0..t, ‖v i s - v j s‖ := by
        rw [h_eq]; exact (norm_add_le _ _).trans (by
          gcongr; exact intervalIntegral.norm_integral_le_integral_norm ht)
      linarith [Dynamics.norm_sub_le_configDiam x 0 i j]
    rw [isFlocking_iff]
    refine ⟨⟨⟨Dynamics.configDiam x 0 + (Real.exp (2 * C * τ) / C) * M, ?_⟩, ?_⟩, hv_decay⟩
    · rintro _ ⟨t, ht, rfl⟩; exact hx_bound t ht
    · exact Dynamics.convergesToConsensus_of_le_mul_exp hC hv_decay

/-- **Theorem 1.2**: under `0 < σ ≤ τ`, `N ≥ 2`, `IsInfluenceFn ψ`,
`4τ ≤ β(2e^{-2τ} - 1)` (`\eqref{CS:cond:beta}`), and `\eqref{CS:condition}`, any global solution
of the delayed Cucker--Smale system exhibits asymptotic flocking with `Dynamics.configDiam v t`
decaying exponentially at rate `C` for `t ≥ 2τ`. -/
theorem flocking_of_secondOrderDelaySol (hN : 2 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ)
    {σ τ β C : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ) (hβ : 0 < β) (hC : 0 < C)
    (hβ_cond : 4 * τ ≤ β * (2 * Real.exp (-2 * τ) - 1))
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v)
    (hcond : Real.exp (C * τ) * (4 * τ * Real.exp (C * τ) + β * (1 - Real.exp (-2 * τ))) + C ≤
      ψ (Dynamics.windowDiam x0 τ 0 +
        calWSeq σ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0 +
        (Real.exp (C * τ) / C) * (1 + β⁻¹ * Real.exp (2 * τ + C * σ) +
          Real.exp (C * τ) * (τ - σ)) *
          calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0)) :
    IsFlocking x v ∧ ∀ t ≥ 2 * τ,
      Dynamics.configDiam v t ≤
        calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0 *
          Real.exp (-C * (t - 2 * τ)) := by
  let B : ℝ := Dynamics.windowDiam x0 τ 0 +
    calWSeq σ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0 +
    (Real.exp (C * τ) / C) * (1 + β⁻¹ * Real.exp (2 * τ + C * σ) +
      Real.exp (C * τ) * (τ - σ)) *
      calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  refine flocking_core hN hψ.continuousOn (fun _ hu ↦ hψ.pos hu) (fun _ hu ↦ hψ.le_one hu)
    hσ hστ hβ hC hβ_cond hcs rfl hcond fun t _ hbound ↦ ?_
  have hmin := le_minCommRate_of_bound hN hψ hbound
  have hmul := mul_le_mul_of_nonneg_left hmin hN1.le
  have hcancel : ((N : ℝ) - 1) * ((1 / ((N : ℝ) - 1)) * ψ B) = ψ B := by
    field_simp [hN1.ne']
  exact hcancel.symm.trans_le hmul

/-- Section 1 nonincreasing rearrangement variant of Theorem 1.2 (lines 166--169): if `ψ` is
continuous, globally positive, and bounded above by `1` on `[0, ∞)` (without monotonicity),
Theorem 1.2 holds with `nonincRearrangement ψ` in `\eqref{CS:condition}`. -/
theorem flocking_of_nonmonotone_influenceFn (hN : 2 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0))
    (hpos : ∀ u ≥ 0, 0 < ψ u) (hle : ∀ u ≥ 0, ψ u ≤ 1)
    {σ τ β C : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ) (hβ : 0 < β) (hC : 0 < C)
    (hβ_cond : 4 * τ ≤ β * (2 * Real.exp (-2 * τ) - 1))
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v)
    (hcond : Real.exp (C * τ) * (4 * τ * Real.exp (C * τ) + β * (1 - Real.exp (-2 * τ))) + C ≤
      nonincRearrangement ψ (Dynamics.windowDiam x0 τ 0 +
        calWSeq σ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0 +
        (Real.exp (C * τ) / C) * (1 + β⁻¹ * Real.exp (2 * τ + C * σ) +
          Real.exp (C * τ) * (τ - σ)) *
          calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0)) :
    IsFlocking x v ∧ ∀ t ≥ 2 * τ,
      Dynamics.configDiam v t ≤
        calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0 *
          Real.exp (-C * (t - 2 * τ)) := by
  let B : ℝ := Dynamics.windowDiam x0 τ 0 +
    calWSeq σ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0 +
    (Real.exp (C * τ) / C) * (1 + β⁻¹ * Real.exp (2 * τ + C * σ) +
      Real.exp (C * τ) * (τ - σ)) *
      calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0
  have hPsi := isInfluenceFn_nonincRearrangement hcont hpos hle
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  refine flocking_core hN hcont hpos hle hσ hστ hβ hC hβ_cond hcs rfl hcond fun t _ hbound ↦ ?_
  have hB_nonneg : 0 ≤ B := (norm_nonneg _).trans (hbound 0 0)
  have hmin : (1 / ((N : ℝ) - 1)) * nonincRearrangement ψ B ≤ minCommRate N ψ x σ τ t := by
    rw [minCommRate_def]
    refine Finset.le_inf' _ _ fun p _ ↦ ?_
    rw [commRate_def]
    have h1 : nonincRearrangement ψ B ≤
        nonincRearrangement ψ ‖x p.1 (t - σ) - x p.2 (t - τ)‖ :=
      hPsi.antitoneOn (norm_nonneg _) hB_nonneg (hbound p.1 p.2)
    have h2 : nonincRearrangement ψ ‖x p.1 (t - σ) - x p.2 (t - τ)‖ ≤
        ψ ‖x p.1 (t - σ) - x p.2 (t - τ)‖ :=
      nonincRearrangement_le hcont (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (one_div_pos.mpr hN1).le
  have hmul := mul_le_mul_of_nonneg_left hmin hN1.le
  have hcancel : ((N : ℝ) - 1) * ((1 / ((N : ℝ) - 1)) * nonincRearrangement ψ B) =
      nonincRearrangement ψ B := by
    field_simp [hN1.ne']
  exact hcancel.symm.trans_le hmul

/-- Section 1 power-law remark (lines 331--334): for `ψ(s) = (1 + s) ^ (-α)` with `0 ≤ α < 1`
and any `D₀ ≥ 0`, there exists `C > 0` satisfying `C < ψ (D₀ + 1 / C)`. -/
theorem exists_flocking_rate_of_pow_influenceFn {ψ : ℝ → ℝ} {α D₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hD₀ : 0 ≤ D₀)
    (hψ : ∀ s ≥ 0, ψ s = (1 + s) ^ (-α)) :
    ∃ C > 0, C < ψ (D₀ + 1 / C) := by
  let M : ℝ := 2 + D₀
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hM_rpow_ge1 : 1 ≤ M ^ α := Real.one_le_rpow (by dsimp only [M]; linarith) hα0
  let p : ℝ := 1 / (2 * M ^ α)
  have hp_pos : 0 < p := by positivity
  have hp_lt_one : p < 1 := by dsimp only [p]; rw [div_lt_one (by positivity)]; linarith
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα1
  let C : ℝ := p ^ (1 - α)⁻¹
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hp_pos _
  have hC_lt_one : C < 1 := Real.rpow_lt_one hp_pos.le hp_lt_one (inv_pos.mpr h1mα_pos)
  have hC_rpow : C ^ (1 - α) = p := Real.rpow_inv_rpow hp_pos.le h1mα_pos.ne'
  have hC_split : C = C ^ (1 - α) * C ^ α := by
    rw [← Real.rpow_add hC_pos]; simp only [sub_add_cancel, Real.rpow_one]
  have harg_nonneg : 0 ≤ D₀ + 1 / C := add_nonneg hD₀ (one_div_pos.mpr hC_pos).le
  have harg_le : 1 + (D₀ + 1 / C) ≤ M / C := by
    rw [le_div_iff₀ hC_pos, add_mul, add_mul, one_div, inv_mul_cancel₀ hC_pos.ne']
    dsimp only [M]; nlinarith
  have hpow_mono : (M / C) ^ (-α) ≤ (1 + (D₀ + 1 / C)) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) harg_le (neg_nonpos.mpr hα0)
  have hpow_eq : (M / C) ^ (-α) = C ^ α * (M ^ α)⁻¹ := by
    rw [div_eq_mul_inv, Real.mul_rpow hM_pos.le (inv_nonneg.mpr hC_pos.le),
      Real.rpow_neg hM_pos.le, Real.inv_rpow hC_pos.le, Real.rpow_neg hC_pos.le, inv_inv]
    ring
  have hp_lt_inv : p < (M ^ α)⁻¹ := by
    dsimp only [p]; rw [one_div, inv_lt_inv₀ (by positivity) (by positivity)]; linarith
  have h_strict : C < (M / C) ^ (-α) := by
    conv_lhs => rw [hC_split, hC_rpow]
    rw [hpow_eq]
    calc
      p * C ^ α = C ^ α * p := mul_comm _ _
      _ < C ^ α * (M ^ α)⁻¹ := mul_lt_mul_of_pos_left hp_lt_inv (Real.rpow_pos_of_pos hC_pos α)
  refine ⟨C, hC_pos, ?_⟩
  rw [hψ _ harg_nonneg]
  exact h_strict.trans_le hpow_mono

end FlockingTheorem

/-! ### 2. Non-Degenerate Non-Vacuity Witness -/

section NonVacuity

/-- Non-degenerate concrete witness verifying all hypotheses of Theorem 1.2 with `N = 2`, `E =
EuclideanSpace ℝ (Fin 2)`, `0 < σ < τ`, strictly
positive initial position and velocity diameters, and exact delayed Cucker--Smale
trajectories. -/
theorem flocking_nonvacuity :
    ∃ (ψ : ℝ → ℝ) (σ τ β C : ℝ) (x0 v0 x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < σ ∧ σ < τ ∧ 0 < β ∧ 0 < C ∧
      0 < Dynamics.windowDiam x0 τ 0 ∧ 0 < Dynamics.windowDiam v0 τ 0 ∧
      IsInfluenceFn ψ ∧
      IsSecondOrderDelaySol 2 ψ σ τ x0 v0 x v ∧
      4 * τ ≤ β * (2 * Real.exp (-2 * τ) - 1) ∧
      Real.exp (C * τ) * (4 * τ * Real.exp (C * τ) + β * (1 - Real.exp (-2 * τ))) + C ≤
        ψ (Dynamics.windowDiam x0 τ 0 +
          calWSeq σ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0 +
          (Real.exp (C * τ) / C) * (1 + β⁻¹ * Real.exp (2 * τ + C * σ) +
            Real.exp (C * τ) * (τ - σ)) *
            calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v0 τ 0) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by dsimp only [e0]; rw [PiLp.norm_single]; norm_num
  let ψ : ℝ → ℝ := fun _ ↦ 1
  let σ : ℝ := (2 / 5 : ℝ) * Real.log (6 / 5)
  let τ : ℝ := (2 / 5 : ℝ) * Real.log (13 / 10)
  let β : ℝ := 1
  let C : ℝ := 1 / 10
  let v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t ↦
    if i = 0 then Real.exp (-(5 / 2 : ℝ) * t) • e0 else (-Real.exp (-(5 / 2 : ℝ) * t)) • e0
  let x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t ↦
    if i = 0 then (-(2 / 5 : ℝ) * Real.exp (-(5 / 2 : ℝ) * t)) • e0
    else ((2 / 5 : ℝ) * Real.exp (-(5 / 2 : ℝ) * t)) • e0
  have hσ_pos : 0 < σ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hστ_lt : σ < τ :=
    mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  have hτ_le : τ ≤ 3 / 25 := by
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 13 / 10 by norm_num)
    dsimp only [τ]; linarith
  have hv_cont : ∀ i : Fin 2, Continuous (v i) := fun i ↦ by
    have hexp_c : Continuous fun t : ℝ ↦ Real.exp (-(5 / 2 : ℝ) * t) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    fin_cases i
    · exact hexp_c.smul continuous_const
    · exact hexp_c.neg.smul continuous_const
  have hx_cont : ∀ i : Fin 2, Continuous (x i) := fun i ↦ by
    have hexp_c : Continuous fun t : ℝ ↦ Real.exp (-(5 / 2 : ℝ) * t) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    fin_cases i
    · exact (continuous_const.mul hexp_c).smul continuous_const
    · exact (continuous_const.mul hexp_c).smul continuous_const
  have hdx : ∀ i : Fin 2, ∀ t : ℝ, HasDerivAt (x i) (v i t) t := fun i t ↦ by
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-(5 / 2 : ℝ) * s))
        (-(5 / 2 : ℝ) * Real.exp (-(5 / 2 : ℝ) * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(5 / 2 : ℝ) * s) (-(5 / 2 : ℝ)) t := by
        simpa using (hasDerivAt_id' t).const_mul (-(5 / 2 : ℝ))
      simpa [mul_comm] using hlin.exp
    fin_cases i
    · have hsc : HasDerivAt (fun s : ℝ ↦ -(2 / 5 : ℝ) * Real.exp (-(5 / 2 : ℝ) * s))
          (Real.exp (-(5 / 2 : ℝ) * t)) t :=
        (hexp_d.const_mul (-(2 / 5 : ℝ))).congr_deriv (by ring)
      simpa [x, v] using hsc.smul_const e0
    · have hsc : HasDerivAt (fun s : ℝ ↦ (2 / 5 : ℝ) * Real.exp (-(5 / 2 : ℝ) * s))
          (-Real.exp (-(5 / 2 : ℝ) * t)) t :=
        (hexp_d.const_mul (2 / 5 : ℝ)).congr_deriv (by ring)
      simpa [x, v] using hsc.smul_const e0
  have hdv : ∀ i : Fin 2, ∀ t : ℝ, HasDerivAt (v i)
      (∑ j ∈ Finset.univ.erase i, commRate 2 ψ x σ τ i j t • (v j (t - τ) - v i (t - σ))) t := by
    have hexp_tau : Real.exp ((5 / 2 : ℝ) * τ) = 13 / 10 := by
      have h : (5 / 2 : ℝ) * τ = Real.log (13 / 10) := by dsimp only [τ]; ring
      rw [h, Real.exp_log (by norm_num)]
    have hexp_sig : Real.exp ((5 / 2 : ℝ) * σ) = 6 / 5 := by
      have h : (5 / 2 : ℝ) * σ = Real.log (6 / 5) := by dsimp only [σ]; ring
      rw [h, Real.exp_log (by norm_num)]
    have hexp_shift_tau : ∀ t : ℝ,
        Real.exp (-(5 / 2 : ℝ) * (t - τ)) = (13 / 10 : ℝ) * Real.exp (-(5 / 2 : ℝ) * t) :=
      fun t ↦ by
        rw [show -(5 / 2 : ℝ) * (t - τ) = (5 / 2 : ℝ) * τ + -(5 / 2 : ℝ) * t by ring,
          Real.exp_add, hexp_tau]
    have hexp_shift_sig : ∀ t : ℝ,
        Real.exp (-(5 / 2 : ℝ) * (t - σ)) = (6 / 5 : ℝ) * Real.exp (-(5 / 2 : ℝ) * t) :=
      fun t ↦ by
        rw [show -(5 / 2 : ℝ) * (t - σ) = (5 / 2 : ℝ) * σ + -(5 / 2 : ℝ) * t by ring,
          Real.exp_add, hexp_sig]
    intro i t
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-(5 / 2 : ℝ) * s))
        (-(5 / 2 : ℝ) * Real.exp (-(5 / 2 : ℝ) * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(5 / 2 : ℝ) * s) (-(5 / 2 : ℝ)) t := by
        simpa using (hasDerivAt_id' t).const_mul (-(5 / 2 : ℝ))
      simpa [mul_comm] using hlin.exp
    fin_cases i <;> dsimp only
    · change HasDerivAt (v (0 : Fin 2))
        (∑ j ∈ Finset.univ.erase (0 : Fin 2),
          commRate 2 ψ x σ τ 0 j t • (v j (t - τ) - v 0 (t - σ))) t
      have herase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
      have hcomm : commRate 2 ψ x σ τ 0 1 t = 1 := by rw [commRate_def]; norm_num [ψ]
      have hrhs : (∑ j ∈ Finset.univ.erase (0 : Fin 2),
            commRate 2 ψ x σ τ 0 j t • (v j (t - τ) - v 0 (t - σ))) =
          (-(5 / 2 : ℝ) * Real.exp (-(5 / 2 : ℝ) * t)) • e0 := by
        rw [herase, Finset.sum_singleton, hcomm, one_smul]
        dsimp only [v]
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hexp_shift_tau, hexp_shift_sig]
        rw [← sub_smul]; congr 1; ring
      rw [hrhs]
      simpa [v] using hexp_d.smul_const e0
    · change HasDerivAt (v (1 : Fin 2))
        (∑ j ∈ Finset.univ.erase (1 : Fin 2),
          commRate 2 ψ x σ τ 1 j t • (v j (t - τ) - v 1 (t - σ))) t
      have herase : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
      have hcomm : commRate 2 ψ x σ τ 1 0 t = 1 := by rw [commRate_def]; norm_num [ψ]
      have hrhs : (∑ j ∈ Finset.univ.erase (1 : Fin 2),
            commRate 2 ψ x σ τ 1 j t • (v j (t - τ) - v 1 (t - σ))) =
          ((5 / 2 : ℝ) * Real.exp (-(5 / 2 : ℝ) * t)) • e0 := by
        rw [herase, Finset.sum_singleton, hcomm, one_smul]
        dsimp only [v]
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hexp_shift_tau, hexp_shift_sig]
        rw [← sub_smul]; congr 1; ring
      rw [hrhs]
      simpa [v] using hexp_d.neg.smul_const e0
  have hwd_x : 0 < Dynamics.windowDiam x τ 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-τ) 0 := ⟨by linarith [hσ_pos, hστ_lt], le_rfl⟩
    have hle := Dynamics.norm_sub_le_windowDiam_of_mem (τ := τ) (n := 0)
      (fun i ↦ (hx_cont i).continuousOn) 1 0
      (by simp only [Nat.cast_zero, zero_mul, zero_sub]; exact h0)
      (by simp only [Nat.cast_zero, zero_mul, zero_sub]; exact h0)
    have hval : ‖x 1 0 - x 0 0‖ = 4 / 5 := by
      dsimp only [x]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, Real.exp_zero,
        mul_one]
      rw [← sub_smul, norm_smul, he0_norm, mul_one]; norm_num
    linarith
  have hwd_v : 0 < Dynamics.windowDiam v τ 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-τ) 0 := ⟨by linarith [hσ_pos, hστ_lt], le_rfl⟩
    have hle := Dynamics.norm_sub_le_windowDiam_of_mem (τ := τ) (n := 0)
      (fun i ↦ (hv_cont i).continuousOn) 0 1
      (by simp only [Nat.cast_zero, zero_mul, zero_sub]; exact h0)
      (by simp only [Nat.cast_zero, zero_mul, zero_sub]; exact h0)
    have hval : ‖v 0 0 - v 1 0‖ = 2 := by
      dsimp only [v]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, Real.exp_zero]
      rw [← sub_smul, norm_smul, he0_norm, mul_one]; norm_num
    linarith
  have hψ_inf : IsInfluenceFn ψ := by
    rw [isInfluenceFn_iff]
    exact ⟨continuousOn_const, fun _ _ ↦ zero_lt_one, fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have hsol : IsSecondOrderDelaySol 2 ψ σ τ x v x v := by
    rw [isSecondOrderDelaySol_iff]
    exact ⟨hσ_pos.le, hστ_lt.le, fun i ↦ (hx_cont i).continuousOn,
      fun i ↦ (hv_cont i).continuousOn, fun i t _ ↦ (hdx i t).hasDerivWithinAt,
      fun i ↦ (hx_cont i).continuousOn, fun i ↦ (hv_cont i).continuousOn,
      fun _ _ _ ↦ ⟨rfl, rfl⟩, fun i t _ ↦ hdx i t, fun i t _ ↦ hdv i t⟩
  have hβ_cond : 4 * τ ≤ β * (2 * Real.exp (-2 * τ) - 1) := by
    dsimp only [β]; linarith [Real.add_one_le_exp (-2 * τ)]
  have hcond : Real.exp (C * τ) * (4 * τ * Real.exp (C * τ) + β * (1 - Real.exp (-2 * τ))) + C ≤
      ψ (Dynamics.windowDiam x τ 0 +
        calWSeq σ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v τ 0 +
        (Real.exp (C * τ) / C) * (1 + β⁻¹ * Real.exp (2 * τ + C * σ) +
          Real.exp (C * τ) * (τ - σ)) *
          calZSeq σ β τ (Nat.ceil (2 * τ / σ)) * Dynamics.windowDiam v τ 0) := by
    have hexp_neg : 247 / 250 ≤ Real.exp (-(C * τ)) := by
      have h1 := Real.add_one_le_exp (-(C * τ))
      dsimp only [C] at h1 ⊢; linarith
    have hexp_Cτ : Real.exp (C * τ) ≤ 250 / 247 := by
      rw [show C * τ = -(-(C * τ)) by ring, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by nlinarith)
    have hexp_neg2τ : 1 - 2 * τ ≤ Real.exp (-2 * τ) := by linarith [Real.add_one_le_exp (-2 * τ)]
    have h1 : 4 * τ * Real.exp (C * τ) + β * (1 - Real.exp (-2 * τ)) ≤
        (12 / 25 : ℝ) * (250 / 247) + (6 / 25 : ℝ) := by
      have hmul1 : 4 * τ * Real.exp (C * τ) ≤ (12 / 25 : ℝ) * (250 / 247) :=
        mul_le_mul (by linarith) hexp_Cτ (Real.exp_pos _).le (by norm_num)
      dsimp only [β]; linarith
    have h2 : Real.exp (C * τ) * (4 * τ * Real.exp (C * τ) + β * (1 - Real.exp (-2 * τ))) ≤
        (250 / 247 : ℝ) * ((12 / 25 : ℝ) * (250 / 247) + (6 / 25 : ℝ)) := by
      have hnonneg : 0 ≤ 4 * τ * Real.exp (C * τ) + β * (1 - Real.exp (-2 * τ)) := by
        have h3 : Real.exp (-2 * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hσ_pos, hστ_lt])
        have h4 : 0 ≤ 4 * τ * Real.exp (C * τ) :=
          mul_nonneg (by linarith [hσ_pos, hστ_lt]) (Real.exp_pos _).le
        dsimp only [β]; linarith
      exact mul_le_mul hexp_Cτ h1 hnonneg (by positivity)
    dsimp only [ψ, C] at h2 ⊢; linarith
  exact ⟨ψ, σ, τ, β, C, x, v, x, v, hσ_pos, hστ_lt, by norm_num, by norm_num,
    hwd_x, hwd_v, hψ_inf, hsol, hβ_cond, hcond⟩

end NonVacuity

end Papers.arxiv_2604_18848
