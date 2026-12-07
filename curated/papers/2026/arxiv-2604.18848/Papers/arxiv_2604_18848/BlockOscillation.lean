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

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2604_18848.DelayedRegularity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Delayed State Separation, Block Oscillation Recurrence, and Initial Window Bounds

Formalizes the delayed state separation estimate (Lemma 3.5), the block oscillation quantities
$\mathcal{D}^k_z$ and their discrete recurrence (Lemma 3.6), the comparison sequence
$Z^k_\sigma$ with its Binet closed form, polynomial representation, and partial-sum identity for
$\mathcal{W}^K_\sigma$, and the initial-interval bound for the Lyapunov--Krasovskii functional
(Lemma 3.7) in `arXiv:2604.18848`.

## Main declarations

* `Papers.arxiv_2604_18848.norm_sub_delayed_le`: Lemma 3.5 (`\label{lem:est_xi_xj}`,
  `\eqref{est_xi_xj}`).
* `Papers.arxiv_2604_18848.blockOsc`, `Papers.arxiv_2604_18848.blockOsc_recurrence`: block
  oscillation $\mathcal{D}^k_z$ and its recurrence (Lemma 3.6).
* `Papers.arxiv_2604_18848.ZSeq_eq_rec`, `Papers.arxiv_2604_18848.ZSeq_closed_form`,
  `Papers.arxiv_2604_18848.ZPoly`, `Papers.arxiv_2604_18848.ZPoly_eval`,
  `Papers.arxiv_2604_18848.calWSeq_eq_sigma_sum`: recurrence `\eqref{recc:ZK}`, Binet formula
  `\eqref{def:ZK}`, polynomial representation, and partial-sum identity for `\eqref{def:W}`.
* `Papers.arxiv_2604_18848.blockOsc_le_ZSeq_mul`,
  `Papers.arxiv_2604_18848.lkFunctional_le_calZSeq`: comparison bound
  $\mathcal{D}^k_z \le Z^k_\sigma \mathcal{D}^0_z$ and Lemma 3.7 (`\label{lem:LyapBound}`,
  `\eqref{eq:LyapBound}`).

## Source correspondence

* `TransReactDelay_April_20_2026.tex`: `\label{lem:est_xi_xj}` (`\eqref{est_xi_xj}`),
  `\eqref{recc:ZK}`, `\eqref{def:ZK}`, polynomial
  remark, `\eqref{def:W}`, and `\label{lem:LyapBound}` (`\eqref{eq:LyapBound}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_18848

open Filter MeasureTheory PaperLib Set

/-! ### 1. Delayed State Separation Estimate -/

section Lemma35

variable {N : ℕ} [NeZero N] {E : Type*}

/-- Delayed state separation estimate for `IsDelayedInteractionSol`: for all `i, j` and
`t ≥ 2 * τ` with `N ≥ 2` and `β > 0`,
`‖z j (t - τ) - z i (t - σ)‖ ≤ d_z(t - τ) + ∫ s in (t - τ)..(t - σ), d_z(s - τ) +
β⁻¹ * exp (2 * τ) * lkFunctional z β τ (t - σ)`. -/
theorem norm_sub_delayed_le (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ β : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) (hβ : 0 < β)
    (i j : Fin N) {t : ℝ} (ht : 2 * τ ≤ t) :
    ‖z j (t - τ) - z i (t - σ)‖ ≤
      Dynamics.configDiam z (t - τ) +
        (∫ s in (t - τ)..(t - σ), Dynamics.configDiam z (s - τ)) +
        β⁻¹ * Real.exp (2 * τ) * lkFunctional z β τ (t - σ) := by
  have hτ : 0 ≤ τ := hz.sigma_nonneg.trans hz.sigma_le_tau
  have ht2τ_nonneg : 0 ≤ t - 2 * τ := sub_nonneg.mpr ht
  have htτ_ge_τ : τ ≤ t - τ := by linarith
  have htτ_nonneg : 0 ≤ t - τ := hτ.trans htτ_ge_τ
  have htτσ : t - τ ≤ t - σ := sub_le_sub_left hz.sigma_le_tau t
  have htσ_nonneg : 0 ≤ t - σ := htτ_nonneg.trans htτσ
  have ht2τ_le_σ : t - 2 * τ ≤ t - σ := by linarith
  have hcont_inner : ContinuousOn (fun s ↦ ∫ r in (s - τ)..(s - σ), maxDzNorm dz r)
      (Set.Icc (t - τ) (t - σ)) :=
    continuousOn_integral_endpoints hz.continuousOn_maxDzNorm
      (continuousOn_id.sub continuousOn_const) (continuousOn_id.sub continuousOn_const)
      (fun s (hs : s ∈ Set.Icc (t - τ) (t - σ)) ↦ by linarith [hs.1, ht2τ_nonneg])
      (fun s (hs : s ∈ Set.Icc (t - τ) (t - σ)) ↦ by
        linarith [hs.1, ht2τ_nonneg, hz.sigma_le_tau])
  have hstep1 : ‖z i (t - τ) - z i (t - σ)‖ ≤
      (∫ s in (t - τ)..(t - σ), Dynamics.configDiam z (s - τ)) +
        ∫ s in (t - τ)..(t - σ), ∫ r in (s - τ)..(s - σ), maxDzNorm dz r := by
    rw [norm_sub_rev]
    calc
      ‖z i (t - σ) - z i (t - τ)‖ ≤ ∫ s in (t - τ)..(t - σ), maxDzNorm dz s :=
        hz.norm_traj_sub_le_integral i htτ_nonneg htτσ
      _ ≤ ∫ s in (t - τ)..(t - σ),
            (Dynamics.configDiam z (s - τ) + ∫ r in (s - τ)..(s - σ), maxDzNorm dz r) :=
          intervalIntegral.integral_mono_on htτσ
            (hz.intervalIntegrable_maxDzNorm htτ_nonneg htτσ)
            ((hz.intervalIntegrable_configDiam_sub htτ_nonneg htτσ).add
              (hcont_inner.intervalIntegrable_of_Icc htτσ)) fun s hs ↦
              maxDzNorm_le_of_delayedInteractionSol hN hz (htτ_ge_τ.trans hs.1)
      _ = (∫ s in (t - τ)..(t - σ), Dynamics.configDiam z (s - τ)) +
            ∫ s in (t - τ)..(t - σ), ∫ r in (s - τ)..(s - σ), maxDzNorm dz r :=
          intervalIntegral.integral_add (hz.intervalIntegrable_configDiam_sub htτ_nonneg htτσ)
            (hcont_inner.intervalIntegrable_of_Icc htτσ)
  have hcont_outer_big : ContinuousOn (fun s ↦ ∫ r in s..(t - σ), maxDzNorm dz r)
      (Set.Icc (t - 2 * τ) (t - σ)) :=
    continuousOn_integral_endpoints hz.continuousOn_maxDzNorm continuousOn_id continuousOn_const
      (fun s (hs : s ∈ Set.Icc (t - 2 * τ) (t - σ)) ↦ ht2τ_nonneg.trans hs.1)
      (fun _ _ ↦ htσ_nonneg)
  have hint_outer_big : IntervalIntegrable (fun s ↦ ∫ r in s..(t - σ), maxDzNorm dz r)
      volume (t - 2 * τ) (t - σ) := hcont_outer_big.intervalIntegrable_of_Icc ht2τ_le_σ
  have hint_max_big := hz.intervalIntegrable_maxDzNorm ht2τ_nonneg ht2τ_le_σ
  have hstep2 : ∫ s in (t - τ)..(t - σ), ∫ r in (s - τ)..(s - σ), maxDzNorm dz r ≤
      ∫ s in (t - 2 * τ)..(t - σ), ∫ r in s..(t - σ), maxDzNorm dz r := by
    have hshift : ∫ s in (t - τ)..(t - σ), ∫ r in (s - τ)..(s - σ), maxDzNorm dz r =
        ∫ u in (t - 2 * τ)..(t - τ - σ), ∫ r in u..(u + τ - σ), maxDzNorm dz r := by
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun u ↦ ∫ r in u..(u + τ - σ), maxDzNorm dz r) τ (a := t - τ) (b := t - σ)
      have heq_fn : (fun s ↦ ∫ r in (s - τ)..(s - σ), maxDzNorm dz r) =
          (fun s ↦ ∫ r in (s - τ)..(s - τ + τ - σ), maxDzNorm dz r) := by
        ext s; congr 2; ring
      rw [heq_fn, hcomp]; congr 1 <;> ring
    rw [hshift]
    have hcont_u : ContinuousOn (fun u ↦ ∫ r in u..(u + τ - σ), maxDzNorm dz r)
        (Set.Icc (t - 2 * τ) (t - τ - σ)) :=
      (continuousOn_integral_endpoints hz.continuousOn_maxDzNorm
        continuousOn_id (continuousOn_id.add continuousOn_const)
        (fun u (hu : u ∈ Set.Icc (t - 2 * τ) (t - τ - σ)) ↦ ht2τ_nonneg.trans hu.1)
        (fun u (hu : u ∈ Set.Icc (t - 2 * τ) (t - τ - σ)) ↦ by
          change 0 ≤ u + (τ - σ)
          linarith [hu.1, ht2τ_nonneg, hz.sigma_le_tau])).congr
        fun u _ ↦ by dsimp only [id, Pi.add_apply]; congr 2; ring
    have hmono_u : ∫ u in (t - 2 * τ)..(t - τ - σ), ∫ r in u..(u + τ - σ), maxDzNorm dz r ≤
        ∫ u in (t - 2 * τ)..(t - τ - σ), ∫ r in u..(t - σ), maxDzNorm dz r :=
      intervalIntegral.integral_mono_on (by linarith)
        (hcont_u.intervalIntegrable_of_Icc (by linarith))
        ((hcont_outer_big.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
          (by linarith)) fun u hu ↦ by
          have hu1 : t - 2 * τ ≤ u := hu.1
          have hu2 : u ≤ t - τ - σ := hu.2
          exact intervalIntegral.integral_mono_interval le_rfl (by linarith [hz.sigma_le_tau])
            (by linarith [hu2, hz.sigma_nonneg])
            (Filter.Eventually.of_forall fun r ↦ maxDzNorm_nonneg dz r)
            (hint_max_big.mono_set (by
              rw [uIcc_of_le (by linarith [hz.sigma_le_tau]), uIcc_of_le ht2τ_le_σ]
              exact Set.Icc_subset_Icc_left hu1))
    exact hmono_u.trans (integral_le_integral_sub_of_nonneg hint_outer_big
      (show t - 2 * τ ≤ t - τ - σ by linarith [hz.sigma_nonneg, hz.sigma_le_tau])
      (show t - τ - σ ≤ t - σ by linarith [hz.sigma_nonneg, hz.sigma_le_tau])
      fun _ hu ↦ integral_maxDzNorm_nonneg dz hu.2)
  have hF_lower : β * Real.exp (-2 * τ) *
      (∫ s in (t - 2 * τ)..(t - σ), ∫ r in s..(t - σ), maxDzNorm dz r) ≤
      lkFunctional z β τ (t - σ) := by
    rw [hz.lkFunctional_eq_maxDzNorm β htσ_nonneg]
    have hlo : max 0 (t - σ - 2 * τ) ≤ t - 2 * τ :=
      max_le ht2τ_nonneg (by linarith [hz.sigma_nonneg])
    have hcont_seg := continuousOn_integral_endpoints hz.continuousOn_maxDzNorm
      continuousOn_id continuousOn_const
      (fun s (hs : s ∈ Set.Icc (max 0 (t - σ - 2 * τ)) (t - σ)) ↦ (le_max_left 0 _).trans hs.1)
      (fun _ _ ↦ htσ_nonneg)
    have hint_outer : IntervalIntegrable
        (fun s ↦ Real.exp (-(t - σ - s)) * ∫ r in s..(t - σ), maxDzNorm dz r) volume
        (max 0 (t - σ - 2 * τ)) (t - σ) :=
      ((by fun_prop : ContinuousOn (fun s ↦ Real.exp (-(t - σ - s)))
        (Set.Icc (max 0 (t - σ - 2 * τ)) (t - σ))).mul
        hcont_seg).intervalIntegrable_of_Icc (hlo.trans ht2τ_le_σ)
    have h1 : Real.exp (-2 * τ) *
          (∫ s in (t - 2 * τ)..(t - σ), ∫ r in s..(t - σ), maxDzNorm dz r) ≤
        ∫ s in (t - 2 * τ)..(t - σ),
          Real.exp (-(t - σ - s)) * ∫ r in s..(t - σ), maxDzNorm dz r := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht2τ_le_σ (hint_outer_big.const_mul _)
        (hint_outer.mono_set (by
          rw [uIcc_of_le ht2τ_le_σ, uIcc_of_le (hlo.trans ht2τ_le_σ)]
          exact Set.Icc_subset_Icc_left hlo))
        fun s hs ↦ by
          have hs1 : t - 2 * τ ≤ s := hs.1
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by linarith [hs1, hz.sigma_nonneg]))
            (integral_maxDzNorm_nonneg dz hs.2)
    have h2 := integral_sub_le_integral_of_nonneg hint_outer hlo ht2τ_le_σ
      fun _ hs ↦ mul_nonneg (Real.exp_nonneg _)
        (integral_maxDzNorm_nonneg dz (hs.2.trans ht2τ_le_σ))
    have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) hβ.le
    rw [← mul_assoc] at hmul
    linarith [Dynamics.configDiam_nonneg z (t - σ)]
  have hstep3 : ∫ s in (t - 2 * τ)..(t - σ), ∫ r in s..(t - σ), maxDzNorm dz r ≤
      β⁻¹ * Real.exp (2 * τ) * lkFunctional z β τ (t - σ) := by
    have hhmul := mul_le_mul_of_nonneg_left hF_lower
      (mul_pos (inv_pos.mpr hβ) (Real.exp_pos (2 * τ))).le
    have hcancel : (β⁻¹ * Real.exp (2 * τ)) * (β * Real.exp (-2 * τ)) = 1 := by
      have hexp : Real.exp (2 * τ) * Real.exp (-2 * τ) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc
        (β⁻¹ * Real.exp (2 * τ)) * (β * Real.exp (-2 * τ))
          = (β⁻¹ * β) * (Real.exp (2 * τ) * Real.exp (-2 * τ)) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hβ.ne', hexp, mul_one]
    rw [← mul_assoc, hcancel, one_mul] at hhmul
    exact hhmul
  have htri : ‖z j (t - τ) - z i (t - σ)‖ ≤
      Dynamics.configDiam z (t - τ) + ‖z i (t - τ) - z i (t - σ)‖ := by
    have h : z j (t - τ) - z i (t - σ) =
        (z j (t - τ) - z i (t - τ)) + (z i (t - τ) - z i (t - σ)) := by abel
    calc
      ‖z j (t - τ) - z i (t - σ)‖
        = ‖(z j (t - τ) - z i (t - τ)) + (z i (t - τ) - z i (t - σ))‖ := by rw [h]
      _ ≤ ‖z j (t - τ) - z i (t - τ)‖ + ‖z i (t - τ) - z i (t - σ)‖ := norm_add_le _ _
      _ ≤ Dynamics.configDiam z (t - τ) + ‖z i (t - τ) - z i (t - σ)‖ :=
          add_le_add_left (Dynamics.norm_sub_le_configDiam z (t - τ) j i) _
  linarith

end Lemma35

/-! ### 2. Block Oscillation and Discrete Recurrence -/

section BlockOscillation

variable {N : ℕ} [NeZero N] {E : Type*}

/-- Block oscillation $\mathcal{D}^k_z$ for $k \ge 0$, with $\mathcal{D}^0_z$ given by
`Dynamics.windowDiam z τ 0` on $[-\tau, 0]$ and $\mathcal{D}^{k+1}_z$ taking the supremum of
$\|z_i(s) - z_j(t)\|$ over $s \in [-\tau, (k+1)\sigma]$ and $t \in [k\sigma, (k+1)\sigma]$. -/
noncomputable def blockOsc [SeminormedAddCommGroup E] (z : Fin N → ℝ → E) (σ τ : ℝ) : ℕ → ℝ
  | 0 => Dynamics.windowDiam z τ 0
  | k + 1 =>
      (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun p ↦ sSup ((fun q : ℝ × ℝ ↦ ‖z p.1 q.1 - z p.2 q.2‖) ''
          (Set.Icc (-τ) (((k + 1 : ℕ) : ℝ) * σ) ×ˢ
            Set.Icc ((k : ℝ) * σ) (((k + 1 : ℕ) : ℝ) * σ)))

/-- Zero-step evaluation of `blockOsc`. -/
@[simp] theorem blockOsc_zero [SeminormedAddCommGroup E] (z : Fin N → ℝ → E) (σ τ : ℝ) :
    blockOsc z σ τ 0 = Dynamics.windowDiam z τ 0 := by rfl

/-- Successor-step unfolding of `blockOsc`. -/
theorem blockOsc_succ [SeminormedAddCommGroup E] (z : Fin N → ℝ → E) (σ τ : ℝ) (k : ℕ) :
    blockOsc z σ τ (k + 1) =
      (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun p ↦ sSup ((fun q : ℝ × ℝ ↦ ‖z p.1 q.1 - z p.2 q.2‖) ''
          (Set.Icc (-τ) (((k + 1 : ℕ) : ℝ) * σ) ×ˢ
            Set.Icc ((k : ℝ) * σ) (((k + 1 : ℕ) : ℝ) * σ))) := by rfl

/-- Nonnegativity of `blockOsc`. -/
@[simp, grind .]
theorem blockOsc_nonneg [SeminormedAddCommGroup E] (z : Fin N → ℝ → E) (σ τ : ℝ) (k : ℕ) :
    0 ≤ blockOsc z σ τ k := by
  cases k with
  | zero => exact Dynamics.windowDiam_nonneg z τ 0
  | succ k =>
      have hs : 0 ≤ sSup ((fun q : ℝ × ℝ ↦ ‖z (0 : Fin N) q.1 - z (0 : Fin N) q.2‖) ''
          (Set.Icc (-τ) (((k + 1 : ℕ) : ℝ) * σ) ×ˢ
            Set.Icc ((k : ℝ) * σ) (((k + 1 : ℕ) : ℝ) * σ))) :=
        Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
      rw [blockOsc_succ]
      exact hs.trans (Finset.le_sup' (b := ((0 : Fin N), (0 : Fin N)))
        (fun p : Fin N × Fin N ↦ sSup ((fun q : ℝ × ℝ ↦ ‖z p.1 q.1 - z p.2 q.2‖) ''
          (Set.Icc (-τ) (((k + 1 : ℕ) : ℝ) * σ) ×ˢ
            Set.Icc ((k : ℝ) * σ) (((k + 1 : ℕ) : ℝ) * σ))))
        (Finset.mem_product.mpr ⟨Finset.mem_univ (0 : Fin N), Finset.mem_univ (0 : Fin N)⟩))

/-- Pairwise difference bound on `[-τ, 0]` by the initial window diameter
`Dynamics.windowDiam z τ 0`. -/
theorem norm_sub_le_windowDiam_zero [SeminormedAddCommGroup E]
    {z : Fin N → ℝ → E} {τ : ℝ} (hz : ∀ i, ContinuousOn (z i) (Set.Ici (-τ)))
    (i j : Fin N) {s t : ℝ} (hs : s ∈ Set.Icc (-τ) 0) (ht : t ∈ Set.Icc (-τ) 0) :
    ‖z i s - z j t‖ ≤ Dynamics.windowDiam z τ 0 :=
  Dynamics.norm_sub_le_windowDiam_of_mem (τ := τ) (n := 0)
    (fun l ↦ (hz l).mono fun (x : ℝ)
      (hx : x ∈ Set.Icc (((0 : ℕ) : ℝ) * τ - τ) (((0 : ℕ) : ℝ) * τ)) ↦ by
        simp only [Nat.cast_zero, zero_mul, zero_sub] at hx; exact hx.1)
    i j (by simp only [Nat.cast_zero, zero_mul, zero_sub]; exact hs)
    (by simp only [Nat.cast_zero, zero_mul, zero_sub]; exact ht)

/-- Pairwise difference bound for `s ∈ [-τ, (k + 1) * σ]` and `t ∈ [k * σ, (k + 1) * σ]` by
`blockOsc z σ τ (k + 1)`. -/
theorem norm_sub_le_blockOsc_succ [SeminormedAddCommGroup E]
    {z : Fin N → ℝ → E} {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hz : ∀ i, ContinuousOn (z i) (Set.Ici (-τ)))
    (k : ℕ) (i j : Fin N) {s t : ℝ} (hs : s ∈ Set.Icc (-τ) (((k + 1 : ℕ) : ℝ) * σ))
    (ht : t ∈ Set.Icc ((k : ℝ) * σ) (((k + 1 : ℕ) : ℝ) * σ)) :
    ‖z i s - z j t‖ ≤ blockOsc z σ τ (k + 1) := by
  rw [blockOsc_succ]
  let S : Set (ℝ × ℝ) := Set.Icc (-τ) (((k + 1 : ℕ) : ℝ) * σ) ×ˢ
    Set.Icc ((k : ℝ) * σ) (((k + 1 : ℕ) : ℝ) * σ)
  have hcomp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hbdd : BddAbove ((fun q : ℝ × ℝ ↦ ‖z i q.1 - z j q.2‖) '' S) :=
    hcomp.bddAbove_image
      (((hz i).comp continuousOn_fst fun (q : ℝ × ℝ) (hq : q ∈ S) ↦ hq.1.1).sub
        ((hz j).comp continuousOn_snd fun (q : ℝ × ℝ) (hq : q ∈ S) ↦
          (neg_nonpos.mpr hτ).trans ((mul_nonneg (Nat.cast_nonneg k) hσ).trans hq.2.1))).norm
  exact (le_csSup hbdd ⟨(s, t), ⟨hs, ht⟩, rfl⟩).trans
    (Finset.le_sup' (b := (i, j))
      (fun p : Fin N × Fin N ↦ sSup ((fun q : ℝ × ℝ ↦ ‖z p.1 q.1 - z p.2 q.2‖) '' S))
      (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩))

/-- Upper-bound characterization of `blockOsc z σ τ (k + 1)`. -/
theorem blockOsc_succ_le_iff [SeminormedAddCommGroup E]
    {z : Fin N → ℝ → E} {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hz : ∀ i, ContinuousOn (z i) (Set.Ici (-τ))) (k : ℕ) {C : ℝ} :
    blockOsc z σ τ (k + 1) ≤ C ↔
      ∀ i j : Fin N, ∀ s ∈ Set.Icc (-τ) (((k + 1 : ℕ) : ℝ) * σ),
        ∀ t ∈ Set.Icc ((k : ℝ) * σ) (((k + 1 : ℕ) : ℝ) * σ), ‖z i s - z j t‖ ≤ C := by
  refine ⟨fun h i j s hs t ht ↦ (norm_sub_le_blockOsc_succ hσ hτ hz k i j hs ht).trans h,
    fun h ↦ ?_⟩
  rw [blockOsc_succ]
  refine Finset.sup'_le _ _ fun p _ ↦ csSup_le ?_ ?_
  · have h1 : ((k + 1 : ℕ) : ℝ) * σ ∈ Set.Icc (-τ) (((k + 1 : ℕ) : ℝ) * σ) :=
      ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)], le_rfl⟩
    have h2 : ((k + 1 : ℕ) : ℝ) * σ ∈ Set.Icc ((k : ℝ) * σ) (((k + 1 : ℕ) : ℝ) * σ) :=
      ⟨by push_cast; nlinarith, le_rfl⟩
    exact ⟨_, (((k + 1 : ℕ) : ℝ) * σ, ((k + 1 : ℕ) : ℝ) * σ), ⟨h1, h2⟩, rfl⟩
  · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩; exact h p.1 p.2 s hs t ht

/-- On each block `[k * σ, (k + 1) * σ]`, the maximum agent speed `maxDzNorm dz t` is bounded
above by `blockOsc z σ τ k`. -/
theorem maxDzNorm_le_blockOsc (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ}
    {z dz : Fin N → ℝ → E} (hz : IsDelayedInteractionSol N a σ τ z dz)
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc ((k : ℝ) * σ) (((k + 1 : ℕ) : ℝ) * σ)) :
    maxDzNorm dz t ≤ blockOsc z σ τ k := by
  have hτ : 0 ≤ τ := hz.sigma_nonneg.trans hz.sigma_le_tau
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg k) hz.sigma_nonneg).trans ht.1
  rw [maxDzNorm_le_iff]; intro i
  have hpair : ∀ j : Fin N, ‖z j (t - τ) - z i (t - σ)‖ ≤ blockOsc z σ τ k := fun j ↦ by
    cases k with
    | zero =>
        have ht1 : 0 ≤ t ∧ t ≤ σ := by simpa using ht
        rw [blockOsc_zero]
        exact norm_sub_le_windowDiam_zero hz.continuousOn_traj j i
          ⟨by linarith [ht1.1], by linarith [ht1.2, hz.sigma_le_tau]⟩
          ⟨by linarith [ht1.1, hz.sigma_le_tau], by linarith [ht1.2, hz.sigma_nonneg]⟩
    | succ n =>
        have h1 := ht.1; have h2 := ht.2; push_cast at h1 h2
        refine norm_sub_le_blockOsc_succ hz.sigma_nonneg hτ hz.continuousOn_traj n j i ?_ ?_
        · push_cast
          exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) n], by nlinarith [hz.sigma_le_tau]⟩
        · push_cast
          exact ⟨by nlinarith [hz.sigma_le_tau], by nlinarith [hz.sigma_nonneg]⟩
  calc
    ‖dz i t‖ = ‖∑ j ∈ Finset.univ.erase i, a i j t • (z j (t - τ) - z i (t - σ))‖ := by
        rw [hz.dz_eq i ht0]
    _ ≤ ∑ j ∈ Finset.univ.erase i, a i j t * ‖z j (t - τ) - z i (t - σ)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hz.weight_nonneg i j ht0)])
    _ ≤ (∑ j ∈ Finset.univ.erase i, a i j t) * blockOsc z σ τ k := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hpair j) (hz.weight_nonneg i j ht0)
    _ ≤ 1 * blockOsc z σ τ k :=
        mul_le_mul_of_nonneg_right (sum_erase_weight_le_one hN hz i ht0)
          (blockOsc_nonneg z σ τ k)
    _ = blockOsc z σ τ k := one_mul _

private lemma integral_maxDzNorm_le_sum_blockOsc (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ}
    {z dz : Fin N → ℝ → E} (hz : IsDelayedInteractionSol N a σ τ z dz) (n : ℕ) :
    ∫ r in 0..((n : ℝ) * σ), maxDzNorm dz r ≤ σ * ∑ k ∈ Finset.range n, blockOsc z σ τ k := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hn0 : 0 ≤ (n : ℝ) * σ := mul_nonneg (Nat.cast_nonneg n) hz.sigma_nonneg
      have hn1 : (n : ℝ) * σ ≤ ((n + 1 : ℕ) : ℝ) * σ := by push_cast; nlinarith [hz.sigma_nonneg]
      have h1 := hz.intervalIntegrable_maxDzNorm le_rfl hn0
      have h2 := hz.intervalIntegrable_maxDzNorm hn0 hn1
      have hstep : ∫ r in ((n : ℝ) * σ)..(((n + 1 : ℕ) : ℝ) * σ), maxDzNorm dz r ≤
          σ * blockOsc z σ τ n := by
        calc
          ∫ r in ((n : ℝ) * σ)..(((n + 1 : ℕ) : ℝ) * σ), maxDzNorm dz r
            ≤ ∫ _r in ((n : ℝ) * σ)..(((n + 1 : ℕ) : ℝ) * σ), blockOsc z σ τ n :=
              intervalIntegral.integral_mono_on hn1 h2 intervalIntegrable_const
                fun r hr ↦ maxDzNorm_le_blockOsc hN hz n hr
          _ = σ * blockOsc z σ τ n := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              have hlen : (((n + 1 : ℕ) : ℝ) * σ) - ((n : ℝ) * σ) = σ := by push_cast; ring
              rw [hlen]
      rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) h1 h2,
        Finset.sum_range_succ, mul_add]
      linarith

/-- Discrete block oscillation recurrence: for any `IsDelayedInteractionSol` with `N ≥ 2` and all
`K ≥ 1`,
`blockOsc z σ τ K ≤ windowDiam z τ 0 + (1 + σ) * blockOsc z σ τ (K - 1) +
σ * ∑ k ∈ Finset.range K, blockOsc z σ τ k`. -/
theorem blockOsc_recurrence (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) {K : ℕ} (hK : 1 ≤ K) :
    blockOsc z σ τ K ≤
      Dynamics.windowDiam z τ 0 + (1 + σ) * blockOsc z σ τ (K - 1) +
        σ * ∑ k ∈ Finset.range K, blockOsc z σ τ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  simp only [Nat.succ_sub_one]
  have hτ : 0 ≤ τ := hz.sigma_nonneg.trans hz.sigma_le_tau
  have hm0 : 0 ≤ (m : ℝ) * σ := mul_nonneg (Nat.cast_nonneg m) hz.sigma_nonneg
  have hm1 : (m : ℝ) * σ ≤ ((m + 1 : ℕ) : ℝ) * σ := by push_cast; nlinarith [hz.sigma_nonneg]
  rw [blockOsc_succ_le_iff hz.sigma_nonneg hτ hz.continuousOn_traj m]
  intro j i t ht s hs
  have hterm1 : ‖z j t - z j 0‖ ≤
      Dynamics.windowDiam z τ 0 + σ * ∑ k ∈ Finset.range (m + 1), blockOsc z σ τ k := by
    rcases le_or_gt t 0 with ht_le0 | ht_gt0
    · have h0 := norm_sub_le_windowDiam_zero hz.continuousOn_traj j j
        ⟨ht.1, ht_le0⟩ ⟨by linarith, le_rfl⟩
      have hsum_nonneg : 0 ≤ σ * ∑ k ∈ Finset.range (m + 1), blockOsc z σ τ k :=
        mul_nonneg hz.sigma_nonneg (Finset.sum_nonneg fun k _ ↦ blockOsc_nonneg z σ τ k)
      linarith
    · have h1 : ‖z j t - z j 0‖ ≤ ∫ r in 0..(((m + 1 : ℕ) : ℝ) * σ), maxDzNorm dz r :=
        (hz.norm_traj_sub_le_integral j le_rfl ht_gt0.le).trans
          (intervalIntegral.integral_mono_interval le_rfl ht_gt0.le ht.2
            (Filter.Eventually.of_forall fun r ↦ maxDzNorm_nonneg dz r)
            (hz.intervalIntegrable_maxDzNorm le_rfl (hm0.trans hm1)))
      have h2 := integral_maxDzNorm_le_sum_blockOsc hN hz (m + 1)
      linarith [Dynamics.windowDiam_nonneg z τ 0]
  have hterm2 : ‖z j 0 - z i ((m : ℝ) * σ)‖ ≤ blockOsc z σ τ m := by
    cases m with
    | zero =>
        simp only [Nat.cast_zero, zero_mul, blockOsc_zero]
        exact norm_sub_le_windowDiam_zero hz.continuousOn_traj j i
          ⟨by linarith, le_rfl⟩ ⟨by linarith, le_rfl⟩
    | succ n =>
        refine norm_sub_le_blockOsc_succ hz.sigma_nonneg hτ hz.continuousOn_traj n j i ?_ ?_
        · exact ⟨by linarith, mul_nonneg (Nat.cast_nonneg _) hz.sigma_nonneg⟩
        · exact ⟨by push_cast; nlinarith [hz.sigma_nonneg], le_rfl⟩
  have hterm3 : ‖z i ((m : ℝ) * σ) - z i s‖ ≤ σ * blockOsc z σ τ m := by
    have hint_max_m := hz.intervalIntegrable_maxDzNorm hm0 hm1
    rw [norm_sub_rev]
    calc
      ‖z i s - z i ((m : ℝ) * σ)‖ ≤ ∫ u in ((m : ℝ) * σ)..s, maxDzNorm dz u :=
        hz.norm_traj_sub_le_integral i hm0 hs.1
      _ ≤ ∫ u in ((m : ℝ) * σ)..(((m + 1 : ℕ) : ℝ) * σ), maxDzNorm dz u :=
          intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
            (Filter.Eventually.of_forall fun u ↦ maxDzNorm_nonneg dz u) hint_max_m
      _ ≤ ∫ _u in ((m : ℝ) * σ)..(((m + 1 : ℕ) : ℝ) * σ), blockOsc z σ τ m :=
          intervalIntegral.integral_mono_on hm1 hint_max_m intervalIntegrable_const
            fun u hu ↦ maxDzNorm_le_blockOsc hN hz m hu
      _ = σ * blockOsc z σ τ m := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hlen : (((m + 1 : ℕ) : ℝ) * σ) - ((m : ℝ) * σ) = σ := by push_cast; ring
          rw [hlen]
  have htri := norm_sub_three_le (z j t) (z j 0) (z i ((m : ℝ) * σ)) (z i s)
  linarith

end BlockOscillation

/-! ### 3. Comparison Sequence Properties and Polynomial Representation -/

section ComparisonSequence

/-- Sum-recurrence identity for `ZSeq`: for all `σ : ℝ` and `K ≥ 1`,
`ZSeq σ K = ZSeq σ 0 + (1 + σ) * ZSeq σ (K - 1) + σ * ∑ k ∈ Finset.range K, ZSeq σ k`. -/
theorem ZSeq_eq_rec (σ : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ZSeq σ K = ZSeq σ 0 + (1 + σ) * ZSeq σ (K - 1) + σ * ∑ k ∈ Finset.range K, ZSeq σ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  simp only [Nat.succ_sub_one]
  induction m with
  | zero =>
      change ZSeq σ 1 = ZSeq σ 0 + (1 + σ) * ZSeq σ 0 + σ * ∑ k ∈ Finset.range 1, ZSeq σ k
      simp only [Finset.range_one, Finset.sum_singleton, ZSeq_zero, ZSeq_one]; ring
  | succ m ih =>
      have ih' : ZSeq σ (m + 1) =
          ZSeq σ 0 + (1 + σ) * ZSeq σ m + σ * ∑ k ∈ Finset.range (m + 1), ZSeq σ k :=
        ih (by omega)
      change ZSeq σ (m + 2) =
        ZSeq σ 0 + (1 + σ) * ZSeq σ (m + 1) + σ * ∑ k ∈ Finset.range (m + 2), ZSeq σ k
      rw [ZSeq_succ_succ, Finset.sum_range_succ, ih']; ring

private lemma ZSeq_nonneg_and_step {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) :
    0 ≤ ZSeq σ k ∧ ZSeq σ k ≤ ZSeq σ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      cases k with
      | zero => simp only [Nat.zero_add, ZSeq_zero, ZSeq_one]; exact ⟨zero_le_one, by linarith⟩
      | succ m =>
          have hrec1 : ZSeq σ (m + 1) =
              ZSeq σ 0 + (1 + σ) * ZSeq σ m + σ * ∑ k ∈ Finset.range (m + 1), ZSeq σ k :=
            ZSeq_eq_rec σ (show 1 ≤ m + 1 by omega)
          have hrec2 : ZSeq σ (m + 2) =
              ZSeq σ 0 + (1 + σ) * ZSeq σ (m + 1) + σ * ∑ k ∈ Finset.range (m + 2), ZSeq σ k :=
            ZSeq_eq_rec σ (show 1 ≤ m + 2 by omega)
          rw [Finset.sum_range_succ] at hrec2
          obtain ⟨hm0, hm_step⟩ := ih m (Nat.lt_succ_self m)
          have hm1 : 0 ≤ ZSeq σ (m + 1) := hm0.trans hm_step
          refine ⟨hm1, ?_⟩
          have hdiff : ZSeq σ (m + 2) - ZSeq σ (m + 1) =
              (1 + σ) * (ZSeq σ (m + 1) - ZSeq σ m) + σ * ZSeq σ (m + 1) := by linarith
          nlinarith

/-- Nonnegativity of `ZSeq σ k` for `0 ≤ σ`. -/
theorem ZSeq_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) : 0 ≤ ZSeq σ k :=
  (ZSeq_nonneg_and_step hσ k).1

/-- Monotonicity of `k ↦ ZSeq σ k` for `0 ≤ σ`. -/
theorem ZSeq_mono {σ : ℝ} (hσ : 0 ≤ σ) : Monotone (ZSeq σ) :=
  monotone_nat_of_le_succ fun k ↦ (ZSeq_nonneg_and_step hσ k).2

/-- Closed-form Binet formula for `ZSeq σ k` when `0 < σ`. -/
theorem ZSeq_closed_form {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ZSeq σ k =
      (1 / (2 * Real.sqrt (σ * (1 + σ)))) *
        (((1 + σ) + Real.sqrt (σ * (1 + σ))) ^ (k + 1) -
          ((1 + σ) - Real.sqrt (σ * (1 + σ))) ^ (k + 1)) := by
  let r : ℝ := Real.sqrt (σ * (1 + σ))
  have hr_sq : r ^ 2 = σ * (1 + σ) := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have h2r : 2 * r ≠ 0 := by positivity
  let α : ℝ := (1 + σ) + r
  let β : ℝ := (1 + σ) - r
  have hα_sq : α ^ 2 = (1 + σ) * (2 * α - 1) := by dsimp only [α]; linear_combination hr_sq
  have hβ_sq : β ^ 2 = (1 + σ) * (2 * β - 1) := by dsimp only [β]; linear_combination hr_sq
  induction k using Nat.twoStepInduction with
  | zero =>
      rw [ZSeq_zero]
      have hdiff : α ^ (0 + 1) - β ^ (0 + 1) = 2 * r := by dsimp only [α, β, r]; ring
      rw [hdiff]; dsimp only [r]; field_simp [h2r]
  | one =>
      rw [ZSeq_one]
      have hdiff : α ^ (1 + 1) - β ^ (1 + 1) = (2 * r) * (2 * (1 + σ)) := by
        dsimp only [α, β, r]; ring
      rw [hdiff]; dsimp only [r]; field_simp [h2r]
  | more k ih0 ih1 =>
      rw [ZSeq_succ_succ, ih1, ih0]
      have hα_pow : α ^ (k + 3) = α ^ 2 * α ^ (k + 1) := by ring
      have hβ_pow : β ^ (k + 3) = β ^ 2 * β ^ (k + 1) := by ring
      have hα_mid : α ^ (k + 2) = α * α ^ (k + 1) := by ring
      have hβ_mid : β ^ (k + 2) = β * β ^ (k + 1) := by ring
      calc
        (1 + σ) *
            (2 * ((1 / (2 * r)) * (α ^ (k + 2) - β ^ (k + 2))) -
              (1 / (2 * r)) * (α ^ (k + 1) - β ^ (k + 1)))
          = (1 / (2 * r)) *
              ((1 + σ) * (2 * α - 1) * α ^ (k + 1) -
                (1 + σ) * (2 * β - 1) * β ^ (k + 1)) := by
            rw [hα_mid, hβ_mid]; ring
        _ = (1 / (2 * r)) * (α ^ (k + 3) - β ^ (k + 3)) := by
            rw [← hα_sq, ← hβ_sq, ← hα_pow, ← hβ_pow]

/-- Real polynomial in `σ` whose evaluation recovers the comparison sequence `ZSeq σ k`. -/
noncomputable def ZPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 2 * (1 + Polynomial.X)
  | k + 2 => (1 + Polynomial.X) * (2 * ZPoly (k + 1) - ZPoly k)

/-- Base value `ZPoly 0 = 1`. -/
theorem ZPoly_zero : ZPoly 0 = 1 := by rfl

/-- First-step value `ZPoly 1 = 2 * (1 + Polynomial.X)`. -/
theorem ZPoly_one : ZPoly 1 = 2 * (1 + Polynomial.X) := by rfl

/-- Second-order recurrence for `ZPoly`. -/
theorem ZPoly_succ_succ (k : ℕ) :
    ZPoly (k + 2) = (1 + Polynomial.X) * (2 * ZPoly (k + 1) - ZPoly k) := by rfl

/-- Evaluating `ZPoly k` at `σ : ℝ` yields `ZSeq σ k`. -/
@[simp]
theorem ZPoly_eval (k : ℕ) (σ : ℝ) : (ZPoly k).eval σ = ZSeq σ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [ZPoly_zero, ZSeq_zero]
  | one => simp [ZPoly_one, ZSeq_one]
  | more k ih0 ih1 =>
      rw [ZPoly_succ_succ, ZSeq_succ_succ]
      simp [ih0, ih1]

/-- Partial-sum identity connecting `calWSeq σ K` and `σ * ∑ k ∈ Finset.Ico 1 K, ZSeq σ k` for
`K ≥ 1`. -/
theorem calWSeq_eq_sigma_sum (σ : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    σ * ∑ k ∈ Finset.Ico 1 K, ZSeq σ k = calWSeq σ K := by
  have hrec := ZSeq_eq_rec σ hK
  have hsplit : ∑ k ∈ Finset.range K, ZSeq σ k = ZSeq σ 0 + ∑ k ∈ Finset.Ico 1 K, ZSeq σ k := by
    rw [Finset.range_eq_Ico, ← Finset.sum_eq_sum_Ico_succ_bot hK]
  rw [hsplit, ZSeq_zero] at hrec
  rw [calWSeq_def]
  linarith

/-- Block partition lemma: any `r ∈ [0, K * σ]` with `1 ≤ K` lies in `[k * σ, (k + 1) * σ]` for
some `k < K`. -/
theorem exists_block_of_le_mul {σ r : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hr0 : 0 ≤ r) (hrK : r ≤ (K : ℝ) * σ) :
    ∃ k < K, r ∈ Set.Icc ((k : ℝ) * σ) (((k + 1 : ℕ) : ℝ) * σ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  induction m with
  | zero =>
      simp only [Nat.succ_eq_add_one, Nat.zero_add, Nat.cast_one, one_mul] at hrK
      refine ⟨0, Nat.zero_lt_succ 0, ?_⟩; simpa using ⟨hr0, hrK⟩
  | succ m ih =>
      rcases le_or_gt r (((m + 1 : ℕ) : ℝ) * σ) with hle | hgt
      · obtain ⟨k, hk_lt, hk_mem⟩ := ih (by omega) hle
        exact ⟨k, Nat.lt_succ_of_lt hk_lt, hk_mem⟩
      · exact ⟨m + 1, Nat.lt_succ_self (m + 1), ⟨hgt.le, hrK⟩⟩

private lemma one_sub_one_add_mul_exp_neg_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    1 - (1 + u) * Real.exp (-u) ≤ 1 - (1 + v) * Real.exp (-v) := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s ↦ 1 - (1 + s) * Real.exp (-s)) (x * Real.exp (-x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-x)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    exact ((hasDerivAt_const x (1 : ℝ)).sub (h1.mul h2)).congr_deriv (by ring)
  exact monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      have hx_pos : 0 < x := by simpa [interior_Ici] using hx
      rw [(hderiv x (interior_subset hx)).deriv]
      exact mul_nonneg hx_pos.le (Real.exp_nonneg _))
    hu (hu.trans huv) huv

end ComparisonSequence

/-! ### 4. Initial-Interval Lyapunov--Krasovskii Bound -/

section Lemma37

variable {N : ℕ} [NeZero N] {E : Type*}

/-- Comparison bound `blockOsc z σ τ k ≤ ZSeq σ k * Dynamics.windowDiam z τ 0` for all `k`. -/
theorem blockOsc_le_ZSeq_mul (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) (k : ℕ) :
    blockOsc z σ τ k ≤ ZSeq σ k * Dynamics.windowDiam z τ 0 := by
  have hD0 : 0 ≤ Dynamics.windowDiam z τ 0 := Dynamics.windowDiam_nonneg z τ 0
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      cases k with
      | zero => simp [blockOsc_zero, ZSeq_zero]
      | succ m =>
          have hrec := blockOsc_recurrence hN hz (show 1 ≤ m + 1 by omega)
          simp only [Nat.add_sub_cancel] at hrec
          have hih_m := ih m (Nat.lt_succ_self m)
          have hih_sum : ∑ j ∈ Finset.range (m + 1), blockOsc z σ τ j ≤
              (∑ j ∈ Finset.range (m + 1), ZSeq σ j) * Dynamics.windowDiam z τ 0 := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j hj ↦ ih j (Finset.mem_range.mp hj)
          have hZrec := ZSeq_eq_rec σ (show 1 ≤ m + 1 by omega)
          simp only [Nat.add_sub_cancel, ZSeq_zero] at hZrec
          calc
            blockOsc z σ τ (m + 1)
              ≤ Dynamics.windowDiam z τ 0 + (1 + σ) * blockOsc z σ τ m +
                  σ * ∑ j ∈ Finset.range (m + 1), blockOsc z σ τ j := hrec
            _ ≤ Dynamics.windowDiam z τ 0 + (1 + σ) * (ZSeq σ m * Dynamics.windowDiam z τ 0) +
                  σ * ((∑ j ∈ Finset.range (m + 1), ZSeq σ j) * Dynamics.windowDiam z τ 0) := by
                have := hz.sigma_nonneg; nlinarith
            _ = ZSeq σ (m + 1) * Dynamics.windowDiam z τ 0 := by rw [hZrec]; ring

/-- Initial-interval bound on the Lyapunov--Krasovskii functional: if `0 < σ`, `0 < β`,
`N ≥ 2`, and `K : ℕ` satisfies `2 * τ ≤ K * σ`, then for all `t ∈ [0, 2 * τ]`,
`lkFunctional z β τ t ≤ calZSeq σ β τ K * Dynamics.windowDiam z τ 0`. -/
theorem lkFunctional_le_calZSeq (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ β : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) (hσ : 0 < σ) (hβ : 0 < β)
    (K : ℕ) (hK : 2 * τ ≤ (K : ℝ) * σ) {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * τ)) :
    lkFunctional z β τ t ≤ calZSeq σ β τ K * Dynamics.windowDiam z τ 0 := by
  have hτ : 0 ≤ τ := hz.sigma_nonneg.trans hz.sigma_le_tau
  have hD0 : 0 ≤ Dynamics.windowDiam z τ 0 := Dynamics.windowDiam_nonneg z τ 0
  have hmonoZ := ZSeq_mono hσ.le
  rw [calZSeq_def, hz.lkFunctional_eq_maxDzNorm β ht.1, max_eq_left (by linarith [ht.2])]
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · simp only [Nat.cast_zero, zero_mul] at hK
    have ht0 : t = 0 := le_antisymm (ht.2.trans hK) ht.1
    have hτ0 : τ = 0 := by linarith
    subst ht0 hτ0
    simp only [intervalIntegral.integral_same, mul_zero, add_zero, ZSeq_zero, Nat.zero_sub,
      one_mul, Real.exp_zero]
    have h0mem : (0 : ℝ) ∈ Set.Icc (-0) 0 := by norm_num
    have hd0 : Dynamics.configDiam z 0 ≤ Dynamics.windowDiam z 0 0 :=
      Dynamics.configDiam_le_iff.mpr fun i j ↦
        norm_sub_le_windowDiam_zero hz.continuousOn_traj i j h0mem h0mem
    linarith
  · have hr_bound : ∀ r ∈ Set.Icc 0 t,
        maxDzNorm dz r ≤ ZSeq σ (K - 1) * Dynamics.windowDiam z τ 0 := fun r hr ↦ by
      obtain ⟨k, hk_lt, hk_mem⟩ := exists_block_of_le_mul hK_pos hr.1 ((hr.2.trans ht.2).trans hK)
      calc
        maxDzNorm dz r ≤ blockOsc z σ τ k := maxDzNorm_le_blockOsc hN hz k hk_mem
        _ ≤ ZSeq σ k * Dynamics.windowDiam z τ 0 := blockOsc_le_ZSeq_mul hN hz k
        _ ≤ ZSeq σ (K - 1) * Dynamics.windowDiam z τ 0 :=
            mul_le_mul_of_nonneg_right (hmonoZ (Nat.le_pred_of_lt hk_lt)) hD0
    have hd_bound : Dynamics.configDiam z t ≤ ZSeq σ K * Dynamics.windowDiam z τ 0 := by
      obtain ⟨k, hk_lt, hk_mem⟩ := exists_block_of_le_mul hK_pos ht.1 (ht.2.trans hK)
      have hcd : Dynamics.configDiam z t ≤ blockOsc z σ τ (k + 1) := by
        rw [Dynamics.configDiam_le_iff]; intro i j
        exact norm_sub_le_blockOsc_succ hz.sigma_nonneg hτ hz.continuousOn_traj k i j
          ⟨(neg_nonpos.mpr hτ).trans ((mul_nonneg (Nat.cast_nonneg k) hσ.le).trans hk_mem.1),
            hk_mem.2⟩ hk_mem
      calc
        Dynamics.configDiam z t ≤ blockOsc z σ τ (k + 1) := hcd
        _ ≤ ZSeq σ (k + 1) * Dynamics.windowDiam z τ 0 := blockOsc_le_ZSeq_mul hN hz (k + 1)
        _ ≤ ZSeq σ K * Dynamics.windowDiam z τ 0 :=
            mul_le_mul_of_nonneg_right (hmonoZ hk_lt) hD0
    let M : ℝ := ZSeq σ (K - 1) * Dynamics.windowDiam z τ 0
    have hM_nonneg : 0 ≤ M := mul_nonneg (ZSeq_nonneg hσ.le _) hD0
    have hint_outer : ∫ s in 0..t, Real.exp (-(t - s)) * ∫ r in s..t, maxDzNorm dz r ≤
        (1 - (1 + 2 * τ) * Real.exp (-2 * τ)) * M := by
      have hcont_inner := continuousOn_integral_endpoints hz.continuousOn_maxDzNorm
        continuousOn_id continuousOn_const
        (fun s (hs : s ∈ Set.Icc 0 t) ↦ hs.1) (fun _ _ ↦ ht.1)
      have h1 : ∫ s in 0..t, Real.exp (-(t - s)) * ∫ r in s..t, maxDzNorm dz r ≤
          ∫ s in 0..t, Real.exp (-(t - s)) * ((t - s) * M) := by
        refine intervalIntegral.integral_mono_on ht.1
          (((by fun_prop : ContinuousOn (fun s ↦ Real.exp (-(t - s))) (Set.Icc 0 t)).mul
            hcont_inner).intervalIntegrable_of_Icc ht.1)
          ((by fun_prop :
            Continuous (fun s ↦ Real.exp (-(t - s)) * ((t - s) * M))).intervalIntegrable _ _)
          fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        calc
          ∫ r in s..t, maxDzNorm dz r ≤ ∫ _r in s..t, M :=
            intervalIntegral.integral_mono_on hs.2
              (hz.intervalIntegrable_maxDzNorm hs.1 hs.2)
              intervalIntegrable_const fun r hr ↦ hr_bound r ⟨hs.1.trans hr.1, hr.2⟩
          _ = (t - s) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]
      have hftc_exp : ∫ s in 0..t, Real.exp (-(t - s)) * (t - s) =
          1 - (1 + t) * Real.exp (-t) := by
        have hderiv : ∀ s ∈ Set.uIcc 0 t,
            HasDerivAt (fun u ↦ Real.exp (-(t - u)) * (t - u + 1))
              (Real.exp (-(t - s)) * (t - s)) s := fun s _ ↦ by
          have hlin : HasDerivAt (fun u : ℝ ↦ -(t - u)) (-(0 - 1)) s :=
            ((hasDerivAt_const s t).sub (hasDerivAt_id s)).neg
          have h1 := hlin.exp
          have h2 : HasDerivAt (fun u : ℝ ↦ t - u + 1) (-1) s :=
            (((hasDerivAt_const s t).sub (hasDerivAt_id s)).add_const (1 : ℝ)).congr_deriv
              (by ring)
          exact ((h1.congr_deriv (by ring)).mul h2).congr_deriv (by ring)
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous (fun s ↦ Real.exp (-(t - s)) * (t - s))).intervalIntegrable
            _ _)
        rw [heval, sub_self, neg_zero, Real.exp_zero, sub_zero]; ring
      have h2 : ∫ s in 0..t, Real.exp (-(t - s)) * ((t - s) * M) =
          (1 - (1 + t) * Real.exp (-t)) * M := by
        have heq : (fun s ↦ Real.exp (-(t - s)) * ((t - s) * M)) =
            (fun s ↦ (Real.exp (-(t - s)) * (t - s)) * M) := by ext s; ring
        rw [heq, intervalIntegral.integral_mul_const, hftc_exp]
      have h3 : (1 - (1 + t) * Real.exp (-t)) * M ≤
          (1 - (1 + 2 * τ) * Real.exp (-2 * τ)) * M := by
        have hexp_eq : -(2 * τ) = -2 * τ := by ring
        rw [← hexp_eq]
        exact mul_le_mul_of_nonneg_right (one_sub_one_add_mul_exp_neg_mono ht.1 ht.2) hM_nonneg
      linarith
    have hbeta_mul := mul_le_mul_of_nonneg_left hint_outer hβ.le
    dsimp only [M] at hbeta_mul; linarith

end Lemma37

end Papers.arxiv_2604_18848
