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

public import Papers.arxiv_2604_18848.DelayedRegularity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Diameter and Lyapunov--Krasovskii Differential Inequalities

Almost-everywhere differential inequalities on $(2\tau, \infty)$ for the configuration diameter
`Dynamics.configDiam z` and the Lyapunov--Krasovskii functional `lkFunctional z β τ` associated
with a delayed interaction solution `IsDelayedInteractionSol N a σ τ z dz` in `arXiv:2604.18848`.

## Main declarations

* `Papers.arxiv_2604_18848.ae_deriv_configDiam_le`: Lemma 3.2 (`\label{lem:aux2}`,
  `\eqref{estwithextraterm}`).
* `Papers.arxiv_2604_18848.ae_deriv_configDiam_le_simplified`: Corollary 3.3 (`\label{cor:aux}`,
  `\eqref{estextraterm2}`).
* `Papers.arxiv_2604_18848.ae_deriv_lkFunctional_le`: Lemma 3.4 (`\label{Fder}`,
  `\eqref{noextraterm}`).

## Source correspondence

* `TransReactDelay_April_20_2026.tex`: `\label{lem:aux2}` (`\eqref{estwithextraterm}`),
  `\label{cor:aux}` (`\eqref{estextraterm2}`), and `\label{Fder}` (`\eqref{ass:beta}`,
  `\eqref{noextraterm}`).

## Formalization notes

None (almost-everywhere differentiability of `Dynamics.configDiam z` and `lkFunctional z β τ` is
deduced from local absolute continuity on `[0, ∞)` established in `DelayedRegularity` rather than
an informal countable-interval decomposition).
-/

public section

namespace Papers.arxiv_2604_18848

open Filter MeasureTheory PaperLib Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Diameter Differential Inequalities -/

section Lemma32AndCor33

variable {N : ℕ} [NeZero N] {E : Type*}

private lemma norm_sub_past_le_double_integral (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) (j : Fin N) {t δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδτ : δ ≤ τ) (ht : 2 * τ < t) :
    ‖z j (t - δ) - z j t‖ ≤
      (∫ s in (t - δ)..t, Dynamics.configDiam z (s - τ)) +
        ∫ s in (t - δ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r := by
  have htδ_ge_τ : τ ≤ t - δ := by linarith
  have htδ_nonneg : 0 ≤ t - δ := (hz.sigma_nonneg.trans hz.sigma_le_tau).trans htδ_ge_τ
  have htδ_le_t : t - δ ≤ t := sub_le_self t hδ0
  have hcont_inner : ContinuousOn (fun s ↦ ∫ r in (s - τ)..s, maxDzNorm dz r)
      (Set.Icc (t - δ) t) :=
    continuousOn_integral_endpoints hz.continuousOn_maxDzNorm
      (continuousOn_id.sub continuousOn_const) continuousOn_id
      (fun s (hs : s ∈ Set.Icc (t - δ) t) ↦ by linarith [htδ_ge_τ, hs.1])
      (fun s (hs : s ∈ Set.Icc (t - δ) t) ↦ htδ_nonneg.trans hs.1)
  calc
    ‖z j (t - δ) - z j t‖ = ‖z j t - z j (t - δ)‖ := norm_sub_rev _ _
    _ ≤ ∫ s in (t - δ)..t, maxDzNorm dz s := hz.norm_traj_sub_le_integral j htδ_nonneg htδ_le_t
    _ ≤ ∫ s in (t - δ)..t,
          (Dynamics.configDiam z (s - τ) + ∫ r in (s - τ)..s, maxDzNorm dz r) := by
        refine intervalIntegral.integral_mono_on htδ_le_t
          (hz.intervalIntegrable_maxDzNorm htδ_nonneg htδ_le_t)
          ((hz.intervalIntegrable_configDiam_sub htδ_nonneg htδ_le_t).add
            (hcont_inner.intervalIntegrable_of_Icc htδ_le_t)) fun s hs ↦ ?_
        have hsτ : τ ≤ s := htδ_ge_τ.trans hs.1
        have h2 := maxDzNorm_le_of_delayedInteractionSol hN hz hsτ
        have h3 := integral_le_integral_sub_of_nonneg
          (hz.intervalIntegrable_maxDzNorm (sub_nonneg.mpr hsτ)
            (sub_le_self s (hz.sigma_nonneg.trans hz.sigma_le_tau)))
          (sub_le_sub_left hz.sigma_le_tau s) (sub_le_self s hz.sigma_nonneg)
          fun r _ ↦ maxDzNorm_nonneg dz r
        linarith
    _ = (∫ s in (t - δ)..t, Dynamics.configDiam z (s - τ)) +
          ∫ s in (t - δ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r :=
        intervalIntegral.integral_add (hz.intervalIntegrable_configDiam_sub htδ_nonneg htδ_le_t)
          (hcont_inner.intervalIntegrable_of_Icc htδ_le_t)

private lemma inner_sum_delay_bound (hN : 2 ≤ N)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) {t : ℝ} (ht2τ : 2 * τ < t) (p : Fin N)
    {v : E} (hv_norm : ‖v‖ = Dynamics.configDiam z t)
    (hv_diff : ∀ j : Fin N, ⟪v, z j t - z p t⟫ ≤ 0) :
    ∑ j ∈ Finset.univ.erase p, a p j t * ⟪v, z j (t - τ) - z p (t - σ)⟫ ≤
      Dynamics.configDiam z t *
        ((∫ s in (t - τ)..t, Dynamics.configDiam z (s - τ)) +
          (∫ s in (t - σ)..t, Dynamics.configDiam z (s - τ)) +
          (∫ s in (t - τ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r) +
          (∫ s in (t - σ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r)) +
        minWeight a t * ∑ j ∈ Finset.univ.erase p, ⟪v, z j t - z p t⟫ := by
  let d := Dynamics.configDiam z
  have hτ : 0 ≤ τ := hz.sigma_nonneg.trans hz.sigma_le_tau
  have ht0 : 0 ≤ t := by linarith
  have hd_nonneg : 0 ≤ d t := Dynamics.configDiam_nonneg z t
  let B : ℝ :=
    (∫ s in (t - τ)..t, d (s - τ)) + (∫ s in (t - σ)..t, d (s - τ)) +
    (∫ s in (t - τ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r) +
    (∫ s in (t - σ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r)
  have hB_nonneg : 0 ≤ B := by
    dsimp only [B]
    have h1 : 0 ≤ ∫ s in (t - τ)..t, d (s - τ) :=
      intervalIntegral.integral_nonneg (μ := volume) (sub_le_self t hτ) fun s _ ↦
        Dynamics.configDiam_nonneg z (s - τ)
    have h2 : 0 ≤ ∫ s in (t - σ)..t, d (s - τ) :=
      intervalIntegral.integral_nonneg (μ := volume) (sub_le_self t hz.sigma_nonneg) fun s _ ↦
        Dynamics.configDiam_nonneg z (s - τ)
    have h3 : 0 ≤ ∫ s in (t - τ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r :=
      intervalIntegral.integral_nonneg (μ := volume) (sub_le_self t hτ) fun s _ ↦
        integral_maxDzNorm_nonneg dz (sub_le_self s hτ)
    have h4 : 0 ≤ ∫ s in (t - σ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r :=
      intervalIntegral.integral_nonneg (μ := volume) (sub_le_self t hz.sigma_nonneg) fun s _ ↦
        integral_maxDzNorm_nonneg dz (sub_le_self s hτ)
    linarith
  have hterm : ∀ j ∈ Finset.univ.erase p,
      a p j t * ⟪v, z j (t - τ) - z p (t - σ)⟫ ≤
        a p j t * (d t * B) + minWeight a t * ⟪v, z j t - z p t⟫ := fun j _ ↦ by
    have hdecomp : z j (t - τ) - z p (t - σ) =
        (z j (t - τ) - z j t) + (z j t - z p t) + (z p t - z p (t - σ)) := by abel
    rw [hdecomp, inner_add_right, inner_add_right]
    have h1 : ⟪v, z j (t - τ) - z j t⟫ ≤
        d t * ((∫ s in (t - τ)..t, d (s - τ)) +
          ∫ s in (t - τ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r) :=
      (real_inner_le_norm _ _).trans (by
        rw [hv_norm]; exact mul_le_mul_of_nonneg_left
          (norm_sub_past_le_double_integral hN hz j hτ le_rfl ht2τ) hd_nonneg)
    have h3 : ⟪v, z p t - z p (t - σ)⟫ ≤
        d t * ((∫ s in (t - σ)..t, d (s - τ)) +
          ∫ s in (t - σ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r) :=
      (real_inner_le_norm _ _).trans (by
        rw [hv_norm, norm_sub_rev]; exact mul_le_mul_of_nonneg_left
          (norm_sub_past_le_double_integral hN hz p hz.sigma_nonneg hz.sigma_le_tau ht2τ)
          hd_nonneg)
    have hsum13 : ⟪v, z j (t - τ) - z j t⟫ + ⟪v, z p t - z p (t - σ)⟫ ≤ d t * B := by
      dsimp only [B]; linarith
    calc
      a p j t * (⟪v, z j (t - τ) - z j t⟫ + ⟪v, z j t - z p t⟫ + ⟪v, z p t - z p (t - σ)⟫)
        = a p j t * (⟪v, z j (t - τ) - z j t⟫ + ⟪v, z p t - z p (t - σ)⟫) +
            a p j t * ⟪v, z j t - z p t⟫ := by ring
      _ ≤ a p j t * (d t * B) + minWeight a t * ⟪v, z j t - z p t⟫ :=
          add_le_add (mul_le_mul_of_nonneg_left hsum13 (hz.weight_nonneg p j ht0))
            (mul_le_mul_of_nonpos_right (minWeight_le a p j t) (hv_diff j))
  calc
    ∑ j ∈ Finset.univ.erase p, a p j t * ⟪v, z j (t - τ) - z p (t - σ)⟫
      ≤ (∑ j ∈ Finset.univ.erase p, a p j t) * (d t * B) +
          minWeight a t * ∑ j ∈ Finset.univ.erase p, ⟪v, z j t - z p t⟫ := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hterm
    _ ≤ d t * B + minWeight a t * ∑ j ∈ Finset.univ.erase p, ⟪v, z j t - z p t⟫ := by
        nlinarith [sum_erase_weight_le_one hN hz p ht0, mul_nonneg hd_nonneg hB_nonneg]

omit [NeZero N] in
private lemma inner_sum_sub_inner_sum_eq (hN : 2 ≤ N)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : Fin N → E) {i k : Fin N} (hik : i ≠ k) :
    (∑ j ∈ Finset.univ.erase i, ⟪x i - x k, x j - x i⟫) -
      (∑ j ∈ Finset.univ.erase k, ⟪x i - x k, x j - x k⟫) = -(N : ℝ) * ‖x i - x k‖ ^ 2 := by
  let u : E := x i - x k
  have h1 := (Finset.add_sum_erase _ (fun j ↦ ⟪u, x j - x i⟫)
    (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩)).symm
  have h2 := (Finset.add_sum_erase _ (fun j ↦ ⟪u, x j - x k⟫)
    (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)).symm
  rw [Finset.erase_right_comm] at h1
  have hcard : (((Finset.univ.erase k).erase i : Finset (Fin N)).card : ℝ) = (N : ℝ) - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩),
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [h1, h2]
  have hdiff_sum : (∑ j ∈ (Finset.univ.erase k).erase i, ⟪u, x j - x i⟫) -
      (∑ j ∈ (Finset.univ.erase k).erase i, ⟪u, x j - x k⟫) = -((N : ℝ) - 2) * ‖u‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ ↦ by
      have hvec : (x j - x i) - (x j - x k) = -u := by dsimp only [u]; abel
      rw [← inner_sub_right, hvec, inner_neg_right, real_inner_self_eq_norm_sq],
      Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hk_term : ⟪u, x k - x i⟫ = -‖u‖ ^ 2 := by
    have hvec : x k - x i = -u := by dsimp only [u]; abel
    rw [hvec, inner_neg_right, real_inner_self_eq_norm_sq]
  have hi_term : ⟪u, x i - x k⟫ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  linarith

private lemma inner_diam_pair_nonpos [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w x y : E} {d : ℝ} (hw : ‖w‖ = d) (hd : 0 ≤ d) (hxy : ‖y - x‖ ≤ d) :
    ⟪w, y - (x + w)⟫ ≤ 0 := by
  have hv : y - (x + w) = -w + (y - x) := by abel
  rw [hv, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq, hw]
  have hcs : ⟪w, y - x⟫ ≤ d * d :=
    (real_inner_le_norm w (y - x)).trans (by rw [hw]; exact mul_le_mul_of_nonneg_left hxy hd)
  nlinarith

/-- Differential inequality for the configuration diameter (`\label{lem:aux2}`,
`\eqref{estwithextraterm}`): for a delayed interaction solution with $N \ge 2$ agents, for almost
every $t > 2\tau$,
$$\frac{\mathrm{d}}{\mathrm{d}t} d_z(t) \le 2 \int_{t-\tau}^t d_z(s-\tau)\,\mathrm{d}s
+ 2 \int_{t-\sigma}^t d_z(s-\tau)\,\mathrm{d}s
+ 2 \int_{t-\tau}^t \int_{s-\tau}^s \max_{l \in [N]} \|dz_l(r)\|\,\mathrm{d}r\,\mathrm{d}s
+ 2 \int_{t-\sigma}^t \int_{s-\tau}^s \max_{l \in [N]} \|dz_l(r)\|\,\mathrm{d}r\,\mathrm{d}s
- N \underline{a}(t) d_z(t).$$ -/
theorem ae_deriv_configDiam_le (hN : 2 ≤ N)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (2 * τ)),
      deriv (Dynamics.configDiam z) t ≤
        2 * (∫ s in (t - τ)..t, Dynamics.configDiam z (s - τ)) +
        2 * (∫ s in (t - σ)..t, Dynamics.configDiam z (s - τ)) +
        2 * (∫ s in (t - τ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r) +
        2 * (∫ s in (t - σ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r) -
        (N : ℝ) * minWeight a t * Dynamics.configDiam z t := by
  have hτ : 0 ≤ τ := hz.sigma_nonneg.trans hz.sigma_le_tau
  have hsub_meas : volume.restrict (Set.Ioi (2 * τ)) ≤ volume.restrict (Set.Ici 0) :=
    Measure.restrict_mono (fun _ (ht : _ ∈ Set.Ioi (2 * τ)) ↦ by
      have ht' : 2 * τ < _ := ht; change 0 ≤ _; linarith) le_rfl
  have hdiff_ae := hz.locallyAC_configDiam.ae_differentiableAt.filter_mono (ae_mono hsub_meas)
  rw [ae_restrict_iff' measurableSet_Ioi] at hdiff_ae ⊢
  filter_upwards [hdiff_ae] with t ht_diff ht_mem
  have ht2τ : 2 * τ < t := ht_mem
  have ht0 : 0 ≤ t := by linarith
  have ht0_pos : 0 < t := by linarith
  let d : ℝ → ℝ := Dynamics.configDiam z
  rcases (Dynamics.configDiam_nonneg z t).eq_or_lt with hd0 | hd_pos
  · have hmin : IsMinOn d Set.univ t := fun s _ ↦ by
      dsimp only [d]; rw [← hd0]; exact Dynamics.configDiam_nonneg z s
    have hderiv0 : deriv d t = 0 := (hmin.isLocalMin Filter.univ_mem).deriv_eq_zero
    have h1 := intervalIntegral.integral_nonneg (μ := volume) (sub_le_self t hτ)
      fun s _ ↦ Dynamics.configDiam_nonneg z (s - τ)
    have h2 := intervalIntegral.integral_nonneg (μ := volume) (sub_le_self t hz.sigma_nonneg)
      fun s _ ↦ Dynamics.configDiam_nonneg z (s - τ)
    have h3 := intervalIntegral.integral_nonneg (μ := volume) (sub_le_self t hτ)
      fun s _ ↦ integral_maxDzNorm_nonneg dz (sub_le_self s hτ)
    have h4 := intervalIntegral.integral_nonneg (μ := volume) (sub_le_self t hz.sigma_nonneg)
      fun s _ ↦ integral_maxDzNorm_nonneg dz (sub_le_self s hτ)
    dsimp only [d] at hderiv0 hd0; rw [hderiv0, ← hd0]; linarith
  · obtain ⟨i, k, hik_eq⟩ := Dynamics.exists_pair_norm_sub_eq_configDiam z t
    have hik_ne : i ≠ k := fun hEq ↦ by rw [hEq, sub_self, norm_zero] at hik_eq; linarith
    have hsq_deriv : d t * deriv d t = ⟪z i t - z k t, dz i t - dz k t⟫ := by
      let g : ℝ → ℝ := fun s ↦ ‖z i s - z k s‖ ^ 2
      let h : ℝ → ℝ := fun s ↦ (d s) ^ 2
      have hmin_hg : IsMinOn (fun s ↦ h s - g s) Set.univ t := fun s _ ↦ by
        change h t - g t ≤ h s - g s
        have hsq_le : g s ≤ h s := sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Dynamics.configDiam_nonneg z s)]
          exact Dynamics.norm_sub_le_configDiam z s i k)
        have heq_t : h t - g t = 0 := by dsimp only [g, h]; rw [hik_eq, sub_self]
        linarith
      have hg_hasDeriv : HasDerivAt g (2 * ⟪z i t - z k t, dz i t - dz k t⟫) t := by
        have hsub_d := (hz.hasDerivAt i ht0_pos).sub (hz.hasDerivAt k ht0_pos)
        have heq_g : g = fun s ↦ ⟪z i s - z k s, z i s - z k s⟫ := by
          ext s; exact (real_inner_self_eq_norm_sq _).symm
        rw [heq_g]
        refine (HasDerivAt.inner ℝ hsub_d hsub_d).congr_deriv ?_
        dsimp only [Pi.sub_apply]; rw [real_inner_comm (dz i t - dz k t) (z i t - z k t)]; ring
      have hh_hasDeriv : HasDerivAt h (2 * d t * deriv d t) t := by
        convert ((ht_diff ht_mem).hasDerivAt).pow 2 using 1; ring
      have hsub_deriv : HasDerivAt (fun s ↦ h s - g s)
          (2 * d t * deriv d t - 2 * ⟪z i t - z k t, dz i t - dz k t⟫) t :=
        hh_hasDeriv.sub hg_hasDeriv
      have h0 : deriv (fun s ↦ h s - g s) t = 0 :=
        (hmin_hg.isLocalMin Filter.univ_mem).deriv_eq_zero
      rw [hsub_deriv.deriv] at h0; linarith
    let u : E := z i t - z k t
    let B : ℝ :=
      (∫ s in (t - τ)..t, d (s - τ)) + (∫ s in (t - σ)..t, d (s - τ)) +
      (∫ s in (t - τ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r) +
      (∫ s in (t - σ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r)
    have hdiff_i : ∀ j : Fin N, ⟪u, z j t - z i t⟫ ≤ 0 := fun j ↦ by
      have heq : z j t - z i t = z j t - (z k t + u) := by dsimp only [u]; abel
      rw [heq]
      exact inner_diam_pair_nonpos hik_eq hd_pos.le (Dynamics.norm_sub_le_configDiam z t j k)
    have hdiff_k : ∀ j : Fin N, ⟪-u, z j t - z k t⟫ ≤ 0 := fun j ↦ by
      have heq : z j t - z k t = z j t - (z i t + (-u)) := by dsimp only [u]; abel
      rw [heq]; exact inner_diam_pair_nonpos (by rw [norm_neg]; exact hik_eq) hd_pos.le
        (Dynamics.norm_sub_le_configDiam z t j i)
    have hest1 := inner_sum_delay_bound hN hz ht2τ i hik_eq hdiff_i
    have hest2 := inner_sum_delay_bound hN hz ht2τ k (by rw [norm_neg]; exact hik_eq) hdiff_k
    simp only [inner_neg_left, Finset.sum_neg_distrib, mul_neg] at hest2
    have hinner_expand : ⟪z i t - z k t, dz i t - dz k t⟫ =
        (∑ j ∈ Finset.univ.erase i, a i j t * ⟪u, z j (t - τ) - z i (t - σ)⟫) -
          ∑ j ∈ Finset.univ.erase k, a k j t * ⟪u, z j (t - τ) - z k (t - σ)⟫ := by
      change ⟪u, dz i t - dz k t⟫ = _
      rw [hz.dz_eq i ht0, hz.dz_eq k ht0, inner_sub_right, inner_sum, inner_sum]
      simp_rw [real_inner_smul_right]
    have hsum_id := inner_sum_sub_inner_sum_eq hN (fun j ↦ z j t) hik_ne
    change (∑ j ∈ Finset.univ.erase i, ⟪u, z j t - z i t⟫) -
      (∑ j ∈ Finset.univ.erase k, ⟪u, z j t - z k t⟫) = -(N : ℝ) * ‖u‖ ^ 2 at hsum_id
    rw [hik_eq] at hsum_id
    have hcomb : d t * deriv d t ≤ d t * (2 * B - (N : ℝ) * minWeight a t * d t) := by
      calc
        d t * deriv d t = ⟪z i t - z k t, dz i t - dz k t⟫ := hsq_deriv
        _ ≤ 2 * (d t * B) + minWeight a t *
              ((∑ j ∈ Finset.univ.erase i, ⟪u, z j t - z i t⟫) -
                ∑ j ∈ Finset.univ.erase k, ⟪u, z j t - z k t⟫) := by rw [hinner_expand]; linarith
        _ = d t * (2 * B - (N : ℝ) * minWeight a t * d t) := by rw [hsum_id]; ring
    have hfinal := le_of_mul_le_mul_left hcomb hd_pos
    dsimp only [d, B] at hfinal; linarith

/-- Simplified differential inequality for the configuration diameter (`\label{cor:aux}`,
`\eqref{estextraterm2}`): for a delayed interaction solution with $N \ge 2$ agents, for almost
every $t > 2\tau$,
$$\frac{\mathrm{d}}{\mathrm{d}t} d_z(t) \le 4 \int_{t-\tau}^t d_z(s-\tau)\,\mathrm{d}s
+ 4\tau \int_{t-2\tau}^t \max_{l \in [N]} \|dz_l(r)\|\,\mathrm{d}r
- N \underline{a}(t) d_z(t).$$ -/
theorem ae_deriv_configDiam_le_simplified (hN : 2 ≤ N)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (2 * τ)),
      deriv (Dynamics.configDiam z) t ≤
        4 * (∫ s in (t - τ)..t, Dynamics.configDiam z (s - τ)) +
        4 * τ * (∫ r in (t - 2 * τ)..t, maxDzNorm dz r) -
        (N : ℝ) * minWeight a t * Dynamics.configDiam z t := by
  have hτ : 0 ≤ τ := hz.sigma_nonneg.trans hz.sigma_le_tau
  rw [ae_restrict_iff' measurableSet_Ioi]
  have hlem := ae_deriv_configDiam_le hN hz
  rw [ae_restrict_iff' measurableSet_Ioi] at hlem
  filter_upwards [hlem] with t hlt ht2τ
  have hlt_t := hlt ht2τ
  have ht2τ_pos : 0 < t - 2 * τ := sub_pos.mpr ht2τ
  have hsub_nonneg : 0 ≤ t - τ := by linarith [ht2τ_pos, hτ]
  have hd_mono := integral_sub_le_integral_of_nonneg
    (hz.intervalIntegrable_configDiam_sub hsub_nonneg (sub_le_self t hτ))
    (sub_le_sub_left hz.sigma_le_tau t) (sub_le_self t hz.sigma_nonneg)
    fun _ _ ↦ Dynamics.configDiam_nonneg z _
  have hint_max_big := hz.intervalIntegrable_maxDzNorm (u := t - 2 * τ) (v := t)
    ht2τ_pos.le (by linarith)
  have hinner_le : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ τ →
      ∫ s in (t - δ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r ≤
        δ * ∫ r in (t - 2 * τ)..t, maxDzNorm dz r := by
    intro δ hδ0 hδτ
    have hcont_seg := continuousOn_integral_endpoints hz.continuousOn_maxDzNorm
      (continuousOn_id.sub continuousOn_const) continuousOn_id
      (fun s (hs : s ∈ Set.Icc (t - δ) t) ↦ by change 0 ≤ s - τ; linarith [hs.1, hδτ, ht2τ_pos])
      (fun s (hs : s ∈ Set.Icc (t - δ) t) ↦ by
        change 0 ≤ s; linarith [hs.1, hδτ, ht2τ_pos, hτ])
    calc
      ∫ s in (t - δ)..t, ∫ r in (s - τ)..s, maxDzNorm dz r
        ≤ ∫ _s in (t - δ)..t, ∫ r in (t - 2 * τ)..t, maxDzNorm dz r :=
          intervalIntegral.integral_mono_on (sub_le_self t hδ0)
            (hcont_seg.intervalIntegrable_of_Icc (sub_le_self t hδ0))
            intervalIntegrable_const fun s hs ↦
              intervalIntegral.integral_mono_interval (by linarith [hs.1, hδτ])
                (sub_le_self s hτ) hs.2
                (Filter.Eventually.of_forall fun r ↦ maxDzNorm_nonneg dz r) hint_max_big
      _ = δ * ∫ r in (t - 2 * τ)..t, maxDzNorm dz r := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel]
  have h1 := hinner_le hτ le_rfl
  have h2 := (hinner_le hz.sigma_nonneg hz.sigma_le_tau).trans
    (mul_le_mul_of_nonneg_right hz.sigma_le_tau
      (integral_maxDzNorm_nonneg dz (u := t - 2 * τ) (v := t) (by linarith)))
  linarith

end Lemma32AndCor33

/-! ### 2. Lyapunov--Krasovskii Differential Inequality -/

section Lemma34

variable {N : ℕ} [NeZero N] {E : Type*}

private lemma hasDerivAt_integral_sub_const {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    {c t : ℝ} (hc0 : 0 ≤ c) (hct : c < t) :
    HasDerivAt (fun u ↦ ∫ s in (u - c)..u, f s) (f t - f (t - c)) t := by
  let a : ℝ := (t - c) / 2
  have ha0 : 0 < a := half_pos (sub_pos.mpr hct)
  let F : ℝ → ℝ := fun x ↦ ∫ s in a..x, f s
  have hF_deriv : ∀ x > a, HasDerivAt F (f x) x := fun x hax ↦ by
    have hx_pos : 0 < x := ha0.trans hax
    have hf_cont_at : ContinuousAt f x := (hf x hx_pos.le).continuousAt
      (Filter.mem_of_superset (Ioo_mem_nhds hx_pos (by linarith : x < x + 1)) fun _ hr ↦ hr.1.le)
    have hsm : StronglyMeasurableAtFilter f (𝓝 x) volume :=
      (hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx_pos
    exact intervalIntegral.integral_hasDerivAt_right
      ((hf.mono fun (_ : ℝ) (hr : _ ∈ Set.Icc a x) ↦ ha0.le.trans hr.1).intervalIntegrable_of_Icc
        hax.le) hsm hf_cont_at
  have h2 : HasDerivAt (fun u ↦ F (u - c)) (f (t - c) * 1) t :=
    (HasDerivAt.comp t (hF_deriv (t - c) (half_lt_self (sub_pos.mpr hct)))
      ((hasDerivAt_id' t).sub_const c) : HasDerivAt (F ∘ fun u ↦ u - c) (f (t - c) * 1) t)
  rw [mul_one] at h2
  refine ((hF_deriv t (by dsimp only [a]; linarith)).sub h2).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show a + c < t by dsimp only [a]; linarith)] with u hu
  have hu' : a + c < u := hu
  have hauc : a < u - c := by dsimp only [a] at hu' ⊢; linarith
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hf.mono fun (_ : ℝ) (hr : _ ∈ Set.Icc a (u - c)) ↦
      ha0.le.trans hr.1).intervalIntegrable_of_Icc hauc.le)
    ((hf.mono fun (_ : ℝ) (hr : _ ∈ Set.Icc (u - c) u) ↦
      (ha0.le.trans hauc.le).trans hr.1).intervalIntegrable_of_Icc (sub_le_self u hc0))
  change ∫ s in (u - c)..u, f s = F u - F (u - c)
  dsimp only [F]; linarith

private lemma hasDerivAt_lkFunctional_tail [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) (β : ℝ) {t : ℝ} (ht : 2 * τ < t) :
    HasDerivAt
      (fun u ↦ β * ∫ s in max 0 (u - 2 * τ)..u,
        Real.exp (-(u - s)) * ∫ r in s..u, maxDzNorm dz r)
      (β * (1 - Real.exp (-2 * τ)) * maxDzNorm dz t -
        β * Real.exp (-2 * τ) * (∫ r in (t - 2 * τ)..t, maxDzNorm dz r) -
        β * ∫ s in (t - 2 * τ)..t, Real.exp (-(t - s)) * ∫ r in s..t, maxDzNorm dz r) t := by
  have hτ : 0 ≤ τ := hz.sigma_nonneg.trans hz.sigma_le_tau
  have ht2τ_pos : 0 < t - 2 * τ := sub_pos.mpr ht
  have ht0_pos : 0 < t := by linarith
  have ht0 : 0 ≤ t := ht0_pos.le
  have ht2τ_le : t - 2 * τ ≤ t := by linarith
  let f : ℝ → ℝ := maxDzNorm dz
  have hf : ContinuousOn f (Set.Ici 0) := hz.continuousOn_maxDzNorm
  let I : ℝ → ℝ := fun x ↦ ∫ r in 0..x, f r
  have hI_deriv : HasDerivAt I (f t) t := by
    have hf_at : ContinuousAt f t := (hf t ht0).continuousAt
      (Filter.mem_of_superset (Ioo_mem_nhds ht0_pos (by linarith : t < t + 1)) fun _ hr ↦ hr.1.le)
    have hsm : StronglyMeasurableAtFilter f (𝓝 t) volume :=
      (hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht0_pos
    exact intervalIntegral.integral_hasDerivAt_right
      (hz.intervalIntegrable_maxDzNorm le_rfl ht0) hsm hf_at
  let E1 : ℝ → ℝ := fun u ↦ ∫ s in (u - 2 * τ)..u, Real.exp s
  let E2 : ℝ → ℝ := fun u ↦ ∫ s in (u - 2 * τ)..u, Real.exp s * I s
  have hE1_deriv :=
    hasDerivAt_integral_sub_const Real.continuous_exp.continuousOn (by linarith) ht
  have hE2_deriv := hasDerivAt_integral_sub_const
    (Real.continuousOn_exp.mul (continuousOn_integral_from_zero hf)) (by linarith) ht
  have hexp_neg : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t :=
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  have hG_deriv : HasDerivAt (fun u ↦ Real.exp (-u) * (I u * E1 u - E2 u))
      (-Real.exp (-t) * (I t * E1 t - E2 t) +
        Real.exp (-t) * (f t * E1 t - Real.exp (t - 2 * τ) * (I t - I (t - 2 * τ)))) t := by
    refine (hexp_neg.mul ((hI_deriv.mul hE1_deriv).sub hE2_deriv)).congr_deriv ?_
    dsimp only [E1, E2, I, Pi.mul_apply, Pi.sub_apply]; ring
  have hexp_prod : Real.exp (-t) * Real.exp (t - 2 * τ) = Real.exp (-2 * τ) := by
    rw [← Real.exp_add]; ring_nf
  have hE1_eval : Real.exp (-t) * E1 t = 1 - Real.exp (-2 * τ) := by
    have hE1_ftc : E1 t = Real.exp t - Real.exp (t - 2 * τ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ Real.hasDerivAt_exp s)
        (Real.continuous_exp.intervalIntegrable _ _)
    have h1 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hE1_ftc, mul_sub, h1, hexp_prod]
  have hI_diff : I t - I (t - 2 * τ) = ∫ r in (t - 2 * τ)..t, f r := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hz.intervalIntegrable_maxDzNorm le_rfl ht2τ_pos.le)
      (hz.intervalIntegrable_maxDzNorm ht2τ_pos.le ht2τ_le)
    dsimp only [I, f]; linarith
  have hG_const : HasDerivAt (fun u ↦ β * (Real.exp (-u) * (I u * E1 u - E2 u)))
      (β * (1 - Real.exp (-2 * τ)) * maxDzNorm dz t -
        β * Real.exp (-2 * τ) * (∫ r in (t - 2 * τ)..t, maxDzNorm dz r) -
        β * ∫ s in (t - 2 * τ)..t, Real.exp (-(t - s)) * ∫ r in s..t, maxDzNorm dz r) t := by
    refine (hG_deriv.const_mul β).congr_deriv ?_
    dsimp only [f]
    have hlin : β * (-Real.exp (-t) * (I t * E1 t - E2 t) +
        Real.exp (-t) * (maxDzNorm dz t * E1 t -
          Real.exp (t - 2 * τ) * (I t - I (t - 2 * τ)))) =
        β * (Real.exp (-t) * E1 t) * maxDzNorm dz t -
          β * (Real.exp (-t) * Real.exp (t - 2 * τ)) * (I t - I (t - 2 * τ)) -
          β * (Real.exp (-t) * (I t * E1 t - E2 t)) := by ring
    rw [hlin, hE1_eval, hexp_prod, hI_diff, ← integral_exp_mul_inner_eq hf ht2τ_pos.le ht0]
  refine hG_const.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  have hu2τ : 0 < u - 2 * τ := sub_pos.mpr hu
  rw [max_eq_right hu2τ.le, integral_exp_mul_inner_eq hf hu2τ.le (by linarith)]

/-- Differential inequality for the Lyapunov--Krasovskii functional (`\label{Fder}`,
`\eqref{noextraterm}`): assuming $\beta > 0$ and $2\beta e^{-2\tau} - 4\tau - \beta \ge 0$
(`\eqref{ass:beta}`), for a delayed interaction solution with $N \ge 2$ agents and almost every
$t > 2\tau$,
$$\frac{\mathrm{d}}{\mathrm{d}t} F(t) \le 4 \int_{t-\tau}^t F(s-\tau)\,\mathrm{d}s
- (N - 1)\underline{a}(t) F(t) + \beta(1 - e^{-2\tau}) F(t - \tau).$$ -/
theorem ae_deriv_lkFunctional_le (hN : 2 ≤ N)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ β : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz)
    (hβ : 0 < β) (hβτ : 2 * β * Real.exp (-2 * τ) - 4 * τ - β ≥ 0) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (2 * τ)),
      deriv (lkFunctional z β τ) t ≤
        4 * (∫ s in (t - τ)..t, lkFunctional z β τ (s - τ)) -
        ((N : ℝ) - 1) * minWeight a t * lkFunctional z β τ t +
        β * (1 - Real.exp (-2 * τ)) * lkFunctional z β τ (t - τ) := by
  have hτ : 0 ≤ τ := hz.sigma_nonneg.trans hz.sigma_le_tau
  have hsub_meas : volume.restrict (Set.Ioi (2 * τ)) ≤ volume.restrict (Set.Ici 0) :=
    Measure.restrict_mono (fun _ (ht : _ ∈ Set.Ioi (2 * τ)) ↦ by
      have ht' : 2 * τ < _ := ht; change 0 ≤ _; linarith) le_rfl
  have hdiff_d := hz.locallyAC_configDiam.ae_differentiableAt.filter_mono (ae_mono hsub_meas)
  have hcor := ae_deriv_configDiam_le_simplified hN hz
  rw [ae_restrict_iff' measurableSet_Ioi] at hdiff_d hcor ⊢
  filter_upwards [hdiff_d, hcor] with t ht_diff ht_cor ht2τ
  have hcor_t := ht_cor ht2τ
  have ht2τ_pos : 0 < t - 2 * τ := sub_pos.mpr ht2τ
  have ht0 : 0 ≤ t := by linarith
  have hF_eq_ev : lkFunctional z β τ =ᶠ[𝓝 t]
      fun u ↦ Dynamics.configDiam z u +
        β * ∫ s in max 0 (u - 2 * τ)..u,
          Real.exp (-(u - s)) * ∫ r in s..u, maxDzNorm dz r := by
    filter_upwards [Ioi_mem_nhds (show 0 < t by linarith)] with u hu
    exact hz.lkFunctional_eq_maxDzNorm β hu.le
  have hsum_deriv : HasDerivAt
      (fun u ↦ Dynamics.configDiam z u +
        β * ∫ s in max 0 (u - 2 * τ)..u,
          Real.exp (-(u - s)) * ∫ r in s..u, maxDzNorm dz r)
      (deriv (Dynamics.configDiam z) t +
        (β * (1 - Real.exp (-2 * τ)) * maxDzNorm dz t -
          β * Real.exp (-2 * τ) * (∫ r in (t - 2 * τ)..t, maxDzNorm dz r) -
          β * ∫ s in (t - 2 * τ)..t,
            Real.exp (-(t - s)) * ∫ r in s..t, maxDzNorm dz r)) t :=
    (ht_diff ht2τ).hasDerivAt.add (hasDerivAt_lkFunctional_tail hz β ht2τ)
  have hF_deriv : deriv (lkFunctional z β τ) t =
      deriv (Dynamics.configDiam z) t +
        (β * (1 - Real.exp (-2 * τ)) * maxDzNorm dz t -
          β * Real.exp (-2 * τ) * (∫ r in (t - 2 * τ)..t, maxDzNorm dz r) -
          β * ∫ s in (t - 2 * τ)..t,
            Real.exp (-(t - s)) * ∫ r in s..t, maxDzNorm dz r) := by
    rw [hF_eq_ev.deriv_eq, hsum_deriv.deriv]
  have hmax_le : maxDzNorm dz t ≤
      Dynamics.configDiam z (t - τ) + ∫ r in (t - 2 * τ)..t, maxDzNorm dz r := by
    have ht2τ_le_σ : t - 2 * τ ≤ t - σ := by linarith [hz.sigma_nonneg, hz.sigma_le_tau]
    have h1 := maxDzNorm_le_of_delayedInteractionSol hN hz (by linarith : τ ≤ t)
    have h2 := integral_sub_le_integral_of_nonneg
      (hz.intervalIntegrable_maxDzNorm ht2τ_pos.le ht2τ_le_σ)
      (show t - 2 * τ ≤ t - τ by linarith) (sub_le_sub_left hz.sigma_le_tau t)
      fun r _ ↦ maxDzNorm_nonneg dz r
    have h3 := integral_le_integral_sub_of_nonneg
      (hz.intervalIntegrable_maxDzNorm (u := t - 2 * τ) (v := t) ht2τ_pos.le (by linarith))
      ht2τ_le_σ (sub_le_self t hz.sigma_nonneg) fun r _ ↦ maxDzNorm_nonneg dz r
    linarith
  have hcoeff_nonneg : 0 ≤ β * (1 - Real.exp (-2 * τ)) :=
    mul_nonneg hβ.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hbeta_term : (4 * τ - β * Real.exp (-2 * τ) + β * (1 - Real.exp (-2 * τ))) *
      (∫ r in (t - 2 * τ)..t, maxDzNorm dz r) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (integral_maxDzNorm_nonneg dz (u := t - 2 * τ) (v := t) (by linarith))
  let tail : ℝ :=
    β * ∫ s in (t - 2 * τ)..t, Real.exp (-(t - s)) * ∫ r in s..t, maxDzNorm dz r
  have htail_nonneg : 0 ≤ tail := mul_nonneg hβ.le
    (intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun _ hs ↦
      mul_nonneg (Real.exp_nonneg _) (integral_maxDzNorm_nonneg dz hs.2))
  have hF_t_eq : lkFunctional z β τ t = Dynamics.configDiam z t + tail := by
    rw [hz.lkFunctional_eq_maxDzNorm β ht0, max_eq_right ht2τ_pos.le]
  have hN_term : -(N : ℝ) * minWeight a t * Dynamics.configDiam z t - tail ≤
      -((N : ℝ) - 1) * minWeight a t * lkFunctional z β τ t := by
    have hamin_nonneg := minWeight_nonneg fun i j ↦ hz.weight_nonneg i j ht0
    have hmul1 := mul_minWeight_le_one hN hz ht0
    rw [hF_t_eq]; nlinarith [Dynamics.configDiam_nonneg z t]
  have hF_tau := hz.configDiam_le_lkFunctional hβ.le (by linarith : 0 ≤ t - τ)
  have hint_F : ∫ s in (t - τ)..t, Dynamics.configDiam z (s - τ) ≤
      ∫ s in (t - τ)..t, lkFunctional z β τ (s - τ) := by
    have hcont_F_shift :
        ContinuousOn (fun s ↦ lkFunctional z β τ (s - τ)) (Set.Icc (t - τ) t) :=
      (hz.locallyAC_lkFunctional β).continuousOn.comp (continuousOn_id.sub continuousOn_const)
        fun s hs ↦ by change 0 ≤ s - τ; linarith [hs.1, ht2τ_pos]
    exact intervalIntegral.integral_mono_on (sub_le_self t hτ)
      (hz.intervalIntegrable_configDiam_sub (u := t - τ) (v := t) (by linarith)
        (sub_le_self t hτ))
      (hcont_F_shift.intervalIntegrable_of_Icc (sub_le_self t hτ)) fun s hs ↦
      hz.configDiam_le_lkFunctional hβ.le (by linarith [hs.1, ht2τ_pos])
  calc
    deriv (lkFunctional z β τ) t
      = deriv (Dynamics.configDiam z) t +
          (β * (1 - Real.exp (-2 * τ)) * maxDzNorm dz t -
            β * Real.exp (-2 * τ) * (∫ r in (t - 2 * τ)..t, maxDzNorm dz r) - tail) := hF_deriv
    _ ≤ (4 * (∫ s in (t - τ)..t, Dynamics.configDiam z (s - τ)) +
          4 * τ * (∫ r in (t - 2 * τ)..t, maxDzNorm dz r) -
          (N : ℝ) * minWeight a t * Dynamics.configDiam z t) +
          (β * (1 - Real.exp (-2 * τ)) *
              (Dynamics.configDiam z (t - τ) + ∫ r in (t - 2 * τ)..t, maxDzNorm dz r) -
            β * Real.exp (-2 * τ) * (∫ r in (t - 2 * τ)..t, maxDzNorm dz r) - tail) := by
        nlinarith
    _ = 4 * (∫ s in (t - τ)..t, Dynamics.configDiam z (s - τ)) +
          (4 * τ - β * Real.exp (-2 * τ) + β * (1 - Real.exp (-2 * τ))) *
            (∫ r in (t - 2 * τ)..t, maxDzNorm dz r) +
          (-(N : ℝ) * minWeight a t * Dynamics.configDiam z t - tail) +
          β * (1 - Real.exp (-2 * τ)) * Dynamics.configDiam z (t - τ) := by ring
    _ ≤ 4 * (∫ s in (t - τ)..t, lkFunctional z β τ (s - τ)) -
          ((N : ℝ) - 1) * minWeight a t * lkFunctional z β τ t +
          β * (1 - Real.exp (-2 * τ)) * lkFunctional z β τ (t - τ) := by nlinarith

end Lemma34

end Papers.arxiv_2604_18848
