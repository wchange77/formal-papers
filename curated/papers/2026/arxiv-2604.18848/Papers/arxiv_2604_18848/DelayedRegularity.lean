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
public import Papers.arxiv_2604_18848.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Delayed Interaction Regularity, Local Absolute Continuity, and Lemma 3.1

Basic speed/weight API, Lipschitz and local absolute continuity regularity on `[0, ∞)` for
`IsDelayedInteractionSol`, and Lemma 3.1 (`\label{lem:aux1}`, `\eqref{estonderiv}`) for the
delayed Hegselmann--Krause and Cucker--Smale models in `arXiv:2604.18848`.

## Main declarations

* `Papers.arxiv_2604_18848.maxDzNorm`, `Papers.arxiv_2604_18848.minWeight`: maximum agent
  speed $\max_{i \in [N]} \|dz_i(t)\|$ and minimum weight $\underline{a}(t)$.
* `Papers.arxiv_2604_18848.IsDelayedInteractionSol.lkFunctional_eq_maxDzNorm`,
  `Papers.arxiv_2604_18848.IsDelayedInteractionSol.configDiam_le_lkFunctional`: rewriting and
  diameter dominance for `lkFunctional`.
* `Papers.arxiv_2604_18848.IsDelayedInteractionSol.lipschitzOnWith_traj`,
  `Papers.arxiv_2604_18848.IsDelayedInteractionSol.locallyAC_traj`,
  `Papers.arxiv_2604_18848.IsDelayedInteractionSol.locallyAC_configDiam`,
  `Papers.arxiv_2604_18848.IsDelayedInteractionSol.locallyAC_lkFunctional`: local Lipschitz
  and local absolute continuity regularity on `[0, ∞)`.
* `Papers.arxiv_2604_18848.maxDzNorm_le_of_delayedInteractionSol`,
  `Papers.arxiv_2604_18848.maxDerivNorm_le_of_delayedInteractionSol`: Lemma 3.1
  (`\label{lem:aux1}`, `\eqref{estonderiv}`).

## Source correspondence

* `TransReactDelay_April_20_2026.tex`: `\label{lem:aux1}` (`\eqref{estonderiv}`), and local
  absolute continuity of `d_z` and `F` on `[0, ∞)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_18848

open Filter MeasureTheory PaperLib Set Topology
open scoped NNReal

/-! ### 1. Maximum Velocity Norm, Minimum Weight, and Basic Integral Helpers -/

section BasicDefs

variable {N : ℕ} [NeZero N] {E : Type*}

/-- Maximum speed $\max_{i \in [N]} \|dz_i(t)\|$ across agents at time $t$. -/
noncomputable def maxDzNorm [SeminormedAddCommGroup E] (dz : Fin N → ℝ → E) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖dz i t‖

/-- Definitional unfolding of `maxDzNorm`. -/
theorem maxDzNorm_def [SeminormedAddCommGroup E] (dz : Fin N → ℝ → E) (t : ℝ) :
    maxDzNorm dz t = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖dz i t‖ := by rfl

/-- Nonnegativity of `maxDzNorm`. -/
@[simp, grind .]
theorem maxDzNorm_nonneg [SeminormedAddCommGroup E] (dz : Fin N → ℝ → E) (t : ℝ) :
    0 ≤ maxDzNorm dz t :=
  (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖dz i t‖) (Finset.mem_univ (0 : Fin N)))

/-- Every agent speed is bounded above by `maxDzNorm`. -/
theorem norm_le_maxDzNorm [SeminormedAddCommGroup E] (dz : Fin N → ℝ → E) (i : Fin N) (t : ℝ) :
    ‖dz i t‖ ≤ maxDzNorm dz t :=
  Finset.le_sup' (fun j ↦ ‖dz j t‖) (Finset.mem_univ i)

/-- Upper-bound characterization of `maxDzNorm`. -/
@[simp, grind =]
theorem maxDzNorm_le_iff [SeminormedAddCommGroup E] {dz : Fin N → ℝ → E} {t C : ℝ} :
    maxDzNorm dz t ≤ C ↔ ∀ i : Fin N, ‖dz i t‖ ≤ C := by
  rw [maxDzNorm_def, Finset.sup'_le_iff]; simp

/-- Minimum interaction weight $\underline{a}(t) := \min_{i, j \in [N]} a_{ij}(t)$
(`\eqref{underlinea}`). -/
noncomputable def minWeight (a : Fin N → Fin N → ℝ → ℝ) (t : ℝ) : ℝ :=
  (Finset.univ ×ˢ Finset.univ).inf' (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun p : Fin N × Fin N ↦ a p.1 p.2 t

/-- Definitional unfolding of `minWeight`. -/
theorem minWeight_def (a : Fin N → Fin N → ℝ → ℝ) (t : ℝ) :
    minWeight a t =
      (Finset.univ ×ˢ Finset.univ).inf' (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun p : Fin N × Fin N ↦ a p.1 p.2 t := by rfl

/-- Every pairwise weight is at least `minWeight`. -/
theorem minWeight_le (a : Fin N → Fin N → ℝ → ℝ) (i j : Fin N) (t : ℝ) :
    minWeight a t ≤ a i j t := by
  rw [minWeight_def]
  exact Finset.inf'_le (fun p : Fin N × Fin N ↦ a p.1 p.2 t)
    (Finset.mem_product.mpr (by exact ⟨Finset.mem_univ i, Finset.mem_univ j⟩) :
      (i, j) ∈ Finset.univ ×ˢ Finset.univ)

/-- Nonnegativity of `minWeight` from pointwise weight nonnegativity. -/
theorem minWeight_nonneg {a : Fin N → Fin N → ℝ → ℝ} {t : ℝ}
    (ha : ∀ i j : Fin N, 0 ≤ a i j t) : 0 ≤ minWeight a t := by
  rw [minWeight_def]; exact Finset.le_inf' _ _ fun p _ ↦ ha p.1 p.2

omit [NeZero N] in
/-- Three-step triangle inequality `‖x - w‖ ≤ ‖x - y‖ + ‖y - z‖ + ‖z - w‖`. -/
theorem norm_sub_three_le [SeminormedAddCommGroup E] (x y z w : E) :
    ‖x - w‖ ≤ ‖x - y‖ + ‖y - z‖ + ‖z - w‖ := by
  have h : x - w = (x - y) + (y - z) + (z - w) := by abel
  have h1 : ‖(x - y) + (y - z) + (z - w)‖ ≤ ‖(x - y) + (y - z)‖ + ‖z - w‖ := norm_add_le _ _
  have h2 : ‖(x - y) + (y - z)‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _
  rw [h]; linarith

/-- Nonnegativity of interval integrals of `maxDzNorm`. -/
theorem integral_maxDzNorm_nonneg [SeminormedAddCommGroup E] (dz : Fin N → ℝ → E)
    {u v : ℝ} (huv : u ≤ v) : 0 ≤ ∫ r in u..v, maxDzNorm dz r :=
  intervalIntegral.integral_nonneg huv fun r _ ↦ maxDzNorm_nonneg dz r

omit [NeZero N] in
/-- Monotonicity of interval integrals under enlarging the lower endpoint for nonnegative
integrands. -/
theorem integral_sub_le_integral_of_nonneg {f : ℝ → ℝ} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a c) (hab : a ≤ b) (hbc : b ≤ c)
    (hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x) : ∫ x in b..c, f x ≤ ∫ x in a..c, f x := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (hab.trans hbc)]; exact Set.Icc_subset_Icc_right hbc))
    (hf.mono_set (by
      rw [uIcc_of_le hbc, uIcc_of_le (hab.trans hbc)]; exact Set.Icc_subset_Icc_left hab))
  linarith [intervalIntegral.integral_nonneg (μ := volume) hab hnonneg]

omit [NeZero N] in
/-- Monotonicity of interval integrals under shrinking the upper endpoint for nonnegative
integrands. -/
theorem integral_le_integral_sub_of_nonneg {f : ℝ → ℝ} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a c) (hab : a ≤ b) (hbc : b ≤ c)
    (hnonneg : ∀ x ∈ Set.Icc b c, 0 ≤ f x) : ∫ x in a..b, f x ≤ ∫ x in a..c, f x := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (hab.trans hbc)]; exact Set.Icc_subset_Icc_right hbc))
    (hf.mono_set (by
      rw [uIcc_of_le hbc, uIcc_of_le (hab.trans hbc)]; exact Set.Icc_subset_Icc_left hab))
  linarith [intervalIntegral.integral_nonneg (μ := volume) hbc hnonneg]

omit [NeZero N] in
/-- Row sum of off-diagonal weights in `IsDelayedInteractionSol` is at most `1`. -/
theorem sum_erase_weight_le_one {M : ℕ} (hM : 2 ≤ M)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Fin M → Fin M → ℝ → ℝ} {σ τ : ℝ}
    {z dz : Fin M → ℝ → E} (hz : IsDelayedInteractionSol M a σ τ z dz)
    (i : Fin M) {t : ℝ} (ht : 0 ≤ t) : ∑ j ∈ Finset.univ.erase i, a i j t ≤ 1 := by
  have hcard : ((Finset.univ.erase i : Finset (Fin M)).card : ℝ) = (M : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.cast_sub (by omega),
      Nat.cast_one]
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1 : (M : ℝ) - 1 ≠ 0 := by linarith
  calc
    ∑ j ∈ Finset.univ.erase i, a i j t
      ≤ ∑ _j ∈ Finset.univ.erase i, (1 / ((M : ℝ) - 1)) :=
        Finset.sum_le_sum fun j _ ↦ hz.weight_le i j ht
    _ = ((Finset.univ.erase i : Finset (Fin M)).card : ℝ) * (1 / ((M : ℝ) - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := by rw [hcard]; field_simp [hM1]

/-- `(N - 1) * minWeight a t ≤ 1` for `IsDelayedInteractionSol`. -/
theorem mul_minWeight_le_one (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ}
    {z dz : Fin N → ℝ → E} (hz : IsDelayedInteractionSol N a σ τ z dz)
    {t : ℝ} (ht : 0 ≤ t) : ((N : ℝ) - 1) * minWeight a t ≤ 1 := by
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hle := (minWeight_le a 0 0 t).trans (hz.weight_le 0 0 ht)
  calc
    ((N : ℝ) - 1) * minWeight a t ≤ ((N : ℝ) - 1) * (1 / ((N : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hle hN1.le
    _ = 1 := by field_simp [hN1.ne']

/-- Continuity of `maxDzNorm dz` on `[0, ∞)`. -/
theorem IsDelayedInteractionSol.continuousOn_maxDzNorm [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) : ContinuousOn (maxDzNorm dz) (Set.Ici 0) :=
  ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ (hz.continuousOn_dz i).norm

omit [NeZero N] in
/-- Derivative identification `deriv (z i) r = dz i r` for `r > 0`. -/
theorem IsDelayedInteractionSol.deriv_eq {M : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Fin M → Fin M → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin M → ℝ → E}
    (hz : IsDelayedInteractionSol M a σ τ z dz) (i : Fin M) {r : ℝ} (hr : 0 < r) :
    deriv (z i) r = dz i r :=
  (hz.hasDerivAt i hr).deriv

/-- Identification `maxDerivNorm z r = maxDzNorm dz r` for `r > 0`. -/
theorem IsDelayedInteractionSol.maxDerivNorm_eq_maxDzNorm [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) {r : ℝ} (hr : 0 < r) :
    maxDerivNorm z r = maxDzNorm dz r := by
  simp only [maxDerivNorm_def, maxDzNorm_def, hz.deriv_eq _ hr]

/-- Interval integrability of `maxDzNorm dz` on `[u, v]` for `0 ≤ u ≤ v`. -/
theorem IsDelayedInteractionSol.intervalIntegrable_maxDzNorm [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (maxDzNorm dz) volume u v :=
  (hz.continuousOn_maxDzNorm.mono fun (_ : ℝ) (hr : _ ∈ Set.Icc u v) ↦
    hu.trans hr.1).intervalIntegrable_of_Icc huv

omit [NeZero N] in
/-- Interval integrability of `s ↦ Dynamics.configDiam z (s - τ)` on `[u, v]` for `0 ≤ u ≤ v`. -/
theorem IsDelayedInteractionSol.intervalIntegrable_configDiam_sub {M : ℕ} [NeZero M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Fin M → Fin M → ℝ → ℝ} {σ τ : ℝ}
    {z dz : Fin M → ℝ → E} (hz : IsDelayedInteractionSol M a σ τ z dz)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun s ↦ Dynamics.configDiam z (s - τ)) volume u v :=
  ((Dynamics.continuousOn_configDiam hz.continuousOn_traj).comp
    (continuousOn_id.sub continuousOn_const)
    fun s hs ↦ by
      change -τ ≤ s - τ
      linarith [hu.trans hs.1, hz.sigma_nonneg.trans hz.sigma_le_tau]).intervalIntegrable_of_Icc
    huv

/-- Trajectory increment bound `‖z i v - z i u‖ ≤ ∫ s in u..v, maxDzNorm dz s`. -/
theorem IsDelayedInteractionSol.norm_traj_sub_le_integral [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ}
    {z dz : Fin N → ℝ → E} (hz : IsDelayedInteractionSol N a σ τ z dz) (i : Fin N)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖z i v - z i u‖ ≤ ∫ s in u..v, maxDzNorm dz s := by
  have hcont_zi : ContinuousOn (z i) (Set.Icc u v) :=
    (hz.continuousOn_traj i).mono fun _ hr ↦
      (neg_nonpos.mpr (hz.sigma_nonneg.trans hz.sigma_le_tau)).trans (hu.trans hr.1)
  have hint_dzi : IntervalIntegrable (dz i) volume u v :=
    ((hz.continuousOn_dz i).mono fun (_ : ℝ) (hr : _ ∈ Set.Icc u v) ↦
      hu.trans hr.1).intervalIntegrable_of_Icc huv
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hcont_zi
    (fun s hs ↦ hz.hasDerivAt i (hu.trans_lt hs.1)) hint_dzi]
  exact (intervalIntegral.norm_integral_le_integral_norm huv).trans
    (intervalIntegral.integral_mono_on huv hint_dzi.norm
      (hz.intervalIntegrable_maxDzNorm hu huv) fun s _ ↦ norm_le_maxDzNorm dz i s)

/-- Rewriting `lkFunctional z β τ t` in terms of `maxDzNorm dz` for `t ≥ 0`. -/
theorem IsDelayedInteractionSol.lkFunctional_eq_maxDzNorm [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) (β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    lkFunctional z β τ t =
      Dynamics.configDiam z t +
        β * ∫ s in max 0 (t - 2 * τ)..t,
          Real.exp (-(t - s)) * ∫ r in s..t, maxDzNorm dz r := by
  rw [lkFunctional_def]; congr 2
  have hlo : max 0 (t - 2 * τ) ≤ t :=
    max_le ht (by linarith [hz.sigma_nonneg.trans hz.sigma_le_tau])
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le hlo] at hs; congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr ↦ ?_)
  rw [uIoc_of_le hs.2] at hr
  exact hz.maxDerivNorm_eq_maxDzNorm ((lt_of_le_of_lt (le_max_left 0 _) hs.1).trans hr.1)

/-- Dominance `Dynamics.configDiam z t ≤ lkFunctional z β τ t` for `0 ≤ β` and `0 ≤ t`. -/
theorem IsDelayedInteractionSol.configDiam_le_lkFunctional [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    Dynamics.configDiam z t ≤ lkFunctional z β τ t := by
  rw [hz.lkFunctional_eq_maxDzNorm β ht]
  have hint : 0 ≤ ∫ s in max 0 (t - 2 * τ)..t,
      Real.exp (-(t - s)) * ∫ r in s..t, maxDzNorm dz r :=
    intervalIntegral.integral_nonneg
      (max_le ht (by linarith [hz.sigma_nonneg.trans hz.sigma_le_tau]))
      fun _ hs ↦ mul_nonneg (Real.exp_nonneg _) (integral_maxDzNorm_nonneg dz hs.2)
  linarith [mul_nonneg hβ hint]

end BasicDefs

/-! ### 2. Lipschitz Regularity, Integration Helpers, and Local Absolute Continuity -/

section LocalAC

variable {N : ℕ} [NeZero N] {E : Type*}

/-- Uniform local Lipschitz property of all agent trajectories on compact intervals
`[u, v] ⊆ [0, ∞)`. -/
theorem IsDelayedInteractionSol.lipschitzOnWith_traj [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ∃ C : ℝ≥0, ∀ i : Fin N, LipschitzOnWith C (z i) (Set.Icc u v) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hz.continuousOn_maxDzNorm.mono fun (_ : ℝ) (hr : _ ∈ Set.Icc u v) ↦ hu.trans hr.1)
  let C : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ⟨C, fun i ↦ ?_⟩
  rcases huv.eq_or_lt with rfl | huv_lt
  · intro x hx y hy; simp only [Set.Icc_self, Set.mem_singleton_iff] at hx hy; simp [hx, hy]
  · have hLip_Ioo : LipschitzOnWith C (z i) (Set.Ioo u v) := by
      refine (convex_Ioo u v).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun r hr ↦ (hz.hasDerivAt i (hu.trans_lt hr.1)).hasDerivWithinAt) fun r hr ↦ ?_
      have h2 : maxDzNorm dz r ≤ M := by
        simpa [Real.norm_of_nonneg (maxDzNorm_nonneg dz r)] using hM r ⟨hr.1.le, hr.2.le⟩
      exact Subtype.coe_le_coe.mp ((norm_le_maxDzNorm dz i r).trans (h2.trans (le_max_left M 0)))
    have hcont : ContinuousOn (z i) (Set.Icc u v) :=
      (hz.continuousOn_traj i).mono fun _ hr ↦
        (neg_nonpos.mpr (hz.sigma_nonneg.trans hz.sigma_le_tau)).trans (hu.trans hr.1)
    rw [← closure_Ioo huv_lt.ne] at hcont ⊢; exact hLip_Ioo.closure hcont

/-- Each agent trajectory is locally absolutely continuous on `[0, ∞)`. -/
theorem IsDelayedInteractionSol.locallyAC_traj [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) (i : Fin N) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    AbsolutelyContinuousOnInterval (z i) u v := by
  obtain ⟨C, hC⟩ := hz.lipschitzOnWith_traj hu huv
  rw [← uIcc_of_le huv] at hC; exact (hC i).absolutelyContinuousOnInterval

/-- The configuration diameter `Dynamics.configDiam z` is locally absolutely continuous on
`[0, ∞)`. -/
theorem IsDelayedInteractionSol.locallyAC_configDiam [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) :
    ODE.IsLocallyACOnIci (Dynamics.configDiam z) 0 := by
  intro u v hu huv
  obtain ⟨C, hC⟩ := hz.lipschitzOnWith_traj hu huv
  have hLip_d : LipschitzOnWith (2 * C) (Dynamics.configDiam z) (Set.Icc u v) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    have hbound : ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v,
        Dynamics.configDiam z s - Dynamics.configDiam z t ≤ ((2 * C : ℝ≥0) : ℝ) * dist s t := by
      intro s hs t ht; rw [sub_le_iff_le_add, Dynamics.configDiam_le_iff]; intro i j
      have hi : ‖z i s - z i t‖ ≤ (C : ℝ) * dist s t := by
        simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp (hC i) s hs t ht
      have hj : ‖z j t - z j s‖ ≤ (C : ℝ) * dist s t := by
        have hj0 := lipschitzOnWith_iff_dist_le_mul.mp (hC j) t ht s hs
        rw [dist_eq_norm, Real.dist_eq, abs_sub_comm t s] at hj0
        simpa [Real.dist_eq] using hj0
      have htri := norm_sub_three_le (z i s) (z i t) (z j t) (z j s)
      have hdt := Dynamics.norm_sub_le_configDiam z t i j
      push_cast; linarith
    intro s hs t ht; rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨hbound s hs t ht, by rw [dist_comm]; exact hbound t ht s hs⟩
  rw [← uIcc_of_le huv] at hLip_d; exact hLip_d.absolutelyContinuousOnInterval

omit [NeZero N] in
/-- Continuity on `[0, ∞)` of the indefinite integral `x ↦ ∫ r in 0..x, f r`. -/
theorem continuousOn_integral_from_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (fun x ↦ ∫ r in 0..x, f r) (Set.Ici 0) := by
  intro x hx
  have hx1 : (0 : ℝ) ≤ x + 1 := by linarith [show 0 ≤ x from hx]
  have hAC := ((hf.mono fun (_ : ℝ) (hr : _ ∈ Set.Icc 0 (x + 1)) ↦ hr.1).intervalIntegrable_of_Icc
    hx1).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hcont_Icc : ContinuousOn (fun y ↦ ∫ r in 0..y, f r) (Set.Icc 0 (x + 1)) := by
    simpa [uIcc_of_le hx1] using hAC.continuousOn
  have hmem : Set.Icc 0 (x + 1) ∈ 𝓝[Set.Ici 0] x := mem_nhdsWithin.mpr
    ⟨Set.Iio (x + 1), isOpen_Iio, mem_Iio.mpr (by linarith), fun _ ⟨hy₁, hy₂⟩ ↦ ⟨hy₂, hy₁.le⟩⟩
  exact (hcont_Icc x ⟨hx, by linarith⟩).mono_left (nhdsWithin_le_iff.mpr hmem)

omit [NeZero N] in
/-- Continuity of parametric interval integrals `s ↦ ∫ r in α s..β s, f r`. -/
theorem continuousOn_integral_endpoints {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    {α β : ℝ → ℝ} {S : Set ℝ} (hα : ContinuousOn α S) (hβ : ContinuousOn β S)
    (hα0 : ∀ s ∈ S, 0 ≤ α s) (hβ0 : ∀ s ∈ S, 0 ≤ β s) :
    ContinuousOn (fun s ↦ ∫ r in α s..β s, f r) S := by
  refine ContinuousOn.congr
    (((continuousOn_integral_from_zero hf).comp hβ hβ0).sub
      ((continuousOn_integral_from_zero hf).comp hα hα0)) fun s hs ↦ ?_
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hf.mono fun (_ : ℝ) (hr : _ ∈ Set.Icc 0 (α s)) ↦ hr.1).intervalIntegrable_of_Icc (hα0 s hs))
    ((hf.mono fun (_ : ℝ) (hr : _ ∈ Set.uIcc (α s) (β s)) ↦
      (le_min (hα0 s hs) (hβ0 s hs)).trans hr.1).intervalIntegrable)
  dsimp only [Pi.sub_apply, Function.comp_def]; linarith

omit [NeZero N] in
/-- Integration factorization for the exponential double integral in `lkFunctional`. -/
theorem integral_exp_mul_inner_eq {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ∫ s in a..t, Real.exp (-(t - s)) * ∫ r in s..t, f r =
      Real.exp (-t) *
        ((∫ r in 0..t, f r) * (∫ s in a..t, Real.exp s) -
          ∫ s in a..t, Real.exp s * ∫ r in 0..s, f r) := by
  let I : ℝ → ℝ := fun x ↦ ∫ r in 0..x, f r
  have hmin : 0 ≤ min a t := le_min ha ht
  have hf_uIcc : ContinuousOn f (Set.uIcc a t) :=
    hf.mono fun (_ : ℝ) (hr : _ ∈ Set.uIcc a t) ↦ hmin.trans hr.1
  have hsub_eq : ∀ s ∈ Set.uIcc a t,
      Real.exp (-(t - s)) * ∫ r in s..t, f r =
        Real.exp (-t) * (I t * Real.exp s - Real.exp s * I s) := fun s hs ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hf.mono fun (_ : ℝ) (hr : _ ∈ Set.Icc 0 s) ↦ hr.1).intervalIntegrable_of_Icc
        (hmin.trans hs.1))
      (hf_uIcc.mono (uIcc_subset_uIcc hs right_mem_uIcc)).intervalIntegrable
    have hsplit : ∫ r in s..t, f r = I t - I s := by dsimp only [I]; linarith
    rw [hsplit, neg_sub, sub_eq_neg_add, Real.exp_add]; ring
  have h1 : IntervalIntegrable (fun s ↦ I t * Real.exp s) volume a t :=
    (continuous_const.mul Real.continuous_exp).intervalIntegrable a t
  have h2 : IntervalIntegrable (fun s ↦ Real.exp s * I s) volume a t :=
    (Real.continuousOn_exp.mul
      ((continuousOn_integral_from_zero hf).mono fun (_ : ℝ) (hr : _ ∈ Set.uIcc a t) ↦
        hmin.trans hr.1)).intervalIntegrable
  rw [intervalIntegral.integral_congr hsub_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]

private lemma lipschitzOnWith_integral_from_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    {B : ℝ} :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ ∫ s in 0..x, g s) (Set.Icc 0 B) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.mono fun (_ : ℝ) (hr : _ ∈ Set.Icc 0 B) ↦ hr.1)
  let L : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ⟨L, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  suffices hle : ∀ x y : ℝ, x ∈ Set.Icc 0 B → y ∈ Set.Icc 0 B → x ≤ y →
      dist (∫ s in 0..x, g s) (∫ s in 0..y, g s) ≤ (L : ℝ) * dist x y by
    intro x hx y hy; rcases le_total x y with hxy | hyx
    · exact hle x y hx hy hxy
    · rw [dist_comm, dist_comm x y]; exact hle y x hy hx hyx
  intro x y hx hy hxy
  have hint_xy : IntervalIntegrable g volume x y :=
    (hg.mono fun (_ : ℝ) (hr : _ ∈ Set.Icc x y) ↦ hx.1.trans hr.1).intervalIntegrable_of_Icc hxy
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hg.mono fun (_ : ℝ) (hr : _ ∈ Set.Icc 0 x) ↦ hr.1).intervalIntegrable_of_Icc hx.1) hint_xy
  have hsub : (∫ s in 0..x, g s) - (∫ s in 0..y, g s) = -∫ s in x..y, g s := by linarith
  rw [Real.dist_eq, hsub, abs_neg, ← Real.norm_eq_abs, Real.dist_eq, abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr hxy)]
  calc
    ‖∫ s in x..y, g s‖ ≤ ∫ s in x..y, ‖g s‖ := intervalIntegral.norm_integral_le_integral_norm hxy
    _ ≤ ∫ _s in x..y, (L : ℝ) :=
        intervalIntegral.integral_mono_on hxy hint_xy.norm intervalIntegrable_const fun s hs ↦
          (hM s ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩).trans (le_max_left M 0)
    _ = (L : ℝ) * (y - x) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma locallyAC_integral_from_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) :
    ODE.IsLocallyACOnIci (fun t ↦ ∫ s in 0..t, g s) 0 := by
  intro u v hu huv
  obtain ⟨L, hL⟩ := lipschitzOnWith_integral_from_zero hg (B := v)
  have hL' : LipschitzOnWith L (fun t ↦ ∫ s in 0..t, g s) (Set.uIcc u v) := by
    rw [uIcc_of_le huv]; exact hL.mono (Set.Icc_subset_Icc_left hu)
  exact hL'.absolutelyContinuousOnInterval

private lemma locallyAC_integral_comp_max {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) (τ : ℝ) :
    ODE.IsLocallyACOnIci (fun t ↦ ∫ s in max 0 (t - 2 * τ)..t, g s) 0 := by
  intro u v hu huv
  let G : ℝ → ℝ := fun x ↦ ∫ s in 0..x, g s
  let B : ℝ := max v (v - 2 * τ)
  obtain ⟨L, hL⟩ := lipschitzOnWith_integral_from_zero hg (B := B)
  have ha_lip : LipschitzWith 1 (fun t : ℝ ↦ max 0 (t - 2 * τ)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
      constructor <;> cases le_total 0 (x - 2 * τ) <;> cases le_total 0 (y - 2 * τ) <;>
        simp only [max_eq_left, max_eq_right, *] <;> cases abs_cases (x - y) <;> linarith
  have hGa_lip := hL.comp ha_lip.lipschitzOnWith fun (_ : ℝ) (ht : _ ∈ Set.Icc u v) ↦
    ⟨le_max_left 0 _, max_le (le_trans (hu.trans huv) (le_max_left _ _))
      ((sub_le_sub_right ht.2 _).trans (le_max_right _ _))⟩
  have hG_lip := hL.mono fun (_ : ℝ) (ht : _ ∈ Set.Icc u v) ↦
    ⟨hu.trans ht.1, ht.2.trans (le_max_left _ _)⟩
  rw [← uIcc_of_le huv] at hG_lip hGa_lip
  refine (hG_lip.absolutelyContinuousOnInterval.sub
    hGa_lip.absolutelyContinuousOnInterval).congr fun t ht ↦ ?_
  rw [uIcc_of_le huv] at ht
  change G t - G (max 0 (t - 2 * τ)) = ∫ s in max 0 (t - 2 * τ)..t, g s
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hg.mono fun (_ : ℝ) (hr : _ ∈ Set.Icc 0 (max 0 (t - 2 * τ))) ↦ hr.1).intervalIntegrable_of_Icc
      (le_max_left 0 _))
    ((hg.mono fun (_ : ℝ) (hr : _ ∈ Set.uIcc (max 0 (t - 2 * τ)) t) ↦
      (le_min (le_max_left 0 _) (hu.trans ht.1)).trans hr.1).intervalIntegrable)
  dsimp only [G]; linarith

/-- The Lyapunov--Krasovskii functional `lkFunctional z β τ` is locally absolutely continuous on
`[0, ∞)`. -/
theorem IsDelayedInteractionSol.locallyAC_lkFunctional [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) (β : ℝ) :
    ODE.IsLocallyACOnIci (lkFunctional z β τ) 0 := by
  let f : ℝ → ℝ := maxDzNorm dz
  have hf : ContinuousOn f (Set.Ici 0) := hz.continuousOn_maxDzNorm
  have htot_ac := hz.locallyAC_configDiam.add
    (((ODE.isLocallyACOnIci_of_contDiffOn ((Real.contDiff_exp.comp contDiff_neg).contDiffOn)).mul
      (((locallyAC_integral_from_zero hf).mul
        (locallyAC_integral_comp_max Real.continuous_exp.continuousOn τ)).sub
        (locallyAC_integral_comp_max
          (Real.continuousOn_exp.mul (continuousOn_integral_from_zero hf)) τ))).smul β)
  intro u v hu huv
  refine (htot_ac hu huv).congr fun t ht ↦ ?_
  rw [uIcc_of_le huv] at ht
  rw [hz.lkFunctional_eq_maxDzNorm β (hu.trans ht.1),
    integral_exp_mul_inner_eq hf (le_max_left 0 _) (hu.trans ht.1)]
  rfl

end LocalAC

/-! ### 3. Lemma 3.1: Velocity Bound -/

section Lemma31

/-- **Lemma 3.1** (`\label{lem:aux1}`, `\eqref{estonderiv}`): for all $t \ge \tau$,
$$\max_{i \in [N]} \|dz_i(t)\| \le d_z(t - \tau) + \int_{t - \tau}^{t - \sigma}
\max_{i \in [N]} \|dz_i(s)\|\,ds.$$ -/
theorem maxDzNorm_le_of_delayedInteractionSol {N : ℕ} [NeZero N] (hN : 2 ≤ N) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) {t : ℝ} (ht : τ ≤ t) :
    maxDzNorm dz t ≤
      Dynamics.configDiam z (t - τ) + ∫ s in (t - τ)..(t - σ), maxDzNorm dz s := by
  have ht0 : 0 ≤ t := (hz.sigma_nonneg.trans hz.sigma_le_tau).trans ht
  rw [maxDzNorm_le_iff]; intro i
  have hincr : ‖z i (t - τ) - z i (t - σ)‖ ≤ ∫ s in (t - τ)..(t - σ), maxDzNorm dz s := by
    rw [norm_sub_rev]
    exact hz.norm_traj_sub_le_integral i (sub_nonneg.mpr ht) (sub_le_sub_left hz.sigma_le_tau t)
  have hpair : ∀ j : Fin N, ‖z j (t - τ) - z i (t - σ)‖ ≤
      Dynamics.configDiam z (t - τ) + ‖z i (t - τ) - z i (t - σ)‖ := fun j ↦ by
    have h : z j (t - τ) - z i (t - σ) =
        (z j (t - τ) - z i (t - τ)) + (z i (t - τ) - z i (t - σ)) := by abel
    exact (by rw [h]; exact norm_add_le _ _ : ‖z j (t - τ) - z i (t - σ)‖ ≤ _).trans
      (add_le_add_left (Dynamics.norm_sub_le_configDiam z (t - τ) j i) _)
  have hnonneg : 0 ≤ Dynamics.configDiam z (t - τ) + ‖z i (t - τ) - z i (t - σ)‖ :=
    add_nonneg (Dynamics.configDiam_nonneg z (t - τ)) (norm_nonneg _)
  calc
    ‖dz i t‖
      = ‖∑ j ∈ Finset.univ.erase i, a i j t • (z j (t - τ) - z i (t - σ))‖ := by
          rw [hz.dz_eq i ht0]
    _ ≤ ∑ j ∈ Finset.univ.erase i, a i j t * ‖z j (t - τ) - z i (t - σ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hz.weight_nonneg i j ht0)])
    _ ≤ (∑ j ∈ Finset.univ.erase i, a i j t) *
          (Dynamics.configDiam z (t - τ) + ‖z i (t - τ) - z i (t - σ)‖) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hpair j) (hz.weight_nonneg i j ht0)
    _ ≤ 1 * (Dynamics.configDiam z (t - τ) + ‖z i (t - τ) - z i (t - σ)‖) :=
          mul_le_mul_of_nonneg_right (sum_erase_weight_le_one hN hz i ht0) hnonneg
    _ ≤ Dynamics.configDiam z (t - τ) + ∫ s in (t - τ)..(t - σ), maxDzNorm dz s := by linarith

/-- **Lemma 3.1** (`\label{lem:aux1}`, `\eqref{estonderiv}`) expressed directly in terms of
`maxDerivNorm z` for all `t ≥ τ` with `0 < t`. -/
theorem maxDerivNorm_le_of_delayedInteractionSol {N : ℕ} [NeZero N] (hN : 2 ≤ N) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : Fin N → Fin N → ℝ → ℝ} {σ τ : ℝ} {z dz : Fin N → ℝ → E}
    (hz : IsDelayedInteractionSol N a σ τ z dz) {t : ℝ} (ht_pos : 0 < t) (ht : τ ≤ t) :
    maxDerivNorm z t ≤
      Dynamics.configDiam z (t - τ) + ∫ s in (t - τ)..(t - σ), maxDerivNorm z s := by
  have hint_eq : ∫ s in (t - τ)..(t - σ), maxDerivNorm z s =
      ∫ s in (t - τ)..(t - σ), maxDzNorm dz s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s hs hmem
    rw [Set.mem_compl_singleton_iff] at hs
    rw [uIoc_of_le (sub_le_sub_left hz.sigma_le_tau t)] at hmem
    have hs_pos : 0 < s := lt_of_le_of_ne ((sub_nonneg.mpr ht).trans hmem.1.le) hs.symm
    exact hz.maxDerivNorm_eq_maxDzNorm hs_pos
  rw [hz.maxDerivNorm_eq_maxDzNorm ht_pos, hint_eq]
  exact maxDzNorm_le_of_delayedInteractionSol hN hz ht

end Lemma31

end Papers.arxiv_2604_18848
