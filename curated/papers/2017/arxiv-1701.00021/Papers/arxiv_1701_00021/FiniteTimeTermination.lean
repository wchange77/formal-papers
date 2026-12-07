module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mangal Prakash, Saurav Talukdar, Sandeep
   Attree, Vikas Yadav, Murti V. Salapaka, "Distributed Finite-Time Termination of Consensus in the
   Presence of Delays", arXiv:1701.00021 (v1), https://arxiv.org/abs/1701.00021. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Papers.arxiv_1701_00021.ConsensusBounds
public import Papers.arxiv_1701_00021.MaxMinProtocol
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Finite-Time Termination of Consensus and Average Consensus with Delays

This module formalizes the finite-time termination theory for distributed consensus and average
consensus in the presence of fixed and time-varying bounded communication delays from Sections 3.B,
4, Appendix B.A, and Appendix C of Prakash, Talukdar, Attree, Yadav, and Salapaka
(`arXiv:1701.00021v1`).

## Main declarations
- `Papers.arxiv_1701_00021.lemma_3_6_timeVarying`, `lemma_3_6`: convergence of horizon-initialized
  Algorithm 1 epoch extrema $\bar{\alpha}(j)$, $\underline{\alpha}(j)$ to $\alpha$ and epoch
  spread $\beta(j)$ to $0$.
- `Papers.arxiv_1701_00021.algo1_termination_accuracy_timeVarying`, `algo1_termination_accuracy`,
  `theorem_3_2_timeVarying`, `theorem_3_2`: finite-time termination and universal post-termination
  accuracy ($|x_i(k') - \alpha| < \rho$ and $M(k') - m(k') < \rho$ for all $k' \ge T_c$) of
  horizon-initialized Algorithm 1 under any $\rho > 0$, plus the literal instantaneous-reset
  premature-termination counterexamples `algo1_instant_premature_termination_counterexample` and
  `algo2_instant_premature_termination_counterexample`.
- `Papers.arxiv_1701_00021.delayedMass`, `delayedMass_succ`, `delayedMass_eq_zero`: total
  conserved mass (including packets in transit) for column-stochastic delayed linear iterations.
- `Papers.arxiv_1701_00021.ratioConsensus_isPrimitive`, `theorem_4_1`,
  `theorem_4_1_doublyStochastic`: primitivity of compatible self-looped weight matrices on
  strongly connected digraphs and asymptotic ratio/average consensus under bounded delays.
- `Papers.arxiv_1701_00021.appendix_C_universal_bound`, `appendix_C_ratio_bounds`,
  `appendix_C_tendsto_zero`, `appendix_C_negative_sum_counterexample`,
  `appendix_C_large_rho_counterexample`, `section_4_post_eq18_sign_counterexample`: universal
  average-consensus ratio deviation bound, positive-regime bounds, asymptotic vanishing as
  $\rho \to 0^+$, and counterexamples documenting the sign and positivity gaps in Section 4.A and
  Appendix C.
- `Papers.arxiv_1701_00021.algorithm_2_termination_accuracy`,
  `algorithm_2_finite_time_termination`, `algorithm_2_achieves_tolerance`: finite-time termination
  of Algorithm 2 coupled to the universal Appendix C ratio-error bound and end-to-end
  $\varepsilon$-accuracy guarantee.

## Source correspondence
- Section 3.B, Lemma 3.6, Algorithm 1, Theorem 3.2 (`arXiv:1701.00021v1`, pp. 5–6).
- Section 4 and Section 4.A, Definition 2, Assumptions B1–B4, Theorem 4.1, Equations (13)–(18),
  Algorithm 2 (`arXiv:1701.00021v1`, pp. 6–7).
- Appendix B.A, Remark 4 (`arXiv:1701.00021v1`, p. 14).
- Appendix C, Equations (34)–(36) (`arXiv:1701.00021v1`, p. 14).

## Formalization notes
- Algorithm 1 (p. 5, lines 6–7 & 22–23) resets `MXP`/`MNP` from instantaneous node states
  $x_i(j T^*)$, which allows premature termination while delayed in-transit packets remain outside
  the instantaneous range (`algo1_instant_premature_termination_counterexample`,
  `algo2_instant_premature_termination_counterexample`). Initializing `MXP`/`MNP` from the local
  $\bar{\tau}$-horizon extrema `localHorizonMax`/`localHorizonMin` (Eqs. (2)–(3)) restores exact
  post-termination accuracy (`algo1_termination_accuracy`, `theorem_3_2`,
  `algorithm_2_termination_accuracy`, `algorithm_2_achieves_tolerance`).
- Section 4.A (pp. 6–7, Eqs. (16)–(18)) and Appendix C (p. 14, Eqs. (34)–(36)): the two-sided
  ratio enclosure $(\tilde{\alpha} - \rho)/(\tilde{\sigma} + \rho) \le \alpha/\sigma \le
  (\tilde{\alpha} + \rho)/(\tilde{\sigma} - \rho)$ requires both $\rho < \tilde{\sigma}$ and
  $\rho \le \tilde{\alpha}$, and the post-(18) display on p. 7 reverses the subtraction order.
  See `Papers/arxiv-1701.00021/README.md` (`## Formalization Notes`), `appendix_C_universal_bound`,
  and the counterexample theorems below.
-/

public section

namespace Papers.arxiv_1701_00021

open Filter Topology
open scoped Matrix

section Algorithm1Termination

variable {V : Type*}

/-- Under bounded time-varying delays, if every agent trajectory converges to $\alpha$, then
both the horizon-initialized upper max-consensus epoch sequence and lower min-consensus epoch
sequence converge to $\alpha$, and the epoch spread $\bar{\alpha}(j) - \underline{\alpha}(j)$
converges to $0$ as $j \to \infty$. -/
theorem lemma_3_6_timeVarying [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {α : ℝ}
    (hx : ∀ i : V,
      Tendsto (fun k : ℕ ↦ delayedConsensusSeq P τ xInit (k : ℤ) i) atTop (𝓝 α)) :
    Tendsto (algo1EpochMax G τbar (delayedConsensusSeq P τ xInit)) atTop (𝓝 α) ∧
      Tendsto (algo1EpochMin G τbar (delayedConsensusSeq P τ xInit)) atTop (𝓝 α) ∧
      Tendsto (algo1EpochSpread G τbar (delayedConsensusSeq P τ xInit)) atTop (𝓝 0) := by
  have hConn : G.IsStronglyConnected := (isTimeVaryingConsensusSetup_iff.mp hSetup).1
  set x := delayedConsensusSeq P τ xInit
  obtain ⟨hM, hm, hS⟩ := corollary_3_2_timeVarying hSetup xInit hx
  have hmax_eq : algo1EpochMax G τbar x =
      fun j ↦ horizonMax τbar x (j * horizonPeriod G τbar) :=
    funext fun j ↦ algo1EpochMax_eq_horizonMax hConn τbar x j
  have hmin_eq : algo1EpochMin G τbar x =
      fun j ↦ horizonMin τbar x (j * horizonPeriod G τbar) :=
    funext fun j ↦ algo1EpochMin_eq_horizonMin hConn τbar x j
  have hsp_eq : algo1EpochSpread G τbar x =
      fun j ↦ horizonMax τbar x (j * horizonPeriod G τbar) -
        horizonMin τbar x (j * horizonPeriod G τbar) :=
    funext fun j ↦ algo1EpochSpread_eq_sub hConn τbar x j
  exact ⟨hmax_eq ▸ hM, hmin_eq ▸ hm, hsp_eq ▸ hS⟩

/-- Under fixed bounded delays, if every agent trajectory converges to $\alpha$, then both the
horizon-initialized upper max-consensus epoch sequence and lower min-consensus epoch sequence
converge to $\alpha$, and the epoch spread converges to $0$ as $j \to \infty$. -/
theorem lemma_3_6 [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {α : ℝ}
    (hx : ∀ i : V,
      Tendsto (fun k : ℕ ↦ fixedDelayConsensusSeq P τ xInit (k : ℤ) i) atTop (𝓝 α)) :
    Tendsto (algo1EpochMax G τbar (fixedDelayConsensusSeq P τ xInit)) atTop (𝓝 α) ∧
      Tendsto (algo1EpochMin G τbar (fixedDelayConsensusSeq P τ xInit)) atTop (𝓝 α) ∧
      Tendsto (algo1EpochSpread G τbar (fixedDelayConsensusSeq P τ xInit)) atTop (𝓝 0) := by
  rw [fixedDelayConsensusSeq_def] at hx ⊢
  exact lemma_3_6_timeVarying hSetup.toTimeVarying xInit hx

/-- Universal post-termination accuracy of horizon-initialized Algorithm 1 under time-varying
bounded delays: whenever `Algo1TerminatesBy` holds at step $T_c$ with tolerance $\rho$, for every
subsequent step $k' \ge T_c$ and every agent $i$, the consensus error $|x_i(k') - \alpha|$, the
global horizon spread $M(k') - m(k')$, and the instantaneous spread $\max x(k') - \min x(k')$ are
all strictly less than $\rho$. -/
theorem algo1_termination_accuracy_timeVarying [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {α ρ : ℝ}
    (hx : ∀ i : V,
      Tendsto (fun k : ℕ ↦ delayedConsensusSeq P τ xInit (k : ℤ) i) atTop (𝓝 α))
    {Tc : ℕ}
    (hTerm : Algo1TerminatesBy G τbar (delayedConsensusSeq P τ xInit) ρ Tc) :
    ∀ k' : ℕ, Tc ≤ k' → ∀ i : V,
      |delayedConsensusSeq P τ xInit (k' : ℤ) i - α| < ρ ∧
        horizonMax τbar (delayedConsensusSeq P τ xInit) k' -
          horizonMin τbar (delayedConsensusSeq P τ xInit) k' < ρ ∧
        netMax (delayedConsensusSeq P τ xInit) k' -
          netMin (delayedConsensusSeq P τ xInit) k' < ρ := by
  obtain ⟨hConn, _, hP, _, hτ⟩ := isTimeVaryingConsensusSetup_iff.mp hSetup
  obtain ⟨j, hjTc, hsp⟩ := algo1TerminatesBy_def G τbar _ ρ Tc ▸ hTerm
  rw [algo1EpochSpread_eq_sub hConn τbar _ j] at hsp
  intro k' hk' i
  have hjk' : j * horizonPeriod G τbar ≤ k' :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_succ j)) (le_trans hjTc hk')
  have hM_le : horizonMax τbar (delayedConsensusSeq P τ xInit) k' ≤
      horizonMax τbar (delayedConsensusSeq P τ xInit) (j * horizonPeriod G τbar) :=
    horizonMax_anti hP hτ xInit hjk'
  have hm_ge : horizonMin τbar (delayedConsensusSeq P τ xInit) (j * horizonPeriod G τbar) ≤
      horizonMin τbar (delayedConsensusSeq P τ xInit) k' :=
    horizonMin_mono hP hτ xInit hjk'
  have hspread_k' :
      horizonMax τbar (delayedConsensusSeq P τ xInit) k' -
        horizonMin τbar (delayedConsensusSeq P τ xInit) k' < ρ := by
    linarith
  have hnet_k' :
      netMax (delayedConsensusSeq P τ xInit) k' -
        netMin (delayedConsensusSeq P τ xInit) k' < ρ := by
    have h1 := netMax_le_horizonMax τbar (delayedConsensusSeq P τ xInit) k'
    have h2 := horizonMin_le_netMin τbar (delayedConsensusSeq P τ xInit) k'
    linarith
  have hxi_le : delayedConsensusSeq P τ xInit (k' : ℤ) i ≤
      horizonMax τbar (delayedConsensusSeq P τ xInit) k' :=
    lemma_B1_upper hP hτ xInit le_rfl i
  have hxi_ge : horizonMin τbar (delayedConsensusSeq P τ xInit) k' ≤
      delayedConsensusSeq P τ xInit (k' : ℤ) i :=
    lemma_B1_lower hP hτ xInit le_rfl i
  have hα_le : α ≤ horizonMax τbar (delayedConsensusSeq P τ xInit) k' :=
    le_of_tendsto (hx i) <| by
      filter_upwards [eventually_ge_atTop k'] with m hm
      exact lemma_B1_upper hP hτ xInit hm i
  have hα_ge : horizonMin τbar (delayedConsensusSeq P τ xInit) k' ≤ α :=
    ge_of_tendsto (hx i) <| by
      filter_upwards [eventually_ge_atTop k'] with m hm
      exact lemma_B1_lower hP hτ xInit hm i
  have habs : |delayedConsensusSeq P τ xInit (k' : ℤ) i - α| < ρ := by
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨habs, hspread_k', hnet_k'⟩

/-- Universal post-termination accuracy of horizon-initialized Algorithm 1 for fixed bounded
delays. -/
theorem algo1_termination_accuracy [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {α ρ : ℝ}
    (hx : ∀ i : V,
      Tendsto (fun k : ℕ ↦ fixedDelayConsensusSeq P τ xInit (k : ℤ) i) atTop (𝓝 α))
    {Tc : ℕ}
    (hTerm : Algo1TerminatesBy G τbar (fixedDelayConsensusSeq P τ xInit) ρ Tc) :
    ∀ k' : ℕ, Tc ≤ k' → ∀ i : V,
      |fixedDelayConsensusSeq P τ xInit (k' : ℤ) i - α| < ρ ∧
        horizonMax τbar (fixedDelayConsensusSeq P τ xInit) k' -
          horizonMin τbar (fixedDelayConsensusSeq P τ xInit) k' < ρ ∧
        netMax (fixedDelayConsensusSeq P τ xInit) k' -
          netMin (fixedDelayConsensusSeq P τ xInit) k' < ρ := by
  rw [fixedDelayConsensusSeq_def] at hx hTerm ⊢
  exact algo1_termination_accuracy_timeVarying hSetup.toTimeVarying xInit hx hTerm

/-- Under bounded time-varying delays, for any positive stopping tolerance $\rho > 0$, the
horizon-initialized epoch spread falls strictly below $\rho$ for all sufficiently large epochs
$j \ge j_0$, finite-time termination holds by some step $T_c$, and every termination time $T_c$
guarantees $|x_i(k') - \alpha| < \rho$ and $M(k') - m(k') < \rho$ for all $k' \ge T_c$ and every
agent $i$. -/
theorem theorem_3_2_timeVarying [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      algo1EpochSpread G τbar (delayedConsensusSeq P τ xInit) j < ρ) ∧
    (∃ Tc : ℕ, Algo1TerminatesBy G τbar (delayedConsensusSeq P τ xInit) ρ Tc) ∧
    (∃ α : ℝ,
      (∀ i : V,
        Tendsto (fun k : ℕ ↦ delayedConsensusSeq P τ xInit (k : ℤ) i) atTop (𝓝 α)) ∧
      ∀ Tc : ℕ, Algo1TerminatesBy G τbar (delayedConsensusSeq P τ xInit) ρ Tc →
        ∀ k' : ℕ, Tc ≤ k' → ∀ i : V,
          |delayedConsensusSeq P τ xInit (k' : ℤ) i - α| < ρ ∧
            horizonMax τbar (delayedConsensusSeq P τ xInit) k' -
              horizonMin τbar (delayedConsensusSeq P τ xInit) k' < ρ) := by
  obtain ⟨α, hx⟩ := theorem_2_1_timeVarying hSetup xInit
  obtain ⟨_, _, hspread⟩ := lemma_3_6_timeVarying hSetup xInit hx
  rw [Metric.tendsto_atTop] at hspread
  obtain ⟨j₀, hj₀⟩ := hspread ρ hρ
  have hforall : ∀ j : ℕ, j₀ ≤ j →
      algo1EpochSpread G τbar (delayedConsensusSeq P τ xInit) j < ρ := by
    intro j hj
    have hdist := hj₀ j hj
    rw [Real.dist_eq, sub_zero] at hdist
    exact lt_of_le_of_lt (le_abs_self _) hdist
  refine ⟨⟨j₀, hforall⟩, ⟨(j₀ + 1) * horizonPeriod G τbar, ?_⟩, α, hx, ?_⟩
  · rw [algo1TerminatesBy_def]
    exact ⟨j₀, le_rfl, hforall j₀ le_rfl⟩
  · intro Tc hTerm k' hk' i
    obtain ⟨habs, hsp, _⟩ := algo1_termination_accuracy_timeVarying hSetup xInit hx hTerm k' hk' i
    exact ⟨habs, hsp⟩

/-- Under fixed bounded communication delays, for any positive stopping tolerance $\rho > 0$, the
horizon-initialized epoch spread falls strictly below $\rho$ for all sufficiently large epochs
$j \ge j_0$, finite-time termination holds by some step $T_c$, and every termination time $T_c$
guarantees $|x_i(k') - \alpha| < \rho$ and $M(k') - m(k') < \rho$ for all $k' \ge T_c$ and every
agent $i$. -/
theorem theorem_3_2 [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      algo1EpochSpread G τbar (fixedDelayConsensusSeq P τ xInit) j < ρ) ∧
    (∃ Tc : ℕ, Algo1TerminatesBy G τbar (fixedDelayConsensusSeq P τ xInit) ρ Tc) ∧
    (∃ α : ℝ,
      (∀ i : V,
        Tendsto (fun k : ℕ ↦ fixedDelayConsensusSeq P τ xInit (k : ℤ) i) atTop (𝓝 α)) ∧
      ∀ Tc : ℕ, Algo1TerminatesBy G τbar (fixedDelayConsensusSeq P τ xInit) ρ Tc →
        ∀ k' : ℕ, Tc ≤ k' → ∀ i : V,
          |fixedDelayConsensusSeq P τ xInit (k' : ℤ) i - α| < ρ ∧
            horizonMax τbar (fixedDelayConsensusSeq P τ xInit) k' -
              horizonMin τbar (fixedDelayConsensusSeq P τ xInit) k' < ρ) := by
  rw [fixedDelayConsensusSeq_def]
  exact theorem_3_2_timeVarying hSetup.toTimeVarying xInit hρ

end Algorithm1Termination

section MassConservationAndRatioConsensus

variable {V : Type*}

/-- Total conserved network mass (including packets in transit on delayed links) at step $k \ge 0$
for a column-stochastic delayed linear iteration. -/
def delayedMass [Fintype V] (P : Matrix V V ℝ) (τ : V → V → ℕ) (x : ℤ → V → ℝ) (k : ℕ) : ℝ :=
  ∑ i : V, x (k : ℤ) i +
    ∑ i : V, ∑ j : V, ∑ r ∈ Finset.Ioc 0 (τ i j), P i j * x ((k : ℤ) - (r : ℤ)) j

lemma delayedMass_def [Fintype V] (P : Matrix V V ℝ) (τ : V → V → ℕ) (x : ℤ → V → ℝ) (k : ℕ) :
    delayedMass P τ x k =
      ∑ i : V, x (k : ℤ) i +
        ∑ i : V, ∑ j : V, ∑ r ∈ Finset.Ioc 0 (τ i j), P i j * x ((k : ℤ) - (r : ℤ)) j := by
  rfl

private lemma shift_Ioc_sum (f : ℕ → ℝ) (d : ℕ) :
    f (d + 1) + ∑ r ∈ Finset.Ioc 0 d, f r = f 1 + ∑ r ∈ Finset.Ioc 0 d, f (r + 1) := by
  have htop : ∑ r ∈ Finset.Ioc 0 (d + 1), f r = (∑ r ∈ Finset.Ioc 0 d, f r) + f (d + 1) :=
    Finset.sum_Ioc_succ_top (Nat.zero_le d) f
  have hmap : Finset.Ioc 0 (d + 1) =
      insert 1 ((Finset.Ioc 0 d).map ⟨(· + 1), Nat.succ_injective⟩) := by
    ext r
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hr0, hrd⟩
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr0) with rfl | hr1
      · exact Or.inl rfl
      · exact Or.inr ⟨r - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨a, ⟨ha0, had⟩, rfl⟩) <;> omega
  have hnotmem : (1 : ℕ) ∉ (Finset.Ioc 0 d).map ⟨(· + 1), Nat.succ_injective⟩ := by
    simp only [Finset.mem_map, Finset.mem_Ioc, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro a ha0 heq
    omega
  have hbot : ∑ r ∈ Finset.Ioc 0 (d + 1), f r = f 1 + ∑ r ∈ Finset.Ioc 0 d, f (r + 1) := by
    rw [hmap, Finset.sum_insert hnotmem, Finset.sum_map]
    rfl
  linarith

/-- Single-step conservation of total network plus in-transit mass under column-stochastic
weights and fixed link delays. -/
theorem delayedMass_succ [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.colStochastic ℝ V)
    (τ : V → V → ℕ) (xInit : ℕ → V → ℝ) (k : ℕ) :
    delayedMass P τ (fixedDelayConsensusSeq P τ xInit) (k + 1) =
      delayedMass P τ (fixedDelayConsensusSeq P τ xInit) k := by
  let x := fixedDelayConsensusSeq P τ xInit
  have hnode : ∑ i : V, x ((k + 1 : ℕ) : ℤ) i =
      ∑ i : V, ∑ j : V, P i j * x ((k : ℤ) - (τ i j : ℤ)) j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [x]
    rw [fixedDelayConsensusSeq_succ]
  have hlink : ∀ i j : V,
      P i j * x ((k : ℤ) - (τ i j : ℤ)) j +
          ∑ r ∈ Finset.Ioc 0 (τ i j), P i j * x (((k + 1 : ℕ) : ℤ) - (r : ℤ)) j =
        P i j * x (k : ℤ) j +
          ∑ r ∈ Finset.Ioc 0 (τ i j), P i j * x ((k : ℤ) - (r : ℤ)) j := by
    intro i j
    have hsh := shift_Ioc_sum
      (fun r : ℕ ↦ P i j * x (((k + 1 : ℕ) : ℤ) - (r : ℤ)) j) (τ i j)
    have h1 : (((k + 1 : ℕ) : ℤ) - ((τ i j + 1 : ℕ) : ℤ)) = (k : ℤ) - (τ i j : ℤ) := by
      push_cast; ring
    have h2 : (((k + 1 : ℕ) : ℤ) - (1 : ℕ)) = (k : ℤ) := by push_cast; ring
    have h3 : ∀ r : ℕ, (((k + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)) = (k : ℤ) - (r : ℤ) := by
      intro r; push_cast; ring
    simp only [h1, h2, h3] at hsh
    exact hsh
  have hcol : ∑ i : V, ∑ j : V, P i j * x (k : ℤ) j = ∑ j : V, x (k : ℤ) j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, Matrix.sum_col_of_mem_colStochastic hP j, one_mul]
  change delayedMass P τ x (k + 1) = delayedMass P τ x k
  rw [delayedMass_def, delayedMass_def, hnode, ← Finset.sum_add_distrib]
  have hinner : ∑ i : V,
      ((∑ j : V, P i j * x ((k : ℤ) - (τ i j : ℤ)) j) +
        ∑ j : V, ∑ r ∈ Finset.Ioc 0 (τ i j), P i j * x (((k + 1 : ℕ) : ℤ) - (r : ℤ)) j) =
      ∑ i : V,
        ((∑ j : V, P i j * x (k : ℤ) j) +
          ∑ j : V, ∑ r ∈ Finset.Ioc 0 (τ i j), P i j * x ((k : ℤ) - (r : ℤ)) j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hlink i j
  rw [hinner, Finset.sum_add_distrib, hcol]

/-- Invariance of total network mass under zero-pre-history initialization (`zeroPastInit x0`):
for all $k \ge 0$, the total node plus in-transit mass equals $\sum_{i \in V} x_0(i)$. -/
theorem delayedMass_eq_zero [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.colStochastic ℝ V)
    (τ : V → V → ℕ) (x0 : V → ℝ) (k : ℕ) :
    delayedMass P τ (fixedDelayConsensusSeq P τ (zeroPastInit x0)) k = ∑ i : V, x0 i := by
  have hconst : delayedMass P τ (fixedDelayConsensusSeq P τ (zeroPastInit x0)) k =
      delayedMass P τ (fixedDelayConsensusSeq P τ (zeroPastInit x0)) 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [delayedMass_succ hP, ih]
  rw [hconst, delayedMass_def]
  have hzero : ∑ i : V, fixedDelayConsensusSeq P τ (zeroPastInit x0) (0 : ℕ) i = ∑ i : V, x0 i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have htransit : ∑ i : V, ∑ j : V, ∑ r ∈ Finset.Ioc 0 (τ i j),
      P i j * fixedDelayConsensusSeq P τ (zeroPastInit x0) ((0 : ℕ) - (r : ℤ)) j = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Ioc.mp hr).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr1
    have hneg : ((0 : ℕ) : ℤ) - ((1 + m : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hneg, fixedDelayConsensusSeq_neg_ofNat, zeroPastInit_succ, mul_zero]
  rw [hzero, htransit, add_zero]

private lemma ratioConsensus_supportDigraph_eq_reverse
    {G : Digraph V} {P : Matrix V V ℝ} (hCompat : IsCompatibleWeight G P) :
    P.supportDigraph = G.reverse := by
  ext i j
  simp [Matrix.supportDigraph_adj, Digraph.reverse_adj, hCompat.pos_iff]

private lemma ratioConsensus_transpose_isIrreducible
    {G : Digraph V} {P : Matrix V V ℝ}
    (hG : G.IsStronglyConnected) (hLoop : HasSelfLoops G) (hCompat : IsCompatibleWeight G P) :
    Pᵀ.IsIrreducible := by
  have hPT_nonneg : ∀ i j : V, 0 ≤ Pᵀ i j := fun i j ↦ hCompat.nonneg j i
  have hPT_supp : Pᵀ.supportDigraph = G := by
    rw [Matrix.supportDigraph_transpose, ratioConsensus_supportDigraph_eq_reverse hCompat,
      Digraph.reverse_reverse]
  rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hPT_nonneg, hPT_supp]
  refine ⟨hG, fun i ↦ ⟨i, ?_⟩⟩
  rw [Matrix.transpose_apply]
  exact (hCompat.pos_iff i i).mpr (hasSelfLoops_iff.mp hLoop i)

/-- Every column-stochastic weight matrix compatible with a strongly connected digraph with
self-loops is primitive. -/
theorem ratioConsensus_isPrimitive [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsRatioConsensusSetup G P τ τbar) :
    P.IsPrimitive := by
  obtain ⟨hG, hLoop, _, hCompat, _⟩ := isRatioConsensusSetup_iff.mp hSetup
  have hP_nonneg : ∀ i j : V, 0 ≤ P i j := hCompat.nonneg
  have hP_pos_diag : ∀ i : V, 0 < P i i := fun i ↦
    (hCompat.pos_iff i i).mpr (hasSelfLoops_iff.mp hLoop i)
  have hP_irr : P.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hP_nonneg,
      ratioConsensus_supportDigraph_eq_reverse hCompat]
    exact ⟨hG.reverse, fun i ↦ ⟨i, hP_pos_diag i⟩⟩
  exact Matrix.isPrimitive_of_isIrreducible_of_pos_diag hP_irr
    ⟨Classical.arbitrary V, hP_pos_diag _⟩

private lemma normalized_consensus_setup [Fintype V] [DecidableEq V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsRatioConsensusSetup G P τ τbar)
    {π : V → ℝ} (hπ_pos : ∀ i : V, 0 < π i) (hPπ : ∀ i : V, ∑ j : V, P i j * π j = π i) :
    IsConsensusSetup G (Matrix.of fun i j ↦ P i j * π j / π i) τ τbar := by
  obtain ⟨hG, hLoop, _, hCompat, hτ⟩ := isRatioConsensusSetup_iff.mp hSetup
  set Q : Matrix V V ℝ := Matrix.of fun i j ↦ P i j * π j / π i
  have hQ_nonneg : ∀ i j : V, 0 ≤ Q i j := fun i j ↦
    div_nonneg (mul_nonneg (hCompat.nonneg i j) (hπ_pos j).le) (hπ_pos i).le
  have hQ_row : Q ∈ Matrix.rowStochastic ℝ V := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨hQ_nonneg, fun i ↦ ?_⟩
    simp only [Q, Matrix.of_apply, ← Finset.sum_div, hPπ i]
    exact div_self (hπ_pos i).ne'
  have hQ_compat : IsCompatibleWeight G Q := by
    rw [isCompatibleWeight_iff]
    intro i j
    refine ⟨hQ_nonneg i j, ?_⟩
    simp only [Q, Matrix.of_apply]
    rw [div_pos_iff_of_pos_right (hπ_pos i), mul_pos_iff_of_pos_right (hπ_pos j),
      hCompat.pos_iff i j]
  rw [isConsensusSetup_iff]
  exact ⟨hG, hLoop, hQ_row, hQ_compat, hτ⟩

private lemma fixedDelayConsensusSeq_zeroPastInit_eq_mul [Fintype V]
    (P : Matrix V V ℝ) (τ : V → V → ℕ) (x0 : V → ℝ) {π : V → ℝ} (hπ : ∀ i : V, π i ≠ 0) :
    let Q : Matrix V V ℝ := Matrix.of fun i j ↦ P i j * π j / π i
    ∀ (t : ℤ) (i : V),
      fixedDelayConsensusSeq P τ (zeroPastInit x0) t i =
        π i * fixedDelayConsensusSeq Q τ (zeroPastInit fun v ↦ x0 v / π v) t i := by
  intro Q
  have hneg : ∀ (r : ℕ) (i : V),
      fixedDelayConsensusSeq P τ (zeroPastInit x0) (-(r : ℤ)) i =
        π i * fixedDelayConsensusSeq Q τ (zeroPastInit fun v ↦ x0 v / π v) (-(r : ℤ)) i := by
    intro r i
    rw [fixedDelayConsensusSeq_neg_ofNat, fixedDelayConsensusSeq_neg_ofNat]
    rcases r with _ | r
    · simp [mul_div_cancel₀ _ (hπ i)]
    · simp
  have hnat : ∀ (k : ℕ) (i : V),
      fixedDelayConsensusSeq P τ (zeroPastInit x0) (k : ℤ) i =
        π i * fixedDelayConsensusSeq Q τ (zeroPastInit fun v ↦ x0 v / π v) (k : ℤ) i := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i
      rcases k with _ | k
      · simpa using hneg 0 i
      · have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        rw [hcast, fixedDelayConsensusSeq_succ, fixedDelayConsensusSeq_succ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        set s : ℤ := (k : ℤ) - (τ i j : ℤ)
        have hs : fixedDelayConsensusSeq P τ (zeroPastInit x0) s j =
            π j * fixedDelayConsensusSeq Q τ (zeroPastInit fun v ↦ x0 v / π v) s j := by
          by_cases hs0 : 0 ≤ s
          · set m : ℕ := s.toNat
            have hm_lt : m < k + 1 := by omega
            have hm_eq : s = (m : ℤ) := by omega
            rw [hm_eq]
            exact ih m hm_lt j
          · set r : ℕ := (-s).toNat
            have hr_eq : s = -(r : ℤ) := by omega
            rw [hr_eq]
            exact hneg r j
        rw [hs]
        simp only [Q, Matrix.of_apply]
        have hπi : π i ≠ 0 := hπ i
        field_simp [hπi]
  intro t i
  by_cases ht : 0 ≤ t
  · set k : ℕ := t.toNat
    have hk_eq : t = (k : ℤ) := by omega
    rw [hk_eq]
    exact hnat k i
  · set r : ℕ := (-t).toNat
    have hr_eq : t = -(r : ℤ) := by omega
    rw [hr_eq]
    exact hneg r i

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_delayedMass_of_tendsto [Fintype V]
    (P : Matrix V V ℝ) (τ : V → V → ℕ) {x : ℤ → V → ℝ} {α : V → ℝ}
    (hx : ∀ j : V, Tendsto (fun k : ℕ ↦ x (k : ℤ) j) atTop (𝓝 (α j))) :
    Tendsto (delayedMass P τ x) atTop
      (𝓝 (∑ i : V, α i + ∑ i : V, ∑ j : V, (τ i j : ℝ) * (P i j * α j))) := by
  have hshift : ∀ (j : V) (r : ℕ),
      Tendsto (fun k : ℕ ↦ x ((k : ℤ) - (r : ℤ)) j) atTop (𝓝 (α j)) := by
    intro j r
    have hsub : Tendsto (fun k : ℕ ↦ k - r) atTop atTop := tendsto_sub_atTop_nat r
    have hcomp := (hx j).comp hsub
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop r] with k hk
    have hcast : ((k - r : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) := Nat.cast_sub hk
    simp [Function.comp_apply, hcast]
  have h1 : Tendsto (fun k : ℕ ↦ ∑ i : V, x (k : ℤ) i) atTop (𝓝 (∑ i : V, α i)) :=
    tendsto_finset_sum' Finset.univ (fun i k ↦ x (k : ℤ) i) α fun i _ ↦ hx i
  have h2 : Tendsto
      (fun k : ℕ ↦
        ∑ i : V, ∑ j : V, ∑ r ∈ Finset.Ioc 0 (τ i j), P i j * x ((k : ℤ) - (r : ℤ)) j)
      atTop (𝓝 (∑ i : V, ∑ j : V, (τ i j : ℝ) * (P i j * α j))) := by
    refine tendsto_finset_sum' Finset.univ _ _ fun i _ ↦
      tendsto_finset_sum' Finset.univ _ _ fun j _ ↦ ?_
    have hsum : Tendsto
        (fun k : ℕ ↦ ∑ r ∈ Finset.Ioc 0 (τ i j), P i j * x ((k : ℤ) - (r : ℤ)) j)
        atTop (𝓝 (∑ _r ∈ Finset.Ioc 0 (τ i j), P i j * α j)) :=
      tendsto_finset_sum' (Finset.Ioc 0 (τ i j)) _ _ fun r _ ↦
        tendsto_const_nhds.mul (hshift j r)
    have hcard : ∑ _r ∈ Finset.Ioc 0 (τ i j), P i j * α j = (τ i j : ℝ) * (P i j * α j) := by
      simp [Nat.card_Ioc]
    rwa [hcard] at hsum
  have heq : delayedMass P τ x = fun k : ℕ ↦
      ∑ i : V, x (k : ℤ) i +
        ∑ i : V, ∑ j : V, ∑ r ∈ Finset.Ioc 0 (τ i j), P i j * x ((k : ℤ) - (r : ℤ)) j := rfl
  rw [heq]
  exact h1.add h2

/-- Ratio consensus under strongly connected, self-looped, compatible column-stochastic weights
with bounded fixed delays: trajectories $x(k)$ and $w(k)$ initialized with zero pre-history at
$x_0$ and $\mathbf{1}_V$ converge to nodewise limits $\alpha_j$ and $\sigma_j > 0$ whose ratio
$x_j(k) / w_j(k)$ converges to $\frac{1}{|V|} \sum_{i \in V} x_0(i)$ at every node $j \in V$. -/
theorem theorem_4_1 [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsRatioConsensusSetup G P τ τbar) (x0 : V → ℝ) :
    ∃ α σ : V → ℝ, (∀ j : V, 0 < σ j) ∧
      (∀ j : V,
        Tendsto (fun k : ℕ ↦ fixedDelayConsensusSeq P τ (zeroPastInit x0) (k : ℤ) j)
          atTop (𝓝 (α j))) ∧
      (∀ j : V,
        Tendsto (fun k : ℕ ↦ fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k : ℤ) j)
          atTop (𝓝 (σ j))) ∧
      ∀ j : V,
        Tendsto
          (fun k : ℕ ↦
            fixedDelayConsensusSeq P τ (zeroPastInit x0) (k : ℤ) j /
              fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k : ℤ) j)
          atTop (𝓝 ((∑ i : V, x0 i) / (Fintype.card V : ℝ))) := by
  obtain ⟨hG, hLoop, hPcol, hCompat, _⟩ := isRatioConsensusSetup_iff.mp hSetup
  have hPT_row : Pᵀ ∈ Matrix.rowStochastic ℝ V :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hPcol
  have hPT_irr : Pᵀ.IsIrreducible := ratioConsensus_transpose_isIrreducible hG hLoop hCompat
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπ_stat⟩, _⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hPT_row hPT_irr
  have hPπ : ∀ i : V, ∑ j : V, P i j * π j = π i := by
    intro i
    have hi := congr_fun hπ_stat i
    simpa [Matrix.vecMul, dotProduct, Matrix.transpose_apply, mul_comm] using hi
  have hQSetup := normalized_consensus_setup hSetup hπ_pos hPπ
  set Q : Matrix V V ℝ := Matrix.of fun i j ↦ P i j * π j / π i
  set x := fixedDelayConsensusSeq P τ (zeroPastInit x0)
  set w := fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V))
  have hx_rel := fixedDelayConsensusSeq_zeroPastInit_eq_mul P τ x0 (fun i ↦ (hπ_pos i).ne')
  have hw_rel :=
    fixedDelayConsensusSeq_zeroPastInit_eq_mul P τ (unitInit V) (fun i ↦ (hπ_pos i).ne')
  obtain ⟨α₀, hα₀⟩ :=
    theorem_2_1_timeVarying hQSetup.toTimeVarying (zeroPastInit fun v ↦ x0 v / π v)
  obtain ⟨σ₀, hσ₀⟩ :=
    theorem_2_1_timeVarying hQSetup.toTimeVarying (zeroPastInit fun v ↦ 1 / π v)
  have hx_lim : ∀ j : V, Tendsto (fun k : ℕ ↦ x (k : ℤ) j) atTop (𝓝 (π j * α₀)) := by
    intro j
    have heq : (fun k : ℕ ↦ x (k : ℤ) j) = fun k : ℕ ↦
        π j * fixedDelayConsensusSeq Q τ (zeroPastInit fun v ↦ x0 v / π v) (k : ℤ) j := by
      ext k
      exact hx_rel (k : ℤ) j
    rw [heq]
    exact tendsto_const_nhds.mul (by simpa [fixedDelayConsensusSeq_def] using hα₀ j)
  have hw_lim : ∀ j : V, Tendsto (fun k : ℕ ↦ w (k : ℤ) j) atTop (𝓝 (π j * σ₀)) := by
    intro j
    have heq : (fun k : ℕ ↦ w (k : ℤ) j) = fun k : ℕ ↦
        π j * fixedDelayConsensusSeq Q τ (zeroPastInit fun v ↦ 1 / π v) (k : ℤ) j := by
      ext k
      simpa [unitInit_apply] using hw_rel (k : ℤ) j
    rw [heq]
    exact tendsto_const_nhds.mul (by simpa [fixedDelayConsensusSeq_def] using hσ₀ j)
  set C : ℝ := 1 + ∑ i : V, ∑ j : V, (τ i j : ℝ) * (P i j * π j)
  have hC_ge_one : 1 ≤ C := by
    have hnonneg : 0 ≤ ∑ i : V, ∑ j : V, (τ i j : ℝ) * (P i j * π j) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCompat.nonneg i j) (hπ_pos j).le)
    dsimp [C]
    linarith
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge_one
  have hx_mass_eq : ∑ i : V, x0 i = α₀ * C := by
    have h1 : Tendsto (delayedMass P τ x) atTop (𝓝 (∑ i : V, x0 i)) := by
      have heq : delayedMass P τ x = fun _ ↦ ∑ i : V, x0 i := by
        ext k
        exact delayedMass_eq_zero hPcol τ x0 k
      rw [heq]
      exact tendsto_const_nhds
    have h2 := tendsto_delayedMass_of_tendsto P τ hx_lim
    have hlim_eq :
        ∑ i : V, π i * α₀ + ∑ i : V, ∑ j : V, (τ i j : ℝ) * (P i j * (π j * α₀)) = α₀ * C := by
      have hs1 : ∑ i : V, π i * α₀ = α₀ := by
        rw [← Finset.sum_mul, hπ_sum, one_mul]
      have hs2 : ∑ i : V, ∑ j : V, (τ i j : ℝ) * (P i j * (π j * α₀)) =
          (∑ i : V, ∑ j : V, (τ i j : ℝ) * (P i j * π j)) * α₀ := by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
      rw [hs1, hs2]
      dsimp [C]
      ring
    rw [hlim_eq] at h2
    exact tendsto_nhds_unique h1 h2
  have hw_mass_eq : (Fintype.card V : ℝ) = σ₀ * C := by
    have h1 : Tendsto (delayedMass P τ w) atTop (𝓝 (Fintype.card V : ℝ)) := by
      have heq : delayedMass P τ w = fun _ ↦ (Fintype.card V : ℝ) := by
        ext k
        have h := delayedMass_eq_zero hPcol τ (unitInit V) k
        simpa [unitInit_apply] using h
      rw [heq]
      exact tendsto_const_nhds
    have h2 := tendsto_delayedMass_of_tendsto P τ hw_lim
    have hlim_eq :
        ∑ i : V, π i * σ₀ + ∑ i : V, ∑ j : V, (τ i j : ℝ) * (P i j * (π j * σ₀)) = σ₀ * C := by
      have hs1 : ∑ i : V, π i * σ₀ = σ₀ := by
        rw [← Finset.sum_mul, hπ_sum, one_mul]
      have hs2 : ∑ i : V, ∑ j : V, (τ i j : ℝ) * (P i j * (π j * σ₀)) =
          (∑ i : V, ∑ j : V, (τ i j : ℝ) * (P i j * π j)) * σ₀ := by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
      rw [hs1, hs2]
      dsimp [C]
      ring
    rw [hlim_eq] at h2
    exact tendsto_nhds_unique h1 h2
  have hσ₀_pos : 0 < σ₀ := by
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [hw_mass_eq] at hcard_pos
    exact (mul_pos_iff_of_pos_right hC_pos).mp hcard_pos
  refine ⟨fun j ↦ π j * α₀, fun j ↦ π j * σ₀, fun j ↦ mul_pos (hπ_pos j) hσ₀_pos,
    hx_lim, hw_lim, fun j ↦ ?_⟩
  have hdiv := (hx_lim j).div (hw_lim j) (mul_pos (hπ_pos j) hσ₀_pos).ne'
  have hratio_eq : (π j * α₀) / (π j * σ₀) = (∑ i : V, x0 i) / (Fintype.card V : ℝ) := by
    rw [hx_mass_eq, hw_mass_eq]
    have hπj : π j ≠ 0 := (hπ_pos j).ne'
    have hσ₀_ne : σ₀ ≠ 0 := hσ₀_pos.ne'
    have hC_ne : C ≠ 0 := hC_pos.ne'
    field_simp [hπj, hσ₀_ne, hC_ne]
  rwa [hratio_eq] at hdiv

/-- Under the ratio-consensus network assumptions, the ratio consensus protocol achieves average
consensus for every initial vector $x_0 \in \mathbb{R}^V$. -/
theorem theorem_4_1_achievesAverageConsensus [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsRatioConsensusSetup G P τ τbar) :
    AchievesAverageConsensus (ratioConsensusSeq P τ) := by
  rw [achievesAverageConsensus_def]
  intro x0 j
  obtain ⟨_, _, _, _, _, hratio⟩ := theorem_4_1 hSetup x0
  simpa [ratioConsensusSeq_def] using hratio j

/-- Doubly stochastic specialization of ratio consensus: when $P$ is doubly stochastic, both
consensus sequences converge to node-independent limits $\alpha_0$ and $\sigma_0 > 0$ satisfying
$\alpha_0 / \sigma_0 = \frac{1}{|V|} \sum_{i \in V} x_0(i)$. -/
theorem theorem_4_1_doublyStochastic [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsAverageConsensusSetup G P τ τbar) (x0 : V → ℝ) :
    ∃ α₀ σ₀ : ℝ, 0 < σ₀ ∧
      (∀ j : V,
        Tendsto (fun k : ℕ ↦ fixedDelayConsensusSeq P τ (zeroPastInit x0) (k : ℤ) j)
          atTop (𝓝 α₀)) ∧
      (∀ j : V,
        Tendsto (fun k : ℕ ↦ fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k : ℤ) j)
          atTop (𝓝 σ₀)) ∧
      α₀ / σ₀ = (∑ i : V, x0 i) / (Fintype.card V : ℝ) := by
  have hCons : IsConsensusSetup G P τ τbar := hSetup.toConsensusSetup
  obtain ⟨α₀, hα₀⟩ := theorem_2_1_timeVarying hCons.toTimeVarying (zeroPastInit x0)
  obtain ⟨σ₀, hσ₀⟩ := theorem_2_1_timeVarying hCons.toTimeVarying (zeroPastInit (unitInit V))
  obtain ⟨α, σ, hσ_pos, hx_lim, hw_lim, hratio⟩ := theorem_4_1 hSetup.toRatioConsensusSetup x0
  have hx_lim' : ∀ j : V,
      Tendsto (fun k : ℕ ↦ fixedDelayConsensusSeq P τ (zeroPastInit x0) (k : ℤ) j)
        atTop (𝓝 α₀) := by
    intro j
    rw [fixedDelayConsensusSeq_def]
    exact hα₀ j
  have hw_lim' : ∀ j : V,
      Tendsto (fun k : ℕ ↦ fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k : ℤ) j)
        atTop (𝓝 σ₀) := by
    intro j
    rw [fixedDelayConsensusSeq_def]
    exact hσ₀ j
  set j₀ := Classical.arbitrary V
  have hα_eq : α₀ = α j₀ := tendsto_nhds_unique (hx_lim' j₀) (hx_lim j₀)
  have hσ_eq : σ₀ = σ j₀ := tendsto_nhds_unique (hw_lim' j₀) (hw_lim j₀)
  have hσ₀_pos : 0 < σ₀ := hσ_eq ▸ hσ_pos j₀
  have hdiv := (hx_lim' j₀).div (hw_lim' j₀) hσ₀_pos.ne'
  refine ⟨α₀, σ₀, hσ₀_pos, hx_lim', hw_lim', ?_⟩
  exact tendsto_nhds_unique hdiv (hratio j₀)

end MassConservationAndRatioConsensus

section AppendixCAndAlgorithm2

variable {V : Type*}

/-- Universal ratio-deviation bound for arbitrary $\alpha, \tilde{\alpha} \in \mathbb{R}$
(positive, zero, or negative): whenever $|\tilde{\alpha} - \alpha| \le \rho$,
$|\tilde{\sigma} - \sigma| \le \rho$, and $0 < \rho < \tilde{\sigma}$, we have
$\left|\frac{\tilde{\alpha}}{\tilde{\sigma}} - \frac{\alpha}{\sigma}\right| \le
\frac{\rho (|\tilde{\alpha}| + \tilde{\sigma})}{\tilde{\sigma} (\tilde{\sigma} - \rho)}$. -/
theorem appendix_C_universal_bound {α σ αTilde σTilde ρ : ℝ}
    (hρ : 0 < ρ)
    (hα_lo : α - ρ ≤ αTilde) (hα_hi : αTilde ≤ α + ρ)
    (hσ_lo : σ - ρ ≤ σTilde) (hσ_hi : σTilde ≤ σ + ρ)
    (hσTilde : ρ < σTilde) :
    ((αTilde - ρ) / (σTilde + ρ) ≤ α / σ ∧ α / σ ≤ (αTilde + ρ) / (σTilde - ρ) ∨
      αTilde < ρ) ∧
    |αTilde / σTilde - α / σ| ≤ ρ * (|αTilde| + σTilde) / (σTilde * (σTilde - ρ)) := by
  have hσTilde_pos : 0 < σTilde := lt_trans hρ hσTilde
  have hσ_sub_pos : 0 < σTilde - ρ := sub_pos.mpr hσTilde
  have hσ_add_pos : 0 < σTilde + ρ := add_pos hσTilde_pos hρ
  have hσ_pos : 0 < σ := by linarith
  have hσTilde_ne : σTilde ≠ 0 := hσTilde_pos.ne'
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  have hdiff : αTilde / σTilde - α / σ =
      ((αTilde - α) * σTilde + αTilde * (σ - σTilde)) / (σTilde * σ) := by
    field_simp [hσTilde_ne, hσ_ne]
    ring
  have hnum_abs : |(αTilde - α) * σTilde + αTilde * (σ - σTilde)| ≤
      ρ * (|αTilde| + σTilde) := by
    have h1 : |αTilde - α| ≤ ρ := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |σ - σTilde| ≤ ρ := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |(αTilde - α) * σTilde + αTilde * (σ - σTilde)|
        ≤ |(αTilde - α) * σTilde| + |αTilde * (σ - σTilde)| := abs_add_le _ _
      _ = |αTilde - α| * σTilde + |αTilde| * |σ - σTilde| := by
          rw [abs_mul, abs_mul, abs_of_pos hσTilde_pos]
      _ ≤ ρ * σTilde + |αTilde| * ρ :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hσTilde_pos.le)
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg αTilde))
      _ = ρ * (|αTilde| + σTilde) := by ring
  have hden_lo : σTilde * (σTilde - ρ) ≤ σTilde * σ :=
    mul_le_mul_of_nonneg_left (by linarith) hσTilde_pos.le
  have hub : |αTilde / σTilde - α / σ| ≤ ρ * (|αTilde| + σTilde) / (σTilde * (σTilde - ρ)) := by
    rw [hdiff, abs_div, abs_of_pos (mul_pos hσTilde_pos hσ_pos)]
    calc
      |(αTilde - α) * σTilde + αTilde * (σ - σTilde)| / (σTilde * σ)
        ≤ (ρ * (|αTilde| + σTilde)) / (σTilde * σ) :=
          div_le_div_of_nonneg_right hnum_abs (mul_pos hσTilde_pos hσ_pos).le
      _ ≤ (ρ * (|αTilde| + σTilde)) / (σTilde * (σTilde - ρ)) :=
          div_le_div_of_nonneg_left
            (mul_nonneg hρ.le (add_nonneg (abs_nonneg αTilde) hσTilde_pos.le))
            (mul_pos hσTilde_pos hσ_sub_pos) hden_lo
  refine ⟨?_, hub⟩
  by_cases hαTilde : ρ ≤ αTilde
  · refine Or.inl ⟨?_, ?_⟩
    · have hα_nonneg : 0 ≤ α := by linarith
      rw [div_le_div_iff₀ hσ_add_pos hσ_pos]
      calc
        (αTilde - ρ) * σ ≤ α * σ := mul_le_mul_of_nonneg_right (by linarith) hσ_pos.le
        _ ≤ α * (σTilde + ρ) := mul_le_mul_of_nonneg_left (by linarith) hα_nonneg
    · rw [div_le_div_iff₀ hσ_pos hσ_sub_pos]
      calc
        α * (σTilde - ρ) ≤ (αTilde + ρ) * (σTilde - ρ) :=
          mul_le_mul_of_nonneg_right (by linarith) hσ_sub_pos.le
        _ ≤ (αTilde + ρ) * σ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · exact Or.inr (not_le.mp hαTilde)

/-- Positive-regime two-sided bounds on the limiting average $c = \alpha / \sigma$ and on the
finite-time ratio deviation $\tilde{\alpha} / \tilde{\sigma} - \alpha / \sigma$ when
$|\tilde{\alpha} - \alpha| \le \rho$, $|\tilde{\sigma} - \sigma| \le \rho$,
$\rho < \tilde{\sigma}$, and $\rho \le \tilde{\alpha}$. -/
theorem appendix_C_ratio_bounds {α σ αTilde σTilde ρ : ℝ}
    (hρ : 0 < ρ)
    (hα_lo : α - ρ ≤ αTilde) (hα_hi : αTilde ≤ α + ρ)
    (hσ_lo : σ - ρ ≤ σTilde) (hσ_hi : σTilde ≤ σ + ρ)
    (hσTilde : ρ < σTilde) (hαTilde : ρ ≤ αTilde) :
    ((αTilde - ρ) / (σTilde + ρ) ≤ α / σ ∧ α / σ ≤ (αTilde + ρ) / (σTilde - ρ)) ∧
    (αTilde / σTilde - (αTilde / σTilde) * ((1 + ρ / αTilde) / (1 - ρ / σTilde)) ≤
        αTilde / σTilde - α / σ ∧
      αTilde / σTilde - α / σ ≤
        αTilde / σTilde - (αTilde / σTilde) * ((1 - ρ / αTilde) / (1 + ρ / σTilde))) ∧
    (∀ ε : ℝ,
      αTilde / σTilde - (αTilde / σTilde) * ((1 - ρ / αTilde) / (1 + ρ / σTilde)) ≤ ε →
      -ε ≤ αTilde / σTilde - (αTilde / σTilde) * ((1 + ρ / αTilde) / (1 - ρ / σTilde)) →
      |αTilde / σTilde - α / σ| ≤ ε) ∧
    |αTilde / σTilde - α / σ| ≤ ρ * (αTilde + σTilde) / (σTilde * (σTilde - ρ)) := by
  have hσTilde_pos : 0 < σTilde := lt_trans hρ hσTilde
  have hαTilde_pos : 0 < αTilde := lt_of_lt_of_le hρ hαTilde
  have hσ_sub_pos : 0 < σTilde - ρ := sub_pos.mpr hσTilde
  have hσ_add_pos : 0 < σTilde + ρ := add_pos hσTilde_pos hρ
  obtain ⟨h1_or, hub⟩ := appendix_C_universal_bound hρ hα_lo hα_hi hσ_lo hσ_hi hσTilde
  have h1 : (αTilde - ρ) / (σTilde + ρ) ≤ α / σ ∧ α / σ ≤ (αTilde + ρ) / (σTilde - ρ) := by
    rcases h1_or with h | hlt
    · exact h
    · exact absurd hαTilde (not_le.mpr hlt)
  have hαTilde_ne : αTilde ≠ 0 := hαTilde_pos.ne'
  have hσTilde_ne : σTilde ≠ 0 := hσTilde_pos.ne'
  have hσ_sub_ne : σTilde - ρ ≠ 0 := hσ_sub_pos.ne'
  have hσ_add_ne : σTilde + ρ ≠ 0 := hσ_add_pos.ne'
  have hid_hi : (αTilde / σTilde) * ((1 + ρ / αTilde) / (1 - ρ / σTilde)) =
      (αTilde + ρ) / (σTilde - ρ) := by
    field_simp [hαTilde_ne, hσTilde_ne, hσ_sub_ne]
  have hid_lo : (αTilde / σTilde) * ((1 - ρ / αTilde) / (1 + ρ / σTilde)) =
      (αTilde - ρ) / (σTilde + ρ) := by
    field_simp [hαTilde_ne, hσTilde_ne, hσ_add_ne]
  have h2_lo : αTilde / σTilde - (αTilde / σTilde) * ((1 + ρ / αTilde) / (1 - ρ / σTilde)) ≤
      αTilde / σTilde - α / σ := by
    rw [hid_hi]
    linarith [h1.2]
  have h2_hi : αTilde / σTilde - α / σ ≤
      αTilde / σTilde - (αTilde / σTilde) * ((1 - ρ / αTilde) / (1 + ρ / σTilde)) := by
    rw [hid_lo]
    linarith [h1.1]
  have h3 : ∀ ε : ℝ,
      αTilde / σTilde - (αTilde / σTilde) * ((1 - ρ / αTilde) / (1 + ρ / σTilde)) ≤ ε →
      -ε ≤ αTilde / σTilde - (αTilde / σTilde) * ((1 + ρ / αTilde) / (1 - ρ / σTilde)) →
      |αTilde / σTilde - α / σ| ≤ ε := by
    intro ε hε1 hε2
    rw [abs_le]
    exact ⟨le_trans hε2 h2_lo, le_trans h2_hi hε1⟩
  have h4 : |αTilde / σTilde - α / σ| ≤ ρ * (αTilde + σTilde) / (σTilde * (σTilde - ρ)) := by
    rwa [abs_of_pos hαTilde_pos] at hub
  exact ⟨h1, ⟨h2_lo, h2_hi⟩, h3, h4⟩

/-- Vanishing error limit: for fixed $\tilde{\alpha} \in \mathbb{R}$ and $\tilde{\sigma} > 0$,
the worst-case average-consensus error bound converges to $0$ as $\rho \to 0^+$. -/
theorem appendix_C_tendsto_zero {αTilde σTilde : ℝ} (hσTilde : 0 < σTilde) :
    Tendsto (fun ρ : ℝ ↦ ρ * (|αTilde| + σTilde) / (σTilde * (σTilde - ρ))) (𝓝[>] 0) (𝓝 0) := by
  have hnum : Tendsto (fun ρ : ℝ ↦ ρ * (|αTilde| + σTilde)) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.tendsto (0 : ℝ)).mul_const (|αTilde| + σTilde)
  have hden : Tendsto (fun ρ : ℝ ↦ σTilde * (σTilde - ρ)) (𝓝 0) (𝓝 (σTilde * σTilde)) := by
    have hsub : Tendsto (fun ρ : ℝ ↦ σTilde - ρ) (𝓝 0) (𝓝 σTilde) := by
      simpa using tendsto_const_nhds.sub (continuous_id.tendsto (0 : ℝ))
    exact tendsto_const_nhds.mul hsub
  have hdiv : Tendsto (fun ρ : ℝ ↦ ρ * (|αTilde| + σTilde) / (σTilde * (σTilde - ρ)))
      (𝓝 0) (𝓝 (0 / (σTilde * σTilde))) :=
    hnum.div hden (mul_pos hσTilde hσTilde).ne'
  rw [zero_div] at hdiv
  exact tendsto_nhdsWithin_of_tendsto_nhds hdiv

/-- Counterexample showing that without the restriction $\rho \le \tilde{\alpha}$ (e.g., for
negative-mean data $\alpha = \tilde{\alpha} = -300/7$, $\sigma = \tilde{\sigma} = 4/7$,
$\rho = 1/100$), the naive two-sided ratio enclosure
$\frac{\tilde{\alpha} - \rho}{\tilde{\sigma} + \rho} \le \frac{\alpha}{\sigma} \le
\frac{\tilde{\alpha} + \rho}{\tilde{\sigma} - \rho}$ fails strictly on both sides. -/
theorem appendix_C_negative_sum_counterexample :
    let α : ℝ := -300 / 7
    let σ : ℝ := 4 / 7
    let αTilde : ℝ := -300 / 7
    let σTilde : ℝ := 4 / 7
    let ρ : ℝ := 1 / 100
    0 < ρ ∧ ρ < σTilde ∧
      (α - ρ ≤ αTilde ∧ αTilde ≤ α + ρ) ∧
      (σ - ρ ≤ σTilde ∧ σTilde ≤ σ + ρ) ∧
      (α / σ < (αTilde - ρ) / (σTilde + ρ) ∧
        (αTilde + ρ) / (σTilde - ρ) < α / σ) := by
  norm_num

/-- Counterexample showing that without the margin $\rho < \tilde{\sigma}$ (e.g., when
$\rho = 1 > \tilde{\sigma} = 4/7$ on positive data $\alpha = \tilde{\alpha} = 300/7$), the
upper bound $\frac{\alpha}{\sigma} \le \frac{\tilde{\alpha} + \rho}{\tilde{\sigma} - \rho}$
fails because the denominator $\tilde{\sigma} - \rho$ is negative. -/
theorem appendix_C_large_rho_counterexample :
    let α : ℝ := 300 / 7
    let σ : ℝ := 4 / 7
    let αTilde : ℝ := 300 / 7
    let σTilde : ℝ := 4 / 7
    let ρ : ℝ := 1
    0 < ρ ∧ ρ ≤ αTilde ∧
      (α - ρ ≤ αTilde ∧ αTilde ≤ α + ρ) ∧
      (σ - ρ ≤ σTilde ∧ σTilde ≤ σ + ρ) ∧
      (αTilde + ρ) / (σTilde - ρ) < α / σ := by
  norm_num

/-- Counterexample showing that for positive values $\alpha = \tilde{\alpha} = 300/7$,
$\sigma = \tilde{\sigma} = 4/7$, $\rho = 1/100$, the expression
$\frac{\tilde{\alpha}}{\tilde{\sigma}} - \frac{\tilde{\alpha}}{\tilde{\sigma}}
\frac{1 + \rho/\tilde{\alpha}}{1 - \rho/\tilde{\sigma}}$ is strictly negative and therefore
cannot serve as an upper bound on $|\tilde{\alpha}/\tilde{\sigma} - \alpha/\sigma|$ (even when
$\tilde{\alpha}/\tilde{\sigma} \neq \alpha/\sigma$). -/
theorem section_4_post_eq18_sign_counterexample :
    let αTilde : ℝ := 300 / 7
    let σTilde : ℝ := 4 / 7
    let ρ : ℝ := 1 / 100
    αTilde / σTilde - (αTilde / σTilde) * ((1 + ρ / αTilde) / (1 - ρ / σTilde)) < 0 := by
  norm_num

/-- Universal stopping-time accuracy of horizon-initialized Algorithm 2: whenever
`Algo2TerminatesBy` holds at step $T_c$ with tolerance $\rho > 0$, both consensus sequences $x$
and $w$ stay within $\rho$ of their limiting values $\alpha_0$ and $\sigma_0 > 0$ (where
$\alpha_0 / \sigma_0 = \frac{1}{|V|} \sum_{j \in V} x_0(j)$) for all $k' \ge T_c$, and whenever
$\rho < w_i(k')$, the ratio consensus iterate satisfies the universal Appendix C error bound. -/
theorem algorithm_2_termination_accuracy [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsAverageConsensusSetup G P τ τbar)
    (x0 : V → ℝ) {ρ : ℝ} (hρ : 0 < ρ) {Tc : ℕ}
    (hTerm : Algo2TerminatesBy G τbar
      (fixedDelayConsensusSeq P τ (zeroPastInit x0))
      (fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V))) ρ Tc) :
    ∃ α₀ σ₀ : ℝ, 0 < σ₀ ∧
      α₀ / σ₀ = (∑ j : V, x0 j) / (Fintype.card V : ℝ) ∧
      ∀ k' : ℕ, Tc ≤ k' → ∀ i : V,
        |fixedDelayConsensusSeq P τ (zeroPastInit x0) (k' : ℤ) i - α₀| < ρ ∧
        |fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k' : ℤ) i - σ₀| < ρ ∧
        (ρ < fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k' : ℤ) i →
          |ratioConsensusSeq P τ x0 k' i - (∑ j : V, x0 j) / (Fintype.card V : ℝ)| ≤
            ρ * (|fixedDelayConsensusSeq P τ (zeroPastInit x0) (k' : ℤ) i| +
              fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k' : ℤ) i) /
            (fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k' : ℤ) i *
              (fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k' : ℤ) i - ρ))) := by
  obtain ⟨α₀, σ₀, hσ₀, hx_lim, hw_lim, hratio⟩ := theorem_4_1_doublyStochastic hSetup x0
  obtain ⟨j, hjTc, hsp_x, hsp_w⟩ := algo2TerminatesBy_def G τbar _ _ ρ Tc ▸ hTerm
  have hTerm_x : Algo1TerminatesBy G τbar
      (fixedDelayConsensusSeq P τ (zeroPastInit x0)) ρ Tc := by
    rw [algo1TerminatesBy_def]; exact ⟨j, hjTc, hsp_x⟩
  have hTerm_w : Algo1TerminatesBy G τbar
      (fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V))) ρ Tc := by
    rw [algo1TerminatesBy_def]; exact ⟨j, hjTc, hsp_w⟩
  have hacc_x := algo1_termination_accuracy hSetup.toConsensusSetup (zeroPastInit x0) hx_lim hTerm_x
  have hacc_w := algo1_termination_accuracy hSetup.toConsensusSetup
    (zeroPastInit (unitInit V)) hw_lim hTerm_w
  refine ⟨α₀, σ₀, hσ₀, hratio, fun k' hk' i ↦ ?_⟩
  have hx_err := (hacc_x k' hk' i).1
  have hw_err := (hacc_w k' hk' i).1
  refine ⟨hx_err, hw_err, fun hw_gt ↦ ?_⟩
  have hx_le := abs_lt.mp hx_err
  have hw_le := abs_lt.mp hw_err
  have hub := (appendix_C_universal_bound (α := α₀) (σ := σ₀)
    (αTilde := fixedDelayConsensusSeq P τ (zeroPastInit x0) (k' : ℤ) i)
    hρ (by linarith) (by linarith) (by linarith) (by linarith) hw_gt).2
  rw [ratioConsensusSeq_def, ← hratio]
  exact hub

/-- Finite-time simultaneous termination and universal stopping-time accuracy of horizon-initialized
Algorithm 2 for distributed average consensus under bounded delays. -/
theorem algorithm_2_finite_time_termination [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsAverageConsensusSetup G P τ τbar)
    (x0 : V → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ Tc : ℕ, Algo2TerminatesBy G τbar
      (fixedDelayConsensusSeq P τ (zeroPastInit x0))
      (fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V))) ρ Tc) ∧
    (∀ Tc : ℕ, Algo2TerminatesBy G τbar
      (fixedDelayConsensusSeq P τ (zeroPastInit x0))
      (fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V))) ρ Tc →
      ∀ k' : ℕ, Tc ≤ k' → ∀ i : V,
        ρ < fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k' : ℤ) i →
          |ratioConsensusSeq P τ x0 k' i - (∑ j : V, x0 j) / (Fintype.card V : ℝ)| ≤
            ρ * (|fixedDelayConsensusSeq P τ (zeroPastInit x0) (k' : ℤ) i| +
              fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k' : ℤ) i) /
            (fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k' : ℤ) i *
              (fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k' : ℤ) i - ρ))) := by
  have hCons : IsConsensusSetup G P τ τbar := hSetup.toConsensusSetup
  obtain ⟨⟨j₁, hj₁⟩, _, _⟩ := theorem_3_2 hCons (zeroPastInit x0) hρ
  obtain ⟨⟨j₂, hj₂⟩, _, _⟩ := theorem_3_2 hCons (zeroPastInit (unitInit V)) hρ
  set j := max j₁ j₂
  refine ⟨⟨(j + 1) * horizonPeriod G τbar, ?_⟩, fun Tc hTerm k' hk' i hw_gt ↦ ?_⟩
  · rw [algo2TerminatesBy_def]
    exact ⟨j, le_rfl, hj₁ j (le_max_left j₁ j₂), hj₂ j (le_max_right j₁ j₂)⟩
  · obtain ⟨_, _, _, _, hacc⟩ := algorithm_2_termination_accuracy hSetup x0 hρ hTerm
    exact (hacc k' hk' i).2.2 hw_gt

/-- End-to-end $\varepsilon$-accuracy of horizon-initialized Algorithm 2 (Steps 1–4): for any
target average-consensus tolerance $\varepsilon > 0$, there exists an inner stopping tolerance
$\rho > 0$ such that Algorithm 2 terminates in finite time and every termination time $T_c$
satisfies $0 < w_i(k')$ and $|x_i(k')/w_i(k') - \frac{1}{|V|}\sum_j x_0(j)| < \varepsilon$ for all
$k' \ge T_c$ and all agents $i \in V$. -/
theorem algorithm_2_achieves_tolerance [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsAverageConsensusSetup G P τ τbar)
    (x0 : V → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∃ Tc : ℕ, Algo2TerminatesBy G τbar
        (fixedDelayConsensusSeq P τ (zeroPastInit x0))
        (fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V))) ρ Tc) ∧
      ∀ Tc : ℕ, Algo2TerminatesBy G τbar
        (fixedDelayConsensusSeq P τ (zeroPastInit x0))
        (fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V))) ρ Tc →
        ∀ k' : ℕ, Tc ≤ k' → ∀ i : V,
          0 < fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k' : ℤ) i ∧
          |ratioConsensusSeq P τ x0 k' i - (∑ j : V, x0 j) / (Fintype.card V : ℝ)| < ε := by
  obtain ⟨α₀, σ₀, hσ₀, hx_lim, hw_lim, hratio⟩ := theorem_4_1_doublyStochastic hSetup x0
  set D : ℝ := |α₀| + σ₀ + 1
  have hD_pos : 0 < D := by dsimp [D]; linarith [abs_nonneg α₀]
  set ρ : ℝ := min (σ₀ / 4) (ε * σ₀ ^ 2 / (8 * D))
  have hρ_pos : 0 < ρ :=
    lt_min (by positivity) (div_pos (mul_pos hε (pow_pos hσ₀ 2)) (by linarith))
  have hρ_le1 : ρ ≤ σ₀ / 4 := min_le_left _ _
  have hρ_le2 : ρ ≤ ε * σ₀ ^ 2 / (8 * D) := min_le_right _ _
  obtain ⟨hLive, _⟩ := algorithm_2_finite_time_termination hSetup x0 hρ_pos
  refine ⟨ρ, hρ_pos, hLive, fun Tc hTerm k' hk' i ↦ ?_⟩
  obtain ⟨j, hjTc, hsp_x, hsp_w⟩ := algo2TerminatesBy_def G τbar _ _ ρ Tc ▸ hTerm
  have hTerm_x : Algo1TerminatesBy G τbar
      (fixedDelayConsensusSeq P τ (zeroPastInit x0)) ρ Tc := by
    rw [algo1TerminatesBy_def]; exact ⟨j, hjTc, hsp_x⟩
  have hTerm_w : Algo1TerminatesBy G τbar
      (fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V))) ρ Tc := by
    rw [algo1TerminatesBy_def]; exact ⟨j, hjTc, hsp_w⟩
  have hx_err := (algo1_termination_accuracy hSetup.toConsensusSetup (zeroPastInit x0)
    hx_lim hTerm_x k' hk' i).1
  have hw_err := (algo1_termination_accuracy hSetup.toConsensusSetup (zeroPastInit (unitInit V))
    hw_lim hTerm_w k' hk' i).1
  set xv : ℝ := fixedDelayConsensusSeq P τ (zeroPastInit x0) (k' : ℤ) i
  set wv : ℝ := fixedDelayConsensusSeq P τ (zeroPastInit (unitInit V)) (k' : ℤ) i
  have hx_lt := abs_lt.mp hx_err
  have hw_lt := abs_lt.mp hw_err
  have hw_ge : σ₀ / 2 < wv := by linarith
  have hw_pos : 0 < wv := by linarith
  have hw_sub_ge : σ₀ / 2 < wv - ρ := by linarith
  have hw_gt_ρ : ρ < wv := by linarith
  have hub := (appendix_C_universal_bound (α := α₀) (σ := σ₀) (αTilde := xv)
    hρ_pos (by linarith) (by linarith) (by linarith) (by linarith) hw_gt_ρ).2
  have hxv_abs : |xv| < |α₀| + ρ := by
    have htri : |xv| = |(xv - α₀) + α₀| := by ring_nf
    calc
      |xv| = |(xv - α₀) + α₀| := htri
      _ ≤ |xv - α₀| + |α₀| := abs_add_le _ _
      _ < ρ + |α₀| := by linarith
      _ = |α₀| + ρ := by ring
  have hsum_lt : |xv| + wv < 2 * D := by dsimp [D]; linarith [abs_nonneg α₀]
  have hnum_lt : ρ * (|xv| + wv) < ε * (σ₀ ^ 2 / 4) := by
    have h1 : ρ * (|xv| + wv) < ρ * (2 * D) := mul_lt_mul_of_pos_left hsum_lt hρ_pos
    have h2 : ρ * (2 * D) ≤ (ε * σ₀ ^ 2 / (8 * D)) * (2 * D) :=
      mul_le_mul_of_nonneg_right hρ_le2 (by linarith)
    have h3 : (ε * σ₀ ^ 2 / (8 * D)) * (2 * D) = ε * (σ₀ ^ 2 / 4) := by
      have hD_ne : D ≠ 0 := hD_pos.ne'
      field_simp [hD_ne]
      ring
    linarith
  have hden_gt : σ₀ ^ 2 / 4 < wv * (wv - ρ) := by nlinarith
  have hden_pos : 0 < wv * (wv - ρ) := by nlinarith
  have hquot_lt : ρ * (|xv| + wv) / (wv * (wv - ρ)) < ε := by
    rw [div_lt_iff₀ hden_pos]
    have hεden : ε * (σ₀ ^ 2 / 4) < ε * (wv * (wv - ρ)) := mul_lt_mul_of_pos_left hden_gt hε
    linarith
  refine ⟨hw_pos, ?_⟩
  rw [ratioConsensusSeq_def, ← hratio]
  exact lt_of_le_of_lt hub hquot_lt

end AppendixCAndAlgorithm2

section InstantResetCounterexamples

private def k2Graph : Digraph (Fin 2) where
  Adj _ _ := True

private noncomputable def symP2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 / 3 : ℝ) else (2 / 3 : ℝ)

private def delay1 (i j : Fin 2) : ℕ :=
  if i = j then 0 else 1

private lemma k2Graph_isStronglyConnected : k2Graph.IsStronglyConnected :=
  Digraph.isStronglyConnected_iff_quiver.mpr fun u _ ↦
    ⟨(TauCeti.ArrowWalk.nil u).cons ⟨trivial⟩⟩

private lemma k2Graph_diam : k2Graph.diam = 1 := by
  have hsc := k2Graph_isStronglyConnected
  refine le_antisymm ?_ ?_
  · rw [hsc.diam_le_iff]
    intro u v
    exact hsc.dist_le_of_adj (by trivial : k2Graph.Adj u v)
  · exact (hsc.dist_pos_of_ne (by decide : (0 : Fin 2) ≠ 1)).trans_le (hsc.dist_le_diam 0 1)

private lemma k2Graph_horizonPeriod : horizonPeriod k2Graph 1 = 3 := by
  rw [horizonPeriod_def, k2Graph_diam]

private lemma k2_isAverageConsensusSetup : IsAverageConsensusSetup k2Graph symP2 delay1 1 := by
  rw [isAverageConsensusSetup_iff]
  refine ⟨k2Graph_isStronglyConnected, hasSelfLoops_iff.mpr fun _ ↦ trivial, ?_,
    isCompatibleWeight_iff.mpr fun i j ↦ ?_,
    isBoundedFixedDelay_iff.mpr ⟨fun i ↦ by simp [delay1], fun i j ↦ ?_⟩⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [symP2] <;> norm_num
    · fin_cases i <;> simp [symP2, Fin.sum_univ_two] <;> norm_num
    · fin_cases j <;> simp [symP2, Fin.sum_univ_two] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp [symP2, k2Graph] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp [delay1]

private lemma symP2_step (xInit : ℕ → Fin 2 → ℝ) (k : ℕ) :
    fixedDelayConsensusSeq symP2 delay1 xInit ((k : ℤ) + 1) 0 =
      (1 / 3 : ℝ) * fixedDelayConsensusSeq symP2 delay1 xInit (k : ℤ) 0 +
      (2 / 3 : ℝ) * fixedDelayConsensusSeq symP2 delay1 xInit ((k : ℤ) - 1) 1 ∧
    fixedDelayConsensusSeq symP2 delay1 xInit ((k : ℤ) + 1) 1 =
      (2 / 3 : ℝ) * fixedDelayConsensusSeq symP2 delay1 xInit ((k : ℤ) - 1) 0 +
      (1 / 3 : ℝ) * fixedDelayConsensusSeq symP2 delay1 xInit (k : ℤ) 1 := by
  constructor <;>
    simp [fixedDelayConsensusSeq_succ, Fin.sum_univ_two, symP2, delay1]

/-- Counterexample showing that literal instantaneous-reset Algorithm 1 (p. 5, lines 6–7 & 22–23)
can terminate prematurely far above tolerance $\rho$: on the complete 2-node digraph with doubly
stochastic weights $[[1/3, 2/3], [2/3, 1/3]]$, unit off-diagonal delay $\bar{\tau} = 1$
($T^* = 3$), constant pre-history $[100, -100]^\top$ (consensus limit $0$), and $\rho = 8$,
instantaneous-reset `Algo1InstantTerminatesBy` triggers by $T_c = 6$ (spread $200/27 < 8$ at
$k = 3$), yet at $T_c = 6$ the true consensus error is $19900/729 > 8$ and instantaneous spread is
$39800/729 > 8$; horizon-initialized `Algo1TerminatesBy` does not terminate by $T_c = 6$. -/
theorem algo1_instant_premature_termination_counterexample :
    ∃ (G : Digraph (Fin 2)) (P : Matrix (Fin 2) (Fin 2) ℝ) (τ : Fin 2 → Fin 2 → ℕ),
      IsAverageConsensusSetup G P τ 1 ∧
      let x := fixedDelayConsensusSeq P τ (constPastInit ![(100 : ℝ), -100])
      (∀ i : Fin 2, Tendsto (fun k : ℕ ↦ x (k : ℤ) i) atTop (𝓝 0)) ∧
      Algo1InstantTerminatesBy G 1 x 8 6 ∧
      ¬ Algo1TerminatesBy G 1 x 8 6 ∧
      8 < |x 6 0 - 0| ∧
      8 < netMax x 6 - netMin x 6 := by
  refine ⟨k2Graph, symP2, delay1, k2_isAverageConsensusSetup, ?_⟩
  dsimp only
  set x := fixedDelayConsensusSeq symP2 delay1 (constPastInit ![(100 : ℝ), -100])
  have hcol : symP2 ∈ Matrix.colStochastic ℝ (Fin 2) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
      (isAverageConsensusSetup_iff.mp k2_isAverageConsensusSetup).2.2.1).2
  have hx0_0 : x 0 0 = 100 := by simp [x]
  have hx0_1 : x 0 1 = -100 := by simp [x]
  have hxm1_0 : x (-1) 0 = 100 := by
    dsimp only [x]; rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, fixedDelayConsensusSeq_neg_ofNat]
    simp
  have hxm1_1 : x (-1) 1 = -100 := by
    dsimp only [x]; rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, fixedDelayConsensusSeq_neg_ofNat]
    simp
  have hs0 := symP2_step (constPastInit ![(100 : ℝ), -100]) 0
  have hx1_0 : x 1 0 = -100 / 3 := by
    have h := hs0.1; norm_num [x, hx0_0, hxm1_1] at h ⊢; linarith
  have hx1_1 : x 1 1 = 100 / 3 := by
    have h := hs0.2; norm_num [x, hx0_1, hxm1_0] at h ⊢; linarith
  have hs1 := symP2_step (constPastInit ![(100 : ℝ), -100]) 1
  have hx2_0 : x 2 0 = -700 / 9 := by
    have h := hs1.1; norm_num [x, hx1_0, hx0_1] at h ⊢; linarith
  have hx2_1 : x 2 1 = 700 / 9 := by
    have h := hs1.2; norm_num [x, hx1_1, hx0_0] at h ⊢; linarith
  have hs2 := symP2_step (constPastInit ![(100 : ℝ), -100]) 2
  have hx3_0 : x 3 0 = -100 / 27 := by
    have h := hs2.1; norm_num [x, hx2_0, hx1_1] at h ⊢; linarith
  have hx3_1 : x 3 1 = 100 / 27 := by
    have h := hs2.2; norm_num [x, hx2_1, hx1_0] at h ⊢; linarith
  have hs3 := symP2_step (constPastInit ![(100 : ℝ), -100]) 3
  have hx4_0 : x 4 0 = 4100 / 81 := by
    have h := hs3.1; norm_num [x, hx3_0, hx2_1] at h ⊢; linarith
  have hx4_1 : x 4 1 = -4100 / 81 := by
    have h := hs3.2; norm_num [x, hx3_1, hx2_0] at h ⊢; linarith
  have hs4 := symP2_step (constPastInit ![(100 : ℝ), -100]) 4
  have hx5_0 : x 5 0 = 4700 / 243 := by
    have h := hs4.1; norm_num [x, hx4_0, hx3_1] at h ⊢; linarith
  have hx5_1 : x 5 1 = -4700 / 243 := by
    have h := hs4.2; norm_num [x, hx4_1, hx3_0] at h ⊢; linarith
  have hs5 := symP2_step (constPastInit ![(100 : ℝ), -100]) 5
  have hx6_0 : x 6 0 = -19900 / 729 := by
    have h := hs5.1; norm_num [x, hx5_0, hx4_1] at h ⊢; linarith
  have hx6_1 : x 6 1 = 19900 / 729 := by
    have h := hs5.2; norm_num [x, hx5_1, hx4_0] at h ⊢; linarith
  have hlim0 : ∀ i : Fin 2, Tendsto (fun k : ℕ ↦ x (k : ℤ) i) atTop (𝓝 0) := by
    have hcons := achievesConsensus_def symP2 delay1 ▸
      theorem_2_1 k2_isAverageConsensusSetup.toConsensusSetup
    obtain ⟨α, hα⟩ := hcons ![(100 : ℝ), -100]
    have hm0 : delayedMass symP2 delay1 x 0 = 0 := by
      have hIoc1 : Finset.Ioc 0 1 = {1} := by decide
      rw [delayedMass_def]
      simp [Fin.sum_univ_two, symP2, delay1, hIoc1, hx0_0, hx0_1, hxm1_0, hxm1_1]
    have hmk : ∀ k : ℕ, delayedMass symP2 delay1 x k = 0 := by
      intro k
      induction k with
      | zero => exact hm0
      | succ k ih => simpa [x] using (delayedMass_succ hcol delay1 _ k).trans ih
    have hm_lim := tendsto_delayedMass_of_tendsto symP2 delay1 (α := fun _ ↦ α) hα
    have hconst : Tendsto (delayedMass symP2 delay1 x) atTop (𝓝 0) := by
      rw [show delayedMass symP2 delay1 x = fun _ ↦ 0 from funext hmk]
      exact tendsto_const_nhds
    have hα_eq : ∑ i : Fin 2, α +
        ∑ i : Fin 2, ∑ j : Fin 2, (delay1 i j : ℝ) * (symP2 i j * α) = 0 :=
      tendsto_nhds_unique hm_lim hconst
    simp [Fin.sum_univ_two, symP2, delay1] at hα_eq
    have hα0 : α = 0 := by linarith
    simpa [hα0] using hα
  have hInst : Algo1InstantTerminatesBy k2Graph 1 x 8 6 := by
    rw [algo1InstantTerminatesBy_def]
    refine ⟨1, by rw [k2Graph_horizonPeriod], ?_⟩
    rw [algo1InstantEpochSpread_eq_sub k2Graph_isStronglyConnected 1 x 1, k2Graph_horizonPeriod,
      one_mul]
    have hmax3 : netMax x 3 ≤ 100 / 27 := by
      rw [netMax_le_iff]; intro i; fin_cases i <;> norm_num [hx3_0, hx3_1]
    have hmin3 : -100 / 27 ≤ netMin x 3 := by
      rw [le_netMin_iff]; intro i; fin_cases i <;> norm_num [hx3_0, hx3_1]
    linarith
  have hNotHor : ¬ Algo1TerminatesBy k2Graph 1 x 8 6 := by
    intro hT
    obtain ⟨j, hj, hsp⟩ := algo1TerminatesBy_def k2Graph 1 x 8 6 ▸ hT
    rw [k2Graph_horizonPeriod] at hj
    rw [algo1EpochSpread_eq_sub k2Graph_isStronglyConnected 1 x j, k2Graph_horizonPeriod] at hsp
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · have hhi : x 0 0 ≤ horizonMax 1 x (0 * 3) := by
        simpa using le_horizonMax 1 x 0 0 (Nat.zero_le 1)
      have hlo : horizonMin 1 x (0 * 3) ≤ x 0 1 := by
        simpa using horizonMin_le 1 x 0 1 (Nat.zero_le 1)
      linarith
    · have hhi : x 2 1 ≤ horizonMax 1 x (1 * 3) := by
        simpa using le_horizonMax 1 x 3 1 (le_rfl : 1 ≤ 1)
      have hlo : horizonMin 1 x (1 * 3) ≤ x 2 0 := by
        simpa using horizonMin_le 1 x 3 0 (le_rfl : 1 ≤ 1)
      linarith
  have herr6 : (8 : ℝ) < |x 6 0 - 0| := by rw [hx6_0]; norm_num
  have hsp6 : (8 : ℝ) < netMax x 6 - netMin x 6 := by
    have hhi : x 6 1 ≤ netMax x 6 := le_netMax x 6 1
    have hlo : netMin x 6 ≤ x 6 0 := netMin_le x 6 0
    linarith
  exact ⟨hlim0, hInst, hNotHor, herr6, hsp6⟩

/-- Counterexample showing that literal instantaneous-reset Algorithm 2 (p. 7) can terminate
immediately at $j = 0$ ($T_c = T^* = 3$) while both sequences remain far from their limits
$\alpha_0 = 60$ and $\sigma_0 = 3/5$, violating Appendix C Eqs. (35)–(36): on the complete 2-node
digraph with `symP2`, `delay1` ($\bar{\tau} = 1$, $T^* = 3$), $x_0 = [100, 100]^\top$, and
$\rho = 1/10$, instantaneous spreads at $k = 0$ both equal $0 < 1/10$, yet at $T_c = 3$ we have
$|x_0(3) - 60| = 320/27 > 1/10$ and $|w_0(3) - 3/5| = 16/135 > 1/10$; horizon-initialized
`Algo2TerminatesBy` does not terminate by $T_c = 3$. -/
theorem algo2_instant_premature_termination_counterexample :
    ∃ (G : Digraph (Fin 2)) (P : Matrix (Fin 2) (Fin 2) ℝ) (τ : Fin 2 → Fin 2 → ℕ),
      IsAverageConsensusSetup G P τ 1 ∧
      let x := fixedDelayConsensusSeq P τ (zeroPastInit ![(100 : ℝ), 100])
      let w := fixedDelayConsensusSeq P τ (zeroPastInit (unitInit (Fin 2)))
      (∀ i : Fin 2, Tendsto (fun k : ℕ ↦ x (k : ℤ) i) atTop (𝓝 60)) ∧
      (∀ i : Fin 2, Tendsto (fun k : ℕ ↦ w (k : ℤ) i) atTop (𝓝 (3 / 5))) ∧
      Algo2InstantTerminatesBy G 1 x w (1 / 10) 3 ∧
      ¬ Algo2TerminatesBy G 1 x w (1 / 10) 3 ∧
      (1 / 10 : ℝ) < |x 3 0 - 60| ∧
      (1 / 10 : ℝ) < |w 3 0 - 3 / 5| := by
  refine ⟨k2Graph, symP2, delay1, k2_isAverageConsensusSetup, ?_⟩
  dsimp only
  set x := fixedDelayConsensusSeq symP2 delay1 (zeroPastInit ![(100 : ℝ), 100])
  set w := fixedDelayConsensusSeq symP2 delay1 (zeroPastInit (unitInit (Fin 2)))
  have hcol : symP2 ∈ Matrix.colStochastic ℝ (Fin 2) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
      (isAverageConsensusSetup_iff.mp k2_isAverageConsensusSetup).2.2.1).2
  have hx0_0 : x 0 0 = 100 := by simp [x]
  have hx0_1 : x 0 1 = 100 := by simp [x]
  have hxm1_0 : x (-1) 0 = 0 := by
    dsimp only [x]; rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, fixedDelayConsensusSeq_neg_ofNat]
    simp
  have hxm1_1 : x (-1) 1 = 0 := by
    dsimp only [x]; rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, fixedDelayConsensusSeq_neg_ofNat]
    simp
  have hxs0 := symP2_step (zeroPastInit ![(100 : ℝ), 100]) 0
  have hx1_0 : x 1 0 = 100 / 3 := by
    have h := hxs0.1; norm_num [x, hx0_0, hxm1_1] at h ⊢; linarith
  have hx1_1 : x 1 1 = 100 / 3 := by
    have h := hxs0.2; norm_num [x, hx0_1, hxm1_0] at h ⊢; linarith
  have hxs1 := symP2_step (zeroPastInit ![(100 : ℝ), 100]) 1
  have hx2_0 : x 2 0 = 700 / 9 := by
    have h := hxs1.1; norm_num [x, hx1_0, hx0_1] at h ⊢; linarith
  have hx2_1 : x 2 1 = 700 / 9 := by
    have h := hxs1.2; norm_num [x, hx1_1, hx0_0] at h ⊢; linarith
  have hxs2 := symP2_step (zeroPastInit ![(100 : ℝ), 100]) 2
  have hx3_0 : x 3 0 = 1300 / 27 := by
    have h := hxs2.1; norm_num [x, hx2_0, hx1_1] at h ⊢; linarith
  have hw0_0 : w 0 0 = 1 := by simp [w]
  have hw0_1 : w 0 1 = 1 := by simp [w]
  have hwm1_0 : w (-1) 0 = 0 := by
    dsimp only [w]; rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, fixedDelayConsensusSeq_neg_ofNat]
    simp
  have hwm1_1 : w (-1) 1 = 0 := by
    dsimp only [w]; rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, fixedDelayConsensusSeq_neg_ofNat]
    simp
  have hws0 := symP2_step (zeroPastInit (unitInit (Fin 2))) 0
  have hw1_0 : w 1 0 = 1 / 3 := by
    have h := hws0.1; norm_num [w, hw0_0, hwm1_1] at h ⊢; linarith
  have hw1_1 : w 1 1 = 1 / 3 := by
    have h := hws0.2; norm_num [w, hw0_1, hwm1_0] at h ⊢; linarith
  have hws1 := symP2_step (zeroPastInit (unitInit (Fin 2))) 1
  have hw2_0 : w 2 0 = 7 / 9 := by
    have h := hws1.1; norm_num [w, hw1_0, hw0_1] at h ⊢; linarith
  have hw2_1 : w 2 1 = 7 / 9 := by
    have h := hws1.2; norm_num [w, hw1_1, hw0_0] at h ⊢; linarith
  have hws2 := symP2_step (zeroPastInit (unitInit (Fin 2))) 2
  have hw3_0 : w 3 0 = 13 / 27 := by
    have h := hws2.1; norm_num [w, hw2_0, hw1_1] at h ⊢; linarith
  obtain ⟨α₀, σ₀, _, hx_lim, hw_lim, _⟩ :=
    theorem_4_1_doublyStochastic k2_isAverageConsensusSetup ![(100 : ℝ), 100]
  have hα_val : α₀ = 60 := by
    have hm_lim := tendsto_delayedMass_of_tendsto symP2 delay1 (α := fun _ ↦ α₀) hx_lim
    have hconst : Tendsto (delayedMass symP2 delay1 x) atTop (𝓝 200) := by
      have heq : delayedMass symP2 delay1 x = fun _ ↦ 200 := by
        ext k
        exact (delayedMass_eq_zero hcol delay1 ![(100 : ℝ), 100] k).trans
          (by simp [Fin.sum_univ_two]; norm_num)
      rw [heq]
      exact tendsto_const_nhds
    have hEq := tendsto_nhds_unique hm_lim hconst
    simp [Fin.sum_univ_two, symP2, delay1] at hEq
    linarith
  have hσ_val : σ₀ = 3 / 5 := by
    have hm_lim := tendsto_delayedMass_of_tendsto symP2 delay1 (α := fun _ ↦ σ₀) hw_lim
    have hconst : Tendsto (delayedMass symP2 delay1 w) atTop (𝓝 2) := by
      have heq : delayedMass symP2 delay1 w = fun _ ↦ 2 := by
        ext k
        exact (delayedMass_eq_zero hcol delay1 (unitInit (Fin 2)) k).trans
          (by simp [unitInit_apply])
      rw [heq]
      exact tendsto_const_nhds
    have hEq := tendsto_nhds_unique hm_lim hconst
    simp [Fin.sum_univ_two, symP2, delay1] at hEq
    linarith
  have hInst : Algo2InstantTerminatesBy k2Graph 1 x w (1 / 10) 3 := by
    rw [algo2InstantTerminatesBy_def]
    refine ⟨0, by rw [k2Graph_horizonPeriod], ?_, ?_⟩
    · rw [algo1InstantEpochSpread_eq_sub k2Graph_isStronglyConnected 1 x 0, zero_mul]
      have hmax0 : netMax x 0 ≤ 100 := by
        rw [netMax_le_iff]; intro i; fin_cases i <;> norm_num [hx0_0, hx0_1]
      have hmin0 : 100 ≤ netMin x 0 := by
        rw [le_netMin_iff]; intro i; fin_cases i <;> norm_num [hx0_0, hx0_1]
      linarith
    · rw [algo1InstantEpochSpread_eq_sub k2Graph_isStronglyConnected 1 w 0, zero_mul]
      have hmax0 : netMax w 0 ≤ 1 := by
        rw [netMax_le_iff]; intro i; fin_cases i <;> norm_num [hw0_0, hw0_1]
      have hmin0 : 1 ≤ netMin w 0 := by
        rw [le_netMin_iff]; intro i; fin_cases i <;> norm_num [hw0_0, hw0_1]
      linarith
  have hNotHor : ¬ Algo2TerminatesBy k2Graph 1 x w (1 / 10) 3 := by
    intro hT
    obtain ⟨j, hj, _, hsp_w⟩ := algo2TerminatesBy_def k2Graph 1 x w (1 / 10) 3 ▸ hT
    rw [k2Graph_horizonPeriod] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [algo1EpochSpread_eq_sub k2Graph_isStronglyConnected 1 w 0, zero_mul] at hsp_w
    have hhi : w 0 0 ≤ horizonMax 1 w 0 := by simpa using le_horizonMax 1 w 0 0 (Nat.zero_le 1)
    have hlo : horizonMin 1 w 0 ≤ w (-1) 0 := by
      simpa using horizonMin_le 1 w 0 0 (le_rfl : 1 ≤ 1)
    linarith
  have hx_err : (1 / 10 : ℝ) < |x 3 0 - 60| := by rw [hx3_0]; norm_num
  have hw_err : (1 / 10 : ℝ) < |w 3 0 - 3 / 5| := by rw [hw3_0]; norm_num
  exact ⟨hα_val ▸ hx_lim, hσ_val ▸ hw_lim, hInst, hNotHor, hx_err, hw_err⟩

end InstantResetCounterexamples

end Papers.arxiv_1701_00021
