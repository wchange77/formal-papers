module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "Finite-Horizon Quickest Change Detection Balancing Latency with False Alarm Probability",
   arXiv:2511.12803 (v1), https://arxiv.org/abs/2511.12803. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2511_12803.ProblemFormulation

import PaperLib.Statistics.Sequential.Ville
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.Integration

/-!
# Known Pre- and Post-Change Distributions: TVT-CuSum and TVT-SR Detectors

This module formalizes, under standard Lean axioms, quickest change detection procedures and
finite-horizon false-alarm, latency, and asymptotic scaling bounds for known pre- and post-change
densities `f₀` and `f₁` from `arXiv:2511.12803v1`.

## Main declarations

* `Papers.«arxiv-2511.12803».cusumStat`, `Papers.«arxiv-2511.12803».cusumStoppingTime`,
  `Papers.«arxiv-2511.12803».srStat`, `Papers.«arxiv-2511.12803».srStoppingTime`.
* `Papers.«arxiv-2511.12803».zetaSeries`, `Papers.«arxiv-2511.12803».tvtCusumThreshold`,
  `Papers.«arxiv-2511.12803».tvtCusumStoppingTime`, `Papers.«arxiv-2511.12803».tvtSrThreshold`,
  `Papers.«arxiv-2511.12803».tvtSrStoppingTime`.
* `Papers.«arxiv-2511.12803».llrNegCGF`, `Papers.«arxiv-2511.12803».llrNegCGF_neg`,
  `Papers.«arxiv-2511.12803».weightedLRProcess`, `Papers.«arxiv-2511.12803».windowFiltration`,
  `Papers.«arxiv-2511.12803».supermartingale_weightedLRProcess`,
  `Papers.«arxiv-2511.12803».supermartingale_prependedWeightedLRProcess`.
* `Papers.«arxiv-2511.12803».tvtCusum_false_alarm_le`,
  `Papers.«arxiv-2511.12803».tvtSr_false_alarm_le`,
  `Papers.«arxiv-2511.12803».tvtCusum_latency_le`, `Papers.«arxiv-2511.12803».tvtSr_latency_le`,
  `Papers.«arxiv-2511.12803».tvtCusum_latency_isBigO_log_of_poly`,
  `Papers.«arxiv-2511.12803».tvtSr_latency_isBigO_log_of_poly`.

## Source correspondence

* Section 4.1 (`\label{sec:pre-post-known}`, lines 185–256), Equations (6)–(15) and
  `\label{eq:cumulant}`: `cusumStat`, `cusumStat_succ`, `cusumStoppingTime`, `srStat`,
  `srStat_succ`, `srStoppingTime`, `zetaSeries`, `tvtCusumThreshold`, `tvtCusumStoppingTime`,
  `tvtSrThreshold`, `tvtSrStoppingTime`, `llrNegCGF`.
* Section 4.1, Theorem 2 (`\label{thm:latency_pre-post-known}`, `\label{FA_pre-post-known}`,
  `\label{eq:latency_pre-post-known}`, lines 258–272), Remark 1 (lines 276–277), and Appendix A
  (`\label{sec:thm2}`, Lemma 1 `\label{lem:sup_martin}`, lines 570–700):
  `supermartingale_weightedLRProcess`, `supermartingale_prependedWeightedLRProcess`,
  `tvtCusum_false_alarm_le`, `tvtSr_false_alarm_le`, `tvtCusum_latency_le`, `tvtSr_latency_le`,
  `tvtCusum_latency_isBigO_log_of_poly`, `tvtSr_latency_isBigO_log_of_poly`.

## Formalization notes

* In Equation (18) (`\label{eq:latency_pre-post-known}`), latency `ℓ` in Equation (2)
  (`\label{eq:latency}`) is an integer `d ∈ [1, T]`, whereas the CGF infimum over `θ ∈ (0, 1)` is
  real-valued and need not be an integer (when it lies in `(0, 1)`, any integer `ℓ ≥ 1` strictly
  exceeds it). `tvtCusum_latency_le` and `tvtSr_latency_le` apply `Nat.ceil` to `sInf` over
  `Set.Ioo (0 : ℝ) 1` without assuming an interior minimizer on `(0, 1)`.
-/

public section

namespace Papers.arxiv_2511_12803

open MeasureTheory Measure ProbabilityTheory Filtration Finset Filter Function Set Asymptotics
open scoped ENNReal NNReal Topology

private noncomputable def hittingFromOne {Ω : Type*} (p : ℕ → Ω → Prop) (ω : Ω) : WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧ p n ω}
private lemma one_le_hittingFromOne {Ω : Type*} (p : ℕ → Ω → Prop) (ω : Ω) :
    (1 : WithTop ℕ) ≤ hittingFromOne p ω :=
  le_sInf fun _ ⟨_, hn1, ht, _⟩ ↦ ht ▸ WithTop.coe_le_coe.mpr hn1
private lemma hittingFromOne_le_coe_iff {Ω : Type*} (p : ℕ → Ω → Prop) (N : ℕ) (ω : Ω) :
    hittingFromOne p ω ≤ (N : WithTop ℕ) ↔ ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ p n ω := by
  refine ⟨fun hle ↦ ?_, fun ⟨n, hn1, hnN, hpn⟩ ↦ (sInf_le (s := {t : WithTop ℕ |
    ∃ m : ℕ, 1 ≤ m ∧ t = (m : WithTop ℕ) ∧ p m ω}) ⟨n, hn1, rfl, hpn⟩).trans
    (WithTop.coe_le_coe.mpr hnN)⟩
  by_contra! h_none
  have hlb : ((N + 1 : ℕ) : WithTop ℕ) ≤ hittingFromOne p ω := le_sInf fun _ ⟨n, hn1, ht, hpn⟩ ↦
    ht ▸ WithTop.coe_le_coe.mpr (lt_of_not_ge fun hnN ↦ h_none n hn1 hnN hpn)
  exact Nat.not_succ_le_self N (WithTop.coe_le_coe.mp (hlb.trans hle))
private lemma coe_le_hittingFromOne_iff {Ω : Type*} (p : ℕ → Ω → Prop) (N : ℕ) (ω : Ω) :
    (N : WithTop ℕ) ≤ hittingFromOne p ω ↔ ∀ n : ℕ, 1 ≤ n → n < N → ¬ p n ω := by
  rw [hittingFromOne, le_sInf_iff]
  refine ⟨fun h n hn1 hnN hpn ↦ hnN.not_ge (WithTop.coe_le_coe.mp (h _ ⟨n, hn1, rfl, hpn⟩)),
    fun h _ ⟨n, hn1, ht, hpn⟩ ↦ ?_⟩
  rw [ht]; exact WithTop.coe_le_coe.mpr (not_lt.mp fun hnN ↦ h n hn1 hnN hpn)
private lemma hittingFromOne_lt_top_iff {Ω : Type*} (p : ℕ → Ω → Prop) (ω : Ω) :
    hittingFromOne p ω < ⊤ ↔ ∃ n : ℕ, 1 ≤ n ∧ p n ω := by
  refine ⟨fun hlt ↦ ?_, fun ⟨n, hn1, hpn⟩ ↦ lt_of_le_of_lt (sInf_le (s := {t : WithTop ℕ |
    ∃ m : ℕ, 1 ≤ m ∧ t = (m : WithTop ℕ) ∧ p m ω}) ⟨n, hn1, rfl, hpn⟩) (WithTop.coe_lt_top n)⟩
  lift hittingFromOne p ω to ℕ using hlt.ne with N hN
  exact let ⟨n, hn1, _, hpn⟩ := (hittingFromOne_le_coe_iff p N ω).mp (hN ▸ le_rfl); ⟨n, hn1, hpn⟩
private lemma isStoppingTime_hittingFromOne {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {p : ℕ → Ω → Prop}
    (hp : ∀ n N : ℕ, 1 ≤ n → n ≤ N → MeasurableSet[ℱ N] {ω | p n ω}) :
    IsStoppingTime ℱ (hittingFromOne p) := fun N ↦ by
  have hset : {ω | hittingFromOne p ω ≤ (N : WithTop ℕ)} = ⋃ n ∈ Finset.Icc 1 N, {ω | p n ω} := by
    ext ω; simp [hittingFromOne_le_coe_iff, Finset.mem_Icc, and_assoc]
  change MeasurableSet[ℱ N] {ω | hittingFromOne p ω ≤ (N : WithTop ℕ)}
  exact hset ▸ (Finset.Icc 1 N).measurableSet_biUnion fun n hn ↦
    hp n N (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2

/-! ### Section 1: CuSum and Shiryaev–Roberts Statistics and Constant-Threshold Stopping Times -/

section StatsAlgebraic
variable {𝓧 : Type*}

/-- Page's Cumulative Sum (CuSum) statistic `C_n` (`0` at `n = 0`, window max for `n ≥ 1`). -/
noncomputable def cusumStat (f₀ f₁ : 𝓧 → ℝ) (n : ℕ) (ω : ℕ → 𝓧) : ℝ :=
  if h : 1 ≤ n then (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h)
    fun k ↦ ∑ i ∈ Finset.Icc k n, llr f₀ f₁ (ω i) else 0
theorem cusumStat_def (f₀ f₁ : 𝓧 → ℝ) (n : ℕ) (ω : ℕ → 𝓧) :
    cusumStat f₀ f₁ n ω = if h : 1 ≤ n then (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h)
      fun k ↦ ∑ i ∈ Finset.Icc k n, llr f₀ f₁ (ω i) else 0 := by rfl
@[simp, grind =] theorem cusumStat_zero (f₀ f₁ : 𝓧 → ℝ) (ω : ℕ → 𝓧) :
    cusumStat f₀ f₁ 0 ω = 0 := by simp [cusumStat]
theorem cusumStat_of_one_le (f₀ f₁ : 𝓧 → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → 𝓧) :
    cusumStat f₀ f₁ n ω = (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
      fun k ↦ ∑ i ∈ Finset.Icc k n, llr f₀ f₁ (ω i) := by
  rw [cusumStat_def]; exact dite_eq_left_of_eq_true (eq_true hn)
theorem sum_llr_le_cusumStat (f₀ f₁ : 𝓧 → ℝ) {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (ω : ℕ → 𝓧) :
    ∑ i ∈ Finset.Icc k n, llr f₀ f₁ (ω i) ≤ cusumStat f₀ f₁ n ω := by
  rw [cusumStat_of_one_le f₀ f₁ (hk1.trans hkn)]
  exact Finset.le_sup' (fun j ↦ ∑ i ∈ Finset.Icc j n, llr f₀ f₁ (ω i))
    (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
theorem le_cusumStat_iff (f₀ f₁ : 𝓧 → ℝ) {n : ℕ} (hn : 1 ≤ n) (b : ℝ) (ω : ℕ → 𝓧) :
    b ≤ cusumStat f₀ f₁ n ω ↔
      ∃ k ∈ Finset.Icc 1 n, b ≤ ∑ i ∈ Finset.Icc k n, llr f₀ f₁ (ω i) := by
  rw [cusumStat_of_one_le f₀ f₁ hn, Finset.le_sup'_iff]

/-- Exact one-step additive recursion `C_{n+1} = max(C_n, 0) + llr(X_{n+1})` for `cusumStat`. -/
theorem cusumStat_succ (f₀ f₁ : 𝓧 → ℝ) (n : ℕ) (ω : ℕ → 𝓧) :
    cusumStat f₀ f₁ (n + 1) ω = max (cusumStat f₀ f₁ n ω) 0 + llr f₀ f₁ (ω (n + 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · rw [cusumStat_of_one_le f₀ f₁ le_rfl, cusumStat_zero, max_self, zero_add]; simp
  · rw [cusumStat_of_one_le f₀ f₁ (Nat.le_add_left 1 n), cusumStat_of_one_le f₀ f₁ hn1]
    have hsplit : ∀ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc k (n + 1), llr f₀ f₁ (ω i) =
        (∑ i ∈ Finset.Icc k n, llr f₀ f₁ (ω i)) + llr f₀ f₁ (ω (n + 1)) := fun k hk ↦ by
      have hkn := (Finset.mem_Icc.mp hk).2
      have hins : Finset.Icc k (n + 1) = insert (n + 1) (Finset.Icc k n) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp [Finset.mem_Icc]), add_comm]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro k hk
      rcases Nat.of_le_succ (Finset.mem_Icc.mp hk).2 with hkn | rfl
      · have hk' : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkn⟩
        rw [hsplit k hk']; exact add_le_add_left
          ((Finset.le_sup' (fun j ↦ ∑ i ∈ Finset.Icc j n, llr f₀ f₁ (ω i)) hk').trans
            (le_max_left _ _)) _
      · simp only [Finset.Icc_self, Finset.sum_singleton]
        linarith [le_max_right ((Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn1)
          fun j ↦ ∑ i ∈ Finset.Icc j n, llr f₀ f₁ (ω i)) 0]
    · rw [← max_add_add_right, max_le_iff]; refine ⟨?_, ?_⟩
      · obtain ⟨k₀, hk₀, hsup⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hn1)
          fun j ↦ ∑ i ∈ Finset.Icc j n, llr f₀ f₁ (ω i)
        obtain ⟨hk₀1, hk₀n⟩ := Finset.mem_Icc.mp hk₀; rw [hsup, ← hsplit k₀ hk₀]
        exact Finset.le_sup' (fun j ↦ ∑ i ∈ Finset.Icc j (n + 1), llr f₀ f₁ (ω i))
          (Finset.mem_Icc.mpr ⟨hk₀1, hk₀n.trans n.le_succ⟩)
      · rw [zero_add, Finset.le_sup'_iff]
        exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simp⟩

/-- Constant-threshold CuSum stopping time `τ_CS = inf {n ≥ 1 : C_n ≥ b}` in `WithTop ℕ`. -/
noncomputable def cusumStoppingTime (f₀ f₁ : 𝓧 → ℝ) (b : ℝ) (ω : ℕ → 𝓧) : WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧ b ≤ cusumStat f₀ f₁ n ω}
theorem cusumStoppingTime_def (f₀ f₁ : 𝓧 → ℝ) (b : ℝ) (ω : ℕ → 𝓧) :
    cusumStoppingTime f₀ f₁ b ω = sInf {t : WithTop ℕ |
      ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧ b ≤ cusumStat f₀ f₁ n ω} := by rfl
theorem one_le_cusumStoppingTime (f₀ f₁ : 𝓧 → ℝ) (b : ℝ) (ω : ℕ → 𝓧) :
    (1 : WithTop ℕ) ≤ cusumStoppingTime f₀ f₁ b ω :=
  one_le_hittingFromOne (fun n ω' ↦ b ≤ cusumStat f₀ f₁ n ω') ω
theorem cusumStoppingTime_le_iff (f₀ f₁ : 𝓧 → ℝ) (b : ℝ) (N : ℕ) (ω : ℕ → 𝓧) :
    cusumStoppingTime f₀ f₁ b ω ≤ (N : WithTop ℕ) ↔
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ b ≤ cusumStat f₀ f₁ n ω :=
  hittingFromOne_le_coe_iff (fun n ω' ↦ b ≤ cusumStat f₀ f₁ n ω') N ω

/-- The Shiryaev–Roberts (SR) statistic `S_n = ∑_{k=1}^n ∏_{i=k}^n (f₁(X_i) / f₀(X_i))`. -/
noncomputable def srStat (f₀ f₁ : 𝓧 → ℝ) (n : ℕ) (ω : ℕ → 𝓧) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ∏ i ∈ Finset.Icc k n, lrRatio f₀ f₁ (ω i)
theorem srStat_def (f₀ f₁ : 𝓧 → ℝ) (n : ℕ) (ω : ℕ → 𝓧) :
    srStat f₀ f₁ n ω = ∑ k ∈ Finset.Icc 1 n, ∏ i ∈ Finset.Icc k n, lrRatio f₀ f₁ (ω i) := by rfl
@[simp, grind =] theorem srStat_zero (f₀ f₁ : 𝓧 → ℝ) (ω : ℕ → 𝓧) :
    srStat f₀ f₁ 0 ω = 0 := by simp [srStat]

/-- One-step multiplicative recursion `S_{n+1} = (S_n + 1) * (f₁(X_{n+1}) / f₀(X_{n+1}))`. -/
theorem srStat_succ (f₀ f₁ : 𝓧 → ℝ) (n : ℕ) (ω : ℕ → 𝓧) :
    srStat f₀ f₁ (n + 1) ω = (srStat f₀ f₁ n ω + 1) * lrRatio f₀ f₁ (ω (n + 1)) := by
  rw [srStat_def, srStat_def]
  have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.sum_insert (by simp [Finset.mem_Icc]), Finset.Icc_self, Finset.prod_singleton,
    add_one_mul, add_comm, Finset.sum_mul]
  refine congrArg (· + lrRatio f₀ f₁ (ω (n + 1))) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hkn := (Finset.mem_Icc.mp hk).2
  have hins' : Finset.Icc k (n + 1) = insert (n + 1) (Finset.Icc k n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins', Finset.prod_insert (by simp [Finset.mem_Icc]), mul_comm]

/-- Constant-threshold Shiryaev–Roberts stopping time `τ_SR = inf {n ≥ 1 : S_n ≥ b}`. -/
noncomputable def srStoppingTime (f₀ f₁ : 𝓧 → ℝ) (b : ℝ) (ω : ℕ → 𝓧) : WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧ b ≤ srStat f₀ f₁ n ω}
theorem srStoppingTime_def (f₀ f₁ : 𝓧 → ℝ) (b : ℝ) (ω : ℕ → 𝓧) :
    srStoppingTime f₀ f₁ b ω = sInf {t : WithTop ℕ |
      ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧ b ≤ srStat f₀ f₁ n ω} := by rfl
theorem one_le_srStoppingTime (f₀ f₁ : 𝓧 → ℝ) (b : ℝ) (ω : ℕ → 𝓧) :
    (1 : WithTop ℕ) ≤ srStoppingTime f₀ f₁ b ω :=
  one_le_hittingFromOne (fun n ω' ↦ b ≤ srStat f₀ f₁ n ω') ω
theorem srStoppingTime_le_iff (f₀ f₁ : 𝓧 → ℝ) (b : ℝ) (N : ℕ) (ω : ℕ → 𝓧) :
    srStoppingTime f₀ f₁ b ω ≤ (N : WithTop ℕ) ↔
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ b ≤ srStat f₀ f₁ n ω :=
  hittingFromOne_le_coe_iff (fun n ω' ↦ b ≤ srStat f₀ f₁ n ω') N ω
end StatsAlgebraic

section MeasurableStats
variable {𝓧 : Type*} [MeasurableSpace 𝓧] {lam : Measure 𝓧} {f₀ f₁ : 𝓧 → ℝ}

private lemma measurable_cusumStat_obsFiltration
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) {m N : ℕ} (hmN : m ≤ N) :
    Measurable[obsFiltration 𝓧 N] (cusumStat f₀ f₁ m) := by
  induction m with
  | zero =>
    rw [show cusumStat f₀ f₁ 0 = fun _ ↦ 0 from funext (cusumStat_zero f₀ f₁)]
    exact measurable_const
  | succ m ih =>
    rw [show cusumStat f₀ f₁ (m + 1) = fun ω ↦
        max (cusumStat f₀ f₁ m ω) 0 + llr f₀ f₁ (obsCoord (m + 1) ω)
        from funext (cusumStat_succ f₀ f₁ m)]
    exact ((ih (Nat.le_of_succ_le hmN)).max measurable_const).add
      ((measurable_llr hf₀ hf₁).comp (measurable_obsCoord_obsFiltration (by omega) hmN))

/-- The constant-threshold CuSum stopping time is an `obsFiltration`-stopping time. -/
theorem isStoppingTime_cusumStoppingTime
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) (b : ℝ) :
    IsStoppingTime (obsFiltration 𝓧) (cusumStoppingTime f₀ f₁ b) :=
  isStoppingTime_hittingFromOne fun _ _ _ hnN ↦
    measurableSet_le measurable_const (measurable_cusumStat_obsFiltration hf₀ hf₁ hnN)
theorem srStat_nonneg (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    (n : ℕ) (ω : ℕ → 𝓧) : 0 ≤ srStat f₀ f₁ n ω :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ lrRatio_nonneg hf₀ hf₁ (ω i)
theorem srStat_pos (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → 𝓧) : 0 < srStat f₀ f₁ n ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rw [srStat_succ]
  exact mul_pos (by linarith [srStat_nonneg hf₀ hf₁ m ω]) (lrRatio_pos hf₀ hf₁ (ω (m + 1)))
theorem prod_lrRatio_le_srStat (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (ω : ℕ → 𝓧) :
    ∏ i ∈ Finset.Icc k n, lrRatio f₀ f₁ (ω i) ≤ srStat f₀ f₁ n ω := by
  rw [srStat_def]
  exact Finset.single_le_sum (f := fun j ↦ ∏ i ∈ Finset.Icc j n, lrRatio f₀ f₁ (ω i))
    (fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ lrRatio_nonneg hf₀ hf₁ (ω i))
    (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
theorem srStat_le_mul_exp_cusumStat
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) (n : ℕ) (ω : ℕ → 𝓧) :
    srStat f₀ f₁ n ω ≤ (n : ℝ) * Real.exp (cusumStat f₀ f₁ n ω) := by
  rw [srStat_def]
  refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp (cusumStat f₀ f₁ n ω)) fun k hk ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul])
  rw [← exp_sum_llr hf₀ hf₁, Real.exp_le_exp]
  exact sum_llr_le_cusumStat f₀ f₁ (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 ω
private lemma measurable_srStat_obsFiltration
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) {m N : ℕ} (hmN : m ≤ N) :
    Measurable[obsFiltration 𝓧 N] (srStat f₀ f₁ m) := by
  induction m with
  | zero =>
    rw [show srStat f₀ f₁ 0 = fun _ ↦ 0 from funext (srStat_zero f₀ f₁)]; exact measurable_const
  | succ m ih =>
    rw [show srStat f₀ f₁ (m + 1) = fun ω ↦
        (srStat f₀ f₁ m ω + 1) * lrRatio f₀ f₁ (obsCoord (m + 1) ω)
        from funext (srStat_succ f₀ f₁ m)]
    exact ((ih (Nat.le_of_succ_le hmN)).add measurable_const).mul
      ((measurable_lrRatio hf₀ hf₁).comp (measurable_obsCoord_obsFiltration (by omega) hmN))

/-- The constant-threshold Shiryaev–Roberts stopping time is an `obsFiltration`-stopping time. -/
theorem isStoppingTime_srStoppingTime
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) (b : ℝ) :
    IsStoppingTime (obsFiltration 𝓧) (srStoppingTime f₀ f₁ b) :=
  isStoppingTime_hittingFromOne fun _ _ _ hnN ↦
    measurableSet_le measurable_const (measurable_srStat_obsFiltration hf₀ hf₁ hnN)
end MeasurableStats

/-! ### Section 2: Riemann Zeta Series, Time-Varying Thresholds, and TVT Stopping Times -/

/-- The real Dirichlet series `ζ(r) = ∑_{i=0}^∞ 1 / (i + 1)^r = ∑_{k=1}^∞ k^{-r}`. -/
noncomputable def zetaSeries (r : ℝ) : ℝ := ∑' i : ℕ, 1 / ((i + 1 : ℕ) : ℝ) ^ r
theorem zetaSeries_def (r : ℝ) : zetaSeries r = ∑' i : ℕ, 1 / ((i + 1 : ℕ) : ℝ) ^ r := by rfl
theorem summable_zetaSeries_term {r : ℝ} (hr : 1 < r) :
    Summable (fun i : ℕ ↦ 1 / ((i + 1 : ℕ) : ℝ) ^ r) :=
  (_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hr)
theorem hasSum_zetaSeries {r : ℝ} (hr : 1 < r) :
    HasSum (fun i : ℕ ↦ 1 / ((i + 1 : ℕ) : ℝ) ^ r) (zetaSeries r) :=
  (summable_zetaSeries_term hr).hasSum
theorem one_lt_zetaSeries {r : ℝ} (hr : 1 < r) : 1 < zetaSeries r := by
  rw [zetaSeries_def]
  have hle := (summable_zetaSeries_term hr).sum_le_tsum ({0, 1} : Finset ℕ) fun _ _ ↦ by
    positivity
  rw [Finset.sum_pair zero_ne_one] at hle
  simp only [zero_add, Nat.cast_one, Real.one_rpow, div_one] at hle
  linarith [show (0 : ℝ) < 1 / ((1 + 1 : ℕ) : ℝ) ^ r by positivity]
theorem zetaSeries_pos {r : ℝ} (hr : 1 < r) : 0 < zetaSeries r :=
  zero_lt_one.trans (one_lt_zetaSeries hr)

/-- Real-axis bridge to `riemannZeta`: for `1 < r`, `zetaSeries r = (riemannZeta (r : ℂ)).re`. -/
theorem zetaSeries_eq_riemannZeta_re {r : ℝ} (hr : 1 < r) :
    zetaSeries r = (riemannZeta (r : ℂ)).re := by
  suffices riemannZeta (r : ℂ) = ((zetaSeries r : ℝ) : ℂ) by rw [this, Complex.ofReal_re]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hr), zetaSeries_def,
    Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [show (n + 1 : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (Nat.cast_nonneg (n + 1)) r, Complex.ofReal_div, Complex.ofReal_one]

/-- The TVT-CuSum logarithmic threshold `β_C(n, δ_F, r) = log (ζ(r) n^r / δ_F)`. -/
noncomputable def tvtCusumThreshold (n : ℕ) (δ_F r : ℝ) : ℝ :=
  Real.log (zetaSeries r * (n : ℝ) ^ r / δ_F)
theorem tvtCusumThreshold_def (n : ℕ) (δ_F r : ℝ) :
    tvtCusumThreshold n δ_F r = Real.log (zetaSeries r * (n : ℝ) ^ r / δ_F) := by rfl
theorem exp_tvtCusumThreshold {n : ℕ} {δ_F r : ℝ} (hn : 1 ≤ n) (hr : 1 < r) (hδF : 0 < δ_F) :
    Real.exp (tvtCusumThreshold n δ_F r) = zetaSeries r * (n : ℝ) ^ r / δ_F :=
  Real.exp_log (div_pos (mul_pos (zetaSeries_pos hr)
    (Real.rpow_pos_of_pos (by exact_mod_cast hn) r)) hδF)
theorem tvtCusumThreshold_pos {n : ℕ} {δ_F r : ℝ} (hn : 1 ≤ n) (hr : 1 < r)
    (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) : 0 < tvtCusumThreshold n δ_F r := by
  rw [tvtCusumThreshold_def]; apply Real.log_pos; rw [one_lt_div hδF0]
  nlinarith [one_lt_zetaSeries hr, Real.one_le_rpow (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    (by linarith : (0 : ℝ) ≤ r)]

/-- Monotonicity of `tvtCusumThreshold` in the time index `n ≥ 1`. -/
theorem tvtCusumThreshold_mono {n₁ n₂ : ℕ} {δ_F r : ℝ}
    (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) (hr : 1 < r) (hδF : 0 < δ_F) :
    tvtCusumThreshold n₁ δ_F r ≤ tvtCusumThreshold n₂ δ_F r := by
  rw [tvtCusumThreshold_def, tvtCusumThreshold_def]; have hζ := zetaSeries_pos hr
  refine Real.log_le_log (div_pos (mul_pos hζ
    (Real.rpow_pos_of_pos (by exact_mod_cast hn₁) r)) hδF) ?_; gcongr

/-- The TVT-SR logarithmic threshold `β_S(n, δ_F, r) = β_C(n, δ_F, r) + log n`. -/
noncomputable def tvtSrThreshold (n : ℕ) (δ_F r : ℝ) : ℝ :=
  tvtCusumThreshold n δ_F r + Real.log (n : ℝ)
theorem tvtSrThreshold_def (n : ℕ) (δ_F r : ℝ) :
    tvtSrThreshold n δ_F r = tvtCusumThreshold n δ_F r + Real.log (n : ℝ) := by rfl
theorem tvtSrThreshold_pos {n : ℕ} {δ_F r : ℝ} (hn : 1 ≤ n) (hr : 1 < r)
    (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) : 0 < tvtSrThreshold n δ_F r := by
  rw [tvtSrThreshold_def]; linarith [tvtCusumThreshold_pos hn hr hδF0 hδF1,
    Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]

/-- Monotonicity of `tvtSrThreshold` in the time index `n ≥ 1`. -/
theorem tvtSrThreshold_mono {n₁ n₂ : ℕ} {δ_F r : ℝ}
    (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) (hr : 1 < r) (hδF : 0 < δ_F) :
    tvtSrThreshold n₁ δ_F r ≤ tvtSrThreshold n₂ δ_F r :=
  add_le_add (tvtCusumThreshold_mono hn₁ hle hr hδF)
    (Real.log_le_log (by exact_mod_cast hn₁) (by exact_mod_cast hle))

section TVTStopping
variable {𝓧 : Type*}

/-- The TVT-CuSum stopping time `τ_{C, r} = inf {n ≥ 1 : C_n ≥ β_C(n, δ_F, r)}`. -/
noncomputable def tvtCusumStoppingTime (f₀ f₁ : 𝓧 → ℝ) (δ_F r : ℝ) (ω : ℕ → 𝓧) : WithTop ℕ :=
  sInf {t : WithTop ℕ |
    ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧ tvtCusumThreshold n δ_F r ≤ cusumStat f₀ f₁ n ω}
theorem tvtCusumStoppingTime_def (f₀ f₁ : 𝓧 → ℝ) (δ_F r : ℝ) (ω : ℕ → 𝓧) :
    tvtCusumStoppingTime f₀ f₁ δ_F r ω = sInf {t : WithTop ℕ | ∃ n : ℕ,
      1 ≤ n ∧ t = (n : WithTop ℕ) ∧ tvtCusumThreshold n δ_F r ≤ cusumStat f₀ f₁ n ω} := by rfl
theorem one_le_tvtCusumStoppingTime (f₀ f₁ : 𝓧 → ℝ) (δ_F r : ℝ) (ω : ℕ → 𝓧) :
    (1 : WithTop ℕ) ≤ tvtCusumStoppingTime f₀ f₁ δ_F r ω :=
  one_le_hittingFromOne (fun n ω' ↦ tvtCusumThreshold n δ_F r ≤ cusumStat f₀ f₁ n ω') ω
theorem tvtCusumStoppingTime_le_iff (f₀ f₁ : 𝓧 → ℝ) (δ_F r : ℝ) (N : ℕ) (ω : ℕ → 𝓧) :
    tvtCusumStoppingTime f₀ f₁ δ_F r ω ≤ (N : WithTop ℕ) ↔
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ tvtCusumThreshold n δ_F r ≤ cusumStat f₀ f₁ n ω :=
  hittingFromOne_le_coe_iff (fun n ω' ↦ tvtCusumThreshold n δ_F r ≤ cusumStat f₀ f₁ n ω') N ω

/-- The TVT-SR stopping time `τ_{S, r} = inf {n ≥ 1 : log S_n ≥ β_S(n, δ_F, r)}`. -/
noncomputable def tvtSrStoppingTime (f₀ f₁ : 𝓧 → ℝ) (δ_F r : ℝ) (ω : ℕ → 𝓧) : WithTop ℕ :=
  sInf {t : WithTop ℕ |
    ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧ tvtSrThreshold n δ_F r ≤ Real.log (srStat f₀ f₁ n ω)}
theorem tvtSrStoppingTime_def (f₀ f₁ : 𝓧 → ℝ) (δ_F r : ℝ) (ω : ℕ → 𝓧) :
    tvtSrStoppingTime f₀ f₁ δ_F r ω = sInf {t : WithTop ℕ | ∃ n : ℕ,
      1 ≤ n ∧ t = (n : WithTop ℕ) ∧ tvtSrThreshold n δ_F r ≤ Real.log (srStat f₀ f₁ n ω)} := by
  rfl
theorem one_le_tvtSrStoppingTime (f₀ f₁ : 𝓧 → ℝ) (δ_F r : ℝ) (ω : ℕ → 𝓧) :
    (1 : WithTop ℕ) ≤ tvtSrStoppingTime f₀ f₁ δ_F r ω :=
  one_le_hittingFromOne (fun n ω' ↦ tvtSrThreshold n δ_F r ≤ Real.log (srStat f₀ f₁ n ω')) ω
theorem tvtSrStoppingTime_le_iff (f₀ f₁ : 𝓧 → ℝ) (δ_F r : ℝ) (N : ℕ) (ω : ℕ → 𝓧) :
    tvtSrStoppingTime f₀ f₁ δ_F r ω ≤ (N : WithTop ℕ) ↔
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ tvtSrThreshold n δ_F r ≤ Real.log (srStat f₀ f₁ n ω) :=
  hittingFromOne_le_coe_iff (fun n ω' ↦ tvtSrThreshold n δ_F r ≤ Real.log (srStat f₀ f₁ n ω')) N ω
end TVTStopping

section TVTStoppingMeasurable
variable {𝓧 : Type*} [MeasurableSpace 𝓧] {lam : Measure 𝓧} {f₀ f₁ : 𝓧 → ℝ}

/-- The TVT-CuSum stopping time is an `obsFiltration`-stopping time. -/
theorem isStoppingTime_tvtCusumStoppingTime
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) (δ_F r : ℝ) :
    IsStoppingTime (obsFiltration 𝓧) (tvtCusumStoppingTime f₀ f₁ δ_F r) :=
  isStoppingTime_hittingFromOne fun _ _ _ hnN ↦
    measurableSet_le measurable_const (measurable_cusumStat_obsFiltration hf₀ hf₁ hnN)

/-- The TVT-SR stopping time is an `obsFiltration`-stopping time. -/
theorem isStoppingTime_tvtSrStoppingTime
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) (δ_F r : ℝ) :
    IsStoppingTime (obsFiltration 𝓧) (tvtSrStoppingTime f₀ f₁ δ_F r) :=
  isStoppingTime_hittingFromOne fun _ _ _ hnN ↦
    measurableSet_le measurable_const (measurable_srStat_obsFiltration hf₀ hf₁ hnN).log

/-- Pathwise stopping-time comparison `τ_{C, r}(ω) ≤ τ_{S, r}(ω)`. -/
theorem tvtCusumStoppingTime_le_tvtSrStoppingTime
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) (δ_F r : ℝ) (ω : ℕ → 𝓧) :
    tvtCusumStoppingTime f₀ f₁ δ_F r ω ≤ tvtSrStoppingTime f₀ f₁ δ_F r ω := by
  refine sInf_le_sInf fun _ ⟨n, hn, ht, hS⟩ ↦ ⟨n, hn, ht, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_le : Real.log (srStat f₀ f₁ n ω) ≤ Real.log (n : ℝ) + cusumStat f₀ f₁ n ω :=
    (Real.log_le_log (srStat_pos hf₀ hf₁ hn ω) (srStat_le_mul_exp_cusumStat hf₀ hf₁ n ω)).trans_eq
      (by rw [Real.log_mul hn_pos.ne' (Real.exp_pos _).ne', Real.log_exp])
  rw [tvtSrThreshold_def] at hS; linarith
end TVTStoppingMeasurable

/-! ### Section 3: Reverse Log-Likelihood Cumulant Generating Function `Λ(θ)` -/

section CumulantGF
variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Reverse log-likelihood CGF `Λ(θ) = log 𝔼_{f₁}[exp(θ log(f₀(X) / f₁(X)))]`. -/
noncomputable def llrNegCGF (lam : Measure 𝓧) (f₀ f₁ : 𝓧 → ℝ) (θ : ℝ) : ℝ :=
  Real.log (∫ x, Real.exp (θ * Real.log (f₀ x / f₁ x)) ∂(densityMeasure lam f₁))
theorem llrNegCGF_def (lam : Measure 𝓧) (f₀ f₁ : 𝓧 → ℝ) (θ : ℝ) : llrNegCGF lam f₀ f₁ θ =
    Real.log (∫ x, Real.exp (θ * Real.log (f₀ x / f₁ x)) ∂(densityMeasure lam f₁)) := by rfl

/-- Canonical bridge identifying `llrNegCGF` with `ProbabilityTheory.cgf`. -/
theorem llrNegCGF_eq_cgf (lam : Measure 𝓧) (f₀ f₁ : 𝓧 → ℝ) (θ : ℝ) : llrNegCGF lam f₀ f₁ θ =
    ProbabilityTheory.cgf (fun x ↦ Real.log (f₀ x / f₁ x)) (densityMeasure lam f₁) θ := by rfl

variable {lam : Measure 𝓧} {f₀ f₁ : 𝓧 → ℝ}

private lemma mul_exp_theta_log_eq_rpow
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) (θ : ℝ) (x : 𝓧) :
    f₁ x * Real.exp (θ * Real.log (f₀ x / f₁ x)) = f₀ x ^ θ * f₁ x ^ (1 - θ) := by
  have h0 := hf₀.pos x; have h1 := hf₁.pos x
  rw [mul_comm θ, ← Real.rpow_def_of_pos (div_pos h0 h1) θ, Real.div_rpow h0.le h1.le θ,
    Real.rpow_sub h1 1 θ, Real.rpow_one]
  have h1θ : f₁ x ^ θ ≠ 0 := (Real.rpow_pos_of_pos h1 θ).ne'; field_simp
private lemma rpow_weighted_le_arith {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : a ^ θ * b ^ (1 - θ) ≤ θ * a + (1 - θ) * b := by
  simpa only [smul_eq_mul, Real.exp_add, ← mul_comm (Real.log _), ← Real.rpow_def_of_pos ha,
    ← Real.rpow_def_of_pos hb, Real.exp_log ha, Real.exp_log hb] using
    convexOn_exp.2 (Set.mem_univ (Real.log a)) (Set.mem_univ (Real.log b))
      hθ0 (sub_nonneg.mpr hθ1) (by ring)
private lemma rpow_weighted_lt_arith_of_ne {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) : a ^ θ * b ^ (1 - θ) < θ * a + (1 - θ) * b := by
  have hlog_ne : Real.log a ≠ Real.log b := fun h ↦ hne (Real.log_injOn_pos ha hb h)
  simpa only [smul_eq_mul, Real.exp_add, ← mul_comm (Real.log _), ← Real.rpow_def_of_pos ha,
    ← Real.rpow_def_of_pos hb, Real.exp_log ha, Real.exp_log hb] using
    strictConvexOn_exp.2 (Set.mem_univ (Real.log a)) (Set.mem_univ (Real.log b))
      hlog_ne hθ0 (sub_pos.mpr hθ1) (by ring)
@[simp, grind =] theorem llrNegCGF_zero (hf₁ : IsPositiveDensity lam f₁) (f₀ : 𝓧 → ℝ) :
    llrNegCGF lam f₀ f₁ 0 = 0 := by
  have := hf₁.isProbabilityMeasure; rw [llrNegCGF_eq_cgf]; exact ProbabilityTheory.cgf_zero

/-- At `θ = 1`, `llrNegCGF lam f₀ f₁ 1 = 0` for positive probability densities `f₀` and `f₁`. -/
theorem llrNegCGF_one (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) :
    llrNegCGF lam f₀ f₁ 1 = 0 := by
  rw [llrNegCGF_def, show (fun x ↦ Real.exp (1 * Real.log (f₀ x / f₁ x))) = lrRatio f₁ f₀ from
    funext fun x ↦ by rw [one_mul, Real.exp_log (div_pos (hf₀.pos x) (hf₁.pos x)), lrRatio_apply],
    hf₁.integral_lrRatio_densityMeasure hf₀, Real.log_one]
private lemma integrable_rpow_prod_lam (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Integrable (fun x ↦ f₀ x ^ θ * f₁ x ^ (1 - θ)) lam := by
  refine ((hf₀.integrable_self.const_mul θ).add (hf₁.integrable_self.const_mul (1 - θ))).mono'
    ((hf₀.measurable.pow_const θ).mul (hf₁.measurable.pow_const (1 - θ))).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hf₀.nonneg x) θ)
    (Real.rpow_nonneg (hf₁.nonneg x) (1 - θ)))]
  exact rpow_weighted_le_arith (hf₀.pos x) (hf₁.pos x) hθ0 hθ1

/-- Automatic integrability of `x ↦ exp(θ * log(f₀ x / f₁ x))` under `densityMeasure lam f₁`. -/
theorem integrable_exp_mul_log_lrRatio_inv (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Integrable (fun x ↦ Real.exp (θ * Real.log (f₀ x / f₁ x))) (densityMeasure lam f₁) := by
  have hmeas : Measurable (fun x ↦ Real.exp (θ * Real.log (f₀ x / f₁ x))) :=
    (((hf₀.measurable.div hf₁.measurable).log).const_mul θ).exp
  have hcongr : (fun x ↦
      ENNReal.ofReal (f₁ x) * ENNReal.ofReal (Real.exp (θ * Real.log (f₀ x / f₁ x)))) =
      fun x ↦ ENNReal.ofReal (f₀ x ^ θ * f₁ x ^ (1 - θ)) := funext fun x ↦ by
    rw [← ENNReal.ofReal_mul (hf₁.nonneg x), mul_exp_theta_log_eq_rpow hf₀ hf₁ θ x]
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    hf₁.lintegral_densityMeasure hmeas.ennreal_ofReal, hcongr]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ mul_nonneg
    (Real.rpow_nonneg (hf₀.nonneg x) θ) (Real.rpow_nonneg (hf₁.nonneg x) (1 - θ)))).mp
    (integrable_rpow_prod_lam hf₀ hf₁ hθ0.le hθ1.le).2
private lemma integral_exp_theta_pos_and_eq (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < ∫ x, Real.exp (θ * Real.log (f₀ x / f₁ x)) ∂(densityMeasure lam f₁) ∧
      ∫ x, Real.exp (θ * Real.log (f₀ x / f₁ x)) ∂(densityMeasure lam f₁) =
        ∫ x, f₀ x ^ θ * f₁ x ^ (1 - θ) ∂lam := by
  have := hf₁.isProbabilityMeasure
  refine ⟨ProbabilityTheory.mgf_pos' (IsProbabilityMeasure.ne_zero (densityMeasure lam f₁))
    (integrable_exp_mul_log_lrRatio_inv hf₀ hf₁ hθ0 hθ1), ?_⟩
  rw [hf₁.integral_densityMeasure]
  exact integral_congr_ae (ae_of_all _ (mul_exp_theta_log_eq_rpow hf₀ hf₁ θ))

/-- Strict negativity `llrNegCGF lam f₀ f₁ θ < 0` for `0 < θ < 1` whenever `¬ (f₁ =ᵐ[lam] f₀)`. -/
theorem llrNegCGF_neg (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    (h_neq : ¬ (f₁ =ᵐ[lam] f₀)) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    llrNegCGF lam f₀ f₁ θ < 0 := by
  obtain ⟨hI_pos, hI_eq⟩ := integral_exp_theta_pos_and_eq hf₀ hf₁ hθ0 hθ1
  rw [llrNegCGF_def, ← Real.log_one]; refine Real.log_lt_log hI_pos ?_; rw [hI_eq]
  let D : 𝓧 → ℝ := fun x ↦ (θ * f₀ x + (1 - θ) * f₁ x) - f₀ x ^ θ * f₁ x ^ (1 - θ)
  have h_arith : Integrable (fun x ↦ θ * f₀ x + (1 - θ) * f₁ x) lam :=
    (hf₀.integrable_self.const_mul θ).add (hf₁.integrable_self.const_mul (1 - θ))
  have h_geom := integrable_rpow_prod_lam hf₀ hf₁ hθ0.le hθ1.le
  have hD_nn : ∀ x, 0 ≤ D x := fun x ↦
    sub_nonneg.mpr (rpow_weighted_le_arith (hf₀.pos x) (hf₁.pos x) hθ0.le hθ1.le)
  have hD_pos : 0 < ∫ x, D x ∂lam := by
    refine lt_of_le_of_ne (integral_nonneg hD_nn) fun hzero ↦ h_neq ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg hD_nn (h_arith.sub h_geom)).mp
      hzero.symm] with x hx
    by_contra hne_x
    have hlt := rpow_weighted_lt_arith_of_ne (hf₀.pos x) (hf₁.pos x) (Ne.symm hne_x) hθ0 hθ1
    change (θ * f₀ x + (1 - θ) * f₁ x) - f₀ x ^ θ * f₁ x ^ (1 - θ) = 0 at hx; linarith
  rw [integral_sub h_arith h_geom, integral_add (hf₀.integrable_self.const_mul θ)
    (hf₁.integrable_self.const_mul (1 - θ)), integral_const_mul, integral_const_mul,
    hf₀.integral_self_eq_one, hf₁.integral_self_eq_one] at hD_pos
  linarith
private lemma exists_pos_abs_llrNegCGF_le (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) (h_neq : ¬ (f₁ =ᵐ[lam] f₀)) :
    ∃ M : ℝ, 0 < M ∧ ∀ θ ∈ Set.Ioo (0 : ℝ) 1, |llrNegCGF lam f₀ f₁ θ| ≤ M := by
  let m : 𝓧 → ℝ := fun x ↦ min (f₀ x) (f₁ x)
  have hm_pos : ∀ x, 0 < m x := fun x ↦ lt_min (hf₀.pos x) (hf₁.pos x)
  have hm_int : Integrable m lam := hf₀.integrable_self.mono'
    (hf₀.measurable.min hf₁.measurable).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_pos (hm_pos x)]; exact min_le_left _ _)
  have hm_int_pos : 0 < ∫ x, m x ∂lam := by
    refine lt_of_le_of_ne (integral_nonneg fun x ↦ (hm_pos x).le) fun hzero ↦ ?_
    have hf₀_ae0 : f₀ =ᵐ[lam] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ (hm_pos x).le) hm_int).mp
        hzero.symm] with x hx using absurd hx (hm_pos x).ne'
    exact one_ne_zero (by rw [← hf₀.integral_self_eq_one, integral_congr_ae hf₀_ae0, integral_zero])
  have hm_le_one : ∫ x, m x ∂lam ≤ 1 :=
    (integral_mono hm_int hf₀.integrable_self fun _ ↦ min_le_left _ _).trans_eq
      hf₀.integral_self_eq_one
  refine ⟨-Real.log (∫ x, m x ∂lam) + 1,
    by linarith [Real.log_nonpos hm_int_pos.le hm_le_one], fun θ hθ ↦ ?_⟩
  have hneg := llrNegCGF_neg hf₀ hf₁ h_neq hθ.1 hθ.2
  obtain ⟨_, hI_eq⟩ := integral_exp_theta_pos_and_eq hf₀ hf₁ hθ.1 hθ.2
  have hm_le_I : ∫ x, m x ∂lam ≤ ∫ x, f₀ x ^ θ * f₁ x ^ (1 - θ) ∂lam :=
    integral_mono hm_int (integrable_rpow_prod_lam hf₀ hf₁ hθ.1.le hθ.2.le) fun x ↦ by
      rw [show m x = m x ^ θ * m x ^ (1 - θ) by
        rw [← Real.rpow_add (hm_pos x)]; ring_nf; rw [Real.rpow_one]]
      exact mul_le_mul (Real.rpow_le_rpow (hm_pos x).le (min_le_left _ _) hθ.1.le)
        (Real.rpow_le_rpow (hm_pos x).le (min_le_right _ _) (sub_nonneg.mpr hθ.2.le))
        (Real.rpow_nonneg (hm_pos x).le (1 - θ)) (Real.rpow_nonneg (hf₀.nonneg x) θ)
  have hlog_mono : Real.log (∫ x, m x ∂lam) ≤ llrNegCGF lam f₀ f₁ θ := by
    rw [llrNegCGF_def, hI_eq]; exact Real.log_le_log hm_int_pos hm_le_I
  rw [abs_of_neg hneg]; linarith
end CumulantGF

/-! ### Section 4: Weighted Likelihood-Ratio Supermartingales -/

section WeightedLR
variable {𝓧 : Type*}

/-- Time-weighted likelihood-ratio sequence `(j + k)^{-r} ∏_{i=j}^{j+k} (f₁(X_i) / f₀(X_i))`. -/
noncomputable def weightedLRProcess (f₀ f₁ : 𝓧 → ℝ) (r : ℝ) (j k : ℕ) (ω : ℕ → 𝓧) : ℝ :=
  (1 / ((j + k : ℕ) : ℝ) ^ r) * ∏ i ∈ Finset.Icc j (j + k), lrRatio f₀ f₁ (ω i)
theorem weightedLRProcess_def (f₀ f₁ : 𝓧 → ℝ) (r : ℝ) (j k : ℕ) (ω : ℕ → 𝓧) :
    weightedLRProcess f₀ f₁ r j k ω =
      (1 / ((j + k : ℕ) : ℝ) ^ r) * ∏ i ∈ Finset.Icc j (j + k), lrRatio f₀ f₁ (ω i) := by rfl
@[simp, grind =] theorem weightedLRProcess_zero (f₀ f₁ : 𝓧 → ℝ) (r : ℝ) (j : ℕ) (ω : ℕ → 𝓧) :
    weightedLRProcess f₀ f₁ r j 0 ω = (1 / (j : ℝ) ^ r) * lrRatio f₀ f₁ (ω j) := by
  simp [weightedLRProcess]

/-- `-1`-prepended weighted likelihood-ratio process (`1 / j^r` at `0`, `W_{j, k}` at `k + 1`). -/
noncomputable def prependedWeightedLRProcess (f₀ f₁ : 𝓧 → ℝ) (r : ℝ) (j : ℕ) : ℕ → (ℕ → 𝓧) → ℝ
  | 0 => fun _ ↦ 1 / (j : ℝ) ^ r | k + 1 => weightedLRProcess f₀ f₁ r j k
@[simp, grind =] theorem prependedWeightedLRProcess_zero (f₀ f₁ : 𝓧 → ℝ) (r : ℝ) (j : ℕ)
    (ω : ℕ → 𝓧) : prependedWeightedLRProcess f₀ f₁ r j 0 ω = 1 / (j : ℝ) ^ r := by rfl
@[simp, grind =] theorem prependedWeightedLRProcess_succ (f₀ f₁ : 𝓧 → ℝ) (r : ℝ) (j k : ℕ)
    (ω : ℕ → 𝓧) :
    prependedWeightedLRProcess f₀ f₁ r j (k + 1) ω = weightedLRProcess f₀ f₁ r j k ω := by rfl
end WeightedLR

/-- The window filtration `ℱ_k = σ(X_j, …, X_{j+k})` generated by `Finset.Icc j (j + k)`. -/
def windowFiltration (𝓧 : Type*) [MeasurableSpace 𝓧] (j : ℕ) :
    Filtration ℕ (MeasurableSpace.pi (m := fun _ : ℕ ↦ ‹MeasurableSpace 𝓧›)) where
  seq k := Filtration.piFinset (Finset.Icc j (j + k))
  mono' _ _ hle :=
    Filtration.piFinset.mono (Finset.Icc_subset_Icc_right (Nat.add_le_add_left hle j))
  le' k := Filtration.piFinset.le (Finset.Icc j (j + k))
theorem windowFiltration_def (𝓧 : Type*) [MeasurableSpace 𝓧] (j k : ℕ) :
    windowFiltration 𝓧 j k = Filtration.piFinset (Finset.Icc j (j + k)) := by rfl

/-- The `-1`-shifted window filtration with `⊥` at `0` and `σ(X_j, …, X_{j+k})` at `k + 1`. -/
def shiftedWindowFiltration (𝓧 : Type*) [MeasurableSpace 𝓧] (j : ℕ) :
    Filtration ℕ (MeasurableSpace.pi (m := fun _ : ℕ ↦ ‹MeasurableSpace 𝓧›)) where
  seq | 0 => ⊥ | k + 1 => Filtration.piFinset (Finset.Icc j (j + k))
  mono' := by
    rintro (_ | k₁) (_ | k₂) hmn; exacts [bot_le, bot_le, by omega,
      Filtration.piFinset.mono
        (Finset.Icc_subset_Icc_right (Nat.add_le_add_left (Nat.succ_le_succ_iff.mp hmn) j))]
  le' := by rintro (_ | k); exacts [bot_le, Filtration.piFinset.le (Finset.Icc j (j + k))]
@[simp, grind =] theorem shiftedWindowFiltration_zero (𝓧 : Type*) [MeasurableSpace 𝓧] (j : ℕ) :
    shiftedWindowFiltration 𝓧 j 0 = ⊥ := by rfl
@[simp, grind =] theorem shiftedWindowFiltration_succ (𝓧 : Type*) [MeasurableSpace 𝓧] (j k : ℕ) :
    shiftedWindowFiltration 𝓧 j (k + 1) = windowFiltration 𝓧 j k := by rfl

section SupermartingaleAndBounds
variable {𝓧 : Type*} [MeasurableSpace 𝓧] {lam : Measure 𝓧} {f₀ f₁ : 𝓧 → ℝ}

theorem weightedLRProcess_nonneg (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    (r : ℝ) (j k : ℕ) (ω : ℕ → 𝓧) : 0 ≤ weightedLRProcess f₀ f₁ r j k ω :=
  mul_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) r))
    (Finset.prod_nonneg fun i _ ↦ lrRatio_nonneg hf₀ hf₁ (ω i))
private lemma stronglyAdapted_weightedLRProcess
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) (r : ℝ) (j : ℕ) :
    StronglyAdapted (windowFiltration 𝓧 j) (weightedLRProcess f₀ f₁ r j) := fun k ↦
  ((@measurable_const ℝ (ℕ → 𝓧) _ (windowFiltration 𝓧 j k) _).mul
    (Finset.measurable_prod (Finset.Icc j (j + k)) fun _ hi ↦
      (measurable_lrRatio hf₀ hf₁).comp (measurable_obsCoord_piFinset hi))).stronglyMeasurable
private lemma integrable_weightedLRProcess
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) (r : ℝ) (j k : ℕ) :
    Integrable (weightedLRProcess f₀ f₁ r j k) (probInfty lam f₀) := by
  have := hf₀.isProbabilityMeasure; rw [probInfty_def]
  exact (integrable_prod_infinitePi (fun _ : ℕ ↦ densityMeasure lam f₀) (Finset.Icc j (j + k))
    (fun _ ↦ lrRatio f₀ f₁) (fun _ _ ↦ hf₀.integrable_lrRatio_densityMeasure hf₁)).const_mul _
theorem integral_weightedLRProcess_zero
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) (r : ℝ) (j : ℕ) :
    ∫ ω, weightedLRProcess f₀ f₁ r j 0 ω ∂(probInfty lam f₀) = 1 / (j : ℝ) ^ r := by
  have h0 : weightedLRProcess f₀ f₁ r j 0 =
      fun ω ↦ (1 / (j : ℝ) ^ r) * lrRatio f₀ f₁ (obsCoord j ω) := funext fun _ ↦ by simp
  rw [h0, integral_const_mul, integral_obsCoord_probInfty hf₀ j
    (hf₀.integrable_lrRatio_densityMeasure hf₁).aestronglyMeasurable,
    hf₀.integral_lrRatio_densityMeasure hf₁, mul_one]
private lemma setIntegral_weightedLRProcess_succ_le
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁) {r : ℝ} (hr : 1 < r)
    {j : ℕ} (hj : 1 ≤ j) (k : ℕ) {s : Set (ℕ → 𝓧)}
    (hs : MeasurableSet[windowFiltration 𝓧 j k] s) :
    ∫ ω in s, weightedLRProcess f₀ f₁ r j (k + 1) ω ∂(probInfty lam f₀) ≤
      ∫ ω in s, weightedLRProcess f₀ f₁ r j k ω ∂(probInfty lam f₀) := by
  have := hf₀.isProbabilityMeasure_probInfty
  have hs_pi : MeasurableSet s := (windowFiltration 𝓧 j).le k s hs
  have hjk_pos : (0 : ℝ) < ((j + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + k)
  have hjk1_pos : (0 : ℝ) < ((j + (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < j + (k + 1))
  have hratio_le : ((j + k : ℕ) : ℝ) ^ r / ((j + (k + 1) : ℕ) : ℝ) ^ r ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos hjk1_pos r)).mpr (Real.rpow_le_rpow hjk_pos.le
      (by exact_mod_cast (by omega : j + k ≤ j + (k + 1))) (by linarith))
  have hstep : ∀ ω, weightedLRProcess f₀ f₁ r j (k + 1) ω =
      (((j + k : ℕ) : ℝ) ^ r / ((j + (k + 1) : ℕ) : ℝ) ^ r) *
        (weightedLRProcess f₀ f₁ r j k ω * lrRatio f₀ f₁ (obsCoord (j + k + 1) ω)) := fun ω ↦ by
    rw [weightedLRProcess_def, weightedLRProcess_def]
    have hins : Finset.Icc j (j + (k + 1)) = insert (j + k + 1) (Finset.Icc j (j + k)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.prod_insert (by simp [Finset.mem_Icc]), obsCoord_apply]
    have hne := (Real.rpow_pos_of_pos hjk_pos r).ne'
    have hne1 := (Real.rpow_pos_of_pos hjk1_pos r).ne'; field_simp
  let U : (ℕ → 𝓧) → ℝ := s.indicator (weightedLRProcess f₀ f₁ r j k)
  let V : (ℕ → 𝓧) → ℝ := fun ω ↦ lrRatio f₀ f₁ (obsCoord (j + k + 1) ω)
  have hU_S : Measurable[Filtration.piFinset (Finset.Icc j (j + k))] U :=
    ((stronglyAdapted_weightedLRProcess hf₀ hf₁ r j k).measurable).indicator hs
  have h_indep : IndepFun U V (probInfty lam f₀) := by
    have hind_fin := (iIndepFun_obsCoord_probInfty hf₀).indepFun_finset
      (Finset.Icc j (j + k)) {j + k + 1}
      (Finset.disjoint_singleton_right.mpr (by simp [Finset.mem_Icc])) measurable_obsCoord
    rw [IndepFun_iff_Indep] at hind_fin ⊢
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind_fin ?_)
      (hU_S.comap_le.trans le_rfl)
    let π₁ : (ℕ → 𝓧) → (({j + k + 1} : Finset ℕ) → 𝓧) := fun a i ↦ obsCoord (↑i) a
    have hg : Measurable (fun h : ({j + k + 1} : Finset ℕ) → 𝓧 ↦
        lrRatio f₀ f₁ (h ⟨j + k + 1, Finset.mem_singleton_self _⟩)) :=
      (measurable_lrRatio hf₀ hf₁).comp (measurable_pi_apply _)
    exact Measurable.comap_le (hg.comp (comap_measurable π₁))
  have hV_aesm : AEStronglyMeasurable V (probInfty lam f₀) :=
    ((measurable_lrRatio hf₀ hf₁).comp (measurable_obsCoord (j + k + 1))).aestronglyMeasurable
  have hind_int : ∫ ω in s, weightedLRProcess f₀ f₁ r j (k + 1) ω ∂(probInfty lam f₀) =
      (((j + k : ℕ) : ℝ) ^ r / ((j + (k + 1) : ℕ) : ℝ) ^ r) *
        ∫ ω in s, weightedLRProcess f₀ f₁ r j k ω ∂(probInfty lam f₀) := by
    rw [← integral_indicator hs_pi, ← integral_indicator hs_pi,
      show s.indicator (weightedLRProcess f₀ f₁ r j (k + 1)) =
        fun ω ↦ (((j + k : ℕ) : ℝ) ^ r / ((j + (k + 1) : ℕ) : ℝ) ^ r) * (U ω * V ω) from
        funext fun ω ↦ by by_cases hω : ω ∈ s <;> simp [U, V, hω, hstep ω],
      integral_const_mul, h_indep.integral_fun_mul_eq_mul_integral
        (hU_S.mono (Filtration.piFinset.le _) le_rfl).aestronglyMeasurable hV_aesm,
      integral_obsCoord_probInfty hf₀ (j + k + 1)
        (hf₀.integrable_lrRatio_densityMeasure hf₁).aestronglyMeasurable,
      hf₀.integral_lrRatio_densityMeasure hf₁, mul_one]
  rw [hind_int]
  exact (mul_le_mul_of_nonneg_right hratio_le
    (setIntegral_nonneg hs_pi fun ω _ ↦ weightedLRProcess_nonneg hf₀ hf₁ r j k ω)).trans_eq
    (one_mul _)

/-- For `1 < r` and `1 ≤ j`, `weightedLRProcess f₀ f₁ r j` is a supermartingale under `ℙ_∞`. -/
theorem supermartingale_weightedLRProcess
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    {r : ℝ} (hr : 1 < r) {j : ℕ} (hj : 1 ≤ j) :
    Supermartingale (weightedLRProcess f₀ f₁ r j) (windowFiltration 𝓧 j) (probInfty lam f₀) := by
  have := hf₀.isProbabilityMeasure_probInfty
  exact supermartingale_of_setIntegral_succ_le (stronglyAdapted_weightedLRProcess hf₀ hf₁ r j)
    (integrable_weightedLRProcess hf₀ hf₁ r j)
    fun k _ hs ↦ setIntegral_weightedLRProcess_succ_le hf₀ hf₁ hr hj k hs

/-- For `1 < r` and `1 ≤ j`, `prependedWeightedLRProcess` is a supermartingale under `ℙ_∞`. -/
theorem supermartingale_prependedWeightedLRProcess
    (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    {r : ℝ} (hr : 1 < r) {j : ℕ} (hj : 1 ≤ j) :
    Supermartingale (prependedWeightedLRProcess f₀ f₁ r j)
      (shiftedWindowFiltration 𝓧 j) (probInfty lam f₀) := by
  have := hf₀.isProbabilityMeasure_probInfty
  refine supermartingale_of_setIntegral_succ_le ?_ ?_ ?_
  · rintro (_ | k)
    exacts [stronglyMeasurable_const, stronglyAdapted_weightedLRProcess hf₀ hf₁ r j k]
  · rintro (_ | k); exacts [integrable_const _, integrable_weightedLRProcess hf₀ hf₁ r j k]
  · rintro (_ | k) s hs
    · rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, prependedWeightedLRProcess_succ,
          prependedWeightedLRProcess_zero, integral_const, probReal_univ, one_smul,
          integral_weightedLRProcess_zero hf₀ hf₁ r j, le_rfl]
    · exact setIntegral_weightedLRProcess_succ_le hf₀ hf₁ hr hj k hs

/-! ### Section 5: False-Alarm and Latency Upper Bounds for TVT-CuSum and TVT-SR -/

/-- Infinite-horizon anytime false-alarm bound for the TVT-CuSum test. -/
theorem tvtCusum_ever_false_alarm_le (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) {r δ_F : ℝ} (hr : 1 < r) (hδF : 0 < δ_F) :
    (probInfty lam f₀).real {ω | tvtCusumStoppingTime f₀ f₁ δ_F r ω < ⊤} ≤ δ_F := by
  have := hf₀.isProbabilityMeasure_probInfty; have hζ : 0 < zetaSeries r := zetaSeries_pos hr
  let E : ℕ → Set (ℕ → 𝓧) := fun j ↦
    {ω | ∃ k : ℕ, zetaSeries r / δ_F ≤ weightedLRProcess f₀ f₁ r (j + 1) k ω}
  have hsub : {ω | tvtCusumStoppingTime f₀ f₁ δ_F r ω < ⊤} ⊆ ⋃ j : ℕ, E j := fun ω hω ↦ by
    obtain ⟨n, hn1, hC⟩ := (hittingFromOne_lt_top_iff
      (fun m ω' ↦ tvtCusumThreshold m δ_F r ≤ cusumStat f₀ f₁ m ω') ω).mp hω
    obtain ⟨j', hj'mem, hj'le⟩ := (le_cusumStat_iff f₀ f₁ hn1 _ ω).mp hC
    obtain ⟨hj'1, hj'n⟩ := Finset.mem_Icc.mp hj'mem
    have hexp := Real.exp_le_exp.mpr hj'le
    rw [exp_tvtCusumThreshold hn1 hr hδF, exp_sum_llr hf₀ hf₁] at hexp
    refine Set.mem_iUnion.mpr ⟨j' - 1, n - j', ?_⟩
    rw [weightedLRProcess_def, show j' - 1 + 1 = j' by omega, show j' + (n - j') = n by omega]
    have hnr_pos : (0 : ℝ) < (n : ℝ) ^ r := Real.rpow_pos_of_pos (by exact_mod_cast hn1) r
    change zetaSeries r / δ_F ≤ (1 / (n : ℝ) ^ r) * ∏ i ∈ Finset.Icc j' n, lrRatio f₀ f₁ (ω i)
    rw [div_le_iff₀ hδF] at hexp ⊢
    have hmul := mul_le_mul_of_nonneg_left hexp (one_div_nonneg.mpr hnr_pos.le)
    have hcancel : (1 / (n : ℝ) ^ r) * (zetaSeries r * (n : ℝ) ^ r) = zetaSeries r := by
      field_simp [hnr_pos.ne']
    linarith
  have hville : ∀ j : ℕ, (probInfty lam f₀).real (E j) ≤
      (δ_F / zetaSeries r) * (1 / ((j + 1 : ℕ) : ℝ) ^ r) := fun j ↦ by
    have hv := (supermartingale_weightedLRProcess hf₀ hf₁ hr
      (Nat.le_add_left 1 j)).measureReal_exists_ge_le_div
      (fun k ↦ ae_of_all _ (weightedLRProcess_nonneg hf₀ hf₁ r (j + 1) k)) (div_pos hζ hδF)
    rw [integral_weightedLRProcess_zero hf₀ hf₁ r (j + 1)] at hv
    exact hv.trans_eq (by field_simp [hζ.ne', hδF.ne'])
  have hmaj_sum := (summable_zetaSeries_term hr).mul_left (δ_F / zetaSeries r)
  have hE_sum := Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hville hmaj_sum
  have hunion_enn : probInfty lam f₀ (⋃ j : ℕ, E j) ≤
      ENNReal.ofReal (∑' j : ℕ, (probInfty lam f₀).real (E j)) :=
    (measure_iUnion_le E).trans_eq <| (tsum_congr fun _ ↦ by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]).trans
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hE_sum).symm
  refine (measureReal_mono hsub).trans ((?_ : _ ≤ ∑' j, (probInfty lam f₀).real (E j)).trans
    ((hE_sum.tsum_le_tsum hville hmaj_sum).trans_eq ?_))
  · rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hunion_enn).trans_eq
      (ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg))
  · rw [tsum_mul_left, ← zetaSeries_def, div_mul_cancel₀ _ hζ.ne']

/-- Finite-horizon false-alarm probability upper bound for the TVT-CuSum test. -/
theorem tvtCusum_false_alarm_le (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    {r δ_F : ℝ} (hr : 1 < r) (hδF : 0 < δ_F) (T : ℕ) :
    (probInfty lam f₀).real {ω | tvtCusumStoppingTime f₀ f₁ δ_F r ω ≤ (T : WithTop ℕ)} ≤ δ_F := by
  have := hf₀.isProbabilityMeasure_probInfty
  exact (measureReal_mono fun _ hω ↦ lt_of_le_of_lt hω (WithTop.coe_lt_top T)).trans
    (tvtCusum_ever_false_alarm_le hf₀ hf₁ hr hδF)

/-- Finite-horizon false-alarm probability upper bound for the TVT-SR test. -/
theorem tvtSr_false_alarm_le (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    {r δ_F : ℝ} (hr : 1 < r) (hδF : 0 < δ_F) (T : ℕ) :
    (probInfty lam f₀).real {ω | tvtSrStoppingTime f₀ f₁ δ_F r ω ≤ (T : WithTop ℕ)} ≤ δ_F := by
  have := hf₀.isProbabilityMeasure_probInfty
  exact (measureReal_mono fun ω hω ↦
    (tvtCusumStoppingTime_le_tvtSrStoppingTime hf₀ hf₁ δ_F r ω).trans hω).trans
    (tvtCusum_false_alarm_le hf₀ hf₁ hr hδF T)
private lemma chernoff_postChange_sum_llr_lt_le (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) (ν : ℕ) {d : ℕ} (hd : 1 ≤ d) (β : ℝ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (probChange lam f₀ f₁ ν).real {ω | ∑ i ∈ Finset.Icc ν (ν + d - 1), llr f₀ f₁ (ω i) < β} ≤
      Real.exp (θ * β + (d : ℝ) * llrNegCGF lam f₀ f₁ θ) := by
  have := hf₀.isProbabilityMeasure_probChange hf₁ ν
  have hprob_coord : ∀ k : ℕ,
      IsProbabilityMeasure (if k < ν then densityMeasure lam f₀ else densityMeasure lam f₁) :=
    fun k ↦ by split_ifs; exacts [hf₀.isProbabilityMeasure, hf₁.isProbabilityMeasure]
  let S := Finset.Icc ν (ν + d - 1)
  let g : 𝓧 → ℝ := fun x ↦ Real.exp (θ * Real.log (f₀ x / f₁ x))
  let Y : (ℕ → 𝓧) → ℝ := fun ω ↦ ∏ i ∈ S, g (ω i)
  have hg_meas : Measurable g := (((hf₀.measurable.div hf₁.measurable).log).const_mul θ).exp
  have hg_int := integrable_exp_mul_log_lrRatio_inv hf₀ hf₁ hθ0 hθ1
  have hY_meas : Measurable Y :=
    Finset.measurable_prod S fun i _ ↦ hg_meas.comp (measurable_pi_apply i)
  have hY_int : Integrable Y (probChange lam f₀ f₁ ν) := by
    rw [probChange_def]; refine integrable_prod_infinitePi _ S (fun _ ↦ g) fun i hi ↦ ?_
    rw [ite_eq_right (not_lt.mpr (Finset.mem_Icc.mp hi).1)]; exact hg_int
  obtain ⟨hI_pos, _⟩ := integral_exp_theta_pos_and_eq hf₀ hf₁ hθ0 hθ1
  have hY_expect : ∫ ω, Y ω ∂(probChange lam f₀ f₁ ν) =
      Real.exp ((d : ℝ) * llrNegCGF lam f₀ f₁ θ) := by
    rw [probChange_def, integral_prod_infinitePi]
    · have hprod : (∏ i ∈ S, ∫ x, g x ∂(if i < ν then densityMeasure lam f₀
          else densityMeasure lam f₁)) = ∏ _i ∈ S, Real.exp (llrNegCGF lam f₀ f₁ θ) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [ite_eq_right (not_lt.mpr (Finset.mem_Icc.mp hi).1), llrNegCGF_def,
            Real.exp_log hI_pos]
      have hcard : S.card = d := by simp only [S, Nat.card_Icc]; omega
      rw [hprod, Finset.prod_const, hcard, ← Real.exp_nat_mul]
    · intro i hi; rw [ite_eq_right (not_lt.mpr (Finset.mem_Icc.mp hi).1)]
      exact hg_int.aestronglyMeasurable
  let A : Set (ℕ → 𝓧) := {ω | Real.exp (-θ * β) ≤ Y ω}
  have hsub : {ω | ∑ i ∈ S, llr f₀ f₁ (ω i) < β} ⊆ A := fun ω hω ↦ by
    change Real.exp (-θ * β) ≤ ∏ i ∈ S, Real.exp (θ * Real.log (f₀ (ω i) / f₁ (ω i)))
    rw [← Real.exp_sum, Real.exp_le_exp]
    have hsum_eq :
        ∑ i ∈ S, θ * Real.log (f₀ (ω i) / f₁ (ω i)) = -θ * ∑ i ∈ S, llr f₀ f₁ (ω i) := by
      rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [llr_apply, ← inv_div (f₁ (ω i)) (f₀ (ω i)), Real.log_inv, mul_neg]
    rw [hsum_eq]; have hlt : ∑ i ∈ S, llr f₀ f₁ (ω i) < β := hω; nlinarith
  have hY_nn : ∀ᵐ ω ∂(probChange lam f₀ f₁ ν), 0 ≤ Y ω :=
    ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hmarkov : (probChange lam f₀ f₁ ν).real A * Real.exp (-θ * β) ≤
      Real.exp ((d : ℝ) * llrNegCGF lam f₀ f₁ θ) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact ((setIntegral_mono_on (integrable_const _).integrableOn hY_int.integrableOn
      (measurableSet_le measurable_const hY_meas) fun _ hω ↦ hω).trans
      (setIntegral_le_integral hY_int hY_nn)).trans_eq hY_expect
  exact (measureReal_mono hsub).trans (((le_div_iff₀ (Real.exp_pos _)).mpr hmarkov).trans_eq
    (by rw [← Real.exp_sub]; ring_nf))
private lemma latency_le_ceil_sInf_of_chernoff (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) (h_neq : ¬ (f₁ =ᵐ[lam] f₀)) {T : ℕ} (hT : 1 ≤ T)
    {δ_D : ℝ} (hδD0 : 0 < δ_D) (hδD1 : δ_D < 1) {τ : (ℕ → 𝓧) → WithTop ℕ} {β : ℝ} (hβ : 0 < β)
    (h_tail : ∀ d ν : ℕ, 1 ≤ d → 1 ≤ ν → ν + d ≤ T → ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      (probChange lam f₀ f₁ ν).real {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω} ≤
        Real.exp (θ * β + (d : ℝ) * llrNegCGF lam f₀ f₁ θ)) :
    latency (probChange lam f₀ f₁) τ T 0 δ_D ≤ Nat.ceil (sInf ((fun θ : ℝ ↦
      (Real.log (1 / δ_D) + θ * β) / |llrNegCGF lam f₀ f₁ θ|) '' Set.Ioo (0 : ℝ) 1)) := by
  let g : ℝ → ℝ := fun θ ↦ (Real.log (1 / δ_D) + θ * β) / |llrNegCGF lam f₀ f₁ θ|
  let B : ℝ := sInf (g '' Set.Ioo (0 : ℝ) 1); let d : ℕ := Nat.ceil B
  change latency (probChange lam f₀ f₁) τ T 0 δ_D ≤ d
  by_cases hdT : d ≤ T
  · refine latency_le_of_mem_admissibleDelays ?_
    obtain ⟨M, hM_pos, hM_bound⟩ := exists_pos_abs_llrNegCGF_le hf₀ hf₁ h_neq
    have hlogD_pos : 0 < Real.log (1 / δ_D) := Real.log_pos ((one_lt_div hδD0).mpr hδD1)
    have h_ne : (g '' Set.Ioo (0 : ℝ) 1).Nonempty :=
      ⟨g (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    have h_lb : ∀ y ∈ g '' Set.Ioo (0 : ℝ) 1, Real.log (1 / δ_D) / M ≤ y := by
      rintro _ ⟨θ, hθ, rfl⟩
      have habs_pos : 0 < |llrNegCGF lam f₀ f₁ θ| :=
        abs_pos.mpr (llrNegCGF_neg hf₀ hf₁ h_neq hθ.1 hθ.2).ne
      exact (div_le_div_of_nonneg_left hlogD_pos.le habs_pos (hM_bound θ hθ)).trans
        (div_le_div_of_nonneg_right (by linarith [mul_pos hθ.1 hβ]) habs_pos.le)
    have hB_pos : 0 < B := (div_pos hlogD_pos hM_pos).trans_le (le_csInf h_ne h_lb)
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hB_pos).ne'
    refine ⟨hd1, hdT, fun ν hν1 hνdT ↦ ?_⟩
    by_contra! hp_gt
    set p := (probChange lam f₀ f₁ ν).real {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω}
    have hp_pos : 0 < p := hδD0.trans hp_gt
    have hlog_lt : Real.log δ_D < Real.log p := Real.log_lt_log hδD0 hp_gt
    let ε : ℝ := (Real.log p - Real.log δ_D) / (2 * M)
    have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
    obtain ⟨_, ⟨θ, hθ, rfl⟩, hθ_lt⟩ :=
      (csInf_lt_iff ⟨Real.log (1 / δ_D) / M, h_lb⟩ h_ne).mp (lt_add_of_pos_right B hε_pos)
    have hneg := llrNegCGF_neg hf₀ hf₁ h_neq hθ.1 hθ.2
    have habs_pos : 0 < |llrNegCGF lam f₀ f₁ θ| := abs_pos.mpr hneg.ne
    have hmul := (div_lt_iff₀ habs_pos).mp (hθ_lt.trans_le (add_le_add_left (Nat.le_ceil B) ε))
    have hεM : ε * |llrNegCGF lam f₀ f₁ θ| ≤ (Real.log p - Real.log δ_D) / 2 :=
      (mul_le_mul_of_nonneg_left (hM_bound θ hθ) hε_pos.le).trans_eq
        (by dsimp only [ε]; field_simp [hM_pos.ne'])
    have hlog_inv : Real.log (1 / δ_D) = -Real.log δ_D := by rw [one_div, Real.log_inv]
    have hmul_exp : ((d : ℝ) + ε) * |llrNegCGF lam f₀ f₁ θ| =
        -(d : ℝ) * llrNegCGF lam f₀ f₁ θ + ε * |llrNegCGF lam f₀ f₁ θ| := by
      rw [add_mul, abs_of_neg hneg]; ring
    exact lt_irrefl p ((h_tail d ν hd1 (by omega) hνdT θ hθ).trans_lt
      ((Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log hp_pos)))
  · exact (latency_le_horizon hT).trans (Nat.le_of_not_ge hdT)

/-- Finite-horizon latency upper bound for the TVT-CuSum test (`Nat.ceil` of CGF infimum). -/
theorem tvtCusum_latency_le (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    (h_neq : ¬ (f₁ =ᵐ[lam] f₀)) {T : ℕ} (hT : 1 ≤ T) {r δ_F δ_D : ℝ}
    (hr : 1 < r) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) (hδD0 : 0 < δ_D) (hδD1 : δ_D < 1) :
    latency (probChange lam f₀ f₁) (tvtCusumStoppingTime f₀ f₁ δ_F r) T 0 δ_D ≤
      Nat.ceil (sInf ((fun θ : ℝ ↦ (Real.log (1 / δ_D) + θ * tvtCusumThreshold T δ_F r) /
        |llrNegCGF lam f₀ f₁ θ|) '' Set.Ioo (0 : ℝ) 1)) := by
  refine latency_le_ceil_sInf_of_chernoff hf₀ hf₁ h_neq hT hδD0 hδD1
    (tvtCusumThreshold_pos hT hr hδF0 hδF1) fun d ν hd1 hν1 hνdT θ hθ ↦ ?_
  have := hf₀.isProbabilityMeasure_probChange hf₁ ν
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (chernoff_postChange_sum_llr_lt_le hf₀ hf₁ ν hd1 _ hθ.1 hθ.2)
  have hnot := (coe_le_hittingFromOne_iff
    (fun n ω' ↦ tvtCusumThreshold n δ_F r ≤ cusumStat f₀ f₁ n ω') (ν + d) ω).mp hω
    (ν + d - 1) (by omega) (by omega)
  exact (sum_llr_le_cusumStat f₀ f₁ hν1 (by omega) ω).trans_lt
    ((lt_of_not_ge hnot).trans_le (tvtCusumThreshold_mono (by omega) (by omega) hr hδF0))

/-- Finite-horizon latency upper bound for the TVT-SR test (`Nat.ceil` of CGF infimum). -/
theorem tvtSr_latency_le (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    (h_neq : ¬ (f₁ =ᵐ[lam] f₀)) {T : ℕ} (hT : 1 ≤ T) {r δ_F δ_D : ℝ}
    (hr : 1 < r) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) (hδD0 : 0 < δ_D) (hδD1 : δ_D < 1) :
    latency (probChange lam f₀ f₁) (tvtSrStoppingTime f₀ f₁ δ_F r) T 0 δ_D ≤
      Nat.ceil (sInf ((fun θ : ℝ ↦ (Real.log (1 / δ_D) + θ * tvtSrThreshold T δ_F r) /
        |llrNegCGF lam f₀ f₁ θ|) '' Set.Ioo (0 : ℝ) 1)) := by
  refine latency_le_ceil_sInf_of_chernoff hf₀ hf₁ h_neq hT hδD0 hδD1
    (tvtSrThreshold_pos hT hr hδF0 hδF1) fun d ν hd1 hν1 hνdT θ hθ ↦ ?_
  have := hf₀.isProbabilityMeasure_probChange hf₁ ν
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (chernoff_postChange_sum_llr_lt_le hf₀ hf₁ ν hd1 _ hθ.1 hθ.2)
  let m := ν + d - 1
  have hnot := (coe_le_hittingFromOne_iff
    (fun n ω' ↦ tvtSrThreshold n δ_F r ≤ Real.log (srStat f₀ f₁ n ω')) (ν + d) ω).mp hω
    m (by omega) (by omega)
  have hsum_le : ∑ i ∈ Finset.Icc ν m, llr f₀ f₁ (ω i) ≤ Real.log (srStat f₀ f₁ m ω) := by
    rw [← Real.log_exp (∑ i ∈ Finset.Icc ν m, llr f₀ f₁ (ω i)), exp_sum_llr hf₀ hf₁]
    exact Real.log_le_log (Finset.prod_pos fun i _ ↦ lrRatio_pos hf₀ hf₁ (ω i))
      (prod_lrRatio_le_srStat hf₀ hf₁ hν1 (by omega) ω)
  exact hsum_le.trans_lt
    ((lt_of_not_ge hnot).trans_le (tvtSrThreshold_mono (by omega) (by omega) hr hδF0))

/-! ### Section 6: Asymptotic `O(log T)` Latency Scaling under Polynomial Error Levels -/

private lemma ceil_sInf_le_at_half {δ_D β : ℝ} (hδD0 : 0 < δ_D) (hδD1 : δ_D < 1) (hβ : 0 < β) :
    ((Nat.ceil (sInf ((fun θ : ℝ ↦
      (Real.log (1 / δ_D) + θ * β) / |llrNegCGF lam f₀ f₁ θ|) '' Set.Ioo (0 : ℝ) 1)) : ℕ) : ℝ) ≤
      (Real.log (1 / δ_D) + (1 / 2 : ℝ) * β) / |llrNegCGF lam f₀ f₁ (1 / 2)| + 1 := by
  let g : ℝ → ℝ := fun θ ↦ (Real.log (1 / δ_D) + θ * β) / |llrNegCGF lam f₀ f₁ θ|
  have hlogD_pos : 0 < Real.log (1 / δ_D) := Real.log_pos ((one_lt_div hδD0).mpr hδD1)
  have h_nn : ∀ y ∈ g '' Set.Ioo (0 : ℝ) 1, 0 ≤ y := by
    rintro _ ⟨θ, hθ, rfl⟩; exact div_nonneg (by linarith [mul_pos hθ.1 hβ]) (abs_nonneg _)
  have h_ne : (g '' Set.Ioo (0 : ℝ) 1).Nonempty :=
    ⟨g (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hB_nn := le_csInf h_ne h_nn
  have hB_le : sInf (g '' Set.Ioo (0 : ℝ) 1) ≤ g (1 / 2) :=
    csInf_le ⟨0, h_nn⟩ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  linarith [(Nat.ceil_lt_add_one hB_nn).le]
private lemma isBigO_log_of_eventually_affine {u : ℕ → ℝ} {A₀ B₀ : ℝ}
    (hu_nn : ∀ᶠ T : ℕ in atTop, 0 ≤ u T) (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀)
    (hub : ∀ᶠ T : ℕ in atTop, u T ≤ A₀ + B₀ * Real.log (T : ℝ)) :
    u =O[atTop] (fun T : ℕ ↦ Real.log (T : ℝ)) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine IsBigO.of_bound (A₀ / Real.log (2 : ℝ) + B₀) ?_
  filter_upwards [eventually_ge_atTop 2, hu_nn, hub] with T hT2 hu0 hle
  have hlogT_ge : Real.log (2 : ℝ) ≤ Real.log (T : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hT2)
  have hA_bound : A₀ ≤ (A₀ / Real.log (2 : ℝ)) * Real.log (T : ℝ) :=
    (div_mul_cancel₀ A₀ hlog2_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hlogT_ge (div_nonneg hA₀ hlog2_pos.le))
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨(neg_nonpos.mpr (mul_nonneg (add_nonneg (div_nonneg hA₀ hlog2_pos.le) hB₀)
    (norm_nonneg _))).trans hu0, ?_⟩
  rw [Real.norm_of_nonneg (hlog2_pos.le.trans hlogT_ge)]; linarith
private lemma log_div_rpow_le {x a c s δ : ℝ} (hx : 0 < x) (ha : 0 < a) (hc : 0 < c)
    (hδ : c * x ^ (-s) ≤ δ) (r₀ : ℝ) :
    Real.log (a * x ^ r₀ / δ) ≤ |Real.log (a / c)| + (r₀ + s) * Real.log x := by
  have hcx_pos : 0 < c * x ^ (-s) := mul_pos hc (Real.rpow_pos_of_pos hx (-s))
  have hnum_pos : 0 < a * x ^ r₀ := mul_pos ha (Real.rpow_pos_of_pos hx r₀)
  have hdiv : a * x ^ r₀ / δ ≤ (a / c) * x ^ (r₀ + s) :=
    (div_le_div_of_nonneg_left hnum_pos.le hcx_pos hδ).trans_eq <| by
      rw [Real.rpow_add hx r₀ s, Real.rpow_neg hx.le]
      have hxs := (Real.rpow_pos_of_pos hx s).ne'; field_simp [hc.ne', hxs]
  exact (Real.log_le_log (div_pos hnum_pos (hcx_pos.trans_le hδ)) hdiv).trans
    (by rw [Real.log_mul (div_pos ha hc).ne' (Real.rpow_pos_of_pos hx (r₀ + s)).ne',
          Real.log_rpow hx (r₀ + s)]; linarith [le_abs_self (Real.log (a / c))])

/-- Under polynomially decaying error levels, the TVT-SR latency scales as `O(log T)`. -/
theorem tvtSr_latency_isBigO_log_of_poly (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) (h_neq : ¬ (f₁ =ᵐ[lam] f₀)) {r p q c_F c_D : ℝ}
    (hr : 1 < r) (hp : 0 < p) (hq : 0 < q) (hcF : 0 < c_F) (hcD : 0 < c_D) {δ_F δ_D : ℕ → ℝ}
    (hδF : ∀ᶠ T : ℕ in atTop, c_F * (T : ℝ) ^ (-p) ≤ δ_F T ∧ δ_F T < 1)
    (hδD : ∀ᶠ T : ℕ in atTop, c_D * (T : ℝ) ^ (-q) ≤ δ_D T ∧ δ_D T < 1) :
    (fun T : ℕ ↦ ((latency (probChange lam f₀ f₁)
        (tvtSrStoppingTime f₀ f₁ (δ_F T) r) T 0 (δ_D T) : ℕ) : ℝ))
      =O[atTop] (fun T : ℕ ↦ Real.log (T : ℝ)) := by
  let L : ℝ := |llrNegCGF lam f₀ f₁ (1 / 2)|
  have hL_pos : 0 < L := abs_pos.mpr (llrNegCGF_neg hf₀ hf₁ h_neq (by norm_num) (by norm_num)).ne
  refine isBigO_log_of_eventually_affine
    (A₀ := (|Real.log (1 / c_D)| + (1 / 2 : ℝ) * |Real.log (zetaSeries r / c_F)|) / L + 1)
    (B₀ := (q + (1 / 2 : ℝ) * (r + p + 1)) / L)
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) (by positivity)
    (div_nonneg (by linarith) hL_pos.le) ?_
  filter_upwards [eventually_ge_atTop 1, hδF, hδD] with T hT1 ⟨hδF_lo, hδF_hi⟩ ⟨hδD_lo, hδD_hi⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hδF_pos : 0 < δ_F T := (mul_pos hcF (Real.rpow_pos_of_pos hT_pos (-p))).trans_le hδF_lo
  have hδD_pos : 0 < δ_D T := (mul_pos hcD (Real.rpow_pos_of_pos hT_pos (-q))).trans_le hδD_lo
  have hlat := (Nat.cast_le.mpr
    (tvtSr_latency_le hf₀ hf₁ h_neq hT1 hr hδF_pos hδF_hi hδD_pos hδD_hi)).trans
    (ceil_sInf_le_at_half (lam := lam) (f₀ := f₀) (f₁ := f₁) hδD_pos hδD_hi
      (tvtSrThreshold_pos hT1 hr hδF_pos hδF_hi))
  have h1 : Real.log (1 / δ_D T) ≤ |Real.log (1 / c_D)| + q * Real.log (T : ℝ) := by
    simpa [Real.rpow_zero, mul_one, zero_add] using
      log_div_rpow_le hT_pos zero_lt_one hcD hδD_lo 0
  have h2 : tvtCusumThreshold T (δ_F T) r ≤
      |Real.log (zetaSeries r / c_F)| + (r + p) * Real.log (T : ℝ) :=
    log_div_rpow_le hT_pos (zetaSeries_pos hr) hcF hδF_lo r
  rw [tvtSrThreshold_def] at hlat
  have hnum : Real.log (1 / δ_D T) +
      (1 / 2 : ℝ) * (tvtCusumThreshold T (δ_F T) r + Real.log (T : ℝ)) ≤
      (|Real.log (1 / c_D)| + (1 / 2 : ℝ) * |Real.log (zetaSeries r / c_F)|) +
        (q + (1 / 2 : ℝ) * (r + p + 1)) * Real.log (T : ℝ) := by linarith
  exact hlat.trans ((add_le_add_left (div_le_div_of_nonneg_right hnum hL_pos.le) 1).trans_eq
    (by ring))

/-- Under polynomially decaying error levels, the TVT-CuSum latency scales as `O(log T)`. -/
theorem tvtCusum_latency_isBigO_log_of_poly (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) (h_neq : ¬ (f₁ =ᵐ[lam] f₀)) {r p q c_F c_D : ℝ}
    (hr : 1 < r) (hp : 0 < p) (hq : 0 < q) (hcF : 0 < c_F) (hcD : 0 < c_D) {δ_F δ_D : ℕ → ℝ}
    (hδF : ∀ᶠ T : ℕ in atTop, c_F * (T : ℝ) ^ (-p) ≤ δ_F T ∧ δ_F T < 1)
    (hδD : ∀ᶠ T : ℕ in atTop, c_D * (T : ℝ) ^ (-q) ≤ δ_D T ∧ δ_D T < 1) :
    (fun T : ℕ ↦ ((latency (probChange lam f₀ f₁)
        (tvtCusumStoppingTime f₀ f₁ (δ_F T) r) T 0 (δ_D T) : ℕ) : ℝ))
      =O[atTop] (fun T : ℕ ↦ Real.log (T : ℝ)) := by
  refine (IsBigO.of_bound 1 ?_).trans
    (tvtSr_latency_isBigO_log_of_poly hf₀ hf₁ h_neq hr hp hq hcF hcD hδF hδD)
  filter_upwards [eventually_ge_atTop 1] with T hT1
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  let d := latency (probChange lam f₀ f₁) (tvtSrStoppingTime f₀ f₁ (δ_F T) r) T 0 (δ_D T)
  obtain ⟨hd1, hdT, htail⟩ := latency_mem_admissibleDelays (P := probChange lam f₀ f₁)
    (τ := tvtSrStoppingTime f₀ f₁ (δ_F T) r) (m := 0) (δ_D := δ_D T) hT1
  refine Nat.cast_le.mpr (latency_le_of_mem_admissibleDelays ⟨hd1, hdT, fun ν hν1 hνd ↦ ?_⟩)
  have := hf₀.isProbabilityMeasure_probChange hf₁ ν
  have hsub : {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ tvtCusumStoppingTime f₀ f₁ (δ_F T) r ω} ⊆
      {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ tvtSrStoppingTime f₀ f₁ (δ_F T) r ω} := fun ω hω ↦
    le_trans hω (tvtCusumStoppingTime_le_tvtSrStoppingTime hf₀ hf₁ (δ_F T) r ω)
  exact (measureReal_mono (μ := probChange lam f₀ f₁ ν) hsub).trans (htail ν hν1 hνd)
end SupermartingaleAndBounds

end Papers.arxiv_2511_12803
