module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, Evgeny Belyaev, Peter
   Trifonov, "Distributed Video Coding Based on Polar Codes", arXiv:2301.07566 (v1),
   https://arxiv.org/abs/2301.07566v1, DOI: https://doi.org/10.1109/LCOMM.2023.3237285. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07566.PolarRateCompatible
public import Papers.arxiv_2301_07566.PolarRecursion

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reliability Sequences, Algorithm 1 (`GetReliabilitySequence`), and Subchannel Crossing Analysis

Formalization of Section IV Algorithm 1 (`GetReliabilitySequence`), existence of execution traces,
step-parameter and non-crossing global ordering theorems, and an end-to-end Binary Erasure Channel
(BEC) subchannel-crossing counterexample on `polarSubchannelBhattacharyya` for Grigorii Trofimiuk,
Evgeny Belyaev, and Peter Trifonov, *Distributed Video Coding Based on Polar Codes*
(`arXiv:2301.07566v1`). All results are proved under standard Lean axioms.

## Main declarations

* **Section IV — Algorithm 1**:
  `ReliabilityAlgTrace`, `ReliabilityAlgTrace.F_mono`, `ReliabilityAlgTrace.R_mem_F_succ`,
  `ReliabilityAlgTrace.R_mem_F_of_lt`, `ReliabilityAlgTrace.injective_R`,
  `ReliabilityAlgTrace.bijective_R`, `ReliabilityAlgTrace.card_F`,
  `ReliabilityAlgTrace.F_last_eq_univ`, `ReliabilityAlgTrace.R_notMem_prev_step`,
  `ReliabilityAlgTrace.step_bhattacharyya_le`, `ReliabilityAlgTrace.step_bhattacharyya_lt`,
  `ReliabilityAlgTrace.sigma_antitone_of_zero_tol`,
  `ReliabilityAlgTrace.IsNonCrossingSubchannelFamily`,
  `ReliabilityAlgTrace.global_bhattacharyya_lt_of_nonCrossing`,
  `ReliabilityAlgTrace.shortenedPolar_properties`, `exists_reliabilityAlgTrace`.
* **Section IV — Degradation-Ordered BEC Family and Subchannel Crossing Analysis**:
  `becErasureParam`, `becDegradedFamily`, `isChannelDegraded_becDegradedFamily_iff`,
  `polarSubchannelBhattacharyya_becDegradedFamily`,
  `continuous_polarSubchannelBhattacharyya_becDegradedFamily`,
  `strictMonoOn_polarSubchannelBhattacharyya_becDegradedFamily`,
  `exists_reliabilityAlgTrace_becDegradedFamily`,
  `exists_bec_one_reliabilityAlgTrace_and_global_order`,
  `becDegradedFamily_two_strict_order`,
  `isNonCrossingSubchannelFamily_becDegradedFamily_one`,
  `isNonCrossingSubchannelFamily_becDegradedFamily_two`,
  `exists_bec_two_trace_nonCrossing_global_order`,
  `exists_bec_two_zero_tol_trace_sigma_antitone`, `not_exists_injective_strict_order_of_crossing`,
  `becDegradedFamily_five_crossing_counterexample`,
  `becDegradedFamily_five_not_global_order_of_trace`.

## Source correspondence

* `polardvc.tex` (Section IV, Algorithm 1,
  Line 4 `\label{lZOpt}`, lines 70–98): `ReliabilityAlgTrace`, `exists_reliabilityAlgTrace`,
  `ReliabilityAlgTrace.step_bhattacharyya_le`, `ReliabilityAlgTrace.step_bhattacharyya_lt`,
  `ReliabilityAlgTrace.sigma_antitone_of_zero_tol`,
  `ReliabilityAlgTrace.global_bhattacharyya_lt_of_nonCrossing`, `becDegradedFamily`,
  `isChannelDegraded_becDegradedFamily_iff`, `exists_bec_one_reliabilityAlgTrace_and_global_order`,
  `becDegradedFamily_five_crossing_counterexample`,
  `becDegradedFamily_five_not_global_order_of_trace`.

## Formalization notes

In Section IV (`polardvc.tex`, lines 96–97), following Algorithm 1, the text
states: "Lemma 1 ensures that $\mathcal{Z}_{\mathcal{R}_{i+1}}^{(\sigma)} <
\mathcal{Z}_{\mathcal{R}_i}^{(\sigma)}$ for any fixed $\sigma > 0$ and $i \in [n]$." Because
Algorithm 1 selects $\mathcal{R}_{r+1}$ and $\mathcal{R}_r$ at different step parameters
$\sigma_{n-2-r}$ and $\sigma_{n-1-r}$, Lemma 1 guarantees that each individual curve
$\sigma \mapsto \mathcal{Z}_j^{(\sigma)}$ is non-decreasing and that
$\mathcal{Z}_{\mathcal{R}_{r+1}}^{(\sigma_{n-2-r})} \le
\mathcal{Z}_{\mathcal{R}_r}^{(\sigma_{n-2-r})}$ at the step parameter $\sigma_{n-2-r}$
(`ReliabilityAlgTrace.step_bhattacharyya_le`), as well as $\sigma_{n-1-r} \le \sigma_{n-2-r}$ when
$\epsilon = 0$ (`ReliabilityAlgTrace.sigma_antitone_of_zero_tol`). However, simultaneous ordering
for every fixed $\sigma > 0$ requires that the subchannel Bhattacharyya curves do not cross
(`ReliabilityAlgTrace.global_bhattacharyya_lt_of_nonCrossing`). As shown in
`becDegradedFamily_five_crossing_counterexample` and
`becDegradedFamily_five_not_global_order_of_trace`, for the degradation-ordered family of canonical
Binary Erasure Channels `becDegradedFamily σ` ($\sigma \ge 0$) at polarization depth $m = 5$
($N = 32$), the actual synthetic bit subchannels $j_1 = 15$ ($01111_2$) and $j_2 = 28$ ($11100_2$)
satisfy $Z(W(\frac{1}{4})_5^{(15)}) < Z(W(\frac{1}{4})_5^{(28)})$ at $\sigma = 1/4$ but
$Z(W(4)_5^{(28)}) < Z(W(4)_5^{(15)})$ at $\sigma = 4$, so no injective sequence $\mathcal{R}$ can
order all subchannels simultaneously for every fixed $\sigma > 0$.
-/

public section
noncomputable section

namespace Papers.arxiv_2301_07566

open scoped BigOperators ENNReal NNReal Matrix
open Finset Function InformationTheory TauCeti

/-! ### Section IV: Algorithm 1 (`GetReliabilitySequence`) -/

/-- Execution trace of Algorithm 1 (`GetReliabilitySequence(n, T, ε)`) for a
family of subchannel Bhattacharyya curves `Z : ℝ → Fin n → ℝ` (where `Z σ j` represents
$\mathcal{Z}_j^{(\sigma)}$), target threshold `T`, and tolerance `ε`. -/
structure ReliabilityAlgTrace (n : ℕ) (Z : ℝ → Fin n → ℝ) (T ε : ℝ) where
  /-- Channel parameter $\sigma_i \ge 0$ selected at iteration $i \in [n]$ (Line 4). -/
  σ : Fin n → ℝ
  /-- Nonnegativity $\sigma_i \ge 0$ of each selected channel parameter. -/
  σ_nonneg : ∀ i : Fin n, 0 ≤ σ i
  /-- Computed reliability sequence $\mathcal{R}_0^{n-1}$. -/
  R : Fin n → Fin n
  /-- Cumulative set $\mathcal{F}_k$ of indices already placed in $\mathcal{R}$ after $k$ steps. -/
  F : Fin (n + 1) → Finset (Fin n)
  /-- Line 2 initialization: $\mathcal{F}_0 = \emptyset$. -/
  F_zero : F 0 = ∅
  /-- At step $i$, the newly selected index $j^\star = \mathcal{R}_{n - 1 - i}$ belongs to $[n]
  \setminus \mathcal{F}_i$. -/
  R_notMem : ∀ i : Fin n, R ⟨n - 1 - i.val, by omega⟩ ∉ F i.castSucc
  /-- Line 6 update: $\mathcal{F}_{i+1} = \mathcal{F}_i \cup \{\mathcal{R}_{n - 1 - i}\}$. -/
  F_succ : ∀ i : Fin n, F i.succ = insert (R ⟨n - 1 - i.val, by omega⟩) (F i.castSucc)
  /-- Line 5 optimality: $j^\star = \mathcal{R}_{n - 1 - i} \in \arg\min_{j \in [n] \setminus
  \mathcal{F}_i} \mathcal{Z}_j^{(\sigma_i)}$. -/
  R_min : ∀ (i : Fin n) (j : Fin n), j ∉ F i.castSucc →
    Z (σ i) (R ⟨n - 1 - i.val, by omega⟩) ≤ Z (σ i) j
  /-- Line 4 threshold condition: $T - \epsilon \le \min_{j \in [n] \setminus
  \mathcal{F}_i} \mathcal{Z}_j^{(\sigma_i)} \le T + \epsilon$. -/
  Z_bounds : ∀ i : Fin n, T - ε ≤ Z (σ i) (R ⟨n - 1 - i.val, by omega⟩) ∧
      Z (σ i) (R ⟨n - 1 - i.val, by omega⟩) ≤ T + ε

namespace ReliabilityAlgTrace

variable {n : ℕ} {Z : ℝ → Fin n → ℝ} {T ε : ℝ}

/-- The cumulative set sequence `trace.F` is monotone: `k₁ ≤ k₂ → trace.F k₁ ⊆ trace.F k₂`. -/
theorem F_mono (trace : ReliabilityAlgTrace n Z T ε) : Monotone trace.F :=
  Fin.monotone_iff_le_succ.mpr fun i ↦ by rw [trace.F_succ i]; exact Finset.subset_insert _ _

/-- At step `i`, `trace.R ⟨n - 1 - i.val, _⟩ ∈ trace.F i.succ`. -/
theorem R_mem_F_succ (trace : ReliabilityAlgTrace n Z T ε) (i : Fin n) :
    trace.R ⟨n - 1 - i.val, by omega⟩ ∈ trace.F i.succ := by
  rw [trace.F_succ i]; exact Finset.mem_insert_self _ _

/-- If step `i` precedes step `j` (`i < j`), then the index `trace.R ⟨n - 1 - i.val, _⟩` selected at
step `i` belongs to `trace.F j.castSucc`. -/
theorem R_mem_F_of_lt (trace : ReliabilityAlgTrace n Z T ε) {i j : Fin n} (hij : i < j) :
    trace.R ⟨n - 1 - i.val, by omega⟩ ∈ trace.F j.castSucc :=
  trace.F_mono (Fin.succ_le_castSucc_iff.mpr hij) (trace.R_mem_F_succ i)

/-- The reliability sequence `trace.R` produced by Algorithm 1 is injective. -/
theorem injective_R (trace : ReliabilityAlgTrace n Z T ε) : Function.Injective trace.R := by
  intro r₁ r₂ heq; by_contra hne
  let i₁ : Fin n := ⟨n - 1 - r₁.val, by omega⟩
  let i₂ : Fin n := ⟨n - 1 - r₂.val, by omega⟩
  have hr₁ : (⟨n - 1 - i₁.val, by omega⟩ : Fin n) = r₁ := by ext; dsimp [i₁]; omega
  have hr₂ : (⟨n - 1 - i₂.val, by omega⟩ : Fin n) = r₂ := by ext; dsimp [i₂]; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hi : i₂ < i₁ := by
      change n - 1 - r₂.val < n - 1 - r₁.val; have : r₁.val < r₂.val := hlt; omega
    have hmem := trace.R_mem_F_of_lt hi; rw [hr₂, ← heq, ← hr₁] at hmem
    exact trace.R_notMem i₁ hmem
  · have hi : i₁ < i₂ := by
      change n - 1 - r₁.val < n - 1 - r₂.val; have : r₂.val < r₁.val := hgt; omega
    have hmem := trace.R_mem_F_of_lt hi; rw [hr₁, heq, ← hr₂] at hmem
    exact trace.R_notMem i₂ hmem

/-- The reliability sequence `trace.R` produced by Algorithm 1 is a bijection on `Fin n`. -/
theorem bijective_R (trace : ReliabilityAlgTrace n Z T ε) : Function.Bijective trace.R :=
  (Fintype.bijective_iff_injective_and_card trace.R).mpr ⟨trace.injective_R, rfl⟩

/-- After `k` steps of Algorithm 1, `(trace.F k).card = k.val`. -/
@[simp, grind =] theorem card_F (trace : ReliabilityAlgTrace n Z T ε) (k : Fin (n + 1)) :
    (trace.F k).card = k.val := by
  induction k using Fin.induction with
  | zero => simp [trace.F_zero]
  | succ i ih =>
    rw [trace.F_succ i, Finset.card_insert_of_notMem (trace.R_notMem i), ih,
      Fin.val_castSucc, Fin.val_succ]

/-- Upon termination of Algorithm 1, `trace.F (Fin.last n) = Finset.univ`. -/
@[simp, grind =] theorem F_last_eq_univ (trace : ReliabilityAlgTrace n Z T ε) :
    trace.F (Fin.last n) = Finset.univ := by
  apply Finset.eq_univ_of_card; rw [trace.card_F, Fin.val_last, Fintype.card_fin]

/-- For every `r` with `r + 1 < n`, at step `i = n - 2 - r` where `trace.R ⟨r + 1, _⟩` is selected,
the index `trace.R ⟨r, _⟩` (selected at step `n - 1 - r > i`) is not yet in `trace.F`. -/
theorem R_notMem_prev_step (trace : ReliabilityAlgTrace n Z T ε) {r : ℕ} (hr : r + 1 < n) :
    trace.R ⟨r, by omega⟩ ∉ trace.F (⟨n - 2 - r, by omega⟩ : Fin n).castSucc := by
  intro hmem
  let i : Fin n := ⟨n - 2 - r, by omega⟩
  let j : Fin n := ⟨n - 1 - r, by omega⟩
  have hij : i.castSucc ≤ j.castSucc := by change n - 2 - r ≤ n - 1 - r; omega
  have hj_mem : trace.R ⟨r, by omega⟩ ∈ trace.F j.castSucc := trace.F_mono hij hmem
  have hr_eq : (⟨n - 1 - j.val, by omega⟩ : Fin n) = ⟨r, by omega⟩ := by ext; dsimp [j]; omega
  rw [← hr_eq] at hj_mem; exact trace.R_notMem j hj_mem

/-- Unconditional step-parameter Bhattacharyya ordering: for every `r` with `r + 1 < n`, at the step
parameter `σ_step = trace.σ ⟨n - 2 - r, _⟩` where `trace.R ⟨r + 1, _⟩` is selected,
`Z σ_step (trace.R ⟨r + 1, _⟩) ≤ Z σ_step (trace.R ⟨r, _⟩)`. -/
theorem step_bhattacharyya_le (trace : ReliabilityAlgTrace n Z T ε) {r : ℕ} (hr : r + 1 < n) :
    Z (trace.σ ⟨n - 2 - r, by omega⟩) (trace.R ⟨r + 1, by omega⟩) ≤
      Z (trace.σ ⟨n - 2 - r, by omega⟩) (trace.R ⟨r, by omega⟩) := by
  let i : Fin n := ⟨n - 2 - r, by omega⟩
  have hmin := trace.R_min i (trace.R ⟨r, by omega⟩) (trace.R_notMem_prev_step hr)
  have hidx : (⟨n - 1 - i.val, by omega⟩ : Fin n) = ⟨r + 1, by omega⟩ := by ext; dsimp [i]; omega
  rwa [hidx] at hmin

/-- Strict step-parameter Bhattacharyya ordering under unique step minimizers: if at step
`i = n - 2 - r` no other unselected index ties the minimum of `Z (trace.σ i)`, then
`Z (trace.σ i) (trace.R ⟨r + 1, _⟩) < Z (trace.σ i) (trace.R ⟨r, _⟩)`. -/
theorem step_bhattacharyya_lt (trace : ReliabilityAlgTrace n Z T ε) {r : ℕ} (hr : r + 1 < n)
    (huniq : ∀ j ∉ trace.F (⟨n - 2 - r, by omega⟩ : Fin n).castSucc, j ≠ trace.R ⟨r + 1, by omega⟩ →
        Z (trace.σ ⟨n - 2 - r, by omega⟩) (trace.R ⟨r + 1, by omega⟩) <
          Z (trace.σ ⟨n - 2 - r, by omega⟩) j) :
    Z (trace.σ ⟨n - 2 - r, by omega⟩) (trace.R ⟨r + 1, by omega⟩) <
      Z (trace.σ ⟨n - 2 - r, by omega⟩) (trace.R ⟨r, by omega⟩) := by
  refine huniq (trace.R ⟨r, by omega⟩) (trace.R_notMem_prev_step hr) ?_
  intro heq; have hinj := congrArg Fin.val (trace.injective_R heq); dsimp at hinj; omega

/-- Exact-threshold parameter monotonicity (`ε = 0`): when `ε = 0` and each subchannel curve
`σ ↦ Z σ j` is strictly increasing on `[0, ∞)` (by Lemma 1), the selected channel parameters satisfy
`trace.σ ⟨n - 1 - r, _⟩ ≤ trace.σ ⟨n - 2 - r, _⟩`. -/
theorem sigma_antitone_of_zero_tol (trace : ReliabilityAlgTrace n Z T 0)
    (hmono : ∀ j : Fin n, StrictMonoOn (fun σ ↦ Z σ j) (Set.Ici 0))
    {r : ℕ} (hr : r + 1 < n) : trace.σ ⟨n - 1 - r, by omega⟩ ≤ trace.σ ⟨n - 2 - r, by omega⟩ := by
  let i : Fin n := ⟨n - 2 - r, by omega⟩
  let i' : Fin n := ⟨n - 1 - r, by omega⟩
  have h1 : Z (trace.σ i) (trace.R ⟨r + 1, by omega⟩) = T := by
    have hb := trace.Z_bounds i
    have hidx : (⟨n - 1 - i.val, by omega⟩ : Fin n) = ⟨r + 1, by omega⟩ := by ext; dsimp [i]; omega
    rw [hidx, sub_zero, add_zero] at hb; exact le_antisymm hb.2 hb.1
  have h2 : Z (trace.σ i') (trace.R ⟨r, by omega⟩) = T := by
    have hb := trace.Z_bounds i'
    have hidx : (⟨n - 1 - i'.val, by omega⟩ : Fin n) = ⟨r, by omega⟩ := by ext; dsimp [i']; omega
    rw [hidx, sub_zero, add_zero] at hb; exact le_antisymm hb.2 hb.1
  have hstep : Z (trace.σ i) (trace.R ⟨r + 1, by omega⟩) ≤
      Z (trace.σ i) (trace.R ⟨r, by omega⟩) := trace.step_bhattacharyya_le hr
  have hle : Z (trace.σ i') (trace.R ⟨r, by omega⟩) ≤
      Z (trace.σ i) (trace.R ⟨r, by omega⟩) := by linarith
  by_contra hgt; push Not at hgt
  have hlt := hmono (trace.R ⟨r, by omega⟩) (trace.σ_nonneg i) (trace.σ_nonneg i') hgt
  linarith

/-- Pairwise non-crossing property for a family of subchannel Bhattacharyya curves `Z : ℝ → Fin n →
ℝ` on `(0, ∞)`: if subchannel `j₁` is strictly more reliable than `j₂` at some parameter `σ₁ ≥ 0`,
then `j₁` remains strictly more reliable than `j₂` at every parameter `σ₂ > 0`. -/
def IsNonCrossingSubchannelFamily (n : ℕ) (Z : ℝ → Fin n → ℝ) : Prop :=
  ∀ (j₁ j₂ : Fin n) {σ₁ σ₂ : ℝ}, 0 ≤ σ₁ → 0 < σ₂ → Z σ₁ j₁ < Z σ₁ j₂ → Z σ₂ j₁ < Z σ₂ j₂

/-- Definitional unfolding of `IsNonCrossingSubchannelFamily`. -/
theorem isNonCrossingSubchannelFamily_def (n : ℕ) (Z : ℝ → Fin n → ℝ) :
    IsNonCrossingSubchannelFamily n Z = (∀ (j₁ j₂ : Fin n) {σ₁ σ₂ : ℝ}, 0 ≤ σ₁ → 0 < σ₂ →
        Z σ₁ j₁ < Z σ₁ j₂ → Z σ₂ j₁ < Z σ₂ j₂) := by rfl

/-- Equivalence characterization of `IsNonCrossingSubchannelFamily`. -/
@[simp, grind =] theorem isNonCrossingSubchannelFamily_iff {n : ℕ} {Z : ℝ → Fin n → ℝ} :
    IsNonCrossingSubchannelFamily n Z ↔ ∀ (j₁ j₂ : Fin n) {σ₁ σ₂ : ℝ}, 0 ≤ σ₁ → 0 < σ₂ →
        Z σ₁ j₁ < Z σ₁ j₂ → Z σ₂ j₁ < Z σ₂ j₂ := by rfl

/-- Under pairwise non-crossing subchannel curves and unique step minimizers, the reliability
sequence `trace.R` satisfies the global fixed-$\sigma$ strict ordering
$\mathcal{Z}_{\mathcal{R}_{r+1}}^{(\sigma)} < \mathcal{Z}_{\mathcal{R}_r}^{(\sigma)}$ for every
fixed $\sigma > 0$ and every $r$ with $r + 1 < n$ (`polardvc.tex`, lines 96–97). -/
theorem global_bhattacharyya_lt_of_nonCrossing (trace : ReliabilityAlgTrace n Z T ε)
    (hnc : IsNonCrossingSubchannelFamily n Z)
    (huniq : ∀ (i : Fin n) (j : Fin n), j ∉ trace.F i.castSucc →
      j ≠ trace.R ⟨n - 1 - i.val, by omega⟩ →
        Z (trace.σ i) (trace.R ⟨n - 1 - i.val, by omega⟩) < Z (trace.σ i) j)
    {σ : ℝ} (hσ : 0 < σ) {r : ℕ} (hr : r + 1 < n) :
    Z σ (trace.R ⟨r + 1, by omega⟩) < Z σ (trace.R ⟨r, by omega⟩) := by
  let i : Fin n := ⟨n - 2 - r, by omega⟩
  have hstep : Z (trace.σ i) (trace.R ⟨r + 1, by omega⟩) <
      Z (trace.σ i) (trace.R ⟨r, by omega⟩) := by
    refine trace.step_bhattacharyya_lt hr fun j hj hne ↦ ?_
    have hidx : (⟨n - 1 - i.val, by omega⟩ : Fin n) = ⟨r + 1, by omega⟩ := by ext; dsimp [i]; omega
    have h := huniq i j hj; rw [hidx] at h; exact h hne
  exact hnc (trace.R ⟨r + 1, by omega⟩) (trace.R ⟨r, by omega⟩) (trace.σ_nonneg i) hσ hstep

/-- End-to-end link between Algorithm 1 (`ReliabilityAlgTrace`) and the nested shortened polar codes
of Section IV: for any block length $n \le 2^t$, the computed sequence `trace.R` defines a nested
chain of shortened polar codes of exact dimension $k \le n$ with fast $O(2^t \cdot t)$ full-syndrome
bitplane recovery. -/
theorem shortenedPolar_properties (trace : ReliabilityAlgTrace n Z T ε) {t : ℕ} (hn : n ≤ 2 ^ t) :
    (∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
      shortenedPolarCode t n hn (frozenSetOfReliability trace.R k₁) ≤
        shortenedPolarCode t n hn (frozenSetOfReliability trace.R k₂)) ∧
    (∀ {k : ℕ}, k ≤ n →
      Module.finrank (ZMod 2)
        (shortenedPolarCode t n hn (frozenSetOfReliability trace.R k)) = k) ∧
    (∀ b : Fin n → ZMod 2,
      (∀ i : Fin n,
        fastPolarTransform t
          (permuteSyndromeForButterfly hn trace.bijective_R
            (b ᵥ* (shortenedPolarParityCheck t n hn trace.R 0)ᵀ))
          (Fin.castLE hn i) = b i) ∧
      fastPolarTransformOps t
        (permuteSyndromeForButterfly hn trace.bijective_R
          (b ᵥ* (shortenedPolarParityCheck t n hn trace.R 0)ᵀ)) ≤ 2 ^ t * t) :=
  ⟨fun hk ↦ shortenedPolarCode_reliability_mono t n hn trace.R hk,
   fun hk ↦ finrank_shortenedPolarCode_reliability t n hn trace.injective_R hk,
   fun b ↦ recover_bitplane_via_fastPolarTransform t n hn trace.bijective_R b⟩

end ReliabilityAlgTrace

/-! ### Existence of Algorithm 1 Execution Traces via the Intermediate Value Theorem -/

private lemma continuousOn_finset_inf' {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {f : α → ℝ → ℝ} {D : Set ℝ} (hf : ∀ a ∈ s, ContinuousOn (f a) D) :
    ContinuousOn (fun x ↦ s.inf' hs (fun a ↦ f a x)) D := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => change ContinuousOn (f a) D; exact hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have hcons : (fun x ↦ (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) (fun b ↦ f b x)) =
        fun x ↦ f a x ⊓ t.inf' hne (fun b ↦ f b x) := funext fun _ ↦ Finset.inf'_cons hne _
    rw [hcons]
    exact (hf a (Finset.mem_cons_self a t)).inf
      (ih fun b hb ↦ hf b (Finset.mem_cons.mpr (Or.inr hb)))

private lemma exists_step_sigma_and_minimizer {n : ℕ} {Z : ℝ → Fin n → ℝ} {T ε σ_max : ℝ}
    (hε : 0 ≤ ε) (hσ_max : 0 ≤ σ_max)
    (hcont : ∀ j : Fin n, ContinuousOn (fun σ ↦ Z σ j) (Set.Icc 0 σ_max))
    (h0 : ∀ j : Fin n, Z 0 j ≤ T) (hmax : ∀ j : Fin n, T ≤ Z σ_max j)
    (F : Finset (Fin n)) (hF : F.card < n) : ∃ (σ : ℝ) (j_star : Fin n),
      0 ≤ σ ∧ j_star ∉ F ∧ (∀ j ∉ F, Z σ j_star ≤ Z σ j) ∧
      T - ε ≤ Z σ j_star ∧ Z σ j_star ≤ T + ε := by
  have hcompl_ne : Fᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
  let m : ℝ → ℝ := fun σ ↦ Fᶜ.inf' hcompl_ne (fun j ↦ Z σ j)
  have hm_cont : ContinuousOn m (Set.Icc 0 σ_max) :=
    continuousOn_finset_inf' Fᶜ hcompl_ne fun j _ ↦ hcont j
  have ⟨j₀, hj₀⟩ := hcompl_ne
  have hm0 : m 0 ≤ T := (Finset.inf'_le _ hj₀).trans (h0 j₀)
  have hm_max : T ≤ m σ_max := Finset.le_inf' hcompl_ne _ fun j _ ↦ hmax j
  obtain ⟨σ, hσ_mem, hmσ⟩ := intermediate_value_Icc hσ_max hm_cont ⟨hm0, hm_max⟩
  obtain ⟨j_star, hj_star_mem, hj_star_eq⟩ := Finset.exists_mem_eq_inf' hcompl_ne (fun j ↦ Z σ j)
  rw [Finset.mem_compl] at hj_star_mem
  have hZ_eq : Z σ j_star = T := by change m σ = Z σ j_star at hj_star_eq; linarith
  refine ⟨σ, j_star, hσ_mem.1, hj_star_mem, fun j hj ↦ ?_, by linarith, by linarith⟩
  rw [hZ_eq, ← hmσ]; exact Finset.inf'_le _ (Finset.mem_compl.mpr hj)

private noncomputable def algNextStep {n : ℕ} {Z : ℝ → Fin n → ℝ} {T ε σ_max : ℝ}
    (hε : 0 ≤ ε) (hσ_max : 0 ≤ σ_max)
    (hcont : ∀ j : Fin n, ContinuousOn (fun σ ↦ Z σ j) (Set.Icc 0 σ_max))
    (h0 : ∀ j : Fin n, Z 0 j ≤ T) (hmax : ∀ j : Fin n, T ≤ Z σ_max j)
    (F : Finset (Fin n)) (hF : F.card < n) : ℝ × Fin n :=
  let h := exists_step_sigma_and_minimizer hε hσ_max hcont h0 hmax F hF
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private lemma algNextStep_spec {n : ℕ} {Z : ℝ → Fin n → ℝ} {T ε σ_max : ℝ}
    (hε : 0 ≤ ε) (hσ_max : 0 ≤ σ_max)
    (hcont : ∀ j : Fin n, ContinuousOn (fun σ ↦ Z σ j) (Set.Icc 0 σ_max))
    (h0 : ∀ j : Fin n, Z 0 j ≤ T) (hmax : ∀ j : Fin n, T ≤ Z σ_max j)
    (F : Finset (Fin n)) (hF : F.card < n) :
    let step := algNextStep hε hσ_max hcont h0 hmax F hF
    0 ≤ step.1 ∧ step.2 ∉ F ∧ (∀ j ∉ F, Z step.1 step.2 ≤ Z step.1 j) ∧
      T - ε ≤ Z step.1 step.2 ∧ Z step.1 step.2 ≤ T + ε :=
  Classical.choose_spec (Classical.choose_spec
    (exists_step_sigma_and_minimizer hε hσ_max hcont h0 hmax F hF))

private noncomputable def algCumSet {n : ℕ} {Z : ℝ → Fin n → ℝ} {T ε σ_max : ℝ}
    (hε : 0 ≤ ε) (hσ_max : 0 ≤ σ_max)
    (hcont : ∀ j : Fin n, ContinuousOn (fun σ ↦ Z σ j) (Set.Icc 0 σ_max))
    (h0 : ∀ j : Fin n, Z 0 j ≤ T) (hmax : ∀ j : Fin n, T ≤ Z σ_max j) :
    (k : ℕ) → k ≤ n → { F : Finset (Fin n) // F.card = k }
  | 0, _ => ⟨∅, Finset.card_empty⟩
  | k + 1, hk =>
    let prev := algCumSet hε hσ_max hcont h0 hmax k (Nat.le_of_succ_le hk)
    have hlt : prev.1.card < n := by rw [prev.2]; exact hk
    let step := algNextStep hε hσ_max hcont h0 hmax prev.1 hlt
    have hnotMem := (algNextStep_spec hε hσ_max hcont h0 hmax prev.1 hlt).2.1
    ⟨insert step.2 prev.1, by rw [Finset.card_insert_of_notMem hnotMem, prev.2]⟩

/-- Existence of a valid Algorithm 1 execution trace:
whenever each subchannel Bhattacharyya curve `σ ↦ Z σ j` is continuous on `[0, σ_max]` with
`Z 0 j ≤ T` and `T ≤ Z σ_max j` for some `σ_max ≥ 0` and tolerance `0 ≤ ε`, there exists a
valid `ReliabilityAlgTrace n Z T ε`. -/
theorem exists_reliabilityAlgTrace (n : ℕ) (Z : ℝ → Fin n → ℝ) (T ε σ_max : ℝ)
    (hε : 0 ≤ ε) (hσ_max : 0 ≤ σ_max)
    (hcont : ∀ j : Fin n, ContinuousOn (fun σ ↦ Z σ j) (Set.Icc 0 σ_max))
    (h0 : ∀ j : Fin n, Z 0 j ≤ T) (hmax : ∀ j : Fin n, T ≤ Z σ_max j) :
    Nonempty (ReliabilityAlgTrace n Z T ε) := by
  let F_seq : Fin (n + 1) → Finset (Fin n) :=
    fun k ↦ (algCumSet hε hσ_max hcont h0 hmax k.val (Nat.le_of_lt_succ k.isLt)).1
  have hF_card : ∀ i : Fin n, (F_seq i.castSucc).card < n := fun i ↦ by
    dsimp [F_seq]; rw [(algCumSet hε hσ_max hcont h0 hmax i.val (Nat.le_of_lt i.isLt)).2]
    exact i.isLt
  let step_of : Fin n → ℝ × Fin n :=
    fun i ↦ algNextStep hε hσ_max hcont h0 hmax (F_seq i.castSucc) (hF_card i)
  have hstep_spec : ∀ i : Fin n, 0 ≤ (step_of i).1 ∧ (step_of i).2 ∉ F_seq i.castSucc ∧
        (∀ j ∉ F_seq i.castSucc, Z (step_of i).1 (step_of i).2 ≤ Z (step_of i).1 j) ∧
        T - ε ≤ Z (step_of i).1 (step_of i).2 ∧ Z (step_of i).1 (step_of i).2 ≤ T + ε :=
    fun i ↦ algNextStep_spec hε hσ_max hcont h0 hmax (F_seq i.castSucc) (hF_card i)
  have hrev : ∀ i : Fin n, (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i :=
    fun i ↦ by ext; dsimp; omega
  refine ⟨{
    σ := fun i ↦ (step_of i).1
    σ_nonneg := fun i ↦ (hstep_spec i).1
    R := fun r ↦ (step_of ⟨n - 1 - r.val, by omega⟩).2
    F := F_seq
    F_zero := rfl
    R_notMem := fun i ↦ by have h := (hstep_spec i).2.1; simpa only [hrev i] using h
    F_succ := fun i ↦ by simp only [hrev i]; rfl
    R_min := fun i j hj ↦ by have h := (hstep_spec i).2.2.1 j hj; simpa only [hrev i] using h
    Z_bounds := fun i ↦ by have h := (hstep_spec i).2.2.2; simpa only [hrev i] using h
  }⟩

/-! ### Degradation-Ordered BEC Family on `[0, ∞)` and Canonical Subchannel Curves -/

/-- Smooth order-preserving erasure parameter $p(\sigma) = \frac{\max(0, \sigma)}{1 + \max(0,
\sigma)} \in [0, 1)$, mapping $[0, \infty)$ bijectively onto $[0, 1)$. -/
def becErasureParam (σ : ℝ) : ℝ := max 0 σ / (1 + max 0 σ)

/-- Definitional expansion of `becErasureParam`. -/
theorem becErasureParam_def (σ : ℝ) : becErasureParam σ = max 0 σ / (1 + max 0 σ) := by rfl

/-- For every $\sigma \in \mathbb{R}$, `0 ≤ becErasureParam σ`. -/
theorem becErasureParam_nonneg (σ : ℝ) : 0 ≤ becErasureParam σ :=
  div_nonneg (le_max_left 0 σ) (by linarith [le_max_left 0 σ])

/-- For every $\sigma \in \mathbb{R}$, `becErasureParam σ < 1`. -/
theorem becErasureParam_lt_one (σ : ℝ) : becErasureParam σ < 1 := by
  rw [becErasureParam_def, div_lt_one (by linarith [le_max_left 0 σ])]; linarith

/-- For every $\sigma \in \mathbb{R}$, `becErasureParam σ ≤ 1`. -/
theorem becErasureParam_le_one (σ : ℝ) : becErasureParam σ ≤ 1 := (becErasureParam_lt_one σ).le

/-- At $\sigma = 0$, `becErasureParam 0 = 0`. -/
@[simp, grind =] theorem becErasureParam_zero : becErasureParam 0 = 0 := by
  simp [becErasureParam_def]

/-- For $\sigma > 0$, `0 < becErasureParam σ`. -/
theorem becErasureParam_pos_of_pos {σ : ℝ} (hσ : 0 < σ) : 0 < becErasureParam σ := by
  rw [becErasureParam_def, max_eq_right hσ.le]; exact div_pos hσ (by linarith)

/-- `becErasureParam` is continuous on `ℝ`. -/
theorem continuous_becErasureParam : Continuous becErasureParam := by
  rw [show becErasureParam = fun σ : ℝ ↦ max 0 σ / (1 + max 0 σ) from funext becErasureParam_def]
  refine (continuous_const.max continuous_id).div
    (continuous_const.add (continuous_const.max continuous_id)) fun σ ↦ ?_
  linarith [le_max_left 0 σ]

/-- `becErasureParam` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_becErasureParam : StrictMonoOn becErasureParam (Set.Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  have h1 : 0 ≤ σ₁ := hσ₁
  have h2 : 0 ≤ σ₂ := hσ₂
  rw [becErasureParam_def, becErasureParam_def, max_eq_right h1, max_eq_right h2,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- For any $p \in [0, 1)$, setting $\sigma = p / (1 - p) \ge 0$ gives `becErasureParam σ = p`. -/
theorem becErasureParam_div_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    becErasureParam (p / (1 - p)) = p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hσ : 0 ≤ p / (1 - p) := div_nonneg hp0 h1p.le
  rw [becErasureParam_def, max_eq_right hσ]
  field_simp [h1p.ne']
  ring

/-- Canonical degradation-ordered family of Binary Erasure Channels $W(\sigma) =
\mathrm{BEC}(p(\sigma))$ indexed by $\sigma \in \mathbb{R}$, built on `binaryErasurePMF`. -/
def becDegradedFamily (σ : ℝ) : ZMod 2 → PMF (Option (ZMod 2)) :=
  binaryErasurePMF (becErasureParam σ) (becErasureParam_nonneg σ) (becErasureParam_le_one σ)

/-- Definitional expansion of `becDegradedFamily`. -/
theorem becDegradedFamily_def (σ : ℝ) :
    becDegradedFamily σ =
      binaryErasurePMF (becErasureParam σ) (becErasureParam_nonneg σ) (becErasureParam_le_one σ) :=
  by rfl

/-- Exact degradation ordering of `becDegradedFamily` on $[0, \infty)$ (`polardvc.tex`, line 70):
for all $\sigma_1, \sigma_2 \ge 0$, $W(\sigma_1) \preceq W(\sigma_2) \iff \sigma_2 \le \sigma_1$. -/
theorem isChannelDegraded_becDegradedFamily_iff {σ₁ σ₂ : ℝ} (h₁ : 0 ≤ σ₁) (h₂ : 0 ≤ σ₂) :
    IsChannelDegraded (becDegradedFamily σ₁) (becDegradedFamily σ₂) ↔ σ₂ ≤ σ₁ := by
  rw [becDegradedFamily_def, becDegradedFamily_def, isChannelDegraded_binaryErasurePMF_iff,
    strictMonoOn_becErasureParam.le_iff_le h₂ h₁]

/-- Exact general-$m$ Bhattacharyya evaluation for every synthetic bit subchannel of
`becDegradedFamily σ`, via `polarSubchannelBhattacharyya_binaryErasurePMF`. -/
@[simp, grind =]
theorem polarSubchannelBhattacharyya_becDegradedFamily (σ : ℝ) (m : ℕ) (i : Fin (2 ^ m)) :
    polarSubchannelBhattacharyya (becDegradedFamily σ) m i =
      becSubchannelZ m i (becErasureParam σ) :=
  polarSubchannelBhattacharyya_binaryErasurePMF
    (becErasureParam σ) (becErasureParam_nonneg σ) (becErasureParam_le_one σ) m i

/-- Every synthetic subchannel Bhattacharyya curve $\sigma \mapsto Z(W(\sigma)_m^{(i)})$ of
`becDegradedFamily` is continuous on `ℝ`. -/
theorem continuous_polarSubchannelBhattacharyya_becDegradedFamily (m : ℕ) (i : Fin (2 ^ m)) :
    Continuous (fun σ ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) m i) := by
  have hfun : (fun σ ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) m i) =
      (becSubchannelZ m i) ∘ becErasureParam :=
    funext fun σ ↦ polarSubchannelBhattacharyya_becDegradedFamily σ m i
  rw [hfun]
  exact (continuous_becSubchannelZ m i).comp continuous_becErasureParam

/-- Every synthetic subchannel Bhattacharyya curve $\sigma \mapsto Z(W(\sigma)_m^{(i)})$ of
`becDegradedFamily` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_polarSubchannelBhattacharyya_becDegradedFamily (m : ℕ) (i : Fin (2 ^ m)) :
    StrictMonoOn (fun σ ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) m i) (Set.Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  dsimp only
  rw [polarSubchannelBhattacharyya_becDegradedFamily,
    polarSubchannelBhattacharyya_becDegradedFamily]
  exact strictMonoOn_becSubchannelZ m i
    ⟨becErasureParam_nonneg σ₁, becErasureParam_le_one σ₁⟩
    ⟨becErasureParam_nonneg σ₂, becErasureParam_le_one σ₂⟩
    (strictMonoOn_becErasureParam hσ₁ hσ₂ hlt)

private lemma becSubchannelZ_eval_zero (m : ℕ) (i : Fin (2 ^ m)) :
    becSubchannelZ m i 0 = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [becSubchannelZ_succ, ih]
    split_ifs <;> norm_num [becPolarMinus_def, becPolarPlus_def]

private lemma pow_two_pow_le_becSubchannelZ (m : ℕ) (i : Fin (2 ^ m)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : p ^ (2 ^ m) ≤ becSubchannelZ m i p := by
  induction m with
  | zero => simp
  | succ m ih =>
    let j : Fin (2 ^ m) :=
      ⟨i.val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact i.isLt)⟩
    have hih : p ^ (2 ^ m) ≤ becSubchannelZ m j p := ih j
    obtain ⟨hz0, hz1⟩ := becSubchannelZ_mem_Icc m j hp0 hp1
    have hpow : p ^ (2 ^ (m + 1)) = (p ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
    have hsq : (p ^ (2 ^ m)) ^ 2 ≤ (becSubchannelZ m j p) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hp0 _) hih 2
    rw [becSubchannelZ_succ]
    split_ifs
    · rw [becPolarMinus_def, hpow]; nlinarith
    · rw [becPolarPlus_def, hpow]; exact hsq

/-- For every polarization depth $m \in \mathbb{N}$ and any Algorithm 1 parameters $0 \le \epsilon$,
$0 \le T < 1$ (in particular $T \in (0, 1)$, $0 \le \epsilon < T$ as in `polardvc.tex`, line 96), a
valid `ReliabilityAlgTrace` exists for the canonical synthetic bit subchannels of
`becDegradedFamily`. -/
theorem exists_reliabilityAlgTrace_becDegradedFamily (m : ℕ) {T ε : ℝ}
    (hε : 0 ≤ ε) (hT0 : 0 ≤ T) (hT1 : T < 1) :
    Nonempty (ReliabilityAlgTrace (2 ^ m)
      (fun σ j ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) m j) T ε) := by
  let p_max : ℝ := T ^ ((2 ^ m : ℝ)⁻¹)
  have hp_nonneg : 0 ≤ p_max := Real.rpow_nonneg hT0 _
  have hp_lt_one : p_max < 1 := by
    by_cases h0 : T = 0
    · dsimp [p_max]
      rw [h0, Real.zero_rpow (inv_ne_zero (by positivity))]
      norm_num
    · exact Real.rpow_lt_one hT0 hT1 (inv_pos.mpr (by positivity))
  have hp_pow : p_max ^ (2 ^ m) = T := by
    dsimp [p_max]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0, Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel₀ (by positivity), Real.rpow_one]
  let σ_max : ℝ := p_max / (1 - p_max)
  have hσ_max : 0 ≤ σ_max := div_nonneg hp_nonneg (sub_pos.mpr hp_lt_one).le
  refine exists_reliabilityAlgTrace (2 ^ m)
    (fun σ j ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) m j) T ε σ_max
    hε hσ_max (fun j ↦ (continuous_polarSubchannelBhattacharyya_becDegradedFamily m j).continuousOn)
    (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [polarSubchannelBhattacharyya_becDegradedFamily, becErasureParam_zero,
      becSubchannelZ_eval_zero]
    exact hT0
  · rw [polarSubchannelBhattacharyya_becDegradedFamily,
      becErasureParam_div_one_sub hp_nonneg hp_lt_one, ← hp_pow]
    exact pow_two_pow_le_becSubchannelZ m j hp_nonneg hp_lt_one.le

/-! ### Depth $m = 1, 2$ Non-Crossing vs. Depth $m = 5$ ($N = 32$) Crossing Counterexample -/

/-- Concrete non-vacuity and universal fixed-$\sigma$ strict ordering for Algorithm 1 on the
canonical depth-$1$ ($N = 2$) `becDegradedFamily` with the Section V parameters $T = 10^{-3}$ and
$\epsilon = 10^{-4}$ (`polardvc.tex`, Section IV lines 80–97 and Section V line 9):
1. there exists a valid execution trace for `(1 / 1000, 1 / 10000)`, and
2. every such execution trace satisfies `Z(W(σ)_1^{(R 1)}) < Z(W(σ)_1^{(R 0)})` for every fixed
   $\sigma > 0$. -/
theorem exists_bec_one_reliabilityAlgTrace_and_global_order :
    Nonempty (ReliabilityAlgTrace 2
      (fun σ j ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) 1 j)
      (1 / 1000) (1 / 10000)) ∧
    ∀ (trace : ReliabilityAlgTrace 2
      (fun σ j ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) 1 j)
      (1 / 1000) (1 / 10000)) {σ : ℝ}, 0 < σ →
      polarSubchannelBhattacharyya (becDegradedFamily σ) 1 (trace.R 1) <
        polarSubchannelBhattacharyya (becDegradedFamily σ) 1 (trace.R 0) := by
  have hex := exists_reliabilityAlgTrace_becDegradedFamily 1 (T := 1 / 1000) (ε := 1 / 10000)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hex, fun trace σ hσ ↦ ?_⟩
  have h1_lt_0 : ∀ {p : ℝ}, 0 < p → p < 1 →
      becSubchannelZ 1 ⟨1, by decide⟩ p < becSubchannelZ 1 ⟨0, by decide⟩ p := by
    intro p hp0 hp1
    simp only [becSubchannelZ_succ, becSubchannelZ_zero, becPolarMinus_def, becPolarPlus_def]
    norm_num
    have hdiff : (2 * p - p ^ 2) - p ^ 2 = 2 * p * (1 - p) := by ring
    nlinarith
  have hb0 := trace.Z_bounds 0
  change 1 / 1000 - 1 / 10000 ≤
      polarSubchannelBhattacharyya (becDegradedFamily (trace.σ 0)) 1 (trace.R 1) ∧
    polarSubchannelBhattacharyya (becDegradedFamily (trace.σ 0)) 1 (trace.R 1) ≤
      1 / 1000 + 1 / 10000 at hb0
  rw [polarSubchannelBhattacharyya_becDegradedFamily] at hb0
  have hp₀_pos : 0 < becErasureParam (trace.σ 0) := by
    by_contra hle; push Not at hle
    have hp₀_eq : becErasureParam (trace.σ 0) = 0 :=
      le_antisymm hle (becErasureParam_nonneg _)
    rw [hp₀_eq, becSubchannelZ_eval_zero] at hb0
    linarith [hb0.1]
  have hmin := trace.R_min 0 ⟨1, by decide⟩ (by simp [trace.F_zero])
  change polarSubchannelBhattacharyya (becDegradedFamily (trace.σ 0)) 1 (trace.R 1) ≤
    polarSubchannelBhattacharyya (becDegradedFamily (trace.σ 0)) 1 ⟨1, by decide⟩ at hmin
  rw [polarSubchannelBhattacharyya_becDegradedFamily,
    polarSubchannelBhattacharyya_becDegradedFamily] at hmin
  have hlt₀ := h1_lt_0 hp₀_pos (becErasureParam_lt_one (trace.σ 0))
  have hR1 : trace.R 1 = ⟨1, by decide⟩ := by
    generalize hj : trace.R 1 = j at hmin
    fin_cases j
    · linarith
    · rfl
  have hR0 : trace.R 0 = ⟨0, by decide⟩ := by
    have hne : trace.R 0 ≠ trace.R 1 := fun h ↦ by
      have := trace.injective_R h; revert this; decide
    rw [hR1] at hne
    generalize hj : trace.R 0 = j at hne
    fin_cases j
    · rfl
    · exact False.elim (hne rfl)
  rw [hR1, hR0, polarSubchannelBhattacharyya_becDegradedFamily,
    polarSubchannelBhattacharyya_becDegradedFamily]
  exact h1_lt_0 (becErasureParam_pos_of_pos hσ) (becErasureParam_lt_one σ)

/-- At polarization depth $m = 2$ ($N = 4$), the four canonical BEC subchannel Bhattacharyya curves
of `becDegradedFamily` are strictly ordered and pairwise non-crossing for every fixed $\sigma > 0$:
$Z(W(\sigma)_2^{(3)}) < Z(W(\sigma)_2^{(2)}) < Z(W(\sigma)_2^{(1)}) < Z(W(\sigma)_2^{(0)})$. -/
theorem becDegradedFamily_two_strict_order {σ : ℝ} (hσ : 0 < σ) :
    polarSubchannelBhattacharyya (becDegradedFamily σ) 2 ⟨3, by decide⟩ <
      polarSubchannelBhattacharyya (becDegradedFamily σ) 2 ⟨2, by decide⟩ ∧
    polarSubchannelBhattacharyya (becDegradedFamily σ) 2 ⟨2, by decide⟩ <
      polarSubchannelBhattacharyya (becDegradedFamily σ) 2 ⟨1, by decide⟩ ∧
    polarSubchannelBhattacharyya (becDegradedFamily σ) 2 ⟨1, by decide⟩ <
      polarSubchannelBhattacharyya (becDegradedFamily σ) 2 ⟨0, by decide⟩ := by
  simp only [polarSubchannelBhattacharyya_becDegradedFamily]
  set p := becErasureParam σ
  have hp0 : 0 < p := becErasureParam_pos_of_pos hσ
  have hp1 : p < 1 := becErasureParam_lt_one σ
  simp only [becSubchannelZ_succ, becSubchannelZ_zero, becPolarMinus_def, becPolarPlus_def]
  norm_num
  have h1 : 0 < p ^ 2 := sq_pos_of_pos hp0
  have h2 : 0 < (1 - p) ^ 2 := sq_pos_of_pos (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hfactor : 2 * p ^ 2 - (p ^ 2) ^ 2 - (p ^ 2) ^ 2 = 2 * p ^ 2 * (1 - p) * (1 + p) := by ring
    have hpos : 0 < 2 * p ^ 2 * (1 - p) * (1 + p) := by positivity
    linarith
  · have hfactor : (2 * p - p ^ 2) ^ 2 - (2 * p ^ 2 - (p ^ 2) ^ 2) =
        2 * p ^ 2 * (1 - p) ^ 2 := by ring
    nlinarith
  · have hfactor : (2 * (2 * p - p ^ 2) - (2 * p - p ^ 2) ^ 2) - (2 * p - p ^ 2) ^ 2 =
        2 * p * (2 - p) * (1 - p) ^ 2 := by ring
    have hpos : 0 < 2 * p * (2 - p) := by nlinarith
    nlinarith

private lemma isNonCrossing_of_zero_and_strictAnti {n : ℕ} {Z : ℝ → Fin n → ℝ}
    (h0 : ∀ j : Fin n, Z 0 j = 0) (hanti : ∀ {σ : ℝ}, 0 < σ → StrictAnti (Z σ)) :
    ReliabilityAlgTrace.IsNonCrossingSubchannelFamily n Z := by
  intro j₁ j₂ σ₁ σ₂ hσ₁ hσ₂ hlt
  have hσ₁_pos : 0 < σ₁ := by
    rcases eq_or_lt_of_le hσ₁ with rfl | hpos
    · rw [h0 j₁, h0 j₂] at hlt; exact absurd hlt (lt_irrefl _)
    · exact hpos
  have hj : j₂ < j₁ := by
    rcases lt_trichotomy j₂ j₁ with h | h | h
    · exact h
    · subst h; exact absurd hlt (lt_irrefl _)
    · exact absurd (lt_trans hlt (hanti hσ₁_pos h)) (lt_irrefl _)
  exact hanti hσ₂ hj

private lemma uniq_step_minimizer_of_zero_and_strictAnti {n : ℕ} {Z : ℝ → Fin n → ℝ} {T ε : ℝ}
    (h0 : ∀ j : Fin n, Z 0 j = 0) (hanti : ∀ {σ : ℝ}, 0 < σ → StrictAnti (Z σ))
    (hTε : 0 < T - ε) (trace : ReliabilityAlgTrace n Z T ε) :
    ∀ (i : Fin n) (j : Fin n), j ∉ trace.F i.castSucc →
      j ≠ trace.R ⟨n - 1 - i.val, by omega⟩ →
        Z (trace.σ i) (trace.R ⟨n - 1 - i.val, by omega⟩) < Z (trace.σ i) j := by
  intro i j hj hne
  have hσ_pos : 0 < trace.σ i := by
    rcases eq_or_lt_of_le (trace.σ_nonneg i) with hEq | hpos
    · have hb := (trace.Z_bounds i).1
      rw [← hEq, h0] at hb; linarith
    · exact hpos
  exact lt_of_le_of_ne (trace.R_min i j hj)
    (fun heq ↦ hne ((hanti hσ_pos).injective heq).symm)

/-- At polarization depth $m = 1$ ($N = 2$), the two canonical BEC subchannel Bhattacharyya curves
of `becDegradedFamily` satisfy `StrictAnti` at every $\sigma > 0$ and form a pairwise non-crossing
subchannel family (`IsNonCrossingSubchannelFamily`). -/
theorem isNonCrossingSubchannelFamily_becDegradedFamily_one :
    ReliabilityAlgTrace.IsNonCrossingSubchannelFamily 2
      (fun σ j ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) 1 j) := by
  refine isNonCrossing_of_zero_and_strictAnti
    (fun j ↦ by rw [polarSubchannelBhattacharyya_becDegradedFamily, becErasureParam_zero,
      becSubchannelZ_eval_zero])
    (fun {σ} hσ j₁ j₂ hlt ↦ ?_)
  have h1_lt_0 :
      polarSubchannelBhattacharyya (becDegradedFamily σ) 1 ⟨1, by decide⟩ <
        polarSubchannelBhattacharyya (becDegradedFamily σ) 1 ⟨0, by decide⟩ := by
    rw [polarSubchannelBhattacharyya_becDegradedFamily,
      polarSubchannelBhattacharyya_becDegradedFamily]
    set p := becErasureParam σ
    have hp0 : 0 < p := becErasureParam_pos_of_pos hσ
    have hp1 : p < 1 := becErasureParam_lt_one σ
    simp only [becSubchannelZ_succ, becSubchannelZ_zero, becPolarMinus_def, becPolarPlus_def]
    norm_num
    have hdiff : (2 * p - p ^ 2) - p ^ 2 = 2 * p * (1 - p) := by ring
    nlinarith
  fin_cases j₁ <;> fin_cases j₂
  · exact absurd hlt (lt_irrefl _)
  · exact h1_lt_0
  · exact absurd hlt (by decide)
  · exact absurd hlt (lt_irrefl _)

/-- At polarization depth $m = 2$ ($N = 4$), the four canonical BEC subchannel Bhattacharyya curves
of `becDegradedFamily` form a pairwise non-crossing subchannel family
(`IsNonCrossingSubchannelFamily`). -/
theorem isNonCrossingSubchannelFamily_becDegradedFamily_two :
    ReliabilityAlgTrace.IsNonCrossingSubchannelFamily 4
      (fun σ j ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) 2 j) := by
  refine isNonCrossing_of_zero_and_strictAnti
    (fun j ↦ by rw [polarSubchannelBhattacharyya_becDegradedFamily, becErasureParam_zero,
      becSubchannelZ_eval_zero])
    (fun {σ} hσ j₁ j₂ hlt ↦ ?_)
  obtain ⟨h32, h21, h10⟩ := becDegradedFamily_two_strict_order hσ
  fin_cases j₁ <;> fin_cases j₂
  all_goals first
    | exact absurd hlt (by decide)
    | exact h10
    | exact lt_trans h21 h10
    | exact lt_trans h32 (lt_trans h21 h10)
    | exact h21
    | exact lt_trans h32 h21
    | exact h32

/-- Joint non-vacuity witness instantiating `ReliabilityAlgTrace.IsNonCrossingSubchannelFamily`,
`ReliabilityAlgTrace.step_bhattacharyya_lt`, and
`ReliabilityAlgTrace.global_bhattacharyya_lt_of_nonCrossing` simultaneously on `becDegradedFamily`
at depth $m = 2$ ($N = 4$) with $T = 10^{-3}$ and $\epsilon = 10^{-4}$. -/
theorem exists_bec_two_trace_nonCrossing_global_order :
    ∃ trace : ReliabilityAlgTrace 4
      (fun σ j ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) 2 j)
      (1 / 1000) (1 / 10000),
      ReliabilityAlgTrace.IsNonCrossingSubchannelFamily 4
        (fun σ j ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) 2 j) ∧
      (∀ (r : ℕ) (hr : r + 1 < 4),
        polarSubchannelBhattacharyya
          (becDegradedFamily (trace.σ ⟨4 - 2 - r, by omega⟩)) 2 (trace.R ⟨r + 1, by omega⟩) <
        polarSubchannelBhattacharyya
          (becDegradedFamily (trace.σ ⟨4 - 2 - r, by omega⟩)) 2 (trace.R ⟨r, by omega⟩)) ∧
      (∀ {σ : ℝ}, 0 < σ → ∀ (r : ℕ) (hr : r + 1 < 4),
        polarSubchannelBhattacharyya (becDegradedFamily σ) 2 (trace.R ⟨r + 1, by omega⟩) <
          polarSubchannelBhattacharyya (becDegradedFamily σ) 2 (trace.R ⟨r, by omega⟩)) := by
  obtain ⟨trace⟩ := exists_reliabilityAlgTrace_becDegradedFamily 2
    (T := 1 / 1000) (ε := 1 / 10000) (by norm_num) (by norm_num) (by norm_num)
  have hnc := isNonCrossingSubchannelFamily_becDegradedFamily_two
  have hanti : ∀ {σ : ℝ}, 0 < σ →
      StrictAnti (fun j : Fin 4 ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) 2 j) := by
    intro σ hσ j₁ j₂ hlt
    obtain ⟨h32, h21, h10⟩ := becDegradedFamily_two_strict_order hσ
    fin_cases j₁ <;> fin_cases j₂
    all_goals first
      | exact absurd hlt (by decide)
      | exact h10
      | exact lt_trans h21 h10
      | exact lt_trans h32 (lt_trans h21 h10)
      | exact h21
      | exact lt_trans h32 h21
      | exact h32
  have huniq := uniq_step_minimizer_of_zero_and_strictAnti
    (fun j ↦ by rw [polarSubchannelBhattacharyya_becDegradedFamily, becErasureParam_zero,
      becSubchannelZ_eval_zero])
    hanti (by norm_num : (0 : ℝ) < 1 / 1000 - 1 / 10000) trace
  refine ⟨trace, hnc, fun r hr ↦ trace.step_bhattacharyya_lt hr fun j hj hne ↦ ?_,
    fun hσ r hr ↦ trace.global_bhattacharyya_lt_of_nonCrossing hnc huniq hσ hr⟩
  have h := huniq ⟨4 - 2 - r, by omega⟩ j hj
  have hidx : (⟨4 - 1 - (4 - 2 - r), by omega⟩ : Fin 4) = ⟨r + 1, by omega⟩ := by
    ext; dsimp; omega
  rw [hidx] at h
  exact h hne

/-- Joint non-vacuity witness instantiating `ReliabilityAlgTrace.sigma_antitone_of_zero_tol` on
`becDegradedFamily` at depth $m = 2$ ($N = 4$) with $T = 10^{-3}$ and $\epsilon = 0$. -/
theorem exists_bec_two_zero_tol_trace_sigma_antitone :
    ∃ trace : ReliabilityAlgTrace 4
      (fun σ j ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) 2 j)
      (1 / 1000) 0,
      ∀ (r : ℕ) (hr : r + 1 < 4),
        trace.σ ⟨4 - 1 - r, by omega⟩ ≤ trace.σ ⟨4 - 2 - r, by omega⟩ := by
  obtain ⟨trace⟩ := exists_reliabilityAlgTrace_becDegradedFamily 2
    (T := 1 / 1000) (ε := 0) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨trace, fun r hr ↦ trace.sigma_antitone_of_zero_tol
    (fun j ↦ strictMonoOn_polarSubchannelBhattacharyya_becDegradedFamily 2 j) hr⟩

/-- General impossibility of a parameter-independent strict reliability ordering in the presence of
a subchannel crossing: if two subchannels `j₁, j₂ : Fin n` reverse their strict Bhattacharyya
ordering between two parameters `σ₁, σ₂ ∈ S`, then no injective reliability sequence `R : Fin n →
Fin n` can satisfy `Z σ (R ⟨r + 1, _⟩) < Z σ (R ⟨r, _⟩)` for all `σ ∈ S` and all `r + 1 < n`. -/
theorem not_exists_injective_strict_order_of_crossing {n : ℕ} {Z : ℝ → Fin n → ℝ} {S : Set ℝ}
    {j₁ j₂ : Fin n} {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ∈ S) (hσ₂ : σ₂ ∈ S)
    (h₁ : Z σ₁ j₁ < Z σ₁ j₂) (h₂ : Z σ₂ j₂ < Z σ₂ j₁) :
    ¬ ∃ R : Fin n → Fin n, Function.Injective R ∧ ∀ σ ∈ S, ∀ r : ℕ, (hr : r + 1 < n) →
        Z σ (R ⟨r + 1, hr⟩) < Z σ (R ⟨r, Nat.lt_of_succ_lt hr⟩) := by
  rintro ⟨R, hR_inj, hord⟩
  have hR_surj : Function.Surjective R := Finite.surjective_of_injective hR_inj
  obtain ⟨r₁, hr₁⟩ := hR_surj j₁; obtain ⟨r₂, hr₂⟩ := hR_surj j₂
  have hanti : ∀ σ ∈ S, ∀ {a b : ℕ} (hb : b < n) (hab : a < b),
      Z σ (R ⟨b, hb⟩) < Z σ (R ⟨a, Nat.lt_trans hab hb⟩) := by
    intro σ hσ a b hb hab
    induction b, hab using Nat.le_induction with
    | base => exact hord σ hσ a hb
    | succ k hle ih => exact lt_trans (hord σ hσ k hb) (ih (Nat.lt_of_succ_lt hb))
  rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
  · have h := hanti σ₁ hσ₁ r₂.isLt hlt; rw [Fin.eta, Fin.eta, hr₁, hr₂] at h; linarith
  · have hr_eq : r₁ = r₂ := Fin.ext heq; rw [hr_eq, hr₂] at hr₁; subst hr₁; linarith
  · have h := hanti σ₂ hσ₂ r₁.isLt hgt; rw [Fin.eta, Fin.eta, hr₁, hr₂] at h; linarith

/-- End-to-end $N = 32$ ($m = 5$) Binary Erasure Channel subchannel-crossing counterexample for the
Section IV fixed-$\sigma$ claim (`polardvc.tex`, lines 96–97), stated directly on the canonical
synthetic bit subchannel Bhattacharyya parameters `polarSubchannelBhattacharyya (becDegradedFamily
σ) 5 j` of the degradation-ordered B-DMC family `becDegradedFamily`:
1. exact degradation ordering $W(\sigma_1) \preceq W(\sigma_2) \iff \sigma_2 \le \sigma_1$ on
   $[0, \infty)$;
2. every subchannel Bhattacharyya curve $\sigma \mapsto Z(W(\sigma)_5^{(j)})$ is strictly
   increasing on $[0, \infty)$ (consistent with Lemma 1);
3. Algorithm 1 admits a valid execution trace at $N = 32$ with the Section V parameters
   $T = 10^{-3}$ and $\epsilon = 10^{-4}$;
4. subchannel $15$ ($01111_2$) and subchannel $28$ ($11100_2$) reverse strict order between
   $\sigma_1 = 1/4 > 0$ ($p = 1/5$) and $\sigma_2 = 4 > 0$ ($p = 4/5$), crossing at some
   $\sigma_0 > 0$; and
5. no injective reliability sequence $\mathcal{R} : \mathrm{Fin}\,32 \to \mathrm{Fin}\,32$ can
   satisfy $Z(W(\sigma)_5^{(\mathcal{R}_{r+1})}) < Z(W(\sigma)_5^{(\mathcal{R}_r)})$ simultaneously
   for all $\sigma > 0$ and all $r \in [31]$. -/
theorem becDegradedFamily_five_crossing_counterexample :
    (∀ {σ₁ σ₂ : ℝ}, 0 ≤ σ₁ → 0 ≤ σ₂ →
      (IsChannelDegraded (becDegradedFamily σ₁) (becDegradedFamily σ₂) ↔ σ₂ ≤ σ₁)) ∧
    (∀ j : Fin 32, StrictMonoOn
      (fun σ ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) 5 j) (Set.Ici 0)) ∧
    Nonempty (ReliabilityAlgTrace 32
      (fun σ j ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) 5 j)
      (1 / 1000) (1 / 10000)) ∧
    polarSubchannelBhattacharyya (becDegradedFamily (1 / 4 : ℝ)) 5 ⟨15, by decide⟩ <
      polarSubchannelBhattacharyya (becDegradedFamily (1 / 4 : ℝ)) 5 ⟨28, by decide⟩ ∧
    polarSubchannelBhattacharyya (becDegradedFamily (4 : ℝ)) 5 ⟨28, by decide⟩ <
      polarSubchannelBhattacharyya (becDegradedFamily (4 : ℝ)) 5 ⟨15, by decide⟩ ∧
    (∃ σ₀ : ℝ, 0 < σ₀ ∧
      polarSubchannelBhattacharyya (becDegradedFamily σ₀) 5 ⟨15, by decide⟩ =
        polarSubchannelBhattacharyya (becDegradedFamily σ₀) 5 ⟨28, by decide⟩) ∧
    ¬ ∃ R : Fin 32 → Fin 32, Function.Injective R ∧
      ∀ σ : ℝ, 0 < σ → ∀ r : ℕ, (hr : r + 1 < 32) →
        polarSubchannelBhattacharyya (becDegradedFamily σ) 5 (R ⟨r + 1, hr⟩) <
          polarSubchannelBhattacharyya (becDegradedFamily σ) 5
            (R ⟨r, Nat.lt_of_succ_lt hr⟩) := by
  let j₁ : Fin (2 ^ 5) := ⟨15, by decide⟩
  let j₂ : Fin (2 ^ 5) := ⟨28, by decide⟩
  have hp1 : becErasureParam (1 / 4 : ℝ) = 1 / 5 := by
    rw [becErasureParam_def, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
  have hp2 : becErasureParam (4 : ℝ) = 4 / 5 := by
    rw [becErasureParam_def, max_eq_right (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have h15_lt_28 :
      polarSubchannelBhattacharyya (becDegradedFamily (1 / 4 : ℝ)) 5 j₁ <
        polarSubchannelBhattacharyya (becDegradedFamily (1 / 4 : ℝ)) 5 j₂ := by
    rw [polarSubchannelBhattacharyya_becDegradedFamily,
      polarSubchannelBhattacharyya_becDegradedFamily, hp1]
    simp only [j₁, j₂, becSubchannelZ_succ, becSubchannelZ_zero,
      becPolarMinus_def, becPolarPlus_def]
    norm_num
  have h28_lt_15 :
      polarSubchannelBhattacharyya (becDegradedFamily (4 : ℝ)) 5 j₂ <
        polarSubchannelBhattacharyya (becDegradedFamily (4 : ℝ)) 5 j₁ := by
    rw [polarSubchannelBhattacharyya_becDegradedFamily,
      polarSubchannelBhattacharyya_becDegradedFamily, hp2]
    simp only [j₁, j₂, becSubchannelZ_succ, becSubchannelZ_zero,
      becPolarMinus_def, becPolarPlus_def]
    norm_num
  have hcross : ∃ σ₀ : ℝ, 0 < σ₀ ∧
      polarSubchannelBhattacharyya (becDegradedFamily σ₀) 5 j₁ =
        polarSubchannelBhattacharyya (becDegradedFamily σ₀) 5 j₂ := by
    let diff : ℝ → ℝ := fun σ ↦
      polarSubchannelBhattacharyya (becDegradedFamily σ) 5 j₁ -
        polarSubchannelBhattacharyya (becDegradedFamily σ) 5 j₂
    have hcont : ContinuousOn diff (Set.Icc (1 / 4 : ℝ) 4) :=
      ((continuous_polarSubchannelBhattacharyya_becDegradedFamily 5 j₁).sub
        (continuous_polarSubchannelBhattacharyya_becDegradedFamily 5 j₂)).continuousOn
    have h0_mem : (0 : ℝ) ∈ Set.Icc (diff (1 / 4)) (diff 4) := by
      refine ⟨?_, ?_⟩
      · change polarSubchannelBhattacharyya (becDegradedFamily (1 / 4)) 5 j₁ -
            polarSubchannelBhattacharyya (becDegradedFamily (1 / 4)) 5 j₂ ≤ 0
        linarith
      · change 0 ≤ polarSubchannelBhattacharyya (becDegradedFamily 4) 5 j₁ -
            polarSubchannelBhattacharyya (becDegradedFamily 4) 5 j₂
        linarith
    obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ :=
      intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 4) hcont h0_mem
    refine ⟨σ₀, by linarith [hσ₀_mem.1], ?_⟩
    change polarSubchannelBhattacharyya (becDegradedFamily σ₀) 5 j₁ -
        polarSubchannelBhattacharyya (becDegradedFamily σ₀) 5 j₂ = 0 at hσ₀_eq
    linarith
  have htrace := exists_reliabilityAlgTrace_becDegradedFamily 5 (T := 1 / 1000) (ε := 1 / 10000)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun h₁ h₂ ↦ isChannelDegraded_becDegradedFamily_iff h₁ h₂,
    fun j ↦ strictMonoOn_polarSubchannelBhattacharyya_becDegradedFamily 5 j,
    htrace, h15_lt_28, h28_lt_15, hcross, ?_⟩
  exact not_exists_injective_strict_order_of_crossing
    (n := 32) (Z := fun σ j ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) 5 j)
    (S := Set.Ioi (0 : ℝ)) (j₁ := j₁) (j₂ := j₂)
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioi (0 : ℝ))
    (by norm_num : (4 : ℝ) ∈ Set.Ioi (0 : ℝ))
    h15_lt_28 h28_lt_15

/-- Direct refutation of the Section IV universal fixed-$\sigma$ strict ordering remark
(`polardvc.tex`, lines 96–97) on every Algorithm 1 execution trace at depth $m = 5$ ($N = 32$)
for the degradation-ordered canonical BEC family `becDegradedFamily`. -/
theorem becDegradedFamily_five_not_global_order_of_trace {T ε : ℝ}
    (trace : ReliabilityAlgTrace 32
      (fun σ j ↦ polarSubchannelBhattacharyya (becDegradedFamily σ) 5 j) T ε) :
    ¬ ∀ σ : ℝ, 0 < σ → ∀ r : ℕ, (hr : r + 1 < 32) →
      polarSubchannelBhattacharyya (becDegradedFamily σ) 5 (trace.R ⟨r + 1, hr⟩) <
        polarSubchannelBhattacharyya (becDegradedFamily σ) 5
          (trace.R ⟨r, Nat.lt_of_succ_lt hr⟩) :=
  fun hord ↦ becDegradedFamily_five_crossing_counterexample.2.2.2.2.2.2
    ⟨trace.R, trace.injective_R, hord⟩

end Papers.arxiv_2301_07566
