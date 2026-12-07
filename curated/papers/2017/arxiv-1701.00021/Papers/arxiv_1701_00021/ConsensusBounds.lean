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

public import Papers.arxiv_1701_00021.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Horizon Bounds and Asymptotic Consensus under Bounded Delays

This module establishes the invariant horizon extrema bounds, strict inequality propagation along
directed walks, strict contraction of global horizon extrema over $T^* = D(1 + \bar{\tau}) +
\bar{\tau}$ steps, geometric decay of the horizon spread, and asymptotic consensus for linear
iterations with fixed and time-varying bounded communication delays.

## Main declarations
- `Papers.arxiv_1701_00021.lemma_B1_upper`, `lemma_B1_lower`, `horizonMax_anti`,
  `horizonMin_mono`, `lemma_3_1_upper`, `lemma_3_1_lower`: invariance and monotonicity of the
  global horizon maximum and minimum.
- `Papers.arxiv_1701_00021.lemma_B2_upper`, `lemma_B2_lower`, `lemma_3_2_upper`,
  `lemma_3_2_lower`: persistence of strict inequalities relative to horizon extrema under
  positive self-weights.
- `Papers.arxiv_1701_00021.lemma_B3_upper`, `lemma_B3_lower`, `lemma_3_3_upper`,
  `lemma_3_3_lower`: strict contraction of instantaneous network extrema after
  $D(\bar{\tau} + 1)$ iterations on a strongly connected digraph with self-loops.
- `Papers.arxiv_1701_00021.theorem_3_1_timeVarying`, `theorem_3_1`, `corollary_3_1_a`,
  `corollary_3_1_b`: strict monotonicity of global horizon extrema and spread reduction across
  windows of length $T^*$.
- `Papers.arxiv_1701_00021.exists_horizonSpread_contraction`, `theorem_2_1_timeVarying`,
  `theorem_2_1`, `corollary_3_2_timeVarying`, `corollary_3_2`: geometric spread contraction,
  asymptotic consensus under bounded delays, and convergence of horizon extrema to the
  consensus value.

## Source correspondence
- Section 2, Theorem 2.1 (`arXiv:1701.00021v1`, p. 3).
- Section 3, Lemmas 3.1–3.3, Theorem 3.1, Corollaries 3.1–3.2, Remark 3 (`pp. 3–4`).
- Appendix A and Appendix B, Lemmas B.1–B.3 (`arXiv:1701.00021v1`, pp. 10–12).
-/

public section

namespace Papers.arxiv_1701_00021

open Filter Topology

section ConvexCombinations

variable {V : Type*}

private lemma convex_combo_le [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V) (i : V)
    {f : V → ℝ} {B : ℝ} (hf : ∀ j : V, f j ≤ B) :
    ∑ j : V, P i j * f j ≤ B := by
  calc
    ∑ j : V, P i j * f j ≤ ∑ j : V, P i j * B :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hf j) (Matrix.nonneg_of_mem_rowStochastic hP)
    _ = (∑ j : V, P i j) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [Matrix.sum_row_of_mem_rowStochastic hP i, one_mul]

private lemma le_convex_combo [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V) (i : V)
    {f : V → ℝ} {b : ℝ} (hf : ∀ j : V, b ≤ f j) :
    b ≤ ∑ j : V, P i j * f j := by
  calc
    b = (∑ j : V, P i j) * b := by rw [Matrix.sum_row_of_mem_rowStochastic hP i, one_mul]
    _ = ∑ j : V, P i j * b := Finset.sum_mul _ _ _
    _ ≤ ∑ j : V, P i j * f j :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hf j) (Matrix.nonneg_of_mem_rowStochastic hP)

private lemma convex_combo_lt_of_witness [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V) (i u : V) (hPiu : 0 < P i u)
    {f : V → ℝ} {B : ℝ} (hf : ∀ j : V, f j ≤ B) (hfu : f u < B) :
    ∑ j : V, P i j * f j < B := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ P i j * f j) (Finset.mem_univ u)]
  have h1 : P i u * f u < P i u * B := mul_lt_mul_of_pos_left hfu hPiu
  have h2 : ∑ j ∈ Finset.univ.erase u, P i j * f j ≤ ∑ j ∈ Finset.univ.erase u, P i j * B :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hf j) (Matrix.nonneg_of_mem_rowStochastic hP)
  have hsum : P i u * B + ∑ j ∈ Finset.univ.erase u, P i j * B = B := by
    rw [Finset.add_sum_erase Finset.univ (fun j ↦ P i j * B) (Finset.mem_univ u),
      ← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hP i, one_mul]
  linarith

private lemma lt_convex_combo_of_witness [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V) (i u : V) (hPiu : 0 < P i u)
    {f : V → ℝ} {b : ℝ} (hf : ∀ j : V, b ≤ f j) (hfu : b < f u) :
    b < ∑ j : V, P i j * f j := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ P i j * f j) (Finset.mem_univ u)]
  have h1 : P i u * b < P i u * f u := mul_lt_mul_of_pos_left hfu hPiu
  have h2 : ∑ j ∈ Finset.univ.erase u, P i j * b ≤ ∑ j ∈ Finset.univ.erase u, P i j * f j :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hf j) (Matrix.nonneg_of_mem_rowStochastic hP)
  have hsum : P i u * b + ∑ j ∈ Finset.univ.erase u, P i j * b = b := by
    rw [Finset.add_sum_erase Finset.univ (fun j ↦ P i j * b) (Finset.mem_univ u),
      ← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hP i, one_mul]
  linarith

private lemma convex_combo_le_weighted [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V) (i u : V)
    {p α m M : ℝ} (hp : p ≤ P i u) (hα : 0 ≤ α) (hmM : m ≤ M)
    {f : V → ℝ} (hf : ∀ j : V, f j ≤ M) (hfu : f u ≤ (1 - α) * M + α * m) :
    ∑ j : V, P i j * f j ≤ (1 - p * α) * M + (p * α) * m := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ P i j * f j) (Finset.mem_univ u)]
  have hrest : ∑ j ∈ Finset.univ.erase u, P i j * f j ≤ (1 - P i u) * M := by
    calc
      ∑ j ∈ Finset.univ.erase u, P i j * f j ≤ ∑ j ∈ Finset.univ.erase u, P i j * M :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hf j) (Matrix.nonneg_of_mem_rowStochastic hP)
      _ = (∑ j ∈ Finset.univ.erase u, P i j) * M := (Finset.sum_mul _ _ _).symm
      _ = (1 - P i u) * M := by
        have hrow := Matrix.sum_row_of_mem_rowStochastic hP i
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ P i j) (Finset.mem_univ u)] at hrow
        have hsub : ∑ j ∈ Finset.univ.erase u, P i j = 1 - P i u := by linarith
        rw [hsub]
  have hu : P i u * f u ≤ (P i u - p * α) * M + (p * α) * m := by
    have h1 : P i u * f u ≤ P i u * ((1 - α) * M + α * m) :=
      mul_le_mul_of_nonneg_left hfu (Matrix.nonneg_of_mem_rowStochastic hP)
    have h2 : p * (α * (M - m)) ≤ P i u * (α * (M - m)) :=
      mul_le_mul_of_nonneg_right hp (mul_nonneg hα (sub_nonneg.mpr hmM))
    linarith
  linarith

end ConvexCombinations

section HorizonInvariance

variable {V : Type*}

/-- Upper horizon invariance under time-varying bounded delays: for all $k' \ge k$ and $i \in V$,
$x_i(k') \le M(k)$. -/
theorem lemma_B1_upper [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {τ : ℕ → V → V → ℕ} {τbar : ℕ} (hτ : IsBoundedDelay τ τbar)
    (xInit : ℕ → V → ℝ) {k k' : ℕ} (hk : k ≤ k') (i : V) :
    delayedConsensusSeq P τ xInit (k' : ℤ) i ≤
      horizonMax τbar (delayedConsensusSeq P τ xInit) k := by
  have hτ_bound := (isBoundedDelay_iff.mp hτ).2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hmain : ∀ d : ℕ, ∀ j : V,
      delayedConsensusSeq P τ xInit ((k + d : ℕ) : ℤ) j ≤
        horizonMax τbar (delayedConsensusSeq P τ xInit) k := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j
      rcases d with _ | d
      · simpa using le_horizonMax τbar (delayedConsensusSeq P τ xInit) k j (Nat.zero_le τbar)
      · have hcast : ((k + (d + 1) : ℕ) : ℤ) = ((k + d : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [hcast, delayedConsensusSeq_succ]
        refine convex_combo_le hP j fun m ↦ ?_
        have hτm : τ (k + d) j m ≤ τbar := hτ_bound (k + d) j m
        by_cases hle : ((k + d : ℕ) : ℤ) - (τ (k + d) j m : ℤ) ≤ (k : ℤ)
        · set r : ℕ := ((k : ℤ) - (((k + d : ℕ) : ℤ) - (τ (k + d) j m : ℤ))).toNat
          have hr : r ≤ τbar := by omega
          have heq : ((k + d : ℕ) : ℤ) - (τ (k + d) j m : ℤ) = (k : ℤ) - (r : ℤ) := by omega
          rw [heq]
          exact le_horizonMax τbar (delayedConsensusSeq P τ xInit) k m hr
        · set d' : ℕ := (((k + d : ℕ) : ℤ) - (τ (k + d) j m : ℤ) - (k : ℤ)).toNat
          have hd' : d' < d + 1 := by omega
          have heq : ((k + d : ℕ) : ℤ) - (τ (k + d) j m : ℤ) = ((k + d' : ℕ) : ℤ) := by omega
          rw [heq]
          exact ih d' hd' m
  exact hmain d i

/-- Lower horizon invariance under time-varying bounded delays: for all $k' \ge k$ and $i \in V$,
$m(k) \le x_i(k')$. -/
theorem lemma_B1_lower [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {τ : ℕ → V → V → ℕ} {τbar : ℕ} (hτ : IsBoundedDelay τ τbar)
    (xInit : ℕ → V → ℝ) {k k' : ℕ} (hk : k ≤ k') (i : V) :
    horizonMin τbar (delayedConsensusSeq P τ xInit) k ≤
      delayedConsensusSeq P τ xInit (k' : ℤ) i := by
  have hτ_bound := (isBoundedDelay_iff.mp hτ).2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hmain : ∀ d : ℕ, ∀ j : V,
      horizonMin τbar (delayedConsensusSeq P τ xInit) k ≤
        delayedConsensusSeq P τ xInit ((k + d : ℕ) : ℤ) j := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j
      rcases d with _ | d
      · simpa using horizonMin_le τbar (delayedConsensusSeq P τ xInit) k j (Nat.zero_le τbar)
      · have hcast : ((k + (d + 1) : ℕ) : ℤ) = ((k + d : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [hcast, delayedConsensusSeq_succ]
        refine le_convex_combo hP j fun m ↦ ?_
        have hτm : τ (k + d) j m ≤ τbar := hτ_bound (k + d) j m
        by_cases hle : ((k + d : ℕ) : ℤ) - (τ (k + d) j m : ℤ) ≤ (k : ℤ)
        · set r : ℕ := ((k : ℤ) - (((k + d : ℕ) : ℤ) - (τ (k + d) j m : ℤ))).toNat
          have hr : r ≤ τbar := by omega
          have heq : ((k + d : ℕ) : ℤ) - (τ (k + d) j m : ℤ) = (k : ℤ) - (r : ℤ) := by omega
          rw [heq]
          exact horizonMin_le τbar (delayedConsensusSeq P τ xInit) k m hr
        · set d' : ℕ := (((k + d : ℕ) : ℤ) - (τ (k + d) j m : ℤ) - (k : ℤ)).toNat
          have hd' : d' < d + 1 := by omega
          have heq : ((k + d : ℕ) : ℤ) - (τ (k + d) j m : ℤ) = ((k + d' : ℕ) : ℤ) := by omega
          rw [heq]
          exact ih d' hd' m
  exact hmain d i

private lemma delayedConsensusSeq_le_horizonMax_of_sub_le [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {τ : ℕ → V → V → ℕ} {τbar : ℕ} (hτ : IsBoundedDelay τ τbar)
    (xInit : ℕ → V → ℝ) {k : ℕ} {t : ℤ} (ht : (k : ℤ) - (τbar : ℤ) ≤ t) (i : V) :
    delayedConsensusSeq P τ xInit t i ≤
      horizonMax τbar (delayedConsensusSeq P τ xInit) k := by
  by_cases hle : t ≤ (k : ℤ)
  · set r : ℕ := ((k : ℤ) - t).toNat
    have hr : r ≤ τbar := by omega
    have heq : t = (k : ℤ) - (r : ℤ) := by omega
    rw [heq]
    exact le_horizonMax τbar (delayedConsensusSeq P τ xInit) k i hr
  · set k' : ℕ := t.toNat
    have hk' : k ≤ k' := by omega
    have heq : t = (k' : ℤ) := by omega
    rw [heq]
    exact lemma_B1_upper hP hτ xInit hk' i

private lemma horizonMin_le_delayedConsensusSeq_of_sub_le [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {τ : ℕ → V → V → ℕ} {τbar : ℕ} (hτ : IsBoundedDelay τ τbar)
    (xInit : ℕ → V → ℝ) {k : ℕ} {t : ℤ} (ht : (k : ℤ) - (τbar : ℤ) ≤ t) (i : V) :
    horizonMin τbar (delayedConsensusSeq P τ xInit) k ≤
      delayedConsensusSeq P τ xInit t i := by
  by_cases hle : t ≤ (k : ℤ)
  · set r : ℕ := ((k : ℤ) - t).toNat
    have hr : r ≤ τbar := by omega
    have heq : t = (k : ℤ) - (r : ℤ) := by omega
    rw [heq]
    exact horizonMin_le τbar (delayedConsensusSeq P τ xInit) k i hr
  · set k' : ℕ := t.toNat
    have hk' : k ≤ k' := by omega
    have heq : t = (k' : ℤ) := by omega
    rw [heq]
    exact lemma_B1_lower hP hτ xInit hk' i

/-- Non-increasing monotonicity of the global horizon maximum $M(k)$ for $k' \ge k$. -/
theorem horizonMax_anti [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {τ : ℕ → V → V → ℕ} {τbar : ℕ} (hτ : IsBoundedDelay τ τbar)
    (xInit : ℕ → V → ℝ) {k k' : ℕ} (hk : k ≤ k') :
    horizonMax τbar (delayedConsensusSeq P τ xInit) k' ≤
      horizonMax τbar (delayedConsensusSeq P τ xInit) k := by
  rw [horizonMax_le_iff]
  intro j r hr
  refine delayedConsensusSeq_le_horizonMax_of_sub_le hP hτ xInit ?_ j
  omega

/-- Non-decreasing monotonicity of the global horizon minimum $m(k)$ for $k' \ge k$. -/
theorem horizonMin_mono [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {τ : ℕ → V → V → ℕ} {τbar : ℕ} (hτ : IsBoundedDelay τ τbar)
    (xInit : ℕ → V → ℝ) {k k' : ℕ} (hk : k ≤ k') :
    horizonMin τbar (delayedConsensusSeq P τ xInit) k ≤
      horizonMin τbar (delayedConsensusSeq P τ xInit) k' := by
  rw [le_horizonMin_iff]
  intro j r hr
  refine horizonMin_le_delayedConsensusSeq_of_sub_le hP hτ xInit ?_ j
  omega

/-- Upper horizon invariance for fixed bounded delays: for all $k' \ge k$ and $i \in V$,
$x_i(k') \le M(k)$. -/
theorem lemma_3_1_upper [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {τ : V → V → ℕ} {τbar : ℕ} (hτ : IsBoundedFixedDelay τ τbar)
    (xInit : ℕ → V → ℝ) {k k' : ℕ} (hk : k ≤ k') (i : V) :
    fixedDelayConsensusSeq P τ xInit (k' : ℤ) i ≤
      horizonMax τbar (fixedDelayConsensusSeq P τ xInit) k := by
  rw [fixedDelayConsensusSeq_def]
  exact lemma_B1_upper hP hτ.isBoundedDelay xInit hk i

/-- Lower horizon invariance for fixed bounded delays: for all $k' \ge k$ and $i \in V$,
$m(k) \le x_i(k')$. -/
theorem lemma_3_1_lower [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {τ : V → V → ℕ} {τbar : ℕ} (hτ : IsBoundedFixedDelay τ τbar)
    (xInit : ℕ → V → ℝ) {k k' : ℕ} (hk : k ≤ k') (i : V) :
    horizonMin τbar (fixedDelayConsensusSeq P τ xInit) k ≤
      fixedDelayConsensusSeq P τ xInit (k' : ℤ) i := by
  rw [fixedDelayConsensusSeq_def]
  exact lemma_B1_lower hP hτ.isBoundedDelay xInit hk i

end HorizonInvariance

section StrictPersistence

variable {V : Type*}

/-- Persistence of strict upper bounds relative to $M(k)$ under positive self-weights and
time-varying bounded delays. -/
theorem lemma_B2_upper [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (hPdiag : ∀ i : V, 0 < P i i)
    {τ : ℕ → V → V → ℕ} {τbar : ℕ} (hτ : IsBoundedDelay τ τbar)
    (xInit : ℕ → V → ℝ) {k k' : ℕ} (hk : k ≤ k') {i : V}
    (hlt : delayedConsensusSeq P τ xInit (k : ℤ) i <
      horizonMax τbar (delayedConsensusSeq P τ xInit) k) :
    delayedConsensusSeq P τ xInit (k' : ℤ) i <
      horizonMax τbar (delayedConsensusSeq P τ xInit) k := by
  obtain ⟨hτ_diag, hτ_bound⟩ := isBoundedDelay_iff.mp hτ
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hlt
  | succ d ih =>
    have hcast : ((k + (d + 1) : ℕ) : ℤ) = ((k + d : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [hcast, delayedConsensusSeq_succ]
    refine convex_combo_lt_of_witness hP i i (hPdiag i) (fun j ↦ ?_) ?_
    · refine delayedConsensusSeq_le_horizonMax_of_sub_le hP hτ xInit ?_ j
      have hτj : τ (k + d) i j ≤ τbar := hτ_bound (k + d) i j
      omega
    · rw [hτ_diag (k + d) i]
      simpa using ih

/-- Persistence of strict lower bounds relative to $m(k)$ under positive self-weights and
time-varying bounded delays. -/
theorem lemma_B2_lower [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (hPdiag : ∀ i : V, 0 < P i i)
    {τ : ℕ → V → V → ℕ} {τbar : ℕ} (hτ : IsBoundedDelay τ τbar)
    (xInit : ℕ → V → ℝ) {k k' : ℕ} (hk : k ≤ k') {i : V}
    (hlt : horizonMin τbar (delayedConsensusSeq P τ xInit) k <
      delayedConsensusSeq P τ xInit (k : ℤ) i) :
    horizonMin τbar (delayedConsensusSeq P τ xInit) k <
      delayedConsensusSeq P τ xInit (k' : ℤ) i := by
  obtain ⟨hτ_diag, hτ_bound⟩ := isBoundedDelay_iff.mp hτ
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hlt
  | succ d ih =>
    have hcast : ((k + (d + 1) : ℕ) : ℤ) = ((k + d : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [hcast, delayedConsensusSeq_succ]
    refine lt_convex_combo_of_witness hP i i (hPdiag i) (fun j ↦ ?_) ?_
    · refine horizonMin_le_delayedConsensusSeq_of_sub_le hP hτ xInit ?_ j
      have hτj : τ (k + d) i j ≤ τbar := hτ_bound (k + d) i j
      omega
    · rw [hτ_diag (k + d) i]
      simpa using ih

/-- Persistence of strict upper bounds relative to $M(k)$ for fixed bounded delays. -/
theorem lemma_3_2_upper [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (hPdiag : ∀ i : V, 0 < P i i)
    {τ : V → V → ℕ} {τbar : ℕ} (hτ : IsBoundedFixedDelay τ τbar)
    (xInit : ℕ → V → ℝ) {k k' : ℕ} (hk : k ≤ k') {i : V}
    (hlt : fixedDelayConsensusSeq P τ xInit (k : ℤ) i <
      horizonMax τbar (fixedDelayConsensusSeq P τ xInit) k) :
    fixedDelayConsensusSeq P τ xInit (k' : ℤ) i <
      horizonMax τbar (fixedDelayConsensusSeq P τ xInit) k := by
  rw [fixedDelayConsensusSeq_def] at hlt ⊢
  exact lemma_B2_upper hP hPdiag hτ.isBoundedDelay xInit hk hlt

/-- Persistence of strict lower bounds relative to $m(k)$ for fixed bounded delays. -/
theorem lemma_3_2_lower [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (hPdiag : ∀ i : V, 0 < P i i)
    {τ : V → V → ℕ} {τbar : ℕ} (hτ : IsBoundedFixedDelay τ τbar)
    (xInit : ℕ → V → ℝ) {k k' : ℕ} (hk : k ≤ k') {i : V}
    (hlt : horizonMin τbar (fixedDelayConsensusSeq P τ xInit) k <
      fixedDelayConsensusSeq P τ xInit (k : ℤ) i) :
    horizonMin τbar (fixedDelayConsensusSeq P τ xInit) k <
      fixedDelayConsensusSeq P τ xInit (k' : ℤ) i := by
  rw [fixedDelayConsensusSeq_def] at hlt ⊢
  exact lemma_B2_lower hP hPdiag hτ.isBoundedDelay xInit hk hlt

end StrictPersistence

section WalkContraction

variable {V : Type*}

private lemma lemma_B3_upper_walk [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {k : ℕ} {i₀ v : V}
    (hi₀ : delayedConsensusSeq P τ xInit (k : ℤ) i₀ <
      horizonMax τbar (delayedConsensusSeq P τ xInit) k)
    (p : TauCeti.ArrowWalk G.AdjHom i₀ v) {t : ℕ}
    (ht : k + TauCeti.ArrowWalk.length p * (τbar + 1) ≤ t) :
    delayedConsensusSeq P τ xInit (t : ℤ) v <
      horizonMax τbar (delayedConsensusSeq P τ xInit) k := by
  obtain ⟨_, hLoop, hP, hCompat, hτ⟩ := isTimeVaryingConsensusSetup_iff.mp hSetup
  have hLoop' := hasSelfLoops_iff.mp hLoop
  have hτ_bound := (isBoundedDelay_iff.mp hτ).2
  have hPdiag : ∀ i : V, 0 < P i i := fun i ↦ (hCompat.pos_iff i i).mpr (hLoop' i)
  induction p generalizing t with
  | nil =>
    exact lemma_B2_upper hP hPdiag hτ xInit (by simpa using ht) hi₀
  | @cons u w p' e ih =>
    have hadj : G.Adj u w := e.down
    have hPwu : 0 < P w u := (hCompat.pos_iff w u).mpr hadj
    change k + (TauCeti.ArrowWalk.length p' + 1) * (τbar + 1) ≤ t at ht
    have hmul_ge : τbar + 1 ≤ (TauCeti.ArrowWalk.length p' + 1) * (τbar + 1) :=
      Nat.le_mul_of_pos_left (τbar + 1) (Nat.succ_pos _)
    have ht_pos : 1 ≤ t := by omega
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht_pos
    rw [Nat.add_comm 1 s] at ht ⊢
    have hcast : ((s + 1 : ℕ) : ℤ) = (s : ℤ) + 1 := by push_cast; ring
    rw [hcast, delayedConsensusSeq_succ]
    refine convex_combo_lt_of_witness hP w u hPwu (fun j ↦ ?_) ?_
    · refine delayedConsensusSeq_le_horizonMax_of_sub_le hP hτ xInit ?_ j
      have hτj : τ s w j ≤ τbar := hτ_bound s w j
      omega
    · have hτu : τ s w u ≤ τbar := hτ_bound s w u
      set t' : ℕ := s - τ s w u
      have heq : (s : ℤ) - (τ s w u : ℤ) = (t' : ℤ) := by omega
      have ht' : k + TauCeti.ArrowWalk.length p' * (τbar + 1) ≤ t' := by
        have : (TauCeti.ArrowWalk.length p' + 1) * (τbar + 1) =
            TauCeti.ArrowWalk.length p' * (τbar + 1) + τbar + 1 := by ring
        dsimp [t']
        omega
      rw [heq]
      exact ih ht'

/-- Strict upper contraction of the instantaneous network maximum after $D(\bar{\tau} + 1)$
steps under time-varying bounded delays when agents are not yet in instantaneous agreement. -/
theorem lemma_B3_upper [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {k k' : ℕ}
    (hnet : netMin (delayedConsensusSeq P τ xInit) k <
      netMax (delayedConsensusSeq P τ xInit) k)
    (hk' : k + G.diam * (τbar + 1) ≤ k') :
    netMax (delayedConsensusSeq P τ xInit) k' <
      horizonMax τbar (delayedConsensusSeq P τ xInit) k := by
  have hConn : G.IsStronglyConnected := (isTimeVaryingConsensusSetup_iff.mp hSetup).1
  obtain ⟨i₀, hi₀_eq⟩ := exists_eq_netMin (delayedConsensusSeq P τ xInit) k
  have hi₀ : delayedConsensusSeq P τ xInit (k : ℤ) i₀ <
      horizonMax τbar (delayedConsensusSeq P τ xInit) k := by
    calc
      delayedConsensusSeq P τ xInit (k : ℤ) i₀ = netMin (delayedConsensusSeq P τ xInit) k :=
        hi₀_eq
      _ < netMax (delayedConsensusSeq P τ xInit) k := hnet
      _ ≤ horizonMax τbar (delayedConsensusSeq P τ xInit) k :=
        netMax_le_horizonMax τbar (delayedConsensusSeq P τ xInit) k
  obtain ⟨v, hv⟩ := exists_eq_netMax (delayedConsensusSeq P τ xInit) k'
  obtain ⟨p, _, hp_len⟩ := hConn.exists_isPath_length_eq_dist i₀ v
  have hdist : TauCeti.ArrowWalk.length p ≤ G.diam := hp_len ▸ hConn.dist_le_diam i₀ v
  have hwalk_le : k + TauCeti.ArrowWalk.length p * (τbar + 1) ≤ k' :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hdist) k) hk'
  rw [← hv]
  exact lemma_B3_upper_walk hSetup xInit hi₀ p hwalk_le

private lemma lemma_B3_lower_walk [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {k : ℕ} {i₀ v : V}
    (hi₀ : horizonMin τbar (delayedConsensusSeq P τ xInit) k <
      delayedConsensusSeq P τ xInit (k : ℤ) i₀)
    (p : TauCeti.ArrowWalk G.AdjHom i₀ v) {t : ℕ}
    (ht : k + TauCeti.ArrowWalk.length p * (τbar + 1) ≤ t) :
    horizonMin τbar (delayedConsensusSeq P τ xInit) k <
      delayedConsensusSeq P τ xInit (t : ℤ) v := by
  obtain ⟨_, hLoop, hP, hCompat, hτ⟩ := isTimeVaryingConsensusSetup_iff.mp hSetup
  have hLoop' := hasSelfLoops_iff.mp hLoop
  have hτ_bound := (isBoundedDelay_iff.mp hτ).2
  have hPdiag : ∀ i : V, 0 < P i i := fun i ↦ (hCompat.pos_iff i i).mpr (hLoop' i)
  induction p generalizing t with
  | nil =>
    exact lemma_B2_lower hP hPdiag hτ xInit (by simpa using ht) hi₀
  | @cons u w p' e ih =>
    have hadj : G.Adj u w := e.down
    have hPwu : 0 < P w u := (hCompat.pos_iff w u).mpr hadj
    change k + (TauCeti.ArrowWalk.length p' + 1) * (τbar + 1) ≤ t at ht
    have hmul_ge : τbar + 1 ≤ (TauCeti.ArrowWalk.length p' + 1) * (τbar + 1) :=
      Nat.le_mul_of_pos_left (τbar + 1) (Nat.succ_pos _)
    have ht_pos : 1 ≤ t := by omega
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht_pos
    rw [Nat.add_comm 1 s] at ht ⊢
    have hcast : ((s + 1 : ℕ) : ℤ) = (s : ℤ) + 1 := by push_cast; ring
    rw [hcast, delayedConsensusSeq_succ]
    refine lt_convex_combo_of_witness hP w u hPwu (fun j ↦ ?_) ?_
    · refine horizonMin_le_delayedConsensusSeq_of_sub_le hP hτ xInit ?_ j
      have hτj : τ s w j ≤ τbar := hτ_bound s w j
      omega
    · have hτu : τ s w u ≤ τbar := hτ_bound s w u
      set t' : ℕ := s - τ s w u
      have heq : (s : ℤ) - (τ s w u : ℤ) = (t' : ℤ) := by omega
      have ht' : k + TauCeti.ArrowWalk.length p' * (τbar + 1) ≤ t' := by
        have : (TauCeti.ArrowWalk.length p' + 1) * (τbar + 1) =
            TauCeti.ArrowWalk.length p' * (τbar + 1) + τbar + 1 := by ring
        dsimp [t']
        omega
      rw [heq]
      exact ih ht'

/-- Strict lower contraction of the instantaneous network minimum after $D(\bar{\tau} + 1)$
steps under time-varying bounded delays when agents are not yet in instantaneous agreement. -/
theorem lemma_B3_lower [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {k k' : ℕ}
    (hnet : netMin (delayedConsensusSeq P τ xInit) k <
      netMax (delayedConsensusSeq P τ xInit) k)
    (hk' : k + G.diam * (τbar + 1) ≤ k') :
    horizonMin τbar (delayedConsensusSeq P τ xInit) k <
      netMin (delayedConsensusSeq P τ xInit) k' := by
  have hConn : G.IsStronglyConnected := (isTimeVaryingConsensusSetup_iff.mp hSetup).1
  obtain ⟨i₀, hi₀_eq⟩ := exists_eq_netMax (delayedConsensusSeq P τ xInit) k
  have hi₀ : horizonMin τbar (delayedConsensusSeq P τ xInit) k <
      delayedConsensusSeq P τ xInit (k : ℤ) i₀ := by
    calc
      horizonMin τbar (delayedConsensusSeq P τ xInit) k ≤
          netMin (delayedConsensusSeq P τ xInit) k :=
        horizonMin_le_netMin τbar (delayedConsensusSeq P τ xInit) k
      _ < netMax (delayedConsensusSeq P τ xInit) k := hnet
      _ = delayedConsensusSeq P τ xInit (k : ℤ) i₀ := hi₀_eq.symm
  obtain ⟨v, hv⟩ := exists_eq_netMin (delayedConsensusSeq P τ xInit) k'
  obtain ⟨p, _, hp_len⟩ := hConn.exists_isPath_length_eq_dist i₀ v
  have hdist : TauCeti.ArrowWalk.length p ≤ G.diam := hp_len ▸ hConn.dist_le_diam i₀ v
  have hwalk_le : k + TauCeti.ArrowWalk.length p * (τbar + 1) ≤ k' :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hdist) k) hk'
  rw [← hv]
  exact lemma_B3_lower_walk hSetup xInit hi₀ p hwalk_le

/-- Strict upper contraction of the instantaneous network maximum after $D(\bar{\tau} + 1)$
steps for fixed bounded delays. -/
theorem lemma_3_3_upper [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {k k' : ℕ}
    (hnet : netMin (fixedDelayConsensusSeq P τ xInit) k <
      netMax (fixedDelayConsensusSeq P τ xInit) k)
    (hk' : k + G.diam * (τbar + 1) ≤ k') :
    netMax (fixedDelayConsensusSeq P τ xInit) k' <
      horizonMax τbar (fixedDelayConsensusSeq P τ xInit) k := by
  rw [fixedDelayConsensusSeq_def] at hnet ⊢
  exact lemma_B3_upper hSetup.toTimeVarying xInit hnet hk'

/-- Strict lower contraction of the instantaneous network minimum after $D(\bar{\tau} + 1)$
steps for fixed bounded delays. -/
theorem lemma_3_3_lower [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {k k' : ℕ}
    (hnet : netMin (fixedDelayConsensusSeq P τ xInit) k <
      netMax (fixedDelayConsensusSeq P τ xInit) k)
    (hk' : k + G.diam * (τbar + 1) ≤ k') :
    horizonMin τbar (fixedDelayConsensusSeq P τ xInit) k <
      netMin (fixedDelayConsensusSeq P τ xInit) k' := by
  rw [fixedDelayConsensusSeq_def] at hnet ⊢
  exact lemma_B3_lower hSetup.toTimeVarying xInit hnet hk'

end WalkContraction

section EpochStrictMonotonicity

variable {V : Type*}

/-- Strict contraction of the global horizon maximum and minimum across a reset window of length
$T^* = D(1 + \bar{\tau}) + \bar{\tau}$ under time-varying bounded delays whenever agents are not
in instantaneous agreement at $l T^*$. -/
theorem theorem_3_1_timeVarying [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) (l : ℕ)
    (hnet : netMin (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar) <
      netMax (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar)) :
    horizonMax τbar (delayedConsensusSeq P τ xInit) ((l + 1) * horizonPeriod G τbar) <
      horizonMax τbar (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar) ∧
    horizonMin τbar (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar) <
      horizonMin τbar (delayedConsensusSeq P τ xInit) ((l + 1) * horizonPeriod G τbar) := by
  set x := delayedConsensusSeq P τ xInit
  have hstep_eq : (l + 1) * horizonPeriod G τbar =
      l * horizonPeriod G τbar + G.diam * (τbar + 1) + τbar := by
    rw [horizonPeriod_def]
    ring
  constructor
  · obtain ⟨j, r, hr, hjr⟩ := exists_eq_horizonMax τbar x ((l + 1) * horizonPeriod G τbar)
    set k' : ℕ := (l + 1) * horizonPeriod G τbar - r
    have hr_le : r ≤ (l + 1) * horizonPeriod G τbar := by rw [hstep_eq]; omega
    have hk'_eq : (((l + 1) * horizonPeriod G τbar : ℕ) : ℤ) - (r : ℤ) = (k' : ℤ) :=
      (Nat.cast_sub hr_le).symm
    have hk'_ge : l * horizonPeriod G τbar + G.diam * (τbar + 1) ≤ k' := by
      dsimp [k']
      omega
    calc
      horizonMax τbar x ((l + 1) * horizonPeriod G τbar) =
          x ((((l + 1) * horizonPeriod G τbar : ℕ) : ℤ) - (r : ℤ)) j := hjr.symm
      _ = x (k' : ℤ) j := by rw [hk'_eq]
      _ ≤ netMax x k' := le_netMax x k' j
      _ < horizonMax τbar x (l * horizonPeriod G τbar) :=
          lemma_B3_upper hSetup xInit hnet hk'_ge
  · obtain ⟨j, r, hr, hjr⟩ := exists_eq_horizonMin τbar x ((l + 1) * horizonPeriod G τbar)
    set k' : ℕ := (l + 1) * horizonPeriod G τbar - r
    have hr_le : r ≤ (l + 1) * horizonPeriod G τbar := by rw [hstep_eq]; omega
    have hk'_eq : (((l + 1) * horizonPeriod G τbar : ℕ) : ℤ) - (r : ℤ) = (k' : ℤ) :=
      (Nat.cast_sub hr_le).symm
    have hk'_ge : l * horizonPeriod G τbar + G.diam * (τbar + 1) ≤ k' := by
      dsimp [k']
      omega
    calc
      horizonMin τbar x (l * horizonPeriod G τbar) < netMin x k' :=
          lemma_B3_lower hSetup xInit hnet hk'_ge
      _ ≤ x (k' : ℤ) j := netMin_le x k' j
      _ = x ((((l + 1) * horizonPeriod G τbar : ℕ) : ℤ) - (r : ℤ)) j := by rw [hk'_eq]
      _ = horizonMin τbar x ((l + 1) * horizonPeriod G τbar) := hjr

/-- Strict contraction of the global horizon maximum and minimum across a reset window of length
$T^* = D(1 + \bar{\tau}) + \bar{\tau}$ for fixed bounded delays. -/
theorem theorem_3_1 [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) (l : ℕ)
    (hnet : netMin (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar) <
      netMax (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar)) :
    horizonMax τbar (fixedDelayConsensusSeq P τ xInit) ((l + 1) * horizonPeriod G τbar) <
      horizonMax τbar (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar) ∧
    horizonMin τbar (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar) <
      horizonMin τbar (fixedDelayConsensusSeq P τ xInit) ((l + 1) * horizonPeriod G τbar) := by
  rw [fixedDelayConsensusSeq_def] at hnet ⊢
  exact theorem_3_1_timeVarying hSetup.toTimeVarying xInit l hnet

/-- Strict enclosure of instantaneous network extrema at $(l + 1) T^*$ inside the prior horizon
interval $(m(l T^*), M(l T^*))$ under time-varying bounded delays. -/
theorem corollary_3_1_a_timeVarying [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) (l : ℕ)
    (hnet : netMin (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar) <
      netMax (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar)) :
    netMax (delayedConsensusSeq P τ xInit) ((l + 1) * horizonPeriod G τbar) <
      horizonMax τbar (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar) ∧
    horizonMin τbar (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar) <
      netMin (delayedConsensusSeq P τ xInit) ((l + 1) * horizonPeriod G τbar) := by
  obtain ⟨hmax, hmin⟩ := theorem_3_1_timeVarying hSetup xInit l hnet
  exact ⟨lt_of_le_of_lt (netMax_le_horizonMax τbar _ _) hmax,
    lt_of_lt_of_le hmin (horizonMin_le_netMin τbar _ _)⟩

/-- Strict enclosure of instantaneous network extrema at $(l + 1) T^*$ inside the prior horizon
interval $(m(l T^*), M(l T^*))$ for fixed bounded delays. -/
theorem corollary_3_1_a [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) (l : ℕ)
    (hnet : netMin (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar) <
      netMax (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar)) :
    netMax (fixedDelayConsensusSeq P τ xInit) ((l + 1) * horizonPeriod G τbar) <
      horizonMax τbar (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar) ∧
    horizonMin τbar (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar) <
      netMin (fixedDelayConsensusSeq P τ xInit) ((l + 1) * horizonPeriod G τbar) := by
  rw [fixedDelayConsensusSeq_def] at hnet ⊢
  exact corollary_3_1_a_timeVarying hSetup.toTimeVarying xInit l hnet

/-- Strict reduction of the instantaneous network spread at $(l + 1) T^*$ compared to the horizon
spread $M(l T^*) - m(l T^*)$ under time-varying bounded delays. -/
theorem corollary_3_1_b_timeVarying [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) (l : ℕ)
    (hnet : netMin (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar) <
      netMax (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar)) :
    netMax (delayedConsensusSeq P τ xInit) ((l + 1) * horizonPeriod G τbar) -
        netMin (delayedConsensusSeq P τ xInit) ((l + 1) * horizonPeriod G τbar) <
      horizonMax τbar (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar) -
        horizonMin τbar (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar) := by
  obtain ⟨hmax, hmin⟩ := corollary_3_1_a_timeVarying hSetup xInit l hnet
  linarith

/-- Strict reduction of the instantaneous network spread at $(l + 1) T^*$ compared to the horizon
spread $M(l T^*) - m(l T^*)$ for fixed bounded delays. -/
theorem corollary_3_1_b [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) (l : ℕ)
    (hnet : netMin (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar) <
      netMax (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar)) :
    netMax (fixedDelayConsensusSeq P τ xInit) ((l + 1) * horizonPeriod G τbar) -
        netMin (fixedDelayConsensusSeq P τ xInit) ((l + 1) * horizonPeriod G τbar) <
      horizonMax τbar (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar) -
        horizonMin τbar (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar) := by
  rw [fixedDelayConsensusSeq_def] at hnet ⊢
  exact corollary_3_1_b_timeVarying hSetup.toTimeVarying xInit l hnet

end EpochStrictMonotonicity

section AsymptoticConsensus

variable {V : Type*}

private noncomputable def compatibleEdgePairs [Fintype V] (G : Digraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e : V × V ↦ G.Adj e.2 e.1

private lemma compatibleEdgePairs_nonempty [Fintype V] [Nonempty V]
    {G : Digraph V} (hLoop : HasSelfLoops G) :
    (compatibleEdgePairs G).Nonempty := by
  classical
  refine ⟨(Classical.arbitrary V, Classical.arbitrary V), ?_⟩
  simp [compatibleEdgePairs, hasSelfLoops_iff.mp hLoop (Classical.arbitrary V)]

private noncomputable def minCompatibleWeight [Fintype V] [Nonempty V]
    (G : Digraph V) (P : Matrix V V ℝ) (hLoop : HasSelfLoops G) : ℝ :=
  (compatibleEdgePairs G).inf' (compatibleEdgePairs_nonempty hLoop) fun e : V × V ↦ P e.1 e.2

private lemma minCompatibleWeight_pos [Fintype V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} (hLoop : HasSelfLoops G)
    (hCompat : IsCompatibleWeight G P) :
    0 < minCompatibleWeight G P hLoop := by
  classical
  rw [minCompatibleWeight, Finset.lt_inf'_iff]
  intro e he
  have hadj : G.Adj e.2 e.1 := by simpa [compatibleEdgePairs] using he
  exact (hCompat.pos_iff e.1 e.2).mpr hadj

private lemma minCompatibleWeight_le_of_adj [Fintype V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} (hLoop : HasSelfLoops G) {u w : V} (hadj : G.Adj u w) :
    minCompatibleWeight G P hLoop ≤ P w u := by
  classical
  refine Finset.inf'_le (f := fun e : V × V ↦ P e.1 e.2) (b := (w, u)) ?_
  simp [compatibleEdgePairs, hadj]

private lemma minCompatibleWeight_le_one [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} (hLoop : HasSelfLoops G)
    (hP : P ∈ Matrix.rowStochastic ℝ V) :
    minCompatibleWeight G P hLoop ≤ 1 := by
  have v₀ := Classical.arbitrary V
  exact le_trans (minCompatibleWeight_le_of_adj hLoop (hasSelfLoops_iff.mp hLoop v₀))
    (Matrix.le_one_of_mem_rowStochastic hP)

private lemma walk_delayedConsensusSeq_le_weighted [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {k r₀ : ℕ} (hr₀ : r₀ ≤ τbar) (hk : 2 * τbar ≤ k)
    {j₀ v : V}
    (hj₀ : delayedConsensusSeq P τ xInit ((k : ℤ) - (r₀ : ℤ)) j₀ =
      horizonMin τbar (delayedConsensusSeq P τ xInit) k)
    (p : TauCeti.ArrowWalk G.AdjHom j₀ v) {δ : ℕ}
    (hδ : TauCeti.ArrowWalk.length p * (τbar + 1) ≤ δ) :
    delayedConsensusSeq P τ xInit (((k - r₀ + δ : ℕ) : ℤ)) v ≤
      (1 - (minCompatibleWeight G P (isTimeVaryingConsensusSetup_iff.mp hSetup).2.1) ^ δ) *
        horizonMax τbar (delayedConsensusSeq P τ xInit) (k - τbar) +
      (minCompatibleWeight G P (isTimeVaryingConsensusSetup_iff.mp hSetup).2.1) ^ δ *
        horizonMin τbar (delayedConsensusSeq P τ xInit) k := by
  obtain ⟨_, hLoop, hP, hCompat, hτ⟩ := isTimeVaryingConsensusSetup_iff.mp hSetup
  have hLoop' := hasSelfLoops_iff.mp hLoop
  obtain ⟨hτ_diag, hτ_bound⟩ := isBoundedDelay_iff.mp hτ
  set pMin := minCompatibleWeight G P hLoop
  set M := horizonMax τbar (delayedConsensusSeq P τ xInit) (k - τbar)
  set m := horizonMin τbar (delayedConsensusSeq P τ xInit) k
  have hpMin_pos : 0 < pMin := minCompatibleWeight_pos hLoop hCompat
  have hpMin_le_one : pMin ≤ 1 := minCompatibleWeight_le_one hLoop hP
  have hmM : m ≤ M := le_trans (horizonMin_le_horizonMax τbar (delayedConsensusSeq P τ xInit) k)
    (horizonMax_anti hP hτ xInit (Nat.sub_le k τbar))
  have hsub_τ : k - τbar + τbar = k := Nat.sub_add_cancel (by omega)
  have hsub_r : k - r₀ + r₀ = k := Nat.sub_add_cancel (by omega)
  have ht₀_cast : ((k - r₀ : ℕ) : ℤ) = (k : ℤ) - (r₀ : ℤ) := by omega
  induction p generalizing δ with
  | nil =>
    clear hδ
    induction δ with
    | zero =>
      simp only [Nat.add_zero, pow_zero, sub_self, zero_mul, one_mul, zero_add]
      rw [ht₀_cast]
      exact le_of_eq hj₀
    | succ δ ih =>
      have hcast : ((k - r₀ + (δ + 1) : ℕ) : ℤ) = ((k - r₀ + δ : ℕ) : ℤ) + 1 := by
        push_cast; ring
      rw [hcast, delayedConsensusSeq_succ, pow_succ']
      refine convex_combo_le_weighted hP j₀ j₀
        (minCompatibleWeight_le_of_adj hLoop (hLoop' j₀)) (pow_nonneg hpMin_pos.le δ) hmM
        (fun j ↦ ?_) ?_
      · refine delayedConsensusSeq_le_horizonMax_of_sub_le hP hτ xInit ?_ j
        have hτj : τ (k - r₀ + δ) j₀ j ≤ τbar := hτ_bound (k - r₀ + δ) j₀ j
        omega
      · rw [hτ_diag (k - r₀ + δ) j₀]
        simpa using ih
  | @cons u w p' e ih =>
    have hadj : G.Adj u w := e.down
    change (TauCeti.ArrowWalk.length p' + 1) * (τbar + 1) ≤ δ at hδ
    have hmul_ge : τbar + 1 ≤ (TauCeti.ArrowWalk.length p' + 1) * (τbar + 1) :=
      Nat.le_mul_of_pos_left (τbar + 1) (Nat.succ_pos _)
    have hδ_pos : 1 ≤ δ := by omega
    obtain ⟨δ', rfl⟩ := Nat.exists_eq_add_of_le hδ_pos
    rw [Nat.add_comm 1 δ'] at hδ ⊢
    have hcast : ((k - r₀ + (δ' + 1) : ℕ) : ℤ) = ((k - r₀ + δ' : ℕ) : ℤ) + 1 := by
      push_cast; ring
    rw [hcast, delayedConsensusSeq_succ, pow_succ']
    refine convex_combo_le_weighted hP w u
      (minCompatibleWeight_le_of_adj hLoop hadj) (pow_nonneg hpMin_pos.le δ') hmM
      (fun j ↦ ?_) ?_
    · refine delayedConsensusSeq_le_horizonMax_of_sub_le hP hτ xInit ?_ j
      have hτj : τ (k - r₀ + δ') w j ≤ τbar := hτ_bound (k - r₀ + δ') w j
      omega
    · have hτu : τ (k - r₀ + δ') w u ≤ τbar := hτ_bound (k - r₀ + δ') w u
      set δ'' : ℕ := δ' - τ (k - r₀ + δ') w u
      have heq : ((k - r₀ + δ' : ℕ) : ℤ) - (τ (k - r₀ + δ') w u : ℤ) =
          ((k - r₀ + δ'' : ℕ) : ℤ) := by omega
      have hδ''_ge : TauCeti.ArrowWalk.length p' * (τbar + 1) ≤ δ'' := by
        dsimp [δ'']
        have : (TauCeti.ArrowWalk.length p' + 1) * (τbar + 1) =
            TauCeti.ArrowWalk.length p' * (τbar + 1) + τbar + 1 := by ring
        omega
      have hδ''_le : δ'' ≤ δ' := Nat.sub_le _ _
      have hpow_le : pMin ^ δ' ≤ pMin ^ δ'' :=
        pow_le_pow_of_le_one hpMin_pos.le hpMin_le_one hδ''_le
      rw [heq]
      calc
        delayedConsensusSeq P τ xInit ((k - r₀ + δ'' : ℕ) : ℤ) u ≤
            (1 - pMin ^ δ'') * M + pMin ^ δ'' * m := ih hδ''_ge
        _ ≤ (1 - pMin ^ δ') * M + pMin ^ δ' * m := by
          have : 0 ≤ (pMin ^ δ'' - pMin ^ δ') * (M - m) :=
            mul_nonneg (sub_nonneg.mpr hpow_le) (sub_nonneg.mpr hmM)
          linarith

private lemma horizonMax_step_le_weighted [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {k : ℕ} (hk : 2 * τbar ≤ k) :
    horizonMax τbar (delayedConsensusSeq P τ xInit) (k + horizonPeriod G τbar) ≤
      (1 - (minCompatibleWeight G P (isTimeVaryingConsensusSetup_iff.mp hSetup).2.1) ^
          (horizonPeriod G τbar + τbar)) *
        horizonMax τbar (delayedConsensusSeq P τ xInit) (k - τbar) +
      (minCompatibleWeight G P (isTimeVaryingConsensusSetup_iff.mp hSetup).2.1) ^
          (horizonPeriod G τbar + τbar) *
        horizonMin τbar (delayedConsensusSeq P τ xInit) k := by
  obtain ⟨hConn, hLoop, hP, hCompat, hτ⟩ := isTimeVaryingConsensusSetup_iff.mp hSetup
  set pMin := minCompatibleWeight G P hLoop
  set M := horizonMax τbar (delayedConsensusSeq P τ xInit) (k - τbar)
  set m := horizonMin τbar (delayedConsensusSeq P τ xInit) k
  set T := horizonPeriod G τbar
  have hpMin_pos : 0 < pMin := minCompatibleWeight_pos hLoop hCompat
  have hpMin_le_one : pMin ≤ 1 := minCompatibleWeight_le_one hLoop hP
  have hmM : m ≤ M := le_trans (horizonMin_le_horizonMax τbar (delayedConsensusSeq P τ xInit) k)
    (horizonMax_anti hP hτ xInit (Nat.sub_le k τbar))
  obtain ⟨j₀, r₀, hr₀, hj₀⟩ := exists_eq_horizonMin τbar (delayedConsensusSeq P τ xInit) k
  rw [horizonMax_le_iff]
  intro v r hr
  obtain ⟨p, _, hp_len⟩ := hConn.exists_isPath_length_eq_dist j₀ v
  have hdist : TauCeti.ArrowWalk.length p ≤ G.diam := hp_len ▸ hConn.dist_le_diam j₀ v
  set δ : ℕ := r₀ + T - r
  have hT_def : T = G.diam * (1 + τbar) + τbar := horizonPeriod_def G τbar
  have heq : ((k + T : ℕ) : ℤ) - (r : ℤ) = ((k - r₀ + δ : ℕ) : ℤ) := by
    dsimp [δ]
    omega
  have hδ_ge : TauCeti.ArrowWalk.length p * (τbar + 1) ≤ δ := by
    have : TauCeti.ArrowWalk.length p * (τbar + 1) ≤ G.diam * (1 + τbar) := by
      have : τbar + 1 = 1 + τbar := Nat.add_comm τbar 1
      rw [this]
      exact Nat.mul_le_mul_right _ hdist
    dsimp [δ]
    omega
  have hδ_le : δ ≤ T + τbar := by
    dsimp [δ]
    omega
  have hpow_le : pMin ^ (T + τbar) ≤ pMin ^ δ :=
    pow_le_pow_of_le_one hpMin_pos.le hpMin_le_one hδ_le
  rw [heq]
  calc
    delayedConsensusSeq P τ xInit ((k - r₀ + δ : ℕ) : ℤ) v ≤
        (1 - pMin ^ δ) * M + pMin ^ δ * m :=
      walk_delayedConsensusSeq_le_weighted hSetup xInit hr₀ hk hj₀ p hδ_ge
    _ ≤ (1 - pMin ^ (T + τbar)) * M + pMin ^ (T + τbar) * m := by
      have : 0 ≤ (pMin ^ δ - pMin ^ (T + τbar)) * (M - m) :=
        mul_nonneg (sub_nonneg.mpr hpow_le) (sub_nonneg.mpr hmM)
      linarith

/-- Quantitative geometric contraction of the global horizon spread $M(4 l T^*) - m(4 l T^*)$
across reset windows of length $T^* = D(1 + \bar{\tau}) + \bar{\tau}$ under time-varying bounded
delays. -/
theorem exists_horizonSpread_contraction [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar) (xInit : ℕ → V → ℝ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ l : ℕ,
      horizonMax τbar (delayedConsensusSeq P τ xInit) (4 * l * horizonPeriod G τbar) -
          horizonMin τbar (delayedConsensusSeq P τ xInit) (4 * l * horizonPeriod G τbar) ≤
        ρ ^ l *
          (horizonMax τbar (delayedConsensusSeq P τ xInit) 0 -
            horizonMin τbar (delayedConsensusSeq P τ xInit) 0) := by
  obtain ⟨_, hLoop, hP, hCompat, hτ⟩ := isTimeVaryingConsensusSetup_iff.mp hSetup
  set pMin := minCompatibleWeight G P hLoop
  set T := horizonPeriod G τbar
  set ρ : ℝ := 1 - pMin ^ (T + τbar)
  have hpMin_pos : 0 < pMin := minCompatibleWeight_pos hLoop hCompat
  have hpMin_le_one : pMin ≤ 1 := minCompatibleWeight_le_one hLoop hP
  have hρ_nonneg : 0 ≤ ρ := sub_nonneg.mpr (pow_le_one₀ hpMin_pos.le hpMin_le_one)
  have hρ_lt_one : ρ < 1 := sub_lt_self 1 (pow_pos hpMin_pos _)
  refine ⟨ρ, hρ_nonneg, hρ_lt_one, fun l ↦ ?_⟩
  set x := delayedConsensusSeq P τ xInit
  induction l with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_mul, pow_zero, one_mul, le_refl]
  | succ l ih =>
    have hT_ge : τbar ≤ T := by
      have := horizonPeriod_def G τbar
      omega
    set k : ℕ := 4 * l * T + 2 * T
    have hk_ge : 2 * τbar ≤ k := by
      dsimp [k]
      omega
    have hk_sub_ge : 4 * l * T ≤ k - τbar := by
      dsimp [k]
      omega
    have hk_add_le : k + T ≤ 4 * (l + 1) * T := by
      dsimp [k]
      have : 4 * (l + 1) * T = 4 * l * T + 4 * T := by ring
      omega
    have hmax_le := horizonMax_step_le_weighted hSetup xInit hk_ge
    have hmin_ge : horizonMin τbar x k ≤ horizonMin τbar x (k + T) :=
      horizonMin_mono hP hτ xInit (Nat.le_add_right k T)
    have hmin_sub : horizonMin τbar x (k - τbar) ≤ horizonMin τbar x k :=
      horizonMin_mono hP hτ xInit (Nat.sub_le k τbar)
    have hstep_spread :
        horizonMax τbar x (k + T) - horizonMin τbar x (k + T) ≤
          ρ * (horizonMax τbar x (k - τbar) - horizonMin τbar x (k - τbar)) := by
      have h1 : horizonMax τbar x (k + T) - horizonMin τbar x (k + T) ≤
          ρ * (horizonMax τbar x (k - τbar) - horizonMin τbar x k) := by
        dsimp [ρ, pMin, T] at hmax_le ⊢
        linarith
      have h2 : ρ * (horizonMax τbar x (k - τbar) - horizonMin τbar x k) ≤
          ρ * (horizonMax τbar x (k - τbar) - horizonMin τbar x (k - τbar)) :=
        mul_le_mul_of_nonneg_left (by linarith) hρ_nonneg
      exact le_trans h1 h2
    have hleft :
        horizonMax τbar x (4 * (l + 1) * T) - horizonMin τbar x (4 * (l + 1) * T) ≤
          horizonMax τbar x (k + T) - horizonMin τbar x (k + T) := by
      have h1 := horizonMax_anti hP hτ xInit hk_add_le
      have h2 := horizonMin_mono hP hτ xInit hk_add_le
      linarith
    have hright :
        horizonMax τbar x (k - τbar) - horizonMin τbar x (k - τbar) ≤
          horizonMax τbar x (4 * l * T) - horizonMin τbar x (4 * l * T) := by
      have h1 := horizonMax_anti hP hτ xInit hk_sub_ge
      have h2 := horizonMin_mono hP hτ xInit hk_sub_ge
      linarith
    calc
      horizonMax τbar x (4 * (l + 1) * T) - horizonMin τbar x (4 * (l + 1) * T) ≤
          horizonMax τbar x (k + T) - horizonMin τbar x (k + T) := hleft
      _ ≤ ρ * (horizonMax τbar x (k - τbar) - horizonMin τbar x (k - τbar)) := hstep_spread
      _ ≤ ρ * (horizonMax τbar x (4 * l * T) - horizonMin τbar x (4 * l * T)) :=
        mul_le_mul_of_nonneg_left hright hρ_nonneg
      _ ≤ ρ * (ρ ^ l * (horizonMax τbar x 0 - horizonMin τbar x 0)) :=
        mul_le_mul_of_nonneg_left ih hρ_nonneg
      _ = ρ ^ (l + 1) * (horizonMax τbar x 0 - horizonMin τbar x 0) := by
        rw [pow_succ']
        ring

/-- Asymptotic consensus under time-varying bounded delays for an arbitrary initial history
buffer `xInit`. -/
theorem theorem_2_1_timeVarying [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar) (xInit : ℕ → V → ℝ) :
    ∃ α : ℝ, ∀ i : V,
      Tendsto (fun k : ℕ ↦ delayedConsensusSeq P τ xInit (k : ℤ) i) atTop (𝓝 α) := by
  obtain ⟨_, _, hP, _, hτ⟩ := isTimeVaryingConsensusSetup_iff.mp hSetup
  obtain ⟨ρ, hρ_nonneg, hρ_lt_one, hspread⟩ := exists_horizonSpread_contraction hSetup xInit
  set x := delayedConsensusSeq P τ xInit
  set T := horizonPeriod G τbar
  set Mseq : ℕ → ℝ := fun l ↦ horizonMax τbar x (4 * l * T)
  set mseq : ℕ → ℝ := fun l ↦ horizonMin τbar x (4 * l * T)
  have hM_anti : Antitone Mseq := fun a b hab ↦
    horizonMax_anti hP hτ xInit (Nat.mul_le_mul_right T (Nat.mul_le_mul_left 4 hab))
  have hm_mono : Monotone mseq := fun a b hab ↦
    horizonMin_mono hP hτ xInit (Nat.mul_le_mul_right T (Nat.mul_le_mul_left 4 hab))
  have hM_bdd : BddBelow (Set.range Mseq) := by
    refine ⟨mseq 0, ?_⟩
    rintro _ ⟨l, rfl⟩
    exact le_trans (hm_mono (Nat.zero_le l)) (horizonMin_le_horizonMax τbar x (4 * l * T))
  set α : ℝ := ⨅ l : ℕ, Mseq l
  have hM_tendsto : Tendsto Mseq atTop (𝓝 α) := tendsto_atTop_ciInf hM_anti hM_bdd
  have hdiff_tendsto : Tendsto (fun l : ℕ ↦ Mseq l - mseq l) atTop (𝓝 0) := by
    have hgeom : Tendsto (fun l : ℕ ↦ ρ ^ l * (Mseq 0 - mseq 0)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one).mul_const
        (Mseq 0 - mseq 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun l ↦ sub_nonneg.mpr (horizonMin_le_horizonMax τbar x (4 * l * T))) (fun l ↦ ?_)
    simpa [Mseq, mseq, T] using hspread l
  have hm_tendsto : Tendsto mseq atTop (𝓝 α) := by
    have heq : mseq = fun l ↦ Mseq l - (Mseq l - mseq l) := by
      ext l
      ring
    rw [heq]
    simpa using hM_tendsto.sub hdiff_tendsto
  refine ⟨α, fun i ↦ ?_⟩
  set P₀ : ℕ := 4 * T + 1
  have hdiv_tendsto : Tendsto (fun k : ℕ ↦ k / P₀) atTop atTop :=
    Nat.tendsto_div_const_atTop (Nat.succ_ne_zero (4 * T))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hm_tendsto.comp hdiv_tendsto) (hM_tendsto.comp hdiv_tendsto) (fun k ↦ ?_) (fun k ↦ ?_)
  · have hk_ge : 4 * (k / P₀) * T ≤ k := by
      calc
        4 * (k / P₀) * T = (k / P₀) * (4 * T) := by ring
        _ ≤ (k / P₀) * P₀ := Nat.mul_le_mul_left (k / P₀) (Nat.le_succ (4 * T))
        _ ≤ k := Nat.div_mul_le_self k P₀
    exact lemma_B1_lower hP hτ xInit hk_ge i
  · have hk_ge : 4 * (k / P₀) * T ≤ k := by
      calc
        4 * (k / P₀) * T = (k / P₀) * (4 * T) := by ring
        _ ≤ (k / P₀) * P₀ := Nat.mul_le_mul_left (k / P₀) (Nat.le_succ (4 * T))
        _ ≤ k := Nat.div_mul_le_self k P₀
    exact lemma_B1_upper hP hτ xInit hk_ge i

/-- Asymptotic consensus under fixed bounded communication delays on a strongly connected
digraph with self-loops and compatible row-stochastic weights. -/
theorem theorem_2_1 [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsConsensusSetup G P τ τbar) :
    AchievesConsensus P τ := by
  rw [achievesConsensus_def]
  intro x0
  obtain ⟨α, hα⟩ := theorem_2_1_timeVarying hSetup.toTimeVarying (constPastInit x0)
  refine ⟨α, fun i ↦ ?_⟩
  rw [fixedDelayConsensusSeq_def]
  exact hα i

/-- Convergence of the global horizon maximum $M(k)$ to $\alpha$ whenever every agent state
$x_i(k)$ converges to $\alpha$. -/
theorem tendsto_horizonMax_of_tendsto [Fintype V] [Nonempty V]
    {x : ℤ → V → ℝ} {τbar : ℕ} {α : ℝ}
    (hx : ∀ i : V, Tendsto (fun k : ℕ ↦ x (k : ℤ) i) atTop (𝓝 α)) :
    Tendsto (fun k : ℕ ↦ horizonMax τbar x k) atTop (𝓝 α) := by
  simp_rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  choose N hN using fun j ↦ hx j ε hε
  refine ⟨Finset.univ.sup N + τbar, fun k hk ↦ ?_⟩
  obtain ⟨j, r, hr, hjr⟩ := exists_eq_horizonMax τbar x k
  have hk_sub : ((k : ℤ) - (r : ℤ)) = ((k - r : ℕ) : ℤ) := by omega
  have hkr_ge : N j ≤ k - r := by
    have hNj : N j ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ j)
    omega
  rw [← hjr, hk_sub]
  exact hN j (k - r) hkr_ge

/-- Convergence of the global horizon minimum $m(k)$ to $\alpha$ whenever every agent state
$x_i(k)$ converges to $\alpha$. -/
theorem tendsto_horizonMin_of_tendsto [Fintype V] [Nonempty V]
    {x : ℤ → V → ℝ} {τbar : ℕ} {α : ℝ}
    (hx : ∀ i : V, Tendsto (fun k : ℕ ↦ x (k : ℤ) i) atTop (𝓝 α)) :
    Tendsto (fun k : ℕ ↦ horizonMin τbar x k) atTop (𝓝 α) := by
  simp_rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  choose N hN using fun j ↦ hx j ε hε
  refine ⟨Finset.univ.sup N + τbar, fun k hk ↦ ?_⟩
  obtain ⟨j, r, hr, hjr⟩ := exists_eq_horizonMin τbar x k
  have hk_sub : ((k : ℤ) - (r : ℤ)) = ((k - r : ℕ) : ℤ) := by omega
  have hkr_ge : N j ≤ k - r := by
    have hNj : N j ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ j)
    omega
  rw [← hjr, hk_sub]
  exact hN j (k - r) hkr_ge

/-- Asymptotic convergence of sampled horizon extrema $M(l T^*)$, $m(l T^*)$, and horizon spread
$M(l T^*) - m(l T^*)$ under time-varying bounded delays. -/
theorem corollary_3_2_timeVarying [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : ℕ → V → V → ℕ} {τbar : ℕ}
    (hSetup : IsTimeVaryingConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {α : ℝ}
    (hx : ∀ i : V,
      Tendsto (fun k : ℕ ↦ delayedConsensusSeq P τ xInit (k : ℤ) i) atTop (𝓝 α)) :
    Tendsto (fun l : ℕ ↦
        horizonMax τbar (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar)) atTop (𝓝 α) ∧
      Tendsto (fun l : ℕ ↦
        horizonMin τbar (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar)) atTop (𝓝 α) ∧
      Tendsto (fun l : ℕ ↦
        horizonMax τbar (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar) -
          horizonMin τbar (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar))
        atTop (𝓝 0) := by
  by_cases hT : 0 < horizonPeriod G τbar
  · have hmul : Tendsto (fun l : ℕ ↦ l * horizonPeriod G τbar) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun l hl ↦ le_trans hl (Nat.le_mul_of_pos_right l hT)⟩
    have hM := (tendsto_horizonMax_of_tendsto (τbar := τbar) hx).comp hmul
    have hm := (tendsto_horizonMin_of_tendsto (τbar := τbar) hx).comp hmul
    refine ⟨hM, hm, ?_⟩
    simpa using hM.sub hm
  · have hT0 : horizonPeriod G τbar = 0 := Nat.eq_zero_of_not_pos hT
    have hT_def := horizonPeriod_def G τbar
    have hτ0 : τbar = 0 := by omega
    have hdiam0 : G.diam = 0 := by
      have : G.diam * (1 + τbar) = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with hd | h1
      · exact hd
      · omega
    have hConn : G.IsStronglyConnected := (isTimeVaryingConsensusSetup_iff.mp hSetup).1
    have hsub : Subsingleton V := ⟨fun u v ↦ (hConn.dist_eq_zero_iff).mp
      (Nat.eq_zero_of_le_zero (hdiam0 ▸ hConn.dist_le_diam u v))⟩
    set v₀ := Classical.arbitrary V
    have hmax_pt : ∀ k : ℕ,
        horizonMax τbar (delayedConsensusSeq P τ xInit) k =
          delayedConsensusSeq P τ xInit (k : ℤ) v₀ := by
      intro k
      obtain ⟨j, r, hr, hjr⟩ := exists_eq_horizonMax τbar (delayedConsensusSeq P τ xInit) k
      have hr0 : r = 0 := by omega
      have hjv : j = v₀ := Subsingleton.elim j v₀
      subst hr0 hjv
      simpa using hjr.symm
    have hmin_pt : ∀ k : ℕ,
        horizonMin τbar (delayedConsensusSeq P τ xInit) k =
          delayedConsensusSeq P τ xInit (k : ℤ) v₀ := by
      intro k
      obtain ⟨j, r, hr, hjr⟩ := exists_eq_horizonMin τbar (delayedConsensusSeq P τ xInit) k
      have hr0 : r = 0 := by omega
      have hjv : j = v₀ := Subsingleton.elim j v₀
      subst hr0 hjv
      simpa using hjr.symm
    obtain ⟨_, _, hP, _, hτ⟩ := isTimeVaryingConsensusSetup_iff.mp hSetup
    have hconst_pt : ∀ k : ℕ,
        delayedConsensusSeq P τ xInit (k : ℤ) v₀ = delayedConsensusSeq P τ xInit 0 v₀ := by
      intro k
      apply le_antisymm
      · calc
          delayedConsensusSeq P τ xInit (k : ℤ) v₀ =
              horizonMax τbar (delayedConsensusSeq P τ xInit) k := (hmax_pt k).symm
          _ ≤ horizonMax τbar (delayedConsensusSeq P τ xInit) 0 :=
              horizonMax_anti hP hτ xInit (Nat.zero_le k)
          _ = delayedConsensusSeq P τ xInit 0 v₀ := by simpa using hmax_pt 0
      · calc
          delayedConsensusSeq P τ xInit 0 v₀ =
              horizonMin τbar (delayedConsensusSeq P τ xInit) 0 := by simpa using (hmin_pt 0).symm
          _ ≤ horizonMin τbar (delayedConsensusSeq P τ xInit) k :=
              horizonMin_mono hP hτ xInit (Nat.zero_le k)
          _ = delayedConsensusSeq P τ xInit (k : ℤ) v₀ := hmin_pt k
    have hα_eq : delayedConsensusSeq P τ xInit 0 v₀ = α := by
      refine tendsto_nhds_unique (f := fun k : ℕ ↦ delayedConsensusSeq P τ xInit (k : ℤ) v₀)
        (l := atTop) ?_ (hx v₀)
      simp_rw [hconst_pt]
      exact tendsto_const_nhds
    have hM_const : ∀ l : ℕ,
        horizonMax τbar (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar) = α := by
      intro l
      rw [hmax_pt, hconst_pt, hα_eq]
    have hm_const : ∀ l : ℕ,
        horizonMin τbar (delayedConsensusSeq P τ xInit) (l * horizonPeriod G τbar) = α := by
      intro l
      rw [hmin_pt, hconst_pt, hα_eq]
    simp_rw [hM_const, hm_const, sub_self]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

/-- Asymptotic convergence of sampled horizon extrema $M(l T^*)$, $m(l T^*)$, and horizon spread
$M(l T^*) - m(l T^*)$ for fixed bounded delays. -/
theorem corollary_3_2 [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {P : Matrix V V ℝ} {τ : V → V → ℕ} {τbar : ℕ}
    (hSetup : IsConsensusSetup G P τ τbar)
    (xInit : ℕ → V → ℝ) {α : ℝ}
    (hx : ∀ i : V,
      Tendsto (fun k : ℕ ↦ fixedDelayConsensusSeq P τ xInit (k : ℤ) i) atTop (𝓝 α)) :
    Tendsto (fun l : ℕ ↦
        horizonMax τbar (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar)) atTop (𝓝 α) ∧
      Tendsto (fun l : ℕ ↦
        horizonMin τbar (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar)) atTop (𝓝 α) ∧
      Tendsto (fun l : ℕ ↦
        horizonMax τbar (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar) -
          horizonMin τbar (fixedDelayConsensusSeq P τ xInit) (l * horizonPeriod G τbar))
        atTop (𝓝 0) := by
  rw [fixedDelayConsensusSeq_def] at hx ⊢
  exact corollary_3_2_timeVarying hSetup.toTimeVarying xInit hx

end AsymptoticConsensus

end Papers.arxiv_1701_00021
