module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Petkus, "MultiTable: A Faster Hash
   Table at any Physical Load Factor up to and Including One", arXiv:2609.39233 (v1),
   https://arxiv.org/abs/2609.39233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2609_39233.CascadeChain

import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Perfect Multilevel Hash Table Construction, Saturation, Lookup Cost, and Churn

Formalizes Section 3.2 (: Definition 1 ,
, , Theorem 1 ,
Proposition 2 , ) and Appendix E (:
per-step churn reachability/overflow product formulas `Multitable.tex:2113-2118` and saturated
first-replacement failure probability `Multitable.tex:2144-2152`) of Maksym Petkus, *MultiTable: A
Faster Hash Table at any Physical Load Factor up to and Including One* (`arXiv:2609.39233v1`).

## Main declarations

- `perfectFeasibleSet`, `perfectNextBuckets`, `perfectLevels`, `perfectDepth`,
  `perfectBucketCounts`, `perfectPlannedInput`, `perfectTable_capacity_eq`, `perfectDepth_le_div`
- `exists_bucketOccupancy_lt_of_lt_mul`, `IsUniformHashFamily.pigeonhole_underfull`,
  `perfectTable_saturated_prob_ge`, `perfectTable_on_saturated`,
  `perfectTable_lookup_on_saturated`, `perfectTable_cond_expected_lookup_cost`
- `storedFullBuckets`, `measureReal_churn_reach_and_overflow`,
  `measureReal_cascade_reach_and_overflow`, `saturatedReplacementAcceptEvent`,
  `AllLevelsSaturated.measureReal_replacement_accept_and_overflow`,
  `perfectTable_replacement_accept_and_overflow`, `exists_nontrivial_perfectTable_witness`

## Source correspondence

- `Multitable.tex` (`arXiv:2609.39233v1`):
  - , , , `549-556`:
    `perfectFeasibleSet`, `exists_bucketOccupancy_lt_of_lt_mul`,
    `not_mul_binomOccupancyCdf_le_of_div_lt`, `perfectNextBuckets`, `perfectDepth`,
    `perfectBucketCounts`, `perfectPlannedInput`, `perfectDepth_le_div`, `perfectTable_step_eq`,
    `perfectTable_last_eq`, `perfectTable_capacity_eq`.
  - : `perfectTable_saturated_prob_ge`, `perfectTable_on_saturated`.
  - , : `AllLevelsSaturated.mean_lookupProbeCount_eq`,
    `perfectTable_lookup_on_saturated`, `perfectTable_cond_expected_lookup_cost`.
  -  (`Multitable.tex:2113-2118`, `2144-2152`): `storedFullBuckets`,
    `measureReal_churn_reach_and_overflow`, `measureReal_cascade_reach_and_overflow`,
    `AllLevelsSaturated.measureReal_replacement_accept_and_overflow`,
    `perfectTable_replacement_accept_and_overflow`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_39233

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory unitInterval

/-! ### 1. Perfect Construction, Pigeonhole Exclusion, and Capacity Telescoping -/

/-- Candidate bucket counts $1 \le n \le \lfloor o / s \rfloor - 1$ with
$n\,F(s - 1; o, 1/n) \le \delta$. -/
def perfectFeasibleSet (s o : ℕ) (δ : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (o / s - 1)).filter fun n : ℕ ↦ (n : ℝ) * binomOccupancyCdf (s - 1) o n ≤ δ
theorem perfectFeasibleSet_def (s o : ℕ) (δ : ℝ) : perfectFeasibleSet s o δ =
    (Finset.Icc 1 (o / s - 1)).filter fun n : ℕ ↦ (n : ℝ) * binomOccupancyCdf (s - 1) o n ≤ δ :=
  (rfl)
@[simp] theorem mem_perfectFeasibleSet {s o n : ℕ} {δ : ℝ} : n ∈ perfectFeasibleSet s o δ ↔
    (1 ≤ n ∧ n ≤ o / s - 1) ∧ (n : ℝ) * binomOccupancyCdf (s - 1) o n ≤ δ := by
  rw [perfectFeasibleSet_def, Finset.mem_filter, Finset.mem_Icc]
/-- When $1 \le s$, $0 \le \delta$, and $2s \le o$, $n = 1$ lies in `perfectFeasibleSet s o δ`. -/
theorem one_mem_perfectFeasibleSet {s o : ℕ} {δ : ℝ} (hs : 1 ≤ s) (hδ : 0 ≤ δ) (ho : 2 * s ≤ o) :
    1 ∈ perfectFeasibleSet s o δ := by
  have hdiv : 2 ≤ o / s := (Nat.le_div_iff_mul_le hs).mpr (by linarith)
  rw [mem_perfectFeasibleSet, binomOccupancyCdf_one_eq_zero hs (by omega)]
  exact ⟨⟨le_refl 1, by omega⟩, by simpa using hδ⟩
/-- Nonemptiness of `perfectFeasibleSet s o δ` whenever $1 \le s$, $0 < \delta$, and $2s \le o$. -/
theorem perfectFeasibleSet_nonempty {s o : ℕ} {δ : ℝ} (hs : 1 ≤ s) (hδ : 0 < δ) (ho : 2 * s ≤ o) :
    (perfectFeasibleSet s o δ).Nonempty := ⟨1, one_mem_perfectFeasibleSet hs hδ.le ho⟩

/-- Deterministic pigeonhole principle: if $o < s n$, at least one bucket receives $< s$ keys. -/
theorem exists_bucketOccupancy_lt_of_lt_mul {Ω : Type*} {o n s : ℕ} (h : Fin o → Ω → Fin n)
    (hsn : o < s * n) (ω : Ω) : ∃ b : Fin n, bucketOccupancy h b ω < s := by
  by_contra h_all; push Not at h_all
  have hsum : ∑ _b : Fin n, s ≤ ∑ b : Fin n, bucketOccupancy h b ω :=
    Finset.sum_le_sum fun b _ ↦ h_all b
  rw [sum_bucketOccupancy_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.mul_comm] at hsum; omega

/-- Expected underfull bucket count lower bound: for $1 \le s$ and $o < s n$,
$1 \le n\,F(s - 1; o, 1/n)$. -/
theorem one_le_mul_binomOccupancyCdf_of_lt_mul {s o n : ℕ} (hs : 1 ≤ s) (hsn : o < s * n) :
    1 ≤ (n : ℝ) * binomOccupancyCdf (s - 1) o n := by
  have hn : 1 ≤ n := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hsn
  have hhc := isUniformHashFamily_canonical o hn
  let _ : IsProbabilityMeasure (canonicalSingleLevelMeasure o n) := hhc.isProbabilityMeasure
  rw [← integral_count_le_eq hhc hs]
  have hpt : ∀ x : CanonicalSingleLevelSpace o n, (1 : ℝ) ≤
      ∑ b : Fin n, if bucketOccupancy (fun j y ↦ y j) b x ≤ s - 1 then (1 : ℝ) else 0 := fun x ↦ by
    rcases exists_bucketOccupancy_lt_of_lt_mul (fun j (y : CanonicalSingleLevelSpace o n) ↦ y j)
      hsn x with ⟨b₀, hb₀⟩
    have hle := Finset.single_le_sum
      (f := fun b : Fin n ↦ if bucketOccupancy (fun j y ↦ y j) b x ≤ s - 1 then (1 : ℝ) else 0)
      (fun _ _ ↦ by positivity) (Finset.mem_univ b₀)
    simp only [show bucketOccupancy (fun j (y : CanonicalSingleLevelSpace o n) ↦ y j) b₀ x ≤ s - 1
      by omega, ↓reduceIte] at hle; exact hle
  simpa using integral_mono (μ := canonicalSingleLevelMeasure o n)
    (integrable_const (1 : ℝ)) Integrable.of_finite hpt

/-- Under any uniform hash family with $1 \le s$ and $o < s n$, every realization has an underfull
bucket and the expected underfull bucket count is at least $1$. -/
theorem IsUniformHashFamily.pigeonhole_underfull {Ω : Type*} [MeasurableSpace Ω] {o n s : ℕ}
    {h : Fin o → Ω → Fin n} {P : Measure Ω} (hh : IsUniformHashFamily h P) (hs : 1 ≤ s)
    (hsn : o < s * n) : (∀ ω : Ω, ∃ b : Fin n, bucketOccupancy h b ω < s) ∧
      1 ≤ ∫ ω, (∑ b : Fin n, if bucketOccupancy h b ω ≤ s - 1 then (1 : ℝ) else 0) ∂P ∧
      1 ≤ (n : ℝ) * binomOccupancyCdf (s - 1) o n := by
  have h1 := one_le_mul_binomOccupancyCdf_of_lt_mul hs hsn
  exact ⟨exists_bucketOccupancy_lt_of_lt_mul h hsn, by rwa [integral_count_le_eq hh hs], h1⟩

/-- For $\delta < 1$ and $1 \le s$, every $n > \lfloor o / s \rfloor$ violates
$n\,F(s - 1; o, 1/n) \le \delta$. -/
theorem not_mul_binomOccupancyCdf_le_of_div_lt {s o n : ℕ} {δ : ℝ} (hs : 1 ≤ s) (hδ : δ < 1)
    (hn : o / s < n) : ¬ ((n : ℝ) * binomOccupancyCdf (s - 1) o n ≤ δ) := by
  have hsn : o < s * n := by linarith [(Nat.div_lt_iff_lt_mul hs).mp hn]
  linarith [one_le_mul_binomOccupancyCdf_of_lt_mul hs hsn]

/-- Largest feasible bucket count $n_i$ for load $o$, bucket size $s$, and budget $\delta$. -/
def perfectNextBuckets (s o : ℕ) (δ : ℝ) : ℕ :=
  if h : (perfectFeasibleSet s o δ).Nonempty then (perfectFeasibleSet s o δ).max' h else 1
theorem perfectNextBuckets_def (s o : ℕ) (δ : ℝ) : perfectNextBuckets s o δ =
    if h : (perfectFeasibleSet s o δ).Nonempty then (perfectFeasibleSet s o δ).max' h else 1 :=
  (rfl)
/-- `perfectNextBuckets s o δ` is always at least $1$. -/
theorem one_le_perfectNextBuckets (s o : ℕ) (δ : ℝ) : 1 ≤ perfectNextBuckets s o δ := by
  rw [perfectNextBuckets_def]; split_ifs with h
  · exact (mem_perfectFeasibleSet.mp ((perfectFeasibleSet s o δ).max'_mem h)).1.1
  · exact le_refl 1
/-- When $1 \le s$ and $2s \le o$, `perfectNextBuckets s o δ ≤ o / s - 1`. -/
theorem perfectNextBuckets_le_div_sub_one {s o : ℕ} (hs : 1 ≤ s) (δ : ℝ) (ho : 2 * s ≤ o) :
    perfectNextBuckets s o δ ≤ o / s - 1 := by
  rw [perfectNextBuckets_def]; split_ifs with h
  · exact (mem_perfectFeasibleSet.mp ((perfectFeasibleSet s o δ).max'_mem h)).1.2
  · have : 2 ≤ o / s := (Nat.le_div_iff_mul_le hs).mpr (by linarith)
    omega
/-- Membership of `perfectNextBuckets s o δ` in `perfectFeasibleSet s o δ`. -/
theorem perfectNextBuckets_mem_feasible {s o : ℕ} {δ : ℝ} (hs : 1 ≤ s) (hδ : 0 < δ)
    (ho : 2 * s ≤ o) : perfectNextBuckets s o δ ∈ perfectFeasibleSet s o δ := by
  have hne := perfectFeasibleSet_nonempty hs hδ ho
  rw [perfectNextBuckets_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact (perfectFeasibleSet s o δ).max'_mem hne
/-- Underfull budget bound $n\,F(s - 1; o, 1/n) \le \delta$ for `perfectNextBuckets s o δ`. -/
theorem perfectNextBuckets_cdf_le {s o : ℕ} {δ : ℝ} (hs : 1 ≤ s) (hδ : 0 < δ) (ho : 2 * s ≤ o) :
    (perfectNextBuckets s o δ : ℝ) * binomOccupancyCdf (s - 1) o (perfectNextBuckets s o δ) ≤ δ :=
  (mem_perfectFeasibleSet.mp (perfectNextBuckets_mem_feasible hs hδ ho)).2
/-- Maximality of `perfectNextBuckets s o δ` over `perfectFeasibleSet s o δ`. -/
theorem le_perfectNextBuckets {s o n : ℕ} {δ : ℝ} (hn : n ∈ perfectFeasibleSet s o δ) :
    n ≤ perfectNextBuckets s o δ := by
  rw [perfectNextBuckets_def, dite_eq_left_of_eq_true (eq_true ⟨n, hn⟩)]
  exact Finset.le_max' _ n hn

/-- Recursive list of `(plannedIncoming, bucketCount)` pairs `(o_i, n_i)` for the perfect table. -/
def perfectLevels (s : ℕ) (δ : ℝ) (o : ℕ) : List (ℕ × ℕ) :=
  if s = 0 ∨ o ≤ s then [(o, 1)]
  else (o, perfectNextBuckets s o δ) :: perfectLevels s δ (o - s * perfectNextBuckets s o δ)
termination_by o
decreasing_by have := Nat.mul_pos (by omega : 0 < s) (one_le_perfectNextBuckets s o δ); omega
theorem perfectLevels_of_le {s o : ℕ} (δ : ℝ) (h : s = 0 ∨ o ≤ s) :
    perfectLevels s δ o = [(o, 1)] := by rw [perfectLevels]; simp [h]
theorem perfectLevels_of_lt {s o : ℕ} (δ : ℝ) (hs : 1 ≤ s) (ho : s < o) : perfectLevels s δ o =
    (o, perfectNextBuckets s o δ) :: perfectLevels s δ (o - s * perfectNextBuckets s o δ) := by
  rw [perfectLevels]; simp [show ¬ (s = 0 ∨ o ≤ s) by omega]
theorem perfectLevels_ne_nil (s : ℕ) (δ : ℝ) (o : ℕ) : perfectLevels s δ o ≠ [] := by
  by_cases h : s = 0 ∨ o ≤ s
  · simp [perfectLevels_of_le δ h]
  · push Not at h; simp [perfectLevels_of_lt δ (by omega) h.2]

/-- Total depth $L \ge 1$ of the perfect multilevel hash table for $q$ keys. -/
def perfectDepth (s : ℕ) (δ : ℝ) (q : ℕ) : ℕ := (perfectLevels s δ q).length
theorem perfectDepth_def (s : ℕ) (δ : ℝ) (q : ℕ) :
    perfectDepth s δ q = (perfectLevels s δ q).length := (rfl)
/-- Bucket count $n_i$ allocated at level $i$ of the perfect multilevel hash table. -/
def perfectBucketCounts (s : ℕ) (δ : ℝ) (q : ℕ) (i : Fin (perfectDepth s δ q)) : ℕ :=
  ((perfectLevels s δ q)[i.1]).2
theorem perfectBucketCounts_def (s : ℕ) (δ : ℝ) (q : ℕ) (i : Fin (perfectDepth s δ q)) :
    perfectBucketCounts s δ q i =
      ((perfectLevels s δ q)[i.1]'(by rw [← perfectDepth_def]; exact i.2)).2 := (rfl)
/-- Planned incoming key count $o_i$ reaching level $i$ of the perfect multilevel hash table. -/
def perfectPlannedInput (s : ℕ) (δ : ℝ) (q : ℕ) (i : Fin (perfectDepth s δ q)) : ℕ :=
  ((perfectLevels s δ q)[i.1]).1
theorem perfectPlannedInput_def (s : ℕ) (δ : ℝ) (q : ℕ) (i : Fin (perfectDepth s δ q)) :
    perfectPlannedInput s δ q i =
      ((perfectLevels s δ q)[i.1]'(by rw [← perfectDepth_def]; exact i.2)).1 := (rfl)
/-- The perfect multilevel table always has at least one level ($1 \le L$). -/
theorem one_le_perfectDepth (s : ℕ) (δ : ℝ) (q : ℕ) : 1 ≤ perfectDepth s δ q :=
  List.length_pos_of_ne_nil (perfectLevels_ne_nil s δ q)
/-- `NeZero` instance for `perfectDepth s δ q`. -/
instance instNeZeroPerfectDepth (s : ℕ) (δ : ℝ) (q : ℕ) : NeZero (perfectDepth s δ q) :=
  ⟨Nat.ne_of_gt (one_le_perfectDepth s δ q)⟩

private lemma forall_mem_perfectLevels_snd_pos (s : ℕ) (δ : ℝ) :
    ∀ o : ℕ, ∀ p ∈ perfectLevels s δ o, 1 ≤ p.2 := by
  intro o; induction o using Nat.strong_induction_on with
  | ind o ih =>
    by_cases hle : s = 0 ∨ o ≤ s
    · simp [perfectLevels_of_le δ hle]
    · push Not at hle; have hs : 1 ≤ s := by omega
      have hpos := Nat.mul_pos hs (one_le_perfectNextBuckets s o δ)
      rw [perfectLevels_of_lt δ hs hle.2]; intro p hp; rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact one_le_perfectNextBuckets s o δ
      · exact ih (o - s * perfectNextBuckets s o δ) (by omega) p hp

/-- Every level of the perfect multilevel hash table has at least one bucket ($1 \le n_i$). -/
theorem one_le_perfectBucketCounts (s : ℕ) (δ : ℝ) (q : ℕ) (i : Fin (perfectDepth s δ q)) :
    1 ≤ perfectBucketCounts s δ q i := forall_mem_perfectLevels_snd_pos s δ q _ (List.getElem_mem _)
/-- `NeZero` instance for `perfectBucketCounts s δ q i`. -/
instance instNeZeroPerfectBucketCounts (s : ℕ) (δ : ℝ) (q : ℕ) (i : Fin (perfectDepth s δ q)) :
    NeZero (perfectBucketCounts s δ q i) := ⟨Nat.ne_of_gt (one_le_perfectBucketCounts s δ q i)⟩
@[simp] theorem perfectPlannedInput_zero (s : ℕ) (δ : ℝ) (q : ℕ) :
    perfectPlannedInput s δ q 0 = q := by
  by_cases hle : s = 0 ∨ q ≤ s
  · simp [perfectPlannedInput_def, perfectLevels_of_le δ hle]
  · push Not at hle; simp [perfectPlannedInput_def, perfectLevels_of_lt δ (by omega) hle.2]

private lemma step_divisible_bounds {s o : ℕ} (hs : 1 ≤ s) (δ : ℝ) (hso : s < o) (hdvd : s ∣ o) :
    let n := perfectNextBuckets s o δ
    2 * s ≤ o ∧ s * n + s ≤ o ∧ s ≤ o - s * n ∧ o - s * n < o ∧ (s ∣ o - s * n) := by
  intro n; rcases hdvd with ⟨k, rfl⟩
  have hk2 : 2 ≤ k := by by_contra hk; have := Nat.mul_le_mul_left s (show k ≤ 1 by omega); omega
  have ho2 : 2 * s ≤ s * k := by nlinarith
  have hn_ub : n ≤ k - 1 := by
    simpa [Nat.mul_div_right k hs] using perfectNextBuckets_le_div_sub_one hs δ ho2
  have hmul_le : s * n + s ≤ s * k := by linarith [Nat.mul_le_mul_left s (show n + 1 ≤ k by omega)]
  have hpos : 1 ≤ s * n := Nat.mul_pos hs (one_le_perfectNextBuckets s (s * k) δ)
  exact ⟨ho2, hmul_le, by omega, by omega, ⟨k - n, by rw [Nat.mul_sub_left_distrib]⟩⟩

/-- Non-final level invariants: for $1 \le s$, $s \le q$, $s \mid q$, and $i + 1 < L$,
$s n_i \le o_i$, $o_{i+1} = o_i - s n_i$, and (for $0 < \delta$)
$n_i\,F(s - 1; o_i, 1/n_i) \le \delta$. -/
theorem perfectTable_step_eq {s : ℕ} (hs : 1 ≤ s) (δ : ℝ) :
    ∀ {q : ℕ}, s ≤ q → s ∣ q → ∀ (i : Fin (perfectDepth s δ q))
      (hlt : i.1 + 1 < perfectDepth s δ q),
      s * perfectBucketCounts s δ q i ≤ perfectPlannedInput s δ q i ∧
      perfectPlannedInput s δ q ⟨i.1 + 1, hlt⟩ =
        perfectPlannedInput s δ q i - s * perfectBucketCounts s δ q i ∧
      (0 < δ → (perfectBucketCounts s δ q i : ℝ) *
        binomOccupancyCdf (s - 1) (perfectPlannedInput s δ q i)
          (perfectBucketCounts s δ q i) ≤ δ) := by
  intro q; induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hsq hdvd i hlt
    by_cases hle : q ≤ s
    · have h1 : perfectDepth s δ q = 1 := by
        simp [perfectDepth_def, perfectLevels_of_le δ (Or.inr hle)]
      omega
    · have hso : s < q := lt_of_not_ge hle
      obtain ⟨ho2, hmul_le, hsq', hlt_next, hdvd'⟩ := step_divisible_bounds hs δ hso hdvd
      have hcons := perfectLevels_of_lt δ hs hso; set n := perfectNextBuckets s q δ
      rcases i with ⟨idx, hidx⟩; cases idx with
      | zero =>
        have hi0 : perfectPlannedInput s δ q ⟨0, hidx⟩ = q := by
          simp [perfectPlannedInput_def, hcons]
        have hn0 : perfectBucketCounts s δ q ⟨0, hidx⟩ = n := by
          simp [perfectBucketCounts_def, hcons]
        have hi1 : perfectPlannedInput s δ q ⟨1, hlt⟩ = q - s * n := by
          simpa [perfectPlannedInput_def, hcons] using perfectPlannedInput_zero s δ (q - s * n)
        rw [hi0, hn0, hi1]; exact ⟨by omega, rfl, fun hδ ↦ perfectNextBuckets_cdf_le hs hδ ho2⟩
      | succ j =>
        change (j + 1) + 1 < perfectDepth s δ q at hlt
        have hj : j < perfectDepth s δ (q - s * n) := by
          rw [perfectDepth_def, hcons, List.length_cons] at hidx; exact Nat.lt_of_succ_lt_succ hidx
        have hlt' : j + 1 < perfectDepth s δ (q - s * n) := by
          rw [perfectDepth_def, hcons, List.length_cons] at hlt; exact Nat.lt_of_succ_lt_succ hlt
        simpa [perfectPlannedInput_def, perfectBucketCounts_def, hcons] using
          ih (q - s * n) hlt_next hsq' hdvd' ⟨j, hj⟩ hlt'

private lemma perfectLevels_last_and_sum {s : ℕ} (hs : 1 ≤ s) (δ : ℝ) :
    ∀ {q : ℕ}, s ≤ q → s ∣ q →
      (perfectPlannedInput s δ q
          ⟨perfectDepth s δ q - 1, Nat.sub_lt (one_le_perfectDepth s δ q) Nat.one_pos⟩ = s ∧
        perfectBucketCounts s δ q
          ⟨perfectDepth s δ q - 1, Nat.sub_lt (one_le_perfectDepth s δ q) Nat.one_pos⟩ = 1) ∧
      ((perfectLevels s δ q).map (fun p ↦ s * p.2)).sum = q := by
  intro q; induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hsq hdvd
    by_cases hle : q ≤ s
    · have hqs : q = s := le_antisymm hle hsq
      have hL1 : perfectLevels s δ q = [(s, 1)] := by rw [perfectLevels_of_le δ (Or.inr hle), hqs]
      exact ⟨by simp [perfectPlannedInput_def, perfectBucketCounts_def, perfectDepth_def, hL1],
        by rw [hL1, hqs]; simp⟩
    · have hso : s < q := lt_of_not_ge hle
      obtain ⟨_, hmul_le, hsq', hlt_next, hdvd'⟩ := step_divisible_bounds hs δ hso hdvd
      have hcons := perfectLevels_of_lt δ hs hso; set n := perfectNextBuckets s q δ
      have hlen_pos : 1 ≤ perfectDepth s δ (q - s * n) := one_le_perfectDepth s δ (q - s * n)
      have hsub : perfectDepth s δ q - 1 = (perfectDepth s δ (q - s * n) - 1) + 1 := by
        rw [perfectDepth_def, hcons, List.length_cons, ← perfectDepth_def]; omega
      obtain ⟨hlast, hsum⟩ := ih (q - s * n) hlt_next hsq' hdvd'
      refine ⟨?_, by rw [hcons, List.map_cons, List.sum_cons, hsum]; dsimp; omega⟩
      simpa only [perfectPlannedInput_def, perfectBucketCounts_def, hsub, hcons,
        List.getElem_cons_succ] using hlast

/-- Final-level structure: for $1 \le s \le q$ and $s \mid q$, $o_{L-1} = s$ and $n_{L-1} = 1$. -/
theorem perfectTable_last_eq {s : ℕ} (hs : 1 ≤ s) (δ : ℝ) {q : ℕ} (hsq : s ≤ q) (hdvd : s ∣ q) :
    perfectPlannedInput s δ q
      ⟨perfectDepth s δ q - 1, Nat.sub_lt (one_le_perfectDepth s δ q) Nat.one_pos⟩ = s ∧
    perfectBucketCounts s δ q
      ⟨perfectDepth s δ q - 1, Nat.sub_lt (one_le_perfectDepth s δ q) Nat.one_pos⟩ = 1 :=
  (perfectLevels_last_and_sum hs δ hsq hdvd).1

/-- **Exact capacity telescoping**: for $1 \le s$, $s \le q$, $s \mid q$, $\sum_i s n_i = q$. -/
theorem perfectTable_capacity_eq {s : ℕ} (hs : 1 ≤ s) (δ : ℝ) {q : ℕ} (hsq : s ≤ q)
    (hdvd : s ∣ q) : ∑ i : Fin (perfectDepth s δ q), s * perfectBucketCounts s δ q i = q := by
  have hfin : ∑ i : Fin (perfectDepth s δ q), s * perfectBucketCounts s δ q i =
      ((perfectLevels s δ q).map (fun p ↦ s * p.2)).sum := by
    simp only [perfectBucketCounts_def]; rw [← List.sum_ofFn]; congr 1
    exact List.ext_getElem (by simp [perfectDepth_def]) (fun _ _ _ ↦ by simp)
  exact hfin.trans (perfectLevels_last_and_sum hs δ hsq hdvd).2

/-- Factored form $s \sum_{i=0}^{L-1} n_i = q$ of exact capacity telescoping. -/
theorem perfectTable_mul_sum_buckets_eq {s : ℕ} (hs : 1 ≤ s) (δ : ℝ) {q : ℕ} (hsq : s ≤ q)
    (hdvd : s ∣ q) : s * ∑ i : Fin (perfectDepth s δ q), perfectBucketCounts s δ q i = q := by
  rw [Finset.mul_sum, perfectTable_capacity_eq hs δ hsq hdvd]

/-- When $1 \le s$, $s \le q$, and $s \mid q$, the perfect table has depth $L \le q / s$. -/
theorem perfectDepth_le_div {s : ℕ} (hs : 1 ≤ s) (δ : ℝ) {q : ℕ} (hsq : s ≤ q) (hdvd : s ∣ q) :
    perfectDepth s δ q ≤ q / s := by
  have hsum := perfectTable_mul_sum_buckets_eq hs δ hsq hdvd
  have hle : perfectDepth s δ q ≤ ∑ i : Fin (perfectDepth s δ q), perfectBucketCounts s δ q i := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ one_le_perfectBucketCounts s δ q i
  conv_rhs => rw [← hsum, Nat.mul_div_right _ hs]
  exact hle

/-! ### 2. Stored Full Buckets, Churn Reachability, and Replacement Events -/

private lemma categoricalMeasure_uniformSimplex_real_finset (m : ℕ) [NeZero m]
    (A : Finset (Fin m)) :
    (categoricalMeasure (uniformSimplex m)).real (A : Set (Fin m)) = (A.card : ℝ) / (m : ℝ) := by
  rw [← sum_measureReal_singleton]; simp [div_eq_mul_inv]

private lemma measureReal_pi_forall_mem_finset {L : ℕ} {n : Fin L → ℕ} [∀ i : Fin L, NeZero (n i)]
    (F : ∀ i : Fin L, Finset (Fin (n i))) (J : Finset (Fin L)) :
    (Measure.pi fun i : Fin L ↦ categoricalMeasure (uniformSimplex (n i))).real
      {y : ∀ l : Fin L, Fin (n l) | ∀ j ∈ J, y j ∈ F j} =
      ∏ j ∈ J, ((F j).card : ℝ) / (n j : ℝ) := by
  have hset : {y : ∀ l : Fin L, Fin (n l) | ∀ j ∈ J, y j ∈ F j} =
      (J : Set (Fin L)).pi (fun j ↦ (F j : Set (Fin (n j)))) := by ext y; simp
  rw [hset, measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ categoricalMeasure_uniformSimplex_real_finset (n j) (F j)

/-- **Exact per-step churn cascade reachability and terminal-overflow product identity**: given full
bucket sets $F_j \subseteq \mathrm{Fin}\,(n_j)$ with fractions $f_j = |F_j| / n_j$, an insert with
independent uniform level bucket indices reaches level $i$ with probability
$\prod_{j < i} |F_j| / n_j$ and overflows the final level with probability
$\prod_{j = 0}^{L - 1} |F_j| / n_j$. -/
theorem measureReal_churn_reach_and_overflow {L : ℕ} {n : Fin L → ℕ} [∀ i : Fin L, NeZero (n i)]
    (F : ∀ i : Fin L, Finset (Fin (n i))) :
    let μ_ins := Measure.pi fun i : Fin L ↦ categoricalMeasure (uniformSimplex (n i))
    (∀ i : Fin L, μ_ins.real {y : ∀ l : Fin L, Fin (n l) | ∀ j : Fin L, j < i → y j ∈ F j} =
      ∏ j ∈ Finset.univ.filter (· < i), ((F j).card : ℝ) / (n j : ℝ)) ∧
    μ_ins.real {y : ∀ l : Fin L, Fin (n l) | ∀ j : Fin L, y j ∈ F j} =
      ∏ j : Fin L, ((F j).card : ℝ) / (n j : ℝ) :=
  ⟨fun i ↦ by simpa using measureReal_pi_forall_mem_finset F (Finset.univ.filter (· < i)),
    by simpa using measureReal_pi_forall_mem_finset F Finset.univ⟩

section ChurnCascadeState
variable {Ω : Type*} {q L : ℕ}

/-- Set of buckets at level `i` holding `s` stored keys in cascade state `ω`. -/
def storedFullBuckets (s : ℕ) (n : Fin L → ℕ) (h : (i : Fin L) → Fin q → Ω → Fin (n i)) (ω : Ω)
    (i : Fin L) : Finset (Fin (n i)) :=
  Finset.univ.filter fun b ↦ ((levelStoredKeys s n h ω i).filter (fun k ↦ h i k ω = b)).card = s
theorem storedFullBuckets_def (s : ℕ) (n : Fin L → ℕ) (h : (i : Fin L) → Fin q → Ω → Fin (n i))
    (ω : Ω) (i : Fin L) : storedFullBuckets s n h ω i = Finset.univ.filter fun b ↦
      ((levelStoredKeys s n h ω i).filter (fun k ↦ h i k ω = b)).card = s := (rfl)
@[simp] theorem mem_storedFullBuckets {s : ℕ} {n : Fin L → ℕ}
    {h : (i : Fin L) → Fin q → Ω → Fin (n i)} {ω : Ω} {i : Fin L} {b : Fin (n i)} :
    b ∈ storedFullBuckets s n h ω i ↔
      ((levelStoredKeys s n h ω i).filter (fun k ↦ h i k ω = b)).card = s := by
  rw [storedFullBuckets_def, Finset.mem_filter]; simp
/-- When level `i` is saturated, every bucket of level `i` belongs to `storedFullBuckets`. -/
theorem IsLevelSaturated.storedFullBuckets_eq_univ {s : ℕ} {n : Fin L → ℕ}
    {h : (i : Fin L) → Fin q → Ω → Fin (n i)} {ω : Ω} {i : Fin L}
    (hsat : IsLevelSaturated s n h ω i) : storedFullBuckets s n h ω i = Finset.univ := by
  ext b; simp only [mem_storedFullBuckets, Finset.mem_univ, iff_true, levelStoredKeys_def,
    stepStoredKeys_filter_eq_bucketStoredKeys, card_bucketStoredKeys, ← levelBucketLoad_def]
  exact Nat.min_eq_right ((isLevelSaturated_iff s n h ω i).mp hsat b)

/-- **Cascade-state reachability and terminal-overflow product identity**: in cascade state `ω`, a
fresh insert with independent uniform level bucket indices reaches level `i` with probability
$\prod_{j < i} |\mathrm{storedFullBuckets}_j(\omega)| / n_j$ and hits a full stored bucket at every
level with probability $\prod_{j = 0}^{L - 1} |\mathrm{storedFullBuckets}_j(\omega)| / n_j$. -/
theorem measureReal_cascade_reach_and_overflow (s : ℕ) (n : Fin L → ℕ) [∀ i : Fin L, NeZero (n i)]
    (h : (i : Fin L) → Fin q → Ω → Fin (n i)) (ω : Ω) :
    let μ_ins := Measure.pi fun i : Fin L ↦ categoricalMeasure (uniformSimplex (n i))
    (∀ i : Fin L, μ_ins.real {y : ∀ l : Fin L, Fin (n l) | ∀ j : Fin L, j < i →
        ((levelStoredKeys s n h ω j).filter (fun k ↦ h j k ω = y j)).card = s} =
      ∏ j ∈ Finset.univ.filter (· < i), ((storedFullBuckets s n h ω j).card : ℝ) / (n j : ℝ)) ∧
    μ_ins.real {y : ∀ l : Fin L, Fin (n l) | ∀ j : Fin L,
        ((levelStoredKeys s n h ω j).filter (fun k ↦ h j k ω = y j)).card = s} =
      ∏ j : Fin L, ((storedFullBuckets s n h ω j).card : ℝ) / (n j : ℝ) := by
  simpa only [mem_storedFullBuckets] using
    measureReal_churn_reach_and_overflow (storedFullBuckets s n h ω)

/-- Pathwise average positive lookup probe count on any saturated realization with capacity $q$. -/
theorem AllLevelsSaturated.mean_lookupProbeCount_eq {s : ℕ} {n : Fin L → ℕ}
    {h : (i : Fin L) → Fin q → Ω → Fin (n i)} {ω : Ω} (hsat : AllLevelsSaturated s n h ω)
    (hcap : ∑ i : Fin L, s * n i = q) :
    (q : ℝ)⁻¹ * ∑ k : Fin q, (lookupProbeCount s n h ω k : ℝ) =
      ∑ i : Fin L, ((i : ℕ) + 1 : ℝ) * ((s * n i : ℝ) / (q : ℝ)) := by
  have hno := hsat.not_terminalOverflow_of_capacity_eq hcap
  have hsat' := (allLevelsSaturated_iff s n h ω).mp hsat
  have hsum_eq : ∑ k : Fin q, lookupProbeCount s n h ω k = ∑ i : Fin L, ((i : ℕ) + 1) * (s * n i) :=
    (sum_lookupProbeCount_eq_of_not_terminalOverflow hno).trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [(hsat' i).levelStoredCount_eq])
  have hreal : (∑ k : Fin q, (lookupProbeCount s n h ω k : ℝ)) =
      ∑ i : Fin L, ((i : ℕ) + 1 : ℝ) * (s * n i : ℝ) := by exact_mod_cast hsum_eq
  rw [hreal, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Event that after deleting key `p.1 : Fin q` from a saturated table, a replacement key with hash
profile `p.2` lands in the freed slot's bucket at the deleted key's storage level. -/
def saturatedReplacementAcceptEvent (s : ℕ) (n : Fin L → ℕ)
    (h : (i : Fin L) → Fin q → Ω → Fin (n i)) (ω : Ω) : Set (Fin q × (∀ i : Fin L, Fin (n i))) :=
  {p | ∃ i : Fin L, p.1 ∈ levelStoredKeys s n h ω i ∧ p.2 i = h i p.1 ω}
theorem saturatedReplacementAcceptEvent_def (s : ℕ) (n : Fin L → ℕ)
    (h : (i : Fin L) → Fin q → Ω → Fin (n i)) (ω : Ω) : saturatedReplacementAcceptEvent s n h ω =
      {p | ∃ i : Fin L, p.1 ∈ levelStoredKeys s n h ω i ∧ p.2 i = h i p.1 ω} := (rfl)
@[simp] theorem mem_saturatedReplacementAcceptEvent {s : ℕ} {n : Fin L → ℕ}
    {h : (i : Fin L) → Fin q → Ω → Fin (n i)} {ω : Ω} {p : Fin q × (∀ i : Fin L, Fin (n i))} :
    p ∈ saturatedReplacementAcceptEvent s n h ω ↔
      ∃ i : Fin L, p.1 ∈ levelStoredKeys s n h ω i ∧ p.2 i = h i p.1 ω := Iff.rfl

/-- **Saturated first-replacement acceptance and overflow probabilities**: on any saturated
realization with exact capacity $\sum_i s n_i = q$, under uniform deletion of one key and
independent uniform hashing of a replacement key, acceptance occurs with probability $L s / q$ and
terminal overflow with probability $1 - L s / q$. -/
theorem AllLevelsSaturated.measureReal_replacement_accept_and_overflow {s : ℕ} [NeZero q]
    {n : Fin L → ℕ} [∀ i : Fin L, NeZero (n i)] {h : (i : Fin L) → Fin q → Ω → Fin (n i)} {ω : Ω}
    (hsat : AllLevelsSaturated s n h ω) (hcap : ∑ i : Fin L, s * n i = q) :
    let μ_del := categoricalMeasure (uniformSimplex q)
    let μ_ins := Measure.pi fun i : Fin L ↦ categoricalMeasure (uniformSimplex (n i))
    let E_acc := saturatedReplacementAcceptEvent s n h ω
    (μ_del.prod μ_ins).real E_acc = ((L : ℝ) * (s : ℝ)) / (q : ℝ) ∧
    (μ_del.prod μ_ins).real E_accᶜ = 1 - ((L : ℝ) * (s : ℝ)) / (q : ℝ) := by
  intro μ_del μ_ins E_acc; have hno := hsat.not_terminalOverflow_of_capacity_eq hcap
  have huniv : (Finset.univ : Finset (Fin q)) = Finset.univ.biUnion (levelStoredKeys s n h ω) := by
    have h1 := biUnion_levelStoredKeys_union_terminal s n h ω
    rw [not_terminalOverflow_iff_eq_empty.mp hno, Finset.union_empty] at h1; exact h1.symm
  have hdisj := pairwiseDisjoint_levelStoredKeys s n h ω
  have hfibre : ∀ (i₀ : Fin L) {k : Fin q}, k ∈ levelStoredKeys s n h ω i₀ →
      μ_ins.real {y : ∀ i : Fin L, Fin (n i) | (k, y) ∈ E_acc} = (n i₀ : ℝ)⁻¹ := fun i₀ {k} hk ↦ by
    have hset : {y : ∀ i : Fin L, Fin (n i) | (k, y) ∈ E_acc} = {y | y i₀ = h i₀ k ω} := by
      ext y; simp only [E_acc, Set.mem_ofPred_eq, mem_saturatedReplacementAcceptEvent]
      refine ⟨fun ⟨i, hki, hy⟩ ↦ ?_, fun hy ↦ ⟨i₀, hk, hy⟩⟩
      obtain rfl : i = i₀ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj (Set.mem_univ i) (Set.mem_univ i₀) hne) hki hk
      exact hy
    rw [hset]; simpa [categoricalMeasure_real_singleton] using (MeasureTheory.measurePreserving_eval
      (fun i : Fin L ↦ categoricalMeasure (uniformSimplex (n i))) i₀).hasLaw.measureReal_eq
        (p := (· = h i₀ k ω)) (MeasurableSet.singleton (h i₀ k ω))
  let oneIns : (∀ i : Fin L, Fin (n i)) → ℝ := 1
  have hacc : (μ_del.prod μ_ins).real E_acc = ((L : ℝ) * (s : ℝ)) / (q : ℝ) := by
    rw [← integral_indicator_one (X := Fin q × (∀ i : Fin L, Fin (n i))) MeasurableSet.of_discrete,
      MeasureTheory.integral_prod _ Integrable.of_finite]
    have hinner : ∀ k : Fin q,
        ∫ y, E_acc.indicator (1 : Fin q × (∀ i : Fin L, Fin (n i)) → ℝ) (k, y) ∂μ_ins =
          μ_ins.real {y | (k, y) ∈ E_acc} := fun k ↦ by
      have h1 : (fun y ↦ E_acc.indicator (1 : Fin q × (∀ i : Fin L, Fin (n i)) → ℝ) (k, y)) =
          ({y | (k, y) ∈ E_acc}).indicator oneIns := by
        ext y; by_cases hy : (k, y) ∈ E_acc <;> simp [oneIns, hy]
      rw [h1, integral_indicator_one MeasurableSet.of_discrete]
    simp_rw [hinner]; rw [integral_categoricalMeasure]
    simp only [uniformSimplex_weights, NNReal.coe_inv, NNReal.coe_natCast, smul_eq_mul]
    conv_lhs => rw [huniv]
    rw [Finset.sum_biUnion (fun i _ j _ hne ↦ hdisj (Set.mem_univ i) (Set.mem_univ j) hne)]
    have hsat' := (allLevelsSaturated_iff s n h ω).mp hsat
    have hlevel : ∀ i : Fin L,
        (∑ k ∈ levelStoredKeys s n h ω i, (q : ℝ)⁻¹ * μ_ins.real {y | (k, y) ∈ E_acc}) =
          (s : ℝ) / (q : ℝ) := fun i ↦ by
      rw [Finset.sum_congr rfl (fun k hk ↦ by rw [hfibre i hk]), Finset.sum_const,
        ← levelStoredCount_def, (hsat' i).levelStoredCount_eq, nsmul_eq_mul, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne (n i))]
    simp_rw [hlevel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact ⟨hacc, by rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete, hacc]⟩
end ChurnCascadeState

/-! ### 3. Perfect Table Saturation, Lookup Cost, and Replacement Specialization -/

private lemma card_stepCascadedKeys_of_forall_ge {q s m : ℕ} {S : Finset (Fin q)}
    {x : Fin q → Fin m} (hge : ∀ b : Fin m, s ≤ (S.filter (x · = b)).card) :
    (stepCascadedKeys s m S x).card = S.card - s * m := by
  have hpart : ∑ b : Fin m, (S.filter (x · = b)).card = S.card :=
    (Finset.card_eq_sum_card_fiberwise (f := x) (s := S) (t := Finset.univ)
      (fun k _ ↦ Finset.mem_univ (x k))).symm
  have hsplit : ∑ b : Fin m, (((S.filter (x · = b)).card - s) + s) = S.card :=
    (Finset.sum_congr rfl fun b _ ↦ Nat.sub_add_cancel (hge b)).trans hpart
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← card_stepCascadedKeys, Nat.mul_comm m s] at hsplit; omega

private lemma cascadeIncoming_eq_canonical' {Ω : Type*} {q L : ℕ} (s : ℕ) (n : Fin L → ℕ)
    (h : (i : Fin L) → Fin q → Ω → Fin (n i)) (ω : Ω) : ∀ idx, cascadeIncoming s n h ω idx =
      cascadeIncoming s n (fun i k (y : CanonicalCascadeSpace q n) ↦ y i k)
        (fun i k ↦ h i k ω) idx
  | 0 => by simp
  | idx + 1 => by
    by_cases hlt : idx < L
    · rw [cascadeIncoming_succ_of_lt s n h ω hlt, cascadeIncoming_succ_of_lt s n _ _ hlt,
        cascadeIncoming_eq_canonical' s n h ω idx]
    · have hge := Nat.le_of_not_lt hlt
      rw [cascadeIncoming_succ_of_ge s n h ω hge, cascadeIncoming_succ_of_ge s n _ _ hge,
        cascadeIncoming_eq_canonical' s n h ω idx]

section PerfectTableResults

variable {Ω : Type*} {s q : ℕ} {δ : ℝ}
  {h : (i : Fin (perfectDepth s δ q)) → Fin q → Ω → Fin (perfectBucketCounts s δ q i)}

/-- **Saturation probability of the perfect multilevel hash table**: for $1 \le s$,
$\delta \in (0, 1)$, $s \le q$, $s \mid q$, and any random-oracle hash family `h`, every level is
saturated with probability at least $(1 - \delta)^{L - 1} \ge 1 - (L - 1)\delta > 0$. -/
theorem perfectTable_saturated_prob_ge [MeasurableSpace Ω] {P : Measure Ω} (hs : 1 ≤ s)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hsq : s ≤ q) (hdvd : s ∣ q)
    (hh : IsRandomOracleHash (perfectBucketCounts s δ q) h P) :
    (1 - δ) ^ (perfectDepth s δ q - 1) ≤
      P.real {ω | AllLevelsSaturated s (perfectBucketCounts s δ q) h ω} ∧
    1 - ((perfectDepth s δ q - 1 : ℕ) : ℝ) * δ ≤ (1 - δ) ^ (perfectDepth s δ q - 1) ∧
    0 < P.real {ω | AllLevelsSaturated s (perfectBucketCounts s δ q) h ω} := by
  let L := perfectDepth s δ q; let n := perfectBucketCounts s δ q
  have hL_pos : 1 ≤ L := one_le_perfectDepth s δ q
  let i_last : Fin L := ⟨L - 1, Nat.sub_lt hL_pos Nat.one_pos⟩
  have hlast := perfectTable_last_eq hs δ hsq hdvd
  let inv (idx : ℕ) (S : Finset (Fin q)) : Prop :=
    (∀ hlt : idx < L, S.card = perfectPlannedInput s δ q ⟨idx, hlt⟩) ∧ (idx = L → S.card = 0)
  let good (i : Fin L) (S : Finset (Fin q)) (x : Fin q → Fin (n i)) : Prop :=
    ∀ b : Fin (n i), s ≤ (S.filter (x · = b)).card
  let δ_vec (i : Fin L) : ℝ := if i.1 + 1 < L then δ else 0
  have hδ_vec : ∀ i : Fin L, 0 ≤ δ_vec i ∧ δ_vec i ≤ 1 := fun i ↦ by
    dsimp [δ_vec]; split_ifs <;> constructor <;> linarith
  have h0 : inv 0 Finset.univ := ⟨fun _ ↦ by simp, fun h0L ↦ by omega⟩
  have hstep : ∀ (i : Fin L) (S : Finset (Fin q)) (x : Fin q → Fin (n i)),
      inv i.1 S → good i S x → inv (i.1 + 1) (stepCascadedKeys s (n i) S x) := by
    intro i S x hinv hgood
    have hnext : (stepCascadedKeys s (n i) S x).card = perfectPlannedInput s δ q i - s * n i := by
      rw [card_stepCascadedKeys_of_forall_ge hgood, hinv.1 i.2]
    refine ⟨fun hlt' ↦ by rw [hnext, (perfectTable_step_eq hs δ hsq hdvd i hlt').2.1], fun _ ↦ ?_⟩
    have hi_last : i = i_last := by ext; dsimp [i_last]; omega
    rw [hnext, hi_last, hlast.1]; change s - s * perfectBucketCounts s δ q i_last = 0
    rw [hlast.2, mul_one, Nat.sub_self]
  have hbad : ∀ (i : Fin L) (S : Finset (Fin q)), inv i.1 S →
      (canonicalSingleLevelMeasure q (n i)).real {x | ¬ good i S x} ≤ δ_vec i := by
    intro i S hinv; have hcard_S : S.card = perfectPlannedInput s δ q i := hinv.1 i.2
    let _ := isProbabilityMeasure_canonicalSingleLevelMeasure q (hh.one_le i)
    by_cases hlt : i.1 + 1 < L
    · simp only [δ_vec, hlt, ↓reduceIte]; let e : Fin S.card ≃ S := S.equivFin.symm
      have hrest := isUniformHashFamily_canonical_restrict (q := q) (hh.one_le i) S e
      let hS : Fin S.card → CanonicalSingleLevelSpace q (n i) → Fin (n i) := fun j x ↦ x (e j).1
      let U : CanonicalSingleLevelSpace q (n i) → ℝ :=
        fun x ↦ ∑ b : Fin (n i), if bucketOccupancy hS b x ≤ s - 1 then (1 : ℝ) else 0
      let oneFn : CanonicalSingleLevelSpace q (n i) → ℝ := 1
      have hpt : ∀ x, ({x | ¬ good i S x}).indicator oneFn x ≤ U x := fun x ↦ by
        by_cases hx : x ∈ {x | ¬ good i S x}
        · rw [Set.indicator_of_mem hx]; change (1 : ℝ) ≤ U x
          simp only [Set.mem_ofPred_eq, good, not_forall, not_le] at hx; rcases hx with ⟨b₀, hb₀⟩
          rw [card_filter_eq_bucketOccupancy_restrict S e x b₀] at hb₀
          change bucketOccupancy hS b₀ x < s at hb₀
          have hle := Finset.single_le_sum
            (f := fun b : Fin (n i) ↦ if bucketOccupancy hS b x ≤ s - 1 then (1 : ℝ) else 0)
            (fun _ _ ↦ by positivity) (Finset.mem_univ b₀)
          simp only [show bucketOccupancy hS b₀ x ≤ s - 1 by omega, ↓reduceIte] at hle; exact hle
        · rw [Set.indicator_of_notMem hx]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
      calc (canonicalSingleLevelMeasure q (n i)).real {x | ¬ good i S x}
        _ = ∫ x, ({x | ¬ good i S x}).indicator oneFn x ∂(canonicalSingleLevelMeasure q (n i)) :=
            (integral_indicator_one MeasurableSet.of_discrete).symm
        _ ≤ ∫ x, U x ∂(canonicalSingleLevelMeasure q (n i)) :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt
        _ = (n i : ℝ) * binomOccupancyCdf (s - 1) S.card (n i) := integral_count_le_eq hrest hs
        _ ≤ δ := hcard_S ▸ (perfectTable_step_eq hs δ hsq hdvd i hlt).2.2 hδ0
    · simp only [δ_vec, hlt, ↓reduceIte]
      have hi_last : i = i_last := by ext; dsimp [i_last]; omega
      have hn1 : n i = 1 := hi_last ▸ hlast.2
      have hS_eq : S.card = s := by rw [hcard_S, hi_last, hlast.1]
      have hempty : {x : Fin q → Fin (n i) | ¬ good i S x} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, good]
        intro b; rw [Finset.filter_true_of_mem (fun k _ ↦ Fin.ext (by
          have := (x k).2; have := b.2; omega)), hS_eq]
      rw [hempty]; simp
  have hchain := hh.measureReal_cascade_chain_ge (s := s) inv good δ_vec hδ_vec h0 hbad hstep
  have hset_eq : {ω | ∀ i : Fin L, good i (cascadeIncoming s n h ω i.1) (fun k ↦ h i k ω)} =
      {ω | AllLevelsSaturated s n h ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, allLevelsSaturated_iff]
    exact forall_congr' fun i ↦ by simp only [isLevelSaturated_iff, levelBucketLoad_def, good]
  have hprod : ∏ i : Fin L, (1 - δ_vec i) = (1 - δ) ^ (L - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i_last)]
    have hlast0 : 1 - δ_vec i_last = 1 := by
      simp [δ_vec, show ¬ (i_last.1 + 1 < L) by dsimp [i_last]; omega]
    have herase : ∀ i ∈ Finset.univ.erase i_last, 1 - δ_vec i = 1 - δ := fun i hi ↦ by
      have hne : i.1 ≠ L - 1 := fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)
      simp [δ_vec, show i.1 + 1 < L by have := i.2; omega]
    rw [hlast0, one_mul, Finset.prod_congr rfl herase, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i_last), Finset.card_univ, Fintype.card_fin]
  rw [hset_eq, hprod] at hchain
  exact ⟨hchain.2.1, one_sub_mul_le_pow_sub hδ0.le hδ1.le (L - 1),
    (pow_pos (sub_pos.mpr hδ1) (L - 1)).trans_le hchain.2.1⟩

/-- Deterministic properties on any saturated realization of the perfect multilevel hash table:
no terminal overflow occurs, all $q$ keys are stored, every bucket holds $s$ stored keys, level
$i$ receives $o_i$ incoming keys, and the slot load factor equals $1$. -/
theorem perfectTable_on_saturated {ω : Ω} (hs : 1 ≤ s) (hsq : s ≤ q) (hdvd : s ∣ q)
    (hsat : AllLevelsSaturated s (perfectBucketCounts s δ q) h ω) :
    let L := perfectDepth s δ q; let n := perfectBucketCounts s δ q
    ¬ TerminalOverflow s n h ω ∧ totalStoredCount s n h ω = q ∧
    (∀ (i : Fin L) (b : Fin (n i)),
      ((levelStoredKeys s n h ω i).filter (fun k ↦ h i k ω = b)).card = s) ∧
    (∀ i : Fin L, (cascadeIncoming s n h ω i.1).card = perfectPlannedInput s δ q i) ∧
    (totalStoredCount s n h ω : ℝ) / (∑ i : Fin L, (s * n i : ℝ)) = 1 := by
  intro L n; have hcap : ∑ i : Fin L, s * n i = q := perfectTable_capacity_eq hs δ hsq hdvd
  have hno : ¬ TerminalOverflow s n h ω := hsat.not_terminalOverflow_of_capacity_eq hcap
  have htot : totalStoredCount s n h ω = q := totalStoredCount_eq_of_not_terminalOverflow hno
  have hbuckets : ∀ (i : Fin L) (b : Fin (n i)),
      ((levelStoredKeys s n h ω i).filter (fun k ↦ h i k ω = b)).card = s := fun i b ↦
    mem_storedFullBuckets.mp
      ((((allLevelsSaturated_iff s n h ω).mp hsat i).storedFullBuckets_eq_univ) ▸ Finset.mem_univ b)
  have hinc : ∀ idx (hlt : idx < L),
      (cascadeIncoming s n h ω idx).card = perfectPlannedInput s δ q ⟨idx, hlt⟩ := by
    intro idx; induction idx with
    | zero => intro _; simp
    | succ j ih =>
      intro hlt; let j_fin : Fin L := ⟨j, Nat.lt_of_succ_lt hlt⟩
      rw [((allLevelsSaturated_iff s n h ω).mp hsat j_fin).card_cascadeIncoming_succ_eq,
        ih (Nat.lt_of_succ_lt hlt), (perfectTable_step_eq hs δ hsq hdvd j_fin hlt).2.1]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hs.trans hsq)
  have hcap_real : (∑ i : Fin L, (s * n i : ℝ)) = (q : ℝ) := by exact_mod_cast hcap
  exact ⟨hno, htot, hbuckets, fun i ↦ hinc i.1 i.2, by rw [htot, hcap_real, div_self hq_pos.ne']⟩

/-- **Pathwise lookup cost on saturation**: on every saturated realization ($1 \le s$, $s \le q$,
$s \mid q$), the average positive lookup probe count equals
$\sum_{i=0}^{L-1} (i + 1) \cdot s n_i / q$, and every negative lookup probes all $L$ levels. -/
theorem perfectTable_lookup_on_saturated {ω : Ω} (hs : 1 ≤ s) (hsq : s ≤ q) (hdvd : s ∣ q)
    (hsat : AllLevelsSaturated s (perfectBucketCounts s δ q) h ω) :
    (q : ℝ)⁻¹ * ∑ k : Fin q, (lookupProbeCount s (perfectBucketCounts s δ q) h ω k : ℝ) =
      ∑ i : Fin (perfectDepth s δ q),
        ((i : ℕ) + 1 : ℝ) * ((s * perfectBucketCounts s δ q i : ℝ) / (q : ℝ)) ∧
    ∀ missBuckets : ∀ i : Fin (perfectDepth s δ q), Fin (perfectBucketCounts s δ q i),
      negativeLookupProbes s (perfectBucketCounts s δ q) h ω missBuckets = perfectDepth s δ q :=
  ⟨hsat.mean_lookupProbeCount_eq (perfectTable_capacity_eq hs δ hsq hdvd),
    hsat.negativeLookupProbes_eq⟩

/-- **Conditional expectation lookup cost**: conditioned on `AllLevelsSaturated` under
`ProbabilityTheory.cond P E_sat` and for a stored key drawn independently and uniformly from
`Fin q`, the expected number of probed buckets equals $\sum_{i=0}^{L-1} (i + 1) \cdot s n_i / q$. -/
theorem perfectTable_cond_expected_lookup_cost [MeasurableSpace Ω] [NeZero q] {P : Measure Ω}
    (hs : 1 ≤ s) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hsq : s ≤ q) (hdvd : s ∣ q)
    (hh : IsRandomOracleHash (perfectBucketCounts s δ q) h P) :
    let E_sat := {ω | AllLevelsSaturated s (perfectBucketCounts s δ q) h ω}
    let ν_key := categoricalMeasure (uniformSimplex q)
    ∫ z : Ω × Fin q, (lookupProbeCount s (perfectBucketCounts s δ q) h z.1 z.2 : ℝ)
        ∂((ProbabilityTheory.cond P E_sat).prod ν_key) =
      ∑ i : Fin (perfectDepth s δ q),
        ((i : ℕ) + 1 : ℝ) * ((s * perfectBucketCounts s δ q i : ℝ) / (q : ℝ)) := by
  intro E_sat ν_key; let L := perfectDepth s δ q; let n := perfectBucketCounts s δ q
  let h_can : (i : Fin L) → Fin q → CanonicalCascadeSpace q n → Fin (n i) := fun i k y ↦ y i k
  let Φ : Ω → CanonicalCascadeSpace q n := fun ω i k ↦ h i k ω
  have _ : IsProbabilityMeasure P := hh.isProbabilityMeasure
  have hprob_pos := (perfectTable_saturated_prob_ge hs hδ0 hδ1 hsq hdvd hh).2.2
  have hPE_ne_zero : P E_sat ≠ 0 := fun h0 ↦ by simp [E_sat, measureReal_def, h0] at hprob_pos
  have _ := ProbabilityTheory.cond_isProbabilityMeasure hPE_ne_zero
  have hE_pre : E_sat = Φ ⁻¹' {y : CanonicalCascadeSpace q n | AllLevelsSaturated s n h_can y} := by
    ext ω; simp only [E_sat, Set.mem_ofPred_eq, Set.mem_preimage, allLevelsSaturated_iff,
      isLevelSaturated_iff, levelBucketLoad_def]
    exact forall_congr' fun i ↦ forall_congr' fun _ ↦ by
      rw [cascadeIncoming_eq_canonical' s n h ω i.1]
  have hnull : NullMeasurableSet E_sat P := hE_pre ▸
    hh.hasLaw_canonical.aemeasurable.nullMeasurableSet_preimage MeasurableSet.of_discrete
  have hae_cond : AEMeasurable Φ (ProbabilityTheory.cond P E_sat) :=
    hh.hasLaw_canonical.aemeasurable.mono_ac ProbabilityTheory.cond_absolutelyContinuous
  let g_can (p : CanonicalCascadeSpace q n × Fin q) : ℝ := (lookupProbeCount s n h_can p.1 p.2 : ℝ)
  have hlookup_eq (z : Ω × Fin q) :
      (lookupProbeCount s n h z.1 z.2 : ℝ) = g_can (Prod.map Φ id z) := by
    dsimp [g_can, h_can, Φ]; rw [lookupProbeCount_def, lookupProbeCount_def]; congr 2; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [cascadeIncoming_eq_canonical' s n h z.1 i.1]
  have haesm : AEStronglyMeasurable (fun z : Ω × Fin q ↦ (lookupProbeCount s n h z.1 z.2 : ℝ))
      ((ProbabilityTheory.cond P E_sat).prod ν_key) := by
    simp_rw [hlookup_eq]
    exact (Measurable.of_discrete (f := g_can)).aestronglyMeasurable.comp_aemeasurable
      (hae_cond.prodMap (aemeasurable_id (μ := ν_key)))
  have hint : Integrable (fun z : Ω × Fin q ↦ (lookupProbeCount s n h z.1 z.2 : ℝ))
      ((ProbabilityTheory.cond P E_sat).prod ν_key) :=
    Integrable.of_bound haesm (L : ℝ) (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), lookupProbeCount_def]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [L]))
  rw [MeasureTheory.integral_prod _ hint]
  have hinner (ω : Ω) : ∫ k : Fin q, (lookupProbeCount s n h ω k : ℝ) ∂ν_key =
      (q : ℝ)⁻¹ * ∑ k : Fin q, (lookupProbeCount s n h ω k : ℝ) := by
    rw [integral_categoricalMeasure]; simp [Finset.mul_sum]
  simp_rw [hinner]
  have hae_eq : ∀ᵐ ω ∂(ProbabilityTheory.cond P E_sat),
      (q : ℝ)⁻¹ * ∑ k : Fin q, (lookupProbeCount s n h ω k : ℝ) =
        ∑ i : Fin L, ((i : ℕ) + 1 : ℝ) * ((s * n i : ℝ) / (q : ℝ)) :=
    (ProbabilityTheory.ae_cond_mem₀ hnull).mono fun _ hω ↦
      (perfectTable_lookup_on_saturated hs hsq hdvd hω).1
  rw [integral_congr_ae hae_eq, integral_const, probReal_univ, one_smul]

/-- Specialization of saturated first-replacement acceptance and overflow probabilities to the
perfect multilevel hash table ($1 \le s$, $s \le q$, $s \mid q$). -/
theorem perfectTable_replacement_accept_and_overflow [NeZero q] {ω : Ω} (hs : 1 ≤ s) (hsq : s ≤ q)
    (hdvd : s ∣ q) (hsat : AllLevelsSaturated s (perfectBucketCounts s δ q) h ω) :
    let L := perfectDepth s δ q; let n := perfectBucketCounts s δ q
    let μ_del := categoricalMeasure (uniformSimplex q)
    let μ_ins := Measure.pi fun i : Fin L ↦ categoricalMeasure (uniformSimplex (n i))
    let E_acc := saturatedReplacementAcceptEvent s n h ω
    (μ_del.prod μ_ins).real E_acc = ((L : ℝ) * (s : ℝ)) / (q : ℝ) ∧
    (μ_del.prod μ_ins).real E_accᶜ = 1 - ((L : ℝ) * (s : ℝ)) / (q : ℝ) :=
  hsat.measureReal_replacement_accept_and_overflow (perfectTable_capacity_eq hs δ hsq hdvd)
end PerfectTableResults

/-! ### 4. Concrete Multi-Level Non-Vacuity Witness -/

/-- At $s = 2$, $q = 6$, $\delta = 1 / 4$, the perfect construction produces $n_0 = 2, n_1 = 1$. -/
theorem perfectDepth_two_quarter_six : perfectDepth 2 (1 / 4 : ℝ) 6 = 2 ∧
    perfectBucketCounts 2 (1 / 4 : ℝ) 6 ⟨0, one_le_perfectDepth 2 (1 / 4) 6⟩ = 2 := by
  have hcdf2 : (2 : ℝ) * binomOccupancyCdf 1 6 2 ≤ (1 / 4 : ℝ) := by
    rw [binomOccupancyCdf_eq_sum 1 6 (by decide), Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hn0 : perfectNextBuckets 2 6 (1 / 4 : ℝ) = 2 :=
    le_antisymm (perfectNextBuckets_le_div_sub_one (by decide) (1 / 4 : ℝ) (by decide))
      (le_perfectNextBuckets (mem_perfectFeasibleSet.mpr ⟨⟨by decide, by decide⟩, hcdf2⟩))
  have hlevels : perfectLevels 2 (1 / 4 : ℝ) 6 = [(6, 2), (2, 1)] := by
    rw [perfectLevels_of_lt (1 / 4 : ℝ) (by decide) (by decide), hn0]
    exact congrArg ((6, 2) :: ·) (perfectLevels_of_le (1 / 4 : ℝ) (Or.inr (le_refl 2)))
  exact ⟨by rw [perfectDepth_def, hlevels]; rfl,
    by simp only [perfectBucketCounts_def, hlevels]; rfl⟩

/-- Non-degenerate multi-level witness on `canonicalCascadeMeasure` at $s = 2$, $q = 6$,
$\delta = 1 / 4$ with $L = 2 \ge 2$, saturation probability $\ge 3 / 4$, and lookup cost $4 / 3$. -/
theorem exists_nontrivial_perfectTable_witness :
    let n := perfectBucketCounts 2 (1 / 4 : ℝ) 6; let P := canonicalCascadeMeasure 6 n
    let h : (i : Fin (perfectDepth 2 (1 / 4 : ℝ) 6)) → Fin 6 →
      CanonicalCascadeSpace 6 n → Fin (n i) := fun i k y ↦ y i k
    2 ≤ perfectDepth 2 (1 / 4 : ℝ) 6 ∧ IsRandomOracleHash n h P ∧
    (3 / 4 : ℝ) ≤ P.real {ω | AllLevelsSaturated 2 n h ω} ∧
    ∫ z : CanonicalCascadeSpace 6 n × Fin 6, (lookupProbeCount 2 n h z.1 z.2 : ℝ)
        ∂((ProbabilityTheory.cond P {ω | AllLevelsSaturated 2 n h ω}).prod
          (categoricalMeasure (uniformSimplex 6))) = (4 / 3 : ℝ) := by
  intro n P h; have hd := perfectDepth_two_quarter_six
  have hh := isRandomOracleHash_canonical 6 (fun i ↦ one_le_perfectBucketCounts 2 (1 / 4 : ℝ) 6 i)
  have hprob := perfectTable_saturated_prob_ge (s := 2) (q := 6) (δ := (1 / 4 : ℝ))
    (by decide) (by norm_num) (by norm_num) (by decide) ⟨3, rfl⟩ hh
  have hsat_ge : (3 / 4 : ℝ) ≤ P.real {ω | AllLevelsSaturated 2 n h ω} := by
    have : (1 - (1 / 4 : ℝ)) ^ (perfectDepth 2 (1 / 4 : ℝ) 6 - 1) = 3 / 4 := by rw [hd.1]; norm_num
    linarith [hprob.1]
  have hcost := perfectTable_cond_expected_lookup_cost (s := 2) (q := 6) (δ := (1 / 4 : ℝ))
    (by decide) (by norm_num) (by norm_num) (by decide) ⟨3, rfl⟩ hh
  have h1 := (perfectTable_last_eq (s := 2) (by decide) (1 / 4 : ℝ) (q := 6)
    (by decide) ⟨3, rfl⟩).2
  have hsum2 : ∀ (m : ℕ) (f : Fin m → ℝ) (_ : m = 2),
      ∑ i : Fin m, f i = f ⟨0, by omega⟩ + f ⟨m - 1, by omega⟩ := by
    rintro _ f rfl; exact Fin.sum_univ_two f
  refine ⟨by omega, hh, hsat_ge, hcost.trans ?_⟩
  rw [hsum2 _ _ hd.1]; simp only [hd.1] at h1 ⊢; simp only [hd.2, h1]; norm_num

end Papers.arxiv_2609_39233
end
