module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo D'Alberto, Ashish Siarasao, Elliott
   Delaye, Rajeev Patwari, "Ablation, Statistical Inference, and Validation for KV-Cache
   Compression", arXiv:2607.09683 (v1), https://arxiv.org/abs/2607.09683v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Water-Filling Bit Allocation and Uniformity Threshold

Formalizes the discrete water-filling bit-allocation model and uniformity characterization from
Paolo D'Alberto, Ashish Siarasao, Elliott Delaye, and Rajeev Patwari, *"Ablation, Statistical
Inference, and Validation for KV-Cache Compression"* (`arXiv:2607.09683v1`).

## Main declarations

- **Objective, feasibility, and marginal gains**: `bitAllocDistortion`,
  `bitAllocDistortion_eq_zpow`, `IsFeasibleBitAlloc`, `marginalGain`, and
  `bitAllocDistortion_sub_update`.
- **Integer greedy water-filling**: `IsGreedyWaterFillStep`, `IsGreedyWaterFillTrace`, the
  deterministic tie-breaking allocators `greedyWaterFillMinBits` and `greedyWaterFillFirstIdx`,
  and their trace and feasibility guarantees (`isGreedyWaterFillTrace_greedyWaterFillMinBits`,
  `isGreedyWaterFillTrace_greedyWaterFillFirstIdx`, `isFeasibleBitAlloc_greedyWaterFillMinBits`,
  `isFeasibleBitAlloc_greedyWaterFillFirstIdx`).
- **Uniformity threshold and sharpness**: `prop_wf_uniform_of_strict_ratio`,
  `prop_wf_uniform_of_strict`, `prop_wf_uniform_of_le_ratio`, `prop_wf_uniform_of_le`,
  `prop_wf_nonuniform_of_pair`, `prop_wf_nonuniform_of_gt_ratio`, and `prop_wf_nonuniform_of_gt`.
- **Concrete benchmarks**: `prop_wf_boundary_tieBreak_counterexample` (variance ratio `4`
  tie-breaking separation) and `lowrank_steep_waterfill_activates` (exponential spectrum ratio `8`).

## Source correspondence

Corresponds to `kvcache_compression_benchmark.tex`
(`arXiv:2607.09683v1`):

- Section 2 (lines 216–218): discrete bit-allocation objective $\sum_k \lambda_k \cdot 4^{-b_k}$
  subject to $\sum_k b_k = B$ and $b_k \ge b_{\mathrm{tail}}$ (`bitAllocDistortion`,
  `IsFeasibleBitAlloc`).
- Section 6 (Results III: Water-Filling, Proposition 1, lines 461–471):
  uniformity of integer greedy water-filling and global optimality (`prop_wf_uniform_of_strict`,
  `prop_wf_uniform_of_le`), plus necessity of $\sigma_{\max}^2 / \sigma_{\min}^2 > 4$
  (`prop_wf_nonuniform_of_gt`).
- Section 6 (lines 476–480): activation on `lowrank_steep` with ratio $8$ and $d_{\mathrm{eff}} = 4$
  (`lowrank_steep_waterfill_activates`).

## Formalization Notes

- **Boundary tie-breaking at $\sigma_{\max}^2 / \sigma_{\min}^2 = 4$** (Section 6, Proposition 1,
  lines 466–468 and Figure 3 caption, lines 489–491, `arXiv:2607.09683v1`): Proposition 1 claims
  that integer greedy water-filling returns the uniform allocation $b_k = b$ whenever
  $\sigma_{\max}^2 / \sigma_{\min}^2 \le 4$. At $\sigma_{\max}^2 / \sigma_{\min}^2 = 4$, two
  coordinates with bit counts $b_k$ and $b_k + 1$ have identical marginal gain
  $\frac{3}{4}\sigma_{\min}^2 4^{-b_k} = \frac{3}{4}\sigma_{\max}^2 4^{-(b_k + 1)}$. Uniform
  allocation is a global minimizer (`prop_wf_uniform_of_le`) and is returned when ties break toward
  fewer bits (`greedyWaterFillMinBits`), whereas breaking ties by smallest coordinate index
  (`greedyWaterFillFirstIdx`) produces the non-uniform allocation `![4, 2]` on `σSq = ![4, 1]`
  with `bTail = 2`, `b = 3` (`prop_wf_boundary_tieBreak_counterexample`). Strict uniformity across
  every greedy tie-breaking rule holds under $\sigma_{\max}^2 / \sigma_{\min}^2 < 4$
  (`prop_wf_uniform_of_strict`).
-/

public section

namespace Papers.arxiv_2607_09683

/-! ### Bit-allocation distortion objective, feasibility, and marginal gains -/

/-- Weighted quantization distortion $\sum_k \sigma_k^2 \cdot 4^{-b_k}$ for per-dimension bit
allocation `b : Fin dEff → ℕ` and positive variances `σSq : Fin dEff → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bitAllocDistortion {dEff : ℕ} (σSq : Fin dEff → ℝ)
    (b : Fin dEff → ℕ) : ℝ :=
  ∑ k, σSq k * (1 / 4 : ℝ) ^ (b k)

/-- Definitional unfolding of `bitAllocDistortion`. -/
theorem bitAllocDistortion_def {dEff : ℕ} (σSq : Fin dEff → ℝ) (b : Fin dEff → ℕ) :
    bitAllocDistortion σSq b = ∑ k, σSq k * (1 / 4 : ℝ) ^ (b k) := rfl

/-- Equivalent `zpow` form $\sum_k \sigma_k^2 \cdot 4^{-b_k}$ of `bitAllocDistortion`. -/
theorem bitAllocDistortion_eq_zpow {dEff : ℕ} (σSq : Fin dEff → ℝ) (b : Fin dEff → ℕ) :
    bitAllocDistortion σSq b = ∑ k, σSq k * (4 : ℝ) ^ (-(b k : ℤ)) := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]

/-- Nonnegativity of `bitAllocDistortion` under nonnegative variances. -/
theorem bitAllocDistortion_nonneg {dEff : ℕ} {σSq : Fin dEff → ℝ} (hσ : ∀ k, 0 ≤ σSq k)
    (b : Fin dEff → ℕ) : 0 ≤ bitAllocDistortion σSq b :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hσ k) (by positivity)

/-- Feasibility predicate requiring minimum per-dimension bit floor `bTail` and total bit budget
`B`: `∀ k, bTail ≤ b k` and `∑ k, b k = B`. -/
@[expose, nolint defsWithUnderscore]
def IsFeasibleBitAlloc {dEff : ℕ} (B bTail : ℕ) (b : Fin dEff → ℕ) : Prop :=
  (∀ k, bTail ≤ b k) ∧ ∑ k, b k = B

/-- Definitional unfolding of `IsFeasibleBitAlloc`. -/
theorem isFeasibleBitAlloc_def {dEff : ℕ} (B bTail : ℕ) (b : Fin dEff → ℕ) :
    IsFeasibleBitAlloc B bTail b = ((∀ k, bTail ≤ b k) ∧ ∑ k, b k = B) := rfl

/-- Characterization of `IsFeasibleBitAlloc`. -/
theorem isFeasibleBitAlloc_iff {dEff : ℕ} (B bTail : ℕ) (b : Fin dEff → ℕ) :
    IsFeasibleBitAlloc B bTail b ↔ (∀ k, bTail ≤ b k) ∧ ∑ k, b k = B := Iff.rfl

/-- A constant allocation `fun _ ↦ b` is feasible for budget `b * dEff` whenever `bTail ≤ b`. -/
theorem isFeasibleBitAlloc_const {dEff bTail b : ℕ} (hbt : bTail ≤ b) :
    IsFeasibleBitAlloc (b * dEff) bTail (fun _ : Fin dEff ↦ b) := by
  refine ⟨fun _ ↦ hbt, ?_⟩
  simp [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Marginal distortion reduction $\frac{3}{4} \sigma_k^2 \cdot 4^{-b_k}$ obtained by adding one
bit to coordinate `k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def marginalGain {dEff : ℕ} (σSq : Fin dEff → ℝ) (b : Fin dEff → ℕ)
    (k : Fin dEff) : ℝ :=
  (3 / 4 : ℝ) * (σSq k * (1 / 4 : ℝ) ^ (b k))

/-- Definitional unfolding of `marginalGain`. -/
theorem marginalGain_def {dEff : ℕ} (σSq : Fin dEff → ℝ) (b : Fin dEff → ℕ) (k : Fin dEff) :
    marginalGain σSq b k = (3 / 4 : ℝ) * (σSq k * (1 / 4 : ℝ) ^ (b k)) := rfl

/-- Positivity of `marginalGain` when `0 < σSq k`. -/
theorem marginalGain_pos {dEff : ℕ} {σSq : Fin dEff → ℝ} {b : Fin dEff → ℕ} {k : Fin dEff}
    (hk : 0 < σSq k) : 0 < marginalGain σSq b k := by
  rw [marginalGain_def]
  positivity

/-- Nonnegativity of `marginalGain` when `0 ≤ σSq k`. -/
theorem marginalGain_nonneg {dEff : ℕ} {σSq : Fin dEff → ℝ} {b : Fin dEff → ℕ} {k : Fin dEff}
    (hk : 0 ≤ σSq k) : 0 ≤ marginalGain σSq b k := by
  rw [marginalGain_def]
  positivity

/-- Incrementing coordinate `k` by `1` reduces `bitAllocDistortion` by `marginalGain σSq b k`. -/
theorem bitAllocDistortion_sub_update {dEff : ℕ} (σSq : Fin dEff → ℝ) (b : Fin dEff → ℕ)
    (k : Fin dEff) :
    bitAllocDistortion σSq b - bitAllocDistortion σSq (Function.update b k (b k + 1)) =
      marginalGain σSq b k := by
  rw [bitAllocDistortion_def, bitAllocDistortion_def, marginalGain_def, ← Finset.sum_sub_distrib]
  have hk : k ∈ (Finset.univ : Finset (Fin dEff)) := Finset.mem_univ k
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin dEff)) _ hk]
  have herase :
      ∑ j ∈ Finset.univ.erase k,
          (σSq j * (1 / 4 : ℝ) ^ (b j) -
            σSq j * (1 / 4 : ℝ) ^ (Function.update b k (b k + 1) j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    rw [Function.update_of_ne hjk, sub_self]
  rw [herase, add_zero, Function.update_self, pow_succ]
  ring

/-- Updated distortion formula after adding one bit to coordinate `k`. -/
theorem bitAllocDistortion_update {dEff : ℕ} (σSq : Fin dEff → ℝ) (b : Fin dEff → ℕ)
    (k : Fin dEff) :
    bitAllocDistortion σSq (Function.update b k (b k + 1)) =
      bitAllocDistortion σSq b - marginalGain σSq b k := by
  linarith [bitAllocDistortion_sub_update σSq b k]

/-- Adding one bit to coordinate `k` strictly decreases `bitAllocDistortion` whenever
`0 < σSq k`. -/
theorem bitAllocDistortion_update_lt {dEff : ℕ} {σSq : Fin dEff → ℝ} (b : Fin dEff → ℕ)
    {k : Fin dEff} (hk : 0 < σSq k) :
    bitAllocDistortion σSq (Function.update b k (b k + 1)) < bitAllocDistortion σSq b := by
  rw [bitAllocDistortion_update]
  linarith [marginalGain_pos (b := b) hk]

/-! ### Integer greedy water-filling steps, traces, and deterministic tie-breakers -/

/-- One step of integer greedy water-filling: increment a coordinate `k` attaining the maximum
`marginalGain` over all coordinates. -/
@[expose, nolint defsWithUnderscore]
def IsGreedyWaterFillStep {dEff : ℕ} (σSq : Fin dEff → ℝ) (b b' : Fin dEff → ℕ) :
    Prop :=
  ∃ k : Fin dEff, (∀ j, marginalGain σSq b j ≤ marginalGain σSq b k) ∧
    b' = Function.update b k (b k + 1)

/-- Definitional unfolding of `IsGreedyWaterFillStep`. -/
theorem isGreedyWaterFillStep_def {dEff : ℕ} (σSq : Fin dEff → ℝ) (b b' : Fin dEff → ℕ) :
    IsGreedyWaterFillStep σSq b b' =
      (∃ k : Fin dEff, (∀ j, marginalGain σSq b j ≤ marginalGain σSq b k) ∧
        b' = Function.update b k (b k + 1)) := rfl

/-- Characterization of `IsGreedyWaterFillStep`. -/
theorem isGreedyWaterFillStep_iff {dEff : ℕ} (σSq : Fin dEff → ℝ) (b b' : Fin dEff → ℕ) :
    IsGreedyWaterFillStep σSq b b' ↔
      ∃ k : Fin dEff, (∀ j, marginalGain σSq b j ≤ marginalGain σSq b k) ∧
        b' = Function.update b k (b k + 1) := Iff.rfl

private lemma sum_update_succ {dEff : ℕ} (b : Fin dEff → ℕ) (k : Fin dEff) :
    ∑ j, Function.update b k (b k + 1) j = (∑ j, b j) + 1 := by
  have hk : k ∈ (Finset.univ : Finset (Fin dEff)) := Finset.mem_univ k
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin dEff)) _ hk,
    ← Finset.add_sum_erase (Finset.univ : Finset (Fin dEff)) b hk]
  have herase :
      ∑ j ∈ Finset.univ.erase k, Function.update b k (b k + 1) j =
        ∑ j ∈ Finset.univ.erase k, b j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) (b k + 1) b
  rw [herase, Function.update_self]
  omega

/-- A greedy water-filling step increases the total bit sum by `1`. -/
theorem isGreedyWaterFillStep_sum {dEff : ℕ} {σSq : Fin dEff → ℝ} {b b' : Fin dEff → ℕ}
    (hstep : IsGreedyWaterFillStep σSq b b') :
    ∑ j, b' j = (∑ j, b j) + 1 := by
  rcases hstep with ⟨k, _, rfl⟩
  exact sum_update_succ b k

/-- A greedy water-filling step preserves any coordinatewise lower bound `bTail ≤ b j`. -/
theorem isGreedyWaterFillStep_lowerBound {dEff bTail : ℕ} {σSq : Fin dEff → ℝ}
    {b b' : Fin dEff → ℕ} (hbt : ∀ j, bTail ≤ b j) (hstep : IsGreedyWaterFillStep σSq b b') :
    ∀ j, bTail ≤ b' j := by
  rcases hstep with ⟨k, _, rfl⟩
  intro j
  by_cases hjk : j = k
  · subst hjk
    rw [Function.update_self]
    exact Nat.le_succ_of_le (hbt j)
  · rw [Function.update_of_ne hjk]
    exact hbt j

/-- A greedy water-filling step never increases distortion when variances are nonnegative. -/
theorem isGreedyWaterFillStep_dist_le {dEff : ℕ} {σSq : Fin dEff → ℝ} {b b' : Fin dEff → ℕ}
    (hσ : ∀ k, 0 ≤ σSq k) (hstep : IsGreedyWaterFillStep σSq b b') :
    bitAllocDistortion σSq b' ≤ bitAllocDistortion σSq b := by
  rcases hstep with ⟨k, _, rfl⟩
  rw [bitAllocDistortion_update]
  linarith [marginalGain_nonneg (b := b) (hσ k)]

/-- Reachability along `T` steps of `IsGreedyWaterFillStep` starting from `bInit`. -/
inductive IsGreedyWaterFillTrace {dEff : ℕ} (σSq : Fin dEff → ℝ) (bInit : Fin dEff → ℕ) :
    ℕ → (Fin dEff → ℕ) → Prop
  | refl : IsGreedyWaterFillTrace σSq bInit 0 bInit
  | step {T : ℕ} {b b' : Fin dEff → ℕ} :
      IsGreedyWaterFillTrace σSq bInit T b →
      IsGreedyWaterFillStep σSq b b' →
      IsGreedyWaterFillTrace σSq bInit (T + 1) b'

/-- Zero-step greedy trace reduces to equality with `bInit`. -/
@[simp] theorem isGreedyWaterFillTrace_zero_iff {dEff : ℕ} (σSq : Fin dEff → ℝ)
    (bInit bOut : Fin dEff → ℕ) :
    IsGreedyWaterFillTrace σSq bInit 0 bOut ↔ bOut = bInit := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact IsGreedyWaterFillTrace.refl

/-- Successor characterization of `IsGreedyWaterFillTrace`. -/
theorem isGreedyWaterFillTrace_succ_iff {dEff : ℕ} (σSq : Fin dEff → ℝ)
    (bInit : Fin dEff → ℕ) (T : ℕ) (bOut : Fin dEff → ℕ) :
    IsGreedyWaterFillTrace σSq bInit (T + 1) bOut ↔
      ∃ b, IsGreedyWaterFillTrace σSq bInit T b ∧ IsGreedyWaterFillStep σSq b bOut := by
  constructor
  · intro h
    cases h with
    | step htr hst => exact ⟨_, htr, hst⟩
  · rintro ⟨b, htr, hst⟩
    exact IsGreedyWaterFillTrace.step htr hst

/-- Any `T`-step greedy water-filling trace preserves feasibility with total budget
`(∑ j, bInit j) + T`. -/
theorem isGreedyWaterFillTrace_feasible {dEff bTail : ℕ} {σSq : Fin dEff → ℝ}
    {bInit bOut : Fin dEff → ℕ} (hbt : ∀ j, bTail ≤ bInit j) {T : ℕ}
    (htr : IsGreedyWaterFillTrace σSq bInit T bOut) :
    IsFeasibleBitAlloc ((∑ j, bInit j) + T) bTail bOut := by
  induction htr with
  | refl => exact ⟨hbt, rfl⟩
  | step _ hstep ih =>
      refine ⟨isGreedyWaterFillStep_lowerBound ih.1 hstep, ?_⟩
      rw [isGreedyWaterFillStep_sum hstep, ih.2]
      ring

private def greedyPrefer {dEff : ℕ} (tieScore : (Fin dEff → ℕ) → Fin dEff → ℕ)
    (σSq : Fin dEff → ℝ) (b : Fin dEff → ℕ) (j k : Fin dEff) : Prop :=
  marginalGain σSq b k < marginalGain σSq b j ∨
    (marginalGain σSq b j = marginalGain σSq b k ∧
      (tieScore b j < tieScore b k ∨ (tieScore b j = tieScore b k ∧ j < k)))

private lemma greedyPrefer_irrefl {dEff : ℕ} (tieScore : (Fin dEff → ℕ) → Fin dEff → ℕ)
    (σSq : Fin dEff → ℝ) (b : Fin dEff → ℕ) (j : Fin dEff) :
    ¬ greedyPrefer tieScore σSq b j j := by
  rintro (h | ⟨_, h | ⟨_, h⟩⟩) <;> exact (lt_irrefl _ h).elim

private lemma greedyPrefer_trans {dEff : ℕ} (tieScore : (Fin dEff → ℕ) → Fin dEff → ℕ)
    (σSq : Fin dEff → ℝ) (b : Fin dEff → ℕ) {i j k : Fin dEff}
    (h₁ : greedyPrefer tieScore σSq b i j) (h₂ : greedyPrefer tieScore σSq b j k) :
    greedyPrefer tieScore σSq b i k := by
  rcases h₁ with h₁ | ⟨he₁, ht₁ | ⟨hte₁, hi₁⟩⟩
  · rcases h₂ with h₂ | ⟨he₂, _⟩
    · exact Or.inl (h₂.trans h₁)
    · exact Or.inl (by linarith)
  · rcases h₂ with h₂ | ⟨he₂, ht₂ | ⟨hte₂, _⟩⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨he₁.trans he₂, Or.inl (ht₁.trans ht₂)⟩
    · exact Or.inr ⟨he₁.trans he₂, Or.inl (by omega)⟩
  · rcases h₂ with h₂ | ⟨he₂, ht₂ | ⟨hte₂, hi₂⟩⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨he₁.trans he₂, Or.inl (by omega)⟩
    · exact Or.inr ⟨he₁.trans he₂, Or.inr ⟨hte₁.trans hte₂, hi₁.trans hi₂⟩⟩

private lemma greedyPrefer_trichotomy {dEff : ℕ} (tieScore : (Fin dEff → ℕ) → Fin dEff → ℕ)
    (σSq : Fin dEff → ℝ) (b : Fin dEff → ℕ) {j k : Fin dEff} (hne : j ≠ k) :
    greedyPrefer tieScore σSq b j k ∨ greedyPrefer tieScore σSq b k j := by
  rcases lt_trichotomy (marginalGain σSq b j) (marginalGain σSq b k) with hg | hg | hg
  · exact Or.inr (Or.inl hg)
  · rcases lt_trichotomy (tieScore b j) (tieScore b k) with ht | ht | ht
    · exact Or.inl (Or.inr ⟨hg, Or.inl ht⟩)
    · rcases lt_trichotomy j k with hi | hi | hi
      · exact Or.inl (Or.inr ⟨hg, Or.inr ⟨ht, hi⟩⟩)
      · exact absurd hi hne
      · exact Or.inr (Or.inr ⟨hg.symm, Or.inr ⟨ht.symm, hi⟩⟩)
    · exact Or.inr (Or.inr ⟨hg.symm, Or.inl ht⟩)
  · exact Or.inl (Or.inl hg)

private noncomputable def bestIdxUpTo {n : ℕ} (prefer : Fin (n + 1) → Fin (n + 1) → Prop) :
    ℕ → Fin (n + 1)
  | 0 => 0
  | m + 1 =>
    let prev := bestIdxUpTo prefer m
    if h : m + 1 < n + 1 then
      let cur : Fin (n + 1) := ⟨m + 1, h⟩
      @ite _ (prefer cur prev) (Classical.propDecidable _) cur prev
    else prev

private lemma bestIdxUpTo_val_le {n : ℕ} (prefer : Fin (n + 1) → Fin (n + 1) → Prop) :
    ∀ m, (bestIdxUpTo prefer m).val ≤ m
  | 0 => Nat.zero_le 0
  | m + 1 => by
      dsimp only [bestIdxUpTo]
      split_ifs with h₁ h₂
      · exact le_rfl
      · exact Nat.le_succ_of_le (bestIdxUpTo_val_le prefer m)
      · exact Nat.le_succ_of_le (bestIdxUpTo_val_le prefer m)

private lemma bestIdxUpTo_beats {n : ℕ} (prefer : Fin (n + 1) → Fin (n + 1) → Prop)
    (htrans : ∀ a b c, prefer a b → prefer b c → prefer a c)
    (htrich : ∀ a b, a ≠ b → prefer a b ∨ prefer b a) :
    ∀ m (j : Fin (n + 1)), j.val ≤ m → j ≠ bestIdxUpTo prefer m →
      prefer (bestIdxUpTo prefer m) j
  | 0, j, hj, hne => by
      have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
      exact absurd hj0 hne
  | m + 1, j, hj, hne => by
      dsimp only [bestIdxUpTo] at hne ⊢
      split_ifs at hne ⊢ with hlt hpref
      · have hne' : j ≠ ⟨m + 1, hlt⟩ := hne
        have hjm : j.val ≤ m := by
          have : j.val ≠ m + 1 := fun heq ↦ hne' (Fin.ext heq)
          omega
        by_cases hjp : j = bestIdxUpTo prefer m
        · rwa [hjp]
        · exact htrans _ _ _ hpref (bestIdxUpTo_beats prefer htrans htrich m j hjm hjp)
      · have hcur_ne : (⟨m + 1, hlt⟩ : Fin (n + 1)) ≠ bestIdxUpTo prefer m := by
          intro heq
          have hle := bestIdxUpTo_val_le prefer m
          have hval := congrArg Fin.val heq
          dsimp at hval
          omega
        have hbeat : prefer (bestIdxUpTo prefer m) ⟨m + 1, hlt⟩ := by
          rcases htrich ⟨m + 1, hlt⟩ (bestIdxUpTo prefer m) hcur_ne with h1 | h2
          · exact absurd h1 hpref
          · exact h2
        rcases Nat.eq_or_lt_of_le hj with hj_eq | hj_lt
        · have hjc : j = ⟨m + 1, hlt⟩ := Fin.ext hj_eq
          rwa [hjc]
        · exact bestIdxUpTo_beats prefer htrans htrich m j (Nat.lt_succ_iff.mp hj_lt) hne
      · have hjm : j.val ≤ m := by omega
        exact bestIdxUpTo_beats prefer htrans htrich m j hjm hne

private noncomputable def greedyChoice {n : ℕ} (tieScore : (Fin (n + 1) → ℕ) → Fin (n + 1) → ℕ)
    (σSq : Fin (n + 1) → ℝ) (b : Fin (n + 1) → ℕ) : Fin (n + 1) :=
  bestIdxUpTo (greedyPrefer tieScore σSq b) n

private lemma greedyChoice_beats {n : ℕ} (tieScore : (Fin (n + 1) → ℕ) → Fin (n + 1) → ℕ)
    (σSq : Fin (n + 1) → ℝ) (b : Fin (n + 1) → ℕ) (j : Fin (n + 1))
    (hj : j ≠ greedyChoice tieScore σSq b) :
    greedyPrefer tieScore σSq b (greedyChoice tieScore σSq b) j :=
  bestIdxUpTo_beats (greedyPrefer tieScore σSq b)
    (fun _ _ _ h₁ h₂ ↦ greedyPrefer_trans tieScore σSq b h₁ h₂)
    (fun _ _ hne ↦ greedyPrefer_trichotomy tieScore σSq b hne)
    n j (Nat.lt_succ_iff.mp j.isLt) hj

private lemma greedyChoice_spec {n : ℕ} (tieScore : (Fin (n + 1) → ℕ) → Fin (n + 1) → ℕ)
    (σSq : Fin (n + 1) → ℝ) (b : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    marginalGain σSq b j ≤ marginalGain σSq b (greedyChoice tieScore σSq b) ∧
      (marginalGain σSq b j = marginalGain σSq b (greedyChoice tieScore σSq b) →
        tieScore b (greedyChoice tieScore σSq b) ≤ tieScore b j ∧
          (tieScore b (greedyChoice tieScore σSq b) = tieScore b j →
            greedyChoice tieScore σSq b ≤ j)) := by
  by_cases hjk : j = greedyChoice tieScore σSq b
  · subst hjk
    exact ⟨le_rfl, fun _ ↦ ⟨le_rfl, fun _ ↦ le_rfl⟩⟩
  · rcases greedyChoice_beats tieScore σSq b j hjk with hlt | ⟨heq, htie | ⟨hteq, hidx⟩⟩
    · exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩
    · exact ⟨heq.symm.le, fun _ ↦ ⟨htie.le, fun h ↦ absurd h htie.ne⟩⟩
    · exact ⟨heq.symm.le, fun _ ↦ ⟨hteq.le, fun _ ↦ hidx.le⟩⟩

private lemma greedyChoice_eq_of {n : ℕ} (tieScore : (Fin (n + 1) → ℕ) → Fin (n + 1) → ℕ)
    (σSq : Fin (n + 1) → ℝ) (b : Fin (n + 1) → ℕ) {k : Fin (n + 1)}
    (hmax : ∀ j, marginalGain σSq b j ≤ marginalGain σSq b k)
    (htie : ∀ j, marginalGain σSq b j = marginalGain σSq b k →
      tieScore b k ≤ tieScore b j ∧ (tieScore b k = tieScore b j → k ≤ j)) :
    greedyChoice tieScore σSq b = k := by
  by_contra hne
  have hbeat := greedyChoice_beats tieScore σSq b k (Ne.symm hne)
  have h1 := hmax (greedyChoice tieScore σSq b)
  rcases hbeat with hlt | ⟨heq, ht | ⟨hteq, hidx⟩⟩
  · linarith
  · have h2 := (htie (greedyChoice tieScore σSq b) heq).1
    omega
  · have h2 := htie (greedyChoice tieScore σSq b) heq
    have h3 := h2.2 hteq.symm
    exact absurd hidx (not_lt.mpr h3)

private noncomputable def greedyStepBy : ∀ {dEff : ℕ},
    ((Fin dEff → ℕ) → Fin dEff → ℕ) → (Fin dEff → ℝ) → (Fin dEff → ℕ) → (Fin dEff → ℕ)
  | 0, _, _, b => b
  | _ + 1, tieScore, σSq, b =>
    let k := greedyChoice tieScore σSq b
    Function.update b k (b k + 1)

private noncomputable def greedyWaterFillBy {dEff : ℕ}
    (tieScore : (Fin dEff → ℕ) → Fin dEff → ℕ) (σSq : Fin dEff → ℝ) (bTail : ℕ) :
    ℕ → Fin dEff → ℕ
  | 0 => fun _ ↦ bTail
  | steps + 1 => greedyStepBy tieScore σSq (greedyWaterFillBy tieScore σSq bTail steps)

private lemma greedyStepBy_spec {dEff : ℕ} (hd : 0 < dEff)
    (tieScore : (Fin dEff → ℕ) → Fin dEff → ℕ) (σSq : Fin dEff → ℝ) (b : Fin dEff → ℕ) :
    ∃ k : Fin dEff, (∀ j, marginalGain σSq b j ≤ marginalGain σSq b k) ∧
      (∀ j, marginalGain σSq b j = marginalGain σSq b k →
        tieScore b k ≤ tieScore b j ∧ (tieScore b k = tieScore b j → k ≤ j)) ∧
      greedyStepBy tieScore σSq b = Function.update b k (b k + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨n, rfl⟩
  refine ⟨greedyChoice tieScore σSq b,
    fun j ↦ (greedyChoice_spec tieScore σSq b j).1,
    fun j hj ↦ (greedyChoice_spec tieScore σSq b j).2 hj, rfl⟩

private lemma greedyStepBy_eq_update_of {dEff : ℕ} (hd : 0 < dEff)
    (tieScore : (Fin dEff → ℕ) → Fin dEff → ℕ) (σSq : Fin dEff → ℝ) (b : Fin dEff → ℕ)
    {k : Fin dEff} (hmax : ∀ j, marginalGain σSq b j ≤ marginalGain σSq b k)
    (htie : ∀ j, marginalGain σSq b j = marginalGain σSq b k →
      tieScore b k ≤ tieScore b j ∧ (tieScore b k = tieScore b j → k ≤ j)) :
    greedyStepBy tieScore σSq b = Function.update b k (b k + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨n, rfl⟩
  dsimp only [greedyStepBy]
  rw [greedyChoice_eq_of tieScore σSq b hmax htie]

private lemma isGreedyWaterFillStep_greedyStepBy {dEff : ℕ} (hd : 0 < dEff)
    (tieScore : (Fin dEff → ℕ) → Fin dEff → ℕ) (σSq : Fin dEff → ℝ) (b : Fin dEff → ℕ) :
    IsGreedyWaterFillStep σSq b (greedyStepBy tieScore σSq b) := by
  rcases greedyStepBy_spec hd tieScore σSq b with ⟨k, hmax, _, hupd⟩
  exact ⟨k, hmax, hupd⟩

private lemma isGreedyWaterFillTrace_greedyWaterFillBy {dEff : ℕ} (hd : 0 < dEff)
    (tieScore : (Fin dEff → ℕ) → Fin dEff → ℕ) (σSq : Fin dEff → ℝ) (bTail steps : ℕ) :
    IsGreedyWaterFillTrace σSq (fun _ ↦ bTail) steps
      (greedyWaterFillBy tieScore σSq bTail steps) := by
  induction steps with
  | zero => exact IsGreedyWaterFillTrace.refl
  | succ s ih =>
      exact IsGreedyWaterFillTrace.step ih (isGreedyWaterFillStep_greedyStepBy hd tieScore σSq _)

/-- Deterministic integer greedy water-filling breaking ties in `marginalGain` by smallest
current bit count `b k`, and then by smallest coordinate index `k`. -/
@[nolint defsWithUnderscore]
noncomputable def greedyWaterFillMinBits {dEff : ℕ} (σSq : Fin dEff → ℝ) (bTail steps : ℕ) :
    Fin dEff → ℕ :=
  greedyWaterFillBy (fun b j ↦ b j) σSq bTail steps

/-- Deterministic integer greedy water-filling breaking ties in `marginalGain` by smallest
coordinate index `k`. -/
@[nolint defsWithUnderscore]
noncomputable def greedyWaterFillFirstIdx {dEff : ℕ} (σSq : Fin dEff → ℝ) (bTail steps : ℕ) :
    Fin dEff → ℕ :=
  greedyWaterFillBy (fun _ _ ↦ 0) σSq bTail steps

/-- At zero steps, `greedyWaterFillMinBits` returns the constant `bTail` allocation. -/
@[simp] theorem greedyWaterFillMinBits_zero {dEff : ℕ} (σSq : Fin dEff → ℝ) (bTail : ℕ) :
    greedyWaterFillMinBits σSq bTail 0 = fun _ ↦ bTail := by
  rw [greedyWaterFillMinBits, greedyWaterFillBy]

/-- At zero steps, `greedyWaterFillFirstIdx` returns the constant `bTail` allocation. -/
@[simp] theorem greedyWaterFillFirstIdx_zero {dEff : ℕ} (σSq : Fin dEff → ℝ) (bTail : ℕ) :
    greedyWaterFillFirstIdx σSq bTail 0 = fun _ ↦ bTail := by
  rw [greedyWaterFillFirstIdx, greedyWaterFillBy]

/-- One-step characterization of `greedyWaterFillMinBits`. -/
theorem greedyWaterFillMinBits_succ_spec {dEff : ℕ} (hd : 0 < dEff) (σSq : Fin dEff → ℝ)
    (bTail steps : ℕ) :
    let b := greedyWaterFillMinBits σSq bTail steps
    ∃ k : Fin dEff, (∀ j, marginalGain σSq b j ≤ marginalGain σSq b k) ∧
      (∀ j, marginalGain σSq b j = marginalGain σSq b k →
        b k ≤ b j ∧ (b k = b j → k ≤ j)) ∧
      greedyWaterFillMinBits σSq bTail (steps + 1) = Function.update b k (b k + 1) :=
  greedyStepBy_spec hd (fun b j ↦ b j) σSq (greedyWaterFillMinBits σSq bTail steps)

/-- Unique step identification for `greedyWaterFillMinBits`. -/
theorem greedyWaterFillMinBits_succ_eq_update_of {dEff : ℕ} (hd : 0 < dEff) (σSq : Fin dEff → ℝ)
    (bTail steps : ℕ) {k : Fin dEff}
    (hmax : ∀ j, marginalGain σSq (greedyWaterFillMinBits σSq bTail steps) j ≤
      marginalGain σSq (greedyWaterFillMinBits σSq bTail steps) k)
    (htie : ∀ j, marginalGain σSq (greedyWaterFillMinBits σSq bTail steps) j =
      marginalGain σSq (greedyWaterFillMinBits σSq bTail steps) k →
        greedyWaterFillMinBits σSq bTail steps k ≤ greedyWaterFillMinBits σSq bTail steps j ∧
          (greedyWaterFillMinBits σSq bTail steps k =
            greedyWaterFillMinBits σSq bTail steps j → k ≤ j)) :
    greedyWaterFillMinBits σSq bTail (steps + 1) =
      Function.update (greedyWaterFillMinBits σSq bTail steps) k
        (greedyWaterFillMinBits σSq bTail steps k + 1) :=
  greedyStepBy_eq_update_of hd (fun b j ↦ b j) σSq
    (greedyWaterFillMinBits σSq bTail steps) hmax htie

/-- One-step characterization of `greedyWaterFillFirstIdx`. -/
theorem greedyWaterFillFirstIdx_succ_spec {dEff : ℕ} (hd : 0 < dEff) (σSq : Fin dEff → ℝ)
    (bTail steps : ℕ) :
    let b := greedyWaterFillFirstIdx σSq bTail steps
    ∃ k : Fin dEff, (∀ j, marginalGain σSq b j ≤ marginalGain σSq b k) ∧
      (∀ j, marginalGain σSq b j = marginalGain σSq b k → k ≤ j) ∧
      greedyWaterFillFirstIdx σSq bTail (steps + 1) = Function.update b k (b k + 1) := by
  rcases greedyStepBy_spec hd (fun _ _ ↦ 0) σSq (greedyWaterFillFirstIdx σSq bTail steps) with
    ⟨k, hmax, htie, hupd⟩
  exact ⟨k, hmax, fun j hj ↦ (htie j hj).2 rfl, hupd⟩

/-- Unique step identification for `greedyWaterFillFirstIdx`. -/
theorem greedyWaterFillFirstIdx_succ_eq_update_of {dEff : ℕ} (hd : 0 < dEff)
    (σSq : Fin dEff → ℝ) (bTail steps : ℕ) {k : Fin dEff}
    (hmax : ∀ j, marginalGain σSq (greedyWaterFillFirstIdx σSq bTail steps) j ≤
      marginalGain σSq (greedyWaterFillFirstIdx σSq bTail steps) k)
    (htie : ∀ j, marginalGain σSq (greedyWaterFillFirstIdx σSq bTail steps) j =
      marginalGain σSq (greedyWaterFillFirstIdx σSq bTail steps) k → k ≤ j) :
    greedyWaterFillFirstIdx σSq bTail (steps + 1) =
      Function.update (greedyWaterFillFirstIdx σSq bTail steps) k
        (greedyWaterFillFirstIdx σSq bTail steps k + 1) :=
  greedyStepBy_eq_update_of hd (fun _ _ ↦ 0) σSq
    (greedyWaterFillFirstIdx σSq bTail steps) hmax (fun j hj ↦ ⟨le_rfl, fun _ ↦ htie j hj⟩)

/-- `greedyWaterFillMinBits` produces a valid `IsGreedyWaterFillTrace`. -/
theorem isGreedyWaterFillTrace_greedyWaterFillMinBits {dEff : ℕ} (hd : 0 < dEff)
    (σSq : Fin dEff → ℝ) (bTail steps : ℕ) :
    IsGreedyWaterFillTrace σSq (fun _ ↦ bTail) steps
      (greedyWaterFillMinBits σSq bTail steps) :=
  isGreedyWaterFillTrace_greedyWaterFillBy hd (fun b j ↦ b j) σSq bTail steps

/-- `greedyWaterFillFirstIdx` produces a valid `IsGreedyWaterFillTrace`. -/
theorem isGreedyWaterFillTrace_greedyWaterFillFirstIdx {dEff : ℕ} (hd : 0 < dEff)
    (σSq : Fin dEff → ℝ) (bTail steps : ℕ) :
    IsGreedyWaterFillTrace σSq (fun _ ↦ bTail) steps
      (greedyWaterFillFirstIdx σSq bTail steps) :=
  isGreedyWaterFillTrace_greedyWaterFillBy hd (fun _ _ ↦ 0) σSq bTail steps

/-- `greedyWaterFillMinBits` satisfies `IsFeasibleBitAlloc (dEff * bTail + steps) bTail`. -/
theorem isFeasibleBitAlloc_greedyWaterFillMinBits {dEff : ℕ} (hd : 0 < dEff)
    (σSq : Fin dEff → ℝ) (bTail steps : ℕ) :
    IsFeasibleBitAlloc (dEff * bTail + steps) bTail
      (greedyWaterFillMinBits σSq bTail steps) := by
  have h := isGreedyWaterFillTrace_feasible (bTail := bTail) (fun _ ↦ le_rfl)
    (isGreedyWaterFillTrace_greedyWaterFillMinBits hd σSq bTail steps)
  simpa [Finset.sum_const, smul_eq_mul] using h

/-- `greedyWaterFillFirstIdx` satisfies `IsFeasibleBitAlloc (dEff * bTail + steps) bTail`. -/
theorem isFeasibleBitAlloc_greedyWaterFillFirstIdx {dEff : ℕ} (hd : 0 < dEff)
    (σSq : Fin dEff → ℝ) (bTail steps : ℕ) :
    IsFeasibleBitAlloc (dEff * bTail + steps) bTail
      (greedyWaterFillFirstIdx σSq bTail steps) := by
  have h := isGreedyWaterFillTrace_feasible (bTail := bTail) (fun _ ↦ le_rfl)
    (isGreedyWaterFillTrace_greedyWaterFillFirstIdx hd σSq bTail steps)
  simpa [Finset.sum_const, smul_eq_mul] using h

/-! ### Uniformity characterization and convex global optimality -/

private lemma sup'_eq_zero_of_antitone {dEff : ℕ} (hd : 0 < dEff) {σSq : Fin dEff → ℝ}
    (hanti : Antitone σSq) :
    Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ σSq = σSq ⟨0, hd⟩ := by
  refine le_antisymm ?_ (Finset.le_sup' σSq (Finset.mem_univ ⟨0, hd⟩))
  exact Finset.sup'_le _ _ fun k _ ↦ hanti (Fin.mk_le_mk.mpr (Nat.zero_le k.val))

private lemma inf'_eq_last_of_antitone {dEff : ℕ} (hd : 0 < dEff) {σSq : Fin dEff → ℝ}
    (hanti : Antitone σSq) :
    Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ σSq =
      σSq ⟨dEff - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
  refine le_antisymm (Finset.inf'_le σSq (Finset.mem_univ _)) ?_
  exact Finset.le_inf' _ _ fun k _ ↦ hanti (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt k.isLt))

private lemma exists_eq_bottom_level {dEff bTail T : ℕ} (hd : 0 < dEff) {x : Fin dEff → ℕ}
    (hbound : ∀ j, bTail + T / dEff ≤ x j ∧ x j ≤ bTail + T / dEff + 1)
    (hsum : ∑ j, x j = dEff * bTail + T) :
    ∃ j, x j = bTail + T / dEff := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ j, x j = bTail + T / dEff + 1 := fun j ↦ by
    have := hbound j
    have := hnone j
    omega
  have hsum_top : ∑ j : Fin dEff, x j = dEff * (bTail + T / dEff + 1) := by
    calc ∑ j : Fin dEff, x j
        = ∑ _j : Fin dEff, (bTail + T / dEff + 1) := Finset.sum_congr rfl fun j _ ↦ hall j
      _ = dEff * (bTail + T / dEff + 1) := by simp [Finset.sum_const, smul_eq_mul]
  have hmod : T % dEff < dEff := Nat.mod_lt T hd
  have hdiv : T = dEff * (T / dEff) + T % dEff := (Nat.div_add_mod T dEff).symm
  have hmul : dEff * (bTail + T / dEff + 1) = dEff * bTail + dEff * (T / dEff) + dEff := by ring
  omega

private lemma level_step_preserve {dEff bTail T : ℕ} (hd : 0 < dEff) {x : Fin dEff → ℕ}
    {k : Fin dEff} (hbound : ∀ j, bTail + T / dEff ≤ x j ∧ x j ≤ bTail + T / dEff + 1)
    (hsum : ∑ j, x j = dEff * bTail + T) (hxk : x k = bTail + T / dEff) :
    (∀ j, bTail + (T + 1) / dEff ≤ Function.update x k (x k + 1) j ∧
      Function.update x k (x k + 1) j ≤ bTail + (T + 1) / dEff + 1) ∧
    ∑ j, Function.update x k (x k + 1) j = dEff * bTail + (T + 1) := by
  have hsum' : ∑ j, Function.update x k (x k + 1) j = dEff * bTail + (T + 1) := by
    rw [sum_update_succ, hsum]
    ring
  refine ⟨?_, hsum'⟩
  have hmod_lt : T % dEff < dEff := Nat.mod_lt T hd
  by_cases hwrap : T % dEff + 1 < dEff
  · have hdiv_eq : (T + 1) / dEff = T / dEff := by
      calc (T + 1) / dEff
          = (dEff * (T / dEff) + (T % dEff + 1)) / dEff := by
              rw [← add_assoc, Nat.div_add_mod T dEff]
        _ = T / dEff + (T % dEff + 1) / dEff := Nat.mul_add_div hd _ _
        _ = T / dEff := by rw [Nat.div_eq_of_lt hwrap, add_zero]
    rw [hdiv_eq]
    intro j
    by_cases hjk : j = k
    · subst hjk
      rw [Function.update_self, hxk]
      omega
    · rw [Function.update_of_ne hjk]
      exact hbound j
  · have hwrap_eq : T % dEff + 1 = dEff := by omega
    have hdiv_succ : (T + 1) / dEff = T / dEff + 1 := by
      calc (T + 1) / dEff
          = (dEff * (T / dEff) + (T % dEff + 1)) / dEff := by
              rw [← add_assoc, Nat.div_add_mod T dEff]
        _ = (dEff * (T / dEff + 1)) / dEff := by rw [hwrap_eq]; ring_nf
        _ = T / dEff + 1 := Nat.mul_div_right _ hd
    have hle_top : ∀ j, Function.update x k (x k + 1) j ≤ bTail + T / dEff + 1 := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        rw [Function.update_self, hxk]
      · rw [Function.update_of_ne hjk]
        exact (hbound j).2
    have hT1 : T + 1 = dEff * (T / dEff) + dEff := by
      have hdiv : T = dEff * (T / dEff) + T % dEff := (Nat.div_add_mod T dEff).symm
      omega
    have hsum_top : ∑ j : Fin dEff, Function.update x k (x k + 1) j =
        ∑ _j : Fin dEff, (bTail + T / dEff + 1) := by
      calc ∑ j : Fin dEff, Function.update x k (x k + 1) j
          = dEff * bTail + (dEff * (T / dEff) + dEff) := by rw [hsum', hT1]
        _ = dEff * (bTail + T / dEff + 1) := by ring
        _ = ∑ _j : Fin dEff, (bTail + T / dEff + 1) := by simp [Finset.sum_const, smul_eq_mul]
    have hall_top : ∀ j, Function.update x k (x k + 1) j = bTail + T / dEff + 1 := by
      by_contra hne
      push Not at hne
      rcases hne with ⟨j₀, hj₀⟩
      have hlt_top : Function.update x k (x k + 1) j₀ < bTail + T / dEff + 1 :=
        lt_of_le_of_ne (hle_top j₀) hj₀
      have hlt_sum := Finset.sum_lt_sum (fun j _ ↦ hle_top j) ⟨j₀, Finset.mem_univ j₀, hlt_top⟩
      omega
    intro j
    rw [hdiv_succ, hall_top j]
    omega

private lemma level_const_at_mul {dEff bTail b : ℕ} (hd : 0 < dEff) (hbt : bTail ≤ b)
    {x : Fin dEff → ℕ}
    (hbound : ∀ j, bTail + (b - bTail) * dEff / dEff ≤ x j ∧
      x j ≤ bTail + (b - bTail) * dEff / dEff + 1)
    (hsum : ∑ j, x j = dEff * bTail + (b - bTail) * dEff) :
    x = fun _ ↦ b := by
  have hdiv : (b - bTail) * dEff / dEff = b - bTail := Nat.mul_div_left _ hd
  have hlow : ∀ j, b ≤ x j := fun j ↦ by
    have := (hbound j).1
    rw [hdiv] at this
    omega
  have hsum_b : ∑ j : Fin dEff, x j = ∑ _j : Fin dEff, b := by
    calc ∑ j : Fin dEff, x j
        = dEff * bTail + dEff * (b - bTail) := by rw [hsum, mul_comm (b - bTail) dEff]
      _ = dEff * (bTail + (b - bTail)) := by rw [← mul_add]
      _ = dEff * b := by rw [Nat.add_sub_cancel' hbt]
      _ = ∑ _j : Fin dEff, b := by simp [Finset.sum_const, smul_eq_mul]
  ext j
  by_contra hne
  have hlt : b < x j := lt_of_le_of_ne (hlow j) (Ne.symm hne)
  have hlt_sum := Finset.sum_lt_sum (fun i _ ↦ hlow i) ⟨j, Finset.mem_univ j, hlt⟩
  omega

private lemma trace_level_invariant_of_strict {dEff bTail : ℕ} {σSq : Fin dEff → ℝ}
    (hd : 0 < dEff) (hpos : ∀ k, 0 < σSq k) (hpair : ∀ i j, σSq i < 4 * σSq j) :
    ∀ T x, IsGreedyWaterFillTrace σSq (fun _ ↦ bTail) T x →
      (∀ k, bTail + T / dEff ≤ x k ∧ x k ≤ bTail + T / dEff + 1) ∧
      ∑ k, x k = dEff * bTail + T
  | 0, x, htr => by
      rcases (isGreedyWaterFillTrace_zero_iff σSq _ _).mp htr with rfl
      simp [Finset.sum_const, smul_eq_mul]
  | T + 1, x', htr => by
      rcases (isGreedyWaterFillTrace_succ_iff σSq _ T x').mp htr with ⟨x, htr', hstep⟩
      rcases trace_level_invariant_of_strict hd hpos hpair T x htr' with ⟨hbound, hsum⟩
      rcases hstep with ⟨k, hmax, rfl⟩
      have hxk : x k = bTail + T / dEff := by
        by_contra hne
        have hxk_top : x k = bTail + T / dEff + 1 := by
          have := hbound k
          omega
        rcases exists_eq_bottom_level hd hbound hsum with ⟨j, hxj⟩
        have hgain_lt : marginalGain σSq x k < marginalGain σSq x j := by
          rw [marginalGain_def, marginalGain_def, hxk_top, hxj, pow_succ]
          have hpow : (0 : ℝ) < (1 / 4 : ℝ) ^ (bTail + T / dEff) := by positivity
          have hlt := hpair k j
          nlinarith
        exact absurd (hmax j) (not_le.mpr hgain_lt)
      exact level_step_preserve hd hbound hsum hxk

private lemma minBits_level_invariant_of_le {dEff bTail : ℕ} {σSq : Fin dEff → ℝ}
    (hd : 0 < dEff) (hpos : ∀ k, 0 < σSq k) (hpair : ∀ i j, σSq i ≤ 4 * σSq j) :
    ∀ T,
      let x := greedyWaterFillMinBits σSq bTail T
      (∀ k, bTail + T / dEff ≤ x k ∧ x k ≤ bTail + T / dEff + 1) ∧
      ∑ k, x k = dEff * bTail + T
  | 0 => by
      simp [Finset.sum_const, smul_eq_mul]
  | T + 1 => by
      rcases minBits_level_invariant_of_le hd hpos hpair T with ⟨hbound, hsum⟩
      rcases greedyWaterFillMinBits_succ_spec hd σSq bTail T with ⟨k, hmax, htie, hupd⟩
      set x := greedyWaterFillMinBits σSq bTail T
      have hxk : x k = bTail + T / dEff := by
        by_contra hne
        have hxk_top : x k = bTail + T / dEff + 1 := by
          have := hbound k
          omega
        rcases exists_eq_bottom_level hd hbound hsum with ⟨j, hxj⟩
        have hgain_le : marginalGain σSq x k ≤ marginalGain σSq x j := by
          rw [marginalGain_def, marginalGain_def, hxk_top, hxj, pow_succ]
          have hpow : (0 : ℝ) < (1 / 4 : ℝ) ^ (bTail + T / dEff) := by positivity
          have hle := hpair k j
          nlinarith
        rcases lt_or_eq_of_le hgain_le with hlt | heq
        · exact absurd (hmax j) (not_le.mpr hlt)
        · have hle_bits := (htie j heq.symm).1
          omega
      rw [hupd]
      exact level_step_preserve hd hbound hsum hxk

private lemma one_sub_quarter_pow_le (m : ℕ) :
    1 - (1 / 4 : ℝ) ^ m ≤ (3 / 4 : ℝ) * m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have hpow : (1 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      push_cast
      rw [pow_succ]
      linarith

private lemma three_mul_le_four_pow_sub_one (m : ℕ) :
    (3 : ℝ) * m ≤ (4 : ℝ) ^ m - 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have hpow : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]
      linarith

private lemma coord_distortion_diff_ge (b n : ℕ) {s t : ℝ} (hs : 0 < s) (hst1 : s ≤ t)
    (hst2 : t ≤ 4 * s) :
    ((b : ℝ) - n) * ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ b * t) ≤
      s * ((1 / 4 : ℝ) ^ n - (1 / 4 : ℝ) ^ b) := by
  have hpow : (0 : ℝ) < (1 / 4 : ℝ) ^ b := by positivity
  by_cases hbn : b ≤ n
  · set m := n - b
    have hn : n = b + m := (Nat.add_sub_of_le hbn).symm
    have hpow_n : (1 / 4 : ℝ) ^ n = (1 / 4 : ℝ) ^ b * (1 / 4 : ℝ) ^ m := by
      rw [hn, pow_add]
    have hcast : (b : ℝ) - n = -(m : ℝ) := by
      rw [hn, Nat.cast_add]
      ring
    have hm_le := one_sub_quarter_pow_le m
    have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hmul : s * (1 - (1 / 4 : ℝ) ^ m) ≤ t * ((3 / 4 : ℝ) * m) := by
      calc s * (1 - (1 / 4 : ℝ) ^ m)
          ≤ s * ((3 / 4 : ℝ) * m) := mul_le_mul_of_nonneg_left hm_le hs.le
        _ ≤ t * ((3 / 4 : ℝ) * m) := mul_le_mul_of_nonneg_right hst1 (by positivity)
    rw [hpow_n, hcast]
    nlinarith
  · have hnb : n < b := lt_of_not_ge hbn
    set m := b - n
    have hb : b = n + m := (Nat.add_sub_of_le hnb.le).symm
    have hpow_n : (1 / 4 : ℝ) ^ n = (1 / 4 : ℝ) ^ b * (4 : ℝ) ^ m := by
      calc (1 / 4 : ℝ) ^ n
          = (1 / 4 : ℝ) ^ n * ((1 / 4 : ℝ) * 4) ^ m := by norm_num
        _ = (1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ m * (4 : ℝ) ^ m := by rw [mul_pow]; ring
        _ = (1 / 4 : ℝ) ^ b * (4 : ℝ) ^ m := by rw [← pow_add, ← hb]
    have hcast : (b : ℝ) - n = m := by
      rw [hb, Nat.cast_add]
      ring
    have hm_le := three_mul_le_four_pow_sub_one m
    have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hmul : t * ((3 / 4 : ℝ) * m) ≤ s * ((4 : ℝ) ^ m - 1) := by
      calc t * ((3 / 4 : ℝ) * m)
          ≤ (4 * s) * ((3 / 4 : ℝ) * m) := mul_le_mul_of_nonneg_right hst2 (by positivity)
        _ = s * (3 * m) := by ring
        _ ≤ s * ((4 : ℝ) ^ m - 1) := mul_le_mul_of_nonneg_left hm_le hs.le
    rw [hpow_n, hcast]
    nlinarith

private lemma coord_distortion_diff_gt (b n : ℕ) {s t : ℝ} (hs : 0 < s) (hst1 : s < t)
    (hst2 : t < 4 * s) (hne : n ≠ b) :
    ((b : ℝ) - n) * ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ b * t) <
      s * ((1 / 4 : ℝ) ^ n - (1 / 4 : ℝ) ^ b) := by
  have hpow : (0 : ℝ) < (1 / 4 : ℝ) ^ b := by positivity
  rcases lt_or_gt_of_ne hne with hnb | hbn
  · set m := b - n
    have hm_pos : (0 : ℝ) < m := by
      have : 0 < m := Nat.sub_pos_of_lt hnb
      exact Nat.cast_pos.mpr this
    have hb : b = n + m := (Nat.add_sub_of_le hnb.le).symm
    have hpow_n : (1 / 4 : ℝ) ^ n = (1 / 4 : ℝ) ^ b * (4 : ℝ) ^ m := by
      calc (1 / 4 : ℝ) ^ n
          = (1 / 4 : ℝ) ^ n * ((1 / 4 : ℝ) * 4) ^ m := by norm_num
        _ = (1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ m * (4 : ℝ) ^ m := by rw [mul_pow]; ring
        _ = (1 / 4 : ℝ) ^ b * (4 : ℝ) ^ m := by rw [← pow_add, ← hb]
    have hcast : (b : ℝ) - n = m := by
      rw [hb, Nat.cast_add]
      ring
    have hm_le := three_mul_le_four_pow_sub_one m
    have hmul : t * ((3 / 4 : ℝ) * m) < s * ((4 : ℝ) ^ m - 1) := by
      calc t * ((3 / 4 : ℝ) * m)
          < (4 * s) * ((3 / 4 : ℝ) * m) := mul_lt_mul_of_pos_right hst2 (by positivity)
        _ = s * (3 * m) := by ring
        _ ≤ s * ((4 : ℝ) ^ m - 1) := mul_le_mul_of_nonneg_left hm_le hs.le
    rw [hpow_n, hcast]
    nlinarith
  · set m := n - b
    have hm_pos : (0 : ℝ) < m := by
      have : 0 < m := Nat.sub_pos_of_lt hbn
      exact Nat.cast_pos.mpr this
    have hn : n = b + m := (Nat.add_sub_of_le hbn.le).symm
    have hpow_n : (1 / 4 : ℝ) ^ n = (1 / 4 : ℝ) ^ b * (1 / 4 : ℝ) ^ m := by
      rw [hn, pow_add]
    have hcast : (b : ℝ) - n = -(m : ℝ) := by
      rw [hn, Nat.cast_add]
      ring
    have hm_le := one_sub_quarter_pow_le m
    have hmul : s * (1 - (1 / 4 : ℝ) ^ m) < t * ((3 / 4 : ℝ) * m) := by
      calc s * (1 - (1 / 4 : ℝ) ^ m)
          ≤ s * ((3 / 4 : ℝ) * m) := mul_le_mul_of_nonneg_left hm_le hs.le
        _ < t * ((3 / 4 : ℝ) * m) := mul_lt_mul_of_pos_right hst1 (by positivity)
    rw [hpow_n, hcast]
    nlinarith

private lemma exists_mem_eq_inf' {dEff : ℕ} (hd : 0 < dEff) (σSq : Fin dEff → ℝ) :
    ∃ j : Fin dEff, Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ σSq = σSq j := by
  let hne : (Finset.univ : Finset (Fin dEff)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ -σSq k)
  refine ⟨j, le_antisymm (Finset.inf'_le σSq (Finset.mem_univ j))
    (Finset.le_inf' hne σSq fun k _ ↦ ?_)⟩
  have hk := Finset.le_sup' (fun m ↦ -σSq m) (Finset.mem_univ k)
  linarith

private lemma sum_budget_balance_zero {dEff b : ℕ} {b' : Fin dEff → ℕ}
    (hsum : ∑ k, b' k = b * dEff) (c : ℝ) :
    ∑ k : Fin dEff, ((b : ℝ) - b' k) * c = 0 := by
  have hcast : (∑ k : Fin dEff, (b' k : ℝ)) = (b : ℝ) * dEff := by
    exact_mod_cast hsum
  calc ∑ k : Fin dEff, ((b : ℝ) - b' k) * c
      = (∑ k : Fin dEff, ((b : ℝ) - b' k)) * c := by rw [Finset.sum_mul]
    _ = ((∑ _k : Fin dEff, (b : ℝ)) - ∑ k : Fin dEff, (b' k : ℝ)) * c := by
        rw [Finset.sum_sub_distrib]
    _ = ((dEff : ℝ) * b - (b : ℝ) * dEff) * c := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, hcast]
    _ = 0 := by ring

private lemma const_min_of_pair_le {dEff b : ℕ} {σSq : Fin dEff → ℝ}
    (hd : 0 < dEff) (hpos : ∀ k, 0 < σSq k) (hpair : ∀ i j, σSq i ≤ 4 * σSq j)
    {b' : Fin dEff → ℕ} (hsum : ∑ k, b' k = b * dEff) :
    bitAllocDistortion σSq (fun _ ↦ b) ≤ bitAllocDistortion σSq b' := by
  let hne : (Finset.univ : Finset (Fin dEff)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  set σMax := Finset.univ.sup' hne σSq
  set σMin := Finset.univ.inf' hne σSq
  set t : ℝ := (σMax + 4 * σMin) / 2
  have ht : t = (σMax + 4 * σMin) / 2 := rfl
  rcases Finset.exists_mem_eq_sup' hne σSq with ⟨iMax, _, hiMax⟩
  rcases exists_mem_eq_inf' hd σSq with ⟨iMin, hiMin⟩
  have hσMin : σMin = σSq iMin := hiMin
  have hmax_le : σMax ≤ 4 * σMin := by
    calc σMax = σSq iMax := hiMax
      _ ≤ 4 * σSq iMin := hpair iMax iMin
      _ = 4 * σMin := by rw [hσMin]
  have hcoord : ∀ k : Fin dEff,
      ((b : ℝ) - b' k) * ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ b * t) ≤
        σSq k * ((1 / 4 : ℝ) ^ (b' k) - (1 / 4 : ℝ) ^ b) := fun k ↦ by
    have hk_le : σSq k ≤ σMax := Finset.le_sup' σSq (Finset.mem_univ k)
    have hk_ge : σMin ≤ σSq k := Finset.inf'_le σSq (Finset.mem_univ k)
    exact coord_distortion_diff_ge b (b' k) (hpos k) (by linarith [ht]) (by linarith [ht])
  have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hcoord k
  rw [sum_budget_balance_zero hsum] at hsum_le
  have hdiff :
      ∑ k : Fin dEff, σSq k * ((1 / 4 : ℝ) ^ (b' k) - (1 / 4 : ℝ) ^ b) =
        bitAllocDistortion σSq b' - bitAllocDistortion σSq (fun _ ↦ b) := by
    rw [bitAllocDistortion_def, bitAllocDistortion_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

private lemma const_strict_min_of_pair_lt {dEff b : ℕ} {σSq : Fin dEff → ℝ}
    (hd : 0 < dEff) (hpos : ∀ k, 0 < σSq k) (hpair : ∀ i j, σSq i < 4 * σSq j)
    {b' : Fin dEff → ℕ} (hsum : ∑ k, b' k = b * dEff) (hne_b : b' ≠ fun _ ↦ b) :
    bitAllocDistortion σSq (fun _ ↦ b) < bitAllocDistortion σSq b' := by
  let hne : (Finset.univ : Finset (Fin dEff)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  set σMax := Finset.univ.sup' hne σSq
  set σMin := Finset.univ.inf' hne σSq
  set t : ℝ := (σMax + 4 * σMin) / 2
  have ht : t = (σMax + 4 * σMin) / 2 := rfl
  rcases Finset.exists_mem_eq_sup' hne σSq with ⟨iMax, _, hiMax⟩
  rcases exists_mem_eq_inf' hd σSq with ⟨iMin, hiMin⟩
  have hσMin : σMin = σSq iMin := hiMin
  have hmax_lt : σMax < 4 * σMin := by
    calc σMax = σSq iMax := hiMax
      _ < 4 * σSq iMin := hpair iMax iMin
      _ = 4 * σMin := by rw [hσMin]
  have hcoord_le : ∀ k : Fin dEff,
      ((b : ℝ) - b' k) * ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ b * t) ≤
        σSq k * ((1 / 4 : ℝ) ^ (b' k) - (1 / 4 : ℝ) ^ b) := fun k ↦ by
    have hk_le : σSq k ≤ σMax := Finset.le_sup' σSq (Finset.mem_univ k)
    have hk_ge : σMin ≤ σSq k := Finset.inf'_le σSq (Finset.mem_univ k)
    exact coord_distortion_diff_ge b (b' k) (hpos k) (by linarith [ht]) (by linarith [ht])
  have hk0 : ∃ k₀ : Fin dEff, b' k₀ ≠ b := Function.ne_iff.mp hne_b
  rcases hk0 with ⟨k₀, hk₀⟩
  have hcoord_lt :
      ((b : ℝ) - b' k₀) * ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ b * t) <
        σSq k₀ * ((1 / 4 : ℝ) ^ (b' k₀) - (1 / 4 : ℝ) ^ b) := by
    have hk_le : σSq k₀ ≤ σMax := Finset.le_sup' σSq (Finset.mem_univ k₀)
    have hk_ge : σMin ≤ σSq k₀ := Finset.inf'_le σSq (Finset.mem_univ k₀)
    exact coord_distortion_diff_gt b (b' k₀) (hpos k₀) (by linarith [ht]) (by linarith [ht]) hk₀
  have hsum_lt := Finset.sum_lt_sum (fun k _ ↦ hcoord_le k) ⟨k₀, Finset.mem_univ k₀, hcoord_lt⟩
  rw [sum_budget_balance_zero hsum] at hsum_lt
  have hdiff :
      ∑ k : Fin dEff, σSq k * ((1 / 4 : ℝ) ^ (b' k) - (1 / 4 : ℝ) ^ b) =
        bitAllocDistortion σSq b' - bitAllocDistortion σSq (fun _ ↦ b) := by
    rw [bitAllocDistortion_def, bitAllocDistortion_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

/-- Strict uniformity threshold (`sup / inf < 4`): for any positive variance vector with
`σ_max² / σ_min² < 4`, every greedy water-filling trace at `(b - bTail) * dEff` steps yields the
uniform allocation `fun _ ↦ b`, and `fun _ ↦ b` is the unique global minimizer of
`bitAllocDistortion σSq` over `IsFeasibleBitAlloc (b * dEff) bTail`. -/
theorem prop_wf_uniform_of_strict_ratio {dEff bTail b : ℕ} {σSq : Fin dEff → ℝ}
    (hd : 0 < dEff) (hbt : bTail ≤ b) (hpos : ∀ k, 0 < σSq k)
    (hlt : Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ σSq /
      Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ σSq < 4) :
    (∀ bOut, IsGreedyWaterFillTrace σSq (fun _ ↦ bTail) ((b - bTail) * dEff) bOut →
      bOut = fun _ ↦ b) ∧
    IsFeasibleBitAlloc (b * dEff) bTail (fun _ : Fin dEff ↦ b) ∧
    (∀ b', IsFeasibleBitAlloc (b * dEff) bTail b' → b' ≠ (fun _ : Fin dEff ↦ b) →
      bitAllocDistortion σSq (fun _ ↦ b) < bitAllocDistortion σSq b') := by
  let hne : (Finset.univ : Finset (Fin dEff)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hmin_pos : 0 < Finset.univ.inf' hne σSq :=
    (Finset.lt_inf'_iff hne).mpr fun k _ ↦ hpos k
  have hpair : ∀ i j, σSq i < 4 * σSq j := fun i j ↦ by
    have hi : σSq i ≤ Finset.univ.sup' hne σSq := Finset.le_sup' σSq (Finset.mem_univ i)
    have hj : Finset.univ.inf' hne σSq ≤ σSq j := Finset.inf'_le σSq (Finset.mem_univ j)
    have hsup_lt : Finset.univ.sup' hne σSq < 4 * Finset.univ.inf' hne σSq :=
      (div_lt_iff₀ hmin_pos).mp hlt
    linarith
  refine ⟨?_, isFeasibleBitAlloc_const hbt, fun b' hb' hne_b ↦
    const_strict_min_of_pair_lt hd hpos hpair hb'.2 hne_b⟩
  intro bOut htr
  rcases trace_level_invariant_of_strict hd hpos hpair ((b - bTail) * dEff) bOut htr with
    ⟨hbound, hsum⟩
  exact level_const_at_mul hd hbt hbound hsum

/-- Strict uniformity threshold for antitone variances: when `σSq ⟨0, hd⟩ / σSq ⟨dEff - 1, _⟩ < 4`,
every integer greedy water-filling trace at `(b - bTail) * dEff` steps returns `fun _ ↦ b`, and
`fun _ ↦ b` is the unique global minimizer of `bitAllocDistortion σSq` on
`IsFeasibleBitAlloc (b * dEff) bTail`. -/
theorem prop_wf_uniform_of_strict {dEff bTail b : ℕ} {σSq : Fin dEff → ℝ}
    (hd : 0 < dEff) (hbt : bTail ≤ b) (hanti : Antitone σSq) (hpos : ∀ k, 0 < σSq k)
    (hlt : σSq ⟨0, hd⟩ / σSq ⟨dEff - 1, Nat.sub_lt hd Nat.one_pos⟩ < 4) :
    (∀ bOut, IsGreedyWaterFillTrace σSq (fun _ ↦ bTail) ((b - bTail) * dEff) bOut →
      bOut = fun _ ↦ b) ∧
    IsFeasibleBitAlloc (b * dEff) bTail (fun _ : Fin dEff ↦ b) ∧
    (∀ b', IsFeasibleBitAlloc (b * dEff) bTail b' → b' ≠ (fun _ : Fin dEff ↦ b) →
      bitAllocDistortion σSq (fun _ ↦ b) < bitAllocDistortion σSq b') := by
  have hratio : Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ σSq /
      Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ σSq < 4 := by
    rwa [sup'_eq_zero_of_antitone hd hanti, inf'_eq_last_of_antitone hd hanti]
  exact prop_wf_uniform_of_strict_ratio hd hbt hpos hratio

/-- Weak uniformity threshold (`sup / inf ≤ 4`): when `σ_max² / σ_min² ≤ 4`, the uniform
allocation `fun _ ↦ b` is a global minimizer of `bitAllocDistortion σSq` on
`IsFeasibleBitAlloc (b * dEff) bTail`, and `greedyWaterFillMinBits` returns `fun _ ↦ b`. -/
theorem prop_wf_uniform_of_le_ratio {dEff bTail b : ℕ} {σSq : Fin dEff → ℝ}
    (hd : 0 < dEff) (hbt : bTail ≤ b) (hpos : ∀ k, 0 < σSq k)
    (hle : Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ σSq /
      Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ σSq ≤ 4) :
    IsFeasibleBitAlloc (b * dEff) bTail (fun _ : Fin dEff ↦ b) ∧
    (∀ b', IsFeasibleBitAlloc (b * dEff) bTail b' →
      bitAllocDistortion σSq (fun _ ↦ b) ≤ bitAllocDistortion σSq b') ∧
    greedyWaterFillMinBits σSq bTail ((b - bTail) * dEff) = fun _ ↦ b := by
  let hne : (Finset.univ : Finset (Fin dEff)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hmin_pos : 0 < Finset.univ.inf' hne σSq :=
    (Finset.lt_inf'_iff hne).mpr fun k _ ↦ hpos k
  have hpair : ∀ i j, σSq i ≤ 4 * σSq j := fun i j ↦ by
    have hi : σSq i ≤ Finset.univ.sup' hne σSq := Finset.le_sup' σSq (Finset.mem_univ i)
    have hj : Finset.univ.inf' hne σSq ≤ σSq j := Finset.inf'_le σSq (Finset.mem_univ j)
    have hsup_le : Finset.univ.sup' hne σSq ≤ 4 * Finset.univ.inf' hne σSq :=
      (div_le_iff₀ hmin_pos).mp hle
    linarith
  refine ⟨isFeasibleBitAlloc_const hbt,
    fun b' hb' ↦ const_min_of_pair_le hd hpos hpair hb'.2, ?_⟩
  rcases minBits_level_invariant_of_le hd hpos hpair ((b - bTail) * dEff) with ⟨hbound, hsum⟩
  exact level_const_at_mul hd hbt hbound hsum

/-- Weak uniformity threshold for antitone variances (`σSq ⟨0, hd⟩ / σSq ⟨dEff - 1, _⟩ ≤ 4`):
`fun _ ↦ b` is a global minimizer of `bitAllocDistortion σSq` on
`IsFeasibleBitAlloc (b * dEff) bTail`, and `greedyWaterFillMinBits` returns `fun _ ↦ b`. -/
theorem prop_wf_uniform_of_le {dEff bTail b : ℕ} {σSq : Fin dEff → ℝ}
    (hd : 0 < dEff) (hbt : bTail ≤ b) (hanti : Antitone σSq) (hpos : ∀ k, 0 < σSq k)
    (hle : σSq ⟨0, hd⟩ / σSq ⟨dEff - 1, Nat.sub_lt hd Nat.one_pos⟩ ≤ 4) :
    IsFeasibleBitAlloc (b * dEff) bTail (fun _ : Fin dEff ↦ b) ∧
    (∀ b', IsFeasibleBitAlloc (b * dEff) bTail b' →
      bitAllocDistortion σSq (fun _ ↦ b) ≤ bitAllocDistortion σSq b') ∧
    greedyWaterFillMinBits σSq bTail ((b - bTail) * dEff) = fun _ ↦ b := by
  have hratio : Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ σSq /
      Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ σSq ≤ 4 := by
    rwa [sup'_eq_zero_of_antitone hd hanti, inf'_eq_last_of_antitone hd hanti]
  exact prop_wf_uniform_of_le_ratio hd hbt hpos hratio

private lemma trace_gap_invariant_of_pair_gt {dEff bTail b : ℕ} {σSq : Fin dEff → ℝ}
    {i j : Fin dEff} (hbt : bTail < b) (hj_pos : 0 < σSq j) (hgt : 4 < σSq i / σSq j) :
    ∀ T x, IsGreedyWaterFillTrace σSq (fun _ ↦ bTail) T x →
      b ≤ x j → b + 1 ≤ x i
  | 0, x, htr, hxj => by
      rcases (isGreedyWaterFillTrace_zero_iff σSq _ _).mp htr with rfl
      dsimp only at hxj
      omega
  | T + 1, x', htr, hx'j => by
      rcases (isGreedyWaterFillTrace_succ_iff σSq _ T x').mp htr with ⟨x, htr', hstep⟩
      have ih := trace_gap_invariant_of_pair_gt hbt hj_pos hgt T x htr'
      rcases hstep with ⟨k, hmax, rfl⟩
      by_cases hxj : b ≤ x j
      · have hxi : b + 1 ≤ x i := ih hxj
        by_cases hik : i = k
        · subst hik
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hik]
          exact hxi
      · have hjk : j = k := by
          by_contra hjne
          rw [Function.update_of_ne hjne] at hx'j
          exact hxj hx'j
        subst hjk
        rw [Function.update_self] at hx'j
        have hxj_eq : x j = b - 1 := by omega
        have hij : i ≠ j := by
          intro heq
          subst heq
          rw [div_self hj_pos.ne'] at hgt
          norm_num at hgt
        have hmul : 4 * σSq j < σSq i := (lt_div_iff₀ hj_pos).mp hgt
        have hgain := hmax i
        rw [marginalGain_def, marginalGain_def, hxj_eq] at hgain
        have hpow_j : (1 / 4 : ℝ) ^ (b - 1) = 4 * (1 / 4 : ℝ) ^ b := by
          have hb1 : b = (b - 1) + 1 := by omega
          conv_rhs => rw [hb1, pow_succ]
          ring
        rw [hpow_j] at hgain
        have hpow_lt : (1 / 4 : ℝ) ^ (x i) < (1 / 4 : ℝ) ^ b := by
          by_contra hge
          push Not at hge
          have hpow_b : (0 : ℝ) < (1 / 4 : ℝ) ^ b := by positivity
          nlinarith
        have hxi_gt : b < x i := by
          by_contra hle
          push Not at hle
          have hpow_mono : (1 / 4 : ℝ) ^ b ≤ (1 / 4 : ℝ) ^ (x i) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
          linarith
        rw [Function.update_of_ne hij]
        omega

/-- Pairwise converse: if `4 < σSq i / σSq j` with `0 < σSq j` and `bTail < b`, then moving `1` bit
from `j` to `i` strictly decreases `bitAllocDistortion` from `fun _ ↦ b`, and no greedy
water-filling trace starting at `fun _ ↦ bTail` can ever equal `fun _ ↦ b`. -/
theorem prop_wf_nonuniform_of_pair {dEff bTail b : ℕ} {σSq : Fin dEff → ℝ} {i j : Fin dEff}
    (hbt : bTail < b) (hj_pos : 0 < σSq j) (hgt : 4 < σSq i / σSq j) :
    (∀ T bOut, IsGreedyWaterFillTrace σSq (fun _ ↦ bTail) T bOut → bOut ≠ fun _ ↦ b) ∧
    (∃ b', IsFeasibleBitAlloc (b * dEff) bTail b' ∧
      bitAllocDistortion σSq b' < bitAllocDistortion σSq (fun _ ↦ b)) := by
  have hij : i ≠ j := by
    intro heq
    subst heq
    rw [div_self hj_pos.ne'] at hgt
    norm_num at hgt
  refine ⟨fun T bOut htr heq ↦ ?_, ?_⟩
  · have hgap := trace_gap_invariant_of_pair_gt hbt hj_pos hgt T bOut htr (by rw [heq])
    rw [heq] at hgap
    dsimp only at hgap
    omega
  · let b₁ : Fin dEff → ℕ := Function.update (fun _ ↦ b) i (b + 1)
    let b' : Fin dEff → ℕ := Function.update b₁ j (b - 1)
    refine ⟨b', ⟨?_, ?_⟩, ?_⟩
    · intro k
      by_cases hkj : k = j
      · subst hkj
        dsimp only [b']
        rw [Function.update_self]
        omega
      · dsimp only [b', b₁]
        rw [Function.update_of_ne hkj]
        by_cases hki : k = i
        · subst hki
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hki]
          exact hbt.le
    · have hj_mem : j ∈ (Finset.univ : Finset (Fin dEff)) := Finset.mem_univ j
      have hsum_b1 : ∑ k : Fin dEff, b₁ k = b * dEff + 1 := by
        simpa [b₁, Finset.sum_const, smul_eq_mul, mul_comm] using sum_update_succ (fun _ ↦ b) i
      have hb1_j : b₁ j = b := by
        dsimp only [b₁]
        exact Function.update_of_ne hij.symm (b + 1) (fun _ ↦ b)
      have hsum_b' : ∑ k : Fin dEff, b' k = (∑ k : Fin dEff, b₁ k) - 1 := by
        dsimp only [b']
        rw [← Finset.add_sum_erase Finset.univ (Function.update b₁ j (b - 1)) hj_mem,
          ← Finset.add_sum_erase Finset.univ b₁ hj_mem]
        have herase :
            ∑ k ∈ Finset.univ.erase j, Function.update b₁ j (b - 1) k =
              ∑ k ∈ Finset.univ.erase j, b₁ k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase hk) (b - 1) b₁
        rw [herase, Function.update_self, hb1_j]
        have hle_sum : b ≤ ∑ k : Fin dEff, b₁ k := by
          rw [← Finset.add_sum_erase Finset.univ b₁ hj_mem, hb1_j]
          exact Nat.le_add_right b _
        omega
      rw [hsum_b', hsum_b1]
      omega
    · have hdiff :
          bitAllocDistortion σSq (fun _ ↦ b) - bitAllocDistortion σSq b' =
            (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ b * (σSq i - 4 * σSq j) := by
        rw [bitAllocDistortion_def, bitAllocDistortion_def, ← Finset.sum_sub_distrib]
        have hj_mem : j ∈ (Finset.univ : Finset (Fin dEff)) := Finset.mem_univ j
        have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        rw [← Finset.add_sum_erase Finset.univ _ hj_mem,
          ← Finset.add_sum_erase (Finset.univ.erase j) _ hi_mem]
        have hrest :
            ∑ k ∈ (Finset.univ.erase j).erase i,
              (σSq k * (1 / 4 : ℝ) ^ b - σSq k * (1 / 4 : ℝ) ^ (b' k)) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          dsimp only [b', b₁]
          rw [Function.update_of_ne hkj, Function.update_of_ne hki, sub_self]
        have hbj : b' j = b - 1 := by
          dsimp only [b']
          exact Function.update_self j (b - 1) b₁
        have hbi : b' i = b + 1 := by
          dsimp only [b', b₁]
          rw [Function.update_of_ne hij, Function.update_self]
        have hpow_j : (1 / 4 : ℝ) ^ (b - 1) = 4 * (1 / 4 : ℝ) ^ b := by
          have hb1 : b = (b - 1) + 1 := by omega
          conv_rhs => rw [hb1, pow_succ]
          ring
        rw [hrest, add_zero, hbj, hbi, hpow_j, pow_succ]
        ring
      have hmul : 4 * σSq j < σSq i := (lt_div_iff₀ hj_pos).mp hgt
      have hpos_pow : (0 : ℝ) < (1 / 4 : ℝ) ^ b := by positivity
      nlinarith

/-- General converse (`4 < sup / inf`): when `σ_max² / σ_min² > 4` and `bTail < b`, `fun _ ↦ b`
is not a global minimizer and no greedy water-filling trace ever reaches `fun _ ↦ b`. -/
theorem prop_wf_nonuniform_of_gt_ratio {dEff bTail b : ℕ} {σSq : Fin dEff → ℝ}
    (hd : 0 < dEff) (hbt : bTail < b) (hpos : ∀ k, 0 < σSq k)
    (hgt : 4 < Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ σSq /
      Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ σSq) :
    (∀ T bOut, IsGreedyWaterFillTrace σSq (fun _ ↦ bTail) T bOut → bOut ≠ fun _ ↦ b) ∧
    (∃ b', IsFeasibleBitAlloc (b * dEff) bTail b' ∧
      bitAllocDistortion σSq b' < bitAllocDistortion σSq (fun _ ↦ b)) := by
  let hne : (Finset.univ : Finset (Fin dEff)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rcases Finset.exists_mem_eq_sup' hne σSq with ⟨i, _, hi⟩
  have hiMin : ∃ j : Fin dEff, Finset.univ.inf' hne σSq = σSq j := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ -σSq k)
    refine ⟨j, le_antisymm (Finset.inf'_le σSq (Finset.mem_univ j))
      (Finset.le_inf' hne σSq fun k _ ↦ ?_)⟩
    have hk := Finset.le_sup' (fun m ↦ -σSq m) (Finset.mem_univ k)
    linarith
  rcases hiMin with ⟨j, hj⟩
  rw [hi, hj] at hgt
  exact prop_wf_nonuniform_of_pair hbt (hpos j) hgt

/-- Converse for antitone variances: if `2 ≤ dEff`, `bTail < b`, `Antitone σSq`, `∀ k, 0 < σSq k`,
and `4 < σSq ⟨0, _⟩ / σSq ⟨dEff - 1, _⟩`, then `fun _ ↦ b` is not a global minimizer (moving `1`
bit from `dEff - 1` to `0` strictly decreases distortion) and no greedy water-filling trace yields
`fun _ ↦ b`. -/
theorem prop_wf_nonuniform_of_gt {dEff bTail b : ℕ} {σSq : Fin dEff → ℝ}
    (hd : 2 ≤ dEff) (hbt : bTail < b) (hanti : Antitone σSq) (hpos : ∀ k, 0 < σSq k)
    (hgt : 4 < σSq ⟨0, by omega⟩ / σSq ⟨dEff - 1, by omega⟩) :
    (∀ T bOut, IsGreedyWaterFillTrace σSq (fun _ ↦ bTail) T bOut → bOut ≠ fun _ ↦ b) ∧
    (∃ b', IsFeasibleBitAlloc (b * dEff) bTail b' ∧
      bitAllocDistortion σSq b' < bitAllocDistortion σSq (fun _ ↦ b)) := by
  have hd0 : 0 < dEff := by omega
  have hratio : 4 < Finset.univ.sup' ⟨⟨0, hd0⟩, Finset.mem_univ _⟩ σSq /
      Finset.univ.inf' ⟨⟨0, hd0⟩, Finset.mem_univ _⟩ σSq := by
    rwa [sup'_eq_zero_of_antitone hd0 hanti, inf'_eq_last_of_antitone hd0 hanti]
  exact prop_wf_nonuniform_of_gt_ratio hd0 hbt hpos hratio

/-! ### Boundary tie-breaking counterexample and `lowrank_steep` benchmark -/

/-- Boundary tie-breaking counterexample at variance ratio `4`: with `dEff = 2`, `σSq = ![4, 1]`,
`bTail = 2`, and `b = 3` (`steps = 2`), `σSq 0 / σSq 1 = 4`, yet standard first-index greedy
water-filling `greedyWaterFillFirstIdx` returns `![4, 2] ≠ fun _ ↦ 3` (matching the optimal
distortion `5 / 64` of `![3, 3]`), while `greedyWaterFillMinBits` returns `fun _ ↦ 3`. -/
theorem prop_wf_boundary_tieBreak_counterexample :
    let σSq : Fin 2 → ℝ := ![4, 1]
    (∀ k, 0 < σSq k) ∧
    Antitone σSq ∧
    σSq 0 / σSq 1 = 4 ∧
    greedyWaterFillFirstIdx σSq 2 2 = ![4, 2] ∧
    greedyWaterFillFirstIdx σSq 2 2 ≠ (fun _ ↦ 3) ∧
    greedyWaterFillMinBits σSq 2 2 = (fun _ ↦ 3) ∧
    bitAllocDistortion σSq ![4, 2] = 5 / 64 ∧
    bitAllocDistortion σSq (fun _ ↦ 3) = 5 / 64 := by
  let σSq : Fin 2 → ℝ := ![4, 1]
  have hpos : ∀ k, 0 < σSq k := fun k ↦ by fin_cases k <;> norm_num [σSq]
  have hanti : Antitone σSq := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [σSq]
  have hratio : σSq 0 / σSq 1 = 4 := by norm_num [σSq]
  have h1 : greedyWaterFillFirstIdx σSq 2 1 = ![3, 2] := by
    have hstep := greedyWaterFillFirstIdx_succ_eq_update_of (by omega : 0 < 2) σSq 2 0 (k := 0)
      (fun j ↦ by fin_cases j <;> norm_num [marginalGain_def, σSq])
      (fun j _ ↦ Fin.zero_le j)
    rw [greedyWaterFillFirstIdx_zero] at hstep
    ext i
    rw [hstep]
    fin_cases i <;> rfl
  have h2 : greedyWaterFillFirstIdx σSq 2 2 = ![4, 2] := by
    have hstep := greedyWaterFillFirstIdx_succ_eq_update_of (by omega : 0 < 2) σSq 2 1 (k := 0)
      (fun j ↦ by fin_cases j <;> norm_num [h1, marginalGain_def, σSq])
      (fun j _ ↦ Fin.zero_le j)
    rw [h1] at hstep
    ext i
    rw [hstep]
    fin_cases i <;> rfl
  have hne : greedyWaterFillFirstIdx σSq 2 2 ≠ (fun _ ↦ 3) := by
    rw [h2]
    intro heq
    have h0 := congrFun heq 0
    simp at h0
  have hmin : greedyWaterFillMinBits σSq 2 2 = (fun _ ↦ 3) :=
    (prop_wf_uniform_of_le (by omega : 0 < 2) (by omega : 2 ≤ 3) hanti hpos
      (by norm_num [σSq])).2.2
  have hd1 : bitAllocDistortion σSq ![4, 2] = 5 / 64 := by
    norm_num [bitAllocDistortion_def, Fin.sum_univ_two, σSq]
  have hd2 : bitAllocDistortion σSq (fun _ ↦ 3) = 5 / 64 := by
    norm_num [bitAllocDistortion_def, Fin.sum_univ_two, σSq]
  exact ⟨hpos, hanti, hratio, h2, hne, hmin, hd1, hd2⟩

/-- Activation of greedy water-filling on the exponential-decay `lowrank_steep` benchmark
(`dEff = 4`, `σSq = ![1, 1 / 2, 1 / 4, 1 / 8]`, `bTail = 2`, `b = 3`, `steps = 4`): the variance
ratio is `8 > 4`, and `greedyWaterFillFirstIdx` returns `![4, 3, 3, 2]`, which is non-uniform and
strictly reduces distortion (`3 / 128 < 15 / 512`) relative to `fun _ ↦ 3`. -/
theorem lowrank_steep_waterfill_activates :
    let σSq : Fin 4 → ℝ := ![1, 1 / 2, 1 / 4, 1 / 8]
    (∀ k, 0 < σSq k) ∧
    Antitone σSq ∧
    σSq 0 / σSq 3 = 8 ∧
    greedyWaterFillFirstIdx σSq 2 4 = ![4, 3, 3, 2] ∧
    greedyWaterFillFirstIdx σSq 2 4 ≠ (fun _ ↦ 3) ∧
    bitAllocDistortion σSq (greedyWaterFillFirstIdx σSq 2 4) = 3 / 128 ∧
    bitAllocDistortion σSq (fun _ ↦ 3) = 15 / 512 ∧
    bitAllocDistortion σSq (greedyWaterFillFirstIdx σSq 2 4) <
      bitAllocDistortion σSq (fun _ ↦ 3) := by
  let σSq : Fin 4 → ℝ := ![1, 1 / 2, 1 / 4, 1 / 8]
  have hpos : ∀ k, 0 < σSq k := fun k ↦ by fin_cases k <;> norm_num [σSq]
  have hanti : Antitone σSq := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [σSq]
  have hratio : σSq 0 / σSq 3 = 8 := by norm_num [σSq]
  have hs1 : greedyWaterFillFirstIdx σSq 2 1 = ![3, 2, 2, 2] := by
    have hstep := greedyWaterFillFirstIdx_succ_eq_update_of (by omega : 0 < 4) σSq 2 0 (k := 0)
      (fun j ↦ by fin_cases j <;> norm_num [marginalGain_def, σSq])
      (fun j _ ↦ Fin.zero_le j)
    rw [greedyWaterFillFirstIdx_zero] at hstep
    ext i; rw [hstep]; fin_cases i <;> rfl
  have hs2 : greedyWaterFillFirstIdx σSq 2 2 = ![3, 3, 2, 2] := by
    have hstep := greedyWaterFillFirstIdx_succ_eq_update_of (by omega : 0 < 4) σSq 2 1 (k := 1)
      (fun j ↦ by fin_cases j <;> norm_num [hs1, marginalGain_def, σSq])
      (fun j hj ↦ by
        fin_cases j
        · norm_num [hs1, marginalGain_def, σSq] at hj
        · exact le_rfl
        · norm_num [hs1, marginalGain_def, σSq] at hj
        · norm_num [hs1, marginalGain_def, σSq] at hj)
    rw [hs1] at hstep
    ext i; rw [hstep]; fin_cases i <;> rfl
  have hs3 : greedyWaterFillFirstIdx σSq 2 3 = ![4, 3, 2, 2] := by
    have hstep := greedyWaterFillFirstIdx_succ_eq_update_of (by omega : 0 < 4) σSq 2 2 (k := 0)
      (fun j ↦ by fin_cases j <;> norm_num [hs2, marginalGain_def, σSq])
      (fun j _ ↦ Fin.zero_le j)
    rw [hs2] at hstep
    ext i; rw [hstep]; fin_cases i <;> rfl
  have hs4 : greedyWaterFillFirstIdx σSq 2 4 = ![4, 3, 3, 2] := by
    have hstep := greedyWaterFillFirstIdx_succ_eq_update_of (by omega : 0 < 4) σSq 2 3 (k := 2)
      (fun j ↦ by fin_cases j <;> norm_num [hs3, marginalGain_def, σSq])
      (fun j hj ↦ by
        fin_cases j
        · norm_num [hs3, marginalGain_def, σSq] at hj
        · norm_num [hs3, marginalGain_def, σSq] at hj
        · exact le_rfl
        · norm_num [hs3, marginalGain_def, σSq] at hj)
    rw [hs3] at hstep
    ext i; rw [hstep]; fin_cases i <;> rfl
  have hne : greedyWaterFillFirstIdx σSq 2 4 ≠ (fun _ ↦ 3) := by
    rw [hs4]
    intro heq
    have h0 := congrFun heq 0
    simp at h0
  have hd_wf : bitAllocDistortion σSq (greedyWaterFillFirstIdx σSq 2 4) = 3 / 128 := by
    rw [hs4]
    norm_num [bitAllocDistortion_def, Fin.sum_univ_four, σSq]
  have hd_unif : bitAllocDistortion σSq (fun _ ↦ 3) = 15 / 512 := by
    norm_num [bitAllocDistortion_def, Fin.sum_univ_four, σSq]
  have hlt : bitAllocDistortion σSq (greedyWaterFillFirstIdx σSq 2 4) <
      bitAllocDistortion σSq (fun _ ↦ 3) := by
    rw [hd_wf, hd_unif]
    norm_num
  exact ⟨hpos, hanti, hratio, hs4, hne, hd_wf, hd_unif, hlt⟩

end Papers.arxiv_2607_09683
