module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kapil Vaidya, Eric Knorr, Tim Kraska,
   Michael Mitzenmacher, "Partitioned Learned Bloom Filter", arXiv:2006.03176,
   https://arxiv.org/abs/2006.03176. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_03176.GeneralOptimality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module provides concrete, non-degenerate intended-domain witnesses (with `k = 3`, `N = 4`,
`m = 8`, non-uniform key and non-key densities `g ≠ h`, active FPR capping, strict monotone
likelihood ratio, and concrete Bloom filters exhibiting both zero false negatives and genuine
true negatives) establishing joint satisfiability and non-vacuity of all main structures and
theorems in `Papers.arxiv_2006_03176`.

## Main results

- `witness_standardBloomFilter`: concrete `8`-bit, `2`-hash standard Bloom filter on `Fin 4`
  exhibiting zero false negatives on `{0, 1}` and a genuine true negative at `2`.
- `witness_partitionedLearnedBloomFilter`: concrete `3`-region PLBF on `Fin 6` witnessing
  `ScorePartition`, `PartitionedLearnedBloomFilter.query_of_mem`, and `weightedFPR_eq`.
- `witness_relaxedKKT`: concrete `k = 3` non-uniform instance with `0 < klDivBits g h`
  witnessing `kkt_satisfied_by_relaxedOptimalFPR` and `relaxedOptimalFPR_general_optimal_of_le_one`.
- `witness_optimalFPR_activeCapping`: concrete `k = 3` instance where `relaxedOptimalFPR`
  exceeds `1` on region `2`, showing Algorithm 1 actively caps region `2` to `1` and outputs the
  unique exact water-filling optimum `![1/6, 2/3, 1]`.
- `witness_algSolGeneral_mlr`: concrete `N = 4, k = 3` strictly monotone likelihood ratio
  instance jointly witnessing `algSolGeneral_feasible`, `algSolGeneral_optimal_of_mlr`, and
  `algSolGeneralWork_le`.
- `witness_sandwiching_and_variants`: concrete `k = 3` instance witnessing
  `sandwichedPLBF_equiv` (with `f₀ = 5/8 < 1`) and `standardBloom_gt_optimalBloom_savings`.
-/

public section

namespace Papers.arxiv_2006_03176

open scoped BigOperators

/-- Non-degenerate `8`-bit, `2`-hash standard Bloom filter witness on `Fin 4`: every inserted key
`x ∈ {0, 1}` is accepted (`query_build_of_mem`), while non-key `2` is rejected
(`query_build_eq_false_of_exists`). -/
theorem witness_standardBloomFilter :
    ∃ (S : Finset (Fin 4)) (hashes : Fin 2 → Fin 4 → Fin 8),
      S.card = 2 ∧
      (∀ x ∈ S, (StandardBloomFilter.build S hashes).query x = true) ∧
      (∃ y : Fin 4, y ∉ S ∧ (StandardBloomFilter.build S hashes).query y = false) := by
  let S : Finset (Fin 4) := {0, 1}
  let hashes : Fin 2 → Fin 4 → Fin 8 := fun i x ↦
    if i = 0 then ⟨x.val, by omega⟩ else ⟨x.val + 4, by omega⟩
  refine ⟨S, hashes, by decide, fun x hx ↦ StandardBloomFilter.query_build_of_mem hashes hx,
    2, by decide, ?_⟩
  refine StandardBloomFilter.query_build_eq_false_of_exists hashes ⟨0, ?_⟩
  intro x hx j
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
  fin_cases j <;> rcases hx with rfl | rfl <;> decide

/-- Non-degenerate `3`-region PLBF witness on `Fin 6` with key set `S = {0, 2, 4}`, non-key query
set `Q = {1, 3, 5}`, strictly monotone score thresholds `![0, 1/3, 2/3, 1]`, and region `2`
having `f_2 = 1` (no backup filter): witnesses zero false negatives (`query_of_mem`), genuine
true negatives (`1, 3`), a genuine false positive (`5`), and exact `weightedFPR_eq`. -/
theorem witness_partitionedLearnedBloomFilter :
    ∃ (bf : PartitionedLearnedBloomFilter (Fin 6) 3) (S Q : Finset (Fin 6)),
      S.card = 3 ∧ Q.card = 3 ∧ Disjoint S Q ∧
      (∀ x ∈ S, bf.query x = true) ∧
      bf.query 1 = false ∧ bf.query 3 = false ∧ bf.query 5 = true ∧
      (∑ x ∈ Q, (if bf.query x = true then (1 / 3 : ℝ) else 0)) =
        overallFPR ![1 / 3, 1 / 3, 1 / 3] ![0, 0, 1] := by
  let P : ScorePartition 3 :=
    { pos := by omega
      t := ![0, 1 / 3, 2 / 3, 1]
      t_zero := rfl
      t_last := rfl
      mono := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> first | (exfalso; revert hab; decide) | norm_num }
  let bf : PartitionedLearnedBloomFilter (Fin 6) 3 :=
    { score := fun x ↦ (2 * (x.val : ℝ) + 1) / 12
      partition := P
      backup := fun i x ↦
        if i = 0 then decide (x = 0)
        else if i = 1 then decide (x = 2)
        else true }
  have hreg : ∀ x : Fin 6, bf.partition.regionOf (bf.score x) =
      if x.val < 2 then 0 else if x.val < 4 then 1 else 2 := by
    intro x
    have hs0 : 0 ≤ bf.score x := by
      dsimp only [bf]
      positivity
    have hs1 : bf.score x ≤ 1 := by
      dsimp only [bf]
      have hx : (x.val : ℝ) ≤ 5 := by exact_mod_cast (show x.val ≤ 5 by omega)
      linarith
    have hle := P.le_t_succ_regionOf hs1
    have hge := P.t_castSucc_le_of_regionOf hs0 hs1
    change P.regionOf (bf.score x) = _
    generalize P.regionOf (bf.score x) = r at hle hge ⊢
    fin_cases x <;> fin_cases r <;> dsimp only [bf, P] at hle hge ⊢ <;>
      first
      | rfl
      | (exfalso; norm_num at hle; done)
      | (exfalso; dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE] at hge; norm_num at hge)
  let S : Finset (Fin 6) := {0, 2, 4}
  let Q : Finset (Fin 6) := {1, 3, 5}
  have hS_true : ∀ x ∈ (S : Set (Fin 6)),
      bf.backup (bf.partition.regionOf (bf.score x)) x = true := by
    intro x hx
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> rw [hreg] <;> decide
  refine ⟨bf, S, Q, by decide, by decide, by decide,
    fun x hx ↦ bf.query_of_mem hS_true hx, ?_, ?_, ?_, ?_⟩
  · rw [bf.query_eq, hreg]; decide
  · rw [bf.query_eq, hreg]; decide
  · rw [bf.query_eq, hreg]; decide
  · rw [overallFPR_eq_sum]
    refine bf.weightedFPR_eq Q (fun _ ↦ (1 / 3 : ℝ)) ![1 / 3, 1 / 3, 1 / 3] ![0, 0, 1] ?_
    intro i
    fin_cases i
    · change (∑ x ∈ Q with bf.partition.regionOf (bf.score x) = 0,
        (if bf.backup 0 x = true then (1 / 3 : ℝ) else 0)) =
        ![1 / 3, 1 / 3, 1 / 3] 0 * ![0, 0, 1] 0
      have hfilt : Q.filter (fun x ↦ bf.partition.regionOf (bf.score x) = 0) = {1} := by
        ext x; simp only [Q, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hr⟩ <;> rw [hreg] at hr <;> simp at hr ⊢
        · rintro rfl; refine ⟨Or.inl rfl, ?_⟩; rw [hreg]; decide
      rw [hfilt, Finset.sum_singleton]
      norm_num [bf]
    · change (∑ x ∈ Q with bf.partition.regionOf (bf.score x) = 1,
        (if bf.backup 1 x = true then (1 / 3 : ℝ) else 0)) =
        ![1 / 3, 1 / 3, 1 / 3] 1 * ![0, 0, 1] 1
      have hfilt : Q.filter (fun x ↦ bf.partition.regionOf (bf.score x) = 1) = {3} := by
        ext x; simp only [Q, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hr⟩ <;> rw [hreg] at hr <;> simp at hr ⊢
        · rintro rfl; refine ⟨Or.inr (Or.inl rfl), ?_⟩; rw [hreg]; decide
      rw [hfilt, Finset.sum_singleton]
      norm_num [bf]
    · change (∑ x ∈ Q with bf.partition.regionOf (bf.score x) = 2,
        (if bf.backup 2 x = true then (1 / 3 : ℝ) else 0)) =
        ![1 / 3, 1 / 3, 1 / 3] 2 * ![0, 0, 1] 2
      have hfilt : Q.filter (fun x ↦ bf.partition.regionOf (bf.score x) = 2) = {5} := by
        ext x; simp only [Q, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hr⟩ <;> rw [hreg] at hr <;> simp at hr ⊢
        · rintro rfl; refine ⟨Or.inr (Or.inr rfl), ?_⟩; rw [hreg]; decide
      rw [hfilt, Finset.sum_singleton]
      norm_num [bf]

/-- Non-degenerate `k = 3` witness for relaxed KKT optimality (`RelaxedKKT`): with
`g = ![1/8, 1/4, 5/8]`, `h = ![1/2, 1/4, 1/4]`, `F = 1/4`, `S_size = 100`, `c = 2`, all relaxed
FPRs lie strictly in `(0, 1)`, `klDivBits g h > 0`, KKT stationarity holds at every coordinate,
and `relaxedOptimalFPR` is globally optimal over all general-feasible vectors. -/
theorem witness_relaxedKKT :
    let g : Fin 3 → ℝ := ![1 / 8, 1 / 4, 5 / 8]
    let h : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let fStar := relaxedOptimalFPR (1 / 4) g h
    0 < klDivBits g h ∧
    IsGeneralFeasible h (1 / 4) fStar ∧
    (∀ i : Fin 3, fStar i < 1) ∧
    (∀ i : Fin 3,
      deriv (fun x ↦ relaxedLagrangian 2 (1 / 4) g h (Function.update fStar i x)
        (relaxedOptimalMultiplier 2 (1 / 4))) (fStar i) = 0) ∧
    (∀ f : Fin 3 → ℝ, IsGeneralFeasible h (1 / 4) f →
      backupSpace 100 2 g fStar ≤ backupSpace 100 2 g f) := by
  intro g h fStar
  have hg : ∀ i : Fin 3, 0 < g i := by intro i; fin_cases i <;> norm_num [g]
  have hh : ∀ i : Fin 3, 0 < h i := by intro i; fin_cases i <;> norm_num [h]
  have hsumg : ∑ i : Fin 3, g i = 1 := by simp [Fin.sum_univ_three, g]; norm_num
  have hsumh : ∑ i : Fin 3, h i = 1 := by simp [Fin.sum_univ_three, h]; norm_num
  have hne : g ≠ h := fun heq ↦ by
    have h0 := congrFun heq 0
    norm_num [g, h] at h0
  have hkl_pos : 0 < klDivBits g h := by
    have hge := klDivBits_nonneg (fun i ↦ le_of_lt (hg i)) hh hsumg hsumh
    have hne0 : klDivBits g h ≠ 0 := fun h0 ↦
      hne ((klDivBits_eq_zero_iff (fun i ↦ le_of_lt (hg i)) hh hsumg hsumh).mp h0)
    exact lt_of_le_of_ne hge hne0.symm
  have hlt1 : ∀ i : Fin 3, fStar i < 1 := by
    intro i
    dsimp only [fStar]
    rw [relaxedOptimalFPR_apply]
    fin_cases i <;> norm_num [g, h]
  have hopt := relaxedOptimalFPR_general_optimal_of_le_one (S_size := 100) (c := 2) (F := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) hg hh hsumg (fun i ↦ le_of_lt (hlt1 i))
  have hkkt := kkt_satisfied_by_relaxedOptimalFPR (c := 2) (F := 1 / 4)
    (by norm_num) (by norm_num) hg hh hsumg
  exact ⟨hkl_pos, hopt.1, hlt1, hkkt.2, hopt.2⟩

/-- Non-degenerate `k = 3` witness for Algorithm 1 (`OptimalFPR`) with **active capping**:
on `g = ![1/8, 1/4, 5/8]`, `h = ![1/2, 1/4, 1/4]`, `F = 1/2`, the relaxed solution exceeds `1`
on region `2` (`5/4 > 1`), so Algorithm 1 caps region `2` to `1` and returns the unique exact
water-filling minimizer `![1/6, 2/3, 1]` achieving `overallFPR = 1/2`. -/
theorem witness_optimalFPR_activeCapping :
    let g : Fin 3 → ℝ := ![1 / 8, 1 / 4, 5 / 8]
    let h : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    1 < relaxedOptimalFPR (1 / 2) g h 2 ∧
    optimalFPR g h (1 / 2) = ![1 / 6, 2 / 3, 1] ∧
    IsGeneralFeasible h (1 / 2) (optimalFPR g h (1 / 2)) ∧
    overallFPR h (optimalFPR g h (1 / 2)) = 1 / 2 ∧
    (∀ f : Fin 3 → ℝ, IsGeneralFeasible h (1 / 2) f →
      backupSpace 100 2 g (optimalFPR g h (1 / 2)) ≤ backupSpace 100 2 g f) := by
  intro g h
  have hg : ∀ i : Fin 3, 0 < g i := by intro i; fin_cases i <;> norm_num [g]
  have hh : ∀ i : Fin 3, 0 < h i := by intro i; fin_cases i <;> norm_num [h]
  have hsumg : ∑ i : Fin 3, g i = 1 := by simp [Fin.sum_univ_three, g]; norm_num
  have hsumh : ∑ i : Fin 3, h i = 1 := by simp [Fin.sum_univ_three, h]; norm_num
  have hrel_gt : 1 < relaxedOptimalFPR (1 / 2) g h 2 := by
    rw [relaxedOptimalFPR_apply]
    norm_num [g, h]
  let f0 : Fin 3 → ℝ := ![1 / 6, 2 / 3, 1]
  have hf0_wf : ∀ i : Fin 3, f0 i = min 1 ((2 / 3 : ℝ) * (g i / h i)) := by
    intro i; fin_cases i <;> norm_num [f0, g, h]
  have hf0_fpr : overallFPR h f0 = 1 / 2 := by
    rw [overallFPR_eq_sum, Fin.sum_univ_three]
    norm_num [h, f0]
  have hf0_feas : IsGeneralFeasible h (1 / 2) f0 :=
    ⟨by intro i; fin_cases i <;> norm_num [f0],
     by intro i; fin_cases i <;> norm_num [f0],
     le_of_eq hf0_fpr⟩
  have hopt_feas := optimalFPR_feasible (F := 1 / 2) (by norm_num) (by norm_num) hg hh hsumg hsumh
  have hle1 : backupSpace 100 2 g (optimalFPR g h (1 / 2)) ≤ backupSpace 100 2 g f0 :=
    backupSpace_optimalFPR_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hg hh hsumg hsumh hf0_feas
  have hle2 : backupSpace 100 2 g f0 ≤ backupSpace 100 2 g (optimalFPR g h (1 / 2)) := by
    have hlag := waterfilling_lagrangian_le (α := 2 / 3) (by norm_num) hg hh hf0_wf
      hopt_feas.pos hopt_feas.le_one
    rw [hf0_fpr] at hlag
    have hnonneg : 0 ≤ (1 / 2 - overallFPR h (optimalFPR g h (1 / 2))) / (2 / 3) :=
      div_nonneg (sub_nonneg.mpr hopt_feas.fpr_le) (by norm_num)
    rw [backupSpace_eq_mul_sum_log, backupSpace_eq_mul_sum_log]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcoeff : 0 ≤ (100 : ℝ) * 2 / Real.log 2 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hcoeff
  have heq : optimalFPR g h (1 / 2) = f0 :=
    ((backupSpace_optimalFPR_eq_iff (S_size := 100) (c := 2) (F := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hg hh hsumg hsumh hf0_feas).mp (le_antisymm hle2 hle1)).symm
  refine ⟨hrel_gt, heq, hopt_feas, by rw [heq, hf0_fpr], fun f hf ↦
    backupSpace_optimalFPR_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hg hh hsumg hsumh hf⟩

/-- Non-degenerate `N = 4, k = 3` strictly monotone likelihood ratio witness for Algorithm 3
(`GeneralOptimality`): on `g = ![1/16, 1/8, 3/16, 5/8]`, `h = ![1/4, 1/4, 1/4, 1/4]`, `F = 1/2`,
`S_size = 100`, `c = 2`, all hypotheses of `algSolGeneral_optimal_of_mlr` hold jointly,
Algorithm 3 achieves exact target FPR `1/2`, globally minimizes backup space over all `3`-region
discrete partitions and general-feasible FPR vectors, and performs at most `4^3 * 3` transitions.
-/
theorem witness_algSolGeneral_mlr :
    let g : Fin 4 → ℝ := ![1 / 16, 1 / 8, 3 / 16, 5 / 8]
    let h : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    let P := algSolGeneralPartition 100 2 g h (1 / 2) 3 (by omega) (by omega)
    let f := algSolGeneralFPR 100 2 g h (1 / 2) 3 (by omega) (by omega)
    (∀ r₁ r₂ : Fin 4, r₁ < r₂ → g r₁ / h r₁ < g r₂ / h r₂) ∧
    IsGeneralFeasible (P.regionSum h) (1 / 2) f ∧
    overallFPR (P.regionSum h) f = 1 / 2 ∧
    (∀ (P' : DiscretePartition 4 3) (f' : Fin 3 → ℝ),
      IsGeneralFeasible (P'.regionSum h) (1 / 2) f' →
      backupSpace 100 2 (P.regionSum g) f ≤ backupSpace 100 2 (P'.regionSum g) f') ∧
    algSolGeneralWork 4 3 ≤ 4 ^ 3 * 3 := by
  intro g h P f
  have hg : ∀ r : Fin 4, 0 < g r := by intro r; fin_cases r <;> norm_num [g]
  have hh : ∀ r : Fin 4, 0 < h r := by intro r; fin_cases r <;> norm_num [h]
  have hsumg : ∑ r : Fin 4, g r = 1 := by simp [Fin.sum_univ_four, g]; norm_num
  have hsumh : ∑ r : Fin 4, h r = 1 := by simp [Fin.sum_univ_four, h]; norm_num
  have hstrict : ∀ r₁ r₂ : Fin 4, r₁ < r₂ → g r₁ / h r₁ < g r₂ / h r₂ := by
    intro r₁ r₂ hlt
    fin_cases r₁ <;> fin_cases r₂ <;> first | (exfalso; revert hlt; decide) | norm_num [g, h]
  have hmlr : ∀ r₁ r₂ : Fin 4, r₁ ≤ r₂ → g r₁ / h r₁ ≤ g r₂ / h r₂ := by
    intro r₁ r₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (hstrict r₁ r₂ hlt)
  have hfeas := algSolGeneral_feasible (S_size := 100) (c := 2) (F := 1 / 2) (k := 3)
    (by omega) (by omega) (by norm_num) (by norm_num) hg hh hsumg hsumh
  have hopt : ∀ (P' : DiscretePartition 4 3) (f' : Fin 3 → ℝ),
      IsGeneralFeasible (P'.regionSum h) (1 / 2) f' →
      backupSpace 100 2 (P.regionSum g) f ≤ backupSpace 100 2 (P'.regionSum g) f' := by
    intro P' f' hf'
    rw [backupSpace_algSolGeneral_eq]
    exact algSolGeneral_optimal_of_mlr (S_size := 100) (c := 2) (F := 1 / 2) (k := 3)
      (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hg hh hsumg hsumh hmlr P' f' hf'
  exact ⟨hstrict, hfeas.1, hfeas.2, hopt, algSolGeneralWork_le 4 3⟩

/-- Non-degenerate `k = 3` witness for Appendix D.1 (`sandwichedPLBF_equiv`) and Appendix D.3
(`standardBloom_gt_optimalBloom_savings`): pulling out a pre-filter `f₀ < 1` strictly reduces
model queries while preserving overall FPR and backup-filter bits, and both absolute and relative
PLBF savings are strictly larger for standard Bloom filters (`c = log₂ e`) than optimal Bloom
filters (`c = 1`). -/
theorem witness_sandwiching_and_variants :
    let g : Fin 3 → ℝ := ![1 / 8, 1 / 4, 5 / 8]
    let h : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let f : Fin 3 → ℝ := ![1 / 16, 1 / 4, 5 / 8]
    (∃ (f₀ : ℝ) (f' : Fin 3 → ℝ),
      0 < f₀ ∧ f₀ < 1 ∧ (∀ i, 0 < f' i ∧ f' i ≤ 1) ∧ (∃ i, f' i = 1) ∧
      (∑ i : Fin 3, h i * (f₀ * f' i)) = overallFPR h f ∧
      100 * 2 * Real.logb 2 (1 / f₀) + backupSpace 100 2 g f' = backupSpace 100 2 g f) ∧
    (absSpaceSaved 100 1 10 g h < absSpaceSaved 100 standardBloomOptimalConst 10 g h ∧
      relSpaceSaved 100 1 10 (1 / 4) g h <
        relSpaceSaved 100 standardBloomOptimalConst 10 (1 / 4) g h) := by
  intro g h f
  have hg : ∀ i : Fin 3, 0 ≤ g i := by intro i; fin_cases i <;> norm_num [g]
  have hh : ∀ i : Fin 3, 0 < h i := by intro i; fin_cases i <;> norm_num [h]
  have hsumg : ∑ i : Fin 3, g i = 1 := by simp [Fin.sum_univ_three, g]; norm_num
  have hsumh : ∑ i : Fin 3, h i = 1 := by simp [Fin.sum_univ_three, h]; norm_num
  have hne : g ≠ h := fun heq ↦ by
    have h0 := congrFun heq 0
    norm_num [g, h] at h0
  have hf0 : ∀ i : Fin 3, 0 < f i := by intro i; fin_cases i <;> norm_num [f]
  have hf1 : ∀ i : Fin 3, f i < 1 := by intro i; fin_cases i <;> norm_num [f]
  have hs := sandwichedPLBF_equiv (S_size := 100) (c := 2) (h := h) (by omega) hsumg hf0
    (fun i ↦ le_of_lt (hf1 i))
  refine ⟨⟨Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ f,
      fun i ↦ f i / Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ f,
      hs.1, hs.2.2.1 hf1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩,
    standardBloom_gt_optimalBloom_savings (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hg hh hsumg hsumh hne⟩

end Papers.arxiv_2006_03176
