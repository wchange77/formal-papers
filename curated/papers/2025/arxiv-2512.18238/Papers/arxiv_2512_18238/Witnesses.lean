module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ding Jia, Jingyu Zhu, Yu Sun, Aoqian Zhang,
   Shaoxu Song, Haiwei Zhang, Xiaojie Yuan, "Sync Without Guesswork: Incomplete Time Series
   Alignment", arXiv:2512.18238, https://arxiv.org/abs/2512.18238. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18238.Defs
public import Papers.arxiv_2512_18238.WeightedSetPacking
public import Papers.arxiv_2512_18238.GreedyExpectation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses, Sharpness, and Formalization-Note Counterexamples (`arXiv:2512.18238`)

Intended-domain non-vacuity witnesses, tightness constructions, and concrete counterexamples
documenting minor formalization-note clarifications for *"Sync Without Guesswork: Incomplete Time
Series Alignment"* (`arXiv:2512.18238`).

## Main results

- `witness_joint_headline_theorems`: joint intended-domain non-vacuity witness (`n = 4, m = 2`,
  genuine missing values and missing timestamps, strictly positive weight parameters, nontrivial
  conflicts, optimal size `N ≥ 2`) simultaneously satisfying Problem 1, Lemma 1, and Propositions
  1, 2, and 3.
- `proposition_2_sharpness_exact` and `proposition_2_sharpness_greedyCompose`: tightness of the
  Proposition 2 approximation ratio (`main.tex:749-751`), proved both as exact attainment on a
  maximal packing (`k₁ = 0`) and as asymptotic sharpness of `greedyCompose` for every `ε > 0`
  without tie-breaking assumptions.
- `counterexample_model_constraint_postfilter`: shows why Propositions 1–3 require the composed
  packing to satisfy the model constraint (`main.tex:267, 284, 305, 328`).
- `counterexample_literal_alg1_self_conflict`: shows why the inner loop `j ← i to |S|` in
  Algorithm 1 (`main.tex:230, 240`) must exclude self-comparison `j = i`.
- `counterexample_literal_alg2_unflushed`: shows why Algorithm 2 (`main.tex:294-304`) must flush
  the final clique `G` after the loop terminates.
- `counterexample_bestImp_nonmaximal_without_free_add`: concrete `n = 3, m = 2` instance showing
  that a weight-improving claw swap in `BestImp` (`main.tex:263-267`) can break maximality unless
  unblocked free tuples may be added.
- `counterexample_expectation_infeasible_future`: concrete `n = 4, m = 2` instance showing that
  including already-infeasible tuples in `E(g)` (`main.tex:321, 323`) can violate the Proposition 3
  ratio bound.
-/

public section

namespace Papers.arxiv_2512_18238

section TupleConstructors

/-- Helper constructor for an aligned tuple on `m = 2` time series of length `n`. -/
private def mkTuple2 {n : ℕ} (a b : Fin n) : AlignedTuple n 2 :=
  fun j ↦ if j = 0 then a else b

private theorem mkTuple2_zero {n : ℕ} (a b : Fin n) : mkTuple2 a b 0 = a := rfl

private theorem mkTuple2_one {n : ℕ} (a b : Fin n) : mkTuple2 a b 1 = b := rfl

private theorem conflicts_mkTuple2_iff {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n) :
    Conflicts (mkTuple2 a₁ b₁) (mkTuple2 a₂ b₂) ↔ a₁ = a₂ ∨ b₁ = b₂ := by
  rw [conflicts_iff]
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr hk
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private theorem mkTuple2_ne_of {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n} (h : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    mkTuple2 a₁ b₁ ≠ mkTuple2 a₂ b₂ := by
  intro heq
  rcases h with ha | hb
  · exact ha (congrFun heq 0)
  · exact hb (congrFun heq 1)

private theorem positionDistance_mkTuple2 {n : ℕ} (a b : Fin n) :
    positionDistance (mkTuple2 a b) = Nat.dist a.1 b.1 :=
  positionDistance_fin2 (mkTuple2 a b)

private theorem satisfiesPositionConstraint_mkTuple2_iff {n : ℕ} (β : ℕ) (a b : Fin n) :
    SatisfiesPositionConstraint β (mkTuple2 a b) ↔ Nat.dist a.1 b.1 ≤ β := by
  rw [satisfiesPositionConstraint_iff]
  constructor
  · intro h
    exact h 0 1
  · intro h i j
    fin_cases i <;> fin_cases j
    · simp
    · simpa [mkTuple2] using h
    · simpa [mkTuple2, Nat.dist_comm] using h
    · simp

private theorem nonMissingInTuple_mkTuple2 {n : ℕ} (D : IncompleteTimeSeries n 2) (a b : Fin n) :
    nonMissingInTuple D (mkTuple2 a b) =
      (if (D.value a 0).isSome then 1 else 0) + (if (D.value b 1).isSome then 1 else 0) := by
  rw [nonMissingInTuple_eq_sum, Fin.sum_univ_two]
  rfl

private theorem pairCount_mkTuple2_of_some {n : ℕ} (D : IncompleteTimeSeries n 2)
    {a b : Fin n} {v₀ v₁ : ℝ} (h₀ : D.value a 0 = some v₀) (h₁ : D.value b 1 = some v₁) :
    pairCount D (mkTuple2 a b) = 1 := by
  rw [pairCount_eq_choose, nonMissingInTuple_mkTuple2, h₀, h₁]
  rfl

private theorem pairCount_mkTuple2_of_none_left {n : ℕ} (D : IncompleteTimeSeries n 2)
    {a b : Fin n} (h₀ : D.value a 0 = none) :
    pairCount D (mkTuple2 a b) = 0 := by
  rw [pairCount_eq_choose, nonMissingInTuple_mkTuple2, h₀]
  cases h₁ : D.value b 1 <;> rfl

private theorem pairCount_mkTuple2_of_none_right {n : ℕ} (D : IncompleteTimeSeries n 2)
    {a b : Fin n} (h₁ : D.value b 1 = none) :
    pairCount D (mkTuple2 a b) = 0 := by
  rw [pairCount_eq_choose, nonMissingInTuple_mkTuple2, h₁]
  cases h₀ : D.value a 0 <;> rfl

private theorem fin2_tuple_eq_mkTuple2 {n : ℕ} (r : AlignedTuple n 2) :
    r = mkTuple2 (r 0) (r 1) := by
  funext j
  fin_cases j <;> rfl

private theorem satisfiesTimeConstraint_mkTuple2_of_some {n : ℕ}
    (D : IncompleteTimeSeries n 2) {θ t₀ t₁ : ℝ} {a b : Fin n}
    (hθ : 0 ≤ θ) (h₀ : D.timestamp a 0 = some t₀) (h₁ : D.timestamp b 1 = some t₁)
    (hgap : |t₀ - t₁| ≤ θ) :
    SatisfiesTimeConstraint D θ (mkTuple2 a b) := by
  rw [satisfiesTimeConstraint_iff]
  refine ⟨hθ, fun i j s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · change D.timestamp a 0 = some s₁ at hs₁
    change D.timestamp a 0 = some s₂ at hs₂
    rw [h₀] at hs₁ hs₂; cases hs₁; cases hs₂; simpa using hθ
  · change D.timestamp a 0 = some s₁ at hs₁
    change D.timestamp b 1 = some s₂ at hs₂
    rw [h₀] at hs₁; rw [h₁] at hs₂; cases hs₁; cases hs₂; exact hgap
  · change D.timestamp b 1 = some s₁ at hs₁
    change D.timestamp a 0 = some s₂ at hs₂
    rw [h₁] at hs₁; rw [h₀] at hs₂; cases hs₁; cases hs₂; simpa [abs_sub_comm] using hgap
  · change D.timestamp b 1 = some s₁ at hs₁
    change D.timestamp b 1 = some s₂ at hs₂
    rw [h₁] at hs₁ hs₂; cases hs₁; cases hs₂; simpa using hθ

end TupleConstructors

section JointNonVacuity

/-- Intended-domain incomplete multivariate time series (`n = 4, m = 2`) with genuine missing
values (`(1, 0)` and `(3, 1)`) and genuine missing timestamps (`(1, 1)` and `(3, 0)`). -/
private def witnessData : IncompleteTimeSeries 4 2 where
  timestamp i j :=
    match i.1, j.1 with
    | 0, 0 => some 0
    | 0, 1 => some 0
    | 1, 0 => some 1
    | 1, 1 => none
    | 2, 0 => some 10
    | 2, 1 => some 10
    | 3, 0 => none
    | 3, 1 => some 11
    | _, _ => none
  value i j :=
    match i.1, j.1 with
    | 0, 0 => some 1
    | 0, 1 => some 2
    | 1, 0 => none
    | 1, 1 => some 5
    | 2, 0 => some 3
    | 2, 1 => some 4
    | 3, 0 => some 6
    | 3, 1 => none
    | _, _ => none

/-- Exact prediction model matching every non-missing observation of `witnessData`. -/
private def witnessModel : TimeSeriesModel 4 2 where
  predict _ r j :=
    match witnessData.value (r j) j with
    | some v => v
    | none => 0

/-- Strictly positive weight parameters `(k₁, k₂, b, c) = (1, 1, 1, 1)`. -/
private def witnessWeightParams : WeightParams where
  k₁ := 1
  k₂ := 1
  b := 1
  c := 1
  hk₁ := by norm_num
  hk₂ := by norm_num
  hb := by norm_num
  hc := by norm_num

private theorem witnessModel_satisfies (R : Finset (AlignedTuple 4 2)) :
    SatisfiesModelConstraint witnessData witnessModel 0 R := by
  rw [satisfiesModelConstraint_iff]
  have hzero : modelConsistency witnessData witnessModel R = 0 :=
    modelConsistency_eq_zero_of_exact witnessData witnessModel fun r _ j v hv ↦ by
      simp [witnessModel, hv]
  linarith

/-- **Joint intended-domain non-vacuity witness**: constructs a concrete incomplete time series
(`n = 4, m = 2`) with genuine missing values and missing timestamps, strictly positive weight
parameters, and an optimal alignment `R_opt` with `2 ≤ R_opt.card`, simultaneously satisfying all
hypotheses and conclusions of Problem 1 (`exactCompose_isOptimal`), Lemma 1
(`lemma_1_conflict_index_bound`), Proposition 1 (`proposition_1_weighted_set_packing_ratio`),
Proposition 2 (`proposition_2_greedy_ratio_theoretical`), and Proposition 3
(`proposition_3_expectation_ratio_theoretical`). -/
theorem witness_joint_headline_theorems :
    ∃ (D : IncompleteTimeSeries 4 2) (M : TimeSeriesModel 4 2) (wp : WeightParams)
      (θ δ : ℝ) (β : ℕ) (rc : List (AlignedTuple 4 2))
      (R_opt R_wsp : Finset (AlignedTuple 4 2)),
      (∃ i j, D.value i j = none) ∧
      (∃ i j, D.timestamp i j = none) ∧
      0 < wp.k₁ ∧ 0 < wp.k₂ ∧
      rc.toFinset = candidateSet D θ β ∧
      exactCompose D M wp θ δ β = some R_opt ∧
      IsOptimalAlignment D M wp θ δ β R_opt ∧
      2 ≤ R_opt.card ∧
      IsFeasibleAlignment D M θ δ β R_wsp ∧
      (3 : ℝ) / (2 * ((2 : ℕ) + 1 : ℝ)) ≤ totalWeight D wp R_wsp / totalWeight D wp R_opt ∧
      IsFeasibleAlignment D M θ δ β (greedyCompose (tupleWeight D wp) rc) ∧
      ((⌈(R_opt.card : ℝ) / (2 : ℝ)⌉₊ : ℝ) * theoreticalMinWeight wp 2 β) /
          ((R_opt.card : ℝ) * theoreticalMaxWeight wp 2) ≤
        totalWeight D wp (greedyCompose (tupleWeight D wp) rc) / totalWeight D wp R_opt ∧
      IsFeasibleAlignment D M θ δ β (expectationCompose (tupleWeight D wp) rc) ∧
      min ((((⌈(R_opt.card : ℝ) / (2 : ℝ)⌉₊ : ℝ) + 1) * theoreticalMinWeight wp 2 β) /
            ((R_opt.card : ℝ) * theoreticalMaxWeight wp 2))
          (((⌈(R_opt.card : ℝ) / (2 : ℝ)⌉₊ : ℝ) * theoreticalMinWeight wp 2 β) /
            (((R_opt.card : ℝ) - 1) * theoreticalMaxWeight wp 2 +
              theoreticalMinWeight wp 2 β)) ≤
        totalWeight D wp (expectationCompose (tupleWeight D wp) rc) / totalWeight D wp R_opt ∧
      (∀ (G : Finset (AlignedTuple 4 2)) (r : AlignedTuple 4 2),
        r ∈ candidateSet D θ β → (∃ g ∈ G, Conflicts r g) →
          ∀ i : Fin 2, (r i).1 ≤ cliqueMaxIndex G + β) := by
  classical
  let D := witnessData
  let M := witnessModel
  let wp := witnessWeightParams
  let θ : ℝ := 1
  let δ : ℝ := 0
  let β : ℕ := 1
  let r₀ : AlignedTuple 4 2 := mkTuple2 0 0
  let r₂ : AlignedTuple 4 2 := mkTuple2 2 2
  have hr₀_time : SatisfiesTimeConstraint D θ r₀ :=
    satisfiesTimeConstraint_mkTuple2_of_some D (by norm_num) (t₀ := 0) (t₁ := 0) rfl rfl
      (by norm_num)
  have hr₂_time : SatisfiesTimeConstraint D θ r₂ :=
    satisfiesTimeConstraint_mkTuple2_of_some D (by norm_num) (t₀ := 10) (t₁ := 10) rfl rfl
      (by norm_num)
  have hr₀_pos : SatisfiesPositionConstraint β r₀ := by
    rw [satisfiesPositionConstraint_mkTuple2_iff]; decide
  have hr₂_pos : SatisfiesPositionConstraint β r₂ := by
    rw [satisfiesPositionConstraint_mkTuple2_iff]; decide
  have hS_feas : IsFeasibleAlignment D M θ δ β {r₀, r₂} := by
    rw [isFeasibleAlignment_iff]
    refine ⟨?_, ?_, ?_, witnessModel_satisfies _⟩
    · rw [pairwiseNonConflicting_iff]
      intro a ha b hb hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hne
      · rw [conflicts_mkTuple2_iff]; decide
      · rw [conflicts_mkTuple2_iff]; decide
      · exact absurd rfl hne
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hr₀_time
      · exact hr₂_time
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hr₀_pos
      · exact hr₂_pos
  obtain ⟨R_opt, hexact, hopt⟩ := exactCompose_isOptimal D M wp θ δ β ⟨{r₀, r₂}, hS_feas⟩
  have hr₀_ne_r₂ : r₀ ≠ r₂ := mkTuple2_ne_of (Or.inl (by decide))
  have hWr₀ : tupleWeight D wp r₀ = 2 := by
    have hp : pairCount D r₀ = 1 :=
      pairCount_mkTuple2_of_some D (a := 0) (b := 0) (v₀ := 1) (v₁ := 2) rfl rfl
    have hd : positionDistance r₀ = 0 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]
    norm_num [wp, witnessWeightParams]
  have hWr₂ : tupleWeight D wp r₂ = 2 := by
    have hp : pairCount D r₂ = 1 :=
      pairCount_mkTuple2_of_some D (a := 2) (b := 2) (v₀ := 3) (v₁ := 4) rfl rfl
    have hd : positionDistance r₂ = 0 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]
    norm_num [wp, witnessWeightParams]
  have hS_wt : totalWeight D wp {r₀, r₂} = 4 := by
    rw [totalWeight_insert D wp (by simp [hr₀_ne_r₂]), totalWeight_eq_sum, Finset.sum_singleton,
      hWr₀, hWr₂]
    norm_num
  have hopt_wt : 4 ≤ totalWeight D wp R_opt := by
    linarith [hopt.weight_le hS_feas]
  have hwMax_eq : theoreticalMaxWeight wp 2 = 2 := by
    rw [theoreticalMaxWeight_eq_div]
    norm_num [wp, witnessWeightParams, Nat.choose]
  have hopt_ub : totalWeight D wp R_opt ≤ (R_opt.card : ℝ) * 2 := by
    rw [← hwMax_eq]
    exact totalWeight_le_card_mul D wp fun r _ ↦ tupleWeight_le_theoreticalMaxWeight D wp r
  have hcard_ge : 2 ≤ R_opt.card := by
    have hreal : (2 : ℝ) ≤ (R_opt.card : ℝ) := by linarith
    exact_mod_cast hreal
  have hopt_ne : R_opt.Nonempty := Finset.card_pos.1 (by omega)
  let rc : List (AlignedTuple 4 2) := (candidateSet D θ β).toList
  have hrc : rc.toFinset = candidateSet D θ β := Finset.toList_toFinset _
  obtain ⟨R_wsp, htrace⟩ := exists_bestImpResult (by omega : 1 ≤ 2)
    (R_c := candidateSet D θ β) (W := tupleWeight D wp) fun r _ ↦ tupleWeight_pos D wp r
  have hp1 := proposition_1_weighted_set_packing_ratio (by omega : 1 ≤ 2) D M wp θ δ β
    htrace (witnessModel_satisfies R_wsp) hopt hopt_ne
  have hp2 := proposition_2_greedy_ratio_theoretical (by omega : 1 ≤ 2) D M wp θ δ β
    hrc hopt hopt_ne (witnessModel_satisfies _)
  have hp3 := proposition_3_expectation_ratio_theoretical (by omega : 1 ≤ 2) D M wp θ δ β
    hrc hopt hopt_ne (witnessModel_satisfies _)
  refine ⟨D, M, wp, θ, δ, β, rc, R_opt, R_wsp,
    ⟨1, 0, rfl⟩, ⟨1, 1, rfl⟩, by norm_num [wp, witnessWeightParams],
    by norm_num [wp, witnessWeightParams], hrc, hexact, hopt, hcard_ge,
    hp1.1, hp1.2.1, hp2.1, hp2.2.1, hp3.1, hp3.2.1, ?_⟩
  intro G r hr hconf i
  exact lemma_1_conflict_index_bound ((mem_candidateSet_iff D θ β r).1 hr).2 hconf i

end JointNonVacuity

section BestImpWitnessAndCounterexample

/-- Concrete `n = 3, m = 2` incomplete time series used both to witness a genuine strict
2-claw swap in `BestImp` and to show that omitting free-tuple restoration breaks maximality. -/
private def clawData : IncompleteTimeSeries 3 2 where
  timestamp _ _ := some 0
  value i j :=
    match i.1, j.1 with
    | 0, 0 => some 1
    | 0, 1 => some 1
    | 1, 0 => some 1
    | 1, 1 => none
    | 2, 0 => none
    | 2, 1 => some 1
    | _, _ => none

/-- Positive weight parameters `(k₁, k₂, b, c) = (10, 1, 1, 10)` for the claw-swap witness. -/
private def clawWeightParams : WeightParams where
  k₁ := 10
  k₂ := 1
  b := 1
  c := 10
  hk₁ := by norm_num
  hk₂ := by norm_num
  hb := by norm_num
  hc := by norm_num

/-- **Nontrivial `BestImp` claw-swap witness & free-tuple counterexample (`main.tex:263-267`)**:
on a genuine incomplete time series `D : IncompleteTimeSeries 3 2` with positive `WeightParams`,
there exists a maximal packing `A = {x, y}` in a 5-tuple candidate set `R_c = {x, y, q₁, q₂, u}`
and a strictly weight-improving 2-claw `(x, Q)` with `Q = {q₁, q₂}` (`Q.card = 2`) such that:
1. replacing `clawNeighbors A Q = {x, y}` by `Q` strictly increases total weight and is a valid
   `BestImpStep` (in particular, witnessing non-degenerate `BestImpStep` swaps);
2. the resulting packing `A' = (A \ clawNeighbors A Q) ∪ Q = {q₁, q₂}` leaves `u ∈ R_c`
   completely unblocked (`¬ IsMaximalPacking R_c A'`), proving that free-tuple restoration is
   necessary to preserve maximality after claw replacements. -/
theorem counterexample_bestImp_nonmaximal_without_free_add :
    ∃ (D : IncompleteTimeSeries 3 2) (wp : WeightParams)
      (R_c A Q : Finset (AlignedTuple 3 2)) (x u : AlignedTuple 3 2),
      IsMaximalPacking R_c A ∧
      Q ⊆ R_c ∧
      Q.card = 2 ∧
      IsClaw R_c A x Q ∧
      (∑ a ∈ clawNeighbors A Q, tupleWeight D wp a) < ∑ q ∈ Q, tupleWeight D wp q ∧
      u ∈ R_c ∧
      let A' := (A \ clawNeighbors A Q) ∪ Q
      PairwiseNonConflicting A' ∧
      (∀ a ∈ A', ¬ Conflicts a u) ∧
      ¬ IsMaximalPacking R_c A' := by
  classical
  let D := clawData
  let wp := clawWeightParams
  let x : AlignedTuple 3 2 := mkTuple2 0 0
  let y : AlignedTuple 3 2 := mkTuple2 1 1
  let q₁ : AlignedTuple 3 2 := mkTuple2 0 2
  let q₂ : AlignedTuple 3 2 := mkTuple2 1 0
  let u : AlignedTuple 3 2 := mkTuple2 2 1
  let R_c : Finset (AlignedTuple 3 2) := {x, y, q₁, q₂, u}
  let A : Finset (AlignedTuple 3 2) := {x, y}
  let Q : Finset (AlignedTuple 3 2) := {q₁, q₂}
  have hxy : x ≠ y := mkTuple2_ne_of (Or.inl (by decide))
  have hq₁q₂ : q₁ ≠ q₂ := mkTuple2_ne_of (Or.inl (by decide))
  have hA_nc : PairwiseNonConflicting A := by
    rw [pairwiseNonConflicting_iff]
    intro a ha b hb hne
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · rw [conflicts_mkTuple2_iff]; decide
    · rw [conflicts_mkTuple2_iff]; decide
    · exact absurd rfl hne
  have hA_max : IsMaximalPacking R_c A := by
    rw [isMaximalPacking_iff]
    refine ⟨?_, hA_nc, ?_⟩
    · intro a ha
      simp only [A, R_c, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl <;> simp
    · intro r hr
      simp only [R_c, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨x, by simp [A], conflicts_refl (by omega) x⟩
      · exact ⟨y, by simp [A], conflicts_refl (by omega) y⟩
      · exact ⟨x, by simp [A], (conflicts_mkTuple2_iff 0 0 0 2).2 (Or.inl rfl)⟩
      · exact ⟨x, by simp [A], (conflicts_mkTuple2_iff 0 0 1 0).2 (Or.inr rfl)⟩
      · exact ⟨y, by simp [A], (conflicts_mkTuple2_iff 1 1 2 1).2 (Or.inr rfl)⟩
  have hQ_sub : Q ⊆ R_c := by
    intro q hq
    simp only [Q, R_c, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl <;> simp
  have hQ_nc : PairwiseNonConflicting Q := by
    rw [pairwiseNonConflicting_iff]
    intro a ha b hb hne
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · rw [conflicts_mkTuple2_iff]; decide
    · rw [conflicts_mkTuple2_iff]; decide
    · exact absurd rfl hne
  have hQ_disj : Disjoint A Q := by
    rw [Finset.disjoint_left]
    intro a ha hq
    simp only [A, Q, Finset.mem_insert, Finset.mem_singleton] at ha hq
    rcases ha with rfl | rfl <;> rcases hq with h | h
    · exact absurd (congrFun h 1) (by decide)
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 1) (by decide)
  have hclaw : IsClaw R_c A x Q := by
    rw [isClaw_iff]
    refine ⟨by simp [A], ?_, ⟨q₁, by simp [Q]⟩, hQ_nc, ?_⟩
    · intro q hq
      exact Finset.mem_sdiff.2 ⟨hQ_sub hq, fun hqA ↦ Finset.disjoint_left.1 hQ_disj hqA hq⟩
    · intro q hq
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact (conflicts_mkTuple2_iff 0 2 0 0).2 (Or.inl rfl)
      · exact (conflicts_mkTuple2_iff 1 0 0 0).2 (Or.inr rfl)
  have hN_eq : clawNeighbors A Q = A := by
    ext a
    rw [mem_clawNeighbors_iff]
    constructor
    · exact fun h ↦ h.1
    · intro ha
      refine ⟨ha, ?_⟩
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨q₁, by simp [Q], (conflicts_mkTuple2_iff 0 0 0 2).2 (Or.inl rfl)⟩
      · exact ⟨q₂, by simp [Q], (conflicts_mkTuple2_iff 1 1 1 0).2 (Or.inl rfl)⟩
  have hWx : tupleWeight D wp x = 11 / 10 := by
    have hp : pairCount D x = 1 :=
      pairCount_mkTuple2_of_some D (a := 0) (b := 0) (v₀ := 1) (v₁ := 1) rfl rfl
    have hd : positionDistance x = 0 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]
    norm_num [wp, clawWeightParams]
  have hWy : tupleWeight D wp y = 1 / 10 := by
    have hp : pairCount D y = 0 :=
      pairCount_mkTuple2_of_none_right D (a := 1) (b := 1) rfl
    have hd : positionDistance y = 0 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]
    norm_num [wp, clawWeightParams]
  have hWq₁ : tupleWeight D wp q₁ = 11 / 12 := by
    have hp : pairCount D q₁ = 1 :=
      pairCount_mkTuple2_of_some D (a := 0) (b := 2) (v₀ := 1) (v₁ := 1) rfl rfl
    have hd : positionDistance q₁ = 2 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]
    norm_num [wp, clawWeightParams]
  have hWq₂ : tupleWeight D wp q₂ = 1 := by
    have hp : pairCount D q₂ = 1 :=
      pairCount_mkTuple2_of_some D (a := 1) (b := 0) (v₀ := 1) (v₁ := 1) rfl rfl
    have hd : positionDistance q₂ = 1 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]
    norm_num [wp, clawWeightParams]
  have himp : (∑ a ∈ clawNeighbors A Q, tupleWeight D wp a) < ∑ q ∈ Q, tupleWeight D wp q := by
    rw [hN_eq]
    simp only [A, Q, Finset.sum_pair hxy, Finset.sum_pair hq₁q₂, hWx, hWy, hWq₁, hWq₂]
    norm_num
  have hA'_eq : (A \ clawNeighbors A Q) ∪ Q = Q := by
    rw [hN_eq, Finset.sdiff_self, Finset.empty_union]
  have hu_free : ∀ a ∈ Q, ¬ Conflicts a u := by
    intro a ha
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · rw [conflicts_mkTuple2_iff]; decide
    · rw [conflicts_mkTuple2_iff]; decide
  refine ⟨D, wp, R_c, A, Q, x, u, hA_max, hQ_sub, Finset.card_pair hq₁q₂, hclaw, himp,
    by simp [R_c], ?_, ?_, ?_⟩
  · rw [hA'_eq]; exact hQ_nc
  · rw [hA'_eq]; exact hu_free
  · rw [hA'_eq, isMaximalPacking_iff]
    rintro ⟨_, _, hcov⟩
    obtain ⟨a, haQ, hconf⟩ := hcov u (by simp [R_c])
    exact hu_free a haQ hconf

end BestImpWitnessAndCounterexample

section PropositionTwoSharpness

/-- Incomplete time series (`n = 3, m = 2`) implementing the Proposition 2 sharpness gadget
(`main.tex:749-751`): with `θ = 1, β = 1`, `candidateSet = {(0,1), (2,1), (0,0), (1,1)}`. -/
private def sharpData : IncompleteTimeSeries 3 2 where
  timestamp i j :=
    match i.1, j.1 with
    | 0, 0 => some 0
    | 1, 0 => some 2
    | 2, 0 => some 0
    | 0, 1 => some 0
    | 1, 1 => some 1
    | 2, 1 => some 4
    | _, _ => none
  value i j :=
    match i.1, j.1 with
    | 0, 0 => some 1
    | 0, 1 => some 1
    | 1, 0 => some 2
    | 1, 1 => some 2
    | 2, 0 => none
    | 2, 1 => none
    | _, _ => none

private def sharpModel : TimeSeriesModel 3 2 where
  predict _ r j :=
    match sharpData.value (r j) j with
    | some v => v
    | none => 0

private theorem sharpModel_satisfies (R : Finset (AlignedTuple 3 2)) :
    SatisfiesModelConstraint sharpData sharpModel 0 R := by
  rw [satisfiesModelConstraint_iff]
  have hzero : modelConsistency sharpData sharpModel R = 0 :=
    modelConsistency_eq_zero_of_exact sharpData sharpModel fun r _ j v hv ↦ by
      simp [sharpModel, hv]
  linarith

private theorem sharp_candidateSet_eq :
    candidateSet sharpData 1 1 =
      {mkTuple2 0 1, mkTuple2 2 1, mkTuple2 0 0, mkTuple2 1 1} := by
  ext r
  rw [mem_candidateSet_iff, fin2_tuple_eq_mkTuple2 r]
  generalize r 0 = a
  generalize r 1 = b
  fin_cases a <;> fin_cases b
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton]
  · constructor
    · intro _; exact Or.inr (Or.inr (Or.inl rfl))
    · intro _
      exact ⟨satisfiesTimeConstraint_mkTuple2_of_some sharpData (by norm_num)
          (t₀ := 0) (t₁ := 0) rfl rfl (by norm_num),
        (satisfiesPositionConstraint_mkTuple2_iff 1 _ _).2 (by decide)⟩
  · constructor
    · intro _; exact Or.inl rfl
    · intro _
      exact ⟨satisfiesTimeConstraint_mkTuple2_of_some sharpData (by norm_num)
          (t₀ := 0) (t₁ := 1) rfl rfl (by norm_num),
        (satisfiesPositionConstraint_mkTuple2_iff 1 _ _).2 (by decide)⟩
  · constructor
    · intro h
      exact absurd ((satisfiesPositionConstraint_mkTuple2_iff 1 _ _).1 h.2) (by decide)
    · rintro (h | h | h | h)
      · exact absurd (congrFun h 1) (by decide)
      · exact absurd (congrFun h 0) (by decide)
      · exact absurd (congrFun h 1) (by decide)
      · exact absurd (congrFun h 0) (by decide)
  · constructor
    · intro h
      have ht := (satisfiesTimeConstraint_iff _ _ _).1 h.1
      have hbad := ht.2 0 1 2 0 rfl rfl
      norm_num at hbad
    · rintro (h | h | h | h)
      · exact absurd (congrFun h 0) (by decide)
      · exact absurd (congrFun h 0) (by decide)
      · exact absurd (congrFun h 0) (by decide)
      · exact absurd (congrFun h 1) (by decide)
  · constructor
    · intro _; exact Or.inr (Or.inr (Or.inr rfl))
    · intro _
      exact ⟨satisfiesTimeConstraint_mkTuple2_of_some sharpData (by norm_num)
          (t₀ := 2) (t₁ := 1) rfl rfl (by norm_num),
        (satisfiesPositionConstraint_mkTuple2_iff 1 _ _).2 (by decide)⟩
  · constructor
    · intro h
      have ht := (satisfiesTimeConstraint_iff _ _ _).1 h.1
      have hbad := ht.2 0 1 2 4 rfl rfl
      norm_num at hbad
    · rintro (h | h | h | h)
      · exact absurd (congrFun h 0) (by decide)
      · exact absurd (congrFun h 0) (by decide)
      · exact absurd (congrFun h 0) (by decide)
      · exact absurd (congrFun h 1) (by decide)
  · constructor
    · intro h
      exact absurd ((satisfiesPositionConstraint_mkTuple2_iff 1 _ _).1 h.2) (by decide)
    · rintro (h | h | h | h)
      · exact absurd (congrFun h 0) (by decide)
      · exact absurd (congrFun h 1) (by decide)
      · exact absurd (congrFun h 0) (by decide)
      · exact absurd (congrFun h 0) (by decide)
  · constructor
    · intro _; exact Or.inr (Or.inl rfl)
    · intro _
      exact ⟨satisfiesTimeConstraint_mkTuple2_of_some sharpData (by norm_num)
          (t₀ := 0) (t₁ := 1) rfl rfl (by norm_num),
        (satisfiesPositionConstraint_mkTuple2_iff 1 _ _).2 (by decide)⟩
  · constructor
    · intro h
      have ht := (satisfiesTimeConstraint_iff _ _ _).1 h.1
      have hbad := ht.2 0 1 0 4 rfl rfl
      norm_num at hbad
    · rintro (h | h | h | h)
      · exact absurd (congrFun h 0) (by decide)
      · exact absurd (congrFun h 1) (by decide)
      · exact absurd (congrFun h 0) (by decide)
      · exact absurd (congrFun h 0) (by decide)

/-- **Exact sharpness of Proposition 2 (`main.tex:749-751`)**: on the `m = 2, N = 2` gadget of
`main.tex:749` with `wp = (0, 1, 1, 1)`, the maximal packing `{m₁}` achieves exact equality with
the theoretical Proposition 2 lower bound `(⌈N/m⌉ · W_min) / (N · W_max) = 1 / 4`. -/
theorem proposition_2_sharpness_exact :
    ∃ (D : IncompleteTimeSeries 3 2) (M : TimeSeriesModel 3 2) (wp : WeightParams)
      (θ δ : ℝ) (β : ℕ) (R_opt R_m : Finset (AlignedTuple 3 2)),
      IsOptimalAlignment D M wp θ δ β R_opt ∧
      R_opt.card = 2 ∧
      IsMaximalPacking (candidateSet D θ β) R_m ∧
      IsFeasibleAlignment D M θ δ β R_m ∧
      totalWeight D wp R_m / totalWeight D wp R_opt =
        ((⌈(R_opt.card : ℝ) / (2 : ℝ)⌉₊ : ℝ) * theoreticalMinWeight wp 2 β) /
          ((R_opt.card : ℝ) * theoreticalMaxWeight wp 2) := by
  let D := sharpData
  let M := sharpModel
  let wp : WeightParams := ⟨0, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let m₁ : AlignedTuple 3 2 := mkTuple2 0 1
  let s₁ : AlignedTuple 3 2 := mkTuple2 0 0
  let s₂ : AlignedTuple 3 2 := mkTuple2 1 1
  have hs₁s₂ : s₁ ≠ s₂ := mkTuple2_ne_of (Or.inl (by decide))
  have hWm₁ : tupleWeight D wp m₁ = 1 / 2 := by
    have hp : pairCount D m₁ = 1 :=
      pairCount_mkTuple2_of_some D (a := 0) (b := 1) (v₀ := 1) (v₁ := 2) rfl rfl
    have hd : positionDistance m₁ = 1 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]
    norm_num [wp]
  have hWs₁ : tupleWeight D wp s₁ = 1 := by
    have hp : pairCount D s₁ = 1 :=
      pairCount_mkTuple2_of_some D (a := 0) (b := 0) (v₀ := 1) (v₁ := 1) rfl rfl
    have hd : positionDistance s₁ = 0 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]
    norm_num [wp]
  have hWs₂ : tupleWeight D wp s₂ = 1 := by
    have hp : pairCount D s₂ = 1 :=
      pairCount_mkTuple2_of_some D (a := 1) (b := 1) (v₀ := 2) (v₁ := 2) rfl rfl
    have hd : positionDistance s₂ = 0 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]
    norm_num [wp]
  have hR_m_max : IsMaximalPacking (candidateSet D 1 1) {m₁} := by
    rw [isMaximalPacking_iff, sharp_candidateSet_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro r hr; simp only [Finset.mem_singleton] at hr; subst hr; simp [m₁]
    · rw [pairwiseNonConflicting_iff]
      intro a ha b hb hne
      simp only [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hne
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨m₁, Finset.mem_singleton_self _, conflicts_refl (by omega) _⟩
      · exact ⟨m₁, Finset.mem_singleton_self _, (conflicts_mkTuple2_iff 0 1 2 1).2 (Or.inr rfl)⟩
      · exact ⟨m₁, Finset.mem_singleton_self _, (conflicts_mkTuple2_iff 0 1 0 0).2 (Or.inl rfl)⟩
      · exact ⟨m₁, Finset.mem_singleton_self _, (conflicts_mkTuple2_iff 0 1 1 1).2 (Or.inr rfl)⟩
  have hR_m_feas : IsFeasibleAlignment D M 1 0 1 {m₁} := by
    rw [isFeasibleAlignment_iff]
    refine ⟨(isMaximalPacking_iff _ _).1 hR_m_max |>.2.1,
      fun r hr ↦ ((mem_candidateSet_iff D 1 1 r).1
        (((isMaximalPacking_iff _ _).1 hR_m_max).1 hr)).1,
      fun r hr ↦ ((mem_candidateSet_iff D 1 1 r).1
        (((isMaximalPacking_iff _ _).1 hR_m_max).1 hr)).2,
      sharpModel_satisfies _⟩
  have hR_opt_feas : IsFeasibleAlignment D M 1 0 1 {s₁, s₂} := by
    rw [isFeasibleAlignment_iff]
    have hsub : ({s₁, s₂} : Finset (AlignedTuple 3 2)) ⊆ candidateSet D 1 1 := by
      rw [sharp_candidateSet_eq]
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢
      rcases hr with rfl | rfl <;> simp [s₁, s₂]
    refine ⟨?_, fun r hr ↦ ((mem_candidateSet_iff D 1 1 r).1 (hsub hr)).1,
      fun r hr ↦ ((mem_candidateSet_iff D 1 1 r).1 (hsub hr)).2, sharpModel_satisfies _⟩
    rw [pairwiseNonConflicting_iff]
    intro a ha b hb hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · rw [conflicts_mkTuple2_iff]; decide
    · rw [conflicts_mkTuple2_iff]; decide
    · exact absurd rfl hne
  have hR_opt_wt : totalWeight D wp {s₁, s₂} = 2 := by
    rw [totalWeight_insert D wp (by simp [hs₁s₂]), totalWeight_eq_sum, Finset.sum_singleton,
      hWs₁, hWs₂]
    norm_num
  have hR_opt : IsOptimalAlignment D M wp 1 0 1 {s₁, s₂} := by
    rw [isOptimalAlignment_iff]
    refine ⟨hR_opt_feas, fun R hR ↦ ?_⟩
    have hcard : R.card ≤ 2 := by
      have h1 := card_le_mul_card_of_maximal_packing hR_m_max hR.subset_candidateSet
        hR.pairwiseNonConflicting
      simpa using h1
    have hwMax : theoreticalMaxWeight wp 2 = 1 := by
      rw [theoreticalMaxWeight_eq_div]; norm_num [wp, Nat.choose]
    have hle : totalWeight D wp R ≤ (R.card : ℝ) * 1 := by
      rw [← hwMax]
      exact totalWeight_le_card_mul D wp fun r _ ↦ tupleWeight_le_theoreticalMaxWeight D wp r
    have hcard_r : (R.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    linarith
  have hR_m_wt : totalWeight D wp {m₁} = 1 / 2 := by
    rw [totalWeight_eq_sum, Finset.sum_singleton, hWm₁]
  refine ⟨D, M, wp, 1, 0, 1, {s₁, s₂}, {m₁}, hR_opt, Finset.card_pair hs₁s₂,
    hR_m_max, hR_m_feas, ?_⟩
  rw [Finset.card_pair hs₁s₂, hR_m_wt, hR_opt_wt, theoreticalMinWeight_eq_div,
    theoreticalMaxWeight_eq_div]
  have hceil : ⌈((2 : ℕ) : ℝ) / (2 : ℝ)⌉₊ = 1 := by norm_num
  rw [hceil]
  norm_num [wp, Nat.choose]

/-- **Algorithmic sharpness of `greedyCompose` (`main.tex:749-751`)**: for every `ε > 0`, on the
`main.tex:749` gadget with `k₁ = ε > 0` (breaking ties strictly in favor of `m₁` over `m₂`),
`greedyCompose` itself outputs `{m₁}` and attains an approximation ratio within `ε` of the
theoretical Proposition 2 lower bound. -/
theorem proposition_2_sharpness_greedyCompose {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : IncompleteTimeSeries 3 2) (M : TimeSeriesModel 3 2) (wp : WeightParams)
      (θ δ : ℝ) (β : ℕ) (rc : List (AlignedTuple 3 2)) (R_opt : Finset (AlignedTuple 3 2)),
      rc.toFinset = candidateSet D θ β ∧
      IsOptimalAlignment D M wp θ δ β R_opt ∧
      R_opt.card = 2 ∧
      SatisfiesModelConstraint D M δ (greedyCompose (tupleWeight D wp) rc) ∧
      totalWeight D wp (greedyCompose (tupleWeight D wp) rc) / totalWeight D wp R_opt <
        ((⌈(R_opt.card : ℝ) / (2 : ℝ)⌉₊ : ℝ) * theoreticalMinWeight wp 2 β) /
          ((R_opt.card : ℝ) * theoreticalMaxWeight wp 2) + ε := by
  let D := sharpData
  let M := sharpModel
  let wp : WeightParams := ⟨ε, 1, 1, 1, le_of_lt hε, by norm_num, by norm_num, by norm_num⟩
  let m₁ : AlignedTuple 3 2 := mkTuple2 0 1
  let m₂ : AlignedTuple 3 2 := mkTuple2 2 1
  let s₁ : AlignedTuple 3 2 := mkTuple2 0 0
  let s₂ : AlignedTuple 3 2 := mkTuple2 1 1
  let rc : List (AlignedTuple 3 2) := [m₁, m₂, s₁, s₂]
  have hs₁s₂ : s₁ ≠ s₂ := mkTuple2_ne_of (Or.inl (by decide))
  have hrc : rc.toFinset = candidateSet D 1 1 := by
    rw [sharp_candidateSet_eq]
    simp [rc, m₁, m₂, s₁, s₂]
  have hWm₁ : tupleWeight D wp m₁ = (ε + 1) / 2 := by
    have hp : pairCount D m₁ = 1 :=
      pairCount_mkTuple2_of_some D (a := 0) (b := 1) (v₀ := 1) (v₁ := 2) rfl rfl
    have hd : positionDistance m₁ = 1 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]
    norm_num [wp]
  have hWm₂ : tupleWeight D wp m₂ = 1 / 2 := by
    have hp : pairCount D m₂ = 0 :=
      pairCount_mkTuple2_of_none_left D (a := 2) (b := 1) rfl
    have hd : positionDistance m₂ = 1 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]
    norm_num [wp]
  have hWs₁ : tupleWeight D wp s₁ = ε + 1 := by
    have hp : pairCount D s₁ = 1 :=
      pairCount_mkTuple2_of_some D (a := 0) (b := 0) (v₀ := 1) (v₁ := 1) rfl rfl
    have hd : positionDistance s₁ = 0 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]
    norm_num [wp]
  have hWs₂ : tupleWeight D wp s₂ = ε + 1 := by
    have hp : pairCount D s₂ = 1 :=
      pairCount_mkTuple2_of_some D (a := 1) (b := 1) (v₀ := 2) (v₁ := 2) rfl rfl
    have hd : positionDistance s₂ = 0 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]
    norm_num [wp]
  have hclique : takeClique [m₁] [m₂, s₁, s₂] = ([m₂, m₁], [s₁, s₂]) := by
    rw [takeClique_cons_of_forall [m₁] m₂ [s₁, s₂] (by
      intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact (conflicts_mkTuple2_iff 0 1 2 1).2 (Or.inr rfl))]
    exact takeClique_cons_of_not_forall [m₂, m₁] s₁ [s₂] (by
      intro h
      have := h m₂ (by simp)
      rw [conflicts_mkTuple2_iff] at this
      exact absurd this (by decide))
  have hgreedy : greedyCompose (tupleWeight D wp) rc = {m₁} := by
    have hstep := greedyCompose_cons_of_unique_max (tupleWeight D wp) m₁ [m₂, s₁, s₂] (gStar := m₁)
      (by rw [hclique]; simp)
      (by
        rw [hclique]
        intro g hg hne
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · rw [hWm₂, hWm₁]; linarith
        · exact absurd rfl hne)
    rw [hclique] at hstep
    rw [hstep]
    exact greedyComposeAux_eq_self_of_all_conflict (tupleWeight D wp) {m₁} [s₁, s₂] (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨m₁, Finset.mem_singleton_self _, (conflicts_mkTuple2_iff 0 0 0 1).2 (Or.inl rfl)⟩
      · exact ⟨m₁, Finset.mem_singleton_self _, (conflicts_mkTuple2_iff 1 1 0 1).2 (Or.inr rfl)⟩)
  have hR_m_max : IsMaximalPacking (candidateSet D 1 1) {m₁} := by
    rw [← hgreedy, ← hrc]
    exact greedyCompose_isMaximalPacking (by omega) (tupleWeight D wp) rc
  have hR_opt_feas : IsFeasibleAlignment D M 1 0 1 {s₁, s₂} := by
    rw [isFeasibleAlignment_iff]
    have hsub : ({s₁, s₂} : Finset (AlignedTuple 3 2)) ⊆ candidateSet D 1 1 := by
      rw [sharp_candidateSet_eq]
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢
      rcases hr with rfl | rfl <;> simp [s₁, s₂]
    refine ⟨?_, fun r hr ↦ ((mem_candidateSet_iff D 1 1 r).1 (hsub hr)).1,
      fun r hr ↦ ((mem_candidateSet_iff D 1 1 r).1 (hsub hr)).2, sharpModel_satisfies _⟩
    rw [pairwiseNonConflicting_iff]
    intro a ha b hb hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · rw [conflicts_mkTuple2_iff]; decide
    · rw [conflicts_mkTuple2_iff]; decide
    · exact absurd rfl hne
  have hR_opt_wt : totalWeight D wp {s₁, s₂} = 2 * (ε + 1) := by
    rw [totalWeight_insert D wp (by simp [hs₁s₂]), totalWeight_eq_sum, Finset.sum_singleton,
      hWs₁, hWs₂]
    ring
  have hR_opt : IsOptimalAlignment D M wp 1 0 1 {s₁, s₂} := by
    rw [isOptimalAlignment_iff]
    refine ⟨hR_opt_feas, fun R hR ↦ ?_⟩
    have hcard : R.card ≤ 2 := by
      have h1 := card_le_mul_card_of_maximal_packing hR_m_max hR.subset_candidateSet
        hR.pairwiseNonConflicting
      simpa using h1
    have hwMax : theoreticalMaxWeight wp 2 = ε + 1 := by
      rw [theoreticalMaxWeight_eq_div]; norm_num [wp, Nat.choose]
    have hle : totalWeight D wp R ≤ (R.card : ℝ) * (ε + 1) := by
      rw [← hwMax]
      exact totalWeight_le_card_mul D wp fun r _ ↦ tupleWeight_le_theoreticalMaxWeight D wp r
    have hcard_r : (R.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    nlinarith
  refine ⟨D, M, wp, 1, 0, 1, rc, {s₁, s₂}, hrc, hR_opt, Finset.card_pair hs₁s₂,
    sharpModel_satisfies _, ?_⟩
  rw [hgreedy, Finset.card_pair hs₁s₂, totalWeight_eq_sum, Finset.sum_singleton, hWm₁, hR_opt_wt,
    theoreticalMinWeight_eq_div, theoreticalMaxWeight_eq_div]
  have hceil : ⌈((2 : ℕ) : ℝ) / (2 : ℝ)⌉₊ = 1 := by norm_num
  rw [hceil]
  have hε1 : 0 < ε + 1 := by linarith
  have hrat : ((ε + 1) / 2) / (2 * (ε + 1)) = 1 / 4 := by
    field_simp
    ring
  have hrhs :
      ((1 : ℕ) : ℝ) * (wp.b / (wp.k₂ * ((Nat.choose 2 2 * 1 : ℕ) : ℝ) + wp.c)) /
        (((2 : ℕ) : ℝ) * ((wp.k₁ * ((Nat.choose 2 2 : ℕ) : ℝ) + wp.b) / wp.c)) =
        1 / (4 * (ε + 1)) := by
    dsimp only [wp]
    norm_num [Nat.choose]
    field_simp
    ring
  rw [hrat, hrhs]
  have hdiff : 1 / 4 - 1 / (4 * (ε + 1)) = ε / (4 * (ε + 1)) := by
    field_simp
    ring
  have hlt : ε / (4 * (ε + 1)) < ε := by
    rw [div_lt_iff₀ (by linarith : 0 < 4 * (ε + 1))]
    nlinarith
  linarith

end PropositionTwoSharpness

section FormalizationNoteCounterexamples

/-- **Model-constraint post-filtering counterexample (`main.tex:267, 284, 305, 328`)**: on a
concrete `n = 2, m = 2` dataset with `θ = 0, β = 0, δ = 0`, `{(0, 0)}` is a feasible (and optimal)
alignment, yet every maximal packing `R_m` in `candidateSet D 0 0` contains `(1, 1)` where `M`
incurs nonzero error, so `¬ SatisfiesModelConstraint D M 0 R_m` and
`¬ IsFeasibleAlignment D M 0 0 0 R_m`. -/
theorem counterexample_model_constraint_postfilter :
    ∃ (D : IncompleteTimeSeries 2 2) (M : TimeSeriesModel 2 2) (θ δ : ℝ) (β : ℕ)
      (R_feas : Finset (AlignedTuple 2 2)),
      R_feas.Nonempty ∧
      IsFeasibleAlignment D M θ δ β R_feas ∧
      ∀ R_m : Finset (AlignedTuple 2 2),
        IsMaximalPacking (candidateSet D θ β) R_m →
          ¬ SatisfiesModelConstraint D M δ R_m ∧ ¬ IsFeasibleAlignment D M θ δ β R_m := by
  let D : IncompleteTimeSeries 2 2 :=
    { timestamp := fun i _ ↦ some (i.1 : ℝ)
      value := fun i _ ↦ some (i.1 : ℝ) }
  let M : TimeSeriesModel 2 2 := { predict := fun _ _ _ ↦ 0 }
  let r₀ : AlignedTuple 2 2 := mkTuple2 0 0
  let r₁ : AlignedTuple 2 2 := mkTuple2 1 1
  have hr₀_cand : r₀ ∈ candidateSet D 0 0 := by
    rw [mem_candidateSet_iff]
    exact ⟨satisfiesTimeConstraint_mkTuple2_of_some D (le_refl 0)
        (t₀ := 0) (t₁ := 0) (by simp [D]) (by simp [D]) (by norm_num),
      (satisfiesPositionConstraint_mkTuple2_iff 0 _ _).2 (by decide)⟩
  have hr₁_cand : r₁ ∈ candidateSet D 0 0 := by
    rw [mem_candidateSet_iff]
    exact ⟨satisfiesTimeConstraint_mkTuple2_of_some D (le_refl 0)
        (t₀ := 1) (t₁ := 1) (by simp [D]) (by simp [D]) (by norm_num),
      (satisfiesPositionConstraint_mkTuple2_iff 0 _ _).2 (by decide)⟩
  have hcand_eq : candidateSet D 0 0 = {r₀, r₁} := by
    ext r
    rw [mem_candidateSet_iff, fin2_tuple_eq_mkTuple2 r]
    generalize r 0 = a
    generalize r 1 = b
    fin_cases a <;> fin_cases b
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ (mem_candidateSet_iff D 0 0 r₀).1 hr₀_cand⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        exact absurd ((satisfiesPositionConstraint_mkTuple2_iff 0 _ _).1 h.2) (by decide)
      · rintro (h | h)
        · exact absurd (congrFun h 1) (by decide)
        · exact absurd (congrFun h 0) (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        exact absurd ((satisfiesPositionConstraint_mkTuple2_iff 0 _ _).1 h.2) (by decide)
      · rintro (h | h)
        · exact absurd (congrFun h 0) (by decide)
        · exact absurd (congrFun h 1) (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ (mem_candidateSet_iff D 0 0 r₁).1 hr₁_cand⟩
  have hr₀_feas : IsFeasibleAlignment D M 0 0 0 {r₀} := by
    rw [isFeasibleAlignment_iff]
    refine ⟨?_, fun r hr ↦ by
        simp only [Finset.mem_singleton] at hr; subst hr
        exact ((mem_candidateSet_iff D 0 0 r₀).1 hr₀_cand).1,
      fun r hr ↦ by
        simp only [Finset.mem_singleton] at hr; subst hr
        exact ((mem_candidateSet_iff D 0 0 r₀).1 hr₀_cand).2,
      ?_⟩
    · rw [pairwiseNonConflicting_iff]
      intro a ha b hb hne
      simp only [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hne
    · rw [satisfiesModelConstraint_iff]
      have hz : modelConsistency D M {r₀} = 0 :=
        modelConsistency_eq_zero_of_exact D M fun r hr j v hv ↦ by
          simp only [Finset.mem_singleton] at hr; subst hr
          fin_cases j <;> simp [D, M, r₀, mkTuple2] at hv ⊢ <;> linarith
      linarith
  refine ⟨D, M, 0, 0, 0, {r₀}, ⟨r₀, Finset.mem_singleton_self _⟩, hr₀_feas, fun R_m hmax ↦ ?_⟩
  obtain ⟨hsub, _, hcov⟩ := (isMaximalPacking_iff _ _).1 hmax
  obtain ⟨x, hxRm, hconf⟩ := hcov r₁ hr₁_cand
  have hx_eq : x = r₁ := by
    have hx_c := hsub hxRm
    rw [hcand_eq, Finset.mem_insert, Finset.mem_singleton] at hx_c
    rcases hx_c with rfl | rfl
    · rw [conflicts_mkTuple2_iff] at hconf
      exact absurd hconf (by decide)
    · rfl
  subst hx_eq
  have hpos : 0 < modelConsistency D M R_m :=
    modelConsistency_pos_of_entry_error (by omega) D M hxRm (j := 0) (v := 1)
      (v₁ := 0) (v₂ := 1) (i₁ := 0) (i₂ := 1)
      (by simp [D, r₁, mkTuple2]) (by simp [M]) (by simp [D]) (by simp [D]) (by norm_num)
  have hnot_mod : ¬ SatisfiesModelConstraint D M 0 R_m := by
    rw [satisfiesModelConstraint_iff]
    linarith
  exact ⟨hnot_mod, fun hf ↦ hnot_mod hf.modelConstraint⟩

/-- **Algorithm 1 self-conflict counterexample (`main.tex:230, 240`)**: because `Conflicts` is
reflexive whenever `1 ≤ m`, running the inner conflict loop of Algorithm 1 from `j = i` instead
of `j = i + 1` flags a self-conflict on every nonempty candidate subset `S`. -/
theorem counterexample_literal_alg1_self_conflict {n m : ℕ} (hm : 1 ≤ m)
    {S : Finset (AlignedTuple n m)} (hS : S.Nonempty) :
    ∃ r ∈ S, Conflicts r r :=
  let ⟨r, hr⟩ := hS
  ⟨r, hr, conflicts_refl hm r⟩

/-- Literal loop of Algorithm 2 (`main.tex:294-304`) without flushing the final clique `G` after
the loop exits. -/
@[nolint defsWithUnderscore]
noncomputable def literalAlg2Loop {n m : ℕ} (W : AlignedTuple n m → ℝ)
    (R_m : Finset (AlignedTuple n m)) (G : List (AlignedTuple n m)) :
    List (AlignedTuple n m) → Finset (AlignedTuple n m)
  | [] => R_m
  | r :: rest =>
    if ∀ x ∈ R_m, ¬ Conflicts r x then
      if ∀ g ∈ G, Conflicts g r then
        literalAlg2Loop W R_m (r :: G) rest
      else
        match hG : G with
        | [] => literalAlg2Loop W R_m [] rest
        | g₀ :: gs =>
          let gStar :=
            (Finset.exists_max_image (g₀ :: gs).toFinset W ⟨g₀, by simp⟩).choose
          literalAlg2Loop W (insert gStar R_m) [] rest
    else
      literalAlg2Loop W R_m G rest

/-- **Algorithm 2 unflushed-clique counterexample (`main.tex:294-304`)**: on any singleton candidate
list `[r₀]`, the literal Algorithm 2 loop leaves `r₀` buffered in `G` and returns `∅`, which is
neither maximal nor satisfies any positive lower bound in Proposition 2. -/
theorem counterexample_literal_alg2_unflushed {n m : ℕ}
    (W : AlignedTuple n m → ℝ) (r₀ : AlignedTuple n m) :
    literalAlg2Loop W ∅ [] [r₀] = ∅ ∧ ¬ IsMaximalPacking {r₀} (literalAlg2Loop W ∅ [] [r₀]) := by
  have heq : literalAlg2Loop W ∅ [] [r₀] = ∅ := by
    simp [literalAlg2Loop]
  refine ⟨heq, ?_⟩
  rw [heq, isMaximalPacking_iff]
  rintro ⟨_, _, hcov⟩
  obtain ⟨x, hx, _⟩ := hcov r₀ (Finset.mem_singleton_self r₀)
  exact Finset.notMem_empty x hx

/-- **Expectation infeasible-future counterexample (`main.tex:321, 323`)**: on a concrete `n = 4`,
`m = 2`, `β = 1` instance with optimal alignment `R_opt = {(0,0), (1,1), (2,2)}` (`N = 3`,
`W = 1/2` each) and `r₁ = (1,0)`, `e₂ = (2,3)`, `z = (1,2)` (`W = 1/3` each), once `r₁` is
selected in Round 1, tuple `z` conflicts with `r₁` and is infeasible. Including `z` in the
unfiltered future score `expectationScoreFull` makes `e₂` beat `s₃ = (2,2)` (`2/3 > 1/2`),
yielding packing `{r₁, e₂}` whose ratio `4/9` strictly violates Proposition 3's lower bound
`min(2/3, 1/2) = 1/2`. -/
theorem counterexample_expectation_infeasible_future :
    ∃ (D : IncompleteTimeSeries 4 2) (wp : WeightParams)
      (r₁ e₂ s₃ z : AlignedTuple 4 2) (R_opt R_unfilt : Finset (AlignedTuple 4 2)),
      let W := tupleWeight D wp
      let wMin := theoreticalMinWeight wp 2 1
      let wMax := theoreticalMaxWeight wp 2
      R_opt.card = 3 ∧
      PairwiseNonConflicting R_opt ∧
      PairwiseNonConflicting R_unfilt ∧
      Conflicts z r₁ ∧
      Conflicts e₂ s₃ ∧
      ¬ Conflicts e₂ r₁ ∧
      ¬ Conflicts s₃ r₁ ∧
      expectationScoreFull W [z] s₃ < expectationScoreFull W [z] e₂ ∧
      expectationScore W [e₂, s₃] [] e₂ < expectationScore W [e₂, s₃] [] s₃ ∧
      R_unfilt = {r₁, e₂} ∧
      totalWeight D wp R_unfilt / totalWeight D wp R_opt <
        min ((((⌈(R_opt.card : ℝ) / (2 : ℝ)⌉₊ : ℝ) + 1) * wMin) /
              ((R_opt.card : ℝ) * wMax))
            (((⌈(R_opt.card : ℝ) / (2 : ℝ)⌉₊ : ℝ) * wMin) /
              (((R_opt.card : ℝ) - 1) * wMax + wMin)) := by
  let D : IncompleteTimeSeries 4 2 :=
    { timestamp := fun _ _ ↦ some 0
      value := fun _ _ ↦ some 1 }
  let wp : WeightParams := ⟨0, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let s₁ : AlignedTuple 4 2 := mkTuple2 0 0
  let s₂ : AlignedTuple 4 2 := mkTuple2 1 1
  let s₃ : AlignedTuple 4 2 := mkTuple2 2 2
  let r₁ : AlignedTuple 4 2 := mkTuple2 1 0
  let e₂ : AlignedTuple 4 2 := mkTuple2 2 3
  let z : AlignedTuple 4 2 := mkTuple2 1 2
  let R_opt : Finset (AlignedTuple 4 2) := {s₁, s₂, s₃}
  let R_unfilt : Finset (AlignedTuple 4 2) := {r₁, e₂}
  have hs₁s₂ : s₁ ≠ s₂ := mkTuple2_ne_of (Or.inl (by decide))
  have hs₁s₃ : s₁ ≠ s₃ := mkTuple2_ne_of (Or.inl (by decide))
  have hs₂s₃ : s₂ ≠ s₃ := mkTuple2_ne_of (Or.inl (by decide))
  have hr₁e₂ : r₁ ≠ e₂ := mkTuple2_ne_of (Or.inl (by decide))
  have hWs₁ : tupleWeight D wp s₁ = 1 / 2 := by
    have hp : pairCount D s₁ = 1 :=
      pairCount_mkTuple2_of_some D (a := 0) (b := 0) (v₀ := 1) (v₁ := 1) rfl rfl
    have hd : positionDistance s₁ = 0 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]; norm_num [wp]
  have hWs₂ : tupleWeight D wp s₂ = 1 / 2 := by
    have hp : pairCount D s₂ = 1 :=
      pairCount_mkTuple2_of_some D (a := 1) (b := 1) (v₀ := 1) (v₁ := 1) rfl rfl
    have hd : positionDistance s₂ = 0 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]; norm_num [wp]
  have hWs₃ : tupleWeight D wp s₃ = 1 / 2 := by
    have hp : pairCount D s₃ = 1 :=
      pairCount_mkTuple2_of_some D (a := 2) (b := 2) (v₀ := 1) (v₁ := 1) rfl rfl
    have hd : positionDistance s₃ = 0 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]; norm_num [wp]
  have hWr₁ : tupleWeight D wp r₁ = 1 / 3 := by
    have hp : pairCount D r₁ = 1 :=
      pairCount_mkTuple2_of_some D (a := 1) (b := 0) (v₀ := 1) (v₁ := 1) rfl rfl
    have hd : positionDistance r₁ = 1 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]; norm_num [wp]
  have hWe₂ : tupleWeight D wp e₂ = 1 / 3 := by
    have hp : pairCount D e₂ = 1 :=
      pairCount_mkTuple2_of_some D (a := 2) (b := 3) (v₀ := 1) (v₁ := 1) rfl rfl
    have hd : positionDistance e₂ = 1 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]; norm_num [wp]
  have hWz : tupleWeight D wp z = 1 / 3 := by
    have hp : pairCount D z = 1 :=
      pairCount_mkTuple2_of_some D (a := 1) (b := 2) (v₀ := 1) (v₁ := 1) rfl rfl
    have hd : positionDistance z = 1 := by rw [positionDistance_mkTuple2]; rfl
    rw [tupleWeight_eq_div_of_eq D wp hp hd]; norm_num [wp]
  have hopt_card : R_opt.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hs₁s₂, hs₁s₃]), Finset.card_pair hs₂s₃]
  have hopt_nc : PairwiseNonConflicting R_opt := by
    rw [pairwiseNonConflicting_iff]
    intro a ha b hb hne
    simp only [R_opt, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [conflicts_mkTuple2_iff]; decide
    · rw [conflicts_mkTuple2_iff]; decide
    · rw [conflicts_mkTuple2_iff]; decide
    · exact absurd rfl hne
    · rw [conflicts_mkTuple2_iff]; decide
    · rw [conflicts_mkTuple2_iff]; decide
    · rw [conflicts_mkTuple2_iff]; decide
    · exact absurd rfl hne
  have hunfilt_nc : PairwiseNonConflicting R_unfilt := by
    rw [pairwiseNonConflicting_iff]
    intro a ha b hb hne
    simp only [R_unfilt, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · rw [conflicts_mkTuple2_iff]; decide
    · rw [conflicts_mkTuple2_iff]; decide
    · exact absurd rfl hne
  have hfull_s₃ : expectationScoreFull (tupleWeight D wp) [z] s₃ = 1 / 2 := by
    have hc : Conflicts z s₃ := (conflicts_mkTuple2_iff 1 2 2 2).2 (Or.inr rfl)
    rw [expectationScoreFull_singleton_of_conflicts _ hc, hWs₃]
  have hfull_e₂ : expectationScoreFull (tupleWeight D wp) [z] e₂ = 2 / 3 := by
    have hnc : ¬ Conflicts z e₂ := by rw [conflicts_mkTuple2_iff]; decide
    rw [expectationScoreFull_singleton_of_not_conflicts _ hnc, hWe₂, hWz]
    norm_num
  have hpruned_e₂ : expectationScore (tupleWeight D wp) [e₂, s₃] [] e₂ = 1 / 3 := by
    rw [expectationScore_nil, hWe₂]
  have hpruned_s₃ : expectationScore (tupleWeight D wp) [e₂, s₃] [] s₃ = 1 / 2 := by
    rw [expectationScore_nil, hWs₃]
  have hWO : totalWeight D wp R_opt = 3 / 2 := by
    rw [totalWeight_insert D wp (by simp [hs₁s₂, hs₁s₃]),
      totalWeight_insert D wp (by simp [hs₂s₃]), totalWeight_eq_sum, Finset.sum_singleton,
      hWs₁, hWs₂, hWs₃]
    norm_num
  have hWU : totalWeight D wp R_unfilt = 2 / 3 := by
    rw [totalWeight_insert D wp (by simp [hr₁e₂]), totalWeight_eq_sum, Finset.sum_singleton,
      hWr₁, hWe₂]
    norm_num
  refine ⟨D, wp, r₁, e₂, s₃, z, R_opt, R_unfilt, hopt_card, hopt_nc, hunfilt_nc,
    (conflicts_mkTuple2_iff 1 2 1 0).2 (Or.inl rfl),
    (conflicts_mkTuple2_iff 2 3 2 2).2 (Or.inl rfl),
    by rw [conflicts_mkTuple2_iff]; decide,
    by rw [conflicts_mkTuple2_iff]; decide,
    by rw [hfull_s₃, hfull_e₂]; norm_num,
    by rw [hpruned_e₂, hpruned_s₃]; norm_num,
    rfl, ?_⟩
  rw [hWU, hWO, hopt_card, theoreticalMinWeight_eq_div, theoreticalMaxWeight_eq_div]
  have hceil : ⌈((3 : ℕ) : ℝ) / (2 : ℝ)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  rw [hceil]
  norm_num [wp, Nat.choose]

end FormalizationNoteCounterexamples

end Papers.arxiv_2512_18238

end
