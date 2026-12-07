module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Bammert, Annalisa Cimatti, Orestis
   Alpos, Giuliano Losa, Christian Cachin, "Monotone Erasure Codes", arXiv:2605.22426 (v1),
   https://arxiv.org/abs/2605.22426v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2605_22426.PartitionedAccess

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Recursive Gate LP Decomposition and Threshold-Bin Optimality

This module formalizes the recursive `(LPP)` decomposition and threshold-bin linear-programming
lemmas (Section 7.3, Lemmas 9 and 10) of Vivien Bammert, Annalisa Cimatti, Orestis Alpos,
Giuliano Losa, and Christian Cachin, *"Monotone Erasure Codes"*, `arXiv:2605.22426v1`, under
standard Lean axioms. Algorithm 2 (`FA`), Example 5, and Theorem 11 are formalized in
`Papers.arxiv_2605_22426.OptimalPartitionedCode`.

## Main declarations

* `Papers.arxiv_2605_22426.IsThresholdBinFeasible`,
  `Papers.arxiv_2605_22426.IsThresholdBinOptimal`: recursive threshold-bin LP `P(c)` for a
  threshold-`t` gate over `r` child subtrees.
* `Papers.arxiv_2605_22426.lemma9_subproblem_optimal_of_pos`,
  `Papers.arxiv_2605_22426.lemma9_optimal_iff_reduced`,
  `Papers.arxiv_2605_22426.lemma9_zero_weight_counterexample`: exact recursive `(LPP)`
  decomposition at a partitioned gate, positive-weight subproblem optimality, unconditional
  reduction from `(P)` to `(P*)`, and zero-weight boundary counterexample on `example4Tree`.
* `Papers.arxiv_2605_22426.binsCutoff`, `Papers.arxiv_2605_22426.binsOptVec`,
  `Papers.arxiv_2605_22426.isThresholdBinOptimal_binsOptVec`: explicit cutoff index `s*`,
  monotonicity of the cutoff test, and closed-form optimal solution of `P(c)` via rearrangement
  and Abel summation.

## Source correspondence

* Section 7.3 (`\label{sec:fragments_distribution_analysis}`, lines 1488–1584), Lemma 9:
  `IsThresholdBinFeasible`, `IsThresholdBinOptimal`,
  `IsJointGateFeasible`, `IsJointGateOptimal`, `isLppFeasible_combine`, `decompose_lpp_gate`,
  `lemma9_subproblem_optimal_of_pos`, `lemma9_optimal_iff_reduced`,
  `lemma9_zero_weight_counterexample`.
* Section 7.3, Lemma 10 (`\label{lemma:bins}`, lines 1585–1628): `prefixSumFin`, `binsCutoff`,
  `binsCutoff_prop_mono`, `binsOptVec`, `isThresholdBinOptimal_binsOptVec_real`,
  `isThresholdBinOptimal_binsOptVec`.

## Formalization Notes

See `README.md#formalization-notes` for the zero-weight boundary hypothesis `0 < γ i` in
Lemma 9 (`lemma9_zero_weight_counterexample`).
-/

public section

namespace Papers.arxiv_2605_22426

/-! ### Section 7.3: Threshold-bin LP `P(c)` and recursive `(LPP)` decomposition (Lemma 9) -/

/-- Feasibility of `γ : Fin r → K` for the threshold-bin linear program at threshold `t`:
every `t`-element subset `J ⊆ Fin r` has total weight at least `1`, and `γ ≥ 0`. -/
@[expose] def IsThresholdBinFeasible {K : Type*} [AddCommMonoid K] [One K] [LE K]
    (t r : ℕ) (γ : Fin r → K) : Prop :=
  (∀ J : Finset (Fin r), J.card = t → 1 ≤ ∑ j ∈ J, γ j) ∧ ∀ i : Fin r, 0 ≤ γ i

/-- Unfolded propositional definition of `IsThresholdBinFeasible`. -/
theorem isThresholdBinFeasible_def {K : Type*} [AddCommMonoid K] [One K] [LE K]
    (t r : ℕ) (γ : Fin r → K) :
    IsThresholdBinFeasible t r γ =
      ((∀ J : Finset (Fin r), J.card = t → 1 ≤ ∑ j ∈ J, γ j) ∧ ∀ i : Fin r, 0 ≤ γ i) := rfl

/-- Characterization of `IsThresholdBinFeasible` by subset-sum lower bounds and nonnegativity. -/
@[simp] theorem isThresholdBinFeasible_iff {K : Type*} [AddCommMonoid K] [One K] [LE K]
    {t r : ℕ} {γ : Fin r → K} :
    IsThresholdBinFeasible t r γ ↔
      (∀ J : Finset (Fin r), J.card = t → 1 ≤ ∑ j ∈ J, γ j) ∧ ∀ i : Fin r, 0 ≤ γ i := Iff.rfl

/-- Every coordinate of a threshold-bin feasible vector is nonnegative. -/
theorem IsThresholdBinFeasible.nonneg {K : Type*} [AddCommMonoid K] [One K] [LE K]
    {t r : ℕ} {γ : Fin r → K} (h : IsThresholdBinFeasible t r γ) (i : Fin r) : 0 ≤ γ i := h.2 i

/-- Every `t`-element subset sums to at least `1` under a threshold-bin feasible vector. -/
theorem IsThresholdBinFeasible.one_le_sum {K : Type*} [AddCommMonoid K] [One K] [LE K]
    {t r : ℕ} {γ : Fin r → K} (h : IsThresholdBinFeasible t r γ)
    {J : Finset (Fin r)} (hJc : J.card = t) : 1 ≤ ∑ j ∈ J, γ j := h.1 J hJc

/-- Optimality of `γ : Fin r → K` for the threshold-bin linear program with cost vector `c`
(`min ∑ i, γ i * c i` subject to `IsThresholdBinFeasible t r γ`). -/
@[expose] def IsThresholdBinOptimal {K : Type*} [CommSemiring K] [LE K]
    (t r : ℕ) (c γ : Fin r → K) : Prop :=
  IsThresholdBinFeasible t r γ ∧
    ∀ γ' : Fin r → K, IsThresholdBinFeasible t r γ' →
      ∑ i : Fin r, γ i * c i ≤ ∑ i : Fin r, γ' i * c i

/-- Unfolded propositional definition of `IsThresholdBinOptimal`. -/
theorem isThresholdBinOptimal_def {K : Type*} [CommSemiring K] [LE K]
    (t r : ℕ) (c γ : Fin r → K) :
    IsThresholdBinOptimal t r c γ = (IsThresholdBinFeasible t r γ ∧
      ∀ γ' : Fin r → K, IsThresholdBinFeasible t r γ' →
        ∑ i : Fin r, γ i * c i ≤ ∑ i : Fin r, γ' i * c i) := rfl

/-- Characterization of `IsThresholdBinOptimal` by feasibility and cost minimization. -/
@[simp] theorem isThresholdBinOptimal_iff {K : Type*} [CommSemiring K] [LE K]
    {t r : ℕ} {c γ : Fin r → K} :
    IsThresholdBinOptimal t r c γ ↔
      IsThresholdBinFeasible t r γ ∧
        ∀ γ' : Fin r → K, IsThresholdBinFeasible t r γ' →
          ∑ i : Fin r, γ i * c i ≤ ∑ i : Fin r, γ' i * c i := Iff.rfl

/-- Rational threshold-bin feasibility is preserved when casting from `ℚ` to `ℝ`. -/
theorem isThresholdBinFeasible_real_iff_rat {t r : ℕ} {γ : Fin r → ℚ} :
    IsThresholdBinFeasible t r (fun i ↦ (γ i : ℝ)) ↔ IsThresholdBinFeasible t r γ := by
  rw [isThresholdBinFeasible_iff, isThresholdBinFeasible_iff]
  refine and_congr (forall₂_congr fun J _ ↦ ?_) (forall_congr' fun i ↦ by exact_mod_cast Iff.rfl)
  have hcast : (∑ j ∈ J, (γ j : ℝ)) = ((∑ j ∈ J, γ j : ℚ) : ℝ) := by push_cast; rfl
  rw [hcast]; exact_mod_cast Iff.rfl

/-- Rational threshold-bin optimality transfers from `ℝ` to `ℚ`. -/
theorem isThresholdBinOptimal_rat_of_real {t r : ℕ} {c γ : Fin r → ℚ}
    (h : IsThresholdBinOptimal t r (fun i ↦ (c i : ℝ)) (fun i ↦ (γ i : ℝ))) :
    IsThresholdBinOptimal t r c γ := by
  rw [isThresholdBinOptimal_iff] at h ⊢
  refine ⟨isThresholdBinFeasible_real_iff_rat.mp h.1, fun γ' hγ' ↦ ?_⟩
  have hle := h.2 (fun i ↦ (γ' i : ℝ)) (isThresholdBinFeasible_real_iff_rat.mpr hγ')
  exact_mod_cast hle

/-- Joint feasibility of `(γ, y_sub)` at a threshold gate `AccessTree.gate t ts`:
`γ` is threshold-bin feasible and each `y_sub i` satisfies `IsLppFeasible ts[i].toAccessStructure`
and is supported on `ts[i].leaves`. -/
@[expose] def IsJointGateFeasible {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    (t : ℕ) (ts : List (AccessTree P)) (γ : Fin ts.length → K)
    (y_sub : Fin ts.length → P → K) : Prop :=
  IsThresholdBinFeasible t ts.length γ ∧
    ∀ i : Fin ts.length, IsLppFeasible ts[i].toAccessStructure (y_sub i) ∧
      ∀ p : P, p ∉ ts[i].leaves → y_sub i p = 0

/-- Characterization of `IsJointGateFeasible` by gate and child feasibility. -/
@[simp] theorem isJointGateFeasible_iff {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    {t : ℕ} {ts : List (AccessTree P)} {γ : Fin ts.length → K}
    {y_sub : Fin ts.length → P → K} :
    IsJointGateFeasible t ts γ y_sub ↔
      IsThresholdBinFeasible t ts.length γ ∧
        ∀ i : Fin ts.length, IsLppFeasible ts[i].toAccessStructure (y_sub i) ∧
          ∀ p : P, p ∉ ts[i].leaves → y_sub i p = 0 := Iff.rfl

/-- Joint gate optimality of `(γ, y_sub)`: feasible and minimizing
`∑ i, γ i * (∑ p, y_sub i p)` over all joint-feasible pairs `(γ', y_sub')`. -/
@[expose] def IsJointGateOptimal {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    (t : ℕ) (ts : List (AccessTree P)) (γ : Fin ts.length → K)
    (y_sub : Fin ts.length → P → K) : Prop :=
  IsJointGateFeasible t ts γ y_sub ∧
    ∀ γ' y_sub', IsJointGateFeasible t ts γ' y_sub' →
      ∑ i : Fin ts.length, γ i * ∑ p : P, y_sub i p ≤
        ∑ i : Fin ts.length, γ' i * ∑ p : P, y_sub' i p

/-- Characterization of `IsJointGateOptimal` by joint feasibility and objective minimization. -/
@[simp] theorem isJointGateOptimal_iff {P K : Type*} [Fintype P] [CommSemiring K] [PartialOrder K]
    {t : ℕ} {ts : List (AccessTree P)} {γ : Fin ts.length → K}
    {y_sub : Fin ts.length → P → K} :
    IsJointGateOptimal t ts γ y_sub ↔
      IsJointGateFeasible t ts γ y_sub ∧
        ∀ γ' y_sub', IsJointGateFeasible t ts γ' y_sub' →
          ∑ i : Fin ts.length, γ i * ∑ p : P, y_sub i p ≤
            ∑ i : Fin ts.length, γ' i * ∑ p : P, y_sub' i p := Iff.rfl

/-- Forward composition of feasible incidence-LP solutions across a valid partitioned gate:
combining feasible `(γ, y_sub)` via `p ↦ ∑ i, γ i * y_sub i p` yields a vector satisfying
`IsLppFeasible (AccessTree.gate t ts).toAccessStructure` whose coordinate sum equals
`∑ i, γ i * (∑ p, y_sub i p)`. -/
theorem isLppFeasible_combine {P K : Type*} [Fintype P] [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {t : ℕ} {ts : List (AccessTree P)}
    (hV : (AccessTree.gate t ts).IsValid) (hP : (AccessTree.gate t ts).IsPartitioned)
    {γ : Fin ts.length → K} {y_sub : Fin ts.length → P → K}
    (hF : IsJointGateFeasible t ts γ y_sub) :
    IsLppFeasible (AccessTree.gate t ts).toAccessStructure
        (fun p : P ↦ ∑ i : Fin ts.length, γ i * y_sub i p) ∧
      (∑ p : P, ∑ i : Fin ts.length, γ i * y_sub i p) =
        ∑ i : Fin ts.length, γ i * ∑ p : P, y_sub i p := by
  refine ⟨isLppFeasible_iff.mpr ⟨fun A hA ↦ ?_, fun p ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hF.1.nonneg i) ((hF.2 i).1.nonneg p)⟩, ?_⟩
  · obtain ⟨J, S, hJc, hSJ, rfl⟩ :=
      (mem_toAccessStructure_gate_iff_of_isPartitioned hV hP).mp hA
    have hsplit : (∑ p : P, if p ∈ ⋃ i ∈ J, S i then ∑ i : Fin ts.length, γ i * y_sub i p else 0) =
        ∑ i : Fin ts.length, γ i *
          ∑ p : P, if p ∈ ⋃ j ∈ J, S j then y_sub i p else 0 := by
      have hterm : ∀ p : P,
          (if p ∈ ⋃ j ∈ J, S j then ∑ i : Fin ts.length, γ i * y_sub i p else 0) =
            ∑ i : Fin ts.length, γ i * (if p ∈ ⋃ j ∈ J, S j then y_sub i p else 0) := fun p ↦ by
        by_cases hp : p ∈ ⋃ j ∈ J, S j <;> simp [hp]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    have hge : ∀ i ∈ J, 1 ≤ ∑ p : P, if p ∈ ⋃ j ∈ J, S j then y_sub i p else 0 := fun i hi ↦ by
      have hsub : S i ⊆ ⋃ j ∈ J, S j := Set.subset_biUnion_of_mem hi
      refine ((hF.2 i).1.one_le_sum (hSJ i hi)).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      by_cases hpS : p ∈ S i
      · simp [hpS, hsub hpS]
      · by_cases hpU : p ∈ ⋃ j ∈ J, S j <;> simp [hpS, hpU, ((hF.2 i).1.nonneg p)]
    have hnonneg : ∀ i : Fin ts.length,
        0 ≤ γ i * ∑ p : P, if p ∈ ⋃ j ∈ J, S j then y_sub i p else 0 := fun i ↦
      mul_nonneg (hF.1.nonneg i) (Finset.sum_nonneg fun p _ ↦ by
        split_ifs <;> simp [((hF.2 i).1.nonneg p)])
    calc (1 : K) ≤ ∑ i ∈ J, γ i := hF.1.one_le_sum hJc
      _ ≤ ∑ i ∈ J, γ i * ∑ p : P, if p ∈ ⋃ j ∈ J, S j then y_sub i p else 0 :=
          Finset.sum_le_sum fun i hi ↦
            le_mul_of_one_le_right (hF.1.nonneg i) (hge i hi)
      _ ≤ ∑ i : Fin ts.length, γ i * ∑ p : P, if p ∈ ⋃ j ∈ J, S j then y_sub i p else 0 :=
          Finset.sum_le_univ_sum_of_nonneg hnonneg
      _ = ∑ p : P, if p ∈ ⋃ i ∈ J, S i then ∑ i : Fin ts.length, γ i * y_sub i p else 0 :=
          hsplit.symm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Converse incidence-LP decomposition at a valid partitioned gate: any feasible vector `y`
decomposes into a threshold-bin feasible `γ` (taking the minimum child access-set sum on each
subtree `ts[i]`) and normalized child feasible vectors `y_sub i` on every positive-weight subtree,
with `∑ i, γ i * (∑ p, y_sub i p) ≤ ∑ p, y p`. -/
theorem decompose_lpp_gate {P K : Type*} [Fintype P] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {t : ℕ} {ts : List (AccessTree P)}
    (hV : (AccessTree.gate t ts).IsValid) (hP : (AccessTree.gate t ts).IsPartitioned)
    {y : P → K} (hy : IsLppFeasible (AccessTree.gate t ts).toAccessStructure y) :
    ∃ (γ : Fin ts.length → K) (y_sub : Fin ts.length → P → K),
      IsJointGateFeasible t ts γ y_sub ∧
        (∀ i : Fin ts.length, γ i = 0 ∨
          γ i * (∑ p : P, y_sub i p) = ∑ p : P, if p ∈ ts[i].leaves then y p else 0) ∧
        ∑ i : Fin ts.length, γ i * (∑ p : P, y_sub i p) ≤ ∑ p : P, y p := by
  have hVg := hV; rw [AccessTree.isValid_gate] at hVg; rcases hVg with ⟨_, _, hVch⟩
  have hSmin : ∀ i : Fin ts.length, ∃ S₀ ∈ ts[i].toAccessStructure,
      ∀ S ∈ ts[i].toAccessStructure,
        (∑ p : P, if p ∈ S₀ then y p else 0) ≤ ∑ p : P, if p ∈ S then y p else 0 := fun i ↦ by
    have hmem_i : ts[i] ∈ ts := ts.getElem_mem i.2
    have hPi := hP.of_mem_children hmem_i
    have hVi := hVch ts[i] hmem_i
    have hNe := (ts[i].isNontrivialAccessStructure_of_isPartitioned hVi hPi).nonempty
    let 𝒜iFin : Finset (Set P) := ts[i].finite_toAccessStructure.toFinset
    have h𝒜iNe : 𝒜iFin.Nonempty := by
      obtain ⟨S, hS⟩ := hNe
      exact ⟨S, ts[i].finite_toAccessStructure.mem_toFinset.mpr hS⟩
    obtain ⟨S₀, hS₀mem, hS₀min⟩ := 𝒜iFin.exists_min_image
      (fun S : Set P ↦ ∑ p : P, if p ∈ S then y p else 0) h𝒜iNe
    exact ⟨S₀, ts[i].finite_toAccessStructure.mem_toFinset.mp hS₀mem, fun S hS ↦
      hS₀min S (ts[i].finite_toAccessStructure.mem_toFinset.mpr hS)⟩
  let S_att : Fin ts.length → Set P := fun i ↦ (hSmin i).choose
  have hS_att_mem : ∀ i, S_att i ∈ ts[i].toAccessStructure := fun i ↦ (hSmin i).choose_spec.1
  have hS_att_min : ∀ i S, S ∈ ts[i].toAccessStructure →
      (∑ p : P, if p ∈ S_att i then y p else 0) ≤ ∑ p : P, if p ∈ S then y p else 0 :=
    fun i S hS ↦ (hSmin i).choose_spec.2 S hS
  let γ : Fin ts.length → K := fun i ↦ ∑ p : P, if p ∈ S_att i then y p else 0
  have hγ_nonneg : ∀ i, 0 ≤ γ i := fun i ↦
    Finset.sum_nonneg fun p _ ↦ by split_ifs <;> simp [hy.nonneg p]
  have hγ_feas : IsThresholdBinFeasible t ts.length γ := by
    refine ⟨fun J hJc ↦ ?_, hγ_nonneg⟩
    let A : Set P := ⋃ i ∈ J, S_att i
    have hA : A ∈ (AccessTree.gate t ts).toAccessStructure :=
      (mem_toAccessStructure_gate_iff_of_isPartitioned hV hP).mpr
        ⟨J, S_att, hJc, fun i _ ↦ hS_att_mem i, rfl⟩
    have hsum_eq : (∑ p : P, if p ∈ A then y p else 0) = ∑ i ∈ J, γ i := by
      have hterm : ∀ p : P, (if p ∈ A then y p else 0) =
          ∑ i ∈ J, if p ∈ S_att i then y p else 0 := fun p ↦ by
        by_cases hpA : p ∈ A
        · rcases Set.mem_iUnion₂.mp hpA with ⟨i₀, hi₀J, hpi₀⟩
          have h1 : (if p ∈ A then y p else 0) = y p := by simp [hpA]
          have h2 : (∑ i ∈ J, if p ∈ S_att i then y p else 0) =
              if p ∈ S_att i₀ then y p else 0 := by
            refine Finset.sum_eq_single i₀ (fun i _ hne ↦ ?_) (fun h ↦ absurd hi₀J h)
            have hp_not : p ∉ S_att i := fun hpi ↦ Set.disjoint_left.mp
              (hP.disjoint_leaves_of_ne hne)
              (AccessTree.subset_leaves_of_mem_toAccessStructure (hS_att_mem i) hpi)
              (AccessTree.subset_leaves_of_mem_toAccessStructure (hS_att_mem i₀) hpi₀)
            simp [hp_not]
          have h3 : (if p ∈ S_att i₀ then y p else 0) = y p := by simp [hpi₀]
          rw [h1, h2, h3]
        · have h1 : (if p ∈ A then y p else 0) = 0 := by simp [hpA]
          have h2 : (∑ i ∈ J, if p ∈ S_att i then y p else 0) = 0 := by
            refine Finset.sum_eq_zero fun i hiJ ↦ ?_
            have hp_not : p ∉ S_att i := fun hpi ↦ hpA (Set.mem_biUnion hiJ hpi)
            simp [hp_not]
          rw [h1, h2]
      simp_rw [hterm]
      exact Finset.sum_comm
    exact hsum_eq ▸ hy.one_le_sum hA
  let y_sub : Fin ts.length → P → K := fun i p ↦
    if 0 < γ i then (if p ∈ ts[i].leaves then y p / γ i else 0)
    else if p ∈ ts[i].leaves then 1 else 0
  have hy_sub_feas : ∀ i : Fin ts.length, IsLppFeasible ts[i].toAccessStructure (y_sub i) ∧
      ∀ p : P, p ∉ ts[i].leaves → y_sub i p = 0 := fun i ↦ by
    refine ⟨isLppFeasible_iff.mpr ⟨fun S hS ↦ ?_, fun p ↦ ?_⟩, fun p hp ↦ ?_⟩
    · by_cases hpos : 0 < γ i
      · have hcongr : (∑ p : P, if p ∈ S then y_sub i p else 0) =
            (∑ p : P, if p ∈ S then y p else 0) / γ i := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hpS : p ∈ S
          · have hpl : p ∈ ts[i].leaves := AccessTree.subset_leaves_of_mem_toAccessStructure hS hpS
            simp only [hpS, ↓reduceIte, y_sub, hpos]
            split_ifs; rfl
          · simp [hpS]
        rw [hcongr, one_le_div hpos]
        exact hS_att_min i S hS
      · have hVi := hVch ts[i] (ts.getElem_mem i.2)
        obtain ⟨p₀, hp₀S⟩ := Set.nonempty_iff_ne_empty.mpr fun h0 ↦
          AccessTree.not_satisfies_empty_of_isValid hVi (h0 ▸ hS.prop)
        have hp₀l : p₀ ∈ ts[i].leaves :=
          AccessTree.subset_leaves_of_mem_toAccessStructure hS hp₀S
        have hy_p₀ : y_sub i p₀ = 1 := by
          simp only [y_sub, hpos, ↓reduceIte]; split_ifs; rfl
        calc (1 : K) = if p₀ ∈ S then y_sub i p₀ else 0 := by simp [hp₀S, hy_p₀]
          _ ≤ ∑ p : P, if p ∈ S then y_sub i p else 0 :=
              Finset.single_le_sum (f := fun p : P ↦ if p ∈ S then y_sub i p else 0)
                (fun p _ ↦ by
                  by_cases hpS : p ∈ S
                  · simp only [y_sub, hpos, hpS, ↓reduceIte]
                    split_ifs
                    · exact zero_le_one
                    · exact le_rfl
                  · simp [hpS])
                (Finset.mem_univ p₀)
    · by_cases hpos : 0 < γ i
      · simp only [y_sub, hpos, ↓reduceIte]
        split_ifs
        · exact div_nonneg (hy.nonneg p) hpos.le
        · exact le_rfl
      · simp only [y_sub, hpos, ↓reduceIte]; split_ifs <;> simp [zero_le_one]
    · dsimp only [y_sub]; split_ifs <;> rfl
  have hchild_eq : ∀ i : Fin ts.length, γ i = 0 ∨
      γ i * (∑ p : P, y_sub i p) = ∑ p : P, if p ∈ ts[i].leaves then y p else 0 := fun i ↦ by
    rcases eq_or_lt_of_le (hγ_nonneg i) with h0 | hpos
    · exact Or.inl h0.symm
    · refine Or.inr ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [y_sub]
      simp only [hpos, ↓reduceIte]
      split_ifs
      · exact mul_div_cancel₀ _ hpos.ne'
      · exact mul_zero _
  have hsum_le : ∑ i : Fin ts.length, γ i * (∑ p : P, y_sub i p) ≤ ∑ p : P, y p := by
    have hterm_le : ∀ i : Fin ts.length,
        γ i * (∑ p : P, y_sub i p) ≤ ∑ p : P, if p ∈ ts[i].leaves then y p else 0 := fun i ↦ by
      rcases hchild_eq i with h0 | hEq
      · rw [h0, zero_mul]
        exact Finset.sum_nonneg fun p _ ↦ by split_ifs <;> simp [hy.nonneg p]
      · exact hEq.le
    calc ∑ i : Fin ts.length, γ i * (∑ p : P, y_sub i p)
        ≤ ∑ i : Fin ts.length, ∑ p : P, if p ∈ ts[i].leaves then y p else 0 :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = ∑ p : P, ∑ i : Fin ts.length, if p ∈ ts[i].leaves then y p else 0 := Finset.sum_comm
      _ ≤ ∑ p : P, y p := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          by_cases hpT : ∃ i₀ : Fin ts.length, p ∈ ts[i₀].leaves
          · obtain ⟨i₀, hi₀⟩ := hpT
            have hEq : (∑ i : Fin ts.length, if p ∈ ts[i].leaves then y p else 0) = y p := by
              rw [Finset.sum_eq_single i₀]
              · split_ifs; rfl
              · intro i _ hne
                split_ifs with hpi
                · exact absurd hpi fun h ↦
                    Set.disjoint_left.mp (hP.disjoint_leaves_of_ne hne) h hi₀
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
            exact hEq.le
          · push Not at hpT
            have h0 : (∑ i : Fin ts.length, if p ∈ ts[i].leaves then y p else 0) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by
                split_ifs with h
                · exact absurd h (hpT i)
                · rfl
            exact h0.le.trans (hy.nonneg p)
  exact ⟨γ, y_sub, ⟨hγ_feas, hy_sub_feas⟩, hchild_eq, hsum_le⟩

/-- Positive-weight subproblem optimality: in any joint-optimal gate solution `(γ, y_sub)`, every
child `i₀` with strictly positive weight `0 < γ i₀` induces a vector `y_sub i₀` satisfying
`IsLppOptimal ts[i₀].toAccessStructure`. -/
theorem lemma9_subproblem_optimal_of_pos {P K : Type*} [Fintype P] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {t : ℕ} {ts : List (AccessTree P)}
    {γ : Fin ts.length → K} {y_sub : Fin ts.length → P → K}
    (hOpt : IsJointGateOptimal t ts γ y_sub) {i₀ : Fin ts.length} (hpos : 0 < γ i₀) :
    IsLppOptimal ts[i₀].toAccessStructure (y_sub i₀) := by
  refine isLppOptimal_iff.mpr ⟨(hOpt.1.2 i₀).1, fun y' hy' ↦ ?_⟩
  let y'_supp : P → K := fun p ↦ if p ∈ ts[i₀].leaves then y' p else 0
  have hy'_feas : IsLppFeasible ts[i₀].toAccessStructure y'_supp ∧
      ∀ p : P, p ∉ ts[i₀].leaves → y'_supp p = 0 := by
    refine ⟨isLppFeasible_iff.mpr ⟨fun S hS ↦ ?_, fun p ↦ ?_⟩, fun p hp ↦ ?_⟩
    · have hcongr : (∑ p : P, if p ∈ S then y'_supp p else 0) =
          ∑ p : P, if p ∈ S then y' p else 0 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hpS : p ∈ S
        · have hpl : p ∈ ts[i₀].leaves :=
            AccessTree.subset_leaves_of_mem_toAccessStructure hS hpS
          simp only [hpS, ↓reduceIte, y'_supp]
          split_ifs; rfl
        · simp [hpS]
      exact hcongr ▸ hy'.one_le_sum hS
    · simp only [y'_supp]
      split_ifs
      · exact hy'.nonneg p
      · exact le_rfl
    · dsimp only [y'_supp]; split_ifs; rfl
  let y_sub' : Fin ts.length → P → K := fun i ↦ if i = i₀ then y'_supp else y_sub i
  have hJoint' : IsJointGateFeasible t ts γ y_sub' := ⟨hOpt.1.1, fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp only [y_sub', ↓reduceIte]; exact hy'_feas
    · simp only [y_sub', hi, ↓reduceIte]; exact hOpt.1.2 i⟩
  have hle := hOpt.2 γ y_sub' hJoint'
  have hsum_diff :
      (∑ i : Fin ts.length, γ i * ∑ p : P, y_sub' i p) -
        (∑ i : Fin ts.length, γ i * ∑ p : P, y_sub i p) =
      γ i₀ * ((∑ p : P, y'_supp p) - ∑ p : P, y_sub i₀ p) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · simp [y_sub', mul_sub]
    · intro i _ hne; simp [y_sub', hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdiff_nonneg : 0 ≤ γ i₀ * ((∑ p : P, y'_supp p) - ∑ p : P, y_sub i₀ p) := by linarith
  have hsub_le : ∑ p : P, y_sub i₀ p ≤ ∑ p : P, y'_supp p := by nlinarith
  refine hsub_le.trans (Finset.sum_le_sum fun p _ ↦ ?_)
  dsimp only [y'_supp]
  split_ifs
  · exact le_rfl
  · exact hy'.nonneg p

/-- Recursive gate optimality reduction: if each child subtree `ts[i]` has an optimal vector
`y_opt i` supported on `ts[i].leaves` with optimal value `c i = ∑ p, y_opt i p`, and `γ` satisfies
`IsThresholdBinOptimal t ts.length c γ`, then the combined vector `p ↦ ∑ i, γ i * y_opt i p`
satisfies `IsLppOptimal (AccessTree.gate t ts).toAccessStructure` with objective
`∑ i, γ i * c i`. -/
theorem lemma9_optimal_iff_reduced {P K : Type*} [Fintype P] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {t : ℕ} {ts : List (AccessTree P)}
    (hV : (AccessTree.gate t ts).IsValid) (hP : (AccessTree.gate t ts).IsPartitioned)
    {y_opt : Fin ts.length → P → K}
    (hy_opt : ∀ i : Fin ts.length, IsLppOptimal ts[i].toAccessStructure (y_opt i) ∧
      ∀ p : P, p ∉ ts[i].leaves → y_opt i p = 0)
    {γ : Fin ts.length → K}
    (hγ : IsThresholdBinOptimal t ts.length (fun i ↦ ∑ p : P, y_opt i p) γ) :
    IsLppOptimal (AccessTree.gate t ts).toAccessStructure
        (fun p : P ↦ ∑ i : Fin ts.length, γ i * y_opt i p) ∧
      (∑ p : P, ∑ i : Fin ts.length, γ i * y_opt i p) =
        ∑ i : Fin ts.length, γ i * ∑ p : P, y_opt i p := by
  have hF : IsJointGateFeasible t ts γ y_opt :=
    ⟨hγ.1, fun i ↦ ⟨(hy_opt i).1.isLppFeasible, (hy_opt i).2⟩⟩
  obtain ⟨hFeas, hEq⟩ := isLppFeasible_combine hV hP hF
  refine ⟨isLppOptimal_iff.mpr ⟨hFeas, fun y' hy' ↦ ?_⟩, hEq⟩
  obtain ⟨γ', y_sub', hF', -, hsum_le⟩ := decompose_lpp_gate hV hP hy'
  calc ∑ p : P, ∑ i : Fin ts.length, γ i * y_opt i p
      = ∑ i : Fin ts.length, γ i * ∑ p : P, y_opt i p := hEq
    _ ≤ ∑ i : Fin ts.length, γ' i * ∑ p : P, y_opt i p := hγ.2 γ' hF'.1
    _ ≤ ∑ i : Fin ts.length, γ' i * ∑ p : P, y_sub' i p :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          ((hy_opt i).1.sum_le (hF'.2 i).1) (hF'.1.nonneg i)
    _ ≤ ∑ p : P, y' p := hsum_le

/-- Zero-weight boundary witness on `example4Tree` (`Θ_2^3(Θ_1^1(a), Θ_1^1(b), Θ_1^3(c, d, e))`):
taking `γ = ![1, 1, 0]` and setting `y_sub 2` to assign `2` to each of `{c, d, e}` produces a
joint-optimal gate solution at objective `2`, even though `y_sub 2` has sum `6 > 3` and does not
satisfy `IsLppOptimal ts[2].toAccessStructure`. -/
theorem lemma9_zero_weight_counterexample :
    let ts : List (AccessTree Example1Node) :=
      [.gate 1 [.leaf .a], .gate 1 [.leaf .b], .gate 1 [.leaf .c, .leaf .d, .leaf .e]]
    let γ : Fin ts.length → ℚ := ![1, 1, 0]
    let y_sub : Fin ts.length → Example1Node → ℚ := fun i p ↦ match i with
      | ⟨0, _⟩ => if p = .a then 1 else 0
      | ⟨1, _⟩ => if p = .b then 1 else 0
      | ⟨2, _⟩ => if p = .c ∨ p = .d ∨ p = .e then 2 else 0
    IsJointGateOptimal 2 ts γ y_sub ∧
      γ 2 = 0 ∧
      ¬ IsLppOptimal ts[2].toAccessStructure (y_sub 2) := by
  intro ts γ y_sub
  have hy0 : y_sub (0 : Fin ts.length) = fun p ↦ if p = .a then 1 else 0 := rfl
  have hy1 : y_sub (1 : Fin ts.length) = fun p ↦ if p = .b then 1 else 0 := rfl
  have hy2 : y_sub (2 : Fin ts.length) =
      fun p ↦ if p = .c ∨ p = .d ∨ p = .e then 2 else 0 := rfl
  have hts0 : ts[(0 : Fin ts.length)].toAccessStructure = {{Example1Node.a}} := by
    change ((AccessTree.leaf Example1Node.a).padToDepth 1).toAccessStructure = _
    rw [AccessTree.toAccessStructure_padToDepth, AccessTree.toAccessStructure_leaf]
  have hts1 : ts[(1 : Fin ts.length)].toAccessStructure = {{Example1Node.b}} := by
    change ((AccessTree.leaf Example1Node.b).padToDepth 1).toAccessStructure = _
    rw [AccessTree.toAccessStructure_padToDepth, AccessTree.toAccessStructure_leaf]
  have hts2 : ts[(2 : Fin ts.length)].toAccessStructure =
      {{Example1Node.c}, {Example1Node.d}, {Example1Node.e}} := by
    have hA : IsAccessStructure
        ({{Example1Node.c}, {Example1Node.d}, {Example1Node.e}} : Set (Set Example1Node)) := by
      intro A₁ h₁ A₂ h₂ hne hsub
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | exact absurd (hsub (Set.mem_singleton _)) (by simp)
    have hSat : ts[(2 : Fin ts.length)].Satisfies = SatisfiesAccessStructure
        ({{Example1Node.c}, {Example1Node.d}, {Example1Node.e}} : Set (Set Example1Node)) := by
      funext S; apply propext
      rw [satisfiesAccessStructure_iff]
      change (AccessTree.gate 1
          [AccessTree.leaf Example1Node.c, AccessTree.leaf Example1Node.d,
            AccessTree.leaf Example1Node.e]).Satisfies S ↔ _
      simp only [AccessTree.satisfies_gate_one, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, AccessTree.satisfies_leaf, Set.mem_insert_iff, Set.mem_singleton_iff,
        exists_eq_left, Set.singleton_subset_iff]
    ext A
    rw [AccessTree.mem_toAccessStructure, hSat]
    exact hA.minimal_satisfiesAccessStructure_iff
  have hF : IsJointGateFeasible 2 ts γ y_sub := by
    refine ⟨⟨fun J hJc ↦ ?_, fun i ↦ by fin_cases i <;> norm_num [γ]⟩, fun i ↦ ?_⟩
    · have h01 : (0 : Fin ts.length) ∈ J ∨ (1 : Fin ts.length) ∈ J := by
        by_contra hnot; push Not at hnot
        have hle := Finset.card_le_card
          (s := J) (t := ({(2 : Fin ts.length)} : Finset (Fin ts.length))) fun j hj ↦ by
            fin_cases j
            · exact absurd hj hnot.1
            · exact absurd hj hnot.2
            · decide
        rw [Finset.card_singleton, hJc] at hle; omega
      rcases h01 with h0 | h1
      · calc (1 : ℚ) = γ 0 := by norm_num [γ]
          _ ≤ ∑ j ∈ J, γ j := Finset.single_le_sum (f := γ)
              (fun j _ ↦ by fin_cases j <;> norm_num [γ]) h0
      · calc (1 : ℚ) = γ 1 := by norm_num [γ]
          _ ≤ ∑ j ∈ J, γ j := Finset.single_le_sum (f := γ)
              (fun j _ ↦ by fin_cases j <;> norm_num [γ]) h1
    · fin_cases i
      · change IsLppFeasible ts[(0 : Fin ts.length)].toAccessStructure
            (y_sub (0 : Fin ts.length)) ∧
          ∀ p, p ∉ ts[(0 : Fin ts.length)].leaves → y_sub (0 : Fin ts.length) p = 0
        rw [hts0, hy0]
        refine ⟨isLppFeasible_iff.mpr ⟨?_, fun p ↦ by cases p <;> norm_num⟩,
          fun p hp ↦ by cases p <;> simp_all [ts]⟩
        rintro A rfl; rw [sum_example1Node]; norm_num
      · change IsLppFeasible ts[(1 : Fin ts.length)].toAccessStructure
            (y_sub (1 : Fin ts.length)) ∧
          ∀ p, p ∉ ts[(1 : Fin ts.length)].leaves → y_sub (1 : Fin ts.length) p = 0
        rw [hts1, hy1]
        refine ⟨isLppFeasible_iff.mpr ⟨?_, fun p ↦ by cases p <;> norm_num⟩,
          fun p hp ↦ by cases p <;> simp_all [ts]⟩
        rintro A rfl; rw [sum_example1Node]; norm_num
      · change IsLppFeasible ts[(2 : Fin ts.length)].toAccessStructure
            (y_sub (2 : Fin ts.length)) ∧
          ∀ p, p ∉ ts[(2 : Fin ts.length)].leaves → y_sub (2 : Fin ts.length) p = 0
        rw [hts2, hy2]
        refine ⟨isLppFeasible_iff.mpr ⟨?_, fun p ↦ by cases p <;> norm_num⟩,
          fun p hp ↦ by cases p <;> simp_all [ts]⟩
        rintro A (rfl | rfl | rfl) <;> rw [sum_example1Node] <;> norm_num
  have hObj : (∑ i : Fin ts.length, γ i * ∑ p : Example1Node, y_sub i p) = 2 := by
    have hs0 : (∑ p : Example1Node, y_sub (0 : Fin 3) p) = 1 := by
      change (∑ p : Example1Node, if p = .a then (1 : ℚ) else 0) = 1
      rw [sum_example1Node]; norm_num
    have hs1 : (∑ p : Example1Node, y_sub (1 : Fin 3) p) = 1 := by
      change (∑ p : Example1Node, if p = .b then (1 : ℚ) else 0) = 1
      rw [sum_example1Node]; norm_num
    change (∑ i : Fin 3, γ i * ∑ p : Example1Node, y_sub i p) = 2
    rw [Fin.sum_univ_three, hs0, hs1]; norm_num [γ]
  have hOpt : IsJointGateOptimal 2 ts γ y_sub := by
    refine ⟨hF, fun γ' y_sub' hF' ↦ ?_⟩
    rw [hObj]
    have h01 : 1 ≤ γ' 0 + γ' 1 := by
      simpa using hF'.1.one_le_sum (J := {0, 1}) (by decide)
    have h02 : 1 ≤ γ' 0 + γ' 2 := by
      simpa using hF'.1.one_le_sum (J := {0, 2}) (by decide)
    have h12 : 1 ≤ γ' 1 + γ' 2 := by
      simpa using hF'.1.one_le_sum (J := {1, 2}) (by decide)
    have hs0 : 1 ≤ ∑ p : Example1Node, y_sub' 0 p := by
      have h1 := (hF'.2 0).1.one_le_sum (A := {Example1Node.a}) (by rw [hts0]; rfl)
      refine h1.trans (Finset.sum_le_sum fun p _ ↦ ?_)
      by_cases hp : p ∈ ({Example1Node.a} : Set Example1Node) <;>
        simp [hp, (hF'.2 0).1.nonneg p]
    have hs1 : 1 ≤ ∑ p : Example1Node, y_sub' 1 p := by
      have h1 := (hF'.2 1).1.one_le_sum (A := {Example1Node.b}) (by rw [hts1]; rfl)
      refine h1.trans (Finset.sum_le_sum fun p _ ↦ ?_)
      by_cases hp : p ∈ ({Example1Node.b} : Set Example1Node) <;>
        simp [hp, (hF'.2 1).1.nonneg p]
    have hs2 : 3 ≤ ∑ p : Example1Node, y_sub' 2 p := by
      have hc := (hF'.2 2).1.one_le_sum (A := {Example1Node.c}) (by rw [hts2]; simp)
      have hd := (hF'.2 2).1.one_le_sum (A := {Example1Node.d}) (by rw [hts2]; simp)
      have he := (hF'.2 2).1.one_le_sum (A := {Example1Node.e}) (by rw [hts2]; simp)
      rw [sum_example1Node] at hc hd he ⊢
      simp at hc hd he
      have hn := fun p ↦ (hF'.2 2).1.nonneg p
      linarith [hn .a, hn .b]
    have hγ0 : 0 ≤ γ' 0 := hF'.1.nonneg 0
    have hγ1 : 0 ≤ γ' 1 := hF'.1.nonneg 1
    have hγ2 : 0 ≤ γ' 2 := hF'.1.nonneg 2
    have hm0 : γ' 0 * 1 ≤ γ' 0 * ∑ p : Example1Node, y_sub' 0 p :=
      mul_le_mul_of_nonneg_left hs0 hγ0
    have hm1 : γ' 1 * 1 ≤ γ' 1 * ∑ p : Example1Node, y_sub' 1 p :=
      mul_le_mul_of_nonneg_left hs1 hγ1
    have hm2 : γ' 2 * 3 ≤ γ' 2 * ∑ p : Example1Node, y_sub' 2 p :=
      mul_le_mul_of_nonneg_left hs2 hγ2
    change 2 ≤ ∑ i : Fin 3, γ' i * ∑ p : Example1Node, y_sub' i p
    rw [Fin.sum_univ_three]
    change 2 ≤ γ' 0 * (∑ p, y_sub' 0 p) + γ' 1 * (∑ p, y_sub' 1 p) + γ' 2 * (∑ p, y_sub' 2 p)
    linarith
  refine ⟨hOpt, rfl, fun hOpt2 ↦ ?_⟩
  have hOpt2' : IsLppOptimal ts[(2 : Fin ts.length)].toAccessStructure
      (y_sub (2 : Fin ts.length)) := hOpt2
  let y1 : Example1Node → ℚ := fun p ↦ if p = .c ∨ p = .d ∨ p = .e then 1 else 0
  have hy1_feas : IsLppFeasible ts[(2 : Fin ts.length)].toAccessStructure y1 := by
    refine isLppFeasible_iff.mpr ⟨?_, fun p ↦ by cases p <;> norm_num [y1]⟩
    rw [hts2]; rintro A (rfl | rfl | rfl) <;> rw [sum_example1Node] <;> norm_num [y1]
  have hle := hOpt2'.sum_le hy1_feas
  have hL : (∑ p : Example1Node, y_sub (2 : Fin ts.length) p) = 6 := by
    rw [hy2, sum_example1Node]; norm_num
  have hR : (∑ p : Example1Node, y1 p) = 3 := by
    rw [sum_example1Node]; norm_num [y1]
  linarith

/-! ### Section 7.3: Threshold-bin LP cutoff and closed-form optimality (Lemma 10) -/

/-- Prefix sum `∑ i : Fin r, if i.1 < s then c i else 0` over the first `s` entries. -/
@[expose] def prefixSumFin {r : ℕ} {K : Type*} [AddCommMonoid K] (c : Fin r → K) (s : ℕ) : K :=
  ∑ i : Fin r, if i.1 < s then c i else 0

/-- The empty prefix sum of length `0` vanishes. -/
@[simp] theorem prefixSumFin_zero {r : ℕ} {K : Type*} [AddCommMonoid K] (c : Fin r → K) :
    prefixSumFin c 0 = 0 := by simp [prefixSumFin]

/-- Extending `prefixSumFin c s` by one step when `s < r` adds `c ⟨s, hs⟩`. -/
theorem prefixSumFin_succ {r : ℕ} {K : Type*} [AddCommMonoid K] (c : Fin r → K) {s : ℕ}
    (hs : s < r) : prefixSumFin c (s + 1) = prefixSumFin c s + c ⟨s, hs⟩ := by
  have hsplit : ∀ i : Fin r, (if i.1 < s + 1 then c i else 0) =
      (if i.1 < s then c i else 0) + (if i = ⟨s, hs⟩ then c i else 0) := fun i ↦ by
    rcases lt_trichotomy i.1 s with hlt | heq | hgt
    · have hne : i ≠ ⟨s, hs⟩ := fun h ↦ hlt.ne (congrArg Fin.val h)
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · have hEq : i = ⟨s, hs⟩ := Fin.ext heq
      subst hEq; simp
    · have hne : i ≠ ⟨s, hs⟩ := fun h ↦ hgt.ne' (congrArg Fin.val h)
      have hn1 : ¬ i.1 < s + 1 := by omega
      have hn2 : ¬ i.1 < s := by omega
      simp [hn1, hn2, hne]
  rw [prefixSumFin, prefixSumFin]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

/-- Threshold-bin cutoff `s* ∈ {r - t + 1, …, r}`: smallest `s ∈ [r - t + 1, r - 1]` satisfying
`((s + t - r : ℕ) : K) * c ⟨s, hs⟩ ≥ ∑_{i < s} c i`, or `r` if no such `s` exists. -/
@[expose] noncomputable def binsCutoff {K : Type*} [CommSemiring K] [LinearOrder K]
    (t r : ℕ) (c : Fin r → K) : ℕ :=
  let S := (Finset.Icc (r - t + 1) (r - 1)).filter fun s ↦
    ∃ hs : s < r, prefixSumFin c s ≤ ((s + t - r : ℕ) : K) * c ⟨s, hs⟩
  if h : S.Nonempty then S.min' h else r

/-- The threshold-bin cutoff `binsCutoff t r c` never exceeds `r`. -/
theorem binsCutoff_le {K : Type*} [CommSemiring K] [LinearOrder K]
    (t r : ℕ) (c : Fin r → K) : binsCutoff t r c ≤ r := by
  dsimp only [binsCutoff]
  split_ifs with h
  · have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
    exact (Finset.mem_Icc.mp hmem).2.trans (Nat.sub_le r 1)
  · exact le_rfl

/-- For `1 ≤ t ≤ r`, the threshold-bin cutoff satisfies `r - t + 1 ≤ binsCutoff t r c`. -/
theorem le_binsCutoff {K : Type*} [CommSemiring K] [LinearOrder K]
    {t r : ℕ} (ht1 : 1 ≤ t) (htr : t ≤ r) (c : Fin r → K) :
    r - t + 1 ≤ binsCutoff t r c := by
  dsimp only [binsCutoff]
  split_ifs with h
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).1
  · omega

/-- Every index `s ∈ [r - t + 1, binsCutoff t r c)` fails the cutoff inequality strictly. -/
theorem binsCutoff_lt_imp {K : Type*} [CommSemiring K] [LinearOrder K]
    {t r : ℕ} (c : Fin r → K) {s : ℕ} (hs1 : r - t + 1 ≤ s) (hs2 : s < binsCutoff t r c) :
    ∃ hs : s < r, ((s + t - r : ℕ) : K) * c ⟨s, hs⟩ < prefixSumFin c s := by
  have hs_lt_r : s < r := hs2.trans_le (binsCutoff_le t r c)
  refine ⟨hs_lt_r, ?_⟩
  by_contra hle; push Not at hle
  dsimp only [binsCutoff] at hs2
  have hmem : s ∈ (Finset.Icc (r - t + 1) (r - 1)).filter fun s' ↦
      ∃ hs' : s' < r, prefixSumFin c s' ≤ ((s' + t - r : ℕ) : K) * c ⟨s', hs'⟩ := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hs1, Nat.le_sub_one_of_lt hs_lt_r⟩, ⟨hs_lt_r, hle⟩⟩
  split_ifs at hs2 with hne
  · exact (Finset.min'_le _ s hmem).not_gt hs2
  · exact hne ⟨s, hmem⟩

/-- Whenever `binsCutoff t r c < r`, the cutoff index satisfies the threshold-bin inequality. -/
theorem binsCutoff_lt_r_prop {K : Type*} [CommSemiring K] [LinearOrder K]
    {t r : ℕ} (c : Fin r → K) (hlt : binsCutoff t r c < r) :
    prefixSumFin c (binsCutoff t r c) ≤
      ((binsCutoff t r c + t - r : ℕ) : K) * c ⟨binsCutoff t r c, hlt⟩ := by
  revert hlt
  dsimp only [binsCutoff]
  split_ifs with hne
  · intro _
    obtain ⟨_, hle⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    exact hle
  · intro hlt
    exact absurd hlt (lt_irrefl r)

/-- Upward monotonicity of the threshold-bin cutoff test: if `c` is monotone and the cutoff
inequality holds at `s < r` with `r - t ≤ s`, it holds at every `s' ∈ [s, r - 1]`. -/
theorem binsCutoff_prop_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {t r : ℕ} {c : Fin r → K} (hc_mono : Monotone c)
    {s s' : ℕ} (hss' : s ≤ s') (hs'r : s' < r) (hs_ge : r - t ≤ s)
    (hcut : prefixSumFin c s ≤ ((s + t - r : ℕ) : K) * c ⟨s, hss'.trans_lt hs'r⟩) :
    prefixSumFin c s' ≤ ((s' + t - r : ℕ) : K) * c ⟨s', hs'r⟩ := by
  induction s' with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0; simpa using hcut
  | succ k ih =>
    rcases eq_or_lt_of_le hss' with rfl | hlt
    · exact hcut
    · have hsle : s ≤ k := Nat.le_of_lt_succ hlt
      have hk_lt : k < r := Nat.lt_of_succ_lt hs'r
      have hprev := ih hsle hk_lt hcut
      have hk1 : prefixSumFin c (k + 1) = prefixSumFin c k + c ⟨k, hk_lt⟩ :=
        prefixSumFin_succ c hk_lt
      have hc1 : c ⟨k, hk_lt⟩ ≤ c ⟨k + 1, hs'r⟩ := hc_mono (Fin.mk_le_mk.mpr (Nat.le_succ k))
      have hk_ge : r - t ≤ k := hs_ge.trans hsle
      have hnat : k + 1 + t - r = (k + t - r) + 1 := by omega
      have hcast : ((k + 1 + t - r : ℕ) : K) = ((k + t - r : ℕ) : K) + 1 := by
        rw [hnat, Nat.cast_add, Nat.cast_one]
      have hnonneg : (0 : K) ≤ ((k + t - r : ℕ) : K) := Nat.cast_nonneg _
      have hmul : ((k + t - r : ℕ) : K) * c ⟨k, hk_lt⟩ ≤
          ((k + t - r : ℕ) : K) * c ⟨k + 1, hs'r⟩ := mul_le_mul_of_nonneg_left hc1 hnonneg
      rw [hk1, hcast, add_mul, one_mul]
      linarith

/-- Explicit optimal weight vector `γ* : Fin r → K` from the cutoff `s* = binsCutoff t r c`:
`γ* i = 1 / (s* + t - r)` for `i.1 < s*` and `0` for `i.1 ≥ s*`. -/
@[expose] noncomputable def binsOptVec {K : Type*} [Field K] [LinearOrder K]
    (t r : ℕ) (c : Fin r → K) (i : Fin r) : K :=
  if i.1 < binsCutoff t r c then 1 / ((binsCutoff t r c + t - r : ℕ) : K) else 0

/-- For `1 ≤ t ≤ r`, `binsOptVec t r c` is feasible for the threshold-bin linear program. -/
theorem isThresholdBinFeasible_binsOptVec {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {t r : ℕ} (ht1 : 1 ≤ t) (htr : t ≤ r) (c : Fin r → K) :
    IsThresholdBinFeasible t r (binsOptVec t r c) := by
  let sStar := binsCutoff t r c
  have hs1 : r - t + 1 ≤ sStar := le_binsCutoff ht1 htr c
  have hs2 : sStar ≤ r := binsCutoff_le t r c
  have hk_pos : 0 < sStar + t - r := by omega
  have hk0 : ((sStar + t - r : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  refine ⟨fun J hJc ↦ ?_, fun i ↦ ?_⟩
  · have hge : sStar + t - r ≤ (J.filter fun j : Fin r ↦ j.1 < sStar).card := by
      have hpart :=
        Finset.card_filter_add_card_filter_not (s := J) (p := fun j : Fin r ↦ j.1 < sStar)
      have hnot_le : (J.filter fun j : Fin r ↦ ¬ j.1 < sStar).card ≤ r - sStar := by
        let f : {j : Fin r // ¬ j.1 < sStar} → Fin (r - sStar) := fun j ↦
          ⟨j.1.1 - sStar, by have := j.1.2; omega⟩
        have hf : Function.Injective f := fun a b hEq ↦ Subtype.ext (Fin.ext (by
          have ha : ¬ a.1.1 < sStar := a.2
          have hb : ¬ b.1.1 < sStar := b.2
          have hv := congrArg Fin.val hEq
          dsimp [f] at hv; omega))
        have hle1 : (J.filter fun j : Fin r ↦ ¬ j.1 < sStar).card ≤
            (Finset.univ.filter fun j : Fin r ↦ ¬ j.1 < sStar).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ J))
        have hle2 : (Finset.univ.filter fun j : Fin r ↦ ¬ j.1 < sStar).card ≤ r - sStar := by
          rw [← Fintype.card_fin (r - sStar)]
          calc (Finset.univ.filter fun j : Fin r ↦ ¬ j.1 < sStar).card
              = Fintype.card {j : Fin r // ¬ j.1 < sStar} := (Fintype.card_coe _).symm.trans (by
                refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
                  fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
                  fun _ ↦ rfl, fun _ ↦ rfl⟩)
            _ ≤ Fintype.card (Fin (r - sStar)) := Fintype.card_le_of_injective f hf
        exact hle1.trans hle2
      omega
    have hsplit : (∑ j ∈ J, binsOptVec t r c j) =
        ∑ j ∈ J.filter fun j : Fin r ↦ j.1 < sStar, 1 / ((sStar + t - r : ℕ) : K) := by
      rw [← Finset.sum_filter_add_sum_filter_not J (fun j : Fin r ↦ j.1 < sStar)]
      have h1 : (∑ j ∈ J.filter fun j : Fin r ↦ j.1 < sStar, binsOptVec t r c j) =
          ∑ j ∈ J.filter fun j : Fin r ↦ j.1 < sStar, 1 / ((sStar + t - r : ℕ) : K) :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [binsOptVec, sStar, (Finset.mem_filter.mp hj).2]
      have h2 : (∑ j ∈ J.filter fun j : Fin r ↦ ¬ j.1 < sStar, binsOptVec t r c j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp [binsOptVec, sStar, (Finset.mem_filter.mp hj).2]
      rw [h1, h2, add_zero]
    rw [hsplit, Finset.sum_const, nsmul_eq_mul]
    calc (1 : K) = ((sStar + t - r : ℕ) : K) * (1 / ((sStar + t - r : ℕ) : K)) :=
          (mul_one_div_cancel hk0).symm
      _ ≤ ((J.filter fun j : Fin r ↦ j.1 < sStar).card : K) *
            (1 / ((sStar + t - r : ℕ) : K)) := by
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hge) (by positivity)
  · simp only [binsOptVec]; split_ifs <;> positivity

/-- Objective value of `binsOptVec t r c` against cost vector `c`. -/
theorem binsOptVec_sum_mul_eq {K : Type*} [Field K] [LinearOrder K]
    (t r : ℕ) (c : Fin r → K) :
    ∑ i : Fin r, binsOptVec t r c i * c i =
      prefixSumFin c (binsCutoff t r c) / ((binsCutoff t r c + t - r : ℕ) : K) := by
  let sStar := binsCutoff t r c
  have hterm : ∀ i : Fin r, binsOptVec t r c i * c i =
      (if i.1 < sStar then c i else 0) / ((sStar + t - r : ℕ) : K) := fun i ↦ by
    by_cases hi : i.1 < sStar
    · simp only [binsOptVec, sStar, hi, ↓reduceIte, one_div_mul_eq_div]
    · simp only [binsOptVec, sStar, hi, ↓reduceIte, zero_mul, zero_div]
  simp_rw [hterm, ← Finset.sum_div]; rfl

private lemma prefixSumFin_le_of_lt_binsCutoff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {t r : ℕ} {c : Fin r → K}
    {s : ℕ} (hs1 : r - t + 1 ≤ s) (hs2 : s ≤ binsCutoff t r c) :
    ((s + t - r : ℕ) : K) * prefixSumFin c (binsCutoff t r c) ≤
      ((binsCutoff t r c + t - r : ℕ) : K) * prefixSumFin c s := by
  let sStar := binsCutoff t r c
  suffices H : ∀ d : ℕ, ∀ s₀ : ℕ, s₀ + d = sStar → r - t + 1 ≤ s₀ →
      ((s₀ + t - r : ℕ) : K) * prefixSumFin c sStar ≤
        ((sStar + t - r : ℕ) : K) * prefixSumFin c s₀ by
    exact H (sStar - s) s (Nat.add_sub_of_le hs2) hs1
  intro d
  induction d with
  | zero => intro s₀ hEq _; rw [Nat.add_zero] at hEq; subst hEq; rfl
  | succ d ih =>
    intro s₀ hEq hs₀1
    have hs₀_lt : s₀ < sStar := by omega
    have hnext := ih (s₀ + 1) (by omega) (by omega)
    obtain ⟨hs₀r, hcut⟩ := binsCutoff_lt_imp c hs₀1 hs₀_lt
    have hsucc : prefixSumFin c (s₀ + 1) = prefixSumFin c s₀ + c ⟨s₀, hs₀r⟩ :=
      prefixSumFin_succ c hs₀r
    have hs₀_pos : (0 : K) < ((s₀ + t - r : ℕ) : K) := Nat.cast_pos.mpr (by omega)
    have hstep : ((s₀ + t - r : ℕ) : K) * prefixSumFin c (s₀ + 1) ≤
        ((s₀ + 1 + t - r : ℕ) : K) * prefixSumFin c s₀ := by
      have hnat : s₀ + 1 + t - r = (s₀ + t - r) + 1 := by omega
      have hcast : ((s₀ + 1 + t - r : ℕ) : K) = ((s₀ + t - r : ℕ) : K) + 1 := by
        rw [hnat, Nat.cast_add, Nat.cast_one]
      rw [hsucc, hcast, mul_add, add_mul, one_mul]
      linarith
    have hmul1 : ((s₀ + 1 + t - r : ℕ) : K) * (((s₀ + t - r : ℕ) : K) * prefixSumFin c sStar) ≤
        ((s₀ + 1 + t - r : ℕ) : K) * (((sStar + t - r : ℕ) : K) * prefixSumFin c s₀) := by
      calc ((s₀ + 1 + t - r : ℕ) : K) * (((s₀ + t - r : ℕ) : K) * prefixSumFin c sStar)
          = ((s₀ + t - r : ℕ) : K) * (((s₀ + 1 + t - r : ℕ) : K) * prefixSumFin c sStar) := by
              ring
        _ ≤ ((s₀ + t - r : ℕ) : K) * (((sStar + t - r : ℕ) : K) * prefixSumFin c (s₀ + 1)) :=
            mul_le_mul_of_nonneg_left hnext hs₀_pos.le
        _ = ((sStar + t - r : ℕ) : K) * (((s₀ + t - r : ℕ) : K) * prefixSumFin c (s₀ + 1)) := by
            ring
        _ ≤ ((sStar + t - r : ℕ) : K) * (((s₀ + 1 + t - r : ℕ) : K) * prefixSumFin c s₀) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
        _ = ((s₀ + 1 + t - r : ℕ) : K) * (((sStar + t - r : ℕ) : K) * prefixSumFin c s₀) := by
            ring
    exact le_of_mul_le_mul_left hmul1 (Nat.cast_pos.mpr (by omega))

/-- Real threshold-bin LP optimality: for `1 ≤ t ≤ r` and nonnegative monotone `c : Fin r → ℝ`,
`binsOptVec t r c` satisfies `IsThresholdBinOptimal t r c` over `ℝ`. -/
theorem isThresholdBinOptimal_binsOptVec_real {t r : ℕ} (ht1 : 1 ≤ t) (htr : t ≤ r)
    {c : Fin r → ℝ} (hc0 : ∀ i : Fin r, 0 ≤ c i) (hc_mono : Monotone c) :
    IsThresholdBinOptimal t r c (binsOptVec t r c) := by
  let sStar := binsCutoff t r c
  have hs1 : r - t + 1 ≤ sStar := le_binsCutoff ht1 htr c
  have hs2 : sStar ≤ r := binsCutoff_le t r c
  let kStar := sStar + t - r
  have hk_pos : (0 : ℝ) < (kStar : ℝ) := Nat.cast_pos.mpr (by omega)
  let μ : ℝ := prefixSumFin c sStar / (kStar : ℝ)
  have hμ_tail : ∀ j : Fin r, sStar ≤ j.1 → μ ≤ c j := fun j hj ↦ by
    have hlt : sStar < r := lt_of_le_of_lt hj j.2
    have hcut := binsCutoff_lt_r_prop c hlt
    have hcj : c ⟨sStar, hlt⟩ ≤ c j := hc_mono (Fin.mk_le_mk.mpr hj)
    calc μ = prefixSumFin c sStar / (kStar : ℝ) := rfl
      _ ≤ c ⟨sStar, hlt⟩ := (div_le_iff₀ hk_pos).mpr (by simpa [kStar, mul_comm] using hcut)
      _ ≤ c j := hcj
  refine ⟨isThresholdBinFeasible_binsOptVec ht1 htr c, fun γ hγ ↦ ?_⟩
  rw [binsOptVec_sum_mul_eq]
  change μ ≤ ∑ i : Fin r, γ i * c i
  let R : ℝ := ∑ j : Fin r, if sStar ≤ j.1 then γ j else 0
  have htail_ge : R * μ ≤ ∑ j : Fin r, if sStar ≤ j.1 then γ j * c j else 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : sStar ≤ j.1
    · simp only [hj, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (hμ_tail j hj) (hγ.nonneg j)
    · simp [hj]
  let cPre : Fin sStar → ℝ := fun u ↦ c ⟨u.1, u.2.trans_le hs2⟩
  let γPre : Fin sStar → ℝ := fun u ↦ γ ⟨u.1, u.2.trans_le hs2⟩
  let σ : Equiv.Perm (Fin sStar) := Tuple.sortDesc γPre
  let a : Fin sStar → ℝ := γPre ∘ σ
  have ha_anti : Antitone a := Tuple.antitone_sortDesc γPre
  have hcPre_mono : Monotone cPre := fun u v huv ↦ hc_mono (Fin.mk_le_mk.mpr huv)
  have hrearr : ∑ u : Fin sStar, a u * cPre u ≤ ∑ u : Fin sStar, γPre u * cPre u := by
    have hAnti : Antivary a cPre := ha_anti.antivary hcPre_mono
    have h1 := hAnti.sum_mul_le_sum_mul_comp_perm (σ := σ)
    have h2 : (∑ u : Fin sStar, a u * cPre (σ u)) = ∑ u : Fin sStar, γPre u * cPre u :=
      Fintype.sum_equiv σ _ _ fun _ ↦ rfl
    exact h1.trans_eq h2
  have hsplit_main :
      (∑ i : Fin r, γ i * c i) =
        (∑ u : Fin sStar, γPre u * cPre u) + ∑ j : Fin r, if sStar ≤ j.1 then γ j * c j else 0 := by
    have h1 : (∑ i : Fin r, γ i * c i) =
        (∑ i : Fin r, if i.1 < sStar then γ i * c i else 0) +
          ∑ j : Fin r, if sStar ≤ j.1 then γ j * c j else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 < sStar
      · have hn : ¬ sStar ≤ i.1 := by omega
        simp [hi, hn]
      · have hs : sStar ≤ i.1 := by omega
        simp [hi, hs]
    rw [h1]; congr 1; symm
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun u : Fin sStar ↦ (⟨u.1, u.2.trans_le hs2⟩ : Fin r))
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
      (fun _ _ _ _ hEq ↦ Fin.ext (Fin.mk.inj hEq))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  let m : ℕ := r - t
  have hm_add_t : m + t = r := Nat.sub_add_cancel htr
  have hk_eq : m + kStar = sStar := by dsimp [m, kStar]; omega
  have hm_lt : m < sStar := by dsimp [m]; omega
  have hmk_le : ∀ w : Fin kStar, m + w.1 < sStar := fun w ↦ by have := w.2; omega
  let Jpre : Finset (Fin r) := Finset.univ.image fun w : Fin kStar ↦
    ⟨(σ ⟨m + w.1, hmk_le w⟩).1, (σ ⟨m + w.1, hmk_le w⟩).2.trans_le hs2⟩
  let Jtail : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ sStar ≤ j.1
  have hJpre_inj : Function.Injective (fun w : Fin kStar ↦
      (⟨(σ ⟨m + w.1, hmk_le w⟩).1, (σ ⟨m + w.1, hmk_le w⟩).2.trans_le hs2⟩ : Fin r)) :=
    fun x y hxy ↦ Fin.ext (by
      have h1 : σ ⟨m + x.1, hmk_le x⟩ = σ ⟨m + y.1, hmk_le y⟩ :=
        Fin.ext (Fin.mk.inj hxy)
      have h2 := congrArg Fin.val (σ.injective h1)
      dsimp at h2; omega)
  have hJpre_card : Jpre.card = kStar := by
    rw [Finset.card_image_of_injective _ hJpre_inj, Finset.card_fin]
  have hJtail_card : Jtail.card = r - sStar := by
    let e : Jtail ≃ Fin (r - sStar) :=
      { toFun := fun j ↦
          ⟨j.1.1 - sStar, by have := j.1.2; have := (Finset.mem_filter.mp j.2).2; omega⟩
        invFun := fun k ↦ ⟨⟨sStar + k.1, by have hk := k.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right sStar k.1⟩⟩
        left_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.ext (by
          dsimp; have := (Finset.mem_filter.mp hj).2; omega))
        right_inv := fun k ↦ Fin.ext (by simp) }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  have hJdisj : Disjoint Jpre Jtail := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rcases Finset.mem_image.mp hj1 with ⟨w, _, rfl⟩
    have hj_ge := (Finset.mem_filter.mp hj2).2
    dsimp at hj_ge
    exact absurd (σ ⟨m + w.1, hmk_le w⟩).2 (by omega)
  have hJ_card : (Jpre ∪ Jtail).card = t := by
    rw [Finset.card_union_of_disjoint hJdisj, hJpre_card, hJtail_card]; omega
  have hJ_sum : 1 ≤ (∑ w : Fin kStar, a ⟨m + w.1, hmk_le w⟩) + R := by
    have h1 := hγ.one_le_sum hJ_card
    rw [Finset.sum_union hJdisj] at h1
    have hpre_eq : (∑ j ∈ Jpre, γ j) = ∑ w : Fin kStar, a ⟨m + w.1, hmk_le w⟩ := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ hJpre_inj hxy)]
      refine Finset.sum_congr rfl fun w _ ↦ rfl
    have htail_eq : (∑ j ∈ Jtail, γ j) = R := by simp [R, Jtail, Finset.sum_filter]
    rwa [hpre_eq, htail_eq] at h1
  let b : Fin sStar → ℝ := fun u ↦ a ⟨max m u.1, max_lt hm_lt u.2⟩
  have hb_le_a : ∀ u : Fin sStar, b u ≤ a u := fun u ↦
    ha_anti (Fin.mk_le_mk.mpr (le_max_right m u.1))
  have hcPre_nonneg : ∀ u : Fin sStar, 0 ≤ cPre u := fun u ↦ hc0 _
  have hb_sum_le_a : ∑ u : Fin sStar, b u * cPre u ≤ ∑ u : Fin sStar, a u * cPre u :=
    Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hb_le_a u) (hcPre_nonneg u)
  let g : ℕ → ℝ := fun q ↦ if hq : q < kStar then a ⟨m + q, by omega⟩ else 0
  have hg_tele : ∀ v : Fin kStar,
      (∑ w : Fin kStar, (g w.1 - g (w.1 + 1)) * (if v.1 ≤ w.1 then (1 : ℝ) else 0)) =
        a ⟨m + v.1, hmk_le v⟩ := by
    intro v
    have hsplit : ∀ w : Fin kStar,
        (g w.1 - g (w.1 + 1)) * (if v.1 ≤ w.1 then (1 : ℝ) else 0) =
          if v.1 ≤ w.1 then g w.1 - g (w.1 + 1) else 0 := fun w ↦ by
      split_ifs <;> simp
    simp_rw [hsplit]
    have hIco : (∑ w : Fin kStar, if v.1 ≤ w.1 then g w.1 - g (w.1 + 1) else 0) =
        ∑ q ∈ Finset.Ico v.1 kStar, (g q - g (q + 1)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun w ↦ w.1)
        (fun w hw ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hw).2, w.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun q hq ↦ ⟨⟨q, (Finset.mem_Ico.mp hq).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hq).1⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hsum_ico : ∀ a₀ b₀ : ℕ, a₀ ≤ b₀ →
        (∑ q ∈ Finset.Ico a₀ b₀, (g q - g (q + 1))) = g a₀ - g b₀ := fun a₀ b₀ hab ↦ by
      induction b₀, hab using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
    rw [hIco, hsum_ico v.1 kStar v.2.le]
    have hg0 : g kStar = 0 := by simp [g]
    have hgv : g v.1 = a ⟨m + v.1, hmk_le v⟩ := by simp [g, v.2]
    rw [hg0, sub_zero, hgv]
  have hb_ind : ∀ u : Fin sStar,
      b u = ∑ w : Fin kStar,
        (g w.1 - g (w.1 + 1)) * (if u.1 < m + w.1 + 1 then (1 : ℝ) else 0) := fun u ↦ by
    let v : Fin kStar := ⟨max m u.1 - m, by have hu := u.2; omega⟩
    have hv_eq : max m u.1 = m + v.1 := by dsimp [v]; omega
    have hiff : ∀ w : Fin kStar, (u.1 < m + w.1 + 1) ↔ (v.1 ≤ w.1) := fun w ↦ by
      dsimp [v]; omega
    simp_rw [hiff]
    rw [hg_tele v]
    exact congrArg a (Fin.ext hv_eq)
  have hsum_cPre : ∀ w : Fin kStar,
      (∑ u : Fin sStar, (if u.1 < m + w.1 + 1 then (1 : ℝ) else 0) * cPre u) =
        prefixSumFin c (m + w.1 + 1) := fun w ↦ by
    have h1 : (∑ u : Fin sStar, (if u.1 < m + w.1 + 1 then (1 : ℝ) else 0) * cPre u) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin sStar ↦ u.1 < m + w.1 + 1), cPre u := by
      have hterm : ∀ u : Fin sStar,
          (if u.1 < m + w.1 + 1 then (1 : ℝ) else 0) * cPre u =
            if u.1 < m + w.1 + 1 then cPre u else 0 := fun u ↦ by
        split_ifs <;> simp
      simp_rw [hterm, Finset.sum_filter]
    rw [h1, prefixSumFin, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun u : Fin sStar ↦ (⟨u.1, u.2.trans_le hs2⟩ : Fin r))
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2.trans_le (by have hw := w.2; omega)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hcoeff_nonneg : ∀ w : Fin kStar, 0 ≤ g w.1 - g (w.1 + 1) := fun w ↦ by
    by_cases hlt : w.1 + 1 < kStar
    · simp only [g, w.2, hlt, ↓reduceDIte]
      exact sub_nonneg.mpr (ha_anti (Fin.mk_le_mk.mpr (by omega)))
    · simp only [g, w.2, hlt, ↓reduceDIte, sub_zero]
      exact hγ.nonneg _
  have hpre_lb : (∑ w : Fin kStar, a ⟨m + w.1, hmk_le w⟩) * μ ≤
      ∑ u : Fin sStar, a u * cPre u := by
    have hswap : (∑ u : Fin sStar, b u * cPre u) =
        ∑ w : Fin kStar, (g w.1 - g (w.1 + 1)) * prefixSumFin c (m + w.1 + 1) := by
      simp_rw [hb_ind, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.mul_sum, hsum_cPre w]
    have hbound : (∑ w : Fin kStar, (g w.1 - g (w.1 + 1)) * (((w.1 + 1 : ℕ) : ℝ) * μ)) ≤
        ∑ u : Fin sStar, a u * cPre u := by
      refine LE.le.trans ?_ hb_sum_le_a
      rw [hswap]
      refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (hcoeff_nonneg w)
      have hcut_w := prefixSumFin_le_of_lt_binsCutoff (t := t) (c := c) (s := m + w.1 + 1)
        (by omega) (by have hw := w.2; omega)
      have hw_eq : m + w.1 + 1 + t - r = w.1 + 1 := by omega
      rw [hw_eq] at hcut_w
      rw [mul_div_assoc', div_le_iff₀ hk_pos]
      simpa [kStar, mul_comm] using hcut_w
    have hcoeff_sum_id : (∑ w : Fin kStar, (g w.1 - g (w.1 + 1)) * ((w.1 + 1 : ℕ) : ℝ)) =
        ∑ w : Fin kStar, a ⟨m + w.1, hmk_le w⟩ := by
      have h1 : ∀ w : Fin kStar,
          ((w.1 + 1 : ℕ) : ℝ) = ∑ v : Fin kStar, if v.1 ≤ w.1 then (1 : ℝ) else 0 := fun w ↦ by
        have hcard : (Finset.univ.filter fun v : Fin kStar ↦ v.1 ≤ w.1).card = w.1 + 1 := by
          let e : Finset.univ.filter (fun v : Fin kStar ↦ v.1 ≤ w.1) ≃ Fin (w.1 + 1) :=
            { toFun := fun v ↦ ⟨v.1.1, by have := (Finset.mem_filter.mp v.2).2; omega⟩
              invFun := fun k ↦ ⟨⟨k.1, by have := k.2; have := w.2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ k.2⟩⟩
              left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
              right_inv := fun _ ↦ Fin.ext rfl }
          rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_add,
          Nat.cast_one]
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ hg_tele v
    have hmul_eq : (∑ w : Fin kStar, a ⟨m + w.1, hmk_le w⟩) * μ =
        ∑ w : Fin kStar, (g w.1 - g (w.1 + 1)) * (((w.1 + 1 : ℕ) : ℝ) * μ) := by
      rw [← hcoeff_sum_id, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ mul_assoc _ _ _
    exact hmul_eq ▸ hbound
  have hμ0 : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun i _ ↦ by
    split_ifs <;> simp [hc0 i]) hk_pos.le
  calc μ ≤ ((∑ w : Fin kStar, a ⟨m + w.1, hmk_le w⟩) + R) * μ := by
        simpa using mul_le_mul_of_nonneg_right hJ_sum hμ0
    _ = (∑ w : Fin kStar, a ⟨m + w.1, hmk_le w⟩) * μ + R * μ := add_mul _ _ _
    _ ≤ (∑ u : Fin sStar, a u * cPre u) + ∑ j : Fin r, if sStar ≤ j.1 then γ j * c j else 0 :=
        add_le_add hpre_lb htail_ge
    _ ≤ (∑ u : Fin sStar, γPre u * cPre u) + ∑ j : Fin r, if sStar ≤ j.1 then γ j * c j else 0 :=
        add_le_add hrearr le_rfl
    _ = ∑ i : Fin r, γ i * c i := hsplit_main.symm

/-- Rational threshold-bin LP optimality: for `1 ≤ t ≤ r` and nonnegative monotone `c : Fin r → ℚ`,
`binsOptVec t r c` satisfies `IsThresholdBinOptimal t r c` over `ℚ`. -/
theorem isThresholdBinOptimal_binsOptVec {t r : ℕ} (ht1 : 1 ≤ t) (htr : t ≤ r)
    {c : Fin r → ℚ} (hc0 : ∀ i : Fin r, 0 ≤ c i) (hc_mono : Monotone c) :
    IsThresholdBinOptimal t r c (binsOptVec t r c) := by
  apply isThresholdBinOptimal_rat_of_real
  let cR : Fin r → ℝ := fun i ↦ (c i : ℝ)
  have hcut_eq : binsCutoff t r cR = binsCutoff t r c := by
    have hfilt : ((Finset.Icc (r - t + 1) (r - 1)).filter fun s ↦
          ∃ hs : s < r, prefixSumFin cR s ≤ ((s + t - r : ℕ) : ℝ) * cR ⟨s, hs⟩) =
        (Finset.Icc (r - t + 1) (r - 1)).filter fun s ↦
          ∃ hs : s < r, prefixSumFin c s ≤ ((s + t - r : ℕ) : ℚ) * c ⟨s, hs⟩ := by
      refine Finset.filter_congr fun s _ ↦ exists_congr fun hs ↦ ?_
      have hcast : prefixSumFin cR s = ((prefixSumFin c s : ℚ) : ℝ) := by
        simp only [prefixSumFin, cR]; push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
      have hmul : ((s + t - r : ℕ) : ℝ) * cR ⟨s, hs⟩ =
          ((((s + t - r : ℕ) : ℚ) * c ⟨s, hs⟩ : ℚ) : ℝ) := by simp [cR]
      rw [hcast, hmul]
      exact_mod_cast Iff.rfl
    exact congrArg (fun S : Finset ℕ ↦ if h : S.Nonempty then S.min' h else r) hfilt
  have hvec_eq : (fun i ↦ ((binsOptVec t r c i : ℚ) : ℝ)) = binsOptVec t r cR := by
    ext i
    dsimp only [binsOptVec]
    rw [hcut_eq]
    by_cases hi : i.1 < binsCutoff t r c
    · simp only [hi, ↓reduceIte]; push_cast; rfl
    · simp only [hi, ↓reduceIte]; exact Rat.cast_zero
  rw [hvec_eq]
  exact isThresholdBinOptimal_binsOptVec_real ht1 htr (fun i ↦ Rat.cast_nonneg.mpr (hc0 i))
    (fun i j hij ↦ Rat.cast_le.mpr (hc_mono hij))

end Papers.arxiv_2605_22426

end

