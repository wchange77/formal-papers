module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexuan Liu, Yuning Yang, Tiancheng Zhao,
   "Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
   Feedback", arXiv:2610.11007 (v1), https://arxiv.org/abs/2610.11007. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/


public import Papers.arxiv_2610_11007.StructureBounds
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Bounds and Accretion Analysis

This module formalizes Section 3 and Appendices A.1–A.2 of Zexuan Liu, Yuning Yang, and
Tiancheng Zhao, *Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model
with Censored Feedback* (`arXiv:2610.11007v1`), under standard Lean axioms.

## Main declarations

- `AssortmentModel.cost_le_of_hasAttentionCapacity`,
  `AssortmentModel.card_le_of_hasAttentionCapacity`,
  `AssortmentModel.card_le_div_breakEven_of_hasAttentionCapacity`,
  `AssortmentModel.ennreal_card_le_of_hasAttentionCapacity`,
  `AssortmentModel.isOptimalFile_iff_isUncappedOptimalFile_of_hasAttentionCapacity`:
  general capacity file size bounds and non-binding budget threshold (Proposition 1).
- `SharedDilutionModel.netValue_le_totalIntrinsic`, `SharedDilutionModel.netValue_le_chi_GBar`,
  `SharedDilutionModel.cost_le_of_nonneg_netValue`,
  `SharedDilutionModel.card_le_of_nonneg_netValue`,
  `SharedDilutionModel.isOptimalFile_iff_isUncappedOptimalFile`,
  `SharedDilutionModel.singleChoice_cost_le`, `SharedDilutionModel.singleChoice_card_le`:
  shared-dilution file size bounds (Proposition A.1).
- `accretionFile`, `accretionClosure`, `AssortmentModel.accretionFile`,
  `AssortmentModel.accretionClosure`, `SharedDilutionModel.accretion_suboptimality_ge`,
  `SharedDilutionModel.tendsto_accretion_suboptimality`, `infiniteAccretionModel`:
  accretion file, accretion closure, unbounded suboptimality under shared dilution, and
  explicit infinite-accretion witness (Corollary 1).
- `netValue_eq_sum_soloValue`, `isOptimalFile_accretionFile_of_noDilution`,
  `isOptimalFile_iff_between_accretion_of_noDilution`, `noDilutionBudgetCounterexample`:
  optimality of accretion without dilution and budget-necessity counterexample (Proposition 2).
- `netValue_le_netValue_filter_pos`, `netValue_sub_erase_le_soloValue`,
  `itemValue_pos_of_isOptimalFile`, `isOptimalFile_subset_accretionClosure`,
  `isOptimalFile_inter_accretionFile`, `nonMonotoneInsideCounterexample`:
  containment of optimal files in the accretion closure under monotone dilution and counterexample
  for singleton-only dilution (Proposition A.2).
- `viableSizeSet`, `cumMaxComplianceMass`, `AssortmentModel.netValue_le_complianceMass`,
  `AssortmentModel.finite_viableSizeSet`, `AssortmentModel.card_le_sSup_viableSizeSet`,
  `AssortmentModel.isOptimalFile_iff_isUncappedOptimalFile_of_hasBoundedAvgCompliance`,
  `complianceMass_div_succ_le`, `hasBoundedAvgCompliance_iff_exists_lt`,
  `viableSizeSet_downward_closed`, `viableSizeSet_eq_Iic`, `nonMonotoneViableSizesModel`,
  `boundaryAvgComplianceModel`:
  general file size bounds without capacity, monotonicity of average compliance mass, and
  counterexamples (Proposition A.3 and Lemma A.4).
- `SharedDilutionModel.supIntrinsic`, `SharedDilutionModel.infLoad`,
  `SharedDilutionModel.limitDilution`, `SharedDilutionModel.invDilution`,
  `SharedDilutionModel.tokenCost_le_of_isOptimalFile`,
  `SharedDilutionModel.breakEven_div_supIntrinsic_le_dilutionCurve`,
  `SharedDilutionModel.eq_empty_of_one_lt_breakEven_div_supIntrinsic`,
  `SharedDilutionModel.fileLoad_le_invDilution_of_isOptimalFile`,
  `SharedDilutionModel.card_le_invDilution_div_of_isOptimalFile`:
  load bound on optima without capacity or average-compliance assumptions (Proposition A.5).

## Source correspondence

- General capacity size bound: Section 3, Proposition 1 (`prop:size`), and Appendix A.1.
- Shared-dilution full size bound: Appendix A.1, Proposition A.1 (`prop:sizefull`).
- Accretion file and unbounded accretion loss: Section 3, Corollary 1 (`cor:accretion`), and
  Appendix A.1.
- Optimality of accretion without dilution: Section 3, Proposition 2 (`prop:nodilution`), and
  Appendix A.1.
- Optimal files inside accretion closure: Appendix A.2, Proposition A.2 (`prop:inside`).
- Size bounds without capacity and average-compliance monotonicity: Appendix A.2,
  Proposition A.3 (`prop:sizegeneral`) and Lemma A.4 (`lem:mono`).
- Load bound on optima: Appendix A.2, Proposition A.5 (`prop:load`).

## Formalization notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2610_11007

/-- Partitioning a finite sum over `S` into `S.filter p` and `S \ S.filter p`. -/
private theorem sum_filter_add_sum_sdiff_filter (f : ℕ → ℝ) (S : Finset ℕ) (p : ℕ → Prop)
    [DecidablePred p] :
    (∑ i ∈ S.filter p, f i) + (∑ i ∈ S \ S.filter p, f i) = ∑ i ∈ S, f i := by
  have hDisj : Disjoint (S.filter p) (S \ S.filter p) :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ (Finset.mem_sdiff.mp hx2).2 hx1
  have hUnion : S.filter p ∪ (S \ S.filter p) = S :=
    Finset.union_sdiff_of_subset (Finset.filter_subset p S)
  rw [← Finset.sum_union hDisj, hUnion]

/-! ### Proposition A.2: Optimal Files Lie Inside Accretion Closure -/

/-- Under monotone dilution, filtering a file $S$ to items with $w_j > 0$ increases net
value by at least $\kappa C(S \setminus P)$. -/
theorem netValue_le_netValue_filter_pos (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ)
    (hq0 : ∀ S i, 0 ≤ q S i) (hq : HasMonotoneDilution q) (κ : ℝ) (S : Finset ℕ) :
    netValue c w q κ S + κ * fileCost c (S \ S.filter (fun j ↦ 0 < w j)) ≤
      netValue c w q κ (S.filter (fun j ↦ 0 < w j)) := by
  have hPS : S.filter (fun j ↦ 0 < w j) ⊆ S := Finset.filter_subset _ S
  have hCostSplit :
      fileCost c (S.filter (fun j ↦ 0 < w j)) +
          fileCost c (S \ S.filter (fun j ↦ 0 < w j)) =
        fileCost c S := by
    rw [fileCost_def, fileCost_def, fileCost_def]
    exact sum_filter_add_sum_sdiff_filter c S _
  have hGrossSplit :
      (∑ j ∈ S.filter (fun j ↦ 0 < w j), w j * q S j) +
          (∑ j ∈ S \ S.filter (fun j ↦ 0 < w j), w j * q S j) =
        grossValue w q S := by
    rw [grossValue_def]
    exact sum_filter_add_sum_sdiff_filter (fun j ↦ w j * q S j) S _
  have hPosSum :
      ∑ j ∈ S.filter (fun j ↦ 0 < w j), w j * q S j ≤
        grossValue w q (S.filter (fun j ↦ 0 < w j)) := by
    rw [grossValue_def]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hwPos : 0 < w j := (Finset.mem_filter.mp hj).2
    exact mul_le_mul_of_nonneg_left (hq.subset_le hPS hj) (le_of_lt hwPos)
  have hNonposSum : ∑ j ∈ S \ S.filter (fun j ↦ 0 < w j), w j * q S j ≤ 0 := by
    refine Finset.sum_nonpos fun j hj ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_filter] at hj
    have hwNonpos : w j ≤ 0 := not_lt.mp fun hPos ↦ hj.2 ⟨hj.1, hPos⟩
    exact mul_nonpos_of_nonpos_of_nonneg hwNonpos (hq0 S j)
  have hCostEq :
      κ * fileCost c S =
        κ * fileCost c (S.filter (fun j ↦ 0 < w j)) +
          κ * fileCost c (S \ S.filter (fun j ↦ 0 < w j)) := by
    rw [← hCostSplit]
    ring
  rw [netValue_def, netValue_def]
  linarith

/-- If $w_j \ge 0$ for all $j \in S$ and $i \in S$, then under monotone dilution
$R(S) - R(S \setminus \{i\}) \le v_i^{\mathrm{solo}}$. -/
theorem netValue_sub_erase_le_soloValue (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ)
    (hq : HasMonotoneDilution q) (κ : ℝ) {S : Finset ℕ}
    (hw : ∀ j ∈ S, 0 ≤ w j) {i : ℕ} (hi : i ∈ S) :
    netValue c w q κ S - netValue c w q κ (S.erase i) ≤ soloValue c w q κ i := by
  have hGrossSplit :
      w i * q S i + ∑ j ∈ S.erase i, w j * q S j = grossValue w q S := by
    rw [grossValue_def]
    exact Finset.add_sum_erase S (fun j ↦ w j * q S j) hi
  have hRestLe : ∑ j ∈ S.erase i, w j * q S j ≤ grossValue w q (S.erase i) := by
    rw [grossValue_def]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    exact mul_le_mul_of_nonneg_left (hq.erase_le S i hj) (hw j (Finset.erase_subset i S hj))
  have hItemLe : w i * q S i ≤ w i * q {i} i :=
    mul_le_mul_of_nonneg_left (hq.le_singleton hi) (hw i hi)
  have hCostErase : fileCost c (S.erase i) = fileCost c S - c i := fileCost_erase c hi
  rw [netValue_def, netValue_def, soloValue_def, hCostErase]
  have hMulSub : κ * (fileCost c S - c i) = κ * fileCost c S - κ * c i := by ring
  linarith

/-- Removing any subset $D \subseteq S$ of items with $v_j^{\mathrm{solo}} \le 0$ cannot
decrease net value when $w_j \ge 0$ on $S$. -/
private theorem netValue_le_netValue_sdiff_of_soloValue_nonpos
    (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (hq : HasMonotoneDilution q) (κ : ℝ)
    {D S : Finset ℕ} (hDS : D ⊆ S) (hw : ∀ j ∈ S, 0 ≤ w j)
    (hNonpos : ∀ j ∈ D, soloValue c w q κ j ≤ 0) :
    netValue c w q κ S ≤ netValue c w q κ (S \ D) := by
  induction D using Finset.induction with
  | empty => simp
  | insert i D hi ih =>
    have hDSub : D ⊆ S := Finset.Subset.trans (Finset.subset_insert i D) hDS
    have hNonposD : ∀ j ∈ D, soloValue c w q κ j ≤ 0 :=
      fun j hj ↦ hNonpos j (Finset.mem_insert_of_mem hj)
    have hPrev : netValue c w q κ S ≤ netValue c w q κ (S \ D) := ih hDSub hNonposD
    have hiS : i ∈ S := hDS (Finset.mem_insert_self i D)
    have hiMem : i ∈ S \ D := Finset.mem_sdiff.mpr ⟨hiS, hi⟩
    have hwSub : ∀ j ∈ S \ D, 0 ≤ w j := fun j hj ↦ hw j (Finset.sdiff_subset hj)
    have hStep := netValue_sub_erase_le_soloValue c w q hq κ hwSub hiMem
    have hiSolo : soloValue c w q κ i ≤ 0 := hNonpos i (Finset.mem_insert_self i D)
    rw [Finset.sdiff_insert]
    linarith

/-- Under monotone dilution with $c_i > 0$ and $\kappa > 0$, every item in an optimal file
$S^\star$ has strictly positive per-session value $w_i > 0$. -/
theorem itemValue_pos_of_isOptimalFile (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ)
    (hc : ∀ i, 0 < c i) (hq0 : ∀ S i, 0 ≤ q S i) (hq : HasMonotoneDilution q)
    {κ : ℝ} (hκ : 0 < κ) {B : ℝ} {N : ℕ} {SStar : Finset ℕ}
    (hSStar : IsOptimalFile c w q κ B N SStar) :
    ∀ i ∈ SStar, 0 < w i := by
  let P := SStar.filter (fun j ↦ 0 < w j)
  have hPFeas : IsFeasibleFile c B N P :=
    hSStar.1.subset_of_subset (fun j ↦ le_of_lt (hc j)) (Finset.filter_subset _ SStar)
  have hOptLe : netValue c w q κ P ≤ netValue c w q κ SStar := hSStar.2 P hPFeas
  have hL1 := netValue_le_netValue_filter_pos c w q hq0 hq κ SStar
  have hProdNonpos : κ * fileCost c (SStar \ P) ≤ 0 := by linarith
  have hCostZero : fileCost c (SStar \ P) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hProdNonpos hκ)
      (fileCost_nonneg (fun j ↦ le_of_lt (hc j)) (SStar \ P))
  intro i hiSStar
  by_contra hNotPos
  have hiDiff : i ∈ SStar \ P :=
    Finset.mem_sdiff.mpr ⟨hiSStar, fun hiP ↦ hNotPos (Finset.mem_filter.mp hiP).2⟩
  have hCiLe : c i ≤ fileCost c (SStar \ P) := by
    rw [fileCost_def]
    exact Finset.single_le_sum (fun j _ ↦ le_of_lt (hc j)) hiDiff
  linarith [hc i]

/-- Under monotone dilution with $c_i > 0$ and $\kappa > 0$, every optimal file $S^\star$ lies
inside the accretion closure $\overline{S}_N^{\mathrm{acc}}$. -/
theorem isOptimalFile_subset_accretionClosure (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ)
    (hc : ∀ i, 0 < c i) (hq0 : ∀ S i, 0 ≤ q S i) (hq : HasMonotoneDilution q)
    {κ : ℝ} (hκ : 0 < κ) {B : ℝ} {N : ℕ} {SStar : Finset ℕ}
    (hSStar : IsOptimalFile c w q κ B N SStar) :
    SStar ⊆ accretionClosure c w q κ N := by
  have hwPos : ∀ j ∈ SStar, 0 ≤ w j :=
    fun j hj ↦ le_of_lt (itemValue_pos_of_isOptimalFile c w q hc hq0 hq hκ hSStar j hj)
  intro i hiSStar
  refine (mem_accretionClosure_iff c w q κ N i).mpr ⟨hSStar.1.1 hiSStar, ?_⟩
  by_contra hNeg
  push Not at hNeg
  have hL2 := netValue_sub_erase_le_soloValue c w q hq κ hwPos hiSStar
  have hEraseFeas : IsFeasibleFile c B N (SStar.erase i) :=
    hSStar.1.subset_of_subset (fun j ↦ le_of_lt (hc j)) (Finset.erase_subset i SStar)
  have hOptLe := hSStar.2 (SStar.erase i) hEraseFeas
  linarith

/-- Under monotone dilution with $c_i > 0$ and $\kappa > 0$, for every optimal file $S^\star$,
the intersection $S^\star \cap S_N^{\mathrm{acc}}$ is also optimal. -/
theorem isOptimalFile_inter_accretionFile (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ)
    (hc : ∀ i, 0 < c i) (hq0 : ∀ S i, 0 ≤ q S i) (hq : HasMonotoneDilution q)
    {κ : ℝ} (hκ : 0 < κ) {B : ℝ} {N : ℕ} {SStar : Finset ℕ}
    (hSStar : IsOptimalFile c w q κ B N SStar) :
    IsOptimalFile c w q κ B N (SStar ∩ accretionFile c w q κ N) := by
  let A := accretionFile c w q κ N
  have hSubFeas : IsFeasibleFile c B N (SStar ∩ A) :=
    hSStar.1.subset_of_subset (fun j ↦ le_of_lt (hc j)) Finset.inter_subset_left
  refine ⟨hSubFeas, fun S' hS' ↦ ?_⟩
  have hwPos : ∀ j ∈ SStar, 0 ≤ w j :=
    fun j hj ↦ le_of_lt (itemValue_pos_of_isOptimalFile c w q hc hq0 hq hκ hSStar j hj)
  have hClosure : SStar ⊆ accretionClosure c w q κ N :=
    isOptimalFile_subset_accretionClosure c w q hc hq0 hq hκ hSStar
  have hNonposDiff : ∀ j ∈ SStar \ A, soloValue c w q κ j ≤ 0 := by
    intro j hj
    rw [Finset.mem_sdiff] at hj
    have hNonneg : 0 ≤ soloValue c w q κ j :=
      ((mem_accretionClosure_iff c w q κ N j).mp (hClosure hj.1)).2
    have hNotPos : ¬ (0 < soloValue c w q κ j) :=
      fun hPos ↦ hj.2 ((mem_accretionFile_iff c w q κ N j).mpr ⟨hSStar.1.1 hj.1, hPos⟩)
    linarith
  have hLeDiff :=
    netValue_le_netValue_sdiff_of_soloValue_nonpos c w q hq κ Finset.sdiff_subset hwPos hNonposDiff
  have hEqInter : SStar \ (SStar \ A) = SStar ∩ A := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [hEqInter] at hLeDiff
  exact le_trans (hSStar.2 S' hS') hLeDiff

namespace AssortmentModel

/-- Under monotone dilution, every item in an optimal file $S^\star$ under an `AssortmentModel`
has $w_i > 0$. -/
theorem itemValue_pos_of_isOptimalFile (M : AssortmentModel)
    (hq : HasMonotoneDilution M.compliance) {B : ℝ} {N : ℕ} {SStar : Finset ℕ}
    (hSStar : M.IsOptimalFile B N SStar) :
    ∀ i ∈ SStar, 0 < M.itemValue i :=
  Papers.arxiv_2610_11007.itemValue_pos_of_isOptimalFile
    M.tokenCost M.itemValue M.compliance M.tokenCost_pos M.compliance_nonneg hq
    M.tokenPrice_pos hSStar

/-- Under monotone dilution, every optimal file $S^\star$ under an `AssortmentModel` lies
inside the accretion closure $\overline{S}_N^{\mathrm{acc}}$. -/
theorem isOptimalFile_subset_accretionClosure (M : AssortmentModel)
    (hq : HasMonotoneDilution M.compliance) {B : ℝ} {N : ℕ} {SStar : Finset ℕ}
    (hSStar : M.IsOptimalFile B N SStar) :
    SStar ⊆ M.accretionClosure N :=
  Papers.arxiv_2610_11007.isOptimalFile_subset_accretionClosure
    M.tokenCost M.itemValue M.compliance M.tokenCost_pos M.compliance_nonneg hq
    M.tokenPrice_pos hSStar

/-- Under monotone dilution, for every optimal file $S^\star$ under an `AssortmentModel`,
$S^\star \cap S_N^{\mathrm{acc}}$ is also optimal. -/
theorem isOptimalFile_inter_accretionFile (M : AssortmentModel)
    (hq : HasMonotoneDilution M.compliance) {B : ℝ} {N : ℕ} {SStar : Finset ℕ}
    (hSStar : M.IsOptimalFile B N SStar) :
    M.IsOptimalFile B N (SStar ∩ M.accretionFile N) :=
  Papers.arxiv_2610_11007.isOptimalFile_inter_accretionFile
    M.tokenCost M.itemValue M.compliance M.tokenCost_pos M.compliance_nonneg hq
    M.tokenPrice_pos hSStar

end AssortmentModel

/-- Three-item counterexample showing monotone dilution cannot be weakened to
$q_i(S) \le q_i(\{i\})$ for accretion-closure containment: with $w = (1, 10, 10)$, $c_i = 1$,
$\kappa = 1$, $B = 3$, $q_1 = 0.1$, and $q_2 = q_3 = 0.9$ except on $\{2, 3\}$ where
$q_2 = q_3 = 0.1$, item $1$ has $v_1^{\mathrm{solo}} = -0.9 < 0$ yet $\{1, 2, 3\}$ is the unique
optimum. -/
noncomputable def nonMonotoneInsideCounterexample : AssortmentModel where
  tokenCost := fun _ ↦ 1
  cMin := 1
  relevanceProb := fun _ ↦ 1
  conditionalGain := fun i ↦ if i = 1 then 1 else if i = 2 ∨ i = 3 then 10 else 0
  compliance := fun S i ↦
    if i = 1 then 1 / 10
    else if i = 2 ∨ i = 3 then (if S = {2, 3} then 1 / 10 else 9 / 10)
    else 0
  tokenPrice := 1
  cMin_pos := by norm_num
  cMin_le := fun _ ↦ le_rfl
  relevanceProb_nonneg := fun _ ↦ by norm_num
  relevanceProb_le_one := fun _ ↦ le_rfl
  compliance_nonneg := fun S i ↦ by
    split_ifs <;> norm_num
  compliance_lt_one := fun S i ↦ by
    split_ifs <;> norm_num
  tokenPrice_pos := by norm_num
  bddAbove_itemValue := by
    refine ⟨10, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp
    split_ifs <;> norm_num

private theorem nonMonotoneInsideCounterexample_netValue_lt
    {S : Finset ℕ} (hSub : S ⊆ pool 3) (hNe123 : S ≠ {1, 2, 3}) :
    nonMonotoneInsideCounterexample.netValue S < 151 / 10 := by
  have hSub123 : S ⊆ {1, 2, 3} := fun x hx ↦ by
    have hxPool := mem_pool_iff.mp (hSub hx)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  by_cases hEq23 : S = {2, 3}
  · subst hEq23
    rw [AssortmentModel.netValue_def, netValue_def, grossValue_def, fileCost_def]
    have hSumGross :
        ∑ i ∈ ({2, 3} : Finset ℕ),
            nonMonotoneInsideCounterexample.itemValue i *
              nonMonotoneInsideCounterexample.compliance {2, 3} i =
          10 * (1 / 10) + 10 * (1 / 10) := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [AssortmentModel.itemValue_def, nonMonotoneInsideCounterexample]
    have hSumCost :
        ∑ i ∈ ({2, 3} : Finset ℕ), nonMonotoneInsideCounterexample.tokenCost i = (1 : ℝ) + 1 := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [nonMonotoneInsideCounterexample]
    dsimp only [nonMonotoneInsideCounterexample] at hSumGross hSumCost ⊢
    linarith
  · have hNotPair : ¬ (2 ∈ S ∧ 3 ∈ S) := by
      rintro ⟨h2, h3⟩
      by_cases h1 : 1 ∈ S
      · apply hNe123
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hx ↦ by simpa using hSub123 hx, by rintro (rfl | rfl | rfl) <;> assumption⟩
      · apply hEq23
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
        have hx123 := hSub123 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx123
        rcases hx123 with rfl | rfl | rfl
        · exact absurd hx h1
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hTermNonneg : ∀ x, 0 ≤
        nonMonotoneInsideCounterexample.itemValue x *
          nonMonotoneInsideCounterexample.compliance S x := fun x ↦ by
      rw [AssortmentModel.itemValue_def]
      dsimp only [nonMonotoneInsideCounterexample]
      split_ifs <;> norm_num
    have hGrossLe : nonMonotoneInsideCounterexample.grossValue S ≤ 91 / 10 := by
      rw [AssortmentModel.grossValue_def, grossValue_def]
      have h1Val :
          nonMonotoneInsideCounterexample.itemValue 1 *
            nonMonotoneInsideCounterexample.compliance S 1 = 1 / 10 := by
        rw [AssortmentModel.itemValue_def]
        dsimp only [nonMonotoneInsideCounterexample]
        norm_num
      by_cases h2 : 2 ∈ S
      · have h3 : 3 ∉ S := fun h3 ↦ hNotPair ⟨h2, h3⟩
        have hSub12 : S ⊆ {1, 2} := fun x hx ↦ by
          have hx123 := hSub123 hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx123 ⊢
          rcases hx123 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hx h3
        have hSumLe := Finset.sum_le_sum_of_subset_of_nonneg hSub12 fun x _ _ ↦ hTermNonneg x
        rw [Finset.sum_insert (by decide), Finset.sum_singleton] at hSumLe
        have h2Val :
            nonMonotoneInsideCounterexample.itemValue 2 *
              nonMonotoneInsideCounterexample.compliance S 2 = 9 := by
          rw [AssortmentModel.itemValue_def]
          dsimp only [nonMonotoneInsideCounterexample]
          simp only [hEq23]
          norm_num
        linarith
      · have hSub13 : S ⊆ {1, 3} := fun x hx ↦ by
          have hx123 := hSub123 hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx123 ⊢
          rcases hx123 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hx h2
          · exact Or.inr rfl
        have hSumLe := Finset.sum_le_sum_of_subset_of_nonneg hSub13 fun x _ _ ↦ hTermNonneg x
        rw [Finset.sum_insert (by decide), Finset.sum_singleton] at hSumLe
        have h3Val :
            nonMonotoneInsideCounterexample.itemValue 3 *
              nonMonotoneInsideCounterexample.compliance S 3 = 9 := by
          rw [AssortmentModel.itemValue_def]
          dsimp only [nonMonotoneInsideCounterexample]
          simp only [hEq23]
          norm_num
        linarith
    have hCostNonneg : 0 ≤ fileCost nonMonotoneInsideCounterexample.tokenCost S :=
      fileCost_nonneg nonMonotoneInsideCounterexample.tokenCost_nonneg S
    change nonMonotoneInsideCounterexample.grossValue S -
      1 * fileCost nonMonotoneInsideCounterexample.tokenCost S < 151 / 10
    linarith

/-- In `nonMonotoneInsideCounterexample`, singleton dilution $q_i(S) \le q_i(\{i\})$ holds for
all $S$ and $i \in S$, monotone dilution fails, $v_1^{\mathrm{solo}} = -0.9 < 0$, and $\{1, 2, 3\}$
is the unique optimal file at $B = 3$. -/
theorem nonMonotoneInsideCounterexample_spec :
    (∀ S i, i ∈ S →
        nonMonotoneInsideCounterexample.compliance S i ≤
          nonMonotoneInsideCounterexample.compliance {i} i) ∧
      ¬ HasMonotoneDilution nonMonotoneInsideCounterexample.compliance ∧
      nonMonotoneInsideCounterexample.soloValue 1 = -9 / 10 ∧
      1 ∉ nonMonotoneInsideCounterexample.accretionClosure 3 ∧
      nonMonotoneInsideCounterexample.IsOptimalFile 3 3 {1, 2, 3} ∧
      ∀ S, nonMonotoneInsideCounterexample.IsOptimalFile 3 3 S → S = {1, 2, 3} := by
  have hSingletonLe : ∀ S i, i ∈ S →
      nonMonotoneInsideCounterexample.compliance S i ≤
        nonMonotoneInsideCounterexample.compliance {i} i := by
    intro S i _
    dsimp only [nonMonotoneInsideCounterexample]
    by_cases hi1 : i = 1
    · simp [hi1]
    · by_cases hi23 : i = 2 ∨ i = 3
      · have hNotPair : ({i} : Finset ℕ) ≠ {2, 3} := by
          rcases hi23 with rfl | rfl <;> decide
        simp only [hi1, ↓reduceIte, hi23, hNotPair]
        split_ifs <;> norm_num
      · simp [hi1, hi23]
  have hNotMono : ¬ HasMonotoneDilution nonMonotoneInsideCounterexample.compliance := by
    intro hMono
    have hStep := hMono {2, 3} {1} 2 (by simp)
    have hUnionNe : ({2, 3} ∪ {1} : Finset ℕ) ≠ {2, 3} := by decide
    dsimp only [nonMonotoneInsideCounterexample] at hStep
    simp only [hUnionNe] at hStep
    norm_num at hStep
  have hSolo1 : nonMonotoneInsideCounterexample.soloValue 1 = -9 / 10 := by
    rw [AssortmentModel.soloValue_def, soloValue_def, AssortmentModel.itemValue_def]
    dsimp only [nonMonotoneInsideCounterexample]
    norm_num
  have hNotClosure : 1 ∉ nonMonotoneInsideCounterexample.accretionClosure 3 := by
    rw [AssortmentModel.mem_accretionClosure_iff, hSolo1]
    norm_num
  have hNet123 : nonMonotoneInsideCounterexample.netValue {1, 2, 3} = 151 / 10 := by
    rw [AssortmentModel.netValue_def, netValue_def, grossValue_def, fileCost_def]
    have hNe23 : ({1, 2, 3} : Finset ℕ) ≠ {2, 3} := by decide
    have hSumGross :
        ∑ i ∈ ({1, 2, 3} : Finset ℕ),
            nonMonotoneInsideCounterexample.itemValue i *
              nonMonotoneInsideCounterexample.compliance {1, 2, 3} i =
          1 * (1 / 10) + (10 * (9 / 10) + 10 * (9 / 10)) := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [AssortmentModel.itemValue_def, nonMonotoneInsideCounterexample, hNe23]
    have hSumCost :
        ∑ i ∈ ({1, 2, 3} : Finset ℕ), nonMonotoneInsideCounterexample.tokenCost i =
          (1 : ℝ) + (1 + 1) := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [nonMonotoneInsideCounterexample]
    dsimp only [nonMonotoneInsideCounterexample] at hSumGross hSumCost ⊢
    linarith
  have hOpt123 : nonMonotoneInsideCounterexample.IsOptimalFile 3 3 {1, 2, 3} := by
    refine ⟨⟨?_, ?_⟩, fun S hS ↦ ?_⟩
    · intro x hx
      rw [mem_pool_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · rw [fileCost_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      dsimp only [nonMonotoneInsideCounterexample]
      norm_num
    · by_cases hEq : S = {1, 2, 3}
      · subst hEq
        exact le_rfl
      · change nonMonotoneInsideCounterexample.netValue S ≤
          nonMonotoneInsideCounterexample.netValue {1, 2, 3}
        rw [hNet123]
        exact le_of_lt (nonMonotoneInsideCounterexample_netValue_lt hS.1 hEq)
  have hUnique : ∀ S, nonMonotoneInsideCounterexample.IsOptimalFile 3 3 S → S = {1, 2, 3} := by
    intro S hS
    by_contra hNe
    have hLt := nonMonotoneInsideCounterexample_netValue_lt hS.1.1 hNe
    have hGe := hS.2 {1, 2, 3} hOpt123.1
    change nonMonotoneInsideCounterexample.netValue {1, 2, 3} ≤
      nonMonotoneInsideCounterexample.netValue S at hGe
    rw [hNet123] at hGe
    linarith
  exact ⟨hSingletonLe, hNotMono, hSolo1, hNotClosure, hOpt123, hUnique⟩

/-! ### Proposition A.3 and Lemma A.4: Size Bounds Without Capacity -/

/-- Set of viable file sizes $\mathcal{N} = \{n \ge 0 : \kappa c_{\min} n \le \bar w M(n)\}$
at which compliance mass can pay for the minimum token cost of $n$ items. -/
def viableSizeSet (M : AssortmentModel) : Set ℕ :=
  {n : ℕ | M.tokenPrice * M.cMin * (n : ℝ) ≤ M.maxItemValue * M.complianceMass n}

/-- Definitional unfolding lemma for `viableSizeSet`. -/
theorem viableSizeSet_def (M : AssortmentModel) :
    viableSizeSet M =
      {n : ℕ | M.tokenPrice * M.cMin * (n : ℝ) ≤ M.maxItemValue * M.complianceMass n} :=
  rfl

/-- Membership characterization for `viableSizeSet`. -/
@[simp]
theorem mem_viableSizeSet_iff (M : AssortmentModel) (n : ℕ) :
    n ∈ viableSizeSet M ↔
      M.tokenPrice * M.cMin * (n : ℝ) ≤ M.maxItemValue * M.complianceMass n :=
  Iff.rfl

/-- Zero always belongs to `viableSizeSet M`. -/
theorem zero_mem_viableSizeSet (M : AssortmentModel) : 0 ∈ viableSizeSet M := by
  simp [M.complianceMass_def]

/-- `viableSizeSet M` is always nonempty since $0 \in \mathcal{N}$. -/
theorem viableSizeSet_nonempty (M : AssortmentModel) : (viableSizeSet M).Nonempty :=
  ⟨0, zero_mem_viableSizeSet M⟩

/-- Cumulative maximum compliance mass $M^*(n) = \max_{k \le n} M(k)$. -/
noncomputable def cumMaxComplianceMass (q : Finset ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ (complianceMass q)

/-- Definitional unfolding lemma for `cumMaxComplianceMass`. -/
theorem cumMaxComplianceMass_def (q : Finset ℕ → ℕ → ℝ) (n : ℕ) :
    cumMaxComplianceMass q n =
      (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
        (complianceMass q) :=
  rfl

/-- Every compliance mass $M(k)$ with $k \le n$ is bounded above by $M^*(n)$. -/
theorem le_cumMaxComplianceMass (q : Finset ℕ → ℕ → ℝ) {k n : ℕ} (hk : k ≤ n) :
    complianceMass q k ≤ cumMaxComplianceMass q n :=
  Finset.le_sup' (complianceMass q) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Cumulative maximum compliance mass $M^*(n)$ is monotone in $n$. -/
theorem cumMaxComplianceMass_mono (q : Finset ℕ → ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    cumMaxComplianceMass q m ≤ cumMaxComplianceMass q n :=
  Finset.sup'_le _ _ fun _ hk ↦
    le_cumMaxComplianceMass q (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hmn)

/-- Cumulative maximum compliance mass $M^*(n)$ is nonnegative when $q \ge 0$. -/
theorem nonneg_cumMaxComplianceMass {q : Finset ℕ → ℕ → ℝ} (hq : ∀ S i, 0 ≤ q S i) (n : ℕ) :
    0 ≤ cumMaxComplianceMass q n :=
  le_trans (nonneg_complianceMass hq 0) (le_cumMaxComplianceMass q (Nat.zero_le n))

namespace AssortmentModel

/-- Every file $S$ satisfies $R(S) \le \bar w M(|S|) - \kappa C(S)$. -/
theorem netValue_le_complianceMass (M : AssortmentModel) (S : Finset ℕ) :
    M.netValue S ≤ M.maxItemValue * M.complianceMass S.card - M.tokenPrice * M.fileCost S := by
  have hGrossLe : M.grossValue S ≤ M.maxItemValue * M.complianceMass S.card := by
    have h1 := M.grossValue_le_maxItemValue_mul_totalCompliance S
    have h2 : M.totalCompliance S ≤ M.complianceMass S.card :=
      totalCompliance_le_complianceMass M.compliance_le_one S
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 M.nonneg_maxItemValue)
  rw [netValue_def, Papers.arxiv_2610_11007.netValue_def]
  exact sub_le_sub_right hGrossLe _

/-- Any file $S$ with $R(S) \ge 0$ satisfies $\kappa C(S) \le \bar w M(|S|)$. -/
theorem cost_le_complianceMass (M : AssortmentModel) {S : Finset ℕ} (hS : 0 ≤ M.netValue S) :
    M.tokenPrice * M.fileCost S ≤ M.maxItemValue * M.complianceMass S.card := by
  have hNet := M.netValue_le_complianceMass S
  linarith

/-- Any file $S$ with $R(S) \ge 0$ has $|S| \in \mathcal{N}$. -/
theorem card_mem_viableSizeSet (M : AssortmentModel) {S : Finset ℕ} (hS : 0 ≤ M.netValue S) :
    S.card ∈ viableSizeSet M := by
  rw [mem_viableSizeSet_iff]
  have hCost := M.cost_le_complianceMass hS
  have hCardCost : M.tokenPrice * M.cMin * (S.card : ℝ) ≤ M.tokenPrice * M.fileCost S := by
    calc
      M.tokenPrice * M.cMin * (S.card : ℝ)
          = M.tokenPrice * ((S.card : ℝ) * M.cMin) := by ring
      _ ≤ M.tokenPrice * M.fileCost S :=
          mul_le_mul_of_nonneg_left (M.card_mul_cMin_le_fileCost S) (le_of_lt M.tokenPrice_pos)
  exact le_trans hCardCost hCost

/-- Under bounded average compliance, the viable size set $\mathcal{N}$ is finite. -/
theorem finite_viableSizeSet {M : AssortmentModel} (hBdd : HasBoundedAvgCompliance M) :
    (viableSizeSet M).Finite := by
  by_cases hw : 0 < M.maxItemValue
  · obtain ⟨c, hcLt, hEv⟩ := exists_lt_breakEven_eventually_le hw hBdd
    rw [Filter.eventually_atTop] at hEv
    obtain ⟨N₀, hN₀⟩ := hEv
    refine Set.Finite.subset (Finset.finite_toSet (Finset.range (max N₀ 1))) ?_
    intro n hn
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hGe
    push Not at hGe
    have hnGeN₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) hGe
    have hnGeOne : 1 ≤ n := le_trans (le_max_right N₀ 1) hGe
    have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hnGeOne
    have hMassLe : M.complianceMass n ≤ c * (n : ℝ) := hN₀ n hnGeN₀
    have hStrictMass : M.complianceMass n < M.breakEvenComplianceReal * (n : ℝ) :=
      lt_of_le_of_lt hMassLe (mul_lt_mul_of_pos_right hcLt hnPos)
    have hStrictProd :
        M.maxItemValue * M.complianceMass n <
          M.maxItemValue * (M.breakEvenComplianceReal * (n : ℝ)) :=
      mul_lt_mul_of_pos_left hStrictMass hw
    have hEqProd :
        M.maxItemValue * (M.breakEvenComplianceReal * (n : ℝ)) =
          M.tokenPrice * M.cMin * (n : ℝ) := by
      rw [breakEvenComplianceReal_def]
      have hwNe : M.maxItemValue ≠ 0 := ne_of_gt hw
      field_simp
    rw [mem_viableSizeSet_iff] at hn
    linarith
  · have hwEq : M.maxItemValue = 0 := le_antisymm (not_lt.mp hw) M.nonneg_maxItemValue
    refine Set.Finite.subset (Set.finite_singleton 0) ?_
    intro n hn
    rw [Set.mem_singleton_iff]
    by_contra hnNe
    have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnNe)
    have hProdPos : 0 < M.tokenPrice * M.cMin * (n : ℝ) :=
      mul_pos (mul_pos M.tokenPrice_pos M.cMin_pos) hnPos
    rw [mem_viableSizeSet_iff, hwEq, zero_mul] at hn
    linarith

/-- Under bounded average compliance, $\bar n = \max \mathcal{N} = \sup \mathcal{N}$ belongs to
$\mathcal{N}$. -/
theorem sSup_viableSizeSet_mem {M : AssortmentModel} (hBdd : HasBoundedAvgCompliance M) :
    sSup (viableSizeSet M) ∈ viableSizeSet M :=
  Nat.sSup_mem (viableSizeSet_nonempty M) (finite_viableSizeSet hBdd).bddAbove

/-- Under bounded average compliance, every $n \in \mathcal{N}$ satisfies $n \le \bar n$. -/
theorem le_sSup_viableSizeSet {M : AssortmentModel} (hBdd : HasBoundedAvgCompliance M)
    {n : ℕ} (hn : n ∈ viableSizeSet M) :
    n ≤ sSup (viableSizeSet M) :=
  le_csSup (finite_viableSizeSet hBdd).bddAbove hn

/-- Under bounded average compliance, every file $S$ with $R(S) \ge 0$ satisfies
$|S| \le \bar n$. -/
theorem card_le_sSup_viableSizeSet {M : AssortmentModel} (hBdd : HasBoundedAvgCompliance M)
    {S : Finset ℕ} (hS : 0 ≤ M.netValue S) :
    S.card ≤ sSup (viableSizeSet M) :=
  le_sSup_viableSizeSet hBdd (M.card_mem_viableSizeSet hS)

/-- Under bounded average compliance, every file $S$ with $R(S) \ge 0$ satisfies
$C(S) \le \bar w M^*(\bar n) / \kappa$. -/
theorem fileCost_le_cumMaxComplianceMass {M : AssortmentModel} (hBdd : HasBoundedAvgCompliance M)
    {S : Finset ℕ} (hS : 0 ≤ M.netValue S) :
    M.fileCost S ≤
      M.maxItemValue * cumMaxComplianceMass M.compliance (sSup (viableSizeSet M)) /
        M.tokenPrice := by
  have hCost := M.cost_le_complianceMass hS
  have hCardLe : S.card ≤ sSup (viableSizeSet M) := M.card_le_sSup_viableSizeSet hBdd hS
  have hMassLe :
      M.complianceMass S.card ≤ cumMaxComplianceMass M.compliance (sSup (viableSizeSet M)) :=
    le_cumMaxComplianceMass M.compliance hCardLe
  have hProdLe :
      M.tokenPrice * M.fileCost S ≤
        M.maxItemValue * cumMaxComplianceMass M.compliance (sSup (viableSizeSet M)) :=
    le_trans hCost (mul_le_mul_of_nonneg_left hMassLe M.nonneg_maxItemValue)
  exact (le_div_iff₀' M.tokenPrice_pos).mpr hProdLe

/-- Under bounded average compliance, if $B \ge \bar w M^*(\bar n) / \kappa$, then capped optima
coincide with uncapped optima. -/
theorem isOptimalFile_iff_isUncappedOptimalFile_of_hasBoundedAvgCompliance
    {M : AssortmentModel} (hBdd : HasBoundedAvgCompliance M)
    {B : ℝ}
    (hBudget :
      M.maxItemValue * cumMaxComplianceMass M.compliance (sSup (viableSizeSet M)) / M.tokenPrice ≤
        B)
    (N : ℕ) (S : Finset ℕ) :
    M.IsOptimalFile B N S ↔ M.IsUncappedOptimalFile N S := by
  have hCumNonneg : 0 ≤ cumMaxComplianceMass M.compliance (sSup (viableSizeSet M)) :=
    nonneg_cumMaxComplianceMass M.compliance_nonneg _
  have hBNonneg : 0 ≤ B :=
    le_trans (div_nonneg (mul_nonneg M.nonneg_maxItemValue hCumNonneg)
      (le_of_lt M.tokenPrice_pos)) hBudget
  constructor
  · intro hOpt
    refine ⟨hOpt.1.1, fun S' hS'Sub ↦ ?_⟩
    by_cases hNonneg : 0 ≤ M.netValue S'
    · exact hOpt.2 S' ⟨hS'Sub, le_trans (M.fileCost_le_cumMaxComplianceMass hBdd hNonneg) hBudget⟩
    · exact le_trans (le_of_lt (not_le.mp hNonneg)) (hOpt.nonneg_netValue hBNonneg)
  · intro hUncap
    exact ⟨⟨hUncap.1,
      le_trans (M.fileCost_le_cumMaxComplianceMass hBdd hUncap.nonneg_netValue) hBudget⟩,
      fun S' hS' ↦ hUncap.2 S' hS'.1⟩

/-- Every optimal file $S^\star$ for $B \ge 0$ has $|S^\star| \in \mathcal{N}$. -/
theorem IsOptimalFile.card_mem_viableSizeSet {M : AssortmentModel} {B : ℝ} (hB : 0 ≤ B)
    {N : ℕ} {SStar : Finset ℕ} (hSStar : M.IsOptimalFile B N SStar) :
    SStar.card ∈ viableSizeSet M :=
  M.card_mem_viableSizeSet (hSStar.nonneg_netValue hB)

/-- Under bounded average compliance, every optimal file $S^\star$ for $B \ge 0$ satisfies
$|S^\star| \le \bar n$. -/
theorem IsOptimalFile.card_le_sSup_viableSizeSet {M : AssortmentModel}
    (hBdd : HasBoundedAvgCompliance M) {B : ℝ} (hB : 0 ≤ B)
    {N : ℕ} {SStar : Finset ℕ} (hSStar : M.IsOptimalFile B N SStar) :
    SStar.card ≤ sSup (viableSizeSet M) :=
  M.card_le_sSup_viableSizeSet hBdd (hSStar.nonneg_netValue hB)

/-- Under bounded average compliance, every optimal file $S^\star$ for $B \ge 0$ satisfies
$C(S^\star) \le \bar w M^*(\bar n) / \kappa$. -/
theorem IsOptimalFile.fileCost_le_cumMaxComplianceMass {M : AssortmentModel}
    (hBdd : HasBoundedAvgCompliance M) {B : ℝ} (hB : 0 ≤ B)
    {N : ℕ} {SStar : Finset ℕ} (hSStar : M.IsOptimalFile B N SStar) :
    M.fileCost SStar ≤
      M.maxItemValue * cumMaxComplianceMass M.compliance (sSup (viableSizeSet M)) / M.tokenPrice :=
  M.fileCost_le_cumMaxComplianceMass hBdd (hSStar.nonneg_netValue hB)

end AssortmentModel

/-- Under monotone dilution (with $q \le 1$), average compliance mass $M(n) / n$ is
nonincreasing for $n \ge 1$. -/
theorem complianceMass_div_succ_le {q : Finset ℕ → ℕ → ℝ}
    (hqLeOne : ∀ S i, q S i ≤ 1) (hq : HasMonotoneDilution q) {n : ℕ} (hn : 1 ≤ n) :
    complianceMass q (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ complianceMass q n / (n : ℝ) := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1Pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [div_le_div_iff₀ hn1Pos hnPos]
  have hMassLe :
      complianceMass q (n + 1) ≤ complianceMass q n * ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    refine complianceMass_le_of_forall fun S' hCard ↦ ?_
    have hNonempty : S'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hjS', hjMin⟩ := Finset.exists_min_image S' (q S') hNonempty
    have hEraseCard : (S'.erase j).card = n := by
      rw [Finset.card_erase_of_mem hjS', hCard]
      omega
    have hRestLeErase :
        ∑ i ∈ S'.erase j, q S' i ≤ totalCompliance q (S'.erase j) := by
      rw [totalCompliance_def]
      exact Finset.sum_le_sum fun i hi ↦ hq.erase_le S' j hi
    have hEraseLeMass : totalCompliance q (S'.erase j) ≤ complianceMass q n := by
      rw [← hEraseCard]
      exact totalCompliance_le_complianceMass hqLeOne (S'.erase j)
    have hRestLeMass : ∑ i ∈ S'.erase j, q S' i ≤ complianceMass q n :=
      le_trans hRestLeErase hEraseLeMass
    have hMinMulLe : (n : ℝ) * q S' j ≤ ∑ i ∈ S'.erase j, q S' i := by
      calc
        (n : ℝ) * q S' j = ∑ _i ∈ S'.erase j, q S' j := by simp [hEraseCard]
        _ ≤ ∑ i ∈ S'.erase j, q S' i :=
            Finset.sum_le_sum fun i hi ↦ hjMin i (Finset.erase_subset j S' hi)
    have hTotalSplit :
        totalCompliance q S' = q S' j + ∑ i ∈ S'.erase j, q S' i := by
      rw [totalCompliance_def]
      exact (Finset.add_sum_erase S' (q S') hjS').symm
    have hMulTotal :
        (n : ℝ) * totalCompliance q S' ≤ ((n + 1 : ℕ) : ℝ) * complianceMass q n := by
      have hCastSucc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hTotalSplit, hCastSucc]
      nlinarith
    rw [le_div_iff₀ hnPos]
    linarith
  exact (le_div_iff₀ hnPos).mp hMassLe

/-- Under monotone dilution (with $q \le 1$), for all $1 \le m \le n$,
$M(n) / n \le M(m) / m$. -/
theorem complianceMass_div_le_of_le {q : Finset ℕ → ℕ → ℝ}
    (hqLeOne : ∀ S i, q S i ≤ 1) (hq : HasMonotoneDilution q) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    complianceMass q n / (n : ℝ) ≤ complianceMass q m / (m : ℝ) := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hk ih =>
    exact le_trans (complianceMass_div_succ_le hqLeOne hq (le_trans hm hk)) ih

/-- Under monotone dilution, when $\bar w > 0$, `HasBoundedAvgCompliance M` holds iff
$M(n_1) < \rho n_1$ for some $n_1 \ge 1$. -/
theorem hasBoundedAvgCompliance_iff_exists_lt_real {M : AssortmentModel}
    (hq : HasMonotoneDilution M.compliance) (hw : 0 < M.maxItemValue) :
    HasBoundedAvgCompliance M ↔
      ∃ n₁ ≥ 1, M.complianceMass n₁ < M.breakEvenComplianceReal * (n₁ : ℝ) := by
  constructor
  · intro hBdd
    obtain ⟨c, hcLt, hEv⟩ := exists_lt_breakEven_eventually_le hw hBdd
    rw [Filter.eventually_atTop] at hEv
    obtain ⟨N₀, hN₀⟩ := hEv
    refine ⟨max N₀ 1, le_max_right N₀ 1, ?_⟩
    have hnPos : (0 : ℝ) < (max N₀ 1 : ℕ) := Nat.cast_pos.mpr (le_max_right N₀ 1)
    exact lt_of_le_of_lt (hN₀ _ (le_max_left N₀ 1)) (mul_lt_mul_of_pos_right hcLt hnPos)
  · rintro ⟨n₁, hn₁, hLt⟩
    rw [hasBoundedAvgCompliance_iff_real hw]
    have hn₁Pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
    set c : ℝ := M.complianceMass n₁ / (n₁ : ℝ)
    have hcLt : c < M.breakEvenComplianceReal := (div_lt_iff₀ hn₁Pos).mpr hLt
    have hEv : ∀ᶠ n : ℕ in Filter.atTop,
        (M.complianceMass n / (n : ℝ) : EReal) ≤ (c : EReal) := by
      filter_upwards [Filter.eventually_ge_atTop n₁] with n hn
      have hDivLe : M.complianceMass n / (n : ℝ) ≤ c :=
        complianceMass_div_le_of_le M.compliance_le_one hq hn₁ hn
      exact EReal.coe_le_coe_iff.mpr hDivLe
    have hLimLe :
        Filter.limsup
          (fun n : ℕ ↦ (complianceMass M.compliance n / (n : ℝ) : EReal))
          Filter.atTop ≤ (c : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault) hEv
    exact lt_of_le_of_lt hLimLe (EReal.coe_lt_coe_iff.mpr hcLt)

/-- Under monotone dilution, `HasBoundedAvgCompliance M` holds iff $M(n_1) < \rho n_1$ in
`ℝ≥0∞` for some $n_1 \ge 1$. -/
theorem hasBoundedAvgCompliance_iff_exists_lt {M : AssortmentModel}
    (hq : HasMonotoneDilution M.compliance) :
    HasBoundedAvgCompliance M ↔
      ∃ n₁ ≥ 1,
        ENNReal.ofReal (M.complianceMass n₁) < M.breakEvenCompliance * (n₁ : ℝ≥0∞) := by
  by_cases hw : 0 < M.maxItemValue
  · rw [hasBoundedAvgCompliance_iff_exists_lt_real hq hw]
    refine exists_congr fun n₁ ↦ and_congr_right fun hn₁ ↦ ?_
    have hn₁Pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
    have hRhoPos : 0 < M.breakEvenComplianceReal := M.breakEvenComplianceReal_pos hw
    rw [M.breakEvenCompliance_of_pos hw]
    have hCast : (n₁ : ℝ≥0∞) = ENNReal.ofReal (n₁ : ℝ) := by simp
    rw [hCast, ← ENNReal.ofReal_mul (le_of_lt hRhoPos)]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hRhoPos hn₁Pos)).symm
  · have hwEq : M.maxItemValue = 0 := le_antisymm (not_lt.mp hw) M.nonneg_maxItemValue
    constructor
    · intro _
      refine ⟨1, le_rfl, ?_⟩
      rw [M.breakEvenCompliance_of_eq_zero hwEq]
      simp [ENNReal.ofReal_lt_top]
    · intro _
      rw [hasBoundedAvgCompliance_def, M.breakEvenCompliance_of_eq_zero hwEq]
      have hEv : ∀ᶠ n : ℕ in Filter.atTop,
          (complianceMass M.compliance n / (n : ℝ) : EReal) ≤ (1 : EReal) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hMassLe : complianceMass M.compliance n ≤ n :=
          complianceMass_le_card M.compliance_le_one n
        exact EReal.coe_le_coe_iff.mpr ((div_le_one hnPos).mpr hMassLe)
      have hLimLe :
          Filter.limsup
            (fun n : ℕ ↦ (complianceMass M.compliance n / (n : ℝ) : EReal))
            Filter.atTop ≤ (1 : EReal) :=
        Filter.limsup_le_of_le (by isBoundedDefault) hEv
      exact lt_of_le_of_lt hLimLe (EReal.coe_lt_top 1)

/-- Under monotone dilution, if $k \le n$ and $n \in \mathcal{N}$, then $k \in \mathcal{N}$. -/
theorem viableSizeSet_downward_closed {M : AssortmentModel}
    (hq : HasMonotoneDilution M.compliance) {k n : ℕ} (hkn : k ≤ n)
    (hn : n ∈ viableSizeSet M) :
    k ∈ viableSizeSet M := by
  rcases Nat.eq_zero_or_pos k with rfl | hkPos
  · exact zero_mem_viableSizeSet M
  · have hnPos : 1 ≤ n := le_trans hkPos hkn
    have hkRealPos : (0 : ℝ) < k := Nat.cast_pos.mpr hkPos
    have hnRealPos : (0 : ℝ) < n := Nat.cast_pos.mpr hnPos
    rw [mem_viableSizeSet_iff] at hn ⊢
    have hDivMass :
        M.complianceMass n / (n : ℝ) ≤ M.complianceMass k / (k : ℝ) :=
      complianceMass_div_le_of_le M.compliance_le_one hq hkPos hkn
    have hDivCost : M.tokenPrice * M.cMin ≤ M.maxItemValue * (M.complianceMass n / (n : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hnRealPos]
      exact hn
    have hDivCostK :
        M.tokenPrice * M.cMin ≤ M.maxItemValue * (M.complianceMass k / (k : ℝ)) :=
      le_trans hDivCost (mul_le_mul_of_nonneg_left hDivMass M.nonneg_maxItemValue)
    rw [mul_div_assoc', le_div_iff₀ hkRealPos] at hDivCostK
    exact hDivCostK

/-- Under monotone dilution and bounded average compliance,
$\mathcal{N} = \{0, 1, \dots, \bar n\}$. -/
theorem viableSizeSet_eq_Iic {M : AssortmentModel}
    (hq : HasMonotoneDilution M.compliance) (hBdd : HasBoundedAvgCompliance M) :
    viableSizeSet M = Set.Iic (sSup (viableSizeSet M)) := by
  ext k
  rw [Set.mem_Iic]
  exact ⟨fun hk ↦ M.le_sSup_viableSizeSet hBdd hk,
    fun hk ↦ viableSizeSet_downward_closed hq hk (M.sSup_viableSizeSet_mem hBdd)⟩

/-- Non-monotone model where $\mathcal{N} = \{0, 3\}$ is not an interval and $R(S) = 3/2$
for $|S| = 3$, showing monotone dilution is required for downward closure of $\mathcal{N}$. -/
noncomputable def nonMonotoneViableSizesModel : AssortmentModel where
  tokenCost := fun _ ↦ 1
  cMin := 1
  relevanceProb := fun _ ↦ 1
  conditionalGain := fun _ ↦ 1
  compliance := fun S _ ↦
    if S.card ≤ 2 then 1 / 10 else if S.card = 3 then 9 / 10 else 0
  tokenPrice := 2 / 5
  cMin_pos := by norm_num
  cMin_le := fun _ ↦ le_rfl
  relevanceProb_nonneg := fun _ ↦ by norm_num
  relevanceProb_le_one := fun _ ↦ le_rfl
  compliance_nonneg := fun S _ ↦ by
    split_ifs <;> norm_num
  compliance_lt_one := fun S _ ↦ by
    split_ifs <;> norm_num
  tokenPrice_pos := by norm_num
  bddAbove_itemValue := ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩

/-- In `nonMonotoneViableSizesModel`, monotone dilution fails, $\mathcal{N} = \{0, 3\}$, and
every $3$-item file has net value $3/2$. -/
theorem nonMonotoneViableSizesModel_spec :
    ¬ HasMonotoneDilution nonMonotoneViableSizesModel.compliance ∧
      viableSizeSet nonMonotoneViableSizesModel = {0, 3} ∧
      ∀ S : Finset ℕ, S.card = 3 → nonMonotoneViableSizesModel.netValue S = 3 / 2 := by
  let qFun : ℕ → ℝ := fun n ↦ if n ≤ 2 then 1 / 10 else if n = 3 then 9 / 10 else 0
  have hMassEq : ∀ n : ℕ, nonMonotoneViableSizesModel.complianceMass n = (n : ℝ) * qFun n := by
    intro n
    rw [AssortmentModel.complianceMass_def]
    refine le_antisymm ?_ ?_
    · refine complianceMass_le_of_forall fun S hCard ↦ ?_
      rw [totalCompliance_def]
      have hConst : ∀ i ∈ S, nonMonotoneViableSizesModel.compliance S i = qFun n := by
        intro i _
        dsimp only [nonMonotoneViableSizesModel, qFun]
        rw [hCard]
      rw [Finset.sum_congr rfl hConst, Finset.sum_const, nsmul_eq_mul, hCard]
    · have hLe := totalCompliance_le_complianceMass
        nonMonotoneViableSizesModel.compliance_le_one (Finset.range n)
      have hCardRange : (Finset.range n).card = n := Finset.card_range n
      have hConst : ∀ i ∈ Finset.range n,
          nonMonotoneViableSizesModel.compliance (Finset.range n) i = qFun n := by
        intro i _
        dsimp only [nonMonotoneViableSizesModel, qFun]
        rw [hCardRange]
      rw [totalCompliance_def, Finset.sum_congr rfl hConst, Finset.sum_const, nsmul_eq_mul,
        hCardRange] at hLe
      exact hLe
  have hNotMono : ¬ HasMonotoneDilution nonMonotoneViableSizesModel.compliance := by
    intro hMono
    have hStep := hMono {1, 2} {3} 1 (by simp)
    have hCard12 : ({1, 2} : Finset ℕ).card = 2 := by decide
    have hCard123 : ({1, 2} ∪ {3} : Finset ℕ).card = 3 := by decide
    dsimp only [nonMonotoneViableSizesModel] at hStep
    rw [hCard12, hCard123] at hStep
    norm_num at hStep
  have hViable : viableSizeSet nonMonotoneViableSizesModel = {0, 3} := by
    ext n
    rw [mem_viableSizeSet_iff, hMassEq n]
    have hMaxW : nonMonotoneViableSizesModel.maxItemValue = 1 := by
      rw [AssortmentModel.maxItemValue_def]
      have hSup : (⨆ i, nonMonotoneViableSizesModel.itemValue i) = 1 :=
        le_antisymm
          (ciSup_le fun _ ↦ by
            rw [AssortmentModel.itemValue_def]; dsimp only [nonMonotoneViableSizesModel]; norm_num)
          (le_ciSup_of_le nonMonotoneViableSizesModel.bddAbove_itemValue 0 (by
            rw [AssortmentModel.itemValue_def]; dsimp only [nonMonotoneViableSizesModel]; norm_num))
      rw [hSup]
      norm_num
    rw [hMaxW]
    dsimp only [nonMonotoneViableSizesModel, qFun]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases le_or_gt n 2 with hn2 | hn2
    · have hn012 : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hn012 with rfl | rfl | rfl <;> norm_num
    · by_cases hn3 : n = 3
      · subst hn3
        norm_num
      · have hn4Real : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
        have hNotLe2 : ¬ (n ≤ 2) := by omega
        simp only [hNotLe2, ↓reduceIte, hn3, mul_zero, mul_one]
        constructor
        · intro hLe
          linarith
        · rintro (rfl | hFalse)
          · omega
          · exact False.elim hFalse
  have hNet3 : ∀ S : Finset ℕ, S.card = 3 → nonMonotoneViableSizesModel.netValue S = 3 / 2 := by
    intro S hCard
    rw [AssortmentModel.netValue_def, netValue_def, grossValue_def, fileCost_def]
    have hGross :
        ∑ i ∈ S, nonMonotoneViableSizesModel.itemValue i *
            nonMonotoneViableSizesModel.compliance S i =
          (3 : ℝ) * (9 / 10) := by
      have hTerm : ∀ i ∈ S,
          nonMonotoneViableSizesModel.itemValue i *
            nonMonotoneViableSizesModel.compliance S i = 9 / 10 := fun i _ ↦ by
        rw [AssortmentModel.itemValue_def]
        dsimp only [nonMonotoneViableSizesModel]
        rw [hCard]
        norm_num
      rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul, hCard]
      norm_num
    have hCost : ∑ i ∈ S, nonMonotoneViableSizesModel.tokenCost i = 3 := by
      dsimp only [nonMonotoneViableSizesModel]
      simp [hCard]
    rw [hGross, hCost]
    dsimp only [nonMonotoneViableSizesModel]
    norm_num
  exact ⟨hNotMono, hViable, hNet3⟩

/-- Boundary model showing strict inequality in `HasBoundedAvgCompliance` cannot be relaxed:
with identical items of value $w_i = 1$, cost $c_i = 1$, price $\kappa = 1/2$ ($\rho = 1/2$),
and compliance $q_i(S) = 1/2 + 1 / (4(|S| + 1)^2)$, monotone dilution holds, $M(n)/n \to \rho$,
every candidate is in $S_N^{\mathrm{acc}}$, and $R(S_N^{\mathrm{acc}}) \to 0$ while
$R(S^\star_N) = 1/16$ for $B \ge 1$ and $N \ge 1$. -/
noncomputable def boundaryAvgComplianceModel : AssortmentModel where
  tokenCost := fun _ ↦ 1
  cMin := 1
  relevanceProb := fun _ ↦ 1
  conditionalGain := fun _ ↦ 1
  compliance := fun S _ ↦ 1 / 2 + 1 / (4 * ((S.card : ℝ) + 1) ^ 2)
  tokenPrice := 1 / 2
  cMin_pos := by norm_num
  cMin_le := fun _ ↦ le_rfl
  relevanceProb_nonneg := fun _ ↦ by norm_num
  relevanceProb_le_one := fun _ ↦ le_rfl
  compliance_nonneg := fun S _ ↦ by positivity
  compliance_lt_one := fun S _ ↦ by
    have hDen : (4 : ℝ) ≤ 4 * ((S.card : ℝ) + 1) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (S.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
      nlinarith
    have hFrac : 1 / (4 * ((S.card : ℝ) + 1) ^ 2) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hDen
    linarith
  tokenPrice_pos := by norm_num
  bddAbove_itemValue := ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩

private theorem boundaryAvgComplianceModel_complianceMass (n : ℕ) :
    boundaryAvgComplianceModel.complianceMass n =
      (n : ℝ) * (1 / 2 + 1 / (4 * ((n : ℝ) + 1) ^ 2)) := by
  rw [AssortmentModel.complianceMass_def]
  refine le_antisymm ?_ ?_
  · refine complianceMass_le_of_forall fun S hCard ↦ ?_
    rw [totalCompliance_def]
    have hConst : ∀ i ∈ S,
        boundaryAvgComplianceModel.compliance S i =
          1 / 2 + 1 / (4 * ((n : ℝ) + 1) ^ 2) := fun i _ ↦ by
      dsimp only [boundaryAvgComplianceModel]
      rw [hCard]
    rw [Finset.sum_congr rfl hConst, Finset.sum_const, nsmul_eq_mul, hCard]
  · have hLe := totalCompliance_le_complianceMass
      boundaryAvgComplianceModel.compliance_le_one (Finset.range n)
    have hCardRange : (Finset.range n).card = n := Finset.card_range n
    have hConst : ∀ i ∈ Finset.range n,
        boundaryAvgComplianceModel.compliance (Finset.range n) i =
          1 / 2 + 1 / (4 * ((n : ℝ) + 1) ^ 2) := fun i _ ↦ by
      dsimp only [boundaryAvgComplianceModel]
      rw [hCardRange]
    rw [totalCompliance_def, Finset.sum_congr rfl hConst, Finset.sum_const, nsmul_eq_mul,
      hCardRange] at hLe
    exact hLe

private theorem boundaryAvgComplianceModel_netValue (S : Finset ℕ) :
    boundaryAvgComplianceModel.netValue S =
      (S.card : ℝ) / (4 * ((S.card : ℝ) + 1) ^ 2) := by
  rw [AssortmentModel.netValue_def, netValue_def, grossValue_def, fileCost_def]
  have hGross :
      ∑ i ∈ S, boundaryAvgComplianceModel.itemValue i *
          boundaryAvgComplianceModel.compliance S i =
        (S.card : ℝ) * (1 / 2 + 1 / (4 * ((S.card : ℝ) + 1) ^ 2)) := by
    have hTerm : ∀ i ∈ S,
        boundaryAvgComplianceModel.itemValue i *
          boundaryAvgComplianceModel.compliance S i =
          1 / 2 + 1 / (4 * ((S.card : ℝ) + 1) ^ 2) := fun i _ ↦ by
      rw [AssortmentModel.itemValue_def]
      dsimp only [boundaryAvgComplianceModel]
      ring
    rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul]
  have hCost : ∑ i ∈ S, boundaryAvgComplianceModel.tokenCost i = (S.card : ℝ) := by
    dsimp only [boundaryAvgComplianceModel]
    simp
  rw [hGross, hCost]
  dsimp only [boundaryAvgComplianceModel]
  ring

/-- Properties of `boundaryAvgComplianceModel`: monotone dilution holds, $M(n)/n \to \rho$
with `¬ HasBoundedAvgCompliance`, $S_N^{\mathrm{acc}} = [N]$, $R(S_N^{\mathrm{acc}}) \to 0$,
and $R(S^\star_N) = 1/16$ for $B \ge 1$ and $N \ge 1$. -/
theorem boundaryAvgComplianceModel_spec :
    HasMonotoneDilution boundaryAvgComplianceModel.compliance ∧
      Filter.Tendsto
        (fun n : ℕ ↦ boundaryAvgComplianceModel.complianceMass n / (n : ℝ))
        Filter.atTop (nhds boundaryAvgComplianceModel.breakEvenComplianceReal) ∧
      ¬ HasBoundedAvgCompliance boundaryAvgComplianceModel ∧
      (∀ N, boundaryAvgComplianceModel.accretionFile N = pool N) ∧
      Filter.Tendsto
        (fun N ↦ boundaryAvgComplianceModel.netValue
          (boundaryAvgComplianceModel.accretionFile N))
        Filter.atTop (nhds 0) ∧
      ∀ {B : ℝ}, 1 ≤ B → ∀ {N : ℕ}, 1 ≤ N → ∀ {SStar : Finset ℕ},
        boundaryAvgComplianceModel.IsOptimalFile B N SStar →
          boundaryAvgComplianceModel.netValue SStar = 1 / 16 := by
  have hMono : HasMonotoneDilution boundaryAvgComplianceModel.compliance := by
    intro S T i _
    dsimp only [boundaryAvgComplianceModel]
    have hCard : S.card ≤ (S ∪ T).card := Finset.card_le_card Finset.subset_union_left
    have hCardR : (S.card : ℝ) ≤ ((S ∪ T).card : ℝ) := Nat.cast_le.mpr hCard
    have hDenPos : 0 < 4 * ((S.card : ℝ) + 1) ^ 2 := by positivity
    have hDenLe : 4 * ((S.card : ℝ) + 1) ^ 2 ≤ 4 * (((S ∪ T).card : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
    linarith [one_div_le_one_div_of_le hDenPos hDenLe]
  have hMaxW : boundaryAvgComplianceModel.maxItemValue = 1 := by
    rw [AssortmentModel.maxItemValue_def]
    have hSup : (⨆ i, boundaryAvgComplianceModel.itemValue i) = 1 :=
      le_antisymm
        (ciSup_le fun _ ↦ by
          rw [AssortmentModel.itemValue_def]; dsimp only [boundaryAvgComplianceModel]; norm_num)
        (le_ciSup_of_le boundaryAvgComplianceModel.bddAbove_itemValue 0 (by
          rw [AssortmentModel.itemValue_def]; dsimp only [boundaryAvgComplianceModel]; norm_num))
    rw [hSup]
    norm_num
  have hRho : boundaryAvgComplianceModel.breakEvenComplianceReal = 1 / 2 := by
    rw [AssortmentModel.breakEvenComplianceReal_def, hMaxW]
    dsimp only [boundaryAvgComplianceModel]
    norm_num
  have hTendstoMass :
      Filter.Tendsto
        (fun n : ℕ ↦ boundaryAvgComplianceModel.complianceMass n / (n : ℝ))
        Filter.atTop (nhds boundaryAvgComplianceModel.breakEvenComplianceReal) := by
    rw [hRho, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans (le_max_right N 1) hn)
    have hNPos : (0 : ℝ) < N := lt_trans (one_div_pos.mpr hε) hN
    have hNLe : (N : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_left N 1) hn)
    rw [boundaryAvgComplianceModel_complianceMass n, mul_div_cancel_left₀ _ (ne_of_gt hnPos),
      Real.dist_eq]
    have hDiff :
        (1 / 2 + 1 / (4 * ((n : ℝ) + 1) ^ 2)) - 1 / 2 =
          1 / (4 * ((n : ℝ) + 1) ^ 2) := by ring
    rw [hDiff, abs_of_pos (by positivity)]
    have hFracLt : 1 / (4 * ((n : ℝ) + 1) ^ 2) < 1 / (n : ℝ) :=
      one_div_lt_one_div_of_lt hnPos (by nlinarith)
    exact lt_trans hFracLt
      (lt_of_le_of_lt (one_div_le_one_div_of_le hNPos hNLe) ((one_div_lt hε hNPos).mp hN))
  have hNotBdd : ¬ HasBoundedAvgCompliance boundaryAvgComplianceModel := by
    intro hBdd
    have hwPos : 0 < boundaryAvgComplianceModel.maxItemValue := by rw [hMaxW]; norm_num
    obtain ⟨c, hcLt, hEv⟩ := exists_lt_breakEven_eventually_le hwPos hBdd
    rw [Filter.eventually_atTop] at hEv
    obtain ⟨N₀, hN₀⟩ := hEv
    have hnPos : (0 : ℝ) < (max N₀ 1 : ℕ) := Nat.cast_pos.mpr (le_max_right N₀ 1)
    have hLe := hN₀ (max N₀ 1) (le_max_left N₀ 1)
    rw [← AssortmentModel.complianceMass_def,
      boundaryAvgComplianceModel_complianceMass (max N₀ 1)] at hLe
    rw [hRho] at hcLt
    have hTailPos : (0 : ℝ) < 1 / (4 * (((max N₀ 1 : ℕ) : ℝ) + 1) ^ 2) := by positivity
    nlinarith
  have hAccEq : ∀ N, boundaryAvgComplianceModel.accretionFile N = pool N := by
    intro N
    ext i
    have hSoloPos : 0 < boundaryAvgComplianceModel.soloValue i := by
      rw [AssortmentModel.soloValue_def, soloValue_def, AssortmentModel.itemValue_def]
      dsimp only [boundaryAvgComplianceModel]
      rw [Finset.card_singleton, Nat.cast_one]
      norm_num
    simp only [AssortmentModel.mem_accretionFile_iff, hSoloPos, and_true]
  have hTendstoAcc :
      Filter.Tendsto
        (fun N ↦ boundaryAvgComplianceModel.netValue
          (boundaryAvgComplianceModel.accretionFile N))
        Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    rw [hAccEq n, boundaryAvgComplianceModel_netValue (pool n), card_pool, Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity)]
    have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans (le_max_right N 1) hn)
    have hNPos : (0 : ℝ) < N := lt_trans (one_div_pos.mpr hε) hN
    have hNLe : (N : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_left N 1) hn)
    have hFracLt : (n : ℝ) / (4 * ((n : ℝ) + 1) ^ 2) < 1 / (n : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hnPos]
      nlinarith
    exact lt_trans hFracLt
      (lt_of_le_of_lt (one_div_le_one_div_of_le hNPos hNLe) ((one_div_lt hε hNPos).mp hN))
  have hOptVal : ∀ {B : ℝ}, 1 ≤ B → ∀ {N : ℕ}, 1 ≤ N → ∀ {SStar : Finset ℕ},
      boundaryAvgComplianceModel.IsOptimalFile B N SStar →
        boundaryAvgComplianceModel.netValue SStar = 1 / 16 := by
    intro B hB N hN SStar hSStar
    have hFeas1 : boundaryAvgComplianceModel.IsFeasibleFile B N {1} := by
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact mem_pool_iff.mpr ⟨le_rfl, hN⟩
      · rw [fileCost_singleton]
        exact hB
    have hGe116 : 1 / 16 ≤ boundaryAvgComplianceModel.netValue SStar := by
      have hNet1 : boundaryAvgComplianceModel.netValue {1} = 1 / 16 := by
        rw [boundaryAvgComplianceModel_netValue {1}, Finset.card_singleton, Nat.cast_one]
        norm_num
      have hLe := hSStar.2 {1} hFeas1
      change boundaryAvgComplianceModel.netValue {1} ≤
        boundaryAvgComplianceModel.netValue SStar at hLe
      linarith
    have hLe116 : boundaryAvgComplianceModel.netValue SStar ≤ 1 / 16 := by
      rw [boundaryAvgComplianceModel_netValue SStar, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hSq : 0 ≤ 4 * ((SStar.card : ℝ) - 1) ^ 2 := by positivity
      linarith
    linarith
  exact ⟨hMono, hTendstoMass, hNotBdd, hAccEq, hTendstoAcc, hOptVal⟩

/-! ### Proposition A.5: Load Bound on Optima -/

namespace SharedDilutionModel

/-- Supremum intrinsic compliance $\bar\theta = \sup_i \theta_i$. -/
noncomputable def supIntrinsic (M : SharedDilutionModel) : ℝ :=
  ⨆ i, M.intrinsicCompliance i

/-- Definitional unfolding lemma for `SharedDilutionModel.supIntrinsic`. -/
theorem supIntrinsic_def (M : SharedDilutionModel) :
    M.supIntrinsic = ⨆ i, M.intrinsicCompliance i := rfl

/-- Each item's intrinsic compliance $\theta_i$ is at most $\bar\theta$ when bounded above. -/
theorem intrinsicCompliance_le_supIntrinsic (M : SharedDilutionModel)
    (hTheta : BddAbove (Set.range M.intrinsicCompliance)) (i : ℕ) :
    M.intrinsicCompliance i ≤ M.supIntrinsic :=
  le_ciSup hTheta i

/-- When $\bar\theta < \infty$, $\bar\theta > 0$. -/
theorem supIntrinsic_pos (M : SharedDilutionModel)
    (hTheta : BddAbove (Set.range M.intrinsicCompliance)) :
    0 < M.supIntrinsic :=
  lt_of_lt_of_le (M.intrinsicCompliance_pos 0) (M.intrinsicCompliance_le_supIntrinsic hTheta 0)

/-- Infimum attention load $a_{\min} = \inf_i a_i$. -/
noncomputable def infLoad (M : SharedDilutionModel) : ℝ :=
  sInf (Set.range M.attentionLoad)

/-- Definitional unfolding lemma for `SharedDilutionModel.infLoad`. -/
theorem infLoad_def (M : SharedDilutionModel) :
    M.infLoad = sInf (Set.range M.attentionLoad) := rfl

/-- Every item's attention load satisfies $a_{\min} \le a_i$. -/
theorem infLoad_le (M : SharedDilutionModel) (i : ℕ) :
    M.infLoad ≤ M.attentionLoad i :=
  csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact le_of_lt (M.attentionLoad_pos j)⟩ ⟨i, rfl⟩

/-- Asymptotic dilution limit $g(\infty) = \lim_{x \to \infty} g(x)$. -/
noncomputable def limitDilution (M : SharedDilutionModel) : ℝ :=
  Filter.limUnder Filter.atTop M.dilutionCurve

/-- Definitional unfolding lemma for `SharedDilutionModel.limitDilution`. -/
theorem limitDilution_def (M : SharedDilutionModel) :
    M.limitDilution = Filter.limUnder Filter.atTop M.dilutionCurve := rfl

/-- When $g(x) \to g_\infty$ as $x \to \infty$, `M.limitDilution = gInf`. -/
theorem limitDilution_eq_of_tendsto (M : SharedDilutionModel) {gInf : ℝ}
    (hLim : Filter.Tendsto M.dilutionCurve Filter.atTop (nhds gInf)) :
    M.limitDilution = gInf :=
  hLim.limUnder_eq

/-- Generalized inverse dilution threshold
$g^{-1}(y) = \sup \{x \ge 0 : g(x) \ge y\}$. -/
noncomputable def invDilution (M : SharedDilutionModel) (y : ℝ) : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ y ≤ M.dilutionCurve x}

/-- Definitional unfolding lemma for `SharedDilutionModel.invDilution`. -/
theorem invDilution_def (M : SharedDilutionModel) (y : ℝ) :
    M.invDilution y = sSup {x : ℝ | 0 ≤ x ∧ y ≤ M.dilutionCurve x} := rfl

/-- When $g(x) \to g_\infty < y$, the upper-level set $\{x \ge 0 : g(x) \ge y\}$ is bounded
above. -/
theorem bddAbove_invDilution_set (M : SharedDilutionModel) {gInf y : ℝ}
    (hLim : Filter.Tendsto M.dilutionCurve Filter.atTop (nhds gInf)) (hgInf : gInf < y) :
    BddAbove {x : ℝ | 0 ≤ x ∧ y ≤ M.dilutionCurve x} := by
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (hLim.eventually (Iio_mem_nhds hgInf))
  refine ⟨X, fun x hx ↦ ?_⟩
  by_contra hGt
  push Not at hGt
  exact absurd (hX x (le_of_lt hGt)) (not_lt.mpr hx.2)

/-- Characterization of finiteness of $g^{-1}(y)$: when $g(x) \to g_\infty$,
$\{x \ge 0 : g(x) \ge y\}$ is bounded above if and only if $g_\infty < y$. -/
theorem bddAbove_invDilution_set_iff (M : SharedDilutionModel) {gInf y : ℝ}
    (hLim : Filter.Tendsto M.dilutionCurve Filter.atTop (nhds gInf)) :
    BddAbove {x : ℝ | 0 ≤ x ∧ y ≤ M.dilutionCurve x} ↔ gInf < y := by
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, M.bddAbove_invDilution_set hLim⟩
  by_contra hNotLt
  push Not at hNotLt
  let x₀ : ℝ := max U 0 + 1
  have hx₀Nonneg : 0 ≤ x₀ := by positivity
  have hgInfLe : gInf ≤ M.dilutionCurve x₀ :=
    le_of_tendsto hLim (Filter.eventually_atTop.mpr
      ⟨x₀, fun t ht ↦ M.dilutionCurve_antitone hx₀Nonneg (le_trans hx₀Nonneg ht) ht⟩)
  have hx₀LeU : x₀ ≤ U := hU ⟨hx₀Nonneg, le_trans hNotLt hgInfLe⟩
  linarith [le_max_left U 0]

/-- When $y \le 1$, the upper-level set $\{x \ge 0 : g(x) \ge y\}$ is nonempty ($0$ belongs to
it). -/
theorem nonempty_invDilution_set (M : SharedDilutionModel) {y : ℝ} (hy : y ≤ 1) :
    {x : ℝ | 0 ≤ x ∧ y ≤ M.dilutionCurve x}.Nonempty :=
  ⟨0, le_rfl, by rwa [M.dilutionCurve_zero]⟩

/-- When $g(x) \to g_\infty < y$, any $x \ge 0$ with $g(x) \ge y$ satisfies
$x \le g^{-1}(y)$. -/
theorem le_invDilution (M : SharedDilutionModel) {gInf y x : ℝ}
    (hLim : Filter.Tendsto M.dilutionCurve Filter.atTop (nhds gInf)) (hgInf : gInf < y)
    (hx0 : 0 ≤ x) (hxy : y ≤ M.dilutionCurve x) :
    x ≤ M.invDilution y :=
  le_csSup (M.bddAbove_invDilution_set hLim hgInf) ⟨hx0, hxy⟩

/-- Under shared dilution, every item $i$ in an optimal file $S^\star$ has $w_i > 0$. -/
theorem itemValue_pos_of_isOptimalFile (M : SharedDilutionModel) {B : ℝ} {N : ℕ}
    {SStar : Finset ℕ} (hSStar : M.toAssortmentModel.IsOptimalFile B N SStar) :
    ∀ i ∈ SStar, 0 < M.toAssortmentModel.itemValue i :=
  M.toAssortmentModel.itemValue_pos_of_isOptimalFile M.hasMonotoneDilution hSStar

/-- Under shared dilution, every item $i$ in an optimal file $S^\star$ satisfies
$\kappa c_i \le w_i \theta_i g(A(S^\star))$. -/
theorem tokenCost_le_of_isOptimalFile (M : SharedDilutionModel) {B : ℝ} {N : ℕ}
    {SStar : Finset ℕ} (hSStar : M.toAssortmentModel.IsOptimalFile B N SStar) :
    ∀ i ∈ SStar,
      M.tokenPrice * M.tokenCost i ≤
        M.toAssortmentModel.itemValue i * M.intrinsicCompliance i *
          M.dilutionCurve (M.fileLoad SStar) := by
  intro i hi
  have hwPos : ∀ l ∈ SStar, 0 ≤ M.toAssortmentModel.itemValue l :=
    fun l hl ↦ le_of_lt (M.itemValue_pos_of_isOptimalFile hSStar l hl)
  have hEraseFeas : M.toAssortmentModel.IsFeasibleFile B N (SStar.erase i) :=
    hSStar.1.subset_of_subset M.toAssortmentModel.tokenCost_nonneg (Finset.erase_subset i SStar)
  have hOptLe :
      M.toAssortmentModel.netValue (SStar.erase i) ≤ M.toAssortmentModel.netValue SStar :=
    hSStar.2 (SStar.erase i) hEraseFeas
  have hGrossSplit :
      M.toAssortmentModel.itemValue i * M.compliance SStar i +
          ∑ l ∈ SStar.erase i, M.toAssortmentModel.itemValue l * M.compliance SStar l =
        M.toAssortmentModel.grossValue SStar := by
    rw [AssortmentModel.grossValue_def, grossValue_def]
    exact Finset.add_sum_erase SStar
      (fun l ↦ M.toAssortmentModel.itemValue l * M.compliance SStar l) hi
  have hRestLe :
      ∑ l ∈ SStar.erase i, M.toAssortmentModel.itemValue l * M.compliance SStar l ≤
        M.toAssortmentModel.grossValue (SStar.erase i) := by
    rw [AssortmentModel.grossValue_def, grossValue_def]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    exact mul_le_mul_of_nonneg_left (M.hasMonotoneDilution.erase_le SStar i hl)
      (hwPos l (Finset.erase_subset i SStar hl))
  have hCostErase : M.fileCost (SStar.erase i) = M.fileCost SStar - M.tokenCost i :=
    fileCost_erase M.tokenCost hi
  have hCompEq :
      M.compliance SStar i = M.intrinsicCompliance i * M.dilutionCurve (M.fileLoad SStar) :=
    M.compliance_of_mem hi
  rw [AssortmentModel.netValue_def, netValue_def, ← AssortmentModel.grossValue_def,
    ← AssortmentModel.fileCost_def, M.toAssortmentModel_fileCost,
    M.toAssortmentModel_tokenPrice] at hOptLe
  rw [AssortmentModel.netValue_def, netValue_def, ← AssortmentModel.grossValue_def,
    ← AssortmentModel.fileCost_def, M.toAssortmentModel_fileCost,
    M.toAssortmentModel_tokenPrice] at hOptLe
  have hNetDiff :
      M.tokenPrice * M.tokenCost i ≤ M.toAssortmentModel.itemValue i * M.compliance SStar i := by
    have hMulSub :
        M.tokenPrice * (M.fileCost SStar - M.tokenCost i) =
          M.tokenPrice * M.fileCost SStar - M.tokenPrice * M.tokenCost i := by ring
    rw [hCostErase, hMulSub] at hOptLe
    linarith
  rw [hCompEq] at hNetDiff
  linarith

/-- Under shared dilution, when $\bar w > 0$ and $\bar\theta < \infty$, every nonempty optimal
file $S^\star$ satisfies $\rho / \bar\theta \le g(A(S^\star))$. -/
theorem breakEven_div_supIntrinsic_le_dilutionCurve (M : SharedDilutionModel)
    (hw : 0 < M.toAssortmentModel.maxItemValue)
    (hTheta : BddAbove (Set.range M.intrinsicCompliance))
    {B : ℝ} {N : ℕ} {SStar : Finset ℕ}
    (hSStar : M.toAssortmentModel.IsOptimalFile B N SStar) (hNonempty : SStar.Nonempty) :
    M.toAssortmentModel.breakEvenComplianceReal / M.supIntrinsic ≤
      M.dilutionCurve (M.fileLoad SStar) := by
  obtain ⟨i, hi⟩ := hNonempty
  have hCostItem := M.tokenCost_le_of_isOptimalFile hSStar i hi
  have hCMinLe : M.tokenPrice * M.cMin ≤ M.tokenPrice * M.tokenCost i :=
    mul_le_mul_of_nonneg_left (M.cMin_le i) (le_of_lt M.tokenPrice_pos)
  have hThetaPos : 0 < M.intrinsicCompliance i := M.intrinsicCompliance_pos i
  have hgPos : 0 < M.dilutionCurve (M.fileLoad SStar) :=
    M.dilutionCurve_pos _ (M.fileLoad_nonneg SStar)
  have hWLe :
      M.toAssortmentModel.itemValue i * M.intrinsicCompliance i ≤
        M.toAssortmentModel.maxItemValue * M.intrinsicCompliance i :=
    mul_le_mul_of_nonneg_right (M.toAssortmentModel.itemValue_le_maxItemValue i)
      (le_of_lt hThetaPos)
  have hThetaLe :
      M.toAssortmentModel.maxItemValue * M.intrinsicCompliance i ≤
        M.toAssortmentModel.maxItemValue * M.supIntrinsic :=
    mul_le_mul_of_nonneg_left (M.intrinsicCompliance_le_supIntrinsic hTheta i) (le_of_lt hw)
  have hRhsLe :
      M.toAssortmentModel.itemValue i * M.intrinsicCompliance i *
          M.dilutionCurve (M.fileLoad SStar) ≤
        M.toAssortmentModel.maxItemValue * M.supIntrinsic *
          M.dilutionCurve (M.fileLoad SStar) :=
    mul_le_mul_of_nonneg_right (le_trans hWLe hThetaLe) (le_of_lt hgPos)
  have hChain :
      M.tokenPrice * M.cMin ≤
        (M.toAssortmentModel.maxItemValue * M.supIntrinsic) *
          M.dilutionCurve (M.fileLoad SStar) :=
    le_trans hCMinLe (le_trans hCostItem hRhsLe)
  have hDenPos : 0 < M.toAssortmentModel.maxItemValue * M.supIntrinsic :=
    mul_pos hw (M.supIntrinsic_pos hTheta)
  have hDivLe := (div_le_iff₀' hDenPos).mpr hChain
  have hEq :
      (M.tokenPrice * M.cMin) / (M.toAssortmentModel.maxItemValue * M.supIntrinsic) =
        M.toAssortmentModel.breakEvenComplianceReal / M.supIntrinsic := by
    rw [AssortmentModel.breakEvenComplianceReal_def, M.toAssortmentModel_tokenPrice,
      M.toAssortmentModel_cMin]
    ring
  rwa [hEq] at hDivLe

/-- Under shared dilution, if $\rho / \bar\theta > 1$, every optimal file $S^\star$ is empty. -/
theorem eq_empty_of_one_lt_breakEven_div_supIntrinsic (M : SharedDilutionModel)
    (hw : 0 < M.toAssortmentModel.maxItemValue)
    (hTheta : BddAbove (Set.range M.intrinsicCompliance))
    (hGt : 1 < M.toAssortmentModel.breakEvenComplianceReal / M.supIntrinsic)
    {B : ℝ} {N : ℕ} {SStar : Finset ℕ}
    (hSStar : M.toAssortmentModel.IsOptimalFile B N SStar) :
    SStar = ∅ := by
  by_contra hNe
  have hNonempty : SStar.Nonempty := Finset.nonempty_iff_ne_empty.mpr hNe
  have hLe := M.breakEven_div_supIntrinsic_le_dilutionCurve hw hTheta hSStar hNonempty
  have hgLeOne : M.dilutionCurve (M.fileLoad SStar) ≤ 1 :=
    M.dilutionCurve_le_one _ (M.fileLoad_nonneg SStar)
  linarith

/-- Under shared dilution, when $g(x) \to g_\infty < \rho / \bar\theta \le 1$, every optimal
file $S^\star$ satisfies $A(S^\star) \le g^{-1}(\rho / \bar\theta)$. -/
theorem fileLoad_le_invDilution_of_isOptimalFile (M : SharedDilutionModel)
    (hw : 0 < M.toAssortmentModel.maxItemValue)
    (hTheta : BddAbove (Set.range M.intrinsicCompliance))
    {gInf : ℝ} (hLim : Filter.Tendsto M.dilutionCurve Filter.atTop (nhds gInf))
    (hGt : gInf < M.toAssortmentModel.breakEvenComplianceReal / M.supIntrinsic)
    (hLe : M.toAssortmentModel.breakEvenComplianceReal / M.supIntrinsic ≤ 1)
    {B : ℝ} {N : ℕ} {SStar : Finset ℕ}
    (hSStar : M.toAssortmentModel.IsOptimalFile B N SStar) :
    M.fileLoad SStar ≤
      M.invDilution (M.toAssortmentModel.breakEvenComplianceReal / M.supIntrinsic) := by
  by_cases hEmpty : SStar = ∅
  · subst hEmpty
    have hLoadZero : M.fileLoad ∅ = 0 := by simp [fileLoad_def]
    rw [hLoadZero]
    refine M.le_invDilution hLim hGt le_rfl ?_
    rwa [M.dilutionCurve_zero]
  · have hNonempty : SStar.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hCurveGe := M.breakEven_div_supIntrinsic_le_dilutionCurve hw hTheta hSStar hNonempty
    exact M.le_invDilution hLim hGt (M.fileLoad_nonneg SStar) hCurveGe

/-- Under shared dilution, when $g(x) \to g_\infty < \rho / \bar\theta \le 1$ and
$a_i \ge a_{\min} > 0$, every optimal file $S^\star$ satisfies
$|S^\star| \le g^{-1}(\rho / \bar\theta) / a_{\min}$. -/
theorem card_le_invDilution_div_of_isOptimalFile (M : SharedDilutionModel)
    (hw : 0 < M.toAssortmentModel.maxItemValue)
    (hTheta : BddAbove (Set.range M.intrinsicCompliance))
    {gInf : ℝ} (hLim : Filter.Tendsto M.dilutionCurve Filter.atTop (nhds gInf))
    (hGt : gInf < M.toAssortmentModel.breakEvenComplianceReal / M.supIntrinsic)
    (hLe : M.toAssortmentModel.breakEvenComplianceReal / M.supIntrinsic ≤ 1)
    {aMin : ℝ} (haMinPos : 0 < aMin) (haMinLe : ∀ i, aMin ≤ M.attentionLoad i)
    {B : ℝ} {N : ℕ} {SStar : Finset ℕ}
    (hSStar : M.toAssortmentModel.IsOptimalFile B N SStar) :
    (SStar.card : ℝ) ≤
      M.invDilution (M.toAssortmentModel.breakEvenComplianceReal / M.supIntrinsic) / aMin := by
  have hLoadLe := M.fileLoad_le_invDilution_of_isOptimalFile hw hTheta hLim hGt hLe hSStar
  have hCardLoad : (SStar.card : ℝ) * aMin ≤ M.fileLoad SStar := by
    rw [fileLoad_def]
    calc
      (SStar.card : ℝ) * aMin = ∑ _i ∈ SStar, aMin := by simp
      _ ≤ ∑ i ∈ SStar, M.attentionLoad i := Finset.sum_le_sum fun i _ ↦ haMinLe i
  exact (le_div_iff₀ haMinPos).mpr (le_trans hCardLoad hLoadLe)

/-- Under shared dilution, when $a_{\min} = \inf_i a_i > 0$, every optimal file $S^\star$
satisfies $|S^\star| \le g^{-1}(\rho / \bar\theta) / a_{\min}$. -/
theorem card_le_invDilution_div_infLoad_of_isOptimalFile (M : SharedDilutionModel)
    (hw : 0 < M.toAssortmentModel.maxItemValue)
    (hTheta : BddAbove (Set.range M.intrinsicCompliance))
    {gInf : ℝ} (hLim : Filter.Tendsto M.dilutionCurve Filter.atTop (nhds gInf))
    (hGt : gInf < M.toAssortmentModel.breakEvenComplianceReal / M.supIntrinsic)
    (hLe : M.toAssortmentModel.breakEvenComplianceReal / M.supIntrinsic ≤ 1)
    (hInfPos : 0 < M.infLoad)
    {B : ℝ} {N : ℕ} {SStar : Finset ℕ}
    (hSStar : M.toAssortmentModel.IsOptimalFile B N SStar) :
    (SStar.card : ℝ) ≤
      M.invDilution (M.toAssortmentModel.breakEvenComplianceReal / M.supIntrinsic) / M.infLoad :=
  M.card_le_invDilution_div_of_isOptimalFile hw hTheta hLim hGt hLe hInfPos M.infLoad_le hSStar

end SharedDilutionModel

end Papers.arxiv_2610_11007
