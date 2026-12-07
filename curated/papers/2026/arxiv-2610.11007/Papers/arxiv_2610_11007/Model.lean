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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Context Curation Assortment Model and Dilution Preliminaries

This module formalizes the context curation assortment model, shared-dilution subclass,
compliance mass, and attention-capacity conditions from Section 2 of
Zexuan Liu, Yuning Yang, and Tiancheng Zhao, *Curating Always-Loaded Context for LLM Agents:
A Capacitated Assortment Model with Censored Feedback* (`arXiv:2610.11007v1`), in Lean with
standard axioms.

## Main declarations

- `pool`: the candidate instruction pool $\{1, \dots, N\}$ as a finite subset of `ℕ`.
- `fileCost`, `grossValue`, `netValue`, `soloValue`: per-session token cost $C(S)$, gross
  value $R_0(S)$, net value $R(S)$, and standalone value $v_i^{\mathrm{solo}}$.
- `IsFeasibleFile`, `IsOptimalFile`, `IsUncappedOptimalFile`, `exists_isOptimalFile`,
  `exists_isUncappedOptimalFile`: feasibility under token budget $B \ge 0$ and existence of
  optimal assortments with nonnegative net value.
- `AssortmentModel`: general context curation assortment model with break-even compliance
  `breakEvenCompliance` and `breakEvenComplianceReal`, together with the singleton break-even
  lower bound.
- `HasMonotoneDilution`: monotone dilution condition $q_i(S \cup T) \le q_i(S)$ for $i \in S$.
- `SharedDilutionModel`: shared-dilution parametric subclass
  $q_i(S) = \theta_i g(A(S))$ for $i \in S$, embedding into `AssortmentModel` and satisfying
  monotone dilution and constant compliance ratios.
- `totalCompliance`, `complianceMass`, `HasBoundedAvgCompliance`, `HasAttentionCapacity`:
  total compliance $Q(S)$, compliance mass $M(n)$, bounded average compliance, uniform
  attention capacity, the implication from attention capacity to bounded average compliance,
  and capacity/asymptotic criteria under shared dilution.
- `benchmarkModel`: concrete non-degenerate shared-dilution instance witnessing all model
  fields, capacity bounds, and positive/negative standalone item values.

## Source correspondence

- Candidate pool $[N]$ and file primitives: Section 2 ("Primitives").
- Net value $R(S)$, gross value $R_0(S)$, feasibility, optimality, and break-even compliance
  $\rho$: Section 2 ("Primitives").
- Monotone dilution (`HasMonotoneDilution`): Section 2, Assumption 1.
- Shared-dilution subclass (`SharedDilutionModel`): Section 2 ("Shared-dilution subclass").
- Compliance mass $M(n)$, bounded average compliance (`HasBoundedAvgCompliance`), and
  attention capacity (`HasAttentionCapacity`): Section 2 ("Compliance mass and capacity"),
  Assumptions 2 and 3.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2610_11007

/-! ### Candidate Pool -/

/-- Candidate pool $[N] = \{1, \dots, N\}$ viewed as the first $N$ positive natural numbers. -/
def pool (N : ℕ) : Finset ℕ := Finset.Icc 1 N

/-- Definitional unfolding lemma for `pool`. -/
theorem pool_def (N : ℕ) : pool N = Finset.Icc 1 N := rfl

/-- The candidate pool $[N]$ has cardinality $N$. -/
@[simp]
theorem card_pool (N : ℕ) : (pool N).card = N := by
  rw [pool_def, Nat.card_Icc]
  omega

/-- Membership characterization for `pool N`. -/
@[simp]
theorem mem_pool_iff {N i : ℕ} : i ∈ pool N ↔ 1 ≤ i ∧ i ≤ N := by
  rw [pool_def, Finset.mem_Icc]

/-- Every element of `pool N` is positive. -/
theorem pos_of_mem_pool {N i : ℕ} (hi : i ∈ pool N) : 0 < i :=
  (mem_pool_iff.mp hi).1

/-- Monotonicity of candidate pools with respect to the pool horizon $N$. -/
theorem pool_mono {M N : ℕ} (h : M ≤ N) : pool M ⊆ pool N := by
  intro i hi
  rw [mem_pool_iff] at hi ⊢
  exact ⟨hi.1, le_trans hi.2 h⟩

/-- The candidate pool of horizon $0$ is empty. -/
@[simp]
theorem pool_zero : pool 0 = ∅ := by
  ext i
  simp
  omega

/-- Membership characterization for `pool (N + 1)`. -/
theorem mem_pool_succ {N i : ℕ} : i ∈ pool (N + 1) ↔ i ∈ pool N ∨ i = N + 1 := by
  simp only [mem_pool_iff]
  omega

/-! ### File Cost, Value, and Feasibility -/

/-- Token cost $C(S) = \sum_{i \in S} c_i$ of a context file $S$. -/
def fileCost (c : ℕ → ℝ) (S : Finset ℕ) : ℝ := ∑ i ∈ S, c i

/-- Definitional unfolding lemma for `fileCost`. -/
theorem fileCost_def (c : ℕ → ℝ) (S : Finset ℕ) : fileCost c S = ∑ i ∈ S, c i := rfl

/-- The empty file has zero token cost. -/
@[simp]
theorem fileCost_empty (c : ℕ → ℝ) : fileCost c ∅ = 0 := by
  simp [fileCost_def]

/-- Token cost of a singleton file. -/
@[simp]
theorem fileCost_singleton (c : ℕ → ℝ) (i : ℕ) : fileCost c {i} = c i := by
  simp [fileCost_def]

/-- Token cost of inserting a new instruction into a file. -/
theorem fileCost_insert (c : ℕ → ℝ) {S : Finset ℕ} {i : ℕ} (hi : i ∉ S) :
    fileCost c (insert i S) = c i + fileCost c S := by
  simp [fileCost_def, Finset.sum_insert hi]

/-- Token cost is nonnegative when every instruction has nonnegative cost. -/
theorem fileCost_nonneg {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (S : Finset ℕ) :
    0 ≤ fileCost c S :=
  Finset.sum_nonneg fun i _ ↦ hc i

/-- Token cost is monotone under set inclusion when costs are nonnegative. -/
theorem fileCost_mono {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) {S T : Finset ℕ} (hST : S ⊆ T) :
    fileCost c S ≤ fileCost c T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ hc i

/-- Lower bound on `fileCost` from a uniform minimum token cost. -/
theorem card_mul_le_fileCost {c : ℕ → ℝ} {cMin : ℝ} (hc : ∀ i, cMin ≤ c i) (S : Finset ℕ) :
    (S.card : ℝ) * cMin ≤ fileCost c S := by
  calc
    (S.card : ℝ) * cMin = ∑ _i ∈ S, cMin := by simp
    _ ≤ ∑ i ∈ S, c i := Finset.sum_le_sum fun i _ ↦ hc i
    _ = fileCost c S := rfl

/-- Token cost after erasing an element from a file. -/
theorem fileCost_erase (c : ℕ → ℝ) {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    fileCost c (S.erase i) = fileCost c S - c i := by
  rw [fileCost_def, fileCost_def, Finset.sum_erase_eq_sub hi]

/-- Partitioning file token cost across a predicate/subset intersection and difference. -/
theorem fileCost_inter_add_sdiff (c : ℕ → ℝ) (S P : Finset ℕ) :
    fileCost c (S ∩ P) + fileCost c (S \ P) = fileCost c S := by
  have hDisj : Disjoint (S ∩ P) (S \ P) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hUnion : (S ∩ P) ∪ (S \ P) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hx : x ∈ P <;> simp [hx]
  rw [fileCost_def, fileCost_def, fileCost_def, ← Finset.sum_union hDisj, hUnion]

/-- Gross expected per-session value $R_0(S) = \sum_{i \in S} w_i q_i(S)$ of a file $S$. -/
def grossValue (w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ i ∈ S, w i * q S i

/-- Definitional unfolding lemma for `grossValue`. -/
theorem grossValue_def (w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (S : Finset ℕ) :
    grossValue w q S = ∑ i ∈ S, w i * q S i := rfl

/-- The empty file has zero gross value. -/
@[simp]
theorem grossValue_empty (w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) :
    grossValue w q ∅ = 0 := by
  simp [grossValue_def]

/-- Gross value of a singleton file. -/
@[simp]
theorem grossValue_singleton (w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (i : ℕ) :
    grossValue w q {i} = w i * q {i} i := by
  simp [grossValue_def]

/-- Net expected per-session value $R(S) = R_0(S) - \kappa C(S)$ of a file $S$. -/
def netValue (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (S : Finset ℕ) : ℝ :=
  grossValue w q S - κ * fileCost c S

/-- Definitional unfolding lemma for `netValue`. -/
theorem netValue_def (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (S : Finset ℕ) :
    netValue c w q κ S = grossValue w q S - κ * fileCost c S := rfl

/-- Standalone net value $v_i^{\mathrm{solo}} = w_i q_i(\{i\}) - \kappa c_i$ of instruction
$i$. -/
def soloValue (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (i : ℕ) : ℝ :=
  w i * q {i} i - κ * c i

/-- Definitional unfolding lemma for `soloValue`. -/
theorem soloValue_def (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (i : ℕ) :
    soloValue c w q κ i = w i * q {i} i - κ * c i := rfl

/-- The empty file has zero net value. -/
@[simp]
theorem netValue_empty (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) :
    netValue c w q κ ∅ = 0 := by
  simp [netValue_def]

/-- Net value of a singleton file equals its standalone value. -/
@[simp]
theorem netValue_singleton (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (i : ℕ) :
    netValue c w q κ {i} = soloValue c w q κ i := by
  simp [netValue_def, soloValue_def]

/-- Relating net values at two token prices $\kappa$ and $\mu$. -/
theorem netValue_eq_add_sub_price (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ μ : ℝ)
    (S : Finset ℕ) :
    netValue c w q κ S = netValue c w q μ S + (μ - κ) * fileCost c S := by
  simp only [netValue_def]
  ring

/-- Difference of net values at price $\kappa$ expressed via price $\mu$ and cost difference. -/
theorem netValue_sub_netValue (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ μ : ℝ)
    (S' S : Finset ℕ) :
    netValue c w q κ S' - netValue c w q κ S =
      (netValue c w q μ S' - netValue c w q μ S) +
        (κ - μ) * (fileCost c S - fileCost c S') := by
  simp only [netValue_def]
  ring

/-- A file $S$ is feasible for pool horizon $N$ and token budget $B$ when $S \subseteq [N]$
and $C(S) \le B$. -/
def IsFeasibleFile (c : ℕ → ℝ) (B : ℝ) (N : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ pool N ∧ fileCost c S ≤ B

/-- Definitional unfolding lemma for `IsFeasibleFile`. -/
theorem isFeasibleFile_def (c : ℕ → ℝ) (B : ℝ) (N : ℕ) (S : Finset ℕ) :
    IsFeasibleFile c B N S ↔ S ⊆ pool N ∧ fileCost c S ≤ B := Iff.rfl

/-- The empty file is feasible for every nonnegative budget $B \ge 0$. -/
theorem isFeasibleFile_empty (c : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (N : ℕ) :
    IsFeasibleFile c B N ∅ :=
  ⟨Finset.empty_subset _, by simpa using hB⟩

/-- Every subset of a feasible file is feasible when instruction costs are nonnegative. -/
theorem IsFeasibleFile.subset_of_subset {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) {B : ℝ} {N : ℕ}
    {S T : Finset ℕ} (hS : IsFeasibleFile c B N S) (hTS : T ⊆ S) :
    IsFeasibleFile c B N T :=
  ⟨Finset.Subset.trans hTS hS.1, le_trans (fileCost_mono hc hTS) hS.2⟩

/-- A file $S$ is optimal for horizon $N$ and budget $B$ when it is feasible and maximizes
net value among all feasible files. -/
def IsOptimalFile (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ B : ℝ) (N : ℕ)
    (S : Finset ℕ) : Prop :=
  IsFeasibleFile c B N S ∧
    ∀ S', IsFeasibleFile c B N S' → netValue c w q κ S' ≤ netValue c w q κ S

/-- Definitional unfolding lemma for `IsOptimalFile`. -/
theorem isOptimalFile_def (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ B : ℝ) (N : ℕ)
    (S : Finset ℕ) :
    IsOptimalFile c w q κ B N S ↔
      IsFeasibleFile c B N S ∧
        ∀ S', IsFeasibleFile c B N S' → netValue c w q κ S' ≤ netValue c w q κ S :=
  Iff.rfl

/-- A file $S \subseteq [N]$ is uncapped optimal when it maximizes net value over all subsets
of $[N]$. -/
def IsUncappedOptimalFile (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (N : ℕ)
    (S : Finset ℕ) : Prop :=
  S ⊆ pool N ∧ ∀ S', S' ⊆ pool N → netValue c w q κ S' ≤ netValue c w q κ S

/-- Definitional unfolding lemma for `IsUncappedOptimalFile`. -/
theorem isUncappedOptimalFile_def (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (N : ℕ)
    (S : Finset ℕ) :
    IsUncappedOptimalFile c w q κ N S ↔
      S ⊆ pool N ∧ ∀ S', S' ⊆ pool N → netValue c w q κ S' ≤ netValue c w q κ S :=
  Iff.rfl

/-- Every budget-constrained optimal file has nonnegative net value when $B \ge 0$. -/
theorem IsOptimalFile.nonneg_netValue {c w : ℕ → ℝ} {q : Finset ℕ → ℕ → ℝ} {κ B : ℝ}
    (hB : 0 ≤ B) {N : ℕ} {S : Finset ℕ} (hS : IsOptimalFile c w q κ B N S) :
    0 ≤ netValue c w q κ S := by
  simpa using hS.2 ∅ (isFeasibleFile_empty c hB N)

/-- Every uncapped optimal file has nonnegative net value. -/
theorem IsUncappedOptimalFile.nonneg_netValue {c w : ℕ → ℝ} {q : Finset ℕ → ℕ → ℝ} {κ : ℝ}
    {N : ℕ} {S : Finset ℕ} (hS : IsUncappedOptimalFile c w q κ N S) :
    0 ≤ netValue c w q κ S := by
  simpa using hS.2 ∅ (Finset.empty_subset _)

/-- Deleting any instruction from an optimal file cannot increase net value when costs are
nonnegative. -/
theorem IsOptimalFile.erase_le {c w : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) {q : Finset ℕ → ℕ → ℝ}
    {κ B : ℝ} {N : ℕ} {S : Finset ℕ} (hS : IsOptimalFile c w q κ B N S) (i : ℕ) :
    netValue c w q κ (S.erase i) ≤ netValue c w q κ S :=
  hS.2 (S.erase i) (hS.1.subset_of_subset hc (Finset.erase_subset i S))

/-- For any nonnegative budget $B \ge 0$ and pool horizon $N$, there exists a feasible optimal
file $S^\star$ with nonnegative net value $R(S^\star) \ge 0$. -/
theorem exists_isOptimalFile (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) {B : ℝ}
    (hB : 0 ≤ B) (N : ℕ) :
    ∃ S, IsOptimalFile c w q κ B N S ∧ 0 ≤ netValue c w q κ S := by
  classical
  let F : Finset (Finset ℕ) := (pool N).powerset.filter (fun S ↦ fileCost c S ≤ B)
  have hEmptyMem : ∅ ∈ F := by
    simp [F, hB]
  obtain ⟨S, hSF, hMax⟩ := Finset.exists_max_image F (netValue c w q κ) ⟨∅, hEmptyMem⟩
  have hSFeas : IsFeasibleFile c B N S := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset] at hSF
    exact hSF
  have hSOpt : IsOptimalFile c w q κ B N S := by
    refine ⟨hSFeas, fun S' hS' ↦ hMax S' ?_⟩
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    exact hS'
  exact ⟨S, hSOpt, hSOpt.nonneg_netValue hB⟩

/-- For any pool horizon $N$, there exists an uncapped optimal file $S_\infty$ with nonnegative
net value $R(S_\infty) \ge 0$. -/
theorem exists_isUncappedOptimalFile (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (N : ℕ) :
    ∃ S, IsUncappedOptimalFile c w q κ N S ∧ 0 ≤ netValue c w q κ S := by
  classical
  let F : Finset (Finset ℕ) := (pool N).powerset
  have hEmptyMem : ∅ ∈ F := Finset.mem_powerset.mpr (Finset.empty_subset _)
  obtain ⟨S, hSF, hMax⟩ := Finset.exists_max_image F (netValue c w q κ) ⟨∅, hEmptyMem⟩
  have hSOpt : IsUncappedOptimalFile c w q κ N S :=
    ⟨Finset.mem_powerset.mp hSF, fun S' hS' ↦ hMax S' (Finset.mem_powerset.mpr hS')⟩
  exact ⟨S, hSOpt, hSOpt.nonneg_netValue⟩

/-! ### General Context Curation Assortment Model -/

/-- General context curation assortment model with per-session setup costs and file-dependent
instruction compliance. -/
@[ext]
structure AssortmentModel where
  /-- Token cost $c_i$ of instruction $i$. -/
  tokenCost : ℕ → ℝ
  /-- Uniform positive floor $c_{\min}$ on instruction token costs. -/
  cMin : ℝ
  /-- Relevance probability $p_i \in [0, 1]$ of instruction $i$. -/
  relevanceProb : ℕ → ℝ
  /-- Expected conditional gain $r_i \in \mathbb{R}$ when instruction $i$ is relevant and
  followed. -/
  conditionalGain : ℕ → ℝ
  /-- Compliance probability $q_i(S) \in [0, 1)$ of instruction $i$ given loaded file $S$. -/
  compliance : Finset ℕ → ℕ → ℝ
  /-- Per-token setup price $\kappa > 0$. -/
  tokenPrice : ℝ
  /-- The minimum token cost $c_{\min}$ is strictly positive. -/
  cMin_pos : 0 < cMin
  /-- Every instruction costs at least $c_{\min}$ tokens. -/
  cMin_le : ∀ i, cMin ≤ tokenCost i
  /-- Relevance probabilities are nonnegative. -/
  relevanceProb_nonneg : ∀ i, 0 ≤ relevanceProb i
  /-- Relevance probabilities are at most $1$. -/
  relevanceProb_le_one : ∀ i, relevanceProb i ≤ 1
  /-- Compliance probabilities are nonnegative. -/
  compliance_nonneg : ∀ S i, 0 ≤ compliance S i
  /-- Compliance probabilities are strictly less than $1$. -/
  compliance_lt_one : ∀ S i, compliance S i < 1
  /-- The token price $\kappa$ is strictly positive. -/
  tokenPrice_pos : 0 < tokenPrice
  /-- The per-session item values $w_i = p_i r_i$ are bounded above across all candidates. -/
  bddAbove_itemValue : BddAbove (Set.range fun i ↦ relevanceProb i * conditionalGain i)

namespace AssortmentModel

/-- Per-session value $w_i = p_i r_i$ of always following instruction $i$. -/
def itemValue (M : AssortmentModel) (i : ℕ) : ℝ :=
  M.relevanceProb i * M.conditionalGain i

/-- Definitional unfolding lemma for `AssortmentModel.itemValue`. -/
theorem itemValue_def (M : AssortmentModel) (i : ℕ) :
    M.itemValue i = M.relevanceProb i * M.conditionalGain i := rfl

/-- Token cost $C(S)$ of file $S$ under `M`. -/
def fileCost (M : AssortmentModel) (S : Finset ℕ) : ℝ :=
  Papers.arxiv_2610_11007.fileCost M.tokenCost S

/-- Definitional unfolding lemma for `AssortmentModel.fileCost`. -/
theorem fileCost_def (M : AssortmentModel) (S : Finset ℕ) :
    M.fileCost S = Papers.arxiv_2610_11007.fileCost M.tokenCost S := rfl

/-- Gross per-session value $R_0(S)$ of file $S$ under `M`. -/
def grossValue (M : AssortmentModel) (S : Finset ℕ) : ℝ :=
  Papers.arxiv_2610_11007.grossValue M.itemValue M.compliance S

/-- Definitional unfolding lemma for `AssortmentModel.grossValue`. -/
theorem grossValue_def (M : AssortmentModel) (S : Finset ℕ) :
    M.grossValue S = Papers.arxiv_2610_11007.grossValue M.itemValue M.compliance S := rfl

/-- Net per-session value $R(S)$ of file $S$ under `M`. -/
def netValue (M : AssortmentModel) (S : Finset ℕ) : ℝ :=
  Papers.arxiv_2610_11007.netValue M.tokenCost M.itemValue M.compliance M.tokenPrice S

/-- Definitional unfolding lemma for `AssortmentModel.netValue`. -/
theorem netValue_def (M : AssortmentModel) (S : Finset ℕ) :
    M.netValue S =
      Papers.arxiv_2610_11007.netValue M.tokenCost M.itemValue M.compliance M.tokenPrice S :=
  rfl

/-- Net per-session value $R_\mu(S)$ of file $S$ under `M` evaluated at token price $\mu$. -/
def netValueAt (M : AssortmentModel) (μ : ℝ) (S : Finset ℕ) : ℝ :=
  Papers.arxiv_2610_11007.netValue M.tokenCost M.itemValue M.compliance μ S

/-- Definitional unfolding lemma for `AssortmentModel.netValueAt`. -/
theorem netValueAt_def (M : AssortmentModel) (μ : ℝ) (S : Finset ℕ) :
    M.netValueAt μ S =
      Papers.arxiv_2610_11007.netValue M.tokenCost M.itemValue M.compliance μ S :=
  rfl

/-- Evaluating `netValueAt` at the model's token price recovers `netValue`. -/
@[simp]
theorem netValueAt_tokenPrice (M : AssortmentModel) (S : Finset ℕ) :
    M.netValueAt M.tokenPrice S = M.netValue S := rfl

/-- Standalone net value $v_i^{\mathrm{solo}}$ of instruction $i$ under `M`. -/
def soloValue (M : AssortmentModel) (i : ℕ) : ℝ :=
  Papers.arxiv_2610_11007.soloValue M.tokenCost M.itemValue M.compliance M.tokenPrice i

/-- Definitional unfolding lemma for `AssortmentModel.soloValue`. -/
theorem soloValue_def (M : AssortmentModel) (i : ℕ) :
    M.soloValue i =
      Papers.arxiv_2610_11007.soloValue M.tokenCost M.itemValue M.compliance M.tokenPrice i :=
  rfl

/-- Net value of a singleton file under `M` equals its standalone value. -/
@[simp]
theorem netValue_singleton (M : AssortmentModel) (i : ℕ) :
    M.netValue {i} = M.soloValue i :=
  Papers.arxiv_2610_11007.netValue_singleton
    M.tokenCost M.itemValue M.compliance M.tokenPrice i

/-- Upper benchmark $\bar w = \max(0, \sup_i w_i)$ on per-session item values. -/
noncomputable def maxItemValue (M : AssortmentModel) : ℝ :=
  max 0 (⨆ i, M.itemValue i)

/-- Definitional unfolding lemma for `AssortmentModel.maxItemValue`. -/
theorem maxItemValue_def (M : AssortmentModel) :
    M.maxItemValue = max 0 (⨆ i, M.itemValue i) := rfl

/-- The upper benchmark $\bar w$ is always nonnegative. -/
theorem nonneg_maxItemValue (M : AssortmentModel) : 0 ≤ M.maxItemValue :=
  le_max_left 0 _

/-- Every instruction's per-session value $w_i$ is bounded above by $\bar w$. -/
theorem itemValue_le_maxItemValue (M : AssortmentModel) (i : ℕ) :
    M.itemValue i ≤ M.maxItemValue :=
  le_trans (le_ciSup M.bddAbove_itemValue i) (le_max_right 0 _)

/-- Every instruction's token cost is strictly positive. -/
theorem tokenCost_pos (M : AssortmentModel) (i : ℕ) : 0 < M.tokenCost i :=
  lt_of_lt_of_le M.cMin_pos (M.cMin_le i)

/-- Every instruction's token cost is nonnegative. -/
theorem tokenCost_nonneg (M : AssortmentModel) (i : ℕ) : 0 ≤ M.tokenCost i :=
  le_of_lt (M.tokenCost_pos i)

/-- Every compliance probability is at most $1$. -/
theorem compliance_le_one (M : AssortmentModel) (S : Finset ℕ) (i : ℕ) :
    M.compliance S i ≤ 1 :=
  le_of_lt (M.compliance_lt_one S i)

/-- The file token cost is at least $|S| c_{\min}$. -/
theorem card_mul_cMin_le_fileCost (M : AssortmentModel) (S : Finset ℕ) :
    (S.card : ℝ) * M.cMin ≤ M.fileCost S :=
  card_mul_le_fileCost M.cMin_le S

/-- Real-valued break-even compliance ratio $\kappa c_{\min} / \bar w$ (totalized to $0$ when
$\bar w = 0$). -/
noncomputable def breakEvenComplianceReal (M : AssortmentModel) : ℝ :=
  M.tokenPrice * M.cMin / M.maxItemValue

/-- Definitional unfolding lemma for `AssortmentModel.breakEvenComplianceReal`. -/
theorem breakEvenComplianceReal_def (M : AssortmentModel) :
    M.breakEvenComplianceReal = M.tokenPrice * M.cMin / M.maxItemValue := rfl

/-- Extended nonnegative real break-even compliance $\rho = \kappa c_{\min} / \bar w$ with
$\rho = \infty$ when $\bar w = 0$. -/
noncomputable def breakEvenCompliance (M : AssortmentModel) : ℝ≥0∞ :=
  if 0 < M.maxItemValue then ENNReal.ofReal M.breakEvenComplianceReal else ⊤

/-- Definitional unfolding lemma for `AssortmentModel.breakEvenCompliance`. -/
theorem breakEvenCompliance_def (M : AssortmentModel) :
    M.breakEvenCompliance =
      if 0 < M.maxItemValue then ENNReal.ofReal M.breakEvenComplianceReal else ⊤ :=
  rfl

/-- When $\bar w > 0$, `breakEvenCompliance` is the finite value `ENNReal.ofReal (κ c_min / w̄)`. -/
theorem breakEvenCompliance_of_pos {M : AssortmentModel} (h : 0 < M.maxItemValue) :
    M.breakEvenCompliance = ENNReal.ofReal M.breakEvenComplianceReal := by
  simp [breakEvenCompliance_def, h]

/-- When $\bar w = 0$, `breakEvenCompliance` equals $\top$. -/
theorem breakEvenCompliance_of_eq_zero {M : AssortmentModel} (h : M.maxItemValue = 0) :
    M.breakEvenCompliance = ⊤ := by
  simp [breakEvenCompliance_def, h]

/-- When $\bar w > 0$, `breakEvenComplianceReal` is strictly positive. -/
theorem breakEvenComplianceReal_pos {M : AssortmentModel} (h : 0 < M.maxItemValue) :
    0 < M.breakEvenComplianceReal :=
  div_pos (mul_pos M.tokenPrice_pos M.cMin_pos) h

/-- The extended break-even compliance $\rho$ is always strictly positive. -/
theorem breakEvenCompliance_pos (M : AssortmentModel) : 0 < M.breakEvenCompliance := by
  rw [breakEvenCompliance_def]
  split_ifs with h
  · exact ENNReal.ofReal_pos.mpr (breakEvenComplianceReal_pos h)
  · simp

/-- If instruction $i$ has positive standalone value $v_i^{\mathrm{solo}} > 0$, then
$\bar w > 0$. -/
theorem maxItemValue_pos_of_soloValue_pos {M : AssortmentModel} {i : ℕ}
    (h : 0 < M.soloValue i) : 0 < M.maxItemValue := by
  have hCostPos : 0 < M.tokenPrice * M.tokenCost i :=
    mul_pos M.tokenPrice_pos (M.tokenCost_pos i)
  have hProdPos : 0 < M.itemValue i * M.compliance {i} i := by
    rw [soloValue_def, Papers.arxiv_2610_11007.soloValue_def] at h
    linarith
  have hValPos : 0 < M.itemValue i :=
    pos_of_mul_pos_left hProdPos (M.compliance_nonneg {i} i)
  exact lt_of_lt_of_le hValPos (M.itemValue_le_maxItemValue i)

/-- If instruction $i$ has positive standalone value $v_i^{\mathrm{solo}} > 0$, then its
singleton compliance $q_i(\{i\})$ is strictly positive. -/
theorem compliance_singleton_pos_of_soloValue_pos {M : AssortmentModel} {i : ℕ}
    (h : 0 < M.soloValue i) : 0 < M.compliance {i} i := by
  have hCostPos : 0 < M.tokenPrice * M.tokenCost i :=
    mul_pos M.tokenPrice_pos (M.tokenCost_pos i)
  have hProdPos : 0 < M.itemValue i * M.compliance {i} i := by
    rw [soloValue_def, Papers.arxiv_2610_11007.soloValue_def] at h
    linarith
  have hValPos : 0 < M.itemValue i :=
    pos_of_mul_pos_left hProdPos (M.compliance_nonneg {i} i)
  exact pos_of_mul_pos_right hProdPos (le_of_lt hValPos)

/-- Real-valued singleton break-even inequality: if $R(\{i\}) > 0$, then
$q_i(\{i\}) > \kappa c_{\min} / \bar w$. -/
theorem breakEvenComplianceReal_lt_singleton {M : AssortmentModel} {i : ℕ}
    (h : 0 < M.soloValue i) :
    M.breakEvenComplianceReal < M.compliance {i} i := by
  have hwPos : 0 < M.maxItemValue := M.maxItemValue_pos_of_soloValue_pos h
  have hqNonneg : 0 ≤ M.compliance {i} i := M.compliance_nonneg {i} i
  have hSolo : M.tokenPrice * M.tokenCost i < M.itemValue i * M.compliance {i} i := by
    rw [soloValue_def, Papers.arxiv_2610_11007.soloValue_def] at h
    linarith
  have hMinCost : M.tokenPrice * M.cMin ≤ M.tokenPrice * M.tokenCost i :=
    mul_le_mul_of_nonneg_left (M.cMin_le i) (le_of_lt M.tokenPrice_pos)
  have hMaxVal : M.itemValue i * M.compliance {i} i ≤ M.maxItemValue * M.compliance {i} i :=
    mul_le_mul_of_nonneg_right (M.itemValue_le_maxItemValue i) hqNonneg
  have hStrict : M.tokenPrice * M.cMin < M.maxItemValue * M.compliance {i} i :=
    lt_of_lt_of_le (lt_of_le_of_lt hMinCost hSolo) hMaxVal
  rw [breakEvenComplianceReal_def, div_lt_iff₀ hwPos]
  simpa [mul_comm] using hStrict

/-- Extended-real singleton break-even inequality: if $R(\{i\}) > 0$, then
$q_i(\{i\}) > \rho$. -/
theorem breakEvenCompliance_lt_singleton {M : AssortmentModel} {i : ℕ}
    (h : 0 < M.soloValue i) :
    M.breakEvenCompliance < ENNReal.ofReal (M.compliance {i} i) := by
  have hwPos : 0 < M.maxItemValue := M.maxItemValue_pos_of_soloValue_pos h
  have hqPos : 0 < M.compliance {i} i := M.compliance_singleton_pos_of_soloValue_pos h
  rw [breakEvenCompliance_of_pos hwPos, ENNReal.ofReal_lt_ofReal_iff hqPos]
  exact M.breakEvenComplianceReal_lt_singleton h

/-- Feasibility of a file $S$ under `M` for pool horizon $N$ and token budget $B$. -/
def IsFeasibleFile (M : AssortmentModel) (B : ℝ) (N : ℕ) (S : Finset ℕ) : Prop :=
  Papers.arxiv_2610_11007.IsFeasibleFile M.tokenCost B N S

/-- Definitional unfolding lemma for `AssortmentModel.IsFeasibleFile`. -/
theorem isFeasibleFile_def (M : AssortmentModel) (B : ℝ) (N : ℕ) (S : Finset ℕ) :
    M.IsFeasibleFile B N S ↔
      Papers.arxiv_2610_11007.IsFeasibleFile M.tokenCost B N S :=
  Iff.rfl

/-- Optimality of a file $S$ under `M` for pool horizon $N$ and token budget $B$. -/
def IsOptimalFile (M : AssortmentModel) (B : ℝ) (N : ℕ) (S : Finset ℕ) : Prop :=
  Papers.arxiv_2610_11007.IsOptimalFile M.tokenCost M.itemValue M.compliance M.tokenPrice B N S

/-- Definitional unfolding lemma for `AssortmentModel.IsOptimalFile`. -/
theorem isOptimalFile_def (M : AssortmentModel) (B : ℝ) (N : ℕ) (S : Finset ℕ) :
    M.IsOptimalFile B N S ↔
      Papers.arxiv_2610_11007.IsOptimalFile
        M.tokenCost M.itemValue M.compliance M.tokenPrice B N S :=
  Iff.rfl

/-- Uncapped optimality of a file $S$ under `M` for pool horizon $N$. -/
def IsUncappedOptimalFile (M : AssortmentModel) (N : ℕ) (S : Finset ℕ) : Prop :=
  Papers.arxiv_2610_11007.IsUncappedOptimalFile
    M.tokenCost M.itemValue M.compliance M.tokenPrice N S

/-- Definitional unfolding lemma for `AssortmentModel.IsUncappedOptimalFile`. -/
theorem isUncappedOptimalFile_def (M : AssortmentModel) (N : ℕ) (S : Finset ℕ) :
    M.IsUncappedOptimalFile N S ↔
      Papers.arxiv_2610_11007.IsUncappedOptimalFile
        M.tokenCost M.itemValue M.compliance M.tokenPrice N S :=
  Iff.rfl

end AssortmentModel

/-! ### Monotone Dilution -/

/-- Monotone dilution property: adding instructions never raises the compliance of an
instruction already in the file. -/
def HasMonotoneDilution (q : Finset ℕ → ℕ → ℝ) : Prop :=
  ∀ S T : Finset ℕ, ∀ i ∈ S, q (S ∪ T) i ≤ q S i

/-- Definitional unfolding lemma for `HasMonotoneDilution`. -/
theorem hasMonotoneDilution_def (q : Finset ℕ → ℕ → ℝ) :
    HasMonotoneDilution q ↔ ∀ S T : Finset ℕ, ∀ i ∈ S, q (S ∪ T) i ≤ q S i :=
  Iff.rfl

/-- Under monotone dilution, compliance is antitone in the loaded file for every retained
instruction. -/
theorem HasMonotoneDilution.subset_le {q : Finset ℕ → ℕ → ℝ} (hq : HasMonotoneDilution q)
    {S S' : Finset ℕ} (hSS' : S ⊆ S') {i : ℕ} (hi : i ∈ S) :
    q S' i ≤ q S i := by
  have hUnion : S ∪ (S' \ S) = S' := Finset.union_sdiff_of_subset hSS'
  simpa [hUnion] using hq S (S' \ S) i hi

/-- Under monotone dilution, no instruction is followed more often in company than alone. -/
theorem HasMonotoneDilution.le_singleton {q : Finset ℕ → ℕ → ℝ} (hq : HasMonotoneDilution q)
    {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    q S i ≤ q {i} i :=
  hq.subset_le (Finset.singleton_subset_iff.mpr hi) (Finset.mem_singleton_self i)

/-- Under monotone dilution, deleting an item cannot decrease compliance of remaining
items. -/
theorem HasMonotoneDilution.erase_le {q : Finset ℕ → ℕ → ℝ} (hq : HasMonotoneDilution q)
    (S : Finset ℕ) (j : ℕ) {i : ℕ} (hi : i ∈ S.erase j) :
    q S i ≤ q (S.erase j) i :=
  hq.subset_le (Finset.erase_subset j S) hi

/-! ### Shared-Dilution Subclass -/

/-- Parametric shared-dilution subclass where compliance takes the form
$q_i(S) = \theta_i g(A(S))$ for $i \in S$, with $A(S) = \sum_{j \in S} a_j$. -/
@[ext]
structure SharedDilutionModel where
  /-- Token cost $c_i$ of instruction $i$. -/
  tokenCost : ℕ → ℝ
  /-- Uniform positive floor $c_{\min}$ on instruction token costs. -/
  cMin : ℝ
  /-- Relevance probability $p_i \in [0, 1]$ of instruction $i$. -/
  relevanceProb : ℕ → ℝ
  /-- Expected conditional gain $r_i \in \mathbb{R}$ of instruction $i$. -/
  conditionalGain : ℕ → ℝ
  /-- Per-token setup price $\kappa > 0$. -/
  tokenPrice : ℝ
  /-- Intrinsic compliance $\theta_i > 0$ of instruction $i$. -/
  intrinsicCompliance : ℕ → ℝ
  /-- Attention load $a_i > 0$ of instruction $i$. -/
  attentionLoad : ℕ → ℝ
  /-- Dilution curve $g : [0, \infty) \to (0, 1]$ on nonnegative file loads. -/
  dilutionCurve : ℝ → ℝ
  /-- The minimum token cost $c_{\min}$ is strictly positive. -/
  cMin_pos : 0 < cMin
  /-- Every instruction costs at least $c_{\min}$ tokens. -/
  cMin_le : ∀ i, cMin ≤ tokenCost i
  /-- Relevance probabilities are nonnegative. -/
  relevanceProb_nonneg : ∀ i, 0 ≤ relevanceProb i
  /-- Relevance probabilities are at most $1$. -/
  relevanceProb_le_one : ∀ i, relevanceProb i ≤ 1
  /-- The token price $\kappa$ is strictly positive. -/
  tokenPrice_pos : 0 < tokenPrice
  /-- The per-session item values $w_i = p_i r_i$ are bounded above across all candidates. -/
  bddAbove_itemValue : BddAbove (Set.range fun i ↦ relevanceProb i * conditionalGain i)
  /-- Intrinsic compliances $\theta_i$ are strictly positive. -/
  intrinsicCompliance_pos : ∀ i, 0 < intrinsicCompliance i
  /-- Attention loads $a_i$ are strictly positive. -/
  attentionLoad_pos : ∀ i, 0 < attentionLoad i
  /-- The dilution curve $g(x)$ is strictly positive for $x \ge 0$. -/
  dilutionCurve_pos : ∀ x, 0 ≤ x → 0 < dilutionCurve x
  /-- The dilution curve $g(x)$ is at most $1$ for $x \ge 0$. -/
  dilutionCurve_le_one : ∀ x, 0 ≤ x → dilutionCurve x ≤ 1
  /-- The dilution curve $g$ is nonincreasing on $[0, \infty)$. -/
  dilutionCurve_antitone : AntitoneOn dilutionCurve (Set.Ici 0)
  /-- At zero load, the dilution curve equals $1$. -/
  dilutionCurve_zero : dilutionCurve 0 = 1
  /-- Every singleton compliance $\theta_i g(a_i)$ is strictly less than $1$. -/
  singleton_compliance_lt_one : ∀ i, intrinsicCompliance i * dilutionCurve (attentionLoad i) < 1

namespace SharedDilutionModel

/-- Total attention load $A(S) = \sum_{j \in S} a_j$ of a file $S$. -/
def fileLoad (M : SharedDilutionModel) (S : Finset ℕ) : ℝ :=
  ∑ j ∈ S, M.attentionLoad j

/-- Definitional unfolding lemma for `SharedDilutionModel.fileLoad`. -/
theorem fileLoad_def (M : SharedDilutionModel) (S : Finset ℕ) :
    M.fileLoad S = ∑ j ∈ S, M.attentionLoad j := rfl

/-- The empty file has zero attention load. -/
@[simp]
theorem fileLoad_empty (M : SharedDilutionModel) : M.fileLoad ∅ = 0 := by
  simp [fileLoad_def]

/-- Attention load of a singleton file. -/
@[simp]
theorem fileLoad_singleton (M : SharedDilutionModel) (i : ℕ) :
    M.fileLoad {i} = M.attentionLoad i := by
  simp [fileLoad_def]

/-- File attention load is always nonnegative. -/
theorem fileLoad_nonneg (M : SharedDilutionModel) (S : Finset ℕ) : 0 ≤ M.fileLoad S :=
  Finset.sum_nonneg fun j _ ↦ le_of_lt (M.attentionLoad_pos j)

/-- File attention load is monotone under set inclusion. -/
theorem fileLoad_mono (M : SharedDilutionModel) {S T : Finset ℕ} (hST : S ⊆ T) :
    M.fileLoad S ≤ M.fileLoad T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ ↦ le_of_lt (M.attentionLoad_pos j)

/-- Total intrinsic compliance $\Theta(S) = \sum_{i \in S} \theta_i$ of a file $S$. -/
def totalIntrinsic (M : SharedDilutionModel) (S : Finset ℕ) : ℝ :=
  ∑ i ∈ S, M.intrinsicCompliance i

/-- Definitional unfolding lemma for `SharedDilutionModel.totalIntrinsic`. -/
theorem totalIntrinsic_def (M : SharedDilutionModel) (S : Finset ℕ) :
    M.totalIntrinsic S = ∑ i ∈ S, M.intrinsicCompliance i := rfl

/-- The empty file has zero total intrinsic compliance. -/
@[simp]
theorem totalIntrinsic_empty (M : SharedDilutionModel) : M.totalIntrinsic ∅ = 0 := by
  simp [totalIntrinsic_def]

/-- Total intrinsic compliance of a singleton file. -/
@[simp]
theorem totalIntrinsic_singleton (M : SharedDilutionModel) (i : ℕ) :
    M.totalIntrinsic {i} = M.intrinsicCompliance i := by
  simp [totalIntrinsic_def]

/-- Total intrinsic compliance is nonnegative. -/
theorem totalIntrinsic_nonneg (M : SharedDilutionModel) (S : Finset ℕ) :
    0 ≤ M.totalIntrinsic S :=
  Finset.sum_nonneg fun i _ ↦ le_of_lt (M.intrinsicCompliance_pos i)

/-- Raw shared-dilution compliance expression $\theta_i g(A(S))$. -/
def rawCompliance (M : SharedDilutionModel) (S : Finset ℕ) (i : ℕ) : ℝ :=
  M.intrinsicCompliance i * M.dilutionCurve (M.fileLoad S)

/-- Definitional unfolding lemma for `SharedDilutionModel.rawCompliance`. -/
theorem rawCompliance_def (M : SharedDilutionModel) (S : Finset ℕ) (i : ℕ) :
    M.rawCompliance S i = M.intrinsicCompliance i * M.dilutionCurve (M.fileLoad S) := rfl

/-- Compliance function $q_i(S)$ induced by a shared-dilution model ($q_i(S) = \theta_i g(A(S))$
for $i \in S$, and $0$ for $i \notin S$). -/
def compliance (M : SharedDilutionModel) (S : Finset ℕ) (i : ℕ) : ℝ :=
  if i ∈ S then M.rawCompliance S i else 0

/-- Definitional unfolding lemma for `SharedDilutionModel.compliance`. -/
theorem compliance_def (M : SharedDilutionModel) (S : Finset ℕ) (i : ℕ) :
    M.compliance S i = if i ∈ S then M.rawCompliance S i else 0 := rfl

/-- For any loaded instruction $i \in S$, $q_i(S) = \theta_i g(A(S))$. -/
@[simp]
theorem compliance_of_mem (M : SharedDilutionModel) {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    M.compliance S i = M.intrinsicCompliance i * M.dilutionCurve (M.fileLoad S) := by
  simp [compliance_def, rawCompliance_def, hi]

/-- For any absent instruction $i \notin S$, $q_i(S) = 0$. -/
@[simp]
theorem compliance_of_notMem (M : SharedDilutionModel) {S : Finset ℕ} {i : ℕ} (hi : i ∉ S) :
    M.compliance S i = 0 := by
  simp [compliance_def, hi]

/-- Shared-dilution compliance is always nonnegative. -/
theorem compliance_nonneg (M : SharedDilutionModel) (S : Finset ℕ) (i : ℕ) :
    0 ≤ M.compliance S i := by
  by_cases hi : i ∈ S
  · rw [M.compliance_of_mem hi]
    exact mul_nonneg (le_of_lt (M.intrinsicCompliance_pos i))
      (le_of_lt (M.dilutionCurve_pos _ (M.fileLoad_nonneg S)))
  · rw [M.compliance_of_notMem hi]

/-- Shared-dilution compliance is strictly positive for loaded instructions. -/
theorem compliance_pos_of_mem (M : SharedDilutionModel) {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    0 < M.compliance S i := by
  rw [M.compliance_of_mem hi]
  exact mul_pos (M.intrinsicCompliance_pos i)
    (M.dilutionCurve_pos _ (M.fileLoad_nonneg S))

/-- Shared-dilution compliance is strictly less than $1$ for every pair $(S, i)$. -/
theorem compliance_lt_one (M : SharedDilutionModel) (S : Finset ℕ) (i : ℕ) :
    M.compliance S i < 1 := by
  by_cases hi : i ∈ S
  · rw [M.compliance_of_mem hi]
    have hLoadLe : M.attentionLoad i ≤ M.fileLoad S := by
      simpa using M.fileLoad_mono (Finset.singleton_subset_iff.mpr hi)
    have hCurveLe : M.dilutionCurve (M.fileLoad S) ≤ M.dilutionCurve (M.attentionLoad i) :=
      M.dilutionCurve_antitone (le_of_lt (M.attentionLoad_pos i))
        (M.fileLoad_nonneg S) hLoadLe
    have hProdLe :
        M.intrinsicCompliance i * M.dilutionCurve (M.fileLoad S) ≤
          M.intrinsicCompliance i * M.dilutionCurve (M.attentionLoad i) :=
      mul_le_mul_of_nonneg_left hCurveLe (le_of_lt (M.intrinsicCompliance_pos i))
    exact lt_of_le_of_lt hProdLe (M.singleton_compliance_lt_one i)
  · rw [M.compliance_of_notMem hi]
    norm_num

/-- Embed a `SharedDilutionModel` into the general `AssortmentModel`. -/
def toAssortmentModel (M : SharedDilutionModel) : AssortmentModel where
  tokenCost := M.tokenCost
  cMin := M.cMin
  relevanceProb := M.relevanceProb
  conditionalGain := M.conditionalGain
  compliance := M.compliance
  tokenPrice := M.tokenPrice
  cMin_pos := M.cMin_pos
  cMin_le := M.cMin_le
  relevanceProb_nonneg := M.relevanceProb_nonneg
  relevanceProb_le_one := M.relevanceProb_le_one
  compliance_nonneg := M.compliance_nonneg
  compliance_lt_one := M.compliance_lt_one
  tokenPrice_pos := M.tokenPrice_pos
  bddAbove_itemValue := M.bddAbove_itemValue

/-- Projection simp lemma for `toAssortmentModel.tokenCost`. -/
@[simp]
theorem toAssortmentModel_tokenCost (M : SharedDilutionModel) :
    M.toAssortmentModel.tokenCost = M.tokenCost := rfl

/-- Projection simp lemma for `toAssortmentModel.cMin`. -/
@[simp]
theorem toAssortmentModel_cMin (M : SharedDilutionModel) :
    M.toAssortmentModel.cMin = M.cMin := rfl

/-- Projection simp lemma for `toAssortmentModel.relevanceProb`. -/
@[simp]
theorem toAssortmentModel_relevanceProb (M : SharedDilutionModel) :
    M.toAssortmentModel.relevanceProb = M.relevanceProb := rfl

/-- Projection simp lemma for `toAssortmentModel.conditionalGain`. -/
@[simp]
theorem toAssortmentModel_conditionalGain (M : SharedDilutionModel) :
    M.toAssortmentModel.conditionalGain = M.conditionalGain := rfl

/-- Projection simp lemma for `toAssortmentModel.compliance`. -/
@[simp]
theorem toAssortmentModel_compliance (M : SharedDilutionModel) :
    M.toAssortmentModel.compliance = M.compliance := rfl

/-- Projection simp lemma for `toAssortmentModel.tokenPrice`. -/
@[simp]
theorem toAssortmentModel_tokenPrice (M : SharedDilutionModel) :
    M.toAssortmentModel.tokenPrice = M.tokenPrice := rfl

/-- Every shared-dilution model satisfies monotone dilution. -/
theorem hasMonotoneDilution (M : SharedDilutionModel) :
    HasMonotoneDilution M.toAssortmentModel.compliance := by
  intro S T i hi
  have hiUnion : i ∈ S ∪ T := Finset.mem_union_left T hi
  rw [toAssortmentModel_compliance, M.compliance_of_mem hiUnion, M.compliance_of_mem hi]
  have hLoadLe : M.fileLoad S ≤ M.fileLoad (S ∪ T) :=
    M.fileLoad_mono Finset.subset_union_left
  have hCurveLe : M.dilutionCurve (M.fileLoad (S ∪ T)) ≤ M.dilutionCurve (M.fileLoad S) :=
    M.dilutionCurve_antitone (M.fileLoad_nonneg S) (M.fileLoad_nonneg (S ∪ T)) hLoadLe
  exact mul_le_mul_of_nonneg_left hCurveLe (le_of_lt (M.intrinsicCompliance_pos i))

/-- Under shared dilution, the compliance ratio $q_i(S)/q_j(S) = \theta_i/\theta_j$ is
independent of the file $S$ for any $i, j \in S$. -/
theorem compliance_div_eq (M : SharedDilutionModel) {S : Finset ℕ} {i j : ℕ}
    (hi : i ∈ S) (hj : j ∈ S) :
    M.compliance S i / M.compliance S j =
      M.intrinsicCompliance i / M.intrinsicCompliance j := by
  rw [M.compliance_of_mem hi, M.compliance_of_mem hj]
  have hgNe : M.dilutionCurve (M.fileLoad S) ≠ 0 :=
    ne_of_gt (M.dilutionCurve_pos _ (M.fileLoad_nonneg S))
  exact mul_div_mul_right _ _ hgNe

/-- Under shared dilution, the singleton compliance is $q_i(\{i\}) = \theta_i g(a_i)$. -/
theorem singleton_compliance_eq (M : SharedDilutionModel) (i : ℕ) :
    M.compliance {i} i = M.intrinsicCompliance i * M.dilutionCurve (M.attentionLoad i) := by
  rw [M.compliance_of_mem (Finset.mem_singleton_self i), M.fileLoad_singleton]

/-- Under shared dilution, gross value factors as $R_0(S) = g(A(S)) \sum_{i \in S} w_i \theta_i$. -/
theorem grossValue_eq (M : SharedDilutionModel) (S : Finset ℕ) :
    M.toAssortmentModel.grossValue S =
      M.dilutionCurve (M.fileLoad S) *
        ∑ i ∈ S, M.toAssortmentModel.itemValue i * M.intrinsicCompliance i := by
  rw [AssortmentModel.grossValue_def, Papers.arxiv_2610_11007.grossValue_def,
    toAssortmentModel_compliance]
  calc
    ∑ i ∈ S, M.toAssortmentModel.itemValue i * M.compliance S i
        = ∑ i ∈ S, M.toAssortmentModel.itemValue i *
            (M.intrinsicCompliance i * M.dilutionCurve (M.fileLoad S)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [M.compliance_of_mem hi]
    _ = ∑ i ∈ S, (M.toAssortmentModel.itemValue i * M.intrinsicCompliance i) *
          M.dilutionCurve (M.fileLoad S) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = (∑ i ∈ S, M.toAssortmentModel.itemValue i * M.intrinsicCompliance i) *
          M.dilutionCurve (M.fileLoad S) := (Finset.sum_mul S _ _).symm
    _ = M.dilutionCurve (M.fileLoad S) *
          ∑ i ∈ S, M.toAssortmentModel.itemValue i * M.intrinsicCompliance i := mul_comm _ _

end SharedDilutionModel

/-! ### Compliance Mass and Attention Capacity -/

/-- Total compliance $Q(S) = \sum_{i \in S} q_i(S)$ of a file $S$. -/
def totalCompliance (q : Finset ℕ → ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ i ∈ S, q S i

/-- Definitional unfolding lemma for `totalCompliance`. -/
theorem totalCompliance_def (q : Finset ℕ → ℕ → ℝ) (S : Finset ℕ) :
    totalCompliance q S = ∑ i ∈ S, q S i := rfl

/-- The empty file has zero total compliance. -/
@[simp]
theorem totalCompliance_empty (q : Finset ℕ → ℕ → ℝ) : totalCompliance q ∅ = 0 := by
  simp [totalCompliance_def]

/-- Total compliance of a singleton file. -/
@[simp]
theorem totalCompliance_singleton (q : Finset ℕ → ℕ → ℝ) (i : ℕ) :
    totalCompliance q {i} = q {i} i := by
  simp [totalCompliance_def]

/-- Total compliance is nonnegative when individual compliances are nonnegative. -/
theorem totalCompliance_nonneg {q : Finset ℕ → ℕ → ℝ} (hq : ∀ S i, 0 ≤ q S i) (S : Finset ℕ) :
    0 ≤ totalCompliance q S :=
  Finset.sum_nonneg fun i _ ↦ hq S i

/-- Total compliance is at most $|S|$ when individual compliances are at most $1$. -/
theorem totalCompliance_le_card {q : Finset ℕ → ℕ → ℝ} (hq : ∀ S i, q S i ≤ 1) (S : Finset ℕ) :
    totalCompliance q S ≤ S.card := by
  calc
    totalCompliance q S = ∑ i ∈ S, q S i := rfl
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hq S i
    _ = S.card := by simp

/-- Compliance mass $M(n) = \sup \{Q(S) : |S| = n\}$ over files of size $n$. -/
noncomputable def complianceMass (q : Finset ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ S : Finset ℕ, S.card = n ∧ totalCompliance q S = x}

/-- Definitional unfolding lemma for `complianceMass`. -/
theorem complianceMass_def (q : Finset ℕ → ℕ → ℝ) (n : ℕ) :
    complianceMass q n = sSup {x : ℝ | ∃ S : Finset ℕ, S.card = n ∧ totalCompliance q S = x} :=
  rfl

/-- The set of total compliances of $n$-item files is always nonempty. -/
private theorem complianceMass_set_nonempty (q : Finset ℕ → ℕ → ℝ) (n : ℕ) :
    {x : ℝ | ∃ S : Finset ℕ, S.card = n ∧ totalCompliance q S = x}.Nonempty :=
  ⟨totalCompliance q (Finset.range n), ⟨Finset.range n, Finset.card_range n, rfl⟩⟩

/-- The set of total compliances of $n$-item files is bounded above when $q \le 1$. -/
private theorem complianceMass_set_bddAbove {q : Finset ℕ → ℕ → ℝ} (hq : ∀ S i, q S i ≤ 1)
    (n : ℕ) :
    BddAbove {x : ℝ | ∃ S : Finset ℕ, S.card = n ∧ totalCompliance q S = x} := by
  refine ⟨(n : ℝ), ?_⟩
  rintro x ⟨S, rfl, rfl⟩
  exact totalCompliance_le_card hq S

/-- Compliance mass at size $0$ is $0$. -/
@[simp]
theorem complianceMass_zero (q : Finset ℕ → ℕ → ℝ) : complianceMass q 0 = 0 := by
  have hEq : {x : ℝ | ∃ S : Finset ℕ, S.card = 0 ∧ totalCompliance q S = x} = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.card_eq_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, rfl, rfl⟩
      simp
    · rintro rfl
      exact ⟨∅, rfl, by simp⟩
  rw [complianceMass_def, hEq, csSup_singleton]

/-- Compliance mass $M(n)$ is nonnegative when $q \ge 0$. -/
theorem nonneg_complianceMass {q : Finset ℕ → ℕ → ℝ} (hq : ∀ S i, 0 ≤ q S i) (n : ℕ) :
    0 ≤ complianceMass q n := by
  by_cases hBdd : BddAbove {x : ℝ | ∃ S : Finset ℕ, S.card = n ∧ totalCompliance q S = x}
  · exact le_trans (totalCompliance_nonneg hq (Finset.range n))
      (le_csSup hBdd ⟨Finset.range n, Finset.card_range n, rfl⟩)
  · rw [complianceMass_def, Real.sSup_of_not_bddAbove hBdd]

/-- Compliance mass $M(n)$ is at most $n$ when $q \le 1$. -/
theorem complianceMass_le_card {q : Finset ℕ → ℕ → ℝ} (hq : ∀ S i, q S i ≤ 1) (n : ℕ) :
    complianceMass q n ≤ n := by
  refine csSup_le (complianceMass_set_nonempty q n) ?_
  rintro x ⟨S, rfl, rfl⟩
  exact totalCompliance_le_card hq S

/-- Every file's total compliance is bounded above by the compliance mass at its cardinality. -/
theorem totalCompliance_le_complianceMass {q : Finset ℕ → ℕ → ℝ} (hq : ∀ S i, q S i ≤ 1)
    (S : Finset ℕ) :
    totalCompliance q S ≤ complianceMass q S.card :=
  le_csSup (complianceMass_set_bddAbove hq S.card) ⟨S, rfl, rfl⟩

/-- Upper bound on `complianceMass q n` from a uniform upper bound on $n$-item files. -/
theorem complianceMass_le_of_forall {q : Finset ℕ → ℕ → ℝ} {n : ℕ} {c : ℝ}
    (hc : ∀ S : Finset ℕ, S.card = n → totalCompliance q S ≤ c) :
    complianceMass q n ≤ c := by
  refine csSup_le (complianceMass_set_nonempty q n) ?_
  rintro x ⟨S, hCard, rfl⟩
  exact hc S hCard

/-- Total compliance $Q(S)$ under an `AssortmentModel`. -/
def AssortmentModel.totalCompliance (M : AssortmentModel) (S : Finset ℕ) : ℝ :=
  Papers.arxiv_2610_11007.totalCompliance M.compliance S

/-- Definitional unfolding lemma for `AssortmentModel.totalCompliance`. -/
theorem AssortmentModel.totalCompliance_def (M : AssortmentModel) (S : Finset ℕ) :
    M.totalCompliance S = Papers.arxiv_2610_11007.totalCompliance M.compliance S := rfl

/-- Compliance mass $M(n)$ under an `AssortmentModel`. -/
noncomputable def AssortmentModel.complianceMass (M : AssortmentModel) (n : ℕ) : ℝ :=
  Papers.arxiv_2610_11007.complianceMass M.compliance n

/-- Definitional unfolding lemma for `AssortmentModel.complianceMass`. -/
theorem AssortmentModel.complianceMass_def (M : AssortmentModel) (n : ℕ) :
    M.complianceMass n = Papers.arxiv_2610_11007.complianceMass M.compliance n := rfl

/-- Bounded average compliance condition: $\limsup_{n \to \infty} M(n) / n < \rho$. -/
def HasBoundedAvgCompliance (M : AssortmentModel) : Prop :=
  Filter.limsup (fun n : ℕ ↦ (complianceMass M.compliance n / (n : ℝ) : EReal))
    Filter.atTop < (M.breakEvenCompliance : EReal)

/-- Definitional unfolding lemma for `HasBoundedAvgCompliance`. -/
theorem hasBoundedAvgCompliance_def (M : AssortmentModel) :
    HasBoundedAvgCompliance M ↔
      Filter.limsup (fun n : ℕ ↦ (complianceMass M.compliance n / (n : ℝ) : EReal))
        Filter.atTop < (M.breakEvenCompliance : EReal) :=
  Iff.rfl

/-- When $\bar w > 0$, `HasBoundedAvgCompliance M` is equivalent to the `EReal` limsup being
strictly less than `breakEvenComplianceReal`. -/
theorem hasBoundedAvgCompliance_iff_real {M : AssortmentModel} (hw : 0 < M.maxItemValue) :
    HasBoundedAvgCompliance M ↔
      Filter.limsup (fun n : ℕ ↦ (complianceMass M.compliance n / (n : ℝ) : EReal))
        Filter.atTop < (M.breakEvenComplianceReal : EReal) := by
  rw [hasBoundedAvgCompliance_def, M.breakEvenCompliance_of_pos hw]
  have hNonneg : 0 ≤ M.breakEvenComplianceReal := le_of_lt (M.breakEvenComplianceReal_pos hw)
  have hEq :
      ((ENNReal.ofReal M.breakEvenComplianceReal : ℝ≥0∞) : EReal) =
        (M.breakEvenComplianceReal : EReal) := by
    simp [max_eq_left hNonneg]
  rw [hEq]

/-- When $\bar w > 0$ and `HasBoundedAvgCompliance M` holds, there exists $c < \rho$ such that
$M(n) \le c n$ for all sufficiently large $n$. -/
theorem exists_lt_breakEven_eventually_le {M : AssortmentModel} (hw : 0 < M.maxItemValue)
    (hBdd : HasBoundedAvgCompliance M) :
    ∃ c < M.breakEvenComplianceReal,
      ∀ᶠ n in Filter.atTop, complianceMass M.compliance n ≤ c * (n : ℝ) := by
  rw [hasBoundedAvgCompliance_iff_real hw] at hBdd
  obtain ⟨y, hy1, hy2⟩ := EReal.exists_between_coe_real hBdd
  refine ⟨y, EReal.coe_lt_coe_iff.mp hy2, ?_⟩
  have hEv : ∀ᶠ n in Filter.atTop,
      (complianceMass M.compliance n / (n : ℝ) : EReal) < (y : EReal) :=
    Filter.eventually_lt_of_limsup_lt hy1
  filter_upwards [hEv, Filter.eventually_ge_atTop 1] with n hnLt hnOne
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hnOne
  have hnReal : complianceMass M.compliance n / (n : ℝ) < y := EReal.coe_lt_coe_iff.mp hnLt
  exact le_of_lt ((div_lt_iff₀ hnPos).mp hnReal)

/-- Uniform attention capacity condition: $0 \le \bar Q$ and $Q(S) \le \bar Q$ for every finite
file $S$. -/
def HasAttentionCapacity (q : Finset ℕ → ℕ → ℝ) (QBar : ℝ) : Prop :=
  0 ≤ QBar ∧ ∀ S : Finset ℕ, totalCompliance q S ≤ QBar

/-- Definitional unfolding lemma for `HasAttentionCapacity`. -/
theorem hasAttentionCapacity_def (q : Finset ℕ → ℕ → ℝ) (QBar : ℝ) :
    HasAttentionCapacity q QBar ↔ 0 ≤ QBar ∧ ∀ S : Finset ℕ, totalCompliance q S ≤ QBar :=
  Iff.rfl

/-- Under uniform attention capacity $\bar Q$, every compliance mass satisfies $M(n) \le \bar Q$. -/
theorem complianceMass_le_of_hasAttentionCapacity {q : Finset ℕ → ℕ → ℝ} {QBar : ℝ}
    (hQ : HasAttentionCapacity q QBar) (n : ℕ) :
    complianceMass q n ≤ QBar :=
  complianceMass_le_of_forall fun S _ ↦ hQ.2 S

/-- Uniform attention capacity implies bounded average compliance. -/
theorem hasBoundedAvgCompliance_of_hasAttentionCapacity {M : AssortmentModel} {QBar : ℝ}
    (hQ : HasAttentionCapacity M.compliance QBar) :
    HasBoundedAvgCompliance M := by
  rw [hasBoundedAvgCompliance_def]
  by_cases hw : 0 < M.maxItemValue
  · rw [M.breakEvenCompliance_of_pos hw]
    have hRhoPos : 0 < M.breakEvenComplianceReal := M.breakEvenComplianceReal_pos hw
    have hEq :
        ((ENNReal.ofReal M.breakEvenComplianceReal : ℝ≥0∞) : EReal) =
          (M.breakEvenComplianceReal : EReal) := by
      simp [max_eq_left (le_of_lt hRhoPos)]
    rw [hEq]
    set eps : ℝ := M.breakEvenComplianceReal / 2
    have hEpsPos : 0 < eps := half_pos hRhoPos
    have hEpsLt : eps < M.breakEvenComplianceReal := half_lt_self hRhoPos
    obtain ⟨N, hN⟩ := exists_nat_gt (QBar / eps)
    have hEv : ∀ᶠ n in Filter.atTop,
        (complianceMass M.compliance n / (n : ℝ) : EReal) ≤ (eps : EReal) := by
      filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
      have hnGeN : N ≤ n := le_trans (le_max_left N 1) hn
      have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans (le_max_right N 1) hn)
      have hQDiv : QBar / (n : ℝ) ≤ eps := by
        have hLt : QBar / eps < n := lt_of_lt_of_le hN (Nat.cast_le.mpr hnGeN)
        rw [div_lt_iff₀ hEpsPos] at hLt
        rw [div_le_iff₀ hnPos]
        linarith
      have hMassLe : complianceMass M.compliance n ≤ QBar :=
        complianceMass_le_of_hasAttentionCapacity hQ n
      have hDivLe : complianceMass M.compliance n / (n : ℝ) ≤ eps :=
        le_trans (div_le_div_of_nonneg_right hMassLe (le_of_lt hnPos)) hQDiv
      exact EReal.coe_le_coe_iff.mpr hDivLe
    have hLimLe :
        Filter.limsup (fun n : ℕ ↦ (complianceMass M.compliance n / (n : ℝ) : EReal))
          Filter.atTop ≤ (eps : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault) hEv
    exact lt_of_le_of_lt hLimLe (EReal.coe_lt_coe_iff.mpr hEpsLt)
  · have hwEq : M.maxItemValue = 0 := le_antisymm (not_lt.mp hw) M.nonneg_maxItemValue
    rw [M.breakEvenCompliance_of_eq_zero hwEq]
    have hEv : ∀ᶠ n in Filter.atTop,
        (complianceMass M.compliance n / (n : ℝ) : EReal) ≤ (1 : EReal) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hMassLe : complianceMass M.compliance n ≤ n :=
        complianceMass_le_card M.compliance_le_one n
      have hDivLe : complianceMass M.compliance n / (n : ℝ) ≤ 1 :=
        (div_le_one hnPos).mpr hMassLe
      exact EReal.coe_le_coe_iff.mpr hDivLe
    have hLimLe :
        Filter.limsup (fun n : ℕ ↦ (complianceMass M.compliance n / (n : ℝ) : EReal))
          Filter.atTop ≤ (1 : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault) hEv
    exact lt_of_le_of_lt hLimLe (EReal.coe_lt_top 1)

namespace SharedDilutionModel

/-- Maximum intrinsic-compliance-to-load ratio $\chi = \sup_i (\theta_i / a_i)$. -/
noncomputable def chi (M : SharedDilutionModel) : ℝ :=
  ⨆ i : ℕ, M.intrinsicCompliance i / M.attentionLoad i

/-- Definitional unfolding lemma for `SharedDilutionModel.chi`. -/
theorem chi_def (M : SharedDilutionModel) :
    M.chi = ⨆ i : ℕ, M.intrinsicCompliance i / M.attentionLoad i := rfl

/-- Peak load-weighted dilution factor $\bar G = \sup_{x \ge 0} x g(x)$. -/
noncomputable def GBar (M : SharedDilutionModel) : ℝ :=
  sSup ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)

/-- Definitional unfolding lemma for `SharedDilutionModel.GBar`. -/
theorem GBar_def (M : SharedDilutionModel) :
    M.GBar = sSup ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0) := rfl

/-- The constant $\chi$ is always nonnegative. -/
theorem nonneg_chi (M : SharedDilutionModel) : 0 ≤ M.chi := by
  by_cases hBdd : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i)
  · have hPos : 0 ≤ M.intrinsicCompliance 0 / M.attentionLoad 0 :=
      div_nonneg (le_of_lt (M.intrinsicCompliance_pos 0)) (le_of_lt (M.attentionLoad_pos 0))
    exact le_trans hPos (le_ciSup hBdd 0)
  · rw [chi_def, iSup, Real.sSup_of_not_bddAbove hBdd]

/-- The constant $\bar G$ is always nonnegative. -/
theorem nonneg_GBar (M : SharedDilutionModel) : 0 ≤ M.GBar := by
  by_cases hBdd : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)
  · have hMem : (0 : ℝ) ∈ (fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0 :=
      ⟨0, le_rfl, by simp⟩
    exact le_csSup hBdd hMem
  · rw [GBar_def, Real.sSup_of_not_bddAbove hBdd]

/-- Under shared dilution, total compliance factors as $Q(S) = \Theta(S) g(A(S))$. -/
theorem totalCompliance_eq (M : SharedDilutionModel) (S : Finset ℕ) :
    M.toAssortmentModel.totalCompliance S =
      M.totalIntrinsic S * M.dilutionCurve (M.fileLoad S) := by
  rw [AssortmentModel.totalCompliance_def, totalCompliance_def, toAssortmentModel_compliance]
  calc
    ∑ i ∈ S, M.compliance S i
        = ∑ i ∈ S, M.intrinsicCompliance i * M.dilutionCurve (M.fileLoad S) :=
          Finset.sum_congr rfl fun i hi ↦ M.compliance_of_mem hi
    _ = (∑ i ∈ S, M.intrinsicCompliance i) * M.dilutionCurve (M.fileLoad S) :=
          (Finset.sum_mul S _ _).symm
    _ = M.totalIntrinsic S * M.dilutionCurve (M.fileLoad S) := rfl

/-- Under shared dilution, when $\chi < \infty$ and $\bar G < \infty$, the model satisfies
uniform attention capacity with $\bar Q = \chi \bar G$. -/
theorem hasAttentionCapacity (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) :
    HasAttentionCapacity M.toAssortmentModel.compliance (M.chi * M.GBar) := by
  refine ⟨mul_nonneg M.nonneg_chi M.nonneg_GBar, fun S ↦ ?_⟩
  change M.toAssortmentModel.totalCompliance S ≤ M.chi * M.GBar
  rw [M.totalCompliance_eq S]
  have hThetaLe : M.totalIntrinsic S ≤ M.chi * M.fileLoad S := by
    calc
      M.totalIntrinsic S = ∑ i ∈ S, M.intrinsicCompliance i := rfl
      _ ≤ ∑ i ∈ S, M.chi * M.attentionLoad i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hRatio : M.intrinsicCompliance i / M.attentionLoad i ≤ M.chi := le_ciSup hChi i
        exact (div_le_iff₀ (M.attentionLoad_pos i)).mp hRatio
      _ = M.chi * ∑ i ∈ S, M.attentionLoad i := (Finset.mul_sum S _ _).symm
      _ = M.chi * M.fileLoad S := rfl
  have hgPos : 0 < M.dilutionCurve (M.fileLoad S) :=
    M.dilutionCurve_pos _ (M.fileLoad_nonneg S)
  have hProdLe :
      M.totalIntrinsic S * M.dilutionCurve (M.fileLoad S) ≤
        M.chi * (M.fileLoad S * M.dilutionCurve (M.fileLoad S)) := by
    calc
      M.totalIntrinsic S * M.dilutionCurve (M.fileLoad S)
          ≤ (M.chi * M.fileLoad S) * M.dilutionCurve (M.fileLoad S) :=
        mul_le_mul_of_nonneg_right hThetaLe (le_of_lt hgPos)
      _ = M.chi * (M.fileLoad S * M.dilutionCurve (M.fileLoad S)) := mul_assoc _ _ _
  have hLoadCurveLe : M.fileLoad S * M.dilutionCurve (M.fileLoad S) ≤ M.GBar :=
    le_csSup hG ⟨M.fileLoad S, M.fileLoad_nonneg S, rfl⟩
  exact le_trans hProdLe (mul_le_mul_of_nonneg_left hLoadCurveLe M.nonneg_chi)

/-- Under shared dilution, if attention loads have a positive floor $a_i \ge a_{\min} > 0$,
intrinsic compliances are bounded above, and
$(\sup_i \theta_i) \cdot \lim_{x \to \infty} g(x) < \rho$, then `HasBoundedAvgCompliance`
holds. -/
theorem hasBoundedAvgCompliance_of_tendsto (M : SharedDilutionModel)
    {aMin : ℝ} (haMinPos : 0 < aMin) (haMinLe : ∀ i, aMin ≤ M.attentionLoad i)
    (hTheta : BddAbove (Set.range M.intrinsicCompliance))
    {L : ℝ} (hLim : Filter.Tendsto M.dilutionCurve Filter.atTop (nhds L))
    (hLt : ENNReal.ofReal ((⨆ i, M.intrinsicCompliance i) * L) <
      M.toAssortmentModel.breakEvenCompliance) :
    HasBoundedAvgCompliance M.toAssortmentModel := by
  rw [hasBoundedAvgCompliance_def]
  set thetaBar : ℝ := ⨆ i, M.intrinsicCompliance i
  have hThetaPos : 0 < thetaBar :=
    lt_of_lt_of_le (M.intrinsicCompliance_pos 0) (le_ciSup hTheta 0)
  by_cases hw : 0 < M.toAssortmentModel.maxItemValue
  · rw [M.toAssortmentModel.breakEvenCompliance_of_pos hw] at hLt ⊢
    have hRhoPos : 0 < M.toAssortmentModel.breakEvenComplianceReal :=
      M.toAssortmentModel.breakEvenComplianceReal_pos hw
    have hEq :
        ((ENNReal.ofReal M.toAssortmentModel.breakEvenComplianceReal : ℝ≥0∞) : EReal) =
          (M.toAssortmentModel.breakEvenComplianceReal : EReal) := by
      simp [max_eq_left (le_of_lt hRhoPos)]
    rw [hEq]
    have hProdLt : thetaBar * L < M.toAssortmentModel.breakEvenComplianceReal :=
      (ENNReal.ofReal_lt_ofReal_iff hRhoPos).mp hLt
    set mid : ℝ := (thetaBar * L + M.toAssortmentModel.breakEvenComplianceReal) / 2
    have hProdLtMid : thetaBar * L < mid := by
      dsimp [mid]
      linarith
    have hMidLtRho : mid < M.toAssortmentModel.breakEvenComplianceReal := by
      dsimp [mid]
      linarith
    have hTendstoLoad :
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * aMin) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt (b / aMin)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hLtLoad : b / aMin < n := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      exact le_of_lt ((div_lt_iff₀ haMinPos).mp hLtLoad)
    have hTendstoProd :
        Filter.Tendsto (fun n : ℕ ↦ thetaBar * M.dilutionCurve ((n : ℝ) * aMin))
          Filter.atTop (nhds (thetaBar * L)) :=
      tendsto_const_nhds.mul (hLim.comp hTendstoLoad)
    have hEvProd :
        ∀ᶠ n : ℕ in Filter.atTop, thetaBar * M.dilutionCurve ((n : ℝ) * aMin) < mid :=
      hTendstoProd.eventually (Iio_mem_nhds hProdLtMid)
    have hEvDiv :
        ∀ᶠ n in Filter.atTop,
          (complianceMass M.toAssortmentModel.compliance n / (n : ℝ) : EReal) ≤ (mid : EReal) := by
      filter_upwards [hEvProd, Filter.eventually_ge_atTop 1] with n hnProd hnOne
      have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hnOne
      have hMassLe :
          complianceMass M.toAssortmentModel.compliance n ≤
            (n : ℝ) * thetaBar * M.dilutionCurve ((n : ℝ) * aMin) := by
        refine complianceMass_le_of_forall fun S hCard ↦ ?_
        change M.toAssortmentModel.totalCompliance S ≤ _
        rw [M.totalCompliance_eq S]
        have hIntrinsicLe : M.totalIntrinsic S ≤ (n : ℝ) * thetaBar := by
          calc
            M.totalIntrinsic S = ∑ i ∈ S, M.intrinsicCompliance i := rfl
            _ ≤ ∑ _i ∈ S, thetaBar := Finset.sum_le_sum fun i _ ↦ le_ciSup hTheta i
            _ = (n : ℝ) * thetaBar := by simp [hCard]
        have hLoadGe : (n : ℝ) * aMin ≤ M.fileLoad S := by
          calc
            (n : ℝ) * aMin = ∑ _i ∈ S, aMin := by simp [hCard]
            _ ≤ ∑ i ∈ S, M.attentionLoad i := Finset.sum_le_sum fun i _ ↦ haMinLe i
            _ = M.fileLoad S := rfl
        have hMinLoadNonneg : 0 ≤ (n : ℝ) * aMin := mul_nonneg (le_of_lt hnPos) (le_of_lt haMinPos)
        have hCurveLe :
            M.dilutionCurve (M.fileLoad S) ≤ M.dilutionCurve ((n : ℝ) * aMin) :=
          M.dilutionCurve_antitone hMinLoadNonneg (M.fileLoad_nonneg S) hLoadGe
        have hgPos : 0 < M.dilutionCurve (M.fileLoad S) :=
          M.dilutionCurve_pos _ (M.fileLoad_nonneg S)
        calc
          M.totalIntrinsic S * M.dilutionCurve (M.fileLoad S)
              ≤ ((n : ℝ) * thetaBar) * M.dilutionCurve (M.fileLoad S) :=
            mul_le_mul_of_nonneg_right hIntrinsicLe (le_of_lt hgPos)
          _ ≤ ((n : ℝ) * thetaBar) * M.dilutionCurve ((n : ℝ) * aMin) :=
            mul_le_mul_of_nonneg_left hCurveLe (mul_nonneg (le_of_lt hnPos) (le_of_lt hThetaPos))
      have hDivLe :
          complianceMass M.toAssortmentModel.compliance n / (n : ℝ) ≤ mid := by
        rw [div_le_iff₀ hnPos]
        calc
          complianceMass M.toAssortmentModel.compliance n
              ≤ (n : ℝ) * thetaBar * M.dilutionCurve ((n : ℝ) * aMin) := hMassLe
          _ = (thetaBar * M.dilutionCurve ((n : ℝ) * aMin)) * (n : ℝ) := by ring
          _ ≤ mid * (n : ℝ) := mul_le_mul_of_nonneg_right (le_of_lt hnProd) (le_of_lt hnPos)
      exact EReal.coe_le_coe_iff.mpr hDivLe
    have hLimLe :
        Filter.limsup
          (fun n : ℕ ↦ (complianceMass M.toAssortmentModel.compliance n / (n : ℝ) : EReal))
          Filter.atTop ≤ (mid : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault) hEvDiv
    exact lt_of_le_of_lt hLimLe (EReal.coe_lt_coe_iff.mpr hMidLtRho)
  · have hwEq : M.toAssortmentModel.maxItemValue = 0 :=
      le_antisymm (not_lt.mp hw) M.toAssortmentModel.nonneg_maxItemValue
    rw [M.toAssortmentModel.breakEvenCompliance_of_eq_zero hwEq]
    have hEv : ∀ᶠ n in Filter.atTop,
        (complianceMass M.toAssortmentModel.compliance n / (n : ℝ) : EReal) ≤ (1 : EReal) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hMassLe : complianceMass M.toAssortmentModel.compliance n ≤ n :=
        complianceMass_le_card M.toAssortmentModel.compliance_le_one n
      exact EReal.coe_le_coe_iff.mpr ((div_le_one hnPos).mpr hMassLe)
    have hLimLe :
        Filter.limsup
          (fun n : ℕ ↦ (complianceMass M.toAssortmentModel.compliance n / (n : ℝ) : EReal))
          Filter.atTop ≤ (1 : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault) hEv
    exact lt_of_le_of_lt hLimLe (EReal.coe_lt_top 1)

/-- Under shared dilution, if attention loads have a positive floor $a_i \ge a_{\min} > 0$,
intrinsic compliances are bounded above, and $g(x) \to 0$ as $x \to \infty$, then
`HasBoundedAvgCompliance` holds unconditionally. -/
theorem hasBoundedAvgCompliance_of_vanishes (M : SharedDilutionModel)
    {aMin : ℝ} (haMinPos : 0 < aMin) (haMinLe : ∀ i, aMin ≤ M.attentionLoad i)
    (hTheta : BddAbove (Set.range M.intrinsicCompliance))
    (hVanish : Filter.Tendsto M.dilutionCurve Filter.atTop (nhds 0)) :
    HasBoundedAvgCompliance M.toAssortmentModel := by
  refine M.hasBoundedAvgCompliance_of_tendsto haMinPos haMinLe hTheta hVanish ?_
  simpa using M.toAssortmentModel.breakEvenCompliance_pos

end SharedDilutionModel

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Concrete shared-dilution instance with $c_i = 1$, $p_i = 1/2$, alternating helpful
($r_{2k} = 2$) and harmful ($r_{2k+1} = -1$) gains, $\kappa = 1/8$, $\theta_i = 1/2$, $a_i = 1$,
and rational dilution $g(x) = 1 / (1 + x)$. -/
noncomputable def benchmarkModel : SharedDilutionModel where
  tokenCost := fun _ ↦ 1
  cMin := 1
  relevanceProb := fun _ ↦ 1 / 2
  conditionalGain := fun i ↦ if i % 2 = 0 then 2 else -1
  tokenPrice := 1 / 8
  intrinsicCompliance := fun _ ↦ 1 / 2
  attentionLoad := fun _ ↦ 1
  dilutionCurve := fun x ↦ 1 / (1 + x)
  cMin_pos := by norm_num
  cMin_le := fun _ ↦ le_rfl
  relevanceProb_nonneg := fun _ ↦ by norm_num
  relevanceProb_le_one := fun _ ↦ by norm_num
  tokenPrice_pos := by norm_num
  bddAbove_itemValue := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp
    split_ifs <;> norm_num
  intrinsicCompliance_pos := fun _ ↦ by norm_num
  attentionLoad_pos := fun _ ↦ by norm_num
  dilutionCurve_pos := fun x hx ↦ by positivity
  dilutionCurve_le_one := fun x hx ↦ div_le_one_of_le₀ (by linarith) (by positivity)
  dilutionCurve_antitone := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  dilutionCurve_zero := by norm_num
  singleton_compliance_lt_one := fun _ ↦ by norm_num

/-- The benchmark model satisfies uniform attention capacity with $\bar Q = \chi \bar G$. -/
theorem benchmarkModel_hasAttentionCapacity :
    HasAttentionCapacity benchmarkModel.toAssortmentModel.compliance
      (benchmarkModel.chi * benchmarkModel.GBar) := by
  refine benchmarkModel.hasAttentionCapacity ⟨1 / 2, ?_⟩ ⟨1, ?_⟩
  · rintro _ ⟨i, rfl⟩
    change (1 / 2 : ℝ) / 1 ≤ 1 / 2
    norm_num
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x := hx
    change x * (1 / (1 + x)) ≤ 1
    rw [mul_one_div]
    exact div_le_one_of_le₀ (by linarith) (by positivity)

/-- The benchmark model satisfies bounded average compliance. -/
theorem benchmarkModel_hasBoundedAvgCompliance :
    HasBoundedAvgCompliance benchmarkModel.toAssortmentModel :=
  hasBoundedAvgCompliance_of_hasAttentionCapacity benchmarkModel_hasAttentionCapacity

/-- Even-indexed candidates in `benchmarkModel` have strictly positive standalone value. -/
theorem benchmarkModel_soloValue_even (k : ℕ) :
    0 < benchmarkModel.toAssortmentModel.soloValue (2 * k) := by
  rw [AssortmentModel.soloValue_def, soloValue_def, AssortmentModel.itemValue_def]
  simp [benchmarkModel]
  norm_num

/-- Odd-indexed candidates in `benchmarkModel` have strictly negative standalone value. -/
theorem benchmarkModel_soloValue_odd (k : ℕ) :
    benchmarkModel.toAssortmentModel.soloValue (2 * k + 1) < 0 := by
  rw [AssortmentModel.soloValue_def, soloValue_def, AssortmentModel.itemValue_def]
  simp [benchmarkModel]
  norm_num

/-- Even-indexed candidates in `benchmarkModel` exceed the break-even compliance threshold. -/
theorem benchmarkModel_breakEvenComplianceReal_lt_singleton (k : ℕ) :
    benchmarkModel.toAssortmentModel.breakEvenComplianceReal <
      benchmarkModel.toAssortmentModel.compliance {2 * k} (2 * k) :=
  benchmarkModel.toAssortmentModel.breakEvenComplianceReal_lt_singleton
    (benchmarkModel_soloValue_even k)

end Papers.arxiv_2610_11007
