module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Rosenkrantz, Madhav V. Marathe,
   Zirou Qiu, S. S. Ravi, Richard E. Stearns, "On Some Fundamental Problems for Multi-Agent
   Systems Over Multilayer Networks", arXiv:2503.12684, https://arxiv.org/abs/2503.12684.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Multilayer Synchronous Dynamical Systems (MSyDS): Core Definitions

Core semantic definitions for multilayer synchronous dynamical systems (MSyDSs) over the Boolean
domain `{false, true}` from Section 2 (`pre.tex`) of Rosenkrantz–Marathe–Qiu–Ravi–Stearns
(`arXiv:2503.12684`).

## Main definitions

* `Papers.arxiv_2503_12684.Config`: Boolean configurations on a node set `V`.
* `Papers.arxiv_2503_12684.closedNbr`, `Papers.arxiv_2503_12684.closedNbrCount`: closed
  neighborhoods in a simple graph and counts of active (state-`true`) nodes therein.
* `Papers.arxiv_2503_12684.thresholdFn`, `Papers.arxiv_2503_12684.IsThresholdLocal`,
  `Papers.arxiv_2503_12684.IsSymmetricLocal`: threshold and symmetric local interaction functions.
* `Papers.arxiv_2503_12684.orMaster`, `Papers.arxiv_2503_12684.andMaster`,
  `Papers.arxiv_2503_12684.xorMaster`, `Papers.arxiv_2503_12684.norMaster`,
  `Papers.arxiv_2503_12684.IsSymmetricMaster`: standard and symmetric master functions.
* `Papers.arxiv_2503_12684.MSyDS`: a `k`-layer synchronous dynamical system over `V`.
* `Papers.arxiv_2503_12684.MSyDS.step`, `Papers.arxiv_2503_12684.MSyDS.phaseSpace`,
  `Papers.arxiv_2503_12684.MSyDS.Equivalent`, `Papers.arxiv_2503_12684.MSyDS.NodeEquivalent`:
  synchronous transition semantics, phase space directed graph, and equivalence notions.
* `Papers.arxiv_2503_12684.MSyDS.IsCycle`, `Papers.arxiv_2503_12684.MSyDS.IsSimplePath`,
  `Papers.arxiv_2503_12684.MSyDS.IsSingleCyclePhaseSpace`: phase space cycle and path predicates.
* `Papers.arxiv_2503_12684.negativeThreshold`: negative threshold `(deg + 2) - t`.
-/

public section

namespace Papers.arxiv_2503_12684

/-- A configuration of a multilayer synchronous dynamical system on node set `V` assigns a Boolean
state (`false` = 0, `true` = 1) to each node. -/
abbrev Config (V : Type*) : Type _ := V → Bool

/-- The Hamming weight (number of nodes in state `true`) of a configuration. -/
def hammingWeight {V : Type*} [Fintype V] (C : Config V) : ℕ :=
  (Finset.univ.filter fun u ↦ C u = true).card

/-- Characterization of `hammingWeight` as a filtered cardinality. -/
theorem hammingWeight_eq_card_filter {V : Type*} [Fintype V] (C : Config V) :
    hammingWeight C = (Finset.univ.filter fun u ↦ C u = true).card := by rfl

/-- The number of nodes in state `false` in a configuration. -/
def zeroWeight {V : Type*} [Fintype V] (C : Config V) : ℕ :=
  (Finset.univ.filter fun u ↦ C u = false).card

/-- Characterization of `zeroWeight` as a filtered cardinality. -/
theorem zeroWeight_eq_card_filter {V : Type*} [Fintype V] (C : Config V) :
    zeroWeight C = (Finset.univ.filter fun u ↦ C u = false).card := by rfl

/-- Hamming weight and zero weight sum to the total number of nodes. -/
theorem hammingWeight_add_zeroWeight {V : Type*} [Fintype V] (C : Config V) :
    hammingWeight C + zeroWeight C = Fintype.card V := by
  classical
  unfold hammingWeight zeroWeight
  have hdisj : Disjoint (Finset.univ.filter fun u ↦ C u = true)
      (Finset.univ.filter fun u ↦ C u = false) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu0
    rw [hu1] at hu0
    exact Bool.noConfusion hu0
  have hunion : (Finset.univ.filter fun u ↦ C u = true) ∪
      (Finset.univ.filter fun u ↦ C u = false) = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases C u <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- The closed neighborhood of a node `v` in an undirected simple graph `G`, consisting of `v`
together with all neighbors of `v` in `G`. -/
noncomputable def closedNbr {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  Finset.univ.filter fun u ↦ u = v ∨ G.Adj v u

/-- Membership characterization for `closedNbr`. -/
theorem mem_closedNbr {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V} :
    u ∈ closedNbr G v ↔ u = v ∨ G.Adj v u := by
  classical
  simp [closedNbr]

/-- Every node lies in its own closed neighborhood. -/
theorem self_mem_closedNbr {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    v ∈ closedNbr G v :=
  mem_closedNbr.mpr (Or.inl rfl)

/-- The closed neighborhood relation is symmetric (`u ∈ N[v] ↔ v ∈ N[u]`). -/
theorem mem_closedNbr_comm {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V} :
    u ∈ closedNbr G v ↔ v ∈ closedNbr G u := by
  simp only [mem_closedNbr, eq_comm, G.adj_comm]

/-- The cardinality of the closed neighborhood of `v` equals `degree v + 1`. -/
theorem card_closedNbr {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    [DecidableRel G.Adj] :
    (closedNbr G v).card = G.degree v + 1 := by
  classical
  have hEq : closedNbr G v = insert v (G.neighborFinset v) := by
    ext u
    simp only [mem_closedNbr, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  rw [hEq, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- The closed neighborhood of any node in the complete graph is `Finset.univ`. -/
theorem closedNbr_top {V : Type*} [Fintype V] (v : V) :
    closedNbr (⊤ : SimpleGraph V) v = Finset.univ := by
  ext u
  simp only [mem_closedNbr, SimpleGraph.top_adj, Finset.mem_univ, iff_true]
  by_cases h : u = v
  · exact Or.inl h
  · exact Or.inr (Ne.symm h)

/-- The closed neighborhood of any node in the empty graph is `{v}`. -/
theorem closedNbr_bot {V : Type*} [Fintype V] (v : V) :
    closedNbr (⊥ : SimpleGraph V) v = {v} := by
  ext u
  simp [mem_closedNbr]

/-- The number of nodes in the closed neighborhood of `v` in `G` that have state `true` in `C`. -/
noncomputable def closedNbrCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C : Config V) (v : V) : ℕ :=
  ((closedNbr G v).filter fun u ↦ C u = true).card

/-- The number of nodes in the closed neighborhood of `v` in `G` that have state `false` in `C`. -/
noncomputable def closedNbrZeroCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C : Config V) (v : V) : ℕ :=
  ((closedNbr G v).filter fun u ↦ C u = false).card

/-- Active and inactive closed-neighborhood counts sum to the closed neighborhood size. -/
theorem closedNbrCount_add_zeroCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C : Config V) (v : V) :
    closedNbrCount G C v + closedNbrZeroCount G C v = (closedNbr G v).card := by
  classical
  unfold closedNbrCount closedNbrZeroCount
  have hdisj : Disjoint ((closedNbr G v).filter fun u ↦ C u = true)
      ((closedNbr G v).filter fun u ↦ C u = false) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu0
    simp only [Finset.mem_filter] at hu1 hu0
    rw [hu1.2] at hu0
    exact Bool.noConfusion hu0.2
  have hunion : ((closedNbr G v).filter fun u ↦ C u = true) ∪
      ((closedNbr G v).filter fun u ↦ C u = false) = closedNbr G v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      cases hCu : C u
      · exact Or.inr ⟨h, rfl⟩
      · exact Or.inl ⟨h, rfl⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- In the complete graph, `closedNbrCount` equals `hammingWeight`. -/
theorem closedNbrCount_top {V : Type*} [Fintype V] (C : Config V) (v : V) :
    closedNbrCount (⊤ : SimpleGraph V) C v = hammingWeight C := by
  simp [closedNbrCount, closedNbr_top, hammingWeight]

/-- In the empty graph, `closedNbrCount` is `1` if `C v = true` and `0` otherwise. -/
theorem closedNbrCount_bot {V : Type*} [Fintype V] (C : Config V) (v : V) :
    closedNbrCount (⊥ : SimpleGraph V) C v = if C v = true then 1 else 0 := by
  unfold closedNbrCount
  rw [closedNbr_bot]
  cases h : C v <;> simp [Finset.filter_singleton, h]

/-- Monotonicity of `closedNbrCount` with respect to pointwise ordering on configurations. -/
theorem closedNbrCount_mono {V : Type*} [Fintype V] (G : SimpleGraph V)
    {C₁ C₂ : Config V} (hC : ∀ u, C₁ u = true → C₂ u = true) (v : V) :
    closedNbrCount G C₁ v ≤ closedNbrCount G C₂ v := by
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, hC u hu.2⟩

/-- Antitonicity of `closedNbrZeroCount` with respect to pointwise ordering on configurations. -/
theorem closedNbrZeroCount_anti {V : Type*} [Fintype V] (G : SimpleGraph V)
    {C₁ C₂ : Config V} (hC : ∀ u, C₂ u = false → C₁ u = false) (v : V) :
    closedNbrZeroCount G C₂ v ≤ closedNbrZeroCount G C₁ v := by
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, hC u hu.2⟩

/-- A Boolean function on configurations is a valid local interaction function for node `v` in graph
`G` if its output depends only on the states of nodes in the closed neighborhood of `v`. -/
def IsLocalFunction {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (f : Config V → Bool) : Prop :=
  ∀ C₁ C₂ : Config V, (∀ u ∈ closedNbr G v, C₁ u = C₂ u) → f C₁ = f C₂

/-- The `τ`-threshold local function for node `v` in graph `G`: outputs `true` iff at least `τ`
nodes in the closed neighborhood of `v` are in state `true`. -/
noncomputable def thresholdFn {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (τ : ℕ) :
    Config V → Bool :=
  fun C ↦ decide (τ ≤ closedNbrCount G C v)

/-- Evaluation of `thresholdFn` as a `decide` expression. -/
theorem thresholdFn_eq_decide {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (τ : ℕ)
    (C : Config V) :
    thresholdFn G v τ C = decide (τ ≤ closedNbrCount G C v) := by rfl

/-- Evaluation characterization of `thresholdFn`. -/
theorem thresholdFn_eq_true_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (τ : ℕ)
    (C : Config V) :
    thresholdFn G v τ C = true ↔ τ ≤ closedNbrCount G C v := by
  simp [thresholdFn]

/-- Evaluation characterization for `thresholdFn` outputting `false`. -/
theorem thresholdFn_eq_false_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (τ : ℕ)
    (C : Config V) :
    thresholdFn G v τ C = false ↔ closedNbrCount G C v < τ := by
  simp [thresholdFn]

/-- A threshold function with threshold `0` is identically `true`. -/
theorem thresholdFn_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (C : Config V) :
    thresholdFn G v 0 C = true := by
  simp [thresholdFn]

/-- A threshold function with threshold strictly greater than `|N[v]|` is identically `false`. -/
theorem thresholdFn_eq_false_of_card_lt {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    {τ : ℕ} (hτ : (closedNbr G v).card < τ) (C : Config V) :
    thresholdFn G v τ C = false := by
  rw [thresholdFn_eq_false_iff]
  exact lt_of_le_of_lt (Finset.card_filter_le _ _) hτ

/-- Every threshold function depends only on the closed neighborhood of `v`. -/
theorem isLocalFunction_thresholdFn {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (τ : ℕ) :
    IsLocalFunction G v (thresholdFn G v τ) := by
  intro C₁ C₂ h
  unfold thresholdFn closedNbrCount
  congr 3
  exact Finset.filter_congr fun u hu ↦ by rw [h u hu]

/-- The negative threshold of a local threshold function with threshold `t` at a node of degree
`deg` (`special.tex`, Section 5): the minimum number of `0`-inputs in the closed neighborhood
forcing the threshold function to output `0`, namely `(deg + 2) - t` (with natural subtraction
giving `0` when `t ≥ deg + 2`, i.e., for the constant-`0` function). -/
def negativeThreshold (deg t : ℕ) : ℕ := (deg + 2) - t

/-- Formula for `negativeThreshold`. -/
theorem negativeThreshold_eq (deg t : ℕ) : negativeThreshold deg t = (deg + 2) - t := by rfl

/-- A local threshold function evaluates to `false` iff the number of `false` nodes in the closed
neighborhood is at least its negative threshold. -/
theorem thresholdFn_eq_false_iff_negativeThreshold {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (t : ℕ) (C : Config V) :
    thresholdFn G v t C = false ↔
      negativeThreshold (G.degree v) t ≤ closedNbrZeroCount G C v := by
  rw [thresholdFn_eq_false_iff]
  have hsum := closedNbrCount_add_zeroCount G C v
  rw [card_closedNbr G v] at hsum
  unfold negativeThreshold
  omega

/-- A local function is a threshold function if it equals `thresholdFn G v τ` for some `τ : ℕ`. -/
def IsThresholdLocal {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (f : Config V → Bool) : Prop :=
  ∃ τ : ℕ, f = thresholdFn G v τ

/-- A local function is symmetric if its value depends only on the number of `true` nodes in the
closed neighborhood of `v`, specified by a symmetry table `table : ℕ → Bool`. -/
def IsSymmetricLocal {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (f : Config V → Bool) : Prop :=
  ∃ table : ℕ → Bool, ∀ C : Config V, f C = table (closedNbrCount G C v)

/-- Active count in the closed neighborhood equals the cardinality of the filtered closed
neighborhood. -/
theorem closedNbrCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C : Config V) (v : V) :
    closedNbrCount G C v = ((closedNbr G v).filter fun u ↦ C u = true).card := by rfl

/-- Zero count in the closed neighborhood equals the cardinality of the `false`-filtered closed
neighborhood. -/
theorem closedNbrZeroCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C : Config V) (v : V) :
    closedNbrZeroCount G C v = ((closedNbr G v).filter fun u ↦ C u = false).card := by rfl

/-- Characterization of `IsLocalFunction`. -/
theorem isLocalFunction_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    {f : Config V → Bool} :
    IsLocalFunction G v f ↔
      ∀ C₁ C₂ : Config V, (∀ u ∈ closedNbr G v, C₁ u = C₂ u) → f C₁ = f C₂ := Iff.rfl

/-- Characterization of `IsThresholdLocal`. -/
theorem isThresholdLocal_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    {f : Config V → Bool} :
    IsThresholdLocal G v f ↔ ∃ τ : ℕ, f = thresholdFn G v τ := Iff.rfl

/-- Characterization of `IsSymmetricLocal`. -/
theorem isSymmetricLocal_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    {f : Config V → Bool} :
    IsSymmetricLocal G v f ↔
      ∃ table : ℕ → Bool, ∀ C : Config V, f C = table (closedNbrCount G C v) := Iff.rfl

/-- Every threshold local function is symmetric. -/
theorem IsThresholdLocal.isSymmetricLocal {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    {f : Config V → Bool} (hf : IsThresholdLocal G v f) : IsSymmetricLocal G v f := by
  rcases hf with ⟨τ, rfl⟩
  exact ⟨fun c ↦ decide (τ ≤ c), fun _ ↦ rfl⟩

/-- Every symmetric local function depends only on the closed neighborhood of `v`. -/
theorem IsSymmetricLocal.isLocalFunction {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    {f : Config V → Bool} (hf : IsSymmetricLocal G v f) : IsLocalFunction G v f := by
  rcases hf with ⟨table, htable⟩
  intro C₁ C₂ h
  rw [htable C₁, htable C₂]
  congr 1
  unfold closedNbrCount
  congr 1
  exact Finset.filter_congr fun u hu ↦ by rw [h u hu]

/-- A master function for a `k`-layer MSyDS combines the `k` Boolean outputs of a node's local
functions into its next Boolean state. -/
abbrev MasterFn (k : ℕ) : Type := (Fin k → Bool) → Bool

/-- The `OR` master function on `k` layers (`true` iff at least one layer outputs `true`). -/
def orMaster (k : ℕ) : MasterFn k :=
  fun w ↦ decide (∃ i : Fin k, w i = true)

/-- The `AND` master function on `k` layers (`true` iff all layers output `true`). -/
def andMaster (k : ℕ) : MasterFn k :=
  fun w ↦ decide (∀ i : Fin k, w i = true)

/-- The `XOR` (parity) master function on `k` layers (`true` iff an odd number of layers output
`true`). For `k = 2`, this coincides with binary `Bool.xor`. -/
def xorMaster (k : ℕ) : MasterFn k :=
  fun w ↦ decide (Odd (Finset.univ.filter fun i : Fin k ↦ w i = true).card)

/-- The `NOR` master function on `k` layers (`true` iff all layers output `false`). -/
def norMaster (k : ℕ) : MasterFn k :=
  fun w ↦ decide (∀ i : Fin k, w i = false)

/-- Evaluation of `orMaster`. -/
theorem orMaster_eq_true_iff {k : ℕ} (w : Fin k → Bool) :
    orMaster k w = true ↔ ∃ i : Fin k, w i = true := by
  simp [orMaster]

/-- Evaluation of `andMaster`. -/
theorem andMaster_eq_true_iff {k : ℕ} (w : Fin k → Bool) :
    andMaster k w = true ↔ ∀ i : Fin k, w i = true := by
  simp [andMaster]

/-- Evaluation of `norMaster`. -/
theorem norMaster_eq_true_iff {k : ℕ} (w : Fin k → Bool) :
    norMaster k w = true ↔ ∀ i : Fin k, w i = false := by
  simp [norMaster]

/-- On two layers, `xorMaster 2` equals `Bool.xor (w 0) (w 1)`. -/
theorem xorMaster_two (w : Fin 2 → Bool) :
    xorMaster 2 w = xor (w 0) (w 1) := by
  unfold xorMaster
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv]
  cases h0 : w 0 <;> cases h1 : w 1 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]

/-- A master function on `k` layers is symmetric if its value depends only on the number of `true`
inputs. -/
def IsSymmetricMaster (k : ℕ) (ψ : MasterFn k) : Prop :=
  ∃ table : ℕ → Bool, ∀ w : Fin k → Bool,
    ψ w = table (Finset.univ.filter fun i : Fin k ↦ w i = true).card

/-- Characterization of `IsSymmetricMaster` for cross-module use. -/
theorem isSymmetricMaster_iff (k : ℕ) (ψ : MasterFn k) :
    IsSymmetricMaster k ψ ↔
      ∃ table : ℕ → Bool, ∀ w : Fin k → Bool,
        ψ w = table (Finset.univ.filter fun i : Fin k ↦ w i = true).card := by
  rfl

/-- `orMaster` is symmetric. -/
theorem isSymmetricMaster_orMaster (k : ℕ) : IsSymmetricMaster k (orMaster k) := by
  refine ⟨fun c ↦ decide (1 ≤ c), fun w ↦ ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [orMaster_eq_true_iff, decide_eq_true_eq, Nat.one_le_iff_ne_zero,
    Finset.card_ne_zero, Finset.filter_nonempty_iff, Finset.mem_univ, true_and]

/-- `andMaster` is symmetric. -/
theorem isSymmetricMaster_andMaster (k : ℕ) : IsSymmetricMaster k (andMaster k) := by
  refine ⟨fun c ↦ decide (k ≤ c), fun w ↦ ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [andMaster_eq_true_iff, decide_eq_true_eq]
  constructor
  · intro h
    have hf : (Finset.univ.filter fun i : Fin k ↦ w i = true) = Finset.univ := by
      ext i
      simp [h i]
    rw [hf, Finset.card_univ, Fintype.card_fin]
  · intro h i
    have hle : (Finset.univ.filter fun j : Fin k ↦ w j = true).card ≤
        (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    have heq : (Finset.univ.filter fun j : Fin k ↦ w j = true) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      rw [Finset.card_univ, Fintype.card_fin]
      exact h
    have hi : i ∈ Finset.univ.filter fun j : Fin k ↦ w j = true := heq.symm ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2

/-- `xorMaster` is symmetric. -/
theorem isSymmetricMaster_xorMaster (k : ℕ) : IsSymmetricMaster k (xorMaster k) :=
  ⟨fun c ↦ decide (Odd c), fun _ ↦ rfl⟩

/-- `norMaster` is symmetric. -/
theorem isSymmetricMaster_norMaster (k : ℕ) : IsSymmetricMaster k (norMaster k) := by
  refine ⟨fun c ↦ decide (c = 0), fun w ↦ ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [norMaster_eq_true_iff, decide_eq_true_eq, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, Bool.not_eq_true]

/-- A `k`-layer synchronous dynamical system (MSyDS) over node set `V` and Boolean domain `Bool`
(`pre.tex`, Section 2.1). -/
@[ext]
structure MSyDS (V : Type*) [Fintype V] (k : ℕ) where
  /-- The undirected simple graph in each layer `i : Fin k`. -/
  graph : Fin k → SimpleGraph V
  /-- The local interaction function `f_{i, v}` for each layer `i` and node `v`. -/
  localFn : Fin k → V → Config V → Bool
  /-- Each local function depends only on the closed neighborhood of `v` in its layer graph. -/
  localFn_local : ∀ i v, IsLocalFunction (graph i) v (localFn i v)
  /-- The master function `ψ_v` for each node `v`. -/
  masterFn : V → MasterFn k

namespace MSyDS

/-- Build a threshold MSyDS from layer graphs, per-layer thresholds, and master functions. -/
noncomputable def ofThreshold {V : Type*} [Fintype V] {k : ℕ}
    (graph : Fin k → SimpleGraph V) (threshold : Fin k → V → ℕ)
    (masterFn : V → MasterFn k) : MSyDS V k where
  graph := graph
  localFn i v := thresholdFn (graph i) v (threshold i v)
  localFn_local i v := isLocalFunction_thresholdFn (graph i) v (threshold i v)
  masterFn := masterFn

/-- One synchronous transition step of an MSyDS: each node evaluates its local function in every
layer and combines the resulting `k`-vector via its master function. -/
def step {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) (C : Config V) : Config V :=
  fun v ↦ S.masterFn v (fun i ↦ S.localFn i v C)

/-- Pointwise evaluation of `MSyDS.step`. -/
theorem step_apply {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) (C : Config V) (v : V) :
    S.step C v = S.masterFn v (fun i ↦ S.localFn i v C) := by rfl

/-- Layer graph of `MSyDS.ofThreshold`. -/
@[simp]
theorem ofThreshold_graph {V : Type*} [Fintype V] {k : ℕ}
    (graph : Fin k → SimpleGraph V) (threshold : Fin k → V → ℕ)
    (masterFn : V → MasterFn k) (i : Fin k) :
    (ofThreshold graph threshold masterFn).graph i = graph i := by rfl

/-- Local function of `MSyDS.ofThreshold`. -/
@[simp]
theorem ofThreshold_localFn {V : Type*} [Fintype V] {k : ℕ}
    (graph : Fin k → SimpleGraph V) (threshold : Fin k → V → ℕ)
    (masterFn : V → MasterFn k) (i : Fin k) (v : V) :
    (ofThreshold graph threshold masterFn).localFn i v =
      thresholdFn (graph i) v (threshold i v) := by
  rfl

/-- Master function of `MSyDS.ofThreshold`. -/
@[simp]
theorem ofThreshold_masterFn {V : Type*} [Fintype V] {k : ℕ}
    (graph : Fin k → SimpleGraph V) (threshold : Fin k → V → ℕ)
    (masterFn : V → MasterFn k) (v : V) :
    (ofThreshold graph threshold masterFn).masterFn v = masterFn v := by rfl

/-- Transition step of `MSyDS.ofThreshold`. -/
theorem ofThreshold_step {V : Type*} [Fintype V] {k : ℕ}
    (graph : Fin k → SimpleGraph V) (threshold : Fin k → V → ℕ)
    (masterFn : V → MasterFn k) (C : Config V) (v : V) :
    (ofThreshold graph threshold masterFn).step C v =
      masterFn v (fun i ↦ thresholdFn (graph i) v (threshold i v) C) := by rfl

/-- The phase space of an MSyDS, represented as the directed edge relation on configurations:
there is a directed edge `(C₁, C₂)` iff `C₂` is the unique successor of `C₁`. -/
def phaseSpace {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) (C₁ C₂ : Config V) : Prop :=
  S.step C₁ = C₂

/-- Every configuration in the phase space has a unique outgoing edge (outdegree 1). -/
theorem phaseSpace_unique_successor {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k)
    (C : Config V) : ∃! C' : Config V, S.phaseSpace C C' :=
  ⟨S.step C, rfl, fun _ h ↦ h.symm⟩

/-- Two MSyDSs on the same node set `V` are `v`-equivalent if every configuration assigns `v` the
same successor state in both systems (`special.tex`, Section 5). -/
def NodeEquivalent {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (v : V) : Prop :=
  ∀ C : Config V, S₀.step C v = S₁.step C v

/-- Characterization of `NodeEquivalent`. -/
theorem nodeEquivalent_iff {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (v : V) :
    S₀.NodeEquivalent S₁ v ↔ ∀ C : Config V, S₀.step C v = S₁.step C v := Iff.rfl

/-- Two MSyDSs on the same node set `V` are equivalent if their phase spaces are identical
(`pre.tex`, Section 2.2). -/
def Equivalent {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) : Prop :=
  S₀.phaseSpace = S₁.phaseSpace

/-- Equivalence of MSyDSs coincides with pointwise equality of their transition maps `step`. -/
theorem equivalent_iff_step_eq {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) :
    S₀.Equivalent S₁ ↔ ∀ C : Config V, S₀.step C = S₁.step C := by
  constructor
  · intro h C
    have hC := congrFun (congrFun h C) (S₁.step C)
    exact (hC.mpr rfl)
  · intro h
    funext C₁ C₂
    simp only [phaseSpace, h C₁]

/-- Two MSyDSs are equivalent iff they are `v`-equivalent for every node `v ∈ V`
(`special.tex`, Section 5). -/
theorem equivalent_iff_forall_nodeEquivalent {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) :
    S₀.Equivalent S₁ ↔ ∀ v : V, S₀.NodeEquivalent S₁ v := by
  rw [equivalent_iff_step_eq]
  constructor
  · intro h v C
    exact congrFun (h C) v
  · intro h C
    funext v
    exact h v C

/-- A configuration `C` is an inequivalence witness for `S₀` and `S₁` if its successors differ. -/
def InequivalenceWitness {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (C : Config V) : Prop :=
  S₀.step C ≠ S₁.step C

/-- Characterization of `InequivalenceWitness`. -/
theorem inequivalenceWitness_iff {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) (C : Config V) :
    S₀.InequivalenceWitness S₁ C ↔ S₀.step C ≠ S₁.step C := Iff.rfl

/-- Two MSyDSs are inequivalent iff an inequivalence witness exists. -/
theorem not_equivalent_iff_exists_witness {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    (S₀ : MSyDS V k₀) (S₁ : MSyDS V k₁) :
    ¬S₀.Equivalent S₁ ↔ ∃ C : Config V, S₀.InequivalenceWitness S₁ C := by
  rw [equivalent_iff_step_eq]
  push Not
  rfl

/-- Every local function of `S` is a threshold function. -/
def AllThresholdLocal {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) : Prop :=
  ∀ i v, IsThresholdLocal (S.graph i) v (S.localFn i v)

/-- Characterization of `AllThresholdLocal`. -/
theorem allThresholdLocal_iff {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) :
    S.AllThresholdLocal ↔ ∀ i v, IsThresholdLocal (S.graph i) v (S.localFn i v) := Iff.rfl

/-- Every local function of `S` is symmetric. -/
def AllSymmetricLocal {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) : Prop :=
  ∀ i v, IsSymmetricLocal (S.graph i) v (S.localFn i v)

/-- Characterization of `AllSymmetricLocal`. -/
theorem allSymmetricLocal_iff {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) :
    S.AllSymmetricLocal ↔ ∀ i v, IsSymmetricLocal (S.graph i) v (S.localFn i v) := Iff.rfl

/-- Every master function of `S` is symmetric. -/
def AllSymmetricMaster {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) : Prop :=
  ∀ v, IsSymmetricMaster k (S.masterFn v)

/-- Characterization of `AllSymmetricMaster`. -/
theorem allSymmetricMaster_iff {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) :
    S.AllSymmetricMaster ↔ ∀ v, IsSymmetricMaster k (S.masterFn v) := Iff.rfl

/-- Every master function of `S` is `OR`. -/
def AllOrMaster {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) : Prop :=
  ∀ v, S.masterFn v = orMaster k

/-- Characterization of `AllOrMaster`. -/
theorem allOrMaster_iff {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) :
    S.AllOrMaster ↔ ∀ v, S.masterFn v = orMaster k := Iff.rfl

/-- Every master function of `S` is `AND`. -/
def AllAndMaster {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) : Prop :=
  ∀ v, S.masterFn v = andMaster k

/-- Characterization of `AllAndMaster`. -/
theorem allAndMaster_iff {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) :
    S.AllAndMaster ↔ ∀ v, S.masterFn v = andMaster k := Iff.rfl

/-- Every master function of `S` is `XOR`. -/
def AllXorMaster {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) : Prop :=
  ∀ v, S.masterFn v = xorMaster k

/-- Characterization of `AllXorMaster`. -/
theorem allXorMaster_iff {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) :
    S.AllXorMaster ↔ ∀ v, S.masterFn v = xorMaster k := Iff.rfl

/-- `MSyDS.ofThreshold` always has all threshold local functions. -/
theorem ofThreshold_allThresholdLocal {V : Type*} [Fintype V] {k : ℕ}
    (graph : Fin k → SimpleGraph V) (threshold : Fin k → V → ℕ)
    (masterFn : V → MasterFn k) :
    (ofThreshold graph threshold masterFn).AllThresholdLocal :=
  fun i v ↦ ⟨threshold i v, rfl⟩

/-- Every MSyDS with threshold local functions has symmetric local functions. -/
theorem AllThresholdLocal.allSymmetricLocal {V : Type*} [Fintype V] {k : ℕ}
    {S : MSyDS V k} (h : S.AllThresholdLocal) : S.AllSymmetricLocal :=
  fun i v ↦ (h i v).isSymmetricLocal

/-- Every MSyDS with `OR` master functions has symmetric master functions. -/
theorem AllOrMaster.allSymmetricMaster {V : Type*} [Fintype V] {k : ℕ}
    {S : MSyDS V k} (h : S.AllOrMaster) : S.AllSymmetricMaster :=
  fun v ↦ h v ▸ isSymmetricMaster_orMaster k

/-- Every MSyDS with `AND` master functions has symmetric master functions. -/
theorem AllAndMaster.allSymmetricMaster {V : Type*} [Fintype V] {k : ℕ}
    {S : MSyDS V k} (h : S.AllAndMaster) : S.AllSymmetricMaster :=
  fun v ↦ h v ▸ isSymmetricMaster_andMaster k

/-- Every MSyDS with `XOR` master functions has symmetric master functions. -/
theorem AllXorMaster.allSymmetricMaster {V : Type*} [Fintype V] {k : ℕ}
    {S : MSyDS V k} (h : S.AllXorMaster) : S.AllSymmetricMaster :=
  fun v ↦ h v ▸ isSymmetricMaster_xorMaster k

/-- A simple directed cycle of length `L` in the phase space of `S`: `L ≥ 1` distinct
configurations `γ 0, ..., γ (L - 1)` with `step (γ i) = γ ((i + 1) % L)`. -/
def IsCycle {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) (L : ℕ)
    (γ : Fin L → Config V) : Prop :=
  0 < L ∧ Function.Injective γ ∧
    ∀ i : Fin L, S.step (γ i) = γ ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Characterization of `IsCycle`. -/
theorem isCycle_iff {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) (L : ℕ)
    (γ : Fin L → Config V) :
    S.IsCycle L γ ↔
      0 < L ∧ Function.Injective γ ∧
        ∀ i : Fin L, S.step (γ i) = γ ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :=
  Iff.rfl

/-- The phase space of `S` contains a simple directed cycle of length `L`. -/
def HasCycleOfLength {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) (L : ℕ) : Prop :=
  ∃ γ : Fin L → Config V, S.IsCycle L γ

/-- Characterization of `HasCycleOfLength`. -/
theorem hasCycleOfLength_iff {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) (L : ℕ) :
    S.HasCycleOfLength L ↔ ∃ γ : Fin L → Config V, S.IsCycle L γ := Iff.rfl

/-- A simple directed path of length `L` (`L` edges, `L + 1` distinct configurations) in the phase
space of `S`. -/
def IsSimplePath {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) (L : ℕ)
    (γ : Fin (L + 1) → Config V) : Prop :=
  Function.Injective γ ∧ ∀ i : Fin L, S.step (γ i.castSucc) = γ i.succ

/-- A simple directed cycle of length `L ≥ 1` induces a simple directed path of length `L - 1`. -/
theorem IsCycle.toIsSimplePath {V : Type*} [Fintype V] {k : ℕ} {S : MSyDS V k} {L : ℕ}
    {γ : Fin L → Config V} (hγ : S.IsCycle L γ) :
    ∃ p : Fin L → Config V,
      Function.Injective p ∧
      ∀ i : Fin (L - 1),
        S.step (p ⟨i.val, by omega⟩) = p ⟨i.val + 1, by omega⟩ := by
  rcases hγ with ⟨hL, hinj, hstep⟩
  refine ⟨γ, hinj, fun i ↦ ?_⟩
  have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
  simpa [hmod] using hstep ⟨i.val, by omega⟩

/-- Iterating `S.step` along a cycle advances the index modulo `L`. -/
theorem IsCycle.iterate_step {V : Type*} [Fintype V] {k : ℕ} {S : MSyDS V k} {L : ℕ}
    {γ : Fin L → Config V} (hγ : S.IsCycle L γ) (m : ℕ) (i : Fin L) :
    S.step^[m] (γ i) = γ ⟨(i.val + m) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  rcases hγ with ⟨_, _, hstep⟩
  induction m with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, hstep]
    congr 1
    ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_assoc]

/-- The entire phase space of `S` consists of a single simple cycle visiting all `2 ^ |V|`
configurations. -/
def IsSingleCyclePhaseSpace {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) : Prop :=
  ∃ γ : Fin (2 ^ Fintype.card V) → Config V, S.IsCycle (2 ^ Fintype.card V) γ

/-- Characterization of `IsSingleCyclePhaseSpace`. -/
theorem isSingleCyclePhaseSpace_iff {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) :
    S.IsSingleCyclePhaseSpace ↔
      ∃ γ : Fin (2 ^ Fintype.card V) → Config V, S.IsCycle (2 ^ Fintype.card V) γ := Iff.rfl

/-- Any cycle visiting `2 ^ |V|` distinct configurations visits every configuration. -/
theorem IsSingleCyclePhaseSpace.surjective {V : Type*} [Fintype V] {k : ℕ} {S : MSyDS V k}
    {γ : Fin (2 ^ Fintype.card V) → Config V} (hγ : S.IsCycle (2 ^ Fintype.card V) γ) :
    Function.Surjective γ := by
  classical
  have hcard : Fintype.card (Fin (2 ^ Fintype.card V)) = Fintype.card (Config V) := by
    simp
  exact ((Fintype.bijective_iff_injective_and_card γ).mpr ⟨hγ.2.1, hcard⟩).2

/-- Every configuration `C` is a fixed point iff `S.step C = C`. -/
def IsFixedPoint {V : Type*} [Fintype V] {k : ℕ} (S : MSyDS V k) (C : Config V) : Prop :=
  S.step C = C

/-- Equivalent MSyDSs have the same cycles. -/
theorem Equivalent.isCycle_iff {V : Type*} [Fintype V] {k₀ k₁ : ℕ}
    {S₀ : MSyDS V k₀} {S₁ : MSyDS V k₁} (heq : S₀.Equivalent S₁)
    (L : ℕ) (γ : Fin L → Config V) :
    S₀.IsCycle L γ ↔ S₁.IsCycle L γ := by
  have hstep := (equivalent_iff_step_eq S₀ S₁).mp heq
  simp [IsCycle, hstep]

end MSyDS

end Papers.arxiv_2503_12684
