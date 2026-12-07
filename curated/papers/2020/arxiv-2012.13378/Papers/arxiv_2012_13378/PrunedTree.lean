module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Ali Hashemi, Marco Mondelli, Arman
Fazeli, Alexander Vardy, John Cioffi, and Andrea Goldsmith, "Parallelism versus Latency in
Simplified Successive-Cancellation Decoding of Polar Codes", arXiv:2012.13378 (v1),
https://arxiv.org/abs/2012.13378v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2012_13378.DecodingSchedule
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rate-0/Rate-1 SSC Pruned Decoding Trees and Segment Latency Bounds

This module formalizes the simplified successive-cancellation (SSC) pruned decoding tree,
Rate-0 and Rate-1 node classification, prefix-subtree cardinality bounds, segment latency
decompositions, and layer-weight sum inequalities from Sections II-C and III of Hashemi, Mondelli,
Fazeli, Vardy, Cioffi, and Goldsmith, *Parallelism versus Latency in Simplified
Successive-Cancellation Decoding of Polar Codes* (`arXiv:2012.13378v1`).

All results in this module are proved from standard Lean axioms with zero external assumptions.

## Main declarations

- `Papers.arxiv_2012_13378.treeNodeLeaf`, `Papers.arxiv_2012_13378.nodeLeafSet`: leaf
  descendants at level $0$ of a depth-$k$ node $v : \mathrm{Fin}\,k \to \mathrm{Bool}$.
- `Papers.arxiv_2012_13378.sscNodeBit`, `Papers.arxiv_2012_13378.sscRateOneBit`,
  `Papers.arxiv_2012_13378.IsRateZeroNode`, `Papers.arxiv_2012_13378.IsRateOneNode`,
  `Papers.arxiv_2012_13378.IsUnprunedSSCNode`: one-shot SSC bit rules and node classifications.
- `Papers.arxiv_2012_13378.unprunedNodesAtDepth`,
  `Papers.arxiv_2012_13378.card_unprunedNodesAtDepth_le_mul_of_prefix_bound`,
  `Papers.arxiv_2012_13378.card_unprunedNodesAtDepth_le_card_mul_two_pow`: unpruned node sets at
  depth $k$ and two-stage subtree-pruning propagation bounds.
- `Papers.arxiv_2012_13378.sscTreeLatency`, `Papers.arxiv_2012_13378.sscSegmentLatency`,
  `Papers.arxiv_2012_13378.sum_two_pow_mul_decodingEdgeWeight_le`,
  `Papers.arxiv_2012_13378.sscSegmentLatency_le_of_card_unpruned_le`,
  `Papers.arxiv_2012_13378.sscSegmentLatency_eq_sum_card_of_two_pow_le`,
  `Papers.arxiv_2012_13378.sscSegmentLatency_eq_sum_subtree_sscTreeLatency`: SSC tree and
  segment latency formulas, $\mathcal{F}_1 / \mathcal{F}_2$ splits, layer-weight bounds, and
  subtree latency decomposition.

## Source correspondence

- `Papers.arxiv_2012_13378.sscNodeBit`, `Papers.arxiv_2012_13378.sscRateOneBit` ↔
  Equations (14)–(15) (Section II-C).
- `Papers.arxiv_2012_13378.IsRateZeroNode`, `Papers.arxiv_2012_13378.IsRateOneNode`,
  `Papers.arxiv_2012_13378.IsUnprunedSSCNode`, `Papers.arxiv_2012_13378.sscTreeLatency`,
  `Papers.arxiv_2012_13378.fig5InfoSet` ↔ Section II-C (page 5) and Figure 5.
- `Papers.arxiv_2012_13378.sscTreeLatency_eq_add_segment`,
  `Papers.arxiv_2012_13378.sscSegmentLatency_eq_add₃`,
  `Papers.arxiv_2012_13378.sum_two_pow_mul_decodingEdgeWeight_le`,
  `Papers.arxiv_2012_13378.sscSegmentLatency_le_of_card_unpruned_le`,
  `Papers.arxiv_2012_13378.sscSegmentLatency_eq_sum_card_of_two_pow_le`,
  `Papers.arxiv_2012_13378.sscSegmentLatency_eq_sum_subtree_sscTreeLatency` ↔ Section III,
  Equations (25), (27), (29) (`\eqref{eq:term1}`, `\eqref{eq:term2}`, `\eqref{eq:term3}`).
-/

public section

namespace Papers.arxiv_2012_13378

/-! ### Section II-C: Rate-0 Nodes, Rate-1 Nodes, and SSC Pruned Decoding Tree -/

/-- Leaf address in $\mathrm{Fin}\,n \to \mathrm{Bool}$ obtained by concatenating a depth-$k$ tree
node prefix $v : \mathrm{Fin}\,k \to \mathrm{Bool}$ with a suffix
$u : \mathrm{Fin}\,(n - k) \to \mathrm{Bool}$. -/
def treeNodeLeaf {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool) (u : Fin (n - k) → Bool) :
    Fin n → Bool :=
  fun i ↦ if h : (i : ℕ) < k then v ⟨i, h⟩ else u ⟨(i : ℕ) - k, by omega⟩

lemma treeNodeLeaf_def {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool) (u : Fin (n - k) → Bool) :
    treeNodeLeaf hk v u =
      fun i : Fin n ↦ if h : (i : ℕ) < k then v ⟨i, h⟩ else u ⟨(i : ℕ) - k, by omega⟩ := by rfl

@[simp, grind =]
lemma treeNodeLeaf_apply_lt {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool)
    (u : Fin (n - k) → Bool) {i : Fin n} (h : (i : ℕ) < k) :
    treeNodeLeaf hk v u i = v ⟨i, h⟩ := by rw [treeNodeLeaf_def]; simp [h]

@[simp, grind =]
lemma treeNodeLeaf_apply_ge {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool)
    (u : Fin (n - k) → Bool) {i : Fin n} (h : k ≤ (i : ℕ)) :
    treeNodeLeaf hk v u i = u ⟨(i : ℕ) - k, by omega⟩ := by
  rw [treeNodeLeaf_def]; simp [not_lt.mpr h]

/-- For a fixed depth-$k$ node $v$, the leaf map `treeNodeLeaf hk v` is injective in the suffix
$u : \mathrm{Fin}\,(n - k) \to \mathrm{Bool}$. -/
theorem treeNodeLeaf_injective {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool) :
    Function.Injective (treeNodeLeaf hk v) := by
  intro u₁ u₂ h; funext j
  have hj : k + (j : ℕ) < n := by omega
  have hval := congr_fun h ⟨k + (j : ℕ), hj⟩
  have hge : k ≤ (⟨k + (j : ℕ), hj⟩ : Fin n).val := by simp
  rw [treeNodeLeaf_apply_ge hk v u₁ hge, treeNodeLeaf_apply_ge hk v u₂ hge] at hval
  simpa using hval

/-- The set of leaf nodes at level $0$ (depth $n$) of the depth-$n$ binary decoding tree that
descend from a depth-$k$ node $v : \mathrm{Fin}\,k \to \mathrm{Bool}$. -/
def nodeLeafSet (n : ℕ) {k : ℕ} (v : Fin k → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun b : Fin n → Bool ↦ ∀ (i : Fin k) (h : (i : ℕ) < n), b ⟨i, h⟩ = v i

lemma nodeLeafSet_def (n : ℕ) {k : ℕ} (v : Fin k → Bool) :
    nodeLeafSet n v =
      Finset.univ.filter fun b : Fin n → Bool ↦
        ∀ (i : Fin k) (h : (i : ℕ) < n), b ⟨i, h⟩ = v i := by rfl

/-- Membership characterization for `nodeLeafSet n v`. -/
@[grind =]
lemma mem_nodeLeafSet {n k : ℕ} {v : Fin k → Bool} {b : Fin n → Bool} :
    b ∈ nodeLeafSet n v ↔ ∀ (i : Fin k) (h : (i : ℕ) < n), b ⟨i, h⟩ = v i := by
  simp [nodeLeafSet_def]

/-- For $k \le n$, `nodeLeafSet n v` is the image of all suffixes
$u : \mathrm{Fin}\,(n - k) \to \mathrm{Bool}$ under `treeNodeLeaf hk v`. -/
theorem image_treeNodeLeaf {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool) :
    Finset.univ.image (treeNodeLeaf hk v) = nodeLeafSet n v := by
  ext b
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_nodeLeafSet]
  constructor
  · rintro ⟨u, rfl⟩ i _hi; exact treeNodeLeaf_apply_lt hk v u i.isLt
  · intro hb
    refine ⟨fun j ↦ b ⟨k + (j : ℕ), by omega⟩, funext fun i ↦ ?_⟩
    by_cases hlt : (i : ℕ) < k
    · rw [treeNodeLeaf_apply_lt hk v _ hlt]; exact (hb ⟨i, hlt⟩ i.isLt).symm
    · rw [treeNodeLeaf_apply_ge hk v _ (Nat.le_of_not_lt hlt)]; congr 1; ext; dsimp; omega

/-- A node $v$ at depth $k \le n$ (level $s = n - k$) has exactly $2^{n - k} = 2^s$ leaf
descendants at level $0$. -/
theorem card_nodeLeafSet {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool) :
    (nodeLeafSet n v).card = 2 ^ (n - k) := by
  rw [← image_treeNodeLeaf hk v, Finset.card_image_of_injective _ (treeNodeLeaf_injective hk v)]
  simp

/-- One-shot bit estimate $\beta_s^i$ at a Rate-1 node in SSC decoding: returns `false` ($0$) when
$\alpha_s^i > 0$ and `true` ($1$) otherwise. -/
noncomputable def sscRateOneBit (α : ℝ) : Bool := if 0 < α then false else true

lemma sscRateOneBit_def (α : ℝ) : sscRateOneBit α = if 0 < α then false else true := by rfl

/-- The Rate-1 hard decision coincides with `scHardDecision` for an unfrozen bit. -/
lemma sscRateOneBit_eq_scHardDecision (α : ℝ) : sscRateOneBit α = scHardDecision false α := by
  rw [sscRateOneBit_def, scHardDecision_def]; simp

/-- Unified one-shot SSC node bit-estimate rule combining Rate-0 (`isRateZero = true`,
$\beta_s^i = 0$) and Rate-1 (`isRateZero = false`, $\beta_s^i = \mathbb{1}_{\alpha_s^i \le 0}$).
-/
noncomputable def sscNodeBit (isRateZero : Bool) (α : ℝ) : Bool :=
  if isRateZero then false else sscRateOneBit α

lemma sscNodeBit_def (isRateZero : Bool) (α : ℝ) :
    sscNodeBit isRateZero α = if isRateZero then false else sscRateOneBit α := by rfl

/-- At a Rate-0 node (`isRateZero = true`), `sscNodeBit` evaluates directly to `false` ($0$). -/
@[simp] theorem sscNodeBit_true (α : ℝ) : sscNodeBit true α = false := by
  rw [sscNodeBit_def]; rfl

/-- At a Rate-1 node (`isRateZero = false`), `sscNodeBit` reduces to `sscRateOneBit α`. -/
@[simp] theorem sscNodeBit_false (α : ℝ) : sscNodeBit false α = sscRateOneBit α := by
  rw [sscNodeBit_def]; rfl

/-- The unified SSC node decision coincides with `scHardDecision`. -/
theorem sscNodeBit_eq_scHardDecision (isRateZero : Bool) (α : ℝ) :
    sscNodeBit isRateZero α = scHardDecision isRateZero α := by
  cases isRateZero
  · rw [sscNodeBit_false, sscRateOneBit_eq_scHardDecision]
  · rw [sscNodeBit_true, scHardDecision_true]

/-- A node $v : \mathrm{Fin}\,k \to \mathrm{Bool}$ in the depth-$n$ decoding tree is a
*Rate-0 node* with respect to the information set $A$ if all of its leaf descendants at level $0$
are frozen bits ($b \notin A$). -/
def IsRateZeroNode {n : ℕ} (A : Finset (Fin n → Bool)) {k : ℕ} (v : Fin k → Bool) : Prop :=
  ∀ b ∈ nodeLeafSet n v, b ∉ A

/-- Expansion of `IsRateZeroNode A v` as universal freezing over leaf descendants. -/
@[grind =]
lemma isRateZeroNode_iff {n : ℕ} (A : Finset (Fin n → Bool)) {k : ℕ} (v : Fin k → Bool) :
    IsRateZeroNode A v ↔ ∀ b ∈ nodeLeafSet n v, b ∉ A := by rfl

/-- A node $v : \mathrm{Fin}\,k \to \mathrm{Bool}$ in the depth-$n$ decoding tree is a
*Rate-1 node* with respect to the information set $A$ if all of its leaf descendants at level $0$
are information bits ($b \in A$). -/
def IsRateOneNode {n : ℕ} (A : Finset (Fin n → Bool)) {k : ℕ} (v : Fin k → Bool) : Prop :=
  ∀ b ∈ nodeLeafSet n v, b ∈ A

/-- Expansion of `IsRateOneNode A v` as universal membership over leaf descendants. -/
@[grind =]
lemma isRateOneNode_iff {n : ℕ} (A : Finset (Fin n → Bool)) {k : ℕ} (v : Fin k → Bool) :
    IsRateOneNode A v ↔ ∀ b ∈ nodeLeafSet n v, b ∈ A := by rfl

/-- A node $v : \mathrm{Fin}\,k \to \mathrm{Bool}$ in the SSC decoding tree is *unpruned* (an
internal node whose children must be visited) if it is neither a Rate-0 node nor a Rate-1 node. -/
def IsUnprunedSSCNode {n : ℕ} (A : Finset (Fin n → Bool)) {k : ℕ} (v : Fin k → Bool) : Prop :=
  ¬IsRateZeroNode A v ∧ ¬IsRateOneNode A v

/-- Characterization of an unpruned SSC node as neither Rate-0 nor Rate-1. -/
@[grind =]
lemma isUnprunedSSCNode_iff {n : ℕ} (A : Finset (Fin n → Bool)) {k : ℕ} (v : Fin k → Bool) :
    IsUnprunedSSCNode A v ↔ ¬IsRateZeroNode A v ∧ ¬IsRateOneNode A v := by rfl

/-- Decidability of `IsRateZeroNode A v`. -/
scoped instance instDecidableIsRateZeroNode {n : ℕ} (A : Finset (Fin n → Bool)) {k : ℕ}
    (v : Fin k → Bool) : Decidable (IsRateZeroNode A v) :=
  inferInstanceAs (Decidable (∀ b ∈ nodeLeafSet n v, b ∉ A))

/-- Decidability of `IsRateOneNode A v`. -/
scoped instance instDecidableIsRateOneNode {n : ℕ} (A : Finset (Fin n → Bool)) {k : ℕ}
    (v : Fin k → Bool) : Decidable (IsRateOneNode A v) :=
  inferInstanceAs (Decidable (∀ b ∈ nodeLeafSet n v, b ∈ A))

/-- Decidability of `IsUnprunedSSCNode A v`. -/
scoped instance instDecidableIsUnprunedSSCNode {n : ℕ} (A : Finset (Fin n → Bool)) {k : ℕ}
    (v : Fin k → Bool) : Decidable (IsUnprunedSSCNode A v) :=
  inferInstanceAs (Decidable (¬IsRateZeroNode A v ∧ ¬IsRateOneNode A v))

/-- Appends a single child-branch bit to a depth-$k$ tree node path
$v : \mathrm{Fin}\,k \to \mathrm{Bool}$ to form its child at depth $k + 1$. -/
def snocBit {k : ℕ} (v : Fin k → Bool) (bit : Bool) : Fin (k + 1) → Bool := Fin.snoc v bit

lemma snocBit_def {k : ℕ} (v : Fin k → Bool) (bit : Bool) : snocBit v bit = Fin.snoc v bit := by
  rfl

/-- Restricts a depth-$m$ tree node path $w : \mathrm{Fin}\,m \to \mathrm{Bool}$ to its ancestor
at depth $k \le m$. -/
def takePrefix {k m : ℕ} (hkm : k ≤ m) (w : Fin m → Bool) : Fin k → Bool :=
  fun i ↦ w ⟨i, by omega⟩

lemma takePrefix_def {k m : ℕ} (hkm : k ≤ m) (w : Fin m → Bool) :
    takePrefix hkm w = fun i : Fin k ↦ w ⟨i, by omega⟩ := by rfl

/-- Pointwise evaluation of the depth-$k$ ancestor prefix `takePrefix hkm w`. -/
@[grind =]
lemma takePrefix_apply {k m : ℕ} (hkm : k ≤ m) (w : Fin m → Bool) (i : Fin k) :
    takePrefix hkm w i = w ⟨i, by omega⟩ := by rfl

@[simp]
lemma takePrefix_snocBit {k : ℕ} (v : Fin k → Bool) (bit : Bool) :
    takePrefix (Nat.le_succ k) (snocBit v bit) = v := by
  funext i; rw [takePrefix_apply]; simp [snocBit_def, Fin.snoc, i.isLt]

@[simp]
lemma takePrefix_treeNodeLeaf {m k : ℕ} (hkm : k ≤ m) (v : Fin k → Bool)
    (u : Fin (m - k) → Bool) :
    takePrefix hkm (treeNodeLeaf hkm v u) = v := by
  funext i; rw [takePrefix_apply]; simp [i.isLt]

/-- The leaf descendants of any depth-$m$ node $w$ are contained in the leaf descendants of its
depth-$k$ ancestor `takePrefix hkm w`. -/
theorem nodeLeafSet_subset_takePrefix {n k m : ℕ} (hkm : k ≤ m) (w : Fin m → Bool) :
    nodeLeafSet n w ⊆ nodeLeafSet n (takePrefix hkm w) := by
  intro b hb; rw [mem_nodeLeafSet] at hb ⊢; exact fun i hi ↦ hb ⟨i, by omega⟩ hi

/-- The leaf descendants of a child node `snocBit v bit` are a subset of the leaf descendants of
its parent $v$. -/
theorem nodeLeafSet_snocBit_subset (n : ℕ) {k : ℕ} (v : Fin k → Bool) (bit : Bool) :
    nodeLeafSet n (snocBit v bit) ⊆ nodeLeafSet n v := by
  simpa using nodeLeafSet_subset_takePrefix (n := n) (Nat.le_succ k) (snocBit v bit)

/-- Every descendant of a Rate-0 node is also a Rate-0 node. -/
theorem IsRateZeroNode.of_takePrefix {n k m : ℕ} {A : Finset (Fin n → Bool)} (hkm : k ≤ m)
    {w : Fin m → Bool} (h : IsRateZeroNode A (takePrefix hkm w)) :
    IsRateZeroNode A w := by
  rw [isRateZeroNode_iff] at h ⊢
  exact fun b hb ↦ h b (nodeLeafSet_subset_takePrefix hkm w hb)

/-- Every child of a Rate-0 node is a Rate-0 node. -/
theorem IsRateZeroNode.snocBit {n k : ℕ} {A : Finset (Fin n → Bool)} {v : Fin k → Bool}
    (h : IsRateZeroNode A v) (bit : Bool) :
    IsRateZeroNode A (snocBit v bit) := by
  rw [isRateZeroNode_iff] at h ⊢
  exact fun b hb ↦ h b (nodeLeafSet_snocBit_subset n v bit hb)

/-- Every descendant of a Rate-1 node is also a Rate-1 node. -/
theorem IsRateOneNode.of_takePrefix {n k m : ℕ} {A : Finset (Fin n → Bool)} (hkm : k ≤ m)
    {w : Fin m → Bool} (h : IsRateOneNode A (takePrefix hkm w)) :
    IsRateOneNode A w := by
  rw [isRateOneNode_iff] at h ⊢
  exact fun b hb ↦ h b (nodeLeafSet_subset_takePrefix hkm w hb)

/-- Every child of a Rate-1 node is a Rate-1 node. -/
theorem IsRateOneNode.snocBit {n k : ℕ} {A : Finset (Fin n → Bool)} {v : Fin k → Bool}
    (h : IsRateOneNode A v) (bit : Bool) :
    IsRateOneNode A (snocBit v bit) := by
  rw [isRateOneNode_iff] at h ⊢
  exact fun b hb ↦ h b (nodeLeafSet_snocBit_subset n v bit hb)

/-- Every ancestor of an unpruned SSC node is also unpruned: pruning all descendants of Rate-0 and
Rate-1 nodes leaves a connected prefix subtree rooted at depth $0$. -/
theorem IsUnprunedSSCNode.takePrefix {n k m : ℕ} {A : Finset (Fin n → Bool)} (hkm : k ≤ m)
    {w : Fin m → Bool} (h : IsUnprunedSSCNode A w) :
    IsUnprunedSSCNode A (takePrefix hkm w) := by
  rw [isUnprunedSSCNode_iff] at h ⊢
  exact ⟨fun h0 ↦ h.1 (h0.of_takePrefix hkm), fun h1 ↦ h.2 (h1.of_takePrefix hkm)⟩

/-- If a child node `snocBit v bit` is unpruned in SSC decoding, then its parent $v$ is also
unpruned. -/
theorem IsUnprunedSSCNode.of_snocBit {n k : ℕ} {A : Finset (Fin n → Bool)} {v : Fin k → Bool}
    {bit : Bool} (h : IsUnprunedSSCNode A (snocBit v bit)) :
    IsUnprunedSSCNode A v := by
  rw [isUnprunedSSCNode_iff] at h ⊢
  exact ⟨fun h0 ↦ h.1 (h0.snocBit bit), fun h1 ↦ h.2 (h1.snocBit bit)⟩

/-- The finite set of unpruned SSC internal nodes at depth $k$ (level $s = n - k$) of the depth-$n$
decoding tree for information set $A$. -/
def unprunedNodesAtDepth {n : ℕ} (A : Finset (Fin n → Bool)) (k : ℕ) : Finset (Fin k → Bool) :=
  Finset.univ.filter fun v ↦
    ¬(∀ b ∈ nodeLeafSet n v, b ∉ A) ∧ ¬(∀ b ∈ nodeLeafSet n v, b ∈ A)

lemma unprunedNodesAtDepth_def {n : ℕ} (A : Finset (Fin n → Bool)) (k : ℕ) :
    unprunedNodesAtDepth A k =
      Finset.univ.filter fun v ↦
        ¬(∀ b ∈ nodeLeafSet n v, b ∉ A) ∧ ¬(∀ b ∈ nodeLeafSet n v, b ∈ A) := by rfl

@[simp, grind =]
lemma mem_unprunedNodesAtDepth {n : ℕ} {A : Finset (Fin n → Bool)} {k : ℕ}
    {v : Fin k → Bool} :
    v ∈ unprunedNodesAtDepth A k ↔ IsUnprunedSSCNode A v := by
  simp [unprunedNodesAtDepth_def, isUnprunedSSCNode_iff, isRateZeroNode_iff, isRateOneNode_iff]

/-- At depth $k$, there are at most $2^k$ unpruned SSC nodes. -/
theorem card_unprunedNodesAtDepth_le {n : ℕ} (A : Finset (Fin n → Bool)) (k : ℕ) :
    (unprunedNodesAtDepth A k).card ≤ 2 ^ k := by
  rw [unprunedNodesAtDepth_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- If $w$ is an unpruned SSC node at depth $m$ and $k \le m$, then its depth-$k$ prefix
`takePrefix hkm w` is an unpruned SSC node at depth $k$. -/
theorem takePrefix_mem_unprunedNodesAtDepth {n k m : ℕ} {A : Finset (Fin n → Bool)}
    (hkm : k ≤ m) {w : Fin m → Bool} (hw : w ∈ unprunedNodesAtDepth A m) :
    takePrefix hkm w ∈ unprunedNodesAtDepth A k := by
  rw [mem_unprunedNodesAtDepth] at hw ⊢
  exact hw.takePrefix hkm

/-- Two-stage subtree-pruning bound: if $k \le m$, every unpruned node at depth $k$ lies in a
candidate set $S$, and for each prefix $v \in S$ at most $M$ extensions at depth $m$ remain
unpruned, then at most $|S| \cdot M$ nodes remain unpruned at depth $m$. -/
theorem card_unprunedNodesAtDepth_le_mul_of_prefix_bound {n k m M : ℕ}
    {A : Finset (Fin n → Bool)} (hkm : k ≤ m) (S : Finset (Fin k → Bool))
    (hS : unprunedNodesAtDepth A k ⊆ S)
    (hM : ∀ v ∈ S,
      ((unprunedNodesAtDepth A m).filter (fun w ↦ takePrefix hkm w = v)).card ≤ M) :
    (unprunedNodesAtDepth A m).card ≤ S.card * M := by
  have hsub :
      unprunedNodesAtDepth A m ⊆
        S.biUnion (fun v ↦ (unprunedNodesAtDepth A m).filter (fun w ↦ takePrefix hkm w = v)) := by
    intro w hw
    exact Finset.mem_biUnion.mpr
      ⟨takePrefix hkm w, hS (takePrefix_mem_unprunedNodesAtDepth hkm hw), by simp [hw]⟩
  calc
    (unprunedNodesAtDepth A m).card
      ≤ ∑ v ∈ S, ((unprunedNodesAtDepth A m).filter (fun w ↦ takePrefix hkm w = v)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, M := Finset.sum_le_sum hM
    _ = S.card * M := by simp

/-- Subtree-pruning propagation bound: if $k \le m$ and all unpruned nodes at depth $k$ are
contained in $S$, then at most $|S| \cdot 2^{m - k}$ nodes are unpruned at depth $m$. -/
theorem card_unprunedNodesAtDepth_le_card_mul_two_pow {n k m : ℕ}
    {A : Finset (Fin n → Bool)} (hkm : k ≤ m) (S : Finset (Fin k → Bool))
    (hS : unprunedNodesAtDepth A k ⊆ S) :
    (unprunedNodesAtDepth A m).card ≤ S.card * 2 ^ (m - k) := by
  refine card_unprunedNodesAtDepth_le_mul_of_prefix_bound hkm S hS fun v _hv ↦ ?_
  have hsub :
      (unprunedNodesAtDepth A m).filter (fun w ↦ takePrefix hkm w = v) ⊆ nodeLeafSet m v := by
    intro w hw
    exact mem_nodeLeafSet.mpr fun i _hi ↦ congr_fun (Finset.mem_filter.mp hw).2 i
  exact (Finset.card_le_card hsub).trans_eq (card_nodeLeafSet hkm v)

/-- Total latency of SSC decoding on the pruned binary decoding tree of depth $n$ (block length
$N = 2^n$) for information set $A$ with $P$ processing elements. Each unpruned internal node at
depth $k \in \{0, \dots, n - 1\}$ (level $s = n - k$) has $2$ outgoing edges to level
$n - 1 - k$, each of decoding weight `decodingEdgeWeight (n - 1 - k) P`. -/
def sscTreeLatency {n : ℕ} (A : Finset (Fin n → Bool)) (P : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n,
    2 * decodingEdgeWeight (n - 1 - k) P * (unprunedNodesAtDepth A k).card

lemma sscTreeLatency_def {n : ℕ} (A : Finset (Fin n → Bool)) (P : ℕ) :
    sscTreeLatency A P =
      ∑ k ∈ Finset.range n,
        2 * decodingEdgeWeight (n - 1 - k) P * (unprunedNodesAtDepth A k).card := by rfl

@[simp]
lemma sscTreeLatency_zero (A : Finset (Fin 0 → Bool)) (P : ℕ) :
    sscTreeLatency A P = 0 := by simp [sscTreeLatency_def]

/-- Pruning Rate-0 and Rate-1 subtrees in SSC decoding never increases latency relative to full SC
decoding: `sscTreeLatency A P ≤ scLatency n P`. -/
theorem sscTreeLatency_le_scLatency {n : ℕ} (A : Finset (Fin n → Bool)) (P : ℕ) :
    sscTreeLatency A P ≤ scLatency n P := by
  rw [sscTreeLatency_def, scLatency_def]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hsub : n - (n - 1 - k) = k + 1 := by omega
  rw [hsub, pow_succ']
  calc
    2 * decodingEdgeWeight (n - 1 - k) P * (unprunedNodesAtDepth A k).card
      ≤ 2 * decodingEdgeWeight (n - 1 - k) P * 2 ^ k :=
        Nat.mul_le_mul_left _ (card_unprunedNodesAtDepth_le A k)
    _ = 2 * 2 ^ k * decodingEdgeWeight (n - 1 - k) P := by ring

@[simp]
lemma unprunedNodesAtDepth_empty (n k : ℕ) :
    unprunedNodesAtDepth (∅ : Finset (Fin n → Bool)) k = ∅ := by
  ext v; simp [isUnprunedSSCNode_iff, isRateZeroNode_iff]

/-- When all bits are frozen ($A = \emptyset$), the root is a Rate-0 node and the SSC decoding
tree has zero edges and zero tree latency. -/
@[simp]
theorem sscTreeLatency_empty (n P : ℕ) :
    sscTreeLatency (∅ : Finset (Fin n → Bool)) P = 0 := by simp [sscTreeLatency_def]

@[simp]
lemma unprunedNodesAtDepth_univ (n k : ℕ) :
    unprunedNodesAtDepth (Finset.univ : Finset (Fin n → Bool)) k = ∅ := by
  ext v; simp [isUnprunedSSCNode_iff, isRateOneNode_iff]

/-- When all bits are information bits ($A = \mathrm{univ}$), the root is a Rate-1 node and the
SSC decoding tree has zero edges and zero tree latency. -/
@[simp]
theorem sscTreeLatency_univ (n P : ℕ) :
    sscTreeLatency (Finset.univ : Finset (Fin n → Bool)) P = 0 := by simp [sscTreeLatency_def]

/-- Fully-parallel saturation: once $P \ge 2^{n - 1}$, every edge of the depth-$n$ decoding tree
has unit decoding weight, so `sscTreeLatency A P` equals the fully-parallel latency
`sscTreeLatency A (2 ^ (n - 1))`. -/
theorem sscTreeLatency_eq_of_two_pow_pred_le {n P : ℕ} (hP : 2 ^ (n - 1) ≤ P)
    (A : Finset (Fin n → Bool)) :
    sscTreeLatency A P = sscTreeLatency A (2 ^ (n - 1)) := by
  rw [sscTreeLatency_def, sscTreeLatency_def]
  refine Finset.sum_congr rfl fun k _hk ↦ ?_
  have h1pow : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  have hpow : 2 ^ (n - 1 - k) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [decodingEdgeWeight_eq_one_of_le (h1pow.trans hP) (hpow.trans hP),
    decodingEdgeWeight_eq_one_of_le h1pow hpow]

/-- In a fully-parallel implementation ($P = 2^{n - 1}$), every edge has decoding weight $1$, so
`sscTreeLatency` equals the total number of edges in the pruned SSC tree. -/
theorem sscTreeLatency_two_pow_pred {n : ℕ} (A : Finset (Fin n → Bool)) :
    sscTreeLatency A (2 ^ (n - 1)) =
      ∑ k ∈ Finset.range n, 2 * (unprunedNodesAtDepth A k).card := by
  rw [sscTreeLatency_def]
  refine Finset.sum_congr rfl fun k _hk ↦ ?_
  have hpow : 2 ^ (n - 1 - k) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [decodingEdgeWeight_eq_one_of_le Nat.one_le_two_pow hpow, mul_one]

/-! ### Section III: Segment Latency Decomposition and Layer-Weight Sum Inequalities -/

/-- Latency contributed by unpruned SSC nodes at depths $k \in [d_1, d_2)$ in the depth-$n$
decoding tree with $P$ processing elements. -/
def sscSegmentLatency {n : ℕ} (A : Finset (Fin n → Bool)) (P d₁ d₂ : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico d₁ d₂,
    2 * decodingEdgeWeight (n - 1 - k) P * (unprunedNodesAtDepth A k).card

lemma sscSegmentLatency_def {n : ℕ} (A : Finset (Fin n → Bool)) (P d₁ d₂ : ℕ) :
    sscSegmentLatency A P d₁ d₂ =
      ∑ k ∈ Finset.Ico d₁ d₂,
        2 * decodingEdgeWeight (n - 1 - k) P * (unprunedNodesAtDepth A k).card := by rfl

@[simp]
lemma sscSegmentLatency_self {n : ℕ} (A : Finset (Fin n → Bool)) (P d : ℕ) :
    sscSegmentLatency A P d d = 0 := by simp [sscSegmentLatency_def]

/-- Total SSC tree latency equals the segment latency over $[0, n)$. -/
theorem sscTreeLatency_eq_sscSegmentLatency {n : ℕ} (A : Finset (Fin n → Bool)) (P : ℕ) :
    sscTreeLatency A P = sscSegmentLatency A P 0 n := by
  rw [sscTreeLatency_def, sscSegmentLatency_def, Nat.Ico_zero_eq_range]

/-- Consecutive depth segments $[d_1, d_2)$ and $[d_2, d_3)$ add to $[d_1, d_3)$. -/
theorem sscSegmentLatency_eq_add {n d₁ d₂ d₃ : ℕ} (h12 : d₁ ≤ d₂) (h23 : d₂ ≤ d₃)
    (A : Finset (Fin n → Bool)) (P : ℕ) :
    sscSegmentLatency A P d₁ d₃ =
      sscSegmentLatency A P d₁ d₂ + sscSegmentLatency A P d₂ d₃ := by
  rw [sscSegmentLatency_def, sscSegmentLatency_def, sscSegmentLatency_def,
    ← Finset.sum_Ico_consecutive _ h12 h23]

/-- Three-way segment decomposition over $[d_1, d_2)$, $[d_2, d_3)$, and $[d_3, d_4)$. -/
theorem sscSegmentLatency_eq_add₃ {n d₁ d₂ d₃ d₄ : ℕ} (h12 : d₁ ≤ d₂) (h23 : d₂ ≤ d₃)
    (h34 : d₃ ≤ d₄) (A : Finset (Fin n → Bool)) (P : ℕ) :
    sscSegmentLatency A P d₁ d₄ =
      sscSegmentLatency A P d₁ d₂ + sscSegmentLatency A P d₂ d₃ +
        sscSegmentLatency A P d₃ d₄ := by
  rw [sscSegmentLatency_eq_add h12 (h23.trans h34), sscSegmentLatency_eq_add h23 h34, add_assoc]

/-- Decomposition of the depth-$n$ SSC decoding tree at cut depth $d \le n$ into top segment
$[0, d)$ and bottom segment $[d, n)$. -/
theorem sscTreeLatency_eq_add_segment {n d : ℕ} (hd : d ≤ n) (A : Finset (Fin n → Bool))
    (P : ℕ) :
    sscTreeLatency A P = sscSegmentLatency A P 0 d + sscSegmentLatency A P d n := by
  rw [sscTreeLatency_eq_sscSegmentLatency, sscSegmentLatency_eq_add (Nat.zero_le d) hd]

private lemma sum_Icc_two_pow_le (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 k, (2 : ℝ) ^ i) ≤ (2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    linarith [show (2 : ℝ) ^ (k + 1 + 1) = (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1) by ring]

private lemma sum_range_succ_eq_sum_Icc (k : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range k, f (j + 1)) = ∑ i ∈ Finset.Icc 1 k, f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]

/-- General layer-weight sum inequality for a subtree rooted at depth $d$ and descending $k$
layers ($d + k \le n$) with $P \ge 1$ processing elements:
$$\sum_{i=1}^{k} 2^i \left\lceil \frac{2^{n - d - i}}{P} \right\rceil
  \le 2^{k + 1} + k\,\frac{2^n}{2^d P}.$$ -/
theorem sum_two_pow_mul_decodingEdgeWeight_le {n d k P : ℕ} (hP : 1 ≤ P) (hdk : d + k ≤ n) :
    (∑ i ∈ Finset.Icc 1 k, (2 : ℝ) ^ i * (decodingEdgeWeight (n - (d + i)) P : ℝ)) ≤
      (2 : ℝ) ^ (k + 1) + (k : ℝ) * ((2 : ℝ) ^ n / ((2 : ℝ) ^ d * (P : ℝ))) := by
  have hterm :
      ∀ i ∈ Finset.Icc 1 k,
        (2 : ℝ) ^ i * (decodingEdgeWeight (n - (d + i)) P : ℝ) ≤
          (2 : ℝ) ^ i + (2 : ℝ) ^ n / ((2 : ℝ) ^ d * (P : ℝ)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hmul :
        (2 : ℝ) ^ i * (decodingEdgeWeight (n - (d + i)) P : ℝ) ≤
          (2 : ℝ) ^ i * ((2 : ℝ) ^ (n - (d + i)) / (P : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (decodingEdgeWeight_cast_le hP) (by positivity)
    have hpow_eq :
        (2 : ℝ) ^ i * ((2 : ℝ) ^ (n - (d + i)) / (P : ℝ)) =
          (2 : ℝ) ^ n / ((2 : ℝ) ^ d * (P : ℝ)) := by
      have hexp : (2 : ℝ) ^ d * ((2 : ℝ) ^ i * (2 : ℝ) ^ (n - (d + i))) = (2 : ℝ) ^ n := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hP_ne : (P : ℝ) ≠ 0 := by positivity
      have hd_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
      rw [mul_div_assoc', div_eq_div_iff hP_ne (mul_ne_zero hd_ne hP_ne)]
      calc
        (2 : ℝ) ^ i * (2 : ℝ) ^ (n - (d + i)) * ((2 : ℝ) ^ d * (P : ℝ))
          = (2 : ℝ) ^ d * ((2 : ℝ) ^ i * (2 : ℝ) ^ (n - (d + i))) * (P : ℝ) := by ring
        _ = (2 : ℝ) ^ n * (P : ℝ) := by rw [hexp]
    linarith
  calc
    (∑ i ∈ Finset.Icc 1 k, (2 : ℝ) ^ i * (decodingEdgeWeight (n - (d + i)) P : ℝ))
      ≤ ∑ i ∈ Finset.Icc 1 k, ((2 : ℝ) ^ i + (2 : ℝ) ^ n / ((2 : ℝ) ^ d * (P : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.Icc 1 k, (2 : ℝ) ^ i) +
          (∑ _i ∈ Finset.Icc 1 k, (2 : ℝ) ^ n / ((2 : ℝ) ^ d * (P : ℝ))) :=
        Finset.sum_add_distrib
    _ ≤ (2 : ℝ) ^ (k + 1) + (k : ℝ) * ((2 : ℝ) ^ n / ((2 : ℝ) ^ d * (P : ℝ))) := by
        have hconst :
            (∑ _i ∈ Finset.Icc 1 k, (2 : ℝ) ^ n / ((2 : ℝ) ^ d * (P : ℝ))) =
              (k : ℝ) * ((2 : ℝ) ^ n / ((2 : ℝ) ^ d * (P : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        linarith [sum_Icc_two_pow_le k]

/-- Top-of-tree layer-weight sum inequality for $k \le n$ and $P \ge 1$:
$$\sum_{i=1}^{k} 2^i \left\lceil \frac{2^{n - i}}{P} \right\rceil
  \le 2^{k + 1} + k\,\frac{2^n}{P}.$$ -/
theorem sum_two_pow_mul_decodingEdgeWeight_top_le {n k P : ℕ} (hP : 1 ≤ P) (hk : k ≤ n) :
    (∑ i ∈ Finset.Icc 1 k, (2 : ℝ) ^ i * (decodingEdgeWeight (n - i) P : ℝ)) ≤
      (2 : ℝ) ^ (k + 1) + (k : ℝ) * ((2 : ℝ) ^ n / (P : ℝ)) := by
  simpa using sum_two_pow_mul_decodingEdgeWeight_le (d := 0) hP (by simpa using hk)

/-- Segment latency upper bound over $[d, d + k)$ when at most $M$ nodes are unpruned at depth
$d$:
$$\mathrm{sscSegmentLatency}(A, P, d, d + k)
  \le M \left(2^{k + 1} + k\,\frac{2^n}{2^d P}\right).$$ -/
theorem sscSegmentLatency_le_of_card_unpruned_le {n P d k M : ℕ} (hP : 1 ≤ P) (hdk : d + k ≤ n)
    (A : Finset (Fin n → Bool)) (hM : (unprunedNodesAtDepth A d).card ≤ M) :
    (sscSegmentLatency A P d (d + k) : ℝ) ≤
      (M : ℝ) * ((2 : ℝ) ^ (k + 1) + (k : ℝ) * ((2 : ℝ) ^ n / ((2 : ℝ) ^ d * (P : ℝ)))) := by
  have hnat :
      sscSegmentLatency A P d (d + k) ≤
        M * ∑ j ∈ Finset.range k, 2 ^ (j + 1) * decodingEdgeWeight (n - (d + (j + 1))) P := by
    rw [sscSegmentLatency_def, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hcard : (unprunedNodesAtDepth A (d + j)).card ≤ M * 2 ^ j := by
      have hprop := card_unprunedNodesAtDepth_le_card_mul_two_pow (Nat.le_add_right d j)
        (unprunedNodesAtDepth A d) Finset.Subset.rfl
      rw [Nat.add_sub_cancel_left] at hprop
      exact hprop.trans (Nat.mul_le_mul_right _ hM)
    have hidx : n - 1 - (d + j) = n - (d + (j + 1)) := by omega
    rw [hidx]
    calc
      2 * decodingEdgeWeight (n - (d + (j + 1))) P * (unprunedNodesAtDepth A (d + j)).card
        ≤ 2 * decodingEdgeWeight (n - (d + (j + 1))) P * (M * 2 ^ j) :=
          Nat.mul_le_mul_left _ hcard
      _ = M * (2 ^ (j + 1) * decodingEdgeWeight (n - (d + (j + 1))) P) := by
          rw [pow_succ]; ring
  have hreal :
      (sscSegmentLatency A P d (d + k) : ℝ) ≤
        (M : ℝ) *
          ∑ i ∈ Finset.Icc 1 k, (2 : ℝ) ^ i * (decodingEdgeWeight (n - (d + i)) P : ℝ) := by
    refine (Nat.cast_le.mpr hnat).trans ?_
    push_cast
    rw [sum_range_succ_eq_sum_Icc k
      (fun i ↦ (2 : ℝ) ^ i * (decodingEdgeWeight (n - (d + i)) P : ℝ))]
  exact hreal.trans
    (mul_le_mul_of_nonneg_left (sum_two_pow_mul_decodingEdgeWeight_le hP hdk) (Nat.cast_nonneg M))

/-- Top segment latency upper bound over $[0, k)$ for $k \le n$ and $P \ge 1$. -/
theorem sscSegmentLatency_top_le {n P k : ℕ} (hP : 1 ≤ P) (hk : k ≤ n)
    (A : Finset (Fin n → Bool)) :
    (sscSegmentLatency A P 0 k : ℝ) ≤
      (2 : ℝ) ^ (k + 1) + (k : ℝ) * ((2 : ℝ) ^ n / (P : ℝ)) := by
  have hroot : (unprunedNodesAtDepth A 0).card ≤ 1 := by
    simpa using card_unprunedNodesAtDepth_le A 0
  have h :=
    sscSegmentLatency_le_of_card_unpruned_le (d := 0) (M := 1) hP (by simpa using hk) A hroot
  simpa using h

/-- Bottom unit-weight segment identity: when $2^{n - d} \le 2 P$, every edge below depth $d$ has
unit decoding weight, so `sscSegmentLatency A P d n` counts twice the number of unpruned nodes at
depths $[d, n)$. -/
theorem sscSegmentLatency_eq_sum_card_of_two_pow_le {n P d : ℕ} (hpow : 2 ^ (n - d) ≤ 2 * P)
    (A : Finset (Fin n → Bool)) :
    sscSegmentLatency A P d n = ∑ k ∈ Finset.Ico d n, 2 * (unprunedNodesAtDepth A k).card := by
  rw [sscSegmentLatency_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hle2 : 2 * 2 ^ (n - 1 - k) ≤ 2 * P := by
    calc
      2 * 2 ^ (n - 1 - k) = 2 ^ ((n - 1 - k) + 1) := by ring
      _ ≤ 2 ^ (n - d) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 2 * P := hpow
  have hle : 2 ^ (n - 1 - k) ≤ P := by omega
  rw [decodingEdgeWeight_eq_one_of_le (Nat.one_le_two_pow.trans hle) hle, mul_one]

/-- When $2^{n - d} \le 2 P$, the bottom segment latency `sscSegmentLatency A P d n` is bounded
above by the fully-parallel latency `sscTreeLatency A (2 ^ (n - 1))` of the full tree. -/
theorem sscSegmentLatency_le_sscTreeLatency_two_pow_pred {n P d : ℕ}
    (hpow : 2 ^ (n - d) ≤ 2 * P) (A : Finset (Fin n → Bool)) :
    sscSegmentLatency A P d n ≤ sscTreeLatency A (2 ^ (n - 1)) := by
  rw [sscSegmentLatency_eq_sum_card_of_two_pow_le hpow A, sscTreeLatency_two_pow_pred A]
  exact Finset.sum_le_sum_of_subset fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2

/-- Induced information set on the depth-$(n - d)$ subtree rooted at a depth-$d$ node
$v : \mathrm{Fin}\,d \to \mathrm{Bool}$. -/
def subtreeInfoSet {n d : ℕ} (hd : d ≤ n) (A : Finset (Fin n → Bool)) (v : Fin d → Bool) :
    Finset (Fin (n - d) → Bool) :=
  Finset.univ.filter fun u ↦ treeNodeLeaf hd v u ∈ A

lemma subtreeInfoSet_def {n d : ℕ} (hd : d ≤ n) (A : Finset (Fin n → Bool))
    (v : Fin d → Bool) :
    subtreeInfoSet hd A v = Finset.univ.filter fun u ↦ treeNodeLeaf hd v u ∈ A := by rfl

@[simp, grind =]
lemma mem_subtreeInfoSet {n d : ℕ} (hd : d ≤ n) {A : Finset (Fin n → Bool)}
    {v : Fin d → Bool} {u : Fin (n - d) → Bool} :
    u ∈ subtreeInfoSet hd A v ↔ treeNodeLeaf hd v u ∈ A := by simp [subtreeInfoSet_def]

/-- A depth-$d$ node $v$ ($d \le n$) is a Rate-0 node if and only if its induced subtree
information set is empty. -/
theorem isRateZeroNode_iff_subtreeInfoSet_eq_empty {n d : ℕ} (hd : d ≤ n)
    (A : Finset (Fin n → Bool)) (v : Fin d → Bool) :
    IsRateZeroNode A v ↔ subtreeInfoSet hd A v = ∅ := by
  rw [isRateZeroNode_iff, ← image_treeNodeLeaf hd v, Finset.eq_empty_iff_forall_notMem]; simp

/-- A depth-$d$ node $v$ ($d \le n$) is a Rate-1 node if and only if its induced subtree
information set is `Finset.univ`. -/
theorem isRateOneNode_iff_subtreeInfoSet_eq_univ {n d : ℕ} (hd : d ≤ n)
    (A : Finset (Fin n → Bool)) (v : Fin d → Bool) :
    IsRateOneNode A v ↔ subtreeInfoSet hd A v = Finset.univ := by
  rw [isRateOneNode_iff, ← image_treeNodeLeaf hd v, Finset.eq_univ_iff_forall]; simp

private def extNode {d j : ℕ} (v : Fin d → Bool) (u : Fin j → Bool) : Fin (d + j) → Bool :=
  fun i ↦ if h : (i : ℕ) < d then v ⟨i, h⟩ else u ⟨(i : ℕ) - d, by omega⟩

private lemma extNode_injective {d j : ℕ} (v : Fin d → Bool) :
    Function.Injective (extNode (j := j) v) := by
  intro u₁ u₂ h; funext r
  have hval := congr_fun h ⟨d + (r : ℕ), by omega⟩
  have hnot : ¬(d + (r : ℕ) < d) := by omega
  simpa [extNode, hnot] using hval

private lemma image_treeNodeLeaf_nodeLeafSet {n d j : ℕ} (hd : d ≤ n) (hdj : d + j ≤ n)
    (v : Fin d → Bool) (u : Fin j → Bool) :
    (nodeLeafSet (n - d) u).image (treeNodeLeaf hd v) = nodeLeafSet n (extNode v u) := by
  ext b
  simp only [Finset.mem_image, mem_nodeLeafSet]
  constructor
  · rintro ⟨b', hb', rfl⟩ i _hi
    by_cases hlt : (i : ℕ) < d
    · simp [extNode, hlt]
    · rw [treeNodeLeaf_apply_ge hd v b' (Nat.le_of_not_lt hlt)]
      simp only [extNode, hlt, ↓reduceDIte]; exact hb' ⟨(i : ℕ) - d, by omega⟩ (by omega)
  · intro hb
    have hbv : b ∈ nodeLeafSet n v :=
      mem_nodeLeafSet.mpr fun i hi ↦ by simpa [extNode, i.isLt] using hb ⟨(i : ℕ), by omega⟩ hi
    rw [← image_treeNodeLeaf hd v, Finset.mem_image] at hbv
    rcases hbv with ⟨b', _, rfl⟩
    refine ⟨b', fun r _hr ↦ ?_, rfl⟩
    have h := hb ⟨d + (r : ℕ), by omega⟩ (by omega)
    have hge : d ≤ (⟨d + (r : ℕ), by omega⟩ : Fin n).val := by simp
    have hnot : ¬(d + (r : ℕ) < d) := by omega
    rw [treeNodeLeaf_apply_ge hd v b' hge] at h; simpa [extNode, hnot] using h

/-- The number of unpruned SSC nodes at depth $d + j$ extending a depth-$d$ node $v$ equals
the number of unpruned SSC nodes at depth $j$ in the induced subtree `subtreeInfoSet hd A v`. -/
theorem card_filter_takePrefix_unprunedNodesAtDepth {n d j : ℕ} (hd : d ≤ n)
    (hdj : d + j ≤ n) (A : Finset (Fin n → Bool)) (v : Fin d → Bool) :
    ((unprunedNodesAtDepth A (d + j)).filter
        (fun w ↦ takePrefix (Nat.le_add_right d j) w = v)).card =
      (unprunedNodesAtDepth (subtreeInfoSet hd A v) j).card := by
  have himg :
      (unprunedNodesAtDepth (subtreeInfoSet hd A v) j).image (extNode v) =
        (unprunedNodesAtDepth A (d + j)).filter
          (fun w ↦ takePrefix (Nat.le_add_right d j) w = v) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, mem_unprunedNodesAtDepth,
      isUnprunedSSCNode_iff, isRateZeroNode_iff, isRateOneNode_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← image_treeNodeLeaf_nodeLeafSet hd hdj v u]
      exact ⟨by simpa using hu,
        funext fun i ↦ by rw [takePrefix_apply]; simp [extNode, i.isLt]⟩
    · rintro ⟨hw, rfl⟩
      let u : Fin j → Bool := fun r ↦ w ⟨d + (r : ℕ), by omega⟩
      have hwu : extNode (takePrefix (Nat.le_add_right d j) w) u = w := by
        funext i
        by_cases hlt : (i : ℕ) < d
        · simp only [extNode, hlt, ↓reduceDIte]; rw [takePrefix_apply]
        · simp only [extNode, hlt, ↓reduceDIte, u]; congr 1; ext; dsimp; omega
      refine ⟨u, ?_, hwu⟩
      rw [← hwu, ← image_treeNodeLeaf_nodeLeafSet hd hdj _ u] at hw; simpa using hw
  rw [← himg, Finset.card_image_of_injective _ (extNode_injective v)]

/-- Exact subtree decomposition of the bottom segment $[d, n)$: the segment latency below depth
$d \le n$ equals the sum of the depth-$(n - d)$ subtree latencies over all unpruned nodes at depth
$d$. -/
theorem sscSegmentLatency_eq_sum_subtree_sscTreeLatency {n d : ℕ} (hd : d ≤ n)
    (A : Finset (Fin n → Bool)) (P : ℕ) :
    sscSegmentLatency A P d n =
      ∑ v ∈ unprunedNodesAtDepth A d, sscTreeLatency (subtreeInfoSet hd A v) P := by
  rw [sscSegmentLatency_def, Finset.sum_Ico_eq_sum_range]
  have hfiber :
      ∀ j ∈ Finset.range (n - d),
        2 * decodingEdgeWeight (n - 1 - (d + j)) P * (unprunedNodesAtDepth A (d + j)).card =
          ∑ v ∈ unprunedNodesAtDepth A d,
            2 * decodingEdgeWeight (n - d - 1 - j) P *
              (unprunedNodesAtDepth (subtreeInfoSet hd A v) j).card := by
    intro j hj; rw [Finset.mem_range] at hj
    have hdj : d + j ≤ n := by omega
    have hidx : n - 1 - (d + j) = n - d - 1 - j := by omega
    have hcard :
        (unprunedNodesAtDepth A (d + j)).card =
          ∑ v ∈ unprunedNodesAtDepth A d,
            (unprunedNodesAtDepth (subtreeInfoSet hd A v) j).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := takePrefix (Nat.le_add_right d j)) (t := unprunedNodesAtDepth A d)
        (fun w hw ↦ takePrefix_mem_unprunedNodesAtDepth (Nat.le_add_right d j) hw)]
      exact Finset.sum_congr rfl fun v _hv ↦ by
        simpa [eq_comm] using card_filter_takePrefix_unprunedNodesAtDepth hd hdj A v
    rw [hidx, hcard, Finset.mul_sum]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _hv ↦ (sscTreeLatency_def _ P).symm

/-! ### Section II-C, Figure 5: Concrete $N = 8, R = 1/2$ SSC Decoding Tree Benchmark -/

/-- The rate-$1/2$ information set $\{\hat{u}_3, \hat{u}_5, \hat{u}_6, \hat{u}_7\}$ of block length
$N = 8$ ($n = 3$). -/
def fig5InfoSet : Finset (Fin 3 → Bool) :=
  {![false, true, true], ![true, false, true], ![true, true, false], ![true, true, true]}

lemma fig5InfoSet_def :
    fig5InfoSet =
      {![false, true, true], ![true, false, true], ![true, true, false],
        ![true, true, true]} := by rfl

/-- For the rate-$1/2$ benchmark `fig5InfoSet` ($N = 8$), the leftmost depth-$2$ node
`![false, false]` (whose leaves are the frozen bits $\hat{u}_0$ and $\hat{u}_1$) is a Rate-0
node. -/
theorem isRateZeroNode_fig5_false_false : IsRateZeroNode fig5InfoSet ![false, false] := by decide

/-- For the rate-$1/2$ benchmark `fig5InfoSet` ($N = 8$), the rightmost depth-$2$ node
`![true, true]` (whose leaves are the information bits $\hat{u}_6$ and $\hat{u}_7$) is a Rate-1
node. -/
theorem isRateOneNode_fig5_true_true : IsRateOneNode fig5InfoSet ![true, true] := by decide

/-- For the rate-$1/2$ benchmark `fig5InfoSet` ($N = 8$) with $P = 4$ (fully-parallel), the pruned
SSC decoding tree has total latency $10$. -/
theorem sscTreeLatency_fig5_four : sscTreeLatency fig5InfoSet 4 = 10 := by
  have hw0 : decodingEdgeWeight (3 - 1 - 0) 4 = 1 :=
    decodingEdgeWeight_eq_one_of_le (by decide) (by decide)
  have hw1 : decodingEdgeWeight (3 - 1 - 1) 4 = 1 :=
    decodingEdgeWeight_eq_one_of_le (by decide) (by decide)
  have hw2 : decodingEdgeWeight (3 - 1 - 2) 4 = 1 :=
    decodingEdgeWeight_eq_one_of_le (by decide) (by decide)
  rw [sscTreeLatency_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hw0, hw1, hw2]
  decide

/-- For the rate-$1/2$ benchmark `fig5InfoSet` ($N = 8$) with $P = 2$ (semi-parallel), the pruned
SSC decoding tree has total latency $12$. -/
theorem sscTreeLatency_fig5_two : sscTreeLatency fig5InfoSet 2 = 12 := by
  have hw0 : decodingEdgeWeight (3 - 1 - 0) 2 = 2 :=
    decodingEdgeWeight_two_pow_of_le (s := 2) (p := 1) (by decide)
  have hw1 : decodingEdgeWeight (3 - 1 - 1) 2 = 1 :=
    decodingEdgeWeight_eq_one_of_le (by decide) (by decide)
  have hw2 : decodingEdgeWeight (3 - 1 - 2) 2 = 1 :=
    decodingEdgeWeight_eq_one_of_le (by decide) (by decide)
  rw [sscTreeLatency_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hw0, hw1, hw2]
  decide

/-- For the rate-$1/2$ benchmark `fig5InfoSet` ($N = 8$) with $P = 1$ (fully-serial), the pruned
SSC decoding tree has total latency $20$. -/
theorem sscTreeLatency_fig5_one : sscTreeLatency fig5InfoSet 1 = 20 := by
  simp only [sscTreeLatency_def, decodingEdgeWeight_one]; decide

end Papers.arxiv_2012_13378
