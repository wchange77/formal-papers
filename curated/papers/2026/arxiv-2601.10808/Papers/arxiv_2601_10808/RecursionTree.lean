module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Chernikov, Peter Trifonov,
   "Efficient LLR-Domain Decoding of ABS+ Polar Codes", arXiv:2601.10808 (v2),
   https://arxiv.org/abs/2601.10808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10808.ABSPolarCode

/-!
# ABS+ Polar Decoding Recursion Tree and Right-Separated Nodes

This module formalizes the recursive decoding tree, depth-first traversal order, and
right-separated node characterization from Sections 2.5 and 3.3 of Mikhail Chernikov and
Peter Trifonov, *"Efficient LLR-Domain Decoding of ABS+ Polar Codes"* (`arXiv:2601.10808v2`):

1. **Recursion tree structure**: `IsValidTreeNode` for nodes $(\lambda, i)$
   ($0 \le \lambda \le m$, $1 \le i \le 2^\lambda$), `treeChildren` implementing the three
   branching rules ($[2i]$ when $2(i-1) \in \mathcal{I}^{(\lambda+1)}$, $[2i-1, 2i, 2i+1]$ when
   $2i \in \mathcal{I}^{(\lambda+1)}$, and $[2i-1, 2i]$ otherwise), and
   `isValidTreeNode_of_mem_treeChildren`.
2. **Depth-first leaf ordering**: `dfsLeaves`, `subtreeFirstLeaf`, `subtreeLastLeaf`, and
   `dfsLeaves_root_eq` proving that the depth-first traversal from $(0, 1)$ visits
   $[1, 2, \dots, 2^m]$.
3. **Right-separated nodes**: `IsRightSeparated`
   (`\label{item:right-separated-1}`--`\label{item:right-separated-2}`),
   `isRightSeparated_iff_forall`, `isRightSeparated_two_pow`, and
   `isRightSeparated_iff_subtreeLastLeaf`.
4. **Figure 4 benchmark verification**: explicit checks on `fig2CodeSpec` matching
   `\label{fig:abs-sc-tree-2}`.

## Main declarations

* `Papers.arxiv_2601_10808.IsValidTreeNode`, `Papers.arxiv_2601_10808.treeChildren`,
  `Papers.arxiv_2601_10808.isValidTreeNode_of_mem_treeChildren`
* `Papers.arxiv_2601_10808.dfsLeaves`, `Papers.arxiv_2601_10808.dfsLeaves_root_eq`
* `Papers.arxiv_2601_10808.subtreeFirstLeaf`, `Papers.arxiv_2601_10808.subtreeLastLeaf`
* `Papers.arxiv_2601_10808.IsRightSeparated`,
  `Papers.arxiv_2601_10808.isRightSeparated_two_pow`,
  `Papers.arxiv_2601_10808.isRightSeparated_iff_forall`,
  `Papers.arxiv_2601_10808.isRightSeparated_iff_subtreeLastLeaf`

## Source correspondence

* Section 2.5 and Section 3.3:
  `IsValidTreeNode`, `treeChildren`, `dfsLeaves`, `dfsLeaves_root_eq`.
* Section 3.3 (`\label{item:right-separated-1}`, Footnote 1):
  `IsRightSeparated`, `isRightSeparated_two_pow`, `isRightSeparated_iff_forall`,
  `isRightSeparated_iff_subtreeLastLeaf`.
-/

public section

namespace Papers.arxiv_2601_10808

/-! ### Recursion tree nodes and branching rules -/

/-- Validity predicate for a node $(\lambda, i)$ in the $m$-layer ABS+ decoding recursion tree:
$0 \le \lambda \le m$ and $1 \le i \le 2^\lambda$. -/
def IsValidTreeNode (m lam i : ℕ) : Prop :=
  lam ≤ m ∧ 1 ≤ i ∧ i ≤ 2 ^ lam

@[simp]
theorem isValidTreeNode_iff (m lam i : ℕ) :
    IsValidTreeNode m lam i ↔ lam ≤ m ∧ 1 ≤ i ∧ i ≤ 2 ^ lam := by
  rfl

/-- Decidability of `IsValidTreeNode`. -/
scoped instance instDecidableIsValidTreeNode (m lam i : ℕ) : Decidable (IsValidTreeNode m lam i) :=
  inferInstanceAs (Decidable (lam ≤ m ∧ 1 ≤ i ∧ i ≤ 2 ^ lam))

/-- Ordered list of child nodes `(lam + 1, j)` of node `(lam, i)` in the Section 3.3 recursion
tree:
* `[(lam + 1, 2 * i)]` when $2(i - 1) \in \mathcal{I}^{(\lambda+1)}$;
* `[(lam + 1, 2 * i - 1), (lam + 1, 2 * i), (lam + 1, 2 * i + 1)]` when
  $2i \in \mathcal{I}^{(\lambda+1)}$;
* `[(lam + 1, 2 * i - 1), (lam + 1, 2 * i)]` otherwise;
and `[]` at leaf layer $\lambda \ge m$. -/
def treeChildren (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i : ℕ) : List (ℕ × ℕ) :=
  if lam < m then
    let L := layers (lam + 1)
    if 2 * (i - 1) ∈ L.allSet then
      [(lam + 1, 2 * i)]
    else if 2 * i ∈ L.allSet then
      [(lam + 1, 2 * i - 1), (lam + 1, 2 * i), (lam + 1, 2 * i + 1)]
    else
      [(lam + 1, 2 * i - 1), (lam + 1, 2 * i)]
  else
    []

/-- Definitional unfolding of `treeChildren`. -/
theorem treeChildren_def (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i : ℕ) :
    treeChildren layers m lam i =
      if lam < m then
        let L := layers (lam + 1)
        if 2 * (i - 1) ∈ L.allSet then
          [(lam + 1, 2 * i)]
        else if 2 * i ∈ L.allSet then
          [(lam + 1, 2 * i - 1), (lam + 1, 2 * i), (lam + 1, 2 * i + 1)]
        else
          [(lam + 1, 2 * i - 1), (lam + 1, 2 * i)]
      else
        [] := by
  rfl

/-- If $2i \in \mathcal{I}^{(\lambda+1)}$, then $2i + 1 < 2^{\lambda+1}$ because
$2i < 2^{\lambda+1}$ and $2^{\lambda+1}$ is even. -/
theorem two_mul_add_one_lt_of_mem_allSet {lam i : ℕ} (L : ABSLayerSpec (lam + 1))
    (hmem : 2 * i ∈ L.allSet) :
    2 * i + 1 < 2 ^ (lam + 1) := by
  obtain ⟨_, hlt, _⟩ := L.allSet_bounds_even hmem
  rw [Nat.pow_succ] at hlt ⊢
  omega

/-- Because elements of $\mathcal{I}^{(\lambda+1)}$ are separated by at least $4$,
$2(i - 1) \in \mathcal{I}^{(\lambda+1)}$ and $2i \in \mathcal{I}^{(\lambda+1)}$ are mutually
exclusive. -/
theorem not_two_mul_mem_of_two_mul_pred_mem {lam i : ℕ} (L : ABSLayerSpec (lam + 1))
    (hprev : 2 * (i - 1) ∈ L.allSet) :
    2 * i ∉ L.allSet := by
  intro hcurr
  obtain ⟨hpos, _⟩ := L.allSet_bounds_even hprev
  have hsep := L.sep_four hprev hcurr (by omega)
  omega

/-- Every child of a valid internal tree node is again a valid tree node at layer `lam + 1`. -/
theorem isValidTreeNode_of_mem_treeChildren {layers : (lam : ℕ) → ABSLayerSpec lam}
    {m lam i lam' j : ℕ} (hvalid : IsValidTreeNode m lam i)
    (hmem : (lam', j) ∈ treeChildren layers m lam i) :
    lam' = lam + 1 ∧ IsValidTreeNode m lam' j := by
  rcases hvalid with ⟨hlam, hi1, hi2⟩
  rw [treeChildren_def] at hmem
  by_cases hlt : lam < m
  · simp only [hlt, ↓reduceIte] at hmem
    by_cases h1 : 2 * (i - 1) ∈ (layers (lam + 1)).allSet
    · simp only [h1, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      refine ⟨rfl, hlt, by omega, ?_⟩
      rw [Nat.pow_succ]
      omega
    · by_cases h2 : 2 * i ∈ (layers (lam + 1)).allSet
      · have h21 : 2 * i + 1 < 2 ^ (lam + 1) := two_mul_add_one_lt_of_mem_allSet _ h2
        simp only [h1, h2, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
          or_false] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨rfl, hlt, by omega, ?_⟩
          rw [Nat.pow_succ]
          omega
        · refine ⟨rfl, hlt, by omega, ?_⟩
          rw [Nat.pow_succ]
          omega
        · exact ⟨rfl, hlt, by omega, by omega⟩
      · simp only [h1, h2, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
          or_false] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨rfl, hlt, by omega, ?_⟩
          rw [Nat.pow_succ]
          omega
        · refine ⟨rfl, hlt, by omega, ?_⟩
          rw [Nat.pow_succ]
          omega
  · simp [hlt] at hmem

/-! ### Depth-first leaf traversal and subtree leaf spans -/

/-- Depth-indexed recursion tree leaf traversal: `dfsLeavesAt layers m d i` returns the list of
1-based leaves in the subtree of node `(m - d, i)` at height `d` above layer `m`. -/
def dfsLeavesAt (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) : ℕ → ℕ → List ℕ
  | 0, i => [i]
  | d + 1, i =>
      (treeChildren layers m (m - (d + 1)) i).flatMap (fun p ↦ dfsLeavesAt layers m d p.2)

theorem dfsLeavesAt_zero (layers : (lam : ℕ) → ABSLayerSpec lam) (m i : ℕ) :
    dfsLeavesAt layers m 0 i = [i] := by
  rfl

theorem dfsLeavesAt_succ (layers : (lam : ℕ) → ABSLayerSpec lam) (m d i : ℕ) :
    dfsLeavesAt layers m (d + 1) i =
      (treeChildren layers m (m - (d + 1)) i).flatMap
        (fun p ↦ dfsLeavesAt layers m d p.2) := by
  rfl

/-- Ordered list of 1-based leaf indices visited during the depth-first traversal of the
recursion tree rooted at $(\lambda, i)$. -/
def dfsLeaves (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i : ℕ) : List ℕ :=
  dfsLeavesAt layers m (m - lam) i

@[simp]
theorem dfsLeaves_self (layers : (lam : ℕ) → ABSLayerSpec lam) (m i : ℕ) :
    dfsLeaves layers m m i = [i] := by
  rw [dfsLeaves, Nat.sub_self, dfsLeavesAt_zero]

theorem dfsLeaves_of_lt (layers : (lam : ℕ) → ABSLayerSpec lam) {m lam : ℕ}
    (hlam : lam < m) (i : ℕ) :
    dfsLeaves layers m lam i =
      (treeChildren layers m lam i).flatMap (fun p ↦ dfsLeaves layers m (lam + 1) p.2) := by
  obtain ⟨d, hd⟩ : ∃ d, m - lam = d + 1 := ⟨m - lam - 1, by omega⟩
  have hd' : m - (lam + 1) = d := by omega
  have hmlam : m - (d + 1) = lam := by omega
  simp only [dfsLeaves, hd, hd', dfsLeavesAt_succ, hmlam]

/-- Depth-indexed leftmost leaf in the subtree at height `d` above layer `m`. -/
def subtreeFirstLeafAt (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | d + 1, i =>
      let L := layers (m - (d + 1) + 1)
      if 2 * (i - 1) ∈ L.allSet then
        subtreeFirstLeafAt layers m d (2 * i)
      else
        subtreeFirstLeafAt layers m d (2 * i - 1)

/-- Depth-indexed leaf count of the subtree at height `d` above layer `m`. -/
def subtreeLeafCountAt (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, i =>
      let L := layers (m - (d + 1) + 1)
      if 2 * (i - 1) ∈ L.allSet then
        subtreeLeafCountAt layers m d (2 * i)
      else if 2 * i ∈ L.allSet then
        subtreeLeafCountAt layers m d (2 * i - 1) +
          subtreeLeafCountAt layers m d (2 * i) +
          subtreeLeafCountAt layers m d (2 * i + 1)
      else
        subtreeLeafCountAt layers m d (2 * i - 1) +
          subtreeLeafCountAt layers m d (2 * i)

/-- Depth-indexed rightmost leaf in the subtree at height `d` above layer `m`. -/
def subtreeLastLeafAt (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | d + 1, i =>
      let L := layers (m - (d + 1) + 1)
      if 2 * i ∈ L.allSet then
        subtreeLastLeafAt layers m d (2 * i + 1)
      else
        subtreeLastLeafAt layers m d (2 * i)

/-- First 1-based leaf index visited in the subtree of node $(\lambda, i)$. -/
def subtreeFirstLeaf (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i : ℕ) : ℕ :=
  subtreeFirstLeafAt layers m (m - lam) i

/-- Number of leaves visited in the subtree of node $(\lambda, i)$. -/
def subtreeLeafCount (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i : ℕ) : ℕ :=
  subtreeLeafCountAt layers m (m - lam) i

/-- Last 1-based leaf index visited in the subtree of node $(\lambda, i)$. -/
def subtreeLastLeaf (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i : ℕ) : ℕ :=
  subtreeLastLeafAt layers m (m - lam) i

private theorem subtreeLeafCountAt_pos (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) :
    ∀ (d i : ℕ), 1 ≤ subtreeLeafCountAt layers m d i
  | 0, _ => le_rfl
  | d + 1, i => by
      simp only [subtreeLeafCountAt]
      split_ifs
      · exact subtreeLeafCountAt_pos layers m d (2 * i)
      · have h1 := subtreeLeafCountAt_pos layers m d (2 * i - 1)
        omega
      · have h1 := subtreeLeafCountAt_pos layers m d (2 * i - 1)
        omega

private theorem layer_branch_cases {lam : ℕ} (L : ABSLayerSpec (lam + 1)) (i : ℕ) :
    (2 * (i - 1) ∈ L.allSet ∧ 2 * i ∉ L.allSet) ∨
    (2 * (i - 1) ∉ L.allSet ∧ 2 * i ∈ L.allSet ∧ 2 * i + 1 ≤ 2 ^ (lam + 1)) ∨
    (2 * (i - 1) ∉ L.allSet ∧ 2 * i ∉ L.allSet) := by
  by_cases hprev : 2 * (i - 1) ∈ L.allSet
  · exact Or.inl ⟨hprev, not_two_mul_mem_of_two_mul_pred_mem L hprev⟩
  · by_cases hcurr : 2 * i ∈ L.allSet
    · exact Or.inr (Or.inl ⟨hprev, hcurr, (two_mul_add_one_lt_of_mem_allSet L hcurr).le⟩)
    · exact Or.inr (Or.inr ⟨hprev, hcurr⟩)

private theorem subtreeFirstLeafAt_add_leafCountAt
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) :
    ∀ (d : ℕ), d ≤ m → ∀ (i : ℕ), 1 ≤ i → i < 2 ^ (m - d) →
      subtreeFirstLeafAt layers m d i + subtreeLeafCountAt layers m d i =
        subtreeFirstLeafAt layers m d (i + 1)
  | 0, _, i, _, _ => by
      simp [subtreeFirstLeafAt, subtreeLeafCountAt]
  | d + 1, hd, i, hi1, hi2 => by
      set lam := m - (d + 1)
      have hmd : m - d = lam + 1 := by omega
      have hpow_succ : 2 ^ (m - d) = 2 * 2 ^ lam := by rw [hmd, Nat.pow_succ, Nat.mul_comm]
      have h2i_lt : 2 * i < 2 ^ (m - d) := by omega
      have h2i1_sub : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
      have h2i_eq : (2 * i - 1) + 1 = 2 * i := by omega
      have h2i2_eq : 2 * (i + 1) = 2 * i + 2 := by omega
      have h2i2' : (2 * i + 1) + 1 = 2 * i + 2 := by omega
      have ih1 := subtreeFirstLeafAt_add_leafCountAt layers m d (by omega)
        (2 * i - 1) (by omega) (by omega)
      have ih2 := subtreeFirstLeafAt_add_leafCountAt layers m d (by omega)
        (2 * i) (by omega) h2i_lt
      rw [h2i_eq] at ih1
      simp only [subtreeFirstLeafAt, subtreeLeafCountAt, show i + 1 - 1 = i by omega]
      rcases layer_branch_cases (layers (m - (d + 1) + 1)) i with
          ⟨hp, hn⟩ | ⟨hp, hc, hle⟩ | ⟨hp, hc⟩
      · simp only [hp, hn, ↓reduceIte, h2i1_sub]; exact ih2
      · have h2i1_lt : 2 * i + 1 < 2 ^ (m - d) := by rw [hmd, Nat.pow_succ]; omega
        have ih3 := subtreeFirstLeafAt_add_leafCountAt layers m d (by omega)
          (2 * i + 1) (by omega) h2i1_lt
        rw [h2i2'] at ih3
        simp only [hp, hc, ↓reduceIte, h2i2_eq]; omega
      · simp only [hp, hc, ↓reduceIte, h2i1_sub]; omega

private theorem subtreeFirstLeafAt_add_leafCountAt_eq_last_succ
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) :
    ∀ (d : ℕ), d ≤ m → ∀ (i : ℕ), 1 ≤ i → i ≤ 2 ^ (m - d) →
      subtreeFirstLeafAt layers m d i + subtreeLeafCountAt layers m d i =
        subtreeLastLeafAt layers m d i + 1
  | 0, _, i, _, _ => by
      simp [subtreeFirstLeafAt, subtreeLeafCountAt, subtreeLastLeafAt]
  | d + 1, hd, i, hi1, hi2 => by
      set lam := m - (d + 1)
      have hmd : m - d = lam + 1 := by omega
      have hpow_succ : 2 ^ (m - d) = 2 * 2 ^ lam := by rw [hmd, Nat.pow_succ, Nat.mul_comm]
      have h2i_le : 2 * i ≤ 2 ^ (m - d) := by omega
      have h2i_eq : (2 * i - 1) + 1 = 2 * i := by omega
      simp only [subtreeFirstLeafAt, subtreeLeafCountAt, subtreeLastLeafAt]
      rcases layer_branch_cases (layers (m - (d + 1) + 1)) i with
          ⟨hp, hn⟩ | ⟨hp, hc, hle⟩ | ⟨hp, hc⟩
      · simp only [hp, hn, ↓reduceIte]
        exact subtreeFirstLeafAt_add_leafCountAt_eq_last_succ layers m d
          (by omega) (2 * i) (by omega) h2i_le
      · have h2i1_le : 2 * i + 1 ≤ 2 ^ (m - d) := by rwa [hmd]
        have hlink1 := subtreeFirstLeafAt_add_leafCountAt layers m d (by omega)
          (2 * i - 1) (by omega) (by omega)
        have hlink2 := subtreeFirstLeafAt_add_leafCountAt layers m d (by omega)
          (2 * i) (by omega) (by omega)
        have hlast := subtreeFirstLeafAt_add_leafCountAt_eq_last_succ layers m d
          (by omega) (2 * i + 1) (by omega) h2i1_le
        rw [h2i_eq] at hlink1
        simp only [hp, hc, ↓reduceIte]; omega
      · have hlink1 := subtreeFirstLeafAt_add_leafCountAt layers m d (by omega)
          (2 * i - 1) (by omega) (by omega)
        have hlast := subtreeFirstLeafAt_add_leafCountAt_eq_last_succ layers m d
          (by omega) (2 * i) (by omega) h2i_le
        rw [h2i_eq] at hlink1
        simp only [hp, hc, ↓reduceIte]; omega

private theorem subtreeFirstLeafAt_one (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) :
    ∀ d : ℕ, subtreeFirstLeafAt layers m d 1 = 1
  | 0 => rfl
  | d + 1 => by
      have hnot : 2 * (1 - 1) ∉ (layers (m - (d + 1) + 1)).allSet := by
        intro hmem
        obtain ⟨h1, _⟩ := (layers (m - (d + 1) + 1)).allSet_bounds_even hmem
        omega
      simp only [subtreeFirstLeafAt, hnot, ↓reduceIte]
      exact subtreeFirstLeafAt_one layers m d

private theorem subtreeLastLeafAt_two_pow (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) :
    ∀ d ≤ m, subtreeLastLeafAt layers m d (2 ^ (m - d)) = 2 ^ m
  | 0, _ => by
      simp [subtreeLastLeafAt]
  | d + 1, hd => by
      set lam := m - (d + 1)
      have hmd : m - d = lam + 1 := by omega
      set L := layers (lam + 1)
      have hnot : 2 * 2 ^ lam ∉ L.allSet := by
        intro hmem
        obtain ⟨_, hlt, _⟩ := L.allSet_bounds_even hmem
        rw [Nat.pow_succ] at hlt
        omega
      simp only [subtreeLastLeafAt]
      change (if 2 * 2 ^ lam ∈ L.allSet then subtreeLastLeafAt layers m d (2 * 2 ^ lam + 1)
        else subtreeLastLeafAt layers m d (2 * 2 ^ lam)) = 2 ^ m
      simp only [hnot, ↓reduceIte]
      have hpow : 2 * 2 ^ lam = 2 ^ (m - d) := by rw [hmd, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      exact subtreeLastLeafAt_two_pow layers m d (by omega)

private theorem range'_append_one (s a b : ℕ) :
    List.range' s a ++ List.range' (s + a) b = List.range' s (a + b) := by
  simp

private theorem dfsLeavesAt_eq_range' (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) :
    ∀ (d : ℕ), d ≤ m → ∀ (i : ℕ), 1 ≤ i → i ≤ 2 ^ (m - d) →
      dfsLeavesAt layers m d i =
        List.range' (subtreeFirstLeafAt layers m d i) (subtreeLeafCountAt layers m d i)
  | 0, _, i, _, _ => by
      simp [dfsLeavesAt, subtreeFirstLeafAt, subtreeLeafCountAt]
  | d + 1, hd, i, hi1, hi2 => by
      set lam := m - (d + 1)
      have hmd : m - d = lam + 1 := by omega
      have hlam_lt : m - (d + 1) < m := by omega
      have hpow_succ : 2 ^ (m - d) = 2 * 2 ^ lam := by rw [hmd, Nat.pow_succ, Nat.mul_comm]
      have h2i_le : 2 * i ≤ 2 ^ (m - d) := by omega
      have h2i_eq : (2 * i - 1) + 1 = 2 * i := by omega
      rw [dfsLeavesAt_succ, treeChildren_def]
      simp only [hlam_lt, ↓reduceIte, subtreeFirstLeafAt, subtreeLeafCountAt]
      rcases layer_branch_cases (layers (m - (d + 1) + 1)) i with
          ⟨hp, _⟩ | ⟨hp, hc, hle⟩ | ⟨hp, hc⟩
      · simp only [hp, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact dfsLeavesAt_eq_range' layers m d (by omega) (2 * i) (by omega) h2i_le
      · have h2i1_le : 2 * i + 1 ≤ 2 ^ (m - d) := by rwa [hmd]
        have hlink1 := subtreeFirstLeafAt_add_leafCountAt layers m d (by omega)
          (2 * i - 1) (by omega) (by omega)
        have hlink2 := subtreeFirstLeafAt_add_leafCountAt layers m d (by omega)
          (2 * i) (by omega) (by omega)
        rw [h2i_eq] at hlink1
        simp only [hp, hc, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [dfsLeavesAt_eq_range' layers m d (by omega) (2 * i - 1) (by omega) (by omega),
          dfsLeavesAt_eq_range' layers m d (by omega) (2 * i) (by omega) h2i_le,
          dfsLeavesAt_eq_range' layers m d (by omega) (2 * i + 1) (by omega) h2i1_le,
          ← hlink2, ← hlink1, ← List.append_assoc, range'_append_one,
          Nat.add_assoc (subtreeFirstLeafAt layers m d (2 * i - 1)), range'_append_one]
      · have hlink1 := subtreeFirstLeafAt_add_leafCountAt layers m d (by omega)
          (2 * i - 1) (by omega) (by omega)
        rw [h2i_eq] at hlink1
        simp only [hp, hc, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [dfsLeavesAt_eq_range' layers m d (by omega) (2 * i - 1) (by omega) (by omega),
          dfsLeavesAt_eq_range' layers m d (by omega) (2 * i) (by omega) h2i_le,
          ← hlink1, range'_append_one]

/-- Every subtree $(\lambda, i)$ visits the contiguous interval of 1-based leaf indices
`[subtreeFirstLeaf layers m lam i, ..., subtreeLastLeaf layers m lam i]`. -/
theorem dfsLeaves_eq_range' (layers : (lam : ℕ) → ABSLayerSpec lam) {m lam i : ℕ}
    (hvalid : IsValidTreeNode m lam i) :
    dfsLeaves layers m lam i =
      List.range' (subtreeFirstLeaf layers m lam i)
        (subtreeLastLeaf layers m lam i + 1 - subtreeFirstLeaf layers m lam i) := by
  rcases hvalid with ⟨hlam, hi1, hi2⟩
  have hmd : m - (m - lam) = lam := by omega
  have hspan := subtreeFirstLeafAt_add_leafCountAt_eq_last_succ layers m (m - lam)
    (Nat.sub_le m lam) i hi1 (by rwa [hmd])
  have hdfs := dfsLeavesAt_eq_range' layers m (m - lam)
    (Nat.sub_le m lam) i hi1 (by rwa [hmd])
  simp only [dfsLeaves, subtreeFirstLeaf, subtreeLastLeaf]
  rw [hdfs]
  congr 1
  omega

/-- Root depth-first traversal theorem: starting from the root $(0, 1)$, the ABS+ decoding tree
visits all $2^m$ message bit leaves in exact sequential order $[1, 2, \dots, 2^m]$. -/
theorem dfsLeaves_root_eq (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) :
    dfsLeaves layers m 0 1 = List.range' 1 (2 ^ m) := by
  have hspan := subtreeFirstLeafAt_add_leafCountAt_eq_last_succ layers m m le_rfl 1
    le_rfl (by simp)
  have hfirst := subtreeFirstLeafAt_one layers m m
  have hlast := subtreeLastLeafAt_two_pow layers m m le_rfl
  simp only [Nat.sub_self, pow_zero] at hlast
  have hcnt : subtreeLeafCountAt layers m m 1 = 2 ^ m := by omega
  have hdfs := dfsLeavesAt_eq_range' layers m m le_rfl 1 le_rfl (by simp)
  simpa [dfsLeaves, hfirst, hcnt] using hdfs

/-! ### Right-separated nodes (Section 3.3) -/

/-- Depth-indexed right-separation predicate at height `d` above layer `m`. -/
def isRightSeparatedAt (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) :
    ℕ → ℕ → Prop
  | 0, _ => True
  | d + 1, i =>
      2 * i ∉ (layers (m - (d + 1) + 1)).allSet ∧ isRightSeparatedAt layers m d (2 * i)

theorem isRightSeparatedAt_zero_iff (layers : (lam : ℕ) → ABSLayerSpec lam) (m i : ℕ) :
    isRightSeparatedAt layers m 0 i ↔ True := by
  rfl

theorem isRightSeparatedAt_succ_iff (layers : (lam : ℕ) → ABSLayerSpec lam) (m d i : ℕ) :
    isRightSeparatedAt layers m (d + 1) i ↔
      2 * i ∉ (layers (m - (d + 1) + 1)).allSet ∧ isRightSeparatedAt layers m d (2 * i) := by
  rfl

/-- Decidability of `isRightSeparatedAt`. -/
scoped instance instDecidableIsRightSeparatedAt (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m d i : ℕ) : Decidable (isRightSeparatedAt layers m d i) :=
  match d with
  | 0 => decidable_of_iff True (isRightSeparatedAt_zero_iff layers m i).symm
  | d' + 1 =>
      let hrec := instDecidableIsRightSeparatedAt layers m d' (2 * i)
      @decidable_of_iff _ _ (isRightSeparatedAt_succ_iff layers m d' i).symm
        (@instDecidableAnd _ _ inferInstance hrec)

/-- A node $(\lambda, i)$ ($0 \le \lambda \le m$, $1 \le i \le 2^\lambda$) is *right-separated*
(`\label{item:right-separated-1}`--`\label{item:right-separated-2}`) if either $\lambda = m$ or
$2i \notin \mathcal{I}^{(\lambda+1)}$ and $(\lambda + 1, 2i)$ is right-separated. Equivalently,
no edge on the rightmost path from $(\lambda, i)$ to a leaf is a right-branch ABS+ extension. -/
def IsRightSeparated (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i : ℕ) : Prop :=
  isRightSeparatedAt layers m (m - lam) i

theorem isRightSeparated_iff (layers : (lam : ℕ) → ABSLayerSpec lam) (m lam i : ℕ) :
    IsRightSeparated layers m lam i ↔ isRightSeparatedAt layers m (m - lam) i := by
  rfl

/-- Decidability of `IsRightSeparated`. -/
scoped instance instDecidableIsRightSeparated (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m lam i : ℕ) : Decidable (IsRightSeparated layers m lam i) :=
  decidable_of_iff (isRightSeparatedAt layers m (m - lam) i)
    (isRightSeparated_iff layers m lam i).symm

@[simp]
theorem isRightSeparated_self (layers : (lam : ℕ) → ABSLayerSpec lam) (m i : ℕ) :
    IsRightSeparated layers m m i := by
  simp [IsRightSeparated, isRightSeparatedAt]

theorem isRightSeparated_of_lt (layers : (lam : ℕ) → ABSLayerSpec lam) {m lam : ℕ}
    (hlam : lam < m) (i : ℕ) :
    IsRightSeparated layers m lam i ↔
      2 * i ∉ (layers (lam + 1)).allSet ∧ IsRightSeparated layers m (lam + 1) (2 * i) := by
  obtain ⟨d, hd⟩ : ∃ d, m - lam = d + 1 := ⟨m - lam - 1, by omega⟩
  have hd' : m - (lam + 1) = d := by omega
  have hmlam : m - (d + 1) = lam := by omega
  simp only [IsRightSeparated, hd, hd', isRightSeparatedAt]
  rw [hmlam]

private theorem isRightSeparatedAt_two_pow (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) :
    ∀ d ≤ m, isRightSeparatedAt layers m d (2 ^ (m - d))
  | 0, _ => trivial
  | d + 1, hd => by
      set lam := m - (d + 1)
      have hmd : m - d = lam + 1 := by omega
      set L := layers (lam + 1)
      have hnot : 2 * 2 ^ lam ∉ L.allSet := by
        intro hmem
        obtain ⟨_, hlt, _⟩ := L.allSet_bounds_even hmem
        rw [Nat.pow_succ] at hlt
        omega
      refine ⟨hnot, ?_⟩
      have hpow : 2 * 2 ^ lam = 2 ^ (m - d) := by rw [hmd, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      exact isRightSeparatedAt_two_pow layers m d (by omega)

/-- Rightmost-boundary property (Footnote 1 of Section 3.3): for every $0 \le \lambda \le m$,
the rightmost node $(\lambda, 2^\lambda)$ at layer $\lambda$ is right-separated. -/
theorem isRightSeparated_two_pow (layers : (lam : ℕ) → ABSLayerSpec lam) {m lam : ℕ}
    (hlam : lam ≤ m) :
    IsRightSeparated layers m lam (2 ^ lam) := by
  have hmd : m - (m - lam) = lam := by omega
  simpa [IsRightSeparated, hmd] using
    isRightSeparatedAt_two_pow layers m (m - lam) (Nat.sub_le m lam)

private theorem isRightSeparatedAt_iff_forall
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) :
    ∀ (d : ℕ), d ≤ m → ∀ (i : ℕ),
      isRightSeparatedAt layers m d i ↔
        ∀ t < d, 2 * (2 ^ t * i) ∉ (layers ((m - d) + t + 1)).allSet
  | 0, _, i => by
      simp [isRightSeparatedAt]
  | d + 1, hd, i => by
      set lam := m - (d + 1)
      have hmd : m - d = lam + 1 := by omega
      rw [isRightSeparatedAt, isRightSeparatedAt_iff_forall layers m d (by omega) (2 * i), hmd]
      constructor
      · rintro ⟨h0, hrest⟩ t ht
        rcases t with _ | t'
        · simpa using h0
        · have hlt : t' < d := by omega
          have hr := hrest t' hlt
          have hpow : 2 ^ (t' + 1) * i = 2 ^ t' * (2 * i) := by rw [Nat.pow_succ]; ring
          have hidx : lam + (t' + 1) + 1 = lam + 1 + t' + 1 := by omega
          rwa [hpow, hidx]
      · intro hall
        refine ⟨by simpa using hall 0 (Nat.zero_lt_succ d), fun t' ht' ↦ ?_⟩
        have hr := hall (t' + 1) (Nat.succ_lt_succ ht')
        have hpow : 2 ^ (t' + 1) * i = 2 ^ t' * (2 * i) := by rw [Nat.pow_succ]; ring
        have hidx : lam + (t' + 1) + 1 = lam + 1 + t' + 1 := by omega
        rwa [← hpow, ← hidx]

/-- Rightmost-path characterization (Section 3.3): $(\lambda, i)$ is right-separated if and
only if every step $t < m - \lambda$ along its rightmost path $(\lambda + t, 2^t i)$ satisfies
$2 \cdot (2^t i) \notin \mathcal{I}^{(\lambda + t + 1)}$. -/
theorem isRightSeparated_iff_forall (layers : (lam : ℕ) → ABSLayerSpec lam) {m lam : ℕ}
    (hlam : lam ≤ m) (i : ℕ) :
    IsRightSeparated layers m lam i ↔
      ∀ t < m - lam, 2 * (2 ^ t * i) ∉ (layers (lam + t + 1)).allSet := by
  have hmd : m - (m - lam) = lam := by omega
  have h := isRightSeparatedAt_iff_forall layers m (m - lam) (Nat.sub_le m lam) i
  rwa [hmd] at h

private theorem mul_pow_le_and_isRightSeparatedAt_iff_subtreeLastLeafAt
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) :
    ∀ (d : ℕ), d ≤ m → ∀ (i : ℕ), 1 ≤ i → i ≤ 2 ^ (m - d) →
      i * 2 ^ d ≤ subtreeLastLeafAt layers m d i ∧
        (isRightSeparatedAt layers m d i ↔ subtreeLastLeafAt layers m d i = i * 2 ^ d)
  | 0, _, i, _, _ => by
      simp [subtreeLastLeafAt, isRightSeparatedAt]
  | d + 1, hd, i, hi1, hi2 => by
      set lam := m - (d + 1)
      have hmd : m - d = lam + 1 := by omega
      set L := layers (lam + 1)
      have hpow_succ : 2 ^ (m - d) = 2 * 2 ^ lam := by rw [hmd, Nat.pow_succ, Nat.mul_comm]
      have h2i_le : 2 * i ≤ 2 ^ (m - d) := by omega
      simp only [subtreeLastLeafAt, isRightSeparatedAt]
      change i * 2 ^ (d + 1) ≤ (if 2 * i ∈ L.allSet then subtreeLastLeafAt layers m d (2 * i + 1)
          else subtreeLastLeafAt layers m d (2 * i)) ∧
        ((2 * i ∉ L.allSet ∧ isRightSeparatedAt layers m d (2 * i)) ↔
          (if 2 * i ∈ L.allSet then subtreeLastLeafAt layers m d (2 * i + 1)
            else subtreeLastLeafAt layers m d (2 * i)) = i * 2 ^ (d + 1))
      have hmul : i * 2 ^ (d + 1) = (2 * i) * 2 ^ d := by rw [Nat.pow_succ]; ring
      by_cases hcurr : 2 * i ∈ L.allSet
      · have h2i1_le : 2 * i + 1 ≤ 2 ^ (m - d) := by
          have hlt := two_mul_add_one_lt_of_mem_allSet L hcurr
          omega
        have ih := mul_pow_le_and_isRightSeparatedAt_iff_subtreeLastLeafAt
          layers m d (by omega) (2 * i + 1) (by omega) h2i1_le
        have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
        have hmul1 : (2 * i + 1) * 2 ^ d = i * 2 ^ (d + 1) + 2 ^ d := by rw [Nat.pow_succ]; ring
        simp only [hcurr, ↓reduceIte, not_true_eq_false, false_and, false_iff]
        omega
      · have ih := mul_pow_le_and_isRightSeparatedAt_iff_subtreeLastLeafAt
          layers m d (by omega) (2 * i) (by omega) h2i_le
        simp only [hcurr, ↓reduceIte, not_false_eq_true, true_and]
        rw [hmul]
        exact ih

/-- Every subtree $(\lambda, i)$ has rightmost leaf index at least $i \cdot 2^{m-\lambda}$. -/
theorem mul_pow_le_subtreeLastLeaf (layers : (lam : ℕ) → ABSLayerSpec lam) {m lam i : ℕ}
    (hvalid : IsValidTreeNode m lam i) :
    i * 2 ^ (m - lam) ≤ subtreeLastLeaf layers m lam i := by
  rcases hvalid with ⟨hlam, hi1, hi2⟩
  have hmd : m - (m - lam) = lam := by omega
  exact (mul_pow_le_and_isRightSeparatedAt_iff_subtreeLastLeafAt
    layers m (m - lam) (Nat.sub_le m lam) i hi1 (by rwa [hmd])).1

/-- Leaf-span characterization of right-separated nodes: $(\lambda, i)$ is right-separated if
and only if its rightmost visited leaf is $i \cdot 2^{m-\lambda}$, i.e. its subtree never spills
into the block of $(\lambda, i + 1)$. -/
theorem isRightSeparated_iff_subtreeLastLeaf (layers : (lam : ℕ) → ABSLayerSpec lam)
    {m lam i : ℕ} (hvalid : IsValidTreeNode m lam i) :
    IsRightSeparated layers m lam i ↔ subtreeLastLeaf layers m lam i = i * 2 ^ (m - lam) := by
  rcases hvalid with ⟨hlam, hi1, hi2⟩
  have hmd : m - (m - lam) = lam := by omega
  exact (mul_pow_le_and_isRightSeparatedAt_iff_subtreeLastLeafAt
    layers m (m - lam) (Nat.sub_le m lam) i hi1 (by rwa [hmd])).2

/-! ### Verification on the $(8, 4)$ ABS+ benchmark code (Figure 4) -/

/-- For the $(8, 4)$ ABS+ benchmark code `fig2CodeSpec`, the root DFS traversal visits
`[1, 2, 3, 4, 5, 6, 7, 8]`. -/
theorem fig2CodeSpec_dfsLeaves_root :
    dfsLeaves fig2CodeSpec.layer 3 0 1 = [1, 2, 3, 4, 5, 6, 7, 8] := by
  rw [dfsLeaves_root_eq]
  rfl

/-- Concrete right-separation pattern for the $(8, 4)$ ABS+ benchmark code `fig2CodeSpec`
matching Figure 4: `(1, 1)` and `(2, 2)` are not right-separated,
while `(1, 2)`, `(2, 1)`, `(2, 3)`, and `(2, 4)` are right-separated. -/
theorem fig2CodeSpec_rightSeparated :
    ¬ IsRightSeparated fig2CodeSpec.layer 3 1 1 ∧
    IsRightSeparated fig2CodeSpec.layer 3 1 2 ∧
    IsRightSeparated fig2CodeSpec.layer 3 2 1 ∧
    ¬ IsRightSeparated fig2CodeSpec.layer 3 2 2 ∧
    IsRightSeparated fig2CodeSpec.layer 3 2 3 ∧
    IsRightSeparated fig2CodeSpec.layer 3 2 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hfor := (isRightSeparated_iff_forall fig2CodeSpec.layer (by decide) 1).mp h 0 (by decide)
    simp at hfor
  · rw [isRightSeparated_iff_forall fig2CodeSpec.layer (by decide) 2]
    intro t ht
    interval_cases t <;> simp
  · rw [isRightSeparated_iff_forall fig2CodeSpec.layer (by decide) 1]
    intro t ht
    interval_cases t
    simp
  · intro h
    have hfor := (isRightSeparated_iff_forall fig2CodeSpec.layer (by decide) 2).mp h 0 (by decide)
    simp at hfor
  · rw [isRightSeparated_iff_forall fig2CodeSpec.layer (by decide) 3]
    intro t ht
    interval_cases t
    simp
  · rw [isRightSeparated_iff_forall fig2CodeSpec.layer (by decide) 4]
    intro t ht
    interval_cases t
    simp

end Papers.arxiv_2601_10808
