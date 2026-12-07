module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Kumar, Mohammad Hossein
   Moghaddam, Andreas Wolfgang, Tommy Svensson, "Path Assignment in Mesh Networks at the Edge of
   Wireless Networks", arXiv:2411.10228 (v1), https://arxiv.org/abs/2411.10228v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10228.MeshNetwork

/-!
# Bottom-Up Tree Backtracking, Multi-User CoA, and User Grouping

This module formalizes Section III-A, Section III's dependent-tree combination search, Section
III-B's user grouping search-space reduction, and Section IV's Cost of Algorithm (CoA) objective
from Kumar, Moghaddam, Wolfgang, and Svensson,
*Path Assignment in Mesh Networks at the Edge of Wireless Networks* (`arXiv:2411.10228v1`):

- **Section III-A**: bottom-up backtracking optimal cost $\bar{C}_i$
  (`SearchTree.subtreeBacktrackCost`, `SearchTree.rootBacktrackCost`) and optimal sub-path
  $\bar{\sigma}_i$ (`SearchTree.subtreeBacktrackPath`, `SearchTree.rootBacktrackPath`), proved
  equivalent to Section II-B's `pathCost` and `optimalUserPathCost` across all root-to-leaf
  branches (`SearchTree.rootBacktrackCost_eq_optimalUserPathCost`), plus exact sign-duality with
  Algorithm 1's cost orientation (`SearchTree.subtreeBacktrackCost_dual_neg`).
- **Section III & IV**: user-dependent
  Cartesian product `DependentComb N i` of size $\tilde{N}_i = \prod_{i' \neq i} N_{i'}$,
  combination cost $\tilde{C}_{ij}$, per-user optimum $C_i$, global optimum $\hat{\imath}$, and
  `exists_optimalSolution_costOfAlgorithm`.
- **Section III-B**: general non-uniform and uniform strict
  search-space reduction under user grouping (`groupedSearchSpace_lt_ungroupedSearchSpace`,
  `groupedSearchSpace_lt_ungroupedSearchSpace_uniform`).

## Main declarations

- `Papers.arxiv_2411_10228.SearchTree.branchListCost_eq_pathCost`
- `Papers.arxiv_2411_10228.SearchTree.subtreeBacktrackCost` /
  `Papers.arxiv_2411_10228.SearchTree.subtreeBacktrackPath`
- `Papers.arxiv_2411_10228.SearchTree.subtreeBacktrackCost_eq_max_branchCost`
- `Papers.arxiv_2411_10228.SearchTree.rootBacktrackCost_eq_optimalUserPathCost`
- `Papers.arxiv_2411_10228.DependentComb` /
  `Papers.arxiv_2411_10228.card_dependentComb`
- `Papers.arxiv_2411_10228.costOfAlgorithm` /
  `Papers.arxiv_2411_10228.exists_optimalSolution_costOfAlgorithm`
- `Papers.arxiv_2411_10228.groupedSearchSpace_lt_ungroupedSearchSpace`
-/

public section

namespace Papers.arxiv_2411_10228

open Finset

/-! ### Section III-A: Bottom-Up Backtracking Cost $\bar{C}_i$ and Sub-Path $\bar{\sigma}_i$ -/

namespace SearchTree

variable {α : Type*}

/-- The finset of elements of a nonempty list is nonempty. -/
theorem toFinset_nonempty_of_ne_nil {β : Type*} [DecidableEq β]
    {l : List β} (hl : l ≠ []) : l.toFinset.Nonempty := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => exact ⟨x, by simp⟩

/-- Bottleneck link cost $\min_{(i', j') \in \rho} C_{i' j'}$ along a nonempty branch list of link
tuples. -/
def branchListCost (C : α → α → ℝ) : List (α × α) → ℝ
  | [] => 0
  | [e] => C e.1 e.2
  | e :: e' :: es => min (C e.1 e.2) (branchListCost C (e' :: es))

@[simp]
theorem branchListCost_singleton (C : α → α → ℝ) (e : α × α) :
    branchListCost C [e] = C e.1 e.2 := by
  rfl

@[simp]
theorem branchListCost_cons_cons (C : α → α → ℝ) (e e' : α × α) (es : List (α × α)) :
    branchListCost C (e :: e' :: es) = min (C e.1 e.2) (branchListCost C (e' :: es)) := by
  rfl

theorem branchListCost_cons_of_ne_nil (C : α → α → ℝ) (e : α × α) {br : List (α × α)}
    (hbr : br ≠ []) :
    branchListCost C (e :: br) = min (C e.1 e.2) (branchListCost C br) := by
  rcases br with _ | ⟨e', es⟩
  · contradiction
  · rfl

/-- Bridge connecting Section III-A's `branchListCost` directly to Section II-B's `pathCost`
(Equation (2)): for any nonempty link list `br`, the recursive minimum equals
`pathCost C br.toFinset`. -/
theorem branchListCost_eq_pathCost [DecidableEq α] (C : α → α → ℝ)
    {br : List (α × α)} (hbr : br ≠ []) :
    branchListCost C br = pathCost C br.toFinset (toFinset_nonempty_of_ne_nil hbr) := by
  induction br with
  | nil => exact absurd rfl hbr
  | cons e es ih =>
    cases es with
    | nil =>
      simp [branchListCost_singleton, pathCost_singleton]
    | cons e' es' =>
      have hne' : e' :: es' ≠ [] := List.cons_ne_nil e' es'
      have hfin' : (e' :: es').toFinset.Nonempty := toFinset_nonempty_of_ne_nil hne'
      rw [branchListCost_cons_cons, ih hne', pathCost_def, pathCost_def]
      have hcons : (e :: e' :: es').toFinset = insert e (e' :: es').toFinset :=
        List.toFinset_cons
      simp_rw [hcons]
      exact (Finset.inf'_insert hfin' (fun d : α × α ↦ C d.1 d.2)).symm

/-- Bottom-up backtracking subtree cost $\bar{C}_i$ at node $n_i$ with parent node $n_j$ under link
cost matrix $C$, as specified in Section III-A (lines 502–534):
- For a leaf node $n_{i'}$ with parent $n_{j'}$, $\bar{C}_{i'} = C_{i' j'}$.
- For an internal node $n_i$ with parent $n_j$ and children $n_k$ ($k \in [d_i - 1]$),
  $$\bar{C}_i = \min\left\{\max_{k \in [d_i - 1]} \bar{C}_k,\; C_{ij}\right\}.$$ -/
def subtreeBacktrackCost (C : α → α → ℝ) (parent : α) : SearchTree α → ℝ
  | node a [] => C a parent
  | node a (c :: cs) =>
    min
      (cs.foldr (fun t acc ↦ max (subtreeBacktrackCost C a t) acc)
        (subtreeBacktrackCost C a c))
      (C a parent)

/-- For a leaf node $n_{i'}$ that has node $n_{j'}$ as its parent, $\bar{C}_{i'} = C_{i' j'}$
(Section III-A, lines 526–528). -/
@[simp]
theorem subtreeBacktrackCost_leaf (C : α → α → ℝ) (parent a : α) :
    (node a []).subtreeBacktrackCost C parent = C a parent := by
  rw [SearchTree.subtreeBacktrackCost.eq_1]

/-- For an internal node $n_i$ with parent $n_j$ and nonempty children $c :: cs$, the backtracking
cost satisfies $\bar{C}_i = \min\{\max_k \bar{C}_k, C_{ij}\}$ (Section III-A, lines 510–515). -/
@[simp]
theorem subtreeBacktrackCost_cons (C : α → α → ℝ) (parent a : α)
    (c : SearchTree α) (cs : List (SearchTree α)) :
    (node a (c :: cs)).subtreeBacktrackCost C parent =
      min
        (cs.foldr (fun t acc ↦ max (subtreeBacktrackCost C a t) acc)
          (subtreeBacktrackCost C a c))
        (C a parent) := by
  rw [SearchTree.subtreeBacktrackCost.eq_2]

/-- Select the `(cost, branch)` pair with larger cost among two candidates. -/
private noncomputable def pickBestBranch (p q : ℝ × List (α × α)) : ℝ × List (α × α) :=
  if p.1 ≤ q.1 then q else p

private lemma pickBestBranch_fst (p q : ℝ × List (α × α)) :
    (pickBestBranch p q).1 = max p.1 q.1 := by
  unfold pickBestBranch
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

/-- Joint bottom-up backtracking computing both the optimal subtree cost $\bar{C}_i$ and the
corresponding optimal sub-path $\bar{\sigma}_i$ (Section III-A, lines 514–528). -/
noncomputable def subtreeBacktrackBest (C : α → α → ℝ) (parent : α) :
    SearchTree α → ℝ × List (α × α)
  | node a [] => (C a parent, [(a, parent)])
  | node a (c :: cs) =>
    let best := cs.foldr (fun t acc ↦ pickBestBranch (subtreeBacktrackBest C a t) acc)
      (subtreeBacktrackBest C a c)
    (min best.1 (C a parent), (a, parent) :: best.2)

/-- Optimal sub-path $\bar{\sigma}_i$ to a leaf computed by bottom-up backtracking
(Section III-A, lines 517–528). -/
noncomputable def subtreeBacktrackPath (C : α → α → ℝ) (parent : α) (T : SearchTree α) :
    List (α × α) :=
  (T.subtreeBacktrackBest C parent).2

private lemma subtreeBacktrackBest_spec (C : α → α → ℝ) :
    ∀ (T : SearchTree α) (parent : α),
      (T.subtreeBacktrackBest C parent).1 = T.subtreeBacktrackCost C parent ∧
      (T.subtreeBacktrackBest C parent).2 ∈ T.subtreeBranches parent ∧
      branchListCost C (T.subtreeBacktrackBest C parent).2 = T.subtreeBacktrackCost C parent := by
  intro T
  induction T using SearchTree.recOn' with
  | node a cs ih =>
    intro parent
    cases cs with
    | nil =>
      simp [subtreeBacktrackBest, subtreeBacktrackCost_leaf, subtreeBranches_leaf,
        branchListCost_singleton]
    | cons c cs' =>
      have hfold : ∀ (ds : List (SearchTree α)),
          (∀ t ∈ ds,
            (t.subtreeBacktrackBest C a).1 = t.subtreeBacktrackCost C a ∧
            (t.subtreeBacktrackBest C a).2 ∈ t.subtreeBranches a ∧
            branchListCost C (t.subtreeBacktrackBest C a).2 = t.subtreeBacktrackCost C a) →
          let best := ds.foldr (fun t acc ↦ pickBestBranch (subtreeBacktrackBest C a t) acc)
            (subtreeBacktrackBest C a c)
          best.1 = ds.foldr (fun t acc ↦ max (subtreeBacktrackCost C a t) acc)
            (subtreeBacktrackCost C a c) ∧
          best.2 ∈ (c :: ds).flatMap (subtreeBranches a) ∧
          branchListCost C best.2 = best.1 := by
        intro ds hds
        induction ds with
        | nil =>
          have hc := ih c (List.mem_cons_self ..) a
          refine ⟨hc.1, ?_, hc.2.2.trans hc.1.symm⟩
          simp [hc.2.1]
        | cons d ds' ihds =>
          have hd := hds d (List.mem_cons_self ..)
          have hrest := ihds (fun t ht ↦ hds t (List.mem_cons_of_mem d ht))
          simp only [List.foldr_cons]
          refine ⟨?_, ?_, ?_⟩
          · rw [pickBestBranch_fst, hd.1, hrest.1]
          · unfold pickBestBranch
            split_ifs
            · have hm := hrest.2.1
              simp only [List.flatMap_cons, List.mem_append] at hm ⊢
              rcases hm with h1 | h2
              · left; exact h1
              · right; right; exact h2
            · simp only [List.flatMap_cons, List.mem_append]
              right; left; exact hd.2.1
          · unfold pickBestBranch
            split_ifs
            · exact hrest.2.2
            · exact hd.2.2.trans hd.1.symm
      have hf := hfold cs' (fun t ht ↦ ih t (List.mem_cons_of_mem c ht) a)
      dsimp only at hf
      have hbest_ne : (cs'.foldr (fun t acc ↦ pickBestBranch (subtreeBacktrackBest C a t) acc)
          (subtreeBacktrackBest C a c)).2 ≠ [] := by
        have hm := hf.2.1
        rw [List.mem_flatMap] at hm
        rcases hm with ⟨t, _, ht⟩
        exact ne_nil_of_mem_subtreeBranches ht
      rw [subtreeBacktrackBest.eq_2]
      refine ⟨?_, ?_, ?_⟩
      · simp only [subtreeBacktrackCost_cons, hf.1]
      · simp only [subtreeBranches_cons, List.mem_map]
        exact ⟨_, hf.2.1, rfl⟩
      · dsimp only
        rw [branchListCost_cons_of_ne_nil C (a, parent) hbest_ne, hf.2.2, min_comm,
          subtreeBacktrackCost_cons, hf.1]

/-- The backtracking sub-path $\bar{\sigma}_i$ is a genuine branch in `T.subtreeBranches parent`. -/
theorem subtreeBacktrackPath_mem_subtreeBranches (C : α → α → ℝ) (parent : α) (T : SearchTree α) :
    T.subtreeBacktrackPath C parent ∈ T.subtreeBranches parent :=
  (subtreeBacktrackBest_spec C T parent).2.1

/-- The bottleneck cost of the backtracking sub-path $\bar{\sigma}_i$ equals $\bar{C}_i$. -/
theorem branchListCost_subtreeBacktrackPath (C : α → α → ℝ) (parent : α) (T : SearchTree α) :
    branchListCost C (T.subtreeBacktrackPath C parent) = T.subtreeBacktrackCost C parent :=
  (subtreeBacktrackBest_spec C T parent).2.2

/-- Maximum of a function $f : \beta \to \mathbb{R}$ over a nonempty list $x :: xs$. -/
def listMaxMap {β : Type*} (f : β → ℝ) (x : β) (xs : List β) : ℝ :=
  xs.foldr (fun y acc ↦ max (f y) acc) (f x)

@[simp]
theorem listMaxMap_nil {β : Type*} (f : β → ℝ) (x : β) :
    listMaxMap f x [] = f x := by
  rfl

@[simp]
theorem listMaxMap_cons {β : Type*} (f : β → ℝ) (x y : β) (ys : List β) :
    listMaxMap f x (y :: ys) = max (f y) (listMaxMap f x ys) := by
  rfl

private lemma le_listMaxMap_of_mem {β : Type*} (f : β → ℝ) (x : β) (xs : List β)
    {y : β} (hy : y ∈ x :: xs) :
    f y ≤ listMaxMap f x xs := by
  induction xs with
  | nil =>
    simp only [List.mem_singleton] at hy
    subst hy
    exact le_rfl
  | cons z zs ih =>
    simp only [List.mem_cons] at hy
    simp only [listMaxMap_cons]
    rcases hy with rfl | rfl | hy'
    · exact le_trans (ih (List.mem_cons_self ..)) (le_max_right ..)
    · exact le_max_left ..
    · exact le_trans (ih (List.mem_cons_of_mem x hy')) (le_max_right ..)

/-- Every branch in `T.subtreeBranches parent` has bottleneck cost at most
`T.subtreeBacktrackCost C parent`. -/
theorem branchListCost_le_subtreeBacktrackCost (C : α → α → ℝ) (parent : α) (T : SearchTree α) :
    ∀ br ∈ T.subtreeBranches parent, branchListCost C br ≤ T.subtreeBacktrackCost C parent := by
  induction T using SearchTree.recOn' generalizing parent with
  | node a cs ih =>
    intro br hbr
    cases cs with
    | nil =>
      simp only [subtreeBranches_leaf, List.mem_singleton] at hbr
      subst hbr
      simp [branchListCost_singleton, subtreeBacktrackCost_leaf]
    | cons c cs' =>
      simp only [subtreeBranches_cons, List.mem_map, List.mem_flatMap] at hbr
      rcases hbr with ⟨br', ⟨t, ht, hbr'⟩, rfl⟩
      rw [branchListCost_cons_of_ne_nil C (a, parent) (ne_nil_of_mem_subtreeBranches hbr'),
        subtreeBacktrackCost_cons, min_comm]
      apply min_le_min_right
      have hchild : branchListCost C br' ≤ t.subtreeBacktrackCost C a := ih t ht a br' hbr'
      exact hchild.trans (le_listMaxMap_of_mem (subtreeBacktrackCost C a) c cs' ht)

/-- Correctness of the Section III-A bottom-up backtracking recurrence: $\bar{C}_i$ equals the
maximum bottleneck SNIR over all root-to-leaf branches of the subtree, achieved by
$\bar{\sigma}_i$. -/
theorem subtreeBacktrackCost_eq_max_branchCost (C : α → α → ℝ) (parent : α) (T : SearchTree α) :
    (∀ br ∈ T.subtreeBranches parent, branchListCost C br ≤ T.subtreeBacktrackCost C parent) ∧
    (∃ br ∈ T.subtreeBranches parent, branchListCost C br = T.subtreeBacktrackCost C parent) :=
  ⟨T.branchListCost_le_subtreeBacktrackCost C parent,
   ⟨T.subtreeBacktrackPath C parent, T.subtreeBacktrackPath_mem_subtreeBranches C parent,
    T.branchListCost_subtreeBacktrackPath C parent⟩⟩

private lemma neg_min_eq_max_neg (x y : ℝ) : -(min x y) = max (-x) (-y) := by
  cases le_total x y with
  | inl h => simp [min_eq_left h, max_eq_left (neg_le_neg h)]
  | inr h => simp [min_eq_right h, max_eq_right (neg_le_neg h)]

private lemma neg_max_eq_min_neg (x y : ℝ) : -(max x y) = min (-x) (-y) := by
  cases le_total x y with
  | inl h => simp [max_eq_right h, min_eq_right (neg_le_neg h)]
  | inr h => simp [max_eq_left h, min_eq_left (neg_le_neg h)]

/-- Sign duality linking Section III-A's SNIR-maximizing recurrence (`min` along path, `max`
across children) with Algorithm 1's dual cost-minimizing orientation (`max` along path, `min`
across children, lines 929–932): under `cost = -SNIR`, minimizing maximum link cost equals
negating the maximized minimum link SNIR. -/
theorem subtreeBacktrackCost_dual_neg (C : α → α → ℝ) (parent : α) (T : SearchTree α) :
    -(T.subtreeBacktrackCost C parent) =
      match T with
      | node a [] => -C a parent
      | node a (c :: cs) =>
        max
          (cs.foldr (fun t acc ↦ min (-(subtreeBacktrackCost C a t)) acc)
            (-(subtreeBacktrackCost C a c)))
          (-C a parent) := by
  cases T with
  | node a cs =>
    cases cs with
    | nil => simp [subtreeBacktrackCost_leaf]
    | cons c cs' =>
      simp only [subtreeBacktrackCost_cons, neg_min_eq_max_neg]
      congr 1
      induction cs' with
      | nil => simp
      | cons d ds ih =>
        simp only [List.foldr_cons, neg_max_eq_min_neg, ih]

/-- Parentless root-level optimal path cost and branch for a complete rooted exploration tree $T$
whose root user has at least one child subtree (eliminating any artificial parent link at the root
user node). -/
noncomputable def rootBacktrackBest (C : α → α → ℝ) (T : SearchTree α) (h : T.children ≠ []) :
    ℝ × List (α × α) :=
  match T, h with
  | node _ [], h => absurd rfl h
  | node r (c :: cs), _ =>
    cs.foldr (fun t acc ↦ pickBestBranch (subtreeBacktrackBest C r t) acc)
      (subtreeBacktrackBest C r c)

/-- Root-level optimal path SNIR computed by Section III-A backtracking on tree $T$. -/
noncomputable def rootBacktrackCost (C : α → α → ℝ) (T : SearchTree α) (h : T.children ≠ []) :
    ℝ :=
  (T.rootBacktrackBest C h).1

/-- Root-level optimal root-to-leaf branch computed by Section III-A backtracking on tree $T$. -/
noncomputable def rootBacktrackPath (C : α → α → ℝ) (T : SearchTree α) (h : T.children ≠ []) :
    List (α × α) :=
  (T.rootBacktrackBest C h).2

private lemma rootBacktrackBest_spec (C : α → α → ℝ) (T : SearchTree α) (h : T.children ≠ []) :
    (T.rootBacktrackPath C h ∈ T.rootBranches) ∧
    (branchListCost C (T.rootBacktrackPath C h) = T.rootBacktrackCost C h) ∧
    (∀ br ∈ T.rootBranches, branchListCost C br ≤ T.rootBacktrackCost C h) := by
  cases T with
  | node r cs =>
    cases cs with
    | nil => exact absurd rfl h
    | cons c cs' =>
      have hfold : ∀ (ds : List (SearchTree α)),
          let best := ds.foldr (fun t acc ↦ pickBestBranch (subtreeBacktrackBest C r t) acc)
            (subtreeBacktrackBest C r c)
          best.2 ∈ (c :: ds).flatMap (subtreeBranches r) ∧
          branchListCost C best.2 = best.1 ∧
          ∀ t ∈ c :: ds, t.subtreeBacktrackCost C r ≤ best.1 := by
        intro ds
        induction ds with
        | nil =>
          have hc := subtreeBacktrackBest_spec C c r
          refine ⟨by simp [hc.2.1], hc.2.2.trans hc.1.symm, fun t ht ↦ ?_⟩
          simp only [List.mem_singleton] at ht
          subst ht
          exact hc.1.symm.le
        | cons d ds' ih =>
          have hd := subtreeBacktrackBest_spec C d r
          simp only [List.foldr_cons]
          refine ⟨?_, ?_, ?_⟩
          · unfold pickBestBranch
            split_ifs
            · have hm := ih.1
              simp only [List.flatMap_cons, List.mem_append] at hm ⊢
              rcases hm with h1 | h2
              · left; exact h1
              · right; right; exact h2
            · simp only [List.flatMap_cons, List.mem_append]
              right; left; exact hd.2.1
          · unfold pickBestBranch
            split_ifs
            · exact ih.2.1
            · exact hd.2.2.trans hd.1.symm
          · intro t ht
            rw [pickBestBranch_fst, hd.1]
            simp only [List.mem_cons] at ht
            rcases ht with htc | htd | ht'
            · rw [htc]
              exact le_trans (ih.2.2 c (List.mem_cons_self ..)) (le_max_right ..)
            · rw [htd]
              exact le_max_left ..
            · exact le_trans (ih.2.2 t (List.mem_cons_of_mem c ht')) (le_max_right ..)
      have hf := hfold cs'
      dsimp only at hf
      refine ⟨hf.1, hf.2.1, fun br hbr ↦ ?_⟩
      simp only [rootBranches_node, List.mem_flatMap] at hbr
      rcases hbr with ⟨t, ht, hbr'⟩
      exact (t.branchListCost_le_subtreeBacktrackCost C r br hbr').trans (hf.2.2 t ht)

/-- The optimal branch returned by `rootBacktrackPath` belongs to `T.rootBranches`. -/
theorem rootBacktrackPath_mem_rootBranches (C : α → α → ℝ) (T : SearchTree α)
    (h : T.children ≠ []) :
    T.rootBacktrackPath C h ∈ T.rootBranches :=
  (T.rootBacktrackBest_spec C h).1

/-- End-to-end equivalence between Section III-A's bottom-up tree search and Section II-B's
Equation (2)–(3) objective (`pathCost` and `optimalUserPathCost`): `T.rootBacktrackCost C h`
equals the exact maximum of `pathCost C br.toFinset` across all $N_i = T.\mathrm{branchCount}$
root-to-leaf branches of $T$. -/
theorem rootBacktrackCost_eq_optimalUserPathCost [DecidableEq α]
    (C : α → α → ℝ) (T : SearchTree α) (h : T.children ≠ []) :
    T.rootBacktrackCost C h =
      optimalUserPathCost
        (List.length_pos_of_ne_nil (rootBranches_ne_nil_of_children_ne_nil h))
        (fun j : Fin T.rootBranches.length ↦
          let br := T.rootBranches.get j
          pathCost C br.toFinset
            (toFinset_nonempty_of_ne_nil
              (ne_nil_of_mem_rootBranches (List.get_mem T.rootBranches j)))) := by
  have hpos : 0 < T.rootBranches.length :=
    List.length_pos_of_ne_nil (rootBranches_ne_nil_of_children_ne_nil h)
  let f : Fin T.rootBranches.length → ℝ := fun j ↦
    pathCost C (T.rootBranches.get j).toFinset
      (toFinset_nonempty_of_ne_nil
        (ne_nil_of_mem_rootBranches (List.get_mem T.rootBranches j)))
  change T.rootBacktrackCost C h = optimalUserPathCost hpos f
  have hspec := T.rootBacktrackBest_spec C h
  apply le_antisymm
  · rcases List.mem_iff_get.mp hspec.1 with ⟨j, hj⟩
    have hne_j : T.rootBranches.get j ≠ [] :=
      ne_nil_of_mem_rootBranches (List.get_mem T.rootBranches j)
    have hcost_j : f j = T.rootBacktrackCost C h := by
      dsimp only [f]
      rw [← branchListCost_eq_pathCost C hne_j, hj, hspec.2.1]
    rw [← hcost_j]
    exact le_optimalUserPathCost hpos f j
  · rcases exists_optimalUserPath hpos f with ⟨j_hat, hj_eq, _⟩
    rw [← hj_eq]
    have hne_j : T.rootBranches.get j_hat ≠ [] :=
      ne_nil_of_mem_rootBranches (List.get_mem T.rootBranches j_hat)
    dsimp only [f]
    rw [← branchListCost_eq_pathCost C hne_j]
    exact hspec.2.2 (T.rootBranches.get j_hat) (List.get_mem T.rootBranches j_hat)

end SearchTree

/-! ### Section III & Section IV: Dependent-Tree Combination Search and Cost of Algorithm (CoA) -/

/-- The number of dependent path combinations $\tilde{N}_i = \prod_{i' \in [U] \setminus \{i\}}
N_{i'}$ for user $i \in [U]$ when each user $i'$ has $N_{i'}$ valid paths in $T_{i'}$
(Section III, line 459). -/
def numDependentCombinations {U : ℕ} (N : Fin U → ℕ) (i : Fin U) : ℕ :=
  ∏ i' ∈ Finset.univ.erase i, N i'

theorem numDependentCombinations_def {U : ℕ} (N : Fin U → ℕ) (i : Fin U) :
    numDependentCombinations N i = ∏ i' ∈ Finset.univ.erase i, N i' := by
  rfl

/-- Multiplying the $i$-th user's path count $N_i$ by its dependent combination count
$\tilde{N}_i = \prod_{i' \in [U] \setminus \{i\}} N_{i'}$ yields the full Cartesian product size
$\prod_{i' \in [U]} N_{i'}$. -/
theorem mul_numDependentCombinations {U : ℕ} (N : Fin U → ℕ) (i : Fin U) :
    N i * numDependentCombinations N i = ∏ i' : Fin U, N i' :=
  Finset.mul_prod_erase Finset.univ N (Finset.mem_univ i)

/-- If every user has at least one valid path ($1 \le N_{i'}$), then user $i$ has at least one
dependent path combination ($1 \le \tilde{N}_i$). -/
theorem one_le_numDependentCombinations {U : ℕ} {N : Fin U → ℕ}
    (hN : ∀ i', 1 ≤ N i') (i : Fin U) :
    1 ≤ numDependentCombinations N i :=
  Finset.one_le_prod fun i' _ ↦ hN i'

/-- The Cartesian product $\prod_{i' \in [U] \setminus \{i\}} \mathcal{P}_{i'}$ of dependent path
indices for user $i \in [U]$ (Section III, lines 447–449). -/
abbrev DependentComb {U : ℕ} (N : Fin U → ℕ) (i : Fin U) : Type :=
  (i' : {i' : Fin U // i' ≠ i}) → Fin (N i'.1)

/-- The cardinality of the dependent-path Cartesian product `DependentComb N i` equals
$\tilde{N}_i = \prod_{i' \in [U] \setminus \{i\}} N_{i'}$. -/
theorem card_dependentComb {U : ℕ} (N : Fin U → ℕ) (i : Fin U) :
    Fintype.card (DependentComb N i) = numDependentCombinations N i := by
  rw [Fintype.card_pi, numDependentCombinations_def]
  simp only [Fintype.card_fin]
  refine Finset.prod_bij (fun (x : {i' : Fin U // i' ≠ i}) _ ↦ x.1) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro b hb
    exact ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

/-- Total cost $\tilde{C}_{ij} = \min_{i' \in [U]} \hat{C}_{i' j}$ of the $j$-th path combination
for user $i$ across all users $i' \in [U]$ (Section III, line 454; Appendix A, Item 2,
lines 889–892). -/
def combinationCost {U : ℕ} (hU : 0 < U) (pathCosts : Fin U → ℝ) : ℝ :=
  have hne : (Finset.univ : Finset (Fin U)).Nonempty := ⟨⟨0, hU⟩, Finset.mem_univ _⟩
  Finset.univ.inf' hne pathCosts

theorem combinationCost_def {U : ℕ} (hU : 0 < U) (pathCosts : Fin U → ℝ) :
    combinationCost hU pathCosts =
      Finset.univ.inf' ⟨⟨0, hU⟩, Finset.mem_univ _⟩ pathCosts := by
  rfl

/-- Every user's individual path cost $\hat{C}_{i' j}$ in a combination is at least the
combination cost $\tilde{C}_{ij}$. -/
theorem combinationCost_le {U : ℕ} (hU : 0 < U) (pathCosts : Fin U → ℝ) (i' : Fin U) :
    combinationCost hU pathCosts ≤ pathCosts i' :=
  Finset.inf'_le pathCosts (Finset.mem_univ i')

/-- Largest combination cost $C_i = \max_{j \in \prod_{i' \ne i} \mathcal{P}_{i'}} \tilde{C}_{ij}$
obtained by user $i$ across its user-dependent combination space `DependentComb N i`
(Section III, line 466; Appendix A, Item 4, lines 894–895). -/
def userOptimalCombinationCost {α : Type*} [Fintype α] (hα : Nonempty α) (combCost : α → ℝ) : ℝ :=
  Finset.univ.sup' (@Finset.univ_nonempty α _ hα) combCost

theorem userOptimalCombinationCost_def {α : Type*} [Fintype α] (hα : Nonempty α)
    (combCost : α → ℝ) :
    userOptimalCombinationCost hα combCost =
      Finset.univ.sup' (@Finset.univ_nonempty α _ hα) combCost := by
  rfl

theorem le_userOptimalCombinationCost {α : Type*} [Fintype α] (hα : Nonempty α)
    (combCost : α → ℝ) (j : α) :
    combCost j ≤ userOptimalCombinationCost hα combCost :=
  Finset.le_sup' combCost (Finset.mem_univ j)

/-- Global optimal combination cost $\max_{i' \in [U]} C_{i'}$ corresponding to the winning user
index $\hat{\imath} = \mathrm{argmax}_{i' \in [U]} C_{i'}$ (Section III, lines 478–489). -/
def globalOptimalCombinationCost {U : ℕ} (hU : 0 < U) (C : Fin U → ℝ) : ℝ :=
  have hne : (Finset.univ : Finset (Fin U)).Nonempty := ⟨⟨0, hU⟩, Finset.mem_univ _⟩
  Finset.univ.sup' hne C

theorem globalOptimalCombinationCost_def {U : ℕ} (hU : 0 < U) (C : Fin U → ℝ) :
    globalOptimalCombinationCost hU C =
      Finset.univ.sup' ⟨⟨0, hU⟩, Finset.mem_univ _⟩ C := by
  rfl

/-- Cost of Algorithm ($\mathrm{CoA}$), defined in Section IV (lines 806–811) as the minimum of the
path costs of the selected optimal paths across all users $i \in [U]$. -/
def costOfAlgorithm {U : ℕ} (hU : 0 < U) (assignedPathCost : Fin U → ℝ) : ℝ :=
  combinationCost hU assignedPathCost

theorem costOfAlgorithm_def {U : ℕ} (hU : 0 < U) (assignedPathCost : Fin U → ℝ) :
    costOfAlgorithm hU assignedPathCost = combinationCost hU assignedPathCost := by
  rfl

/-- Every user's assigned path SNIR is at least the Cost of Algorithm ($\mathrm{CoA}$). -/
theorem costOfAlgorithm_le_user {U : ℕ} (hU : 0 < U) (assignedPathCost : Fin U → ℝ)
    (i : Fin U) :
    costOfAlgorithm hU assignedPathCost ≤ assignedPathCost i :=
  combinationCost_le hU assignedPathCost i

/-- For any family of solution sets indexed by user $i \in [U]$ and user-dependent combination
$j \in \mathrm{DependentComb}\; N\; i = \prod_{i' \in [U] \setminus \{i\}} [N_{i'}]$ (with
$N_{i'} \ge 1$ for every user), there exists a winning user index $\hat{\imath} \in [U]$ and
dependent combination $\hat{\jmath} \in \mathrm{DependentComb}\; N\; \hat{\imath}$ whose assigned
paths achieve a Cost of Algorithm equal to the global maximum
$\max_{i' \in [U]} \max_{j \in \prod_{k \ne i'} [N_k]} \tilde{C}_{i' j}$. -/
theorem exists_optimalSolution_costOfAlgorithm {U : ℕ} (hU : 0 < U)
    (N : Fin U → ℕ) (hN : ∀ i, 1 ≤ N i)
    (solPathCost : (i : Fin U) → DependentComb N i → Fin U → ℝ) :
    ∃ (i_hat : Fin U) (j_hat : DependentComb N i_hat),
      costOfAlgorithm hU (solPathCost i_hat j_hat) =
        globalOptimalCombinationCost hU
          (fun i ↦ userOptimalCombinationCost ⟨fun i' ↦ ⟨0, hN i'.1⟩⟩
            (fun j : DependentComb N i ↦ combinationCost hU (solPathCost i j))) ∧
      ∀ (i : Fin U) (j : DependentComb N i),
        combinationCost hU (solPathCost i j) ≤
          costOfAlgorithm hU (solPathCost i_hat j_hat) := by
  have hneComb : ∀ i : Fin U, Nonempty (DependentComb N i) :=
    fun i ↦ ⟨fun i' ↦ ⟨0, hN i'.1⟩⟩
  let C : Fin U → ℝ := fun i ↦
    userOptimalCombinationCost (hneComb i)
      (fun j : DependentComb N i ↦ combinationCost hU (solPathCost i j))
  have hneU : (Finset.univ : Finset (Fin U)).Nonempty := ⟨⟨0, hU⟩, Finset.mem_univ _⟩
  rcases Finset.exists_mem_eq_sup' hneU C with ⟨i_hat, _, hi_hat⟩
  rcases Finset.exists_mem_eq_sup' (@Finset.univ_nonempty (DependentComb N i_hat) _ (hneComb i_hat))
      (fun j : DependentComb N i_hat ↦ combinationCost hU (solPathCost i_hat j)) with
    ⟨j_hat, _, hj_hat⟩
  have heq : costOfAlgorithm hU (solPathCost i_hat j_hat) =
      globalOptimalCombinationCost hU C := by
    calc costOfAlgorithm hU (solPathCost i_hat j_hat)
      _ = combinationCost hU (solPathCost i_hat j_hat) := rfl
      _ = C i_hat := hj_hat.symm
      _ = globalOptimalCombinationCost hU C := hi_hat.symm
  refine ⟨i_hat, j_hat, heq, fun i j ↦ ?_⟩
  rw [heq]
  have h1 : combinationCost hU (solPathCost i j) ≤ C i :=
    le_userOptimalCombinationCost (hneComb i)
      (fun j' : DependentComb N i ↦ combinationCost hU (solPathCost i j')) j
  have h2 : C i ≤ globalOptimalCombinationCost hU C :=
    Finset.le_sup' C (Finset.mem_univ i)
  exact h1.trans h2

/-! ### Section III-B: User Grouping and General Non-Uniform Search-Space Reduction -/

/-- Total number of dependent path combinations searched by the ungrouped algorithm across $U$
users: $\sum_{i \in [U]} \prod_{i' \in [U] \setminus \{i\}} N_{i'}$ (Section III-B,
lines 538–542). -/
def ungroupedSearchSpace {U : ℕ} (N : Fin U → ℕ) : ℕ :=
  ∑ i : Fin U, numDependentCombinations N i

theorem ungroupedSearchSpace_def {U : ℕ} (N : Fin U → ℕ) :
    ungroupedSearchSpace N = ∑ i : Fin U, ∏ i' ∈ Finset.univ.erase i, N i' := by
  rfl

/-- Total search space after partitioning users into $G$ disjoint groups of sizes $U_j$ ($j \in
[G]$), as given in Section III-B (lines 548–550):
$$\sum_{j=0}^{G-1} \sum_{i \in [U_j]} \prod_{i' \in [U_j] \setminus \{i\}} N_{j, i'}.$$ -/
def groupedSearchSpace {G : ℕ} (Uj : Fin G → ℕ) (N : (j : Fin G) → Fin (Uj j) → ℕ) : ℕ :=
  ∑ j : Fin G, ungroupedSearchSpace (N j)

theorem groupedSearchSpace_def {G : ℕ} (Uj : Fin G → ℕ)
    (N : (j : Fin G) → Fin (Uj j) → ℕ) :
    groupedSearchSpace Uj N =
      ∑ j : Fin G, ∑ i : Fin (Uj j), ∏ i' ∈ Finset.univ.erase i, N j i' := by
  rfl

/-- For a uniform path count $N_i = k$ across $U = m$ users in a single group, the ungrouped search
space is $m \cdot k^{m - 1}$. -/
@[simp]
theorem ungroupedSearchSpace_const (m k : ℕ) :
    ungroupedSearchSpace (fun _ : Fin m ↦ k) = m * k ^ (m - 1) := by
  simp [ungroupedSearchSpace_def]

/-- General non-uniform grouping reduction theorem (Section III-B, lines 544–551): for ANY
partition of $U$ users (`e : Fin U ≃ Σ j : Fin G, Fin (Uj j)`) into $G \ge 2$ nonempty disjoint
groups of arbitrary sizes $U_j \ge 1$ and arbitrary per-user path counts $N_u \ge 2$, the grouped
search space is strictly smaller than the ungrouped search space. -/
theorem groupedSearchSpace_lt_ungroupedSearchSpace
    {U G : ℕ} {Uj : Fin G → ℕ} (e : Fin U ≃ Σ j : Fin G, Fin (Uj j))
    (N : Fin U → ℕ) (hG : 2 ≤ G) (hUj : ∀ j, 1 ≤ Uj j) (hN : ∀ u, 2 ≤ N u) :
    groupedSearchSpace Uj (fun j i ↦ N (e.symm ⟨j, i⟩)) < ungroupedSearchSpace N := by
  rw [groupedSearchSpace_def, ungroupedSearchSpace_def]
  have hsum_eq :
      (∑ u : Fin U, ∏ u' ∈ Finset.univ.erase u, N u') =
        ∑ j : Fin G, ∑ i : Fin (Uj j),
          ∏ u' ∈ Finset.univ.erase (e.symm ⟨j, i⟩), N u' := by
    calc (∑ u : Fin U, ∏ u' ∈ Finset.univ.erase u, N u')
      _ = ∑ x : (Σ j : Fin G, Fin (Uj j)),
            ∏ u' ∈ Finset.univ.erase (e.symm x), N u' :=
            Fintype.sum_equiv e _ _ (fun u ↦ by simp)
      _ = ∑ j : Fin G, ∑ i : Fin (Uj j),
            ∏ u' ∈ Finset.univ.erase (e.symm ⟨j, i⟩), N u' :=
            Fintype.sum_sigma _
  rw [hsum_eq]
  have hj0 : (⟨0, by omega⟩ : Fin G) ∈ Finset.univ := Finset.mem_univ _
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨⟨0, by omega⟩, hj0, ?_⟩
  · apply Finset.sum_le_sum
    intro i _
    let f : Fin (Uj j) → Fin U := fun i' ↦ e.symm ⟨j, i'⟩
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have h1 := e.symm.injective hab
      exact eq_of_heq (Sigma.mk.inj h1).2
    have hsub : (Finset.univ.erase i).image f ⊆ Finset.univ.erase (e.symm ⟨j, i⟩) := by
      intro u hu
      rw [Finset.mem_image] at hu
      rcases hu with ⟨i', hi', rfl⟩
      rw [Finset.mem_erase] at hi' ⊢
      exact ⟨fun h ↦ hi'.1 (hf_inj h), Finset.mem_univ _⟩
    calc ∏ i' ∈ Finset.univ.erase i, N (e.symm ⟨j, i'⟩)
      _ = ∏ u' ∈ (Finset.univ.erase i).image f, N u' := by
            rw [Finset.prod_image (fun a _ b _ hab ↦ hf_inj hab)]
      _ ≤ ∏ u' ∈ Finset.univ.erase (e.symm ⟨j, i⟩), N u' :=
            Finset.prod_le_prod_of_subset_of_one_le hsub fun u' _ _ ↦ by
              have := hN u'; omega
  · have hi0 : (⟨0, hUj ⟨0, by omega⟩⟩ : Fin (Uj ⟨0, by omega⟩)) ∈ Finset.univ :=
      Finset.mem_univ _
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, hUj ⟨0, by omega⟩⟩, hi0, ?_⟩
    · let j0 : Fin G := ⟨0, by omega⟩
      let f : Fin (Uj j0) → Fin U := fun i' ↦ e.symm ⟨j0, i'⟩
      have hf_inj : Function.Injective f := fun a b hab ↦
        eq_of_heq (Sigma.mk.inj (e.symm.injective hab)).2
      have hsub : (Finset.univ.erase i).image f ⊆ Finset.univ.erase (e.symm ⟨j0, i⟩) := by
        intro u hu
        rw [Finset.mem_image] at hu
        rcases hu with ⟨i', hi', rfl⟩
        rw [Finset.mem_erase] at hi' ⊢
        exact ⟨fun h ↦ hi'.1 (hf_inj h), Finset.mem_univ _⟩
      calc ∏ i' ∈ Finset.univ.erase i, N (e.symm ⟨j0, i'⟩)
        _ = ∏ u' ∈ (Finset.univ.erase i).image f, N u' := by
              rw [Finset.prod_image (fun a _ b _ hab ↦ hf_inj hab)]
        _ ≤ ∏ u' ∈ Finset.univ.erase (e.symm ⟨j0, i⟩), N u' :=
              Finset.prod_le_prod_of_subset_of_one_le hsub fun u' _ _ ↦ by
                have := hN u'; omega
    · let j0 : Fin G := ⟨0, by omega⟩
      let j1 : Fin G := ⟨1, by omega⟩
      let i0 : Fin (Uj j0) := ⟨0, hUj j0⟩
      let i1 : Fin (Uj j1) := ⟨0, hUj j1⟩
      let f : Fin (Uj j0) → Fin U := fun i' ↦ e.symm ⟨j0, i'⟩
      have hf_inj : Function.Injective f := fun a b hab ↦
        eq_of_heq (Sigma.mk.inj (e.symm.injective hab)).2
      let S := (Finset.univ.erase i0).image f
      let T := Finset.univ.erase (e.symm ⟨j0, i0⟩)
      have hS_sub : S ⊆ T := by
        intro u hu
        rw [Finset.mem_image] at hu
        rcases hu with ⟨i', hi', rfl⟩
        rw [Finset.mem_erase] at hi' ⊢
        exact ⟨fun h ↦ hi'.1 (hf_inj h), Finset.mem_univ _⟩
      let w : Fin U := e.symm ⟨j1, i1⟩
      have hwT : w ∈ T := by
        rw [Finset.mem_erase]
        refine ⟨fun h ↦ ?_, Finset.mem_univ _⟩
        have hsig := e.symm.injective h
        have hfst : j1 = j0 := congrArg Sigma.fst hsig
        have hval := congrArg Fin.val hfst
        simp [j0, j1] at hval
      have hwS : w ∉ S := by
        intro hmem
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨i', _, hEq⟩
        have hfst : j0 = j1 := congrArg Sigma.fst (e.symm.injective hEq)
        have hval := congrArg Fin.val hfst
        simp [j0, j1] at hval
      have hprodS_pos : 0 < ∏ u' ∈ S, N u' :=
        Finset.prod_pos fun u' _ ↦ by have := hN u'; omega
      have hprod_split :
          (∏ u' ∈ T, N u') = (∏ u' ∈ S, N u') * (∏ u' ∈ T \ S, N u') := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hS_sub]
      have hw_diff : w ∈ T \ S := Finset.mem_sdiff.mpr ⟨hwT, hwS⟩
      have hdiff_ge : 2 ≤ ∏ u' ∈ T \ S, N u' := by
        have hsplit_w : (∏ u' ∈ T \ S, N u') = N w * ∏ u' ∈ (T \ S).erase w, N u' :=
          (Finset.mul_prod_erase (T \ S) N hw_diff).symm
        have hone : 1 ≤ ∏ u' ∈ (T \ S).erase w, N u' :=
          Finset.one_le_prod fun u' _ ↦ by have := hN u'; omega
        have hw2 : 2 ≤ N w := hN w
        rw [hsplit_w]
        exact le_trans (by omega) (Nat.mul_le_mul_left (N w) hone)
      have hprod_eq : (∏ i' ∈ Finset.univ.erase i0, N (e.symm ⟨j0, i'⟩)) = ∏ u' ∈ S, N u' := by
        rw [Finset.prod_image (fun a _ b _ hab ↦ hf_inj hab)]
      rw [hprod_eq, hprod_split]
      calc ∏ u' ∈ S, N u'
        _ = (∏ u' ∈ S, N u') * 1 := (Nat.mul_one _).symm
        _ < (∏ u' ∈ S, N u') * (∏ u' ∈ T \ S, N u') :=
              Nat.mul_lt_mul_of_pos_left (by omega) hprodS_pos

/-- Uniform specialization of Section III-B: when $U = G \cdot m$ users ($2 \le G$, $1 \le m$)
each have $k \ge 2$ valid paths and are divided into $G$ equally sized groups of size $m$, the
grouped search space $G \cdot m \cdot k^{m - 1}$ is strictly smaller than the ungrouped search
space $(G \cdot m) \cdot k^{G \cdot m - 1}$. -/
theorem groupedSearchSpace_lt_ungroupedSearchSpace_uniform
    {G m k : ℕ} (hG : 2 ≤ G) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    groupedSearchSpace (fun _ : Fin G ↦ m) (fun _ _ ↦ k) <
      ungroupedSearchSpace (fun _ : Fin (G * m) ↦ k) := by
  let e : Fin (G * m) ≃ Σ _ : Fin G, Fin m :=
    finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd (Fin G) (Fin m)).symm
  simpa using groupedSearchSpace_lt_ungroupedSearchSpace e (fun _ ↦ k) hG (fun _ ↦ hm) (fun _ ↦ hk)

end Papers.arxiv_2411_10228
