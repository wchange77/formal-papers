module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Navarro, Francisco Olivares,
   "Optimal-Time Contextual Pattern Matching in Compressed Space", arXiv:2606.31030,
   https://arxiv.org/abs/2606.31030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31030.CDAWGPartition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Binary CDAWG Grammar (`BinarySLP`), Prefix Extraction, and Blind Search

This module defines the `O(e_T)`-size binary straight-line program (`BinarySLP`) induced by the
CDAWG incoming-edge partition (`CDAWGPartition.lean`), proves the `O(1)`-per-character left-spine
prefix extraction identities (`eval_eq_head_append_evalFrom`, `evalFrom_step`), constructs the
concrete `≤ 3 * e_T + 1`-node CDAWG grammar, and proves exact blind-search locus finding.
-/

public section

namespace Papers.arxiv_2606_31030.CDAWGGrammar

open Finset
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings

/-! ## Section 3: Binary SLP (`Grammar`), left-child `RootedTree`, and `evalFrom` -/

section BinarySLP

/-- A binary straight-line program (grammar) on `G` nodes (`0` is the super-root of the left-child
tree; nodes `1 .. G - 1` are non-empty grammar symbols, either terminals with `depth = 1` or
binary rules `A → B · C` with `depth A = depth B + 1` and `parent A = B`). -/
structure BinarySLP (G : ℕ) where
  /-- Left-child rooted tree on `Fin G` (`root = 0`, terminals have `parent = 0`, binary nodes
  `A → B · C` have `parent A = B`). -/
  leftTree : RootedTree G
  /-- Root of `leftTree` is vertex `0`. -/
  root_eq_zero : leftTree.root.val = 0
  /-- Terminal symbol stored at depth-1 nodes (`0` otherwise). -/
  charOf : Fin G → ℕ
  /-- Right child `C` of a binary node `A → B · C` (`0` for root/terminals). -/
  rightChild : Fin G → Fin G
  /-- Every non-root binary node (`2 ≤ depth A`) has a non-root right child (`rightChild A ≠ 0`). -/
  rightChild_ne_root : ∀ A : Fin G, 2 ≤ leftTree.depth A → rightChild A ≠ leftTree.root
  /-- Acyclicity ranking strictly decreasing along both left (`parent`) and right (`rightChild`)
  children for every non-root node. -/
  rank : Fin G → ℕ
  rank_parent_lt : ∀ A : Fin G, 2 ≤ leftTree.depth A → rank (leftTree.parent A) < rank A
  rank_right_lt : ∀ A : Fin G, 2 ≤ leftTree.depth A → rank (rightChild A) < rank A

/-- Exact string expansion of grammar node `A` (`[]` for super-root `0`). -/
def BinarySLP.evalAux {G : ℕ} (gr : BinarySLP G) : ℕ → Fin G → List ℕ
  | 0, _ => []
  | r + 1, A =>
    if gr.leftTree.depth A = 0 then []
    else if gr.leftTree.depth A = 1 then [gr.charOf A]
    else gr.evalAux r (gr.leftTree.parent A) ++ gr.evalAux r (gr.rightChild A)

/-- String derived by grammar node `A` of `gr`. -/
def BinarySLP.eval {G : ℕ} (gr : BinarySLP G) (A : Fin G) : List ℕ :=
  gr.evalAux (gr.rank A + 1) A

private theorem BinarySLP.evalAux_eq_of_rank_lt {G : ℕ} (gr : BinarySLP G) :
    ∀ r₁ r₂ (A : Fin G), gr.rank A < r₁ → gr.rank A < r₂ →
      gr.evalAux r₁ A = gr.evalAux r₂ A := by
  intro r₁
  induction r₁ with
  | zero => intro _ _ h; omega
  | succ r₁ ih =>
    intro r₂ A h1 h2
    cases r₂ with
    | zero => omega
    | succ r₂ =>
      unfold BinarySLP.evalAux
      by_cases h0 : gr.leftTree.depth A = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0]
        by_cases h1d : gr.leftTree.depth A = 1
        · rw [ite_eq_left h1d, ite_eq_left h1d]
        · rw [ite_eq_right h1d, ite_eq_right h1d]
          have hge2 : 2 ≤ gr.leftTree.depth A := by omega
          have hp := gr.rank_parent_lt A hge2
          have hr := gr.rank_right_lt A hge2
          rw [ih r₂ (gr.leftTree.parent A) (by omega) (by omega),
              ih r₂ (gr.rightChild A) (by omega) (by omega)]

theorem BinarySLP.eval_root {G : ℕ} (gr : BinarySLP G) : gr.eval gr.leftTree.root = [] := by
  unfold BinarySLP.eval BinarySLP.evalAux; simp [gr.leftTree.depth_root]

theorem BinarySLP.eval_term {G : ℕ} (gr : BinarySLP G) {A : Fin G}
    (h1 : gr.leftTree.depth A = 1) : gr.eval A = [gr.charOf A] := by
  unfold BinarySLP.eval BinarySLP.evalAux; simp [h1]

theorem BinarySLP.eval_bin {G : ℕ} (gr : BinarySLP G) {A : Fin G}
    (h2 : 2 ≤ gr.leftTree.depth A) :
    gr.eval A = gr.eval (gr.leftTree.parent A) ++ gr.eval (gr.rightChild A) := by
  unfold BinarySLP.eval
  conv_lhs => unfold BinarySLP.evalAux
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hp := gr.rank_parent_lt A h2
  have hr := gr.rank_right_lt A h2
  rw [gr.evalAux_eq_of_rank_lt (gr.rank A) (gr.rank (gr.leftTree.parent A) + 1) _
      (by omega) (by omega),
      gr.evalAux_eq_of_rank_lt (gr.rank A) (gr.rank (gr.rightChild A) + 1) _
      (by omega) (by omega)]

/-- Right-spine suffix of `eval A` starting from depth `d` (`2 ≤ d ≤ depth A + 1`), i.e., the
concatenation of `eval (rightChild (levelAncestor A k))` for `k = d, ..., depth A`. -/
def BinarySLP.evalFrom {G : ℕ} (gr : BinarySLP G) (A : Fin G) (d : ℕ) : List ℕ :=
  if d = 0 then gr.eval A
  else if d ≤ gr.leftTree.depth A then
    ((List.range (gr.leftTree.depth A + 1 - d)).map fun k =>
      gr.eval (gr.rightChild (gr.leftTree.levelAncestor A (d + k)))).flatten
  else []

/-- **Left-spine unfolding identity** (the heart of `O(1)`-per-character prefix extraction):
for every non-root node `A` (`1 ≤ depth A`),
`eval A = [charOf (levelAncestor A 1)] ++ evalFrom A 2`. -/
theorem BinarySLP.eval_eq_head_append_evalFrom {G : ℕ} (gr : BinarySLP G) {A : Fin G}
    (hpos : 1 ≤ gr.leftTree.depth A) :
    gr.eval A = [gr.charOf (gr.leftTree.levelAncestor A 1)] ++ gr.evalFrom A 2 := by
  generalize hd : gr.leftTree.depth A = D
  induction D generalizing A with
  | zero => omega
  | succ D ih =>
    cases D with
    | zero =>
      have hd1 : gr.leftTree.depth A = 1 := hd
      rw [gr.eval_term hd1]
      have hla : gr.leftTree.levelAncestor A 1 = A := by
        rw [← hd1, gr.leftTree.levelAncestor_self]
      have hef : gr.evalFrom A 2 = [] := by
        unfold BinarySLP.evalFrom; simp [hd1]
      rw [hla, hef, List.append_nil]
    | succ D' =>
      have hd_ge2 : 2 ≤ gr.leftTree.depth A := by omega
      have hne_r : A ≠ gr.leftTree.root := fun h => by
        rw [h, gr.leftTree.depth_root] at hd; omega
      set B := gr.leftTree.parent A
      have hdB : gr.leftTree.depth B = D' + 1 := by
        have := gr.leftTree.depth_parent A hne_r
        change gr.leftTree.depth B + 1 = gr.leftTree.depth A at this
        omega
      have hih := ih (by omega) hdB
      rw [gr.eval_bin hd_ge2, hih, List.append_assoc]
      have hla1 : gr.leftTree.levelAncestor B 1 = gr.leftTree.levelAncestor A 1 := by
        have hanc : gr.leftTree.IsAncestor (gr.leftTree.levelAncestor B 1) A :=
          gr.leftTree.isAncestor_trans (gr.leftTree.isAncestor_levelAncestor B 1)
            (gr.leftTree.isAncestor_parent A)
        have hd1 : gr.leftTree.depth (gr.leftTree.levelAncestor B 1) = 1 :=
          gr.leftTree.depth_levelAncestor (by omega)
        have h1 := gr.leftTree.isAncestor_eq_levelAncestor hanc
        rw [hd1] at h1; exact h1.symm
      rw [hla1]; congr 1
      -- Show `evalFrom B 2 ++ eval (rightChild A) = evalFrom A 2`
      unfold BinarySLP.evalFrom
      have hn2 : (2 : ℕ) ≠ 0 := by decide
      rw [ite_eq_right hn2, ite_eq_right hn2, ite_eq_left hd_ge2]
      by_cases hD0 : D' = 0
      · subst hD0
        rw [ite_eq_right (by omega)]
        simp only [hd, show 2 + 1 - 2 = 1 by decide, List.range_one, List.map_singleton,
          List.flatten_singleton, add_zero, List.nil_append]
        have hd2 : gr.leftTree.depth A = 2 := hd
        have hla_self : gr.leftTree.levelAncestor A 2 = A := by
          rw [← hd2, gr.leftTree.levelAncestor_self]
        rw [hla_self]
      · rw [ite_eq_left (by omega)]
        have hlen_eq : gr.leftTree.depth A + 1 - 2 = (gr.leftTree.depth B + 1 - 2) + 1 := by omega
        rw [hlen_eq, List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton]
        congr 1
        · congr 1; refine List.map_congr_left fun k hk => ?_
          rw [List.mem_range] at hk
          have hanc : gr.leftTree.IsAncestor (gr.leftTree.levelAncestor B (2 + k)) A :=
            gr.leftTree.isAncestor_trans (gr.leftTree.isAncestor_levelAncestor B (2 + k))
              (gr.leftTree.isAncestor_parent A)
          have hdk : gr.leftTree.depth (gr.leftTree.levelAncestor B (2 + k)) = 2 + k :=
            gr.leftTree.depth_levelAncestor (by omega)
          have heq : gr.leftTree.levelAncestor B (2 + k) =
              gr.leftTree.levelAncestor A (2 + k) := by
            have h1 := gr.leftTree.isAncestor_eq_levelAncestor hanc
            rw [hdk] at h1; exact h1.symm
          rw [heq]
        · have hsum : 2 + (gr.leftTree.depth B + 1 - 2) = gr.leftTree.depth A := by omega
          rw [hsum, gr.leftTree.levelAncestor_self]

/-- **One-step unfolding of `evalFrom A d`** when `2 ≤ d ≤ depth A`. -/
theorem BinarySLP.evalFrom_step {G : ℕ} (gr : BinarySLP G) {A : Fin G} {d : ℕ}
    (h2 : 2 ≤ d) (hle : d ≤ gr.leftTree.depth A) :
    gr.evalFrom A d =
      gr.eval (gr.rightChild (gr.leftTree.levelAncestor A d)) ++ gr.evalFrom A (d + 1) := by
  unfold BinarySLP.evalFrom
  rw [ite_eq_right (by omega), ite_eq_left hle, ite_eq_right (by omega)]
  have hlen : gr.leftTree.depth A + 1 - d = (gr.leftTree.depth A - d) + 1 := by omega
  rw [hlen, List.range_succ_eq_map, List.map_cons, List.flatten_cons, add_zero]
  congr 1
  by_cases hlt : d + 1 ≤ gr.leftTree.depth A
  · rw [ite_eq_left hlt, List.map_map]
    have hsub : gr.leftTree.depth A - d = gr.leftTree.depth A + 1 - (d + 1) := by omega
    rw [hsub]; congr 1; refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, show d + (k + 1) = d + 1 + k by omega]
  · rw [ite_eq_right hlt]
    have h0 : gr.leftTree.depth A - d = 0 := by omega
    simp [h0]

/-- `evalFrom A d` is empty whenever `depth A < d`. -/
theorem BinarySLP.evalFrom_eq_nil_of_gt {G : ℕ} (gr : BinarySLP G) {A : Fin G} {d : ℕ}
    (hgt : gr.leftTree.depth A < d) : gr.evalFrom A d = [] := by
  unfold BinarySLP.evalFrom
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Non-empty grammar node `A` derives a non-empty string. -/
theorem BinarySLP.eval_nonempty {G : ℕ} (gr : BinarySLP G) {A : Fin G}
    (hpos : 1 ≤ gr.leftTree.depth A) : 0 < (gr.eval A).length := by
  rw [gr.eval_eq_head_append_evalFrom hpos]; simp

/-! ## Section 4: Constructing the `≤ 3 * e_T + 1`-node CDAWG binary SLP -/

/-- Exact CDAWG grammar construction for sentinel-free body `S` (`sentinel ∉ S`, `0 < S.length`).
We assign grammar node ids in `[1, G - 1]` (with `0` = super-root):
1. Terminals (`1 .. eRight`): `termId(idx) = 1 + idx` for each edge `idx : Fin (eRight)`
   (used whenever `e.src = root`, carrying `e.label[0]`).
2. `Xtail` binary nodes (`1 + eRight .. 2 * eRight`): allocated for each incoming edge `j < K_v - 1`
   of each non-root node `v`.
3. `L` binary nodes (`1 + 2 * eRight .. 2 * eRight + numNodes`): allocated for each non-root node
   `v` with `slink v ≠ root`.
Total nodes: `G := 1 + 2 * eRight S sentinel + numNodes S sentinel ≤ 3 * eRight S sentinel + 1`! -/
@[expose] def grammarSize (S : List ℕ) (sentinel : ℕ) : ℕ :=
  1 + 2 * eRight S sentinel + numNodes S sentinel

theorem grammarSize_pos (S : List ℕ) (sentinel : ℕ) : 0 < grammarSize S sentinel := by
  unfold grammarSize; omega

theorem grammarSize_le {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (hpos : 0 < S.length) :
    grammarSize S sentinel ≤ 3 * eRight S sentinel + 1 := by
  have := numNodes_le_eRight hno hpos; unfold grammarSize; omega

/-- Index of edge `e` in `allRightEdges S sentinel`. -/
def rightEdgeIdx (S : List ℕ) (sentinel : ℕ) (e : RightEdge (numNodes S sentinel)) : ℕ :=
  (allRightEdges S sentinel).idxOf e

theorem rightEdgeIdx_lt {S : List ℕ} {sentinel : ℕ} {e : RightEdge (numNodes S sentinel)}
    (he : e ∈ allRightEdges S sentinel) : rightEdgeIdx S sentinel e < eRight S sentinel :=
  List.idxOf_lt_length_iff.mpr he

/-- Indexing `allRightEdges` at `rightEdgeIdx S sentinel e` recovers `e`. -/
theorem allRightEdges_getElem_rightEdgeIdx {S : List ℕ} {sentinel : ℕ}
    {e : RightEdge (numNodes S sentinel)} (he : e ∈ allRightEdges S sentinel) :
    (allRightEdges S sentinel)[rightEdgeIdx S sentinel e]'(rightEdgeIdx_lt he) = e := by
  unfold rightEdgeIdx; exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr he)

/-- Terminal grammar node id `1 + idx` for edge `e` (depth `1`, deriving `[e.label[0]]`). -/
def termNodeId (S : List ℕ) (sentinel : ℕ) (e : RightEdge (numNodes S sentinel)) :
    Fin (grammarSize S sentinel) :=
  let idx := rightEdgeIdx S sentinel e
  if h : idx < eRight S sentinel then ⟨1 + idx, by unfold grammarSize; omega⟩
  else ⟨0, by unfold grammarSize; omega⟩

/-- Candidate `Xtail` binary node id `1 + eRight + idx` for edge `e` (used when `e` is NOT the
last incoming edge of `e.dst`). -/
def xtailSlotId (S : List ℕ) (sentinel : ℕ) (e : RightEdge (numNodes S sentinel)) :
    Fin (grammarSize S sentinel) :=
  let idx := rightEdgeIdx S sentinel e
  if h : idx < eRight S sentinel then ⟨1 + eRight S sentinel + idx, by unfold grammarSize; omega⟩
  else ⟨0, by unfold grammarSize; omega⟩

/-- Candidate `L` binary node id `1 + 2 * eRight + v.val` for node `v` (used when `v ≠ root` and
`slink v ≠ root`). -/
def lSlotId (S : List ℕ) (sentinel : ℕ) (v : Fin (numNodes S sentinel)) :
    Fin (grammarSize S sentinel) :=
  ⟨1 + 2 * eRight S sentinel + v.val, by have := v.isLt; unfold grammarSize; omega⟩

/-- Fuel-bounded effective grammar node id for `X(v)` (`v ≠ root`). -/
def xNodeIdAux (S : List ℕ) (sentinel : ℕ) :
    ℕ → Fin (numNodes S sentinel) → Fin (grammarSize S sentinel)
  | 0, _ => ⟨0, by unfold grammarSize; omega⟩
  | fuel + 1, v =>
    match inRightEdges S sentinel v with
    | [] => ⟨0, by unfold grammarSize; omega⟩
    | [e] =>
        if e.src = rootNode S sentinel then termNodeId S sentinel e
        else xNodeIdAux S sentinel fuel e.src
    | e :: _ :: _ => xtailSlotId S sentinel e

/-- Effective grammar node id for `X(v)` (for `v ≠ root`), deriving
`ℓ(v).take (|ℓ(v)| - minlen(v) + 1)`. -/
def xId (S : List ℕ) (sentinel : ℕ) (v : Fin (numNodes S sentinel)) :
    Fin (grammarSize S sentinel) :=
  xNodeIdAux S sentinel (S.length + 2) v

/-- Effective grammar node id for `Y(e)`: `termNodeId e` if `e.src = root`, else `xId e.src`. -/
def yId (S : List ℕ) (sentinel : ℕ) (e : RightEdge (numNodes S sentinel)) :
    Fin (grammarSize S sentinel) :=
  if e.src = rootNode S sentinel then termNodeId S sentinel e
  else xId S sentinel e.src

/-- Effective grammar node id for `Xtail(v, j)` (`j < (inRightEdges v).length`):
`xtailSlotId es[j]` if `j + 1 < es.length`, else `yId es[j]`. -/
def xtailId (S : List ℕ) (sentinel : ℕ) (v : Fin (numNodes S sentinel)) (j : ℕ) :
    Fin (grammarSize S sentinel) :=
  let es := inRightEdges S sentinel v
  if h : j < es.length then
    if j + 1 < es.length then xtailSlotId S sentinel (es[j]'h)
    else yId S sentinel (es[j]'h)
  else ⟨0, by unfold grammarSize; omega⟩

/-- Effective grammar node id for `L(v)` (`0` if `v = root`, `xId v` if `slink v = root`,
else `lSlotId v`). -/
def lId (S : List ℕ) (sentinel : ℕ) (v : Fin (numNodes S sentinel)) :
    Fin (grammarSize S sentinel) :=
  if v = rootNode S sentinel then ⟨0, by unfold grammarSize; omega⟩
  else if slink S sentinel v = rootNode S sentinel then xId S sentinel v
  else lSlotId S sentinel v

/-- Left child and right child of every grammar node `A : Fin (grammarSize S sentinel)`. -/
def grammarChildren (S : List ℕ) (sentinel : ℕ) (A : Fin (grammarSize S sentinel)) :
    Fin (grammarSize S sentinel) × Fin (grammarSize S sentinel) :=
  let z : Fin (grammarSize S sentinel) := ⟨0, by unfold grammarSize; omega⟩
  let eR := eRight S sentinel
  if A.val = 0 then (z, z)
  else if A.val ≤ eR then (z, z)
  else if A.val ≤ 2 * eR then
    let idx := A.val - 1 - eR
    if hi : idx < (allRightEdges S sentinel).length then
      let e := (allRightEdges S sentinel)[idx]'hi
      let es := inRightEdges S sentinel e.dst
      let j := es.idxOf e
      if j + 1 < es.length then
        (yId S sentinel e, xtailId S sentinel e.dst (j + 1))
      else (z, z)
    else (z, z)
  else
    let vIdx := A.val - 1 - 2 * eR
    if hv : vIdx < numNodes S sentinel then
      let v : Fin (numNodes S sentinel) := ⟨vIdx, hv⟩
      if v ≠ rootNode S sentinel ∧ slink S sentinel v ≠ rootNode S sentinel then
        (xId S sentinel v, lId S sentinel (slink S sentinel v))
      else (z, z)
    else (z, z)

/-- Terminal character at node `A` (`e.label[0]` for terminal slots `1..eRight`, else `0`). -/
def grammarChar (S : List ℕ) (sentinel : ℕ) (A : Fin (grammarSize S sentinel)) : ℕ :=
  if h1 : 1 ≤ A.val ∧ A.val ≤ eRight S sentinel then
    let e := (allRightEdges S sentinel)[A.val - 1]'(by rw [allRightEdges_length]; omega)
    match e.label with | c :: _ => c | [] => 0
  else 0

/-- Acyclicity rank of every grammar node `A : Fin (grammarSize S sentinel)`, strictly decreasing
from every non-root node to its left-tree parent and from every binary node to its right child. -/
def grammarRank (S : List ℕ) (sentinel : ℕ) (A : Fin (grammarSize S sentinel)) : ℕ :=
  let eR := eRight S sentinel
  if A.val = 0 then 0
  else if A.val ≤ eR then 1
  else if A.val ≤ 2 * eR then
    let idx := A.val - 1 - eR
    if hi : idx < (allRightEdges S sentinel).length then
      let e := (allRightEdges S sentinel)[idx]'hi
      let es := inRightEdges S sentinel e.dst
      let j := es.idxOf e
      if j + 1 < es.length then
        (nodeLabel S sentinel e.dst).length * (2 * eR + 4) + (es.length - j) + 2
      else 1
    else 1
  else
    let vIdx := A.val - 1 - 2 * eR
    if hv : vIdx < numNodes S sentinel then
      let v : Fin (numNodes S sentinel) := ⟨vIdx, hv⟩
      if v ≠ rootNode S sentinel ∧ slink S sentinel v ≠ rootNode S sentinel then
        (nodeLabel S sentinel v).length * (2 * eR + 4) + (eR + 3)
      else 1
    else 1

/-- Fuel-bounded depth in the left-child tree. -/
def grammarDepthAux (S : List ℕ) (sentinel : ℕ) :
    ℕ → Fin (grammarSize S sentinel) → ℕ
  | 0, _ => 0
  | fuel + 1, A =>
    if A.val = 0 then 0
    else grammarDepthAux S sentinel fuel (grammarChildren S sentinel A).1 + 1

/-- Depth in the left-child tree of the CDAWG binary SLP. -/
def grammarDepth (S : List ℕ) (sentinel : ℕ) (A : Fin (grammarSize S sentinel)) : ℕ :=
  grammarDepthAux S sentinel (grammarRank S sentinel A + 1) A

theorem edge_src_lt_dst {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) {e : RightEdge (numNodes S sentinel)}
    (he : e ∈ allRightEdges S sentinel) :
    e.dst ≠ rootNode S sentinel ∧
      (nodeLabel S sentinel e.src).length < (nodeLabel S sentinel e.dst).length := by
  obtain ⟨u, hns, c, hc, rfl⟩ := mem_allRightEdges_iff.mp he
  have hsp := mkRightEdge_spec hno hns hc
  rw [mkRightEdge_src]
  by_cases hs : (mkRightEdge S sentinel u c).dst = sinkNode S sentinel
  · rw [hs, nodeLabel_sink]
    have hl := hsp.2.2.2.1 hs
    have hle := (mem_occursPos.mp hl.1).1
    exact ⟨(rootNode_ne_sinkNode hno hpos).symm, by simp; omega⟩
  · have h2 := hsp.2.2.2.2 hs
    have hlt : (nodeLabel S sentinel u).length <
        (nodeLabel S sentinel (mkRightEdge S sentinel u c).dst).length := by
      have := h2.2.2.1; have := hsp.2.1; omega
    refine ⟨fun h => ?_, hlt⟩
    rw [h, nodeLabel_root hno hpos] at hlt; simp at hlt

private theorem len_nodeLabel_le {S : List ℕ} {sentinel : ℕ}
    (v : Fin (numNodes S sentinel)) : (nodeLabel S sentinel v).length ≤ S.length + 1 := by
  by_cases hs : v = sinkNode S sentinel
  · subst hs; rw [nodeLabel_sink]; simp
  · have h2 := card_occursPos_ge_two_of_rightMax (nodeLabel_isMaximal hs).1
    obtain ⟨p, hp⟩ := Finset.card_pos.mp
      (by omega : 0 < (occursPos S (nodeLabel S sentinel v)).card)
    have hle := (mem_occursPos.mp hp).1; omega

private theorem xNodeIdAux_eq_of_fuel {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) :
    ∀ f₁ f₂ (v : Fin (numNodes S sentinel)), v ≠ rootNode S sentinel →
      (nodeLabel S sentinel v).length < f₁ → (nodeLabel S sentinel v).length < f₂ →
      xNodeIdAux S sentinel f₁ v = xNodeIdAux S sentinel f₂ v := by
  intro f₁
  induction f₁ with
  | zero => intro _ _ _ h; omega
  | succ f₁ ih =>
    intro f₂ v hvr h1 h2
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      unfold xNodeIdAux
      cases hes : inRightEdges S sentinel v with
      | nil => rfl
      | cons e rest =>
        cases rest with
        | nil =>
          dsimp only
          by_cases hsr : e.src = rootNode S sentinel
          · rw [ite_eq_left hsr, ite_eq_left hsr]
          · rw [ite_eq_right hsr, ite_eq_right hsr]
            have he_in : e ∈ inRightEdges S sentinel v := by rw [hes]; simp
            have ⟨he_all, hdst⟩ := mem_inRightEdges_iff.mp he_in
            have hlt := (edge_src_lt_dst hno hpos he_all).2
            rw [hdst] at hlt
            exact ih f₂ e.src hsr (by omega) (by omega)
        | cons _ _ => rfl

private theorem xId_unfold {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (hpos : 0 < S.length)
    (v : Fin (numNodes S sentinel)) :
    xId S sentinel v =
      match inRightEdges S sentinel v with
      | [] => ⟨0, by unfold grammarSize; omega⟩
      | [e] =>
          if e.src = rootNode S sentinel then termNodeId S sentinel e
          else xId S sentinel e.src
      | e :: _ :: _ => xtailSlotId S sentinel e := by
  unfold xId
  conv_lhs => unfold xNodeIdAux
  cases hes : inRightEdges S sentinel v with
  | nil => rfl
  | cons e rest =>
    cases rest with
    | nil =>
      by_cases hsr : e.src = rootNode S sentinel
      · simp [hsr]
      · simp only [ite_eq_right hsr]
        have he_in : e ∈ inRightEdges S sentinel v := by rw [hes]; simp
        have ⟨he_all, hdst⟩ := mem_inRightEdges_iff.mp he_in
        have hlt := (edge_src_lt_dst hno hpos he_all).2
        rw [hdst] at hlt
        have hle := len_nodeLabel_le (S := S) (sentinel := sentinel) v
        exact xNodeIdAux_eq_of_fuel hno hpos (S.length + 1) (S.length + 2) e.src hsr
          (by omega) (by omega)
    | cons _ _ => rfl

private theorem termNodeId_val {S : List ℕ} {sentinel : ℕ}
    {e : RightEdge (numNodes S sentinel)} (he : e ∈ allRightEdges S sentinel) :
    (termNodeId S sentinel e).val = 1 + rightEdgeIdx S sentinel e ∧
      1 ≤ (termNodeId S sentinel e).val ∧
      (termNodeId S sentinel e).val ≤ eRight S sentinel := by
  have hlt := rightEdgeIdx_lt he
  unfold termNodeId; rw [dite_eq_left hlt]; dsimp only; omega

private theorem xtailSlotId_val {S : List ℕ} {sentinel : ℕ}
    {e : RightEdge (numNodes S sentinel)} (he : e ∈ allRightEdges S sentinel) :
    (xtailSlotId S sentinel e).val = 1 + eRight S sentinel + rightEdgeIdx S sentinel e ∧
      eRight S sentinel < (xtailSlotId S sentinel e).val ∧
      (xtailSlotId S sentinel e).val ≤ 2 * eRight S sentinel := by
  have hlt := rightEdgeIdx_lt he
  unfold xtailSlotId; rw [dite_eq_left hlt]; dsimp only; omega

private theorem grammarRank_termNodeId {S : List ℕ} {sentinel : ℕ}
    {e : RightEdge (numNodes S sentinel)} (he : e ∈ allRightEdges S sentinel) :
    grammarRank S sentinel (termNodeId S sentinel e) = 1 := by
  have hv := termNodeId_val he
  unfold grammarRank; rw [ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem grammarRank_xtailSlotId {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {v : Fin (numNodes S sentinel)} {j : ℕ}
    (hj : j + 1 < (inRightEdges S sentinel v).length) :
    let es := inRightEdges S sentinel v
    let e := es[j]'(by change j < (inRightEdges S sentinel v).length; omega)
    grammarRank S sentinel (xtailSlotId S sentinel e) =
      (nodeLabel S sentinel v).length * (2 * eRight S sentinel + 4) + (es.length - j) + 2 ∧
    grammarChildren S sentinel (xtailSlotId S sentinel e) =
      (yId S sentinel e, xtailId S sentinel v (j + 1)) := by
  dsimp only
  set es := inRightEdges S sentinel v
  have hj' : j + 1 < es.length := hj
  set e := es[j]'(by omega)
  have he_in : e ∈ inRightEdges S sentinel v := List.getElem_mem (by omega)
  obtain ⟨he_all, hdst⟩ := mem_inRightEdges_iff.mp he_in
  have hlt := rightEdgeIdx_lt he_all
  have hv := xtailSlotId_val he_all
  have hsub : (xtailSlotId S sentinel e).val - 1 - eRight S sentinel =
      rightEdgeIdx S sentinel e := by omega
  have hlt_sub : (xtailSlotId S sentinel e).val - 1 - eRight S sentinel <
      (allRightEdges S sentinel).length := by rw [allRightEdges_length]; omega
  have hget : (allRightEdges S sentinel)[(xtailSlotId S sentinel e).val - 1 - eRight S sentinel]'
      hlt_sub = e := by
    have h1 : (allRightEdges S sentinel)[rightEdgeIdx S sentinel e]'(by
        rw [allRightEdges_length]; exact hlt) = e :=
      List.getElem_idxOf
        (show (allRightEdges S sentinel).idxOf e < (allRightEdges S sentinel).length from hlt)
    exact Option.some.inj (by
      rw [← List.getElem?_eq_getElem hlt_sub, hsub,
        List.getElem?_eq_getElem (by rw [allRightEdges_length]; exact hlt), h1])
  have hidx_es : es.idxOf e = j := by
    have hnd := inRightEdges_nodup hno v
    have heq : es[es.idxOf e]'(List.idxOf_lt_length_iff.mpr he_in) = es[j]'(by omega) :=
      List.getElem_idxOf _
    exact (hnd.getElem_inj_iff).mp heq
  constructor
  · unfold grammarRank
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    dsimp only; rw [dite_eq_left hlt_sub, hget, hdst]
    change (if es.idxOf e + 1 < es.length then _ else 1) = _
    rw [hidx_es, ite_eq_left hj']
  · unfold grammarChildren
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    dsimp only; rw [dite_eq_left hlt_sub, hget, hdst]
    change (if es.idxOf e + 1 < es.length then _ else _) = _
    rw [hidx_es, ite_eq_left hj']

private theorem grammarRank_lSlotId {S : List ℕ} {sentinel : ℕ}
    {v : Fin (numNodes S sentinel)} (hvr : v ≠ rootNode S sentinel)
    (hsl : slink S sentinel v ≠ rootNode S sentinel) :
    grammarRank S sentinel (lSlotId S sentinel v) =
      (nodeLabel S sentinel v).length * (2 * eRight S sentinel + 4) + (eRight S sentinel + 3) ∧
    grammarChildren S sentinel (lSlotId S sentinel v) =
      (xId S sentinel v, lId S sentinel (slink S sentinel v)) := by
  have hv : (lSlotId S sentinel v).val = 1 + 2 * eRight S sentinel + v.val := rfl
  have hsub : (lSlotId S sentinel v).val - 1 - 2 * eRight S sentinel = v.val := by omega
  constructor
  · unfold grammarRank
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [hsub, dite_eq_left v.isLt, Fin.eta]
    rw [ite_eq_left ⟨hvr, hsl⟩]
  · unfold grammarChildren
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [hsub, dite_eq_left v.isLt, Fin.eta]
    rw [ite_eq_left ⟨hvr, hsl⟩]

private theorem xId_ne_zero_and_rank {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) :
    ∀ L (v : Fin (numNodes S sentinel)), v ≠ rootNode S sentinel →
      (nodeLabel S sentinel v).length ≤ L →
      (xId S sentinel v).val ≠ 0 ∧
      grammarRank S sentinel (xId S sentinel v) ≤
        (nodeLabel S sentinel v).length * (2 * eRight S sentinel + 4) +
          (eRight S sentinel + 2) := by
  intro L
  induction L with
  | zero =>
    intro v hvr hle
    have hgt : 0 < (nodeLabel S sentinel v).length := by
      by_cases hvs : v = sinkNode S sentinel
      · subst hvs; rw [nodeLabel_sink]; simp
      · have hsp := minlen_spec hno hpos hvr hvs; omega
    omega
  | succ L ih =>
    intro v hvr hle
    rw [xId_unfold hno hpos v]
    have hpart := inRightEdges_partition hno hpos hvr
    cases hes : inRightEdges S sentinel v with
    | nil =>
      have hpos_es := hpart.1
      rw [hes] at hpos_es; simp at hpos_es
    | cons e rest =>
      have he_in : e ∈ inRightEdges S sentinel v := by rw [hes]; simp
      have ⟨he_all, hdst⟩ := mem_inRightEdges_iff.mp he_in
      cases rest with
      | nil =>
        dsimp only
        by_cases hsr : e.src = rootNode S sentinel
        · rw [ite_eq_left hsr]
          have hv := termNodeId_val he_all
          rw [grammarRank_termNodeId he_all]
          exact ⟨by omega, by omega⟩
        · rw [ite_eq_right hsr]
          have hlt := (edge_src_lt_dst hno hpos he_all).2
          rw [hdst] at hlt
          have hrec := ih e.src hsr (by omega)
          refine ⟨hrec.1, ?_⟩
          have hmul : (nodeLabel S sentinel e.src).length * (2 * eRight S sentinel + 4) ≤
              (nodeLabel S sentinel v).length * (2 * eRight S sentinel + 4) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      | cons e₂ rest' =>
        dsimp only
        have hj : 0 + 1 < (inRightEdges S sentinel v).length := by rw [hes]; simp
        have hget0 : (inRightEdges S sentinel v)[0]'(by omega) = e := by simp [hes]
        have hrk := (grammarRank_xtailSlotId hno hj).1
        rw [hget0] at hrk
        have hv := xtailSlotId_val he_all
        have hlen_le := inRightEdges_length_le S sentinel v
        exact ⟨by omega, by rw [hrk]; omega⟩

private theorem yId_ne_zero_and_rank {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) {e : RightEdge (numNodes S sentinel)}
    (he : e ∈ allRightEdges S sentinel) :
    (yId S sentinel e).val ≠ 0 ∧
    grammarRank S sentinel (yId S sentinel e) ≤
      (nodeLabel S sentinel e.src).length * (2 * eRight S sentinel + 4) +
        (eRight S sentinel + 2) := by
  unfold yId
  by_cases hsr : e.src = rootNode S sentinel
  · rw [ite_eq_left hsr]
    have hv := termNodeId_val he
    rw [grammarRank_termNodeId he]; omega
  · rw [ite_eq_right hsr]
    exact xId_ne_zero_and_rank hno hpos _ e.src hsr (le_refl _)

private theorem xtailId_ne_zero_and_rank {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) {v : Fin (numNodes S sentinel)} {j : ℕ}
    (hj : j < (inRightEdges S sentinel v).length) :
    (xtailId S sentinel v j).val ≠ 0 ∧
    grammarRank S sentinel (xtailId S sentinel v j) ≤
      (nodeLabel S sentinel v).length * (2 * eRight S sentinel + 4) +
        ((inRightEdges S sentinel v).length - j) + 2 := by
  unfold xtailId; rw [dite_eq_left hj]
  have he_in : (inRightEdges S sentinel v)[j]'hj ∈ inRightEdges S sentinel v :=
    List.getElem_mem hj
  obtain ⟨he_all, hdst⟩ := mem_inRightEdges_iff.mp he_in
  by_cases hj1 : j + 1 < (inRightEdges S sentinel v).length
  · rw [ite_eq_left hj1]
    have hv := xtailSlotId_val he_all
    have hrk := (grammarRank_xtailSlotId hno hj1).1
    exact ⟨by omega, by rw [hrk]⟩
  · rw [ite_eq_right hj1]
    have hy := yId_ne_zero_and_rank hno hpos he_all
    have hlt := (edge_src_lt_dst hno hpos he_all).2
    rw [hdst] at hlt
    have hmul : ((nodeLabel S sentinel ((inRightEdges S sentinel v)[j]'hj).src).length + 1) *
        (2 * eRight S sentinel + 4) ≤
        (nodeLabel S sentinel v).length * (2 * eRight S sentinel + 4) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    exact ⟨hy.1, by omega⟩

private theorem lId_ne_zero_and_rank {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) {v : Fin (numNodes S sentinel)} (hvr : v ≠ rootNode S sentinel) :
    (lId S sentinel v).val ≠ 0 ∧
    grammarRank S sentinel (lId S sentinel v) ≤
      (nodeLabel S sentinel v).length * (2 * eRight S sentinel + 4) +
        (eRight S sentinel + 3) := by
  unfold lId; rw [ite_eq_right hvr]
  by_cases hsl : slink S sentinel v = rootNode S sentinel
  · rw [ite_eq_left hsl]
    have hx := xId_ne_zero_and_rank hno hpos _ v hvr (le_refl _)
    exact ⟨hx.1, by omega⟩
  · rw [ite_eq_right hsl]
    have hrk := (grammarRank_lSlotId hvr hsl).1
    have hv : (lSlotId S sentinel v).val = 1 + 2 * eRight S sentinel + v.val := rfl
    exact ⟨by omega, by rw [hrk]⟩

private theorem grammarRank_children_lt {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) (A : Fin (grammarSize S sentinel)) (hA : A.val ≠ 0) :
    grammarRank S sentinel (grammarChildren S sentinel A).1 < grammarRank S sentinel A ∧
      ((grammarChildren S sentinel A).1.val ≠ 0 →
        (grammarChildren S sentinel A).2.val ≠ 0 ∧
        grammarRank S sentinel (grammarChildren S sentinel A).2 < grammarRank S sentinel A) := by
  set eR := eRight S sentinel
  have hr0 : grammarRank S sentinel ⟨0, by unfold grammarSize; omega⟩ = 0 := by
    unfold grammarRank; simp
  by_cases h1 : A.val ≤ eR
  · have hc : grammarChildren S sentinel A =
        (⟨0, by unfold grammarSize; omega⟩, ⟨0, by unfold grammarSize; omega⟩) := by
      unfold grammarChildren; rw [ite_eq_right hA, ite_eq_left h1]
    have hr : grammarRank S sentinel A = 1 := by
      unfold grammarRank; rw [ite_eq_right hA, ite_eq_left h1]
    rw [hc, hr, hr0]; exact ⟨by omega, fun h => absurd rfl h⟩
  · by_cases h2 : A.val ≤ 2 * eR
    · set idx := A.val - 1 - eR
      have hi : idx < eR := by omega
      set e := (allRightEdges S sentinel)[idx]'hi
      set es := inRightEdges S sentinel e.dst
      set j := es.idxOf e
      have he_all : e ∈ allRightEdges S sentinel := List.getElem_mem hi
      have he_in : e ∈ es := mem_inRightEdges_iff.mpr ⟨he_all, rfl⟩
      have hj_lt : j < es.length := List.idxOf_lt_length_iff.mpr he_in
      by_cases hj1 : j + 1 < es.length
      · have hc : grammarChildren S sentinel A =
            (yId S sentinel e, xtailId S sentinel e.dst (j + 1)) := by
          unfold grammarChildren
          rw [ite_eq_right hA, ite_eq_right h1, ite_eq_left h2]
          dsimp only
          rw [dite_eq_left (show A.val - 1 - eRight S sentinel < (allRightEdges S sentinel).length
            from hi)]
          exact ite_eq_left hj1
        have hr : grammarRank S sentinel A =
            (nodeLabel S sentinel e.dst).length * (2 * eRight S sentinel + 4) +
              (es.length - j) + 2 := by
          unfold grammarRank
          rw [ite_eq_right hA, ite_eq_right h1, ite_eq_left h2]
          dsimp only
          rw [dite_eq_left (show A.val - 1 - eRight S sentinel < (allRightEdges S sentinel).length
            from hi)]
          exact ite_eq_left hj1
        have hy := yId_ne_zero_and_rank hno hpos he_all
        have hlt_len := (edge_src_lt_dst hno hpos he_all).2
        have hmul : ((nodeLabel S sentinel e.src).length + 1) * (2 * eRight S sentinel + 4) ≤
            (nodeLabel S sentinel e.dst).length * (2 * eRight S sentinel + 4) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hmul
        have hxt := xtailId_ne_zero_and_rank hno hpos (v := e.dst) (j := j + 1) hj1
        have hles : es.length = (inRightEdges S sentinel e.dst).length := rfl
        rw [hc, hr]; dsimp only
        refine ⟨by omega, fun _ => ⟨hxt.1, by omega⟩⟩
      · have hc : grammarChildren S sentinel A =
            (⟨0, by unfold grammarSize; omega⟩, ⟨0, by unfold grammarSize; omega⟩) := by
          unfold grammarChildren
          rw [ite_eq_right hA, ite_eq_right h1, ite_eq_left h2]
          dsimp only
          rw [dite_eq_left (show A.val - 1 - eRight S sentinel < (allRightEdges S sentinel).length
            from hi)]
          exact ite_eq_right hj1
        have hr : grammarRank S sentinel A = 1 := by
          unfold grammarRank
          rw [ite_eq_right hA, ite_eq_right h1, ite_eq_left h2]
          dsimp only
          rw [dite_eq_left (show A.val - 1 - eRight S sentinel < (allRightEdges S sentinel).length
            from hi)]
          exact ite_eq_right hj1
        rw [hc, hr, hr0]; exact ⟨by omega, fun h => absurd rfl h⟩
    · set vIdx := A.val - 1 - 2 * eR
      have hv : vIdx < numNodes S sentinel := by have := A.isLt; unfold grammarSize at this; omega
      set v : Fin (numNodes S sentinel) := ⟨vIdx, hv⟩
      by_cases hcond : v ≠ rootNode S sentinel ∧ slink S sentinel v ≠ rootNode S sentinel
      · have hc : grammarChildren S sentinel A =
            (xId S sentinel v, lId S sentinel (slink S sentinel v)) := by
          unfold grammarChildren
          rw [ite_eq_right hA, ite_eq_right h1, ite_eq_right h2]
          simp only [show A.val - 1 - 2 * eRight S sentinel = vIdx from rfl, dite_eq_left hv]
          exact ite_eq_left hcond
        have hr : grammarRank S sentinel A =
            (nodeLabel S sentinel v).length * (2 * eRight S sentinel + 4) +
              (eRight S sentinel + 3) := by
          unfold grammarRank
          rw [ite_eq_right hA, ite_eq_right h1, ite_eq_right h2]
          simp only [show A.val - 1 - 2 * eRight S sentinel = vIdx from rfl, dite_eq_left hv]
          exact ite_eq_left hcond
        have hx := xId_ne_zero_and_rank hno hpos _ v hcond.1 (le_refl _)
        have hsl_sp := slink_spec hno hpos hcond.1
        have hl := lId_ne_zero_and_rank hno hpos hcond.2
        have hmul : ((nodeLabel S sentinel (slink S sentinel v)).length + 1) *
            (2 * eRight S sentinel + 4) ≤
            (nodeLabel S sentinel v).length * (2 * eRight S sentinel + 4) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hmul
        rw [hc, hr]; dsimp only
        refine ⟨by omega, fun _ => ⟨hl.1, by omega⟩⟩
      · have hc : grammarChildren S sentinel A =
            (⟨0, by unfold grammarSize; omega⟩, ⟨0, by unfold grammarSize; omega⟩) := by
          unfold grammarChildren
          rw [ite_eq_right hA, ite_eq_right h1, ite_eq_right h2]
          simp only [show A.val - 1 - 2 * eRight S sentinel = vIdx from rfl, dite_eq_left hv]
          exact ite_eq_right hcond
        have hr : grammarRank S sentinel A = 1 := by
          unfold grammarRank
          rw [ite_eq_right hA, ite_eq_right h1, ite_eq_right h2]
          simp only [show A.val - 1 - 2 * eRight S sentinel = vIdx from rfl, dite_eq_left hv]
          exact ite_eq_right hcond
        rw [hc, hr, hr0]; exact ⟨by omega, fun h => absurd rfl h⟩

private theorem grammarDepthAux_eq_of_rank_lt {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) :
    ∀ f₁ f₂ (A : Fin (grammarSize S sentinel)),
      grammarRank S sentinel A < f₁ → grammarRank S sentinel A < f₂ →
      grammarDepthAux S sentinel f₁ A = grammarDepthAux S sentinel f₂ A := by
  intro f₁
  induction f₁ with
  | zero => intro _ _ h; omega
  | succ f₁ ih =>
    intro f₂ A h1 h2
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      unfold grammarDepthAux
      by_cases h0 : A.val = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0]
        have hlt := (grammarRank_children_lt hno hpos A h0).1
        rw [ih f₂ _ (by omega) (by omega)]

private theorem grammarDepth_root (S : List ℕ) (sentinel : ℕ) :
    grammarDepth S sentinel ⟨0, by unfold grammarSize; omega⟩ = 0 := by
  unfold grammarDepth grammarDepthAux; simp

private theorem grammarDepth_parent {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) (A : Fin (grammarSize S sentinel)) (hA : A.val ≠ 0) :
    grammarDepth S sentinel (grammarChildren S sentinel A).1 + 1 = grammarDepth S sentinel A := by
  unfold grammarDepth
  conv_rhs => unfold grammarDepthAux
  rw [ite_eq_right hA]
  have hlt := (grammarRank_children_lt hno hpos A hA).1
  rw [grammarDepthAux_eq_of_rank_lt hno hpos
    (grammarRank S sentinel (grammarChildren S sentinel A).1 + 1)
    (grammarRank S sentinel A) _ (by omega) hlt]

/-- The Belazzougui–Cunial `≤ 3 * e_T + 1`-node binary SLP for `CDAWG(S)`. -/
def cdawgSLP {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (hpos : 0 < S.length) :
    BinarySLP (grammarSize S sentinel) where
  leftTree :=
    { root := ⟨0, by unfold grammarSize; omega⟩
      parent := fun A => (grammarChildren S sentinel A).1
      depth := grammarDepth S sentinel
      parent_root := by unfold grammarChildren; simp
      depth_root := grammarDepth_root S sentinel
      depth_parent := fun A hne =>
        grammarDepth_parent hno hpos A (fun h => hne (Fin.ext h)) }
  root_eq_zero := rfl
  charOf := grammarChar S sentinel
  rightChild := fun A => (grammarChildren S sentinel A).2
  rightChild_ne_root := fun A h2 => by
    change 2 ≤ grammarDepth S sentinel A at h2
    have hA : A.val ≠ 0 := by
      intro h0
      have hA0 : A = ⟨0, by unfold grammarSize; omega⟩ := Fin.ext h0
      rw [hA0, grammarDepth_root] at h2; omega
    have hp : (grammarChildren S sentinel A).1.val ≠ 0 := by
      intro hp0
      have hdp := grammarDepth_parent hno hpos A hA
      have hp_eq : (grammarChildren S sentinel A).1 = ⟨0, by unfold grammarSize; omega⟩ :=
        Fin.ext hp0
      rw [hp_eq, grammarDepth_root] at hdp; omega
    have hr := ((grammarRank_children_lt hno hpos A hA).2 hp).1
    intro h; exact hr (congrArg Fin.val h)
  rank := grammarRank S sentinel
  rank_parent_lt := fun A h2 => by
    change 2 ≤ grammarDepth S sentinel A at h2
    have hA : A.val ≠ 0 := by
      intro h0
      have hA0 : A = ⟨0, by unfold grammarSize; omega⟩ := Fin.ext h0
      rw [hA0, grammarDepth_root] at h2; omega
    exact (grammarRank_children_lt hno hpos A hA).1
  rank_right_lt := fun A h2 => by
    change 2 ≤ grammarDepth S sentinel A at h2
    have hA : A.val ≠ 0 := by
      intro h0
      have hA0 : A = ⟨0, by unfold grammarSize; omega⟩ := Fin.ext h0
      rw [hA0, grammarDepth_root] at h2; omega
    have hp : (grammarChildren S sentinel A).1.val ≠ 0 := by
      intro hp0
      have hdp := grammarDepth_parent hno hpos A hA
      have hp_eq : (grammarChildren S sentinel A).1 = ⟨0, by unfold grammarSize; omega⟩ :=
        Fin.ext hp0
      rw [hp_eq, grammarDepth_root] at hdp; omega
    exact ((grammarRank_children_lt hno hpos A hA).2 hp).2

theorem cdawgSLP_eval_termNodeId {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) {e : RightEdge (numNodes S sentinel)}
    (he : e ∈ allRightEdges S sentinel) :
    (cdawgSLP hno hpos).eval (termNodeId S sentinel e) =
      [e.label[0]'(by
        obtain ⟨u, _, c, _, rfl⟩ := mem_allRightEdges_iff.mp he
        exact mkRightEdge_label_pos hno u c)] := by
  have hv := termNodeId_val he
  have hlt := rightEdgeIdx_lt he
  have hp0 : (grammarChildren S sentinel (termNodeId S sentinel e)).1 =
      ⟨0, by unfold grammarSize; omega⟩ := by
    unfold grammarChildren; rw [ite_eq_right (by omega), ite_eq_left hv.2.2]
  have hd1 : (cdawgSLP hno hpos).leftTree.depth (termNodeId S sentinel e) = 1 := by
    have hdp := grammarDepth_parent hno hpos (termNodeId S sentinel e) (by omega)
    rw [hp0, grammarDepth_root] at hdp; exact hdp.symm
  rw [(cdawgSLP hno hpos).eval_term hd1]
  change [grammarChar S sentinel (termNodeId S sentinel e)] = _
  unfold grammarChar
  rw [dite_eq_left ⟨hv.2.1, hv.2.2⟩]
  have hsub : (termNodeId S sentinel e).val - 1 = rightEdgeIdx S sentinel e := by omega
  have hget : (allRightEdges S sentinel)[(termNodeId S sentinel e).val - 1]'(by
      rw [allRightEdges_length]; omega) = e := by
    have h1 : (allRightEdges S sentinel)[rightEdgeIdx S sentinel e]'(by
        rw [allRightEdges_length]; exact hlt) = e :=
      List.getElem_idxOf
        (show (allRightEdges S sentinel).idxOf e < (allRightEdges S sentinel).length from hlt)
    exact Option.some.inj (by
      rw [← List.getElem?_eq_getElem (by rw [allRightEdges_length]; omega), hsub,
        List.getElem?_eq_getElem (by rw [allRightEdges_length]; exact hlt), h1])
  dsimp only; rw [hget]
  obtain ⟨u, _, c, _, rfl⟩ := mem_allRightEdges_iff.mp he
  have hlp := mkRightEdge_label_pos hno u c
  have hhd : ∀ l : List ℕ, (match l with | a :: _ => a | [] => 0) = l.headD 0 :=
    fun l => by cases l <;> rfl
  rw [hhd, List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hlp]; rfl

private theorem drop_take_append {w : List ℕ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (w.drop a).take (b - a) ++ (w.drop b).take (c - b) = (w.drop a).take (c - a) := by
  have h1 : (w.drop a).drop (b - a) = w.drop b := by rw [List.drop_drop]; congr 1; omega
  have h2 : (w.drop a).take (c - a) =
      ((w.drop a).take (b - a)) ++ (((w.drop a).drop (b - a)).take (c - b)) := by
    have hsplit : c - a = (b - a) + (c - b) := by omega
    rw [hsplit, List.take_add]
  rw [h2, h1]

private theorem eval_xId_and_xtailId {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) :
    ∀ L (v : Fin (numNodes S sentinel)), v ≠ rootNode S sentinel →
      (nodeLabel S sentinel v).length ≤ L →
      (∀ j (hj : j < (inRightEdges S sentinel v).length),
        let e := (inRightEdges S sentinel v)[j]'hj
        (cdawgSLP hno hpos).eval (xtailId S sentinel v j) =
          ((nodeLabel S sentinel v).drop
            ((nodeLabel S sentinel v).length - edgeMaxLen S sentinel e)).take
            (edgeMaxLen S sentinel e - minlen S sentinel v + 1)) ∧
      (cdawgSLP hno hpos).eval (xId S sentinel v) =
        (nodeLabel S sentinel v).take
          ((nodeLabel S sentinel v).length - minlen S sentinel v + 1) := by
  intro L
  induction L with
  | zero =>
    intro v hvr hle
    have hgt : 0 < (nodeLabel S sentinel v).length := by
      by_cases hvs : v = sinkNode S sentinel
      · subst hvs; rw [nodeLabel_sink]; simp
      · have hsp := minlen_spec hno hpos hvr hvs; omega
    omega
  | succ L ih =>
    intro v hvr hle
    set es := inRightEdges S sentinel v
    have hpart := inRightEdges_partition hno hpos hvr
    have hbounds : ∀ j (hj : j < es.length),
        minlen S sentinel v ≤ edgeMinLen S sentinel (es[j]'hj) ∧
        edgeMinLen S sentinel (es[j]'hj) ≤ edgeMaxLen S sentinel (es[j]'hj) ∧
        edgeMaxLen S sentinel (es[j]'hj) ≤ (nodeLabel S sentinel v).length := by
      intro j hj
      have he_in : es[j]'hj ∈ inRightEdges S sentinel v := List.getElem_mem hj
      have hsuf := inRightEdge_suffix hno he_in
      have hhi : edgeMaxLen S sentinel (es[j]'hj) ≤ (nodeLabel S sentinel v).length := by
        rw [edgeMaxLen_eq]; have := hsuf.length_le; simpa using this
      obtain ⟨hall, _⟩ := mem_inRightEdges_iff.mp he_in
      obtain ⟨u, hns, c, _, heq⟩ := mem_allRightEdges_iff.mp hall
      have hlo : edgeMinLen S sentinel (es[j]'hj) ≤ edgeMaxLen S sentinel (es[j]'hj) := by
        rw [edgeMinLen_eq, edgeMaxLen_eq, heq, mkRightEdge_src]
        by_cases hsr : u = rootNode S sentinel
        · rw [hsr, minlen_root, nodeLabel_root hno hpos]; simp
        · have := (minlen_spec hno hpos hsr hns).2.1; omega
      -- Monotonicity from `hpart.2.2.2` gives `minlen v ≤ edgeMinLen es[j]`
      have hmin_le : ∀ k (hk : k < es.length),
          minlen S sentinel v ≤ edgeMinLen S sentinel (es[k]'hk) := by
        intro k hk
        have hstep : ∀ d (hd : k + d < es.length),
            edgeMinLen S sentinel (es[k + d]'hd) ≤ edgeMinLen S sentinel (es[k]'hk) := by
          intro d
          induction d with
          | zero => intro _; exact le_refl _
          | succ d ihd =>
            intro hd
            have hprev := ihd (by omega)
            have hgap := hpart.2.2.2 (k + d) hd
            change edgeMinLen S sentinel (es[k + d]'(by omega)) =
              edgeMaxLen S sentinel (es[k + d + 1]'hd) + 1 at hgap
            have he_in' : es[k + d + 1]'hd ∈ inRightEdges S sentinel v := List.getElem_mem hd
            obtain ⟨hall', _⟩ := mem_inRightEdges_iff.mp he_in'
            obtain ⟨u', hns', c', _, heq'⟩ := mem_allRightEdges_iff.mp hall'
            have hlo' : edgeMinLen S sentinel (es[k + d + 1]'hd) ≤
                edgeMaxLen S sentinel (es[k + d + 1]'hd) := by
              rw [edgeMinLen_eq, edgeMaxLen_eq, heq', mkRightEdge_src]
              by_cases hsr : u' = rootNode S sentinel
              · rw [hsr, minlen_root, nodeLabel_root hno hpos]; simp
              · have := (minlen_spec hno hpos hsr hns').2.1; omega
            have hidx_kd : k + (d + 1) = k + d + 1 := by omega
            simp only [hidx_kd]
            omega
        have hlast := hstep (es.length - 1 - k) (by omega)
        have hidx : k + (es.length - 1 - k) = es.length - 1 := by omega
        simp only [hidx] at hlast
        have hl_eq := hpart.2.2.1
        change edgeMinLen S sentinel (es[es.length - 1]'(by omega)) = minlen S sentinel v at hl_eq
        omega
      exact ⟨hmin_le j hj, hlo, hhi⟩
    have hy_eval : ∀ j (hj : j < es.length),
        let e := es[j]'hj
        (cdawgSLP hno hpos).eval (yId S sentinel e) =
          ((nodeLabel S sentinel v).drop
            ((nodeLabel S sentinel v).length - edgeMaxLen S sentinel e)).take
            (edgeMaxLen S sentinel e - edgeMinLen S sentinel e + 1) := by
      intro j hj
      dsimp only
      set e := es[j]'hj
      have he_in : e ∈ inRightEdges S sentinel v := List.getElem_mem hj
      obtain ⟨he_all, hdst⟩ := mem_inRightEdges_iff.mp he_in
      have hsuf := inRightEdge_suffix hno he_in
      have hdrop : (nodeLabel S sentinel v).drop
          ((nodeLabel S sentinel v).length - edgeMaxLen S sentinel e) =
          nodeLabel S sentinel e.src ++ e.label := by
        have hlen : (nodeLabel S sentinel e.src ++ e.label).length = edgeMaxLen S sentinel e := by
          rw [edgeMaxLen_eq]; simp
        rw [← hlen]; exact suf_eq_of_isSuffix hsuf
      rw [hdrop]
      unfold yId
      by_cases hsr : e.src = rootNode S sentinel
      · rw [ite_eq_left hsr, cdawgSLP_eval_termNodeId hno hpos he_all]
        have hroot : nodeLabel S sentinel e.src = [] := by rw [hsr]; exact nodeLabel_root hno hpos
        have hm0 : minlen S sentinel e.src = 0 := by rw [hsr]; exact minlen_root S sentinel
        have hwidth : edgeMaxLen S sentinel e - edgeMinLen S sentinel e + 1 = 1 := by
          rw [edgeMaxLen_eq, edgeMinLen_eq, hroot, hm0]; simp
        rw [hroot, List.nil_append, hwidth]
        obtain ⟨u, _, c, _, heq⟩ := mem_allRightEdges_iff.mp he_all
        have hlp : 0 < e.label.length := by rw [heq]; exact mkRightEdge_label_pos hno u c
        rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem hlp]; rfl
      · rw [ite_eq_right hsr]
        have hlt := (edge_src_lt_dst hno hpos he_all).2
        rw [hdst] at hlt
        have hrec := (ih e.src hsr (by omega)).2
        rw [hrec]
        have hsrc_ns : e.src ≠ sinkNode S sentinel := by
          obtain ⟨u, hns, _, _, heq⟩ := mem_allRightEdges_iff.mp he_all
          rw [heq, mkRightEdge_src]; exact hns
        have hms := minlen_spec hno hpos hsr hsrc_ns
        have hwidth : edgeMaxLen S sentinel e - edgeMinLen S sentinel e + 1 =
            (nodeLabel S sentinel e.src).length - minlen S sentinel e.src + 1 := by
          rw [edgeMaxLen_eq, edgeMinLen_eq]; omega
        rw [hwidth, List.take_append_of_le_length (by omega)]
    have hxtail : ∀ d (hd : d < es.length),
        let j := es.length - 1 - d
        let e := es[j]'(by omega)
        (cdawgSLP hno hpos).eval (xtailId S sentinel v j) =
          ((nodeLabel S sentinel v).drop
            ((nodeLabel S sentinel v).length - edgeMaxLen S sentinel e)).take
            (edgeMaxLen S sentinel e - minlen S sentinel v + 1) := by
      intro d
      induction d with
      | zero =>
        intro hd
        dsimp only
        set j := es.length - 1 - 0
        have hj : j < es.length := by omega
        have hlast : ¬ j + 1 < es.length := by omega
        unfold xtailId; rw [dite_eq_left hj, ite_eq_right hlast]
        have heq_min : edgeMinLen S sentinel (es[j]'hj) = minlen S sentinel v := by
          have := hpart.2.2.1
          have hj_eq : j = es.length - 1 := by omega
          simpa [es, hj_eq] using this
        rw [← heq_min]; exact hy_eval j hj
      | succ d ihd =>
        intro hd
        dsimp only
        set j := es.length - 1 - (d + 1)
        have hj1 : j + 1 < es.length := by omega
        have hj : j < es.length := by omega
        unfold xtailId; rw [dite_eq_left hj, ite_eq_left hj1]
        have hslot := grammarRank_xtailSlotId hno hj1
        have he_all : (es[j]'hj) ∈ allRightEdges S sentinel :=
          (mem_inRightEdges_iff.mp (List.getElem_mem hj)).1
        have hv_slot := xtailSlotId_val he_all
        have hdep_ge2 : 2 ≤ (cdawgSLP hno hpos).leftTree.depth
            (xtailSlotId S sentinel (es[j]'hj)) := by
          have hdp := grammarDepth_parent hno hpos (xtailSlotId S sentinel (es[j]'hj)) (by omega)
          have hp_eq : (grammarChildren S sentinel (xtailSlotId S sentinel (es[j]'hj))).1 =
              yId S sentinel (es[j]'hj) := by rw [hslot.2]
          have hy_nz := (yId_ne_zero_and_rank hno hpos he_all).1
          have hdp2 := grammarDepth_parent hno hpos (yId S sentinel (es[j]'hj)) hy_nz
          change grammarDepth S sentinel (xtailSlotId S sentinel (es[j]'hj)) ≥ 2
          rw [← hdp, hp_eq, ← hdp2]; omega
        rw [(cdawgSLP hno hpos).eval_bin hdep_ge2]
        change (cdawgSLP hno hpos).eval
            (grammarChildren S sentinel (xtailSlotId S sentinel (es[j]'hj))).1 ++
          (cdawgSLP hno hpos).eval
            (grammarChildren S sentinel (xtailSlotId S sentinel (es[j]'hj))).2 = _
        rw [hslot.2]; dsimp only
        rw [hy_eval j hj]
        have hnext_eq : j + 1 = es.length - 1 - d := by omega
        have hrec := ihd (by omega)
        simp only [← hnext_eq] at hrec
        rw [hrec]
        have hb0 := hbounds j hj
        have hb1 := hbounds (j + 1) hj1
        have hgap := hpart.2.2.2 j hj1
        change edgeMinLen S sentinel (es[j]'hj) =
          edgeMaxLen S sentinel (es[j + 1]'hj1) + 1 at hgap
        set nL := (nodeLabel S sentinel v).length
        have ha : nL - edgeMaxLen S sentinel (es[j]'hj) ≤
            nL - edgeMaxLen S sentinel (es[j + 1]'hj1) := by omega
        have hb : nL - edgeMaxLen S sentinel (es[j + 1]'hj1) ≤
            nL - minlen S sentinel v + 1 := by omega
        have h1 : edgeMaxLen S sentinel (es[j]'hj) - edgeMinLen S sentinel (es[j]'hj) + 1 =
            (nL - edgeMaxLen S sentinel (es[j + 1]'hj1)) -
              (nL - edgeMaxLen S sentinel (es[j]'hj)) := by omega
        have h2 : edgeMaxLen S sentinel (es[j + 1]'hj1) - minlen S sentinel v + 1 =
            (nL - minlen S sentinel v + 1) -
              (nL - edgeMaxLen S sentinel (es[j + 1]'hj1)) := by omega
        have h3 : edgeMaxLen S sentinel (es[j]'hj) - minlen S sentinel v + 1 =
            (nL - minlen S sentinel v + 1) -
              (nL - edgeMaxLen S sentinel (es[j]'hj)) := by omega
        rw [h1, h2, h3]
        exact drop_take_append ha hb
    have hxt_all : ∀ j (hj : j < es.length),
        (cdawgSLP hno hpos).eval (xtailId S sentinel v j) =
          ((nodeLabel S sentinel v).drop
            ((nodeLabel S sentinel v).length - edgeMaxLen S sentinel (es[j]'hj))).take
            (edgeMaxLen S sentinel (es[j]'hj) - minlen S sentinel v + 1) := by
      intro j hj
      have hrec := hxtail (es.length - 1 - j) (by omega)
      have hj_eq : es.length - 1 - (es.length - 1 - j) = j := by omega
      simpa [hj_eq] using hrec
    refine ⟨hxt_all, ?_⟩
    have hx_eq : xId S sentinel v = xtailId S sentinel v 0 := by
      rw [xId_unfold hno hpos v]
      unfold xtailId
      cases hes : inRightEdges S sentinel v with
      | nil =>
        have hpos_es := hpart.1
        rw [hes] at hpos_es; simp at hpos_es
      | cons e rest =>
        cases rest with
        | nil => simp [yId]
        | cons e₂ rest' => simp
    rw [hx_eq, hxt_all 0 hpart.1]
    have hmax0 : edgeMaxLen S sentinel (es[0]'hpart.1) = (nodeLabel S sentinel v).length :=
      hpart.2.1
    rw [hmax0, Nat.sub_self, List.drop_zero]

theorem cdawgSLP_eval_xId {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (hpos : 0 < S.length)
    {v : Fin (numNodes S sentinel)} (hvr : v ≠ rootNode S sentinel) :
    (cdawgSLP hno hpos).eval (xId S sentinel v) =
      (nodeLabel S sentinel v).take
        ((nodeLabel S sentinel v).length - minlen S sentinel v + 1) :=
  (eval_xId_and_xtailId hno hpos _ v hvr (le_refl _)).2

theorem cdawgSLP_eval_xtailId {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) {v : Fin (numNodes S sentinel)} (hvr : v ≠ rootNode S sentinel)
    {j : ℕ} (hj : j < (inRightEdges S sentinel v).length) :
    let e := (inRightEdges S sentinel v)[j]'hj
    (cdawgSLP hno hpos).eval (xtailId S sentinel v j) =
      ((nodeLabel S sentinel v).drop
        ((nodeLabel S sentinel v).length - edgeMaxLen S sentinel e)).take
        (edgeMaxLen S sentinel e - minlen S sentinel v + 1) :=
  (eval_xId_and_xtailId hno hpos _ v hvr (le_refl _)).1 j hj

private theorem cdawgSLP_eval_lId_aux {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) :
    ∀ L (v : Fin (numNodes S sentinel)), (nodeLabel S sentinel v).length ≤ L →
      (cdawgSLP hno hpos).eval (lId S sentinel v) = nodeLabel S sentinel v := by
  intro L
  induction L with
  | zero =>
    intro v hle
    by_cases hvr : v = rootNode S sentinel
    · subst hvr; unfold lId; simp only [↓reduceIte, nodeLabel_root hno hpos]
      exact (cdawgSLP hno hpos).eval_root
    · have hgt : 0 < (nodeLabel S sentinel v).length := by
        by_cases hvs : v = sinkNode S sentinel
        · subst hvs; rw [nodeLabel_sink]; simp
        · have hsp := minlen_spec hno hpos hvr hvs; omega
      omega
  | succ L ih =>
    intro v hle
    by_cases hvr : v = rootNode S sentinel
    · subst hvr; unfold lId; simp only [↓reduceIte, nodeLabel_root hno hpos]
      exact (cdawgSLP hno hpos).eval_root
    · unfold lId; rw [ite_eq_right hvr]
      have hsl_sp := slink_spec hno hpos hvr
      by_cases hsl : slink S sentinel v = rootNode S sentinel
      · rw [ite_eq_left hsl, cdawgSLP_eval_xId hno hpos hvr]
        have hml1 : minlen S sentinel v = 1 := by
          have h1 := hsl_sp.2.2.1; rw [hsl, nodeLabel_root hno hpos] at h1
          have hge1 : 1 ≤ minlen S sentinel v := by
            by_cases hvs : v = sinkNode S sentinel
            · subst hvs; rw [minlen_sink hno hpos]
            · exact (minlen_spec hno hpos hvr hvs).1
          simp at h1; omega
        rw [hml1]
        have hpos_v : 1 ≤ (nodeLabel S sentinel v).length := by
          by_cases hvs : v = sinkNode S sentinel
          · subst hvs; rw [nodeLabel_sink]; simp
          · have hsp := minlen_spec hno hpos hvr hvs; omega
        have : (nodeLabel S sentinel v).length - 1 + 1 = (nodeLabel S sentinel v).length := by omega
        rw [this, List.take_length]
      · rw [ite_eq_right hsl]
        have hslot := grammarRank_lSlotId hvr hsl
        have hv : (lSlotId S sentinel v).val = 1 + 2 * eRight S sentinel + v.val := rfl
        have hdep_ge2 : 2 ≤ (cdawgSLP hno hpos).leftTree.depth (lSlotId S sentinel v) := by
          have hdp := grammarDepth_parent hno hpos (lSlotId S sentinel v) (by omega)
          have hp_eq :
              (grammarChildren S sentinel (lSlotId S sentinel v)).1 = xId S sentinel v := by
            rw [hslot.2]
          have hx_nz := (xId_ne_zero_and_rank hno hpos _ v hvr (le_refl _)).1
          have hdp2 := grammarDepth_parent hno hpos (xId S sentinel v) hx_nz
          change grammarDepth S sentinel (lSlotId S sentinel v) ≥ 2
          rw [← hdp, hp_eq, ← hdp2]; omega
        rw [(cdawgSLP hno hpos).eval_bin hdep_ge2]
        change (cdawgSLP hno hpos).eval (grammarChildren S sentinel (lSlotId S sentinel v)).1 ++
          (cdawgSLP hno hpos).eval (grammarChildren S sentinel (lSlotId S sentinel v)).2 = _
        rw [hslot.2]; dsimp only
        rw [cdawgSLP_eval_xId hno hpos hvr, ih (slink S sentinel v) (by omega), hsl_sp.2.1]
        have hmin_le : minlen S sentinel v ≤ (nodeLabel S sentinel v).length := by
          by_cases hvs : v = sinkNode S sentinel
          · subst hvs; rw [minlen_sink hno hpos, nodeLabel_sink]; simp
          · exact (minlen_spec hno hpos hvr hvs).2.1
        have hmin_pos : 1 ≤ minlen S sentinel v := by
          by_cases hvs : v = sinkNode S sentinel
          · subst hvs; rw [minlen_sink hno hpos]
          · exact (minlen_spec hno hpos hvr hvs).1
        rw [suf_eq_drop]
        have heq_idx : (nodeLabel S sentinel v).length - (minlen S sentinel v - 1) =
            (nodeLabel S sentinel v).length - minlen S sentinel v + 1 := by omega
        rw [heq_idx, List.take_append_drop]

/-- Every node `v` has `eval (lId v) = ℓ(v)`. -/
theorem cdawgSLP_eval_lId {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (hpos : 0 < S.length)
    (v : Fin (numNodes S sentinel)) :
    (cdawgSLP hno hpos).eval (lId S sentinel v) = nodeLabel S sentinel v :=
  cdawgSLP_eval_lId_aux hno hpos _ v (le_refl _)

/-- Every terminal character stored in `cdawgSLP` is `0`, a symbol of `S`, or `sentinel`. -/
theorem cdawgSLP_charOf_mem_or_zero {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) (A : Fin (grammarSize S sentinel)) :
    (cdawgSLP hno hpos).charOf A = 0 ∨
      (cdawgSLP hno hpos).charOf A ∈ S ∨ (cdawgSLP hno hpos).charOf A = sentinel := by
  change grammarChar S sentinel A = 0 ∨ grammarChar S sentinel A ∈ S ∨
    grammarChar S sentinel A = sentinel
  unfold grammarChar
  split_ifs with h1
  · have hlt : A.val - 1 < (allRightEdges S sentinel).length := by rw [allRightEdges_length]; omega
    set e := (allRightEdges S sentinel)[A.val - 1]'hlt
    have he_all : e ∈ allRightEdges S sentinel := List.getElem_mem hlt
    obtain ⟨u, hns, c, hc, heq⟩ := mem_allRightEdges_iff.mp he_all
    have hsp := mkRightEdge_spec hno hns hc
    rw [heq]
    have hlp := mkRightEdge_label_pos hno u c
    have hhd : ∀ l : List ℕ, (match l with | a :: _ => a | [] => 0) = l.headD 0 :=
      fun l => by cases l <;> rfl
    rw [hhd, List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hlp]
    dsimp only [Option.getD_some]
    rw [hsp.2.2.1]
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    rw [rightExtChar_eq_dite]
    split_ifs with hlti
    · exact Or.inr (Or.inl (List.getElem_mem hlti))
    · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl

end BinarySLP

end Papers.arxiv_2606_31030.CDAWGGrammar
