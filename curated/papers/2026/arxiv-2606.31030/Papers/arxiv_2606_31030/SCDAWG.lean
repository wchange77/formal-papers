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

public import Papers.arxiv_2606_31030.Strings
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# The Symmetric Compact Directed Acyclic Word Graph (`SCDAWG`)

This module constructs the Symmetric CDAWG (`SCDAWG`, Sections 2–3 of `arXiv:2606.31030`) on top
of the maximal substring definitions in `Strings.lean`, proves `eLeft = eRight(S^rev)` so that
`ē_T = e_T + e_{T^rev}`, proves right/left out-degree `≥ 2` on every non-sink node, establishes
full edge specifications, and concretely verifies Example 1 (`main.tex:423-427`).
-/

public section

namespace Papers.arxiv_2606_31030.Strings

open Finset

/-! ## Section 3: The Symmetric CDAWG (`SCDAWG`) -/

section SCDAWGDef

/-- A directed right-edge of the SCDAWG (an edge of `CDAWG(T)`). -/
@[ext] structure RightEdge (numNodes : ℕ) where
  /-- Source SCDAWG vertex. -/
  src : Fin numNodes
  /-- Destination SCDAWG vertex. -/
  dst : Fin numNodes
  /-- Non-empty string label appended on the right. -/
  label : List ℕ
  /-- A 0-indexed start position in `S` where `ℓ(src) ++ label` occurs (unique if `dst = sink`). -/
  occPos : ℕ
  deriving DecidableEq

/-- A directed left-edge of the SCDAWG (an edge of `CDAWG(T^rev)`). -/
@[ext] structure LeftEdge (numNodes : ℕ) where
  /-- Source SCDAWG vertex. -/
  src : Fin numNodes
  /-- Destination SCDAWG vertex. -/
  dst : Fin numNodes
  /-- Non-empty string label prepended on the left. -/
  label : List ℕ
  /-- A 0-indexed start position in `S` where `ℓ(src)` occurs after `label`
  (unique if `dst = sink`). -/
  occPos : ℕ
  deriving DecidableEq

/-- Computable ordered list of all maximal substrings of `S` (the internal/non-sink nodes of
`SCDAWG`), with `[]` placed first at index `0` whenever `[]` is maximal. -/
def maximalList (S : List ℕ) (sentinel : ℕ) : List (List ℕ) :=
  let raw := (((List.range (S.length + 1)).flatMap fun i =>
    (List.range (S.length + 1)).map fun l => sub S i l).dedup).filter
    (fun w => decide (IsMaximal S sentinel w))
  if [] ∈ raw then [] :: raw.erase [] else raw

private theorem mem_maximalRaw_iff (S : List ℕ) (sentinel : ℕ) (w : List ℕ) :
    w ∈ (((List.range (S.length + 1)).flatMap fun i =>
      (List.range (S.length + 1)).map fun l => sub S i l).dedup).filter
      (fun w => decide (IsMaximal S sentinel w)) ↔ IsMaximal S sentinel w := by
  simp only [List.mem_filter, List.mem_dedup, List.mem_flatMap, List.mem_range, List.mem_map,
    decide_eq_true_eq, and_iff_right_iff_imp]
  intro hm
  have hmem : w ∈ allSubstrings S := (Finset.mem_filter.mp (mem_maximalFinset.mpr hm)).1
  obtain ⟨⟨i, l⟩, hp, hsub⟩ := Finset.mem_image.mp hmem
  have ⟨hi, hl⟩ := Finset.mem_product.mp hp
  exact ⟨i, Finset.mem_range.mp hi, l, Finset.mem_range.mp hl, hsub⟩

theorem maximalList_nodup (S : List ℕ) (sentinel : ℕ) : (maximalList S sentinel).Nodup := by
  unfold maximalList; dsimp only
  set raw := (((List.range (S.length + 1)).flatMap fun i =>
    (List.range (S.length + 1)).map fun l => sub S i l).dedup).filter
    (fun w => decide (IsMaximal S sentinel w))
  have hnd : raw.Nodup := (List.nodup_dedup _).filter _
  by_cases h : [] ∈ raw
  · rw [ite_eq_left h, List.nodup_cons]
    exact ⟨hnd.not_mem_erase, hnd.erase []⟩
  · rw [ite_eq_right h]; exact hnd

theorem mem_maximalList_iff (S : List ℕ) (sentinel : ℕ) (w : List ℕ) :
    w ∈ maximalList S sentinel ↔ IsMaximal S sentinel w := by
  unfold maximalList; dsimp only
  set raw := (((List.range (S.length + 1)).flatMap fun i =>
    (List.range (S.length + 1)).map fun l => sub S i l).dedup).filter
    (fun w => decide (IsMaximal S sentinel w))
  have hnd : raw.Nodup := (List.nodup_dedup _).filter _
  by_cases h : [] ∈ raw
  · rw [ite_eq_left h]; simp only [List.mem_cons, hnd.mem_erase_iff]
    constructor
    · rintro (rfl | ⟨_, hw⟩)
      · exact (mem_maximalRaw_iff S sentinel []).mp h
      · exact (mem_maximalRaw_iff S sentinel w).mp hw
    · intro hw
      by_cases hw0 : w = []
      · exact Or.inl hw0
      · exact Or.inr ⟨hw0, (mem_maximalRaw_iff S sentinel w).mpr hw⟩
  · rw [ite_eq_right h]; exact mem_maximalRaw_iff S sentinel w

theorem maximalList_head_nil {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) :
    0 < (maximalList S sentinel).length ∧
      (maximalList S sentinel)[0]'(by
        have hm := (mem_maximalRaw_iff S sentinel []).mpr (isMaximal_nil hno hpos)
        unfold maximalList; simp [hm]) = [] := by
  have hm := (mem_maximalRaw_iff S sentinel []).mpr (isMaximal_nil hno hpos)
  unfold maximalList; simp [hm]

/-- Number of internal (non-sink) nodes of `SCDAWG(S)`. -/
@[expose] def numIntNodes (S : List ℕ) (sentinel : ℕ) : ℕ := (maximalList S sentinel).length

/-- Total number of nodes of `SCDAWG(S)` (internal nodes `0..numInt-1` plus `sink = numInt`). -/
@[expose] def numNodes (S : List ℕ) (sentinel : ℕ) : ℕ := numIntNodes S sentinel + 1

/-- Root vertex (`0`, representing `ε`) of `SCDAWG(S)`. -/
@[expose] def rootNode (S : List ℕ) (sentinel : ℕ) : Fin (numNodes S sentinel) :=
  ⟨0, by unfold numNodes; omega⟩

/-- Sink vertex (`numIntNodes S sentinel`) of `SCDAWG(S)`. -/
@[expose] def sinkNode (S : List ℕ) (sentinel : ℕ) : Fin (numNodes S sentinel) :=
  ⟨numIntNodes S sentinel, by unfold numNodes; omega⟩

/-- String label `ℓ(v)` of an SCDAWG node `v` (`S ++ [sentinel]` for `sink`, or the maximal
substring for non-sink `v`). -/
def nodeLabel (S : List ℕ) (sentinel : ℕ) (v : Fin (numNodes S sentinel)) : List ℕ :=
  if h : v.val < numIntNodes S sentinel then (maximalList S sentinel)[v.val]'h
  else S ++ [sentinel]

theorem rootNode_ne_sinkNode {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) : rootNode S sentinel ≠ sinkNode S sentinel := by
  have h1 := (maximalList_head_nil hno hpos).1
  intro h; have hv := congrArg Fin.val h
  unfold rootNode sinkNode numIntNodes at hv
  dsimp only at hv; omega

theorem nodeLabel_root {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (hpos : 0 < S.length) :
    nodeLabel S sentinel (rootNode S sentinel) = [] := by
  have ⟨hlt, h0⟩ := maximalList_head_nil hno hpos
  unfold nodeLabel rootNode numIntNodes
  rw [dite_eq_left hlt]; exact h0

theorem nodeLabel_sink (S : List ℕ) (sentinel : ℕ) :
    nodeLabel S sentinel (sinkNode S sentinel) = S ++ [sentinel] := by
  unfold nodeLabel sinkNode; simp

theorem nodeLabel_isMaximal {S : List ℕ} {sentinel : ℕ} {v : Fin (numNodes S sentinel)}
    (hne : v ≠ sinkNode S sentinel) : IsMaximal S sentinel (nodeLabel S sentinel v) := by
  have hlt : v.val < numIntNodes S sentinel := by
    have hv := v.isLt; unfold numNodes at hv
    have : v.val ≠ numIntNodes S sentinel := fun h => hne (Fin.ext h)
    omega
  unfold nodeLabel; rw [dite_eq_left hlt]
  exact (mem_maximalList_iff S sentinel _).mp (List.getElem_mem hlt)

theorem nodeLabel_injective_nonSink {S : List ℕ} {sentinel : ℕ}
    {u v : Fin (numNodes S sentinel)} (hu : u ≠ sinkNode S sentinel)
    (hv : v ≠ sinkNode S sentinel) (heq : nodeLabel S sentinel u = nodeLabel S sentinel v) :
    u = v := by
  have hu' : u.val < numIntNodes S sentinel := by
    have := u.isLt; unfold numNodes at this
    have : u.val ≠ numIntNodes S sentinel := fun h => hu (Fin.ext h); omega
  have hv' : v.val < numIntNodes S sentinel := by
    have := v.isLt; unfold numNodes at this
    have : v.val ≠ numIntNodes S sentinel := fun h => hv (Fin.ext h); omega
  unfold nodeLabel at heq
  rw [dite_eq_left hu', dite_eq_left hv'] at heq
  have hinj := List.nodup_iff_injective_getElem.mp (maximalList_nodup S sentinel)
  have hfin : (⟨u.val, hu'⟩ : Fin (maximalList S sentinel).length) = ⟨v.val, hv'⟩ := hinj heq
  exact Fin.ext (congrArg (fun x : Fin (maximalList S sentinel).length => x.val) hfin)

/-- Lookup the non-sink node index for a maximal substring `w`. -/
def nodeOfMaximal (S : List ℕ) (sentinel : ℕ) (w : List ℕ) : Fin (numNodes S sentinel) :=
  let idx := (maximalList S sentinel).idxOf w
  if h : idx < numIntNodes S sentinel then ⟨idx, by unfold numNodes; omega⟩
  else sinkNode S sentinel

theorem nodeOfMaximal_ne_sink {S : List ℕ} {sentinel : ℕ} {w : List ℕ}
    (hw : IsMaximal S sentinel w) : nodeOfMaximal S sentinel w ≠ sinkNode S sentinel := by
  have hmem : w ∈ maximalList S sentinel := (mem_maximalList_iff S sentinel w).mpr hw
  have hlt : (maximalList S sentinel).idxOf w < numIntNodes S sentinel :=
    List.idxOf_lt_length_iff.mpr hmem
  unfold nodeOfMaximal sinkNode
  rw [dite_eq_left hlt]; intro h
  have := congrArg Fin.val h; dsimp at this; omega

theorem nodeLabel_nodeOfMaximal {S : List ℕ} {sentinel : ℕ} {w : List ℕ}
    (hw : IsMaximal S sentinel w) :
    nodeLabel S sentinel (nodeOfMaximal S sentinel w) = w := by
  have hmem : w ∈ maximalList S sentinel := (mem_maximalList_iff S sentinel w).mpr hw
  have hlt : (maximalList S sentinel).idxOf w < numIntNodes S sentinel :=
    List.idxOf_lt_length_iff.mpr hmem
  unfold nodeLabel nodeOfMaximal
  rw [dite_eq_left hlt]; dsimp only; rw [dite_eq_left hlt]
  exact List.getElem_idxOf hlt

theorem nodeOfMaximal_nodeLabel {S : List ℕ} {sentinel : ℕ} {v : Fin (numNodes S sentinel)}
    (hne : v ≠ sinkNode S sentinel) :
    nodeOfMaximal S sentinel (nodeLabel S sentinel v) = v := by
  have hm := nodeLabel_isMaximal hne
  exact nodeLabel_injective_nonSink (nodeOfMaximal_ne_sink hm) hne (nodeLabel_nodeOfMaximal hm)

/-- Canonical occurrence position `v.occ` stored at a non-sink node `v` (minimum start position
in `occursPos S (ℓ(v))`). -/
def nodeOcc (S : List ℕ) (sentinel : ℕ) (v : Fin (numNodes S sentinel)) : ℕ :=
  match (occursPos S (nodeLabel S sentinel v)).sort (· ≤ ·) with
  | p :: _ => p
  | [] => 0

theorem nodeOcc_mem_occursPos {S : List ℕ} {sentinel : ℕ} {v : Fin (numNodes S sentinel)}
    (hne : v ≠ sinkNode S sentinel) :
    nodeOcc S sentinel v ∈ occursPos S (nodeLabel S sentinel v) := by
  have hpos : 0 < (occursPos S (nodeLabel S sentinel v)).card := by
    have := card_occursPos_ge_two_of_rightMax (nodeLabel_isMaximal hne).1; omega
  have hlen : 0 < ((occursPos S (nodeLabel S sentinel v)).sort (· ≤ ·)).length := by
    simpa using hpos
  unfold nodeOcc
  match hs : (occursPos S (nodeLabel S sentinel v)).sort (· ≤ ·) with
  | [] => simp [hs] at hlen
  | p :: _ => exact (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; simp)

/-- Construct the outgoing right-edge from non-sink node `u` for right-extension symbol `c`. -/
def mkRightEdge (S : List ℕ) (sentinel : ℕ) (u : Fin (numNodes S sentinel)) (c : ℕ) :
    RightEdge (numNodes S sentinel) :=
  let w := nodeLabel S sentinel u
  let extPos := (occursPos S w).filter (fun i => rightExtChar S sentinel (i + w.length) = c)
  let p := match extPos.sort (· ≤ ·) with | a :: _ => a | [] => 0
  if c = sentinel ∨ (occursPos S (w ++ [c])).card < 2 then
    { src := u
      dst := sinkNode S sentinel
      label := S.drop (p + w.length) ++ [sentinel]
      occPos := p }
  else
    let wR := rightClosure S sentinel (w ++ [c])
    let wM := leftClosure S sentinel wR
    { src := u
      dst := nodeOfMaximal S sentinel wM
      label := wR.drop w.length
      occPos := p }

/-- Sorted outgoing right-edges leaving node `u` (empty for `u = sink`, sorted by first symbol). -/
def rightEdgesFrom (S : List ℕ) (sentinel : ℕ) (u : Fin (numNodes S sentinel)) :
    List (RightEdge (numNodes S sentinel)) :=
  if u = sinkNode S sentinel then []
  else ((rightExts S sentinel (nodeLabel S sentinel u)).sort (· ≤ ·)).map
    (mkRightEdge S sentinel u)

/-- Construct the outgoing left-edge from non-sink node `v` for left-extension symbol `c`. -/
def mkLeftEdge (S : List ℕ) (sentinel : ℕ) (v : Fin (numNodes S sentinel)) (c : ℕ) :
    LeftEdge (numNodes S sentinel) :=
  let w := nodeLabel S sentinel v
  let extPos := (occursPos S w).filter (fun i => leftExtChar S sentinel i = c)
  let p := match extPos.sort (· ≤ ·) with | a :: _ => a | [] => 0
  if c = sentinel ∨ (occursPos S (c :: w)).card < 2 then
    { src := v
      dst := sinkNode S sentinel
      label := sentinel :: S.take p
      occPos := p }
  else
    let wL := leftClosure S sentinel (c :: w)
    let wM := rightClosure S sentinel wL
    { src := v
      dst := nodeOfMaximal S sentinel wM
      label := wL.take (wL.length - w.length)
      occPos := p }

/-- Sorted outgoing left-edges leaving node `v` (empty for `v = sink`, sorted by last symbol). -/
def leftEdgesFrom (S : List ℕ) (sentinel : ℕ) (v : Fin (numNodes S sentinel)) :
    List (LeftEdge (numNodes S sentinel)) :=
  if v = sinkNode S sentinel then []
  else ((leftExts S sentinel (nodeLabel S sentinel v)).sort (· ≤ ·)).map
    (mkLeftEdge S sentinel v)

/-- All right-edges `E_R = E^T_CDAWG` of `SCDAWG(S)`. -/
def allRightEdges (S : List ℕ) (sentinel : ℕ) : List (RightEdge (numNodes S sentinel)) :=
  (List.finRange (numNodes S sentinel)).flatMap (rightEdgesFrom S sentinel)

/-- All left-edges `E_L = E^{T^rev}_CDAWG` of `SCDAWG(S)`. -/
def allLeftEdges (S : List ℕ) (sentinel : ℕ) : List (LeftEdge (numNodes S sentinel)) :=
  (List.finRange (numNodes S sentinel)).flatMap (leftEdgesFrom S sentinel)

/-- Size `e_T = |E^T_CDAWG|` of the right CDAWG. -/
@[expose] def eRight (S : List ℕ) (sentinel : ℕ) : ℕ := (allRightEdges S sentinel).length

theorem allRightEdges_length (S : List ℕ) (sentinel : ℕ) :
    (allRightEdges S sentinel).length = eRight S sentinel := rfl

/-- Size `e_{T^rev} = |E^{T^rev}_CDAWG|` of the left (reverse) CDAWG. -/
@[expose] def eLeft (S : List ℕ) (sentinel : ℕ) : ℕ := (allLeftEdges S sentinel).length

/-- Total size `ē_T = e_T + e_{T^rev}` of the Symmetric CDAWG (`main.tex:343`). -/
@[expose] def eBar (S : List ℕ) (sentinel : ℕ) : ℕ := eRight S sentinel + eLeft S sentinel

theorem eBar_eq (S : List ℕ) (sentinel : ℕ) :
    eBar S sentinel = eRight S sentinel + eLeft S sentinel := rfl

theorem eRight_le_eBar (S : List ℕ) (sentinel : ℕ) : eRight S sentinel ≤ eBar S sentinel := by
  unfold eBar; omega

/-! ### Structural properties of SCDAWG edges -/

theorem rightEdgesFrom_length {S : List ℕ} {sentinel : ℕ} {u : Fin (numNodes S sentinel)}
    (hu : u ≠ sinkNode S sentinel) :
    (rightEdgesFrom S sentinel u).length =
      (rightExts S sentinel (nodeLabel S sentinel u)).card := by
  unfold rightEdgesFrom; simp [hu]

theorem leftEdgesFrom_length {S : List ℕ} {sentinel : ℕ} {v : Fin (numNodes S sentinel)}
    (hv : v ≠ sinkNode S sentinel) :
    (leftEdgesFrom S sentinel v).length =
      (leftExts S sentinel (nodeLabel S sentinel v)).card := by
  unfold leftEdgesFrom; simp [hv]

/-- Every non-sink SCDAWG node has right out-degree at least `2`. -/
theorem outDegRight_ge_two {S : List ℕ} {sentinel : ℕ} {u : Fin (numNodes S sentinel)}
    (hu : u ≠ sinkNode S sentinel) : 2 ≤ (rightEdgesFrom S sentinel u).length := by
  rw [rightEdgesFrom_length hu]; exact (nodeLabel_isMaximal hu).1

/-- Every non-sink SCDAWG node has left out-degree at least `2`. -/
theorem outDegLeft_ge_two {S : List ℕ} {sentinel : ℕ} {v : Fin (numNodes S sentinel)}
    (hv : v ≠ sinkNode S sentinel) : 2 ≤ (leftEdgesFrom S sentinel v).length := by
  rw [leftEdgesFrom_length hv]; exact (nodeLabel_isMaximal hv).2

theorem eRight_eq_sum (S : List ℕ) (sentinel : ℕ) :
    eRight S sentinel = ∑ u : Fin (numNodes S sentinel), (rightEdgesFrom S sentinel u).length := by
  unfold eRight allRightEdges
  rw [List.length_flatMap, ← Fin.sum_univ_def]

theorem eLeft_eq_sum (S : List ℕ) (sentinel : ℕ) :
    eLeft S sentinel = ∑ v : Fin (numNodes S sentinel), (leftEdgesFrom S sentinel v).length := by
  unfold eLeft allLeftEdges
  rw [List.length_flatMap, ← Fin.sum_univ_def]

theorem eRight_eq_sum_maximal (S : List ℕ) (sentinel : ℕ) :
    eRight S sentinel = ∑ w ∈ maximalFinset S sentinel, (rightExts S sentinel w).card := by
  rw [eRight_eq_sum]
  have hsplit : ∑ u : Fin (numNodes S sentinel), (rightEdgesFrom S sentinel u).length =
      ∑ u ∈ Finset.univ.filter (· ≠ sinkNode S sentinel),
        (rightExts S sentinel (nodeLabel S sentinel u)).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ sinkNode S sentinel)]
    have hzero : ∑ u ∈ Finset.univ.filter (fun x => ¬ x ≠ sinkNode S sentinel),
        (rightEdgesFrom S sentinel u).length = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have heq : u = sinkNode S sentinel := by
        simpa [Finset.mem_filter] using hu
      simp [rightEdgesFrom, heq]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun u hu => ?_
    exact rightEdgesFrom_length (Finset.mem_filter.mp hu).2
  rw [hsplit]
  refine Finset.sum_bij (fun u _ => nodeLabel S sentinel u) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu; exact mem_maximalFinset.mpr (nodeLabel_isMaximal (Finset.mem_filter.mp hu).2)
  · intro u₁ hu₁ u₂ hu₂ heq
    exact nodeLabel_injective_nonSink (Finset.mem_filter.mp hu₁).2
      (Finset.mem_filter.mp hu₂).2 heq
  · intro w hw
    have hm := mem_maximalFinset.mp hw
    exact ⟨nodeOfMaximal S sentinel w,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, nodeOfMaximal_ne_sink hm⟩,
      nodeLabel_nodeOfMaximal hm⟩

theorem eLeft_eq_sum_maximal (S : List ℕ) (sentinel : ℕ) :
    eLeft S sentinel = ∑ w ∈ maximalFinset S sentinel, (leftExts S sentinel w).card := by
  rw [eLeft_eq_sum]
  have hsplit : ∑ v : Fin (numNodes S sentinel), (leftEdgesFrom S sentinel v).length =
      ∑ v ∈ Finset.univ.filter (· ≠ sinkNode S sentinel),
        (leftExts S sentinel (nodeLabel S sentinel v)).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ sinkNode S sentinel)]
    have hzero : ∑ v ∈ Finset.univ.filter (fun x => ¬ x ≠ sinkNode S sentinel),
        (leftEdgesFrom S sentinel v).length = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have heq : v = sinkNode S sentinel := by
        simpa [Finset.mem_filter] using hv
      simp [leftEdgesFrom, heq]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun v hv => ?_
    exact leftEdgesFrom_length (Finset.mem_filter.mp hv).2
  rw [hsplit]
  refine Finset.sum_bij (fun v _ => nodeLabel S sentinel v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv; exact mem_maximalFinset.mpr (nodeLabel_isMaximal (Finset.mem_filter.mp hv).2)
  · intro v₁ hv₁ v₂ hv₂ heq
    exact nodeLabel_injective_nonSink (Finset.mem_filter.mp hv₁).2
      (Finset.mem_filter.mp hv₂).2 heq
  · intro w hw
    have hm := mem_maximalFinset.mp hw
    exact ⟨nodeOfMaximal S sentinel w,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, nodeOfMaximal_ne_sink hm⟩,
      nodeLabel_nodeOfMaximal hm⟩

/-- The number of left-edges of `SCDAWG(S)` equals `e_{S^rev}`, confirming
`ē_T = e_T + e_{T^rev}` (`main.tex:343`). -/
theorem eLeft_eq_eRight_reverse (S : List ℕ) (sentinel : ℕ) :
    eLeft S sentinel = eRight S.reverse sentinel := by
  rw [eLeft_eq_sum_maximal, eRight_eq_sum_maximal]
  refine Finset.sum_bij (fun w _ => w.reverse) ?_ ?_ ?_ ?_
  · intro w hw
    exact mem_maximalFinset.mpr ((isMaximal_reverse_iff S sentinel w).mpr (mem_maximalFinset.mp hw))
  · intro w₁ _ w₂ _ h; exact List.reverse_injective h
  · intro w hw
    refine ⟨w.reverse, mem_maximalFinset.mpr ?_, List.reverse_reverse w⟩
    have hm := mem_maximalFinset.mp hw
    have := (isMaximal_reverse_iff S sentinel w.reverse).mp (by simpa using hm)
    exact this
  · intro w _; rw [rightExts_reverse]

/-- Every non-sink node contributes at least 2 right-edges, so `2 * numIntNodes ≤ eRight` and
`numNodes ≤ eRight + 1` (and when `0 < S.length`, `numNodes ≤ eRight ≤ eBar`). -/
theorem two_mul_numIntNodes_le_eRight (S : List ℕ) (sentinel : ℕ) :
    2 * numIntNodes S sentinel ≤ eRight S sentinel := by
  rw [eRight_eq_sum_maximal]
  have hcard : (maximalFinset S sentinel).card = numIntNodes S sentinel := by
    unfold numIntNodes
    rw [← List.toFinset_card_of_nodup (maximalList_nodup S sentinel)]
    congr 1; ext w; simp [mem_maximalList_iff, mem_maximalFinset]
  calc 2 * numIntNodes S sentinel
      = ∑ _w ∈ maximalFinset S sentinel, 2 := by
        simp [Finset.sum_const, hcard, mul_comm]
    _ ≤ ∑ w ∈ maximalFinset S sentinel, (rightExts S sentinel w).card :=
        Finset.sum_le_sum fun w hw => (mem_maximalFinset.mp hw).1

theorem numNodes_le_eRight {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) : numNodes S sentinel ≤ eRight S sentinel := by
  have h1 : 1 ≤ numIntNodes S sentinel := (maximalList_head_nil hno hpos).1
  have h2 := two_mul_numIntNodes_le_eRight S sentinel
  unfold numNodes; omega

theorem numNodes_le_eBar {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) : numNodes S sentinel ≤ eBar S sentinel := by
  have := numNodes_le_eRight hno hpos; unfold eBar; omega

theorem mkRightEdge_label_pos {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (u : Fin (numNodes S sentinel)) (c : ℕ) :
    0 < (mkRightEdge S sentinel u c).label.length := by
  unfold mkRightEdge; dsimp only
  split_ifs with h
  · simp
  · push Not at h
    have hsp := rightClosure_spec hno h.2
    have hlen := List.IsPrefix.length_le hsp.1
    simp at hlen; rw [List.length_drop]; omega

/-- Full semantic specification of `mkRightEdge S sentinel u c` for a non-sink node `u` and
`c ∈ rightExts S sentinel (nodeLabel S sentinel u)`. -/
theorem mkRightEdge_spec {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {u : Fin (numNodes S sentinel)} (_hu : u ≠ sinkNode S sentinel)
    {c : ℕ} (hc : c ∈ rightExts S sentinel (nodeLabel S sentinel u)) :
    let e := mkRightEdge S sentinel u c
    let w := nodeLabel S sentinel u
    e.src = u ∧
    0 < e.label.length ∧
    e.label[0]'(mkRightEdge_label_pos hno u c) = c ∧
    (e.dst = sinkNode S sentinel →
      e.occPos ∈ occursPos S w ∧
      rightExtChar S sentinel (e.occPos + w.length) = c ∧
      (∀ i ∈ occursPos S w, rightExtChar S sentinel (i + w.length) = c → i = e.occPos) ∧
      e.label = S.drop (e.occPos + w.length) ++ [sentinel] ∧
      e.occPos + w.length + e.label.length = S.length + 1) ∧
    (e.dst ≠ sinkNode S sentinel →
      c ≠ sentinel ∧
      sentinel ∉ e.label ∧
      w.length < (nodeLabel S sentinel e.dst).length ∧
      (w ++ e.label) <:+ nodeLabel S sentinel e.dst ∧
      endPos S (w ++ e.label) = endPos S (nodeLabel S sentinel e.dst) ∧
      occursPos S (w ++ e.label) = occursPos S (w ++ [c]) ∧
      e.occPos ∈ occursPos S (w ++ e.label)) := by
  dsimp only
  set w := nodeLabel S sentinel u
  set extPos := (occursPos S w).filter (fun i => rightExtChar S sentinel (i + w.length) = c)
  have hext_ne : extPos.Nonempty := by
    obtain ⟨i, hi, hic⟩ := Finset.mem_image.mp hc
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hic⟩⟩
  set p := match extPos.sort (· ≤ ·) with | a :: _ => a | [] => 0
  have hp_mem : p ∈ extPos := by
    have hlen : 0 < (extPos.sort (· ≤ ·)).length := by simpa using hext_ne.card_pos
    dsimp only [p]
    match hs : extPos.sort (· ≤ ·) with
    | [] => simp [hs] at hlen
    | a :: _ => exact (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; simp)
  have ⟨hp_occ, hp_ext⟩ := Finset.mem_filter.mp hp_mem
  by_cases hleaf : c = sentinel ∨ (occursPos S (w ++ [c])).card < 2
  · have hmk : mkRightEdge S sentinel u c =
        { src := u, dst := sinkNode S sentinel,
          label := S.drop (p + w.length) ++ [sentinel], occPos := p } := by
      unfold mkRightEdge; dsimp only; rw [ite_eq_left hleaf]
    simp only [hmk]
    refine ⟨trivial, by simp, ?_, ?_, fun h => absurd rfl h⟩
    · have hle := (mem_occursPos.mp hp_occ).1
      rw [rightExtChar_eq_dite] at hp_ext
      by_cases hlt : p + w.length < S.length
      · rw [dite_eq_left hlt] at hp_ext
        rw [List.getElem_append_left (by rw [List.length_drop]; omega), List.getElem_drop]
        simpa using hp_ext
      · rw [dite_eq_right hlt] at hp_ext
        have hdrop : S.drop (p + w.length) = [] := List.drop_eq_nil_of_le (by omega)
        simp [hdrop, hp_ext]
    · intro _
      refine ⟨hp_occ, hp_ext, ?_, trivial, ?_⟩
      · intro i hi hic
        rcases hleaf with rfl | hlt2
        · exact occursPos_unique_right_sentinel hno hi hp_occ hic hp_ext
        · by_cases hcs' : c = sentinel
          · subst hcs'; exact occursPos_unique_right_sentinel hno hi hp_occ hic hp_ext
          · have heq_occ : extPos = occursPos S (w ++ [c]) :=
              (occursPos_append_singleton hcs').symm
            have hcard1 : extPos.card ≤ 1 := by rw [heq_occ]; omega
            have hi_mem : i ∈ extPos := Finset.mem_filter.mpr ⟨hi, hic⟩
            have hpair : ({i, p} : Finset ℕ) ⊆ extPos := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            by_contra hne
            have := Finset.card_le_card hpair
            rw [Finset.card_pair hne] at this; omega
      · have hle := (mem_occursPos.mp hp_occ).1
        simp only [List.length_append, List.length_drop, List.length_singleton]; omega
  · have hleaf' := hleaf
    push Not at hleaf'
    rcases hleaf' with ⟨hcs, h2⟩
    set wR := rightClosure S sentinel (w ++ [c])
    set wM := leftClosure S sentinel wR
    have hmk : mkRightEdge S sentinel u c =
        { src := u, dst := nodeOfMaximal S sentinel wM,
          label := wR.drop w.length, occPos := p } := by
      unfold mkRightEdge; dsimp only; rw [ite_eq_right hleaf]
    simp only [hmk]
    have hspR : (w ++ [c]) <+: wR ∧ occursPos S wR = occursPos S (w ++ [c]) ∧
        IsRightMaximal S sentinel wR := rightClosure_spec hno h2
    have hspL : wR <:+ wM ∧ endPos S wM = endPos S wR ∧ IsLeftMaximal S sentinel wM :=
      leftClosure_spec hno (card_occursPos_ge_two_of_rightMax hspR.2.2)
    have hmM : IsMaximal S sentinel wM := leftClosure_isMaximal_of_rightMax hno hspR.2.2
    have hw_pref : w <+: wR := (List.prefix_append w [c]).trans hspR.1
    have hlen_lt : w.length < wR.length := by
      have := hspR.1.length_le; simp at this; omega
    have hw_drop : w ++ wR.drop w.length = wR := by
      obtain ⟨t, ht⟩ := hw_pref
      rw [← ht, List.drop_left]
    have hdst_ne : nodeOfMaximal S sentinel wM ≠ sinkNode S sentinel :=
      nodeOfMaximal_ne_sink hmM
    have hdst_lbl : nodeLabel S sentinel (nodeOfMaximal S sentinel wM) = wM :=
      nodeLabel_nodeOfMaximal hmM
    refine ⟨trivial, by rw [List.length_drop]; omega, ?_, fun h => absurd h hdst_ne, fun _ => ?_⟩
    · rw [List.getElem_drop]
      obtain ⟨t, ht⟩ := hspR.1
      have hidx : wR[w.length + 0]'(by omega) =
          (w ++ [c] ++ t)[w.length]'(by rw [ht]; omega) := by
        simp only [add_zero, ht]
      rw [hidx]
      have hassoc : (w ++ [c] ++ t)[w.length]'(by rw [ht]; omega) =
          (w ++ ([c] ++ t))[w.length]'(by rw [← List.append_assoc, ht]; omega) := by
        simp only [List.append_assoc]
      rw [hassoc, List.getElem_append_right (le_refl _)]
      simp
    · refine ⟨hcs, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hmem
        have hmem_wR : sentinel ∈ wR := by rw [← hw_drop]; exact List.mem_append_right w hmem
        obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [hspR.2.1]; omega : 0 < (occursPos S wR).card)
        have ⟨_, hsub⟩ := mem_occursPos.mp hq
        rw [← hsub] at hmem_wR
        exact hno (List.mem_of_mem_drop (List.mem_of_mem_take hmem_wR))
      · rw [hdst_lbl]; have := hspL.1.length_le; omega
      · rw [hdst_lbl, hw_drop]; exact hspL.1
      · rw [hdst_lbl, hw_drop]; exact hspL.2.1.symm
      · rw [hw_drop]; exact hspR.2.1
      · rw [hw_drop, hspR.2.1, occursPos_append_singleton hcs]; exact hp_mem

theorem mkLeftEdge_label_pos {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (v : Fin (numNodes S sentinel)) (c : ℕ) :
    0 < (mkLeftEdge S sentinel v c).label.length := by
  unfold mkLeftEdge; dsimp only
  split_ifs with h
  · simp
  · push Not at h
    have hsp := leftClosure_spec hno h.2
    have hlen := List.IsSuffix.length_le hsp.1
    simp at hlen; rw [List.length_take]; omega

/-- Full semantic specification of `mkLeftEdge S sentinel v c` for a non-sink node `v` and
`c ∈ leftExts S sentinel (nodeLabel S sentinel v)`. -/
theorem mkLeftEdge_spec {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {v : Fin (numNodes S sentinel)} (_hv : v ≠ sinkNode S sentinel)
    {c : ℕ} (hc : c ∈ leftExts S sentinel (nodeLabel S sentinel v)) :
    let e := mkLeftEdge S sentinel v c
    let w := nodeLabel S sentinel v
    e.src = v ∧
    0 < e.label.length ∧
    e.label[e.label.length - 1]'(by
      have := mkLeftEdge_label_pos hno v c; dsimp only [e]; omega) = c ∧
    (e.dst = sinkNode S sentinel →
      e.occPos ∈ occursPos S w ∧
      leftExtChar S sentinel e.occPos = c ∧
      (∀ i ∈ occursPos S w, leftExtChar S sentinel i = c → i = e.occPos) ∧
      e.label = sentinel :: S.take e.occPos ∧
      e.label.length = e.occPos + 1) ∧
    (e.dst ≠ sinkNode S sentinel →
      c ≠ sentinel ∧
      sentinel ∉ e.label ∧
      w.length < (nodeLabel S sentinel e.dst).length ∧
      (e.label ++ w) <+: nodeLabel S sentinel e.dst ∧
      occursPos S (e.label ++ w) = occursPos S (nodeLabel S sentinel e.dst) ∧
      endPos S (e.label ++ w) = endPos S (c :: w) ∧
      e.occPos + w.length ∈ endPos S (e.label ++ w)) := by
  dsimp only
  set w := nodeLabel S sentinel v
  set extPos := (occursPos S w).filter (fun i => leftExtChar S sentinel i = c)
  have hext_ne : extPos.Nonempty := by
    obtain ⟨i, hi, hic⟩ := Finset.mem_image.mp hc
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hic⟩⟩
  set p := match extPos.sort (· ≤ ·) with | a :: _ => a | [] => 0
  have hp_mem : p ∈ extPos := by
    have hlen : 0 < (extPos.sort (· ≤ ·)).length := by simpa using hext_ne.card_pos
    dsimp only [p]
    match hs : extPos.sort (· ≤ ·) with
    | [] => simp [hs] at hlen
    | a :: _ => exact (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; simp)
  have ⟨hp_occ, hp_ext⟩ := Finset.mem_filter.mp hp_mem
  by_cases hleaf : c = sentinel ∨ (occursPos S (c :: w)).card < 2
  · have hmk : mkLeftEdge S sentinel v c =
        { src := v, dst := sinkNode S sentinel,
          label := sentinel :: S.take p, occPos := p } := by
      unfold mkLeftEdge; dsimp only; rw [ite_eq_left hleaf]
    simp only [hmk]
    have hp_le : p ≤ S.length := by have := (mem_occursPos.mp hp_occ).1; omega
    refine ⟨trivial, by simp, ?_, ?_, fun h => absurd rfl h⟩
    · rw [leftExtChar_eq_dite] at hp_ext
      by_cases hpos : 0 < p
      · rw [dite_eq_left ⟨hpos, hp_le⟩] at hp_ext
        have hlen : (sentinel :: S.take p).length = p + 1 := by simp [List.length_take]; omega
        have hidx : (sentinel :: S.take p).length - 1 = (p - 1) + 1 := by omega
        simp only [hidx, List.getElem_cons_succ, List.getElem_take]
        exact hp_ext
      · rw [dite_eq_right (by omega)] at hp_ext
        have hp0 : p = 0 := by omega
        simp [hp0, hp_ext]
    · intro _
      refine ⟨hp_occ, hp_ext, ?_, trivial, by simp [List.length_take]; omega⟩
      intro i hi hic
      rcases hleaf with rfl | hlt2
      · exact occursPos_unique_left_sentinel hno hi hp_occ hic hp_ext
      · by_cases hcs' : c = sentinel
        · subst hcs'; exact occursPos_unique_left_sentinel hno hi hp_occ hic hp_ext
        · have heq_end : (endPos S (c :: w)).card = extPos.card := by
            rw [occursPos_cons hcs']
            refine Finset.card_bij (fun e _ => e - w.length) ?_ ?_ ?_
            · intro e he
              obtain ⟨he', hlc⟩ := Finset.mem_filter.mp he
              obtain ⟨j, hj, rfl⟩ := mem_endPos.mp he'
              have : j + w.length - w.length = j := by omega
              rw [this] at hlc ⊢; exact Finset.mem_filter.mpr ⟨hj, hlc⟩
            · intro e₁ he₁ e₂ he₂ heq
              obtain ⟨j₁, _, rfl⟩ := mem_endPos.mp (Finset.mem_filter.mp he₁).1
              obtain ⟨j₂, _, rfl⟩ := mem_endPos.mp (Finset.mem_filter.mp he₂).1
              omega
            · intro j hj
              obtain ⟨hjo, hjl⟩ := Finset.mem_filter.mp hj
              refine ⟨j + w.length, Finset.mem_filter.mpr ⟨mem_endPos.mpr ⟨j, hjo, rfl⟩, ?_⟩,
                by omega⟩
              have : j + w.length - w.length = j := by omega
              rwa [this]
          rw [card_endPos] at heq_end
          have hcard1 : extPos.card ≤ 1 := by omega
          have hi_mem : i ∈ extPos := Finset.mem_filter.mpr ⟨hi, hic⟩
          have hpair : ({i, p} : Finset ℕ) ⊆ extPos := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          by_contra hne
          have := Finset.card_le_card hpair
          rw [Finset.card_pair hne] at this; omega
  · have hleaf' := hleaf
    push Not at hleaf'
    rcases hleaf' with ⟨hcs, h2⟩
    set wL := leftClosure S sentinel (c :: w)
    set wM := rightClosure S sentinel wL
    have hmk : mkLeftEdge S sentinel v c =
        { src := v, dst := nodeOfMaximal S sentinel wM,
          label := wL.take (wL.length - w.length), occPos := p } := by
      unfold mkLeftEdge; dsimp only; rw [ite_eq_right hleaf]
    simp only [hmk]
    have hspL : (c :: w) <:+ wL ∧ endPos S wL = endPos S (c :: w) ∧
        IsLeftMaximal S sentinel wL := leftClosure_spec hno h2
    have hspR : wL <+: wM ∧ occursPos S wM = occursPos S wL ∧ IsRightMaximal S sentinel wM :=
      rightClosure_spec hno (card_occursPos_ge_two_of_leftMax hspL.2.2)
    have hmM : IsMaximal S sentinel wM := rightClosure_isMaximal_of_leftMax hno hspL.2.2
    have hw_suff : w <:+ wL := (List.suffix_cons c w).trans hspL.1
    have hlen_lt : w.length < wL.length := by
      have := hspL.1.length_le; simp at this; omega
    have hw_take : wL.take (wL.length - w.length) ++ w = wL := by
      obtain ⟨t, ht⟩ := hw_suff
      have htl : wL.length - w.length = t.length := by
        have := congrArg List.length ht; simp at this; omega
      rw [htl, ← ht, List.take_left]
    have hdst_ne : nodeOfMaximal S sentinel wM ≠ sinkNode S sentinel :=
      nodeOfMaximal_ne_sink hmM
    have hdst_lbl : nodeLabel S sentinel (nodeOfMaximal S sentinel wM) = wM :=
      nodeLabel_nodeOfMaximal hmM
    refine ⟨trivial, by rw [List.length_take]; omega, ?_, fun h => absurd h hdst_ne, fun _ => ?_⟩
    · rw [List.getElem_take]
      obtain ⟨t, ht⟩ := hspL.1
      have htl : t.length = wL.length - (w.length + 1) := by
        have := congrArg List.length ht; simp at this; omega
      have hlen_tk : (wL.take (wL.length - w.length)).length = wL.length - w.length := by
        rw [List.length_take]; omega
      have hidx : (wL.take (wL.length - w.length)).length - 1 = t.length := by omega
      simp only [hidx]
      have hget : wL[t.length]'(by omega) = (t ++ (c :: w))[t.length]'(by rw [ht]; omega) := by
        simp only [ht]
      rw [hget, List.getElem_append_right (le_refl _)]
      simp
    · refine ⟨hcs, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hmem
        have hmem_wL : sentinel ∈ wL := by rw [← hw_take]; exact List.mem_append_left w hmem
        obtain ⟨q, hq⟩ := Finset.card_pos.mp (by
          rw [← card_endPos, hspL.2.1, card_endPos]; omega : 0 < (occursPos S wL).card)
        have ⟨_, hsub⟩ := mem_occursPos.mp hq
        rw [← hsub] at hmem_wL
        exact hno (List.mem_of_mem_drop (List.mem_of_mem_take hmem_wL))
      · rw [hdst_lbl]; have := hspR.1.length_le; omega
      · rw [hdst_lbl, hw_take]; exact hspR.1
      · rw [hdst_lbl, hw_take]; exact hspR.2.1.symm
      · rw [hw_take]; exact hspL.2.1
      · rw [hw_take, hspL.2.1, occursPos_cons hcs]
        refine Finset.mem_filter.mpr ⟨mem_endPos.mpr ⟨p, hp_occ, rfl⟩, ?_⟩
        have : p + w.length - w.length = p := by omega
        rwa [this]

theorem mkRightEdge_src (S : List ℕ) (sentinel : ℕ) (u : Fin (numNodes S sentinel)) (c : ℕ) :
    (mkRightEdge S sentinel u c).src = u := by
  unfold mkRightEdge; dsimp only; split_ifs <;> rfl

theorem mkLeftEdge_src (S : List ℕ) (sentinel : ℕ) (v : Fin (numNodes S sentinel)) (c : ℕ) :
    (mkLeftEdge S sentinel v c).src = v := by
  unfold mkLeftEdge; dsimp only; split_ifs <;> rfl

theorem mem_allRightEdges_iff {S : List ℕ} {sentinel : ℕ}
    {e : RightEdge (numNodes S sentinel)} :
    e ∈ allRightEdges S sentinel ↔
      ∃ u, u ≠ sinkNode S sentinel ∧
        ∃ c ∈ rightExts S sentinel (nodeLabel S sentinel u),
          e = mkRightEdge S sentinel u c := by
  unfold allRightEdges
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, hu⟩
    unfold rightEdgesFrom at hu
    by_cases hs : u = sinkNode S sentinel
    · rw [ite_eq_left hs] at hu; simp at hu
    · rw [ite_eq_right hs, List.mem_map] at hu
      obtain ⟨c, hc, rfl⟩ := hu
      exact ⟨u, hs, c, (Finset.mem_sort (· ≤ ·)).mp hc, rfl⟩
  · rintro ⟨u, hns, c, hc, rfl⟩
    refine ⟨u, ?_⟩
    unfold rightEdgesFrom; rw [ite_eq_right hns, List.mem_map]
    exact ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc, rfl⟩

theorem mem_allLeftEdges_iff {S : List ℕ} {sentinel : ℕ}
    {e : LeftEdge (numNodes S sentinel)} :
    e ∈ allLeftEdges S sentinel ↔
      ∃ v, v ≠ sinkNode S sentinel ∧
        ∃ c ∈ leftExts S sentinel (nodeLabel S sentinel v),
          e = mkLeftEdge S sentinel v c := by
  unfold allLeftEdges
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, hv⟩
    unfold leftEdgesFrom at hv
    by_cases hs : v = sinkNode S sentinel
    · rw [ite_eq_left hs] at hv; simp at hv
    · rw [ite_eq_right hs, List.mem_map] at hv
      obtain ⟨c, hc, rfl⟩ := hv
      exact ⟨v, hs, c, (Finset.mem_sort (· ≤ ·)).mp hc, rfl⟩
  · rintro ⟨v, hns, c, hc, rfl⟩
    refine ⟨v, ?_⟩
    unfold leftEdgesFrom; rw [ite_eq_right hns, List.mem_map]
    exact ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc, rfl⟩

theorem mem_rightEdgesFrom_iff {S : List ℕ} {sentinel : ℕ} {u : Fin (numNodes S sentinel)}
    {e : RightEdge (numNodes S sentinel)} :
    e ∈ rightEdgesFrom S sentinel u ↔
      u ≠ sinkNode S sentinel ∧
      ∃ c ∈ rightExts S sentinel (nodeLabel S sentinel u),
        e = mkRightEdge S sentinel u c := by
  unfold rightEdgesFrom
  by_cases hs : u = sinkNode S sentinel
  · rw [ite_eq_left hs]; simp [hs]
  · rw [ite_eq_right hs, List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨hs, c, (Finset.mem_sort _).mp hc, rfl⟩
    · rintro ⟨_, c, hc, rfl⟩; exact ⟨c, (Finset.mem_sort _).mpr hc, rfl⟩

theorem mem_leftEdgesFrom_iff {S : List ℕ} {sentinel : ℕ} {v : Fin (numNodes S sentinel)}
    {e : LeftEdge (numNodes S sentinel)} :
    e ∈ leftEdgesFrom S sentinel v ↔
      v ≠ sinkNode S sentinel ∧
      ∃ c ∈ leftExts S sentinel (nodeLabel S sentinel v),
        e = mkLeftEdge S sentinel v c := by
  unfold leftEdgesFrom
  by_cases hs : v = sinkNode S sentinel
  · rw [ite_eq_left hs]; simp [hs]
  · rw [ite_eq_right hs, List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨hs, c, (Finset.mem_sort _).mp hc, rfl⟩
    · rintro ⟨_, c, hc, rfl⟩; exact ⟨c, (Finset.mem_sort _).mpr hc, rfl⟩

theorem allRightEdges_nodup {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) :
    (allRightEdges S sentinel).Nodup := by
  unfold allRightEdges
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · unfold rightEdgesFrom
    split_ifs with hs
    · exact List.nodup_nil
    · refine List.Nodup.map_on ?_ (Finset.sort_nodup _ _)
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 := mkRightEdge_spec hno hs ((Finset.mem_sort _).mp hc₁)
      have h2 := mkRightEdge_spec hno hs ((Finset.mem_sort _).mp hc₂)
      have hl : (mkRightEdge S sentinel u c₁).label = (mkRightEdge S sentinel u c₂).label :=
        congrArg RightEdge.label heq
      have h0 : (mkRightEdge S sentinel u c₁).label[0]'(mkRightEdge_label_pos hno u c₁) =
          (mkRightEdge S sentinel u c₂).label[0]'(mkRightEdge_label_pos hno u c₂) := by
        simp only [hl]
      rw [h1.2.2.1, h2.2.2.1] at h0; exact h0
  · refine (List.nodup_finRange _).imp ?_
    intro u₁ u₂ hne e he₁ he₂
    unfold rightEdgesFrom at he₁ he₂
    split_ifs at he₁ with h1
    · simp at he₁
    · split_ifs at he₂ with h2
      · simp at he₂
      · rw [List.mem_map] at he₁ he₂
        obtain ⟨c₁, _, rfl⟩ := he₁
        obtain ⟨c₂, _, heq⟩ := he₂
        have hs1 := mkRightEdge_src S sentinel u₁ c₁
        have hs2 := mkRightEdge_src S sentinel u₂ c₂
        exact hne (hs1.symm.trans ((congrArg RightEdge.src heq).symm.trans hs2))

/-! ## Section 4: Concrete verification of Example 1 (`main.tex:423-427`) -/

/-- Encoding of `"alabaralalabarda$"` body without sentinel (`a=1, b=2, d=3, l=4, r=5`). -/
@[expose] def ex1Body : List ℕ := [1, 4, 1, 2, 1, 5, 1, 4, 1, 4, 1, 2, 1, 5, 3, 1]
/-- Sentinel-terminated encoding of `"alabaralalabarda$"` (`$ = 0`). -/
@[expose] def ex1Text : List ℕ := ex1Body ++ [0]

/-- **Concrete verification of Example 1 (`main.tex:423-427`)**: on `"alabaralalabarda$"`,
`"a"` and `"alabar"` are genuine maximal substrings, the right-edge `("a", "bar", "alabar")`
satisfies `ℓ("a") · "bar"` is a suffix of `ℓ("alabar")`, and the left-edge
`("a", "alab", "alabar")` satisfies `"alab" · ℓ("a")` is a prefix of `ℓ("alabar")`. -/
theorem example1_alabaralalabarda :
    HasSentinel ex1Text 0 ∧
    IsMaximal ex1Body 0 [1] ∧
    IsMaximal ex1Body 0 [1, 4, 1, 2, 1, 5] ∧
    let uA := nodeOfMaximal ex1Body 0 [1]
    let uAlabar := nodeOfMaximal ex1Body 0 [1, 4, 1, 2, 1, 5]
    (mkRightEdge ex1Body 0 uA 2).dst = uAlabar ∧
    (mkRightEdge ex1Body 0 uA 2).label = [2, 1, 5] ∧
    (mkLeftEdge ex1Body 0 uA 2).dst = uAlabar ∧
    (mkLeftEdge ex1Body 0 uA 2).label = [1, 4, 1, 2] := by
  have hS : HasSentinel ex1Text 0 := by
    have hne0 : ∀ i : Fin 16,
        ex1Text[i.val]'(Nat.lt_trans i.isLt (by decide)) ≠ 0 := by decide
    exact ⟨by decide, fun i hi => hne0 ⟨i, hi⟩, by decide⟩
  have hno : (0 : ℕ) ∉ ex1Body := by decide
  have hmA : IsMaximal ex1Body 0 [1] := by decide
  have hmAlabar : IsMaximal ex1Body 0 [1, 4, 1, 2, 1, 5] := by decide
  refine ⟨hS, hmA, hmAlabar, ?_⟩
  dsimp only
  set uA := nodeOfMaximal ex1Body 0 [1]
  set uAlabar := nodeOfMaximal ex1Body 0 [1, 4, 1, 2, 1, 5]
  have huA_lbl : nodeLabel ex1Body 0 uA = [1] := nodeLabel_nodeOfMaximal hmA
  have huA_ne : uA ≠ sinkNode ex1Body 0 := nodeOfMaximal_ne_sink hmA
  have h2R : (2 : ℕ) ∈ rightExts ex1Body 0 [1] := by decide
  have h2L : (2 : ℕ) ∈ leftExts ex1Body 0 [1] := by decide
  have hR_cl : rightClosure ex1Body 0 [1, 2] = [1, 2, 1, 5] := by
    have hsp := rightClosure_spec hno (w := [1, 2]) (by decide)
    exact rightClosure_eq_of_occursPos_eq hsp.2.2 (by decide) (by rw [hsp.2.1]; decide)
  have hR_m : leftClosure ex1Body 0 [1, 2, 1, 5] = [1, 4, 1, 2, 1, 5] := by
    have hsp := leftClosure_spec hno (w := [1, 2, 1, 5]) (by decide)
    exact leftClosure_eq_of_endPos_eq hsp.2.2 (by decide) (by rw [hsp.2.1]; decide)
  have hL_cl : leftClosure ex1Body 0 [2, 1] = [1, 4, 1, 2, 1] := by
    have hsp := leftClosure_spec hno (w := [2, 1]) (by decide)
    exact leftClosure_eq_of_endPos_eq hsp.2.2 (by decide) (by rw [hsp.2.1]; decide)
  have hL_m : rightClosure ex1Body 0 [1, 4, 1, 2, 1] = [1, 4, 1, 2, 1, 5] := by
    have hsp := rightClosure_spec hno (w := [1, 4, 1, 2, 1]) (by decide)
    exact rightClosure_eq_of_occursPos_eq hsp.2.2 (by decide) (by rw [hsp.2.1]; decide)
  have hR2 : ¬ (2 = 0 ∨ (occursPos ex1Body ([1] ++ [2])).card < 2) := by decide
  have hL2 : ¬ (2 = 0 ∨ (occursPos ex1Body (2 :: [1])).card < 2) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold mkRightEdge; simp only [huA_lbl]; rw [ite_eq_right hR2]; simp [hR_cl, hR_m, uAlabar]
  · unfold mkRightEdge; simp only [huA_lbl]; rw [ite_eq_right hR2]; simp [hR_cl]
  · unfold mkLeftEdge; simp only [huA_lbl]; rw [ite_eq_right hL2]; simp [hL_cl, hL_m, uAlabar]
  · unfold mkLeftEdge; simp only [huA_lbl]; rw [ite_eq_right hL2]; simp [hL_cl]

end SCDAWGDef

end Papers.arxiv_2606_31030.Strings
