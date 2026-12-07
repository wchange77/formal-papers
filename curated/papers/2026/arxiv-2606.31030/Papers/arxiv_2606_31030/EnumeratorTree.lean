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

public import Papers.arxiv_2606_31030.RootedTree
public import Papers.arxiv_2606_31030.ContextualFrontier
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# SCDAWG Enumerator Trees `𝒯`, `𝒯'` and Algorithm 2 Jump Decomposition (Section 4)

This module formalizes the mathematical foundations of Section 4 (`arXiv:2606.31030`,
`main.tex:477-566`):

* Arbitrary default-edge choices (`RightDefaultChoice`, `LeftDefaultChoice`) and the canonical
  CSR-first default choices (`csrRightDefault`, `csrLeftDefault`) on the SCDAWG.
* The right and left enumerator rooted trees `𝒯 = rightEnumTree hno D` and
  `𝒯' = leftEnumTree hno D'` (`RootedTree (numNodes S sentinel)`, rooted at `sinkNode`) together
  with strictly-increasing path-length weights `rWeight D` and `lWeight D'` (`≤ S.length + 1`)
  and depth-1 default leaf parents `rLeafParent hno D` and `lLeafParent hno D'`.
* Weighted-ancestor frontier jumps (`rJump`, `lJump`) and `List.Perm` equivalence between
  Algorithm 2's weighted-ancestor decomposition and Algorithm 1's `rightOut` / `leftOut`,
  yielding `SolvesContextualPM` via `solvesContextualPM_of_perm`.

## Main definitions

* `Papers.arxiv_2606_31030.Enumerator.RightDefaultChoice`, `LeftDefaultChoice`: arbitrary valid
  choice of one default edge leaving every non-sink SCDAWG vertex.
* `Papers.arxiv_2606_31030.Enumerator.rightEnumTree`, `leftEnumTree`: rooted trees `𝒯` and `𝒯'`.
* `Papers.arxiv_2606_31030.Enumerator.rWeight`, `lWeight`: path-length weights to `sinkNode`.
* `Papers.arxiv_2606_31030.Enumerator.rLeafParent`, `lLeafParent`: unique depth-1 ancestor
  whose default edge enters `sinkNode`.
* `Papers.arxiv_2606_31030.Enumerator.rJump`, `lJump`: weighted-ancestor frontier jumps.

## Main results

* `Papers.arxiv_2606_31030.Enumerator.rWeight_weaklyIncreasing`, `lWeight_weaklyIncreasing`:
  monotonicity of `𝒯` and `𝒯'` weights for Theorem 3's weighted-ancestor structure.
* `Papers.arxiv_2606_31030.Enumerator.rJump_spec`, `lJump_spec`: exact frontier jump behavior.
* `Papers.arxiv_2606_31030.Enumerator.rightOut_perm_rJump`, `leftOut_perm_lJump`: `List.Perm`
  decomposition linking Algorithm 2's tail-call-eliminated stacks to Algorithm 1.
-/

public section

namespace Papers.arxiv_2606_31030.Enumerator

open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.Contextual

/-! ## Section 1: Permutation invariance of `SolvesContextualPM` -/

/-- `SolvesContextualPM` is invariant under list permutations of the reported occurrences. -/
theorem solvesContextualPM_of_perm {T P : List ℕ} {sentinel lam : ℕ} {out₁ out₂ : List ℕ}
    (hsol : SolvesContextualPM T P sentinel lam out₁) (hperm : out₁.Perm out₂) :
    SolvesContextualPM T P sentinel lam out₂ :=
  ⟨fun p hp => hsol.1 p (hperm.mem_iff.mpr hp),
   (hperm.map _).nodup_iff.mp hsol.2.1,
   fun c hc => ((hperm.map _).mem_iff).mp (hsol.2.2 c hc)⟩

/-! ## Section 2: Default-edge choices and enumerator trees `𝒯`, `𝒯'` -/

/-- A choice of one default right-edge leaving every non-sink SCDAWG vertex (`main.tex:482`). -/
structure RightDefaultChoice (S : List ℕ) (sentinel : ℕ) where
  /-- Chosen default right-edge leaving each non-sink vertex. -/
  edge : ∀ u : Fin (numNodes S sentinel), u ≠ sinkNode S sentinel →
    RightEdge (numNodes S sentinel)
  /-- Every chosen default edge is an actual SCDAWG right-edge leaving `u`. -/
  mem_edges : ∀ u (hns : u ≠ sinkNode S sentinel), edge u hns ∈ rightEdgesFrom S sentinel u

/-- A choice of one default left-edge leaving every non-sink SCDAWG vertex (`main.tex:560`). -/
structure LeftDefaultChoice (S : List ℕ) (sentinel : ℕ) where
  /-- Chosen default left-edge leaving each non-sink vertex. -/
  edge : ∀ v : Fin (numNodes S sentinel), v ≠ sinkNode S sentinel →
    LeftEdge (numNodes S sentinel)
  /-- Every chosen default edge is an actual SCDAWG left-edge leaving `v`. -/
  mem_edges : ∀ v (hns : v ≠ sinkNode S sentinel), edge v hns ∈ leftEdgesFrom S sentinel v

/-- Canonical CSR-first right default choice (`(rightEdgesFrom u)[0]`). -/
def csrRightDefault (S : List ℕ) (sentinel : ℕ) : RightDefaultChoice S sentinel where
  edge u hns := (rightEdgesFrom S sentinel u)[0]'(by have := outDegRight_ge_two hns; omega)
  mem_edges u hns := List.getElem_mem _

/-- Semantic edge formula for `csrRightDefault`. -/
theorem csrRightDefault_edge (S : List ℕ) (sentinel : ℕ)
    (u : Fin (numNodes S sentinel)) (hns : u ≠ sinkNode S sentinel) :
    (csrRightDefault S sentinel).edge u hns =
      (rightEdgesFrom S sentinel u)[0]'(by have := outDegRight_ge_two hns; omega) := by
  unfold csrRightDefault; rfl

/-- Canonical CSR-first left default choice (`(leftEdgesFrom v)[0]`). -/
def csrLeftDefault (S : List ℕ) (sentinel : ℕ) : LeftDefaultChoice S sentinel where
  edge v hns := (leftEdgesFrom S sentinel v)[0]'(by have := outDegLeft_ge_two hns; omega)
  mem_edges v hns := List.getElem_mem _

/-- Semantic edge formula for `csrLeftDefault`. -/
theorem csrLeftDefault_edge (S : List ℕ) (sentinel : ℕ)
    (v : Fin (numNodes S sentinel)) (hns : v ≠ sinkNode S sentinel) :
    (csrLeftDefault S sentinel).edge v hns =
      (leftEdgesFrom S sentinel v)[0]'(by have := outDegLeft_ge_two hns; omega) := by
  unfold csrLeftDefault; rfl

/-- Every non-sink right-edge strictly increases `|ℓ(u)|` when its target is non-sink,
and always satisfies `|ℓ(u)| + |e.label| ≤ S.length + 1`. -/
theorem rightEdge_label_bounds {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {u : Fin (numNodes S sentinel)} {e : RightEdge (numNodes S sentinel)}
    (he : e ∈ rightEdgesFrom S sentinel u) :
    u ≠ sinkNode S sentinel ∧
    0 < e.label.length ∧
    (e.dst = sinkNode S sentinel →
      (nodeLabel S sentinel u).length + e.label.length ≤ S.length + 1) ∧
    (e.dst ≠ sinkNode S sentinel →
      (nodeLabel S sentinel u).length + e.label.length ≤ (nodeLabel S sentinel e.dst).length ∧
      (nodeLabel S sentinel e.dst).length ≤ S.length) := by
  obtain ⟨hns, c, hc, rfl⟩ := mem_rightEdgesFrom_iff.mp he
  have hsp := mkRightEdge_spec hno hns hc
  refine ⟨hns, hsp.2.1, fun hs => ?_, fun hns' => ?_⟩
  · have h1 := (hsp.2.2.2.1 hs).2.2.2.2
    omega
  · have h1 := hsp.2.2.2.2 hns'
    have hsuf := List.IsSuffix.length_le h1.2.2.2.1
    rw [List.length_append] at hsuf
    have hocc := (mem_occursPos.mp (nodeOcc_mem_occursPos hns')).1
    exact ⟨hsuf, by omega⟩

/-- Symmetric label-length bounds for every SCDAWG left-edge. -/
theorem leftEdge_label_bounds {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {v : Fin (numNodes S sentinel)} {e : LeftEdge (numNodes S sentinel)}
    (he : e ∈ leftEdgesFrom S sentinel v) :
    v ≠ sinkNode S sentinel ∧
    0 < e.label.length ∧
    (e.dst = sinkNode S sentinel →
      (nodeLabel S sentinel v).length + e.label.length ≤ S.length + 1) ∧
    (e.dst ≠ sinkNode S sentinel →
      (nodeLabel S sentinel v).length + e.label.length ≤ (nodeLabel S sentinel e.dst).length ∧
      (nodeLabel S sentinel e.dst).length ≤ S.length) := by
  obtain ⟨hns, c, hc, rfl⟩ := mem_leftEdgesFrom_iff.mp he
  have hsp := mkLeftEdge_spec hno hns hc
  refine ⟨hns, hsp.2.1, fun hs => ?_, fun hns' => ?_⟩
  · have h1 := hsp.2.2.2.1 hs
    have hocc := (mem_occursPos.mp h1.1).1
    have hlen : (mkLeftEdge S sentinel v c).label.length =
        (mkLeftEdge S sentinel v c).occPos + 1 := h1.2.2.2.2
    omega
  · have h1 := hsp.2.2.2.2 hns'
    have hpref := List.IsPrefix.length_le h1.2.2.2.1
    rw [List.length_append] at hpref
    have hocc := (mem_occursPos.mp (nodeOcc_mem_occursPos hns')).1
    exact ⟨by omega, by omega⟩

private def nodeRank (S : List ℕ) (sentinel : ℕ) (u : Fin (numNodes S sentinel)) : ℕ :=
  if u = sinkNode S sentinel then 0 else S.length + 1 - (nodeLabel S sentinel u).length

private theorem nodeRank_lt_right {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)}
    (hns : u ≠ sinkNode S sentinel) :
    nodeRank S sentinel (D.edge u hns).dst < nodeRank S sentinel u := by
  have hb := rightEdge_label_bounds hno (D.mem_edges u hns)
  have hu_le : (nodeLabel S sentinel u).length ≤ S.length := by
    have := (mem_occursPos.mp (nodeOcc_mem_occursPos hns)).1; omega
  unfold nodeRank
  rw [ite_eq_right hns]
  by_cases hds : (D.edge u hns).dst = sinkNode S sentinel
  · rw [ite_eq_left hds]; omega
  · rw [ite_eq_right hds]
    have h2 := hb.2.2.2 hds
    omega

private theorem nodeRank_lt_left {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)}
    (hns : v ≠ sinkNode S sentinel) :
    nodeRank S sentinel (D.edge v hns).dst < nodeRank S sentinel v := by
  have hb := leftEdge_label_bounds hno (D.mem_edges v hns)
  have hv_le : (nodeLabel S sentinel v).length ≤ S.length := by
    have := (mem_occursPos.mp (nodeOcc_mem_occursPos hns)).1; omega
  unfold nodeRank
  rw [ite_eq_right hns]
  by_cases hds : (D.edge v hns).dst = sinkNode S sentinel
  · rw [ite_eq_left hds]; omega
  · rw [ite_eq_right hds]
    have h2 := hb.2.2.2 hds
    omega

private theorem nodeRank_le (S : List ℕ) (sentinel : ℕ) (u : Fin (numNodes S sentinel)) :
    nodeRank S sentinel u ≤ S.length + 1 := by
  unfold nodeRank; split_ifs <;> omega

private def rDepthAux {S : List ℕ} {sentinel : ℕ} (D : RightDefaultChoice S sentinel) :
    ℕ → Fin (numNodes S sentinel) → ℕ
  | 0, _ => 0
  | fuel + 1, u =>
    if h : u = sinkNode S sentinel then 0 else rDepthAux D fuel (D.edge u h).dst + 1

private theorem rDepthAux_irrel {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) :
    ∀ f₁ f₂ (u : Fin (numNodes S sentinel)),
      nodeRank S sentinel u ≤ f₁ → nodeRank S sentinel u ≤ f₂ →
      rDepthAux D f₁ u = rDepthAux D f₂ u := by
  intro f₁; induction f₁ with
  | zero =>
    intro f₂ u h1 _
    have hs : u = sinkNode S sentinel := by
      by_contra hns
      have hu_le := (mem_occursPos.mp (nodeOcc_mem_occursPos hns)).1
      unfold nodeRank at h1; rw [ite_eq_right hns] at h1; omega
    subst hs; cases f₂ <;> simp [rDepthAux]
  | succ f₁' ih =>
    intro f₂ u h1 h2
    by_cases hs : u = sinkNode S sentinel
    · subst hs; cases f₂ <;> simp [rDepthAux]
    · have hr := nodeRank_lt_right hno D hs
      cases f₂ with
      | zero => omega
      | succ f₂' =>
        simp only [rDepthAux, dite_eq_right hs]
        congr 1; exact ih f₂' (D.edge u hs).dst (by omega) (by omega)

/-- Depth of `u` in the right enumerator tree `𝒯` (`0` at `sinkNode`). -/
def rDepth {S : List ℕ} {sentinel : ℕ} (D : RightDefaultChoice S sentinel)
    (u : Fin (numNodes S sentinel)) : ℕ :=
  rDepthAux D (S.length + 1) u

theorem rDepth_sink {S : List ℕ} {sentinel : ℕ} (D : RightDefaultChoice S sentinel) :
    rDepth D (sinkNode S sentinel) = 0 := by
  simp [rDepth, rDepthAux]

theorem rDepth_nonSink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)}
    (hns : u ≠ sinkNode S sentinel) :
    rDepth D u = rDepth D (D.edge u hns).dst + 1 := by
  unfold rDepth
  simp only [rDepthAux, dite_eq_right hns]
  congr 1
  have hr := nodeRank_lt_right hno D hns
  have hle := nodeRank_le S sentinel u
  exact rDepthAux_irrel hno D S.length (S.length + 1) (D.edge u hns).dst (by omega) (by omega)

/-- **Right enumerator tree `𝒯`** (`main.tex:482`): `sinkNode` is the root, and each non-sink
vertex `u` has parent `(D.edge u hns).dst`. -/
def rightEnumTree {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) : RootedTree (numNodes S sentinel) where
  root := sinkNode S sentinel
  parent u := if h : u = sinkNode S sentinel then sinkNode S sentinel else (D.edge u h).dst
  depth := rDepth D
  parent_root := by simp
  depth_root := rDepth_sink D
  depth_parent u hns := by simp only [dite_eq_right hns]; exact (rDepth_nonSink hno D hns).symm

theorem rightEnumTree_root {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) :
    (rightEnumTree hno D).root = sinkNode S sentinel := by
  unfold rightEnumTree; rfl

theorem rightEnumTree_parent_nonSink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)}
    (hns : u ≠ sinkNode S sentinel) :
    (rightEnumTree hno D).parent u = (D.edge u hns).dst := by
  change (if h : _ then _ else _) = _; exact dite_eq_right hns

private def lDepthAux {S : List ℕ} {sentinel : ℕ} (D : LeftDefaultChoice S sentinel) :
    ℕ → Fin (numNodes S sentinel) → ℕ
  | 0, _ => 0
  | fuel + 1, v =>
    if h : v = sinkNode S sentinel then 0 else lDepthAux D fuel (D.edge v h).dst + 1

private theorem lDepthAux_irrel {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) :
    ∀ f₁ f₂ (v : Fin (numNodes S sentinel)),
      nodeRank S sentinel v ≤ f₁ → nodeRank S sentinel v ≤ f₂ →
      lDepthAux D f₁ v = lDepthAux D f₂ v := by
  intro f₁; induction f₁ with
  | zero =>
    intro f₂ v h1 _
    have hs : v = sinkNode S sentinel := by
      by_contra hns
      have hv_le := (mem_occursPos.mp (nodeOcc_mem_occursPos hns)).1
      unfold nodeRank at h1; rw [ite_eq_right hns] at h1; omega
    subst hs; cases f₂ <;> simp [lDepthAux]
  | succ f₁' ih =>
    intro f₂ v h1 h2
    by_cases hs : v = sinkNode S sentinel
    · subst hs; cases f₂ <;> simp [lDepthAux]
    · have hr := nodeRank_lt_left hno D hs
      cases f₂ with
      | zero => omega
      | succ f₂' =>
        simp only [lDepthAux, dite_eq_right hs]
        congr 1; exact ih f₂' (D.edge v hs).dst (by omega) (by omega)

/-- Depth of `v` in the left enumerator tree `𝒯'` (`0` at `sinkNode`). -/
def lDepth {S : List ℕ} {sentinel : ℕ} (D : LeftDefaultChoice S sentinel)
    (v : Fin (numNodes S sentinel)) : ℕ :=
  lDepthAux D (S.length + 1) v

theorem lDepth_sink {S : List ℕ} {sentinel : ℕ} (D : LeftDefaultChoice S sentinel) :
    lDepth D (sinkNode S sentinel) = 0 := by
  simp [lDepth, lDepthAux]

theorem lDepth_nonSink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)}
    (hns : v ≠ sinkNode S sentinel) :
    lDepth D v = lDepth D (D.edge v hns).dst + 1 := by
  unfold lDepth
  simp only [lDepthAux, dite_eq_right hns]
  congr 1
  have hr := nodeRank_lt_left hno D hns
  have hle := nodeRank_le S sentinel v
  exact lDepthAux_irrel hno D S.length (S.length + 1) (D.edge v hns).dst (by omega) (by omega)

/-- **Left enumerator tree `𝒯'`** (`main.tex:560`): `sinkNode` is the root, and each non-sink
vertex `v` has parent `(D.edge v hns).dst`. -/
def leftEnumTree {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) : RootedTree (numNodes S sentinel) where
  root := sinkNode S sentinel
  parent v := if h : v = sinkNode S sentinel then sinkNode S sentinel else (D.edge v h).dst
  depth := lDepth D
  parent_root := by simp
  depth_root := lDepth_sink D
  depth_parent v hns := by simp only [dite_eq_right hns]; exact (lDepth_nonSink hno D hns).symm

theorem leftEnumTree_root {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) :
    (leftEnumTree hno D).root = sinkNode S sentinel := by
  unfold leftEnumTree; rfl

theorem leftEnumTree_parent_nonSink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)}
    (hns : v ≠ sinkNode S sentinel) :
    (leftEnumTree hno D).parent v = (D.edge v hns).dst := by
  change (if h : _ then _ else _) = _; exact dite_eq_right hns

/-! ## Section 3: Path-length weights `rWeight`/`lWeight` and default leaf parents -/

private def rWeightAux {S : List ℕ} {sentinel : ℕ} (D : RightDefaultChoice S sentinel) :
    ℕ → Fin (numNodes S sentinel) → ℕ
  | 0, _ => 0
  | fuel + 1, u =>
    if h : u = sinkNode S sentinel then 0
    else rWeightAux D fuel (D.edge u h).dst + (D.edge u h).label.length

private theorem rWeightAux_irrel {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) :
    ∀ f₁ f₂ (u : Fin (numNodes S sentinel)),
      nodeRank S sentinel u ≤ f₁ → nodeRank S sentinel u ≤ f₂ →
      rWeightAux D f₁ u = rWeightAux D f₂ u := by
  intro f₁; induction f₁ with
  | zero =>
    intro f₂ u h1 _
    have hs : u = sinkNode S sentinel := by
      by_contra hns
      have hu_le := (mem_occursPos.mp (nodeOcc_mem_occursPos hns)).1
      unfold nodeRank at h1; rw [ite_eq_right hns] at h1; omega
    subst hs; cases f₂ <;> simp [rWeightAux]
  | succ f₁' ih =>
    intro f₂ u h1 h2
    by_cases hs : u = sinkNode S sentinel
    · subst hs; cases f₂ <;> simp [rWeightAux]
    · have hr := nodeRank_lt_right hno D hs
      cases f₂ with
      | zero => omega
      | succ f₂' =>
        simp only [rWeightAux, dite_eq_right hs]
        congr 1; exact ih f₂' (D.edge u hs).dst (by omega) (by omega)

/-- Sum of default right-edge label lengths along the path from `u` to `sinkNode` (`w(u)` in
`main.tex:482`). -/
def rWeight {S : List ℕ} {sentinel : ℕ} (D : RightDefaultChoice S sentinel)
    (u : Fin (numNodes S sentinel)) : ℕ :=
  rWeightAux D (S.length + 1) u

theorem rWeight_sink {S : List ℕ} {sentinel : ℕ} (D : RightDefaultChoice S sentinel) :
    rWeight D (sinkNode S sentinel) = 0 := by
  simp [rWeight, rWeightAux]

theorem rWeight_nonSink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)}
    (hns : u ≠ sinkNode S sentinel) :
    rWeight D u = rWeight D (D.edge u hns).dst + (D.edge u hns).label.length := by
  unfold rWeight
  simp only [rWeightAux, dite_eq_right hns]
  congr 1
  have hr := nodeRank_lt_right hno D hns
  have hle := nodeRank_le S sentinel u
  exact rWeightAux_irrel hno D S.length (S.length + 1) (D.edge u hns).dst (by omega) (by omega)

theorem rWeight_weaklyIncreasing {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) :
    (rightEnumTree hno D).WeaklyIncreasing (rWeight D) := by
  intro u hns
  change u ≠ sinkNode S sentinel at hns
  rw [rightEnumTree_parent_nonSink hno D hns, rWeight_nonSink hno D hns]; omega

theorem rWeight_pos {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)}
    (hns : u ≠ sinkNode S sentinel) : 0 < rWeight D u := by
  rw [rWeight_nonSink hno D hns]
  have := (rightEdge_label_bounds hno (D.mem_edges u hns)).2.1; omega

theorem rWeight_add_nodeLabel_le {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) :
    ∀ k (u : Fin (numNodes S sentinel)), rDepth D u = k → u ≠ sinkNode S sentinel →
      (nodeLabel S sentinel u).length + rWeight D u ≤ S.length + 1 := by
  intro k; induction k with
  | zero =>
    intro u hk hns
    exact absurd ((rightEnumTree hno D).depth_eq_zero_iff u |>.mp hk) hns
  | succ k ih =>
    intro u hk hns
    have hdp := rDepth_nonSink hno D hns
    have hwt := rWeight_nonSink hno D hns
    have hb := rightEdge_label_bounds hno (D.mem_edges u hns)
    rw [hwt]
    by_cases hds : (D.edge u hns).dst = sinkNode S sentinel
    · rw [hds, rWeight_sink, Nat.zero_add]; exact hb.2.2.1 hds
    · have hih := ih (D.edge u hns).dst (by omega) hds
      have hle := (hb.2.2.2 hds).1
      omega

theorem rWeight_le {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) (u : Fin (numNodes S sentinel)) :
    rWeight D u ≤ S.length + 1 := by
  by_cases hs : u = sinkNode S sentinel
  · subst hs; rw [rWeight_sink]; omega
  · have := rWeight_add_nodeLabel_le hno D (rDepth D u) u rfl hs; omega

private def lWeightAux {S : List ℕ} {sentinel : ℕ} (D : LeftDefaultChoice S sentinel) :
    ℕ → Fin (numNodes S sentinel) → ℕ
  | 0, _ => 0
  | fuel + 1, v =>
    if h : v = sinkNode S sentinel then 0
    else lWeightAux D fuel (D.edge v h).dst + (D.edge v h).label.length

private theorem lWeightAux_irrel {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) :
    ∀ f₁ f₂ (v : Fin (numNodes S sentinel)),
      nodeRank S sentinel v ≤ f₁ → nodeRank S sentinel v ≤ f₂ →
      lWeightAux D f₁ v = lWeightAux D f₂ v := by
  intro f₁; induction f₁ with
  | zero =>
    intro f₂ v h1 _
    have hs : v = sinkNode S sentinel := by
      by_contra hns
      have hv_le := (mem_occursPos.mp (nodeOcc_mem_occursPos hns)).1
      unfold nodeRank at h1; rw [ite_eq_right hns] at h1; omega
    subst hs; cases f₂ <;> simp [lWeightAux]
  | succ f₁' ih =>
    intro f₂ v h1 h2
    by_cases hs : v = sinkNode S sentinel
    · subst hs; cases f₂ <;> simp [lWeightAux]
    · have hr := nodeRank_lt_left hno D hs
      cases f₂ with
      | zero => omega
      | succ f₂' =>
        simp only [lWeightAux, dite_eq_right hs]
        congr 1; exact ih f₂' (D.edge v hs).dst (by omega) (by omega)

/-- Sum of default left-edge label lengths along the path from `v` to `sinkNode` (`w'(v)` on
`𝒯'`, `main.tex:560`). -/
def lWeight {S : List ℕ} {sentinel : ℕ} (D : LeftDefaultChoice S sentinel)
    (v : Fin (numNodes S sentinel)) : ℕ :=
  lWeightAux D (S.length + 1) v

theorem lWeight_sink {S : List ℕ} {sentinel : ℕ} (D : LeftDefaultChoice S sentinel) :
    lWeight D (sinkNode S sentinel) = 0 := by
  simp [lWeight, lWeightAux]

theorem lWeight_nonSink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)}
    (hns : v ≠ sinkNode S sentinel) :
    lWeight D v = lWeight D (D.edge v hns).dst + (D.edge v hns).label.length := by
  unfold lWeight
  simp only [lWeightAux, dite_eq_right hns]
  congr 1
  have hr := nodeRank_lt_left hno D hns
  have hle := nodeRank_le S sentinel v
  exact lWeightAux_irrel hno D S.length (S.length + 1) (D.edge v hns).dst (by omega) (by omega)

theorem lWeight_weaklyIncreasing {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) :
    (leftEnumTree hno D).WeaklyIncreasing (lWeight D) := by
  intro v hns
  change v ≠ sinkNode S sentinel at hns
  rw [leftEnumTree_parent_nonSink hno D hns, lWeight_nonSink hno D hns]; omega

theorem lWeight_pos {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)}
    (hns : v ≠ sinkNode S sentinel) : 0 < lWeight D v := by
  rw [lWeight_nonSink hno D hns]
  have := (leftEdge_label_bounds hno (D.mem_edges v hns)).2.1; omega

theorem lWeight_add_nodeLabel_le {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) :
    ∀ k (v : Fin (numNodes S sentinel)), lDepth D v = k → v ≠ sinkNode S sentinel →
      (nodeLabel S sentinel v).length + lWeight D v ≤ S.length + 1 := by
  intro k; induction k with
  | zero =>
    intro v hk hns
    exact absurd ((leftEnumTree hno D).depth_eq_zero_iff v |>.mp hk) hns
  | succ k ih =>
    intro v hk hns
    have hdp := lDepth_nonSink hno D hns
    have hwt := lWeight_nonSink hno D hns
    have hb := leftEdge_label_bounds hno (D.mem_edges v hns)
    rw [hwt]
    by_cases hds : (D.edge v hns).dst = sinkNode S sentinel
    · rw [hds, lWeight_sink, Nat.zero_add]; exact hb.2.2.1 hds
    · have hih := ih (D.edge v hns).dst (by omega) hds
      have hle := (hb.2.2.2 hds).1
      omega

theorem lWeight_le {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) (v : Fin (numNodes S sentinel)) :
    lWeight D v ≤ S.length + 1 := by
  by_cases hs : v = sinkNode S sentinel
  · subst hs; rw [lWeight_sink]; omega
  · have := lWeight_add_nodeLabel_le hno D (lDepth D v) v rfl hs; omega

private theorem levelAncestor_parent_eq {n : ℕ} (T : RootedTree n) {u : Fin n} {d : ℕ}
    (hne : u ≠ T.root) (hd : d ≤ T.depth (T.parent u)) :
    T.levelAncestor u d = T.levelAncestor (T.parent u) d := by
  have hdu : d ≤ T.depth u := by have := T.depth_parent u hne; omega
  have ha1 : T.IsAncestor (T.levelAncestor u d) u := T.isAncestor_levelAncestor u d
  have ha2 : T.IsAncestor (T.levelAncestor (T.parent u) d) u :=
    T.isAncestor_trans (T.isAncestor_levelAncestor (T.parent u) d) (T.isAncestor_parent u)
  have hd1 := T.depth_levelAncestor hdu
  have hd2 := T.depth_levelAncestor hd
  exact T.isAncestor_antisymm
    ((T.isAncestor_iff_depth_le_of_ancestors ha1 ha2).mpr (by omega))
    ((T.isAncestor_iff_depth_le_of_ancestors ha2 ha1).mpr (by omega))

/-- The unique depth-1 ancestor of a non-sink node `u` in `𝒯` (whose default right-edge enters
`sinkNode`). Returns `sinkNode` when `u = sinkNode`. -/
def rLeafParent {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) (u : Fin (numNodes S sentinel)) :
    Fin (numNodes S sentinel) :=
  if u = sinkNode S sentinel then sinkNode S sentinel
  else (rightEnumTree hno D).levelAncestor u 1

theorem rLeafParent_ne_sink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)}
    (hns : u ≠ sinkNode S sentinel) :
    rLeafParent hno D u ≠ sinkNode S sentinel := by
  set T := rightEnumTree hno D
  have hd1 : 1 ≤ T.depth u := by have := T.depth_parent u hns; omega
  unfold rLeafParent; rw [ite_eq_right hns]
  intro h
  have hdp := T.depth_levelAncestor hd1
  rw [h, ← rightEnumTree_root hno D, T.depth_root] at hdp; omega

theorem rLeafParent_spec {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)}
    (hns : u ≠ sinkNode S sentinel) :
    (rightEnumTree hno D).IsAncestor (rLeafParent hno D u) u ∧
    (rightEnumTree hno D).depth (rLeafParent hno D u) = 1 ∧
    (D.edge (rLeafParent hno D u) (rLeafParent_ne_sink hno D hns)).dst = sinkNode S sentinel := by
  set T := rightEnumTree hno D
  have hd1 : 1 ≤ T.depth u := by have := T.depth_parent u hns; omega
  have hp_eq : rLeafParent hno D u = T.levelAncestor u 1 := by
    unfold rLeafParent; exact ite_eq_right hns
  have hdp : T.depth (rLeafParent hno D u) = 1 := by rw [hp_eq]; exact T.depth_levelAncestor hd1
  have hp_ns := rLeafParent_ne_sink hno D hns
  refine ⟨by rw [hp_eq]; exact T.isAncestor_levelAncestor u 1, hdp, ?_⟩
  have hpar := T.depth_parent (rLeafParent hno D u) hp_ns
  have hpar0 : T.parent (rLeafParent hno D u) = T.root := (T.depth_eq_zero_iff _).mp (by omega)
  rwa [rightEnumTree_parent_nonSink hno D hp_ns, rightEnumTree_root] at hpar0

theorem rLeafParent_of_parent_nonSink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)}
    (hns : u ≠ sinkNode S sentinel) (hpns : (D.edge u hns).dst ≠ sinkNode S sentinel) :
    rLeafParent hno D u = rLeafParent hno D (D.edge u hns).dst := by
  set T := rightEnumTree hno D
  have hpar : T.parent u = (D.edge u hns).dst := rightEnumTree_parent_nonSink hno D hns
  have hd1 : 1 ≤ T.depth (T.parent u) := by
    have := T.depth_parent (T.parent u) (by rwa [hpar]); omega
  unfold rLeafParent; rw [ite_eq_right hns, ite_eq_right hpns, ← hpar]
  exact levelAncestor_parent_eq T hns hd1

theorem rLeafParent_of_parent_sink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)}
    (hns : u ≠ sinkNode S sentinel) (hps : (D.edge u hns).dst = sinkNode S sentinel) :
    rLeafParent hno D u = u := by
  set T := rightEnumTree hno D
  have hdp : T.depth u = 1 := by
    have := rDepth_nonSink hno D hns
    rw [hps, rDepth_sink] at this; exact this
  unfold rLeafParent; rw [ite_eq_right hns]
  change T.levelAncestor u 1 = u
  rw [← hdp]; exact T.levelAncestor_self u

/-- Symmetric depth-1 ancestor on the left enumerator tree `𝒯'`. -/
def lLeafParent {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) (v : Fin (numNodes S sentinel)) :
    Fin (numNodes S sentinel) :=
  if v = sinkNode S sentinel then sinkNode S sentinel
  else (leftEnumTree hno D).levelAncestor v 1

theorem lLeafParent_ne_sink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)}
    (hns : v ≠ sinkNode S sentinel) :
    lLeafParent hno D v ≠ sinkNode S sentinel := by
  set T := leftEnumTree hno D
  have hd1 : 1 ≤ T.depth v := by have := T.depth_parent v hns; omega
  unfold lLeafParent; rw [ite_eq_right hns]
  intro h
  have hdp := T.depth_levelAncestor hd1
  rw [h, ← leftEnumTree_root hno D, T.depth_root] at hdp; omega

theorem lLeafParent_spec {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)}
    (hns : v ≠ sinkNode S sentinel) :
    (leftEnumTree hno D).IsAncestor (lLeafParent hno D v) v ∧
    (leftEnumTree hno D).depth (lLeafParent hno D v) = 1 ∧
    (D.edge (lLeafParent hno D v) (lLeafParent_ne_sink hno D hns)).dst = sinkNode S sentinel := by
  set T := leftEnumTree hno D
  have hd1 : 1 ≤ T.depth v := by have := T.depth_parent v hns; omega
  have hp_eq : lLeafParent hno D v = T.levelAncestor v 1 := by
    unfold lLeafParent; exact ite_eq_right hns
  have hdp : T.depth (lLeafParent hno D v) = 1 := by rw [hp_eq]; exact T.depth_levelAncestor hd1
  have hp_ns := lLeafParent_ne_sink hno D hns
  refine ⟨by rw [hp_eq]; exact T.isAncestor_levelAncestor v 1, hdp, ?_⟩
  have hpar := T.depth_parent (lLeafParent hno D v) hp_ns
  have hpar0 : T.parent (lLeafParent hno D v) = T.root := (T.depth_eq_zero_iff _).mp (by omega)
  rwa [leftEnumTree_parent_nonSink hno D hp_ns, leftEnumTree_root] at hpar0

theorem lLeafParent_of_parent_nonSink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)}
    (hns : v ≠ sinkNode S sentinel) (hpns : (D.edge v hns).dst ≠ sinkNode S sentinel) :
    lLeafParent hno D v = lLeafParent hno D (D.edge v hns).dst := by
  set T := leftEnumTree hno D
  have hpar : T.parent v = (D.edge v hns).dst := leftEnumTree_parent_nonSink hno D hns
  have hd1 : 1 ≤ T.depth (T.parent v) := by
    have := T.depth_parent (T.parent v) (by rwa [hpar]); omega
  unfold lLeafParent; rw [ite_eq_right hns, ite_eq_right hpns, ← hpar]
  exact levelAncestor_parent_eq T hns hd1

theorem lLeafParent_of_parent_sink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)}
    (hns : v ≠ sinkNode S sentinel) (hps : (D.edge v hns).dst = sinkNode S sentinel) :
    lLeafParent hno D v = v := by
  set T := leftEnumTree hno D
  have hdp : T.depth v = 1 := by
    have := lDepth_nonSink hno D hns
    rw [hps, lDepth_sink] at this; exact this
  unfold lLeafParent; rw [ite_eq_right hns]
  change T.levelAncestor v 1 = v
  rw [← hdp]; exact T.levelAncestor_self v

/-! ## Section 4: Weighted-ancestor jumps `rJump`/`lJump` and `List.Perm` decomposition -/

/-- Weighted-ancestor frontier jump on `𝒯` (`main.tex:526,536`): given non-sink `(u, h)` with
`h < m + lam`, returns `sinkNode` if `w_R(u) < m + lam - h`, else the weighted ancestor of `u` for
target `w_R(u) - (m + lam - h)`. -/
def rJump {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) (m lam : ℕ)
    (u : Fin (numNodes S sentinel)) (h : ℕ) : Fin (numNodes S sentinel) :=
  if rWeight D u < m + lam - h then sinkNode S sentinel
  else ((rightEnumTree hno D).weightedAncestor (rWeight D) u
    (rWeight D u - (m + lam - h))).getD (sinkNode S sentinel)

/-- Symmetric weighted-ancestor frontier jump on `𝒯'` (`main.tex:560`). -/
def lJump {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) (lam : ℕ)
    (v : Fin (numNodes S sentinel)) (h' : ℕ) : Fin (numNodes S sentinel) :=
  if lWeight D v < lam - h' then sinkNode S sentinel
  else ((leftEnumTree hno D).weightedAncestor (lWeight D) v
    (lWeight D v - (lam - h'))).getD (sinkNode S sentinel)

theorem rJump_of_lt {S : List ℕ} {sentinel m lam : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)} {h : ℕ}
    (hlt : rWeight D u < m + lam - h) :
    rJump hno D m lam u h = sinkNode S sentinel := by
  unfold rJump; exact ite_eq_left hlt

theorem rJump_of_ge {S : List ℕ} {sentinel m lam : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)} {h : ℕ}
    (hge : ¬ rWeight D u < m + lam - h) :
    rJump hno D m lam u h =
      ((rightEnumTree hno D).weightedAncestor (rWeight D) u
        (rWeight D u - (m + lam - h))).getD (sinkNode S sentinel) := by
  unfold rJump; exact ite_eq_right hge

theorem lJump_of_lt {S : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)} {h' : ℕ}
    (hlt : lWeight D v < lam - h') :
    lJump hno D lam v h' = sinkNode S sentinel := by
  unfold lJump; exact ite_eq_left hlt

theorem lJump_of_ge {S : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)} {h' : ℕ}
    (hge : ¬ lWeight D v < lam - h') :
    lJump hno D lam v h' =
      ((leftEnumTree hno D).weightedAncestor (lWeight D) v
        (lWeight D v - (lam - h'))).getD (sinkNode S sentinel) := by
  unfold lJump; exact ite_eq_right hge

theorem rJump_spec {S : List ℕ} {sentinel m lam : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)} {h : ℕ}
    (hns : u ≠ sinkNode S sentinel) (hlt : h < m + lam) :
    let T := rightEnumTree hno D
    let uStar := rJump hno D m lam u h
    T.IsAncestor uStar u ∧ uStar ≠ u ∧
    (∀ x : Fin (numNodes S sentinel), T.IsAncestor x u → T.IsAncestor uStar x → x ≠ uStar →
      x ≠ sinkNode S sentinel ∧ h + (rWeight D u - rWeight D x) < m + lam) ∧
    (uStar ≠ sinkNode S sentinel → m + lam ≤ h + (rWeight D u - rWeight D uStar)) := by
  set T := rightEnumTree hno D
  have hmono := rWeight_weaklyIncreasing hno D
  unfold rJump
  by_cases hsmall : rWeight D u < m + lam - h
  · rw [ite_eq_left hsmall]
    refine ⟨T.isAncestor_root u, hns.symm, fun x hxu _ hxne => ⟨hxne, ?_⟩,
      fun h => absurd rfl h⟩
    have hle := hmono.ancestor_le hxu
    have hpos := rWeight_pos hno D hxne
    omega
  · rw [ite_eq_right hsmall]
    set t := rWeight D u - (m + lam - h)
    have hwa_ne : T.weightedAncestor (rWeight D) u t ≠ none := by
      intro hnone
      have := (T.weightedAncestor_eq_none_iff hmono).mp hnone
      change t < rWeight D (sinkNode S sentinel) at this
      rw [rWeight_sink] at this; omega
    obtain ⟨uStar, hwa⟩ := Option.ne_none_iff_exists'.mp hwa_ne
    rw [hwa]; dsimp only [Option.getD_some]
    have his := (T.weightedAncestor_eq_some_iff hmono).mp hwa
    have hne_u : uStar ≠ u := by
      intro heq; subst heq; have := his.2.1; omega
    refine ⟨his.1, hne_u, fun x hxu hux hxne => ?_, fun _ => ?_⟩
    · have hx_ns : x ≠ sinkNode S sentinel := by
        intro hxs; subst hxs
        have h1 := hux.1; rw [← rightEnumTree_root hno D, T.depth_root] at h1
        exact hxne ((T.depth_eq_zero_iff uStar).mp (by omega)).symm
      have hgt : t < rWeight D x := by
        by_contra hle
        have hxa := his.2.2 x hxu (by omega)
        exact hxne (T.isAncestor_antisymm hxa hux)
      have hxle := hmono.ancestor_le hxu
      exact ⟨hx_ns, by omega⟩
    · have hle := his.2.1
      have hule := hmono.ancestor_le his.1
      omega

theorem lJump_spec {S : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)} {h' : ℕ}
    (hns : v ≠ sinkNode S sentinel) (hlt : h' < lam) :
    let T := leftEnumTree hno D
    let vStar := lJump hno D lam v h'
    T.IsAncestor vStar v ∧ vStar ≠ v ∧
    (∀ x : Fin (numNodes S sentinel), T.IsAncestor x v → T.IsAncestor vStar x → x ≠ vStar →
      x ≠ sinkNode S sentinel ∧ h' + (lWeight D v - lWeight D x) < lam) ∧
    (vStar ≠ sinkNode S sentinel → lam ≤ h' + (lWeight D v - lWeight D vStar)) := by
  set T := leftEnumTree hno D
  have hmono := lWeight_weaklyIncreasing hno D
  unfold lJump
  by_cases hsmall : lWeight D v < lam - h'
  · rw [ite_eq_left hsmall]
    refine ⟨T.isAncestor_root v, hns.symm, fun x hxv _ hxne => ⟨hxne, ?_⟩,
      fun h => absurd rfl h⟩
    have hle := hmono.ancestor_le hxv
    have hpos := lWeight_pos hno D hxne
    omega
  · rw [ite_eq_right hsmall]
    set t := lWeight D v - (lam - h')
    have hwa_ne : T.weightedAncestor (lWeight D) v t ≠ none := by
      intro hnone
      have := (T.weightedAncestor_eq_none_iff hmono).mp hnone
      change t < lWeight D (sinkNode S sentinel) at this
      rw [lWeight_sink] at this; omega
    obtain ⟨vStar, hwa⟩ := Option.ne_none_iff_exists'.mp hwa_ne
    rw [hwa]; dsimp only [Option.getD_some]
    have his := (T.weightedAncestor_eq_some_iff hmono).mp hwa
    have hne_v : vStar ≠ v := by
      intro heq; subst heq; have := his.2.1; omega
    refine ⟨his.1, hne_v, fun x hxv hvx hxne => ?_, fun _ => ?_⟩
    · have hx_ns : x ≠ sinkNode S sentinel := by
        intro hxs; subst hxs
        have h1 := hvx.1; rw [← leftEnumTree_root hno D, T.depth_root] at h1
        exact hxne ((T.depth_eq_zero_iff vStar).mp (by omega)).symm
      have hgt : t < lWeight D x := by
        by_contra hle
        have hxa := his.2.2 x hxv (by omega)
        exact hxne (T.isAncestor_antisymm hxa hvx)
      have hxle := hmono.ancestor_le hxv
      exact ⟨hx_ns, by omega⟩
    · have hle := his.2.1
      have hvle := hmono.ancestor_le his.1
      omega

/-- Ancestor chain `[u, parent u, ..., ancestor (k - 1) u]` of length `k` in a rooted tree. -/
@[expose] def chainToAnc {n : ℕ} (T : RootedTree n) : ℕ → Fin n → List (Fin n)
  | 0, _ => []
  | k + 1, u => u :: chainToAnc T k (T.parent u)

theorem chainToAnc_zero {n : ℕ} (T : RootedTree n) (u : Fin n) : chainToAnc T 0 u = [] := rfl

theorem chainToAnc_succ {n : ℕ} (T : RootedTree n) (k : ℕ) (u : Fin n) :
    chainToAnc T (k + 1) u = u :: chainToAnc T k (T.parent u) := rfl

theorem rightInv_along_default_path {S P : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) :
    ∀ k (u : Fin (numNodes S sentinel)) (h : ℕ),
      RightInv S sentinel P u h →
      (rightEnumTree hno D).ancestor k u ≠ sinkNode S sentinel →
      RightInv S sentinel P ((rightEnumTree hno D).ancestor k u)
        (h + (rWeight D u - rWeight D ((rightEnumTree hno D).ancestor k u))) := by
  intro k; induction k with
  | zero => intro u h hR _; simpa using hR
  | succ k ih =>
    intro u h hR hanc_ns
    have hns := hR.1
    set T := rightEnumTree hno D
    have hpar : T.parent u = (D.edge u hns).dst := rightEnumTree_parent_nonSink hno D hns
    have hpar_ns : (D.edge u hns).dst ≠ sinkNode S sentinel := by
      intro hps
      rw [T.ancestor_succ, hpar, hps] at hanc_ns
      exact hanc_ns (T.ancestor_root k)
    obtain ⟨_, c, hc, heq⟩ := mem_rightEdgesFrom_iff.mp (D.mem_edges u hns)
    have hstep := (rightEdge_step hno hR hc).2 (by rwa [← heq])
    rw [← heq] at hstep
    have hrec := ih (D.edge u hns).dst (h + (D.edge u hns).label.length) hstep.1
      (by rwa [T.ancestor_succ, hpar] at hanc_ns)
    have hwt_u := rWeight_nonSink hno D hns
    have hwt_le : rWeight D (T.ancestor k (D.edge u hns).dst) ≤ rWeight D (D.edge u hns).dst :=
      (rWeight_weaklyIncreasing hno D).ancestor_le (T.isAncestor_iff_exists.mpr ⟨k, rfl⟩)
    have harith : h + (D.edge u hns).label.length +
        (rWeight D (D.edge u hns).dst - rWeight D (T.ancestor k (D.edge u hns).dst)) =
        h + (rWeight D u - rWeight D (T.ancestor k (D.edge u hns).dst)) := by
      rw [hwt_u]; omega
    rw [T.ancestor_succ, hpar]; rwa [harith] at hrec

theorem leftInv_along_default_path {S P W : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) :
    ∀ k (v : Fin (numNodes S sentinel)) (h' : ℕ),
      LeftInv S sentinel P v h' W →
      (leftEnumTree hno D).ancestor k v ≠ sinkNode S sentinel →
      LeftInv S sentinel P ((leftEnumTree hno D).ancestor k v)
        (h' + (lWeight D v - lWeight D ((leftEnumTree hno D).ancestor k v))) W := by
  intro k; induction k with
  | zero => intro v h' hL _; simpa using hL
  | succ k ih =>
    intro v h' hL hanc_ns
    have hns := hL.1
    set T := leftEnumTree hno D
    have hpar : T.parent v = (D.edge v hns).dst := leftEnumTree_parent_nonSink hno D hns
    have hpar_ns : (D.edge v hns).dst ≠ sinkNode S sentinel := by
      intro hps
      rw [T.ancestor_succ, hpar, hps] at hanc_ns
      exact hanc_ns (T.ancestor_root k)
    obtain ⟨_, c, hc, heq⟩ := mem_leftEdgesFrom_iff.mp (D.mem_edges v hns)
    have hstep := (leftEdge_step hno hL hc).2 (by rwa [← heq])
    rw [← heq] at hstep
    have hrec := ih (D.edge v hns).dst (h' + (D.edge v hns).label.length) hstep.1
      (by rwa [T.ancestor_succ, hpar] at hanc_ns)
    have hwt_v := lWeight_nonSink hno D hns
    have hwt_le : lWeight D (T.ancestor k (D.edge v hns).dst) ≤ lWeight D (D.edge v hns).dst :=
      (lWeight_weaklyIncreasing hno D).ancestor_le (T.isAncestor_iff_exists.mpr ⟨k, rfl⟩)
    have harith : h' + (D.edge v hns).label.length +
        (lWeight D (D.edge v hns).dst - lWeight D (T.ancestor k (D.edge v hns).dst)) =
        h' + (lWeight D v - lWeight D (T.ancestor k (D.edge v hns).dst)) := by
      rw [hwt_v]; omega
    rw [T.ancestor_succ, hpar]; rwa [harith] at hrec

/-- Output contributed by a single SCDAWG right-edge `e` from `(x, hx)` in Algorithm 1. -/
@[expose] def rEdgeOut (S : List ℕ) (sentinel m lam : ℕ)
    (x : Fin (numNodes S sentinel)) (hx : ℕ) (e : RightEdge (numNodes S sentinel)) : List ℕ :=
  if e.dst = sinkNode S sentinel then [e.occPos + ((nodeLabel S sentinel x).length - hx)]
  else rightOut S sentinel m lam (lam + 1) e.dst (hx + e.label.length)

theorem rEdgeOut_of_sink {S : List ℕ} {sentinel m lam : ℕ} {x : Fin (numNodes S sentinel)}
    {hx : ℕ} {e : RightEdge (numNodes S sentinel)} (h : e.dst = sinkNode S sentinel) :
    rEdgeOut S sentinel m lam x hx e = [e.occPos + ((nodeLabel S sentinel x).length - hx)] := by
  unfold rEdgeOut; exact ite_eq_left h

theorem rEdgeOut_of_nonSink {S : List ℕ} {sentinel m lam : ℕ} {x : Fin (numNodes S sentinel)}
    {hx : ℕ} {e : RightEdge (numNodes S sentinel)} (h : e.dst ≠ sinkNode S sentinel) :
    rEdgeOut S sentinel m lam x hx e = rightOut S sentinel m lam (lam + 1) e.dst
      (hx + e.label.length) := by
  unfold rEdgeOut; exact ite_eq_right h

/-- Output contributed by a single SCDAWG left-edge `e` from `(y, hy)` in Algorithm 1. -/
@[expose] def lEdgeOut (S : List ℕ) (sentinel lam : ℕ) (hy : ℕ)
    (e : LeftEdge (numNodes S sentinel)) : List ℕ :=
  if e.dst = sinkNode S sentinel then [e.occPos + hy]
  else leftOut S sentinel lam (lam + 1) e.dst (hy + e.label.length)

theorem lEdgeOut_of_sink {S : List ℕ} {sentinel lam hy : ℕ} {e : LeftEdge (numNodes S sentinel)}
    (h : e.dst = sinkNode S sentinel) :
    lEdgeOut S sentinel lam hy e = [e.occPos + hy] := by
  unfold lEdgeOut; exact ite_eq_left h

theorem lEdgeOut_of_nonSink {S : List ℕ} {sentinel lam hy : ℕ} {e : LeftEdge (numNodes S sentinel)}
    (h : e.dst ≠ sinkNode S sentinel) :
    lEdgeOut S sentinel lam hy e = leftOut S sentinel lam (lam + 1) e.dst (hy + e.label.length) :=
  by unfold lEdgeOut; exact ite_eq_right h

/-- First frontier output yielded immediately by jumping from `(u, h)` along default edges in
`𝒯` (`main.tex:536-537`): if `rJump = sinkNode`, yields the leaf occurrence of `rLeafParent u`;
otherwise yields the entire left-context output at `(u*, |ℓ(u*)| - h*)`. -/
def rJumpFirstOut {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) (m lam : ℕ)
    (u : Fin (numNodes S sentinel)) (h : ℕ) : List ℕ :=
  let uStar := rJump hno D m lam u h
  if uStar = sinkNode S sentinel then
    let p := rLeafParent hno D u
    if hp : p = sinkNode S sentinel then []
    else
      let e := D.edge p hp
      let hpVal := h + (rWeight D u - rWeight D p)
      [e.occPos + ((nodeLabel S sentinel p).length - hpVal)]
  else
    let hStar := h + (rWeight D u - rWeight D uStar)
    leftOut S sentinel lam (lam + 1) uStar ((nodeLabel S sentinel uStar).length - hStar)

/-- First output yielded immediately by jumping from `(v, h')` along default left-edges in `𝒯'`. -/
def lJumpFirstOut {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) (lam : ℕ)
    (v : Fin (numNodes S sentinel)) (h' : ℕ) : List ℕ :=
  let vStar := lJump hno D lam v h'
  if vStar = sinkNode S sentinel then
    let p := lLeafParent hno D v
    if hp : p = sinkNode S sentinel then []
    else
      let e := D.edge p hp
      let hpVal := h' + (lWeight D v - lWeight D p)
      [e.occPos + hpVal]
  else
    let hStar := h' + (lWeight D v - lWeight D vStar)
    [nodeOcc S sentinel vStar + hStar]

theorem rJumpFirstOut_of_sink {S : List ℕ} {sentinel m lam : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)} {h : ℕ}
    (hns : u ≠ sinkNode S sentinel) (hs : rJump hno D m lam u h = sinkNode S sentinel) :
    let p := rLeafParent hno D u
    let hp_ns := rLeafParent_ne_sink hno D hns
    rJumpFirstOut hno D m lam u h =
      [(D.edge p hp_ns).occPos +
        ((nodeLabel S sentinel p).length - (h + (rWeight D u - rWeight D p)))] := by
  unfold rJumpFirstOut
  rw [ite_eq_left hs]
  dsimp only
  rw [dite_eq_right (rLeafParent_ne_sink hno D hns)]

theorem rJumpFirstOut_of_nonSink {S : List ℕ} {sentinel m lam : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)} {h : ℕ}
    (hns : rJump hno D m lam u h ≠ sinkNode S sentinel) :
    let uStar := rJump hno D m lam u h
    rJumpFirstOut hno D m lam u h =
      leftOut S sentinel lam (lam + 1) uStar
        ((nodeLabel S sentinel uStar).length - (h + (rWeight D u - rWeight D uStar))) := by
  unfold rJumpFirstOut; exact ite_eq_right hns

theorem lJumpFirstOut_of_sink {S : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)} {h' : ℕ}
    (hns : v ≠ sinkNode S sentinel) (hs : lJump hno D lam v h' = sinkNode S sentinel) :
    let p := lLeafParent hno D v
    let hp_ns := lLeafParent_ne_sink hno D hns
    lJumpFirstOut hno D lam v h' =
      [(D.edge p hp_ns).occPos + (h' + (lWeight D v - lWeight D p))] := by
  unfold lJumpFirstOut
  rw [ite_eq_left hs]
  dsimp only
  rw [dite_eq_right (lLeafParent_ne_sink hno D hns)]

theorem lJumpFirstOut_of_nonSink {S : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)} {h' : ℕ}
    (hns : lJump hno D lam v h' ≠ sinkNode S sentinel) :
    let vStar := lJump hno D lam v h'
    lJumpFirstOut hno D lam v h' =
      [nodeOcc S sentinel vStar + (h' + (lWeight D v - lWeight D vStar))] := by
  unfold lJumpFirstOut; exact ite_eq_right hns

private theorem rightOut_fuel_irrel_simple {S : List ℕ} {sentinel m lam : ℕ} (hno : sentinel ∉ S)
    {u : Fin (numNodes S sentinel)} {h : ℕ} (hm : m ≤ h) :
    rightOut S sentinel m lam lam u h = rightOut S sentinel m lam (lam + 1) u h := by
  have hgen : ∀ f₁ f₂ (u : Fin (numNodes S sentinel)) (h : ℕ),
      m + lam ≤ h + f₁ → m + lam ≤ h + f₂ →
      rightOut S sentinel m lam f₁ u h = rightOut S sentinel m lam f₂ u h := by
    intro f₁; induction f₁ with
    | zero =>
      intro f₂ u h h1 _
      rw [rightOut_of_ge _ _ _ _ _ _ (by omega), rightOut_of_ge _ _ _ _ _ _ (by omega)]
    | succ f₁' ih =>
      intro f₂ u h h1 h2
      by_cases hge : m + lam ≤ h
      · rw [rightOut_of_ge _ _ _ _ _ _ hge, rightOut_of_ge _ _ _ _ _ _ hge]
      · cases f₂ with
        | zero => omega
        | succ f₂' =>
          rw [rightOut_succ_of_lt _ _ _ _ _ _ (by omega),
            rightOut_succ_of_lt _ _ _ _ _ _ (by omega)]
          refine List.flatMap_congr fun e he => ?_
          have hlp := (rightEdge_label_bounds hno he).2.1
          split_ifs
          · rfl
          · exact ih f₂' e.dst (h + e.label.length) (by omega) (by omega)
  exact hgen lam (lam + 1) u h (by omega) (by omega)

private theorem leftOut_fuel_irrel_simple {S : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    {v : Fin (numNodes S sentinel)} {h' : ℕ} :
    leftOut S sentinel lam lam v h' = leftOut S sentinel lam (lam + 1) v h' := by
  have hgen : ∀ f₁ f₂ (v : Fin (numNodes S sentinel)) (h' : ℕ),
      lam ≤ h' + f₁ → lam ≤ h' + f₂ →
      leftOut S sentinel lam f₁ v h' = leftOut S sentinel lam f₂ v h' := by
    intro f₁; induction f₁ with
    | zero =>
      intro f₂ v h' h1 _
      rw [leftOut_of_ge _ _ _ _ _ (by omega), leftOut_of_ge _ _ _ _ _ (by omega)]
    | succ f₁' ih =>
      intro f₂ v h' h1 h2
      by_cases hge : lam ≤ h'
      · rw [leftOut_of_ge _ _ _ _ _ hge, leftOut_of_ge _ _ _ _ _ hge]
      · cases f₂ with
        | zero => omega
        | succ f₂' =>
          rw [leftOut_succ_of_lt _ _ _ _ _ (by omega), leftOut_succ_of_lt _ _ _ _ _ (by omega)]
          refine List.flatMap_congr fun e he => ?_
          have hlp := (leftEdge_label_bounds hno he).2.1
          split_ifs
          · rfl
          · exact ih f₂' e.dst (h' + e.label.length) (by omega) (by omega)
  exact hgen lam (lam + 1) v h' (by omega) (by omega)

private theorem perm_flatMap_left {α β : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂)
    (f : α → List β) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => simpa only [List.flatMap_cons] using ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem rightOut_perm_split_default {S : List ℕ} {sentinel m lam : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) {u : Fin (numNodes S sentinel)} {h : ℕ}
    (hns : u ≠ sinkNode S sentinel) (hm : m ≤ h) (hlt : h < m + lam) :
    (rightOut S sentinel m lam (lam + 1) u h).Perm
      (rEdgeOut S sentinel m lam u h (D.edge u hns) ++
        ((rightEdgesFrom S sentinel u).erase (D.edge u hns)).flatMap
          (rEdgeOut S sentinel m lam u h)) := by
  have hperm_edges : (rightEdgesFrom S sentinel u).Perm
      (D.edge u hns :: (rightEdgesFrom S sentinel u).erase (D.edge u hns)) :=
    List.perm_cons_erase (D.mem_edges u hns)
  rw [rightOut_succ_of_lt _ _ _ _ _ _ hlt]
  have heq : (rightEdgesFrom S sentinel u).flatMap
      (fun e =>
        if e.dst = sinkNode S sentinel then [e.occPos + ((nodeLabel S sentinel u).length - h)]
        else rightOut S sentinel m lam lam e.dst (h + e.label.length)) =
      (rightEdgesFrom S sentinel u).flatMap (rEdgeOut S sentinel m lam u h) := by
    refine List.flatMap_congr fun e he => ?_
    unfold rEdgeOut; split_ifs
    · rfl
    · exact rightOut_fuel_irrel_simple hno (by omega)
  rw [heq]
  simpa only [List.flatMap_cons] using perm_flatMap_left hperm_edges (rEdgeOut S sentinel m lam u h)

private theorem leftOut_perm_split_default {S : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) {v : Fin (numNodes S sentinel)} {h' : ℕ}
    (hns : v ≠ sinkNode S sentinel) (hlt : h' < lam) :
    (leftOut S sentinel lam (lam + 1) v h').Perm
      (lEdgeOut S sentinel lam h' (D.edge v hns) ++
        ((leftEdgesFrom S sentinel v).erase (D.edge v hns)).flatMap
          (lEdgeOut S sentinel lam h')) := by
  have hperm_edges : (leftEdgesFrom S sentinel v).Perm
      (D.edge v hns :: (leftEdgesFrom S sentinel v).erase (D.edge v hns)) :=
    List.perm_cons_erase (D.mem_edges v hns)
  rw [leftOut_succ_of_lt _ _ _ _ _ hlt]
  have heq : (leftEdgesFrom S sentinel v).flatMap
      (fun e => if e.dst = sinkNode S sentinel then [e.occPos + h']
        else leftOut S sentinel lam lam e.dst (h' + e.label.length)) =
      (leftEdgesFrom S sentinel v).flatMap (lEdgeOut S sentinel lam h') := by
    refine List.flatMap_congr fun e he => ?_
    unfold lEdgeOut; split_ifs
    · rfl
    · exact leftOut_fuel_irrel_simple hno
  rw [heq]
  simpa only [List.flatMap_cons] using perm_flatMap_left hperm_edges (lEdgeOut S sentinel lam h')

/-- **Algorithm 2 right-tree jump permutation decomposition** (`main.tex:531-554`): for any
non-sink `(u, h)` with `m ≤ h < m + lam`, `rightOut u h` is a permutation of `rJumpFirstOut u h`
followed by the non-default right-edge subtrees along the default chain from `u` up to
(excluding) `u* = rJump u h`. -/
theorem rightOut_perm_rJump {S : List ℕ} {sentinel m lam : ℕ} (hno : sentinel ∉ S)
    (D : RightDefaultChoice S sentinel) :
    ∀ k (u : Fin (numNodes S sentinel)) (h : ℕ),
      u ≠ sinkNode S sentinel → m ≤ h → h < m + lam →
      (rightEnumTree hno D).depth u - (rightEnumTree hno D).depth (rJump hno D m lam u h) = k →
      (rightOut S sentinel m lam (lam + 1) u h).Perm
        (rJumpFirstOut hno D m lam u h ++
          (chainToAnc (rightEnumTree hno D) k u).flatMap fun x =>
            if hx_ns : x = sinkNode S sentinel then []
            else
              let hx := h + (rWeight D u - rWeight D x)
              ((rightEdgesFrom S sentinel x).erase (D.edge x hx_ns)).flatMap
                (rEdgeOut S sentinel m lam x hx)) := by
  intro k; induction k with
  | zero =>
    intro u h hns _ hlt hd
    set T := rightEnumTree hno D
    change T.depth u - T.depth (rJump hno D m lam u h) = 0 at hd
    have hsp := rJump_spec (m := m) (lam := lam) hno D hns hlt
    have hle : T.depth (rJump hno D m lam u h) ≤ T.depth u := hsp.1.1
    have heq : T.depth (rJump hno D m lam u h) = T.depth u := by omega
    have hsame : rJump hno D m lam u h = u := by
      have h2 := hsp.1.2; rw [heq, Nat.sub_self, T.ancestor_zero] at h2; exact h2.symm
    exact absurd hsame hsp.2.1
  | succ k ih =>
    intro u h hns hm hlt hd
    set T := rightEnumTree hno D
    set uStar := rJump hno D m lam u h
    have hsp := rJump_spec (m := m) (lam := lam) hno D hns hlt
    have hpar_eq : T.parent u = (D.edge u hns).dst := rightEnumTree_parent_nonSink hno D hns
    have hpar_anc : T.IsAncestor uStar (T.parent u) := T.isAncestor_parent_of_strict hsp.1 hsp.2.1
    have hdp_u := T.depth_parent u hns
    have hsplit := rightOut_perm_split_default (m := m) (lam := lam) hno D hns hm hlt
    have hwt_u := rWeight_nonSink hno D hns
    by_cases hk0 : k = 0
    · subst hk0
      have hpar_star : (D.edge u hns).dst = uStar := by
        have hle := hpar_anc.1
        have hdeq : T.depth (T.parent u) = T.depth uStar := by omega
        have h2 := hpar_anc.2; rw [hdeq, Nat.sub_self, T.ancestor_zero] at h2
        rw [← hpar_eq]; exact h2
      have hfirst : rEdgeOut S sentinel m lam u h (D.edge u hns) =
          rJumpFirstOut hno D m lam u h := by
        unfold rEdgeOut rJumpFirstOut
        by_cases hss : uStar = sinkNode S sentinel
        · have hds : (D.edge u hns).dst = sinkNode S sentinel := hpar_star.trans hss
          have hlp : rLeafParent hno D u = u := rLeafParent_of_parent_sink hno D hns hds
          rw [ite_eq_left hds, ite_eq_left hss]; dsimp only
          simp only [hlp, dite_eq_right hns, Nat.sub_self, Nat.add_zero]
        · have hds : (D.edge u hns).dst ≠ sinkNode S sentinel := by rwa [hpar_star]
          have hge : m + lam ≤ h + (rWeight D u - rWeight D uStar) := hsp.2.2.2 hss
          have hlen_eq : h + (D.edge u hns).label.length =
              h + (rWeight D u - rWeight D uStar) := by
            rw [hwt_u, hpar_star]; omega
          rw [ite_eq_right hds, ite_eq_right hss]; dsimp only
          rw [hpar_star, hlen_eq, rightOut_of_ge _ _ _ _ _ _ hge]
      rw [hfirst] at hsplit
      simpa only [chainToAnc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        dite_eq_right hns, Nat.sub_self, Nat.add_zero] using hsplit
    · have hpar_ne : T.parent u ≠ uStar := by
        intro heq; rw [heq] at hdp_u; omega
      have hpar_mid := hsp.2.2.1 (T.parent u) (T.isAncestor_parent u) hpar_anc hpar_ne
      have hp_ns : (D.edge u hns).dst ≠ sinkNode S sentinel := by rw [← hpar_eq]; exact hpar_mid.1
      have hhp_lt : h + (D.edge u hns).label.length < m + lam := by
        have := hpar_mid.2; rw [hpar_eq, hwt_u] at this; omega
      have hjump_eq : rJump hno D m lam (D.edge u hns).dst (h + (D.edge u hns).label.length) =
          uStar := by
        unfold uStar; unfold rJump
        by_cases hsm : rWeight D u < m + lam - h
        · have hsm' : rWeight D (D.edge u hns).dst < m + lam - (h + (D.edge u hns).label.length) :=
            by rw [hwt_u] at hsm; omega
          rw [ite_eq_left hsm, ite_eq_left hsm']
        · have hsm' : ¬ rWeight D (D.edge u hns).dst <
              m + lam - (h + (D.edge u hns).label.length) := by
            rw [hwt_u] at hsm; omega
          rw [ite_eq_right hsm, ite_eq_right hsm']
          have ht_eq : rWeight D (D.edge u hns).dst -
              (m + lam - (h + (D.edge u hns).label.length)) = rWeight D u - (m + lam - h) := by
            rw [hwt_u]; omega
          rw [ht_eq]
          set t := rWeight D u - (m + lam - h)
          have hmono := rWeight_weaklyIncreasing hno D
          have hwa_ne : T.weightedAncestor (rWeight D) u t ≠ none := by
            intro hn; have := (T.weightedAncestor_eq_none_iff hmono).mp hn
            change t < rWeight D (sinkNode S sentinel) at this; rw [rWeight_sink] at this; omega
          obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hwa_ne
          have his := (T.weightedAncestor_eq_some_iff hmono).mp ha
          have ha_ne_u : a ≠ u := by intro heq; subst heq; have := his.2.1; omega
          have ha_u' : T.IsAncestor a (D.edge u hns).dst := by
            rw [← hpar_eq]; exact T.isAncestor_parent_of_strict his.1 ha_ne_u
          have his' : T.IsWeightedAncestor (rWeight D) (D.edge u hns).dst t a :=
            ⟨ha_u', his.2.1, fun b hbu' hbt =>
              his.2.2 b (T.isAncestor_trans hbu' (hpar_eq ▸ T.isAncestor_parent u)) hbt⟩
          have ha' : T.weightedAncestor (rWeight D) (D.edge u hns).dst t = some a :=
            (T.weightedAncestor_eq_some_iff hmono).mpr his'
          rw [ha, ha']
      have hrec := ih (D.edge u hns).dst (h + (D.edge u hns).label.length) hp_ns (by omega) hhp_lt
        (by rw [hjump_eq, ← hpar_eq]; omega)
      have hfirst_eq : rJumpFirstOut hno D m lam (D.edge u hns).dst
            (h + (D.edge u hns).label.length) = rJumpFirstOut hno D m lam u h := by
        unfold rJumpFirstOut; rw [hjump_eq]
        by_cases hss : uStar = sinkNode S sentinel
        · rw [ite_eq_left hss, ite_eq_left hss]; dsimp only
          have hlp := rLeafParent_of_parent_nonSink hno D hns hp_ns
          rw [← hlp]
          by_cases hps : rLeafParent hno D u = sinkNode S sentinel
          · simp [hps]
          · rw [dite_eq_right hps, dite_eq_right hps]
            have hle : rWeight D (rLeafParent hno D u) ≤ rWeight D (D.edge u hns).dst := by
              rw [hlp]; exact (rWeight_weaklyIncreasing hno D).ancestor_le
                (rLeafParent_spec hno D hp_ns).1
            have har : h + (D.edge u hns).label.length +
                (rWeight D (D.edge u hns).dst - rWeight D (rLeafParent hno D u)) =
                h + (rWeight D u - rWeight D (rLeafParent hno D u)) := by rw [hwt_u]; omega
            rw [har]
        · rw [ite_eq_right hss, ite_eq_right hss]; dsimp only
          have hle : rWeight D uStar ≤ rWeight D (D.edge u hns).dst :=
            (rWeight_weaklyIncreasing hno D).ancestor_le (hpar_eq ▸ hpar_anc)
          have har : h + (D.edge u hns).label.length +
              (rWeight D (D.edge u hns).dst - rWeight D uStar) =
              h + (rWeight D u - rWeight D uStar) := by rw [hwt_u]; omega
          rw [har]
      have hchain_eq : (chainToAnc T k (D.edge u hns).dst).flatMap (fun x =>
            if hx_ns : x = sinkNode S sentinel then []
            else ((rightEdgesFrom S sentinel x).erase (D.edge x hx_ns)).flatMap
              (rEdgeOut S sentinel m lam x (h + (D.edge u hns).label.length +
                (rWeight D (D.edge u hns).dst - rWeight D x)))) =
          (chainToAnc T k (T.parent u)).flatMap (fun x =>
            if hx_ns : x = sinkNode S sentinel then []
            else ((rightEdgesFrom S sentinel x).erase (D.edge x hx_ns)).flatMap
              (rEdgeOut S sentinel m lam x (h + (rWeight D u - rWeight D x)))) := by
        rw [hpar_eq]
        have hmem_anc : ∀ (j : ℕ) (x₀ x : Fin (numNodes S sentinel)),
            x ∈ chainToAnc T j x₀ → T.IsAncestor x x₀ := by
          intro j; induction j with
          | zero => intro _ _ hx; simp [chainToAnc] at hx
          | succ j ihj =>
            intro x₀ x hx
            rcases List.mem_cons.mp hx with rfl | htl
            · exact T.isAncestor_refl x
            · exact T.isAncestor_trans (ihj _ _ htl) (T.isAncestor_parent x₀)
        refine List.flatMap_congr fun x hx => ?_
        have hanc := hmem_anc k _ x hx
        have hle := (rWeight_weaklyIncreasing hno D).ancestor_le hanc
        have har : h + (D.edge u hns).label.length +
            (rWeight D (D.edge u hns).dst - rWeight D x) =
            h + (rWeight D u - rWeight D x) := by rw [hwt_u]; omega
        rw [har]
      have hhead : rEdgeOut S sentinel m lam u h (D.edge u hns) =
          rightOut S sentinel m lam (lam + 1) (D.edge u hns).dst
            (h + (D.edge u hns).label.length) := by
        unfold rEdgeOut; exact ite_eq_right hp_ns
      rw [hhead] at hsplit
      rw [hfirst_eq, hchain_eq] at hrec
      have hstep1 := hsplit.trans (hrec.append_right _)
      simp only [chainToAnc, List.flatMap_cons, dite_eq_right hns, Nat.sub_self, Nat.add_zero]
      have hcomm : ((rJumpFirstOut hno D m lam u h ++
          (chainToAnc T k (T.parent u)).flatMap fun x =>
            if hx_ns : x = sinkNode S sentinel then []
            else ((rightEdgesFrom S sentinel x).erase (D.edge x hx_ns)).flatMap
              (rEdgeOut S sentinel m lam x (h + (rWeight D u - rWeight D x)))) ++
          ((rightEdgesFrom S sentinel u).erase (D.edge u hns)).flatMap
            (rEdgeOut S sentinel m lam u h)).Perm
          (rJumpFirstOut hno D m lam u h ++
            (((rightEdgesFrom S sentinel u).erase (D.edge u hns)).flatMap
              (rEdgeOut S sentinel m lam u h) ++
             (chainToAnc T k (T.parent u)).flatMap fun x =>
              if hx_ns : x = sinkNode S sentinel then []
              else ((rightEdgesFrom S sentinel x).erase (D.edge x hx_ns)).flatMap
                (rEdgeOut S sentinel m lam x (h + (rWeight D u - rWeight D x))))) := by
        rw [List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      exact hstep1.trans hcomm

/-- **Algorithm 2 left-tree jump permutation decomposition** (`main.tex:560`). -/
theorem leftOut_perm_lJump {S : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    (D : LeftDefaultChoice S sentinel) :
    ∀ k (v : Fin (numNodes S sentinel)) (h' : ℕ),
      v ≠ sinkNode S sentinel → h' < lam →
      (leftEnumTree hno D).depth v - (leftEnumTree hno D).depth (lJump hno D lam v h') = k →
      (leftOut S sentinel lam (lam + 1) v h').Perm
        (lJumpFirstOut hno D lam v h' ++
          (chainToAnc (leftEnumTree hno D) k v).flatMap fun y =>
            if hy_ns : y = sinkNode S sentinel then []
            else
              let hy := h' + (lWeight D v - lWeight D y)
              ((leftEdgesFrom S sentinel y).erase (D.edge y hy_ns)).flatMap
                (lEdgeOut S sentinel lam hy)) := by
  intro k; induction k with
  | zero =>
    intro v h' hns hlt hd
    set T := leftEnumTree hno D
    change T.depth v - T.depth (lJump hno D lam v h') = 0 at hd
    have hsp := lJump_spec (lam := lam) hno D hns hlt
    have hle : T.depth (lJump hno D lam v h') ≤ T.depth v := hsp.1.1
    have heq : T.depth (lJump hno D lam v h') = T.depth v := by omega
    have hsame : lJump hno D lam v h' = v := by
      have h2 := hsp.1.2; rw [heq, Nat.sub_self, T.ancestor_zero] at h2; exact h2.symm
    exact absurd hsame hsp.2.1
  | succ k ih =>
    intro v h' hns hlt hd
    set T := leftEnumTree hno D
    set vStar := lJump hno D lam v h'
    have hsp := lJump_spec (lam := lam) hno D hns hlt
    have hpar_eq : T.parent v = (D.edge v hns).dst := leftEnumTree_parent_nonSink hno D hns
    have hpar_anc : T.IsAncestor vStar (T.parent v) := T.isAncestor_parent_of_strict hsp.1 hsp.2.1
    have hdp_v := T.depth_parent v hns
    have hsplit := leftOut_perm_split_default (lam := lam) hno D hns hlt
    have hwt_v := lWeight_nonSink hno D hns
    by_cases hk0 : k = 0
    · subst hk0
      have hpar_star : (D.edge v hns).dst = vStar := by
        have hle := hpar_anc.1
        have hdeq : T.depth (T.parent v) = T.depth vStar := by omega
        have h2 := hpar_anc.2; rw [hdeq, Nat.sub_self, T.ancestor_zero] at h2
        rw [← hpar_eq]; exact h2
      have hfirst : lEdgeOut S sentinel lam h' (D.edge v hns) =
          lJumpFirstOut hno D lam v h' := by
        unfold lEdgeOut lJumpFirstOut
        by_cases hss : vStar = sinkNode S sentinel
        · have hds : (D.edge v hns).dst = sinkNode S sentinel := hpar_star.trans hss
          have hlp : lLeafParent hno D v = v := lLeafParent_of_parent_sink hno D hns hds
          rw [ite_eq_left hds, ite_eq_left hss]; dsimp only
          simp only [hlp, dite_eq_right hns, Nat.sub_self, Nat.add_zero]
        · have hds : (D.edge v hns).dst ≠ sinkNode S sentinel := by rwa [hpar_star]
          have hge : lam ≤ h' + (lWeight D v - lWeight D vStar) := hsp.2.2.2 hss
          have hlen_eq : h' + (D.edge v hns).label.length =
              h' + (lWeight D v - lWeight D vStar) := by
            rw [hwt_v, hpar_star]; omega
          rw [ite_eq_right hds, ite_eq_right hss]; dsimp only
          rw [hpar_star, hlen_eq, leftOut_of_ge _ _ _ _ _ hge]
      rw [hfirst] at hsplit
      simpa only [chainToAnc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        dite_eq_right hns, Nat.sub_self, Nat.add_zero] using hsplit
    · have hpar_ne : T.parent v ≠ vStar := by
        intro heq; rw [heq] at hdp_v; omega
      have hpar_mid := hsp.2.2.1 (T.parent v) (T.isAncestor_parent v) hpar_anc hpar_ne
      have hp_ns : (D.edge v hns).dst ≠ sinkNode S sentinel := by rw [← hpar_eq]; exact hpar_mid.1
      have hhp_lt : h' + (D.edge v hns).label.length < lam := by
        have := hpar_mid.2; rw [hpar_eq, hwt_v] at this; omega
      have hjump_eq : lJump hno D lam (D.edge v hns).dst (h' + (D.edge v hns).label.length) =
          vStar := by
        unfold vStar; unfold lJump
        by_cases hsm : lWeight D v < lam - h'
        · have hsm' : lWeight D (D.edge v hns).dst < lam - (h' + (D.edge v hns).label.length) := by
            rw [hwt_v] at hsm; omega
          rw [ite_eq_left hsm, ite_eq_left hsm']
        · have hsm' : ¬ lWeight D (D.edge v hns).dst <
              lam - (h' + (D.edge v hns).label.length) := by
            rw [hwt_v] at hsm; omega
          rw [ite_eq_right hsm, ite_eq_right hsm']
          have ht_eq : lWeight D (D.edge v hns).dst -
              (lam - (h' + (D.edge v hns).label.length)) = lWeight D v - (lam - h') := by
            rw [hwt_v]; omega
          rw [ht_eq]
          set t := lWeight D v - (lam - h')
          have hmono := lWeight_weaklyIncreasing hno D
          have hwa_ne : T.weightedAncestor (lWeight D) v t ≠ none := by
            intro hn; have := (T.weightedAncestor_eq_none_iff hmono).mp hn
            change t < lWeight D (sinkNode S sentinel) at this; rw [lWeight_sink] at this; omega
          obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hwa_ne
          have his := (T.weightedAncestor_eq_some_iff hmono).mp ha
          have ha_ne_v : a ≠ v := by intro heq; subst heq; have := his.2.1; omega
          have ha_v' : T.IsAncestor a (D.edge v hns).dst := by
            rw [← hpar_eq]; exact T.isAncestor_parent_of_strict his.1 ha_ne_v
          have his' : T.IsWeightedAncestor (lWeight D) (D.edge v hns).dst t a :=
            ⟨ha_v', his.2.1, fun b hbv' hbt =>
              his.2.2 b (T.isAncestor_trans hbv' (hpar_eq ▸ T.isAncestor_parent v)) hbt⟩
          have ha' : T.weightedAncestor (lWeight D) (D.edge v hns).dst t = some a :=
            (T.weightedAncestor_eq_some_iff hmono).mpr his'
          rw [ha, ha']
      have hrec := ih (D.edge v hns).dst (h' + (D.edge v hns).label.length) hp_ns hhp_lt
        (by rw [hjump_eq, ← hpar_eq]; omega)
      have hfirst_eq : lJumpFirstOut hno D lam (D.edge v hns).dst
            (h' + (D.edge v hns).label.length) = lJumpFirstOut hno D lam v h' := by
        unfold lJumpFirstOut; rw [hjump_eq]
        by_cases hss : vStar = sinkNode S sentinel
        · rw [ite_eq_left hss, ite_eq_left hss]; dsimp only
          have hlp := lLeafParent_of_parent_nonSink hno D hns hp_ns
          rw [← hlp]
          by_cases hps : lLeafParent hno D v = sinkNode S sentinel
          · simp [hps]
          · rw [dite_eq_right hps, dite_eq_right hps]
            have hle : lWeight D (lLeafParent hno D v) ≤ lWeight D (D.edge v hns).dst := by
              rw [hlp]; exact (lWeight_weaklyIncreasing hno D).ancestor_le
                (lLeafParent_spec hno D hp_ns).1
            have har : h' + (D.edge v hns).label.length +
                (lWeight D (D.edge v hns).dst - lWeight D (lLeafParent hno D v)) =
                h' + (lWeight D v - lWeight D (lLeafParent hno D v)) := by rw [hwt_v]; omega
            rw [har]
        · rw [ite_eq_right hss, ite_eq_right hss]; dsimp only
          have hle : lWeight D vStar ≤ lWeight D (D.edge v hns).dst :=
            (lWeight_weaklyIncreasing hno D).ancestor_le (hpar_eq ▸ hpar_anc)
          have har : h' + (D.edge v hns).label.length +
              (lWeight D (D.edge v hns).dst - lWeight D vStar) =
              h' + (lWeight D v - lWeight D vStar) := by rw [hwt_v]; omega
          rw [har]
      have hchain_eq : (chainToAnc T k (D.edge v hns).dst).flatMap (fun y =>
            if hy_ns : y = sinkNode S sentinel then []
            else ((leftEdgesFrom S sentinel y).erase (D.edge y hy_ns)).flatMap
              (lEdgeOut S sentinel lam (h' + (D.edge v hns).label.length +
                (lWeight D (D.edge v hns).dst - lWeight D y)))) =
          (chainToAnc T k (T.parent v)).flatMap (fun y =>
            if hy_ns : y = sinkNode S sentinel then []
            else ((leftEdgesFrom S sentinel y).erase (D.edge y hy_ns)).flatMap
              (lEdgeOut S sentinel lam (h' + (lWeight D v - lWeight D y)))) := by
        rw [hpar_eq]
        have hmem_anc : ∀ (j : ℕ) (y₀ y : Fin (numNodes S sentinel)),
            y ∈ chainToAnc T j y₀ → T.IsAncestor y y₀ := by
          intro j; induction j with
          | zero => intro _ _ hy; simp [chainToAnc] at hy
          | succ j ihj =>
            intro y₀ y hy
            rcases List.mem_cons.mp hy with rfl | htl
            · exact T.isAncestor_refl y
            · exact T.isAncestor_trans (ihj _ _ htl) (T.isAncestor_parent y₀)
        refine List.flatMap_congr fun y hy => ?_
        have hanc := hmem_anc k _ y hy
        have hle := (lWeight_weaklyIncreasing hno D).ancestor_le hanc
        have har : h' + (D.edge v hns).label.length +
            (lWeight D (D.edge v hns).dst - lWeight D y) =
            h' + (lWeight D v - lWeight D y) := by rw [hwt_v]; omega
        rw [har]
      have hhead : lEdgeOut S sentinel lam h' (D.edge v hns) =
          leftOut S sentinel lam (lam + 1) (D.edge v hns).dst
            (h' + (D.edge v hns).label.length) := by
        unfold lEdgeOut; exact ite_eq_right hp_ns
      rw [hhead] at hsplit
      rw [hfirst_eq, hchain_eq] at hrec
      have hstep1 := hsplit.trans (hrec.append_right _)
      simp only [chainToAnc, List.flatMap_cons, dite_eq_right hns, Nat.sub_self, Nat.add_zero]
      have hcomm : ((lJumpFirstOut hno D lam v h' ++
          (chainToAnc T k (T.parent v)).flatMap fun y =>
            if hy_ns : y = sinkNode S sentinel then []
            else ((leftEdgesFrom S sentinel y).erase (D.edge y hy_ns)).flatMap
              (lEdgeOut S sentinel lam (h' + (lWeight D v - lWeight D y)))) ++
          ((leftEdgesFrom S sentinel v).erase (D.edge v hns)).flatMap
            (lEdgeOut S sentinel lam h')).Perm
          (lJumpFirstOut hno D lam v h' ++
            (((leftEdgesFrom S sentinel v).erase (D.edge v hns)).flatMap
              (lEdgeOut S sentinel lam h') ++
             (chainToAnc T k (T.parent v)).flatMap fun y =>
              if hy_ns : y = sinkNode S sentinel then []
              else ((leftEdgesFrom S sentinel y).erase (D.edge y hy_ns)).flatMap
                (lEdgeOut S sentinel lam (h' + (lWeight D v - lWeight D y))))) := by
        rw [List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      exact hstep1.trans hcomm

/-- For the CSR-first default choice, erasing the default edge is literally `.drop 1`. -/
theorem rightEdgesFrom_erase_csrDefault {S : List ℕ} {sentinel : ℕ}
    {u : Fin (numNodes S sentinel)} (hns : u ≠ sinkNode S sentinel) :
    (rightEdgesFrom S sentinel u).erase ((csrRightDefault S sentinel).edge u hns) =
      (rightEdgesFrom S sentinel u).drop 1 := by
  have hlen : 2 ≤ (rightEdgesFrom S sentinel u).length := outDegRight_ge_two hns
  cases h : rightEdgesFrom S sentinel u with
  | nil => rw [h] at hlen; simp at hlen
  | cons a rest =>
    unfold csrRightDefault; dsimp only
    simp [h]

/-- Symmetric `.drop 1` identity for the CSR-first left default choice. -/
theorem leftEdgesFrom_erase_csrDefault {S : List ℕ} {sentinel : ℕ}
    {v : Fin (numNodes S sentinel)} (hns : v ≠ sinkNode S sentinel) :
    (leftEdgesFrom S sentinel v).erase ((csrLeftDefault S sentinel).edge v hns) =
      (leftEdgesFrom S sentinel v).drop 1 := by
  have hlen : 2 ≤ (leftEdgesFrom S sentinel v).length := outDegLeft_ge_two hns
  cases h : leftEdgesFrom S sentinel v with
  | nil => rw [h] at hlen; simp at hlen
  | cons a rest =>
    unfold csrLeftDefault; dsimp only
    simp [h]

end Papers.arxiv_2606_31030.Enumerator
