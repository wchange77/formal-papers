module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.Problem
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Extended Longest Directed Distance, Transitive Reduction, and LDD Attention

Formalization of extended longest directed distances (LDD), directed path bounds, transitive
reduction ("eliminated graph"), folded LDD biases, and LDD-bucketed attention masks from
*A Learning Method with Gap-Aware Generation for Heterogeneous DAG Scheduling*
(`arXiv:2603.23249v2`):

## Main declarations

- `Papers.arxiv_2603_23249.ExtendedLDD`, `Papers.arxiv_2603_23249.IsDirectedPath`,
  `Papers.arxiv_2603_23249.arrowWalkEquivDirectedPath`,
  `Papers.arxiv_2603_23249.exists_isDirectedPath_length_iff_exists_arrowWalk`
- `Papers.arxiv_2603_23249.longestDirectedPathLen`,
  `Papers.arxiv_2603_23249.longestDirectedPathLen_spec`,
  `Papers.arxiv_2603_23249.eqvGen_adj_iff_reachable_toSimpleGraphInclusive`,
  `Papers.arxiv_2603_23249.longestDirectedDist`,
  `Papers.arxiv_2603_23249.longestDirectedDist_self`,
  `Papers.arxiv_2603_23249.longestDirectedDist_eq_ofInt_one_iff`,
  `Papers.arxiv_2603_23249.longestDirectedDist_eq_ofInt_neg_one_iff`
- `Papers.arxiv_2603_23249.eliminatedDigraph`, `Papers.arxiv_2603_23249.eliminatedProblem`,
  `Papers.arxiv_2603_23249.reflTransGen_eliminatedDigraph_iff`,
  `Papers.arxiv_2603_23249.eqvGen_eliminatedDigraph_iff`,
  `Papers.arxiv_2603_23249.longestDirectedPathLen_eliminatedDigraph`,
  `Papers.arxiv_2603_23249.longestDirectedDist_eliminatedDigraph`,
  `Papers.arxiv_2603_23249.eliminatedProblem_isWellFormed`,
  `Papers.arxiv_2603_23249.eliminatedProblem_isFeasibleSchedule_iff`,
  `Papers.arxiv_2603_23249.eliminatedProblem_makespan`
- `Papers.arxiv_2603_23249.foldedLDD`, `Papers.arxiv_2603_23249.lddBiasIndex`,
  `Papers.arxiv_2603_23249.lddBias`, `Papers.arxiv_2603_23249.lddBias_eliminatedDigraph`,
  `Papers.arxiv_2603_23249.lddMaskBucket`,
  `Papers.arxiv_2603_23249.lddHeadBucket`, `Papers.arxiv_2603_23249.lddHeadUnmasked`,
  `Papers.arxiv_2603_23249.eliminatedDigraph_lddHeadUnmasked`,
  `Papers.arxiv_2603_23249.card_filter_lddHeadBucket_eq`

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 4.3 (lines 790–801) & Appendix F.1 (lines 1815–1818): `ExtendedLDD`,
    `IsDirectedPath`, `longestDirectedPathLen`, `longestDirectedDist`, `eliminatedProblem`,
    `longestDirectedPathLen_eliminatedDigraph`, `longestDirectedDist_eliminatedDigraph`.
  - Appendix F.1 (lines 1839–1845): `lddMaskBucket`, `lddHeadBucket`,
    `lddHeadUnmasked`, `eliminatedDigraph_lddHeadUnmasked`, `card_filter_lddHeadBucket_eq`.
  - Appendix F.1 (lines 1846–1856): `foldedLDD`, `lddBiasIndex`, `lddBias`,
    `lddBias_eliminatedDigraph`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

section DirectedPathsAndArrowWalk

variable {V : Type*}

/-- Extended longest directed distance: `.ofInt z` for directed reachability, `.posInf` for
undirected-only connectivity, and `.negInf` for disconnected vertices. -/
inductive ExtendedLDD where
  | ofInt (z : ℤ)
  | posInf
  | negInf
  deriving DecidableEq, Repr

/-- `IsDirectedPath D u v p` holds when `u :: p` is a directed chain in `D` ending at `v`. -/
def IsDirectedPath (D : Digraph V) (u v : V) (p : List V) : Prop :=
  List.IsChain D.Adj (u :: p) ∧ (u :: p).getLast (List.cons_ne_nil u p) = v

/-- Definitional unfolding of `IsDirectedPath`. -/
lemma isDirectedPath_def (D : Digraph V) (u v : V) (p : List V) :
    IsDirectedPath D u v p =
      (List.IsChain D.Adj (u :: p) ∧ (u :: p).getLast (List.cons_ne_nil u p) = v) := by rfl

/-- Characterization of `IsDirectedPath`. -/
@[grind =] theorem isDirectedPath_iff {D : Digraph V} {u v : V} {p : List V} :
    IsDirectedPath D u v p ↔
      List.IsChain D.Adj (u :: p) ∧ (u :: p).getLast (List.cons_ne_nil u p) = v := by rfl

/-- An empty step list `[]` forms a directed path from `u` to `v` iff `u = v`. -/
@[simp] theorem isDirectedPath_nil {D : Digraph V} {u v : V} :
    IsDirectedPath D u v [] ↔ u = v := by simp [isDirectedPath_def]

/-- A nonempty step list `w :: q` forms a directed path from `u` to `v` iff `D.Adj u w` and
`IsDirectedPath D w v q`. -/
@[simp] theorem isDirectedPath_cons {D : Digraph V} {u v w : V} {q : List V} :
    IsDirectedPath D u v (w :: q) ↔ D.Adj u w ∧ IsDirectedPath D w v q := by
  simp [isDirectedPath_def, List.isChain_cons_cons, and_assoc]

/-- Concatenating directed paths `p₁` (`u ↝ z`) and `p₂` (`z ↝ v`) gives `p₁ ++ p₂`. -/
theorem IsDirectedPath.append {D : Digraph V} {u z v : V} {p₁ p₂ : List V}
    (hp₁ : IsDirectedPath D u z p₁) (hp₂ : IsDirectedPath D z v p₂) :
    IsDirectedPath D u v (p₁ ++ p₂) := by
  induction p₁ generalizing u with
  | nil => obtain rfl := isDirectedPath_nil.mp hp₁; simpa using hp₂
  | cons w q ih =>
    obtain ⟨hadj, hq⟩ := isDirectedPath_cons.mp hp₁
    exact isDirectedPath_cons.mpr ⟨hadj, ih hq⟩

/-- Any directed path from `u` to `v` witnesses `Relation.ReflTransGen D.Adj u v`. -/
theorem IsDirectedPath.reflTransGen {D : Digraph V} {u v : V} {p : List V}
    (hp : IsDirectedPath D u v p) : Relation.ReflTransGen D.Adj u v := by
  induction p generalizing u with
  | nil => rw [isDirectedPath_nil.mp hp]
  | cons w q ih => obtain ⟨hadj, hq⟩ := isDirectedPath_cons.mp hp; exact .head hadj (ih hq)

/-- Every `Relation.ReflTransGen D.Adj u v` witness is realized by a directed path `p`. -/
theorem exists_isDirectedPath_of_reflTransGen {D : Digraph V} {u v : V}
    (h : Relation.ReflTransGen D.Adj u v) : ∃ p : List V, IsDirectedPath D u v p := by
  induction h with
  | refl => exact ⟨[], isDirectedPath_nil.mpr rfl⟩
  | tail _ hxy ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨p ++ [_], hp.append (isDirectedPath_cons.mpr ⟨hxy, isDirectedPath_nil.mpr rfl⟩)⟩

/-- A nonempty directed path witnesses `Relation.TransGen D.Adj u v`. -/
theorem IsDirectedPath.transGen_of_ne_nil {D : Digraph V} {u v : V} {p : List V}
    (hp : IsDirectedPath D u v p) (hne : p ≠ []) : Relation.TransGen D.Adj u v := by
  cases p with
  | nil => exact absurd rfl hne
  | cons w q => obtain ⟨hadj, hq⟩ := isDirectedPath_cons.mp hp; exact .head' hadj hq.reflTransGen

/-- Every `Relation.TransGen D.Adj u v` witness is realized by a nonempty directed path `p`. -/
theorem exists_isDirectedPath_ne_nil_of_transGen {D : Digraph V} {u v : V}
    (h : Relation.TransGen D.Adj u v) : ∃ p : List V, IsDirectedPath D u v p ∧ p ≠ [] := by
  obtain ⟨w, hadj, hreach⟩ := Relation.TransGen.head'_iff.mp h
  obtain ⟨q, hq⟩ := exists_isDirectedPath_of_reflTransGen hreach
  exact ⟨w :: q, isDirectedPath_cons.mpr ⟨hadj, hq⟩, List.cons_ne_nil w q⟩

/-- Every vertex in `p` of a directed path from `u` is strictly reachable from `u`. -/
theorem IsDirectedPath.transGen_of_mem {D : Digraph V} {u v x : V} {p : List V}
    (hp : IsDirectedPath D u v p) (hx : x ∈ p) : Relation.TransGen D.Adj u x := by
  induction p generalizing u with
  | nil => simp at hx
  | cons w q ih =>
    obtain ⟨hadj, hq⟩ := isDirectedPath_cons.mp hp
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact .single hadj
    · exact (Relation.TransGen.single hadj).trans (ih hq hx')

/-- In an acyclic digraph `D`, `u :: p` has no duplicate vertices. -/
theorem IsDirectedPath.nodup {D : Digraph V} (hacyc : D.IsAcyclic) {u v : V} {p : List V}
    (hp : IsDirectedPath D u v p) : (u :: p).Nodup := by
  induction p generalizing u with
  | nil => exact List.nodup_singleton u
  | cons w q ih =>
    obtain ⟨_, hq⟩ := isDirectedPath_cons.mp hp
    exact List.nodup_cons.mpr ⟨fun hu ↦ hacyc u (hp.transGen_of_mem hu), ih hq⟩

/-- In a finite acyclic digraph `D`, every directed path `p` has length `< Fintype.card V`. -/
theorem IsDirectedPath.length_lt_card [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic)
    {u v : V} {p : List V} (hp : IsDirectedPath D u v p) : p.length < Fintype.card V := by
  have hle : (u :: p).length ≤ Fintype.card V := (hp.nodup hacyc).length_le_card
  simp only [List.length_cons] at hle; omega

private noncomputable def walkListEquivDirectedPath (D : Digraph V) (u v : V) :
    {l : List V // l.IsChain D.Adj ∧ l.head? = some u ∧ l.getLast? = some v} ≃
      {p : List V // IsDirectedPath D u v p} where
  toFun
    | ⟨[], _, hhead, _⟩ => by simp at hhead
    | ⟨a :: p, hchain, hhead, hlast⟩ =>
      ⟨p, by
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a p)] at hlast
        exact isDirectedPath_iff.mpr ⟨hchain, Option.some.inj hlast⟩⟩
  invFun p :=
    ⟨u :: p.1, p.2.1, rfl, by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil u p.1), p.2.2]⟩
  left_inv := by
    rintro ⟨_ | ⟨a, p⟩, _, hhead, _⟩
    · simp at hhead
    · simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead; rfl
  right_inv := by rintro ⟨_, _⟩; rfl

private lemma walkListEquivDirectedPath_apply_coe (D : Digraph V) (u v : V)
    (l : {l : List V // l.IsChain D.Adj ∧ l.head? = some u ∧ l.getLast? = some v}) :
    (walkListEquivDirectedPath D u v l : List V) = l.1.tail := by
  rcases l with ⟨_ | ⟨a, p⟩, _, hhead, _⟩
  · simp at hhead
  · rfl

/-- Canonical equivalence between `TauCeti.ArrowWalk D.AdjHom u v` and directed paths
`{p : List V // IsDirectedPath D u v p}` via `Digraph.arrowWalkEquiv`. -/
noncomputable def arrowWalkEquivDirectedPath (D : Digraph V) (u v : V) :
    TauCeti.ArrowWalk D.AdjHom u v ≃ {p : List V // IsDirectedPath D u v p} :=
  (Digraph.arrowWalkEquiv D u v).trans (walkListEquivDirectedPath D u v)

/-- The step list of `arrowWalkEquivDirectedPath D u v w` is `w.vertices.tail`. -/
@[simp] theorem arrowWalkEquivDirectedPath_apply_coe (D : Digraph V) (u v : V)
    (w : TauCeti.ArrowWalk D.AdjHom u v) :
    (arrowWalkEquivDirectedPath D u v w : List V) = w.vertices.tail := by
  rw [arrowWalkEquivDirectedPath, Equiv.trans_apply, walkListEquivDirectedPath_apply_coe,
    Digraph.arrowWalkEquiv_apply_coe]

/-- The step length of `arrowWalkEquivDirectedPath D u v w` equals `w.length`. -/
theorem arrowWalkEquivDirectedPath_length (D : Digraph V) (u v : V)
    (w : TauCeti.ArrowWalk D.AdjHom u v) :
    (arrowWalkEquivDirectedPath D u v w).1.length = w.length := by
  rw [arrowWalkEquivDirectedPath_apply_coe,
    TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows w, List.tail_cons, List.length_map,
    TauCeti.ArrowWalk.length_arrows]

/-- The walk length of `(arrowWalkEquivDirectedPath D u v).symm p` equals `p.1.length`. -/
@[simp] theorem arrowWalkEquivDirectedPath_symm_length (D : Digraph V) (u v : V)
    (p : {p : List V // IsDirectedPath D u v p}) :
    ((arrowWalkEquivDirectedPath D u v).symm p).length = p.1.length := by
  have h := arrowWalkEquivDirectedPath_length D u v ((arrowWalkEquivDirectedPath D u v).symm p)
  rw [Equiv.apply_symm_apply] at h; exact h.symm

/-- Existence of a directed path of length `k` from `u` to `v` is equivalent to existence of a
`TauCeti.ArrowWalk D.AdjHom u v` of length `k`. -/
theorem exists_isDirectedPath_length_iff_exists_arrowWalk (D : Digraph V) (u v : V) (k : ℕ) :
    (∃ p : List V, IsDirectedPath D u v p ∧ p.length = k) ↔
      ∃ w : TauCeti.ArrowWalk D.AdjHom u v, w.length = k :=
  ⟨fun ⟨p, hp, h⟩ ↦ ⟨(arrowWalkEquivDirectedPath D u v).symm ⟨p, hp⟩, by simpa using h⟩,
   fun ⟨w, h⟩ ↦ ⟨(arrowWalkEquivDirectedPath D u v w).1, (arrowWalkEquivDirectedPath D u v w).2,
     by simpa [arrowWalkEquivDirectedPath_length] using h⟩⟩

end DirectedPathsAndArrowWalk

section LongestDirectedDistance

variable {V : Type*}

/-- Maximum step length over directed paths from `u` to `v` bounded by `Fintype.card V`. -/
noncomputable def longestDirectedPathLen [Fintype V] (D : Digraph V) (u v : V) : ℕ :=
  sSup {k : ℕ | k ≤ Fintype.card V ∧ ∃ p : List V, IsDirectedPath D u v p ∧ p.length = k}

/-- Definitional unfolding of `longestDirectedPathLen`. -/
lemma longestDirectedPathLen_def [Fintype V] (D : Digraph V) (u v : V) :
    longestDirectedPathLen D u v =
      sSup {k : ℕ | k ≤ Fintype.card V ∧ ∃ p : List V, IsDirectedPath D u v p ∧ p.length = k} :=
  by rfl

/-- Characterization of `longestDirectedPathLen` via `TauCeti.ArrowWalk` lengths. -/
theorem longestDirectedPathLen_eq_sSup_arrowWalk [Fintype V] (D : Digraph V) (u v : V) :
    longestDirectedPathLen D u v =
      sSup {k : ℕ | k ≤ Fintype.card V ∧
        ∃ w : TauCeti.ArrowWalk D.AdjHom u v, w.length = k} := by
  rw [longestDirectedPathLen_def]; congr 1; ext k
  simp [exists_isDirectedPath_length_iff_exists_arrowWalk]

private lemma bddAbove_pathLengths [Fintype V] (D : Digraph V) (u v : V) :
    BddAbove {k : ℕ | k ≤ Fintype.card V ∧ ∃ p : List V, IsDirectedPath D u v p ∧ p.length = k} :=
  ⟨Fintype.card V, fun _ hk ↦ hk.1⟩

/-- When `u` does not reach `v`, `longestDirectedPathLen D u v` is `0`. -/
theorem longestDirectedPathLen_eq_zero_of_not_reflTransGen [Fintype V] (D : Digraph V) {u v : V}
    (hn : ¬ Relation.ReflTransGen D.Adj u v) : longestDirectedPathLen D u v = 0 := by
  have hemp : {k : ℕ | k ≤ Fintype.card V ∧
      ∃ p : List V, IsDirectedPath D u v p ∧ p.length = k} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ p hp _; exact hn hp.reflTransGen
  rw [longestDirectedPathLen_def, hemp]; exact csSup_empty

/-- In a finite acyclic digraph `D`, whenever `u` reaches `v`, `longestDirectedPathLen D u v` is
attained and upper-bounds every directed path length from `u` to `v`. -/
theorem longestDirectedPathLen_spec [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) {u v : V}
    (hreach : Relation.ReflTransGen D.Adj u v) :
    (∃ p : List V, IsDirectedPath D u v p ∧ p.length = longestDirectedPathLen D u v) ∧
      (∀ p : List V, IsDirectedPath D u v p → p.length ≤ longestDirectedPathLen D u v) := by
  obtain ⟨p₀, hp₀⟩ := exists_isDirectedPath_of_reflTransGen hreach
  have hne : {k : ℕ | k ≤ Fintype.card V ∧
      ∃ p : List V, IsDirectedPath D u v p ∧ p.length = k}.Nonempty :=
    ⟨p₀.length, (hp₀.length_lt_card hacyc).le, p₀, hp₀, rfl⟩
  exact ⟨(Nat.sSup_mem hne (bddAbove_pathLengths D u v)).2, fun p hp ↦
    le_csSup (bddAbove_pathLengths D u v) ⟨(hp.length_lt_card hacyc).le, p, hp, rfl⟩⟩

/-- Every directed path from `u` to `v` has length at most `longestDirectedPathLen D u v`. -/
theorem le_longestDirectedPathLen_of_isDirectedPath [Fintype V] {D : Digraph V}
    (hacyc : D.IsAcyclic) {u v : V} {p : List V} (hp : IsDirectedPath D u v p) :
    p.length ≤ longestDirectedPathLen D u v :=
  (longestDirectedPathLen_spec hacyc hp.reflTransGen).2 p hp

/-- In a finite acyclic digraph `D`, `longestDirectedPathLen D v v = 0`. -/
theorem longestDirectedPathLen_self [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) (v : V) :
    longestDirectedPathLen D v v = 0 := by
  obtain ⟨⟨p, hp, hlen⟩, _⟩ :=
    longestDirectedPathLen_spec hacyc (.refl : Relation.ReflTransGen D.Adj v v)
  cases p with
  | nil => exact hlen.symm
  | cons w q => exact absurd (hp.transGen_of_ne_nil (List.cons_ne_nil w q)) (hacyc v)

/-- In a finite acyclic digraph `D`, `longestDirectedPathLen D u v < Fintype.card V` when `u`
reaches `v`. -/
theorem longestDirectedPathLen_lt_card [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic)
    {u v : V} (hreach : Relation.ReflTransGen D.Adj u v) :
    longestDirectedPathLen D u v < Fintype.card V := by
  obtain ⟨⟨p, hp, hlen⟩, _⟩ := longestDirectedPathLen_spec hacyc hreach
  exact hlen ▸ hp.length_lt_card hacyc

private lemma longestDirectedPathLen_eq_one_iff [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic)
    (u v : V) :
    longestDirectedPathLen D u v = 1 ↔
      D.Adj u v ∧ ¬ ∃ z, Relation.TransGen D.Adj u z ∧ Relation.TransGen D.Adj z v := by
  constructor
  · intro hlen
    have hreach : Relation.ReflTransGen D.Adj u v := by
      by_contra hn; rw [longestDirectedPathLen_eq_zero_of_not_reflTransGen D hn] at hlen; omega
    obtain ⟨⟨p, hp, hp_len⟩, _⟩ := longestDirectedPathLen_spec hacyc hreach
    have hp1 : p.length = 1 := hp_len.trans hlen
    have hadj : D.Adj u v := by
      rcases p with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> simp at hp1
      obtain ⟨hadj', hw⟩ := isDirectedPath_cons.mp hp; exact (isDirectedPath_nil.mp hw) ▸ hadj'
    refine ⟨hadj, ?_⟩
    rintro ⟨z, huz, hzv⟩
    obtain ⟨p₁, hp₁, hne₁⟩ := exists_isDirectedPath_ne_nil_of_transGen huz
    obtain ⟨p₂, hp₂, hne₂⟩ := exists_isDirectedPath_ne_nil_of_transGen hzv
    have hlen₁ : 1 ≤ p₁.length := List.length_pos_iff.mpr hne₁
    have hlen₂ : 1 ≤ p₂.length := List.length_pos_iff.mpr hne₂
    have hcat := le_longestDirectedPathLen_of_isDirectedPath hacyc (hp₁.append hp₂)
    rw [List.length_append, hlen] at hcat; omega
  · rintro ⟨hadj, hno⟩
    have hge1 : 1 ≤ longestDirectedPathLen D u v := by
      simpa using le_longestDirectedPathLen_of_isDirectedPath hacyc
        (isDirectedPath_cons.mpr ⟨hadj, isDirectedPath_nil.mpr rfl⟩)
    obtain ⟨⟨p, hp, hp_len⟩, _⟩ := longestDirectedPathLen_spec hacyc (.single hadj)
    rcases p with _ | ⟨w, _ | ⟨w₂, q'⟩⟩
    · simp at hp_len; omega
    · simp only [List.length_cons, List.length_nil] at hp_len; exact hp_len.symm
    · obtain ⟨hadj₁, hq⟩ := isDirectedPath_cons.mp hp
      exact absurd ⟨w, .single hadj₁, hq.transGen_of_ne_nil (List.cons_ne_nil w₂ q')⟩ hno

/-- Equivalence between `Relation.EqvGen D.Adj u v` and reachability in
`D.toSimpleGraphInclusive`. -/
theorem eqvGen_adj_iff_reachable_toSimpleGraphInclusive (D : Digraph V) (u v : V) :
    Relation.EqvGen D.Adj u v ↔ D.toSimpleGraphInclusive.Reachable u v := by
  have hadj : (fun x y : V ↦ Nonempty (D.AdjHom x y)) = D.Adj := by
    ext x y; exact Digraph.nonempty_adjHom_iff
  have h1 : Relation.EqvGen D.Adj u v ↔
      Nonempty (@Quiver.Path (Quiver.Symmetrify V) (@Quiver.symmetrifyQuiver V ⟨D.AdjHom⟩) u v) :=
    by rw [← hadj]; exact (@Quiver.nonempty_path_symmetrify_iff_eqvGen V ⟨D.AdjHom⟩ u v).symm
  have h2 : Nonempty (@Quiver.Path (Quiver.Symmetrify V)
        (@Quiver.symmetrifyQuiver V ⟨D.AdjHom⟩) u v) ↔
      D.toSimpleGraphInclusive.Reachable u v := by
    rw [← Digraph.underlyingGraph_adjHom (D := D)]
    exact @TauCeti.Quiver.nonempty_path_symmetrify_iff_reachable V ⟨D.AdjHom⟩ u v
  exact h1.trans h2

/-- Extended longest directed distance `d_e(u, v)` on a finite digraph `D`. -/
noncomputable def longestDirectedDist [Fintype V] (D : Digraph V) (u v : V) : ExtendedLDD :=
  @ite ExtendedLDD (Relation.ReflTransGen D.Adj u v) (Classical.propDecidable _)
    (.ofInt (longestDirectedPathLen D u v : ℤ))
    (@ite ExtendedLDD (Relation.ReflTransGen D.Adj v u) (Classical.propDecidable _)
      (.ofInt (-(longestDirectedPathLen D v u : ℤ)))
      (@ite ExtendedLDD (Relation.EqvGen D.Adj u v) (Classical.propDecidable _)
        .posInf .negInf))

/-- Definitional unfolding of `longestDirectedDist`. -/
lemma longestDirectedDist_def [Fintype V] (D : Digraph V) (u v : V) :
    longestDirectedDist D u v =
      @ite ExtendedLDD (Relation.ReflTransGen D.Adj u v) (Classical.propDecidable _)
        (.ofInt (longestDirectedPathLen D u v : ℤ))
        (@ite ExtendedLDD (Relation.ReflTransGen D.Adj v u) (Classical.propDecidable _)
          (.ofInt (-(longestDirectedPathLen D v u : ℤ)))
          (@ite ExtendedLDD (Relation.EqvGen D.Adj u v) (Classical.propDecidable _)
            .posInf .negInf)) := by rfl

/-- Evaluation of `longestDirectedDist` when `u` reaches `v`. -/
theorem longestDirectedDist_of_reflTransGen [Fintype V] (D : Digraph V) {u v : V}
    (h : Relation.ReflTransGen D.Adj u v) :
    longestDirectedDist D u v = .ofInt (longestDirectedPathLen D u v : ℤ) := by
  rw [longestDirectedDist_def]; split_ifs; rfl

/-- Evaluation of `longestDirectedDist` when `u` does not reach `v` and `v` reaches `u`. -/
theorem longestDirectedDist_of_not_reflTransGen_of_rev [Fintype V] (D : Digraph V) {u v : V}
    (h1 : ¬ Relation.ReflTransGen D.Adj u v) (h2 : Relation.ReflTransGen D.Adj v u) :
    longestDirectedDist D u v = .ofInt (-(longestDirectedPathLen D v u : ℤ)) := by
  rw [longestDirectedDist_def]; split_ifs; rfl

/-- Evaluation of `longestDirectedDist` on incomparable vertices in the same component. -/
theorem longestDirectedDist_of_eqvGen [Fintype V] (D : Digraph V) {u v : V}
    (h1 : ¬ Relation.ReflTransGen D.Adj u v) (h2 : ¬ Relation.ReflTransGen D.Adj v u)
    (h3 : Relation.EqvGen D.Adj u v) : longestDirectedDist D u v = .posInf := by
  rw [longestDirectedDist_def]; split_ifs; rfl

private lemma eqvGen_of_reflTransGen {r : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen r u v) : Relation.EqvGen r u v := by
  induction h with
  | refl => exact .refl _
  | tail _ hadj ih => exact .trans _ _ _ ih (.rel _ _ hadj)

/-- Evaluation of `longestDirectedDist` on disconnected vertices. -/
theorem longestDirectedDist_of_not_eqvGen [Fintype V] (D : Digraph V) {u v : V}
    (h3 : ¬ Relation.EqvGen D.Adj u v) : longestDirectedDist D u v = .negInf := by
  have h1 : ¬ Relation.ReflTransGen D.Adj u v := fun h ↦ h3 (eqvGen_of_reflTransGen h)
  have h2 : ¬ Relation.ReflTransGen D.Adj v u := fun h ↦ h3 (eqvGen_of_reflTransGen h).symm
  rw [longestDirectedDist_def]; split_ifs; rfl

/-- Characterization of `longestDirectedDist D u v = .posInf` via `D.toSimpleGraphInclusive`. -/
theorem longestDirectedDist_eq_posInf_iff [Fintype V] (D : Digraph V) (u v : V) :
    longestDirectedDist D u v = .posInf ↔
      ¬ Relation.ReflTransGen D.Adj u v ∧ ¬ Relation.ReflTransGen D.Adj v u ∧
        D.toSimpleGraphInclusive.Reachable u v := by
  rw [← eqvGen_adj_iff_reachable_toSimpleGraphInclusive]
  by_cases huv : Relation.ReflTransGen D.Adj u v
  · simp [longestDirectedDist_of_reflTransGen D huv, huv]
  · by_cases hvu : Relation.ReflTransGen D.Adj v u
    · simp [longestDirectedDist_of_not_reflTransGen_of_rev D huv hvu, hvu]
    · by_cases heqv : Relation.EqvGen D.Adj u v
      · simp [longestDirectedDist_of_eqvGen D huv hvu heqv, huv, hvu, heqv]
      · simp [longestDirectedDist_of_not_eqvGen D heqv, heqv]

/-- Characterization of `longestDirectedDist D u v = .negInf` via `D.toSimpleGraphInclusive`. -/
theorem longestDirectedDist_eq_negInf_iff [Fintype V] (D : Digraph V) (u v : V) :
    longestDirectedDist D u v = .negInf ↔ ¬ D.toSimpleGraphInclusive.Reachable u v := by
  rw [← eqvGen_adj_iff_reachable_toSimpleGraphInclusive]
  by_cases heqv : Relation.EqvGen D.Adj u v
  · constructor
    · intro hdist; exfalso
      by_cases huv : Relation.ReflTransGen D.Adj u v
      · rw [longestDirectedDist_of_reflTransGen D huv] at hdist; cases hdist
      · by_cases hvu : Relation.ReflTransGen D.Adj v u
        · rw [longestDirectedDist_of_not_reflTransGen_of_rev D huv hvu] at hdist; cases hdist
        · rw [longestDirectedDist_of_eqvGen D huv hvu heqv] at hdist; cases hdist
    · intro hne; exact absurd heqv hne
  · simp [longestDirectedDist_of_not_eqvGen D heqv, heqv]

/-- In a finite acyclic digraph `D`, `longestDirectedDist D v v = .ofInt 0`. -/
theorem longestDirectedDist_self [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) (v : V) :
    longestDirectedDist D v v = .ofInt 0 := by
  rw [longestDirectedDist_of_reflTransGen D .refl, longestDirectedPathLen_self hacyc,
    Nat.cast_zero]

/-- In a finite acyclic digraph `D`, `longestDirectedDist D u v = .ofInt 1` iff `(u, v)` is an
edge of `D` with no directed path of length `≥ 2` from `u` to `v`. -/
theorem longestDirectedDist_eq_ofInt_one_iff [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic)
    (u v : V) :
    longestDirectedDist D u v = .ofInt 1 ↔
      D.Adj u v ∧ ¬ ∃ z, Relation.TransGen D.Adj u z ∧ Relation.TransGen D.Adj z v := by
  rw [← longestDirectedPathLen_eq_one_iff hacyc u v]
  by_cases huv : Relation.ReflTransGen D.Adj u v
  · rw [longestDirectedDist_of_reflTransGen D huv]; simp [ExtendedLDD.ofInt.injEq]
  · constructor
    · intro hdist
      by_cases hvu : Relation.ReflTransGen D.Adj v u
      · rw [longestDirectedDist_of_not_reflTransGen_of_rev D huv hvu] at hdist
        simp only [ExtendedLDD.ofInt.injEq] at hdist; omega
      · by_cases heqv : Relation.EqvGen D.Adj u v
        · rw [longestDirectedDist_of_eqvGen D huv hvu heqv] at hdist; cases hdist
        · rw [longestDirectedDist_of_not_eqvGen D heqv] at hdist; cases hdist
    · intro hlen; rw [longestDirectedPathLen_eq_zero_of_not_reflTransGen D huv] at hlen; omega

/-- In a finite acyclic digraph `D`, `longestDirectedDist D u v = .ofInt (-1)` iff `(v, u)` is
an edge of the transitive reduction of `D`. -/
theorem longestDirectedDist_eq_ofInt_neg_one_iff [Fintype V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (u v : V) :
    longestDirectedDist D u v = .ofInt (-1) ↔
      D.Adj v u ∧ ¬ ∃ z, Relation.TransGen D.Adj v z ∧ Relation.TransGen D.Adj z u := by
  rw [← longestDirectedPathLen_eq_one_iff hacyc v u]
  by_cases huv : Relation.ReflTransGen D.Adj u v
  · rw [longestDirectedDist_of_reflTransGen D huv]; simp only [ExtendedLDD.ofInt.injEq]
    constructor
    · intro h; omega
    · intro hlen
      have hvu : Relation.ReflTransGen D.Adj v u := by
        by_contra hn; rw [longestDirectedPathLen_eq_zero_of_not_reflTransGen D hn] at hlen; omega
      obtain rfl : u = v := hacyc.eq_of_reflTransGen huv hvu
      rw [longestDirectedPathLen_self hacyc] at hlen; omega
  · by_cases hvu : Relation.ReflTransGen D.Adj v u
    · rw [longestDirectedDist_of_not_reflTransGen_of_rev D huv hvu]
      simp only [ExtendedLDD.ofInt.injEq]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    · constructor
      · intro hdist
        by_cases heqv : Relation.EqvGen D.Adj u v
        · rw [longestDirectedDist_of_eqvGen D huv hvu heqv] at hdist; cases hdist
        · rw [longestDirectedDist_of_not_eqvGen D heqv] at hdist; cases hdist
      · intro hlen; rw [longestDirectedPathLen_eq_zero_of_not_reflTransGen D hvu] at hlen; omega

end LongestDirectedDistance

section TransitiveReduction

variable {V C : Type*} {r : ℕ}

/-- Transitive reduction ("eliminated graph") of a finite digraph `D`. -/
noncomputable def eliminatedDigraph [Fintype V] (D : Digraph V) : Digraph V :=
  ⟨fun u v ↦ longestDirectedDist D u v = .ofInt 1⟩

/-- Definitional unfolding of `eliminatedDigraph`. -/
lemma eliminatedDigraph_def [Fintype V] (D : Digraph V) :
    eliminatedDigraph D = ⟨fun u v ↦ longestDirectedDist D u v = .ofInt 1⟩ := by rfl

/-- Adjacency characterization of `eliminatedDigraph`. -/
@[simp, grind =] theorem eliminatedDigraph_adj [Fintype V] (D : Digraph V) (u v : V) :
    (eliminatedDigraph D).Adj u v ↔ longestDirectedDist D u v = .ofInt 1 := by rfl

/-- Every edge of `eliminatedDigraph D` is an edge of `D` when `D` is acyclic. -/
theorem eliminatedDigraph_le [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) :
    eliminatedDigraph D ≤ D := fun u v huv ↦
  ((longestDirectedDist_eq_ofInt_one_iff hacyc u v).mp ((eliminatedDigraph_adj D u v).mp huv)).1

/-- The transitive reduction `eliminatedDigraph D` of a finite acyclic digraph `D` is acyclic. -/
theorem eliminatedDigraph_isAcyclic [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) :
    (eliminatedDigraph D).IsAcyclic :=
  hacyc.anti (eliminatedDigraph_le hacyc)

private lemma lt_of_transGen_topo {D : Digraph V} {n : ℕ} (σ : V ≃ Fin n)
    (hσ : ∀ ⦃a b : V⦄, D.Adj a b → σ a < σ b) {a b : V} (hab : Relation.TransGen D.Adj a b) :
    (σ a).1 < (σ b).1 := by
  induction hab with
  | single hadj => exact hσ hadj
  | tail _ hbc ih => exact lt_trans ih (hσ hbc)

/-- Transitive reachability in `eliminatedDigraph D` coincides with that in `D`. -/
theorem transGen_eliminatedDigraph_iff [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic)
    (u v : V) :
    Relation.TransGen (eliminatedDigraph D).Adj u v ↔ Relation.TransGen D.Adj u v := by
  refine ⟨fun h ↦ Relation.TransGen.mono (eliminatedDigraph_le hacyc) u v h, fun huv ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  have hstrong : ∀ k : ℕ, ∀ a b : V, (σ b).1 - (σ a).1 = k → Relation.TransGen D.Adj a b →
      Relation.TransGen (eliminatedDigraph D).Adj a b := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a b hdiff hab
      by_cases he : longestDirectedDist D a b = .ofInt 1
      · exact .single ((eliminatedDigraph_adj D a b).mpr he)
      · have hsplit : ∃ z : V, Relation.TransGen D.Adj a z ∧ Relation.TransGen D.Adj z b := by
          by_cases hadj : D.Adj a b
          · by_contra hno
            exact he ((longestDirectedDist_eq_ofInt_one_iff hacyc a b).mpr ⟨hadj, hno⟩)
          · obtain ⟨z, haz, hzb⟩ := Relation.TransGen.head'_iff.mp hab
            rcases Relation.ReflTransGen.cases_head hzb with rfl | ⟨w, hzw, hwb⟩
            · exact absurd haz hadj
            · exact ⟨z, .single haz, Relation.TransGen.head' hzw hwb⟩
        obtain ⟨z, haz, hzb⟩ := hsplit
        have hlt₁ : (σ a).1 < (σ z).1 := lt_of_transGen_topo σ hσ haz
        have hlt₂ : (σ z).1 < (σ b).1 := lt_of_transGen_topo σ hσ hzb
        exact (ih _ (by omega) a z rfl haz).trans (ih _ (by omega) z b rfl hzb)
  exact hstrong ((σ v).1 - (σ u).1) u v rfl huv

/-- Scheduling instance obtained from `P` by replacing `P.dag` with its transitive reduction. -/
noncomputable def eliminatedProblem [Fintype V] (P : Problem V C r) : Problem V C r where
  dag := ⟨fun u v ↦ longestDirectedDist P.dag u v = .ofInt 1⟩
  baseTime := P.baseTime
  demand := P.demand
  capacity := P.capacity
  compat := P.compat

/-- Definitional unfolding of `eliminatedProblem`. -/
lemma eliminatedProblem_def [Fintype V] (P : Problem V C r) :
    eliminatedProblem P =
      { dag := ⟨fun u v ↦ longestDirectedDist P.dag u v = .ofInt 1⟩
        baseTime := P.baseTime, demand := P.demand, capacity := P.capacity, compat := P.compat } :=
  by rfl

/-- Dependency adjacency in `eliminatedProblem P`. -/
@[simp, grind =] theorem eliminatedProblem_dag_adj [Fintype V] (P : Problem V C r) (u v : V) :
    (eliminatedProblem P).dag.Adj u v ↔ longestDirectedDist P.dag u v = .ofInt 1 := by rfl

/-- Base processing times are unchanged in `eliminatedProblem P`. -/
@[simp, grind =] theorem eliminatedProblem_baseTime [Fintype V] (P : Problem V C r) :
    (eliminatedProblem P).baseTime = P.baseTime := by rfl

/-- Resource demands are unchanged in `eliminatedProblem P`. -/
@[simp, grind =] theorem eliminatedProblem_demand [Fintype V] (P : Problem V C r) :
    (eliminatedProblem P).demand = P.demand := by rfl

/-- Pool capacities are unchanged in `eliminatedProblem P`. -/
@[simp, grind =] theorem eliminatedProblem_capacity [Fintype V] (P : Problem V C r) :
    (eliminatedProblem P).capacity = P.capacity := by rfl

/-- Task-pool compatibilities are unchanged in `eliminatedProblem P`. -/
@[simp, grind =] theorem eliminatedProblem_compat [Fintype V] (P : Problem V C r) :
    (eliminatedProblem P).compat = P.compat := by rfl

/-- Actual processing times are unchanged in `eliminatedProblem P`. -/
@[simp] theorem eliminatedProblem_actualTime [Fintype V] (P : Problem V C r) (v : V) (c : C) :
    (eliminatedProblem P).actualTime v c = P.actualTime v c := by simp [Problem.actualTime_def]

/-- Task completion times are unchanged in `eliminatedProblem P`. -/
@[simp] theorem eliminatedProblem_endTime [Fintype V] (P : Problem V C r)
    (x : Schedule V C) (v : V) :
    Schedule.endTime (eliminatedProblem P) x v = Schedule.endTime P x v := by
  simp [Schedule.endTime_def]

/-- Active running task sets are unchanged in `eliminatedProblem P`. -/
@[simp] theorem eliminatedProblem_runningTasks [Fintype V] [DecidableEq C] (P : Problem V C r)
    (x : Schedule V C) (τ : ℝ) (c : C) :
    runningTasks (eliminatedProblem P) x τ c = runningTasks P x τ c := by
  ext v; simp [mem_runningTasks]

/-- Makespan of any schedule `x` is unchanged in `eliminatedProblem P`. -/
@[simp] theorem eliminatedProblem_makespan [Fintype V] (P : Problem V C r) (x : Schedule V C) :
    makespan (eliminatedProblem P) x = makespan P x := by
  have h : Schedule.endTime (eliminatedProblem P) x = Schedule.endTime P x :=
    funext (eliminatedProblem_endTime P x)
  simp only [makespan_def, h]

/-- Transitive reduction preserves well-formedness of a scheduling instance. -/
theorem eliminatedProblem_isWellFormed [Fintype V] {P : Problem V C r} (hP : P.IsWellFormed) :
    (eliminatedProblem P).IsWellFormed :=
  ⟨eliminatedDigraph_isAcyclic hP.isAcyclic, hP.baseTime_pos, hP.demand_nonneg,
    hP.capacity_nonneg, hP.compat_nonneg⟩

private lemma transGen_eliminated_le [Fintype V] [DecidableEq C] {P : Problem V C r}
    (hP : P.IsWellFormed) {x : Schedule V C} (hx : IsFeasibleSchedule (eliminatedProblem P) x)
    {u v : V} (hpath : Relation.TransGen (eliminatedDigraph P.dag).Adj u v) :
    x.endTime P u ≤ x.start v := by
  induction hpath with
  | single h1 =>
    rw [← eliminatedProblem_endTime P x u]
    exact hx.prec
      ((eliminatedProblem_dag_adj P _ _).mpr ((eliminatedDigraph_adj P.dag _ _).mp h1))
  | @tail w z _ hwz ih =>
    have h2 := hx.prec ((eliminatedProblem_dag_adj P w z).mpr
      ((eliminatedDigraph_adj P.dag w z).mp hwz))
    have hact := P.actualTime_pos (hP.baseTime_pos w) (hx.compat_pos w)
    rw [Schedule.endTime_def, eliminatedProblem_actualTime] at h2
    rw [Schedule.endTime_def] at ih ⊢; linarith

/-- Schedule feasibility invariance under transitive reduction on any well-formed `P`. -/
theorem eliminatedProblem_isFeasibleSchedule_iff [Fintype V] [DecidableEq C] {P : Problem V C r}
    (hP : P.IsWellFormed) (x : Schedule V C) :
    IsFeasibleSchedule (eliminatedProblem P) x ↔ IsFeasibleSchedule P x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · refine ⟨fun u v hadj ↦ ?_, ?_, hx.compat_pos, hx.start_nonneg⟩
    · exact transGen_eliminated_le hP hx
        ((transGen_eliminatedDigraph_iff hP.isAcyclic u v).mpr (.single hadj))
    · intro τ hτ c l; simpa using hx.cap hτ c l
  · refine ⟨fun u v hadj ↦ ?_, ?_, hx.compat_pos, hx.start_nonneg⟩
    · rw [eliminatedProblem_endTime]
      exact hx.prec (eliminatedDigraph_le hP.isAcyclic ((eliminatedProblem_dag_adj P u v).mp hadj))
    · intro τ hτ c l; simpa using hx.cap hτ c l

/-- Directed reachability in `eliminatedDigraph D` coincides with that in `D`. -/
theorem reflTransGen_eliminatedDigraph_iff [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic)
    (u v : V) :
    Relation.ReflTransGen (eliminatedDigraph D).Adj u v ↔ Relation.ReflTransGen D.Adj u v := by
  rw [Relation.reflTransGen_iff_eq_or_transGen, Relation.reflTransGen_iff_eq_or_transGen,
    transGen_eliminatedDigraph_iff hacyc]

/-- Undirected reachability in `eliminatedDigraph D` coincides with that in `D`. -/
theorem eqvGen_eliminatedDigraph_iff [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic)
    (u v : V) :
    Relation.EqvGen (eliminatedDigraph D).Adj u v ↔ Relation.EqvGen D.Adj u v := by
  refine ⟨Relation.EqvGen.mono (eliminatedDigraph_le hacyc) u v, fun huv ↦ ?_⟩
  induction huv with
  | rel x y hxy =>
    exact eqvGen_of_reflTransGen
      ((transGen_eliminatedDigraph_iff hacyc x y).mpr (.single hxy)).to_reflTransGen
  | refl x => exact .refl x
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

private lemma isDirectedPath_mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {u v : V} {p : List V}
    (hp : IsDirectedPath D₁ u v p) : IsDirectedPath D₂ u v p := by
  induction p generalizing u with
  | nil => exact isDirectedPath_nil.mpr (isDirectedPath_nil.mp hp)
  | cons w q ih =>
    obtain ⟨hadj, hq⟩ := isDirectedPath_cons.mp hp
    exact isDirectedPath_cons.mpr ⟨hle hadj, ih hq⟩

private lemma exists_isDirectedPath_eliminated_ge_length [Fintype V] {D : Digraph V}
    (hacyc : D.IsAcyclic) {u v : V} {p : List V} (hp : IsDirectedPath D u v p) :
    ∃ q : List V, IsDirectedPath (eliminatedDigraph D) u v q ∧ p.length ≤ q.length := by
  induction p generalizing u with
  | nil =>
    obtain rfl := isDirectedPath_nil.mp hp
    exact ⟨[], isDirectedPath_nil.mpr rfl, le_rfl⟩
  | cons w p' ih =>
    obtain ⟨hadj, hp'⟩ := isDirectedPath_cons.mp hp
    obtain ⟨q₁, hq₁, hne₁⟩ := exists_isDirectedPath_ne_nil_of_transGen
      ((transGen_eliminatedDigraph_iff hacyc u w).mpr (.single hadj))
    obtain ⟨q₂, hq₂, hlen₂⟩ := ih hp'
    have hlen₁ : 1 ≤ q₁.length := List.length_pos_iff.mpr hne₁
    refine ⟨q₁ ++ q₂, hq₁.append hq₂, ?_⟩
    rw [List.length_cons, List.length_append]
    omega

/-- Longest directed path length in `eliminatedDigraph D` equals that in `D`. -/
theorem longestDirectedPathLen_eliminatedDigraph [Fintype V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (u v : V) :
    longestDirectedPathLen (eliminatedDigraph D) u v = longestDirectedPathLen D u v := by
  refine le_antisymm ?_ ?_
  · by_cases hreach : Relation.ReflTransGen (eliminatedDigraph D).Adj u v
    · obtain ⟨⟨p, hp, hlen⟩, _⟩ :=
        longestDirectedPathLen_spec (eliminatedDigraph_isAcyclic hacyc) hreach
      rw [← hlen]
      exact le_longestDirectedPathLen_of_isDirectedPath hacyc
        (isDirectedPath_mono (eliminatedDigraph_le hacyc) hp)
    · rw [longestDirectedPathLen_eq_zero_of_not_reflTransGen _ hreach]
      exact Nat.zero_le _
  · by_cases hreach : Relation.ReflTransGen D.Adj u v
    · obtain ⟨⟨p, hp, hlen⟩, _⟩ := longestDirectedPathLen_spec hacyc hreach
      obtain ⟨q, hq, hle⟩ := exists_isDirectedPath_eliminated_ge_length hacyc hp
      rw [← hlen]
      exact hle.trans (le_longestDirectedPathLen_of_isDirectedPath
        (eliminatedDigraph_isAcyclic hacyc) hq)
    · rw [longestDirectedPathLen_eq_zero_of_not_reflTransGen _ hreach]
      exact Nat.zero_le _

/-- Extended longest directed distance in `eliminatedDigraph D` equals that in `D`. -/
theorem longestDirectedDist_eliminatedDigraph [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic)
    (u v : V) :
    longestDirectedDist (eliminatedDigraph D) u v = longestDirectedDist D u v := by
  by_cases huv : Relation.ReflTransGen D.Adj u v
  · have huv' := (reflTransGen_eliminatedDigraph_iff hacyc u v).mpr huv
    rw [longestDirectedDist_of_reflTransGen _ huv', longestDirectedDist_of_reflTransGen _ huv,
      longestDirectedPathLen_eliminatedDigraph hacyc]
  · have huv' : ¬ Relation.ReflTransGen (eliminatedDigraph D).Adj u v :=
      fun h ↦ huv ((reflTransGen_eliminatedDigraph_iff hacyc u v).mp h)
    by_cases hvu : Relation.ReflTransGen D.Adj v u
    · have hvu' := (reflTransGen_eliminatedDigraph_iff hacyc v u).mpr hvu
      rw [longestDirectedDist_of_not_reflTransGen_of_rev _ huv' hvu',
        longestDirectedDist_of_not_reflTransGen_of_rev _ huv hvu,
        longestDirectedPathLen_eliminatedDigraph hacyc]
    · have hvu' : ¬ Relation.ReflTransGen (eliminatedDigraph D).Adj v u :=
        fun h ↦ hvu ((reflTransGen_eliminatedDigraph_iff hacyc v u).mp h)
      by_cases heqv : Relation.EqvGen D.Adj u v
      · have heqv' := (eqvGen_eliminatedDigraph_iff hacyc u v).mpr heqv
        rw [longestDirectedDist_of_eqvGen _ huv' hvu' heqv',
          longestDirectedDist_of_eqvGen _ huv hvu heqv]
      · have heqv' : ¬ Relation.EqvGen (eliminatedDigraph D).Adj u v :=
          fun h ↦ heqv ((eqvGen_eliminatedDigraph_iff hacyc u v).mp h)
        rw [longestDirectedDist_of_not_eqvGen _ heqv', longestDirectedDist_of_not_eqvGen _ heqv]

end TransitiveReduction

section FoldedLDDAndAttentionMasks

/-- Folded longest directed distance `d_f(v, w)` with clipping threshold `Dmax`. -/
def foldedLDD (Dmax : ℕ) : ExtendedLDD → ℤ
  | .ofInt z =>
    if (Dmax : ℤ) ≤ z then (Dmax : ℤ) - 1
    else if z ≤ -(Dmax : ℤ) then -(Dmax : ℤ) + 1
    else z
  | .posInf => (Dmax : ℤ)
  | .negInf => -(Dmax : ℤ)

/-- Definitional unfolding of `foldedLDD`. -/
lemma foldedLDD_def (Dmax : ℕ) (d : ExtendedLDD) :
    foldedLDD Dmax d = match d with
      | .ofInt z => if (Dmax : ℤ) ≤ z then (Dmax : ℤ) - 1
          else if z ≤ -(Dmax : ℤ) then -(Dmax : ℤ) + 1 else z
      | .posInf => (Dmax : ℤ)
      | .negInf => -(Dmax : ℤ) := by rfl

/-- Evaluation of `foldedLDD` on finite integer distances `.ofInt z`. -/
@[simp] theorem foldedLDD_ofInt (Dmax : ℕ) (z : ℤ) :
    foldedLDD Dmax (.ofInt z) = if (Dmax : ℤ) ≤ z then (Dmax : ℤ) - 1
      else if z ≤ -(Dmax : ℤ) then -(Dmax : ℤ) + 1 else z := by rfl

/-- Evaluation of `foldedLDD` on `.posInf`. -/
@[simp, grind =] theorem foldedLDD_posInf (Dmax : ℕ) :
    foldedLDD Dmax .posInf = (Dmax : ℤ) := by rfl

/-- Evaluation of `foldedLDD` on `.negInf`. -/
@[simp, grind =] theorem foldedLDD_negInf (Dmax : ℕ) :
    foldedLDD Dmax .negInf = -(Dmax : ℤ) := by rfl

/-- Inside `[-(Dmax - 1), Dmax - 1]`, `foldedLDD Dmax (.ofInt z)` equals `z`. -/
theorem foldedLDD_ofInt_eq_self {Dmax : ℕ} {z : ℤ}
    (hlo : -(Dmax : ℤ) + 1 ≤ z) (hhi : z ≤ (Dmax : ℤ) - 1) :
    foldedLDD Dmax (.ofInt z) = z := by
  rw [foldedLDD_ofInt, ite_eq_right_iff.mpr fun _ ↦ by omega,
    ite_eq_right_iff.mpr fun _ ↦ by omega]

/-- For `0 < Dmax`, `.ofInt z` folds into `[-(Dmax - 1), Dmax - 1]`. -/
theorem foldedLDD_ofInt_bounds {Dmax : ℕ} (hD : 0 < Dmax) (z : ℤ) :
    -(Dmax : ℤ) + 1 ≤ foldedLDD Dmax (.ofInt z) ∧
      foldedLDD Dmax (.ofInt z) ≤ (Dmax : ℤ) - 1 := by
  rw [foldedLDD_ofInt]; split_ifs <;> omega

/-- For `0 < Dmax`, every extended distance `d` folds into `[-Dmax, Dmax]`. -/
theorem foldedLDD_bounds {Dmax : ℕ} (hD : 0 < Dmax) (d : ExtendedLDD) :
    -(Dmax : ℤ) ≤ foldedLDD Dmax d ∧ foldedLDD Dmax d ≤ (Dmax : ℤ) := by
  cases d with
  | ofInt z => obtain ⟨h1, h2⟩ := foldedLDD_ofInt_bounds hD z; omega
  | posInf => rw [foldedLDD_posInf]; omega
  | negInf => rw [foldedLDD_negInf]; omega

/-- Zero-based index in `Fin (2 * Dmax + 1)` corresponding to `foldedLDD Dmax d + Dmax`. -/
def lddBiasIndex {Dmax : ℕ} (hD : 0 < Dmax) (d : ExtendedLDD) : Fin (2 * Dmax + 1) :=
  ⟨(foldedLDD Dmax d + (Dmax : ℤ)).toNat, by have hb := foldedLDD_bounds hD d; omega⟩

/-- Definitional unfolding of `lddBiasIndex`. -/
lemma lddBiasIndex_def {Dmax : ℕ} (hD : 0 < Dmax) (d : ExtendedLDD) :
    lddBiasIndex hD d = ⟨(foldedLDD Dmax d + (Dmax : ℤ)).toNat,
      by have hb := foldedLDD_bounds hD d; omega⟩ := by rfl

/-- Underlying natural-number index of `lddBiasIndex hD d`. -/
@[simp, grind =] theorem lddBiasIndex_val {Dmax : ℕ} (hD : 0 < Dmax) (d : ExtendedLDD) :
    (lddBiasIndex hD d : ℕ) = (foldedLDD Dmax d + (Dmax : ℤ)).toNat := by rfl

/-- Scalar attention bias lookup `biasTable (lddBiasIndex hD d)` indexed by folded LDD. -/
def lddBias {Dmax : ℕ} (hD : 0 < Dmax) (biasTable : Fin (2 * Dmax + 1) → ℝ)
    (d : ExtendedLDD) : ℝ :=
  biasTable (lddBiasIndex hD d)

/-- Definitional unfolding of `lddBias`. -/
lemma lddBias_def {Dmax : ℕ} (hD : 0 < Dmax) (biasTable : Fin (2 * Dmax + 1) → ℝ)
    (d : ExtendedLDD) : lddBias hD biasTable d = biasTable (lddBiasIndex hD d) := by rfl

/-- Evaluation of `lddBias`. -/
@[simp, grind =] theorem lddBias_apply {Dmax : ℕ} (hD : 0 < Dmax)
    (biasTable : Fin (2 * Dmax + 1) → ℝ) (d : ExtendedLDD) :
    lddBias hD biasTable d = biasTable (lddBiasIndex hD d) := by rfl

/-- Attention bias lookup along `longestDirectedDist` is invariant under transitive reduction. -/
theorem lddBias_eliminatedDigraph {V : Type*} [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic)
    {Dmax : ℕ} (hD : 0 < Dmax) (biasTable : Fin (2 * Dmax + 1) → ℝ) (v w : V) :
    lddBias hD biasTable (longestDirectedDist (eliminatedDigraph D) v w) =
      lddBias hD biasTable (longestDirectedDist D v w) := by
  rw [longestDirectedDist_eliminatedDigraph hacyc]

/-- The eight LDD attention mask buckets indexed by `b : Fin 8`. -/
def lddMaskBucket (b : Fin 8) (d : ExtendedLDD) : Prop :=
  match b with
  | ⟨0, _⟩ => True | ⟨1, _⟩ => d = .ofInt 1 | ⟨2, _⟩ => d = .ofInt (-1)
  | ⟨3, _⟩ => d = .ofInt 2 | ⟨4, _⟩ => d = .ofInt (-2)
  | ⟨5, _⟩ => ∃ z : ℤ, 3 ≤ z ∧ d = .ofInt z
  | ⟨6, _⟩ => ∃ z : ℤ, z ≤ -3 ∧ d = .ofInt z | ⟨7, _⟩ => d = .posInf

/-- Definitional unfolding of `lddMaskBucket`. -/
lemma lddMaskBucket_def (b : Fin 8) (d : ExtendedLDD) :
    lddMaskBucket b d = match b with
      | ⟨0, _⟩ => True | ⟨1, _⟩ => d = .ofInt 1 | ⟨2, _⟩ => d = .ofInt (-1)
      | ⟨3, _⟩ => d = .ofInt 2 | ⟨4, _⟩ => d = .ofInt (-2)
      | ⟨5, _⟩ => ∃ z : ℤ, 3 ≤ z ∧ d = .ofInt z
      | ⟨6, _⟩ => ∃ z : ℤ, z ≤ -3 ∧ d = .ofInt z | ⟨7, _⟩ => d = .posInf := by rfl

/-- Characterization of bucket `0`. -/
@[simp, grind =] theorem lddMaskBucket_zero (d : ExtendedLDD) : lddMaskBucket 0 d ↔ True := by rfl
/-- Characterization of bucket `1`. -/
@[simp, grind =] theorem lddMaskBucket_one (d : ExtendedLDD) :
    lddMaskBucket 1 d ↔ d = .ofInt 1 := by rfl
/-- Characterization of bucket `2`. -/
@[simp, grind =] theorem lddMaskBucket_two (d : ExtendedLDD) :
    lddMaskBucket 2 d ↔ d = .ofInt (-1) := by rfl
/-- Characterization of bucket `3`. -/
@[simp, grind =] theorem lddMaskBucket_three (d : ExtendedLDD) :
    lddMaskBucket 3 d ↔ d = .ofInt 2 := by rfl
/-- Characterization of bucket `4`. -/
@[simp, grind =] theorem lddMaskBucket_four (d : ExtendedLDD) :
    lddMaskBucket 4 d ↔ d = .ofInt (-2) := by rfl
/-- Characterization of bucket `5`. -/
@[simp, grind =] theorem lddMaskBucket_five (d : ExtendedLDD) :
    lddMaskBucket 5 d ↔ ∃ z : ℤ, 3 ≤ z ∧ d = .ofInt z := by rfl
/-- Characterization of bucket `6`. -/
@[simp, grind =] theorem lddMaskBucket_six (d : ExtendedLDD) :
    lddMaskBucket 6 d ↔ ∃ z : ℤ, z ≤ -3 ∧ d = .ofInt z := by rfl
/-- Characterization of bucket `7`. -/
@[simp, grind =] theorem lddMaskBucket_seven (d : ExtendedLDD) :
    lddMaskBucket 7 d ↔ d = .posInf := by rfl

/-- Bucket `0` is universal across all extended LDD values. -/
theorem lddMaskBucket_zero_univ (d : ExtendedLDD) : lddMaskBucket 0 d := trivial

private def bucketOfLDD : ExtendedLDD → Option (Fin 8)
  | .ofInt z =>
    if 3 ≤ z then some 5 else if z ≤ -3 then some 6
    else if z = 1 then some 1 else if z = -1 then some 2
    else if z = 2 then some 3 else if z = -2 then some 4 else none
  | .posInf => some 7
  | .negInf => none

private lemma bucketOfLDD_eq_some_of_mem {b : Fin 8} (hb : b ≠ 0) {d : ExtendedLDD}
    (hd : lddMaskBucket b d) : bucketOfLDD d = some b := by
  fin_cases b
  · exact absurd rfl hb
  · rcases hd with rfl; rfl
  · rcases hd with rfl; rfl
  · rcases hd with rfl; rfl
  · rcases hd with rfl; rfl
  · rcases hd with ⟨z, hz, rfl⟩; rw [bucketOfLDD, ite_eq_left_iff.mpr fun h ↦ absurd hz h]; rfl
  · rcases hd with ⟨z, hz, rfl⟩
    rw [bucketOfLDD, ite_eq_right_iff.mpr fun _ ↦ by omega,
      ite_eq_left_iff.mpr fun h ↦ absurd hz h]; rfl
  · rcases hd with rfl; rfl

/-- The seven selective mask buckets `1, ..., 7` are pairwise disjoint. -/
theorem lddMaskBucket_pairwiseDisjoint {b₁ b₂ : Fin 8} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hne : b₁ ≠ b₂) (d : ExtendedLDD) : ¬ (lddMaskBucket b₁ d ∧ lddMaskBucket b₂ d) := by
  rintro ⟨hd₁, hd₂⟩
  exact hne (Option.some.inj
    ((bucketOfLDD_eq_some_of_mem hb₁ hd₁).symm.trans (bucketOfLDD_eq_some_of_mem hb₂ hd₂)))

/-- Mask bucket index `⌊8 * j / nHead⌋` assigned to attention head `j : Fin nHead`. -/
def lddHeadBucket {nHead : ℕ} (hn : 0 < nHead) (j : Fin nHead) : Fin 8 :=
  ⟨(8 * j.1) / nHead,
    (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_lt_mul_of_pos_left j.isLt (by decide))⟩

/-- Definitional unfolding of `lddHeadBucket`. -/
lemma lddHeadBucket_def {nHead : ℕ} (hn : 0 < nHead) (j : Fin nHead) :
    lddHeadBucket hn j = ⟨(8 * j.1) / nHead,
      (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_lt_mul_of_pos_left j.isLt (by decide))⟩ := by
  rfl

/-- Underlying natural-number bucket index of `lddHeadBucket hn j`. -/
@[simp, grind =] theorem lddHeadBucket_val {nHead : ℕ} (hn : 0 < nHead) (j : Fin nHead) :
    (lddHeadBucket hn j : ℕ) = (8 * j.1) / nHead := by rfl

/-- Attention head `0` is always assigned mask bucket `0`. -/
@[simp, grind =] theorem lddHeadBucket_zero {nHead : ℕ} (hn : 0 < nHead) :
    lddHeadBucket hn ⟨0, hn⟩ = 0 := by ext; simp [lddHeadBucket_val]

/-- Key vertex `w` is unmasked for query vertex `v` in attention head `j`. -/
noncomputable def lddHeadUnmasked {V : Type*} [Fintype V] {nHead : ℕ} (hn : 0 < nHead)
    (j : Fin nHead) (D : Digraph V) (v w : V) : Prop :=
  lddMaskBucket (lddHeadBucket hn j) (longestDirectedDist D v w)

/-- Definitional unfolding of `lddHeadUnmasked`. -/
lemma lddHeadUnmasked_def {V : Type*} [Fintype V] {nHead : ℕ} (hn : 0 < nHead)
    (j : Fin nHead) (D : Digraph V) (v w : V) :
    lddHeadUnmasked hn j D v w =
      lddMaskBucket (lddHeadBucket hn j) (longestDirectedDist D v w) := by rfl

/-- Characterization of `lddHeadUnmasked`. -/
@[simp, grind =] theorem lddHeadUnmasked_iff {V : Type*} [Fintype V] {nHead : ℕ}
    (hn : 0 < nHead) (j : Fin nHead) (D : Digraph V) (v w : V) :
    lddHeadUnmasked hn j D v w ↔
      lddMaskBucket (lddHeadBucket hn j) (longestDirectedDist D v w) := by rfl

/-- Every vertex pair `(v, w)` is unmasked in attention head `0`. -/
theorem lddHeadUnmasked_head_zero {V : Type*} [Fintype V] {nHead : ℕ} (hn : 0 < nHead)
    (D : Digraph V) (v w : V) : lddHeadUnmasked hn ⟨0, hn⟩ D v w := by
  rw [lddHeadUnmasked_iff, lddHeadBucket_zero]; exact lddMaskBucket_zero_univ _

/-- Head attention unmasking is invariant under transitive reduction. -/
theorem eliminatedDigraph_lddHeadUnmasked {V : Type*} [Fintype V] {D : Digraph V}
    (hacyc : D.IsAcyclic) {nHead : ℕ} (hn : 0 < nHead) (j : Fin nHead) (v w : V) :
    lddHeadUnmasked hn j (eliminatedDigraph D) v w ↔ lddHeadUnmasked hn j D v w := by
  rw [lddHeadUnmasked_iff, lddHeadUnmasked_iff, longestDirectedDist_eliminatedDigraph hacyc]

/-- When `nHead = 8 * m`, each mask bucket `b : Fin 8` is assigned to exactly `m` heads. -/
theorem card_filter_lddHeadBucket_eq {nHead m : ℕ} (hn : 0 < nHead) (hhead : nHead = 8 * m)
    (b : Fin 8) :
    (Finset.univ.filter (fun j : Fin nHead ↦ lddHeadBucket hn j = b)).card = m := by
  subst hhead
  have hm : 0 < m := by omega
  let f : Fin m → Fin (8 * m) := fun k ↦ ⟨b.1 * m + k.1, by nlinarith [b.isLt, k.isLt]⟩
  refine Finset.card_eq_of_bijective (fun k hk ↦ f ⟨k, hk⟩) ?_ ?_ ?_
  · intro j hj
    have hb : (8 * j.1) / (8 * m) = b.1 := congrArg Fin.val (Finset.mem_filter.mp hj).2
    have hdiv : j.1 / m = b.1 := by rwa [Nat.mul_div_mul_left j.1 m (by omega)] at hb
    refine ⟨j.1 % m, Nat.mod_lt j.1 hm, Fin.ext ?_⟩
    change b.1 * m + j.1 % m = j.1
    rw [← hdiv, mul_comm (j.1 / m) m, Nat.div_add_mod]
  · intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
    rw [lddHeadBucket_val, Nat.mul_div_mul_left _ m (by omega),
      Nat.add_div_of_dvd_right (dvd_mul_left m b.1),
      Nat.mul_div_cancel _ hm, Nat.div_eq_of_lt hk, add_zero]
  · intro k₁ k₂ hk₁ hk₂ hval
    have := congrArg Fin.val hval
    dsimp [f] at this; omega

end FoldedLDDAndAttentionMasks

end Papers.arxiv_2603_23249
