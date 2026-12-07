module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aljoscha Meyer, "SoK: Authenticated Prefix
   Relations -- A Unified Perspective On Relative Time-Stamping and Append-Only Logs",
   arXiv:2308.13836, https://arxiv.org/abs/2308.13836. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import Papers.arxiv_2308_13836.Defs
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic.Linarith

/-!
# Core Merkle DAG, Subgraph Proof, and Prefix Authentication Theorems (`arXiv:2308.13836`)

This module formalizes all propositions, corollaries, timestamping guarantees, computational
collision-resistance reductions (bridging to `Cslib.Crypto.CollisionResistant`), and
formalization-note counterexamples from Sections 4–5 of Aljoscha Meyer,
*SoK: Authenticated Prefix Relations* (`arXiv:2308.13836`):

- **Proposition 1 (`uniquely_determined`, `main.tex:461–467`)**: Sharp repaired uniqueness on
  first-hit / irredundant label-determining boundaries (`uniquely_determined_of_firstHit`,
  `uniquely_determined`), together with a compiling counterexample
  (`uniquely_determined_counterexample`) showing that redundant boundary vertices outside the
  first-hit frontier are unconstrained even under an injective hash function.
- **Definition 2 sink-avoidance note (`main.tex:475–481`)**: `outNbhd_labelDetermines` and
  `outNbhd_irredundantCut` for sink-avoiding path unions, paired with
  `subgraph_proof_sink_counterexample` showing failure when `P` contains a sink.
- **Proposition 2 (`subgraph_proof`, `main.tex:483–485`)**: Any verified subgraph proof whose
  boundary labeling disagrees with the true Merkle DAG labels witnesses a hash collision
  (`subgraph_proof`).
- **Corollary 1 (`cor_subgraph_proof`, `main.tex:491–493`)**: Reachability, induced-subgraph
  inclusion, and label faithfulness on `U` and `N⁺_G(P)` under collision-freeness
  (`cor_subgraph_proof`).
- **Proposition 4 (`maintheoremTransitive`, `main.tex:590–597`)** and **Proposition 3
  (`maintheoremLinking`, `main.tex:553–560`)**: Every TPAS and every (repaired) Linking Scheme
  is a `PrefixAuthScheme` (`maintheoremTransitive`, `maintheoremLinking`), plus formalization-note
  counterexamples for omitting the `d_s` check in literal Linking Scheme verification
  (`linkingVerifyLiteral_forgeable`, `main.tex:543`) and for uncommitted-target bitstring
  forgeries (`uncommitted_target_forgery`, `main.tex:431`).
- **Computational Security Bridge**: Exact `Cslib.Crypto.Game.succProbability` advantage
  reduction from the TPAS forgery game to `Cslib.Crypto.collisionGame`
  (`succProbability_tpasForgeryGame_le_collisionGame`,
  `tpasForgery_negligible_of_collisionResistant`).
- **Section 5.4 (`main.tex:627–636`)**: Completeness and collision-extraction soundness of
  identifier verification and relative timestamping (`verifyIdentifier_complete`,
  `verifyIdentifier_sound`, `verifyTimestamp_complete`, `verifyTimestamp_sound`).
-/

public section

namespace Papers.arxiv_2308_13836

/-! ## Graph-Theoretic Infrastructure: Label-Determination and First-Hit Frontiers -/

/-- A non-boundary vertex label-determined by `U` cannot be a sink. -/
theorem not_isSink_of_labelDetermines {V : Type*} {G : Digraph V} {U : Set V} {v : V}
    (hdet : LabelDetermines G U v) (hv : v ∉ U) : ¬ IsSink G v := by
  intro hs
  obtain ⟨u, hu, huU⟩ := hdet [v] ⟨v, ⟨List.IsChain.singleton v, rfl, rfl⟩, hs⟩
  simp only [List.mem_singleton] at hu
  subst hu
  exact hv huU

/-- Label-determination propagates along outgoing edges from non-boundary vertices. -/
theorem labelDetermines_of_adj {V : Type*} {G : Digraph V} {U : Set V} {v w : V}
    (hdet : LabelDetermines G U v) (hv : v ∉ U) (hadj : G.Adj v w) :
    LabelDetermines G U w := by
  intro π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
  cases π with
  | nil => simp at hhead
  | cons a as =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hchain' : (v :: a :: as).IsChain G.Adj := List.IsChain.cons_cons hadj hchain
    have hlast' : (v :: a :: as).getLast? = some s := by
      simpa using hlast
    obtain ⟨u, hu, huU⟩ := hdet (v :: a :: as) ⟨s, ⟨hchain', rfl, hlast'⟩, hs⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (hv huU).elim
    · exact ⟨u, hu, huU⟩

/-- Label-determination is monotone in the boundary set `U`. -/
theorem labelDetermines_mono {V : Type*} {G : Digraph V} {U₁ U₂ : Set V} {v : V}
    (hsub : U₁ ⊆ U₂) (hdet : LabelDetermines G U₁ v) : LabelDetermines G U₂ v :=
  fun π hmax =>
    let ⟨u, hu, hu1⟩ := hdet π hmax
    ⟨u, hu, hsub hu1⟩

/-- Every vertex in `U` is trivially label-determined by `U`. -/
theorem labelDetermines_of_mem {V : Type*} {G : Digraph V} {U : Set V} {v : V} (hv : v ∈ U) :
    LabelDetermines G U v :=
  fun _ ⟨_, ⟨_, hhead, _⟩, _⟩ => ⟨v, List.mem_of_head? hhead, hv⟩

/-- Transitivity of label-determination: if `U` label-determines `v` and `W` label-determines
every vertex of `U`, then `W` label-determines `v`. -/
theorem labelDetermines_trans {V : Type*} {G : Digraph V} {U W : Set V} {v : V}
    (h1 : LabelDetermines G U v) (h2 : LabelDeterminesSet G W U) :
    LabelDetermines G W v := by
  intro π hmax
  obtain ⟨u, huπ, huU⟩ := h1 π hmax
  obtain ⟨s, ⟨hchain, _, hlast⟩, hs⟩ := hmax
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem huπ
  have hchain2 : (u :: l₂).IsChain G.Adj := hchain.right_of_append
  have hlast2 : (u :: l₂).getLast? = some s := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u l₂)] at hlast
    exact hlast
  obtain ⟨w, hw, hwW⟩ := h2 u huU (u :: l₂) ⟨s, ⟨hchain2, rfl, hlast2⟩, hs⟩
  exact ⟨w, List.mem_append_right l₁ hw, hwW⟩

/-- If `P` is a sink-avoiding path union starting at `v`, then `N⁺_G(P)` label-determines `v`
(repaired observation of Definition 2, `main.tex:480`). -/
theorem outNbhd_labelDetermines {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    {v : V} {P : Finset V} (hP : IsPathUnionFrom D.graph v (P : Set V)) :
    LabelDetermines D.graph (D.outNbhdFinset P : Set V) v := by
  obtain ⟨hvP, _, hns⟩ := hP
  intro π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
  have hne : π ≠ [] := by
    intro hnil
    simp [hnil] at hhead
  have hs_not_P : s ∉ P := fun hsP => hns s hsP hs
  have haux : ∀ l : List V, l.IsChain D.graph.Adj →
      ∀ a b, l.head? = some a → l.getLast? = some b → a ∈ P → b ∉ P →
      ∃ u ∈ l, u ∈ D.outNbhdFinset P := by
    intro l
    induction l with
    | nil => intro _ _ _ h; simp at h
    | cons x xs ih =>
      intro hc a b hh hl ha hb
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        subst hl
        exact (hb ha).elim
      | cons y ys =>
        have hxy : D.graph.Adj x y := List.IsChain.rel hc
        by_cases hy : y ∈ P
        · have hl' : (y :: ys).getLast? = some b := by simpa using hl
          obtain ⟨u, hu, huOut⟩ := ih hc.tail y b rfl hl' hy hb
          exact ⟨u, List.mem_cons_of_mem x hu, huOut⟩
        · refine ⟨y, List.mem_cons_of_mem x (List.mem_cons_self ..), ?_⟩
          exact (D.mem_outNbhdFinset).mpr ⟨hy, x, ha, hxy⟩
  exact haux π hchain v s hhead hlast hvP hs_not_P

private theorem path_of_reflTransGen_induce {V : Type*} {G : Digraph V} {P : Set V}
    {v w : P} (h : Relation.ReflTransGen (G.induce P).Adj v w) :
    ∃ π : List V, IsDirectedPath G v.1 w.1 π ∧ ∀ x ∈ π, x ∈ P := by
  induction h with
  | refl =>
    exact ⟨[v.1], ⟨List.IsChain.singleton v.1, rfl, rfl⟩, fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact v.2⟩
  | @tail b c _ hbc ih =>
    obtain ⟨π, ⟨hchain, hhead, hlast⟩, hsub⟩ := ih
    have hadj : G.Adj b.1 c.1 := (Digraph.induce_adj).mp hbc
    refine ⟨π ++ [c.1], ⟨?_, ?_, ?_⟩, ?_⟩
    · have hne : π ≠ [] := by intro h0; simp [h0] at hhead
      rw [List.isChain_append]
      refine ⟨hchain, List.IsChain.singleton c.1, ?_⟩
      intro x hx y hy
      rw [hlast] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy
      exact hadj
    · have hne : π ≠ [] := by intro h0; simp [h0] at hhead
      rw [List.head?_append_of_ne_nil _ hne]
      exact hhead
    · simp
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hsub x hx
      · exact c.2

/-- Every vertex in `N⁺_G(P)` of a sink-avoiding path union `P` starting at `v` is a first-hit
vertex from `v`; hence `N⁺_G(P)` is an irredundant cut for `v`. -/
theorem outNbhd_irredundantCut {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    {v : V} {P : Finset V} (hP : IsPathUnionFrom D.graph v (P : Set V)) :
    IrredundantCut D.graph (D.outNbhdFinset P : Set V) v := by
  obtain ⟨hvP, hreach, _⟩ := hP
  intro u huOut
  have hu' := (D.mem_outNbhdFinset).mp huOut
  obtain ⟨hu_not_P, w, hwP, hwu⟩ := hu'
  obtain ⟨π, ⟨hchain, hhead, hlast⟩, hsub⟩ := path_of_reflTransGen_induce (hreach w hwP)
  have hne : π ≠ [] := by intro h0; simp [h0] at hhead
  refine ⟨huOut, π ++ [u], ⟨?_, ?_, by simp⟩, ?_⟩
  · rw [List.isChain_append]
    refine ⟨hchain, List.IsChain.singleton u, ?_⟩
    intro x hx y hy
    rw [hlast] at hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    exact hwu
  · rw [List.head?_append_of_ne_nil _ hne]
    exact hhead
  · intro x hx
    rw [List.dropLast_concat] at hx
    have hxP : x ∈ P := hsub x hx
    intro hxOut
    exact ((D.mem_outNbhdFinset).mp hxOut).1 hxP

private theorem reflTransGen_of_induce {V : Type*} {G : Digraph V} {P : Set V}
    {a b : P} (h : Relation.ReflTransGen (G.induce P).Adj a b) :
    Relation.ReflTransGen G.Adj a.1 b.1 := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    exact Relation.ReflTransGen.tail ih ((Digraph.induce_adj).mp hxy)

/-- Every vertex in `N⁺_G(P)` of a path union `P` starting at `v` is reachable from `v`. -/
theorem outNbhd_subset_reach {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    {v : V} {P : Finset V} (hP : IsPathUnionFrom D.graph v (P : Set V)) :
    (D.outNbhdFinset P : Set V) ⊆ reach D.graph v := by
  obtain ⟨_, hreach, _⟩ := hP
  intro u huOut
  obtain ⟨_, w, hwP, hwu⟩ := (D.mem_outNbhdFinset).mp huOut
  exact Relation.ReflTransGen.tail (reflTransGen_of_induce (hreach w hwP)) hwu

/-- Agreement lemma: if `U` label-determines `v` and `p` agrees with `M.label` on `U`, then
`evalLabel` at `v` equals `M.label v`. -/
theorem evalLabel_eq_merkleLabel_of_agree {V : Type*} [LinearOrder V] (M : MerkleDAG V)
    {U : Finset V} {p : V → List Bool} (hagree : ∀ u ∈ U, p u = M.label u)
    {v : V} (hdet : LabelDetermines M.dag.graph (U : Set V) v) :
    evalLabel M.dag U p M.hash v = M.label v := by
  induction v using M.dag.terminating.induction with
  | h v ih =>
    by_cases hv : v ∈ U
    · rw [evalLabel_of_mem M.dag U p M.hash hv]
      exact hagree v hv
    · have hns : ¬ IsSink M.dag.graph v := not_isSink_of_labelDetermines hdet hv
      rw [evalLabel_of_not_mem M.dag U p M.hash hv hns, M.label_of_not_sink hns]
      congr 1
      refine encodeLabeling_congr fun w hw => ?_
      have hadj : M.dag.graph.Adj v w := M.dag.mem_outFinset.mp (mem_sortedSeq.mp hw)
      exact ih w hadj (labelDetermines_of_adj hdet hv hadj)

/-- Two sink labelings agreeing on a label-determining boundary `U` assign the same Merkle label
to `v`. -/
theorem merkleLabel_eq_of_labelDetermines_agree {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    (l₁ l₂ : V → List Bool) (h : List Bool → List Bool)
    {U : Set V} {v : V} (hdet : LabelDetermines D.graph U v)
    (hagree : ∀ u ∈ U, merkleLabel D l₁ h u = merkleLabel D l₂ h u) :
    merkleLabel D l₁ h v = merkleLabel D l₂ h v := by
  induction v using D.terminating.induction with
  | h v ih =>
    by_cases hv : v ∈ U
    · exact hagree v hv
    · have hns : ¬ IsSink D.graph v := not_isSink_of_labelDetermines hdet hv
      rw [merkleLabel_of_not_sink D l₁ h hns, merkleLabel_of_not_sink D l₂ h hns]
      congr 1
      refine encodeLabeling_congr fun w hw => ?_
      have hadj : D.graph.Adj v w := D.mem_outFinset.mp (mem_sortedSeq.mp hw)
      exact ih w hadj (labelDetermines_of_adj hdet hv hadj)

/-! ## Proposition 1 (`uniquely_determined`, `main.tex:461–467`) and Counterexamples -/

private theorem find_divergent_edge {V : Type*} {G : Digraph V} {U : Set V}
    {f g : V → List Bool} {π : List V} {v u : V}
    (hpath : IsDirectedPath G v u π) (hdrop : ∀ w ∈ π.dropLast, w ∉ U)
    (hdet : LabelDetermines G U v)
    (heq : f v = g v) (hne : f u ≠ g u) :
    ∃ w x, w ∈ π.dropLast ∧ w ∉ U ∧ G.Adj w x ∧ LabelDetermines G U w ∧ f w = g w ∧ f x ≠ g x := by
  induction π generalizing v with
  | nil =>
    obtain ⟨_, hhead, _⟩ := hpath
    simp at hhead
  | cons a as ih =>
    obtain ⟨hchain, hhead, hlast⟩ := hpath
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases as with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact (hne heq).elim
    | cons b bs =>
      have hab : G.Adj a b := List.IsChain.rel hchain
      have ha_drop : a ∈ (a :: b :: bs).dropLast := by simp
      have ha_not_U : a ∉ U := hdrop a ha_drop
      by_cases hfb : f b = g b
      · have hdrop' : ∀ w ∈ (b :: bs).dropLast, w ∉ U := fun w hw =>
          hdrop w (by simp [hw])
        have hlast' : (b :: bs).getLast? = some u := by simpa using hlast
        obtain ⟨w, x, hw_drop, hwU, hwx, hdet_w, heq_w, hne_x⟩ :=
          ih ⟨hchain.tail, rfl, hlast'⟩ hdrop' (labelDetermines_of_adj hdet ha_not_U hab) hfb
        exact ⟨w, x, by simp [hw_drop], hwU, hwx, hdet_w, heq_w, hne_x⟩
      · exact ⟨a, b, ha_drop, ha_not_U, hab, hdet, heq, hfb⟩

/-- **Proposition 1 (`uniquely_determined`, `main.tex:461–467`, sharp repaired form)**:
Given a Merkle DAG `M`, vertex `v`, and finite boundary `U` label-determining `v`, if a
`digestLen`-bit boundary labeling `p` reconstructs `M.label v` yet disagrees with `M.label` on
any first-hit vertex `u ∈ U`, then `M.hash` has a collision. -/
theorem uniquely_determined_of_firstHit {V : Type*} [LinearOrder V] (M : MerkleDAG V)
    {U : Finset V} {v u : V} (hdet : LabelDetermines M.dag.graph (U : Set V) v)
    (hfh : FirstHit M.dag.graph (U : Set V) v u)
    {p : V → List Bool} (hp_len : ∀ x ∈ U, (p x).length = M.digestLen)
    (heq : evalLabel M.dag U p M.hash v = M.label v)
    (hne : p u ≠ M.label u) :
    HasHashCollision M.hash := by
  obtain ⟨huU, π, hpath, hdrop⟩ := hfh
  have hne_eval : evalLabel M.dag U p M.hash u ≠ M.label u := by
    rw [evalLabel_of_mem M.dag U p M.hash huU]
    exact hne
  obtain ⟨w, x, _, hw_not_U, hwx, hdet_w, heq_w, hne_x⟩ :=
    find_divergent_edge hpath hdrop hdet heq hne_eval
  have hns_w : ¬ IsSink M.dag.graph w := not_isSink_of_labelDetermines hdet_w hw_not_U
  have heval_w := evalLabel_of_not_mem M.dag U p M.hash hw_not_U hns_w
  have hlbl_w := M.label_of_not_sink hns_w
  set L := sortedSeq (M.dag.outFinset w)
  set m₁ := encodeLabeling L (evalLabel M.dag U p M.hash)
  set m₂ := encodeLabeling L M.label
  refine ⟨m₁, m₂, ?_, ?_⟩
  · intro hm
    have hlen₁ : ∀ y ∈ L, (evalLabel M.dag U p M.hash y).length = M.digestLen := by
      intro y hy
      have hwy : M.dag.graph.Adj w y := M.dag.mem_outFinset.mp (mem_sortedSeq.mp hy)
      exact evalLabel_length M.dag U p M.hash M.digestLen hp_len M.hash_length
        (labelDetermines_of_adj hdet_w hw_not_U hwy)
    have hlen₂ : ∀ y ∈ L, (M.label y).length = M.digestLen := fun y _ => M.label_length y
    have hxL : x ∈ L := mem_sortedSeq.mpr (M.dag.mem_outFinset.mpr hwx)
    exact hne_x (encodeLabeling_inj hlen₁ hlen₂ hm x hxL)
  · rw [← heval_w, ← hlbl_w, heq_w]

/-- **Proposition 1 (`uniquely_determined`, `main.tex:461–467`, irredundant boundary form)**:
When `U` is an irredundant label-determining cut for `v`, any disagreeing `p` with
`evalLabel M.dag U p M.hash v = M.label v` yields a hash collision in `M.hash`. -/
theorem uniquely_determined {V : Type*} [LinearOrder V] (M : MerkleDAG V)
    {U : Finset V} {v : V} (hdet : LabelDetermines M.dag.graph (U : Set V) v)
    (hirr : IrredundantCut M.dag.graph (U : Set V) v)
    {p : V → List Bool} (hp_len : ∀ x ∈ U, (p x).length = M.digestLen)
    (heq : evalLabel M.dag U p M.hash v = M.label v)
    (hdiff : ∃ u ∈ U, p u ≠ M.label u) :
    HasHashCollision M.hash := by
  obtain ⟨u, huU, hne⟩ := hdiff
  exact uniquely_determined_of_firstHit M hdet (hirr u huU) hp_len heq hne

/-- **Formalization Note Counterexample (Proposition 1, `main.tex:461–463`)**:
Without restricting to first-hit / irredundant boundary vertices, the literal statement of
Proposition 1 fails even for an injective (collision-free) hash function on a 3-vertex DAG:
on `0 → 1` with isolated vertex `2`, `U = {1, 2}` label-determines `0`, yet altering `p 2`
leaves `evalLabel` at `0` unchanged. -/
theorem uniquely_determined_counterexample :
    ∃ (D : FiniteOutDAG (Fin 3)) (h : List Bool → List Bool) (l : Fin 3 → List Bool)
      (U : Finset (Fin 3)) (p : Fin 3 → List Bool),
      Function.Injective h ∧
      LabelDetermines D.graph (U : Set (Fin 3)) 0 ∧
      evalLabel D U p h 0 = merkleLabel D l h 0 ∧
      ∃ u ∈ U, p u ≠ merkleLabel D l h u := by
  let G : Digraph (Fin 3) := ⟨fun a b => a = 0 ∧ b = 1⟩
  have hterm : Relation.Terminating G.Adj := by
    refine ⟨fun x => ⟨x, fun y hy => ?_⟩⟩
    obtain ⟨rfl, rfl⟩ := hy
    exact ⟨1, fun z hz => by exfalso; exact absurd hz.1 (by decide)⟩
  let D : FiniteOutDAG (Fin 3) :=
    { graph := G
      terminating := hterm
      outFinset := fun a => if a = 0 then {1} else ∅
      mem_outFinset := by
        intro v w
        fin_cases v <;> fin_cases w <;> simp [G] }
  let h : List Bool → List Bool := id
  let l : Fin 3 → List Bool := fun _ => [false]
  let U : Finset (Fin 3) := {1, 2}
  let p : Fin 3 → List Bool := fun x => if x = 2 then [true] else [false]
  refine ⟨D, h, l, U, p, Function.injective_id, ?_, ?_, 2, by simp [U], ?_⟩
  · intro π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
    cases π with
    | nil => simp at hhead
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases as with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exfalso
        exact (isSink_iff.mp hs 1) ⟨rfl, rfl⟩
      | cons b bs =>
        have hab : G.Adj 0 b := List.IsChain.rel hchain
        have hb : b = 1 := hab.2
        subst hb
        exact ⟨1, List.mem_cons_of_mem 0 (List.mem_cons_self ..), by simp [U]⟩
  · have hns0 : ¬ IsSink D.graph 0 := fun hs => (isSink_iff.mp hs 1) ⟨rfl, rfl⟩
    have hs1 : IsSink D.graph 1 := by
      rw [isSink_iff]
      intro w hw
      exact absurd hw.1 (by decide)
    have h0U : (0 : Fin 3) ∉ U := by simp [U]
    have h1U : (1 : Fin 3) ∈ U := by simp [U]
    rw [evalLabel_of_not_mem D U p h h0U hns0, merkleLabel_of_not_sink D l h hns0]
    have hout0 : sortedSeq (D.outFinset 0) = [1] := by
      change sortedSeq ({1} : Finset (Fin 3)) = [1]
      exact sortedSeq_singleton 1
    rw [hout0, encodeLabeling_singleton, encodeLabeling_singleton,
      evalLabel_of_mem D U p h h1U, merkleLabel_of_sink D l h hs1]
    simp [p, l]
  · have hs2 : IsSink D.graph 2 := by
      rw [isSink_iff]
      intro w hw
      exact absurd hw.1 (by decide)
    rw [merkleLabel_of_sink D l h hs2]
    simp [p, l]

/-- **Formalization Note Counterexample (Definition 2, `main.tex:475–481`)**:
If a path family `P` starting at `v` is allowed to contain a sink, its open out-neighborhood
`N⁺_G(P)` need not label-determine `v`: on `0 → 1`, `P = {0, 1}` has `N⁺_G(P) = ∅`. -/
theorem subgraph_proof_sink_counterexample :
    ∃ (D : FiniteOutDAG (Fin 2)) (P : Finset (Fin 2)) (h0 : (0 : Fin 2) ∈ P),
      (∀ w (hw : w ∈ P),
        Relation.ReflTransGen (D.graph.induce (P : Set (Fin 2))).Adj ⟨0, h0⟩ ⟨w, hw⟩) ∧
      ¬ LabelDetermines D.graph (D.outNbhdFinset P : Set (Fin 2)) 0 := by
  let G : Digraph (Fin 2) := ⟨fun a b => a = 0 ∧ b = 1⟩
  have hterm : Relation.Terminating G.Adj := by
    refine ⟨fun x => ⟨x, fun y hy => ?_⟩⟩
    obtain ⟨rfl, rfl⟩ := hy
    exact ⟨1, fun z hz => by exfalso; exact absurd hz.1 (by decide)⟩
  let D : FiniteOutDAG (Fin 2) :=
    { graph := G
      terminating := hterm
      outFinset := fun a => if a = 0 then {1} else ∅
      mem_outFinset := by
        intro v w
        fin_cases v <;> fin_cases w <;> simp [G] }
  let P : Finset (Fin 2) := {0, 1}
  have h0 : (0 : Fin 2) ∈ P := by simp [P]
  refine ⟨D, P, h0, ?_, ?_⟩
  · intro w hw
    fin_cases w
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ((Digraph.induce_adj).mpr ⟨rfl, rfl⟩)
  · intro hdet
    have hs1 : IsSink D.graph 1 := by
      rw [isSink_iff]
      intro w hw
      exact absurd hw.1 (by decide)
    have hmax : IsMaximalPathFrom D.graph 0 [0, 1] :=
      ⟨1, ⟨List.IsChain.cons_cons ⟨rfl, rfl⟩ (List.IsChain.singleton 1), rfl, rfl⟩, hs1⟩
    obtain ⟨u, _, huOut⟩ := hdet [0, 1] hmax
    have hu_not_P : u ∉ P := ((D.mem_outNbhdFinset).mp huOut).1
    fin_cases u <;> simp [P] at hu_not_P

/-! ## Proposition 2 (`subgraph_proof`) and Corollary 1 (`cor_subgraph_proof`) -/

/-- **Proposition 2 (`subgraph_proof`, `main.tex:483–485`)**:
For any verified subgraph proof `(M.label v, p)` of `U` for `v`, if `p` disagrees with `M.label`
on `N⁺_G(paths)`, then `M.hash` has a collision. -/
theorem subgraph_proof {V : Type*} [LinearOrder V] (M : MerkleDAG V)
    {U : Set V} {v : V} (π : SubgraphProof M U v)
    (hroot : π.claimedDigest = M.label v) (hver : π.IsVerified)
    (hdiff : ∃ u ∈ M.dag.outNbhdFinset π.paths, π.boundaryLabel u ≠ M.label u) :
    HasHashCollision M.hash := by
  have hdet := outNbhd_labelDetermines M.dag π.paths_valid
  have hirr := outNbhd_irredundantCut M.dag π.paths_valid
  have heq : evalLabel M.dag (M.dag.outNbhdFinset π.paths) π.boundaryLabel M.hash v = M.label v :=
    hver.trans hroot
  exact uniquely_determined M hdet hirr π.boundaryLabel_length heq hdiff

/-- Contrapositive form of Proposition 2: under collision-freeness of `M.hash`, any verified
subgraph proof `(M.label v, p)` must agree with `M.label` on all of `N⁺_G(paths)`. -/
theorem subgraph_proof_agree_of_no_collision {V : Type*} [LinearOrder V] (M : MerkleDAG V)
    {U : Set V} {v : V} (π : SubgraphProof M U v)
    (hroot : π.claimedDigest = M.label v) (hver : π.IsVerified)
    (hnc : ¬ HasHashCollision M.hash) :
    ∀ u ∈ M.dag.outNbhdFinset π.paths, π.boundaryLabel u = M.label u := by
  intro u hu
  by_contra hne
  exact hnc (subgraph_proof M π hroot hver ⟨u, hu, hne⟩)

/-- **Corollary 1 (`cor_subgraph_proof`, `main.tex:491–493`)**:
For any verified subgraph proof `(M.label v, p)` of `U` for `v`:
1. `U ⊆ reach_G(v)` and `N⁺_G(paths) ⊆ reach_G(v)`;
2. the induced subgraphs `G[U]` and `G[N⁺_G(paths)]` embed faithfully into `G`;
3. under collision-freeness of `M.hash`, the claimed boundary labels agree with `M.label` on all
   of `N⁺_G(paths)` and in particular on every vertex in `U`. -/
theorem cor_subgraph_proof {V : Type*} [LinearOrder V] (M : MerkleDAG V)
    {U : Set V} {v : V} (π : SubgraphProof M U v)
    (hroot : π.claimedDigest = M.label v) (hver : π.IsVerified) :
    (U ⊆ reach M.dag.graph v ∧ (M.dag.outNbhdFinset π.paths : Set V) ⊆ reach M.dag.graph v) ∧
    (∀ x y : U, (M.dag.graph.induce U).Adj x y ↔ M.dag.graph.Adj x y) ∧
    (¬ HasHashCollision M.hash → ∀ u ∈ U, π.boundaryLabel u = M.label u) := by
  have hreach_out : (M.dag.outNbhdFinset π.paths : Set V) ⊆ reach M.dag.graph v :=
    outNbhd_subset_reach M.dag π.paths_valid
  refine ⟨⟨π.target_subset.trans hreach_out, hreach_out⟩, fun _ _ => Digraph.induce_adj, ?_⟩
  intro hnc u huU
  exact subgraph_proof_agree_of_no_collision M π hroot hver hnc u (π.target_subset huU)

/-! ## Propositions 3 and 4 (`maintheoremLinking`, `maintheoremTransitive`) -/

private theorem sequenceGraph_label_eq_of_prefix {V U : Type*} [LinearOrder V] (G : TPAG V)
    (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    {s t : List U} (hpre : s <+: t) (hs : 1 ≤ s.length) :
    (sequenceGraph G.dag G.sinkEmbed enc k h h_len s).label (G.digestVertex s.length) =
      (sequenceGraph G.dag G.sinkEmbed enc k h h_len t).label (G.digestVertex s.length) := by
  have htight := (G.digestVertex_tight s.length hs).2 (G.digestVertex s.length) rfl
  refine merkleLabel_eq_of_labelDetermines_agree G.dag _ _ h htight ?_
  intro u hu
  obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hu
  have hle : s.length ≤ t.length := hpre.length_le
  have h1 := sequenceGraph_label_sink G.dag G.sinkEmbed_inj G.sinkEmbed_isSink enc k h h_len s
    hi1 hi2
  have h2 := sequenceGraph_label_sink G.dag G.sinkEmbed_inj G.sinkEmbed_isSink enc k h h_len t
    hi1 (le_trans hi2 hle)
  have hget : s[i - 1]'(by omega) = t[i - 1]'(by omega) := by
    obtain ⟨r, rfl⟩ := hpre
    exact (List.getElem_append_left (by omega)).symm
  rw [hget] at h1
  exact h1.trans h2.symm

/-- Completeness of a TPAS (`main.tex:596`): for any `s <+: t`, `tpasVerify` accepts the honest
digests and prefix certificate. -/
theorem tpas_complete {V U : Type*} [LinearOrder V] (G : TPAG V) (enc : U ↪ List Bool)
    (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    {s t : List U} (hpre : s <+: t) :
    tpasVerify G k h (tpasDigest G enc k h h_len s) (tpasDigest G enc k h h_len t)
      (tpasCertify G enc k h h_len s t) s.length t.length = true := by
  by_cases hs0 : s.length = 0
  · have hsnil : s = [] := List.eq_nil_of_length_eq_zero hs0
    subst hsnil
    have hcert : tpasCertify G enc k h h_len [] t = [] :=
      tpasCertify_eq_nil_of_not_lt G enc k h h_len (by simp)
    rw [hcert, tpasDigest_nil]
    by_cases ht0 : t.length = 0
    · have htnil : t = [] := List.eq_nil_of_length_eq_zero ht0
      subst htnil
      rw [tpasDigest_nil, List.length_nil, tpasVerify_zero_zero]
      exact ⟨rfl, rfl, rfl⟩
    · rw [List.length_nil, tpasVerify_zero_of_ne G k h _ _ _ ht0]
      exact ⟨rfl, rfl⟩
  · have hs1 : 1 ≤ s.length := Nat.pos_of_ne_zero hs0
    have hle : s.length ≤ t.length := hpre.length_le
    by_cases heq_len : s.length = t.length
    · have hst : s = t := hpre.eq_of_length heq_len
      subst hst
      have hcert : tpasCertify G enc k h h_len s s = [] :=
        tpasCertify_eq_nil_of_not_lt G enc k h h_len (by simp)
      rw [hcert, tpasVerify_of_eq G k h _ _ _ hs0]
      exact ⟨rfl, rfl⟩
    · have hlt : s.length < t.length := Nat.lt_of_le_of_ne hle heq_len
      have ht0 : t.length ≠ 0 := by omega
      rw [tpasDigest_of_pos G enc k h h_len hs0, tpasDigest_of_pos G enc k h h_len ht0,
        tpasCertify_of_lt G enc k h h_len hs1 hlt, tpasVerify_of_lt G k h _ _ _ hs1 hlt]
      set Mt := sequenceGraph G.dag G.sinkEmbed enc k h h_len t
      set P := G.certificateVertices s.length t.length
      set outP := G.dag.outNbhdFinset P
      set L := sortedSeq outP
      have hMt_len : ∀ v ∈ L, (Mt.label v).length = k := fun v _ => Mt.label_length v
      have hparse : ∀ v ∈ outP, parseLabeling L k (encodeLabeling L Mt.label) v = Mt.label v :=
        fun v hv => parseLabeling_encodeLabeling (sortedSeq_nodup outP) hMt_len
          (mem_sortedSeq.mpr hv)
      refine ⟨encodeLabeling_length hMt_len, ?_, ?_⟩
      · exact evalLabel_eq_merkleLabel_of_agree Mt hparse
          (outNbhd_labelDetermines G.dag (G.certificateVertices_union hs1 hlt))
      · have hagree_commit : ∀ v ∈ G.commitSet s.length,
            parseLabeling L k (encodeLabeling L Mt.label) v = Mt.label v :=
          fun v hv => hparse v (G.commitSet_subset_outNbhd hs1 hlt hv)
        have heq_eval : evalLabel G.dag (G.commitSet s.length)
            (parseLabeling L k (encodeLabeling L Mt.label)) h (G.digestVertex s.length) =
            Mt.label (G.digestVertex s.length) :=
          evalLabel_eq_merkleLabel_of_agree Mt hagree_commit (G.commitSet_determines s.length hs1)
        exact heq_eval.trans (sequenceGraph_label_eq_of_prefix G enc k h h_len hpre hs1).symm

/-- Committed-target soundness of a TPAS (`main.tex:596`): whenever `tpasVerify` accepts
`(d_s, digest t, p, len_s, t.length)`, either `len_s ≤ t.length`, `d_s = digest (t.take len_s)`,
and `p = certify (t.take len_s) t`, or `h` has a hash collision. -/
theorem tpas_sound_committed_target {V U : Type*} [LinearOrder V] (G : TPAG V)
    (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    {d_s p : List Bool} {t : List U} {len_s : ℕ}
    (hver : tpasVerify G k h d_s (tpasDigest G enc k h h_len t) p len_s t.length = true) :
    (len_s ≤ t.length ∧ d_s = tpasDigest G enc k h h_len (t.take len_s) ∧
      p = tpasCertify G enc k h h_len (t.take len_s) t) ∨ HasHashCollision h := by
  by_cases hs0 : len_s = 0
  · subst hs0
    left
    have hcert : tpasCertify G enc k h h_len (t.take 0) t = [] :=
      tpasCertify_eq_nil_of_not_lt G enc k h h_len (by simp)
    rw [hcert, List.take_zero, tpasDigest_nil]
    by_cases ht0 : t.length = 0
    · rw [ht0, tpasVerify_zero_zero] at hver
      exact ⟨Nat.zero_le _, hver.1, hver.2.2⟩
    · rw [tpasVerify_zero_of_ne G k h _ _ _ ht0] at hver
      exact ⟨Nat.zero_le _, hver.1, hver.2⟩
  · have hs1 : 1 ≤ len_s := Nat.pos_of_ne_zero hs0
    by_cases hgt : t.length < len_s
    · rw [tpasVerify_of_gt G k h _ _ _ hgt] at hver
      cases hver
    · have hle : len_s ≤ t.length := Nat.le_of_not_lt hgt
      by_cases heq : len_s = t.length
      · left
        subst heq
        rw [tpasVerify_of_eq G k h _ _ _ hs0] at hver
        have htake : t.take t.length = t := List.take_length
        have hcert : tpasCertify G enc k h h_len t t = [] :=
          tpasCertify_eq_nil_of_not_lt G enc k h h_len (by simp)
        rw [htake, hcert]
        exact ⟨le_rfl, hver.1, hver.2⟩
      · have hlt : len_s < t.length := Nat.lt_of_le_of_ne hle heq
        have ht0 : t.length ≠ 0 := by omega
        rw [tpasDigest_of_pos G enc k h h_len ht0, tpasVerify_of_lt G k h _ _ _ hs1 hlt] at hver
        obtain ⟨hplen, heval_t, heval_s⟩ := hver
        set Mt := sequenceGraph G.dag G.sinkEmbed enc k h h_len t
        set P := G.certificateVertices len_s t.length
        set outP := G.dag.outNbhdFinset P
        set L := sortedSeq outP
        set p' := parseLabeling L k p
        by_cases hcol : HasHashCollision h
        · exact Or.inr hcol
        · left
          have hp'_len : ∀ u ∈ outP, (p' u).length = k := fun u hu =>
            parseLabeling_length (sortedSeq_nodup outP) hplen (mem_sortedSeq.mpr hu)
          let sp : SubgraphProof Mt (G.commitSet len_s : Set V) (G.digestVertex t.length) :=
            { paths := P
              paths_valid := G.certificateVertices_union hs1 hlt
              target_subset := by
                intro x hx
                exact G.commitSet_subset_outNbhd hs1 hlt hx
              claimedDigest := Mt.label (G.digestVertex t.length)
              boundaryLabel := p'
              boundaryLabel_length := hp'_len }
          have hagree : ∀ u ∈ outP, p' u = Mt.label u :=
            subgraph_proof_agree_of_no_collision Mt sp rfl heval_t hcol
          have htake_len : (t.take len_s).length = len_s := List.length_take_of_le hle
          have htake_ne : (t.take len_s).length ≠ 0 := by rw [htake_len]; exact hs0
          refine ⟨hle, ?_, ?_⟩
          · rw [tpasDigest_of_pos G enc k h h_len htake_ne, htake_len]
            have hagree_commit : ∀ u ∈ G.commitSet len_s, p' u = Mt.label u :=
              fun u hu => hagree u (G.commitSet_subset_outNbhd hs1 hlt hu)
            have heq_eval : evalLabel G.dag (G.commitSet len_s) p' h (G.digestVertex len_s) =
                Mt.label (G.digestVertex len_s) :=
              evalLabel_eq_merkleLabel_of_agree Mt hagree_commit
                (G.commitSet_determines len_s hs1)
            rw [← heval_s, heq_eval]
            have hpre := sequenceGraph_label_eq_of_prefix G enc k h h_len
              (List.take_prefix len_s t) (by rw [htake_len]; exact hs1)
            simpa only [htake_len] using hpre.symm
          · rw [tpasCertify_of_lt G enc k h h_len (by rw [htake_len]; exact hs1)
              (by rw [htake_len]; exact hlt), htake_len]
            have hMt_len : ∀ v ∈ L, (Mt.label v).length = k := fun v _ => Mt.label_length v
            refine parseLabeling_inj (sortedSeq_nodup outP) hplen (encodeLabeling_length hMt_len) ?_
            intro v hvL
            have hv : v ∈ outP := mem_sortedSeq.mp hvL
            rw [parseLabeling_encodeLabeling (sortedSeq_nodup outP) hMt_len hvL]
            exact hagree v hv

private theorem tight_commitment_sinks_firstHit {V : Type*} [LinearOrder V] (G : TPAG V)
    {n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    FirstHit G.dag.graph (sinkPrefix G.sinkEmbed n) (G.digestVertex n) (G.sinkEmbed i) := by
  have himem : G.sinkEmbed i ∈ sinkPrefix G.sinkEmbed n := ⟨i, ⟨hi1, hi2⟩, rfl⟩
  have hreach_i : G.sinkEmbed i ∈ reach G.dag.graph (G.digestVertex n) := by
    have hcomm := mem_reachSet_iff.mp ((G.digestVertex_tight n hn).1 himem)
    obtain ⟨u, hu, hrt⟩ := hcomm
    rw [Set.mem_singleton_iff.mp hu] at hrt
    exact hrt
  have hrt : Relation.ReflTransGen G.dag.graph.Adj (G.digestVertex n) (G.sinkEmbed i) := hreach_i
  have hex_path : ∀ a b : V, Relation.ReflTransGen G.dag.graph.Adj a b →
      ∃ π : List V, IsDirectedPath G.dag.graph a b π := by
    intro a b h
    induction h with
    | refl => exact ⟨[a], List.IsChain.singleton a, rfl, rfl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨π, hchain, hhead, hlast⟩ := ih
      have hne : π ≠ [] := by intro h0; simp [h0] at hhead
      refine ⟨π ++ [y], ?_, ?_, by simp⟩
      · rw [List.isChain_append]
        refine ⟨hchain, List.IsChain.singleton y, ?_⟩
        intro u hu v hv
        rw [hlast] at hu
        simp only [Option.mem_def, Option.some.injEq] at hu
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
        subst hu; subst hv
        exact hxy
      · rw [List.head?_append_of_ne_nil _ hne]
        exact hhead
  obtain ⟨π, hchain, hhead, hlast⟩ := hex_path (G.digestVertex n) (G.sinkEmbed i) hrt
  refine ⟨himem, π, ⟨hchain, hhead, hlast⟩, ?_⟩
  intro w hw hw_sinkPrefix
  obtain ⟨j, ⟨hj1, _⟩, rfl⟩ := hw_sinkPrefix
  have hsj : IsSink G.dag.graph (G.sinkEmbed j) := G.sinkEmbed_isSink j hj1
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hw
  rw [List.length_dropLast] at hidx
  have hidx_succ : idx + 1 < π.length := by omega
  have hidx_lt : idx < π.length := by omega
  have hadj : G.dag.graph.Adj (π[idx]'hidx_lt) (π[idx + 1]'hidx_succ) :=
    List.isChain_iff_getElem.mp hchain idx hidx_succ
  have hget' : π[idx]'hidx_lt = G.sinkEmbed j := by
    simpa [List.getElem_dropLast] using hget
  rw [hget'] at hadj
  exact (isSink_iff.mp hsj _) hadj

private theorem equal_digest_implies_eq_or_collision {V U : Type*} [LinearOrder V] (G : TPAG V)
    (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    {s₁ s₂ : List U} (hlen : s₁.length = s₂.length)
    (hdig : tpasDigest G enc k h h_len s₁ = tpasDigest G enc k h h_len s₂) :
    s₁ = s₂ ∨ HasHashCollision h := by
  by_cases h0 : s₁.length = 0
  · left
    have h1 : s₁ = [] := List.eq_nil_of_length_eq_zero h0
    have h2 : s₂ = [] := List.eq_nil_of_length_eq_zero (hlen ▸ h0)
    rw [h1, h2]
  · by_cases hcol : HasHashCollision h
    · exact Or.inr hcol
    · left
      have hs1 : 1 ≤ s₁.length := Nat.pos_of_ne_zero h0
      have h0₂ : s₂.length ≠ 0 := hlen ▸ h0
      rw [tpasDigest_of_pos G enc k h h_len h0, tpasDigest_of_pos G enc k h h_len h0₂,
        ← hlen] at hdig
      set M₁ := sequenceGraph G.dag G.sinkEmbed enc k h h_len s₁
      set M₂ := sequenceGraph G.dag G.sinkEmbed enc k h h_len s₂
      set sinkFin : Finset V := (Finset.Icc 1 s₁.length).image G.sinkEmbed
      have hcoe : (sinkFin : Set V) = sinkPrefix G.sinkEmbed s₁.length := by
        ext v
        simp [sinkFin, mem_sinkPrefix_iff, and_assoc]
      have hdet : LabelDetermines G.dag.graph (sinkFin : Set V) (G.digestVertex s₁.length) := by
        rw [hcoe]
        exact (G.digestVertex_tight s₁.length hs1).2 (G.digestVertex s₁.length) rfl
      have heval : evalLabel G.dag sinkFin M₂.label h (G.digestVertex s₁.length) =
          M₁.label (G.digestVertex s₁.length) :=
        (evalLabel_eq_merkleLabel_of_agree M₂ (fun _ _ => rfl) hdet).trans hdig.symm
      refine List.ext_getElem hlen fun j hj₁ hj₂ => ?_
      have hi1 : 1 ≤ j + 1 := by omega
      have hi2 : j + 1 ≤ s₁.length := by omega
      have hfh : FirstHit G.dag.graph (sinkFin : Set V) (G.digestVertex s₁.length)
          (G.sinkEmbed (j + 1)) := by
        rw [hcoe]
        exact tight_commitment_sinks_firstHit G hs1 hi1 hi2
      have hlbl_eq : M₂.label (G.sinkEmbed (j + 1)) = M₁.label (G.sinkEmbed (j + 1)) := by
        by_contra hne
        exact hcol (uniquely_determined_of_firstHit M₁ hdet hfh (fun _ _ => M₂.label_length _)
          heval hne)
      have h1 := sequenceGraph_label_sink G.dag G.sinkEmbed_inj G.sinkEmbed_isSink enc k h h_len s₁
        hi1 hi2
      have h2 := sequenceGraph_label_sink G.dag G.sinkEmbed_inj G.sinkEmbed_isSink enc k h h_len s₂
        hi1 (hlen ▸ hi2)
      have hheq : h (enc (s₂[j]'hj₂)) = h (enc (s₁[j]'hj₁)) := by
        simpa [M₁, M₂] using (h2.symm.trans hlbl_eq).trans h1
      by_contra hne_elem
      have hne_enc : enc (s₂[j]'hj₂) ≠ enc (s₁[j]'hj₁) := fun he =>
        hne_elem (enc.injective he).symm
      exact hcol ⟨enc (s₂[j]'hj₂), enc (s₁[j]'hj₁), hne_enc, hheq⟩

/-- Committed-pair prefix binding of a TPAS (`main.tex:596`): whenever `tpasVerify` accepts
`(digest s, digest t, p, s.length, t.length)`, either `s <+: t` and `p = certify s t`, or `h` has
a hash collision. -/
theorem tpas_sound_committed_pair {V U : Type*} [LinearOrder V] (G : TPAG V)
    (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    {s t : List U} {p : List Bool}
    (hver : tpasVerify G k h (tpasDigest G enc k h h_len s) (tpasDigest G enc k h h_len t)
      p s.length t.length = true) :
    (s <+: t ∧ p = tpasCertify G enc k h h_len s t) ∨ HasHashCollision h := by
  rcases tpas_sound_committed_target G enc k h h_len hver with ⟨hle, hdig, hp⟩ | hcol
  · have hlen_take : s.length = (t.take s.length).length := (List.length_take_of_le hle).symm
    rcases equal_digest_implies_eq_or_collision G enc k h h_len hlen_take hdig with heq | hcol
    · left
      rw [heq]
      exact ⟨List.take_prefix s.length t, hp⟩
    · exact Or.inr hcol
  · exact Or.inr hcol

/-- **Proposition 4 (`maintheoremTransitive`, `main.tex:590–597`)**:
Every Transitive Prefix Authentication Scheme (TPAS) built from a TPAG `G` and fixed-length hash
function `h` is a Prefix Authentication Scheme (`PrefixAuthScheme`). -/
def maintheoremTransitive {V U : Type*} [LinearOrder V] (G : TPAG V) (enc : U ↪ List Bool)
    (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k) :
    PrefixAuthScheme U h where
  digest := tpasDigest G enc k h h_len
  certify := tpasCertify G enc k h h_len
  verify := tpasVerify G k h
  complete := fun hpre => tpas_complete G enc k h h_len hpre
  sound_committed_target := fun hver => tpas_sound_committed_target G enc k h h_len hver
  sound_committed_pair := fun hver => tpas_sound_committed_pair G enc k h h_len hver

/-- **Proposition 3 (`maintheoremLinking`, `main.tex:553–560`)**:
Every (repaired) Linking Scheme built from a `LinkingSchemeGraph` `L` and fixed-length hash
function `h` is a Prefix Authentication Scheme (`PrefixAuthScheme`). -/
def maintheoremLinking {V U : Type*} [LinearOrder V] (L : LinkingSchemeGraph V)
    (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k) :
    PrefixAuthScheme U h :=
  maintheoremTransitive L.toTPAG enc k h h_len

/-! ## Formalization Note Counterexamples for Definitions 1 and 5 -/

/-- **Formalization Note Counterexample (Definition 5, `main.tex:543`)**:
Because literal `linkingVerifyLiteral` omits checking `p'(digest_vertex len_s) = d_s`, for ANY
`LinkingSchemeGraph`, ANY injective hash function, and ANY two distinct elements `a ≠ b`, it
accepts `(digest [a], digest [b, b], certify [b] [b, b], 1, 2)` even though `[a]` is not a prefix
of `[b, b]`. -/
theorem linkingVerifyLiteral_forgeable {V U : Type*} [LinearOrder V] (L : LinkingSchemeGraph V)
    (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    {a b : U} (hab : a ≠ b) :
    ¬ ([a] <+: [b, b]) ∧
    linkingVerifyLiteral L k h
      (linkingDigest L enc k h h_len [a])
      (linkingDigest L enc k h h_len [b, b])
      (linkingCertify L enc k h h_len [b] [b, b]) 1 2 = true := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr⟩
    exact hab (List.cons.inj hr).1
  · have hcomp := tpas_complete L.toTPAG enc k h h_len
      (show [b] <+: [b, b] from ⟨[b], rfl⟩)
    simp only [List.length_cons, List.length_nil, zero_add] at hcomp
    rw [tpasVerify_of_lt L.toTPAG k h _ _ _ (by decide) (by decide)] at hcomp
    rw [linkingVerifyLiteral_of_lt L k h _ _ _ (by decide) (by decide)]
    exact ⟨hcomp.1, hcomp.2.1⟩

/-- **Formalization Note Counterexample (Definition 1, `main.tex:431`)**:
Without requiring the target digest `d_t` to be committed (`d_t = digest t`), ANY
`LinkingSchemeGraph`, ANY hash function of output length `k`, and ANY finite universe `U` with
`Fintype.card U < 2 ^ k` admits explicit bitstrings `(d_s, d_t, p)` accepted by `linkingVerify`
at `(len_s, len_t) = (1, 2)` such that NO sequence `s : List U` of length `1` has
`linkingDigest s = d_s` (and without any hash collision). -/
theorem uncommitted_target_forgery {V U : Type*} [LinearOrder V] [Fintype U]
    (L : LinkingSchemeGraph V) (enc : U ↪ List Bool) (k : ℕ)
    (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    (hcard : Fintype.card U < 2 ^ k) :
    ∃ d_s d_t p : List Bool,
      linkingVerify L k h d_s d_t p 1 2 = true ∧
      ∀ s : List U, s.length = 1 → linkingDigest L enc k h h_len s ≠ d_s := by
  let f : U → List.Vector Bool k := fun u =>
    ⟨linkingDigest L enc k h h_len [u], by
      change (tpasDigest L.toTPAG enc k h h_len [u]).length = k
      rw [tpasDigest_of_pos L.toTPAG enc k h h_len (by simp)]
      exact (sequenceGraph L.dag L.sinkEmbed enc k h h_len [u]).label_length _⟩
  have hnot_surj : ¬ Function.Surjective f := by
    intro hsurj
    have hle := Fintype.card_le_of_surjective f hsurj
    rw [card_vector, Fintype.card_bool] at hle
    omega
  obtain ⟨xVec, hx_not_img⟩ := not_forall.mp hnot_surj
  set x : List Bool := xVec.1
  have hx_len : x.length = k := xVec.2
  set P := L.certificateVertices 1 2
  set outP := L.dag.outNbhdFinset P
  set seqL := sortedSeq outP
  let p0 : V → List Bool := fun v => if v = L.digestVertex 1 then x else List.replicate k false
  have hp0_len : ∀ v ∈ seqL, (p0 v).length = k := by
    intro v _
    dsimp only [p0]
    split_ifs
    · exact hx_len
    · exact List.length_replicate
  set p := encodeLabeling seqL p0
  set p' := parseLabeling seqL k p
  set d_t := evalLabel L.dag outP p' h (L.digestVertex 2)
  refine ⟨x, d_t, p, ?_, ?_⟩
  · change tpasVerify L.toTPAG k h x d_t p 1 2 = true
    rw [tpasVerify_of_lt L.toTPAG k h x d_t p (by decide) (by decide)]
    refine ⟨encodeLabeling_length hp0_len, rfl, ?_⟩
    have hdv1 : L.digestVertex 1 ∈ outP := L.digestVertex_mem_outNbhd (by decide) (by decide)
    have hmem_commit : L.digestVertex 1 ∈ L.toTPAG.commitSet 1 := by
      rw [L.toTPAG_commitSet]
      exact Finset.mem_singleton_self _
    change evalLabel L.dag (L.toTPAG.commitSet 1) p' h (L.digestVertex 1) = x
    rw [evalLabel_of_mem L.dag (L.toTPAG.commitSet 1) p' h hmem_commit]
    have hparse := parseLabeling_encodeLabeling (sortedSeq_nodup outP) hp0_len
      (mem_sortedSeq.mpr hdv1)
    simpa [p', p, p0] using hparse
  · intro s hs1 hdig
    cases s with
    | nil => simp at hs1
    | cons u us =>
      simp only [List.length_cons, Nat.add_eq_right] at hs1
      have hus : us = [] := List.eq_nil_of_length_eq_zero hs1
      subst hus
      apply hx_not_img
      refine ⟨u, ?_⟩
      apply Subtype.ext
      exact hdig

/-! ## Computational Security Bridge (`Cslib.Crypto.CollisionResistant`) -/

/-- A PAS forgery adversary receives unary security parameter `n` and public hash key `k` and
outputs a candidate forged tuple `(s, t, p)` for a keyed TPAS. -/
abbrev TPASForgeryAdversary (U : Type) :=
  ℕ → List Bool → Cslib.ProbComp (List U × List U × List Bool)

/-- Decide whether `(s, t, p)` is a valid committed-pair forgery against the keyed TPAS using
hash function `H k`. -/
def isTPASForgery {V U : Type*} [LinearOrder V] [DecidableEq U] (G : TPAG V)
    (enc : U ↪ List Bool) (H : List Bool → List Bool → List Bool)
    (h_len : ∀ k x, (H k x).length = k.length) (k : List Bool)
    (s t : List U) (p : List Bool) : Bool :=
  tpasVerify G k.length (H k)
      (tpasDigest G enc k.length (H k) (h_len k) s)
      (tpasDigest G enc k.length (H k) (h_len k) t)
      p s.length t.length &&
    !(decide (s <+: t) && (p == tpasCertify G enc k.length (H k) (h_len k) s t))

/-- The keyed TPAS committed-pair forgery game: sample a uniform `n`-bit hash key `k`, run
`adversary n k` to obtain `(s, t, p)`, and accept iff `(s, t, p)` breaks TPAS binding. -/
noncomputable def tpasForgeryGame {V U : Type} [LinearOrder V] [DecidableEq U] (G : TPAG V)
    (enc : U ↪ List Bool) (H : List Bool → List Bool → List Bool)
    (h_len : ∀ k x, (H k x).length = k.length)
    (adversary : TPASForgeryAdversary U) (n : ℕ) : Cslib.ProbComp Bool := do
  let k ← Cslib.BitString.sampleList n
  let out ← adversary n k
  return isTPASForgery G enc H h_len k out.1 out.2.1 out.2.2

/-- Computable search over a finite list of candidate vertices `vs` for a hash collision between
the out-neighbor label encodings of `f` and `g`. -/
def findNodeCollision {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    (h : List Bool → List Bool) (f g : V → List Bool) (vs : List V) :
    Option (List Bool × List Bool) :=
  vs.findSome? fun w =>
    let m₁ := encodeLabeling (sortedSeq (D.outFinset w)) f
    let m₂ := encodeLabeling (sortedSeq (D.outFinset w)) g
    if m₁ != m₂ && h m₁ == h m₂ then some (m₁, m₂) else none

private theorem findNodeCollision_sound {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    (h : List Bool → List Bool) (f g : V → List Bool) {vs : List V} {m₁ m₂ : List Bool}
    (hres : findNodeCollision D h f g vs = some (m₁, m₂)) :
    m₁ ≠ m₂ ∧ h m₁ = h m₂ := by
  unfold findNodeCollision at hres
  obtain ⟨w, _, hw⟩ := List.exists_of_findSome?_eq_some hres
  dsimp only at hw
  split_ifs at hw with hcond
  simp only [Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  simpa [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using hcond

private theorem findNodeCollision_isSome_of_exists {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    (h : List Bool → List Bool) (f g : V → List Bool) {vs : List V} {w : V} (hw : w ∈ vs)
    (hne : encodeLabeling (sortedSeq (D.outFinset w)) f ≠
      encodeLabeling (sortedSeq (D.outFinset w)) g)
    (heq : h (encodeLabeling (sortedSeq (D.outFinset w)) f) =
      h (encodeLabeling (sortedSeq (D.outFinset w)) g)) :
    (findNodeCollision D h f g vs).isSome = true := by
  unfold findNodeCollision
  rw [List.isSome_findSome?, List.any_eq_true]
  refine ⟨w, hw, ?_⟩
  have hcond : (encodeLabeling (sortedSeq (D.outFinset w)) f !=
      encodeLabeling (sortedSeq (D.outFinset w)) g &&
      (h (encodeLabeling (sortedSeq (D.outFinset w)) f) ==
      h (encodeLabeling (sortedSeq (D.outFinset w)) g))) = true := by
    simp [hne, heq]
  simp [hcond]

/-- Computable search for a sink-level hash collision between corresponding elements of `s` and
`t`. -/
def findSinkCollision {U : Type*} (enc : U ↪ List Bool) (h : List Bool → List Bool)
    (s t : List U) : Option (List Bool × List Bool) :=
  (List.range s.length).findSome? fun j =>
    if hj : j < s.length ∧ j < t.length then
      let m₁ := enc (s[j]'hj.1)
      let m₂ := enc (t[j]'hj.2)
      if m₁ != m₂ && h m₁ == h m₂ then some (m₁, m₂) else none
    else
      none

private theorem findSinkCollision_sound {U : Type*} (enc : U ↪ List Bool)
    (h : List Bool → List Bool) {s t : List U} {m₁ m₂ : List Bool}
    (hres : findSinkCollision enc h s t = some (m₁, m₂)) :
    m₁ ≠ m₂ ∧ h m₁ = h m₂ := by
  unfold findSinkCollision at hres
  obtain ⟨j, _, hj⟩ := List.exists_of_findSome?_eq_some hres
  dsimp only at hj
  split_ifs at hj with hlt hcond
  simp only [Option.some.injEq, Prod.mk.injEq] at hj
  obtain ⟨rfl, rfl⟩ := hj
  simpa [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using hcond

private theorem findSinkCollision_isSome_of_exists {U : Type*} (enc : U ↪ List Bool)
    (h : List Bool → List Bool) {s t : List U} {j : ℕ} (hjs : j < s.length) (hjt : j < t.length)
    (hne : s[j]'hjs ≠ t[j]'hjt) (heq : h (enc (s[j]'hjs)) = h (enc (t[j]'hjt))) :
    (findSinkCollision enc h s t).isSome = true := by
  unfold findSinkCollision
  rw [List.isSome_findSome?, List.any_eq_true]
  refine ⟨j, List.mem_range.mpr hjs, ?_⟩
  have hne_enc : enc (s[j]'hjs) ≠ enc (t[j]'hjt) := fun he => hne (enc.injective he)
  have hcond : (enc (s[j]'hjs) != enc (t[j]'hjt) &&
      (h (enc (s[j]'hjs)) == h (enc (t[j]'hjt)))) = true := by
    simp [hne_enc, heq]
  simp [hjs, hjt, hcond]

/-- Computable collision extractor turning any TPAS committed-pair forgery `(s, t, p)` under key
`k` into a colliding input pair `(m₁, m₂)` for `H k` by scanning the certificate path union, the
prefix digest reachability cone, and the sequence sinks. -/
def extractTPASCollision {V U : Type*} [LinearOrder V] (G : TPAG V)
    (enc : U ↪ List Bool) (H : List Bool → List Bool → List Bool)
    (h_len : ∀ k x, (H k x).length = k.length) (k : List Bool)
    (s t : List U) (p : List Bool) : List Bool × List Bool :=
  let Ms := sequenceGraph G.dag G.sinkEmbed enc k.length (H k) (h_len k) s
  let Mt := sequenceGraph G.dag G.sinkEmbed enc k.length (H k) (h_len k) t
  let certSearch :=
    if 1 ≤ s.length ∧ s.length < t.length then
      let P := G.certificateVertices s.length t.length
      let outP := G.dag.outNbhdFinset P
      let L := sortedSeq outP
      let p' := parseLabeling L k.length p
      findNodeCollision G.dag (H k) (evalLabel G.dag outP p' (H k)) Mt.label (sortedSeq P)
    else
      none
  let reachSearch :=
    if 1 ≤ s.length then
      findNodeCollision G.dag (H k) Ms.label Mt.label
        (sortedSeq (G.dag.reachFinset (G.digestVertex s.length)))
    else
      none
  let sinkSearch := findSinkCollision enc (H k) s t
  ((certSearch.orElse fun _ => reachSearch).orElse fun _ => sinkSearch).getD ([], [])

private theorem mem_reachFinset_of_mem_path {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    {v u : V} {π : List V} (hpath : IsDirectedPath D.graph v u π) {w : V} (hw : w ∈ π) :
    w ∈ D.reachFinset v := by
  rw [D.mem_reachFinset]
  induction π generalizing v with
  | nil =>
    obtain ⟨_, hhead, _⟩ := hpath
    simp at hhead
  | cons a as ih =>
    obtain ⟨hchain, hhead, hlast⟩ := hpath
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Relation.ReflTransGen.refl
    · cases as with
      | nil => simp at hw
      | cons b bs =>
        have hlast' : (b :: bs).getLast? = some u := by simpa using hlast
        exact Relation.ReflTransGen.head (List.IsChain.rel hchain)
          (ih ⟨hchain.tail, rfl, hlast'⟩ hw)

private theorem exists_node_collision_in_path {V : Type*} [LinearOrder V] (M : MerkleDAG V)
    {U : Finset V} {v u : V} {π : List V}
    (hdet : LabelDetermines M.dag.graph (U : Set V) v) (huU : u ∈ U)
    (hpath : IsDirectedPath M.dag.graph v u π) (hdrop : ∀ w ∈ π.dropLast, w ∉ U)
    {p : V → List Bool} (hp_len : ∀ x ∈ U, (p x).length = M.digestLen)
    (heq : evalLabel M.dag U p M.hash v = M.label v) (hne : p u ≠ M.label u) :
    ∃ w ∈ π.dropLast,
      encodeLabeling (sortedSeq (M.dag.outFinset w)) (evalLabel M.dag U p M.hash) ≠
        encodeLabeling (sortedSeq (M.dag.outFinset w)) M.label ∧
      M.hash (encodeLabeling (sortedSeq (M.dag.outFinset w)) (evalLabel M.dag U p M.hash)) =
        M.hash (encodeLabeling (sortedSeq (M.dag.outFinset w)) M.label) := by
  have hne_eval : evalLabel M.dag U p M.hash u ≠ M.label u := by
    rw [evalLabel_of_mem M.dag U p M.hash huU]
    exact hne
  obtain ⟨w, x, hw_drop, hw_not_U, hwx, hdet_w, heq_w, hne_x⟩ :=
    find_divergent_edge hpath hdrop hdet heq hne_eval
  have hns_w : ¬ IsSink M.dag.graph w := not_isSink_of_labelDetermines hdet_w hw_not_U
  have heval_w := evalLabel_of_not_mem M.dag U p M.hash hw_not_U hns_w
  have hlbl_w := M.label_of_not_sink hns_w
  set L := sortedSeq (M.dag.outFinset w)
  refine ⟨w, hw_drop, ?_, ?_⟩
  · intro hm
    have hlen₁ : ∀ y ∈ L, (evalLabel M.dag U p M.hash y).length = M.digestLen := by
      intro y hy
      have hwy : M.dag.graph.Adj w y := M.dag.mem_outFinset.mp (mem_sortedSeq.mp hy)
      exact evalLabel_length M.dag U p M.hash M.digestLen hp_len M.hash_length
        (labelDetermines_of_adj hdet_w hw_not_U hwy)
    have hlen₂ : ∀ y ∈ L, (M.label y).length = M.digestLen := fun y _ => M.label_length y
    have hxL : x ∈ L := mem_sortedSeq.mpr (M.dag.mem_outFinset.mpr hwx)
    exact hne_x (encodeLabeling_inj hlen₁ hlen₂ hm x hxL)
  · rw [← heval_w, ← hlbl_w, heq_w]

private theorem exists_node_collision_of_equal_merkleLabel {V : Type*} [LinearOrder V]
    (M₁ M₂ : MerkleDAG V) (hdag : M₁.dag = M₂.dag) (hhash : M₁.hash = M₂.hash)
    (hlen : M₁.digestLen = M₂.digestLen)
    {U : Set V} {v u : V} (hdet : LabelDetermines M₁.dag.graph U v)
    (hfh : FirstHit M₁.dag.graph U v u)
    (heq : M₁.label v = M₂.label v) (hne : M₁.label u ≠ M₂.label u) :
    ∃ w ∈ M₁.dag.reachFinset v,
      encodeLabeling (sortedSeq (M₁.dag.outFinset w)) M₁.label ≠
        encodeLabeling (sortedSeq (M₁.dag.outFinset w)) M₂.label ∧
      M₁.hash (encodeLabeling (sortedSeq (M₁.dag.outFinset w)) M₁.label) =
        M₁.hash (encodeLabeling (sortedSeq (M₁.dag.outFinset w)) M₂.label) := by
  obtain ⟨_, π, hpath, hdrop⟩ := hfh
  obtain ⟨w, x, hw_drop, hw_not_U, hwx, hdet_w, heq_w, hne_x⟩ :=
    find_divergent_edge hpath hdrop hdet heq hne
  have hw_mem : w ∈ π := List.mem_of_mem_dropLast hw_drop
  have hns_w : ¬ IsSink M₁.dag.graph w := not_isSink_of_labelDetermines hdet_w hw_not_U
  have hlbl1 := M₁.label_of_not_sink hns_w
  have hlbl2 : M₂.label w =
      M₁.hash (encodeLabeling (sortedSeq (M₁.dag.outFinset w)) M₂.label) := by
    have hns2 : ¬ IsSink M₂.dag.graph w := hdag ▸ hns_w
    simpa [hdag, hhash] using M₂.label_of_not_sink hns2
  set L := sortedSeq (M₁.dag.outFinset w)
  refine ⟨w, mem_reachFinset_of_mem_path M₁.dag hpath hw_mem, ?_, ?_⟩
  · intro hm
    have h1 : ∀ y ∈ L, (M₁.label y).length = M₁.digestLen := fun y _ => M₁.label_length y
    have h2 : ∀ y ∈ L, (M₂.label y).length = M₁.digestLen := fun y _ =>
      (M₂.label_length y).trans hlen.symm
    have hxL : x ∈ L := mem_sortedSeq.mpr (M₁.dag.mem_outFinset.mpr hwx)
    exact hne_x (encodeLabeling_inj h1 h2 hm x hxL)
  · rw [← hlbl1, ← hlbl2, heq_w]

private theorem orElse_getD_sound {α : Type*} {o₁ o₂ o₃ : Option α} {d : α} {P : α → Prop}
    (h1 : ∀ a, o₁ = some a → P a) (h2 : ∀ a, o₂ = some a → P a) (h3 : ∀ a, o₃ = some a → P a)
    (hne : o₁.isSome = true ∨ o₂.isSome = true ∨ o₃.isSome = true) :
    P (((o₁.orElse fun _ => o₂).orElse fun _ => o₃).getD d) := by
  cases ho1 : o₁ with
  | some a =>
    simpa [Option.orElse] using h1 a ho1
  | none =>
    cases ho2 : o₂ with
    | some b =>
      simpa [Option.orElse] using h2 b ho2
    | none =>
      cases ho3 : o₃ with
      | some c =>
        simpa [Option.orElse] using h3 c ho3
      | none =>
        simp [ho1, ho2, ho3] at hne

/-- Whenever `isTPASForgery` accepts `(s, t, p)` under `k`, the computable extractor
`extractTPASCollision` produces a valid `Cslib.Crypto.isCollision` witness for `H k`. -/
theorem isCollision_extractTPASCollision {V U : Type*} [LinearOrder V] [DecidableEq U]
    (G : TPAG V) (enc : U ↪ List Bool) (H : List Bool → List Bool → List Bool)
    (h_len : ∀ k x, (H k x).length = k.length) (n : ℕ) (k : List Bool)
    (s t : List U) (p : List Bool)
    (hforg : isTPASForgery G enc H h_len k s t p = true) :
    let col := extractTPASCollision G enc H h_len k s t p
    Cslib.Crypto.isCollision H (fun _ _ => true) n k col.1 col.2 = true := by
  have hforg' : tpasVerify G k.length (H k)
      (tpasDigest G enc k.length (H k) (h_len k) s)
      (tpasDigest G enc k.length (H k) (h_len k) t) p s.length t.length = true ∧
      ¬ (s <+: t ∧ p = tpasCertify G enc k.length (H k) (h_len k) s t) := by
    simp only [isTPASForgery, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hforg
    exact ⟨hforg.1, fun ⟨h1, h2⟩ => hforg.2.elim (fun hn => hn h1) (fun hn => hn h2)⟩
  dsimp only [extractTPASCollision]
  set Ms := sequenceGraph G.dag G.sinkEmbed enc k.length (H k) (h_len k) s
  set Mt := sequenceGraph G.dag G.sinkEmbed enc k.length (H k) (h_len k) t
  set certSearch :=
    if 1 ≤ s.length ∧ s.length < t.length then
      let P := G.certificateVertices s.length t.length
      let outP := G.dag.outNbhdFinset P
      let L := sortedSeq outP
      let p' := parseLabeling L k.length p
      findNodeCollision G.dag (H k) (evalLabel G.dag outP p' (H k)) Mt.label (sortedSeq P)
    else
      none
  set reachSearch :=
    if 1 ≤ s.length then
      findNodeCollision G.dag (H k) Ms.label Mt.label
        (sortedSeq (G.dag.reachFinset (G.digestVertex s.length)))
    else
      none
  set sinkSearch := findSinkCollision enc (H k) s t
  refine orElse_getD_sound (P := fun pair : List Bool × List Bool =>
    Cslib.Crypto.isCollision H (fun _ _ => true) n k pair.1 pair.2 = true) ?_ ?_ ?_ ?_
  · intro pair hpair
    simp only [certSearch] at hpair
    split_ifs at hpair with hcond
    rw [Cslib.Crypto.isCollision_eq_true_iff]
    exact ⟨rfl, rfl, findNodeCollision_sound G.dag (H k) _ _ hpair⟩
  · intro pair hpair
    simp only [reachSearch] at hpair
    split_ifs at hpair with hcond
    rw [Cslib.Crypto.isCollision_eq_true_iff]
    exact ⟨rfl, rfl, findNodeCollision_sound G.dag (H k) _ _ hpair⟩
  · intro pair hpair
    rw [Cslib.Crypto.isCollision_eq_true_iff]
    exact ⟨rfl, rfl, findSinkCollision_sound enc (H k) hpair⟩
  · have hver := hforg'.1
    have hbad := hforg'.2
    by_cases hs0 : s.length = 0
    · have hsnil : s = [] := List.eq_nil_of_length_eq_zero hs0
      subst hsnil
      have hcert : tpasCertify G enc k.length (H k) (h_len k) [] t = [] :=
        tpasCertify_eq_nil_of_not_lt G enc k.length (H k) (h_len k) (by simp)
      by_cases ht0 : t.length = 0
      · rw [List.length_nil, ht0, tpasVerify_zero_zero] at hver
        exact (hbad ⟨List.nil_prefix, hver.2.2.trans hcert.symm⟩).elim
      · rw [List.length_nil, tpasVerify_zero_of_ne G k.length (H k) _ _ _ ht0] at hver
        exact (hbad ⟨List.nil_prefix, hver.2.trans hcert.symm⟩).elim
    · have hs1 : 1 ≤ s.length := Nat.pos_of_ne_zero hs0
      by_cases hgt : t.length < s.length
      · rw [tpasVerify_of_gt G k.length (H k) _ _ _ hgt] at hver
        cases hver
      · have hle : s.length ≤ t.length := Nat.le_of_not_lt hgt
        have hprefix_collision :
            Ms.label (G.digestVertex s.length) = Mt.label (G.digestVertex s.length) →
            ¬ s <+: t →
            reachSearch.isSome = true ∨ sinkSearch.isSome = true := by
          intro hdig_eq hnotpre
          have hnot_all : ¬ ∀ j (hj : j < s.length), s[j]'hj = t[j]'(by omega) := by
            intro hall
            apply hnotpre
            have htake : s = t.take s.length := by
              refine List.ext_getElem (List.length_take_of_le hle).symm fun j hj₁ _ => ?_
              rw [List.getElem_take]
              exact hall j hj₁
            rw [htake]
            exact List.take_prefix s.length t
          push Not at hnot_all
          obtain ⟨j, hjs, hne_elem⟩ := hnot_all
          have hjt : j < t.length := by omega
          have hi1 : 1 ≤ j + 1 := by omega
          have hi2 : j + 1 ≤ s.length := by omega
          have h1 := sequenceGraph_label_sink G.dag G.sinkEmbed_inj G.sinkEmbed_isSink enc
            k.length (H k) (h_len k) s hi1 hi2
          have h2 := sequenceGraph_label_sink G.dag G.sinkEmbed_inj G.sinkEmbed_isSink enc
            k.length (H k) (h_len k) t hi1 (by omega)
          by_cases hsink_eq : Ms.label (G.sinkEmbed (j + 1)) = Mt.label (G.sinkEmbed (j + 1))
          · right
            have hheq : H k (enc (s[j]'hjs)) = H k (enc (t[j]'hjt)) := by
              simpa [Ms, Mt] using (h1.symm.trans hsink_eq).trans h2
            exact findSinkCollision_isSome_of_exists enc (H k) hjs hjt hne_elem hheq
          · left
            have hdet := (G.digestVertex_tight s.length hs1).2 (G.digestVertex s.length) rfl
            have hfh := tight_commitment_sinks_firstHit G hs1 hi1 hi2
            obtain ⟨w, hw_reach, hne_m, heq_m⟩ :=
              exists_node_collision_of_equal_merkleLabel Ms Mt rfl rfl rfl hdet hfh hdig_eq
                hsink_eq
            simp only [reachSearch, hs1, ↓reduceIte]
            exact findNodeCollision_isSome_of_exists G.dag (H k) Ms.label Mt.label
              (mem_sortedSeq.mpr hw_reach) hne_m heq_m
        by_cases heq_len : s.length = t.length
        · have ht0 : t.length ≠ 0 := by omega
          have hcert : tpasCertify G enc k.length (H k) (h_len k) s t = [] :=
            tpasCertify_eq_nil_of_not_lt G enc k.length (H k) (h_len k) (by omega)
          rw [← heq_len, tpasVerify_of_eq G k.length (H k) _ _ _ hs0] at hver
          have hnotpre : ¬ s <+: t := fun hpre => hbad ⟨hpre, hver.2.trans hcert.symm⟩
          have hdig_eq :
              Ms.label (G.digestVertex s.length) = Mt.label (G.digestVertex s.length) := by
            have hd := hver.1
            rw [tpasDigest_of_pos G enc k.length (H k) (h_len k) hs0,
              tpasDigest_of_pos G enc k.length (H k) (h_len k) ht0, ← heq_len] at hd
            exact hd
          exact Or.inr (hprefix_collision hdig_eq hnotpre)
        · have hlt : s.length < t.length := Nat.lt_of_le_of_ne hle heq_len
          have ht0 : t.length ≠ 0 := by omega
          rw [tpasDigest_of_pos G enc k.length (H k) (h_len k) hs0,
            tpasDigest_of_pos G enc k.length (H k) (h_len k) ht0,
            tpasVerify_of_lt G k.length (H k) _ _ _ hs1 hlt] at hver
          obtain ⟨hplen, heval_t, heval_s⟩ := hver
          set P := G.certificateVertices s.length t.length
          set outP := G.dag.outNbhdFinset P
          set L := sortedSeq outP
          set p' := parseLabeling L k.length p
          by_cases hagree : ∀ u ∈ outP, p' u = Mt.label u
          · have hp_eq : p = tpasCertify G enc k.length (H k) (h_len k) s t := by
              rw [tpasCertify_of_lt G enc k.length (H k) (h_len k) hs1 hlt]
              have hMt_len : ∀ v ∈ L, (Mt.label v).length = k.length := fun v _ => Mt.label_length v
              refine parseLabeling_inj (sortedSeq_nodup outP) hplen (encodeLabeling_length hMt_len)
                ?_
              intro v hvL
              rw [parseLabeling_encodeLabeling (sortedSeq_nodup outP) hMt_len hvL]
              exact hagree v (mem_sortedSeq.mp hvL)
            have hnotpre : ¬ s <+: t := fun hpre => hbad ⟨hpre, hp_eq⟩
            have hdig_eq : Ms.label (G.digestVertex s.length) =
                Mt.label (G.digestVertex s.length) := by
              have hagree_commit : ∀ u ∈ G.commitSet s.length, p' u = Mt.label u :=
                fun u hu => hagree u (G.commitSet_subset_outNbhd hs1 hlt hu)
              have hev : evalLabel G.dag (G.commitSet s.length) p' (H k)
                  (G.digestVertex s.length) = Mt.label (G.digestVertex s.length) :=
                evalLabel_eq_merkleLabel_of_agree Mt hagree_commit (G.commitSet_determines _ hs1)
              exact heval_s.symm.trans hev
            exact Or.inr (hprefix_collision hdig_eq hnotpre)
          · left
            push Not at hagree
            obtain ⟨u, huOut, hne_u⟩ := hagree
            have hdet := outNbhd_labelDetermines G.dag (G.certificateVertices_union hs1 hlt)
            obtain ⟨hvP, hreach_P, _⟩ := G.certificateVertices_union hs1 hlt
            obtain ⟨hu_not_P, z, hzP, hzu⟩ := (G.dag.mem_outNbhdFinset).mp huOut
            obtain ⟨π₀, ⟨hchain₀, hhead₀, hlast₀⟩, hsub₀⟩ :=
              path_of_reflTransGen_induce (hreach_P z hzP)
            have hne₀ : π₀ ≠ [] := by intro h0; simp [h0] at hhead₀
            have hpath : IsDirectedPath G.dag.graph (G.digestVertex t.length) u (π₀ ++ [u]) := by
              refine ⟨?_, ?_, by simp⟩
              · rw [List.isChain_append]
                refine ⟨hchain₀, List.IsChain.singleton u, ?_⟩
                intro a ha b hb
                rw [hlast₀] at ha
                simp only [Option.mem_def, Option.some.injEq] at ha
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
                subst ha; subst hb
                exact hzu
              · rw [List.head?_append_of_ne_nil _ hne₀]
                exact hhead₀
            have hdrop : ∀ w ∈ (π₀ ++ [u]).dropLast, w ∉ (outP : Set V) := by
              intro w hw hwOut
              rw [List.dropLast_concat] at hw
              exact ((G.dag.mem_outNbhdFinset).mp hwOut).1 (hsub₀ w hw)
            have hp'_len : ∀ x ∈ outP, (p' x).length = k.length := fun x hx =>
              parseLabeling_length (sortedSeq_nodup outP) hplen (mem_sortedSeq.mpr hx)
            obtain ⟨w, hw_drop, hne_m, heq_m⟩ :=
              exists_node_collision_in_path Mt hdet huOut hpath hdrop hp'_len heval_t hne_u
            rw [List.dropLast_concat] at hw_drop
            have hwP : w ∈ P := hsub₀ w hw_drop
            simp only [certSearch, hs1, hlt, and_self, ↓reduceIte]
            exact findNodeCollision_isSome_of_exists G.dag (H k) (evalLabel G.dag outP p' (H k))
              Mt.label (mem_sortedSeq.mpr hwP) hne_m heq_m

/-- Collision finder induced by composing a TPAS forgery adversary with the computable extractor
`extractTPASCollision`. -/
noncomputable def tpasCollisionFinder {V U : Type} [LinearOrder V] (G : TPAG V)
    (enc : U ↪ List Bool) (H : List Bool → List Bool → List Bool)
    (h_len : ∀ k x, (H k x).length = k.length)
    (adversary : TPASForgeryAdversary U) : Cslib.Crypto.CollisionFinder :=
  fun n k => do
    let out ← adversary n k
    return extractTPASCollision G enc H h_len k out.1 out.2.1 out.2.2

/-- **Computational advantage reduction to `Cslib.Crypto.collisionGame`**:
For every security parameter `n` and every adversary `adversary`, the forgery probability in
`tpasForgeryGame` is bounded above by the collision-finding probability of
`tpasCollisionFinder` in `Cslib.Crypto.collisionGame`. -/
theorem succProbability_tpasForgeryGame_le_collisionGame {V U : Type} [LinearOrder V]
    [DecidableEq U] (G : TPAG V) (enc : U ↪ List Bool)
    (H : List Bool → List Bool → List Bool) (h_len : ∀ k x, (H k x).length = k.length)
    (adversary : TPASForgeryAdversary U) (n : ℕ) :
    Cslib.Crypto.Game.succProbability
        (Cslib.ProbComp.eval (tpasForgeryGame G enc H h_len adversary n)) ≤
      Cslib.Crypto.Game.succProbability
        (Cslib.ProbComp.eval
          (Cslib.Crypto.collisionGame H (fun _ _ => true)
            (tpasCollisionFinder G enc H h_len adversary) n)) := by
  apply Cslib.Crypto.Game.succProbability_mono
  simp only [tpasForgeryGame, Cslib.Crypto.collisionGame, tpasCollisionFinder,
    Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  exact Cslib.Probability.PMF.bind_apply_mono_on_support _ _ fun k _ =>
    Cslib.Probability.PMF.map_true_mono _ fun out _ hforg =>
      isCollision_extractTPASCollision G enc H h_len n k out.1 out.2.1 out.2.2 hforg

/-- **Negligible forgery probability under `Cslib.Crypto.CollisionResistant`**:
Whenever `H` is collision-resistant and the reduced collision finder is PPT, the TPAS forgery
advantage is negligible. -/
theorem tpasForgery_negligible_of_collisionResistant {V U : Type} [LinearOrder V]
    [DecidableEq U] (G : TPAG V) (enc : U ↪ List Bool)
    (H : List Bool → List Bool → List Bool) (h_len : ∀ k x, (H k x).length = k.length)
    (hCR : Cslib.Crypto.CollisionResistant H)
    (adversary : TPASForgeryAdversary U)
    (hPPT : Cslib.Probability.IsPPT
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits)
      (tpasCollisionFinder G enc H h_len adversary)) :
    Cslib.Crypto.Negligible fun n =>
      Cslib.Crypto.Game.succProbability
        (Cslib.ProbComp.eval (tpasForgeryGame G enc H h_len adversary n)) :=
  Cslib.Crypto.negligible_of_le (hCR.negligible _ hPPT)
    (succProbability_tpasForgeryGame_le_collisionGame G enc H h_len adversary)

/-! ## Section 5.4: Secure Timestamping (`main.tex:627–636`) -/

/-- Completeness of identifier verification (Section 5.4, `main.tex:631`). -/
theorem verifyIdentifier_complete {V U : Type*} [LinearOrder V] {G : TPAG V}
    (spec : IdentifierSpec G) (enc : U ↪ List Bool) (k : ℕ)
    (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    {s : List U} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i = s.length) :
    verifyIdentifier spec enc k h (s[i - 1]'(by omega))
      (tpasDigest G enc k h h_len s)
      (makeIdentifier spec enc k h h_len s i) i = true := by
  have hs0 : s.length ≠ 0 := by omega
  rw [tpasDigest_of_pos G enc k h h_len hs0, ← hi2, makeIdentifier_eq_encode,
    verifyIdentifier_of_pos spec enc k h _ _ _ hi1]
  set Ms := sequenceGraph G.dag G.sinkEmbed enc k h h_len s
  set outP := G.dag.outNbhdFinset (spec.idPaths i)
  set L := sortedSeq outP
  have hMs_len : ∀ v ∈ L, (Ms.label v).length = k := fun v _ => Ms.label_length v
  have hparse : ∀ v ∈ outP, parseLabeling L k (encodeLabeling L Ms.label) v = Ms.label v :=
    fun v hv => parseLabeling_encodeLabeling (sortedSeq_nodup outP) hMs_len (mem_sortedSeq.mpr hv)
  refine ⟨encodeLabeling_length hMs_len, ?_, ?_⟩
  · exact evalLabel_eq_merkleLabel_of_agree Ms hparse
      (outNbhd_labelDetermines G.dag (spec.idPaths_valid i hi1))
  · rw [hparse _ (spec.sink_mem_outNbhd i hi1)]
    exact sequenceGraph_label_sink G.dag G.sinkEmbed_inj G.sinkEmbed_isSink enc k h h_len s
      hi1 (by omega)

/-- Soundness of identifier verification (Section 5.4, `main.tex:631–633`): if `verifyIdentifier`
accepts `(x, digest s, idProof, s.length)`, then either `x = s[s.length - 1]` or `h` has a
collision. -/
theorem verifyIdentifier_sound {V U : Type*} [LinearOrder V] {G : TPAG V}
    (spec : IdentifierSpec G) (enc : U ↪ List Bool) (k : ℕ)
    (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    {s : List U} {x : U} {idProof : List Bool} (hs1 : 1 ≤ s.length)
    (hver : verifyIdentifier spec enc k h x (tpasDigest G enc k h h_len s)
      idProof s.length = true) :
    x = s[s.length - 1]'(by omega) ∨ HasHashCollision h := by
  by_cases hcol : HasHashCollision h
  · exact Or.inr hcol
  · left
    have hs0 : s.length ≠ 0 := by omega
    rw [tpasDigest_of_pos G enc k h h_len hs0,
      verifyIdentifier_of_pos spec enc k h _ _ _ hs1] at hver
    obtain ⟨hlen, heval, hsink⟩ := hver
    set Ms := sequenceGraph G.dag G.sinkEmbed enc k h h_len s
    set outP := G.dag.outNbhdFinset (spec.idPaths s.length)
    set L := sortedSeq outP
    set p' := parseLabeling L k idProof
    let sp : SubgraphProof Ms {G.sinkEmbed s.length} (G.digestVertex s.length) :=
      { paths := spec.idPaths s.length
        paths_valid := spec.idPaths_valid s.length hs1
        target_subset := Set.singleton_subset_iff.mpr (spec.sink_mem_outNbhd s.length hs1)
        claimedDigest := Ms.label (G.digestVertex s.length)
        boundaryLabel := p'
        boundaryLabel_length := fun u hu =>
          parseLabeling_length (sortedSeq_nodup outP) hlen (mem_sortedSeq.mpr hu) }
    have hagree := subgraph_proof_agree_of_no_collision Ms sp rfl heval hcol
    have hlbl : p' (G.sinkEmbed s.length) = Ms.label (G.sinkEmbed s.length) :=
      hagree _ (spec.sink_mem_outNbhd s.length hs1)
    have hsink_s := sequenceGraph_label_sink G.dag G.sinkEmbed_inj G.sinkEmbed_isSink enc k h
      h_len s hs1 le_rfl
    have hheq : h (enc x) = h (enc (s[s.length - 1]'(by omega))) := by
      rw [← hsink, hlbl, hsink_s]
    by_contra hne
    exact hcol ⟨enc x, enc (s[s.length - 1]'(by omega)), fun he => hne (enc.injective he), hheq⟩

/-- Completeness of relative timestamping via TPAS + identifiers (Section 5.4, `main.tex:633`). -/
theorem verifyTimestamp_complete {V U : Type*} [LinearOrder V] {G : TPAG V}
    (spec : IdentifierSpec G) (enc : U ↪ List Bool) (k : ℕ)
    (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    {s t : List U} (hpre : s <+: t) (hs1 : 1 ≤ s.length) :
    have ht1 : 1 ≤ t.length := le_trans hs1 hpre.length_le
    verifyTimestamp spec enc k h (s[s.length - 1]'(by omega)) (t[t.length - 1]'(by omega))
      (tpasDigest G enc k h h_len s) (tpasDigest G enc k h h_len t)
      (tpasCertify G enc k h h_len s t)
      (makeIdentifier spec enc k h h_len s s.length)
      (makeIdentifier spec enc k h h_len t t.length)
      s.length t.length = true := by
  have ht1 : 1 ≤ t.length := le_trans hs1 hpre.length_le
  rw [verifyTimestamp_eq_true_iff]
  exact ⟨tpas_complete G enc k h h_len hpre,
    verifyIdentifier_complete spec enc k h h_len hs1 rfl,
    verifyIdentifier_complete spec enc k h h_len ht1 rfl⟩

/-- Soundness of relative timestamping (Section 5.4, `main.tex:633`): verifying the prefix
certificate and both identifiers certifies that `s <+: t`, `x` is the `s.length`-th event of `t`,
and `y` is the `t.length`-th event of `t`, or yields a hash collision. -/
theorem verifyTimestamp_sound {V U : Type*} [LinearOrder V] {G : TPAG V}
    (spec : IdentifierSpec G) (enc : U ↪ List Bool) (k : ℕ)
    (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    {s t : List U} {x y : U} {cert id_s id_t : List Bool}
    (hs1 : 1 ≤ s.length) (ht1 : 1 ≤ t.length)
    (hver : verifyTimestamp spec enc k h x y
      (tpasDigest G enc k h h_len s) (tpasDigest G enc k h h_len t)
      cert id_s id_t s.length t.length = true) :
    (s <+: t ∧ x = s[s.length - 1]'(by omega) ∧ y = t[t.length - 1]'(by omega)) ∨
      HasHashCollision h := by
  rw [verifyTimestamp_eq_true_iff] at hver
  obtain ⟨hpas, hids, hidt⟩ := hver
  rcases tpas_sound_committed_pair G enc k h h_len hpas with ⟨hpre, _⟩ | hcol
  · rcases verifyIdentifier_sound spec enc k h h_len hs1 hids with hx | hcol
    · rcases verifyIdentifier_sound spec enc k h h_len ht1 hidt with hy | hcol
      · exact Or.inl ⟨hpre, hx, hy⟩
      · exact Or.inr hcol
    · exact Or.inr hcol
  · exact Or.inr hcol

end Papers.arxiv_2308_13836
