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

public import Papers.arxiv_2308_13836.Hypercore
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith

/-!
# Certificate Transparency Logs `G_ct` (`arXiv:2308.13836`, Section 6.7)

This module formalizes Section 6.7 (`main.tex:838–857`):

- `CTVertex` (`tree v | merge n j`), canonical `LinearOrder` via `Nat.pair`, `ctRootsList`
  (ascending-height ordering of `treeRoots n`), `ctOut` (iteratively merging the two smallest
  trees), and terminating `ctDAG : FiniteOutDAG CTVertex`.
- `ct_outDegree_le_two`: every vertex of `G_ct` has constant-bounded out-degree `≤ 2`
  (`main.tex:851`).
- `ctGraph : TPAG CTVertex`, `ctCertPool`, `ctDigestPool`.
- `ct_contraction_to_hypercore`: exact graph contraction `ctContract : CTVertex → HyperVertex`
  collapsing each `n`'s merge tree onto `HyperVertex.digest n` (`main.tex:849`).
- `ct_certPool_valid`, `ct_certPool_card` (`= 2 * Nat.clog 2 n` for `n ≥ 2`, `main.tex:849–851`),
  `ct_digestPool_valid`, and `ct_vertices_superlinear` (`Ω(n log n)` merge vertices,
  `main.tex:851`).
-/

public section

namespace Papers.arxiv_2308_13836

/-! ## Vertex Carrier, Binary Merge Tree, and `ctDAG` (`main.tex:840`) -/

/-- Vertices of the Certificate Transparency graph `G_ct`: vertices of `G_tree` plus binary merge
nodes `merge n j` (`0 ≤ j < |(natBits n)| - 1`) combining the two smallest remaining roots of
`[G_tree]_n` (`main.tex:840`). -/
inductive CTVertex : Type
  | tree (v : TreeVertex)
  | merge (n j : ℕ)
  deriving DecidableEq, Repr

/-- Injective encoding of `CTVertex` into `ℕ` via `Nat.pair`. -/
@[expose] def CTVertex.toNat : CTVertex → ℕ
  | .tree v => 2 * v.toNat
  | .merge n j => 2 * Nat.pair n j + 1

/-- `CTVertex.toNat` is injective. -/
theorem CTVertex.toNat_injective : Function.Injective CTVertex.toNat := by
  intro a b h
  cases a with
  | tree v₁ =>
    cases b with
    | tree v₂ =>
      simp only [CTVertex.toNat] at h
      exact congrArg CTVertex.tree (TreeVertex.toNat_injective (by omega))
    | merge _ _ => simp only [CTVertex.toNat] at h; omega
  | merge n₁ j₁ =>
    cases b with
    | tree _ => simp only [CTVertex.toNat] at h; omega
    | merge n₂ j₂ =>
      simp only [CTVertex.toNat] at h
      have hpair : Nat.pair n₁ j₁ = Nat.pair n₂ j₂ := by omega
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hpair
      rfl

/-- Canonical `LinearOrder` on `CTVertex`. -/
instance CTVertex.instLinearOrder : LinearOrder CTVertex :=
  LinearOrder.lift' CTVertex.toNat CTVertex.toNat_injective

/-- Sorted list of roots of `[G_tree]_n` ordered from smallest tree height to largest
(`main.tex:840`). -/
@[expose] def ctRootsList (n : ℕ) : List TreeVertex :=
  ((natBits n).sort (· ≤ ·)).map fun k => TreeVertex.inner ((n / 2 ^ k) * 2 ^ k) k

/-- Length of `ctRootsList n` equals `(natBits n).card`. -/
theorem ctRootsList_length (n : ℕ) : (ctRootsList n).length = (natBits n).card := by
  simp [ctRootsList]

/-- Membership in `ctRootsList n` is exact membership in `treeRoots n`. -/
theorem mem_ctRootsList_iff {n : ℕ} {v : TreeVertex} :
    v ∈ ctRootsList n ↔ v ∈ treeRoots n := by
  simp [ctRootsList, mem_treeRoots_image_iff]

/-- Out-neighbors of `G_ct` (`main.tex:840`): inherits `G_tree`, merges the two smallest roots at
`merge n 0`, and folds each next root at `merge n (j + 1)`. -/
@[expose] def ctOut : CTVertex → Finset CTVertex
  | .tree v => (treeOut v).image CTVertex.tree
  | .merge n 0 =>
      if h : 2 ≤ (ctRootsList n).length then
        {.tree ((ctRootsList n)[0]'(by omega)), .tree ((ctRootsList n)[1]'(by omega))}
      else
        ∅
  | .merge n (j + 1) =>
      if h : j + 2 < (ctRootsList n).length then
        {.merge n j, .tree ((ctRootsList n)[j + 2]'h)}
      else
        ∅

/-- Termination rank for `G_ct`. -/
@[expose] def CTVertex.rank : CTVertex → ℕ
  | .tree v => v.rank
  | .merge n j => n + 2 + j

/-- Every edge of `ctOut` strictly decreases `CTVertex.rank`. -/
theorem ctOut_rank_lt {v w : CTVertex} (hw : w ∈ ctOut v) : w.rank < v.rank := by
  have hroot_rank : ∀ n (r : TreeVertex), r ∈ ctRootsList n → r.rank < n + 2 := by
    intro n r hr
    obtain ⟨_, k, rfl, hk, _, _, _, _, _⟩ := treeRoots_mem_bounds (mem_ctRootsList_iff.mp hr)
    have hmod := mem_natBits_iff.mp hk
    have hpos : 1 ≤ n / 2 ^ k := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod; simp at hmod
    have hle : 2 ^ k ≤ n := by simpa using (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp hpos
    have hlt : k < 2 ^ k := Nat.lt_two_pow_self
    simp only [TreeVertex.rank_inner]; omega
  cases v with
  | tree u =>
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hw
    exact treeOut_rank_lt hu'
  | merge n j =>
    cases j with
    | zero =>
      simp only [ctOut] at hw
      split_ifs at hw with h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hroot_rank n _ (List.getElem_mem _)
        · exact hroot_rank n _ (List.getElem_mem _)
      · simp at hw
    | succ j =>
      simp only [ctOut] at hw
      split_ifs at hw with hj
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · simp only [CTVertex.rank]; omega
        · have := hroot_rank n ((ctRootsList n)[j + 2]'hj) (List.getElem_mem hj)
          simp only [CTVertex.rank]; omega
      · simp at hw

/-- Certificate Transparency underlying DAG `G_ct` (`main.tex:840`). -/
@[expose] def ctDAG : FiniteOutDAG CTVertex where
  graph := ⟨fun v w => w ∈ ctOut v⟩
  terminating := Subrelation.wf (fun {_ _} h => ctOut_rank_lt h) (measure CTVertex.rank).wf
  outFinset := ctOut
  mem_outFinset := Iff.rfl

/-- **Constant Out-Degree `≤ 2` of `G_ct` (`main.tex:851`)**:
every vertex of `G_ct` has at most 2 outgoing edges! -/
theorem ct_outDegree_le_two (v : CTVertex) : (ctDAG.outFinset v).card ≤ 2 := by
  change (ctOut v).card ≤ 2
  cases v with
  | tree u =>
    cases u with
    | sink _ => simp [ctOut, treeOut_sink]
    | inner i k =>
      cases k with
      | zero =>
        simp only [ctOut, treeOut_inner_zero]
        split_ifs <;> simp
      | succ k =>
        simp only [ctOut, treeOut_inner_succ]
        split_ifs
        · exact le_trans Finset.card_image_le Finset.card_le_two
        · simp
  | merge n j =>
    cases j with
    | zero =>
      simp only [ctOut]
      split_ifs
      · exact Finset.card_le_two
      · simp
    | succ j =>
      simp only [ctOut]
      split_ifs
      · exact Finset.card_le_two
      · simp

/-- Digest vertex of `G_ct` (`main.tex:840`): the unique root `(n, minBit n)` when `n` is a power
of two, otherwise the top merge vertex `merge n ((natBits n).card - 2)`. -/
@[expose] def ctDigestVertex (n : ℕ) : CTVertex :=
  if (natBits n).card = 1 then
    CTVertex.tree (TreeVertex.inner n (minBit n))
  else
    CTVertex.merge n ((natBits n).card - 2)

/-- Merge vertices belonging to digest `n` when `2 ≤ (natBits n).card`. -/
@[expose] def ctMergeVertices (n : ℕ) : Finset CTVertex :=
  (Finset.range ((natBits n).card - 1)).image (CTVertex.merge n)

/-- Certificate path-union of `G_ct` (`main.tex:849`, stopping just before `dock(len_s)`). -/
@[expose] def ctCertVertices (len_s len_t : ℕ) : Finset CTVertex :=
  if (natBits len_t).card = 1 then
    (merkleCertPath len_s len_t).image CTVertex.tree
  else
    ctMergeVertices len_t ∪ (merkleCertPath len_s len_t).image CTVertex.tree

/-- Certificate pool of `G_ct` (`main.tex:849`): embedded `treeCertPool n`. -/
@[expose] def ctCertPool (n : ℕ) : Finset CTVertex :=
  (treeCertPool n).image CTVertex.tree

/-- Digest pool of `G_ct` (`main.tex:849`): embedded `treeRoots n`. -/
@[expose] def ctDigestPool (n : ℕ) : Finset CTVertex :=
  (treeRoots n).image CTVertex.tree

/-! ## Merge-Tree Reachability, Label Determination, and `ctGraph : TPAG CTVertex` -/

private theorem ct_tree_labelDetermines {U : Set TreeVertex} {v : TreeVertex}
    (h : LabelDetermines merkleTreeDAG.graph U v) :
    LabelDetermines ctDAG.graph (CTVertex.tree '' U) (.tree v) := by
  intro π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
  have hall_tree : ∀ l : List CTVertex, l.IsChain ctDAG.graph.Adj →
      ∀ a, l.head? = some (.tree a) →
        ∃ l' : List TreeVertex,
          l = l'.map CTVertex.tree ∧ l'.IsChain merkleTreeDAG.graph.Adj := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons x xs ih =>
      intro hc a hh
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases xs with
      | nil => exact ⟨[a], rfl, List.IsChain.singleton a⟩
      | cons y ys =>
        have hxy : y ∈ ctOut (.tree a) := List.IsChain.rel hc
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxy
        obtain ⟨bs', hbs', hch'⟩ := ih hc.tail b rfl
        refine ⟨a :: bs', by simp [hbs'], ?_⟩
        cases bs' with
        | nil => simp at hbs'
        | cons b' bs'' =>
          have hb_eq : b' = b := CTVertex.tree.inj (List.cons.inj hbs').1.symm
          subst hb_eq
          exact List.IsChain.cons_cons hb hch'
  obtain ⟨π', rfl, hch'⟩ := hall_tree π hchain v hhead
  cases π' with
  | nil => simp at hhead
  | cons a as =>
    simp only [List.map_cons, List.head?_cons, Option.some.injEq, CTVertex.tree.injEq] at hhead
    subst hhead
    have hne : a :: as ≠ [] := List.cons_ne_nil a as
    have hlast_opt : ∃ s', (a :: as).getLast? = some s' ∧ CTVertex.tree s' = s := by
      refine ⟨(a :: as).getLast hne, List.getLast?_eq_some_getLast hne, ?_⟩
      have h1 : ((a :: as).map CTVertex.tree).getLast? =
          some (CTVertex.tree ((a :: as).getLast hne)) := by
        rw [List.getLast?_eq_some_getLast (by simp), List.getLast_map]
      exact Option.some.inj (h1.symm.trans hlast)
    obtain ⟨s', hs'_last, rfl⟩ := hlast_opt
    have hs'_sink : IsSink merkleTreeDAG.graph s' := by
      rw [isSink_iff]
      intro w hw
      exact isSink_iff.mp hs (.tree w) (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
    obtain ⟨u, hu, huU⟩ := h (a :: as) ⟨s', ⟨hch', rfl, hs'_last⟩, hs'_sink⟩
    exact ⟨.tree u, List.mem_map_of_mem hu, Set.mem_image_of_mem _ huU⟩

private theorem ct_outNbhd_image (P : Finset TreeVertex) :
    ctDAG.outNbhdFinset (P.image CTVertex.tree) =
      (merkleTreeDAG.outNbhdFinset P).image CTVertex.tree := by
  ext v
  simp only [ctDAG.mem_outNbhdFinset, Finset.mem_image]
  constructor
  · rintro ⟨hvnot, u, ⟨u', hu', rfl⟩, huv⟩
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp huv
    refine ⟨v', merkleTreeDAG.mem_outNbhdFinset.mpr ⟨?_, u', hu', hv'⟩, rfl⟩
    intro hv_in; exact hvnot ⟨v', hv_in, rfl⟩
  · rintro ⟨v', hv', rfl⟩
    obtain ⟨hvnot, u', hu', huv⟩ := merkleTreeDAG.mem_outNbhdFinset.mp hv'
    refine ⟨?_, .tree u', ⟨u', hu', rfl⟩, Finset.mem_image.mpr ⟨v', huv, rfl⟩⟩
    rintro ⟨w, hw, heq⟩
    exact hvnot (CTVertex.tree.inj heq ▸ hw)

/-- Core merge-chain properties when `2 ≤ (natBits n).card`:
(1) every merge node `merge n j` (`j < card - 1`) is not a sink and reaches `merge n i` for `i ≤ j`;
(2) every `r ∈ treeRoots n` is a direct child of some `merge n j ∈ ctMergeVertices n`;
(3) `ctDigestPool n` label-determines every `merge n j` (`j < card - 1`). -/
private theorem ctMerge_props {n : ℕ} (h2 : 2 ≤ (natBits n).card) :
    (∀ j < (natBits n).card - 1, ¬ IsSink ctDAG.graph (.merge n j)) ∧
    (∀ j₁ j₂ (h12 : j₁ ≤ j₂) (h2lt : j₂ < (natBits n).card - 1),
      Relation.ReflTransGen (ctDAG.graph.induce (ctMergeVertices n : Set CTVertex)).Adj
        ⟨.merge n j₂,
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j₂, Finset.mem_range.mpr h2lt, rfl⟩)⟩
        ⟨.merge n j₁,
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j₁, Finset.mem_range.mpr (by omega), rfl⟩)⟩) ∧
    (∀ r ∈ treeRoots n, ∃ j < (natBits n).card - 1, ctDAG.graph.Adj (.merge n j) (.tree r)) ∧
    (∀ j < (natBits n).card - 1,
      LabelDetermines ctDAG.graph (ctDigestPool n : Set CTVertex) (.merge n j)) := by
  have hlen : (ctRootsList n).length = (natBits n).card := ctRootsList_length n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [isSink_iff]; intro hsink
    cases j with
    | zero =>
      exact hsink (.tree ((ctRootsList n)[0]'(by omega)))
        (by change _ ∈ ctOut (.merge n 0); simp [ctOut, show 2 ≤ (ctRootsList n).length by omega])
    | succ j =>
      exact hsink (.merge n j)
        (by
          change _ ∈ ctOut (.merge n (j + 1))
          simp [ctOut, show j + 2 < (ctRootsList n).length by omega])
  · intro j₁ j₂ h12 h2lt
    induction j₂ with
    | zero =>
      have hj1 : j₁ = 0 := by omega
      subst hj1; exact Relation.ReflTransGen.refl
    | succ k ih =>
      by_cases hEq : j₁ = k + 1
      · subst hEq; exact Relation.ReflTransGen.refl
      · have hadj : (ctDAG.graph.induce (ctMergeVertices n : Set CTVertex)).Adj
            ⟨.merge n (k + 1), Finset.mem_coe.mpr
              (Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr h2lt, rfl⟩)⟩
            ⟨.merge n k, Finset.mem_coe.mpr
              (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)⟩ := by
          rw [Digraph.induce_adj]
          change CTVertex.merge n k ∈ ctOut (.merge n (k + 1))
          simp [ctOut, show k + 2 < (ctRootsList n).length by omega]
        exact Relation.ReflTransGen.head hadj (ih (by omega) (by omega))
  · intro r hr
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (mem_ctRootsList_iff.mpr hr)
    cases idx with
    | zero =>
      refine ⟨0, by omega, ?_⟩
      change _ ∈ ctOut (.merge n 0)
      simp [ctOut, show 2 ≤ (ctRootsList n).length by omega]
    | succ idx' =>
      cases idx' with
      | zero =>
        refine ⟨0, by omega, ?_⟩
        change _ ∈ ctOut (.merge n 0)
        simp [ctOut, show 2 ≤ (ctRootsList n).length by omega]
      | succ j =>
        refine ⟨j + 1, by omega, ?_⟩
        change _ ∈ ctOut (.merge n (j + 1))
        simp [ctOut, show j + 2 < (ctRootsList n).length by omega]
  · intro j
    induction j with
    | zero =>
      intro _ π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
      cases π with
      | nil => simp at hhead
      | cons a as =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        cases as with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
          exact (isSink_iff.mp hs (.tree ((ctRootsList n)[0]'(by omega)))
            (by
              change _ ∈ ctOut (.merge n 0)
              simp [ctOut, show 2 ≤ (ctRootsList n).length by omega])).elim
        | cons b bs =>
          have hab : b ∈ ctOut (.merge n 0) := List.IsChain.rel hchain
          simp only [ctOut, show 2 ≤ (ctRootsList n).length by omega, ↓reduceDIte,
            Finset.mem_insert, Finset.mem_singleton] at hab
          rcases hab with rfl | rfl
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..),
              Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨_, mem_ctRootsList_iff.mp (List.getElem_mem _), rfl⟩)⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..),
              Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨_, mem_ctRootsList_iff.mp (List.getElem_mem _), rfl⟩)⟩
    | succ j ih =>
      intro hj π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
      cases π with
      | nil => simp at hhead
      | cons a as =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        cases as with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
          exact (isSink_iff.mp hs (.merge n j)
            (by
              change _ ∈ ctOut (.merge n (j + 1))
              simp [ctOut, show j + 2 < (ctRootsList n).length by omega])).elim
        | cons b bs =>
          have hab : b ∈ ctOut (.merge n (j + 1)) := List.IsChain.rel hchain
          simp only [ctOut, show j + 2 < (ctRootsList n).length by omega, ↓reduceDIte,
            Finset.mem_insert, Finset.mem_singleton] at hab
          rcases hab with rfl | rfl
          · have hmax : IsMaximalPathFrom ctDAG.graph (.merge n j) (.merge n j :: bs) :=
              ⟨s, ⟨hchain.tail, rfl, by simpa using hlast⟩, hs⟩
            obtain ⟨u, hu, huU⟩ := ih (by omega) _ hmax
            exact ⟨u, List.mem_cons_of_mem _ hu, huU⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..),
              Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨_, mem_ctRootsList_iff.mp (List.getElem_mem _), rfl⟩)⟩

/-- Certificate Transparency Log `G_ct` as a `TPAG CTVertex` (`main.tex:840–849`). -/
@[expose] def ctGraph : TPAG CTVertex where
  dag := ctDAG
  sinkEmbed := fun n => CTVertex.tree (.sink n)
  sinkEmbed_inj := fun _ _ _ _ h => TreeVertex.sink.inj (CTVertex.tree.inj h)
  sinkEmbed_isSink := fun n _ => by
    rw [isSink_iff]; intro w hw; simp [ctDAG, ctOut, treeOut_sink] at hw
  digestVertex := ctDigestVertex
  commitSet := ctDigestPool
  certificateVertices := ctCertVertices
  digestVertex_tight := fun n hn => by
    have hcard_pos : 1 ≤ (natBits n).card := Finset.card_pos.mpr (natBits_nonempty hn)
    have htight := treeRoots_tightCommitment n
    have hsing_roots : (natBits n).card = 1 →
        treeRoots n = {TreeVertex.inner n (minBit n)} := by
      intro h1
      have ⟨_, _, _, _, hmem⟩ := minBit_spec hn
      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem)
        (by rw [treeRoots_card_eq, h1, Finset.card_singleton])).symm
    have hsink_eq : sinkPrefix (fun i => CTVertex.tree (.sink i)) n =
        CTVertex.tree '' sinkPrefix TreeVertex.sink n := by
      ext x
      simp only [mem_sinkPrefix_iff, Set.mem_image]
      constructor
      · rintro ⟨i, hi1, hi2, rfl⟩; exact ⟨.sink i, ⟨i, hi1, hi2, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, hi1, hi2, rfl⟩, rfl⟩; exact ⟨i, hi1, hi2, rfl⟩
    rw [hsink_eq]
    constructor
    · intro x hx
      obtain ⟨s, hs_pref, rfl⟩ := hx
      obtain ⟨r, hr_mem, hreach_r⟩ := Set.mem_iUnion₂.mp (htight.1 hs_pref)
      have hreach_c : Relation.ReflTransGen ctDAG.graph.Adj (.tree r) (.tree s) := by
        have hlift_r : ∀ a b, Relation.ReflTransGen merkleTreeDAG.graph.Adj a b →
            Relation.ReflTransGen ctDAG.graph.Adj (.tree a) (.tree b) := by
          intro a b hab
          induction hab with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hadj ih =>
            exact Relation.ReflTransGen.tail ih (Finset.mem_image.mpr ⟨_, hadj, rfl⟩)
        exact hlift_r r s hreach_r
      refine Set.mem_iUnion₂.mpr ⟨ctDigestVertex n, Set.mem_singleton _, ?_⟩
      unfold ctDigestVertex
      split_ifs with h1
      · rw [hsing_roots h1, Finset.coe_singleton, Set.mem_singleton_iff] at hr_mem
        rw [← hr_mem]; exact hreach_c
      · have hge2 : 2 ≤ (natBits n).card := by omega
        obtain ⟨_, hmerge_reach, hroot_edge, _⟩ := ctMerge_props hge2
        obtain ⟨j, hj, hadj_r⟩ := hroot_edge r (Finset.mem_coe.mp hr_mem)
        have htop_j := hmerge_reach j ((natBits n).card - 2) (by omega) (by omega)
        have htop_j_dag : Relation.ReflTransGen ctDAG.graph.Adj
            (.merge n ((natBits n).card - 2)) (.merge n j) := by
          have hlift : ∀ a b,
              Relation.ReflTransGen
                (ctDAG.graph.induce (ctMergeVertices n : Set CTVertex)).Adj a b →
              Relation.ReflTransGen ctDAG.graph.Adj a.1 b.1 := by
            intro a b hrab
            induction hrab with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hadj ih => exact Relation.ReflTransGen.tail ih ((Digraph.induce_adj).mp hadj)
          exact hlift _ _ htop_j
        exact htop_j_dag.trans (Relation.ReflTransGen.head hadj_r hreach_c)
    · intro v hv
      rw [Set.mem_singleton_iff.mp hv]
      have hdet_roots : LabelDeterminesSet ctDAG.graph
          (CTVertex.tree '' sinkPrefix TreeVertex.sink n) (ctDigestPool n : Set CTVertex) := by
        intro w hw
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
        exact ct_tree_labelDetermines (htight.2 r (Finset.mem_coe.mpr hr))
      unfold ctDigestVertex
      split_ifs with h1
      · have ⟨_, _, _, _, hmem⟩ := minBit_spec hn
        exact hdet_roots _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hmem, rfl⟩))
      · have hge2 : 2 ≤ (natBits n).card := by omega
        obtain ⟨_, _, _, hdet_m⟩ := ctMerge_props hge2
        exact labelDetermines_trans (hdet_m ((natBits n).card - 2) (by omega)) hdet_roots
  commitSet_determines := fun n hn => by
    unfold ctDigestVertex ctDigestPool
    split_ifs with h1
    · have ⟨_, _, _, _, hmem⟩ := minBit_spec hn
      exact labelDetermines_of_mem (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hmem, rfl⟩))
    · have hcard_pos : 1 ≤ (natBits n).card := Finset.card_pos.mpr (natBits_nonempty hn)
      have hge2 : 2 ≤ (natBits n).card := by omega
      exact (ctMerge_props hge2).2.2.2 ((natBits n).card - 2) (by omega)
  certificateVertices_union := fun {len_s len_t} hs hlt => by
    obtain ⟨_, hns_tree, hreach_tree, _, hpow1⟩ := merkleCertPath_props hs hlt
    have ⟨_, _, _, _, hroot_k, _⟩ := hyperCoverHeight_spec hs (le_of_lt hlt)
    unfold ctDigestVertex ctCertVertices
    split_ifs with h1
    · obtain ⟨hz_lt, _⟩ := hpow1 h1
      have hk_eq : treeAnc len_s (hyperCoverHeight len_s len_t) =
          TreeVertex.inner len_t (minBit len_t) := by
        have ⟨_, _, _, _, hmem_t⟩ := minBit_spec (by omega : 1 ≤ len_t)
        have hsing : treeRoots len_t = {TreeVertex.inner len_t (minBit len_t)} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem_t)
            (by rw [treeRoots_card_eq, h1, Finset.card_singleton])).symm
        rw [hsing, Finset.mem_singleton] at hroot_k
        exact hroot_k
      have hk_in : treeAnc len_s (hyperCoverHeight len_s len_t) ∈ merkleCertPath len_s len_t :=
        Finset.mem_image.mpr ⟨hyperCoverHeight len_s len_t, Finset.mem_Ioc.mpr ⟨hz_lt, le_rfl⟩, rfl⟩
      have hv_in : CTVertex.tree (.inner len_t (minBit len_t)) ∈
          ((merkleCertPath len_s len_t).image CTVertex.tree : Set CTVertex) := by
        rw [← hk_eq]; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hk_in, rfl⟩)
      refine ⟨hv_in, ?_, ?_⟩
      · intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
        obtain ⟨htop, hr⟩ := hreach_tree u hu
        have hlift : ∀ x y : {v // v ∈ (merkleCertPath len_s len_t : Set TreeVertex)},
            Relation.ReflTransGen
              (merkleTreeDAG.graph.induce (merkleCertPath len_s len_t : Set TreeVertex)).Adj x y →
            Relation.ReflTransGen
              (ctDAG.graph.induce
                ((merkleCertPath len_s len_t).image CTVertex.tree : Set CTVertex)).Adj
              ⟨.tree x.1, Finset.mem_coe.mpr
                (Finset.mem_image.mpr ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩)⟩
              ⟨.tree y.1, Finset.mem_coe.mpr
                (Finset.mem_image.mpr ⟨y.1, Finset.mem_coe.mp y.2, rfl⟩)⟩ := by
          intro x y hrxy
          induction hrxy with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hadj ih =>
            refine Relation.ReflTransGen.tail ih ((Digraph.induce_adj).mpr ?_)
            exact Finset.mem_image.mpr ⟨_, (Digraph.induce_adj).mp hadj, rfl⟩
        have hres := hlift ⟨_, Finset.mem_coe.mpr htop⟩ ⟨u, Finset.mem_coe.mpr hu⟩ hr
        convert hres using 1
        exact Subtype.ext (congrArg CTVertex.tree hk_eq.symm)
      · intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
        rw [isSink_iff]; intro hsink
        exact hns_tree u hu (isSink_iff.mpr fun x hx =>
          hsink (.tree x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    · have hcard_pos : 1 ≤ (natBits len_t).card :=
        Finset.card_pos.mpr (natBits_nonempty (by omega))
      have hge2 : 2 ≤ (natBits len_t).card := by omega
      obtain ⟨hns_m, hmerge_reach, hroot_edge, _⟩ := ctMerge_props hge2
      set P := ctMergeVertices len_t ∪ (merkleCertPath len_s len_t).image CTVertex.tree
      have hv_in : CTVertex.merge len_t ((natBits len_t).card - 2) ∈ (P : Set CTVertex) :=
        Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(natBits len_t).card - 2, Finset.mem_range.mpr (by omega), rfl⟩))
      have hlift_m : ∀ x y : {v // v ∈ (ctMergeVertices len_t : Set CTVertex)},
          Relation.ReflTransGen
            (ctDAG.graph.induce (ctMergeVertices len_t : Set CTVertex)).Adj x y →
          Relation.ReflTransGen (ctDAG.graph.induce (P : Set CTVertex)).Adj
            ⟨x.1, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp x.2))⟩
            ⟨y.1, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp y.2))⟩ := by
        intro x y hrxy
        induction hrxy with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hadj ih =>
          have h : ctDAG.graph.Adj _ _ := (Digraph.induce_adj).mp hadj
          exact Relation.ReflTransGen.tail ih ((Digraph.induce_adj).mpr h)
      refine ⟨hv_in, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hw) with hm | ht
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
          have hjlt := Finset.mem_range.mp hj
          exact hlift_m _ _ (hmerge_reach j ((natBits len_t).card - 2) (by omega) (by omega))
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
          obtain ⟨htop, hr⟩ := hreach_tree u hu
          obtain ⟨j, hj, hadj_r⟩ := hroot_edge _ hroot_k
          have htop_j := hlift_m _ _
            (hmerge_reach j ((natBits len_t).card - 2) (by omega) (by omega))
          have hadj_ind : (ctDAG.graph.induce (P : Set CTVertex)).Adj
              ⟨.merge len_t j, Finset.mem_coe.mpr (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))⟩
              ⟨.tree (treeAnc len_s (hyperCoverHeight len_s len_t)),
                Finset.mem_coe.mpr (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨_, htop, rfl⟩))⟩ :=
            (Digraph.induce_adj).mpr hadj_r
          have hlift_t : ∀ x y : {v // v ∈ (merkleCertPath len_s len_t : Set TreeVertex)},
              Relation.ReflTransGen
                (merkleTreeDAG.graph.induce (merkleCertPath len_s len_t : Set TreeVertex)).Adj x y →
              Relation.ReflTransGen (ctDAG.graph.induce (P : Set CTVertex)).Adj
                ⟨.tree x.1, Finset.mem_coe.mpr (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩))⟩
                ⟨.tree y.1, Finset.mem_coe.mpr (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨y.1, Finset.mem_coe.mp y.2, rfl⟩))⟩ := by
            intro x y hrxy
            induction hrxy with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hadj ih =>
              refine Relation.ReflTransGen.tail ih ((Digraph.induce_adj).mpr ?_)
              exact Finset.mem_image.mpr ⟨_, (Digraph.induce_adj).mp hadj, rfl⟩
          exact htop_j.trans (Relation.ReflTransGen.head hadj_ind
            (hlift_t ⟨_, Finset.mem_coe.mpr htop⟩ ⟨u, Finset.mem_coe.mpr hu⟩ hr))
      · intro w hw
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hw) with hm | ht
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
          exact hns_m j (Finset.mem_range.mp hj)
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
          rw [isSink_iff]; intro hsink
          exact hns_tree u hu (isSink_iff.mpr fun x hx =>
            hsink (.tree x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  commitSet_subset_outNbhd := fun {len_s len_t} hs hlt => by
    obtain ⟨_, _, _, hroots_cov, hpow1⟩ := merkleCertPath_props hs hlt
    intro v hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    rw [ctDAG.mem_outNbhdFinset]
    unfold ctCertVertices
    split_ifs with h1
    · have hout := (hpow1 h1).2 hr
      obtain ⟨hnot, u, hu, huv⟩ := merkleTreeDAG.mem_outNbhdFinset.mp hout
      refine ⟨by simp [hnot], .tree u, Finset.mem_image.mpr ⟨u, hu, rfl⟩,
        Finset.mem_image.mpr ⟨r, huv, rfl⟩⟩
    · have hcard_pos : 1 ≤ (natBits len_t).card :=
        Finset.card_pos.mpr (natBits_nonempty (by omega))
      have hge2 : 2 ≤ (natBits len_t).card := by omega
      obtain ⟨_, _, hroot_edge, _⟩ := ctMerge_props hge2
      obtain ⟨hnot, hrt | hout⟩ := hroots_cov r hr
      · obtain ⟨j, hj, hadj_r⟩ := hroot_edge r hrt
        refine ⟨by simp [ctMergeVertices, hnot], .merge len_t j,
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩), hadj_r⟩
      · obtain ⟨_, u, hu, huv⟩ := merkleTreeDAG.mem_outNbhdFinset.mp hout
        refine ⟨by simp [ctMergeVertices, hnot], .tree u,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩),
          Finset.mem_image.mpr ⟨r, huv, rfl⟩⟩

/-! ## Contraction to Hypercore, Pool Sizes, Validity & Super-Linear Vertices -/

/-- Graph contraction map `ctContract : CTVertex → HyperVertex` collapsing every merge tree
`{merge n j}` onto the single Hypercore digest node `digest n` (`main.tex:849`). -/
@[expose] def ctContract : CTVertex → HyperVertex
  | .tree v => .tree v
  | .merge n _ => .digest n

/-- **Exact Contraction of `G_ct` onto `G_hyper` (`main.tex:849`)**:
(1) every edge `(u, w)` of `G_ct` either contracts to a self-loop (`ctContract u = ctContract w`)
or maps to an edge `(ctContract u, ctContract w)` of `G_hyper`;
(2) conversely, every edge `(x, y)` of `G_hyper` lifts to an edge `(u, w)` of `G_ct` with
`ctContract u = x` and `ctContract w = y`. -/
theorem ct_contraction_to_hypercore :
    (∀ u w, ctDAG.graph.Adj u w →
      ctContract u = ctContract w ∨ hyperDAG.graph.Adj (ctContract u) (ctContract w)) ∧
    (∀ x y, hyperDAG.graph.Adj x y →
      ∃ u w, ctDAG.graph.Adj u w ∧ ctContract u = x ∧ ctContract w = y) := by
  constructor
  · intro u w hadj
    change w ∈ ctOut u at hadj
    cases u with
    | tree v =>
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hadj
      exact Or.inr (Finset.mem_image.mpr ⟨v', hv', rfl⟩)
    | merge n j =>
      have hlen := ctRootsList_length n
      cases j with
      | zero =>
        simp only [ctOut] at hadj
        split_ifs at hadj with h2
        · have hge2 : 2 ≤ (natBits n).card := by omega
          simp only [Finset.mem_insert, Finset.mem_singleton] at hadj
          rcases hadj with rfl | rfl
          · right; change _ ∈ hyperOut (.digest n)
            simp [ctContract, hyperOut_digest, hge2, mem_ctRootsList_iff.mp (List.getElem_mem _)]
          · right; change _ ∈ hyperOut (.digest n)
            simp [ctContract, hyperOut_digest, hge2, mem_ctRootsList_iff.mp (List.getElem_mem _)]
        · simp at hadj
      | succ j =>
        simp only [ctOut] at hadj
        split_ifs at hadj with hj
        · have hge2 : 2 ≤ (natBits n).card := by omega
          simp only [Finset.mem_insert, Finset.mem_singleton] at hadj
          rcases hadj with rfl | rfl
          · exact Or.inl rfl
          · right; change _ ∈ hyperOut (.digest n)
            simp [ctContract, hyperOut_digest, hge2, mem_ctRootsList_iff.mp (List.getElem_mem _)]
        · simp at hadj
  · intro x y hadj
    change y ∈ hyperOut x at hadj
    cases x with
    | tree v =>
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hadj
      exact ⟨.tree v, .tree v', Finset.mem_image.mpr ⟨v', hv', rfl⟩, rfl, rfl⟩
    | digest n =>
      rw [hyperOut_digest] at hadj
      split_ifs at hadj with h2
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hadj
        obtain ⟨j, _, hadj_r⟩ := (ctMerge_props h2).2.2.1 r hr
        exact ⟨.merge n j, .tree r, hadj_r, rfl, rfl⟩
      · simp at hadj

/-- **Exact Positional Certificate Size of `G_ct` (`main.tex:849–851`)**:
for every `n ≥ 2`, `|N⁺_{G_ct}(ctCertPool n)| = 2 * Nat.clog 2 n`. -/
theorem ct_certPool_card {n : ℕ} (hn : 2 ≤ n) :
    (ctGraph.dag.outNbhdFinset (ctCertPool n)).card = 2 * Nat.clog 2 n := by
  change (ctDAG.outNbhdFinset ((treeCertPool n).image CTVertex.tree)).card = 2 * Nat.clog 2 n
  rw [ct_outNbhd_image,
    Finset.card_image_of_injective _ (fun _ _ h => CTVertex.tree.inj h),
    treeCertPool_outNbhd_card hn]

/-- `ctCertPool` is a valid certificate pool for `G_ct` (`main.tex:849`). -/
theorem ct_certPool_valid : IsCertificatePool ctGraph ctCertPool := by
  intro len_s len_t hs hlt
  have ht1 : 1 ≤ len_t := by omega
  have hpath_sub := (merkleCertPath_props hs hlt).1
  have hroots_sub := treeRoots_subset_pool_union_outNbhd ht1
  have hdet_pool : ∀ n, ∀ v ∈ treeCertPool n ∪ merkleTreeDAG.outNbhdFinset (treeCertPool n),
      LabelDetermines ctDAG.graph
        (ctDAG.outNbhdFinset (ctCertPool n) : Set CTVertex) (.tree v) := by
    intro n v hv
    have hEq : (ctDAG.outNbhdFinset (ctCertPool n) : Set CTVertex) =
        CTVertex.tree '' (merkleTreeDAG.outNbhdFinset (treeCertPool n) : Set TreeVertex) := by
      rw [ctCertPool, ct_outNbhd_image, Finset.coe_image]
    rw [hEq]
    rcases Finset.mem_union.mp hv with hpool | hout
    · exact ct_tree_labelDetermines
        (merkleTree_outNbhd_labelDetermines_mem (fun _ hw => treeCertPool_not_isSink hw) hpool)
    · exact labelDetermines_of_mem (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hout))
  intro w hw
  obtain ⟨hw_not, u, hu, huw⟩ := ctDAG.mem_outNbhdFinset.mp (Finset.mem_coe.mp hw)
  change w ∈ ctOut u at huw
  have hu_cases : (∃ j < (natBits len_t).card - 1, u = .merge len_t j) ∨
      (∃ a ∈ merkleCertPath len_s len_t, u = .tree a) := by
    change u ∈ ctCertVertices len_s len_t at hu
    unfold ctCertVertices at hu
    split_ifs at hu with h1
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu; exact Or.inr ⟨a, ha, rfl⟩
    · rcases Finset.mem_union.mp hu with hm | ht
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        exact Or.inl ⟨j, Finset.mem_range.mp hj, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht; exact Or.inr ⟨a, ha, rfl⟩
  rcases hu_cases with ⟨j, hj, rfl⟩ | ⟨a, ha, rfl⟩
  · -- `w` is an out-neighbor of `merge len_t j` outside `ctCertVertices len_s len_t`, so
    -- `w = tree r` with `r ∈ treeRoots len_t`.
    have hw_root : ∃ r ∈ treeRoots len_t, w = .tree r := by
      cases j with
      | zero =>
        simp only [ctOut] at huw
        split_ifs at huw with h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at huw
          rcases huw with rfl | rfl
          · exact ⟨_, mem_ctRootsList_iff.mp (List.getElem_mem _), rfl⟩
          · exact ⟨_, mem_ctRootsList_iff.mp (List.getElem_mem _), rfl⟩
        · simp at huw
      | succ j =>
        simp only [ctOut] at huw
        split_ifs at huw with hj'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at huw
          rcases huw with rfl | rfl
          · exfalso
            apply hw_not
            change CTVertex.merge len_t j ∈ ctCertVertices len_s len_t
            have hne1 : (natBits len_t).card ≠ 1 := by omega
            unfold ctCertVertices
            simp only [hne1, ↓reduceIte]
            exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
          · exact ⟨_, mem_ctRootsList_iff.mp (List.getElem_mem _), rfl⟩
        · simp at huw
    obtain ⟨r, hr, rfl⟩ := hw_root
    exact labelDetermines_mono Set.subset_union_right (hdet_pool len_t r (hroots_sub hr))
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp huw
    rcases Finset.mem_union.mp (hpath_sub ha) with ha_s | ha_t
    · apply labelDetermines_mono Set.subset_union_left
      by_cases hb_s : b ∈ treeCertPool len_s
      · exact hdet_pool len_s b (Finset.mem_union_left _ hb_s)
      · exact hdet_pool len_s b (Finset.mem_union_right _
          (merkleTreeDAG.mem_outNbhdFinset.mpr ⟨hb_s, a, ha_s, hb⟩))
    · apply labelDetermines_mono Set.subset_union_right
      by_cases hb_t : b ∈ treeCertPool len_t
      · exact hdet_pool len_t b (Finset.mem_union_left _ hb_t)
      · exact hdet_pool len_t b (Finset.mem_union_right _
          (merkleTreeDAG.mem_outNbhdFinset.mpr ⟨hb_t, a, ha_t, hb⟩))

/-- `ctDigestPool` is a valid digest pool for `G_ct` (`main.tex:849`). -/
theorem ct_digestPool_valid : IsDigestPool ctGraph ctDigestPool := by
  intro n _
  have hset_eq : (ctDigestPool n : Set CTVertex) ∪ {.tree (.sink (n + 1))} =
      CTVertex.tree '' ((treeRoots n : Set TreeVertex) ∪ {.sink (n + 1)}) := by
    ext x
    simp only [ctDigestPool, Finset.coe_image, Set.mem_union, Set.mem_image,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨r, hr, rfl⟩ | rfl)
      · exact ⟨r, Or.inl hr, rfl⟩
      · exact ⟨.sink (n + 1), Or.inr rfl, rfl⟩
    · rintro ⟨u, hu | rfl, rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr rfl
  have hroots : LabelDeterminesSet ctDAG.graph
      ((ctDigestPool n : Set CTVertex) ∪ {.tree (.sink (n + 1))})
      (ctDigestPool (n + 1) : Set CTVertex) := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [hset_eq]
    exact ct_tree_labelDetermines (treeRoots_labelDetermines_succ n r (Finset.mem_coe.mpr hr))
  refine ⟨?_, hroots⟩
  exact labelDetermines_trans (ctGraph.commitSet_determines (n + 1) (by omega)) hroots

/-- **Super-linear Merge-Vertex Count of `G_ct` (`main.tex:851`)**:
for every `k : ℕ`, the total number of merge vertices across `i = 1, ..., 2^k - 1` satisfies
`2 * ∑_{i=1}^{2^k - 1} |(ctMergeVertices i)| + 2 * (2^k - 1) = k * 2^k` (`Ω(n log n)`). -/
theorem ct_vertices_superlinear (k : ℕ) :
    2 * (∑ i ∈ Finset.Icc 1 (2 ^ k - 1), (ctMergeVertices i).card) + 2 * (2 ^ k - 1) =
      k * 2 ^ k := by
  have hcard_m : ∀ i, (ctMergeVertices i).card = (natBits i).card - 1 := fun i => by
    unfold ctMergeVertices
    rw [Finset.card_image_of_injective _ (fun _ _ h => (CTVertex.merge.inj h).2),
      Finset.card_range]
  have hsum_add : (∑ i ∈ Finset.Icc 1 (2 ^ k - 1), (ctMergeVertices i).card) + (2 ^ k - 1) =
      ∑ i ∈ Finset.Icc 1 (2 ^ k - 1), (natBits i).card := by
    have hconst : (2 ^ k - 1) = ∑ _i ∈ Finset.Icc 1 (2 ^ k - 1), 1 := by
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
    conv_lhs => arg 2; rw [hconst]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hpos : 1 ≤ (natBits i).card := Finset.card_pos.mpr (natBits_nonempty hi1)
    rw [hcard_m i]; omega
  have hrange_eq : Finset.range (2 ^ k) = insert 0 (Finset.Icc 1 (2 ^ k - 1)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  have hsum_range : ∑ i ∈ Finset.range (2 ^ k), (natBits i).card =
      ∑ i ∈ Finset.Icc 1 (2 ^ k - 1), (natBits i).card := by
    rw [hrange_eq, Finset.sum_insert (by simp), natBits_zero, Finset.card_empty, zero_add]
  have hfull := two_mul_sum_natBits_card_range k
  omega

end Papers.arxiv_2308_13836
