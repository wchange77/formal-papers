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

public import Papers.arxiv_2308_13836.MerkleTree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Threaded Authentication Trees `G_tat` (`arXiv:2308.13836`, Section 6.5)

This module formalizes Section 6.5 (`main.tex:790–808`):

- Formalization note (`tatLiteral_has_cycle`): connecting `(n, 0)` to `treeRoots n` (`main.tex:792`)
  creates a self-loop at `(1, 0)` and a directed 2-cycle `(2, 0) → (2, 1) → (2, 0)`.
- Repaired acyclic `tatDAG` and `tatGraph : LinkingSchemeGraph TreeVertex` connecting `(n, 0)` to
  `treeRoots (n - 1)`.
- Exact out-neighborhood equivalence `N⁺_{G_tat}(treeCertPool n) = N⁺_{G_tree}(treeCertPool n)`
  (`tat_outNbhd_treeCertPool`), exact certificate pool size `= 2 * Nat.clog 2 n` (`n ≥ 2`,
  `tat_certPool_card`), `tat_certPool_valid`, and `tat_digestPool_valid`.
- Exact super-linear edge counts (`tat_edges_top_half`, `tat_edges_superlinear`, `main.tex:803`)
  and identifier out-degree witness (`tat_identifier_pow_two`).
-/

public section

namespace Papers.arxiv_2308_13836

/-- Literal `G_tat` out-neighbors from `main.tex:792`, connecting `(n, 0)` to `treeRoots n`. -/
@[expose] def tatLiteralOut : TreeVertex → Finset TreeVertex
  | .inner n 0 => if 1 ≤ n then insert (.sink n) (treeRoots n) else ∅
  | v => treeOut v

/-- Formalization note (`main.tex:792`): connecting `(n, 0)` to `treeRoots n` creates both a
self-loop at `(1, 0)` and a directed 2-cycle `(2, 0) → (2, 1) → (2, 0)`. -/
theorem tatLiteral_has_cycle :
    TreeVertex.inner 1 0 ∈ tatLiteralOut (.inner 1 0) ∧
    TreeVertex.inner 2 1 ∈ tatLiteralOut (.inner 2 0) ∧
    TreeVertex.inner 2 0 ∈ tatLiteralOut (.inner 2 1) := by
  have h1 : TreeVertex.inner 1 0 ∈ treeRoots 1 :=
    mem_treeRoots_iff.mpr ⟨le_rfl, le_rfl, by decide, by decide, by decide⟩
  have h2 : TreeVertex.inner 2 1 ∈ treeRoots 2 :=
    mem_treeRoots_iff.mpr ⟨by decide, le_rfl, by decide, by decide, by decide⟩
  refine ⟨by simp [tatLiteralOut, h1], by simp [tatLiteralOut, h2], ?_⟩
  simp [tatLiteralOut, treeOut_inner_succ]

/-- Repaired acyclic out-neighbors for `G_tat`: connects every `(n, 0)` (`n ≥ 1`) to `sink n` and
to every root in `treeRoots (n - 1)` (acyclic, since every root of `[G_tree]_{n - 1}` has
index `≤ n - 1 < n`). -/
@[expose] def tatOut : TreeVertex → Finset TreeVertex
  | .inner n 0 => if 1 ≤ n then insert (.sink n) (treeRoots (n - 1)) else ∅
  | v => treeOut v

/-- Lexicographic termination rank for `G_tat`: `(index, height + 1)`. -/
@[expose] def tatMeasure : TreeVertex → ℕ × ℕ
  | .sink _ => (0, 0)
  | .inner i k => (i, k + 1)

/-- Every edge of `tatOut` strictly decreases `tatMeasure` lexicographically. -/
theorem tatOut_measure_lt {v w : TreeVertex} (hw : w ∈ tatOut v) :
    Prod.Lex (· < ·) (· < ·) (tatMeasure w) (tatMeasure v) := by
  cases v with
  | sink n => simp [tatOut, treeOut_sink] at hw
  | inner i k =>
    cases k with
    | zero =>
      simp only [tatOut] at hw
      split_ifs at hw with hi
      · simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hroot
        · exact Prod.Lex.left _ _ (by omega)
        · obtain ⟨j, r, rfl, _, _, _, hle, _, _⟩ := treeRoots_mem_bounds hroot
          exact Prod.Lex.left _ _ (by omega)
      · simp at hw
    | succ k =>
      simp only [tatOut, treeOut_inner_succ] at hw
      split_ifs at hw with h1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Prod.Lex.right _ (Nat.lt_succ_self _)
        · exact Prod.Lex.left _ _ (by have := Nat.one_le_pow k 2 (by decide); omega)
      · simp at hw

/-- Repaired Threaded Authentication Tree DAG `G_tat` (`main.tex:792`). -/
@[expose] def tatDAG : FiniteOutDAG TreeVertex where
  graph := ⟨fun v w => w ∈ tatOut v⟩
  terminating :=
    Subrelation.wf (fun {_ _} h => tatOut_measure_lt h)
      (InvImage.wf tatMeasure (WellFounded.prod_lex wellFounded_lt wellFounded_lt))
  outFinset := tatOut
  mem_outFinset := Iff.rfl

/-- Every edge of `G_tree` is also an edge of `G_tat`. -/
theorem merkleTree_adj_imp_tat {v w : TreeVertex}
    (h : merkleTreeDAG.graph.Adj v w) : tatDAG.graph.Adj v w := by
  rw [merkleTreeDAG_adj_iff] at h
  cases v with
  | sink _ => simp [treeOut_sink] at h
  | inner i k =>
    cases k with
    | zero =>
      simp only [treeOut_inner_zero] at h
      split_ifs at h with hi
      · simp only [Finset.mem_singleton] at h; subst h
        change TreeVertex.sink i ∈ tatOut (.inner i 0)
        simp [tatOut, hi]
      · simp at h
    | succ k => exact h

/-- Every `TreeVertex.sink n` is a sink of `tatDAG`. -/
theorem tat_sink_isSink (n : ℕ) : IsSink tatDAG.graph (.sink n) := by
  rw [isSink_iff]
  intro w hw; simp [tatDAG, tatOut, treeOut_sink] at hw

/-- Every valid internal node is not a sink of `tatDAG`. -/
theorem tat_inner_not_isSink {i k : ℕ} (hi : 1 ≤ i) (hdvd : 2 ^ k ∣ i) :
    ¬ IsSink tatDAG.graph (.inner i k) := by
  rw [isSink_iff]
  intro hsink
  exact merkleTree_inner_not_isSink hi hdvd (isSink_iff.mpr fun w hw =>
    hsink w (merkleTree_adj_imp_tat hw))

/-- Explicit computable root height in `natBits (len_t - 1)` covering `len_s`
(`1 ≤ len_s < len_t`). -/
@[expose] def tatCoverHeight (len_s len_t : ℕ) : ℕ :=
  let S := (natBits (len_t - 1)).filter fun k =>
    ((len_t - 1) / 2 ^ k) * 2 ^ k - 2 ^ k < len_s ∧ len_s ≤ ((len_t - 1) / 2 ^ k) * 2 ^ k
  if hne : S.Nonempty then S.min' hne else 0

/-- Specification of `tatCoverHeight len_s len_t`: gives the unique root of `[G_tree]_{len_t - 1}`
covering `len_s`, which equals `treeAnc len_s (tatCoverHeight len_s len_t)`. -/
theorem tatCoverHeight_spec {len_s len_t : ℕ} (hs : 1 ≤ len_s) (hlt : len_s < len_t) :
    tatCoverHeight len_s len_t ∈ natBits (len_t - 1) ∧
    treeAnc len_s (tatCoverHeight len_s len_t) =
      TreeVertex.inner (((len_t - 1) / 2 ^ tatCoverHeight len_s len_t) *
        2 ^ tatCoverHeight len_s len_t) (tatCoverHeight len_s len_t) ∧
    treeAnc len_s (tatCoverHeight len_s len_t) ∈ treeRoots (len_t - 1) := by
  let S := (natBits (len_t - 1)).filter fun k =>
    ((len_t - 1) / 2 ^ k) * 2 ^ k - 2 ^ k < len_s ∧ len_s ≤ ((len_t - 1) / 2 ^ k) * 2 ^ k
  obtain ⟨k0, hk0, h1, h2⟩ := exists_treeRoot_covering hs (by omega : len_s ≤ len_t - 1)
  have hne : S.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨hk0, h1, h2⟩⟩
  have hval : tatCoverHeight len_s len_t = S.min' hne := by simp [tatCoverHeight, S, hne]
  rw [hval]
  let k := S.min' hne
  have ⟨hk, hlo, hhi⟩ := Finset.mem_filter.mp (Finset.min'_mem S hne)
  have hodd : (len_t - 1) / 2 ^ k % 2 = 1 := mem_natBits_iff.mp hk
  have hpos : 1 ≤ (len_t - 1) / 2 ^ k :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0] at hodd; simp at hodd
  have hanc : treeAnc len_s k = .inner (((len_t - 1) / 2 ^ k) * 2 ^ k) k := by
    rw [treeAnc_eq_inner]
    congr 1
    have hmul : ((len_t - 1) / 2 ^ k - 1) * 2 ^ k + 2 ^ k = ((len_t - 1) / 2 ^ k) * 2 ^ k := by
      have hsub : ((len_t - 1) / 2 ^ k - 1) + 1 = (len_t - 1) / 2 ^ k := by omega
      calc
        ((len_t - 1) / 2 ^ k - 1) * 2 ^ k + 2 ^ k
            = (((len_t - 1) / 2 ^ k - 1) + 1) * 2 ^ k := by ring
        _ = ((len_t - 1) / 2 ^ k) * 2 ^ k := by rw [hsub]
    have hdiv : (len_s - 1) / 2 ^ k = (len_t - 1) / 2 ^ k - 1 := by
      apply Nat.div_eq_of_lt_le
      · change ((len_t - 1) / 2 ^ k) * 2 ^ k - 2 ^ k < len_s at hlo; omega
      · rw [add_mul, one_mul, hmul]
        change len_s ≤ ((len_t - 1) / 2 ^ k) * 2 ^ k at hhi; omega
    rw [hdiv]
    have : (len_t - 1) / 2 ^ k - 1 + 1 = (len_t - 1) / 2 ^ k := by omega
    rw [this]
  refine ⟨hk, hanc, ?_⟩
  rw [hanc]
  exact Finset.mem_image.mpr ⟨k, hk, rfl⟩

/-- Directed certificate path in `G_tat` from `(len_t, 0)` stopping just before `(len_s, 0)`:
`[(len_t, 0), treeAnc len_s k, treeAnc len_s (k - 1), ..., treeAnc len_s 1]`. -/
@[expose] def tatCertList (len_s len_t : ℕ) : List TreeVertex :=
  TreeVertex.inner len_t 0 ::
    ((List.range (tatCoverHeight len_s len_t)).reverse.map fun j => treeAnc len_s (j + 1))

/-- Tight commitment of `(n, 0)` to `sinkPrefix TreeVertex.sink n` in `G_tat` (`main.tex:792`). -/
theorem tat_digestVertex_tight {n : ℕ} (hn : 1 ≤ n) :
    IsTightCommitment tatDAG.graph {TreeVertex.inner n 0}
      (sinkPrefix TreeVertex.sink n) := by
  constructor
  · intro v hv
    obtain ⟨m, ⟨hm1, hmn⟩, rfl⟩ := hv
    refine Set.mem_iUnion₂.mpr ⟨.inner n 0, Set.mem_singleton _, ?_⟩
    by_cases hmn_eq : m = n
    · subst hmn_eq
      exact Relation.ReflTransGen.single
        (by change TreeVertex.sink m ∈ tatOut (.inner m 0); simp [tatOut, hn])
    · obtain ⟨k, hk, h1, h2⟩ := exists_treeRoot_covering hm1 (by omega : m ≤ n - 1)
      have hroot_mem : TreeVertex.inner ((n - 1) / 2 ^ k * 2 ^ k) k ∈ treeRoots (n - 1) :=
        Finset.mem_image.mpr ⟨k, hk, rfl⟩
      have hadj : tatDAG.graph.Adj (.inner n 0) (.inner ((n - 1) / 2 ^ k * 2 ^ k) k) := by
        change _ ∈ tatOut (.inner n 0); simp [tatOut, hn, hroot_mem]
      obtain ⟨_, _, heq, _, _, hi1, _, hdvd, _⟩ := treeRoots_mem_bounds hroot_mem
      obtain ⟨rfl, rfl⟩ := TreeVertex.inner.inj heq
      have hreach_tree := (merkleTree_reach_sink_iff hi1 hdvd).mpr ⟨h1, h2⟩
      exact Relation.ReflTransGen.head hadj
        (Relation.ReflTransGen.mono (fun _ _ h => merkleTree_adj_imp_tat h) _ _ hreach_tree)
  · intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    have hdet_all : ∀ N, ∀ i k, 1 ≤ i → i ≤ N → 2 ^ k ∣ i →
        LabelDetermines tatDAG.graph (sinkPrefix TreeVertex.sink N) (.inner i k) := by
      intro N
      induction N using Nat.strongRecOn with
      | ind N ihN =>
        intro i k
        induction k generalizing i with
        | zero =>
          intro hi1 hiN _ π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
          cases π with
          | nil => simp at hhead
          | cons a as =>
            simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
            cases as with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
              exact (tat_inner_not_isSink hi1 (by simp) hs).elim
            | cons b bs =>
              have hab : b ∈ tatOut (.inner i 0) := List.IsChain.rel hchain
              simp only [tatOut, hi1, ↓reduceIte, Finset.mem_insert] at hab
              rcases hab with rfl | hroot
              · exact ⟨.sink i, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                  ⟨i, ⟨hi1, hiN⟩, rfl⟩⟩
              · obtain ⟨j, r, rfl, _, _, hj1, hjn, hjdvd, _⟩ := treeRoots_mem_bounds hroot
                have hmax : IsMaximalPathFrom tatDAG.graph (.inner j r) (.inner j r :: bs) :=
                  ⟨s, ⟨hchain.tail, rfl, by simpa using hlast⟩, hs⟩
                have hsub : sinkPrefix TreeVertex.sink (i - 1) ⊆ sinkPrefix TreeVertex.sink N := by
                  rintro x ⟨m, ⟨hm1, hm2⟩, rfl⟩
                  exact ⟨m, ⟨hm1, by omega⟩, rfl⟩
                obtain ⟨u, hu, huU⟩ := labelDetermines_mono hsub
                  (ihN (i - 1) (by omega) j r hj1 hjn hjdvd) _ hmax
                exact ⟨u, List.mem_cons_of_mem _ hu, huU⟩
        | succ k ihk =>
          intro hi1 hiN hdvd π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
          cases π with
          | nil => simp at hhead
          | cons a as =>
            simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
            cases as with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
              exact (tat_inner_not_isSink hi1 hdvd hs).elim
            | cons b bs =>
              have hab : b ∈ tatOut (.inner i (k + 1)) := List.IsChain.rel hchain
              simp only [tatOut, treeOut_inner_succ, hi1, hdvd, and_self, ↓reduceIte,
                Finset.mem_insert, Finset.mem_singleton] at hab
              have hdvd_k : 2 ^ k ∣ i := dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) hdvd
              have hge : 2 ^ (k + 1) ≤ i := Nat.le_of_dvd (by omega) hdvd
              have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
              have hsub_pos : 1 ≤ i - 2 ^ k := by have := Nat.one_le_pow k 2 (by decide); omega
              have hsub_dvd : 2 ^ k ∣ i - 2 ^ k :=
                (Nat.dvd_sub_iff_left (by omega) dvd_rfl).mpr hdvd_k
              rcases hab with rfl | rfl
              · have hmax : IsMaximalPathFrom tatDAG.graph (.inner i k) (.inner i k :: bs) :=
                  ⟨s, ⟨hchain.tail, rfl, by simpa using hlast⟩, hs⟩
                obtain ⟨u, hu, huU⟩ := ihk i hi1 hiN hdvd_k _ hmax
                exact ⟨u, List.mem_cons_of_mem _ hu, huU⟩
              · have hmax : IsMaximalPathFrom tatDAG.graph (.inner (i - 2 ^ k) k)
                    (.inner (i - 2 ^ k) k :: bs) :=
                  ⟨s, ⟨hchain.tail, rfl, by simpa using hlast⟩, hs⟩
                obtain ⟨u, hu, huU⟩ := ihk (i - 2 ^ k) hsub_pos (by omega) hsub_dvd _ hmax
                exact ⟨u, List.mem_cons_of_mem _ hu, huU⟩
    exact hdet_all n n 0 hn le_rfl (by simp)

private theorem tatCertList_chain {len_s len_t : ℕ} (hs : 1 ≤ len_s) (hlt : len_s < len_t) :
    (tatCertList len_s len_t).IsChain tatDAG.graph.Adj ∧
    (tatCertList len_s len_t).head? = some (.inner len_t 0) ∧
    (∃ w, (tatCertList len_s len_t).getLast? = some w ∧ tatDAG.graph.Adj w (.inner len_s 0)) ∧
    (∀ x ∈ tatCertList len_s len_t, x ≠ .inner len_s 0 ∧ ¬ IsSink tatDAG.graph x) := by
  let k := tatCoverHeight len_s len_t
  obtain ⟨_, _, hroot_mem⟩ := tatCoverHeight_spec hs hlt
  change treeAnc len_s k ∈ treeRoots (len_t - 1) at hroot_mem
  have hadj_top : tatDAG.graph.Adj (.inner len_t 0) (treeAnc len_s k) := by
    change treeAnc len_s k ∈ tatOut (.inner len_t 0)
    simp [tatOut, show 1 ≤ len_t by omega, hroot_mem]
  have hrev_props : ∀ m,
      ((List.range m).reverse.map fun j => treeAnc len_s (j + 1)).IsChain tatDAG.graph.Adj ∧
      (1 ≤ m →
        ((List.range m).reverse.map fun j => treeAnc len_s (j + 1)).head? =
          some (treeAnc len_s m) ∧
        ((List.range m).reverse.map fun j => treeAnc len_s (j + 1)).getLast? =
          some (treeAnc len_s 1)) := by
    intro m
    induction m with
    | zero => exact ⟨List.IsChain.nil, fun h => by omega⟩
    | succ m ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons]
      refine ⟨?_, ?_⟩
      · cases m with
        | zero => exact List.IsChain.singleton _
        | succ m' =>
          have ⟨hch, hhl⟩ := ih
          have ⟨hh, _⟩ := hhl (by omega)
          cases htail : (List.range (m' + 1)).reverse.map (fun j => treeAnc len_s (j + 1)) with
          | nil => simp [htail] at hh
          | cons b bs =>
            rw [htail] at hh hch
            simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
            exact List.IsChain.cons_cons
              (merkleTree_adj_imp_tat (merkleTree_adj_treeAnc len_s (m' + 1))) hch
      · intro _
        refine ⟨rfl, ?_⟩
        cases m with
        | zero => simp
        | succ m' =>
          have ⟨_, hhl⟩ := ih
          have ⟨_, hl⟩ := hhl (by omega)
          rw [List.getLast?_cons, hl]; rfl
  obtain ⟨htail_ch, htail_hl⟩ := hrev_props k
  refine ⟨?_, rfl, ?_, ?_⟩
  · unfold tatCertList
    change (TreeVertex.inner len_t 0 ::
      (List.range k).reverse.map fun j => treeAnc len_s (j + 1)).IsChain tatDAG.graph.Adj
    cases hk0 : k with
    | zero => exact List.IsChain.singleton _
    | succ k' =>
      have ⟨hh, _⟩ := htail_hl (by omega)
      rw [hk0] at hh hadj_top htail_ch
      cases htail : (List.range (k' + 1)).reverse.map (fun j => treeAnc len_s (j + 1)) with
      | nil => simp [htail] at hh
      | cons b bs =>
        rw [htail] at hh htail_ch
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        exact List.IsChain.cons_cons hadj_top htail_ch
  · unfold tatCertList
    change ∃ w, (TreeVertex.inner len_t 0 ::
      (List.range k).reverse.map fun j => treeAnc len_s (j + 1)).getLast? = some w ∧
      tatDAG.graph.Adj w (.inner len_s 0)
    cases hk0 : k with
    | zero =>
      refine ⟨.inner len_t 0, by simp, ?_⟩
      rw [hk0, treeAnc_zero hs] at hadj_top
      exact hadj_top
    | succ k' =>
      have ⟨_, hl⟩ := htail_hl (by omega)
      rw [hk0] at hl
      refine ⟨treeAnc len_s 1, by rw [List.getLast?_cons, hl]; rfl, ?_⟩
      have hadj1 := merkleTree_adj_imp_tat (merkleTree_adj_treeAnc len_s 0)
      rw [treeAnc_zero hs] at hadj1
      exact hadj1
  · intro x hx
    simp only [tatCertList, List.mem_cons, List.mem_map, List.mem_reverse, List.mem_range] at hx
    rcases hx with rfl | ⟨j, _, rfl⟩
    · refine ⟨fun h => by have := (TreeVertex.inner.inj h).1; omega,
        tat_inner_not_isSink (by omega) (by simp)⟩
    · refine ⟨fun h => by have := (TreeVertex.inner.inj h).2; omega,
        tat_inner_not_isSink
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _) |>.trans' (Nat.one_le_pow _ 2 (by decide)))
          (dvd_mul_left _ _)⟩

/-- Repaired Threaded Authentication Tree `G_tat` as a `LinkingSchemeGraph TreeVertex`
(`main.tex:792`). -/
@[expose] def tatGraph : LinkingSchemeGraph TreeVertex where
  dag := tatDAG
  sinkEmbed := TreeVertex.sink
  sinkEmbed_inj := fun _ _ _ _ h => TreeVertex.sink.inj h
  sinkEmbed_isSink := fun n _ => tat_sink_isSink n
  digestVertex := fun n => TreeVertex.inner n 0
  certificateVertices := fun len_s len_t => (tatCertList len_s len_t).toFinset
  digestVertex_tight := fun _ hn => tat_digestVertex_tight hn
  certificateVertices_path := fun {len_s len_t} hs hlt => by
    obtain ⟨hch, hh, ⟨w, hw, _⟩, hmem⟩ := tatCertList_chain hs hlt
    exact ⟨w, tatCertList len_s len_t, ⟨hch, hh, hw⟩,
      fun x => List.mem_toFinset, fun x hx => (hmem x (List.mem_toFinset.mp hx)).2⟩
  digestVertex_mem_outNbhd := fun {len_s len_t} hs hlt => by
    obtain ⟨_, _, ⟨w, hw, hadj⟩, hmem⟩ := tatCertList_chain hs hlt
    rw [tatDAG.mem_outNbhdFinset]
    refine ⟨fun h => (hmem _ (List.mem_toFinset.mp h)).1 rfl, w,
      List.mem_toFinset.mpr (List.mem_of_getLast? hw), hadj⟩

/-- **Exact Out-Neighborhood Equivalence (`main.tex:801, 824`)**:
for every `n ≥ 1`, `N⁺_{G_tat}(treeCertPool n) = N⁺_{G_tree}(treeCertPool n)`. -/
theorem tat_outNbhd_treeCertPool {n : ℕ} (hn : 1 ≤ n) :
    tatDAG.outNbhdFinset (treeCertPool n) = merkleTreeDAG.outNbhdFinset (treeCertPool n) := by
  ext v
  rw [tatDAG.mem_outNbhdFinset, merkleTreeDAG.mem_outNbhdFinset]
  constructor
  · rintro ⟨hvnot, u, hu, huv⟩
    change v ∈ tatOut u at huv
    cases u with
    | sink _ => simp [tatOut, treeOut_sink] at huv
    | inner i k =>
      cases k with
      | succ k => exact ⟨hvnot, .inner i (k + 1), hu, huv⟩
      | zero =>
        simp only [tatOut] at huv
        split_ifs at huv with hi
        · simp only [Finset.mem_insert] at huv
          rcases huv with rfl | hroot
          · exact ⟨hvnot, .inner i 0, hu,
              merkleTreeDAG_adj_iff.mpr (by simp [treeOut_inner_zero, hi])⟩
          · have hi_cases : i = n ∨ i = 1 := by
              rw [mem_treeCertPool_iff] at hu
              rcases hu with ⟨r, _, heq⟩ | ⟨r, _, heq⟩
              · have hr0 : r = 0 := (TreeVertex.inner.inj heq).2
                subst hr0; rw [treeAnc_zero hn] at heq
                exact Or.inl (TreeVertex.inner.inj heq).1.symm
              · have hr0 : r = 0 := (TreeVertex.inner.inj heq).2
                subst hr0; rw [treeAnc_zero le_rfl] at heq
                exact Or.inr (TreeVertex.inner.inj heq).1.symm
            rcases hi_cases with hi_eq | hi_eq
            · subst i
              by_cases hn1 : n = 1
              · subst hn1; simp [treeRoots_zero] at hroot
              · have hsub := treeRoots_pred_subset_pool_union_outNbhd (by omega : 2 ≤ n) hroot
                rcases Finset.mem_union.mp hsub with hpool | hout
                · exact (hvnot hpool).elim
                · exact merkleTreeDAG.mem_outNbhdFinset.mp hout
            · subst i
              simp [treeRoots_zero] at hroot
        · simp at huv
  · rintro ⟨hvnot, u, hu, huv⟩
    exact ⟨hvnot, u, hu, merkleTree_adj_imp_tat huv⟩

/-- **Exact Positional Certificate Size of `G_tat` (`main.tex:801`)**:
for every `n ≥ 2`, `|N⁺_{G_tat}(treeCertPool n)| = 2 * Nat.clog 2 n`. -/
theorem tat_certPool_card {n : ℕ} (hn : 2 ≤ n) :
    (tatGraph.dag.outNbhdFinset (treeCertPool n)).card = 2 * Nat.clog 2 n := by
  change (tatDAG.outNbhdFinset (treeCertPool n)).card = 2 * Nat.clog 2 n
  rw [tat_outNbhd_treeCertPool (by omega), treeCertPool_outNbhd_card hn]

/-- `treeCertPool` is a valid certificate pool for `G_tat` (`main.tex:792`). -/
theorem tat_certPool_valid : IsCertificatePool tatGraph.toTPAG treeCertPool := by
  have hns : ∀ n, ∀ w ∈ treeCertPool n, ¬ IsSink tatDAG.graph w := by
    intro n w hw hsink
    exact treeCertPool_not_isSink hw (isSink_iff.mpr fun u hu =>
      isSink_iff.mp hsink u (merkleTree_adj_imp_tat hu))
  intro len_s len_t hs hlt
  change LabelDeterminesSet tatDAG.graph _ _
  refine labelDetermines_outNbhd_of_subset_union tatDAG ?_
    (hns len_s) (hns len_t)
  intro v hv
  rw [LinkingSchemeGraph.toTPAG_certificateVertices] at hv
  simp only [tatGraph, tatCertList, List.mem_toFinset,
    List.mem_cons, List.mem_map, List.mem_reverse, List.mem_range] at hv
  rcases hv with rfl | ⟨j, hj, rfl⟩
  · simp only [Finset.mem_union, mem_treeCertPool_iff]
    exact Or.inr (Or.inl ⟨0, Nat.zero_lt_succ _, treeAnc_zero (by omega)⟩)
  · by_cases hj_s : j + 1 ≤ Nat.clog 2 len_s
    · simp only [Finset.mem_union, mem_treeCertPool_iff]
      exact Or.inl (Or.inl ⟨j + 1, by omega, rfl⟩)
    · have hle_pow : len_s ≤ 2 ^ (j + 1) :=
        le_trans (Nat.le_pow_clog (by decide) len_s) (Nat.pow_le_pow_right (by decide) (by omega))
      have hanc_eq : treeAnc len_s (j + 1) = treeAnc 1 (j + 1) := by
        rw [treeAnc_of_le_pow hs hle_pow, treeAnc_one]
      have hk_bits := (tatCoverHeight_spec hs hlt).1
      have hodd := mem_natBits_iff.mp hk_bits
      have hpos : 1 ≤ (len_t - 1) / 2 ^ tatCoverHeight len_s len_t :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0] at hodd; simp at hodd
      have h2k_le : 2 ^ tatCoverHeight len_s len_t ≤ len_t - 1 := by
        simpa using (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp hpos
      have hct_ge : tatCoverHeight len_s len_t < Nat.clog 2 len_t := by
        have hhi : len_t ≤ 2 ^ Nat.clog 2 len_t := Nat.le_pow_clog (by decide) len_t
        by_contra hge
        have : 2 ^ Nat.clog 2 len_t ≤ 2 ^ tatCoverHeight len_s len_t :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [hanc_eq]
      simp only [Finset.mem_union, mem_treeCertPool_iff]
      exact Or.inr (Or.inr ⟨j + 1, by omega, rfl⟩)

/-- `treeRoots` is a valid digest pool for `G_tat` (`main.tex:807`), of size
`|(treeRoots n)| = (natBits n).card ≤ Nat.log 2 n + 1`. -/
theorem tat_digestPool_valid : IsDigestPool tatGraph.toTPAG treeRoots := by
  intro n _
  have hdet_n1 : LabelDetermines tatDAG.graph
      ((treeRoots n : Set TreeVertex) ∪ {.sink (n + 1)}) (.inner (n + 1) 0) := by
    intro π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
    cases π with
    | nil => simp at hhead
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      cases as with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
        exact (tat_inner_not_isSink (by omega) (by simp) hs).elim
      | cons b bs =>
        have hab : b ∈ tatOut (.inner (n + 1) 0) := List.IsChain.rel hchain
        simp only [tatOut, show 1 ≤ n + 1 by omega, ↓reduceIte, Finset.mem_insert,
          Nat.add_sub_cancel] at hab
        rcases hab with rfl | hroot
        · exact ⟨.sink (n + 1), List.mem_cons_of_mem _ (List.mem_cons_self ..), Or.inr rfl⟩
        · exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self ..), Or.inl hroot⟩
  refine ⟨hdet_n1, ?_⟩
  let c := trailingOnesNat n
  obtain ⟨hlo, hmid, hhi⟩ := natBits_succ_spec n
  have hcarry : ∀ j ≤ c,
      LabelDetermines tatDAG.graph
        ((treeRoots n : Set TreeVertex) ∪ {.sink (n + 1)}) (.inner (n + 1) j) := by
    intro j
    induction j with
    | zero => intro _; exact hdet_n1
    | succ j ih =>
      intro hjc
      have hdvd : 2 ^ (j + 1) ∣ n + 1 := by
        have h1 : 2 ^ c ∣ n + 1 := ⟨(n + 1) / 2 ^ c, by rw [mul_comm]; exact hmid.2.2.symm⟩
        exact dvd_trans (pow_dvd_pow 2 hjc) h1
      have hleft_mem : TreeVertex.inner (n + 1 - 2 ^ j) j ∈ treeRoots n := by
        refine Finset.mem_image.mpr ⟨j, mem_natBits_iff.mpr (hlo j (by omega)).1, ?_⟩
        rw [(hlo j (by omega)).2.2]
      intro π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
      cases π with
      | nil => simp at hhead
      | cons a as =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        cases as with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
          exact (tat_inner_not_isSink (by omega) hdvd hs).elim
        | cons b bs =>
          have hab : b ∈ tatOut (.inner (n + 1) (j + 1)) := List.IsChain.rel hchain
          simp only [tatOut, treeOut_inner_succ, show 1 ≤ n + 1 by omega, hdvd, and_self,
            ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hab
          rcases hab with rfl | rfl
          · have hmax : IsMaximalPathFrom tatDAG.graph (.inner (n + 1) j)
                (.inner (n + 1) j :: bs) :=
              ⟨s, ⟨hchain.tail, rfl, by simpa using hlast⟩, hs⟩
            obtain ⟨u, hu, huU⟩ := ih (by omega) _ hmax
            exact ⟨u, List.mem_cons_of_mem _ hu, huU⟩
          · exact ⟨.inner (n + 1 - 2 ^ j) j, List.mem_cons_of_mem _ (List.mem_cons_self ..),
              Or.inl hleft_mem⟩
  intro v hv
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  have hk_mod := mem_natBits_iff.mp hk
  rcases lt_trichotomy k c with hlt | rfl | hgt
  · have := (hlo k hlt).2.1; omega
  · rw [hmid.2.2]; exact hcarry c le_rfl
  · apply labelDetermines_of_mem
    left
    refine Finset.mem_image.mpr ⟨k, mem_natBits_iff.mpr (by rw [← hhi k hgt]; exact hk_mod), ?_⟩
    rw [hhi k hgt]

/-! ## Super-Linear Edge Counts (`Ω(n log n)`, `main.tex:803`) & Identifier Note -/

/-- Exact top-half popcount identity (`main.tex:803`):
for `k ≥ 1`, `2 * ∑_{i ∈ [2^(k-1), 2^k)} |(natBits i)| = (k + 1) * 2^(k - 1)`. -/
theorem tat_edges_top_half {k : ℕ} (hk : 1 ≤ k) :
    2 * ∑ i ∈ Finset.Ico (2 ^ (k - 1)) (2 ^ k), (natBits i).card = (k + 1) * 2 ^ (k - 1) := by
  have hdisj : Disjoint (Finset.range (2 ^ (k - 1))) (Finset.Ico (2 ^ (k - 1)) (2 ^ k)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
  have hunion : Finset.range (2 ^ (k - 1)) ∪ Finset.Ico (2 ^ (k - 1)) (2 ^ k) =
      Finset.range (2 ^ k) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have hle : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsum := Finset.sum_union hdisj (f := fun i => (natBits i).card)
  rw [hunion] at hsum
  have hfull := two_mul_sum_natBits_card_range k
  have hlo := two_mul_sum_natBits_card_range (k - 1)
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hkm : (k - 1) + 1 = k := by omega
  rw [hpow] at hfull hsum ⊢
  have hmul_lo : (k - 1) * 2 ^ (k - 1) + 2 ^ (k - 1) = k * 2 ^ (k - 1) := by
    have : (k - 1 + 1) * 2 ^ (k - 1) = k * 2 ^ (k - 1) := by rw [hkm]
    linarith
  have hmul_hi : (k + 1) * 2 ^ (k - 1) = k * 2 ^ (k - 1) + 2 ^ (k - 1) := by ring
  have hmul_full : k * (2 * 2 ^ (k - 1)) = 2 * (k * 2 ^ (k - 1)) := by ring
  linarith [mul_add 2 (∑ i ∈ Finset.range (2 ^ (k - 1)), (natBits i).card)
    (∑ i ∈ Finset.Ico (2 ^ (k - 1)) (2 ^ k), (natBits i).card)]

/-- **Super-linear Edge Count of `G_tat` (`main.tex:803`)**:
for every `k : ℕ`, `2 * ∑_{i=1}^{2^k} |(tatDAG.outFinset (.inner i 0))| = k * 2^k + 2 * 2^k`. -/
theorem tat_edges_superlinear (k : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 (2 ^ k), (tatDAG.outFinset (.inner i 0)).card =
      k * 2 ^ k + 2 * 2 ^ k := by
  have hcard_i : ∀ i, 1 ≤ i →
      (tatDAG.outFinset (.inner i 0)).card = (natBits (i - 1)).card + 1 := by
    intro i hi
    change (tatOut (.inner i 0)).card = _
    simp only [tatOut, hi, ↓reduceIte]
    have hnot : TreeVertex.sink i ∉ treeRoots (i - 1) := sink_notMem_treeRoots (i - 1) i
    rw [Finset.card_insert_of_notMem hnot, treeRoots_card_eq]
  have hsum_eq : ∑ i ∈ Finset.Icc 1 (2 ^ k), (tatDAG.outFinset (.inner i 0)).card =
      (∑ j ∈ Finset.range (2 ^ k), (natBits j).card) + 2 ^ k := by
    rw [Finset.sum_congr rfl (fun i hi => hcard_i i (Finset.mem_Icc.mp hi).1),
      Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    have hbij : ∑ i ∈ Finset.Icc 1 (2 ^ k), (natBits (i - 1)).card =
        ∑ j ∈ Finset.range (2 ^ k), (natBits j).card := by
      apply Finset.sum_nbij (· - 1)
      · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · intro a ha b hb h
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at h; omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
      · intro _ _; rfl
    rw [hbij]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  rw [hsum_eq, mul_add, two_mul_sum_natBits_card_range k]

/-- Formalization note (`main.tex:836`, Table 1): in `G_tat`, the out-neighborhood of the single
vertex `{(2^k, 0)}` (hence its identifier size) is `k + 1` (`Θ(log n)` worst-case, rather than
`O(1)` as stated in Table 1 and line 836). -/
theorem tat_identifier_pow_two (k : ℕ) :
    (tatDAG.outNbhdFinset {TreeVertex.inner (2 ^ k) 0}).card = k + 1 := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hEq : tatDAG.outNbhdFinset {TreeVertex.inner (2 ^ k) 0} =
      tatDAG.outFinset (.inner (2 ^ k) 0) := by
    ext v
    rw [tatDAG.mem_outNbhdFinset]
    simp only [Finset.mem_singleton, exists_eq_left]
    exact ⟨fun h => h.2, fun h => ⟨fun hself => by rw [hself] at h; exact tatDAG.irrefl _ h, h⟩⟩
  rw [hEq]
  change (tatOut (.inner (2 ^ k) 0)).card = k + 1
  simp only [tatOut, hpow, ↓reduceIte]
  have hnot : TreeVertex.sink (2 ^ k) ∉ treeRoots (2 ^ k - 1) :=
    sink_notMem_treeRoots (2 ^ k - 1) (2 ^ k)
  rw [Finset.card_insert_of_notMem hnot, treeRoots_card_eq, natBits_two_pow_sub_one,
    Finset.card_range]

end Papers.arxiv_2308_13836
