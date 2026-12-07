module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Text Indexing and Pattern
   Matching with Ephemeral Edits", arXiv:2508.05124, https://arxiv.org/abs/2508.05124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05124.KasaiLCP
public import Papers.arxiv_2508_05124.PerfectHashing

/-!
# Suffix Tree Core Types, Sentinel Shift, and Stack Primitives

Core definitions, sentinel-terminated shift `shift1Sent`, `STNode` / `SuffixTree` structures,
validity invariant `SuffixTree.Valid`, and stack helper specifications (`popStackLoop_spec`,
`flushStackLoop_spec`) for `ST(T')`.

## Main definitions

* `shift1Sent`, `shift1SA`, `shift1LCP`: sentinel-terminated shift `T.map (· + 1) ++ [0]`.
* `STNode`, `stEdgeKey`, `SuffixTree`, `SuffixTree.goEdge`, `SuffixTree.Valid`.
* `popStackLoop`, `flushStackLoop`, `STBuildInv`: monotone-stack building blocks and invariant.

## Main results

* `shift1SA_isSuffixArray`, `shift1LCP_eq_lcpArray`: exact `SA`/`LCP` preservation under sentinel.
* `popStackLoop_spec`, `flushStackLoop_spec`: `O(1)`-per-pop stack invariants.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib
open Cslib.Algorithms.Lean.SuffixArray
open Cslib.DataStructure.Dictionary
open scoped ENNReal

/-! ## Sentinel-Terminated Text `T' = T.map (· + 1) ++ [0]` -/

/-- Shift every letter of `T` by `+1` and append the unique sentinel `0`. -/
@[expose] def shift1Sent (T : Array ℕ) : Array ℕ :=
  (T.map (· + 1)).push 0

theorem shift1Sent_size (T : Array ℕ) : (shift1Sent T).size = T.size + 1 := by
  simp [shift1Sent]

theorem shift1Sent_toList (T : Array ℕ) :
    (shift1Sent T).toList = T.toList.map (· + 1) ++ [0] := by
  simp [shift1Sent]

theorem shift1Sent_getElem_lt (T : Array ℕ) {i : ℕ} (hi : i < T.size) :
    (shift1Sent T)[i]'(by rw [shift1Sent_size]; omega) = T[i]'hi + 1 := by
  rw [← Array.getElem_toList]
  have h1 : ((shift1Sent T).toList)[i]'(by rw [shift1Sent_toList]; simp; omega) =
      (T.toList.map (· + 1) ++ [0])[i]'(by simp; omega) := by
    exact List.getElem_of_eq (shift1Sent_toList T) _
  rw [h1, List.getElem_append_left (by simp only [List.length_map, Array.length_toList]; exact hi),
    List.getElem_map]
  rfl

theorem shift1Sent_getElem_end (T : Array ℕ) :
    (shift1Sent T)[T.size]'(by rw [shift1Sent_size]; omega) = 0 := by
  rw [← Array.getElem_toList]
  have h1 : ((shift1Sent T).toList)[T.size]'(by rw [shift1Sent_toList]; simp) =
      (T.toList.map (· + 1) ++ [0])[T.size]'(by simp) := by
    exact List.getElem_of_eq (shift1Sent_toList T) _
  rw [h1, List.getElem_append_right (by simp)]
  simp

theorem drop_shift1Sent (T : Array ℕ) {i : ℕ} (hi : i ≤ T.size) :
    (shift1Sent T).toList.drop i = (T.toList.drop i).map (· + 1) ++ [0] := by
  rw [shift1Sent_toList, List.drop_append_of_le_length (by simp; omega), List.map_drop]

private theorem lex_shift1Sent_iff :
    ∀ a b : List ℕ, a.map (· + 1) ++ [0] < b.map (· + 1) ++ [0] ↔ a < b
  | [], [] => by simp
  | [], _ :: _ => by
    simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append]
    exact ⟨fun _ => List.Lex.nil, fun _ => List.Lex.rel (Nat.succ_pos _)⟩
  | x :: a', [] => by
    simp only [List.map_cons, List.cons_append, List.map_nil, List.nil_append]
    constructor
    · intro h
      cases h with
      | rel hlt => omega
    · intro h; cases h
  | x :: a', y :: b' => by
    simp only [List.map_cons, List.cons_append]
    constructor
    · intro h
      cases h with
      | rel hlt => exact List.Lex.rel (by omega)
      | cons htail => exact List.Lex.cons ((lex_shift1Sent_iff a' b').mp htail)
    · intro h
      cases h with
      | rel hlt => exact List.Lex.rel (by omega)
      | cons htail => exact List.Lex.cons ((lex_shift1Sent_iff a' b').mpr htail)

theorem lcpLen_shift1Sent_of_ne :
    ∀ {a b : List ℕ}, a ≠ b →
      List.lcpLen (a.map (· + 1) ++ [0]) (b.map (· + 1) ++ [0]) = List.lcpLen a b
  | [], [], h => absurd rfl h
  | [], y :: b', _ => by
    simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append,
      List.lcpLen_cons_cons]
    have hne : (0 : ℕ) ≠ y + 1 := by omega
    simp only [hne, ↓reduceIte, List.lcpLen_nil_left]
  | x :: a', [], _ => by
    simp only [List.map_cons, List.cons_append, List.map_nil, List.nil_append,
      List.lcpLen_cons_cons]
    have hne : x + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, List.lcpLen_nil_right]
  | x :: a', y :: b', h => by
    simp only [List.map_cons, List.cons_append, List.lcpLen_cons_cons]
    by_cases hxy : x = y
    · subst hxy
      have hne : a' ≠ b' := fun e => h (congrArg (x :: ·) e)
      simp [lcpLen_shift1Sent_of_ne hne]
    · have hne1 : x + 1 ≠ y + 1 := by omega
      simp only [hxy, hne1, ↓reduceIte]

theorem isPrefix_shift1Sent_iff (T : Array ℕ) {p : List ℕ} {i : ℕ} (hi : i ≤ T.size) :
    p.map (· + 1) <+: (shift1Sent T).toList.drop i ↔ p <+: T.toList.drop i := by
  rw [drop_shift1Sent T hi]
  induction p generalizing i with
  | nil => simp
  | cons a p ih =>
    cases hd : T.toList.drop i with
    | nil => simp
    | cons b r =>
      simp only [List.map_cons, List.cons_append, List.cons_prefix_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨rfl, hrest⟩
        refine ⟨rfl, ?_⟩
        have hi1 : i + 1 ≤ T.size := by
          have : (T.toList.drop i).length = r.length + 1 := by rw [hd]; rfl
          rw [List.length_drop, Array.length_toList] at this; omega
        have hd1 : T.toList.drop (i + 1) = r := by
          have h1 := congrArg (List.drop 1) hd
          simpa [List.drop_drop, Nat.add_comm] using h1
        rw [← hd1] at hrest ⊢
        exact (ih hi1).mp hrest
      · rintro ⟨rfl, hrest⟩
        refine ⟨rfl, ?_⟩
        have hi1 : i + 1 ≤ T.size := by
          have : (T.toList.drop i).length = r.length + 1 := by rw [hd]; rfl
          rw [List.length_drop, Array.length_toList] at this; omega
        have hd1 : T.toList.drop (i + 1) = r := by
          have h1 := congrArg (List.drop 1) hd
          simpa [List.drop_drop, Nat.add_comm] using h1
        rw [← hd1] at hrest ⊢
        exact (ih hi1).mpr hrest

/-- Suffix array of `shift1Sent T`: `#[T.size] ++ sa`. -/
@[expose] def shift1SA (T sa : Array ℕ) : Array ℕ :=
  #[T.size] ++ sa

theorem shift1SA_eq_append (T sa : Array ℕ) : shift1SA T sa = #[T.size] ++ sa := rfl

/-- LCP array of `shift1Sent T`: `#[0] ++ lcp`. -/
@[expose] def shift1LCP (lcp : Array ℕ) : Array ℕ :=
  #[0] ++ lcp

theorem shift1LCP_eq_append (lcp : Array ℕ) : shift1LCP lcp = #[0] ++ lcp := rfl

theorem shift1SA_isSuffixArray {T sa : Array ℕ} (hsa : IsSuffixArray T.toList sa.toList) :
    IsSuffixArray (shift1Sent T).toList (shift1SA T sa).toList := by
  have hsa_len : sa.toList.length = T.size := by simpa using hsa.length_eq
  have hsa'_list : (shift1SA T sa).toList = T.size :: sa.toList := by simp [shift1SA]
  refine ⟨?_, ?_⟩
  · have hperm : sa.toList.Perm (List.range T.size) := by simpa using hsa.perm
    have hrange : List.range (T.size + 1) = List.range T.size ++ [T.size] :=
      List.range_succ
    rw [shift1Sent_toList, List.length_append, List.length_map, Array.length_toList,
      List.length_singleton, hrange, hsa'_list]
    exact (List.Perm.cons T.size hperm).trans (List.perm_append_singleton T.size _).symm
  · rw [hsa'_list, List.pairwise_cons]
    refine ⟨fun j hj => ?_, ?_⟩
    · have hj_lt : j < T.size := by
        have := hsa.perm.mem_iff.mp hj
        simpa [List.mem_range] using this
      rw [drop_shift1Sent T le_rfl, drop_shift1Sent T (le_of_lt hj_lt)]
      have hne : T.toList.drop j ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      obtain ⟨c, r, hcr⟩ := List.exists_cons_of_ne_nil hne
      rw [List.drop_eq_nil_of_le (by simp), hcr]
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append]
      exact List.Lex.rel (Nat.succ_pos c)
    · refine hsa.sorted.imp_of_mem fun {i j} hi hj hlt => ?_
      have hi_lt : i < T.size := by
        have := hsa.perm.mem_iff.mp hi; simpa [List.mem_range] using this
      have hj_lt : j < T.size := by
        have := hsa.perm.mem_iff.mp hj; simpa [List.mem_range] using this
      rw [drop_shift1Sent T (le_of_lt hi_lt), drop_shift1Sent T (le_of_lt hj_lt)]
      exact (lex_shift1Sent_iff _ _).mpr hlt

theorem shift1LCP_eq_lcpArray {T sa lcp : Array ℕ}
    (hsa : IsSuffixArray T.toList sa.toList)
    (hlcp : lcp.toList = lcpArray T.toList sa.toList) :
    (shift1LCP lcp).toList = lcpArray (shift1Sent T).toList (shift1SA T sa).toList := by
  have hsa' := shift1SA_isSuffixArray hsa
  have hsa_len : sa.size = T.size := by simpa using hsa.length_eq
  have hlcp_len : lcp.size = T.size := by
    have := congrArg List.length hlcp
    simpa [length_lcpArray, hsa.length_eq] using this
  have hlcp'_list : (shift1LCP lcp).toList = 0 :: lcp.toList := by simp [shift1LCP]
  apply List.ext_getElem
  · simp [shift1LCP, length_lcpArray, shift1SA, hsa_len, hlcp_len]
  · intro r h1 h2
    have hr_le : r ≤ T.size := by simp [shift1LCP, hlcp_len] at h1; omega
    cases r with
    | zero =>
      simp [shift1LCP, getElem_lcpArray_zero]
    | succ r' =>
      rw [getElem_lcpArray_of_pos _ _ h2 (Nat.succ_pos _)]
      have hget_lhs : (shift1LCP lcp).toList[r' + 1]'h1 =
          (lcpArray T.toList sa.toList)[r']'(by
            rw [length_lcpArray, hsa.length_eq]; simpa using (show r' < T.size by omega)) := by
        have hstep : (shift1LCP lcp).toList[r' + 1]'h1 =
            lcp.toList[r']'(by simpa [hlcp_len] using (show r' < T.size by omega)) := by
          simp [shift1LCP]
        rw [hstep]
        exact List.getElem_of_eq hlcp _
      rw [hget_lhs]
      cases r' with
      | zero =>
        rw [getElem_lcpArray_zero]
        have h0_lt : (shift1SA T sa).toList[1]'(by simp [shift1SA, hsa_len]; omega) < T.size := by
          have := hsa.getElem_lt (r := 0) (by simpa [hsa_len] using (show 0 < T.size by omega))
          simpa [shift1SA] using this
        have hsa0 : (shift1SA T sa).toList[0]'(by simp [shift1SA]) = T.size := by simp [shift1SA]
        rw [hsa0, drop_shift1Sent T le_rfl, drop_shift1Sent T (le_of_lt h0_lt),
          List.drop_eq_nil_of_le (by simp)]
        have hne : T.toList.drop ((shift1SA T sa).toList[1]'(by simp [shift1SA, hsa_len]; omega)) ≠
            [] := by
          intro h
          have hlen := congrArg List.length h
          simp only [List.length_drop, Array.length_toList, List.length_nil] at hlen
          omega
        obtain ⟨c, rest, hcr⟩ := List.exists_cons_of_ne_nil hne
        rw [hcr]
        simp [List.lcpLen_cons_cons]
      | succ k =>
        have hk1 : k + 1 < T.size := by omega
        rw [getElem_lcpArray_of_pos T.toList sa.toList
          (by rw [length_lcpArray, hsa.length_eq]; simpa using hk1) (Nat.succ_pos _)]
        have hi_lt : sa.toList[k]'(by simpa [hsa_len] using (show k < T.size by omega)) < T.size :=
          hsa.getElem_lt (r := k) (by simpa [hsa_len] using (show k < T.size by omega))
        have hj_lt : sa.toList[k + 1]'(by simpa [hsa_len] using hk1) < T.size :=
          hsa.getElem_lt (r := k + 1) (by simpa [hsa_len] using hk1)
        have hget1 : (shift1SA T sa).toList[k + 1]'(by simp [shift1SA, hsa_len]; omega) =
            sa.toList[k]'(by simpa [hsa_len] using (show k < T.size by omega)) := by
          simp [shift1SA]
        have hget2 : (shift1SA T sa).toList[k + 2]'(by simp [shift1SA, hsa_len]; omega) =
            sa.toList[k + 1]'(by simpa [hsa_len] using hk1) := by
          simp [shift1SA]
        simp only [Nat.add_sub_cancel]
        rw [hget1, hget2, drop_shift1Sent T (le_of_lt hi_lt), drop_shift1Sent T (le_of_lt hj_lt)]
        have hne_idx : sa.toList[k]'(by simpa [hsa_len] using (show k < T.size by omega)) ≠
            sa.toList[k + 1]'(by simpa [hsa_len] using hk1) := by
          intro heq
          have := (hsa.getElem_eq_getElem_iff (r := k) (r' := k + 1)
            (by simpa [hsa_len] using (show k < T.size by omega))
            (by simpa [hsa_len] using hk1)).mp heq
          omega
        have hne_drop :
            T.toList.drop (sa.toList[k]'(by simpa [hsa_len] using (show k < T.size by omega))) ≠
            T.toList.drop (sa.toList[k + 1]'(by simpa [hsa_len] using hk1)) := by
          intro heq
          have := congrArg List.length heq
          simp only [List.length_drop, Array.length_toList] at this
          omega
        exact (lcpLen_shift1Sent_of_ne hne_drop).symm

/-! ## Compact Suffix Tree Data Structure & Edge Key Encoding -/

/-- Explicit node in the compact suffix tree `ST(T')`. -/
@[ext] structure STNode where
  /-- Length of the string spelled from the root to this node. -/
  strDepth : ℕ
  /-- Left endpoint of the `SA(T')` interval of suffixes under this node. -/
  saLo : ℕ
  /-- Right endpoint of the `SA(T')` interval of suffixes under this node. -/
  saHi : ℕ
  /-- Representative starting position in `T'` (so `str(u) = T'[repPos .. repPos + strDepth)`). -/
  repPos : ℕ
  /-- Index of the parent node (`0` for the root). -/
  parent : ℕ
  /-- Suffix link target (`0` for the root and depth-1 nodes). -/
  slink : ℕ
  deriving DecidableEq, Repr

/-- Encode a suffix tree edge `(u, c)` (`u ≤ cap`, `c < σ + 2`) as an element of
`Fin ((cap + 1) * (σ + 2))`. -/
@[expose] def stEdgeKey (cap σ u c : ℕ) (hu : u ≤ cap) (hc : c < σ + 2) :
    Fin ((cap + 1) * (σ + 2)) :=
  ⟨u * (σ + 2) + c, by
    have h1 : u * (σ + 2) + c < (u + 1) * (σ + 2) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (Nat.succ_le_succ hu))⟩

/-- Compact suffix tree `ST(T')` over `T' = shift1Sent T`, with `O(1)` worst-case outgoing-edge
navigation backed by an FKS static perfect hash dictionary (`FKSDict`). -/
@[ext] structure SuffixTree where
  /-- Original text `T`. -/
  text : Array ℕ
  /-- Alphabet bound `σ` (`∀ i < T.size, T[i] < σ`). -/
  sigma : ℕ
  /-- Suffix array `SA(T)`. -/
  sa : Array ℕ
  /-- Inverse suffix array `iSA(T)`. -/
  isa : Array ℕ
  /-- LCP array `LCP(T)`. -/
  lcp : Array ℕ
  /-- Constant-time RMQ index over `LCP(T)`. -/
  rmq : RMQIndex
  /-- Upper bound `edgeCap = 2 * T.size + 3` on `nodes.size`. -/
  edgeCap : ℕ
  /-- Explicit nodes of `ST(T')` (index `0` is the root). -/
  nodes : Array STNode
  /-- FKS dictionary mapping `(u, c)` to the unique child of `u` starting with shifted char `c`. -/
  edges : FKSDict ((edgeCap + 1) * (sigma + 2)) ℕ

/-- Word space of a `SuffixTree` (`O(n)` words). -/
@[expose] def SuffixTree.wordSpace (st : SuffixTree) : ℕ :=
  st.text.size + st.sa.size + st.isa.size + st.lcp.size + st.rmq.wordSpace +
    6 * st.nodes.size + st.edges.wordSpace + 8

theorem SuffixTree.wordSpace_eq_sum (st : SuffixTree) :
    st.wordSpace = st.text.size + st.sa.size + st.isa.size + st.lcp.size + st.rmq.wordSpace +
      6 * st.nodes.size + st.edges.wordSpace + 8 := rfl

/-- Navigate from node `u` along the outgoing edge whose first shifted character is `c` in `O(1)`
(`≤ 8`) worst-case steps. -/
def SuffixTree.goEdge (st : SuffixTree) (u c : ℕ) : CostM (Option ℕ) :=
  if hu : u ≤ st.edgeCap then
    if hc : c < st.sigma + 2 then
      (st.edges.lookup (stEdgeKey st.edgeCap st.sigma u c hu hc)).bind fun res =>
        CostM.charge 2 res
    else
      CostM.charge 2 none
  else
    CostM.charge 2 none

theorem SuffixTree.goEdge_val (st : SuffixTree) (u c : ℕ) :
    (st.goEdge u c).val =
      if hu : u ≤ st.edgeCap then
        if hc : c < st.sigma + 2 then
          (st.edges.lookup (stEdgeKey st.edgeCap st.sigma u c hu hc)).val
        else none
      else none := by
  unfold goEdge
  split_ifs <;> rfl

theorem SuffixTree.goEdge_cost_le (st : SuffixTree) (u c : ℕ) :
    (st.goEdge u c).cost ≤ 8 := by
  unfold goEdge
  split_ifs with hu hc
  · simp only [CostM.cost_bind, CostM.cost_charge]
    have := st.edges.lookup_cost_le (stEdgeKey st.edgeCap st.sigma u c hu hc)
    omega
  · simp
  · simp

/-- String spelled by node `u` in `ST(T')`. -/
@[expose] def nodeStr (T : Array ℕ) (nd : STNode) : List ℕ :=
  ((shift1Sent T).toList.drop nd.repPos).take nd.strDepth

theorem nodeStr_eq_take_drop (T : Array ℕ) (nd : STNode) :
    nodeStr T nd = ((shift1Sent T).toList.drop nd.repPos).take nd.strDepth := rfl

/-- Semantic validity invariant of a `SuffixTree` for text `T` over `[0, σ)`. -/
@[expose] def SuffixTree.Valid (st : SuffixTree) (T : Array ℕ) (σ : ℕ) : Prop :=
  st.text = T ∧
  st.sigma = σ ∧
  (∀ i (hi : i < T.size), T[i]'hi < σ) ∧
  IsSuffixArray T.toList st.sa.toList ∧
  st.sa.size = T.size ∧
  st.isa.size = T.size ∧
  (∀ r < T.size, st.isa.getD (st.sa.getD r 0) 0 = r) ∧
  (∀ i < T.size, st.isa.getD i 0 < T.size ∧ st.sa.getD (st.isa.getD i 0) 0 = i) ∧
  st.lcp.size = T.size ∧
  st.lcp.toList = lcpArray T.toList st.sa.toList ∧
  st.rmq.Valid st.lcp ∧
  st.edgeCap = 2 * T.size + 3 ∧
  0 < st.nodes.size ∧
  st.nodes.size ≤ st.edgeCap ∧
  st.wordSpace ≤ 66 * T.size + 132 ∧
  -- Root invariant
  (let root := st.nodes.getD 0 ⟨0, 0, 0, 0, 0, 0⟩
   root.strDepth = 0 ∧ root.saLo = 0 ∧ root.saHi = T.size ∧ root.slink = 0) ∧
  -- Node interval & leaf sentinel invariant
  (∀ u (hu : u < st.nodes.size),
    let nd := st.nodes[u]'hu
    nd.saLo ≤ nd.saHi ∧ nd.saHi ≤ T.size ∧
    nd.repPos ≤ T.size ∧ nd.repPos + nd.strDepth ≤ T.size + 1 ∧
    (u ≠ 0 → nd.saLo = nd.saHi → nd.repPos + nd.strDepth = T.size + 1) ∧
    ∀ r ≤ T.size,
      nodeStr T nd <+: (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0) ↔
        nd.saLo ≤ r ∧ r ≤ nd.saHi) ∧
  -- Suffix-link invariant on every internal node (root or branching)
  (∀ u (hu : u < st.nodes.size),
    let nd := st.nodes[u]'hu
    (u = 0 ∨ nd.saLo < nd.saHi) →
      ∃ hv : nd.slink < st.nodes.size,
        let sl := st.nodes[nd.slink]'hv
        (nd.slink = 0 ∨ sl.saLo < sl.saHi) ∧
        sl.strDepth = nd.strDepth - 1 ∧
        nodeStr T sl = (nodeStr T nd).tail) ∧
  -- Edge lookup exactness
  (∀ u (hu : u < st.nodes.size), ∀ c : ℕ,
    let nd := st.nodes[u]'hu
    match (st.goEdge u c).val with
    | some v =>
      ∃ hv : v < st.nodes.size,
        let ch := st.nodes[v]'hv
        nd.strDepth < ch.strDepth ∧
        nodeStr T nd ++ [c] <+: nodeStr T ch ∧
        ∀ r ≤ T.size,
          nodeStr T nd ++ [c] <+: (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0) ↔
            ch.saLo ≤ r ∧ r ≤ ch.saHi
    | none =>
      ∀ r ≤ T.size,
        ¬(nodeStr T nd ++ [c] <+: (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0)))

/-! ## Linear-Time Monotone-Stack Suffix Tree Construction -/


/-- Pop suffix-tree stack nodes strictly deeper than `h`, finalizing `saHi := r - 1`. -/
def popStackLoop (r h : ℕ) (nodes : Array STNode) (stk : List ℕ)
    (lastPop : Option ℕ) : CostM (Array STNode × List ℕ × Option ℕ) :=
  match stk with
  | [] => CostM.charge 1 (nodes, [], lastPop)
  | u :: rest =>
    let nd := nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩
    if nd.strDepth > h then
      let nodes' := nodes.setIfInBounds u { nd with saHi := r - 1 }
      (popStackLoop r h nodes' rest (some u)).bind fun out => CostM.charge 4 out
    else
      CostM.charge 2 (nodes, u :: rest, lastPop)
termination_by stk.length


/-- Flush remaining open suffix-tree stack nodes at the end of construction (`saHi := n`). -/
def flushStackLoop (n : ℕ) (nodes : Array STNode) (stk : List ℕ) :
    CostM (Array STNode) :=
  match stk with
  | [] => CostM.charge 1 nodes
  | u :: rest =>
    let nd := nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩
    let nodes' := nodes.setIfInBounds u { nd with saHi := n }
    (flushStackLoop n nodes' rest).bind fun out => CostM.charge 3 out
termination_by stk.length


theorem sa'_getD_eq {T sa : Array ℕ} (hsa_sz : sa.size = T.size) {r : ℕ}
    (hr : r ≤ T.size) :
    (shift1SA T sa).getD r 0 = (shift1SA T sa).toList[r]'(by simp [shift1SA, hsa_sz]; omega) := by
  have hlt : r < (shift1SA T sa).size := by simp [shift1SA, hsa_sz]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some,
    Array.getElem_toList]

theorem lcp'_getD_eq {T sa lcp : Array ℕ} (hsa : IsSuffixArray T.toList sa.toList)
    (hlcp : lcp.toList = lcpArray T.toList sa.toList) {r : ℕ} (hr : r ≤ T.size) :
    (shift1LCP lcp).getD r 0 =
      (lcpArray (shift1Sent T).toList (shift1SA T sa).toList)[r]'(by
        rw [length_lcpArray, (shift1SA_isSuffixArray hsa).length_eq, shift1Sent_toList]
        simp; omega) := by
  have hlcp_sz : lcp.size = T.size := by
    have := congrArg List.length hlcp; simpa [length_lcpArray, hsa.length_eq] using this
  have hlt : r < (shift1LCP lcp).size := by simp [shift1LCP, hlcp_sz]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some,
    ← Array.getElem_toList]
  have heq := shift1LCP_eq_lcpArray hsa hlcp
  congr 1

theorem lcp'_lt_leaf_depth {T sa lcp : Array ℕ} (hsa : IsSuffixArray T.toList sa.toList)
    (hlcp : lcp.toList = lcpArray T.toList sa.toList) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ T.size) :
    (shift1LCP lcp).getD r 0 < T.size + 1 - (shift1SA T sa).getD (r - 1) 0 ∧
    (shift1LCP lcp).getD r 0 < T.size + 1 - (shift1SA T sa).getD r 0 := by
  have hsa_sz : sa.size = T.size := by simpa using hsa.length_eq
  have hlcp_sz : lcp.size = T.size := by
    have := congrArg List.length hlcp; simpa [length_lcpArray, hsa.length_eq] using this
  cases r with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      have hl1 : (shift1LCP lcp).getD 1 0 = 0 := by
        rw [Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by simp [shift1LCP, hlcp_sz]; omega), Option.getD_some]
        have h1 : (shift1LCP lcp)[1]'(by simp [shift1LCP, hlcp_sz]; omega) =
            lcp.toList[0]'(by simpa [hlcp_sz] using (show 0 < T.size by omega)) := by
          simp [shift1LCP]
        rw [h1, List.getElem_of_eq hlcp _, getElem_lcpArray_zero]
      have h0 : (shift1SA T sa).getD 0 0 = T.size := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [shift1SA]),
          Option.getD_some]; simp [shift1SA]
      have h1 : (shift1SA T sa).getD 1 0 < T.size := by
        rw [sa'_getD_eq hsa_sz hr]
        have := hsa.getElem_lt (r := 0) (by simpa [hsa_sz] using (show 0 < T.size by omega))
        simpa [shift1SA] using this
      simp only [Nat.zero_add, Nat.sub_self]
      rw [h0, hl1]
      omega
    | succ m =>
      have hm1 : m + 1 < T.size := by omega
      have hlm : (shift1LCP lcp).getD (m + 2) 0 =
          List.lcpLen
            (T.toList.drop (sa.toList[m]'(by simpa [hsa_sz] using (show m < T.size by omega))))
            (T.toList.drop (sa.toList[m + 1]'(by simpa [hsa_sz] using hm1))) := by
        rw [Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by simp [shift1LCP, hlcp_sz]; omega), Option.getD_some]
        have hget : (shift1LCP lcp)[m + 2]'(by simp [shift1LCP, hlcp_sz]; omega) =
            lcp.toList[m + 1]'(by simpa [hlcp_sz] using hm1) := by simp [shift1LCP]
        rw [hget, List.getElem_of_eq hlcp _, getElem_lcpArray_of_pos T.toList sa.toList
          (by rw [length_lcpArray, hsa.length_eq]; simpa using hm1) (Nat.succ_pos _)]
        rfl
      have hle1 := List.lcpLen_le_length_left
        (T.toList.drop (sa.toList[m]'(by simpa [hsa_sz] using (show m < T.size by omega))))
        (T.toList.drop (sa.toList[m + 1]'(by simpa [hsa_sz] using hm1)))
      have hle2 := List.lcpLen_le_length_right
        (T.toList.drop (sa.toList[m]'(by simpa [hsa_sz] using (show m < T.size by omega))))
        (T.toList.drop (sa.toList[m + 1]'(by simpa [hsa_sz] using hm1)))
      simp only [List.length_drop, Array.length_toList] at hle1 hle2
      have hlt1 : sa.toList[m]'(by simpa [hsa_sz] using (show m < T.size by omega)) < T.size :=
        hsa.getElem_lt (r := m) (by simpa [hsa_sz] using (show m < T.size by omega))
      have hlt2 : sa.toList[m + 1]'(by simpa [hsa_sz] using hm1) < T.size :=
        hsa.getElem_lt (r := m + 1) (by simpa [hsa_sz] using hm1)
      have hg1 : (shift1SA T sa).getD (m + 1) 0 =
          sa.toList[m]'(by simpa [hsa_sz] using (show m < T.size by omega)) := by
        rw [sa'_getD_eq hsa_sz (by omega)]; simp [shift1SA]
      have hg2 : (shift1SA T sa).getD (m + 2) 0 =
          sa.toList[m + 1]'(by simpa [hsa_sz] using hm1) := by
        rw [sa'_getD_eq hsa_sz hr]; simp [shift1SA]
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub, hg1, hg2, hlm]
      omega

/-- Prefix membership in `w'.drop (sa'[t])` is equivalent to `d ≤ lcpLen`. -/
theorem nodeStr_prefix_iff_lcp {T sa : Array ℕ}
    {nd : STNode} (hrep : nd.repPos ≤ T.size) (hdep : nd.repPos + nd.strDepth ≤ T.size + 1)
    {t : ℕ} :
    nodeStr T nd <+: (shift1Sent T).toList.drop ((shift1SA T sa).getD t 0) ↔
      nd.strDepth ≤ List.lcpLen ((shift1Sent T).toList.drop nd.repPos)
        ((shift1Sent T).toList.drop ((shift1SA T sa).getD t 0)) := by
  unfold nodeStr
  rw [List.le_lcpLen_iff]
  have hlen1 : nd.strDepth ≤ ((shift1Sent T).toList.drop nd.repPos).length := by
    rw [List.length_drop, shift1Sent_toList]; simp; omega
  constructor
  · intro hp
    have hlen2 : nd.strDepth ≤ ((shift1Sent T).toList.drop ((shift1SA T sa).getD t 0)).length := by
      have := hp.length_le
      rw [List.length_take] at this
      omega
    refine ⟨hlen1, hlen2, ?_⟩
    obtain ⟨rest, hrest⟩ := hp
    rw [← hrest, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
      Nat.min_self]
  · rintro ⟨_, hlen2, htake⟩
    rw [htake]
    exact List.take_prefix _ _

/-- Adjacent-element relation predicate on lists (self-contained `List.Chain'` replacement). -/
@[expose] def STChain {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => R a b ∧ STChain R (b :: t)

theorem stChain_singleton {α : Type} {R : α → α → Prop} (a : α) : STChain R [a] := trivial

theorem stChain_cons_cons {α : Type} {R : α → α → Prop} {a b : α} {t : List α} :
    STChain R (a :: b :: t) ↔ R a b ∧ STChain R (b :: t) := Iff.rfl

theorem stChain_imp_of_mem {α : Type} {R S : α → α → Prop} {l : List α}
    (hl : STChain R l) (h : ∀ {a b}, a ∈ l → b ∈ l → R a b → S a b) : STChain S l := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t' =>
      exact ⟨h List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hl.1,
        ih hl.2 (fun ha hb hr => h (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) hr)⟩

theorem stChain_append {α : Type} {R : α → α → Prop} {l₁ l₂ : List α} :
    STChain R (l₁ ++ l₂) ↔
      STChain R l₁ ∧ STChain R l₂ ∧
        ∀ a, l₁.getLast? = some a → ∀ b, l₂.head? = some b → R a b := by
  induction l₁ with
  | nil => simp [STChain]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => simp [STChain]
      | cons y ys =>
        simp only [List.singleton_append, STChain, true_and, List.getLast?_singleton,
          List.head?_cons, Option.some.injEq, forall_eq']
        tauto
    | cons y ys =>
      simp only [List.cons_append, STChain]
      rw [← List.cons_append, ih]
      have hgl : (x :: y :: ys).getLast? = (y :: ys).getLast? := List.getLast?_cons_cons
      rw [hgl]
      tauto

theorem stChain_iff_getElem {α : Type} {R : α → α → Prop} {l : List α} :
    STChain R l ↔ ∀ i (hi : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'hi) := by
  induction l with
  | nil => simp [STChain]
  | cons x xs ih =>
    cases xs with
    | nil => simp [STChain]
    | cons y ys =>
      simp only [STChain, ih]
      constructor
      · rintro ⟨hxy, hrest⟩ i hi
        cases i with
        | zero => exact hxy
        | succ k => exact hrest k (by simp at hi ⊢; omega)
      · intro h
        refine ⟨h 0 (by simp), fun k hk => h (k + 1) (by simp at hk ⊢; omega)⟩

/-- Invariant of the suffix-tree monotone-stack construction after inserting leaves `0 .. r - 1`. -/
structure STBuildInv (T sa lcp : Array ℕ) (r : ℕ)
    (nodes : Array STNode) (stk : List ℕ) (lcpNode : Array ℕ) : Prop where
  nodes_pos : 0 < nodes.size
  nodes_le : nodes.size ≤ 2 * r + 1
  lcpNode_sz : lcpNode.size = T.size + 1
  stk_ne : stk ≠ []
  stk_nodup : stk.Nodup
  stk_last : stk.getLast stk_ne = 0
  stk_lt : ∀ u ∈ stk, u < nodes.size
  stk_chain : STChain (fun a b =>
    (nodes.getD a ⟨0, 0, 0, 0, 0, 0⟩).parent = b ∧
    (nodes.getD b ⟨0, 0, 0, 0, 0, 0⟩).strDepth < (nodes.getD a ⟨0, 0, 0, 0, 0, 0⟩).strDepth) stk
  root_spec :
    let rt := nodes.getD 0 ⟨0, 0, 0, 0, 0, 0⟩
    rt.strDepth = 0 ∧ rt.saLo = 0 ∧ rt.repPos = (shift1SA T sa).getD 0 0 ∧
    rt.parent = 0 ∧ rt.slink = 0
  stk_head_zero : r = 0 → stk = [0]
  stk_head_pos : 0 < r →
    let top := nodes.getD (stk.head stk_ne) ⟨0, 0, 0, 0, 0, 0⟩
    top.saLo = r - 1 ∧ top.strDepth = T.size + 1 - (shift1SA T sa).getD (r - 1) 0
  stk_tail_lo : ∀ u ∈ stk.tail, u = 0 ∨ (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).saLo + 1 < r
  node_core : ∀ u (hu : u < nodes.size),
    let nd := nodes[u]'hu
    let hi := if u ∈ stk then r - 1 else nd.saHi
    nd.saLo ≤ T.size ∧
    nd.repPos = (shift1SA T sa).getD nd.saLo 0 ∧
    nd.repPos + nd.strDepth ≤ T.size + 1 ∧
    nd.parent < nodes.size ∧
    nd.slink = 0 ∧
    (u ≠ 0 → (nodes.getD nd.parent ⟨0, 0, 0, 0, 0, 0⟩).strDepth < nd.strDepth) ∧
    (0 < nd.saLo → (shift1LCP lcp).getD nd.saLo 0 < nd.strDepth) ∧
    (r = 0 → nd.saLo = 0) ∧
    (0 < r → nd.saLo ≤ hi ∧ hi < r ∧
      (∀ k, nd.saLo < k → k ≤ hi → nd.strDepth ≤ (shift1LCP lcp).getD k 0) ∧
      (nd.saLo = hi → nd.repPos + nd.strDepth = T.size + 1 ∨ u = 0) ∧
      (nd.saLo < hi → ∃ k, nd.saLo < k ∧ k ≤ hi ∧ (shift1LCP lcp).getD k 0 = nd.strDepth)) ∧
    (u ∉ stk → u ≠ 0 ∧ 0 < r ∧ nd.saHi + 1 < r ∧
      (shift1LCP lcp).getD (nd.saHi + 1) 0 < nd.strDepth) ∧
    (u ≠ 0 → 0 < r →
      let pnd := nodes.getD nd.parent ⟨0, 0, 0, 0, 0, 0⟩
      pnd.saLo ≤ nd.saLo ∧
      (nd.parent ∉ stk → u ∉ stk ∧ nd.saHi ≤ pnd.saHi) ∧
      (pnd.saLo < nd.saLo → (shift1LCP lcp).getD nd.saLo 0 = pnd.strDepth) ∧
      (u ∉ stk → (nd.parent ∈ stk ∨ nd.saHi < pnd.saHi) →
        (shift1LCP lcp).getD (nd.saHi + 1) 0 = pnd.strDepth))
  inj_lo_dep : ∀ u₁ u₂ (h₁ : u₁ < nodes.size) (h₂ : u₂ < nodes.size),
    (nodes[u₁]'h₁).saLo = (nodes[u₂]'h₂).saLo →
    (nodes[u₁]'h₁).strDepth = (nodes[u₂]'h₂).strDepth → u₁ = u₂
  leaves_exist : ∀ t, t < r → ∃ u, ∃ (hu : u < nodes.size),
    (nodes[u]'hu).saLo = t ∧ (if u ∈ stk then r - 1 else (nodes[u]'hu).saHi) = t ∧
    (nodes[u]'hu).strDepth = T.size + 1 - (shift1SA T sa).getD t 0
  lcpNode_spec : ∀ k, 1 ≤ k → k < r →
    let u := lcpNode.getD k 0
    ∃ hu : u < nodes.size,
      let nd := nodes[u]'hu
      nd.strDepth = (shift1LCP lcp).getD k 0 ∧
      nd.saLo ≤ k - 1 ∧
      (u ∉ stk → k ≤ nd.saHi)

theorem lcpLen_interval_ge_of_sa_lt {T sa lcp : Array ℕ}
    (hsa : IsSuffixArray T.toList sa.toList)
    (hlcp : lcp.toList = lcpArray T.toList sa.toList)
    {a b : ℕ} (hab : a < b) (hb : b ≤ T.size) {d : ℕ} :
    (∀ k, a < k → k ≤ b → d ≤ (shift1LCP lcp).getD k 0) ↔
      d ≤ List.lcpLen ((shift1Sent T).toList.drop ((shift1SA T sa).getD a 0))
        ((shift1Sent T).toList.drop ((shift1SA T sa).getD b 0)) := by
  have hsa' := shift1SA_isSuffixArray hsa
  have hsa_sz : sa.size = T.size := by simpa using hsa.length_eq
  have hb' : b < (shift1SA T sa).toList.length := by simp [shift1SA, hsa_sz]; omega
  obtain ⟨hall, rMin, hrMin_lt, hrMin_a, hrMin_b, hrMin_eq⟩ :=
    lcpLen_suffix_interval_min hsa' hab hb'
  rw [sa'_getD_eq hsa_sz (le_of_lt (lt_of_lt_of_le hab hb)), sa'_getD_eq hsa_sz hb]
  constructor
  · intro h
    rw [← hrMin_eq]
    have hrMin_le : rMin ≤ T.size := by simp [shift1SA, hsa_sz] at hrMin_lt; omega
    rw [← lcp'_getD_eq hsa hlcp hrMin_le]
    exact h rMin hrMin_a hrMin_b
  · intro hd k hka hkb
    have hk_le : k ≤ T.size := by omega
    rw [lcp'_getD_eq hsa hlcp hk_le]
    exact le_trans hd (hall k (by simp [shift1SA, hsa_sz]; omega) hka hkb)

theorem sa'_getD_le_size {T sa : Array ℕ} (hsa : IsSuffixArray T.toList sa.toList)
    {r : ℕ} (hr : r ≤ T.size) : (shift1SA T sa).getD r 0 ≤ T.size := by
  have hsa_sz : sa.size = T.size := by simpa using hsa.length_eq
  rw [sa'_getD_eq hsa_sz hr]
  have := (shift1SA_isSuffixArray hsa).getElem_lt (r := r) (by simp [shift1SA, hsa_sz]; omega)
  rw [shift1Sent_toList] at this
  simp only [List.length_append, List.length_map, Array.length_toList,
    List.length_singleton] at this
  omega

theorem stArray_getD_eq_getElem {α : Type} (a : Array α) {i : ℕ} (hi : i < a.size) (d : α) :
    a.getD i d = a[i]'hi := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]

theorem chain'_strict_head_not_parent {nodes : Array STNode} {stk : List ℕ}
    (hchain : STChain (fun a b =>
      (nodes.getD a ⟨0, 0, 0, 0, 0, 0⟩).parent = b ∧
      (nodes.getD b ⟨0, 0, 0, 0, 0, 0⟩).strDepth <
        (nodes.getD a ⟨0, 0, 0, 0, 0, 0⟩).strDepth) stk) :
    ∀ {a b : ℕ} {rest : List ℕ}, stk = a :: rest → b ∈ rest →
      (nodes.getD b ⟨0, 0, 0, 0, 0, 0⟩).strDepth <
        (nodes.getD a ⟨0, 0, 0, 0, 0, 0⟩).strDepth := by
  induction stk with
  | nil => intro _ _ _ h; cases h
  | cons x xs ih =>
    intro a b rest h hb
    have hx : x = a := (List.cons.inj h).1
    have hxs : xs = rest := (List.cons.inj h).2
    subst hx hxs
    cases xs with
    | nil => cases hb
    | cons y ys =>
      rw [stChain_cons_cons] at hchain
      rcases List.mem_cons.mp hb with rfl | hby
      · exact hchain.1.2
      · exact lt_trans (ih hchain.2 rfl hby) hchain.1.2

theorem popStackLoop_spec (r h : ℕ) :
    ∀ (stk : List ℕ) (nodes : Array STNode) (lastPop : Option ℕ),
      (hne : stk ≠ []) → stk.Nodup → stk.getLast hne = 0 →
      (∀ u ∈ stk, u < nodes.size) →
      STChain (fun a b =>
        (nodes.getD a ⟨0, 0, 0, 0, 0, 0⟩).parent = b ∧
        (nodes.getD b ⟨0, 0, 0, 0, 0, 0⟩).strDepth <
          (nodes.getD a ⟨0, 0, 0, 0, 0, 0⟩).strDepth) stk →
      (nodes.getD 0 ⟨0, 0, 0, 0, 0, 0⟩).strDepth = 0 →
      let res := popStackLoop r h nodes stk lastPop
      let nodes1 := res.val.1
      let stk1 := res.val.2.1
      let lp := res.val.2.2
      ∃ popped : List ℕ, ∃ (hne1 : stk1 ≠ []), ∃ (hsz : nodes1.size = nodes.size),
        stk = popped ++ stk1 ∧
        res.cost ≤ 4 * popped.length + 2 ∧
        stk1.getLast hne1 = 0 ∧
        (nodes1.getD (stk1.head hne1) ⟨0, 0, 0, 0, 0, 0⟩).strDepth ≤ h ∧
        (∀ u ∈ popped, h < (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).strDepth) ∧
        (∀ u (hu : u < nodes.size),
          nodes1[u]'(hsz.symm ▸ hu) =
            if u ∈ popped then { nodes[u]'hu with saHi := r - 1 } else nodes[u]'hu) ∧
        (popped = [] → lp = lastPop) ∧
        (∀ hneP : popped ≠ [], lp = some (popped.getLast hneP) ∧
          (nodes1.getD (popped.getLast hneP) ⟨0, 0, 0, 0, 0, 0⟩).parent = stk1.head hne1) := by
  intro stk
  induction stk with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons u rest ih =>
    intro nodes lastPop _ hnd hlast hlt hchain hrt0
    suffices ∀ res, res = popStackLoop r h nodes (u :: rest) lastPop →
        let nodes1 := res.val.1
        let stk1 := res.val.2.1
        let lp := res.val.2.2
        ∃ popped : List ℕ, ∃ (hne1 : stk1 ≠ []), ∃ (hsz : nodes1.size = nodes.size),
          u :: rest = popped ++ stk1 ∧
          res.cost ≤ 4 * popped.length + 2 ∧
          stk1.getLast hne1 = 0 ∧
          (nodes1.getD (stk1.head hne1) ⟨0, 0, 0, 0, 0, 0⟩).strDepth ≤ h ∧
          (∀ v ∈ popped, h < (nodes.getD v ⟨0, 0, 0, 0, 0, 0⟩).strDepth) ∧
          (∀ v (hv : v < nodes.size),
            nodes1[v]'(hsz.symm ▸ hv) =
              if v ∈ popped then { nodes[v]'hv with saHi := r - 1 } else nodes[v]'hv) ∧
          (popped = [] → lp = lastPop) ∧
          (∀ hneP : popped ≠ [], lp = some (popped.getLast hneP) ∧
            (nodes1.getD (popped.getLast hneP) ⟨0, 0, 0, 0, 0, 0⟩).parent = stk1.head hne1) by
      exact this _ rfl
    intro res hres
    by_cases hgt : (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).strDepth > h
    · let nd := nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩
      let nodes' := nodes.setIfInBounds u { nd with saHi := r - 1 }
      have hbody : popStackLoop r h nodes (u :: rest) lastPop =
          (popStackLoop r h nodes' rest (some u)).bind fun out => CostM.charge 4 out := by
        rw [popStackLoop]; simp only [hgt, ↓reduceIte]; rfl
      rw [hbody] at hres; subst hres
      simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
      have hu_lt : u < nodes.size := hlt u List.mem_cons_self
      have hrest_ne : rest ≠ [] := by
        intro hemp; subst hemp
        have hu0 : u = 0 := by simpa using hlast
        subst hu0; omega
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hu_not_rest : u ∉ rest := (List.nodup_cons.mp hnd).1
      have hlast_rest : rest.getLast hrest_ne = 0 := by
        simpa [List.getLast_cons hrest_ne] using hlast
      have hsz' : nodes'.size = nodes.size := Array.size_setIfInBounds
      have hget'_other : ∀ v, v ≠ u →
          nodes'.getD v ⟨0, 0, 0, 0, 0, 0⟩ = nodes.getD v ⟨0, 0, 0, 0, 0, 0⟩ := by
        intro v hv
        rw [array_getD_setIfInBounds nodes u _ _ hu_lt v]; simp [hv.symm]
      have hu_ne0 : u ≠ 0 := fun h0 => by subst h0; omega
      have hchain_rest : STChain (fun a b =>
          (nodes'.getD a ⟨0, 0, 0, 0, 0, 0⟩).parent = b ∧
          (nodes'.getD b ⟨0, 0, 0, 0, 0, 0⟩).strDepth <
            (nodes'.getD a ⟨0, 0, 0, 0, 0, 0⟩).strDepth) rest := by
        cases hrc : rest with
        | nil => exact absurd hrc hrest_ne
        | cons v vs =>
          rw [hrc, stChain_cons_cons] at hchain
          have hsub : ∀ x ∈ v :: vs, x ≠ u := fun x hx hxu => hu_not_rest (hrc ▸ hxu ▸ hx)
          exact stChain_imp_of_mem hchain.2 fun {a b} ha hb hab => by
            rw [hget'_other a (hsub a ha), hget'_other b (hsub b hb)]; exact hab
      have hrt0' : (nodes'.getD 0 ⟨0, 0, 0, 0, 0, 0⟩).strDepth = 0 := by
        rw [hget'_other 0 hu_ne0.symm]; exact hrt0
      obtain ⟨popped, hne1, hsz1, heq_rest, hcost1, hlast1, htop1, hpop_gt, hupd1, hlp_nil,
        hlp_ne⟩ :=
        ih nodes' (some u) hrest_ne hnd_rest hlast_rest
          (fun v hv => by rw [hsz']; exact hlt v (List.mem_cons_of_mem _ hv))
          hchain_rest hrt0'
      have hsz_tot : (popStackLoop r h nodes' rest (some u)).val.1.size = nodes.size :=
        hsz1.trans hsz'
      refine ⟨u :: popped, hne1, hsz_tot, congrArg (u :: ·) heq_rest, by simp; omega, hlast1,
        htop1, fun v hv => ?_, fun v hv => ?_, fun h => (by cases h), fun hneUp => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hvp
        · exact hgt
        · have hv_ne : v ≠ u := fun e => hu_not_rest (e ▸ (heq_rest ▸ List.mem_append_left _ hvp))
          have := hpop_gt v hvp; rwa [hget'_other v hv_ne] at this
      · have h1 := hupd1 v (hsz'.symm ▸ hv)
        by_cases hvu : v = u
        · subst hvu
          have hv_notp : v ∉ popped := fun hp =>
            hu_not_rest (heq_rest ▸ List.mem_append_left _ hp)
          simp only [List.mem_cons, true_or, ↓reduceIte]
          simp only [hv_notp, ↓reduceIte] at h1
          rw [h1]; dsimp only [nodes', nd]
          rw [Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; exact hu_lt),
            stArray_getD_eq_getElem nodes hu_lt]
        · simp only [List.mem_cons, hvu, false_or]
          have hget_v : nodes'[v]'(hsz'.symm ▸ hv) = nodes[v]'hv := by
            dsimp only [nodes']
            rw [Array.getElem_setIfInBounds_ne hv (Ne.symm hvu)]
          rwa [hget_v] at h1
      · by_cases hpe : popped = []
        · have hgl_eq : (u :: popped).getLast hneUp = u := by subst hpe; rfl
          rw [hgl_eq]
          refine ⟨hlp_nil hpe, ?_⟩
          rw [hpe, List.nil_append] at heq_rest
          have hhead_eq : (popStackLoop r h nodes' rest (some u)).val.2.1.head hne1 =
              rest.head hrest_ne := by
            congr 1; exact heq_rest.symm
          rw [hhead_eq]
          have h1 := hupd1 u (hsz'.symm ▸ hu_lt)
          have hu_notp : u ∉ popped := by rw [hpe]; exact List.not_mem_nil
          simp only [hu_notp, ↓reduceIte] at h1
          have hu_lt1 : u < (popStackLoop r h nodes' rest (some u)).val.1.size :=
            hsz_tot.symm ▸ hu_lt
          rw [stArray_getD_eq_getElem _ hu_lt1, h1]
          dsimp only [nodes', nd]
          rw [Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; exact hu_lt)]
          obtain ⟨v, vs, hrc⟩ := List.exists_cons_of_ne_nil hrest_ne
          subst hrc
          rw [stChain_cons_cons] at hchain
          exact hchain.1.1
        · rw [List.getLast_cons hpe]
          exact hlp_ne hpe
    · have hbody : popStackLoop r h nodes (u :: rest) lastPop =
          CostM.charge 2 (nodes, u :: rest, lastPop) := by
        rw [popStackLoop]; simp only [hgt, ↓reduceIte]
      rw [hbody] at hres; subst hres
      dsimp only [CostM.val_charge, CostM.cost_charge]
      refine ⟨[], List.cons_ne_nil _ _, rfl, rfl, by omega, hlast,
        by simp only [List.head_cons]; omega,
        fun _ h => (by cases h), fun v hv => by simp, fun _ => rfl, fun h => absurd rfl h⟩

theorem flushStackLoop_spec (n : ℕ) :
    ∀ (stk : List ℕ) (nodes : Array STNode),
      stk.Nodup → (∀ u ∈ stk, u < nodes.size) →
      let res := flushStackLoop n nodes stk
      ∃ hsz : res.val.size = nodes.size,
        res.cost ≤ 3 * stk.length + 1 ∧
        ∀ u (hu : u < nodes.size),
          res.val[u]'(hsz.symm ▸ hu) =
            if u ∈ stk then { nodes[u]'hu with saHi := n } else nodes[u]'hu := by
  intro stk
  induction stk with
  | nil =>
    intro nodes _ _
    suffices ∀ res, res = flushStackLoop n nodes [] →
        ∃ hsz : res.val.size = nodes.size,
          res.cost ≤ 3 * [].length + 1 ∧
          ∀ u (hu : u < nodes.size),
            res.val[u]'(hsz.symm ▸ hu) =
              if u ∈ [] then { nodes[u]'hu with saHi := n } else nodes[u]'hu by
      exact this _ rfl
    intro res hres
    have hbody : flushStackLoop n nodes [] = CostM.charge 1 nodes := by rw [flushStackLoop]
    rw [hbody] at hres; subst hres
    exact ⟨rfl, by simp, fun u hu => by simp⟩
  | cons u rest ih =>
    intro nodes hnd hlt
    suffices ∀ res, res = flushStackLoop n nodes (u :: rest) →
        ∃ hsz : res.val.size = nodes.size,
          res.cost ≤ 3 * (u :: rest).length + 1 ∧
          ∀ v (hv : v < nodes.size),
            res.val[v]'(hsz.symm ▸ hv) =
              if v ∈ u :: rest then { nodes[v]'hv with saHi := n } else nodes[v]'hv by
      exact this _ rfl
    intro res hres
    set nd := nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩
    set nodes' := nodes.setIfInBounds u { nd with saHi := n }
    have hbody : flushStackLoop n nodes (u :: rest) =
        (flushStackLoop n nodes' rest).bind fun out => CostM.charge 3 out := by
      rw [flushStackLoop]
    rw [hbody] at hres; subst hres
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    have hu_lt : u < nodes.size := hlt u List.mem_cons_self
    have hu_not : u ∉ rest := (List.nodup_cons.mp hnd).1
    have hsz' : nodes'.size = nodes.size := Array.size_setIfInBounds
    obtain ⟨hsz1, hcost1, hupd1⟩ :=
      ih nodes' (List.nodup_cons.mp hnd).2 (fun v hv => by
        rw [hsz']; exact hlt v (List.mem_cons_of_mem _ hv))
    refine ⟨hsz1.trans hsz', by simp; omega, fun v hv => ?_⟩
    have h1 := hupd1 v (hsz'.symm ▸ hv)
    by_cases hvu : v = u
    · subst hvu
      simp only [List.mem_cons, true_or, ↓reduceIte]
      simp only [hu_not, ↓reduceIte] at h1
      rw [h1]; dsimp only [nodes', nd]
      rw [Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; exact hu_lt),
        stArray_getD_eq_getElem nodes hu_lt]
    · simp only [List.mem_cons, hvu, false_or]
      have hget : nodes'[v]'(hsz'.symm ▸ hv) = nodes[v]'hv := by
        dsimp only [nodes']
        rw [Array.getElem_setIfInBounds_ne hv (Ne.symm hvu)]
      rwa [hget] at h1


end Papers.arxiv_2508_05124
