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

public import Papers.arxiv_2308_13836.CoreTheorems
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear, Full, and Skip List Prefix Authentication Schemes (`arXiv:2308.13836`, Sections 6.1–6.2)

This module introduces the shared vertex carrier `LinVertex` (`V_lin = {p_n : n ≥ 1} ∪ {n : n ≥ 1}`)
and the reusable monotone linear-extension DAG constructor `mkLinExtensionDAG`, then formalizes:

- **Section 6.1 (`main.tex:651–672`) — Linear Linking Scheme (`linearGraph`) and Full Linking
  Scheme (`fullGraph`)**:
  - `linearGraph`, exact prefix certificate size `len_t - len_s + 1`, certificate pool of size
    `n`, digest pool of size `1`, exact vertex count `2n`, exact edge count `2n - 1`, constant
    identifier size `≤ 2`, and concrete non-vacuity / forgery witnesses.
  - `fullGraph`, exact prefix certificate size `len_t`, exact edge count `n(n+1)/2` (`Θ(n²)`),
    and digest pool of size `n`.
- **Section 6.2 (`main.tex:674–688`) — Skip List / CHAINIAC Scheme (`skipGraph`)**:
  - Power-of-two skip edges `(p_n, p_{n - 2^j})` for `2^j ∣ n` and `2^j < n`.
  - Exact quadratic-in-log certificate size `k(k+1)/2 + 1` for `(len_s, len_t) = (1, 2^k)`
    (`skip_cert_pow_two_card`, `main.tex:685`).
  - Amortized edge bound `≤ 3n` (`skip_edges_le`) and worst-case out-degree `≤ Nat.log 2 n + 2`
    (`skip_outDegree_le`).
  - Formalization Note counterexample (`skip_all_divisors_superlinear`) showing that allowing all
    divisors `k ∣ n` (`main.tex:676`) yields at least `(t - 2) · 2^(t - 1) + 1 = Ω(n log n)` edges
    in `[G]_{2^t}`, contradicting amortized `O(n)` edges in Table 1.
-/

public section

namespace Papers.arxiv_2308_13836

/-! ## Shared Linear-Extension Vertex Carrier (`V_lin`) -/

/-- Vertex type `V_lin = {n : n ≥ 1} ∪ {p_n : n ≥ 1}` shared by all linear-extension linking
schemes (`G_lin`, `G_full`, `G_skip`, `G_ls2`, `G_ls3`, Sections 6.1–6.3). -/
inductive LinVertex : Type
  /-- Sequence item sink vertex `n`. -/
  | sink (n : ℕ)
  /-- Digest/chain vertex `p_n`. -/
  | node (n : ℕ)
  deriving DecidableEq, Repr

/-- Order-embedding code into `ℕ` giving a canonical `LinearOrder` on `LinVertex`. -/
@[expose] def LinVertex.toNat : LinVertex → ℕ
  | .sink n => 2 * n
  | .node n => 2 * n + 1

theorem LinVertex.toNat_injective : Function.Injective LinVertex.toNat := by
  intro a b h
  cases a <;> cases b <;> dsimp only [LinVertex.toNat] at h <;> first | omega | congr 1; omega

/-- Canonical linear order on `LinVertex`. -/
instance instLinearOrderLinVertex : LinearOrder LinVertex :=
  LinearOrder.lift' LinVertex.toNat LinVertex.toNat_injective

/-- Strict-decrease rank for termination of monotone linear-extension DAGs. -/
@[expose] def LinVertex.rank : LinVertex → ℕ
  | .sink _ => 0
  | .node n => n

/-- Out-neighborhood finset of a linear-extension graph augmented by `extraOut : ℕ → Finset ℕ`. -/
@[expose] def linExtensionOut (extraOut : ℕ → Finset ℕ) : LinVertex → Finset LinVertex
  | .sink _ => ∅
  | .node n =>
    if n = 0 then ∅
    else if n = 1 then {LinVertex.sink 1}
    else {LinVertex.sink n, LinVertex.node (n - 1)} ∪ (extraOut n).image LinVertex.node

/-- Out-neighborhood of a sink in `linExtensionOut` is empty. -/
theorem linExtensionOut_sink (extraOut : ℕ → Finset ℕ) (n : ℕ) :
    linExtensionOut extraOut (.sink n) = ∅ :=
  rfl

/-- Out-neighborhood of `node 0` in `linExtensionOut` is empty. -/
theorem linExtensionOut_zero (extraOut : ℕ → Finset ℕ) :
    linExtensionOut extraOut (.node 0) = ∅ := by
  simp [linExtensionOut]

/-- Out-neighborhood of `node 1` in `linExtensionOut` is `{sink 1}`. -/
theorem linExtensionOut_one (extraOut : ℕ → Finset ℕ) :
    linExtensionOut extraOut (.node 1) = {LinVertex.sink 1} := by
  simp [linExtensionOut]

/-- Out-neighborhood of `node n` (`n ≥ 2`) in `linExtensionOut`. -/
theorem linExtensionOut_of_two_le (extraOut : ℕ → Finset ℕ) {n : ℕ} (hn : 2 ≤ n) :
    linExtensionOut extraOut (.node n) =
      {LinVertex.sink n, LinVertex.node (n - 1)} ∪ (extraOut n).image LinVertex.node := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [linExtensionOut, h0, h1]

/-- Construct a `FiniteOutDAG LinVertex` extending `G_lin` with strictly backward skip edges
`extraOut n ⊆ [1, n - 1]`. -/
@[expose] def mkLinExtensionDAG (extraOut : ℕ → Finset ℕ)
    (hvalid : ∀ n, 1 ≤ n → ∀ m ∈ extraOut n, 1 ≤ m ∧ m < n) : FiniteOutDAG LinVertex where
  graph := ⟨fun v w => w ∈ linExtensionOut extraOut v⟩
  terminating := by
    refine Subrelation.wf (r := InvImage (· < ·) LinVertex.rank) ?_
      (InvImage.wf LinVertex.rank Nat.lt_wfRel.wf)
    intro w v hadj
    change w ∈ linExtensionOut extraOut v at hadj
    cases v with
    | sink n => simp [linExtensionOut] at hadj
    | node n =>
      by_cases h0 : n = 0
      · subst h0; simp [linExtensionOut] at hadj
      · by_cases h1 : n = 1
        · subst h1
          rw [linExtensionOut_one, Finset.mem_singleton] at hadj
          subst hadj
          simp [InvImage, LinVertex.rank]
        · rw [linExtensionOut_of_two_le extraOut (by omega), Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_image] at hadj
          rcases hadj with (rfl | rfl) | ⟨m, hm, rfl⟩
          · simp only [InvImage, LinVertex.rank]; omega
          · simp only [InvImage, LinVertex.rank]; omega
          · have hlt := (hvalid n (by omega) m hm).2
            simpa [InvImage, LinVertex.rank] using hlt
  outFinset := linExtensionOut extraOut
  mem_outFinset := fun {_ _} => Iff.rfl

/-- Every `LinVertex.sink n` is a sink in `mkLinExtensionDAG`. -/
theorem linExtension_sink_isSink (extraOut : ℕ → Finset ℕ)
    (hvalid : ∀ n, 1 ≤ n → ∀ m ∈ extraOut n, 1 ≤ m ∧ m < n) (n : ℕ) :
    IsSink (mkLinExtensionDAG extraOut hvalid).graph (.sink n) := by
  rw [isSink_iff]
  intro w hw
  simp [mkLinExtensionDAG, linExtensionOut] at hw

/-- Sink edge `(node n, sink n)` always exists in `mkLinExtensionDAG` for `n ≥ 1`. -/
theorem linExtension_adj_sink (extraOut : ℕ → Finset ℕ)
    (hvalid : ∀ n, 1 ≤ n → ∀ m ∈ extraOut n, 1 ≤ m ∧ m < n) {n : ℕ} (hn : 1 ≤ n) :
    (mkLinExtensionDAG extraOut hvalid).graph.Adj (.node n) (.sink n) := by
  change LinVertex.sink n ∈ linExtensionOut extraOut (.node n)
  by_cases h1 : n = 1
  · subst h1; rw [linExtensionOut_one]; simp
  · rw [linExtensionOut_of_two_le extraOut (by omega)]; simp

/-- `LinVertex.node n` (`n ≥ 1`) is never a sink in `mkLinExtensionDAG`. -/
theorem linExtension_node_not_isSink (extraOut : ℕ → Finset ℕ)
    (hvalid : ∀ n, 1 ≤ n → ∀ m ∈ extraOut n, 1 ≤ m ∧ m < n) {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsSink (mkLinExtensionDAG extraOut hvalid).graph (.node n) :=
  fun hs => (isSink_iff.mp hs (.sink n)) (linExtension_adj_sink extraOut hvalid hn)

/-- Predecessor edge `(node (m + 1), node m)` always exists in `mkLinExtensionDAG` for `m ≥ 1`. -/
theorem linExtension_adj_pred (extraOut : ℕ → Finset ℕ)
    (hvalid : ∀ n, 1 ≤ n → ∀ m ∈ extraOut n, 1 ≤ m ∧ m < n) {m : ℕ} (hm : 1 ≤ m) :
    (mkLinExtensionDAG extraOut hvalid).graph.Adj (.node (m + 1)) (.node m) := by
  change LinVertex.node m ∈ linExtensionOut extraOut (.node (m + 1))
  rw [linExtensionOut_of_two_le extraOut (by omega)]
  simp

/-- Reachability along the chain `node n →* node i` for `1 ≤ i ≤ n`. -/
theorem linExtension_reach_node (extraOut : ℕ → Finset ℕ)
    (hvalid : ∀ n, 1 ≤ n → ∀ m ∈ extraOut n, 1 ≤ m ∧ m < n)
    {i n : ℕ} (hi : 1 ≤ i) (hle : i ≤ n) :
    Relation.ReflTransGen (mkLinExtensionDAG extraOut hvalid).graph.Adj (.node n) (.node i) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hEq : i = m + 1
    · subst hEq; exact Relation.ReflTransGen.refl
    · have hm : 1 ≤ m := by omega
      exact Relation.ReflTransGen.head (linExtension_adj_pred extraOut hvalid hm)
        (ih (by omega))

private theorem labelDetermines_of_outStep {V : Type*} {G : Digraph V} {U : Set V} {v : V}
    (hns : ¬ IsSink G v) (hstep : ∀ w, G.Adj v w → LabelDetermines G U w) :
    LabelDetermines G U v := by
  intro π ⟨s, ⟨hchain, hhead, hlast⟩, hs⟩
  cases π with
  | nil => simp at hhead
  | cons a as =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases as with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact (hns hs).elim
    | cons b bs =>
      have hab : G.Adj a b := List.IsChain.rel hchain
      have hlast' : (b :: bs).getLast? = some s := by simpa using hlast
      obtain ⟨u, hu, huU⟩ := hstep b hab (b :: bs) ⟨s, ⟨hchain.tail, rfl, hlast'⟩, hs⟩
      exact ⟨u, List.mem_cons_of_mem _ hu, huU⟩

/-- Every `node n` (`n ≥ 1`) is a tight commitment to `{sink 1, ..., sink n}` in any
monotone linear-extension DAG. -/
theorem linExtension_tightCommitment (extraOut : ℕ → Finset ℕ)
    (hvalid : ∀ n, 1 ≤ n → ∀ m ∈ extraOut n, 1 ≤ m ∧ m < n) {n : ℕ} (hn : 1 ≤ n) :
    IsTightCommitment (mkLinExtensionDAG extraOut hvalid).graph
      {LinVertex.node n} (sinkPrefix LinVertex.sink n) := by
  constructor
  · intro v hv
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hv
    rw [mem_reachSet_iff]
    refine ⟨.node n, rfl, ?_⟩
    exact Relation.ReflTransGen.tail (linExtension_reach_node extraOut hvalid hi1 hi2)
      (linExtension_adj_sink extraOut hvalid hi1)
  · intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    induction n using Nat.strongRecOn with
    | ind n ih =>
      refine labelDetermines_of_outStep
        (linExtension_node_not_isSink extraOut hvalid hn) fun w hw => ?_
      change w ∈ linExtensionOut extraOut (.node n) at hw
      by_cases h1 : n = 1
      · subst h1
        rw [linExtensionOut_one, Finset.mem_singleton] at hw
        subst hw
        exact labelDetermines_of_mem ⟨1, ⟨le_rfl, le_rfl⟩, rfl⟩
      · rw [linExtensionOut_of_two_le extraOut (by omega), Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image] at hw
        rcases hw with (rfl | rfl) | ⟨m, hm, rfl⟩
        · exact labelDetermines_of_mem ⟨n, ⟨hn, le_rfl⟩, rfl⟩
        · have hsub : sinkPrefix LinVertex.sink (n - 1) ⊆ sinkPrefix LinVertex.sink n := by
            rintro _ ⟨j, ⟨hj1, hj2⟩, rfl⟩; exact ⟨j, ⟨hj1, by omega⟩, rfl⟩
          exact labelDetermines_mono hsub (ih (n - 1) (by omega) (by omega))
        · obtain ⟨hm1, hmlt⟩ := hvalid n hn m hm
          have hsub : sinkPrefix LinVertex.sink m ⊆ sinkPrefix LinVertex.sink n := by
            rintro _ ⟨j, ⟨hj1, hj2⟩, rfl⟩; exact ⟨j, ⟨hj1, by omega⟩, rfl⟩
          exact labelDetermines_mono hsub (ih m hmlt hm1)

/-- Exact reachability finset `reachFinset (node n) = {node 1..n} ∪ {sink 1..n}` for any
monotone linear-extension DAG. -/
theorem linExtension_reachFinset (extraOut : ℕ → Finset ℕ)
    (hvalid : ∀ n, 1 ≤ n → ∀ m ∈ extraOut n, 1 ≤ m ∧ m < n) {n : ℕ} (hn : 1 ≤ n) :
    (mkLinExtensionDAG extraOut hvalid).reachFinset (.node n) =
      (Finset.Icc 1 n).image LinVertex.node ∪ (Finset.Icc 1 n).image LinVertex.sink := by
  ext v
  rw [(mkLinExtensionDAG extraOut hvalid).mem_reachFinset, Finset.mem_union,
    Finset.mem_image, Finset.mem_image]
  constructor
  · intro hrt
    have hbound : ∀ a b : LinVertex,
        Relation.ReflTransGen (mkLinExtensionDAG extraOut hvalid).graph.Adj a b →
        (∃ i, 1 ≤ i ∧ i ≤ n ∧ a = .node i) ∨ (∃ i, 1 ≤ i ∧ i ≤ n ∧ a = .sink i) →
        (∃ i, 1 ≤ i ∧ i ≤ n ∧ b = .node i) ∨ (∃ i, 1 ≤ i ∧ i ≤ n ∧ b = .sink i) := by
      intro a b h ha
      induction h with
      | refl => exact ha
      | @tail x y _ hxy ih =>
        rcases ih with ⟨i, hi1, hi2, rfl⟩ | ⟨i, hi1, hi2, rfl⟩
        · change y ∈ linExtensionOut extraOut (.node i) at hxy
          by_cases h1 : i = 1
          · subst h1
            rw [linExtensionOut_one, Finset.mem_singleton] at hxy
            exact Or.inr ⟨1, le_rfl, hn, hxy⟩
          · rw [linExtensionOut_of_two_le extraOut (by omega), Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_image] at hxy
            rcases hxy with (rfl | rfl) | ⟨m, hm, rfl⟩
            · exact Or.inr ⟨i, hi1, hi2, rfl⟩
            · exact Or.inl ⟨i - 1, by omega, by omega, rfl⟩
            · obtain ⟨hm1, hmlt⟩ := hvalid i hi1 m hm
              exact Or.inl ⟨m, hm1, by omega, rfl⟩
        · simp [mkLinExtensionDAG, linExtensionOut] at hxy
    rcases hbound (.node n) v hrt (Or.inl ⟨n, hn, le_rfl, rfl⟩) with
      ⟨i, hi1, hi2, rfl⟩ | ⟨i, hi1, hi2, rfl⟩
    · exact Or.inl ⟨i, Finset.mem_Icc.mpr ⟨hi1, hi2⟩, rfl⟩
    · exact Or.inr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hi2⟩, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      exact linExtension_reach_node extraOut hvalid hi1 hi2
    · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      exact Relation.ReflTransGen.tail (linExtension_reach_node extraOut hvalid hi1 hi2)
        (linExtension_adj_sink extraOut hvalid hi1)

/-- Exact vertex count of `[G]_n` for every monotone linear-extension DAG: `|V([G]_n)| = 2n`
(matches Table 1 "Vertices Amortized: O(n)", "Vertices Worst Case: O(1)"). -/
theorem linExtension_reachFinset_card (extraOut : ℕ → Finset ℕ)
    (hvalid : ∀ n, 1 ≤ n → ∀ m ∈ extraOut n, 1 ≤ m ∧ m < n) {n : ℕ} (hn : 1 ≤ n) :
    ((mkLinExtensionDAG extraOut hvalid).reachFinset (.node n)).card = 2 * n := by
  rw [linExtension_reachFinset extraOut hvalid hn]
  have hdisj : Disjoint ((Finset.Icc 1 n).image LinVertex.node)
      ((Finset.Icc 1 n).image LinVertex.sink) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
    cases h
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => LinVertex.node.inj h),
    Finset.card_image_of_injective _ (fun _ _ h => LinVertex.sink.inj h), Nat.card_Icc]
  omega

/-- Every linking scheme on `mkLinExtensionDAG` with `digestVertex n = node n` has a canonical
1-vertex identifier spec `idPaths i := {node i}`. -/
def linExtensionIdentifierSpec {L : LinkingSchemeGraph LinVertex} {extraOut : ℕ → Finset ℕ}
    {hvalid : ∀ n, 1 ≤ n → ∀ m ∈ extraOut n, 1 ≤ m ∧ m < n}
    (hdag : L.dag = mkLinExtensionDAG extraOut hvalid)
    (hsink : L.sinkEmbed = LinVertex.sink) (hdig : L.digestVertex = LinVertex.node) :
    IdentifierSpec L.toTPAG where
  idPaths := fun i => {LinVertex.node i}
  idPaths_valid := fun i hi => by
    simp only [L.toTPAG_dag, L.toTPAG_digestVertex, hdag, hdig]
    refine ⟨by simp, ?_, ?_⟩
    · intro w hw
      have hw' : w = .node i := by simpa using hw
      subst hw'
      exact Relation.ReflTransGen.refl
    · intro w hw
      have hw' : w = .node i := by simpa using hw
      subst hw'
      exact linExtension_node_not_isSink extraOut hvalid hi
  sink_mem_outNbhd := fun i hi => by
    simp only [L.toTPAG_dag, L.toTPAG_sinkEmbed, hdag, hsink,
      (mkLinExtensionDAG extraOut hvalid).mem_outNbhdFinset]
    refine ⟨by simp, .node i, by simp, linExtension_adj_sink extraOut hvalid hi⟩

/-- Helper lemma: a strictly decreasing list of positive indices `[a_0, ..., a_r]` whose consecutive
pairs are adjacent in `mkLinExtensionDAG` defines a valid `IsSinglePathFrom`. -/
theorem linExtension_isSinglePath_of_chain (extraOut : ℕ → Finset ℕ)
    (hvalid : ∀ n, 1 ≤ n → ∀ m ∈ extraOut n, 1 ≤ m ∧ m < n)
    {start : ℕ} {ns : List ℕ}
    (hpos : ∀ m ∈ ns, 1 ≤ m) (hhead : ns.head? = some start)
    (hchain : (ns.map LinVertex.node).IsChain (mkLinExtensionDAG extraOut hvalid).graph.Adj) :
    IsSinglePathFrom (mkLinExtensionDAG extraOut hvalid).graph (.node start)
      ((ns.map LinVertex.node).toFinset : Set LinVertex) := by
  have hne : ns ≠ [] := by intro h0; simp [h0] at hhead
  have hne_map : ns.map LinVertex.node ≠ [] := by simp [hne]
  refine ⟨(ns.map LinVertex.node).getLast hne_map, ns.map LinVertex.node,
    ⟨hchain, ?_, List.getLast?_eq_some_getLast hne_map⟩, ?_, ?_⟩
  · rw [List.head?_map, hhead]; rfl
  · intro x; simp
  · intro x hx
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    exact linExtension_node_not_isSink extraOut hvalid (hpos m hm)

/-! ## Section 6.1: Linear Linking Scheme (`G_lin`, `main.tex:653–671`) -/

/-- Underlying DAG `G_lin` of the linear linking scheme (`main.tex:655–659`). -/
@[expose] def linearDAG : FiniteOutDAG LinVertex :=
  mkLinExtensionDAG (fun _ => ∅) (fun _ _ _ hm => by simp at hm)

/-- Descending list `[len_t, len_t - 1, ..., len_s + 1]` for `linearGraph`'s prefix certificate. -/
def linearPathList (len_s len_t : ℕ) : List ℕ :=
  ((List.range (len_t - len_s)).map fun j => len_t - j)

private theorem linearPathList_mem {len_s len_t m : ℕ} (hlt : len_s < len_t) :
    m ∈ linearPathList len_s len_t ↔ len_s < m ∧ m ≤ len_t := by
  simp only [linearPathList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨len_t - m, by omega, by omega⟩

private theorem linearPathList_chain {len_s len_t : ℕ} (hs : 1 ≤ len_s) (hlt : len_s < len_t) :
    ((linearPathList len_s len_t).map LinVertex.node).IsChain linearDAG.graph.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [linearPathList, List.length_map, List.length_range] at hi
  simp only [linearPathList, List.getElem_map, List.getElem_range]
  have hstep : len_t - i = (len_t - (i + 1)) + 1 := by omega
  rw [hstep]
  exact linExtension_adj_pred (fun _ => ∅) (fun _ _ _ hm => by simp at hm) (by omega)

/-- **Linear Linking Scheme Graph (`G_lin`, Section 6.1, `main.tex:653–662`)**. -/
def linearGraph : LinkingSchemeGraph LinVertex where
  dag := linearDAG
  sinkEmbed := LinVertex.sink
  sinkEmbed_inj := fun _ _ _ _ h => LinVertex.sink.inj h
  sinkEmbed_isSink := fun n _ => linExtension_sink_isSink _ _ n
  digestVertex := LinVertex.node
  certificateVertices := fun len_s len_t =>
    ((linearPathList len_s len_t).map LinVertex.node).toFinset
  digestVertex_tight := fun n hn => linExtension_tightCommitment _ _ hn
  certificateVertices_path := fun {len_s len_t} hs hlt => by
    refine linExtension_isSinglePath_of_chain _ _ ?_ ?_ (linearPathList_chain hs hlt)
    · intro m hm
      have := (linearPathList_mem hlt).mp hm
      omega
    · have hpos : 0 < len_t - len_s := by omega
      cases hdiff : len_t - len_s with
      | zero => omega
      | succ d => simp [linearPathList, hdiff, List.range_succ_eq_map]
  digestVertex_mem_outNbhd := fun {len_s len_t} hs hlt => by
    rw [linearDAG.mem_outNbhdFinset]
    refine ⟨?_, .node (len_s + 1), ?_, ?_⟩
    · simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
      intro m hm heq
      have := LinVertex.node.inj heq
      have := (linearPathList_mem hlt).mp hm
      omega
    · simp only [List.mem_toFinset, List.mem_map]
      exact ⟨len_s + 1, (linearPathList_mem hlt).mpr ⟨by omega, by omega⟩, rfl⟩
    · exact linExtension_adj_pred _ _ hs

/-- Exact open out-neighborhood of `linearGraph`'s certificate path:
`{p_{len_s}} ∪ {sink (len_s + 1), ..., sink len_t}`. -/
theorem linear_cert_outNbhd {len_s len_t : ℕ} (hs : 1 ≤ len_s) (hlt : len_s < len_t) :
    linearGraph.dag.outNbhdFinset (linearGraph.certificateVertices len_s len_t) =
      insert (.node len_s) ((Finset.Icc (len_s + 1) len_t).image LinVertex.sink) := by
  ext v
  change v ∈ linearDAG.outNbhdFinset
    (((linearPathList len_s len_t).map LinVertex.node).toFinset) ↔ _
  rw [linearDAG.mem_outNbhdFinset, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hvnot, u, hu, huv⟩
    simp only [List.mem_toFinset, List.mem_map] at hu
    obtain ⟨m, hm, rfl⟩ := hu
    obtain ⟨hm1, hm2⟩ := (linearPathList_mem hlt).mp hm
    change v ∈ linExtensionOut (fun _ => ∅) (.node m) at huv
    have h0 : m ≠ 0 := by omega
    have h1 : m ≠ 1 := by omega
    simp only [linExtensionOut, h0, ↓reduceIte, h1, Finset.image_empty, Finset.union_empty,
      Finset.mem_insert, Finset.mem_singleton] at huv
    rcases huv with rfl | rfl
    · exact Or.inr ⟨m, Finset.mem_Icc.mpr ⟨by omega, hm2⟩, rfl⟩
    · by_cases hms : m - 1 = len_s
      · exact Or.inl (by rw [hms])
      · exfalso
        apply hvnot
        simp only [List.mem_toFinset, List.mem_map]
        exact ⟨m - 1, (linearPathList_mem hlt).mpr ⟨by omega, by omega⟩, rfl⟩
  · rintro (rfl | ⟨m, hm, rfl⟩)
    · refine ⟨?_, .node (len_s + 1), ?_, linExtension_adj_pred _ _ hs⟩
      · simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
        intro m hm heq
        have := (linearPathList_mem hlt).mp hm
        have := LinVertex.node.inj heq
        omega
      · simp only [List.mem_toFinset, List.mem_map]
        exact ⟨len_s + 1, (linearPathList_mem hlt).mpr ⟨by omega, by omega⟩, rfl⟩
    · obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      refine ⟨?_, .node m, ?_, linExtension_adj_sink _ _ (by omega)⟩
      · simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
        intro _ _ h; cases h
      · simp only [List.mem_toFinset, List.mem_map]
        exact ⟨m, (linearPathList_mem hlt).mpr ⟨by omega, hm2⟩, rfl⟩

/-- Exact prefix certificate size for `linearGraph`: `len_t - len_s + 1` hashes (`main.tex:670`). -/
theorem linear_cert_card {len_s len_t : ℕ} (hs : 1 ≤ len_s) (hlt : len_s < len_t) :
    (linearGraph.dag.outNbhdFinset (linearGraph.certificateVertices len_s len_t)).card =
      len_t - len_s + 1 := by
  rw [linear_cert_outNbhd hs hlt]
  have hnotmem : LinVertex.node len_s ∉ (Finset.Icc (len_s + 1) len_t).image LinVertex.sink := by
    simp
  rw [Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ (fun _ _ h => LinVertex.sink.inj h), Nat.card_Icc]
  omega

/-- Certificate pool `{p_1, ..., p_n}` for `linearGraph` (`main.tex:670`). -/
def linearCertPool (n : ℕ) : Finset LinVertex :=
  (Finset.Icc 1 n).image LinVertex.node

/-- Exact out-neighborhood of `linearCertPool n` is `{sink 1, ..., sink n}` (size `n`,
matching Table 1 Positional Certificate `$n \cdot k$`). -/
theorem linear_certPool_outNbhd {n : ℕ} (hn : 1 ≤ n) :
    linearGraph.dag.outNbhdFinset (linearCertPool n) = (Finset.Icc 1 n).image LinVertex.sink := by
  ext v
  change v ∈ linearDAG.outNbhdFinset (linearCertPool n) ↔ _
  rw [linearDAG.mem_outNbhdFinset, Finset.mem_image]
  constructor
  · rintro ⟨hvnot, u, hu, huv⟩
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    change v ∈ linExtensionOut (fun _ => ∅) (.node m) at huv
    by_cases h1 : m = 1
    · subst h1
      rw [linExtensionOut_one, Finset.mem_singleton] at huv
      subst huv
      exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, rfl⟩
    · rw [linExtensionOut_of_two_le _ (by omega)] at huv
      simp only [Finset.image_empty, Finset.union_empty, Finset.mem_insert,
        Finset.mem_singleton] at huv
      rcases huv with rfl | rfl
      · exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm2⟩, rfl⟩
      · exfalso
        exact hvnot (Finset.mem_image.mpr ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    refine ⟨?_, .node m, Finset.mem_image.mpr ⟨m, hm, rfl⟩, linExtension_adj_sink _ _ hm1⟩
    simp [linearCertPool]

/-- Exact positional certificate size for `linearGraph`: `n` hashes (`main.tex:670`, Table 1). -/
theorem linear_certPool_card {n : ℕ} (hn : 1 ≤ n) :
    (linearGraph.dag.outNbhdFinset (linearCertPool n)).card = n := by
  rw [linear_certPool_outNbhd hn,
    Finset.card_image_of_injective _ (fun _ _ h => LinVertex.sink.inj h), Nat.card_Icc]
  omega

/-- `linearCertPool` is a valid certificate pool for `linearGraph` (`main.tex:670`). -/
theorem linear_certPool_valid : IsCertificatePool linearGraph.toTPAG linearCertPool := by
  intro len_s len_t hs hlt v hv
  have ht : 1 ≤ len_t := by omega
  change v ∈ linearGraph.dag.outNbhdFinset (linearGraph.certificateVertices len_s len_t) at hv
  rw [linear_cert_outNbhd hs hlt, Finset.mem_insert, Finset.mem_image] at hv
  have hsub : sinkPrefix LinVertex.sink len_t ⊆
      (linearGraph.dag.outNbhdFinset (linearCertPool len_s) : Set LinVertex) ∪
      (linearGraph.dag.outNbhdFinset (linearCertPool len_t) : Set LinVertex) := by
    intro w hw
    right
    rw [Finset.mem_coe, linear_certPool_outNbhd ht]
    obtain ⟨i, hi, rfl⟩ := hw
    exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr hi, rfl⟩
  rcases hv with rfl | ⟨m, hm, rfl⟩
  · have hdet_s : LabelDetermines linearDAG.graph (sinkPrefix LinVertex.sink len_s) (.node len_s) :=
      (linExtension_tightCommitment _ _ hs).2 _ rfl
    refine labelDetermines_mono (Set.Subset.trans ?_ hsub) hdet_s
    rintro w ⟨i, ⟨hi1, hi2⟩, rfl⟩
    exact ⟨i, ⟨hi1, by omega⟩, rfl⟩
  · obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    exact labelDetermines_of_mem (hsub ⟨m, ⟨by omega, hm2⟩, rfl⟩)

/-- Digest pool `{p_n}` of size `1` for `linearGraph` (`main.tex:670`, Table 1). -/
theorem linear_digestPool_valid :
    IsDigestPool linearGraph.toTPAG (fun n => {LinVertex.node n}) := by
  intro n hn
  have hdet : LabelDetermines linearDAG.graph
      ({LinVertex.node n} ∪ {LinVertex.sink (n + 1)}) (.node (n + 1)) := by
    refine labelDetermines_of_outStep (linExtension_node_not_isSink _ _ (by omega)) fun w hw => ?_
    change w ∈ linExtensionOut (fun _ => ∅) (.node (n + 1)) at hw
    rw [linExtensionOut_of_two_le _ (by omega), Finset.image_empty, Finset.union_empty,
      Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact labelDetermines_of_mem (Or.inr rfl)
    · simp only [Nat.add_sub_cancel]
      exact labelDetermines_of_mem (Or.inl rfl)
  refine ⟨?_, ?_⟩
  · rw [LinkingSchemeGraph.toTPAG_dag, LinkingSchemeGraph.toTPAG_sinkEmbed,
      LinkingSchemeGraph.toTPAG_digestVertex]
    simpa [linearGraph] using hdet
  · intro x hx
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    rw [LinkingSchemeGraph.toTPAG_dag, LinkingSchemeGraph.toTPAG_sinkEmbed]
    simpa [linearGraph] using hdet

/-- Exact edge count of `[G_lin]_n` is `2n - 1` (`1 ≤ n`, Table 1 "Edges Amortized: O(n)"). -/
theorem linear_edges_card {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, (linearGraph.dag.outFinset (.node m)).card = 2 * n - 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have h1 : (linearGraph.dag.outFinset (.node 1)).card = 1 := by
        change (linExtensionOut (fun _ => ∅) (.node 1)).card = 1
        simp [linExtensionOut]
      simpa using h1
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ih hk1]
      have hdeg : (linearGraph.dag.outFinset (.node (k + 1))).card = 2 := by
        change (linExtensionOut (fun _ => ∅) (.node (k + 1))).card = 2
        rw [linExtensionOut_of_two_le _ (by omega)]
        simp
      rw [hdeg]
      omega

/-- Concrete non-vacuity witness instantiating `maintheoremLinking`,
`linkingVerifyLiteral_forgeable`, and `uncommitted_target_forgery` on `linearGraph` with
`U = Bool` and 2-bit digests. -/
theorem linear_pas_joint_witness :
    let enc : Bool ↪ List Bool := ⟨fun b => [b], fun _ _ h => (List.cons.inj h).1⟩
    let h : List Bool → List Bool := fun bs => [bs.length % 2 == 1, bs.headD false]
    let h_len : ∀ x, (h x).length = 2 := fun _ => rfl
    let pas := maintheoremLinking linearGraph enc 2 h h_len
    pas.verify (pas.digest [false]) (pas.digest [false, true])
        (pas.certify [false] [false, true]) 1 2 = true ∧
      linkingVerifyLiteral linearGraph 2 h
        (linkingDigest linearGraph enc 2 h h_len [true])
        (linkingDigest linearGraph enc 2 h h_len [false, false])
        (linkingCertify linearGraph enc 2 h h_len [false] [false, false]) 1 2 = true ∧
      ∃ d_s d_t p : List Bool,
        linkingVerify linearGraph 2 h d_s d_t p 1 2 = true ∧
        ∀ s : List Bool, s.length = 1 → linkingDigest linearGraph enc 2 h h_len s ≠ d_s := by
  let enc : Bool ↪ List Bool := ⟨fun b => [b], fun _ _ h => (List.cons.inj h).1⟩
  let h : List Bool → List Bool := fun bs => [bs.length % 2 == 1, bs.headD false]
  have h_len : ∀ x, (h x).length = 2 := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · exact (maintheoremLinking linearGraph enc 2 h h_len).complete ⟨[true], rfl⟩
  · exact (linkingVerifyLiteral_forgeable linearGraph enc 2 h h_len (by decide)).2
  · exact uncommitted_target_forgery linearGraph enc 2 h h_len (by decide)

/-! ## Section 6.1: Full Linking Scheme (`G_full`, `main.tex:672`) -/

/-- Underlying DAG `G_full` of the full linking scheme: edges `(p_j, p_i)` for all `1 ≤ i < j`
(`main.tex:672`). -/
@[expose] def fullDAG : FiniteOutDAG LinVertex :=
  mkLinExtensionDAG (fun n => Finset.Ico 1 n) (fun _ _ _ hm => Finset.mem_Ico.mp hm)

/-- **Full Linking Scheme Graph (`G_full`, Section 6.1, `main.tex:672`)**. -/
def fullGraph : LinkingSchemeGraph LinVertex where
  dag := fullDAG
  sinkEmbed := LinVertex.sink
  sinkEmbed_inj := fun _ _ _ _ h => LinVertex.sink.inj h
  sinkEmbed_isSink := fun n _ => linExtension_sink_isSink _ _ n
  digestVertex := LinVertex.node
  certificateVertices := fun _ len_t => {LinVertex.node len_t}
  digestVertex_tight := fun n hn => linExtension_tightCommitment _ _ hn
  certificateVertices_path := fun {len_s len_t} hs hlt => by
    refine ⟨.node len_t, [.node len_t], ⟨List.IsChain.singleton _, rfl, rfl⟩, ?_, ?_⟩
    · intro x; simp
    · intro x hx
      have hx' : x = .node len_t := by simpa using hx
      subst hx'
      exact linExtension_node_not_isSink _ _ (by omega)
  digestVertex_mem_outNbhd := fun {len_s len_t} hs hlt => by
    rw [fullDAG.mem_outNbhdFinset]
    refine ⟨by simp; omega, .node len_t, by simp, ?_⟩
    change LinVertex.node len_s ∈ linExtensionOut (fun n => Finset.Ico 1 n) (.node len_t)
    have h0 : len_t ≠ 0 := by omega
    have h1 : len_t ≠ 1 := by omega
    simp only [linExtensionOut, h0, ↓reduceIte, h1, Finset.mem_union, Finset.mem_image,
      Finset.mem_Ico]
    exact Or.inr ⟨len_s, ⟨hs, hlt⟩, rfl⟩

/-- Exact out-degree of `node n` in `fullGraph` is `n` (`1 ≤ n`, Table 1
"Edges Worst Case: O(n)"). -/
theorem full_outDegree {n : ℕ} (hn : 1 ≤ n) :
    (fullGraph.dag.outFinset (.node n)).card = n := by
  change (linExtensionOut (fun m => Finset.Ico 1 m) (.node n)).card = n
  by_cases h1 : n = 1
  · subst h1; rw [linExtensionOut_one]; simp
  · rw [linExtensionOut_of_two_le _ (by omega)]
    have heq : ({LinVertex.sink n, LinVertex.node (n - 1)} ∪
        (Finset.Ico 1 n).image LinVertex.node : Finset LinVertex) =
        insert (.sink n) ((Finset.Ico 1 n).image LinVertex.node) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_Ico]
      constructor
      · rintro ((rfl | rfl) | ⟨m, hm, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨n - 1, ⟨by omega, by omega⟩, rfl⟩
        · exact Or.inr ⟨m, hm, rfl⟩
      · rintro (rfl | ⟨m, hm, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨m, hm, rfl⟩
    rw [heq, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h => LinVertex.node.inj h), Nat.card_Ico]
    omega

/-- Exact quadratic edge count of `[G_full]_n`: `n * (n + 1) / 2` (`main.tex:672`, Table 1). -/
theorem full_edges_card (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (fullGraph.dag.outFinset (.node m)).card = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih, full_outDegree (by omega)]
    have hmul : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    have hmul2 : 2 * ((k + 1) * (k + 1 + 1) / 2) = (k + 1) * (k + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
    have hring : 2 * (k + 1) + k * (k + 1) = (k + 1) * (k + 1 + 1) := by ring
    linarith

/-- Digest pool `{p_1, ..., p_n}` of size `n` for `fullGraph` (Table 1). -/
theorem full_digestPool_valid :
    IsDigestPool fullGraph.toTPAG (fun n => (Finset.Icc 1 n).image LinVertex.node) := by
  intro n hn
  have hdet_succ : LabelDetermines fullDAG.graph
      (((Finset.Icc 1 n).image LinVertex.node : Set LinVertex) ∪ {LinVertex.sink (n + 1)})
      (.node (n + 1)) := by
    refine labelDetermines_of_outStep (linExtension_node_not_isSink _ _ (by omega)) fun w hw => ?_
    change w ∈ linExtensionOut (fun m => Finset.Ico 1 m) (.node (n + 1)) at hw
    rw [linExtensionOut_of_two_le _ (by omega), Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image] at hw
    rcases hw with (rfl | rfl) | ⟨m, hm, rfl⟩
    · exact labelDetermines_of_mem (Or.inr rfl)
    · apply labelDetermines_of_mem
      exact Or.inl
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, rfl⟩))
    · obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
      apply labelDetermines_of_mem
      exact Or.inl
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, by omega⟩, rfl⟩))
  refine ⟨?_, ?_⟩
  · rw [LinkingSchemeGraph.toTPAG_dag, LinkingSchemeGraph.toTPAG_sinkEmbed,
      LinkingSchemeGraph.toTPAG_digestVertex]
    simpa [fullGraph] using hdet_succ
  · intro x hx
    simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc] at hx
    obtain ⟨m, ⟨hm1, hm2⟩, rfl⟩ := hx
    by_cases hm : m = n + 1
    · subst hm
      rw [LinkingSchemeGraph.toTPAG_dag, LinkingSchemeGraph.toTPAG_sinkEmbed]
      simpa [fullGraph] using hdet_succ
    · apply labelDetermines_of_mem
      left
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, by omega⟩, rfl⟩)

/-! ## Section 6.2: Skip List / CHAINIAC Scheme (`G_skip`, `main.tex:674–688`) -/

/-- Power-of-two skip targets for `p_n`: `{n - 2^j : 2^j < n ∧ 2^j ∣ n}` (CHAINIAC deterministic
binary skip list, Section 6.2, `main.tex:676, 685`). -/
@[expose] def skipExtraOut (n : ℕ) : Finset ℕ :=
  ((Finset.range (n + 1)).filter fun j => 2 ^ j < n ∧ 2 ^ j ∣ n).image fun j => n - 2 ^ j

/-- Every skip target `m ∈ skipExtraOut n` satisfies `1 ≤ m < n`. -/
theorem skipExtraOut_valid (n : ℕ) (_hn : 1 ≤ n) (m : ℕ) (hm : m ∈ skipExtraOut n) :
    1 ≤ m ∧ m < n := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
  have ⟨_, hlt, _⟩ := Finset.mem_filter.mp hj
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  omega

/-- Underlying DAG `G_skip` of the CHAINIAC power-of-two skip list scheme. -/
@[expose] def skipDAG : FiniteOutDAG LinVertex :=
  mkLinExtensionDAG skipExtraOut skipExtraOut_valid

/-- Greedy largest power-of-two step from `m` toward `len_s` (`len_s < m`): subtracts the largest
`2^j` dividing `m` with `2^j ≤ m - len_s`. -/
def skipGreedyNext (len_s m : ℕ) : ℕ :=
  let S := (Finset.range (m + 1)).filter fun j => 2 ^ j ≤ m - len_s ∧ 2 ^ j ∣ m
  if hne : S.Nonempty then m - 2 ^ (S.max' hne) else m - 1

private theorem skipGreedyNext_spec {len_s m : ℕ} (hs : 1 ≤ len_s) (hlt : len_s < m) :
    len_s ≤ skipGreedyNext len_s m ∧ skipGreedyNext len_s m < m ∧
      skipDAG.graph.Adj (.node m) (.node (skipGreedyNext len_s m)) := by
  let S := (Finset.range (m + 1)).filter fun j => 2 ^ j ≤ m - len_s ∧ 2 ^ j ∣ m
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, pow_zero, one_dvd, and_true]
    omega
  have hne : S.Nonempty := ⟨0, h0S⟩
  have hmax_mem : S.max' hne ∈ S := Finset.max'_mem S hne
  have ⟨hrange, hle_diff, hdvd⟩ := Finset.mem_filter.mp hmax_mem
  have hpos : 0 < 2 ^ S.max' hne := Nat.two_pow_pos _
  have hval : skipGreedyNext len_s m = m - 2 ^ S.max' hne := by
    simp [skipGreedyNext, S, hne]
  rw [hval]
  refine ⟨by omega, by omega, ?_⟩
  change LinVertex.node (m - 2 ^ S.max' hne) ∈ linExtensionOut skipExtraOut (.node m)
  rw [linExtensionOut_of_two_le skipExtraOut (by omega), Finset.mem_union, Finset.mem_image]
  right
  refine ⟨m - 2 ^ S.max' hne, ?_, rfl⟩
  refine Finset.mem_image.mpr ⟨S.max' hne, Finset.mem_filter.mpr ⟨hrange, by omega, hdvd⟩, rfl⟩

/-- Greedy certificate path from `len_t` stopping immediately before `len_s`
(`1 ≤ len_s < len_t`). -/
def skipPathList (len_s len_t : ℕ) : List ℕ :=
  if _h : 1 ≤ len_s ∧ len_s < len_t then
    let next := skipGreedyNext len_s len_t
    if next = len_s then
      [len_t]
    else
      len_t :: skipPathList len_s next
  else
    []
termination_by len_t
decreasing_by
  exact (skipGreedyNext_spec _h.1 _h.2).2.1

private theorem skipPathList_props {len_s len_t : ℕ} (hs : 1 ≤ len_s) (hlt : len_s < len_t) :
    (skipPathList len_s len_t).head? = some len_t ∧
    (∀ m ∈ skipPathList len_s len_t, len_s < m ∧ m ≤ len_t) ∧
    ((skipPathList len_s len_t).map LinVertex.node).IsChain skipDAG.graph.Adj ∧
    ∃ last ∈ skipPathList len_s len_t, skipDAG.graph.Adj (.node last) (.node len_s) := by
  induction len_t using Nat.strongRecOn with
  | ind t ih =>
    rw [skipPathList]
    simp only [hs, hlt, and_self, ↓reduceDIte]
    have ⟨hge, hlt_next, hadj⟩ := skipGreedyNext_spec hs hlt
    split_ifs with hEq
    · refine ⟨rfl, ?_, List.IsChain.singleton _, t, by simp, hEq ▸ hadj⟩
      intro m hm
      simp only [List.mem_singleton] at hm
      subst hm; exact ⟨hlt, le_rfl⟩
    · have hlt' : len_s < skipGreedyNext len_s t := Nat.lt_of_le_of_ne hge (Ne.symm hEq)
      obtain ⟨hhead, hmem, hchain, last, hlast_mem, hlast_adj⟩ :=
        ih (skipGreedyNext len_s t) hlt_next hlt'
      refine ⟨rfl, ?_, ?_, last, List.mem_cons_of_mem _ hlast_mem, hlast_adj⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hlt, le_rfl⟩
        · have := hmem m hm
          omega
      · cases hpl : skipPathList len_s (skipGreedyNext len_s t) with
        | nil => simp [hpl] at hhead
        | cons b bs =>
          rw [hpl] at hhead hchain
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          exact List.IsChain.cons_cons hadj hchain

/-- **Skip List / CHAINIAC Linking Scheme Graph (`G_skip`, Section 6.2, `main.tex:674–686`)**. -/
def skipGraph : LinkingSchemeGraph LinVertex where
  dag := skipDAG
  sinkEmbed := LinVertex.sink
  sinkEmbed_inj := fun _ _ _ _ h => LinVertex.sink.inj h
  sinkEmbed_isSink := fun n _ => linExtension_sink_isSink _ _ n
  digestVertex := LinVertex.node
  certificateVertices := fun len_s len_t =>
    ((skipPathList len_s len_t).map LinVertex.node).toFinset
  digestVertex_tight := fun n hn => linExtension_tightCommitment _ _ hn
  certificateVertices_path := fun {len_s len_t} hs hlt => by
    obtain ⟨hhead, hmem, hchain, _⟩ := skipPathList_props hs hlt
    exact linExtension_isSinglePath_of_chain _ _ (fun m hm => by have := hmem m hm; omega)
      hhead hchain
  digestVertex_mem_outNbhd := fun {len_s len_t} hs hlt => by
    obtain ⟨_, hmem, _, last, hlast_mem, hlast_adj⟩ := skipPathList_props hs hlt
    rw [skipDAG.mem_outNbhdFinset]
    refine ⟨?_, .node last, ?_, hlast_adj⟩
    · simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
      intro m hm heq
      have := hmem m hm
      have := LinVertex.node.inj heq
      omega
    · simp only [List.mem_toFinset, List.mem_map]
      exact ⟨last, hlast_mem, rfl⟩

private theorem two_pow_eq_two_mul_pred {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k = 2 * 2 ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ m => simp [pow_succ']

private theorem sum_Icc_pred (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (i - 1) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    cases r with
    | zero => simp
    | succ q =>
      simp only [Nat.add_sub_cancel]
      have h1 : 2 * ((q + 1) * q / 2) = (q + 1) * q := by
        rw [mul_comm (q + 1) q]
        exact Nat.mul_div_cancel' (Nat.even_mul_succ_self q).two_dvd
      have h2 : 2 * ((q + 1 + 1) * (q + 1) / 2) = (q + 1 + 1) * (q + 1) := by
        rw [mul_comm (q + 1 + 1) (q + 1)]
        exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (q + 1)).two_dvd
      have hring : 2 * (q + 1) + (q + 1) * q = (q + 1 + 1) * (q + 1) := by ring
      linarith

private theorem skipGreedyNext_pow_two {k : ℕ} (hk : 1 ≤ k) :
    skipGreedyNext 1 (2 ^ k) = 2 ^ (k - 1) := by
  let m := 2 ^ k
  let S := (Finset.range (m + 1)).filter fun j => 2 ^ j ≤ m - 1 ∧ 2 ^ j ∣ m
  have hmem : k - 1 ∈ S := by
    simp only [S, m, Finset.mem_filter, Finset.mem_range]
    have hpow_lt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    have hk_lt : k - 1 < 2 ^ k := lt_trans (by omega) Nat.lt_two_pow_self
    exact ⟨by omega, by omega, Nat.pow_dvd_pow 2 (by omega)⟩
  have hne : S.Nonempty := ⟨k - 1, hmem⟩
  have hmax_eq : S.max' hne = k - 1 := by
    apply le_antisymm
    · apply Finset.max'_le
      intro j hj
      have ⟨_, hle, _⟩ := Finset.mem_filter.mp hj
      by_contra hgt
      have hge : k ≤ j := by omega
      have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hge
      omega
    · exact Finset.le_max' S (k - 1) hmem
  have hsub : 2 ^ k - 2 ^ (k - 1) = 2 ^ (k - 1) := by
    have h2 := two_pow_eq_two_mul_pred hk
    omega
  simp only [skipGreedyNext, S, m, hne, ↓reduceDIte, hmax_eq]
  exact hsub

private theorem skipPathList_pow_two (k : ℕ) (hk : 1 ≤ k) :
    (skipPathList 1 (2 ^ k)).toFinset = (Finset.Icc 1 k).image (fun i => 2 ^ i) := by
  induction k with
  | zero => omega
  | succ r ih =>
    by_cases hr : r = 0
    · subst hr
      have h1 : skipPathList 1 2 = [2] := by
        rw [skipPathList]
        have hg : skipGreedyNext 1 2 = 1 := by
          simpa using skipGreedyNext_pow_two (k := 1) le_rfl
        simp [hg]
      simp [h1]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
      have hlt : 1 < 2 ^ (r + 1) := by
        have : 2 ^ 1 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hg : skipGreedyNext 1 (2 ^ (r + 1)) = 2 ^ r := by
        simpa using skipGreedyNext_pow_two (k := r + 1) (by omega)
      have hne1 : 2 ^ r ≠ 1 := by
        have : 2 ≤ 2 ^ r := by
          calc 2 = 2 ^ 1 := by ring
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
        omega
      have hunf : skipPathList 1 (2 ^ (r + 1)) = 2 ^ (r + 1) :: skipPathList 1 (2 ^ r) := by
        rw [skipPathList]
        simp only [le_rfl, hlt, and_self, ↓reduceDIte, hg, hne1, ↓reduceIte]
      rw [hunf, List.toFinset_cons, ih hr1]
      ext x
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
        · exact ⟨r + 1, ⟨by omega, le_rfl⟩, rfl⟩
        · exact ⟨i, ⟨hi1, by omega⟩, rfl⟩
      · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
        by_cases hi : i = r + 1
        · exact Or.inl (by rw [hi])
        · exact Or.inr ⟨i, ⟨hi1, by omega⟩, rfl⟩

/-- **Exact quadratic-in-log certificate size for CHAINIAC (`main.tex:685`, Table 1)**:
For `len_s = 1` and `len_t = 2^k` (`k ≥ 1`), the prefix certificate
`N⁺(certificate_vertices(1, 2^k))` has exact cardinality `k * (k + 1) / 2 + 1 = Θ((log n)²)`. -/
theorem skip_cert_pow_two_card {k : ℕ} (hk : 1 ≤ k) :
    (skipGraph.dag.outNbhdFinset (skipGraph.certificateVertices 1 (2 ^ k))).card =
      k * (k + 1) / 2 + 1 := by
  set P := skipGraph.certificateVertices 1 (2 ^ k)
  have hP : P = (Finset.Icc 1 k).image (fun i => LinVertex.node (2 ^ i)) := by
    ext v
    change v ∈ ((skipPathList 1 (2 ^ k)).map LinVertex.node).toFinset ↔ _
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨m, hm, rfl⟩
      have hm' : m ∈ (skipPathList 1 (2 ^ k)).toFinset := List.mem_toFinset.mpr hm
      rw [skipPathList_pow_two k hk] at hm'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm'
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hm' : 2 ^ i ∈ (skipPathList 1 (2 ^ k)).toFinset := by
        rw [skipPathList_pow_two k hk]
        exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
      exact ⟨2 ^ i, List.mem_toFinset.mp hm', rfl⟩
  -- Partition `outNbhdFinset P` into three disjoint pieces:
  -- (1) sinks `{sink (2^i) : 1 ≤ i ≤ k}` (size `k`)
  -- (2) `{node 1}` (size `1`)
  -- (3) non-power-of-two skip targets `{node (2^i - 2^j) : 1 ≤ i ≤ k, 0 ≤ j < i - 1}`
  --     (size `∑_{i=1}^k (i - 1) = k*(k-1)/2`).
  let S_sinks : Finset LinVertex := (Finset.Icc 1 k).image (fun i => LinVertex.sink (2 ^ i))
  let S_mid : Finset LinVertex :=
    (Finset.Icc 1 k).biUnion fun i =>
      (Finset.range (i - 1)).image fun j => LinVertex.node (2 ^ i - 2 ^ j)
  have hEq : skipGraph.dag.outNbhdFinset P = insert (.node 1) (S_sinks ∪ S_mid) := by
    ext v
    change v ∈ skipDAG.outNbhdFinset P ↔ _
    rw [skipDAG.mem_outNbhdFinset, hP, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨hvnot, u, hu, huv⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      change v ∈ linExtensionOut skipExtraOut (.node (2 ^ i)) at huv
      have h2i_ge2 : 2 ≤ 2 ^ i := by
        calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi1
      have h0 : 2 ^ i ≠ 0 := by omega
      have h1 : 2 ^ i ≠ 1 := by omega
      simp only [linExtensionOut, h0, ↓reduceIte, h1, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image] at huv
      rcases huv with (rfl | rfl) | ⟨m, hm, rfl⟩
      · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      · by_cases hi_eq1 : i = 1
        · subst hi_eq1; exact Or.inl rfl
        · right; right
          refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨0, ?_, by simp⟩⟩
          exact Finset.mem_range.mpr (by omega)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        have ⟨_, hjlt, _⟩ := Finset.mem_filter.mp hj
        have hji : j < i := by
          by_contra hge
          have : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        by_cases hjlast : j = i - 1
        · subst hjlast
          have hsub : 2 ^ i - 2 ^ (i - 1) = 2 ^ (i - 1) := by
            have h2 := two_pow_eq_two_mul_pred hi1
            omega
          rw [hsub] at hvnot ⊢
          by_cases hi_eq1 : i = 1
          · subst hi_eq1; exact Or.inl rfl
          · exfalso
            apply hvnot
            exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
        · right; right
          exact Finset.mem_biUnion.mpr
            ⟨i, hi, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩⟩
    · rintro (rfl | hSS)
      · refine ⟨?_, .node (2 ^ 1), Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, rfl⟩,
          linExtension_adj_pred _ _ le_rfl⟩
        simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
        intro i hi heq
        have hpow : 2 ^ i = 1 := LinVertex.node.inj heq
        have : 2 ≤ 2 ^ i := by
          calc 2 = 2 ^ 1 := by ring
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi.1
        omega
      · rcases hSS with hsink | hmid
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hsink
          obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
          refine ⟨?_, .node (2 ^ i), Finset.mem_image.mpr ⟨i, hi, rfl⟩,
            linExtension_adj_sink _ _ (Nat.one_le_two_pow)⟩
          simp
        · obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.mp hmid
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hji
          obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
          have hjlt : j < i - 1 := Finset.mem_range.mp hj
          have hlow : 2 ^ (i - 1) < 2 ^ i - 2 ^ j := by
            have hpow_j : 2 ^ j < 2 ^ (i - 1) := Nat.pow_lt_pow_right (by decide) hjlt
            have h2i := two_pow_eq_two_mul_pred hi1
            omega
          have hhigh : 2 ^ i - 2 ^ j < 2 ^ i := by
            have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
            have hpow_j : 2 ^ j < 2 ^ i := Nat.pow_lt_pow_right (by decide) (by omega)
            omega
          refine ⟨?_, .node (2 ^ i), Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
          · simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
            intro r _ heq
            have hr : 2 ^ r = 2 ^ i - 2 ^ j := LinVertex.node.inj heq
            by_cases hri : r ≤ i - 1
            · have : 2 ^ r ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by decide) hri
              omega
            · have : 2 ^ i ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
              omega
          · change LinVertex.node (2 ^ i - 2 ^ j) ∈ linExtensionOut skipExtraOut (.node (2 ^ i))
            have h2i_ge2 : 2 ≤ 2 ^ i := by
              calc 2 = 2 ^ 1 := by ring
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi1
            rw [linExtensionOut_of_two_le skipExtraOut h2i_ge2, Finset.mem_union, Finset.mem_image]
            right
            refine ⟨2 ^ i - 2 ^ j, Finset.mem_image.mpr ⟨j, ?_, rfl⟩, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, Nat.pow_dvd_pow 2 (by omega)⟩
            · have hi_lt : i < 2 ^ i := Nat.lt_two_pow_self
              omega
            · exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [hEq]
  have hnot1 : LinVertex.node 1 ∉ S_sinks ∪ S_mid := by
    simp only [Finset.mem_union, S_sinks, S_mid, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_range, not_or, not_exists, not_and]
    constructor
    · intro _ _ h; cases h
    · intro i hi j hj heq
      have hval : 2 ^ i - 2 ^ j = 1 := LinVertex.node.inj heq
      have hi2 : 2 ≤ i := by omega
      have hpow_j : 2 ^ j < 2 ^ (i - 1) := Nat.pow_lt_pow_right (by decide) hj
      have hpow_half : 2 ≤ 2 ^ (i - 1) := by
        calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2i := two_pow_eq_two_mul_pred (by omega : 1 ≤ i)
      omega
  have hdisj_sm : Disjoint S_sinks S_mid := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨_, _, hji⟩ := Finset.mem_biUnion.mp hx2
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hji
    cases h
  have hcard_sinks : S_sinks.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h =>
      Nat.pow_right_injective (by decide) (LinVertex.sink.inj h)), Nat.card_Icc]
    omega
  have hdisj_mid : (Finset.Icc 1 k : Set ℕ).PairwiseDisjoint (fun i =>
      (Finset.range (i - 1)).image fun j => LinVertex.node (2 ^ i - 2 ^ j)) := by
    intro i₁ hi₁ i₂ hi₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hx2
    have hval : 2 ^ i₂ - 2 ^ j₂ = 2 ^ i₁ - 2 ^ j₁ := LinVertex.node.inj heq
    have hj₁' : j₁ < i₁ - 1 := Finset.mem_range.mp hj₁
    have hj₂' : j₂ < i₂ - 1 := Finset.mem_range.mp hj₂
    have hbounds : ∀ a b, b < a - 1 → 2 ^ (a - 1) < 2 ^ a - 2 ^ b ∧ 2 ^ a - 2 ^ b < 2 ^ a := by
      intro a b hab
      have h1 : 2 ^ b < 2 ^ (a - 1) := Nat.pow_lt_pow_right (by decide) hab
      have h2 := two_pow_eq_two_mul_pred (by omega : 1 ≤ a)
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      omega
    obtain ⟨hl1, hh1⟩ := hbounds i₁ j₁ hj₁'
    obtain ⟨hl2, hh2⟩ := hbounds i₂ j₂ hj₂'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ i₁ ≤ 2 ^ (i₂ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have : 2 ^ i₂ ≤ 2 ^ (i₁ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hcard_mid : S_mid.card = ∑ i ∈ Finset.Icc 1 k, (i - 1) := by
    rw [Finset.card_biUnion hdisj_mid]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injOn]
    · simp
    · intro j₁ hj₁ j₂ hj₂ heq
      have hval : 2 ^ i - 2 ^ j₁ = 2 ^ i - 2 ^ j₂ := LinVertex.node.inj heq
      have hj₁' : j₁ < i - 1 := Finset.mem_range.mp hj₁
      have hj₂' : j₂ < i - 1 := Finset.mem_range.mp hj₂
      have hle1 : 2 ^ j₁ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hle2 : 2 ^ j₂ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 2 ^ j₁ = 2 ^ j₂ := by omega
      exact Nat.pow_right_injective (by decide) hpow
  rw [Finset.card_insert_of_notMem hnot1, Finset.card_union_of_disjoint hdisj_sm,
    hcard_sinks, hcard_mid, sum_Icc_pred]
  have h1 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [mul_comm (m + 1) m]
      exact Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have hmul_eq : k * (k + 1) = 2 * k + k * (k - 1) := by
    cases k with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; ring
  linarith

/-- Worst-case out-degree of `skipGraph` is at most `Nat.log 2 n + 2` (`O(log n)`, Table 1). -/
theorem skip_outDegree_le {n : ℕ} (hn : 1 ≤ n) :
    (skipGraph.dag.outFinset (.node n)).card ≤ Nat.log 2 n + 2 := by
  change (linExtensionOut skipExtraOut (.node n)).card ≤ Nat.log 2 n + 2
  by_cases h1 : n = 1
  · subst h1; rw [linExtensionOut_one]; simp
  · rw [linExtensionOut_of_two_le skipExtraOut (by omega)]
    have hsub : ({LinVertex.sink n, LinVertex.node (n - 1)} ∪
        (skipExtraOut n).image LinVertex.node : Finset LinVertex) ⊆
        {LinVertex.sink n, LinVertex.node (n - 1)} ∪
          ((Finset.Icc 1 (Nat.log 2 n)).image fun j => LinVertex.node (n - 2 ^ j)) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image] at hx ⊢
      rcases hx with (rfl | rfl) | ⟨m, hm, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        have ⟨_, hlt, _⟩ := Finset.mem_filter.mp hj
        by_cases hj0 : j = 0
        · subst hj0; simp
        · right
          refine ⟨j, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, rfl⟩
          exact Nat.le_log_of_pow_le (by decide) (le_of_lt hlt)
    calc
      ({LinVertex.sink n, LinVertex.node (n - 1)} ∪
          (skipExtraOut n).image LinVertex.node : Finset LinVertex).card
          ≤ ({LinVertex.sink n, LinVertex.node (n - 1)} ∪
              ((Finset.Icc 1 (Nat.log 2 n)).image fun j => LinVertex.node (n - 2 ^ j))).card :=
            Finset.card_le_card hsub
      _ ≤ ({LinVertex.sink n, LinVertex.node (n - 1)} : Finset LinVertex).card +
            ((Finset.Icc 1 (Nat.log 2 n)).image fun j => LinVertex.node (n - 2 ^ j)).card :=
            Finset.card_union_le _ _
      _ ≤ 2 + (Finset.Icc 1 (Nat.log 2 n)).card := by
            gcongr
            · exact Finset.card_le_two
            · exact Finset.card_image_le
      _ = Nat.log 2 n + 2 := by rw [Nat.card_Icc]; omega

private theorem sum_div_two_pow_le (k n : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (n / 2 ^ j) ≤ n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert 1 ((Finset.Icc 1 k).image (· + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hx : x = 1
        · exact Or.inl hx
        · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨y, ⟨hy1, hy2⟩, rfl⟩) <;> omega
    rw [hIcc, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    have hshift : ∑ y ∈ Finset.Icc 1 k, (n / 2 ^ (y + 1)) =
        ∑ y ∈ Finset.Icc 1 k, ((n / 2) / 2 ^ y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hshift, pow_one]
    have hih := ih (n / 2)
    omega

/-- Amortized linear edge bound for `skipGraph`: `[G_skip]_n` has at most `3 * n` edges
(`O(n)`, Table 1 "Edges Amortized: O(n)"). -/
theorem skip_edges_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (skipGraph.dag.outFinset (.node m)).card ≤ 3 * n := by
  have hdeg : ∀ m ∈ Finset.Icc 1 n,
      (skipGraph.dag.outFinset (.node m)).card ≤
        2 + ((Finset.Icc 1 n).filter fun j => 2 ^ j < m ∧ 2 ^ j ∣ m).card := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    change (linExtensionOut skipExtraOut (.node m)).card ≤ _
    by_cases h1 : m = 1
    · subst h1; rw [linExtensionOut_one]; simp
    · rw [linExtensionOut_of_two_le skipExtraOut (by omega)]
      have hsub : ({LinVertex.sink m, LinVertex.node (m - 1)} ∪
            (skipExtraOut m).image LinVertex.node : Finset LinVertex) ⊆
          {LinVertex.sink m, LinVertex.node (m - 1)} ∪
            (((Finset.Icc 1 n).filter fun j => 2 ^ j < m ∧ 2 ^ j ∣ m).image
              fun j => LinVertex.node (m - 2 ^ j)) := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image] at hx ⊢
        rcases hx with (rfl | rfl) | ⟨t, ht, rfl⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
          have ⟨_, hlt, hdvd⟩ := Finset.mem_filter.mp hj
          by_cases hj0 : j = 0
          · subst hj0; simp
          · right
            refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hlt, hdvd⟩, rfl⟩
            have : j < 2 ^ j := Nat.lt_two_pow_self
            omega
      calc
        ({LinVertex.sink m, LinVertex.node (m - 1)} ∪
              (skipExtraOut m).image LinVertex.node : Finset LinVertex).card
            ≤ ({LinVertex.sink m, LinVertex.node (m - 1)} ∪
                (((Finset.Icc 1 n).filter fun j => 2 ^ j < m ∧ 2 ^ j ∣ m).image
                  fun j => LinVertex.node (m - 2 ^ j))).card :=
              Finset.card_le_card hsub
        _ ≤ ({LinVertex.sink m, LinVertex.node (m - 1)} : Finset LinVertex).card +
              (((Finset.Icc 1 n).filter fun j => 2 ^ j < m ∧ 2 ^ j ∣ m).image
                fun j => LinVertex.node (m - 2 ^ j)).card :=
              Finset.card_union_le _ _
        _ ≤ 2 + ((Finset.Icc 1 n).filter fun j => 2 ^ j < m ∧ 2 ^ j ∣ m).card := by
              gcongr
              · exact Finset.card_le_two
              · exact Finset.card_image_le
  calc
    ∑ m ∈ Finset.Icc 1 n, (skipGraph.dag.outFinset (.node m)).card
        ≤ ∑ m ∈ Finset.Icc 1 n,
            (2 + ((Finset.Icc 1 n).filter fun j => 2 ^ j < m ∧ 2 ^ j ∣ m).card) :=
          Finset.sum_le_sum hdeg
    _ = 2 * n + ∑ m ∈ Finset.Icc 1 n,
            ∑ j ∈ Finset.Icc 1 n, (if 2 ^ j < m ∧ 2 ^ j ∣ m then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
          have h2n : (n + 1 - 1) • 2 = 2 * n := by simp [mul_comm]
          rw [h2n]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.card_filter]
    _ = 2 * n + ∑ j ∈ Finset.Icc 1 n,
            ((Finset.Icc 1 n).filter fun m => 2 ^ j < m ∧ 2 ^ j ∣ m).card := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.card_filter]
    _ ≤ 2 * n + ∑ j ∈ Finset.Icc 1 n, (n / 2 ^ j) := by
          gcongr with j _
          have hsub : ((Finset.Icc 1 n).filter fun m => 2 ^ j < m ∧ 2 ^ j ∣ m) ⊆
              (Finset.Icc 1 (n / 2 ^ j)).image (fun q => q * 2 ^ j) := by
            intro m hm
            have ⟨hmI, _, hdvd⟩ := Finset.mem_filter.mp hm
            obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hmI
            obtain ⟨q, rfl⟩ := hdvd
            refine Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, mul_comm q (2 ^ j)⟩
            · by_contra hq0
              have : q = 0 := by omega
              subst this; simp at hm1
            · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr (by rw [mul_comm]; exact hm2)
          calc
            ((Finset.Icc 1 n).filter fun m => 2 ^ j < m ∧ 2 ^ j ∣ m).card
                ≤ ((Finset.Icc 1 (n / 2 ^ j)).image (fun q => q * 2 ^ j)).card :=
                  Finset.card_le_card hsub
            _ ≤ (Finset.Icc 1 (n / 2 ^ j)).card := Finset.card_image_le
            _ = n / 2 ^ j := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
    _ ≤ 2 * n + n := by
          gcongr
          exact sum_div_two_pow_le n n
    _ = 3 * n := by omega

/-- **Formalization Note Counterexample (Section 6.2, `main.tex:676`)**:
If skip edges `(p_m, p_{m - d})` are added for *all* proper divisors `d ∣ m` (rather than only
powers of two), then the number of skip edges in `[G]_{2^t}` is at least `(t - 2) · 2^(t - 1) + 1`,
growing as `Ω(n log n)` and contradicting amortized `O(n)` edges in Table 1. -/
theorem skip_all_divisors_superlinear (t : ℕ) (ht : 2 ≤ t) :
    (t - 2) * 2 ^ (t - 1) + 1 ≤
      ∑ m ∈ Finset.Icc 1 (2 ^ t), ((Finset.Ico 1 m).filter fun d => d ∣ m).card := by
  -- Swap sums: ∑_{m=1}^{2^t} #{1 ≤ d < m : d ∣ m} = ∑_{d=1}^{2^t} #{d < m ≤ 2^t : d ∣ m}.
  have hswap : ∑ m ∈ Finset.Icc 1 (2 ^ t), ((Finset.Ico 1 m).filter fun d => d ∣ m).card =
      ∑ d ∈ Finset.Icc 1 (2 ^ t),
        ((Finset.Icc 1 (2 ^ t)).filter fun m => d < m ∧ d ∣ m).card := by
    have h1 : ∀ m ∈ Finset.Icc 1 (2 ^ t),
        ((Finset.Ico 1 m).filter fun d => d ∣ m).card =
          ∑ d ∈ Finset.Icc 1 (2 ^ t), if d < m ∧ d ∣ m then 1 else 0 := by
      intro m hm
      rw [← Finset.card_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
      have hm2 := (Finset.mem_Icc.mp hm).2
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_filter]
  rw [hswap]
  -- Each `d ∈ [1, 2^t]` has `⌊2^t / d⌋ - 1` proper multiples `m ≤ 2^t`.
  have hmult : ∀ d ∈ Finset.Icc 1 (2 ^ t),
      2 ^ t / d - 1 ≤ ((Finset.Icc 1 (2 ^ t)).filter fun m => d < m ∧ d ∣ m).card := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
    have hsub : (Finset.Icc 2 (2 ^ t / d)).image (fun q => q * d) ⊆
        ((Finset.Icc 1 (2 ^ t)).filter fun m => d < m ∧ d ∣ m) := by
      intro m hm
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, dvd_mul_left d q⟩
      · nlinarith
      · exact (Nat.le_div_iff_mul_le (by omega)).mp hq2
      · nlinarith
    calc
      2 ^ t / d - 1 = (Finset.Icc 2 (2 ^ t / d)).card := by rw [Nat.card_Icc]; omega
      _ = ((Finset.Icc 2 (2 ^ t / d)).image (fun q => q * d)).card :=
          (Finset.card_image_of_injective _
            (fun a b h => Nat.eq_of_mul_eq_mul_right (by omega) h)).symm
      _ ≤ ((Finset.Icc 1 (2 ^ t)).filter fun m => d < m ∧ d ∣ m).card := Finset.card_le_card hsub
  -- Restrict `d` to disjoint dyadic blocks `Ioc (2^(r-1)) (2^r)` for `r = 1 .. t - 1`.
  have hblocks : (Finset.Icc 1 (t - 1)).biUnion (fun r => Finset.Ioc (2 ^ (r - 1)) (2 ^ r)) ⊆
      Finset.Icc 1 (2 ^ t) := by
    intro d hd
    obtain ⟨r, hr, hdr⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    obtain ⟨hd1, hd2⟩ := Finset.mem_Ioc.mp hdr
    have hpow : 2 ^ r ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    exact Finset.mem_Icc.mpr ⟨by have := Nat.one_le_two_pow (n := r - 1); omega, le_trans hd2 hpow⟩
  have hdisj : (Finset.Icc 1 (t - 1) : Set ℕ).PairwiseDisjoint
      (fun r => Finset.Ioc (2 ^ (r - 1)) (2 ^ r)) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨a1, b1⟩ := Finset.mem_Ioc.mp hd1
    obtain ⟨a2, b2⟩ := Finset.mem_Ioc.mp hd2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ r₁ ≤ 2 ^ (r₂ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have : 2 ^ r₂ ≤ 2 ^ (r₁ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hblock_bound : ∀ r ∈ Finset.Icc 1 (t - 1),
      2 ^ (t - 1) - 2 ^ (r - 1) ≤
        ∑ d ∈ Finset.Ioc (2 ^ (r - 1)) (2 ^ r), (2 ^ t / d - 1) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    have hpt : ∀ d ∈ Finset.Ioc (2 ^ (r - 1)) (2 ^ r), 2 ^ (t - r) - 1 ≤ 2 ^ t / d - 1 := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_Ioc.mp hd
      have hdpos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd1
      have hdiv : 2 ^ (t - r) ≤ 2 ^ t / d := by
        rw [Nat.le_div_iff_mul_le hdpos]
        calc
          2 ^ (t - r) * d ≤ 2 ^ (t - r) * 2 ^ r := Nat.mul_le_mul_left _ hd2
          _ = 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      omega
    calc
      2 ^ (t - 1) - 2 ^ (r - 1)
          = 2 ^ (r - 1) * (2 ^ (t - r) - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add]
            congr 2; omega
      _ = (Finset.Ioc (2 ^ (r - 1)) (2 ^ r)).card * (2 ^ (t - r) - 1) := by
            rw [Nat.card_Ioc]
            have h2r := two_pow_eq_two_mul_pred hr1
            congr 1; omega
      _ = ∑ _d ∈ Finset.Ioc (2 ^ (r - 1)) (2 ^ r), (2 ^ (t - r) - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ d ∈ Finset.Ioc (2 ^ (r - 1)) (2 ^ r), (2 ^ t / d - 1) := Finset.sum_le_sum hpt
  have hsum_pow : ∑ r ∈ Finset.Icc 1 (t - 1), 2 ^ (r - 1) = 2 ^ (t - 1) - 1 := by
    have hsub : ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, 2 ^ (r - 1) = 2 ^ m - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel, pow_succ]
        have := Nat.one_le_two_pow (n := k)
        omega
    exact hsub (t - 1)
  have hsum_blocks : (t - 2) * 2 ^ (t - 1) + 1 ≤
      ∑ r ∈ Finset.Icc 1 (t - 1), (2 ^ (t - 1) - 2 ^ (r - 1)) := by
    have hle : ∀ r ∈ Finset.Icc 1 (t - 1), 2 ^ (r - 1) ≤ 2 ^ (t - 1) := fun r hr =>
      Nat.pow_le_pow_right (by decide) (by have := (Finset.mem_Icc.mp hr).2; omega)
    have hadd : (∑ r ∈ Finset.Icc 1 (t - 1), (2 ^ (t - 1) - 2 ^ (r - 1))) +
        (∑ r ∈ Finset.Icc 1 (t - 1), 2 ^ (r - 1)) =
        ∑ _r ∈ Finset.Icc 1 (t - 1), 2 ^ (t - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => Nat.sub_add_cancel (hle r hr)
    rw [hsum_pow, Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hadd
    have hpos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
    have hmul : (t - 1 + 1 - 1) * 2 ^ (t - 1) = (t - 2) * 2 ^ (t - 1) + 2 ^ (t - 1) := by
      have : t - 1 + 1 - 1 = (t - 2) + 1 := by omega
      rw [this, add_mul, one_mul]
    omega
  calc
    (t - 2) * 2 ^ (t - 1) + 1
        ≤ ∑ r ∈ Finset.Icc 1 (t - 1), (2 ^ (t - 1) - 2 ^ (r - 1)) := hsum_blocks
    _ ≤ ∑ r ∈ Finset.Icc 1 (t - 1),
          ∑ d ∈ Finset.Ioc (2 ^ (r - 1)) (2 ^ r), (2 ^ t / d - 1) :=
        Finset.sum_le_sum hblock_bound
    _ = ∑ d ∈ (Finset.Icc 1 (t - 1)).biUnion (fun r => Finset.Ioc (2 ^ (r - 1)) (2 ^ r)),
          (2 ^ t / d - 1) := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ d ∈ Finset.Icc 1 (2 ^ t), (2 ^ t / d - 1) :=
        Finset.sum_le_sum_of_subset hblocks
    _ ≤ ∑ d ∈ Finset.Icc 1 (2 ^ t),
          ((Finset.Icc 1 (2 ^ t)).filter fun m => d < m ∧ d ∣ m).card :=
        Finset.sum_le_sum hmult

end Papers.arxiv_2308_13836
