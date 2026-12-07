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

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Infix
public import TauCeti.Combinatorics.Digraph.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Authenticated Prefix Relations (`arXiv:2308.13836`)

This module formalizes the mathematical definitions of Aljoscha Meyer,
*SoK: Authenticated Prefix Relations -- A Unified Perspective On Relative Time-Stamping and
Append-Only Logs* (`arXiv:2308.13836`), covering Sections 3–5:

- Directed graphs (`Mathlib`'s `Digraph`), termination/acyclicity (`Cslib`'s `Relation.Terminating`
  and `Relation.Acyclic`), sinks (`Relation.Normal`), open out-neighborhoods, reachability,
  label-determination, first-hit boundary vertices, and (tight) commitments (Sections 3 and 5).
- Prefix Authentication Schemes (`PrefixAuthScheme`, Section 4, Definition 1).
- Merkle DAGs, deterministic sorted out-neighbor hashing (`merkleLabel`), partial reconstruction
  from boundary labels (`evalLabel`), and Subgraph Proofs (`SubgraphProof`, Section 5,
  Definition 2).
- Sequence graphs (Definition 3), Linking Scheme Graphs (Definition 4), Linking Schemes
  (Definition 5), Transitive Prefix Authentication Graphs (`TPAG`, Definition 6), and
  Transitive Prefix Authentication Schemes (`tpas`, Definition 7).
- Efficiency criteria (prefix subgraphs `[G]_n`, digest pools, certificate pools, Section 5.3)
  and secure timestamping identifiers (Section 5.4).
-/

public section

namespace Papers.arxiv_2308_13836

/-! ## Section 3: Preliminaries (Binary Representation and Directed Graphs) -/

/-- The finite set `bits(n)` of bit positions whose powers of two sum to `n` (Section 3,
`main.tex:413`). -/
def natBits (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => n.testBit k

/-- A vertex `v` is a sink of `G` if it has no outgoing edges (`Relation.Normal G.Adj v`,
Section 3, `main.tex:417`). -/
@[expose] def IsSink {V : Type*} (G : Digraph V) (v : V) : Prop :=
  Relation.Normal G.Adj v

/-- The set of sinks of a directed graph `G` (`sinks(G)`, Section 3, `main.tex:417`). -/
@[expose] def sinks {V : Type*} (G : Digraph V) : Set V :=
  {v | IsSink G v}

/-- The open out-neighborhood `N⁺_G(U)` of a vertex set `U` in `G` (Section 3, `main.tex:417`). -/
@[expose] def outNbhd {V : Type*} (G : Digraph V) (U : Set V) : Set V :=
  {w | w ∉ U ∧ ∃ u ∈ U, G.Adj u w}

/-- The set `reach_G(v)` of vertices reachable from `v` by a directed path in `G` (Section 3,
`main.tex:417`). -/
@[expose] def reach {V : Type*} (G : Digraph V) (v : V) : Set V :=
  {w | Relation.ReflTransGen G.Adj v w}

/-- The set `reach_G(U)` of vertices reachable from at least one vertex in `U` (Section 3,
`main.tex:417`). -/
@[expose] def reachSet {V : Type*} (G : Digraph V) (U : Set V) : Set V :=
  ⋃ u ∈ U, reach G u

/-- A finite directed path in `G` starting at `v` and ending at `w` is a nonempty chain of edges
with head `v` and last vertex `w`. -/
@[expose] def IsDirectedPath {V : Type*} (G : Digraph V) (v w : V) (π : List V) : Prop :=
  π.IsChain G.Adj ∧ π.head? = some v ∧ π.getLast? = some w

/-- A maximal finite directed path starting at `v` ends at a sink of `G`. -/
@[expose] def IsMaximalPathFrom {V : Type*} (G : Digraph V) (v : V) (π : List V) : Prop :=
  ∃ s, IsDirectedPath G v s π ∧ IsSink G s

/-- A vertex set `U` label-determines `v` if every maximal directed path starting at `v`
intersects `U` (Section 5, `main.tex:459`). -/
@[expose] def LabelDetermines {V : Type*} (G : Digraph V) (U : Set V) (v : V) : Prop :=
  ∀ π, IsMaximalPathFrom G v π → ∃ u ∈ π, u ∈ U

/-- A vertex set `U` label-determines a vertex set `X` if `U` label-determines every `x ∈ X`
(Section 5, `main.tex:459`). -/
@[expose] def LabelDeterminesSet {V : Type*} (G : Digraph V) (U X : Set V) : Prop :=
  ∀ x ∈ X, LabelDetermines G U x

/-- A vertex `u ∈ U` is a first-hit vertex of `U` from `v` if there is a directed path from `v`
to `u` whose vertices strictly preceding `u` lie outside `U`. -/
@[expose] def FirstHit {V : Type*} (G : Digraph V) (U : Set V) (v u : V) : Prop :=
  u ∈ U ∧ ∃ π, IsDirectedPath G v u π ∧ ∀ w ∈ π.dropLast, w ∉ U

/-- A boundary set `U` is irredundant for `v` if every vertex in `U` is a first-hit vertex from
`v`. -/
@[expose] def IrredundantCut {V : Type*} (G : Digraph V) (U : Set V) (v : V) : Prop :=
  ∀ u ∈ U, FirstHit G U v u

/-- A vertex set `U` is a commitment to `X` if `X ⊆ reach_G(U)` (Section 5, `main.tex:469`). -/
@[expose] def IsCommitment {V : Type*} (G : Digraph V) (U X : Set V) : Prop :=
  X ⊆ reachSet G U

/-- A vertex set `U` is a tight commitment to `X` if `U` is a commitment to `X` and `X`
label-determines `U` (Section 5, `main.tex:471`). -/
@[expose] def IsTightCommitment {V : Type*} (G : Digraph V) (U X : Set V) : Prop :=
  IsCommitment G U X ∧ LabelDeterminesSet G X U

/-- A finite vertex set `P` is a nonempty union of directed paths starting at `v` avoiding sinks if
`v ∈ P`, every vertex in `P` is reachable from `v` within the induced subgraph `G[P]`, and `P`
contains no sinks of `G`. -/
@[expose] def IsPathUnionFrom {V : Type*} (G : Digraph V) (v : V) (P : Set V) : Prop :=
  ∃ hv : v ∈ P,
    (∀ w (hw : w ∈ P), Relation.ReflTransGen (G.induce P).Adj ⟨v, hv⟩ ⟨w, hw⟩) ∧
    (∀ w ∈ P, ¬ IsSink G w)

/-- A finite vertex set `P` is a single directed path starting at `v` avoiding sinks if there is a
directed path `π` starting at `v` whose vertex set equals `P` and which contains no sinks. -/
@[expose] def IsSinglePathFrom {V : Type*} (G : Digraph V) (v : V) (P : Set V) : Prop :=
  ∃ w π, IsDirectedPath G v w π ∧ (∀ x, x ∈ P ↔ x ∈ π) ∧ (∀ x ∈ P, ¬ IsSink G x)

/-! ## Section 5: Terminating Finite-Out-Degree DAGs and Merkle DAGs -/

/-- A directed graph with a total order on vertices, terminating directed paths (hence acyclic
and loopless), and finite out-neighborhoods. This captures both finite DAGs and the infinite
locally finite DAGs of Sections 5–6 (`main.tex:449–458`). -/
structure FiniteOutDAG (V : Type*) [LinearOrder V] where
  /-- The underlying directed graph. -/
  graph : Digraph V
  /-- Every directed path terminates (implies acyclicity and looplessness). -/
  terminating : Relation.Terminating graph.Adj
  /-- The finite set of out-neighbors of each vertex. -/
  outFinset : V → Finset V
  /-- Exact characterization of `outFinset`. -/
  mem_outFinset : ∀ {v w : V}, w ∈ outFinset v ↔ graph.Adj v w

/-- The finite open out-neighborhood `N⁺_G(P)` of a finite vertex set `P`. -/
def FiniteOutDAG.outNbhdFinset {V : Type*} [LinearOrder V]
    (D : FiniteOutDAG V) (P : Finset V) : Finset V :=
  (P.biUnion D.outFinset) \ P

/-- The finite set of all vertices reachable from `v` in a terminating `FiniteOutDAG`. -/
def FiniteOutDAG.reachFinset {V : Type*} [LinearOrder V]
    (D : FiniteOutDAG V) (v : V) : Finset V :=
  D.terminating.fix (fun u rec =>
    insert u (((D.outFinset u).attach.biUnion fun ⟨w, hw⟩ =>
      rec w (D.mem_outFinset.mp hw)))) v

/-- Deterministic sorted sequence `seq(U)` of a finite vertex set `U` under the fixed linear
order on `V` (`main.tex:449`). -/
@[expose] def sortedSeq {V : Type*} [LinearOrder V] (U : Finset V) : List V :=
  U.sort (· ≤ ·)

/-- Deterministic Merkle DAG vertex label `label_{l, h}(v)` (`main.tex:451–456`): sink labels for
sinks, and `h` applied to the concatenation of sorted out-neighbor labels for non-sinks. -/
def merkleLabel {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    (sinkLabel : V → List Bool) (h : List Bool → List Bool) (v : V) : List Bool :=
  D.terminating.fix (fun u rec =>
    if (D.outFinset u).Nonempty then
      h ((((D.outFinset u).sort (· ≤ ·)).attach.map fun ⟨w, hw⟩ =>
        rec w (D.mem_outFinset.mp ((Finset.mem_sort (· ≤ ·)).mp hw))).flatten)
    else
      sinkLabel u) v

/-- Expected vertex label `label_h^p(v)` reconstructed bottom-up from a boundary labeling `p` on
`U` (`main.tex:459`). -/
def evalLabel {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    (U : Finset V) (p : V → List Bool) (h : List Bool → List Bool) (v : V) : List Bool :=
  D.terminating.fix (fun u rec =>
    if u ∈ U then
      p u
    else if (D.outFinset u).Nonempty then
      h ((((D.outFinset u).sort (· ≤ ·)).attach.map fun ⟨w, hw⟩ =>
        rec w (D.mem_outFinset.mp ((Finset.mem_sort (· ≤ ·)).mp hw))).flatten)
    else
      p u) v

/-- A Merkle DAG `(G, l, h)` with fixed hash output length `k` (`main.tex:449–458`). -/
structure MerkleDAG (V : Type*) [LinearOrder V] where
  /-- Underlying terminating finite-out-degree DAG. -/
  dag : FiniteOutDAG V
  /-- Fixed digest length `k` (in bits). -/
  digestLen : ℕ
  /-- Hash function `h : {0,1}* → {0,1}^k`. -/
  hash : List Bool → List Bool
  /-- Output-length invariant of `hash`. -/
  hash_length : ∀ x, (hash x).length = digestLen
  /-- Sink labeling `l : V → {0,1}^k`. -/
  sinkLabel : V → List Bool
  /-- Output-length invariant of `sinkLabel`. -/
  sinkLabel_length : ∀ v, (sinkLabel v).length = digestLen

/-- The label of a vertex `v` in a `MerkleDAG`. -/
@[expose] def MerkleDAG.label {V : Type*} [LinearOrder V] (M : MerkleDAG V) (v : V) : List Bool :=
  merkleLabel M.dag M.sinkLabel M.hash v

/-- A hash collision witness for a hash function `h`. -/
@[expose] def HasHashCollision (h : List Bool → List Bool) : Prop :=
  ∃ m₁ m₂ : List Bool, m₁ ≠ m₂ ∧ h m₁ = h m₂

/-! ## Bitstring Chunking for Prefix Certificate Encoding and Parsing -/

/-- Split a bitstring `bs` into `m` consecutive chunks of length `k`. -/
def splitChunks (k : ℕ) : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | m + 1, bs => bs.take k :: splitChunks k m (bs.drop k)

/-- Encode the labels of a sorted vertex list `L` by concatenating their `k`-bit labels. -/
@[expose] def encodeLabeling {V : Type*} (L : List V) (f : V → List Bool) : List Bool :=
  (L.map f).flatten

/-- Parse a concatenated bitstring `bs` into a labeling on `L` by taking consecutive `k`-bit
chunks (`main.tex:543, 587`). -/
def parseLabeling {V : Type*} [DecidableEq V] (L : List V) (k : ℕ) (bs : List Bool)
    (v : V) : List Bool :=
  ((L.zip (splitChunks k L.length bs)).lookup v).getD []

/-! ## Section 5.1: Subgraph Proofs (Definition 2) -/

/-- A potential subgraph proof of `U` for `v` in a Merkle DAG `M` (Definition 2,
`main.tex:475–481`). -/
structure SubgraphProof {V : Type*} [LinearOrder V] (M : MerkleDAG V)
    (U : Set V) (v : V) where
  /-- Finite union of directed paths starting at `v` avoiding sinks. -/
  paths : Finset V
  /-- `paths` is a nonempty union of directed paths starting at `v` avoiding sinks. -/
  paths_valid : IsPathUnionFrom M.dag.graph v (paths : Set V)
  /-- `U` is contained in the open out-neighborhood `N⁺_G(paths)`. -/
  target_subset : U ⊆ (M.dag.outNbhdFinset paths : Set V)
  /-- Claimed digest for `v`. -/
  claimedDigest : List Bool
  /-- Boundary labeling `p : N⁺_G(paths) → {0,1}^k`. -/
  boundaryLabel : V → List Bool
  /-- Each claimed boundary label has length `M.digestLen`. -/
  boundaryLabel_length : ∀ u ∈ M.dag.outNbhdFinset paths, (boundaryLabel u).length = M.digestLen

/-- A potential subgraph proof is verified if reconstructing the label of `v` from `boundaryLabel`
matches `claimedDigest` (Definition 2, `main.tex:480`). -/
@[expose] def SubgraphProof.IsVerified {V : Type*} [LinearOrder V] {M : MerkleDAG V}
    {U : Set V} {v : V} (π : SubgraphProof M U v) : Prop :=
  evalLabel M.dag (M.dag.outNbhdFinset π.paths) π.boundaryLabel M.hash v = π.claimedDigest

/-! ## Section 4: Prefix Authentication Schemes (Definition 1) -/

/-- A Prefix Authentication Scheme (PAS) for finite sequences over a universe `U` (Section 4,
Definition 1, `main.tex:425–433`), with completeness and collision-reduction soundness against a
hash function `h` for committed target digests. -/
structure PrefixAuthScheme (U : Type*) (h : List Bool → List Bool) where
  /-- Maps any finite sequence `s` to its bitstring digest. -/
  digest : List U → List Bool
  /-- Maps a prefix pair `(s, t)` to its prefix certificate bitstring. -/
  certify : List U → List U → List Bool
  /-- Verifies `(d_s, d_t, p, len_s, len_t)`. -/
  verify : List Bool → List Bool → List Bool → ℕ → ℕ → Bool
  /-- Completeness: honest digests and certificates always verify for `s <+: t`. -/
  complete : ∀ {s t : List U}, s <+: t →
    verify (digest s) (digest t) (certify s t) s.length t.length = true
  /-- Committed-target soundness: any accepting proof against a valid target digest `digest t`
  either matches the true prefix `t.take len_s` and its honest certificate, or yields a hash
  collision in `h`. -/
  sound_committed_target : ∀ {d_s p : List Bool} {t : List U} {len_s : ℕ},
    verify d_s (digest t) p len_s t.length = true →
    (len_s ≤ t.length ∧ d_s = digest (t.take len_s) ∧ p = certify (t.take len_s) t) ∨
      HasHashCollision h
  /-- Committed-pair prefix binding: any accepting proof between `digest s` and `digest t`
  either certifies `s <+: t` with `p = certify s t`, or yields a hash collision in `h`. -/
  sound_committed_pair : ∀ {s t : List U} {p : List Bool},
    verify (digest s) (digest t) p s.length t.length = true →
    (s <+: t ∧ p = certify s t) ∨ HasHashCollision h

/-- An iterative digest updater (`iterative_digest`, Section 4, `main.tex:439`). -/
structure IterativeDigest (U I : Type*) (digest : List U → List Bool) where
  /-- State associated with the empty sequence. -/
  init : I
  /-- Given state for `s` and next item `u`, returns `(digest (s ++ [u]), state for s ++ [u])`. -/
  step : I → U → List Bool × I
  /-- Running `step` iteratively over any nonempty sequence `s` produces `digest s`. -/
  correct : ∀ (s : List U) (u : U),
    (step (s.foldl (fun st x => (step st x).2) init) u).1 = digest (s ++ [u])

/-! ## Section 5.2: Sequence Graphs, Linking Scheme Graphs, and Linking Schemes -/

/-- The set of embedded sink vertices `{sinkEmbed 1, ..., sinkEmbed n}`. -/
@[expose] def sinkPrefix {V : Type*} (sinkEmbed : ℕ → V) (n : ℕ) : Set V :=
  sinkEmbed '' Set.Icc 1 n

/-- The sequence sink labeling `l_s` for a finite sequence `s` over `U` with encoding
`enc : U ↪ List Bool` (Definition 3, `main.tex:508–519`, with the typographical index
correction `1 ≤ i ≤ s.length` and `h (enc s_i)`). -/
def sequenceSinkLabel {V U : Type*} (sinkEmbed : ℕ → V) (enc : U ↪ List Bool)
    (h : List Bool → List Bool) (s : List U) [DecidableEq V] (v : V) : List Bool :=
  match (List.range s.length).find? (fun j => sinkEmbed (j + 1) = v) with
  | some j =>
      if hj : j < s.length then h (enc (s[j]'hj)) else h []
  | none => h []

/-- The sequence Merkle DAG `(G, label_{l_s, h})` for a finite sequence `s` (Definition 3,
`main.tex:508–519`). -/
@[expose] def sequenceGraph {V U : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    (sinkEmbed : ℕ → V) (enc : U ↪ List Bool)
    (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    (s : List U) : MerkleDAG V where
  dag := D
  digestLen := k
  hash := h
  hash_length := h_len
  sinkLabel := sequenceSinkLabel sinkEmbed enc h s
  sinkLabel_length := fun v => by
    unfold sequenceSinkLabel
    cases (List.range s.length).find? (fun j => sinkEmbed (j + 1) = v) with
    | none => exact h_len []
    | some j =>
        dsimp only
        split_ifs <;> exact h_len _

/-- A Linking Scheme Graph (Definition 4, `main.tex:523–530`). -/
structure LinkingSchemeGraph (V : Type*) [LinearOrder V] where
  /-- Underlying terminating finite-out-degree DAG. -/
  dag : FiniteOutDAG V
  /-- Embedding of positive sequence positions `n ≥ 1` into `sinks(G)`. -/
  sinkEmbed : ℕ → V
  /-- Injectivity of `sinkEmbed` on positive integers. -/
  sinkEmbed_inj : Set.InjOn sinkEmbed {n : ℕ | 1 ≤ n}
  /-- Every positive position embeds as a sink of `G`. -/
  sinkEmbed_isSink : ∀ n, 1 ≤ n → IsSink dag.graph (sinkEmbed n)
  /-- Digest vertex `digest_vertex(n)` for each sequence length `n ≥ 1`. -/
  digestVertex : ℕ → V
  /-- Certificate path `certificate_vertices(len_s, len_t)` for `1 ≤ len_s < len_t`. -/
  certificateVertices : ℕ → ℕ → Finset V
  /-- `digestVertex n` is a tight commitment to `{1, ..., n}`. -/
  digestVertex_tight : ∀ n, 1 ≤ n →
    IsTightCommitment dag.graph {digestVertex n} (sinkPrefix sinkEmbed n)
  /-- `certificateVertices len_s len_t` is a directed path starting at `digestVertex len_t`
  avoiding sinks. -/
  certificateVertices_path : ∀ {len_s len_t}, 1 ≤ len_s → len_s < len_t →
    IsSinglePathFrom dag.graph (digestVertex len_t) (certificateVertices len_s len_t : Set V)
  /-- `digestVertex len_s` lies in the open out-neighborhood of `certificateVertices`. -/
  digestVertex_mem_outNbhd : ∀ {len_s len_t}, 1 ≤ len_s → len_s < len_t →
    digestVertex len_s ∈ dag.outNbhdFinset (certificateVertices len_s len_t)

/-! ## Section 5.3: Transitive Prefix Authentication Graphs and Schemes (Definitions 6–7) -/

/-- A Transitive Prefix Authentication Graph (TPAG, Definition 6, `main.tex:568–576`). -/
structure TPAG (V : Type*) [LinearOrder V] where
  /-- Underlying terminating finite-out-degree DAG. -/
  dag : FiniteOutDAG V
  /-- Embedding of positive sequence positions `n ≥ 1` into `sinks(G)`. -/
  sinkEmbed : ℕ → V
  /-- Injectivity of `sinkEmbed` on positive integers. -/
  sinkEmbed_inj : Set.InjOn sinkEmbed {n : ℕ | 1 ≤ n}
  /-- Every positive position embeds as a sink of `G`. -/
  sinkEmbed_isSink : ∀ n, 1 ≤ n → IsSink dag.graph (sinkEmbed n)
  /-- Digest vertex `digest_vertex(n)` for each sequence length `n ≥ 1`. -/
  digestVertex : ℕ → V
  /-- Commit set `commit(n)` that label-determines `digestVertex n`. -/
  commitSet : ℕ → Finset V
  /-- Certificate path union `certificate_vertices(len_s, len_t)` for `1 ≤ len_s < len_t`. -/
  certificateVertices : ℕ → ℕ → Finset V
  /-- `digestVertex n` is a tight commitment to `{1, ..., n}`. -/
  digestVertex_tight : ∀ n, 1 ≤ n →
    IsTightCommitment dag.graph {digestVertex n} (sinkPrefix sinkEmbed n)
  /-- `commitSet n` label-determines `digestVertex n`. -/
  commitSet_determines : ∀ n, 1 ≤ n →
    LabelDetermines dag.graph (commitSet n : Set V) (digestVertex n)
  /-- `certificateVertices len_s len_t` is a union of paths starting at `digestVertex len_t`
  avoiding sinks. -/
  certificateVertices_union : ∀ {len_s len_t}, 1 ≤ len_s → len_s < len_t →
    IsPathUnionFrom dag.graph (digestVertex len_t) (certificateVertices len_s len_t : Set V)
  /-- `commitSet len_s` is contained in the open out-neighborhood of `certificateVertices`. -/
  commitSet_subset_outNbhd : ∀ {len_s len_t}, 1 ≤ len_s → len_s < len_t →
    commitSet len_s ⊆ dag.outNbhdFinset (certificateVertices len_s len_t)

/-- Digest function of a TPAS induced by a TPAG `G` (Definition 7, `main.tex:580–588`). -/
def tpasDigest {V U : Type*} [LinearOrder V] (G : TPAG V) (enc : U ↪ List Bool)
    (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    (s : List U) : List Bool :=
  if s.length = 0 then
    h []
  else
    (sequenceGraph G.dag G.sinkEmbed enc k h h_len s).label (G.digestVertex s.length)

/-- Prefix certificate function of a TPAS induced by a TPAG `G` (Definition 7,
`main.tex:587`). -/
def tpasCertify {V U : Type*} [LinearOrder V] (G : TPAG V) (enc : U ↪ List Bool)
    (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    (s t : List U) : List Bool :=
  if 1 ≤ s.length ∧ s.length < t.length then
    let L := sortedSeq (G.dag.outNbhdFinset (G.certificateVertices s.length t.length))
    encodeLabeling L (sequenceGraph G.dag G.sinkEmbed enc k h h_len t).label
  else
    []

/-- Verification algorithm of a TPAS induced by a TPAG `G` (Definition 7, `main.tex:587`). -/
def tpasVerify {V : Type*} [LinearOrder V] (G : TPAG V)
    (k : ℕ) (h : List Bool → List Bool)
    (d_s d_t p : List Bool) (len_s len_t : ℕ) : Bool :=
  if len_s = 0 then
    if len_t = 0 then
      decide (d_s = h [] ∧ d_t = h [] ∧ p = [])
    else
      decide (d_s = h [] ∧ p = [])
  else if len_s = len_t then
    decide (d_s = d_t ∧ p = [])
  else if len_s < len_t then
    let P := G.certificateVertices len_s len_t
    let outP := G.dag.outNbhdFinset P
    let L := sortedSeq outP
    if p.length = L.length * k then
      let p' := parseLabeling L k p
      decide (evalLabel G.dag outP p' h (G.digestVertex len_t) = d_t ∧
        evalLabel G.dag (G.commitSet len_s) p' h (G.digestVertex len_s) = d_s)
    else
      false
  else
    false

/-- Literal Linking Scheme `verify` from `main.tex:543` omitting the check
`p'(digest_vertex len_s) = d_s` (formalized to demonstrate its forgeability in
`CoreTheorems.lean`). -/
def linkingVerifyLiteral {V : Type*} [LinearOrder V] (G : LinkingSchemeGraph V)
    (k : ℕ) (h : List Bool → List Bool)
    (_d_s d_t p : List Bool) (len_s len_t : ℕ) : Bool :=
  if 1 ≤ len_s ∧ len_s < len_t then
    let P := G.certificateVertices len_s len_t
    let outP := G.dag.outNbhdFinset P
    let L := sortedSeq outP
    if p.length = L.length * k then
      let p' := parseLabeling L k p
      decide (evalLabel G.dag outP p' h (G.digestVertex len_t) = d_t)
    else
      false
  else
    false

/-! ## Sections 5.3–5.4: Efficiency Criteria and Secure Timestamping -/

/-- The prefix vertex set `V(G[n]) = ⋃_{1 ≤ i ≤ n} reach_G(digest_vertex(i))` (Section 5.3,
`main.tex:620`). -/
@[expose] def prefixVertices {V : Type*} [LinearOrder V] (G : TPAG V) (n : ℕ) : Set V :=
  ⋃ i ∈ Set.Icc 1 n, reach G.dag.graph (G.digestVertex i)

/-- A valid digest pool function `digest_pool : ℕ → Finset V` (Section 5.3, `main.tex:622`):
for every `n ≥ 1`, `digest_pool(n) ∪ {n + 1}` label-determines both `digest_vertex(n + 1)` and
every vertex in `digest_pool(n + 1)`. -/
@[expose] def IsDigestPool {V : Type*} [LinearOrder V] (G : TPAG V) (pool : ℕ → Finset V) : Prop :=
  ∀ n, 1 ≤ n →
    let U : Set V := (pool n : Set V) ∪ {G.sinkEmbed (n + 1)}
    LabelDetermines G.dag.graph U (G.digestVertex (n + 1)) ∧
      LabelDeterminesSet G.dag.graph U (pool (n + 1) : Set V)

/-- A valid certificate pool function `certificate_pool : ℕ → Finset V` (Section 5.3,
`main.tex:625`): for all `1 ≤ len_s < len_t`, `N⁺(pool len_s) ∪ N⁺(pool len_t)` label-determines
`N⁺(certificate_vertices(len_s, len_t))`. -/
@[expose] def IsCertificatePool {V : Type*} [LinearOrder V] (G : TPAG V)
    (pool : ℕ → Finset V) : Prop :=
  ∀ {len_s len_t}, 1 ≤ len_s → len_s < len_t →
    LabelDeterminesSet G.dag.graph
      ((G.dag.outNbhdFinset (pool len_s) : Set V) ∪ (G.dag.outNbhdFinset (pool len_t) : Set V))
      (G.dag.outNbhdFinset (G.certificateVertices len_s len_t) : Set V)

/-- A timestamping identifier for position `i ≥ 1` in a TPAG `G` (Section 5.4, `main.tex:631`)
is a deterministic union of paths starting at `digest_vertex(i)` avoiding sinks whose open
out-neighborhood contains `sinkEmbed i`. -/
structure IdentifierSpec {V : Type*} [LinearOrder V] (G : TPAG V) where
  /-- Path union starting at `digest_vertex i` avoiding sinks. -/
  idPaths : ℕ → Finset V
  /-- Valid path union for every `i ≥ 1`. -/
  idPaths_valid : ∀ i, 1 ≤ i → IsPathUnionFrom G.dag.graph (G.digestVertex i) (idPaths i : Set V)
  /-- The sink for position `i` lies in `N⁺(idPaths i)`. -/
  sink_mem_outNbhd : ∀ i, 1 ≤ i → G.sinkEmbed i ∈ G.dag.outNbhdFinset (idPaths i)

/-- Compute the bitstring identifier of the `i`-th item in sequence `s` (`1 ≤ i ≤ s.length`,
Section 5.4, `main.tex:631`). -/
def makeIdentifier {V U : Type*} [LinearOrder V] {G : TPAG V} (spec : IdentifierSpec G)
    (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool)
    (h_len : ∀ x, (h x).length = k) (s : List U) (i : ℕ) : List Bool :=
  let L := sortedSeq (G.dag.outNbhdFinset (spec.idPaths i))
  encodeLabeling L (sequenceGraph G.dag G.sinkEmbed enc k h h_len s).label

/-- Verify an item `x` against digest `d` at position `i` using identifier bitstring `idProof`
(Section 5.4, `main.tex:631–633`). -/
def verifyIdentifier {V U : Type*} [LinearOrder V] {G : TPAG V} (spec : IdentifierSpec G)
    (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool)
    (x : U) (d idProof : List Bool) (i : ℕ) : Bool :=
  if 1 ≤ i then
    let outP := G.dag.outNbhdFinset (spec.idPaths i)
    let L := sortedSeq outP
    if idProof.length = L.length * k then
      let p' := parseLabeling L k idProof
      decide (evalLabel G.dag outP p' h (G.digestVertex i) = d ∧
        p' (G.sinkEmbed i) = h (enc x))
    else
      false
  else
    false

/-- Verify a relative timestamp certifying that event `x` at position `len_s` happened before
event `y` at position `len_t` (Section 5.4, `main.tex:633`). -/
def verifyTimestamp {V U : Type*} [LinearOrder V] {G : TPAG V} (spec : IdentifierSpec G)
    (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool)
    (x y : U) (d_s d_t cert id_s id_t : List Bool) (len_s len_t : ℕ) : Bool :=
  tpasVerify G k h d_s d_t cert len_s len_t &&
    verifyIdentifier spec enc k h x d_s id_s len_s &&
    verifyIdentifier spec enc k h y d_t id_t len_t

/-! ## Core API Lemmas -/

/-- Bit membership characterization for `natBits`. -/
theorem mem_natBits {n k : ℕ} : k ∈ natBits n ↔ n.testBit k = true := by
  simp only [natBits, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hk
  have hlt : 2 ^ k ≤ n := Nat.ge_two_pow_of_testBit hk
  have hpow : k < 2 ^ k := Nat.lt_two_pow_self
  omega

/-- The powers of two indexed by `natBits n` sum to `n` (Section 3, `main.tex:413`). -/
theorem sum_two_pow_natBits (n : ℕ) : ∑ k ∈ natBits n, 2 ^ k = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      simp [natBits]
    · have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hih := ih (n / 2) hdiv
      have hmap : natBits n =
          (if n.testBit 0 then {0} else ∅) ∪ (natBits (n / 2)).image (· + 1) := by
        ext k
        simp only [mem_natBits, Finset.mem_union, Finset.mem_image]
        cases k with
        | zero =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, exists_false, or_false]
          split_ifs with h0 <;> simp [h0]
        | succ k =>
          have h0 : ¬ (k + 1 ∈ (if n.testBit 0 then ({0} : Finset ℕ) else ∅)) := by
            split_ifs <;> simp
          simp only [h0, false_or, Nat.add_right_cancel_iff, exists_eq_right, Nat.testBit_succ]
      have hdisj : Disjoint (if n.testBit 0 then ({0} : Finset ℕ) else ∅)
          ((natBits (n / 2)).image (· + 1)) := by
        split_ifs
        · simp
        · exact Finset.disjoint_empty_left _
      rw [hmap, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
      have hsum2 : ∑ x ∈ natBits (n / 2), 2 ^ (x + 1) = 2 * (n / 2) := by
        calc
          ∑ x ∈ natBits (n / 2), 2 ^ (x + 1)
              = ∑ x ∈ natBits (n / 2), 2 * 2 ^ x := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [pow_succ']
          _ = 2 * ∑ x ∈ natBits (n / 2), 2 ^ x := by rw [← Finset.mul_sum]
          _ = 2 * (n / 2) := by rw [hih]
      rw [hsum2]
      have hbit0 : n.testBit 0 = decide (n % 2 = 1) := by
        simp [Nat.testBit_zero]
      rw [hbit0]
      split_ifs with hodd
      · have hmod : n % 2 = 1 := of_decide_eq_true hodd
        simp only [Finset.sum_singleton, pow_zero]
        omega
      · have hmod : n % 2 = 0 := by
          have : n % 2 ≠ 1 := fun h => hodd (decide_eq_true h)
          omega
        simp only [Finset.sum_empty, zero_add]
        omega

/-- Sink characterization via absence of outgoing edges. -/
theorem isSink_iff {V : Type*} {G : Digraph V} {v : V} :
    IsSink G v ↔ ∀ w, ¬ G.Adj v w :=
  ⟨fun h w hw => h ⟨w, hw⟩, fun h ⟨w, hw⟩ => h w hw⟩

/-- Membership in `sinkPrefix sinkEmbed n`. -/
theorem mem_sinkPrefix_iff {V : Type*} {sinkEmbed : ℕ → V} {n : ℕ} {v : V} :
    v ∈ sinkPrefix sinkEmbed n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ sinkEmbed i = v := by
  simp [sinkPrefix, and_assoc]

/-- Membership in `outNbhd G U`. -/
theorem mem_outNbhd_iff {V : Type*} {G : Digraph V} {U : Set V} {w : V} :
    w ∈ outNbhd G U ↔ w ∉ U ∧ ∃ u ∈ U, G.Adj u w :=
  Iff.rfl

/-- Membership in `reach G v`. -/
theorem mem_reach_iff {V : Type*} {G : Digraph V} {v w : V} :
    w ∈ reach G v ↔ Relation.ReflTransGen G.Adj v w :=
  Iff.rfl

/-- Membership in `reachSet G U`. -/
theorem mem_reachSet_iff {V : Type*} {G : Digraph V} {U : Set V} {w : V} :
    w ∈ reachSet G U ↔ ∃ u ∈ U, Relation.ReflTransGen G.Adj u w := by
  simp [reachSet, reach]

/-- Every terminating `FiniteOutDAG` is acyclic (`Relation.Acyclic`). -/
theorem FiniteOutDAG.acyclic {V : Type*} [LinearOrder V] (D : FiniteOutDAG V) :
    Relation.Acyclic D.graph.Adj := by
  refine ⟨fun v hv => ?_⟩
  have hwf : WellFounded (fun a b => Relation.TransGen D.graph.Adj b a) := by
    have hinv : WellFounded (Relation.TransGen (fun a b => D.graph.Adj b a)) :=
      D.terminating.transGen
    refine ⟨fun x => ?_⟩
    induction hinv.apply x with
    | intro y _ ih =>
      refine ⟨y, fun z hz => ih z ?_⟩
      clear ih
      induction hz with
      | single h => exact Relation.TransGen.single h
      | tail _ h ih2 => exact Relation.TransGen.head h ih2
  exact hwf.irrefl.irrefl v hv

/-- Every terminating `FiniteOutDAG` is loopless. -/
theorem FiniteOutDAG.irrefl {V : Type*} [LinearOrder V] (D : FiniteOutDAG V) (v : V) :
    ¬ D.graph.Adj v v :=
  fun h => D.acyclic.irrefl v (Relation.TransGen.single h)

/-- Membership characterization for `FiniteOutDAG.outNbhdFinset`. -/
theorem FiniteOutDAG.mem_outNbhdFinset {V : Type*} [LinearOrder V]
    (D : FiniteOutDAG V) {P : Finset V} {w : V} :
    w ∈ D.outNbhdFinset P ↔ w ∉ P ∧ ∃ u ∈ P, D.graph.Adj u w := by
  simp only [FiniteOutDAG.outNbhdFinset, Finset.mem_sdiff, Finset.mem_biUnion, D.mem_outFinset]
  tauto

/-- Coercion of `FiniteOutDAG.outNbhdFinset` to `Set V` equals `outNbhd`. -/
theorem FiniteOutDAG.coe_outNbhdFinset {V : Type*} [LinearOrder V]
    (D : FiniteOutDAG V) (P : Finset V) :
    (D.outNbhdFinset P : Set V) = outNbhd D.graph (P : Set V) := by
  ext w
  simp [D.mem_outNbhdFinset, mem_outNbhd_iff]

/-- A vertex in a `FiniteOutDAG` is a sink iff its `outFinset` is empty. -/
theorem FiniteOutDAG.isSink_iff_outFinset_eq_empty {V : Type*} [LinearOrder V]
    (D : FiniteOutDAG V) {v : V} :
    IsSink D.graph v ↔ D.outFinset v = ∅ := by
  rw [isSink_iff, Finset.eq_empty_iff_forall_notMem]
  simp [D.mem_outFinset]

/-- Membership characterization for `FiniteOutDAG.reachFinset`: `w ∈ D.reachFinset v` iff `w` is
reachable from `v` in `D.graph`. -/
theorem FiniteOutDAG.mem_reachFinset {V : Type*} [LinearOrder V]
    (D : FiniteOutDAG V) {v w : V} :
    w ∈ D.reachFinset v ↔ Relation.ReflTransGen D.graph.Adj v w := by
  induction v using D.terminating.induction with
  | h v ih =>
    have hunf : D.reachFinset v =
        insert v ((D.outFinset v).biUnion fun u => D.reachFinset u) := by
      unfold FiniteOutDAG.reachFinset
      rw [WellFounded.fix_eq]
      congr 1
      ext x
      simp
    rw [hunf, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro (rfl | ⟨u, hu, hxu⟩)
      · exact Relation.ReflTransGen.refl
      · have hadj : D.graph.Adj v u := D.mem_outFinset.mp hu
        exact Relation.ReflTransGen.head hadj ((ih u hadj).mp hxu)
    · intro hrt
      cases Relation.ReflTransGen.cases_head hrt with
      | inl h => exact Or.inl h.symm
      | inr h =>
        obtain ⟨u, hadj, huw⟩ := h
        exact Or.inr ⟨u, D.mem_outFinset.mpr hadj, (ih u hadj).mpr huw⟩

/-- Membership in `sortedSeq U`. -/
@[simp]
theorem mem_sortedSeq {V : Type*} [LinearOrder V] {U : Finset V} {v : V} :
    v ∈ sortedSeq U ↔ v ∈ U :=
  Finset.mem_sort (· ≤ ·)

/-- `sortedSeq U` has no duplicates. -/
theorem sortedSeq_nodup {V : Type*} [LinearOrder V] (U : Finset V) :
    (sortedSeq U).Nodup :=
  Finset.sort_nodup U (· ≤ ·)

/-- The length of `sortedSeq U` equals `U.card`. -/
@[simp]
theorem sortedSeq_length {V : Type*} [LinearOrder V] (U : Finset V) :
    (sortedSeq U).length = U.card :=
  Finset.length_sort (· ≤ ·)

/-- `sortedSeq` of a singleton finset is the singleton list. -/
theorem sortedSeq_singleton {V : Type*} [LinearOrder V] (v : V) :
    sortedSeq ({v} : Finset V) = [v] := by
  simp [sortedSeq]

/-- Unfolding equation for `merkleLabel` at a sink. -/
theorem merkleLabel_of_sink {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    (sinkLabel : V → List Bool) (h : List Bool → List Bool) {v : V}
    (hv : IsSink D.graph v) :
    merkleLabel D sinkLabel h v = sinkLabel v := by
  unfold merkleLabel
  rw [WellFounded.fix_eq]
  have hempty : D.outFinset v = ∅ := (D.isSink_iff_outFinset_eq_empty).mp hv
  simp [hempty]

/-- Unfolding equation for `merkleLabel` at a non-sink vertex. -/
theorem merkleLabel_of_not_sink {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    (sinkLabel : V → List Bool) (h : List Bool → List Bool) {v : V}
    (hv : ¬ IsSink D.graph v) :
    merkleLabel D sinkLabel h v =
      h (encodeLabeling (sortedSeq (D.outFinset v)) (merkleLabel D sinkLabel h)) := by
  unfold merkleLabel
  rw [WellFounded.fix_eq]
  have hne : (D.outFinset v).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt (D.isSink_iff_outFinset_eq_empty).mpr hv)
  simp only [hne, ↓reduceIte, encodeLabeling, sortedSeq]
  congr 2
  rw [List.map_attach_eq_pmap]
  exact List.pmap_eq_map _

/-- `MerkleDAG.label` at a sink equals `sinkLabel`. -/
theorem MerkleDAG.label_of_sink {V : Type*} [LinearOrder V] (M : MerkleDAG V) {v : V}
    (hv : IsSink M.dag.graph v) : M.label v = M.sinkLabel v :=
  merkleLabel_of_sink M.dag M.sinkLabel M.hash hv

/-- `MerkleDAG.label` at a non-sink equals `hash` of the encoded out-neighbor labels. -/
theorem MerkleDAG.label_of_not_sink {V : Type*} [LinearOrder V] (M : MerkleDAG V) {v : V}
    (hv : ¬ IsSink M.dag.graph v) :
    M.label v = M.hash (encodeLabeling (sortedSeq (M.dag.outFinset v)) M.label) :=
  merkleLabel_of_not_sink M.dag M.sinkLabel M.hash hv

/-- Every vertex label in a `MerkleDAG` has length `M.digestLen`. -/
theorem MerkleDAG.label_length {V : Type*} [LinearOrder V] (M : MerkleDAG V) (v : V) :
    (M.label v).length = M.digestLen := by
  by_cases hv : IsSink M.dag.graph v
  · rw [M.label_of_sink hv]
    exact M.sinkLabel_length v
  · rw [M.label_of_not_sink hv]
    exact M.hash_length _

/-- Unfolding equation for `evalLabel` on a boundary vertex `v ∈ U`. -/
theorem evalLabel_of_mem {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    (U : Finset V) (p : V → List Bool) (h : List Bool → List Bool) {v : V} (hv : v ∈ U) :
    evalLabel D U p h v = p v := by
  unfold evalLabel
  rw [WellFounded.fix_eq]
  simp [hv]

/-- Unfolding equation for `evalLabel` at a non-sink vertex outside `U`. -/
theorem evalLabel_of_not_mem {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    (U : Finset V) (p : V → List Bool) (h : List Bool → List Bool) {v : V}
    (hvU : v ∉ U) (hns : ¬ IsSink D.graph v) :
    evalLabel D U p h v =
      h (encodeLabeling (sortedSeq (D.outFinset v)) (evalLabel D U p h)) := by
  unfold evalLabel
  rw [WellFounded.fix_eq]
  have hne : (D.outFinset v).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt (D.isSink_iff_outFinset_eq_empty).mpr hns)
  simp only [hvU, ↓reduceIte, hne, encodeLabeling, sortedSeq]
  congr 2
  rw [List.map_attach_eq_pmap]
  exact List.pmap_eq_map _

/-- Length invariant for `evalLabel` on any vertex label-determined by `U`. -/
theorem evalLabel_length {V : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    (U : Finset V) (p : V → List Bool) (h : List Bool → List Bool) (k : ℕ)
    (hp : ∀ u ∈ U, (p u).length = k) (hh : ∀ x, (h x).length = k)
    {v : V} (hdet : LabelDetermines D.graph (U : Set V) v) :
    (evalLabel D U p h v).length = k := by
  by_cases hv : v ∈ U
  · rw [evalLabel_of_mem D U p h hv]
    exact hp v hv
  · have hns : ¬ IsSink D.graph v := by
      intro hs
      have hmax : IsMaximalPathFrom D.graph v [v] :=
        ⟨v, ⟨List.IsChain.singleton v, rfl, rfl⟩, hs⟩
      obtain ⟨u, hu, huU⟩ := hdet [v] hmax
      simp only [List.mem_singleton] at hu
      subst hu
      exact hv huU
    rw [evalLabel_of_not_mem D U p h hv hns]
    exact hh _

/-- Number of chunks produced by `splitChunks`. -/
@[simp]
theorem splitChunks_length (k m : ℕ) (bs : List Bool) :
    (splitChunks k m bs).length = m := by
  induction m generalizing bs with
  | zero => rfl
  | succ m ih => simp [splitChunks, ih]

/-- Every chunk in `splitChunks k m bs` has length `k` when `bs.length = m * k`. -/
theorem mem_splitChunks_length {k m : ℕ} {bs : List Bool} (hbs : bs.length = m * k) :
    ∀ c ∈ splitChunks k m bs, c.length = k := by
  induction m generalizing bs with
  | zero => simp [splitChunks]
  | succ m ih =>
    intro c hc
    simp only [splitChunks, List.mem_cons] at hc
    have hge : k ≤ bs.length := by
      rw [hbs, Nat.succ_mul]
      omega
    rcases hc with rfl | hc
    · simp [List.length_take, hge]
    · refine ih ?_ c hc
      rw [List.length_drop, hbs, Nat.succ_mul]
      omega

/-- Flattening `splitChunks k m bs` recovers `bs` when `bs.length = m * k`. -/
theorem flatten_splitChunks {k m : ℕ} {bs : List Bool} (hbs : bs.length = m * k) :
    (splitChunks k m bs).flatten = bs := by
  induction m generalizing bs with
  | zero =>
    have : bs.length = 0 := by simpa using hbs
    exact (List.eq_nil_of_length_eq_zero this).symm
  | succ m ih =>
    simp only [splitChunks, List.flatten_cons]
    have hdrop : (bs.drop k).length = m * k := by
      rw [List.length_drop, hbs, Nat.succ_mul]
      omega
    rw [ih hdrop, List.take_append_drop]

/-- `splitChunks` inverts `List.flatten` on fixed-length chunks. -/
theorem splitChunks_flatten {k : ℕ} {ls : List (List Bool)}
    (hlen : ∀ c ∈ ls, c.length = k) :
    splitChunks k ls.length ls.flatten = ls := by
  induction ls with
  | nil => rfl
  | cons c cs ih =>
    have hc : c.length = k := hlen c (by simp)
    have hcs : ∀ d ∈ cs, d.length = k := fun d hd => hlen d (by simp [hd])
    simp only [List.length_cons, List.flatten_cons, splitChunks]
    rw [List.take_left' hc, List.drop_left' hc, ih hcs]

/-- Congruence for `encodeLabeling` when two labelings agree on every vertex in `L`. -/
theorem encodeLabeling_congr {V : Type*} {L : List V} {f g : V → List Bool}
    (h : ∀ v ∈ L, f v = g v) :
    encodeLabeling L f = encodeLabeling L g := by
  simp only [encodeLabeling]
  congr 1
  exact List.map_congr_left h

/-- `encodeLabeling` of a singleton vertex list returns that vertex's label. -/
theorem encodeLabeling_singleton {V : Type*} (v : V) (f : V → List Bool) :
    encodeLabeling [v] f = f v := by
  simp [encodeLabeling]

/-- Length of `encodeLabeling L f` when every label has length `k`. -/
theorem encodeLabeling_length {V : Type*} {L : List V} {f : V → List Bool} {k : ℕ}
    (hf : ∀ v ∈ L, (f v).length = k) :
    (encodeLabeling L f).length = L.length * k := by
  induction L with
  | nil => simp [encodeLabeling]
  | cons v vs ih =>
    have hv : (f v).length = k := hf v (by simp)
    have hvs : ∀ u ∈ vs, (f u).length = k := fun u hu => hf u (by simp [hu])
    have hih := ih hvs
    simp only [encodeLabeling] at hih ⊢
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [hv, hih]
    omega

/-- Injectivity of `encodeLabeling` on fixed-length labelings. -/
theorem encodeLabeling_inj {V : Type*} {L : List V} {f g : V → List Bool} {k : ℕ}
    (hf : ∀ v ∈ L, (f v).length = k) (hg : ∀ v ∈ L, (g v).length = k)
    (heq : encodeLabeling L f = encodeLabeling L g) :
    ∀ v ∈ L, f v = g v := by
  have h1 : ∀ c ∈ L.map f, c.length = k := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    exact hf v hv
  have h2 : ∀ c ∈ L.map g, c.length = k := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    exact hg v hv
  have hmap : L.map f = L.map g := by
    have hsplit1 := splitChunks_flatten h1
    have hsplit2 := splitChunks_flatten h2
    simp only [List.length_map] at hsplit1 hsplit2
    rw [← hsplit1, ← hsplit2]
    exact congrArg (splitChunks k L.length) heq
  intro v hv
  exact List.map_eq_map_iff.mp hmap v hv

private theorem lookup_zip_eq_some_of_nodup {α β : Type*} [DecidableEq α]
    {L : List α} {ys : List β} (hnodup : L.Nodup) (hlen : L.length = ys.length)
    (i : ℕ) (hi : i < L.length) :
    (L.zip ys).lookup (L[i]'hi) = some (ys[i]'(hlen ▸ hi)) := by
  induction L generalizing ys i with
  | nil => simp at hi
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.nodup_cons] at hnodup
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases i with
      | zero => simp
      | succ i =>
        have hi' : i < as.length := Nat.lt_of_succ_lt_succ hi
        have hne : (as[i]'hi' == a) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          exact hnodup.1 (heq ▸ List.getElem_mem hi')
        simp only [List.zip_cons_cons, List.lookup_cons, List.getElem_cons_succ, hne]
        exact ih hnodup.2 hlen i hi'

/-- Every parsed label of a vertex in a nodup list `L` has length `k` when
`bs.length = L.length * k`. -/
theorem parseLabeling_length {V : Type*} [DecidableEq V] {L : List V} {k : ℕ}
    {bs : List Bool} (hnodup : L.Nodup) (hbs : bs.length = L.length * k)
    {v : V} (hv : v ∈ L) :
    (parseLabeling L k bs v).length = k := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hlen : L.length = (splitChunks k L.length bs).length := by simp
  have hlu := lookup_zip_eq_some_of_nodup hnodup hlen i hi
  simp only [parseLabeling, hlu, Option.getD_some]
  exact mem_splitChunks_length hbs _ (List.getElem_mem _)

/-- Parsing an encoded labeling recovers the original labels on `L`. -/
theorem parseLabeling_encodeLabeling {V : Type*} [DecidableEq V] {L : List V}
    {f : V → List Bool} {k : ℕ} (hnodup : L.Nodup) (hf : ∀ v ∈ L, (f v).length = k)
    {v : V} (hv : v ∈ L) :
    parseLabeling L k (encodeLabeling L f) v = f v := by
  have hmaplen : ∀ c ∈ L.map f, c.length = k := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
    exact hf u hu
  have hsplit : splitChunks k L.length (encodeLabeling L f) = L.map f := by
    simpa [encodeLabeling] using splitChunks_flatten hmaplen
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hlen : L.length = (L.map f).length := by simp
  have hlu := lookup_zip_eq_some_of_nodup hnodup hlen i hi
  simp only [parseLabeling, hsplit, hlu, Option.getD_some, List.getElem_map]

/-- Encoding a parsed bitstring of length `L.length * k` recovers the bitstring. -/
theorem encodeLabeling_parseLabeling {V : Type*} [DecidableEq V] {L : List V} {k : ℕ}
    {bs : List Bool} (hnodup : L.Nodup) (hbs : bs.length = L.length * k) :
    encodeLabeling L (parseLabeling L k bs) = bs := by
  have hlen : L.length = (splitChunks k L.length bs).length := by simp
  have hmap : L.map (parseLabeling L k bs) = splitChunks k L.length bs := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    have hi : i < L.length := by simpa using hi₁
    have hlu := lookup_zip_eq_some_of_nodup hnodup hlen i hi
    simp only [List.getElem_map, parseLabeling, hlu, Option.getD_some]
  rw [encodeLabeling, hmap, flatten_splitChunks hbs]

/-- Two bitstrings of length `L.length * k` that parse to equal labelings on `L` are equal. -/
theorem parseLabeling_inj {V : Type*} [DecidableEq V] {L : List V} {k : ℕ}
    {bs₁ bs₂ : List Bool} (hnodup : L.Nodup)
    (h₁ : bs₁.length = L.length * k) (h₂ : bs₂.length = L.length * k)
    (heq : ∀ v ∈ L, parseLabeling L k bs₁ v = parseLabeling L k bs₂ v) :
    bs₁ = bs₂ := by
  rw [← encodeLabeling_parseLabeling hnodup h₁, ← encodeLabeling_parseLabeling hnodup h₂]
  simp only [encodeLabeling]
  rw [List.map_congr_left heq]

/-- Evaluation of `sequenceSinkLabel` at an embedded position `1 ≤ i ≤ s.length`. -/
theorem sequenceSinkLabel_apply {V U : Type*} [DecidableEq V]
    {sinkEmbed : ℕ → V} (hinj : Set.InjOn sinkEmbed {n : ℕ | 1 ≤ n})
    (enc : U ↪ List Bool) (h : List Bool → List Bool)
    (s : List U) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ s.length) :
    sequenceSinkLabel sinkEmbed enc h s (sinkEmbed i) = h (enc (s[i - 1]'(by omega))) := by
  unfold sequenceSinkLabel
  cases hfind : (List.range s.length).find? (fun j => decide (sinkEmbed (j + 1) = sinkEmbed i)) with
  | none =>
    have hmem : i - 1 ∈ List.range s.length := List.mem_range.mpr (by omega)
    have hnot := List.find?_eq_none.mp hfind (i - 1) hmem
    have heq : i - 1 + 1 = i := by omega
    simp [heq] at hnot
  | some j =>
    have hpred := List.find?_some hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hjlt : j < s.length := List.mem_range.mp hmem
    have heqEmbed : sinkEmbed (j + 1) = sinkEmbed i := of_decide_eq_true hpred
    have hj1 : 1 ≤ j + 1 := by omega
    have hji : j + 1 = i := hinj hj1 hi1 heqEmbed
    have hj : j = i - 1 := by omega
    subst hj
    simp [hjlt]

/-- Every single directed path starting at `v` avoiding sinks is a path union starting at `v`
avoiding sinks. -/
theorem IsSinglePathFrom.toPathUnion {V : Type*} {G : Digraph V} {v : V} {P : Set V}
    (h : IsSinglePathFrom G v P) : IsPathUnionFrom G v P := by
  obtain ⟨w, π, ⟨hchain, hhead, _⟩, hmem, hns⟩ := h
  have hvπ : v ∈ π := List.mem_of_head? hhead
  have hvP : v ∈ P := (hmem v).mpr hvπ
  refine ⟨hvP, ?_, hns⟩
  intro x hxP
  have hxπ : x ∈ π := (hmem x).mp hxP
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxπ
  have hget0 : ∀ (h0 : 0 < π.length), π[0]'h0 = v := by
    intro h0
    have : some (π[0]'h0) = some v := by
      rw [← List.getElem?_eq_getElem h0, ← List.head?_eq_getElem?, hhead]
    exact Option.some.inj this
  have hreach : ∀ k (hk : k < π.length),
      Relation.ReflTransGen (G.induce P).Adj ⟨v, hvP⟩
        ⟨π[k]'hk, (hmem _).mpr (List.getElem_mem hk)⟩ := by
    intro k
    induction k with
    | zero =>
      intro h0
      have heq : (⟨π[0]'h0, (hmem _).mpr (List.getElem_mem h0)⟩ : P) = ⟨v, hvP⟩ := by
        apply Subtype.ext
        exact hget0 h0
      rw [heq]
    | succ k ih =>
      intro hk
      have hk' : k < π.length := Nat.lt_of_succ_lt hk
      have hadj : G.Adj (π[k]'hk') (π[k + 1]'hk) := List.isChain_iff_getElem.mp hchain k hk
      exact Relation.ReflTransGen.tail (ih hk') ((Digraph.induce_adj).mpr hadj)
  exact hreach i hi

/-- Every `LinkingSchemeGraph` is canonically a `TPAG` with `commitSet n := {digestVertex n}`
(Section 5.3, `main.tex:566–576`). -/
@[expose] def LinkingSchemeGraph.toTPAG {V : Type*} [LinearOrder V] (L : LinkingSchemeGraph V) :
    TPAG V where
  dag := L.dag
  sinkEmbed := L.sinkEmbed
  sinkEmbed_inj := L.sinkEmbed_inj
  sinkEmbed_isSink := L.sinkEmbed_isSink
  digestVertex := L.digestVertex
  commitSet := fun n => {L.digestVertex n}
  certificateVertices := L.certificateVertices
  digestVertex_tight := L.digestVertex_tight
  commitSet_determines := fun n _ π ⟨_, ⟨_, hhead, _⟩, _⟩ =>
    ⟨L.digestVertex n, List.mem_of_head? hhead, by simp⟩
  certificateVertices_union := fun h1 hlt => (L.certificateVertices_path h1 hlt).toPathUnion
  commitSet_subset_outNbhd := fun h1 hlt =>
    Finset.singleton_subset_iff.mpr (L.digestVertex_mem_outNbhd h1 hlt)

/-- Underlying DAG of `L.toTPAG`. -/
theorem LinkingSchemeGraph.toTPAG_dag {V : Type*} [LinearOrder V] (L : LinkingSchemeGraph V) :
    L.toTPAG.dag = L.dag :=
  rfl

/-- Sink embedding of `L.toTPAG`. -/
theorem LinkingSchemeGraph.toTPAG_sinkEmbed {V : Type*} [LinearOrder V] (L : LinkingSchemeGraph V) :
    L.toTPAG.sinkEmbed = L.sinkEmbed :=
  rfl

/-- Digest vertex map of `L.toTPAG`. -/
theorem LinkingSchemeGraph.toTPAG_digestVertex {V : Type*} [LinearOrder V]
    (L : LinkingSchemeGraph V) :
    L.toTPAG.digestVertex = L.digestVertex :=
  rfl

/-- Commitment set of `L.toTPAG` at length `n` is `{L.digestVertex n}`. -/
theorem LinkingSchemeGraph.toTPAG_commitSet {V : Type*} [LinearOrder V]
    (L : LinkingSchemeGraph V) (n : ℕ) :
    L.toTPAG.commitSet n = {L.digestVertex n} :=
  rfl

/-- Certificate vertex set of `L.toTPAG`. -/
theorem LinkingSchemeGraph.toTPAG_certificateVertices {V : Type*} [LinearOrder V]
    (L : LinkingSchemeGraph V) (len_s len_t : ℕ) :
    L.toTPAG.certificateVertices len_s len_t = L.certificateVertices len_s len_t :=
  rfl

/-- Linking Scheme digest, certificate, and verification functions (repaired with `d_s` check)
obtained via `LinkingSchemeGraph.toTPAG` (Definition 5, `main.tex:536–544`). -/
@[expose] def linkingDigest {V U : Type*} [LinearOrder V] (L : LinkingSchemeGraph V)
    (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool)
    (h_len : ∀ x, (h x).length = k) (s : List U) : List Bool :=
  tpasDigest L.toTPAG enc k h h_len s

/-- Prefix certificate function of a Linking Scheme (Definition 5, `main.tex:543`). -/
@[expose] def linkingCertify {V U : Type*} [LinearOrder V] (L : LinkingSchemeGraph V)
    (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool)
    (h_len : ∀ x, (h x).length = k) (s t : List U) : List Bool :=
  tpasCertify L.toTPAG enc k h h_len s t

/-- Repaired verification function of a Linking Scheme checking `p'(digest_vertex len_s) = d_s`
(Definition 5, `main.tex:543`). -/
@[expose] def linkingVerify {V : Type*} [LinearOrder V] (L : LinkingSchemeGraph V)
    (k : ℕ) (h : List Bool → List Bool)
    (d_s d_t p : List Bool) (len_s len_t : ℕ) : Bool :=
  tpasVerify L.toTPAG k h d_s d_t p len_s len_t

/-- `tpasDigest` on the empty sequence returns `h []`. -/
theorem tpasDigest_nil {V U : Type*} [LinearOrder V] (G : TPAG V) (enc : U ↪ List Bool)
    (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k) :
    tpasDigest G enc k h h_len [] = h [] := by
  simp [tpasDigest]

/-- `tpasDigest` on a nonempty sequence returns the label of `digestVertex s.length`. -/
theorem tpasDigest_of_pos {V U : Type*} [LinearOrder V] (G : TPAG V) (enc : U ↪ List Bool)
    (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    {s : List U} (hs : s.length ≠ 0) :
    tpasDigest G enc k h h_len s =
      (sequenceGraph G.dag G.sinkEmbed enc k h h_len s).label (G.digestVertex s.length) := by
  simp [tpasDigest, hs]

/-- `tpasCertify` when `1 ≤ s.length < t.length`. -/
theorem tpasCertify_of_lt {V U : Type*} [LinearOrder V] (G : TPAG V) (enc : U ↪ List Bool)
    (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    {s t : List U} (hs : 1 ≤ s.length) (hlt : s.length < t.length) :
    tpasCertify G enc k h h_len s t =
      encodeLabeling (sortedSeq (G.dag.outNbhdFinset (G.certificateVertices s.length t.length)))
        (sequenceGraph G.dag G.sinkEmbed enc k h h_len t).label := by
  simp [tpasCertify, hs, hlt]

/-- `tpasCertify` returns `[]` when `s.length = 0` or `t.length ≤ s.length`. -/
theorem tpasCertify_eq_nil_of_not_lt {V U : Type*} [LinearOrder V] (G : TPAG V)
    (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    {s t : List U} (hnot : ¬ (1 ≤ s.length ∧ s.length < t.length)) :
    tpasCertify G enc k h h_len s t = [] := by
  simp [tpasCertify, hnot]

/-- `tpasVerify` characterization when `len_s = 0` and `len_t = 0`. -/
theorem tpasVerify_zero_zero {V : Type*} [LinearOrder V] (G : TPAG V)
    (k : ℕ) (h : List Bool → List Bool) (d_s d_t p : List Bool) :
    tpasVerify G k h d_s d_t p 0 0 = true ↔ d_s = h [] ∧ d_t = h [] ∧ p = [] := by
  simp [tpasVerify]

/-- `tpasVerify` characterization when `len_s = 0` and `len_t ≠ 0`. -/
theorem tpasVerify_zero_of_ne {V : Type*} [LinearOrder V] (G : TPAG V)
    (k : ℕ) (h : List Bool → List Bool) (d_s d_t p : List Bool) {len_t : ℕ}
    (ht : len_t ≠ 0) :
    tpasVerify G k h d_s d_t p 0 len_t = true ↔ d_s = h [] ∧ p = [] := by
  simp [tpasVerify, ht]

/-- `tpasVerify` characterization when `1 ≤ len_s` and `len_s = len_t`. -/
theorem tpasVerify_of_eq {V : Type*} [LinearOrder V] (G : TPAG V)
    (k : ℕ) (h : List Bool → List Bool) (d_s d_t p : List Bool) {n : ℕ} (hn : n ≠ 0) :
    tpasVerify G k h d_s d_t p n n = true ↔ d_s = d_t ∧ p = [] := by
  simp [tpasVerify, hn]

/-- `tpasVerify` characterization when `1 ≤ len_s < len_t`. -/
theorem tpasVerify_of_lt {V : Type*} [LinearOrder V] (G : TPAG V)
    (k : ℕ) (h : List Bool → List Bool) (d_s d_t p : List Bool)
    {len_s len_t : ℕ} (hs : 1 ≤ len_s) (hlt : len_s < len_t) :
    tpasVerify G k h d_s d_t p len_s len_t = true ↔
      let P := G.certificateVertices len_s len_t
      let outP := G.dag.outNbhdFinset P
      let L := sortedSeq outP
      p.length = L.length * k ∧
        evalLabel G.dag outP (parseLabeling L k p) h (G.digestVertex len_t) = d_t ∧
        evalLabel G.dag (G.commitSet len_s) (parseLabeling L k p) h (G.digestVertex len_s) =
          d_s := by
  have hs0 : len_s ≠ 0 := by omega
  have hne : len_s ≠ len_t := by omega
  simp only [tpasVerify, hs0, ↓reduceIte, hne, hlt]
  split_ifs with hlen
  · simp [hlen]
  · simp only [false_iff, not_and]
    exact fun h => (hlen h).elim

/-- `tpasVerify` returns `false` whenever `len_t < len_s`. -/
theorem tpasVerify_of_gt {V : Type*} [LinearOrder V] (G : TPAG V)
    (k : ℕ) (h : List Bool → List Bool) (d_s d_t p : List Bool)
    {len_s len_t : ℕ} (hgt : len_t < len_s) :
    tpasVerify G k h d_s d_t p len_s len_t = false := by
  have hs0 : len_s ≠ 0 := by omega
  have hne : len_s ≠ len_t := by omega
  have hnotlt : ¬ len_s < len_t := by omega
  simp [tpasVerify, hs0, hne, hnotlt]

/-- `linkingVerifyLiteral` characterization when `1 ≤ len_s < len_t`. -/
theorem linkingVerifyLiteral_of_lt {V : Type*} [LinearOrder V] (L : LinkingSchemeGraph V)
    (k : ℕ) (h : List Bool → List Bool) (d_s d_t p : List Bool)
    {len_s len_t : ℕ} (hs : 1 ≤ len_s) (hlt : len_s < len_t) :
    linkingVerifyLiteral L k h d_s d_t p len_s len_t = true ↔
      let P := L.certificateVertices len_s len_t
      let outP := L.dag.outNbhdFinset P
      let seqL := sortedSeq outP
      p.length = seqL.length * k ∧
        evalLabel L.dag outP (parseLabeling seqL k p) h (L.digestVertex len_t) = d_t := by
  simp only [linkingVerifyLiteral, hs, hlt, and_self, ↓reduceIte]
  split_ifs with hlen
  · simp [hlen]
  · simp only [false_iff, not_and]
    exact fun h => (hlen h).elim

/-- `verifyIdentifier` characterization when `1 ≤ i`. -/
theorem verifyIdentifier_of_pos {V U : Type*} [LinearOrder V] {G : TPAG V}
    (spec : IdentifierSpec G) (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool)
    (x : U) (d idProof : List Bool) {i : ℕ} (hi : 1 ≤ i) :
    verifyIdentifier spec enc k h x d idProof i = true ↔
      let outP := G.dag.outNbhdFinset (spec.idPaths i)
      let L := sortedSeq outP
      idProof.length = L.length * k ∧
        evalLabel G.dag outP (parseLabeling L k idProof) h (G.digestVertex i) = d ∧
        parseLabeling L k idProof (G.sinkEmbed i) = h (enc x) := by
  simp only [verifyIdentifier, hi, ↓reduceIte]
  split_ifs with hlen
  · simp [hlen]
  · simp only [false_iff, not_and]
    exact fun h => (hlen h).elim

/-- `makeIdentifier` unfolds to encoding the sequence-graph labels on
`outNbhdFinset (idPaths i)`. -/
theorem makeIdentifier_eq_encode {V U : Type*} [LinearOrder V] {G : TPAG V}
    (spec : IdentifierSpec G) (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool)
    (h_len : ∀ x, (h x).length = k) (s : List U) (i : ℕ) :
    makeIdentifier spec enc k h h_len s i =
      encodeLabeling (sortedSeq (G.dag.outNbhdFinset (spec.idPaths i)))
        (sequenceGraph G.dag G.sinkEmbed enc k h h_len s).label := by
  unfold makeIdentifier
  rfl

/-- `sequenceGraph` label at an embedded sink `sinkEmbed i` (`1 ≤ i ≤ s.length`). -/
theorem sequenceGraph_label_sink {V U : Type*} [LinearOrder V] (D : FiniteOutDAG V)
    {sinkEmbed : ℕ → V} (hinj : Set.InjOn sinkEmbed {n : ℕ | 1 ≤ n})
    (hsink : ∀ n, 1 ≤ n → IsSink D.graph (sinkEmbed n))
    (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool) (h_len : ∀ x, (h x).length = k)
    (s : List U) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ s.length) :
    (sequenceGraph D sinkEmbed enc k h h_len s).label (sinkEmbed i) =
      h (enc (s[i - 1]'(by omega))) := by
  rw [(sequenceGraph D sinkEmbed enc k h h_len s).label_of_sink (hsink i hi1)]
  exact sequenceSinkLabel_apply hinj enc h s hi1 hi2

/-- `verifyTimestamp` characterization as the conjunction of prefix and identifier checks. -/
theorem verifyTimestamp_eq_true_iff {V U : Type*} [LinearOrder V] {G : TPAG V}
    (spec : IdentifierSpec G) (enc : U ↪ List Bool) (k : ℕ) (h : List Bool → List Bool)
    (x y : U) (d_s d_t cert id_s id_t : List Bool) (len_s len_t : ℕ) :
    verifyTimestamp spec enc k h x y d_s d_t cert id_s id_t len_s len_t = true ↔
      tpasVerify G k h d_s d_t cert len_s len_t = true ∧
        verifyIdentifier spec enc k h x d_s id_s len_s = true ∧
        verifyIdentifier spec enc k h y d_t id_t len_t = true := by
  simp only [verifyTimestamp, Bool.and_eq_true, and_assoc]

end Papers.arxiv_2308_13836
