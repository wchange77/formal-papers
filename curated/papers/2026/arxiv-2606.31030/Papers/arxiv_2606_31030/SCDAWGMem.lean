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

public import Papers.arxiv_2606_31030.CDAWGGrammarMem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Flat `O(ē_T)`-Space Word-RAM Layout for the Symmetric CDAWG (`SCDAWGIndex`)

This module extends the `O(e_T)`-space `CDAWGIndex` (`CDAWGGrammarMem.lean`) with Compressed
Sparse Row (CSR) adjacency arrays for both right-edges (`E_R`, size `e_T`) and left-edges
(`E_L`, size `e_{T^rev}`) of `SCDAWG(S)`, occupying `≤ 227 * ē_T + 105` static word-RAM words
(`O(ē_T)` space, without storing `T`). Both Algorithm 1 (`ContextualListing.lean`, Theorem 1)
and Algorithm 2 (`ContextualEnumerator.lean`, Theorem 2) operate directly on this layout.

## Main definitions

* `Papers.arxiv_2606_31030.Contextual.csrRightEdges`, `csrLeftEdges`: CSR-ordered right- and
  left-edge lists matching `rightEdgesFrom` and `leftEdgesFrom`.
* `Papers.arxiv_2606_31030.Contextual.rCsrStart`, `lCsrStart`: CSR prefix-sum offsets per node.
* `Papers.arxiv_2606_31030.Contextual.SCDAWGIndex`, `Rep`, `writeMem`: `O(ē_T)`-space SCDAWG
  word-RAM index and serializer.

## Main results

* `Papers.arxiv_2606_31030.Contextual.SCDAWGIndex.exists_index`: unconditional existence under
  standard word-RAM bounds.
* `Papers.arxiv_2606_31030.Contextual.SCDAWGIndex.span_le`: static space
  `≤ 227 * ē_T + 105`.
* `Papers.arxiv_2606_31030.Contextual.SCDAWGIndex.rep_writeMem`, `writeMem_fits`: verified RAM
  realization.
-/

public section

namespace Papers.arxiv_2606_31030.Contextual

open Cslib.WordRAM Finset
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.DistPred
open Papers.arxiv_2606_31030.CDAWGGrammar

/-! ## Section 1: CSR right- and left-edge arrays -/

/-- CSR-ordered right-edge list `(Fin V).flatMap rightEdgesFrom`. -/
@[expose] def csrRightEdges (S : List ℕ) (sentinel : ℕ) :
    List (RightEdge (numNodes S sentinel)) :=
  (List.finRange (numNodes S sentinel)).flatMap (rightEdgesFrom S sentinel)

/-- CSR-ordered left-edge list `(Fin V).flatMap leftEdgesFrom`. -/
@[expose] def csrLeftEdges (S : List ℕ) (sentinel : ℕ) :
    List (LeftEdge (numNodes S sentinel)) :=
  (List.finRange (numNodes S sentinel)).flatMap (leftEdgesFrom S sentinel)

/-- Starting CSR index of node `k`'s outgoing right-edges (`0 ≤ k ≤ numNodes`). -/
@[expose] def rCsrStart (S : List ℕ) (sentinel : ℕ) (k : ℕ) : ℕ :=
  (((List.finRange (numNodes S sentinel)).take k).map
    (fun u => (rightEdgesFrom S sentinel u).length)).sum

/-- Starting CSR index of node `k`'s outgoing left-edges (`0 ≤ k ≤ numNodes`). -/
@[expose] def lCsrStart (S : List ℕ) (sentinel : ℕ) (k : ℕ) : ℕ :=
  (((List.finRange (numNodes S sentinel)).take k).map
    (fun v => (leftEdgesFrom S sentinel v).length)).sum

private theorem flatMap_finRange_length {N : ℕ} {α : Type*} (f : Fin N → List α) :
    ((List.finRange N).flatMap f).length = ∑ u : Fin N, (f u).length := by
  rw [List.length_flatMap, ← Fin.sum_univ_def]

theorem csrRightEdges_length (S : List ℕ) (sentinel : ℕ) :
    (csrRightEdges S sentinel).length = eRight S sentinel := by
  rw [csrRightEdges, flatMap_finRange_length, ← eRight_eq_sum]

theorem csrLeftEdges_length (S : List ℕ) (sentinel : ℕ) :
    (csrLeftEdges S sentinel).length = eLeft S sentinel := by
  rw [csrLeftEdges, flatMap_finRange_length, ← eLeft_eq_sum]

private theorem csrStart_succ_gen {N : ℕ} {α : Type*} (f : Fin N → List α) (u : Fin N) :
    (((List.finRange N).take (u.val + 1)).map (fun i => (f i).length)).sum =
      (((List.finRange N).take u.val).map (fun i => (f i).length)).sum + (f u).length := by
  have hlt : u.val < (List.finRange N).length := by simp [u.isLt]
  rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton, List.getElem_finRange]
  rfl

private theorem csrStart_le_total_gen {N : ℕ} {α : Type*} (f : Fin N → List α) (k : ℕ) :
    (((List.finRange N).take k).map (fun i => (f i).length)).sum ≤
      ((List.finRange N).flatMap f).length := by
  rw [List.length_flatMap]
  have hsplit : List.finRange N = (List.finRange N).take k ++ (List.finRange N).drop k :=
    (List.take_append_drop k _).symm
  conv_rhs => rw [hsplit, List.map_append, List.sum_append]
  omega

private theorem csr_getElem_gen {N : ℕ} {α : Type*} (f : Fin N → List α) (u : Fin N)
    {j : ℕ} (hj : j < (f u).length)
    (hlt : (((List.finRange N).take u.val).map (fun i => (f i).length)).sum + j <
      ((List.finRange N).flatMap f).length) :
    ((List.finRange N).flatMap f)[(((List.finRange N).take u.val).map
      (fun i => (f i).length)).sum + j]'hlt = (f u)[j]'hj := by
  have hlt_u : u.val < (List.finRange N).length := by simp [u.isLt]
  have hsplit : List.finRange N =
      (List.finRange N).take u.val ++ [u] ++ (List.finRange N).drop (u.val + 1) := by
    have h1 := (List.take_append_drop (u.val + 1) (List.finRange N)).symm
    rw [List.take_succ_eq_append_getElem hlt_u, List.getElem_finRange] at h1
    exact h1
  have hfm : (List.finRange N).flatMap f =
      ((List.finRange N).take u.val).flatMap f ++ (f u ++
        ((List.finRange N).drop (u.val + 1)).flatMap f) := by
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append, List.append_assoc]
  have hlen_pref : (((List.finRange N).take u.val).flatMap f).length =
      (((List.finRange N).take u.val).map (fun i => (f i).length)).sum :=
    List.length_flatMap
  have hget : ((List.finRange N).flatMap f)[(((List.finRange N).take u.val).map
      (fun i => (f i).length)).sum + j]? = some ((f u)[j]'hj) := by
    rw [hfm, List.getElem?_append_right (by omega), hlen_pref, Nat.add_sub_cancel_left,
      List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
  exact hget

theorem rCsrStart_succ (S : List ℕ) (sentinel : ℕ) (u : Fin (numNodes S sentinel)) :
    rCsrStart S sentinel (u.val + 1) =
      rCsrStart S sentinel u.val + (rightEdgesFrom S sentinel u).length :=
  csrStart_succ_gen (rightEdgesFrom S sentinel) u

theorem lCsrStart_succ (S : List ℕ) (sentinel : ℕ) (v : Fin (numNodes S sentinel)) :
    lCsrStart S sentinel (v.val + 1) =
      lCsrStart S sentinel v.val + (leftEdgesFrom S sentinel v).length :=
  csrStart_succ_gen (leftEdgesFrom S sentinel) v

theorem rCsrStart_le_eRight (S : List ℕ) (sentinel k : ℕ) :
    rCsrStart S sentinel k ≤ eRight S sentinel := by
  rw [← csrRightEdges_length]; exact csrStart_le_total_gen (rightEdgesFrom S sentinel) k

theorem lCsrStart_le_eLeft (S : List ℕ) (sentinel k : ℕ) :
    lCsrStart S sentinel k ≤ eLeft S sentinel := by
  rw [← csrLeftEdges_length]; exact csrStart_le_total_gen (leftEdgesFrom S sentinel) k

theorem csrRightEdges_getElem_csr (S : List ℕ) (sentinel : ℕ)
    (u : Fin (numNodes S sentinel)) {j : ℕ} (hj : j < (rightEdgesFrom S sentinel u).length) :
    (csrRightEdges S sentinel)[rCsrStart S sentinel u.val + j]'(by
      rw [csrRightEdges_length]
      have h1 := rCsrStart_succ S sentinel u
      have h2 := rCsrStart_le_eRight S sentinel (u.val + 1); omega) =
      (rightEdgesFrom S sentinel u)[j]'hj :=
  csr_getElem_gen (rightEdgesFrom S sentinel) u hj _

theorem csrLeftEdges_getElem_csr (S : List ℕ) (sentinel : ℕ)
    (v : Fin (numNodes S sentinel)) {j : ℕ} (hj : j < (leftEdgesFrom S sentinel v).length) :
    (csrLeftEdges S sentinel)[lCsrStart S sentinel v.val + j]'(by
      rw [csrLeftEdges_length]
      have h1 := lCsrStart_succ S sentinel v
      have h2 := lCsrStart_le_eLeft S sentinel (v.val + 1); omega) =
      (leftEdgesFrom S sentinel v)[j]'hj :=
  csr_getElem_gen (leftEdgesFrom S sentinel) v hj _

/-! ## Section 2: `SCDAWGIndex` structure, space bound, and flat RAM layout -/

/-- Static `O(ē_T)`-space SCDAWG index combining `CDAWGIndex` with CSR right- and left-edge
adjacency arrays. -/
structure SCDAWGIndex (w : ℕ) (S : List ℕ) (sentinel : ℕ)
    (hno : sentinel ∉ S) (hpos : 0 < S.length) where
  /-- Embedded `O(e_T)`-space CDAWG blind-search and grammar-verification index. -/
  cdawgIdx : CDAWGIndex w S sentinel hno hpos

namespace SCDAWGIndex

variable {w : ℕ} {S : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}

/-- Unconditional existence of `SCDAWGIndex` under standard word-RAM assumptions. -/
theorem exists_index (hw : 4 ≤ w) (h6 : 6 * eRight S sentinel ≤ 2 ^ w)
    (hSfit : ∀ c ∈ S, Fits w c) (hSentFit : Fits w sentinel) :
    Nonempty (SCDAWGIndex w S sentinel hno hpos) := by
  obtain ⟨cidx⟩ := CDAWGIndex.exists_index (hno := hno) (hpos := hpos) hw h6 hSfit hSentFit
  exact ⟨⟨cidx⟩⟩

/-- Number of header words in `SCDAWGIndex`. -/
@[expose] def headerSize : ℕ := 16

/-- Base address of the SCDAWG node-length array `|ℓ(u)|`. -/
@[expose] def nodeLenBase (base : ℕ) : ℕ := base + headerSize
/-- Base address of the SCDAWG node-occurrence array `nodeOcc u`. -/
@[expose] def nodeOccBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  nodeLenBase base + numNodes S sentinel
/-- Base address of the right-edge CSR row-offset array `rCsrStart`. -/
@[expose] def rStartBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  nodeOccBase S sentinel base + numNodes S sentinel
/-- Base address of the right-edge CSR destination array. -/
@[expose] def rEdgeDstBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  rStartBase S sentinel base + (numNodes S sentinel + 1)
/-- Base address of the right-edge CSR label-length array. -/
@[expose] def rEdgeLenBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  rEdgeDstBase S sentinel base + eRight S sentinel
/-- Base address of the right-edge CSR occurrence array. -/
@[expose] def rEdgeOccBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  rEdgeLenBase S sentinel base + eRight S sentinel
/-- Base address of the left-edge CSR row-offset array `lCsrStart`. -/
@[expose] def lStartBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  rEdgeOccBase S sentinel base + eRight S sentinel
/-- Base address of the left-edge CSR destination array. -/
@[expose] def lEdgeDstBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  lStartBase S sentinel base + (numNodes S sentinel + 1)
/-- Base address of the left-edge CSR label-length array. -/
@[expose] def lEdgeLenBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  lEdgeDstBase S sentinel base + eLeft S sentinel
/-- Base address of the left-edge CSR occurrence array. -/
@[expose] def lEdgeOccBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  lEdgeLenBase S sentinel base + eLeft S sentinel
/-- Base address of the embedded `CDAWGIndex` blind-search structure. -/
@[expose] def cdawgBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  lEdgeOccBase S sentinel base + eLeft S sentinel

/-- Total word span of `SCDAWGIndex`. -/
@[expose] def span (idx : SCDAWGIndex w S sentinel hno hpos) : ℕ :=
  headerSize + 4 * numNodes S sentinel + 2 + 3 * eRight S sentinel +
    3 * eLeft S sentinel + idx.cdawgIdx.span

/-- **Linear `O(ē_T)` static space bound**: `SCDAWGIndex` occupies
`≤ 227 * ē_T + 105` words. -/
theorem span_le (idx : SCDAWGIndex w S sentinel hno hpos) :
    idx.span ≤ 227 * eBar S sentinel + 105 := by
  have hV := numNodes_le_eRight hno hpos
  have hC := idx.cdawgIdx.span_le
  rw [eBar_eq]
  unfold span headerSize
  omega

/-- Flat word-RAM memory representation predicate for `SCDAWGIndex`. -/
structure Rep (idx : SCDAWGIndex w S sentinel hno hpos)
    (base : ℕ) (mem : ℕ → ℕ) : Prop where
  hdr0 : mem base = cdawgBase S sentinel base
  hdr1 : mem (base + 1) = (sinkNode S sentinel).val
  hdr2 : mem (base + 2) = nodeLenBase base
  hdr3 : mem (base + 3) = nodeOccBase S sentinel base
  hdr4 : mem (base + 4) = rStartBase S sentinel base
  hdr5 : mem (base + 5) = rEdgeDstBase S sentinel base
  hdr6 : mem (base + 6) = rEdgeLenBase S sentinel base
  hdr7 : mem (base + 7) = rEdgeOccBase S sentinel base
  hdr8 : mem (base + 8) = lStartBase S sentinel base
  hdr9 : mem (base + 9) = lEdgeDstBase S sentinel base
  hdr10 : mem (base + 10) = lEdgeLenBase S sentinel base
  hdr11 : mem (base + 11) = lEdgeOccBase S sentinel base
  nodeLen_rep : ∀ v : Fin (numNodes S sentinel),
    mem (nodeLenBase base + v.val) = (nodeLabel S sentinel v).length
  nodeOcc_rep : ∀ v : Fin (numNodes S sentinel), v ≠ sinkNode S sentinel →
    mem (nodeOccBase S sentinel base + v.val) = nodeOcc S sentinel v
  rStart_rep : ∀ k, k ≤ numNodes S sentinel →
    mem (rStartBase S sentinel base + k) = rCsrStart S sentinel k
  rEdgeDst_rep : ∀ i (hi : i < eRight S sentinel),
    mem (rEdgeDstBase S sentinel base + i) =
      ((csrRightEdges S sentinel)[i]'(by rw [csrRightEdges_length]; exact hi)).dst.val
  rEdgeLen_rep : ∀ i (hi : i < eRight S sentinel),
    mem (rEdgeLenBase S sentinel base + i) =
      ((csrRightEdges S sentinel)[i]'(by rw [csrRightEdges_length]; exact hi)).label.length
  rEdgeOcc_rep : ∀ i (hi : i < eRight S sentinel),
    mem (rEdgeOccBase S sentinel base + i) =
      ((csrRightEdges S sentinel)[i]'(by rw [csrRightEdges_length]; exact hi)).occPos
  lStart_rep : ∀ k, k ≤ numNodes S sentinel →
    mem (lStartBase S sentinel base + k) = lCsrStart S sentinel k
  lEdgeDst_rep : ∀ i (hi : i < eLeft S sentinel),
    mem (lEdgeDstBase S sentinel base + i) =
      ((csrLeftEdges S sentinel)[i]'(by rw [csrLeftEdges_length]; exact hi)).dst.val
  lEdgeLen_rep : ∀ i (hi : i < eLeft S sentinel),
    mem (lEdgeLenBase S sentinel base + i) =
      ((csrLeftEdges S sentinel)[i]'(by rw [csrLeftEdges_length]; exact hi)).label.length
  lEdgeOcc_rep : ∀ i (hi : i < eLeft S sentinel),
    mem (lEdgeOccBase S sentinel base + i) =
      ((csrLeftEdges S sentinel)[i]'(by rw [csrLeftEdges_length]; exact hi)).occPos
  cdawg_rep : idx.cdawgIdx.Rep (cdawgBase S sentinel base) mem

/-- Contiguous layout equations and span identity for all sub-regions of `SCDAWGIndex`. -/
theorem layout_eqs (idx : SCDAWGIndex w S sentinel hno hpos) (base : ℕ) :
    nodeLenBase base = base + 16 ∧
    nodeOccBase S sentinel base = nodeLenBase base + numNodes S sentinel ∧
    rStartBase S sentinel base = nodeOccBase S sentinel base + numNodes S sentinel ∧
    rEdgeDstBase S sentinel base = rStartBase S sentinel base + (numNodes S sentinel + 1) ∧
    rEdgeLenBase S sentinel base = rEdgeDstBase S sentinel base + eRight S sentinel ∧
    rEdgeOccBase S sentinel base = rEdgeLenBase S sentinel base + eRight S sentinel ∧
    lStartBase S sentinel base = rEdgeOccBase S sentinel base + eRight S sentinel ∧
    lEdgeDstBase S sentinel base = lStartBase S sentinel base + (numNodes S sentinel + 1) ∧
    lEdgeLenBase S sentinel base = lEdgeDstBase S sentinel base + eLeft S sentinel ∧
    lEdgeOccBase S sentinel base = lEdgeLenBase S sentinel base + eLeft S sentinel ∧
    cdawgBase S sentinel base = lEdgeOccBase S sentinel base + eLeft S sentinel ∧
    cdawgBase S sentinel base + idx.cdawgIdx.span = base + idx.span := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold cdawgBase lEdgeOccBase lEdgeLenBase lEdgeDstBase lStartBase rEdgeOccBase rEdgeLenBase
    rEdgeDstBase rStartBase nodeOccBase nodeLenBase span headerSize
  omega

/-- Frame invariance for `SCDAWGIndex.Rep`. -/
theorem Rep.congr {idx : SCDAWGIndex w S sentinel hno hpos} {base : ℕ}
    {mem₁ mem₂ : ℕ → ℕ} (h : idx.Rep base mem₁)
    (heq : ∀ a, base ≤ a → a < base + idx.span → mem₂ a = mem₁ a) :
    idx.Rep base mem₂ := by
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ := idx.layout_eqs base
  refine ⟨(heq _ (by omega) (by omega)).trans h.hdr0,
    (heq _ (by omega) (by omega)).trans h.hdr1,
    (heq _ (by omega) (by omega)).trans h.hdr2,
    (heq _ (by omega) (by omega)).trans h.hdr3,
    (heq _ (by omega) (by omega)).trans h.hdr4,
    (heq _ (by omega) (by omega)).trans h.hdr5,
    (heq _ (by omega) (by omega)).trans h.hdr6,
    (heq _ (by omega) (by omega)).trans h.hdr7,
    (heq _ (by omega) (by omega)).trans h.hdr8,
    (heq _ (by omega) (by omega)).trans h.hdr9,
    (heq _ (by omega) (by omega)).trans h.hdr10,
    (heq _ (by omega) (by omega)).trans h.hdr11,
    fun v => (heq _ (by omega) (by have := v.isLt; omega)).trans (h.nodeLen_rep v),
    fun v hv => (heq _ (by omega) (by have := v.isLt; omega)).trans (h.nodeOcc_rep v hv),
    fun k hk => (heq _ (by omega) (by omega)).trans (h.rStart_rep k hk),
    fun i hi => (heq _ (by omega) (by omega)).trans (h.rEdgeDst_rep i hi),
    fun i hi => (heq _ (by omega) (by omega)).trans (h.rEdgeLen_rep i hi),
    fun i hi => (heq _ (by omega) (by omega)).trans (h.rEdgeOcc_rep i hi),
    fun k hk => (heq _ (by omega) (by omega)).trans (h.lStart_rep k hk),
    fun i hi => (heq _ (by omega) (by omega)).trans (h.lEdgeDst_rep i hi),
    fun i hi => (heq _ (by omega) (by omega)).trans (h.lEdgeLen_rep i hi),
    fun i hi => (heq _ (by omega) (by omega)).trans (h.lEdgeOcc_rep i hi),
    h.cdawg_rep.congr (fun a ha1 ha2 => heq a (by omega) (by omega))⟩

/-! ## Section 3: Flat RAM serializer (`writeMem`) -/

private def headerWords (S : List ℕ) (sentinel base : ℕ) : List ℕ :=
  [cdawgBase S sentinel base, (sinkNode S sentinel).val,
   nodeLenBase base, nodeOccBase S sentinel base,
   rStartBase S sentinel base, rEdgeDstBase S sentinel base,
   rEdgeLenBase S sentinel base, rEdgeOccBase S sentinel base,
   lStartBase S sentinel base, lEdgeDstBase S sentinel base,
   lEdgeLenBase S sentinel base, lEdgeOccBase S sentinel base,
   0, 0, 0, 0]

/-- Serialize `SCDAWGIndex` into flat word-RAM memory `[base, base + idx.span)`. -/
noncomputable def writeMem (idx : SCDAWGIndex w S sentinel hno hpos) (base : ℕ)
    (mem : ℕ → ℕ) : ℕ → ℕ :=
  let m0 := writeRange base (headerWords S sentinel base) mem
  let m1 := writeRange (nodeLenBase base)
    ((List.finRange (numNodes S sentinel)).map fun v => (nodeLabel S sentinel v).length) m0
  let m2 := writeRange (nodeOccBase S sentinel base)
    ((List.finRange (numNodes S sentinel)).map fun v =>
      if v = sinkNode S sentinel then 0 else nodeOcc S sentinel v) m1
  let m3 := writeRange (rStartBase S sentinel base)
    ((List.range (numNodes S sentinel + 1)).map (rCsrStart S sentinel)) m2
  let m4 := writeRange (rEdgeDstBase S sentinel base)
    ((csrRightEdges S sentinel).map fun e => e.dst.val) m3
  let m5 := writeRange (rEdgeLenBase S sentinel base)
    ((csrRightEdges S sentinel).map fun e => e.label.length) m4
  let m6 := writeRange (rEdgeOccBase S sentinel base)
    ((csrRightEdges S sentinel).map fun e => e.occPos) m5
  let m7 := writeRange (lStartBase S sentinel base)
    ((List.range (numNodes S sentinel + 1)).map (lCsrStart S sentinel)) m6
  let m8 := writeRange (lEdgeDstBase S sentinel base)
    ((csrLeftEdges S sentinel).map fun e => e.dst.val) m7
  let m9 := writeRange (lEdgeLenBase S sentinel base)
    ((csrLeftEdges S sentinel).map fun e => e.label.length) m8
  let m10 := writeRange (lEdgeOccBase S sentinel base)
    ((csrLeftEdges S sentinel).map fun e => e.occPos) m9
  idx.cdawgIdx.writeMem (cdawgBase S sentinel base) m10

/-- `writeMem` preserves all memory outside `[base, base + idx.span)`. -/
theorem writeMem_outside (idx : SCDAWGIndex w S sentinel hno hpos) (base : ℕ)
    (mem : ℕ → ℕ) {a : ℕ} (ha : a < base ∨ base + idx.span ≤ a) :
    idx.writeMem base mem a = mem a := by
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ := idx.layout_eqs base
  have hlenR := csrRightEdges_length S sentinel
  have hlenL := csrLeftEdges_length S sentinel
  unfold writeMem
  rw [CDAWGIndex.writeMem_outside _ _ _ (by rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [List.length_map, hlenL]; rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [List.length_map, hlenL]; rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [List.length_map, hlenL]; rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [List.length_map,
      List.length_range]; rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [List.length_map, hlenR]; rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [List.length_map, hlenR]; rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [List.length_map, hlenR]; rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [List.length_map,
      List.length_range]; rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [List.length_map,
      List.length_finRange]; rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [List.length_map,
      List.length_finRange]; rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [headerWords, List.length_cons, List.length_nil]
    rcases ha with h | h <;> [left; right] <;> omega)]

/-- `writeMem` establishes `SCDAWGIndex.Rep base`. -/
theorem rep_writeMem (idx : SCDAWGIndex w S sentinel hno hpos) (base : ℕ) (mem : ℕ → ℕ) :
    idx.Rep base (idx.writeMem base mem) := by
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, _⟩ := idx.layout_eqs base
  have hlenR := csrRightEdges_length S sentinel
  have hlenL := csrLeftEdges_length S sentinel
  unfold writeMem; dsimp only
  set l0 := headerWords S sentinel base
  set m0 := writeRange base l0 mem
  set l1 := (List.finRange (numNodes S sentinel)).map fun v => (nodeLabel S sentinel v).length
  set m1 := writeRange (nodeLenBase base) l1 m0
  set l2 := (List.finRange (numNodes S sentinel)).map fun v =>
    if v = sinkNode S sentinel then 0 else nodeOcc S sentinel v
  set m2 := writeRange (nodeOccBase S sentinel base) l2 m1
  set l3 := (List.range (numNodes S sentinel + 1)).map (rCsrStart S sentinel)
  set m3 := writeRange (rStartBase S sentinel base) l3 m2
  set l4 := (csrRightEdges S sentinel).map fun e => e.dst.val
  set m4 := writeRange (rEdgeDstBase S sentinel base) l4 m3
  set l5 := (csrRightEdges S sentinel).map fun e => e.label.length
  set m5 := writeRange (rEdgeLenBase S sentinel base) l5 m4
  set l6 := (csrRightEdges S sentinel).map fun e => e.occPos
  set m6 := writeRange (rEdgeOccBase S sentinel base) l6 m5
  set l7 := (List.range (numNodes S sentinel + 1)).map (lCsrStart S sentinel)
  set m7 := writeRange (lStartBase S sentinel base) l7 m6
  set l8 := (csrLeftEdges S sentinel).map fun e => e.dst.val
  set m8 := writeRange (lEdgeDstBase S sentinel base) l8 m7
  set l9 := (csrLeftEdges S sentinel).map fun e => e.label.length
  set m9 := writeRange (lEdgeLenBase S sentinel base) l9 m8
  set l10 := (csrLeftEdges S sentinel).map fun e => e.occPos
  set m10 := writeRange (lEdgeOccBase S sentinel base) l10 m9
  have hbelow10 : ∀ a, a < lEdgeOccBase S sentinel base →
      idx.cdawgIdx.writeMem (cdawgBase S sentinel base) m10 a = m9 a := fun a ha => by
    rw [CDAWGIndex.writeMem_outside _ _ _ (Or.inl (by omega))]
    exact writeRange_outside _ _ _ (Or.inl ha)
  have hbelow9 : ∀ a, a < lEdgeLenBase S sentinel base →
      idx.cdawgIdx.writeMem (cdawgBase S sentinel base) m10 a = m8 a := fun a ha =>
    (hbelow10 a (by omega)).trans (writeRange_outside _ _ _ (Or.inl ha))
  have hbelow8 : ∀ a, a < lEdgeDstBase S sentinel base →
      idx.cdawgIdx.writeMem (cdawgBase S sentinel base) m10 a = m7 a := fun a ha =>
    (hbelow9 a (by omega)).trans (writeRange_outside _ _ _ (Or.inl ha))
  have hbelow7 : ∀ a, a < lStartBase S sentinel base →
      idx.cdawgIdx.writeMem (cdawgBase S sentinel base) m10 a = m6 a := fun a ha =>
    (hbelow8 a (by omega)).trans (writeRange_outside _ _ _ (Or.inl ha))
  have hbelow6 : ∀ a, a < rEdgeOccBase S sentinel base →
      idx.cdawgIdx.writeMem (cdawgBase S sentinel base) m10 a = m5 a := fun a ha =>
    (hbelow7 a (by omega)).trans (writeRange_outside _ _ _ (Or.inl ha))
  have hbelow5 : ∀ a, a < rEdgeLenBase S sentinel base →
      idx.cdawgIdx.writeMem (cdawgBase S sentinel base) m10 a = m4 a := fun a ha =>
    (hbelow6 a (by omega)).trans (writeRange_outside _ _ _ (Or.inl ha))
  have hbelow4 : ∀ a, a < rEdgeDstBase S sentinel base →
      idx.cdawgIdx.writeMem (cdawgBase S sentinel base) m10 a = m3 a := fun a ha =>
    (hbelow5 a (by omega)).trans (writeRange_outside _ _ _ (Or.inl ha))
  have hbelow3 : ∀ a, a < rStartBase S sentinel base →
      idx.cdawgIdx.writeMem (cdawgBase S sentinel base) m10 a = m2 a := fun a ha =>
    (hbelow4 a (by omega)).trans (writeRange_outside _ _ _ (Or.inl ha))
  have hbelow2 : ∀ a, a < nodeOccBase S sentinel base →
      idx.cdawgIdx.writeMem (cdawgBase S sentinel base) m10 a = m1 a := fun a ha =>
    (hbelow3 a (by omega)).trans (writeRange_outside _ _ _ (Or.inl ha))
  have hbelow1 : ∀ a, a < nodeLenBase base →
      idx.cdawgIdx.writeMem (cdawgBase S sentinel base) m10 a = m0 a := fun a ha =>
    (hbelow2 a (by omega)).trans (writeRange_outside _ _ _ (Or.inl ha))
  have hhdr : ∀ k (hk : k < 16),
      idx.cdawgIdx.writeMem (cdawgBase S sentinel base) m10 (base + k) =
        l0[k]'(by simp [l0, headerWords, hk]) := fun k hk => by
    rw [hbelow1 _ (by omega)]
    exact writeRange_get base l0 mem (by simp [l0, headerWords, hk])
  refine ⟨by simpa [l0, headerWords] using hhdr 0 (by omega),
    by simpa [l0, headerWords] using hhdr 1 (by omega),
    by simpa [l0, headerWords] using hhdr 2 (by omega),
    by simpa [l0, headerWords] using hhdr 3 (by omega),
    by simpa [l0, headerWords] using hhdr 4 (by omega),
    by simpa [l0, headerWords] using hhdr 5 (by omega),
    by simpa [l0, headerWords] using hhdr 6 (by omega),
    by simpa [l0, headerWords] using hhdr 7 (by omega),
    by simpa [l0, headerWords] using hhdr 8 (by omega),
    by simpa [l0, headerWords] using hhdr 9 (by omega),
    by simpa [l0, headerWords] using hhdr 10 (by omega),
    by simpa [l0, headerWords] using hhdr 11 (by omega),
    fun v => ?_, fun v hv => ?_, fun k hk => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun k hk => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    idx.cdawgIdx.rep_writeMem (cdawgBase S sentinel base) m10⟩
  · rw [hbelow2 _ (by have := v.isLt; omega)]
    exact (writeRange_get _ l1 m0 (i := v.val) (by simp [l1, v.isLt])).trans
      (by simp only [l1, List.getElem_map, List.getElem_finRange]; rfl)
  · rw [hbelow3 _ (by have := v.isLt; omega)]
    exact (writeRange_get _ l2 m1 (i := v.val) (by simp [l2, v.isLt])).trans
      (by simp only [l2, List.getElem_map, List.getElem_finRange]; exact ite_eq_right hv)
  · rw [hbelow4 _ (by omega)]
    exact (writeRange_get _ l3 m2 (i := k) (by simp [l3]; omega)).trans
      (by simp only [l3, List.getElem_map, List.getElem_range])
  · rw [hbelow5 _ (by omega)]
    exact (writeRange_get _ l4 m3 (i := i) (by simp [l4, hlenR, hi])).trans
      (by simp only [l4, List.getElem_map])
  · rw [hbelow6 _ (by omega)]
    exact (writeRange_get _ l5 m4 (i := i) (by simp [l5, hlenR, hi])).trans
      (by simp only [l5, List.getElem_map])
  · rw [hbelow7 _ (by omega)]
    exact (writeRange_get _ l6 m5 (i := i) (by simp [l6, hlenR, hi])).trans
      (by simp only [l6, List.getElem_map])
  · rw [hbelow8 _ (by omega)]
    exact (writeRange_get _ l7 m6 (i := k) (by simp [l7]; omega)).trans
      (by simp only [l7, List.getElem_map, List.getElem_range])
  · rw [hbelow9 _ (by omega)]
    exact (writeRange_get _ l8 m7 (i := i) (by simp [l8, hlenL, hi])).trans
      (by simp only [l8, List.getElem_map])
  · rw [hbelow10 _ (by omega)]
    exact (writeRange_get _ l9 m8 (i := i) (by simp [l9, hlenL, hi])).trans
      (by simp only [l9, List.getElem_map])
  · rw [CDAWGIndex.writeMem_outside _ _ _ (Or.inl (by omega))]
    exact (writeRange_get _ l10 m9 (i := i) (by simp [l10, hlenL, hi])).trans
      (by simp only [l10, List.getElem_map])

/-- Every word written by `SCDAWGIndex.writeMem` fits in `w` bits. -/
theorem writeMem_fits (hw : 4 ≤ w) (idx : SCDAWGIndex w S sentinel hno hpos) (base : ℕ)
    (mem : ℕ → ℕ) (hmem : ∀ a, Fits w (mem a))
    (harena : Fits w (base + idx.span))
    (hSlen : Fits w (S.length + 1))
    (hSfit : ∀ c ∈ S, Fits w c) (hSentFit : Fits w sentinel) :
    ∀ a, Fits w (idx.writeMem base mem a) := by
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ := idx.layout_eqs base
  have hr_edge_mem : ∀ e ∈ csrRightEdges S sentinel, e ∈ allRightEdges S sentinel := by
    intro e he
    rw [csrRightEdges, List.mem_flatMap] at he
    obtain ⟨u, _, heu⟩ := he
    obtain ⟨hns, c, hc, rfl⟩ := mem_rightEdgesFrom_iff.mp heu
    exact mem_allRightEdges_iff.mpr ⟨u, hns, c, hc, rfl⟩
  have hl_edge_mem : ∀ e ∈ csrLeftEdges S sentinel, e ∈ allLeftEdges S sentinel := by
    intro e he
    rw [csrLeftEdges, List.mem_flatMap] at he
    obtain ⟨v, _, hev⟩ := he
    obtain ⟨hns, c, hc, rfl⟩ := mem_leftEdgesFrom_iff.mp hev
    exact mem_allLeftEdges_iff.mpr ⟨v, hns, c, hc, rfl⟩
  have hredge_fit : ∀ e ∈ csrRightEdges S sentinel,
      e.label.length ≤ S.length + 1 ∧ e.occPos ≤ S.length := by
    intro e he
    obtain ⟨u, hns, c, hc, rfl⟩ := mem_allRightEdges_iff.mp (hr_edge_mem e he)
    have hsp_e := mkRightEdge_spec hno hns hc
    by_cases hs : (mkRightEdge S sentinel u c).dst = sinkNode S sentinel
    · have h1 := hsp_e.2.2.2.1 hs
      have h2 := (mem_occursPos.mp h1.1).1; omega
    · have h1 := hsp_e.2.2.2.2 hs
      have h2 := (mem_occursPos.mp h1.2.2.2.2.2.2).1
      simp only [List.length_append] at h2; omega
  have hledge_fit : ∀ e ∈ csrLeftEdges S sentinel,
      e.label.length ≤ S.length + 1 ∧ e.occPos ≤ S.length := by
    intro e he
    obtain ⟨v, hns, c, hc, rfl⟩ := mem_allLeftEdges_iff.mp (hl_edge_mem e he)
    have hsp_e := mkLeftEdge_spec hno hns hc
    by_cases hs : (mkLeftEdge S sentinel v c).dst = sinkNode S sentinel
    · have h1 := hsp_e.2.2.2.1 hs
      have h2 := (mem_occursPos.mp h1.1).1; omega
    · have h1 := hsp_e.2.2.2.2 hs
      obtain ⟨j, hj, hje⟩ := mem_endPos.mp h1.2.2.2.2.2.2
      have h2 := (mem_occursPos.mp hj).1
      simp only [List.length_append] at h2 hje; omega
  unfold writeMem
  apply CDAWGIndex.writeMem_fits hw hSfit hSentFit hSlen idx.cdawgIdx _ (harena.of_le (by omega))
  apply writeRange_fits
  · apply writeRange_fits
    · apply writeRange_fits
      · apply writeRange_fits
        · apply writeRange_fits
          · apply writeRange_fits
            · apply writeRange_fits
              · apply writeRange_fits
                · apply writeRange_fits
                  · apply writeRange_fits
                    · apply writeRange_fits
                      · exact hmem
                      intro x hx
                      simp only [headerWords, List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      all_goals exact harena.of_le (by omega)
                    · intro x hx
                      rw [List.mem_map] at hx; obtain ⟨v, _, rfl⟩ := hx
                      by_cases hv : v = sinkNode S sentinel
                      · subst hv; rw [nodeLabel_sink]; exact hSlen.of_le (by simp)
                      · have := (mem_occursPos.mp (nodeOcc_mem_occursPos hv)).1
                        exact hSlen.of_le (by omega)
                  · intro x hx
                    rw [List.mem_map] at hx; obtain ⟨v, _, rfl⟩ := hx
                    split_ifs with hv
                    · exact fits_zero w
                    · have := (mem_occursPos.mp (nodeOcc_mem_occursPos hv)).1
                      exact hSlen.of_le (by omega)
                · intro x hx
                  rw [List.mem_map] at hx; obtain ⟨k, _, rfl⟩ := hx
                  exact harena.of_le (by have := rCsrStart_le_eRight S sentinel k; omega)
              · intro x hx
                rw [List.mem_map] at hx; obtain ⟨e, _, rfl⟩ := hx
                exact harena.of_le (by have := e.dst.isLt; omega)
            · intro x hx
              rw [List.mem_map] at hx; obtain ⟨e, he, rfl⟩ := hx
              exact hSlen.of_le (hredge_fit e he).1
          · intro x hx
            rw [List.mem_map] at hx; obtain ⟨e, he, rfl⟩ := hx
            exact hSlen.of_le (by have := (hredge_fit e he).2; omega)
        · intro x hx
          rw [List.mem_map] at hx; obtain ⟨k, _, rfl⟩ := hx
          exact harena.of_le (by have := lCsrStart_le_eLeft S sentinel k; omega)
      · intro x hx
        rw [List.mem_map] at hx; obtain ⟨e, _, rfl⟩ := hx
        exact harena.of_le (by have := e.dst.isLt; omega)
    · intro x hx
      rw [List.mem_map] at hx; obtain ⟨e, he, rfl⟩ := hx
      exact hSlen.of_le (hledge_fit e he).1
  · intro x hx
    rw [List.mem_map] at hx; obtain ⟨e, he, rfl⟩ := hx
    exact hSlen.of_le (by have := (hledge_fit e he).2; omega)

end SCDAWGIndex

end Papers.arxiv_2606_31030.Contextual
