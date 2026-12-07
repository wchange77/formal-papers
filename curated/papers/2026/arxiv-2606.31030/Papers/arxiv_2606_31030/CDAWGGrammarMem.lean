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

public import Papers.arxiv_2606_31030.CDAWGSearch
public import Papers.arxiv_2606_31030.HashTableProg
public import Papers.arxiv_2606_31030.LevelAncestor
public import Papers.arxiv_2606_31030.DistPredMem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Flat `O(e_T)`-Space Word-RAM Layout for the CDAWG Grammar and Blind-Search Index

This module lays out `CDAWG(S)`, its per-node FKS outgoing-edge dictionaries (`HashTable`), its
`≤ 3 * e_T + 1`-node binary SLP (`cdawgSLP`), and its constant-time `LevelAncestor` structure in
a contiguous word-RAM region of `≤ 220 * e_T + 85` words (`O(e_T)` space, without storing `T`).

## Main definitions

* `Papers.arxiv_2606_31030.CDAWGGrammar.rightEdgeEntries`: per-node FKS key-value list mapping
  first edge symbol `c` to `(rightEdgeIdx e, 0)`.
* `Papers.arxiv_2606_31030.CDAWGGrammar.CDAWGIndex`: `O(e_T)`-space descriptor packaging the
  per-node FKS tables.
* `Papers.arxiv_2606_31030.CDAWGGrammar.CDAWGIndex.Rep`, `writeMem`: flat word-RAM layout and
  serializer.

## Main results

* `Papers.arxiv_2606_31030.CDAWGGrammar.CDAWGIndex.exists_index`: unconditional existence under
  standard word-RAM bounds (`4 ≤ w`, `6 * e_T ≤ 2 ^ w`).
* `Papers.arxiv_2606_31030.CDAWGGrammar.CDAWGIndex.span_le`: static space `≤ 220 * e_T + 85`.
* `Papers.arxiv_2606_31030.CDAWGGrammar.CDAWGIndex.rep_writeMem`, `writeMem_fits`: verified RAM
  realization.
-/

public section

namespace Papers.arxiv_2606_31030.CDAWGGrammar

open Cslib.WordRAM Finset
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.FKS
open Papers.arxiv_2606_31030.DistPred
open Papers.arxiv_2606_31030.LevelAncestor

/-! ## Section 1: Per-node FKS entries for outgoing right-edges -/

/-- Outgoing right-edge dictionary entries at node `u`: `(firstChar, rightEdgeIdx e, 0)`. -/
def rightEdgeEntries (S : List ℕ) (sentinel : ℕ) (u : Fin (numNodes S sentinel)) :
    List FKS.Entry :=
  (rightEdgesFrom S sentinel u).map fun e =>
    { key := e.label.headD 0, val1 := rightEdgeIdx S sentinel e, val2 := 0 }

theorem rightEdgeEntries_length (S : List ℕ) (sentinel : ℕ) (u : Fin (numNodes S sentinel)) :
    (rightEdgeEntries S sentinel u).length = (rightEdgesFrom S sentinel u).length := by
  simp [rightEdgeEntries]

private theorem edge_headD_eq {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {u : Fin (numNodes S sentinel)} {c : ℕ}
    (hns : u ≠ sinkNode S sentinel) (hc : c ∈ rightExts S sentinel (nodeLabel S sentinel u)) :
    (mkRightEdge S sentinel u c).label.headD 0 = c := by
  have hsp := mkRightEdge_spec hno hns hc
  have hpos := hsp.2.1
  have h0 := hsp.2.2.1
  cases h : (mkRightEdge S sentinel u c).label with
  | nil => simp [h] at hpos
  | cons a as =>
    simp only [h, List.getElem_cons_zero] at h0
    simpa [List.headD] using h0

theorem rightEdgeEntries_nodup {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (u : Fin (numNodes S sentinel)) :
    ((rightEdgeEntries S sentinel u).map FKS.Entry.key).Nodup := by
  unfold rightEdgeEntries
  rw [List.map_map]
  have hnd_from : (rightEdgesFrom S sentinel u).Nodup := by
    by_cases hs : u = sinkNode S sentinel
    · have hlen : (rightEdgesFrom S sentinel u).length = 0 := by
        have h1 : ∀ e, e ∉ rightEdgesFrom S sentinel u := fun e he =>
          (mem_rightEdgesFrom_iff.mp he).1 hs
        cases h : rightEdgesFrom S sentinel u with
        | nil => rfl
        | cons a as => exact absurd (by simp [h]) (h1 a)
      rw [List.eq_nil_of_length_eq_zero hlen]; exact List.nodup_nil
    · have hset : (rightEdgesFrom S sentinel u).toFinset =
          (rightExts S sentinel (nodeLabel S sentinel u)).image (mkRightEdge S sentinel u) := by
        ext e
        simp only [List.mem_toFinset, Finset.mem_image, mem_rightEdgesFrom_iff, hs, ne_eq,
          not_false_eq_true, true_and]
        exact ⟨fun ⟨c, hc, heq⟩ => ⟨c, hc, heq.symm⟩, fun ⟨c, hc, heq⟩ => ⟨c, hc, heq.symm⟩⟩
      have hcard : (rightEdgesFrom S sentinel u).dedup.length =
          (rightEdgesFrom S sentinel u).length := by
        have h1 : (rightEdgesFrom S sentinel u).dedup.length =
            (rightEdgesFrom S sentinel u).toFinset.card := by
          rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
        rw [h1, hset, Finset.card_image_of_injOn, rightEdgesFrom_length hs]
        intro c₁ hc₁ c₂ hc₂ heq
        have ha := edge_headD_eq hno hs hc₁
        have hb := edge_headD_eq hno hs hc₂
        rw [heq] at ha; exact ha.symm.trans hb
      have heq_dedup := (List.dedup_sublist (rightEdgesFrom S sentinel u)).eq_of_length hcard
      rw [← heq_dedup]; exact List.nodup_dedup _
  refine List.Nodup.map_on ?_ hnd_from
  intro e₁ he₁ e₂ he₂ heq
  obtain ⟨hns, c₁, hc₁, rfl⟩ := mem_rightEdgesFrom_iff.mp he₁
  obtain ⟨_, c₂, hc₂, rfl⟩ := mem_rightEdgesFrom_iff.mp he₂
  dsimp only [Function.comp_apply] at heq
  rw [edge_headD_eq hno hns hc₁, edge_headD_eq hno hns hc₂] at heq
  subst heq; rfl

theorem listLookup_rightEdgeEntries {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (u : Fin (numNodes S sentinel)) (c : ℕ) :
    listLookup (rightEdgeEntries S sentinel u) c =
      (findRightEdge S sentinel u c).map (fun e => (rightEdgeIdx S sentinel e, 0)) := by
  have hnd := rightEdgeEntries_nodup hno u
  cases hf : findRightEdge S sentinel u c with
  | none =>
    cases hl : listLookup (rightEdgeEntries S sentinel u) c with
    | none => rfl
    | some p =>
      have hmem := (FKS.listLookup_eq_some_iff hnd).mp hl
      simp only [rightEdgeEntries, List.mem_map] at hmem
      obtain ⟨e, he_from, heq⟩ := hmem
      obtain ⟨hns, c', hc', rfl⟩ := mem_rightEdgesFrom_iff.mp he_from
      have hkey : (mkRightEdge S sentinel u c').label.headD 0 = c := by
        have := congrArg FKS.Entry.key heq; simpa using this
      rw [edge_headD_eq hno hns hc'] at hkey
      subst hkey
      have hsome := (findRightEdge_eq_some_iff hno).mpr ⟨hns, hc', rfl⟩
      rw [hf] at hsome; exact absurd hsome (by simp)
  | some e =>
    obtain ⟨hns, hc, rfl⟩ := (findRightEdge_eq_some_iff hno).mp hf
    have he_from : mkRightEdge S sentinel u c ∈ rightEdgesFrom S sentinel u :=
      mem_rightEdgesFrom_iff.mpr ⟨hns, c, hc, rfl⟩
    have hmem : (⟨c, rightEdgeIdx S sentinel (mkRightEdge S sentinel u c), 0⟩ : FKS.Entry) ∈
        rightEdgeEntries S sentinel u := by
      simp only [rightEdgeEntries, List.mem_map]
      exact ⟨mkRightEdge S sentinel u c, he_from, by rw [edge_headD_eq hno hns hc]⟩
    exact (FKS.listLookup_eq_some_iff hnd).mpr hmem

private theorem rightExt_mem_or_sentinel {S : List ℕ} {sentinel c : ℕ} {w : List ℕ}
    (hc : c ∈ rightExts S sentinel w) : c ∈ S ∨ c = sentinel := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
  rw [rightExtChar_eq_dite]
  split_ifs with hlt
  · exact Or.inl (List.getElem_mem hlt)
  · exact Or.inr rfl

theorem rightEdgeEntries_fits {w : ℕ} {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hSfit : ∀ c ∈ S, Fits w c) (hSentFit : Fits w sentinel)
    (hEfit : Fits w (eRight S sentinel)) (u : Fin (numNodes S sentinel)) :
    ∀ e ∈ rightEdgeEntries S sentinel u, Fits w e.key ∧ Fits w e.val1 ∧ Fits w e.val2 := by
  intro ent hent
  simp only [rightEdgeEntries, List.mem_map] at hent
  obtain ⟨e, he_from, rfl⟩ := hent
  obtain ⟨hns, c, hc, rfl⟩ := mem_rightEdgesFrom_iff.mp he_from
  dsimp only
  rw [edge_headD_eq hno hns hc]
  have hk : Fits w c := by
    rcases rightExt_mem_or_sentinel hc with hmem | rfl
    · exact hSfit c hmem
    · exact hSentFit
  have he_all : mkRightEdge S sentinel u c ∈ allRightEdges S sentinel :=
    mem_allRightEdges_iff.mpr ⟨u, hns, c, hc, rfl⟩
  have hlt := rightEdgeIdx_lt he_all
  exact ⟨hk, hEfit.of_le (Nat.le_of_lt hlt), fits_zero w⟩

/-! ## Section 2: `CDAWGIndex` structure, space bound, and flat RAM layout -/

/-- Static `O(e_T)`-space CDAWG blind-search and grammar-extraction index. -/
structure CDAWGIndex (w : ℕ) (S : List ℕ) (sentinel : ℕ)
    (hno : sentinel ∉ S) (hpos : 0 < S.length) where
  /-- Per-node static FKS dictionary mapping outgoing first symbol `c` to edge index. -/
  fksTables : (u : Fin (numNodes S sentinel)) → FKS.Table w (rightEdgeEntries S sentinel u)

namespace CDAWGIndex

variable {w : ℕ} {S : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}

/-- Existence of a valid `CDAWGIndex` under standard word-RAM assumptions (`4 ≤ w`,
`6 * e_T ≤ 2 ^ w`, and alphabet symbols fitting in `w`-bit words). -/
theorem exists_index (hw : 4 ≤ w) (h6 : 6 * eRight S sentinel ≤ 2 ^ w)
    (hSfit : ∀ c ∈ S, Fits w c) (hSentFit : Fits w sentinel) :
    Nonempty (CDAWGIndex w S sentinel hno hpos) := by
  have h2w : 0 < 2 ^ w := Nat.two_pow_pos w
  have hEfit : Fits w (eRight S sentinel) := show eRight S sentinel < 2 ^ w by omega
  have hper : ∀ u : Fin (numNodes S sentinel),
      Nonempty (FKS.Table w (rightEdgeEntries S sentinel u)) := fun u => by
    have hdeg_le : (rightEdgesFrom S sentinel u).length ≤ eRight S sentinel := by
      rw [eRight_eq_sum]
      exact Finset.single_le_sum
        (f := fun v : Fin (numNodes S sentinel) => (rightEdgesFrom S sentinel v).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    have hlen : (rightEdgeEntries S sentinel u).length ≤ eRight S sentinel := by
      rw [rightEdgeEntries_length]; exact hdeg_le
    exact FKS.exists_table hw (rightEdgeEntries_nodup hno u)
      (fun e he => (rightEdgeEntries_fits hno hSfit hSentFit hEfit u e he).1) (by omega)
  exact ⟨⟨fun u => Classical.choice (hper u)⟩⟩

/-! ### Layout offsets (`16`-word header + node/edge/grammar arrays + `LevelAncestor` + FKS) -/

/-- Number of header words in `CDAWGIndex`. -/
@[expose] def headerSize : ℕ := 16

/-- Base address of the node-length array `|ℓ(u)|`. -/
@[expose] def nodeLenBase (base : ℕ) : ℕ := base + headerSize
/-- Base address of the representative occurrence array `nodeOcc u`. -/
@[expose] def nodeOccBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  nodeLenBase base + numNodes S sentinel
/-- Base address of the suffix-link length array. -/
@[expose] def nodeSlinkLBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  nodeOccBase S sentinel base + numNodes S sentinel
/-- Base address of the per-node FKS dictionary pointer array. -/
@[expose] def nodeFksBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  nodeSlinkLBase S sentinel base + numNodes S sentinel
/-- Base address of the right-edge destination array. -/
@[expose] def edgeDstBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  nodeFksBase S sentinel base + numNodes S sentinel
/-- Base address of the right-edge label-length array. -/
@[expose] def edgeLenBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  edgeDstBase S sentinel base + eRight S sentinel
/-- Base address of the right-edge representative occurrence array. -/
@[expose] def edgeOccBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  edgeLenBase S sentinel base + eRight S sentinel
/-- Base address of the grammar tail-start symbol array per right-edge. -/
@[expose] def edgeTailStartBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  edgeOccBase S sentinel base + eRight S sentinel
/-- Base address of the grammar tail-after-end symbol array per right-edge. -/
@[expose] def edgeTailAfterBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  edgeTailStartBase S sentinel base + eRight S sentinel
/-- Base address of the SLP terminal character array. -/
@[expose] def grCharBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  edgeTailAfterBase S sentinel base + eRight S sentinel
/-- Base address of the SLP right-child array. -/
@[expose] def grRightBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  grCharBase S sentinel base + grammarSize S sentinel
/-- Base address of the SLP left-spine depth array. -/
@[expose] def grDepthBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  grRightBase S sentinel base + grammarSize S sentinel
/-- Base address of the embedded constant-time `LevelAncestor` structure. -/
@[expose] def laBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  grDepthBase S sentinel base + grammarSize S sentinel
/-- Base address of the contiguous per-node FKS hash-table region. -/
@[expose] def fksRegionBase (hno : sentinel ∉ S) (hpos : 0 < S.length) (base : ℕ) : ℕ :=
  laBase S sentinel base + LevelAncestor.span (cdawgSLP hno hpos).leftTree

/-- Starting address of node `u`'s FKS dictionary inside `CDAWGIndex`. -/
@[expose] def fksTableBase (idx : CDAWGIndex w S sentinel hno hpos) (base : ℕ)
    (u : Fin (numNodes S sentinel)) : ℕ :=
  fksRegionBase hno hpos base +
    ∑ i ∈ Finset.univ.filter (· < u), (idx.fksTables i).span

/-- Total word span of `CDAWGIndex`. -/
@[expose] def span (idx : CDAWGIndex w S sentinel hno hpos) : ℕ :=
  headerSize + 4 * numNodes S sentinel + 5 * eRight S sentinel +
    3 * grammarSize S sentinel + LevelAncestor.span (cdawgSLP hno hpos).leftTree +
    ∑ u : Fin (numNodes S sentinel), (idx.fksTables u).span

/-- **Linear static space bound**: `CDAWGIndex` occupies `≤ 220 * e_T + 85` words (`O(e_T)`). -/
theorem span_le (idx : CDAWGIndex w S sentinel hno hpos) :
    idx.span ≤ 220 * eRight S sentinel + 85 := by
  have hV := numNodes_le_eRight hno hpos
  have hG := grammarSize_le hno hpos
  have hLA := LevelAncestor.span_le (cdawgSLP hno hpos).leftTree
  have hFKS : ∑ u : Fin (numNodes S sentinel), (idx.fksTables u).span ≤
      64 * eRight S sentinel := by
      calc ∑ u : Fin (numNodes S sentinel), (idx.fksTables u).span
          ≤ ∑ u : Fin (numNodes S sentinel),
              (54 * (rightEdgeEntries S sentinel u).length + 10) :=
            Finset.sum_le_sum fun u _ => (idx.fksTables u).span_le
        _ = ∑ u : Fin (numNodes S sentinel),
              (54 * (rightEdgesFrom S sentinel u).length + 10) := by
            refine Finset.sum_congr rfl fun u _ => by rw [rightEdgeEntries_length]
        _ = 54 * (∑ u : Fin (numNodes S sentinel), (rightEdgesFrom S sentinel u).length) +
              10 * numNodes S sentinel := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_comm (numNodes S sentinel) 10]
        _ = 54 * eRight S sentinel + 10 * numNodes S sentinel := by rw [← eRight_eq_sum]
        _ ≤ 64 * eRight S sentinel := by omega
  unfold span headerSize; omega

theorem fksTableBase_add_le (idx : CDAWGIndex w S sentinel hno hpos) (base : ℕ)
    (u : Fin (numNodes S sentinel)) :
    idx.fksTableBase base u + (idx.fksTables u).span ≤ base + idx.span := by
  have hsum := prefix_sum_le_total (fun i : Fin (numNodes S sentinel) => (idx.fksTables i).span) u
  unfold fksTableBase fksRegionBase laBase grDepthBase grRightBase grCharBase edgeTailAfterBase
    edgeTailStartBase edgeOccBase edgeLenBase edgeDstBase nodeFksBase nodeSlinkLBase nodeOccBase
    nodeLenBase span headerSize
  omega

/-- Flat word-RAM memory representation predicate for `CDAWGIndex`. -/
structure Rep (idx : CDAWGIndex w S sentinel hno hpos) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  hdr0 : mem base = numNodes S sentinel
  hdr1 : mem (base + 1) = (rootNode S sentinel).val
  hdr2 : mem (base + 2) = (sinkNode S sentinel).val
  hdr3 : mem (base + 3) = nodeLenBase base
  hdr4 : mem (base + 4) = nodeOccBase S sentinel base
  hdr5 : mem (base + 5) = nodeSlinkLBase S sentinel base
  hdr6 : mem (base + 6) = nodeFksBase S sentinel base
  hdr7 : mem (base + 7) = edgeDstBase S sentinel base
  hdr8 : mem (base + 8) = edgeLenBase S sentinel base
  hdr9 : mem (base + 9) = edgeOccBase S sentinel base
  hdr10 : mem (base + 10) = edgeTailStartBase S sentinel base
  hdr11 : mem (base + 11) = edgeTailAfterBase S sentinel base
  hdr12 : mem (base + 12) = grCharBase S sentinel base
  hdr13 : mem (base + 13) = grRightBase S sentinel base
  hdr14 : mem (base + 14) = grDepthBase S sentinel base
  hdr15 : mem (base + 15) = laBase S sentinel base
  nodeLen_rep : ∀ v : Fin (numNodes S sentinel),
    mem (nodeLenBase base + v.val) = (nodeLabel S sentinel v).length
  nodeOcc_rep : ∀ v : Fin (numNodes S sentinel), v ≠ sinkNode S sentinel →
    mem (nodeOccBase S sentinel base + v.val) = nodeOcc S sentinel v
  nodeSlinkL_rep : ∀ v : Fin (numNodes S sentinel),
    mem (nodeSlinkLBase S sentinel base + v.val) = (lId S sentinel (slink S sentinel v)).val
  nodeFks_rep : ∀ v : Fin (numNodes S sentinel),
    mem (nodeFksBase S sentinel base + v.val) = idx.fksTableBase base v
  edgeDst_rep : ∀ i : Fin (eRight S sentinel),
    mem (edgeDstBase S sentinel base + i.val) = ((allRightEdges S sentinel)[i.val]'i.isLt).dst.val
  edgeLen_rep : ∀ i : Fin (eRight S sentinel),
    mem (edgeLenBase S sentinel base + i.val) =
      ((allRightEdges S sentinel)[i.val]'i.isLt).label.length
  edgeOcc_rep : ∀ i : Fin (eRight S sentinel),
    mem (edgeOccBase S sentinel base + i.val) = ((allRightEdges S sentinel)[i.val]'i.isLt).occPos
  edgeTailStart_rep : ∀ i : Fin (eRight S sentinel),
    mem (edgeTailStartBase S sentinel base + i.val) =
      (tailStart S sentinel ((allRightEdges S sentinel)[i.val]'i.isLt)).val
  edgeTailAfter_rep : ∀ i : Fin (eRight S sentinel),
    mem (edgeTailAfterBase S sentinel base + i.val) =
      (tailAfter S sentinel ((allRightEdges S sentinel)[i.val]'i.isLt)).val
  grChar_rep : ∀ A : Fin (grammarSize S sentinel),
    mem (grCharBase S sentinel base + A.val) = (cdawgSLP hno hpos).charOf A
  grRight_rep : ∀ A : Fin (grammarSize S sentinel),
    mem (grRightBase S sentinel base + A.val) = ((cdawgSLP hno hpos).rightChild A).val
  grDepth_rep : ∀ A : Fin (grammarSize S sentinel),
    mem (grDepthBase S sentinel base + A.val) = (cdawgSLP hno hpos).leftTree.depth A
  la_rep : LevelAncestor.Rep (cdawgSLP hno hpos).leftTree (laBase S sentinel base) mem
  fks_rep : ∀ u : Fin (numNodes S sentinel),
    (idx.fksTables u).Rep (idx.fksTableBase base u) mem

/-- Contiguous layout equations and span bound for all sub-regions of `CDAWGIndex`. -/
theorem layout_eqs (idx : CDAWGIndex w S sentinel hno hpos) (base : ℕ) :
    nodeLenBase base = base + 16 ∧
    nodeOccBase S sentinel base = nodeLenBase base + numNodes S sentinel ∧
    nodeSlinkLBase S sentinel base = nodeOccBase S sentinel base + numNodes S sentinel ∧
    nodeFksBase S sentinel base = nodeSlinkLBase S sentinel base + numNodes S sentinel ∧
    edgeDstBase S sentinel base = nodeFksBase S sentinel base + numNodes S sentinel ∧
    edgeLenBase S sentinel base = edgeDstBase S sentinel base + eRight S sentinel ∧
    edgeOccBase S sentinel base = edgeLenBase S sentinel base + eRight S sentinel ∧
    edgeTailStartBase S sentinel base = edgeOccBase S sentinel base + eRight S sentinel ∧
    edgeTailAfterBase S sentinel base = edgeTailStartBase S sentinel base + eRight S sentinel ∧
    grCharBase S sentinel base = edgeTailAfterBase S sentinel base + eRight S sentinel ∧
    grRightBase S sentinel base = grCharBase S sentinel base + grammarSize S sentinel ∧
    grDepthBase S sentinel base = grRightBase S sentinel base + grammarSize S sentinel ∧
    laBase S sentinel base = grDepthBase S sentinel base + grammarSize S sentinel ∧
    fksRegionBase hno hpos base =
      laBase S sentinel base + LevelAncestor.span (cdawgSLP hno hpos).leftTree ∧
    fksRegionBase hno hpos base ≤ base + idx.span := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold fksRegionBase laBase grDepthBase grRightBase grCharBase edgeTailAfterBase
    edgeTailStartBase edgeOccBase edgeLenBase edgeDstBase nodeFksBase nodeSlinkLBase nodeOccBase
    nodeLenBase span headerSize
  omega

/-- Frame invariance for `CDAWGIndex.Rep`. -/
theorem Rep.congr {idx : CDAWGIndex w S sentinel hno hpos} {base : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : idx.Rep base mem₁) (heq : ∀ a, base ≤ a → a < base + idx.span → mem₂ a = mem₁ a) :
    idx.Rep base mem₂ := by
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, ho12, ho13, ho14, ho15⟩ :=
    idx.layout_eqs base
  have hA : ∀ x, base ≤ x → x < base + idx.span → mem₂ x = mem₁ x := heq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA _ (by omega) (by omega)]; exact h.hdr0
  · rw [hA _ (by omega) (by omega)]; exact h.hdr1
  · rw [hA _ (by omega) (by omega)]; exact h.hdr2
  · rw [hA _ (by omega) (by omega)]; exact h.hdr3
  · rw [hA _ (by omega) (by omega)]; exact h.hdr4
  · rw [hA _ (by omega) (by omega)]; exact h.hdr5
  · rw [hA _ (by omega) (by omega)]; exact h.hdr6
  · rw [hA _ (by omega) (by omega)]; exact h.hdr7
  · rw [hA _ (by omega) (by omega)]; exact h.hdr8
  · rw [hA _ (by omega) (by omega)]; exact h.hdr9
  · rw [hA _ (by omega) (by omega)]; exact h.hdr10
  · rw [hA _ (by omega) (by omega)]; exact h.hdr11
  · rw [hA _ (by omega) (by omega)]; exact h.hdr12
  · rw [hA _ (by omega) (by omega)]; exact h.hdr13
  · rw [hA _ (by omega) (by omega)]; exact h.hdr14
  · rw [hA _ (by omega) (by omega)]; exact h.hdr15
  · intro v; rw [hA _ (by omega) (by omega)]; exact h.nodeLen_rep v
  · intro v hv; rw [hA _ (by omega) (by omega)]; exact h.nodeOcc_rep v hv
  · intro v; rw [hA _ (by omega) (by omega)]; exact h.nodeSlinkL_rep v
  · intro v; rw [hA _ (by omega) (by omega)]; exact h.nodeFks_rep v
  · intro i; rw [hA _ (by omega) (by omega)]; exact h.edgeDst_rep i
  · intro i; rw [hA _ (by omega) (by omega)]; exact h.edgeLen_rep i
  · intro i; rw [hA _ (by omega) (by omega)]; exact h.edgeOcc_rep i
  · intro i; rw [hA _ (by omega) (by omega)]; exact h.edgeTailStart_rep i
  · intro i; rw [hA _ (by omega) (by omega)]; exact h.edgeTailAfter_rep i
  · intro A; rw [hA _ (by omega) (by omega)]; exact h.grChar_rep A
  · intro A; rw [hA _ (by omega) (by omega)]; exact h.grRight_rep A
  · intro A; rw [hA _ (by omega) (by omega)]; exact h.grDepth_rep A
  · exact h.la_rep.congr fun a hlo hhi => hA a (by omega) (by omega)
  · intro u
    have hle := idx.fksTableBase_add_le base u
    have hfb : fksRegionBase hno hpos base ≤ idx.fksTableBase base u := by
      unfold fksTableBase; omega
    exact (h.fks_rep u).congr fun a hlo hhi => hA a (by omega) (by omega)

private def headerWords (S : List ℕ) (sentinel base : ℕ) : List ℕ :=
  [ numNodes S sentinel, (rootNode S sentinel).val, (sinkNode S sentinel).val,
    nodeLenBase base, nodeOccBase S sentinel base, nodeSlinkLBase S sentinel base,
    nodeFksBase S sentinel base, edgeDstBase S sentinel base, edgeLenBase S sentinel base,
    edgeOccBase S sentinel base, edgeTailStartBase S sentinel base,
    edgeTailAfterBase S sentinel base, grCharBase S sentinel base,
    grRightBase S sentinel base, grDepthBase S sentinel base, laBase S sentinel base ]

/-- Flat RAM serializer writing `CDAWGIndex` into `[base, base + idx.span)`. -/
def writeMem (idx : CDAWGIndex w S sentinel hno hpos) (base : ℕ) (bg : ℕ → ℕ) : ℕ → ℕ :=
  let gr := cdawgSLP hno hpos
  let m0 := writeRange base (headerWords S sentinel base) bg
  let m1 := writeRange (nodeLenBase base)
    ((List.finRange (numNodes S sentinel)).map fun v => (nodeLabel S sentinel v).length) m0
  let m2 := writeRange (nodeOccBase S sentinel base)
    ((List.finRange (numNodes S sentinel)).map fun v =>
      if v = sinkNode S sentinel then 0 else nodeOcc S sentinel v) m1
  let m3 := writeRange (nodeSlinkLBase S sentinel base)
    ((List.finRange (numNodes S sentinel)).map fun v =>
      (lId S sentinel (slink S sentinel v)).val) m2
  let m4 := writeRange (nodeFksBase S sentinel base)
    ((List.finRange (numNodes S sentinel)).map (idx.fksTableBase base)) m3
  let m5 := writeRange (edgeDstBase S sentinel base)
    ((List.finRange (eRight S sentinel)).map fun i =>
      ((allRightEdges S sentinel)[i.val]'i.isLt).dst.val) m4
  let m6 := writeRange (edgeLenBase S sentinel base)
    ((List.finRange (eRight S sentinel)).map fun i =>
      ((allRightEdges S sentinel)[i.val]'i.isLt).label.length) m5
  let m7 := writeRange (edgeOccBase S sentinel base)
    ((List.finRange (eRight S sentinel)).map fun i =>
      ((allRightEdges S sentinel)[i.val]'i.isLt).occPos) m6
  let m8 := writeRange (edgeTailStartBase S sentinel base)
    ((List.finRange (eRight S sentinel)).map fun i =>
      (tailStart S sentinel ((allRightEdges S sentinel)[i.val]'i.isLt)).val) m7
  let m9 := writeRange (edgeTailAfterBase S sentinel base)
    ((List.finRange (eRight S sentinel)).map fun i =>
      (tailAfter S sentinel ((allRightEdges S sentinel)[i.val]'i.isLt)).val) m8
  let m10 := writeRange (grCharBase S sentinel base)
    ((List.finRange (grammarSize S sentinel)).map gr.charOf) m9
  let m11 := writeRange (grRightBase S sentinel base)
    ((List.finRange (grammarSize S sentinel)).map fun A => (gr.rightChild A).val) m10
  let m12 := writeRange (grDepthBase S sentinel base)
    ((List.finRange (grammarSize S sentinel)).map gr.leftTree.depth) m11
  let m13 := LevelAncestor.writeMem gr.leftTree (laBase S sentinel base) m12
  foldWrites (List.finRange (numNodes S sentinel))
    (fun u m => (idx.fksTables u).writeMem (idx.fksTableBase base u) m) m13

theorem writeMem_outside (idx : CDAWGIndex w S sentinel hno hpos) (base : ℕ) (bg : ℕ → ℕ)
    {a : ℕ} (ha : a < base ∨ base + idx.span ≤ a) :
    idx.writeMem base bg a = bg a := by
  unfold writeMem
  rw [foldWrites_outside (List.finRange _) _
    (fun u => idx.fksTableBase base u) (fun u => idx.fksTableBase base u + (idx.fksTables u).span)
    (fun u _ m x hx => (idx.fksTables u).writeMem_outside _ m hx) _
    (fun u _ => by
      have hle := idx.fksTableBase_add_le base u
      unfold fksTableBase fksRegionBase laBase grDepthBase grRightBase grCharBase edgeTailAfterBase
        edgeTailStartBase edgeOccBase edgeLenBase edgeDstBase nodeFksBase nodeSlinkLBase
        nodeOccBase nodeLenBase headerSize at *; omega),
    LevelAncestor.writeMem_outside _ _ _ (by
      unfold laBase grDepthBase grRightBase grCharBase edgeTailAfterBase edgeTailStartBase
        edgeOccBase edgeLenBase edgeDstBase nodeFksBase nodeSlinkLBase nodeOccBase nodeLenBase
        span headerSize at *; omega),
    writeRange_outside (grDepthBase S sentinel base) _ _ (by
      simp only [List.length_map, List.length_finRange]
      unfold grDepthBase grRightBase grCharBase edgeTailAfterBase edgeTailStartBase edgeOccBase
        edgeLenBase edgeDstBase nodeFksBase nodeSlinkLBase nodeOccBase nodeLenBase span
        headerSize at *; omega),
    writeRange_outside (grRightBase S sentinel base) _ _ (by
      simp only [List.length_map, List.length_finRange]
      unfold grRightBase grCharBase edgeTailAfterBase edgeTailStartBase edgeOccBase edgeLenBase
        edgeDstBase nodeFksBase nodeSlinkLBase nodeOccBase nodeLenBase span headerSize at *; omega),
    writeRange_outside (grCharBase S sentinel base) _ _ (by
      simp only [List.length_map, List.length_finRange]
      unfold grCharBase edgeTailAfterBase edgeTailStartBase edgeOccBase edgeLenBase edgeDstBase
        nodeFksBase nodeSlinkLBase nodeOccBase nodeLenBase span headerSize at *; omega),
    writeRange_outside (edgeTailAfterBase S sentinel base) _ _ (by
      simp only [List.length_map, List.length_finRange]
      unfold edgeTailAfterBase edgeTailStartBase edgeOccBase edgeLenBase edgeDstBase nodeFksBase
        nodeSlinkLBase nodeOccBase nodeLenBase span headerSize at *; omega),
    writeRange_outside (edgeTailStartBase S sentinel base) _ _ (by
      simp only [List.length_map, List.length_finRange]
      unfold edgeTailStartBase edgeOccBase edgeLenBase edgeDstBase nodeFksBase nodeSlinkLBase
        nodeOccBase nodeLenBase span headerSize at *; omega),
    writeRange_outside (edgeOccBase S sentinel base) _ _ (by
      simp only [List.length_map, List.length_finRange]
      unfold edgeOccBase edgeLenBase edgeDstBase nodeFksBase nodeSlinkLBase nodeOccBase
        nodeLenBase span headerSize at *; omega),
    writeRange_outside (edgeLenBase S sentinel base) _ _ (by
      simp only [List.length_map, List.length_finRange]
      unfold edgeLenBase edgeDstBase nodeFksBase nodeSlinkLBase nodeOccBase nodeLenBase span
        headerSize at *; omega),
    writeRange_outside (edgeDstBase S sentinel base) _ _ (by
      simp only [List.length_map, List.length_finRange]
      unfold edgeDstBase nodeFksBase nodeSlinkLBase nodeOccBase nodeLenBase span
        headerSize at *; omega),
    writeRange_outside (nodeFksBase S sentinel base) _ _ (by
      simp only [List.length_map, List.length_finRange]
      unfold nodeFksBase nodeSlinkLBase nodeOccBase nodeLenBase span headerSize at *; omega),
    writeRange_outside (nodeSlinkLBase S sentinel base) _ _ (by
      simp only [List.length_map, List.length_finRange]
      unfold nodeSlinkLBase nodeOccBase nodeLenBase span headerSize at *; omega),
    writeRange_outside (nodeOccBase S sentinel base) _ _ (by
      simp only [List.length_map, List.length_finRange]
      unfold nodeOccBase nodeLenBase span headerSize at *; omega),
    writeRange_outside (nodeLenBase base) _ _ (by
      simp only [List.length_map, List.length_finRange]
      unfold nodeLenBase span headerSize at *; omega),
    writeRange_outside base _ _ (by
      simp only [headerWords, List.length_cons, List.length_nil]
      unfold span headerSize at *; omega)]

theorem rep_writeMem (idx : CDAWGIndex w S sentinel hno hpos) (base : ℕ) (bg : ℕ → ℕ) :
    idx.Rep base (idx.writeMem base bg) := by
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, ho12, ho13, ho14, _⟩ :=
    idx.layout_eqs base
  set gr := cdawgSLP hno hpos
  set m0 := writeRange base (headerWords S sentinel base) bg
  set l1 := (List.finRange (numNodes S sentinel)).map fun v => (nodeLabel S sentinel v).length
  set l2 := (List.finRange (numNodes S sentinel)).map fun v =>
    if v = sinkNode S sentinel then 0 else nodeOcc S sentinel v
  set l3 := (List.finRange (numNodes S sentinel)).map fun v =>
    (lId S sentinel (slink S sentinel v)).val
  set l4 := (List.finRange (numNodes S sentinel)).map (idx.fksTableBase base)
  set l5 := (List.finRange (eRight S sentinel)).map fun i =>
    ((allRightEdges S sentinel)[i.val]'i.isLt).dst.val
  set l6 := (List.finRange (eRight S sentinel)).map fun i =>
    ((allRightEdges S sentinel)[i.val]'i.isLt).label.length
  set l7 := (List.finRange (eRight S sentinel)).map fun i =>
    ((allRightEdges S sentinel)[i.val]'i.isLt).occPos
  set l8 := (List.finRange (eRight S sentinel)).map fun i =>
    (tailStart S sentinel ((allRightEdges S sentinel)[i.val]'i.isLt)).val
  set l9 := (List.finRange (eRight S sentinel)).map fun i =>
    (tailAfter S sentinel ((allRightEdges S sentinel)[i.val]'i.isLt)).val
  set l10 := (List.finRange (grammarSize S sentinel)).map gr.charOf
  set l11 := (List.finRange (grammarSize S sentinel)).map fun A => (gr.rightChild A).val
  set l12 := (List.finRange (grammarSize S sentinel)).map gr.leftTree.depth
  set m1 := writeRange (nodeLenBase base) l1 m0
  set m2 := writeRange (nodeOccBase S sentinel base) l2 m1
  set m3 := writeRange (nodeSlinkLBase S sentinel base) l3 m2
  set m4 := writeRange (nodeFksBase S sentinel base) l4 m3
  set m5 := writeRange (edgeDstBase S sentinel base) l5 m4
  set m6 := writeRange (edgeLenBase S sentinel base) l6 m5
  set m7 := writeRange (edgeOccBase S sentinel base) l7 m6
  set m8 := writeRange (edgeTailStartBase S sentinel base) l8 m7
  set m9 := writeRange (edgeTailAfterBase S sentinel base) l9 m8
  set m10 := writeRange (grCharBase S sentinel base) l10 m9
  set m11 := writeRange (grRightBase S sentinel base) l11 m10
  set m12 := writeRange (grDepthBase S sentinel base) l12 m11
  set m13 := LevelAncestor.writeMem gr.leftTree (laBase S sentinel base) m12
  have hfks_out : ∀ a < fksRegionBase hno hpos base, idx.writeMem base bg a = m13 a := fun a ha =>
    foldWrites_outside (List.finRange _) _
      (fun u => idx.fksTableBase base u) (fun u => idx.fksTableBase base u + (idx.fksTables u).span)
      (fun u _ m x hx => (idx.fksTables u).writeMem_outside _ m hx) m13
      (fun u _ => Or.inl (by unfold fksTableBase; omega))
  have hla_out : ∀ a < laBase S sentinel base, m13 a = m12 a := fun a ha =>
    LevelAncestor.writeMem_outside _ _ _ (Or.inl ha)
  have h12_out : ∀ a < grDepthBase S sentinel base, m12 a = m11 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have h11_out : ∀ a < grRightBase S sentinel base, m11 a = m10 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have h10_out : ∀ a < grCharBase S sentinel base, m10 a = m9 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have h9_out : ∀ a < edgeTailAfterBase S sentinel base, m9 a = m8 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have h8_out : ∀ a < edgeTailStartBase S sentinel base, m8 a = m7 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have h7_out : ∀ a < edgeOccBase S sentinel base, m7 a = m6 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have h6_out : ∀ a < edgeLenBase S sentinel base, m6 a = m5 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have h5_out : ∀ a < edgeDstBase S sentinel base, m5 a = m4 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have h4_out : ∀ a < nodeFksBase S sentinel base, m4 a = m3 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have h3_out : ∀ a < nodeSlinkLBase S sentinel base, m3 a = m2 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have h2_out : ∀ a < nodeOccBase S sentinel base, m2 a = m1 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have h1_out : ∀ a < nodeLenBase base, m1 a = m0 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have hhdr : ∀ k (hk : k < 16), idx.writeMem base bg (base + k) =
      (headerWords S sentinel base)[k]'(by simp [headerWords, hk]) := fun k hk => by
    rw [hfks_out _ (by omega), hla_out _ (by omega), h12_out _ (by omega), h11_out _ (by omega),
      h10_out _ (by omega), h9_out _ (by omega), h8_out _ (by omega), h7_out _ (by omega),
      h6_out _ (by omega), h5_out _ (by omega), h4_out _ (by omega), h3_out _ (by omega),
      h2_out _ (by omega), h1_out _ (by omega)]
    exact writeRange_get base (headerWords S sentinel base) bg (by simp [headerWords, hk])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [headerWords] using hhdr 0 (by decide)
  · simpa [headerWords] using hhdr 1 (by decide)
  · simpa [headerWords] using hhdr 2 (by decide)
  · simpa [headerWords] using hhdr 3 (by decide)
  · simpa [headerWords] using hhdr 4 (by decide)
  · simpa [headerWords] using hhdr 5 (by decide)
  · simpa [headerWords] using hhdr 6 (by decide)
  · simpa [headerWords] using hhdr 7 (by decide)
  · simpa [headerWords] using hhdr 8 (by decide)
  · simpa [headerWords] using hhdr 9 (by decide)
  · simpa [headerWords] using hhdr 10 (by decide)
  · simpa [headerWords] using hhdr 11 (by decide)
  · simpa [headerWords] using hhdr 12 (by decide)
  · simpa [headerWords] using hhdr 13 (by decide)
  · simpa [headerWords] using hhdr 14 (by decide)
  · simpa [headerWords] using hhdr 15 (by decide)
  · intro v
    rw [hfks_out _ (by omega), hla_out _ (by omega), h12_out _ (by omega), h11_out _ (by omega),
      h10_out _ (by omega), h9_out _ (by omega), h8_out _ (by omega), h7_out _ (by omega),
      h6_out _ (by omega), h5_out _ (by omega), h4_out _ (by omega), h3_out _ (by omega),
      h2_out _ (by omega)]
    simpa [m1, l1] using writeRange_get (nodeLenBase base) l1 m0 (i := v.val) (by simp [l1])
  · intro v hv
    rw [hfks_out _ (by omega), hla_out _ (by omega), h12_out _ (by omega), h11_out _ (by omega),
      h10_out _ (by omega), h9_out _ (by omega), h8_out _ (by omega), h7_out _ (by omega),
      h6_out _ (by omega), h5_out _ (by omega), h4_out _ (by omega), h3_out _ (by omega)]
    simpa [m2, l2, hv] using
      writeRange_get (nodeOccBase S sentinel base) l2 m1 (i := v.val) (by simp [l2])
  · intro v
    rw [hfks_out _ (by omega), hla_out _ (by omega), h12_out _ (by omega), h11_out _ (by omega),
      h10_out _ (by omega), h9_out _ (by omega), h8_out _ (by omega), h7_out _ (by omega),
      h6_out _ (by omega), h5_out _ (by omega), h4_out _ (by omega)]
    simpa [m3, l3] using
      writeRange_get (nodeSlinkLBase S sentinel base) l3 m2 (i := v.val) (by simp [l3])
  · intro v
    rw [hfks_out _ (by omega), hla_out _ (by omega), h12_out _ (by omega), h11_out _ (by omega),
      h10_out _ (by omega), h9_out _ (by omega), h8_out _ (by omega), h7_out _ (by omega),
      h6_out _ (by omega), h5_out _ (by omega)]
    simpa [m4, l4] using
      writeRange_get (nodeFksBase S sentinel base) l4 m3 (i := v.val) (by simp [l4])
  · intro i
    rw [hfks_out _ (by omega), hla_out _ (by omega), h12_out _ (by omega), h11_out _ (by omega),
      h10_out _ (by omega), h9_out _ (by omega), h8_out _ (by omega), h7_out _ (by omega),
      h6_out _ (by omega)]
    exact (writeRange_get (edgeDstBase S sentinel base) l5 m4 (i := i.val) (by simp [l5])).trans
      (by simp only [l5, List.getElem_map, List.getElem_finRange]; rfl)
  · intro i
    rw [hfks_out _ (by omega), hla_out _ (by omega), h12_out _ (by omega), h11_out _ (by omega),
      h10_out _ (by omega), h9_out _ (by omega), h8_out _ (by omega), h7_out _ (by omega)]
    exact (writeRange_get (edgeLenBase S sentinel base) l6 m5 (i := i.val) (by simp [l6])).trans
      (by simp only [l6, List.getElem_map, List.getElem_finRange]; rfl)
  · intro i
    rw [hfks_out _ (by omega), hla_out _ (by omega), h12_out _ (by omega), h11_out _ (by omega),
      h10_out _ (by omega), h9_out _ (by omega), h8_out _ (by omega)]
    exact (writeRange_get (edgeOccBase S sentinel base) l7 m6 (i := i.val) (by simp [l7])).trans
      (by simp only [l7, List.getElem_map, List.getElem_finRange]; rfl)
  · intro i
    rw [hfks_out _ (by omega), hla_out _ (by omega), h12_out _ (by omega), h11_out _ (by omega),
      h10_out _ (by omega), h9_out _ (by omega)]
    exact (writeRange_get (edgeTailStartBase S sentinel base) l8 m7 (i := i.val)
      (by simp [l8])).trans (by simp only [l8, List.getElem_map, List.getElem_finRange]; rfl)
  · intro i
    rw [hfks_out _ (by omega), hla_out _ (by omega), h12_out _ (by omega), h11_out _ (by omega),
      h10_out _ (by omega)]
    exact (writeRange_get (edgeTailAfterBase S sentinel base) l9 m8 (i := i.val)
      (by simp [l9])).trans (by simp only [l9, List.getElem_map, List.getElem_finRange]; rfl)
  · intro A
    rw [hfks_out _ (by omega), hla_out _ (by omega), h12_out _ (by omega), h11_out _ (by omega)]
    simpa [m10, l10] using
      writeRange_get (grCharBase S sentinel base) l10 m9 (i := A.val) (by simp [l10])
  · intro A
    rw [hfks_out _ (by omega), hla_out _ (by omega), h12_out _ (by omega)]
    simpa [m11, l11] using
      writeRange_get (grRightBase S sentinel base) l11 m10 (i := A.val) (by simp [l11])
  · intro A
    rw [hfks_out _ (by omega), hla_out _ (by omega)]
    simpa [m12, l12] using
      writeRange_get (grDepthBase S sentinel base) l12 m11 (i := A.val) (by simp [l12])
  · refine (LevelAncestor.rep_writeMem gr.leftTree (laBase S sentinel base) m12).congr ?_
    intro a _ hhi
    exact hfks_out a (by omega)
  · intro u
    refine ((idx.fksTables u).rep_writeMem (idx.fksTableBase base u) m13).congr fun a hlo hhi => ?_
    exact foldWrites_agrees (List.finRange _) _
      (fun i => idx.fksTableBase base i) (fun i => idx.fksTableBase base i + (idx.fksTables i).span)
      (List.nodup_finRange _)
      (fun i _ m x hx => (idx.fksTables i).writeMem_outside _ m hx)
      (fun i _ j _ hne => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl (by
            have hm := prefix_sum_mono (fun k => (idx.fksTables k).span) hlt
            unfold fksTableBase; omega)
        · exact Or.inr (by
            have hm := prefix_sum_mono (fun k => (idx.fksTables k).span) hgt
            unfold fksTableBase; omega))
      (fun i _ m₁ m₂ _ hlo' hhi' =>
        (idx.fksTables i).writeMem_inside_congr (idx.fksTableBase base i) m₁ m₂ hlo' hhi')
      m13 (List.mem_finRange u) hlo hhi

theorem writeMem_fits (hw : 4 ≤ w) (hSfit : ∀ c ∈ S, Fits w c) (hSentFit : Fits w sentinel)
    (hLenFit : Fits w (S.length + 1)) (idx : CDAWGIndex w S sentinel hno hpos)
    {base : ℕ} {bg : ℕ → ℕ} (hbg : ∀ a, Fits w (bg a))
    (harena : Fits w (base + idx.span)) :
    ∀ a, Fits w (idx.writeMem base bg a) := by
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, ho12, ho13, ho14, ho15⟩ :=
    idx.layout_eqs base
  set gr := cdawgSLP hno hpos
  have hV_fit : Fits w (numNodes S sentinel) :=
    harena.of_le (by unfold span headerSize; omega)
  have hE_fit : Fits w (eRight S sentinel) :=
    harena.of_le (by unfold span headerSize; omega)
  have hG_fit : Fits w (grammarSize S sentinel) :=
    harena.of_le (by unfold span headerSize; omega)
  have hhdr_fit : ∀ v ∈ headerWords S sentinel base, Fits w v := by
    intro v hv
    simp only [headerWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact hV_fit
    · exact hV_fit.of_le (Nat.le_of_lt (rootNode S sentinel).isLt)
    · exact hV_fit.of_le (Nat.le_of_lt (sinkNode S sentinel).isLt)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
  have hm0 := writeRange_fits base (headerWords S sentinel base) bg hbg hhdr_fit
  have hlen_le :
      ∀ v : Fin (numNodes S sentinel), (nodeLabel S sentinel v).length ≤ S.length + 1 := by
    intro v
    by_cases hs : v = sinkNode S sentinel
    · subst hs; rw [nodeLabel_sink]; simp
    · have h2 := card_occursPos_ge_two_of_rightMax (nodeLabel_isMaximal hs).1
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega :
        0 < (occursPos S (nodeLabel S sentinel v)).card)
      have := (mem_occursPos.mp hp).1; omega
  set l1 := (List.finRange (numNodes S sentinel)).map fun v => (nodeLabel S sentinel v).length
  set l2 := (List.finRange (numNodes S sentinel)).map fun v =>
    if v = sinkNode S sentinel then 0 else nodeOcc S sentinel v
  set l3 := (List.finRange (numNodes S sentinel)).map fun v =>
    (lId S sentinel (slink S sentinel v)).val
  set l4 := (List.finRange (numNodes S sentinel)).map (idx.fksTableBase base)
  set l5 := (List.finRange (eRight S sentinel)).map fun i =>
    ((allRightEdges S sentinel)[i.val]'i.isLt).dst.val
  set l6 := (List.finRange (eRight S sentinel)).map fun i =>
    ((allRightEdges S sentinel)[i.val]'i.isLt).label.length
  set l7 := (List.finRange (eRight S sentinel)).map fun i =>
    ((allRightEdges S sentinel)[i.val]'i.isLt).occPos
  set l8 := (List.finRange (eRight S sentinel)).map fun i =>
    (tailStart S sentinel ((allRightEdges S sentinel)[i.val]'i.isLt)).val
  set l9 := (List.finRange (eRight S sentinel)).map fun i =>
    (tailAfter S sentinel ((allRightEdges S sentinel)[i.val]'i.isLt)).val
  set l10 := (List.finRange (grammarSize S sentinel)).map gr.charOf
  set l11 := (List.finRange (grammarSize S sentinel)).map fun A => (gr.rightChild A).val
  set l12 := (List.finRange (grammarSize S sentinel)).map gr.leftTree.depth
  have hm1 := writeRange_fits (nodeLenBase base) l1 _ hm0 (by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨v, _, rfl⟩ := hx
    exact hLenFit.of_le (hlen_le v))
  have hm2 := writeRange_fits (nodeOccBase S sentinel base) l2 _ hm1 (by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨v, _, rfl⟩ := hx
    by_cases hs : v = sinkNode S sentinel
    · rw [ite_eq_left hs]; exact fits_zero w
    · rw [ite_eq_right hs]
      have := (mem_occursPos.mp (nodeOcc_mem_occursPos hs)).1; exact hLenFit.of_le (by omega))
  have hm3 := writeRange_fits (nodeSlinkLBase S sentinel base) l3 _ hm2 (by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨v, _, rfl⟩ := hx
    exact hG_fit.of_le (Nat.le_of_lt (lId S sentinel (slink S sentinel v)).isLt))
  have hm4 := writeRange_fits (nodeFksBase S sentinel base) l4 _ hm3 (by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨v, _, rfl⟩ := hx
    have := idx.fksTableBase_add_le base v; exact harena.of_le (by omega))
  have hm5 := writeRange_fits (edgeDstBase S sentinel base) l5 _ hm4 (by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
    exact hV_fit.of_le (Nat.le_of_lt ((allRightEdges S sentinel)[i.val]'i.isLt).dst.isLt))
  have hm6 := writeRange_fits (edgeLenBase S sentinel base) l6 _ hm5 (by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
    set e := (allRightEdges S sentinel)[i.val]'i.isLt
    have he_all : e ∈ allRightEdges S sentinel := List.getElem_mem i.isLt
    have hsuf := inRightEdge_suffix hno (mem_inRightEdges_iff.mpr ⟨he_all, rfl⟩)
    have h1 := hsuf.length_le; rw [List.length_append] at h1
    have h2 := hlen_le e.dst; exact hLenFit.of_le (by omega))
  have hm7 := writeRange_fits (edgeOccBase S sentinel base) l7 _ hm6 (by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
    set e := (allRightEdges S sentinel)[i.val]'i.isLt
    have he_all : e ∈ allRightEdges S sentinel := List.getElem_mem i.isLt
    obtain ⟨u, hns, c, hc, heq⟩ := mem_allRightEdges_iff.mp he_all
    have hsp := mkRightEdge_spec hno hns hc
    rw [heq]
    by_cases hs : (mkRightEdge S sentinel u c).dst = sinkNode S sentinel
    · have := (mem_occursPos.mp (hsp.2.2.2.1 hs).1).1; exact hLenFit.of_le (by omega)
    · have := (mem_occursPos.mp (hsp.2.2.2.2 hs).2.2.2.2.2.2).1; exact hLenFit.of_le (by omega))
  have hm8 := writeRange_fits (edgeTailStartBase S sentinel base) l8 _ hm7 (by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
    exact hG_fit.of_le (Nat.le_of_lt
      (tailStart S sentinel ((allRightEdges S sentinel)[i.val]'i.isLt)).isLt))
  have hm9 := writeRange_fits (edgeTailAfterBase S sentinel base) l9 _ hm8 (by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
    exact hG_fit.of_le (Nat.le_of_lt
      (tailAfter S sentinel ((allRightEdges S sentinel)[i.val]'i.isLt)).isLt))
  have hm10 := writeRange_fits (grCharBase S sentinel base) l10 _ hm9 (by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨A, _, rfl⟩ := hx
    rcases cdawgSLP_charOf_mem_or_zero hno hpos A with h0 | hmem | hsent
    · rw [h0]; exact fits_zero w
    · exact hSfit _ hmem
    · rw [hsent]; exact hSentFit)
  have hm11 := writeRange_fits (grRightBase S sentinel base) l11 _ hm10 (by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨A, _, rfl⟩ := hx
    exact hG_fit.of_le (Nat.le_of_lt (gr.rightChild A).isLt))
  have hm12 := writeRange_fits (grDepthBase S sentinel base) l12 _ hm11 (by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨A, _, rfl⟩ := hx
    exact hG_fit.of_le (Nat.le_of_lt (gr.leftTree.depth_lt A)))
  have hm13 := LevelAncestor.writeMem_fits (base := laBase S sentinel base) gr.leftTree hm12
    (harena.of_le (by omega))
  exact foldWrites_fits (List.finRange _) _ (fun u _ m hm =>
    (idx.fksTables u).writeMem_fits hw hm (rightEdgeEntries_fits hno hSfit hSentFit hE_fit u)
      (harena.of_le (idx.fksTableBase_add_le base u))) _ hm13

end CDAWGIndex

end Papers.arxiv_2606_31030.CDAWGGrammar
