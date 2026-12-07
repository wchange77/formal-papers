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

public import Papers.arxiv_2606_31030.SCDAWGMem
public import Papers.arxiv_2606_31030.EnumeratorTree
public import Papers.arxiv_2606_31030.WeightedAncestor
import Mathlib.Tactic.Linarith

/-!
# Linear-Space `O(ē_T)` Flat Word-RAM Layout for the Contextual Enumerator (Section 4)

This module packages the static compressed index `EnumeratorIndex` for Section 4
(`arXiv:2606.31030`, Theorem 2, `main.tex:477-566`), combining:

* `SCDAWGIndex`: `O(ē_T)`-space CDAWG blind-search/verification structure + CSR right/left edges
  (`≤ 227 * ē_T + 105` words),
* `rWA : WeightedAncestor.Structure`: Theorem 3 linear-space distance-sensitive weighted ancestor
  structure on the right enumerator tree `𝒯` (`≤ 1630 * numNodes + 40` words),
* `lWA : WeightedAncestor.Structure`: Theorem 3 weighted ancestor structure on the left enumerator
  tree `𝒯'` (`≤ 1630 * numNodes + 40` words),
* Per-node `rWeight`, `rLeafParent`, `lWeight`, `lLeafParent` arrays (`4 * numNodes` words).

Total footprint is `≤ 3491 * ē_T + 201` machine words (`O(ē_T)` space, without storing `T`).

## Main definitions

* `Papers.arxiv_2606_31030.Enumerator.EnumeratorIndex`: static compressed enumerator index.
* `Papers.arxiv_2606_31030.Enumerator.EnumeratorIndex.Rep`: flat RAM representation predicate.
* `Papers.arxiv_2606_31030.Enumerator.EnumeratorIndex.writeMem`: flat RAM serializer.

## Main results

* `Papers.arxiv_2606_31030.Enumerator.EnumeratorIndex.exists_index`: unconditional existence.
* `Papers.arxiv_2606_31030.Enumerator.EnumeratorIndex.span_le`: `span ≤ 3491 * ē_T + 201`.
* `Papers.arxiv_2606_31030.Enumerator.EnumeratorIndex.rep_writeMem`, `writeMem_fits`:
  bounded flat Word-RAM realization.
-/

public section

namespace Papers.arxiv_2606_31030.Enumerator

open Cslib.WordRAM
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.DistPred
open Papers.arxiv_2606_31030.CDAWGGrammar
open Papers.arxiv_2606_31030.Contextual

/-- Static `O(ē_T)`-space compressed enumerator index combining `SCDAWGIndex` with Theorem 3
weighted-ancestor structures on the right and left enumerator trees `𝒯` and `𝒯'`. -/
structure EnumeratorIndex (w : ℕ) (S : List ℕ) (sentinel : ℕ)
    (hno : sentinel ∉ S) (hpos : 0 < S.length) (hw_pos : 0 < w) where
  /-- Embedded `O(ē_T)`-space SCDAWG CSR + blind-search index. -/
  scdawg : SCDAWGIndex w S sentinel hno hpos
  /-- Theorem 3 weighted-ancestor structure on the right enumerator tree `𝒯`. -/
  rWA : WeightedAncestor.Structure w (rightEnumTree hno (csrRightDefault S sentinel))
    (rWeight (csrRightDefault S sentinel)) hw_pos
  /-- Theorem 3 weighted-ancestor structure on the left enumerator tree `𝒯'`. -/
  lWA : WeightedAncestor.Structure w (leftEnumTree hno (csrLeftDefault S sentinel))
    (lWeight (csrLeftDefault S sentinel)) hw_pos

namespace EnumeratorIndex

variable {w : ℕ} {S : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
  {hw_pos : 0 < w}

/-- Unconditional existence of `EnumeratorIndex` under standard word-RAM assumptions. -/
theorem exists_index (hw : 4 ≤ w) (h6 : 6 * eRight S sentinel ≤ 2 ^ w)
    (hSlen : Fits w (S.length + 1))
    (hSfit : ∀ c ∈ S, Fits w c) (hSentFit : Fits w sentinel) :
    Nonempty (EnumeratorIndex w S sentinel hno hpos (by omega)) := by
  obtain ⟨sc⟩ := SCDAWGIndex.exists_index (hno := hno) (hpos := hpos) hw h6 hSfit hSentFit
  have h6v : 6 * numNodes S sentinel ≤ 2 ^ w := by
    have := numNodes_le_eRight hno hpos; omega
  obtain ⟨rwa⟩ := WeightedAncestor.exists_structure hw
    (rightEnumTree hno (csrRightDefault S sentinel))
    (rWeight (csrRightDefault S sentinel))
    (rWeight_weaklyIncreasing hno _)
    (fun u => hSlen.of_le (rWeight_le hno _ u)) h6v
  obtain ⟨lwa⟩ := WeightedAncestor.exists_structure hw
    (leftEnumTree hno (csrLeftDefault S sentinel))
    (lWeight (csrLeftDefault S sentinel))
    (lWeight_weaklyIncreasing hno _)
    (fun v => hSlen.of_le (lWeight_le hno _ v)) h6v
  exact ⟨⟨sc, rwa, lwa⟩⟩

/-- Number of header words in `EnumeratorIndex`. -/
@[expose] def headerSize : ℕ := 16

/-- Base address of the right enumerator-tree weight array `rWeight`. -/
@[expose] def rWeightBase (base : ℕ) : ℕ := base + headerSize
/-- Base address of the right enumerator-tree leaf-parent array `rLeafParent`. -/
@[expose] def rLeafParBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  rWeightBase base + numNodes S sentinel
/-- Base address of the left enumerator-tree weight array `lWeight`. -/
@[expose] def lWeightBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  rLeafParBase S sentinel base + numNodes S sentinel
/-- Base address of the left enumerator-tree leaf-parent array `lLeafParent`. -/
@[expose] def lLeafParBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  lWeightBase S sentinel base + numNodes S sentinel
/-- Base address of the embedded `SCDAWGIndex`. -/
@[expose] def scdawgBase (S : List ℕ) (sentinel base : ℕ) : ℕ :=
  lLeafParBase S sentinel base + numNodes S sentinel
/-- Base address of the Theorem 3 weighted-ancestor structure on `𝒯`. -/
@[expose] def rWaBase (idx : EnumeratorIndex w S sentinel hno hpos hw_pos) (base : ℕ) : ℕ :=
  scdawgBase S sentinel base + idx.scdawg.span
/-- Base address of the Theorem 3 weighted-ancestor structure on `𝒯'`. -/
@[expose] def lWaBase (idx : EnumeratorIndex w S sentinel hno hpos hw_pos) (base : ℕ) : ℕ :=
  idx.rWaBase base + idx.rWA.span

/-- Total word span of `EnumeratorIndex`. -/
@[expose] def span (idx : EnumeratorIndex w S sentinel hno hpos hw_pos) : ℕ :=
  headerSize + 4 * numNodes S sentinel + idx.scdawg.span + idx.rWA.span + idx.lWA.span

/-- **Linear `O(ē_T)` static space bound**: `EnumeratorIndex` occupies
`≤ 3491 * ē_T + 201` machine words. -/
theorem span_le (idx : EnumeratorIndex w S sentinel hno hpos hw_pos) :
    idx.span ≤ 3491 * eBar S sentinel + 201 := by
  have h1 := idx.scdawg.span_le
  have h2 := idx.rWA.span_le
  have h3 := idx.lWA.span_le
  have h4 := numNodes_le_eBar hno hpos
  unfold span headerSize; omega

/-- Flat Word-RAM representation predicate for `EnumeratorIndex` at `[base, base + idx.span)`. -/
structure Rep (idx : EnumeratorIndex w S sentinel hno hpos hw_pos) (base : ℕ)
    (mem : ℕ → ℕ) : Prop where
  hdr0 : mem base = scdawgBase S sentinel base
  hdr1 : mem (base + 1) = idx.rWaBase base
  hdr2 : mem (base + 2) = idx.lWaBase base
  hdr3 : mem (base + 3) = rWeightBase base
  hdr4 : mem (base + 4) = rLeafParBase S sentinel base
  hdr5 : mem (base + 5) = lWeightBase S sentinel base
  hdr6 : mem (base + 6) = lLeafParBase S sentinel base
  rWeight_rep : ∀ u : Fin (numNodes S sentinel),
    mem (rWeightBase base + u.val) = rWeight (csrRightDefault S sentinel) u
  rLeafPar_rep : ∀ u : Fin (numNodes S sentinel),
    mem (rLeafParBase S sentinel base + u.val) =
      (rLeafParent hno (csrRightDefault S sentinel) u).val
  lWeight_rep : ∀ v : Fin (numNodes S sentinel),
    mem (lWeightBase S sentinel base + v.val) = lWeight (csrLeftDefault S sentinel) v
  lLeafPar_rep : ∀ v : Fin (numNodes S sentinel),
    mem (lLeafParBase S sentinel base + v.val) =
      (lLeafParent hno (csrLeftDefault S sentinel) v).val
  scdawg_rep : idx.scdawg.Rep (scdawgBase S sentinel base) mem
  rWA_rep : idx.rWA.Rep (idx.rWaBase base) mem
  lWA_rep : idx.lWA.Rep (idx.lWaBase base) mem

/-- Contiguous layout equations and span identity for all sub-regions of `EnumeratorIndex`. -/
theorem layout_eqs (idx : EnumeratorIndex w S sentinel hno hpos hw_pos) (base : ℕ) :
    rWeightBase base = base + 16 ∧
    rLeafParBase S sentinel base = rWeightBase base + numNodes S sentinel ∧
    lWeightBase S sentinel base = rLeafParBase S sentinel base + numNodes S sentinel ∧
    lLeafParBase S sentinel base = lWeightBase S sentinel base + numNodes S sentinel ∧
    scdawgBase S sentinel base = lLeafParBase S sentinel base + numNodes S sentinel ∧
    idx.rWaBase base = scdawgBase S sentinel base + idx.scdawg.span ∧
    idx.lWaBase base = idx.rWaBase base + idx.rWA.span ∧
    idx.lWaBase base + idx.lWA.span = base + idx.span := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold lWaBase rWaBase scdawgBase lLeafParBase lWeightBase rLeafParBase rWeightBase
    span headerSize
  omega

/-- Frame invariance for `EnumeratorIndex.Rep`. -/
theorem Rep.congr {idx : EnumeratorIndex w S sentinel hno hpos hw_pos} {base : ℕ}
    {mem₁ mem₂ : ℕ → ℕ} (h : idx.Rep base mem₁)
    (heq : ∀ a, base ≤ a → a < base + idx.span → mem₂ a = mem₁ a) :
    idx.Rep base mem₂ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp⟩ := idx.layout_eqs base
  refine ⟨(heq _ (by omega) (by omega)).trans h.hdr0,
    (heq _ (by omega) (by omega)).trans h.hdr1,
    (heq _ (by omega) (by omega)).trans h.hdr2,
    (heq _ (by omega) (by omega)).trans h.hdr3,
    (heq _ (by omega) (by omega)).trans h.hdr4,
    (heq _ (by omega) (by omega)).trans h.hdr5,
    (heq _ (by omega) (by omega)).trans h.hdr6,
    fun u => (heq _ (by omega) (by have := u.isLt; omega)).trans (h.rWeight_rep u),
    fun u => (heq _ (by omega) (by have := u.isLt; omega)).trans (h.rLeafPar_rep u),
    fun v => (heq _ (by omega) (by have := v.isLt; omega)).trans (h.lWeight_rep v),
    fun v => (heq _ (by omega) (by have := v.isLt; omega)).trans (h.lLeafPar_rep v),
    h.scdawg_rep.congr (fun a ha1 ha2 => heq a (by omega) (by omega)),
    h.rWA_rep.congr (fun a ha1 ha2 => heq a (by omega) (by omega)),
    h.lWA_rep.congr (fun a ha1 ha2 => heq a (by omega) (by omega))⟩

private def headerWords (idx : EnumeratorIndex w S sentinel hno hpos hw_pos) (base : ℕ) : List ℕ :=
  [scdawgBase S sentinel base, idx.rWaBase base, idx.lWaBase base,
   rWeightBase base, rLeafParBase S sentinel base,
   lWeightBase S sentinel base, lLeafParBase S sentinel base,
   0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Flat Word-RAM serializer for `EnumeratorIndex` at `[base, base + idx.span)`. -/
noncomputable def writeMem (idx : EnumeratorIndex w S sentinel hno hpos hw_pos) (base : ℕ)
    (mem : ℕ → ℕ) : ℕ → ℕ :=
  let m0 := writeRange base (idx.headerWords base) mem
  let m1 := writeRange (rWeightBase base)
    ((List.finRange (numNodes S sentinel)).map (rWeight (csrRightDefault S sentinel))) m0
  let m2 := writeRange (rLeafParBase S sentinel base)
    ((List.finRange (numNodes S sentinel)).map fun u =>
      (rLeafParent hno (csrRightDefault S sentinel) u).val) m1
  let m3 := writeRange (lWeightBase S sentinel base)
    ((List.finRange (numNodes S sentinel)).map (lWeight (csrLeftDefault S sentinel))) m2
  let m4 := writeRange (lLeafParBase S sentinel base)
    ((List.finRange (numNodes S sentinel)).map fun v =>
      (lLeafParent hno (csrLeftDefault S sentinel) v).val) m3
  let m5 := idx.scdawg.writeMem (scdawgBase S sentinel base) m4
  let m6 := idx.rWA.writeMem (idx.rWaBase base) m5
  idx.lWA.writeMem (idx.lWaBase base) m6

/-- `writeMem` preserves all memory outside `[base, base + idx.span)`. -/
theorem writeMem_outside (idx : EnumeratorIndex w S sentinel hno hpos hw_pos) (base : ℕ)
    (mem : ℕ → ℕ) {a : ℕ} (ha : a < base ∨ base + idx.span ≤ a) :
    idx.writeMem base mem a = mem a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp⟩ := idx.layout_eqs base
  unfold writeMem
  rw [WeightedAncestor.Structure.writeMem_outside _ _ _
    (by rcases ha with h | h <;> [left; right] <;> omega)]
  rw [WeightedAncestor.Structure.writeMem_outside _ _ _
    (by rcases ha with h | h <;> [left; right] <;> omega)]
  rw [SCDAWGIndex.writeMem_outside _ _ _ (by rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [List.length_map, List.length_finRange]
    rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [List.length_map, List.length_finRange]
    rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [List.length_map, List.length_finRange]
    rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [List.length_map, List.length_finRange]
    rcases ha with h | h <;> [left; right] <;> omega)]
  rw [writeRange_outside _ _ _ (by
    simp only [headerWords, List.length_cons, List.length_nil]
    rcases ha with h | h <;> [left; right] <;> omega)]

/-- `writeMem` produces a valid `EnumeratorIndex.Rep`. -/
theorem rep_writeMem (idx : EnumeratorIndex w S sentinel hno hpos hw_pos) (base : ℕ)
    (mem : ℕ → ℕ) : idx.Rep base (idx.writeMem base mem) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := idx.layout_eqs base
  let l0 := idx.headerWords base
  let l1 := (List.finRange (numNodes S sentinel)).map (rWeight (csrRightDefault S sentinel))
  let l2 := (List.finRange (numNodes S sentinel)).map fun u =>
    (rLeafParent hno (csrRightDefault S sentinel) u).val
  let l3 := (List.finRange (numNodes S sentinel)).map (lWeight (csrLeftDefault S sentinel))
  let l4 := (List.finRange (numNodes S sentinel)).map fun v =>
    (lLeafParent hno (csrLeftDefault S sentinel) v).val
  let m0 := writeRange base l0 mem
  let m1 := writeRange (rWeightBase base) l1 m0
  let m2 := writeRange (rLeafParBase S sentinel base) l2 m1
  let m3 := writeRange (lWeightBase S sentinel base) l3 m2
  let m4 := writeRange (lLeafParBase S sentinel base) l4 m3
  let m5 := idx.scdawg.writeMem (scdawgBase S sentinel base) m4
  let m6 := idx.rWA.writeMem (idx.rWaBase base) m5
  have hbelow6 : ∀ a, a < idx.rWaBase base → idx.writeMem base mem a = m5 a := fun a ha => by
    unfold writeMem
    rw [WeightedAncestor.Structure.writeMem_outside _ _ _ (Or.inl (by omega)),
      WeightedAncestor.Structure.writeMem_outside _ _ _ (Or.inl ha)]
  have hbelow5 : ∀ a, a < scdawgBase S sentinel base → idx.writeMem base mem a = m4 a :=
    fun a ha => by
      rw [hbelow6 a (by omega)]
      exact idx.scdawg.writeMem_outside (scdawgBase S sentinel base) m4 (Or.inl ha)
  have hbelow4 : ∀ a, a < lLeafParBase S sentinel base → idx.writeMem base mem a = m3 a :=
    fun a ha => (hbelow5 a (by omega)).trans (writeRange_outside _ _ _ (Or.inl ha))
  have hbelow3 : ∀ a, a < lWeightBase S sentinel base → idx.writeMem base mem a = m2 a :=
    fun a ha => (hbelow4 a (by omega)).trans (writeRange_outside _ _ _ (Or.inl ha))
  have hbelow2 : ∀ a, a < rLeafParBase S sentinel base → idx.writeMem base mem a = m1 a :=
    fun a ha => (hbelow3 a (by omega)).trans (writeRange_outside _ _ _ (Or.inl ha))
  have hbelow1 : ∀ a, a < rWeightBase base → idx.writeMem base mem a = m0 a :=
    fun a ha => (hbelow2 a (by omega)).trans (writeRange_outside _ _ _ (Or.inl ha))
  have hhdr : ∀ i (hi : i < 16), idx.writeMem base mem (base + i) = l0[i]'(by
      simp only [l0, headerWords, List.length_cons, List.length_nil]; omega) := fun i hi => by
    rw [hbelow1 _ (by omega)]
    exact writeRange_get base l0 mem (i := i) (by
      simp only [l0, headerWords, List.length_cons, List.length_nil]; omega)
  refine ⟨by simpa [l0, headerWords] using hhdr 0 (by decide),
    by simpa [l0, headerWords] using hhdr 1 (by decide),
    by simpa [l0, headerWords] using hhdr 2 (by decide),
    by simpa [l0, headerWords] using hhdr 3 (by decide),
    by simpa [l0, headerWords] using hhdr 4 (by decide),
    by simpa [l0, headerWords] using hhdr 5 (by decide),
    by simpa [l0, headerWords] using hhdr 6 (by decide),
    fun u => ?_, fun u => ?_, fun v => ?_, fun v => ?_, ?_, ?_, ?_⟩
  · rw [hbelow2 _ (by have := u.isLt; omega)]
    exact (writeRange_get _ l1 m0 (i := u.val) (by simp [l1])).trans (by simp [l1])
  · rw [hbelow3 _ (by have := u.isLt; omega)]
    exact (writeRange_get _ l2 m1 (i := u.val) (by simp [l2])).trans (by simp [l2])
  · rw [hbelow4 _ (by have := v.isLt; omega)]
    exact (writeRange_get _ l3 m2 (i := v.val) (by simp [l3])).trans (by simp [l3])
  · rw [hbelow5 _ (by have := v.isLt; omega)]
    exact (writeRange_get _ l4 m3 (i := v.val) (by simp [l4])).trans (by simp [l4])
  · exact (idx.scdawg.rep_writeMem (scdawgBase S sentinel base) m4).congr fun a _ ha2 =>
      hbelow6 a (by omega)
  · exact (idx.rWA.rep_writeMem (idx.rWaBase base) m5).congr fun a _ ha2 =>
      WeightedAncestor.Structure.writeMem_outside _ _ _ (Or.inl (by omega))
  · exact idx.lWA.rep_writeMem (idx.lWaBase base) m6

/-- Every word written by `EnumeratorIndex.writeMem` fits in `w` bits. -/
theorem writeMem_fits (hw : 4 ≤ w) (idx : EnumeratorIndex w S sentinel hno hpos hw_pos) (base : ℕ)
    (mem : ℕ → ℕ) (hmem : ∀ a, Fits w (mem a))
    (harena : Fits w (base + idx.span))
    (hSlen : Fits w (S.length + 1))
    (hSfit : ∀ c ∈ S, Fits w c) (hSentFit : Fits w sentinel) :
    ∀ a, Fits w (idx.writeMem base mem a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp⟩ := idx.layout_eqs base
  unfold writeMem
  apply WeightedAncestor.Structure.writeMem_fits hw idx.lWA _
    (fun v => hSlen.of_le (lWeight_le hno _ v)) (harena.of_le (by omega))
  apply WeightedAncestor.Structure.writeMem_fits hw idx.rWA _
    (fun u => hSlen.of_le (rWeight_le hno _ u)) (harena.of_le (by omega))
  apply SCDAWGIndex.writeMem_fits hw idx.scdawg _ _ _ (harena.of_le (by omega)) hSlen hSfit hSentFit
  apply writeRange_fits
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
        · intro x hx; rw [List.mem_map] at hx; obtain ⟨u, _, rfl⟩ := hx
          exact hSlen.of_le (rWeight_le hno _ u)
      · intro x hx; rw [List.mem_map] at hx; obtain ⟨u, _, rfl⟩ := hx
        exact harena.of_le (by have := (rLeafParent hno (csrRightDefault S sentinel) u).isLt; omega)
    · intro x hx; rw [List.mem_map] at hx; obtain ⟨v, _, rfl⟩ := hx
      exact hSlen.of_le (lWeight_le hno _ v)
  · intro x hx; rw [List.mem_map] at hx; obtain ⟨v, _, rfl⟩ := hx
    exact harena.of_le (by have := (lLeafParent hno (csrLeftDefault S sentinel) v).isLt; omega)

end EnumeratorIndex

end Papers.arxiv_2606_31030.Enumerator
