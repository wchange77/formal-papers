module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragnar Groot Koerkamp, "PtrHash: Minimal
   Perfect Hashing at RAM Throughput", arXiv:2502.15539, https://arxiv.org/abs/2502.15539, DOI:
   https://doi.org/10.4230/LIPIcs.SEA.2025.21. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2502_15539.CacheLineEF
public import Papers.arxiv_2502_15539.Defs

import Mathlib.Tactic.Linarith

/-!
# Global Remapping and End-to-End PtrHash Minimal Perfect Hashing

Formalization of global remapping (§3.4, `main.tex:600–619`) and the complete PtrHash query
architecture (§3.1, Eq. `(1)`–`(2)`, `main.tex:342–392`) of Ragnar Groot Koerkamp,
*PtrHash: Minimal Perfect Hashing at RAM Throughput* (`arXiv:2502.15539`).

## Main definitions

- `overflowSlots` / `gapSlots`: overflow positions `q₀ < … < q_{R-1}` in `[n, n')` and empty
  gap slots `L₀ < … < L_{R-1}` in `[0, n)` (`main.tex:604–608`).
- `remapArray`: predecessor-filled non-decreasing remap array `F : Fin (n' - n) → ℕ` satisfying
  `F[qᵢ - n] = Lᵢ` (`main.tex:612–615`).
- `remapQuery`: remapped hash query mapping slots `< n` to themselves and slots `≥ n` via `F`.
- `PtrHashParams`: configuration of PtrHash (`P`, `B`, `S`, key hash `h`, bucket function `γ`,
  FxHash constant `C`, seed, and reduction function `reduce`).
- `PtrHash`: complete minimal perfect hash data structure combining 8-bit pilots and a single
  global `CacheLineEF` remap table.

## Main results

- `card_overflowSlots_eq_card_gapSlots`: exact equality `|Q| = |L|` between overflow keys and
  empty gaps in `[n]` (`main.tex:607–608`).
- `monotone_remapArray` and `remapArray_at_overflow`: the predecessor-filled remap array is
  monotone non-decreasing and maps every `qᵢ - n` to `Lᵢ` (`main.tex:612–615, 623`).
- `isMPHF_remapQuery` and `isMPHF_remapQuery_remapArray`: remapping any PHF into `[n']` via `F`
  yields a minimal perfect hash function (`main.tex:609–615`).
- `PtrHashParams.no_cross_part_collision`, `PtrHashParams.isPHF_slot_iff_per_part`, and
  `PtrHashParams.not_isPHF_of_oversubscribed`: part isolation, exact per-part independence of
  pilot construction, and impossibility on oversubscribed parts (`main.tex:373–388, 470–471`).
- `PtrHash.isMPHF_buildWithCacheLineEF`: end-to-end correctness of PtrHash with `CacheLineEF`
  remapping as a minimal perfect hash function.
-/

public section

namespace Papers.arxiv_2502_15539

/-! ### Section 3.4: Overflow Slots, Gap Slots, and Predecessor-Filled Remap Array -/

/-- The overflow slots `Q = {slot(k) | k ∈ K, slot(k) ≥ n}` mapped outside `[n]`
(`main.tex:604–605`). -/
noncomputable def overflowSlots {κ : Type*} (K : Finset κ) (slot : κ → ℕ) : Finset ℕ := by
  classical
  exact (K.image slot).filter (fun s ↦ K.card ≤ s)

/-- The free gap slots `L = {s ∈ [n] | s ∉ slot '' K}` left empty inside `[n]`
(`main.tex:607–608`). -/
noncomputable def gapSlots {κ : Type*} (K : Finset κ) (slot : κ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.range K.card).filter (fun s ↦ s ∉ K.image slot)

/-- Membership characterization for `overflowSlots`. -/
theorem mem_overflowSlots {κ : Type*} {K : Finset κ} {slot : κ → ℕ} {s : ℕ} :
    s ∈ overflowSlots K slot ↔ (∃ k ∈ K, slot k = s) ∧ K.card ≤ s := by
  classical
  simp [overflowSlots]

/-- Membership characterization for `gapSlots`. -/
theorem mem_gapSlots {κ : Type*} {K : Finset κ} {slot : κ → ℕ} {s : ℕ} :
    s ∈ gapSlots K slot ↔ s < K.card ∧ ∀ k ∈ K, slot k ≠ s := by
  classical
  simp [gapSlots]

/-- Exact gap count (`main.tex:607–608`): for any perfect hash function on `n` keys, the number
`R` of keys mapping to slots `≥ n` equals the number of empty gap slots in `[n]`. -/
theorem card_overflowSlots_eq_card_gapSlots {κ : Type*} {K : Finset κ} {n' : ℕ} {slot : κ → ℕ}
    (hf : IsPHF K n' slot) :
    (overflowSlots K slot).card = (gapSlots K slot).card := by
  classical
  have hfinj := (isPHF_iff.mp hf).2
  let img := K.image slot
  let inRange := img.filter (fun s ↦ s < K.card)
  have hpart1 : inRange.card + (overflowSlots K slot).card = img.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, inRange, overflowSlots, img]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hlt : s < K.card
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, Nat.le_of_not_lt hlt⟩
    · rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_filter, inRange, overflowSlots, img] at hs1 hs2
      omega
  have himg_card : img.card = K.card := Finset.card_image_of_injOn hfinj
  have hinRange_eq : inRange = (Finset.range K.card).filter (fun s ↦ s ∈ img) := by
    ext s
    simp [inRange, img, and_comm]
  have hpart2 : inRange.card + (gapSlots K slot).card = (Finset.range K.card).card := by
    rw [hinRange_eq, ← Finset.card_union_of_disjoint]
    · congr 1
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, gapSlots, img]
      tauto
    · rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_filter, gapSlots, img] at hs1 hs2
      exact hs2.2 hs1.2
  rw [Finset.card_range] at hpart2
  omega

/-- Sorted enumeration `q₀ < q₁ < … < q_{R-1}` of `overflowSlots K slot` (`main.tex:604–605`). -/
noncomputable def overflowEnum {κ : Type*} (K : Finset κ) (slot : κ → ℕ) :
    Fin (overflowSlots K slot).card ↪o ℕ :=
  (overflowSlots K slot).orderEmbOfFin rfl

/-- Sorted enumeration `L₀ < L₁ < … < L_{R-1}` of `gapSlots K slot` (`main.tex:608`). -/
noncomputable def gapEnum {κ : Type*} (K : Finset κ) (slot : κ → ℕ) :
    Fin (gapSlots K slot).card ↪o ℕ :=
  (gapSlots K slot).orderEmbOfFin rfl

/-- Every `overflowEnum` value lies in `overflowSlots`. -/
theorem overflowEnum_mem {κ : Type*} (K : Finset κ) (slot : κ → ℕ)
    (i : Fin (overflowSlots K slot).card) :
    overflowEnum K slot i ∈ overflowSlots K slot :=
  Finset.orderEmbOfFin_mem (overflowSlots K slot) rfl i

/-- Every `gapEnum` value lies in `gapSlots`. -/
theorem gapEnum_mem {κ : Type*} (K : Finset κ) (slot : κ → ℕ)
    (i : Fin (gapSlots K slot).card) :
    gapEnum K slot i ∈ gapSlots K slot :=
  Finset.orderEmbOfFin_mem (gapSlots K slot) rfl i

/-- Every `gapEnum` value is strictly less than `K.card`. -/
theorem gapEnum_lt_card {κ : Type*} (K : Finset κ) (slot : κ → ℕ)
    (i : Fin (gapSlots K slot).card) :
    gapEnum K slot i < K.card :=
  (mem_gapSlots.mp (gapEnum_mem K slot i)).1

/-- Predecessor-filled non-decreasing remap array `F : Fin (n' - n) → ℕ` (`main.tex:612–615`):
at each defined position `qᵢ - n` it stores `Lᵢ`, and at undefined positions it repeats the
preceding defined value (with `0` before the first overflow slot). -/
noncomputable def remapArray {κ : Type*} (K : Finset κ) (n' : ℕ) (slot : κ → ℕ) :
    Fin (n' - K.card) → ℕ :=
  fun j ↦
    let c := ((overflowSlots K slot).filter (fun q ↦ q ≤ K.card + j.val)).card
    if h : 0 < c ∧ c - 1 < (gapSlots K slot).card then
      gapEnum K slot ⟨c - 1, h.2⟩
    else
      0

/-- The predecessor-filled remap array `F` is monotone non-decreasing (`main.tex:614–615, 623`). -/
theorem monotone_remapArray {κ : Type*} {K : Finset κ} {n' : ℕ} {slot : κ → ℕ}
    (hf : IsPHF K n' slot) :
    Monotone (remapArray K n' slot) := by
  intro j₁ j₂ hj
  have hcard := card_overflowSlots_eq_card_gapSlots hf
  set c₁ := ((overflowSlots K slot).filter (fun q ↦ q ≤ K.card + j₁.val)).card
  set c₂ := ((overflowSlots K slot).filter (fun q ↦ q ≤ K.card + j₂.val)).card
  have hc_le : c₁ ≤ c₂ := by
    apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    have hval : j₁.val ≤ j₂.val := hj
    exact ⟨hq.1, by omega⟩
  have hc₂_le : c₂ ≤ (gapSlots K slot).card := by
    rw [← hcard]
    exact Finset.card_filter_le _ _
  dsimp only [remapArray]
  split_ifs with h1 h2 h2
  · exact (gapEnum K slot).monotone (show (⟨c₁ - 1, h1.2⟩ : Fin _) ≤ ⟨c₂ - 1, h2.2⟩ by
      change c₁ - 1 ≤ c₂ - 1
      omega)
  · exfalso
    exact h2 ⟨by omega, by omega⟩
  · exact Nat.zero_le _
  · exact le_rfl

private theorem card_filter_le_overflowEnum {κ : Type*} (K : Finset κ) (slot : κ → ℕ)
    (i : Fin (overflowSlots K slot).card) :
    ((overflowSlots K slot).filter (fun q ↦ q ≤ overflowEnum K slot i)).card = i.val + 1 := by
  have himg :
      (Finset.univ.filter (fun r : Fin (overflowSlots K slot).card ↦ r ≤ i)).image
          (overflowEnum K slot) =
        (overflowSlots K slot).filter (fun q ↦ q ≤ overflowEnum K slot i) := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨overflowEnum_mem K slot r, (overflowEnum K slot).monotone hr⟩
    · rintro ⟨hq, hqle⟩
      have hrange : q ∈ Set.range (overflowEnum K slot) := by
        simpa [overflowEnum, Finset.range_orderEmbOfFin] using hq
      rcases hrange with ⟨r, rfl⟩
      exact ⟨r, (overflowEnum K slot).le_iff_le.mp hqle, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (overflowEnum K slot).injective]
  have hfin : (Finset.univ.filter (fun r : Fin (overflowSlots K slot).card ↦ r ≤ i)).card =
      (Finset.range (i.val + 1)).card := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have : r.val ≤ i.val := hr
      omega
    · intro hx
      exact ⟨⟨x, by omega⟩, by change x ≤ i.val; omega, rfl⟩
  rw [hfin, Finset.card_range]

/-- Every `overflowEnum` value is at least `K.card`. -/
theorem overflowEnum_ge_card {κ : Type*} (K : Finset κ) (slot : κ → ℕ)
    (i : Fin (overflowSlots K slot).card) :
    K.card ≤ overflowEnum K slot i :=
  (mem_overflowSlots.mp (overflowEnum_mem K slot i)).2

/-- For a PHF into `[n']`, every `overflowEnum` value satisfies `q - K.card < n' - K.card`. -/
theorem overflowEnum_sub_lt {κ : Type*} {K : Finset κ} {n' : ℕ} {slot : κ → ℕ}
    (hf : IsPHF K n' slot) (i : Fin (overflowSlots K slot).card) :
    overflowEnum K slot i - K.card < n' - K.card := by
  have hge := overflowEnum_ge_card K slot i
  rcases (mem_overflowSlots.mp (overflowEnum_mem K slot i)).1 with ⟨k, hk, hsk⟩
  have hlt : overflowEnum K slot i < n' := hsk ▸ (isPHF_iff.mp hf).1 k hk
  omega

/-- At every overflow slot `qᵢ`, `remapArray[qᵢ - n] = Lᵢ` (`main.tex:612–613`). -/
theorem remapArray_at_overflow {κ : Type*} {K : Finset κ} {n' : ℕ} {slot : κ → ℕ}
    (hf : IsPHF K n' slot) (i : Fin (overflowSlots K slot).card) :
    remapArray K n' slot ⟨overflowEnum K slot i - K.card, overflowEnum_sub_lt hf i⟩ =
      gapEnum K slot ⟨i.val, (card_overflowSlots_eq_card_gapSlots hf) ▸ i.isLt⟩ := by
  have hadd : K.card + (overflowEnum K slot i - K.card) = overflowEnum K slot i :=
    Nat.add_sub_of_le (overflowEnum_ge_card K slot i)
  dsimp only [remapArray]
  simp only [hadd]
  have hcount : ((overflowSlots K slot).filter (fun x ↦ x ≤ overflowEnum K slot i)).card =
      i.val + 1 :=
    card_filter_le_overflowEnum K slot i
  have hlt : i.val < (gapSlots K slot).card := (card_overflowSlots_eq_card_gapSlots hf) ▸ i.isLt
  have hcond : 0 < ((overflowSlots K slot).filter (fun x ↦ x ≤ overflowEnum K slot i)).card ∧
      ((overflowSlots K slot).filter (fun x ↦ x ≤ overflowEnum K slot i)).card - 1 <
        (gapSlots K slot).card := by
    omega
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  congr 1
  ext
  dsimp only
  omega

/-- Every entry of `remapArray` is strictly less than `K.card` (whenever `0 < K.card`), hence
fits in 40 bits whenever `K.card ≤ 2 ^ 40` (`main.tex:625, 667`). -/
theorem remapArray_lt_card {κ : Type*} {K : Finset κ} (hK : 0 < K.card) (n' : ℕ) (slot : κ → ℕ)
    (j : Fin (n' - K.card)) :
    remapArray K n' slot j < K.card := by
  dsimp only [remapArray]
  split_ifs with h
  · exact gapEnum_lt_card K slot ⟨_, h.2⟩
  · exact hK

/-- Remapped hash query `H_mphf(k)` (`main.tex:609–615`): returns `slot(k)` directly when
`slot(k) < n`, and otherwise looks up `F(slot(k) - n)`. -/
@[expose] def remapQuery {κ : Type*} (n : ℕ) (slot : κ → ℕ) (F : ℕ → ℕ) (k : κ) : ℕ :=
  if slot k < n then slot k else F (slot k - n)

/-- Global remapping theorem (`main.tex:607–615`): for any perfect hash function `slot` on `K`
into `[n']` and any lookup function `F : ℕ → ℕ` mapping each `qᵢ - n` to `Lᵢ`, `remapQuery` is a
minimal perfect hash function on `K`. -/
theorem isMPHF_remapQuery {κ : Type*} {K : Finset κ} {n' : ℕ} {slot : κ → ℕ} {F : ℕ → ℕ}
    (hf : IsPHF K n' slot)
    (hF : ∀ i : Fin (overflowSlots K slot).card,
      F (overflowEnum K slot i - K.card) =
        gapEnum K slot ⟨i.val, (card_overflowSlots_eq_card_gapSlots hf) ▸ i.isLt⟩) :
    IsMPHF K (remapQuery K.card slot F) := by
  have hfinj := (isPHF_iff.mp hf).2
  rw [isMPHF_iff_isPHF, isPHF_iff]
  have hmem_ov : ∀ k ∈ K, K.card ≤ slot k →
      ∃ i : Fin (overflowSlots K slot).card, overflowEnum K slot i = slot k := by
    intro k hk hge
    have hov : slot k ∈ overflowSlots K slot := mem_overflowSlots.mpr ⟨⟨k, hk, rfl⟩, hge⟩
    have hrange : slot k ∈ Set.range (overflowEnum K slot) := by
      simpa [overflowEnum, Finset.range_orderEmbOfFin] using hov
    exact hrange
  constructor
  · intro k hk
    dsimp [remapQuery]
    split_ifs with hlt
    · exact hlt
    · rcases hmem_ov k hk (not_lt.mp hlt) with ⟨i, hi⟩
      rw [← hi, hF i]
      exact gapEnum_lt_card K slot _
  · intro k₁ hk₁ k₂ hk₂ heq
    dsimp [remapQuery] at heq
    split_ifs at heq with h1 h2 h2
    · exact hfinj hk₁ hk₂ heq
    · rcases hmem_ov k₂ hk₂ (not_lt.mp h2) with ⟨i₂, hi₂⟩
      rw [← hi₂, hF i₂] at heq
      have hgap := (mem_gapSlots.mp (gapEnum_mem K slot
        ⟨i₂.val, (card_overflowSlots_eq_card_gapSlots hf) ▸ i₂.isLt⟩)).2 k₁ hk₁
      exact absurd heq hgap
    · rcases hmem_ov k₁ hk₁ (not_lt.mp h1) with ⟨i₁, hi₁⟩
      rw [← hi₁, hF i₁] at heq
      have hgap := (mem_gapSlots.mp (gapEnum_mem K slot
        ⟨i₁.val, (card_overflowSlots_eq_card_gapSlots hf) ▸ i₁.isLt⟩)).2 k₂ hk₂
      exact absurd heq.symm hgap
    · rcases hmem_ov k₁ hk₁ (not_lt.mp h1) with ⟨i₁, hi₁⟩
      rcases hmem_ov k₂ hk₂ (not_lt.mp h2) with ⟨i₂, hi₂⟩
      rw [← hi₁, hF i₁, ← hi₂, hF i₂] at heq
      have hidx : i₁ = i₂ := by
        have hfin : (⟨i₁.val, (card_overflowSlots_eq_card_gapSlots hf) ▸ i₁.isLt⟩ :
            Fin (gapSlots K slot).card) =
            ⟨i₂.val, (card_overflowSlots_eq_card_gapSlots hf) ▸ i₂.isLt⟩ :=
          (gapEnum K slot).injective heq
        exact Fin.ext (congrArg (fun x : Fin (gapSlots K slot).card ↦ x.val) hfin)
      have hslot : slot k₁ = slot k₂ := by rw [← hi₁, ← hi₂, hidx]
      exact hfinj hk₁ hk₂ hslot

/-- Remapping via the predecessor-filled `remapArray` yields a minimal perfect hash function. -/
theorem isMPHF_remapQuery_remapArray {κ : Type*} {K : Finset κ} {n' : ℕ} {slot : κ → ℕ}
    (hf : IsPHF K n' slot) :
    IsMPHF K (remapQuery K.card slot fun j ↦
      if h : j < n' - K.card then remapArray K n' slot ⟨j, h⟩ else 0) := by
  apply isMPHF_remapQuery hf
  intro i
  have hq_ge : K.card ≤ overflowEnum K slot i :=
    (mem_overflowSlots.mp (overflowEnum_mem K slot i)).2
  have hq_lt : overflowEnum K slot i < n' := by
    rcases (mem_overflowSlots.mp (overflowEnum_mem K slot i)).1 with ⟨k, hk, hsk⟩
    exact hsk ▸ (isPHF_iff.mp hf).1 k hk
  have hdiff : overflowEnum K slot i - K.card < n' - K.card := by omega
  simp only [hdiff, ↓reduceDIte]
  exact remapArray_at_overflow hf i

/-! ### Section 3.1: PtrHash Architecture, Part Isolation, and End-to-End MPHF -/

/-- Configuration parameters of a PtrHash data structure (`main.tex:342–442`). -/
@[ext] structure PtrHashParams (κ : Type*) where
  /-- Number of parts `P`. -/
  numParts : ℕ
  /-- Number of buckets per part `B`. -/
  bucketsPerPart : ℕ
  /-- Number of slots per part `S`. -/
  slotsPerPart : ℕ
  /-- 64-bit key hash function `h : κ → [2^64]`. -/
  keyHash : κ → BitVec 64
  /-- Bucket assignment function `γ : [0, 1) → [0, 1)`. -/
  gamma : ℝ → ℝ
  /-- 64-bit FxHash mixing constant `C` for pilots. -/
  mixConst : BitVec 64
  /-- 64-bit global seed for pilot hashing. -/
  seed : BitVec 64
  /-- Reduction function `reduce(x, S) ∈ [S]`. -/
  reduce : BitVec 64 → ℕ → ℕ

/-- Well-formedness hypotheses on `PtrHashParams`: positive dimensions `P, B, S`, bucket function
`γ : [0, 1) → [0, 1)`, and `reduce` landing in `[S]`. -/
structure PtrHashParams.WellFormed {κ : Type*} (cfg : PtrHashParams κ) : Prop where
  /-- Positive number of parts `P > 0`. -/
  numParts_pos : 0 < cfg.numParts
  /-- Positive number of buckets per part `B > 0`. -/
  bucketsPerPart_pos : 0 < cfg.bucketsPerPart
  /-- Positive number of slots per part `S > 0`. -/
  slotsPerPart_pos : 0 < cfg.slotsPerPart
  /-- Bucket assignment function maps `[0, 1)` into `[0, 1)`. -/
  gamma_mapsTo : ∀ x ∈ Set.Ico (0 : ℝ) 1, cfg.gamma x ∈ Set.Ico (0 : ℝ) 1
  /-- Reduction function always returns a slot in `[S]`. -/
  reduce_lt : ∀ x : BitVec 64, cfg.reduce x cfg.slotsPerPart < cfg.slotsPerPart

/-- Part index `part(k) := hi(P · h(k))` (`main.tex:360`). -/
@[expose] def PtrHashParams.part {κ : Type*} (cfg : PtrHashParams κ) (k : κ) : ℕ :=
  partFn cfg.numParts (cfg.keyHash k)

/-- Per-part bucket index `bucket(k) ∈ [B]` (`main.tex:362`). -/
noncomputable def PtrHashParams.localBucket {κ : Type*} (cfg : PtrHashParams κ) (k : κ) : ℕ :=
  bucketFn cfg.bucketsPerPart cfg.gamma cfg.numParts (cfg.keyHash k)

/-- Semantic formula for `PtrHashParams.localBucket`. -/
theorem PtrHashParams.localBucket_eq {κ : Type*} (cfg : PtrHashParams κ) (k : κ) :
    cfg.localBucket k = bucketFn cfg.bucketsPerPart cfg.gamma cfg.numParts (cfg.keyHash k) := by
  rfl

/-- Global bucket index `part(k) · B + bucket(k) ∈ [P · B]` (`main.tex:323–329, 370–375`). -/
noncomputable def PtrHashParams.globalBucket {κ : Type*} (cfg : PtrHashParams κ) (k : κ) : ℕ :=
  Papers.arxiv_2502_15539.globalBucket cfg.numParts cfg.bucketsPerPart cfg.gamma (cfg.keyHash k)

/-- Semantic decomposition of `PtrHashParams.globalBucket`. -/
theorem PtrHashParams.globalBucket_eq {κ : Type*} (cfg : PtrHashParams κ) (k : κ) :
    cfg.globalBucket k = cfg.part k * cfg.bucketsPerPart + cfg.localBucket k := by
  exact Papers.arxiv_2502_15539.globalBucket_eq _ _ _ _

/-- Within-part slot `reduce(h(k) ⊕ h_p(p), S)` for key `k` under 8-bit pilot `p`
(`main.tex:374`). -/
@[expose] def PtrHashParams.localSlot {κ : Type*} (cfg : PtrHashParams κ) (k : κ)
    (p : BitVec 8) : ℕ :=
  cfg.reduce (cfg.keyHash k ^^^ pilotHash 64 cfg.mixConst cfg.seed p) cfg.slotsPerPart

/-- Global slot `slot(k) := part(k) · S + reduce(h(k) ⊕ h_p(p_{globalBucket(k)}), S)`
(`main.tex:374`). -/
noncomputable def PtrHashParams.slot {κ : Type*} (cfg : PtrHashParams κ)
    (pilots : Fin (cfg.numParts * cfg.bucketsPerPart) → BitVec 8) (k : κ) : ℕ :=
  if h : cfg.globalBucket k < cfg.numParts * cfg.bucketsPerPart then
    cfg.part k * cfg.slotsPerPart + cfg.localSlot k (pilots ⟨cfg.globalBucket k, h⟩)
  else
    0

/-- For well-formed `cfg`, `cfg.part k < cfg.numParts`. -/
theorem PtrHashParams.part_lt {κ : Type*} {cfg : PtrHashParams κ} (hwf : cfg.WellFormed)
    (k : κ) : cfg.part k < cfg.numParts :=
  partFn_lt hwf.numParts_pos (cfg.keyHash k)

/-- For well-formed `cfg`, `cfg.localBucket k < cfg.bucketsPerPart`. -/
theorem PtrHashParams.localBucket_lt {κ : Type*} {cfg : PtrHashParams κ} (hwf : cfg.WellFormed)
    (k : κ) : cfg.localBucket k < cfg.bucketsPerPart :=
  bucketFn_lt hwf.bucketsPerPart_pos hwf.gamma_mapsTo (cfg.keyHash k)

/-- For well-formed `cfg`, `cfg.globalBucket k < cfg.numParts * cfg.bucketsPerPart`. -/
theorem PtrHashParams.globalBucket_lt {κ : Type*} {cfg : PtrHashParams κ} (hwf : cfg.WellFormed)
    (k : κ) : cfg.globalBucket k < cfg.numParts * cfg.bucketsPerPart :=
  Papers.arxiv_2502_15539.globalBucket_lt hwf.numParts_pos hwf.bucketsPerPart_pos
    hwf.gamma_mapsTo (cfg.keyHash k)

/-- For well-formed `cfg`, `cfg.slot pilots k` equals `part(k) * S + localSlot(k, pilot)`. -/
theorem PtrHashParams.slot_eq {κ : Type*} {cfg : PtrHashParams κ} (hwf : cfg.WellFormed)
    (pilots : Fin (cfg.numParts * cfg.bucketsPerPart) → BitVec 8) (k : κ) :
    cfg.slot pilots k =
      cfg.part k * cfg.slotsPerPart +
        cfg.localSlot k (pilots ⟨cfg.globalBucket k, cfg.globalBucket_lt hwf k⟩) := by
  dsimp [PtrHashParams.slot]
  simp only [cfg.globalBucket_lt hwf k, ↓reduceDIte]

/-- For well-formed `cfg`, `cfg.slot pilots k < P * S` (`main.tex:367–375`). -/
theorem PtrHashParams.slot_lt {κ : Type*} {cfg : PtrHashParams κ} (hwf : cfg.WellFormed)
    (pilots : Fin (cfg.numParts * cfg.bucketsPerPart) → BitVec 8) (k : κ) :
    cfg.slot pilots k < cfg.numParts * cfg.slotsPerPart := by
  rw [cfg.slot_eq hwf]
  have hp := cfg.part_lt hwf k
  have hl : cfg.localSlot k (pilots ⟨cfg.globalBucket k, cfg.globalBucket_lt hwf k⟩) <
      cfg.slotsPerPart := hwf.reduce_lt _
  have h1 : cfg.part k * cfg.slotsPerPart + cfg.slotsPerPart ≤ cfg.numParts * cfg.slotsPerPart := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hp
  omega

/-- Recovering the part index from a slot: `slot(k) / S = part(k)` (`main.tex:374, 381–386`). -/
theorem PtrHashParams.slot_div_slotsPerPart {κ : Type*} {cfg : PtrHashParams κ}
    (hwf : cfg.WellFormed) (pilots : Fin (cfg.numParts * cfg.bucketsPerPart) → BitVec 8) (k : κ) :
    cfg.slot pilots k / cfg.slotsPerPart = cfg.part k := by
  rw [cfg.slot_eq hwf]
  have hl : cfg.localSlot k (pilots ⟨cfg.globalBucket k, cfg.globalBucket_lt hwf k⟩) <
      cfg.slotsPerPart := hwf.reduce_lt _
  rw [Nat.mul_comm (cfg.part k) cfg.slotsPerPart, Nat.mul_add_div hwf.slotsPerPart_pos,
    Nat.div_eq_of_lt hl, Nat.add_zero]

/-- Recovering the local slot from a global slot: `slot(k) mod S = localSlot(k, pilot)`. -/
theorem PtrHashParams.slot_mod_slotsPerPart {κ : Type*} {cfg : PtrHashParams κ}
    (hwf : cfg.WellFormed) (pilots : Fin (cfg.numParts * cfg.bucketsPerPart) → BitVec 8) (k : κ) :
    cfg.slot pilots k % cfg.slotsPerPart =
      cfg.localSlot k (pilots ⟨cfg.globalBucket k, cfg.globalBucket_lt hwf k⟩) := by
  rw [cfg.slot_eq hwf]
  have hl : cfg.localSlot k (pilots ⟨cfg.globalBucket k, cfg.globalBucket_lt hwf k⟩) <
      cfg.slotsPerPart := hwf.reduce_lt _
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]

/-- Part isolation: keys in distinct parts never collide in `cfg.slot` (`main.tex:374, 381–386`).
-/
theorem PtrHashParams.no_cross_part_collision {κ : Type*} {cfg : PtrHashParams κ}
    (hwf : cfg.WellFormed) (pilots : Fin (cfg.numParts * cfg.bucketsPerPart) → BitVec 8)
    {k₁ k₂ : κ} (hne : cfg.part k₁ ≠ cfg.part k₂) :
    cfg.slot pilots k₁ ≠ cfg.slot pilots k₂ := by
  intro heq
  have hdiv := congrArg (· / cfg.slotsPerPart) heq
  rw [cfg.slot_div_slotsPerPart hwf, cfg.slot_div_slotsPerPart hwf] at hdiv
  exact hne hdiv

/-- Per-part pilot extraction: slice the global pilot table `Fin (P * B) → BitVec 8` to part `p`.
-/
@[expose] def slicePartPilots {P B : ℕ} (pilots : Fin (P * B) → BitVec 8) (p : Fin P) :
    Fin B → BitVec 8 :=
  fun b ↦ pilots ⟨p.val * B + b.val, by
    have h1 : p.val * B + B ≤ P * B := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right B p.isLt
    omega⟩

/-- Evaluation formula for `slicePartPilots`. -/
theorem slicePartPilots_apply {P B : ℕ} (pilots : Fin (P * B) → BitVec 8) (p : Fin P)
    (b : Fin B) :
    slicePartPilots pilots p b = pilots ⟨p.val * B + b.val, by
      have h1 : p.val * B + B ≤ P * B := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right B p.isLt
      omega⟩ :=
  rfl

/-- Per-part independence theorem (`main.tex:374, 453, 499–500`): the global slot function
`cfg.slot pilots` is a perfect hash function on `K` into `[P * S]` if and only if, independently
for every part `p ∈ [P]`, the part's pilots place all keys in part `p` collision-freely into
`[S]`. -/
theorem PtrHashParams.isPHF_slot_iff_per_part {κ : Type*} {cfg : PtrHashParams κ}
    (hwf : cfg.WellFormed) (K : Finset κ)
    (pilots : Fin (cfg.numParts * cfg.bucketsPerPart) → BitVec 8) :
    IsPHF K (cfg.numParts * cfg.slotsPerPart) (cfg.slot pilots) ↔
      ∀ p : Fin cfg.numParts,
        Set.InjOn
          (fun k ↦ cfg.localSlot k (slicePartPilots pilots p
            ⟨cfg.localBucket k, cfg.localBucket_lt hwf k⟩))
          (K.filter fun k ↦ cfg.part k = p.val) := by
  constructor
  · intro hphf p k₁ hk₁ k₂ hk₂ heq
    have hk₁' := Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)
    have hk₂' := Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)
    apply (isPHF_iff.mp hphf).2 hk₁'.1 hk₂'.1
    rw [cfg.slot_eq hwf, cfg.slot_eq hwf, hk₁'.2, hk₂'.2]
    congr 1
    have hg₁ : (⟨cfg.globalBucket k₁, cfg.globalBucket_lt hwf k₁⟩ :
        Fin (cfg.numParts * cfg.bucketsPerPart)) =
        ⟨p.val * cfg.bucketsPerPart + cfg.localBucket k₁, by
          have h1 : p.val * cfg.bucketsPerPart + cfg.bucketsPerPart ≤
              cfg.numParts * cfg.bucketsPerPart := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ p.isLt
          have := cfg.localBucket_lt hwf k₁
          omega⟩ := by
      ext
      dsimp only
      rw [cfg.globalBucket_eq, hk₁'.2]
    have hg₂ : (⟨cfg.globalBucket k₂, cfg.globalBucket_lt hwf k₂⟩ :
        Fin (cfg.numParts * cfg.bucketsPerPart)) =
        ⟨p.val * cfg.bucketsPerPart + cfg.localBucket k₂, by
          have h1 : p.val * cfg.bucketsPerPart + cfg.bucketsPerPart ≤
              cfg.numParts * cfg.bucketsPerPart := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ p.isLt
          have := cfg.localBucket_lt hwf k₂
          omega⟩ := by
      ext
      dsimp only
      rw [cfg.globalBucket_eq, hk₂'.2]
    simpa [slicePartPilots, hg₁, hg₂] using heq
  · intro hparts
    rw [isPHF_iff]
    refine ⟨fun k _ ↦ cfg.slot_lt hwf pilots k, ?_⟩
    intro k₁ hk₁ k₂ hk₂ heq
    have hp_eq : cfg.part k₁ = cfg.part k₂ := by
      have hdiv := congrArg (· / cfg.slotsPerPart) heq
      rwa [cfg.slot_div_slotsPerPart hwf, cfg.slot_div_slotsPerPart hwf] at hdiv
    set p : Fin cfg.numParts := ⟨cfg.part k₁, cfg.part_lt hwf k₁⟩
    have hmem₁ : k₁ ∈ (K.filter fun k ↦ cfg.part k = p.val : Finset κ) :=
      Finset.mem_filter.mpr ⟨hk₁, rfl⟩
    have hmem₂ : k₂ ∈ (K.filter fun k ↦ cfg.part k = p.val : Finset κ) :=
      Finset.mem_filter.mpr ⟨hk₂, hp_eq.symm⟩
    have hmod := congrArg (· % cfg.slotsPerPart) heq
    rw [cfg.slot_mod_slotsPerPart hwf, cfg.slot_mod_slotsPerPart hwf] at hmod
    have hg₁ : (⟨cfg.globalBucket k₁, cfg.globalBucket_lt hwf k₁⟩ :
        Fin (cfg.numParts * cfg.bucketsPerPart)) =
        ⟨p.val * cfg.bucketsPerPart + cfg.localBucket k₁, by
          have h1 : p.val * cfg.bucketsPerPart + cfg.bucketsPerPart ≤
              cfg.numParts * cfg.bucketsPerPart := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ p.isLt
          have := cfg.localBucket_lt hwf k₁
          omega⟩ := by
      ext
      exact cfg.globalBucket_eq k₁
    have hg₂ : (⟨cfg.globalBucket k₂, cfg.globalBucket_lt hwf k₂⟩ :
        Fin (cfg.numParts * cfg.bucketsPerPart)) =
        ⟨p.val * cfg.bucketsPerPart + cfg.localBucket k₂, by
          have h1 : p.val * cfg.bucketsPerPart + cfg.bucketsPerPart ≤
              cfg.numParts * cfg.bucketsPerPart := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ p.isLt
          have := cfg.localBucket_lt hwf k₂
          omega⟩ := by
      ext
      dsimp only [p]
      rw [cfg.globalBucket_eq, hp_eq]
    rw [hg₁, hg₂] at hmod
    exact hparts p hmem₁ hmem₂ hmod

/-- Oversubscription impossibility (`main.tex:470–471`): if any part receives strictly more than
`S` keys, no 8-bit pilot array can yield a collision-free `PtrHash` placement. -/
theorem PtrHashParams.not_isPHF_of_oversubscribed {κ : Type*} {cfg : PtrHashParams κ}
    (hwf : cfg.WellFormed) {K : Finset κ} (p : Fin cfg.numParts)
    (hover : cfg.slotsPerPart < (K.filter fun k ↦ cfg.part k = p.val).card)
    (pilots : Fin (cfg.numParts * cfg.bucketsPerPart) → BitVec 8) :
    ¬ IsPHF K (cfg.numParts * cfg.slotsPerPart) (cfg.slot pilots) := by
  intro hphf
  have hinj := (cfg.isPHF_slot_iff_per_part hwf K pilots).mp hphf p
  have hlocal_phf : IsPHF (K.filter fun k ↦ cfg.part k = p.val) cfg.slotsPerPart
      (fun k ↦ cfg.localSlot k (slicePartPilots pilots p
        ⟨cfg.localBucket k, cfg.localBucket_lt hwf k⟩)) :=
    isPHF_iff.mpr ⟨fun _ _ ↦ hwf.reduce_lt _, hinj⟩
  have hle := card_le_of_isPHF hlocal_phf
  omega

/-- Complete PtrHash minimal perfect hash data structure (`main.tex:315–392, 620–675`),
consisting of configuration parameters, the key count `n`, the flat array of `P · B` 8-bit
pilots, and a single global `CacheLineEF` remap table. -/
@[ext] structure PtrHash (κ : Type*) where
  /-- Hash, part, bucket, and slot configuration. -/
  cfg : PtrHashParams κ
  /-- Number of keys `n`. -/
  numKeys : ℕ
  /-- Flat array of fixed-width 8-bit pilots, one per bucket across all parts. -/
  pilots : Fin (cfg.numParts * cfg.bucketsPerPart) → BitVec 8
  /-- Single global `CacheLineEF` remap table for slots in `[n, P · S)`. -/
  remap : CacheLineEF (cfg.numParts * cfg.slotsPerPart - numKeys)

/-- PtrHash minimal perfect hash query (`main.tex:374, 609–662`): computes `s = slot(k)`;
if `s < n` returns `s`, otherwise looks up `s - n` in the global `CacheLineEF` remap table. -/
noncomputable def PtrHash.query {κ : Type*} (ph : PtrHash κ) (k : κ) : ℕ :=
  let s := ph.cfg.slot ph.pilots k
  if s < ph.numKeys then
    s
  else if h : s - ph.numKeys < ph.cfg.numParts * ph.cfg.slotsPerPart - ph.numKeys then
    (ph.remap.lookup ⟨s - ph.numKeys, h⟩).getD 0
  else
    0

/-- Build a complete `PtrHash` data structure with a `CacheLineEF` remap table from a key set `K`
and a pilot table `pilots`. -/
noncomputable def PtrHash.buildWithCacheLineEF {κ : Type*} (cfg : PtrHashParams κ)
    (K : Finset κ) (pilots : Fin (cfg.numParts * cfg.bucketsPerPart) → BitVec 8) :
    PtrHash κ where
  cfg := cfg
  numKeys := K.card
  pilots := pilots
  remap := CacheLineEF.encode (cfg.numParts * cfg.slotsPerPart - K.card)
    (remapArray K (cfg.numParts * cfg.slotsPerPart) (cfg.slot pilots))

/-- End-to-end PtrHash + CacheLineEF Minimal Perfect Hash Function theorem
(`main.tex:315–392, 600–675`): given well-formed parameters `cfg`, a key set `K` of at most
`2 ^ 40` keys, per-part collision-free 8-bit pilots `pilots`, and the CacheLineEF chunk-span
condition on the predecessor-filled remap array, `(PtrHash.buildWithCacheLineEF cfg K pilots).query`
is a minimal perfect hash function on `K`. -/
theorem PtrHash.isMPHF_buildWithCacheLineEF {κ : Type*} {cfg : PtrHashParams κ}
    (hwf : cfg.WellFormed) {K : Finset κ} (h40 : K.card ≤ 2 ^ 40)
    {pilots : Fin (cfg.numParts * cfg.bucketsPerPart) → BitVec 8}
    (hparts : ∀ p : Fin cfg.numParts,
      Set.InjOn
        (fun k ↦ cfg.localSlot k (slicePartPilots pilots p
          ⟨cfg.localBucket k, cfg.localBucket_lt hwf k⟩))
        (K.filter fun k ↦ cfg.part k = p.val))
    (hfit : CacheLineEF.FitsChunks (cfg.numParts * cfg.slotsPerPart - K.card)
      (remapArray K (cfg.numParts * cfg.slotsPerPart) (cfg.slot pilots))) :
    IsMPHF K (PtrHash.buildWithCacheLineEF cfg K pilots).query := by
  have hphf : IsPHF K (cfg.numParts * cfg.slotsPerPart) (cfg.slot pilots) :=
    (cfg.isPHF_slot_iff_per_part hwf K pilots).mpr hparts
  set n' := cfg.numParts * cfg.slotsPerPart
  set F := remapArray K n' (cfg.slot pilots)
  have hF_mono : Monotone F := monotone_remapArray hphf
  have hF_40 : ∀ j : Fin (n' - K.card), F j < 2 ^ 40 := by
    intro j
    by_cases hK0 : K.card = 0
    · dsimp [F, remapArray]
      have hgap0 : (gapSlots K (cfg.slot pilots)).card = 0 := by
        have hsub : gapSlots K (cfg.slot pilots) ⊆ Finset.range K.card := Finset.filter_subset _ _
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range, hK0] at hle
        omega
      split_ifs with hc
      · omega
      · positivity
    · exact (remapArray_lt_card (Nat.pos_of_ne_zero hK0) n' (cfg.slot pilots) j).trans_le h40
  have hlookup : ∀ j : Fin (n' - K.card),
      (CacheLineEF.encode (n' - K.card) F).lookup j = some (F j) :=
    CacheLineEF.lookup_encode hF_mono hF_40 hfit
  have hEq : (PtrHash.buildWithCacheLineEF cfg K pilots).query =
      remapQuery K.card (cfg.slot pilots) (fun j ↦
        if h : j < n' - K.card then
          ((CacheLineEF.encode (n' - K.card) F).lookup ⟨j, h⟩).getD 0
        else 0) := by
    ext k
    rfl
  rw [hEq]
  apply isMPHF_remapQuery hphf
  intro i
  have hq_ge : K.card ≤ overflowEnum K (cfg.slot pilots) i :=
    (mem_overflowSlots.mp (overflowEnum_mem K (cfg.slot pilots) i)).2
  have hq_lt : overflowEnum K (cfg.slot pilots) i < n' := by
    rcases (mem_overflowSlots.mp (overflowEnum_mem K (cfg.slot pilots) i)).1 with ⟨k, hk, hsk⟩
    exact hsk ▸ (isPHF_iff.mp hphf).1 k hk
  have hdiff : overflowEnum K (cfg.slot pilots) i - K.card < n' - K.card := by omega
  simp only [hdiff, ↓reduceDIte]
  rw [hlookup ⟨overflowEnum K (cfg.slot pilots) i - K.card, hdiff⟩]
  exact remapArray_at_overflow hphf i

end Papers.arxiv_2502_15539

end
