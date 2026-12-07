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

public import Papers.arxiv_2502_15539.BucketFunctions
public import Papers.arxiv_2502_15539.Construction

import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Hypothesis Witnesses for PtrHash

Unconditional concrete intended-domain witnesses confirming that the structures and headline
theorems across `Defs`, `BucketFunctions`, `CacheLineEF`, `Remapping`, and `Construction` are
jointly inhabited on non-degenerate inputs (with no vacuous or trivial `0`/`∅`/`Fin 0`/`Fin 1`
instances).

## Main results

- `witness_ptrHash_mphf`: concrete 6-key, 2-part, 2-bucket/part, 4-slot/part PtrHash instance
  using the literal 64-bit FxHash mixing constant `0x517cc1b727220a95`, odd-constant key hashing,
  power-of-two reduction, 8-bit pilots, genuine overflow remapping (`|Q| = 1`), and `CacheLineEF`
  encoding, proved to be a minimal perfect hash function `IsMPHF`.
- `witness_cacheLineEF_full_chunk`: concrete 44-element strictly increasing sequence spanning
  `12_951` across `51` `2^8`-boundaries with non-zero 32-bit offset `390`, proving exact popcount
  `44` and lossless recovery via both `lookup` and 64-bit popcount-split `lookupSplit`.
- `witness_hashEvict_eviction`: concrete 3-bucket, 4-slot part demonstrating both an explicit
  non-empty eviction step (`collidingBuckets ≠ ∅`, `collisionWeight = 1 > 0`) preserving
  `PartState.Valid` and end-to-end `hashEvictDefault` execution certified by
  `hashEvictDefault_sound`.
-/

public section

namespace Papers.arxiv_2502_15539

open Cslib.DataStructure.Dictionary.KickTree

/-! ### Witness 1: End-to-End PtrHash + CacheLineEF Minimal Perfect Hash Function -/

/-- The 64-bit FxHash mixing constant `0x517cc1b727220a95` (odd, hence invertible mod `2^64`). -/
@[expose] def fxHashMixConst : BitVec 64 :=
  BitVec.ofNat 64 0x517cc1b727220a95

/-- Concrete 64-bit global seed used in the end-to-end PtrHash witness. -/
@[expose] def witnessSeed : BitVec 64 :=
  BitVec.ofNat 64 0x123456789abcdef1

/-- Concrete PtrHash configuration (`P = 2`, `B = 2`, `S = 4`, FxHash on `BitVec 64`,
linear bucket function `γ₁`, and power-of-two reduction `reducePow2`). -/
@[expose] def witnessPtrHashCfg : PtrHashParams (BitVec 64) where
  numParts := 2
  bucketsPerPart := 2
  slotsPerPart := 4
  keyHash := fxHash 64 fxHashMixConst
  gamma := gammaLinear
  mixConst := fxHashMixConst
  seed := witnessSeed
  reduce := reducePow2 fxHashMixConst

/-- Concrete 6-key set `{1, 2, 3, 5, 7, 10} ⊆ BitVec 64`. -/
@[expose] def witnessKeys : Finset (BitVec 64) :=
  {1#64, 2#64, 3#64, 5#64, 7#64, 10#64}

/-- Concrete 8-bit pilot table for `witnessPtrHashCfg` (`p₀ = 0, p₁ = 0, p₂ = 0, p₃ = 5`). -/
@[expose] def witnessPilots : Fin (2 * 2) → BitVec 8
  | ⟨0, _⟩ => 0#8
  | ⟨1, _⟩ => 0#8
  | ⟨2, _⟩ => 0#8
  | ⟨3, _⟩ => 5#8

/-- `witnessPtrHashCfg` satisfies all `PtrHashParams.WellFormed` hypotheses. -/
theorem witnessPtrHashCfg_wellFormed : witnessPtrHashCfg.WellFormed where
  numParts_pos := by decide
  bucketsPerPart_pos := by decide
  slotsPerPart_pos := by decide
  gamma_mapsTo := gammaLinear_mapsTo_Ico
  reduce_lt := fun x ↦ reducePow2_lt fxHashMixConst x (by decide)

private theorem witness_localBucket_eq (k : BitVec 64) :
    witnessPtrHashCfg.localBucket k = hi64 2 (lo64 2 (fxHash 64 fxHashMixConst k).toNat) := by
  rw [PtrHashParams.localBucket_eq]
  exact bucketFn_gammaLinear 2 2 (fxHash 64 fxHashMixConst k)

private theorem witness_globalBucket_eq (k : BitVec 64) :
    witnessPtrHashCfg.globalBucket k =
      hi64 2 (fxHash 64 fxHashMixConst k).toNat * 2 +
        hi64 2 (lo64 2 (fxHash 64 fxHashMixConst k).toNat) := by
  rw [PtrHashParams.globalBucket_eq, witness_localBucket_eq]
  rfl

private theorem witness_slot_eval (k : BitVec 64) :
    witnessPtrHashCfg.slot witnessPilots k =
      hi64 2 (fxHash 64 fxHashMixConst k).toNat * 4 +
        reducePow2 fxHashMixConst
          (fxHash 64 fxHashMixConst k ^^^
            pilotHash 64 fxHashMixConst witnessSeed
              (witnessPilots ⟨witnessPtrHashCfg.globalBucket k,
                witnessPtrHashCfg.globalBucket_lt witnessPtrHashCfg_wellFormed k⟩)) 4 :=
  witnessPtrHashCfg.slot_eq witnessPtrHashCfg_wellFormed witnessPilots k

/-- Unconditional non-degenerate end-to-end PtrHash + CacheLineEF witness: on 6 distinct 64-bit
keys with literal FxHash mixing constant `0x517cc1b727220a95`, `P = 2`, `B = 2`, `S = 4`,
`witnessPilots` produces a valid PHF with genuine overflow remapping (`slot(3) = 6 ≥ 6`), and
`(PtrHash.buildWithCacheLineEF witnessPtrHashCfg witnessKeys witnessPilots).query` is an MPHF
bijectively mapping the 6 keys onto `{0, …, 5}`. -/
theorem witness_ptrHash_mphf :
    witnessKeys.card = 6 ∧
      Odd fxHashMixConst.toNat ∧
      witnessPtrHashCfg.slot witnessPilots 3#64 = 6 ∧
      0 < (overflowSlots witnessKeys (witnessPtrHashCfg.slot witnessPilots)).card ∧
      IsMPHF witnessKeys
        (PtrHash.buildWithCacheLineEF witnessPtrHashCfg witnessKeys witnessPilots).query := by
  have hcard : witnessKeys.card = 6 := by decide
  have hodd : Odd fxHashMixConst.toNat := ⟨0x517cc1b727220a95 / 2, by decide⟩
  have hpart_val : ∀ k : BitVec 64,
      witnessPtrHashCfg.part k = hi64 2 (fxHash 64 fxHashMixConst k).toNat :=
    fun _ ↦ rfl
  have hslot3 : witnessPtrHashCfg.slot witnessPilots 3#64 = 6 := by
    rw [witness_slot_eval]
    have hgb : witnessPtrHashCfg.globalBucket 3#64 = 3 := by
      rw [witness_globalBucket_eq]
      decide
    have hidx : (⟨witnessPtrHashCfg.globalBucket 3#64,
        witnessPtrHashCfg.globalBucket_lt witnessPtrHashCfg_wellFormed 3#64⟩ : Fin (2 * 2)) =
        ⟨3, by decide⟩ := Fin.ext hgb
    rw [hidx]
    decide
  have hparts : ∀ p : Fin witnessPtrHashCfg.numParts,
      Set.InjOn
        (fun k ↦ witnessPtrHashCfg.localSlot k (slicePartPilots witnessPilots p
          ⟨witnessPtrHashCfg.localBucket k,
            witnessPtrHashCfg.localBucket_lt witnessPtrHashCfg_wellFormed k⟩))
        (witnessKeys.filter fun k ↦ witnessPtrHashCfg.part k = p.val) := by
    intro p k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have hk₁' := Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)
    have hk₂' := Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)
    have hmem₁ : k₁ = 1#64 ∨ k₁ = 2#64 ∨ k₁ = 3#64 ∨ k₁ = 5#64 ∨ k₁ = 7#64 ∨ k₁ = 10#64 := by
      simpa [witnessKeys] using hk₁'.1
    have hmem₂ : k₂ = 1#64 ∨ k₂ = 2#64 ∨ k₂ = 3#64 ∨ k₂ = 5#64 ∨ k₂ = 7#64 ∨ k₂ = 10#64 := by
      simpa [witnessKeys] using hk₂'.1
    have hlb₁ : (⟨witnessPtrHashCfg.localBucket k₁,
        witnessPtrHashCfg.localBucket_lt witnessPtrHashCfg_wellFormed k₁⟩ : Fin 2) =
        ⟨hi64 2 (lo64 2 (fxHash 64 fxHashMixConst k₁).toNat), by
          rw [← witness_localBucket_eq]
          exact witnessPtrHashCfg.localBucket_lt witnessPtrHashCfg_wellFormed k₁⟩ :=
      Fin.ext (witness_localBucket_eq k₁)
    have hlb₂ : (⟨witnessPtrHashCfg.localBucket k₂,
        witnessPtrHashCfg.localBucket_lt witnessPtrHashCfg_wellFormed k₂⟩ : Fin 2) =
        ⟨hi64 2 (lo64 2 (fxHash 64 fxHashMixConst k₂).toNat), by
          rw [← witness_localBucket_eq]
          exact witnessPtrHashCfg.localBucket_lt witnessPtrHashCfg_wellFormed k₂⟩ :=
      Fin.ext (witness_localBucket_eq k₂)
    rw [hlb₁, hlb₂] at heq
    have hp₁ := hk₁'.2
    have hp₂ := hk₂'.2
    rw [hpart_val] at hp₁ hp₂
    fin_cases p <;>
      rcases hmem₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hmem₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; revert hp₁; decide)
      | (exfalso; revert hp₂; decide)
      | (exfalso; revert heq; decide)
  have hphf : IsPHF witnessKeys (2 * 4) (witnessPtrHashCfg.slot witnessPilots) :=
    (witnessPtrHashCfg.isPHF_slot_iff_per_part witnessPtrHashCfg_wellFormed
      witnessKeys witnessPilots).mpr hparts
  have hfit : CacheLineEF.FitsChunks
      (witnessPtrHashCfg.numParts * witnessPtrHashCfg.slotsPerPart - witnessKeys.card)
      (remapArray witnessKeys (witnessPtrHashCfg.numParts * witnessPtrHashCfg.slotsPerPart)
        (witnessPtrHashCfg.slot witnessPilots)) := by
    apply CacheLineEF.fitsChunks_of_chunk_span_le (monotone_remapArray hphf)
    intro c
    have hlt1 : remapArray witnessKeys (2 * 4) (witnessPtrHashCfg.slot witnessPilots)
        ⟨44 * c.val + (clefSliceLen (2 * 4 - witnessKeys.card) c - 1),
          clefChunkEnd_lt (2 * 4 - witnessKeys.card) c⟩ < witnessKeys.card :=
      remapArray_lt_card (by omega) (2 * 4) _ _
    have hmax : clefMaxSpan = 21504 := by decide
    omega
  have hov : 0 < (overflowSlots witnessKeys (witnessPtrHashCfg.slot witnessPilots)).card := by
    apply Finset.card_pos.mpr
    refine ⟨6, mem_overflowSlots.mpr ⟨⟨3#64, by decide, hslot3⟩, by omega⟩⟩
  refine ⟨hcard, hodd, hslot3, hov, ?_⟩
  exact PtrHash.isMPHF_buildWithCacheLineEF witnessPtrHashCfg_wellFormed
    (by omega) hparts hfit

/-! ### Witness 2: Full 44-Element Non-Uniform CacheLineEF Chunk -/

/-- Concrete strictly increasing 44-element sequence with base offset `100_000` (`> 2^16`),
non-uniform adjacent strides (`317` and `232`), total span `12_951 ≤ 21_504`, and average stride
`≈ 301.2 ≤ 500`. -/
@[expose] def witnessClefValues (i : Fin 44) : ℕ :=
  100000 + 300 * i.val + 17 * (i.val % 5)

/-- Unconditional non-degenerate full 44-element CacheLineEF witness proving exact popcount `44`
and lossless round-trip recovery under both `lookup` and 64-bit `popcount`-split `lookupSplit`. -/
theorem witness_cacheLineEF_full_chunk :
    let chunk := CacheLineEFChunk.encode 44 (by decide) le_rfl witnessClefValues
    chunk.offset.toNat = 390 ∧
      FourRussians.popcount 128 chunk.upper.toFin = 44 ∧
      (∀ i : Fin 44, chunk.lookup i = some (witnessClefValues i)) ∧
      (∀ i : Fin 44, chunk.lookupSplit i = some (witnessClefValues i)) := by
  have hmono : Monotone witnessClefValues := by
    intro i j hij
    dsimp [witnessClefValues]
    have hval : i.val ≤ j.val := hij
    by_cases heq : i.val = j.val
    · rw [heq]
    · have hlt : i.val + 1 ≤ j.val := by omega
      have hm₁ : i.val % 5 < 5 := Nat.mod_lt _ (by decide)
      omega
  have hstride :
      ((witnessClefValues ⟨43, by decide⟩ - witnessClefValues ⟨0, by decide⟩ : ℕ) : ℝ) / 43 ≤
        500 := by
    have hdiff : witnessClefValues ⟨43, by decide⟩ - witnessClefValues ⟨0, by decide⟩ = 12951 := by
      decide
    rw [hdiff]
    norm_num
  have hfit : ∀ i : Fin 44, clefBitPos witnessClefValues (by decide) i < 128 :=
    clefBitPos_lt_128_of_avg_stride_le_500 hmono hstride
  have hoff : (CacheLineEFChunk.encode 44 (by decide) le_rfl witnessClefValues).offset.toNat =
      390 := by
    rw [CacheLineEFChunk.offset_encode]
    decide
  have hpop : FourRussians.popcount 128
      (CacheLineEFChunk.encode 44 (by decide) le_rfl witnessClefValues).upper.toFin = 44 :=
    CacheLineEFChunk.popcount_encode_upper (by decide) le_rfl hmono hfit
  have hlookup : ∀ i : Fin 44,
      (CacheLineEFChunk.encode 44 (by decide) le_rfl witnessClefValues).lookup i =
        some (witnessClefValues i) :=
    CacheLineEFChunk.lookup_encode_of_avg_stride_le_500 hmono (by decide) hstride
  refine ⟨hoff, hpop, hlookup, fun i ↦ ?_⟩
  rw [CacheLineEFChunk.lookupSplit_eq_lookup]
  exact hlookup i

/-! ### Witness 3: Non-Trivial Hash-Evict Eviction and End-to-End Part Construction -/

/-- Concrete 3-bucket partition of `Fin 4`: bucket `0` has `{0, 1}` (size 2), bucket `1` has `{2}`
(size 1), and bucket `2` has `{3}` (size 1). -/
@[expose] def witnessBuckets : Fin 3 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {2}
  | ⟨2, _⟩ => {3}

/-- Concrete local slot map `Fin 4 → BitVec 8 → Fin 4` in which pilot `0#8` places bucket `0` at
`{0, 1}`, bucket `1` at `{2}`, and bucket `2` at `{2}` (colliding with bucket `1`), while pilot
`1#8` places bucket `2` at `{3}` (free). -/
@[expose] def witnessLocalSlot (k : Fin 4) (p : BitVec 8) : Fin 4 :=
  match k.val with
  | 0 => ⟨(0 + p.toNat) % 4, Nat.mod_lt _ (by decide)⟩
  | 1 => ⟨(1 + p.toNat) % 4, Nat.mod_lt _ (by decide)⟩
  | 2 => ⟨(2 + p.toNat) % 4, Nat.mod_lt _ (by decide)⟩
  | _ => ⟨(2 + p.toNat) % 4, Nat.mod_lt _ (by decide)⟩

/-- Unconditional non-degenerate Hash-Evict witness showing:
1. a concrete valid state where inserting bucket `2` with pilot `0#8` triggers a real eviction of
   bucket `1` (quadratic collision weight `1² = 1 > 0`, `collidingBuckets = {1}`), preserving
   `PartState.Valid`;
2. end-to-end `hashEvictDefault` succeeds on `witnessBuckets` and yields a collision-free pilot
   assignment certified by `hashEvictDefault_sound`. -/
theorem witness_hashEvict_eviction :
    ∃ st : PartState 3 4,
      st.Valid witnessBuckets witnessLocalSlot ∧
      (⟨2, by decide⟩ : Fin 3) ∉ st.placed ∧
      collidingBuckets witnessBuckets witnessLocalSlot st ⟨2, by decide⟩ 0#8 =
        {⟨1, by decide⟩} ∧
      collisionWeight witnessBuckets witnessLocalSlot st ⟨2, by decide⟩ 0#8 = 1 ∧
      (evictAndPlace witnessBuckets witnessLocalSlot st ⟨2, by decide⟩ 0#8).Valid
        witnessBuckets witnessLocalSlot ∧
      ∃ pilots : Fin 3 → BitVec 8,
        hashEvictDefault witnessBuckets witnessLocalSlot = some pilots ∧
        ∀ b₁ b₂ : Fin 3, ∀ k₁ ∈ witnessBuckets b₁, ∀ k₂ ∈ witnessBuckets b₂,
          witnessLocalSlot k₁ (pilots b₁) = witnessLocalSlot k₂ (pilots b₂) →
            b₁ = b₂ ∧ k₁ = k₂ := by
  let stEmpty := PartState.empty 3 4
  have hvEmpty : stEmpty.Valid witnessBuckets witnessLocalSlot :=
    PartState.valid_empty witnessBuckets witnessLocalSlot
  have hcolEmpty0 : collidingBuckets witnessBuckets witnessLocalSlot stEmpty ⟨0, by decide⟩ 0#8 =
      ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b' hb'
    have hmem := ((mem_collidingBuckets hvEmpty _ _ _).mp hb').1
    rw [PartState.placed_empty] at hmem
    exact Finset.notMem_empty _ hmem
  have hfree0 : Set.InjOn (fun k ↦ witnessLocalSlot k 0#8) (witnessBuckets ⟨0, by decide⟩) := by
    intro a ha b hb heq
    have ha' : a = 0 ∨ a = 1 := by simpa [witnessBuckets] using ha
    have hb' : b = 0 ∨ b = 1 := by simpa [witnessBuckets] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      first | rfl | (exfalso; revert heq; decide)
  let st0 := evictAndPlace witnessBuckets witnessLocalSlot stEmpty ⟨0, by decide⟩ 0#8
  have hplaced0 : st0.placed = {⟨0, by decide⟩} := by
    rw [PartState.placed_evictAndPlace, PartState.placed_empty, Finset.empty_sdiff]
    rfl
  have hv0 : st0.Valid witnessBuckets witnessLocalSlot :=
    PartState.valid_evictAndPlace hvEmpty (by simp [stEmpty]) hfree0
  have hb1_not : (⟨1, by decide⟩ : Fin 3) ∉ st0.placed := by
    rw [hplaced0]
    decide
  have hcol01 : collidingBuckets witnessBuckets witnessLocalSlot st0 ⟨1, by decide⟩ 0#8 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b' hb'
    rcases (mem_collidingBuckets hv0 _ _ _).mp hb' with ⟨hbp, k, hk, k', hk', hslot⟩
    rw [hplaced0, Finset.mem_singleton] at hbp
    subst hbp
    have hk2 : k = 2 := by simpa [witnessBuckets] using hk
    subst hk2
    have hk'01 : k' = 0 ∨ k' = 1 := by simpa [witnessBuckets] using hk'
    have hp0 : st0.pilots ⟨0, by decide⟩ = 0#8 := by
      rw [PartState.pilots_evictAndPlace, Function.update_self]
    rw [hp0] at hslot
    rcases hk'01 with rfl | rfl <;> (exfalso; revert hslot; decide)
  have hfree1 : Set.InjOn (fun k ↦ witnessLocalSlot k 0#8) (witnessBuckets ⟨1, by decide⟩) := by
    intro a ha b hb _
    have ha' : a = 2 := by simpa [witnessBuckets] using ha
    have hb' : b = 2 := by simpa [witnessBuckets] using hb
    rw [ha', hb']
  let st1 := evictAndPlace witnessBuckets witnessLocalSlot st0 ⟨1, by decide⟩ 0#8
  have hplaced1 : st1.placed = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    rw [PartState.placed_evictAndPlace, hcol01, Finset.sdiff_empty, hplaced0]
    ext x
    simp [Finset.mem_insert, Finset.mem_singleton, or_comm]
  have hv1 : st1.Valid witnessBuckets witnessLocalSlot :=
    PartState.valid_evictAndPlace hv0 hb1_not hfree1
  have hb2_not : (⟨2, by decide⟩ : Fin 3) ∉ st1.placed := by
    rw [hplaced1]
    decide
  have hp1_0 : st1.pilots ⟨0, by decide⟩ = 0#8 := by
    rw [PartState.pilots_evictAndPlace, Function.update_of_ne (by decide),
      PartState.pilots_evictAndPlace, Function.update_self]
  have hp1_1 : st1.pilots ⟨1, by decide⟩ = 0#8 := by
    rw [PartState.pilots_evictAndPlace, Function.update_self]
  have hcol12_0 : collidingBuckets witnessBuckets witnessLocalSlot st1 ⟨2, by decide⟩ 0#8 =
      {⟨1, by decide⟩} := by
    ext b'
    rw [mem_collidingBuckets hv1]
    constructor
    · rintro ⟨hbp, k, hk, k', hk', hslot⟩
      have hk3 : k = 3 := by simpa [witnessBuckets] using hk
      subst hk3
      fin_cases b'
      · have hk'01 : k' = 0 ∨ k' = 1 := by simpa [witnessBuckets] using hk'
        rw [hp1_0] at hslot
        rcases hk'01 with rfl | rfl <;> (exfalso; revert hslot; decide)
      · exact Finset.mem_singleton_self _
      · exact absurd hbp hb2_not
    · intro hb'
      rw [Finset.mem_singleton] at hb'
      subst hb'
      refine ⟨by rw [hplaced1]; decide, 3, by simp [witnessBuckets], 2, by simp [witnessBuckets],
        ?_⟩
      rw [hp1_1]
      decide
  have hwt12_0 : collisionWeight witnessBuckets witnessLocalSlot st1 ⟨2, by decide⟩ 0#8 = 1 := by
    rw [collisionWeight_eq_sum]
    change ∑ k ∈ ({3} : Finset (Fin 4)), _ = 1
    rw [Finset.sum_singleton]
    have hown : st1.slotOwner (witnessLocalSlot 3 0#8) = some ⟨1, by decide⟩ := by
      rw [hv1.owner_iff]
      refine ⟨by rw [hplaced1]; decide, 2, by simp [witnessBuckets], ?_⟩
      rw [hp1_1]
      decide
    rw [hown]
    decide
  have hfree2 : ∀ p : BitVec 8,
      Set.InjOn (fun k ↦ witnessLocalSlot k p) (witnessBuckets ⟨2, by decide⟩) := by
    intro p a ha b hb _
    have ha' : a = 3 := by simpa [witnessBuckets] using ha
    have hb' : b = 3 := by simpa [witnessBuckets] using hb
    rw [ha', hb']
  have hv2_evict : (evictAndPlace witnessBuckets witnessLocalSlot st1 ⟨2, by decide⟩ 0#8).Valid
      witnessBuckets witnessLocalSlot :=
    PartState.valid_evictAndPlace hv1 hb2_not (hfree2 0#8)
  -- Trace `hashEvictDefault` step by step using the semantic step equations.
  have hcol12_1 : collidingBuckets witnessBuckets witnessLocalSlot st1 ⟨2, by decide⟩ 1#8 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b' hb'
    rcases (mem_collidingBuckets hv1 _ _ _).mp hb' with ⟨hbp, k, hk, k', hk', hslot⟩
    have hk3 : k = 3 := by simpa [witnessBuckets] using hk
    subst hk3
    fin_cases b'
    · have hk'01 : k' = 0 ∨ k' = 1 := by simpa [witnessBuckets] using hk'
      rw [hp1_0] at hslot
      rcases hk'01 with rfl | rfl <;> (exfalso; revert hslot; decide)
    · have hk'2 : k' = 2 := by simpa [witnessBuckets] using hk'
      subst hk'2
      rw [hp1_1] at hslot
      revert hslot; decide
    · exact absurd hbp hb2_not
  let st2 := evictAndPlace witnessBuckets witnessLocalSlot st1 ⟨2, by decide⟩ 1#8
  have hplaced2 : st2.placed = Finset.univ := by
    rw [PartState.placed_evictAndPlace, hcol12_1, Finset.sdiff_empty, hplaced1]
    ext b
    fin_cases b <;> decide
  have hpick0 : chooseLargestUnplaced witnessBuckets stEmpty.placed = some ⟨0, by decide⟩ := by
    apply chooseLargestUnplaced_eq_of_gt (by simp [stEmpty])
    intro b' _ hne
    fin_cases b'
    · exact absurd rfl hne
    · decide
    · decide
  have hbp0 : chooseBestPilot witnessBuckets witnessLocalSlot stEmpty ⟨0, by decide⟩ = some 0#8 :=
    chooseBestPilot_eq_zero hfree0 ((collisionWeight_eq_zero_iff hvEmpty _ _).mpr hcolEmpty0)
  have hpick1 : chooseLargestUnplaced witnessBuckets st0.placed = some ⟨1, by decide⟩ := by
    apply chooseLargestUnplaced_eq_of_first_max hb1_not
    · intro b' hb'
      rw [hplaced0] at hb'
      fin_cases b'
      · exact absurd (by decide) hb'
      · decide
      · decide
    · intro b' hb'
      rw [hplaced0] at hb'
      fin_cases b'
      · exact absurd (by decide) hb'
      · decide
      · decide
  have hbp1 : chooseBestPilot witnessBuckets witnessLocalSlot st0 ⟨1, by decide⟩ = some 0#8 :=
    chooseBestPilot_eq_zero hfree1 ((collisionWeight_eq_zero_iff hv0 _ _).mpr hcol01)
  have hpick2 : chooseLargestUnplaced witnessBuckets st1.placed = some ⟨2, by decide⟩ := by
    apply chooseLargestUnplaced_eq_of_unique hb2_not
    intro b' hb'
    rw [hplaced1] at hb'
    fin_cases b'
    · exact absurd (by decide) hb'
    · exact absurd (by decide) hb'
    · rfl
  have hbp2 : chooseBestPilot witnessBuckets witnessLocalSlot st1 ⟨2, by decide⟩ = some 1#8 :=
    chooseBestPilot_eq_one (Or.inr (by omega)) (hfree2 1#8)
      ((collisionWeight_eq_zero_iff hv1 _ _).mpr hcol12_1)
  have hrun : hashEvictDefault witnessBuckets witnessLocalSlot = some st2.pilots := by
    rw [hashEvictDefault_eq]
    have hstep1 := hashEvictLoop_step (fuel := 42) (evictBudget := 40) hpick0 hbp0
      (by rw [hcolEmpty0]; decide)
    have hstep2 := hashEvictLoop_step (fuel := 41) (evictBudget := 40) hpick1 hbp1
      (by rw [hcol01]; decide)
    have hstep3 := hashEvictLoop_step (fuel := 40) (evictBudget := 40) hpick2 hbp2
      (by rw [hcol12_1]; decide)
    have hdone := hashEvictLoop_of_placed_univ (buckets := witnessBuckets)
      (localSlot := witnessLocalSlot) (fuel := 40) (evictBudget := 40) hplaced2
    rw [hcolEmpty0, Finset.card_empty, Nat.sub_zero] at hstep1
    rw [hcol01, Finset.card_empty, Nat.sub_zero] at hstep2
    rw [hcol12_1, Finset.card_empty, Nat.sub_zero] at hstep3
    change hashEvictLoop witnessBuckets witnessLocalSlot 43 40 stEmpty = some st2.pilots
    rw [hstep1, hstep2, hstep3, hdone]
  exact ⟨st1, hv1, hb2_not, hcol12_0, hwt12_0, hv2_evict, st2.pilots, hrun,
    hashEvictDefault_sound hrun⟩

end Papers.arxiv_2502_15539

end
