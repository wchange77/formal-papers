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

public import Papers.arxiv_2502_15539.Remapping

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hash-Evict Construction, Sharding Independence, and Batched Queries

Formalization of Section 3.2 (*Construction — Hash-evict*, `main.tex:497–541, 767`),
Appendix A (*Batching and Streaming*, `main.tex:1106–1121`), and Appendix B (*Sharding*,
`main.tex:1219–1250`) of Ragnar Groot Koerkamp, *PtrHash: Minimal Perfect Hashing at RAM
Throughput* (`arXiv:2502.15539`).

## Main definitions

- `PartState`: per-part Hash-Evict state tracking placed buckets, 8-bit pilots, the slot
  ownership map (taken bitvector), and the 16-entry recently placed eviction guard
  (`main.tex:520–540`).
- `collidingBuckets` / `collisionWeight`: colliding placed buckets and quadratic `s²`-weighted
  collision score (`main.tex:525–526`).
- `evictAndPlace`: atomic Hash-Evict transition evicting colliding buckets and inserting a new
  bucket (`main.tex:533–540`).
- `hashEvictLoop` / `hashEvict` / `hashEvictDefault`: computable largest-first bounded-eviction
  pilot search with PtrHash's default `10 · S` eviction budget (`main.tex:504, 520–540, 767`).
- `inShard` / `assemblePilots` / `assembleShardedPilots`: Appendix B shard intervals and sharded
  pilot table assembly (`main.tex:1225–1249`).
- `batchQuery`: Appendix A two-pass batched query execution (`main.tex:1106–1113`).

## Main results

- `collisionWeight_eq_zero_iff`: quadratic collision weight vanishes iff no placed bucket collides.
- `PartState.valid_empty`, `PartState.valid_evictAndPlace`, `PartState.card_placed_evictAndPlace`:
  invariant preservation and exact placed-count accounting across evictions.
- `hashEvictLoop_sound`, `hashEvict_sound`, `hashEvictLoop_fuel_independent`: total soundness and
  exact `B + evictBudget` termination step bound (`B + 10 · S` under the paper's hard limit).
- `inShard_iff_hi64`, `shards_partition`, `part_in_shard_iff`, `sharding_pilot_independence`, and
  `hybrid_sharding_passes`: exact shard partitioning, part-shard alignment, sharding invariance of
  the constructed pilot table, and `⌈s / D⌉`-pass hybrid coverage (`main.tex:1225–1249`).
- `batchQuery_eq_map`: functional equivalence of two-pass batched queries with single-key lookup
  (`main.tex:1106–1113`).
-/

public section

namespace Papers.arxiv_2502_15539

/-! ### Section 3.2: Hash-Evict State, Weighted Collisions, and Transitions -/

/-- State of a single part during Hash-Evict pilot construction (`main.tex:520–540`). -/
@[ext] structure PartState (B S : ℕ) where
  /-- Set of buckets currently placed in the slot table. -/
  placed : Finset (Fin B)
  /-- Currently assigned 8-bit pilot per bucket. -/
  pilots : Fin B → BitVec 8
  /-- Slot ownership map (`some b` when slot is occupied by bucket `b`, `none` when empty). -/
  slotOwner : Fin S → Option (Fin B)
  /-- Up to 16 most recently placed buckets, protected from eviction (`main.tex:539–540`). -/
  recent : List (Fin B)

/-- Taken-slot bitvector derived from `PartState.slotOwner` (`main.tex:538`). -/
@[expose] def PartState.isTaken {B S : ℕ} (st : PartState B S) (s : Fin S) : Bool :=
  (st.slotOwner s).isSome

/-- Initial empty Hash-Evict state for a part with `B` buckets and `S` slots. -/
def PartState.empty (B S : ℕ) : PartState B S where
  placed := ∅
  pilots := fun _ ↦ 0#8
  slotOwner := fun _ ↦ none
  recent := []

/-- Structural invariant of a Hash-Evict part state (`main.tex:520–540`):
1. `recent` holds at most `16` buckets;
2. every placed bucket maps its keys injectively into `[S]`;
3. distinct placed buckets occupy disjoint slot sets;
4. `slotOwner` agrees exactly with the slots occupied by placed buckets. -/
structure PartState.Valid {κ : Type*} {B S : ℕ}
    (buckets : Fin B → Finset κ) (localSlot : κ → BitVec 8 → Fin S)
    (st : PartState B S) : Prop where
  /-- At most 16 recently placed buckets are tracked. -/
  recent_len : st.recent.length ≤ 16
  /-- Every placed bucket has no internal slot collisions under its pilot. -/
  bucket_inj : ∀ b ∈ st.placed, Set.InjOn (fun k ↦ localSlot k (st.pilots b)) (buckets b)
  /-- Distinct placed buckets map to disjoint slots. -/
  buckets_disjoint : ∀ b₁ ∈ st.placed, ∀ b₂ ∈ st.placed, b₁ ≠ b₂ →
    ∀ k₁ ∈ buckets b₁, ∀ k₂ ∈ buckets b₂,
      localSlot k₁ (st.pilots b₁) ≠ localSlot k₂ (st.pilots b₂)
  /-- `slotOwner s = some b` iff `b` is placed and some key of `b` hashes to slot `s`. -/
  owner_iff : ∀ s : Fin S, ∀ b : Fin B,
    st.slotOwner s = some b ↔ b ∈ st.placed ∧ ∃ k ∈ buckets b, localSlot k (st.pilots b) = s

/-- Under `PartState.Valid`, the taken bitvector `st.isTaken s` is `true` iff some placed bucket
places a key into slot `s` (`main.tex:538`). -/
theorem PartState.isTaken_iff {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S} {st : PartState B S}
    (hv : st.Valid buckets localSlot) (s : Fin S) :
    st.isTaken s = true ↔ ∃ b ∈ st.placed, ∃ k ∈ buckets b, localSlot k (st.pilots b) = s := by
  dsimp [PartState.isTaken]
  cases h : st.slotOwner s with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    intro b hb
    rcases hb with ⟨hbp, hk⟩
    have hsome := (hv.owner_iff s b).mpr ⟨hbp, hk⟩
    rw [h] at hsome
    cases hsome
  | some b =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨b, (hv.owner_iff s b).mp h⟩

/-- Computable internal collision-freeness test for placing bucket `b` with 8-bit pilot `p`. -/
def isInternallyFree {κ : Type*} {B S : ℕ}
    (buckets : Fin B → Finset κ) (localSlot : κ → BitVec 8 → Fin S)
    (b : Fin B) (p : BitVec 8) : Bool :=
  ((buckets b).image (fun k ↦ localSlot k p)).card == (buckets b).card

/-- `isInternallyFree` holds iff `k ↦ localSlot k p` is injective on `buckets b`. -/
theorem isInternallyFree_iff {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S}
    {b : Fin B} {p : BitVec 8} :
    isInternallyFree buckets localSlot b p = true ↔
      Set.InjOn (fun k ↦ localSlot k p) (buckets b) := by
  dsimp [isInternallyFree]
  rw [beq_iff_eq, Finset.card_image_iff]

/-- Set of currently placed buckets colliding with placing bucket `b` using pilot `p`
(`main.tex:524–535`). -/
def collidingBuckets {κ : Type*} {B S : ℕ}
    (buckets : Fin B → Finset κ) (localSlot : κ → BitVec 8 → Fin S)
    (st : PartState B S) (b : Fin B) (p : BitVec 8) : Finset (Fin B) :=
  (buckets b).biUnion fun k ↦
    match st.slotOwner (localSlot k p) with
    | none => ∅
    | some b' => {b'}

/-- Membership characterization for `collidingBuckets` under `PartState.Valid`. -/
theorem mem_collidingBuckets {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S} {st : PartState B S}
    (hv : st.Valid buckets localSlot) (b : Fin B) (p : BitVec 8) (b' : Fin B) :
    b' ∈ collidingBuckets buckets localSlot st b p ↔
      b' ∈ st.placed ∧
        ∃ k ∈ buckets b, ∃ k' ∈ buckets b', localSlot k p = localSlot k' (st.pilots b') := by
  dsimp [collidingBuckets]
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hb'⟩
    cases ho : st.slotOwner (localSlot k p) with
    | none => rw [ho] at hb'; exact absurd hb' (Finset.notMem_empty _)
    | some c =>
      rw [ho, Finset.mem_singleton] at hb'
      subst hb'
      rcases (hv.owner_iff (localSlot k p) b').mp ho with ⟨hbp, k', hk', hslot⟩
      exact ⟨hbp, k, hk, k', hk', hslot.symm⟩
  · rintro ⟨hbp, k, hk, k', hk', hslot⟩
    refine ⟨k, hk, ?_⟩
    have ho : st.slotOwner (localSlot k p) = some b' :=
      (hv.owner_iff (localSlot k p) b').mpr ⟨hbp, k', hk', hslot.symm⟩
    rw [ho]
    exact Finset.mem_singleton_self b'

/-- Every colliding bucket is currently placed. -/
theorem collidingBuckets_subset_placed {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S} {st : PartState B S}
    (hv : st.Valid buckets localSlot) (b : Fin B) (p : BitVec 8) :
    collidingBuckets buckets localSlot st b p ⊆ st.placed := by
  intro b' hb'
  exact ((mem_collidingBuckets hv b p b').mp hb').1

/-- Quadratic collision weight (`main.tex:525–526`): each key of bucket `b` colliding with an
element of a placed bucket `b'` of size `s` contributes weight `s²`. -/
def collisionWeight {κ : Type*} {B S : ℕ}
    (buckets : Fin B → Finset κ) (localSlot : κ → BitVec 8 → Fin S)
    (st : PartState B S) (b : Fin B) (p : BitVec 8) : ℕ :=
  ∑ k ∈ buckets b,
    match st.slotOwner (localSlot k p) with
    | none => 0
    | some b' => (buckets b').card ^ 2

/-- Under `PartState.Valid`, the quadratic collision weight is `0` if and only if pilot `p` has
zero collisions with all currently placed buckets (`main.tex:524–526`). -/
theorem collisionWeight_eq_zero_iff {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S} {st : PartState B S}
    (hv : st.Valid buckets localSlot) (b : Fin B) (p : BitVec 8) :
    collisionWeight buckets localSlot st b p = 0 ↔
      collidingBuckets buckets localSlot st b p = ∅ := by
  dsimp [collisionWeight]
  rw [Finset.sum_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hzero b' hb'
    rcases (mem_collidingBuckets hv b p b').mp hb' with ⟨hbp, k, hk, k', hk', hslot⟩
    have ho : st.slotOwner (localSlot k p) = some b' :=
      (hv.owner_iff (localSlot k p) b').mpr ⟨hbp, k', hk', hslot.symm⟩
    have hzk := hzero k hk
    rw [ho] at hzk
    have hpos : 0 < (buckets b').card := Finset.card_pos.mpr ⟨k', hk'⟩
    have hsq : 0 < (buckets b').card ^ 2 := by nlinarith
    exact absurd hzk (Nat.ne_of_gt hsq)
  · intro hempty k hk
    cases ho : st.slotOwner (localSlot k p) with
    | none => rfl
    | some b' =>
      exfalso
      apply hempty b'
      rcases (hv.owner_iff (localSlot k p) b').mp ho with ⟨hbp, k', hk', hslot⟩
      exact (mem_collidingBuckets hv b p b').mpr ⟨hbp, k, hk, k', hk', hslot.symm⟩

/-- Single Hash-Evict transition (`main.tex:533–540`): evicts all colliding buckets, places
bucket `b` with pilot `p`, updates `slotOwner`, and prepends `b` to the 16-entry `recent` list. -/
def evictAndPlace {κ : Type*} {B S : ℕ}
    (buckets : Fin B → Finset κ) (localSlot : κ → BitVec 8 → Fin S)
    (st : PartState B S) (b : Fin B) (p : BitVec 8) : PartState B S :=
  let evicted := collidingBuckets buckets localSlot st b p
  { placed := insert b (st.placed \ evicted)
    pilots := Function.update st.pilots b p
    slotOwner := fun s ↦
      if ∃ k ∈ buckets b, localSlot k p = s then
        some b
      else
        match st.slotOwner s with
        | none => none
        | some b' => if b' ∈ evicted then none else some b'
    recent := (b :: st.recent).take 16 }

/-- The initial empty state satisfies `PartState.Valid`. -/
theorem PartState.valid_empty {κ : Type*} {B S : ℕ}
    (buckets : Fin B → Finset κ) (localSlot : κ → BitVec 8 → Fin S) :
    (PartState.empty B S).Valid buckets localSlot where
  recent_len := by simp [PartState.empty]
  bucket_inj := fun _ hb ↦ absurd hb (Finset.notMem_empty _)
  buckets_disjoint := fun _ hb ↦ absurd hb (Finset.notMem_empty _)
  owner_iff := fun _ _ ↦ by
    simp [PartState.empty]

/-- Invariant preservation (`main.tex:533–540`): evicting all colliding buckets and placing an
unplaced bucket `b` with an internally collision-free pilot `p` preserves `PartState.Valid`. -/
theorem PartState.valid_evictAndPlace {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S} {st : PartState B S}
    (hv : st.Valid buckets localSlot) {b : Fin B} (hb : b ∉ st.placed)
    {p : BitVec 8} (hp : Set.InjOn (fun k ↦ localSlot k p) (buckets b)) :
    (evictAndPlace buckets localSlot st b p).Valid buckets localSlot := by
  set evicted := collidingBuckets buckets localSlot st b p
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [evictAndPlace]
    exact List.length_take_le 16 (b :: st.recent)
  · intro c hc
    dsimp [evictAndPlace] at hc ⊢
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · simpa [Function.update_self] using hp
    · have hne : c ≠ b := fun h ↦ hb (h ▸ (Finset.mem_sdiff.mp hc').1)
      simpa [Function.update_of_ne hne] using hv.bucket_inj c (Finset.mem_sdiff.mp hc').1
  · intro b₁ hb₁ b₂ hb₂ hne k₁ hk₁ k₂ hk₂
    dsimp [evictAndPlace] at hb₁ hb₂ ⊢
    rcases Finset.mem_insert.mp hb₁ with rfl | hb₁'
    · rcases Finset.mem_insert.mp hb₂ with rfl | hb₂'
      · exact absurd rfl hne
      · have hne₂ : b₂ ≠ b₁ := Ne.symm hne
        rw [Function.update_self, Function.update_of_ne hne₂]
        intro hcol
        have hmem_ev : b₂ ∈ evicted :=
          (mem_collidingBuckets hv b₁ p b₂).mpr
            ⟨(Finset.mem_sdiff.mp hb₂').1, k₁, hk₁, k₂, hk₂, hcol⟩
        exact (Finset.mem_sdiff.mp hb₂').2 hmem_ev
    · rcases Finset.mem_insert.mp hb₂ with rfl | hb₂'
      · rw [Function.update_of_ne hne, Function.update_self]
        intro hcol
        have hmem_ev : b₁ ∈ evicted :=
          (mem_collidingBuckets hv b₂ p b₁).mpr
            ⟨(Finset.mem_sdiff.mp hb₁').1, k₂, hk₂, k₁, hk₁, hcol.symm⟩
        exact (Finset.mem_sdiff.mp hb₁').2 hmem_ev
      · have hne₁ : b₁ ≠ b := fun h ↦ hb (h ▸ (Finset.mem_sdiff.mp hb₁').1)
        have hne₂ : b₂ ≠ b := fun h ↦ hb (h ▸ (Finset.mem_sdiff.mp hb₂').1)
        rw [Function.update_of_ne hne₁, Function.update_of_ne hne₂]
        exact hv.buckets_disjoint b₁ (Finset.mem_sdiff.mp hb₁').1 b₂
          (Finset.mem_sdiff.mp hb₂').1 hne k₁ hk₁ k₂ hk₂
  · intro s c
    dsimp [evictAndPlace]
    constructor
    · intro hown
      split_ifs at hown with hex
      · rcases Option.some.inj hown with rfl
        refine ⟨Finset.mem_insert_self _ _, ?_⟩
        simpa [Function.update_self] using hex
      · cases ho : st.slotOwner s with
        | none => rw [ho] at hown; cases hown
        | some b' =>
          rw [ho] at hown
          dsimp only at hown
          by_cases hev : b' ∈ collidingBuckets buckets localSlot st b p
          · simp only [hev, ↓reduceIte] at hown
            cases hown
          · simp only [hev, ↓reduceIte] at hown
            rcases Option.some.inj hown with rfl
            rcases (hv.owner_iff s b').mp ho with ⟨hcp, k', hk', hs'⟩
            have hne : b' ≠ b := fun h ↦ hb (h ▸ hcp)
            refine ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hcp, hev⟩), ?_⟩
            simpa [Function.update_of_ne hne] using ⟨k', hk', hs'⟩
    · rintro ⟨hc, k, hk, hslot⟩
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · rw [Function.update_self] at hslot
        have hex : ∃ k ∈ buckets c, localSlot k p = s := ⟨k, hk, hslot⟩
        simp only [hex, ↓reduceIte]
      · have hcp : c ∈ st.placed := (Finset.mem_sdiff.mp hc').1
        have hnot_ev : c ∉ collidingBuckets buckets localSlot st b p := (Finset.mem_sdiff.mp hc').2
        have hne : c ≠ b := fun h ↦ hb (h ▸ hcp)
        rw [Function.update_of_ne hne] at hslot
        have hno_b : ¬ ∃ kb ∈ buckets b, localSlot kb p = s := by
          rintro ⟨kb, hkb, hsb⟩
          apply hnot_ev
          exact (mem_collidingBuckets hv b p c).mpr ⟨hcp, kb, hkb, k, hk, hsb.trans hslot.symm⟩
        simp only [hno_b, ↓reduceIte]
        have ho : st.slotOwner s = some c := (hv.owner_iff s c).mpr ⟨hcp, k, hk, hslot⟩
        rw [ho]
        dsimp only
        simp only [hnot_ev, ↓reduceIte]

/-- Exact placed-bucket count accounting across `evictAndPlace`:
`placed'.card + evicted.card = placed.card + 1` (hence a zero-collision greedy step increases
`placed.card` by `1`). -/
theorem PartState.card_placed_evictAndPlace {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S} {st : PartState B S}
    (hv : st.Valid buckets localSlot) {b : Fin B} (hb : b ∉ st.placed) (p : BitVec 8) :
    (evictAndPlace buckets localSlot st b p).placed.card +
        (collidingBuckets buckets localSlot st b p).card =
      st.placed.card + 1 := by
  set evicted := collidingBuckets buckets localSlot st b p
  have hsub : evicted ⊆ st.placed := collidingBuckets_subset_placed hv b p
  have hb_not : b ∉ st.placed \ evicted := fun h ↦ hb (Finset.mem_sdiff.mp h).1
  dsimp [evictAndPlace]
  rw [Finset.card_insert_of_notMem hb_not, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hsub]
  have hle : evicted.card ≤ st.placed.card := Finset.card_le_card hsub
  omega

/-! ### Computable Bounded-Eviction Hash-Evict Algorithm (`main.tex:504, 520–540, 767`) -/

/-- All 256 8-bit pilots `0, 1, …, 255` in ascending order (`main.tex:455, 524`). -/
def allPilots : List (BitVec 8) :=
  (List.range 256).map (BitVec.ofNat 8)

private def argMaxBy {α : Type*} (score : α → ℕ) : List α → Option α
  | [] => none
  | x :: xs =>
    some (xs.foldl (fun best y ↦ if score best < score y then y else best) x)

private theorem argMaxBy_mem {α : Type*} (score : α → ℕ) :
    ∀ {l : List α} {x : α}, argMaxBy score l = some x → x ∈ l
  | [], _, h => by cases h
  | a :: as, x, h => by
    have hfold : ∀ (init : α) (l : List α),
        (l.foldl (fun best y ↦ if score best < score y then y else best) init) ∈ init :: l := by
      intro init l
      induction l generalizing init with
      | nil => simp
      | cons y ys ih =>
        simp only [List.foldl_cons]
        split_ifs
        · exact List.mem_cons_of_mem init (ih y)
        · rcases List.mem_cons.mp (ih init) with h | hmem
          · rw [h]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem init (List.mem_cons_of_mem y hmem)
    simp only [argMaxBy, Option.some.injEq] at h
    exact h ▸ hfold a as

private theorem argMaxBy_eq_none_iff {α : Type*} (score : α → ℕ) (l : List α) :
    argMaxBy score l = none ↔ l = [] := by
  cases l <;> simp [argMaxBy]

private def argMinBy {α : Type*} (score : α → ℕ) : List α → Option α
  | [] => none
  | x :: xs =>
    some (xs.foldl (fun best y ↦ if score y < score best then y else best) x)

private theorem argMinBy_mem {α : Type*} (score : α → ℕ) :
    ∀ {l : List α} {x : α}, argMinBy score l = some x → x ∈ l
  | [], _, h => by cases h
  | a :: as, x, h => by
    have hfold : ∀ (init : α) (l : List α),
        (l.foldl (fun best y ↦ if score y < score best then y else best) init) ∈ init :: l := by
      intro init l
      induction l generalizing init with
      | nil => simp
      | cons y ys ih =>
        simp only [List.foldl_cons]
        split_ifs
        · exact List.mem_cons_of_mem init (ih y)
        · rcases List.mem_cons.mp (ih init) with h | hmem
          · rw [h]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem init (List.mem_cons_of_mem y hmem)
    simp only [argMinBy, Option.some.injEq] at h
    exact h ▸ hfold a as

/-- Select the largest unplaced bucket (`main.tex:504, 523, 535–536`). -/
def chooseLargestUnplaced {κ : Type*} {B : ℕ} (buckets : Fin B → Finset κ)
    (placed : Finset (Fin B)) : Option (Fin B) :=
  argMaxBy (fun b ↦ (buckets b).card) ((List.finRange B).filter fun b ↦ decide (b ∉ placed))

/-- Any bucket returned by `chooseLargestUnplaced` is unplaced. -/
theorem chooseLargestUnplaced_notMem {κ : Type*} {B : ℕ} {buckets : Fin B → Finset κ}
    {placed : Finset (Fin B)} {b : Fin B}
    (h : chooseLargestUnplaced buckets placed = some b) :
    b ∉ placed := by
  have hmem := argMaxBy_mem _ h
  rw [List.mem_filter] at hmem
  exact of_decide_eq_true hmem.2

/-- `chooseLargestUnplaced` returns `none` iff every bucket is placed. -/
theorem chooseLargestUnplaced_eq_none_iff {κ : Type*} {B : ℕ} (buckets : Fin B → Finset κ)
    (placed : Finset (Fin B)) :
    chooseLargestUnplaced buckets placed = none ↔ placed = Finset.univ := by
  rw [chooseLargestUnplaced, argMaxBy_eq_none_iff, List.filter_eq_nil_iff,
    Finset.eq_univ_iff_forall]
  constructor
  · intro hall b
    by_contra hnot
    have := hall b (List.mem_finRange b)
    simp [hnot] at this
  · intro hall b _
    simp [hall b]

/-- Choose the best 8-bit pilot for bucket `b` (`main.tex:455, 524–540`):
1. first try the smallest internally collision-free pilot with zero collisions;
2. otherwise pick an internally collision-free pilot avoiding the 16 recently placed buckets that
   minimizes the quadratic `s²`-weighted collision score. -/
def chooseBestPilot {κ : Type*} {B S : ℕ}
    (buckets : Fin B → Finset κ) (localSlot : κ → BitVec 8 → Fin S)
    (st : PartState B S) (b : Fin B) : Option (BitVec 8) :=
  let freePilots := allPilots.filter (isInternallyFree buckets localSlot b)
  match freePilots.find? (fun p ↦ collisionWeight buckets localSlot st b p == 0) with
  | some p => some p
  | none =>
    let evictable := freePilots.filter fun p ↦
      decide (∀ r ∈ st.recent, r ∉ collidingBuckets buckets localSlot st b p)
    argMinBy (collisionWeight buckets localSlot st b) evictable

/-- Any pilot chosen by `chooseBestPilot` is internally collision-free on `buckets b`. -/
theorem chooseBestPilot_internallyFree {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S}
    {st : PartState B S} {b : Fin B} {p : BitVec 8}
    (h : chooseBestPilot buckets localSlot st b = some p) :
    Set.InjOn (fun k ↦ localSlot k p) (buckets b) := by
  dsimp [chooseBestPilot] at h
  cases hfind : (allPilots.filter (isInternallyFree buckets localSlot b)).find?
      (fun q ↦ collisionWeight buckets localSlot st b q == 0) with
  | some q =>
    rw [hfind] at h
    rcases Option.some.inj h with rfl
    have hmem := List.mem_of_find?_eq_some hfind
    rw [List.mem_filter] at hmem
    exact isInternallyFree_iff.mp hmem.2
  | none =>
    rw [hfind] at h
    have hmem := argMinBy_mem _ h
    rw [List.mem_filter, List.mem_filter] at hmem
    exact isInternallyFree_iff.mp hmem.1.2

/-- Bounded-eviction Hash-Evict pilot search loop (`main.tex:520–540, 767`). -/
def hashEvictLoop {κ : Type*} {B S : ℕ}
    (buckets : Fin B → Finset κ) (localSlot : κ → BitVec 8 → Fin S) :
    ℕ → ℕ → PartState B S → Option (Fin B → BitVec 8)
  | fuel, evictBudget, st =>
    match chooseLargestUnplaced buckets st.placed with
    | none => some st.pilots
    | some b =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        match chooseBestPilot buckets localSlot st b with
        | none => none
        | some p =>
          let evicted := collidingBuckets buckets localSlot st b p
          if evictBudget < evicted.card then
            none
          else
            hashEvictLoop buckets localSlot fuel' (evictBudget - evicted.card)
              (evictAndPlace buckets localSlot st b p)

/-- Top-level Hash-Evict pilot construction with eviction budget `evictBudget` and sufficient
fuel `B + evictBudget` (`main.tex:520–540, 767`). -/
def hashEvict {κ : Type*} {B S : ℕ}
    (buckets : Fin B → Finset κ) (localSlot : κ → BitVec 8 → Fin S)
    (evictBudget : ℕ) : Option (Fin B → BitVec 8) :=
  hashEvictLoop buckets localSlot (B + evictBudget) evictBudget (PartState.empty B S)

/-- PtrHash default Hash-Evict construction with the paper's hard limit of `10 · S` total
evictions (`main.tex:767`). -/
def hashEvictDefault {κ : Type*} {B S : ℕ}
    (buckets : Fin B → Finset κ) (localSlot : κ → BitVec 8 → Fin S) :
    Option (Fin B → BitVec 8) :=
  hashEvict buckets localSlot (10 * S)

/-- Soundness of `hashEvictLoop`: starting from any valid state, if `hashEvictLoop` succeeds and
returns `some pilots`, then `pilots` maps all keys across all `B` buckets without any intra-bucket
or cross-bucket collisions (`main.tex:520–540`). -/
theorem hashEvictLoop_sound {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S} :
    ∀ {fuel evictBudget : ℕ} {st : PartState B S} {pilots : Fin B → BitVec 8},
      st.Valid buckets localSlot →
      hashEvictLoop buckets localSlot fuel evictBudget st = some pilots →
      ∀ b₁ b₂ : Fin B, ∀ k₁ ∈ buckets b₁, ∀ k₂ ∈ buckets b₂,
        localSlot k₁ (pilots b₁) = localSlot k₂ (pilots b₂) → b₁ = b₂ ∧ k₁ = k₂
  | fuel, evictBudget, st, pilots, hv, hres => by
    unfold hashEvictLoop at hres
    cases hpick : chooseLargestUnplaced buckets st.placed with
    | none =>
      rw [hpick] at hres
      rcases Option.some.inj hres with rfl
      have hall : st.placed = Finset.univ :=
        (chooseLargestUnplaced_eq_none_iff buckets st.placed).mp hpick
      intro b₁ b₂ k₁ hk₁ k₂ hk₂ heq
      have hb₁ : b₁ ∈ st.placed := hall ▸ Finset.mem_univ b₁
      have hb₂ : b₂ ∈ st.placed := hall ▸ Finset.mem_univ b₂
      by_cases hbeq : b₁ = b₂
      · subst hbeq
        exact ⟨rfl, hv.bucket_inj b₁ hb₁ hk₁ hk₂ heq⟩
      · exact absurd heq (hv.buckets_disjoint b₁ hb₁ b₂ hb₂ hbeq k₁ hk₁ k₂ hk₂)
    | some b =>
      rw [hpick] at hres
      dsimp only at hres
      cases fuel with
      | zero => cases hres
      | succ fuel' =>
        dsimp only at hres
        cases hp : chooseBestPilot buckets localSlot st b with
        | none => rw [hp] at hres; cases hres
        | some p =>
          rw [hp] at hres
          dsimp only at hres
          by_cases hbud : evictBudget < (collidingBuckets buckets localSlot st b p).card
          · simp only [hbud, ↓reduceIte] at hres
            cases hres
          · simp only [hbud, ↓reduceIte] at hres
            have hb_not : b ∉ st.placed := chooseLargestUnplaced_notMem hpick
            have hp_free := chooseBestPilot_internallyFree hp
            have hv' := PartState.valid_evictAndPlace hv hb_not hp_free
            exact hashEvictLoop_sound hv' hres

/-- Total soundness of `hashEvict`: whenever `hashEvict` returns `some pilots`, all keys across
all buckets map collision-freely into `Fin S` (`main.tex:520–540`). -/
theorem hashEvict_sound {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S}
    {evictBudget : ℕ} {pilots : Fin B → BitVec 8}
    (h : hashEvict buckets localSlot evictBudget = some pilots) :
    ∀ b₁ b₂ : Fin B, ∀ k₁ ∈ buckets b₁, ∀ k₂ ∈ buckets b₂,
      localSlot k₁ (pilots b₁) = localSlot k₂ (pilots b₂) → b₁ = b₂ ∧ k₁ = k₂ :=
  hashEvictLoop_sound (PartState.valid_empty buckets localSlot) h

/-- Exact termination step bound (`main.tex:767`): the potential `(B - st.placed.card) + budget`
decreases by exactly `1` on every recursive call, so any `fuel ≥ (B - st.placed.card) + budget`
gives the identical outcome (in particular, `B + 10 · S` steps suffice under PtrHash's `10 · S`
eviction limit). -/
theorem hashEvictLoop_fuel_independent {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S} :
    ∀ (m : ℕ) {fuel₁ fuel₂ evictBudget : ℕ} {st : PartState B S},
      st.Valid buckets localSlot →
      (B - st.placed.card) + evictBudget = m →
      m ≤ fuel₁ →
      m ≤ fuel₂ →
      hashEvictLoop buckets localSlot fuel₁ evictBudget st =
        hashEvictLoop buckets localSlot fuel₂ evictBudget st
  | m, fuel₁, fuel₂, evictBudget, st, hv, hm, hf₁, hf₂ => by
    unfold hashEvictLoop
    cases hpick : chooseLargestUnplaced buckets st.placed with
    | none => rfl
    | some b =>
      have hb_not : b ∉ st.placed := chooseLargestUnplaced_notMem hpick
      have hcard_lt : st.placed.card < B := by
        have hlt : st.placed.card < (Finset.univ : Finset (Fin B)).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq ↦
            hb_not (heq ▸ Finset.mem_univ b))
        simpa using hlt
      have hm_pos : 0 < m := by omega
      cases fuel₁ with
      | zero => omega
      | succ f₁ =>
        cases fuel₂ with
        | zero => omega
        | succ f₂ =>
          dsimp only
          cases hp : chooseBestPilot buckets localSlot st b with
          | none => rfl
          | some p =>
            dsimp only
            split_ifs with hbud
            · rfl
            · have hp_free := chooseBestPilot_internallyFree hp
              have hv' := PartState.valid_evictAndPlace hv hb_not hp_free
              have hcnt := PartState.card_placed_evictAndPlace hv hb_not p
              have hcard'_le : (evictAndPlace buckets localSlot st b p).placed.card ≤ B := by
                simpa using Finset.card_le_univ (evictAndPlace buckets localSlot st b p).placed
              have hpot :
                  (B - (evictAndPlace buckets localSlot st b p).placed.card) +
                    (evictBudget - (collidingBuckets buckets localSlot st b p).card) = m - 1 := by
                omega
              exact hashEvictLoop_fuel_independent (m - 1) hv' hpot (by omega) (by omega)

/-- The initial empty state has no placed buckets. -/
@[simp] theorem PartState.placed_empty (B S : ℕ) : (PartState.empty B S).placed = ∅ := by
  rfl

/-- The initial empty state has all slots free. -/
@[simp] theorem PartState.slotOwner_empty (B S : ℕ) (s : Fin S) :
    (PartState.empty B S).slotOwner s = none := by
  rfl

/-- The placed buckets after `evictAndPlace`. -/
theorem PartState.placed_evictAndPlace {κ : Type*} {B S : ℕ}
    (buckets : Fin B → Finset κ) (localSlot : κ → BitVec 8 → Fin S)
    (st : PartState B S) (b : Fin B) (p : BitVec 8) :
    (evictAndPlace buckets localSlot st b p).placed =
      insert b (st.placed \ collidingBuckets buckets localSlot st b p) := by
  rfl

/-- The pilot array after `evictAndPlace`. -/
theorem PartState.pilots_evictAndPlace {κ : Type*} {B S : ℕ}
    (buckets : Fin B → Finset κ) (localSlot : κ → BitVec 8 → Fin S)
    (st : PartState B S) (b : Fin B) (p : BitVec 8) :
    (evictAndPlace buckets localSlot st b p).pilots = Function.update st.pilots b p := by
  rfl

/-- Sum expansion of `collisionWeight`. -/
theorem collisionWeight_eq_sum {κ : Type*} {B S : ℕ}
    (buckets : Fin B → Finset κ) (localSlot : κ → BitVec 8 → Fin S)
    (st : PartState B S) (b : Fin B) (p : BitVec 8) :
    collisionWeight buckets localSlot st b p =
      ∑ k ∈ buckets b,
        match st.slotOwner (localSlot k p) with
        | none => 0
        | some b' => (buckets b').card ^ 2 := by
  rfl

/-- Total soundness of `hashEvictDefault` (`main.tex:520–540, 767`). -/
theorem hashEvictDefault_sound {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S}
    {pilots : Fin B → BitVec 8}
    (h : hashEvictDefault buckets localSlot = some pilots) :
    ∀ b₁ b₂ : Fin B, ∀ k₁ ∈ buckets b₁, ∀ k₂ ∈ buckets b₂,
      localSlot k₁ (pilots b₁) = localSlot k₂ (pilots b₂) → b₁ = b₂ ∧ k₁ = k₂ :=
  hashEvict_sound h

/-- If pilot `0#8` is internally collision-free and has zero collisions, `chooseBestPilot`
immediately returns `some 0#8` (`main.tex:455, 524`). -/
theorem chooseBestPilot_eq_zero {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S}
    {st : PartState B S} {b : Fin B}
    (hfree : Set.InjOn (fun k ↦ localSlot k 0#8) (buckets b))
    (hzero : collisionWeight buckets localSlot st b 0#8 = 0) :
    chooseBestPilot buckets localSlot st b = some 0#8 := by
  have hhead : ∃ rest : List (BitVec 8), allPilots = 0#8 :: rest := by
    refine ⟨(List.range' 1 255).map (BitVec.ofNat 8), ?_⟩
    rw [allPilots, List.range_eq_range', show (256 : ℕ) = 255 + 1 from rfl, List.range'_succ]
    rfl
  rcases hhead with ⟨rest, hrest⟩
  have hf0 : isInternallyFree buckets localSlot b 0#8 = true := isInternallyFree_iff.mpr hfree
  dsimp [chooseBestPilot]
  rw [hrest, List.filter_cons, hf0]
  simp [hzero]

/-- If pilot `0#8` is unusable (internally colliding or non-zero collision weight) while pilot
`1#8` is internally collision-free with zero collisions, `chooseBestPilot` returns `some 1#8`. -/
theorem chooseBestPilot_eq_one {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S}
    {st : PartState B S} {b : Fin B}
    (h0 : ¬ Set.InjOn (fun k ↦ localSlot k 0#8) (buckets b) ∨
      collisionWeight buckets localSlot st b 0#8 ≠ 0)
    (hfree1 : Set.InjOn (fun k ↦ localSlot k 1#8) (buckets b))
    (hzero1 : collisionWeight buckets localSlot st b 1#8 = 0) :
    chooseBestPilot buckets localSlot st b = some 1#8 := by
  have hhead : ∃ rest : List (BitVec 8), allPilots = 0#8 :: 1#8 :: rest := by
    refine ⟨(List.range' 2 254).map (BitVec.ofNat 8), ?_⟩
    rw [allPilots, List.range_eq_range', show (256 : ℕ) = 255 + 1 from rfl, List.range'_succ,
      show (255 : ℕ) = 254 + 1 from rfl, List.range'_succ]
    rfl
  rcases hhead with ⟨rest, hrest⟩
  have hf1 : isInternallyFree buckets localSlot b 1#8 = true := isInternallyFree_iff.mpr hfree1
  dsimp [chooseBestPilot]
  rw [hrest, List.filter_cons]
  cases hf0 : isInternallyFree buckets localSlot b 0#8 with
  | false =>
    rw [List.filter_cons, hf1]
    simp [hzero1]
  | true =>
    have hinj0 : Set.InjOn (fun k ↦ localSlot k 0#8) (buckets b) := isInternallyFree_iff.mp hf0
    have hnz0 : collisionWeight buckets localSlot st b 0#8 ≠ 0 := by
      rcases h0 with h | h
      · exact absurd hinj0 h
      · exact h
    rw [List.filter_cons, hf1]
    simp [hnz0, hzero1]

/-- One-step reduction equation for `hashEvictLoop` when all buckets are placed. -/
theorem hashEvictLoop_of_placed_univ {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S}
    {fuel evictBudget : ℕ} {st : PartState B S} (h : st.placed = Finset.univ) :
    hashEvictLoop buckets localSlot fuel evictBudget st = some st.pilots := by
  unfold hashEvictLoop
  rw [(chooseLargestUnplaced_eq_none_iff buckets st.placed).mpr h]

/-- One-step reduction equation for `hashEvictLoop` when an unplaced bucket `b` and pilot `p`
are selected within budget. -/
theorem hashEvictLoop_step {κ : Type*} {B S : ℕ}
    {buckets : Fin B → Finset κ} {localSlot : κ → BitVec 8 → Fin S}
    {fuel evictBudget : ℕ} {st : PartState B S} {b : Fin B} {p : BitVec 8}
    (hb : chooseLargestUnplaced buckets st.placed = some b)
    (hp : chooseBestPilot buckets localSlot st b = some p)
    (hbud : (collidingBuckets buckets localSlot st b p).card ≤ evictBudget) :
    hashEvictLoop buckets localSlot (fuel + 1) evictBudget st =
      hashEvictLoop buckets localSlot fuel
        (evictBudget - (collidingBuckets buckets localSlot st b p).card)
        (evictAndPlace buckets localSlot st b p) := by
  conv_lhs => unfold hashEvictLoop
  rw [hb]
  dsimp only
  rw [hp]
  dsimp only
  have hnot : ¬ evictBudget < (collidingBuckets buckets localSlot st b p).card :=
    Nat.not_lt.mpr hbud
  simp only [hnot, ↓reduceIte]

/-- Unfolding equation for `hashEvictDefault`. -/
theorem hashEvictDefault_eq {κ : Type*} {B S : ℕ}
    (buckets : Fin B → Finset κ) (localSlot : κ → BitVec 8 → Fin S) :
    hashEvictDefault buckets localSlot =
      hashEvictLoop buckets localSlot (B + 10 * S) (10 * S) (PartState.empty B S) := by
  rfl

/-- Unfolding equation for `chooseLargestUnplaced` when a single strictly largest unplaced bucket
exists, or by direct evaluation on small `Fin B`. -/
theorem chooseLargestUnplaced_eq_of_gt {κ : Type*} {B : ℕ}
    {buckets : Fin B → Finset κ} {placed : Finset (Fin B)} {b : Fin B}
    (hb : b ∉ placed)
    (hgt : ∀ b' : Fin B, b' ∉ placed → b' ≠ b → (buckets b').card < (buckets b).card) :
    chooseLargestUnplaced buckets placed = some b := by
  have hmem_filt : b ∈ (List.finRange B).filter (fun c ↦ decide (c ∉ placed)) :=
    List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true hb⟩
  have hne : ((List.finRange B).filter (fun c ↦ decide (c ∉ placed))) ≠ [] :=
    List.ne_nil_of_mem hmem_filt
  cases hl : (List.finRange B).filter (fun c ↦ decide (c ∉ placed)) with
  | nil => exact absurd hl hne
  | cons a as =>
    have hfold_ge : ∀ (init : Fin B) (l : List (Fin B)),
        (buckets init).card ≤
          (buckets (l.foldl (fun best y ↦
            if (buckets best).card < (buckets y).card then y else best) init)).card ∧
        ∀ x ∈ l, (buckets x).card ≤
          (buckets (l.foldl (fun best y ↦
            if (buckets best).card < (buckets y).card then y else best) init)).card := by
      intro init l
      induction l generalizing init with
      | nil => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
      | cons y ys ih =>
        simp only [List.foldl_cons]
        split_ifs with hlt
        · obtain ⟨h1, h2⟩ := ih y
          refine ⟨hlt.le.trans h1, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxs
          · exact h1
          · exact h2 x hxs
        · obtain ⟨h1, h2⟩ := ih init
          refine ⟨h1, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxs
          · exact (Nat.le_of_not_lt hlt).trans h1
          · exact h2 x hxs
    dsimp [chooseLargestUnplaced]
    rw [hl]
    dsimp [argMaxBy]
    set res := as.foldl (fun best y ↦
      if (buckets best).card < (buckets y).card then y else best) a
    have hres_mem : res ∈ a :: as := by
      have harg : argMaxBy (fun c ↦ (buckets c).card) (a :: as) = some res := rfl
      exact argMaxBy_mem _ harg
    have hres_not : res ∉ placed := by
      rw [← hl, List.mem_filter] at hres_mem
      exact of_decide_eq_true hres_mem.2
    have hb_in : b ∈ a :: as := hl ▸ hmem_filt
    have hle : (buckets b).card ≤ (buckets res).card := by
      rcases List.mem_cons.mp hb_in with rfl | hbs
      · exact (hfold_ge b as).1
      · exact (hfold_ge a as).2 b hbs
    congr 1
    by_contra hne_res
    have hlt := hgt res hres_not hne_res
    omega

/-- If `b` is the unique unplaced bucket, `chooseLargestUnplaced` returns `some b`. -/
theorem chooseLargestUnplaced_eq_of_unique {κ : Type*} {B : ℕ}
    {buckets : Fin B → Finset κ} {placed : Finset (Fin B)} {b : Fin B}
    (hb : b ∉ placed) (huniq : ∀ b' : Fin B, b' ∉ placed → b' = b) :
    chooseLargestUnplaced buckets placed = some b :=
  chooseLargestUnplaced_eq_of_gt hb (fun b' hb' hne ↦ absurd (huniq b' hb') hne)

/-- If `b` is the first unplaced bucket in `Fin B` order and has maximal card among unplaced
buckets, `chooseLargestUnplaced` returns `some b`. -/
theorem chooseLargestUnplaced_eq_of_first_max {κ : Type*} {B : ℕ}
    {buckets : Fin B → Finset κ} {placed : Finset (Fin B)} {b : Fin B}
    (hb : b ∉ placed)
    (hfirst : ∀ b' : Fin B, b' ∉ placed → b ≤ b')
    (hmax : ∀ b' : Fin B, b' ∉ placed → (buckets b').card ≤ (buckets b).card) :
    chooseLargestUnplaced buckets placed = some b := by
  have hmem_filt : b ∈ (List.finRange B).filter (fun c ↦ decide (c ∉ placed)) :=
    List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true hb⟩
  cases hl : (List.finRange B).filter (fun c ↦ decide (c ∉ placed)) with
  | nil => rw [hl] at hmem_filt; cases hmem_filt
  | cons a as =>
    have ha_not : a ∉ placed := by
      have hma : a ∈ (List.finRange B).filter (fun c ↦ decide (c ∉ placed)) :=
        hl ▸ List.mem_cons_self
      exact of_decide_eq_true (List.mem_filter.mp hma).2
    have hab : a = b := by
      have hpw : ((List.finRange B).filter (fun c ↦ decide (c ∉ placed))).Pairwise (· < ·) :=
        (List.pairwise_lt_finRange B).filter _
      rw [hl, List.pairwise_cons] at hpw
      have hb_in : b ∈ a :: as := hl ▸ hmem_filt
      rcases List.mem_cons.mp hb_in with rfl | hbs
      · rfl
      · exfalso
        exact not_lt_of_ge (hfirst a ha_not) (hpw.1 b hbs)
    subst hab
    have hfold_stay : ∀ (l : List (Fin B)),
        (∀ x ∈ l, (buckets x).card ≤ (buckets a).card) →
        l.foldl (fun best y ↦
          if (buckets best).card < (buckets y).card then y else best) a = a := by
      intro l hl_le
      induction l with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.foldl_cons]
        have hy : ¬ (buckets a).card < (buckets y).card :=
          Nat.not_lt.mpr (hl_le y List.mem_cons_self)
        simp only [hy, ↓reduceIte]
        exact ih fun x hx ↦ hl_le x (List.mem_cons_of_mem y hx)
    dsimp [chooseLargestUnplaced]
    rw [hl]
    dsimp [argMaxBy]
    congr 1
    apply hfold_stay
    intro x hx
    have hx_in : x ∈ (List.finRange B).filter (fun c ↦ decide (c ∉ placed)) :=
      hl ▸ List.mem_cons_of_mem a hx
    exact hmax x (of_decide_eq_true (List.mem_filter.mp hx_in).2)

/-- Lifting per-part `hashEvict` outputs to a global `PtrHash` PHF (`main.tex:453, 499–540`):
if `hashEvict` succeeds on every part `p ∈ [P]`, assembling those per-part pilot tables yields a
global perfect hash function into `[P * S]`. -/
theorem isPHF_of_per_part_hashEvict {κ : Type*} {cfg : PtrHashParams κ}
    (hwf : cfg.WellFormed) (K : Finset κ) (evictBudget : ℕ)
    (partPilots : Fin cfg.numParts → Fin cfg.bucketsPerPart → BitVec 8)
    (hbuild : ∀ p : Fin cfg.numParts,
      hashEvict
        (fun b : Fin cfg.bucketsPerPart ↦
          K.filter fun k ↦ cfg.part k = p.val ∧ cfg.localBucket k = b.val)
        (fun k pilot ↦ ⟨cfg.localSlot k pilot, hwf.reduce_lt _⟩)
        evictBudget = some (partPilots p)) :
    IsPHF K (cfg.numParts * cfg.slotsPerPart)
      (cfg.slot fun idx ↦
        partPilots
          ⟨idx.val / cfg.bucketsPerPart,
            (Nat.div_lt_iff_lt_mul hwf.bucketsPerPart_pos).mpr idx.isLt⟩
          ⟨idx.val % cfg.bucketsPerPart, Nat.mod_lt _ hwf.bucketsPerPart_pos⟩) := by
  rw [cfg.isPHF_slot_iff_per_part hwf]
  intro p k₁ hk₁ k₂ hk₂ heq
  have hk₁' := Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)
  have hk₂' := Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)
  set b₁ : Fin cfg.bucketsPerPart := ⟨cfg.localBucket k₁, cfg.localBucket_lt hwf k₁⟩
  set b₂ : Fin cfg.bucketsPerPart := ⟨cfg.localBucket k₂, cfg.localBucket_lt hwf k₂⟩
  have hslice : ∀ b : Fin cfg.bucketsPerPart,
      slicePartPilots
        (fun idx : Fin (cfg.numParts * cfg.bucketsPerPart) ↦
          partPilots
            ⟨idx.val / cfg.bucketsPerPart,
              (Nat.div_lt_iff_lt_mul hwf.bucketsPerPart_pos).mpr idx.isLt⟩
            ⟨idx.val % cfg.bucketsPerPart, Nat.mod_lt _ hwf.bucketsPerPart_pos⟩) p b =
        partPilots p b := by
    intro b
    rw [slicePartPilots_apply]
    have hdiv : (p.val * cfg.bucketsPerPart + b.val) / cfg.bucketsPerPart = p.val := by
      rw [Nat.mul_comm p.val cfg.bucketsPerPart, Nat.mul_add_div hwf.bucketsPerPart_pos,
        Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    have hmod : (p.val * cfg.bucketsPerPart + b.val) % cfg.bucketsPerPart = b.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.isLt]
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod
  have heq' : cfg.localSlot k₁ (partPilots p b₁) = cfg.localSlot k₂ (partPilots p b₂) := by
    simpa [b₁, b₂, hslice] using heq
  have hmem₁ : k₁ ∈ K.filter (fun k ↦ cfg.part k = p.val ∧ cfg.localBucket k = b₁.val) :=
    Finset.mem_filter.mpr ⟨hk₁'.1, hk₁'.2, rfl⟩
  have hmem₂ : k₂ ∈ K.filter (fun k ↦ cfg.part k = p.val ∧ cfg.localBucket k = b₂.val) :=
    Finset.mem_filter.mpr ⟨hk₂'.1, hk₂'.2, rfl⟩
  exact (hashEvict_sound (hbuild p) b₁ b₂ k₁ hmem₁ k₂ hmem₂ (Fin.ext heq')).2

/-! ### Appendix B: Sharding Partition and Construction Invariance (`main.tex:1219–1250`) -/

/-- Shard interval `sᵢ := [2^64 · i / s, 2^64 · (i + 1) / s)` expressed in exact integer
arithmetic (`main.tex:1227–1228`). -/
@[expose] def inShard (s i h : ℕ) : Prop :=
  2 ^ 64 * i ≤ s * h ∧ s * h < 2 ^ 64 * (i + 1)

/-- For `0 < s`, a 64-bit hash `h` lies in shard `sᵢ` iff `hi64 s h = i`. -/
theorem inShard_iff_hi64 {s i h : ℕ} :
    inShard s i h ↔ hi64 s h = i := by
  rw [inShard, hi64_eq_iff, Nat.mul_comm i (2 ^ 64), Nat.mul_comm (i + 1) (2 ^ 64)]

/-- The `s` shard intervals partition `[2^64)` into `s` pairwise disjoint covering intervals
(`main.tex:1226–1228`). -/
theorem shards_partition {s : ℕ} (hs : 0 < s) (h : BitVec 64) :
    ∃! i : Fin s, inShard s i.val h.toNat := by
  refine ⟨⟨hi64 s h.toNat, mulHi_lt hs h.isLt⟩, inShard_iff_hi64.mpr rfl, ?_⟩
  intro j hj
  exact Fin.ext (inShard_iff_hi64.mp hj).symm

/-- Exact part-to-shard alignment (`main.tex:1229–1232`): when `P = s · q` (`s, q > 0`), a key's
part index `partFn P h` falls in shard `i`'s part block `[i · q, (i + 1) · q)` iff `h ∈ sᵢ`. -/
theorem part_in_shard_iff {s q i : ℕ} (hq : 0 < q) (h : BitVec 64) :
    i * q ≤ partFn (s * q) h ∧ partFn (s * q) h < (i + 1) * q ↔ inShard s i h.toNat := by
  have hpos : 0 < 2 ^ 64 := Nat.two_pow_pos 64
  rw [partFn_eq_div, inShard, Nat.le_div_iff_mul_le hpos, Nat.div_lt_iff_lt_mul hpos]
  have h1 : i * q * 2 ^ 64 = q * (2 ^ 64 * i) := by ring
  have h2 : s * q * h.toNat = q * (s * h.toNat) := by ring
  have h3 : (i + 1) * q * 2 ^ 64 = q * (2 ^ 64 * (i + 1)) := by ring
  rw [h1, h2, h3, Nat.mul_le_mul_left_iff hq, Nat.mul_lt_mul_left hq]

/-- Direct assembly of a flat global pilot array from per-part pilot functions. -/
def assemblePilots {P B : ℕ} (hB : 0 < B) (partPilots : Fin P → Fin B → BitVec 8) :
    Fin (P * B) → BitVec 8 :=
  fun idx ↦
    partPilots
      ⟨idx.val / B, (Nat.div_lt_iff_lt_mul hB).mpr idx.isLt⟩
      ⟨idx.val % B, Nat.mod_lt _ hB⟩

/-- Sharded assembly of the global pilot array (`P = s · q` parts grouped into `s` shards of `q`
parts each, `main.tex:1229–1232`). -/
def assembleShardedPilots {s q B : ℕ} (hB : 0 < B)
    (partPilots : Fin (s * q) → Fin B → BitVec 8) :
    Fin ((s * q) * B) → BitVec 8 :=
  fun idx ↦
    let p := idx.val / B
    let shardIdx := p / q
    let localPart := p % q
    let b := idx.val % B
    partPilots
      ⟨shardIdx * q + localPart, by
        have hp : p < s * q := (Nat.div_lt_iff_lt_mul hB).mpr idx.isLt
        have hdiv : p / q * q + p % q = p := by
          rw [Nat.mul_comm]
          exact Nat.div_add_mod p q
        dsimp only [shardIdx, localPart]
        omega⟩
      ⟨b, Nat.mod_lt _ hB⟩

/-- Sharding independence (`main.tex:1231–1232`): constructing pilots shard-by-shard (whether
in-memory, on-disk, or hybrid) produces the exact same pilot array as direct construction. -/
theorem sharding_pilot_independence {s q B : ℕ} (hB : 0 < B)
    (partPilots : Fin (s * q) → Fin B → BitVec 8) :
    assembleShardedPilots hB partPilots = assemblePilots hB partPilots := by
  funext idx
  dsimp [assembleShardedPilots, assemblePilots]
  congr 1
  ext
  simpa [Nat.mul_comm] using Nat.div_add_mod (idx.val / B) q

/-- Hybrid sharding pass coverage (`main.tex:1246–1249`): processing `s` shards in batches of
`D > 0` shards per pass requires `⌈s / D⌉ = (s + D - 1) / D` passes, visiting each shard
`i ∈ [s]` in a unique pass `pass < ⌈s / D⌉` at a unique offset `off < D`. -/
theorem hybrid_sharding_passes {s D : ℕ} (hD : 0 < D) (i : Fin s) :
    ∃! pair : Fin ((s + D - 1) / D) × Fin D, pair.1.val * D + pair.2.val = i.val := by
  have hpass : i.val / D < (s + D - 1) / D := by
    have hi : i.val < s := i.isLt
    have hmul : i.val / D * D ≤ i.val := Nat.div_mul_le_self i.val D
    have hlt : (i.val / D + 1) * D ≤ s + D - 1 := by
      have : (i.val / D + 1) * D = i.val / D * D + D := by ring
      omega
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hD).mpr hlt)
  refine ⟨(⟨i.val / D, hpass⟩, ⟨i.val % D, Nat.mod_lt _ hD⟩), ?_, ?_⟩
  · dsimp only
    simpa [Nat.mul_comm] using Nat.div_add_mod i.val D
  · rintro ⟨p, o⟩ hpo
    dsimp only at hpo
    have hp : p.val = i.val / D := by
      rw [← hpo, Nat.mul_comm p.val D, Nat.mul_add_div hD, Nat.div_eq_of_lt o.isLt, Nat.add_zero]
    have ho : o.val = i.val % D := by
      rw [← hpo, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt o.isLt]
    exact Prod.ext (Fin.ext hp) (Fin.ext ho)

/-! ### Appendix A: Two-Pass Batched Query Equivalence (`main.tex:1106–1113`) -/

/-- Two-pass batched query execution (`main.tex:1106–1113`): splits `keys` into batches of size
`batchSize`; in each batch, pass 1 computes `stage1` (hash, bucket, prefetch) and pass 2 computes
`stage2` (slot and remap lookup). -/
def batchQuery {κ α β : Type*} (batchSize : ℕ) (stage1 : κ → α) (stage2 : α → β) :
    List κ → List β
  | [] => []
  | k :: ks =>
    match batchSize with
    | 0 => (k :: ks).map (stage2 ∘ stage1)
    | b + 1 =>
      let batch := (k :: ks).take (b + 1)
      let rest := (k :: ks).drop (b + 1)
      let pass1 := batch.map stage1
      let pass2 := pass1.map stage2
      pass2 ++ batchQuery (b + 1) stage1 stage2 rest
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Two-pass batched querying returns the exact same output list as querying each key one by one
(`main.tex:1106–1113`). -/
theorem batchQuery_eq_map {κ α β : Type*} (batchSize : ℕ) (stage1 : κ → α) (stage2 : α → β)
    (keys : List κ) :
    batchQuery batchSize stage1 stage2 keys = keys.map (stage2 ∘ stage1) := by
  induction hn : keys.length using Nat.strong_induction_on generalizing keys with
  | ind n ih =>
    cases keys with
    | nil => simp [batchQuery]
    | cons k ks =>
      cases batchSize with
      | zero => simp [batchQuery]
      | succ b =>
        rw [batchQuery]
        have hlt : ((k :: ks).drop (b + 1)).length < n := by
          simp only [List.length_drop, List.length_cons] at hn ⊢
          omega
        rw [List.map_map, ih _ hlt _ rfl, ← List.map_append, List.take_append_drop]

end Papers.arxiv_2502_15539

end
