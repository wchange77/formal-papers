module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Walther, Wejdene Mansour, Johann
   Maximilian Zollner, Martin Werner, "Extending the Applicability of Bloom Filters by Relaxing
   their Parameter Constraints", arXiv:2502.02193, https://arxiv.org/abs/2502.02193, DOI:
   https://doi.org/10.1007/978-3-032-05727-3_2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2502_02193.RationalBloom

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variably-Sized Block Bloom Filters (`arXiv:2502.02193`, Section 4)

Formalization of Section 4 (*Variably-Sized Block Bloom Filters*) of
*"Extending the Applicability of Bloom Filters by Relaxing their Parameter Constraints"*
(`arXiv:2502.02193`): binary power-of-two decomposition, subset hash functions, the VSBBF data
structure, double-hashing insertion (Algorithm 2), zero false negatives, product false positive
rate, optimal-rate preservation, zero storage overhead, processing-time conjecture, and
block-subset compression.

## Main results

* `binaryBlocks_isPowerOfTwo`, `binaryBlocks_pairwise_gt`, `binaryBlocks_unique`,
  `isVariableSized_iff`, `isVariableSized_iff_two_le_hammingWeight`:
  Definition 3 (`def:variable_sized_bf`) and Lemma 2 (unique strictly decreasing power-of-two
  binary decomposition, with paper examples `m = 11` and `m = 25`).
* `blockSlot_disjoint`, `blockSlot_injective_same`, `blockSlot_surjective`,
  `subsetHash_eq_mod_add`, `subsetHash_mem_range`, `subsetHash_disjoint`:
  Definition 4 (subset hash functions partitioning `Fin m` into disjoint power-of-two blocks).
* `vsbbf_blockSlice_insertSet`, `vsbbf_no_false_negatives`, `vsbbf_no_false_negatives_list`,
  `doubleHashVSBBF`, `doubleHashVSBBF_no_false_negatives`:
  Definition 5, Algorithm 2 (`alg:blockbloom_insert`), and Lemma 3 (zero false negatives).
* `vsbbf_fp_prob_eq_prod_ennreal`, `vsbbf_fp_prob_eq_prod`, `vsbbfFpRateExp`:
  Theorem 2 — exact product formula `p_FP^Block = ∏_j p_FP^j` under block independence and its
  exponential-model specialization.
* `vsbbf_fpRateExp_eq_bf_fpRateExp`, `vsbbf_binaryBlocks_fpRateExp_eq`:
  Corollary 1 — equivalence of the exponential false positive rate of the optimally configured
  VSBBF with a single Bloom filter of total length `m_BF = ∑_j m_j`.
* `vsbbfSchedule`, `vsbbf_zero_storage_overhead`:
  Corollary 2 — deterministic recovery of `(m_j, k_j*)` from `(m_BF, n)` with zero storage
  overhead.
* `ProcessingTimeConjecture`, `hammingWeight_eq_sum_digits`,
  `vsbbf_processing_time_le_of_cost_bound`:
  Conjecture 1, Hamming-weight identity, and the sufficient cost-model criterion.
* `vsbbf_subblocks_no_false_negatives`, `vsbbf_compression_ratio_bounds`:
  Block-subset compression ratios preserving zero false negatives.
-/

public section

namespace Papers.arxiv_2502_02193

/-! ### Definition 3 & Lemma 2: Binary power-of-two decomposition -/

/-- Definition 3 (`def:variable_sized_bf`): a filter length `m` is variably sized if there exists
`c ∈ ℕ` with `2 ^ c < m < 2 ^ (c + 1)` (equivalently, `m > 0` is not a power of two). -/
@[expose] def IsVariableSized (m : ℕ) : Prop :=
  ∃ c : ℕ, 2 ^ c < m ∧ m < 2 ^ (c + 1)

/-- The strictly decreasing list of exponents `c_j` appearing in the binary representation of
`m` (Section 4, Lemma 2 and Definition 5). -/
@[expose] def binaryExponents (m : ℕ) : List ℕ :=
  m.bitIndices.reverse

/-- The strictly decreasing list of power-of-two block lengths `m_j = 2 ^ c_j` summing to `m`
(Section 4, Lemma 2 and Definition 5). -/
@[expose] def binaryBlocks (m : ℕ) : List ℕ :=
  (binaryExponents m).map (fun c ↦ 2 ^ c)

/-- The Hamming weight (number of `1`-bits in binary representation) of `m`, equal to the number
of blocks `J` in the VSBBF (Section 4, Conjecture 1 discussion). -/
@[expose] def hammingWeight (m : ℕ) : ℕ :=
  (binaryExponents m).length

/-- The number of binary blocks equals `hammingWeight m`. -/
theorem binaryBlocks_length (m : ℕ) : (binaryBlocks m).length = hammingWeight m := by
  simp [binaryBlocks, hammingWeight]

/-- The binary power-of-two block lengths sum to `m`. -/
theorem binaryBlocks_sum (m : ℕ) : (binaryBlocks m).sum = m := by
  unfold binaryBlocks binaryExponents
  rw [List.map_reverse, List.sum_reverse]
  exact Nat.sum_map_two_pow_bitIndices m

/-- The starting slot offset `min(I^j_BF) = ∑_{i < j} bs[i]` of block `j` in a flat bit array
partitioned into blocks of lengths `bs` (Section 4, Definition 4). -/
@[expose] def blockOffset (bs : List ℕ) (j : Fin bs.length) : ℕ :=
  (bs.take j.val).sum

/-- Any slot within block `j` lands strictly inside `[0, bs.sum)`. -/
theorem blockOffset_add_lt_sum (bs : List ℕ) (j : Fin bs.length) (idx : Fin (bs.get j)) :
    blockOffset bs j + idx.val < bs.sum := by
  unfold blockOffset
  have hsplit : bs.take j.val ++ bs.get j :: bs.drop (j.val + 1) = bs := by
    have hdrop : bs.drop j.val = bs.get j :: bs.drop (j.val + 1) := by
      rw [List.get_eq_getElem]
      exact List.drop_eq_getElem_cons j.isLt
    rw [← hdrop, List.take_append_drop]
  have hsum : bs.sum = (bs.take j.val).sum + bs.get j + (bs.drop (j.val + 1)).sum := by
    conv_lhs => rw [← hsplit]
    rw [List.sum_append, List.sum_cons, ← Nat.add_assoc]
  have hidx : idx.val < bs.get j := idx.isLt
  omega

/-- Embedding of a local block slot `idx : Fin ((binaryBlocks m).get j)` into the flat filter
array `Fin m` at index `blockOffset (binaryBlocks m) j + idx` (Section 4, Definition 4–5). -/
@[expose] def blockSlot (m : ℕ) (j : Fin (binaryBlocks m).length)
    (idx : Fin ((binaryBlocks m).get j)) : Fin m :=
  ⟨blockOffset (binaryBlocks m) j + idx.val, by
    simpa [binaryBlocks_sum m] using blockOffset_add_lt_sum (binaryBlocks m) j idx⟩

/-- Definition 4 (`H_j(x) = (h(x) & (2^c - 1)) + offset`): subset hash function mapping an
integer hash `h x` into the power-of-two block `[offset, offset + 2^c)`. -/
@[expose] def subsetHash {α : Type*} (offset c : ℕ) (h : α → ℕ) (x : α) : ℕ :=
  (h x &&& (2 ^ c - 1)) + offset

/-- Definition 5: a Variably-Sized Block Bloom Filter (VSBBF) of total length `m` partitioned
into `J = hammingWeight m` blocks of strictly decreasing power-of-two lengths `binaryBlocks m`,
with block `j` operating as an RBF with `ks j` hash functions. -/
@[ext]
structure VSBBF (α : Type*) (m : ℕ) (ks : Fin (binaryBlocks m).length → ℝ) where
  /-- The component Rational Bloom Filter for each power-of-two block `j`. -/
  blockFilter :
    (j : Fin (binaryBlocks m).length) →
      RationalBloomFilter α ((binaryBlocks m).get j) (ks j)

namespace VSBBF

variable {α : Type*} {m : ℕ} {ks : Fin (binaryBlocks m).length → ℝ}

/-- Restrict a flat bit array `Fin m → Bool` to the slice of block `j`. -/
def blockSlice (bits : Fin m → Bool) (j : Fin (binaryBlocks m).length) :
    Fin ((binaryBlocks m).get j) → Bool :=
  fun idx ↦ bits (blockSlot m j idx)

@[simp]
theorem blockSlice_apply (bits : Fin m → Bool) (j : Fin (binaryBlocks m).length)
    (idx : Fin ((binaryBlocks m).get j)) :
    blockSlice bits j idx = bits (blockSlot m j idx) := by rfl

/-- Insert a single element `x` into a flat VSBBF bit array `bits : Fin m → Bool` by setting
all subset-hashed positions in every block `j`. -/
noncomputable def insert (v : VSBBF α m ks) (bits : Fin m → Bool) (x : α) : Fin m → Bool :=
  fun i ↦
    bits i ||
      decide (∃ j : Fin (binaryBlocks m).length,
        (∃ r : Fin ⌊ks j⌋₊, blockSlot m j ((v.blockFilter j).baseHashes r x) = i) ∨
        ((v.blockFilter j).extraHash.activate x = true ∧
          blockSlot m j ((v.blockFilter j).extraHash.hash x) = i))

/-- Insert a list of elements sequentially into an empty VSBBF bit array. -/
noncomputable def insertList (v : VSBBF α m ks) (xs : List α) : Fin m → Bool :=
  xs.foldl v.insert (emptyBitArray m)

theorem insert_apply_eq_true_iff (v : VSBBF α m ks) (bits : Fin m → Bool)
    (x : α) (i : Fin m) :
    v.insert bits x i = true ↔
      bits i = true ∨
        ∃ j : Fin (binaryBlocks m).length,
          (∃ r : Fin ⌊ks j⌋₊, blockSlot m j ((v.blockFilter j).baseHashes r x) = i) ∨
          ((v.blockFilter j).extraHash.activate x = true ∧
            blockSlot m j ((v.blockFilter j).extraHash.hash x) = i) := by
  simp [insert]

theorem insertList_eq_foldl (v : VSBBF α m ks) (xs : List α) :
    v.insertList xs = xs.foldl v.insert (emptyBitArray m) := by rfl

/-- Insert a finite set `S` into an empty VSBBF bit array. -/
noncomputable def insertSet (v : VSBBF α m ks) (S : Finset α) : Fin m → Bool :=
  fun i ↦ by
    classical
    exact decide (∃ x ∈ S, ∃ j : Fin (binaryBlocks m).length,
      (∃ r : Fin ⌊ks j⌋₊, blockSlot m j ((v.blockFilter j).baseHashes r x) = i) ∨
      ((v.blockFilter j).extraHash.activate x = true ∧
        blockSlot m j ((v.blockFilter j).extraHash.hash x) = i))

/-- Query a VSBBF bit array `bits` for `x`: returns `true` iff every block filter reports
`true` on its corresponding slice of `bits` (Section 4, Lemma 3 and Theorem 2). -/
noncomputable def query (v : VSBBF α m ks) (bits : Fin m → Bool) (x : α) : Bool :=
  decide (∀ j : Fin (binaryBlocks m).length,
    (v.blockFilter j).query (blockSlice bits j) x = true)

theorem query_eq_true_iff (v : VSBBF α m ks) (bits : Fin m → Bool) (x : α) :
    v.query bits x = true ↔
      ∀ j : Fin (binaryBlocks m).length,
        (v.blockFilter j).query (blockSlice bits j) x = true := by
  simp [query]

theorem insertSet_eq_true_iff (v : VSBBF α m ks) (S : Finset α) (i : Fin m) :
    v.insertSet S i = true ↔
      ∃ x ∈ S, ∃ j : Fin (binaryBlocks m).length,
        (∃ r : Fin ⌊ks j⌋₊, blockSlot m j ((v.blockFilter j).baseHashes r x) = i) ∨
        ((v.blockFilter j).extraHash.activate x = true ∧
          blockSlot m j ((v.blockFilter j).extraHash.hash x) = i) := by
  classical
  simp [insertSet]

end VSBBF

/-- The binary exponents `binaryExponents m` are strictly decreasing. -/
theorem binaryExponents_pairwise_gt (m : ℕ) :
    List.Pairwise (· > ·) (binaryExponents m) := by
  unfold binaryExponents
  rw [List.pairwise_reverse]
  exact Nat.bitIndices_sorted.pairwise

/-- Every block length in `binaryBlocks m` is a power of two (`m_j = 2 ^ c_j`). -/
theorem binaryBlocks_isPowerOfTwo (m : ℕ) :
    ∀ b ∈ binaryBlocks m, ∃ c : ℕ, b = 2 ^ c := by
  intro b hb
  unfold binaryBlocks at hb
  rcases List.mem_map.mp hb with ⟨c, _, rfl⟩
  exact ⟨c, rfl⟩

/-- Every block length in `binaryBlocks m` is strictly positive. -/
theorem binaryBlocks_pos (m : ℕ) : ∀ b ∈ binaryBlocks m, 0 < b := by
  intro b hb
  rcases binaryBlocks_isPowerOfTwo m b hb with ⟨c, rfl⟩
  exact Nat.two_pow_pos c

/-- Lemma 2: the power-of-two block lengths `binaryBlocks m` are strictly decreasing
(`m_j > m_{j + 1}`). -/
theorem binaryBlocks_pairwise_gt (m : ℕ) :
    List.Pairwise (· > ·) (binaryBlocks m) := by
  unfold binaryBlocks
  rw [List.pairwise_map]
  refine (binaryExponents_pairwise_gt m).imp ?_
  intro a b hab
  exact Nat.pow_lt_pow_right (by norm_num) hab

/-- Lemma 2 (existence statement): every natural number `m` decomposes into a strictly decreasing
list of power-of-two summands whose sum equals `m`. -/
theorem exists_binary_powerOfTwo_decomposition (m : ℕ) :
    ∃ bs : List ℕ,
      (∀ b ∈ bs, ∃ c : ℕ, b = 2 ^ c) ∧ List.Pairwise (· > ·) bs ∧ bs.sum = m :=
  ⟨binaryBlocks m, binaryBlocks_isPowerOfTwo m, binaryBlocks_pairwise_gt m, binaryBlocks_sum m⟩

/-- The binary block decomposition of `0` is empty. -/
@[simp]
theorem binaryBlocks_zero : binaryBlocks 0 = [] := by
  simp [binaryBlocks, binaryExponents, Nat.bitIndices_zero]

/-- The binary block decomposition of any power of two `2 ^ c` is the singleton `[2 ^ c]`. -/
@[simp]
theorem binaryBlocks_two_pow (c : ℕ) : binaryBlocks (2 ^ c) = [2 ^ c] := by
  simp [binaryBlocks, binaryExponents, Nat.bitIndices_two_pow]

/-- Lemma 2 (uniqueness): any strictly decreasing list of powers of two summing to `m` is
identically `binaryBlocks m`. -/
theorem binaryBlocks_unique {bs : List ℕ} (hpow : ∀ b ∈ bs, ∃ c : ℕ, b = 2 ^ c)
    (hgt : List.Pairwise (· > ·) bs) :
    binaryBlocks bs.sum = bs := by
  have hex : ∃ cs : List ℕ, bs = cs.map (fun c ↦ 2 ^ c) := by
    induction bs with
    | nil => exact ⟨[], rfl⟩
    | cons b tl ih =>
      obtain ⟨c, rfl⟩ := hpow b (by simp)
      obtain ⟨cs, hcs⟩ := ih (fun x hx ↦ hpow x (by simp [hx])) (List.pairwise_cons.mp hgt).2
      exact ⟨c :: cs, by simp [hcs]⟩
  obtain ⟨cs, rfl⟩ := hex
  have hcs_gt : List.Pairwise (· > ·) cs := by
    rw [List.pairwise_map] at hgt
    exact hgt.imp (fun {a b} hab ↦ (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hab)
  have hrev_lt : cs.reverse.SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_reverse]
    exact hcs_gt
  have hsum_eq : (cs.map (fun c ↦ 2 ^ c)).sum = (cs.reverse.map (fun c ↦ 2 ^ c)).sum := by
    rw [List.map_reverse, List.sum_reverse]
  unfold binaryBlocks binaryExponents
  rw [hsum_eq, Nat.bitIndices_sum_map_two_pow hrev_lt, List.reverse_reverse]

/-- Paper example (Figure 4): `m = 11` decomposes into `[8, 2, 1]`. -/
theorem binaryBlocks_11 : binaryBlocks 11 = [8, 2, 1] := by
  have h := binaryBlocks_unique (bs := [8, 2, 1])
    (by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨3, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩)
    (by decide)
  simpa using h

/-- Paper example (Figure 5): `m = 25` decomposes into `[16, 8, 1]`. -/
theorem binaryBlocks_25 : binaryBlocks 25 = [16, 8, 1] := by
  have h := binaryBlocks_unique (bs := [16, 8, 1])
    (by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨4, by norm_num⟩
      · exact ⟨3, by norm_num⟩
      · exact ⟨0, by norm_num⟩)
    (by decide)
  simpa using h

/-- Characterization of Definition 3 (`IsVariableSized`): `m` satisfies `2 ^ c < m < 2 ^ (c + 1)`
for some `c` iff `m > 0` and `m` is not a power of two. -/
theorem isVariableSized_iff (m : ℕ) :
    IsVariableSized m ↔ 0 < m ∧ ¬ ∃ c : ℕ, m = 2 ^ c := by
  constructor
  · rintro ⟨c, h1, h2⟩
    refine ⟨lt_trans (Nat.two_pow_pos c) h1, ?_⟩
    rintro ⟨d, rfl⟩
    have hd1 : c < d := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
    have hd2 : d < c + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    omega
  · rintro ⟨hm, hnotpow⟩
    refine ⟨Nat.log 2 m, ?_, ?_⟩
    · have hle : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm.ne'
      exact lt_of_le_of_ne hle (fun heq ↦ hnotpow ⟨Nat.log 2 m, heq.symm⟩)
    · exact Nat.lt_pow_succ_log_self (by norm_num) m

/-- Characterization of Definition 3 via Hamming weight: `m` is variably sized iff its binary
decomposition has at least `2` blocks (`2 ≤ hammingWeight m`). -/
theorem isVariableSized_iff_two_le_hammingWeight (m : ℕ) :
    IsVariableSized m ↔ 2 ≤ hammingWeight m := by
  rw [isVariableSized_iff, ← binaryBlocks_length]
  constructor
  · rintro ⟨hm, hnotpow⟩
    by_contra hlt
    push Not at hlt
    have hcases : (binaryBlocks m).length = 0 ∨ (binaryBlocks m).length = 1 := by omega
    rcases hcases with h0 | h1
    · have hnil : binaryBlocks m = [] := List.eq_nil_of_length_eq_zero h0
      have hm0 : m = 0 := by rw [← binaryBlocks_sum m, hnil]; rfl
      omega
    · rcases List.length_eq_one_iff.mp h1 with ⟨b, hb⟩
      have hb_pow := binaryBlocks_isPowerOfTwo m b (by rw [hb]; simp)
      rcases hb_pow with ⟨c, rfl⟩
      have hm_eq : m = 2 ^ c := by rw [← binaryBlocks_sum m, hb]; simp
      exact hnotpow ⟨c, hm_eq⟩
  · intro hge
    refine ⟨?_, ?_⟩
    · by_contra hm0
      have heq : m = 0 := by omega
      rw [heq, binaryBlocks_zero] at hge
      simp at hge
    · rintro ⟨c, rfl⟩
      rw [binaryBlocks_two_pow] at hge
      simp at hge

/-- `m = 11` (Figure 4) is variably sized. -/
theorem isVariableSized_11 : IsVariableSized 11 := ⟨3, by norm_num, by norm_num⟩

/-- `m = 25` (Figure 5) is variably sized. -/
theorem isVariableSized_25 : IsVariableSized 25 := ⟨4, by norm_num, by norm_num⟩

/-! ### Contiguous block partition of `Fin m` & Definition 4 (Subset Hash Functions) -/

/-- The `j`-th block length in `binaryBlocks m` equals `2 ^ ((binaryExponents m).get j')`. -/
theorem binaryBlocks_get_eq_two_pow (m : ℕ) (j : Fin (binaryBlocks m).length) :
    (binaryBlocks m).get j =
      2 ^ ((binaryExponents m).get ⟨j.val, by simpa [binaryBlocks] using j.isLt⟩) := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [binaryBlocks, List.getElem_map]

/-- If `j₁ < j₂`, then the end of block `j₁` is at most the start of block `j₂`. -/
theorem blockOffset_add_le_blockOffset {bs : List ℕ} {j₁ j₂ : Fin bs.length} (hlt : j₁ < j₂) :
    blockOffset bs j₁ + bs.get j₁ ≤ blockOffset bs j₂ := by
  unfold blockOffset
  have htake1 : bs.take (j₁.val + 1) = bs.take j₁.val ++ [bs.get j₁] := by
    rw [List.take_add_one, List.getElem?_eq_getElem j₁.isLt, Option.toList_some,
      List.get_eq_getElem]
  have hsum1 : (bs.take (j₁.val + 1)).sum = (bs.take j₁.val).sum + bs.get j₁ := by
    rw [htake1, List.sum_append, List.sum_singleton]
  rw [← hsum1]
  have hle : j₁.val + 1 ≤ j₂.val := hlt
  have hsplit : bs.take j₂.val =
      bs.take (j₁.val + 1) ++ (bs.drop (j₁.val + 1)).take (j₂.val - (j₁.val + 1)) := by
    have h1 : bs.take (j₁.val + 1) = (bs.take j₂.val).take (j₁.val + 1) := by
      rw [List.take_take, Nat.min_eq_left hle]
    conv_lhs => rw [← List.take_append_drop (j₁.val + 1) (bs.take j₂.val)]
    rw [← h1, List.drop_take]
  rw [hsplit, List.sum_append]
  exact Nat.le_add_right _ _

/-- Distinct blocks occupy strictly disjoint slots in `Fin m`. -/
theorem blockSlot_disjoint (m : ℕ) {j₁ j₂ : Fin (binaryBlocks m).length} (hne : j₁ ≠ j₂)
    (idx₁ : Fin ((binaryBlocks m).get j₁)) (idx₂ : Fin ((binaryBlocks m).get j₂)) :
    blockSlot m j₁ idx₁ ≠ blockSlot m j₂ idx₂ := by
  intro heq
  have hval : blockOffset (binaryBlocks m) j₁ + idx₁.val =
      blockOffset (binaryBlocks m) j₂ + idx₂.val := congrArg Fin.val heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hbound := blockOffset_add_le_blockOffset hlt
    have hi := idx₁.isLt
    omega
  · have hbound := blockOffset_add_le_blockOffset hgt
    have hi := idx₂.isLt
    omega

/-- Within a single block `j`, `blockSlot m j` is injective. -/
theorem blockSlot_injective_same (m : ℕ) (j : Fin (binaryBlocks m).length)
    {idx₁ idx₂ : Fin ((binaryBlocks m).get j)}
    (heq : blockSlot m j idx₁ = blockSlot m j idx₂) :
    idx₁ = idx₂ := by
  have hval : blockOffset (binaryBlocks m) j + idx₁.val =
      blockOffset (binaryBlocks m) j + idx₂.val := congrArg Fin.val heq
  exact Fin.ext (by omega)

/-- Every flat slot `i : Fin m` belongs to some block `j` at some local offset `idx`. -/
theorem blockSlot_surjective (m : ℕ) (i : Fin m) :
    ∃ (j : Fin (binaryBlocks m).length) (idx : Fin ((binaryBlocks m).get j)),
      blockSlot m j idx = i := by
  suffices h : ∀ (bs : List ℕ) (n : ℕ), n < bs.sum →
      ∃ (j : Fin bs.length) (idx : Fin (bs.get j)), blockOffset bs j + idx.val = n by
    obtain ⟨j, idx, hval⟩ := h (binaryBlocks m) i.val (by rw [binaryBlocks_sum m]; exact i.isLt)
    exact ⟨j, idx, Fin.ext hval⟩
  intro bs
  induction bs with
  | nil =>
    intro n hn
    simp at hn
  | cons b tl ih =>
    intro n hn
    by_cases hnb : n < b
    · refine ⟨⟨0, by simp⟩, ⟨n, by simpa using hnb⟩, ?_⟩
      simp [blockOffset]
    · have hlt : n - b < tl.sum := by
        simp only [List.sum_cons] at hn
        omega
      obtain ⟨j, idx, hval⟩ := ih (n - b) hlt
      refine ⟨⟨j.val + 1, by simp [j.isLt]⟩, ⟨idx.val, by simp⟩, ?_⟩
      have hoff : blockOffset (b :: tl) ⟨j.val + 1, by simp [j.isLt]⟩ = b + blockOffset tl j := by
        simp [blockOffset]
      change blockOffset (b :: tl) ⟨j.val + 1, _⟩ + idx.val = n
      rw [hoff]
      omega

/-- Definition 4 + Equation (3): a subset hash function on a block of power-of-two length `2 ^ c`
and starting index `offset` equals `(h x % 2 ^ c) + offset`. -/
theorem subsetHash_eq_mod_add {α : Type*} (offset c : ℕ) (h : α → ℕ) (x : α) :
    subsetHash offset c h x = h x % 2 ^ c + offset := by
  unfold subsetHash
  rw [Nat.and_two_pow_sub_one_eq_mod]

/-- Definition 4: a subset hash function maps every input strictly into its block slot range
`[offset, offset + 2 ^ c)`. -/
theorem subsetHash_mem_range {α : Type*} (offset c : ℕ) (h : α → ℕ) (x : α) :
    offset ≤ subsetHash offset c h x ∧ subsetHash offset c h x < offset + 2 ^ c := by
  rw [subsetHash_eq_mod_add]
  have hmod : h x % 2 ^ c < 2 ^ c := Nat.mod_lt _ (Nat.two_pow_pos c)
  omega

/-- Subset hash functions targeting distinct binary blocks `j₁ ≠ j₂` have disjoint output ranges
in `{0, ..., m - 1}`. -/
theorem subsetHash_disjoint {α : Type*} (m : ℕ) {j₁ j₂ : Fin (binaryBlocks m).length}
    (hne : j₁ ≠ j₂) (h₁ h₂ : α → ℕ) (x y : α) :
    subsetHash (blockOffset (binaryBlocks m) j₁)
      ((binaryExponents m).get ⟨j₁.val, by simpa [binaryBlocks] using j₁.isLt⟩) h₁ x ≠
    subsetHash (blockOffset (binaryBlocks m) j₂)
      ((binaryExponents m).get ⟨j₂.val, by simpa [binaryBlocks] using j₂.isLt⟩) h₂ y := by
  set c₁ := (binaryExponents m).get ⟨j₁.val, by simpa [binaryBlocks] using j₁.isLt⟩
  set c₂ := (binaryExponents m).get ⟨j₂.val, by simpa [binaryBlocks] using j₂.isLt⟩
  have h1 := subsetHash_mem_range (blockOffset (binaryBlocks m) j₁) c₁ h₁ x
  have h2 := subsetHash_mem_range (blockOffset (binaryBlocks m) j₂) c₂ h₂ y
  have hm1 : (binaryBlocks m).get j₁ = 2 ^ c₁ := binaryBlocks_get_eq_two_pow m j₁
  have hm2 : (binaryBlocks m).get j₂ = 2 ^ c₂ := binaryBlocks_get_eq_two_pow m j₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hbound := blockOffset_add_le_blockOffset hlt
    omega
  · have hbound := blockOffset_add_le_blockOffset hgt
    omega

/-! ### Lemma 3 & Algorithm 2 (`alg:blockbloom_insert`): Zero false negatives in the VSBBF -/

/-- Restricting the flat VSBBF bit array after `insertSet S` to block `j` yields identically the
bit array produced by inserting `S` into block `j`'s component RBF. -/
theorem vsbbf_blockSlice_insertSet {α : Type*} {m : ℕ}
    {ks : Fin (binaryBlocks m).length → ℝ} (v : VSBBF α m ks) (S : Finset α)
    (j : Fin (binaryBlocks m).length) :
    VSBBF.blockSlice (v.insertSet S) j = (v.blockFilter j).insertSet S := by
  funext idx
  apply Bool.eq_iff_iff.mpr
  rw [VSBBF.blockSlice_apply, VSBBF.insertSet_eq_true_iff,
    RationalBloomFilter.insertSet_eq_true_iff]
  constructor
  · rintro ⟨x, hx, j', (⟨r, hr⟩ | ⟨hact, hhash⟩)⟩
    · have hj : j' = j := by
        by_contra hne
        exact blockSlot_disjoint m hne _ _ hr
      subst hj
      exact ⟨x, hx, Or.inl ⟨r, blockSlot_injective_same m j' hr⟩⟩
    · have hj : j' = j := by
        by_contra hne
        exact blockSlot_disjoint m hne _ _ hhash
      subst hj
      exact ⟨x, hx, Or.inr ⟨hact, blockSlot_injective_same m j' hhash⟩⟩
  · rintro ⟨x, hx, (⟨r, hr⟩ | ⟨hact, hhash⟩)⟩
    · exact ⟨x, hx, j, Or.inl ⟨r, by rw [hr]⟩⟩
    · exact ⟨x, hx, j, Or.inr ⟨hact, by rw [hhash]⟩⟩

/-- Lemma 3: the Variably-Sized Block Bloom Filter (VSBBF) has no false negatives on any inserted
finite set `S` (follows directly from Lemma 1 on every block). -/
theorem vsbbf_no_false_negatives {α : Type*} {m : ℕ}
    {ks : Fin (binaryBlocks m).length → ℝ} (v : VSBBF α m ks) (S : Finset α)
    {x : α} (hx : x ∈ S) :
    v.query (v.insertSet S) x = true := by
  rw [VSBBF.query_eq_true_iff]
  intro j
  rw [vsbbf_blockSlice_insertSet]
  exact rbf_no_false_negatives (v.blockFilter j) S hx

private theorem vsbbf_foldl_insert_eq_true_iff {α : Type*} {m : ℕ}
    {ks : Fin (binaryBlocks m).length → ℝ} (v : VSBBF α m ks) (bits : Fin m → Bool)
    (xs : List α) (i : Fin m) :
    xs.foldl v.insert bits i = true ↔
      bits i = true ∨
        ∃ x ∈ xs, ∃ j : Fin (binaryBlocks m).length,
          (∃ r : Fin ⌊ks j⌋₊, blockSlot m j ((v.blockFilter j).baseHashes r x) = i) ∨
          ((v.blockFilter j).extraHash.activate x = true ∧
            blockSlot m j ((v.blockFilter j).extraHash.hash x) = i) := by
  induction xs generalizing bits with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    rw [VSBBF.insert_apply_eq_true_iff]
    constructor
    · rintro ((h | ⟨j, hj⟩) | ⟨x, hx, j, hj⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, j, hj⟩
      · exact Or.inr ⟨x, Or.inr hx, j, hj⟩
    · rintro (h | ⟨x, rfl | hx, j, hj⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨j, hj⟩)
      · exact Or.inr ⟨x, hx, j, hj⟩

/-- Lemma 3 (sequential list version): inserting a list `xs` via `VSBBF.insertList` yields no
false negatives. -/
theorem vsbbf_no_false_negatives_list {α : Type*} {m : ℕ}
    {ks : Fin (binaryBlocks m).length → ℝ} (v : VSBBF α m ks) (xs : List α)
    {x : α} (hx : x ∈ xs) :
    v.query (v.insertList xs) x = true := by
  have hslice : ∀ j, VSBBF.blockSlice (v.insertList xs) j = (v.blockFilter j).insertList xs := by
    intro j
    funext idx
    apply Bool.eq_iff_iff.mpr
    rw [VSBBF.blockSlice_apply, VSBBF.insertList_eq_foldl, vsbbf_foldl_insert_eq_true_iff,
      RationalBloomFilter.insertList_eq_true_iff]
    simp only [emptyBitArray_apply, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨y, hy, j', (⟨r, hr⟩ | ⟨hact, hhash⟩)⟩
      · have hj : j' = j := by by_contra hne; exact blockSlot_disjoint m hne _ _ hr
        subst hj
        exact ⟨y, hy, Or.inl ⟨r, blockSlot_injective_same m j' hr⟩⟩
      · have hj : j' = j := by by_contra hne; exact blockSlot_disjoint m hne _ _ hhash
        subst hj
        exact ⟨y, hy, Or.inr ⟨hact, blockSlot_injective_same m j' hhash⟩⟩
    · rintro ⟨y, hy, (⟨r, hr⟩ | ⟨hact, hhash⟩)⟩
      · exact ⟨y, hy, j, Or.inl ⟨r, by rw [hr]⟩⟩
      · exact ⟨y, hy, j, Or.inr ⟨hact, by rw [hhash]⟩⟩
  rw [VSBBF.query_eq_true_iff]
  intro j
  rw [hslice j]
  exact rbf_no_false_negatives_list (v.blockFilter j) xs hx

/-- Algorithm 2 (`alg:blockbloom_insert`): construct a VSBBF using Kirsch–Mitzenmacher double
hashing `(h₁(x) + (i + m_j) * h₂(x)) & (m_j - 1)` within each power-of-two block `j` (with
per-block offset advancement `blockOffset (binaryBlocks m) j` and positive integer hash counts
`kBlock j`). -/
noncomputable def doubleHashVSBBF {α : Type*} (m : ℕ)
    (kBlock : Fin (binaryBlocks m).length → ℕ)
    (hkPos : ∀ j, 0 < kBlock j) (h₁ h₂ : α → ℕ) :
    VSBBF α m (fun j ↦ (kBlock j : ℝ)) where
  blockFilter j :=
    let mj := (binaryBlocks m).get j
    have hmj_pos : 0 < mj := binaryBlocks_pos m mj (List.get_mem _ _)
    have hpow : ∃ c, mj = 2 ^ c := binaryBlocks_isPowerOfTwo m mj (List.get_mem _ _)
    {
      k_pos := Nat.cast_pos.mpr (hkPos j)
      baseHashes := fun i x ↦
        ⟨(h₁ x + (i.val + mj) * h₂ x) &&& (mj - 1), by
          rcases hpow with ⟨c, hc⟩
          change (h₁ x + (i.val + mj) * h₂ x) &&& (mj - 1) < mj
          rw [hc, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (Nat.two_pow_pos c)⟩
      extraHash := {
        hash := fun _ ↦ ⟨0, hmj_pos⟩
        prob := 0
        prob_nonneg := le_rfl
        prob_le_one := by norm_num
        activate := fun _ ↦ false
      }
      prob_eq := by simp
    }

/-- Every flat array index produced by Algorithm 2 (`doubleHashVSBBF`) equals
`subsetHash (blockOffset (binaryBlocks m) j) c_j (fun x ↦ h₁ x + (i + m_j) * h₂ x) x`
and lies strictly within block `j`'s range inside `Fin m`. -/
theorem doubleHashVSBBF_slot_eq {α : Type*} (m : ℕ)
    (kBlock : Fin (binaryBlocks m).length → ℕ) (hkPos : ∀ j, 0 < kBlock j)
    (h₁ h₂ : α → ℕ) (j : Fin (binaryBlocks m).length)
    (i : Fin ⌊(kBlock j : ℝ)⌋₊) (x : α) :
    let v := doubleHashVSBBF m kBlock hkPos h₁ h₂
    let mj := (binaryBlocks m).get j
    let cj := (binaryExponents m).get ⟨j.val, by simpa [binaryBlocks] using j.isLt⟩
    (blockSlot m j ((v.blockFilter j).baseHashes i x)).val =
      subsetHash (blockOffset (binaryBlocks m) j) cj (fun y ↦ h₁ y + (i.val + mj) * h₂ y) x := by
  dsimp only [doubleHashVSBBF, blockSlot, subsetHash]
  have hmj : (binaryBlocks m).get j =
      2 ^ ((binaryExponents m).get ⟨j.val, by simpa [binaryBlocks] using j.isLt⟩) :=
    binaryBlocks_get_eq_two_pow m j
  rw [hmj, Nat.add_comm]

/-- Algorithm 2 (`doubleHashVSBBF`) has no false negatives on any inserted set `S`. -/
theorem doubleHashVSBBF_no_false_negatives {α : Type*} (m : ℕ)
    (kBlock : Fin (binaryBlocks m).length → ℕ) (hkPos : ∀ j, 0 < kBlock j)
    (h₁ h₂ : α → ℕ) (S : Finset α) {x : α} (hx : x ∈ S) :
    let v := doubleHashVSBBF m kBlock hkPos h₁ h₂
    v.query (v.insertSet S) x = true :=
  vsbbf_no_false_negatives (doubleHashVSBBF m kBlock hkPos h₁ h₂) S hx

/-! ### Theorem 2 & Corollary 1: VSBBF false positive rate and equality with single BF -/

/-- Theorem 2 (exact probability factorization in `ℝ≥0∞`): for a VSBBF whose `J` blocks draw
independent random configurations from probability spaces `(Ω j, μ j)`, the false positive
probability on a query element `x` after inserting `S` equals the exact product of the individual
block false positive probabilities `∏ j, p_FP^j`. -/
theorem vsbbf_fp_prob_eq_prod_ennreal {α : Type*} {m : ℕ}
    {ks : Fin (binaryBlocks m).length → ℝ}
    {Ω : Fin (binaryBlocks m).length → Type*}
    [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, MeasureTheory.Measure (Ω j)) [∀ j, MeasureTheory.IsProbabilityMeasure (μ j)]
    (blockRV : ∀ j, Ω j → RationalBloomFilter α ((binaryBlocks m).get j) (ks j))
    (S : Finset α) (x : α) :
    let jointFilter : (∀ j, Ω j) → VSBBF α m ks := fun ω ↦ ⟨fun j ↦ blockRV j (ω j)⟩
    (MeasureTheory.Measure.pi μ)
      {ω | (jointFilter ω).query ((jointFilter ω).insertSet S) x = true} =
    ∏ j : Fin (binaryBlocks m).length,
      (μ j) {ωj | (blockRV j ωj).query ((blockRV j ωj).insertSet S) x = true} := by
  intro jointFilter
  have hset :
      {ω : ∀ j, Ω j | (jointFilter ω).query ((jointFilter ω).insertSet S) x = true} =
      Set.pi Set.univ
        (fun j ↦ {ωj : Ω j | (blockRV j ωj).query ((blockRV j ωj).insertSet S) x = true}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    rw [VSBBF.query_eq_true_iff]
    constructor
    · intro h j
      have hj := h j
      rwa [vsbbf_blockSlice_insertSet] at hj
    · intro h j
      rw [vsbbf_blockSlice_insertSet]
      exact h j
  rw [hset, MeasureTheory.Measure.pi_pi]

/-- Theorem 2 (real-valued exact probability factorization): under independent block probability
measures `μ j`, the real-valued VSBBF false positive probability equals `∏ j, p_FP^j`. -/
theorem vsbbf_fp_prob_eq_prod {α : Type*} {m : ℕ}
    {ks : Fin (binaryBlocks m).length → ℝ}
    {Ω : Fin (binaryBlocks m).length → Type*}
    [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, MeasureTheory.Measure (Ω j)) [∀ j, MeasureTheory.IsProbabilityMeasure (μ j)]
    (blockRV : ∀ j, Ω j → RationalBloomFilter α ((binaryBlocks m).get j) (ks j))
    (S : Finset α) (x : α) :
    let jointFilter : (∀ j, Ω j) → VSBBF α m ks := fun ω ↦ ⟨fun j ↦ blockRV j (ω j)⟩
    ((MeasureTheory.Measure.pi μ)
      {ω | (jointFilter ω).query ((jointFilter ω).insertSet S) x = true}).toReal =
    ∏ j : Fin (binaryBlocks m).length,
      ((μ j) {ωj | (blockRV j ωj).query ((blockRV j ωj).insertSet S) x = true}).toReal := by
  intro jointFilter
  rw [vsbbf_fp_prob_eq_prod_ennreal μ blockRV S x, ENNReal.toReal_prod]

/-- Exponential-model VSBBF false positive rate (Theorem 2, Equation (6) RHS):
`∏_j (1 - exp(-k_j * n / m_j)) ^ k_j`. -/
@[expose] noncomputable def vsbbfFpRateExp (bs : List ℕ) (n : ℝ) (ks : Fin bs.length → ℝ) : ℝ :=
  ∏ j : Fin bs.length, fpRateExp (bs.get j : ℝ) n (ks j)

/-- Corollary 1 (Equation (7)): for any positive block lengths `ms : Fin J → ℝ` summing to
`mBF = ∑ j, ms j` and `n > 0`, choosing optimal hash counts `k_j* = optimalK (ms j) n` yields
the exact same exponential false positive rate as a single Bloom filter of length `mBF` with
`k* = optimalK mBF n`. -/
theorem vsbbf_fpRateExp_eq_bf_fpRateExp {J : ℕ} {ms : Fin J → ℝ} {n : ℝ}
    (hms : ∀ j, 0 < ms j) (hn : 0 < n) (hsum_pos : 0 < ∑ j, ms j) :
    ∏ j : Fin J, fpRateExp (ms j) n (optimalK (ms j) n) =
      fpRateExp (∑ j, ms j) n (optimalK (∑ j, ms j) n) := by
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hlhs :
      ∏ j : Fin J, fpRateExp (ms j) n (optimalK (ms j) n) =
      ∏ j : Fin J, (1 / 2 : ℝ) ^ optimalK (ms j) n := by
    refine Finset.prod_congr rfl ?_
    intro j _
    exact fpRateExp_optimalK (hms j) hn
  rw [hlhs, fpRateExp_optimalK hsum_pos hn, ← Real.rpow_sum_of_pos hhalf_pos]
  congr 1
  exact sum_optimalK_eq Finset.univ ms n

/-- Corollary 1 specialized directly to the binary block decomposition `binaryBlocks m` of any
positive filter length `m > 0`. -/
theorem vsbbf_binaryBlocks_fpRateExp_eq {m : ℕ} (hm : 0 < m) {n : ℝ} (hn : 0 < n) :
    vsbbfFpRateExp (binaryBlocks m) n (fun j ↦ optimalK ((binaryBlocks m).get j : ℝ) n) =
      fpRateExp (m : ℝ) n (optimalK (m : ℝ) n) := by
  unfold vsbbfFpRateExp
  have hsum : (∑ j : Fin (binaryBlocks m).length, ((binaryBlocks m).get j : ℝ)) = (m : ℝ) := by
    have hnat : (∑ j : Fin (binaryBlocks m).length, (binaryBlocks m).get j) = m := by
      rw [← List.sum_ofFn, List.ofFn_get, binaryBlocks_sum]
    exact_mod_cast hnat
  have hpos : ∀ j : Fin (binaryBlocks m).length, (0 : ℝ) < ((binaryBlocks m).get j : ℝ) := by
    intro j
    exact Nat.cast_pos.mpr (binaryBlocks_pos m _ (List.get_mem _ _))
  have hres := vsbbf_fpRateExp_eq_bf_fpRateExp hpos hn (by rw [hsum]; exact Nat.cast_pos.mpr hm)
  simpa only [hsum] using hres

/-! ### Corollary 2: Zero storage overhead for block sizes and hash counts -/

/-- The deterministic VSBBF block parameter schedule `((m_j, k_j*))` computed solely from total
filter length `m` and element count `n` (Corollary 2). -/
@[expose] noncomputable def vsbbfSchedule (m : ℕ) (n : ℝ) : List (ℕ × ℝ) :=
  (binaryBlocks m).map (fun mj ↦ (mj, optimalK (mj : ℝ) n))

/-- Corollary 2: the block sizes `m_j` and optimal hash counts `k_j* = (m_j / n) ln 2` are
uniquely and deterministically recovered from `(m, n)` alone with zero additional metadata:
any strictly decreasing power-of-two block list `bs` summing to `m`, paired with its optimal hash
counts, coincides identically with `vsbbfSchedule m n`, whose lengths sum to `m` and whose hash
counts sum to `optimalK m n`. -/
theorem vsbbf_zero_storage_overhead (m : ℕ) (n : ℝ) :
    ((vsbbfSchedule m n).map Prod.fst).sum = m ∧
    ((vsbbfSchedule m n).map Prod.snd).sum = optimalK (m : ℝ) n ∧
    ∀ bs : List ℕ, (∀ b ∈ bs, ∃ c : ℕ, b = 2 ^ c) → List.Pairwise (· > ·) bs → bs.sum = m →
      bs.map (fun (mj : ℕ) ↦ (mj, optimalK (mj : ℝ) n)) = vsbbfSchedule m n := by
  refine ⟨?_, ?_, ?_⟩
  · unfold vsbbfSchedule
    rw [List.map_map]
    simpa [Function.comp_def] using binaryBlocks_sum m
  · unfold vsbbfSchedule
    rw [List.map_map]
    have hmap :
        ∀ l : List ℕ,
          (l.map (Prod.snd ∘ fun (mj : ℕ) ↦ (mj, optimalK (mj : ℝ) n))).sum =
            optimalK (l.sum : ℝ) n := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, Function.comp_apply, List.sum_cons, Nat.cast_add] at ih ⊢
        rw [ih, optimalK_add]
    rw [hmap (binaryBlocks m), binaryBlocks_sum m]
  · intro bs hpow hgt hsum
    have hbs : bs = binaryBlocks m := by
      rw [← hsum]
      exact (binaryBlocks_unique hpow hgt).symm
    rw [hbs]
    rfl

/-! ### Conjecture 1 (Processing Time) & Block-Subset Compression (Section 4) -/

/-- Conjecture 1: for a given insertion/query processing-time model `(tBF, tBlock)`, the VSBBF
requires at most the processing time of a standard Bloom filter of the same variably-sized
length `m` (`m ≠ 2 ^ c`). -/
def ProcessingTimeConjecture (tBF tBlock : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, IsVariableSized m → tBlock m ≤ tBF m

/-- The number of blocks `J = hammingWeight m` equals the Hamming weight `(Nat.digits 2 m).sum`
of the binary representation `(m_BF)_2` (Section 4, discussion after Conjecture 1). -/
theorem hammingWeight_eq_sum_digits (m : ℕ) :
    hammingWeight m = (Nat.digits 2 m).sum := by
  unfold hammingWeight binaryExponents
  rw [List.length_reverse]
  induction m using Nat.binaryRec with
  | zero => simp [Nat.bitIndices_zero]
  | bit b n ih =>
    cases b with
    | false =>
      by_cases hn : n = 0
      · subst hn
        simp [Nat.bitIndices_zero]
      · rw [Nat.bitIndices_bit_false, List.length_map, ih]
        have hbit : Nat.bit false n = 2 * n := by simp [Nat.bit]
        conv_rhs => rw [hbit, Nat.digits_def' (by norm_num) (by omega)]
        have hmod : 2 * n % 2 = 0 := by omega
        have hdiv : 2 * n / 2 = n := by omega
        rw [hmod, hdiv, List.sum_cons, Nat.zero_add]
    | true =>
      rw [Nat.bitIndices_bit_true, List.length_cons, List.length_map, ih]
      have hbit : Nat.bit true n = 2 * n + 1 := by simp [Nat.bit]
      conv_rhs => rw [hbit, Nat.digits_def' (by norm_num) (by omega)]
      have hmod : (2 * n + 1) % 2 = 1 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      rw [hmod, hdiv, List.sum_cons, Nat.add_comm]

/-- Sufficient cost-model criterion for Conjecture 1 (Section 4): if one general modulo operation
costs `tMod` and one power-of-two bitmask AND costs `tAnd`, then
(1) under per-hash summing (`∑ j, k_j = k`), `tAnd ≤ tMod` implies `tBlock ≤ tBF`; and
(2) under the paper's stronger per-block threshold `J * tAnd ≤ tMod` (with `J = hammingWeight m`),
even charging `J` bitmask operations per hash yields `k * (J * tAnd) ≤ k * tMod`. -/
theorem vsbbf_processing_time_le_of_cost_bound {m : ℕ} {k tMod tAnd : ℝ}
    (hk : 0 ≤ k) (htAnd : 0 ≤ tAnd) (hm : IsVariableSized m)
    (hcost : (hammingWeight m : ℝ) * tAnd ≤ tMod) :
    k * tAnd ≤ k * tMod ∧ k * ((hammingWeight m : ℝ) * tAnd) ≤ k * tMod := by
  have hJ : (2 : ℝ) ≤ (hammingWeight m : ℝ) := by
    exact_mod_cast (isVariableSized_iff_two_le_hammingWeight m).mp hm
  have ht_le : tAnd ≤ tMod := by nlinarith
  exact ⟨mul_le_mul_of_nonneg_left ht_le hk, mul_le_mul_of_nonneg_left hcost hk⟩

/-- Querying a compressed subfilter that retains only the subset `SBlocks` of blocks of a VSBBF
(Section 4, block-subset compression). -/
noncomputable def VSBBF.querySubblocks {α : Type*} {m : ℕ}
    {ks : Fin (binaryBlocks m).length → ℝ} (v : VSBBF α m ks)
    (SBlocks : Finset (Fin (binaryBlocks m).length)) (bits : Fin m → Bool) (x : α) : Bool :=
  decide (∀ j ∈ SBlocks, (v.blockFilter j).query (VSBBF.blockSlice bits j) x = true)

/-- Compressing a VSBBF to any subset of blocks `SBlocks` preserves zero false negatives. -/
theorem vsbbf_subblocks_no_false_negatives {α : Type*} {m : ℕ}
    {ks : Fin (binaryBlocks m).length → ℝ} (v : VSBBF α m ks)
    (SBlocks : Finset (Fin (binaryBlocks m).length)) (S : Finset α) {x : α} (hx : x ∈ S) :
    v.querySubblocks SBlocks (v.insertSet S) x = true := by
  unfold VSBBF.querySubblocks
  rw [decide_eq_true_iff]
  intro j _
  rw [vsbbf_blockSlice_insertSet]
  exact rbf_no_false_negatives (v.blockFilter j) S hx

/-- Any block subset `SBlocks` yields a valid compression ratio `(∑ j ∈ SBlocks, m_j) / m ∈ [0, 1]`
(Section 4, end of section). -/
theorem vsbbf_compression_ratio_bounds {m : ℕ} (hm : 0 < m)
    (SBlocks : Finset (Fin (binaryBlocks m).length)) :
    let ratio : ℝ := (∑ j ∈ SBlocks, ((binaryBlocks m).get j : ℝ)) / (m : ℝ)
    0 ≤ ratio ∧ ratio ≤ 1 := by
  intro ratio
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_le : (∑ j ∈ SBlocks, (binaryBlocks m).get j) ≤ m := by
    calc
      ∑ j ∈ SBlocks, (binaryBlocks m).get j
          ≤ ∑ j : Fin (binaryBlocks m).length, (binaryBlocks m).get j :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ = (binaryBlocks m).sum := by rw [← List.sum_ofFn, List.ofFn_get]
      _ = m := binaryBlocks_sum m
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hmR]
  exact_mod_cast hsum_le

end Papers.arxiv_2502_02193
