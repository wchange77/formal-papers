# Better Bitmap Performance with Roaring Bitmaps (`arXiv:1402.6407v1`)

Lean 4 (`v4.36.0`) formalization of the data structures, analytical space bounds, and bitmap algorithms from Samy Chambi, Daniel Lemire, Owen Kaser, and Robert Godin, *"Better bitmap performance with Roaring bitmaps"* (`arXiv:1402.6407v1`, DOI `10.1002/spe.2325`).

All definitions and theorems live in `namespace Papers.arxiv_1402_6407`, re-exported by `Papers/arxiv_1402_6407.lean`, and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Better bitmap performance with Roaring bitmaps*
- **Author(s)**: Samy Chambi, Daniel Lemire, Owen Kaser, Robert Godin
- **Copyright**: Copyright © 2014 Samy Chambi, Daniel Lemire, Owen Kaser, Robert Godin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1402.6407v1 (`arXiv:1402.6407v1`); DOI: https://doi.org/10.1002/spe.2325
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Carriers

- **Formalized scope (Sections 1–4):** Every data structure, container invariant, analytical storage bound, Figure 1 construction, access/order-statistic operation, and numbered algorithm (Algorithms 1–4, galloping intersection, two-level logical `OR`/`AND`, and in-place variants) in `main.tex` is formalized with full machine-checked proofs.
- **Outside formal proof scope (Section 5):** Section 5 (*Experimental evaluation*, `main.tex:494–662`, Figure 2, Tables 1–2) reports empirical JVM benchmark timings on synthetic and real datasets rather than mathematical theorems; those empirical measurements are not formalized.
- **Canonical upstream carriers reused:** `Cslib.BitString`, `Cslib.BitString.equivBitVec`, `Cslib.BitString.blocksEquiv`, `Cslib.BitString.weight`, `Cslib.BitString.positions`, `Cslib.DataStructure.FenwickTree.lowbit`, `BitVec`, `Fin`, `Finset`, and `Mathlib`'s `Nat.bitIndices`.

## Modules

| Module | Contents |
| --- | --- |
| `Papers.arxiv_1402_6407` | Root umbrella re-exporting all submodules |
| `Papers.arxiv_1402_6407.Defs` | 32-bit/16-bit chunk split, `bitCount`, `ArrayContainer`, `BitmapContainer`, `Container`, `RoaringBitmap`, cardinality & space bounds |
| `Papers.arxiv_1402_6407.BitExtract` | Two's-complement bit-twiddling identities, Algorithm 2 (`algo:extract`), and container conversions (`bitmapToArray`, `arrayToBitmap`) |
| `Papers.arxiv_1402_6407.BinarySearch` | Generic sorted-array `lowerBound`, `binarySearch`, `upsertSorted`, `eraseSorted`, and logarithmic comparison bound `≤ ⌈log₂ (n + 1)⌉` |
| `Papers.arxiv_1402_6407.Access` | `contains`, `insert`, `remove` (with 4096-threshold conversions & empty-container pruning), word-accelerated `rank`, and `select` |
| `Papers.arxiv_1402_6407.ContainerOps` | Algorithm 1 (`algo:bitmapor`), Algorithm 3 (`algo:bitmapand`), bitmap-array ops, sorted merge, galloping search/intersection (64× dispatch), unified container `OR`/`AND` |
| `Papers.arxiv_1402_6407.LogicalOps` | First-level two-pointer `roaringOr` and `roaringAnd` (`≤ n₁ + n₂` steps), plus in-place container update equivalence |
| `Papers.arxiv_1402_6407.HorizontalOr` | Algorithm 4 (`algo:horizontalor`) multi-way union via key-ordered binary min-heap, descending-cardinality sort, and lazy bitmap accumulation |
| `Papers.arxiv_1402_6407.FormatsComparison` | Bit-exact `w`-bit WAH and Concise encodings, tight lower/upper storage bounds on `{0, 2(w - 1), ...}`, and the `w = 32` comparison |
| `Papers.arxiv_1402_6407.Examples` | Figure 1 (`fig:roaringcontainer`) verification, Section 2 density-ratio clarification, and joint non-vacuity witnesses |

## Source-to-Lean Correspondence

All Lean identifiers below live in `namespace Papers.arxiv_1402_6407`.

| Source Item (`main.tex`) | Lean Declaration(s) | Summary |
| --- | --- | --- |
| §1 WAH format & sparse bound (`L145–149, 154`) | `WAHWord`, `WAHWord.ofBitVec_toBitVec`, `WAHBitmap.lowerBound_sparseProgression`, `WAHBitmap.sparseEncoding_storageBits`, `WAHBitmap.sparseEncoding_decodeSet` | Bit-exact `w`-bit WAH words; tight `(2k - 1)w`-bit bound (`64k - 32` at `w = 32`) on `{0, 2(w - 1), ..., 2(k - 1)(w - 1)}` |
| §1 Concise format & sparse bound (`L149–154`) | `ConciseWord`, `ConciseWord.ofBitVec_toBitVec`, `ConciseBitmap.lowerBound_sparseProgression`, `ConciseBitmap.sparseEncoding_storageBits`, `ConciseBitmap.sparseEncoding_decodeSet` | Bit-exact `w`-bit Concise words with `⌈log₂ w⌉` position bits; tight `kw`-bit bound (`32k` at `w = 32`) |
| §1 WAH vs Concise vs Roaring (`L153–154, 164`) | `roaringSparse62`, `wah_concise_roaring_comparison_32` | At `w = 32` on `{0, 62, ..., 62(k - 1)}`: WAH `64k - 32`, Concise `32k`, Roaring `16k` payload bits (half of Concise) |
| §2 Two-level Roaring layout (`L185–196`) | `high16`, `low16`, `pack32`, `splitPackEquiv`, `ArrayContainer`, `BitmapContainer`, `Container`, `RoaringBitmap`, `BitmapContainer.toBitString` | 16-bit chunk keys & offsets, sorted array containers (`≤ 4096`), 1024×64-bit bitmap containers (`> 4096`), bridge to `Cslib.BitString` |
| §2 Threshold optimality & space bounds (`L189–196`) | `Container.threshold_4096_optimal`, `Container.payloadBits_eq_min`, `Container.payloadBits_le_sixteen_mul_card`, `Container.payloadBits_le_eight_KiB`, `RoaringBitmap.payloadBits_le_sixteen_mul_card`, `RoaringBitmap.entries_size_le_ceil_div_chunk`, `RoaringBitmap.entries_size_le_16_of_lt_million` | `4096` minimizes `min (16k) (2^16)`; `≤ 16` bits/int (`< 16` for bitmaps); `≤ 8 KiB`/container; `≤ ⌈n / 2^16⌉` containers (`≤ 16` for `n = 10^6`) |
| §2 Figure 1 (`fig:roaringcontainer`, `L198–294`) | `figure1Roaring`, `figure1Roaring_wellFormed`, `figure1Roaring_card`, `figure1Roaring_mem_iff`, `figure1Roaring_payloadBits` | 3 containers (1000 multiples of 62, `[2^16, 2^16 + 100)`, even integers in `[2·2^16, 3·2^16)`), total card `33868`, `83136` payload bits |
| §2 Cached cardinality, rank & select (`L297`) | `RoaringBitmap.card_eq_card_toFinset`, `RoaringBitmap.rank`, `RoaringBitmap.rank_eq_card_filter`, `RoaringBitmap.select`, `RoaringBitmap.select_eq_sort_getElem?` | Exact cardinality via container-counter sum; word-masked popcount `rank` and order-statistic `select` |
| §3 Access & conversions (`L307–316`) | `lowerBound`, `lowerBoundSteps_le_clog`, `binarySearch`, `RoaringBitmap.contains_iff_mem`, `RoaringBitmap.insert_wellFormed`, `RoaringBitmap.toFinset_insert`, `RoaringBitmap.remove_wellFormed`, `RoaringBitmap.toFinset_remove`, `bitmapToArray`, `arrayToBitmap` | `≤ ⌈log₂ (n + 1)⌉` binary search comparisons; membership, insertion, deletion with automatic 4096-threshold conversions and empty-container removal |
| §4 Algorithm 1 (`algo:bitmapor`, `L330–345`) | `bitmapOr`, `bitmapOr_toFinset`, `bitmapOr_cardConsistent`, `bitmapOr_card`, `bitmapOr_wellFormed` | Bitwise OR over 1024 64-bit words with accumulated `bitCount` cardinality |
| §4 Algorithm 2 (`algo:extract`, `L368–387`) | `and_neg_eq_one_shiftLeft`, `toNat_and_neg_eq_lowbit`, `bitCount_and_neg_sub_one`, `and_sub_one_eq_xor_lowbit`, `extractSetBits`, `extractSetBits_eq_bitIndices`, `extractSetBits_eq_positions`, `extractSetBitsSteps_eq_bitCount` | Exact low-bit isolation `w &&& (-w)`, popcount-based index extraction, bit clearing `w &&& (w - 1)`, exact step count `= bitCount w`, bridge to `Cslib.BitString.positions` and `Cslib.DataStructure.FenwickTree.lowbit` |
| §4 Algorithm 3 (`algo:bitmapand`, `L390–415`) | `rawBitmapAnd`, `bitmapAnd`, `bitmapAnd_toFinset`, `bitmapAnd_card`, `bitmapAnd_isBitmap_iff`, `bitmapAnd_wellFormed`, `bitmapAnd_of_card_gt` | Two-pass bitmap intersection choosing bitmap container (`> 4096`) or Algorithm 2 array conversion (`≤ 4096`) |
| §4 Bitmap-Array & Array-Array ops (`L418–428`) | `bitmapArrayAnd`, `bitmapArrayOr`, `arrayArrayOr`, `gallopAdvance`, `gallopAdvanceSteps_le`, `gallopingAnd`, `gallopingAnd_sorted`, `gallopingAnd_toFinset`, `arrayArrayAnd`, `containerOr`, `containerAnd` | Bitmap-array ops, linear merge, galloping search (`≤ 2⌊log₂(Δ + 2)⌋ + 5` comparisons) with 64× dispatch, unified container ops |
| §4 First-level `OR`/`AND` & in-place ops (`L321–324, 434–441`) | `roaringOr`, `roaringOr_wellFormed`, `toFinset_roaringOr`, `roaringOrSteps_le`, `roaringAnd`, `roaringAnd_wellFormed`, `toFinset_roaringAnd`, `roaringAndSteps_le`, `bitmapOrInPlace_eq_bitmapOr`, `bitmapAndInPlace_eq_bitmapAnd_of_gt`, `bitmapArrayOrInPlace_eq_bitmapArrayOr` | Linear-step (`≤ n₁ + n₂`) two-pointer first-level merge and exact equivalence of in-place container updates |
| §4 Algorithm 4 (`algo:horizontalor`, `L449–489`) | `ContainerHeap`, `sortDescCard`, `descending_card_array_invariant`, `LazyContainer`, `horizontalOr`, `horizontalOr_wellFormed`, `mem_horizontalOr_iff`, `toFinset_horizontalOr` | Min-heap multi-way union with descending-cardinality sort, lazy bitmap OR accumulation, and single final cardinality pass |
| Non-vacuity witness suite | `nonvacuity_headline_witness` | Unconditional non-degenerate joint witness exercising all headline structures and operations on multi-container mixed bitmaps |

## Formalization Notes

- **Section 2 density-ratio wording (`main.tex:299`, `arXiv:1402.6407v1`):** In Section 2, the source prose writes *"we assume that the density typically exceeds 0.1% or that $n/|S| > 0.001$"*. The fraction $n/|S|$ is the inverse of the density $|S|/n$: for every positive universe size $n$ and every non-empty subset $S \subseteq \mathrm{Fin}\, n$, we have $|S| \le n$ and therefore $n/|S| \ge 1 > 0.001$ unconditionally (proved in `Papers.arxiv_1402_6407.inverse_density_trivially_gt_one_thousandth`, with an explicit witness at $n = 1{,}000{,}000$, $|S| = 1$ in `Papers.arxiv_1402_6407.density_ratio_inversion_witness`). The intended density threshold exceeding $0.1\%$ is $|S|/n > 0.001$ (equivalently $n < 1000\,|S|$), characterized in `Papers.arxiv_1402_6407.density_gt_one_thousandth_iff`. Because this is an informal modeling assumption in Section 2 rather than a hypothesis of any algorithm or space-bound theorem, no downstream result is affected.
