# PtrHash: Minimal Perfect Hashing at RAM Throughput

Lean 4 formalization of the mathematical definitions, data structures, invariants, and theorems
from Ragnar Groot Koerkamp, *PtrHash: Minimal Perfect Hashing at RAM Throughput*
(`arXiv:2502.15539`, SEA 2025), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *PtrHash: Minimal Perfect Hashing at RAM Throughput*
- **Author(s)**: Ragnar Groot Koerkamp
- **Copyright**: \Copyright{Ragnar Groot Koerkamp} (Copyright © 2025 Ragnar Groot Koerkamp)
- **Source**: https://arxiv.org/abs/2502.15539 (`arXiv:2502.15539`); DOI: https://doi.org/10.4230/LIPIcs.SEA.2025.21
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, algebraic identities, analytic properties,
data-structure specifications, and algorithmic correctness/termination guarantees appearing in
Sections 1–3 and Appendices A–B of `main.tex` (`arXiv:2502.15539`).
Section 4 and Appendix A/B hardware timing benchmarks (Tables 1–2, Figures 4–7) are empirical
measurements outside the scope of formal mathematical proof, and Section 5 explicitly notes that
a theoretical construction-time / eviction-count analysis of Hash-Evict remains open future work.

## Upstream Libraries Reused

- **`Mathlib`**: `Finset`, `Finset.orderEmbOfFin`, `BitVec`, `ZMod`, `Real.log`, `Real.logb`,
  `Real.exp`, `HasDerivAt`, `strictMonoOn_of_deriv_pos`, `monotoneOn_of_deriv_nonneg`,
  `HasDerivAt.of_local_left_inverse`, `Nat.clog`, `Equiv.Perm`.
- **`CslibFrontier`**: `Cslib.DataStructure.Dictionary.KickTree.FourRussians.{popcount, select1}`
  (`CslibFrontier.DataStructure.Dictionary.KickTree.Metadata`) and
  `Cslib.BitString.{positions, equivFin, equivBitVec}`
  (`CslibFrontier.Foundations.Data.BitString.{Binary, BitVec, Positions}`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2502_15539.Defs` | PHF/MPHF definitions, bijection counting & `log₂(n^n / n!)` sandwich, fast-range `mulHi`/`mulLo` & equal partitioning, FxHash odd-constant bijectivity, power-of-two reduction, parameter formulas & Vigna `α = 0.99` reduction |
| `Papers.arxiv_2502_15539.BucketFunctions` | All seven §3.3 bucket assignment functions (`γ₁`, `γ_skew`, `γ_p`, `γ_{p,ε}`, `γ₂`, `(x² + x³)/2`, `γ₃`), Taylor derivations, derivatives, slope bounds, strict monotonicity, ordering hierarchy, 64-bit fixed-point evaluation, inverse-derivative density |
| `Papers.arxiv_2502_15539.CacheLineEF` | 64-byte CacheLineEF chunk & multi-chunk array, Eq. `(5)` decomposition, unary bit distinctness & popcount `44`, 64-bit `popcount`-split `select1` equivalence, exact `21_504` span bound & `21_505` sharpness counterexample, lossless round-trip theorems |
| `Papers.arxiv_2502_15539.Remapping` | Global overflow/gap cardinality equality, predecessor-filled monotone remap array, part isolation, per-part pilot independence, oversubscription impossibility, end-to-end PtrHash + CacheLineEF MPHF theorem |
| `Papers.arxiv_2502_15539.Construction` | Hash-Evict part state, quadratic `s²` collision weight, invariant preservation, total soundness & exact `B + evictBudget` termination bound, Appendix B sharding partition/alignment/invariance & `⌈s / D⌉`-pass hybrid coverage, Appendix A two-pass batched query equivalence |
| `Papers.arxiv_2502_15539.Witnesses` | Unconditional non-degenerate concrete witnesses for end-to-end PtrHash + CacheLineEF, a full 44-element CacheLineEF chunk, and Hash-Evict eviction & part construction |
| `Papers.arxiv_2502_15539` | Public umbrella re-exporting all six submodules |

## Main Results

| Source reference (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2502_15539.*`) |
| :--- | :--- |
| §1 PHF & MPHF characterization (`L163–167`) | `IsPHF`, `IsMPHF`, `card_le_of_isPHF`, `isMPHF_iff_isPHF`, `isMPHF_equivFin` |
| §2 Random-function MPHF probability & `n log₂ e` (`L255–263`) | `card_bijective_fin_eq_factorial`, `factorial_le_exp_mul_pow_div_exp`, `logb_pow_div_factorial_le`, `logb_pow_div_factorial_ge` |
| §3.1 Fast-range part/bucket partition (`Eq. (1)`, `L345–364`) | `mulHi`, `mulLo`, `card_mulHi_fiber_bounds`, `mulHi_add_relPos`, `partFn_lt`, `bucketFn_lt`, `globalBucket_lt` |
| §3.1 FxHash odd-constant invertibility (`Eq. (3)`, `L395–408`) | `odd_iff_coprime_two_pow`, `fxHash_bijective_of_odd`, `pilotHash_injective_of_odd` |
| §3.1 Power-of-two slot reduction (`L421–435`) | `reducePow2_lt`, `reducePow2_eq_and_mask`, `pow2_roundup_empty_frac_lt_half` |
| §3.1 Parameter formulas & Vigna reduction (`Eq. (4)`, `L463–486`) | `totalSlots_ge_div_alpha`, `totalSlots_ge_keys`, `vigna_alpha99_equiv` |
| §3.2 Hash-Evict construction (`L497–541, 767`) | `PartState.valid_empty`, `PartState.valid_evictAndPlace`, `PartState.card_placed_evictAndPlace`, `collisionWeight_eq_zero_iff`, `hashEvict_sound`, `hashEvictLoop_fuel_independent`, `isPHF_of_per_part_hashEvict` |
| §3.3 Bucket assignment functions (`Fig. 2`, `L542–599`) | `gammaQuad_eq_taylor1`, `gammaPureCubic_eq_taylor2`, `gammaCubic_eq_eps_taylor2`, `hasDerivAt_gammaOptimal_zero`, `deriv_gammaOptimalEps_ge`, `deriv_gammaCubic_ge`, `strictMonoOn_gammaOptimalEps`, `gammaOptimal_le_gammaPureCubic_le_gammaQuad_le_gammaLinear`, `gammaOptimalEps_le_gammaCubic`, `hi64_self_eq_floor_gammaQuad`, `hi64_self_approx_gammaQuad`, `hasDerivAt_inv_bucketFn` |
| §3.4 Global remapping & PtrHash MPHF (`Eq. (2)`, `L373–388, 600–619`) | `card_overflowSlots_eq_card_gapSlots`, `monotone_remapArray`, `remapArray_at_overflow`, `isMPHF_remapQuery`, `PtrHashParams.no_cross_part_collision`, `PtrHashParams.isPHF_slot_iff_per_part`, `PtrHashParams.not_isPHF_of_oversubscribed`, `PtrHash.isMPHF_buildWithCacheLineEF` |
| §3.4 CacheLineEF (`Eq. (5)`, `Fig. 3`, `L620–675`) | `clef_layout_bits`, `clef_bits_per_value`, `clef_decomp`, `strictMono_clefBitPos`, `clefBitPos_lt_128_of_span_le`, `clefBitPos_lt_128_of_avg_stride_le_500`, `exists_clefBitPos_overflow_21505`, `select1Split128_eq_select1`, `CacheLineEFChunk.popcount_encode_upper`, `CacheLineEFChunk.lookup_encode`, `CacheLineEF.lookup_encode` |
| App. A Batched queries (`L1106–1113`) | `batchQuery`, `batchQuery_eq_map` |
| App. B Sharding (`L1219–1250`) | `inShard_iff_hi64`, `shards_partition`, `part_in_shard_iff`, `sharding_pilot_independence`, `hybrid_sharding_passes` |
| Non-degenerate witnesses | `witness_ptrHash_mphf`, `witness_cacheLineEF_full_chunk`, `witness_hashEvict_eviction` |

## Formalization Notes

- **Global vs. per-part bucket indexing (`main.tex:323–329, 362, 370–375`)**: In `main.tex:362`,
  `bucket(k_i)` is defined as a per-part bucket index in `[B]`, while lines 370–371 define `P · B`
  pilots `{p_0, …, p_{P·B - 1}}` and Figure 1 (`main.tex:323–329`) numbers buckets globally across
  parts (e.g., bucket `6` in part `1` when `B = 5`). In `Defs.lean` and `Remapping.lean`, we keep
  this explicit by distinguishing per-part `bucketFn` (`< B`) from `globalBucket = partFn * B +
  bucketFn` (`< P * B`).
- **Subscript typography in `γ_{p,ε}` (`main.tex:580`)**: Line 580 writes `\gamma_{p,\varepsilon(x)}`
  with `(x)` placed inside the subscript for the slope-regularized optimal bucket function
  `x + (1 - ε)(1 - x) ln(1 - x)`. This is formalized cleanly as `gammaOptimalEps ε x`.
- **Exact span guarantee vs. sharpness for `CacheLineEF` (`main.tex:625–626, 670–671`)**:
  Line 670 observes that a full 44-element chunk spans around `(128 - 44) · 2^8 = 21_504` (or
  average stride `500`). Our formalization establishes that `21_504` is the exact worst-case
  guaranteed value span (`clefBitPos_lt_128_of_span_le`), that average adjacent stride `≤ 500`
  strictly implies span `≤ 43 · 500 = 21_500 ≤ 21_504` (`clefBitPos_lt_128_of_avg_stride_le_500`),
  and that `21_504` is sharp: `exists_clefBitPos_overflow_21505` constructs a monotone 44-element
  chunk of span `21_505` (`v_0 = 255`, `v_{43} = 21_760`) whose final unary bit index is `128`,
  overflowing the 128-bit upper bitvector.
