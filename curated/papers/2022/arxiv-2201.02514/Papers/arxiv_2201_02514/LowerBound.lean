module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Kosolobov, "Efficiency of ANS Entropy Encoders", arXiv:2201.02514 (v4),
https://arxiv.org/abs/2201.02514. Original paper copyright (c) 2022 Dmitry Kosolobov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2201_02514.LowerBoundTable

/-!
# Tabled ANS Redundancy Lower Bound Example

This module formalizes Section 4.2 Figure 5 (`\label{fig:transits}`) and Theorem 3
(`\label{thm:lower-bound}`) of Dmitry Kosolobov's paper *"Efficiency of ANS Entropy Encoders"*
(`arXiv:2201.02514v4`), disproving Duda's `O(σ / n^2)` per-letter redundancy
conjecture by constructing for arbitrarily large `n = 2^r` (every even `r ≥ 2`) a sequence over
an alphabet of size `σ = (n - 1) / 3 + 1 > n / 3` on which the tabled ANS encoder using Duda's
precise initialization (or its simplified variant, Algorithm 1) incurs total redundancy strictly
exceeding `(σ - 1) / 4 + r - 2` bits.

Building on the Section 4.2 frequency distribution `lowerBoundFreq r`, Equation `(10)` evaluation,
three-segment range table `lowerBoundRange r`, and Duda initialization equivalence (`IsDudaPQRange`,
`IsSimpleDudaRange`, `IsPreciseDudaRange`, `simpleDudaRange`, `alg1Range`, `alg1Shuffle`) from
`Papers.arxiv_2201_02514.LowerBoundTable`, we formalize:
* the encoder state `ansState r w = ⌊w / 2^{⌊log₂ w⌋ - r}⌋ mod 2^r`, the partition of `[0..2^r)`
  into `inSegmentA` (`[0..2^{r-2})`), `inSegmentB` (`[2^{r-2}..2^{r-1})`), and `inSegmentC`
  (`[2^{r-1}..2^r)`), and the state transition theorems corresponding to Figure 5
  (`\label{fig:transits}`):
  - from Segment A (`100...`), a symbol `a < σ - 1` replaces `3` top bits (`x = 4`, `x mod 3 = 1`),
    increases `⌊log₂ w⌋` by `r - 2`, and transitions to `σ + a` in Segment ii (which lies in
    Segment C whenever `σ / 2 - 1 ≤ a < σ - 1`);
  - from Segment B (`101...`), a symbol `a < σ - 1` replaces `3` top bits (`x = 5`, `x mod 3 = 2`),
    increases `⌊log₂ w⌋` by `r - 2`, and transitions to `2σ - 1 + a` in Segment iii;
  - from Segment C (`11...`), a symbol `a < σ - 1` replaces `2` top bits (`x = 3`, `x mod 3 = 0`),
    increases `⌊log₂ w⌋` by `r - 1`, and transitions to `a` in Segment i (which lies in Segment A
    whenever `a < σ / 2`);
* the explicit alternating sequence `lowerBoundSeq r` of length `2^r` with empirical frequencies
  `seqFreq (lowerBoundSeq r) = lowerBoundFreq r` whose encoder states bounce between Segment A and
  Segment C before terminating with symbol `σ - 1`, producing final bit-length (both `log₂ w_n`
  and `⌈log₂ w_n⌉`) and redundancy strictly above `(σ - 1) / 4 + r - 2` under both
  `lowerBoundShuffle` and Algorithm 1 (`alg1Shuffle 0`) (Theorem 3, `\label{thm:lower-bound}`).

## Main declarations

* `Papers.arxiv_2201_02514.ansState`,
  `Papers.arxiv_2201_02514.inSegmentA`,
  `Papers.arxiv_2201_02514.inSegmentB`,
  `Papers.arxiv_2201_02514.inSegmentC`,
  `Papers.arxiv_2201_02514.lowerBoundShuffle`,
  `Papers.arxiv_2201_02514.tansPush_from_segmentA`,
  `Papers.arxiv_2201_02514.tansPush_from_segmentB`,
  `Papers.arxiv_2201_02514.tansPush_from_segmentC`
* `Papers.arxiv_2201_02514.lowerBoundSeq`,
  `Papers.arxiv_2201_02514.length_lowerBoundSeq`,
  `Papers.arxiv_2201_02514.seqFreq_lowerBoundSeq`,
  `Papers.arxiv_2201_02514.log_tansEncodeSeq_lowerBoundSeq`,
  `Papers.arxiv_2201_02514.tansEncodeSeq_alg1Shuffle_zero_lowerBoundSeq`
* `Papers.arxiv_2201_02514.lowerBound_tansEncodeSeq_logb_gt`,
  `Papers.arxiv_2201_02514.alg1_lowerBound_tansEncodeSeq_ceil_gt`,
  `Papers.arxiv_2201_02514.lowerBound_tansEncodeSeq_redundancy_gt`,
  `Papers.arxiv_2201_02514.isDudaPQRange_simple_lowerBoundSeq`,
  `Papers.arxiv_2201_02514.isDudaPQRange_precise_lowerBoundSeq`,
  `Papers.arxiv_2201_02514.exists_lowerBound_sequence`,
  `Papers.arxiv_2201_02514.exists_lowerBound_sequence_ge`

## Source correspondence

* Section 4.2, Figure 5 (`\label{fig:transits}`), segments A, B, C and state transitions:
  `Papers.arxiv_2201_02514.ansState`,
  `Papers.arxiv_2201_02514.inSegmentA`,
  `Papers.arxiv_2201_02514.inSegmentB`,
  `Papers.arxiv_2201_02514.inSegmentC`,
  `Papers.arxiv_2201_02514.tansPush_from_segmentA`,
  `Papers.arxiv_2201_02514.tansPush_from_segmentB`,
  `Papers.arxiv_2201_02514.tansPush_from_segmentC`
* Section 4.2, Theorem 3 (`\label{thm:lower-bound}`):
  `Papers.arxiv_2201_02514.lowerBoundSeq`,
  `Papers.arxiv_2201_02514.log_tansEncodeSeq_lowerBoundSeq`,
  `Papers.arxiv_2201_02514.tansEncodeSeq_alg1Shuffle_zero_lowerBoundSeq`,
  `Papers.arxiv_2201_02514.lowerBound_tansEncodeSeq_logb_gt`,
  `Papers.arxiv_2201_02514.alg1_lowerBound_tansEncodeSeq_ceil_gt`,
  `Papers.arxiv_2201_02514.lowerBound_tansEncodeSeq_redundancy_gt`,
  `Papers.arxiv_2201_02514.exists_lowerBound_sequence`,
  `Papers.arxiv_2201_02514.exists_lowerBound_sequence_ge`
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2201_02514

/-! ### Section 4.2 & Figure 5: Encoder State, Segments A/B/C, and Step Transitions -/

/-- The encoder state `⌊w / 2^{⌊log₂ w⌋ - r}⌋ mod 2^r` stored in the highest `r + 1` bits of `w`
minus the leading bit `2^r`. -/
@[expose] def ansState (r w : ℕ) : ℕ :=
  (w / 2 ^ (Nat.log 2 w - r)) % 2 ^ r

theorem ansState_def (r w : ℕ) :
    ansState r w = (w / 2 ^ (Nat.log 2 w - r)) % 2 ^ r :=
  rfl

/-- Every state `ansState r w` belongs to `[0..2^r)`. -/
theorem ansState_lt_two_pow (r w : ℕ) :
    ansState r w < 2 ^ r :=
  Nat.mod_lt _ (Nat.two_pow_pos r)

/-- At initial state `w₀ = 2^r`, `ansState r (2^r) = 0`. -/
@[simp, grind =]
theorem ansState_two_pow (r : ℕ) :
    ansState r (2 ^ r) = 0 := by
  unfold ansState
  rw [Nat.log_pow (by decide) r, Nat.sub_self, pow_zero, Nat.div_one, Nat.mod_self]

/-- Segment A of the state range `[0..2^r)`: `[0..2^{r-2})`, where the leading bits of `w` start
with `100...`. -/
def inSegmentA (r s : ℕ) : Prop :=
  s < 2 ^ (r - 2)

theorem inSegmentA_def (r s : ℕ) :
    inSegmentA r s ↔ s < 2 ^ (r - 2) :=
  Iff.rfl

/-- Segment B of the state range `[0..2^r)`: `[2^{r-2}..2^{r-1})`, where the leading bits of `w`
start with `101...`. -/
def inSegmentB (r s : ℕ) : Prop :=
  2 ^ (r - 2) ≤ s ∧ s < 2 ^ (r - 1)

theorem inSegmentB_def (r s : ℕ) :
    inSegmentB r s ↔ 2 ^ (r - 2) ≤ s ∧ s < 2 ^ (r - 1) :=
  Iff.rfl

/-- Segment C of the state range `[0..2^r)`: `[2^{r-1}..2^r)`, where the leading bits of `w`
start with `11...`. -/
def inSegmentC (r s : ℕ) : Prop :=
  2 ^ (r - 1) ≤ s ∧ s < 2 ^ r

theorem inSegmentC_def (r s : ℕ) :
    inSegmentC r s ↔ 2 ^ (r - 1) ≤ s ∧ s < 2 ^ r :=
  Iff.rfl

/-- The initial state `0 = ansState r (2^r)` belongs to Segment A. -/
theorem inSegmentA_zero (r : ℕ) :
    inSegmentA r 0 :=
  Nat.two_pow_pos (r - 2)

/-- For `2^r ≤ w`, the highest `r + 1` bits `w / 2^{⌊log₂ w⌋ - r}` equal `2^r + ansState r w`. -/
theorem div_two_pow_log_sub_eq_add_ansState {r w : ℕ} (hw : 2 ^ r ≤ w) :
    w / 2 ^ (Nat.log 2 w - r) = 2 ^ r + ansState r w := by
  have hw_pos : 0 < w := lt_of_lt_of_le (Nat.two_pow_pos r) hw
  have hlog : r ≤ Nat.log 2 w :=
    (Nat.le_log_iff_pow_le (by decide) hw_pos.ne').mpr hw
  set ℓ := Nat.log 2 w - r
  have h1 : 2 ^ r ≤ w / 2 ^ ℓ := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos ℓ), ← pow_add, Nat.add_sub_of_le hlog]
    exact Nat.pow_log_le_self 2 hw_pos.ne'
  have h2 : w / 2 ^ ℓ < 2 * 2 ^ r := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos ℓ), mul_assoc, ← pow_add,
      Nat.add_sub_of_le hlog, ← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) w
  unfold ansState
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- For `2 ≤ r` and `2^r ≤ w`, `topBits1 w 3 = 2 + ansState r w / 2^{r-1}`. -/
theorem topBits1_three_eq {r w : ℕ} (hr2 : 2 ≤ r) (hw : 2 ^ r ≤ w) :
    topBits1 w 3 = 2 + ansState r w / 2 ^ (r - 1) := by
  have hw_pos : 0 < w := lt_of_lt_of_le (Nat.two_pow_pos r) hw
  have hlog : r ≤ Nat.log 2 w :=
    (Nat.le_log_iff_pow_le (by decide) hw_pos.ne').mpr hw
  have hlog3 : Nat.log 2 3 = 1 := by decide
  rw [topBits1_def, hlog3,
    show Nat.log 2 w - 1 = (Nat.log 2 w - r) + (r - 1) by omega,
    pow_add, ← Nat.div_div_eq_div_mul, div_two_pow_log_sub_eq_add_ansState hw,
    show 2 ^ r + ansState r w = 2 * 2 ^ (r - 1) + ansState r w by
      rw [(two_pow_decomp_of_two_le hr2).1],
    mul_comm 2, Nat.mul_add_div (Nat.two_pow_pos (r - 1))]

/-- For `2 ≤ r` and `2^r ≤ w`, `topBits2 w 3 = 4 + ansState r w / 2^{r-2}`. -/
theorem topBits2_three_eq {r w : ℕ} (hr2 : 2 ≤ r) (hw : 2 ^ r ≤ w) :
    topBits2 w 3 = 4 + ansState r w / 2 ^ (r - 2) := by
  have hw_pos : 0 < w := lt_of_lt_of_le (Nat.two_pow_pos r) hw
  have hlog : r ≤ Nat.log 2 w :=
    (Nat.le_log_iff_pow_le (by decide) hw_pos.ne').mpr hw
  have hlog3 : Nat.log 2 3 = 1 := by decide
  have h2r : 2 ^ r = 4 * 2 ^ (r - 2) := by
    have h := two_pow_decomp_of_two_le hr2
    omega
  rw [topBits2_def, hlog3,
    show Nat.log 2 w - 1 - 1 = (Nat.log 2 w - r) + (r - 2) by omega,
    pow_add, ← Nat.div_div_eq_div_mul, div_two_pow_log_sub_eq_add_ansState hw,
    h2r, mul_comm 4, Nat.mul_add_div (Nat.two_pow_pos (r - 2))]

/-- When `ansState r w` is in Segment A (`s < 2^{r-2}`), `extractTopBits w 3 = 4` and
`bitShift w 3 = ⌊log₂ w⌋ - 2`. -/
theorem extractTopBits_and_bitShift_three_of_inSegmentA {r w : ℕ} (hr2 : 2 ≤ r)
    (hw : 2 ^ r ≤ w) (hA : inSegmentA r (ansState r w)) :
    extractTopBits w 3 = 4 ∧ bitShift w 3 = Nat.log 2 w - 2 := by
  unfold inSegmentA at hA
  have hlt1 : ansState r w < 2 ^ (r - 1) := by
    have h := (two_pow_decomp_of_two_le hr2).2.1
    omega
  have htop1 : topBits1 w 3 = 2 := by
    rw [topBits1_three_eq hr2 hw, Nat.div_eq_of_lt hlt1, add_zero]
  have htop2 : topBits2 w 3 = 4 := by
    rw [topBits2_three_eq hr2 hw, Nat.div_eq_of_lt hA, add_zero]
  have hext : extractTopBits w 3 = 4 := by
    rw [extractTopBits_def, htop1, htop2]
    decide
  refine ⟨hext, ?_⟩
  rw [bitShift_def, hext]
  rfl

/-- When `ansState r w` is in Segment B (`2^{r-2} ≤ s < 2^{r-1}`), `extractTopBits w 3 = 5` and
`bitShift w 3 = ⌊log₂ w⌋ - 2`. -/
theorem extractTopBits_and_bitShift_three_of_inSegmentB {r w : ℕ} (hr2 : 2 ≤ r)
    (hw : 2 ^ r ≤ w) (hB : inSegmentB r (ansState r w)) :
    extractTopBits w 3 = 5 ∧ bitShift w 3 = Nat.log 2 w - 2 := by
  rcases hB with ⟨hB1, hB2⟩
  have h2 := (two_pow_decomp_of_two_le hr2).2.1
  have hdiv2 : ansState r w / 2 ^ (r - 2) = 1 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (r - 2))).mpr (by omega))
    · exact Nat.div_pos hB1 (Nat.two_pow_pos (r - 2))
  have htop1 : topBits1 w 3 = 2 := by
    rw [topBits1_three_eq hr2 hw, Nat.div_eq_of_lt hB2, add_zero]
  have htop2 : topBits2 w 3 = 5 := by
    rw [topBits2_three_eq hr2 hw, hdiv2]
  have hext : extractTopBits w 3 = 5 := by
    rw [extractTopBits_def, htop1, htop2]
    decide
  refine ⟨hext, ?_⟩
  rw [bitShift_def, hext]
  rfl

/-- When `ansState r w` is in Segment C (`2^{r-1} ≤ s < 2^r`), `extractTopBits w 3 = 3` and
`bitShift w 3 = ⌊log₂ w⌋ - 1`. -/
theorem extractTopBits_and_bitShift_three_of_inSegmentC {r w : ℕ} (hr2 : 2 ≤ r)
    (hw : 2 ^ r ≤ w) (hC : inSegmentC r (ansState r w)) :
    extractTopBits w 3 = 3 ∧ bitShift w 3 = Nat.log 2 w - 1 := by
  rcases hC with ⟨hC1, hC2⟩
  have h1 := (two_pow_decomp_of_two_le hr2).1
  have hdiv1 : ansState r w / 2 ^ (r - 1) = 1 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (r - 1))).mpr (by omega))
    · exact Nat.div_pos hC1 (Nat.two_pow_pos (r - 1))
  have htop1 : topBits1 w 3 = 3 := by
    rw [topBits1_three_eq hr2 hw, hdiv1]
  have hext : extractTopBits w 3 = 3 := by
    rw [extractTopBits_def, htop1]
    simp
  refine ⟨hext, ?_⟩
  rw [bitShift_def, hext]
  rfl

/-- For any `1 ≤ w`, `extractTopBits w 1 = 1` and `bitShift w 1 = ⌊log₂ w⌋`. -/
theorem extractTopBits_and_bitShift_one {w : ℕ} (hw : 1 ≤ w) :
    extractTopBits w 1 = 1 ∧ bitShift w 1 = Nat.log 2 w := by
  have h1 : 1 ≤ extractTopBits w 1 := le_extractTopBits Nat.one_pos hw
  have h2 : extractTopBits w 1 < 2 * 1 := extractTopBits_lt_two_mul Nat.one_pos hw
  have hext : extractTopBits w 1 = 1 := by omega
  refine ⟨hext, ?_⟩
  rw [bitShift_def, hext]
  simp

/-- After one `tansPush r f shuffle w a` step with a valid shuffle and `0 < f a`, the new state is
`ansState r (tansPush r f shuffle w a) = shuffle (c_a + (extractTopBits w (f a) mod f a))`. -/
theorem ansState_tansPush {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {shuffle : ℕ → ℕ}
    (hshuf : IsValidShuffle r f shuffle) (w : ℕ) {a : Fin σ}
    (hfa : 0 < f a) (hf : ∑ b : Fin σ, f b = 2 ^ r) :
    ansState r (tansPush r f shuffle w a) =
      shuffle (cumFreq f a + extractTopBits w (f a) % f a) := by
  unfold ansState
  rw [log_tansPush_eq hshuf w hfa hf, Nat.add_sub_cancel_left]
  set ℓ := bitShift w (f a)
  set x' := tansEncodeTop r f shuffle a (extractTopBits w (f a))
  have hdiv : tansPush r f shuffle w a / 2 ^ ℓ = x' := by
    rw [tansPush_def]
    change (x' * 2 ^ ℓ + w % 2 ^ ℓ) / 2 ^ ℓ = x'
    rw [mul_comm x', Nat.mul_add_div (Nat.two_pow_pos ℓ),
      Nat.div_eq_of_lt (Nat.mod_lt w (Nat.two_pow_pos ℓ)), add_zero]
  have hshuf_lt : shuffle (cumFreq f a + extractTopBits w (f a) % f a) < 2 ^ r :=
    ((isValidShuffle_def r f shuffle).mp hshuf).1 _ (cumFreq_add_mod_lt_two_pow hfa hf _)
  rw [hdiv]
  unfold x'
  rw [tansEncodeTop_def, Nat.add_mod_left, Nat.mod_eq_of_lt hshuf_lt]

/-- The canonical shuffle table `shuffleFromRange` for `lowerBoundFreq r` and `lowerBoundRange r`.
-/
noncomputable def lowerBoundShuffle (r : ℕ) (hr : Even r) : ℕ → ℕ :=
  shuffleFromRange r (lowerBoundFreq r) (sum_lowerBoundFreq hr) (lowerBoundRange r)

theorem lowerBoundShuffle_def (r : ℕ) (hr : Even r) :
    lowerBoundShuffle r hr =
      shuffleFromRange r (lowerBoundFreq r) (sum_lowerBoundFreq hr) (lowerBoundRange r) := by
  unfold lowerBoundShuffle; rfl

/-- For even `r`, `lowerBoundShuffle r hr` is a valid shuffle for `lowerBoundFreq r`. -/
theorem isValidShuffle_lowerBoundShuffle {r : ℕ} (hr : Even r) :
    IsValidShuffle r (lowerBoundFreq r) (lowerBoundShuffle r hr) :=
  isValidShuffle_shuffleFromRange (sum_lowerBoundFreq hr) (isValidRangeTable_lowerBoundRange hr)

private theorem tansPush_lowerBound_of_lt {r w x d : ℕ} (hr : Even r) (hd : d ≤ r)
    (hw : 2 ^ r ≤ w) {a : Fin (lowerBoundSigma r)} (ha : a.val < lowerBoundSigma r - 1)
    (hext : extractTopBits w 3 = x) (hshift : bitShift w 3 = Nat.log 2 w - d) :
    let w' := tansPush r (lowerBoundFreq r) (lowerBoundShuffle r hr) w a
    2 ^ r ≤ w' ∧
      Nat.log 2 w' = Nat.log 2 w + (r - d) ∧
      ansState r w' = nthOccurrence (lowerBoundRange r) a (x % 3) := by
  dsimp only
  have hshuf := isValidShuffle_lowerBoundShuffle hr
  have hf := sum_lowerBoundFreq hr
  have hfa : lowerBoundFreq r a = 3 := lowerBoundFreq_of_lt ha
  have hfa_pos : 0 < lowerBoundFreq r a := by rw [hfa]; decide
  have hw_pos : 0 < w := lt_of_lt_of_le (Nat.two_pow_pos r) hw
  have hlog : r ≤ Nat.log 2 w :=
    (Nat.le_log_iff_pow_le (by decide) hw_pos.ne').mpr hw
  have hlog_w' :
      Nat.log 2 (tansPush r (lowerBoundFreq r) (lowerBoundShuffle r hr) w a) =
        Nat.log 2 w + (r - d) := by
    rw [log_tansPush_eq hshuf w hfa_pos hf, hfa, hshift]
    omega
  have hstate_w' :
      ansState r (tansPush r (lowerBoundFreq r) (lowerBoundShuffle r hr) w a) =
        nthOccurrence (lowerBoundRange r) a (x % 3) := by
    rw [ansState_tansPush hshuf w hfa_pos hf, hfa, hext, lowerBoundShuffle_def]
    exact shuffleFromRange_cumFreq_add hf (lowerBoundRange r)
      (by rw [hfa]; exact Nat.mod_lt x (by decide))
  exact ⟨two_pow_le_tansPush r _ _ w a, hlog_w', hstate_w'⟩

/-- Segment A transition (Figure 5): from a state in Segment A, encoding a symbol `a` with
`a.val < σ - 1` increases `⌊log₂ w⌋` by `r - 2` and transitions to state `σ + a.val` in Segment ii
(which lies in Segment C whenever `σ / 2 - 1 ≤ a.val`). -/
theorem tansPush_from_segmentA {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) {w : ℕ}
    (hw : 2 ^ r ≤ w) (hA : inSegmentA r (ansState r w))
    {a : Fin (lowerBoundSigma r)} (ha : a.val < lowerBoundSigma r - 1) :
    let w' := tansPush r (lowerBoundFreq r) (lowerBoundShuffle r hr) w a
    2 ^ r ≤ w' ∧
      Nat.log 2 w' = Nat.log 2 w + (r - 2) ∧
      ansState r w' = lowerBoundSigma r + a.val ∧
      (lowerBoundSigma r / 2 - 1 ≤ a.val → inSegmentC r (ansState r w')) := by
  dsimp only
  rcases extractTopBits_and_bitShift_three_of_inSegmentA hr2 hw hA with ⟨hext, hshift⟩
  rcases tansPush_lowerBound_of_lt hr hr2 hw ha hext hshift with ⟨hw', hlog_w', hstate_w'⟩
  rw [show (4 : ℕ) % 3 = 1 from rfl, nthOccurrence_lowerBoundRange_one_of_lt ha] at hstate_w'
  refine ⟨hw', hlog_w', hstate_w', fun hright ↦ ?_⟩
  rw [hstate_w', inSegmentC_def]
  have hhalf := lowerBoundSigma_add_half_sub_one hr hr2
  have h3 := three_mul_lowerBoundSigma_sub_one_add_one hr
  have h2 := two_le_lowerBoundSigma hr hr2
  omega

/-- Segment B transition (Figure 5): from a state in Segment B, encoding a symbol `a` with
`a.val < σ - 1` increases `⌊log₂ w⌋` by `r - 2` and transitions to state `2σ - 1 + a.val` in
Segment iii. -/
theorem tansPush_from_segmentB {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) {w : ℕ}
    (hw : 2 ^ r ≤ w) (hB : inSegmentB r (ansState r w))
    {a : Fin (lowerBoundSigma r)} (ha : a.val < lowerBoundSigma r - 1) :
    let w' := tansPush r (lowerBoundFreq r) (lowerBoundShuffle r hr) w a
    2 ^ r ≤ w' ∧
      Nat.log 2 w' = Nat.log 2 w + (r - 2) ∧
      ansState r w' = 2 * lowerBoundSigma r - 1 + a.val := by
  dsimp only
  rcases extractTopBits_and_bitShift_three_of_inSegmentB hr2 hw hB with ⟨hext, hshift⟩
  rcases tansPush_lowerBound_of_lt hr hr2 hw ha hext hshift with ⟨hw', hlog_w', hstate_w'⟩
  rw [show (5 : ℕ) % 3 = 2 from rfl, nthOccurrence_lowerBoundRange_two_of_lt ha] at hstate_w'
  exact ⟨hw', hlog_w', hstate_w'⟩

/-- Segment C transition (Figure 5): from a state in Segment C, encoding a symbol `a` with
`a.val < σ - 1` increases `⌊log₂ w⌋` by `r - 1` and transitions to state `a.val` in Segment i
(which lies in Segment A whenever `a.val < σ / 2`). -/
theorem tansPush_from_segmentC {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) {w : ℕ}
    (hw : 2 ^ r ≤ w) (hC : inSegmentC r (ansState r w))
    {a : Fin (lowerBoundSigma r)} (ha : a.val < lowerBoundSigma r - 1) :
    let w' := tansPush r (lowerBoundFreq r) (lowerBoundShuffle r hr) w a
    2 ^ r ≤ w' ∧
      Nat.log 2 w' = Nat.log 2 w + (r - 1) ∧
      ansState r w' = a.val ∧
      (a.val < lowerBoundSigma r / 2 → inSegmentA r (ansState r w')) := by
  dsimp only
  rcases extractTopBits_and_bitShift_three_of_inSegmentC hr2 hw hC with ⟨hext, hshift⟩
  rcases tansPush_lowerBound_of_lt hr (by omega : 1 ≤ r) hw ha hext hshift with
    ⟨hw', hlog_w', hstate_w'⟩
  rw [show (3 : ℕ) % 3 = 0 from rfl, nthOccurrence_lowerBoundRange_zero_of_lt ha] at hstate_w'
  refine ⟨hw', hlog_w', hstate_w', fun hleft ↦ ?_⟩
  rw [hstate_w', inSegmentA_def]
  exact lt_of_lt_of_le hleft (lowerBoundSigma_div_two_le_two_pow_sub_two hr hr2)

/-- Last-symbol transition: encoding `lowerBoundLastSymbol r` (`σ - 1`, frequency `1`) from any
state `2^r ≤ w` increases `⌊log₂ w⌋` by `r` and transitions to state `σ - 1`. -/
theorem tansPush_lastSymbol {r : ℕ} (hr : Even r) {w : ℕ} (hw : 2 ^ r ≤ w) :
    let w' := tansPush r (lowerBoundFreq r) (lowerBoundShuffle r hr) w (lowerBoundLastSymbol r)
    2 ^ r ≤ w' ∧
      Nat.log 2 w' = Nat.log 2 w + r ∧
      ansState r w' = lowerBoundSigma r - 1 := by
  dsimp only
  have hshuf := isValidShuffle_lowerBoundShuffle hr
  have hf := sum_lowerBoundFreq hr
  set a := lowerBoundLastSymbol r
  have ha : a.val = lowerBoundSigma r - 1 := rfl
  have hfa : lowerBoundFreq r a = 1 := lowerBoundFreq_of_eq ha
  have hfa_pos : 0 < lowerBoundFreq r a := by rw [hfa]; decide
  have hw1 : 1 ≤ w := le_trans (Nat.two_pow_pos r) hw
  rcases extractTopBits_and_bitShift_one hw1 with ⟨hext, hshift⟩
  have hlog_w' :
      Nat.log 2 (tansPush r (lowerBoundFreq r) (lowerBoundShuffle r hr) w a) =
        Nat.log 2 w + r := by
    rw [log_tansPush_eq hshuf w hfa_pos hf, hfa, hshift, add_comm]
  have hstate_w' :
      ansState r (tansPush r (lowerBoundFreq r) (lowerBoundShuffle r hr) w a) =
        lowerBoundSigma r - 1 := by
    rw [ansState_tansPush hshuf w hfa_pos hf]
    have hmod : extractTopBits w (lowerBoundFreq r a) % lowerBoundFreq r a = 0 := by
      rw [hfa, Nat.mod_one]
    rw [hmod, lowerBoundShuffle_def,
      shuffleFromRange_cumFreq_add hf (lowerBoundRange r) (by rw [hfa]; decide),
      nthOccurrence_lowerBoundRange_zero_of_eq ha]
  exact ⟨two_pow_le_tansPush r _ _ w a, hlog_w', hstate_w'⟩

/-! ### Section 4.2: Explicit Alternating Sequence Construction and Theorem 3 -/

/-- A valid alternating pair `(a, b)` of symbols consists of an odd-step symbol `a` in the right
half `[σ/2 - 1..σ - 1)` and an even-step symbol `b` in the left half `[0..σ/2)`. -/
def isAlternatingPair (r : ℕ) (p : Fin (lowerBoundSigma r) × Fin (lowerBoundSigma r)) : Prop :=
  lowerBoundSigma r / 2 - 1 ≤ p.1.val ∧
    p.1.val < lowerBoundSigma r - 1 ∧
    p.2.val < lowerBoundSigma r / 2

theorem isAlternatingPair_def (r : ℕ)
    (p : Fin (lowerBoundSigma r) × Fin (lowerBoundSigma r)) :
    isAlternatingPair r p ↔
      lowerBoundSigma r / 2 - 1 ≤ p.1.val ∧
        p.1.val < lowerBoundSigma r - 1 ∧
        p.2.val < lowerBoundSigma r / 2 :=
  Iff.rfl

/-- Encoding any list of alternating pairs `(a, b)` flattened to `[a, b, ...]` starting from a
state `w` in Segment A returns to Segment A while increasing `⌊log₂ w⌋` by `2r - 3` per pair. -/
theorem tansEncodeSeq_flatMap_alternatingPairs {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r)
    (ps : List (Fin (lowerBoundSigma r) × Fin (lowerBoundSigma r)))
    (hps : ∀ p ∈ ps, isAlternatingPair r p) {w : ℕ} (hw : 2 ^ r ≤ w)
    (hA : inSegmentA r (ansState r w)) :
    let s := ps.flatMap (fun p ↦ [p.1, p.2])
    let w' := tansEncodeSeq r (lowerBoundFreq r) (lowerBoundShuffle r hr) w s
    2 ^ r ≤ w' ∧
      inSegmentA r (ansState r w') ∧
      Nat.log 2 w' = Nat.log 2 w + ps.length * (2 * r - 3) := by
  induction ps generalizing w with
  | nil =>
    dsimp only
    simp [hw, hA]
  | cons p ps ih =>
    dsimp only
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, tansEncodeSeq_cons,
      List.length_cons]
    rcases hps p List.mem_cons_self with ⟨hp1_ge, hp1_lt, hp2_lt⟩
    rcases tansPush_from_segmentA hr hr2 hw hA hp1_lt with ⟨hw1, hlog1, _, hC1⟩
    have hC := hC1 hp1_ge
    have hp2_lt_last : p.2.val < lowerBoundSigma r - 1 := by
      have h2 := two_le_lowerBoundSigma hr hr2
      omega
    rcases tansPush_from_segmentC hr hr2 hw1 hC hp2_lt_last with ⟨hw2, hlog2, _, hA2⟩
    have hA' := hA2 hp2_lt
    rcases ih (fun q hq ↦ hps q (List.mem_cons_of_mem p hq)) hw2 hA' with
      ⟨hw_final, hA_final, hlog_final⟩
    refine ⟨hw_final, hA_final, ?_⟩
    rw [hlog_final, hlog2, hlog1]
    have hmul : (ps.length + 1) * (2 * r - 3) = ps.length * (2 * r - 3) + (2 * r - 3) := by
      rw [add_mul, one_mul]
    omega

/-- The middle shared symbol `m = σ / 2 - 1` belonging to both `[0..σ/2)` and
`[σ/2 - 1..σ - 1)` when `Even r` and `2 ≤ r`. -/
@[expose] def lowerBoundMidSymbol (r : ℕ) : Fin (lowerBoundSigma r) :=
  ⟨lowerBoundSigma r / 2 - 1, by
    have := lowerBoundSigma_pos r
    omega⟩

theorem lowerBoundMidSymbol_def (r : ℕ) :
    lowerBoundMidSymbol r =
      ⟨lowerBoundSigma r / 2 - 1, by
        have := lowerBoundSigma_pos r
        omega⟩ :=
  rfl

@[simp, grind =]
theorem val_lowerBoundMidSymbol (r : ℕ) :
    (lowerBoundMidSymbol r).val = lowerBoundSigma r / 2 - 1 :=
  rfl

/-- For `i < σ / 2 - 1`, the `i`-th left-half symbol `i` in `[0, σ / 2)` (defaulting to
`lowerBoundMidSymbol r` otherwise). -/
@[expose] def lowerBoundLeftSym (r i : ℕ) : Fin (lowerBoundSigma r) :=
  if h : i < lowerBoundSigma r / 2 - 1 then
    ⟨i, by omega⟩
  else
    lowerBoundMidSymbol r

theorem lowerBoundLeftSym_def (r i : ℕ) :
    lowerBoundLeftSym r i =
      if h : i < lowerBoundSigma r / 2 - 1 then
        ⟨i, by omega⟩
      else
        lowerBoundMidSymbol r :=
  rfl

/-- For `i < σ / 2 - 1`, the `i`-th right-half symbol `σ / 2 + i` in `[σ / 2, σ - 1)` (defaulting
to `lowerBoundMidSymbol r` otherwise). -/
@[expose] def lowerBoundRightSym (r i : ℕ) : Fin (lowerBoundSigma r) :=
  if h : i < lowerBoundSigma r / 2 - 1 then
    ⟨lowerBoundSigma r / 2 + i, by omega⟩
  else
    lowerBoundMidSymbol r

theorem lowerBoundRightSym_def (r i : ℕ) :
    lowerBoundRightSym r i =
      if h : i < lowerBoundSigma r / 2 - 1 then
        ⟨lowerBoundSigma r / 2 + i, by omega⟩
      else
        lowerBoundMidSymbol r :=
  rfl

/-- The list of `3 * (σ / 2 - 1) + 1 = 2^{r-1} - 1` alternating pairs consisting of `3` copies of
`(lowerBoundRightSym r i, lowerBoundLeftSym r i)` for each `i < σ / 2 - 1` followed by one pair
`(lowerBoundMidSymbol r, lowerBoundMidSymbol r)`. -/
@[expose] def lowerBoundPairs (r : ℕ) :
    List (Fin (lowerBoundSigma r) × Fin (lowerBoundSigma r)) :=
  ((List.range (lowerBoundSigma r / 2 - 1)).flatMap fun i ↦
    [(lowerBoundRightSym r i, lowerBoundLeftSym r i),
     (lowerBoundRightSym r i, lowerBoundLeftSym r i),
     (lowerBoundRightSym r i, lowerBoundLeftSym r i)]) ++
    [(lowerBoundMidSymbol r, lowerBoundMidSymbol r)]

theorem lowerBoundPairs_def (r : ℕ) :
    lowerBoundPairs r =
      ((List.range (lowerBoundSigma r / 2 - 1)).flatMap fun i ↦
        [(lowerBoundRightSym r i, lowerBoundLeftSym r i),
         (lowerBoundRightSym r i, lowerBoundLeftSym r i),
         (lowerBoundRightSym r i, lowerBoundLeftSym r i)]) ++
        [(lowerBoundMidSymbol r, lowerBoundMidSymbol r)] :=
  rfl

/-- The explicit lower-bound sequence `a_1, ..., a_n` of length `n = 2^r`, formed by flattening
`lowerBoundPairs r` and appending `[lowerBoundMidSymbol r, lowerBoundLastSymbol r]`. -/
@[expose] def lowerBoundSeq (r : ℕ) : List (Fin (lowerBoundSigma r)) :=
  (lowerBoundPairs r).flatMap (fun p ↦ [p.1, p.2]) ++
    [lowerBoundMidSymbol r, lowerBoundLastSymbol r]

theorem lowerBoundSeq_def (r : ℕ) :
    lowerBoundSeq r =
      (lowerBoundPairs r).flatMap (fun p ↦ [p.1, p.2]) ++
        [lowerBoundMidSymbol r, lowerBoundLastSymbol r] :=
  rfl

/-- Length of `(List.range m).flatMap (fun i ↦ [f i, f i, f i])` is `3 * m`. -/
private theorem length_flatMap_triple {α : Type*} (m : ℕ) (f : ℕ → α) :
    ((List.range m).flatMap (fun i ↦ [f i, f i, f i])).length = 3 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp
    omega

/-- Length of `ps.flatMap (fun p ↦ [p.1, p.2])` is `2 * ps.length`. -/
private theorem length_flatMap_pair {α : Type*} (ps : List (α × α)) :
    (ps.flatMap (fun p ↦ [p.1, p.2])).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
    omega

/-- For even `r ≥ 2`, `lowerBoundPairs r` has length `2^{r-1} - 1`. -/
theorem length_lowerBoundPairs {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    (lowerBoundPairs r).length = 2 ^ (r - 1) - 1 := by
  unfold lowerBoundPairs
  rw [List.length_append, length_flatMap_triple, List.length_singleton,
    three_mul_half_sub_one_add_one hr hr2]

/-- For even `r ≥ 2`, `lowerBoundSeq r` has length `2^r`. -/
theorem length_lowerBoundSeq {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    (lowerBoundSeq r).length = 2 ^ r := by
  unfold lowerBoundSeq
  rw [List.length_append, length_flatMap_pair, length_lowerBoundPairs hr hr2]
  have h2 := two_pow_decomp_of_two_le hr2
  simp only [List.length_cons, List.length_nil]
  omega

/-- Every pair in `lowerBoundPairs r` satisfies `isAlternatingPair r` when `Even r` and `2 ≤ r`.
-/
theorem isAlternatingPair_of_mem_lowerBoundPairs {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r)
    {p : Fin (lowerBoundSigma r) × Fin (lowerBoundSigma r)} (hp : p ∈ lowerBoundPairs r) :
    isAlternatingPair r p := by
  have h2 := two_le_lowerBoundSigma hr hr2
  have heven := two_mul_lowerBoundSigma_div_two hr hr2
  unfold lowerBoundPairs at hp
  rw [List.mem_append] at hp
  rcases hp with hp_left | hp_right
  · rw [List.mem_flatMap] at hp_left
    rcases hp_left with ⟨i, hi_mem, hp_triple⟩
    have hi : i < lowerBoundSigma r / 2 - 1 := List.mem_range.mp hi_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_triple
    rcases hp_triple with rfl | rfl | rfl <;>
    · unfold isAlternatingPair lowerBoundRightSym lowerBoundLeftSym
      split_ifs
      dsimp only
      omega
  · simp only [List.mem_singleton] at hp_right
    subst hp_right
    unfold isAlternatingPair lowerBoundMidSymbol
    dsimp only
    omega

/-- Helper counting occurrences of `a` in `((List.range m).flatMap (fun i ↦ [r_i, l_i, ...]))`. -/
private theorem count_flatMap_six {α : Type*} [DecidableEq α] (m : ℕ) (rSym lSym : ℕ → α)
    (a : α) :
    (((List.range m).flatMap fun i ↦
      [(rSym i, lSym i), (rSym i, lSym i), (rSym i, lSym i)]).flatMap
      (fun p ↦ [p.1, p.2])).count a =
      ((List.range m).map (fun i ↦
        (if rSym i = a then 3 else 0) + (if lSym i = a then 3 else 0))).sum := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.count_append, ih,
      List.map_append, List.sum_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.map_singleton, List.sum_singleton, List.count_cons, List.count_nil,
      beq_iff_eq]
    split_ifs <;> omega

/-- Helper evaluating `((List.range m).map g).sum` when `g i = 0` for all `i < m`. -/
private theorem sum_map_range_eq_zero (m : ℕ) (g : ℕ → ℕ) (hg : ∀ i < m, g i = 0) :
    ((List.range m).map g).sum = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append,
      ih (fun i hi ↦ hg i (Nat.lt_succ_of_lt hi)),
      List.map_singleton, List.sum_singleton, hg m (Nat.lt_succ_self m)]

/-- Helper evaluating `((List.range m).map g).sum` when `g` equals `c` at `i₀ < m` and `0`
elsewhere. -/
private theorem sum_map_range_eq_single (m i₀ c : ℕ) (hi₀ : i₀ < m) (g : ℕ → ℕ)
    (hgi₀ : g i₀ = c) (hg_ne : ∀ i < m, i ≠ i₀ → g i = 0) :
    ((List.range m).map g).sum = c := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi₀) with rfl | hlt
    · rw [hgi₀, sum_map_range_eq_zero i₀ g (fun i hi ↦ hg_ne i (Nat.lt_succ_of_lt hi) hi.ne),
        zero_add]
    · rw [ih hlt (fun i hi hne ↦ hg_ne i (Nat.lt_succ_of_lt hi) hne),
        hg_ne m (Nat.lt_succ_self m) hlt.ne', add_zero]

/-- For `i < σ / 2 - 1`, `(lowerBoundLeftSym r i = a) ↔ i = a.val`. -/
private theorem lowerBoundLeftSym_eq_iff {r i : ℕ} (hi : i < lowerBoundSigma r / 2 - 1)
    (a : Fin (lowerBoundSigma r)) :
    lowerBoundLeftSym r i = a ↔ i = a.val := by
  unfold lowerBoundLeftSym
  split_ifs
  simp [Fin.ext_iff]

/-- For `i < σ / 2 - 1`, `(lowerBoundRightSym r i = a) ↔ σ / 2 + i = a.val`. -/
private theorem lowerBoundRightSym_eq_iff {r i : ℕ} (hi : i < lowerBoundSigma r / 2 - 1)
    (a : Fin (lowerBoundSigma r)) :
    lowerBoundRightSym r i = a ↔ lowerBoundSigma r / 2 + i = a.val := by
  unfold lowerBoundRightSym
  split_ifs
  simp [Fin.ext_iff]

/-- For even `r ≥ 2`, the empirical symbol frequencies of `lowerBoundSeq r` are identically
`lowerBoundFreq r`. -/
theorem seqFreq_lowerBoundSeq {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r)
    (a : Fin (lowerBoundSigma r)) :
    seqFreq (lowerBoundSeq r) a = lowerBoundFreq r a := by
  have h2 := two_le_lowerBoundSigma hr hr2
  have heven := two_mul_lowerBoundSigma_div_two hr hr2
  let σ := lowerBoundSigma r
  let m := σ / 2 - 1
  rw [seqFreq_def, lowerBoundSeq_def]
  unfold lowerBoundPairs
  rw [List.flatMap_append, List.count_append, List.count_append,
    count_flatMap_six m (lowerBoundRightSym r) (lowerBoundLeftSym r) a]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_cons,
    List.count_nil, beq_iff_eq, Fin.ext_iff, val_lowerBoundMidSymbol, val_lowerBoundLastSymbol]
  have ha_isLt : a.val < σ := a.isLt
  rcases lt_trichotomy a.val m with ha_lt | ha_eq | ha_gt
  · rw [sum_map_range_eq_single m a.val 3 ha_lt _
        (by
          have hr_iff := lowerBoundRightSym_eq_iff ha_lt a
          have hl_iff := lowerBoundLeftSym_eq_iff ha_lt a
          split_ifs <;> omega)
        (fun i hi hne ↦ by
          have hr_iff := lowerBoundRightSym_eq_iff hi a
          have hl_iff := lowerBoundLeftSym_eq_iff hi a
          split_ifs <;> omega),
      lowerBoundFreq_of_lt (by omega)]
    split_ifs <;> omega
  · rw [sum_map_range_eq_zero m _ (fun i hi ↦ by
        have hr_iff := lowerBoundRightSym_eq_iff hi a
        have hl_iff := lowerBoundLeftSym_eq_iff hi a
        split_ifs <;> omega),
      lowerBoundFreq_of_lt (by omega)]
    split_ifs <;> omega
  · rcases lt_or_ge a.val (σ - 1) with ha_lt_last | ha_ge_last
    · have hi₀_lt : a.val - σ / 2 < m := by omega
      rw [sum_map_range_eq_single m (a.val - σ / 2) 3 hi₀_lt _
          (by
            have hr_iff := lowerBoundRightSym_eq_iff hi₀_lt a
            have hl_iff := lowerBoundLeftSym_eq_iff hi₀_lt a
            split_ifs <;> omega)
          (fun i hi hne ↦ by
            have hr_iff := lowerBoundRightSym_eq_iff hi a
            have hl_iff := lowerBoundLeftSym_eq_iff hi a
            split_ifs <;> omega),
        lowerBoundFreq_of_lt ha_lt_last]
      split_ifs <;> omega
    · have ha_last_val : a.val = σ - 1 := by omega
      rw [sum_map_range_eq_zero m _ (fun i hi ↦ by
          have hr_iff := lowerBoundRightSym_eq_iff hi a
          have hl_iff := lowerBoundLeftSym_eq_iff hi a
          split_ifs <;> omega),
        lowerBoundFreq_of_eq ha_last_val]
      split_ifs <;> omega

/-- Function-level equality `seqFreq (lowerBoundSeq r) = lowerBoundFreq r` for even `r ≥ 2`. -/
theorem seqFreq_lowerBoundSeq_eq {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    seqFreq (lowerBoundSeq r) = lowerBoundFreq r := by
  ext a
  exact seqFreq_lowerBoundSeq hr hr2 a

/-- Exact integer base-2 logarithm of the encoded final state for `lowerBoundSeq r`:
`⌊log₂ w_n⌋ = r + (2^{r-1} - 1)(2r - 3) + (r - 2) + r`. -/
theorem log_tansEncodeSeq_lowerBoundSeq {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    Nat.log 2
      (tansEncodeSeq r (lowerBoundFreq r) (lowerBoundShuffle r hr) (2 ^ r) (lowerBoundSeq r)) =
      r + (2 ^ (r - 1) - 1) * (2 * r - 3) + (r - 2) + r := by
  rw [lowerBoundSeq_def, tansEncodeSeq_append]
  have hA0 : inSegmentA r (ansState r (2 ^ r)) := by
    rw [ansState_two_pow]
    exact inSegmentA_zero r
  rcases tansEncodeSeq_flatMap_alternatingPairs hr hr2 (lowerBoundPairs r)
    (fun p hp ↦ isAlternatingPair_of_mem_lowerBoundPairs hr hr2 hp) le_rfl hA0 with
    ⟨hw1, hA1, hlog1⟩
  rw [Nat.log_pow (by decide) r, length_lowerBoundPairs hr hr2] at hlog1
  simp only [tansEncodeSeq_cons, tansEncodeSeq_nil]
  have hmid_lt : (lowerBoundMidSymbol r).val < lowerBoundSigma r - 1 := by
    have h2 := two_le_lowerBoundSigma hr hr2
    have heven := two_mul_lowerBoundSigma_div_two hr hr2
    simp only [val_lowerBoundMidSymbol]
    omega
  rcases tansPush_from_segmentA hr hr2 hw1 hA1 hmid_lt with ⟨hw2, hlog2, _, _⟩
  rcases tansPush_lastSymbol hr hw2 with ⟨_, hlog3, _⟩
  rw [hlog3, hlog2, hlog1]

/-- Real value of the lower-bound state bit-length:
`⌊log₂ w_n⌋ = (2^r - 1)(r - 3 / 2) + 2r - 1 / 2`. -/
theorem cast_log_tansEncodeSeq_lowerBoundSeq {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    ((Nat.log 2
      (tansEncodeSeq r (lowerBoundFreq r) (lowerBoundShuffle r hr) (2 ^ r)
        (lowerBoundSeq r)) : ℕ) : ℝ) =
      ((2 ^ r : ℝ) - 1) * ((r : ℝ) - 3 / 2) + 2 * (r : ℝ) - 1 / 2 := by
  rw [log_tansEncodeSeq_lowerBoundSeq hr hr2]
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := (two_pow_decomp_of_two_le hr2).1
  have hpos : 1 ≤ 2 ^ (r - 1) := Nat.two_pow_pos (r - 1)
  have h2r_cast : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    have hcast : ((2 ^ r : ℕ) : ℝ) = ((2 * 2 ^ (r - 1) : ℕ) : ℝ) := by
      exact_mod_cast h2r
    push_cast at hcast
    exact hcast
  push_cast [Nat.cast_sub hpos, Nat.cast_sub hr2, Nat.cast_sub (by omega : 3 ≤ 2 * r)]
  rw [h2r_cast]
  ring

private theorem tansEncodeSeq_congr_shuffle {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {shuf1 shuf2 : ℕ → ℕ}
    (hshuf : ∀ z < 2 ^ r, shuf1 z = shuf2 z) (w : ℕ) (s : List (Fin σ))
    (hs : ∀ a ∈ s, 0 < f a) :
    tansEncodeSeq r f shuf1 w s = tansEncodeSeq r f shuf2 w s := by
  induction s generalizing w with
  | nil => rfl
  | cons a s ih =>
    simp only [tansEncodeSeq_cons]
    have hfa : 0 < f a := hs a List.mem_cons_self
    have hz : cumFreq f a + extractTopBits w (f a) % f a < 2 ^ r :=
      cumFreq_add_mod_lt_two_pow hfa hf _
    have hpush : tansPush r f shuf1 w a = tansPush r f shuf2 w a := by
      rw [tansPush_def, tansPush_def, tansEncodeTop_def, tansEncodeTop_def, hshuf _ hz]
    rw [hpush]
    exact ih _ (fun b hb ↦ hs b (List.mem_cons_of_mem a hb))

/-- For every even `r`, encoding `lowerBoundSeq r` with `alg1Shuffle 0 r (lowerBoundFreq r)`
produces the exact same final state as encoding with `lowerBoundShuffle r hr`. -/
theorem tansEncodeSeq_alg1Shuffle_zero_lowerBoundSeq {r : ℕ} (hr : Even r) :
    tansEncodeSeq r (lowerBoundFreq r) (alg1Shuffle 0 r (lowerBoundFreq r)) (2 ^ r)
        (lowerBoundSeq r) =
      tansEncodeSeq r (lowerBoundFreq r) (lowerBoundShuffle r hr) (2 ^ r)
        (lowerBoundSeq r) := by
  refine tansEncodeSeq_congr_shuffle (sum_lowerBoundFreq hr) (fun z hz ↦ ?_) (2 ^ r)
    (lowerBoundSeq r) (fun a _ ↦ lowerBoundFreq_pos r a)
  rw [alg1Shuffle_zero_lowerBoundFreq_eq hr hz, lowerBoundShuffle_def]

/-- For every even `r ≥ 2`, `lowerBoundRange r` satisfies simplified Duda PQ initialization
`IsDudaPQRange 0` with respect to `seqFreq (lowerBoundSeq r)`. -/
theorem isDudaPQRange_simple_lowerBoundSeq {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    IsDudaPQRange 0 r (seqFreq (lowerBoundSeq r)) (lowerBoundRange r) :=
  seqFreq_lowerBoundSeq_eq hr hr2 ▸ isDudaPQRange_simple_lowerBoundRange hr

/-- For every even `r ≥ 2`, `lowerBoundRange r` satisfies precise Duda PQ initialization
`IsDudaPQRange (1 / 2)` with respect to `seqFreq (lowerBoundSeq r)`. -/
theorem isDudaPQRange_precise_lowerBoundSeq {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    IsDudaPQRange (1 / 2) r (seqFreq (lowerBoundSeq r)) (lowerBoundRange r) :=
  seqFreq_lowerBoundSeq_eq hr hr2 ▸ isDudaPQRange_precise_lowerBoundRange hr

/-- Numerical inequality `1 / 4 < 3 log₂ 3 - 9 / 2` (equivalently `2^{19} < 3^{12}`), showing that
`3 (log₂ 3 - 1.5) > 1 / 4`. -/
theorem one_fourth_lt_three_mul_logb_two_three_sub :
    (1 / 4 : ℝ) < 3 * Real.logb 2 3 - 9 / 2 := by
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hpow : (2 : ℝ) ^ (19 : ℕ) < (3 : ℝ) ^ (12 : ℕ) := by norm_num
  have hlog_lt : Real.logb 2 ((2 : ℝ) ^ (19 : ℕ)) < Real.logb 2 ((3 : ℝ) ^ (12 : ℕ)) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_pow, hlog2] at hlog_lt
  push_cast at hlog_lt
  linarith

/-- For any positive integer `w`, `(Nat.log 2 w : ℝ) ≤ Real.logb 2 (w : ℝ)`. -/
theorem cast_nat_log_two_le_logb_two {w : ℕ} (hw : 0 < w) :
    ((Nat.log 2 w : ℕ) : ℝ) ≤ Real.logb 2 (w : ℝ) := by
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hpow : ((2 ^ Nat.log 2 w : ℕ) : ℝ) ≤ (w : ℝ) :=
    Nat.cast_le.mpr (Nat.pow_log_le_self 2 hw.ne')
  have hlog_le : Real.logb 2 ((2 ^ Nat.log 2 w : ℕ) : ℝ) ≤ Real.logb 2 (w : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
  push_cast at hlog_le
  rw [Real.logb_pow, hlog2, mul_one] at hlog_le
  exact hlog_le

/-- Tabled ANS lower bound on the encoded bit-size `log₂ w_n`: for every even `r ≥ 2`, the sequence
`s = lowerBoundSeq r` of length `n = 2^r` over the alphabet of size `σ = lowerBoundSigma r > n / 3`
is encoded by tANS (under Duda's precise initialization and its simplified variant) into a state
`w_n` satisfying
`∑_a f_a log₂(2^r / f_a) + (σ - 1) / 4 + r - 2 < log₂ w_n`. -/
theorem lowerBound_tansEncodeSeq_logb_gt {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    let σ := lowerBoundSigma r
    let s := lowerBoundSeq r
    let f := seqFreq s
    (2 ^ r : ℝ) / 3 < (σ : ℝ) ∧
      s.length = 2 ^ r ∧
      IsSimpleDudaRange r f (lowerBoundRange r) ∧
      IsPreciseDudaRange r f (lowerBoundRange r) ∧
      entropyFormula (2 ^ r) f + ((σ : ℝ) - 1) / 4 + (r : ℝ) - 2 <
        Real.logb 2
          ((tansEncodeSeq r (lowerBoundFreq r) (lowerBoundShuffle r hr) (2 ^ r) s : ℕ) : ℝ) := by
  dsimp only
  have hfreq : seqFreq (lowerBoundSeq r) = lowerBoundFreq r :=
    seqFreq_lowerBoundSeq_eq hr hr2
  refine ⟨two_pow_div_three_lt_lowerBoundSigma hr, length_lowerBoundSeq hr hr2,
    hfreq ▸ isSimpleDudaRange_lowerBoundRange hr,
    hfreq ▸ isPreciseDudaRange_lowerBoundRange hr, ?_⟩
  rw [hfreq, entropyFormula_lowerBoundFreq hr]
  set w_n := tansEncodeSeq r (lowerBoundFreq r) (lowerBoundShuffle r hr) (2 ^ r) (lowerBoundSeq r)
  have hwn_ge : 2 ^ r ≤ w_n :=
    two_pow_le_tansEncodeSeq r (lowerBoundFreq r) (lowerBoundShuffle r hr) le_rfl (lowerBoundSeq r)
  have hwn_pos : 0 < w_n := lt_of_lt_of_le (Nat.two_pow_pos r) hwn_ge
  have hlog_le : ((Nat.log 2 w_n : ℕ) : ℝ) ≤ Real.logb 2 (w_n : ℝ) :=
    cast_nat_log_two_le_logb_two hwn_pos
  have hcast_log := cast_log_tansEncodeSeq_lowerBoundSeq hr hr2
  have h3mul : (2 ^ r : ℝ) - 1 = 3 * ((lowerBoundSigma r : ℝ) - 1) := by
    have h1 := three_mul_lowerBoundSigma_sub_one_add_one hr
    have h2 := lowerBoundSigma_pos r
    have hcast : ((3 * (lowerBoundSigma r - 1) + 1 : ℕ) : ℝ) = ((2 ^ r : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast [Nat.cast_sub h2] at hcast
    linarith
  have hsigma_gt : (0 : ℝ) < (lowerBoundSigma r : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (lowerBoundSigma r : ℝ) := by
      exact_mod_cast two_le_lowerBoundSigma hr hr2
    linarith
  have hconst := one_fourth_lt_three_mul_logb_two_three_sub
  have hmul_gt :
      ((lowerBoundSigma r : ℝ) - 1) / 4 <
        (3 * Real.logb 2 3 - 9 / 2) * ((lowerBoundSigma r : ℝ) - 1) := by
    have h := mul_lt_mul_of_pos_right hconst hsigma_gt
    linarith
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hdiff :
      ((2 ^ r : ℝ) - 1) * ((r : ℝ) - 3 / 2) -
          ((2 ^ r : ℝ) - 1) * ((r : ℝ) - Real.logb 2 3) =
        (3 * Real.logb 2 3 - 9 / 2) * ((lowerBoundSigma r : ℝ) - 1) := by
    rw [h3mul]
    ring
  linarith

/-- Bit-length ceiling lower bound under Algorithm 1 (`alg1Shuffle 0`): for every even `r ≥ 2`,
the ceiling `⌈log₂ w_n⌉` of the final state produced by `alg1Shuffle 0 r (seqFreq s)` on
`s = lowerBoundSeq r` strictly exceeds `entropyFormula (2^r) (seqFreq s) + (σ - 1) / 4 + r - 2`. -/
theorem alg1_lowerBound_tansEncodeSeq_ceil_gt {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    let σ := lowerBoundSigma r
    let s := lowerBoundSeq r
    entropyFormula (2 ^ r) (seqFreq s) + ((σ : ℝ) - 1) / 4 + (r : ℝ) - 2 <
      (Nat.ceil (Real.logb 2
        ((tansEncodeSeq r (seqFreq s) (alg1Shuffle 0 r (seqFreq s)) (2 ^ r) s : ℕ) : ℝ)) :
        ℝ) := by
  dsimp only
  have hfreq : seqFreq (lowerBoundSeq r) = lowerBoundFreq r :=
    seqFreq_lowerBoundSeq_eq hr hr2
  have hlog_gt := (lowerBound_tansEncodeSeq_logb_gt hr hr2).2.2.2.2
  rw [hfreq] at hlog_gt ⊢
  rw [tansEncodeSeq_alg1Shuffle_zero_lowerBoundSeq hr]
  exact lt_of_lt_of_le hlog_gt (Nat.le_ceil _)

/-- Tabled ANS lower bound in terms of `redundancy`: for every even `r ≥ 2`, the encoding
redundancy of `lowerBoundSeq r` under Duda's precise initialization (and its simplified variant)
strictly exceeds `(σ - 1) / 4 + r - 2` bits. -/
theorem lowerBound_tansEncodeSeq_redundancy_gt {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    let σ := lowerBoundSigma r
    let s := lowerBoundSeq r
    let w_n := tansEncodeSeq r (lowerBoundFreq r) (lowerBoundShuffle r hr) (2 ^ r) s
    ((σ : ℝ) - 1) / 4 + (r : ℝ) - 2 <
      redundancy (Real.logb 2 (w_n : ℝ)) (2 ^ r) (seqFreq s) := by
  dsimp only
  rw [redundancy_def]
  have h := (lowerBound_tansEncodeSeq_logb_gt hr hr2).2.2.2.2
  linarith

/-- Existential formulation of the lower-bound theorem: for every even `r ≥ 2` (`n = 2^r`), there
exist an alphabet size `σ > 2^r / 3`, a sequence `s : List (Fin σ)` of length `2^r`, and a valid
range table `rangeArr` satisfying both `IsSimpleDudaRange` and `IsPreciseDudaRange` for
`f = seqFreq s` such that the tANS encoder produces redundancy strictly greater than
`(σ - 1) / 4 + r - 2`. -/
theorem exists_lowerBound_sequence {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    ∃ (σ : ℕ) (s : List (Fin σ)) (hf : ∑ a : Fin σ, seqFreq s a = 2 ^ r)
      (rangeArr : ℕ → Fin σ),
      (2 ^ r : ℝ) / 3 < (σ : ℝ) ∧
        s.length = 2 ^ r ∧
        IsSimpleDudaRange r (seqFreq s) rangeArr ∧
        IsPreciseDudaRange r (seqFreq s) rangeArr ∧
        ((σ : ℝ) - 1) / 4 + (r : ℝ) - 2 <
          redundancy
            (Real.logb 2
              ((tansEncodeSeq r (seqFreq s)
                (shuffleFromRange r (seqFreq s) hf rangeArr) (2 ^ r) s : ℕ) : ℝ))
            (2 ^ r) (seqFreq s) := by
  have hfreq : seqFreq (lowerBoundSeq r) = lowerBoundFreq r :=
    seqFreq_lowerBoundSeq_eq hr hr2
  have hf : ∑ a : Fin (lowerBoundSigma r), seqFreq (lowerBoundSeq r) a = 2 ^ r := by
    rw [hfreq]
    exact sum_lowerBoundFreq hr
  refine ⟨lowerBoundSigma r, lowerBoundSeq r, hf, lowerBoundRange r,
    two_pow_div_three_lt_lowerBoundSigma hr, length_lowerBoundSeq hr hr2,
    hfreq ▸ isSimpleDudaRange_lowerBoundRange hr,
    hfreq ▸ isPreciseDudaRange_lowerBoundRange hr, ?_⟩
  have hred := lowerBound_tansEncodeSeq_redundancy_gt hr hr2
  dsimp only at hred
  have henc :
      ∀ (g : Fin (lowerBoundSigma r) → ℕ) (hg : g = lowerBoundFreq r)
        (hfg : ∑ a, g a = 2 ^ r),
        tansEncodeSeq r g (shuffleFromRange r g hfg (lowerBoundRange r)) (2 ^ r)
          (lowerBoundSeq r) =
        tansEncodeSeq r (lowerBoundFreq r) (lowerBoundShuffle r hr) (2 ^ r)
          (lowerBoundSeq r) := by
    rintro _ rfl _
    rw [lowerBoundShuffle_def]
  rw [henc (seqFreq (lowerBoundSeq r)) hfreq hf]
  exact hred

/-- Literal Section 4.2 lower-bound theorem (`\label{thm:lower-bound}`): for arbitrarily large
`n = 2^r` (every `N : ℕ`, witnessed by some even `r ≥ 2` with `N ≤ 2^r`), there exist an
alphabet size `σ > 2^r / 3`, a sequence `s : List (Fin σ)` of length `2^r`, and a valid range
table `rangeArr` satisfying Duda's precise initialization (`IsDudaPQRange (1 / 2)`,
`IsPreciseDudaRange`), simplified PQ initialization (`IsDudaPQRange 0`, `IsSimpleDudaRange`),
and exact equality with Algorithm 1 (`alg1Range 0 r (seqFreq s)`), such that the encoded final
bit-length ceiling `⌈log₂ w_n⌉` under `alg1Shuffle 0` and continuous redundancy strictly exceed
`entropyFormula (2^r) (seqFreq s) + (σ - 1) / 4 + r - 2` and `(σ - 1) / 4 + r - 2` respectively. -/
theorem exists_lowerBound_sequence_ge (N : ℕ) :
    ∃ r : ℕ, Even r ∧ 2 ≤ r ∧ N ≤ 2 ^ r ∧
      ∃ (σ : ℕ) (_ : NeZero σ) (s : List (Fin σ))
        (hf : ∑ a : Fin σ, seqFreq s a = 2 ^ r) (rangeArr : ℕ → Fin σ),
        (2 ^ r : ℝ) / 3 < (σ : ℝ) ∧
          s.length = 2 ^ r ∧
          IsDudaPQRange 0 r (seqFreq s) rangeArr ∧
          IsDudaPQRange (1 / 2) r (seqFreq s) rangeArr ∧
          IsSimpleDudaRange r (seqFreq s) rangeArr ∧
          IsPreciseDudaRange r (seqFreq s) rangeArr ∧
          (∀ k < 2 ^ r, alg1Range 0 r (seqFreq s) k = rangeArr k) ∧
          entropyFormula (2 ^ r) (seqFreq s) + ((σ : ℝ) - 1) / 4 + (r : ℝ) - 2 <
            (Nat.ceil (Real.logb 2
              ((tansEncodeSeq r (seqFreq s) (alg1Shuffle 0 r (seqFreq s))
                (2 ^ r) s : ℕ) : ℝ)) : ℝ) ∧
          ((σ : ℝ) - 1) / 4 + (r : ℝ) - 2 <
            redundancy
              (Real.logb 2
                ((tansEncodeSeq r (seqFreq s)
                  (shuffleFromRange r (seqFreq s) hf rangeArr) (2 ^ r) s : ℕ) : ℝ))
              (2 ^ r) (seqFreq s) := by
  let r := 2 * (N + 1)
  have hr : Even r := ⟨N + 1, by omega⟩
  have hr2 : 2 ≤ r := by omega
  have hr_lt : r < 2 ^ r := Nat.lt_two_pow_self
  have hN : N ≤ 2 ^ r := by omega
  have hfreq : seqFreq (lowerBoundSeq r) = lowerBoundFreq r :=
    seqFreq_lowerBoundSeq_eq hr hr2
  have hf : ∑ a : Fin (lowerBoundSigma r), seqFreq (lowerBoundSeq r) a = 2 ^ r := by
    rw [hfreq]
    exact sum_lowerBoundFreq hr
  refine ⟨r, hr, hr2, hN, lowerBoundSigma r, inferInstance, lowerBoundSeq r, hf,
    lowerBoundRange r, two_pow_div_three_lt_lowerBoundSigma hr, length_lowerBoundSeq hr hr2,
    isDudaPQRange_simple_lowerBoundSeq hr hr2, isDudaPQRange_precise_lowerBoundSeq hr hr2,
    hfreq ▸ isSimpleDudaRange_lowerBoundRange hr,
    hfreq ▸ isPreciseDudaRange_lowerBoundRange hr, ?_,
    alg1_lowerBound_tansEncodeSeq_ceil_gt hr hr2, ?_⟩
  · intro k hk
    rw [hfreq]
    exact alg1Range_zero_lowerBoundFreq_eq hr hk
  · have hred := lowerBound_tansEncodeSeq_redundancy_gt hr hr2
    dsimp only at hred
    have henc :
        ∀ (g : Fin (lowerBoundSigma r) → ℕ) (hg : g = lowerBoundFreq r)
          (hfg : ∑ a, g a = 2 ^ r),
          tansEncodeSeq r g (shuffleFromRange r g hfg (lowerBoundRange r)) (2 ^ r)
            (lowerBoundSeq r) =
          tansEncodeSeq r (lowerBoundFreq r) (lowerBoundShuffle r hr) (2 ^ r)
            (lowerBoundSeq r) := by
      rintro _ rfl _
      rw [lowerBoundShuffle_def]
    rw [henc (seqFreq (lowerBoundSeq r)) hfreq hf]
    exact hred

end Papers.arxiv_2201_02514
