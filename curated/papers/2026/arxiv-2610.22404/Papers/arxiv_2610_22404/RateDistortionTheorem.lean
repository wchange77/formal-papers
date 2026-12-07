module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fubin Yan, Ruxuan Dong, Ruoxuan Shi, Duolei
   Wang, Kenneth W. Shum, "Aligning Information Theory and Formal Verification: A Lean
   Formalization of Rate-Distortion Theory", arXiv:2610.22404 (v1),
   https://arxiv.org/abs/2610.22404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22404.Converse
public import Papers.arxiv_2610_22404.Achievability

/-!
# The Rate-Distortion Theorem, Base-2 Converse, Rate-Distortion Region, and Closed-Form Witness

Synthesis of the direct and converse theorems from `CIEIT2026.tex`:

1. **Asymptotic-rate achievability & rate monotonicity**: nonnegativity of achievable rates,
   monotonicity in `R`, and asymptotic-rate achievability corollaries (`R > R_I(D)` and boundary
   `R = R_I(D)` under `isAchievable`).
2. **Exact achievable-pair characterizations & combined Rate-Distortion Theorem**:
   equivalence `isAchievablePointwise P d R D ↔ 0 ≤ R ∧ rateDistortionFunction P d D ≤ R`
   and the combined `rate_distortion_theorem`, with
   the base-2 converse and `rate_distortion_theorem_bits`.
3. **Rate-distortion region**: `rateDistortionRegion` and `rateDistortionRegionBits`, proving that
   the closure of achievable pairs coincides with the closed epigraph above `R_I(D)` for
   `D ≥ D_min`.
4. **Joint non-vacuity and exact closed-form witness**: connecting the Section 2 binary example and
   the uniform binary Hamming source (reusing
   `InformationTheory.rateDistortion_uniformBool_hammingDistortion`) simultaneously to both
   achievability and converse bounds.

## Main declarations

- Rate monotonicity & asymptotic achievability: `nonneg_of_hasPointwiseRateBound`,
  `nonneg_of_isAchievablePointwise`, `nonneg_of_isAchievableBitsPointwise`,
  `isAchievablePointwise_mono_rate`, `isAchievableBitsPointwise_mono_rate`,
  `isAchievable_mono_rate`, `rate_distortion_achievability_asymptotic`,
  `rate_distortion_achievability_at_boundary_asymptotic`.
- Combined natural-log theorem: `toReal_rateDistortionFunction_le_of_isAchievablePointwise`,
  `isAchievablePointwise_of_rateDistortionFunction_le`,
  `isAchievablePointwise_iff_rateDistortionFunction_le`,
  `isAchievable_iff_rateDistortionFunction_le`, `isAchievablePointwise_iff_isAchievable_of_nonneg`,
  `rate_distortion_theorem`.
- Base-2 converse & combined theorem: `rate_distortion_converse_bits`,
  `toReal_rateDistortionFunction_div_log_two_le_of_isAchievableBitsPointwise`,
  `not_isAchievableBitsPointwise_of_lt`, `isAchievableBitsPointwise_iff_rateDistortionFunction_le`,
  `rate_distortion_theorem_bits`, `rate_distortion_theorem_bits_of_ne_top`.
- Rate-distortion region: `rateDistortionRegion`, `rateDistortionRegion_def`,
  `rateDistortionRegionBits`, `rateDistortionRegionBits_def`, `rateDistortionRegion_eq`,
  `rateDistortionRegionBits_eq`, `rateDistortionRegion_eq_empty_of_isEmpty`.
- Concrete non-vacuity & exact closed-form witness: `exampleBinarySource_dMin_eq`,
  `exampleBinarySource_nonvacuous`, `uniformBool_hamming_rateDistortionFunction_eq`,
  `uniformBool_hamming_rate_distortion_witness`.

## Source correspondence

From `CIEIT2026.tex` (`arXiv:2610.22404v1`):
- Section 2 / 2.1: Definition 2.2 rate-distortion region
  (`rateDistortionRegion`, `rateDistortionRegion_eq`), Example 2.3 binary source
  (`exampleBinarySource_dMin_eq`), Theorem 2.7 (,
  `rate_distortion_theorem_bits`).
- Section 5.7: Theorem 5.1
  (, `rate_distortion_theorem`).
- Section 6: asymptotic-rate achievability at strict and boundary rates.

## Formalization Notes

None.
-/

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_22404

public section

noncomputable section

/-! ### Rate nonnegativity, monotonicity, and asymptotic-rate achievability -/

section RateBoundsAndAsymptoticAchievability

variable {X Y : Type*}

/-- Every sequence satisfying a pointwise rate bound `R` enforces `0 ≤ R`. -/
theorem nonneg_of_hasPointwiseRateBound (seq : CodeSequence X Y) (R : ℝ)
    (hR : hasPointwiseRateBound seq R) : 0 ≤ R :=
  (codeRate_nonneg 1 (seq.M 0) (Nat.succ_pos 0) (seq.hM 0)).trans
    (hasPointwiseRateBound_iff.mp hR 0)

/-- Any pointwise achievable rate `R` satisfies `0 ≤ R`. -/
theorem nonneg_of_isAchievablePointwise (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (R : ℝ) (D : ℝ≥0∞) (hA : isAchievablePointwise P d R D) : 0 ≤ R := by
  obtain ⟨seq, hR, _⟩ := isAchievablePointwise_iff.mp hA
  exact nonneg_of_hasPointwiseRateBound seq R hR

/-- Any base-2 pointwise achievable rate `Rbits` satisfies `0 ≤ Rbits`. -/
theorem nonneg_of_isAchievableBitsPointwise (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (Rbits : ℝ) (D : ℝ≥0∞) (hA : isAchievableBitsPointwise P d Rbits D) : 0 ≤ Rbits := by
  have hnat : 0 ≤ Real.log 2 * Rbits :=
    nonneg_of_isAchievablePointwise P d (Real.log 2 * Rbits) D
      (isAchievableBitsPointwise_iff_isAchievablePointwise.mp hA)
  exact nonneg_of_mul_nonneg_right hnat (Real.log_pos one_lt_two)

/-- Monotonicity of `isAchievablePointwise` in the rate parameter `R`. -/
theorem isAchievablePointwise_mono_rate {P : PMF X} {d : Distortion (X := X) (Y := Y)}
    {D : ℝ≥0∞} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (hA : isAchievablePointwise P d R₁ D) :
    isAchievablePointwise P d R₂ D := by
  obtain ⟨seq, hR₁, hD⟩ := isAchievablePointwise_iff.mp hA
  exact isAchievablePointwise_iff.mpr
    ⟨seq, hasPointwiseRateBound_iff.mpr fun n ↦ (hasPointwiseRateBound_iff.mp hR₁ n).trans hR, hD⟩

/-- Monotonicity of `isAchievableBitsPointwise` in the base-2 rate parameter `Rbits`. -/
theorem isAchievableBitsPointwise_mono_rate {P : PMF X} {d : Distortion (X := X) (Y := Y)}
    {D : ℝ≥0∞} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (hA : isAchievableBitsPointwise P d R₁ D) :
    isAchievableBitsPointwise P d R₂ D := by
  rw [isAchievableBitsPointwise_iff_isAchievablePointwise] at hA ⊢
  exact isAchievablePointwise_mono_rate
    (mul_le_mul_of_nonneg_left hR (Real.log_pos one_lt_two).le) hA

/-- Monotonicity of `isAchievable` in the rate parameter `R`. -/
theorem isAchievable_mono_rate {P : PMF X} {d : Distortion (X := X) (Y := Y)}
    {D : ℝ≥0∞} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (hA : isAchievable P d R₁ D) :
    isAchievable P d R₂ D := by
  obtain ⟨seq, hR₁, hD⟩ := isAchievable_iff.mp hA
  exact isAchievable_iff.mpr ⟨seq, hR₁.trans (ENNReal.ofReal_le_ofReal hR), hD⟩

/-- Asymptotic-rate direct coding theorem for `R > R_I(D)`. -/
theorem rate_distortion_achievability_asymptotic [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (R : ℝ)
    (hRD : rateDistortionFunction P d D < ENNReal.ofReal R) :
    isAchievable P d R D :=
  isAchievablePointwise_imp_isAchievable P d R D (rate_distortion_achievability P d D R hRD)

/-- Asymptotic-rate equality-rate achievability at `R = R_I(D)`. -/
theorem rate_distortion_achievability_at_boundary_asymptotic [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞)
    (hfinite : rateDistortionFunction P d D ≠ ⊤) :
    isAchievable P d (rateDistortionFunction P d D).toReal D :=
  isAchievablePointwise_imp_isAchievable P d (rateDistortionFunction P d D).toReal D
    (rate_distortion_achievability_at_boundary P d D hfinite)

end RateBoundsAndAsymptoticAchievability

/-! ### Combined natural-log and base-2 Rate-Distortion Theorems -/

section CombinedRateDistortionTheorem

variable {X Y : Type*}

/-- Any pointwise achievable pair `(R, D)` ensures `rateDistortionFunction P d D ≠ ⊤` and
`(rateDistortionFunction P d D).toReal ≤ R`. -/
theorem toReal_rateDistortionFunction_le_of_isAchievablePointwise [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (R : ℝ)
    (hA : isAchievablePointwise P d R D) :
    rateDistortionFunction P d D ≠ ⊤ ∧ (rateDistortionFunction P d D).toReal ≤ R := by
  have hR_nn : 0 ≤ R := nonneg_of_isAchievablePointwise P d R D hA
  have hle : rateDistortionFunction P d D ≤ ENNReal.ofReal R := rate_distortion_converse P d D R hA
  have hfin : rateDistortionFunction P d D ≠ ⊤ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hfin, ?_⟩
  simpa [ENNReal.toReal_ofReal hR_nn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Whenever `0 ≤ R` and `rateDistortionFunction P d D ≤ ENNReal.ofReal R`, `(R, D)` is pointwise
achievable. -/
theorem isAchievablePointwise_of_rateDistortionFunction_le [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (R : ℝ)
    (hR : 0 ≤ R) (hRD : rateDistortionFunction P d D ≤ ENNReal.ofReal R) :
    isAchievablePointwise P d R D := by
  have hfin : rateDistortionFunction P d D ≠ ⊤ := (hRD.trans_lt ENNReal.ofReal_lt_top).ne
  have hle_real : (rateDistortionFunction P d D).toReal ≤ R := by
    simpa [ENNReal.toReal_ofReal hR] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hRD
  exact isAchievablePointwise_mono_rate hle_real
    (rate_distortion_achievability_at_boundary P d D hfin)

/-- Complete characterization of pointwise achievability in natural nats: `(R, D)` is pointwise
achievable iff `0 ≤ R` and `rateDistortionFunction P d D ≤ ENNReal.ofReal R`. -/
theorem isAchievablePointwise_iff_rateDistortionFunction_le [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (R : ℝ) :
    isAchievablePointwise P d R D ↔ 0 ≤ R ∧ rateDistortionFunction P d D ≤ ENNReal.ofReal R :=
  ⟨fun hA ↦ ⟨nonneg_of_isAchievablePointwise P d R D hA, rate_distortion_converse P d D R hA⟩,
    fun ⟨hR, hRD⟩ ↦ isAchievablePointwise_of_rateDistortionFunction_le P d D R hR hRD⟩

/-- Complete characterization of asymptotic achievability: `isAchievable P d R D` iff
`rateDistortionFunction P d D ≤ ENNReal.ofReal R`. -/
theorem isAchievable_iff_rateDistortionFunction_le [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (R : ℝ) :
    isAchievable P d R D ↔ rateDistortionFunction P d D ≤ ENNReal.ofReal R := by
  refine ⟨rate_distortion_converse_asymptotic P d D R, fun hRD ↦ ?_⟩
  by_cases hR : 0 ≤ R
  · exact isAchievablePointwise_imp_isAchievable P d R D
      (isAchievablePointwise_of_rateDistortionFunction_le P d D R hR hRD)
  · have hR_lt : R < 0 := lt_of_not_ge hR
    have hzero : rateDistortionFunction P d D = 0 := by
      rw [ENNReal.ofReal_of_nonpos hR_lt.le] at hRD
      exact le_antisymm hRD bot_le
    obtain ⟨seq, hbound, hdist⟩ := isAchievablePointwise_iff.mp
      (rate_distortion_zero_rate_achievable_pointwise P d D hzero)
    refine isAchievable_iff.mpr ⟨seq, ?_, hdist⟩
    exact (asymptoticRate_le_of_hasPointwiseRateBound seq 0 hbound).trans_eq
      (by rw [ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hR_lt.le])

/-- For nonnegative rates `0 ≤ R`, pointwise achievability coincides with asymptotic achievability.
-/
theorem isAchievablePointwise_iff_isAchievable_of_nonneg [Finite X] [Finite Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) {R : ℝ} (hR : 0 ≤ R) :
    isAchievablePointwise P d R D ↔ isAchievable P d R D := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [isAchievablePointwise_iff_rateDistortionFunction_le,
    isAchievable_iff_rateDistortionFunction_le, and_iff_right hR]

/-- **Rate-distortion theorem** (natural-log pointwise achievability):
1. If `R > R_I(D)`, then `(R, D)` is pointwise achievable.
2. If `(R, D)` is pointwise achievable, then `R_I(D) ≤ R`; consequently if `R < R_I(D)`, then
`(R, D)` is not achievable. -/
theorem rate_distortion_theorem [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (R : ℝ) :
    (rateDistortionFunction P d D < ENNReal.ofReal R → isAchievablePointwise P d R D) ∧
      (isAchievablePointwise P d R D → rateDistortionFunction P d D ≤ ENNReal.ofReal R) ∧
      (ENNReal.ofReal R < rateDistortionFunction P d D → ¬ isAchievablePointwise P d R D) :=
  ⟨rate_distortion_achievability P d D R, rate_distortion_converse P d D R,
    not_isAchievablePointwise_of_lt_rateDistortionFunction P d D R⟩

/-- Base-2 rate-distortion converse: if `(Rbits, D)` is pointwise achievable in bits per symbol,
then `rateDistortionFunction P d D ≤ ENNReal.ofReal (Real.log 2 * Rbits)`. -/
theorem rate_distortion_converse_bits [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (Rbits : ℝ)
    (hA : isAchievableBitsPointwise P d Rbits D) :
    rateDistortionFunction P d D ≤ ENNReal.ofReal (Real.log 2 * Rbits) :=
  rate_distortion_converse P d D (Real.log 2 * Rbits)
    (isAchievableBitsPointwise_iff_isAchievablePointwise.mp hA)

/-- Real-valued base-2 converse: if `(Rbits, D)` is pointwise achievable in bits per symbol, then
`rateDistortionFunction P d D ≠ ⊤` and `(rateDistortionFunction P d D).toReal / Real.log 2 ≤ Rbits`.
-/
theorem toReal_rateDistortionFunction_div_log_two_le_of_isAchievableBitsPointwise
    [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (Rbits : ℝ)
    (hA : isAchievableBitsPointwise P d Rbits D) :
    rateDistortionFunction P d D ≠ ⊤ ∧
      (rateDistortionFunction P d D).toReal / Real.log 2 ≤ Rbits := by
  obtain ⟨hfin, hle⟩ := toReal_rateDistortionFunction_le_of_isAchievablePointwise P d D
    (Real.log 2 * Rbits) (isAchievableBitsPointwise_iff_isAchievablePointwise.mp hA)
  exact ⟨hfin, (div_le_iff₀ (Real.log_pos one_lt_two)).mpr (mul_comm Rbits (Real.log 2) ▸ hle)⟩

/-- Base-2 non-achievability: if `ENNReal.ofReal (Real.log 2 * Rbits) < R_I(D)`, then `(Rbits, D)`
is not pointwise achievable in bits per symbol. -/
theorem not_isAchievableBitsPointwise_of_lt [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (Rbits : ℝ)
    (hlt : ENNReal.ofReal (Real.log 2 * Rbits) < rateDistortionFunction P d D) :
    ¬ isAchievableBitsPointwise P d Rbits D :=
  fun hA ↦ hlt.not_ge (rate_distortion_converse_bits P d D Rbits hA)

/-- Complete characterization of base-2 pointwise achievability: `(Rbits, D)` is achievable in
bits per symbol iff `0 ≤ Rbits` and `rateDistortionFunction P d D ≤ ENNReal.ofReal (log 2 * Rbits)`.
-/
theorem isAchievableBitsPointwise_iff_rateDistortionFunction_le [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (Rbits : ℝ) :
    isAchievableBitsPointwise P d Rbits D ↔
      0 ≤ Rbits ∧ rateDistortionFunction P d D ≤ ENNReal.ofReal (Real.log 2 * Rbits) := by
  rw [isAchievableBitsPointwise_iff_isAchievablePointwise,
    isAchievablePointwise_iff_rateDistortionFunction_le,
    mul_nonneg_iff_of_pos_left (Real.log_pos one_lt_two)]

/-- **Base-2 rate-distortion theorem** (pointwise achievability in bits per symbol):
1. If `R_I(D) < log 2 * Rbits`, `(Rbits, D)` is pointwise achievable in bits per symbol.
2. If `(Rbits, D)` is pointwise achievable in bits per symbol, `R_I(D) ≤ log 2 * Rbits`;
consequently if `log 2 * Rbits < R_I(D)`, `(Rbits, D)` is not achievable in bits. -/
theorem rate_distortion_theorem_bits [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (Rbits : ℝ) :
    (rateDistortionFunction P d D < ENNReal.ofReal (Real.log 2 * Rbits) →
        isAchievableBitsPointwise P d Rbits D) ∧
      (isAchievableBitsPointwise P d Rbits D →
        rateDistortionFunction P d D ≤ ENNReal.ofReal (Real.log 2 * Rbits)) ∧
      (ENNReal.ofReal (Real.log 2 * Rbits) < rateDistortionFunction P d D →
        ¬ isAchievableBitsPointwise P d Rbits D) :=
  ⟨rate_distortion_achievability_bits P d D Rbits, rate_distortion_converse_bits P d D Rbits,
    not_isAchievableBitsPointwise_of_lt P d D Rbits⟩

/-- Real-valued base-2 rate-distortion theorem when `rateDistortionFunction P d D ≠ ⊤`. -/
theorem rate_distortion_theorem_bits_of_ne_top [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) {D : ℝ≥0∞}
    (hfinite : rateDistortionFunction P d D ≠ ⊤) (Rbits : ℝ) :
    ((rateDistortionFunction P d D).toReal / Real.log 2 < Rbits →
        isAchievableBitsPointwise P d Rbits D) ∧
      (isAchievableBitsPointwise P d Rbits D →
        (rateDistortionFunction P d D).toReal / Real.log 2 ≤ Rbits) ∧
      (Rbits < (rateDistortionFunction P d D).toReal / Real.log 2 →
        ¬ isAchievableBitsPointwise P d Rbits D) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fun hlt ↦ ?_, fun hA ↦ ?_, fun hlt hA ↦ ?_⟩
  · refine rate_distortion_achievability_bits P d D Rbits ?_
    have hmul : (rateDistortionFunction P d D).toReal < Real.log 2 * Rbits := by
      rw [mul_comm]; exact (div_lt_iff₀ hlog2).mp hlt
    have hRpos : 0 < Real.log 2 * Rbits := ENNReal.toReal_nonneg.trans_lt hmul
    conv_lhs => rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff hRpos).mpr hmul
  · exact (toReal_rateDistortionFunction_div_log_two_le_of_isAchievableBitsPointwise
      P d D Rbits hA).2
  · exact hlt.not_ge
      (toReal_rateDistortionFunction_div_log_two_le_of_isAchievableBitsPointwise
        P d D Rbits hA).2

end CombinedRateDistortionTheorem

/-! ### Rate-distortion region (Definition 2.2) -/

section RateDistortionRegion

variable {X Y : Type*}

/-- Rate-distortion region in natural nats: closure in `ℝ × ℝ` of the set of pointwise
achievable `(R, D)` pairs with `D ≥ 0`. -/
def rateDistortionRegion (P : PMF X) (d : Distortion (X := X) (Y := Y)) : Set (ℝ × ℝ) :=
  closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ isAchievablePointwise P d p.1 (ENNReal.ofReal p.2)}

/-- Definitional unfolding of `rateDistortionRegion`. -/
lemma rateDistortionRegion_def (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    rateDistortionRegion P d =
      closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ isAchievablePointwise P d p.1 (ENNReal.ofReal p.2)} := by
  rfl

/-- Base-2 rate-distortion region: closure in `ℝ × ℝ` of the set of base-2 pointwise achievable
`(Rbits, D)` pairs with `D ≥ 0`. -/
def rateDistortionRegionBits (P : PMF X) (d : Distortion (X := X) (Y := Y)) : Set (ℝ × ℝ) :=
  closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ isAchievableBitsPointwise P d p.1 (ENNReal.ofReal p.2)}

/-- Definitional unfolding of `rateDistortionRegionBits`. -/
lemma rateDistortionRegionBits_def (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    rateDistortionRegionBits P d =
      closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ isAchievableBitsPointwise P d p.1 (ENNReal.ofReal p.2)} := by
  rfl

private lemma achievablePairs_eq_epigraph [Fintype X] [Fintype Y] [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ isAchievablePointwise P d p.1 (ENNReal.ofReal p.2)} =
      {p : ℝ × ℝ | dMin P d ≤ p.2 ∧
        (rateDistortionFunction P d (ENNReal.ofReal p.2)).toReal ≤ p.1} := by
  ext p
  simp only [Set.mem_ofPred_eq, isAchievablePointwise_iff_rateDistortionFunction_le]
  constructor
  · rintro ⟨hp2_nn, hp1_nn, hRD⟩
    have hfin : rateDistortionFunction P d (ENNReal.ofReal p.2) ≠ ⊤ :=
      (hRD.trans_lt ENNReal.ofReal_lt_top).ne
    have hdMin_enn : ENNReal.ofReal (dMin P d) ≤ ENNReal.ofReal p.2 :=
      (rateDistortionFunction_ne_top_iff P d (ENNReal.ofReal p.2)).mp hfin
    refine ⟨(ENNReal.ofReal_le_ofReal_iff hp2_nn).mp hdMin_enn, ?_⟩
    simpa [ENNReal.toReal_ofReal hp1_nn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hRD
  · rintro ⟨hdMin, hRD_real⟩
    have hp2_nn : 0 ≤ p.2 := (dMin_nonneg P d).trans hdMin
    have hp1_nn : 0 ≤ p.1 := ENNReal.toReal_nonneg.trans hRD_real
    have hfin : rateDistortionFunction P d (ENNReal.ofReal p.2) ≠ ⊤ :=
      (rateDistortionFunction_ne_top_iff P d (ENNReal.ofReal p.2)).mpr
        (ENNReal.ofReal_le_ofReal hdMin)
    refine ⟨hp2_nn, hp1_nn, ?_⟩
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hRD_real

private lemma isClosed_epigraph_rateDistortion [Fintype X] [Fintype Y] [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    IsClosed {p : ℝ × ℝ | dMin P d ≤ p.2 ∧
      (rateDistortionFunction P d (ENNReal.ofReal p.2)).toReal ≤ p.1} := by
  refine IsSeqClosed.isClosed fun u p hu_mem hu_tend ↦ ?_
  have hu1 : Tendsto (fun k ↦ (u k).1) atTop (nhds p.1) :=
    (continuous_fst.tendsto p).comp hu_tend
  have hu2 : Tendsto (fun k ↦ (u k).2) atTop (nhds p.2) :=
    (continuous_snd.tendsto p).comp hu_tend
  have hdMin_p2 : dMin P d ≤ p.2 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hu2 fun k ↦ (hu_mem k).1
  have hp2_nn : 0 ≤ p.2 := (dMin_nonneg P d).trans hdMin_p2
  have hp1_nn : 0 ≤ p.1 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hu1 fun k ↦
      ENNReal.toReal_nonneg.trans (hu_mem k).2
  have hslack : ∀ ε : ℝ≥0∞, 0 < ε →
      rateDistortionFunction P d (ENNReal.ofReal p.2 + ε) ≤ ENNReal.ofReal p.1 := by
    intro ε hε_pos
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · rw [add_top, rateDistortionFunction_top]; exact bot_le
    · have hε_rpos : 0 < ε.toReal := ENNReal.toReal_pos hε_pos.ne' hε_top
      have hev : ∀ᶠ k in atTop, (u k).2 < p.2 + ε.toReal :=
        hu2.eventually (Iio_mem_nhds (lt_add_of_pos_right p.2 hε_rpos))
      have hreal_ev : ∀ᶠ k in atTop,
          (rateDistortionFunction P d (ENNReal.ofReal p.2 + ε)).toReal ≤ (u k).1 := by
        filter_upwards [hev] with k hk_lt
        have hD_enn : ENNReal.ofReal (u k).2 ≤ ENNReal.ofReal p.2 + ε := by
          calc ENNReal.ofReal (u k).2
              ≤ ENNReal.ofReal (p.2 + ε.toReal) := ENNReal.ofReal_le_ofReal hk_lt.le
            _ = ENNReal.ofReal p.2 + ENNReal.ofReal ε.toReal :=
                ENNReal.ofReal_add hp2_nn ENNReal.toReal_nonneg
            _ = ENNReal.ofReal p.2 + ε := by rw [ENNReal.ofReal_toReal hε_top]
        have hfin_k : rateDistortionFunction P d (ENNReal.ofReal (u k).2) ≠ ⊤ :=
          (rateDistortionFunction_ne_top_iff P d (ENNReal.ofReal (u k).2)).mpr
            (ENNReal.ofReal_le_ofReal (hu_mem k).1)
        exact (ENNReal.toReal_mono hfin_k (rateDistortionFunction_anti P d hD_enn)).trans
          (hu_mem k).2
      have hreal_p1 : (rateDistortionFunction P d (ENNReal.ofReal p.2 + ε)).toReal ≤ p.1 :=
        ge_of_tendsto hu1 hreal_ev
      have hfin_eps : rateDistortionFunction P d (ENNReal.ofReal p.2 + ε) ≠ ⊤ :=
        (rateDistortionFunction_ne_top_iff P d (ENNReal.ofReal p.2 + ε)).mpr
          ((ENNReal.ofReal_le_ofReal hdMin_p2).trans le_self_add)
      conv_lhs => rw [← ENNReal.ofReal_toReal hfin_eps]
      exact ENNReal.ofReal_le_ofReal hreal_p1
  have hcont := (rateDistortionRightContinuousAt_def P d (ENNReal.ofReal p.2)).mp
    (rateDistortionRightContinuousAt_all P d (ENNReal.ofReal p.2))
  have hRD_le : rateDistortionFunction P d (ENNReal.ofReal p.2) ≤ ENNReal.ofReal p.1 :=
    le_of_tendsto hcont (eventually_mem_nhdsWithin.mono fun ε hε ↦ hslack ε hε)
  refine ⟨hdMin_p2, ?_⟩
  simpa [ENNReal.toReal_ofReal hp1_nn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hRD_le

/-- Characterization of the natural-nat rate-distortion region: on nonempty alphabets `Y`,
`rateDistortionRegion P d` equals the closed epigraph `{ (R, D) | dMin P d ≤ D ∧ R_I(D) ≤ R }`. -/
theorem rateDistortionRegion_eq [Fintype X] [Fintype Y] [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    rateDistortionRegion P d =
      {p : ℝ × ℝ | dMin P d ≤ p.2 ∧
        (rateDistortionFunction P d (ENNReal.ofReal p.2)).toReal ≤ p.1} := by
  rw [rateDistortionRegion_def, achievablePairs_eq_epigraph]
  exact (isClosed_epigraph_rateDistortion P d).closure_eq

/-- Characterization of the base-2 rate-distortion region: on nonempty alphabets `Y`,
`rateDistortionRegionBits P d` equals `{ (Rbits, D) | dMin P d ≤ D ∧ R_I(D) / log 2 ≤ Rbits }`. -/
theorem rateDistortionRegionBits_eq [Fintype X] [Fintype Y] [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    rateDistortionRegionBits P d =
      {p : ℝ × ℝ | dMin P d ≤ p.2 ∧
        (rateDistortionFunction P d (ENNReal.ofReal p.2)).toReal / Real.log 2 ≤ p.1} := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    (Homeomorph.mulLeft₀ (Real.log 2) hlog2.ne').prodCongr (Homeomorph.refl ℝ)
  have he_pre :
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ isAchievableBitsPointwise P d p.1 (ENNReal.ofReal p.2)} =
        e ⁻¹' {p : ℝ × ℝ | 0 ≤ p.2 ∧ isAchievablePointwise P d p.1 (ENNReal.ofReal p.2)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    change 0 ≤ p.2 ∧ isAchievableBitsPointwise P d p.1 (ENNReal.ofReal p.2) ↔
      0 ≤ p.2 ∧ isAchievablePointwise P d (Real.log 2 * p.1) (ENNReal.ofReal p.2)
    rw [isAchievableBitsPointwise_iff_isAchievablePointwise]
  rw [rateDistortionRegionBits_def, he_pre, ← e.preimage_closure, ← rateDistortionRegion_def,
    rateDistortionRegion_eq]
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  change (dMin P d ≤ p.2 ∧
      (rateDistortionFunction P d (ENNReal.ofReal p.2)).toReal ≤ Real.log 2 * p.1) ↔
    dMin P d ≤ p.2 ∧
      (rateDistortionFunction P d (ENNReal.ofReal p.2)).toReal / Real.log 2 ≤ p.1
  exact and_congr_right fun _ ↦ by rw [mul_comm, div_le_iff₀ hlog2]

/-- When `Y` is empty, no rate-distortion pair is achievable, so `rateDistortionRegion P d = ∅`. -/
theorem rateDistortionRegion_eq_empty_of_isEmpty [IsEmpty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    rateDistortionRegion P d = ∅ := by
  rw [rateDistortionRegion_def, show {p : ℝ × ℝ | 0 ≤ p.2 ∧
      isAchievablePointwise P d p.1 (ENNReal.ofReal p.2)} = ∅ by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hA
    obtain ⟨seq, _, _⟩ := isAchievablePointwise_iff.mp hA
    exact IsEmpty.false ((seq.code 0).decoder ⟨0, seq.hM 0⟩ 0), closure_empty]

end RateDistortionRegion

/-! ### Joint non-vacuity and exact closed-form witness -/

section ConcreteWitness

/-- Evaluation of `dMin` on `exampleBinarySource` and `exampleBinaryDistortion` gives `0`. -/
theorem exampleBinarySource_dMin_eq :
    dMin exampleBinarySource exampleBinaryDistortion = 0 := by
  rw [dMin_def, Fin.sum_univ_two]
  have hs : ∀ x : Fin 2,
      sInf (Set.range fun y : Fin 2 ↦ (exampleBinaryDistortion x y : ℝ)) = 0 := fun x ↦ by
    refine le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact (exampleBinaryDistortion x y).2⟩
        ⟨x, by fin_cases x <;> simp⟩)
      (Real.sInf_nonneg fun _ ⟨y, hy⟩ ↦ hy ▸ (exampleBinaryDistortion x y).2)
  rw [hs 0, hs 1]
  ring

/-- Joint non-vacuity benchmark on `exampleBinarySource`: `dMin = 0`, `dMax = 6 / 10`,
`0 < R_I(3 / 10) < ⊤`, achievability at `(0, 6 / 10)` and `(H(P) + 1 / 10, 6 / 10)`, and converse
non-achievability of `(0, 3 / 10)`. -/
theorem exampleBinarySource_nonvacuous :
    dMin exampleBinarySource exampleBinaryDistortion = 0 ∧
      dMax exampleBinarySource exampleBinaryDistortion = 6 / 10 ∧
      0 < rateDistortionFunction exampleBinarySource exampleBinaryDistortion
        (ENNReal.ofReal (3 / 10)) ∧
      rateDistortionFunction exampleBinarySource exampleBinaryDistortion
        (ENNReal.ofReal (3 / 10)) ≠ ⊤ ∧
      isAchievablePointwise exampleBinarySource exampleBinaryDistortion 0
        (ENNReal.ofReal (6 / 10)) ∧
      isAchievablePointwise exampleBinarySource exampleBinaryDistortion
        (shannonEntropy exampleBinarySource + 1 / 10) (ENNReal.ofReal (6 / 10)) ∧
      ¬ isAchievablePointwise exampleBinarySource exampleBinaryDistortion 0
        (ENNReal.ofReal (3 / 10)) := by
  have hdMin := exampleBinarySource_dMin_eq
  have hdMax := exampleBinarySource_dMax_eq
  have hpos := exampleBinarySource_rd_pos
  have hfin : rateDistortionFunction exampleBinarySource exampleBinaryDistortion
      (ENNReal.ofReal (3 / 10)) ≠ ⊤ :=
    (rateDistortionFunction_ne_top_iff exampleBinarySource exampleBinaryDistortion _).mpr
      (by rw [hdMin]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  have hnot : ¬ isAchievablePointwise exampleBinarySource exampleBinaryDistortion 0
      (ENNReal.ofReal (3 / 10)) :=
    (rate_distortion_theorem exampleBinarySource exampleBinaryDistortion
      (ENNReal.ofReal (3 / 10)) 0).2.2 (by simpa [ENNReal.ofReal_zero] using hpos)
  exact ⟨hdMin, hdMax, hpos, hfin, exampleBinarySource_zero_rate_achievable_at_dMax,
    exampleBinarySource_achievable_at_dMax, hnot⟩

/-- Exact closed-form evaluation of `rateDistortionFunction` on the uniform binary Hamming source
for `0 ≤ D ≤ 1 / 2`, reusing `InformationTheory.rateDistortion_uniformBool_hammingDistortion`. -/
theorem uniformBool_hamming_rateDistortionFunction_eq {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1 / 2) :
    rateDistortionFunction (PMF.uniformFintype Bool) binaryHammingDistortion (ENNReal.ofReal D) =
      ENNReal.ofReal (Real.log 2 * (1 - Real.qaryEntropyBase 2 D)) := by
  have hd_eq :
      distortionToReal binaryHammingDistortion = InformationTheory.hammingDistortion Bool := by
    ext x y
    rw [distortionToReal_apply, InformationTheory.hammingDistortion_def,
      binaryHammingDistortion_apply]
    by_cases hxy : x = y <;> simp [hxy]
  have hfeas : (InformationTheory.rdFeasibleChannels (PMF.uniformFintype Bool)
      (distortionToReal binaryHammingDistortion) (ENNReal.ofReal D).toReal).Nonempty := by
    refine ⟨fun x ↦ PMF.pure x, ?_⟩
    rw [InformationTheory.mem_rdFeasibleChannels_iff, ENNReal.toReal_ofReal hD0,
      InformationTheory.expectedDistortion_def]
    have hzero : (∑ x : Bool, ∑ y : Bool, ((PMF.uniformFintype Bool x).toReal *
        (PMF.pure x y).toReal * distortionToReal binaryHammingDistortion x y)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hxy : x = y
      · subst hxy; simp [distortionToReal_apply]
      · simp [PMF.pure_apply, Ne.symm hxy]
    simpa [hzero] using hD0
  rw [rateDistortionFunction_eq_ofReal_rateDistortion _ _ ENNReal.ofReal_ne_top hfeas, hd_eq,
    ENNReal.toReal_ofReal hD0,
    InformationTheory.rateDistortion_uniformBool_hammingDistortion hD0 hD1]

/-- Joint non-vacuity and exact closed-form rate-distortion witness on the uniform binary Hamming
source at `D = 1 / 4`: establishes `dMin = 0`, `dMax = 1 / 2`, exact value
`R_I(1 / 4) = (log 2) * (1 - h_2(1 / 4))`, non-degeneracy `0 < 1 - h_2(1 / 4) < 1`, boundary and
strict achievability in bits, and converse non-achievability below the curve in bits. -/
theorem uniformBool_hamming_rate_distortion_witness :
    let P := PMF.uniformFintype Bool
    let D : ℝ≥0∞ := ENNReal.ofReal (1 / 4)
    let rStar : ℝ := 1 - Real.qaryEntropyBase 2 (1 / 4)
    dMin P binaryHammingDistortion = 0 ∧
      dMax P binaryHammingDistortion = 1 / 2 ∧
      rateDistortionFunction P binaryHammingDistortion D = ENNReal.ofReal (Real.log 2 * rStar) ∧
      0 < rStar ∧ rStar < 1 ∧
      isAchievableBitsPointwise P binaryHammingDistortion rStar D ∧
      isAchievableBitsPointwise P binaryHammingDistortion 1 D ∧
      ¬ isAchievableBitsPointwise P binaryHammingDistortion 0 D ∧
      ¬ isAchievableBitsPointwise P binaryHammingDistortion (rStar / 2) D := by
  intro P D rStar
  obtain ⟨hdMin, hdMax, hpos, hfin, _, _, _⟩ := uniformBool_hamming_nonvacuous_achievability
  have hexact : rateDistortionFunction P binaryHammingDistortion D =
      ENNReal.ofReal (Real.log 2 * rStar) :=
    uniformBool_hamming_rateDistortionFunction_eq (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrStar_pos : 0 < rStar := by
    have h0 : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.log 2 * rStar) := hexact ▸ hpos
    exact pos_of_mul_pos_right (ENNReal.ofReal_pos.mp h0) hlog2.le
  have hrStar_lt_one : rStar < 1 := by
    have hq_pos : 0 < Real.qaryEntropyBase 2 (1 / 4 : ℝ) :=
      Real.qaryEntropyBase_pos (by norm_num) (by norm_num) (by norm_num)
    dsimp [rStar]; linarith
  have htoReal :
      (rateDistortionFunction P binaryHammingDistortion D).toReal / Real.log 2 = rStar := by
    rw [hexact, ENNReal.toReal_ofReal (mul_nonneg hlog2.le hrStar_pos.le),
      mul_div_cancel_left₀ _ hlog2.ne']
  have hach_bnd : isAchievableBitsPointwise P binaryHammingDistortion rStar D := by
    simpa [htoReal] using
      rate_distortion_achievability_bits_at_boundary P binaryHammingDistortion D hfin
  have hach_one : isAchievableBitsPointwise P binaryHammingDistortion 1 D :=
    (rate_distortion_theorem_bits_of_ne_top P binaryHammingDistortion hfin 1).1
      (htoReal.symm ▸ hrStar_lt_one)
  have hnot_zero : ¬ isAchievableBitsPointwise P binaryHammingDistortion 0 D :=
    (rate_distortion_theorem_bits_of_ne_top P binaryHammingDistortion hfin 0).2.2
      (htoReal.symm ▸ hrStar_pos)
  have hnot_half : ¬ isAchievableBitsPointwise P binaryHammingDistortion (rStar / 2) D :=
    (rate_distortion_theorem_bits_of_ne_top P binaryHammingDistortion hfin (rStar / 2)).2.2
      (htoReal.symm ▸ half_lt_self hrStar_pos)
  exact ⟨hdMin, hdMax, hexact, hrStar_pos, hrStar_lt_one, hach_bnd, hach_one, hnot_zero, hnot_half⟩

end ConcreteWitness

end

end

end Papers.arxiv_2610_22404
