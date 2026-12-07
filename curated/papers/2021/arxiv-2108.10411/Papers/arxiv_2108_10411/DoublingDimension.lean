module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Oslandsbotn, Zeljko Kereta,
   Valeriya Naumova, Yoav Freund, Alexander Cloninger, "StreaMRAK a Streaming Multi-Resolution
   Adaptive Kernel Algorithm", arXiv:2108.10411 (v1), https://arxiv.org/abs/2108.10411. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Local Covering Numbers and Doubling Dimension (`StreaMRAK`)

This module formalizes the local ball-covering number `κ(A, x, r)` and the point and range
doubling dimensions `ddim(A, r)` and `ddim(A, I)` introduced in Andreas Oslandsbotn, Zeljko Kereta,
Valeriya Naumova, Yoav Freund, and Alexander Cloninger, *"StreaMRAK a Streaming Multi-Resolution
Adaptive Kernel Algorithm"* (`arXiv:2108.10411v1`), together with the Euclidean volume-packing
bound and cardinality bounds for separated sets in balls, all under standard Lean axioms.

## Main declarations

- **Ball coverings and covering number** (`IsBallCover`, `coveringNumber`):
  - `IsBallCover`, `isBallCover_def`, `isBallCover_iff`, `exists_isBallCover_euclidean`
  - `coveringNumber`, `coveringNumber_def`, `coveringNumber_le_card_of_isBallCover`,
    `exists_isBallCover_card_eq_coveringNumber`, `coveringNumber_pos`,
    `coveringNumber_pos_euclidean`, `coveringNumber_eq_one_of_subset_ball`,
    `coveringNumber_eq_one_of_dist_lt_half`
- **Point and range doubling dimensions** (`pointDoublingDim`, `rangeDoublingDim`):
  - `pointDoublingDim`, `pointDoublingDim_def`, `natPointDoublingDim`, `natPointDoublingDim_def`,
    `rangeDoublingDim`, `rangeDoublingDim_def`
  - `bddAbove_coveringNumber_finset`, `le_pointDoublingDim_of_mem`,
    `le_pointDoublingDim_of_mem_finset`, `pointDoublingDim_nonneg`,
    `pointDoublingDim_le_rangeDoublingDim`
- **Special cases of doubling dimension**:
  - `pointDoublingDim_eq_zero_of_subset_ball`, `pointDoublingDim_eq_zero_of_dist_lt_half`,
    `pointDoublingDim_eq_zero_of_large_radius`
  - `coveringNumber_le_five_pow_ambient`, `pointDoublingDim_le_ambient_mul_logb_five`,
    `bddAbove_pointDoublingDim_image_euclidean`
  - `pointDoublingDim_eq_zero_of_le_min_dist`, `rangeDoublingDim_eq_zero_of_lt_min_dist`
- **Separated-set packing and doubling-dimension cardinality bounds**:
  - `card_le_pow_of_separated_in_ball`
  - `two_pow_pointDoublingDim_sub_one_le_card`,
    `card_le_five_pow_dim_of_half_separated_in_ball`,
    `card_le_five_pow_doublingDim_of_dim_le`,
    `card_le_five_pow_doublingDim_dim_one`,
    `lemma_c1_counterexample_dim_one`
- **Two-dimensional square benchmark**:
  - `squareCorner`, `squareFinset`, `squareFinset_card`, `squareFinset_in_ball_and_separated`,
    `squareFinset_coveringNumber`, `squareFinset_pointDoublingDim`, `squareFinset_bounds`

## Source correspondence

Corresponds to `arXiv:2108.10411v1`:
- `manuscript.tex`, Section 1.1: `IsBallCover`,
  `exists_isBallCover_euclidean`, `coveringNumber`, `coveringNumber_def`,
  `coveringNumber_le_card_of_isBallCover`, `exists_isBallCover_card_eq_coveringNumber`,
  `coveringNumber_pos`, `coveringNumber_eq_one_of_subset_ball`.
- `manuscript.tex`, Section 1.1: `pointDoublingDim`,
  `natPointDoublingDim`, `rangeDoublingDim`, `le_pointDoublingDim_of_mem`,
  `pointDoublingDim_nonneg`, `pointDoublingDim_le_rangeDoublingDim`.
- `manuscript.tex`, Section 1.1 (special cases of doubling dimension, lines 56–58):
  `pointDoublingDim_eq_zero_of_large_radius`, `pointDoublingDim_le_ambient_mul_logb_five`,
  `rangeDoublingDim_eq_zero_of_lt_min_dist`.
- `Appendix.tex`, Appendix C:
  `card_le_pow_of_separated_in_ball`.
- `Appendix.tex`, Appendix C:
  `two_pow_pointDoublingDim_sub_one_le_card`,
  `card_le_five_pow_dim_of_half_separated_in_ball`,
  `card_le_five_pow_doublingDim_of_dim_le`,
  `card_le_five_pow_doublingDim_dim_one`,
  `lemma_c1_counterexample_dim_one`.

## Formalization Notes

One statement discrepancy in `Appendix.tex` (`arXiv:2108.10411v1`, Lemma C.1, lines 157–164) is
documented and witnessed here (see
`README.md#formalization-notes`, item 4): Lemma C.1's proof invokes Lemma C.5 at
$\delta = r / 2$, which establishes the ambient-dimension upper bound $|S| \le 5^D$
(`card_le_five_pow_dim_of_half_separated_in_ball`, and hence $|S| \le 5^{\mathrm{ddim}(S, r)}$
whenever $D \le \mathrm{ddim}(S, r)$, `card_le_five_pow_doublingDim_of_dim_le`, and unconditionally
for $D = 1$ under strict open-ball covering, `card_le_five_pow_doublingDim_dim_one`), whereas
replacing $5^D$ by $5^{\mathrm{ddim}(S, r)}$ fails at $D = 1$, $x_p = 0$, $r = 1$, and
$S = \{-1/2, 1/2\} \subset B(0, 1)$, where strict $(r / 2)$-separation and $\mathcal{F}(p) = 1$
hold (as well as pointwise closed-ball covering), yet `pointDoublingDim S 1 = 0` and
$|S| = 2 > 1 = 5^0$ (`lemma_c1_counterexample_dim_one`).
-/

@[expose] public section

namespace Papers.arxiv_2108_10411

open MeasureTheory Metric Real Set
open scoped ENNReal

/-! ### 1. Local ball coverings and covering number -/

section CoveringNumber

/-- A finite set `S` is an `(r / 2)`-ball cover of `Metric.ball x r` in `A` if every center in `S`
lies in `Metric.ball x r` and `A ∩ Metric.ball x r` is contained in the union of the open balls
`Metric.ball y (r / 2)` for `y ∈ S`. -/
def IsBallCover {E : Type*} [PseudoMetricSpace E] (A : Set E) (x : E) (r : ℝ)
    (S : Finset E) : Prop :=
  (∀ y ∈ S, y ∈ Metric.ball x r) ∧ A ∩ Metric.ball x r ⊆ ⋃ y ∈ S, Metric.ball y (r / 2)

/-- Definitional unfolding of `IsBallCover`. -/
lemma isBallCover_def {E : Type*} [PseudoMetricSpace E] (A : Set E) (x : E) (r : ℝ)
    (S : Finset E) :
    IsBallCover A x r S =
      ((∀ y ∈ S, y ∈ Metric.ball x r) ∧
        A ∩ Metric.ball x r ⊆ ⋃ y ∈ S, Metric.ball y (r / 2)) :=
  rfl

/-- Characterization of `IsBallCover`. -/
@[simp, grind =]
lemma isBallCover_iff {E : Type*} [PseudoMetricSpace E] {A : Set E} {x : E} {r : ℝ}
    {S : Finset E} :
    IsBallCover A x r S ↔
      (∀ y ∈ S, y ∈ Metric.ball x r) ∧
        A ∩ Metric.ball x r ⊆ ⋃ y ∈ S, Metric.ball y (r / 2) :=
  Iff.rfl

private lemma exists_isBallCover_of_properSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (A : Set E) (x : E) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset E, IsBallCover A x r S := by
  classical
  have hcov : Metric.closedBall x r ⊆ ⋃ y ∈ Metric.ball x r, Metric.ball y (r / 2) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    let y : E := x + (3 / 4 : ℝ) • (z - x)
    refine Set.mem_iUnion₂.mpr ⟨y, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hyx : y - x = (3 / 4 : ℝ) • (z - x) := add_sub_cancel_left x _
      rw [hyx, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]
      linarith
    · rw [Metric.mem_ball, dist_eq_norm]
      have hzy : z - y = (1 / 4 : ℝ) • (z - x) := by
        dsimp [y]
        rw [← sub_sub]
        module
      rw [hzy, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]
      linarith
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    (isCompact_closedBall x r).elim_finite_subcover_image
      (fun y _ ↦ Metric.isOpen_ball) hcov
  refine ⟨ht_fin.toFinset, fun y hy ↦ ht_sub (ht_fin.mem_toFinset.mp hy), ?_⟩
  intro z ⟨_, hzb⟩
  have hzc := ht_cov (Metric.ball_subset_closedBall hzb)
  simpa [ht_fin.mem_toFinset] using hzc

/-- Existence of a finite `(r / 2)`-ball cover of `Metric.ball x r` in any subset `A` of
`EuclideanSpace ℝ (Fin D)` for `r > 0`. -/
theorem exists_isBallCover_euclidean (D : ℕ) (A : Set (EuclideanSpace ℝ (Fin D)))
    (x : EuclideanSpace ℝ (Fin D)) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin D)), IsBallCover A x r S :=
  exists_isBallCover_of_properSpace A x hr

/-- The covering number `κ(A, x, r)` of `Metric.ball x r` in `A`: the minimum cardinality of a
finite `(r / 2)`-ball cover of `Metric.ball x r` in `A`. -/
noncomputable def coveringNumber {E : Type*} [PseudoMetricSpace E] (A : Set E) (x : E)
    (r : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset E, S.card = k ∧ IsBallCover A x r S}

/-- Definitional unfolding of `coveringNumber`. -/
theorem coveringNumber_def {E : Type*} [PseudoMetricSpace E] (A : Set E) (x : E) (r : ℝ) :
    coveringNumber A x r =
      sInf {k : ℕ | ∃ S : Finset E, S.card = k ∧ IsBallCover A x r S} :=
  rfl

/-- Any finite `(r / 2)`-ball cover `S` of `Metric.ball x r` in `A` bounds `coveringNumber A x r`
from above by `S.card`. -/
theorem coveringNumber_le_card_of_isBallCover {E : Type*} [PseudoMetricSpace E] {A : Set E}
    {x : E} {r : ℝ} {S : Finset E} (hS : IsBallCover A x r S) :
    coveringNumber A x r ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Whenever at least one finite `(r / 2)`-ball cover exists, there exists one whose cardinality
attains `coveringNumber A x r`. -/
theorem exists_isBallCover_card_eq_coveringNumber {E : Type*} [PseudoMetricSpace E]
    {A : Set E} {x : E} {r : ℝ} (h : ∃ S : Finset E, IsBallCover A x r S) :
    ∃ S : Finset E, S.card = coveringNumber A x r ∧ IsBallCover A x r S := by
  obtain ⟨S₀, hS₀⟩ := h
  let P : Set ℕ := {k : ℕ | ∃ S : Finset E, S.card = k ∧ IsBallCover A x r S}
  exact Nat.sInf_mem (s := P) ⟨S₀.card, S₀, rfl, hS₀⟩

/-- If `A ∩ Metric.ball x r` is nonempty and admits a finite `(r / 2)`-ball cover, then
`coveringNumber A x r` is strictly positive. -/
theorem coveringNumber_pos {E : Type*} [PseudoMetricSpace E] {A : Set E} {x : E} {r : ℝ}
    (hne : (A ∩ Metric.ball x r).Nonempty) (hex : ∃ S : Finset E, IsBallCover A x r S) :
    0 < coveringNumber A x r := by
  obtain ⟨S, hcard, _, hcov⟩ := exists_isBallCover_card_eq_coveringNumber hex
  obtain ⟨z, hz⟩ := hne
  obtain ⟨y, hyS, _⟩ := Set.mem_iUnion₂.mp (hcov hz)
  rw [← hcard]
  exact Finset.card_pos.mpr ⟨y, hyS⟩

/-- In `EuclideanSpace ℝ (Fin D)`, `coveringNumber A x r` is strictly positive whenever `0 < r`
and `A ∩ Metric.ball x r` is nonempty. -/
theorem coveringNumber_pos_euclidean (D : ℕ) {A : Set (EuclideanSpace ℝ (Fin D))}
    {x : EuclideanSpace ℝ (Fin D)} {r : ℝ} (hr : 0 < r)
    (hne : (A ∩ Metric.ball x r).Nonempty) :
    0 < coveringNumber A x r :=
  coveringNumber_pos hne (exists_isBallCover_euclidean D A x hr)

/-- If `0 < r`, `x ∈ A`, and `A ∩ Metric.ball x r ⊆ Metric.ball x (r / 2)`, then
`coveringNumber A x r = 1`. -/
theorem coveringNumber_eq_one_of_subset_ball {E : Type*} [PseudoMetricSpace E] {A : Set E}
    {x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ A)
    (hsub : A ∩ Metric.ball x r ⊆ Metric.ball x (r / 2)) :
    coveringNumber A x r = 1 := by
  have hcov : IsBallCover A x r {x} := by
    refine ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hy]
      exact Metric.mem_ball_self hr
    · exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_singleton_self x, hsub hz⟩
  have hle : coveringNumber A x r ≤ 1 :=
    (coveringNumber_le_card_of_isBallCover hcov).trans (by simp)
  have hpos : 0 < coveringNumber A x r :=
    coveringNumber_pos ⟨x, hx, Metric.mem_ball_self hr⟩ ⟨{x}, hcov⟩
  omega

/-- If `0 < r`, `x ∈ A`, and every point of `A` lies at distance `< r / 2` from `x`, then
`coveringNumber A x r = 1`. -/
theorem coveringNumber_eq_one_of_dist_lt_half {E : Type*} [PseudoMetricSpace E] {A : Set E}
    {x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ A) (hsmall : ∀ y ∈ A, dist y x < r / 2) :
    coveringNumber A x r = 1 :=
  coveringNumber_eq_one_of_subset_ball hr hx fun y ⟨hyA, _⟩ ↦ hsmall y hyA

end CoveringNumber

/-! ### 2. Point and range doubling dimensions -/

section DoublingDimension

/-- The point doubling dimension `ddim(A, r)` of a set `A` at radius `r`, defined as
`⌈log₂ (sup_{x ∈ A} κ(A, x, r))⌉`. -/
noncomputable def pointDoublingDim {E : Type*} [PseudoMetricSpace E] (A : Set E) (r : ℝ) : ℤ :=
  ⌈Real.logb 2 (sSup {k : ℝ | ∃ x ∈ A, (coveringNumber A x r : ℝ) = k})⌉

/-- Definitional unfolding of `pointDoublingDim`. -/
theorem pointDoublingDim_def {E : Type*} [PseudoMetricSpace E] (A : Set E) (r : ℝ) :
    pointDoublingDim A r =
      ⌈Real.logb 2 (sSup {k : ℝ | ∃ x ∈ A, (coveringNumber A x r : ℝ) = k})⌉ :=
  rfl

/-- The natural-number point doubling dimension `(pointDoublingDim A r).toNat`. -/
noncomputable def natPointDoublingDim {E : Type*} [PseudoMetricSpace E] (A : Set E) (r : ℝ) : ℕ :=
  (pointDoublingDim A r).toNat

/-- Definitional unfolding of `natPointDoublingDim`. -/
theorem natPointDoublingDim_def {E : Type*} [PseudoMetricSpace E] (A : Set E) (r : ℝ) :
    natPointDoublingDim A r = (pointDoublingDim A r).toNat :=
  rfl

/-- The range doubling dimension `ddim(A, I)` of a set `A` over a radius range `I`, defined as
`sup_{r ∈ I} ddim(A, r)`. -/
noncomputable def rangeDoublingDim {E : Type*} [PseudoMetricSpace E] (A : Set E) (I : Set ℝ) : ℤ :=
  sSup ((pointDoublingDim A) '' I)

/-- Definitional unfolding of `rangeDoublingDim`. -/
theorem rangeDoublingDim_def {E : Type*} [PseudoMetricSpace E] (A : Set E) (I : Set ℝ) :
    rangeDoublingDim A I = sSup ((pointDoublingDim A) '' I) :=
  rfl

/-- For any finite set `A : Finset E`, the set of real-cast covering numbers `{κ(A, x, r) | x ∈ A}`
is bounded above. -/
lemma bddAbove_coveringNumber_finset {E : Type*} [PseudoMetricSpace E] (A : Finset E) (r : ℝ) :
    BddAbove {k : ℝ | ∃ x ∈ (A : Set E), (coveringNumber (A : Set E) x r : ℝ) = k} := by
  refine ⟨((A.sup (fun x ↦ coveringNumber (A : Set E) x r) : ℕ) : ℝ), ?_⟩
  rintro k ⟨x, hx, rfl⟩
  exact Nat.cast_le.mpr (Finset.le_sup (f := fun x ↦ coveringNumber (A : Set E) x r) hx)

/-- If `{κ(A, y, r) | y ∈ A}` is bounded above and `x ∈ A`, then
`log₂ (κ(A, x, r)) ≤ pointDoublingDim A r`. -/
theorem le_pointDoublingDim_of_mem {E : Type*} [PseudoMetricSpace E] {A : Set E} {r : ℝ}
    (hbdd : BddAbove {k : ℝ | ∃ y ∈ A, (coveringNumber A y r : ℝ) = k}) {x : E} (hx : x ∈ A) :
    Real.logb 2 (coveringNumber A x r) ≤ (pointDoublingDim A r : ℝ) := by
  rw [pointDoublingDim_def]
  set K : Set ℝ := {k : ℝ | ∃ y ∈ A, (coveringNumber A y r : ℝ) = k}
  by_cases hzero : coveringNumber A x r = 0
  · rw [hzero, Nat.cast_zero, Real.logb_zero]
    by_cases hall : ∀ y ∈ A, coveringNumber A y r = 0
    · have hK : K = {0} := by
        ext k
        simp only [K, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨y, hy, rfl⟩
          simp [hall y hy]
        · rintro rfl
          exact ⟨x, hx, by simp [hzero]⟩
      rw [hK, csSup_singleton, Real.logb_zero, Int.ceil_zero, Int.cast_zero]
    · push Not at hall
      obtain ⟨y, hyA, hyne⟩ := hall
      have hy1 : (1 : ℝ) ≤ (coveringNumber A y r : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hyne
      have hsSup_ge : (1 : ℝ) ≤ sSup K := hy1.trans (le_csSup hbdd ⟨y, hyA, rfl⟩)
      have hlog_nonneg : 0 ≤ Real.logb 2 (sSup K) := by
        rw [← Real.logb_one (b := 2)]
        exact (Real.logb_le_logb (by norm_num) zero_lt_one (zero_lt_one.trans_le hsSup_ge)).mpr
          hsSup_ge
      exact hlog_nonneg.trans (Int.le_ceil _)
  · have hpos : (0 : ℝ) < (coveringNumber A x r : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hzero
    have hle : (coveringNumber A x r : ℝ) ≤ sSup K := le_csSup hbdd ⟨x, hx, rfl⟩
    exact ((Real.logb_le_logb (by norm_num) hpos (hpos.trans_le hle)).mpr hle).trans
      (Int.le_ceil _)

/-- For a finite set `A : Finset E` and `x ∈ A`, `log₂ (κ(A, x, r)) ≤ pointDoublingDim A r`. -/
theorem le_pointDoublingDim_of_mem_finset {E : Type*} [PseudoMetricSpace E] (A : Finset E)
    {r : ℝ} {x : E} (hx : x ∈ A) :
    Real.logb 2 (coveringNumber (A : Set E) x r) ≤
      (pointDoublingDim (A : Set E) r : ℝ) :=
  le_pointDoublingDim_of_mem (bddAbove_coveringNumber_finset A r) hx

/-- If `A` is nonempty, `0 < r`, and every `x ∈ A` admits a finite `(r / 2)`-ball cover of `A`,
then `0 ≤ pointDoublingDim A r`. -/
theorem pointDoublingDim_nonneg {E : Type*} [PseudoMetricSpace E] {A : Set E} (hA : A.Nonempty)
    {r : ℝ} (hr : 0 < r) (hex : ∀ x ∈ A, ∃ S : Finset E, IsBallCover A x r S) :
    0 ≤ pointDoublingDim A r := by
  rw [pointDoublingDim_def]
  set K : Set ℝ := {k : ℝ | ∃ x ∈ A, (coveringNumber A x r : ℝ) = k}
  by_cases hbdd : BddAbove K
  · obtain ⟨x₀, hx₀⟩ := hA
    have hcov_pos : 0 < coveringNumber A x₀ r :=
      coveringNumber_pos ⟨x₀, hx₀, Metric.mem_ball_self hr⟩ (hex x₀ hx₀)
    have h1 : (1 : ℝ) ≤ (coveringNumber A x₀ r : ℝ) := by exact_mod_cast hcov_pos
    have hsSup_ge : (1 : ℝ) ≤ sSup K := h1.trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
    have hlog : 0 ≤ Real.logb 2 (sSup K) := by
      rw [← Real.logb_one (b := 2)]
      exact (Real.logb_le_logb (by norm_num) zero_lt_one (zero_lt_one.trans_le hsSup_ge)).mpr
        hsSup_ge
    exact Int.ceil_nonneg hlog
  · rw [Real.sSup_of_not_bddAbove hbdd, Real.logb_zero, Int.ceil_zero]

/-- Monotonicity of `rangeDoublingDim`: for `r ∈ I`, `pointDoublingDim A r ≤ rangeDoublingDim A I`
whenever `(pointDoublingDim A) '' I` is bounded above. -/
theorem pointDoublingDim_le_rangeDoublingDim {E : Type*} [PseudoMetricSpace E] (A : Set E)
    {I : Set ℝ} (hbdd : BddAbove ((pointDoublingDim A) '' I)) {r : ℝ} (hr : r ∈ I) :
    pointDoublingDim A r ≤ rangeDoublingDim A I :=
  le_csSup hbdd ⟨r, hr, rfl⟩

end DoublingDimension

/-! ### 3. Separated-set packing bound (Lemma C.5) and ambient-dimension covering bound -/

section VolumePacking

/-- Volume-packing upper bound for separated points in a Euclidean ball: if `S` is a finite subset
of `Metric.ball x r` (`r > 0`) in `EuclideanSpace ℝ (Fin D)` with pairwise distances at least
`δ > 0`, then `S.card ≤ (2 * r / δ + 1) ^ D`. -/
theorem card_le_pow_of_separated_in_ball (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) {S : Finset (EuclideanSpace ℝ (Fin D))}
    (hball : ∀ y ∈ S, y ∈ Metric.ball x r)
    (hsep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ ≤ ‖y - z‖) :
    (S.card : ℝ) ≤ (2 * r / δ + 1) ^ D := by
  have hδ2 : 0 < δ / 2 := by positivity
  have hrδ : 0 < r + δ / 2 := by positivity
  have hdisj : (S : Set (EuclideanSpace ℝ (Fin D))).PairwiseDisjoint
      fun y ↦ Metric.ball y (δ / 2) := by
    intro y hy z hz hne
    refine Metric.ball_disjoint_ball ?_
    have hsep_yz := hsep y hy z hz hne
    rw [dist_eq_norm]
    linarith
  have hsub : (⋃ y ∈ S, Metric.ball y (δ / 2)) ⊆ Metric.ball x (r + δ / 2) := by
    intro w hw
    rcases Set.mem_iUnion₂.mp hw with ⟨y, hyS, hwy⟩
    rw [Metric.mem_ball] at hwy ⊢
    have hyx := Metric.mem_ball.mp (hball y hyS)
    linarith [dist_triangle w y x]
  have hvol : (∑ y ∈ S, volume (Metric.ball y (δ / 2))) ≤
      volume (Metric.ball x (r + δ / 2)) := by
    rw [← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
    exact measure_mono hsub
  have hvol_real : (∑ y ∈ S, volume (Metric.ball y (δ / 2))).toReal ≤
      (volume (Metric.ball x (r + δ / 2))).toReal :=
    ENNReal.toReal_mono measure_ball_lt_top.ne hvol
  rw [ENNReal.toReal_sum fun _ _ ↦ measure_ball_lt_top.ne] at hvol_real
  have hball_eq : ∀ z : EuclideanSpace ℝ (Fin D), ∀ ρ : ℝ, 0 < ρ →
      (volume (Metric.ball z ρ)).toReal =
        ρ ^ D * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1)).toReal := by
    intro z ρ hρ
    rw [Measure.addHaar_ball_of_pos volume z hρ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [finrank_euclideanSpace]
  simp_rw [hball_eq _ (δ / 2) hδ2, hball_eq x (r + δ / 2) hrδ,
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol_real
  have hv₀_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hle_real : (S.card : ℝ) * (δ / 2) ^ D ≤ (r + δ / 2) ^ D :=
    le_of_mul_le_mul_right hvol_real hv₀_pos
  calc (S.card : ℝ)
    _ ≤ (r + δ / 2) ^ D / (δ / 2) ^ D := (le_div_iff₀ (by positivity)).mpr hle_real
    _ = ((r + δ / 2) / (δ / 2)) ^ D := (div_pow _ _ D).symm
    _ = (2 * r / δ + 1) ^ D := by
      congr 1
      field_simp [hδ.ne']

/-- Any finite `(r / 2)`-separated subset `S` of `Metric.ball x_p r` (`r > 0`) in
`EuclideanSpace ℝ (Fin D)` has cardinality at most `5 ^ D`. -/
theorem card_le_five_pow_dim_of_half_separated_in_ball (D : ℕ)
    (x_p : EuclideanSpace ℝ (Fin D)) {r : ℝ} (hr : 0 < r)
    {S : Finset (EuclideanSpace ℝ (Fin D))}
    (hball : ∀ y ∈ S, y ∈ Metric.ball x_p r)
    (hsep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → r / 2 ≤ ‖y - z‖) :
    S.card ≤ 5 ^ D := by
  have hle := card_le_pow_of_separated_in_ball D x_p hr (half_pos hr) hball hsep
  have hfive : 2 * r / (r / 2) + 1 = 5 := by
    field_simp [hr.ne']
    ring
  rw [hfive] at hle
  exact_mod_cast hle

/-- In `EuclideanSpace ℝ (Fin D)`, the covering number `coveringNumber A x r` of any subset `A`
at any center `x` and radius `r > 0` is at most `5 ^ D`. -/
theorem coveringNumber_le_five_pow_ambient (D : ℕ) (A : Set (EuclideanSpace ℝ (Fin D)))
    (x : EuclideanSpace ℝ (Fin D)) {r : ℝ} (hr : 0 < r) :
    coveringNumber A x r ≤ 5 ^ D := by
  classical
  let P : Set ℕ :=
    {k : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin D)),
      (S : Set (EuclideanSpace ℝ (Fin D))) ⊆ A ∩ Metric.ball x r ∧
        (∀ y ∈ S, ∀ z ∈ S, y ≠ z → r / 2 ≤ ‖y - z‖) ∧ S.card = k}
  have hP_ne : P.Nonempty := ⟨0, ∅, by simp, by simp, rfl⟩
  have hP_bdd : BddAbove P := by
    refine ⟨5 ^ D, ?_⟩
    rintro k ⟨S, hS_sub, hS_sep, rfl⟩
    exact card_le_five_pow_dim_of_half_separated_in_ball D x hr
      (fun y hy ↦ (hS_sub hy).2) hS_sep
  obtain ⟨S, hS_sub, hS_sep, _⟩ := Nat.sSup_mem hP_ne hP_bdd
  have hcov : IsBallCover A x r S := by
    refine ⟨fun y hy ↦ (hS_sub hy).2, fun z hz ↦ ?_⟩
    by_contra hz_not
    have hz_not_mem : z ∉ S := fun hzS ↦
      hz_not (Set.mem_iUnion₂.mpr ⟨z, hzS, Metric.mem_ball_self (half_pos hr)⟩)
    have h_ins_sub : ((insert z S : Finset _) : Set (EuclideanSpace ℝ (Fin D))) ⊆
        A ∩ Metric.ball x r := by
      intro w hw
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hwS
      · exact hz
      · exact hS_sub hwS
    have h_ins_sep : ∀ a ∈ insert z S, ∀ b ∈ insert z S, a ≠ b → r / 2 ≤ ‖a - b‖ := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haS <;>
        rcases Finset.mem_insert.mp hb with rfl | hbS
      · exact absurd rfl hab
      · by_contra! hlt
        exact hz_not (Set.mem_iUnion₂.mpr ⟨b, hbS, by rwa [Metric.mem_ball, dist_eq_norm]⟩)
      · by_contra! hlt
        rw [norm_sub_rev] at hlt
        exact hz_not (Set.mem_iUnion₂.mpr ⟨a, haS, by rwa [Metric.mem_ball, dist_eq_norm]⟩)
      · exact hS_sep a haS b hbS hab
    have h_ins_mem : S.card + 1 ∈ P :=
      ⟨insert z S, h_ins_sub, h_ins_sep, Finset.card_insert_of_notMem hz_not_mem⟩
    have hle_sup : S.card + 1 ≤ sSup P := le_csSup hP_bdd h_ins_mem
    omega
  have hS_le : S.card ≤ 5 ^ D :=
    card_le_five_pow_dim_of_half_separated_in_ball D x hr (fun y hy ↦ (hS_sub hy).2) hS_sep
  exact (coveringNumber_le_card_of_isBallCover hcov).trans hS_le

end VolumePacking

/-! ### 4. Special cases of doubling dimension and Lemma C.1 -/

section SpecialCasesAndLemmaC1

/-- If `A` is nonempty, `0 < r`, and `A ∩ Metric.ball x r ⊆ Metric.ball x (r / 2)` for every
`x ∈ A`, then `coveringNumber A x r = 1` for all `x ∈ A` and `pointDoublingDim A r = 0`. -/
theorem pointDoublingDim_eq_zero_of_subset_ball {E : Type*} [PseudoMetricSpace E] {A : Set E}
    (hA : A.Nonempty) {r : ℝ} (hr : 0 < r)
    (hsub : ∀ x ∈ A, A ∩ Metric.ball x r ⊆ Metric.ball x (r / 2)) :
    (∀ x ∈ A, coveringNumber A x r = 1) ∧ pointDoublingDim A r = 0 := by
  have hcov : ∀ x ∈ A, coveringNumber A x r = 1 :=
    fun x hx ↦ coveringNumber_eq_one_of_subset_ball hr hx (hsub x hx)
  refine ⟨hcov, ?_⟩
  rw [pointDoublingDim_def]
  have hK : {k : ℝ | ∃ x ∈ A, (coveringNumber A x r : ℝ) = k} = {1} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [hcov x hx]
    · rintro rfl
      obtain ⟨x₀, hx₀⟩ := hA
      exact ⟨x₀, hx₀, by simp [hcov x₀ hx₀]⟩
  rw [hK, csSup_singleton, Real.logb_one, Int.ceil_zero]

/-- If `A` is nonempty, `0 < r`, and `dist y x < r / 2` for all `x, y ∈ A`, then
`coveringNumber A x r = 1` for all `x ∈ A` and `pointDoublingDim A r = 0`. -/
theorem pointDoublingDim_eq_zero_of_dist_lt_half {E : Type*} [PseudoMetricSpace E] {A : Set E}
    (hA : A.Nonempty) {r : ℝ} (hr : 0 < r) (hsmall : ∀ x ∈ A, ∀ y ∈ A, dist y x < r / 2) :
    (∀ x ∈ A, coveringNumber A x r = 1) ∧ pointDoublingDim A r = 0 :=
  pointDoublingDim_eq_zero_of_subset_ball hA hr fun x hx y ⟨hyA, _⟩ ↦ hsmall x hx y hyA

/-- For a nonempty bounded set `A` in `EuclideanSpace ℝ (Fin D)` and `r > 0` with
`2 * Metric.diam A < r`, `coveringNumber A x r = 1` for all `x ∈ A` and
`pointDoublingDim A r = 0 ≤ D`. -/
theorem pointDoublingDim_eq_zero_of_large_radius (D : ℕ) {A : Set (EuclideanSpace ℝ (Fin D))}
    (hA : A.Nonempty) (hbdd : Bornology.IsBounded A) {r : ℝ} (hr : 0 < r)
    (hdiam : 2 * Metric.diam A < r) :
    (∀ x ∈ A, coveringNumber A x r = 1) ∧ pointDoublingDim A r = 0 ∧
      pointDoublingDim A r ≤ (D : ℤ) := by
  have hsmall : ∀ x ∈ A, ∀ y ∈ A, dist y x < r / 2 := fun x hx y hy ↦
    (Metric.dist_le_diam_of_mem hbdd hy hx).trans_lt (by linarith)
  obtain ⟨hcov, hdim⟩ := pointDoublingDim_eq_zero_of_dist_lt_half hA hr hsmall
  exact ⟨hcov, hdim, hdim ▸ Nat.cast_nonneg D⟩

/-- For any nonempty set `A` in `EuclideanSpace ℝ (Fin D)` and `0 < r`,
`pointDoublingDim A r ≤ ⌈D * log₂ 5⌉`. -/
theorem pointDoublingDim_le_ambient_mul_logb_five (D : ℕ) {A : Set (EuclideanSpace ℝ (Fin D))}
    (hA : A.Nonempty) {r : ℝ} (hr : 0 < r) :
    pointDoublingDim A r ≤ ⌈(D : ℝ) * Real.logb 2 5⌉ := by
  rw [pointDoublingDim_def]
  set K : Set ℝ := {k : ℝ | ∃ x ∈ A, (coveringNumber A x r : ℝ) = k}
  obtain ⟨x₀, hx₀⟩ := hA
  have hK_ne : K.Nonempty := ⟨(coveringNumber A x₀ r : ℝ), x₀, hx₀, rfl⟩
  have hK_bdd : BddAbove K := by
    refine ⟨(5 : ℝ) ^ D, ?_⟩
    rintro k ⟨x, _, rfl⟩
    exact_mod_cast coveringNumber_le_five_pow_ambient D A x hr
  have h1 : (1 : ℝ) ≤ (coveringNumber A x₀ r : ℝ) := by
    exact_mod_cast coveringNumber_pos_euclidean D hr ⟨x₀, hx₀, Metric.mem_ball_self hr⟩
  have hsSup_pos : 0 < sSup K :=
    zero_lt_one.trans_le (h1.trans (le_csSup hK_bdd ⟨x₀, hx₀, rfl⟩))
  have hsSup_le : sSup K ≤ (5 : ℝ) ^ D := by
    refine csSup_le hK_ne ?_
    rintro k ⟨x, _, rfl⟩
    exact_mod_cast coveringNumber_le_five_pow_ambient D A x hr
  have hlog : Real.logb 2 (sSup K) ≤ (D : ℝ) * Real.logb 2 5 := by
    calc Real.logb 2 (sSup K)
      _ ≤ Real.logb 2 ((5 : ℝ) ^ D) :=
        (Real.logb_le_logb (by norm_num) hsSup_pos (by positivity)).mpr hsSup_le
      _ = (D : ℝ) * Real.logb 2 5 := Real.logb_pow 2 5 D
  exact Int.ceil_mono hlog

/-- For any set `A` in `EuclideanSpace ℝ (Fin D)` and any range `I ⊆ Set.Ioi 0`, the image
`(pointDoublingDim A) '' I` is bounded above. -/
lemma bddAbove_pointDoublingDim_image_euclidean (D : ℕ) (A : Set (EuclideanSpace ℝ (Fin D)))
    {I : Set ℝ} (hI : I ⊆ Set.Ioi 0) :
    BddAbove ((pointDoublingDim A) '' I) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · refine ⟨0, ?_⟩
    rintro _ ⟨r, _, rfl⟩
    simp [pointDoublingDim_def]
  · refine ⟨⌈(D : ℝ) * Real.logb 2 5⌉, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact pointDoublingDim_le_ambient_mul_logb_five D hA (hI hr)

/-- If `A : Finset E` is nonempty with pairwise separation at least `r₀`, then for every
`r ∈ Set.Ioc 0 r₀`, `pointDoublingDim (A : Set E) r = 0`. -/
theorem pointDoublingDim_eq_zero_of_le_min_dist {E : Type*} [PseudoMetricSpace E]
    {A : Finset E} (hA : A.Nonempty) {r₀ : ℝ}
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r₀ ≤ dist x y) {r : ℝ} (hr : r ∈ Set.Ioc 0 r₀) :
    pointDoublingDim (A : Set E) r = 0 := by
  have hA' : (A : Set E).Nonempty := Finset.coe_nonempty.mpr hA
  refine (pointDoublingDim_eq_zero_of_subset_ball hA' hr.1 ?_).2
  intro x hx y ⟨hyA, hyb⟩
  have hyx_eq : y = x := by
    by_contra hne
    have h1 := hsep y (Finset.mem_coe.mp hyA) x (Finset.mem_coe.mp hx) hne
    have h2 := Metric.mem_ball.mp hyb
    linarith [hr.2]
  rw [hyx_eq]
  exact Metric.mem_ball_self (half_pos hr.1)

/-- If `A : Finset E` is nonempty with pairwise separation at least `r₀ > 0`, then for every
`r ∈ Set.Ioc 0 r₀`, `pointDoublingDim (A : Set E) r = 0`, and
`rangeDoublingDim (A : Set E) (Set.Ioc 0 r₀) = 0`. -/
theorem rangeDoublingDim_eq_zero_of_lt_min_dist {E : Type*} [PseudoMetricSpace E]
    {A : Finset E} (hA : A.Nonempty) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r₀ ≤ dist x y) :
    (∀ r ∈ Set.Ioc 0 r₀, pointDoublingDim (A : Set E) r = 0) ∧
      rangeDoublingDim (A : Set E) (Set.Ioc 0 r₀) = 0 := by
  have hpt : ∀ r ∈ Set.Ioc 0 r₀, pointDoublingDim (A : Set E) r = 0 :=
    fun r hr ↦ pointDoublingDim_eq_zero_of_le_min_dist hA hsep hr
  refine ⟨hpt, ?_⟩
  rw [rangeDoublingDim_def]
  have himg : (pointDoublingDim (A : Set E)) '' Set.Ioc 0 r₀ = {0} := by
    ext d
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hpt r hr
    · rintro rfl
      exact ⟨r₀, Set.right_mem_Ioc.mpr hr₀, hpt r₀ (Set.right_mem_Ioc.mpr hr₀)⟩
  rw [himg, csSup_singleton]

/-- Doubling-dimension cardinality lower bound: for any nonempty finite set `S` in
`EuclideanSpace ℝ (Fin D)` and `r > 0`, `2 ^ (pointDoublingDim S r - 1) ≤ S.card` (both in `ℝ` and
in `ℕ`). -/
theorem two_pow_pointDoublingDim_sub_one_le_card (D : ℕ)
    {S : Finset (EuclideanSpace ℝ (Fin D))} (hS : S.Nonempty) {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ ((pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin D))) r : ℝ) - 1) ≤
      (S.card : ℝ) ∧
      2 ^ ((pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin D))) r).toNat - 1) ≤ S.card := by
  classical
  have hcov_le : ∀ x ∈ S, coveringNumber (S : Set (EuclideanSpace ℝ (Fin D))) x r ≤ S.card := by
    intro x hx
    let T := S.filter (fun y ↦ y ∈ Metric.ball x r)
    have hT : IsBallCover (S : Set (EuclideanSpace ℝ (Fin D))) x r T := by
      refine ⟨fun y hy ↦ (Finset.mem_filter.mp hy).2, fun z ⟨hzS, hzb⟩ ↦ ?_⟩
      exact Set.mem_iUnion₂.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hzS, hzb⟩,
        Metric.mem_ball_self (half_pos hr)⟩
    exact (coveringNumber_le_card_of_isBallCover hT).trans (Finset.card_filter_le _ _)
  set K : Set ℝ :=
    {k : ℝ | ∃ x ∈ (S : Set (EuclideanSpace ℝ (Fin D))),
      (coveringNumber (S : Set (EuclideanSpace ℝ (Fin D))) x r : ℝ) = k}
  have hK_bdd : BddAbove K := bddAbove_coveringNumber_finset S r
  have ⟨x₀, hx₀⟩ := hS
  have hK_ne : K.Nonempty := ⟨_, x₀, Finset.mem_coe.mpr hx₀, rfl⟩
  have h1 : (1 : ℝ) ≤ (coveringNumber (S : Set (EuclideanSpace ℝ (Fin D))) x₀ r : ℝ) := by
    exact_mod_cast coveringNumber_pos_euclidean D hr
      ⟨x₀, Finset.mem_coe.mpr hx₀, Metric.mem_ball_self hr⟩
  have hsSup_ge : (1 : ℝ) ≤ sSup K :=
    h1.trans (le_csSup hK_bdd ⟨x₀, Finset.mem_coe.mpr hx₀, rfl⟩)
  have hsSup_le : sSup K ≤ (S.card : ℝ) := by
    refine csSup_le hK_ne ?_
    rintro k ⟨x, hx, rfl⟩
    exact Nat.cast_le.mpr (hcov_le x (Finset.mem_coe.mp hx))
  set d : ℤ := pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin D))) r
  have hd_nonneg : 0 ≤ d := pointDoublingDim_nonneg (Finset.coe_nonempty.mpr hS) hr
    (fun x _ ↦ exists_isBallCover_euclidean D _ x hr)
  have hlt_ceil : (d : ℝ) - 1 < Real.logb 2 (sSup K) := by
    by_contra! hle
    have hle_int : Real.logb 2 (sSup K) ≤ ((d - 1 : ℤ) : ℝ) := by
      push_cast
      exact hle
    have hceil : ⌈Real.logb 2 (sSup K)⌉ ≤ d - 1 := Int.ceil_le.mpr hle_int
    change d ≤ d - 1 at hceil
    omega
  have hreal : (2 : ℝ) ^ ((d : ℝ) - 1) ≤ (S.card : ℝ) := by
    calc (2 : ℝ) ^ ((d : ℝ) - 1)
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (sSup K)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlt_ceil.le
      _ = sSup K := Real.rpow_logb zero_lt_two (by norm_num) (zero_lt_one.trans_le hsSup_ge)
      _ ≤ (S.card : ℝ) := hsSup_le
  refine ⟨hreal, ?_⟩
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · rw [← hd0]
    simpa using hS.card_pos
  · have hd1 : (1 : ℤ) ≤ d := hd_pos
    have htoNat : 1 ≤ d.toNat := by omega
    have htoNat_eq : (d.toNat : ℝ) = (d : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hd_nonneg
    have hcast : ((d.toNat - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub htoNat, Nat.cast_one, htoNat_eq]
    have hnat_real : ((2 ^ (d.toNat - 1) : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, hcast]
      exact hreal
    exact Nat.cast_le.mp hnat_real

private lemma dist_euclidean_fin_one (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.dist_eq, abs_abs]

/-- One-dimensional full open-ball covering bound: for `D = 1`, if `S` is a finite
`(r / 2)`-separated subset of `Metric.ball x_p r` (`r > 0`) such that
`Metric.ball x_p r ⊆ ⋃ y ∈ S, Metric.ball y (r / 2)`, then
`1 ≤ (pointDoublingDim S r).toNat` and `S.card ≤ 5 ^ (pointDoublingDim S r).toNat`. -/
theorem card_le_five_pow_doublingDim_dim_one (x_p : EuclideanSpace ℝ (Fin 1)) {r : ℝ}
    (hr : 0 < r) {S : Finset (EuclideanSpace ℝ (Fin 1))}
    (hball : ∀ y ∈ S, y ∈ Metric.ball x_p r)
    (hsep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → r / 2 ≤ ‖y - z‖)
    (hcov : Metric.ball x_p r ⊆ ⋃ y ∈ S, Metric.ball y (r / 2)) :
    1 ≤ (pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) r).toNat ∧
      S.card ≤ 5 ^ (pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) r).toNat := by
  have hS_ne : S.Nonempty := by
    obtain ⟨y₀, hy₀, _⟩ := Set.mem_iUnion₂.mp (hcov (Metric.mem_ball_self hr))
    exact ⟨y₀, hy₀⟩
  obtain ⟨s₁, hs₁, hs₁_min⟩ :=
    Finset.exists_min_image S (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) hS_ne
  have hs₁_ball : |s₁ 0 - x_p 0| < r := by
    simpa [Metric.mem_ball, dist_euclidean_fin_one] using hball s₁ hs₁
  have hs₁_le : s₁ 0 ≤ x_p 0 - r / 2 := by
    by_contra! hlt
    let δ₀ : ℝ := min (r / 2) (s₁ 0 - (x_p 0 - r / 2))
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr) (by linarith)
    have hδ₀_le1 : δ₀ ≤ r / 2 := min_le_left _ _
    have hδ₀_le2 : δ₀ ≤ s₁ 0 - (x_p 0 - r / 2) := min_le_right _ _
    let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ x_p 0 - r + δ₀ / 2)
    have hw_ball : w ∈ Metric.ball x_p r := by
      rw [Metric.mem_ball, dist_euclidean_fin_one]
      have hw0 : w 0 = x_p 0 - r + δ₀ / 2 := rfl
      rw [hw0, abs_lt]
      constructor <;> linarith
    obtain ⟨y, hyS, hwy⟩ := Set.mem_iUnion₂.mp (hcov hw_ball)
    rw [Metric.mem_ball, dist_euclidean_fin_one, abs_lt] at hwy
    have hw0 : w 0 = x_p 0 - r + δ₀ / 2 := rfl
    have hy_min : s₁ 0 ≤ y 0 := hs₁_min y hyS
    linarith
  let w₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ s₁ 0 + r / 2)
  have hw₁_ball : w₁ ∈ Metric.ball x_p r := by
    rw [Metric.mem_ball, dist_euclidean_fin_one]
    have hw₁0 : w₁ 0 = s₁ 0 + r / 2 := rfl
    rw [hw₁0, abs_lt]
    rw [abs_lt] at hs₁_ball
    constructor <;> linarith
  obtain ⟨s₂, hs₂, hw₁_cov⟩ := Set.mem_iUnion₂.mp (hcov hw₁_ball)
  rw [Metric.mem_ball, dist_euclidean_fin_one, abs_lt] at hw₁_cov
  have hw₁0 : w₁ 0 = s₁ 0 + r / 2 := rfl
  have hs₁₂_lt : s₁ 0 < s₂ 0 := by linarith
  have hs₂_ub : s₂ 0 < s₁ 0 + r := by linarith
  have hs₁₂_sep : r / 2 ≤ s₂ 0 - s₁ 0 := by
    have h := hsep s₁ hs₁ s₂ hs₂ (fun heq ↦ hs₁₂_lt.ne (congrArg (fun v ↦ v 0) heq))
    rw [← dist_eq_norm, dist_euclidean_fin_one, abs_of_neg (by linarith)] at h
    linarith
  let w₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ s₂ 0 + r / 2)
  have hw₂_ball : w₂ ∈ Metric.ball x_p r := by
    rw [Metric.mem_ball, dist_euclidean_fin_one]
    have hw₂0 : w₂ 0 = s₂ 0 + r / 2 := rfl
    rw [hw₂0, abs_lt]
    rw [abs_lt] at hs₁_ball
    constructor <;> linarith
  obtain ⟨s₃, hs₃, hw₂_cov⟩ := Set.mem_iUnion₂.mp (hcov hw₂_ball)
  rw [Metric.mem_ball, dist_euclidean_fin_one, abs_lt] at hw₂_cov
  have hw₂0 : w₂ 0 = s₂ 0 + r / 2 := rfl
  have hs₂₃_lt : s₂ 0 < s₃ 0 := by linarith
  have hs₃_ub : s₃ 0 < s₂ 0 + r := by linarith
  have hs₂₃_sep : r / 2 ≤ s₃ 0 - s₂ 0 := by
    have h := hsep s₂ hs₂ s₃ hs₃ (fun heq ↦ hs₂₃_lt.ne (congrArg (fun v ↦ v 0) heq))
    rw [← dist_eq_norm, dist_euclidean_fin_one, abs_of_neg (by linarith)] at h
    linarith
  obtain ⟨T, hT_card, _, hT_cov⟩ :=
    exists_isBallCover_card_eq_coveringNumber
      (exists_isBallCover_euclidean 1 (S : Set (EuclideanSpace ℝ (Fin 1))) s₂ hr)
  have hs₁_in : s₁ ∈ (S : Set (EuclideanSpace ℝ (Fin 1))) ∩ Metric.ball s₂ r := by
    refine ⟨Finset.mem_coe.mpr hs₁, ?_⟩
    rw [Metric.mem_ball, dist_euclidean_fin_one, abs_of_neg (by linarith)]
    linarith
  have hs₃_in : s₃ ∈ (S : Set (EuclideanSpace ℝ (Fin 1))) ∩ Metric.ball s₂ r := by
    refine ⟨Finset.mem_coe.mpr hs₃, ?_⟩
    rw [Metric.mem_ball, dist_euclidean_fin_one, abs_of_pos (by linarith)]
    linarith
  obtain ⟨c₁, hc₁T, hs₁c₁⟩ := Set.mem_iUnion₂.mp (hT_cov hs₁_in)
  obtain ⟨c₃, hc₃T, hs₃c₃⟩ := Set.mem_iUnion₂.mp (hT_cov hs₃_in)
  have hc_ne : c₁ ≠ c₃ := by
    rintro rfl
    rw [Metric.mem_ball] at hs₁c₁ hs₃c₃
    have htri : dist s₁ s₃ ≤ dist s₁ c₁ + dist c₁ s₃ := dist_triangle s₁ c₁ s₃
    rw [dist_comm c₁ s₃] at htri
    have hd13 : r ≤ dist s₁ s₃ := by
      rw [dist_euclidean_fin_one, abs_of_neg (by linarith)]
      linarith
    linarith
  have hT_ge2 : 2 ≤ coveringNumber (S : Set (EuclideanSpace ℝ (Fin 1))) s₂ r := by
    rw [← hT_card]
    exact Finset.one_lt_card.mpr ⟨c₁, hc₁T, c₃, hc₃T, hc_ne⟩
  have hlog_ge1 : (1 : ℝ) ≤ (pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) r : ℝ) := by
    have h2 : (2 : ℝ) ≤ (coveringNumber (S : Set (EuclideanSpace ℝ (Fin 1))) s₂ r : ℝ) := by
      exact_mod_cast hT_ge2
    calc (1 : ℝ)
      _ = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (coveringNumber (S : Set (EuclideanSpace ℝ (Fin 1))) s₂ r) :=
        (Real.logb_le_logb (by norm_num) zero_lt_two (zero_lt_two.trans_le h2)).mpr h2
      _ ≤ (pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) r : ℝ) :=
        le_pointDoublingDim_of_mem_finset S hs₂
  have hdim_ge1 : (1 : ℤ) ≤ pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) r := by
    exact_mod_cast hlog_ge1
  have htoNat_ge1 : 1 ≤ (pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) r).toNat := by
    omega
  refine ⟨htoNat_ge1, ?_⟩
  calc S.card
    _ ≤ 5 ^ 1 := card_le_five_pow_dim_of_half_separated_in_ball 1 x_p hr hball hsep
    _ ≤ 5 ^ (pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) r).toNat :=
      Nat.pow_le_pow_right (by norm_num) htoNat_ge1

/-- Whenever the ambient dimension `D` does not exceed `(pointDoublingDim S r).toNat`, any finite
`(r / 2)`-separated subset `S` of `Metric.ball x_p r` (`r > 0`) in `EuclideanSpace ℝ (Fin D)`
satisfies `S.card ≤ 5 ^ (pointDoublingDim S r).toNat`. -/
theorem card_le_five_pow_doublingDim_of_dim_le (D : ℕ)
    (x_p : EuclideanSpace ℝ (Fin D)) {r : ℝ} (hr : 0 < r)
    {S : Finset (EuclideanSpace ℝ (Fin D))}
    (hball : ∀ y ∈ S, y ∈ Metric.ball x_p r)
    (hsep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → r / 2 ≤ ‖y - z‖)
    (hdim : D ≤ (pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin D))) r).toNat) :
    S.card ≤ 5 ^ (pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin D))) r).toNat :=
  (card_le_five_pow_dim_of_half_separated_in_ball D x_p hr hball hsep).trans
    (Nat.pow_le_pow_right (by norm_num) hdim)

/-- **Counterexample to the `5^ddim` cardinality upper bound under measure-one covering**: for
`D = 1`, `x_p = 0`, `r = 1`, and `S = {-1/2, 1/2} ⊂ B(0, 1)`, `S` is strictly `(r / 2)`-separated,
its open `(r / 2)`-balls cover `B(0, 1)` up to `{0}` of Lebesgue measure zero, and its closed
`(r / 2)`-balls cover `closedBall 0 1` pointwise while a single closed `(r / 2)`-ball centered at
`0` covers `S`, yet `pointDoublingDim S 1 = 0` and `S.card = 2 > 1 = 5 ^ 0`. -/
theorem lemma_c1_counterexample_dim_one :
    let x_p : EuclideanSpace ℝ (Fin 1) := 0
    let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 / 2 : ℝ))
    let p₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    let S : Finset (EuclideanSpace ℝ (Fin 1)) := {p₁, p₂}
    (∀ y ∈ S, y ∈ Metric.ball x_p 1) ∧
    (∀ y ∈ S, ∀ z ∈ S, y ≠ z → (1 : ℝ) / 2 < ‖y - z‖) ∧
    MeasureTheory.volume
      (Metric.ball x_p 1 \ ⋃ y ∈ S, Metric.ball y ((1 : ℝ) / 2)) = 0 ∧
    Metric.closedBall x_p 1 ⊆ ⋃ y ∈ S, Metric.closedBall y ((1 : ℝ) / 2) ∧
    (S : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Metric.closedBall x_p ((1 : ℝ) / 2) ∧
    pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) 1 = 0 ∧
    5 ^ (pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) 1).toNat < S.card := by
  intro x_p p₁ p₂ S
  have hp12_ne : p₁ ≠ p₂ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    dsimp only [p₁, p₂] at h0
    norm_num at h0
  have hcard : S.card = 2 := by
    simp [S, hp12_ne]
  have hp1_ball : p₁ ∈ Metric.ball x_p 1 := by
    rw [Metric.mem_ball, dist_euclidean_fin_one]
    dsimp only [p₁, x_p]
    norm_num
  have hp2_ball : p₂ ∈ Metric.ball x_p 1 := by
    rw [Metric.mem_ball, dist_euclidean_fin_one]
    dsimp only [p₂, x_p]
    norm_num
  have hdist12 : ‖p₁ - p₂‖ = 1 := by
    rw [← dist_eq_norm, dist_euclidean_fin_one]
    dsimp only [p₁, p₂]
    norm_num
  have hball : ∀ y ∈ S, y ∈ Metric.ball x_p 1 := by
    intro y hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hsep_strict : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → (1 : ℝ) / 2 < ‖y - z‖ := by
    intro y hy z hz hyz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact False.elim (hyz rfl)
    · rw [hdist12]; norm_num
    · rw [norm_sub_rev, hdist12]; norm_num
    · exact False.elim (hyz rfl)
  have hdiff_sub :
      (Metric.ball x_p 1 \ ⋃ y ∈ S, Metric.ball y ((1 : ℝ) / 2)) ⊆ {x_p} := by
    intro w ⟨hw_ball, hw_not⟩
    rw [Metric.mem_ball, dist_euclidean_fin_one] at hw_ball
    have hxp0 : x_p 0 = 0 := rfl
    rw [hxp0, sub_zero] at hw_ball
    rw [Set.mem_singleton_iff]
    ext i
    fin_cases i
    change w 0 = 0
    by_contra hw0
    rcases lt_or_gt_of_ne hw0 with hneg | hpos
    · apply hw_not
      refine Set.mem_iUnion₂.mpr ⟨p₁, by simp [S], ?_⟩
      rw [Metric.mem_ball, dist_euclidean_fin_one]
      dsimp only [p₁]
      rw [abs_lt] at hw_ball ⊢
      constructor <;> linarith
    · apply hw_not
      refine Set.mem_iUnion₂.mpr ⟨p₂, by simp [S], ?_⟩
      rw [Metric.mem_ball, dist_euclidean_fin_one]
      dsimp only [p₂]
      rw [abs_lt] at hw_ball ⊢
      constructor <;> linarith
  have hvol_zero :
      MeasureTheory.volume
        (Metric.ball x_p 1 \ ⋃ y ∈ S, Metric.ball y ((1 : ℝ) / 2)) = 0 :=
    MeasureTheory.measure_mono_null hdiff_sub (MeasureTheory.measure_singleton x_p)
  have hclosed_cov : Metric.closedBall x_p 1 ⊆ ⋃ y ∈ S, Metric.closedBall y ((1 : ℝ) / 2) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_euclidean_fin_one] at hw
    have hxp0 : x_p 0 = 0 := rfl
    rw [hxp0, sub_zero, abs_le] at hw
    rcases le_or_gt (w 0) 0 with hle | hgt
    · refine Set.mem_iUnion₂.mpr ⟨p₁, by simp [S], ?_⟩
      rw [Metric.mem_closedBall, dist_euclidean_fin_one]
      dsimp only [p₁]
      rw [abs_le]
      constructor <;> linarith
    · refine Set.mem_iUnion₂.mpr ⟨p₂, by simp [S], ?_⟩
      rw [Metric.mem_closedBall, dist_euclidean_fin_one]
      dsimp only [p₂]
      rw [abs_le]
      constructor <;> linarith
  have hclosed_single : (S : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      Metric.closedBall x_p ((1 : ℝ) / 2) := by
    intro y hy
    have hy' : y ∈ S := Finset.mem_coe.mp hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy'
    rcases hy' with rfl | rfl <;>
    · rw [Metric.mem_closedBall, dist_euclidean_fin_one]
      dsimp only [p₁, p₂, x_p]
      norm_num
  have hS_ne : (S : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := ⟨p₁, by simp [S]⟩
  have hddim : pointDoublingDim (S : Set (EuclideanSpace ℝ (Fin 1))) 1 = 0 := by
    refine (pointDoublingDim_eq_zero_of_subset_ball hS_ne zero_lt_one ?_).2
    intro y hy z ⟨hzS, hzy⟩
    have hy' : y ∈ S := Finset.mem_coe.mp hy
    have hz' : z ∈ S := Finset.mem_coe.mp hzS
    by_cases hzy_eq : z = y
    · rw [hzy_eq]
      exact Metric.mem_ball_self (by norm_num)
    · exfalso
      have h1 : (1 : ℝ) ≤ ‖z - y‖ := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy' hz'
        rcases hz' with rfl | rfl <;> rcases hy' with rfl | rfl
        · exact False.elim (hzy_eq rfl)
        · rw [hdist12]
        · rw [norm_sub_rev, hdist12]
        · exact False.elim (hzy_eq rfl)
      rw [Metric.mem_ball, dist_eq_norm] at hzy
      linarith
  refine ⟨hball, hsep_strict, hvol_zero, hclosed_cov, hclosed_single, hddim, ?_⟩
  rw [hddim, hcard]
  norm_num

end SpecialCasesAndLemmaC1

/-! ### 5. Two-dimensional square configuration benchmark -/

section SquareBenchmark

/-- Corner `(s₁, s₂)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def squareCorner (s₁ s₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s₁, s₂]

/-- The four corners `(±1, ±1)` of the square `[-1, 1]²` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def squareFinset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  by
    classical
    exact {squareCorner 1 1, squareCorner (-1) 1, squareCorner (-1) (-1), squareCorner 1 (-1)}

private lemma squareCorner_apply_zero (s₁ s₂ : ℝ) : squareCorner s₁ s₂ 0 = s₁ := rfl

private lemma squareCorner_apply_one (s₁ s₂ : ℝ) : squareCorner s₁ s₂ 1 = s₂ := rfl

private lemma squareCorner_eq_iff {a₁ a₂ b₁ b₂ : ℝ} :
    squareCorner a₁ a₂ = squareCorner b₁ b₂ ↔ a₁ = b₁ ∧ a₂ = b₂ := by
  constructor
  · intro h
    exact ⟨congrArg (fun v ↦ v 0) h, congrArg (fun v ↦ v 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma dist_sq_euclidean_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma dist_sq_squareCorner (a₁ a₂ b₁ b₂ : ℝ) :
    dist (squareCorner a₁ a₂) (squareCorner b₁ b₂) ^ 2 = (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 := by
  rw [dist_sq_euclidean_fin_two, squareCorner_apply_zero, squareCorner_apply_zero,
    squareCorner_apply_one, squareCorner_apply_one]

/-- The four-corner square `squareFinset` has cardinality `4`. -/
theorem squareFinset_card : squareFinset.card = 4 := by
  classical
  dsimp [squareFinset]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [squareCorner_eq_iff] <;> norm_num

private lemma mem_squareFinset_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ squareFinset ↔
      x = squareCorner 1 1 ∨ x = squareCorner (-1) 1 ∨
        x = squareCorner (-1) (-1) ∨ x = squareCorner 1 (-1) := by
  classical
  dsimp [squareFinset]
  simp

private lemma squareCorner_mem_squareFinset_of_sq_eq_one {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1)
    (hs₂ : s₂ ^ 2 = 1) : squareCorner s₁ s₂ ∈ squareFinset := by
  rw [mem_squareFinset_iff]
  rcases sq_eq_one_iff.mp hs₁ with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hs₂ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- Every corner of `squareFinset` lies in `Metric.ball 0 (5 / 2)` and distinct corners have
pairwise distance at least `5 / 4` (in fact at least `2`). -/
theorem squareFinset_in_ball_and_separated :
    (∀ y ∈ squareFinset, y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2)) ∧
      (∀ y ∈ squareFinset, ∀ z ∈ squareFinset, y ≠ z → 5 / 4 ≤ ‖y - z‖) := by
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) = squareCorner 0 0 := by
    ext i
    fin_cases i <;> rfl
  constructor
  · intro y hy
    rw [Metric.mem_ball, hzero, ← sq_lt_sq₀ dist_nonneg (by norm_num)]
    rcases mem_squareFinset_iff.mp hy with rfl | rfl | rfl | rfl <;>
      rw [dist_sq_squareCorner] <;> norm_num
  · intro y hy z hz hne
    rw [← dist_eq_norm, ← sq_le_sq₀ (by norm_num) dist_nonneg]
    rcases mem_squareFinset_iff.mp hy with rfl | rfl | rfl | rfl <;>
      rcases mem_squareFinset_iff.mp hz with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [dist_sq_squareCorner]; norm_num
    · rw [dist_sq_squareCorner]; norm_num
    · rw [dist_sq_squareCorner]; norm_num
    · rw [dist_sq_squareCorner]; norm_num
    · exact absurd rfl hne
    · rw [dist_sq_squareCorner]; norm_num
    · rw [dist_sq_squareCorner]; norm_num
    · rw [dist_sq_squareCorner]; norm_num
    · rw [dist_sq_squareCorner]; norm_num
    · exact absurd rfl hne
    · rw [dist_sq_squareCorner]; norm_num
    · rw [dist_sq_squareCorner]; norm_num
    · rw [dist_sq_squareCorner]; norm_num
    · rw [dist_sq_squareCorner]; norm_num
    · exact absurd rfl hne

private lemma coveringNumber_squareCorner {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    coveringNumber (squareFinset : Set (EuclideanSpace ℝ (Fin 2))) (squareCorner s₁ s₂)
      (5 / 2) = 2 := by
  classical
  let C : Finset (EuclideanSpace ℝ (Fin 2)) := {squareCorner 0 s₂, squareCorner s₁ 0}
  have hC_cov : IsBallCover (squareFinset : Set (EuclideanSpace ℝ (Fin 2)))
      (squareCorner s₁ s₂) (5 / 2) C := by
    refine ⟨fun c hc ↦ ?_, fun z ⟨hzS, hzb⟩ ↦ ?_⟩
    · rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (by norm_num)]
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · rw [dist_sq_squareCorner]; nlinarith
      · rw [Finset.mem_singleton.mp hc', dist_sq_squareCorner]; nlinarith
    · have hz_cases : z = squareCorner s₁ s₂ ∨ z = squareCorner (-s₁) s₂ ∨
          z = squareCorner s₁ (-s₂) ∨ z = squareCorner (-s₁) (-s₂) := by
        rcases sq_eq_one_iff.mp hs₁ with rfl | rfl <;>
          rcases sq_eq_one_iff.mp hs₂ with rfl | rfl <;>
          rcases mem_squareFinset_iff.mp (Finset.mem_coe.mp hzS) with rfl | rfl | rfl | rfl <;>
          simp
      rcases hz_cases with rfl | rfl | rfl | rfl
      · refine Set.mem_iUnion₂.mpr ⟨squareCorner 0 s₂, Finset.mem_insert_self _ _, ?_⟩
        rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (by norm_num), dist_sq_squareCorner]
        nlinarith
      · refine Set.mem_iUnion₂.mpr ⟨squareCorner 0 s₂, Finset.mem_insert_self _ _, ?_⟩
        rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (by norm_num), dist_sq_squareCorner]
        nlinarith
      · refine Set.mem_iUnion₂.mpr
          ⟨squareCorner s₁ 0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (by norm_num), dist_sq_squareCorner]
        nlinarith
      · rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (by norm_num), dist_sq_squareCorner] at hzb
        nlinarith
  have hle : coveringNumber (squareFinset : Set (EuclideanSpace ℝ (Fin 2)))
      (squareCorner s₁ s₂) (5 / 2) ≤ 2 :=
    (coveringNumber_le_card_of_isBallCover hC_cov).trans
      ((Finset.card_insert_le _ _).trans (by simp))
  obtain ⟨T, hT_card, _, hT_cov⟩ :=
    exists_isBallCover_card_eq_coveringNumber
      (exists_isBallCover_euclidean 2 (squareFinset : Set (EuclideanSpace ℝ (Fin 2)))
        (squareCorner s₁ s₂) (by norm_num : (0 : ℝ) < 5 / 2))
  have hs₁_neg : (-s₁) ^ 2 = 1 := by ring_nf; exact hs₁
  have hs₂_neg : (-s₂) ^ 2 = 1 := by ring_nf; exact hs₂
  let p₁ := squareCorner (-s₁) s₂
  let p₂ := squareCorner s₁ (-s₂)
  have hp₁ : p₁ ∈ (squareFinset : Set (EuclideanSpace ℝ (Fin 2))) ∩
      Metric.ball (squareCorner s₁ s₂) (5 / 2) := by
    refine ⟨Finset.mem_coe.mpr (squareCorner_mem_squareFinset_of_sq_eq_one hs₁_neg hs₂), ?_⟩
    rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (by norm_num), dist_sq_squareCorner]
    nlinarith
  have hp₂ : p₂ ∈ (squareFinset : Set (EuclideanSpace ℝ (Fin 2))) ∩
      Metric.ball (squareCorner s₁ s₂) (5 / 2) := by
    refine ⟨Finset.mem_coe.mpr (squareCorner_mem_squareFinset_of_sq_eq_one hs₁ hs₂_neg), ?_⟩
    rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (by norm_num), dist_sq_squareCorner]
    nlinarith
  obtain ⟨c₁, hc₁T, hp₁c₁⟩ := Set.mem_iUnion₂.mp (hT_cov hp₁)
  obtain ⟨c₂, hc₂T, hp₂c₂⟩ := Set.mem_iUnion₂.mp (hT_cov hp₂)
  have hc_ne : c₁ ≠ c₂ := by
    rintro rfl
    rw [Metric.mem_ball] at hp₁c₁ hp₂c₂
    have htri : dist p₁ p₂ ≤ dist p₁ c₁ + dist c₁ p₂ := dist_triangle p₁ c₁ p₂
    rw [dist_comm c₁ p₂] at htri
    have hlt : dist p₁ p₂ < 5 / 2 := by linarith
    rw [← sq_lt_sq₀ dist_nonneg (by norm_num), dist_sq_squareCorner] at hlt
    nlinarith
  have hge : 2 ≤ coveringNumber (squareFinset : Set (EuclideanSpace ℝ (Fin 2)))
      (squareCorner s₁ s₂) (5 / 2) := by
    rw [← hT_card]
    exact Finset.one_lt_card.mpr ⟨c₁, hc₁T, c₂, hc₂T, hc_ne⟩
  omega

/-- At radius `r = 5 / 2`, every corner of `squareFinset` has covering number `2`. -/
theorem squareFinset_coveringNumber {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ squareFinset) :
    coveringNumber (squareFinset : Set (EuclideanSpace ℝ (Fin 2))) x (5 / 2) = 2 := by
  rcases mem_squareFinset_iff.mp hx with rfl | rfl | rfl | rfl <;>
    exact coveringNumber_squareCorner (by norm_num) (by norm_num)

/-- At radius `r = 5 / 2`, `squareFinset` has point doubling dimension `1`. -/
theorem squareFinset_pointDoublingDim :
    pointDoublingDim (squareFinset : Set (EuclideanSpace ℝ (Fin 2))) (5 / 2) = 1 := by
  rw [pointDoublingDim_def]
  have hK : {k : ℝ | ∃ x ∈ (squareFinset : Set (EuclideanSpace ℝ (Fin 2))),
      (coveringNumber (squareFinset : Set (EuclideanSpace ℝ (Fin 2))) x (5 / 2) : ℝ) = k} =
      {2} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [squareFinset_coveringNumber (Finset.mem_coe.mp hx)]
    · rintro rfl
      refine ⟨squareCorner 1 1, Finset.mem_coe.mpr
        (squareCorner_mem_squareFinset_of_sq_eq_one (by norm_num) (by norm_num)), ?_⟩
      have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
      simp [coveringNumber_squareCorner h1 h1]
  rw [hK, csSup_singleton, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Int.ceil_one]

/-- Non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)`: `squareFinset` has cardinality `4`,
covering number `2` at each corner for `r = 5 / 2`, point doubling dimension `1`, and satisfies
both the volume-packing bound `4 ≤ (2 * (5 / 2) / (5 / 4) + 1) ^ 2 = 25` and the
doubling-dimension cardinality bounds `2 ^ (1 - 1) ≤ 4 ≤ 5 ^ 2`. -/
theorem squareFinset_bounds :
    squareFinset.card = 4 ∧
      (∀ x ∈ squareFinset,
        coveringNumber (squareFinset : Set (EuclideanSpace ℝ (Fin 2))) x (5 / 2) = 2) ∧
      pointDoublingDim (squareFinset : Set (EuclideanSpace ℝ (Fin 2))) (5 / 2) = 1 ∧
      (squareFinset.card : ℝ) ≤ (2 * (5 / 2) / (5 / 4) + 1) ^ 2 ∧
      (2 : ℝ) ^ ((pointDoublingDim (squareFinset : Set (EuclideanSpace ℝ (Fin 2)))
        (5 / 2) : ℝ) - 1) ≤ (squareFinset.card : ℝ) ∧
      squareFinset.card ≤ 5 ^ 2 := by
  obtain ⟨hball, hsep⟩ := squareFinset_in_ball_and_separated
  have hS_ne : squareFinset.Nonempty := ⟨squareCorner 1 1,
    squareCorner_mem_squareFinset_of_sq_eq_one (by norm_num) (by norm_num)⟩
  have hsep_half : ∀ y ∈ squareFinset, ∀ z ∈ squareFinset, y ≠ z → 5 / 2 / 2 ≤ ‖y - z‖ :=
    fun y hy z hz hne ↦ (by norm_num : (5 : ℝ) / 2 / 2 ≤ 5 / 4).trans (hsep y hy z hz hne)
  exact ⟨squareFinset_card, fun x hx ↦ squareFinset_coveringNumber hx,
    squareFinset_pointDoublingDim,
    card_le_pow_of_separated_in_ball 2 0 (by norm_num) (by norm_num) hball hsep,
    (two_pow_pointDoublingDim_sub_one_le_card 2 hS_ne (by norm_num)).1,
    card_le_five_pow_dim_of_half_separated_in_ball 2 0 (by norm_num) hball hsep_half⟩

end SquareBenchmark

end Papers.arxiv_2108_10411
