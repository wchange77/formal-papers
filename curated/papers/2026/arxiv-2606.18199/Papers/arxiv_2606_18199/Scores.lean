module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simone Cuonzo and Nina Deliu, "Conformal Prediction Intervals with Tail-Specific Guarantees",
arXiv:2606.18199v1 (2026-06-16), https://arxiv.org/abs/2606.18199v1. Original paper copyright
(c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Statistics.Conformal.Split

/-!
# Tail-Specific Conformal Score Families and Intersection Intervals

Formalization of the problem statement, two-sided and one-sided conformity score families,
intersection prediction intervals, and the truncated-vs-signed CQR analysis from
`main.tex`.

## Main declarations

- **Tail-specific vs. marginal coverage**:
  `Papers.«arxiv-2606.18199».measureReal_mem_Icc_ge_of_tail_bounds`,
  `Papers.«arxiv-2606.18199».exists_marginal_without_equal_tail_control`.
- **Two-sided conformity scores**:
  `Papers.«arxiv-2606.18199».twoSidedResidualScore`,
  `Papers.«arxiv-2606.18199».twoSidedStdResidualScore`,
  `Papers.«arxiv-2606.18199».twoSidedQuantileScore`,
  together with measurability, convexity, quasiconvexity, quantile nonnegativity, and exact
  `splitConformalSet` characterizations across finite, `⊥`, and `⊤` quantile regimes.
- **One-sided conformity scores**:
  `Papers.«arxiv-2606.18199».lowerResidualScore`,
  `Papers.«arxiv-2606.18199».upperResidualScore`,
  `Papers.«arxiv-2606.18199».lowerStdResidualScore`,
  `Papers.«arxiv-2606.18199».upperStdResidualScore`,
  `Papers.«arxiv-2606.18199».lowerTruncQuantileScore`,
  `Papers.«arxiv-2606.18199».upperTruncQuantileScore`,
  `Papers.«arxiv-2606.18199».lowerSignedQuantileScore`,
  `Papers.«arxiv-2606.18199».upperSignedQuantileScore`,
  together with measurability, convexity, quasiconvexity, quantile nonnegativity for truncated
  quantile scores, and exact ray (`Set.Ici`, `Set.Iic`, `∅`, `Set.univ`) characterizations.
- **Intersection prediction interval**:
  `Papers.«arxiv-2606.18199».splitIntersectionSet`,
  `Papers.«arxiv-2606.18199».splitIntersectionSet_antitone`,
  `Papers.«arxiv-2606.18199».convex_splitIntersectionSet_of_quasiconvexOn`,
  `Papers.«arxiv-2606.18199».ordConnected_splitIntersectionSet_of_quasiconvexOn`,
  `Papers.«arxiv-2606.18199».splitIntersectionSet_eq_Icc`, and explicit interval formulas for
  all four one-sided score pairs across finite and extreme quantile regimes.
- **Truncated vs. signed CQR remark**:
  `Papers.«arxiv-2606.18199».max_twoSidedQuantileScore_zero_eq_max_trunc`,
  `Papers.«arxiv-2606.18199».twoSidedQuantileScore_eq_max_trunc_of_le`,
  `Papers.«arxiv-2606.18199».twoSidedQuantileScore_lt_max_trunc_of_mem_Ioo`,
  `Papers.«arxiv-2606.18199».exists_twoSidedQuantileScore_lt_max_trunc`,
  `Papers.«arxiv-2606.18199».max_trunc_eq_upper_of_le`,
  `Papers.«arxiv-2606.18199».max_trunc_eq_lower_of_le`,
  `Papers.«arxiv-2606.18199».tendsto_max_trunc_atBot`,
  `Papers.«arxiv-2606.18199».tendsto_max_trunc_atTop`.

## Source correspondence

From `main.tex`:

- Section 2.1 (`\label{sec: preliminaries}`):
  `Papers.«arxiv-2606.18199».measureReal_mem_Icc_ge_of_tail_bounds`,
  `Papers.«arxiv-2606.18199».exists_marginal_without_equal_tail_control`.
- Section 2.2 (`\label{sec: split-CP}`, `\label{tab:cp_scores}`) and Appendix A:
  `Papers.«arxiv-2606.18199».twoSidedResidualScore`,
  `Papers.«arxiv-2606.18199».twoSidedStdResidualScore`,
  `Papers.«arxiv-2606.18199».twoSidedQuantileScore`.
- Section 3 (`\label{sec:onesided_split_cp}`, `\label{eq: cqr_onesided}`,
  `\label{eq:onesided_set_def_general_max}`, `\label{tab:onesided_cp_scores}`,
  `\label{eq:intersection_interval}`):
  `Papers.«arxiv-2606.18199».lowerResidualScore`,
  `Papers.«arxiv-2606.18199».upperResidualScore`,
  `Papers.«arxiv-2606.18199».lowerStdResidualScore`,
  `Papers.«arxiv-2606.18199».upperStdResidualScore`,
  `Papers.«arxiv-2606.18199».lowerTruncQuantileScore`,
  `Papers.«arxiv-2606.18199».upperTruncQuantileScore`,
  `Papers.«arxiv-2606.18199».lowerSignedQuantileScore`,
  `Papers.«arxiv-2606.18199».upperSignedQuantileScore`,
  `Papers.«arxiv-2606.18199».splitIntersectionSet`,
  `Papers.«arxiv-2606.18199».max_twoSidedQuantileScore_zero_eq_max_trunc`,
  `Papers.«arxiv-2606.18199».tendsto_max_trunc_atBot`,
  `Papers.«arxiv-2606.18199».tendsto_max_trunc_atTop`.

-/

@[expose] public section

namespace Papers.arxiv_2606_18199

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Topology

/-! ### 1. Tail-specific vs. marginal coverage -/

section TailVsMarginal

/-- Tail-specific miscoverage bounds `P(Y < L) ≤ αLo` and `P(U < Y) ≤ αHi` imply global marginal
coverage `1 - (αLo + αHi) ≤ P(Y ∈ [L, U])`. -/
theorem measureReal_mem_Icc_ge_of_tail_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y L U : Ω → ℝ}
    (hY : Measurable Y) (hL : Measurable L) (hU : Measurable U)
    {αLo αHi : ℝ} (hlo : P.real {ω | Y ω < L ω} ≤ αLo) (hhi : P.real {ω | U ω < Y ω} ≤ αHi) :
    1 - (αLo + αHi) ≤ P.real {ω | Y ω ∈ Set.Icc (L ω) (U ω)} := by
  have hmeas : MeasurableSet {ω | Y ω ∈ Set.Icc (L ω) (U ω)} :=
    (measurableSet_le hL hY).inter (measurableSet_le hY hU)
  have hcompl : {ω | Y ω ∈ Set.Icc (L ω) (U ω)}ᶜ =
      {ω | Y ω < L ω} ∪ {ω | U ω < Y ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_union, not_and,
      not_le]
    constructor
    · intro h
      by_cases hyl : Y ω < L ω
      · exact Or.inl hyl
      · exact Or.inr (h (not_lt.mp hyl))
    · rintro (hyl | huy) hly
      · exact (not_lt_of_ge hly hyl).elim
      · exact huy
  have hsub : P.real {ω | Y ω ∈ Set.Icc (L ω) (U ω)}ᶜ ≤
      P.real {ω | Y ω < L ω} + P.real {ω | U ω < Y ω} := by
    rw [hcompl]
    exact measureReal_union_le _ _
  rw [measureReal_compl hmeas, probReal_univ] at hsub
  linarith

/-- Global marginal coverage `1 - α ≤ P(Y ∈ [L, U])` does not imply equal-tail control
`P(Y < L) ≤ α / 2`: for every `α ∈ (0, 1)`, a Dirac mixture on `ℝ` with `[L, U] = [0, 1]`
achieves marginal coverage `1 - α` while concentrating all miscoverage `α > α / 2` in the
lower tail. -/
theorem exists_marginal_without_equal_tail_control {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (P : Measure ℝ) (L U : ℝ),
      IsProbabilityMeasure P ∧ 1 - α ≤ P.real {y | y ∈ Set.Icc L U} ∧
        α / 2 < P.real {y | y < L} := by
  let P : Measure ℝ :=
    ENNReal.ofReal α • Measure.dirac (-1 : ℝ) + ENNReal.ofReal (1 - α) • Measure.dirac (0 : ℝ)
  have hP_univ : P Set.univ = 1 := by
    simp only [P, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _
      MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hα0.le (sub_nonneg.mpr hα1.le), add_sub_cancel, ENNReal.ofReal_one]
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  refine ⟨P, 0, 1, hP_prob, ?_, ?_⟩
  · have hIcc : P.real {y : ℝ | y ∈ Set.Icc 0 1} = 1 - α := by
      have hset : {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1} = Set.Icc 0 1 := rfl
      rw [hset, measureReal_def]
      simp only [P, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Icc]
      have h1 : (-1 : ℝ) ∉ Set.Icc (0 : ℝ) 1 := by simp
      have h2 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
      simp [h1, h2, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1.le)]
    rw [hIcc]
  · have hIio : P.real {y : ℝ | y < (0 : ℝ)} = α := by
      have hset : {y : ℝ | y < (0 : ℝ)} = Set.Iio 0 := rfl
      rw [hset, measureReal_def]
      simp only [P, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Iio]
      have h1 : (-1 : ℝ) ∈ Set.Iio (0 : ℝ) := by norm_num
      have h2 : (0 : ℝ) ∉ Set.Iio (0 : ℝ) := by simp
      simp [h1, h2, ENNReal.toReal_ofReal hα0.le]
    rw [hIio]
    linarith

end TailVsMarginal

/-! ### 2. General helpers for conformal quantiles and split conformal sets -/

section Helpers

private lemma lt_one_of_conformalQuantile_eq_coe {α : ℝ} {n : ℕ} {s : Fin n → ℝ} {r : ℝ}
    (hq : conformalQuantile α s = (r : EReal)) : α < 1 := by
  by_contra h1
  have hbot := conformalQuantile_of_one_le (not_lt.mp h1) s
  rw [hq] at hbot
  exact EReal.coe_ne_bot r hbot

private lemma conformalQuantile_coe_nonneg_of_forall_nonneg {α : ℝ} {n : ℕ} {s : Fin n → ℝ}
    (hs : ∀ i, 0 ≤ s i) {r : ℝ} (hq : conformalQuantile α s = (r : EReal)) : 0 ≤ r := by
  have hα : α < 1 := lt_one_of_conformalQuantile_eq_coe hq
  have h0 : (0 : EReal) ≤ conformalQuantile α s :=
    conformalQuantile_nonneg_of_forall_nonneg hα hs
  rw [hq] at h0
  exact EReal.coe_le_coe_iff.mp h0

private lemma splitConformalSet_eq_empty_of_conformalQuantile_eq_bot {𝒳 𝒴 : Type*}
    (s : 𝒳 → 𝒴 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ s (cal i).1 (cal i).2) = ⊥) :
    splitConformalSet s cal x α = ∅ := by
  ext y
  simp [mem_splitConformalSet_iff, hq]

private lemma splitConformalSet_eq_univ_of_conformalQuantile_eq_top {𝒳 𝒴 : Type*}
    (s : 𝒳 → 𝒴 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ s (cal i).1 (cal i).2) = ⊤) :
    splitConformalSet s cal x α = Set.univ := by
  ext y
  simp [mem_splitConformalSet_iff, hq]

private lemma convexOn_const_sub_id (c : ℝ) : ConvexOn ℝ Set.univ (fun y : ℝ ↦ c - y) :=
  ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
    simp only [smul_eq_mul]
    exact le_of_eq (by
      calc c - (a * x + b * y) = (a + b) * c - (a * x + b * y) := by rw [hab, one_mul]
        _ = a * (c - x) + b * (c - y) := by ring)⟩

private lemma convexOn_id_sub_const (c : ℝ) : ConvexOn ℝ Set.univ (fun y : ℝ ↦ y - c) :=
  ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
    simp only [smul_eq_mul]
    exact le_of_eq (by
      calc (a * x + b * y) - c = (a * x + b * y) - (a + b) * c := by rw [hab, one_mul]
        _ = a * (x - c) + b * (y - c) := by ring)⟩

private lemma convexOn_abs_sub (c : ℝ) : ConvexOn ℝ Set.univ (fun y : ℝ ↦ |c - y|) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  calc |c - (a * y₁ + b * y₂)|
      = |a * (c - y₁) + b * (c - y₂)| := by
          congr 1
          calc c - (a * y₁ + b * y₂) = (a + b) * c - (a * y₁ + b * y₂) := by rw [hab, one_mul]
            _ = a * (c - y₁) + b * (c - y₂) := by ring
    _ ≤ |a * (c - y₁)| + |b * (c - y₂)| := abs_add_le _ _
    _ = a * |c - y₁| + b * |c - y₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma convexOn_div_const_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {σ : ℝ} (hσ : 0 ≤ σ) : ConvexOn ℝ Set.univ (fun y ↦ f y / σ) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hle := hf.2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
  simp only [smul_eq_mul] at hle
  calc f (a * y₁ + b * y₂) / σ ≤ (a * f y₁ + b * f y₂) / σ :=
        div_le_div_of_nonneg_right hle hσ
    _ = a * (f y₁ / σ) + b * (f y₂ / σ) := by ring

end Helpers

/-! ### 3. Two-sided conformity scores -/

section TwoSidedScores

variable {𝒳 : Type*}

/-- Two-sided absolute residual nonconformity score `|fhat x - y|`. -/
def twoSidedResidualScore (fhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) : ℝ :=
  |fhat x - y|

theorem twoSidedResidualScore_def (fhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    twoSidedResidualScore fhat x y = |fhat x - y| :=
  rfl

@[simp, grind =]
theorem twoSidedResidualScore_apply (fhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    twoSidedResidualScore fhat x y = |fhat x - y| :=
  rfl

theorem twoSidedResidualScore_nonneg (fhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    0 ≤ twoSidedResidualScore fhat x y :=
  abs_nonneg _

/-- Joint measurability of `twoSidedResidualScore fhat` when `fhat` is measurable. -/
@[fun_prop]
theorem measurable_twoSidedResidualScore [MeasurableSpace 𝒳] {fhat : 𝒳 → ℝ}
    (hf : Measurable fhat) :
    Measurable (Function.uncurry (twoSidedResidualScore fhat)) :=
  continuous_abs.measurable.comp ((hf.comp measurable_fst).sub measurable_snd)

/-- Convexity of `y ↦ twoSidedResidualScore fhat x y` on `ℝ`. -/
theorem convexOn_twoSidedResidualScore (fhat : 𝒳 → ℝ) (x : 𝒳) :
    ConvexOn ℝ Set.univ (twoSidedResidualScore fhat x) :=
  convexOn_abs_sub (fhat x)

/-- Quasiconvexity of `y ↦ twoSidedResidualScore fhat x y` on `ℝ`. -/
theorem quasiconvexOn_twoSidedResidualScore (fhat : 𝒳 → ℝ) (x : 𝒳) :
    QuasiconvexOn ℝ Set.univ (twoSidedResidualScore fhat x) :=
  (convexOn_twoSidedResidualScore fhat x).quasiconvexOn

/-- Nonnegativity of the conformal quantile for `twoSidedResidualScore` when `α < 1`. -/
theorem conformalQuantile_twoSidedResidualScore_nonneg (fhat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) {α : ℝ} (hα : α < 1) :
    0 ≤ conformalQuantile α (fun i ↦ twoSidedResidualScore fhat (cal i).1 (cal i).2) :=
  conformalQuantile_nonneg_of_forall_nonneg hα fun i ↦
    twoSidedResidualScore_nonneg fhat (cal i).1 (cal i).2

/-- Finite-quantile characterization of the split conformal set for `twoSidedResidualScore`:
when the conformal quantile equals `(r : EReal)`, the prediction set is `[fhat x - r, fhat x + r]`
with `0 ≤ r`. -/
theorem splitConformalSet_twoSidedResidualScore_eq_Icc (fhat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α r : ℝ}
    (hq : conformalQuantile α (fun i ↦ twoSidedResidualScore fhat (cal i).1 (cal i).2) =
      (r : EReal)) :
    0 ≤ r ∧ splitConformalSet (twoSidedResidualScore fhat) cal x α =
      Set.Icc (fhat x - r) (fhat x + r) := by
  refine ⟨conformalQuantile_coe_nonneg_of_forall_nonneg
    (fun i ↦ twoSidedResidualScore_nonneg fhat (cal i).1 (cal i).2) hq, ?_⟩
  ext y
  rw [mem_splitConformalSet_iff, hq, EReal.coe_le_coe_iff, twoSidedResidualScore_apply,
    abs_sub_le_iff, Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

/-- Empty regime (`q = ⊥`) for `twoSidedResidualScore`. -/
theorem splitConformalSet_twoSidedResidualScore_eq_empty (fhat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ twoSidedResidualScore fhat (cal i).1 (cal i).2) = ⊥) :
    splitConformalSet (twoSidedResidualScore fhat) cal x α = ∅ :=
  splitConformalSet_eq_empty_of_conformalQuantile_eq_bot _ cal x hq

/-- Full-space regime (`q = ⊤`) for `twoSidedResidualScore`. -/
theorem splitConformalSet_twoSidedResidualScore_eq_univ (fhat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ twoSidedResidualScore fhat (cal i).1 (cal i).2) = ⊤) :
    splitConformalSet (twoSidedResidualScore fhat) cal x α = Set.univ :=
  splitConformalSet_eq_univ_of_conformalQuantile_eq_top _ cal x hq

/-- Two-sided standardized residual nonconformity score `|fhat x - y| / sigmahat x`. -/
noncomputable def twoSidedStdResidualScore (fhat sigmahat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) : ℝ :=
  |fhat x - y| / sigmahat x

theorem twoSidedStdResidualScore_def (fhat sigmahat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    twoSidedStdResidualScore fhat sigmahat x y = |fhat x - y| / sigmahat x :=
  rfl

@[simp, grind =]
theorem twoSidedStdResidualScore_apply (fhat sigmahat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    twoSidedStdResidualScore fhat sigmahat x y = |fhat x - y| / sigmahat x :=
  rfl

theorem twoSidedStdResidualScore_nonneg (fhat sigmahat : 𝒳 → ℝ) {x : 𝒳}
    (hσ : 0 ≤ sigmahat x) (y : ℝ) :
    0 ≤ twoSidedStdResidualScore fhat sigmahat x y :=
  div_nonneg (abs_nonneg _) hσ

/-- Joint measurability of `twoSidedStdResidualScore fhat sigmahat`. -/
@[fun_prop]
theorem measurable_twoSidedStdResidualScore [MeasurableSpace 𝒳] {fhat sigmahat : 𝒳 → ℝ}
    (hf : Measurable fhat) (hσ : Measurable sigmahat) :
    Measurable (Function.uncurry (twoSidedStdResidualScore fhat sigmahat)) :=
  (continuous_abs.measurable.comp ((hf.comp measurable_fst).sub measurable_snd)).div
    (hσ.comp measurable_fst)

/-- Convexity of `y ↦ twoSidedStdResidualScore fhat sigmahat x y` on `ℝ` when `0 ≤ sigmahat x`. -/
theorem convexOn_twoSidedStdResidualScore (fhat sigmahat : 𝒳 → ℝ) {x : 𝒳}
    (hσ : 0 ≤ sigmahat x) :
    ConvexOn ℝ Set.univ (twoSidedStdResidualScore fhat sigmahat x) :=
  convexOn_div_const_nonneg (convexOn_abs_sub (fhat x)) hσ

/-- Quasiconvexity of `y ↦ twoSidedStdResidualScore fhat sigmahat x y` on `ℝ` when
`0 ≤ sigmahat x`. -/
theorem quasiconvexOn_twoSidedStdResidualScore (fhat sigmahat : 𝒳 → ℝ) {x : 𝒳}
    (hσ : 0 ≤ sigmahat x) :
    QuasiconvexOn ℝ Set.univ (twoSidedStdResidualScore fhat sigmahat x) :=
  (convexOn_twoSidedStdResidualScore fhat sigmahat hσ).quasiconvexOn

/-- Nonnegativity of the conformal quantile for `twoSidedStdResidualScore` when `α < 1` and
`0 ≤ sigmahat (cal i).1` on all calibration points. -/
theorem conformalQuantile_twoSidedStdResidualScore_nonneg (fhat sigmahat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (hσ : ∀ i, 0 ≤ sigmahat (cal i).1) {α : ℝ} (hα : α < 1) :
    0 ≤ conformalQuantile α
      (fun i ↦ twoSidedStdResidualScore fhat sigmahat (cal i).1 (cal i).2) :=
  conformalQuantile_nonneg_of_forall_nonneg hα fun i ↦
    twoSidedStdResidualScore_nonneg fhat sigmahat (hσ i) (cal i).2

/-- Finite-quantile characterization of the split conformal set for `twoSidedStdResidualScore`:
when `0 < sigmahat x`, `0 ≤ sigmahat (cal i).1` on calibration points, and the conformal quantile
equals `(r : EReal)`, the prediction set is `[fhat x - sigmahat x * r, fhat x + sigmahat x * r]`
with `0 ≤ r`. -/
theorem splitConformalSet_twoSidedStdResidualScore_eq_Icc (fhat sigmahat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) {x : 𝒳} (hσx : 0 < sigmahat x)
    (hσcal : ∀ i, 0 ≤ sigmahat (cal i).1) {α r : ℝ}
    (hq : conformalQuantile α
      (fun i ↦ twoSidedStdResidualScore fhat sigmahat (cal i).1 (cal i).2) = (r : EReal)) :
    0 ≤ r ∧ splitConformalSet (twoSidedStdResidualScore fhat sigmahat) cal x α =
      Set.Icc (fhat x - sigmahat x * r) (fhat x + sigmahat x * r) := by
  refine ⟨conformalQuantile_coe_nonneg_of_forall_nonneg
    (fun i ↦ twoSidedStdResidualScore_nonneg fhat sigmahat (hσcal i) (cal i).2) hq, ?_⟩
  ext y
  rw [mem_splitConformalSet_iff, hq, EReal.coe_le_coe_iff, twoSidedStdResidualScore_apply,
    div_le_iff₀ hσx, mul_comm r (sigmahat x), abs_sub_le_iff, Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

/-- Empty regime (`q = ⊥`) for `twoSidedStdResidualScore`. -/
theorem splitConformalSet_twoSidedStdResidualScore_eq_empty (fhat sigmahat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α
      (fun i ↦ twoSidedStdResidualScore fhat sigmahat (cal i).1 (cal i).2) = ⊥) :
    splitConformalSet (twoSidedStdResidualScore fhat sigmahat) cal x α = ∅ :=
  splitConformalSet_eq_empty_of_conformalQuantile_eq_bot _ cal x hq

/-- Full-space regime (`q = ⊤`) for `twoSidedStdResidualScore`. -/
theorem splitConformalSet_twoSidedStdResidualScore_eq_univ (fhat sigmahat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α
      (fun i ↦ twoSidedStdResidualScore fhat sigmahat (cal i).1 (cal i).2) = ⊤) :
    splitConformalSet (twoSidedStdResidualScore fhat sigmahat) cal x α = Set.univ :=
  splitConformalSet_eq_univ_of_conformalQuantile_eq_top _ cal x hq

/-- Two-sided conformalized quantile regression (CQR) conformity score
`max (qhatLo x - y) (y - qhatHi x)`. -/
def twoSidedQuantileScore (qhatLo qhatHi : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) : ℝ :=
  max (qhatLo x - y) (y - qhatHi x)

theorem twoSidedQuantileScore_def (qhatLo qhatHi : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    twoSidedQuantileScore qhatLo qhatHi x y = max (qhatLo x - y) (y - qhatHi x) :=
  rfl

@[simp, grind =]
theorem twoSidedQuantileScore_apply (qhatLo qhatHi : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    twoSidedQuantileScore qhatLo qhatHi x y = max (qhatLo x - y) (y - qhatHi x) :=
  rfl

/-- Joint measurability of `twoSidedQuantileScore qhatLo qhatHi`. -/
@[fun_prop]
theorem measurable_twoSidedQuantileScore [MeasurableSpace 𝒳] {qhatLo qhatHi : 𝒳 → ℝ}
    (hlo : Measurable qhatLo) (hhi : Measurable qhatHi) :
    Measurable (Function.uncurry (twoSidedQuantileScore qhatLo qhatHi)) :=
  ((hlo.comp measurable_fst).sub measurable_snd).max
    (measurable_snd.sub (hhi.comp measurable_fst))

/-- Convexity of `y ↦ twoSidedQuantileScore qhatLo qhatHi x y` on `ℝ`. -/
theorem convexOn_twoSidedQuantileScore (qhatLo qhatHi : 𝒳 → ℝ) (x : 𝒳) :
    ConvexOn ℝ Set.univ (twoSidedQuantileScore qhatLo qhatHi x) :=
  (convexOn_const_sub_id (qhatLo x)).sup (convexOn_id_sub_const (qhatHi x))

/-- Quasiconvexity of `y ↦ twoSidedQuantileScore qhatLo qhatHi x y` on `ℝ`. -/
theorem quasiconvexOn_twoSidedQuantileScore (qhatLo qhatHi : 𝒳 → ℝ) (x : 𝒳) :
    QuasiconvexOn ℝ Set.univ (twoSidedQuantileScore qhatLo qhatHi x) :=
  (convexOn_twoSidedQuantileScore qhatLo qhatHi x).quasiconvexOn

/-- Finite-quantile characterization of the split conformal set for `twoSidedQuantileScore`:
when the conformal quantile equals `(r : EReal)`, the prediction set is
`[qhatLo x - r, qhatHi x + r]`. -/
theorem splitConformalSet_twoSidedQuantileScore_eq_Icc (qhatLo qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α r : ℝ}
    (hq : conformalQuantile α
      (fun i ↦ twoSidedQuantileScore qhatLo qhatHi (cal i).1 (cal i).2) = (r : EReal)) :
    splitConformalSet (twoSidedQuantileScore qhatLo qhatHi) cal x α =
      Set.Icc (qhatLo x - r) (qhatHi x + r) := by
  ext y
  rw [mem_splitConformalSet_iff, hq, EReal.coe_le_coe_iff, twoSidedQuantileScore_apply,
    max_le_iff, Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

/-- Empty regime (`q = ⊥`) for `twoSidedQuantileScore`. -/
theorem splitConformalSet_twoSidedQuantileScore_eq_empty (qhatLo qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α
      (fun i ↦ twoSidedQuantileScore qhatLo qhatHi (cal i).1 (cal i).2) = ⊥) :
    splitConformalSet (twoSidedQuantileScore qhatLo qhatHi) cal x α = ∅ :=
  splitConformalSet_eq_empty_of_conformalQuantile_eq_bot _ cal x hq

/-- Full-space regime (`q = ⊤`) for `twoSidedQuantileScore`. -/
theorem splitConformalSet_twoSidedQuantileScore_eq_univ (qhatLo qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α
      (fun i ↦ twoSidedQuantileScore qhatLo qhatHi (cal i).1 (cal i).2) = ⊤) :
    splitConformalSet (twoSidedQuantileScore qhatLo qhatHi) cal x α = Set.univ :=
  splitConformalSet_eq_univ_of_conformalQuantile_eq_top _ cal x hq

end TwoSidedScores

/-! ### 4. One-sided conformity scores -/

section OneSidedScores

variable {𝒳 : Type*}

/-! #### 4.1 One-sided residual scores -/

/-- Lower one-sided residual score `fhat x - y`. -/
def lowerResidualScore (fhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) : ℝ :=
  fhat x - y

theorem lowerResidualScore_def (fhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    lowerResidualScore fhat x y = fhat x - y :=
  rfl

@[simp, grind =]
theorem lowerResidualScore_apply (fhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    lowerResidualScore fhat x y = fhat x - y :=
  rfl

@[fun_prop]
theorem measurable_lowerResidualScore [MeasurableSpace 𝒳] {fhat : 𝒳 → ℝ}
    (hf : Measurable fhat) :
    Measurable (Function.uncurry (lowerResidualScore fhat)) :=
  (hf.comp measurable_fst).sub measurable_snd

theorem convexOn_lowerResidualScore (fhat : 𝒳 → ℝ) (x : 𝒳) :
    ConvexOn ℝ Set.univ (lowerResidualScore fhat x) :=
  convexOn_const_sub_id (fhat x)

theorem quasiconvexOn_lowerResidualScore (fhat : 𝒳 → ℝ) (x : 𝒳) :
    QuasiconvexOn ℝ Set.univ (lowerResidualScore fhat x) :=
  (convexOn_lowerResidualScore fhat x).quasiconvexOn

/-- Finite-quantile ray characterization for `lowerResidualScore`: `[fhat x - r, ∞)`. -/
theorem splitConformalSet_lowerResidualScore_eq_Ici (fhat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α r : ℝ}
    (hq : conformalQuantile α (fun i ↦ lowerResidualScore fhat (cal i).1 (cal i).2) =
      (r : EReal)) :
    splitConformalSet (lowerResidualScore fhat) cal x α = Set.Ici (fhat x - r) := by
  ext y
  rw [mem_splitConformalSet_iff, hq, EReal.coe_le_coe_iff, lowerResidualScore_apply, Set.mem_Ici]
  exact sub_le_comm

theorem splitConformalSet_lowerResidualScore_eq_empty (fhat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ lowerResidualScore fhat (cal i).1 (cal i).2) = ⊥) :
    splitConformalSet (lowerResidualScore fhat) cal x α = ∅ :=
  splitConformalSet_eq_empty_of_conformalQuantile_eq_bot _ cal x hq

theorem splitConformalSet_lowerResidualScore_eq_univ (fhat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ lowerResidualScore fhat (cal i).1 (cal i).2) = ⊤) :
    splitConformalSet (lowerResidualScore fhat) cal x α = Set.univ :=
  splitConformalSet_eq_univ_of_conformalQuantile_eq_top _ cal x hq

/-- Upper one-sided residual score `y - fhat x`. -/
def upperResidualScore (fhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) : ℝ :=
  y - fhat x

theorem upperResidualScore_def (fhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    upperResidualScore fhat x y = y - fhat x :=
  rfl

@[simp, grind =]
theorem upperResidualScore_apply (fhat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    upperResidualScore fhat x y = y - fhat x :=
  rfl

@[fun_prop]
theorem measurable_upperResidualScore [MeasurableSpace 𝒳] {fhat : 𝒳 → ℝ}
    (hf : Measurable fhat) :
    Measurable (Function.uncurry (upperResidualScore fhat)) :=
  measurable_snd.sub (hf.comp measurable_fst)

theorem convexOn_upperResidualScore (fhat : 𝒳 → ℝ) (x : 𝒳) :
    ConvexOn ℝ Set.univ (upperResidualScore fhat x) :=
  convexOn_id_sub_const (fhat x)

theorem quasiconvexOn_upperResidualScore (fhat : 𝒳 → ℝ) (x : 𝒳) :
    QuasiconvexOn ℝ Set.univ (upperResidualScore fhat x) :=
  (convexOn_upperResidualScore fhat x).quasiconvexOn

/-- Finite-quantile ray characterization for `upperResidualScore`: `(-∞, fhat x + r]`. -/
theorem splitConformalSet_upperResidualScore_eq_Iic (fhat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α r : ℝ}
    (hq : conformalQuantile α (fun i ↦ upperResidualScore fhat (cal i).1 (cal i).2) =
      (r : EReal)) :
    splitConformalSet (upperResidualScore fhat) cal x α = Set.Iic (fhat x + r) := by
  ext y
  rw [mem_splitConformalSet_iff, hq, EReal.coe_le_coe_iff, upperResidualScore_apply, Set.mem_Iic]
  exact sub_le_iff_le_add'

theorem splitConformalSet_upperResidualScore_eq_empty (fhat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ upperResidualScore fhat (cal i).1 (cal i).2) = ⊥) :
    splitConformalSet (upperResidualScore fhat) cal x α = ∅ :=
  splitConformalSet_eq_empty_of_conformalQuantile_eq_bot _ cal x hq

theorem splitConformalSet_upperResidualScore_eq_univ (fhat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ upperResidualScore fhat (cal i).1 (cal i).2) = ⊤) :
    splitConformalSet (upperResidualScore fhat) cal x α = Set.univ :=
  splitConformalSet_eq_univ_of_conformalQuantile_eq_top _ cal x hq

/-! #### 4.2 One-sided standardized residual scores -/

/-- Lower one-sided standardized residual score `(fhat x - y) / sigmahat x`. -/
noncomputable def lowerStdResidualScore (fhat sigmahat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) : ℝ :=
  (fhat x - y) / sigmahat x

theorem lowerStdResidualScore_def (fhat sigmahat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    lowerStdResidualScore fhat sigmahat x y = (fhat x - y) / sigmahat x :=
  rfl

@[simp, grind =]
theorem lowerStdResidualScore_apply (fhat sigmahat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    lowerStdResidualScore fhat sigmahat x y = (fhat x - y) / sigmahat x :=
  rfl

@[fun_prop]
theorem measurable_lowerStdResidualScore [MeasurableSpace 𝒳] {fhat sigmahat : 𝒳 → ℝ}
    (hf : Measurable fhat) (hσ : Measurable sigmahat) :
    Measurable (Function.uncurry (lowerStdResidualScore fhat sigmahat)) :=
  ((hf.comp measurable_fst).sub measurable_snd).div (hσ.comp measurable_fst)

theorem convexOn_lowerStdResidualScore (fhat sigmahat : 𝒳 → ℝ) {x : 𝒳}
    (hσ : 0 ≤ sigmahat x) :
    ConvexOn ℝ Set.univ (lowerStdResidualScore fhat sigmahat x) :=
  convexOn_div_const_nonneg (convexOn_const_sub_id (fhat x)) hσ

theorem quasiconvexOn_lowerStdResidualScore (fhat sigmahat : 𝒳 → ℝ) {x : 𝒳}
    (hσ : 0 ≤ sigmahat x) :
    QuasiconvexOn ℝ Set.univ (lowerStdResidualScore fhat sigmahat x) :=
  (convexOn_lowerStdResidualScore fhat sigmahat hσ).quasiconvexOn

/-- Finite-quantile ray characterization for `lowerStdResidualScore` when `0 < sigmahat x`:
`[fhat x - sigmahat x * r, ∞)`. -/
theorem splitConformalSet_lowerStdResidualScore_eq_Ici (fhat sigmahat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) {x : 𝒳} (hσ : 0 < sigmahat x) {α r : ℝ}
    (hq : conformalQuantile α
      (fun i ↦ lowerStdResidualScore fhat sigmahat (cal i).1 (cal i).2) = (r : EReal)) :
    splitConformalSet (lowerStdResidualScore fhat sigmahat) cal x α =
      Set.Ici (fhat x - sigmahat x * r) := by
  ext y
  rw [mem_splitConformalSet_iff, hq, EReal.coe_le_coe_iff, lowerStdResidualScore_apply,
    div_le_iff₀ hσ, mul_comm r (sigmahat x), Set.mem_Ici]
  exact sub_le_comm

theorem splitConformalSet_lowerStdResidualScore_eq_empty (fhat sigmahat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α
      (fun i ↦ lowerStdResidualScore fhat sigmahat (cal i).1 (cal i).2) = ⊥) :
    splitConformalSet (lowerStdResidualScore fhat sigmahat) cal x α = ∅ :=
  splitConformalSet_eq_empty_of_conformalQuantile_eq_bot _ cal x hq

theorem splitConformalSet_lowerStdResidualScore_eq_univ (fhat sigmahat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α
      (fun i ↦ lowerStdResidualScore fhat sigmahat (cal i).1 (cal i).2) = ⊤) :
    splitConformalSet (lowerStdResidualScore fhat sigmahat) cal x α = Set.univ :=
  splitConformalSet_eq_univ_of_conformalQuantile_eq_top _ cal x hq

/-- Upper one-sided standardized residual score `(y - fhat x) / sigmahat x`. -/
noncomputable def upperStdResidualScore (fhat sigmahat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) : ℝ :=
  (y - fhat x) / sigmahat x

theorem upperStdResidualScore_def (fhat sigmahat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    upperStdResidualScore fhat sigmahat x y = (y - fhat x) / sigmahat x :=
  rfl

@[simp, grind =]
theorem upperStdResidualScore_apply (fhat sigmahat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    upperStdResidualScore fhat sigmahat x y = (y - fhat x) / sigmahat x :=
  rfl

@[fun_prop]
theorem measurable_upperStdResidualScore [MeasurableSpace 𝒳] {fhat sigmahat : 𝒳 → ℝ}
    (hf : Measurable fhat) (hσ : Measurable sigmahat) :
    Measurable (Function.uncurry (upperStdResidualScore fhat sigmahat)) :=
  (measurable_snd.sub (hf.comp measurable_fst)).div (hσ.comp measurable_fst)

theorem convexOn_upperStdResidualScore (fhat sigmahat : 𝒳 → ℝ) {x : 𝒳}
    (hσ : 0 ≤ sigmahat x) :
    ConvexOn ℝ Set.univ (upperStdResidualScore fhat sigmahat x) :=
  convexOn_div_const_nonneg (convexOn_id_sub_const (fhat x)) hσ

theorem quasiconvexOn_upperStdResidualScore (fhat sigmahat : 𝒳 → ℝ) {x : 𝒳}
    (hσ : 0 ≤ sigmahat x) :
    QuasiconvexOn ℝ Set.univ (upperStdResidualScore fhat sigmahat x) :=
  (convexOn_upperStdResidualScore fhat sigmahat hσ).quasiconvexOn

/-- Finite-quantile ray characterization for `upperStdResidualScore` when `0 < sigmahat x`:
`(-∞, fhat x + sigmahat x * r]`. -/
theorem splitConformalSet_upperStdResidualScore_eq_Iic (fhat sigmahat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) {x : 𝒳} (hσ : 0 < sigmahat x) {α r : ℝ}
    (hq : conformalQuantile α
      (fun i ↦ upperStdResidualScore fhat sigmahat (cal i).1 (cal i).2) = (r : EReal)) :
    splitConformalSet (upperStdResidualScore fhat sigmahat) cal x α =
      Set.Iic (fhat x + sigmahat x * r) := by
  ext y
  rw [mem_splitConformalSet_iff, hq, EReal.coe_le_coe_iff, upperStdResidualScore_apply,
    div_le_iff₀ hσ, mul_comm r (sigmahat x), Set.mem_Iic]
  exact sub_le_iff_le_add'

theorem splitConformalSet_upperStdResidualScore_eq_empty (fhat sigmahat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α
      (fun i ↦ upperStdResidualScore fhat sigmahat (cal i).1 (cal i).2) = ⊥) :
    splitConformalSet (upperStdResidualScore fhat sigmahat) cal x α = ∅ :=
  splitConformalSet_eq_empty_of_conformalQuantile_eq_bot _ cal x hq

theorem splitConformalSet_upperStdResidualScore_eq_univ (fhat sigmahat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α
      (fun i ↦ upperStdResidualScore fhat sigmahat (cal i).1 (cal i).2) = ⊤) :
    splitConformalSet (upperStdResidualScore fhat sigmahat) cal x α = Set.univ :=
  splitConformalSet_eq_univ_of_conformalQuantile_eq_top _ cal x hq

/-! #### 4.3 One-sided truncated quantile scores -/

/-- Lower one-sided truncated quantile score `max (qhatLo x - y) 0`. -/
def lowerTruncQuantileScore (qhatLo : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) : ℝ :=
  max (qhatLo x - y) 0

theorem lowerTruncQuantileScore_def (qhatLo : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    lowerTruncQuantileScore qhatLo x y = max (qhatLo x - y) 0 :=
  rfl

@[simp, grind =]
theorem lowerTruncQuantileScore_apply (qhatLo : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    lowerTruncQuantileScore qhatLo x y = max (qhatLo x - y) 0 :=
  rfl

theorem lowerTruncQuantileScore_nonneg (qhatLo : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    0 ≤ lowerTruncQuantileScore qhatLo x y :=
  le_max_right _ _

@[fun_prop]
theorem measurable_lowerTruncQuantileScore [MeasurableSpace 𝒳] {qhatLo : 𝒳 → ℝ}
    (hlo : Measurable qhatLo) :
    Measurable (Function.uncurry (lowerTruncQuantileScore qhatLo)) :=
  ((hlo.comp measurable_fst).sub measurable_snd).max measurable_const

theorem convexOn_lowerTruncQuantileScore (qhatLo : 𝒳 → ℝ) (x : 𝒳) :
    ConvexOn ℝ Set.univ (lowerTruncQuantileScore qhatLo x) :=
  (convexOn_const_sub_id (qhatLo x)).sup (convexOn_const 0 convex_univ)

theorem quasiconvexOn_lowerTruncQuantileScore (qhatLo : 𝒳 → ℝ) (x : 𝒳) :
    QuasiconvexOn ℝ Set.univ (lowerTruncQuantileScore qhatLo x) :=
  (convexOn_lowerTruncQuantileScore qhatLo x).quasiconvexOn

/-- Nonnegativity of the conformal quantile for `lowerTruncQuantileScore` when `α < 1`. -/
theorem conformalQuantile_lowerTruncQuantileScore_nonneg (qhatLo : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) {α : ℝ} (hα : α < 1) :
    0 ≤ conformalQuantile α (fun i ↦ lowerTruncQuantileScore qhatLo (cal i).1 (cal i).2) :=
  conformalQuantile_nonneg_of_forall_nonneg hα fun i ↦
    lowerTruncQuantileScore_nonneg qhatLo (cal i).1 (cal i).2

/-- Finite-quantile ray characterization for `lowerTruncQuantileScore`: `[qhatLo x - r, ∞)` with
`0 ≤ r`. -/
theorem splitConformalSet_lowerTruncQuantileScore_eq_Ici (qhatLo : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α r : ℝ}
    (hq : conformalQuantile α (fun i ↦ lowerTruncQuantileScore qhatLo (cal i).1 (cal i).2) =
      (r : EReal)) :
    0 ≤ r ∧ splitConformalSet (lowerTruncQuantileScore qhatLo) cal x α =
      Set.Ici (qhatLo x - r) := by
  have hr : 0 ≤ r := conformalQuantile_coe_nonneg_of_forall_nonneg
    (fun i ↦ lowerTruncQuantileScore_nonneg qhatLo (cal i).1 (cal i).2) hq
  refine ⟨hr, ?_⟩
  ext y
  rw [mem_splitConformalSet_iff, hq, EReal.coe_le_coe_iff, lowerTruncQuantileScore_apply,
    max_le_iff, Set.mem_Ici]
  exact ⟨fun h ↦ sub_le_comm.mp h.1, fun h ↦ ⟨sub_le_comm.mpr h, hr⟩⟩

theorem splitConformalSet_lowerTruncQuantileScore_eq_empty (qhatLo : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ lowerTruncQuantileScore qhatLo (cal i).1 (cal i).2) =
      ⊥) :
    splitConformalSet (lowerTruncQuantileScore qhatLo) cal x α = ∅ :=
  splitConformalSet_eq_empty_of_conformalQuantile_eq_bot _ cal x hq

theorem splitConformalSet_lowerTruncQuantileScore_eq_univ (qhatLo : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ lowerTruncQuantileScore qhatLo (cal i).1 (cal i).2) =
      ⊤) :
    splitConformalSet (lowerTruncQuantileScore qhatLo) cal x α = Set.univ :=
  splitConformalSet_eq_univ_of_conformalQuantile_eq_top _ cal x hq

/-- Upper one-sided truncated quantile score `max (y - qhatHi x) 0`. -/
def upperTruncQuantileScore (qhatHi : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) : ℝ :=
  max (y - qhatHi x) 0

theorem upperTruncQuantileScore_def (qhatHi : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    upperTruncQuantileScore qhatHi x y = max (y - qhatHi x) 0 :=
  rfl

@[simp, grind =]
theorem upperTruncQuantileScore_apply (qhatHi : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    upperTruncQuantileScore qhatHi x y = max (y - qhatHi x) 0 :=
  rfl

theorem upperTruncQuantileScore_nonneg (qhatHi : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    0 ≤ upperTruncQuantileScore qhatHi x y :=
  le_max_right _ _

@[fun_prop]
theorem measurable_upperTruncQuantileScore [MeasurableSpace 𝒳] {qhatHi : 𝒳 → ℝ}
    (hhi : Measurable qhatHi) :
    Measurable (Function.uncurry (upperTruncQuantileScore qhatHi)) :=
  (measurable_snd.sub (hhi.comp measurable_fst)).max measurable_const

theorem convexOn_upperTruncQuantileScore (qhatHi : 𝒳 → ℝ) (x : 𝒳) :
    ConvexOn ℝ Set.univ (upperTruncQuantileScore qhatHi x) :=
  (convexOn_id_sub_const (qhatHi x)).sup (convexOn_const 0 convex_univ)

theorem quasiconvexOn_upperTruncQuantileScore (qhatHi : 𝒳 → ℝ) (x : 𝒳) :
    QuasiconvexOn ℝ Set.univ (upperTruncQuantileScore qhatHi x) :=
  (convexOn_upperTruncQuantileScore qhatHi x).quasiconvexOn

/-- Nonnegativity of the conformal quantile for `upperTruncQuantileScore` when `α < 1`. -/
theorem conformalQuantile_upperTruncQuantileScore_nonneg (qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) {α : ℝ} (hα : α < 1) :
    0 ≤ conformalQuantile α (fun i ↦ upperTruncQuantileScore qhatHi (cal i).1 (cal i).2) :=
  conformalQuantile_nonneg_of_forall_nonneg hα fun i ↦
    upperTruncQuantileScore_nonneg qhatHi (cal i).1 (cal i).2

/-- Finite-quantile ray characterization for `upperTruncQuantileScore`: `(-∞, qhatHi x + r]` with
`0 ≤ r`. -/
theorem splitConformalSet_upperTruncQuantileScore_eq_Iic (qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α r : ℝ}
    (hq : conformalQuantile α (fun i ↦ upperTruncQuantileScore qhatHi (cal i).1 (cal i).2) =
      (r : EReal)) :
    0 ≤ r ∧ splitConformalSet (upperTruncQuantileScore qhatHi) cal x α =
      Set.Iic (qhatHi x + r) := by
  have hr : 0 ≤ r := conformalQuantile_coe_nonneg_of_forall_nonneg
    (fun i ↦ upperTruncQuantileScore_nonneg qhatHi (cal i).1 (cal i).2) hq
  refine ⟨hr, ?_⟩
  ext y
  rw [mem_splitConformalSet_iff, hq, EReal.coe_le_coe_iff, upperTruncQuantileScore_apply,
    max_le_iff, Set.mem_Iic]
  exact ⟨fun h ↦ sub_le_iff_le_add'.mp h.1, fun h ↦ ⟨sub_le_iff_le_add'.mpr h, hr⟩⟩

theorem splitConformalSet_upperTruncQuantileScore_eq_empty (qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ upperTruncQuantileScore qhatHi (cal i).1 (cal i).2) =
      ⊥) :
    splitConformalSet (upperTruncQuantileScore qhatHi) cal x α = ∅ :=
  splitConformalSet_eq_empty_of_conformalQuantile_eq_bot _ cal x hq

theorem splitConformalSet_upperTruncQuantileScore_eq_univ (qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ upperTruncQuantileScore qhatHi (cal i).1 (cal i).2) =
      ⊤) :
    splitConformalSet (upperTruncQuantileScore qhatHi) cal x α = Set.univ :=
  splitConformalSet_eq_univ_of_conformalQuantile_eq_top _ cal x hq

/-! #### 4.4 One-sided signed quantile scores -/

/-- Lower one-sided signed quantile score `qhatLo x - y`. -/
def lowerSignedQuantileScore (qhatLo : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) : ℝ :=
  qhatLo x - y

theorem lowerSignedQuantileScore_def (qhatLo : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    lowerSignedQuantileScore qhatLo x y = qhatLo x - y :=
  rfl

@[simp, grind =]
theorem lowerSignedQuantileScore_apply (qhatLo : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    lowerSignedQuantileScore qhatLo x y = qhatLo x - y :=
  rfl

@[fun_prop]
theorem measurable_lowerSignedQuantileScore [MeasurableSpace 𝒳] {qhatLo : 𝒳 → ℝ}
    (hlo : Measurable qhatLo) :
    Measurable (Function.uncurry (lowerSignedQuantileScore qhatLo)) :=
  (hlo.comp measurable_fst).sub measurable_snd

theorem convexOn_lowerSignedQuantileScore (qhatLo : 𝒳 → ℝ) (x : 𝒳) :
    ConvexOn ℝ Set.univ (lowerSignedQuantileScore qhatLo x) :=
  convexOn_const_sub_id (qhatLo x)

theorem quasiconvexOn_lowerSignedQuantileScore (qhatLo : 𝒳 → ℝ) (x : 𝒳) :
    QuasiconvexOn ℝ Set.univ (lowerSignedQuantileScore qhatLo x) :=
  (convexOn_lowerSignedQuantileScore qhatLo x).quasiconvexOn

/-- Finite-quantile ray characterization for `lowerSignedQuantileScore`: `[qhatLo x - r, ∞)`. -/
theorem splitConformalSet_lowerSignedQuantileScore_eq_Ici (qhatLo : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α r : ℝ}
    (hq : conformalQuantile α (fun i ↦ lowerSignedQuantileScore qhatLo (cal i).1 (cal i).2) =
      (r : EReal)) :
    splitConformalSet (lowerSignedQuantileScore qhatLo) cal x α = Set.Ici (qhatLo x - r) := by
  ext y
  rw [mem_splitConformalSet_iff, hq, EReal.coe_le_coe_iff, lowerSignedQuantileScore_apply,
    Set.mem_Ici]
  exact sub_le_comm

theorem splitConformalSet_lowerSignedQuantileScore_eq_empty (qhatLo : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ lowerSignedQuantileScore qhatLo (cal i).1 (cal i).2) =
      ⊥) :
    splitConformalSet (lowerSignedQuantileScore qhatLo) cal x α = ∅ :=
  splitConformalSet_eq_empty_of_conformalQuantile_eq_bot _ cal x hq

theorem splitConformalSet_lowerSignedQuantileScore_eq_univ (qhatLo : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ lowerSignedQuantileScore qhatLo (cal i).1 (cal i).2) =
      ⊤) :
    splitConformalSet (lowerSignedQuantileScore qhatLo) cal x α = Set.univ :=
  splitConformalSet_eq_univ_of_conformalQuantile_eq_top _ cal x hq

/-- Upper one-sided signed quantile score `y - qhatHi x`. -/
def upperSignedQuantileScore (qhatHi : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) : ℝ :=
  y - qhatHi x

theorem upperSignedQuantileScore_def (qhatHi : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    upperSignedQuantileScore qhatHi x y = y - qhatHi x :=
  rfl

@[simp, grind =]
theorem upperSignedQuantileScore_apply (qhatHi : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    upperSignedQuantileScore qhatHi x y = y - qhatHi x :=
  rfl

@[fun_prop]
theorem measurable_upperSignedQuantileScore [MeasurableSpace 𝒳] {qhatHi : 𝒳 → ℝ}
    (hhi : Measurable qhatHi) :
    Measurable (Function.uncurry (upperSignedQuantileScore qhatHi)) :=
  measurable_snd.sub (hhi.comp measurable_fst)

theorem convexOn_upperSignedQuantileScore (qhatHi : 𝒳 → ℝ) (x : 𝒳) :
    ConvexOn ℝ Set.univ (upperSignedQuantileScore qhatHi x) :=
  convexOn_id_sub_const (qhatHi x)

theorem quasiconvexOn_upperSignedQuantileScore (qhatHi : 𝒳 → ℝ) (x : 𝒳) :
    QuasiconvexOn ℝ Set.univ (upperSignedQuantileScore qhatHi x) :=
  (convexOn_upperSignedQuantileScore qhatHi x).quasiconvexOn

/-- Finite-quantile ray characterization for `upperSignedQuantileScore`: `(-∞, qhatHi x + r]`. -/
theorem splitConformalSet_upperSignedQuantileScore_eq_Iic (qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α r : ℝ}
    (hq : conformalQuantile α (fun i ↦ upperSignedQuantileScore qhatHi (cal i).1 (cal i).2) =
      (r : EReal)) :
    splitConformalSet (upperSignedQuantileScore qhatHi) cal x α = Set.Iic (qhatHi x + r) := by
  ext y
  rw [mem_splitConformalSet_iff, hq, EReal.coe_le_coe_iff, upperSignedQuantileScore_apply,
    Set.mem_Iic]
  exact sub_le_iff_le_add'

theorem splitConformalSet_upperSignedQuantileScore_eq_empty (qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ upperSignedQuantileScore qhatHi (cal i).1 (cal i).2) =
      ⊥) :
    splitConformalSet (upperSignedQuantileScore qhatHi) cal x α = ∅ :=
  splitConformalSet_eq_empty_of_conformalQuantile_eq_bot _ cal x hq

theorem splitConformalSet_upperSignedQuantileScore_eq_univ (qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {α : ℝ}
    (hq : conformalQuantile α (fun i ↦ upperSignedQuantileScore qhatHi (cal i).1 (cal i).2) =
      ⊤) :
    splitConformalSet (upperSignedQuantileScore qhatHi) cal x α = Set.univ :=
  splitConformalSet_eq_univ_of_conformalQuantile_eq_top _ cal x hq

end OneSidedScores

/-! ### 5. Intersection prediction interval -/

section IntersectionInterval

variable {𝒳 : Type*}

/-- Two-sided conformal prediction set obtained by intersecting a lower one-sided split conformal
set at miscoverage level `αLo` and an upper one-sided split conformal set at miscoverage level
`αHi`. -/
def splitIntersectionSet (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ)
    (x : 𝒳) (αLo αHi : ℝ) : Set ℝ :=
  splitConformalSet sL cal x αLo ∩ splitConformalSet sU cal x αHi

theorem splitIntersectionSet_def (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ)
    (x : 𝒳) (αLo αHi : ℝ) :
    splitIntersectionSet sL sU cal x αLo αHi =
      splitConformalSet sL cal x αLo ∩ splitConformalSet sU cal x αHi :=
  rfl

@[simp, grind =]
theorem mem_splitIntersectionSet_iff (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ)
    (x : 𝒳) (αLo αHi y : ℝ) :
    y ∈ splitIntersectionSet sL sU cal x αLo αHi ↔
      y ∈ splitConformalSet sL cal x αLo ∧ y ∈ splitConformalSet sU cal x αHi :=
  Iff.rfl

/-- `splitIntersectionSet` is antitone (nested decreasing) in both tail miscoverage levels
`αLo` and `αHi`. -/
theorem splitIntersectionSet_antitone (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ)
    (x : 𝒳) {α₁Lo α₂Lo α₁Hi α₂Hi : ℝ} (hαLo : α₁Lo ≤ α₂Lo) (hαHi : α₁Hi ≤ α₂Hi) :
    splitIntersectionSet sL sU cal x α₂Lo α₂Hi ⊆ splitIntersectionSet sL sU cal x α₁Lo α₁Hi :=
  Set.inter_subset_inter
    (splitConformalSet_antitone sL cal x hαLo)
    (splitConformalSet_antitone sU cal x hαHi)

/-- If both `sL x` and `sU x` are quasiconvex on `ℝ`, then `splitIntersectionSet` is convex. -/
theorem convex_splitIntersectionSet_of_quasiconvexOn (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) (αLo αHi : ℝ)
    (hsL : QuasiconvexOn ℝ Set.univ (sL x)) (hsU : QuasiconvexOn ℝ Set.univ (sU x)) :
    Convex ℝ (splitIntersectionSet sL sU cal x αLo αHi) :=
  (convex_splitConformalSet_of_quasiconvexOn sL cal x αLo hsL).inter
    (convex_splitConformalSet_of_quasiconvexOn sU cal x αHi hsU)

/-- If both `sL x` and `sU x` are quasiconvex on `ℝ`, then `splitIntersectionSet` is an
order-connected interval in `ℝ`. -/
theorem ordConnected_splitIntersectionSet_of_quasiconvexOn (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) (αLo αHi : ℝ)
    (hsL : QuasiconvexOn ℝ Set.univ (sL x)) (hsU : QuasiconvexOn ℝ Set.univ (sU x)) :
    (splitIntersectionSet sL sU cal x αLo αHi).OrdConnected :=
  (convex_splitIntersectionSet_of_quasiconvexOn sL sU cal x αLo αHi hsL hsU).ordConnected

/-- General interval characterization when the lower conformal set is `[L, ∞)` and the upper
conformal set is `(-∞, U]`. -/
theorem splitIntersectionSet_eq_Icc {sL sU : 𝒳 → ℝ → ℝ} {n : ℕ} {cal : Fin n → 𝒳 × ℝ}
    {x : 𝒳} {αLo αHi L U : ℝ}
    (hL : splitConformalSet sL cal x αLo = Set.Ici L)
    (hU : splitConformalSet sU cal x αHi = Set.Iic U) :
    splitIntersectionSet sL sU cal x αLo αHi = Set.Icc L U := by
  rw [splitIntersectionSet_def, hL, hU, Set.Ici_inter_Iic]

/-- Empty regime when the lower conformal quantile is `⊥`. -/
theorem splitIntersectionSet_eq_empty_of_left_bot (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo : ℝ} (αHi : ℝ)
    (hqL : conformalQuantile αLo (fun i ↦ sL (cal i).1 (cal i).2) = ⊥) :
    splitIntersectionSet sL sU cal x αLo αHi = ∅ := by
  rw [splitIntersectionSet_def,
    splitConformalSet_eq_empty_of_conformalQuantile_eq_bot sL cal x hqL, Set.empty_inter]

/-- Empty regime when the upper conformal quantile is `⊥`. -/
theorem splitIntersectionSet_eq_empty_of_right_bot (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) (αLo : ℝ) {αHi : ℝ}
    (hqU : conformalQuantile αHi (fun i ↦ sU (cal i).1 (cal i).2) = ⊥) :
    splitIntersectionSet sL sU cal x αLo αHi = ∅ := by
  rw [splitIntersectionSet_def,
    splitConformalSet_eq_empty_of_conformalQuantile_eq_bot sU cal x hqU, Set.inter_empty]

@[simp]
theorem splitIntersectionSet_of_one_le_left (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo : ℝ} (hαLo : 1 ≤ αLo) (αHi : ℝ) :
    splitIntersectionSet sL sU cal x αLo αHi = ∅ :=
  splitIntersectionSet_eq_empty_of_left_bot sL sU cal x αHi (conformalQuantile_of_one_le hαLo _)

@[simp]
theorem splitIntersectionSet_of_one_le_right (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) (αLo : ℝ) {αHi : ℝ} (hαHi : 1 ≤ αHi) :
    splitIntersectionSet sL sU cal x αLo αHi = ∅ :=
  splitIntersectionSet_eq_empty_of_right_bot sL sU cal x αLo (conformalQuantile_of_one_le hαHi _)

/-- Half-infinite regime when the lower conformal quantile is `⊤`: the intersection reduces to the
upper conformal set. -/
theorem splitIntersectionSet_eq_right_of_left_top (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo : ℝ} (αHi : ℝ)
    (hqL : conformalQuantile αLo (fun i ↦ sL (cal i).1 (cal i).2) = ⊤) :
    splitIntersectionSet sL sU cal x αLo αHi = splitConformalSet sU cal x αHi := by
  rw [splitIntersectionSet_def,
    splitConformalSet_eq_univ_of_conformalQuantile_eq_top sL cal x hqL, Set.univ_inter]

/-- Half-infinite regime when the upper conformal quantile is `⊤`: the intersection reduces to the
lower conformal set. -/
theorem splitIntersectionSet_eq_left_of_right_top (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) (αLo : ℝ) {αHi : ℝ}
    (hqU : conformalQuantile αHi (fun i ↦ sU (cal i).1 (cal i).2) = ⊤) :
    splitIntersectionSet sL sU cal x αLo αHi = splitConformalSet sL cal x αLo := by
  rw [splitIntersectionSet_def,
    splitConformalSet_eq_univ_of_conformalQuantile_eq_top sU cal x hqU, Set.inter_univ]

/-- Full-space regime when both conformal quantiles equal `⊤`. -/
theorem splitIntersectionSet_eq_univ_of_top_top (sL sU : 𝒳 → ℝ → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo αHi : ℝ}
    (hqL : conformalQuantile αLo (fun i ↦ sL (cal i).1 (cal i).2) = ⊤)
    (hqU : conformalQuantile αHi (fun i ↦ sU (cal i).1 (cal i).2) = ⊤) :
    splitIntersectionSet sL sU cal x αLo αHi = Set.univ := by
  rw [splitIntersectionSet_eq_right_of_left_top sL sU cal x αHi hqL,
    splitConformalSet_eq_univ_of_conformalQuantile_eq_top sU cal x hqU]

/-- Explicit intersection interval for the one-sided residual score pair:
`[fhat x - qL, fhat x + qU]`. -/
theorem splitIntersectionSet_residual_eq_Icc (fhat : 𝒳 → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ)
    (x : 𝒳) {αLo αHi qL qU : ℝ}
    (hqL : conformalQuantile αLo (fun i ↦ lowerResidualScore fhat (cal i).1 (cal i).2) =
      (qL : EReal))
    (hqU : conformalQuantile αHi (fun i ↦ upperResidualScore fhat (cal i).1 (cal i).2) =
      (qU : EReal)) :
    splitIntersectionSet (lowerResidualScore fhat) (upperResidualScore fhat) cal x αLo αHi =
      Set.Icc (fhat x - qL) (fhat x + qU) :=
  splitIntersectionSet_eq_Icc
    (splitConformalSet_lowerResidualScore_eq_Ici fhat cal x hqL)
    (splitConformalSet_upperResidualScore_eq_Iic fhat cal x hqU)

/-- Explicit intersection interval for the one-sided standardized residual score pair when
`0 < sigmahat x`: `[fhat x - sigmahat x * qL, fhat x + sigmahat x * qU]`. -/
theorem splitIntersectionSet_stdResidual_eq_Icc (fhat sigmahat : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) {x : 𝒳} (hσ : 0 < sigmahat x) {αLo αHi qL qU : ℝ}
    (hqL : conformalQuantile αLo
      (fun i ↦ lowerStdResidualScore fhat sigmahat (cal i).1 (cal i).2) = (qL : EReal))
    (hqU : conformalQuantile αHi
      (fun i ↦ upperStdResidualScore fhat sigmahat (cal i).1 (cal i).2) = (qU : EReal)) :
    splitIntersectionSet (lowerStdResidualScore fhat sigmahat)
      (upperStdResidualScore fhat sigmahat) cal x αLo αHi =
      Set.Icc (fhat x - sigmahat x * qL) (fhat x + sigmahat x * qU) :=
  splitIntersectionSet_eq_Icc
    (splitConformalSet_lowerStdResidualScore_eq_Ici fhat sigmahat cal hσ hqL)
    (splitConformalSet_upperStdResidualScore_eq_Iic fhat sigmahat cal hσ hqU)

/-- Explicit intersection interval for the one-sided truncated quantile score pair:
`[qhatLo x - qL, qhatHi x + qU]` with `0 ≤ qL` and `0 ≤ qU`. -/
theorem splitIntersectionSet_truncQuantile_eq_Icc (qhatLo qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo αHi qL qU : ℝ}
    (hqL : conformalQuantile αLo
      (fun i ↦ lowerTruncQuantileScore qhatLo (cal i).1 (cal i).2) = (qL : EReal))
    (hqU : conformalQuantile αHi
      (fun i ↦ upperTruncQuantileScore qhatHi (cal i).1 (cal i).2) = (qU : EReal)) :
    0 ≤ qL ∧ 0 ≤ qU ∧
      splitIntersectionSet (lowerTruncQuantileScore qhatLo)
        (upperTruncQuantileScore qhatHi) cal x αLo αHi =
        Set.Icc (qhatLo x - qL) (qhatHi x + qU) := by
  have hL := splitConformalSet_lowerTruncQuantileScore_eq_Ici qhatLo cal x hqL
  have hU := splitConformalSet_upperTruncQuantileScore_eq_Iic qhatHi cal x hqU
  exact ⟨hL.1, hU.1, splitIntersectionSet_eq_Icc hL.2 hU.2⟩

/-- Explicit intersection interval for the one-sided signed quantile score pair:
`[qhatLo x - qL, qhatHi x + qU]`. -/
theorem splitIntersectionSet_signedQuantile_eq_Icc (qhatLo qhatHi : 𝒳 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) {αLo αHi qL qU : ℝ}
    (hqL : conformalQuantile αLo
      (fun i ↦ lowerSignedQuantileScore qhatLo (cal i).1 (cal i).2) = (qL : EReal))
    (hqU : conformalQuantile αHi
      (fun i ↦ upperSignedQuantileScore qhatHi (cal i).1 (cal i).2) = (qU : EReal)) :
    splitIntersectionSet (lowerSignedQuantileScore qhatLo)
      (upperSignedQuantileScore qhatHi) cal x αLo αHi =
      Set.Icc (qhatLo x - qL) (qhatHi x + qU) :=
  splitIntersectionSet_eq_Icc
    (splitConformalSet_lowerSignedQuantileScore_eq_Ici qhatLo cal x hqL)
    (splitConformalSet_upperSignedQuantileScore_eq_Iic qhatHi cal x hqU)

end IntersectionInterval

/-! ### 6. Truncated two-sided CQR vs. signed CQR remark -/

section TruncatedVsSignedRemark

variable {𝒳 : Type*}

/-- Taking the positive part of the two-sided CQR score equals the maximum of the lower and upper
truncated one-sided quantile scores. -/
theorem max_twoSidedQuantileScore_zero_eq_max_trunc (qhatLo qhatHi : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    max (twoSidedQuantileScore qhatLo qhatHi x y) 0 =
      max (lowerTruncQuantileScore qhatLo x y) (upperTruncQuantileScore qhatHi x y) := by
  simp only [twoSidedQuantileScore_apply, lowerTruncQuantileScore_apply,
    upperTruncQuantileScore_apply]
  rcases le_total (qhatLo x - y) 0 with h1 | h1 <;>
    rcases le_total (y - qhatHi x) 0 with h2 | h2
  · simp [h1, h2]
  · simp [h1, h2, h1.trans h2]
  · simp [h1, h2, h2.trans h1]
  · rcases le_total (qhatLo x - y) (y - qhatHi x) with h12 | h21
    · simp [h1, h2, h12]
    · simp [h1, h2, h21]

/-- When `qhatHi x ≤ qhatLo x`, the two-sided CQR score is nonnegative and coincides with the
maximum of the truncated one-sided quantile scores. -/
theorem twoSidedQuantileScore_eq_max_trunc_of_le {qhatLo qhatHi : 𝒳 → ℝ} {x : 𝒳}
    (hle : qhatHi x ≤ qhatLo x) (y : ℝ) :
    twoSidedQuantileScore qhatLo qhatHi x y =
      max (lowerTruncQuantileScore qhatLo x y) (upperTruncQuantileScore qhatHi x y) := by
  rw [← max_twoSidedQuantileScore_zero_eq_max_trunc]
  symm
  apply max_eq_left
  rw [twoSidedQuantileScore_apply, le_max_iff]
  by_cases hy : y ≤ qhatLo x
  · exact Or.inl (sub_nonneg.mpr hy)
  · exact Or.inr (sub_nonneg.mpr (hle.trans (le_of_not_ge hy)))

/-- Whenever `qhatLo x < y < qhatHi x`, the two-sided CQR score is strictly negative while the
maximum of the truncated one-sided quantile scores equals `0`. -/
theorem twoSidedQuantileScore_lt_max_trunc_of_mem_Ioo {qhatLo qhatHi : 𝒳 → ℝ} {x : 𝒳} {y : ℝ}
    (hy : y ∈ Set.Ioo (qhatLo x) (qhatHi x)) :
    twoSidedQuantileScore qhatLo qhatHi x y < 0 ∧
      max (lowerTruncQuantileScore qhatLo x y) (upperTruncQuantileScore qhatHi x y) = 0 := by
  rw [twoSidedQuantileScore_apply, lowerTruncQuantileScore_apply, upperTruncQuantileScore_apply,
    max_lt_iff]
  have h1 : qhatLo x - y < 0 := sub_neg.mpr hy.1
  have h2 : y - qhatHi x < 0 := sub_neg.mpr hy.2
  exact ⟨⟨h1, h2⟩, by simp [h1.le, h2.le]⟩

/-- Concrete witness showing `twoSidedQuantileScore` can be strictly less than the maximum of the
truncated one-sided quantile scores when `qhatLo x < qhatHi x`. -/
theorem exists_twoSidedQuantileScore_lt_max_trunc :
    ∃ (qhatLo qhatHi : ℝ → ℝ) (x y : ℝ),
      qhatLo x < qhatHi x ∧ y ∈ Set.Ioo (qhatLo x) (qhatHi x) ∧
      twoSidedQuantileScore qhatLo qhatHi x y <
        max (lowerTruncQuantileScore qhatLo x y) (upperTruncQuantileScore qhatHi x y) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 2, 0, 1, by norm_num, by norm_num, ?_⟩
  have h := twoSidedQuantileScore_lt_max_trunc_of_mem_Ioo
    (qhatLo := fun _ : ℝ ↦ (0 : ℝ)) (qhatHi := fun _ : ℝ ↦ (2 : ℝ)) (x := (0 : ℝ))
    (y := (1 : ℝ)) (by norm_num)
  linarith [h.1, h.2]

/-- When `qhatLo x ≤ y`, the lower truncated score vanishes, so the maximum of the two truncated
scores reduces to the upper truncated quantile score. -/
theorem max_trunc_eq_upper_of_le {qhatLo qhatHi : 𝒳 → ℝ} {x : 𝒳} {y : ℝ}
    (hlo : qhatLo x ≤ y) :
    max (lowerTruncQuantileScore qhatLo x y) (upperTruncQuantileScore qhatHi x y) =
      upperTruncQuantileScore qhatHi x y := by
  rw [lowerTruncQuantileScore_apply, max_eq_right (sub_nonpos.mpr hlo)]
  exact max_eq_right (upperTruncQuantileScore_nonneg qhatHi x y)

/-- When `y ≤ qhatHi x`, the upper truncated score vanishes, so the maximum of the two truncated
scores reduces to the lower truncated quantile score. -/
theorem max_trunc_eq_lower_of_le {qhatLo qhatHi : 𝒳 → ℝ} {x : 𝒳} {y : ℝ}
    (hhi : y ≤ qhatHi x) :
    max (lowerTruncQuantileScore qhatLo x y) (upperTruncQuantileScore qhatHi x y) =
      lowerTruncQuantileScore qhatLo x y := by
  rw [upperTruncQuantileScore_apply, max_eq_right (sub_nonpos.mpr hhi)]
  exact max_eq_left (lowerTruncQuantileScore_nonneg qhatLo x y)

/-- As the lower quantile predictor `M` tends to `-∞`, the maximum of the truncated one-sided
quantile scores converges to `upperTruncQuantileScore qhatHi x y`. -/
theorem tendsto_max_trunc_atBot (qhatHi : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    Filter.Tendsto
      (fun M : ℝ ↦
        max (lowerTruncQuantileScore (fun _ ↦ M) x y) (upperTruncQuantileScore qhatHi x y))
      Filter.atBot (𝓝 (upperTruncQuantileScore qhatHi x y)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_le_atBot y] with M hM
  exact (max_trunc_eq_upper_of_le (qhatLo := fun _ ↦ M) hM).symm

/-- As the upper quantile predictor `M` tends to `+∞`, the maximum of the truncated one-sided
quantile scores converges to `lowerTruncQuantileScore qhatLo x y`. -/
theorem tendsto_max_trunc_atTop (qhatLo : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    Filter.Tendsto
      (fun M : ℝ ↦
        max (lowerTruncQuantileScore qhatLo x y) (upperTruncQuantileScore (fun _ ↦ M) x y))
      Filter.atTop (𝓝 (lowerTruncQuantileScore qhatLo x y)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop y] with M hM
  exact (max_trunc_eq_lower_of_le (qhatHi := fun _ ↦ M) hM).symm

end TruncatedVsSignedRemark

end Papers.arxiv_2606_18199
