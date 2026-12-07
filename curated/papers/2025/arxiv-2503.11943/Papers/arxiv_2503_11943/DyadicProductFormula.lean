module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Medina, "Integrating Product
   Coefficients for Improved 3D LiDAR Data Classification", arXiv:2503.11943 (v1),
   https://arxiv.org/abs/2503.11943v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11943.Defs
public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dyadic Product Formula Representation, Example 1, and Scale Counts

Formalization of Section 3 of `arXiv:2503.11943v1`:
* Single-split product coefficients (`\label{eqn:1}`, Eq. (3)) and Haar-like step
  functions (`\label{Haar-like}`, Eq. (4)), recalled directly from
  `PaperLib.MeasureTheory.Measure.DyadicProductFormula`.
* Example 1 (`\label{eqn:1X}`, Eq. (5), lines 247–266): both for any finite
  measure $\mu$ and naive halving measure $dy$ on a measurable partition $X = L \sqcup R$ with
  $\mu(X) = 1$, $\mu(L) = 1/4$, $\mu(R) = 3/4$, and on the concrete `[0, 1]` witness
  `exampleScale0Measure`.
* Exact per-level and cumulative node counts on `DyadicTree.complete n`
  (`card_level_nonLeaf_complete`, `scale2_level_card_ne_three`), formally recording the line 267
  discrepancy (`"scale 2 (3 coefficients.)"` vs. $2^2 = 4$ scale-2 coefficients and cumulative
  depth-2 count $3$).
* All three parts of Lemma 1 (`\label{lemma1}`, Dyadic Product Formula Representation, lines
  277–304) specialized from `MeasureTheory.DyadicPartition`, together with non-degenerate
  unit-interval witnesses and boundary-constraint sharpness counterexamples.

## Main declarations

* `Papers.arxiv_2503_11943.eq1_left`, `Papers.arxiv_2503_11943.eq2_right`,
  `Papers.arxiv_2503_11943.eq3_quotient`, `Papers.arxiv_2503_11943.productCoeff_unique`,
  `Papers.arxiv_2503_11943.abs_productCoeff_le_one`,
  `Papers.arxiv_2503_11943.productCoeff_mem_Icc`.
* `Papers.arxiv_2503_11943.exampleScale0_general`,
  `Papers.arxiv_2503_11943.scale0NaiveMeasure`,
  `Papers.arxiv_2503_11943.exampleScale0Measure`,
  `Papers.arxiv_2503_11943.exampleScale0_productCoeff_eq`,
  `Papers.arxiv_2503_11943.exampleScale0_product_formula`,
  `Papers.arxiv_2503_11943.exampleScale0Measure_eq_withDensity`.
* `Papers.arxiv_2503_11943.card_level_nonLeaf_complete`,
  `Papers.arxiv_2503_11943.scale2_level_card_ne_three`,
  `Papers.arxiv_2503_11943.cumulative_coeffs_depth1_depth2_depth3`.
* `Papers.arxiv_2503_11943.lemma1_part1_representation`,
  `Papers.arxiv_2503_11943.lemma1_part1_eqOn_generateFrom`,
  `Papers.arxiv_2503_11943.lemma1_part1_unique`,
  `Papers.arxiv_2503_11943.lemma1_part2_mem_Ioo`,
  `Papers.arxiv_2503_11943.lemma1_part3_mem_Icc_iff`.

## Source correspondence

* `IntegratingProductCoefficientsforImproved3DLiDARDataClassificationL.tex` (`arXiv:2503.11943v1`):
  - Definition 1, Eq. (3) (lines 210–235): `eq1_left`,
    `eq2_right`, `eq3_quotient`, `productCoeff_unique`, `abs_productCoeff_le_one`.
  - `\label{Haar-like}`, Eq. (4) (lines 235–239): `haarLike_eq_one_of_mem_left`,
    `haarLike_eq_neg_one_of_mem_right`, `haarLike_eq_zero_of_notMem_union`,
    `haarLike_eq_zero_of_mem_diff`.
  - Example 1, Eq. (5) (lines 247–266):
    `exampleScale0_general`, `scale0NaiveMeasure`, `exampleScale0Measure`,
    `exampleScale0_productCoeff_eq`, `exampleScale0_product_formula`,
    `exampleScale0Measure_eq_withDensity`.
  - Line 267 scale-count remark: `card_level_nonLeaf_complete`, `scale2_level_card_ne_three`,
    `cumulative_coeffs_depth1_depth2_depth3`.
  - `\label{lemma1}` (lines 277–304): `lemma1_part1_representation`,
    `lemma1_part1_eqOn_generateFrom`, `lemma1_part1_unique`, `lemma1_part2_mem_Ioo`,
    `lemma1_part3_mem_Icc_iff`.

## Formalization Notes

* `IntegratingProductCoefficientsforImproved3DLiDARDataClassificationL.tex:267` writes
  `"scale 2 (3 coefficients.)"` whereas scale $2$ has $2^2 = 4$ coefficients (as stated in Figure 4,
  line 352) and `3` is the cumulative total $2^0 + 2^1 = 3$ up to depth $2$; verified by
  `scale2_level_card_ne_three` and `cumulative_coeffs_depth1_depth2_depth3`.
-/

public section

namespace Papers.arxiv_2503_11943

open MeasureTheory Set
open scoped BigOperators ENNReal

/-! ### 1. Single-Split Product Coefficients (Equations (1)–(3)) & Haar-Like Functions (Eq. (4)) -/

section SingleSplit

variable {α : Type*} [MeasurableSpace α]

/-- Equation (1): $\mu(L(S)) = \frac{1}{2}(1 + a_S)\mu(S)$ on a disjoint measurable split
$S = L \sqcup R$ when $\mu(S) < \infty$. -/
theorem eq1_left (μ : Measure α) {S L R : Set α} (hR : MeasurableSet R) (hdisj : Disjoint L R)
    (hunion : S = L ∪ R) (hSfin : μ S ≠ ⊤ := by finiteness) :
    μ.real L = (1 / 2 : ℝ) * (1 + productCoeff μ S L R) * μ.real S :=
  measureReal_left_eq_of_productCoeff μ hR hdisj hunion hSfin

/-- Equation (2): $\mu(R(S)) = \frac{1}{2}(1 - a_S)\mu(S)$ on a disjoint measurable split
$S = L \sqcup R$ when $\mu(S) < \infty$. -/
theorem eq2_right (μ : Measure α) {S L R : Set α} (hR : MeasurableSet R) (hdisj : Disjoint L R)
    (hunion : S = L ∪ R) (hSfin : μ S ≠ ⊤ := by finiteness) :
    μ.real R = (1 / 2 : ℝ) * (1 - productCoeff μ S L R) * μ.real S :=
  measureReal_right_eq_of_productCoeff μ hR hdisj hunion hSfin

/-- Equation (3): when $\mu(S) > 0$ (and $\mu(S) < \infty$),
$a_S = (\mu(L(S)) - \mu(R(S))) / \mu(S)$. -/
theorem eq3_quotient {μ : Measure α} {S L R : Set α} (hS : μ.real S ≠ 0) :
    productCoeff μ S L R = (μ.real L - μ.real R) / μ.real S :=
  productCoeff_of_measureReal_ne_zero hS

/-- Zero-mass convention: when $\mu(S) = 0$, $a_S$ is assigned value $0$. -/
theorem productCoeff_zero_of_measureReal_eq_zero {μ : Measure α} {S L R : Set α}
    (hS : μ.real S = 0) :
    productCoeff μ S L R = 0 :=
  productCoeff_of_measureReal_eq_zero hS

/-- Uniqueness of the solution $a_S$ to Equations (1)–(2) when $\mu(S) \neq 0$. -/
theorem productCoeff_unique {μ : Measure α} {S L R : Set α} (hS : μ.real S ≠ 0) {a : ℝ}
    (hL : μ.real L = (1 / 2 : ℝ) * (1 + a) * μ.real S)
    (hR : μ.real R = (1 / 2 : ℝ) * (1 - a) * μ.real S) :
    a = productCoeff μ S L R :=
  MeasureTheory.productCoeff_unique hS hL hR

/-- Uniform bound $|a_S| \le 1$ on any disjoint measurable split $S = L \sqcup R$ with
$\mu(S) < \infty$. -/
theorem abs_productCoeff_le_one (μ : Measure α) {S L R : Set α} (hR : MeasurableSet R)
    (hdisj : Disjoint L R) (hunion : S = L ∪ R) (hSfin : μ S ≠ ⊤ := by finiteness) :
    |productCoeff μ S L R| ≤ 1 :=
  MeasureTheory.abs_productCoeff_le_one μ hR hdisj hunion hSfin

/-- Membership $a_S \in [-1, 1]$ on any disjoint measurable split $S = L \sqcup R$ with
$\mu(S) < \infty$. -/
theorem productCoeff_mem_Icc (μ : Measure α) {S L R : Set α} (hR : MeasurableSet R)
    (hdisj : Disjoint L R) (hunion : S = L ∪ R) (hSfin : μ S ≠ ⊤ := by finiteness) :
    productCoeff μ S L R ∈ Set.Icc (-1 : ℝ) 1 :=
  MeasureTheory.productCoeff_mem_Icc μ hR hdisj hunion hSfin

end SingleSplit

section HaarLike

variable {α : Type*}

/-- Equation (4): $h_S(x) = 1$ for $x \in L(S)$ when $L(S)$ and $R(S)$ are disjoint. -/
theorem haarLike_eq_one_of_mem_left {L R : Set α} (hdisj : Disjoint L R) {x : α} (hx : x ∈ L) :
    haarLike L R x = 1 :=
  haarLike_of_mem_left hdisj hx

/-- Equation (4): $h_S(x) = -1$ for $x \in R(S)$ when $L(S)$ and $R(S)$ are disjoint. -/
theorem haarLike_eq_neg_one_of_mem_right {L R : Set α} (hdisj : Disjoint L R) {x : α}
    (hx : x ∈ R) :
    haarLike L R x = -1 :=
  haarLike_of_mem_right hdisj hx

/-- Equation (4): $h_S(x) = 0$ for $x \notin L(S) \cup R(S)$. -/
theorem haarLike_eq_zero_of_notMem_union {L R : Set α} {x : α} (hx : x ∉ L ∪ R) :
    haarLike L R x = 0 :=
  haarLike_of_notMem_union hx

/-- Equation (4): $h_S(x) = 0$ for $x \in X \setminus S$ when $S = L(S) \cup R(S) \subseteq X$. -/
theorem haarLike_eq_zero_of_mem_diff {X S L R : Set α} (hunion : S = L ∪ R) {x : α}
    (hx : x ∈ X \ S) :
    haarLike L R x = 0 :=
  haarLike_of_notMem_union (hunion ▸ hx.2)

end HaarLike

/-! ### 2. Example 1 (Equations (1X)–(2X) and Equation (5)) -/

/-- General form of Example 1 (`\label{eqn:1X}`, Eq. (5)): for any measures
$\mu$ and $dy$ on a disjoint measurable split $X = L \sqcup R$ satisfying $\mu(X) = 1$,
$\mu(L) = 1/4$, $\mu(R) = 3/4$, $dy(X) = 1$, $dy(L) = 1/2$, and $dy(R) = 1/2$, the product
coefficient is uniquely $a_X = -1/2$ and $\mu = \mu(X)(1 + a_X h_X)\,dy$ holds on $X$, $L$, and
$R$. -/
theorem exampleScale0_general {α : Type*} [MeasurableSpace α] (μ dy : Measure α)
    [IsFiniteMeasure dy] {X L R : Set α} (hL : MeasurableSet L) (hR : MeasurableSet R)
    (hdisj : Disjoint L R) (hunion : X = L ∪ R)
    (hμX : μ.real X = 1) (hμL : μ.real L = 1 / 4) (hμR : μ.real R = 3 / 4)
    (hdyL : dy.real L = 1 / 2) (hdyR : dy.real R = 1 / 2) :
    let a := productCoeff μ X L R
    let h := haarLike L R
    a = -1 / 2 ∧
    (∀ b : ℝ,
      μ.real L = (1 / 2 : ℝ) * (1 + b) * μ.real X →
      μ.real R = (1 / 2 : ℝ) * (1 - b) * μ.real X →
      b = -1 / 2) ∧
    (∫ x in X, μ.real X * (1 + a * h x) ∂dy = μ.real X) ∧
    (∫ x in L, μ.real X * (1 + a * h x) ∂dy = μ.real L) ∧
    (∫ x in R, μ.real X * (1 + a * h x) ∂dy = μ.real R) := by
  dsimp only
  have ha : productCoeff μ X L R = -1 / 2 := by
    rw [productCoeff_of_measureReal_ne_zero (by rw [hμX]; norm_num), hμL, hμR, hμX]
    norm_num
  refine ⟨ha, ?_, ?_, ?_, ?_⟩
  · intro b hbL hbR
    rw [hμX, hμL] at hbL
    rw [hμX, hμR] at hbR
    linarith
  · have hL_congr :
        (∫ x in L, μ.real X * (1 + productCoeff μ X L R * haarLike L R x) ∂dy) =
        ∫ _x in L, (1 / 2 : ℝ) ∂dy :=
      setIntegral_congr_fun hL fun x hx ↦ by
        rw [ha, hμX, haarLike_of_mem_left hdisj hx]; ring
    have hR_congr :
        (∫ x in R, μ.real X * (1 + productCoeff μ X L R * haarLike L R x) ∂dy) =
        ∫ _x in R, (3 / 2 : ℝ) ∂dy :=
      setIntegral_congr_fun hR fun x hx ↦ by
        rw [ha, hμX, haarLike_of_mem_right hdisj hx]; ring
    have hL_int :
        (∫ x in L, μ.real X * (1 + productCoeff μ X L R * haarLike L R x) ∂dy) = 1 / 4 := by
      rw [hL_congr, setIntegral_const, smul_eq_mul, hdyL]; ring
    have hR_int :
        (∫ x in R, μ.real X * (1 + productCoeff μ X L R * haarLike L R x) ∂dy) = 3 / 4 := by
      rw [hR_congr, setIntegral_const, smul_eq_mul, hdyR]; ring
    have hint :
        Integrable (fun x ↦ μ.real X * (1 + productCoeff μ X L R * haarLike L R x)) dy := by
      refine Integrable.of_bound
        ((measurable_const.mul (measurable_const.add
          (measurable_const.mul (measurable_haarLike hL hR)))).aestronglyMeasurable)
        (|μ.real X| * 2) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      have habs := abs_haarLike_le_one hdisj x
      have ha_abs : |productCoeff μ X L R| ≤ 1 := by rw [ha]; norm_num
      have h1 : |1 + productCoeff μ X L R * haarLike L R x| ≤ 2 := by
        calc |1 + productCoeff μ X L R * haarLike L R x|
            ≤ |1| + |productCoeff μ X L R * haarLike L R x| := abs_add_le _ _
          _ = 1 + |productCoeff μ X L R| * |haarLike L R x| := by rw [abs_one, abs_mul]
          _ ≤ 1 + 1 * 1 := by
            nlinarith [abs_nonneg (productCoeff μ X L R), abs_nonneg (haarLike L R x)]
          _ = 2 := by norm_num
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hsplit_int :
        (∫ x in X, μ.real X * (1 + productCoeff μ X L R * haarLike L R x) ∂dy) =
          (∫ x in L, μ.real X * (1 + productCoeff μ X L R * haarLike L R x) ∂dy) +
            (∫ x in R, μ.real X * (1 + productCoeff μ X L R * haarLike L R x) ∂dy) := by
      let f : α → ℝ := fun x ↦ μ.real X * (1 + productCoeff μ X L R * haarLike L R x)
      change (∫ x in X, f x ∂dy) = (∫ x in L, f x ∂dy) + (∫ x in R, f x ∂dy)
      rw [hunion, setIntegral_union hdisj hR hint.integrableOn hint.integrableOn]
    rw [hsplit_int, hL_int, hR_int, hμX]
    norm_num
  · have hL_congr :
        (∫ x in L, μ.real X * (1 + productCoeff μ X L R * haarLike L R x) ∂dy) =
        ∫ _x in L, (1 / 2 : ℝ) ∂dy :=
      setIntegral_congr_fun hL fun x hx ↦ by
        rw [ha, hμX, haarLike_of_mem_left hdisj hx]; ring
    rw [hL_congr, setIntegral_const, smul_eq_mul, hdyL, hμL]
    ring
  · have hR_congr :
        (∫ x in R, μ.real X * (1 + productCoeff μ X L R * haarLike L R x) ∂dy) =
        ∫ _x in R, (3 / 2 : ℝ) ∂dy :=
      setIntegral_congr_fun hR fun x hx ↦ by
        rw [ha, hμX, haarLike_of_mem_right hdisj hx]; ring
    rw [hR_congr, setIntegral_const, smul_eq_mul, hdyR, hμR]
    ring

/-- The scale-$0$ parent set $X = [0, 1] \subset \mathbb{R}$. -/
def scale0Root : Set ℝ := Set.Icc 0 1

/-- The scale-$0$ left child $L(X) = [0, 1/2) \subset \mathbb{R}$. -/
noncomputable def scale0Left : Set ℝ := Set.Ico 0 (1 / 2)

/-- The scale-$0$ right child $R(X) = [1/2, 1] \subset \mathbb{R}$. -/
noncomputable def scale0Right : Set ℝ := Set.Icc (1 / 2) 1

theorem scale0Root_def : scale0Root = Set.Icc 0 1 := by rw [scale0Root]
theorem scale0Left_def : scale0Left = Set.Ico 0 (1 / 2) := by rw [scale0Left]
theorem scale0Right_def : scale0Right = Set.Icc (1 / 2) 1 := by rw [scale0Right]

theorem disjoint_scale0Left_scale0Right : Disjoint scale0Left scale0Right :=
  Set.disjoint_left.2 fun _ hL hR ↦ by
    rw [scale0Left_def, Set.mem_Ico] at hL
    rw [scale0Right_def, Set.mem_Icc] at hR
    linarith

theorem scale0Root_eq_union : scale0Root = scale0Left ∪ scale0Right := by
  rw [scale0Root_def, scale0Left_def, scale0Right_def]
  exact (Set.Ico_union_Icc_eq_Icc (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
    (by norm_num) (by norm_num)).symm

/-- The naive Lebesgue dyadic measure $dy$ on $X = [0, 1]$. -/
noncomputable def scale0NaiveMeasure : Measure ℝ := volume.restrict scale0Root

theorem scale0NaiveMeasure_def : scale0NaiveMeasure = volume.restrict scale0Root := by
  rw [scale0NaiveMeasure]

instance instIsFiniteMeasureScale0NaiveMeasure : IsFiniteMeasure scale0NaiveMeasure := by
  rw [scale0NaiveMeasure_def, scale0Root_def]
  infer_instance

@[simp] theorem scale0NaiveMeasure_real_root :
    scale0NaiveMeasure.real scale0Root = 1 := by
  rw [scale0NaiveMeasure_def, scale0Root_def, measureReal_restrict_apply measurableSet_Icc,
    Set.inter_self, measureReal_def, Real.volume_Icc]
  norm_num

@[simp] theorem scale0NaiveMeasure_real_left :
    scale0NaiveMeasure.real scale0Left = 1 / 2 := by
  have hsub : scale0Left ⊆ scale0Root := by
    rw [scale0Root_eq_union]; exact Set.subset_union_left
  rw [scale0NaiveMeasure_def, scale0Left_def, measureReal_restrict_apply measurableSet_Ico,
    ← scale0Left_def, Set.inter_eq_left.mpr hsub, scale0Left_def, measureReal_def, Real.volume_Ico,
    ENNReal.toReal_ofReal (by norm_num)]
  ring

@[simp] theorem scale0NaiveMeasure_real_right :
    scale0NaiveMeasure.real scale0Right = 1 / 2 := by
  have hsub : scale0Right ⊆ scale0Root := by
    rw [scale0Root_eq_union]; exact Set.subset_union_right
  rw [scale0NaiveMeasure_def, scale0Right_def, measureReal_restrict_apply measurableSet_Icc,
    ← scale0Right_def, Set.inter_eq_left.mpr hsub, scale0Right_def, measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  ring

/-- Concrete witness measure $\mu$ on $X = [0, 1]$ for Example 1 with $\mu(X) = 1$,
$\mu(L(X)) = 1/4$, and $\mu(R(X)) = 3/4$. -/
noncomputable def exampleScale0Measure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict scale0Left + (3 / 2 : ℝ≥0∞) • volume.restrict scale0Right

theorem exampleScale0Measure_def :
    exampleScale0Measure =
      (1 / 2 : ℝ≥0∞) • volume.restrict scale0Left +
        (3 / 2 : ℝ≥0∞) • volume.restrict scale0Right := by
  rw [exampleScale0Measure]

instance instIsFiniteMeasureExampleScale0Measure : IsFiniteMeasure exampleScale0Measure := by
  constructor
  rw [exampleScale0Measure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    scale0Left_def, scale0Right_def, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    Real.volume_Ico, Real.volume_Icc]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (ENNReal.div_lt_top (by norm_num) (by norm_num)) ENNReal.ofReal_lt_top,
     ENNReal.mul_lt_top (ENNReal.div_lt_top (by norm_num) (by norm_num)) ENNReal.ofReal_lt_top⟩

/-- The concrete Example 1 measure satisfies $\mu(L(X)) = 1/4$. -/
@[simp] theorem exampleScale0Measure_real_left :
    exampleScale0Measure.real scale0Left = 1 / 4 := by
  have hdisj : scale0Right ∩ scale0Left = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp disjoint_scale0Left_scale0Right.symm
  rw [exampleScale0Measure_def, measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, scale0Left_def, Measure.restrict_apply measurableSet_Ico,
    Measure.restrict_apply measurableSet_Ico, Set.inter_self, ← scale0Left_def,
    Set.inter_comm scale0Left scale0Right, hdisj, measure_empty, mul_zero, add_zero,
    scale0Left_def, Real.volume_Ico]
  norm_num

/-- The concrete Example 1 measure satisfies $\mu(R(X)) = 3/4$. -/
@[simp] theorem exampleScale0Measure_real_right :
    exampleScale0Measure.real scale0Right = 3 / 4 := by
  have hdisj : scale0Left ∩ scale0Right = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp disjoint_scale0Left_scale0Right
  rw [exampleScale0Measure_def, measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, scale0Right_def, Measure.restrict_apply measurableSet_Icc,
    Measure.restrict_apply measurableSet_Icc, Set.inter_self, ← scale0Right_def,
    Set.inter_comm scale0Right scale0Left, hdisj, measure_empty, mul_zero, zero_add,
    scale0Right_def, Real.volume_Icc]
  norm_num

/-- The concrete Example 1 measure satisfies $\mu(X) = 1$. -/
@[simp] theorem exampleScale0Measure_real_root :
    exampleScale0Measure.real scale0Root = 1 := by
  have hR : MeasurableSet scale0Right := by rw [scale0Right_def]; exact measurableSet_Icc
  rw [scale0Root_eq_union, measureReal_union disjoint_scale0Left_scale0Right hR,
    exampleScale0Measure_real_left, exampleScale0Measure_real_right]
  norm_num

/-- In Example 1, the concrete witness gives product coefficient $a_X = -1/2$. -/
theorem exampleScale0_productCoeff_eq :
    productCoeff exampleScale0Measure scale0Root scale0Left scale0Right = -1 / 2 := by
  have hgen := exampleScale0_general exampleScale0Measure scale0NaiveMeasure
    (by rw [scale0Left_def]; exact measurableSet_Ico)
    (by rw [scale0Right_def]; exact measurableSet_Icc)
    disjoint_scale0Left_scale0Right scale0Root_eq_union
    exampleScale0Measure_real_root exampleScale0Measure_real_left exampleScale0Measure_real_right
    scale0NaiveMeasure_real_left scale0NaiveMeasure_real_right
  exact hgen.1

/-- Equation (5) for the concrete scale-$0$ example measure on $[0, 1]$:
$\mu = \mu(X)(1 + a_X h_X)\,dy$ holds on $X$, $L(X)$, and $R(X)$. -/
theorem exampleScale0_product_formula :
    let a := productCoeff exampleScale0Measure scale0Root scale0Left scale0Right
    let h := haarLike scale0Left scale0Right
    (∫ x in scale0Root, exampleScale0Measure.real scale0Root * (1 + a * h x)
      ∂scale0NaiveMeasure = exampleScale0Measure.real scale0Root) ∧
    (∫ x in scale0Left, exampleScale0Measure.real scale0Root * (1 + a * h x)
      ∂scale0NaiveMeasure = exampleScale0Measure.real scale0Left) ∧
    (∫ x in scale0Right, exampleScale0Measure.real scale0Root * (1 + a * h x)
      ∂scale0NaiveMeasure = exampleScale0Measure.real scale0Right) := by
  have hgen := exampleScale0_general exampleScale0Measure scale0NaiveMeasure
    (by rw [scale0Left_def]; exact measurableSet_Ico)
    (by rw [scale0Right_def]; exact measurableSet_Icc)
    disjoint_scale0Left_scale0Right scale0Root_eq_union
    exampleScale0Measure_real_root exampleScale0Measure_real_left exampleScale0Measure_real_right
    scale0NaiveMeasure_real_left scale0NaiveMeasure_real_right
  exact hgen.2.2

/-- Full measure-level equality for Equation (5) in Example 1:
$\mu = \mu(X)(1 + a_X h_X)\,dy$ as Borel measures on $\mathbb{R}$. -/
theorem exampleScale0Measure_eq_withDensity :
    let a := productCoeff exampleScale0Measure scale0Root scale0Left scale0Right
    let h := haarLike scale0Left scale0Right
    exampleScale0Measure =
      scale0NaiveMeasure.withDensity
        (fun x ↦ ENNReal.ofReal (exampleScale0Measure.real scale0Root * (1 + a * h x))) := by
  have ha : productCoeff exampleScale0Measure scale0Root scale0Left scale0Right = -1 / 2 :=
    exampleScale0_productCoeff_eq
  have hL_meas : MeasurableSet scale0Left := by rw [scale0Left_def]; exact measurableSet_Ico
  have hR_meas : MeasurableSet scale0Right := by rw [scale0Right_def]; exact measurableSet_Icc
  have hRoot_meas : MeasurableSet scale0Root := by rw [scale0Root_def]; exact measurableSet_Icc
  ext E hE
  rw [withDensity_apply _ hE]
  have hsplit : ∀ μ : Measure ℝ,
      μ E = μ (E ∩ scale0Left) + μ (E ∩ scale0Right) + μ (E ∩ scale0Rootᶜ) := by
    intro μ
    have hE_eq : E = (E ∩ scale0Left) ∪ (E ∩ scale0Right) ∪ (E ∩ scale0Rootᶜ) := by
      rw [← Set.inter_union_distrib_left, ← scale0Root_eq_union, ← Set.inter_union_distrib_left,
        Set.union_compl_self, Set.inter_univ]
    have hd1 : Disjoint (E ∩ scale0Left) (E ∩ scale0Right) :=
      disjoint_scale0Left_scale0Right.mono Set.inter_subset_right Set.inter_subset_right
    have hd2 : Disjoint ((E ∩ scale0Left) ∪ (E ∩ scale0Right)) (E ∩ scale0Rootᶜ) := by
      rw [← Set.inter_union_distrib_left, ← scale0Root_eq_union]
      exact disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
    calc μ E
      _ = μ (((E ∩ scale0Left) ∪ (E ∩ scale0Right)) ∪ (E ∩ scale0Rootᶜ)) := by rw [← hE_eq]
      _ = μ ((E ∩ scale0Left) ∪ (E ∩ scale0Right)) + μ (E ∩ scale0Rootᶜ) :=
        measure_union hd2 (hE.inter hRoot_meas.compl)
      _ = μ (E ∩ scale0Left) + μ (E ∩ scale0Right) + μ (E ∩ scale0Rootᶜ) := by
        rw [measure_union hd1 (hE.inter hR_meas)]
  have hsplit_lin :
      (∫⁻ x in E, ENNReal.ofReal (exampleScale0Measure.real scale0Root *
        (1 + productCoeff exampleScale0Measure scale0Root scale0Left scale0Right *
          haarLike scale0Left scale0Right x)) ∂scale0NaiveMeasure) =
        (∫⁻ x in E ∩ scale0Left, ENNReal.ofReal (1 / 2) ∂scale0NaiveMeasure) +
        (∫⁻ x in E ∩ scale0Right, ENNReal.ofReal (3 / 2) ∂scale0NaiveMeasure) +
        (∫⁻ x in E ∩ scale0Rootᶜ, ENNReal.ofReal (1) ∂scale0NaiveMeasure) := by
    have hm_set : (fun x ↦ ENNReal.ofReal (exampleScale0Measure.real scale0Root *
        (1 + productCoeff exampleScale0Measure scale0Root scale0Left scale0Right *
          haarLike scale0Left scale0Right x))) =
        (fun x ↦ ENNReal.ofReal (exampleScale0Measure.real scale0Root *
          (1 + (-1 / 2 : ℝ) * haarLike scale0Left scale0Right x))) := by
      simp [ha]
    let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (exampleScale0Measure.real scale0Root *
      (1 + productCoeff exampleScale0Measure scale0Root scale0Left scale0Right *
        haarLike scale0Left scale0Right x))
    have hE_eq : E = (E ∩ scale0Left) ∪ (E ∩ scale0Right) ∪ (E ∩ scale0Rootᶜ) := by
      rw [← Set.inter_union_distrib_left, ← scale0Root_eq_union, ← Set.inter_union_distrib_left,
        Set.union_compl_self, Set.inter_univ]
    have hd1 : Disjoint (E ∩ scale0Left) (E ∩ scale0Right) :=
      disjoint_scale0Left_scale0Right.mono Set.inter_subset_right Set.inter_subset_right
    have hd2 : Disjoint ((E ∩ scale0Left) ∪ (E ∩ scale0Right)) (E ∩ scale0Rootᶜ) := by
      rw [← Set.inter_union_distrib_left, ← scale0Root_eq_union]
      exact disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num
    have h3half : ENNReal.ofReal (3 / 2 : ℝ) = (3 / 2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num
    have hL : (∫⁻ x in E ∩ scale0Left, f x ∂scale0NaiveMeasure) =
        ∫⁻ _x in E ∩ scale0Left, ENNReal.ofReal (1 / 2) ∂scale0NaiveMeasure := by
      refine setLIntegral_congr_fun (hE.inter hL_meas) fun x hx ↦ ?_
      have hval : exampleScale0Measure.real scale0Root *
          (1 + productCoeff exampleScale0Measure scale0Root scale0Left scale0Right *
            haarLike scale0Left scale0Right x) = 1 / 2 := by
        rw [exampleScale0Measure_real_root, ha,
          haarLike_of_mem_left disjoint_scale0Left_scale0Right hx.2]
        norm_num
      simp only [f, hval]
    have hR : (∫⁻ x in E ∩ scale0Right, f x ∂scale0NaiveMeasure) =
        ∫⁻ _x in E ∩ scale0Right, ENNReal.ofReal (3 / 2) ∂scale0NaiveMeasure := by
      refine setLIntegral_congr_fun (hE.inter hR_meas) fun x hx ↦ ?_
      have hval : exampleScale0Measure.real scale0Root *
          (1 + productCoeff exampleScale0Measure scale0Root scale0Left scale0Right *
            haarLike scale0Left scale0Right x) = 3 / 2 := by
        rw [exampleScale0Measure_real_root, ha,
          haarLike_of_mem_right disjoint_scale0Left_scale0Right hx.2]
        norm_num
      simp only [f, hval]
    have hC : (∫⁻ x in E ∩ scale0Rootᶜ, f x ∂scale0NaiveMeasure) =
        ∫⁻ _x in E ∩ scale0Rootᶜ, ENNReal.ofReal (1) ∂scale0NaiveMeasure := by
      refine setLIntegral_congr_fun (hE.inter hRoot_meas.compl) fun x hx ↦ ?_
      have hx' : x ∉ scale0Left ∪ scale0Right := by
        rw [← scale0Root_eq_union]; exact hx.2
      simp [f, ha, haarLike_of_notMem_union hx']
    change (∫⁻ x in E, f x ∂scale0NaiveMeasure) = _
    calc ∫⁻ x in E, f x ∂scale0NaiveMeasure
      _ = ∫⁻ x in ((E ∩ scale0Left) ∪ (E ∩ scale0Right)) ∪ (E ∩ scale0Rootᶜ),
          f x ∂scale0NaiveMeasure := by rw [← hE_eq]
      _ = (∫⁻ x in (E ∩ scale0Left) ∪ (E ∩ scale0Right), f x ∂scale0NaiveMeasure) +
          (∫⁻ x in E ∩ scale0Rootᶜ, f x ∂scale0NaiveMeasure) :=
        lintegral_union (hE.inter hRoot_meas.compl) hd2
      _ = (∫⁻ x in E ∩ scale0Left, f x ∂scale0NaiveMeasure) +
          (∫⁻ x in E ∩ scale0Right, f x ∂scale0NaiveMeasure) +
          (∫⁻ x in E ∩ scale0Rootᶜ, f x ∂scale0NaiveMeasure) := by
        rw [lintegral_union (hE.inter hR_meas) hd1]
      _ = _ := by rw [hL, hR, hC]
  rw [hsplit exampleScale0Measure, hsplit_lin]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num
  have h3half : ENNReal.ofReal (3 / 2 : ℝ) = (3 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num
  have h1 : exampleScale0Measure (E ∩ scale0Left) =
      ∫⁻ _x in E ∩ scale0Left, ENNReal.ofReal (1 / 2) ∂scale0NaiveMeasure := by
    have hdisj : (E ∩ scale0Left) ∩ scale0Right = ∅ := by
      rw [Set.inter_assoc, Set.disjoint_iff_inter_eq_empty.mp disjoint_scale0Left_scale0Right,
        Set.inter_empty]
    have hsub : E ∩ scale0Left ⊆ scale0Root :=
      Set.inter_subset_right.trans (by rw [scale0Root_eq_union]; exact Set.subset_union_left)
    rw [setLIntegral_const, scale0NaiveMeasure_def,
      Measure.restrict_apply (hE.inter hL_meas), Set.inter_eq_left.mpr hsub,
      exampleScale0Measure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.restrict_apply (hE.inter hL_meas), Measure.restrict_apply (hE.inter hL_meas),
      Set.inter_assoc, Set.inter_self, hdisj, measure_empty, mul_zero, add_zero, hhalf, mul_comm]
  have h2 : exampleScale0Measure (E ∩ scale0Right) =
      ∫⁻ _x in E ∩ scale0Right, ENNReal.ofReal (3 / 2) ∂scale0NaiveMeasure := by
    have hdisj : (E ∩ scale0Right) ∩ scale0Left = ∅ := by
      rw [Set.inter_assoc,
        Set.disjoint_iff_inter_eq_empty.mp disjoint_scale0Left_scale0Right.symm, Set.inter_empty]
    have hsub : E ∩ scale0Right ⊆ scale0Root :=
      Set.inter_subset_right.trans (by rw [scale0Root_eq_union]; exact Set.subset_union_right)
    rw [setLIntegral_const, scale0NaiveMeasure_def,
      Measure.restrict_apply (hE.inter hR_meas), Set.inter_eq_left.mpr hsub,
      exampleScale0Measure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.restrict_apply (hE.inter hR_meas), Measure.restrict_apply (hE.inter hR_meas),
      hdisj, measure_empty, mul_zero, zero_add, Set.inter_assoc, Set.inter_self, h3half, mul_comm]
  have h3 : exampleScale0Measure (E ∩ scale0Rootᶜ) =
      ∫⁻ _x in E ∩ scale0Rootᶜ, ENNReal.ofReal (1) ∂scale0NaiveMeasure := by
    have hdisjL : (E ∩ scale0Rootᶜ) ∩ scale0Left = ∅ := by
      have hsub : scale0Left ⊆ scale0Root := by
        rw [scale0Root_eq_union]; exact Set.subset_union_left
      ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hnc⟩, hxL⟩; exact hnc (hsub hxL)
    have hdisjR : (E ∩ scale0Rootᶜ) ∩ scale0Right = ∅ := by
      have hsub : scale0Right ⊆ scale0Root := by
        rw [scale0Root_eq_union]; exact Set.subset_union_right
      ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hnc⟩, hxR⟩; exact hnc (hsub hxR)
    have hdisjC : (E ∩ scale0Rootᶜ) ∩ scale0Root = ∅ := by
      ext x; simp
    rw [setLIntegral_const, scale0NaiveMeasure_def,
      Measure.restrict_apply (hE.inter hRoot_meas.compl), hdisjC, measure_empty, mul_zero,
      exampleScale0Measure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.restrict_apply (hE.inter hRoot_meas.compl),
      Measure.restrict_apply (hE.inter hRoot_meas.compl), hdisjL, hdisjR, measure_empty,
      mul_zero]
    simp
  rw [h1, h2, h3]

/-! ### 3. Scale Counts on Complete Binary Trees and Line 267 Discrepancy -/

private lemma card_filter_nonLeaf_complete_zero :
    ∀ n : ℕ, 0 < n →
      (Finset.univ.filter (fun s : (DyadicTree.complete n).NonLeaf ↦
        s.toNode.depth = 0)).card = 1
  | 0, hn => (Nat.not_lt_zero 0 hn).elim
  | n + 1, _ => by
    let r0 : (DyadicTree.complete (n + 1)).NonLeaf :=
      (DyadicTree.NonLeaf.root : (DyadicTree.node _ _).NonLeaf)
    rw [Finset.card_eq_one]
    refine ⟨r0, Finset.ext fun s ↦ ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and]
    cases s <;> simp [r0]

private lemma card_filter_nonLeaf_complete_succ :
    ∀ (n d : ℕ), d < n →
      (Finset.univ.filter (fun s : (DyadicTree.complete (n + 1)).NonLeaf ↦
        s.toNode.depth = d + 1)).card =
        2 * (Finset.univ.filter (fun s : (DyadicTree.complete n).NonLeaf ↦
          s.toNode.depth = d)).card
  | n, d, _ => by
    set SL := Finset.univ.filter (fun s : (DyadicTree.complete n).NonLeaf ↦
      s.toNode.depth = d)
    set S := Finset.univ.filter (fun s : (DyadicTree.complete (n + 1)).NonLeaf ↦
      s.toNode.depth = d + 1)
    have hinjL : Function.Injective
        (fun s : (DyadicTree.complete n).NonLeaf ↦
          (DyadicTree.NonLeaf.left s : (DyadicTree.complete (n + 1)).NonLeaf)) := by
      intro a b h; cases h; rfl
    have hinjR : Function.Injective
        (fun s : (DyadicTree.complete n).NonLeaf ↦
          (DyadicTree.NonLeaf.right s : (DyadicTree.complete (n + 1)).NonLeaf)) := by
      intro a b h; cases h; rfl
    let embL : (DyadicTree.complete n).NonLeaf ↪ (DyadicTree.complete (n + 1)).NonLeaf :=
      ⟨DyadicTree.NonLeaf.left, hinjL⟩
    let embR : (DyadicTree.complete n).NonLeaf ↪ (DyadicTree.complete (n + 1)).NonLeaf :=
      ⟨DyadicTree.NonLeaf.right, hinjR⟩
    have hdisj : Disjoint (SL.map embL) (SL.map embR) := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      rw [Finset.mem_map] at hxL hxR
      rcases hxL with ⟨a, _, rfl⟩
      rcases hxR with ⟨b, _, hEq⟩
      cases hEq
    have hEq : S = SL.map embL ∪ SL.map embR := by
      ext s
      simp only [S, SL, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, embL, embR]
      cases s with
      | root => simp
      | left sl =>
        constructor
        · intro hsl
          refine Or.inl ⟨sl, ?_, rfl⟩
          simpa using hsl
        · rintro (⟨a, ha, hEq⟩ | ⟨b, _, hEq⟩)
          · cases hEq; simpa using ha
          · cases hEq
      | right sr =>
        constructor
        · intro hsr
          refine Or.inr ⟨sr, ?_, rfl⟩
          simpa using hsr
        · rintro (⟨a, _, hEq⟩ | ⟨b, hb, hEq⟩)
          · cases hEq
          · cases hEq; simpa using hb
    rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, two_mul]

/-- In a complete binary tree of depth $n$, the number of internal nodes at scale (depth) $d < n$
is $2^d$ (as stated in Figure 4 caption, line 352). -/
theorem card_level_nonLeaf_complete :
    ∀ (n d : ℕ), d < n →
      (Finset.univ.filter (fun s : (DyadicTree.complete n).NonLeaf ↦
        s.toNode.depth = d)).card = 2 ^ d
  | n, 0, hn => by
    simpa using card_filter_nonLeaf_complete_zero n hn
  | 0, d + 1, hlt => (Nat.not_lt_zero _ hlt).elim
  | n + 1, d + 1, hlt => by
    have hd : d < n := Nat.succ_lt_succ_iff.mp hlt
    rw [card_filter_nonLeaf_complete_succ n d hd, card_level_nonLeaf_complete n d hd,
      pow_succ']

/-- Formal verification of the prose discrepancy at line 267 of `arXiv:2503.11943v1`:
`"scale 2 (3 coefficients.)"` is inaccurate because scale $2$ contains $2^2 = 4 \neq 3$
coefficients (as later stated in Figure 4, line 352); `3` is instead the cumulative count
$2^0 + 2^1 = 3$ up to depth $2$. -/
theorem scale2_level_card_ne_three :
    let scale2 := Finset.univ.filter (fun s : (DyadicTree.complete 3).NonLeaf ↦
      s.toNode.depth = 2)
    scale2.card = 4 ∧ scale2.card ≠ 3 := by
  have h := card_level_nonLeaf_complete 3 2 (by decide)
  norm_num at h
  exact ⟨h, by omega⟩

/-- Cumulative internal-node (product coefficient) counts at depths $1$, $2$, and $3$ are
$2^1 - 1 = 1$, $2^2 - 1 = 3$, and $2^3 - 1 = 7$. -/
theorem cumulative_coeffs_depth1_depth2_depth3 :
    Fintype.card (DyadicTree.complete 1).NonLeaf = 1 ∧
    Fintype.card (DyadicTree.complete 2).NonLeaf = 3 ∧
    Fintype.card (DyadicTree.complete 3).NonLeaf = 7 := by
  rw [DyadicTree.card_nonLeaf_complete, DyadicTree.card_nonLeaf_complete,
    DyadicTree.card_nonLeaf_complete]
  norm_num

/-! ### 4. Lemma 1: Dyadic Product Formula Representation -/

section Lemma1

variable {α : Type*} [MeasurableSpace α] {t : DyadicTree} (D : DyadicPartition α t)

/-- Lemma 1 Part 1 (`\label{lemma1}`, nodewise representation): every non-negative measure $\mu$
with $\mu(X) < \infty$ satisfies $a_S \in [-1, 1]$ and
$\mu(S) = \mu(X)\prod_{T \in B_n} (1 + a_T h_T)\,dy(S)$ on every dyadic subset $S \in B$. -/
theorem lemma1_part1_representation (μ : Measure α) (hμ : μ D.rootSet ≠ ⊤ := by finiteness) :
    (∀ s : t.NonLeaf, D.nodeProductCoeff μ s ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ u : t.Node,
      μ (D.setOfNode u) =
        (D.productMeasure (μ.real D.rootSet) (D.nodeProductCoeff μ)) (D.setOfNode u)) ∧
    (∀ u : t.Node,
      μ.real (D.setOfNode u) =
        ∫ x in D.setOfNode u,
          μ.real D.rootSet * D.productDensity (D.nodeProductCoeff μ) x ∂D.dy) :=
  D.dyadic_product_formula_representation μ hμ

/-- Lemma 1 Part 1 on the full generated $\sigma$-algebra $\sigma(B)$ when $\mu(X^c) = 0$. -/
theorem lemma1_part1_eqOn_generateFrom (μ : Measure α)
    (hμ_root : μ D.rootSet ≠ ⊤ := by finiteness) (hμ_compl : μ D.rootSetᶜ = 0) :
    ∀ E : Set α, MeasurableSet[MeasurableSpace.generateFrom (Set.range D.setOfNode)] E →
      μ E = (D.productMeasure (μ.real D.rootSet) (D.nodeProductCoeff μ)) E :=
  D.dyadic_product_formula_eqOn_generateFrom μ hμ_root hμ_compl

/-- Lemma 1 Part 1 uniqueness: when $\mu(X) > 0$, the product coefficients $a_S(\mu)$ are the
unique parameter family in $[-1, 1]^{B_n}$ satisfying the boundary subtree constraints whose
product measure agrees with $\mu$ on $B$. -/
theorem lemma1_part1_unique (μ : Measure α)
    (hμ_pos : 0 < μ.real D.rootSet) (a : t.NonLeaf → ℝ)
    (ha : ∀ s, a s ∈ Set.Icc (-1 : ℝ) 1)
    (hbc : DyadicPartition.SatisfiesBoundaryConstraints a)
    (heq : ∀ u : t.Node,
      μ (D.setOfNode u) = (D.productMeasure (μ.real D.rootSet) a) (D.setOfNode u)) :
    a = D.nodeProductCoeff μ :=
  D.dyadic_product_formula_unique μ hμ_pos ha hbc fun u ↦ by
    simp only [measureReal_def, heq u]

/-- Lemma 1 Part 1 zero-root case: when $\mu(X) = 0$, every product coefficient vanishes. -/
theorem lemma1_part1_root_zero (μ : Measure α) (hμ : μ D.rootSet ≠ ⊤ := by finiteness)
    (hμ0 : μ.real D.rootSet = 0) (s : t.NonLeaf) :
    D.nodeProductCoeff μ s = 0 :=
  D.nodeProductCoeff_eq_zero_of_measureReal_rootSet_eq_zero μ hμ hμ0 s

/-- Lemma 1 Part 2: any parameters $a_S \in (-1, 1)$ and root mass $m_0 > 0$
determine a finite measure $\mu = m_0 \prod_{S \in B_n} (1 + a_S h_S)\,dy$ strictly positive on
every $S \in B$ whose product coefficients are $a_S$. -/
theorem lemma1_part2_mem_Ioo {m₀ : ℝ} (hm₀ : 0 < m₀) {a : t.NonLeaf → ℝ}
    (ha : ∀ s, a s ∈ Set.Ioo (-1 : ℝ) 1) :
    let μ := D.productMeasure m₀ a
    μ.real D.rootSet = m₀ ∧
    (∀ u : t.Node, 0 < μ.real (D.setOfNode u)) ∧
    (∀ s : t.NonLeaf, D.nodeProductCoeff μ s = a s) :=
  D.dyadic_product_formula_of_mem_Ioo hm₀ ha

/-- Lemma 1 Part 3: any parameters $a_S \in [-1, 1]$ and root mass $m_0 > 0$
determine a non-negative finite measure $\mu = m_0 \prod_{S \in B_n} (1 + a_S h_S)\,dy$, and the
parameters $a_S$ coincide with the product coefficients of $\mu$ if and only if they satisfy the
subtree boundary constraints (3a) and (3b). -/
theorem lemma1_part3_mem_Icc_iff {m₀ : ℝ} (hm₀ : 0 < m₀) {a : t.NonLeaf → ℝ}
    (ha : ∀ s, a s ∈ Set.Icc (-1 : ℝ) 1) :
    let μ := D.productMeasure m₀ a
    IsFiniteMeasure μ ∧
    μ.real D.rootSet = m₀ ∧
    ((∀ s : t.NonLeaf, D.nodeProductCoeff μ s = a s) ↔
      DyadicPartition.SatisfiesBoundaryConstraints a) :=
  ⟨D.isFiniteMeasure_productMeasure hm₀.le ha,
    D.dyadic_product_formula_of_mem_Icc_iff hm₀ ha⟩

end Lemma1

/-! ### 5. Unit-Interval Witnesses and Boundary-Constraint Sharpness -/

/-- Non-degenerate strictly positive witness on $[0, 1)$ for Lemma 1 Part 2. -/
theorem unitInterval_strictPos_witness :
    ∃ (a : (DyadicTree.complete 2).NonLeaf → ℝ),
      let D := unitIntervalDyadicPartition (DyadicTree.complete 2)
      let μ := D.productMeasure 2 a
      (∀ s, a s ∈ Set.Ioo (-1 : ℝ) 1) ∧
      μ.real D.rootSet = 2 ∧
      (∀ u, 0 < μ.real (D.setOfNode u)) ∧
      (∀ s, D.nodeProductCoeff μ s = a s) :=
  exists_dyadicProductFormula_strictPos_unitInterval

/-- Sharpness counterexample on $[0, 1)$ showing that the subtree boundary constraints in Lemma 1
Part 3 cannot be omitted. -/
theorem unitInterval_boundary_counterexample :
    ∃ (a : (DyadicTree.complete 2).NonLeaf → ℝ) (s : (DyadicTree.complete 2).NonLeaf),
      let D := unitIntervalDyadicPartition (DyadicTree.complete 2)
      let μ := D.productMeasure 1 a
      (∀ r, a r ∈ Set.Icc (-1 : ℝ) 1) ∧
      ¬ DyadicPartition.SatisfiesBoundaryConstraints a ∧
      D.nodeProductCoeff μ s ≠ a s :=
  exists_dyadicProductFormula_boundary_counterexample

end Papers.arxiv_2503_11943
