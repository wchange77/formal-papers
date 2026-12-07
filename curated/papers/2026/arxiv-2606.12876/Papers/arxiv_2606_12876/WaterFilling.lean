module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2606_12876.GaussianSR

/-!
# Reverse Water-Filling Optimality and Multi-Stage Successive Refinement

This module formalizes the reverse water-filling rate-distortion analysis and multi-stage
refinement nesting from Section 4, Appendix F.1 (Step 2), and Appendix F.2 (Step 1) of
Liza Babaoglu, Shuangyi Chen, and Ashish Khisti, *"Multi-Bitwidth Quantization for LLMs Using
Additive Codebooks"*, `arXiv:2606.12876v2`, under standard Lean axioms:

1. **Reverse water-filling distortion and rate functions**:
   per-component reverse water-filling distortion `waterFillDistortion μ lam_i = min μ lam_i`,
   total distortion `waterFillTotalDistortion`, active/inactive partition identity
   `waterFillTotalDistortion_eq_inactive_add_active`, per-component rate in nats and bits
   (`waterFillComponentRate`, `waterFillComponentRateBase2`), connection to `gaussianRD` and
   `gaussianRDBase2`, and total reverse water-filling rate (`waterFillRate`, `waterFillRateBase2`).
2. **Continuity, monotonicity, existence, and uniqueness of the water level `μ`**:
   continuity (`continuous_waterFillTotalDistortion`), monotonicity
   (`monotone_waterFillTotalDistortion`), strict monotonicity in the presence of an active
   component (`waterFillTotalDistortion_strictMono_of_exists_lt`), intermediate-value existence of
   a positive water level `μ > 0` (`exists_waterLevel`), strict order-preserving correspondence
   between nested distortion budgets and water levels (`waterLevel_lt_of_distortion_lt`), and
   uniqueness below the total variance (`waterLevel_unique_of_lt_sum`).
3. **Global KKT constrained-minimization optimality of reverse water-filling**:
   componentwise KKT logarithmic inequality `log_div_waterFillDistortion_le` and equality
   characterization `log_div_waterFillDistortion_eq_iff`, global constrained rate-minimization
   optimality (`waterFillRate_le_of_sum_le`, `waterFillRateBase2_le_of_sum_le`), and uniqueness of
   the optimal per-component distortion allocation (`waterFillRate_eq_iff_forall_eq`).
4. **Multi-stage reverse water-filling nesting and no-rate-penalty telescoping**:
   multi-stage distortion schedule `waterFillStageSchedule`, stagewise antitonicity
   `antitone_waterFillStageSchedule`, incremental component and total stage rates
   (`waterFillIncrementalComponentRate`, `waterFillIncrementalRate`), zero incremental rate for
   inactive components (`waterFillIncrementalComponentRate_eq_zero_of_le`), componentwise and total
   telescopic single-shot rate equivalence
   (`sum_waterFillIncrementalComponentRate_eq_waterFillComponentRate`,
   `sum_waterFillIncrementalRate_eq_waterFillRate`), stage-difference identity
   (`waterFillIncrementalRate_succ_eq_sub`), and integration with the product Gaussian test-channel
   probability space from `GaussianSR`.
5. **The three two-component reverse water-filling activation regimes**:
   complete distortion, incremental-rate, and total-rate formulas for Case (a) (one component
   initially active, second component activated at stage 2), Case (b) (both components active at
   stages 1 and 2), and Case (c) (both components inactive at stage 1, first component activated at
   stage 2), together with non-vacuous benchmark witnesses matching the paper's diagrams.

## Main declarations

- `Papers.arxiv_2606_12876.waterFillDistortion`,
  `Papers.arxiv_2606_12876.waterFillTotalDistortion`,
  `Papers.arxiv_2606_12876.waterFillTotalDistortion_eq_inactive_add_active`,
  `Papers.arxiv_2606_12876.waterFillComponentRate`,
  `Papers.arxiv_2606_12876.waterFillComponentRateBase2`,
  `Papers.arxiv_2606_12876.waterFillRate`, `Papers.arxiv_2606_12876.waterFillRateBase2`
- `Papers.arxiv_2606_12876.continuous_waterFillTotalDistortion`,
  `Papers.arxiv_2606_12876.monotone_waterFillTotalDistortion`,
  `Papers.arxiv_2606_12876.waterFillTotalDistortion_strictMono_of_exists_lt`,
  `Papers.arxiv_2606_12876.exists_waterLevel`,
  `Papers.arxiv_2606_12876.waterLevel_lt_of_distortion_lt`,
  `Papers.arxiv_2606_12876.waterLevel_unique_of_lt_sum`
- `Papers.arxiv_2606_12876.log_div_waterFillDistortion_le`,
  `Papers.arxiv_2606_12876.log_div_waterFillDistortion_eq_iff`,
  `Papers.arxiv_2606_12876.waterFillRate_le_of_sum_le`,
  `Papers.arxiv_2606_12876.waterFillRateBase2_le_of_sum_le`,
  `Papers.arxiv_2606_12876.waterFillRate_eq_iff_forall_eq`
- `Papers.arxiv_2606_12876.waterFillStageSchedule`,
  `Papers.arxiv_2606_12876.antitone_waterFillStageSchedule`,
  `Papers.arxiv_2606_12876.waterFillIncrementalComponentRate`,
  `Papers.arxiv_2606_12876.waterFillIncrementalRate`,
  `Papers.arxiv_2606_12876.waterFillIncrementalComponentRate_eq_zero_of_le`,
  `Papers.arxiv_2606_12876.sum_waterFillIncrementalComponentRate_eq_waterFillComponentRate`,
  `Papers.arxiv_2606_12876.sum_waterFillIncrementalRate_eq_waterFillRate`,
  `Papers.arxiv_2606_12876.waterFillIncrementalRate_succ_eq_sub`
- `Papers.arxiv_2606_12876.waterFill_regime_a`, `Papers.arxiv_2606_12876.waterFill_regime_b`,
  `Papers.arxiv_2606_12876.waterFill_regime_c`,
  `Papers.arxiv_2606_12876.exists_waterFill_three_regimes_witness`

## Source correspondence

- `main.tex`:
  - Section 4 (`\label{thm:WMSE-SR-main}`, Figure 2 `\label{fig:sr_equals_single_shot}`,
    lines 203–465): `waterFillDistortion`, `waterFillStageSchedule`,
    `waterFillIncrementalComponentRate`, `waterFillIncrementalRate`,
    `sum_waterFillIncrementalComponentRate_eq_waterFillComponentRate`,
    `sum_waterFillIncrementalRate_eq_waterFillRate`.
  - Appendix F.1 Theorem 4 (`\label{thm:Sakrison}`, Step 2, Figure 6 `\label{fig:def_waterfilling}`,
    lines 1571–1790, 1958–1970): `waterFillTotalDistortion`,
    `waterFillTotalDistortion_eq_inactive_add_active`, `waterFillComponentRate`,
    `waterFillComponentRateBase2`, `waterFillRate`, `waterFillRateBase2`,
    `exists_waterLevel`, `waterFillRate_le_of_sum_le`, `waterFillRateBase2_le_of_sum_le`,
    `waterFillRate_eq_iff_forall_eq`.
  - Appendix F.2 Theorem 5 (`\label{thm:WMSE-SR}`, Step 1, Figures 7 and 8
    `\label{fig:three_sr_waterfilling_1}`,
    lines 2082–2485): `waterLevel_lt_of_distortion_lt`, `waterLevel_unique_of_lt_sum`,
    `antitone_waterFillStageSchedule`, `waterFillIncrementalComponentRate_eq_zero_of_le`,
    `waterFillIncrementalRate_succ_eq_sub`, `waterFill_regime_a`, `waterFill_regime_b`,
    `waterFill_regime_c`, `exists_waterFill_three_regimes_witness`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology
open scoped Papers.arxiv_2606_12876

namespace Papers.arxiv_2606_12876

/-! ### 1. Reverse Water-Filling Distortion and Rate Functions -/

/-- Per-component reverse water-filling distortion `D_i(μ) = min(μ, λ_i)` at water level `μ` and
component variance (eigenvalue) `lam_i`. -/
def waterFillDistortion (μ lam_i : ℝ) : ℝ := min μ lam_i
/-- Definitional unfolding of `waterFillDistortion`. -/
theorem waterFillDistortion_def (μ lam_i : ℝ) : waterFillDistortion μ lam_i = min μ lam_i := by rfl
/-- The reverse water-filling distortion at water level `μ` never exceeds `μ`. -/
theorem waterFillDistortion_le_left (μ lam_i : ℝ) : waterFillDistortion μ lam_i ≤ μ :=
  min_le_left μ lam_i
/-- The reverse water-filling distortion on component `lam_i` never exceeds `lam_i`. -/
theorem waterFillDistortion_le_right (μ lam_i : ℝ) : waterFillDistortion μ lam_i ≤ lam_i :=
  min_le_right μ lam_i
/-- Inactive regime (`lam_i ≤ μ`): a component submerged below the water level retains its full
variance `D_i = lam_i`. -/
theorem waterFillDistortion_of_le {μ lam_i : ℝ} (h : lam_i ≤ μ) :
    waterFillDistortion μ lam_i = lam_i := min_eq_right h
/-- Weak active regime (`μ ≤ lam_i`): a component at or above the water level receives distortion
`D_i = μ`. -/
theorem waterFillDistortion_of_le_left {μ lam_i : ℝ} (h : μ ≤ lam_i) :
    waterFillDistortion μ lam_i = μ := min_eq_left h
/-- Strict active regime (`μ < lam_i`): an active component above the water level receives
distortion `D_i = μ`. -/
theorem waterFillDistortion_of_lt {μ lam_i : ℝ} (h : μ < lam_i) :
    waterFillDistortion μ lam_i = μ := min_eq_left h.le
/-- Strict positivity of `waterFillDistortion μ lam_i` when `0 < μ` and `0 < lam_i`. -/
theorem waterFillDistortion_pos {μ lam_i : ℝ} (hμ : 0 < μ) (hlam : 0 < lam_i) :
    0 < waterFillDistortion μ lam_i := lt_min hμ hlam
/-- Nonnegativity of `waterFillDistortion μ lam_i` when `0 ≤ μ` and `0 ≤ lam_i`. -/
theorem waterFillDistortion_nonneg {μ lam_i : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam_i) :
    0 ≤ waterFillDistortion μ lam_i := le_min hμ hlam
/-- Monotonicity of `waterFillDistortion` with respect to the water level `μ`. -/
theorem waterFillDistortion_mono_left {μ₂ μ₁ : ℝ} (h : μ₂ ≤ μ₁) (lam_i : ℝ) :
    waterFillDistortion μ₂ lam_i ≤ waterFillDistortion μ₁ lam_i := min_le_min_right lam_i h
/-- Continuity of `μ ↦ waterFillDistortion μ lam_i`. -/
@[fun_prop] theorem continuous_waterFillDistortion_left (lam_i : ℝ) :
    Continuous (fun μ ↦ waterFillDistortion μ lam_i) := continuous_id.min continuous_const
/-- Total reverse water-filling distortion `∑ i, min(μ, λ_i)` across all components `i : α` at
water level `μ`. -/
def waterFillTotalDistortion {α : Type*} [Fintype α] (lam : α → ℝ) (μ : ℝ) : ℝ :=
  ∑ i : α, waterFillDistortion μ (lam i)
/-- Definitional unfolding of `waterFillTotalDistortion`. -/
theorem waterFillTotalDistortion_def {α : Type*} [Fintype α] (lam : α → ℝ) (μ : ℝ) :
    waterFillTotalDistortion lam μ = ∑ i : α, waterFillDistortion μ (lam i) := by rfl
/-- Partition of the total reverse water-filling distortion into inactive (`λ_i ≤ μ`) and active
(`λ_i > μ`) component sums: `∑ i, min(μ, λ_i) = (∑_{λ_i ≤ μ} λ_i) + (∑_{λ_i > μ} μ)`. -/
theorem waterFillTotalDistortion_eq_inactive_add_active {α : Type*} [Fintype α]
    (lam : α → ℝ) (μ : ℝ) :
    waterFillTotalDistortion lam μ =
      (∑ i ∈ Finset.univ.filter (fun i : α ↦ lam i ≤ μ), lam i) +
      (∑ _i ∈ Finset.univ.filter (fun i : α ↦ μ < lam i), μ) := by
  rw [waterFillTotalDistortion_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : α ↦ lam i ≤ μ)]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ waterFillDistortion_of_le (Finset.mem_filter.mp hi).2
  · exact Finset.sum_congr (by ext i; simp [not_le]) fun i hi ↦
      waterFillDistortion_of_lt (Finset.mem_filter.mp hi).2
/-- Per-component reverse water-filling rate (in nats) at water level `μ` and eigenvalue `lam_i`:
`(1/2) log(λ_i / μ)` when `μ < λ_i`, and `0` when `λ_i ≤ μ`. -/
noncomputable def waterFillComponentRate (μ lam_i : ℝ) : ℝ :=
  if μ < lam_i then (2 : ℝ)⁻¹ * Real.log (lam_i / μ) else 0
/-- Definitional unfolding of `waterFillComponentRate`. -/
theorem waterFillComponentRate_def (μ lam_i : ℝ) :
    waterFillComponentRate μ lam_i =
      if μ < lam_i then (2 : ℝ)⁻¹ * Real.log (lam_i / μ) else 0 := by rfl
/-- Per-component reverse water-filling rate (in bits, base 2) at water level `μ` and eigenvalue
`lam_i`: `(1/2) log₂(λ_i / μ)` when `μ < λ_i`, and `0` when `λ_i ≤ μ`. -/
noncomputable def waterFillComponentRateBase2 (μ lam_i : ℝ) : ℝ :=
  if μ < lam_i then (2 : ℝ)⁻¹ * Real.logb 2 (lam_i / μ) else 0
/-- Definitional unfolding of `waterFillComponentRateBase2`. -/
theorem waterFillComponentRateBase2_def (μ lam_i : ℝ) :
    waterFillComponentRateBase2 μ lam_i =
      if μ < lam_i then (2 : ℝ)⁻¹ * Real.logb 2 (lam_i / μ) else 0 := by rfl
/-- Conversion between `waterFillComponentRateBase2` (bits) and `waterFillComponentRate` (nats). -/
theorem waterFillComponentRateBase2_eq_div_log_two (μ lam_i : ℝ) :
    waterFillComponentRateBase2 μ lam_i = waterFillComponentRate μ lam_i / Real.log 2 := by
  unfold waterFillComponentRateBase2 waterFillComponentRate Real.logb; split_ifs <;> [ring; simp]
/-- Inactive regime (`lam_i ≤ μ`): a submerged component receives zero rate. -/
theorem waterFillComponentRate_of_le {μ lam_i : ℝ} (h : lam_i ≤ μ) :
    waterFillComponentRate μ lam_i = 0 := ite_eq_right (not_lt.mpr h)
/-- Active regime (`μ < lam_i`): an active component receives rate `(1/2) log(λ_i / μ)`. -/
theorem waterFillComponentRate_of_lt {μ lam_i : ℝ} (h : μ < lam_i) :
    waterFillComponentRate μ lam_i = (2 : ℝ)⁻¹ * Real.log (lam_i / μ) := ite_eq_left h
/-- Base-2 inactive regime (`lam_i ≤ μ`): a submerged component receives zero bit-rate. -/
theorem waterFillComponentRateBase2_of_le {μ lam_i : ℝ} (h : lam_i ≤ μ) :
    waterFillComponentRateBase2 μ lam_i = 0 := ite_eq_right (not_lt.mpr h)
/-- Base-2 active regime (`μ < lam_i`): an active component receives bit-rate
`(1/2) log₂(λ_i / μ)`. -/
theorem waterFillComponentRateBase2_of_lt {μ lam_i : ℝ} (h : μ < lam_i) :
    waterFillComponentRateBase2 μ lam_i = (2 : ℝ)⁻¹ * Real.logb 2 (lam_i / μ) := ite_eq_left h
/-- Nonnegativity of `waterFillComponentRate μ lam_i` for `0 < μ`. -/
theorem waterFillComponentRate_nonneg {μ lam_i : ℝ} (hμ : 0 < μ) :
    0 ≤ waterFillComponentRate μ lam_i := by
  unfold waterFillComponentRate; split_ifs with h
  · exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hμ).mpr h.le))
  · exact le_rfl
/-- Exact agreement between `waterFillComponentRate μ lam_i` and the scalar Gaussian
rate-distortion function `gaussianRD lam_i (waterFillDistortion μ lam_i)`. -/
theorem waterFillComponentRate_eq_gaussianRD (μ lam_i : ℝ) :
    waterFillComponentRate μ lam_i = gaussianRD lam_i (waterFillDistortion μ lam_i) := by
  rcases lt_or_ge μ lam_i with h | h
  · rw [waterFillComponentRate_of_lt h, waterFillDistortion_of_lt h, gaussianRD_of_lt h]
  · rw [waterFillComponentRate_of_le h, waterFillDistortion_of_le h, gaussianRD_self]
/-- Exact agreement between `waterFillComponentRateBase2 μ lam_i` and
`gaussianRDBase2 lam_i (waterFillDistortion μ lam_i)`. -/
theorem waterFillComponentRateBase2_eq_gaussianRDBase2 (μ lam_i : ℝ) :
    waterFillComponentRateBase2 μ lam_i =
      gaussianRDBase2 lam_i (waterFillDistortion μ lam_i) := by
  rw [waterFillComponentRateBase2_eq_div_log_two, gaussianRDBase2_eq_div_log_two,
    waterFillComponentRate_eq_gaussianRD]
/-- For every `μ : ℝ` and `lam_i : ℝ`, the per-component water-filling rate equals
`(1/2) log(λ_i / min(μ, λ_i))` because `log(λ_i / λ_i) = 0` in the inactive regime. -/
theorem waterFillComponentRate_eq_half_log_div_waterFillDistortion (μ lam_i : ℝ) :
    waterFillComponentRate μ lam_i =
      (2 : ℝ)⁻¹ * Real.log (lam_i / waterFillDistortion μ lam_i) := by
  rcases lt_or_ge μ lam_i with h | h
  · rw [waterFillComponentRate_of_lt h, waterFillDistortion_of_lt h]
  · rw [waterFillComponentRate_of_le h, waterFillDistortion_of_le h]
    by_cases h0 : lam_i = 0 <;> [(subst h0; simp); simp [div_self h0]]
/-- Total reverse water-filling rate (in nats) over active components `{i : α | μ < λ_i}`:
`R(μ) = (1/2) ∑_{λ_i > μ} log(λ_i / μ)`. -/
noncomputable def waterFillRate {α : Type*} [Fintype α] (lam : α → ℝ) (μ : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : α ↦ μ < lam i), Real.log (lam i / μ)
/-- Definitional unfolding of `waterFillRate`. -/
theorem waterFillRate_def {α : Type*} [Fintype α] (lam : α → ℝ) (μ : ℝ) :
    waterFillRate lam μ =
      (2 : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : α ↦ μ < lam i), Real.log (lam i / μ) := by rfl
/-- Total reverse water-filling rate (in bits, base 2) over active components `{i : α | μ < λ_i}`:
`R₂(μ) = (1/2) ∑_{λ_i > μ} log₂(λ_i / μ)`. -/
noncomputable def waterFillRateBase2 {α : Type*} [Fintype α] (lam : α → ℝ) (μ : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : α ↦ μ < lam i), Real.logb 2 (lam i / μ)
/-- Definitional unfolding of `waterFillRateBase2`. -/
theorem waterFillRateBase2_def {α : Type*} [Fintype α] (lam : α → ℝ) (μ : ℝ) :
    waterFillRateBase2 lam μ =
      (2 : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : α ↦ μ < lam i), Real.logb 2 (lam i / μ) := by
  rfl
/-- The total reverse water-filling rate is the sum of per-component water-filling rates across all
components `i : α`. -/
theorem waterFillRate_eq_sum_componentRate {α : Type*} [Fintype α] (lam : α → ℝ) (μ : ℝ) :
    waterFillRate lam μ = ∑ i : α, waterFillComponentRate μ (lam i) := by
  rw [waterFillRate_def, Finset.mul_sum, Finset.sum_filter]; rfl
/-- The base-2 total reverse water-filling rate is the sum of per-component base-2 rates across all
components `i : α`. -/
theorem waterFillRateBase2_eq_sum_componentRateBase2 {α : Type*} [Fintype α]
    (lam : α → ℝ) (μ : ℝ) :
    waterFillRateBase2 lam μ = ∑ i : α, waterFillComponentRateBase2 μ (lam i) := by
  rw [waterFillRateBase2_def, Finset.mul_sum, Finset.sum_filter]; rfl
/-- Conversion from `waterFillRate` (nats) to `waterFillRateBase2` (bits) via division by
`Real.log 2`. -/
theorem waterFillRateBase2_eq_div_log_two {α : Type*} [Fintype α] (lam : α → ℝ) (μ : ℝ) :
    waterFillRateBase2 lam μ = waterFillRate lam μ / Real.log 2 := by
  rw [waterFillRateBase2_eq_sum_componentRateBase2, waterFillRate_eq_sum_componentRate,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ waterFillComponentRateBase2_eq_div_log_two μ (lam i)
/-- Nonnegativity of `waterFillRate lam μ` for `0 < μ`. -/
theorem waterFillRate_nonneg {α : Type*} [Fintype α] (lam : α → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ waterFillRate lam μ := by
  rw [waterFillRate_eq_sum_componentRate]
  exact Finset.sum_nonneg fun i _ ↦ waterFillComponentRate_nonneg hμ
/-- Nonnegativity of `waterFillRateBase2 lam μ` for `0 < μ`. -/
theorem waterFillRateBase2_nonneg {α : Type*} [Fintype α] (lam : α → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ waterFillRateBase2 lam μ := by
  rw [waterFillRateBase2_eq_div_log_two]
  exact div_nonneg (waterFillRate_nonneg lam hμ) (Real.log_nonneg one_le_two)
/-- Unfiltered sum representation of the total reverse water-filling rate:
`waterFillRate lam μ = (1/2) ∑ i, log(λ_i / min(μ, λ_i))`. -/
theorem waterFillRate_eq_sum_log_div_waterFillDistortion {α : Type*} [Fintype α]
    (lam : α → ℝ) (μ : ℝ) :
    waterFillRate lam μ =
      (2 : ℝ)⁻¹ * ∑ i : α, Real.log (lam i / waterFillDistortion μ (lam i)) := by
  rw [waterFillRate_eq_sum_componentRate, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    waterFillComponentRate_eq_half_log_div_waterFillDistortion μ (lam i)
/-- Agreement between `waterFillRate lam μ` and `vectorGaussianStageRate` evaluated on the
water-filling distortion profile `fun i ↦ waterFillDistortion μ (lam i)`. -/
theorem waterFillRate_eq_vectorGaussianStageRate {α : Type*} [Fintype α]
    (lam : α → ℝ) (μ : ℝ) :
    waterFillRate lam μ =
      vectorGaussianStageRate lam (fun i ↦ waterFillDistortion μ (lam i)) := by
  rw [vectorGaussianStageRate_def]
  exact waterFillRate_eq_sum_log_div_waterFillDistortion lam μ

/-! ### 2. Continuity, Monotonicity, Existence, and Uniqueness of the Water Level `μ` -/

/-- Continuity of the total reverse water-filling distortion
`μ ↦ waterFillTotalDistortion lam μ`. -/
@[fun_prop] theorem continuous_waterFillTotalDistortion {α : Type*} [Fintype α] (lam : α → ℝ) :
    Continuous (waterFillTotalDistortion lam) := by
  unfold waterFillTotalDistortion; fun_prop
/-- Monotonicity of `μ ↦ waterFillTotalDistortion lam μ`. -/
theorem monotone_waterFillTotalDistortion {α : Type*} [Fintype α] (lam : α → ℝ) :
    Monotone (waterFillTotalDistortion lam) := fun _ _ hμ ↦
  Finset.sum_le_sum fun i _ ↦ waterFillDistortion_mono_left hμ (lam i)
/-- At water level `μ = 0`, the total reverse water-filling distortion vanishes whenever all
eigenvalues `lam i` are nonnegative. -/
theorem waterFillTotalDistortion_zero {α : Type*} [Fintype α] {lam : α → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    waterFillTotalDistortion lam 0 = 0 := by
  rw [waterFillTotalDistortion_def]
  exact Finset.sum_eq_zero fun i _ ↦ waterFillDistortion_of_le_left (hlam i)
/-- When the water level `μ` submerges all eigenvalues (`∀ i, lam i ≤ μ`), the total distortion
equals the total source variance `∑ i, lam i`. -/
theorem waterFillTotalDistortion_eq_sum_of_forall_le {α : Type*} [Fintype α] {lam : α → ℝ} {μ : ℝ}
    (h : ∀ i, lam i ≤ μ) :
    waterFillTotalDistortion lam μ = ∑ i : α, lam i := by
  rw [waterFillTotalDistortion_def]
  exact Finset.sum_congr rfl fun i _ ↦ waterFillDistortion_of_le (h i)
/-- The total reverse water-filling distortion never exceeds the total variance `∑ i, lam i`. -/
theorem waterFillTotalDistortion_le_sum {α : Type*} [Fintype α] (lam : α → ℝ) (μ : ℝ) :
    waterFillTotalDistortion lam μ ≤ ∑ i : α, lam i :=
  Finset.sum_le_sum fun i _ ↦ waterFillDistortion_le_right μ (lam i)
/-- Strict monotonicity of `waterFillTotalDistortion lam` whenever at least one component is active
(`∃ i, μ₁ < lam i`) and `μ₁ < μ₂`. -/
theorem waterFillTotalDistortion_strictMono_of_exists_lt {α : Type*} [Fintype α] {lam : α → ℝ}
    {μ₁ μ₂ : ℝ} (hex : ∃ i : α, μ₁ < lam i) (hμ : μ₁ < μ₂) :
    waterFillTotalDistortion lam μ₁ < waterFillTotalDistortion lam μ₂ := by
  rcases hex with ⟨i₀, hi₀⟩
  rw [waterFillTotalDistortion_def, waterFillTotalDistortion_def]
  refine Finset.sum_lt_sum (fun i _ ↦ waterFillDistortion_mono_left hμ.le (lam i))
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rw [waterFillDistortion_of_lt hi₀, waterFillDistortion_def]; exact lt_min hμ hi₀
/-- Any water level `μ` achieving a distortion strictly smaller than `∑ i, lam i` leaves at least
one component active (`∃ i, μ < lam i`). -/
theorem exists_lt_of_waterFillTotalDistortion_lt_sum {α : Type*} [Fintype α] {lam : α → ℝ} {μ : ℝ}
    (h : waterFillTotalDistortion lam μ < ∑ i : α, lam i) :
    ∃ i : α, μ < lam i := by
  by_contra! hle
  rw [waterFillTotalDistortion_eq_sum_of_forall_le hle] at h; exact lt_irrefl _ h
/-- Existence of a positive water level `μ > 0` achieving any target distortion budget
`0 < D ≤ ∑ i, lam i` when `∀ i, 0 ≤ lam i`. -/
theorem exists_waterLevel {α : Type*} [Fintype α] {lam : α → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {D : ℝ} (hD_pos : 0 < D) (hD_le : D ≤ ∑ i : α, lam i) :
    ∃ μ > 0, waterFillTotalDistortion lam μ = D := by
  set M : ℝ := ∑ i : α, lam i
  have hM_nonneg : 0 ≤ M := le_trans hD_pos.le hD_le
  have hlam_le_M : ∀ j : α, lam j ≤ M := fun j ↦
    Finset.single_le_sum (fun i _ ↦ hlam i) (Finset.mem_univ j)
  have h0 : waterFillTotalDistortion lam 0 = 0 := waterFillTotalDistortion_zero hlam
  have hM : waterFillTotalDistortion lam M = M :=
    waterFillTotalDistortion_eq_sum_of_forall_le hlam_le_M
  have hD_mem : D ∈ Set.Icc (waterFillTotalDistortion lam 0) (waterFillTotalDistortion lam M) := by
    rw [h0, hM]; exact ⟨hD_pos.le, hD_le⟩
  rcases intermediate_value_Icc hM_nonneg
      (continuous_waterFillTotalDistortion lam).continuousOn hD_mem with ⟨μ, hμ_mem, hμ_eq⟩
  refine ⟨μ, lt_of_le_of_ne hμ_mem.1 ?_, hμ_eq⟩
  rintro rfl; linarith
/-- Strict order-preserving correspondence between distortion budgets and water levels: if
`waterFillTotalDistortion lam μ₁ = D₁`, `waterFillTotalDistortion lam μ₂ = D₂`, and `D₂ < D₁`,
then `μ₂ < μ₁`. -/
theorem waterLevel_lt_of_distortion_lt {α : Type*} [Fintype α] {lam : α → ℝ}
    {μ₁ μ₂ D₁ D₂ : ℝ} (h₁ : waterFillTotalDistortion lam μ₁ = D₁)
    (h₂ : waterFillTotalDistortion lam μ₂ = D₂) (hD : D₂ < D₁) :
    μ₂ < μ₁ := by
  by_contra! hle
  linarith [monotone_waterFillTotalDistortion lam hle]
/-- Uniqueness of the water level `μ` for any target distortion `D < ∑ i, lam i`. -/
theorem waterLevel_unique_of_lt_sum {α : Type*} [Fintype α] {lam : α → ℝ}
    {μ₁ μ₂ D : ℝ} (h₁ : waterFillTotalDistortion lam μ₁ = D)
    (h₂ : waterFillTotalDistortion lam μ₂ = D) (hD : D < ∑ i : α, lam i) :
    μ₁ = μ₂ := by
  rcases lt_trichotomy μ₁ μ₂ with hlt | rfl | hgt
  · have hex : ∃ i : α, μ₁ < lam i :=
      exists_lt_of_waterFillTotalDistortion_lt_sum (h₁.symm ▸ hD)
    linarith [waterFillTotalDistortion_strictMono_of_exists_lt hex hlt]
  · rfl
  · have hex : ∃ i : α, μ₂ < lam i :=
      exists_lt_of_waterFillTotalDistortion_lt_sum (h₂.symm ▸ hD)
    linarith [waterFillTotalDistortion_strictMono_of_exists_lt hex hgt]

/-! ### 3. Global KKT Constrained-Minimization Optimality of Reverse Water-Filling -/

private lemma log_eq_sub_one_iff_of_pos {x : ℝ} (hx : 0 < x) :
    Real.log x = x - 1 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hne
  have hlog_ne : Real.log x ≠ 0 := fun hlog ↦
    hne ((Real.log_eq_zero.mp hlog).resolve_left hx.ne' |>.resolve_right (by linarith))
  have hlt := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hx] at hlt; linarith
/-- Componentwise KKT logarithmic inequality for reverse water-filling: for `0 < μ`, `0 < lam_i`,
and `0 < D_i ≤ lam_i`, `log(D_i / min(μ, λ_i)) ≤ (D_i - min(μ, λ_i)) / μ`. -/
theorem log_div_waterFillDistortion_le {μ lam_i D_i : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam_i) (hD_pos : 0 < D_i) (hD_le : D_i ≤ lam_i) :
    Real.log (D_i / waterFillDistortion μ lam_i) ≤
      (D_i - waterFillDistortion μ lam_i) / μ := by
  set D_star := waterFillDistortion μ lam_i
  have hD_star_pos : 0 < D_star := waterFillDistortion_pos hμ hlam
  have hlog : Real.log (D_i / D_star) ≤ (D_i - D_star) / D_star := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hD_pos hD_star_pos)
    rwa [sub_div, div_self hD_star_pos.ne']
  refine hlog.trans ?_
  rcases le_or_gt μ lam_i with h | h
  · rw [show D_star = μ from waterFillDistortion_of_le_left h]
  · have hEq : D_star = lam_i := waterFillDistortion_of_le h.le
    have hsub_nonpos : D_i - D_star ≤ 0 := by linarith
    have hinv : μ⁻¹ ≤ D_star⁻¹ :=
      (inv_le_inv₀ hμ hD_star_pos).mpr (waterFillDistortion_le_left μ lam_i)
    have hmul := mul_le_mul_of_nonneg_left hinv (neg_nonneg.mpr hsub_nonpos)
    linarith [div_eq_inv_mul (D_i - D_star) D_star, div_eq_inv_mul (D_i - D_star) μ]
/-- Equality holds in `log_div_waterFillDistortion_le` if and only if
`D_i = waterFillDistortion μ lam_i`. -/
theorem log_div_waterFillDistortion_eq_iff {μ lam_i D_i : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam_i) (hD_pos : 0 < D_i) (hD_le : D_i ≤ lam_i) :
    Real.log (D_i / waterFillDistortion μ lam_i) =
      (D_i - waterFillDistortion μ lam_i) / μ ↔
      D_i = waterFillDistortion μ lam_i := by
  refine ⟨fun hEq ↦ ?_,
    fun hEq ↦ by rw [hEq, div_self (waterFillDistortion_pos hμ hlam).ne']; simp⟩
  set D_star := waterFillDistortion μ lam_i
  have hD_star_pos : 0 < D_star := waterFillDistortion_pos hμ hlam
  have hlog_le : Real.log (D_i / D_star) ≤ D_i / D_star - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hD_pos hD_star_pos)
  have hstep : D_i / D_star - 1 ≤ (D_i - D_star) / μ := by
    have hdiv : D_i / D_star - 1 = (D_i - D_star) / D_star := by
      rw [sub_div, div_self hD_star_pos.ne']
    rw [hdiv]
    rcases le_or_gt μ lam_i with h | h
    · rw [show D_star = μ from waterFillDistortion_of_le_left h]
    · have hEq_star : D_star = lam_i := waterFillDistortion_of_le h.le
      have hsub_nonpos : D_i - D_star ≤ 0 := by linarith
      have hinv : μ⁻¹ ≤ D_star⁻¹ :=
        (inv_le_inv₀ hμ hD_star_pos).mpr (waterFillDistortion_le_left μ lam_i)
      have hmul := mul_le_mul_of_nonneg_left hinv (neg_nonneg.mpr hsub_nonpos)
      linarith [div_eq_inv_mul (D_i - D_star) D_star, div_eq_inv_mul (D_i - D_star) μ]
  have hlog_eq : Real.log (D_i / D_star) = D_i / D_star - 1 := by linarith
  have hdiv_one : D_i / D_star = 1 :=
    (log_eq_sub_one_iff_of_pos (div_pos hD_pos hD_star_pos)).mp hlog_eq
  exact (div_eq_one_iff_eq hD_star_pos.ne').mp hdiv_one
private lemma log_lam_div_waterFillDistortion_sub_log_lam_div {μ lam_i D_i : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam_i) (hD_pos : 0 < D_i) :
    Real.log (lam_i / waterFillDistortion μ lam_i) - Real.log (lam_i / D_i) =
      Real.log (D_i / waterFillDistortion μ lam_i) := by
  have hD_star_pos : 0 < waterFillDistortion μ lam_i := waterFillDistortion_pos hμ hlam
  rw [← Real.log_div (div_pos hlam hD_star_pos).ne' (div_pos hlam hD_pos).ne']
  congr 1
  have hlam_ne : lam_i ≠ 0 := hlam.ne'
  have hD_ne : D_i ≠ 0 := hD_pos.ne'
  have hDs_ne : waterFillDistortion μ lam_i ≠ 0 := hD_star_pos.ne'
  field_simp
/-- Global constrained-minimization optimality of reverse water-filling (in nats): for any valid
per-component distortion allocation `0 < D_i ≤ λ_i` whose total distortion satisfies
`∑ i, D_i ≤ waterFillTotalDistortion lam μ`, the reverse water-filling rate `waterFillRate lam μ`
is a global lower bound on `(1/2) ∑ i, log(λ_i / D_i)`. -/
theorem waterFillRate_le_of_sum_le {α : Type*} [Fintype α] {lam D : α → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hlam : ∀ i, 0 < lam i) (hD_pos : ∀ i, 0 < D i) (hD_le : ∀ i, D i ≤ lam i)
    (hsum : ∑ i : α, D i ≤ waterFillTotalDistortion lam μ) :
    waterFillRate lam μ ≤ (2 : ℝ)⁻¹ * ∑ i : α, Real.log (lam i / D i) := by
  rw [waterFillRate_eq_sum_log_div_waterFillDistortion]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← sub_nonpos, ← Finset.sum_sub_distrib]
  have h_sum_kkt :
      ∑ i : α, (Real.log (lam i / waterFillDistortion μ (lam i)) - Real.log (lam i / D i)) ≤
        ∑ i : α, (D i - waterFillDistortion μ (lam i)) / μ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [log_lam_div_waterFillDistortion_sub_log_lam_div hμ (hlam i) (hD_pos i)]
    exact log_div_waterFillDistortion_le hμ (hlam i) (hD_pos i) (hD_le i)
  refine h_sum_kkt.trans ?_
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← waterFillTotalDistortion_def]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum) hμ.le
/-- Global constrained-minimization optimality of reverse water-filling (in bits, base 2). -/
theorem waterFillRateBase2_le_of_sum_le {α : Type*} [Fintype α] {lam D : α → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hlam : ∀ i, 0 < lam i) (hD_pos : ∀ i, 0 < D i) (hD_le : ∀ i, D i ≤ lam i)
    (hsum : ∑ i : α, D i ≤ waterFillTotalDistortion lam μ) :
    waterFillRateBase2 lam μ ≤ (2 : ℝ)⁻¹ * ∑ i : α, Real.logb 2 (lam i / D i) := by
  rw [waterFillRateBase2_eq_div_log_two]
  have h_rhs :
      (2 : ℝ)⁻¹ * ∑ i : α, Real.logb 2 (lam i / D i) =
        ((2 : ℝ)⁻¹ * ∑ i : α, Real.log (lam i / D i)) / Real.log 2 := by
    simp only [Real.logb, ← Finset.sum_div, mul_div_assoc]
  rw [h_rhs]
  exact div_le_div_of_nonneg_right
    (waterFillRate_le_of_sum_le hμ hlam hD_pos hD_le hsum) (Real.log_nonneg one_le_two)
/-- Uniqueness of the optimal reverse water-filling distortion allocation: under the constraints
`0 < D_i ≤ λ_i` and `∑ i, D_i ≤ waterFillTotalDistortion lam μ`, the rate
`(1/2) ∑ i, log(λ_i / D_i)` equals `waterFillRate lam μ` if and only if
`D i = waterFillDistortion μ (lam i)` for every component `i : α`. -/
theorem waterFillRate_eq_iff_forall_eq {α : Type*} [Fintype α] {lam D : α → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hlam : ∀ i, 0 < lam i) (hD_pos : ∀ i, 0 < D i) (hD_le : ∀ i, D i ≤ lam i)
    (hsum : ∑ i : α, D i ≤ waterFillTotalDistortion lam μ) :
    (2 : ℝ)⁻¹ * ∑ i : α, Real.log (lam i / D i) = waterFillRate lam μ ↔
      ∀ i : α, D i = waterFillDistortion μ (lam i) := by
  rw [waterFillRate_eq_sum_log_div_waterFillDistortion]
  refine ⟨fun hEq i ↦ ?_, fun hForall ↦ by simp_rw [hForall]⟩
  have hsum_log : ∑ j : α, Real.log (D j / waterFillDistortion μ (lam j)) = 0 := by
    have h1 :
        ∑ j : α,
          (Real.log (lam j / waterFillDistortion μ (lam j)) - Real.log (lam j / D j)) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ ↦
      (log_lam_div_waterFillDistortion_sub_log_lam_div hμ (hlam j) (hD_pos j)).symm
  have hterm_nonneg : ∀ j : α,
      0 ≤ (D j - waterFillDistortion μ (lam j)) / μ -
        Real.log (D j / waterFillDistortion μ (lam j)) := fun j ↦
    sub_nonneg.mpr (log_div_waterFillDistortion_le hμ (hlam j) (hD_pos j) (hD_le j))
  have hsum_diff_le :
      ∑ j : α, ((D j - waterFillDistortion μ (lam j)) / μ -
        Real.log (D j / waterFillDistortion μ (lam j))) ≤ 0 := by
    rw [Finset.sum_sub_distrib, hsum_log, sub_zero, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← waterFillTotalDistortion_def]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum) hμ.le
  have hsum_diff_zero :
      ∑ j : α, ((D j - waterFillDistortion μ (lam j)) / μ -
        Real.log (D j / waterFillDistortion μ (lam j))) = 0 :=
    le_antisymm hsum_diff_le (Finset.sum_nonneg fun j _ ↦ hterm_nonneg j)
  have hi_zero :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hterm_nonneg j)).mp hsum_diff_zero i
      (Finset.mem_univ i)
  exact (log_div_waterFillDistortion_eq_iff hμ (hlam i) (hD_pos i) (hD_le i)).mp
    (sub_eq_zero.mp hi_zero).symm

/-! ### 4. Multi-Stage Reverse Water-Filling Nesting and No-Rate-Penalty Telescoping -/

/-- `(K + 1)`-stage reverse water-filling distortion schedule `D_i^{(k)}` associated with initial
component variances `lam : α → ℝ` and `K`-stage water levels `μ : Fin K → ℝ`:
at stage `0`, `D_i^{(0)} = λ_i`; at stage `j.succ`, `D_i^{(j+1)} = min(μ_j, λ_i)`. -/
def waterFillStageSchedule {K : ℕ} {α : Type*} (lam : α → ℝ) (μ : Fin K → ℝ)
    (k : Fin (K + 1)) (i : α) : ℝ :=
  Fin.cases (lam i) (fun j : Fin K ↦ waterFillDistortion (μ j) (lam i)) k
/-- Definitional unfolding of `waterFillStageSchedule`. -/
theorem waterFillStageSchedule_def {K : ℕ} {α : Type*} (lam : α → ℝ) (μ : Fin K → ℝ)
    (k : Fin (K + 1)) (i : α) :
    waterFillStageSchedule lam μ k i =
      Fin.cases (lam i) (fun j : Fin K ↦ waterFillDistortion (μ j) (lam i)) k := by rfl
/-- At stage `0`, `waterFillStageSchedule lam μ 0 i = lam i`. -/
@[simp, grind =] theorem waterFillStageSchedule_zero {K : ℕ} {α : Type*}
    (lam : α → ℝ) (μ : Fin K → ℝ) (i : α) : waterFillStageSchedule lam μ 0 i = lam i := by rfl
/-- At stage `j.succ`, `waterFillStageSchedule` evaluates to `waterFillDistortion (μ j) (lam i)`. -/
@[simp, grind =] theorem waterFillStageSchedule_succ {K : ℕ} {α : Type*}
    (lam : α → ℝ) (μ : Fin K → ℝ) (j : Fin K) (i : α) :
    waterFillStageSchedule lam μ j.succ i = waterFillDistortion (μ j) (lam i) := by rfl
/-- The total distortion across all components at refinement stage `j.succ` equals
`waterFillTotalDistortion lam (μ j)`. -/
theorem sum_waterFillStageSchedule_succ {K : ℕ} {α : Type*} [Fintype α]
    (lam : α → ℝ) (μ : Fin K → ℝ) (j : Fin K) :
    ∑ i : α, waterFillStageSchedule lam μ j.succ i = waterFillTotalDistortion lam (μ j) := by rfl
/-- Every stage distortion `waterFillStageSchedule lam μ k i` is bounded above by `lam i`. -/
theorem waterFillStageSchedule_le_lam {K : ℕ} {α : Type*}
    (lam : α → ℝ) (μ : Fin K → ℝ) (k : Fin (K + 1)) (i : α) :
    waterFillStageSchedule lam μ k i ≤ lam i := by
  induction k using Fin.cases with
  | zero => exact le_rfl
  | succ j => exact waterFillDistortion_le_right (μ j) (lam i)
/-- When the water-level sequence `μ : Fin K → ℝ` is antitone (`μ_1 ≥ μ_2 ≥ ⋯ ≥ μ_K`), the
per-component distortion schedule `k ↦ waterFillStageSchedule lam μ k i` is antitone for every
component `i : α`, ensuring all increment variances `D_i^{(k-1)} - D_i^{(k)} ≥ 0`. -/
theorem antitone_waterFillStageSchedule {K : ℕ} {α : Type*}
    (lam : α → ℝ) {μ : Fin K → ℝ} (hμ : Antitone μ) (i : α) :
    Antitone (fun k : Fin (K + 1) ↦ waterFillStageSchedule lam μ k i) := by
  intro k₁ k₂ hle
  induction k₁ using Fin.cases with
  | zero => exact waterFillStageSchedule_le_lam lam μ k₂ i
  | succ j₁ =>
      induction k₂ using Fin.cases with
      | zero => exact absurd hle (Fin.not_le.mpr (Fin.succ_pos j₁))
      | succ j₂ => exact waterFillDistortion_mono_left (hμ (Fin.succ_le_succ_iff.mp hle)) (lam i)
/-- Strict positivity of `waterFillStageSchedule lam μ k i` when `∀ i, 0 < lam i` and
`∀ j, 0 < μ j`. -/
theorem waterFillStageSchedule_pos {K : ℕ} {α : Type*}
    {lam : α → ℝ} {μ : Fin K → ℝ} (hlam : ∀ i, 0 < lam i) (hμ : ∀ j, 0 < μ j)
    (k : Fin (K + 1)) (i : α) : 0 < waterFillStageSchedule lam μ k i := by
  induction k using Fin.cases with
  | zero => exact hlam i
  | succ j => exact waterFillDistortion_pos (hμ j) (hlam i)
/-- Component incremental rate `ΔR_i^{(k)} = (1/2) log(D_i^{(k-1)} / D_i^{(k)})` at refinement
step `k : Fin K` and component `i : α`. -/
noncomputable def waterFillIncrementalComponentRate {K : ℕ} {α : Type*}
    (lam : α → ℝ) (μ : Fin K → ℝ) (k : Fin K) (i : α) : ℝ :=
  (2 : ℝ)⁻¹ * Real.log (waterFillStageSchedule lam μ k.castSucc i /
    waterFillStageSchedule lam μ k.succ i)
/-- Definitional unfolding of `waterFillIncrementalComponentRate`. -/
theorem waterFillIncrementalComponentRate_def {K : ℕ} {α : Type*}
    (lam : α → ℝ) (μ : Fin K → ℝ) (k : Fin K) (i : α) :
    waterFillIncrementalComponentRate lam μ k i =
      (2 : ℝ)⁻¹ * Real.log (waterFillStageSchedule lam μ k.castSucc i /
        waterFillStageSchedule lam μ k.succ i) := by rfl
/-- Total incremental stage rate `ΔR^{(k)} = ∑ i, ΔR_i^{(k)}` at refinement step `k : Fin K`. -/
noncomputable def waterFillIncrementalRate {K : ℕ} {α : Type*} [Fintype α]
    (lam : α → ℝ) (μ : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ i : α, waterFillIncrementalComponentRate lam μ k i
/-- Definitional unfolding of `waterFillIncrementalRate`. -/
theorem waterFillIncrementalRate_def {K : ℕ} {α : Type*} [Fintype α]
    (lam : α → ℝ) (μ : Fin K → ℝ) (k : Fin K) :
    waterFillIncrementalRate lam μ k = ∑ i : α, waterFillIncrementalComponentRate lam μ k i := by
  rfl
/-- Exact agreement between `waterFillIncrementalRate lam μ k` and
`vectorGaussianIncrementalRate (waterFillStageSchedule lam μ) k`. -/
theorem waterFillIncrementalRate_eq_vectorGaussianIncrementalRate
    {K : ℕ} {α : Type*} [Fintype α] (lam : α → ℝ) (μ : Fin K → ℝ) (k : Fin K) :
    waterFillIncrementalRate lam μ k =
      vectorGaussianIncrementalRate (waterFillStageSchedule lam μ) k := by
  rw [waterFillIncrementalRate_def, vectorGaussianIncrementalRate_def, Finset.mul_sum]; rfl
/-- An inactive component at stage `k` (`lam i ≤ μ k`) under an antitone water-level schedule `μ`
retains distortion `D_i = lam i` and contributes zero incremental rate at stage `k`. -/
theorem waterFillIncrementalComponentRate_eq_zero_of_le {K : ℕ} {α : Type*}
    {lam : α → ℝ} {μ : Fin K → ℝ} (hμ : Antitone μ) {k : Fin K} {i : α} (hi : lam i ≤ μ k) :
    waterFillIncrementalComponentRate lam μ k i = 0 := by
  have hsucc : waterFillStageSchedule lam μ k.succ i = lam i := waterFillDistortion_of_le hi
  have hcast_le : waterFillStageSchedule lam μ k.castSucc i ≤ lam i :=
    waterFillStageSchedule_le_lam lam μ k.castSucc i
  have hsucc_le_cast :
      waterFillStageSchedule lam μ k.succ i ≤ waterFillStageSchedule lam μ k.castSucc i :=
    antitone_waterFillStageSchedule lam hμ i k.castSucc_le_succ
  have hcast : waterFillStageSchedule lam μ k.castSucc i = lam i :=
    le_antisymm hcast_le (hsucc ▸ hsucc_le_cast)
  rw [waterFillIncrementalComponentRate_def, hcast, hsucc]
  by_cases h0 : lam i = 0 <;> [(rw [h0]; simp); simp [div_self h0]]
/-- Nonnegativity of `waterFillIncrementalComponentRate lam μ k i` for antitone positive water
levels and positive eigenvalues. -/
theorem waterFillIncrementalComponentRate_nonneg {K : ℕ} {α : Type*}
    {lam : α → ℝ} {μ : Fin K → ℝ} (hlam : ∀ i, 0 < lam i) (hμ_pos : ∀ j, 0 < μ j)
    (hμ : Antitone μ) (k : Fin K) (i : α) : 0 ≤ waterFillIncrementalComponentRate lam μ k i := by
  rw [waterFillIncrementalComponentRate_def]
  have hnext : 0 < waterFillStageSchedule lam μ k.succ i :=
    waterFillStageSchedule_pos hlam hμ_pos k.succ i
  have hle : waterFillStageSchedule lam μ k.succ i ≤ waterFillStageSchedule lam μ k.castSucc i :=
    antitone_waterFillStageSchedule lam hμ i k.castSucc_le_succ
  exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hnext).mpr hle))
/-- Nonnegativity of `waterFillIncrementalRate lam μ k` for antitone positive water levels and
positive eigenvalues. -/
theorem waterFillIncrementalRate_nonneg {K : ℕ} {α : Type*} [Fintype α]
    {lam : α → ℝ} {μ : Fin K → ℝ} (hlam : ∀ i, 0 < lam i) (hμ_pos : ∀ j, 0 < μ j)
    (hμ : Antitone μ) (k : Fin K) : 0 ≤ waterFillIncrementalRate lam μ k :=
  Finset.sum_nonneg fun i _ ↦ waterFillIncrementalComponentRate_nonneg hlam hμ_pos hμ k i
/-- Componentwise no-rate-penalty telescoping across `m + 1` reverse water-filling stages:
`∑ k : Fin (m + 1), ΔR_i^{(k)} = waterFillComponentRate (μ (Fin.last m)) (lam i)`. -/
theorem sum_waterFillIncrementalComponentRate_eq_waterFillComponentRate
    {m : ℕ} {α : Type*} {lam : α → ℝ} {μ : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) (hμ : ∀ j, 0 < μ j) (i : α) :
    ∑ k : Fin (m + 1), waterFillIncrementalComponentRate lam μ k i =
      waterFillComponentRate (μ (Fin.last m)) (lam i) := by
  induction m with
  | zero =>
      rw [Fin.sum_univ_one, waterFillIncrementalComponentRate_def,
        waterFillComponentRate_eq_half_log_div_waterFillDistortion]; rfl
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      let μ_init : Fin (m + 1) → ℝ := fun k ↦ μ k.castSucc
      have h_init :
          ∑ k : Fin (m + 1), waterFillIncrementalComponentRate lam μ k.castSucc i =
            ∑ k : Fin (m + 1), waterFillIncrementalComponentRate lam μ_init k i := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [waterFillIncrementalComponentRate, μ_init]
        congr 3; induction k using Fin.cases <;> rfl
      rw [h_init, ih (fun j ↦ hμ j.castSucc),
        waterFillComponentRate_eq_half_log_div_waterFillDistortion,
        waterFillComponentRate_eq_half_log_div_waterFillDistortion]
      dsimp only [μ_init, waterFillIncrementalComponentRate]
      have h_idx : (Fin.last (m + 1)).castSucc = (Fin.last m).castSucc.succ := Fin.ext (by simp)
      have h_cast_last :
          waterFillStageSchedule lam μ (Fin.last (m + 1)).castSucc i =
            waterFillDistortion (μ (Fin.last m).castSucc) (lam i) := by
        rw [h_idx, waterFillStageSchedule_succ]
      have h_succ_last :
          waterFillStageSchedule lam μ (Fin.last (m + 1)).succ i =
            waterFillDistortion (μ (Fin.last (m + 1))) (lam i) := by rfl
      rw [h_cast_last, h_succ_last, ← mul_add]
      have h1 : 0 < lam i / waterFillDistortion (μ (Fin.last m).castSucc) (lam i) :=
        div_pos (hlam i) (waterFillDistortion_pos (hμ _) (hlam i))
      have h2 :
          0 < waterFillDistortion (μ (Fin.last m).castSucc) (lam i) /
            waterFillDistortion (μ (Fin.last (m + 1))) (lam i) :=
        div_pos (waterFillDistortion_pos (hμ _) (hlam i))
          (waterFillDistortion_pos (hμ _) (hlam i))
      rw [← Real.log_mul h1.ne' h2.ne',
        div_mul_div_cancel₀ (waterFillDistortion_pos (hμ _) (hlam i)).ne']
/-- Total no-rate-penalty telescoping across `m + 1` reverse water-filling stages:
the sum of the stage incremental rates equals the single-shot reverse water-filling rate at the
terminal water level `μ (Fin.last m)`. -/
theorem sum_waterFillIncrementalRate_eq_waterFillRate
    {m : ℕ} {α : Type*} [Fintype α] {lam : α → ℝ} {μ : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) (hμ : ∀ j, 0 < μ j) :
    ∑ k : Fin (m + 1), waterFillIncrementalRate lam μ k =
      waterFillRate lam (μ (Fin.last m)) := by
  simp_rw [waterFillIncrementalRate_eq_vectorGaussianIncrementalRate]
  have h := sum_univ_vectorGaussianIncrementalRate_eq_stageRate
    (waterFillStageSchedule lam μ) (waterFillStageSchedule_pos hlam hμ)
  rw [h, waterFillRate_eq_vectorGaussianStageRate]; rfl
/-- At the initial stage `0 : Fin (m + 1)`, the incremental stage rate equals the single-shot
reverse water-filling rate at water level `μ 0`. -/
theorem waterFillIncrementalRate_zero_eq_waterFillRate
    {m : ℕ} {α : Type*} [Fintype α] (lam : α → ℝ) (μ : Fin (m + 1) → ℝ) :
    waterFillIncrementalRate lam μ 0 = waterFillRate lam (μ 0) := by
  rw [waterFillIncrementalRate_def, waterFillRate_eq_sum_log_div_waterFillDistortion,
    Finset.mul_sum]; rfl
/-- For any refinement step `k.succ` (`k : Fin m`), the stage incremental rate equals the
difference of single-shot reverse water-filling rates `R(μ_{k+1}) - R(μ_k)`. -/
theorem waterFillIncrementalRate_succ_eq_sub
    {m : ℕ} {α : Type*} [Fintype α] {lam : α → ℝ} {μ : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) (hμ : ∀ j, 0 < μ j) (k : Fin m) :
    waterFillIncrementalRate lam μ k.succ =
      waterFillRate lam (μ k.succ) - waterFillRate lam (μ k.castSucc) := by
  rw [waterFillIncrementalRate_eq_vectorGaussianIncrementalRate]
  have h := vectorGaussianIncrementalRate_eq_sub lam (waterFillStageSchedule lam μ) k.succ
    hlam (waterFillStageSchedule_pos hlam hμ k.succ.castSucc)
    (waterFillStageSchedule_pos hlam hμ k.succ.succ)
  rw [h, waterFillRate_eq_vectorGaussianStageRate, waterFillRate_eq_vectorGaussianStageRate]; rfl
/-- Exact per-stage total mean squared error under the product Gaussian test-channel measure
`vectorGaussianTestChannelMeasure (waterFillStageSchedule lam μ)`: at every refinement stage
`j.succ`, `E[∑ i, (y_i - y_hat_i^{(j+1)})²] = waterFillTotalDistortion lam (μ j)`. -/
theorem integral_sum_sq_vectorGaussianStageError_waterFillStageSchedule
    {K : ℕ} {α : Type*} [Fintype α] {lam : α → ℝ} {μ : Fin K → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hμ_nonneg : ∀ j, 0 ≤ μ j) (hμ : Antitone μ) (j : Fin K) :
    ∫ ω, (∑ i : α, (vectorGaussianSourceRV ω i - vectorGaussianStageRecon j.succ ω i) ^ 2)
      ∂(vectorGaussianTestChannelMeasure (waterFillStageSchedule lam μ)) =
      waterFillTotalDistortion lam (μ j) := by
  have hanti : ∀ i : α, Antitone (fun k ↦ waterFillStageSchedule lam μ k i) :=
    antitone_waterFillStageSchedule lam hμ
  have hlast : ∀ i : α, 0 ≤ waterFillStageSchedule lam μ (Fin.last K) i := fun i ↦ by
    induction K with
    | zero => exact hlam i
    | succ m => exact waterFillDistortion_nonneg (hμ_nonneg (Fin.last m)) (hlam i)
  exact integral_sum_sq_vectorGaussianStageError hanti hlast j.succ

/-! ### 5. The Three Two-Component Reverse Water-Filling Activation Regimes -/

/-- Case (a) of two-component, two-stage reverse water-filling (`λ_1 > μ_1 ≥ λ_2 > μ_2 > 0`):
component 1 is active at stage 1 while component 2 is inactive at stage 1 and activated at
stage 2. -/
theorem waterFill_regime_a {lam₁ lam₂ μ₁ μ₂ : ℝ}
    (hμ₂ : 0 < μ₂) (hlam₂ : μ₂ < lam₂) (hμ₁_ge : lam₂ ≤ μ₁) (hlam₁ : μ₁ < lam₁) :
    let lam : Fin 2 → ℝ := ![lam₁, lam₂]
    let μ : Fin 2 → ℝ := ![μ₁, μ₂]
    waterFillStageSchedule lam μ 1 0 = μ₁ ∧ waterFillStageSchedule lam μ 1 1 = lam₂ ∧
    waterFillIncrementalComponentRate lam μ 0 0 = (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₁) ∧
    waterFillIncrementalComponentRate lam μ 0 1 = 0 ∧
    waterFillStageSchedule lam μ 2 0 = μ₂ ∧ waterFillStageSchedule lam μ 2 1 = μ₂ ∧
    waterFillIncrementalComponentRate lam μ 1 0 = (2 : ℝ)⁻¹ * Real.log (μ₁ / μ₂) ∧
    waterFillIncrementalComponentRate lam μ 1 1 = (2 : ℝ)⁻¹ * Real.log (lam₂ / μ₂) ∧
    (waterFillIncrementalComponentRate lam μ 0 0 + waterFillIncrementalComponentRate lam μ 0 1) +
      (waterFillIncrementalComponentRate lam μ 1 0 + waterFillIncrementalComponentRate lam μ 1 1) =
      (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₂) + (2 : ℝ)⁻¹ * Real.log (lam₂ / μ₂) ∧
    ∑ k : Fin 2, waterFillIncrementalRate lam μ k =
      (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₂) + (2 : ℝ)⁻¹ * Real.log (lam₂ / μ₂) := by
  dsimp only
  have h10 : waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 0 = μ₁ :=
    waterFillDistortion_of_lt hlam₁
  have h11 : waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 1 = lam₂ :=
    waterFillDistortion_of_le hμ₁_ge
  have h20 : waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 2 0 = μ₂ :=
    waterFillDistortion_of_lt (lt_trans (lt_of_lt_of_le hlam₂ hμ₁_ge) hlam₁)
  have h21 : waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 2 1 = μ₂ :=
    waterFillDistortion_of_lt hlam₂
  have hR00 : waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 0 0 =
      (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₁) := by
    change (2 : ℝ)⁻¹ * Real.log (lam₁ / waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 0) = _
    rw [h10]
  have hR01 : waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 0 1 = 0 := by
    change (2 : ℝ)⁻¹ * Real.log (lam₂ / waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 1) = 0
    rw [h11, div_self (lt_trans hμ₂ hlam₂).ne', Real.log_one, mul_zero]
  have hR10 : waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 1 0 =
      (2 : ℝ)⁻¹ * Real.log (μ₁ / μ₂) := by
    change (2 : ℝ)⁻¹ * Real.log (waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 0 /
      waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 2 0) = _; rw [h10, h20]
  have hR11 : waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 1 1 =
      (2 : ℝ)⁻¹ * Real.log (lam₂ / μ₂) := by
    change (2 : ℝ)⁻¹ * Real.log (waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 1 /
      waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 2 1) = _; rw [h11, h21]
  have hμ₁_pos : 0 < μ₁ := lt_of_lt_of_le (lt_trans hμ₂ hlam₂) hμ₁_ge
  have hlam₁_pos : 0 < lam₁ := lt_trans hμ₁_pos hlam₁
  have h_sum_comp :
      (waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 0 0 +
        waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 0 1) +
      (waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 1 0 +
        waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 1 1) =
      (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₂) + (2 : ℝ)⁻¹ * Real.log (lam₂ / μ₂) := by
    rw [hR00, hR01, hR10, hR11, add_zero, ← add_assoc, ← mul_add,
      ← Real.log_mul (div_pos hlam₁_pos hμ₁_pos).ne' (div_pos hμ₁_pos hμ₂).ne',
      div_mul_div_cancel₀ hμ₁_pos.ne']
  have h_sum_tot :
      ∑ k : Fin 2, waterFillIncrementalRate ![lam₁, lam₂] ![μ₁, μ₂] k =
        (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₂) + (2 : ℝ)⁻¹ * Real.log (lam₂ / μ₂) := by
    rw [Fin.sum_univ_two, waterFillIncrementalRate_def, waterFillIncrementalRate_def,
      Fin.sum_univ_two, Fin.sum_univ_two, h_sum_comp]
  exact ⟨h10, h11, hR00, hR01, h20, h21, hR10, hR11, h_sum_comp, h_sum_tot⟩
/-- Case (b) of two-component, two-stage reverse water-filling
(`λ_1 > μ_1 > μ_2 > 0` and `λ_2 > μ_1 > μ_2 > 0`): both components are active at stage 1 and
remain active at stage 2. -/
theorem waterFill_regime_b {lam₁ lam₂ μ₁ μ₂ : ℝ}
    (hμ₂ : 0 < μ₂) (hμ₁ : μ₂ < μ₁) (hlam₁ : μ₁ < lam₁) (hlam₂ : μ₁ < lam₂) :
    let lam : Fin 2 → ℝ := ![lam₁, lam₂]
    let μ : Fin 2 → ℝ := ![μ₁, μ₂]
    waterFillStageSchedule lam μ 1 0 = μ₁ ∧ waterFillStageSchedule lam μ 1 1 = μ₁ ∧
    waterFillIncrementalComponentRate lam μ 0 0 = (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₁) ∧
    waterFillIncrementalComponentRate lam μ 0 1 = (2 : ℝ)⁻¹ * Real.log (lam₂ / μ₁) ∧
    waterFillStageSchedule lam μ 2 0 = μ₂ ∧ waterFillStageSchedule lam μ 2 1 = μ₂ ∧
    waterFillIncrementalComponentRate lam μ 1 0 = (2 : ℝ)⁻¹ * Real.log (μ₁ / μ₂) ∧
    waterFillIncrementalComponentRate lam μ 1 1 = (2 : ℝ)⁻¹ * Real.log (μ₁ / μ₂) ∧
    ∑ k : Fin 2, waterFillIncrementalRate lam μ k =
      (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₂) + (2 : ℝ)⁻¹ * Real.log (lam₂ / μ₂) := by
  dsimp only
  have h10 : waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 0 = μ₁ :=
    waterFillDistortion_of_lt hlam₁
  have h11 : waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 1 = μ₁ :=
    waterFillDistortion_of_lt hlam₂
  have h20 : waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 2 0 = μ₂ :=
    waterFillDistortion_of_lt (lt_trans hμ₁ hlam₁)
  have h21 : waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 2 1 = μ₂ :=
    waterFillDistortion_of_lt (lt_trans hμ₁ hlam₂)
  have hR00 : waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 0 0 =
      (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₁) := by
    change (2 : ℝ)⁻¹ * Real.log (lam₁ / waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 0) = _
    rw [h10]
  have hR01 : waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 0 1 =
      (2 : ℝ)⁻¹ * Real.log (lam₂ / μ₁) := by
    change (2 : ℝ)⁻¹ * Real.log (lam₂ / waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 1) = _
    rw [h11]
  have hR10 : waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 1 0 =
      (2 : ℝ)⁻¹ * Real.log (μ₁ / μ₂) := by
    change (2 : ℝ)⁻¹ * Real.log (waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 0 /
      waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 2 0) = _; rw [h10, h20]
  have hR11 : waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 1 1 =
      (2 : ℝ)⁻¹ * Real.log (μ₁ / μ₂) := by
    change (2 : ℝ)⁻¹ * Real.log (waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 1 /
      waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 2 1) = _; rw [h11, h21]
  have hμ₁_pos : 0 < μ₁ := lt_trans hμ₂ hμ₁
  have hlam₁_pos : 0 < lam₁ := lt_trans hμ₁_pos hlam₁
  have hlam₂_pos : 0 < lam₂ := lt_trans hμ₁_pos hlam₂
  have h_sum_tot :
      ∑ k : Fin 2, waterFillIncrementalRate ![lam₁, lam₂] ![μ₁, μ₂] k =
        (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₂) + (2 : ℝ)⁻¹ * Real.log (lam₂ / μ₂) := by
    rw [Fin.sum_univ_two, waterFillIncrementalRate_def, waterFillIncrementalRate_def,
      Fin.sum_univ_two, Fin.sum_univ_two, hR00, hR01, hR10, hR11]
    have hcomp₁ : (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₁) + (2 : ℝ)⁻¹ * Real.log (μ₁ / μ₂) =
        (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₂) := by
      rw [← mul_add, ← Real.log_mul (div_pos hlam₁_pos hμ₁_pos).ne' (div_pos hμ₁_pos hμ₂).ne',
        div_mul_div_cancel₀ hμ₁_pos.ne']
    have hcomp₂ : (2 : ℝ)⁻¹ * Real.log (lam₂ / μ₁) + (2 : ℝ)⁻¹ * Real.log (μ₁ / μ₂) =
        (2 : ℝ)⁻¹ * Real.log (lam₂ / μ₂) := by
      rw [← mul_add, ← Real.log_mul (div_pos hlam₂_pos hμ₁_pos).ne' (div_pos hμ₁_pos hμ₂).ne',
        div_mul_div_cancel₀ hμ₁_pos.ne']
    linarith
  exact ⟨h10, h11, hR00, hR01, h20, h21, hR10, hR11, h_sum_tot⟩
/-- Case (c) of two-component, two-stage reverse water-filling
(`μ_1 ≥ λ_1 > μ_2 ≥ λ_2 > 0`): both components are inactive at stage 1, and component 1 is
activated at stage 2 while component 2 remains inactive. -/
theorem waterFill_regime_c {lam₁ lam₂ μ₁ μ₂ : ℝ}
    (hlam₂ : 0 < lam₂) (hμ₂_ge : lam₂ ≤ μ₂) (hlam₁ : μ₂ < lam₁) (hμ₁_ge : lam₁ ≤ μ₁) :
    let lam : Fin 2 → ℝ := ![lam₁, lam₂]
    let μ : Fin 2 → ℝ := ![μ₁, μ₂]
    waterFillStageSchedule lam μ 1 0 = lam₁ ∧ waterFillStageSchedule lam μ 1 1 = lam₂ ∧
    waterFillIncrementalComponentRate lam μ 0 0 = 0 ∧
    waterFillIncrementalComponentRate lam μ 0 1 = 0 ∧
    waterFillStageSchedule lam μ 2 0 = μ₂ ∧ waterFillStageSchedule lam μ 2 1 = lam₂ ∧
    waterFillIncrementalComponentRate lam μ 1 0 = (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₂) ∧
    waterFillIncrementalComponentRate lam μ 1 1 = 0 ∧
    ∑ k : Fin 2, waterFillIncrementalRate lam μ k = (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₂) := by
  dsimp only
  have h10 : waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 0 = lam₁ :=
    waterFillDistortion_of_le hμ₁_ge
  have h11 : waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 1 = lam₂ :=
    waterFillDistortion_of_le (le_trans hμ₂_ge (le_trans hlam₁.le hμ₁_ge))
  have h20 : waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 2 0 = μ₂ :=
    waterFillDistortion_of_lt hlam₁
  have h21 : waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 2 1 = lam₂ :=
    waterFillDistortion_of_le hμ₂_ge
  have hlam₁_pos : 0 < lam₁ := lt_of_le_of_lt (le_trans hlam₂.le hμ₂_ge) hlam₁
  have hR00 : waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 0 0 = 0 := by
    change (2 : ℝ)⁻¹ * Real.log (lam₁ / waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 0) = 0
    rw [h10, div_self hlam₁_pos.ne', Real.log_one, mul_zero]
  have hR01 : waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 0 1 = 0 := by
    change (2 : ℝ)⁻¹ * Real.log (lam₂ / waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 1) = 0
    rw [h11, div_self hlam₂.ne', Real.log_one, mul_zero]
  have hR10 : waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 1 0 =
      (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₂) := by
    change (2 : ℝ)⁻¹ * Real.log (waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 0 /
      waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 2 0) = _; rw [h10, h20]
  have hR11 : waterFillIncrementalComponentRate ![lam₁, lam₂] ![μ₁, μ₂] 1 1 = 0 := by
    change (2 : ℝ)⁻¹ * Real.log (waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 1 1 /
      waterFillStageSchedule ![lam₁, lam₂] ![μ₁, μ₂] 2 1) = 0
    rw [h11, h21, div_self hlam₂.ne', Real.log_one, mul_zero]
  have h_sum_tot :
      ∑ k : Fin 2, waterFillIncrementalRate ![lam₁, lam₂] ![μ₁, μ₂] k =
        (2 : ℝ)⁻¹ * Real.log (lam₁ / μ₂) := by
    rw [Fin.sum_univ_two, waterFillIncrementalRate_def, waterFillIncrementalRate_def,
      Fin.sum_univ_two, Fin.sum_univ_two, hR00, hR01, hR10, hR11]; ring
  exact ⟨h10, h11, hR00, hR01, h20, h21, hR10, hR11, h_sum_tot⟩
/-- Non-vacuous intended-domain witness instantiating the three two-component, two-stage reverse
water-filling activation regimes on the paper's diagram parameter tuples
(`(5.5, 2.5, 3.5, 1.8)`, `(5.5, 4.0, 2.5, 1.2)`, and `(5.5, 2.0, 6.5, 3.0)`). -/
theorem exists_waterFill_three_regimes_witness :
    ∃ (lam_a μ_a lam_b μ_b lam_c μ_c : Fin 2 → ℝ),
      waterFillTotalDistortion lam_a (μ_a 0) = 6 ∧
      waterFillTotalDistortion lam_a (μ_a 1) = (18 : ℝ) / 5 ∧
      ∑ k : Fin 2, waterFillIncrementalRate lam_a μ_a k = waterFillRate lam_a (μ_a 1) ∧
      waterFillTotalDistortion lam_b (μ_b 0) = 5 ∧
      waterFillTotalDistortion lam_b (μ_b 1) = (12 : ℝ) / 5 ∧
      ∑ k : Fin 2, waterFillIncrementalRate lam_b μ_b k = waterFillRate lam_b (μ_b 1) ∧
      waterFillTotalDistortion lam_c (μ_c 0) = (15 : ℝ) / 2 ∧
      waterFillTotalDistortion lam_c (μ_c 1) = 5 ∧
      ∑ k : Fin 2, waterFillIncrementalRate lam_c μ_c k = waterFillRate lam_c (μ_c 1) := by
  let lam_a : Fin 2 → ℝ := ![11 / 2, 5 / 2]
  let μ_a : Fin 2 → ℝ := ![7 / 2, 9 / 5]
  let lam_b : Fin 2 → ℝ := ![11 / 2, 4]
  let μ_b : Fin 2 → ℝ := ![5 / 2, 6 / 5]
  let lam_c : Fin 2 → ℝ := ![11 / 2, 2]
  let μ_c : Fin 2 → ℝ := ![13 / 2, 3]
  refine ⟨lam_a, μ_a, lam_b, μ_b, lam_c, μ_c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [waterFillTotalDistortion_def, waterFillDistortion_def, Fin.sum_univ_two, lam_a, μ_a]
    norm_num
  · simp [waterFillTotalDistortion_def, waterFillDistortion_def, Fin.sum_univ_two, lam_a, μ_a]
    norm_num
  · exact sum_waterFillIncrementalRate_eq_waterFillRate
      (fun i ↦ by fin_cases i <;> simp [lam_a]) (fun j ↦ by fin_cases j <;> simp [μ_a])
  · simp [waterFillTotalDistortion_def, waterFillDistortion_def, Fin.sum_univ_two, lam_b, μ_b]
    norm_num
  · simp [waterFillTotalDistortion_def, waterFillDistortion_def, Fin.sum_univ_two, lam_b, μ_b]
    norm_num
  · exact sum_waterFillIncrementalRate_eq_waterFillRate
      (fun i ↦ by fin_cases i <;> simp [lam_b]) (fun j ↦ by fin_cases j <;> simp [μ_b])
  · simp [waterFillTotalDistortion_def, waterFillDistortion_def, Fin.sum_univ_two, lam_c, μ_c]
    norm_num
  · simp [waterFillTotalDistortion_def, waterFillDistortion_def, Fin.sum_univ_two, lam_c, μ_c]
    norm_num
  · exact sum_waterFillIncrementalRate_eq_waterFillRate
      (fun i ↦ by fin_cases i <;> simp [lam_c]) (fun j ↦ by fin_cases j <;> simp [μ_c])

end Papers.arxiv_2606_12876
