module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Jung, Georgy Noarov, Ramya
   Ramalingam, Aaron Roth, "Batch Multivalid Conformal Prediction", arXiv:2209.15145 (v1),
   https://arxiv.org/abs/2209.15145. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.Floor
public import Papers.arxiv_2209_15145.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# `BatchMVP`, Quantile Multicalibration, and Empirical Score Distributions

This module formalizes the uniform discretization grid, rounding operator, quantile calibration
error, approximate quantile multicalibration, the iterative `BatchMVP` algorithm (together with its
literal un-repaired update rule for errata verification), the reachable model class $\mathcal{C}_t$,
and the empirical joint feature-score distribution $\tilde{\mathcal{S}}_S$ from *Batch Multivalid
Conformal Prediction* (`arXiv:2209.15145v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_15145.unitGrid`, `Papers.arxiv_2209_15145.roundToGrid`: uniform grid
  $[1/m]$ and nearest-point rounding operator.
* `Papers.arxiv_2209_15145.mvpInitModel`, `Papers.arxiv_2209_15145.mvpModelFinset`: initial
  rounded predictor $f_0$ and dataset-independent candidate class $\mathcal{C}_t$.
* `Papers.arxiv_2209_15145.bucketQuantileError`, `Papers.arxiv_2209_15145.quantileCalibError`,
  `Papers.arxiv_2209_15145.IsApproxQuantileMulticalibrated`: single-bucket and groupwise $L_2$
  quantile calibration error $Q(f, g)$ and $\alpha$-approximate $q$-quantile multicalibration.
* `Papers.arxiv_2209_15145.batchMVPStep`, `Papers.arxiv_2209_15145.batchMVPRun`,
  `Papers.arxiv_2209_15145.literalBatchMVPStep`: `BatchMVP` iterations.
* `Papers.arxiv_2209_15145.scoreSample`, `Papers.arxiv_2209_15145.empiricalScoreMeasure`:
  nonconformity score sample extraction and empirical joint distribution $\tilde{\mathcal{S}}_S$.

## Source correspondence

* `BatchMVP` (`alg:batch-quantile-multicalibrator`, `main.tex`,
  lines 539--594 and 1367--1372): `quantileCalibError`, `IsApproxQuantileMulticalibrated`,
  `unitGrid`, `roundToGrid`, `batchMVPStep`, `batchMVPRun`, `literalBatchMVPStep`,
  `mvpModelFinset`.
* Out-of-sample empirical distribution (`main.tex`, lines 658--659):
  `scoreSample`, `empiricalScoreMeasure`.

## Formalization Notes

* In `alg:batch-quantile-multicalibrator` (`main.tex`, lines 576 and 586), initialization is
  written $\min_{v \in [1/m]} |v - f(x)|$ rather than $\mathrm{argmin}_{v \in [1/m]} |v - f(x)|$,
  the patch shift is written $\Delta_t \in [1/m]$ (nonnegative) rather than updating to a grid
  threshold $v'_t = v_t + \Delta_t \in [1/m]$, and selecting $v'_t$ by minimizing
  $|\Pr[s \le v' \mid x \in B_t] - q|$ rather than conditional pinball risk fails on discrete
  empirical distributions (`main.tex`, line 1496). Both the repaired `batchMVPStep` and the literal
  `literalBatchMVPStep` are defined here; counterexamples are proved in
  `Papers/arxiv_2209_15145/Errata.lean` and documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2209_15145

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### `BatchMVP`: Discretization grid, rounding, and model class $\mathcal{C}_t$ -/

section GridAndRounding

/-- The uniform discretization grid $[1/m] = \{0, \frac{1}{m}, \frac{2}{m}, \dots, 1\}$ with
$m + 1$ points when $1 \le m$ (and $\{0\}$ when $m = 0$). -/
noncomputable def unitGrid (m : ℕ) : Finset ℝ :=
  (Finset.range (m + 1)).image (fun k : ℕ ↦ (k : ℝ) / (m : ℝ))

theorem unitGrid_def (m : ℕ) :
    unitGrid m = (Finset.range (m + 1)).image (fun k : ℕ ↦ (k : ℝ) / (m : ℝ)) := by
  rfl

theorem zero_mem_unitGrid (m : ℕ) : (0 : ℝ) ∈ unitGrid m := by
  rw [unitGrid_def, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), by simp⟩

theorem unitGrid_nonempty (m : ℕ) : (unitGrid m).Nonempty :=
  ⟨0, zero_mem_unitGrid m⟩

theorem one_mem_unitGrid {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) ∈ unitGrid m := by
  rw [unitGrid_def, Finset.mem_image]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), div_self hm0⟩

theorem mem_Icc_of_mem_unitGrid {m : ℕ} {v : ℝ} (hv : v ∈ unitGrid m) :
    v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitGrid_def, Finset.mem_image] at hv
  rcases hv with ⟨k, hk, rfl⟩
  rw [Finset.mem_range] at hk
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  · refine ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg m), ?_⟩
    rw [div_le_one (Nat.cast_pos.mpr hmpos)]
    exact_mod_cast Nat.le_of_lt_succ hk

theorem card_unitGrid_le (m : ℕ) : (unitGrid m).card ≤ m + 1 := by
  rw [unitGrid_def]
  exact Finset.card_image_le.trans (by simp)

theorem card_unitGrid {m : ℕ} (hm : 1 ≤ m) : (unitGrid m).card = m + 1 := by
  rw [unitGrid_def, Finset.card_image_of_injOn, Finset.card_range]
  intro a _ b _ hab
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : (a : ℝ) = (b : ℝ) := by
    have := congrArg (· * (m : ℝ)) hab
    simpa [div_mul_cancel₀ _ hm0] using this
  exact Nat.cast_injective this

/-- Rounding a real number $u \in \mathbb{R}$ to a nearest grid point in `unitGrid m`,
implementing $\mathrm{argmin}_{v \in [1/m]} |v - u|$. -/
noncomputable def roundToGrid (m : ℕ) (u : ℝ) : ℝ :=
  if m = 0 then 0
  else ((min m ⌊max 0 (u * (m : ℝ) + 1 / 2)⌋₊ : ℕ) : ℝ) / (m : ℝ)

theorem roundToGrid_def (m : ℕ) (u : ℝ) :
    roundToGrid m u =
      if m = 0 then 0
      else ((min m ⌊max 0 (u * (m : ℝ) + 1 / 2)⌋₊ : ℕ) : ℝ) / (m : ℝ) := by
  rfl

theorem roundToGrid_mem_unitGrid (m : ℕ) (u : ℝ) : roundToGrid m u ∈ unitGrid m := by
  by_cases hm : m = 0
  · subst hm
    rw [roundToGrid_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact zero_mem_unitGrid 0
  · rw [roundToGrid_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm, unitGrid_def, Finset.mem_image]
    refine ⟨min m ⌊max 0 (u * (m : ℝ) + 1 / 2)⌋₊, Finset.mem_range.mpr ?_, rfl⟩
    exact Nat.lt_succ_of_le (min_le_left _ _)

theorem abs_sub_roundToGrid_le {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |u - roundToGrid m u| ≤ 1 / (2 * (m : ℝ)) := by
  have hm0 : m ≠ 0 := by omega
  have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [roundToGrid_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
  have hnonneg : 0 ≤ u * (m : ℝ) + 1 / 2 := by positivity
  rw [max_eq_right hnonneg]
  set k : ℕ := ⌊u * (m : ℝ) + 1 / 2⌋₊
  have hk_lt : k < m + 1 := by
    rw [Nat.floor_lt hnonneg]
    have hum : u * (m : ℝ) ≤ (m : ℝ) := mul_le_of_le_one_left hmr.le hu1
    push_cast
    linarith
  have hk_le : k ≤ m := Nat.le_of_lt_succ hk_lt
  rw [min_eq_right hk_le]
  have hlo : (k : ℝ) ≤ u * (m : ℝ) + 1 / 2 := Nat.floor_le hnonneg
  have hhi : u * (m : ℝ) + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_le]
  constructor
  · have : (k : ℝ) / (m : ℝ) ≤ u + 1 / (2 * (m : ℝ)) := by
      rw [div_le_iff₀ hmr]
      have : (u + 1 / (2 * (m : ℝ))) * (m : ℝ) = u * (m : ℝ) + 1 / 2 := by field_simp
      linarith
    linarith
  · rw [sub_le_iff_le_add]
    have : u - 1 / (2 * (m : ℝ)) ≤ (k : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hmr]
      have : (u - 1 / (2 * (m : ℝ))) * (m : ℝ) = u * (m : ℝ) - 1 / 2 := by field_simp
      linarith
    linarith

theorem measurable_roundToGrid (m : ℕ) : Measurable (roundToGrid m) := by
  by_cases hm : m = 0
  · have : roundToGrid m = fun _ ↦ 0 := by ext u; simp [roundToGrid_def, hm]
    rw [this]; exact measurable_const
  · have h : roundToGrid m = fun u : ℝ ↦
        ((fun k : ℕ ↦ ((min m k : ℕ) : ℝ) / (m : ℝ))
          (⌊max 0 (u * (m : ℝ) + 1 / 2)⌋₊)) := by
      ext u; simp [roundToGrid_def, hm]
    rw [h]
    have hstep : Measurable (fun k : ℕ ↦ ((min m k : ℕ) : ℝ) / (m : ℝ)) :=
      measurable_of_countable _
    have hfloor : Measurable (fun u : ℝ ↦ ⌊max 0 (u * (m : ℝ) + 1 / 2)⌋₊) :=
      Nat.measurable_floor.comp
        (measurable_const.max ((measurable_id.mul_const _).add_const _))
    exact hstep.comp hfloor

end GridAndRounding

section MVPModelsPure

variable {𝒳 : Type*}

/-- Initial rounded predictor $f_0(x) = \mathrm{roundToGrid}(m, f(x))$ of `BatchMVP`. -/
noncomputable def mvpInitModel (m : ℕ) (f : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  roundToGrid m (f x)

theorem mvpInitModel_def (m : ℕ) (f : 𝒳 → ℝ) :
    mvpInitModel m f = fun x ↦ roundToGrid m (f x) := by
  rfl

@[simp]
theorem mvpInitModel_apply (m : ℕ) (f : 𝒳 → ℝ) (x : 𝒳) :
    mvpInitModel m f x = roundToGrid m (f x) := by
  rfl

theorem mvpInitModel_mem_unitGrid (m : ℕ) (f : 𝒳 → ℝ) (x : 𝒳) :
    mvpInitModel m f x ∈ unitGrid m :=
  roundToGrid_mem_unitGrid m (f x)

/-- Dataset-independent finite candidate class $\mathcal{C}_t$ of all models reachable after at
most $t$ grid-bucket patches starting from $f_0$ (`main.tex`, lines 1368--1372). -/
noncomputable def mvpModelFinset {ι : Type*} [Fintype ι] (m : ℕ) (g : ι → Set 𝒳)
    (f₀ : 𝒳 → ℝ) : ℕ → Finset (𝒳 → ℝ)
  | 0 => {f₀}
  | t + 1 => by
      classical
      exact (mvpModelFinset m g f₀ t).biUnion fun ft ↦
        (unitGrid m ×ˢ (Finset.univ : Finset ι) ×ˢ unitGrid m).image fun p ↦
          patchModel ft (levelGroupSet ft p.1 (g p.2.1)) (p.2.2 - p.1)

@[simp]
theorem mvpModelFinset_zero {ι : Type*} [Fintype ι] (m : ℕ) (g : ι → Set 𝒳) (f₀ : 𝒳 → ℝ) :
    mvpModelFinset m g f₀ 0 = {f₀} := by
  rfl

theorem mem_mvpModelFinset_succ_iff {ι : Type*} [Fintype ι] (m : ℕ) (g : ι → Set 𝒳)
    (f₀ : 𝒳 → ℝ) (t : ℕ) (h : 𝒳 → ℝ) :
    h ∈ mvpModelFinset m g f₀ (t + 1) ↔
      ∃ ft ∈ mvpModelFinset m g f₀ t, ∃ v ∈ unitGrid m, ∃ i : ι, ∃ v' ∈ unitGrid m,
        patchModel ft (levelGroupSet ft v (g i)) (v' - v) = h := by
  classical
  simp only [mvpModelFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨ft, hft, v, i, v', ⟨hv, hv'⟩, rfl⟩
    exact ⟨ft, hft, v, hv, i, v', hv', rfl⟩
  · rintro ⟨ft, hft, v, hv, i, v', hv', rfl⟩
    exact ⟨ft, hft, v, i, v', ⟨hv, hv'⟩, rfl⟩

theorem mvpModelFinset_subset_succ {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℕ) (g : ι → Set 𝒳) (f₀ : 𝒳 → ℝ) (t : ℕ) :
    mvpModelFinset m g f₀ t ⊆ mvpModelFinset m g f₀ (t + 1) := by
  intro ft hft
  rw [mem_mvpModelFinset_succ_iff]
  exact ⟨ft, hft, 0, zero_mem_unitGrid m, Classical.arbitrary ι, 0, zero_mem_unitGrid m, by simp⟩

/-- Every function in `mvpModelFinset m g f₀ t` has range contained in `unitGrid m` whenever `f₀`
does. -/
theorem range_subset_unitGrid_of_mem_mvpModelFinset {ι : Type*} [Fintype ι]
    {m : ℕ} {g : ι → Set 𝒳} {f₀ : 𝒳 → ℝ} (hf₀ : Set.range f₀ ⊆ (unitGrid m : Set ℝ)) :
    ∀ t : ℕ, ∀ h ∈ mvpModelFinset m g f₀ t, Set.range h ⊆ (unitGrid m : Set ℝ)
  | 0, h, hh => by
      rw [mvpModelFinset_zero, Finset.mem_singleton] at hh
      exact hh ▸ hf₀
  | t + 1, h, hh => by
      rw [mem_mvpModelFinset_succ_iff] at hh
      rcases hh with ⟨ft, hft, v, _, i, v', hv', rfl⟩
      have ih := range_subset_unitGrid_of_mem_mvpModelFinset hf₀ t ft hft
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ levelGroupSet ft v (g i)
      · rw [patchModel_of_mem hx, (mem_levelGroupSet_iff.mp hx).1, add_sub_cancel]
        exact hv'
      · rw [patchModel_of_not_mem hx]
        exact ih ⟨x, rfl⟩

end MVPModelsPure

section BatchMVPCalibration

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

theorem measurable_mvpInitModel (m : ℕ) {f : 𝒳 → ℝ} (hf : Measurable f) :
    Measurable (mvpInitModel m f) :=
  (measurable_roundToGrid m).comp hf

/-- Single-bucket unnormalized squared quantile calibration error
$\mathcal{S}(x \in B(f, v, G)) \cdot (q - \mathcal{S}(s \le f(x) \mid x \in B(f, v, G)))^2$. -/
noncomputable def bucketQuantileError (𝒮 : Measure (𝒳 × ℝ)) (q : ℝ) (f : 𝒳 → ℝ)
    (v : ℝ) (G : Set 𝒳) : ℝ :=
  let B := levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)
  𝒮.real B * (q - (𝒮[|B]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2

theorem bucketQuantileError_def (𝒮 : Measure (𝒳 × ℝ)) (q : ℝ) (f : 𝒳 → ℝ)
    (v : ℝ) (G : Set 𝒳) :
    bucketQuantileError 𝒮 q f v G =
      𝒮.real (levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)) *
        (q - (𝒮[|levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)]).real
          {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 := by
  rfl

theorem bucketQuantileError_nonneg (𝒮 : Measure (𝒳 × ℝ)) (q : ℝ) (f : 𝒳 → ℝ)
    (v : ℝ) (G : Set 𝒳) : 0 ≤ bucketQuantileError 𝒮 q f v G :=
  mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Groupwise quantile calibration error $Q(f, G)$ of a predictor $f$ on group $G$:
$\sum_{v \in R(f)} \mathcal{S}(f(x) = v \mid x \in G)
(q - \mathcal{S}(s \le f(x) \mid f(x) = v, x \in G))^2$. -/
noncomputable def quantileCalibError (𝒮 : Measure (𝒳 × ℝ)) (q : ℝ) (f : 𝒳 → ℝ)
    (G : Set 𝒳) : ℝ :=
  ∑' v : ℝ,
    (𝒮[|G ×ˢ (Set.univ : Set ℝ)]).real (levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)) *
      (q - (𝒮[|levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)]).real
        {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2

theorem quantileCalibError_def (𝒮 : Measure (𝒳 × ℝ)) (q : ℝ) (f : 𝒳 → ℝ) (G : Set 𝒳) :
    quantileCalibError 𝒮 q f G =
      ∑' v : ℝ,
        (𝒮[|G ×ˢ (Set.univ : Set ℝ)]).real (levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)) *
          (q - (𝒮[|levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)]).real
            {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 := by
  rfl

/-- For any finite superset `V` of `Set.range f`, `quantileCalibError` reduces to the finite sum
over `v ∈ V`. -/
theorem quantileCalibError_eq_sum_of_range_subset (𝒮 : Measure (𝒳 × ℝ)) (q : ℝ)
    (f : 𝒳 → ℝ) (G : Set 𝒳) {V : Finset ℝ} (hV : Set.range f ⊆ (V : Set ℝ)) :
    quantileCalibError 𝒮 q f G =
      ∑ v ∈ V,
        (𝒮[|G ×ˢ (Set.univ : Set ℝ)]).real (levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)) *
          (q - (𝒮[|levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)]).real
            {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 := by
  rw [quantileCalibError_def]
  refine tsum_eq_sum fun v hv ↦ ?_
  have hempty : levelGroupSet f v G = ∅ := by
    ext x
    simp only [mem_levelGroupSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hfx _
    exact hv (hV ⟨x, hfx⟩)
  simp [hempty, Measure.real]

/-- Unnormalized group calibration error
$\mathcal{S}(x \in G) \cdot Q(f, G) = \sum_{v \in V} \mathrm{bucketQuantileError}(v, G)$
whenever `Set.range f ⊆ V`. -/
theorem mul_quantileCalibError_eq_sum (𝒮 : Measure (𝒳 × ℝ)) [IsFiniteMeasure 𝒮] (q : ℝ)
    (f : 𝒳 → ℝ) {G : Set 𝒳} (hG : MeasurableSet G)
    {V : Finset ℝ} (hV : Set.range f ⊆ (V : Set ℝ)) :
    𝒮.real (G ×ˢ (Set.univ : Set ℝ)) * quantileCalibError 𝒮 q f G =
      ∑ v ∈ V, bucketQuantileError 𝒮 q f v G := by
  rw [quantileCalibError_eq_sum_of_range_subset 𝒮 q f G hV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [bucketQuantileError_def, ← mul_assoc]
  congr 1
  have hG_prod : MeasurableSet (G ×ˢ (Set.univ : Set ℝ)) := hG.prod MeasurableSet.univ
  by_cases h0 : 𝒮 (G ×ˢ (Set.univ : Set ℝ)) = 0
  · have hsub : levelGroupSet f v G ×ˢ (Set.univ : Set ℝ) ⊆ G ×ˢ (Set.univ : Set ℝ) := by
      intro ⟨x, s⟩ ⟨hx, _⟩; exact ⟨(mem_levelGroupSet_iff.mp hx).2, trivial⟩
    have hB0 : 𝒮 (levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)) = 0 := measure_mono_null hsub h0
    simp [Measure.real, h0, hB0]
  · have hmul := ProbabilityTheory.cond_mul_eq_inter hG_prod
      (levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)) 𝒮
    have hinter : (G ×ˢ (Set.univ : Set ℝ)) ∩ (levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)) =
        levelGroupSet f v G ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨x, s⟩; simp
    rw [hinter] at hmul
    simp only [Measure.real]
    rw [← ENNReal.toReal_mul, mul_comm, hmul]

/-- Predicate stating that $f$ is $\alpha$-approximately $q$-quantile multicalibrated with respect
to indexed groups $g : \iota \to \mathrm{Set}\,\mathcal{X}$: for every $i$,
$\mathcal{S}(x \in g_i) \cdot Q(f, g_i) \le \alpha$ (equivalently
$Q(f, g_i) \le \alpha / \mathcal{S}(x \in g_i)$ on every positive-measure group $g_i$). -/
def IsApproxQuantileMulticalibrated {ι : Type*} (𝒮 : Measure (𝒳 × ℝ)) (q α : ℝ)
    (g : ι → Set 𝒳) (f : 𝒳 → ℝ) : Prop :=
  ∀ i : ι, 𝒮.real (g i ×ˢ (Set.univ : Set ℝ)) * quantileCalibError 𝒮 q f (g i) ≤ α

theorem isApproxQuantileMulticalibrated_def {ι : Type*} (𝒮 : Measure (𝒳 × ℝ)) (q α : ℝ)
    (g : ι → Set 𝒳) (f : 𝒳 → ℝ) :
    IsApproxQuantileMulticalibrated 𝒮 q α g f =
      ∀ i : ι, 𝒮.real (g i ×ˢ (Set.univ : Set ℝ)) * quantileCalibError 𝒮 q f (g i) ≤ α := by
  rfl

@[simp]
theorem isApproxQuantileMulticalibrated_iff {ι : Type*} {𝒮 : Measure (𝒳 × ℝ)} {q α : ℝ}
    {g : ι → Set 𝒳} {f : 𝒳 → ℝ} :
    IsApproxQuantileMulticalibrated 𝒮 q α g f ↔
      ∀ i : ι, 𝒮.real (g i ×ˢ (Set.univ : Set ℝ)) * quantileCalibError 𝒮 q f (g i) ≤ α := by
  rfl

/-- Ratio form $Q(f, g_i) \le \alpha / \mathcal{S}(x \in g_i)$ on any positive-measure group
$g_i$. -/
theorem quantileCalibError_le_div_of_multicalibrated {ι : Type*} {𝒮 : Measure (𝒳 × ℝ)}
    {q α : ℝ} {g : ι → Set 𝒳} {f : 𝒳 → ℝ}
    (hcal : IsApproxQuantileMulticalibrated 𝒮 q α g f) (i : ι)
    (hpos : 0 < 𝒮.real (g i ×ˢ (Set.univ : Set ℝ))) :
    quantileCalibError 𝒮 q f (g i) ≤ α / 𝒮.real (g i ×ˢ (Set.univ : Set ℝ)) :=
  (le_div_iff₀' hpos).mpr (hcal i)

/-- Selected maximally miscalibrated `(threshold, group)` pair `(v_t, i_t) ∈ [1/m] × ι` in
`BatchMVP`. -/
noncomputable def mvpSelectedPair {ι : Type*} [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) (m : ℕ) (q : ℝ) (g : ι → Set 𝒳) (ft : 𝒳 → ℝ) : ℝ × ι :=
  let pairs : Finset (ℝ × ι) := unitGrid m ×ˢ Finset.univ
  have hpairs : pairs.Nonempty := (unitGrid_nonempty m).product Finset.univ_nonempty
  Classical.choose
    (pairs.exists_max_image (fun p : ℝ × ι ↦ bucketQuantileError 𝒮 q ft p.1 (g p.2)) hpairs)

theorem mvpSelectedPair_mem_unitGrid {ι : Type*} [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) (m : ℕ) (q : ℝ) (g : ι → Set 𝒳) (ft : 𝒳 → ℝ) :
    (mvpSelectedPair 𝒮 m q g ft).1 ∈ unitGrid m := by
  unfold mvpSelectedPair
  have hmem := (Classical.choose_spec
    ((unitGrid m ×ˢ (Finset.univ : Finset ι)).exists_max_image
      (fun p : ℝ × ι ↦ bucketQuantileError 𝒮 q ft p.1 (g p.2))
      ((unitGrid_nonempty m).product Finset.univ_nonempty))).1
  exact (Finset.mem_product.mp hmem).1

theorem le_bucketQuantileError_mvpSelectedPair {ι : Type*} [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) (m : ℕ) (q : ℝ) (g : ι → Set 𝒳) (ft : 𝒳 → ℝ)
    {v : ℝ} (hv : v ∈ unitGrid m) (i : ι) :
    bucketQuantileError 𝒮 q ft v (g i) ≤
      bucketQuantileError 𝒮 q ft (mvpSelectedPair 𝒮 m q g ft).1
        (g (mvpSelectedPair 𝒮 m q g ft).2) := by
  unfold mvpSelectedPair
  have hmax := (Classical.choose_spec
    ((unitGrid m ×ˢ (Finset.univ : Finset ι)).exists_max_image
      (fun p : ℝ × ι ↦ bucketQuantileError 𝒮 q ft p.1 (g p.2))
      ((unitGrid_nonempty m).product Finset.univ_nonempty))).2
  exact hmax (v, i) (Finset.mem_product.mpr ⟨hv, Finset.mem_univ i⟩)

/-- Selected grid replacement threshold $v'_t \in [1/m]$ minimizing pinball risk on the active
bucket $B(f_t, v_t, g_{i_t})$. -/
noncomputable def mvpSelectedNewVal {ι : Type*} [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) (m : ℕ) (q : ℝ) (g : ι → Set 𝒳) (ft : 𝒳 → ℝ) : ℝ :=
  let vi := mvpSelectedPair 𝒮 m q g ft
  let Bt := levelGroupSet ft vi.1 (g vi.2)
  Classical.choose
    ((unitGrid m).exists_min_image
      (fun v' : ℝ ↦ pinballRisk 𝒮 q (patchModel ft Bt (v' - vi.1))) (unitGrid_nonempty m))

theorem mvpSelectedNewVal_mem_unitGrid {ι : Type*} [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) (m : ℕ) (q : ℝ) (g : ι → Set 𝒳) (ft : 𝒳 → ℝ) :
    mvpSelectedNewVal 𝒮 m q g ft ∈ unitGrid m := by
  unfold mvpSelectedNewVal
  exact (Classical.choose_spec
    ((unitGrid m).exists_min_image
      (fun v' : ℝ ↦
        let vi := mvpSelectedPair 𝒮 m q g ft
        pinballRisk 𝒮 q (patchModel ft (levelGroupSet ft vi.1 (g vi.2)) (v' - vi.1)))
      (unitGrid_nonempty m))).1

theorem pinballRisk_mvpSelectedNewVal_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) (m : ℕ) (q : ℝ) (g : ι → Set 𝒳) (ft : 𝒳 → ℝ)
    {v' : ℝ} (hv' : v' ∈ unitGrid m) :
    let vi := mvpSelectedPair 𝒮 m q g ft
    let Bt := levelGroupSet ft vi.1 (g vi.2)
    pinballRisk 𝒮 q (patchModel ft Bt (mvpSelectedNewVal 𝒮 m q g ft - vi.1)) ≤
      pinballRisk 𝒮 q (patchModel ft Bt (v' - vi.1)) := by
  unfold mvpSelectedNewVal
  exact (Classical.choose_spec
    ((unitGrid m).exists_min_image
      (fun u : ℝ ↦
        let vi := mvpSelectedPair 𝒮 m q g ft
        pinballRisk 𝒮 q (patchModel ft (levelGroupSet ft vi.1 (g vi.2)) (u - vi.1)))
      (unitGrid_nonempty m))).2 v' hv'

/-- One round of `BatchMVP`: if $f_t$ is already $\alpha$-approximately $q$-quantile
multicalibrated with respect to $g$, returns $f_t$; otherwise patches $f_t$ on
$B(f_t, v_t, g_{i_t})$ to `mvpSelectedNewVal`. -/
noncomputable def batchMVPStep {ι : Type*} [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) (m : ℕ) (q α : ℝ) (g : ι → Set 𝒳) (ft : 𝒳 → ℝ) : 𝒳 → ℝ := by
  classical
  exact if IsApproxQuantileMulticalibrated 𝒮 q α g ft then ft
  else
    let vi := mvpSelectedPair 𝒮 m q g ft
    let Bt := levelGroupSet ft vi.1 (g vi.2)
    patchModel ft Bt (mvpSelectedNewVal 𝒮 m q g ft - vi.1)

theorem batchMVPStep_of_multicalibrated {ι : Type*} [Fintype ι] [Nonempty ι]
    {𝒮 : Measure (𝒳 × ℝ)} {m : ℕ} {q α : ℝ} {g : ι → Set 𝒳} {ft : 𝒳 → ℝ}
    (hcal : IsApproxQuantileMulticalibrated 𝒮 q α g ft) :
    batchMVPStep 𝒮 m q α g ft = ft := by
  unfold batchMVPStep
  split_ifs; rfl

theorem batchMVPStep_of_not_multicalibrated {ι : Type*} [Fintype ι] [Nonempty ι]
    {𝒮 : Measure (𝒳 × ℝ)} {m : ℕ} {q α : ℝ} {g : ι → Set 𝒳} {ft : 𝒳 → ℝ}
    (hnot : ¬ IsApproxQuantileMulticalibrated 𝒮 q α g ft) :
    batchMVPStep 𝒮 m q α g ft =
      let vi := mvpSelectedPair 𝒮 m q g ft
      patchModel ft (levelGroupSet ft vi.1 (g vi.2))
        (mvpSelectedNewVal 𝒮 m q g ft - vi.1) := by
  unfold batchMVPStep
  split_ifs; rfl

/-- Trajectory $f_t$ after $t$ rounds of `BatchMVP` starting from
$f_0 = \mathrm{mvpInitModel}(m, f)$. -/
noncomputable def batchMVPRun {ι : Type*} [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) (m : ℕ) (q α : ℝ) (g : ι → Set 𝒳) (f : 𝒳 → ℝ) : ℕ → 𝒳 → ℝ
  | 0 => mvpInitModel m f
  | t + 1 => batchMVPStep 𝒮 m q α g (batchMVPRun 𝒮 m q α g f t)

@[simp]
theorem batchMVPRun_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) (m : ℕ) (q α : ℝ) (g : ι → Set 𝒳) (f : 𝒳 → ℝ) :
    batchMVPRun 𝒮 m q α g f 0 = mvpInitModel m f := by
  rfl

@[simp]
theorem batchMVPRun_succ {ι : Type*} [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) (m : ℕ) (q α : ℝ) (g : ι → Set 𝒳) (f : 𝒳 → ℝ) (t : ℕ) :
    batchMVPRun 𝒮 m q α g f (t + 1) = batchMVPStep 𝒮 m q α g (batchMVPRun 𝒮 m q α g f t) := by
  rfl

/-- Every iterate `batchMVPRun 𝒮 m q α g f t` belongs to the dataset-independent candidate class
`mvpModelFinset m g (mvpInitModel m f) t`. -/
theorem batchMVPRun_mem_mvpModelFinset {ι : Type*} [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) (m : ℕ) (q α : ℝ) (g : ι → Set 𝒳) (f : 𝒳 → ℝ) (t : ℕ) :
    batchMVPRun 𝒮 m q α g f t ∈ mvpModelFinset m g (mvpInitModel m f) t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [batchMVPRun_succ]
      by_cases hcal : IsApproxQuantileMulticalibrated 𝒮 q α g (batchMVPRun 𝒮 m q α g f t)
      · rw [batchMVPStep_of_multicalibrated hcal]
        exact mvpModelFinset_subset_succ m g (mvpInitModel m f) t ih
      · rw [batchMVPStep_of_not_multicalibrated hcal, mem_mvpModelFinset_succ_iff]
        let vi := mvpSelectedPair 𝒮 m q g (batchMVPRun 𝒮 m q α g f t)
        exact ⟨batchMVPRun 𝒮 m q α g f t, ih, vi.1,
          mvpSelectedPair_mem_unitGrid 𝒮 m q g _, vi.2,
          mvpSelectedNewVal 𝒮 m q g (batchMVPRun 𝒮 m q α g f t),
          mvpSelectedNewVal_mem_unitGrid 𝒮 m q g _, rfl⟩

theorem measurable_of_mem_mvpModelFinset {ι : Type*} [Fintype ι]
    {m : ℕ} {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {f₀ : 𝒳 → ℝ} (hf₀ : Measurable f₀) :
    ∀ t : ℕ, ∀ h ∈ mvpModelFinset m g f₀ t, Measurable h
  | 0, h, hh => by
      rw [mvpModelFinset_zero, Finset.mem_singleton] at hh
      exact hh ▸ hf₀
  | t + 1, h, hh => by
      rw [mem_mvpModelFinset_succ_iff] at hh
      rcases hh with ⟨ft, hft, v, _, i, v', _, rfl⟩
      have hft_meas := measurable_of_mem_mvpModelFinset hg hf₀ t ft hft
      exact measurable_patchModel hft_meas (measurableSet_levelGroupSet hft_meas v (hg i))
        (v' - v)

/-- Literal nonnegative-shift / derivative-argmin `BatchMVP` step written in `main.tex` line 586
($\Delta_t \in [1/m]$ minimizing $|\Pr[s \le f_t(x) + \Delta \mid x \in B_t] - q|$), retained so
that `Errata.lean` can formally exhibit its concrete failure modes. -/
noncomputable def literalBatchMVPStep {ι : Type*} [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) (m : ℕ) (q α : ℝ) (g : ι → Set 𝒳) (ft : 𝒳 → ℝ) : 𝒳 → ℝ := by
  classical
  exact if IsApproxQuantileMulticalibrated 𝒮 q α g ft then ft
  else
    let vi := mvpSelectedPair 𝒮 m q g ft
    let Bt := levelGroupSet ft vi.1 (g vi.2)
    let deltaLit : ℝ := Classical.choose
      ((unitGrid m).exists_min_image
        (fun Δ : ℝ ↦
          |(𝒮[|Bt ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ ft p.1 + Δ} - q|)
        (unitGrid_nonempty m))
    patchModel ft Bt deltaLit

theorem literalBatchMVPStep_exists_nonneg_shift {ι : Type*} [Fintype ι] [Nonempty ι]
    {𝒮 : Measure (𝒳 × ℝ)} {m : ℕ} {q α : ℝ} {g : ι → Set 𝒳} {ft : 𝒳 → ℝ}
    (hnot : ¬ IsApproxQuantileMulticalibrated 𝒮 q α g ft) :
    let vi := mvpSelectedPair 𝒮 m q g ft
    let Bt := levelGroupSet ft vi.1 (g vi.2)
    ∃ Δ ∈ unitGrid m,
      (∀ Δ' ∈ unitGrid m,
        |(𝒮[|Bt ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ ft p.1 + Δ} - q| ≤
          |(𝒮[|Bt ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ ft p.1 + Δ'} - q|) ∧
      literalBatchMVPStep 𝒮 m q α g ft = patchModel ft Bt Δ := by
  unfold literalBatchMVPStep
  split_ifs
  let vi := mvpSelectedPair 𝒮 m q g ft
  let Bt := levelGroupSet ft vi.1 (g vi.2)
  have hspec := Classical.choose_spec
    ((unitGrid m).exists_min_image
      (fun Δ : ℝ ↦
        |(𝒮[|Bt ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ ft p.1 + Δ} - q|)
      (unitGrid_nonempty m))
  exact ⟨_, hspec.1, hspec.2, rfl⟩

end BatchMVPCalibration

/-! ### Empirical score sample and empirical measure $\tilde{\mathcal{S}}_S$ -/

section ScoreSamplePure

variable {𝒳 𝒴 : Type*}

/-- Extracts the $n$-tuple of feature-score pairs $S = (x_i, s(x_i, y_i))_{i=1}^n$ from a
labeled calibration sample $D : \mathrm{Fin}\,n \to \mathcal{X} \times \mathcal{Y}$. -/
def scoreSample {n : ℕ} (s : 𝒳 × 𝒴 → ℝ) (D : Fin n → 𝒳 × 𝒴) (k : Fin n) : 𝒳 × ℝ :=
  ((D k).1, s (D k))

@[simp]
theorem scoreSample_apply {n : ℕ} (s : 𝒳 × 𝒴 → ℝ) (D : Fin n → 𝒳 × 𝒴) (k : Fin n) :
    scoreSample s D k = ((D k).1, s (D k)) := by
  rfl

end ScoreSamplePure

section EmpiricalSample

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Empirical feature-score distribution $\tilde{\mathcal{S}}_S$ over a nonempty sample
$S : \mathrm{Fin}\,n \to \mathcal{X} \times \mathbb{R}$, built on `TauCeti`'s canonical
`empiricalMeasureOfFintype`. -/
noncomputable def empiricalScoreMeasure {n : ℕ} [NeZero n] (S : Fin n → 𝒳 × ℝ) :
    Measure (𝒳 × ℝ) :=
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  (TauCeti.Probability.empiricalMeasureOfFintype S : Measure (𝒳 × ℝ))

theorem empiricalScoreMeasure_def {n : ℕ} [NeZero n] (S : Fin n → 𝒳 × ℝ) :
    empiricalScoreMeasure S =
      (let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
       (TauCeti.Probability.empiricalMeasureOfFintype S : Measure (𝒳 × ℝ))) := by
  rfl

instance instIsProbabilityMeasureEmpiricalScoreMeasure {n : ℕ} [NeZero n]
    (S : Fin n → 𝒳 × ℝ) : IsProbabilityMeasure (empiricalScoreMeasure S) := by
  rw [empiricalScoreMeasure_def]
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  infer_instance

theorem empiricalScoreMeasure_apply_real {n : ℕ} [NeZero n] (S : Fin n → 𝒳 × ℝ)
    {E : Set (𝒳 × ℝ)} (hE : MeasurableSet E) :
    (empiricalScoreMeasure S).real E =
      ((n : ℝ))⁻¹ * ∑ k : Fin n, E.indicator (1 : 𝒳 × ℝ → ℝ) (S k) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [empiricalScoreMeasure_def, Measure.real,
    TauCeti.Probability.empiricalMeasureOfFintype_apply hE, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin, ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : S k ∈ E <;> simp [hk]
  · intro k _
    by_cases hk : S k ∈ E <;> simp [hk]

theorem pinballRisk_empiricalScoreMeasure {n : ℕ} [NeZero n] (S : Fin n → 𝒳 × ℝ)
    (q : ℝ) {f : 𝒳 → ℝ} (hf : Measurable f) :
    pinballRisk (empiricalScoreMeasure S) q f =
      ((n : ℝ))⁻¹ * ∑ k : Fin n, ProbabilityTheory.pinballLoss q (S k).2 (f (S k).1) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have hmeas : StronglyMeasurable
      (fun p : 𝒳 × ℝ ↦ ProbabilityTheory.pinballLoss q p.2 (f p.1)) :=
    ((measurable_pinballLoss_pair q).comp
      ((hf.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  rw [pinballRisk_def, empiricalScoreMeasure_def,
    TauCeti.Probability.integral_empiricalMeasureOfFintype hmeas, Fintype.card_fin, smul_eq_mul]

end EmpiricalSample

end Papers.arxiv_2209_15145
