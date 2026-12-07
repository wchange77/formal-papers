module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, "Risk-Controlled Post-Processing of
Decision Policies", arXiv:2605.06479 (v1), https://arxiv.org/abs/2605.06479. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2605_06479.Defs
public import Papers.arxiv_2605_06479.PopulationOracle
public import Papers.arxiv_2605_06479.SafePolicyCRC
public import Papers.arxiv_2605_06479.NonmonotoneRisk
public import TauCeti.Probability.Distributions.Uniform.Basic
public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Probability.ProductMeasure

import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Worked Examples and Intended-Domain Non-Vacuity Witnesses

This module formalizes the worked examples and concrete intended-domain non-vacuity witnesses for
Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, *"Risk-Controlled Post-Processing of
Decision Policies"* (`arXiv:2605.06479v1`), under standard Lean axioms:

- **Prediction-set exact-safe fallback** (Section 4.2):
  `Papers.«arxiv-2605.06479».predictionSetLoss`,
  `Papers.«arxiv-2605.06479».predictionSetFallback`,
  `Papers.«arxiv-2605.06479».isExactSafe_predictionSetFallback`,
  `Papers.«arxiv-2605.06479».predictionSet_safe_policy_crc`.
- **COVID-19 radiograph diagnosis loss matrix** (Section 5.1):
  `Papers.«arxiv-2605.06479».covidLossMatrix`,
  `Papers.«arxiv-2605.06479».covidLossMatrix_three_le_six`,
  `Papers.«arxiv-2605.06479».isExactSafe_covidTesting_iff`,
  `Papers.«arxiv-2605.06479».not_exists_isExactSafe_covid_of_le_six`.
- **Intended-domain non-vacuity witnesses**:
  `Papers.«arxiv-2605.06479».isAtomless_uniformMeasure_zero_one`,
  `Papers.«arxiv-2605.06479».nonvacuity_populationOracle`,
  `Papers.«arxiv-2605.06479».nonvacuity_nonmonotoneRisk`.
-/

@[expose] public section

namespace Papers.arxiv_2605_06479

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open TauCeti.Probability
open scoped ENNReal NNReal Topology

section PredictionSetExample

/-- Miscoverage loss $\ell(a, y) = \mathbf{1}\{y \notin a\}$ for prediction sets
$a \subseteq \mathcal{Y}$. -/
def predictionSetLoss {𝒴 : Type*} (a : Finset 𝒴) (y : 𝒴) : ℝ :=
  @ite ℝ (y ∈ a) (Classical.propDecidable _) 0 1

theorem predictionSetLoss_def {𝒴 : Type*} (a : Finset 𝒴) (y : 𝒴) :
    predictionSetLoss a y = @ite ℝ (y ∈ a) (Classical.propDecidable _) 0 1 :=
  rfl

@[simp]
theorem predictionSetLoss_of_mem {𝒴 : Type*} {a : Finset 𝒴} {y : 𝒴} (hy : y ∈ a) :
    predictionSetLoss a y = 0 := by
  rw [predictionSetLoss_def]
  split_ifs
  rfl

@[simp]
theorem predictionSetLoss_of_notMem {𝒴 : Type*} {a : Finset 𝒴} {y : 𝒴} (hy : y ∉ a) :
    predictionSetLoss a y = 1 := by
  rw [predictionSetLoss_def]
  split_ifs
  rfl

theorem predictionSetLoss_univ {𝒴 : Type*} [Fintype 𝒴] (y : 𝒴) :
    predictionSetLoss (Finset.univ : Finset 𝒴) y = 0 :=
  predictionSetLoss_of_mem (Finset.mem_univ y)

theorem predictionSetLoss_nonneg {𝒴 : Type*} (a : Finset 𝒴) (y : 𝒴) :
    0 ≤ predictionSetLoss a y := by
  rw [predictionSetLoss_def]
  split_ifs <;> norm_num

theorem predictionSetLoss_le_one {𝒴 : Type*} (a : Finset 𝒴) (y : 𝒴) :
    predictionSetLoss a y ≤ 1 := by
  rw [predictionSetLoss_def]
  split_ifs <;> norm_num

theorem measurable_predictionSetLoss {𝒴 : Type*} [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (a : Finset 𝒴) :
    Measurable (predictionSetLoss a) := by
  classical
  have hmem : MeasurableSet (a : Set 𝒴) := a.measurableSet
  have heq : predictionSetLoss a = fun y ↦ if y ∈ (a : Set 𝒴) then (0 : ℝ) else 1 := by
    ext y
    by_cases hy : y ∈ a
    · simp [hy]
    · simp [hy]
  rw [heq]
  exact Measurable.ite hmem measurable_const measurable_const

/-- Exact-safe fallback policy $\pi_{\mathrm{safe}}(x) = \mathcal{Y}$ returning the full label
space in prediction-set construction. -/
def predictionSetFallback {𝒳 𝒴 : Type*} [Fintype 𝒴] : 𝒳 → Finset 𝒴 :=
  fun _ ↦ Finset.univ

theorem predictionSetFallback_def {𝒳 𝒴 : Type*} [Fintype 𝒴] :
    (predictionSetFallback : 𝒳 → Finset 𝒴) = fun _ ↦ Finset.univ :=
  rfl

@[simp]
theorem predictionSetFallback_apply {𝒳 𝒴 : Type*} [Fintype 𝒴] (x : 𝒳) :
    predictionSetFallback x = (Finset.univ : Finset 𝒴) :=
  rfl

/-- With miscoverage cutoff $c = 1$, returning the full label set $\mathcal{Y}$ is exact-safe. -/
theorem isExactSafe_predictionSetFallback {𝒳 𝒴 : Type*} [Fintype 𝒴] :
    IsExactSafe (predictionSetFallback (𝒳 := 𝒳) (𝒴 := 𝒴)) predictionSetLoss 1 := by
  intro x y
  simp only [predictionSetFallback_apply, predictionSetLoss_of_mem (Finset.mem_univ y)]
  norm_num

/-- Instantiation of distribution-free conformal risk control (`safe_policy_crc`) on prediction-set
calibration with fallback $\pi_{\mathrm{safe}}(x) = \mathcal{Y}$. -/
theorem predictionSet_safe_policy_crc {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] [Fintype 𝒴]
    [MeasurableSpace (Finset 𝒴)] [MeasurableSingletonClass (Finset 𝒴)]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hexch : TauCeti.Probability.ExchangeableAt P (fun i ω ↦ (X i ω, Y i ω)) (n + 1))
    (π₀ : 𝒳 → Finset 𝒴) (hπ₀ : Measurable π₀)
    (ΔHat : 𝒳 → ℝ) (hΔ : Measurable ΔHat)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ∫ ω, violationLoss π₀ predictionSetFallback ΔHat predictionSetLoss 1
        (selectThreshold π₀ predictionSetFallback ΔHat predictionSetLoss 1
          (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε)
        (X n ω) (Y n ω) ∂P ≤ ε := by
  have _ : Finite (Finset 𝒴) :=
    Finite.of_injective (fun s : Finset 𝒴 ↦ (s : Set 𝒴)) Finset.coe_injective
  exact safe_policy_crc P n X hX Y hY hexch π₀ predictionSetFallback hπ₀ measurable_const
    ΔHat hΔ predictionSetLoss measurable_predictionSetLoss 1 ε hε
    isExactSafe_predictionSetFallback

end PredictionSetExample

section CovidDiagnosisExample

/-- COVID-19 radiograph diagnosis 4×4 loss matrix $\Lambda$ with actions
No Action (`0`), Antibiotics (`1`), Quarantine (`2`), and Additional Testing (`3`), and labels
Normal (`0`), Pneumonia (`1`), COVID-19 (`2`), and Lung Opacity (`3`). -/
def covidLossMatrix (a y : Fin 4) : ℝ :=
  match a.1, y.1 with
  | 0, 0 => 0
  | 0, 1 => 10
  | 0, 2 => 10
  | 0, 3 => 9
  | 1, 0 => 8
  | 1, 1 => 0
  | 1, 2 => 7
  | 1, 3 => 6
  | 2, 0 => 8
  | 2, 1 => 7
  | 2, 2 => 0
  | 2, 3 => 6
  | 3, 0 => 6
  | 3, 1 => 3
  | 3, 2 => 2
  | 3, 3 => 0
  | _, _ => 0

theorem covidLossMatrix_def (a y : Fin 4) :
    covidLossMatrix a y =
      match a.1, y.1 with
      | 0, 0 => 0
      | 0, 1 => 10
      | 0, 2 => 10
      | 0, 3 => 9
      | 1, 0 => 8
      | 1, 1 => 0
      | 1, 2 => 7
      | 1, 3 => 6
      | 2, 0 => 8
      | 2, 1 => 7
      | 2, 2 => 0
      | 2, 3 => 6
      | 3, 0 => 6
      | 3, 1 => 3
      | 3, 2 => 2
      | 3, 3 => 0
      | _, _ => 0 :=
  rfl

/-- Every label incurs loss at most $6$ under action `3` (Additional Testing). -/
theorem covidLossMatrix_three_le_six (y : Fin 4) : covidLossMatrix 3 y ≤ 6 := by
  fin_cases y <;> norm_num [covidLossMatrix]

/-- Additional Testing (`3`) is an exact-safe fallback for `covidLossMatrix` at cutoff $c$ on a
nonempty feature space iff $c > 6$. -/
theorem isExactSafe_covidTesting_iff {𝒳 : Type*} [Nonempty 𝒳] (c : ℝ) :
    IsExactSafe (fun (_ : 𝒳) ↦ (3 : Fin 4)) covidLossMatrix c ↔ 6 < c := by
  constructor
  · intro hsafe
    obtain ⟨x⟩ := ‹Nonempty 𝒳›
    have h30 := hsafe x 0
    have hval : covidLossMatrix 3 0 = 6 := by norm_num [covidLossMatrix]
    linarith
  · intro hc x y
    exact lt_of_le_of_lt (covidLossMatrix_three_le_six y) hc

/-- No exact-safe fallback policy exists for `covidLossMatrix` when $c \le 6$ and $\mathcal{X}$
is nonempty. -/
theorem not_exists_isExactSafe_covid_of_le_six {𝒳 : Type*} {c : ℝ} (hc : c ≤ 6)
    (π : 𝒳 → Fin 4) (h𝒳 : Nonempty 𝒳) :
    ¬ IsExactSafe π covidLossMatrix c := by
  intro hsafe
  obtain ⟨x⟩ := h𝒳
  have hrow : ∃ y : Fin 4, 6 ≤ covidLossMatrix (π x) y := by
    generalize ha : π x = a
    fin_cases a
    · exact ⟨1, by norm_num [covidLossMatrix]⟩
    · exact ⟨0, by norm_num [covidLossMatrix]⟩
    · exact ⟨0, by norm_num [covidLossMatrix]⟩
    · exact ⟨0, by norm_num [covidLossMatrix]⟩
  obtain ⟨y, hy⟩ := hrow
  exact (not_le.mpr (hsafe x y)) (hc.trans hy)

/-- Instantiation of distribution-free conformal risk control (`safe_policy_crc`) on COVID-19
radiograph diagnosis with Additional Testing (`3`) fallback when $c > 6$. -/
theorem covid_safe_policy_crc {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : ℕ → Ω → Fin 4) (hY : ∀ i, Measurable (Y i))
    (hexch : TauCeti.Probability.ExchangeableAt P (fun i ω ↦ (X i ω, Y i ω)) (n + 1))
    (π₀ : 𝒳 → Fin 4) (hπ₀ : Measurable π₀)
    (ΔHat : 𝒳 → ℝ) (hΔ : Measurable ΔHat)
    (c ε : ℝ) (hc : 6 < c) (hε : 0 ≤ ε) :
    ∫ ω, violationLoss π₀ (fun _ ↦ (3 : Fin 4)) ΔHat covidLossMatrix c
        (selectThreshold π₀ (fun _ ↦ (3 : Fin 4)) ΔHat covidLossMatrix c
          (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε)
        (X n ω) (Y n ω) ∂P ≤ ε :=
  safe_policy_crc P n X hX Y hY hexch π₀ (fun _ ↦ (3 : Fin 4)) hπ₀ measurable_const
    ΔHat hΔ covidLossMatrix (fun _ ↦ Measurable.of_discrete) c ε hε
    (fun _ y ↦ lt_of_le_of_lt (covidLossMatrix_three_le_six y) hc)

end CovidDiagnosisExample

section NonVacuityWitnesses

/-- The uniform measure on an open-closed interval $(a, b]$ with $a < b$ is atomless. -/
theorem isAtomless_uniformMeasure {a b : ℝ} (hab : a < b) :
    IsAtomless (TauCeti.Probability.uniformMeasure a b) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  have hne : (ENNReal.ofReal (b - a))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hatom : IsAtomless (volume.restrict (Set.Ioc a b)) :=
    IsAtomless.restrict measurableSet_Ioc
  exact @IsAtomless.smul _ _ _ hatom _ hne

/-- The standard uniform probability measure on $(0, 1]$ is atomless. -/
theorem isAtomless_uniformMeasure_zero_one :
    IsAtomless (TauCeti.Probability.uniformMeasure 0 1) :=
  isAtomless_uniformMeasure zero_lt_one

private theorem uniformMeasure_zero_one_real_Iic {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic r) = r := by
  have hinter : Set.Iic r ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 r := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨hx, h0, _⟩ ↦ ⟨h0, hx⟩, fun ⟨h0, hx⟩ ↦ ⟨hx, h0, hx.trans hr1⟩⟩
  rw [Measure.real_def, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
  norm_num [hr0]

/-- Concrete intended-domain non-vacuity witness for the population oracle theorem
(`posBudget_optimal` / `populationOracle_solution`): with $X \sim \mathrm{Unif}(0, 1)$,
deterministic $Y = \mathrm{true}$, non-constant baseline policy
$\pi_0(x) = \mathbf{1}\{x \ge 3/4\}$, and binary loss $\ell(0, \mathrm{true}) = 1$,
$\ell(1, \mathrm{true}) = 0$, all hypotheses hold jointly with
$G_* = 0 < \varepsilon = 1/2 < G_0 = 3/4$. -/
theorem nonvacuity_populationOracle :
    let P : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let X : ℝ → ℝ := id
    let Y : ℝ → Bool := fun _ ↦ true
    let ℓ : Fin 2 → Bool → ℝ := fun a y ↦ if a = 0 ∧ y = true then 1 else 0
    let c : ℝ := 1
    let ε : ℝ := 1 / 2
    let π₀ : ℝ → Fin 2 := fun x ↦ if x < 3 / 4 then 0 else 1
    let Gstar := ∫ x, minCondRisk P X Y ℓ c x ∂(P.map X)
    let G0 := ∫ x, baselineRisk P X Y ℓ c π₀ x ∂(P.map X)
    let B := ε - Gstar
    let Δ := oracleScore P X Y ℓ c π₀
    let τ := oracleThreshold P X Δ B
    let s := (B - ∫ ω, (if Δ (X ω) < τ then Δ (X ω) else 0) ∂P) / τ
    π₀ 0 ≠ π₀ 1 ∧
      IsAtomless (P.map X) ∧
      Gstar = 0 ∧
      G0 = 3 / 4 ∧
      Gstar < ε ∧
      ε < G0 ∧
      τ ∈ Set.Ioc (0 : ℝ) 1 ∧
      s ∈ Set.Icc (0 : ℝ) (P.real {ω | Δ (X ω) = τ}) ∧
      ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ {x | Δ x = τ} ∧ (P.map X).real E = s ∧
        let πStar := twoActionPolicy P X Y ℓ c π₀ ({x | Δ x < τ} ∪ E)
        IsFeasiblePolicy P X Y ℓ c ε πStar ∧ violationRisk P X Y ℓ c πStar = ε ∧
          agreementProb P X π₀ πStar = P.real {ω | Δ (X ω) < τ} + s ∧
          (∀ π, IsFeasiblePolicy P X Y ℓ c ε π →
            agreementProb P X π₀ π ≤ agreementProb P X π₀ πStar) ∧
          populationOptimalValue P X Y ℓ c ε π₀ = agreementProb P X π₀ πStar := by
  intro P X Y ℓ c ε π₀ Gstar G0 B Δ τ s
  have hX : Measurable X := measurable_id
  have hY : Measurable Y := measurable_const
  have hℓ : ∀ a : Fin 2, Measurable (ℓ a) := fun _ ↦ Measurable.of_discrete
  have hπ₀ : Measurable π₀ := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hπ₀_ne : π₀ 0 ≠ π₀ 1 := by
    have h0 : π₀ 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h
    have h1 : π₀ 1 = 1 := ite_eq_right_iff.mpr fun h ↦ by norm_num at h
    rw [h0, h1]
    decide
  have hatom : IsAtomless (P.map X) := by
    simpa [X, Measure.map_id] using isAtomless_uniformMeasure_zero_one
  have hmin_zero : ∀ x : ℝ, minCondRisk P X Y ℓ c x = 0 := fun x ↦ by
    refine le_antisymm ?_ (minCondRisk_nonneg P X Y ℓ c x)
    refine (minCondRisk_le P X Y ℓ c 1 x).trans_eq ?_
    rw [condViolationRisk_def]
    have hset : {y : Bool | c ≤ ℓ 1 y} = ∅ := by
      ext y
      simp [ℓ, c]
    rw [hset, measureReal_empty]
  have hGstar_eq : Gstar = 0 := by
    change ∫ x, minCondRisk P X Y ℓ c x ∂(P.map X) = 0
    simp [hmin_zero]
  have hG0_eq : G0 = 3 / 4 := by
    change ∫ x, baselineRisk P X Y ℓ c π₀ x ∂(P.map X) = 3 / 4
    have hvr := violationRisk_eq_integral P hX hY ℓ hℓ c hπ₀
    have hbase : (∫ x, condViolationRisk P X Y ℓ c (π₀ x) x ∂(P.map X)) =
        ∫ x, baselineRisk P X Y ℓ c π₀ x ∂(P.map X) := rfl
    rw [hbase] at hvr
    rw [← hvr, violationRisk_def]
    have hset : {ω : ℝ | c ≤ ℓ (π₀ (X ω)) (Y ω)} = Set.Iio (3 / 4) := by
      ext ω
      dsimp only [Set.mem_ofPred_eq, Set.mem_Iio, X, Y, ℓ, c, π₀]
      by_cases hω : ω < 3 / 4
      · simp [hω]
      · simp [hω]
    rw [hset, Measure.real_def, TauCeti.Probability.uniformMeasure_Iio zero_lt_one (by norm_num)]
    norm_num
  have hGstar_lt : Gstar < ε := by rw [hGstar_eq]; norm_num [ε]
  have hε_lt : ε < G0 := by rw [hG0_eq]; norm_num [ε]
  have hsol := posBudget_optimal P hX hY ℓ hℓ c ε hπ₀ hatom hGstar_lt hε_lt
  exact ⟨hπ₀_ne, hatom, hGstar_eq, hG0_eq, hGstar_lt, hε_lt, hsol⟩

private theorem condExp_comp_snd_of_indep {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hindep : IndepFun X Y P) {Δ : ℝ → ℝ} (hΔ : Measurable Δ)
    {w : ℝ → ℝ} (hw : Measurable w) :
    P[fun ω ↦ w (Y ω) | MeasurableSpace.comap (fun ω ↦ Δ (X ω)) Real.measurableSpace] =ᵐ[P]
      fun _ ↦ ∫ ω, w (Y ω) ∂P := by
  have hle1 : MeasurableSpace.comap Y Real.measurableSpace ≤ ‹MeasurableSpace Ω› := hY.comap_le
  have hle2 : MeasurableSpace.comap (fun ω ↦ Δ (X ω)) Real.measurableSpace ≤ ‹MeasurableSpace Ω› :=
    (hΔ.comp hX).comap_le
  have hsm : StronglyMeasurable[MeasurableSpace.comap Y Real.measurableSpace] (fun ω ↦ w (Y ω)) :=
    hw.stronglyMeasurable.comp_measurable (comap_measurable Y)
  have hind : Indep (MeasurableSpace.comap Y Real.measurableSpace)
      (MeasurableSpace.comap (fun ω ↦ Δ (X ω)) Real.measurableSpace) P :=
    (IndepFun_iff_Indep Y (fun ω ↦ Δ (X ω)) P).mp (hindep.comp hΔ measurable_id).symm
  exact condExp_indep_eq hle1 hle2 hsm hind

/-- Concrete intended-domain non-vacuity witness for the non-monotone rank-instability and
risk-control bounds (`expected_rankInstability_le` and `expected_violationLoss_le`): i.i.d. uniform
features and labels on $[0, 1]^2$, non-exact-safe fallback with $p_s = 1/4 > 0$,
$1/4 < \varepsilon = 1/2 < 3/4 = p_0$, and constant positive conditional drift $\mu_W \equiv 1/2$.
-/
theorem nonvacuity_nonmonotoneRisk :
    let μ₀ : Measure (ℝ × ℝ) :=
      (TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)
    let P : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ₀
    let X : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).1
    let Y : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).2
    let π₀ : ℝ → Fin 2 := fun _ ↦ 0
    let πHat : ℝ → Fin 2 := fun _ ↦ 1
    let ΔHat : ℝ → ℝ := fun x ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
    let ℓ : Fin 2 → ℝ → ℝ := fun a y ↦
      if a = 0 then (if y ≤ 3 / 4 then 1 else 0) else (if y ≤ 1 / 4 then 1 else 0)
    let c : ℝ := 1
    let ε : ℝ := 1 / 2
    let μW : ℝ → ℝ := fun _ ↦ 1 / 2
    let c_W : ℝ := 1 / 2
    let β : ℝ := 0
    IsProbabilityMeasure P ∧
      IsAtomless (P.map (fun ω ↦ ΔHat (X 0 ω))) ∧
      P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)} = 1 / 4 ∧
      P.real {ω | c ≤ ℓ (π₀ (X 0 ω)) (Y 0 ω)} = 3 / 4 ∧
      (0 : ℝ) < P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)} ∧
      P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)} < ε ∧
      ε < P.real {ω | c ≤ ℓ (π₀ (X 0 ω)) (Y 0 ω)} ∧
      (P[fun ω ↦ driftVar π₀ πHat ℓ c (X 0 ω) (Y 0 ω) |
          MeasurableSpace.comap (fun ω ↦ ΔHat (X 0 ω)) inferInstance] =ᵐ[P]
        fun ω ↦ μW (ΔHat (X 0 ω))) ∧
      (∀ᵐ z ∂(P.map (fun ω ↦ ΔHat (X 0 ω))),
        z ∈ Set.Ioc (0 : ℝ) 1 → c_W * z ^ β ≤ μW z) ∧
      (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, ∫ ω, (rankInstability π₀ πHat ΔHat ℓ c
          (fun k : Fin (n + 1) ↦ X k.val ω) (fun k : Fin (n + 1) ↦ Y k.val ω) ε : ℝ) ∂P ≤
          C₁ * Real.log (n + 1 : ℝ) + C₂) ∧
      (∃ C₃ : ℝ, 0 < C₃ ∧ ∀ᶠ n : ℕ in Filter.atTop,
        ∫ ω, violationLoss π₀ πHat ΔHat ℓ c (selectThreshold π₀ πHat ΔHat ℓ c
          (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε) (X n ω) (Y n ω) ∂P ≤
          ε + C₃ * Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) := by
  intro μ₀ P X Y π₀ πHat ΔHat ℓ c ε μW c_W β
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hY : ∀ i, Measurable (Y i) := fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hπ₀ : Measurable π₀ := measurable_const
  have hπHat : Measurable πHat := measurable_const
  have hΔ : Measurable ΔHat := by
    have heq : ΔHat = fun x : ℝ ↦ max 0 (min 1 x) := by
      ext x
      exact Set.coe_projIcc 0 1 zero_le_one x
    rw [heq]
    exact measurable_const.max (measurable_const.min measurable_id)
  have hΔ01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x).2
  have hℓ : ∀ a : Fin 2, Measurable (ℓ a) := fun a ↦ by
    by_cases ha : a = 0
    · simp only [ℓ, ha, ↓reduceIte]
      exact Measurable.ite measurableSet_Iic measurable_const measurable_const
    · simp only [ℓ, ha, ↓reduceIte]
      exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hP_prob : IsProbabilityMeasure P := ⟨by
    have hmap : P.map (fun ω : ℕ → ℝ × ℝ ↦ ω 0) = μ₀ :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) 0
    rw [← Set.preimage_univ (f := fun ω : ℕ → ℝ × ℝ ↦ ω 0),
      ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ, hmap, measure_univ]⟩
  have hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)) :=
    fun i ↦ by
      have heq : ∀ j, (fun ω : ℕ → ℝ × ℝ ↦ (X j ω, Y j ω)) = fun ω ↦ ω j := fun j ↦ rfl
      rw [heq i, heq 0, Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) i,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) 0]
  have hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)
  have hmap_X0 : P.map (X 0) = TauCeti.Probability.uniformMeasure 0 1 := by
    rw [show X 0 = Prod.fst ∘ (fun ω : ℕ → ℝ × ℝ ↦ ω 0) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply 0),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) 0,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_Y0 : P.map (Y 0) = TauCeti.Probability.uniformMeasure 0 1 := by
    rw [show Y 0 = Prod.snd ∘ (fun ω : ℕ → ℝ × ℝ ↦ ω 0) from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply 0),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) 0,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hmap_ΔX0 : P.map (fun ω ↦ ΔHat (X 0 ω)) = TauCeti.Probability.uniformMeasure 0 1 := by
    rw [show (fun ω ↦ ΔHat (X 0 ω)) = ΔHat ∘ X 0 from rfl,
      ← Measure.map_map hΔ (hX 0), hmap_X0]
    have hae_id : ΔHat =ᵐ[TauCeti.Probability.uniformMeasure 0 1] id := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
      dsimp only [ΔHat, id_eq]
      rw [Set.coe_projIcc, min_eq_right hx.2, max_eq_right hx.1.le]
    rw [Measure.map_congr hae_id, Measure.map_id]
  have hatomless : IsAtomless (P.map (fun ω ↦ ΔHat (X 0 ω))) := by
    rw [hmap_ΔX0]
    exact isAtomless_uniformMeasure_zero_one
  have hps_eq : P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)} = 1 / 4 := by
    have hset : {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)} = Y 0 ⁻¹' Set.Iic (1 / 4) := by
      ext ω
      dsimp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, πHat, ℓ, c]
      have h10 : ((1 : Fin 2) ≠ 0) := by decide
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10]
      by_cases hy : Y 0 ω ≤ 1 / 4
      · simp only [hy, ↓reduceIte]; exact ⟨fun _ ↦ hy, fun _ ↦ le_rfl⟩
      · simp only [hy, ↓reduceIte]; exact ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd h hy⟩
    rw [hset, Measure.real_def, ← Measure.map_apply (hY 0) measurableSet_Iic, hmap_Y0,
      ← Measure.real_def, uniformMeasure_zero_one_real_Iic (by norm_num) (by norm_num)]
  have hp0_eq : P.real {ω | c ≤ ℓ (π₀ (X 0 ω)) (Y 0 ω)} = 3 / 4 := by
    have hset : {ω | c ≤ ℓ (π₀ (X 0 ω)) (Y 0 ω)} = Y 0 ⁻¹' Set.Iic (3 / 4) := by
      ext ω
      dsimp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, π₀, ℓ, c]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      by_cases hy : Y 0 ω ≤ 3 / 4
      · simp only [hy, ↓reduceIte]; exact ⟨fun _ ↦ hy, fun _ ↦ le_rfl⟩
      · simp only [hy, ↓reduceIte]; exact ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd h hy⟩
    rw [hset, Measure.real_def, ← Measure.map_apply (hY 0) measurableSet_Iic, hmap_Y0,
      ← Measure.real_def, uniformMeasure_zero_one_real_Iic (by norm_num) (by norm_num)]
  have hps_pos : 0 < P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)} := by rw [hps_eq]; norm_num
  have hps_lt : P.real {ω | c ≤ ℓ (πHat (X 0 ω)) (Y 0 ω)} < ε := by rw [hps_eq]; norm_num [ε]
  have hp0_lt : ε < P.real {ω | c ≤ ℓ (π₀ (X 0 ω)) (Y 0 ω)} := by rw [hp0_eq]; norm_num [ε]
  have hce : P[fun ω ↦ driftVar π₀ πHat ℓ c (X 0 ω) (Y 0 ω) |
      MeasurableSpace.comap (fun ω ↦ ΔHat (X 0 ω)) inferInstance] =ᵐ[P]
        fun ω ↦ μW (ΔHat (X 0 ω)) := by
    let w : ℝ → ℝ := fun y ↦
      (if c ≤ ℓ 0 y then (1 : ℝ) else 0) - (if c ≤ ℓ 1 y then 1 else 0)
    have hw_meas : Measurable w :=
      (Measurable.ite (measurableSet_le measurable_const (hℓ 0))
        measurable_const measurable_const).sub
        (Measurable.ite (measurableSet_le measurable_const (hℓ 1))
          measurable_const measurable_const)
    have hdrift_eq : (fun ω ↦ driftVar π₀ πHat ℓ c (X 0 ω) (Y 0 ω)) = fun ω ↦ w (Y 0 ω) := by
      ext ω
      simp [w, driftVar_def, baselineViolInd_def, fallbackViolInd_def, π₀, πHat]
    have hindep_XY : IndepFun (X 0) (Y 0) P :=
      (indepFun_iff_map_prod_eq_prod_map_map (hX 0).aemeasurable (hY 0).aemeasurable).mpr <| by
        rw [hmap_X0, hmap_Y0]
        change P.map (fun ω ↦ ω 0) = μ₀
        exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) 0
    have hcond := condExp_comp_snd_of_indep P (hX 0) (hY 0) hindep_XY hΔ hw_meas
    have hmean_eq : P[fun ω ↦ w (Y 0 ω)] = 1 / 2 := by
      have hint1 : Integrable (fun ω ↦ if c ≤ ℓ 0 (Y 0 ω) then (1 : ℝ) else 0) P :=
        Integrable.of_bound
          (Measurable.ite (measurableSet_le measurable_const ((hℓ 0).comp (hY 0)))
            measurable_const measurable_const).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)
      have hint2 : Integrable (fun ω ↦ if c ≤ ℓ 1 (Y 0 ω) then (1 : ℝ) else 0) P :=
        Integrable.of_bound
          (Measurable.ite (measurableSet_le measurable_const ((hℓ 1).comp (hY 0)))
            measurable_const measurable_const).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)
      have hm0 : MeasurableSet {ω | c ≤ ℓ 0 (Y 0 ω)} :=
        measurableSet_le measurable_const ((hℓ 0).comp (hY 0))
      have hm1 : MeasurableSet {ω | c ≤ ℓ 1 (Y 0 ω)} :=
        measurableSet_le measurable_const ((hℓ 1).comp (hY 0))
      have hI1 : (∫ ω, (if c ≤ ℓ 0 (Y 0 ω) then (1 : ℝ) else 0) ∂P) = 3 / 4 := by
        have hfn : (fun ω ↦ if c ≤ ℓ 0 (Y 0 ω) then (1 : ℝ) else 0) =
            {ω | c ≤ ℓ 0 (Y 0 ω)}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; simp [Set.indicator]
        rw [hfn, integral_indicator hm0, setIntegral_const, smul_eq_mul, mul_one]
        simpa [π₀] using hp0_eq
      have hI2 : (∫ ω, (if c ≤ ℓ 1 (Y 0 ω) then (1 : ℝ) else 0) ∂P) = 1 / 4 := by
        have hfn : (fun ω ↦ if c ≤ ℓ 1 (Y 0 ω) then (1 : ℝ) else 0) =
            {ω | c ≤ ℓ 1 (Y 0 ω)}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; simp [Set.indicator]
        rw [hfn, integral_indicator hm1, setIntegral_const, smul_eq_mul, mul_one]
        simpa [πHat] using hps_eq
      rw [integral_sub hint1 hint2, hI1, hI2]
      norm_num
    rw [hdrift_eq]
    filter_upwards [hcond] with ω hω
    simpa [μW, hmean_eq] using hω
  have hdrift_bound : ∀ᵐ z ∂(P.map (fun ω ↦ ΔHat (X 0 ω))),
      z ∈ Set.Ioc (0 : ℝ) 1 → c_W * z ^ β ≤ μW z :=
    Eventually.of_forall fun z _ ↦ by
      simp [c_W, β, μW]
  have hμW : AEMeasurable μW (P.map (fun ω ↦ ΔHat (X 0 ω))) := aemeasurable_const
  have hEK := expected_rankInstability_le P X hX Y hY hindep hident π₀ πHat hπ₀ hπHat ΔHat hΔ
    hΔ01 ℓ hℓ c ε hatomless hps_lt hp0_lt μW hμW hce c_W β (by norm_num [c_W]) le_rfl hdrift_bound
  have hCor := expected_violationLoss_le P X hX Y hY hindep hident π₀ πHat hπ₀ hπHat ΔHat hΔ
    hΔ01 ℓ hℓ c ε hatomless hps_lt hp0_lt μW hμW hce c_W β (by norm_num [c_W]) le_rfl hdrift_bound
  exact ⟨hP_prob, hatomless, hps_eq, hp0_eq, hps_pos, hps_lt, hp0_lt, hce, hdrift_bound, hEK, hCor⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2605_06479
