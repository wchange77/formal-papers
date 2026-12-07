module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurui Zheng, Ying Jin, "Prediction Sets for
   Counterfactual Decisions: Coverage, Optimality, and Conformal Prediction", arXiv:2607.02206
   (v1), https://arxiv.org/abs/2607.02206. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02206.UpperQuantile
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Lagrangian Dual Function, Compactness, One-Sided Derivatives, and Measurability

This module formalizes the pointwise Lagrangian maximization, Topkis monotonicity, compactness of
maximizer sets, one-sided derivatives, right-continuity, and measurability in Section 3.2 and
Appendix B.5 of Zheng and Jin (2026), *"Prediction Sets for Counterfactual Decisions: Coverage,
Optimality, and Conformal Prediction"* (`arXiv:2607.02206v1`):

* Pointwise dual integrand `mBeta`, maximizer set `maximizerSet`, and endpoint selectors `tLow`,
  `tHigh` (`03_optimality.tex:136-138`, `06_appendix.tex:159-162, 531-539`), with $1$-Lipschitz
  continuity (`mBeta_lipschitz`) and convexity (`mBeta_convexOn`).
* Closedness, compactness, and nonemptiness of `maximizerSet` (`isClosed_maximizerSet`,
  `isCompact_maximizerSet`, `nonempty_maximizerSet`) via left-continuity and antitonicity of
  `theta`.
* Topkis monotonicity (`le_of_mem_maximizerSet_lt`, `tHigh_le_tLow_of_lt`, `tLow_monotone`,
  `tHigh_monotone`), right/left derivatives (`tendsto_rightQuot_mBeta_nhdsGT`,
  `hasDerivWithinAt_Ioi_mBeta`, `tendsto_leftQuot_mBeta_nhdsGT`,
  `hasDerivWithinAt_Iio_mBeta`), and right-continuity (`continuousWithinAt_Ioi_tHigh`,
  `continuousWithinAt_Ioi_theta_tHigh`).
* Rational supremum representation (`mBeta_eq_iSup_rat`), Borel measurability (`measurable_mBeta`,
  `measurable_tLow`, `measurable_tHigh`), `unitInterval` variants (`tLowUI`, `tHighUI`), and
  integrability (`integrable_mBeta`, `integrable_tLow`, `integrable_tHigh`).

## Source correspondence

* `03_optimality.tex:135-138` & `06_appendix.tex:158-163, 529-716`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02206

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

section LagrangianPointwise

variable {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Pointwise Lagrangian supremum $m_\beta(x) := \sup_{s \in [0, 1]} \{\theta(x, s) + \beta s\}$
(`06_appendix.tex:531`). -/
@[nolint defsWithUnderscore]
noncomputable def mBeta (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (β : ℝ) (x : 𝒳) : ℝ :=
  sSup ((fun s : ℝ ↦ theta κ u u_max x s + β * s) '' Set.Icc (0 : ℝ) 1)

/-- Definitional equality for `Papers.arxiv_2607_02206.mBeta`. -/
theorem mBeta_def (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (β : ℝ) (x : 𝒳) :
    mBeta κ u u_max β x =
      sSup ((fun s : ℝ ↦ theta κ u u_max x s + β * s) '' Set.Icc (0 : ℝ) 1) := by
  rfl

/-- Pointwise maximizer set
$S(x, \beta) := \{s \in [0, 1] \mid \theta(x, s) + \beta s = m_\beta(x)\}$
(`06_appendix.tex:160, 535`). -/
@[nolint defsWithUnderscore]
def maximizerSet (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (β : ℝ) : Set ℝ :=
  {s ∈ Set.Icc (0 : ℝ) 1 | theta κ u u_max x s + β * s = mBeta κ u u_max β x}

/-- Definitional equality for `Papers.arxiv_2607_02206.maximizerSet`. -/
theorem maximizerSet_def (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (β : ℝ) :
    maximizerSet κ u u_max x β =
      {s ∈ Set.Icc (0 : ℝ) 1 | theta κ u u_max x s + β * s = mBeta κ u u_max β x} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2607_02206.maximizerSet`. -/
@[simp, grind =]
theorem mem_maximizerSet_iff (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (β s : ℝ) :
    s ∈ maximizerSet κ u u_max x β ↔
      s ∈ Set.Icc (0 : ℝ) 1 ∧ theta κ u u_max x s + β * s = mBeta κ u u_max β x := by
  rfl

/-- Lower endpoint $t_{\mathrm{low}}(x, \beta) := \inf S(x, \beta)$
(`06_appendix.tex:162, 539`). -/
@[nolint defsWithUnderscore]
noncomputable def tLow (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (β : ℝ) : ℝ := sInf (maximizerSet κ u u_max x β)

/-- Definitional equality for `Papers.arxiv_2607_02206.tLow`. -/
theorem tLow_def (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (x : 𝒳) (β : ℝ) :
    tLow κ u u_max x β = sInf (maximizerSet κ u u_max x β) := by
  rfl

/-- Upper endpoint $t_{\mathrm{high}}(x, \beta) := \sup S(x, \beta)$
(`06_appendix.tex:162, 539`). -/
@[nolint defsWithUnderscore]
noncomputable def tHigh (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (β : ℝ) : ℝ := sSup (maximizerSet κ u u_max x β)

/-- Definitional equality for `Papers.arxiv_2607_02206.tHigh`. -/
theorem tHigh_def (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (x : 𝒳) (β : ℝ) :
    tHigh κ u u_max x β = sSup (maximizerSet κ u u_max x β) := by
  rfl

private lemma theta_add_le_u_max_add_max (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y)
    (hmax : ∀ a y, u a y ≤ u_max) {x : 𝒳} [IsProbabilityMeasure (κ x)]
    (β : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    theta κ u u_max x s + β * s ≤ u_max + max β 0 :=
  add_le_add (theta_le_u_max κ hu hmin hmax hs)
    (calc β * s ≤ max β 0 * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1
      _ ≤ max β 0 * 1 := mul_le_mul_of_nonneg_left hs.2 (le_max_right _ _)
      _ = max β 0 := mul_one _)

/-- Boundedness above of the Lagrangian objective image over `s ∈ [0, 1]`. -/
theorem mBeta_bddAbove (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    (β : ℝ) (x : 𝒳) [IsProbabilityMeasure (κ x)] :
    BddAbove ((fun s : ℝ ↦ theta κ u u_max x s + β * s) '' Set.Icc (0 : ℝ) 1) :=
  ⟨u_max + max β 0, by
    rintro _ ⟨s, hs, rfl⟩; exact theta_add_le_u_max_add_max κ hu hmin hmax β hs⟩

/-- Any `s ∈ [0, 1]` satisfies `theta κ u u_max x s + β * s ≤ mBeta κ u u_max β x`. -/
theorem theta_add_le_mBeta (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {β s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    theta κ u u_max x s + β * s ≤ mBeta κ u u_max β x := by
  rw [mBeta_def]; exact le_csSup (mBeta_bddAbove κ hu hmin hmax β x) ⟨s, hs, rfl⟩

/-- Lower bound `u_max ≤ mBeta κ u u_max β x` (evaluating at `s = 0`). -/
theorem u_max_le_mBeta (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    u_max ≤ mBeta κ u u_max β x := by
  simpa using theta_add_le_mBeta κ hu hmin hmax (x := x) (β := β) ⟨le_rfl, zero_le_one⟩

/-- Lower bound `u_min + β ≤ mBeta κ u u_max β x`
(evaluating at `s = 1`, `06_appendix.tex:577`). -/
theorem u_min_add_le_mBeta (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    u_min + β ≤ mBeta κ u u_max β x := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  linarith [u_min_le_theta κ (x := x) hu hmin hmax h1,
    theta_add_le_mBeta κ hu hmin hmax (x := x) (β := β) h1]

/-- General upper bound `mBeta κ u u_max β x ≤ u_max + max β 0` for all `β : ℝ`. -/
theorem mBeta_le_u_max_add_max (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    mBeta κ u u_max β x ≤ u_max + max β 0 := by
  rw [mBeta_def]
  refine csSup_le ⟨theta κ u u_max x 0 + β * 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩; exact theta_add_le_u_max_add_max κ hu hmin hmax β hs

/-- Upper bound `mBeta κ u u_max β x ≤ u_max + β` for `0 ≤ β`. -/
theorem mBeta_le_u_max_add (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (hβ : 0 ≤ β) :
    mBeta κ u u_max β x ≤ u_max + β := by
  have h := mBeta_le_u_max_add_max κ hu hmin hmax (x := x) (β := β)
  rwa [max_eq_left hβ] at h

/-- At `β = 0`, `mBeta κ u u_max 0 x = u_max`. -/
theorem mBeta_zero (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    mBeta κ u u_max 0 x = u_max :=
  le_antisymm (by simpa using mBeta_le_u_max_add κ hu hmin hmax (x := x) le_rfl)
    (u_max_le_mBeta κ hu hmin hmax)

end LagrangianPointwise

section CompactnessAndConvexity

variable {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

private lemma mBeta_le_mBeta_add_abs (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} {x : 𝒳} (b₁ b₂ : ℝ) [IsProbabilityMeasure (κ x)]
    (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    mBeta κ u u_max b₁ x ≤ mBeta κ u u_max b₂ x + |b₁ - b₂| := by
  rw [mBeta_def]
  refine csSup_le ⟨theta κ u u_max x 0 + b₁ * 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  have h1 := theta_add_le_mBeta κ hu hmin hmax (x := x) (β := b₂) hs
  have h2 : (b₁ - b₂) * s ≤ |b₁ - b₂| :=
    calc (b₁ - b₂) * s ≤ |b₁ - b₂| * s := mul_le_mul_of_nonneg_right (le_abs_self _) hs.1
      _ ≤ |b₁ - b₂| * 1 := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)
      _ = |b₁ - b₂| := mul_one _
  linarith

/-- Pointwise $1$-Lipschitz continuity of `β ↦ mBeta κ u u_max β x` (`06_appendix.tex:605`). -/
theorem mBeta_lipschitz (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β β' : ℝ) :
    |mBeta κ u u_max β' x - mBeta κ u u_max β x| ≤ |β' - β| := by
  have h1 := mBeta_le_mBeta_add_abs κ β' β hu hmin hmax (x := x)
  have h2 := mBeta_le_mBeta_add_abs κ β β' hu hmin hmax (x := x)
  rw [abs_sub_comm β β'] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Continuity of `β ↦ mBeta κ u u_max β x`. -/
theorem continuous_mBeta (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    Continuous fun β ↦ mBeta κ u u_max β x :=
  LipschitzWith.continuous (K := 1) <| lipschitzWith_iff_dist_le_mul.mpr fun β' β ↦ by
    simpa [Real.dist_eq] using mBeta_lipschitz κ hu hmin hmax β β'

/-- Convexity of `β ↦ mBeta κ u u_max β x` on `ℝ` (`06_appendix.tex:569-573`). -/
theorem mBeta_convexOn (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    ConvexOn ℝ Set.univ (fun β ↦ mBeta κ u u_max β x) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [mBeta_def]
  refine csSup_le ⟨theta κ u u_max x 0 + (a • β₁ + b • β₂) * 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  dsimp only
  have h1 := theta_add_le_mBeta κ hu hmin hmax (x := x) (β := β₁) hs
  have h2 := theta_add_le_mBeta κ hu hmin hmax (x := x) (β := β₂) hs
  have hcomb : theta κ u u_max x s + (a • β₁ + b • β₂) * s =
      a * (theta κ u u_max x s + β₁ * s) + b * (theta κ u u_max x s + β₂ * s) := by
    simp only [smul_eq_mul]; linear_combination (theta κ u u_max x s) * hab.symm
  rw [hcomb, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

private lemma upperSemicontinuous_limit_bound {ι : Type*} {l : Filter ι} [NeBot l]
    (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} {x : 𝒳} (β : ℝ)
    [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {s c : ι → ℝ} {s₀ c₀ : ℝ}
    (hs_mem : ∀ᶠ i in l, s i ∈ Set.Icc (0 : ℝ) 1) (hs_lim : Tendsto s l (𝓝 s₀))
    (hc_lim : Tendsto c l (𝓝 c₀))
    (hle : ∀ᶠ i in l, c i ≤ theta κ u u_max x (s i) + β * s i) :
    s₀ ∈ Set.Icc (0 : ℝ) 1 ∧ c₀ ≤ theta κ u u_max x s₀ + β * s₀ := by
  have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hs_lim hs_mem
  refine ⟨hs₀, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set δ : ℝ := (c₀ - (theta κ u u_max x s₀ + β * s₀)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hc_ev : ∀ᶠ i in l, c₀ - δ / 2 < c i := hc_lim.eventually (Ioi_mem_nhds (by linarith))
  by_cases hfreq : ∃ᶠ i in l, s₀ ≤ s i
  · have hβs_ev : ∀ᶠ i in l, β * s i < β * s₀ + δ / 2 :=
      ((tendsto_const_nhds (x := β)).mul hs_lim).eventually (Iio_mem_nhds (by linarith))
    obtain ⟨i, hi_le, hi_mem, hi_c, hi_β, hi_ineq⟩ :=
      (hfreq.and_eventually (hs_mem.and (hc_ev.and (hβs_ev.and hle)))).exists
    have hθ_le := theta_antitoneOn κ x hu hmin hmax hs₀ hi_mem hi_le
    dsimp [δ] at hδ hi_c hi_β; linarith
  · rw [Filter.not_frequently] at hfreq
    have hs_lt : ∀ᶠ i in l, s i < s₀ := hfreq.mono fun _ hi ↦ lt_of_not_ge hi
    obtain ⟨i₀, hi₀_mem, hi₀_lt⟩ := (hs_mem.and hs_lt).exists
    have hcont : ContinuousWithinAt (fun r ↦ theta κ u u_max x r + β * r) (Set.Iio s₀) s₀ :=
      (continuousWithinAt_Iio_theta κ x hu hmin hmax
        ⟨lt_of_le_of_lt hi₀_mem.1 hi₀_lt, hs₀.2⟩).add
        ((continuous_const (y := β)).mul continuous_id).continuousWithinAt
    have hsum_ev : ∀ᶠ i in l,
        theta κ u u_max x (s i) + β * s i < theta κ u u_max x s₀ + β * s₀ + δ / 2 :=
      (hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hs_lim, hs_lt⟩)).eventually
        (Iio_mem_nhds (by linarith))
    obtain ⟨i, hi_c, hi_sum, hi_ineq⟩ := (hc_ev.and (hsum_ev.and hle)).exists
    dsimp [δ] at hδ hi_c hi_sum; linarith

/-- `maximizerSet κ u u_max x β` is closed in `ℝ` (`06_appendix.tex:541`). -/
theorem isClosed_maximizerSet (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    IsClosed (maximizerSet κ u u_max x β) := by
  refine IsSeqClosed.isClosed fun s s₀ hs hlim ↦ ?_
  have hb := upperSemicontinuous_limit_bound κ β hu hmin hmax
    (s := s) (c := fun _ ↦ mBeta κ u u_max β x)
    (Filter.Eventually.of_forall fun n ↦ (hs n).1) hlim tendsto_const_nhds
    (Filter.Eventually.of_forall fun n ↦ le_of_eq (hs n).2.symm)
  exact ⟨hb.1, le_antisymm (theta_add_le_mBeta κ hu hmin hmax hb.1) hb.2⟩

/-- `maximizerSet κ u u_max x β` is compact in `ℝ` (`06_appendix.tex:541`). -/
theorem isCompact_maximizerSet (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    IsCompact (maximizerSet κ u u_max x β) :=
  isCompact_Icc.of_isClosed_subset (isClosed_maximizerSet κ hu hmin hmax) fun _ h ↦ h.1

/-- `maximizerSet κ u u_max x β` is nonempty (`06_appendix.tex:541`). -/
theorem nonempty_maximizerSet (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    (maximizerSet κ u u_max x β).Nonempty := by
  have hne : ((fun s : ℝ ↦ theta κ u u_max x s + β * s) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨theta κ u u_max x 0 + β * 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have happrox : ∀ n : ℕ, ∃ s ∈ Set.Icc (0 : ℝ) 1,
      mBeta κ u u_max β x - 1 / ((n : ℝ) + 1) < theta κ u u_max x s + β * s := fun n ↦ by
    obtain ⟨_, ⟨s, hs, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne
      (sub_lt_self (mBeta κ u u_max β x) (one_div_pos.mpr (Nat.cast_add_one_pos n)))
    exact ⟨s, hs, hlt⟩
  choose s hs_mem hs_lt using happrox
  obtain ⟨s₀, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hs_mem
  have hc_lim : Tendsto (fun k ↦ mBeta κ u u_max β x - 1 / ((φ k : ℝ) + 1)) atTop
      (𝓝 (mBeta κ u u_max β x)) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  have hb := upperSemicontinuous_limit_bound κ β hu hmin hmax
    (s := s ∘ φ) (c := fun k ↦ mBeta κ u u_max β x - 1 / ((φ k : ℝ) + 1))
    (Filter.Eventually.of_forall fun k ↦ hs_mem (φ k)) hlim hc_lim
    (Filter.Eventually.of_forall fun k ↦ (hs_lt (φ k)).le)
  exact ⟨s₀, hb.1, le_antisymm (theta_add_le_mBeta κ hu hmin hmax hb.1) hb.2⟩

/-- `tLow κ u u_max x β ∈ maximizerSet κ u u_max x β`. -/
theorem tLow_mem_maximizerSet (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    tLow κ u u_max x β ∈ maximizerSet κ u u_max x β :=
  (isCompact_maximizerSet κ hu hmin hmax).sInf_mem (nonempty_maximizerSet κ hu hmin hmax)

/-- `tHigh κ u u_max x β ∈ maximizerSet κ u u_max x β`. -/
theorem tHigh_mem_maximizerSet (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    tHigh κ u u_max x β ∈ maximizerSet κ u u_max x β :=
  (isCompact_maximizerSet κ hu hmin hmax).sSup_mem (nonempty_maximizerSet κ hu hmin hmax)

/-- `tLow κ u u_max x β ∈ Set.Icc (0 : ℝ) 1`. -/
theorem tLow_mem_Icc (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    tLow κ u u_max x β ∈ Set.Icc (0 : ℝ) 1 := (tLow_mem_maximizerSet κ hu hmin hmax).1

/-- `tHigh κ u u_max x β ∈ Set.Icc (0 : ℝ) 1`. -/
theorem tHigh_mem_Icc (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    tHigh κ u u_max x β ∈ Set.Icc (0 : ℝ) 1 := (tHigh_mem_maximizerSet κ hu hmin hmax).1

/-- Any element `s ∈ maximizerSet κ u u_max x β` satisfies `tLow ≤ s`. -/
theorem tLow_le_of_mem_maximizerSet (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} {x : 𝒳} {β s : ℝ} [IsProbabilityMeasure (κ x)]
    (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y)
    (hmax : ∀ a y, u a y ≤ u_max) (hs : s ∈ maximizerSet κ u u_max x β) :
    tLow κ u u_max x β ≤ s :=
  csInf_le (isCompact_maximizerSet κ hu hmin hmax).bddBelow hs

/-- Any element `s ∈ maximizerSet κ u u_max x β` satisfies `s ≤ tHigh κ u u_max x β`. -/
theorem le_tHigh_of_mem_maximizerSet (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} {x : 𝒳} {β s : ℝ} [IsProbabilityMeasure (κ x)]
    (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y)
    (hmax : ∀ a y, u a y ≤ u_max) (hs : s ∈ maximizerSet κ u u_max x β) :
    s ≤ tHigh κ u u_max x β :=
  le_csSup (isCompact_maximizerSet κ hu hmin hmax).bddAbove hs

/-- `tLow κ u u_max x β ≤ tHigh κ u u_max x β`. -/
theorem tLow_le_tHigh (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    tLow κ u u_max x β ≤ tHigh κ u u_max x β :=
  le_tHigh_of_mem_maximizerSet κ hu hmin hmax (tLow_mem_maximizerSet κ hu hmin hmax)

/-- At `β = 0`, `tLow κ u u_max x 0 = 0` (`06_appendix.tex:848`). -/
theorem tLow_zero (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    tLow κ u u_max x 0 = 0 := by
  have h0 : (0 : ℝ) ∈ maximizerSet κ u u_max x 0 := by
    rw [mem_maximizerSet_iff, theta_zero, mul_zero, add_zero, mBeta_zero κ hu hmin hmax]
    exact ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
  exact le_antisymm (tLow_le_of_mem_maximizerSet κ hu hmin hmax h0)
    (tLow_mem_Icc κ hu hmin hmax).1

/-- When `maximizerSet κ u u_max x β` is a subsingleton, `tLow` equals `tHigh`. -/
theorem tLow_eq_tHigh_of_subsingleton (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)]
    (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y)
    (hmax : ∀ a y, u a y ≤ u_max) (hsub : (maximizerSet κ u u_max x β).Subsingleton) :
    tLow κ u u_max x β = tHigh κ u u_max x β :=
  hsub (tLow_mem_maximizerSet κ hu hmin hmax) (tHigh_mem_maximizerSet κ hu hmin hmax)

/-- When `maximizerSet κ u u_max x β` is a subsingleton, every maximizer equals `tLow`. -/
theorem eq_tLow_of_mem_maximizerSet_of_subsingleton (κ : 𝒳 → Measure (𝒜 → 𝒴))
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} {x : 𝒳} {β s : ℝ} [IsProbabilityMeasure (κ x)]
    (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y)
    (hmax : ∀ a y, u a y ≤ u_max) (hsub : (maximizerSet κ u u_max x β).Subsingleton)
    (hs : s ∈ maximizerSet κ u u_max x β) :
    s = tLow κ u u_max x β :=
  hsub hs (tLow_mem_maximizerSet κ hu hmin hmax)

/-- Canonical `unitInterval`-valued version of `tLow` (clamped onto `[0, 1]`). -/
@[nolint defsWithUnderscore]
noncomputable def tLowUI (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (β : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (tLow κ u u_max x β)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

/-- Definitional equality for the real coercion of `Papers.arxiv_2607_02206.tLowUI`. -/
theorem tLowUI_def (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (x : 𝒳) (β : ℝ) :
    (tLowUI κ u u_max x β : ℝ) = max 0 (min 1 (tLow κ u u_max x β)) := by
  rfl

/-- Under `IsProbabilityMeasure (κ x)`, `(tLowUI κ u u_max x β : ℝ) = tLow κ u u_max x β`. -/
theorem tLowUI_coe (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    (tLowUI κ u u_max x β : ℝ) = tLow κ u u_max x β := by
  have hmem := tLow_mem_Icc κ hu hmin hmax (x := x) (β := β)
  rw [tLowUI_def, min_eq_right hmem.2, max_eq_right hmem.1]

/-- Canonical `unitInterval`-valued version of `tHigh` (clamped onto `[0, 1]`). -/
@[nolint defsWithUnderscore]
noncomputable def tHighUI (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (x : 𝒳) (β : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (tHigh κ u u_max x β)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

/-- Definitional equality for the real coercion of `Papers.arxiv_2607_02206.tHighUI`. -/
theorem tHighUI_def (κ : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (x : 𝒳) (β : ℝ) :
    (tHighUI κ u u_max x β : ℝ) = max 0 (min 1 (tHigh κ u u_max x β)) := by
  rfl

/-- Under `IsProbabilityMeasure (κ x)`, `(tHighUI κ u u_max x β : ℝ) = tHigh κ u u_max x β`. -/
theorem tHighUI_coe (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    (tHighUI κ u u_max x β : ℝ) = tHigh κ u u_max x β := by
  have hmem := tHigh_mem_Icc κ hu hmin hmax (x := x) (β := β)
  rw [tHighUI_def, min_eq_right hmem.2, max_eq_right hmem.1]

end CompactnessAndConvexity

section TopkisAndDerivatives

variable {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Topkis monotonicity: if `β₁ < β₂`, `s₁ ∈ S(x, β₁)`, and `s₂ ∈ S(x, β₂)`, then `s₁ ≤ s₂`. -/
theorem le_of_mem_maximizerSet_lt (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β₁ β₂ s₁ s₂ : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (hβ : β₁ < β₂)
    (hs₁ : s₁ ∈ maximizerSet κ u u_max x β₁) (hs₂ : s₂ ∈ maximizerSet κ u u_max x β₂) :
    s₁ ≤ s₂ := by
  have h1 : theta κ u u_max x s₂ + β₁ * s₂ ≤ theta κ u u_max x s₁ + β₁ * s₁ := by
    rw [hs₁.2]; exact theta_add_le_mBeta κ hu hmin hmax hs₂.1
  have h2 : theta κ u u_max x s₁ + β₂ * s₁ ≤ theta κ u u_max x s₂ + β₂ * s₂ := by
    rw [hs₂.2]; exact theta_add_le_mBeta κ hu hmin hmax hs₁.1
  have hdiff : 0 ≤ s₂ - s₁ := nonneg_of_mul_nonneg_right (by linarith) (sub_pos.mpr hβ)
  linarith

/-- Strict multiplier ordering implies `tHigh(x, β₁) ≤ tLow(x, β₂)`. -/
theorem tHigh_le_tLow_of_lt (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β₁ β₂ : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (hβ : β₁ < β₂) :
    tHigh κ u u_max x β₁ ≤ tLow κ u u_max x β₂ :=
  le_of_mem_maximizerSet_lt κ hu hmin hmax hβ
    (tHigh_mem_maximizerSet κ hu hmin hmax) (tLow_mem_maximizerSet κ hu hmin hmax)

/-- Monotonicity of `β ↦ tLow κ u u_max x β`. -/
theorem tLow_monotone (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    Monotone fun β ↦ tLow κ u u_max x β := fun _ _ hβ ↦
  (eq_or_lt_of_le hβ).elim (fun h ↦ h ▸ le_rfl) fun h ↦
    (tLow_le_tHigh κ hu hmin hmax).trans (tHigh_le_tLow_of_lt κ hu hmin hmax h)

/-- Monotonicity of `β ↦ tHigh κ u u_max x β`. -/
theorem tHigh_monotone (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    Monotone fun β ↦ tHigh κ u u_max x β := fun _ _ hβ ↦
  (eq_or_lt_of_le hβ).elim (fun h ↦ h ▸ le_rfl) fun h ↦
    (tHigh_le_tLow_of_lt κ hu hmin hmax h).trans (tLow_le_tHigh κ hu hmin hmax)

/-- Antitonicity of `β ↦ theta κ u u_max x (tLow κ u u_max x β)`. -/
theorem theta_tLow_antitone (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    Antitone fun β ↦ theta κ u u_max x (tLow κ u u_max x β) := fun _ _ hβ ↦
  theta_antitoneOn κ x hu hmin hmax (tLow_mem_Icc κ hu hmin hmax)
    (tLow_mem_Icc κ hu hmin hmax) (tLow_monotone κ x hu hmin hmax hβ)

/-- Antitonicity of `β ↦ theta κ u u_max x (tHigh κ u u_max x β)`. -/
theorem theta_tHigh_antitone (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    Antitone fun β ↦ theta κ u u_max x (tHigh κ u u_max x β) := fun _ _ hβ ↦
  theta_antitoneOn κ x hu hmin hmax (tHigh_mem_Icc κ hu hmin hmax)
    (tHigh_mem_Icc κ hu hmin hmax) (tHigh_monotone κ x hu hmin hmax hβ)

private lemma tendsto_nhdsGT_zero_of_monotoneOn {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ioi 0)) (hbdd : BddBelow (f '' Set.Ioi 0)) :
    Tendsto f (𝓝[>] 0) (𝓝 (sInf (f '' Set.Ioi 0))) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact ha.trans_le (csInf_le hbdd ⟨h, hh, rfl⟩)
  · have hex : ∃ h₀ : ℝ, 0 < h₀ ∧ f h₀ < b := by
      by_contra hnot; push Not at hnot
      exact not_le_of_gt hb (le_csInf ⟨f 1, 1, zero_lt_one, rfl⟩
        (by rintro _ ⟨h, hh, rfl⟩; exact hnot h hh))
    obtain ⟨h₀, hh₀, hy⟩ := hex
    filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
    exact (hf hh.1 hh₀ hh.2.le).trans_lt hy

private lemma tendsto_nhdsGT_zero_of_antitoneOn {g : ℝ → ℝ}
    (hg : AntitoneOn g (Set.Ioi 0)) (hbdd : BddAbove (g '' Set.Ioi 0)) :
    Tendsto g (𝓝[>] 0) (𝓝 (sSup (g '' Set.Ioi 0))) := by
  have hne : (g '' Set.Ioi 0).Nonempty := ⟨g 1, 1, zero_lt_one, rfl⟩
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨h₀, hh₀, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne ha
    filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
    exact hy.trans_le (hg hh.1 hh₀ hh.2.le)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact lt_of_le_of_lt (le_csSup hbdd ⟨h, hh, rfl⟩) hb

private lemma tendsto_sub_nhdsGT (β : ℝ) : Tendsto (fun b : ℝ ↦ b - β) (𝓝[>] β) (𝓝[>] 0) := by
  have hc : Continuous fun b : ℝ ↦ b - β := continuous_id.sub continuous_const
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (hc.tendsto β).mono_left (nhdsWithin_le_nhds (s := Set.Ioi β))
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact sub_pos.mpr hb

private lemma tendsto_const_sub_nhdsLT (β : ℝ) :
    Tendsto (fun b : ℝ ↦ β - b) (𝓝[<] β) (𝓝[>] 0) := by
  have hc : Continuous fun b : ℝ ↦ β - b := continuous_const.sub continuous_id
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (hc.tendsto β).mono_left (nhdsWithin_le_nhds (s := Set.Iio β))
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact sub_pos.mpr hb

private lemma tendsto_tLow_add_nhdsGT (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    Tendsto (fun h ↦ tLow κ u u_max x (β + h)) (𝓝[>] 0) (𝓝 (tHigh κ u u_max x β)) := by
  let s : ℝ → ℝ := fun h ↦ tLow κ u u_max x (β + h)
  have hs_mono : MonotoneOn s (Set.Ioi 0) :=
    fun h₁ _ h₂ _ h₁₂ ↦ tLow_monotone κ x hu hmin hmax (by linarith)
  have hs_ge : ∀ h ∈ Set.Ioi (0 : ℝ), tHigh κ u u_max x β ≤ s h :=
    fun h hh ↦ tHigh_le_tLow_of_lt κ hu hmin hmax (lt_add_of_pos_right β hh)
  have hs_bdd : BddBelow (s '' Set.Ioi 0) :=
    ⟨tHigh κ u u_max x β, by rintro _ ⟨h, hh, rfl⟩; exact hs_ge h hh⟩
  set sBar : ℝ := sInf (s '' Set.Ioi 0)
  have hs_lim : Tendsto s (𝓝[>] 0) (𝓝 sBar) := tendsto_nhdsGT_zero_of_monotoneOn hs_mono hs_bdd
  have hsBar_ge : tHigh κ u u_max x β ≤ sBar :=
    le_csInf ⟨s 1, 1, zero_lt_one, rfl⟩ (by rintro _ ⟨h, hh, rfl⟩; exact hs_ge h hh)
  have hsBar_le : ∀ h > 0, sBar ≤ s h := fun h hh ↦ csInf_le hs_bdd ⟨h, hh, rfl⟩
  have hsBar_mem : sBar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(tHigh_mem_Icc κ hu hmin hmax).1.trans hsBar_ge,
      (hsBar_le 1 zero_lt_one).trans (tLow_mem_Icc κ hu hmin hmax).2⟩
  have hm_lim : Tendsto (fun h ↦ mBeta κ u u_max (β + h) x - h * s h) (𝓝[>] 0)
      (𝓝 (mBeta κ u u_max β x)) := by
    have hcont : Continuous fun h : ℝ ↦ mBeta κ u u_max (β + h) x :=
      (continuous_mBeta κ x hu hmin hmax).comp (continuous_const.add continuous_id)
    have hmβ : Tendsto (fun h ↦ mBeta κ u u_max (β + h) x) (𝓝[>] 0) (𝓝 (mBeta κ u u_max β x)) := by
      simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using hmβ.sub ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hs_lim)
  have hm_le : mBeta κ u u_max β x ≤ theta κ u u_max x sBar + β * sBar := by
    refine le_of_tendsto_of_tendsto hm_lim
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hs_lim)) ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hmem := tLow_mem_maximizerSet κ hu hmin hmax (x := x) (β := β + h)
    have hθ := theta_antitoneOn κ x hu hmin hmax hsBar_mem hmem.1 (hsBar_le h hh)
    dsimp only [s] at hθ ⊢; linarith [hmem.2]
  have hsBar_eq : sBar = tHigh κ u u_max x β :=
    le_antisymm (le_tHigh_of_mem_maximizerSet κ hu hmin hmax
      ⟨hsBar_mem, le_antisymm (theta_add_le_mBeta κ hu hmin hmax hsBar_mem) hm_le⟩) hsBar_ge
  rwa [hsBar_eq] at hs_lim

/-- Pointwise right derivative limit of `β ↦ mBeta κ u u_max β x` equals `tHigh κ u u_max x β`
(`06_appendix.tex:624-669`). -/
theorem tendsto_rightQuot_mBeta_nhdsGT (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    Tendsto (fun h ↦ (mBeta κ u u_max (β + h) x - mBeta κ u u_max β x) / h)
      (𝓝[>] 0) (𝓝 (tHigh κ u u_max x β)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_tLow_add_nhdsGT κ x hu hmin hmax β) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hmem := tHigh_mem_maximizerSet κ hu hmin hmax (x := x) (β := β)
    have hle := theta_add_le_mBeta κ hu hmin hmax (x := x) (β := β + h) hmem.1
    rw [le_div_iff₀ hh]; linarith [hmem.2]
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hmem := tLow_mem_maximizerSet κ hu hmin hmax (x := x) (β := β + h)
    have hle := theta_add_le_mBeta κ hu hmin hmax (x := x) (β := β) hmem.1
    rw [div_le_iff₀ hh]; linarith [hmem.2]

/-- Right `HasDerivWithinAt` of `b ↦ mBeta κ u u_max b x` on `Set.Ioi β` with derivative
`tHigh κ u u_max x β`. -/
theorem hasDerivWithinAt_Ioi_mBeta (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    HasDerivWithinAt (fun b ↦ mBeta κ u u_max b x) (tHigh κ u u_max x β) (Set.Ioi β) β := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl β)]
  refine ((tendsto_rightQuot_mBeta_nhdsGT κ x hu hmin hmax β).comp
    (tendsto_sub_nhdsGT β)).congr fun b ↦ ?_
  simp only [Function.comp_apply, slope_def_field, add_sub_cancel]

/-- Any selector `g` satisfying `g r ∈ maximizerSet κ u u_max x r` for all `r > β` converges
from the right at `β` to `tHigh κ u u_max x β`. -/
theorem tendsto_of_mem_maximizerSet_nhdsGT (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) {β : ℝ} {g : ℝ → ℝ}
    (hg : ∀ r, β < r → g r ∈ maximizerSet κ u u_max x r) :
    Tendsto g (𝓝[>] β) (𝓝 (tHigh κ u u_max x β)) := by
  have hcont2 : Continuous fun r : ℝ ↦ 2 * (r - β) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hsub2 : Tendsto (fun r : ℝ ↦ 2 * (r - β)) (𝓝[>] β) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (hcont2.tendsto β).mono_left (nhdsWithin_le_nhds (s := Set.Ioi β)),
        by filter_upwards [self_mem_nhdsWithin] with r hr
           exact mul_pos zero_lt_two (sub_pos.mpr hr)⟩
  have hlo : Tendsto (fun r ↦ tLow κ u u_max x r) (𝓝[>] β) (𝓝 (tHigh κ u u_max x β)) := by
    refine ((tendsto_tLow_add_nhdsGT κ x hu hmin hmax β).comp (tendsto_sub_nhdsGT β)).congr
      fun r ↦ by simp [add_sub_cancel]
  have hhi : Tendsto (fun r ↦ tLow κ u u_max x (β + 2 * (r - β))) (𝓝[>] β)
      (𝓝 (tHigh κ u u_max x β)) := (tendsto_tLow_add_nhdsGT κ x hu hmin hmax β).comp hsub2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact tLow_le_of_mem_maximizerSet κ hu hmin hmax (hg r hr)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (le_tHigh_of_mem_maximizerSet κ hu hmin hmax (hg r hr)).trans
      (tHigh_le_tLow_of_lt κ hu hmin hmax (by linarith [show β < r from hr]))

/-- Right-continuity of `b ↦ tHigh κ u u_max x b` on `Set.Ioi β`. -/
theorem continuousWithinAt_Ioi_tHigh (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    ContinuousWithinAt (fun b ↦ tHigh κ u u_max x b) (Set.Ioi β) β :=
  tendsto_of_mem_maximizerSet_nhdsGT κ x hu hmin hmax fun _ _ ↦
    tHigh_mem_maximizerSet κ hu hmin hmax

/-- Right-continuity of `b ↦ theta κ u u_max x (tHigh κ u u_max x b)` on `Set.Ioi β`. -/
theorem continuousWithinAt_Ioi_theta_tHigh (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    ContinuousWithinAt (fun b ↦ theta κ u u_max x (tHigh κ u u_max x b)) (Set.Ioi β) β := by
  have heq : (fun b ↦ theta κ u u_max x (tHigh κ u u_max x b)) =
      fun b ↦ mBeta κ u u_max b x - b * tHigh κ u u_max x b := by
    ext b; exact eq_sub_of_add_eq (tHigh_mem_maximizerSet κ hu hmin hmax (x := x) (β := b)).2
  rw [heq]
  exact (continuous_mBeta κ x hu hmin hmax).continuousWithinAt.sub
    (continuousWithinAt_id.mul (continuousWithinAt_Ioi_tHigh κ x hu hmin hmax β))

/-- Pointwise left derivative limit of `β ↦ mBeta κ u u_max β x` equals `tLow κ u u_max x β`
(`06_appendix.tex:672-704`). -/
theorem tendsto_leftQuot_mBeta_nhdsGT (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    Tendsto (fun h ↦ (mBeta κ u u_max β x - mBeta κ u u_max (β - h) x) / h)
      (𝓝[>] 0) (𝓝 (tLow κ u u_max x β)) := by
  let r : ℝ → ℝ := fun h ↦ tHigh κ u u_max x (β - h)
  have hr_anti : AntitoneOn r (Set.Ioi 0) :=
    fun h₁ _ h₂ _ h₁₂ ↦ tHigh_monotone κ x hu hmin hmax (by linarith)
  have hr_le : ∀ h ∈ Set.Ioi (0 : ℝ), r h ≤ tLow κ u u_max x β :=
    fun h hh ↦ tHigh_le_tLow_of_lt κ hu hmin hmax (sub_lt_self β hh)
  have hr_bdd : BddAbove (r '' Set.Ioi 0) :=
    ⟨tLow κ u u_max x β, by rintro _ ⟨h, hh, rfl⟩; exact hr_le h hh⟩
  set rBar : ℝ := sSup (r '' Set.Ioi 0)
  have hr_lim : Tendsto r (𝓝[>] 0) (𝓝 rBar) := tendsto_nhdsGT_zero_of_antitoneOn hr_anti hr_bdd
  have hrBar_le : rBar ≤ tLow κ u u_max x β :=
    csSup_le ⟨r 1, 1, zero_lt_one, rfl⟩ (by rintro _ ⟨h, hh, rfl⟩; exact hr_le h hh)
  have hm_lim : Tendsto (fun h ↦ mBeta κ u u_max (β - h) x + h * r h) (𝓝[>] 0)
      (𝓝 (mBeta κ u u_max β x)) := by
    have hcont : Continuous fun h : ℝ ↦ mBeta κ u u_max (β - h) x :=
      (continuous_mBeta κ x hu hmin hmax).comp (continuous_const.sub continuous_id)
    have hmβ : Tendsto (fun h ↦ mBeta κ u u_max (β - h) x) (𝓝[>] 0) (𝓝 (mBeta κ u u_max β x)) := by
      simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using hmβ.add ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hr_lim)
  have hb := upperSemicontinuous_limit_bound κ β hu hmin hmax
    (s := r) (c := fun h ↦ mBeta κ u u_max (β - h) x + h * r h)
    (Filter.Eventually.of_forall fun _ ↦ tHigh_mem_Icc κ hu hmin hmax) hr_lim hm_lim
    (Filter.Eventually.of_forall fun h ↦ by
      have hmem := tHigh_mem_maximizerSet κ hu hmin hmax (x := x) (β := β - h)
      dsimp only [r]; linarith [hmem.2])
  have hrBar_eq : rBar = tLow κ u u_max x β :=
    le_antisymm hrBar_le (tLow_le_of_mem_maximizerSet κ hu hmin hmax
      ⟨hb.1, le_antisymm (theta_add_le_mBeta κ hu hmin hmax hb.1) hb.2⟩)
  rw [hrBar_eq] at hr_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hmem := tHigh_mem_maximizerSet κ hu hmin hmax (x := x) (β := β - h)
    have hle := theta_add_le_mBeta κ hu hmin hmax (x := x) (β := β) hmem.1
    rw [le_div_iff₀ hh]; dsimp only [r]; linarith [hmem.2]
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hmem := tLow_mem_maximizerSet κ hu hmin hmax (x := x) (β := β)
    have hle := theta_add_le_mBeta κ hu hmin hmax (x := x) (β := β - h) hmem.1
    rw [div_le_iff₀ hh]; linarith [hmem.2]

/-- Left `HasDerivWithinAt` of `b ↦ mBeta κ u u_max b x` on `Set.Iio β` with derivative
`tLow κ u u_max x β`. -/
theorem hasDerivWithinAt_Iio_mBeta (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (x : 𝒳) [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    HasDerivWithinAt (fun b ↦ mBeta κ u u_max b x) (tLow κ u u_max x β) (Set.Iio β) β := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl β)]
  refine ((tendsto_leftQuot_mBeta_nhdsGT κ x hu hmin hmax β).comp
    (tendsto_const_sub_nhdsLT β)).congr fun b ↦ ?_
  simp only [Function.comp_apply, slope_def_field, sub_sub_cancel]
  rw [← neg_div_neg_eq]; congr 1 <;> ring

end TopkisAndDerivatives

section LagrangianMeasurability

variable {Ω 𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Rational supremum representation of `mBeta κ u u_max β x` via left-continuity of `theta`
on `(0, 1]`. -/
theorem mBeta_eq_iSup_rat (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    {x : 𝒳} {β : ℝ} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    mBeta κ u u_max β x =
      sSup (Set.range fun q : {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1} ↦
        theta κ u u_max x (q.1 : ℝ) + β * (q.1 : ℝ)) := by
  let S_Q := Set.range fun q : {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1} ↦
    theta κ u u_max x (q.1 : ℝ) + β * (q.1 : ℝ)
  have h0_mem : ((0 : ℚ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have hbdd : BddAbove S_Q :=
    ⟨mBeta κ u u_max β x, by rintro _ ⟨q, rfl⟩; exact theta_add_le_mBeta κ hu hmin hmax q.2⟩
  refine le_antisymm ?_ (csSup_le ⟨theta κ u u_max x 0 + β * 0, ⟨0, h0_mem⟩, by simp⟩
    fun _ ⟨q, hq⟩ ↦ hq ▸ theta_add_le_mBeta κ hu hmin hmax q.2)
  set sBar : ℝ := tLow κ u u_max x β
  have hsBar := tLow_mem_maximizerSet κ hu hmin hmax (x := x) (β := β)
  rw [← hsBar.2]
  rcases eq_or_lt_of_le hsBar.1.1 with hs0 | hs_pos
  · rw [← hs0]; exact le_csSup hbdd ⟨⟨0, h0_mem⟩, by simp⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont : ContinuousWithinAt (fun s ↦ theta κ u u_max x s + β * s) (Set.Iio sBar) sBar :=
      (continuousWithinAt_Iio_theta κ x hu hmin hmax ⟨hs_pos, hsBar.1.2⟩).add
        ((continuous_const (y := β)).mul continuous_id).continuousWithinAt
    have hev : ∀ᶠ s in 𝓝[<] sBar,
        theta κ u u_max x sBar + β * sBar - ε < theta κ u u_max x s + β * s :=
      hcont.tendsto.eventually
        (Ioi_mem_nhds (sub_lt_self (theta κ u u_max x sBar + β * sBar) hε))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (max_lt hs_pos (by linarith : sBar - δ < sBar))
    have hq_mem : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(le_max_left 0 (sBar - δ)).trans hq_lo.le, hq_hi.le.trans hsBar.1.2⟩
    have hq_dist : dist (q : ℝ) sBar < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq_hi)]
      linarith [le_max_right 0 (sBar - δ)]
    have hq_ineq := Set.mem_ofPred_eq.mp (hδ_sub ⟨hq_dist, hq_hi⟩)
    have hq_le : theta κ u u_max x (q : ℝ) + β * (q : ℝ) ≤ sSup S_Q :=
      le_csSup hbdd ⟨⟨q, hq_mem⟩, rfl⟩
    linarith

variable [MeasurableSpace 𝒳]

/-- Borel measurability of `x ↦ mBeta κ u u_max β x` (`06_appendix.tex:542`). -/
theorem measurable_mBeta (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    Measurable fun x ↦ mBeta κ u u_max β x := by
  refine measurable_of_Ioi fun y ↦ ?_
  let Q := {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1}
  let q₀ : Q := ⟨0, by simp⟩
  have hpre : (fun x ↦ mBeta κ u u_max β x) ⁻¹' Set.Ioi y =
      ⋃ q : Q, {x : 𝒳 | y < theta κ u u_max x (q.1 : ℝ) + β * (q.1 : ℝ)} := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq]
    rw [mBeta_eq_iSup_rat κ hu hmin hmax]
    have hne : (Set.range fun q : Q ↦ theta κ u u_max x (q.1 : ℝ) + β * (q.1 : ℝ)).Nonempty :=
      ⟨_, q₀, rfl⟩
    have hbdd : BddAbove (Set.range fun q : Q ↦ theta κ u u_max x (q.1 : ℝ) + β * (q.1 : ℝ)) :=
      ⟨mBeta κ u u_max β x, by rintro _ ⟨q, rfl⟩; exact theta_add_le_mBeta κ hu hmin hmax q.2⟩
    exact ⟨fun hy ↦ let ⟨_, ⟨q, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hy; ⟨q, hlt⟩,
      fun ⟨q, hq⟩ ↦ lt_of_lt_of_le hq (le_csSup hbdd ⟨q, rfl⟩)⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun q ↦
    ((measurable_theta κ hu u_max (q.1 : ℝ)).add measurable_const) measurableSet_Ioi

private lemma tendsto_one_div_nat_nhdsGT :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Filter.Eventually.of_forall fun n : ℕ ↦ Set.mem_Ioi.mpr (by positivity)⟩

/-- Borel measurability of `x ↦ tHigh κ u u_max x β` (`06_appendix.tex:543`). -/
theorem measurable_tHigh (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    Measurable fun x ↦ tHigh κ u u_max x β := by
  let f : ℕ → 𝒳 → ℝ := fun n x ↦
    ((n : ℝ) + 1) * (mBeta κ u u_max (β + 1 / ((n : ℝ) + 1)) x - mBeta κ u u_max β x)
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    measurable_const.mul ((measurable_mBeta κ hu hmin hmax _).sub
      (measurable_mBeta κ hu hmin hmax β))
  have hf_lim : Tendsto f atTop (𝓝 fun x ↦ tHigh κ u u_max x β) := by
    rw [tendsto_pi_nhds]; intro x
    refine ((tendsto_rightQuot_mBeta_nhdsGT κ x hu hmin hmax β).comp
      tendsto_one_div_nat_nhdsGT).congr fun n ↦ ?_
    simp only [Function.comp_apply, f, one_div, div_inv_eq_mul, mul_comm]
  exact measurable_of_tendsto_metrizable hf_meas hf_lim

/-- Borel measurability of `x ↦ tLow κ u u_max x β` (`06_appendix.tex:543`). -/
theorem measurable_tLow (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    Measurable fun x ↦ tLow κ u u_max x β := by
  let f : ℕ → 𝒳 → ℝ := fun n x ↦
    ((n : ℝ) + 1) * (mBeta κ u u_max β x - mBeta κ u u_max (β - 1 / ((n : ℝ) + 1)) x)
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    measurable_const.mul ((measurable_mBeta κ hu hmin hmax β).sub
      (measurable_mBeta κ hu hmin hmax _))
  have hf_lim : Tendsto f atTop (𝓝 fun x ↦ tLow κ u u_max x β) := by
    rw [tendsto_pi_nhds]; intro x
    refine ((tendsto_leftQuot_mBeta_nhdsGT κ x hu hmin hmax β).comp
      tendsto_one_div_nat_nhdsGT).congr fun n ↦ ?_
    simp only [Function.comp_apply, f, one_div, div_inv_eq_mul, mul_comm]
  exact measurable_of_tendsto_metrizable hf_meas hf_lim

/-- Measurability of `x ↦ tLowUI κ u u_max x β` into `unitInterval`. -/
theorem measurable_tLowUI (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    Measurable fun x ↦ tLowUI κ u u_max x β :=
  Measurable.subtype_mk (measurable_const.max (measurable_const.min
    (measurable_tLow κ hu hmin hmax β)))

/-- Measurability of `x ↦ tHighUI κ u u_max x β` into `unitInterval`. -/
theorem measurable_tHighUI (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    Measurable fun x ↦ tHighUI κ u u_max x β :=
  Measurable.subtype_mk (measurable_const.max (measurable_const.min
    (measurable_tHigh κ hu hmin hmax β)))

/-- Integrability of `ω ↦ mBeta κ u u_max β (X ω)` under any probability measure `P`. -/
theorem integrable_mBeta [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    Integrable (fun ω ↦ mBeta κ u u_max β (X ω)) P :=
  Integrable.of_mem_Icc u_max (u_max + max β 0)
    ((measurable_mBeta κ hu hmin hmax β).comp hX).aemeasurable
    (ae_of_all P fun _ ↦
      ⟨u_max_le_mBeta κ hu hmin hmax, mBeta_le_u_max_add_max κ hu hmin hmax⟩)

/-- Integrability of `ω ↦ tLow κ u u_max (X ω) β` under any probability measure `P`. -/
theorem integrable_tLow [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    Integrable (fun ω ↦ tLow κ u u_max (X ω) β) P :=
  Integrable.of_mem_Icc 0 1 ((measurable_tLow κ hu hmin hmax β).comp hX).aemeasurable
    (ae_of_all P fun _ ↦ tLow_mem_Icc κ hu hmin hmax)

/-- Integrability of `ω ↦ tHigh κ u u_max (X ω) β` under any probability measure `P`. -/
theorem integrable_tHigh [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (β : ℝ) :
    Integrable (fun ω ↦ tHigh κ u u_max (X ω) β) P :=
  Integrable.of_mem_Icc 0 1 ((measurable_tHigh κ hu hmin hmax β).comp hX).aemeasurable
    (ae_of_all P fun _ ↦ tHigh_mem_Icc κ hu hmin hmax)

end LagrangianMeasurability

end Papers.arxiv_2607_02206
