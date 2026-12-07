module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, "Risk-Controlled Post-Processing of
Decision Policies", arXiv:2605.06479 (v1), https://arxiv.org/abs/2605.06479. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2605_06479.AdaptiveConcentration
public import Papers.arxiv_2605_06479.NearOptPopulation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Near-Optimality of Exact-Safe Fallback Post-Processing

This module formalizes the finite-sample near-optimality guarantees for exact-safe fallback
post-processing from Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, *"Risk-Controlled
Post-Processing of Decision Policies"* (`arXiv:2605.06479v1`).

## Axiom disclosure

The finite-sample near-optimality theorems (`near_optimality_exactSafe`,
`near_optimality_exactSafe_asymptotic`, `near_optimality_exactSafe_short`, and
`near_optimality_exactSafe_short_explicit`) depend on Massart's (1990) tight Birnbaum–Tingey
pillar `ProbabilityTheory.massart_birnbaumTingeyExact_le_exp` (via
`Papers.«arxiv-2605.06479».adaptive_concentration_exactSafe_nat` and
`ProbabilityTheory.measureReal_kolmogorovSmirnovDist_le_ge` in
`PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz`), in addition to standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2605.06479».near_optimality_exactSafe`: full finite-sample high-probability
  near-optimality theorem (`thm:near-opt`).
- `Papers.«arxiv-2605.06479».near_optimality_exactSafe_asymptotic`: asymptotic
  $O(n^{-1/2}) + O(\varepsilon_\Delta)$ corollary as $\varepsilon_\Delta \to 0$ (`thm:near-opt`).
- `Papers.«arxiv-2605.06479».near_optimality_exactSafe_short_explicit`: main-text near-optimality
  guarantee with explicit distribution-dependent constants $C_4, C_5, C_6$ (`thm:near-opt-short`).
- `Papers.«arxiv-2605.06479».near_optimality_exactSafe_short`: main-text near-optimality
  guarantee with existential constants $C_4, C_5, C_6 \ge 0$ independent of $n$ and $\delta$
  (`thm:near-opt-short`).

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2605.06479v1`):

- Appendix C.3 (`\ref{thm:near-opt}`) and Appendix D.9 (`\ref{sec:proof-thm-near-opt}`):
  `near_optimality_exactSafe`, `near_optimality_exactSafe_asymptotic`.
- Section 4.3 (`\ref{thm:near-opt-short}`):
  `near_optimality_exactSafe_short_explicit`, `near_optimality_exactSafe_short`.
-/

public section

namespace Papers.arxiv_2605_06479

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open scoped ENNReal NNReal Topology

section Helpers

private theorem abs_measureReal_sub_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {A B D : Set Ω}
    (hAB : A ⊆ B ∪ D) (hBA : B ⊆ A ∪ D) :
    |P.real A - P.real B| ≤ P.real D := by
  have h1 : P.real A ≤ P.real B + P.real D :=
    (measureReal_mono hAB).trans (measureReal_union_le B D)
  have h2 : P.real B ≤ P.real A + P.real D :=
    (measureReal_mono hBA).trans (measureReal_union_le A D)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem abs_measureReal_lt_sub_lt_le {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X₀ : Ω → 𝒳) (ΔHat Δ : 𝒳 → ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |P.real {ω | ΔHat (X₀ ω) < τ} - P.real {ω | Δ (X₀ ω) < τ}| ≤
      thresholdApproxError P X₀ ΔHat Δ := by
  let A : Set Ω := {ω | ΔHat (X₀ ω) < τ}
  let B : Set Ω := {ω | Δ (X₀ ω) < τ}
  let D : Set Ω := {ω | decide (ΔHat (X₀ ω) < τ) ≠ decide (Δ (X₀ ω) < τ)}
  have hAB : A ⊆ B ∪ D := by
    intro ω hω
    by_cases hB : Δ (X₀ ω) < τ
    · exact Or.inl hB
    · refine Or.inr ?_
      change decide (ΔHat (X₀ ω) < τ) ≠ decide (Δ (X₀ ω) < τ)
      simp [show ΔHat (X₀ ω) < τ from hω, hB]
  have hBA : B ⊆ A ∪ D := by
    intro ω hω
    by_cases hA : ΔHat (X₀ ω) < τ
    · exact Or.inl hA
    · refine Or.inr ?_
      change decide (ΔHat (X₀ ω) < τ) ≠ decide (Δ (X₀ ω) < τ)
      simp [hA, show Δ (X₀ ω) < τ from hω]
  exact (abs_measureReal_sub_measureReal_le P hAB hBA).trans
    (thresholdDisagreement_le_thresholdApproxError P X₀ ΔHat Δ hτ)

private theorem abs_integral_violationLoss_sub_oracleRiskCurve_le {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] {X₀ : Ω → 𝒳} (hX₀ : Measurable X₀)
    {Y₀ : Ω → 𝒴} (hY₀ : Measurable Y₀) {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀)
    (πSafe : 𝒳 → 𝒜) {ΔHat : 𝒳 → ℝ} (hΔHat : Measurable ΔHat)
    (hΔHat01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1) (Δ : 𝒳 → ℝ)
    {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ) (hsafe : IsExactSafe πSafe ℓ c)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |(∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ) (X₀ ω') (Y₀ ω') ∂P) -
        oracleRiskCurve P X₀ Y₀ ℓ c π₀ Δ τ| ≤
      thresholdApproxError P X₀ ΔHat Δ := by
  rw [integral_violationLoss_ofReal_eq_measureReal P hX₀ hY₀ hπ₀ πSafe hΔHat hΔHat01 hℓ c hsafe hτ,
    oracleRiskCurve_def]
  let A : Set Ω := {ω' | c ≤ ℓ (π₀ (X₀ ω')) (Y₀ ω') ∧ ΔHat (X₀ ω') < τ}
  let B : Set Ω := {ω' | c ≤ ℓ (π₀ (X₀ ω')) (Y₀ ω') ∧ Δ (X₀ ω') < τ}
  let D : Set Ω := {ω' | decide (ΔHat (X₀ ω') < τ) ≠ decide (Δ (X₀ ω') < τ)}
  have hAB : A ⊆ B ∪ D := by
    rintro ω' ⟨hc, h1⟩
    by_cases h2 : Δ (X₀ ω') < τ
    · exact Or.inl ⟨hc, h2⟩
    · refine Or.inr ?_
      change decide (ΔHat (X₀ ω') < τ) ≠ decide (Δ (X₀ ω') < τ)
      simp [h1, h2]
  have hBA : B ⊆ A ∪ D := by
    rintro ω' ⟨hc, h2⟩
    by_cases h1 : ΔHat (X₀ ω') < τ
    · exact Or.inl ⟨hc, h1⟩
    · refine Or.inr ?_
      change decide (ΔHat (X₀ ω') < τ) ≠ decide (Δ (X₀ ω') < τ)
      simp [h1, h2]
  exact (abs_measureReal_sub_measureReal_le P hAB hBA).trans
    (thresholdDisagreement_le_thresholdApproxError P X₀ ΔHat Δ hτ)

private theorem abs_bumpedEmpRisk_sub_oracleRiskCurve_le {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X₀ : Ω → 𝒳} (hX₀ : Measurable X₀) {Y₀ : Ω → 𝒴} (hY₀ : Measurable Y₀)
    {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (πSafe : 𝒳 → 𝒜)
    {ΔHat : 𝒳 → ℝ} (hΔHat : Measurable ΔHat) (hΔHat01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1)
    (Δ : 𝒳 → ℝ) {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) (hsafe : IsExactSafe πSafe ℓ c) (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    (pHat δ : ℝ)
    (hconc : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |empRisk π₀ πSafe ΔHat ℓ c x y (ExtThreshold.ofReal τ) -
        ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ) (X₀ ω') (Y₀ ω') ∂P| ≤
        adaptiveConcBound n pHat δ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |bumpedEmpRisk π₀ πSafe ΔHat ℓ c x y (ExtThreshold.ofReal τ) -
        oracleRiskCurve P X₀ Y₀ ℓ c π₀ Δ τ| ≤
      nearOptEpsN n pHat δ (thresholdApproxError P X₀ ΔHat Δ) := by
  let rHat : ℝ := empRisk π₀ πSafe ΔHat ℓ c x y (ExtThreshold.ofReal τ)
  let rPop : ℝ := ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ)
    (X₀ ω') (Y₀ ω') ∂P
  let rStar : ℝ := oracleRiskCurve P X₀ Y₀ ℓ c π₀ Δ τ
  have h1 : |rHat - rPop| ≤ adaptiveConcBound n pHat δ := hconc τ hτ
  have h2 : |rPop - rStar| ≤ thresholdApproxError P X₀ ΔHat Δ :=
    abs_integral_violationLoss_sub_oracleRiskCurve_le P hX₀ hY₀ hπ₀ πSafe hΔHat hΔHat01
      Δ hℓ c hsafe hτ
  have hrStar0 : 0 ≤ rStar := measureReal_nonneg
  have hrStar1 : rStar ≤ 1 := measureReal_le_one
  have h1sub : |1 - rStar| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hqnn : 0 ≤ (n : ℝ) / (n + 1 : ℝ) := by positivity
  have hqle : (n : ℝ) / (n + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hsplit : (n : ℝ) / (n + 1 : ℝ) * rHat + 1 / (n + 1 : ℝ) - rStar =
      (n : ℝ) / (n + 1 : ℝ) * (rHat - rPop) + (n : ℝ) / (n + 1 : ℝ) * (rPop - rStar) +
        (1 / (n + 1 : ℝ)) * (1 - rStar) := by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [bumpedEmpRisk_eq_empRisk hn]
  change |(n : ℝ) / (n + 1 : ℝ) * rHat + 1 / (n + 1 : ℝ) - rStar| ≤ _
  rw [hsplit, nearOptEpsN_def]
  have htri :
      |(n : ℝ) / (n + 1 : ℝ) * (rHat - rPop) + (n : ℝ) / (n + 1 : ℝ) * (rPop - rStar) +
          (1 / (n + 1 : ℝ)) * (1 - rStar)| ≤
        (n : ℝ) / (n + 1 : ℝ) * |rHat - rPop| + (n : ℝ) / (n + 1 : ℝ) * |rPop - rStar| +
          (1 / (n + 1 : ℝ)) * |1 - rStar| := by
    refine (abs_add_le _ _).trans ?_
    refine add_le_add ((abs_add_le _ _).trans ?_) ?_
    · refine add_le_add ?_ ?_
      · rw [abs_mul, abs_of_nonneg hqnn]
      · rw [abs_mul, abs_of_nonneg hqnn]
    · rw [abs_mul, abs_of_nonneg (by positivity)]
  have hm1 : (n : ℝ) / (n + 1 : ℝ) * |rHat - rPop| ≤
      (n : ℝ) / (n + 1 : ℝ) * adaptiveConcBound n pHat δ :=
    mul_le_mul_of_nonneg_left h1 hqnn
  have hm2 : (n : ℝ) / (n + 1 : ℝ) * |rPop - rStar| ≤ thresholdApproxError P X₀ ΔHat Δ :=
    (mul_le_mul_of_nonneg_left h2 hqnn).trans
      ((mul_le_of_le_one_left (thresholdApproxError_nonneg P X₀ ΔHat Δ) hqle))
  have hm3 : (1 / (n + 1 : ℝ)) * |1 - rStar| ≤ 1 / (n + 1 : ℝ) :=
    mul_le_of_le_one_right (by positivity) h1sub
  linarith

private theorem ofReal_coe_Icc (r : Set.Icc (0 : ℝ) 1) :
    ExtThreshold.ofReal r.1 = (r : ExtThreshold) := by
  rw [ExtThreshold.ofReal_def, ExtThreshold.ofIcc_def]
  congr 1
  ext
  simp only [Set.coe_projIcc]
  rw [min_eq_right r.2.2, max_eq_right r.2.1]

private theorem selectThreshold_mem_Ico_of_bumpedEmpRisk {𝒳 𝒴 𝒜 : Type*}
    (π₀ πSafe : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    (hsafe : IsExactSafe πSafe ℓ c) {n : ℕ} (x : Fin n → 𝒳) (y : Fin n → 𝒴)
    {τ₁ τ₂ : ℝ} (hτ₁0 : 0 < τ₁) (hτ12 : τ₁ ≤ τ₂) (hτ₂1 : τ₂ < 1)
    (hlow : bumpedEmpRisk π₀ πSafe ΔHat ℓ c x y (ExtThreshold.ofReal τ₁) ≤ ε)
    (hhigh : ε < bumpedEmpRisk π₀ πSafe ΔHat ℓ c x y (ExtThreshold.ofReal τ₂)) :
    ∃ r : Set.Icc (0 : ℝ) 1,
      selectThreshold π₀ πSafe ΔHat ℓ c x y ε = ExtThreshold.ofReal r.1 ∧
        τ₁ ≤ r.1 ∧ r.1 < τ₂ := by
  let t₀ : ExtThreshold := ExtThreshold.ofReal τ₁
  let t₁ : ExtThreshold := ExtThreshold.ofReal τ₂
  have hτ₁1 : τ₁ ≤ 1 := hτ12.trans hτ₂1.le
  have ht₀_gt : ExtThreshold.zero < t₀ := by
    rw [ExtThreshold.zero_def]
    exact (ExtThreshold.ofReal_lt_ofReal_iff le_rfl zero_le_one hτ₁0.le hτ₁1).mpr hτ₁0
  have ht₁_gt : ExtThreshold.zero < t₁ := by
    rw [ExtThreshold.zero_def]
    exact (ExtThreshold.ofReal_lt_ofReal_iff le_rfl zero_le_one
      (hτ₁0.le.trans hτ12) hτ₂1.le).mpr (hτ₁0.trans_le hτ12)
  let S : Finset ExtThreshold := (thresholdGrid ΔHat x).filter (fun t ↦ t₀ ≤ t)
  have htop_mem : (⊤ : ExtThreshold) ∈ S :=
    Finset.mem_filter.mpr ⟨top_mem_thresholdGrid ΔHat x, le_top⟩
  let tPlus : ExtThreshold := S.min' ⟨⊤, htop_mem⟩
  have htPlus_grid : tPlus ∈ thresholdGrid ΔHat x :=
    (Finset.mem_filter.mp (Finset.min'_mem S ⟨⊤, htop_mem⟩)).1
  have ht₀_le : t₀ ≤ tPlus :=
    (Finset.mem_filter.mp (Finset.min'_mem S ⟨⊤, htop_mem⟩)).2
  have hloss_eq : ∀ i : Fin n,
      violationLoss π₀ πSafe ΔHat ℓ c tPlus (x i) (y i) =
        violationLoss π₀ πSafe ΔHat ℓ c t₀ (x i) (y i) := fun i ↦ by
    rw [violationLoss_eq_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe tPlus,
      violationLoss_eq_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe t₀]
    have hiff : ExtThreshold.ofReal (ΔHat (x i)) < tPlus ↔
        ExtThreshold.ofReal (ΔHat (x i)) < t₀ := by
      constructor
      · intro hlt
        by_contra hge
        rw [not_lt] at hge
        have hmem : ExtThreshold.ofReal (ΔHat (x i)) ∈ S :=
          Finset.mem_filter.mpr ⟨ofReal_mem_thresholdGrid ΔHat x i, hge⟩
        exact (not_le.mpr hlt) (Finset.min'_le S _ hmem)
      · intro hlt
        exact lt_of_lt_of_le hlt ht₀_le
    simp only [hiff]
  have hbump_eq : bumpedEmpRisk π₀ πSafe ΔHat ℓ c x y tPlus =
      bumpedEmpRisk π₀ πSafe ΔHat ℓ c x y t₀ := by
    rw [bumpedEmpRisk_def, bumpedEmpRisk_def]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ hloss_eq i
  have htPlus_feas : tPlus ∈ feasibleGrid π₀ πSafe ΔHat ℓ c x y ε :=
    (mem_feasibleGrid_iff π₀ πSafe ΔHat ℓ c x y ε tPlus).mpr ⟨htPlus_grid, hbump_eq ▸ hlow⟩
  have ht₀_le_sel : t₀ ≤ selectThreshold π₀ πSafe ΔHat ℓ c x y ε :=
    ht₀_le.trans (le_selectThreshold_of_mem_feasibleGrid π₀ πSafe ΔHat ℓ c x y ε htPlus_feas)
  have hinf_above : ∀ τ ∈ thresholdGrid ΔHat x, t₁ ≤ τ →
      ε < bumpedEmpRisk π₀ πSafe ΔHat ℓ c x y τ := by
    intro τ _ hτ
    refine hhigh.trans_le ?_
    rw [bumpedEmpRisk_def, bumpedEmpRisk_def]
    refine div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) (by positivity)
    exact Finset.sum_le_sum fun i _ ↦
      violationLoss_monotone_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe (x i) (y i) hτ
  have hsel_lt_t₁ : selectThreshold π₀ πSafe ΔHat ℓ c x y ε < t₁ :=
    selectThreshold_lt_of_forall_infeasible π₀ πSafe ΔHat ℓ c x y ε ht₁_gt hinf_above
  have hsel_ne_top : selectThreshold π₀ πSafe ΔHat ℓ c x y ε ≠ ⊤ :=
    (hsel_lt_t₁.trans (ExtThreshold.ofReal_lt_top τ₂)).ne
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hsel_ne_top
  have hsel_eq : selectThreshold π₀ πSafe ΔHat ℓ c x y ε = ExtThreshold.ofReal r.1 := by
    rw [← hr, ofReal_coe_Icc r]
  have hr_ge : τ₁ ≤ r.1 := by
    by_contra hlt
    rw [not_le] at hlt
    have hlt_ext : ExtThreshold.ofReal r.1 < t₀ :=
      (ExtThreshold.ofReal_lt_ofReal_iff r.2.1 r.2.2 hτ₁0.le hτ₁1).mpr hlt
    exact (not_le.mpr hlt_ext) (hsel_eq ▸ ht₀_le_sel)
  have hr_lt : r.1 < τ₂ := by
    have hlt_ext : ExtThreshold.ofReal r.1 < ExtThreshold.ofReal τ₂ :=
      hsel_eq ▸ hsel_lt_t₁
    exact (ExtThreshold.ofReal_lt_ofReal_iff r.2.1 r.2.2 (hτ₁0.le.trans hτ12) hτ₂1.le).mp hlt_ext
  exact ⟨r, hsel_eq, hr_ge, hr_lt⟩

private theorem agreementProb_postProcessPolicy_ge {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X₀ : Ω → 𝒳) (π₀ πSafe : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (hΔHat01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | ΔHat (X₀ ω) < r} ≤
      agreementProb P X₀ π₀ (postProcessPolicy π₀ πSafe ΔHat (ExtThreshold.ofReal r)) := by
  rw [agreementProb_def]
  refine measureReal_mono fun ω hω ↦ ?_
  have hlt : ExtThreshold.ofReal (ΔHat (X₀ ω)) < ExtThreshold.ofReal r :=
    (ExtThreshold.ofReal_lt_ofReal_iff (hΔHat01 (X₀ ω)).1 (hΔHat01 (X₀ ω)).2 hr.1 hr.2).mpr hω
  change postProcessPolicy π₀ πSafe ΔHat (ExtThreshold.ofReal r) (X₀ ω) = π₀ (X₀ ω)
  rw [postProcessPolicy_of_lt π₀ πSafe ΔHat (ExtThreshold.ofReal r) (X₀ ω) hlt]

private theorem nonneg_of_local_lipschitz {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → 𝒳) (Δ : 𝒳 → ℝ) {τStar ρ L_J : ℝ} (hρ0 : 0 < ρ)
    (hLip : ∀ τ, |τ - τStar| ≤ ρ →
      |P.real {ω | Δ (X₀ ω) < τ} - P.real {ω | Δ (X₀ ω) < τStar}| ≤ L_J * |τ - τStar|) :
    0 ≤ L_J := by
  have h := hLip (τStar + ρ) (by simp [abs_of_pos hρ0])
  have hdiff : |(τStar + ρ) - τStar| = ρ := by
    rw [add_sub_cancel_left, abs_of_pos hρ0]
  rw [hdiff] at h
  have hnn : 0 ≤ L_J * ρ := (abs_nonneg _).trans h
  exact nonneg_of_mul_nonneg_left hnn hρ0

end Helpers

section MainTheorems

/-- **Near-optimality of exact-safe fallback post-processing** (`thm:near-opt`, Appendix C.3):
under exact safety of $\hat{\pi}_*$, i.i.d.\ sampling, an interior crossing $\tau^* \in (0, 1)$
with $R^*(\tau^*) = \varepsilon$, a local margin condition $|R^*(\tau) - R^*(\tau^*)| \ge
C_R |\tau - \tau^*|$, and local Lipschitzness of $\tau \mapsto \mathbb{P}(\Delta(X) < \tau)$ on
$|\tau - \tau^*| \le \rho$, on an event of calibration probability at least $1 - \delta$, whenever
$\nu_n(\delta) \le \rho$ the agreement shortfall positive part satisfies both
$(J^* - \mathbb{P}(\hat{\pi}(X; \hat{\tau}) = \pi_0(X)))_+ \le \eta_n(\delta)$ and the explicit
bound $C_4 \sqrt{\log(4/\delta)/n} + C_5 / (n + 1) + C_6 \varepsilon_\Delta$. -/
theorem near_optimality_exactSafe {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (π₀ πSafe : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) (hπSafe : Measurable πSafe)
    (ΔHat : 𝒳 → ℝ) (hΔHat : Measurable ΔHat) (hΔHat01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c ε : ℝ) (hsafe : IsExactSafe πSafe ℓ c)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {τStar C_R ρ L_J : ℝ} (hτStar : τStar ∈ Set.Ioo (0 : ℝ) 1)
    (hcross : oracleRiskCurve P (X 0) (Y 0) ℓ c π₀
      (oracleScore P (X 0) (Y 0) ℓ c π₀) τStar = ε)
    (hCR : 0 < C_R) (hρ0 : 0 < ρ) (hρ1 : ρ < min τStar (1 - τStar))
    (hmargin : ∀ τ, |τ - τStar| ≤ ρ →
      C_R * |τ - τStar| ≤
        |oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ (oracleScore P (X 0) (Y 0) ℓ c π₀) τ -
          oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ (oracleScore P (X 0) (Y 0) ℓ c π₀) τStar|)
    (hLip : ∀ τ, |τ - τStar| ≤ ρ →
      |P.real {ω | oracleScore P (X 0) (Y 0) ℓ c π₀ (X 0 ω) < τ} -
        P.real {ω | oracleScore P (X 0) (Y 0) ℓ c π₀ (X 0 ω) < τStar}| ≤
        L_J * |τ - τStar|) :
    let Δ := oracleScore P (X 0) (Y 0) ℓ c π₀
    let epsDelta := thresholdApproxError P (X 0) ΔHat Δ
    let JStar := populationOptimalValue P (X 0) (Y 0) ℓ c ε π₀
    let pHat : Ω → ℝ := fun ω ↦
      empBaseRate π₀ ℓ c (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω)
    let τHat : Ω → ExtThreshold := fun ω ↦
      selectThreshold π₀ πSafe ΔHat ℓ c
        (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε
    let ν : Ω → ℝ := fun ω ↦ nearOptNuN n C_R (pHat ω) δ epsDelta
    let η : Ω → ℝ := fun ω ↦ nearOptEtaN n L_J C_R (pHat ω) δ epsDelta
    JStar = P.real {ω | Δ (X 0 ω) < τStar} ∧
      1 - δ ≤ P.real {ω | ν ω ≤ ρ →
        posPart (JStar -
          agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe ΔHat (τHat ω))) ≤ η ω ∧
        posPart (JStar -
          agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe ΔHat (τHat ω))) ≤
          constC4 L_J C_R * Real.sqrt (Real.log (4 / δ) / n) +
            constC5 L_J C_R / (n + 1 : ℝ) + constC6 L_J C_R * epsDelta} := by
  intro Δ epsDelta JStar pHat τHat ν η
  have hJStar : JStar = P.real {ω | Δ (X 0 ω) < τStar} :=
    populationOptimalValue_eq_of_exactSafe_crossing P (hX 0) (hY 0) ℓ hℓ c ε hπ₀ hπSafe hsafe
      hτStar hcross
  refine ⟨hJStar, ?_⟩
  have hLJ : 0 ≤ L_J := nonneg_of_local_lipschitz P (X 0) Δ hρ0 hLip
  have heps0 : 0 ≤ epsDelta := thresholdApproxError_nonneg P (X 0) ΔHat Δ
  have hconc_prob := adaptive_concentration_exactSafe_nat P hn X hX Y hY hindep hident π₀ πSafe
    hπ₀ ΔHat hΔHat hΔHat01 ℓ hℓ c hsafe hδ0 hδ1
  refine hconc_prob.trans (measureReal_mono fun ω hω hν ↦ ?_)
  have hν_nonneg : 0 ≤ ν ω := nearOptNuN_nonneg n hCR (pHat ω) δ heps0
  have hρ_lt1 : ρ < τStar := lt_of_lt_of_le hρ1 (min_le_left _ _)
  have hρ_lt2 : ρ < 1 - τStar := lt_of_lt_of_le hρ1 (min_le_right _ _)
  let τ₁ : ℝ := τStar - ν ω
  let τ₂ : ℝ := τStar + ν ω
  have hτ₁_pos : 0 < τ₁ := by dsimp [τ₁]; linarith
  have hτ₂_lt1 : τ₂ < 1 := by dsimp [τ₂]; linarith
  have hτ12 : τ₁ ≤ τ₂ := by dsimp [τ₁, τ₂]; linarith
  have hτ₁_mem : τ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ₁_pos.le, (hτ12.trans hτ₂_lt1.le)⟩
  have hτ₂_mem : τ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ₁_pos.le.trans hτ12, hτ₂_lt1.le⟩
  have hdist₁ : |τ₁ - τStar| ≤ ρ := by
    dsimp [τ₁]
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hν_nonneg]
    exact hν
  have hdist₂ : |τ₂ - τStar| ≤ ρ := by
    dsimp [τ₂]
    rw [add_sub_cancel_left, abs_of_nonneg hν_nonneg]
    exact hν
  have hRstar_mono := oracleRiskCurve_mono P (X 0) (Y 0) ℓ c π₀ Δ
  have hRstar₁ : oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ Δ τ₁ ≤ ε - C_R * ν ω := by
    have hle : oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ Δ τ₁ ≤
        oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ Δ τStar := hRstar_mono (by dsimp [τ₁]; linarith)
    have hm := hmargin τ₁ hdist₁
    rw [show |τ₁ - τStar| = ν ω from by
      dsimp [τ₁]; rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hν_nonneg]] at hm
    rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hm
    linarith [hcross]
  have hRstar₂ : ε + C_R * ν ω ≤ oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ Δ τ₂ := by
    have hle : oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ Δ τStar ≤
        oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ Δ τ₂ := hRstar_mono (by dsimp [τ₂]; linarith)
    have hm := hmargin τ₂ hdist₂
    rw [show |τ₂ - τStar| = ν ω from by
      dsimp [τ₂]; rw [add_sub_cancel_left, abs_of_nonneg hν_nonneg]] at hm
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hm
    linarith [hcross]
  have hCRν : C_R * ν ω = nearOptEpsN n (pHat ω) δ epsDelta + 1 / (n + 1 : ℝ) := by
    change C_R * nearOptNuN n C_R (pHat ω) δ epsDelta = _
    rw [nearOptNuN_def]
    field_simp [hCR.ne']
  have hbump₁ := abs_bumpedEmpRisk_sub_oracleRiskCurve_le P hn (hX 0) (hY 0) hπ₀ πSafe
    hΔHat hΔHat01 Δ hℓ c hsafe (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω)
    (pHat ω) δ hω hτ₁_mem
  have hbump₂ := abs_bumpedEmpRisk_sub_oracleRiskCurve_le P hn (hX 0) (hY 0) hπ₀ πSafe
    hΔHat hΔHat01 Δ hℓ c hsafe (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω)
    (pHat ω) δ hω hτ₂_mem
  have hlow : bumpedEmpRisk π₀ πSafe ΔHat ℓ c
      (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) (ExtThreshold.ofReal τ₁) ≤ ε := by
    have h1 := (abs_le.mp hbump₁).2
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    linarith
  have hhigh : ε < bumpedEmpRisk π₀ πSafe ΔHat ℓ c
      (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) (ExtThreshold.ofReal τ₂) := by
    have h1 := (abs_le.mp hbump₂).1
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    linarith
  obtain ⟨r, hr_eq, hr_ge, hr_lt⟩ := selectThreshold_mem_Ico_of_bumpedEmpRisk π₀ πSafe ΔHat ℓ c ε
    hsafe (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) hτ₁_pos hτ12 hτ₂_lt1 hlow hhigh
  have hr_dist : |r.1 - τStar| ≤ ν ω := by
    rw [abs_sub_le_iff]
    dsimp [τ₁, τ₂] at hr_ge hr_lt
    exact ⟨by linarith, by linarith⟩
  have hagree_ge : P.real {ω' | ΔHat (X 0 ω') < r.1} ≤
      agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe ΔHat (τHat ω)) := by
    rw [show τHat ω = ExtThreshold.ofReal r.1 from hr_eq]
    exact agreementProb_postProcessPolicy_ge P (X 0) π₀ πSafe ΔHat hΔHat01 r.2
  have hLip_r : |P.real {ω' | Δ (X 0 ω') < r.1} - P.real {ω' | Δ (X 0 ω') < τStar}| ≤
      L_J * ν ω := by
    have h1 := hLip r.1 (hr_dist.trans hν)
    exact h1.trans (mul_le_mul_of_nonneg_left hr_dist hLJ)
  have happrox_r : |P.real {ω' | ΔHat (X 0 ω') < r.1} - P.real {ω' | Δ (X 0 ω') < r.1}| ≤
      epsDelta :=
    abs_measureReal_lt_sub_lt_le P (X 0) ΔHat Δ r.2
  have hshort_le :
      JStar - agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe ΔHat (τHat ω)) ≤ η ω := by
    have h1 : JStar - agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe ΔHat (τHat ω)) ≤
        P.real {ω' | Δ (X 0 ω') < τStar} - P.real {ω' | ΔHat (X 0 ω') < r.1} := by
      linarith [hJStar, hagree_ge]
    have h2 : P.real {ω' | Δ (X 0 ω') < τStar} - P.real {ω' | ΔHat (X 0 ω') < r.1} ≤
        |P.real {ω' | Δ (X 0 ω') < r.1} - P.real {ω' | Δ (X 0 ω') < τStar}| +
          |P.real {ω' | ΔHat (X 0 ω') < r.1} - P.real {ω' | Δ (X 0 ω') < r.1}| := by
      have ha := le_abs_self (P.real {ω' | Δ (X 0 ω') < τStar} - P.real {ω' | Δ (X 0 ω') < r.1})
      rw [abs_sub_comm] at ha
      have hb := le_abs_self (P.real {ω' | Δ (X 0 ω') < r.1} - P.real {ω' | ΔHat (X 0 ω') < r.1})
      rw [abs_sub_comm] at hb
      linarith
    have h3 : η ω = L_J * ν ω + epsDelta := nearOptEtaN_def n L_J C_R (pHat ω) δ epsDelta
    linarith
  have hη_nonneg : 0 ≤ η ω := nearOptEtaN_nonneg n hLJ hCR (pHat ω) δ heps0
  have hpos_le : posPart (JStar -
      agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe ΔHat (τHat ω))) ≤ η ω := by
    rw [posPart_def]
    exact max_le hη_nonneg hshort_le
  have hconst_le : η ω ≤ constC4 L_J C_R * Real.sqrt (Real.log (4 / δ) / n) +
      constC5 L_J C_R / (n + 1 : ℝ) + constC6 L_J C_R * epsDelta :=
    nearOptEtaN_le_const hn hLJ hCR (empBaseRate_le_one _ _ _ _ _) hδ0 hδ1.le epsDelta
  exact ⟨hpos_le, hpos_le.trans hconst_le⟩

private theorem eventually_sqrt_two_log_add_inv_le (C_R ρ δ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      C_R⁻¹ * (Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) + 2 / ((n : ℝ) + 1)) ≤ ρ / 2 := by
  have htend_inv1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htend_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (2 * Real.log (4 / δ)) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using htend_inv1.const_mul (2 * Real.log (4 / δ))
    have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * Real.log (4 / δ) * (n : ℝ)⁻¹))
        atTop (𝓝 (Real.sqrt 0)) := h1.sqrt
    simpa [div_eq_mul_inv] using h2
  have htend_inv2 : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using h1.const_mul 2
  have htend : Tendsto
      (fun n : ℕ ↦ C_R⁻¹ * (Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) + 2 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using (htend_sqrt.add htend_inv2).const_mul C_R⁻¹
  exact htend.eventually (ge_mem_nhds (by positivity : 0 < ρ / 2))

private theorem nearOptNuN_le_of_epsDelta_le {n : ℕ} (hn : 0 < n) {C_R pHat δ epsDelta ρ : ℝ}
    (hCR : 0 < C_R) (hp : pHat ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (heps : C_R⁻¹ * epsDelta ≤ ρ / 2)
    (hsmall : C_R⁻¹ * (Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) + 2 / ((n : ℝ) + 1)) ≤ ρ / 2) :
    nearOptNuN n C_R pHat δ epsDelta ≤ ρ := by
  have hadapt := adaptiveConcBound_le hn hp hδ0 hδ1
  have hfrac : (n : ℝ) / (n + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hadapt0 : 0 ≤ adaptiveConcBound n pHat δ := by
    rw [adaptiveConcBound_def]
    exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hnu : nearOptNuN n C_R pHat δ epsDelta ≤
      C_R⁻¹ * (Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) + 2 / ((n : ℝ) + 1)) +
        C_R⁻¹ * epsDelta := by
    rw [nearOptNuN_def, nearOptEpsN_def]
    have hm : (n : ℝ) / (n + 1 : ℝ) * adaptiveConcBound n pHat δ ≤
        Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) := by
      have hm1 : (n : ℝ) / (n + 1 : ℝ) * adaptiveConcBound n pHat δ ≤
          1 * adaptiveConcBound n pHat δ := mul_le_mul_of_nonneg_right hfrac hadapt0
      linarith
    have h2 : (2 : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
    have hmul : C_R⁻¹ * ((n : ℝ) / (n + 1 : ℝ) * adaptiveConcBound n pHat δ +
          1 / ((n : ℝ) + 1) + epsDelta + 1 / ((n : ℝ) + 1)) ≤
        C_R⁻¹ * (Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) + 2 / ((n : ℝ) + 1) + epsDelta) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hCR.le)
      linarith
    linarith
  linarith

/-- **Asymptotic near-optimality as $\varepsilon_\Delta \to 0$** (`thm:near-opt`, Appendix C.3):
along any sequence of measurable scores $\hat{\Delta}_n : \mathcal{X} \to [0, 1]$ with
$\varepsilon_{\Delta, n} \to 0$, for every $\delta \in (0, 1)$ and all sufficiently large $n$,
with probability at least $1 - \delta$ over the calibration sample, the agreement shortfall positive
part satisfies the finite-sample $C_4, C_5, C_6$ bound and hence is
$O(n^{-1/2}) + O(\varepsilon_{\Delta, n})$. -/
theorem near_optimality_exactSafe_asymptotic {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (π₀ πSafe : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) (hπSafe : Measurable πSafe)
    (ΔHat : ℕ → 𝒳 → ℝ) (hΔHat : ∀ n, Measurable (ΔHat n))
    (hΔHat01 : ∀ n x, ΔHat n x ∈ Set.Icc (0 : ℝ) 1)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c ε : ℝ) (hsafe : IsExactSafe πSafe ℓ c)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {τStar C_R ρ L_J : ℝ} (hτStar : τStar ∈ Set.Ioo (0 : ℝ) 1)
    (hcross : oracleRiskCurve P (X 0) (Y 0) ℓ c π₀
      (oracleScore P (X 0) (Y 0) ℓ c π₀) τStar = ε)
    (hCR : 0 < C_R) (hρ0 : 0 < ρ) (hρ1 : ρ < min τStar (1 - τStar))
    (hmargin : ∀ τ, |τ - τStar| ≤ ρ →
      C_R * |τ - τStar| ≤
        |oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ (oracleScore P (X 0) (Y 0) ℓ c π₀) τ -
          oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ (oracleScore P (X 0) (Y 0) ℓ c π₀) τStar|)
    (hLip : ∀ τ, |τ - τStar| ≤ ρ →
      |P.real {ω | oracleScore P (X 0) (Y 0) ℓ c π₀ (X 0 ω) < τ} -
        P.real {ω | oracleScore P (X 0) (Y 0) ℓ c π₀ (X 0 ω) < τStar}| ≤
        L_J * |τ - τStar|)
    (heps_tendsto : Tendsto (fun n ↦
      thresholdApproxError P (X 0) (ΔHat n) (oracleScore P (X 0) (Y 0) ℓ c π₀)) atTop (𝓝 0)) :
    let Δ := oracleScore P (X 0) (Y 0) ℓ c π₀
    let JStar := populationOptimalValue P (X 0) (Y 0) ℓ c ε π₀
    let τHat : (n : ℕ) → Ω → ExtThreshold := fun n ω ↦
      selectThreshold π₀ πSafe (ΔHat n) ℓ c
        (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε
    (∀ᶠ n : ℕ in Filter.atTop,
      1 - δ ≤ P.real {ω | posPart (JStar -
        agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe (ΔHat n) (τHat n ω))) ≤
          constC4 L_J C_R * Real.sqrt (Real.log (4 / δ) / n) +
            constC5 L_J C_R / (n + 1 : ℝ) +
            constC6 L_J C_R * thresholdApproxError P (X 0) (ΔHat n) Δ}) ∧
    (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in Filter.atTop,
      1 - δ ≤ P.real {ω | posPart (JStar -
        agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe (ΔHat n) (τHat n ω))) ≤
          A * (n : ℝ) ^ (-(1 / 2 : ℝ)) + B * thresholdApproxError P (X 0) (ΔHat n) Δ}) := by
  intro Δ JStar τHat
  have hLJ : 0 ≤ L_J := nonneg_of_local_lipschitz P (X 0) Δ hρ0 hLip
  have heps_mul :
      Tendsto (fun n ↦ C_R⁻¹ * thresholdApproxError P (X 0) (ΔHat n) Δ) atTop (𝓝 0) := by
    simpa using heps_tendsto.const_mul C_R⁻¹
  have hev_eps : ∀ᶠ n : ℕ in atTop,
      C_R⁻¹ * thresholdApproxError P (X 0) (ΔHat n) Δ ≤ ρ / 2 :=
    heps_mul.eventually (ge_mem_nhds (by positivity : 0 < ρ / 2))
  have hev_n : ∀ᶠ n : ℕ in atTop,
      C_R⁻¹ * (Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) + 2 / ((n : ℝ) + 1)) ≤ ρ / 2 :=
    eventually_sqrt_two_log_add_inv_le C_R ρ δ hρ0
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hev_rate : ∀ᶠ n : ℕ in Filter.atTop,
      1 - δ ≤ P.real {ω | posPart (JStar -
        agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe (ΔHat n) (τHat n ω))) ≤
          constC4 L_J C_R * Real.sqrt (Real.log (4 / δ) / n) +
            constC5 L_J C_R / (n + 1 : ℝ) +
            constC6 L_J C_R * thresholdApproxError P (X 0) (ΔHat n) Δ} := by
    filter_upwards [hev_pos, hev_eps, hev_n] with n hn heps hn_small
    have hmain := (near_optimality_exactSafe P hn X hX Y hY hindep hident π₀ πSafe hπ₀ hπSafe
      (ΔHat n) (hΔHat n) (hΔHat01 n) ℓ hℓ c ε hsafe hδ0 hδ1 hτStar hcross hCR hρ0 hρ1
      hmargin hLip).2
    refine hmain.trans (measureReal_mono fun ω hω ↦ ?_)
    have hp := empBaseRate_le_one π₀ ℓ c (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω)
    have hν := nearOptNuN_le_of_epsDelta_le hn hCR hp hδ0 hδ1.le heps hn_small
    exact (hω hν).2
  refine ⟨hev_rate, constC4 L_J C_R * Real.sqrt (Real.log (4 / δ)) + constC5 L_J C_R,
    constC6 L_J C_R, ?_, constC6_nonneg hLJ hCR, ?_⟩
  · exact add_nonneg (mul_nonneg (constC4_nonneg hLJ hCR) (Real.sqrt_nonneg _))
      (constC5_nonneg hLJ hCR)
  · filter_upwards [hev_pos, hev_rate] with n hn hprob
    refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow : Real.sqrt (Real.log (4 / δ) / (n : ℝ)) =
        Real.sqrt (Real.log (4 / δ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div (Real.log_nonneg (by rw [one_le_div hδ0]; linarith)),
        div_eq_mul_inv, Real.sqrt_eq_rpow (n : ℝ), Real.rpow_neg hn_pos.le]
    have hinv_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
        have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        rw [Real.sqrt_sq hn_pos.le] at h1
        linarith
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hle' : ((n : ℝ) + 1)⁻¹ ≤ (Real.sqrt (n : ℝ))⁻¹ :=
        inv_anti₀ hsq_pos hsq
      rw [one_div, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow (n : ℝ)]
      exact hle'
    have hC4 := constC4_nonneg hLJ hCR
    have hC5 := constC5_nonneg hLJ hCR
    have h5_le : constC5 L_J C_R / (n + 1 : ℝ) ≤
        constC5 L_J C_R * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hinv_le) hC5
    calc
      posPart (JStar -
          agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe (ΔHat n) (τHat n ω)))
          ≤ constC4 L_J C_R * Real.sqrt (Real.log (4 / δ) / (n : ℝ)) +
              constC5 L_J C_R / (n + 1 : ℝ) +
              constC6 L_J C_R * thresholdApproxError P (X 0) (ΔHat n) Δ := hω
      _ ≤ (constC4 L_J C_R * Real.sqrt (Real.log (4 / δ)) + constC5 L_J C_R) *
              (n : ℝ) ^ (-(1 / 2 : ℝ)) +
            constC6 L_J C_R * thresholdApproxError P (X 0) (ΔHat n) Δ := by
          rw [hpow]
          linarith

/-- **Near-optimality of exact-safe fallback post-processing (explicit-constant form)**
(`thm:near-opt-short`, Section 4.3): if $\varepsilon_\Delta \le C_R \rho / 2$, then for every
$\delta \in (0, 1)$ and all sufficiently large $n$, with probability at least $1 - \delta$ over
the calibration sample, the agreement shortfall positive part is at most
$C_4 \sqrt{\log(4/\delta)/n} + C_5 / (n + 1) + C_6 \varepsilon_\Delta$. -/
theorem near_optimality_exactSafe_short_explicit {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (π₀ πSafe : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) (hπSafe : Measurable πSafe)
    (ΔHat : 𝒳 → ℝ) (hΔHat : Measurable ΔHat) (hΔHat01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c ε : ℝ) (hsafe : IsExactSafe πSafe ℓ c)
    {τStar C_R ρ L_J : ℝ} (hτStar : τStar ∈ Set.Ioo (0 : ℝ) 1)
    (hcross : oracleRiskCurve P (X 0) (Y 0) ℓ c π₀
      (oracleScore P (X 0) (Y 0) ℓ c π₀) τStar = ε)
    (hCR : 0 < C_R) (hρ0 : 0 < ρ) (hρ1 : ρ < min τStar (1 - τStar))
    (hmargin : ∀ τ, |τ - τStar| ≤ ρ →
      C_R * |τ - τStar| ≤
        |oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ (oracleScore P (X 0) (Y 0) ℓ c π₀) τ -
          oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ (oracleScore P (X 0) (Y 0) ℓ c π₀) τStar|)
    (hLip : ∀ τ, |τ - τStar| ≤ ρ →
      |P.real {ω | oracleScore P (X 0) (Y 0) ℓ c π₀ (X 0 ω) < τ} -
        P.real {ω | oracleScore P (X 0) (Y 0) ℓ c π₀ (X 0 ω) < τStar}| ≤
        L_J * |τ - τStar|)
    (heps_small : thresholdApproxError P (X 0) ΔHat (oracleScore P (X 0) (Y 0) ℓ c π₀) ≤
      C_R * ρ / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let Δ := oracleScore P (X 0) (Y 0) ℓ c π₀
    let epsDelta := thresholdApproxError P (X 0) ΔHat Δ
    let JStar := populationOptimalValue P (X 0) (Y 0) ℓ c ε π₀
    let τHat : (n : ℕ) → Ω → ExtThreshold := fun n ω ↦
      selectThreshold π₀ πSafe ΔHat ℓ c
        (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε
    ∀ᶠ n : ℕ in Filter.atTop,
      1 - δ ≤ P.real {ω | posPart (JStar -
        agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe ΔHat (τHat n ω))) ≤
          constC4 L_J C_R * Real.sqrt (Real.log (4 / δ) / n) +
            constC5 L_J C_R / (n + 1 : ℝ) + constC6 L_J C_R * epsDelta} := by
  intro Δ epsDelta JStar τHat
  have heps_inv : C_R⁻¹ * epsDelta ≤ ρ / 2 := by
    have hmul := mul_le_mul_of_nonneg_left heps_small (inv_nonneg.mpr hCR.le)
    rwa [← mul_div_assoc, inv_mul_cancel_left₀ hCR.ne'] at hmul
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hev_n : ∀ᶠ n : ℕ in atTop,
      C_R⁻¹ * (Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) + 2 / ((n : ℝ) + 1)) ≤ ρ / 2 :=
    eventually_sqrt_two_log_add_inv_le C_R ρ δ hρ0
  filter_upwards [hev_pos, hev_n] with n hn hn_small
  have hmain := (near_optimality_exactSafe P hn X hX Y hY hindep hident π₀ πSafe hπ₀ hπSafe
    ΔHat hΔHat hΔHat01 ℓ hℓ c ε hsafe hδ0 hδ1 hτStar hcross hCR hρ0 hρ1 hmargin hLip).2
  refine hmain.trans (measureReal_mono fun ω hω ↦ ?_)
  have hp := empBaseRate_le_one π₀ ℓ c (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω)
  have hν := nearOptNuN_le_of_epsDelta_le hn hCR hp hδ0 hδ1.le heps_inv hn_small
  exact (hω hν).2

/-- **Near-optimality of exact-safe fallback post-processing** (`thm:near-opt-short`, Section 4.3):
under exact safety of $\hat{\pi}_*$, i.i.d.\ sampling, and the regularity conditions of Appendix
C.3, there exist constants $C_4, C_5, C_6 \ge 0$ independent of $n$ and $\delta$ (together with a
threshold $\varepsilon_0 > 0$) such that whenever $\varepsilon_\Delta \le \varepsilon_0$, for any
$\delta \in (0, 1)$ and all sufficiently large $n$, with probability at least $1 - \delta$ over the
calibration sample,
$(J^* - \mathbb{P}(\hat{\pi}(X; \hat{\tau}) = \pi_0(X)))_+ \le
C_4 \sqrt{\log(4/\delta)/n} + C_5 / (n + 1) + C_6 \varepsilon_\Delta$. -/
theorem near_optimality_exactSafe_short {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (π₀ πSafe : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) (hπSafe : Measurable πSafe)
    (ΔHat : 𝒳 → ℝ) (hΔHat : Measurable ΔHat) (hΔHat01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c ε : ℝ) (hsafe : IsExactSafe πSafe ℓ c)
    {τStar C_R ρ L_J : ℝ} (hτStar : τStar ∈ Set.Ioo (0 : ℝ) 1)
    (hcross : oracleRiskCurve P (X 0) (Y 0) ℓ c π₀
      (oracleScore P (X 0) (Y 0) ℓ c π₀) τStar = ε)
    (hCR : 0 < C_R) (hρ0 : 0 < ρ) (hρ1 : ρ < min τStar (1 - τStar))
    (hmargin : ∀ τ, |τ - τStar| ≤ ρ →
      C_R * |τ - τStar| ≤
        |oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ (oracleScore P (X 0) (Y 0) ℓ c π₀) τ -
          oracleRiskCurve P (X 0) (Y 0) ℓ c π₀ (oracleScore P (X 0) (Y 0) ℓ c π₀) τStar|)
    (hLip : ∀ τ, |τ - τStar| ≤ ρ →
      |P.real {ω | oracleScore P (X 0) (Y 0) ℓ c π₀ (X 0 ω) < τ} -
        P.real {ω | oracleScore P (X 0) (Y 0) ℓ c π₀ (X 0 ω) < τStar}| ≤
        L_J * |τ - τStar|) :
    ∃ C₄ C₅ C₆ ε₀ : ℝ, 0 ≤ C₄ ∧ 0 ≤ C₅ ∧ 0 ≤ C₆ ∧ 0 < ε₀ ∧
      (thresholdApproxError P (X 0) ΔHat (oracleScore P (X 0) (Y 0) ℓ c π₀) ≤ ε₀ →
        ∀ {δ : ℝ}, 0 < δ → δ < 1 →
          ∀ᶠ n : ℕ in Filter.atTop,
            1 - δ ≤ P.real {ω | posPart (populationOptimalValue P (X 0) (Y 0) ℓ c ε π₀ -
              agreementProb P (X 0) π₀ (postProcessPolicy π₀ πSafe ΔHat
                (selectThreshold π₀ πSafe ΔHat ℓ c
                  (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε))) ≤
              C₄ * Real.sqrt (Real.log (4 / δ) / n) + C₅ / (n + 1 : ℝ) +
                C₆ * thresholdApproxError P (X 0) ΔHat
                  (oracleScore P (X 0) (Y 0) ℓ c π₀)}) := by
  have hLJ : 0 ≤ L_J :=
    nonneg_of_local_lipschitz P (X 0) (oracleScore P (X 0) (Y 0) ℓ c π₀) hρ0 hLip
  refine ⟨constC4 L_J C_R, constC5 L_J C_R, constC6 L_J C_R, C_R * ρ / 2,
    constC4_nonneg hLJ hCR, constC5_nonneg hLJ hCR, constC6_nonneg hLJ hCR, by positivity,
    fun heps δ hδ0 hδ1 ↦ near_optimality_exactSafe_short_explicit P X hX Y hY hindep hident
      π₀ πSafe hπ₀ hπSafe ΔHat hΔHat hΔHat01 ℓ hℓ c ε hsafe hτStar hcross hCR hρ0 hρ1
      hmargin hLip heps hδ0 hδ1⟩

end MainTheorems

end

end Papers.arxiv_2605_06479
