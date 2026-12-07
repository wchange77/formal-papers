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
public import TauCeti.Probability.Exchangeability.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distribution-Free Conformal Risk Control with an Exact-Safe Fallback

This module formalizes the finite-sample conformal risk control guarantee for the calibration
algorithm when the fitted fallback policy is exact-safe (`IsExactSafe`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.06479».unbumpedFeasibleGrid`: the unbumped feasible threshold set on an
  augmented sample.
- `Papers.«arxiv-2605.06479».unbumpedThreshold`: the largest unbumped-feasible threshold
  $\hat{\tau}_{1:N}^{\circ}$.
- `Papers.«arxiv-2605.06479».measurable_violationLoss_selectThreshold`: measurability of the
  post-processed violation loss evaluated at the data-dependent calibrated threshold.
- `Papers.«arxiv-2605.06479».safe_policy_crc`: finite-sample distribution-free expectation bound
  $\mathbb{E}[L(Z_{n+1}; \hat{\tau})] \le \varepsilon$ under exchangeability and exact safety.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2605.06479v1`):

- Section 4.2 (`subsubsec:safe-policy`, `thm:safe-policy-crc`) and Appendix D.8
  (`sec:proof-thm-safe-policy`): `unbumpedFeasibleGrid`, `unbumpedThreshold`,
  `empRisk_selectThreshold_succAbove_le_of_isExactSafe`, `avg_looViolationLoss_le_of_isExactSafe`,
  `integral_looViolationLoss_eq`, and `safe_policy_crc`.
-/

@[expose] public section

namespace Papers.arxiv_2605_06479

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open TauCeti.Probability
open scoped ENNReal NNReal Topology

section UnbumpedCalibration

/-- Unbumped feasible grid
$\mathcal{F}_N^\circ := \{\tau \in \mathcal{T}_N : \hat{R}_N(\tau) \le \varepsilon\}$
on an $N$-point sample $(X, Y)$. -/
def unbumpedFeasibleGrid {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) (ε : ℝ) :
    Finset ExtThreshold :=
  (thresholdGrid ΔHat X).filter (fun τ ↦ empRisk π₀ πHat ΔHat ℓ c X Y τ ≤ ε)

theorem unbumpedFeasibleGrid_def {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) (ε : ℝ) :
    unbumpedFeasibleGrid π₀ πHat ΔHat ℓ c X Y ε =
      (thresholdGrid ΔHat X).filter (fun τ ↦ empRisk π₀ πHat ΔHat ℓ c X Y τ ≤ ε) :=
  rfl

@[simp]
theorem mem_unbumpedFeasibleGrid_iff {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) (ε : ℝ)
    (τ : ExtThreshold) :
    τ ∈ unbumpedFeasibleGrid π₀ πHat ΔHat ℓ c X Y ε ↔
      τ ∈ thresholdGrid ΔHat X ∧ empRisk π₀ πHat ΔHat ℓ c X Y τ ≤ ε :=
  Finset.mem_filter

@[simp]
theorem empRisk_zero_of_isExactSafe {𝒳 𝒴 𝒜 : Type*} (π₀ πSafe : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (hsafe : IsExactSafe πSafe ℓ c)
    {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) :
    empRisk π₀ πSafe ΔHat ℓ c X Y ExtThreshold.zero = 0 := by
  rw [empRisk_def]
  simp [violationLoss_zero_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe]

theorem zero_mem_unbumpedFeasibleGrid_of_isExactSafe {𝒳 𝒴 𝒜 : Type*} (π₀ πSafe : 𝒳 → 𝒜)
    (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ) (hε : 0 ≤ ε)
    (hsafe : IsExactSafe πSafe ℓ c) {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) :
    ExtThreshold.zero ∈ unbumpedFeasibleGrid π₀ πSafe ΔHat ℓ c X Y ε := by
  rw [mem_unbumpedFeasibleGrid_iff]
  exact ⟨zero_mem_thresholdGrid ΔHat X,
    by rw [empRisk_zero_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe X Y]; exact hε⟩

theorem unbumpedFeasibleGrid_nonempty_of_isExactSafe {𝒳 𝒴 𝒜 : Type*} (π₀ πSafe : 𝒳 → 𝒜)
    (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ) (hε : 0 ≤ ε)
    (hsafe : IsExactSafe πSafe ℓ c) {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) :
    (unbumpedFeasibleGrid π₀ πSafe ΔHat ℓ c X Y ε).Nonempty :=
  ⟨ExtThreshold.zero,
    zero_mem_unbumpedFeasibleGrid_of_isExactSafe π₀ πSafe ΔHat ℓ c ε hε hsafe X Y⟩

/-- Unbumped augmented threshold
$\hat{\tau}_{1:N}^{\circ} := \max \{\tau \in \mathcal{T}_N : \hat{R}_N(\tau) \le \varepsilon\}$,
defaulting to $0$ when the feasible set is empty. -/
def unbumpedThreshold {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) (ε : ℝ) :
    ExtThreshold :=
  if h : (unbumpedFeasibleGrid π₀ πHat ΔHat ℓ c X Y ε).Nonempty then
    (unbumpedFeasibleGrid π₀ πHat ΔHat ℓ c X Y ε).max' h
  else
    ExtThreshold.zero

theorem unbumpedThreshold_def {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) (ε : ℝ) :
    unbumpedThreshold π₀ πHat ΔHat ℓ c X Y ε =
      if h : (unbumpedFeasibleGrid π₀ πHat ΔHat ℓ c X Y ε).Nonempty then
        (unbumpedFeasibleGrid π₀ πHat ΔHat ℓ c X Y ε).max' h
      else
        ExtThreshold.zero :=
  rfl

theorem le_unbumpedThreshold_of_mem_unbumpedFeasibleGrid {𝒳 𝒴 𝒜 : Type*}
    (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) (ε : ℝ)
    {τ : ExtThreshold} (hτ : τ ∈ unbumpedFeasibleGrid π₀ πHat ΔHat ℓ c X Y ε) :
    τ ≤ unbumpedThreshold π₀ πHat ΔHat ℓ c X Y ε := by
  have hne : (unbumpedFeasibleGrid π₀ πHat ΔHat ℓ c X Y ε).Nonempty := ⟨τ, hτ⟩
  rw [unbumpedThreshold_def, dite_eq_left hne]
  exact Finset.le_max' _ τ hτ

theorem empRisk_unbumpedThreshold_le_of_isExactSafe {𝒳 𝒴 𝒜 : Type*}
    (π₀ πSafe : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    (hε : 0 ≤ ε) (hsafe : IsExactSafe πSafe ℓ c)
    {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) :
    empRisk π₀ πSafe ΔHat ℓ c X Y (unbumpedThreshold π₀ πSafe ΔHat ℓ c X Y ε) ≤ ε := by
  have hne :=
    unbumpedFeasibleGrid_nonempty_of_isExactSafe π₀ πSafe ΔHat ℓ c ε hε hsafe X Y
  rw [unbumpedThreshold_def, dite_eq_left hne]
  exact (mem_unbumpedFeasibleGrid_iff _ _ _ _ _ _ _ _ _).mp (Finset.max'_mem _ hne) |>.2

end UnbumpedCalibration

section LeaveOneOutDomination

theorem thresholdGrid_comp_succAbove_subset {𝒳 : Type*} (ΔHat : 𝒳 → ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (i : Fin (n + 1)) :
    thresholdGrid ΔHat (X ∘ i.succAbove) ⊆ thresholdGrid ΔHat X := by
  intro τ hτ
  rw [thresholdGrid_def] at hτ
  rcases Finset.mem_insert.mp hτ with rfl | hτ
  · exact zero_mem_thresholdGrid ΔHat X
  · rcases Finset.mem_insert.mp hτ with rfl | hτ
    · exact top_mem_thresholdGrid ΔHat X
    · rcases Finset.mem_image.mp hτ with ⟨k, _, rfl⟩
      exact ofReal_mem_thresholdGrid ΔHat X (i.succAbove k)

theorem empRisk_selectThreshold_succAbove_le_of_isExactSafe {𝒳 𝒴 𝒜 : Type*}
    (π₀ πSafe : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    (hε : 0 ≤ ε) (hsafe : IsExactSafe πSafe ℓ c)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) :
    empRisk π₀ πSafe ΔHat ℓ c X Y
      (selectThreshold π₀ πSafe ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε) ≤ ε := by
  set τ := selectThreshold π₀ πSafe ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε
  by_cases hne :
      (feasibleGrid π₀ πSafe ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε).Nonempty
  · have hbump : bumpedEmpRisk π₀ πSafe ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) τ ≤ ε :=
      bumpedEmpRisk_selectThreshold_le π₀ πSafe ΔHat ℓ c
        (X ∘ i.succAbove) (Y ∘ i.succAbove) ε hne
    rw [bumpedEmpRisk_def] at hbump
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsum_bump :
        (∑ k : Fin n,
          violationLoss π₀ πSafe ΔHat ℓ c τ (X (i.succAbove k)) (Y (i.succAbove k))) + 1 ≤
          ε * ((n : ℝ) + 1) :=
      (div_le_iff₀ hn_pos).mp hbump
    have hsplit := Fin.sum_univ_succAbove
      (fun j : Fin (n + 1) ↦ violationLoss π₀ πSafe ΔHat ℓ c τ (X j) (Y j)) i
    have hi_le : violationLoss π₀ πSafe ΔHat ℓ c τ (X i) (Y i) ≤ 1 :=
      violationLoss_le_one π₀ πSafe ΔHat ℓ c τ (X i) (Y i)
    have hsum_all :
        ∑ j : Fin (n + 1), violationLoss π₀ πSafe ΔHat ℓ c τ (X j) (Y j) ≤
          ε * ((n + 1 : ℕ) : ℝ) := by
      rw [hsplit]
      push_cast
      linarith
    rw [empRisk_def]
    exact (div_le_iff₀ (by positivity)).mpr hsum_all
  · have hτ_zero : τ = ExtThreshold.zero := by
      rw [show τ = selectThreshold π₀ πSafe ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε
        from rfl, selectThreshold_def, dite_eq_right hne]
    rw [hτ_zero, empRisk_zero_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe X Y]
    exact hε

theorem selectThreshold_succAbove_le_unbumpedThreshold {𝒳 𝒴 𝒜 : Type*}
    (π₀ πSafe : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    (hε : 0 ≤ ε) (hsafe : IsExactSafe πSafe ℓ c)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) :
    selectThreshold π₀ πSafe ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε ≤
      unbumpedThreshold π₀ πSafe ΔHat ℓ c X Y ε := by
  refine le_unbumpedThreshold_of_mem_unbumpedFeasibleGrid π₀ πSafe ΔHat ℓ c X Y ε ?_
  rw [mem_unbumpedFeasibleGrid_iff]
  refine ⟨thresholdGrid_comp_succAbove_subset ΔHat X i
    (selectThreshold_mem_thresholdGrid π₀ πSafe ΔHat ℓ c
      (X ∘ i.succAbove) (Y ∘ i.succAbove) ε), ?_⟩
  exact empRisk_selectThreshold_succAbove_le_of_isExactSafe
    π₀ πSafe ΔHat ℓ c ε hε hsafe X Y i

theorem sum_looViolationLoss_le_of_isExactSafe {𝒳 𝒴 𝒜 : Type*}
    (π₀ πSafe : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    (hε : 0 ≤ ε) (hsafe : IsExactSafe πSafe ℓ c)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) :
    (∑ i : Fin (n + 1),
      violationLoss π₀ πSafe ΔHat ℓ c
        (selectThreshold π₀ πSafe ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε)
        (X i) (Y i)) ≤
      ((n + 1 : ℕ) : ℝ) * ε := by
  set τ₀ := unbumpedThreshold π₀ πSafe ΔHat ℓ c X Y ε
  have hle_sum :
      (∑ i : Fin (n + 1),
        violationLoss π₀ πSafe ΔHat ℓ c
          (selectThreshold π₀ πSafe ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε)
          (X i) (Y i)) ≤
        ∑ i : Fin (n + 1), violationLoss π₀ πSafe ΔHat ℓ c τ₀ (X i) (Y i) :=
    Finset.sum_le_sum fun i _ ↦ violationLoss_monotone_of_isExactSafe
      π₀ πSafe ΔHat ℓ c hsafe (X i) (Y i)
      (selectThreshold_succAbove_le_unbumpedThreshold π₀ πSafe ΔHat ℓ c ε hε hsafe X Y i)
  have hτ₀_risk := empRisk_unbumpedThreshold_le_of_isExactSafe
    π₀ πSafe ΔHat ℓ c ε hε hsafe X Y
  rw [empRisk_def] at hτ₀_risk
  have hsum_τ₀ :
      ∑ i : Fin (n + 1), violationLoss π₀ πSafe ΔHat ℓ c τ₀ (X i) (Y i) ≤
        ε * ((n + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ (by positivity)).mp hτ₀_risk
  linarith

theorem avg_looViolationLoss_le_of_isExactSafe {𝒳 𝒴 𝒜 : Type*}
    (π₀ πSafe : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    (hε : 0 ≤ ε) (hsafe : IsExactSafe πSafe ℓ c)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) :
    (∑ i : Fin (n + 1),
      violationLoss π₀ πSafe ΔHat ℓ c
        (selectThreshold π₀ πSafe ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε)
        (X i) (Y i)) / ((n + 1 : ℕ) : ℝ) ≤ ε :=
  (div_le_iff₀ (by positivity)).mpr
    (mul_comm ((n + 1 : ℕ) : ℝ) ε ▸
      sum_looViolationLoss_le_of_isExactSafe π₀ πSafe ΔHat ℓ c ε hε hsafe X Y)

end LeaveOneOutDomination

section SelectThresholdMeasurability

private def candThresh {𝒳 : Type*} (ΔHat : 𝒳 → ℝ) {m : ℕ} (u : Fin m → 𝒳) :
    Fin m ⊕ Bool → ExtThreshold
  | Sum.inl i => ExtThreshold.ofReal (ΔHat (u i))
  | Sum.inr false => ExtThreshold.zero
  | Sum.inr true => ⊤

private theorem mem_thresholdGrid_iff_exists_candThresh {𝒳 : Type*} (ΔHat : 𝒳 → ℝ)
    {m : ℕ} (u : Fin m → 𝒳) (τ : ExtThreshold) :
    τ ∈ thresholdGrid ΔHat u ↔ ∃ r : Fin m ⊕ Bool, candThresh ΔHat u r = τ := by
  constructor
  · intro hτ
    rw [thresholdGrid_def] at hτ
    rcases Finset.mem_insert.mp hτ with rfl | hτ
    · exact ⟨Sum.inr false, rfl⟩
    · rcases Finset.mem_insert.mp hτ with rfl | hτ
      · exact ⟨Sum.inr true, rfl⟩
      · rcases Finset.mem_image.mp hτ with ⟨i, _, rfl⟩
        exact ⟨Sum.inl i, rfl⟩
  · rintro ⟨r, rfl⟩
    rcases r with i | ⟨_ | _⟩
    · exact ofReal_mem_thresholdGrid ΔHat u i
    · exact zero_mem_thresholdGrid ΔHat u
    · exact top_mem_thresholdGrid ΔHat u

private theorem measurableSet_ofReal_lt_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {g₁ g₂ : Ω → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    MeasurableSet {ω | ExtThreshold.ofReal (g₁ ω) < ExtThreshold.ofReal (g₂ ω)} := by
  have heq : {ω | ExtThreshold.ofReal (g₁ ω) < ExtThreshold.ofReal (g₂ ω)} =
      {ω | max (0 : ℝ) (min 1 (g₁ ω)) < max (0 : ℝ) (min 1 (g₂ ω))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ExtThreshold.ofReal_def, ExtThreshold.ofIcc_def,
      WithTop.coe_lt_coe, ← Subtype.coe_lt_coe, Set.coe_projIcc]
  rw [heq]
  exact measurableSet_lt (measurable_const.max (measurable_const.min hg₁))
    (measurable_const.max (measurable_const.min hg₂))

private theorem measurableSet_ofReal_lt_candThresh {Ω 𝒳 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {ΔHat : 𝒳 → ℝ} (hΔ : Measurable ΔHat) {m : ℕ}
    {U : Fin m → Ω → 𝒳} (hU : ∀ k, Measurable (U k))
    {g : Ω → ℝ} (hg : Measurable g) (r : Fin m ⊕ Bool) :
    MeasurableSet {ω | ExtThreshold.ofReal (g ω) < candThresh ΔHat (fun k ↦ U k ω) r} := by
  rcases r with i | ⟨_ | _⟩
  · exact measurableSet_ofReal_lt_ofReal hg (hΔ.comp (hU i))
  · rw [show {ω | ExtThreshold.ofReal (g ω) < candThresh ΔHat (fun k ↦ U k ω)
        (Sum.inr false)} = ∅ from by ext ω; simp [candThresh]]
    exact MeasurableSet.empty
  · rw [show {ω | ExtThreshold.ofReal (g ω) < candThresh ΔHat (fun k ↦ U k ω)
        (Sum.inr true)} = Set.univ from by ext ω; simp [candThresh]]
    exact MeasurableSet.univ

private theorem violationLoss_eq_ite_ofReal_lt {𝒳 𝒴 𝒜 : Type*}
    (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    (τ : ExtThreshold) (x : 𝒳) (y : 𝒴) :
    violationLoss π₀ πHat ΔHat ℓ c τ x y =
      if ExtThreshold.ofReal (ΔHat x) < τ then
        violationLoss π₀ πHat ΔHat ℓ c ⊤ x y
      else
        violationLoss π₀ πHat ΔHat ℓ c ExtThreshold.zero x y := by
  by_cases h : ExtThreshold.ofReal (ΔHat x) < τ
  · rw [ite_eq_left h, violationLoss_def, postProcessPolicy_of_lt π₀ πHat ΔHat τ x h,
      violationLoss_top]
  · rw [ite_eq_right h, violationLoss_def,
      postProcessPolicy_of_le π₀ πHat ΔHat τ x (not_lt.mp h), violationLoss_zero]

private theorem measurable_violationLoss_candThresh {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {π₀ πHat : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (hπHat : Measurable πHat)
    {ΔHat : 𝒳 → ℝ} (hΔ : Measurable ΔHat)
    {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ)
    {m : ℕ} {U : Fin m → Ω → 𝒳} (hU : ∀ k, Measurable (U k))
    {Zx : Ω → 𝒳} (hZx : Measurable Zx) {Zy : Ω → 𝒴} (hZy : Measurable Zy)
    (r : Fin m ⊕ Bool) :
    Measurable (fun ω ↦
      violationLoss π₀ πHat ΔHat ℓ c (candThresh ΔHat (fun k ↦ U k ω) r)
        (Zx ω) (Zy ω)) := by
  have heq : (fun ω ↦ violationLoss π₀ πHat ΔHat ℓ c
      (candThresh ΔHat (fun k ↦ U k ω) r) (Zx ω) (Zy ω)) =
      fun ω ↦ if ExtThreshold.ofReal (ΔHat (Zx ω)) < candThresh ΔHat (fun k ↦ U k ω) r then
        violationLoss π₀ πHat ΔHat ℓ c ⊤ (Zx ω) (Zy ω)
      else
        violationLoss π₀ πHat ΔHat ℓ c ExtThreshold.zero (Zx ω) (Zy ω) := by
    ext ω
    exact violationLoss_eq_ite_ofReal_lt π₀ πHat ΔHat ℓ c _ (Zx ω) (Zy ω)
  rw [heq]
  exact Measurable.ite
    (measurableSet_ofReal_lt_candThresh hΔ hU (hΔ.comp hZx) r)
    (measurable_violationLoss_apply hπ₀ hπHat hΔ hℓ c ⊤ hZx hZy)
    (measurable_violationLoss_apply hπ₀ hπHat hΔ hℓ c ExtThreshold.zero hZx hZy)

theorem measurableSet_ofReal_lt_selectThreshold {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {π₀ πHat : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (hπHat : Measurable πHat)
    {ΔHat : 𝒳 → ℝ} (hΔ : Measurable ΔHat)
    {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ)
    {m : ℕ} {U : Fin m → Ω → 𝒳} (hU : ∀ k, Measurable (U k))
    {V : Fin m → Ω → 𝒴} (hV : ∀ k, Measurable (V k))
    {g : Ω → ℝ} (hg : Measurable g) :
    MeasurableSet {ω | ExtThreshold.ofReal (g ω) <
      selectThreshold π₀ πHat ΔHat ℓ c (fun k ↦ U k ω) (fun k ↦ V k ω) ε} := by
  have hset :
      {ω | ExtThreshold.ofReal (g ω) <
        selectThreshold π₀ πHat ΔHat ℓ c (fun k ↦ U k ω) (fun k ↦ V k ω) ε} =
      ⋃ r : Fin m ⊕ Bool,
        ({ω | bumpedEmpRisk π₀ πHat ΔHat ℓ c (fun k ↦ U k ω) (fun k ↦ V k ω)
            (candThresh ΔHat (fun k ↦ U k ω) r) ≤ ε} ∩
          {ω | ExtThreshold.ofReal (g ω) < candThresh ΔHat (fun k ↦ U k ω) r}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hlt
      by_cases hne :
          (feasibleGrid π₀ πHat ΔHat ℓ c (fun k ↦ U k ω) (fun k ↦ V k ω) ε).Nonempty
      · have hmem : selectThreshold π₀ πHat ΔHat ℓ c (fun k ↦ U k ω) (fun k ↦ V k ω) ε ∈
            feasibleGrid π₀ πHat ΔHat ℓ c (fun k ↦ U k ω) (fun k ↦ V k ω) ε := by
          rw [selectThreshold_def, dite_eq_left hne]
          exact Finset.max'_mem _ hne
        obtain ⟨hgrid, hrisk⟩ := (mem_feasibleGrid_iff _ _ _ _ _ _ _ _ _).mp hmem
        obtain ⟨r, hr⟩ :=
          (mem_thresholdGrid_iff_exists_candThresh ΔHat (fun k ↦ U k ω) _).mp hgrid
        refine ⟨r, ?_, ?_⟩
        · simpa [hr] using hrisk
        · simpa [hr] using hlt
      · have hzero : selectThreshold π₀ πHat ΔHat ℓ c (fun k ↦ U k ω) (fun k ↦ V k ω) ε =
            ExtThreshold.zero := by
          rw [selectThreshold_def, dite_eq_right hne]
        rw [hzero] at hlt
        exact absurd hlt (ExtThreshold.not_ofReal_lt_zero (g ω))
    · rintro ⟨r, hrisk, hlt⟩
      have hmem : candThresh ΔHat (fun k ↦ U k ω) r ∈
          feasibleGrid π₀ πHat ΔHat ℓ c (fun k ↦ U k ω) (fun k ↦ V k ω) ε := by
        rw [mem_feasibleGrid_iff]
        exact ⟨(mem_thresholdGrid_iff_exists_candThresh ΔHat (fun k ↦ U k ω) _).mpr ⟨r, rfl⟩,
          hrisk⟩
      exact lt_of_lt_of_le hlt
        (le_selectThreshold_of_mem_feasibleGrid π₀ πHat ΔHat ℓ c _ _ ε hmem)
  rw [hset]
  refine MeasurableSet.iUnion fun r ↦ MeasurableSet.inter ?_
    (measurableSet_ofReal_lt_candThresh hΔ hU hg r)
  have hbump_meas : Measurable (fun ω ↦
      bumpedEmpRisk π₀ πHat ΔHat ℓ c (fun k ↦ U k ω) (fun k ↦ V k ω)
        (candThresh ΔHat (fun k ↦ U k ω) r)) := by
    simp_rw [bumpedEmpRisk_def]
    refine ((Finset.measurable_sum Finset.univ fun k _ ↦ ?_).add_const 1).div_const _
    exact measurable_violationLoss_candThresh hπ₀ hπHat hΔ hℓ c hU (hU k) (hV k) r
  exact measurableSet_le hbump_meas measurable_const

theorem measurable_violationLoss_selectThreshold {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {π₀ πHat : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (hπHat : Measurable πHat)
    {ΔHat : 𝒳 → ℝ} (hΔ : Measurable ΔHat)
    {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ)
    {m : ℕ} {U : Fin m → Ω → 𝒳} (hU : ∀ k, Measurable (U k))
    {V : Fin m → Ω → 𝒴} (hV : ∀ k, Measurable (V k))
    {Zx : Ω → 𝒳} (hZx : Measurable Zx) {Zy : Ω → 𝒴} (hZy : Measurable Zy) :
    Measurable (fun ω ↦
      violationLoss π₀ πHat ΔHat ℓ c
        (selectThreshold π₀ πHat ΔHat ℓ c (fun k ↦ U k ω) (fun k ↦ V k ω) ε)
        (Zx ω) (Zy ω)) := by
  have heq : (fun ω ↦ violationLoss π₀ πHat ΔHat ℓ c
      (selectThreshold π₀ πHat ΔHat ℓ c (fun k ↦ U k ω) (fun k ↦ V k ω) ε)
      (Zx ω) (Zy ω)) =
      fun ω ↦ if ExtThreshold.ofReal (ΔHat (Zx ω)) <
          selectThreshold π₀ πHat ΔHat ℓ c (fun k ↦ U k ω) (fun k ↦ V k ω) ε then
        violationLoss π₀ πHat ΔHat ℓ c ⊤ (Zx ω) (Zy ω)
      else
        violationLoss π₀ πHat ΔHat ℓ c ExtThreshold.zero (Zx ω) (Zy ω) := by
    ext ω
    exact violationLoss_eq_ite_ofReal_lt π₀ πHat ΔHat ℓ c _ (Zx ω) (Zy ω)
  rw [heq]
  exact Measurable.ite
    (measurableSet_ofReal_lt_selectThreshold hπ₀ hπHat hΔ hℓ c ε hU hV (hΔ.comp hZx))
    (measurable_violationLoss_apply hπ₀ hπHat hΔ hℓ c ⊤ hZx hZy)
    (measurable_violationLoss_apply hπ₀ hπHat hΔ hℓ c ExtThreshold.zero hZx hZy)

theorem integrable_violationLoss_selectThreshold {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P]
    {π₀ πHat : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (hπHat : Measurable πHat)
    {ΔHat : 𝒳 → ℝ} (hΔ : Measurable ΔHat)
    {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ)
    {m : ℕ} {U : Fin m → Ω → 𝒳} (hU : ∀ k, Measurable (U k))
    {V : Fin m → Ω → 𝒴} (hV : ∀ k, Measurable (V k))
    {Zx : Ω → 𝒳} (hZx : Measurable Zx) {Zy : Ω → 𝒴} (hZy : Measurable Zy) :
    Integrable (fun ω ↦
      violationLoss π₀ πHat ΔHat ℓ c
        (selectThreshold π₀ πHat ΔHat ℓ c (fun k ↦ U k ω) (fun k ↦ V k ω) ε)
        (Zx ω) (Zy ω)) P := by
  have hm := measurable_violationLoss_selectThreshold hπ₀ hπHat hΔ hℓ c ε hU hV hZx hZy
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (violationLoss_nonneg _ _ _ _ _ _ _ _)]
  exact violationLoss_le_one _ _ _ _ _ _ _ _

end SelectThresholdMeasurability

section ExchangeabilityAndRiskControl

private theorem exists_perm_comp_castSucc_eq_succAbove {n : ℕ} (i : Fin (n + 1)) :
    ∃ τ : Equiv.Perm (Fin n),
      (fun k : Fin n ↦ Equiv.swap i (Fin.last n) k.castSucc) = i.succAbove ∘ τ := by
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (Fin.last n)
  let S := {j : Fin (n + 1) // j ≠ i}
  have hf_mem : ∀ k : Fin n, σ k.castSucc ≠ i := by
    intro k hk
    have hlast : σ (Fin.last n) = i := Equiv.swap_apply_right i (Fin.last n)
    have hcast : k.castSucc = Fin.last n := σ.injective (hk.trans hlast.symm)
    exact (Fin.castSucc_lt_last k).ne hcast
  let f : Fin n → S := fun k ↦ ⟨σ k.castSucc, hf_mem k⟩
  let g : Fin n → S := fun k ↦ ⟨i.succAbove k, Fin.succAbove_ne i k⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Fin.castSucc_injective n (σ.injective (congrArg Subtype.val hab))
  have hg_inj : Function.Injective g := by
    intro a b hab
    exact Fin.succAbove_right_injective (congrArg Subtype.val hab)
  let ef : Fin n ≃ S := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by simp [S]⟩)
  let eg : Fin n ≃ S := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg_inj, by simp [S]⟩)
  refine ⟨ef.trans eg.symm, ?_⟩
  funext k
  have hk : g ((ef.trans eg.symm) k) = f k := by
    change eg (eg.symm (ef k)) = ef k
    exact eg.apply_symm_apply (ef k)
  exact (congrArg Subtype.val hk).symm

private def lastLossSample {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ) {n : ℕ} (w : Fin (n + 1) → 𝒳 × 𝒴) : ℝ :=
  violationLoss π₀ πHat ΔHat ℓ c
    (selectThreshold π₀ πHat ΔHat ℓ c
      (fun k : Fin n ↦ (w k.castSucc).1) (fun k : Fin n ↦ (w k.castSucc).2) ε)
    (w (Fin.last n)).1 (w (Fin.last n)).2

private theorem lastLossSample_comp_swap {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ) {n : ℕ} (i : Fin (n + 1)) (w : Fin (n + 1) → 𝒳 × 𝒴) :
    lastLossSample π₀ πHat ΔHat ℓ c ε (w ∘ Equiv.swap i (Fin.last n)) =
      violationLoss π₀ πHat ΔHat ℓ c
        (selectThreshold π₀ πHat ΔHat ℓ c
          (fun k : Fin n ↦ (w (i.succAbove k)).1)
          (fun k : Fin n ↦ (w (i.succAbove k)).2) ε)
        (w i).1 (w i).2 := by
  obtain ⟨τ, hτ⟩ := exists_perm_comp_castSucc_eq_succAbove i
  have h1 : (fun k : Fin n ↦ (w (Equiv.swap i (Fin.last n) k.castSucc)).1) =
      (fun k : Fin n ↦ (w (i.succAbove k)).1) ∘ τ :=
    funext fun k ↦ congrArg (fun j ↦ (w j).1) (congrFun hτ k)
  have h2 : (fun k : Fin n ↦ (w (Equiv.swap i (Fin.last n) k.castSucc)).2) =
      (fun k : Fin n ↦ (w (i.succAbove k)).2) ∘ τ :=
    funext fun k ↦ congrArg (fun j ↦ (w j).2) (congrFun hτ k)
  simp only [lastLossSample, Function.comp_apply, Equiv.swap_apply_right, h1, h2,
    selectThreshold_comp_perm]

private theorem measurable_lastLossSample {𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜]
    {π₀ πHat : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (hπHat : Measurable πHat)
    {ΔHat : 𝒳 → ℝ} (hΔ : Measurable ΔHat)
    {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ) (n : ℕ) :
    Measurable (lastLossSample π₀ πHat ΔHat ℓ c ε (n := n)) := by
  refine measurable_violationLoss_selectThreshold hπ₀ hπHat hΔ hℓ c ε
    (U := fun k : Fin n ↦ fun w : Fin (n + 1) → 𝒳 × 𝒴 ↦ (w k.castSucc).1)
    (fun k ↦ measurable_fst.comp (measurable_pi_apply k.castSucc))
    (V := fun k : Fin n ↦ fun w : Fin (n + 1) → 𝒳 × 𝒴 ↦ (w k.castSucc).2)
    (fun k ↦ measurable_snd.comp (measurable_pi_apply k.castSucc))
    (measurable_fst.comp (measurable_pi_apply (Fin.last n)))
    (measurable_snd.comp (measurable_pi_apply (Fin.last n)))

theorem integral_looViolationLoss_eq {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) (n : ℕ)
    (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hexch : TauCeti.Probability.ExchangeableAt P (fun i ω ↦ (X i ω, Y i ω)) (n + 1))
    (π₀ πHat : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) (hπHat : Measurable πHat)
    (ΔHat : 𝒳 → ℝ) (hΔ : Measurable ΔHat)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ) (i : Fin (n + 1)) :
    ∫ ω, violationLoss π₀ πHat ΔHat ℓ c
        (selectThreshold π₀ πHat ΔHat ℓ c
          (fun k : Fin n ↦ X (i.succAbove k).val ω)
          (fun k : Fin n ↦ Y (i.succAbove k).val ω) ε)
        (X i.val ω) (Y i.val ω) ∂P =
      ∫ ω, violationLoss π₀ πHat ΔHat ℓ c
        (selectThreshold π₀ πHat ΔHat ℓ c
          (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε)
        (X n ω) (Y n ω) ∂P := by
  let Z : ℕ → Ω → 𝒳 × 𝒴 := fun j ω ↦ (X j ω, Y j ω)
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (Fin.last n)
  let Φ : Ω → Fin (n + 1) → 𝒳 × 𝒴 := fun ω j ↦ Z (σ j).val ω
  let Ψ : Ω → Fin (n + 1) → 𝒳 × 𝒴 := fun ω j ↦ Z j.val ω
  have hZ : ∀ j, Measurable (Z j) := fun j ↦ (hX j).prodMk (hY j)
  have hΦ : Measurable Φ := Measurable.of_eval fun j ↦ hZ (σ j).val
  have hΨ : Measurable Ψ := Measurable.of_eval fun j ↦ hZ j.val
  have hlaw : P.map Φ = P.map Ψ := by
    simpa [Φ, Ψ, blockLaw_def, prefixLaw_def] using hexch.permute σ
  have hf_meas : Measurable (lastLossSample π₀ πHat ΔHat ℓ c ε (n := n)) :=
    measurable_lastLossSample hπ₀ hπHat hΔ hℓ c ε n
  have hmapΦ :
      ∫ ω, lastLossSample π₀ πHat ΔHat ℓ c ε (Φ ω) ∂P =
        ∫ w, lastLossSample π₀ πHat ΔHat ℓ c ε w ∂(P.map Φ) :=
    (integral_map hΦ.aemeasurable hf_meas.aestronglyMeasurable).symm
  have hmapΨ :
      ∫ ω, lastLossSample π₀ πHat ΔHat ℓ c ε (Ψ ω) ∂P =
        ∫ w, lastLossSample π₀ πHat ΔHat ℓ c ε w ∂(P.map Ψ) :=
    (integral_map hΨ.aemeasurable hf_meas.aestronglyMeasurable).symm
  have hEqInt :
      ∫ ω, lastLossSample π₀ πHat ΔHat ℓ c ε (Φ ω) ∂P =
        ∫ ω, lastLossSample π₀ πHat ΔHat ℓ c ε (Ψ ω) ∂P := by
    rw [hmapΦ, hmapΨ, hlaw]
  have hLHS : (fun ω ↦ lastLossSample π₀ πHat ΔHat ℓ c ε (Φ ω)) =
      fun ω ↦ violationLoss π₀ πHat ΔHat ℓ c
        (selectThreshold π₀ πHat ΔHat ℓ c
          (fun k : Fin n ↦ X (i.succAbove k).val ω)
          (fun k : Fin n ↦ Y (i.succAbove k).val ω) ε)
        (X i.val ω) (Y i.val ω) := by
    ext ω
    change lastLossSample π₀ πHat ΔHat ℓ c ε ((fun j ↦ Z j.val ω) ∘ σ) = _
    rw [lastLossSample_comp_swap]
  have hRHS : (fun ω ↦ lastLossSample π₀ πHat ΔHat ℓ c ε (Ψ ω)) =
      fun ω ↦ violationLoss π₀ πHat ΔHat ℓ c
        (selectThreshold π₀ πHat ΔHat ℓ c
          (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε)
        (X n ω) (Y n ω) := by
    ext ω
    simp [lastLossSample, Ψ, Z]
  rw [← hLHS, ← hRHS]
  exact hEqInt

theorem integral_violationLoss_selectThreshold_eq_avg {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] (n : ℕ)
    (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hexch : TauCeti.Probability.ExchangeableAt P (fun i ω ↦ (X i ω, Y i ω)) (n + 1))
    (π₀ πHat : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) (hπHat : Measurable πHat)
    (ΔHat : 𝒳 → ℝ) (hΔ : Measurable ΔHat)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c ε : ℝ) :
    ∫ ω, violationLoss π₀ πHat ΔHat ℓ c
        (selectThreshold π₀ πHat ΔHat ℓ c
          (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε)
        (X n ω) (Y n ω) ∂P =
      ∫ ω, ((∑ i : Fin (n + 1),
        violationLoss π₀ πHat ΔHat ℓ c
          (selectThreshold π₀ πHat ΔHat ℓ c
            (fun k : Fin n ↦ X (i.succAbove k).val ω)
            (fun k : Fin n ↦ Y (i.succAbove k).val ω) ε)
          (X i.val ω) (Y i.val ω)) / ((n + 1 : ℕ) : ℝ)) ∂P := by
  have hint : ∀ i : Fin (n + 1),
      Integrable (fun ω ↦ violationLoss π₀ πHat ΔHat ℓ c
        (selectThreshold π₀ πHat ΔHat ℓ c
          (fun k : Fin n ↦ X (i.succAbove k).val ω)
          (fun k : Fin n ↦ Y (i.succAbove k).val ω) ε)
        (X i.val ω) (Y i.val ω)) P := fun i ↦
    integrable_violationLoss_selectThreshold P hπ₀ hπHat hΔ hℓ c ε
      (fun k ↦ hX (i.succAbove k).val) (fun k ↦ hY (i.succAbove k).val)
      (hX i.val) (hY i.val)
  have hsum_eq :
      ∑ i : Fin (n + 1),
        ∫ ω, violationLoss π₀ πHat ΔHat ℓ c
          (selectThreshold π₀ πHat ΔHat ℓ c
            (fun k : Fin n ↦ X (i.succAbove k).val ω)
            (fun k : Fin n ↦ Y (i.succAbove k).val ω) ε)
          (X i.val ω) (Y i.val ω) ∂P =
        ((n + 1 : ℕ) : ℝ) *
          ∫ ω, violationLoss π₀ πHat ΔHat ℓ c
            (selectThreshold π₀ πHat ΔHat ℓ c
              (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε)
            (X n ω) (Y n ω) ∂P := by
    simp_rw [integral_looViolationLoss_eq P n X hX Y hY hexch π₀ πHat hπ₀ hπHat ΔHat hΔ ℓ hℓ c ε,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [integral_div, integral_finsetSum Finset.univ (fun i _ ↦ hint i), hsum_eq]
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Finite-sample distribution-free conformal risk control with an exact-safe fallback policy:
for exchangeable observations $(X_1, Y_1), \dots, (X_{n+1}, Y_{n+1})$ and an exact-safe fallback
$\pi_{\mathrm{safe}}$, the calibrated threshold $\hat{\tau}$ selected on the first $n$
observations controls the expected test violation loss at level $\varepsilon$. -/
theorem safe_policy_crc {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hexch : TauCeti.Probability.ExchangeableAt P (fun i ω ↦ (X i ω, Y i ω)) (n + 1))
    (π₀ πSafe : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) (hπSafe : Measurable πSafe)
    (ΔHat : 𝒳 → ℝ) (hΔ : Measurable ΔHat)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c ε : ℝ) (hε : 0 ≤ ε) (hsafe : IsExactSafe πSafe ℓ c) :
    ∫ ω, violationLoss π₀ πSafe ΔHat ℓ c
        (selectThreshold π₀ πSafe ΔHat ℓ c
          (fun k : Fin n ↦ X k.val ω) (fun k : Fin n ↦ Y k.val ω) ε)
        (X n ω) (Y n ω) ∂P ≤ ε := by
  rw [integral_violationLoss_selectThreshold_eq_avg
    P n X hX Y hY hexch π₀ πSafe hπ₀ hπSafe ΔHat hΔ ℓ hℓ c ε]
  have hint_avg :
      Integrable (fun ω ↦ (∑ i : Fin (n + 1),
        violationLoss π₀ πSafe ΔHat ℓ c
          (selectThreshold π₀ πSafe ΔHat ℓ c
            (fun k : Fin n ↦ X (i.succAbove k).val ω)
            (fun k : Fin n ↦ Y (i.succAbove k).val ω) ε)
          (X i.val ω) (Y i.val ω)) / ((n + 1 : ℕ) : ℝ)) P := by
    refine Integrable.div_const (integrable_finsetSum Finset.univ fun i _ ↦ ?_) _
    exact integrable_violationLoss_selectThreshold P hπ₀ hπSafe hΔ hℓ c ε
      (fun k ↦ hX (i.succAbove k).val) (fun k ↦ hY (i.succAbove k).val)
      (hX i.val) (hY i.val)
  have hle_pt : ∀ ω, (∑ i : Fin (n + 1),
      violationLoss π₀ πSafe ΔHat ℓ c
        (selectThreshold π₀ πSafe ΔHat ℓ c
          (fun k : Fin n ↦ X (i.succAbove k).val ω)
          (fun k : Fin n ↦ Y (i.succAbove k).val ω) ε)
        (X i.val ω) (Y i.val ω)) / ((n + 1 : ℕ) : ℝ) ≤ ε := fun ω ↦
    avg_looViolationLoss_le_of_isExactSafe π₀ πSafe ΔHat ℓ c ε hε hsafe
      (fun j : Fin (n + 1) ↦ X j.val ω) (fun j : Fin (n + 1) ↦ Y j.val ω)
  calc
    ∫ ω, (∑ i : Fin (n + 1),
        violationLoss π₀ πSafe ΔHat ℓ c
          (selectThreshold π₀ πSafe ΔHat ℓ c
            (fun k : Fin n ↦ X (i.succAbove k).val ω)
            (fun k : Fin n ↦ Y (i.succAbove k).val ω) ε)
          (X i.val ω) (Y i.val ω)) / ((n + 1 : ℕ) : ℝ) ∂P
      ≤ ∫ _, ε ∂P := integral_mono hint_avg (integrable_const ε) hle_pt
    _ = ε := by simp

end ExchangeabilityAndRiskControl

end

end Papers.arxiv_2605_06479
