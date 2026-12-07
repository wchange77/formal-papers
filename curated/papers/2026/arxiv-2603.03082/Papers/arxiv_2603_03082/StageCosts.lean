module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Maxwell Fitzsimmons, Jun
   Liu, "Safe and Robust Domains of Attraction for Discrete-Time Systems: A Set-Based
   Characterization and Certifiable Neural Network Estimation", arXiv:2603.03082 (v1),
   https://arxiv.org/abs/2603.03082v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2603_03082.DomainOfAttraction

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Admissible Stage Costs and Set-Valued Value Function Definitions

This module formalizes the admissible target-distance stage cost $\alpha$, the safe-set barrier
stage cost $\gamma$ and its explicit sublevel, unconstrained, maximum-constraint, and superposition
constructions, the combined compact-set stage cost $\Psi$, and the set-valued value functions
$\mathcal{V}$ and $\mathcal{W} = 1 - \exp(-\mathcal{V})$ from the opening of Section V of Serry,
Fitzsimmons, and Liu (`arXiv:2603.03082v1`) in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_03082.IsAdmissibleAlpha`, `canonicalAlpha`,
  `isAdmissibleAlpha_canonicalAlpha`: admissible target-distance stage costs
  $\alpha : E \to \mathbb{R}$, their compact-supremum comparison bounds and positive definiteness,
  and the canonical choice $\alpha(x) = \mathrm{dist}(x, \mathcal{A})^p$.
- `Papers.arxiv_2603_03082.IsAdmissibleGamma`, `supGamma`, `strictSublevelSafeSet`,
  `sublevelGamma`, `isAdmissibleGamma_sublevelGamma`, `univGamma`, `isAdmissibleGamma_univGamma`,
  `maxConstraintFn`, `isAdmissibleGamma_sublevelGamma_maxConstraintFn`, `superpositionGamma`,
  `isAdmissibleGamma_superpositionGamma`: admissible safe-set barrier stage costs
  $\gamma : E \to [0, \infty]$ and their explicit barrier constructions (reusing
  `NeuralNetwork.relu` from `PaperLib.NumericalAnalysis.NeuralNetwork.Operations`).
- `Papers.arxiv_2603_03082.stageCostPsi`, `stageCostPsiReal`, `valueV`, `valueVReal`, `valueW`:
  combined compact-set stage costs and infinite-horizon set-valued value functions $\mathcal{V}$
  and $\mathcal{W}$.

## Source correspondence

- `\label{eq:AlphaBounds}`, `\label{rem:Alpha}`: `IsAdmissibleAlpha`, `canonicalAlpha`,
  `isAdmissibleAlpha_canonicalAlpha`.
- `\label{eq:GammaBound}`,
  `\label{rem:Superposition}`: `IsAdmissibleGamma`, `supGamma`, `NeuralNetwork.relu`,
  `strictSublevelSafeSet`, `sublevelGamma`, `isAdmissibleGamma_sublevelGamma`, `univGamma`,
  `isAdmissibleGamma_univGamma`, `maxConstraintFn`,
  `isAdmissibleGamma_sublevelGamma_maxConstraintFn`, `superpositionGamma`,
  `isAdmissibleGamma_superpositionGamma`.
- `\label{eq:Lyapunov1}`, `\label{eq:Psi}`: `stageCostPsi`,
  `stageCostPsiReal`, `valueV`, `valueVReal`, `valueW`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Pointwise Topology ENNReal

namespace Papers.arxiv_2603_03082

/-! ### Stage Cost $\alpha$ and Canonical Target-Distance Construction -/

section StageCostAlpha

/-- Admissibility predicate for a target-distance stage cost $\alpha : E \to \mathbb{R}$ relative
to a target set `A` and stability exponent `p`: $\alpha$ is continuous and satisfies
$\underline{\alpha} \mathrm{dist}(x, A)^{\bar p} \le \alpha(x) \le
\overline{\alpha} \mathrm{dist}(x, A)^{\bar p}$ for some $0 < \underline{\alpha}$,
$0 < \overline{\alpha}$, and $p \le \bar p$. -/
def IsAdmissibleAlpha {E : Type*} [PseudoMetricSpace E] (A : Set E) (p : ℝ) (α : E → ℝ) : Prop :=
  Continuous α ∧
    ∃ alphaLower > 0, ∃ alphaUpper > 0, ∃ pBar ≥ p,
      (∀ x : E, alphaLower * (Metric.infDist x A) ^ pBar ≤ α x) ∧
      (∀ x : E, α x ≤ alphaUpper * (Metric.infDist x A) ^ pBar)

theorem isAdmissibleAlpha_def {E : Type*} [PseudoMetricSpace E] (A : Set E) (p : ℝ) (α : E → ℝ) :
    IsAdmissibleAlpha A p α ↔
      Continuous α ∧
        ∃ alphaLower > 0, ∃ alphaUpper > 0, ∃ pBar ≥ p,
          (∀ x : E, alphaLower * (Metric.infDist x A) ^ pBar ≤ α x) ∧
          (∀ x : E, α x ≤ alphaUpper * (Metric.infDist x A) ^ pBar) := by
  exact Iff.rfl

namespace IsAdmissibleAlpha

section PseudoMetric

variable {E : Type*} [PseudoMetricSpace E] {A : Set E} {p : ℝ} {α : E → ℝ}

/-- Continuity of an admissible stage cost `α`. -/
theorem continuous_alpha (hα : IsAdmissibleAlpha A p α) : Continuous α := by
  exact hα.1

/-- An admissible stage cost `α` is everywhere nonnegative. -/
theorem alpha_nonneg (hα : IsAdmissibleAlpha A p α) (x : E) : 0 ≤ α x := by
  obtain ⟨_, ⟨c₁, hc₁, _, _, pBar, _, hlow, _⟩⟩ := hα
  exact (mul_nonneg hc₁.le (Real.rpow_nonneg Metric.infDist_nonneg pBar)).trans (hlow x)

/-- Compact-supremum comparison bounds for an admissible stage cost `α` when `0 < p`: there exist
`alphaLower > 0`, `alphaUpper > 0`, and `pBar ≥ p` bounding `supOnCompact α X` from below and above
in terms of `Metric.directedHausdorffDist (X : Set E) A ^ pBar`. -/
theorem exists_supOnCompact_bounds (hα : IsAdmissibleAlpha A p α) (hp : 0 < p) :
    ∃ alphaLower > 0, ∃ alphaUpper > 0, ∃ pBar ≥ p,
      (∀ X : TopologicalSpace.NonemptyCompacts E,
        alphaLower * (Metric.directedHausdorffDist (X : Set E) A) ^ pBar ≤ supOnCompact α X) ∧
      (∀ X : TopologicalSpace.NonemptyCompacts E,
        supOnCompact α X ≤
          alphaUpper * (Metric.directedHausdorffDist (X : Set E) A) ^ pBar) := by
  obtain ⟨hcont, c₁, hc₁, c₂, hc₂, pBar, hpBar, hlow, hup⟩ := hα
  have hpBar_nonneg : 0 ≤ pBar := (hp.trans_le hpBar).le
  refine ⟨c₁, hc₁, c₂, hc₂, pBar, hpBar, ?_, ?_⟩
  · intro X
    have hcont_dist : ContinuousOn (fun x : E ↦ Metric.infDist x A) (X : Set E) :=
      (Metric.continuous_infDist_pt A).continuousOn
    obtain ⟨x, hx, hx_eq⟩ := exists_mem_eq_supOnCompact hcont_dist
    rw [supOnCompact_infDist_eq_directedHausdorffDist] at hx_eq
    rw [← hx_eq]
    exact (hlow x).trans (le_supOnCompact hcont.continuousOn hx)
  · intro X
    rw [supOnCompact_le_iff hcont.continuousOn]
    intro x hx
    refine (hup x).trans (mul_le_mul_of_nonneg_left ?_ hc₂.le)
    exact Real.rpow_le_rpow Metric.infDist_nonneg
      (Metric.infDist_le_directedHausdorffDist X.isCompact hx) hpBar_nonneg

/-- Nonnegativity of `supOnCompact α X` for any nonempty compact set `X`. -/
theorem supOnCompact_nonneg (hα : IsAdmissibleAlpha A p α)
    (X : TopologicalSpace.NonemptyCompacts E) : 0 ≤ supOnCompact α X := by
  obtain ⟨x, hx⟩ := X.nonempty
  exact (hα.alpha_nonneg x).trans (le_supOnCompact hα.continuous_alpha.continuousOn hx)

end PseudoMetric

section Metric

variable {E : Type*} [MetricSpace E] {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ} {α : E → ℝ}

/-- For a nonempty compact target set `A` and `0 < p`, `α x = 0` holds if and only if
`x ∈ (A : Set E)`. -/
theorem alpha_eq_zero_iff_mem (hα : IsAdmissibleAlpha (A : Set E) p α) (hp : 0 < p) {x : E} :
    α x = 0 ↔ x ∈ (A : Set E) := by
  have ⟨_, c₁, hc₁, c₂, _, pBar, hpBar_ge, hlow, hup⟩ := hα
  have hpBar : 0 < pBar := hp.trans_le hpBar_ge
  constructor
  · intro h0
    have hle : c₁ * (Metric.infDist x (A : Set E)) ^ pBar ≤ 0 := h0 ▸ hlow x
    have hrpow_nonneg : 0 ≤ (Metric.infDist x (A : Set E)) ^ pBar :=
      Real.rpow_nonneg Metric.infDist_nonneg pBar
    have hrpow_zero : (Metric.infDist x (A : Set E)) ^ pBar = 0 := by nlinarith
    have hdist_zero : Metric.infDist x (A : Set E) = 0 :=
      (Real.rpow_eq_zero Metric.infDist_nonneg hpBar.ne').mp hrpow_zero
    exact (A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty).mpr hdist_zero
  · intro hx
    have hdist_zero : Metric.infDist x (A : Set E) = 0 := Metric.infDist_zero_of_mem hx
    have hle : α x ≤ 0 := by
      calc
        α x ≤ c₂ * (Metric.infDist x (A : Set E)) ^ pBar := hup x
        _ = 0 := by rw [hdist_zero, Real.zero_rpow hpBar.ne', mul_zero]
    exact le_antisymm hle (hα.alpha_nonneg x)

/-- For a nonempty compact target set `A` and `0 < p`, `0 < α x` holds if and only if
`x ∉ (A : Set E)`. -/
theorem alpha_pos_iff_not_mem (hα : IsAdmissibleAlpha (A : Set E) p α) (hp : 0 < p) {x : E} :
    0 < α x ↔ x ∉ (A : Set E) := by
  rw [← hα.alpha_eq_zero_iff_mem hp]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (hα.alpha_nonneg x) (Ne.symm h)⟩

/-- For nonempty compact sets `X` and `A` and `0 < p`, `supOnCompact α X = 0` holds if and only if
`(X : Set E) ⊆ (A : Set E)`. -/
theorem supOnCompact_eq_zero_iff_subset (hα : IsAdmissibleAlpha (A : Set E) p α) (hp : 0 < p)
    {X : TopologicalSpace.NonemptyCompacts E} :
    supOnCompact α X = 0 ↔ (X : Set E) ⊆ (A : Set E) := by
  obtain ⟨c₁, hc₁, c₂, _, pBar, hpBar_ge, hlow, hup⟩ := hα.exists_supOnCompact_bounds hp
  have hpBar : 0 < pBar := hp.trans_le hpBar_ge
  constructor
  · intro h0
    have hle : c₁ * (Metric.directedHausdorffDist (X : Set E) (A : Set E)) ^ pBar ≤ 0 :=
      h0 ▸ hlow X
    have hrpow_nonneg : 0 ≤ (Metric.directedHausdorffDist (X : Set E) (A : Set E)) ^ pBar :=
      Real.rpow_nonneg Metric.directedHausdorffDist_nonneg pBar
    have hrpow_zero : (Metric.directedHausdorffDist (X : Set E) (A : Set E)) ^ pBar = 0 := by
      nlinarith
    have hd_zero : Metric.directedHausdorffDist (X : Set E) (A : Set E) = 0 :=
      (Real.rpow_eq_zero Metric.directedHausdorffDist_nonneg hpBar.ne').mp hrpow_zero
    exact (Metric.directedHausdorffDist_eq_zero_iff_subset X.isCompact
      A.isCompact.isClosed A.nonempty).mp hd_zero
  · intro hsub
    have hd_zero : Metric.directedHausdorffDist (X : Set E) (A : Set E) = 0 :=
      (Metric.directedHausdorffDist_eq_zero_iff_subset X.isCompact
        A.isCompact.isClosed A.nonempty).mpr hsub
    have hle : supOnCompact α X ≤ 0 := by
      calc
        supOnCompact α X ≤ c₂ * (Metric.directedHausdorffDist (X : Set E) (A : Set E)) ^ pBar :=
          hup X
        _ = 0 := by rw [hd_zero, Real.zero_rpow hpBar.ne', mul_zero]
    exact le_antisymm hle (hα.supOnCompact_nonneg X)

/-- For nonempty compact sets `X` and `A` and `0 < p`, `0 < supOnCompact α X` holds if and only if
`¬ ((X : Set E) ⊆ (A : Set E))`. -/
theorem supOnCompact_pos_iff_not_subset (hα : IsAdmissibleAlpha (A : Set E) p α) (hp : 0 < p)
    {X : TopologicalSpace.NonemptyCompacts E} :
    0 < supOnCompact α X ↔ ¬ ((X : Set E) ⊆ (A : Set E)) := by
  rw [← hα.supOnCompact_eq_zero_iff_subset hp]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (hα.supOnCompact_nonneg X) (Ne.symm h)⟩

end Metric

end IsAdmissibleAlpha

/-- Canonical target-distance stage cost $\alpha(x) = \mathrm{dist}(x, A)^p$. -/
def canonicalAlpha {E : Type*} [PseudoMetricSpace E] (A : Set E) (p : ℝ) (x : E) : ℝ :=
  (Metric.infDist x A) ^ p

theorem canonicalAlpha_def {E : Type*} [PseudoMetricSpace E] (A : Set E) (p : ℝ) (x : E) :
    canonicalAlpha A p x = (Metric.infDist x A) ^ p := by
  exact rfl

/-- The canonical stage cost `canonicalAlpha A p` satisfies `IsAdmissibleAlpha A p` for every
`p > 0`. -/
theorem isAdmissibleAlpha_canonicalAlpha {E : Type*} [PseudoMetricSpace E] (A : Set E) {p : ℝ}
    (hp : 0 < p) : IsAdmissibleAlpha A p (canonicalAlpha A p) := by
  refine ⟨?_, 1, zero_lt_one, 1, zero_lt_one, p, le_rfl, ?_, ?_⟩
  · rw [show canonicalAlpha A p = fun x ↦ (Metric.infDist x A) ^ p by
      ext x; exact canonicalAlpha_def A p x]
    exact (Metric.continuous_infDist_pt A).rpow_const fun _ ↦ Or.inr hp.le
  · intro x
    simp [canonicalAlpha_def]
  · intro x
    simp [canonicalAlpha_def]

end StageCostAlpha

/-! ### Stage Cost $\gamma$ and Barrier Constructions -/

section StageCostGamma

/-- Admissibility predicate for a safe-set barrier stage cost $\gamma : E \to [0, \infty]$ on a
safe set `Xcal`: $\gamma$ is finite and continuous on `Xcal`, bounded below on `Xcal` by some
constant $\underline{\gamma} > 0$, equal to $\infty$ outside `Xcal`, and blows up
$\gamma(u_k) \to \infty$ along every sequence $u_k \to x \in \partial \mathcal{X}$. -/
def IsAdmissibleGamma {E : Type*} [TopologicalSpace E] (Xcal : Set E) (γ : E → ENNReal) : Prop :=
  (∀ x ∈ Xcal, γ x < ⊤) ∧
    ContinuousOn (fun x ↦ (γ x).toReal) Xcal ∧
    (∃ gammaLower > 0, ∀ x ∈ Xcal, ENNReal.ofReal gammaLower ≤ γ x) ∧
    (∀ x ∉ Xcal, γ x = ⊤) ∧
    (∀ x ∈ frontier Xcal, ∀ u : ℕ → E,
      Filter.Tendsto u Filter.atTop (𝓝 x) →
        Filter.Tendsto (fun k ↦ γ (u k)) Filter.atTop (𝓝 ⊤))

theorem isAdmissibleGamma_def {E : Type*} [TopologicalSpace E] (Xcal : Set E) (γ : E → ENNReal) :
    IsAdmissibleGamma Xcal γ ↔
      (∀ x ∈ Xcal, γ x < ⊤) ∧
        ContinuousOn (fun x ↦ (γ x).toReal) Xcal ∧
        (∃ gammaLower > 0, ∀ x ∈ Xcal, ENNReal.ofReal gammaLower ≤ γ x) ∧
        (∀ x ∉ Xcal, γ x = ⊤) ∧
        (∀ x ∈ frontier Xcal, ∀ u : ℕ → E,
          Filter.Tendsto u Filter.atTop (𝓝 x) →
            Filter.Tendsto (fun k ↦ γ (u k)) Filter.atTop (𝓝 ⊤)) := by
  exact Iff.rfl

/-- Supremum of an extended-nonnegative-real stage cost $\gamma : E \to [0, \infty]$ over a
nonempty compact subset `X`. -/
def supGamma {E : Type*} [TopologicalSpace E] (γ : E → ENNReal)
    (X : TopologicalSpace.NonemptyCompacts E) : ENNReal :=
  sSup (γ '' (X : Set E))

theorem supGamma_def {E : Type*} [TopologicalSpace E] (γ : E → ENNReal)
    (X : TopologicalSpace.NonemptyCompacts E) :
    supGamma γ X = sSup (γ '' (X : Set E)) := by
  exact rfl

/-- Pointwise inequality `γ x ≤ supGamma γ X` for `x ∈ X`. -/
theorem le_supGamma {E : Type*} [TopologicalSpace E] {γ : E → ENNReal}
    {X : TopologicalSpace.NonemptyCompacts E} {x : E} (hx : x ∈ (X : Set E)) :
    γ x ≤ supGamma γ X := by
  rw [supGamma_def]
  exact le_sSup ⟨x, hx, rfl⟩

/-- Upper-bound characterization for `supGamma γ X`. -/
theorem supGamma_le_iff {E : Type*} [TopologicalSpace E] {γ : E → ENNReal}
    {X : TopologicalSpace.NonemptyCompacts E} {c : ENNReal} :
    supGamma γ X ≤ c ↔ ∀ x ∈ (X : Set E), γ x ≤ c := by
  rw [supGamma_def, sSup_image]
  simp

/-- Monotonicity of `supGamma` with respect to set inclusion. -/
theorem supGamma_mono {E : Type*} [TopologicalSpace E] {γ : E → ENNReal}
    {X Y : TopologicalSpace.NonemptyCompacts E} (hXY : (X : Set E) ⊆ (Y : Set E)) :
    supGamma γ X ≤ supGamma γ Y := by
  rw [supGamma_def, supGamma_def]
  exact sSup_le_sSup (Set.image_mono hXY)

/-- `supGamma γ` evaluated at a singleton compact `singletonCompact x` equals `γ x`. -/
@[simp]
theorem supGamma_singletonCompact {E : Type*} [TopologicalSpace E] (γ : E → ENNReal) (x : E) :
    supGamma γ (singletonCompact x) = γ x := by
  simp [supGamma_def]

namespace IsAdmissibleGamma

variable {E : Type*} [TopologicalSpace E] {Xcal : Set E} {γ : E → ENNReal}

theorem lt_top_of_mem (hγ : IsAdmissibleGamma Xcal γ) {x : E} (hx : x ∈ Xcal) : γ x < ⊤ := by
  exact hγ.1 x hx

theorem continuousOn_toReal (hγ : IsAdmissibleGamma Xcal γ) :
    ContinuousOn (fun x ↦ (γ x).toReal) Xcal := by
  exact hγ.2.1

theorem eq_top_of_not_mem (hγ : IsAdmissibleGamma Xcal γ) {x : E} (hx : x ∉ Xcal) : γ x = ⊤ := by
  exact hγ.2.2.2.1 x hx

theorem tendsto_top_of_mem_frontier (hγ : IsAdmissibleGamma Xcal γ) {x : E}
    (hx : x ∈ frontier Xcal) {u : ℕ → E} (hu : Filter.Tendsto u Filter.atTop (𝓝 x)) :
    Filter.Tendsto (fun k ↦ γ (u k)) Filter.atTop (𝓝 ⊤) := by
  exact hγ.2.2.2.2 x hx u hu

/-- For `x ∈ Xcal`, `γ x ≠ ⊤`. -/
theorem ne_top_of_mem (hγ : IsAdmissibleGamma Xcal γ) {x : E} (hx : x ∈ Xcal) : γ x ≠ ⊤ := by
  exact (hγ.lt_top_of_mem hx).ne

/-- For `x ∈ Xcal`, `ENNReal.ofReal (γ x).toReal = γ x`. -/
theorem ofReal_toReal_of_mem (hγ : IsAdmissibleGamma Xcal γ) {x : E} (hx : x ∈ Xcal) :
    ENNReal.ofReal (γ x).toReal = γ x := by
  exact ENNReal.ofReal_toReal (hγ.ne_top_of_mem hx)

/-- Pointwise positivity `0 < (γ x).toReal` for all `x ∈ Xcal`. -/
theorem toReal_pos (hγ : IsAdmissibleGamma Xcal γ) {x : E} (hx : x ∈ Xcal) :
    0 < (γ x).toReal := by
  obtain ⟨c, hc_pos, hlow⟩ := hγ.2.2.1
  exact hc_pos.trans_le ((ENNReal.ofReal_le_iff_le_toReal (hγ.ne_top_of_mem hx)).mp (hlow x hx))

/-- Uniform positive lower-bound witness for `supOnCompact (fun x ↦ (γ x).toReal)` on
`compactSubsets Xcal` and for `supGamma γ` on all nonempty compact sets. -/
theorem exists_gammaLower_bounds (hγ : IsAdmissibleGamma Xcal γ) :
    ∃ gammaLower > 0,
      (∀ {X : TopologicalSpace.NonemptyCompacts E}, X ∈ compactSubsets Xcal →
        gammaLower ≤ supOnCompact (fun x ↦ (γ x).toReal) X) ∧
      (∀ X : TopologicalSpace.NonemptyCompacts E,
        ENNReal.ofReal gammaLower ≤ supGamma γ X) := by
  obtain ⟨c, hc_pos, hlow⟩ := hγ.2.2.1
  refine ⟨c, hc_pos, ?_, ?_⟩
  · intro X hX
    have hXsub : (X : Set E) ⊆ Xcal := mem_compactSubsets.mp hX
    obtain ⟨x, hx⟩ := X.nonempty
    have hcx : c ≤ (γ x).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (hγ.ne_top_of_mem (hXsub hx))).mp (hlow x (hXsub hx))
    exact hcx.trans (le_supOnCompact (hγ.continuousOn_toReal.mono hXsub) hx)
  · intro X
    obtain ⟨x, hx⟩ := X.nonempty
    refine (?_ : ENNReal.ofReal c ≤ γ x).trans (le_supGamma hx)
    by_cases hxX : x ∈ Xcal
    · exact hlow x hxX
    · rw [hγ.eq_top_of_not_mem hxX]
      exact le_top

/-- For `X ∈ compactSubsets Xcal`, `0 ≤ supOnCompact (fun x ↦ (γ x).toReal) X`. -/
theorem supOnCompact_toReal_nonneg (hγ : IsAdmissibleGamma Xcal γ)
    {X : TopologicalSpace.NonemptyCompacts E} (hX : X ∈ compactSubsets Xcal) :
    0 ≤ supOnCompact (fun x ↦ (γ x).toReal) X := by
  obtain ⟨c, hc_pos, hsub, _⟩ := hγ.exists_gammaLower_bounds
  exact hc_pos.le.trans (hsub hX)

/-- For `X ∈ compactSubsets Xcal`, `supGamma γ X` coincides with
`ENNReal.ofReal (supOnCompact (fun x ↦ (γ x).toReal) X)`. -/
theorem supGamma_eq_ofReal_supOnCompact (hγ : IsAdmissibleGamma Xcal γ)
    {X : TopologicalSpace.NonemptyCompacts E} (hX : X ∈ compactSubsets Xcal) :
    supGamma γ X = ENNReal.ofReal (supOnCompact (fun x ↦ (γ x).toReal) X) := by
  have hXsub : (X : Set E) ⊆ Xcal := mem_compactSubsets.mp hX
  have hcont : ContinuousOn (fun x ↦ (γ x).toReal) (X : Set E) :=
    hγ.continuousOn_toReal.mono hXsub
  refine le_antisymm ?_ ?_
  · rw [supGamma_le_iff]
    intro x hx
    rw [← hγ.ofReal_toReal_of_mem (hXsub hx)]
    exact ENNReal.ofReal_le_ofReal (le_supOnCompact hcont hx)
  · obtain ⟨x, hx, hx_eq⟩ := exists_mem_eq_supOnCompact hcont
    rw [← hx_eq, hγ.ofReal_toReal_of_mem (hXsub hx)]
    exact le_supGamma hx

/-- If `X ∈ compactSubsets Xcal`, then `supGamma γ X < ⊤`. -/
theorem supGamma_lt_top_of_mem_compactSubsets (hγ : IsAdmissibleGamma Xcal γ)
    {X : TopologicalSpace.NonemptyCompacts E} (hX : X ∈ compactSubsets Xcal) :
    supGamma γ X < ⊤ := by
  rw [hγ.supGamma_eq_ofReal_supOnCompact hX]
  exact ENNReal.ofReal_lt_top

/-- For every nonempty compact set `X`, `0 < supGamma γ X`. -/
theorem supGamma_pos (hγ : IsAdmissibleGamma Xcal γ)
    (X : TopologicalSpace.NonemptyCompacts E) : 0 < supGamma γ X := by
  obtain ⟨c, hc_pos, _, hall⟩ := hγ.exists_gammaLower_bounds
  exact (ENNReal.ofReal_pos.mpr hc_pos).trans_le (hall X)

/-- If `X ∉ compactSubsets Xcal`, then `supGamma γ X = ⊤`. -/
theorem supGamma_eq_top_of_not_mem_compactSubsets (hγ : IsAdmissibleGamma Xcal γ)
    {X : TopologicalSpace.NonemptyCompacts E} (hX : X ∉ compactSubsets Xcal) :
    supGamma γ X = ⊤ := by
  rw [mem_compactSubsets, Set.not_subset] at hX
  obtain ⟨x, hx, hxX⟩ := hX
  rw [← top_le_iff, ← hγ.eq_top_of_not_mem hxX]
  exact le_supGamma hx

/-- `supGamma γ X < ⊤` holds if and only if `X ∈ compactSubsets Xcal`. -/
theorem supGamma_lt_top_iff (hγ : IsAdmissibleGamma Xcal γ)
    {X : TopologicalSpace.NonemptyCompacts E} :
    supGamma γ X < ⊤ ↔ X ∈ compactSubsets Xcal := by
  constructor
  · intro hlt
    by_contra hnot
    exact hlt.ne (hγ.supGamma_eq_top_of_not_mem_compactSubsets hnot)
  · exact hγ.supGamma_lt_top_of_mem_compactSubsets

/-- `supGamma γ X = ⊤` holds if and only if `X ∉ compactSubsets Xcal`. -/
theorem supGamma_eq_top_iff (hγ : IsAdmissibleGamma Xcal γ)
    {X : TopologicalSpace.NonemptyCompacts E} :
    supGamma γ X = ⊤ ↔ X ∉ compactSubsets Xcal := by
  rw [← hγ.supGamma_lt_top_iff, lt_top_iff_ne_top, not_not]

/-- Any sequence `u : ℕ → E` converging to a point `x ∉ Xcal` satisfies `γ (u k) → ⊤`. -/
theorem tendsto_top_of_not_mem (hγ : IsAdmissibleGamma Xcal γ)
    {x : E} (hx : x ∉ Xcal) {u : ℕ → E} (hu : Filter.Tendsto u Filter.atTop (𝓝 x)) :
    Filter.Tendsto (fun k ↦ γ (u k)) Filter.atTop (𝓝 ⊤) := by
  by_cases hcl : x ∈ closure Xcal
  · have hfr : x ∈ frontier Xcal := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨hcl, subset_closure hx⟩
    exact hγ.tendsto_top_of_mem_frontier hfr hu
  · have hopen_compl : IsOpen (closure Xcal)ᶜ := isClosed_closure.isOpen_compl
    have hev : ∀ᶠ k : ℕ in Filter.atTop, u k ∈ (closure Xcal)ᶜ :=
      hu.eventually (hopen_compl.mem_nhds hcl)
    have hev_top : (fun k ↦ γ (u k)) =ᶠ[Filter.atTop] fun _ ↦ (⊤ : ENNReal) := by
      filter_upwards [hev] with k hk
      exact hγ.eq_top_of_not_mem fun hmem ↦ hk (subset_closure hmem)
    exact tendsto_const_nhds.congr' hev_top.symm

end IsAdmissibleGamma

/-- Strict $1$-sublevel safe set $\{x \in E \mid g(x) < 1\}$ defined by a constraint function
`g : E → ℝ`. -/
def strictSublevelSafeSet {E : Type*} (g : E → ℝ) : Set E :=
  {x : E | g x < 1}

theorem strictSublevelSafeSet_def {E : Type*} (g : E → ℝ) :
    strictSublevelSafeSet g = {x : E | g x < 1} := by
  exact rfl

@[simp, grind =]
theorem mem_strictSublevelSafeSet {E : Type*} {g : E → ℝ} {x : E} :
    x ∈ strictSublevelSafeSet g ↔ g x < 1 := by
  exact Iff.rfl

/-- If `g : E → ℝ` is continuous, then `strictSublevelSafeSet g` is open. -/
theorem isOpen_strictSublevelSafeSet {E : Type*} [TopologicalSpace E] {g : E → ℝ}
    (hg : Continuous g) : IsOpen (strictSublevelSafeSet g) := by
  rw [strictSublevelSafeSet_def]
  exact isOpen_lt hg continuous_const

/-- Barrier stage cost $\gamma(x) = \gamma_0 + 1 / \mathrm{ReLU}(1 - g(x))$ associated with the
strict $1$-sublevel safe set `{x | g x < 1}`. -/
def sublevelGamma {E : Type*} (g : E → ℝ) (γ₀ : ℝ) (x : E) : ENNReal :=
  ENNReal.ofReal γ₀ + (ENNReal.ofReal (NeuralNetwork.relu (1 - g x)))⁻¹

theorem sublevelGamma_def {E : Type*} (g : E → ℝ) (γ₀ : ℝ) (x : E) :
    sublevelGamma g γ₀ x =
      ENNReal.ofReal γ₀ + (ENNReal.ofReal (NeuralNetwork.relu (1 - g x)))⁻¹ := by
  exact rfl

/-- For `g x < 1` and `0 < γ₀`, `sublevelGamma g γ₀ x = ENNReal.ofReal (γ₀ + (1 - g x)⁻¹)`. -/
theorem sublevelGamma_of_lt_one {E : Type*} {g : E → ℝ} {γ₀ : ℝ} (hγ₀ : 0 < γ₀) {x : E}
    (hx : g x < 1) :
    sublevelGamma g γ₀ x = ENNReal.ofReal (γ₀ + (1 - g x)⁻¹) := by
  have hpos : 0 < 1 - g x := sub_pos.mpr hx
  rw [sublevelGamma_def, NeuralNetwork.relu_eq_self_of_nonneg hpos.le,
    ← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_add hγ₀.le (inv_pos.mpr hpos).le]

/-- For `1 ≤ g x`, `sublevelGamma g γ₀ x = ⊤`. -/
theorem sublevelGamma_of_one_le {E : Type*} {g : E → ℝ} (γ₀ : ℝ) {x : E} (hx : 1 ≤ g x) :
    sublevelGamma g γ₀ x = ⊤ := by
  have hnonpos : 1 - g x ≤ 0 := sub_nonpos.mpr hx
  rw [sublevelGamma_def, NeuralNetwork.relu_eq_zero_of_nonpos hnonpos]
  simp

private lemma tendsto_sublevelGamma_top_of_one_le {E : Type*} [TopologicalSpace E] {g : E → ℝ}
    (hg : Continuous g) (γ₀ : ℝ) {x : E} (hx : 1 ≤ g x) {u : ℕ → E}
    (hu : Filter.Tendsto u Filter.atTop (𝓝 x)) :
    Filter.Tendsto (fun k ↦ sublevelGamma g γ₀ (u k)) Filter.atTop (𝓝 ⊤) := by
  have hcont : Continuous (fun y : E ↦ (ENNReal.ofReal (NeuralNetwork.relu (1 - g y)))⁻¹) :=
    continuous_inv.comp
      (ENNReal.continuous_ofReal.comp
        (NeuralNetwork.continuous_relu.comp (continuous_const.sub hg)))
  have hval : (ENNReal.ofReal (NeuralNetwork.relu (1 - g x)))⁻¹ = (⊤ : ENNReal) := by
    rw [NeuralNetwork.relu_eq_zero_of_nonpos (sub_nonpos.mpr hx)]
    simp
  have htend_inv :
      Filter.Tendsto (fun k ↦ (ENNReal.ofReal (NeuralNetwork.relu (1 - g (u k))))⁻¹)
        Filter.atTop (𝓝 ⊤) := by
    rw [← hval]
    exact (hcont.tendsto x).comp hu
  refine tendsto_nhds_top_mono' htend_inv fun k ↦ ?_
  rw [sublevelGamma_def]
  exact le_add_self

/-- For a continuous constraint function `g : E → ℝ` and `0 < γ₀`, `sublevelGamma g γ₀` satisfies
`IsAdmissibleGamma (strictSublevelSafeSet g)`. -/
theorem isAdmissibleGamma_sublevelGamma {E : Type*} [TopologicalSpace E] {g : E → ℝ}
    (hg : Continuous g) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    IsAdmissibleGamma (strictSublevelSafeSet g) (sublevelGamma g γ₀) := by
  refine ⟨?_, ?_, ⟨γ₀, hγ₀, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [sublevelGamma_of_lt_one hγ₀ (mem_strictSublevelSafeSet.mp hx)]
    exact ENNReal.ofReal_lt_top
  · have hcont : ContinuousOn (fun x : E ↦ γ₀ + (1 - g x)⁻¹) (strictSublevelSafeSet g) := by
      refine continuousOn_const.add ?_
      exact (continuousOn_const.sub hg.continuousOn).inv₀
        fun x hx ↦ (sub_pos.mpr (mem_strictSublevelSafeSet.mp hx)).ne'
    refine hcont.congr fun x hx ↦ ?_
    have hx' : g x < 1 := mem_strictSublevelSafeSet.mp hx
    rw [sublevelGamma_of_lt_one hγ₀ hx',
      ENNReal.toReal_ofReal (add_pos hγ₀ (inv_pos.mpr (sub_pos.mpr hx'))).le]
  · intro x _
    rw [sublevelGamma_def]
    exact le_self_add
  · intro x hx
    rw [mem_strictSublevelSafeSet, not_lt] at hx
    exact sublevelGamma_of_one_le γ₀ hx
  · intro x hx u hu
    have hnot : x ∉ strictSublevelSafeSet g := by
      rw [← (isOpen_strictSublevelSafeSet hg).interior_eq]
      exact hx.2
    rw [mem_strictSublevelSafeSet, not_lt] at hnot
    exact tendsto_sublevelGamma_top_of_one_le hg γ₀ hnot hu

/-- Constant stage cost $\gamma(x) = 1$ for the unconstrained safe set $\mathcal{X} = E$. -/
def univGamma (E : Type*) : E → ENNReal :=
  fun _ ↦ 1

theorem univGamma_def (E : Type*) (x : E) : univGamma E x = 1 := by
  exact rfl

@[simp]
theorem univGamma_apply (E : Type*) (x : E) : univGamma E x = 1 := by
  exact rfl

/-- The constant stage cost `univGamma E` satisfies `IsAdmissibleGamma Set.univ`. -/
theorem isAdmissibleGamma_univGamma (E : Type*) [TopologicalSpace E] :
    IsAdmissibleGamma (Set.univ : Set E) (univGamma E) := by
  refine ⟨?_, ?_, ⟨1, zero_lt_one, ?_⟩, ?_, ?_⟩
  · intro _ _
    simp
  · simpa using (continuousOn_const : ContinuousOn (fun _ : E ↦ (1 : ℝ)) Set.univ)
  · intro _ _
    simp
  · intro x hx
    exact False.elim (hx (Set.mem_univ x))
  · intro x hx
    rw [frontier_univ] at hx
    exact False.elim hx

/-- Pointwise maximum $g(x) = \max_{i \in \iota} g_i(x)$ of a finite nonempty family of constraint
functions $g_i : E \to \mathbb{R}$. -/
def maxConstraintFn {ι E : Type*} [Fintype ι] [Nonempty ι] (g : ι → E → ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i x)

theorem maxConstraintFn_def {ι E : Type*} [Fintype ι] [Nonempty ι] (g : ι → E → ℝ) (x : E) :
    maxConstraintFn g x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i x) := by
  exact rfl

/-- Pointwise bound `g i x ≤ maxConstraintFn g x`. -/
theorem le_maxConstraintFn {ι E : Type*} [Fintype ι] [Nonempty ι] (g : ι → E → ℝ) (i : ι)
    (x : E) : g i x ≤ maxConstraintFn g x := by
  rw [maxConstraintFn_def]
  exact Finset.le_sup' (fun j ↦ g j x) (Finset.mem_univ i)

/-- Strict upper-bound characterization for `maxConstraintFn`. -/
theorem maxConstraintFn_lt_iff {ι E : Type*} [Fintype ι] [Nonempty ι] (g : ι → E → ℝ) (x : E)
    (c : ℝ) : maxConstraintFn g x < c ↔ ∀ i : ι, g i x < c := by
  rw [maxConstraintFn_def, Finset.sup'_lt_iff]
  simp

/-- The strict $1$-sublevel safe set of `maxConstraintFn g` equals the intersection of the strict
$1$-sublevel safe sets of the individual constraints `g i`. -/
theorem strictSublevelSafeSet_maxConstraintFn {ι E : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → E → ℝ) :
    strictSublevelSafeSet (maxConstraintFn g) = ⋂ i : ι, strictSublevelSafeSet (g i) := by
  ext x
  simp [mem_strictSublevelSafeSet, maxConstraintFn_lt_iff]

private lemma continuous_finset_sup'_real {ι E : Type*} [TopologicalSpace E] (s : Finset ι)
    (hs : s.Nonempty) {g : ι → E → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x : E ↦ s.sup' hs (fun i ↦ g i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hg i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    simp only [Finset.sup'_cons hne]
    exact (hg i (Finset.mem_cons_self i t)).max
      (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

/-- If every `g i : E → ℝ` is continuous, then `maxConstraintFn g` is continuous. -/
@[continuity, fun_prop]
theorem continuous_maxConstraintFn {ι E : Type*} [TopologicalSpace E] [Fintype ι] [Nonempty ι]
    {g : ι → E → ℝ} (hg : ∀ i : ι, Continuous (g i)) : Continuous (maxConstraintFn g) := by
  rw [show maxConstraintFn g = fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i x) by
    ext x; exact maxConstraintFn_def g x]
  exact continuous_finset_sup'_real Finset.univ Finset.univ_nonempty fun i _ ↦ hg i

/-- `sublevelGamma (maxConstraintFn g) γ₀` satisfies `IsAdmissibleGamma` on the intersection
`⋂ i, strictSublevelSafeSet (g i)`. -/
theorem isAdmissibleGamma_sublevelGamma_maxConstraintFn {ι E : Type*} [TopologicalSpace E]
    [Fintype ι] [Nonempty ι] {g : ι → E → ℝ} (hg : ∀ i : ι, Continuous (g i)) {γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) :
    IsAdmissibleGamma (⋂ i : ι, strictSublevelSafeSet (g i))
      (sublevelGamma (maxConstraintFn g) γ₀) := by
  rw [← strictSublevelSafeSet_maxConstraintFn g]
  exact isAdmissibleGamma_sublevelGamma (continuous_maxConstraintFn hg) hγ₀

/-- Superposition barrier stage cost $\gamma(x) = \sum_{i \in \iota} \gamma_i(x)$ associated with
an intersection of strict $1$-sublevel safe sets. -/
def superpositionGamma {ι E : Type*} [Fintype ι] (g : ι → E → ℝ) (γ₀ : ℝ) (x : E) : ENNReal :=
  ∑ i : ι, sublevelGamma (g i) γ₀ x

theorem superpositionGamma_def {ι E : Type*} [Fintype ι] (g : ι → E → ℝ) (γ₀ : ℝ) (x : E) :
    superpositionGamma g γ₀ x = ∑ i : ι, sublevelGamma (g i) γ₀ x := by
  exact rfl

private lemma continuousOn_finset_sum_real {ι E : Type*} [TopologicalSpace E] (s : Finset ι)
    {U : Set E} {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x : E ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuousOn_const : ContinuousOn (fun _ : E ↦ (0 : ℝ)) U)
  | insert i t hit ih =>
    simp only [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The superposition barrier `superpositionGamma g γ₀` satisfies `IsAdmissibleGamma` on the
intersection `⋂ i, strictSublevelSafeSet (g i)` of finitely many open strict $1$-sublevel safe
sets. -/
theorem isAdmissibleGamma_superpositionGamma {ι E : Type*} [TopologicalSpace E] [Fintype ι]
    [Nonempty ι] {g : ι → E → ℝ} (hg : ∀ i : ι, Continuous (g i)) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    IsAdmissibleGamma (⋂ i : ι, strictSublevelSafeSet (g i)) (superpositionGamma g γ₀) := by
  refine ⟨?_, ?_, ⟨γ₀, hγ₀, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [superpositionGamma_def, ENNReal.sum_lt_top]
    intro i _
    exact (isAdmissibleGamma_sublevelGamma (hg i) hγ₀).lt_top_of_mem (Set.mem_iInter.mp hx i)
  · have hcont :
        ContinuousOn (fun x : E ↦ ∑ i : ι, (sublevelGamma (g i) γ₀ x).toReal)
          (⋂ i : ι, strictSublevelSafeSet (g i)) := by
      refine continuousOn_finset_sum_real Finset.univ fun i _ ↦ ?_
      exact ((isAdmissibleGamma_sublevelGamma (hg i) hγ₀).continuousOn_toReal).mono
        (Set.iInter_subset _ i)
    refine hcont.congr fun x hx ↦ ?_
    rw [superpositionGamma_def, ENNReal.toReal_sum]
    intro i _
    exact (isAdmissibleGamma_sublevelGamma (hg i) hγ₀).ne_top_of_mem (Set.mem_iInter.mp hx i)
  · intro x _
    let i₀ : ι := Classical.arbitrary ι
    have hlow_i₀ : ENNReal.ofReal γ₀ ≤ sublevelGamma (g i₀) γ₀ x := by
      rw [sublevelGamma_def]
      exact le_self_add
    refine hlow_i₀.trans ?_
    rw [superpositionGamma_def]
    exact Finset.single_le_sum (fun i _ ↦ zero_le (a := sublevelGamma (g i) γ₀ x))
      (Finset.mem_univ i₀)
  · intro x hx
    rw [Set.mem_iInter, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    rw [← top_le_iff, ← (isAdmissibleGamma_sublevelGamma (hg i) hγ₀).eq_top_of_not_mem hi,
      superpositionGamma_def]
    exact Finset.single_le_sum (fun j _ ↦ zero_le (a := sublevelGamma (g j) γ₀ x))
      (Finset.mem_univ i)
  · intro x hx u hu
    have hopen : IsOpen (⋂ i : ι, strictSublevelSafeSet (g i)) :=
      isOpen_iInter_of_finite fun i ↦ isOpen_strictSublevelSafeSet (hg i)
    have hnot : x ∉ ⋂ i : ι, strictSublevelSafeSet (g i) := by
      rw [← hopen.interior_eq]
      exact hx.2
    rw [Set.mem_iInter, not_forall] at hnot
    obtain ⟨i, hi⟩ := hnot
    rw [mem_strictSublevelSafeSet, not_lt] at hi
    have htend_i := tendsto_sublevelGamma_top_of_one_le (hg i) γ₀ hi hu
    refine tendsto_nhds_top_mono' htend_i fun k ↦ ?_
    rw [superpositionGamma_def]
    exact Finset.single_le_sum (fun j _ ↦ zero_le (a := sublevelGamma (g j) γ₀ (u k)))
      (Finset.mem_univ i)

end StageCostGamma

/-! ### Combined Stage Cost $\Psi$ and Set-Valued Value Functions $\mathcal{V}, \mathcal{W}$ -/

section StageCostPsiAndValueFunctions

/-- Combined compact-set stage cost
$\Psi(X) = \sup_{y_1 \in X} \gamma(y_1) \cdot \sup_{y_2 \in X} \alpha(y_2)$
valued in $[0, \infty]$. -/
def stageCostPsi {E : Type*} [TopologicalSpace E] (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) : ENNReal :=
  supGamma γ X * ENNReal.ofReal (supOnCompact α X)

theorem stageCostPsi_def {E : Type*} [TopologicalSpace E] (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    stageCostPsi γ α X = supGamma γ X * ENNReal.ofReal (supOnCompact α X) := by
  exact rfl

/-- `stageCostPsi γ α` evaluated at a singleton compact `singletonCompact x` equals
`γ x * ENNReal.ofReal (α x)`. -/
@[simp]
theorem stageCostPsi_singletonCompact {E : Type*} [TopologicalSpace E] (γ : E → ENNReal)
    (α : E → ℝ) (x : E) :
    stageCostPsi γ α (singletonCompact x) = γ x * ENNReal.ofReal (α x) := by
  simp [stageCostPsi_def]

/-- Real-valued stage cost $\Psi_{\mathbb{R}}(X) =
(\sup_{y_1 \in X} \gamma(y_1).\mathrm{toReal}) \cdot (\sup_{y_2 \in X} \alpha(y_2))$ on
`compactSubsets Xcal`. -/
def stageCostPsiReal {E : Type*} [TopologicalSpace E] (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) : ℝ :=
  supOnCompact (fun x ↦ (γ x).toReal) X * supOnCompact α X

theorem stageCostPsiReal_def {E : Type*} [TopologicalSpace E] (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    stageCostPsiReal γ α X = supOnCompact (fun x ↦ (γ x).toReal) X * supOnCompact α X := by
  exact rfl

/-- For `X ∈ compactSubsets Xcal`, `0 ≤ stageCostPsiReal γ α X`. -/
theorem stageCostPsiReal_nonneg {E : Type*} [PseudoMetricSpace E] {Xcal A : Set E} {p : ℝ}
    {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha A p α)
    {X : TopologicalSpace.NonemptyCompacts E} (hX : X ∈ compactSubsets Xcal) :
    0 ≤ stageCostPsiReal γ α X := by
  rw [stageCostPsiReal_def]
  exact mul_nonneg (hγ.supOnCompact_toReal_nonneg hX) (hα.supOnCompact_nonneg X)

/-- For `X ∈ compactSubsets Xcal`,
`stageCostPsi γ α X = ENNReal.ofReal (stageCostPsiReal γ α X)`. -/
theorem stageCostPsi_eq_ofReal_of_mem_compactSubsets {E : Type*} [TopologicalSpace E]
    {Xcal : Set E} {γ : E → ENNReal} (hγ : IsAdmissibleGamma Xcal γ) (α : E → ℝ)
    {X : TopologicalSpace.NonemptyCompacts E} (hX : X ∈ compactSubsets Xcal) :
    stageCostPsi γ α X = ENNReal.ofReal (stageCostPsiReal γ α X) := by
  rw [stageCostPsi_def, stageCostPsiReal_def, hγ.supGamma_eq_ofReal_supOnCompact hX,
    ← ENNReal.ofReal_mul (hγ.supOnCompact_toReal_nonneg hX)]

/-- For `X ∈ compactSubsets Xcal`, `(stageCostPsi γ α X).toReal = stageCostPsiReal γ α X`. -/
theorem toReal_stageCostPsi_of_mem_compactSubsets {E : Type*} [PseudoMetricSpace E]
    {Xcal A : Set E} {p : ℝ} {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha A p α) {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets Xcal) :
    (stageCostPsi γ α X).toReal = stageCostPsiReal γ α X := by
  rw [stageCostPsi_eq_ofReal_of_mem_compactSubsets hγ α hX,
    ENNReal.toReal_ofReal (stageCostPsiReal_nonneg hγ hα hX)]

/-- Uniform lower-bound witness for `stageCostPsi γ α X` in terms of
`Metric.directedHausdorffDist (X : Set E) A ^ pBar` across all nonempty compact sets `X`. -/
theorem exists_stageCostPsi_lower_bound {E : Type*} [PseudoMetricSpace E] {Xcal A : Set E}
    {p : ℝ} {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha A p α) (hp : 0 < p) :
    ∃ c > 0, ∃ pBar ≥ p,
      (∀ {X : TopologicalSpace.NonemptyCompacts E}, X ∈ compactSubsets Xcal →
        c * (Metric.directedHausdorffDist (X : Set E) A) ^ pBar ≤ stageCostPsiReal γ α X) ∧
      (∀ X : TopologicalSpace.NonemptyCompacts E,
        ENNReal.ofReal (c * (Metric.directedHausdorffDist (X : Set E) A) ^ pBar) ≤
          stageCostPsi γ α X) := by
  obtain ⟨cγ, hcγ, hγ_sub, hγ_all⟩ := hγ.exists_gammaLower_bounds
  obtain ⟨cα, hcα, _, _, pBar, hpBar, hα_low, _⟩ := hα.exists_supOnCompact_bounds hp
  refine ⟨cγ * cα, mul_pos hcγ hcα, pBar, hpBar, ?_, ?_⟩
  · intro X hX
    rw [stageCostPsiReal_def, mul_assoc]
    exact mul_le_mul (hγ_sub hX) (hα_low X)
      (mul_nonneg hcα.le (Real.rpow_nonneg Metric.directedHausdorffDist_nonneg pBar))
      (hcγ.le.trans (hγ_sub hX))
  · intro X
    rw [stageCostPsi_def, mul_assoc, ENNReal.ofReal_mul hcγ.le]
    exact mul_le_mul' (hγ_all X) (ENNReal.ofReal_le_ofReal (hα_low X))

/-- If `X ∈ compactSubsets Xcal`, then `stageCostPsi γ α X < ⊤`. -/
theorem stageCostPsi_lt_top_of_mem_compactSubsets {E : Type*} [TopologicalSpace E] {Xcal : Set E}
    {γ : E → ENNReal} (hγ : IsAdmissibleGamma Xcal γ) (α : E → ℝ)
    {X : TopologicalSpace.NonemptyCompacts E} (hX : X ∈ compactSubsets Xcal) :
    stageCostPsi γ α X < ⊤ := by
  rw [stageCostPsi_def]
  exact ENNReal.mul_lt_top (hγ.supGamma_lt_top_of_mem_compactSubsets hX) ENNReal.ofReal_lt_top

/-- If `X ∉ compactSubsets Xcal` and `(A : Set E) ⊆ Xcal`, then `stageCostPsi γ α X = ⊤`. -/
theorem stageCostPsi_eq_top_of_not_mem_compactSubsets {E : Type*} [MetricSpace E] {Xcal : Set E}
    {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ} {γ : E → ENNReal} {α : E → ℝ}
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) (hp : 0 < p)
    (hAX : (A : Set E) ⊆ Xcal) {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∉ compactSubsets Xcal) :
    stageCostPsi γ α X = ⊤ := by
  have hnot_sub : ¬ ((X : Set E) ⊆ (A : Set E)) :=
    fun hsub ↦ hX (mem_compactSubsets.mpr (hsub.trans hAX))
  have hpos : 0 < supOnCompact α X := (hα.supOnCompact_pos_iff_not_subset hp).mpr hnot_sub
  rw [stageCostPsi_def, hγ.supGamma_eq_top_of_not_mem_compactSubsets hX,
    ENNReal.top_mul (ENNReal.ofReal_pos.mpr hpos).ne']

/-- When `(A : Set E) ⊆ Xcal`, `stageCostPsi γ α X < ⊤` holds if and only if
`X ∈ compactSubsets Xcal`. -/
theorem stageCostPsi_lt_top_iff {E : Type*} [MetricSpace E] {Xcal : Set E}
    {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ} {γ : E → ENNReal} {α : E → ℝ}
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) (hp : 0 < p)
    (hAX : (A : Set E) ⊆ Xcal) {X : TopologicalSpace.NonemptyCompacts E} :
    stageCostPsi γ α X < ⊤ ↔ X ∈ compactSubsets Xcal := by
  constructor
  · intro hlt
    by_contra hnot
    exact hlt.ne (stageCostPsi_eq_top_of_not_mem_compactSubsets hγ hα hp hAX hnot)
  · exact stageCostPsi_lt_top_of_mem_compactSubsets hγ α

/-- When `(A : Set E) ⊆ Xcal`, `stageCostPsi γ α X = ⊤` holds if and only if
`X ∉ compactSubsets Xcal`. -/
theorem stageCostPsi_eq_top_iff {E : Type*} [MetricSpace E] {Xcal : Set E}
    {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ} {γ : E → ENNReal} {α : E → ℝ}
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) (hp : 0 < p)
    (hAX : (A : Set E) ⊆ Xcal) {X : TopologicalSpace.NonemptyCompacts E} :
    stageCostPsi γ α X = ⊤ ↔ X ∉ compactSubsets Xcal := by
  rw [← stageCostPsi_lt_top_iff hγ hα hp hAX, lt_top_iff_ne_top, not_not]

/-- `stageCostPsi γ α X = 0` holds if and only if `(X : Set E) ⊆ (A : Set E)`. -/
theorem stageCostPsi_eq_zero_iff_subset {E : Type*} [MetricSpace E] {Xcal : Set E}
    {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ} {γ : E → ENNReal} {α : E → ℝ}
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) (hp : 0 < p)
    {X : TopologicalSpace.NonemptyCompacts E} :
    stageCostPsi γ α X = 0 ↔ (X : Set E) ⊆ (A : Set E) := by
  have hγ_ne : supGamma γ X ≠ 0 := (hγ.supGamma_pos X).ne'
  rw [stageCostPsi_def, mul_eq_zero, or_iff_right hγ_ne, ENNReal.ofReal_eq_zero]
  exact ⟨fun hle ↦ (hα.supOnCompact_eq_zero_iff_subset hp).mp
      (le_antisymm hle (hα.supOnCompact_nonneg X)),
    fun hsub ↦ ((hα.supOnCompact_eq_zero_iff_subset hp).mpr hsub).le⟩

/-- `0 < stageCostPsi γ α X` holds if and only if `¬ ((X : Set E) ⊆ (A : Set E))`. -/
theorem stageCostPsi_pos_iff_not_subset {E : Type*} [MetricSpace E] {Xcal : Set E}
    {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ} {γ : E → ENNReal} {α : E → ℝ}
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) (hp : 0 < p)
    {X : TopologicalSpace.NonemptyCompacts E} :
    0 < stageCostPsi γ α X ↔ ¬ ((X : Set E) ⊆ (A : Set E)) := by
  rw [pos_iff_ne_zero, Ne, stageCostPsi_eq_zero_iff_subset hγ hα hp]

/-- Monotonicity of `stageCostPsi` with respect to set inclusion. -/
theorem stageCostPsi_mono {E : Type*} [PseudoMetricSpace E] {A : Set E} {p : ℝ}
    (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α)
    {X Y : TopologicalSpace.NonemptyCompacts E} (hXY : (X : Set E) ⊆ (Y : Set E)) :
    stageCostPsi γ α X ≤ stageCostPsi γ α Y := by
  rw [stageCostPsi_def, stageCostPsi_def]
  exact mul_le_mul' (supGamma_mono hXY)
    (ENNReal.ofReal_le_ofReal (supOnCompact_mono hXY hα.continuous_alpha.continuousOn))

/-- `stageCostPsiReal γ α` is continuous on `compactSubsets Xcal` with respect to the Hausdorff
distance. -/
theorem continuousOn_stageCostPsiReal {E : Type*} [MetricSpace E] {Xcal A : Set E} {p : ℝ}
    {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha A p α) :
    ContinuousOn (stageCostPsiReal γ α) (compactSubsets Xcal) := by
  rw [show stageCostPsiReal γ α =
      fun X ↦ supOnCompact (fun x ↦ (γ x).toReal) X * supOnCompact α X by
    ext X; exact stageCostPsiReal_def γ α X]
  exact (continuousOn_supOnCompact_compactSubsets hγ.continuousOn_toReal).mul
    (continuous_supOnCompact hα.continuous_alpha).continuousOn

/-- Infinite-horizon set-valued value function
$\mathcal{V}(X) = \sum_{k=0}^\infty \Psi(\mathcal{R}(X, k))$ valued in $[0, \infty]$. -/
def valueV {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) : ENNReal :=
  ∑' k : ℕ, stageCostPsi γ α (reachableSet f hf W X k)

theorem valueV_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    valueV f hf W γ α X = ∑' k : ℕ, stageCostPsi γ α (reachableSet f hf W X k) := by
  exact rfl

/-- Real projection $\mathcal{V}_{\mathbb{R}}(X) = \mathcal{V}(X).\mathrm{toReal}$ of the value
function $\mathcal{V}$. -/
def valueVReal {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) : ℝ :=
  (valueV f hf W γ α X).toReal

theorem valueVReal_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    valueVReal f hf W γ α X = (valueV f hf W γ α X).toReal := by
  exact rfl

/-- Nonnegativity of `valueVReal`. -/
theorem valueVReal_nonneg {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    0 ≤ valueVReal f hf W γ α X := by
  rw [valueVReal_def]
  exact ENNReal.toReal_nonneg

/-- When `valueV f hf W γ α X < ⊤`,
`ENNReal.ofReal (valueVReal f hf W γ α X) = valueV f hf W γ α X`. -/
theorem ofReal_valueVReal_of_lt_top {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E × F → E} {hf : Continuous f} {W : TopologicalSpace.NonemptyCompacts F}
    {γ : E → ENNReal} {α : E → ℝ} {X : TopologicalSpace.NonemptyCompacts E}
    (h : valueV f hf W γ α X < ⊤) :
    ENNReal.ofReal (valueVReal f hf W γ α X) = valueV f hf W γ α X := by
  rw [valueVReal_def]
  exact ENNReal.ofReal_toReal h.ne

/-- Kruzhkov-transformed set-valued value function
$\mathcal{W}(X) = 1 - \exp(-\mathcal{V}(X))$ valued in $[0, 1]$, with $\exp(-\infty) = 0$. -/
def valueW {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) : ℝ :=
  if valueV f hf W γ α X = ⊤ then 1 else 1 - Real.exp (-valueVReal f hf W γ α X)

theorem valueW_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    valueW f hf W γ α X =
      if valueV f hf W γ α X = ⊤ then 1 else 1 - Real.exp (-valueVReal f hf W γ α X) := by
  exact rfl

/-- When `valueV f hf W γ α X = ⊤`, `valueW f hf W γ α X = 1`. -/
theorem valueW_of_eq_top {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E × F → E} {hf : Continuous f} {W : TopologicalSpace.NonemptyCompacts F}
    {γ : E → ENNReal} {α : E → ℝ} {X : TopologicalSpace.NonemptyCompacts E}
    (h : valueV f hf W γ α X = ⊤) :
    valueW f hf W γ α X = 1 := by
  simp [valueW_def, h]

/-- When `valueV f hf W γ α X < ⊤`,
`valueW f hf W γ α X = 1 - Real.exp (-valueVReal f hf W γ α X)`. -/
theorem valueW_of_lt_top {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E × F → E} {hf : Continuous f} {W : TopologicalSpace.NonemptyCompacts F}
    {γ : E → ENNReal} {α : E → ℝ} {X : TopologicalSpace.NonemptyCompacts E}
    (h : valueV f hf W γ α X < ⊤) :
    valueW f hf W γ α X = 1 - Real.exp (-valueVReal f hf W γ α X) := by
  simp [valueW_def, h.ne]

/-- Nonnegativity `0 ≤ valueW f hf W γ α X`. -/
theorem valueW_nonneg {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    0 ≤ valueW f hf W γ α X := by
  rw [valueW_def]
  split_ifs
  · exact zero_le_one
  · have hexp : Real.exp (-valueVReal f hf W γ α X) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (valueVReal_nonneg f hf W γ α X))
    linarith

/-- Upper bound `valueW f hf W γ α X ≤ 1`. -/
theorem valueW_le_one {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    valueW f hf W γ α X ≤ 1 := by
  rw [valueW_def]
  split_ifs
  · exact le_rfl
  · linarith [Real.exp_pos (-valueVReal f hf W γ α X)]

/-- `valueW f hf W γ α X < 1` holds if and only if `valueV f hf W γ α X < ⊤`. -/
theorem valueW_lt_one_iff_valueV_lt_top {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E × F → E} {hf : Continuous f} {W : TopologicalSpace.NonemptyCompacts F}
    {γ : E → ENNReal} {α : E → ℝ} {X : TopologicalSpace.NonemptyCompacts E} :
    valueW f hf W γ α X < 1 ↔ valueV f hf W γ α X < ⊤ := by
  rw [valueW_def, lt_top_iff_ne_top]
  split_ifs with h
  · simp [h]
  · simp [h, Real.exp_pos (-valueVReal f hf W γ α X)]

/-- `valueW f hf W γ α X = 1` holds if and only if `valueV f hf W γ α X = ⊤`. -/
theorem valueW_eq_one_iff_valueV_eq_top {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E × F → E} {hf : Continuous f} {W : TopologicalSpace.NonemptyCompacts F}
    {γ : E → ENNReal} {α : E → ℝ} {X : TopologicalSpace.NonemptyCompacts E} :
    valueW f hf W γ α X = 1 ↔ valueV f hf W γ α X = ⊤ := by
  constructor
  · intro h1
    by_contra hne
    exact (valueW_lt_one_iff_valueV_lt_top.mpr (lt_top_iff_ne_top.mpr hne)).ne h1
  · exact valueW_of_eq_top

/-- When `valueV f hf W γ α X < ⊤`,
`1 - valueW f hf W γ α X = Real.exp (-valueVReal f hf W γ α X)`. -/
theorem one_sub_valueW_of_lt_top {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E × F → E} {hf : Continuous f} {W : TopologicalSpace.NonemptyCompacts F}
    {γ : E → ENNReal} {α : E → ℝ} {X : TopologicalSpace.NonemptyCompacts E}
    (h : valueV f hf W γ α X < ⊤) :
    1 - valueW f hf W γ α X = Real.exp (-valueVReal f hf W γ α X) := by
  rw [valueW_of_lt_top h]
  ring

/-- `valueW f hf W γ α X = 0` holds if and only if `valueV f hf W γ α X = 0`. -/
theorem valueW_eq_zero_iff_valueV_eq_zero {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E × F → E} {hf : Continuous f} {W : TopologicalSpace.NonemptyCompacts F}
    {γ : E → ENNReal} {α : E → ℝ} {X : TopologicalSpace.NonemptyCompacts E} :
    valueW f hf W γ α X = 0 ↔ valueV f hf W γ α X = 0 := by
  constructor
  · intro h0
    have hlt : valueV f hf W γ α X < ⊤ :=
      valueW_lt_one_iff_valueV_lt_top.mp (h0 ▸ zero_lt_one)
    rw [valueW_of_lt_top hlt, sub_eq_zero, eq_comm, Real.exp_eq_one_iff, neg_eq_zero] at h0
    rw [← ofReal_valueVReal_of_lt_top hlt, h0, ENNReal.ofReal_zero]
  · intro h0
    have hlt : valueV f hf W γ α X < ⊤ := h0 ▸ ENNReal.zero_lt_top
    rw [valueW_of_lt_top hlt, valueVReal_def, h0]
    simp

end StageCostPsiAndValueFunctions

end Papers.arxiv_2603_03082

end
