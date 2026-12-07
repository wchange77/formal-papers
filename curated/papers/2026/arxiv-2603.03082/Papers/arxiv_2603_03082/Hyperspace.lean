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

public import PaperLib.Topology.MetricSpace.HausdorffLp
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Topology.MetricSpace.Closeds

import Mathlib.Topology.Order.Compact

/-!
# Hyperspace of Nonempty Compact Sets, Hausdorff Distances, and Supremum Functionals

This module formalizes the geometric and metric hyperspace preliminaries from Section II and
Appendices A, B, and E of Serry, Fitzsimmons, and Liu (`arXiv:2603.03082v1`) in Lean under
standard Lean axioms, reusing `Metric.directedHausdorffDist` from
`PaperLib.Topology.MetricSpace.HausdorffLp` together with Mathlib's `Metric.hausdorffDist` and
`TopologicalSpace.NonemptyCompacts`.

## Main declarations

- `Papers.arxiv_2603_03082.hyperRect`, `isCompact_hyperRect`: closed hyper-intervals in
  `Fin n → ℝ` and their compactness.
- `Papers.arxiv_2603_03082.unitClosedBall`, `ballEnlarge`, `ptBallEnlarge`,
  `ballEnlarge_eq_cthickening`, `ballEnlarge_ballEnlarge`: closed unit ball and Minkowski ball
  enlargement on real normed spaces.
- `Papers.arxiv_2603_03082.compactSubsets`, `singletonCompact`, `dist_singletonCompact`,
  `exists_ballEnlarge_subset_open`, `isOpen_compactSubsets`: the hyperspace of nonempty compact
  subsets inside `X`, compact enlargement inside open sets, and openness in the Hausdorff metric.
- `Papers.arxiv_2603_03082.directedHausdorffDist_le_of_forall_infDist_le`,
  `directedHausdorffDist_le_hausdorffDist`, `directedHausdorffDist_le_dist`,
  `subset_ballEnlarge_iff_directedHausdorffDist_le`, `directedHausdorffDist_eq_sInf_ballEnlarge`,
  `hausdorffDist_eq_sInf_ballEnlarge`: normed-enlargement and infimum characterizations for
  `Metric.directedHausdorffDist` and `Metric.hausdorffDist`.
- `Papers.arxiv_2603_03082.supOnCompact`, `exists_mem_eq_supOnCompact`,
  `continuousOn_supOnCompact_compactSubsets`, `continuous_supOnCompact`: supremum functional on
  nonempty compact subsets and its continuity with respect to the Hausdorff distance.

## Source correspondence

- `\label{sec:Preliminaries}`: `hyperRect`, `unitClosedBall`, `ballEnlarge`, `ptBallEnlarge`,
  `compactSubsets`, `Metric.directedHausdorffDist`, `Metric.hausdorffDist`.
- `\label{lem:enlargement_of_compact}`:
  `exists_ballEnlarge_subset_open`.
- `\label{lem:CompactSetsMetric}`:
  `dist_compactSubsets_eq`, `isOpen_compactSubsets`.
- `\label{Lem:SupIsCts}`: `supOnCompact`,
  `continuous_supOnCompact`, `continuousOn_supOnCompact_of_subset`,
  `continuousOn_supOnCompact_compactSubsets`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Metric
open scoped Pointwise Topology

namespace Papers.arxiv_2603_03082

/-! ### Hyper-Intervals, Unit Ball, and Minkowski Enlargement -/

section IntervalsAndBalls

/-- Closed hyper-interval (hyper-rectangle) `{x ∈ Fin n → ℝ | a ≤ x ∧ x ≤ b}` with
componentwise inequalities. -/
def hyperRect {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.Icc a b

theorem hyperRect_def {n : ℕ} (a b : Fin n → ℝ) : hyperRect a b = Set.Icc a b := by
  exact rfl

@[simp, grind =]
theorem mem_hyperRect {n : ℕ} {a b x : Fin n → ℝ} : x ∈ hyperRect a b ↔ a ≤ x ∧ x ≤ b := by
  exact Iff.rfl

/-- Componentwise membership characterization for `hyperRect`. -/
theorem mem_hyperRect_iff_forall {n : ℕ} {a b x : Fin n → ℝ} :
    x ∈ hyperRect a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  simp only [mem_hyperRect, Pi.le_def, forall_and]

/-- Every closed hyper-interval in `Fin n → ℝ` is compact. -/
theorem isCompact_hyperRect {n : ℕ} (a b : Fin n → ℝ) : IsCompact (hyperRect a b) :=
  isCompact_Icc

/-- Every closed hyper-interval in `Fin n → ℝ` is closed. -/
theorem isClosed_hyperRect {n : ℕ} (a b : Fin n → ℝ) : IsClosed (hyperRect a b) :=
  isClosed_Icc

/-- A closed hyper-interval `hyperRect a b` is nonempty whenever `a ≤ b`. -/
theorem nonempty_hyperRect_of_le {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    (hyperRect a b).Nonempty :=
  Set.nonempty_Icc.mpr hab

/-- Closed unit ball `{x : E | ‖x‖ ≤ 1}` in a seminormed additive commutative group. -/
def unitClosedBall (E : Type*) [SeminormedAddCommGroup E] : Set E :=
  Metric.closedBall 0 1

theorem unitClosedBall_def (E : Type*) [SeminormedAddCommGroup E] :
    unitClosedBall E = Metric.closedBall 0 1 := by
  exact rfl

@[simp, grind =]
theorem mem_unitClosedBall {E : Type*} [SeminormedAddCommGroup E] {x : E} :
    x ∈ unitClosedBall E ↔ ‖x‖ ≤ 1 := by
  simp [unitClosedBall]

/-- Zero belongs to the closed unit ball. -/
theorem zero_mem_unitClosedBall (E : Type*) [SeminormedAddCommGroup E] :
    (0 : E) ∈ unitClosedBall E := by
  simp

/-- Minkowski ball enlargement `Ω + δ • unitClosedBall E` of a set `Ω` by radius `δ`. -/
def ballEnlarge {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (δ : ℝ) : Set E :=
  Ω + δ • unitClosedBall E

theorem ballEnlarge_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (δ : ℝ) : ballEnlarge Ω δ = Ω + δ • unitClosedBall E := by
  exact rfl

/-- Pointwise Minkowski ball enlargement `{x} + δ • unitClosedBall E` centered at `x`. -/
def ptBallEnlarge {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (δ : ℝ) : Set E :=
  ({x} : Set E) + δ • unitClosedBall E

theorem ptBallEnlarge_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (δ : ℝ) : ptBallEnlarge x δ = ({x} : Set E) + δ • unitClosedBall E := by
  exact rfl

/-- `ptBallEnlarge x δ` equals `ballEnlarge {x} δ`. -/
theorem ptBallEnlarge_eq_ballEnlarge_singleton {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) (δ : ℝ) : ptBallEnlarge x δ = ballEnlarge {x} δ := by
  exact rfl

section NormedEnlargement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `0 ≤ δ`, the pointwise ball enlargement `ptBallEnlarge x δ` coincides with the closed
ball `Metric.closedBall x δ`. -/
theorem ptBallEnlarge_eq_closedBall_of_nonneg (x : E) {δ : ℝ} (hδ : 0 ≤ δ) :
    ptBallEnlarge x δ = Metric.closedBall x δ := by
  rw [ptBallEnlarge_def, unitClosedBall_def, smul_unitClosedBall_of_nonneg hδ,
    singleton_add_closedBall, add_zero]

/-- For `0 < δ`, the pointwise ball enlargement `ptBallEnlarge x δ` coincides with the closed ball
`Metric.closedBall x δ`. -/
theorem ptBallEnlarge_eq_closedBall (x : E) {δ : ℝ} (hδ : 0 < δ) :
    ptBallEnlarge x δ = Metric.closedBall x δ :=
  ptBallEnlarge_eq_closedBall_of_nonneg x hδ.le

/-- For `0 < δ`, `ballEnlarge Ω δ` equals the union of closed balls of radius `δ` centered at
points of `Ω`. -/
theorem ballEnlarge_eq_biUnion_closedBall (Ω : Set E) {δ : ℝ} (hδ : 0 < δ) :
    ballEnlarge Ω δ = ⋃ x ∈ Ω, Metric.closedBall x δ := by
  rw [ballEnlarge_def, unitClosedBall_def, smul_unitClosedBall_of_nonneg hδ.le]
  ext z
  simp only [Set.mem_add, Metric.mem_closedBall, dist_zero_right, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨x, hx, ?_⟩
    simpa [dist_eq_norm] using hy
  · rintro ⟨x, hx, hzx⟩
    refine ⟨x, hx, z - x, ?_, add_sub_cancel x z⟩
    simpa [dist_eq_norm] using hzx

/-- Membership characterization for `ballEnlarge Ω δ` when `0 < δ`. -/
theorem mem_ballEnlarge_iff {Ω : Set E} {δ : ℝ} (hδ : 0 < δ) {z : E} :
    z ∈ ballEnlarge Ω δ ↔ ∃ x ∈ Ω, dist z x ≤ δ := by
  rw [ballEnlarge_eq_biUnion_closedBall Ω hδ]
  simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop]

/-- For a compact set `Ω` and `0 < δ`, `ballEnlarge Ω δ` coincides with `Metric.cthickening δ Ω`.
-/
theorem ballEnlarge_eq_cthickening {Ω : Set E} (hΩ : IsCompact Ω) {δ : ℝ}
    (hδ : 0 < δ) : ballEnlarge Ω δ = Metric.cthickening δ Ω := by
  rw [ballEnlarge_eq_biUnion_closedBall Ω hδ, hΩ.cthickening_eq_biUnion_closedBall hδ.le]

/-- A set `Ω` is contained in `ballEnlarge Ω δ` for every `0 ≤ δ`. -/
theorem self_subset_ballEnlarge (Ω : Set E) {δ : ℝ} (hδ : 0 ≤ δ) : Ω ⊆ ballEnlarge Ω δ := by
  rw [ballEnlarge_def, unitClosedBall_def, smul_unitClosedBall_of_nonneg hδ]
  intro x hx
  exact ⟨x, hx, 0, Metric.mem_closedBall_self hδ, add_zero x⟩

/-- Monotonicity of `ballEnlarge` in both the set and positive radius arguments. -/
theorem ballEnlarge_mono {Ω₁ Ω₂ : Set E} (h : Ω₁ ⊆ Ω₂) {δ₁ δ₂ : ℝ} (hδ0 : 0 < δ₁)
    (hδ : δ₁ ≤ δ₂) : ballEnlarge Ω₁ δ₁ ⊆ ballEnlarge Ω₂ δ₂ := by
  intro z hz
  obtain ⟨x, hx, hzx⟩ := (mem_ballEnlarge_iff hδ0).mp hz
  exact (mem_ballEnlarge_iff (hδ0.trans_le hδ)).mpr ⟨x, h hx, hzx.trans hδ⟩

/-- Iterated Minkowski ball enlargement adds radii:
`ballEnlarge (ballEnlarge Ω δ₁) δ₂ = ballEnlarge Ω (δ₁ + δ₂)` for positive `δ₁, δ₂`. -/
theorem ballEnlarge_ballEnlarge (Ω : Set E) {δ₁ δ₂ : ℝ} (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) :
    ballEnlarge (ballEnlarge Ω δ₁) δ₂ = ballEnlarge Ω (δ₁ + δ₂) := by
  ext z
  simp only [ballEnlarge_def, unitClosedBall_def, smul_unitClosedBall_of_nonneg h₁.le,
    smul_unitClosedBall_of_nonneg h₂.le, smul_unitClosedBall_of_nonneg (add_pos h₁ h₂).le,
    Set.mem_add, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨w, ⟨x, hx, y₁, hy₁, rfl⟩, y₂, hy₂, rfl⟩
    refine ⟨x, hx, y₁ + y₂, ?_, (add_assoc x y₁ y₂).symm⟩
    exact (norm_add_le y₁ y₂).trans (add_le_add hy₁ hy₂)
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hsum : 0 < δ₁ + δ₂ := add_pos h₁ h₂
    let u : E := (δ₁ + δ₂)⁻¹ • y
    refine ⟨x + δ₁ • u, ⟨x, hx, δ₁ • u, ?_, rfl⟩, δ₂ • u, ?_, ?_⟩
    · dsimp only [u]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h₁.le,
        Real.norm_of_nonneg (inv_nonneg.mpr hsum.le)]
      calc
        δ₁ * ((δ₁ + δ₂)⁻¹ * ‖y‖) ≤ δ₁ * ((δ₁ + δ₂)⁻¹ * (δ₁ + δ₂)) := by gcongr
        _ = δ₁ := by rw [inv_mul_cancel₀ hsum.ne', mul_one]
    · dsimp only [u]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h₂.le,
        Real.norm_of_nonneg (inv_nonneg.mpr hsum.le)]
      calc
        δ₂ * ((δ₁ + δ₂)⁻¹ * ‖y‖) ≤ δ₂ * ((δ₁ + δ₂)⁻¹ * (δ₁ + δ₂)) := by gcongr
        _ = δ₂ := by rw [inv_mul_cancel₀ hsum.ne', mul_one]
    · rw [add_assoc, ← add_smul]
      simp only [u, smul_smul, mul_inv_cancel₀ hsum.ne', one_smul]

end NormedEnlargement

end IntervalsAndBalls

/-! ### Nonempty Compact Subsets and Metric Structure -/

section CompactSubsets

/-- The collection of nonempty compact subsets of a set `X` inside a topological space `α`. -/
def compactSubsets {α : Type*} [TopologicalSpace α] (X : Set α) :
    Set (TopologicalSpace.NonemptyCompacts α) :=
  {Ω | (Ω : Set α) ⊆ X}

theorem compactSubsets_def {α : Type*} [TopologicalSpace α] (X : Set α) :
    compactSubsets X = {Ω : TopologicalSpace.NonemptyCompacts α | (Ω : Set α) ⊆ X} := by
  exact rfl

@[simp, grind =]
theorem mem_compactSubsets {α : Type*} [TopologicalSpace α] {X : Set α}
    {Ω : TopologicalSpace.NonemptyCompacts α} : Ω ∈ compactSubsets X ↔ (Ω : Set α) ⊆ X := by
  exact Iff.rfl

/-- Monotonicity of `compactSubsets` under set inclusion. -/
theorem compactSubsets_mono {α : Type*} [TopologicalSpace α] {X Y : Set α} (hXY : X ⊆ Y) :
    compactSubsets X ⊆ compactSubsets Y := fun _ hΩ ↦
  hΩ.trans hXY

/-- Singleton set `{x}` packaged as an element of `TopologicalSpace.NonemptyCompacts α`. -/
def singletonCompact {α : Type*} [TopologicalSpace α] (x : α) :
    TopologicalSpace.NonemptyCompacts α :=
  ⟨⟨{x}, isCompact_singleton⟩, Set.singleton_nonempty x⟩

@[simp, grind =]
theorem coe_singletonCompact {α : Type*} [TopologicalSpace α] (x : α) :
    ((singletonCompact x : TopologicalSpace.NonemptyCompacts α) : Set α) = {x} := by
  exact rfl

theorem singletonCompact_mem_compactSubsets_iff {α : Type*} [TopologicalSpace α]
    {X : Set α} {x : α} : singletonCompact x ∈ compactSubsets X ↔ x ∈ X := by
  simp [mem_compactSubsets]

/-- Injectivity of `singletonCompact : α → TopologicalSpace.NonemptyCompacts α`. -/
theorem singletonCompact_injective {α : Type*} [TopologicalSpace α] :
    Function.Injective (singletonCompact : α → TopologicalSpace.NonemptyCompacts α) := by
  intro x y hxy
  have hset : ({x} : Set α) = {y} := by
    simpa only [coe_singletonCompact] using congrArg SetLike.coe hxy
  exact Set.singleton_eq_singleton_iff.mp hset

@[simp]
theorem dist_singletonCompact {E : Type*} [MetricSpace E] (x y : E) :
    dist (singletonCompact x) (singletonCompact y) = dist x y := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_singletonCompact, coe_singletonCompact,
    Metric.hausdorffDist_singleton]

/-- `singletonCompact` is an isometric embedding from `E` into `NonemptyCompacts E`. -/
theorem isometry_singletonCompact {E : Type*} [MetricSpace E] :
    Isometry (singletonCompact : E → TopologicalSpace.NonemptyCompacts E) :=
  Isometry.of_dist_eq dist_singletonCompact

/-- `singletonCompact` is continuous from `E` to `NonemptyCompacts E`. -/
@[continuity, fun_prop]
theorem continuous_singletonCompact {E : Type*} [MetricSpace E] :
    Continuous (singletonCompact : E → TopologicalSpace.NonemptyCompacts E) :=
  isometry_singletonCompact.continuous

/-- Every nonempty compact subset `Ω` of an open set `X` admits a positive radius `δ` whose
Minkowski ball enlargement `ballEnlarge Ω δ` remains inside `X`. -/
theorem exists_ballEnlarge_subset_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX : IsOpen X) {Ω : TopologicalSpace.NonemptyCompacts E}
    (hΩ : Ω ∈ compactSubsets X) : ∃ δ > 0, ballEnlarge (Ω : Set E) δ ⊆ X := by
  obtain ⟨δ, hδ, hsub⟩ := Ω.isCompact.exists_cthickening_subset_open hX hΩ
  exact ⟨δ, hδ, (ballEnlarge_eq_cthickening Ω.isCompact hδ).symm ▸ hsub⟩

/-- Distance on the subtype `↥(compactSubsets X)` coincides with `Metric.hausdorffDist`. -/
theorem dist_compactSubsets_eq {E : Type*} [MetricSpace E] {X : Set E}
    (Ω Γ : ↥(compactSubsets X)) :
    dist Ω Γ =
      Metric.hausdorffDist ((Ω : TopologicalSpace.NonemptyCompacts E) : Set E)
        ((Γ : TopologicalSpace.NonemptyCompacts E) : Set E) := by
  exact rfl

/-- If `X` is open in a metric space `E`, then `compactSubsets X` is open in
`TopologicalSpace.NonemptyCompacts E` with respect to the Hausdorff metric. -/
theorem isOpen_compactSubsets {E : Type*} [MetricSpace E] {X : Set E} (hX : IsOpen X) :
    IsOpen (compactSubsets X) := by
  rw [Metric.isOpen_iff]
  intro Ω hΩ
  obtain ⟨δ, hδ, hsub⟩ := Ω.isCompact.exists_cthickening_subset_open hX hΩ
  refine ⟨δ, hδ, fun Γ hΓ ↦ ?_⟩
  rw [Metric.mem_ball, TopologicalSpace.NonemptyCompacts.dist_eq] at hΓ
  intro y hy
  obtain ⟨x, hx, hyx⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hΓ (edist_ne_top Γ Ω)
  exact hsub (Metric.mem_cthickening_of_dist_le y x δ (Ω : Set E) hx hyx.le)

end CompactSubsets

/-! ### Directed and Symmetric Hausdorff Enlargement Characterizations -/

section HausdorffDistances

variable {E : Type*} [PseudoMetricSpace E]

/-- Upper bound criterion for `Metric.directedHausdorffDist` valid for arbitrary sets `Ω` whenever
`0 ≤ r` and `Metric.infDist x Γ ≤ r` for all `x ∈ Ω`. -/
theorem directedHausdorffDist_le_of_forall_infDist_le {Ω Γ : Set E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ Ω, Metric.infDist x Γ ≤ r) :
    Metric.directedHausdorffDist Ω Γ ≤ r := by
  rw [Metric.directedHausdorffDist_def]
  rcases ((fun x ↦ Metric.infDist x Γ) '' Ω).eq_empty_or_nonempty with hempty | hne
  · rw [hempty, Real.sSup_empty]
    exact hr
  · refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

/-- For nonempty compact sets `Ω` and `Γ`,
`Metric.directedHausdorffDist Ω Γ ≤ Metric.hausdorffDist Ω Γ`. -/
theorem directedHausdorffDist_le_hausdorffDist {Ω Γ : Set E} (hΩ : IsCompact Ω)
    (hΩne : Ω.Nonempty) (hΓ : IsCompact Γ) (hΓne : Γ.Nonempty) :
    Metric.directedHausdorffDist Ω Γ ≤ Metric.hausdorffDist Ω Γ := by
  rw [← Metric.max_directedHausdorffDist_eq_hausdorffDist hΩ hΩne hΓ hΓne]
  exact le_max_left _ _

end HausdorffDistances

section HausdorffEnlargements

/-- On nonempty compact sets, `Metric.directedHausdorffDist (Ω : Set E) (Γ : Set E) ≤ dist Ω Γ`. -/
theorem directedHausdorffDist_le_dist {E : Type*} [MetricSpace E]
    (Ω Γ : TopologicalSpace.NonemptyCompacts E) :
    Metric.directedHausdorffDist (Ω : Set E) (Γ : Set E) ≤ dist Ω Γ := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  exact directedHausdorffDist_le_hausdorffDist Ω.isCompact Ω.nonempty Γ.isCompact Γ.nonempty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For nonempty compact sets `Ω, Γ` and `0 < ε`, `(Ω : Set E) ⊆ ballEnlarge (Γ : Set E) ε`
holds if and only if `Metric.directedHausdorffDist (Ω : Set E) (Γ : Set E) ≤ ε`. -/
theorem subset_ballEnlarge_iff_directedHausdorffDist_le
    {Ω Γ : TopologicalSpace.NonemptyCompacts E} {ε : ℝ} (hε : 0 < ε) :
    (Ω : Set E) ⊆ ballEnlarge (Γ : Set E) ε ↔
      Metric.directedHausdorffDist (Ω : Set E) (Γ : Set E) ≤ ε := by
  rw [Metric.directedHausdorffDist_le_iff Ω.isCompact Ω.nonempty]
  constructor
  · intro hsub x hx
    obtain ⟨y, hy, hxy⟩ := (mem_ballEnlarge_iff hε).mp (hsub hx)
    exact (Metric.infDist_le_dist_of_mem hy).trans hxy
  · intro hle x hx
    obtain ⟨y, hy, hxy⟩ := Γ.isCompact.exists_infDist_eq_dist Γ.nonempty x
    refine (mem_ballEnlarge_iff hε).mpr ⟨y, hy, ?_⟩
    rw [← hxy]
    exact hle x hx

/-- Directed Hausdorff distance between nonempty compact sets equals the infimum of all `ε > 0`
satisfying `(Ω : Set E) ⊆ ballEnlarge (Γ : Set E) ε`. -/
theorem directedHausdorffDist_eq_sInf_ballEnlarge (Ω Γ : TopologicalSpace.NonemptyCompacts E) :
    Metric.directedHausdorffDist (Ω : Set E) (Γ : Set E) =
      sInf {ε : ℝ | 0 < ε ∧ (Ω : Set E) ⊆ ballEnlarge (Γ : Set E) ε} := by
  let S : Set ℝ := {ε : ℝ | 0 < ε ∧ (Ω : Set E) ⊆ ballEnlarge (Γ : Set E) ε}
  let d : ℝ := Metric.directedHausdorffDist (Ω : Set E) (Γ : Set E)
  have hd0 : 0 ≤ d := Metric.directedHausdorffDist_nonneg
  have hS_ne : S.Nonempty := ⟨d + 1, by linarith,
    (subset_ballEnlarge_iff_directedHausdorffDist_le (by linarith)).mpr (by linarith)⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro ε ⟨hε, hsub⟩
    exact (subset_ballEnlarge_iff_directedHausdorffDist_le hε).mp hsub
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hmem : d + η ∈ S :=
      ⟨by linarith,
        (subset_ballEnlarge_iff_directedHausdorffDist_le (by linarith)).mpr (by linarith)⟩
    exact csInf_le ⟨0, fun ε hε ↦ hε.1.le⟩ hmem

/-- Symmetric Hausdorff distance between nonempty compact sets equals the infimum of all
`ε > 0` satisfying mutual `ballEnlarge` inclusions. -/
theorem hausdorffDist_eq_sInf_ballEnlarge (Ω Γ : TopologicalSpace.NonemptyCompacts E) :
    Metric.hausdorffDist (Ω : Set E) (Γ : Set E) =
      sInf {ε : ℝ | 0 < ε ∧ (Ω : Set E) ⊆ ballEnlarge (Γ : Set E) ε ∧
        (Γ : Set E) ⊆ ballEnlarge (Ω : Set E) ε} := by
  let S : Set ℝ := {ε : ℝ | 0 < ε ∧ (Ω : Set E) ⊆ ballEnlarge (Γ : Set E) ε ∧
    (Γ : Set E) ⊆ ballEnlarge (Ω : Set E) ε}
  let d : ℝ := Metric.hausdorffDist (Ω : Set E) (Γ : Set E)
  have hsym :
      max (Metric.directedHausdorffDist (Ω : Set E) (Γ : Set E))
        (Metric.directedHausdorffDist (Γ : Set E) (Ω : Set E)) = d :=
    Metric.max_directedHausdorffDist_eq_hausdorffDist Ω.isCompact Ω.nonempty Γ.isCompact Γ.nonempty
  have hiff : ∀ {ε : ℝ}, 0 < ε → (ε ∈ S ↔ d ≤ ε) := fun {ε} hε ↦ by
    change (0 < ε ∧ (Ω : Set E) ⊆ ballEnlarge (Γ : Set E) ε ∧
      (Γ : Set E) ⊆ ballEnlarge (Ω : Set E) ε) ↔ d ≤ ε
    rw [subset_ballEnlarge_iff_directedHausdorffDist_le hε,
      subset_ballEnlarge_iff_directedHausdorffDist_le hε, ← hsym, max_le_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hε, h⟩⟩
  have hd0 : 0 ≤ d := Metric.hausdorffDist_nonneg
  have hS_ne : S.Nonempty := ⟨d + 1, (hiff (by linarith)).mpr (by linarith)⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne fun ε hε ↦ (hiff hε.1).mp hε
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    exact csInf_le ⟨0, fun ε hε ↦ hε.1.le⟩ ((hiff (by linarith)).mpr (by linarith))

end HausdorffEnlargements

/-! ### Supremum Functional on Nonempty Compact Subsets -/

section SupOnCompact

/-- Supremum of a real-valued function `g : E → ℝ` over a nonempty compact subset `X`. -/
def supOnCompact {E : Type*} [TopologicalSpace E] (g : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) : ℝ :=
  sSup (g '' (X : Set E))

theorem supOnCompact_def {E : Type*} [TopologicalSpace E] (g : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    supOnCompact g X = sSup (g '' (X : Set E)) := by
  exact rfl

/-- Attainment of the supremum `supOnCompact g X` when `g` is continuous on `X`. -/
theorem exists_mem_eq_supOnCompact {E : Type*} [TopologicalSpace E] {g : E → ℝ}
    {X : TopologicalSpace.NonemptyCompacts E} (hg : ContinuousOn g (X : Set E)) :
    ∃ x ∈ (X : Set E), g x = supOnCompact g X := by
  obtain ⟨x, hx, hmax⟩ := X.isCompact.exists_isMaxOn X.nonempty hg
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · exact le_csSup (X.isCompact.image_of_continuousOn hg).bddAbove ⟨x, hx, rfl⟩
  · refine csSup_le (X.nonempty.image g) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy

/-- Pointwise upper bound `g x ≤ supOnCompact g X` for `x ∈ X` when `g` is continuous on `X`. -/
theorem le_supOnCompact {E : Type*} [TopologicalSpace E] {g : E → ℝ}
    {X : TopologicalSpace.NonemptyCompacts E} (hg : ContinuousOn g (X : Set E))
    {x : E} (hx : x ∈ (X : Set E)) : g x ≤ supOnCompact g X :=
  le_csSup (X.isCompact.image_of_continuousOn hg).bddAbove ⟨x, hx, rfl⟩

/-- Characterization of upper bounds on `supOnCompact g X` when `g` is continuous on `X`. -/
theorem supOnCompact_le_iff {E : Type*} [TopologicalSpace E] {g : E → ℝ}
    {X : TopologicalSpace.NonemptyCompacts E} (hg : ContinuousOn g (X : Set E)) {c : ℝ} :
    supOnCompact g X ≤ c ↔ ∀ x ∈ (X : Set E), g x ≤ c := by
  rw [supOnCompact_def,
    csSup_le_iff (X.isCompact.image_of_continuousOn hg).bddAbove (X.nonempty.image g)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Monotonicity of `supOnCompact` with respect to set inclusion when `g` is continuous on `Y`. -/
theorem supOnCompact_mono {E : Type*} [TopologicalSpace E] {g : E → ℝ}
    {X Y : TopologicalSpace.NonemptyCompacts E} (hXY : (X : Set E) ⊆ (Y : Set E))
    (hg : ContinuousOn g (Y : Set E)) : supOnCompact g X ≤ supOnCompact g Y := by
  rw [supOnCompact_le_iff (hg.mono hXY)]
  exact fun x hx ↦ le_supOnCompact hg (hXY hx)

@[simp]
theorem supOnCompact_singletonCompact {E : Type*} [TopologicalSpace E] (g : E → ℝ) (x : E) :
    supOnCompact g (singletonCompact x) = g x := by
  simp [supOnCompact_def]

/-- `supOnCompact (fun x ↦ Metric.infDist x A) X` equals
`Metric.directedHausdorffDist (X : Set E) A`. -/
theorem supOnCompact_infDist_eq_directedHausdorffDist {E : Type*} [PseudoMetricSpace E]
    (A : Set E) (X : TopologicalSpace.NonemptyCompacts E) :
    supOnCompact (fun x ↦ Metric.infDist x A) X =
      Metric.directedHausdorffDist (X : Set E) A := by
  exact rfl

/-- If `g : E → ℝ` is continuous on `U : Set E`, then `supOnCompact g` is continuous on
`compactSubsets U` with respect to the Hausdorff distance. -/
theorem continuousOn_supOnCompact_compactSubsets {E : Type*} [MetricSpace E] {g : E → ℝ}
    {U : Set E} (hg : ContinuousOn g U) :
    ContinuousOn (supOnCompact g) (compactSubsets U) := by
  rw [Metric.continuousOn_iff]
  intro X hXU ε hε
  have hloc : ∀ x : ↥(X : Set E),
      ∃ δ > 0, ∀ y ∈ U, dist y x.1 < δ → dist (g y) (g x.1) < ε / 2 := fun x ↦
    Metric.continuousWithinAt_iff.mp (hg x.1 (hXU x.2)) (ε / 2) (half_pos hε)
  choose δ hδ hcont using hloc
  obtain ⟨s, hs⟩ := X.isCompact.elim_finite_subcover
    (fun x : ↥(X : Set E) ↦ Metric.ball x.1 (δ x / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr
      ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hδ ⟨x, hx⟩))⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := X.nonempty
    obtain ⟨c, hc, _⟩ := Set.mem_iUnion₂.mp (hs hx₀)
    exact ⟨c, hc⟩
  let δ₀ : ℝ := s.inf' hs_ne (fun c ↦ δ c / 2)
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun c _ ↦ half_pos (hδ c)
  refine ⟨δ₀, hδ₀, fun Y hYU hYX ↦ ?_⟩
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hYX
  have hfin : Metric.hausdorffEDist (Y : Set E) (X : Set E) ≠ ⊤ := edist_ne_top Y X
  have hclose : ∀ x ∈ (X : Set E), ∀ y ∈ (Y : Set E), dist x y < δ₀ →
      |g x - g y| < ε := by
    intro x hx y hy hxy
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hδc : δ₀ ≤ δ c / 2 := Finset.inf'_le _ hc
    have hxc' : dist x c.1 < δ c :=
      (Metric.mem_ball.mp hxc).trans (half_lt_self (hδ c))
    have hyc' : dist y c.1 < δ c := by
      calc
        dist y c.1 ≤ dist y x + dist x c.1 := dist_triangle y x c.1
        _ < δ₀ + δ c / 2 := add_lt_add (by rwa [dist_comm]) (Metric.mem_ball.mp hxc)
        _ ≤ δ c / 2 + δ c / 2 := by gcongr
        _ = δ c := add_halves (δ c)
    have hx_dist := hcont c x (hXU hx) hxc'
    have hy_dist := hcont c y (hYU hy) hyc'
    rw [← Real.dist_eq]
    calc
      dist (g x) (g y) ≤ dist (g x) (g c.1) + dist (g c.1) (g y) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hx_dist (by rwa [dist_comm] at hy_dist)
      _ = ε := add_halves ε
  obtain ⟨x₁, hx₁, hx₁_sup⟩ := exists_mem_eq_supOnCompact (hg.mono hXU)
  obtain ⟨y₁, hy₁, hxy₁⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hx₁ hYX hfin
  have h_XY : supOnCompact g X - supOnCompact g Y < ε := by
    have h1 : g x₁ - g y₁ < ε :=
      (le_abs_self _).trans_lt (hclose x₁ hx₁ y₁ hy₁ (by rwa [dist_comm]))
    have h2 : g y₁ ≤ supOnCompact g Y := le_supOnCompact (hg.mono hYU) hy₁
    linarith [hx₁_sup]
  obtain ⟨y₂, hy₂, hy₂_sup⟩ := exists_mem_eq_supOnCompact (hg.mono hYU)
  obtain ⟨x₂, hx₂, hyx₂⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy₂ hYX hfin
  have h_YX : supOnCompact g Y - supOnCompact g X < ε := by
    have h1 : g y₂ - g x₂ < ε := (le_abs_self _).trans_lt (by
      rw [abs_sub_comm]
      exact hclose x₂ hx₂ y₂ hy₂ (by rwa [dist_comm] at hyx₂))
    have h2 : g x₂ ≤ supOnCompact g X := le_supOnCompact (hg.mono hXU) hx₂
    linarith [hy₂_sup]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- If `g : E → ℝ` is globally continuous, then `supOnCompact g` is continuous on
`TopologicalSpace.NonemptyCompacts E`. -/
@[continuity, fun_prop]
theorem continuous_supOnCompact {E : Type*} [MetricSpace E] {g : E → ℝ} (hg : Continuous g) :
    Continuous (supOnCompact g) := by
  rw [← continuousOn_univ]
  have huniv :
      (Set.univ : Set (TopologicalSpace.NonemptyCompacts E)) = compactSubsets Set.univ := by
    ext
    simp
  rw [huniv]
  exact continuousOn_supOnCompact_compactSubsets hg.continuousOn

/-- If `g : E → ℝ` is globally continuous, then `supOnCompact g` is continuous on any subset
`D` of `TopologicalSpace.NonemptyCompacts E`. -/
theorem continuousOn_supOnCompact_of_subset {E : Type*} [MetricSpace E] {g : E → ℝ}
    {D : Set (TopologicalSpace.NonemptyCompacts E)} (hg : Continuous g) :
    ContinuousOn (supOnCompact g) D :=
  (continuous_supOnCompact hg).continuousOn

/-- If `g : E → ℝ` is continuous on `U`, then `supOnCompact g` is continuous on any subset
`D ⊆ compactSubsets U`. -/
theorem continuousOn_supOnCompact_of_subset_compactSubsets {E : Type*} [MetricSpace E]
    {g : E → ℝ} {U : Set E} {D : Set (TopologicalSpace.NonemptyCompacts E)}
    (hDU : D ⊆ compactSubsets U) (hg : ContinuousOn g U) :
    ContinuousOn (supOnCompact g) D :=
  (continuousOn_supOnCompact_compactSubsets hg).mono hDU

end SupOnCompact

end Papers.arxiv_2603_03082

end
