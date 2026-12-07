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

public import Papers.arxiv_2603_03082.StageCosts

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Set-Valued Value Function Characterizations, Positive Definiteness, and Continuity

This module formalizes the sublevel and compact-subset characterizations of the safe robust domain
of uniform attraction (DOUA) and safe robust domain of attraction (DOA) via the set-valued value
functions $\mathcal{V}$ and $\mathcal{W}$, together with positive definiteness, set-inclusion
monotonicity, finite-valuedness and Hausdorff continuity of $\mathcal{V}$ on
$\mathcal{K}(\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}})$, boundary blow-up
$\mathcal{V}(X_k) \to \infty$, and global Hausdorff continuity of $\mathcal{V}$ and $\mathcal{W}$
on $\mathcal{K}(E)$ from Section V and Section V.A of Serry, Fitzsimmons, and Liu
(`arXiv:2603.03082v1`) in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_03082.sublevelVInfty`, `sublevelWOne`, `sublevelVInfty_eq_sublevelWOne`:
  singleton finiteness locus $\mathbb{V}_\infty = \{x \in E \mid \mathcal{V}(\{x\}) < \infty\}$
  and strict $1$-sublevel set $\mathbb{W}_1 = \{x \in E \mid \mathcal{W}(\{x\}) < 1\}$.
- `Papers.arxiv_2603_03082.summable_stageCostPsiReal_of_mem_compactSubsets_safeRobustDOUA`,
  `valueVReal_eq_tsum_stageCostPsiReal`,
  `mem_compactSubsets_safeRobustDOUA_iff_valueV_lt_top`,
  `mem_compactSubsets_safeRobustDOUA_iff_valueW_lt_one`,
  `sublevelVInfty_eq_safeRobustDOUA`, `sublevelWOne_eq_safeRobustDOUA`,
  `sublevelVInfty_eq_safeRobustDOA`, `sublevelWOne_eq_safeRobustDOA`: summability of stage costs
  and exact characterizations of $\mathcal{K}(\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}})$,
  $\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}}$, and $\mathcal{D}_{\mathcal{A}}^{\mathcal{X}}$.
- `Papers.arxiv_2603_03082.valueV_eq_zero_iff_subset`, `valueV_pos_iff_not_subset`,
  `valueW_eq_zero_iff_subset`, `valueW_pos_iff_not_subset`, `valueV_mono`, `valueW_mono`:
  positive definiteness relative to a robust invariant set $\mathcal{A}$ and monotonicity with
  respect to set inclusion.
- `Papers.arxiv_2603_03082.continuousOn_valueVReal_compactSubsets_safeRobustDOUA`,
  `continuousOn_valueV_compactSubsets_safeRobustDOUA`,
  `tendsto_valueV_top_of_not_mem_compactSubsets`,
  `tendsto_valueV_top_of_inter_frontier_nonempty`, `continuous_valueV`, `continuous_valueW`:
  Hausdorff continuity on $\mathcal{K}(\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}})$, boundary
  divergence to $\infty$, and global continuity on $\mathcal{K}(E)$.

## Source correspondence

- `\label{thm:DOASublevel}` and compact-subset finiteness (`ArxiV.tex:705-769`):
  `sublevelVInfty`, `sublevelWOne`, `sublevelVInfty_eq_sublevelWOne`,
  `mem_compactSubsets_safeRobustDOUA_iff_valueV_lt_top`,
  `mem_compactSubsets_safeRobustDOUA_iff_valueW_lt_one`,
  `sublevelVInfty_eq_safeRobustDOUA`, `sublevelWOne_eq_safeRobustDOUA`,
  `sublevelVInfty_eq_safeRobustDOA`, `sublevelWOne_eq_safeRobustDOA`.
- `\label{sec:VFProperties}` positive definiteness (`ArxiV.tex:800-805`) and
  `\label{lem:Monotonicity}` (`ArxiV.tex:806-814`):
  `valueV_eq_zero_iff_subset`, `valueV_pos_iff_not_subset`, `valueW_eq_zero_iff_subset`,
  `valueW_pos_iff_not_subset`, `valueV_mono`, `valueW_mono`.
- `\label{thm:VCts}` (`ArxiV.tex:825-903`):
  `summable_stageCostPsiReal_of_mem_compactSubsets_safeRobustDOUA`,
  `valueVReal_eq_tsum_stageCostPsiReal`,
  `continuousOn_valueVReal_compactSubsets_safeRobustDOUA`,
  `continuousOn_valueV_compactSubsets_safeRobustDOUA`,
  `continuousOn_valueVReal_compactSubsets_safeRobustDOA`,
  `continuousOn_valueV_compactSubsets_safeRobustDOA`.
- `\label{thm:DOABoundary}` and global continuity (`ArxiV.tex:905-976`):
  `tendsto_valueV_top_of_not_mem_compactSubsets`,
  `tendsto_valueV_top_of_inter_frontier_nonempty`, `continuous_valueV`, `continuous_valueW`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Pointwise Topology ENNReal NNReal

namespace Papers.arxiv_2603_03082

/-! ### Singleton Sublevel Loci $\mathbb{V}_\infty$ and $\mathbb{W}_1$ -/

section SublevelDefs

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- Finiteness locus $\mathbb{V}_\infty = \{x \in E \mid \mathcal{V}(\{x\}) < \infty\}$ of the
set-valued value function `valueV` evaluated on singletons. -/
def sublevelVInfty (f : E × F → E) (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) : Set E :=
  {x : E | valueV f hf W γ α (singletonCompact x) < ⊤}

theorem sublevelVInfty_def (f : E × F → E) (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ) :
    sublevelVInfty f hf W γ α = {x : E | valueV f hf W γ α (singletonCompact x) < ⊤} := by
  exact rfl

@[simp, grind =]
theorem mem_sublevelVInfty {f : E × F → E} {hf : Continuous f}
    {W : TopologicalSpace.NonemptyCompacts F} {γ : E → ENNReal} {α : E → ℝ} {x : E} :
    x ∈ sublevelVInfty f hf W γ α ↔ valueV f hf W γ α (singletonCompact x) < ⊤ := by
  exact Iff.rfl

/-- Strict $1$-sublevel set $\mathbb{W}_1 = \{x \in E \mid \mathcal{W}(\{x\}) < 1\}$ of the
Kruzhkov-transformed value function `valueW` evaluated on singletons. -/
def sublevelWOne (f : E × F → E) (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) : Set E :=
  {x : E | valueW f hf W γ α (singletonCompact x) < 1}

theorem sublevelWOne_def (f : E × F → E) (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ) :
    sublevelWOne f hf W γ α = {x : E | valueW f hf W γ α (singletonCompact x) < 1} := by
  exact rfl

@[simp, grind =]
theorem mem_sublevelWOne {f : E × F → E} {hf : Continuous f}
    {W : TopologicalSpace.NonemptyCompacts F} {γ : E → ENNReal} {α : E → ℝ} {x : E} :
    x ∈ sublevelWOne f hf W γ α ↔ valueW f hf W γ α (singletonCompact x) < 1 := by
  exact Iff.rfl

/-- Equality $\mathbb{V}_\infty = \mathbb{W}_1$ between the singleton finiteness locus of `valueV`
and the strict $1$-sublevel set of `valueW`. -/
theorem sublevelVInfty_eq_sublevelWOne (f : E × F → E) (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ) :
    sublevelVInfty f hf W γ α = sublevelWOne f hf W γ α := by
  ext x
  rw [mem_sublevelVInfty, mem_sublevelWOne, valueW_lt_one_iff_valueV_lt_top]

end SublevelDefs

/-! ### Positive Definiteness and Set-Inclusion Monotonicity -/

section PositiveDefiniteness

variable {E F : Type*} [MetricSpace E] [TopologicalSpace F] {f : E × F → E}
  {Xcal : Set E} {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ}
  {γ : E → ENNReal} {α : E → ℝ} {X : TopologicalSpace.NonemptyCompacts E}

/-- Positive definiteness of `valueV` with respect to a robust invariant set `A`: for `0 < p`,
`valueV f hf W γ α X = 0` holds if and only if `(X : Set E) ⊆ (A : Set E)`. -/
theorem valueV_eq_zero_iff_subset (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (hA : IsRobustInvariantSet f (W : Set F) Xcal A) (hp : 0 < p) (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha (A : Set E) p α) :
    valueV f hf W γ α X = 0 ↔ (X : Set E) ⊆ (A : Set E) := by
  rw [valueV_def, tsum_eq_zero_iff]
  constructor
  · intro hall
    have h0 := hall 0
    rw [reachableSet_zero] at h0
    exact (stageCostPsi_eq_zero_iff_subset hγ hα hp).mp h0
  · intro hsub k
    rw [stageCostPsi_eq_zero_iff_subset hγ hα hp]
    exact (reachableSet_mono f hf W hsub k).trans (hA.reachableSet_subset hf k)

/-- Strict positivity characterization of `valueV` relative to a robust invariant set `A`: for
`0 < p`, `0 < valueV f hf W γ α X` holds if and only if `¬ ((X : Set E) ⊆ (A : Set E))`. -/
theorem valueV_pos_iff_not_subset (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (hA : IsRobustInvariantSet f (W : Set F) Xcal A) (hp : 0 < p) (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha (A : Set E) p α) :
    0 < valueV f hf W γ α X ↔ ¬ ((X : Set E) ⊆ (A : Set E)) := by
  rw [pos_iff_ne_zero, Ne, valueV_eq_zero_iff_subset hf W hA hp hγ hα]

/-- Positive definiteness of `valueW` with respect to a robust invariant set `A`: for `0 < p`,
`valueW f hf W γ α X = 0` holds if and only if `(X : Set E) ⊆ (A : Set E)`. -/
theorem valueW_eq_zero_iff_subset (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (hA : IsRobustInvariantSet f (W : Set F) Xcal A) (hp : 0 < p) (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha (A : Set E) p α) :
    valueW f hf W γ α X = 0 ↔ (X : Set E) ⊆ (A : Set E) := by
  rw [valueW_eq_zero_iff_valueV_eq_zero, valueV_eq_zero_iff_subset hf W hA hp hγ hα]

/-- Strict positivity characterization of `valueW` relative to a robust invariant set `A`: for
`0 < p`, `0 < valueW f hf W γ α X` holds if and only if `¬ ((X : Set E) ⊆ (A : Set E))`. -/
theorem valueW_pos_iff_not_subset (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (hA : IsRobustInvariantSet f (W : Set F) Xcal A) (hp : 0 < p) (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha (A : Set E) p α) :
    0 < valueW f hf W γ α X ↔ ¬ ((X : Set E) ⊆ (A : Set E)) := by
  rw [← valueW_eq_zero_iff_subset hf W hA hp hγ hα]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (valueW_nonneg f hf W γ α X) (Ne.symm h)⟩

end PositiveDefiniteness

section Monotonicity

variable {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F]

/-- Monotonicity of `valueV` with respect to set inclusion on `NonemptyCompacts E`. -/
theorem valueV_mono (f : E × F → E) (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    {A : Set E} {p : ℝ} (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α)
    {X Y : TopologicalSpace.NonemptyCompacts E} (hXY : (X : Set E) ⊆ (Y : Set E)) :
    valueV f hf W γ α X ≤ valueV f hf W γ α Y := by
  rw [valueV_def, valueV_def]
  exact tsum_le_tsum fun k ↦ stageCostPsi_mono γ hα (reachableSet_mono f hf W hXY k)

/-- Monotonicity of `valueVReal` on subsets where the larger set has finite `valueV`. -/
theorem valueVReal_mono_of_lt_top {f : E × F → E} {hf : Continuous f}
    {W : TopologicalSpace.NonemptyCompacts F} {A : Set E} {p : ℝ} {γ : E → ENNReal} {α : E → ℝ}
    (hα : IsAdmissibleAlpha A p α) {X Y : TopologicalSpace.NonemptyCompacts E}
    (hXY : (X : Set E) ⊆ (Y : Set E)) (hY : valueV f hf W γ α Y < ⊤) :
    valueVReal f hf W γ α X ≤ valueVReal f hf W γ α Y := by
  rw [valueVReal_def, valueVReal_def]
  exact ENNReal.toReal_mono hY.ne (valueV_mono f hf W γ hα hXY)

/-- Monotonicity of `valueW` with respect to set inclusion on `NonemptyCompacts E`. -/
theorem valueW_mono (f : E × F → E) (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    {A : Set E} {p : ℝ} (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α)
    {X Y : TopologicalSpace.NonemptyCompacts E} (hXY : (X : Set E) ⊆ (Y : Set E)) :
    valueW f hf W γ α X ≤ valueW f hf W γ α Y := by
  have hle : valueV f hf W γ α X ≤ valueV f hf W γ α Y := valueV_mono f hf W γ hα hXY
  by_cases hY : valueV f hf W γ α Y = ⊤
  · rw [valueW_of_eq_top hY]
    exact valueW_le_one f hf W γ α X
  · have hYlt : valueV f hf W γ α Y < ⊤ := lt_top_iff_ne_top.mpr hY
    have hXlt : valueV f hf W γ α X < ⊤ := hle.trans_lt hYlt
    rw [valueW_of_lt_top hXlt, valueW_of_lt_top hYlt]
    have hexp : Real.exp (-valueVReal f hf W γ α Y) ≤ Real.exp (-valueVReal f hf W γ α X) :=
      Real.exp_le_exp.mpr (neg_le_neg (valueVReal_mono_of_lt_top hα hXY hYlt))
    linarith

private lemma mem_compactSubsets_safeRobustDOUA_of_reachableSet_tendsto {f : E × F → E}
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) {Xcal : Set E}
    {A X : TopologicalSpace.NonemptyCompacts E}
    (hsafe : ∀ k : ℕ, reachableSet f hf W X k ∈ compactSubsets Xcal)
    (htend : Filter.Tendsto
      (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSet f hf W X k : Set E) (A : Set E))
      Filter.atTop (𝓝 0)) :
    X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) := by
  rw [mem_compactSubsets]
  intro x hx
  rw [mem_safeRobustDOUA]
  have hsub : ∀ k : ℕ,
      reachableSetRaw f (W : Set F) {x} k ⊆ (reachableSet f hf W X k : Set E) := fun k ↦ by
    rw [coe_reachableSet]
    exact reachableSetRaw_mono f (W : Set F) (Set.singleton_subset_iff.mpr hx) k
  refine ⟨fun k ↦ (hsub k).trans (mem_compactSubsets.mp (hsafe k)), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ Metric.directedHausdorffDist_nonneg) fun k ↦ ?_
  exact Metric.directedHausdorffDist_mono_left (reachableSet f hf W X k).isCompact.isBounded
    (hsub k)

end Monotonicity

/-! ### Metric Blow-Up and Kruzhkov Continuity Helpers -/

section MetricHelpers

private lemma tendsto_stageCostPsi_top_of_not_mem_compactSubsets {E : Type*} [MetricSpace E]
    {Xcal : Set E} {A : TopologicalSpace.NonemptyCompacts E} (hAX : A ∈ compactSubsets Xcal)
    {p : ℝ} (hp : 0 < p) {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha (A : Set E) p α) {Z : TopologicalSpace.NonemptyCompacts E}
    (hZ : Z ∉ compactSubsets Xcal) {Zseq : ℕ → TopologicalSpace.NonemptyCompacts E}
    (hZseq : Filter.Tendsto Zseq Filter.atTop (𝓝 Z)) :
    Filter.Tendsto (fun k : ℕ ↦ stageCostPsi γ α (Zseq k)) Filter.atTop (𝓝 ⊤) := by
  rw [mem_compactSubsets, Set.not_subset] at hZ
  obtain ⟨x₀, hx₀_mem, hx₀_not⟩ := hZ
  have hex_yk : ∀ k : ℕ, ∃ yk ∈ (Zseq k : Set E),
      dist yk x₀ < dist (Zseq k) Z + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hlt : Metric.hausdorffDist (Zseq k : Set E) (Z : Set E) <
        dist (Zseq k) Z + 1 / ((k : ℝ) + 1) := by
      rw [← TopologicalSpace.NonemptyCompacts.dist_eq]
      exact lt_add_of_pos_right _ (by positivity)
    exact Metric.exists_dist_lt_of_hausdorffDist_lt' hx₀_mem hlt (edist_ne_top (Zseq k) Z)
  choose yk hyk_mem hyk_dist using hex_yk
  have hyk_tend : Filter.Tendsto yk Filter.atTop (𝓝 x₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hsum : Filter.Tendsto (fun k : ℕ ↦ dist (Zseq k) Z + 1 / ((k : ℝ) + 1))
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.mp hZseq).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ dist_nonneg) fun k ↦ (hyk_dist k).le
  have hγ_top : Filter.Tendsto (fun k : ℕ ↦ supGamma γ (Zseq k)) Filter.atTop (𝓝 ⊤) :=
    tendsto_nhds_top_mono' (hγ.tendsto_top_of_not_mem hx₀_not hyk_tend)
      fun k ↦ le_supGamma (hyk_mem k)
  have hnot_sub_A : ¬ ((Z : Set E) ⊆ (A : Set E)) :=
    fun hsub ↦ hx₀_not (mem_compactSubsets.mp hAX (hsub hx₀_mem))
  let cα : ℝ := supOnCompact α Z
  have hcα_pos : 0 < cα := (hα.supOnCompact_pos_iff_not_subset hp).mpr hnot_sub_A
  have hα_tend : Filter.Tendsto (fun k : ℕ ↦ supOnCompact α (Zseq k)) Filter.atTop (𝓝 cα) :=
    ((continuous_supOnCompact hα.continuous_alpha).tendsto Z).comp hZseq
  have hev_α : ∀ᶠ k : ℕ in Filter.atTop, cα / 2 < supOnCompact α (Zseq k) :=
    hα_tend.eventually (lt_mem_nhds (half_lt_self hcα_pos))
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro y
  let K : NNReal := ⟨2 * ((y : ℝ) + 1) / cα, by positivity⟩
  have hev_γ : ∀ᶠ k : ℕ in Filter.atTop, (K : ENNReal) < supGamma γ (Zseq k) :=
    ENNReal.tendsto_nhds_top_iff_nnreal.mp hγ_top K
  filter_upwards [hev_α, hev_γ] with k hk_α hk_γ
  have hlt_y : (y : ENNReal) < ENNReal.ofReal ((y : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one (y : ℝ))
  refine hlt_y.trans_le ?_
  have hprod : ENNReal.ofReal ((y : ℝ) + 1) = (K : ENNReal) * ENNReal.ofReal (cα / 2) := by
    rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change (y : ℝ) + 1 = (2 * ((y : ℝ) + 1) / cα) * (cα / 2)
    field_simp [hcα_pos.ne']
  rw [hprod, stageCostPsi_def]
  exact mul_le_mul' hk_γ.le (ENNReal.ofReal_le_ofReal hk_α.le)

private lemma continuous_kruzhkovTransform :
    Continuous (fun z : ENNReal ↦ if z = ⊤ then (1 : ℝ) else 1 - Real.exp (-z.toReal)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = ⊤
  · subst hz
    rw [ContinuousAt]
    simp only [↓reduceIte]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := -Real.log (ε / 2)))] with w hw
    split_ifs with hw_top
    · simpa using hε
    · rw [Real.dist_eq, show (1 - Real.exp (-w.toReal)) - 1 = -Real.exp (-w.toReal) by ring,
        abs_neg, abs_of_pos (Real.exp_pos _)]
      have hlog_lt : -Real.log (ε / 2) < w.toReal := by
        rcases lt_or_ge (-Real.log (ε / 2)) 0 with hneg | hnonneg
        · exact hneg.trans_le ENNReal.toReal_nonneg
        · have hw0 : (0 : ENNReal) < w := zero_le.trans_lt hw
          have hw_pos : 0 < w.toReal := ENNReal.toReal_pos hw0.ne' hw_top
          rw [Set.mem_Ioi, ← ENNReal.ofReal_toReal hw_top] at hw
          exact (ENNReal.ofReal_lt_ofReal_iff hw_pos).mp hw
      have hexp_lt : Real.exp (-w.toReal) < ε / 2 := by
        calc
          Real.exp (-w.toReal) < Real.exp (Real.log (ε / 2)) :=
            Real.exp_lt_exp.mpr (by linarith)
          _ = ε / 2 := Real.exp_log (half_pos hε)
      exact hexp_lt.trans (half_lt_self hε)
  · have hopen : IsOpen {w : ENNReal | w ≠ ⊤} := isOpen_ne
    have hcontOn : ContinuousOn (fun w : ENNReal ↦ 1 - Real.exp (-w.toReal))
        {w : ENNReal | w ≠ ⊤} :=
      continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
        ENNReal.continuousOn_toReal.neg)
    have hcongr : (fun w : ENNReal ↦ if w = ⊤ then (1 : ℝ) else 1 - Real.exp (-w.toReal)) =ᶠ[𝓝 z]
        (fun w : ENNReal ↦ 1 - Real.exp (-w.toReal)) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      simp [hw]
    exact (hcontOn.continuousAt (hopen.mem_nhds hz)).congr hcongr.symm

end MetricHelpers

/-! ### Summability, Sublevel Characterizations, Continuity, and Boundary Blow-Up -/

section SublevelAndContinuity

private lemma exists_ballEnlarge_subset_and_bounded_toReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Xcal : Set E} (hXopen : IsOpen Xcal)
    {A : TopologicalSpace.NonemptyCompacts E} (hAX : A ∈ compactSubsets Xcal) {γ : E → ENNReal}
    (hγ : IsAdmissibleGamma Xcal γ) :
    ∃ θ > 0, ∃ Γθ > 0,
      ballEnlarge (A : Set E) θ ⊆ Xcal ∧
        ∀ z ∈ ballEnlarge (A : Set E) θ, (γ z).toReal ≤ Γθ := by
  have hASub : (A : Set E) ⊆ Xcal := mem_compactSubsets.mp hAX
  have hloc : ∀ a : ↥(A : Set E),
      ∃ δ > 0, Metric.ball a.1 δ ⊆ Xcal ∧
        ∀ z : E, dist z a.1 < δ → |(γ z).toReal - (γ a.1).toReal| < 1 := fun a ↦ by
    have hcontAt : ContinuousAt (fun x ↦ (γ x).toReal) a.1 :=
      hγ.continuousOn_toReal.continuousAt (hXopen.mem_nhds (hASub a.2))
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hXopen a.1 (hASub a.2)
    obtain ⟨δ₂, hδ₂, hdist⟩ := Metric.continuousAt_iff.mp hcontAt 1 zero_lt_one
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball, fun z hz ↦ ?_⟩
    simpa [Real.dist_eq] using hdist (hz.trans_le (min_le_right _ _))
  choose δ hδ_pos hδ_sub hδ_osc using hloc
  obtain ⟨s, hs⟩ := A.isCompact.elim_finite_subcover
    (fun a : ↥(A : Set E) ↦ Metric.ball a.1 (δ a / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hδ_pos ⟨x, hx⟩))⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := A.nonempty
    obtain ⟨c, hc, _⟩ := Set.mem_iUnion₂.mp (hs ha₀)
    exact ⟨c, hc⟩
  let θ : ℝ := s.inf' hs_ne (fun c ↦ δ c / 3)
  have hθ_pos : 0 < θ := (Finset.lt_inf'_iff hs_ne).mpr fun c _ ↦ by linarith [hδ_pos c]
  let Γθ : ℝ := supOnCompact (fun x ↦ (γ x).toReal) A + 1
  have hΓθ_pos : 0 < Γθ := by linarith [hγ.supOnCompact_toReal_nonneg hAX]
  have hmem_ball : ∀ z ∈ ballEnlarge (A : Set E) θ, ∃ c ∈ s, dist z c.1 < δ c := fun z hz ↦ by
    obtain ⟨a, ha, hza⟩ := (mem_ballEnlarge_iff hθ_pos).mp hz
    obtain ⟨c, hc, hac⟩ := Set.mem_iUnion₂.mp (hs ha)
    have hθ_le : θ ≤ δ c / 3 := Finset.inf'_le _ hc
    refine ⟨c, hc, ?_⟩
    calc
      dist z c.1 ≤ dist z a + dist a c.1 := dist_triangle z a c.1
      _ < δ c / 2 + δ c / 2 := add_lt_add (by linarith [hδ_pos c]) (Metric.mem_ball.mp hac)
      _ = δ c := add_halves (δ c)
  refine ⟨θ, hθ_pos, Γθ, hΓθ_pos, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨c, _, hzc⟩ := hmem_ball z hz
    exact hδ_sub c (Metric.mem_ball.mpr hzc)
  · obtain ⟨c, _, hzc⟩ := hmem_ball z hz
    have h1 : (γ z).toReal - (γ c.1).toReal < 1 := (le_abs_self _).trans_lt (hδ_osc c z hzc)
    have h2 : (γ c.1).toReal ≤ supOnCompact (fun x ↦ (γ x).toReal) A :=
      le_supOnCompact (hγ.continuousOn_toReal.mono hASub) c.2
    dsimp [Γθ]
    linarith

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  {f : E × F → E} {Xcal : Set E} {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ}
  {γ : E → ENNReal} {α : E → ℝ}

private lemma exists_tail_stageCostPsiReal_bound (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) :
    ∃ r > 0, ∃ rate : ℝ → ℕ → ℝ, IsLpDecayRate r p rate ∧
      ∃ pBar ≥ p, ∃ ε₀ > 0, ε₀ ≤ r ∧ ∃ C > 0,
        ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
          ∀ {Z : TopologicalSpace.NonemptyCompacts E},
            Z ∈ compactSubsets Xcal →
              Metric.directedHausdorffDist (Z : Set E) (A : Set E) ≤ ε →
                ∀ k : ℕ,
                  reachableSet f hf W Z k ∈ compactSubsets Xcal ∧
                    stageCostPsiReal γ α (reachableSet f hf W Z k) ≤ C * (rate ε k) ^ pBar := by
  obtain ⟨r, hr_pos, M, hM_ge, rate, hrate, hdist⟩ :=
    (isUniformlyLocallyLpStable_def f (W : Set F) Xcal (A : Set E) p).mp hstab
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  obtain ⟨θ, hθ_pos, Γθ, hΓθ_pos, hθ_sub, hΓθ_bound⟩ :=
    exists_ballEnlarge_subset_and_bounded_toReal hXopen hAX hγ
  obtain ⟨_, _, alphaUpper, hαU_pos, pBar, hpBar, _, hαU_bound⟩ :=
    hα.exists_supOnCompact_bounds hrate.p_pos
  have hpBar_pos : 0 < pBar := hrate.p_pos.trans_le hpBar
  let ε₀ : ℝ := min (θ / M) r
  have hε₀_pos : 0 < ε₀ := lt_min (div_pos hθ_pos hM_pos) hr_pos
  let C : ℝ := Γθ * alphaUpper * M ^ pBar
  have hC_pos : 0 < C := mul_pos (mul_pos hΓθ_pos hαU_pos) (Real.rpow_pos_of_pos hM_pos pBar)
  refine ⟨r, hr_pos, rate, hrate, pBar, hpBar, ε₀, hε₀_pos, min_le_right _ _, C, hC_pos, ?_⟩
  intro ε hε_pos hε_le Z hZX hZε k
  have hε_r : ε ≤ r := hε_le.trans (min_le_right _ _)
  have hε_mem : ε ∈ Set.Icc 0 r := ⟨hε_pos.le, hε_r⟩
  have hZ_r : Metric.directedHausdorffDist (Z : Set E) (A : Set E) ≤ r := hZε.trans hε_r
  have hd_le_rate :
      Metric.directedHausdorffDist (reachableSet f hf W Z k : Set E) (A : Set E) ≤
        M * rate ε k :=
    (hrate.directedHausdorffDist_reachableSet_le hf W hM_pos.le hdist
      (mem_compactSubsets.mp hZX) hZ_r k).trans
      (mul_le_mul_of_nonneg_left
        (hrate.monotoneOn_rate k ⟨Metric.directedHausdorffDist_nonneg, hZ_r⟩ hε_mem hZε)
        hM_pos.le)
  have hd_le_θ :
      Metric.directedHausdorffDist (reachableSet f hf W Z k : Set E) (A : Set E) ≤ θ :=
    (hd_le_rate.trans (mul_le_mul_of_nonneg_left (hrate.rate_le_self hε_mem k) hM_pos.le)).trans
      ((le_div_iff₀' hM_pos).mp (hε_le.trans (min_le_left _ _)))
  have hRk_ball : (reachableSet f hf W Z k : Set E) ⊆ ballEnlarge (A : Set E) θ :=
    (subset_ballEnlarge_iff_directedHausdorffDist_le hθ_pos).mpr hd_le_θ
  have hRk_Xcal : reachableSet f hf W Z k ∈ compactSubsets Xcal :=
    mem_compactSubsets.mpr (hRk_ball.trans hθ_sub)
  refine ⟨hRk_Xcal, ?_⟩
  have hγ_le : supOnCompact (fun x ↦ (γ x).toReal) (reachableSet f hf W Z k) ≤ Γθ :=
    (supOnCompact_le_iff (hγ.continuousOn_toReal.mono (mem_compactSubsets.mp hRk_Xcal))).mpr
      fun z hz ↦ hΓθ_bound z (hRk_ball hz)
  have hα_le :
      supOnCompact α (reachableSet f hf W Z k) ≤ alphaUpper * M ^ pBar * (rate ε k) ^ pBar := by
    calc
      supOnCompact α (reachableSet f hf W Z k)
        ≤ alphaUpper *
            (Metric.directedHausdorffDist (reachableSet f hf W Z k : Set E) (A : Set E)) ^
              pBar :=
          hαU_bound (reachableSet f hf W Z k)
      _ ≤ alphaUpper * (M * rate ε k) ^ pBar := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow Metric.directedHausdorffDist_nonneg hd_le_rate hpBar_pos.le)
          hαU_pos.le
      _ = alphaUpper * M ^ pBar * (rate ε k) ^ pBar := by
          rw [Real.mul_rpow hM_pos.le (hrate.rate_nonneg ε hε_mem k), mul_assoc]
  rw [stageCostPsiReal_def]
  calc
    supOnCompact (fun x ↦ (γ x).toReal) (reachableSet f hf W Z k) *
        supOnCompact α (reachableSet f hf W Z k)
      ≤ Γθ * (alphaUpper * M ^ pBar * (rate ε k) ^ pBar) :=
        mul_le_mul hγ_le hα_le (hα.supOnCompact_nonneg _) hΓθ_pos.le
    _ = C * (rate ε k) ^ pBar := by dsimp [C]; ring

/-- For every `X ∈ compactSubsets (safeRobustDOUA f W Xcal A)`, the real stage-cost sequence
`k ↦ stageCostPsiReal γ α (reachableSet f hf W X k)` is summable. -/
theorem summable_stageCostPsiReal_of_mem_compactSubsets_safeRobustDOUA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) :
    Summable (fun k : ℕ ↦ stageCostPsiReal γ α (reachableSet f hf W X k)) := by
  obtain ⟨r, _, rate, hrate, pBar, hpBar, ε₀, hε₀_pos, hε₀_r, C, _, htail⟩ :=
    exists_tail_stageCostPsiReal_bound hf W hXopen hAX hstab hγ hα
  obtain ⟨hsafe, htend⟩ :=
    reachableSet_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA
      hf W hXopen hAX hstab hX
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε₀_pos)).exists
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le
    (fun k ↦ stageCostPsiReal_nonneg hγ hα (hsafe (k + N))) (fun k ↦ ?_)
    ((hrate.summable_rpow_of_le hpBar ⟨hε₀_pos.le, hε₀_r⟩).mul_left C)
  rw [Nat.add_comm k N, reachableSet_add]
  exact (htail hε₀_pos le_rfl (hsafe N) hN.le k).2

private lemma valueV_eq_ofReal_tsum_stageCostPsiReal (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) :
    valueV f hf W γ α X =
      ENNReal.ofReal (∑' k : ℕ, stageCostPsiReal γ α (reachableSet f hf W X k)) := by
  obtain ⟨hsafe, _⟩ :=
    reachableSet_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA
      hf W hXopen hAX hstab hX
  rw [valueV_def, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ stageCostPsiReal_nonneg hγ hα (hsafe k))
    (summable_stageCostPsiReal_of_mem_compactSubsets_safeRobustDOUA
      hf W hXopen hAX hstab hγ hα hX)]
  exact tsum_congr fun k ↦ stageCostPsi_eq_ofReal_of_mem_compactSubsets hγ α (hsafe k)

/-- On `compactSubsets (safeRobustDOUA f W Xcal A)`, `valueV` is finite (`< ⊤`). -/
theorem valueV_lt_top_of_mem_compactSubsets_safeRobustDOUA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) :
    valueV f hf W γ α X < ⊤ := by
  rw [valueV_eq_ofReal_tsum_stageCostPsiReal hf W hXopen hAX hstab hγ hα hX]
  exact ENNReal.ofReal_lt_top

/-- On `compactSubsets (safeRobustDOUA f W Xcal A)`, `valueVReal` equals the convergent real
infinite series `∑' k, stageCostPsiReal γ α (reachableSet f hf W X k)`. -/
theorem valueVReal_eq_tsum_stageCostPsiReal (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) :
    valueVReal f hf W γ α X = ∑' k : ℕ, stageCostPsiReal γ α (reachableSet f hf W X k) := by
  obtain ⟨hsafe, _⟩ :=
    reachableSet_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA
      hf W hXopen hAX hstab hX
  rw [valueVReal_def, valueV_eq_ofReal_tsum_stageCostPsiReal hf W hXopen hAX hstab hγ hα hX,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ stageCostPsiReal_nonneg hγ hα (hsafe k))]

/-- A nonempty compact set `X` belongs to `compactSubsets (safeRobustDOUA f W Xcal A)` if and only
if `valueV f hf W γ α X < ⊤`. -/
theorem mem_compactSubsets_safeRobustDOUA_iff_valueV_lt_top (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {X : TopologicalSpace.NonemptyCompacts E} :
    X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) ↔
      valueV f hf W γ α X < ⊤ := by
  constructor
  · exact valueV_lt_top_of_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hγ hα
  · intro hlt
    have hp : 0 < p := hstab.p_pos
    have hsafe : ∀ k : ℕ, reachableSet f hf W X k ∈ compactSubsets Xcal := fun k ↦ by
      rw [← stageCostPsi_lt_top_iff hγ hα hp (mem_compactSubsets.mp hAX)]
      refine lt_of_le_of_lt ?_ hlt
      rw [valueV_def]
      exact le_tsum (fun j ↦ stageCostPsi γ α (reachableSet f hf W X j)) k
    obtain ⟨c, hc_pos, pBar, hpBar, _, hlow⟩ := exists_stageCostPsi_lower_bound hγ hα hp
    have hpBar_pos : 0 < pBar := hp.trans_le hpBar
    let u : ℕ → ℝ := fun k ↦
      c * (Metric.directedHausdorffDist (reachableSet f hf W X k : Set E) (A : Set E)) ^ pBar
    have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := fun k ↦
      mul_nonneg hc_pos.le (Real.rpow_nonneg Metric.directedHausdorffDist_nonneg pBar)
    have hu_sum : Summable u := by
      refine summable_of_sum_le (c := (valueV f hf W γ α X).toReal) hu_nonneg fun s ↦ ?_
      have hle_enn : ENNReal.ofReal (∑ k ∈ s, u k) ≤ valueV f hf W γ α X := by
        calc
          ENNReal.ofReal (∑ k ∈ s, u k)
            = ∑ k ∈ s, ENNReal.ofReal (u k) :=
              ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hu_nonneg k
          _ ≤ ∑ k ∈ s, stageCostPsi γ α (reachableSet f hf W X k) :=
              Finset.sum_le_sum fun k _ ↦ hlow (reachableSet f hf W X k)
          _ ≤ valueV f hf W γ α X := by
              rw [valueV_def]
              exact sum_le_tsum s
      exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hle_enn
    have htend_rpow : Filter.Tendsto
        (fun k : ℕ ↦
          (Metric.directedHausdorffDist (reachableSet f hf W X k : Set E) (A : Set E)) ^ pBar)
        Filter.atTop (𝓝 0) := by
      have hmul := hu_sum.tendsto_atTop_zero.const_mul c⁻¹
      rw [mul_zero] at hmul
      exact hmul.congr fun k ↦ inv_mul_cancel_left₀ hc_pos.ne' _
    have hpinv_pos : 0 < pBar⁻¹ := inv_pos.mpr hpBar_pos
    have hcont : ContinuousAt (fun z : ℝ ↦ z ^ pBar⁻¹) 0 :=
      continuousAt_id.rpow_const (Or.inr hpinv_pos.le)
    have htend_d : Filter.Tendsto
        (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSet f hf W X k : Set E) (A : Set E))
        Filter.atTop (𝓝 0) := by
      have hcomp := hcont.tendsto.comp htend_rpow
      rw [Real.zero_rpow hpinv_pos.ne'] at hcomp
      refine hcomp.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_mul Metric.directedHausdorffDist_nonneg, mul_inv_cancel₀ hpBar_pos.ne',
        Real.rpow_one]
    exact mem_compactSubsets_safeRobustDOUA_of_reachableSet_tendsto hf W hsafe htend_d

/-- A nonempty compact set `X` belongs to `compactSubsets (safeRobustDOUA f W Xcal A)` if and only
if `valueW f hf W γ α X < 1`. -/
theorem mem_compactSubsets_safeRobustDOUA_iff_valueW_lt_one (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {X : TopologicalSpace.NonemptyCompacts E} :
    X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) ↔
      valueW f hf W γ α X < 1 := by
  rw [valueW_lt_one_iff_valueV_lt_top]
  exact mem_compactSubsets_safeRobustDOUA_iff_valueV_lt_top hf W hXopen hAX hstab hγ hα

/-- Exact characterization $\mathbb{V}_\infty = \tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}}$
of the safe robust DOUA as the singleton finiteness locus of `valueV`. -/
theorem sublevelVInfty_eq_safeRobustDOUA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) :
    sublevelVInfty f hf W γ α = safeRobustDOUA f (W : Set F) Xcal (A : Set E) := by
  ext x
  rw [mem_sublevelVInfty, ← singletonCompact_mem_compactSubsets_iff]
  exact (mem_compactSubsets_safeRobustDOUA_iff_valueV_lt_top hf W hXopen hAX hstab hγ hα).symm

/-- Exact characterization $\mathbb{W}_1 = \tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}}$ of the
safe robust DOUA as the strict $1$-sublevel set of `valueW` on singletons. -/
theorem sublevelWOne_eq_safeRobustDOUA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) :
    sublevelWOne f hf W γ α = safeRobustDOUA f (W : Set F) Xcal (A : Set E) := by
  rw [← sublevelVInfty_eq_sublevelWOne,
    sublevelVInfty_eq_safeRobustDOUA hf W hXopen hAX hstab hγ hα]

/-- Exact characterization $\mathbb{V}_\infty = \mathcal{D}_{\mathcal{A}}^{\mathcal{X}}$ of the
safe robust DOA for a robust invariant set `A`. -/
theorem sublevelVInfty_eq_safeRobustDOA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hA : IsRobustInvariantSet f (W : Set F) Xcal A)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) :
    sublevelVInfty f hf W γ α = safeRobustDOA f (W : Set F) Xcal (A : Set E) := by
  rw [safeRobustDOA_eq_safeRobustDOUA hf W hXopen hA hstab]
  exact sublevelVInfty_eq_safeRobustDOUA hf W hXopen hA.mem_compactSubsets hstab hγ hα

/-- Exact characterization $\mathbb{W}_1 = \mathcal{D}_{\mathcal{A}}^{\mathcal{X}}$ of the safe
robust DOA as the strict $1$-sublevel set of `valueW` on singletons for a robust invariant set
`A`. -/
theorem sublevelWOne_eq_safeRobustDOA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hA : IsRobustInvariantSet f (W : Set F) Xcal A)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) :
    sublevelWOne f hf W γ α = safeRobustDOA f (W : Set F) Xcal (A : Set E) := by
  rw [← sublevelVInfty_eq_sublevelWOne,
    sublevelVInfty_eq_safeRobustDOA hf W hXopen hA hstab hγ hα]

private lemma continuousOn_partialSum_stageCostPsiReal (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) (N : ℕ) :
    ContinuousOn
      (fun Y : TopologicalSpace.NonemptyCompacts E ↦
        ∑ k ∈ Finset.range N, stageCostPsiReal γ α (reachableSet f hf W Y k))
      (compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) := by
  induction N with
  | zero => simpa using (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _)
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    refine ih.add ?_
    exact (continuousOn_stageCostPsiReal hγ hα).comp
      (continuous_reachableSet f hf W N).continuousOn fun Y hY ↦
        (reachableSet_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA
          hf W hXopen hAX hstab hY).1 N

/-- `valueVReal` is continuous on `compactSubsets (safeRobustDOUA f W Xcal A)` with respect to the
Hausdorff metric. -/
theorem continuousOn_valueVReal_compactSubsets_safeRobustDOUA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) :
    ContinuousOn (valueVReal f hf W γ α)
      (compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) := by
  let D : Set (TopologicalSpace.NonemptyCompacts E) :=
    compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))
  obtain ⟨r, hr_pos, rate, hrate, pBar, hpBar, ε₀, hε₀_pos, hε₀_r, C, hC_pos, htail⟩ :=
    exists_tail_stageCostPsiReal_bound hf W hXopen hAX hstab hγ hα
  rw [Metric.continuousOn_iff]
  intro X hXD η hη
  obtain ⟨δs, hδs_pos, hδs_est⟩ := Metric.continuousWithinAt_iff.mp
    (hrate.continuousOn_tsum_rpow_of_le hpBar 0 ⟨le_rfl, hr_pos.le⟩) (η / (4 * C))
    (div_pos hη (mul_pos (by norm_num) hC_pos))
  let ε : ℝ := min ε₀ (δs / 2)
  have hε_pos : 0 < ε := lt_min hε₀_pos (half_pos hδs_pos)
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_le_r : ε ≤ r := hε_le_ε₀.trans hε₀_r
  have hrate_sum_lt : C * (∑' k : ℕ, (rate ε k) ^ pBar) < η / 4 := by
    have hdist_ε : dist ε 0 < δs := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδs_pos)
    have htsum_dist := hδs_est ⟨hε_pos.le, hε_le_r⟩ hdist_ε
    rw [hrate.tsum_rpow_zero_of_le hpBar, Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun k ↦ Real.rpow_nonneg
        (hrate.rate_nonneg ε ⟨hε_pos.le, hε_le_r⟩ k) pBar)] at htsum_dist
    have hmul := mul_lt_mul_of_pos_left htsum_dist hC_pos
    have hcancel : C * (η / (4 * C)) = η / 4 := by field_simp [hC_pos.ne']
    linarith
  obtain ⟨_, htendX⟩ :=
    reachableSet_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA
      hf W hXopen hAX hstab hXD
  obtain ⟨N, hNX⟩ := (htendX.eventually (gt_mem_nhds (half_pos hε_pos))).exists
  obtain ⟨δ₁, hδ₁_pos, hδ₁_est⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_partialSum_stageCostPsiReal hf W hXopen hAX hstab hγ hα N X hXD)
    (η / 2) (half_pos hη)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_est⟩ := Metric.continuousAt_iff.mp
    (continuous_reachableSet f hf W N).continuousAt (ε / 2) (half_pos hε_pos)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun Y hYD hYX ↦ ?_⟩
  have hdYN :
      Metric.directedHausdorffDist (reachableSet f hf W Y N : Set E) (A : Set E) ≤ ε := by
    have htri := Metric.directedHausdorffDist_triangle (D := (A : Set E))
      (reachableSet f hf W Y N).isCompact
      (reachableSet f hf W X N).isCompact
      (reachableSet f hf W X N).nonempty
    have hdist_le : Metric.directedHausdorffDist (reachableSet f hf W Y N : Set E)
        (reachableSet f hf W X N : Set E) ≤ ε / 2 :=
      (directedHausdorffDist_le_dist _ _).trans (hδ₂_est (hYX.trans_le (min_le_right _ _))).le
    linarith [hNX.le]
  have htail_bound : ∀ {Z : TopologicalSpace.NonemptyCompacts E},
      Z ∈ D → Metric.directedHausdorffDist (reachableSet f hf W Z N : Set E) (A : Set E) ≤ ε →
        0 ≤ (∑' k : ℕ, stageCostPsiReal γ α (reachableSet f hf W Z (k + N))) ∧
          (∑' k : ℕ, stageCostPsiReal γ α (reachableSet f hf W Z (k + N))) < η / 4 := by
    intro Z hZD hZε
    obtain ⟨hsafeZ, _⟩ :=
      reachableSet_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA
        hf W hXopen hAX hstab hZD
    have hsumZ_shift :
        Summable (fun k : ℕ ↦ stageCostPsiReal γ α (reachableSet f hf W Z (k + N))) :=
      (summable_nat_add_iff N).mpr (summable_stageCostPsiReal_of_mem_compactSubsets_safeRobustDOUA
        hf W hXopen hAX hstab hγ hα hZD)
    refine ⟨tsum_nonneg fun k ↦ stageCostPsiReal_nonneg hγ hα (hsafeZ (k + N)), ?_⟩
    have hle_tsum :
        (∑' k : ℕ, stageCostPsiReal γ α (reachableSet f hf W Z (k + N))) ≤
          ∑' k : ℕ, C * (rate ε k) ^ pBar := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) hsumZ_shift
        ((hrate.summable_rpow_of_le hpBar ⟨hε_pos.le, hε_le_r⟩).mul_left C)
      rw [Nat.add_comm k N, reachableSet_add]
      exact (htail hε_pos hε_le_ε₀ (hsafeZ N) hZε k).2
    rw [tsum_mul_left] at hle_tsum
    exact hle_tsum.trans_lt hrate_sum_lt
  have hsplit : ∀ {Z : TopologicalSpace.NonemptyCompacts E}, Z ∈ D →
      valueVReal f hf W γ α Z =
        (∑ k ∈ Finset.range N, stageCostPsiReal γ α (reachableSet f hf W Z k)) +
          ∑' k : ℕ, stageCostPsiReal γ α (reachableSet f hf W Z (k + N)) := fun {Z} hZD ↦ by
    rw [valueVReal_eq_tsum_stageCostPsiReal hf W hXopen hAX hstab hγ hα hZD]
    exact ((summable_stageCostPsiReal_of_mem_compactSubsets_safeRobustDOUA
      hf W hXopen hAX hstab hγ hα hZD).sum_add_tsum_nat_add N).symm
  have hX_tail := htail_bound hXD (hNX.le.trans (half_le_self hε_pos.le))
  have hY_tail := htail_bound hYD hdYN
  have hpart_lt :
      |(∑ k ∈ Finset.range N, stageCostPsiReal γ α (reachableSet f hf W Y k)) -
        (∑ k ∈ Finset.range N, stageCostPsiReal γ α (reachableSet f hf W X k))| < η / 2 := by
    simpa [Real.dist_eq] using hδ₁_est hYD (hYX.trans_le (min_le_left _ _))
  rw [Real.dist_eq, hsplit hYD, hsplit hXD, abs_lt]
  rw [abs_lt] at hpart_lt
  exact ⟨by linarith [hpart_lt.1, hX_tail.2, hY_tail.1],
    by linarith [hpart_lt.2, hX_tail.1, hY_tail.2]⟩

/-- `valueV` is continuous on `compactSubsets (safeRobustDOUA f W Xcal A)` with respect to the
Hausdorff metric. -/
theorem continuousOn_valueV_compactSubsets_safeRobustDOUA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) :
    ContinuousOn (valueV f hf W γ α)
      (compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) := by
  refine (ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_valueVReal_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hγ hα)).congr
    fun X hX ↦ ?_
  exact (ofReal_valueVReal_of_lt_top
    (valueV_lt_top_of_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hγ hα hX)).symm

/-- `valueVReal` is continuous on `compactSubsets (safeRobustDOA f W Xcal A)` for a robust
invariant set `A`. -/
theorem continuousOn_valueVReal_compactSubsets_safeRobustDOA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hA : IsRobustInvariantSet f (W : Set F) Xcal A)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) :
    ContinuousOn (valueVReal f hf W γ α)
      (compactSubsets (safeRobustDOA f (W : Set F) Xcal (A : Set E))) := by
  rw [safeRobustDOA_eq_safeRobustDOUA hf W hXopen hA hstab]
  exact continuousOn_valueVReal_compactSubsets_safeRobustDOUA
    hf W hXopen hA.mem_compactSubsets hstab hγ hα

/-- `valueV` is continuous on `compactSubsets (safeRobustDOA f W Xcal A)` for a robust invariant
set `A`. -/
theorem continuousOn_valueV_compactSubsets_safeRobustDOA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hA : IsRobustInvariantSet f (W : Set F) Xcal A)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) :
    ContinuousOn (valueV f hf W γ α)
      (compactSubsets (safeRobustDOA f (W : Set F) Xcal (A : Set E))) := by
  rw [safeRobustDOA_eq_safeRobustDOUA hf W hXopen hA hstab]
  exact continuousOn_valueV_compactSubsets_safeRobustDOUA
    hf W hXopen hA.mem_compactSubsets hstab hγ hα

/-- Along any sequence `u : ℕ → NonemptyCompacts E` converging in the Hausdorff metric to a
compact set `X ∉ compactSubsets (safeRobustDOUA f W Xcal A)`, the value function blows up:
`valueV f hf W γ α (u k) → ⊤`. -/
theorem tendsto_valueV_top_of_not_mem_compactSubsets (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∉ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)))
    {u : ℕ → TopologicalSpace.NonemptyCompacts E}
    (hu : Filter.Tendsto u Filter.atTop (𝓝 X)) :
    Filter.Tendsto (fun k : ℕ ↦ valueV f hf W γ α (u k)) Filter.atTop (𝓝 ⊤) := by
  classical
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro y
  by_contra hnot_ev
  let B : ℝ := max (y : ℝ) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfreq : ∃ᶠ k : ℕ in Filter.atTop, valueV f hf W γ α (u k) ≤ ENNReal.ofReal B := by
    refine (Filter.not_eventually.mp hnot_ev).mono fun k hk ↦ (not_lt.mp hk).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  obtain ⟨φ, hφ_mono, hv_le⟩ := Filter.extraction_of_frequently_atTop hfreq
  let v : ℕ → TopologicalSpace.NonemptyCompacts E := fun k ↦ u (φ k)
  have hv_tend : Filter.Tendsto v Filter.atTop (𝓝 X) := hu.comp hφ_mono.tendsto_atTop
  have hv_mem : ∀ k : ℕ, v k ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :=
    fun k ↦ (mem_compactSubsets_safeRobustDOUA_iff_valueV_lt_top
      hf W hXopen hAX hstab hγ hα).mpr ((hv_le k).trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨r, hr_pos, M, hM_ge, rate, hrate, hdist_traj⟩ :=
    (isUniformlyLocallyLpStable_def f (W : Set F) Xcal (A : Set E) p).mp hstab
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  obtain ⟨θ₀, hθ₀_pos, hθ₀_sub⟩ := exists_ballEnlarge_subset_open hXopen hAX
  let θ : ℝ := min θ₀ (r / 2)
  have hθ_pos : 0 < θ := lt_min hθ₀_pos (half_pos hr_pos)
  have hθ_lt_r : θ < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  have hθ_sub : ballEnlarge (A : Set E) θ ⊆ Xcal :=
    (ballEnlarge_mono Subset.rfl hθ_pos (min_le_left _ _)).trans hθ₀_sub
  let rTilde : ℝ := θ / (2 * M ^ 2)
  have hrTilde_pos : 0 < rTilde := div_pos hθ_pos (mul_pos zero_lt_two (sq_pos_of_pos hM_pos))
  have hMrTilde_le : M * rTilde ≤ θ / M := by
    have h1 : M * rTilde = θ / (2 * M) := by dsimp [rTilde]; field_simp [hM_pos.ne']
    exact h1 ▸ div_le_div_of_nonneg_left hθ_pos.le hM_pos (by linarith)
  have hθM_le_θ : θ / M ≤ θ := div_le_self hθ_pos.le hM_ge
  have hrTilde_le_r : rTilde ≤ r :=
    ((le_mul_of_one_le_left hrTilde_pos.le hM_ge).trans (hMrTilde_le.trans hθM_le_θ)).trans
      hθ_lt_r.le
  have hrTilde_mem : rTilde ∈ Set.Icc 0 r := ⟨hrTilde_pos.le, hrTilde_le_r⟩
  have hθM_mem : θ / M ∈ Set.Icc 0 r := ⟨(div_pos hθ_pos hM_pos).le, hθM_le_θ.trans hθ_lt_r.le⟩
  have hv_prop := fun k ↦ reachableSet_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA
    hf W hXopen hAX hstab (hv_mem k)
  have hex_t : ∀ k : ℕ, ∃ t : ℕ,
      Metric.directedHausdorffDist (reachableSet f hf W (v k) t : Set E) (A : Set E) ≤
        rTilde := fun k ↦
    let ⟨t, ht⟩ := ((hv_prop k).2.eventually (gt_mem_nhds hrTilde_pos)).exists
    ⟨t, ht.le⟩
  let T : ℕ → ℕ := fun k ↦ Nat.find (hex_t k)
  obtain ⟨c, hc_pos, pBar, hpBar, _, hlow⟩ := exists_stageCostPsi_lower_bound hγ hα hrate.p_pos
  have hpBar_pos : 0 < pBar := hrate.p_pos.trans_le hpBar
  let δcost : ℝ := c * rTilde ^ pBar
  have hδcost_pos : 0 < δcost := mul_pos hc_pos (Real.rpow_pos_of_pos hrTilde_pos pBar)
  let Tmax : ℕ := Nat.ceil (B / δcost)
  have hT_le : ∀ k : ℕ, T k ≤ Tmax := fun k ↦ by
    have hsum_le : ENNReal.ofReal ((T k : ℝ) * δcost) ≤ ENNReal.ofReal B := by
      calc
        ENNReal.ofReal ((T k : ℝ) * δcost)
          = ∑ _j ∈ Finset.range (T k), ENNReal.ofReal δcost := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg (T k))]
        _ ≤ ∑ j ∈ Finset.range (T k), stageCostPsi γ α (reachableSet f hf W (v k) j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hgt : rTilde <
                Metric.directedHausdorffDist (reachableSet f hf W (v k) j : Set E) (A : Set E) :=
              not_le.mp (Nat.find_min (hex_t k) (Finset.mem_range.mp hj))
            exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hrTilde_pos.le hgt.le hpBar_pos.le) hc_pos.le)).trans
              (hlow (reachableSet f hf W (v k) j))
        _ ≤ valueV f hf W γ α (v k) := by rw [valueV_def]; exact sum_le_tsum (Finset.range (T k))
        _ ≤ ENNReal.ofReal B := hv_le k
    have hdiv_le : (T k : ℝ) ≤ B / δcost :=
      (le_div_iff₀ hδcost_pos).mpr ((ENNReal.ofReal_le_ofReal_iff hB_pos.le).mp hsum_le)
    exact Nat.cast_le.mp (hdiv_le.trans (Nat.le_ceil (B / δcost)))
  have hv_Tmax : ∀ k : ℕ,
      Metric.directedHausdorffDist (reachableSet f hf W (v k) Tmax : Set E) (A : Set E) ≤
        θ / M := fun k ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hT_le k)
    have hTk_le := Nat.find_spec (hex_t k)
    rw [hm, reachableSet_add]
    calc
      Metric.directedHausdorffDist
          (reachableSet f hf W (reachableSet f hf W (v k) (T k)) m : Set E) (A : Set E)
        ≤ M * rate
            (Metric.directedHausdorffDist (reachableSet f hf W (v k) (T k) : Set E) (A : Set E))
            m :=
          hrate.directedHausdorffDist_reachableSet_le hf W hM_pos.le hdist_traj
            (mem_compactSubsets.mp ((hv_prop k).1 (T k))) (hTk_le.trans hrTilde_le_r) m
      _ ≤ M * rate rTilde m := mul_le_mul_of_nonneg_left (hrate.monotoneOn_rate m
          ⟨Metric.directedHausdorffDist_nonneg, hTk_le.trans hrTilde_le_r⟩ hrTilde_mem hTk_le)
          hM_pos.le
      _ ≤ M * rTilde := mul_le_mul_of_nonneg_left (hrate.rate_le_self hrTilde_mem m) hM_pos.le
      _ ≤ θ / M := hMrTilde_le
  have hX_Tmax :
      Metric.directedHausdorffDist (reachableSet f hf W X Tmax : Set E) (A : Set E) ≤ θ / M := by
    have hcontT := ((continuous_reachableSet f hf W Tmax).tendsto X).comp hv_tend
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hcontT ε hε).exists
    dsimp only [Function.comp_apply] at hk
    rw [dist_comm] at hk
    have htri := Metric.directedHausdorffDist_triangle (D := (A : Set E))
      (reachableSet f hf W X Tmax).isCompact
      (reachableSet f hf W (v k) Tmax).isCompact
      (reachableSet f hf W (v k) Tmax).nonempty
    have h1 : Metric.directedHausdorffDist (reachableSet f hf W X Tmax : Set E)
        (reachableSet f hf W (v k) Tmax : Set E) ≤ ε :=
      (directedHausdorffDist_le_dist _ _).trans hk.le
    linarith [hv_Tmax k]
  have hX_Tmax_Xcal : (reachableSet f hf W X Tmax : Set E) ⊆ Xcal :=
    ((subset_ballEnlarge_iff_directedHausdorffDist_le (div_pos hθ_pos hM_pos)).mpr
      hX_Tmax).trans
      ((ballEnlarge_mono Subset.rfl (div_pos hθ_pos hM_pos) hθM_le_θ).trans hθ_sub)
  have hX_after : ∀ m : ℕ,
      Metric.directedHausdorffDist (reachableSet f hf W X (Tmax + m) : Set E) (A : Set E) ≤
        M * rate (θ / M) m := fun m ↦ by
    rw [reachableSet_add]
    exact (hrate.directedHausdorffDist_reachableSet_le hf W hM_pos.le hdist_traj hX_Tmax_Xcal
      (hX_Tmax.trans hθM_mem.2) m).trans (mul_le_mul_of_nonneg_left (hrate.monotoneOn_rate m
        ⟨Metric.directedHausdorffDist_nonneg, hX_Tmax.trans hθM_mem.2⟩ hθM_mem hX_Tmax)
        hM_pos.le)
  by_cases hall_safe : ∀ j < Tmax, reachableSet f hf W X j ∈ compactSubsets Xcal
  · have hsafe_all : ∀ j : ℕ, reachableSet f hf W X j ∈ compactSubsets Xcal := fun j ↦ by
      by_cases hj : j < Tmax
      · exact hall_safe j hj
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
        have hle_θ :
            Metric.directedHausdorffDist (reachableSet f hf W X (Tmax + m) : Set E) (A : Set E) ≤
              θ := by
          calc
            Metric.directedHausdorffDist (reachableSet f hf W X (Tmax + m) : Set E) (A : Set E)
              ≤ M * rate (θ / M) m := hX_after m
            _ ≤ M * (θ / M) :=
                mul_le_mul_of_nonneg_left (hrate.rate_le_self hθM_mem m) hM_pos.le
            _ = θ := mul_div_cancel₀ θ hM_pos.ne'
        exact mem_compactSubsets.mpr
          (((subset_ballEnlarge_iff_directedHausdorffDist_le hθ_pos).mpr hle_θ).trans hθ_sub)
    have htend_X : Filter.Tendsto
        (fun j : ℕ ↦
          Metric.directedHausdorffDist (reachableSet f hf W X j : Set E) (A : Set E))
        Filter.atTop (𝓝 0) := by
      rw [← Filter.tendsto_add_atTop_iff_nat Tmax]
      have htend_rate : Filter.Tendsto (fun m : ℕ ↦ M * rate (θ / M) m) Filter.atTop (𝓝 0) := by
        simpa using (hrate.tendsto_rate_zero hθM_mem).const_mul M
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rate
        (fun _ ↦ Metric.directedHausdorffDist_nonneg) fun m ↦ ?_
      simpa only [Nat.add_comm m Tmax] using hX_after m
    exact hX (mem_compactSubsets_safeRobustDOUA_of_reachableSet_tendsto hf W hsafe_all htend_X)
  · push Not at hall_safe
    obtain ⟨j, _, hnot_mem⟩ := hall_safe
    have hv_j_tend := ((continuous_reachableSet f hf W j).tendsto X).comp hv_tend
    have hpsi_top := tendsto_stageCostPsi_top_of_not_mem_compactSubsets
      hAX hrate.p_pos hγ hα hnot_mem hv_j_tend
    have hv_top : Filter.Tendsto (fun k : ℕ ↦ valueV f hf W γ α (v k)) Filter.atTop (𝓝 ⊤) :=
      tendsto_nhds_top_mono' hpsi_top fun k ↦ by
        rw [valueV_def]
        exact le_tsum (fun m ↦ stageCostPsi γ α (reachableSet f hf W (v k) m)) j
    obtain ⟨k, hk⟩ := (hv_top.eventually (Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := B)))).exists
    exact (hv_le k).not_gt hk

/-- If a nonempty compact set `X` intersects the boundary
`frontier (safeRobustDOUA f W Xcal A)`, then `valueV f hf W γ α (u k) → ⊤` along every sequence
`u k → X` in the Hausdorff metric. -/
theorem tendsto_valueV_top_of_inter_frontier_nonempty (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {X : TopologicalSpace.NonemptyCompacts E}
    (hinter : ((X : Set E) ∩ frontier (safeRobustDOUA f (W : Set F) Xcal (A : Set E))).Nonempty)
    {u : ℕ → TopologicalSpace.NonemptyCompacts E}
    (hu : Filter.Tendsto u Filter.atTop (𝓝 X)) :
    Filter.Tendsto (fun k : ℕ ↦ valueV f hf W γ α (u k)) Filter.atTop (𝓝 ⊤) := by
  have hnot_mem : X ∉ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) := by
    rw [mem_compactSubsets]
    obtain ⟨x, hxX, hxfr⟩ := hinter
    intro hsub
    have hopen := isOpen_safeRobustDOUA hf W hXopen hAX hstab
    have hx_not : x ∉ safeRobustDOUA f (W : Set F) Xcal (A : Set E) := by
      rw [← hopen.interior_eq]
      exact hxfr.2
    exact hx_not (hsub hxX)
  exact tendsto_valueV_top_of_not_mem_compactSubsets hf W hXopen hAX hstab hγ hα hnot_mem hu

/-- Global continuity of `valueV` on `TopologicalSpace.NonemptyCompacts E` (valued in `ENNReal`
with its order topology). -/
theorem continuous_valueV (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (hXopen : IsOpen Xcal) (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) :
    Continuous (valueV f hf W γ α) := by
  refine SeqContinuous.continuous fun u X hu ↦ ?_
  by_cases hX : X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))
  · have hopen : IsOpen (compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) :=
      isOpen_compactSubsets (isOpen_safeRobustDOUA hf W hXopen hAX hstab)
    exact ((continuousOn_valueV_compactSubsets_safeRobustDOUA
      hf W hXopen hAX hstab hγ hα).continuousAt (hopen.mem_nhds hX)).tendsto.comp hu
  · have htop : valueV f hf W γ α X = ⊤ := by
      by_contra hne
      exact hX ((mem_compactSubsets_safeRobustDOUA_iff_valueV_lt_top
        hf W hXopen hAX hstab hγ hα).mpr (lt_top_iff_ne_top.mpr hne))
    rw [htop]
    exact tendsto_valueV_top_of_not_mem_compactSubsets hf W hXopen hAX hstab hγ hα hX hu

/-- Global continuity of the Kruzhkov-transformed value function `valueW` over the entire
hyperspace `TopologicalSpace.NonemptyCompacts E`. -/
theorem continuous_valueW (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (hXopen : IsOpen Xcal) (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) :
    Continuous (valueW f hf W γ α) := by
  have heq : valueW f hf W γ α =
      (fun z : ENNReal ↦ if z = ⊤ then (1 : ℝ) else 1 - Real.exp (-z.toReal)) ∘
        valueV f hf W γ α := by
    ext X
    rw [Function.comp_apply, valueW_def, valueVReal_def]
  rw [heq]
  exact continuous_kruzhkovTransform.comp
    (continuous_valueV hf W hXopen hAX hstab hγ hα)

end SublevelAndContinuity

end Papers.arxiv_2603_03082

end
