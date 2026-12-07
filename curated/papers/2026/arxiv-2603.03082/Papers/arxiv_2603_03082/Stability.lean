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

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.PSeries
public import Papers.arxiv_2603_03082.ReachableSets

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Robust Invariant Sets, Uniform Local $\ell_p$ Stability, and Domains of Attraction

This module formalizes robust invariant sets, uniform local $\ell_p$ stability and its analytical
and decay-regime properties, and the definitions and basic invariance properties of the safe robust
domain of attraction (DOA), safe robust regions of attraction (ROAs), and safe robust domain of
uniform attraction (DOUA) from Sections III--IV of Serry, Fitzsimmons, and Liu
(`arXiv:2603.03082v1`) in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_03082.IsRobustInvariantSet`: robust invariant sets inside a safe set and
  their forward-invariance consequences on `setMap`, `trajectory`, `reachableSetRaw`, and
  `reachableSet`.
- `Papers.arxiv_2603_03082.IsLpDecayRate`, `IsUniformlyLocallyLpStable`: uniform local
  $\ell_p$ stability rate conditions and trajectory-attraction hypothesis, together with
  summability, uniform convergence, series continuity, and asymptotic decay lemmas.
- `Papers.arxiv_2603_03082.polyDecayRate`, `exists_not_monotoneOn_polyDecayRate_of_one_lt`,
  `quadPolyDecayRate`, `expDecayRate`: polynomial and exponential $\ell_p$ decay rate families,
  their `IsLpDecayRate` certifications, and the monotonicity disproof for `polyDecayRate` when
  `1 < q`.
- `Papers.arxiv_2603_03082.safeRobustDOA`, `IsSafeRobustROA`, `safeRobustDOUA`: the safe robust
  DOA $\mathcal{D}_{\mathcal{A}}^{\mathcal{X}}$, safe robust ROAs, and safe robust DOUA
  $\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}}$.

## Source correspondence

- `\label{sec:ProblemFormulation}`: `IsRobustInvariantSet`, `safeRobustDOA`, `IsSafeRobustROA`.
- `\label{Assumptions}`: `IsLpDecayRate`, `IsUniformlyLocallyLpStable`,
  `IsLpDecayRate.directedHausdorffDist_reachableSetRaw_le`,
  `IsLpDecayRate.directedHausdorffDist_reachableSet_le`.
- `\label{rem:lp_properties}`: `IsLpDecayRate.summable_rpow`,
  `IsLpDecayRate.tendstoUniformlyOn_rpow`, `IsLpDecayRate.continuousOn_tsum_rpow`,
  `IsLpDecayRate.tendsto_rate_zero`, `IsLpDecayRate.eventually_rate_mem_Icc`,
  `IsLpDecayRate.eventually_rpow_le_rpow`, `IsLpDecayRate.summable_rpow_of_le`,
  `IsLpDecayRate.tendstoUniformlyOn_rpow_of_le`, `IsLpDecayRate.continuousOn_tsum_rpow_of_le`.
- `\label{rem:lp_generality}`: `polyDecayRate`, `isLpDecayRate_polyDecayRate`,
  `exists_not_monotoneOn_polyDecayRate_of_one_lt`, `quadPolyDecayRate`,
  `isLpDecayRate_quadPolyDecayRate`, `expDecayRate`, `isLpDecayRate_expDecayRate`.
- `\label{sec:DOUAProperties}`: `safeRobustDOUA`.

## Formalization Notes

- In `\label{rem:lp_generality}` (`ArxiV.tex:430-445`), the polynomial decay rate formula
  $\lambda(s, k) = s / (1 + b s k)^q$ is stated for $b, q \in (0, \infty)$, whereas for $q > 1$
  and any $b, r > 0$, $s \mapsto \lambda(s, k)$ fails to be nondecreasing on $[0, r]$ for large
  $k$ (`exists_not_monotoneOn_polyDecayRate_of_one_lt`), violating item 1 of
  `\label{Assumptions}`. Restricting to $q \in (0, 1]$ (`monotoneOn_polyDecayRate`,
  `isLpDecayRate_polyDecayRate`) ensures monotonicity on $[0, r]$ for all $k \in \mathbb{N}$; see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Pointwise Topology

namespace Papers.arxiv_2603_03082

/-! ### Robust Invariant Sets -/

section RobustInvariantSet

/-- A nonempty compact set `A` is a robust invariant set (RIS) within a safe set `Xcal` under
dynamics `f : E × F → E` and disturbance set `W : Set F` if `A ⊆ Xcal` and `f(x, w) ∈ A` for
every `x ∈ A` and `w ∈ W`. -/
def IsRobustInvariantSet {E F : Type*} [TopologicalSpace E] (f : E × F → E) (W : Set F)
    (Xcal : Set E) (A : TopologicalSpace.NonemptyCompacts E) : Prop :=
  (A : Set E) ⊆ Xcal ∧ ∀ x ∈ (A : Set E), ∀ w ∈ W, f (x, w) ∈ (A : Set E)

theorem isRobustInvariantSet_def {E F : Type*} [TopologicalSpace E] (f : E × F → E) (W : Set F)
    (Xcal : Set E) (A : TopologicalSpace.NonemptyCompacts E) :
    IsRobustInvariantSet f W Xcal A ↔
      (A : Set E) ⊆ Xcal ∧ ∀ x ∈ (A : Set E), ∀ w ∈ W, f (x, w) ∈ (A : Set E) := by
  exact Iff.rfl

/-- A robust invariant set is contained in the safe set `Xcal`. -/
theorem IsRobustInvariantSet.subset_safeSet {E F : Type*} [TopologicalSpace E] {f : E × F → E}
    {W : Set F} {Xcal : Set E} {A : TopologicalSpace.NonemptyCompacts E}
    (hA : IsRobustInvariantSet f W Xcal A) : (A : Set E) ⊆ Xcal := by
  exact hA.1

/-- A robust invariant set belongs to `compactSubsets Xcal`. -/
theorem IsRobustInvariantSet.mem_compactSubsets {E F : Type*} [TopologicalSpace E] {f : E × F → E}
    {W : Set F} {Xcal : Set E} {A : TopologicalSpace.NonemptyCompacts E}
    (hA : IsRobustInvariantSet f W Xcal A) : A ∈ compactSubsets Xcal := by
  exact Papers.arxiv_2603_03082.mem_compactSubsets.mpr hA.1

/-- Forward invariance of a robust invariant set under one step of the dynamics for any disturbance
`w ∈ W`. -/
theorem IsRobustInvariantSet.mapsTo {E F : Type*} [TopologicalSpace E] {f : E × F → E}
    {W : Set F} {Xcal : Set E} {A : TopologicalSpace.NonemptyCompacts E}
    (hA : IsRobustInvariantSet f W Xcal A) {x : E} (hx : x ∈ (A : Set E)) {w : F} (hw : w ∈ W) :
    f (x, w) ∈ (A : Set E) := by
  exact hA.2 x hx w hw

/-- The two-argument image `Set.image2 (fun x w ↦ f (x, w)) A W` is contained in `A` for a robust
invariant set `A`. -/
theorem IsRobustInvariantSet.image2_subset {E F : Type*} [TopologicalSpace E] {f : E × F → E}
    {W : Set F} {Xcal : Set E} {A : TopologicalSpace.NonemptyCompacts E}
    (hA : IsRobustInvariantSet f W Xcal A) :
    Set.image2 (fun x w ↦ f (x, w)) (A : Set E) W ⊆ (A : Set E) := by
  rintro _ ⟨x, hx, w, hw, rfl⟩
  exact hA.mapsTo hx hw

/-- The one-step set map `setMap f hf W A` of a robust invariant set `A` is contained in `A`. -/
theorem IsRobustInvariantSet.setMap_subset {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E × F → E} (hf : Continuous f) {W : TopologicalSpace.NonemptyCompacts F} {Xcal : Set E}
    {A : TopologicalSpace.NonemptyCompacts E} (hA : IsRobustInvariantSet f (W : Set F) Xcal A) :
    (setMap f hf W A : Set E) ⊆ (A : Set E) := by
  rw [coe_setMap]
  exact hA.image2_subset

/-- Every trajectory starting in a robust invariant set `A` under an admissible disturbance remains
in `A` for all time steps `k : ℕ`. -/
theorem IsRobustInvariantSet.trajectory_mem {E F : Type*} [TopologicalSpace E] {f : E × F → E}
    {W : Set F} {Xcal : Set E} {A : TopologicalSpace.NonemptyCompacts E}
    (hA : IsRobustInvariantSet f W Xcal A) {x : E} (hx : x ∈ (A : Set E)) {π : ℕ → F}
    (hπ : IsAdmissibleDisturbance W π) (k : ℕ) : trajectory f x π k ∈ (A : Set E) := by
  induction k with
  | zero => simpa only [trajectory_zero] using hx
  | succ k ih =>
    rw [trajectory_succ]
    exact hA.mapsTo ih ((isAdmissibleDisturbance_def W π).mp hπ k)

/-- Every trajectory starting in a robust invariant set `A` under an admissible disturbance remains
in the safe set `Xcal` for all time steps `k : ℕ`. -/
theorem IsRobustInvariantSet.trajectory_mem_safeSet {E F : Type*} [TopologicalSpace E]
    {f : E × F → E} {W : Set F} {Xcal : Set E} {A : TopologicalSpace.NonemptyCompacts E}
    (hA : IsRobustInvariantSet f W Xcal A) {x : E} (hx : x ∈ (A : Set E)) {π : ℕ → F}
    (hπ : IsAdmissibleDisturbance W π) (k : ℕ) : trajectory f x π k ∈ Xcal := by
  exact hA.subset_safeSet (hA.trajectory_mem hx hπ k)

/-- All raw reachable sets `reachableSetRaw f W A k` of a robust invariant set `A` are contained in
`A`. -/
theorem IsRobustInvariantSet.reachableSetRaw_subset {E F : Type*} [TopologicalSpace E]
    {f : E × F → E} {W : Set F} {Xcal : Set E} {A : TopologicalSpace.NonemptyCompacts E}
    (hA : IsRobustInvariantSet f W Xcal A) (k : ℕ) :
    reachableSetRaw f W (A : Set E) k ⊆ (A : Set E) := by
  intro y hy
  obtain ⟨x, hx, π, hπ, rfl⟩ := mem_reachableSetRaw.mp hy
  exact hA.trajectory_mem hx hπ k

/-- All compact reachable sets `reachableSet f hf W A k` of a robust invariant set `A` are
contained in `A`. -/
theorem IsRobustInvariantSet.reachableSet_subset {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {f : E × F → E} (hf : Continuous f)
    {W : TopologicalSpace.NonemptyCompacts F} {Xcal : Set E}
    {A : TopologicalSpace.NonemptyCompacts E} (hA : IsRobustInvariantSet f (W : Set F) Xcal A)
    (k : ℕ) : (reachableSet f hf W A k : Set E) ⊆ (A : Set E) := by
  rw [coe_reachableSet]
  exact hA.reachableSetRaw_subset k

end RobustInvariantSet

/-! ### Uniform Local $\ell_p$ Stability and Analytical Consequences -/

section UniformLocalLpStability

/-- Admissibility conditions for an $\ell_p$ stability decay rate function
$\lambda : [0, r] \times \mathbb{N} \to [0, \infty)$ at radius $r > 0$ and exponent $p > 0$. -/
def IsLpDecayRate (r p : ℝ) (rate : ℝ → ℕ → ℝ) : Prop :=
  0 < r ∧ 0 < p ∧
    (∀ s ∈ Set.Icc 0 r, ∀ k : ℕ, 0 ≤ rate s k) ∧
    (∀ k : ℕ, ContinuousOn (fun s ↦ rate s k) (Set.Icc 0 r)) ∧
    (∀ k : ℕ, MonotoneOn (fun s ↦ rate s k) (Set.Icc 0 r)) ∧
    (∀ k : ℕ, rate 0 k = 0) ∧
    (∀ s ∈ Set.Icc 0 r, Antitone (fun k : ℕ ↦ rate s k)) ∧
    (∀ s ∈ Set.Icc 0 r, rate s 0 ≤ s) ∧
    Summable (fun k : ℕ ↦ (rate r k) ^ p)

theorem isLpDecayRate_def (r p : ℝ) (rate : ℝ → ℕ → ℝ) :
    IsLpDecayRate r p rate ↔
      0 < r ∧ 0 < p ∧
        (∀ s ∈ Set.Icc 0 r, ∀ k : ℕ, 0 ≤ rate s k) ∧
        (∀ k : ℕ, ContinuousOn (fun s ↦ rate s k) (Set.Icc 0 r)) ∧
        (∀ k : ℕ, MonotoneOn (fun s ↦ rate s k) (Set.Icc 0 r)) ∧
        (∀ k : ℕ, rate 0 k = 0) ∧
        (∀ s ∈ Set.Icc 0 r, Antitone (fun k : ℕ ↦ rate s k)) ∧
        (∀ s ∈ Set.Icc 0 r, rate s 0 ≤ s) ∧
        Summable (fun k : ℕ ↦ (rate r k) ^ p) := by
  exact Iff.rfl

/-- Uniform local $\ell_p$ stability of a target set `A` within a safe set `Xcal` at exponent
`p > 0` for the uncertain discrete-time system `x_{k+1} = f(x_k, w_k)` with disturbances in `W`.
-/
def IsUniformlyLocallyLpStable {E F : Type*} [PseudoMetricSpace E] (f : E × F → E)
    (W : Set F) (Xcal : Set E) (A : Set E) (p : ℝ) : Prop :=
  ∃ r > 0, ∃ M ≥ 1, ∃ rate : ℝ → ℕ → ℝ, IsLpDecayRate r p rate ∧
    ∀ x ∈ Xcal, Metric.infDist x A ≤ r →
      ∀ π : ℕ → F, IsAdmissibleDisturbance W π →
        ∀ k : ℕ, Metric.infDist (trajectory f x π k) A ≤ M * rate (Metric.infDist x A) k

theorem isUniformlyLocallyLpStable_def {E F : Type*} [PseudoMetricSpace E] (f : E × F → E)
    (W : Set F) (Xcal : Set E) (A : Set E) (p : ℝ) :
    IsUniformlyLocallyLpStable f W Xcal A p ↔
      ∃ r > 0, ∃ M ≥ 1, ∃ rate : ℝ → ℕ → ℝ, IsLpDecayRate r p rate ∧
        ∀ x ∈ Xcal, Metric.infDist x A ≤ r →
          ∀ π : ℕ → F, IsAdmissibleDisturbance W π →
            ∀ k : ℕ, Metric.infDist (trajectory f x π k) A ≤ M * rate (Metric.infDist x A) k := by
  exact Iff.rfl

/-- Under `IsUniformlyLocallyLpStable f W Xcal A p`, the exponent `p` is strictly positive. -/
theorem IsUniformlyLocallyLpStable.p_pos {E F : Type*} [PseudoMetricSpace E] {f : E × F → E}
    {W : Set F} {Xcal A : Set E} {p : ℝ} (h : IsUniformlyLocallyLpStable f W Xcal A p) :
    0 < p := by
  obtain ⟨_, _, _, _, _, hrate, _⟩ := h
  exact hrate.2.1

namespace IsLpDecayRate

variable {r p : ℝ} {rate : ℝ → ℕ → ℝ}

theorem r_pos (h : IsLpDecayRate r p rate) : 0 < r := by exact h.1
theorem p_pos (h : IsLpDecayRate r p rate) : 0 < p := by exact h.2.1
theorem rate_nonneg (h : IsLpDecayRate r p rate) : ∀ s ∈ Set.Icc 0 r, ∀ k : ℕ, 0 ≤ rate s k := by
  exact h.2.2.1
theorem continuousOn_rate (h : IsLpDecayRate r p rate) :
    ∀ k : ℕ, ContinuousOn (fun s ↦ rate s k) (Set.Icc 0 r) := by
  exact h.2.2.2.1
theorem monotoneOn_rate (h : IsLpDecayRate r p rate) :
    ∀ k : ℕ, MonotoneOn (fun s ↦ rate s k) (Set.Icc 0 r) := by
  exact h.2.2.2.2.1
theorem rate_zero (h : IsLpDecayRate r p rate) : ∀ k : ℕ, rate 0 k = 0 := by
  exact h.2.2.2.2.2.1
theorem antitone_rate (h : IsLpDecayRate r p rate) :
    ∀ s ∈ Set.Icc 0 r, Antitone (fun k : ℕ ↦ rate s k) := by
  exact h.2.2.2.2.2.2.1
theorem rate_zero_step_le (h : IsLpDecayRate r p rate) :
    ∀ s ∈ Set.Icc 0 r, rate s 0 ≤ s := by
  exact h.2.2.2.2.2.2.2.1
theorem summable_rate_rpow (h : IsLpDecayRate r p rate) :
    Summable (fun k : ℕ ↦ (rate r k) ^ p) := by
  exact h.2.2.2.2.2.2.2.2

theorem r_nonneg (h : IsLpDecayRate r p rate) : 0 ≤ r := by exact h.r_pos.le
theorem p_nonneg (h : IsLpDecayRate r p rate) : 0 ≤ p := by exact h.p_pos.le
theorem zero_mem_Icc (h : IsLpDecayRate r p rate) : (0 : ℝ) ∈ Set.Icc 0 r := by
  exact ⟨le_rfl, h.r_nonneg⟩
theorem r_mem_Icc (h : IsLpDecayRate r p rate) : r ∈ Set.Icc 0 r := by
  exact ⟨h.r_nonneg, le_rfl⟩

/-- For every `s ∈ [0, r]` and `k : ℕ`, `rate s k ≤ s`. -/
theorem rate_le_self (h : IsLpDecayRate r p rate) {s : ℝ} (hs : s ∈ Set.Icc 0 r) (k : ℕ) :
    rate s k ≤ s := by
  exact (h.antitone_rate s hs (Nat.zero_le k)).trans (h.rate_zero_step_le s hs)

/-- For every `s ∈ [0, r]` and `k : ℕ`, `rate s k ≤ rate r k`. -/
theorem rate_le_rate_r (h : IsLpDecayRate r p rate) {s : ℝ} (hs : s ∈ Set.Icc 0 r) (k : ℕ) :
    rate s k ≤ rate r k := by
  exact h.monotoneOn_rate k hs h.r_mem_Icc hs.2

/-- Set-level local $\ell_p$ stability bound on `reachableSetRaw`: if `Y ⊆ Xcal` is bounded and
`Metric.directedHausdorffDist Y A ≤ r`, then
`Metric.directedHausdorffDist (reachableSetRaw f W Y k) A ≤`
`M * rate (Metric.directedHausdorffDist Y A) k` for all `k : ℕ`. -/
theorem directedHausdorffDist_reachableSetRaw_le {E F : Type*} [PseudoMetricSpace E]
    {f : E × F → E} {W : Set F} {Xcal A : Set E} {M : ℝ} (h : IsLpDecayRate r p rate)
    (hM : 0 ≤ M)
    (hdist : ∀ x ∈ Xcal, Metric.infDist x A ≤ r →
      ∀ π : ℕ → F, IsAdmissibleDisturbance W π →
        ∀ k : ℕ, Metric.infDist (trajectory f x π k) A ≤ M * rate (Metric.infDist x A) k)
    {Y : Set E} (hYX : Y ⊆ Xcal) (hYb : Bornology.IsBounded Y)
    (hYr : Metric.directedHausdorffDist Y A ≤ r) (k : ℕ) :
    Metric.directedHausdorffDist (reachableSetRaw f W Y k) A ≤
      M * rate (Metric.directedHausdorffDist Y A) k := by
  have hd_mem : Metric.directedHausdorffDist Y A ∈ Set.Icc 0 r :=
    ⟨Metric.directedHausdorffDist_nonneg, hYr⟩
  have hrhs_nonneg : 0 ≤ M * rate (Metric.directedHausdorffDist Y A) k :=
    mul_nonneg hM (h.rate_nonneg _ hd_mem k)
  refine directedHausdorffDist_le_of_forall_infDist_le hrhs_nonneg ?_
  intro y hy
  obtain ⟨x, hx, π, hπ, rfl⟩ := mem_reachableSetRaw.mp hy
  have hx_le : Metric.infDist x A ≤ Metric.directedHausdorffDist Y A := by
    by_cases hA_ne : A.Nonempty
    · rw [Metric.directedHausdorffDist_def]
      obtain ⟨y₀, hy₀⟩ := hA_ne
      obtain ⟨R, hR⟩ := hYb.subset_closedBall y₀
      refine le_csSup ?_ ⟨x, hx, rfl⟩
      refine ⟨R, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (Metric.infDist_le_dist_of_mem hy₀).trans (Metric.mem_closedBall.mp (hR hz))
    · rw [Set.not_nonempty_iff_eq_empty.mp hA_ne]
      simp
  have hx_mem : Metric.infDist x A ∈ Set.Icc 0 r := ⟨Metric.infDist_nonneg, hx_le.trans hYr⟩
  calc
    Metric.infDist (trajectory f x π k) A ≤ M * rate (Metric.infDist x A) k :=
      hdist x (hYX hx) (hx_le.trans hYr) π hπ k
    _ ≤ M * rate (Metric.directedHausdorffDist Y A) k :=
      mul_le_mul_of_nonneg_left (h.monotoneOn_rate k hx_mem hd_mem hx_le) hM

/-- Set-level local $\ell_p$ stability bound on `reachableSet` for nonempty compact sets `Y`. -/
theorem directedHausdorffDist_reachableSet_le {E F : Type*} [PseudoMetricSpace E]
    [TopologicalSpace F] {f : E × F → E} (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) {Xcal A : Set E} {M : ℝ}
    (h : IsLpDecayRate r p rate) (hM : 0 ≤ M)
    (hdist : ∀ x ∈ Xcal, Metric.infDist x A ≤ r →
      ∀ π : ℕ → F, IsAdmissibleDisturbance (W : Set F) π →
        ∀ k : ℕ, Metric.infDist (trajectory f x π k) A ≤ M * rate (Metric.infDist x A) k)
    {Y : TopologicalSpace.NonemptyCompacts E} (hYX : (Y : Set E) ⊆ Xcal)
    (hYr : Metric.directedHausdorffDist (Y : Set E) A ≤ r) (k : ℕ) :
    Metric.directedHausdorffDist (reachableSet f hf W Y k : Set E) A ≤
      M * rate (Metric.directedHausdorffDist (Y : Set E) A) k := by
  rw [coe_reachableSet]
  exact h.directedHausdorffDist_reachableSetRaw_le hM hdist hYX Y.isCompact.isBounded hYr k

/-- For every `s ∈ [0, r]`, the series `∑_{k=0}^∞ (rate s k) ^ p` is summable. -/
theorem summable_rpow (h : IsLpDecayRate r p rate) {s : ℝ} (hs : s ∈ Set.Icc 0 r) :
    Summable (fun k : ℕ ↦ (rate s k) ^ p) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (h.rate_nonneg s hs k) p)
    (fun k ↦ Real.rpow_le_rpow (h.rate_nonneg s hs k) (h.rate_le_rate_r hs k) h.p_nonneg)
    h.summable_rate_rpow

/-- The series `∑_{k=0}^∞ (rate s k) ^ p` converges uniformly on `[0, r]`. -/
theorem tendstoUniformlyOn_rpow (h : IsLpDecayRate r p rate) :
    TendstoUniformlyOn (fun N s ↦ ∑ k ∈ Finset.range N, (rate s k) ^ p)
      (fun s ↦ ∑' k : ℕ, (rate s k) ^ p) Filter.atTop (Set.Icc 0 r) := by
  refine tendstoUniformlyOn_tsum_nat h.summable_rate_rpow fun k s hs ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (h.rate_nonneg s hs k) p)]
  exact Real.rpow_le_rpow (h.rate_nonneg s hs k) (h.rate_le_rate_r hs k) h.p_nonneg

/-- The infinite series `s ↦ ∑' k : ℕ, (rate s k) ^ p` is continuous on `[0, r]`. -/
theorem continuousOn_tsum_rpow (h : IsLpDecayRate r p rate) :
    ContinuousOn (fun s ↦ ∑' k : ℕ, (rate s k) ^ p) (Set.Icc 0 r) := by
  refine continuousOn_tsum (fun k ↦ (h.continuousOn_rate k).rpow_const fun _ _ ↦
    Or.inr h.p_nonneg) h.summable_rate_rpow fun k s hs ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (h.rate_nonneg s hs k) p)]
  exact Real.rpow_le_rpow (h.rate_nonneg s hs k) (h.rate_le_rate_r hs k) h.p_nonneg

/-- At `s = 0`, the infinite series `∑' k : ℕ, (rate 0 k) ^ p` equals `0`. -/
theorem tsum_rpow_zero (h : IsLpDecayRate r p rate) :
    (∑' k : ℕ, (rate 0 k) ^ p) = 0 := by
  simp [h.rate_zero, Real.zero_rpow h.p_pos.ne']

/-- For every `s ∈ [0, r]`, `rate s k → 0` as `k → ∞`. -/
theorem tendsto_rate_zero (h : IsLpDecayRate r p rate) {s : ℝ} (hs : s ∈ Set.Icc 0 r) :
    Filter.Tendsto (fun k : ℕ ↦ rate s k) Filter.atTop (𝓝 0) := by
  have htend_p : Filter.Tendsto (fun k : ℕ ↦ (rate s k) ^ p) Filter.atTop (𝓝 0) :=
    (h.summable_rpow hs).tendsto_atTop_zero
  have hpinv_pos : 0 < p⁻¹ := inv_pos.mpr h.p_pos
  have hcont : ContinuousAt (fun u : ℝ ↦ u ^ p⁻¹) 0 :=
    continuousAt_id.rpow_const (Or.inr hpinv_pos.le)
  have htend_comp :
      Filter.Tendsto (fun k : ℕ ↦ ((rate s k) ^ p) ^ p⁻¹)
        Filter.atTop (𝓝 ((0 : ℝ) ^ p⁻¹)) :=
    hcont.tendsto.comp htend_p
  rw [Real.zero_rpow hpinv_pos.ne'] at htend_comp
  refine htend_comp.congr fun k ↦ ?_
  rw [← Real.rpow_mul (h.rate_nonneg s hs k), mul_inv_cancel₀ h.p_pos.ne', Real.rpow_one]

/-- For every `s ∈ [0, r]`, `rate s k ∈ [0, 1]` for all sufficiently large `k : ℕ`. -/
theorem eventually_rate_mem_Icc (h : IsLpDecayRate r p rate) {s : ℝ} (hs : s ∈ Set.Icc 0 r) :
    ∀ᶠ k : ℕ in Filter.atTop, rate s k ∈ Set.Icc (0 : ℝ) 1 := by
  have hlt : ∀ᶠ k : ℕ in Filter.atTop, rate s k < 1 :=
    (h.tendsto_rate_zero hs).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hlt] with k hk
  exact ⟨h.rate_nonneg s hs k, hk.le⟩

/-- For every `s ∈ [0, r]` and `pBar ≥ p`, `(rate s k) ^ pBar ≤ (rate s k) ^ p` for all
sufficiently large `k : ℕ`. -/
theorem eventually_rpow_le_rpow (h : IsLpDecayRate r p rate) {s : ℝ} (hs : s ∈ Set.Icc 0 r)
    {pBar : ℝ} (hp : p ≤ pBar) :
    ∀ᶠ k : ℕ in Filter.atTop, (rate s k) ^ pBar ≤ (rate s k) ^ p := by
  filter_upwards [h.eventually_rate_mem_Icc hs] with k hk
  exact Real.rpow_le_rpow_of_exponent_ge' hk.1 hk.2 h.p_nonneg hp

/-- Any `IsLpDecayRate r p rate` also satisfies `IsLpDecayRate r pBar rate` whenever `p ≤ pBar`. -/
theorem of_le (h : IsLpDecayRate r p rate) {pBar : ℝ} (hp : p ≤ pBar) :
    IsLpDecayRate r pBar rate := by
  refine ⟨h.r_pos, h.p_pos.trans_le hp, h.rate_nonneg, h.continuousOn_rate, h.monotoneOn_rate,
    h.rate_zero, h.antitone_rate, h.rate_zero_step_le, ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually_rpow_le_rpow h.r_mem_Icc hp)
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (h.rate_nonneg r h.r_mem_Icc (k + N)) pBar)
    (fun k ↦ hN (k + N) (Nat.le_add_left N k))
    ((summable_nat_add_iff N).mpr h.summable_rate_rpow)

/-- For any `pBar ≥ p` and `s ∈ [0, r]`, `∑_{k=0}^∞ (rate s k) ^ pBar` is summable. -/
theorem summable_rpow_of_le (h : IsLpDecayRate r p rate) {pBar : ℝ} (hp : p ≤ pBar) {s : ℝ}
    (hs : s ∈ Set.Icc 0 r) :
    Summable (fun k : ℕ ↦ (rate s k) ^ pBar) := by
  exact (h.of_le hp).summable_rpow hs

/-- For any `pBar ≥ p`, the series `∑_{k=0}^∞ (rate s k) ^ pBar` converges uniformly on `[0, r]`.
-/
theorem tendstoUniformlyOn_rpow_of_le (h : IsLpDecayRate r p rate) {pBar : ℝ} (hp : p ≤ pBar) :
    TendstoUniformlyOn (fun N s ↦ ∑ k ∈ Finset.range N, (rate s k) ^ pBar)
      (fun s ↦ ∑' k : ℕ, (rate s k) ^ pBar) Filter.atTop (Set.Icc 0 r) := by
  exact (h.of_le hp).tendstoUniformlyOn_rpow

/-- For any `pBar ≥ p`, the infinite series `s ↦ ∑' k : ℕ, (rate s k) ^ pBar` is continuous on
`[0, r]`. -/
theorem continuousOn_tsum_rpow_of_le (h : IsLpDecayRate r p rate) {pBar : ℝ} (hp : p ≤ pBar) :
    ContinuousOn (fun s ↦ ∑' k : ℕ, (rate s k) ^ pBar) (Set.Icc 0 r) := by
  exact (h.of_le hp).continuousOn_tsum_rpow

/-- For any `pBar ≥ p`, `∑' k : ℕ, (rate 0 k) ^ pBar = 0`. -/
theorem tsum_rpow_zero_of_le (h : IsLpDecayRate r p rate) {pBar : ℝ} (hp : p ≤ pBar) :
    (∑' k : ℕ, (rate 0 k) ^ pBar) = 0 := by
  exact (h.of_le hp).tsum_rpow_zero

end IsLpDecayRate

end UniformLocalLpStability

/-! ### Polynomial and Exponential Decay Rate Regimes and Discrepancy Counterexample -/

section DecayRegimes

/-- Polynomial decay rate function `λ(s, k) = s / (1 + b * s * k) ^ q`. -/
def polyDecayRate (b q s : ℝ) (k : ℕ) : ℝ :=
  s / (1 + b * s * (k : ℝ)) ^ q

theorem polyDecayRate_def (b q s : ℝ) (k : ℕ) :
    polyDecayRate b q s k = s / (1 + b * s * (k : ℝ)) ^ q := by
  exact rfl

@[simp]
theorem polyDecayRate_zero (b q : ℝ) (k : ℕ) : polyDecayRate b q 0 k = 0 := by
  simp [polyDecayRate]

@[simp]
theorem polyDecayRate_zero_step (b q s : ℝ) : polyDecayRate b q s 0 = s := by
  simp [polyDecayRate]

/-- Nonnegativity of `polyDecayRate b q s k` for `0 ≤ b` and `0 ≤ s`. -/
theorem polyDecayRate_nonneg {b q s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) (k : ℕ) :
    0 ≤ polyDecayRate b q s k := by
  refine div_nonneg hs (Real.rpow_nonneg ?_ q)
  positivity

/-- For `0 ≤ b`, `0 ≤ q`, and `0 ≤ s`, `polyDecayRate b q s k ≤ s`. -/
theorem polyDecayRate_le_self {b q s : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hs : 0 ≤ s) (k : ℕ) :
    polyDecayRate b q s k ≤ s := by
  rw [polyDecayRate_def]
  have hden : 1 ≤ (1 + b * s * (k : ℝ)) ^ q := by
    have hbase : 1 ≤ 1 + b * s * (k : ℝ) := le_add_of_nonneg_right (by positivity)
    simpa using Real.rpow_le_rpow zero_le_one hbase hq
  exact div_le_self hs hden

/-- For `0 ≤ b`, `s ↦ polyDecayRate b q s k` is continuous on `[0, ∞)`. -/
theorem continuousOn_polyDecayRate {b q : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    ContinuousOn (fun s ↦ polyDecayRate b q s k) (Set.Ici 0) := by
  refine continuousOn_id.div ?_ ?_
  · have hlin : ContinuousOn (fun s : ℝ ↦ 1 + b * s * (k : ℝ)) (Set.Ici 0) := by
      fun_prop
    refine hlin.rpow_const fun s hs ↦ Or.inl ?_
    have hpos : 0 < 1 + b * s * (k : ℝ) := by
      have : 0 ≤ b * s * (k : ℝ) := mul_nonneg (mul_nonneg hb hs) (Nat.cast_nonneg k)
      linarith
    exact hpos.ne'
  · intro s hs
    have hpos : 0 < 1 + b * s * (k : ℝ) := by
      have : 0 ≤ b * s * (k : ℝ) := mul_nonneg (mul_nonneg hb hs) (Nat.cast_nonneg k)
      linarith
    exact (Real.rpow_pos_of_pos hpos q).ne'

/-- For `0 ≤ b`, `0 ≤ q`, and `0 ≤ s`, `k ↦ polyDecayRate b q s k` is antitone on `ℕ`. -/
theorem antitone_polyDecayRate {b q s : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hs : 0 ≤ s) :
    Antitone (fun k : ℕ ↦ polyDecayRate b q s k) := by
  intro k₁ k₂ hk
  dsimp only
  rw [polyDecayRate_def, polyDecayRate_def]
  have h1 : 0 < 1 + b * s * (k₁ : ℝ) := by
    have : 0 ≤ b * s * (k₁ : ℝ) := by positivity
    linarith
  have hle : 1 + b * s * (k₁ : ℝ) ≤ 1 + b * s * (k₂ : ℝ) := by
    gcongr
  exact div_le_div_of_nonneg_left hs (Real.rpow_pos_of_pos h1 q)
    (Real.rpow_le_rpow h1.le hle hq)

/-- For `0 ≤ b` and `q ≤ 1`, `s ↦ polyDecayRate b q s k` is monotone on `[0, ∞)`. -/
theorem monotoneOn_polyDecayRate {b q : ℝ} (hb : 0 ≤ b) (hq1 : q ≤ 1) (k : ℕ) :
    MonotoneOn (fun s ↦ polyDecayRate b q s k) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hs
  dsimp only
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s₁ from hs₁) with rfl | hs₁_pos
  · rw [polyDecayRate_zero]
    exact polyDecayRate_nonneg hb hs₂ k
  · have hs₂_pos : 0 < s₂ := hs₁_pos.trans_le hs
    let A₁ : ℝ := 1 + b * s₁ * (k : ℝ)
    let A₂ : ℝ := 1 + b * s₂ * (k : ℝ)
    have hA₁_pos : 0 < A₁ := by
      dsimp [A₁]
      positivity
    have hA₂_pos : 0 < A₂ := by
      dsimp [A₂]
      positivity
    have hA_le : A₁ ≤ A₂ := by
      dsimp [A₁, A₂]
      gcongr
    have hratio_ge : 1 ≤ A₂ / A₁ := (one_le_div hA₁_pos).mpr hA_le
    have hmul : A₂ * s₁ ≤ A₁ * s₂ := by
      dsimp [A₁, A₂]
      have hnonneg : 0 ≤ b * (k : ℝ) := by positivity
      nlinarith
    have hratio_le : A₂ / A₁ ≤ s₂ / s₁ := by
      rw [div_le_div_iff₀ hA₁_pos hs₁_pos]
      linarith
    have hrpow_le : (A₂ / A₁) ^ q ≤ s₂ / s₁ := by
      calc
        (A₂ / A₁) ^ q ≤ (A₂ / A₁) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hratio_ge hq1
        _ = A₂ / A₁ := Real.rpow_one _
        _ ≤ s₂ / s₁ := hratio_le
    rw [Real.div_rpow hA₂_pos.le hA₁_pos.le,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hA₁_pos q) hs₁_pos] at hrpow_le
    rw [polyDecayRate_def, polyDecayRate_def,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hA₁_pos q) (Real.rpow_pos_of_pos hA₂_pos q)]
    linarith

/-- Discrepancy counterexample for `polyDecayRate`: whenever `0 < b`, `0 < r`, and `1 < q`, there
exists a step `k : ℕ` at which `s ↦ polyDecayRate b q s k` is not monotone on `[0, r]`, so
`polyDecayRate b q` does not satisfy `IsLpDecayRate r p`. -/
theorem exists_not_monotoneOn_polyDecayRate_of_one_lt {b q r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hq : 1 < q) :
    ∃ k : ℕ, ¬ MonotoneOn (fun s ↦ polyDecayRate b q s k) (Set.Icc 0 r) := by
  have hbr : 0 < b * r := mul_pos hb hr
  have hhalf_pow : (1 / 2 : ℝ) ^ q < 1 / 2 := by
    calc
      (1 / 2 : ℝ) ^ q < (1 / 2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hq
      _ = 1 / 2 := Real.rpow_one _
  have htend_inv :
      Filter.Tendsto (fun k : ℕ ↦ (1 + b * r * (k : ℝ))⁻¹) Filter.atTop (𝓝 0) := by
    have htend_atTop :
        Filter.Tendsto (fun k : ℕ ↦ 1 + b * r * (k : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop hbr)
    exact tendsto_inv_atTop_zero.comp htend_atTop
  have htend_ratio :
      Filter.Tendsto
        (fun k : ℕ ↦ (1 + b * (r / 2) * (k : ℝ)) / (1 + b * r * (k : ℝ)))
        Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
    have hcongr :
        (fun k : ℕ ↦ (1 + b * (r / 2) * (k : ℝ)) / (1 + b * r * (k : ℝ))) =
          fun k : ℕ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 + b * r * (k : ℝ))⁻¹ := by
      ext k
      have hpos : (0 : ℝ) < 1 + b * r * (k : ℝ) := by positivity
      field_simp [hpos.ne']
      ring
    rw [hcongr]
    simpa using tendsto_const_nhds.add (htend_inv.const_mul (1 / 2 : ℝ))
  have hcont_rpow : ContinuousAt (fun u : ℝ ↦ u ^ q) (1 / 2 : ℝ) :=
    continuousAt_id.rpow_const (Or.inl (by norm_num))
  have htend_rpow :
      Filter.Tendsto
        (fun k : ℕ ↦ ((1 + b * (r / 2) * (k : ℝ)) / (1 + b * r * (k : ℝ))) ^ q)
        Filter.atTop (𝓝 ((1 / 2 : ℝ) ^ q)) :=
    hcont_rpow.tendsto.comp htend_ratio
  have hev :
      ∀ᶠ k : ℕ in Filter.atTop,
        ((1 + b * (r / 2) * (k : ℝ)) / (1 + b * r * (k : ℝ))) ^ q < 1 / 2 :=
    htend_rpow.eventually (gt_mem_nhds hhalf_pow)
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨k, fun hmono ↦ ?_⟩
  have hle := hmono ⟨by positivity, by linarith⟩ ⟨hr.le, le_rfl⟩ (by linarith : r / 2 ≤ r)
  dsimp only at hle
  have hA₁ : 0 < 1 + b * (r / 2) * (k : ℝ) := by positivity
  have hA₂ : 0 < 1 + b * r * (k : ℝ) := by positivity
  rw [Real.div_rpow hA₁.le hA₂.le,
    div_lt_iff₀ (Real.rpow_pos_of_pos hA₂ q)] at hk
  rw [polyDecayRate_def, polyDecayRate_def,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hA₁ q) (Real.rpow_pos_of_pos hA₂ q)] at hle
  nlinarith [hr, hk, hle]

/-- For `b, q, r, p > 0` satisfying `1 < p * q`, the series
`∑_{k=0}^∞ (polyDecayRate b q r k) ^ p` is summable. -/
theorem summable_polyDecayRate_rpow {b q r p : ℝ} (hb : 0 < b) (hq : 0 < q) (hr : 0 < r)
    (hp : 0 < p) (hpq : 1 < p * q) :
    Summable (fun k : ℕ ↦ (polyDecayRate b q r k) ^ p) := by
  rw [← summable_nat_add_iff 1]
  have hsum_inv : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (p * q))⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hpq)
  have hsum_base :
      Summable (fun k : ℕ ↦ (r ^ p / (b * r) ^ (p * q)) * (((k + 1 : ℕ) : ℝ) ^ (p * q))⁻¹) :=
    hsum_inv.mul_left (r ^ p / (b * r) ^ (p * q))
  refine Summable.of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (polyDecayRate_nonneg hb.le hr.le (k + 1)) p)
    (fun k ↦ ?_) hsum_base
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hbr_pos : 0 < b * r := mul_pos hb hr
  have hden_ge : b * r * ((k + 1 : ℕ) : ℝ) ≤ 1 + b * r * ((k + 1 : ℕ) : ℝ) :=
    le_add_of_nonneg_left zero_le_one
  have hpoly_le : polyDecayRate b q r (k + 1) ≤ r / (b * r * ((k + 1 : ℕ) : ℝ)) ^ q := by
    rw [polyDecayRate_def]
    exact div_le_div_of_nonneg_left hr.le
      (Real.rpow_pos_of_pos (mul_pos hbr_pos hk_pos) q)
      (Real.rpow_le_rpow (mul_pos hbr_pos hk_pos).le hden_ge hq.le)
  calc
    (polyDecayRate b q r (k + 1)) ^ p
      ≤ (r / (b * r * ((k + 1 : ℕ) : ℝ)) ^ q) ^ p :=
        Real.rpow_le_rpow (polyDecayRate_nonneg hb.le hr.le (k + 1)) hpoly_le hp.le
    _ = r ^ p / ((b * r * ((k + 1 : ℕ) : ℝ)) ^ q) ^ p :=
        Real.div_rpow hr.le (Real.rpow_nonneg (mul_pos hbr_pos hk_pos).le q) p
    _ = r ^ p / (b * r * ((k + 1 : ℕ) : ℝ)) ^ (p * q) := by
        rw [← Real.rpow_mul (mul_pos hbr_pos hk_pos).le, mul_comm q p]
    _ = (r ^ p / (b * r) ^ (p * q)) * (((k + 1 : ℕ) : ℝ) ^ (p * q))⁻¹ := by
        rw [Real.mul_rpow hbr_pos.le hk_pos.le, div_mul_eq_div_div, div_eq_mul_inv]

/-- `polyDecayRate b q` satisfies `IsLpDecayRate r p` whenever `b > 0`, `q ∈ (0, 1]`, `r > 0`,
`p > 0`, and `1 < p * q`. -/
theorem isLpDecayRate_polyDecayRate {b q r p : ℝ} (hb : 0 < b) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hr : 0 < r) (hp : 0 < p) (hpq : 1 < p * q) :
    IsLpDecayRate r p (polyDecayRate b q) := by
  exact ⟨hr, hp,
    fun _ hs k ↦ polyDecayRate_nonneg hb.le hs.1 k,
    fun k ↦ (continuousOn_polyDecayRate hb.le k).mono Set.Icc_subset_Ici_self,
    fun k ↦ (monotoneOn_polyDecayRate hb.le hq1 k).mono Set.Icc_subset_Ici_self,
    polyDecayRate_zero b q,
    fun _ hs ↦ antitone_polyDecayRate hb.le hq0.le hs.1,
    fun s _ ↦ (polyDecayRate_zero_step b q s).le,
    summable_polyDecayRate_rpow hb hq0 hr hp hpq⟩

/-- Quadratic-denominator polynomial decay rate `λ(s, k) = s / (1 + b * s ^ 2 * k) ^ q` arising
in polynomial Lyapunov decay $1 / \nu(x_k) \ge 1 / \nu(x_0) + b k$. -/
def quadPolyDecayRate (b q s : ℝ) (k : ℕ) : ℝ :=
  s / (1 + b * s ^ 2 * (k : ℝ)) ^ q

theorem quadPolyDecayRate_def (b q s : ℝ) (k : ℕ) :
    quadPolyDecayRate b q s k = s / (1 + b * s ^ 2 * (k : ℝ)) ^ q := by
  exact rfl

@[simp]
theorem quadPolyDecayRate_zero (b q : ℝ) (k : ℕ) : quadPolyDecayRate b q 0 k = 0 := by
  simp [quadPolyDecayRate]

@[simp]
theorem quadPolyDecayRate_zero_step (b q s : ℝ) : quadPolyDecayRate b q s 0 = s := by
  simp [quadPolyDecayRate]

/-- `quadPolyDecayRate b q` satisfies `IsLpDecayRate r p` whenever `b > 0`, `q ∈ (0, 1 / 2]`,
`r > 0`, `p > 0`, and `1 < p * q`. -/
theorem isLpDecayRate_quadPolyDecayRate {b q r p : ℝ} (hb : 0 < b) (hq0 : 0 < q)
    (hq_half : q ≤ 1 / 2) (hr : 0 < r) (hp : 0 < p) (hpq : 1 < p * q) :
    IsLpDecayRate r p (quadPolyDecayRate b q) := by
  refine ⟨hr, hp, ?_, ?_, ?_, quadPolyDecayRate_zero b q, ?_,
    fun s _ ↦ (quadPolyDecayRate_zero_step b q s).le, ?_⟩
  · intro s hs k
    exact div_nonneg hs.1 (Real.rpow_nonneg (by positivity) q)
  · intro k
    refine continuousOn_id.div ?_ ?_
    · have hquad : ContinuousOn (fun s : ℝ ↦ 1 + b * s ^ 2 * (k : ℝ)) (Set.Icc 0 r) := by
        fun_prop
      exact hquad.rpow_const fun s _ ↦ Or.inl (by positivity)
    · intro s _
      exact (Real.rpow_pos_of_pos (by positivity) q).ne'
  · intro k s₁ hs₁ s₂ hs₂ hs
    dsimp only
    rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁_pos
    · rw [quadPolyDecayRate_zero]
      exact div_nonneg hs₂.1 (Real.rpow_nonneg (by positivity) q)
    · have hs₂_pos : 0 < s₂ := hs₁_pos.trans_le hs
      let A₁ : ℝ := 1 + b * s₁ ^ 2 * (k : ℝ)
      let A₂ : ℝ := 1 + b * s₂ ^ 2 * (k : ℝ)
      have hA₁_pos : 0 < A₁ := by
        dsimp [A₁]
        positivity
      have hA₂_pos : 0 < A₂ := by
        dsimp [A₂]
        positivity
      have hsq_le : s₁ ^ 2 ≤ s₂ ^ 2 := pow_le_pow_left₀ hs₁_pos.le hs 2
      have hA_le : A₁ ≤ A₂ := by
        dsimp [A₁, A₂]
        gcongr
      have hratio_ge : 1 ≤ A₂ / A₁ := (one_le_div hA₁_pos).mpr hA_le
      have hmul : A₂ * s₁ ^ 2 ≤ A₁ * s₂ ^ 2 := by
        dsimp [A₁, A₂]
        have hbk : 0 ≤ b * (k : ℝ) := by positivity
        nlinarith
      have hratio_le : A₂ / A₁ ≤ (s₂ / s₁) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hA₁_pos (sq_pos_of_pos hs₁_pos)]
        linarith
      have hrpow_le : (A₂ / A₁) ^ q ≤ s₂ / s₁ := by
        calc
          (A₂ / A₁) ^ q ≤ (A₂ / A₁) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hratio_ge hq_half
          _ ≤ (((s₂ / s₁) ^ 2 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (div_nonneg hA₂_pos.le hA₁_pos.le) hratio_le (by norm_num)
          _ = s₂ / s₁ := by
            rw [← Real.rpow_natCast (s₂ / s₁) 2,
              ← Real.rpow_mul (div_nonneg hs₂_pos.le hs₁_pos.le)]
            norm_num
      rw [Real.div_rpow hA₂_pos.le hA₁_pos.le,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hA₁_pos q) hs₁_pos] at hrpow_le
      rw [quadPolyDecayRate_def, quadPolyDecayRate_def,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hA₁_pos q) (Real.rpow_pos_of_pos hA₂_pos q)]
      linarith
  · intro s hs k₁ k₂ hk
    dsimp only
    rw [quadPolyDecayRate_def, quadPolyDecayRate_def]
    have h1 : 0 < 1 + b * s ^ 2 * (k₁ : ℝ) := by positivity
    have hle : 1 + b * s ^ 2 * (k₁ : ℝ) ≤ 1 + b * s ^ 2 * (k₂ : ℝ) := by gcongr
    exact div_le_div_of_nonneg_left hs.1 (Real.rpow_pos_of_pos h1 q)
      (Real.rpow_le_rpow h1.le hle hq0.le)
  · rw [← summable_nat_add_iff 1]
    have hsum_inv : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (p * q))⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hpq)
    have hsum_base :
        Summable
          (fun k : ℕ ↦
            (r ^ p / (b * r ^ 2) ^ (p * q)) * (((k + 1 : ℕ) : ℝ) ^ (p * q))⁻¹) :=
      hsum_inv.mul_left (r ^ p / (b * r ^ 2) ^ (p * q))
    refine Summable.of_nonneg_of_le
      (fun k ↦ Real.rpow_nonneg (div_nonneg hr.le (Real.rpow_nonneg (by positivity) q)) p)
      (fun k ↦ ?_) hsum_base
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hbr_pos : 0 < b * r ^ 2 := mul_pos hb (sq_pos_of_pos hr)
    have hden_ge : b * r ^ 2 * ((k + 1 : ℕ) : ℝ) ≤ 1 + b * r ^ 2 * ((k + 1 : ℕ) : ℝ) :=
      le_add_of_nonneg_left zero_le_one
    have hpoly_le :
        quadPolyDecayRate b q r (k + 1) ≤ r / (b * r ^ 2 * ((k + 1 : ℕ) : ℝ)) ^ q := by
      rw [quadPolyDecayRate_def]
      exact div_le_div_of_nonneg_left hr.le
        (Real.rpow_pos_of_pos (mul_pos hbr_pos hk_pos) q)
        (Real.rpow_le_rpow (mul_pos hbr_pos hk_pos).le hden_ge hq0.le)
    calc
      (quadPolyDecayRate b q r (k + 1)) ^ p
        ≤ (r / (b * r ^ 2 * ((k + 1 : ℕ) : ℝ)) ^ q) ^ p :=
          Real.rpow_le_rpow (div_nonneg hr.le (Real.rpow_nonneg (by positivity) q)) hpoly_le hp.le
      _ = r ^ p / ((b * r ^ 2 * ((k + 1 : ℕ) : ℝ)) ^ q) ^ p :=
          Real.div_rpow hr.le (Real.rpow_nonneg (mul_pos hbr_pos hk_pos).le q) p
      _ = r ^ p / (b * r ^ 2 * ((k + 1 : ℕ) : ℝ)) ^ (p * q) := by
          rw [← Real.rpow_mul (mul_pos hbr_pos hk_pos).le, mul_comm q p]
      _ = (r ^ p / (b * r ^ 2) ^ (p * q)) * (((k + 1 : ℕ) : ℝ) ^ (p * q))⁻¹ := by
          rw [Real.mul_rpow hbr_pos.le hk_pos.le, div_mul_eq_div_div, div_eq_mul_inv]

/-- Exponential decay rate function `λ(s, k) = s * b ^ k`. -/
def expDecayRate (b s : ℝ) (k : ℕ) : ℝ :=
  s * b ^ k

theorem expDecayRate_def (b s : ℝ) (k : ℕ) : expDecayRate b s k = s * b ^ k := by
  exact rfl

@[simp]
theorem expDecayRate_zero (b : ℝ) (k : ℕ) : expDecayRate b 0 k = 0 := by
  simp [expDecayRate]

@[simp]
theorem expDecayRate_zero_step (b s : ℝ) : expDecayRate b s 0 = s := by
  simp [expDecayRate]

/-- Nonnegativity of `expDecayRate b s k` for `0 ≤ b` and `0 ≤ s`. -/
theorem expDecayRate_nonneg {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) (k : ℕ) :
    0 ≤ expDecayRate b s k := by
  exact mul_nonneg hs (pow_nonneg hb k)

/-- For `0 ≤ b ≤ 1` and `0 ≤ s`, `expDecayRate b s k ≤ s`. -/
theorem expDecayRate_le_self {b s : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hs : 0 ≤ s) (k : ℕ) :
    expDecayRate b s k ≤ s := by
  exact mul_le_of_le_one_right hs (pow_le_one₀ hb0 hb1)

/-- Continuity of `s ↦ expDecayRate b s k`. -/
@[continuity, fun_prop]
theorem continuous_expDecayRate (b : ℝ) (k : ℕ) :
    Continuous (fun s ↦ expDecayRate b s k) := by
  rw [show (fun s ↦ expDecayRate b s k) = fun s ↦ s * b ^ k by ext s; exact expDecayRate_def b s k]
  exact continuous_id.mul continuous_const

/-- For `0 ≤ b`, `s ↦ expDecayRate b s k` is monotone on `ℝ`. -/
theorem monotone_expDecayRate {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    Monotone (fun s ↦ expDecayRate b s k) := by
  intro _ _ h
  dsimp only
  rw [expDecayRate_def, expDecayRate_def]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hb k)

/-- For `0 ≤ b ≤ 1` and `0 ≤ s`, `k ↦ expDecayRate b s k` is antitone on `ℕ`. -/
theorem antitone_expDecayRate {b s : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hs : 0 ≤ s) :
    Antitone (fun k : ℕ ↦ expDecayRate b s k) := by
  intro _ _ hk
  dsimp only
  rw [expDecayRate_def, expDecayRate_def]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb0 hb1 hk) hs

/-- For `0 ≤ b < 1`, `0 ≤ r`, and `0 < p`, `∑_{k=0}^∞ (expDecayRate b r k) ^ p` is summable. -/
theorem summable_expDecayRate_rpow {b r p : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hr : 0 ≤ r)
    (hp : 0 < p) :
    Summable (fun k : ℕ ↦ (expDecayRate b r k) ^ p) := by
  have hbp_nonneg : 0 ≤ b ^ p := Real.rpow_nonneg hb0 p
  have hbp_lt : b ^ p < 1 := Real.rpow_lt_one hb0 hb1 hp
  have hgeom : Summable (fun k : ℕ ↦ r ^ p * (b ^ p) ^ k) :=
    (summable_geometric_of_lt_one hbp_nonneg hbp_lt).mul_left (r ^ p)
  refine hgeom.congr fun k ↦ ?_
  rw [expDecayRate_def, Real.mul_rpow hr (pow_nonneg hb0 k),
    ← Real.rpow_natCast b k, ← Real.rpow_mul hb0, mul_comm (k : ℝ) p,
    Real.rpow_mul hb0, Real.rpow_natCast]

/-- `expDecayRate b` satisfies `IsLpDecayRate r p` whenever `0 ≤ b < 1`, `0 < r`, and `0 < p`. -/
theorem isLpDecayRate_expDecayRate {b r p : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hr : 0 < r)
    (hp : 0 < p) :
    IsLpDecayRate r p (expDecayRate b) := by
  exact ⟨hr, hp,
    fun _ hs k ↦ expDecayRate_nonneg hb0 hs.1 k,
    fun k ↦ (continuous_expDecayRate b k).continuousOn,
    fun k ↦ (monotone_expDecayRate hb0 k).monotoneOn _,
    expDecayRate_zero b,
    fun _ hs ↦ antitone_expDecayRate hb0 hb1.le hs.1,
    fun s _ ↦ (expDecayRate_zero_step b s).le,
    summable_expDecayRate_rpow hb0 hb1 hr.le hp⟩

/-- Establish `IsUniformlyLocallyLpStable` from polynomial decay `polyDecayRate b q` with
`0 < q ≤ 1` and `1 < p * q`. -/
theorem isUniformlyLocallyLpStable_of_polyDecay {E F : Type*} [PseudoMetricSpace E]
    {f : E × F → E} {W : Set F} {Xcal A : Set E} {r M p b q : ℝ}
    (hr : 0 < r) (hM : 1 ≤ M) (hp : 0 < p) (hb : 0 < b) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hpq : 1 < p * q)
    (hdist : ∀ x ∈ Xcal, Metric.infDist x A ≤ r →
      ∀ π : ℕ → F, IsAdmissibleDisturbance W π →
        ∀ k : ℕ,
          Metric.infDist (trajectory f x π k) A ≤
            M * polyDecayRate b q (Metric.infDist x A) k) :
    IsUniformlyLocallyLpStable f W Xcal A p := by
  exact ⟨r, hr, M, hM, polyDecayRate b q, isLpDecayRate_polyDecayRate hb hq0 hq1 hr hp hpq, hdist⟩

/-- Establish `IsUniformlyLocallyLpStable` from exponential decay `expDecayRate b` with
`0 ≤ b < 1`. -/
theorem isUniformlyLocallyLpStable_of_expDecay {E F : Type*} [PseudoMetricSpace E]
    {f : E × F → E} {W : Set F} {Xcal A : Set E} {r M p b : ℝ}
    (hr : 0 < r) (hM : 1 ≤ M) (hp : 0 < p) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hdist : ∀ x ∈ Xcal, Metric.infDist x A ≤ r →
      ∀ π : ℕ → F, IsAdmissibleDisturbance W π →
        ∀ k : ℕ,
          Metric.infDist (trajectory f x π k) A ≤
            M * expDecayRate b (Metric.infDist x A) k) :
    IsUniformlyLocallyLpStable f W Xcal A p := by
  exact ⟨r, hr, M, hM, expDecayRate b, isLpDecayRate_expDecayRate hb0 hb1 hr hp, hdist⟩

end DecayRegimes

/-! ### Safe Robust DOA, Safe Robust ROAs, and Safe Robust DOUA -/

section SafeRobustDOA

variable {E F : Type*} [PseudoMetricSpace E]

/-- The safe robust domain of attraction (DOA) $\mathcal{D}_{\mathcal{A}}^{\mathcal{X}}$ to a
target set `A` within a safe set `Xcal`: all states `x : E` from which every trajectory under
any admissible disturbance sequence valued in `W` remains in `Xcal` for all time and converges in
point-set distance to `A`. -/
def safeRobustDOA (f : E × F → E) (W : Set F) (Xcal : Set E) (A : Set E) : Set E :=
  {x : E | ∀ π : ℕ → F, IsAdmissibleDisturbance W π →
    (∀ k : ℕ, trajectory f x π k ∈ Xcal) ∧
      Filter.Tendsto (fun k : ℕ ↦ Metric.infDist (trajectory f x π k) A) Filter.atTop (𝓝 0)}

theorem safeRobustDOA_def (f : E × F → E) (W : Set F) (Xcal : Set E) (A : Set E) :
    safeRobustDOA f W Xcal A =
      {x : E | ∀ π : ℕ → F, IsAdmissibleDisturbance W π →
        (∀ k : ℕ, trajectory f x π k ∈ Xcal) ∧
          Filter.Tendsto (fun k : ℕ ↦ Metric.infDist (trajectory f x π k) A)
            Filter.atTop (𝓝 0)} := by
  exact rfl

@[simp, grind =]
theorem mem_safeRobustDOA {f : E × F → E} {W : Set F} {Xcal A : Set E} {x : E} :
    x ∈ safeRobustDOA f W Xcal A ↔
      ∀ π : ℕ → F, IsAdmissibleDisturbance W π →
        (∀ k : ℕ, trajectory f x π k ∈ Xcal) ∧
          Filter.Tendsto (fun k : ℕ ↦ Metric.infDist (trajectory f x π k) A)
            Filter.atTop (𝓝 0) := by
  exact Iff.rfl

/-- A subset `Ω` is a safe robust region of attraction (ROA) to `A` within `Xcal` if
`Ω ⊆ safeRobustDOA f W Xcal A`, `A ⊆ Ω`, and `Ω` is forward invariant under `f(·, W)`. -/
def IsSafeRobustROA (f : E × F → E) (W : Set F) (Xcal : Set E) (A : Set E) (Ω : Set E) : Prop :=
  Ω ⊆ safeRobustDOA f W Xcal A ∧ A ⊆ Ω ∧ ∀ x ∈ Ω, ∀ w ∈ W, f (x, w) ∈ Ω

theorem isSafeRobustROA_def (f : E × F → E) (W : Set F) (Xcal : Set E) (A : Set E) (Ω : Set E) :
    IsSafeRobustROA f W Xcal A Ω ↔
      Ω ⊆ safeRobustDOA f W Xcal A ∧ A ⊆ Ω ∧ ∀ x ∈ Ω, ∀ w ∈ W, f (x, w) ∈ Ω := by
  exact Iff.rfl

/-- The safe robust domain of uniform attraction (DOUA)
$\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}}$ to a target set `A` within a safe set `Xcal`:
all states `x : E` whose reachable sets `reachableSetRaw f W {x} k` remain inside `Xcal` for all
`k : ℕ` and converge to `A` in directed Hausdorff distance as `k → ∞`. -/
def safeRobustDOUA (f : E × F → E) (W : Set F) (Xcal : Set E) (A : Set E) : Set E :=
  {x : E | (∀ k : ℕ, reachableSetRaw f W {x} k ⊆ Xcal) ∧
    Filter.Tendsto (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSetRaw f W {x} k) A)
      Filter.atTop (𝓝 0)}

theorem safeRobustDOUA_def (f : E × F → E) (W : Set F) (Xcal : Set E) (A : Set E) :
    safeRobustDOUA f W Xcal A =
      {x : E | (∀ k : ℕ, reachableSetRaw f W {x} k ⊆ Xcal) ∧
        Filter.Tendsto
          (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSetRaw f W {x} k) A)
          Filter.atTop (𝓝 0)} := by
  exact rfl

@[simp, grind =]
theorem mem_safeRobustDOUA {f : E × F → E} {W : Set F} {Xcal A : Set E} {x : E} :
    x ∈ safeRobustDOUA f W Xcal A ↔
      (∀ k : ℕ, reachableSetRaw f W {x} k ⊆ Xcal) ∧
        Filter.Tendsto
          (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSetRaw f W {x} k) A)
          Filter.atTop (𝓝 0) := by
  exact Iff.rfl

/-- When `W` is nonempty, `safeRobustDOA f W Xcal A ⊆ Xcal`. -/
theorem safeRobustDOA_subset_safeSet {f : E × F → E} {W : Set F} (hW : W.Nonempty)
    {Xcal A : Set E} : safeRobustDOA f W Xcal A ⊆ Xcal := by
  intro x hx
  obtain ⟨w₀, hw₀⟩ := hW
  have hπ₀ : IsAdmissibleDisturbance W (fun _ ↦ w₀) :=
    (isAdmissibleDisturbance_def W _).mpr fun _ ↦ hw₀
  simpa only [trajectory_zero] using (hx (fun _ ↦ w₀) hπ₀).1 0

/-- When `W` is nonempty, `safeRobustDOUA f W Xcal A ⊆ Xcal`. -/
theorem safeRobustDOUA_subset_safeSet {f : E × F → E} {W : Set F} (hW : W.Nonempty)
    {Xcal A : Set E} : safeRobustDOUA f W Xcal A ⊆ Xcal := by
  intro x hx
  have h0 := hx.1 0
  rw [reachableSetRaw_zero hW] at h0
  exact h0 (Set.mem_singleton x)

/-- Forward invariance of `safeRobustDOA f W Xcal A` under one step of the dynamics for any
disturbance `w ∈ W`. -/
theorem mapsTo_safeRobustDOA {f : E × F → E} {W : Set F} {Xcal A : Set E} {x : E}
    (hx : x ∈ safeRobustDOA f W Xcal A) {w : F} (hw : w ∈ W) :
    f (x, w) ∈ safeRobustDOA f W Xcal A := by
  intro π hπ
  let π' : ℕ → F := fun k ↦
    match k with
    | 0 => w
    | k + 1 => π k
  have hπ' : IsAdmissibleDisturbance W π' := by
    rw [isAdmissibleDisturbance_def]
    intro k
    cases k with
    | zero => exact hw
    | succ k => exact (isAdmissibleDisturbance_def W π).mp hπ k
  have hshift : ∀ k : ℕ, trajectory f x π' (k + 1) = trajectory f (f (x, w)) π k := by
    intro k
    rw [trajectory_one_add]
  obtain ⟨hsafe, htend⟩ := hx π' hπ'
  refine ⟨fun k ↦ by simpa only [hshift k] using hsafe (k + 1), ?_⟩
  have htend' := (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  simpa only [hshift] using htend'

/-- The safe robust DOUA is contained in the safe robust DOA when `f` is continuous and `W` is a
nonempty compact disturbance set. -/
theorem safeRobustDOUA_subset_safeRobustDOA [TopologicalSpace F] {f : E × F → E}
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) {Xcal A : Set E} :
    safeRobustDOUA f (W : Set F) Xcal A ⊆ safeRobustDOA f (W : Set F) Xcal A := by
  intro x ⟨hsafe, htend⟩ π hπ
  refine ⟨fun k ↦ hsafe k (mem_reachableSetRaw.mpr ⟨x, Set.mem_singleton x, π, hπ, rfl⟩), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ Metric.infDist_nonneg) fun k ↦ ?_
  have hcomp : IsCompact (reachableSetRaw f (W : Set F) {x} k) :=
    isCompact_reachableSetRaw hf W.isCompact isCompact_singleton k
  exact Metric.infDist_le_directedHausdorffDist hcomp
    (mem_reachableSetRaw.mpr ⟨x, Set.mem_singleton x, π, hπ, rfl⟩)

/-- Any robust invariant set `A` is contained in `safeRobustDOUA f W Xcal A`. -/
theorem subset_safeRobustDOUA_of_isRobustInvariantSet {f : E × F → E} {W : Set F} {Xcal : Set E}
    {A : TopologicalSpace.NonemptyCompacts E} (hA : IsRobustInvariantSet f W Xcal A) :
    (A : Set E) ⊆ safeRobustDOUA f W Xcal (A : Set E) := by
  intro x hx
  have hsub : ∀ k : ℕ, reachableSetRaw f W {x} k ⊆ (A : Set E) := fun k ↦
    (reachableSetRaw_mono f W (Set.singleton_subset_iff.mpr hx) k).trans
      (hA.reachableSetRaw_subset k)
  refine ⟨fun k ↦ (hsub k).trans hA.subset_safeSet, ?_⟩
  have hzero :
      ∀ k : ℕ, Metric.directedHausdorffDist (reachableSetRaw f W {x} k) (A : Set E) = 0 := by
    intro k
    refine le_antisymm ?_ Metric.directedHausdorffDist_nonneg
    refine directedHausdorffDist_le_of_forall_infDist_le le_rfl fun y hy ↦ ?_
    exact (Metric.infDist_zero_of_mem (hsub k hy)).le
  simpa only [hzero] using tendsto_const_nhds

/-- Any robust invariant set `A` is contained in `safeRobustDOA f W Xcal A`. -/
theorem subset_safeRobustDOA_of_isRobustInvariantSet {f : E × F → E} {W : Set F} {Xcal : Set E}
    {A : TopologicalSpace.NonemptyCompacts E} (hA : IsRobustInvariantSet f W Xcal A) :
    (A : Set E) ⊆ safeRobustDOA f W Xcal (A : Set E) := by
  intro x hx π hπ
  refine ⟨fun k ↦ hA.trajectory_mem_safeSet hx hπ k, ?_⟩
  have hzero : ∀ k : ℕ, Metric.infDist (trajectory f x π k) (A : Set E) = 0 := fun k ↦
    Metric.infDist_zero_of_mem (hA.trajectory_mem hx hπ k)
  simpa only [hzero] using tendsto_const_nhds

/-- The safe robust domain of attraction `safeRobustDOA f W Xcal A` is itself a safe robust region
of attraction (and thus the maximal safe robust ROA). -/
theorem isSafeRobustROA_safeRobustDOA {f : E × F → E} {W : Set F} {Xcal : Set E}
    {A : TopologicalSpace.NonemptyCompacts E} (hA : IsRobustInvariantSet f W Xcal A) :
    IsSafeRobustROA f W Xcal (A : Set E) (safeRobustDOA f W Xcal (A : Set E)) := by
  exact ⟨Subset.rfl, subset_safeRobustDOA_of_isRobustInvariantSet hA,
    fun _ hx _ hw ↦ mapsTo_safeRobustDOA hx hw⟩

end SafeRobustDOA

end Papers.arxiv_2603_03082

end
