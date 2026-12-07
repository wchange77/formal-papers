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

public import Papers.arxiv_2603_03082.ValueFunctions

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Bellman-Type and Zubov-Type Equations, Uniqueness, and Robust Lyapunov Properties

This module formalizes Section V.B of Serry, Fitzsimmons, and Liu (`arXiv:2603.03082v1`) in Lean
under standard Lean axioms: the Zubov stage-cost transforms $\xi(X) = 1 - \exp(-\Psi(X))$ and
$\beta(X) = \exp(\Psi(X)) - 1$, the Bellman-type equation for $\mathcal{V}$ and the two
Zubov-type equations for $\mathcal{W}$, the strict upper bound $w(X) < 1$ on
$\mathcal{K}(\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}})$, uniqueness of solutions to the
Bellman equation on $\mathcal{K}(\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}})$, global
uniqueness of bounded solutions to the first Zubov equation over $\mathcal{K}(E)$, and the
singleton robust Lyapunov properties of $\mathcal{V}$ and $\mathcal{W}$.

## Main declarations

- `Papers.arxiv_2603_03082.zubovXi`, `zubovBeta`: transformed stage costs
  $\xi(X) = 1 - \exp(-\Psi(X))$ and $\beta(X) = \exp(\Psi(X)) - 1$ together with positivity,
  finiteness, and continuity lemmas.
- `Papers.arxiv_2603_03082.valueV_eq_stageCostPsi_add_valueV_setMap`,
  `valueVReal_eq_stageCostPsiReal_add_valueVReal_setMap`, `one_sub_valueW_eq`,
  `valueW_sub_valueW_setMap`, `zubovEqn2_of_zubovEqn1_on_compactSubsets`,
  `valueW_sub_valueW_setMap_eq_zubovBeta`: Bellman-type and Zubov-type functional equations for
  $\mathcal{V}$ and $\mathcal{W}$.
- `Papers.arxiv_2603_03082.lt_one_of_zubovEqn1_on_safeRobustDOUA`,
  `lt_one_of_zubovEqn1_subtype_safeRobustDOUA`,
  `eq_valueVReal_of_lyapunovEqn_on_safeRobustDOUA`,
  `eq_valueVReal_of_lyapunovEqn_subtype_safeRobustDOUA`: strict bound $w < 1$ and uniqueness of
  Bellman solutions on $\mathcal{K}(\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}})$.
- `Papers.arxiv_2603_03082.zubovEqn1_diff_eq`, `zubovEqn1_diff_setMap_eq_on_safe`,
  `eq_valueW_of_bounded_zubovEqn1`, `eq_valueW_of_forall_abs_le_zubovEqn1`: difference
  propagators and global uniqueness $w = \mathcal{W}$ for bounded solutions on $\mathcal{K}(E)$.
- `Papers.arxiv_2603_03082.valueV_singletonCompact_eq_zero_iff`,
  `valueW_singletonCompact_eq_zero_iff`, `bddAbove_image_valueVReal_singletonCompact`,
  `bddAbove_image_valueW_singletonCompact`, `valueVReal_singletonCompact_sub_sSup_pos`,
  `valueW_singletonCompact_sub_sSup_pos`: singleton positive definiteness and strict worst-case
  one-step decrease of $\mathcal{V}(\{\cdot\})$ and $\mathcal{W}(\{\cdot\})$.

## Source correspondence

- `\label{eq:xi}` and `\label{eq:beta}` (`ArxiV.tex:1017-1019, 1046-1048`): `zubovXi`,
  `zubovBeta`.
- `\label{Thm:LyapunovEquation}`, `\label{eq:LyapunovEqn}` (`ArxiV.tex:993-1010`):
  `valueV_eq_stageCostPsi_add_valueV_setMap`,
  `valueVReal_eq_stageCostPsiReal_add_valueVReal_setMap`,
  `valueVReal_eq_stageCostPsiReal_add_valueVReal_setMap_of_safeRobustDOA`.
- `\label{thm:ZubovEqn1}`, `\label{eq:ZubovEqn1}` (`ArxiV.tex:1011-1037`):
  `one_sub_valueW_eq`, `valueW_sub_valueW_setMap`.
- `\label{thm:ZubovEqn2}`, `\label{eq:ZubovEqn2}` (`ArxiV.tex:1039-1061`):
  `zubovEqn2_of_zubovEqn1_on_compactSubsets`, `one_sub_valueW_setMap_eq_exp_mul`,
  `valueW_sub_valueW_setMap_eq_zubovBeta`.
- `\label{lem:boundedness}` (`ArxiV.tex:1063-1084`):
  `lt_one_of_zubovEqn1_on_safeRobustDOUA_of_mem`, `lt_one_of_zubovEqn1_on_safeRobustDOUA`,
  `lt_one_of_zubovEqn1_subtype_safeRobustDOUA`.
- `\label{thm:LyapunovEqnUniqueness}` (`ArxiV.tex:1087-1107`):
  `sub_reachableSet_eq_sum_stageCostPsiReal_of_lyapunovEqn`,
  `eq_valueVReal_of_lyapunovEqn_on_safeRobustDOUA_of_mem`,
  `eq_valueVReal_of_lyapunovEqn_on_safeRobustDOUA`,
  `eq_valueVReal_of_lyapunovEqn_subtype_safeRobustDOUA`,
  `eq_valueVReal_of_lyapunovEqn_on_safeRobustDOA`.
- Global Zubov uniqueness, `\label{eq:difference2}`
  (`ArxiV.tex:1110-1180`): `zubovEqn1_diff_eq`, `zubovEqn1_diff_setMap_eq_on_safe`,
  `eq_valueW_of_bounded_zubovEqn1`, `eq_valueW_of_forall_abs_le_zubovEqn1`.
- `\label{eq:ValueFunctionsAreLyapunov}` (`ArxiV.tex:1182-1207`):
  `valueV_singletonCompact_eq_zero_iff`, `valueV_singletonCompact_pos_iff`,
  `valueW_singletonCompact_eq_zero_iff`, `valueW_singletonCompact_pos_iff`,
  `valueVReal_singletonCompact_eq_zero_iff`, `valueVReal_singletonCompact_pos_iff`,
  `bddAbove_image_valueVReal_singletonCompact`, `bddAbove_image_valueW_singletonCompact`,
  `stageCostPsiReal_le_valueVReal_singletonCompact_sub_sSup`,
  `valueVReal_singletonCompact_sub_sSup_pos`, `valueW_singletonCompact_sub_sSup_pos`,
  `valueVReal_singletonCompact_sub_sSup_pos_of_safeRobustDOA`,
  `valueW_singletonCompact_sub_sSup_pos_of_safeRobustDOA`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Pointwise Topology ENNReal NNReal

namespace Papers.arxiv_2603_03082

/-! ### Zubov Stage-Cost Transforms $\xi$ and $\beta$ -/

section StageCostTransforms

/-- Kruzhkov-transformed stage cost $\xi(X) = 1 - \exp(-\Psi(X))$ valued in $[0, 1]$, with
$\exp(-\infty) = 0$. -/
def zubovXi {E : Type*} [TopologicalSpace E] (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) : ℝ :=
  if stageCostPsi γ α X = ⊤ then 1 else 1 - Real.exp (-(stageCostPsi γ α X).toReal)

theorem zubovXi_def {E : Type*} [TopologicalSpace E] (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    zubovXi γ α X =
      if stageCostPsi γ α X = ⊤ then 1 else 1 - Real.exp (-(stageCostPsi γ α X).toReal) := by
  exact rfl

/-- When `stageCostPsi γ α X = ⊤`, `zubovXi γ α X = 1`. -/
theorem zubovXi_of_eq_top {E : Type*} [TopologicalSpace E] {γ : E → ENNReal} {α : E → ℝ}
    {X : TopologicalSpace.NonemptyCompacts E} (h : stageCostPsi γ α X = ⊤) :
    zubovXi γ α X = 1 := by
  simp [zubovXi_def, h]

/-- When `stageCostPsi γ α X < ⊤`, `zubovXi γ α X = 1 - Real.exp (-(stageCostPsi γ α X).toReal)`.
-/
theorem zubovXi_of_lt_top {E : Type*} [TopologicalSpace E] {γ : E → ENNReal} {α : E → ℝ}
    {X : TopologicalSpace.NonemptyCompacts E} (h : stageCostPsi γ α X < ⊤) :
    zubovXi γ α X = 1 - Real.exp (-(stageCostPsi γ α X).toReal) := by
  simp [zubovXi_def, h.ne]

/-- For `X ∈ compactSubsets Xcal`, `zubovXi γ α X = 1 - Real.exp (-stageCostPsiReal γ α X)`. -/
theorem zubovXi_of_mem_compactSubsets {E : Type*} [PseudoMetricSpace E] {Xcal A : Set E} {p : ℝ}
    {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha A p α) {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets Xcal) :
    zubovXi γ α X = 1 - Real.exp (-stageCostPsiReal γ α X) := by
  rw [zubovXi_of_lt_top (stageCostPsi_lt_top_of_mem_compactSubsets hγ α hX),
    toReal_stageCostPsi_of_mem_compactSubsets hγ hα hX]

/-- When `stageCostPsi γ α X < ⊤`, `1 - zubovXi γ α X = Real.exp (-(stageCostPsi γ α X).toReal)`.
-/
theorem one_sub_zubovXi_of_lt_top {E : Type*} [TopologicalSpace E] {γ : E → ENNReal} {α : E → ℝ}
    {X : TopologicalSpace.NonemptyCompacts E} (h : stageCostPsi γ α X < ⊤) :
    1 - zubovXi γ α X = Real.exp (-(stageCostPsi γ α X).toReal) := by
  rw [zubovXi_of_lt_top h]
  ring

/-- For `X ∈ compactSubsets Xcal`, `1 - zubovXi γ α X = Real.exp (-stageCostPsiReal γ α X)`. -/
theorem one_sub_zubovXi_of_mem_compactSubsets {E : Type*} [PseudoMetricSpace E] {Xcal A : Set E}
    {p : ℝ} {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha A p α) {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets Xcal) :
    1 - zubovXi γ α X = Real.exp (-stageCostPsiReal γ α X) := by
  rw [zubovXi_of_mem_compactSubsets hγ hα hX]
  ring

/-- Nonnegativity `0 ≤ zubovXi γ α X` for every nonempty compact set `X`. -/
theorem zubovXi_nonneg {E : Type*} [TopologicalSpace E] (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    0 ≤ zubovXi γ α X := by
  rw [zubovXi_def]
  split_ifs
  · exact zero_le_one
  · have hexp : Real.exp (-(stageCostPsi γ α X).toReal) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
    linarith

/-- Upper bound `zubovXi γ α X ≤ 1` for every nonempty compact set `X`. -/
theorem zubovXi_le_one {E : Type*} [TopologicalSpace E] (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    zubovXi γ α X ≤ 1 := by
  rw [zubovXi_def]
  split_ifs
  · exact le_rfl
  · linarith [Real.exp_pos (-(stageCostPsi γ α X).toReal)]

/-- `zubovXi γ α X < 1` holds if and only if `stageCostPsi γ α X < ⊤`. -/
theorem zubovXi_lt_one_iff_stageCostPsi_lt_top {E : Type*} [TopologicalSpace E]
    {γ : E → ENNReal} {α : E → ℝ} {X : TopologicalSpace.NonemptyCompacts E} :
    zubovXi γ α X < 1 ↔ stageCostPsi γ α X < ⊤ := by
  rw [zubovXi_def, lt_top_iff_ne_top]
  split_ifs with h
  · simp [h]
  · simp [h, Real.exp_pos (-(stageCostPsi γ α X).toReal)]

/-- `zubovXi γ α X = 1` holds if and only if `stageCostPsi γ α X = ⊤`. -/
theorem zubovXi_eq_one_iff_stageCostPsi_eq_top {E : Type*} [TopologicalSpace E]
    {γ : E → ENNReal} {α : E → ℝ} {X : TopologicalSpace.NonemptyCompacts E} :
    zubovXi γ α X = 1 ↔ stageCostPsi γ α X = ⊤ := by
  constructor
  · intro h1
    by_contra hne
    exact (zubovXi_lt_one_iff_stageCostPsi_lt_top.mpr (lt_top_iff_ne_top.mpr hne)).ne h1
  · exact zubovXi_of_eq_top

/-- Positive definiteness of `zubovXi`: `zubovXi γ α X = 0` holds if and only if
`(X : Set E) ⊆ (A : Set E)`. -/
theorem zubovXi_eq_zero_iff_subset {E : Type*} [MetricSpace E] {Xcal : Set E}
    {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ} {γ : E → ENNReal} {α : E → ℝ}
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) (hp : 0 < p)
    {X : TopologicalSpace.NonemptyCompacts E} :
    zubovXi γ α X = 0 ↔ (X : Set E) ⊆ (A : Set E) := by
  rw [← stageCostPsi_eq_zero_iff_subset hγ hα hp]
  constructor
  · intro h0
    have hlt : stageCostPsi γ α X < ⊤ :=
      zubovXi_lt_one_iff_stageCostPsi_lt_top.mp (h0 ▸ zero_lt_one)
    rw [zubovXi_of_lt_top hlt, sub_eq_zero, eq_comm, Real.exp_eq_one_iff, neg_eq_zero] at h0
    rw [← ENNReal.ofReal_toReal hlt.ne, h0, ENNReal.ofReal_zero]
  · intro h0
    have hlt : stageCostPsi γ α X < ⊤ := h0 ▸ ENNReal.zero_lt_top
    rw [zubovXi_of_lt_top hlt, h0]
    simp

/-- Strict positivity characterization of `zubovXi`: `0 < zubovXi γ α X` holds if and only if
`¬ ((X : Set E) ⊆ (A : Set E))`. -/
theorem zubovXi_pos_iff_not_subset {E : Type*} [MetricSpace E] {Xcal : Set E}
    {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ} {γ : E → ENNReal} {α : E → ℝ}
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) (hp : 0 < p)
    {X : TopologicalSpace.NonemptyCompacts E} :
    0 < zubovXi γ α X ↔ ¬ ((X : Set E) ⊆ (A : Set E)) := by
  rw [← zubovXi_eq_zero_iff_subset hγ hα hp]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (zubovXi_nonneg γ α X) (Ne.symm h)⟩

/-- Continuity of `zubovXi γ α` on `compactSubsets Xcal` with respect to the Hausdorff metric. -/
theorem continuousOn_zubovXi {E : Type*} [MetricSpace E] {Xcal A : Set E} {p : ℝ}
    {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha A p α) :
    ContinuousOn (zubovXi γ α) (compactSubsets Xcal) := by
  have hcont : ContinuousOn (fun X ↦ 1 - Real.exp (-stageCostPsiReal γ α X))
      (compactSubsets Xcal) :=
    continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
      (continuousOn_stageCostPsiReal hγ hα).neg)
  exact hcont.congr fun X hX ↦ zubovXi_of_mem_compactSubsets hγ hα hX

/-- Safe-set Zubov stage-cost factor $\beta(X) = \exp(\Psi_{\mathbb{R}}(X)) - 1$. -/
def zubovBeta {E : Type*} [TopologicalSpace E] (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) : ℝ :=
  Real.exp (stageCostPsiReal γ α X) - 1

theorem zubovBeta_def {E : Type*} [TopologicalSpace E] (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    zubovBeta γ α X = Real.exp (stageCostPsiReal γ α X) - 1 := by
  exact rfl

/-- Algebraic identity `1 + zubovBeta γ α X = Real.exp (stageCostPsiReal γ α X)`. -/
theorem one_add_zubovBeta {E : Type*} [TopologicalSpace E] (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    1 + zubovBeta γ α X = Real.exp (stageCostPsiReal γ α X) := by
  rw [zubovBeta_def]
  ring

/-- Nonnegativity `0 ≤ zubovBeta γ α X` for `X ∈ compactSubsets Xcal`. -/
theorem zubovBeta_nonneg {E : Type*} [PseudoMetricSpace E] {Xcal A : Set E} {p : ℝ}
    {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha A p α) {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets Xcal) :
    0 ≤ zubovBeta γ α X := by
  rw [zubovBeta_def, sub_nonneg]
  exact Real.one_le_exp (stageCostPsiReal_nonneg hγ hα hX)

/-- On `compactSubsets Xcal`, `zubovBeta γ α X = 0` holds if and only if
`(X : Set E) ⊆ (A : Set E)`. -/
theorem zubovBeta_eq_zero_iff_subset {E : Type*} [MetricSpace E] {Xcal : Set E}
    {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ} {γ : E → ENNReal} {α : E → ℝ}
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) (hp : 0 < p)
    {X : TopologicalSpace.NonemptyCompacts E} (hX : X ∈ compactSubsets Xcal) :
    zubovBeta γ α X = 0 ↔ (X : Set E) ⊆ (A : Set E) := by
  rw [zubovBeta_def, sub_eq_zero, Real.exp_eq_one_iff,
    ← stageCostPsi_eq_zero_iff_subset hγ hα hp,
    stageCostPsi_eq_ofReal_of_mem_compactSubsets hγ α hX, ENNReal.ofReal_eq_zero]
  exact ⟨fun h0 ↦ h0.le, fun hle ↦ le_antisymm hle (stageCostPsiReal_nonneg hγ hα hX)⟩

/-- On `compactSubsets Xcal`, `0 < zubovBeta γ α X` holds if and only if
`¬ ((X : Set E) ⊆ (A : Set E))`. -/
theorem zubovBeta_pos_iff_not_subset {E : Type*} [MetricSpace E] {Xcal : Set E}
    {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ} {γ : E → ENNReal} {α : E → ℝ}
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α) (hp : 0 < p)
    {X : TopologicalSpace.NonemptyCompacts E} (hX : X ∈ compactSubsets Xcal) :
    0 < zubovBeta γ α X ↔ ¬ ((X : Set E) ⊆ (A : Set E)) := by
  rw [← zubovBeta_eq_zero_iff_subset hγ hα hp hX]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (zubovBeta_nonneg hγ hα hX) (Ne.symm h)⟩

/-- Continuity of `zubovBeta γ α` on `compactSubsets Xcal` with respect to the Hausdorff metric.
-/
theorem continuousOn_zubovBeta {E : Type*} [MetricSpace E] {Xcal A : Set E} {p : ℝ}
    {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha A p α) :
    ContinuousOn (zubovBeta γ α) (compactSubsets Xcal) := by
  rw [show zubovBeta γ α = fun X ↦ Real.exp (stageCostPsiReal γ α X) - 1 by
    ext X; exact zubovBeta_def γ α X]
  exact (Real.continuous_exp.comp_continuousOn (continuousOn_stageCostPsiReal hγ hα)).sub
    continuousOn_const

end StageCostTransforms

/-! ### Bellman and Zubov Equations for $\mathcal{V}$ and $\mathcal{W}$ -/

section BellmanAndZubovEquations

/-- Dynamic programming (Bellman-type) equation for `valueV` over all `NonemptyCompacts E`,
valid unconditionally even when `valueV f hf W γ α X = ⊤`:
$\mathcal{V}(X) = \Psi(X) + \mathcal{V}(F(X))$. -/
theorem valueV_eq_stageCostPsi_add_valueV_setMap {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] (f : E × F → E) (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    (X : TopologicalSpace.NonemptyCompacts E) :
    valueV f hf W γ α X = stageCostPsi γ α X + valueV f hf W γ α (setMap f hf W X) := by
  rw [valueV_def, tsum_eq_zero_add' CompleteLattice.summable, reachableSet_zero, valueV_def]
  congr 1
  exact tsum_congr fun k ↦ by rw [reachableSet_succ']

/-- Real-valued Bellman-type equation for `valueVReal` on
`compactSubsets (safeRobustDOUA f W Xcal A)`. -/
theorem valueVReal_eq_stageCostPsiReal_add_valueVReal_setMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F] {f : E × F → E}
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) {Xcal : Set E}
    (hXopen : IsOpen Xcal) {A : TopologicalSpace.NonemptyCompacts E}
    (hAX : A ∈ compactSubsets Xcal) {p : ℝ}
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha (A : Set E) p α) {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) :
    valueVReal f hf W γ α X =
      stageCostPsiReal γ α X + valueVReal f hf W γ α (setMap f hf W X) := by
  have hX_safe : X ∈ compactSubsets Xcal :=
    compactSubsets_mono (safeRobustDOUA_subset_safeSet W.nonempty) hX
  have hFX : setMap f hf W X ∈
      compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :=
    setMap_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hX
  have hPsi_lt : stageCostPsi γ α X < ⊤ :=
    stageCostPsi_lt_top_of_mem_compactSubsets hγ α hX_safe
  have hVFX_lt : valueV f hf W γ α (setMap f hf W X) < ⊤ :=
    valueV_lt_top_of_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hγ hα hFX
  rw [valueVReal_def, valueV_eq_stageCostPsi_add_valueV_setMap,
    ENNReal.toReal_add hPsi_lt.ne hVFX_lt.ne,
    toReal_stageCostPsi_of_mem_compactSubsets hγ hα hX_safe, ← valueVReal_def]

/-- Real-valued Bellman-type equation for `valueVReal` on
`compactSubsets (safeRobustDOA f W Xcal A)` when `A` is a robust invariant set. -/
theorem valueVReal_eq_stageCostPsiReal_add_valueVReal_setMap_of_safeRobustDOA {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F] {f : E × F → E}
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) {Xcal : Set E}
    (hXopen : IsOpen Xcal) {A : TopologicalSpace.NonemptyCompacts E}
    (hA : IsRobustInvariantSet f (W : Set F) Xcal A) {p : ℝ}
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha (A : Set E) p α) {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOA f (W : Set F) Xcal (A : Set E))) :
    valueVReal f hf W γ α X =
      stageCostPsiReal γ α X + valueVReal f hf W γ α (setMap f hf W X) := by
  rw [safeRobustDOA_eq_safeRobustDOUA hf W hXopen hA hstab] at hX
  exact valueVReal_eq_stageCostPsiReal_add_valueVReal_setMap
    hf W hXopen hA.mem_compactSubsets hstab hγ hα hX

/-- Multiplicative complement identity for `valueW` over all `NonemptyCompacts E`:
$1 - \mathcal{W}(X) = (1 - \xi(X))(1 - \mathcal{W}(F(X)))$. -/
theorem one_sub_valueW_eq {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (X : TopologicalSpace.NonemptyCompacts E) :
    1 - valueW f hf W γ α X =
      (1 - zubovXi γ α X) * (1 - valueW f hf W γ α (setMap f hf W X)) := by
  have hbell := valueV_eq_stageCostPsi_add_valueV_setMap f hf W γ α X
  by_cases hPsi : stageCostPsi γ α X = ⊤
  · have hVX : valueV f hf W γ α X = ⊤ := by
      rw [hbell, hPsi, top_add]
    rw [valueW_of_eq_top hVX, zubovXi_of_eq_top hPsi]
    ring
  · have hPsi_lt : stageCostPsi γ α X < ⊤ := lt_top_iff_ne_top.mpr hPsi
    by_cases hVFX : valueV f hf W γ α (setMap f hf W X) = ⊤
    · have hVX : valueV f hf W γ α X = ⊤ := by
        rw [hbell, hVFX, add_top]
      rw [valueW_of_eq_top hVX, valueW_of_eq_top hVFX]
      ring
    · have hVFX_lt : valueV f hf W γ α (setMap f hf W X) < ⊤ := lt_top_iff_ne_top.mpr hVFX
      have hVX_lt : valueV f hf W γ α X < ⊤ := by
        rw [hbell]
        exact ENNReal.add_lt_top.mpr ⟨hPsi_lt, hVFX_lt⟩
      have hreal : valueVReal f hf W γ α X =
          (stageCostPsi γ α X).toReal + valueVReal f hf W γ α (setMap f hf W X) := by
        rw [valueVReal_def, hbell, ENNReal.toReal_add hPsi_lt.ne hVFX_lt.ne, ← valueVReal_def]
      rw [one_sub_valueW_of_lt_top hVX_lt, one_sub_zubovXi_of_lt_top hPsi_lt,
        one_sub_valueW_of_lt_top hVFX_lt, hreal, neg_add, Real.exp_add]

/-- First Zubov-type Bellman equation for `valueW` over all `NonemptyCompacts E`:
$\mathcal{W}(X) - \mathcal{W}(F(X)) = \xi(X)(1 - \mathcal{W}(F(X)))$. -/
theorem valueW_sub_valueW_setMap {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (X : TopologicalSpace.NonemptyCompacts E) :
    valueW f hf W γ α X - valueW f hf W γ α (setMap f hf W X) =
      zubovXi γ α X * (1 - valueW f hf W γ α (setMap f hf W X)) := by
  have h := one_sub_valueW_eq f hf W γ α X
  linarith

/-- Second Zubov-type equation inside the safe set: if `D ⊆ Xcal` and `w` satisfies the first
Zubov equation on `compactSubsets D`, then for every `X ∈ compactSubsets D`,
$1 - w(F(X)) = \exp(\Psi_{\mathbb{R}}(X))(1 - w(X))$ and
$w(X) - w(F(X)) = \beta(X)(1 - w(X))$. -/
theorem zubovEqn2_of_zubovEqn1_on_compactSubsets {E F : Type*} [PseudoMetricSpace E]
    [TopologicalSpace F] {f : E × F → E} (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) {Xcal A D : Set E} {p : ℝ}
    {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha A p α) (hD : D ⊆ Xcal)
    {w : TopologicalSpace.NonemptyCompacts E → ℝ}
    (hw : ∀ X ∈ compactSubsets D,
      w X - w (setMap f hf W X) = zubovXi γ α X * (1 - w (setMap f hf W X)))
    {X : TopologicalSpace.NonemptyCompacts E} (hX : X ∈ compactSubsets D) :
    1 - w (setMap f hf W X) = Real.exp (stageCostPsiReal γ α X) * (1 - w X) ∧
      w X - w (setMap f hf W X) = zubovBeta γ α X * (1 - w X) := by
  have hX_safe : X ∈ compactSubsets Xcal := compactSubsets_mono hD hX
  have hstep : 1 - w X = (1 - zubovXi γ α X) * (1 - w (setMap f hf W X)) := by
    linarith [hw X hX]
  rw [one_sub_zubovXi_of_mem_compactSubsets hγ hα hX_safe] at hstep
  have hexp : 1 - w (setMap f hf W X) = Real.exp (stageCostPsiReal γ α X) * (1 - w X) := by
    calc
      1 - w (setMap f hf W X)
        = (Real.exp (stageCostPsiReal γ α X) * Real.exp (-stageCostPsiReal γ α X)) *
            (1 - w (setMap f hf W X)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (stageCostPsiReal γ α X) *
            (Real.exp (-stageCostPsiReal γ α X) * (1 - w (setMap f hf W X))) := by ring
      _ = Real.exp (stageCostPsiReal γ α X) * (1 - w X) := by rw [← hstep]
  refine ⟨hexp, ?_⟩
  rw [zubovBeta_def]
  linarith

/-- Inside `compactSubsets Xcal`, `1 - valueW f hf W γ α (setMap f hf W X)` equals
`Real.exp (stageCostPsiReal γ α X) * (1 - valueW f hf W γ α X)`. -/
theorem one_sub_valueW_setMap_eq_exp_mul {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F]
    {f : E × F → E} (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    {Xcal A : Set E} {p : ℝ} {γ : E → ENNReal} {α : E → ℝ}
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha A p α)
    {X : TopologicalSpace.NonemptyCompacts E} (hX : X ∈ compactSubsets Xcal) :
    1 - valueW f hf W γ α (setMap f hf W X) =
      Real.exp (stageCostPsiReal γ α X) * (1 - valueW f hf W γ α X) :=
  (zubovEqn2_of_zubovEqn1_on_compactSubsets hf W hγ hα Subset.rfl
    (fun Y _ ↦ valueW_sub_valueW_setMap f hf W γ α Y) hX).1

/-- Second Zubov-type equation for `valueW` inside `compactSubsets Xcal`:
$\mathcal{W}(X) - \mathcal{W}(F(X)) = \beta(X)(1 - \mathcal{W}(X))$. -/
theorem valueW_sub_valueW_setMap_eq_zubovBeta {E F : Type*} [PseudoMetricSpace E]
    [TopologicalSpace F] {f : E × F → E} (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) {Xcal A : Set E} {p : ℝ}
    {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha A p α) {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets Xcal) :
    valueW f hf W γ α X - valueW f hf W γ α (setMap f hf W X) =
      zubovBeta γ α X * (1 - valueW f hf W γ α X) :=
  (zubovEqn2_of_zubovEqn1_on_compactSubsets hf W hγ hα Subset.rfl
    (fun Y _ ↦ valueW_sub_valueW_setMap f hf W γ α Y) hX).2

end BellmanAndZubovEquations

/-! ### Boundedness $w < 1$ and Bellman Uniqueness on Safe Robust DOUA Compacts -/

section BoundednessAndLyapunovUniqueness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  {f : E × F → E} {Xcal : Set E} {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ}
  {γ : E → ENNReal} {α : E → ℝ}

/-- Strict upper bound $w(X) < 1$ on `compactSubsets (safeRobustDOUA f W Xcal A)` for any
solution `w` to the first Zubov equation on `compactSubsets (safeRobustDOUA f W Xcal A)` whose
evaluations along reachable sets vanish whenever those reachable sets converge to `A` on
`compactSubsets (safeRobustDOUA f W Xcal A)`. -/
theorem lt_one_of_zubovEqn1_on_safeRobustDOUA_of_mem (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {w : TopologicalSpace.NonemptyCompacts E → ℝ}
    (hw_eq : ∀ X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)),
      w X - w (setMap f hf W X) = zubovXi γ α X * (1 - w (setMap f hf W X)))
    (hw_lim : ∀ X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)),
      Filter.Tendsto
        (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSet f hf W X k : Set E) (A : Set E))
        Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun k : ℕ ↦ w (reachableSet f hf W X k)) Filter.atTop (𝓝 0)) :
    ∀ X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)), w X < 1 := by
  intro X hX
  by_contra! hge
  have hsub_safe : safeRobustDOUA f (W : Set F) Xcal (A : Set E) ⊆ Xcal :=
    safeRobustDOUA_subset_safeSet W.nonempty
  have hge_all : ∀ k : ℕ, 1 ≤ w (reachableSet f hf W X k) := by
    intro k
    induction k with
    | zero => simpa only [reachableSet_zero] using hge
    | succ k ih =>
      have hRk_doua : reachableSet f hf W X k ∈
          compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :=
        reachableSet_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hX k
      have hRk_safe : reachableSet f hf W X k ∈ compactSubsets Xcal :=
        compactSubsets_mono hsub_safe hRk_doua
      have heq2 := (zubovEqn2_of_zubovEqn1_on_compactSubsets
        hf W hγ hα hsub_safe hw_eq hRk_doua).2
      have hβ : 0 ≤ zubovBeta γ α (reachableSet f hf W X k) :=
        zubovBeta_nonneg hγ hα hRk_safe
      have hnonpos : zubovBeta γ α (reachableSet f hf W X k) *
          (1 - w (reachableSet f hf W X k)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hβ (sub_nonpos.mpr ih)
      rw [reachableSet_succ]
      linarith
  have htend_d := (reachableSet_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA
    hf W hXopen hAX hstab hX).2
  have htend_w := hw_lim X hX htend_d
  obtain ⟨k, hk⟩ := (htend_w.eventually (gt_mem_nhds zero_lt_one)).exists
  exact (hge_all k).not_gt hk

/-- Strict upper bound $w(X) < 1$ on `compactSubsets (safeRobustDOUA f W Xcal A)` for any
function `w` satisfying the first Zubov equation over
`compactSubsets (safeRobustDOUA f W Xcal A)` and the attraction-limit condition. -/
theorem lt_one_of_zubovEqn1_on_safeRobustDOUA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {w : TopologicalSpace.NonemptyCompacts E → ℝ}
    (hw_eq : ∀ X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)),
      w X - w (setMap f hf W X) = zubovXi γ α X * (1 - w (setMap f hf W X)))
    (hw_lim : ∀ X : TopologicalSpace.NonemptyCompacts E,
      Filter.Tendsto
        (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSet f hf W X k : Set E) (A : Set E))
        Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun k : ℕ ↦ w (reachableSet f hf W X k)) Filter.atTop (𝓝 0)) :
    ∀ X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)), w X < 1 :=
  lt_one_of_zubovEqn1_on_safeRobustDOUA_of_mem hf W hXopen hAX hstab hγ hα hw_eq
    fun X _ ↦ hw_lim X

/-- Subtype form of the strict upper bound $w(X) < 1$ for a function
`w : ↥(compactSubsets (safeRobustDOUA f W Xcal A)) → ℝ` satisfying the first Zubov equation and
the attraction-limit condition. -/
theorem lt_one_of_zubovEqn1_subtype_safeRobustDOUA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    (w : ↥(compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) → ℝ)
    (hw_eq : ∀ X : ↥(compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))),
      w X - w ⟨setMap f hf W X.1,
          setMap_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab X.2⟩ =
        zubovXi γ α X.1 * (1 - w ⟨setMap f hf W X.1,
          setMap_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab X.2⟩))
    (hw_lim : ∀ X : ↥(compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))),
      Filter.Tendsto
        (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSet f hf W X.1 k : Set E) (A : Set E))
        Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun k : ℕ ↦ w ⟨reachableSet f hf W X.1 k,
          reachableSet_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab X.2 k⟩)
          Filter.atTop (𝓝 0)) :
    ∀ X : ↥(compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))), w X < 1 := by
  classical
  let D : Set (TopologicalSpace.NonemptyCompacts E) :=
    compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))
  let wExt : TopologicalSpace.NonemptyCompacts E → ℝ :=
    fun Y ↦ if hY : Y ∈ D then w ⟨Y, hY⟩ else 0
  have hwExt : ∀ (Y : TopologicalSpace.NonemptyCompacts E) (hY : Y ∈ D),
      wExt Y = w ⟨Y, hY⟩ := by
    intro Y hY
    dsimp only [wExt]
    split_ifs
    rfl
  have hlt := lt_one_of_zubovEqn1_on_safeRobustDOUA_of_mem
    hf W hXopen hAX hstab hγ hα (w := wExt)
    (fun Y hY ↦ by
      have hFY : setMap f hf W Y ∈ D :=
        setMap_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hY
      rw [hwExt Y hY, hwExt (setMap f hf W Y) hFY]
      exact hw_eq ⟨Y, hY⟩)
    (fun Y hY htend ↦ by
      refine (hw_lim ⟨Y, hY⟩ htend).congr fun k ↦ ?_
      have hRk : reachableSet f hf W Y k ∈ D :=
        reachableSet_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hY k
      exact (hwExt (reachableSet f hf W Y k) hRk).symm)
  intro X
  rw [← hwExt X.1 X.2]
  exact hlt X.1 X.2

/-- Finite-horizon telescoping identity for any real-valued solution `v` to the Bellman equation
on `compactSubsets (safeRobustDOUA f W Xcal A)`:
$v(X) - v(\mathcal{R}(X, k)) = \sum_{j=0}^{k-1} \Psi_{\mathbb{R}}(\mathcal{R}(X, j))$. -/
theorem sub_reachableSet_eq_sum_stageCostPsiReal_of_lyapunovEqn (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    {v : TopologicalSpace.NonemptyCompacts E → ℝ}
    (hv_eq : ∀ X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)),
      v X = stageCostPsiReal γ α X + v (setMap f hf W X))
    {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) (k : ℕ) :
    v X - v (reachableSet f hf W X k) =
      ∑ j ∈ Finset.range k, stageCostPsiReal γ α (reachableSet f hf W X j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hRk : reachableSet f hf W X k ∈
        compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :=
      reachableSet_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hX k
    have hstep := hv_eq (reachableSet f hf W X k) hRk
    rw [Finset.sum_range_succ, ← ih, reachableSet_succ]
    linarith

/-- Uniqueness of solutions to the Bellman equation on
`compactSubsets (safeRobustDOUA f W Xcal A)` assuming the attraction-limit condition on
`compactSubsets (safeRobustDOUA f W Xcal A)`. -/
theorem eq_valueVReal_of_lyapunovEqn_on_safeRobustDOUA_of_mem (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {v : TopologicalSpace.NonemptyCompacts E → ℝ}
    (hv_eq : ∀ X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)),
      v X = stageCostPsiReal γ α X + v (setMap f hf W X))
    (hv_lim : ∀ X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)),
      Filter.Tendsto
        (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSet f hf W X k : Set E) (A : Set E))
        Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun k : ℕ ↦ v (reachableSet f hf W X k)) Filter.atTop (𝓝 0)) :
    ∀ X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)),
      v X = valueVReal f hf W γ α X := by
  intro X hX
  have htend_d := (reachableSet_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA
    hf W hXopen hAX hstab hX).2
  have htend_v : Filter.Tendsto (fun k : ℕ ↦ v X - v (reachableSet f hf W X k))
      Filter.atTop (𝓝 (v X)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (hv_lim X hX htend_d)
  have hsum : Summable (fun j : ℕ ↦ stageCostPsiReal γ α (reachableSet f hf W X j)) :=
    summable_stageCostPsiReal_of_mem_compactSubsets_safeRobustDOUA
      hf W hXopen hAX hstab hγ hα hX
  have htend_sum : Filter.Tendsto
      (fun k : ℕ ↦ ∑ j ∈ Finset.range k, stageCostPsiReal γ α (reachableSet f hf W X j))
      Filter.atTop (𝓝 (valueVReal f hf W γ α X)) := by
    rw [valueVReal_eq_tsum_stageCostPsiReal hf W hXopen hAX hstab hγ hα hX]
    exact hsum.hasSum.tendsto_sum_nat
  have htend_lhs : Filter.Tendsto
      (fun k : ℕ ↦ ∑ j ∈ Finset.range k, stageCostPsiReal γ α (reachableSet f hf W X j))
      Filter.atTop (𝓝 (v X)) :=
    htend_v.congr fun k ↦
      sub_reachableSet_eq_sum_stageCostPsiReal_of_lyapunovEqn
        hf W hXopen hAX hstab hv_eq hX k
  exact tendsto_nhds_unique htend_lhs htend_sum

/-- Uniqueness of solutions to the Bellman equation on
`compactSubsets (safeRobustDOUA f W Xcal A)`: any `v` satisfying
$v(X) = \Psi_{\mathbb{R}}(X) + v(F(X))$ on `compactSubsets (safeRobustDOUA f W Xcal A)` and the
attraction-limit condition satisfies $v(X) = \mathcal{V}_{\mathbb{R}}(X)$ for all
`X ∈ compactSubsets (safeRobustDOUA f W Xcal A)`. -/
theorem eq_valueVReal_of_lyapunovEqn_on_safeRobustDOUA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {v : TopologicalSpace.NonemptyCompacts E → ℝ}
    (hv_eq : ∀ X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)),
      v X = stageCostPsiReal γ α X + v (setMap f hf W X))
    (hv_lim : ∀ X : TopologicalSpace.NonemptyCompacts E,
      Filter.Tendsto
        (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSet f hf W X k : Set E) (A : Set E))
        Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun k : ℕ ↦ v (reachableSet f hf W X k)) Filter.atTop (𝓝 0)) :
    ∀ X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)),
      v X = valueVReal f hf W γ α X :=
  eq_valueVReal_of_lyapunovEqn_on_safeRobustDOUA_of_mem hf W hXopen hAX hstab hγ hα hv_eq
    fun X _ ↦ hv_lim X

/-- Subtype form of Bellman uniqueness for
`v : ↥(compactSubsets (safeRobustDOUA f W Xcal A)) → ℝ`. -/
theorem eq_valueVReal_of_lyapunovEqn_subtype_safeRobustDOUA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    (v : ↥(compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) → ℝ)
    (hv_eq : ∀ X : ↥(compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))),
      v X = stageCostPsiReal γ α X.1 +
        v ⟨setMap f hf W X.1,
          setMap_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab X.2⟩)
    (hv_lim : ∀ X : ↥(compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))),
      Filter.Tendsto
        (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSet f hf W X.1 k : Set E) (A : Set E))
        Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun k : ℕ ↦ v ⟨reachableSet f hf W X.1 k,
          reachableSet_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab X.2 k⟩)
          Filter.atTop (𝓝 0)) :
    ∀ X : ↥(compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))),
      v X = valueVReal f hf W γ α X.1 := by
  classical
  let D : Set (TopologicalSpace.NonemptyCompacts E) :=
    compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))
  let vExt : TopologicalSpace.NonemptyCompacts E → ℝ :=
    fun Y ↦ if hY : Y ∈ D then v ⟨Y, hY⟩ else 0
  have hvExt : ∀ (Y : TopologicalSpace.NonemptyCompacts E) (hY : Y ∈ D),
      vExt Y = v ⟨Y, hY⟩ := by
    intro Y hY
    dsimp only [vExt]
    split_ifs
    rfl
  have heq := eq_valueVReal_of_lyapunovEqn_on_safeRobustDOUA_of_mem
    hf W hXopen hAX hstab hγ hα (v := vExt)
    (fun Y hY ↦ by
      have hFY : setMap f hf W Y ∈ D :=
        setMap_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hY
      rw [hvExt Y hY, hvExt (setMap f hf W Y) hFY]
      exact hv_eq ⟨Y, hY⟩)
    (fun Y hY htend ↦ by
      refine (hv_lim ⟨Y, hY⟩ htend).congr fun k ↦ ?_
      have hRk : reachableSet f hf W Y k ∈ D :=
        reachableSet_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hY k
      exact (hvExt (reachableSet f hf W Y k) hRk).symm)
  intro X
  rw [← hvExt X.1 X.2]
  exact heq X.1 X.2

/-- Uniqueness of solutions to the Bellman equation on
`compactSubsets (safeRobustDOA f W Xcal A)` when `A` is a robust invariant set. -/
theorem eq_valueVReal_of_lyapunovEqn_on_safeRobustDOA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hA : IsRobustInvariantSet f (W : Set F) Xcal A)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {v : TopologicalSpace.NonemptyCompacts E → ℝ}
    (hv_eq : ∀ X ∈ compactSubsets (safeRobustDOA f (W : Set F) Xcal (A : Set E)),
      v X = stageCostPsiReal γ α X + v (setMap f hf W X))
    (hv_lim : ∀ X : TopologicalSpace.NonemptyCompacts E,
      Filter.Tendsto
        (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSet f hf W X k : Set E) (A : Set E))
        Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun k : ℕ ↦ v (reachableSet f hf W X k)) Filter.atTop (𝓝 0)) :
    ∀ X ∈ compactSubsets (safeRobustDOA f (W : Set F) Xcal (A : Set E)),
      v X = valueVReal f hf W γ α X := by
  have heq_doa := safeRobustDOA_eq_safeRobustDOUA hf W hXopen hA hstab
  rw [heq_doa] at hv_eq ⊢
  exact eq_valueVReal_of_lyapunovEqn_on_safeRobustDOUA
    hf W hXopen hA.mem_compactSubsets hstab hγ hα hv_eq hv_lim

end BoundednessAndLyapunovUniqueness

/-! ### Global Uniqueness for Bounded Solutions to the Zubov Equation -/

section GlobalZubovUniqueness

/-- Backward difference identity between any two functions `w₁` and `w₂` satisfying the first
Zubov equation at `X`:
$w_1(X) - w_2(X) = (1 - \xi(X))(w_1(F(X)) - w_2(F(X)))$. -/
theorem zubovEqn1_diff_eq {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E × F → E} (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) {w₁ w₂ : TopologicalSpace.NonemptyCompacts E → ℝ}
    {X : TopologicalSpace.NonemptyCompacts E}
    (h₁ : w₁ X - w₁ (setMap f hf W X) = zubovXi γ α X * (1 - w₁ (setMap f hf W X)))
    (h₂ : w₂ X - w₂ (setMap f hf W X) = zubovXi γ α X * (1 - w₂ (setMap f hf W X))) :
    w₁ X - w₂ X =
      (1 - zubovXi γ α X) * (w₁ (setMap f hf W X) - w₂ (setMap f hf W X)) := by
  linarith

/-- Forward difference identity inside `compactSubsets Xcal` between any two functions `w₁` and
`w₂` satisfying the first Zubov equation at `Y`:
$w_1(F(Y)) - w_2(F(Y)) = (1 + \beta(Y))(w_1(Y) - w_2(Y))$. -/
theorem zubovEqn1_diff_setMap_eq_on_safe {E F : Type*} [PseudoMetricSpace E]
    [TopologicalSpace F] {f : E × F → E} (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) {Xcal A : Set E} {p : ℝ}
    {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha A p α) {w₁ w₂ : TopologicalSpace.NonemptyCompacts E → ℝ}
    {Y : TopologicalSpace.NonemptyCompacts E} (hY : Y ∈ compactSubsets Xcal)
    (h₁ : w₁ Y - w₁ (setMap f hf W Y) = zubovXi γ α Y * (1 - w₁ (setMap f hf W Y)))
    (h₂ : w₂ Y - w₂ (setMap f hf W Y) = zubovXi γ α Y * (1 - w₂ (setMap f hf W Y))) :
    w₁ (setMap f hf W Y) - w₂ (setMap f hf W Y) =
      (1 + zubovBeta γ α Y) * (w₁ Y - w₂ Y) := by
  have hdiff := zubovEqn1_diff_eq hf W γ α h₁ h₂
  rw [one_sub_zubovXi_of_mem_compactSubsets hγ hα hY] at hdiff
  rw [one_add_zubovBeta, hdiff, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    one_mul]

section NormedUniqueness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  {f : E × F → E} {Xcal : Set E} {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ}
  {γ : E → ENNReal} {α : E → ℝ}

omit [NormedSpace ℝ E] [TopologicalSpace F] in
private lemma isRobustInvariantSet_of_mem_compactSubsets_of_lpStable
    {W : Set F} (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f W Xcal (A : Set E) p) :
    IsRobustInvariantSet f W Xcal A := by
  obtain ⟨r, hr_pos, M, _, rate, hrate, hdist⟩ :=
    (isUniformlyLocallyLpStable_def f W Xcal (A : Set E) p).mp hstab
  rw [isRobustInvariantSet_def]
  refine ⟨mem_compactSubsets.mp hAX, fun x hx w hw ↦ ?_⟩
  let π : ℕ → F := fun _ ↦ w
  have hπ : IsAdmissibleDisturbance W π := (isAdmissibleDisturbance_def W π).mpr fun _ ↦ hw
  have hx0 : Metric.infDist x (A : Set E) = 0 := Metric.infDist_zero_of_mem hx
  have hle := hdist x (mem_compactSubsets.mp hAX hx) (hx0 ▸ hr_pos.le) π hπ 1
  simp only [π, trajectory_succ, trajectory_zero, hx0, hrate.rate_zero, mul_zero] at hle
  exact (A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty).mpr
    (le_antisymm hle Metric.infDist_nonneg)

omit [NormedSpace ℝ E] in
private lemma eq_one_of_zubovEqn1_of_not_mem_compactSubsets (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hAX : A ∈ compactSubsets Xcal) (hp : 0 < p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {w : TopologicalSpace.NonemptyCompacts E → ℝ} {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∉ compactSubsets Xcal)
    (hw : w X - w (setMap f hf W X) = zubovXi γ α X * (1 - w (setMap f hf W X))) :
    w X = 1 := by
  have htop : stageCostPsi γ α X = ⊤ :=
    stageCostPsi_eq_top_of_not_mem_compactSubsets hγ hα hp (mem_compactSubsets.mp hAX) hX
  rw [zubovXi_of_eq_top htop] at hw
  linarith

private lemma eq_valueW_on_safeRobustDOUA_of_zubovEqn1 (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {w : TopologicalSpace.NonemptyCompacts E → ℝ}
    (hw_eq : ∀ X : TopologicalSpace.NonemptyCompacts E,
      w X - w (setMap f hf W X) = zubovXi γ α X * (1 - w (setMap f hf W X)))
    (hw_lim : ∀ X : TopologicalSpace.NonemptyCompacts E,
      Filter.Tendsto
        (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSet f hf W X k : Set E) (A : Set E))
        Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun k : ℕ ↦ w (reachableSet f hf W X k)) Filter.atTop (𝓝 0))
    {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) :
    w X = valueW f hf W γ α X := by
  let D : Set (TopologicalSpace.NonemptyCompacts E) :=
    compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))
  have hw_lt : ∀ Y ∈ D, w Y < 1 :=
    lt_one_of_zubovEqn1_on_safeRobustDOUA hf W hXopen hAX hstab hγ hα
      (fun Y _ ↦ hw_eq Y) hw_lim
  let v : TopologicalSpace.NonemptyCompacts E → ℝ := fun Y ↦ -Real.log (1 - w Y)
  have hv_eq : ∀ Y ∈ D, v Y = stageCostPsiReal γ α Y + v (setMap f hf W Y) := by
    intro Y hYD
    have hposY : 0 < 1 - w Y := sub_pos.mpr (hw_lt Y hYD)
    have hexp := (zubovEqn2_of_zubovEqn1_on_compactSubsets hf W hγ hα
      (safeRobustDOUA_subset_safeSet W.nonempty) (fun Z _ ↦ hw_eq Z) hYD).1
    have hlog : Real.log (1 - w (setMap f hf W Y)) =
        stageCostPsiReal γ α Y + Real.log (1 - w Y) := by
      rw [hexp, Real.log_mul (Real.exp_pos _).ne' hposY.ne', Real.log_exp]
    dsimp only [v]
    linarith
  have hv_lim : ∀ Y : TopologicalSpace.NonemptyCompacts E,
      Filter.Tendsto
        (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSet f hf W Y k : Set E) (A : Set E))
        Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun k : ℕ ↦ v (reachableSet f hf W Y k)) Filter.atTop (𝓝 0) := by
    intro Y htend
    have hsub : Filter.Tendsto (fun k : ℕ ↦ 1 - w (reachableSet f hf W Y k))
        Filter.atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (hw_lim Y htend)
    have hlog_cont : ContinuousAt (fun u : ℝ ↦ -Real.log u) 1 :=
      (Real.continuousAt_log one_ne_zero).neg
    have hcomp := hlog_cont.tendsto.comp hsub
    rw [Real.log_one, neg_zero] at hcomp
    exact hcomp
  have hvX : v X = valueVReal f hf W γ α X :=
    eq_valueVReal_of_lyapunovEqn_on_safeRobustDOUA
      hf W hXopen hAX hstab hγ hα hv_eq hv_lim X hX
  have hlogX : Real.log (1 - w X) = -valueVReal f hf W γ α X := by
    dsimp only [v] at hvX
    linarith
  have hexpX : 1 - w X = Real.exp (-valueVReal f hf W γ α X) := by
    rw [← hlogX, Real.exp_log (sub_pos.mpr (hw_lt X hX))]
  have hVlt : valueV f hf W γ α X < ⊤ :=
    valueV_lt_top_of_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hγ hα hX
  rw [valueW_of_lt_top hVlt]
  linarith

omit [NormedSpace ℝ E] in
private lemma zubovEqn1_diff_reachableSet_prod_on_safe (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha (A : Set E) p α)
    {w₁ w₂ : TopologicalSpace.NonemptyCompacts E → ℝ}
    (h₁ : ∀ Y : TopologicalSpace.NonemptyCompacts E,
      w₁ Y - w₁ (setMap f hf W Y) = zubovXi γ α Y * (1 - w₁ (setMap f hf W Y)))
    (h₂ : ∀ Y : TopologicalSpace.NonemptyCompacts E,
      w₂ Y - w₂ (setMap f hf W Y) = zubovXi γ α Y * (1 - w₂ (setMap f hf W Y)))
    {X : TopologicalSpace.NonemptyCompacts E}
    (hsafe : ∀ k : ℕ, reachableSet f hf W X k ∈ compactSubsets Xcal) (j : ℕ) :
    w₁ (reachableSet f hf W X j) - w₂ (reachableSet f hf W X j) =
      (∏ k ∈ Finset.range j, (1 + zubovBeta γ α (reachableSet f hf W X k))) *
        (w₁ X - w₂ X) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [reachableSet_succ, zubovEqn1_diff_setMap_eq_on_safe hf W hγ hα (hsafe j)
      (h₁ (reachableSet f hf W X j)) (h₂ (reachableSet f hf W X j)), ih,
      Finset.prod_range_succ]
    ring

/-- Global uniqueness of bounded solutions to the first Zubov equation over all
`NonemptyCompacts E`: if `w` has bounded range, satisfies
$w(X) - w(F(X)) = \xi(X)(1 - w(F(X)))$ for every `X : NonemptyCompacts E`, and satisfies the
attraction-limit condition, then `w = valueW f hf W γ α`. -/
theorem eq_valueW_of_bounded_zubovEqn1 (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {w : TopologicalSpace.NonemptyCompacts E → ℝ}
    (hw_bdd : Bornology.IsBounded (Set.range w))
    (hw_eq : ∀ X : TopologicalSpace.NonemptyCompacts E,
      w X - w (setMap f hf W X) = zubovXi γ α X * (1 - w (setMap f hf W X)))
    (hw_lim : ∀ X : TopologicalSpace.NonemptyCompacts E,
      Filter.Tendsto
        (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSet f hf W X k : Set E) (A : Set E))
        Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun k : ℕ ↦ w (reachableSet f hf W X k)) Filter.atTop (𝓝 0)) :
    w = valueW f hf W γ α := by
  ext X
  let Wfn : TopologicalSpace.NonemptyCompacts E → ℝ := valueW f hf W γ α
  let Δ : TopologicalSpace.NonemptyCompacts E → ℝ := fun Y ↦ w Y - Wfn Y
  suffices hΔ0 : Δ X = 0 by exact sub_eq_zero.mp hΔ0
  have hW_eq : ∀ Y : TopologicalSpace.NonemptyCompacts E,
      Wfn Y - Wfn (setMap f hf W Y) = zubovXi γ α Y * (1 - Wfn (setMap f hf W Y)) :=
    valueW_sub_valueW_setMap f hf W γ α
  have hΔ_back : ∀ (Y : TopologicalSpace.NonemptyCompacts E) (j : ℕ),
      Δ (reachableSet f hf W Y j) = 0 → Δ Y = 0 := by
    intro Y j
    induction j generalizing Y with
    | zero =>
      simpa only [reachableSet_zero] using id
    | succ j ih =>
      rw [reachableSet_succ']
      intro hj
      have hFY0 : Δ (setMap f hf W Y) = 0 := ih (setMap f hf W Y) hj
      have hstep : Δ Y = (1 - zubovXi γ α Y) * Δ (setMap f hf W Y) :=
        zubovEqn1_diff_eq hf W γ α (hw_eq Y) (hW_eq Y)
      rw [hstep, hFY0, mul_zero]
  let D : Set (TopologicalSpace.NonemptyCompacts E) :=
    compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))
  by_cases hexit : ∃ j : ℕ,
      reachableSet f hf W X j ∉ compactSubsets Xcal ∨ reachableSet f hf W X j ∈ D
  · obtain ⟨j, hj | hj⟩ := hexit
    · refine hΔ_back X j ?_
      have hw1 : w (reachableSet f hf W X j) = 1 :=
        eq_one_of_zubovEqn1_of_not_mem_compactSubsets
          hf W hAX hstab.p_pos hγ hα hj (hw_eq _)
      have hW1 : Wfn (reachableSet f hf W X j) = 1 :=
        eq_one_of_zubovEqn1_of_not_mem_compactSubsets
          hf W hAX hstab.p_pos hγ hα hj (hW_eq _)
      simp [Δ, hw1, hW1]
    · refine hΔ_back X j ?_
      have heq := eq_valueW_on_safeRobustDOUA_of_zubovEqn1
        hf W hXopen hAX hstab hγ hα hw_eq hw_lim hj
      exact sub_eq_zero.mpr heq
  · push Not at hexit
    have hsafe : ∀ k : ℕ, reachableSet f hf W X k ∈ compactSubsets Xcal := fun k ↦ (hexit k).1
    have hnotD : ∀ k : ℕ, reachableSet f hf W X k ∉ D := fun k ↦ (hexit k).2
    have hA_ris : IsRobustInvariantSet f (W : Set F) Xcal A :=
      isRobustInvariantSet_of_mem_compactSubsets_of_lpStable hAX hstab
    have hA_doua : A ∈ D :=
      mem_compactSubsets.mpr (subset_safeRobustDOUA_of_isRobustInvariantSet hA_ris)
    obtain ⟨θ, hθ_pos, hθ_sub⟩ :=
      exists_ballEnlarge_subset_open (isOpen_safeRobustDOUA hf W hXopen hAX hstab) hA_doua
    have hd_ge : ∀ k : ℕ,
        θ ≤ Metric.directedHausdorffDist (reachableSet f hf W X k : Set E) (A : Set E) :=
      fun k ↦ by
      by_contra! hlt
      have hsub_ball : (reachableSet f hf W X k : Set E) ⊆ ballEnlarge (A : Set E) θ :=
        (subset_ballEnlarge_iff_directedHausdorffDist_le hθ_pos).mpr hlt.le
      exact hnotD k (mem_compactSubsets.mpr (hsub_ball.trans hθ_sub))
    obtain ⟨c, hc_pos, pBar, hpBar, hlow_safe, _⟩ :=
      exists_stageCostPsi_lower_bound hγ hα hstab.p_pos
    have hpBar_pos : 0 < pBar := hstab.p_pos.trans_le hpBar
    let δ : ℝ := c * θ ^ pBar
    have hδ_pos : 0 < δ := mul_pos hc_pos (Real.rpow_pos_of_pos hθ_pos pBar)
    have hpsi_ge : ∀ k : ℕ, δ ≤ stageCostPsiReal γ α (reachableSet f hf W X k) := fun k ↦ by
      calc
        δ = c * θ ^ pBar := rfl
        _ ≤ c * (Metric.directedHausdorffDist
              (reachableSet f hf W X k : Set E) (A : Set E)) ^ pBar :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hθ_pos.le (hd_ge k) hpBar_pos.le) hc_pos.le
        _ ≤ stageCostPsiReal γ α (reachableSet f hf W X k) := hlow_safe (hsafe k)
    have hexp_bound : ∀ j : ℕ,
        Real.exp ((j : ℝ) * δ) * |Δ X| ≤ |Δ (reachableSet f hf W X j)| := fun j ↦ by
      have hprod_eq := zubovEqn1_diff_reachableSet_prod_on_safe
        hf W hγ hα hw_eq hW_eq hsafe j
      have hprod_nonneg : 0 ≤
          ∏ k ∈ Finset.range j, (1 + zubovBeta γ α (reachableSet f hf W X k)) :=
        Finset.prod_nonneg fun k _ ↦ by
          rw [one_add_zubovBeta]
          exact (Real.exp_pos _).le
      have hprod_ge : Real.exp ((j : ℝ) * δ) ≤
          ∏ k ∈ Finset.range j, (1 + zubovBeta γ α (reachableSet f hf W X k)) := by
        calc
          Real.exp ((j : ℝ) * δ)
            = (Real.exp δ) ^ j := Real.exp_nat_mul δ j
          _ = ∏ _k ∈ Finset.range j, Real.exp δ := by
              rw [Finset.prod_const, Finset.card_range]
          _ ≤ ∏ k ∈ Finset.range j, (1 + zubovBeta γ α (reachableSet f hf W X k)) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos δ).le) fun k _ ↦ ?_
              rw [one_add_zubovBeta]
              exact Real.exp_le_exp.mpr (hpsi_ge k)
      change Real.exp ((j : ℝ) * δ) * |Δ X| ≤
        |w (reachableSet f hf W X j) - Wfn (reachableSet f hf W X j)|
      rw [hprod_eq, abs_mul, abs_of_nonneg hprod_nonneg]
      exact mul_le_mul_of_nonneg_right hprod_ge (abs_nonneg _)
    obtain ⟨B, hB⟩ := hw_bdd.exists_pos_norm_le
    have hΔ_ub : ∀ Z : TopologicalSpace.NonemptyCompacts E, |Δ Z| ≤ B + 1 := fun Z ↦ by
      have hwZ : |w Z| ≤ B := by
        simpa only [Real.norm_eq_abs] using hB.2 (w Z) ⟨Z, rfl⟩
      have hWZ : |Wfn Z| ≤ 1 := by
        rw [abs_of_nonneg (valueW_nonneg f hf W γ α Z)]
        exact valueW_le_one f hf W γ α Z
      calc
        |w Z - Wfn Z| ≤ |w Z| + |Wfn Z| := abs_sub _ _
        _ ≤ B + 1 := add_le_add hwZ hWZ
    by_contra hne
    have hpos_Δ : 0 < |Δ X| := abs_pos.mpr hne
    obtain ⟨j, hj⟩ := exists_nat_gt ((B + 1) / (δ * |Δ X|))
    have hj_gt : B + 1 < (j : ℝ) * (δ * |Δ X|) :=
      (div_lt_iff₀ (mul_pos hδ_pos hpos_Δ)).mp hj
    have hexp_ge : (j : ℝ) * δ + 1 ≤ Real.exp ((j : ℝ) * δ) :=
      Real.add_one_le_exp ((j : ℝ) * δ)
    have hlow_j : ((j : ℝ) * δ + 1) * |Δ X| ≤ |Δ (reachableSet f hf W X j)| :=
      (mul_le_mul_of_nonneg_right hexp_ge hpos_Δ.le).trans (hexp_bound j)
    have hub_j : |Δ (reachableSet f hf W X j)| ≤ B + 1 := hΔ_ub (reachableSet f hf W X j)
    nlinarith

/-- Global uniqueness of uniformly bounded solutions `(|w X| ≤ B)` to the first Zubov equation
over `NonemptyCompacts E`. -/
theorem eq_valueW_of_forall_abs_le_zubovEqn1 (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {w : TopologicalSpace.NonemptyCompacts E → ℝ}
    (hw_bdd : ∃ B : ℝ, ∀ X : TopologicalSpace.NonemptyCompacts E, |w X| ≤ B)
    (hw_eq : ∀ X : TopologicalSpace.NonemptyCompacts E,
      w X - w (setMap f hf W X) = zubovXi γ α X * (1 - w (setMap f hf W X)))
    (hw_lim : ∀ X : TopologicalSpace.NonemptyCompacts E,
      Filter.Tendsto
        (fun k : ℕ ↦ Metric.directedHausdorffDist (reachableSet f hf W X k : Set E) (A : Set E))
        Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun k : ℕ ↦ w (reachableSet f hf W X k)) Filter.atTop (𝓝 0)) :
    w = valueW f hf W γ α := by
  obtain ⟨B, hB⟩ := hw_bdd
  refine eq_valueW_of_bounded_zubovEqn1 hf W hXopen hAX hstab hγ hα ?_ hw_eq hw_lim
  rw [isBounded_iff_forall_norm_le]
  refine ⟨B, ?_⟩
  rintro _ ⟨X, rfl⟩
  simpa only [Real.norm_eq_abs] using hB X

end NormedUniqueness

end GlobalZubovUniqueness

/-! ### Singleton Robust Lyapunov Function Properties -/

section SingletonRobustLyapunov

section MetricSingletons

variable {E F : Type*} [MetricSpace E] [TopologicalSpace F] {f : E × F → E}
  {Xcal : Set E} {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ}
  {γ : E → ENNReal} {α : E → ℝ}

/-- Singleton zero-locus characterization for `valueV`:
$\mathcal{V}(\{x\}) = 0 \iff x \in \mathcal{A}$. -/
theorem valueV_singletonCompact_eq_zero_iff (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hA : IsRobustInvariantSet f (W : Set F) Xcal A)
    (hp : 0 < p) (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {x : E} :
    valueV f hf W γ α (singletonCompact x) = 0 ↔ x ∈ (A : Set E) := by
  rw [valueV_eq_zero_iff_subset hf W hA hp hγ hα, coe_singletonCompact,
    Set.singleton_subset_iff]

/-- Singleton strict-positivity characterization for `valueV`:
$0 < \mathcal{V}(\{x\}) \iff x \notin \mathcal{A}$. -/
theorem valueV_singletonCompact_pos_iff (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hA : IsRobustInvariantSet f (W : Set F) Xcal A)
    (hp : 0 < p) (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {x : E} :
    0 < valueV f hf W γ α (singletonCompact x) ↔ x ∉ (A : Set E) := by
  rw [valueV_pos_iff_not_subset hf W hA hp hγ hα, coe_singletonCompact,
    Set.singleton_subset_iff]

/-- Singleton zero-locus characterization for `valueW`:
$\mathcal{W}(\{x\}) = 0 \iff x \in \mathcal{A}$. -/
theorem valueW_singletonCompact_eq_zero_iff (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hA : IsRobustInvariantSet f (W : Set F) Xcal A)
    (hp : 0 < p) (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {x : E} :
    valueW f hf W γ α (singletonCompact x) = 0 ↔ x ∈ (A : Set E) := by
  rw [valueW_eq_zero_iff_subset hf W hA hp hγ hα, coe_singletonCompact,
    Set.singleton_subset_iff]

/-- Singleton strict-positivity characterization for `valueW`:
$0 < \mathcal{W}(\{x\}) \iff x \notin \mathcal{A}$. -/
theorem valueW_singletonCompact_pos_iff (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hA : IsRobustInvariantSet f (W : Set F) Xcal A)
    (hp : 0 < p) (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {x : E} :
    0 < valueW f hf W γ α (singletonCompact x) ↔ x ∉ (A : Set E) := by
  rw [valueW_pos_iff_not_subset hf W hA hp hγ hα, coe_singletonCompact,
    Set.singleton_subset_iff]

/-- The disturbance-indexed family `w ↦ valueW f hf W γ α (singletonCompact (f (x, w)))` over
`W` is bounded above for every `x : E`. -/
theorem bddAbove_image_valueW_singletonCompact {E' F' : Type*} [TopologicalSpace E']
    [TopologicalSpace F'] (f : E' × F' → E') (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F') (γ : E' → ENNReal) (α : E' → ℝ) (x : E') :
    BddAbove ((fun w ↦ valueW f hf W γ α (singletonCompact (f (x, w)))) '' (W : Set F')) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  exact valueW_le_one f hf W γ α _

/-- Monotonicity upper bound bounding the worst-case singleton value of `valueW` at `f(x, w)` by
`valueW` evaluated at the one-step set image `setMap f hf W (singletonCompact x)`. -/
theorem sSup_image_valueW_singletonCompact_le {E' F' : Type*} [PseudoMetricSpace E']
    [TopologicalSpace F'] (f : E' × F' → E') (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F') {A' : Set E'} {p' : ℝ}
    (γ : E' → ENNReal) {α : E' → ℝ} (hα : IsAdmissibleAlpha A' p' α) (x : E') :
    sSup ((fun w ↦ valueW f hf W γ α (singletonCompact (f (x, w)))) '' (W : Set F')) ≤
      valueW f hf W γ α (setMap f hf W (singletonCompact x)) := by
  refine csSup_le (W.nonempty.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  refine valueW_mono f hf W γ hα ?_
  rw [coe_singletonCompact, Set.singleton_subset_iff, mem_setMap, coe_singletonCompact]
  exact ⟨x, Set.mem_singleton x, w, hw, rfl⟩

end MetricSingletons

section NormedSingletons

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  {f : E × F → E} {Xcal : Set E} {A : TopologicalSpace.NonemptyCompacts E} {p : ℝ}
  {γ : E → ENNReal} {α : E → ℝ}

/-- On `safeRobustDOUA f W Xcal A` (where `valueV` is finite),
$\mathcal{V}_{\mathbb{R}}(\{x\}) = 0 \iff x \in \mathcal{A}$. -/
theorem valueVReal_singletonCompact_eq_zero_iff (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {x : E} (hx : x ∈ safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :
    valueVReal f hf W γ α (singletonCompact x) = 0 ↔ x ∈ (A : Set E) := by
  have hA : IsRobustInvariantSet f (W : Set F) Xcal A :=
    isRobustInvariantSet_of_mem_compactSubsets_of_lpStable hAX hstab
  have hlt : valueV f hf W γ α (singletonCompact x) < ⊤ :=
    valueV_lt_top_of_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hγ hα
      (singletonCompact_mem_compactSubsets_iff.mpr hx)
  rw [← valueV_singletonCompact_eq_zero_iff hf W hA hstab.p_pos hγ hα, valueVReal_def,
    ENNReal.toReal_eq_zero_iff, or_iff_left hlt.ne]

/-- On `safeRobustDOUA f W Xcal A`,
$0 < \mathcal{V}_{\mathbb{R}}(\{x\}) \iff x \notin \mathcal{A}$. -/
theorem valueVReal_singletonCompact_pos_iff (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {x : E} (hx : x ∈ safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :
    0 < valueVReal f hf W γ α (singletonCompact x) ↔ x ∉ (A : Set E) := by
  rw [← valueVReal_singletonCompact_eq_zero_iff hf W hXopen hAX hstab hγ hα hx]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne
    (valueVReal_nonneg f hf W γ α (singletonCompact x)) (Ne.symm h)⟩

/-- For `x ∈ safeRobustDOUA f W Xcal A`, the disturbance-indexed family
`w ↦ valueVReal f hf W γ α (singletonCompact (f (x, w)))` over `W` is bounded above. -/
theorem bddAbove_image_valueVReal_singletonCompact (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {x : E} (hx : x ∈ safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :
    BddAbove ((fun w ↦ valueVReal f hf W γ α (singletonCompact (f (x, w)))) '' (W : Set F)) := by
  have hFX : setMap f hf W (singletonCompact x) ∈
      compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :=
    setMap_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab
      (singletonCompact_mem_compactSubsets_iff.mpr hx)
  have hFX_lt : valueV f hf W γ α (setMap f hf W (singletonCompact x)) < ⊤ :=
    valueV_lt_top_of_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hγ hα hFX
  refine ⟨valueVReal f hf W γ α (setMap f hf W (singletonCompact x)), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  refine valueVReal_mono_of_lt_top hα ?_ hFX_lt
  rw [coe_singletonCompact, Set.singleton_subset_iff, mem_setMap, coe_singletonCompact]
  exact ⟨x, Set.mem_singleton x, w, hw, rfl⟩

/-- For `x ∈ safeRobustDOUA f W Xcal A`, the supremum of
`valueVReal f hf W γ α (singletonCompact (f (x, w)))` over `w ∈ W` is bounded above by
`valueVReal f hf W γ α (setMap f hf W (singletonCompact x))`. -/
theorem sSup_image_valueVReal_singletonCompact_le (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {x : E} (hx : x ∈ safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :
    sSup ((fun w ↦ valueVReal f hf W γ α (singletonCompact (f (x, w)))) '' (W : Set F)) ≤
      valueVReal f hf W γ α (setMap f hf W (singletonCompact x)) := by
  have hFX : setMap f hf W (singletonCompact x) ∈
      compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :=
    setMap_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab
      (singletonCompact_mem_compactSubsets_iff.mpr hx)
  have hFX_lt : valueV f hf W γ α (setMap f hf W (singletonCompact x)) < ⊤ :=
    valueV_lt_top_of_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hγ hα hFX
  refine csSup_le (W.nonempty.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  refine valueVReal_mono_of_lt_top hα ?_ hFX_lt
  rw [coe_singletonCompact, Set.singleton_subset_iff, mem_setMap, coe_singletonCompact]
  exact ⟨x, Set.mem_singleton x, w, hw, rfl⟩

/-- Strict positivity of `stageCostPsiReal` on singletons in `Xcal \ A`. -/
theorem stageCostPsiReal_singletonCompact_pos {E' : Type*} [MetricSpace E'] {Xcal' : Set E'}
    {A' : TopologicalSpace.NonemptyCompacts E'} {p' : ℝ} {γ' : E' → ENNReal} {α' : E' → ℝ}
    (hγ : IsAdmissibleGamma Xcal' γ') (hα : IsAdmissibleAlpha (A' : Set E') p' α')
    (hp : 0 < p') {x : E'} (hx_safe : x ∈ Xcal') (hx_not : x ∉ (A' : Set E')) :
    0 < stageCostPsiReal γ' α' (singletonCompact x) := by
  rw [stageCostPsiReal_def, supOnCompact_singletonCompact, supOnCompact_singletonCompact]
  exact mul_pos (hγ.toReal_pos hx_safe) ((hα.alpha_pos_iff_not_mem hp).mpr hx_not)

/-- Quantitative one-step worst-case decrease lower bound for `valueVReal` on singletons in
`safeRobustDOUA f W Xcal A`:
$\Psi_{\mathbb{R}}(\{x\}) \le \mathcal{V}_{\mathbb{R}}(\{x\}) -
\sup_{w \in W} \mathcal{V}_{\mathbb{R}}(\{f(x, w)\})$. -/
theorem stageCostPsiReal_le_valueVReal_singletonCompact_sub_sSup (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {x : E} (hx : x ∈ safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :
    stageCostPsiReal γ α (singletonCompact x) ≤
      valueVReal f hf W γ α (singletonCompact x) -
        sSup ((fun w ↦ valueVReal f hf W γ α (singletonCompact (f (x, w)))) '' (W : Set F)) := by
  have hbell := valueVReal_eq_stageCostPsiReal_add_valueVReal_setMap
    hf W hXopen hAX hstab hγ hα (singletonCompact_mem_compactSubsets_iff.mpr hx)
  have hsup := sSup_image_valueVReal_singletonCompact_le hf W hXopen hAX hstab hγ hα hx
  linarith

/-- Strict one-step worst-case decrease of `valueVReal` on singletons for every
`x ∈ safeRobustDOUA f W Xcal A \ A`:
$0 < \mathcal{V}_{\mathbb{R}}(\{x\}) - \sup_{w \in W} \mathcal{V}_{\mathbb{R}}(\{f(x, w)\})$. -/
theorem valueVReal_singletonCompact_sub_sSup_pos (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {x : E} (hx : x ∈ safeRobustDOUA f (W : Set F) Xcal (A : Set E) \ (A : Set E)) :
    0 < valueVReal f hf W γ α (singletonCompact x) -
      sSup ((fun w ↦ valueVReal f hf W γ α (singletonCompact (f (x, w)))) '' (W : Set F)) := by
  have hpos := stageCostPsiReal_singletonCompact_pos hγ hα hstab.p_pos
    (safeRobustDOUA_subset_safeSet W.nonempty hx.1) hx.2
  exact hpos.trans_le (stageCostPsiReal_le_valueVReal_singletonCompact_sub_sSup
    hf W hXopen hAX hstab hγ hα hx.1)

/-- Strict one-step worst-case decrease of `valueW` on singletons for every
`x ∈ safeRobustDOUA f W Xcal A \ A`:
$0 < \mathcal{W}(\{x\}) - \sup_{w \in W} \mathcal{W}(\{f(x, w)\})$. -/
theorem valueW_singletonCompact_sub_sSup_pos (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hAX : A ∈ compactSubsets Xcal)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {x : E} (hx : x ∈ safeRobustDOUA f (W : Set F) Xcal (A : Set E) \ (A : Set E)) :
    0 < valueW f hf W γ α (singletonCompact x) -
      sSup ((fun w ↦ valueW f hf W γ α (singletonCompact (f (x, w)))) '' (W : Set F)) := by
  have hx_mem : singletonCompact x ∈
      compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :=
    singletonCompact_mem_compactSubsets_iff.mpr hx.1
  have hFX_mem : setMap f hf W (singletonCompact x) ∈
      compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :=
    setMap_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hx_mem
  have hVX_lt : valueV f hf W γ α (singletonCompact x) < ⊤ :=
    valueV_lt_top_of_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hγ hα hx_mem
  have hVFX_lt : valueV f hf W γ α (setMap f hf W (singletonCompact x)) < ⊤ :=
    valueV_lt_top_of_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hγ hα hFX_mem
  have hbell := valueVReal_eq_stageCostPsiReal_add_valueVReal_setMap
    hf W hXopen hAX hstab hγ hα hx_mem
  have hpsi_pos := stageCostPsiReal_singletonCompact_pos hγ hα hstab.p_pos
    (safeRobustDOUA_subset_safeSet W.nonempty hx.1) hx.2
  have hexp_lt : Real.exp (-valueVReal f hf W γ α (singletonCompact x)) <
      Real.exp (-valueVReal f hf W γ α (setMap f hf W (singletonCompact x))) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hstep_pos : 0 < valueW f hf W γ α (singletonCompact x) -
      valueW f hf W γ α (setMap f hf W (singletonCompact x)) := by
    rw [valueW_of_lt_top hVX_lt, valueW_of_lt_top hVFX_lt]
    linarith
  have hsup := sSup_image_valueW_singletonCompact_le f hf W γ hα x
  linarith

/-- Strict one-step worst-case decrease of `valueVReal` on singletons for every
`x ∈ safeRobustDOA f W Xcal A \ A` when `A` is a robust invariant set. -/
theorem valueVReal_singletonCompact_sub_sSup_pos_of_safeRobustDOA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hA : IsRobustInvariantSet f (W : Set F) Xcal A)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {x : E} (hx : x ∈ safeRobustDOA f (W : Set F) Xcal (A : Set E) \ (A : Set E)) :
    0 < valueVReal f hf W γ α (singletonCompact x) -
      sSup ((fun w ↦ valueVReal f hf W γ α (singletonCompact (f (x, w)))) '' (W : Set F)) := by
  rw [safeRobustDOA_eq_safeRobustDOUA hf W hXopen hA hstab] at hx
  exact valueVReal_singletonCompact_sub_sSup_pos
    hf W hXopen hA.mem_compactSubsets hstab hγ hα hx

/-- Strict one-step worst-case decrease of `valueW` on singletons for every
`x ∈ safeRobustDOA f W Xcal A \ A` when `A` is a robust invariant set. -/
theorem valueW_singletonCompact_sub_sSup_pos_of_safeRobustDOA (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (hXopen : IsOpen Xcal)
    (hA : IsRobustInvariantSet f (W : Set F) Xcal A)
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha (A : Set E) p α)
    {x : E} (hx : x ∈ safeRobustDOA f (W : Set F) Xcal (A : Set E) \ (A : Set E)) :
    0 < valueW f hf W γ α (singletonCompact x) -
      sSup ((fun w ↦ valueW f hf W γ α (singletonCompact (f (x, w)))) '' (W : Set F)) := by
  rw [safeRobustDOA_eq_safeRobustDOUA hf W hXopen hA hstab] at hx
  exact valueW_singletonCompact_sub_sSup_pos
    hf W hXopen hA.mem_compactSubsets hstab hγ hα hx

end NormedSingletons

end SingletonRobustLyapunov

end Papers.arxiv_2603_03082

end
