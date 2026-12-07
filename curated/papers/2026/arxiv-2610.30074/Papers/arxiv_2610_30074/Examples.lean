module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanmin Li, Yury Demidovich, Peter
   Richtárik, "Parallel AI Agent Collaboration as Graph-Structured Distributed Block
   Optimization", arXiv:2610.30074 (v1), https://arxiv.org/abs/2610.30074. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30074.Defs
public import Papers.arxiv_2610_30074.Integration
public import Papers.arxiv_2610_30074.Tightness
public import Papers.arxiv_2610_30074.Convergence
public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.FractionalColoring.Duality
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic

/-!
# Running, Trap, Complete-Graph, Cycle, and Synthetic Examples

Formalization of the concrete analytical examples and diagnostic identities from Hanmin Li, Yury
Demidovich, and Peter Richtárik, *Parallel AI Agent Collaboration as Graph-Structured Distributed
Block Optimization* (`arXiv:2610.30074v1`), using standard Lean axioms.

## Main declarations

- **Running example** (`eq:running`, `fig:collaboration`, `fig:teaser`): `runningObj`,
  `runningDecomp`, `runningDecomp_inducedGraph_eq`, `runningOpt`, `optVal_runningObj`,
  `runningObj_singletonGain_eq`, `runningObj_totalSingletonGain`, `runningObj_fullUnion`,
  `runningObj_fullUnion_gain`, `runningObj_interactionSurplus`, `runningColoring`,
  `runningColoring_totalWeight`, `runningObj_safeIndepSet_eq`, `runningObj_safeCandidate_eq`,
  `runningObj_optimisticCandidate_eq_safeCandidate`.
- **Two-block trap and complete-graph fallback** (`eq:trap`, `eq:clique`): `trapObj`,
  `optVal_trapObj`, `blockImprove_trapObj_zero`, `trapObj_no_blockErrorBound`,
  `cliqueObj_safeCandidate_gain`, `cliqueObj_optimisticCandidate_eq_safeCandidate`.
- **Five-cycle fractional guarantee**: `cycleFive_optimal_fractionalMerge_bound` showing the
  `2 / 5` fractional retention factor from $\chi_f(C_5) = 5 / 2$.
- **Synthetic six-block example** (`app:synthetic`, `eq:synthetic`, `eq:exact`):
  `syntheticRateMatrix`, `syntheticEta`, `syntheticDurationCol`, `syntheticObj`,
  `block_survival_pow_eq`, `synthetic_mean_loss_eq`, `max_one_sub_blockCoverage_pow_eq`,
  `worst_block_round_horizon_le`.

## Source correspondence

- `main.tex` (`sec:model` `eq:running`; `sec:merge`
  `fig:collaboration`, `fig:teaser`; `sec:theory` `eq:trap`; `sec:experiments` &
  `app:fractional` $C_5$ diagnostic; `app:synthetic` `eq:synthetic`, `eq:exact`, `eq:clique`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_30074

open Finset
open MeasureTheory (Measure)
open scoped MeasureTheory

/-! ### 1. Running Example (`eq:running`, `fig:collaboration`, `fig:teaser`) -/

section RunningExample

/-- The pricing--checkout--receipt objective (`eq:running`):
$F(x) = 2(1 - x_1 - x_2)^2 + (1 - x_3)$ on $\{0, 1\}^3$. -/
def runningObj (x : Fin 3 → Bool) : ℝ :=
  2 * (1 - (if x 0 then (1 : ℝ) else 0) - (if x 1 then (1 : ℝ) else 0)) ^ 2 +
    (1 - if x 2 then (1 : ℝ) else 0)

theorem runningObj_def (x : Fin 3 → Bool) :
    runningObj x =
      2 * (1 - (if x 0 then (1 : ℝ) else 0) - (if x 1 then (1 : ℝ) else 0)) ^ 2 +
        (1 - if x 2 then (1 : ℝ) else 0) := by rfl

/-- Factor decomposition of `runningObj` into `{0, 1}` and `{2}`. -/
def runningDecomp : FactorDecomposition (fun _ : Fin 3 ↦ Bool) (Fin 2) runningObj where
  scope a := if a = 0 then {0, 1} else {2}
  factor a := match a with
    | 0 => fun z ↦ 2 * (1 - (if z ⟨0, by simp⟩ then (1 : ℝ) else 0) -
        (if z ⟨1, by simp⟩ then (1 : ℝ) else 0)) ^ 2
    | 1 => fun z ↦ 1 - (if z ⟨2, by simp⟩ then (1 : ℝ) else 0)
  sum_eq x := by rw [Fin.sum_univ_two, runningObj_def]

theorem runningDecomp_scope_zero : runningDecomp.scope 0 = {0, 1} := by rfl
theorem runningDecomp_scope_one : runningDecomp.scope 1 = {2} := by rfl

/-- The dependency graph induced by `runningDecomp` has the single edge `0--1`. -/
theorem runningDecomp_inducedGraph_eq :
    runningDecomp.inducedGraph =
      SimpleGraph.fromRel (fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
  ext i j
  rw [FactorDecomposition.inducedGraph_adj, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hij, a, ha1, ha2⟩
    fin_cases a <;> dsimp at ha1 ha2
    · rw [runningDecomp_scope_zero, Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
      rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
      · exact absurd rfl hij
      · exact ⟨hij, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨hij, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
      · exact absurd rfl hij
    · rw [runningDecomp_scope_one, Finset.mem_singleton] at ha1 ha2
      exact absurd (ha1.trans ha2.symm) hij
  · rintro ⟨hij, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;>
      exact ⟨hij, 0, by simp [runningDecomp_scope_zero], by simp [runningDecomp_scope_zero]⟩

theorem runningDecomp_inducedGraph_adj_01 : runningDecomp.inducedGraph.Adj 0 1 := by
  rw [runningDecomp_inducedGraph_eq, SimpleGraph.fromRel_adj]
  exact ⟨by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩

theorem runningDecomp_inducedGraph_ne_bot : runningDecomp.inducedGraph ≠ ⊥ := by
  intro hbot
  have h := runningDecomp_inducedGraph_adj_01
  rw [hbot] at h
  exact h

/-- Optimal assignment `(true, false, true)` attaining `runningObj = 0`. -/
def runningOpt : Fin 3 → Bool := fun b ↦ decide (b ≠ 1)

theorem runningOpt_def : runningOpt = fun b : Fin 3 ↦ decide (b ≠ 1) := by rfl
@[simp] theorem runningOpt_apply (b : Fin 3) : runningOpt b = decide (b ≠ 1) := by rfl

theorem runningObj_nonneg (x : Fin 3 → Bool) : 0 ≤ runningObj x := by
  rw [runningObj_def]; cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

@[simp]
theorem runningObj_runningOpt : runningObj runningOpt = 0 := by
  rw [runningObj_def]; norm_num [runningOpt_apply]

theorem optVal_runningObj : optVal runningObj = 0 :=
  le_antisymm ((optVal_le runningObj runningOpt).trans_eq runningObj_runningOpt)
    ((le_optVal_iff runningObj 0).mpr runningObj_nonneg)

@[simp]
theorem runningObj_zeroAssignment : runningObj zeroAssignment = 3 := by
  rw [runningObj_def]; norm_num

@[simp]
theorem objGap_runningObj_zeroAssignment : objGap runningObj zeroAssignment = 3 := by
  rw [objGap_def, runningObj_zeroAssignment, optVal_runningObj, sub_zero]

theorem runningObj_singletonGain_eq (b : Fin 3) :
    singletonGain runningObj zeroAssignment b true = if b = 2 then 1 else 2 := by
  rw [singletonGain_def, runningObj_zeroAssignment, runningObj_def]
  fin_cases b <;> norm_num [Function.update_apply]

theorem runningObj_totalSingletonGain :
    totalSingletonGain runningObj zeroAssignment (diagMatching (Fin 3)) oneProposals = 5 := by
  rw [totalSingletonGain_def, diagMatching_def,
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1), Fin.sum_univ_three]
  simp only [oneProposals_apply, runningObj_singletonGain_eq]; norm_num

theorem runningObj_fullUnion :
    runningObj (fullUnionCandidate zeroAssignment (diagMatching (Fin 3)) oneProposals) = 2 := by
  have hfull : fullUnionCandidate (zeroAssignment : Fin 3 → Bool) (diagMatching (Fin 3))
      oneProposals = fun _ ↦ true := by
    ext b; rw [fullUnionCandidate_apply]
    exact (applyProposals_eq_of_mem (isMatching_diagMatching (Fin 3))
      (mem_diagMatching_iff.mpr rfl)).trans (oneProposals_apply b b)
  rw [hfull, runningObj_def]; norm_num

theorem runningObj_fullUnion_gain :
    runningObj zeroAssignment -
      runningObj (fullUnionCandidate zeroAssignment (diagMatching (Fin 3)) oneProposals) = 1 := by
  rw [runningObj_zeroAssignment, runningObj_fullUnion]; norm_num

theorem runningObj_interactionSurplus :
    interactionSurplus runningObj zeroAssignment (diagMatching (Fin 3)) oneProposals = -4 := by
  rw [interactionSurplus_def, ← fullUnionCandidate_def, runningObj_zeroAssignment,
    runningObj_fullUnion, runningObj_totalSingletonGain]
  norm_num

/-- Proper 2-coloring of `runningDecomp.inducedGraph` with classes `{0, 2}` and `{1}`. -/
def runningColoring : runningDecomp.inducedGraph.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun b ↦ if b = 1 then 1 else 0) fun {v w} hadj ↦ by
    rw [runningDecomp_inducedGraph_eq, SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨_, (h | h) | (h | h)⟩ <;> simp [h.1, h.2]

theorem runningColoring_colorClass_zero :
    runningColoring.colorClassFinset 0 = ({0, 2} : Finset (Fin 3)) := by
  ext b; rw [SimpleGraph.Coloring.mem_colorClassFinset_iff]; fin_cases b <;> decide

theorem runningColoring_colorClass_one :
    runningColoring.colorClassFinset 1 = ({1} : Finset (Fin 3)) := by
  ext b; rw [SimpleGraph.Coloring.mem_colorClassFinset_iff]; fin_cases b <;> decide

theorem runningColoring_totalWeight :
    runningDecomp.inducedGraph.totalWeight runningColoring.integralWeight = 2 := by
  have hint := runningColoring.isIntegralColoring_integralWeight
  rw [hint.totalWeight_eq_card_activeIndepSets]
  have hact : runningDecomp.inducedGraph.activeIndepSets runningColoring.integralWeight =
      ({({0, 2} : Finset (Fin 3)), {1}} : Finset (Finset (Fin 3))) := by
    ext S; rw [SimpleGraph.mem_activeIndepSets_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hS, hne⟩
      obtain ⟨c, rfl, _⟩ := (runningColoring.integralWeight_eq_one_iff S).mp
        ((hint.zero_or_one (SimpleGraph.mem_indepSets_iff.mpr hS)).resolve_left hne)
      fin_cases c <;> dsimp
      · exact Or.inl runningColoring_colorClass_zero
      · exact Or.inr runningColoring_colorClass_one
    · rintro (rfl | rfl)
      · exact ⟨runningColoring_colorClass_zero ▸ runningColoring.isIndepSet_colorClassFinset 0, by
          rw [(runningColoring.integralWeight_eq_one_iff _).mpr
            ⟨0, runningColoring_colorClass_zero.symm, by simp⟩]; exact one_ne_zero⟩
      · exact ⟨runningColoring_colorClass_one ▸ runningColoring.isIndepSet_colorClassFinset 1, by
          rw [(runningColoring.integralWeight_eq_one_iff _).mpr
            ⟨1, runningColoring_colorClass_one.symm, by simp⟩]; exact one_ne_zero⟩
  rw [hact, Finset.card_pair (by decide)]; norm_num

private lemma runningObj_indepSetScore_02 :
    indepSetScore runningObj zeroAssignment (diagMatching (Fin 3)) oneProposals {0, 2} = 3 := by
  rw [indepSetScore_def, restrictMatching_def]
  have hfilt : (diagMatching (Fin 3)).filter (fun p ↦ p.2 ∈ ({0, 2} : Finset (Fin 3))) =
      {(0, 0), (2, 2)} := by
    ext ⟨a, b⟩; rw [Finset.mem_filter, mem_diagMatching_iff]; fin_cases a <;> fin_cases b <;> decide
  rw [hfilt, Finset.sum_pair (by decide)]
  simp only [oneProposals_apply, runningObj_singletonGain_eq]; norm_num

private lemma runningObj_indepSetScore_1 :
    indepSetScore runningObj zeroAssignment (diagMatching (Fin 3)) oneProposals {1} = 2 := by
  rw [indepSetScore_def, restrictMatching_def]
  have hfilt : (diagMatching (Fin 3)).filter (fun p ↦ p.2 ∈ ({1} : Finset (Fin 3))) =
      {(1, 1)} := by
    ext ⟨a, b⟩; rw [Finset.mem_filter, mem_diagMatching_iff]; fin_cases a <;> fin_cases b <;> decide
  rw [hfilt, Finset.sum_singleton]; simp only [oneProposals_apply, runningObj_singletonGain_eq]
  norm_num

theorem runningObj_safeIndepSet_eq :
    safeIndepSet runningDecomp.inducedGraph runningObj zeroAssignment (diagMatching (Fin 3))
      oneProposals runningColoring.integralWeight = {0, 2} := by
  have hmem := safeIndepSet_mem_support_of_isFractionalColoring runningObj zeroAssignment
    (diagMatching (Fin 3)) oneProposals runningColoring.isFractionalColoring_integralWeight
  have h1 := (runningColoring.isIntegralColoring_integralWeight.zero_or_one
    (supportIndepSets_subset_indepSets _ _ hmem)).resolve_left
    (mem_supportIndepSets_iff.mp hmem).2.ne'
  obtain ⟨c, hc_eq, _⟩ := (runningColoring.integralWeight_eq_one_iff _).mp h1
  fin_cases c <;> dsimp at hc_eq
  · exact hc_eq.trans runningColoring_colorClass_zero
  · exfalso
    have h02 : ({0, 2} : Finset (Fin 3)) ∈
        supportIndepSets runningDecomp.inducedGraph runningColoring.integralWeight := by
      rw [mem_supportIndepSets_iff]
      exact ⟨runningColoring_colorClass_zero ▸ runningColoring.isIndepSet_colorClassFinset 0, by
        rw [(runningColoring.integralWeight_eq_one_iff _).mpr
          ⟨0, runningColoring_colorClass_zero.symm, by simp⟩]; exact zero_lt_one⟩
    have hle := indepSetScore_le_safeIndepSet runningDecomp.inducedGraph runningObj zeroAssignment
      (diagMatching (Fin 3)) oneProposals runningColoring.integralWeight h02
    rw [hc_eq, runningColoring_colorClass_one, runningObj_indepSetScore_02,
      runningObj_indepSetScore_1] at hle
    norm_num at hle

theorem runningObj_safeCandidate_eq :
    safeCandidate runningDecomp.inducedGraph runningObj zeroAssignment (diagMatching (Fin 3))
      oneProposals runningColoring.integralWeight = runningOpt := by
  rw [safeCandidate_def, runningObj_safeIndepSet_eq]
  ext b; fin_cases b
  · have hm : (0, 0) ∈ restrictMatching (diagMatching (Fin 3)) ({0, 2} : Finset (Fin 3)) :=
      mem_restrictMatching_iff.mpr ⟨mem_diagMatching_iff.mpr rfl, by simp⟩
    exact (applyProposals_eq_of_mem ((isMatching_diagMatching (Fin 3)).restrictMatching _)
      hm).trans (by simp [runningOpt_apply])
  · have hnot : ∀ i : Fin 3,
        (i, 1) ∉ restrictMatching (diagMatching (Fin 3)) ({0, 2} : Finset (Fin 3)) := by
      intro i hi; rw [mem_restrictMatching_iff] at hi; simp at hi
    exact (applyProposals_eq_self hnot).trans (by simp [runningOpt_apply])
  · have hm : (2, 2) ∈ restrictMatching (diagMatching (Fin 3)) ({0, 2} : Finset (Fin 3)) :=
      mem_restrictMatching_iff.mpr ⟨mem_diagMatching_iff.mpr rfl, by simp⟩
    exact (applyProposals_eq_of_mem ((isMatching_diagMatching (Fin 3)).restrictMatching _)
      hm).trans (by simp [runningOpt_apply])

theorem runningObj_safeCandidate_val :
    runningObj (safeCandidate runningDecomp.inducedGraph runningObj zeroAssignment
      (diagMatching (Fin 3)) oneProposals runningColoring.integralWeight) = 0 := by
  rw [runningObj_safeCandidate_eq, runningObj_runningOpt]

theorem runningObj_optimisticCandidate_eq_safeCandidate (unionValid : Prop)
    [Decidable unionValid] :
    optimisticCandidate runningDecomp.inducedGraph runningObj zeroAssignment (diagMatching (Fin 3))
      oneProposals runningColoring.integralWeight unionValid =
      safeCandidate runningDecomp.inducedGraph runningObj zeroAssignment (diagMatching (Fin 3))
        oneProposals runningColoring.integralWeight := by
  apply optimisticCandidate_of_le
  rw [runningObj_safeCandidate_val, runningObj_fullUnion]; norm_num

end RunningExample

/-! ### 2. Trap Example (`eq:trap`), Complete-Graph Fallback (`eq:clique`), and $C_5$ Bound -/

section TrapCliqueAndCycle

/-- Two-block trap objective $F(x_1, x_2) = 1 + x_1 + x_2 - 3 x_1 x_2$ (`eq:trap`). -/
def trapObj (x : Fin 2 → Bool) : ℝ :=
  1 + (if x 0 then (1 : ℝ) else 0) + (if x 1 then (1 : ℝ) else 0) -
    3 * ((if x 0 then (1 : ℝ) else 0) * (if x 1 then (1 : ℝ) else 0))

theorem trapObj_def (x : Fin 2 → Bool) :
    trapObj x =
      1 + (if x 0 then (1 : ℝ) else 0) + (if x 1 then (1 : ℝ) else 0) -
        3 * ((if x 0 then (1 : ℝ) else 0) * (if x 1 then (1 : ℝ) else 0)) := by rfl

@[simp] theorem trapObj_zeroAssignment : trapObj zeroAssignment = 1 := by
  rw [trapObj_def]; norm_num
@[simp] theorem trapObj_all_true : trapObj (fun _ ↦ true) = 0 := by rw [trapObj_def]; norm_num

theorem trapObj_nonneg (x : Fin 2 → Bool) : 0 ≤ trapObj x := by
  rw [trapObj_def]; cases x 0 <;> cases x 1 <;> norm_num

theorem optVal_trapObj : optVal trapObj = 0 :=
  le_antisymm ((optVal_le trapObj _).trans_eq trapObj_all_true)
    ((le_optVal_iff trapObj 0).mpr trapObj_nonneg)

@[simp] theorem objGap_trapObj_zeroAssignment : objGap trapObj zeroAssignment = 1 := by
  rw [objGap_def, trapObj_zeroAssignment, optVal_trapObj, sub_zero]

theorem blockMin_bool_eq {B : Type*} [DecidableEq B] {b : B}
    (F : (B → Bool) → ℝ) (x : B → Bool) :
    blockMin (b := b) F x = min (F (Function.update x b false)) (F (Function.update x b true)) := by
  refine le_antisymm (le_min (blockMin_le F x false) (blockMin_le F x true)) ?_
  rw [blockMin_def, Finset.le_inf'_iff]
  intro y _; cases y <;> [exact min_le_left _ _; exact min_le_right _ _]

theorem blockImprove_trapObj_zero (b : Fin 2) :
    blockImprove b trapObj zeroAssignment = 0 := by
  rw [blockImprove_def, blockMin_bool_eq, trapObj_zeroAssignment, trapObj_def, trapObj_def]
  fin_cases b <;> norm_num [Function.update_apply]

/-- At `(false, false)`, no positive `μ` satisfies the block error bound (`eq:trap`). -/
theorem trapObj_no_blockErrorBound :
    ¬ ∃ μ : ℝ, 0 < μ ∧ μ * objGap trapObj zeroAssignment ≤
      ∑ b : Fin 2, blockImprove b trapObj zeroAssignment := by
  rintro ⟨μ, hμ, hle⟩
  rw [objGap_trapObj_zeroAssignment, Fin.sum_univ_two, blockImprove_trapObj_zero 0,
    blockImprove_trapObj_zero 1] at hle
  linarith

/-- On `cliqueObj m` (`eq:clique`) with $m \ge 3$, `safeCandidate` gains `1`. -/
theorem cliqueObj_safeCandidate_gain {m : ℕ} (hm : 3 ≤ m) :
    let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    cliqueObj m zeroAssignment -
      cliqueObj m (safeCandidate (⊤ : SimpleGraph (Fin m)) (cliqueObj m) zeroAssignment
        (diagMatching (Fin m)) oneProposals SimpleGraph.singletonWeight) = 1 := by
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hmem := safeIndepSet_mem_support_of_isFractionalColoring (cliqueObj m) zeroAssignment
    (diagMatching (Fin m)) oneProposals
    ((⊤ : SimpleGraph (Fin m)).isFractionalColoring_singletonWeight)
  have hpos := (mem_supportIndepSets_iff.mp hmem).2
  rw [SimpleGraph.singletonWeight_def] at hpos
  have hcard : (safeIndepSet (⊤ : SimpleGraph (Fin m)) (cliqueObj m) zeroAssignment
      (diagMatching (Fin m)) oneProposals SimpleGraph.singletonWeight).card = 1 := by
    by_contra hne; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hpos; exact lt_irrefl _ hpos
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
  have hfilt : restrictMatching (diagMatching (Fin m)) {b} = {(b, b)} := by
    ext ⟨i, c⟩
    rw [mem_restrictMatching_iff, mem_diagMatching_iff, Finset.mem_singleton, Finset.mem_singleton]
    exact ⟨fun ⟨hic, hcb⟩ ↦ Prod.ext (hic.trans hcb) hcb, fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩
  rw [safeCandidate_def, hb, hfilt]
  exact cliqueObj_singleton_subset_gain b

/-- For $m \ge 3$, `optimisticCandidate` rejects the worsening full union and selects
`safeCandidate`. -/
theorem cliqueObj_optimisticCandidate_eq_safeCandidate {m : ℕ} (hm : 3 ≤ m)
    (unionValid : Prop) [Decidable unionValid] :
    optimisticCandidate (⊤ : SimpleGraph (Fin m)) (cliqueObj m) zeroAssignment
      (diagMatching (Fin m)) oneProposals SimpleGraph.singletonWeight unionValid =
      safeCandidate (⊤ : SimpleGraph (Fin m)) (cliqueObj m) zeroAssignment
        (diagMatching (Fin m)) oneProposals SimpleGraph.singletonWeight := by
  apply optimisticCandidate_of_le
  have hsafe := cliqueObj_safeCandidate_gain hm
  have hfull := cliqueObj_full_union_gain_lt_zero hm
  rw [← fullUnionCandidate_def] at hfull; linarith

/-- Five-cycle fractional-coloring guarantee (`sec:experiments`, `app:fractional`): since
$\chi_f(C_5) = 5 / 2$, an optimal fractional coloring retains at least a `2 / 5` fraction of the
total verified singleton gain. -/
theorem cycleFive_optimal_fractionalMerge_bound
    {I A : Type*} [Fintype A] {X : Fin 5 → Type*}
    {F : (∀ b, X b) → ℝ} (d : FactorDecomposition X A F)
    (hcert : d.IsDependencyCertificate (SimpleGraph.cycleGraph 5))
    {x : ∀ b, X b} {M : Finset (I × Fin 5)} (hM : IsMatching M)
    {Y : I → ∀ b, X b} (hg : ∀ p ∈ M, 0 ≤ singletonGain F x p.2 (Y p.1 p.2)) :
    ∃ γ : Finset (Fin 5) → ℝ,
      (SimpleGraph.cycleGraph 5).IsFractionalColoring γ ∧
      (SimpleGraph.cycleGraph 5).totalWeight γ = 5 / 2 ∧
      (2 / 5 : ℝ) * totalSingletonGain F x M Y ≤
        F x - F (safeCandidate (SimpleGraph.cycleGraph 5) F x M Y γ) := by
  obtain ⟨γ, hγ, htot, hbound⟩ := exists_optimal_fractionalMerge_bound d hcert hM hg
  rw [SimpleGraph.fractionalChromaticNumber_cycleGraph_five] at htot hbound
  refine ⟨γ, hγ, htot, ?_⟩
  have hinv : ((5 / 2 : ℝ))⁻¹ = 2 / 5 := by norm_num
  rwa [hinv] at hbound

end TrapCliqueAndCycle

/-! ### 3. Synthetic Six-Block Example (`app:synthetic`, `eq:synthetic`, `eq:exact`) -/

section SyntheticSixBlock

/-- Rate matrix $R \in \mathbb{R}^{3 \times 6}$ from `eq:synthetic`. -/
noncomputable def syntheticRateMatrix (i : Fin 3) (b : Fin 6) : ℝ :=
  match i, b with
  | 0, 0 => 9 / 10 | 0, 1 => 9 / 10
  | 1, 2 => 3 / 5  | 1, 3 => 3 / 5
  | 2, 4 => 1 / 4  | 2, 5 => 1 / 4
  | _, _ => 3 / 100

theorem syntheticRateMatrix_def (i : Fin 3) (b : Fin 6) :
    syntheticRateMatrix i b = match i, b with
      | 0, 0 => 9 / 10 | 0, 1 => 9 / 10 | 1, 2 => 3 / 5 | 1, 3 => 3 / 5
      | 2, 4 => 1 / 4 | 2, 5 => 1 / 4 | _, _ => 3 / 100 := by rfl

theorem syntheticRateMatrix_nonneg (i : Fin 3) (b : Fin 6) : 0 ≤ syntheticRateMatrix i b := by
  rw [syntheticRateMatrix_def]; fin_cases i <;> fin_cases b <;> norm_num

/-- Synthetic per-call success probability $\eta_{ib}(h) = 1 - e^{-r_{ib} h}$ (`eq:synthetic`). -/
noncomputable def syntheticEta (i : Fin 3) (b : Fin 6) (h : ℝ) : ℝ :=
  1 - Real.exp (-syntheticRateMatrix i b * h)

theorem syntheticEta_def (i : Fin 3) (b : Fin 6) (h : ℝ) :
    syntheticEta i b h = 1 - Real.exp (-syntheticRateMatrix i b * h) := by rfl

theorem syntheticEta_mem_Icc (i : Fin 3) (b : Fin 6) {h : ℝ} (hh : 0 ≤ h) :
    syntheticEta i b h ∈ Set.Icc (0 : ℝ) 1 := by
  rw [syntheticEta_def, Set.mem_Icc]
  have hnp : -syntheticRateMatrix i b * h ≤ 0 := by
    have := mul_nonneg (syntheticRateMatrix_nonneg i b) hh; linarith
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr hnp), sub_le_self 1 (Real.exp_pos _).le⟩

/-- Modeled round duration $d_{\mathrm{col}}(h) = h + 0.4$ (`eq:synthetic`). -/
noncomputable def syntheticDurationCol (h : ℝ) : ℝ := h + 2 / 5

theorem syntheticDurationCol_def (h : ℝ) : syntheticDurationCol h = h + 2 / 5 := by rfl

/-- Separable six-block objective $F(x) = \sum_{b=1}^6 (1 - x_b)$ (`app:synthetic`). -/
def syntheticObj (x : Fin 6 → Bool) : ℝ := ∑ b : Fin 6, (1 - if x b then (1 : ℝ) else 0)

theorem syntheticObj_def (x : Fin 6 → Bool) :
    syntheticObj x = ∑ b : Fin 6, (1 - if x b then (1 : ℝ) else 0) := by rfl

/-- Exact single-block survival recursion (`eq:exact`). -/
theorem block_survival_pow_eq {B : Type*} (a_b : B → ℝ) (loss : ℕ → B → ℝ)
    (h0 : ∀ b, loss 0 b = 1) (hstep : ∀ k b, loss (k + 1) b = (1 - a_b b) * loss k b)
    (K : ℕ) (b : B) : loss K b = (1 - a_b b) ^ K := by
  induction K with
  | zero => simp [h0 b]
  | succ k ih => rw [hstep k b, ih, pow_succ']

/-- Exact normalized mean-loss formula (`eq:exact`). -/
theorem synthetic_mean_loss_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] (x : ℕ → Ω → Fin 6 → Bool)
    (p : Matching (Fin 3) (Fin 6) → ℝ) (h : ℝ) (hx0 : ∀ ω b, x 0 ω b = false)
    (hint : ∀ k (b : Fin 6),
      MeasureTheory.Integrable (fun ω ↦ 1 - if x k ω b then (1 : ℝ) else 0) P)
    (hrec : ∀ k (b : Fin 6),
      ∫ ω, (1 - if x (k + 1) ω b then (1 : ℝ) else 0) ∂P =
        (1 - blockCoverage (fun i b' ↦ syntheticEta i b' h) p b) *
          ∫ ω, (1 - if x k ω b then (1 : ℝ) else 0) ∂P)
    (K : ℕ) :
    (∫ ω, syntheticObj (x K ω) ∂P) / 6 =
      (1 / 6 : ℝ) * ∑ b : Fin 6,
        (1 - blockCoverage (fun i b' ↦ syntheticEta i b' h) p b) ^ K := by
  have hobj_int : ∫ ω, syntheticObj (x K ω) ∂P =
      ∑ b : Fin 6, ∫ ω, (1 - if x K ω b then (1 : ℝ) else 0) ∂P := by
    simp_rw [syntheticObj_def]
    exact MeasureTheory.integral_finsetSum Finset.univ fun b _ ↦ hint K b
  have h0 : ∀ b : Fin 6, ∫ ω, (1 - if x 0 ω b then (1 : ℝ) else 0) ∂P = 1 := fun b ↦ by
    have hconst : (fun ω ↦ (1 - if x 0 ω b then (1 : ℝ) else 0)) = fun _ ↦ (1 : ℝ) := by
      ext ω; simp [hx0 ω b]
    rw [hconst, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  rw [hobj_int, div_eq_mul_inv, mul_comm, one_div]
  refine congrArg ((6 : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun b _ ↦ ?_)
  exact block_survival_pow_eq (blockCoverage (fun i b' ↦ syntheticEta i b' h) p)
    (fun k b' ↦ ∫ ω, (1 - if x k ω b' then (1 : ℝ) else 0) ∂P) h0 hrec K b

/-- Worst-block expected remaining loss identity $\max_{b \in B} (1 - a_b)^K = (1 - a)^K$
(`eq:exact`). -/
theorem max_one_sub_blockCoverage_pow_eq {I B : Type*} [Fintype I] [Fintype B] [Nonempty B]
    [DecidableEq I] [DecidableEq B] {η : I → B → ℝ} {p : Matching I B → ℝ}
    (hp : IsProbDist p) (hη : ∀ i b, η i b ∈ Set.Icc (0 : ℝ) 1) (K : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (fun b ↦ (1 - blockCoverage η p b) ^ K) =
      (1 - minCoverage η p) ^ K := by
  refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
  · exact pow_le_pow_left₀ (sub_nonneg.mpr (blockCoverage_le_one hp hη b))
      (sub_le_sub_left (minCoverage_le η p b) 1) K
  · rw [minCoverage_def]
    obtain ⟨b₀, _, hb₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (blockCoverage η p)
    rw [hb₀]
    exact Finset.le_sup' (fun b ↦ (1 - blockCoverage η p b) ^ K) (Finset.mem_univ b₀)

/-- Exact worst-block round horizon (`app:synthetic`): for $a \in (0, 1)$ and $\varepsilon > 0$,
$K \ge \lceil \log \varepsilon / \log(1 - a) \rceil$ implies $(1 - a)^K \le \varepsilon$. -/
theorem worst_block_round_horizon_le {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε0 : 0 < ε) {K : ℕ}
    (hK : Nat.ceil (Real.log ε / Real.log (1 - a)) ≤ K) :
    (1 - a) ^ K ≤ ε := by
  have h1ma_pos : 0 < 1 - a := sub_pos.mpr ha1
  have h1ma_lt : 1 - a < 1 := sub_lt_self 1 ha0
  have hlog_neg : Real.log (1 - a) < 0 := Real.log_neg h1ma_pos h1ma_lt
  have hceil : Real.log ε / Real.log (1 - a) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hK)
  have hmul : (K : ℝ) * Real.log (1 - a) ≤ Real.log ε := by
    have h1 := mul_le_mul_of_nonpos_right hceil hlog_neg.le
    rwa [div_mul_cancel₀ _ hlog_neg.ne] at h1
  have hlog_pow : Real.log ((1 - a) ^ K) ≤ Real.log ε := by
    rwa [Real.log_pow]
  exact (Real.log_le_log_iff (pow_pos h1ma_pos K) hε0).mp hlog_pow

end SyntheticSixBlock

end Papers.arxiv_2610_30074
