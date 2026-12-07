module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Baumeister, Paul Eichler, Swen Jacobs,
   Mouhammad Sakr, Marcus Völp, "Parameterized Verification of Round-based Distributed
   Algorithms via Extended Threshold Automata", arXiv:2406.19880,
   https://arxiv.org/abs/2406.19880. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2406_19880.CoverabilityAlgorithm
public import Papers.arxiv_2406_19880.ReachabilityAlgorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples, Joint Non-Vacuity Witnesses, and Formalization Note Counterexamples

This module formalizes:
1. The Simple Voting threshold automaton (Figure 1, Examples 1–4, `main.tex` lines 478–645),
   serving simultaneously as a faithful formalization of the paper's worked examples and as an
   unconditional, non-degenerate joint non-vacuity witness satisfying all standing hypotheses of
   our main theorems (`CoversTA`, `UnitSeparated`, `UnitUpdates`, `IsMonotone`,
   `ControlFlowAcyclic`, `NonSelfDisabling`).
2. Explicit, standard-Lean-axioms counterexample theorems documenting every sharp repair in
   `## Formalization Notes` (`README.md`):
   - `counterexample_unseparated_rational_thresholds` (Lemmas 1–2 without `UnitSeparated`)
   - `counterexample_literal_concretize_reset_sub` (Section 4 pre-last guard with resets)
   - `counterexample_literal_basisTrans_mem_absTrans` (Section 5.2 `BasisTrans ⊆ T̄` slip)
   - `counterexample_lem_zcsacs_i0_guard` (Lemma 6 `⇒` without `NonSelfDisabling`)
   - `counterexample_paramCC_monotone_cycle` & `counterexample_paramMC_monotone_cycle`
     (Theorems 1–2 unbounded BFS non-termination on safe monotone TAs)
   - `counterexample_monotone_cycle_unfolding_needed` (Theorem 1 proof sketch L1198 requiring
     multiple cycle unfoldings even with zero upper guards)

## Main definitions

* `simpleVotingTA`, `simpleVotingDomain`, `simpleVotingN`: The Simple Voting TA (Figure 1).

## Main results

* `simpleVoting_example2_path`, `simpleVoting_example4_path`: Worked concrete and abstract paths.
* `simpleVoting_joint_witness`: Joint non-vacuity witness + both reachability and mutual-exclusion
  safety properties on Simple Voting.
* `counterexample_unseparated_rational_thresholds`, `counterexample_literal_concretize_reset_sub`,
  `counterexample_literal_basisTrans_mem_absTrans`, `counterexample_lem_zcsacs_i0_guard`,
  `counterexample_paramCC_monotone_cycle`, `counterexample_paramMC_monotone_cycle`,
  `counterexample_monotone_cycle_unfolding_needed`.
-/

public section

namespace Papers.arxiv_2406_19880

/-! ### Part 1: Simple Voting Threshold Automaton (Figure 1, Examples 1–4) -/

/-- Locations of Simple Voting: `0 = v₀`, `1 = v₁`, `2 = Wait`, `3 = d₀`, `4 = d₁`. -/
abbrev SimpleVotingLoc := Fin 5

/-- Shared variables of Simple Voting: `0 = x₀`, `1 = x₁`. -/
abbrev SimpleVotingVar := Fin 2

/-- Parameters of Simple Voting: `0 = n`, `1 = t`, `2 = f`. -/
abbrev SimpleVotingParam := Fin 3

/-- Number of modeled processes `N(n, t, f) = n - f` (Example 2, line 551). -/
@[expose]
def simpleVotingN (p : SimpleVotingParam → ℕ) : ℕ := p 0 - p 2

/-- Threshold `n - t` occurring in rules `r₂` and `r₃` of Figure 1. -/
@[expose]
def svThreshNMinusT : Threshold SimpleVotingParam :=
  ⟨0, fun i => if i = 0 then 1 else if i = 1 then -1 else 0⟩

/-- Threshold `t` occurring in the abstract domain of Example 3 (`main.tex` line 585). -/
@[expose]
def svThreshT : Threshold SimpleVotingParam :=
  ⟨0, fun i => if i = 1 then 1 else 0⟩

/-- Rule `r₀ : v₀ → Wait, x₀++` (Figure 1). -/
@[expose]
def svR0 : Rule SimpleVotingLoc SimpleVotingVar SimpleVotingParam where
  fromLoc := 0
  toLoc := 2
  guard := []
  update x := if x = 0 then 1 else 0
  resets := ∅

/-- Rule `r₁ : v₁ → Wait, x₁++` (Figure 1). -/
@[expose]
def svR1 : Rule SimpleVotingLoc SimpleVotingVar SimpleVotingParam where
  fromLoc := 1
  toLoc := 2
  guard := []
  update x := if x = 1 then 1 else 0
  resets := ∅

/-- Rule `r₂ : Wait → d₀, x₀ ≥ n - t` (Figure 1). -/
@[expose]
def svR2 : Rule SimpleVotingLoc SimpleVotingVar SimpleVotingParam where
  fromLoc := 2
  toLoc := 3
  guard := [.lower svThreshNMinusT 0]
  update _ := 0
  resets := ∅

/-- Rule `r₃ : Wait → d₁, x₁ ≥ n - t` (Figure 1). -/
@[expose]
def svR3 : Rule SimpleVotingLoc SimpleVotingVar SimpleVotingParam where
  fromLoc := 2
  toLoc := 4
  guard := [.lower svThreshNMinusT 1]
  update _ := 0
  resets := ∅

/-- Resilience condition `n > 3t ∧ t ≥ f` of Example 2 (`main.tex` line 551). -/
@[expose]
def simpleVotingRC_ex2 : LIAFormula SimpleVotingParam :=
  .and
    (.lt ⟨0, fun i => if i = 1 then 3 else 0⟩ ⟨0, fun i => if i = 0 then 1 else 0⟩)
    (.le ⟨0, fun i => if i = 2 then 1 else 0⟩ ⟨0, fun i => if i = 1 then 1 else 0⟩)

/-- Resilience condition `n > 3t ∧ t ≥ f ∧ f > 1` of Example 3 (`main.tex` line 584). -/
@[expose]
def simpleVotingRC : LIAFormula SimpleVotingParam :=
  .and simpleVotingRC_ex2
    (.lt ⟨1, fun _ => 0⟩ ⟨0, fun i => if i = 2 then 1 else 0⟩)

/-- Simple Voting TA with Example 2 resilience condition (`main.tex` line 551). -/
@[expose]
def simpleVotingTA_ex2 : ThresholdAutomaton SimpleVotingLoc SimpleVotingVar SimpleVotingParam where
  initLocs := {0, 1}
  rules := {svR0, svR1, svR2, svR3}
  resilience := simpleVotingRC_ex2

/-- Simple Voting TA with Example 3 resilience condition (`main.tex` line 584). -/
@[expose]
def simpleVotingTA : ThresholdAutomaton SimpleVotingLoc SimpleVotingVar SimpleVotingParam where
  initLocs := {0, 1}
  rules := {svR0, svR1, svR2, svR3}
  resilience := simpleVotingRC

/-- Threshold domain `𝒟 = {I₀, I₁, I₂, I₃}` induced by `{0, 1, t, n - t}` (Example 3, line 585). -/
@[expose]
def simpleVotingDomain : ThresholdDomain SimpleVotingParam 2 where
  thresh
    | 0 => Threshold.zero
    | 1 => Threshold.one
    | 2 => svThreshT
    | 3 => svThreshNMinusT
  thresh_zero := rfl
  thresh_one := rfl

private lemma sv_rc_ex2_iff (p : SimpleVotingParam → ℕ) :
    simpleVotingRC_ex2.eval p ↔ 3 * p 1 < p 0 ∧ p 2 ≤ p 1 := by
  simp [simpleVotingRC_ex2, LIAFormula.eval_and]
  omega

private lemma sv_rc_iff (p : SimpleVotingParam → ℕ) :
    simpleVotingRC.eval p ↔ 3 * p 1 < p 0 ∧ p 2 ≤ p 1 ∧ 1 < p 2 := by
  simp [simpleVotingRC, LIAFormula.eval_and, sv_rc_ex2_iff]
  omega

private lemma sv_eval_t (p : SimpleVotingParam → ℕ) :
    svThreshT.eval p = (p 1 : ℚ) := by
  simp [svThreshT]

private lemma sv_eval_n_minus_t (p : SimpleVotingParam → ℕ) :
    svThreshNMinusT.eval p = (p 0 : ℚ) - (p 1 : ℚ) := by
  simp [svThreshNMinusT, Fin.sum_univ_three]
  ring

/-- **Example 2 (`main.tex` lines 550–554)**: the 5-step concrete path
`[(4,0,0,0,0),(0,0)] →_{r₀} ... →_{r₀} [(0,0,4,0,0),(4,0)] →_{r₂} [(0,0,3,1,0),(4,0)]`
is a valid execution of `CS(simpleVotingTA_ex2)` at `(n, t, f) = (4, 0, 0)`. -/
theorem simpleVoting_example2_path :
    let p : SimpleVotingParam → ℕ := ![4, 0, 0]
    let σ₀ : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam :=
      ⟨![4, 0, 0, 0, 0], ![0, 0], p⟩
    let σ₁ : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam :=
      ⟨![3, 0, 1, 0, 0], ![1, 0], p⟩
    let σ₂ : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam :=
      ⟨![2, 0, 2, 0, 0], ![2, 0], p⟩
    let σ₃ : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam :=
      ⟨![1, 0, 3, 0, 0], ![3, 0], p⟩
    let σ₄ : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam :=
      ⟨![0, 0, 4, 0, 0], ![4, 0], p⟩
    let σ₅ : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam :=
      ⟨![0, 0, 3, 1, 0], ![4, 0], p⟩
    CSPath simpleVotingTA_ex2 simpleVotingN σ₀ [svR0, svR0, svR0, svR0, svR2] σ₅
      [σ₀, σ₁, σ₂, σ₃, σ₄, σ₅] := by
  intro p σ₀ σ₁ σ₂ σ₃ σ₄ σ₅
  have hadm : simpleVotingTA_ex2.Admissible p := by
    change simpleVotingRC_ex2.eval p
    rw [sv_rc_ex2_iff]; decide
  have hinit : IsInitialConfig simpleVotingTA_ex2 simpleVotingN σ₀ := by
    refine isInitialConfig_iff.mpr ⟨hadm, ?_, ?_, ?_⟩
    · intro x; fin_cases x <;> rfl
    · simp [σ₀, simpleVotingTA_ex2, simpleVotingN, p]
    · intro l hl; fin_cases l <;> simp_all [σ₀, simpleVotingTA_ex2]
  have htr01 : (counterSystem simpleVotingTA_ex2).Tr σ₀ svR0 σ₁ := by
    refine counterSystem_tr_iff.mpr ⟨hadm, by simp [simpleVotingTA_ex2], rfl, ?_, ?_, ?_⟩
    · refine counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩
    · intro a ha; simp [svR0] at ha
    · intro x; fin_cases x <;> simp [σ₀, σ₁, svR0]
  have htr12 : (counterSystem simpleVotingTA_ex2).Tr σ₁ svR0 σ₂ := by
    refine counterSystem_tr_iff.mpr ⟨hadm, by simp [simpleVotingTA_ex2], rfl, ?_, ?_, ?_⟩
    · refine counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩
    · intro a ha; simp [svR0] at ha
    · intro x; fin_cases x <;> simp [σ₁, σ₂, svR0]
  have htr23 : (counterSystem simpleVotingTA_ex2).Tr σ₂ svR0 σ₃ := by
    refine counterSystem_tr_iff.mpr ⟨hadm, by simp [simpleVotingTA_ex2], rfl, ?_, ?_, ?_⟩
    · refine counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩
    · intro a ha; simp [svR0] at ha
    · intro x; fin_cases x <;> simp [σ₂, σ₃, svR0]
  have htr34 : (counterSystem simpleVotingTA_ex2).Tr σ₃ svR0 σ₄ := by
    refine counterSystem_tr_iff.mpr ⟨hadm, by simp [simpleVotingTA_ex2], rfl, ?_, ?_, ?_⟩
    · refine counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩
    · intro a ha; simp [svR0] at ha
    · intro x; fin_cases x <;> simp [σ₃, σ₄, svR0]
  have htr45 : (counterSystem simpleVotingTA_ex2).Tr σ₄ svR2 σ₅ := by
    refine counterSystem_tr_iff.mpr ⟨hadm, by simp [simpleVotingTA_ex2], rfl, ?_, ?_, ?_⟩
    · refine counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩
    · intro a ha
      simp only [svR2, List.mem_singleton] at ha
      subst ha
      simp only [GuardAtom.eval_lower, sv_eval_n_minus_t, σ₄, p]
      norm_num
    · intro x; fin_cases x <;> simp [σ₄, σ₅, svR2]
  exact csPath_iff.mpr ⟨hinit,
    .stepL htr01 (.stepL htr12 (.stepL htr23 (.stepL htr34 (.stepL htr45 (.refl σ₅)))))⟩

/-- **Example 4 (`ex:path`, `main.tex` lines 639–644)**: the 4-step abstract path
`[(4,0,0,0,0),(I₀,I₀)] →_{r̄₀} [(3,0,1,0,0),(I₁,I₀)] →_{r̄₀} [(2,0,2,0,0),(I₂,I₀)]`
`→_{r̄₀} [(1,0,3,0,0),(I₃,I₀)] →_{r̄₂} [(1,0,2,1,0),(I₃,I₀)]` is a valid path in `ACS(Ā)`. -/
theorem simpleVoting_example4_path :
    let Abar := simpleVotingTA.toAbsTA simpleVotingDomain
    let r0 := simpleVotingDomain.absRule svR0
    let r2 := simpleVotingDomain.absRule svR2
    let a₀ : AbsConfig SimpleVotingLoc SimpleVotingVar 2 := ⟨![4, 0, 0, 0, 0], ![0, 0]⟩
    let a₁ : AbsConfig SimpleVotingLoc SimpleVotingVar 2 := ⟨![3, 0, 1, 0, 0], ![1, 0]⟩
    let a₂ : AbsConfig SimpleVotingLoc SimpleVotingVar 2 := ⟨![2, 0, 2, 0, 0], ![2, 0]⟩
    let a₃ : AbsConfig SimpleVotingLoc SimpleVotingVar 2 := ⟨![1, 0, 3, 0, 0], ![3, 0]⟩
    let a₄ : AbsConfig SimpleVotingLoc SimpleVotingVar 2 := ⟨![1, 0, 2, 1, 0], ![3, 0]⟩
    ACSPath Abar a₀ [r0, r0, r0, r2] a₄ [a₀, a₁, a₂, a₃, a₄] := by
  intro Abar r0 r2 a₀ a₁ a₂ a₃ a₄
  have hinit : IsInitialAbsConfig Abar a₀ := by
    refine ⟨fun x => by fin_cases x <;> rfl, fun l hl => ?_⟩
    fin_cases l <;> simp_all [a₀, Abar, simpleVotingTA]
  have hr0_mem : r0 ∈ Abar.rules :=
    Finset.mem_image_of_mem _ (by simp [simpleVotingTA])
  have hr2_mem : r2 ∈ Abar.rules :=
    Finset.mem_image_of_mem _ (by simp [simpleVotingTA])
  have htr01 : (absCounterSystem Abar).Tr a₀ r0 a₁ := by
    refine absCounterSystem_tr_iff.mpr ⟨hr0_mem, ?_, ?_, ?_⟩
    · exact counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩
    · intro a ha; simp [r0, svR0] at ha
    · intro x; fin_cases x <;> decide
  have htr12 : (absCounterSystem Abar).Tr a₁ r0 a₂ := by
    refine absCounterSystem_tr_iff.mpr ⟨hr0_mem, ?_, ?_, ?_⟩
    · exact counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩
    · intro a ha; simp [r0, svR0] at ha
    · intro x; fin_cases x <;> decide
  have htr23 : (absCounterSystem Abar).Tr a₂ r0 a₃ := by
    refine absCounterSystem_tr_iff.mpr ⟨hr0_mem, ?_, ?_, ?_⟩
    · exact counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩
    · intro a ha; simp [r0, svR0] at ha
    · intro x; fin_cases x <;> decide
  have hidx_nmt : simpleVotingDomain.indexOf svThreshNMinusT = 3 := by
    have hneq0 : simpleVotingDomain.thresh 0 ≠ svThreshNMinusT := by
      intro h; have := congrArg (fun θ => θ.coeff 0) h
      norm_num [simpleVotingDomain, svThreshNMinusT] at this
    have hneq1 : simpleVotingDomain.thresh 1 ≠ svThreshNMinusT := by
      intro h; have := congrArg (fun θ => θ.coeff 0) h
      norm_num [simpleVotingDomain, svThreshNMinusT] at this
    have hneq2 : simpleVotingDomain.thresh 2 ≠ svThreshNMinusT := by
      intro h; have := congrArg (fun θ => θ.coeff 0) h
      norm_num [simpleVotingDomain, svThreshT, svThreshNMinusT] at this
    have h3 := simpleVotingDomain.thresh_indexOf
      (⟨3, rfl⟩ : ∃ j, simpleVotingDomain.thresh j = svThreshNMinusT)
    generalize h : simpleVotingDomain.indexOf svThreshNMinusT = idx at h3 ⊢
    fin_cases idx
    · exact absurd h3 hneq0
    · exact absurd h3 hneq1
    · exact absurd h3 hneq2
    · rfl
  have htr34 : (absCounterSystem Abar).Tr a₃ r2 a₄ := by
    refine absCounterSystem_tr_iff.mpr ⟨hr2_mem, ?_, ?_, ?_⟩
    · exact counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩
    · intro a ha
      simp only [r2, ThresholdDomain.absRule_guard, svR2, ThresholdDomain.absGuard_cons,
        ThresholdDomain.absGuard_nil, List.mem_singleton] at ha
      subst ha
      simp only [ThresholdDomain.absGuardAtom_lower, AbsGuardAtom.eval_lower, hidx_nmt, a₃]
      decide
    · intro x; fin_cases x <;> decide
  exact acsPath_iff.mpr ⟨hinit,
    .stepL htr01 (.stepL htr12 (.stepL htr23 (.stepL htr34 (.refl a₄))))⟩

/-- **Joint Non-Vacuity Witness (Simple Voting, Figure 1)**: the 5-location, 2-shared-variable,
3-parameter Simple Voting TA and its 4-interval threshold domain `{0, 1, t, n - t}` simultaneously
satisfy every standing hypothesis of our main theorems (`CoversTA`, `UnitSeparated`,
`UnitUpdates`, `IsMonotone`, `ControlFlowAcyclic`, `NonSelfDisabling`), admit concrete reachable
decisions (`d₀`), and enforce mutual-exclusion safety (`¬ CSSatisfiesCover ... {d₀, d₁}`). -/
theorem simpleVoting_joint_witness :
    simpleVotingDomain.CoversTA simpleVotingTA ∧
    simpleVotingDomain.UnitSeparated simpleVotingTA.resilience ∧
    simpleVotingTA.UnitUpdates ∧
    simpleVotingTA.IsMonotone ∧
    simpleVotingTA.ControlFlowAcyclic ∧
    NonSelfDisabling (simpleVotingTA.toAbsTA simpleVotingDomain) ∧
    CSSatisfiesReach simpleVotingTA simpleVotingN ⟨∅, {3}⟩ ∧
    ¬ CSSatisfiesCover simpleVotingTA simpleVotingN {3, 4} := by
  have hcov : simpleVotingDomain.CoversTA simpleVotingTA := by
    rw [ThresholdDomain.coversTA_iff]
    intro r hr a ha
    simp only [simpleVotingTA, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp [svR0] at ha
    · simp [svR1] at ha
    · simp only [svR2, List.mem_singleton] at ha; subst ha; exact ⟨3, rfl⟩
    · simp only [svR3, List.mem_singleton] at ha; subst ha; exact ⟨3, rfl⟩
  have hsep : simpleVotingDomain.UnitSeparated simpleVotingTA.resilience := by
    rw [ThresholdDomain.unitSeparated_iff]
    intro p hp i
    obtain ⟨h3t, hft, hf1⟩ := (sv_rc_iff p).mp hp
    fin_cases i
    · simp [simpleVotingDomain]
    · simp only [Fin.mk_one, Fin.castSucc_one, Fin.succ_one_eq_two, simpleVotingDomain,
        Threshold.eval_one, sv_eval_t]
      have : (2 : ℚ) ≤ (p 1 : ℚ) := by exact_mod_cast (by omega : 2 ≤ p 1)
      linarith
    · change svThreshT.eval p + 1 ≤ svThreshNMinusT.eval p
      rw [sv_eval_t, sv_eval_n_minus_t]
      have : (2 * p 1 + 1 : ℚ) ≤ (p 0 : ℚ) := by exact_mod_cast (by omega : 2 * p 1 + 1 ≤ p 0)
      linarith
  have hunit : simpleVotingTA.UnitUpdates := by
    rw [ThresholdAutomaton.unitUpdates_iff]
    intro r hr x
    simp only [simpleVotingTA, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> fin_cases x <;> simp [svR0, svR1, svR2, svR3]
  have hmono : simpleVotingTA.IsMonotone := by
    rw [ThresholdAutomaton.isMonotone_iff]
    intro r hr
    simp only [simpleVotingTA, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨fun x => by fin_cases x <;> simp [svR0], rfl⟩
    · exact ⟨fun x => by fin_cases x <;> simp [svR1], rfl⟩
    · exact ⟨fun x => by fin_cases x <;> simp [svR2], rfl⟩
    · exact ⟨fun x => by fin_cases x <;> simp [svR3], rfl⟩
  have hacyc : simpleVotingTA.ControlFlowAcyclic := by
    rw [ThresholdAutomaton.controlFlowAcyclic_iff]
    have hedge_lt : ∀ l₁ l₂ : SimpleVotingLoc,
        simpleVotingTA.ControlFlowEdge l₁ l₂ → l₁.val < l₂.val := by
      intro l₁ l₂ h
      obtain ⟨r, hr, rfl, rfl⟩ := ThresholdAutomaton.controlFlowEdge_iff.mp h
      simp only [simpleVotingTA, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide
    have htg_lt : ∀ l₁ l₂ : SimpleVotingLoc,
        Relation.TransGen simpleVotingTA.ControlFlowEdge l₁ l₂ → l₁.val < l₂.val := by
      intro l₁ l₂ htg
      induction htg with
      | single h => exact hedge_lt _ _ h
      | tail _ h ih => exact lt_trans ih (hedge_lt _ _ h)
    exact ⟨fun l h => lt_irrefl _ (htg_lt l l h)⟩
  have hnsd : NonSelfDisabling (simpleVotingTA.toAbsTA simpleVotingDomain) := by
    rw [nonSelfDisabling_iff]
    intro r hr
    obtain ⟨cr, hcr, rfl⟩ := Finset.mem_image.mp hr
    simp only [simpleVotingTA, Finset.mem_insert, Finset.mem_singleton] at hcr
    rcases hcr with rfl | rfl | rfl | rfl
    · exact ⟨fun _ _ _ hm => by simp [svR0] at hm,
        fun _ hx => absurd hx (Finset.notMem_empty _)⟩
    · exact ⟨fun _ _ _ hm => by simp [svR1] at hm,
        fun _ hx => absurd hx (Finset.notMem_empty _)⟩
    · exact ⟨fun _ hup _ _ => by simp [svR2] at hup,
        fun _ hx => absurd hx (Finset.notMem_empty _)⟩
    · exact ⟨fun _ hup _ _ => by simp [svR3] at hup,
        fun _ hx => absurd hx (Finset.notMem_empty _)⟩
  -- Witness reachability of `d₀` at `(n, t, f) = (7, 2, 2)` (`N = 5`, `n - t = 5`).
  have hreach_d0 : CSSatisfiesReach simpleVotingTA simpleVotingN ⟨∅, {3}⟩ := by
    let p : SimpleVotingParam → ℕ := ![7, 2, 2]
    have hadm : simpleVotingTA.Admissible p := by
      change simpleVotingRC.eval p
      rw [sv_rc_iff]; decide
    let σ₀ : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam :=
      ⟨![5, 0, 0, 0, 0], ![0, 0], p⟩
    let σ₁ : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam :=
      ⟨![4, 0, 1, 0, 0], ![1, 0], p⟩
    let σ₂ : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam :=
      ⟨![3, 0, 2, 0, 0], ![2, 0], p⟩
    let σ₃ : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam :=
      ⟨![2, 0, 3, 0, 0], ![3, 0], p⟩
    let σ₄ : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam :=
      ⟨![1, 0, 4, 0, 0], ![4, 0], p⟩
    let σ₅ : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam :=
      ⟨![0, 0, 5, 0, 0], ![5, 0], p⟩
    let σ₆ : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam :=
      ⟨![0, 0, 4, 1, 0], ![5, 0], p⟩
    have hinit : IsInitialConfig simpleVotingTA simpleVotingN σ₀ := by
      refine isInitialConfig_iff.mpr ⟨hadm, fun x => by fin_cases x <;> rfl,
        by simp [σ₀, simpleVotingTA, simpleVotingN, p],
        fun l hl => by fin_cases l <;> simp_all [σ₀, simpleVotingTA]⟩
    have mkR0 : ∀ (s s' : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam),
        s.p = p → s'.p = p → counterStep s.k s'.k 0 2 →
        (∀ x : SimpleVotingVar, (s'.g x : ℤ) = (s.g x : ℤ) + svR0.update x) →
        (counterSystem simpleVotingTA).Tr s svR0 s' := fun s s' hp hp' hck hg =>
      counterSystem_tr_iff.mpr ⟨hp ▸ hadm, by simp [simpleVotingTA], hp'.trans hp.symm, hck,
        fun _ ha => by simp [svR0] at ha,
        fun x => ⟨fun hx => absurd hx (Finset.notMem_empty _), fun _ => hg x⟩⟩
    have htr01 : (counterSystem simpleVotingTA).Tr σ₀ svR0 σ₁ :=
      mkR0 σ₀ σ₁ rfl rfl (counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩)
        (fun x => by fin_cases x <;> decide)
    have htr12 : (counterSystem simpleVotingTA).Tr σ₁ svR0 σ₂ :=
      mkR0 σ₁ σ₂ rfl rfl (counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩)
        (fun x => by fin_cases x <;> decide)
    have htr23 : (counterSystem simpleVotingTA).Tr σ₂ svR0 σ₃ :=
      mkR0 σ₂ σ₃ rfl rfl (counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩)
        (fun x => by fin_cases x <;> decide)
    have htr34 : (counterSystem simpleVotingTA).Tr σ₃ svR0 σ₄ :=
      mkR0 σ₃ σ₄ rfl rfl (counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩)
        (fun x => by fin_cases x <;> decide)
    have htr45 : (counterSystem simpleVotingTA).Tr σ₄ svR0 σ₅ :=
      mkR0 σ₄ σ₅ rfl rfl (counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩)
        (fun x => by fin_cases x <;> decide)
    have htr56 : (counterSystem simpleVotingTA).Tr σ₅ svR2 σ₆ := by
      refine counterSystem_tr_iff.mpr ⟨hadm, by simp [simpleVotingTA], rfl,
        counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩, ?_,
        fun x => ⟨fun hx => absurd hx (Finset.notMem_empty _),
          fun _ => by fin_cases x <;> decide⟩⟩
      intro a ha
      simp only [svR2, List.mem_singleton] at ha; subst ha
      simp only [GuardAtom.eval_lower, sv_eval_n_minus_t, σ₅, p]; norm_num
    refine csSatisfiesReach_iff.mpr ⟨σ₆, reachableCS_iff.mpr
      ⟨σ₀, [svR0, svR0, svR0, svR0, svR0, svR2], hinit,
        .stepL htr01 (.stepL htr12 (.stepL htr23
          (.stepL htr34 (.stepL htr45 (.stepL htr56 .refl)))))⟩,
      satisfiesReach_iff.mpr ⟨fun _ h => absurd h (Finset.notMem_empty _),
        fun l hl => by simp only [Finset.mem_singleton] at hl; subst hl; decide⟩⟩
  -- Prove mutual-exclusion safety: `d₀` and `d₁` can never be simultaneously occupied.
  have hsafe : ¬ CSSatisfiesCover simpleVotingTA simpleVotingN {3, 4} := by
    intro hcov_bad
    obtain ⟨σ, hreach, hsat⟩ := csSatisfiesCover_iff.mp hcov_bad
    obtain ⟨σ₀, rs, hinit, hmtr⟩ := reachableCS_iff.mp hreach
    -- Invariant along any execution:
    -- `k(0) + k(1) + g(0) + g(1) = N(p)` and if `k(3) > 0` then `g(0) ≥ n - t`
    -- and if `k(4) > 0` then `g(1) ≥ n - t`.
    have hinv : ∀ {s₁ s₂ : Config SimpleVotingLoc SimpleVotingVar SimpleVotingParam}
        {rs' : List (Rule SimpleVotingLoc SimpleVotingVar SimpleVotingParam)},
        (counterSystem simpleVotingTA).MTr s₁ rs' s₂ →
        simpleVotingTA.Admissible s₁.p →
        s₁.k 0 + s₁.k 1 + s₁.g 0 + s₁.g 1 = simpleVotingN s₁.p →
        (0 < s₁.k 3 → s₁.p 0 - s₁.p 1 ≤ s₁.g 0) →
        (0 < s₁.k 4 → s₁.p 0 - s₁.p 1 ≤ s₁.g 1) →
        s₂.k 0 + s₂.k 1 + s₂.g 0 + s₂.g 1 = simpleVotingN s₂.p ∧
        (0 < s₂.k 3 → s₂.p 0 - s₂.p 1 ≤ s₂.g 0) ∧
        (0 < s₂.k 4 → s₂.p 0 - s₂.p 1 ≤ s₂.g 1) := by
      intro s₁ s₂ rs' h
      induction h with
      | refl => intro _ h1 h2 h3; exact ⟨h1, h2, h3⟩
      | @stepL a r b rs'' c htr _ ih =>
        intro ha_adm hsum hd0 hd1
        obtain ⟨_, hrmem, hp, hck, hguard, hsh⟩ := counterSystem_tr_iff.mp htr
        obtain ⟨_, hkeq⟩ := counterStep_iff.mp hck
        have hk0 := hkeq 0; have hk1 := hkeq 1; have hk3 := hkeq 3; have hk4 := hkeq 4
        have ha_rc := (sv_rc_iff a.p).mp ha_adm
        simp only [simpleVotingTA, Finset.mem_insert, Finset.mem_singleton] at hrmem
        rcases hrmem with rfl | rfl | rfl | rfl
        · have hg0 := (hsh 0).2 (Finset.notMem_empty _)
          have hg1 := (hsh 1).2 (Finset.notMem_empty _)
          simp only [svR0, Fin.reduceEq, ↓reduceIte, add_zero] at hk0 hk1 hk3 hk4 hg0 hg1
          refine ih (hp ▸ ha_adm) (by rw [hp]; omega)
            (fun h => by rw [hp]; have := hd0 (by omega); omega)
            (fun h => by rw [hp]; have := hd1 (by omega); omega)
        · have hg0 := (hsh 0).2 (Finset.notMem_empty _)
          have hg1 := (hsh 1).2 (Finset.notMem_empty _)
          simp only [svR1, Fin.reduceEq, ↓reduceIte, add_zero] at hk0 hk1 hk3 hk4 hg0 hg1
          refine ih (hp ▸ ha_adm) (by rw [hp]; omega)
            (fun h => by rw [hp]; have := hd0 (by omega); omega)
            (fun h => by rw [hp]; have := hd1 (by omega); omega)
        · have hg0 := (hsh 0).2 (Finset.notMem_empty _)
          have hg1 := (hsh 1).2 (Finset.notMem_empty _)
          have hg_r2 := hguard (.lower svThreshNMinusT 0) (by simp [svR2])
          simp only [GuardAtom.eval_lower, sv_eval_n_minus_t] at hg_r2
          have hg0_ge : a.p 0 - a.p 1 ≤ a.g 0 := by
            have hcast : ((a.p 0 - a.p 1 : ℕ) : ℚ) = (a.p 0 : ℚ) - (a.p 1 : ℚ) := by
              rw [Nat.cast_sub (by omega)]
            have : ((a.p 0 - a.p 1 : ℕ) : ℚ) ≤ (a.g 0 : ℚ) := by linarith
            exact_mod_cast this
          simp only [svR2, Fin.reduceEq, ↓reduceIte, add_zero] at hk0 hk1 hk3 hk4 hg0 hg1
          refine ih (hp ▸ ha_adm) (by rw [hp]; omega) (fun _ => by rw [hp]; omega)
            (fun h => by rw [hp]; have := hd1 (by omega); omega)
        · have hg0 := (hsh 0).2 (Finset.notMem_empty _)
          have hg1 := (hsh 1).2 (Finset.notMem_empty _)
          have hg_r3 := hguard (.lower svThreshNMinusT 1) (by simp [svR3])
          simp only [GuardAtom.eval_lower, sv_eval_n_minus_t] at hg_r3
          have hg1_ge : a.p 0 - a.p 1 ≤ a.g 1 := by
            have hcast : ((a.p 0 - a.p 1 : ℕ) : ℚ) = (a.p 0 : ℚ) - (a.p 1 : ℚ) := by
              rw [Nat.cast_sub (by omega)]
            have : ((a.p 0 - a.p 1 : ℕ) : ℚ) ≤ (a.g 1 : ℚ) := by linarith
            exact_mod_cast this
          simp only [svR3, Fin.reduceEq, ↓reduceIte, add_zero] at hk0 hk1 hk3 hk4 hg0 hg1
          refine ih (hp ▸ ha_adm) (by rw [hp]; omega)
            (fun h => by rw [hp]; have := hd0 (by omega); omega) (fun _ => by rw [hp]; omega)
    have hinit' := isInitialConfig_iff.mp hinit
    have hsum0 : σ₀.k 0 + σ₀.k 1 + σ₀.g 0 + σ₀.g 1 = simpleVotingN σ₀.p := by
      have htot := hinit'.2.2.1
      simp only [simpleVotingTA, Finset.sum_pair (by decide : (0 : SimpleVotingLoc) ≠ 1)] at htot
      rw [hinit'.2.1 0, hinit'.2.1 1]; omega
    have h30 : σ₀.k 3 = 0 := hinit'.2.2.2 3 (by decide)
    have h40 : σ₀.k 4 = 0 := hinit'.2.2.2 4 (by decide)
    obtain ⟨hsum, hd0, hd1⟩ := hinv hmtr hinit'.1 hsum0 (fun h => by omega) (fun h => by omega)
    have hpos3 : 0 < σ.k 3 := (satisfiesCover_iff.mp hsat) 3 (by decide)
    have hpos4 : 0 < σ.k 4 := (satisfiesCover_iff.mp hsat) 4 (by decide)
    have hp_eq : σ.p = σ₀.p := counterSystem_mtr_p_eq hmtr
    have hrc := (sv_rc_iff σ.p).mp (hp_eq ▸ hinit'.1)
    have hge0 := hd0 hpos3
    have hge1 := hd1 hpos4
    simp only [simpleVotingN] at hsum
    omega
  exact ⟨hcov, hsep, hunit, hmono, hacyc, hnsd, hreach_d0, hsafe⟩

/-! ### Part 2: Counterexamples for `## Formalization Notes` (All 6 Case-1 Repairs) -/

/-- **Formalization Note 1 (`lem:gen-cov-pathequiv` / `lem:reach-cov-pathequiv` without
`UnitSeparated`)**: with strictly ordered rational thresholds `0 < 1 < n/3 < n/2` at `n = 4`
(where interval `I₂ = [4/3, 2)` contains no natural number), `CS(A)` reaches `g = 2 ∈ I₃`, yet
every `ACS(Ā)` path reaching `I₃` must pass through `I₂` and is therefore spurious. -/
theorem counterexample_unseparated_rational_thresholds :
    let r : Rule (Fin 2) Unit Unit :=
      ⟨0, 1, [], fun _ => 1, ∅⟩
    let A : ThresholdAutomaton (Fin 2) Unit Unit :=
      { initLocs := {0}
        rules := {r}
        resilience := .eq ⟨0, fun _ => 1⟩ ⟨4, fun _ => 0⟩ }
    let N : (Unit → ℕ) → ℕ := fun p => p ()
    let D : ThresholdDomain Unit 2 :=
      { thresh
          | 0 => Threshold.zero
          | 1 => Threshold.one
          | 2 => ⟨0, fun _ => (1 : ℚ) / 3⟩
          | 3 => ⟨0, fun _ => (1 : ℚ) / 2⟩
        thresh_zero := rfl
        thresh_one := rfl }
    D.CoversTA A ∧
    D.StrictlyOrdered A.resilience ∧
    A.UnitUpdates ∧
    (∃ σ : Config (Fin 2) Unit Unit, ReachableCS A N σ ∧ (σ.toAbsConfig D).g () = 3) ∧
    (∀ σ₀ rs σₘ ss, ACSPath (A.toAbsTA D) σ₀ rs σₘ ss → σₘ.g () = 3 →
      ¬ IsNonSpuriousCover A N D rs (ss.map AbsConfig.g) σₘ.k) := by
  intro r A N D
  have hp4 : ∀ p : Unit → ℕ, A.Admissible p ↔ p () = 4 := by
    intro p
    rw [ThresholdAutomaton.admissible_iff]
    simp only [A, LIAFormula.eval_eq, LinearExpr.eval_mk,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, zero_add, one_mul,
      zero_mul, add_zero]
    change (p () : ℤ) = 4 ↔ p () = 4
    constructor <;> intro h <;> omega
  have hcov : D.CoversTA A := by
    rw [ThresholdDomain.coversTA_iff]
    intro r' hr' a ha
    simp only [A, Finset.mem_singleton] at hr'; subst hr'; simp [r] at ha
  have hord : D.StrictlyOrdered A.resilience := by
    rw [ThresholdDomain.strictlyOrdered_iff]
    intro p hp i j hij
    have hp' : p () = 4 := (hp4 p).mp hp
    fin_cases i <;> fin_cases j <;> simp_all [D] <;> norm_num
  have hunit : A.UnitUpdates := by
    rw [ThresholdAutomaton.unitUpdates_iff]
    intro r' hr' _
    simp only [A, Finset.mem_singleton] at hr'; subst hr'; right; right; rfl
  have hreach : ∃ σ : Config (Fin 2) Unit Unit, ReachableCS A N σ ∧ (σ.toAbsConfig D).g () = 3 := by
    let p : Unit → ℕ := fun _ => 4
    have hadm : A.Admissible p := (hp4 p).mpr rfl
    let σ₀ : Config (Fin 2) Unit Unit := ⟨![4, 0], fun _ => 0, p⟩
    let σ₁ : Config (Fin 2) Unit Unit := ⟨![3, 1], fun _ => 1, p⟩
    let σ₂ : Config (Fin 2) Unit Unit := ⟨![2, 2], fun _ => 2, p⟩
    have hinit : IsInitialConfig A N σ₀ := by
      refine isInitialConfig_iff.mpr ⟨hadm, fun _ => rfl, by simp [σ₀, A, N, p],
        fun l hl => by fin_cases l <;> simp_all [σ₀, A]⟩
    have htr01 : (counterSystem A).Tr σ₀ r σ₁ :=
      counterSystem_tr_iff.mpr ⟨hadm, Finset.mem_singleton_self _, rfl,
        counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩,
        fun _ ha => by simp [r] at ha,
        fun _ => ⟨fun hx => absurd hx (Finset.notMem_empty _), fun _ => rfl⟩⟩
    have htr12 : (counterSystem A).Tr σ₁ r σ₂ :=
      counterSystem_tr_iff.mpr ⟨hadm, Finset.mem_singleton_self _, rfl,
        counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩,
        fun _ ha => by simp [r] at ha,
        fun _ => ⟨fun hx => absurd hx (Finset.notMem_empty _), fun _ => rfl⟩⟩
    refine ⟨σ₂, reachableCS_iff.mpr ⟨σ₀, [r, r], hinit, .stepL htr01 (.stepL htr12 .refl)⟩, ?_⟩
    change D.abstractVal p 2 = 3
    refine (D.abstractVal_eq_iff hord hadm 2 3).mpr (ThresholdDomain.inInterval_iff.mpr ⟨?_, ?_⟩)
    · simp [D, p]; norm_num
    · intro h; exact absurd h (by decide)
  have hspurious : ∀ σ₀ rs σₘ ss, ACSPath (A.toAbsTA D) σ₀ rs σₘ ss → σₘ.g () = 3 →
      ¬ IsNonSpuriousCover A N D rs (ss.map AbsConfig.g) σₘ.k := by
    intro σ₀ rs σₘ ss hacs hg3 hns
    obtain ⟨hinit, hex⟩ := acsPath_iff.mp hacs
    obtain ⟨w, _⟩ := isNonSpuriousCover_iff.mp hns
    -- Every step in `ACS(Ā)` increases `g ()` by at most `1`, so any path from `0` to `3`
    -- visits some state with `g () = 2`.
    have hvisit2 : ∀ {u v : AbsConfig (Fin 2) Unit 2} {rs' : List (AbsRule (Fin 2) Unit 2)}
        {ss' : List (AbsConfig (Fin 2) Unit 2)},
        (absCounterSystem (A.toAbsTA D)).Execution u rs' v ss' →
        (u.g ()).val ≤ 2 → v.g () = 3 → ∃ s ∈ ss', s.g () = 2 := by
      intro u v rs' ss' hex'
      induction hex' with
      | refl s => intro hle h3; rw [h3] at hle; simp at hle
      | @stepL a b c ar rs'' ss'' htr _ ih =>
        intro ha2 hc3
        by_cases ha_eq2 : a.g () = 2
        · exact ⟨a, List.mem_cons_self .., ha_eq2⟩
        · obtain ⟨hrmem, _, _, hsh⟩ := absCounterSystem_tr_iff.mp htr
          obtain ⟨cr, hcr, rfl⟩ := Finset.mem_image.mp hrmem
          simp only [A, Finset.mem_singleton] at hcr; subst hcr
          have hstep := hsh ()
          have hb_le2 : (b.g ()).val ≤ 2 := by
            simp only [ThresholdDomain.absRule_update, ThresholdDomain.absRule_resets, r,
              Finset.notMem_empty, decide_false, absIntervalUpdate_one] at hstep
            by_cases ha0 : a.g () = 0
            · simp only [ha0, ↓reduceIte, nextInterval_zero] at hstep
              rw [hstep]; simp
            · simp only [ha0, ↓reduceIte] at hstep
              rcases hstep with hstay | hnext
              · rw [hstay]; exact ha2
              · have ha1 : (a.g ()).val = 1 := by
                  have hlt : (a.g ()).val < 2 := Nat.lt_of_le_of_ne ha2 (fun h =>
                    ha_eq2 (Fin.ext h))
                  have hne0 : (a.g ()).val ≠ 0 := fun h => ha0 (Fin.ext h)
                  omega
                rw [hnext, nextInterval_val_of_lt (by omega)]; omega
          obtain ⟨s, hs, hs2⟩ := ih hb_le2 hc3
          exact ⟨s, List.mem_cons_of_mem _ hs, hs2⟩
    have hg0 : (σ₀.g ()).val ≤ 2 := by rw [hinit.1 ()]; decide
    obtain ⟨s2, hs2_mem, hs2_eq⟩ := hvisit2 hex hg0 hg3
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hs2_mem
    have hin := w.in_interval i (by rw [← hex.length]; exact hi) (by simp [hi]) ()
    simp only [List.getElem_map, hi_eq, hs2_eq] at hin
    have hwp4 : w.p () = 4 := (hp4 w.p).mp (isInitialConfig_iff.mp w.init).1
    obtain ⟨hlo, hhi⟩ := ThresholdDomain.inInterval_iff.mp hin
    have hhi' := hhi (by decide : (2 : Fin 4).val + 1 < 4)
    simp only [D, Threshold.eval_mk, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, hwp4] at hlo hhi'
    set m : ℕ := (w.cgs[i]'(by rw [w.cgs_len, ← hex.length]; exact hi)) ()
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with hm0 | hm1
      · rw [hm0] at hlo; norm_num at hlo
      · rw [hm1] at hlo; norm_num at hlo
    have hm_lt2 : m < 2 := by
      have : (m : ℚ) < (2 : ℕ) := by norm_num at hhi' ⊢; linarith
      exact_mod_cast this
    omega
  exact ⟨hcov, hord, hunit, hreach, hspurious⟩

/-- **Formalization Note 2 (`Concretize` pre-final-step guard with resets, Section 4 line 694)**:
for a rule `r` with guard `x ≥ 1`, update `x--` (`-1`), and reset `x ∈ r.resets`, the literal
formula `g₁ - r.uv = 0 - (-1) = 1` satisfies `r.guard` even though `r` cannot fire twice from
`g₀ = 1` (after the 1st firing `g = 0` violates `x ≥ 1`). Our repaired `preLastShared` evaluates
to `0` on reset variables and rejects the spurious block. -/
theorem counterexample_literal_concretize_reset_sub :
    let r : Rule Unit Unit Unit :=
      ⟨(), (), [.lower Threshold.one ()], fun _ => -1, {()}⟩
    let A : ThresholdAutomaton Unit Unit Unit :=
      { initLocs := {()}, rules := {r}, resilience := .tt }
    let p : Unit → ℕ := fun _ => 0
    let g₀ : Unit → ℕ := fun _ => 1
    let g₁ : Unit → ℕ := fun _ => 0
    Guard.evalInt r.guard p (fun x => (g₁ x : ℤ) - r.update x) ∧
    ¬ Guard.evalInt r.guard p (preLastShared r g₁) ∧
    ¬ ∃ σ', (counterSystem A).MTr ⟨fun _ => 1, g₀, p⟩ [r, r] σ' := by
  intro r A p g₀ g₁
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp only [r, List.mem_singleton] at ha; subst ha
    simp [g₁, r]
  · intro h
    have h1 := h (.lower Threshold.one ()) (by simp [r])
    have hmem : () ∈ r.resets := Finset.mem_singleton_self ()
    simp only [GuardAtom.evalInt_lower, Threshold.eval_one, preLastShared_of_mem hmem,
      Int.cast_zero] at h1
    norm_num at h1
  · rintro ⟨σ', hmtr⟩
    cases hmtr with
    | stepL htr1 hmtr1 =>
      obtain ⟨_, _, _, _, _, hsh1⟩ := counterSystem_tr_iff.mp htr1
      have hg0_mid : _ = 0 := (hsh1 ()).1 (Finset.mem_singleton_self ())
      cases hmtr1 with
      | stepL htr2 _ =>
        obtain ⟨_, _, _, _, hguard2, _⟩ := counterSystem_tr_iff.mp htr2
        have h1 := hguard2 (.lower Threshold.one ()) (by simp [r])
        simp only [GuardAtom.eval_lower, Threshold.eval_one, hg0_mid, Nat.cast_zero] at h1
        norm_num at h1

/-- **Formalization Note 3 (`BasisTrans` domain slip, Section 5.2 line 790)**:
if `BasisTrans(E')` requires `(σ, r, σ') ∈ T̄` literally (`main.tex` line 790), then for
`σ'₁ = ((0, 0), 0) ≲ σ'₂ = ((0, 1), 0)` no transition `(σ₁, r, σ'₁) ∈ T̄` exists for `r : 0 → 1`,
whereas `(σ₂, r, σ'₂) ∈ T̄` does exist, refuting literal Corollary 1 (`cor:compStatesPred`). -/
theorem counterexample_literal_basisTrans_mem_absTrans :
    let r : AbsRule (Fin 2) Unit 0 := ⟨0, 1, [], fun _ => 0, ∅⟩
    let A : AbsThresholdAutomaton (Fin 2) Unit 0 := ⟨{0}, {r}⟩
    let σ'₁ : AbsConfig (Fin 2) Unit 0 := ⟨![0, 0], fun _ => 0⟩
    let σ'₂ : AbsConfig (Fin 2) Unit 0 := ⟨![0, 1], fun _ => 0⟩
    σ'₁ ≤ σ'₂ ∧
    (¬ ∃ σ₁, (absCounterSystem A).Tr σ₁ r σ'₁) ∧
    (∃ σ₂, (absCounterSystem A).Tr σ₂ r σ'₂) := by
  intro r A σ'₁ σ'₂
  refine ⟨AbsConfig.le_iff.mpr ⟨fun l => by fin_cases l <;> decide, rfl⟩, ?_, ?_⟩
  · rintro ⟨σ₁, htr⟩
    obtain ⟨_, hck, _, _⟩ := absCounterSystem_tr_iff.mp htr
    have h1 := (counterStep_iff.mp hck).2 1
    simp [σ'₁, r] at h1
  · refine ⟨⟨![1, 0], fun _ => 0⟩, absCounterSystem_tr_iff.mpr
      ⟨Finset.mem_singleton_self _,
       counterStep_iff.mpr ⟨by decide, fun l => by fin_cases l <;> decide⟩,
       fun _ ha => by simp [r] at ha, fun x => by cases x; decide⟩⟩

/-- **Formalization Note 4 (Lemma 6 `lem:zcsacs` `⇒` without `NonSelfDisabling`, line 969)**:
a 3-location, 1-shared-variable, monotone (`uv ≥ 0, τ = ∅`), control-flow acyclic abstract TA with
singleton `ℐ = {0}` whose `ZCS(Ā)` reaches a configuration satisfying both reachability
`({0}, {1, 2})` and coverability `{1, 2}`, while no reachable configuration of `ACS(Ā)` satisfies
even coverability `{1, 2}` (because `r₀` is guarded by `x̄ = I₀` and increments `x`, so it can fire
at most once in `ACS(Ā)`). -/
theorem counterexample_lem_zcsacs_i0_guard :
    let r₀ : AbsRule (Fin 3) Unit 0 := ⟨0, 1, [.upper 1 ()], fun _ => 1, ∅⟩
    let r₁ : AbsRule (Fin 3) Unit 0 := ⟨1, 2, [.lower 1 ()], fun _ => 0, ∅⟩
    let A : AbsThresholdAutomaton (Fin 3) Unit 0 := ⟨{0}, {r₀, r₁}⟩
    A.IsMonotone ∧
    (∃ z : ZConfig (Fin 3) Unit 0,
      ReachableZCS A z ∧ SatisfiesReachZ ⟨{0}, {1, 2}⟩ z.k ∧ SatisfiesCoverZ {1, 2} z.k) ∧
    (∀ σ : AbsConfig (Fin 3) Unit 0,
      ReachableACS A σ → ¬ SatisfiesCover {1, 2} σ.k ∧ ¬ SatisfiesReach ⟨{0}, {1, 2}⟩ σ.k) := by
  intro r₀ r₁ A
  have hmono : A.IsMonotone := by
    rw [AbsThresholdAutomaton.isMonotone_iff]
    intro r hr
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨fun x => by cases x; decide, rfl⟩
    · exact ⟨fun x => by cases x; decide, rfl⟩
  have hz_reach : ∃ z : ZConfig (Fin 3) Unit 0,
      ReachableZCS A z ∧ SatisfiesReachZ ⟨{0}, {1, 2}⟩ z.k ∧ SatisfiesCoverZ {1, 2} z.k := by
    let z₀ : ZConfig (Fin 3) Unit 0 := ⟨![true, false, false], fun _ => 0⟩
    let z₁ : ZConfig (Fin 3) Unit 0 := ⟨![false, true, false], fun _ => 1⟩
    let z₂ : ZConfig (Fin 3) Unit 0 := ⟨![false, true, true], fun _ => 1⟩
    have hinit : IsInitialZConfig A z₀ :=
      ⟨fun _ => rfl, fun l hl => by fin_cases l <;> simp_all [z₀, A]⟩
    have htr01 : (zCounterSystem A).Tr z₀ r₀ z₁ :=
      zCounterSystem_tr_iff.mpr ⟨by simp [A],
        ⟨rfl, rfl, fun l h0 h1 => by fin_cases l <;> simp_all [r₀, z₀, z₁]⟩,
        fun a ha => by simp only [r₀, List.mem_singleton] at ha; subst ha; decide,
        fun x => by cases x; decide⟩
    have htr12 : (zCounterSystem A).Tr z₁ r₁ z₂ :=
      zCounterSystem_tr_iff.mpr ⟨by simp [A],
        ⟨rfl, rfl, fun l h0 h1 => by fin_cases l <;> simp_all [r₁, z₁, z₂]⟩,
        fun a ha => by simp only [r₁, List.mem_singleton] at ha; subst ha; decide,
        fun x => by cases x; decide⟩
    refine ⟨z₂, reachableZCS_iff.mpr ⟨z₀, [r₀, r₁], hinit, .stepL htr01 (.stepL htr12 .refl)⟩,
      ⟨fun l hl => by simp only [Finset.mem_singleton] at hl; subst hl; rfl,
       fun l hl => by
         simp only [Finset.mem_insert, Finset.mem_singleton] at hl
         rcases hl with rfl | rfl <;> rfl⟩,
      satisfiesCoverZ_iff.mpr fun l hl => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> rfl⟩
  have hacs_no : ∀ σ : AbsConfig (Fin 3) Unit 0,
      ReachableACS A σ → ¬ SatisfiesCover {1, 2} σ.k ∧ ¬ SatisfiesReach ⟨{0}, {1, 2}⟩ σ.k := by
    intro σ hreach
    obtain ⟨σ₀, rs, hinit, hmtr⟩ := reachableACS_iff.mp hreach
    -- Invariant in `ACS(A)`: if `g () = 0` then `k 1 + k 2 = 0`, else `k 1 + k 2 ≤ 1`.
    have hinv : ∀ {s₁ s₂ : AbsConfig (Fin 3) Unit 0} {rs' : List (AbsRule (Fin 3) Unit 0)},
        (absCounterSystem A).MTr s₁ rs' s₂ →
        (s₁.g () = 0 → s₁.k 1 + s₁.k 2 = 0) →
        s₁.k 1 + s₁.k 2 ≤ 1 →
        (s₂.g () = 0 → s₂.k 1 + s₂.k 2 = 0) ∧ s₂.k 1 + s₂.k 2 ≤ 1 := by
      intro s₁ s₂ rs' h
      induction h with
      | refl => intro h0 h1; exact ⟨h0, h1⟩
      | @stepL a r b rs'' c htr _ ih =>
        intro ha0 ha1
        obtain ⟨hrmem, hck, hguard, hsh⟩ := absCounterSystem_tr_iff.mp htr
        have hk1 := (counterStep_iff.mp hck).2 1
        have hk2 := (counterStep_iff.mp hck).2 2
        have hstep := hsh ()
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hrmem
        rcases hrmem with rfl | rfl
        · have hga0 : a.g () = 0 := by
            have hg := hguard (.upper 1 ()) (by simp [r₀])
            simp only [AbsGuardAtom.eval_upper] at hg
            generalize hv : a.g () = v at hg ⊢
            fin_cases v
            · rfl
            · exact absurd hg (by decide)
          have hgb1 : b.g () = 1 := by
            simp only [r₀, Finset.notMem_empty, decide_false, absIntervalUpdate_one,
              hga0, ↓reduceIte, nextInterval_zero] at hstep
            exact hstep
          have h00 := ha0 hga0
          simp only [r₀, Fin.reduceEq, ↓reduceIte, add_zero] at hk1 hk2
          exact ih (fun h => by rw [hgb1] at h; exact absurd h (by decide)) (by omega)
        · have hga1 : a.g () = 1 := by
            have hg := hguard (.lower 1 ()) (by simp [r₁])
            simp only [AbsGuardAtom.eval_lower] at hg
            generalize hv : a.g () = v at hg ⊢
            fin_cases v
            · exact absurd hg (by decide)
            · rfl
          have hgb1 : b.g () = 1 := by
            simp only [r₁, Finset.notMem_empty, decide_false, absIntervalUpdate_zero, hga1] at hstep
            exact hstep
          simp only [r₁, Fin.reduceEq, ↓reduceIte, add_zero] at hk1 hk2
          exact ih (fun h => by rw [hgb1] at h; exact absurd h (by decide)) (by omega)
    have h0_init : σ₀.k 1 + σ₀.k 2 = 0 := by
      rw [hinit.2 1 (by decide), hinit.2 2 (by decide)]
    have hle1 := (hinv hmtr (fun _ => h0_init) (by omega)).2
    have hncov : ¬ SatisfiesCover {1, 2} σ.k := by
      intro hc
      have h1 := (satisfiesCover_iff.mp hc) 1 (by decide)
      have h2 := (satisfiesCover_iff.mp hc) 2 (by decide)
      omega
    exact ⟨hncov, fun hr => hncov (satisfiesCover_iff.mpr (satisfiesReach_iff.mp hr).2)⟩
  exact ⟨hmono, hz_reach, hacs_no⟩

/-- **Formalization Note 5a (Theorem 1 `th:ParamCC-Term` unbounded BFS non-termination)**:
a 2-location, 1-rule, monotone, control-flow acyclic safe TA (`N = 1`, `ERR = {((0, 2), 0)}`)
whose `paramCCErrGraph` has a self-loop at `((2, 0), 0) ∈ visitedInit`, yielding infinitely many
spurious `ErrGraphPath`s (one of every length `m + 2`). -/
theorem counterexample_paramCC_monotone_cycle :
    let r : Rule (Fin 2) Unit Unit := ⟨0, 1, [], fun _ => 0, ∅⟩
    let A : ThresholdAutomaton (Fin 2) Unit Unit :=
      { initLocs := {0}, rules := {r}, resilience := .tt }
    let N : (Unit → ℕ) → ℕ := fun _ => 1
    let D : ThresholdDomain Unit 0 :=
      { thresh | 0 => Threshold.zero | 1 => Threshold.one
        thresh_zero := rfl, thresh_one := rfl }
    let e : AbsConfig (Fin 2) Unit 0 := ⟨![0, 2], fun _ => 0⟩
    let ERR : Finset (AbsConfig (Fin 2) Unit 0) := {e}
    A.IsMonotone ∧
    A.ControlFlowAcyclic ∧
    (∀ σ : Config (Fin 2) Unit Unit, ReachableCS A N σ →
      σ.toAbsConfig D ∉ (upperClosure (ERR : Set (AbsConfig (Fin 2) Unit 0)) : Set _)) ∧
    (∀ m : ℕ, ∃ σ₀ rs ss, rs.length = m + 2 ∧
      ErrGraphPath (A.toAbsTA D) ERR σ₀ rs e ss) := by
  intro r A N D e ERR
  have hmono : A.IsMonotone := by
    rw [ThresholdAutomaton.isMonotone_iff]
    intro r' hr'; simp only [A, Finset.mem_singleton] at hr'; subst hr'
    exact ⟨fun _ => le_rfl, rfl⟩
  have hacyc : A.ControlFlowAcyclic := by
    rw [ThresholdAutomaton.controlFlowAcyclic_iff]
    have hlt : ∀ l₁ l₂ : Fin 2, A.ControlFlowEdge l₁ l₂ → l₁.val < l₂.val := by
      intro l₁ l₂ h
      obtain ⟨r', hr', rfl, rfl⟩ := ThresholdAutomaton.controlFlowEdge_iff.mp h
      simp only [A, Finset.mem_singleton] at hr'; subst hr'; decide
    have htg : ∀ l₁ l₂ : Fin 2, Relation.TransGen A.ControlFlowEdge l₁ l₂ → l₁.val < l₂.val := by
      intro l₁ l₂ h; induction h with
      | single h => exact hlt _ _ h
      | tail _ h ih => exact lt_trans ih (hlt _ _ h)
    exact ⟨fun l h => lt_irrefl _ (htg l l h)⟩
  have hsafe : ∀ σ : Config (Fin 2) Unit Unit, ReachableCS A N σ →
      σ.toAbsConfig D ∉ (upperClosure (ERR : Set (AbsConfig (Fin 2) Unit 0)) : Set _) := by
    intro σ hreach hup
    obtain ⟨σ₀, rs, hinit, hmtr⟩ := reachableCS_iff.mp hreach
    have hsum := counterSystem_mtr_sum_eq hmtr
    have hinit' := isInitialConfig_iff.mp hinit
    have hsum0 : ∑ l : Fin 2, σ₀.k l = 1 := by
      rw [Fin.sum_univ_two, hinit'.2.2.2 1 (by decide)]
      have h0 := hinit'.2.2.1
      simp only [A, Finset.sum_singleton, N] at h0
      omega
    rw [hsum0, Fin.sum_univ_two] at hsum
    obtain ⟨e', he', hle⟩ := mem_upperClosure.mp hup
    simp only [ERR, Finset.coe_singleton, Set.mem_singleton_iff] at he'; subst he'
    have h2 : 2 ≤ σ.k 1 := (AbsConfig.le_iff.mp hle).1 1
    omega
  -- Construct an `ACS(Ā)` execution of length `m + 2` from `((m+2, 0), 0)` to `((0, m+2), 0) ≥ e`,
  -- and lift it into `paramCCErrGraph` via `acs_exec_to_errGraph_exec_visited`!
  have hinf : ∀ m : ℕ, ∃ σ₀ rs ss, rs.length = m + 2 ∧
      ErrGraphPath (A.toAbsTA D) ERR σ₀ rs e ss := by
    intro m
    let rbar := D.absRule r
    have hstep_acs : ∀ j : ℕ,
        (absCounterSystem (A.toAbsTA D)).Tr
          ⟨![m + 2 - j, j], fun _ => 0⟩ rbar ⟨![m + 2 - (j + 1), j + 1], fun _ => 0⟩ ↔
          j < m + 2 := by
      intro j
      rw [absCounterSystem_tr_iff]
      constructor
      · intro h
        have := (counterStep_iff.mp h.2.1).1
        simp [rbar, r] at this
        omega
      · intro hj
        refine ⟨Finset.mem_image_of_mem _ (Finset.mem_singleton_self _),
          counterStep_iff.mpr ⟨by simp [rbar, r]; omega, fun l => by
            fin_cases l <;> simp [rbar, r]; omega⟩,
          fun _ ha => by simp [rbar, r] at ha,
          fun _ => by simp [rbar, r]⟩
    have hex_acs : ∀ k (hk : k ≤ m + 2), ∃ ss,
        (absCounterSystem (A.toAbsTA D)).Execution
          ⟨![k, m + 2 - k], fun _ => 0⟩ (List.replicate k rbar)
          ⟨![0, m + 2], fun _ => 0⟩ ss := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨[⟨![0, m + 2], fun _ => 0⟩], .refl _⟩
      | succ k ih =>
        intro hk
        obtain ⟨ss', hex'⟩ := ih (by omega)
        have htr : (absCounterSystem (A.toAbsTA D)).Tr
            ⟨![k + 1, m + 2 - (k + 1)], fun _ => 0⟩ rbar
            ⟨![k, m + 2 - k], fun _ => 0⟩ := by
          have h := (hstep_acs (m + 2 - (k + 1))).mpr (by omega)
          convert h using 2
          · ext l; fin_cases l <;> simp; omega
          · ext l; fin_cases l <;> simp <;> omega
        exact ⟨_, by rw [List.replicate_succ]; exact .stepL htr hex'⟩
    obtain ⟨ss, hex⟩ := hex_acs (m + 2) le_rfl
    have he_le : e ≤ ⟨![0, m + 2], fun _ => 0⟩ :=
      AbsConfig.le_iff.mpr ⟨fun l => by fin_cases l <;> simp [e], rfl⟩
    have he_v : e ∈ paramCCVisitedConfigs (A.toAbsTA D) ERR :=
      err_subset_paramCCVisitedConfigs (A.toAbsTA D) ERR (Finset.mem_singleton_self e)
    obtain ⟨τ₀, τs, hexEG, hτ₀_v, _, hle_all⟩ :=
      acs_exec_to_errGraph_exec_visited (by simpa using hex :
        (absCounterSystem (A.toAbsTA D)).Execution ⟨![m + 2, 0], fun _ => 0⟩
          (List.replicate (m + 2) rbar) ⟨![0, m + 2], fun _ => 0⟩ ss) he_v he_le
    have hτ₀_le : τ₀ ≤ ⟨![m + 2, 0], fun _ => 0⟩ := by
      have h0 := hle_all 0 (by rw [hex.length]; omega) (by rw [hexEG.length]; omega)
      rw [hexEG.start, hex.start] at h0
      simpa using h0
    have hτ₀_init : τ₀ ∈ paramCCVisitedInit (A.toAbsTA D) ERR := by
      refine mem_paramCCVisitedInit_iff.mpr ⟨hτ₀_v, ⟨fun x => ?_, fun l hl => ?_⟩⟩
      · rw [(AbsConfig.le_iff.mp hτ₀_le).2]
      · have hle_l := (AbsConfig.le_iff.mp hτ₀_le).1 l
        fin_cases l
        · simp [A] at hl
        · exact Nat.eq_zero_of_le_zero (by simpa using hle_l)
    exact ⟨τ₀, List.replicate (m + 2) rbar, τs, List.length_replicate,
      errGraphPath_iff.mpr ⟨hτ₀_init, Finset.mem_singleton_self e, hexEG⟩⟩
  exact ⟨hmono, hacyc, hsafe, hinf⟩

/-- **Formalization Note 5b (Theorem 2 `th:ParamMC-Term` unbounded BFS non-termination)**:
a 4-location monotone (`uv ≥ 0, τ = ∅`) safe TA (`N = 1`, `r₀ : 0 → 1 (x++)`,
`r₁ : 1 → 2 (+0)`, `r₂ : 2 → 1 (+0)`, `r₃ : 1 → 3 (x ≥ 2, +0)`) whose `praErrGraph` contains
infinitely many spurious `PRAErrGraphPath`s (one of every length `2m + 3`). -/
theorem counterexample_paramMC_monotone_cycle :
    let θ2 : Threshold Unit := ⟨2, fun _ => 0⟩
    let r₀ : Rule (Fin 4) Unit Unit := ⟨0, 1, [], fun _ => 1, ∅⟩
    let r₁ : Rule (Fin 4) Unit Unit := ⟨1, 2, [], fun _ => 0, ∅⟩
    let r₂ : Rule (Fin 4) Unit Unit := ⟨2, 1, [], fun _ => 0, ∅⟩
    let r₃ : Rule (Fin 4) Unit Unit := ⟨1, 3, [.lower θ2 ()], fun _ => 0, ∅⟩
    let A : ThresholdAutomaton (Fin 4) Unit Unit :=
      { initLocs := {0}, rules := {r₀, r₁, r₂, r₃}, resilience := .tt }
    let N : (Unit → ℕ) → ℕ := fun _ => 1
    let D : ThresholdDomain Unit 1 :=
      { thresh | 0 => Threshold.zero | 1 => Threshold.one | 2 => θ2
        thresh_zero := rfl, thresh_one := rfl }
    let spec : ReachSpec (Fin 4) := ⟨∅, {3}⟩
    A.IsMonotone ∧
    D.CoversTA A ∧
    D.UnitSeparated A.resilience ∧
    A.UnitUpdates ∧
    ¬ CSSatisfiesReach A N spec ∧
    (∀ m : ℕ, ∃ z₀ rs zₘ zs, rs.length = 2 * m + 3 ∧
      PRAErrGraphPath (A.toAbsTA D) (reachSpecERR spec) z₀ rs zₘ zs) := by
  intro θ2 r₀ r₁ r₂ r₃ A N D spec
  have hmono : A.IsMonotone := by
    rw [ThresholdAutomaton.isMonotone_iff]
    intro r hr; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨fun x => by cases x; decide, rfl⟩
  have hcov : D.CoversTA A := by
    rw [ThresholdDomain.coversTA_iff]
    intro r hr a ha; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp [r₀] at ha
    · simp [r₁] at ha
    · simp [r₂] at ha
    · simp only [r₃, List.mem_singleton] at ha; subst ha; exact ⟨2, rfl⟩
  have hsep : D.UnitSeparated A.resilience := by
    rw [ThresholdDomain.unitSeparated_iff]
    intro p _ i
    fin_cases i <;> simp [D, θ2]; norm_num
  have hunit : A.UnitUpdates := by
    rw [ThresholdAutomaton.unitUpdates_iff]
    intro r hr _; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [r₀, r₁, r₂, r₃]
  have hsafe : ¬ CSSatisfiesReach A N spec := by
    intro hsat_cs
    obtain ⟨σ, hreach, hsat⟩ := csSatisfiesReach_iff.mp hsat_cs
    obtain ⟨σ₀, rs, hinit, hmtr⟩ := reachableCS_iff.mp hreach
    have hinv : ∀ {s₁ s₂ : Config (Fin 4) Unit Unit} {rs' : List (Rule (Fin 4) Unit Unit)},
        (counterSystem A).MTr s₁ rs' s₂ →
        s₁.k 0 + s₁.g () = 1 → s₁.k 3 = 0 → s₂.k 0 + s₂.g () = 1 ∧ s₂.k 3 = 0 := by
      intro s₁ s₂ rs' h
      induction h with
      | refl => intro h1 h2; exact ⟨h1, h2⟩
      | @stepL a r b rs'' c htr _ ih =>
        intro h1 h2
        obtain ⟨_, hrmem, _, hck, hguard, hsh⟩ := counterSystem_tr_iff.mp htr
        have hk0 := (counterStep_iff.mp hck).2 0
        have hk3 := (counterStep_iff.mp hck).2 3
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hrmem
        rcases hrmem with rfl | rfl | rfl | rfl
        · have hg := (hsh ()).2 (Finset.notMem_empty _)
          simp only [r₀, Fin.reduceEq, ↓reduceIte, add_zero] at hk0 hk3 hg
          exact ih (by omega) (by omega)
        · have hg := (hsh ()).2 (Finset.notMem_empty _)
          simp only [r₁, Fin.reduceEq, ↓reduceIte, add_zero] at hk0 hk3 hg
          exact ih (by omega) (by omega)
        · have hg := (hsh ()).2 (Finset.notMem_empty _)
          simp only [r₂, Fin.reduceEq, ↓reduceIte, add_zero] at hk0 hk3 hg
          exact ih (by omega) (by omega)
        · have hlt2 := hguard (.lower θ2 ()) (by simp [r₃])
          simp only [GuardAtom.eval_lower, Threshold.eval_mk, θ2, Finset.univ_unique,
            Finset.sum_singleton, zero_mul, add_zero] at hlt2
          have : (2 : ℕ) ≤ a.g () := by exact_mod_cast hlt2
          omega
    have hinit' := isInitialConfig_iff.mp hinit
    have hk0_init : σ₀.k 0 = 1 := by
      have := hinit'.2.2.1; simpa [A, N] using this
    have hk3_init : σ₀.k 3 = 0 := hinit'.2.2.2 3 (by decide)
    have hk3_end := (hinv hmtr (by rw [hk0_init, hinit'.2.1 ()]) hk3_init).2
    have hpos3 := (satisfiesReach_iff.mp hsat).2 3 (by decide)
    omega
  have hidx2 : D.indexOf θ2 = 2 := by
    have h2 := D.thresh_indexOf (⟨2, rfl⟩ : ∃ j, D.thresh j = θ2)
    generalize h : D.indexOf θ2 = idx at h2 ⊢
    fin_cases idx
    · have := congrArg Threshold.const h2; norm_num [D, θ2] at this
    · have := congrArg Threshold.const h2; norm_num [D, θ2] at this
    · rfl
  have hinf : ∀ m : ℕ, ∃ z₀ rs zₘ zs, rs.length = 2 * m + 3 ∧
      PRAErrGraphPath (A.toAbsTA D) (reachSpecERR spec) z₀ rs zₘ zs := by
    intro m
    let rb0 := D.absRule r₀
    let rb1 := D.absRule r₁
    let rb2 := D.absRule r₂
    let rb3 := D.absRule r₃
    let z0 : ZConfig (Fin 4) Unit 1 := ⟨![true, false, false, false], fun _ => 0⟩
    let z1 : ZConfig (Fin 4) Unit 1 := ⟨![true, true, false, false], fun _ => 1⟩
    let z2 : ZConfig (Fin 4) Unit 1 := ⟨![false, true, false, false], fun _ => 2⟩
    let zMid : ZConfig (Fin 4) Unit 1 := ⟨![false, false, true, false], fun _ => 2⟩
    let zEnd : ZConfig (Fin 4) Unit 1 := ⟨![false, false, false, true], fun _ => 2⟩
    have hz0_init : IsInitialZConfig (A.toAbsTA D) z0 :=
      ⟨fun _ => rfl, fun l hl => by fin_cases l <;> simp_all [z0, A]⟩
    have htr01 : (zCounterSystem (A.toAbsTA D)).Tr z0 rb0 z1 :=
      zCounterSystem_tr_iff.mpr ⟨Finset.mem_image_of_mem _ (by simp [A]),
        ⟨rfl, rfl, fun l h0 h1 => by fin_cases l <;> simp_all [rb0, r₀, z0, z1]⟩,
        fun _ ha => by simp [rb0, r₀] at ha,
        fun x => by cases x; decide⟩
    have htr12 : (zCounterSystem (A.toAbsTA D)).Tr z1 rb0 z2 :=
      zCounterSystem_tr_iff.mpr ⟨Finset.mem_image_of_mem _ (by simp [A]),
        ⟨rfl, rfl, fun l h0 h1 => by fin_cases l <;> simp_all [rb0, r₀, z1, z2]⟩,
        fun _ ha => by simp [rb0, r₀] at ha,
        fun x => by cases x; decide⟩
    have htr_loop1 : (zCounterSystem (A.toAbsTA D)).Tr z2 rb1 zMid :=
      zCounterSystem_tr_iff.mpr ⟨Finset.mem_image_of_mem _ (by simp [A]),
        ⟨rfl, rfl, fun l h0 h1 => by fin_cases l <;> simp_all [rb1, r₁, z2, zMid]⟩,
        fun _ ha => by simp [rb1, r₁] at ha,
        fun x => by cases x; decide⟩
    have htr_loop2 : (zCounterSystem (A.toAbsTA D)).Tr zMid rb2 z2 :=
      zCounterSystem_tr_iff.mpr ⟨Finset.mem_image_of_mem _ (by simp [A]),
        ⟨rfl, rfl, fun l h0 h1 => by fin_cases l <;> simp_all [rb2, r₂, zMid, z2]⟩,
        fun _ ha => by simp [rb2, r₂] at ha,
        fun x => by cases x; decide⟩
    have htr_end : (zCounterSystem (A.toAbsTA D)).Tr z2 rb3 zEnd :=
      zCounterSystem_tr_iff.mpr ⟨Finset.mem_image_of_mem _ (by simp [A]),
        ⟨rfl, rfl, fun l h0 h1 => by fin_cases l <;> simp_all [rb3, r₃, z2, zEnd]⟩,
        fun a ha => by
          simp only [rb3, ThresholdDomain.absRule_guard, r₃, ThresholdDomain.absGuard_cons,
            ThresholdDomain.absGuard_nil, List.mem_singleton] at ha; subst ha
          simp only [ThresholdDomain.absGuardAtom_lower, AbsGuardAtom.eval_lower, hidx2, z2]
          decide,
        fun x => by cases x; decide⟩
    have hloop : ∀ k : ℕ, ∃ rs zs, rs.length = 2 * k + 1 ∧
        (zCounterSystem (A.toAbsTA D)).Execution z2 rs zEnd zs := by
      intro k
      induction k with
      | zero => exact ⟨[rb3], [z2, zEnd], rfl, .stepL htr_end (.refl zEnd)⟩
      | succ k ih =>
        obtain ⟨rs', zs', hlen', hex'⟩ := ih
        exact ⟨rb1 :: rb2 :: rs', z2 :: zMid :: zs', by simp [hlen']; omega,
          .stepL htr_loop1 (.stepL htr_loop2 hex')⟩
    obtain ⟨rsLoop, zsLoop, hlenLoop, hexLoop⟩ := hloop m
    have hzEnd_err : zEnd ∈ reachSpecERR (Γ := Unit) (d := 1) spec := by
      rw [mem_reachSpecERR_iff]
      exact ⟨fun _ h => absurd h (Finset.notMem_empty _),
        fun l hl => by simp only [spec, Finset.mem_singleton] at hl; subst hl; rfl⟩
    refine ⟨z0, rb0 :: rb0 :: rsLoop, zEnd, z0 :: z1 :: zsLoop,
      by simp only [List.length_cons, hlenLoop],
      praErrGraph_path_iff_zcsPath.mpr
        ⟨zcsPath_iff.mpr ⟨hz0_init, .stepL htr01 (.stepL htr12 hexLoop)⟩, hzEnd_err⟩⟩
  exact ⟨hmono, hcov, hsep, hunit, hsafe, hinf⟩

/-- **Formalization Note 6 (Theorem 1 proof sketch line 1198 cycle unfolding)**:
a 5-location monotone (`uv ≥ 0, τ = ∅`, zero upper guards!) cyclic TA with `RC = (n ≥ 1)`,
`N(n) = n`, threshold `10n`, and cycle `1 ↔ 2` where:
1. `CS(A)` reaches location `4` (witnessed at `n = 1` with 4 cycle traversals), yet
2. every abstract path (`ZCS` or `ACS`) containing at most `3` occurrences of `D.absRule r_a`
   (in particular, every path with at most `1` traversal of the cycle, as asserted at line 1198)
   is spurious (forces `x ≤ 8n < 10n` for every `n ≥ 1`). -/
theorem counterexample_monotone_cycle_unfolding_needed :
    let θ10n : Threshold Unit := ⟨0, fun _ => 10⟩
    let r₀ : Rule (Fin 5) Unit Unit := ⟨0, 1, [], fun _ => 1, ∅⟩
    let ra : Rule (Fin 5) Unit Unit := ⟨1, 2, [], fun _ => 1, ∅⟩
    let rb : Rule (Fin 5) Unit Unit := ⟨2, 1, [], fun _ => 1, ∅⟩
    let rc : Rule (Fin 5) Unit Unit := ⟨1, 3, [], fun _ => 1, ∅⟩
    let rd : Rule (Fin 5) Unit Unit := ⟨3, 4, [.lower θ10n ()], fun _ => 0, ∅⟩
    let A : ThresholdAutomaton (Fin 5) Unit Unit :=
      { initLocs := {0}
        rules := {r₀, ra, rb, rc, rd}
        resilience := .le ⟨1, fun _ => 0⟩ ⟨0, fun _ => 1⟩ }
    let N : (Unit → ℕ) → ℕ := fun p => p ()
    let D : ThresholdDomain Unit 1 :=
      { thresh | 0 => Threshold.zero | 1 => Threshold.one | 2 => θ10n
        thresh_zero := rfl, thresh_one := rfl }
    A.IsMonotone ∧
    D.CoversTA A ∧
    D.UnitSeparated A.resilience ∧
    A.UnitUpdates ∧
    CSSatisfiesReach A N ⟨∅, {4}⟩ ∧
    (∀ (rs : List (AbsRule (Fin 5) Unit 1)) (gs : List (Unit → Fin 3)),
      rs.count (D.absRule ra) ≤ 3 →
      ∀ (hgs : gs.length = rs.length + 1),
      (∀ i (hi : i < rs.length), AbsGuard.eval rs[i].guard (gs[i]'(by omega))) →
      ∀ (w : ConcretizeWitness A N D rs gs), w.lastK 4 = 0) := by
  intro θ10n r₀ ra rb rc rd A N D
  have hadm_iff : ∀ p : Unit → ℕ, A.Admissible p ↔ 1 ≤ p () := by
    intro p
    rw [ThresholdAutomaton.admissible_iff]
    simp [A]
  have hmono : A.IsMonotone := by
    rw [ThresholdAutomaton.isMonotone_iff]
    intro r hr; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨fun x => by cases x; decide, rfl⟩
  have hcov : D.CoversTA A := by
    rw [ThresholdDomain.coversTA_iff]
    intro r hr a ha; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · simp [r₀] at ha
    · simp [ra] at ha
    · simp [rb] at ha
    · simp [rc] at ha
    · simp only [rd, List.mem_singleton] at ha; subst ha; exact ⟨2, rfl⟩
  have hsep : D.UnitSeparated A.resilience := by
    rw [ThresholdDomain.unitSeparated_iff]
    intro p hp i
    have hp1 : 1 ≤ p () := (hadm_iff p).mp hp
    fin_cases i
    · simp [D]
    · change Threshold.one.eval p + 1 ≤ θ10n.eval p
      simp [θ10n]
      have : (1 : ℚ) ≤ (p () : ℚ) := by exact_mod_cast hp1
      linarith
  have hunit : A.UnitUpdates := by
    rw [ThresholdAutomaton.unitUpdates_iff]
    intro r hr _; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [r₀, ra, rb, rc, rd]
  -- 1. Concrete reachability of location `4` at `n = 1` (11 steps, 4 traversals of `(ra, rb)`).
  have hreach4 : CSSatisfiesReach A N ⟨∅, {4}⟩ := by
    let p : Unit → ℕ := fun _ => 1
    have hadm : A.Admissible p := (hadm_iff p).mpr le_rfl
    let mkC : Fin 5 → ℕ → Config (Fin 5) Unit Unit := fun loc x =>
      ⟨fun l => if l = loc then 1 else 0, fun _ => x, p⟩
    have mkStep : ∀ (r : Rule (Fin 5) Unit Unit) (x : ℕ), r ∈ A.rules → r.guard = [] →
        r.update () = 1 →
        (counterSystem A).Tr (mkC r.fromLoc x) r (mkC r.toLoc (x + 1)) := by
      intro r x hrmem hgd hup
      refine counterSystem_tr_iff.mpr
        ⟨hadm, hrmem, rfl, ?_, fun _ ha => by rw [hgd] at ha; simp at ha,
        fun _ => ⟨fun hx => by
          have := ((ThresholdAutomaton.isMonotone_iff.mp hmono) r hrmem).2
          rw [this] at hx; exact absurd hx (Finset.notMem_empty _),
          fun _ => by simp [mkC, hup]⟩⟩
      refine counterStep_iff.mpr ⟨by simp [mkC], fun l => ?_⟩
      simp only [mkC]; split_ifs <;> omega
    have hinit : IsInitialConfig A N (mkC 0 0) :=
      isInitialConfig_iff.mpr ⟨hadm, fun _ => rfl, by simp [mkC, A, N, p],
        fun l hl => by fin_cases l <;> simp_all [mkC, A]⟩
    have htr_rd : (counterSystem A).Tr (mkC 3 10) rd (mkC 4 10) :=
      counterSystem_tr_iff.mpr ⟨hadm, by simp [A], rfl,
        counterStep_iff.mpr ⟨by simp [mkC, rd], fun l => by fin_cases l <;> simp [mkC, rd]⟩,
        fun a ha => by
          simp only [rd, List.mem_singleton] at ha; subst ha
          simp only [GuardAtom.eval_lower, Threshold.eval_mk, θ10n, mkC, p, Finset.univ_unique,
            PUnit.default_eq_unit, Finset.sum_singleton]; norm_num,
        fun _ => ⟨fun hx => absurd hx (Finset.notMem_empty _), fun _ => by simp [mkC, rd]⟩⟩
    have h0 : (counterSystem A).Tr (mkC 0 0) r₀ (mkC 1 1) := mkStep r₀ 0 (by simp [A]) rfl rfl
    have h1 : (counterSystem A).Tr (mkC 1 1) ra (mkC 2 2) := mkStep ra 1 (by simp [A]) rfl rfl
    have h2 : (counterSystem A).Tr (mkC 2 2) rb (mkC 1 3) := mkStep rb 2 (by simp [A]) rfl rfl
    have h3 : (counterSystem A).Tr (mkC 1 3) ra (mkC 2 4) := mkStep ra 3 (by simp [A]) rfl rfl
    have h4 : (counterSystem A).Tr (mkC 2 4) rb (mkC 1 5) := mkStep rb 4 (by simp [A]) rfl rfl
    have h5 : (counterSystem A).Tr (mkC 1 5) ra (mkC 2 6) := mkStep ra 5 (by simp [A]) rfl rfl
    have h6 : (counterSystem A).Tr (mkC 2 6) rb (mkC 1 7) := mkStep rb 6 (by simp [A]) rfl rfl
    have h7 : (counterSystem A).Tr (mkC 1 7) ra (mkC 2 8) := mkStep ra 7 (by simp [A]) rfl rfl
    have h8 : (counterSystem A).Tr (mkC 2 8) rb (mkC 1 9) := mkStep rb 8 (by simp [A]) rfl rfl
    have h9 : (counterSystem A).Tr (mkC 1 9) rc (mkC 3 10) := mkStep rc 9 (by simp [A]) rfl rfl
    refine csSatisfiesReach_iff.mpr ⟨mkC 4 10, reachableCS_iff.mpr ⟨mkC 0 0,
      [r₀, ra, rb, ra, rb, ra, rb, ra, rb, rc, rd], hinit,
      .stepL h0 (.stepL h1 (.stepL h2 (.stepL h3 (.stepL h4
        (.stepL h5 (.stepL h6 (.stepL h7 (.stepL h8 (.stepL h9 (.stepL htr_rd .refl))))))))))⟩,
      satisfiesReach_iff.mpr ⟨fun _ h => absurd h (Finset.notMem_empty _),
        fun l hl => by simp only [Finset.mem_singleton] at hl; subst hl; simp [mkC]⟩⟩
  -- 2. Any `ConcretizeWitness` with `≤ 3` occurrences of `D.absRule ra` keeps `g () ≤ 8n < 10n`
  --    and `k 4 = 0` at every position!
  have hbound : ∀ (rs : List (AbsRule (Fin 5) Unit 1)) (gs : List (Unit → Fin 3)),
      rs.count (D.absRule ra) ≤ 3 →
      ∀ (hgs : gs.length = rs.length + 1),
      (∀ i (hi : i < rs.length), AbsGuard.eval rs[i].guard (gs[i]'(by omega))) →
      ∀ (w : ConcretizeWitness A N D rs gs), w.lastK 4 = 0 := by
    intro rs gs hcnt_ra hgs_len hguard_abs w
    have hord := hsep.strictlyOrdered
    have hinit' := isInitialConfig_iff.mp w.init
    have hp1 : 1 ≤ w.p () := (hadm_iff w.p).mp hinit'.1
    set n := w.p ()
    -- Prefix count of `D.absRule ra` in `rs.take t`.
    let raCnt : ℕ → ℕ := fun t => (rs.take t).count (D.absRule ra)
    have hinv : ∀ t (ht : t < rs.length + 1),
        let kt := w.ks[t]'(by rw [w.ks_len]; exact ht)
        let gt := w.cgs[t]'(by rw [w.cgs_len]; exact ht)
        (∑ l : Fin 5, kt l = n) ∧
        kt 4 = 0 ∧
        gt () + kt 0 + kt 2 ≤ n + kt 3 + 2 * raCnt t * n := by
      intro t
      induction t with
      | zero =>
        intro _
        have h0 : (w.ks[0]'(by rw [w.ks_len]; omega)) 0 = n := by
          have h := hinit'.2.2.1; simp only [A, Finset.sum_singleton, N] at h; exact h
        have h1 : (w.ks[0]'(by rw [w.ks_len]; omega)) 1 = 0 := hinit'.2.2.2 1 (by decide)
        have h2 : (w.ks[0]'(by rw [w.ks_len]; omega)) 2 = 0 := hinit'.2.2.2 2 (by decide)
        have h3 : (w.ks[0]'(by rw [w.ks_len]; omega)) 3 = 0 := hinit'.2.2.2 3 (by decide)
        have h4 : (w.ks[0]'(by rw [w.ks_len]; omega)) 4 = 0 := hinit'.2.2.2 4 (by decide)
        have hg0 : (w.cgs[0]'(by rw [w.cgs_len]; omega)) () = 0 := hinit'.2.1 ()
        have hsum0 : ∑ l : Fin 5, (w.ks[0]'(by rw [w.ks_len]; omega)) l = n := by
          rw [Fin.sum_univ_five]; omega
        refine ⟨hsum0, h4, ?_⟩
        simp only [raCnt, List.take_zero, List.count_nil]
        omega
      | succ t ih =>
        intro ht
        have ht_lt : t < rs.length := by omega
        obtain ⟨hsum_t, hk4_t, hlin_t⟩ := ih (by omega)
        set kt := w.ks[t]'(by rw [w.ks_len]; omega)
        set kt1 := w.ks[t + 1]'(by rw [w.ks_len]; exact ht)
        set gt := w.cgs[t]'(by rw [w.cgs_len]; omega)
        set gt1 := w.cgs[t + 1]'(by rw [w.cgs_len]; exact ht)
        set cr := w.crs[t]'(by rw [w.crs_len]; exact ht_lt)
        set c := w.cs[t]'(by rw [w.cs_len]; exact ht_lt)
        have hcr_mem : cr ∈ A.rules := (w.rule_mem t ht_lt).1
        have hcr_abs : D.absRule cr = rs[t]'ht_lt := (w.rule_mem t ht_lt).2
        have hstep_pow := counterStepPow_iff.mp (w.counter_rel t ht_lt)
        have hc1 : 1 ≤ c := hstep_pow.1
        have hcle : cr.fromLoc ≠ cr.toLoc → c ≤ kt cr.fromLoc := hstep_pow.2.2.1
        have hkeq : ∀ l : Fin 5,
            kt1 l + (if l = cr.fromLoc then c else 0) =
            kt l + (if l = cr.toLoc then c else 0) := hstep_pow.2.2.2
        have hsum_t1 : ∑ l : Fin 5, kt1 l = n := by
          have hsum_eq : (∑ l : Fin 5, (kt1 l + if l = cr.fromLoc then c else 0)) =
              ∑ l : Fin 5, (kt l + if l = cr.toLoc then c else 0) :=
            Finset.sum_congr rfl fun l _ => hkeq l
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte] at hsum_eq
          omega
        have hra_le : raCnt t ≤ 3 := by
          have heq : (rs.take t).count (D.absRule ra) + (rs.drop t).count (D.absRule ra) =
              rs.count (D.absRule ra) := by
            rw [← List.count_append, List.take_append_drop]
          change (rs.take t).count (D.absRule ra) ≤ 3
          omega
        have hra_succ : raCnt (t + 1) =
            raCnt t + if rs[t]'ht_lt = D.absRule ra then 1 else 0 := by
          simp only [raCnt, List.take_succ_eq_append_getElem ht_lt, List.count_append,
            List.count_singleton]
          by_cases h : rs[t]'ht_lt = D.absRule ra
          · simp [h]
          · simp [h]
        have hk0 := hkeq 0; have hk1 := hkeq 1; have hk2 := hkeq 2
        have hk3 := hkeq 3; have hk4 := hkeq 4
        have hsum_exp : kt 0 + kt 1 + kt 2 + kt 3 + kt 4 = n := by
          rw [Fin.sum_univ_five] at hsum_t; exact hsum_t
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hcr_mem
        rcases hcr_mem with hcr_eq | hcr_eq | hcr_eq | hcr_eq | hcr_eq
        · have hg_up : (gt1 () : ℤ) = (gt () : ℤ) + (c : ℤ) * cr.update () :=
            w.shared_update t ht_lt () (by change () ∉ cr.resets; rw [hcr_eq]; simp [r₀])
          simp only [hcr_eq, r₀, Fin.reduceEq, ↓reduceIte, add_zero] at hk0 hk1 hk2 hk3 hk4 hg_up
          have hra_mono : raCnt t ≤ raCnt (t + 1) := by rw [hra_succ]; omega
          refine ⟨hsum_t1, by omega, ?_⟩
          have hmul : 2 * raCnt t * n ≤ 2 * raCnt (t + 1) * n :=
            Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hra_mono)
          omega
        · have hg_up : (gt1 () : ℤ) = (gt () : ℤ) + (c : ℤ) * cr.update () :=
            w.shared_update t ht_lt () (by change () ∉ cr.resets; rw [hcr_eq]; simp [ra])
          have hne : cr.fromLoc ≠ cr.toLoc := by rw [hcr_eq]; decide
          have hc_le_n : c ≤ n := by
            have := hcle hne; simp only [hcr_eq, ra] at this; omega
          have hrs_eq : rs[t]'ht_lt = D.absRule ra := by rw [← hcr_abs, hcr_eq]
          have hra_inc : raCnt (t + 1) = raCnt t + 1 := by simp [hra_succ, hrs_eq]
          simp only [hcr_eq, ra, Fin.reduceEq, ↓reduceIte, add_zero] at hk0 hk1 hk2 hk3 hk4 hg_up
          refine ⟨hsum_t1, by omega, ?_⟩
          rw [hra_inc]
          have : 2 * (raCnt t + 1) * n = 2 * raCnt t * n + 2 * n := by ring
          omega
        · have hg_up : (gt1 () : ℤ) = (gt () : ℤ) + (c : ℤ) * cr.update () :=
            w.shared_update t ht_lt () (by change () ∉ cr.resets; rw [hcr_eq]; simp [rb])
          simp only [hcr_eq, rb, Fin.reduceEq, ↓reduceIte, add_zero] at hk0 hk1 hk2 hk3 hk4 hg_up
          have hra_mono : raCnt t ≤ raCnt (t + 1) := by rw [hra_succ]; omega
          refine ⟨hsum_t1, by omega, ?_⟩
          have hmul : 2 * raCnt t * n ≤ 2 * raCnt (t + 1) * n :=
            Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hra_mono)
          omega
        · have hg_up : (gt1 () : ℤ) = (gt () : ℤ) + (c : ℤ) * cr.update () :=
            w.shared_update t ht_lt () (by change () ∉ cr.resets; rw [hcr_eq]; simp [rc])
          simp only [hcr_eq, rc, Fin.reduceEq, ↓reduceIte, add_zero] at hk0 hk1 hk2 hk3 hk4 hg_up
          have hra_mono : raCnt t ≤ raCnt (t + 1) := by rw [hra_succ]; omega
          refine ⟨hsum_t1, by omega, ?_⟩
          have hmul : 2 * raCnt t * n ≤ 2 * raCnt (t + 1) * n :=
            Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hra_mono)
          omega
        · -- `cr = rd`: impossible because `gt () ≤ 8n < 10n` violates `rd.guard`!
          exfalso
          have hguard_t : Guard.eval cr.guard w.p gt := by
            have habs := hguard_abs t ht_lt
            rw [← hcr_abs] at habs
            exact (D.absGuard_eval_iff hord hinit'.1
              (fun x => w.in_interval t (by omega) (by omega) x)
              ((ThresholdDomain.coversTA_iff.mp hcov) cr
                (by rw [hcr_eq]; simp [A]))).mp habs
          rw [hcr_eq] at hguard_t
          have hge10 := hguard_t (.lower θ10n ()) (by simp [rd])
          simp only [GuardAtom.eval_lower, Threshold.eval_mk, θ10n, Finset.univ_unique,
            PUnit.default_eq_unit, Finset.sum_singleton, zero_add] at hge10
          have h10n : 10 * n ≤ gt () := by
            have : ((10 * n : ℕ) : ℚ) ≤ (gt () : ℚ) := by push_cast; linarith
            exact_mod_cast this
          have hmul_ra : 2 * raCnt t * n ≤ 6 * n := by
            calc 2 * raCnt t * n ≤ 2 * 3 * n :=
                  Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hra_le)
              _ = 6 * n := by ring
          omega
    exact (hinv rs.length (by omega)).2.1
  exact ⟨hmono, hcov, hsep, hunit, hreach4, hbound⟩

end Papers.arxiv_2406_19880
