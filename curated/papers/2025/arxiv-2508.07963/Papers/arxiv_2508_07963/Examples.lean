module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Vincent Fischer, "Runtime
   Verification for LTL in Stochastic Systems", arXiv:2508.07963,
   https://arxiv.org/abs/2508.07963. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07963.SafraDeterminization
public import Papers.arxiv_2508_07963.MemorySaving
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Running Example (Examples 1–4) and Joint Non-Vacuity Witnesses

This module formalizes the running example of Esparza and Fischer, *Runtime Verification for LTL
in Stochastic Systems* (`arXiv:2508.07963`):

- **Example 1 (`fig:runningex`, `main.tex:420-524`)**: The 7-state Markov chain `exBaseChain`
  on `ExState = {a, b, c, d, e, f, g}`, the LTL formula `exFormula = F G P` with
  `P = {b, d, e, f}`, the 2-state DRA `exDRA` recognizing `F G P`, and the product chain
  `exProductChain = exBaseChain.product exDRA exInterp` with its good BSCC `{(•, d), (•, e)}`
  and bad BSCC `{(◦, f), (•, f), (•, g)}`.
- **Examples 2–4 (`main.tex:561-564, 780-785, 903-907`)**: The three closed valid product traces
  `exTrace1` (`π₁`), `exTrace2` (`π₂`), `exTrace3` (`π₃`), and the open trace `exTraceOpen`
  (`a b`), together with verified verdicts (`ff`, `tt`, `ff`, `inconclusive`) and minimum BSCC
  leave counts (`m_{π₁} = 1`, `m_{π₂} = 3`, `m_{π₃} = 2`).
- **Unconditional joint non-vacuity witnesses**: Instantiating Theorems 1–4 and Propositions 1–2
  on the genuine 7-state running example with `pmin = 1 / 2`.

## Main definitions

- `Papers.arxiv_2508_07963.ExState`, `exFormula`, `exInterp`, `exDRA`, `exBaseChain`,
  `exProductChain`
- `Papers.arxiv_2508_07963.exTrace1`, `exTrace2`, `exTrace3`, `exTraceOpen`

## Main results

- `Papers.arxiv_2508_07963.exDRA_traceLanguage_eq`
- `Papers.arxiv_2508_07963.exTrace1_verdict`, `exTrace2_verdict`, `exTrace3_verdict`,
  `exTraceOpen_verdict`
- `Papers.arxiv_2508_07963.exTrace1_minBSCCLeaves`, `exTrace2_minBSCCLeaves`,
  `exTrace3_minBSCCLeaves`
- `Papers.arxiv_2508_07963.nonvacuity_running_example`

## References

- J. Esparza, V. Fischer, *Runtime Verification for LTL in Stochastic Systems*,
  `arXiv:2508.07963`, Examples 1–4 and Figure 1.
-/

public section

open Filter
open scoped ENNReal

namespace Papers.arxiv_2508_07963

/-! ### Running Example: State Space, Formula `F G P`, DRA, and Product Chain (Example 1) -/

/-- The 7 states `{a, b, c, d, e, f, g}` of the running example Markov chain
(`fig:runningex`, `main.tex:428-434`). -/
inductive ExState : Type
  | a | b | c | d | e | f | g
  deriving DecidableEq, Repr

instance : Fintype ExState where
  elems := {.a, .b, .c, .d, .e, .f, .g}
  complete x := by cases x <;> decide

/-- The LTL formula `φ := F G P` over a single atomic proposition `Unit` (`main.tex:511`). -/
def exFormula : LTLFormula Unit :=
  LTLFormula.eventually () (LTLFormula.always () (LTLFormula.atom ()))

/-- Proposition interpretation `P = {b, d, e, f}` on `ExState` (`main.tex:511-512`). -/
def exInterp : Unit → Set ExState :=
  fun _ => {.b, .d, .e, .f}

/-- The 2-state DRA `A` for `F G P` (`fig:runningex`, `main.tex:452-462`):
`false` represents `◦`, `true` represents `•`, and `accept = {({•}, {◦})}`. -/
noncomputable def exDRA : DRA Bool (Set Unit) where
  start := false
  tr _ l := @decide (() ∈ l) (Classical.propDecidable _)
  accept := {({true}, {false})}

/-- On any trace `ρ`, `exDRA` is in state `true` at step `n + 1` iff `ρ n ∈ interp ()`. -/
theorem exDRA_run_succ {S : Type*} (interp : Unit → Set S) (ρ : ℕ → S) (n : ℕ) :
    exDRA.run (LTLFormula.traceWord interp ρ) (n + 1) = true ↔ ρ n ∈ interp () := by
  classical
  rw [exDRA.run_succ, LTLFormula.traceWord_apply]
  change decide (() ∈ LTLFormula.labelOf interp (ρ n)) = true ↔ _
  rw [decide_eq_true_iff, LTLFormula.mem_labelOf]

/-- `exDRA` recognizes `exFormula = F G P` on every state universe `S` and interpretation
`interp` (`main.tex:510-516`). -/
theorem exDRA_traceLanguage_eq {S : Type*} (interp : Unit → Set S) :
    exDRA.traceLanguage interp = exFormula.language interp := by
  ext ρ
  simp only [DRA.mem_traceLanguage, LTLFormula.mem_language]
  rw [DRA.acceptsTrace_iff, DRA.accepts_iff, exFormula, LTLFormula.sat_eventually]
  have hacc : exDRA.accept = {({true}, {false})} := rfl
  simp only [hacc, Set.mem_singleton_iff, exists_eq_left, Filter.frequently_atTop,
    Filter.eventually_atTop, LTLFormula.sat_always, LTLFormula.sat_atom, zero_add]
  constructor
  · rintro ⟨_, N, hN⟩
    refine ⟨N, fun k => ?_⟩
    have hne : exDRA.run (LTLFormula.traceWord interp ρ) (k + N + 1) ≠ false :=
      hN (k + N + 1) (by omega)
    have htrue : exDRA.run (LTLFormula.traceWord interp ρ) (k + N + 1) = true := by
      cases hval : exDRA.run (LTLFormula.traceWord interp ρ) (k + N + 1)
      · exact absurd hval hne
      · rfl
    exact (exDRA_run_succ interp ρ (k + N)).mp htrue
  · rintro ⟨N, hN⟩
    refine ⟨fun M => ?_, N + 1, fun m hm => ?_⟩
    · refine ⟨max M (N + 1), le_max_left _ _, ?_⟩
      have hge : N ≤ max M (N + 1) - 1 := by omega
      have hmem : ρ (max M (N + 1) - 1) ∈ interp () := by
        have := hN (max M (N + 1) - 1 - N)
        rwa [show max M (N + 1) - 1 - N + N = max M (N + 1) - 1 by omega] at this
      have hrun := (exDRA_run_succ interp ρ (max M (N + 1) - 1)).mpr hmem
      rwa [show max M (N + 1) - 1 + 1 = max M (N + 1) by omega] at hrun
    · have hmem : ρ (m - 1) ∈ interp () := by
        have := hN (m - 1 - N)
        rwa [show m - 1 - N + N = m - 1 by omega] at this
      have hrun := (exDRA_run_succ interp ρ (m - 1)).mpr hmem
      rw [show m - 1 + 1 = m by omega] at hrun
      rw [hrun]
      decide

/-- Neither state of `exDRA` is empty under `exInterp` (`main.tex:784`). -/
theorem exDRA_not_isEmptyState (q : Bool) : ¬ exDRA.IsEmptyState exInterp q := by
  classical
  intro hempty
  let ρ : ℕ → ExState := fun _ => .d
  have hacc : (exDRA.withStart q).AcceptsTrace exInterp ρ := by
    rw [DRA.acceptsTrace_iff, DRA.accepts_iff]
    refine ⟨({true}, {false}), Set.mem_singleton _, ?_, ?_⟩
    · rw [Filter.frequently_atTop]
      intro N
      refine ⟨N + 1, Nat.le_succ N, ?_⟩
      rw [(exDRA.withStart q).run_succ, LTLFormula.traceWord_apply]
      change decide (() ∈ LTLFormula.labelOf exInterp .d) = true
      rw [decide_eq_true_iff, LTLFormula.mem_labelOf]
      simp [exInterp]
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun n hn => ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [(exDRA.withStart q).run_succ, LTLFormula.traceWord_apply]
      change decide (() ∈ LTLFormula.labelOf exInterp .d) ≠ false
      have htrue : decide (() ∈ LTLFormula.labelOf exInterp .d) = true := by
        rw [decide_eq_true_iff, LTLFormula.mem_labelOf]; simp [exInterp]
      rw [htrue]
      decide
  exact exDRA.not_acceptsTrace_of_isEmptyState hempty ρ hacc

/-- Neither state of `exDRA` is universal under `exInterp` (`main.tex:784`). -/
theorem exDRA_not_isUniversalState (q : Bool) : ¬ exDRA.IsUniversalState exInterp q := by
  classical
  intro huniv
  let ρ : ℕ → ExState := fun _ => .a
  have hacc := exDRA.acceptsTrace_of_isUniversalState huniv ρ
  rw [DRA.acceptsTrace_iff, DRA.accepts_iff] at hacc
  obtain ⟨FG, hFG, _, hev⟩ := hacc
  have hFG_eq : FG = ({true}, {false}) := Set.mem_singleton_iff.mp hFG
  subst hFG_eq
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hne := hN (N + 1) (Nat.le_succ N)
  rw [(exDRA.withStart q).run_succ, LTLFormula.traceWord_apply] at hne
  change ¬ decide (() ∈ LTLFormula.labelOf exInterp .a) = false at hne
  have hfalse : decide (() ∈ LTLFormula.labelOf exInterp .a) = false := by
    rw [decide_eq_false_iff_not, LTLFormula.mem_labelOf]; simp [exInterp]
  exact hne hfalse

/-- Concrete transition probabilities realizing the topology of `fig:runningex` (`main.tex:428-449`)
with minimum transition probability `1 / 2`. -/
noncomputable def exBaseChain : FinMarkovChain ExState where
  states := Finset.univ
  trans s t := match s, t with
    | .a, .a => 1 / 2 | .a, .b => 1 / 2
    | .b, .c => 1 / 2 | .b, .d => 1 / 2
    | .c, .a => 1 / 2 | .c, .f => 1 / 2
    | .d, .e => 1
    | .e, .d => 1 / 2 | .e, .e => 1 / 2
    | .f, .f => 1 / 2 | .f, .g => 1 / 2
    | .g, .f => 1
    | _, _ => 0
  init s := if s = .a then 1 else 0
  trans_nonneg s t := by cases s <;> cases t <;> norm_num
  trans_eq_zero_of_not_mem s t h := by simp at h
  trans_sum_eq_one s _ := by
    change ∑ t ∈ ({.a, .b, .c, .d, .e, .f, .g} : Finset ExState), _ = 1
    cases s <;> simp <;> norm_num
  init_nonneg s := by cases s <;> norm_num
  init_eq_zero_of_not_mem s h := by simp at h
  init_sum_eq_one := by
    change ∑ s ∈ ({.a, .b, .c, .d, .e, .f, .g} : Finset ExState), _ = 1
    simp

/-- `exBaseChain` satisfies `HasMinProb (1 / 2)`. -/
theorem exBaseChain_hasMinProb : exBaseChain.HasMinProb (1 / 2 : ℝ) := by
  rw [FinMarkovChain.hasMinProb_iff]
  intro s t hpos
  cases s <;> cases t <;> simp [exBaseChain] at hpos ⊢
  all_goals norm_num

/-- The product Markov chain `exProductChain := exDRA ⊗ exBaseChain` (`fig:runningex`). -/
noncomputable def exProductChain : FinMarkovChain (Bool × ExState) :=
  exBaseChain.product exDRA exInterp

/-! ### Traces `π₁, π₂, π₃`, Open Trace `ab`, Verdicts, and `m_π` (Examples 2–4) -/

/-- Closed trace `π₁ = a³ b c• a² b` of Example 2 (`main.tex:563`). -/
def exTrace1 : FinTrace (Bool × ExState) :=
  ⟨7, ![(false, .a), (false, .a), (false, .a), (false, .b),
        (true, .c), (false, .a), (false, .a), (false, .b)]⟩

/-- Closed trace `π₂ = a⁵ b (d• e•²)³` of Example 2 (`main.tex:563`). -/
def exTrace2 : FinTrace (Bool × ExState) :=
  ⟨14, ![(false, .a), (false, .a), (false, .a), (false, .a), (false, .a), (false, .b),
         (true, .d), (true, .e), (true, .e),
         (true, .d), (true, .e), (true, .e),
         (true, .d), (true, .e), (true, .e)]⟩

/-- Closed trace `π₃ = a² b c• f f•³ (g• f)²` of Example 2 (`main.tex:563`). -/
def exTrace3 : FinTrace (Bool × ExState) :=
  ⟨11, ![(false, .a), (false, .a), (false, .b), (true, .c),
         (false, .f), (true, .f), (true, .f), (true, .f),
         (true, .g), (false, .f), (true, .g), (false, .f)]⟩

/-- Open trace `a b` of Example 3 (`main.tex:784`). -/
def exTraceOpen : FinTrace (Bool × ExState) :=
  ⟨1, ![(false, .a), (false, .b)]⟩

/-- `exTrace1` is closed and a valid product trace. -/
theorem exTrace1_closed_and_prod :
    exTrace1.IsClosed ∧ exDRA.IsProductTrace exInterp exTrace1 := by
  refine ⟨FinTrace.isClosed_iff.mpr ⟨⟨3, by decide⟩, rfl⟩,
    (DRA.isProductTrace_iff _ _ _).mpr ⟨rfl, fun i => ?_⟩⟩
  fin_cases i <;> simp [exTrace1, exDRA, exInterp, LTLFormula.mem_labelOf]

/-- `exTrace2` is closed and a valid product trace. -/
theorem exTrace2_closed_and_prod :
    exTrace2.IsClosed ∧ exDRA.IsProductTrace exInterp exTrace2 := by
  refine ⟨FinTrace.isClosed_iff.mpr ⟨⟨7, by decide⟩, rfl⟩,
    (DRA.isProductTrace_iff _ _ _).mpr ⟨rfl, fun i => ?_⟩⟩
  fin_cases i <;> simp [exTrace2, exDRA, exInterp, LTLFormula.mem_labelOf]

/-- `exTrace3` is closed and a valid product trace. -/
theorem exTrace3_closed_and_prod :
    exTrace3.IsClosed ∧ exDRA.IsProductTrace exInterp exTrace3 := by
  refine ⟨FinTrace.isClosed_iff.mpr ⟨⟨4, by decide⟩, rfl⟩,
    (DRA.isProductTrace_iff _ _ _).mpr ⟨rfl, fun i => ?_⟩⟩
  fin_cases i <;> simp [exTrace3, exDRA, exInterp, LTLFormula.mem_labelOf]

/-- `exTraceOpen` is open. -/
theorem exTraceOpen_open : exTraceOpen.IsOpen := by
  rw [FinTrace.isOpen_iff, FinTrace.isClosed_iff]
  rintro ⟨i, hi⟩
  fin_cases i
  simp [exTraceOpen, FinTrace.last_mk] at hi

/-- **Example 3 (`ex:verdicts`, `main.tex:782`)**: `verdict(π₁) = ff`. -/
theorem exTrace1_verdict :
    verdict exDRA exFormula exInterp exTrace1 = .ff := by
  classical
  have hcp := exTrace1_closed_and_prod
  rw [verdict_closed_eq_ite (exDRA_traceLanguage_eq exInterp) hcp.1 hcp.2
    (exDRA_not_isUniversalState _) (exDRA_not_isEmptyState _)]
  have hbad : ¬ exDRA.IsGoodSCC exTrace1.uniqueBSCC := by
    rw [DRA.isGoodSCC_iff]
    rintro ⟨FG, hFG, _, hG⟩
    have hFG_eq : FG = ({true}, {false}) := Set.mem_singleton_iff.mp hFG
    subst hFG_eq
    exact hG exTrace1.last exTrace1.last_mem_uniqueBSCC rfl
  simp [hbad]

/-- The unique BSCC of `exTrace2` equals `{(true, .d), (true, .e)}`. -/
theorem exTrace2_uniqueBSCC :
    exTrace2.uniqueBSCC = {(true, .d), (true, .e)} := by
  ext r
  rw [FinTrace.mem_uniqueBSCC_iff]
  constructor
  · rintro ⟨hr, _⟩
    refine digraphReaches_induction (motive := fun x => x ∈ ({(true, .d), (true, .e)} : Set _))
      (by simp [exTrace2, FinTrace.last_mk]) (fun {b c} _ hbc ih => ?_) hr
    obtain ⟨i, h1, h2⟩ := FinTrace.traceDigraph_adj_iff.mp hbc
    rw [← h1] at ih
    rw [← h2]
    fin_cases i <;> simp [exTrace2] at ih ⊢
  · intro hr
    have hde : exTrace2.traceDigraph.Adj (true, .d) (true, .e) :=
      FinTrace.traceDigraph_adj_iff.mpr ⟨⟨6, by decide⟩, rfl, rfl⟩
    have hed : exTrace2.traceDigraph.Adj (true, .e) (true, .d) :=
      FinTrace.traceDigraph_adj_iff.mpr ⟨⟨8, by decide⟩, rfl, rfl⟩
    rcases hr with rfl | rfl
    · exact ⟨digraphReaches_single hed, digraphReaches_single hde⟩
    · exact ⟨digraphReaches_refl _ _, digraphReaches_refl _ _⟩

/-- **Example 3 (`ex:verdicts`, `main.tex:782`)**: `verdict(π₂) = tt`. -/
theorem exTrace2_verdict :
    verdict exDRA exFormula exInterp exTrace2 = .tt := by
  classical
  have hcp := exTrace2_closed_and_prod
  rw [verdict_closed_eq_ite (exDRA_traceLanguage_eq exInterp) hcp.1 hcp.2
    (exDRA_not_isUniversalState _) (exDRA_not_isEmptyState _)]
  have hgood : exDRA.IsGoodSCC exTrace2.uniqueBSCC := by
    rw [DRA.isGoodSCC_iff, exTrace2_uniqueBSCC]
    refine ⟨({true}, {false}), Set.mem_singleton _, ⟨(true, .d), by simp, rfl⟩, fun r hr => ?_⟩
    rcases hr with rfl | rfl <;> simp
  simp [hgood]

/-- **Example 3 (`ex:verdicts`, `main.tex:782`)**: `verdict(π₃) = ff`. -/
theorem exTrace3_verdict :
    verdict exDRA exFormula exInterp exTrace3 = .ff := by
  classical
  have hcp := exTrace3_closed_and_prod
  rw [verdict_closed_eq_ite (exDRA_traceLanguage_eq exInterp) hcp.1 hcp.2
    (exDRA_not_isUniversalState _) (exDRA_not_isEmptyState _)]
  have hbad : ¬ exDRA.IsGoodSCC exTrace3.uniqueBSCC := by
    rw [DRA.isGoodSCC_iff]
    rintro ⟨FG, hFG, _, hG⟩
    have hFG_eq : FG = ({true}, {false}) := Set.mem_singleton_iff.mp hFG
    subst hFG_eq
    exact hG exTrace3.last exTrace3.last_mem_uniqueBSCC rfl
  simp [hbad]

/-- **Example 3 (`ex:verdicts`, `main.tex:784`)**: `verdict(ab) = inconclusive`. -/
theorem exTraceOpen_verdict :
    verdict exDRA exFormula exInterp exTraceOpen = .inconclusive :=
  verdict_eq_inconclusive_of_open exDRA exFormula exInterp
    (exDRA_not_isUniversalState _) (exDRA_not_isEmptyState _) exTraceOpen_open

/-- **Example 4 (`main.tex:904`)**: `m_{π₁} = 1`. -/
theorem exTrace1_minBSCCLeaves : minBSCCLeaves exTrace1 = 1 := by
  have hle : minBSCCLeaves exTrace1 ≤ 1 := by
    have h1 := minBSCCLeaves_le exTrace1.last_mem_uniqueBSCC
    have hlc : exTrace1.leaveCount exTrace1.last = 1 := by
      rw [FinTrace.leaveCount_eq_card]
      decide
    omega
  have hge : 1 ≤ minBSCCLeaves exTrace1 :=
    minBSCCLeaves_pos_of_closed exTrace1_closed_and_prod.1
  omega

/-- **Example 4 (`main.tex:905`)**: `m_{π₂} = 3`. -/
theorem exTrace2_minBSCCLeaves : minBSCCLeaves exTrace2 = 3 := by
  have hlc_d : exTrace2.leaveCount (true, .d) = 3 := by
    rw [FinTrace.leaveCount_eq_card]; decide
  have hlc_e : exTrace2.leaveCount (true, .e) = 5 := by
    rw [FinTrace.leaveCount_eq_card]; decide
  have hle : minBSCCLeaves exTrace2 ≤ 3 := by
    have hd_mem : (true, .d) ∈ exTrace2.uniqueBSCC := by rw [exTrace2_uniqueBSCC]; simp
    have h1 := minBSCCLeaves_le hd_mem
    omega
  have hge : 3 ≤ minBSCCLeaves exTrace2 := by
    rw [le_minBSCCLeaves_iff, exTrace2_uniqueBSCC]
    intro r hr
    rcases hr with rfl | rfl <;> omega
  omega

/-- **Example 4 (`main.tex:906`)**: `m_{π₃} = 2`. -/
theorem exTrace3_minBSCCLeaves : minBSCCLeaves exTrace3 = 2 := by
  have hB : exTrace3.uniqueBSCC = {(false, .f), (true, .f), (true, .g)} := by
    ext r
    rw [FinTrace.mem_uniqueBSCC_iff]
    constructor
    · rintro ⟨hr, _⟩
      refine digraphReaches_induction
        (motive := fun x => x ∈ ({(false, .f), (true, .f), (true, .g)} : Set _))
        (by simp [exTrace3, FinTrace.last_mk]) (fun {b c} _ hbc ih => ?_) hr
      obtain ⟨i, h1, h2⟩ := FinTrace.traceDigraph_adj_iff.mp hbc
      rw [← h1] at ih
      rw [← h2]
      fin_cases i <;> simp [exTrace3] at ih ⊢
    · intro hr
      have hff : exTrace3.traceDigraph.Adj (false, .f) (true, .f) :=
        FinTrace.traceDigraph_adj_iff.mpr ⟨⟨4, by decide⟩, rfl, rfl⟩
      have hfg : exTrace3.traceDigraph.Adj (true, .f) (true, .g) :=
        FinTrace.traceDigraph_adj_iff.mpr ⟨⟨7, by decide⟩, rfl, rfl⟩
      have hgf : exTrace3.traceDigraph.Adj (true, .g) (false, .f) :=
        FinTrace.traceDigraph_adj_iff.mpr ⟨⟨8, by decide⟩, rfl, rfl⟩
      rcases hr with rfl | rfl | rfl
      · exact ⟨digraphReaches_refl _ _, digraphReaches_refl _ _⟩
      · exact ⟨digraphReaches_single hff,
          digraphReaches_trans (digraphReaches_single hfg) (digraphReaches_single hgf)⟩
      · exact ⟨digraphReaches_trans (digraphReaches_single hff) (digraphReaches_single hfg),
          digraphReaches_single hgf⟩
  have hlc_f0 : exTrace3.leaveCount (false, .f) = 2 := by
    rw [FinTrace.leaveCount_eq_card]; decide
  have hlc_f1 : exTrace3.leaveCount (true, .f) = 3 := by
    rw [FinTrace.leaveCount_eq_card]; decide
  have hlc_g : exTrace3.leaveCount (true, .g) = 2 := by
    rw [FinTrace.leaveCount_eq_card]; decide
  have hle : minBSCCLeaves exTrace3 ≤ 2 := by
    have h1 := minBSCCLeaves_le exTrace3.last_mem_uniqueBSCC
    change minBSCCLeaves exTrace3 ≤ exTrace3.leaveCount (false, .f) at h1
    omega
  have hge : 2 ≤ minBSCCLeaves exTrace3 := by
    rw [le_minBSCCLeaves_iff, hB]
    intro r hr
    rcases hr with rfl | rfl | rfl <;> omega
  omega

/-! ### Unconditional Joint Non-Vacuity Witness on the Running Example -/

/-- A competing base Markov chain on `ExState` identical to `exBaseChain` except that `d` has an
escape transition to `g` of probability `1 / 2` (and `d → e` has probability `1 / 2`), so it
still satisfies `HasMinProb (1 / 2)` and generates `exTrace2` with positive likelihood, yet its
product chain lies in `chainsProbLtOne` (`ℳ₀`). -/
noncomputable def exEscapeBaseChain : FinMarkovChain ExState where
  states := Finset.univ
  trans s t := match s, t with
    | .a, .a => 1 / 2 | .a, .b => 1 / 2
    | .b, .c => 1 / 2 | .b, .d => 1 / 2
    | .c, .a => 1 / 2 | .c, .f => 1 / 2
    | .d, .e => 1 / 2 | .d, .g => 1 / 2
    | .e, .d => 1 / 2 | .e, .e => 1 / 2
    | .f, .f => 1 / 2 | .f, .g => 1 / 2
    | .g, .f => 1
    | _, _ => 0
  init s := if s = .a then 1 else 0
  trans_nonneg s t := by cases s <;> cases t <;> norm_num
  trans_eq_zero_of_not_mem s t h := by simp at h
  trans_sum_eq_one s _ := by
    change ∑ t ∈ ({.a, .b, .c, .d, .e, .f, .g} : Finset ExState), _ = 1
    cases s <;> simp <;> norm_num
  init_nonneg s := by cases s <;> norm_num
  init_eq_zero_of_not_mem s h := by simp at h
  init_sum_eq_one := by
    change ∑ s ∈ ({.a, .b, .c, .d, .e, .f, .g} : Finset ExState), _ = 1
    simp

/-- `exEscapeBaseChain` satisfies `HasMinProb (1 / 2)`. -/
theorem exEscapeBaseChain_hasMinProb : exEscapeBaseChain.HasMinProb (1 / 2 : ℝ) := by
  rw [FinMarkovChain.hasMinProb_iff]
  intro s t hpos
  cases s <;> cases t <;> simp [exEscapeBaseChain] at hpos ⊢
  norm_num

/-- **Unconditional joint non-vacuity witness** on the genuine 7-state running example:
simultaneously inhabits the hypotheses of Theorem 1, Lemma 1, Theorem 2, Theorem 3, Theorem 4
(with a concrete competing chain `exEscapeBaseChain.product exDRA exInterp ∈ ℳ₀` of strictly
positive likelihood), Proposition 1, and Proposition 2 Part (1), yielding `γ(π₂) = 8` for
`pmin = 1 / 2`. -/
theorem nonvacuity_running_example :
    let hclosed := exTrace2_closed_and_prod.1
    let M_esc := exEscapeBaseChain.product exDRA exInterp
    (Fintype.card (LTLState exFormula) ≤ 2 ^ (2 ^ (10 * exFormula.length)) ∧
      (ltlToDRA exFormula).traceLanguage exInterp = exFormula.language exInterp) ∧
    (exDRA.traceLanguage exInterp = exFormula.language exInterp) ∧
    (exBaseChain.HasMinProb (1 / 2 : ℝ) ∧ exProductChain.HasMinProb (1 / 2 : ℝ)) ∧
    (0 < exProductChain.likelihood exTrace2 ∧ 0 < M_esc.likelihood exTrace2) ∧
    (condSatProb (inducedChain exTrace2 hclosed) exFormula exInterp exTrace2 = 1) ∧
    (M_esc ∈ chainsProbLtOne exDRA exFormula exInterp (1 / 2 : ℝ) exTrace2) ∧
    (confidenceLowerBound (1 / 2 : ℝ) exTrace2 = 8) ∧
    (8 * ENNReal.ofReal (M_esc.likelihood exTrace2) ≤
      ENNReal.ofReal ((inducedChain exTrace2 hclosed).likelihood exTrace2)) := by
  classical
  intro hclosed M_esc
  have hlang := exDRA_traceLanguage_eq exInterp
  have hprod := exTrace2_closed_and_prod.2
  have hver : condSatProb (inducedChain exTrace2 hclosed) exFormula exInterp exTrace2 = 1 := by
    rw [thm_vermax_induced hlang hclosed hprod]
    have hgood : exDRA.IsGoodSCC exTrace2.uniqueBSCC := by
      rw [DRA.isGoodSCC_iff, exTrace2_uniqueBSCC]
      refine ⟨({true}, {false}), Set.mem_singleton _, ⟨(true, .d), by simp, rfl⟩, fun r hr => ?_⟩
      rcases hr with rfl | rfl <;> simp
    simp [hgood]
  have hlik_prod : 0 < exProductChain.likelihood exTrace2 := by
    rw [FinMarkovChain.likelihood_pos_iff]
    refine ⟨?_, fun i => ?_⟩
    · rw [exProductChain, FinMarkovChain.product_init]
      simp [exTrace2, FinTrace.first_mk, exBaseChain, exDRA]
    · rw [exProductChain, FinMarkovChain.product_trans]
      fin_cases i <;> simp [exTrace2, exBaseChain, exDRA, exInterp, LTLFormula.mem_labelOf]
  have hlik_esc : 0 < M_esc.likelihood exTrace2 := by
    rw [FinMarkovChain.likelihood_pos_iff]
    refine ⟨?_, fun i => ?_⟩
    · rw [FinMarkovChain.product_init]
      simp [exTrace2, FinTrace.first_mk, exEscapeBaseChain, exDRA]
    · rw [FinMarkovChain.product_trans]
      fin_cases i <;> simp [exTrace2, exEscapeBaseChain, exDRA, exInterp, LTLFormula.mem_labelOf]
  -- In `M_esc`, `{(false, f), (true, f), (true, g)}` is the unique BSCC reachable from `(true, e)`.
  have hB_bad_bscc : M_esc.IsBSCC {(false, .f), (true, .f), (true, .g)} := by
    rw [FinMarkovChain.isBSCC_iff]
    refine ⟨digraphIsBSCC_iff.mpr ⟨?_, ?_⟩, fun r _ => by
      rw [FinMarkovChain.product_states]; exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩⟩
    · rw [digraphIsSCC_iff]
      have hff : M_esc.supportDigraph.Adj (false, .f) (true, .f) := by
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans]
        simp [exEscapeBaseChain, exDRA, exInterp, LTLFormula.mem_labelOf]
      have hfg : M_esc.supportDigraph.Adj (true, .f) (true, .g) := by
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans]
        simp [exEscapeBaseChain, exDRA, exInterp, LTLFormula.mem_labelOf]
      have hgf : M_esc.supportDigraph.Adj (true, .g) (false, .f) := by
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans]
        simp [exEscapeBaseChain, exDRA, exInterp, LTLFormula.mem_labelOf]
      have hclosed_set : ∀ u ∈ ({(false, .f), (true, .f), (true, .g)} : Set _),
          ∀ v, M_esc.supportDigraph.Adj u v →
            v ∈ ({(false, .f), (true, .f), (true, .g)} : Set _) := by
        intro u hu v hadj
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans] at hadj
        rcases hu with rfl | rfl | rfl <;>
          rcases v with ⟨qv, sv⟩ <;> cases qv <;> cases sv <;>
          simp [exEscapeBaseChain, exDRA, exInterp, LTLFormula.mem_labelOf] at hadj ⊢
      refine ⟨⟨(false, .f), by simp⟩, fun u hu v hv => ?_, fun u hu v huv _ => ?_⟩
      · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact digraphReaches_refl _ _
        · exact digraphReaches_single hff
        · exact digraphReaches_trans (digraphReaches_single hff) (digraphReaches_single hfg)
        · exact digraphReaches_trans (digraphReaches_single hfg) (digraphReaches_single hgf)
        · exact digraphReaches_refl _ _
        · exact digraphReaches_single hfg
        · exact digraphReaches_single hgf
        · exact digraphReaches_trans (digraphReaches_single hgf) (digraphReaches_single hff)
        · exact digraphReaches_refl _ _
      · exact digraphReaches_induction hu (fun _ hadj ih => hclosed_set _ ih _ hadj) huv
    · intro u hu v hadj
      rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans] at hadj
      rcases hu with rfl | rfl | rfl <;>
        rcases v with ⟨qv, sv⟩ <;> cases qv <;> cases sv <;>
        simp [exEscapeBaseChain, exDRA, exInterp, LTLFormula.mem_labelOf] at hadj ⊢
  have huniq_esc : ∀ B', M_esc.IsBSCC B' →
      (∃ r ∈ B', DigraphReaches M_esc.supportDigraph exTrace2.last r) →
      B' = {(false, .f), (true, .f), (true, .g)} := by
    intro B' hB' ⟨r, hrB', hreach⟩
    -- Every state reachable from `(true, e)` stays in `{d, e, f, g}` and can reach `g`.
    have hreach_bad : ∀ x, DigraphReaches M_esc.supportDigraph exTrace2.last x →
        DigraphReaches M_esc.supportDigraph x (true, .g) := by
      have hed : M_esc.supportDigraph.Adj (true, .e) (true, .d) := by
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans]
        simp [exEscapeBaseChain, exDRA, exInterp, LTLFormula.mem_labelOf]
      have hdg : M_esc.supportDigraph.Adj (true, .d) (true, .g) := by
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans]
        simp [exEscapeBaseChain, exDRA, exInterp, LTLFormula.mem_labelOf]
      have hgf : M_esc.supportDigraph.Adj (true, .g) (false, .f) := by
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans]
        simp [exEscapeBaseChain, exDRA, exInterp, LTLFormula.mem_labelOf]
      have hff : M_esc.supportDigraph.Adj (false, .f) (true, .f) := by
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans]
        simp [exEscapeBaseChain, exDRA, exInterp, LTLFormula.mem_labelOf]
      have hfg : M_esc.supportDigraph.Adj (true, .f) (true, .g) := by
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans]
        simp [exEscapeBaseChain, exDRA, exInterp, LTLFormula.mem_labelOf]
      have hinv : ∀ x, DigraphReaches M_esc.supportDigraph exTrace2.last x →
          x ∈ ({(true, .e), (true, .d), (false, .f), (true, .f), (true, .g)} : Set _) := by
        intro x hx
        refine digraphReaches_induction
          (motive := fun y =>
            y ∈ ({(true, .e), (true, .d), (false, .f), (true, .f), (true, .g)} : Set _))
          (by simp [exTrace2, FinTrace.last_mk]) (fun {b c} _ hbc ih => ?_) hx
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans] at hbc
        rcases ih with rfl | rfl | rfl | rfl | rfl <;>
          rcases c with ⟨qc, sc⟩ <;> cases qc <;> cases sc <;>
          simp [exEscapeBaseChain, exDRA, exInterp, LTLFormula.mem_labelOf] at hbc ⊢
      intro x hx
      rcases hinv x hx with rfl | rfl | rfl | rfl | rfl
      · exact digraphReaches_trans (digraphReaches_single hed) (digraphReaches_single hdg)
      · exact digraphReaches_single hdg
      · exact digraphReaches_trans (digraphReaches_single hff) (digraphReaches_single hfg)
      · exact digraphReaches_single hfg
      · exact digraphReaches_refl _ _
    have hB'1 := ((FinMarkovChain.isBSCC_iff M_esc B').mp hB').1
    have hB1 := ((FinMarkovChain.isBSCC_iff M_esc _).mp hB_bad_bscc).1
    exact digraphIsBSCC_eq_of_sccLE hB'1 (digraphIsBSCC_iff.mp hB1).1
      (digraphSccLE_iff.mpr ⟨r, hrB', (true, .g), by simp, hreach_bad r hreach⟩)
  have hcond_esc : condSatProb M_esc exFormula exInterp exTrace2 = 0 := by
    rw [condSatProb_eq_ite_of_unique_bscc hlang
      (exDRA.isProductCompatible_product exInterp exEscapeBaseChain) hprod hlik_esc huniq_esc]
    have hbad : ¬ exDRA.IsGoodSCC {(false, ExState.f), (true, ExState.f), (true, ExState.g)} := by
      rw [DRA.isGoodSCC_iff]
      rintro ⟨FG, hFG, _, hG⟩
      have hFG_eq : FG = ({true}, {false}) := Set.mem_singleton_iff.mp hFG
      subst hFG_eq
      exact hG (false, .f) (by simp) rfl
    simp [hbad]
  have hM0 : M_esc ∈ chainsProbLtOne exDRA exFormula exInterp (1 / 2 : ℝ) exTrace2 :=
    mem_chainsProbLtOne_iff.mpr
      ⟨⟨exEscapeBaseChain, exEscapeBaseChain_hasMinProb, rfl⟩, by rw [hcond_esc]; norm_num⟩
  have hgamma : confidenceLowerBound (1 / 2 : ℝ) exTrace2 = 8 := by
    rw [confidenceLowerBound_eq_ofReal (by norm_num), exTrace2_minBSCCLeaves]
    norm_num
  have hlwb := thm_lwb hlang hclosed hprod hver (by norm_num : (0 : ℝ) < 1 / 2) hM0
  rw [hgamma] at hlwb
  exact ⟨thm_ltl_to_dra exFormula exInterp, hlang,
    ⟨exBaseChain_hasMinProb, (exBaseChain.product_hasMinProb_iff exDRA exInterp _).mpr
      exBaseChain_hasMinProb⟩,
    ⟨hlik_prod, hlik_esc⟩, hver, hM0, hgamma, hlwb⟩

end Papers.arxiv_2508_07963
