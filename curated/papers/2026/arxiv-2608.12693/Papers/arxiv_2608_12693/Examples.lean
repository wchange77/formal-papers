module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Logan Kenwright, Partha Roop, Sobhan
   Chatterjee, Nathan Allen, "Synchronous Observers Revisited for Runtime Verification of Lustre
   Using STL", arXiv:2608.12693, https://arxiv.org/abs/2608.12693. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12693.Synthesis
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.NormNum

/-!
# Case Studies, Table 1–2 Verification, and Non-Vacuity Witnesses

This module instantiates the general synthesis and verification theorems of
Kenwright, Roop, Chatterjee, and Allen (`arXiv:2608.12693`, Sections 3 & 6) on the paper's two
case studies and provides concrete intended-domain joint-hypothesis non-vacuity witnesses:

- **Table 1 (`tab:observers`, `main.tex:850–876`)**: formal definitions of all eight nested SSTL
  properties (`propP1`, `propP2Inner`, `propP2PrimeInner`, `propP3`, `propQ1`, `propQ2Inner`,
  `propQ2PrimeInner`, `propQ3`), proving well-formedness, exact leaf counts, horizons, and
  shift-register Boolean register counts (`416`, `24`, `120`, `28`).
- **Spring-Mass Plant & Table 2 (`tab:trace`, `main.tex:450–467, 886–899`)**: exact rational
  second-order dynamics realized as a `MealyMachine` (`springMassPlant`), verifying early verdict
  transitions strictly ahead of the formula horizons:
  - `P1`: `unknown` at tick `6`, `def_true` at tick `7` (horizon `H = 9`),
  - `P2'`: `unknown` at tick `6`, `def_false` at tick `7` (unbounded `□`, inner `H = 7`),
  - `P3`: `unknown` at tick `7`, `def_true` at tick `8` (horizon `H = 23`, 15 ticks early).
- **Parallel composition & joint non-vacuity**: `springMass_parallelCompose_P1_at_7` and
  `headline_theorems_nonvacuous`.
-/

public section

namespace Papers.arxiv_2608_12693

open Cslib
open Cslib.Logic

/-! ### Case-Study Atomic Predicates and Table 1 Properties -/

/-- Atomic Boolean predicates for the Spring-Mass case study (Section 3.1, lines 460–467). -/
inductive SpringMassAtom where
  /-- `|x - 0.3| ≤ 0.05`. -/
  | reach
  /-- `|x - 0.3| ≤ 0.10`. -/
  | weps
  /-- `|x - 0.3| ≤ 0.02`. -/
  | wstrict
  /-- `x ≥ pre(x)` (true at `t = 0`). -/
  | mono
  deriving DecidableEq, Repr

/-- Atomic Boolean predicates for the Car-Following (ACC) case study (Section 3.2,
lines 505–511). -/
inductive AccAtom where
  /-- `gap ≥ 6`. -/
  | safeGap
  /-- `gap ≥ 10`. -/
  | adeqGap
  /-- `6 ≤ gap ≤ 12`. -/
  | gapSettled
  /-- `vel₂ > 2`. -/
  | velMoving
  deriving DecidableEq, Repr

/-- **P1** (Table 1): `□_{[2,4]}(◇_{[3,5]} reach)`. -/
def propP1 : SSTLFormula SpringMassAtom :=
  .always 2 4 (.eventually 3 5 (.atom .reach))

/-- Inner formula of **P2** (Table 1): `◇_{[5,20]}(□_{[1,5]} weps)` under unbounded outer `□`. -/
def propP2Inner : SSTLFormula SpringMassAtom :=
  .eventually 5 20 (.always 1 5 (.atom .weps))

/-- Inner formula of **P2'** (Table 1): `◇_{[3,5]}(□_{[1,2]} wstrict)` under unbounded outer `□`.
-/
def propP2PrimeInner : SSTLFormula SpringMassAtom :=
  .eventually 3 5 (.always 1 2 (.atom .wstrict))

/-- **P3** (Table 1): `mono U_{[3,15]}(◇_{[1,5]}(□_{[1,3]} weps))`. -/
def propP3 : SSTLFormula SpringMassAtom :=
  .bUntil 3 15 (.atom .mono) (.eventually 1 5 (.always 1 3 (.atom .weps)))

/-- **Q1** (Table 1): `□_{[2,6]}(◇_{[1,4]} safe_gap)`. -/
def propQ1 : SSTLFormula AccAtom :=
  .always 2 6 (.eventually 1 4 (.atom .safeGap))

/-- Inner formula of **Q2** (Table 1): `◇_{[3,10]}(□_{[1,4]} safe_gap)` under unbounded outer `□`.
-/
def propQ2Inner : SSTLFormula AccAtom :=
  .eventually 3 10 (.always 1 4 (.atom .safeGap))

/-- Inner formula of **Q2'** (Table 1): `◇_{[1,4]}(□_{[1,2]} adeq_gap)` under unbounded outer `□`.
-/
def propQ2PrimeInner : SSTLFormula AccAtom :=
  .eventually 1 4 (.always 1 2 (.atom .adeqGap))

/-- **Q3** (Table 1): `vel_moving U_{[2,10]}(◇_{[1,3]}(□_{[1,2]} gap_settled))`. -/
def propQ3 : SSTLFormula AccAtom :=
  .bUntil 2 10 (.atom .velMoving) (.eventually 1 3 (.always 1 2 (.atom .gapSettled)))

/-- Well-formedness of all eight Table 1 case-study formulas. -/
theorem table1_wellFormed :
    propP1.WellFormed ∧ propP2Inner.WellFormed ∧ propP2PrimeInner.WellFormed ∧ propP3.WellFormed ∧
    propQ1.WellFormed ∧ propQ2Inner.WellFormed ∧ propQ2PrimeInner.WellFormed ∧
      propQ3.WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [propP1, propP2Inner, propP2PrimeInner, propP3, propQ1, propQ2Inner, propQ2PrimeInner,
      propQ3, STLFormula.wellFormed_always_iff, STLFormula.wellFormed_eventually_iff,
      STLFormula.wellFormed_bUntil_iff]

/-- Exact verification of Table 1 (`tab:observers`, `main.tex:850–876`) leaf counts, horizons `H`,
and shift-register Boolean register counts for the Spring-Mass properties `P1, P2, P2', P3`. -/
theorem table1_springMass_metrics :
    propP1.leafCount = 3 ∧ propP1.horizon = 9 ∧
    propP2Inner.leafCount = 16 ∧ propP2Inner.horizon = 25 ∧ shiftRegStateCount propP2Inner = 416 ∧
    propP2PrimeInner.leafCount = 3 ∧ propP2PrimeInner.horizon = 7 ∧
      shiftRegStateCount propP2PrimeInner = 24 ∧
    propP3.leafCount = 65 ∧ propP3.horizon = 23 := by
  simp [propP1, propP2Inner, propP2PrimeInner, propP3, shiftRegStateCount_eq]

/-- Exact verification of Table 1 (`tab:observers`, `main.tex:850–876`) leaf counts, horizons `H`,
and shift-register Boolean register counts for the Car-Following ACC properties `Q1, Q2, Q2', Q3`.
-/
theorem table1_acc_metrics :
    propQ1.leafCount = 5 ∧ propQ1.horizon = 10 ∧
    propQ2Inner.leafCount = 8 ∧ propQ2Inner.horizon = 14 ∧ shiftRegStateCount propQ2Inner = 120 ∧
    propQ2PrimeInner.leafCount = 4 ∧ propQ2PrimeInner.horizon = 6 ∧
      shiftRegStateCount propQ2PrimeInner = 28 ∧
    propQ3.leafCount = 27 ∧ propQ3.horizon = 15 := by
  simp [propQ1, propQ2Inner, propQ2PrimeInner, propQ3, shiftRegStateCount_eq]

/-! ### Exact Rational Spring-Mass Plant and Table 2 Verdicts -/

/-- Exact rational state `(pos, vel)` of the damped second-order Spring-Mass plant
(Section 3.1, lines 450–455): `vel(t) = 0.7·vel(t-1) + 0.09·(0.3 - pos(t-1))`,
`pos(t) = pos(t-1) + vel(t-1)`, with `pos(0) = vel(0) = 0`. -/
def springMassPosVel : ℕ → ℚ × ℚ
  | 0 => (0, 0)
  | t + 1 =>
      let prev := springMassPosVel t
      (prev.1 + prev.2, (7 / 10 : ℚ) * prev.2 + (9 / 100 : ℚ) * ((3 / 10 : ℚ) - prev.1))

/-- Spring-Mass atomic predicate valuation at tick `t` (Section 3.1, lines 460–467). -/
def springMassEval (t : ℕ) (a : SpringMassAtom) : Bool :=
  let x := (springMassPosVel t).1
  let r : ℚ := 3 / 10
  match a with
  | .reach => decide (|x - r| ≤ (5 / 100 : ℚ))
  | .weps => decide (|x - r| ≤ (10 / 100 : ℚ))
  | .wstrict => decide (|x - r| ≤ (2 / 100 : ℚ))
  | .mono => match t with
      | 0 => true
      | k + 1 => decide ((springMassPosVel k).1 ≤ x)

/-- Infinite discrete Boolean predicate trace of the Spring-Mass plant. -/
def springMassTrace : ωSequence (SpringMassAtom → Bool) :=
  ⟨springMassEval⟩

/-- State of the Spring-Mass plant realized as a synchronous Mealy machine (`SynchronousProgram`,
Definition 4): stores `(tick, pos, vel, prevPos)`. -/
@[ext] structure SpringMassState where
  /-- Current tick index. -/
  tick : ℕ
  /-- Current position `pos(t)`. -/
  pos : ℚ
  /-- Current velocity `vel(t)`. -/
  vel : ℚ
  /-- Previous position `pos(t - 1)` (equals `0` at tick `0`). -/
  prevPos : ℚ
  deriving DecidableEq, Repr

/-- The Spring-Mass plant formalized directly as a `MealyMachine` outputting its Boolean predicate
valuation each tick (Definition 4 & Section 3.1). -/
def springMassPlant : MealyMachine SpringMassState Unit (SpringMassAtom → Bool) where
  init := ⟨0, 0, 0, 0⟩
  step q _ :=
    let r : ℚ := 3 / 10
    let out : SpringMassAtom → Bool := fun a ↦
      match a with
      | .reach => decide (|q.pos - r| ≤ (5 / 100 : ℚ))
      | .weps => decide (|q.pos - r| ≤ (10 / 100 : ℚ))
      | .wstrict => decide (|q.pos - r| ≤ (2 / 100 : ℚ))
      | .mono => if q.tick = 0 then true else decide (q.prevPos ≤ q.pos)
    let nextPos := q.pos + q.vel
    let nextVel := (7 / 10 : ℚ) * q.vel + (9 / 100 : ℚ) * (r - q.pos)
    (⟨q.tick + 1, nextPos, nextVel, q.pos⟩, out)

theorem springMassPlant_stateAt (s : ωSequence Unit) (t : ℕ) :
    springMassPlant.stateAt s t =
      ⟨t, (springMassPosVel t).1, (springMassPosVel t).2,
        match t with | 0 => 0 | k + 1 => (springMassPosVel k).1⟩ := by
  induction t with
  | zero =>
    rw [MealyMachine.stateAt_zero]
    rfl
  | succ k ih =>
    rw [MealyMachine.stateAt_succ, ih]
    rfl

theorem springMassPlant_outputAt (s : ωSequence Unit) (t : ℕ) :
    springMassPlant.outputAt s t = springMassTrace t := by
  rw [MealyMachine.outputAt_eq, springMassPlant_stateAt]
  funext a
  cases t with
  | zero =>
    cases a <;> rfl
  | succ k =>
    cases a <;> rfl

private theorem springMassEval_reach_le_6 : ∀ t ≤ 6, springMassEval t .reach = false := by
  intro t ht
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [springMassEval, springMassPosVel]

private theorem springMassEval_reach_7 : springMassEval 7 .reach = true := by
  norm_num [springMassEval, springMassPosVel]

private theorem springMassEval_wstrict_le_6 : ∀ t ≤ 6, springMassEval t .wstrict = false := by
  intro t ht
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [springMassEval, springMassPosVel]

private theorem springMassEval_weps_le_5 : ∀ t ≤ 5, springMassEval t .weps = false := by
  intro t ht
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [springMassEval, springMassPosVel]

private theorem springMassEval_weps_678 :
    springMassEval 6 .weps = true ∧ springMassEval 7 .weps = true ∧
      springMassEval 8 .weps = true := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [springMassEval, springMassPosVel]

private theorem springMassEval_mono_le_7 : ∀ t ≤ 7, springMassEval t .mono = true := by
  intro t ht
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [springMassEval, springMassPosVel]

/-- **Table 2 verification for P1 (`□_{[2,4]}(◇_{[3,5]} reach)`, horizon `H = 9`)**:
the synthesized observer emits `unknown` at tick `6` and settles `def_true` at tick `7`, two ticks
before the formula horizon. -/
theorem springMass_P1_table2 :
    synthObserver propP1 0 springMassTrace 6 = VerdictPair.unknown ∧
      synthObserver propP1 0 springMassTrace 7 = VerdictPair.defTrue := by
  have hwf := table1_wellFormed.1
  rw [synthObserver_sound_and_complete hwf, synthObserver_sound_and_complete hwf]
  refine ⟨?_, ?_⟩
  · ext
    · cases hp : (explicitPair springMassTrace 0 6 propP1).pos
      · simp
      · rw [propP1, explicitPair_eq_explicitPairEnv, explicitPairEnv_always_pos_iff] at hp
        have h2 := hp 2 le_rfl (by omega)
        rw [explicitPairEnv_eventually_pos_iff] at h2
        obtain ⟨i, ha, hb, hrc⟩ := h2
        by_cases hle : 0 + 2 + i ≤ 6
        · rw [explicitPairEnv_atom, atomEnv_of_le springMassTrace .reach hle,
            VerdictPair.pos_ofBool] at hrc
          have hf := springMassEval_reach_le_6 (0 + 2 + i) hle
          change springMassEval (0 + 2 + i) .reach = true at hrc
          rw [hf] at hrc
          exact absurd hrc (by decide)
        · rw [explicitPairEnv_atom, atomEnv_of_gt springMassTrace .reach (by omega),
            VerdictPair.pos_unknown] at hrc
          exact absurd hrc (by decide)
    · cases hn : (explicitPair springMassTrace 0 6 propP1).neg
      · simp
      · rw [propP1, explicitPair_eq_explicitPairEnv, explicitPairEnv_always_neg_iff] at hn
        obtain ⟨i, ha, hb, hneg⟩ := hn
        rw [explicitPairEnv_eventually_neg_iff] at hneg
        have h5 := hneg 5 (by omega) le_rfl
        rw [explicitPairEnv_atom, atomEnv_of_gt springMassTrace .reach (by omega),
          VerdictPair.neg_unknown] at h5
        exact absurd h5 (by decide)
  · have hpos : (explicitPair springMassTrace 0 7 propP1).pos = true := by
      rw [propP1, explicitPair_eq_explicitPairEnv, explicitPairEnv_always_pos_iff]
      intro i ha hb
      rw [explicitPairEnv_eventually_pos_iff]
      refine ⟨7 - i, by omega, by omega, ?_⟩
      have h7 : 0 + i + (7 - i) = 7 := by omega
      rw [h7, explicitPairEnv_atom, atomEnv_of_le springMassTrace .reach le_rfl,
        VerdictPair.pos_ofBool]
      exact springMassEval_reach_7
    have hv := explicitPair_valid springMassTrace 0 7 propP1
    rw [VerdictPair.valid_iff, hpos, Bool.true_and] at hv
    ext
    · simp [hpos]
    · simp [hv]

/-- **Table 2 verification for P2' (`□(◇_{[3,5]}(□_{[1,2]} wstrict))`, inner horizon `H = 7`)**:
the shift-register observer emits `unknown` at tick `6` and latches `def_false` at tick `7`. -/
theorem springMass_P2Prime_table2 :
    (unboundedAlwaysMealy propP2PrimeInner).outputAt springMassTrace 6 = VerdictPair.unknown ∧
      (unboundedAlwaysMealy propP2PrimeInner).outputAt springMassTrace 7 =
        VerdictPair.defFalse := by
  have hwf := table1_wellFormed.2.2.1
  have hH : propP2PrimeInner.horizon = 7 := table1_springMass_metrics.2.2.2.2.2.2.1
  obtain ⟨hp6, hn6, _⟩ := unboundedAlwaysMealy_correct hwf springMassTrace 6
  obtain ⟨hp7, hn7, _⟩ := unboundedAlwaysMealy_correct hwf springMassTrace 7
  refine ⟨?_, ?_⟩
  · ext
    · simp [hp6]
    · cases h : ((unboundedAlwaysMealy propP2PrimeInner).outputAt springMassTrace 6).neg
      · simp
      · obtain ⟨s₀, hle, _⟩ := hn6.mp h
        omega
  · ext
    · simp [hp7]
    · rw [VerdictPair.neg_defFalse, hn7]
      refine ⟨0, by omega, ?_⟩
      rw [propP2PrimeInner, sstlSat_eventually_iff]
      rintro ⟨t₁, hlo₁, hhi₁, hal⟩
      rw [sstlSat_always_iff] at hal
      have h1 := hal (t₁ + 1) le_rfl (by omega)
      rw [sstlSat_atom_iff] at h1
      have hle : t₁ + 1 ≤ 6 := by omega
      have hf := springMassEval_wstrict_le_6 (t₁ + 1) hle
      change springMassEval (t₁ + 1) .wstrict = true at h1
      rw [hf] at h1
      exact absurd h1 (by decide)

/-- **Table 2 verification for P3 (`mono U_{[3,15]}(◇_{[1,5]}(□_{[1,3]} weps))`,
horizon `H = 23`)**: the synthesized observer emits `unknown` at tick `7` and settles `def_true`
at tick `8`, fifteen ticks before the formula horizon. -/
theorem springMass_P3_table2 :
    synthObserver propP3 0 springMassTrace 7 = VerdictPair.unknown ∧
      synthObserver propP3 0 springMassTrace 8 = VerdictPair.defTrue := by
  have hwf := table1_wellFormed.2.2.2.1
  rw [synthObserver_sound_and_complete hwf, synthObserver_sound_and_complete hwf]
  refine ⟨?_, ?_⟩
  · ext
    · cases hp : (explicitPair springMassTrace 0 7 propP3).pos
      · simp
      · rw [propP3, explicitPair_bUntil, untilPair_pos, untilPos_eq_true_iff] at hp
        obtain ⟨i, ha, _, hinner, _⟩ := hp
        rw [explicitPair_eq_explicitPairEnv, explicitPairEnv_eventually_pos_iff] at hinner
        obtain ⟨k, hklo, _, hal⟩ := hinner
        rw [explicitPairEnv_always_pos_iff] at hal
        have h1 := hal 1 le_rfl (by omega)
        have h3 := hal 3 (by omega) le_rfl
        have hle3 : 0 + i + k + 3 ≤ 7 := by
          by_contra hgt
          rw [explicitPairEnv_atom, atomEnv_of_gt springMassTrace .weps (by omega),
            VerdictPair.pos_unknown] at h3
          exact absurd h3 (by decide)
        have hle1 : 0 + i + k + 1 ≤ 5 := by omega
        rw [explicitPairEnv_atom, atomEnv_of_le springMassTrace .weps (by omega),
          VerdictPair.pos_ofBool] at h1
        have hf := springMassEval_weps_le_5 (0 + i + k + 1) hle1
        change springMassEval (0 + i + k + 1) .weps = true at h1
        rw [hf] at h1
        exact absurd h1 (by decide)
    · cases hn : (explicitPair springMassTrace 0 7 propP3).neg
      · simp
      · rw [propP3, explicitPair_bUntil, untilPair_neg, untilNeg_eq_true_iff_kleeneDual] at hn
        rcases hn 15 (by omega) le_rfl with hφ | ⟨j, hj, hψ⟩
        · rw [explicitPair_eq_explicitPairEnv, explicitPairEnv_eventually_neg_iff] at hφ
          have h1 := hφ 1 le_rfl (by omega)
          rw [explicitPairEnv_always_neg_iff] at h1
          obtain ⟨m, hmlo, _, hwe⟩ := h1
          rw [explicitPairEnv_atom, atomEnv_of_gt springMassTrace .weps (by omega),
            VerdictPair.neg_unknown] at hwe
          exact absurd hwe (by decide)
        · by_cases hle : 0 + j ≤ 7
          · rw [explicitPair_atom, atomEnv_of_le springMassTrace .mono hle,
              VerdictPair.neg_ofBool, Bool.not_eq_true'] at hψ
            have ht := springMassEval_mono_le_7 (0 + j) hle
            change springMassEval (0 + j) .mono = false at hψ
            rw [ht] at hψ
            exact absurd hψ (by decide)
          · rw [explicitPair_atom, atomEnv_of_gt springMassTrace .mono (by omega),
              VerdictPair.neg_unknown] at hψ
            exact absurd hψ (by decide)
  · have hpos : (explicitPair springMassTrace 0 8 propP3).pos = true := by
      rw [propP3, explicitPair_bUntil, untilPair_pos, untilPos_eq_true_iff]
      refine ⟨3, le_rfl, by omega, ?_, fun j hj ↦ ?_⟩
      · rw [explicitPair_eq_explicitPairEnv, explicitPairEnv_eventually_pos_iff]
        refine ⟨2, by omega, by omega, ?_⟩
        rw [explicitPairEnv_always_pos_iff]
        intro m hmlo hmhi
        have hle : 0 + 3 + 2 + m ≤ 8 := by omega
        rw [explicitPairEnv_atom, atomEnv_of_le springMassTrace .weps hle, VerdictPair.pos_ofBool]
        have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hm with rfl | rfl | rfl
        · exact springMassEval_weps_678.1
        · exact springMassEval_weps_678.2.1
        · exact springMassEval_weps_678.2.2
      · have hle : 0 + j ≤ 8 := by omega
        rw [explicitPair_atom, atomEnv_of_le springMassTrace .mono hle, VerdictPair.pos_ofBool]
        exact springMassEval_mono_le_7 (0 + j) (by omega)
    have hv := explicitPair_valid springMassTrace 0 8 propP3
    rw [VerdictPair.valid_iff, hpos, Bool.true_and] at hv
    ext
    · simp [hpos]
    · simp [hv]

/-- Parallel synchronous composition `P || P_P1` (Definition 5, `def:sync-observer`): composing
`springMassPlant` with the synthesized Mealy observer for `P1` emits `def_true` at tick `7`. -/
theorem springMass_parallelCompose_P1_at_7 :
    let obs : SynchronousObserver (SynthState propP1) Unit (SpringMassAtom → Bool) VerdictPair :=
      ⟨(synthMealy propP1 0).init, fun q io ↦ (synthMealy propP1 0).step q io.2⟩
    ((springMassPlant.parallelCompose obs).outputAt (ωSequence.const ()) 7).2 =
      VerdictPair.defTrue := by
  intro obs
  rw [MealyMachine.parallelCompose_outputAt]
  dsimp only
  have hst : ∀ m, obs.stateAt (ωSequence.zip Prod.mk (ωSequence.const ())
      (springMassPlant.runStream (ωSequence.const ()))) m =
      (synthMealy propP1 0).stateAt springMassTrace m := by
    intro m
    induction m with
    | zero =>
      rw [MealyMachine.stateAt_zero, MealyMachine.stateAt_zero]
    | succ k ih =>
      rw [MealyMachine.stateAt_succ, MealyMachine.stateAt_succ, ih]
      have hzip : (ωSequence.zip Prod.mk (ωSequence.const ())
          (springMassPlant.runStream (ωSequence.const ()))) k = ((), springMassTrace k) := by
        simp only [ωSequence.get_zip, ωSequence.get_const, MealyMachine.runStream_apply,
          springMassPlant_outputAt]
      rw [hzip]
  rw [MealyMachine.outputAt_eq, hst 7]
  have hzip7 : (ωSequence.zip Prod.mk (ωSequence.const ())
      (springMassPlant.runStream (ωSequence.const ()))) 7 = ((), springMassTrace 7) := by
    simp only [ωSequence.get_zip, ωSequence.get_const, MealyMachine.runStream_apply,
      springMassPlant_outputAt]
  rw [hzip7]
  change ((synthMealy propP1 0).step ((synthMealy propP1 0).stateAt springMassTrace 7)
    (springMassTrace 7)).2 = VerdictPair.defTrue
  rw [← MealyMachine.outputAt_eq, synthMealy_outputAt_eq]
  exact springMass_P1_table2.2

/-- Joint-hypothesis intended-domain non-vacuity witness: simultaneously inhabits the hypotheses
of Lemma 1 (`untilLeaf_correct`), Lemma 2 (`synthObserver_mono` / horizon convergence), Lemma 3
(`synthObserver_substAtom`), Theorem 1 (`synthMealy_sound_and_complete`), and Algorithm 2
(`unboundedAlwaysMealy_correct`) on the multi-operator Spring-Mass formulas `P1`, `P2'`, and `P3`
over `springMassTrace`. -/
theorem headline_theorems_nonvacuous :
    propP1.WellFormed ∧ propP2PrimeInner.WellFormed ∧ propP3.WellFormed ∧
    (synthMealy propP1 0).outputAt springMassTrace 7 = explicitPair springMassTrace 0 7 propP1 ∧
    (synthMealy propP3 0).outputAt springMassTrace 8 = explicitPair springMassTrace 0 8 propP3 ∧
    ((unboundedAlwaysMealy propP2PrimeInner).outputAt springMassTrace 7).neg = true ∧
    (∃ s₀, s₀ + propP2PrimeInner.horizon ≤ 7 ∧ ¬ sstlSat springMassTrace s₀ propP2PrimeInner) := by
  have hwf1 := table1_wellFormed.1
  have hwf2 := table1_wellFormed.2.2.1
  have hwf3 := table1_wellFormed.2.2.2.1
  have hneg7 : ((unboundedAlwaysMealy propP2PrimeInner).outputAt springMassTrace 7).neg = true := by
    rw [springMass_P2Prime_table2.2]
    simp
  exact ⟨hwf1, hwf2, hwf3,
    synthMealy_sound_and_complete hwf1 0 springMassTrace 7,
    synthMealy_sound_and_complete hwf3 0 springMassTrace 8,
    hneg7,
    (unboundedAlwaysMealy_correct hwf2 springMassTrace 7).2.1.mp hneg7⟩

end Papers.arxiv_2608_12693
