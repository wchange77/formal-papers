module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating
public import Papers.arxiv_2207_09707.Complexity.HardnessEncoding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time `ASPACE(2 ^ n)`-to-Two-Player-LTL Game Reduction Arena and Formula

Constructs the polynomial-size full-information two-player LTL game `rosnerInstance M c₁ c₂ w`
encoding acceptance of an `O(2 ^ n)`-space alternating Turing machine `M` on binary input `w`
via a fixed-period tape-streaming arena with a post-run Environment address challenge (`endOfRun`
+ `a*`), and proves structural well-formedness (`rosnerInstance_wellFormed`). Polynomial-time
computability is proved in `Complexity.HardnessArenaPoly`.

## Main definitions

* `Papers.arxiv_2207_09707.FinATMData`: concrete `Fin`-indexed descriptor of a `MultiTapeATM`.
* `Papers.arxiv_2207_09707.rosnerSpace`, `rosnerShift`, `rosnerAddrBits`, `rosnerPeriod`:
  space bound, tape-origin shift, address bit-width, and cell period.
* `Papers.arxiv_2207_09707.rosnerNumStates`, `rosnerSysTurn`, `rosnerEdges`, `rosnerLabels`:
  synchronous two-player arena with post-run target-address gadget.
* `Papers.arxiv_2207_09707.rosnerLTL`, `rosnerInstance`: polynomial-size LTL specification and
  resulting `BoundedCarefulInstance`.

## Main results

* `Papers.arxiv_2207_09707.two_pow_rosnerAddrBits_ge`: `2 * S + |w| + 16 ≤ 2 ^ m`.
* `Papers.arxiv_2207_09707.rosnerInstance_wellFormed`: structural well-formedness.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* A. Pnueli and R. Rosner, *On the Synthesis of a Reactive Module*, POPL 1989.
-/

public section

namespace Papers.arxiv_2207_09707

open Turing Turing.MultiTapeTM

/-! ### Finite `MultiTapeATM` Descriptor and Output-Tape Tracker -/

/-- Canonical coding of `Option Bool` into `Fin 3`: `none ↦ 0`, `some false ↦ 1`,
`some true ↦ 2`. -/
@[expose] def symToFin : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

/-- Inverse decoding from `Fin 3` to `Option Bool`. -/
@[expose] def finToSym : Fin 3 → Option Bool
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some false
  | ⟨2, _⟩ => some true

@[simp]
theorem symToFin_finToSym (s : Fin 3) : symToFin (finToSym s) = s := by
  fin_cases s <;> rfl

@[simp]
theorem finToSym_symToFin (x : Option Bool) : finToSym (symToFin x) = x := by
  rcases x with _ | b
  · rfl
  · cases b <;> rfl

/-- Exact 3-state finite abstraction of the append-only output tape:
`0` for `[]`, `1` for `[true]`, and `2` for every other word. -/
@[expose] def outTrack : List Bool → Fin 3
  | [] => 0
  | [true] => 1
  | _ => 2

@[simp] theorem outTrack_nil : outTrack [] = 0 := by rfl
@[simp] theorem outTrack_true : outTrack [true] = 1 := by rfl

/-- One-step update of `outTrack` when appending an optional emitted bit. -/
@[expose] def outTrackStep (o : Fin 3) : Option Bool → Fin 3
  | none => o
  | some true => if o = 0 then 1 else 2
  | some false => 2

theorem outTrack_append_toList (l : List Bool) (em : Option Bool) :
    outTrack (l ++ em.toList) = outTrackStep (outTrack l) em := by
  cases em with
  | none => simp [outTrackStep]
  | some b =>
    cases l with
    | nil => cases b <;> rfl
    | cons a l' =>
      cases l' with
      | nil => cases a <;> cases b <;> rfl
      | cons c l'' => cases a <;> cases b <;> rfl

theorem outTrack_eq_one_iff (l : List Bool) : outTrack l = 1 ↔ l = [true] := by
  cases l with
  | nil => decide
  | cons a l' =>
    cases l' with
    | nil => cases a <;> decide
    | cons c l'' => simp [outTrack]

/-- Concrete `Fin`-indexed finite descriptor of a `k`-work-tape alternating Turing machine. -/
structure FinATMData (k : ℕ) where
  /-- Number of control states. -/
  numQ : ℕ
  /-- Initial control state index. -/
  q₀ : Fin numQ
  /-- Whether a state index is universal (`true`) or existential (`false`). -/
  isUniv : Fin numQ → Bool
  /-- Transition outcome `(nextState, inputDir, workActions, outputEmit)`. -/
  step : Fin numQ → Fin 3 → (Fin k → Fin 3) → Bool →
    Fin (numQ + 1) × SignType × (Fin k → Option (Fin 3) × SignType) × Option Bool

/-- Build a `FinATMData k` from a `MultiTapeATM k Bool State` and a bijection
`eState : State ≃ Fin numQ`. -/
@[expose] def FinATMData.ofATM {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) : FinATMData k where
  numQ := numQ
  q₀ := eState atm.toPTM.initial
  isUniv q := atm.universal (eState.symm q)
  step q inSym workSyms br :=
    let act := atm.action (eState.symm q) (finToSym inSym) (fun j => finToSym (workSyms j)) br
    let nextQ : Fin (numQ + 1) :=
      match act.state with
      | none => 0
      | some q' => ⟨1 + (eState q').val, by omega⟩
    (nextQ, act.inputTape,
      fun j => ((act.workTapes j).1.map symToFin, (act.workTapes j).2),
      act.output)

theorem FinATMData.ofATM_numQ {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) :
    (FinATMData.ofATM atm eState).numQ = numQ := by rfl

theorem FinATMData.ofATM_q₀ {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) :
    (FinATMData.ofATM atm eState).q₀ = eState atm.toPTM.initial := by rfl

theorem FinATMData.ofATM_isUniv {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) (q : Fin numQ) :
    (FinATMData.ofATM atm eState).isUniv q = atm.universal (eState.symm q) := by rfl

theorem FinATMData.ofATM_step {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ)
    (q : Fin numQ) (inSym : Fin 3) (workSyms : Fin k → Fin 3) (br : Bool) :
    (FinATMData.ofATM atm eState).step q inSym workSyms br =
      let act := atm.action (eState.symm q) (finToSym inSym) (fun j => finToSym (workSyms j)) br
      let nextQ : Fin (numQ + 1) :=
        match act.state with
        | none => 0
        | some q' => ⟨1 + (eState q').val, by omega⟩
      (nextQ, act.inputTape,
        fun j => ((act.workTapes j).1.map symToFin, (act.workTapes j).2),
        act.output) := by rfl

/-- Constant-size enumeration of all functions `Fin k → Fin 3`. -/
def allWorkSyms : (k : ℕ) → List (Fin k → Fin 3)
  | 0 => [Fin.elim0]
  | k + 1 =>
    (List.finRange 3).flatMap fun s =>
      (allWorkSyms k).map fun f => Fin.cons s f

theorem mem_allWorkSyms {k : ℕ} (f : Fin k → Fin 3) : f ∈ allWorkSyms k := by
  induction k with
  | zero =>
    have hf : f = Fin.elim0 := funext fun j => j.elim0
    simp [allWorkSyms, hf]
  | succ k ih =>
    simp only [allWorkSyms, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    refine ⟨f 0, fun j => f j.succ, ih _, ?_⟩
    funext j
    cases j using Fin.cases <;> rfl

/-- Constant-size transition context `(q, br, headIn, headWork)` for a machine `M`. -/
abbrev ActionCtx (k numQ : ℕ) : Type :=
  Fin (numQ + 1) × Bool × Fin 3 × (Fin k → Fin 3)

/-- Complete constant-size list of all transition contexts `ActionCtx k numQ`. -/
def allActionCtx (k numQ : ℕ) : List (ActionCtx k numQ) :=
  (List.finRange (numQ + 1)).flatMap fun q =>
    [false, true].flatMap fun br =>
      (List.finRange 3).flatMap fun hIn =>
        (allWorkSyms k).map fun hW => (q, br, hIn, hW)

theorem mem_allActionCtx {k numQ : ℕ} (ctx : ActionCtx k numQ) : ctx ∈ allActionCtx k numQ := by
  rcases ctx with ⟨q, br, hIn, hW⟩
  simp only [allActionCtx, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨q, br, by cases br <;> simp, hIn, hW, mem_allWorkSyms hW, rfl⟩

/-! ### Space, Shift, Address Bit-Width, and Arena Geometry -/

/-- Exponential work-tape space bound `S(n) = c₁ * 2 ^ n + c₂`. -/
@[expose] def rosnerSpace (c₁ c₂ n : ℕ) : ℕ :=
  c₁ * 2 ^ n + c₂

/-- Origin shift `shift(n) = S(n) + 1` mapping `[-S+1, S-1]` into `[2, 2S]`. -/
@[expose] def rosnerShift (c₁ c₂ n : ℕ) : ℕ :=
  rosnerSpace c₁ c₂ n + 1

theorem rosnerShift_eq (c₁ c₂ n : ℕ) : rosnerShift c₁ c₂ n = rosnerSpace c₁ c₂ n + 1 := by rfl

/-- Address bit-width `m(n) = n + Nat.log2 (2 * c₁ + c₂ + 8) + 4`. -/
@[expose] def rosnerAddrBits (c₁ c₂ n : ℕ) : ℕ :=
  n + Nat.log2 (2 * c₁ + c₂ + 8) + 4

/-- Fixed number of arena ticks per tape cell: `L = m + 2 * k + 6`. -/
@[expose] def rosnerPeriod (k m : ℕ) : ℕ :=
  m + 2 * k + 6

theorem rosnerPeriod_eq (k m : ℕ) : rosnerPeriod k m = m + 2 * k + 6 := by rfl

theorem rosnerAddrBits_ge_four (c₁ c₂ n : ℕ) : 4 ≤ rosnerAddrBits c₁ c₂ n := by
  dsimp only [rosnerAddrBits]; omega

theorem two_pow_rosnerAddrBits_ge (c₁ c₂ n : ℕ) :
    2 * rosnerSpace c₁ c₂ n + n + 16 ≤ 2 ^ rosnerAddrBits c₁ c₂ n := by
  dsimp only [rosnerAddrBits, rosnerSpace]
  have hlog : 2 * c₁ + c₂ + 8 < 2 ^ (Nat.log2 (2 * c₁ + c₂ + 8) + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hpow4 : 2 ^ (Nat.log2 (2 * c₁ + c₂ + 8) + 4) =
      8 * 2 ^ (Nat.log2 (2 * c₁ + c₂ + 8) + 1) := by
    rw [show Nat.log2 (2 * c₁ + c₂ + 8) + 4 = (Nat.log2 (2 * c₁ + c₂ + 8) + 1) + 3 by omega,
      Nat.pow_add]
    ring
  have h1 : 8 * (2 * c₁ + c₂ + 8) ≤ 2 ^ (Nat.log2 (2 * c₁ + c₂ + 8) + 4) := by
    rw [hpow4]; omega
  have h2 : 2 ^ (n + Nat.log2 (2 * c₁ + c₂ + 8) + 4) =
      2 ^ n * 2 ^ (Nat.log2 (2 * c₁ + c₂ + 8) + 4) := by
    rw [Nat.add_assoc, Nat.pow_add]
  have hmul : 2 ^ n * (8 * (2 * c₁ + c₂ + 8)) ≤ 2 ^ (n + Nat.log2 (2 * c₁ + c₂ + 8) + 4) := by
    rw [h2]; exact Nat.mul_le_mul_left _ h1
  have h2n_ge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hn_lt : n < 2 ^ n := Nat.lt_two_pow_self
  nlinarith

/-! ### Atomic Propositions and State-Index Arithmetic -/

/-- Atomic proposition marking the start of a Rosner cell block. -/
@[expose] def apStart : ℕ := 0
/-- Atomic proposition marking the end-of-trace phase. -/
@[expose] def apEnd : ℕ := 1
/-- Atomic proposition marking a `1` bit in an address or target-address tick. -/
@[expose] def apBit1 : ℕ := 2
/-- Atomic proposition marking an all-zero address (`addr = 0`). -/
@[expose] def apAddr0 : ℕ := 3
/-- Atomic proposition marking an existential/universal branch bit `true`. -/
@[expose] def apBranch1 : ℕ := 4
/-- Atomic proposition marking that a tape head is present at the current cell. -/
@[expose] def apHead : ℕ := 5
/-- Atomic proposition encoding tape symbol code `s ∈ {0, 1, 2}`. -/
@[expose] def apSym (s : ℕ) : ℕ := 6 + s
/-- Atomic proposition encoding output-track code `o ∈ {0, 1, 2}`. -/
@[expose] def apOut (o : ℕ) : ℕ := 9 + o
/-- Atomic proposition encoding ATM control-state code `q ≤ numQ`. -/
@[expose] def apQ (q : ℕ) : ℕ := 12 + q

/-- Boolean-to-natural bit indicator (`true ↦ 1`, `false ↦ 0`). -/
@[expose] def b2n (b : Bool) : ℕ := if b then 1 else 0

/-- State index of the cell-block start state. -/
@[expose] def stStart : ℕ := 0
/-- State index of address-bit tick `r` with zero-prefix flag `az` and bit `b`. -/
@[expose] def stAddr (r : ℕ) (az b : Bool) : ℕ := 1 + 4 * r + 2 * b2n az + b2n b
/-- Base state-index offset for control-state ticks. -/
@[expose] def offCtrl (m : ℕ) : ℕ := 1 + 4 * m
/-- State index of the ATM control-state tick with zero-address flag `az` and state code `q`. -/
@[expose] def stCtrl (m numQ : ℕ) (az : Bool) (q : ℕ) : ℕ :=
  offCtrl m + (numQ + 1) * b2n az + q
/-- Base state-index offset for branch-bit ticks. -/
@[expose] def offBranch (m numQ : ℕ) : ℕ := offCtrl m + 2 * (numQ + 1)
/-- State index of the branching-bit tick with bit `b`. -/
@[expose] def stBranch (m numQ : ℕ) (b : Bool) : ℕ := offBranch m numQ + b2n b
/-- Base state-index offset for output-track ticks. -/
@[expose] def offOut (m numQ : ℕ) : ℕ := offBranch m numQ + 2
/-- State index of the output-track tick with output code `o`. -/
@[expose] def stOut (m numQ o : ℕ) : ℕ := offOut m numQ + o
/-- Base state-index offset for input-tape cell ticks. -/
@[expose] def offInCell (m numQ : ℕ) : ℕ := offOut m numQ + 3
/-- State index of the input-tape cell tick with symbol `sym` and head flag `hd`. -/
@[expose] def stInCell (m numQ sym : ℕ) (hd : Bool) : ℕ :=
  offInCell m numQ + 2 * sym + b2n hd
/-- Base state-index offset for work-tape cell ticks. -/
@[expose] def offWorkCell (m numQ : ℕ) : ℕ := offInCell m numQ + 6
/-- State index of work-tape `j` cell tick with symbol `sym` and head flag `hd`. -/
@[expose] def stWorkCell (m numQ j sym : ℕ) (hd : Bool) : ℕ :=
  offWorkCell m numQ + 6 * j + 2 * sym + b2n hd
/-- Base state-index offset for input-tape head-symbol summary ticks. -/
@[expose] def offHeadIn (k m numQ : ℕ) : ℕ := offWorkCell m numQ + 6 * k
/-- State index of the input-tape head-symbol summary tick with symbol `s`. -/
@[expose] def stHeadIn (k m numQ s : ℕ) : ℕ := offHeadIn k m numQ + s
/-- Base state-index offset for work-tape head-symbol summary ticks. -/
@[expose] def offHeadWork (k m numQ : ℕ) : ℕ := offHeadIn k m numQ + 3
/-- State index of work-tape `j` head-symbol summary tick with symbol `s`. -/
@[expose] def stHeadWork (k m numQ j s : ℕ) : ℕ := offHeadWork k m numQ + 3 * j + s
/-- Base state-index offset for the end-of-trace phase. -/
@[expose] def offEnd (k m numQ : ℕ) : ℕ := offHeadWork k m numQ + 3 * k
/-- State index of the end-of-trace marker state. -/
@[expose] def stEnd (k m numQ : ℕ) : ℕ := offEnd k m numQ
/-- State index of target-challenge address bit `r` with value `b`. -/
@[expose] def stTarget (k m numQ r : ℕ) (b : Bool) : ℕ :=
  offEnd k m numQ + 1 + 2 * r + b2n b
/-- State index of the absorbing post-challenge sink state. -/
@[expose] def stSink (k m numQ : ℕ) : ℕ := offEnd k m numQ + 1 + 2 * m

/-- Total number of states in the Rosner arena: `6 * m + 2 * numQ + 9 * k + 19`. -/
@[expose] def rosnerNumStates (k numQ m : ℕ) : ℕ := offEnd k m numQ + 2 + 2 * m

theorem rosnerNumStates_eq (k numQ m : ℕ) :
    rosnerNumStates k numQ m = 6 * m + 2 * numQ + 9 * k + 19 := by
  dsimp only [rosnerNumStates, offEnd, offHeadWork, offHeadIn, offWorkCell, offInCell, offOut,
    offBranch, offCtrl]
  ring

theorem apStart_eq : apStart = 0 := by rfl
theorem apEnd_eq : apEnd = 1 := by rfl
theorem apBit1_eq : apBit1 = 2 := by rfl
theorem apAddr0_eq : apAddr0 = 3 := by rfl
theorem apBranch1_eq : apBranch1 = 4 := by rfl
theorem apHead_eq : apHead = 5 := by rfl
theorem apSym_eq (s : ℕ) : apSym s = 6 + s := by rfl
theorem apOut_eq (o : ℕ) : apOut o = 9 + o := by rfl
theorem apQ_eq (q : ℕ) : apQ q = 12 + q := by rfl
@[simp] theorem b2n_false : b2n false = 0 := by rfl
@[simp] theorem b2n_true : b2n true = 1 := by rfl
theorem b2n_eq (b : Bool) : b2n b = if b then 1 else 0 := by rfl
theorem stStart_eq : stStart = 0 := by rfl
theorem stAddr_eq (r : ℕ) (az b : Bool) : stAddr r az b = 1 + 4 * r + 2 * b2n az + b2n b := by rfl
theorem offCtrl_eq (m : ℕ) : offCtrl m = 1 + 4 * m := by rfl
theorem stCtrl_eq (m numQ : ℕ) (az : Bool) (q : ℕ) :
    stCtrl m numQ az q = offCtrl m + (numQ + 1) * b2n az + q := by rfl
theorem offBranch_eq (m numQ : ℕ) : offBranch m numQ = offCtrl m + 2 * (numQ + 1) := by rfl
theorem stBranch_eq (m numQ : ℕ) (b : Bool) : stBranch m numQ b = offBranch m numQ + b2n b := by rfl
theorem offOut_eq (m numQ : ℕ) : offOut m numQ = offBranch m numQ + 2 := by rfl
theorem stOut_eq (m numQ o : ℕ) : stOut m numQ o = offOut m numQ + o := by rfl
theorem offInCell_eq (m numQ : ℕ) : offInCell m numQ = offOut m numQ + 3 := by rfl
theorem stInCell_eq (m numQ sym : ℕ) (hd : Bool) :
    stInCell m numQ sym hd = offInCell m numQ + 2 * sym + b2n hd := by rfl
theorem offWorkCell_eq (m numQ : ℕ) : offWorkCell m numQ = offInCell m numQ + 6 := by rfl
theorem stWorkCell_eq (m numQ j sym : ℕ) (hd : Bool) :
    stWorkCell m numQ j sym hd = offWorkCell m numQ + 6 * j + 2 * sym + b2n hd := by rfl
theorem offHeadIn_eq (k m numQ : ℕ) : offHeadIn k m numQ = offWorkCell m numQ + 6 * k := by rfl
theorem stHeadIn_eq (k m numQ s : ℕ) : stHeadIn k m numQ s = offHeadIn k m numQ + s := by rfl
theorem offHeadWork_eq (k m numQ : ℕ) : offHeadWork k m numQ = offHeadIn k m numQ + 3 := by rfl
theorem stHeadWork_eq (k m numQ j s : ℕ) :
    stHeadWork k m numQ j s = offHeadWork k m numQ + 3 * j + s := by rfl
theorem offEnd_eq (k m numQ : ℕ) : offEnd k m numQ = offHeadWork k m numQ + 3 * k := by rfl
theorem stEnd_eq (k m numQ : ℕ) : stEnd k m numQ = offEnd k m numQ := by rfl
theorem stTarget_eq (k m numQ r : ℕ) (b : Bool) :
    stTarget k m numQ r b = offEnd k m numQ + 1 + 2 * r + b2n b := by rfl
theorem stSink_eq (k m numQ : ℕ) : stSink k m numQ = offEnd k m numQ + 1 + 2 * m := by rfl

/-! ### Arena Row Builders (`rowOfPair`, `rowOfRange`) and Arena Definition -/

/-- Adjacency row of length `N` with `true` at indices `a` and `b`. -/
@[expose] def rowOfPair (N a b : ℕ) : List Bool :=
  (List.range N).map fun v => (v == a) || (v == b)

/-- Adjacency row of length `N` with `true` on the half-open range `[lo, hi)`. -/
@[expose] def rowOfRange (N lo hi : ℕ) : List Bool :=
  (List.range N).map fun v => decide (lo ≤ v) && decide (v < hi)

theorem rowOfPair_length (N a b : ℕ) : (rowOfPair N a b).length = N := by
  simp [rowOfPair]

theorem rowOfPair_any {N a b : ℕ} (ha : a < N) : (rowOfPair N a b).any id = true := by
  rw [List.any_eq_true]
  refine ⟨true, ?_, rfl⟩
  simp only [rowOfPair, List.mem_map, List.mem_range]
  exact ⟨a, ha, by simp⟩

theorem rowOfPair_getD (N a b v : ℕ) :
    (rowOfPair N a b).getD v false = true ↔ v < N ∧ (v = a ∨ v = b) := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hv : v < N
  · rw [List.getElem?_eq_getElem (by simp [rowOfPair, hv]), Option.getD_some]
    simp [rowOfPair, hv]
  · rw [List.getElem?_eq_none (by simp [rowOfPair]; omega)]
    simp [hv]

theorem rowOfRange_length (N lo hi : ℕ) : (rowOfRange N lo hi).length = N := by
  simp [rowOfRange]

theorem rowOfRange_any {N lo hi : ℕ} (hlo : lo < hi) (hloN : lo < N) :
    (rowOfRange N lo hi).any id = true := by
  rw [List.any_eq_true]
  refine ⟨true, ?_, rfl⟩
  simp only [rowOfRange, List.mem_map, List.mem_range]
  exact ⟨lo, hloN, by simp [hlo]⟩

theorem rowOfRange_getD (N lo hi v : ℕ) :
    (rowOfRange N lo hi).getD v false = true ↔ v < N ∧ lo ≤ v ∧ v < hi := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hv : v < N
  · rw [List.getElem?_eq_getElem (by simp [rowOfRange, hv]), Option.getD_some]
    simp [rowOfRange, hv]
  · rw [List.getElem?_eq_none (by simp [rowOfRange]; omega)]
    simp [hv]

/-- System-turn bitvector (`true` = System `0`, `false` = Environment `1`) for `rosnerInstance`. -/
@[expose] def rosnerSysTurn {k : ℕ} (M : FinATMData k) (m : ℕ) : List Bool :=
  let ctrlBlock :=
    List.replicate (M.numQ + 1) true ++
      (true :: (List.finRange M.numQ).map fun q => !M.isUniv q)
  [true] ++
  List.replicate (4 * m) true ++
  ctrlBlock ++
  List.replicate (14 + 9 * k) true ++
  List.replicate (1 + 2 * m) false ++
  [true]

theorem rosnerSysTurn_length {k : ℕ} (M : FinATMData k) (m : ℕ) :
    (rosnerSysTurn M m).length = rosnerNumStates k M.numQ m := by
  rw [rosnerNumStates_eq]
  simp only [rosnerSysTurn, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, List.length_map, List.length_finRange]
  omega

/-- Adjacency matrix for the synchronous `endOfRun` + `a*` Rosner arena. -/
@[expose] def rosnerEdges {k : ℕ} (M : FinATMData k) (m : ℕ) : List (List Bool) :=
  let N := rosnerNumStates k M.numQ m
  let bStart := [rowOfPair N (stAddr 0 true false) (stAddr 0 false true)]
  let bAddr := (List.range m).flatMap fun r =>
    if r + 1 < m then
      [ rowOfPair N (stAddr (r + 1) false false) (stAddr (r + 1) false true),
        rowOfPair N (stAddr (r + 1) false false) (stAddr (r + 1) false true),
        rowOfPair N (stAddr (r + 1) true false) (stAddr (r + 1) false true),
        rowOfPair N (stAddr (r + 1) true false) (stAddr (r + 1) false true) ]
    else
      [ rowOfRange N (stCtrl m M.numQ false 0) (stCtrl m M.numQ false 0 + (M.numQ + 1)),
        rowOfRange N (stCtrl m M.numQ false 0) (stCtrl m M.numQ false 0 + (M.numQ + 1)),
        rowOfRange N (stCtrl m M.numQ true 0) (stCtrl m M.numQ true 0 + (M.numQ + 1)),
        rowOfRange N (stCtrl m M.numQ true 0) (stCtrl m M.numQ true 0 + (M.numQ + 1)) ]
  let bCtrl := List.replicate (2 * (M.numQ + 1))
    (rowOfRange N (offBranch m M.numQ) (offBranch m M.numQ + 2))
  let bBranch := List.replicate 2
    (rowOfRange N (offOut m M.numQ) (offOut m M.numQ + 3))
  let bOut := List.replicate 3
    (rowOfRange N (offInCell m M.numQ) (offInCell m M.numQ + 6))
  let bInCell := List.replicate 6
    (if k = 0 then
      rowOfRange N (offHeadIn k m M.numQ) (offHeadIn k m M.numQ + 3)
     else
      rowOfRange N (offWorkCell m M.numQ) (offWorkCell m M.numQ + 6))
  let bWorkCell := (List.range k).flatMap fun j =>
    List.replicate 6
      (if j + 1 < k then
        rowOfRange N (offWorkCell m M.numQ + 6 * (j + 1)) (offWorkCell m M.numQ + 6 * (j + 2))
       else
        rowOfRange N (offHeadIn k m M.numQ) (offHeadIn k m M.numQ + 3))
  let bHeadIn := List.replicate 3
    (if k = 0 then
      rowOfPair N stStart (stEnd k m M.numQ)
     else
      rowOfRange N (offHeadWork k m M.numQ) (offHeadWork k m M.numQ + 3))
  let bHeadWork := (List.range k).flatMap fun j =>
    List.replicate 3
      (if j + 1 < k then
        rowOfRange N (offHeadWork k m M.numQ + 3 * (j + 1)) (offHeadWork k m M.numQ + 3 * (j + 2))
       else
        rowOfPair N stStart (stEnd k m M.numQ))
  let bEnd := [rowOfPair N (stTarget k m M.numQ 0 false) (stTarget k m M.numQ 0 true)]
  let bTarget := (List.range m).flatMap fun r =>
    if r + 1 < m then
      [ rowOfPair N (stTarget k m M.numQ (r + 1) false) (stTarget k m M.numQ (r + 1) true),
        rowOfPair N (stTarget k m M.numQ (r + 1) false) (stTarget k m M.numQ (r + 1) true) ]
    else
      [ rowOfPair N (stSink k m M.numQ) (stSink k m M.numQ),
        rowOfPair N (stSink k m M.numQ) (stSink k m M.numQ) ]
  let bSink := [rowOfPair N (stSink k m M.numQ) (stSink k m M.numQ)]
  bStart ++ bAddr ++ bCtrl ++ bBranch ++ bOut ++ bInCell ++ bWorkCell ++
    bHeadIn ++ bHeadWork ++ bEnd ++ bTarget ++ bSink

private theorem flatMap_length_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      h x (by simp), ih fun y hy => h y (by simp [hy])]
    ring

theorem rosnerEdges_length {k : ℕ} (M : FinATMData k) (m : ℕ) :
    (rosnerEdges M m).length = rosnerNumStates k M.numQ m := by
  dsimp only [rosnerEdges]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  rw [flatMap_length_const (List.range m) _ 4 (fun _ _ => by split_ifs <;> rfl),
    flatMap_length_const (List.range k) _ 6 (fun _ _ => by simp),
    flatMap_length_const (List.range k) _ 3 (fun _ _ => by simp),
    flatMap_length_const (List.range m) _ 2 (fun _ _ => by split_ifs <;> rfl),
    List.length_range, List.length_range, rosnerNumStates_eq]
  omega

theorem rosnerEdges_row_ok {k : ℕ} (M : FinATMData k) {m : ℕ} (hm : 1 ≤ m)
    {row : List Bool} (hrow : row ∈ rosnerEdges M m) :
    row.length = rosnerNumStates k M.numQ m ∧ row.any id = true := by
  dsimp only [rosnerEdges] at hrow
  have hN := rosnerNumStates_eq k M.numQ m
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range, List.mem_replicate] at hrow
  rcases hrow with (((((((((((rfl | ⟨r, hr, h⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) |
      ⟨_, rfl⟩) | ⟨j, hj, _, rfl⟩) | ⟨_, rfl⟩) | ⟨j, hj, _, rfl⟩) | rfl) | ⟨r, hr, h⟩) | rfl)
  · exact ⟨rowOfPair_length _ _ _, rowOfPair_any (by dsimp [stAddr, b2n]; omega)⟩
  · split_ifs at h with hlt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        exact ⟨rowOfPair_length _ _ _, rowOfPair_any (by dsimp [stAddr, b2n]; omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        exact ⟨rowOfRange_length _ _ _,
          rowOfRange_any (by omega) (by dsimp [stCtrl, offCtrl, b2n]; omega)⟩
  · exact ⟨rowOfRange_length _ _ _,
      rowOfRange_any (by omega) (by dsimp [offBranch, offCtrl]; omega)⟩
  · exact ⟨rowOfRange_length _ _ _,
      rowOfRange_any (by omega) (by dsimp [offOut, offBranch, offCtrl]; omega)⟩
  · exact ⟨rowOfRange_length _ _ _,
      rowOfRange_any (by omega) (by dsimp [offInCell, offOut, offBranch, offCtrl]; omega)⟩
  · split_ifs
    · exact ⟨rowOfRange_length _ _ _,
        rowOfRange_any (by omega)
          (by dsimp [offHeadIn, offWorkCell, offInCell, offOut, offBranch, offCtrl]; omega)⟩
    · exact ⟨rowOfRange_length _ _ _,
        rowOfRange_any (by omega)
          (by dsimp [offWorkCell, offInCell, offOut, offBranch, offCtrl]; omega)⟩
  · split_ifs
    · exact ⟨rowOfRange_length _ _ _,
        rowOfRange_any (by omega)
          (by dsimp [offWorkCell, offInCell, offOut, offBranch, offCtrl]; omega)⟩
    · exact ⟨rowOfRange_length _ _ _,
        rowOfRange_any (by omega)
          (by dsimp [offHeadIn, offWorkCell, offInCell, offOut, offBranch, offCtrl]; omega)⟩
  · split_ifs
    · exact ⟨rowOfPair_length _ _ _, rowOfPair_any (by dsimp [stStart]; omega)⟩
    · exact ⟨rowOfRange_length _ _ _,
        rowOfRange_any (by omega)
          (by dsimp [offHeadWork, offHeadIn, offWorkCell, offInCell, offOut, offBranch, offCtrl]
              omega)⟩
  · split_ifs
    · exact ⟨rowOfRange_length _ _ _,
        rowOfRange_any (by omega)
          (by dsimp [offHeadWork, offHeadIn, offWorkCell, offInCell, offOut, offBranch, offCtrl]
              omega)⟩
    · exact ⟨rowOfPair_length _ _ _, rowOfPair_any (by dsimp [stStart]; omega)⟩
  · exact ⟨rowOfPair_length _ _ _,
      rowOfPair_any (by
        dsimp [stTarget, offEnd, offHeadWork, offHeadIn, offWorkCell, offInCell, offOut,
          offBranch, offCtrl, b2n]
        omega)⟩
  · split_ifs at h with hlt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;>
        exact ⟨rowOfPair_length _ _ _,
          rowOfPair_any (by
            dsimp [stTarget, offEnd, offHeadWork, offHeadIn, offWorkCell, offInCell, offOut,
              offBranch, offCtrl, b2n]
            omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;>
        exact ⟨rowOfPair_length _ _ _,
          rowOfPair_any (by
            dsimp [stSink, offEnd, offHeadWork, offHeadIn, offWorkCell, offInCell, offOut,
              offBranch, offCtrl]
            omega)⟩
  · exact ⟨rowOfPair_length _ _ _,
      rowOfPair_any (by
        dsimp [stSink, offEnd, offHeadWork, offHeadIn, offWorkCell, offInCell, offOut,
          offBranch, offCtrl]
        omega)⟩

/-- Atomic proposition label lists for every state of the Rosner arena. -/
@[expose] def rosnerLabels (k numQ m : ℕ) : List (List ℕ) :=
  let cellSyms : List (List ℕ) :=
    [[apSym 0], [apSym 0, apHead], [apSym 1], [apSym 1, apHead], [apSym 2], [apSym 2, apHead]]
  let headSyms : List (List ℕ) := [[apSym 0], [apSym 1], [apSym 2]]
  let bCtrl :=
    ((List.range (numQ + 1)).map fun q => [apQ q]) ++
      ((List.range (numQ + 1)).map fun q => [apQ q, apAddr0])
  let bMid :=
    [[], [apBranch1]] ++
    [[apOut 0], [apOut 1], [apOut 2]] ++
    cellSyms ++
    ((List.range k).flatMap fun _ => cellSyms) ++
    headSyms ++
    ((List.range k).flatMap fun _ => headSyms)
  [[apStart]] ++
  ((List.range m).flatMap fun _ => [[], [apBit1], [], [apBit1]]) ++
  bCtrl ++
  bMid ++
  [[apEnd]] ++
  ((List.range m).flatMap fun _ => [[], [apBit1]]) ++
  [[]]

theorem rosnerLabels_length (k numQ m : ℕ) :
    (rosnerLabels k numQ m).length = rosnerNumStates k numQ m := by
  dsimp only [rosnerLabels]
  have h1 := flatMap_length_const (List.range m) (fun _ => [[], [apBit1], [], [apBit1]]) 4
    fun _ _ => rfl
  have h2 := flatMap_length_const (List.range k)
    (fun _ => [[apSym 0], [apSym 0, apHead], [apSym 1], [apSym 1, apHead],
      [apSym 2], [apSym 2, apHead]]) 6 fun _ _ => rfl
  have h3 := flatMap_length_const (List.range k)
    (fun _ => [[apSym 0], [apSym 1], [apSym 2]]) 3 fun _ _ => rfl
  have h4 := flatMap_length_const (List.range m) (fun _ => [[], [apBit1]]) 2 fun _ _ => rfl
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_range, h1, h2, h3, h4, rosnerNumStates_eq]
  omega

/-! ### Polynomial-Size LTL Specification `rosnerLTL` -/

/-- `X^{off + 1 + r} apBit1`: bit `r` of the address of the cell starting at tick `off`. -/
@[expose] def bitAt (off r : ℕ) : LTLFormula ℕ :=
  ltlNextIter (off + 1 + r) (.atom apBit1)

/-- Address at offset `off` equals the `m`-bit binary value `val`. -/
@[expose] def eqConstAt (off m val : ℕ) : LTLFormula ℕ :=
  ltlAndList ((List.range m).map fun r =>
    if val.testBit r then bitAt off r else .not (bitAt off r))

/-- Address at offset `off` is `2 ^ m - 1` (all `m` bits are `1`). -/
@[expose] def allOnesAt (off m : ℕ) : LTLFormula ℕ :=
  ltlAndList ((List.range m).map fun r => bitAt off r)

/-- Binary increment mod `2 ^ m` from the cell at offset `0` to the cell at offset `L`. -/
@[expose] def addrSucc (m L : ℕ) : LTLFormula ℕ :=
  ltlAndList ((List.range m).map fun r =>
    let carry := ltlAndList ((List.range r).map fun j => bitAt 0 j)
    ltlAnd
      (ltlImp carry (ltlIff (bitAt L r) (.not (bitAt 0 r))))
      (ltlImp (.not carry) (ltlIff (bitAt L r) (bitAt 0 r))))

/-- Match transition context `ctx = (q, br, headIn, headWork)` at the cell starting at `0`. -/
@[expose] def matchCtxAt {k numQ : ℕ} (m : ℕ) (ctx : ActionCtx k numQ) : LTLFormula ℕ :=
  let (q, br, hIn, hW) := ctx
  ltlAnd (ltlNextIter (m + 1) (.atom (apQ q.val))) <|
  ltlAnd (if br then ltlNextIter (m + 2) (.atom apBranch1)
          else .not (ltlNextIter (m + 2) (.atom apBranch1))) <|
  ltlAnd (ltlNextIter (m + 5 + k) (.atom (apSym hIn.val))) <|
    ltlAndList ((List.finRange k).map fun j =>
      ltlNextIter (m + 6 + k + j.val) (.atom (apSym (hW j).val)))

/-- Formula 1: `◇ apEnd`. -/
@[expose] def ltlEndReached : LTLFormula ℕ :=
  ltlEventually (.atom apEnd)

/-- Formula 2: `stEnd` may only be entered after a complete accepting halted configuration `C_T`. -/
@[expose] def ltlEndLegal (k m : ℕ) : LTLFormula ℕ :=
  let L := rosnerPeriod k m
  ltlAlways (ltlImp (.atom apStart) (ltlImp (ltlNextIter L (.atom apEnd))
    (ltlAnd (ltlNextIter (m + 1) (.atom (apQ 0)))
      (ltlAnd (ltlNextIter (m + 3) (.atom (apOut 1))) (allOnesAt 0 m)))))

/-- Formula 3: address starts at `0` and increments by `1 mod 2 ^ m` at every non-final cell. -/
@[expose] def ltlAddr (k m : ℕ) : LTLFormula ℕ :=
  let L := rosnerPeriod k m
  ltlAnd (ltlNextIter (m + 1) (.atom apAddr0))
    (ltlAlways (ltlImp (ltlAnd (.atom apStart) (.not (ltlNextIter L (.atom apEnd))))
      (addrSucc m L)))

/-- Formula 4: within a single configuration, `(q, br, out, headIn, headWork)` remain constant. -/
@[expose] def ltlCtrlSame (k numQ m : ℕ) : LTLFormula ℕ :=
  let L := rosnerPeriod k m
  let sameQ := ltlAndList ((List.range (numQ + 1)).map fun q =>
    ltlImp (ltlNextIter (m + 1) (.atom (apQ q))) (ltlNextIter (L + m + 1) (.atom (apQ q))))
  let sameBr := ltlIff (ltlNextIter (m + 2) (.atom apBranch1))
    (ltlNextIter (L + m + 2) (.atom apBranch1))
  let sameOut := ltlAndList ((List.range 3).map fun o =>
    ltlImp (ltlNextIter (m + 3) (.atom (apOut o))) (ltlNextIter (L + m + 3) (.atom (apOut o))))
  let sameHIn := ltlAndList ((List.range 3).map fun s =>
    ltlImp (ltlNextIter (m + 5 + k) (.atom (apSym s)))
      (ltlNextIter (L + m + 5 + k) (.atom (apSym s))))
  let sameHW := ltlAndList ((List.finRange k).map fun j =>
    ltlAndList ((List.range 3).map fun s =>
      ltlImp (ltlNextIter (m + 6 + k + j.val) (.atom (apSym s)))
        (ltlNextIter (L + m + 6 + k + j.val) (.atom (apSym s)))))
  ltlAlways (ltlImp
    (ltlAnd (.atom apStart)
      (ltlAnd (.not (ltlNextIter L (.atom apEnd)))
        (.not (ltlNextIter (L + m + 1) (.atom apAddr0)))))
    (ltlAnd sameQ (ltlAnd sameBr (ltlAnd sameOut (ltlAnd sameHIn sameHW)))))

/-- Formula 5: whenever a head is present at a cell, the announced head symbol equals the cell's
symbol. -/
@[expose] def ltlHeadReadMatch (k m : ℕ) : LTLFormula ℕ :=
  let matchIn := ltlAndList ((List.range 3).map fun s =>
    ltlImp (ltlAnd (ltlNextIter (m + 4) (.atom apHead)) (ltlNextIter (m + 4) (.atom (apSym s))))
      (ltlNextIter (m + 5 + k) (.atom (apSym s))))
  let matchW := ltlAndList ((List.finRange k).map fun j =>
    ltlAndList ((List.range 3).map fun s =>
      ltlImp
        (ltlAnd (ltlNextIter (m + 5 + j.val) (.atom apHead))
          (ltlNextIter (m + 5 + j.val) (.atom (apSym s))))
        (ltlNextIter (m + 6 + k + j.val) (.atom (apSym s)))))
  ltlAlways (ltlImp (.atom apStart) (ltlAnd matchIn matchW))

/-- Next `(q', o')` for transition context `ctx` and output tracker `o`. -/
@[expose] def ctxNextQOut {k : ℕ} (M : FinATMData k) (ctx : ActionCtx k M.numQ) (o : Fin 3) :
    Fin (M.numQ + 1) × Fin 3 :=
  match ctx.1 with
  | ⟨0, _⟩ => (0, o)
  | ⟨q + 1, hq⟩ =>
    let res := M.step ⟨q, by omega⟩ ctx.2.2.1 ctx.2.2.2 ctx.2.1
    (res.1, outTrackStep o res.2.2.2)

/-- Formula 6: at configuration boundaries `(t, 2^m - 1) → (t + 1, 0)`, control state and output
tracker follow `M.step`. -/
@[expose] def ltlCtrlStep {k : ℕ} (M : FinATMData k) (m : ℕ) : LTLFormula ℕ :=
  let L := rosnerPeriod k m
  let body := ltlAndList ((allActionCtx k M.numQ).map fun ctx =>
    ltlAndList ((List.finRange 3).map fun o =>
      let (q', o') := ctxNextQOut M ctx o
      ltlImp (ltlAnd (matchCtxAt m ctx) (ltlNextIter (m + 3) (.atom (apOut o.val))))
        (ltlAnd (ltlNextIter (L + m + 1) (.atom (apQ q'.val)))
          (ltlNextIter (L + m + 3) (.atom (apOut o'.val))))))
  ltlAlways (ltlImp
    (ltlAnd (.atom apStart)
      (ltlAnd (.not (ltlNextIter L (.atom apEnd))) (ltlNextIter (L + m + 1) (.atom apAddr0))))
    body)

/-- Initial-configuration cell constraint at every cell of `C_0`. -/
@[expose] def initCellCond {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) (w : List Bool) : LTLFormula ℕ :=
  let m := rosnerAddrBits c₁ c₂ w.length
  let shift := rosnerShift c₁ c₂ w.length
  let inPosConds := (List.range w.length).map fun p =>
    ltlImp (eqConstAt 0 m (1 + p))
      (ltlNextIter (m + 4) (.atom (apSym (symToFin (some (w.getD p false))).val)))
  let inAnyPos := ltlOrList ((List.range w.length).map fun p => eqConstAt 0 m (1 + p))
  let inBlank := ltlImp (.not inAnyPos) (ltlNextIter (m + 4) (.atom (apSym 0)))
  let workConds := ltlAndList ((List.finRange k).map fun j =>
    ltlAnd (ltlNextIter (m + 5 + j.val) (.atom (apSym 0)))
      (ltlIff (ltlNextIter (m + 5 + j.val) (.atom apHead)) (eqConstAt 0 m shift)))
  ltlAnd (ltlNextIter (m + 1) (.atom (apQ (1 + M.q₀.val)))) <|
  ltlAnd (ltlNextIter (m + 3) (.atom (apOut 0))) <|
  ltlAnd (ltlIff (ltlNextIter (m + 4) (.atom apHead)) (eqConstAt 0 m 1)) <|
  ltlAnd (ltlAndList inPosConds) <|
  ltlAnd inBlank workConds

/-- Formula 7: configuration `C_0` equals `Cfg.init q₀ w` at all `2 ^ m` cells. -/
@[expose] def ltlInit {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) (w : List Bool) : LTLFormula ℕ :=
  let c0 := initCellCond M c₁ c₂ w
  let m := rosnerAddrBits c₁ c₂ w.length
  ltlAnd c0
    (.next (.untl (ltlImp (.atom apStart) c0)
      (.or (.atom apEnd) (ltlAnd (.atom apStart) (ltlNextIter (m + 1) (.atom apAddr0))))))

/-- Address of the cell at offset `off` matches Environment's post-run target `a*`. -/
@[expose] def isTargetAt (off m : ℕ) : LTLFormula ℕ :=
  ltlAndList ((List.range m).map fun r =>
    ltlIff (bitAt off r) (ltlEventually (ltlAnd (.atom apEnd) (bitAt 0 r))))

/-- Property `P` holds at the next cell with address `a*` after offset `off` (or vacuously if
`apEnd` is reached first). -/
@[expose] def nextTargetFrom (off m : ℕ) (P : LTLFormula ℕ) : LTLFormula ℕ :=
  ltlNextIter off
    (.untl (ltlAnd (.not (ltlAnd (.atom apStart) (isTargetAt 0 m))) (.not (.atom apEnd)))
      (.or (.atom apEnd) (ltlAnd (.atom apStart) (ltlAnd (isTargetAt 0 m) P))))

/-- Helper: enforce `nextTargetFrom off m (P) ↔ cond`. -/
@[expose] def targetIff (off m : ℕ) (cond P : LTLFormula ℕ) : LTLFormula ℕ :=
  ltlAnd (ltlImp cond (nextTargetFrom off m P))
    (ltlImp (.not cond) (nextTargetFrom off m (.not P)))

/-- Input move direction for transition context `ctx`. -/
@[expose] def ctxInDir {k : ℕ} (M : FinATMData k) (ctx : ActionCtx k M.numQ) : SignType :=
  match ctx.1 with
  | ⟨0, _⟩ => .zero
  | ⟨q + 1, hq⟩ => (M.step ⟨q, by omega⟩ ctx.2.2.1 ctx.2.2.2 ctx.2.1).2.1

/-- Work tape `j` action `(writeOpt, dir)` for transition context `ctx`. -/
@[expose] def ctxWorkAct {k : ℕ} (M : FinATMData k) (ctx : ActionCtx k M.numQ) (j : Fin k) :
    Option (Fin 3) × SignType :=
  match ctx.1 with
  | ⟨0, _⟩ => (none, .zero)
  | ⟨q + 1, hq⟩ => (M.step ⟨q, by omega⟩ ctx.2.2.1 ctx.2.2.2 ctx.2.1).2.2.1 j

/-- Cell transition check at target `a* = 0` for fixed `ctx`. -/
@[expose] def targetCtxStep0 {k : ℕ} (M : FinATMData k) (m : ℕ) (ctx : ActionCtx k M.numQ) :
    LTLFormula ℕ :=
  let L := rosnerPeriod k m
  let inSymCheck := ltlAndList ((List.range 3).map fun s =>
    ltlImp (ltlNextIter (m + 4) (.atom (apSym s)))
      (nextTargetFrom 1 m (ltlNextIter (m + 4) (.atom (apSym s)))))
  let inHeadCond : LTLFormula ℕ :=
    match ctxInDir M ctx with
    | .pos => ltlFF
    | .zero => ltlNextIter (m + 4) (.atom apHead)
    | .neg => .or (ltlNextIter (m + 4) (.atom apHead)) (ltlNextIter (L + m + 4) (.atom apHead))
  let inHeadCheck := targetIff 1 m inHeadCond (ltlNextIter (m + 4) (.atom apHead))
  let workChecks := ltlAndList ((List.finRange k).map fun j =>
    let (wOpt, wDir) := ctxWorkAct M ctx j
    let keepSym := ltlAndList ((List.range 3).map fun s =>
      ltlImp (ltlNextIter (m + 5 + j.val) (.atom (apSym s)))
        (nextTargetFrom 1 m (ltlNextIter (m + 5 + j.val) (.atom (apSym s)))))
    let symCheck :=
      match wOpt with
      | none => keepSym
      | some wSym =>
        ltlAnd
          (ltlImp (ltlNextIter (m + 5 + j.val) (.atom apHead))
            (nextTargetFrom 1 m (ltlNextIter (m + 5 + j.val) (.atom (apSym wSym.val)))))
          (ltlImp (.not (ltlNextIter (m + 5 + j.val) (.atom apHead))) keepSym)
    let wHeadCond : LTLFormula ℕ :=
      match wDir with
      | .pos => ltlFF
      | .zero => ltlNextIter (m + 5 + j.val) (.atom apHead)
      | .neg => ltlNextIter (L + m + 5 + j.val) (.atom apHead)
    let headCheck := targetIff 1 m wHeadCond (ltlNextIter (m + 5 + j.val) (.atom apHead))
    ltlAnd symCheck headCheck)
  ltlImp (matchCtxAt m ctx) (ltlAnd inSymCheck (ltlAnd inHeadCheck workChecks))

/-- Cell transition check at target `a* > 0` (at cell `i` whose successor `i + 1` has `a*`) for
fixed `ctx`. -/
@[expose] def targetCtxStepPos {k : ℕ} (M : FinATMData k) (wLen m : ℕ) (ctx : ActionCtx k M.numQ) :
    LTLFormula ℕ :=
  let L := rosnerPeriod k m
  let isRightBdy := eqConstAt L m (wLen + 1)
  let isPastRight := eqConstAt L m (wLen + 2)
  let isMax := allOnesAt L m
  let inSymCheck := ltlAndList ((List.range 3).map fun s =>
    ltlImp (ltlNextIter (L + m + 4) (.atom (apSym s)))
      (nextTargetFrom (L + 1) m (ltlNextIter (m + 4) (.atom (apSym s)))))
  let inHeadCond : LTLFormula ℕ :=
    match ctxInDir M ctx with
    | .zero => ltlAnd (.not isPastRight) (ltlNextIter (L + m + 4) (.atom apHead))
    | .pos =>
      ltlAnd (.not isPastRight)
        (.or (ltlNextIter (m + 4) (.atom apHead))
          (ltlAnd isRightBdy (ltlNextIter (L + m + 4) (.atom apHead))))
    | .neg => ltlAnd (.not isMax) (ltlNextIter (2 * L + m + 4) (.atom apHead))
  let inHeadCheck := targetIff (L + 1) m inHeadCond (ltlNextIter (m + 4) (.atom apHead))
  let workChecks := ltlAndList ((List.finRange k).map fun j =>
    let (wOpt, wDir) := ctxWorkAct M ctx j
    let keepSym := ltlAndList ((List.range 3).map fun s =>
      ltlImp (ltlNextIter (L + m + 5 + j.val) (.atom (apSym s)))
        (nextTargetFrom (L + 1) m (ltlNextIter (m + 5 + j.val) (.atom (apSym s)))))
    let symCheck :=
      match wOpt with
      | none => keepSym
      | some wSym =>
        ltlAnd
          (ltlImp (ltlNextIter (L + m + 5 + j.val) (.atom apHead))
            (nextTargetFrom (L + 1) m (ltlNextIter (m + 5 + j.val) (.atom (apSym wSym.val)))))
          (ltlImp (.not (ltlNextIter (L + m + 5 + j.val) (.atom apHead))) keepSym)
    let wHeadCond : LTLFormula ℕ :=
      match wDir with
      | .pos => ltlNextIter (m + 5 + j.val) (.atom apHead)
      | .zero => ltlNextIter (L + m + 5 + j.val) (.atom apHead)
      | .neg => ltlAnd (.not isMax) (ltlNextIter (2 * L + m + 5 + j.val) (.atom apHead))
    let headCheck := targetIff (L + 1) m wHeadCond (ltlNextIter (m + 5 + j.val) (.atom apHead))
    ltlAnd symCheck headCheck)
  ltlImp (matchCtxAt m ctx) (ltlAnd inSymCheck (ltlAnd inHeadCheck workChecks))

/-- Formula 8a: delayed cell-transition check when `a* = 0`. -/
@[expose] def ltlTargetStep0 {k : ℕ} (M : FinATMData k) (m : ℕ) : LTLFormula ℕ :=
  ltlAlways (ltlImp
    (ltlAnd (.atom apStart) (ltlAnd (ltlNextIter (m + 1) (.atom apAddr0)) (isTargetAt 0 m)))
    (ltlAndList ((allActionCtx k M.numQ).map fun ctx => targetCtxStep0 M m ctx)))

/-- Formula 8b: delayed cell-transition check when `a* > 0`. -/
@[expose] def ltlTargetStepPos {k : ℕ} (M : FinATMData k) (wLen m : ℕ) : LTLFormula ℕ :=
  let L := rosnerPeriod k m
  ltlAlways (ltlImp
    (ltlAnd (.atom apStart)
      (ltlAnd (.not (ltlNextIter L (.atom apEnd)))
        (ltlAnd (.not (ltlNextIter (L + m + 1) (.atom apAddr0))) (isTargetAt L m))))
    (ltlAndList ((allActionCtx k M.numQ).map fun ctx => targetCtxStepPos M wLen m ctx)))

/-- Complete polynomial-size LTL specification for the Rosner reduction. -/
@[expose] def rosnerLTL {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) (w : List Bool) : LTLFormula ℕ :=
  let m := rosnerAddrBits c₁ c₂ w.length
  ltlAnd ltlEndReached <|
  ltlAnd (ltlEndLegal k m) <|
  ltlAnd (ltlAddr k m) <|
  ltlAnd (ltlCtrlSame k M.numQ m) <|
  ltlAnd (ltlHeadReadMatch k m) <|
  ltlAnd (ltlCtrlStep M m) <|
  ltlAnd (ltlInit M c₁ c₂ w) <|
  ltlAnd (ltlTargetStep0 M m) (ltlTargetStepPos M w.length m)

/-- Resulting `BoundedCarefulInstance` of the `ASPACE(2 ^ n)` reduction on binary input `w`. -/
@[expose] def rosnerInstance {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) (w : List Bool) :
    BoundedCarefulInstance :=
  let m := rosnerAddrBits c₁ c₂ w.length
  toCareful2P (rosnerNumStates k M.numQ m) stStart
    (rosnerSysTurn M m) (rosnerEdges M m) (rosnerLabels k M.numQ m) (rosnerLTL M c₁ c₂ w)

theorem rosnerInstance_wellFormed {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) (w : List Bool) :
    (rosnerInstance M c₁ c₂ w).WellFormed := by
  let m := rosnerAddrBits c₁ c₂ w.length
  have hm : 1 ≤ m := le_trans (by decide) (rosnerAddrBits_ge_four c₁ c₂ w.length)
  have hN : 0 < rosnerNumStates k M.numQ m := by rw [rosnerNumStates_eq]; omega
  exact toCareful2P_wellFormed (rosnerLTL M c₁ c₂ w) hN (by dsimp [stStart]; omega)
    (rosnerSysTurn_length M m) (rosnerEdges_length M m)
    (fun row hrow => rosnerEdges_row_ok M hm hrow) (rosnerLabels_length k M.numQ m)

/-! ### Semantic Equation Lemmas for Rosner Arena and LTL Builders -/

theorem rosnerSysTurn_eq {k : ℕ} (M : FinATMData k) (m : ℕ) :
    rosnerSysTurn M m =
      [true] ++ List.replicate (4 * m) true ++
        (List.replicate (M.numQ + 1) true ++
          (true :: (List.finRange M.numQ).map fun q => !M.isUniv q)) ++
        List.replicate (14 + 9 * k) true ++ List.replicate (1 + 2 * m) false ++ [true] := by rfl

theorem rosnerEdges_eq {k : ℕ} (M : FinATMData k) (m : ℕ) :
    rosnerEdges M m =
      let N := rosnerNumStates k M.numQ m
      [rowOfPair N (stAddr 0 true false) (stAddr 0 false true)] ++
      ((List.range m).flatMap fun r =>
        if r + 1 < m then
          [ rowOfPair N (stAddr (r + 1) false false) (stAddr (r + 1) false true),
            rowOfPair N (stAddr (r + 1) false false) (stAddr (r + 1) false true),
            rowOfPair N (stAddr (r + 1) true false) (stAddr (r + 1) false true),
            rowOfPair N (stAddr (r + 1) true false) (stAddr (r + 1) false true) ]
        else
          [ rowOfRange N (stCtrl m M.numQ false 0) (stCtrl m M.numQ false 0 + (M.numQ + 1)),
            rowOfRange N (stCtrl m M.numQ false 0) (stCtrl m M.numQ false 0 + (M.numQ + 1)),
            rowOfRange N (stCtrl m M.numQ true 0) (stCtrl m M.numQ true 0 + (M.numQ + 1)),
            rowOfRange N (stCtrl m M.numQ true 0) (stCtrl m M.numQ true 0 + (M.numQ + 1)) ]) ++
      List.replicate (2 * (M.numQ + 1))
        (rowOfRange N (offBranch m M.numQ) (offBranch m M.numQ + 2)) ++
      List.replicate 2 (rowOfRange N (offOut m M.numQ) (offOut m M.numQ + 3)) ++
      List.replicate 3 (rowOfRange N (offInCell m M.numQ) (offInCell m M.numQ + 6)) ++
      List.replicate 6
        (if k = 0 then rowOfRange N (offHeadIn k m M.numQ) (offHeadIn k m M.numQ + 3)
         else rowOfRange N (offWorkCell m M.numQ) (offWorkCell m M.numQ + 6)) ++
      ((List.range k).flatMap fun j =>
        List.replicate 6
          (if j + 1 < k then
            rowOfRange N (offWorkCell m M.numQ + 6 * (j + 1)) (offWorkCell m M.numQ + 6 * (j + 2))
           else rowOfRange N (offHeadIn k m M.numQ) (offHeadIn k m M.numQ + 3))) ++
      List.replicate 3
        (if k = 0 then rowOfPair N stStart (stEnd k m M.numQ)
         else rowOfRange N (offHeadWork k m M.numQ) (offHeadWork k m M.numQ + 3)) ++
      ((List.range k).flatMap fun j =>
        List.replicate 3
          (if j + 1 < k then
            rowOfRange N (offHeadWork k m M.numQ + 3 * (j + 1))
              (offHeadWork k m M.numQ + 3 * (j + 2))
           else rowOfPair N stStart (stEnd k m M.numQ))) ++
      [rowOfPair N (stTarget k m M.numQ 0 false) (stTarget k m M.numQ 0 true)] ++
      ((List.range m).flatMap fun r =>
        if r + 1 < m then
          [ rowOfPair N (stTarget k m M.numQ (r + 1) false) (stTarget k m M.numQ (r + 1) true),
            rowOfPair N (stTarget k m M.numQ (r + 1) false) (stTarget k m M.numQ (r + 1) true) ]
        else
          [ rowOfPair N (stSink k m M.numQ) (stSink k m M.numQ),
            rowOfPair N (stSink k m M.numQ) (stSink k m M.numQ) ]) ++
      [rowOfPair N (stSink k m M.numQ) (stSink k m M.numQ)] := by rfl

theorem rosnerLabels_eq (k numQ m : ℕ) :
    rosnerLabels k numQ m =
      let cellSyms : List (List ℕ) :=
        [[apSym 0], [apSym 0, apHead], [apSym 1], [apSym 1, apHead], [apSym 2], [apSym 2, apHead]]
      let headSyms : List (List ℕ) := [[apSym 0], [apSym 1], [apSym 2]]
      [[apStart]] ++ ((List.range m).flatMap fun _ => [[], [apBit1], [], [apBit1]]) ++
      (((List.range (numQ + 1)).map fun q => [apQ q]) ++
        ((List.range (numQ + 1)).map fun q => [apQ q, apAddr0])) ++
      ([[], [apBranch1]] ++ [[apOut 0], [apOut 1], [apOut 2]] ++ cellSyms ++
        ((List.range k).flatMap fun _ => cellSyms) ++ headSyms ++
        ((List.range k).flatMap fun _ => headSyms)) ++
      [[apEnd]] ++ ((List.range m).flatMap fun _ => [[], [apBit1]]) ++ [[]] := by rfl

theorem bitAt_eq (off r : ℕ) : bitAt off r = ltlNextIter (off + 1 + r) (.atom apBit1) := by rfl

theorem eqConstAt_eq (off m val : ℕ) :
    eqConstAt off m val = ltlAndList ((List.range m).map fun r =>
      if val.testBit r then bitAt off r else .not (bitAt off r)) := by rfl

theorem allOnesAt_eq (off m : ℕ) :
    allOnesAt off m = ltlAndList ((List.range m).map fun r => bitAt off r) := by rfl

theorem addrSucc_eq (m L : ℕ) :
    addrSucc m L = ltlAndList ((List.range m).map fun r =>
      let carry := ltlAndList ((List.range r).map fun j => bitAt 0 j)
      ltlAnd (ltlImp carry (ltlIff (bitAt L r) (.not (bitAt 0 r))))
        (ltlImp (.not carry) (ltlIff (bitAt L r) (bitAt 0 r)))) := by rfl

theorem matchCtxAt_eq {k numQ : ℕ} (m : ℕ) (ctx : ActionCtx k numQ) :
    matchCtxAt m ctx =
      let (q, br, hIn, hW) := ctx
      ltlAnd (ltlNextIter (m + 1) (.atom (apQ q.val))) <|
      ltlAnd (if br then ltlNextIter (m + 2) (.atom apBranch1)
              else .not (ltlNextIter (m + 2) (.atom apBranch1))) <|
      ltlAnd (ltlNextIter (m + 5 + k) (.atom (apSym hIn.val))) <|
        ltlAndList ((List.finRange k).map fun j =>
          ltlNextIter (m + 6 + k + j.val) (.atom (apSym (hW j).val))) := by rfl

theorem ltlEndReached_eq : ltlEndReached = ltlEventually (.atom apEnd) := by rfl

theorem ltlEndLegal_eq (k m : ℕ) :
    ltlEndLegal k m =
      ltlAlways (ltlImp (.atom apStart) (ltlImp (ltlNextIter (rosnerPeriod k m) (.atom apEnd))
        (ltlAnd (ltlNextIter (m + 1) (.atom (apQ 0)))
          (ltlAnd (ltlNextIter (m + 3) (.atom (apOut 1))) (allOnesAt 0 m))))) := by rfl

theorem ltlAddr_eq (k m : ℕ) :
    ltlAddr k m =
      ltlAnd (ltlNextIter (m + 1) (.atom apAddr0))
        (ltlAlways (ltlImp
          (ltlAnd (.atom apStart) (.not (ltlNextIter (rosnerPeriod k m) (.atom apEnd))))
          (addrSucc m (rosnerPeriod k m)))) := by rfl

theorem ltlCtrlSame_eq (k numQ m : ℕ) :
    ltlCtrlSame k numQ m =
      let L := rosnerPeriod k m
      let sameQ := ltlAndList ((List.range (numQ + 1)).map fun q =>
        ltlImp (ltlNextIter (m + 1) (.atom (apQ q))) (ltlNextIter (L + m + 1) (.atom (apQ q))))
      let sameBr := ltlIff (ltlNextIter (m + 2) (.atom apBranch1))
        (ltlNextIter (L + m + 2) (.atom apBranch1))
      let sameOut := ltlAndList ((List.range 3).map fun o =>
        ltlImp (ltlNextIter (m + 3) (.atom (apOut o))) (ltlNextIter (L + m + 3) (.atom (apOut o))))
      let sameHIn := ltlAndList ((List.range 3).map fun s =>
        ltlImp (ltlNextIter (m + 5 + k) (.atom (apSym s)))
          (ltlNextIter (L + m + 5 + k) (.atom (apSym s))))
      let sameHW := ltlAndList ((List.finRange k).map fun j =>
        ltlAndList ((List.range 3).map fun s =>
          ltlImp (ltlNextIter (m + 6 + k + j.val) (.atom (apSym s)))
            (ltlNextIter (L + m + 6 + k + j.val) (.atom (apSym s)))))
      ltlAlways (ltlImp
        (ltlAnd (.atom apStart)
          (ltlAnd (.not (ltlNextIter L (.atom apEnd)))
            (.not (ltlNextIter (L + m + 1) (.atom apAddr0)))))
        (ltlAnd sameQ (ltlAnd sameBr (ltlAnd sameOut (ltlAnd sameHIn sameHW))))) := by rfl

theorem ltlHeadReadMatch_eq (k m : ℕ) :
    ltlHeadReadMatch k m =
      let matchIn := ltlAndList ((List.range 3).map fun s =>
        ltlImp (ltlAnd (ltlNextIter (m + 4) (.atom apHead)) (ltlNextIter (m + 4) (.atom (apSym s))))
          (ltlNextIter (m + 5 + k) (.atom (apSym s))))
      let matchW := ltlAndList ((List.finRange k).map fun j =>
        ltlAndList ((List.range 3).map fun s =>
          ltlImp
            (ltlAnd (ltlNextIter (m + 5 + j.val) (.atom apHead))
              (ltlNextIter (m + 5 + j.val) (.atom (apSym s))))
            (ltlNextIter (m + 6 + k + j.val) (.atom (apSym s)))))
      ltlAlways (ltlImp (.atom apStart) (ltlAnd matchIn matchW)) := by rfl

theorem ctxNextQOut_zero {k : ℕ} (M : FinATMData k) (br : Bool) (hIn : Fin 3)
    (hW : Fin k → Fin 3) (o : Fin 3) :
    ctxNextQOut M (0, br, hIn, hW) o = (0, o) := by rfl

theorem ctxNextQOut_succ {k : ℕ} (M : FinATMData k) (q : ℕ) (hq : q + 1 < M.numQ + 1)
    (br : Bool) (hIn : Fin 3) (hW : Fin k → Fin 3) (o : Fin 3) :
    ctxNextQOut M (⟨q + 1, hq⟩, br, hIn, hW) o =
      let res := M.step ⟨q, by omega⟩ hIn hW br
      (res.1, outTrackStep o res.2.2.2) := by rfl

theorem ltlCtrlStep_eq {k : ℕ} (M : FinATMData k) (m : ℕ) :
    ltlCtrlStep M m =
      let L := rosnerPeriod k m
      let body := ltlAndList ((allActionCtx k M.numQ).map fun ctx =>
        ltlAndList ((List.finRange 3).map fun o =>
          let (q', o') := ctxNextQOut M ctx o
          ltlImp (ltlAnd (matchCtxAt m ctx) (ltlNextIter (m + 3) (.atom (apOut o.val))))
            (ltlAnd (ltlNextIter (L + m + 1) (.atom (apQ q'.val)))
              (ltlNextIter (L + m + 3) (.atom (apOut o'.val))))))
      ltlAlways (ltlImp
        (ltlAnd (.atom apStart)
          (ltlAnd (.not (ltlNextIter L (.atom apEnd))) (ltlNextIter (L + m + 1) (.atom apAddr0))))
        body) := by rfl

theorem initCellCond_eq {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) (w : List Bool) :
    initCellCond M c₁ c₂ w =
      let m := rosnerAddrBits c₁ c₂ w.length
      let shift := rosnerShift c₁ c₂ w.length
      let inPosConds := (List.range w.length).map fun p =>
        ltlImp (eqConstAt 0 m (1 + p))
          (ltlNextIter (m + 4) (.atom (apSym (symToFin (some (w.getD p false))).val)))
      let inAnyPos := ltlOrList ((List.range w.length).map fun p => eqConstAt 0 m (1 + p))
      let inBlank := ltlImp (.not inAnyPos) (ltlNextIter (m + 4) (.atom (apSym 0)))
      let workConds := ltlAndList ((List.finRange k).map fun j =>
        ltlAnd (ltlNextIter (m + 5 + j.val) (.atom (apSym 0)))
          (ltlIff (ltlNextIter (m + 5 + j.val) (.atom apHead)) (eqConstAt 0 m shift)))
      ltlAnd (ltlNextIter (m + 1) (.atom (apQ (1 + M.q₀.val)))) <|
      ltlAnd (ltlNextIter (m + 3) (.atom (apOut 0))) <|
      ltlAnd (ltlIff (ltlNextIter (m + 4) (.atom apHead)) (eqConstAt 0 m 1)) <|
      ltlAnd (ltlAndList inPosConds) <|
      ltlAnd inBlank workConds := by rfl

theorem ltlInit_eq {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) (w : List Bool) :
    ltlInit M c₁ c₂ w =
      let c0 := initCellCond M c₁ c₂ w
      let m := rosnerAddrBits c₁ c₂ w.length
      ltlAnd c0 (.next (.untl (ltlImp (.atom apStart) c0)
        (.or (.atom apEnd) (ltlAnd (.atom apStart) (ltlNextIter (m + 1) (.atom apAddr0)))))) := by
  rfl

theorem isTargetAt_eq (off m : ℕ) :
    isTargetAt off m = ltlAndList ((List.range m).map fun r =>
      ltlIff (bitAt off r) (ltlEventually (ltlAnd (.atom apEnd) (bitAt 0 r)))) := by rfl

theorem nextTargetFrom_eq (off m : ℕ) (P : LTLFormula ℕ) :
    nextTargetFrom off m P =
      ltlNextIter off
        (.untl (ltlAnd (.not (ltlAnd (.atom apStart) (isTargetAt 0 m))) (.not (.atom apEnd)))
          (.or (.atom apEnd) (ltlAnd (.atom apStart) (ltlAnd (isTargetAt 0 m) P)))) := by rfl

theorem targetIff_eq (off m : ℕ) (cond P : LTLFormula ℕ) :
    targetIff off m cond P =
      ltlAnd (ltlImp cond (nextTargetFrom off m P))
        (ltlImp (.not cond) (nextTargetFrom off m (.not P))) := by rfl

theorem ctxInDir_zero {k : ℕ} (M : FinATMData k) (br : Bool) (hIn : Fin 3) (hW : Fin k → Fin 3) :
    ctxInDir M (0, br, hIn, hW) = .zero := by rfl

theorem ctxInDir_succ {k : ℕ} (M : FinATMData k) (q : ℕ) (hq : q + 1 < M.numQ + 1)
    (br : Bool) (hIn : Fin 3) (hW : Fin k → Fin 3) :
    ctxInDir M (⟨q + 1, hq⟩, br, hIn, hW) = (M.step ⟨q, by omega⟩ hIn hW br).2.1 := by rfl

theorem ctxWorkAct_zero {k : ℕ} (M : FinATMData k) (br : Bool) (hIn : Fin 3)
    (hW : Fin k → Fin 3) (j : Fin k) :
    ctxWorkAct M (0, br, hIn, hW) j = (none, .zero) := by rfl

theorem ctxWorkAct_succ {k : ℕ} (M : FinATMData k) (q : ℕ) (hq : q + 1 < M.numQ + 1)
    (br : Bool) (hIn : Fin 3) (hW : Fin k → Fin 3) (j : Fin k) :
    ctxWorkAct M (⟨q + 1, hq⟩, br, hIn, hW) j = (M.step ⟨q, by omega⟩ hIn hW br).2.2.1 j := by rfl

theorem targetCtxStep0_eq {k : ℕ} (M : FinATMData k) (m : ℕ) (ctx : ActionCtx k M.numQ) :
    targetCtxStep0 M m ctx =
      let L := rosnerPeriod k m
      let inSymCheck := ltlAndList ((List.range 3).map fun s =>
        ltlImp (ltlNextIter (m + 4) (.atom (apSym s)))
          (nextTargetFrom 1 m (ltlNextIter (m + 4) (.atom (apSym s)))))
      let inHeadCond : LTLFormula ℕ :=
        match ctxInDir M ctx with
        | .pos => ltlFF
        | .zero => ltlNextIter (m + 4) (.atom apHead)
        | .neg => .or (ltlNextIter (m + 4) (.atom apHead)) (ltlNextIter (L + m + 4) (.atom apHead))
      let inHeadCheck := targetIff 1 m inHeadCond (ltlNextIter (m + 4) (.atom apHead))
      let workChecks := ltlAndList ((List.finRange k).map fun j =>
        let (wOpt, wDir) := ctxWorkAct M ctx j
        let keepSym := ltlAndList ((List.range 3).map fun s =>
          ltlImp (ltlNextIter (m + 5 + j.val) (.atom (apSym s)))
            (nextTargetFrom 1 m (ltlNextIter (m + 5 + j.val) (.atom (apSym s)))))
        let symCheck :=
          match wOpt with
          | none => keepSym
          | some wSym =>
            ltlAnd
              (ltlImp (ltlNextIter (m + 5 + j.val) (.atom apHead))
                (nextTargetFrom 1 m (ltlNextIter (m + 5 + j.val) (.atom (apSym wSym.val)))))
              (ltlImp (.not (ltlNextIter (m + 5 + j.val) (.atom apHead))) keepSym)
        let wHeadCond : LTLFormula ℕ :=
          match wDir with
          | .pos => ltlFF
          | .zero => ltlNextIter (m + 5 + j.val) (.atom apHead)
          | .neg => ltlNextIter (L + m + 5 + j.val) (.atom apHead)
        ltlAnd symCheck (targetIff 1 m wHeadCond (ltlNextIter (m + 5 + j.val) (.atom apHead))))
      ltlImp (matchCtxAt m ctx) (ltlAnd inSymCheck (ltlAnd inHeadCheck workChecks)) := by rfl

theorem targetCtxStepPos_eq {k : ℕ} (M : FinATMData k) (wLen m : ℕ) (ctx : ActionCtx k M.numQ) :
    targetCtxStepPos M wLen m ctx =
      let L := rosnerPeriod k m
      let isRightBdy := eqConstAt L m (wLen + 1)
      let isPastRight := eqConstAt L m (wLen + 2)
      let isMax := allOnesAt L m
      let inSymCheck := ltlAndList ((List.range 3).map fun s =>
        ltlImp (ltlNextIter (L + m + 4) (.atom (apSym s)))
          (nextTargetFrom (L + 1) m (ltlNextIter (m + 4) (.atom (apSym s)))))
      let inHeadCond : LTLFormula ℕ :=
        match ctxInDir M ctx with
        | .zero => ltlAnd (.not isPastRight) (ltlNextIter (L + m + 4) (.atom apHead))
        | .pos =>
          ltlAnd (.not isPastRight)
            (.or (ltlNextIter (m + 4) (.atom apHead))
              (ltlAnd isRightBdy (ltlNextIter (L + m + 4) (.atom apHead))))
        | .neg => ltlAnd (.not isMax) (ltlNextIter (2 * L + m + 4) (.atom apHead))
      let inHeadCheck := targetIff (L + 1) m inHeadCond (ltlNextIter (m + 4) (.atom apHead))
      let workChecks := ltlAndList ((List.finRange k).map fun j =>
        let (wOpt, wDir) := ctxWorkAct M ctx j
        let keepSym := ltlAndList ((List.range 3).map fun s =>
          ltlImp (ltlNextIter (L + m + 5 + j.val) (.atom (apSym s)))
            (nextTargetFrom (L + 1) m (ltlNextIter (m + 5 + j.val) (.atom (apSym s)))))
        let symCheck :=
          match wOpt with
          | none => keepSym
          | some wSym =>
            ltlAnd
              (ltlImp (ltlNextIter (L + m + 5 + j.val) (.atom apHead))
                (nextTargetFrom (L + 1) m
                  (ltlNextIter (m + 5 + j.val) (.atom (apSym wSym.val)))))
              (ltlImp (.not (ltlNextIter (L + m + 5 + j.val) (.atom apHead))) keepSym)
        let wHeadCond : LTLFormula ℕ :=
          match wDir with
          | .pos => ltlNextIter (m + 5 + j.val) (.atom apHead)
          | .zero => ltlNextIter (L + m + 5 + j.val) (.atom apHead)
          | .neg => ltlAnd (.not isMax) (ltlNextIter (2 * L + m + 5 + j.val) (.atom apHead))
        ltlAnd symCheck
          (targetIff (L + 1) m wHeadCond (ltlNextIter (m + 5 + j.val) (.atom apHead))))
      ltlImp (matchCtxAt m ctx) (ltlAnd inSymCheck (ltlAnd inHeadCheck workChecks)) := by rfl

theorem ltlTargetStep0_eq {k : ℕ} (M : FinATMData k) (m : ℕ) :
    ltlTargetStep0 M m =
      ltlAlways (ltlImp
        (ltlAnd (.atom apStart) (ltlAnd (ltlNextIter (m + 1) (.atom apAddr0)) (isTargetAt 0 m)))
        (ltlAndList ((allActionCtx k M.numQ).map fun ctx => targetCtxStep0 M m ctx))) := by rfl

theorem ltlTargetStepPos_eq {k : ℕ} (M : FinATMData k) (wLen m : ℕ) :
    ltlTargetStepPos M wLen m =
      let L := rosnerPeriod k m
      ltlAlways (ltlImp
        (ltlAnd (.atom apStart)
          (ltlAnd (.not (ltlNextIter L (.atom apEnd)))
            (ltlAnd (.not (ltlNextIter (L + m + 1) (.atom apAddr0))) (isTargetAt L m))))
        (ltlAndList ((allActionCtx k M.numQ).map fun ctx =>
          targetCtxStepPos M wLen m ctx))) := by rfl

theorem rosnerLTL_eq {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) (w : List Bool) :
    rosnerLTL M c₁ c₂ w =
      let m := rosnerAddrBits c₁ c₂ w.length
      ltlAnd ltlEndReached <|
      ltlAnd (ltlEndLegal k m) <|
      ltlAnd (ltlAddr k m) <|
      ltlAnd (ltlCtrlSame k M.numQ m) <|
      ltlAnd (ltlHeadReadMatch k m) <|
      ltlAnd (ltlCtrlStep M m) <|
      ltlAnd (ltlInit M c₁ c₂ w) <|
      ltlAnd (ltlTargetStep0 M m) (ltlTargetStepPos M w.length m) := by rfl

theorem rosnerInstance_eq {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) (w : List Bool) :
    rosnerInstance M c₁ c₂ w =
      let m := rosnerAddrBits c₁ c₂ w.length
      toCareful2P (rosnerNumStates k M.numQ m) stStart
        (rosnerSysTurn M m) (rosnerEdges M m) (rosnerLabels k M.numQ m)
        (rosnerLTL M c₁ c₂ w) := by rfl

end Papers.arxiv_2207_09707
