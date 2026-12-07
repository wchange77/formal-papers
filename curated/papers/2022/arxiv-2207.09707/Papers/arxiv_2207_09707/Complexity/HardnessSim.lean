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
public import Papers.arxiv_2207_09707.Complexity.HardnessEvalTarget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import Mathlib.Tactic.Linarith

/-!
# Alternating Turing Machine Configuration Encoding and Step-Relation Fidelity

Connects configurations `c : Cfg k Bool State w` of a space-bounded `MultiTapeATM` to synchronous
`PlayCell` blocks of the Rosner arena: proves the work-tape space-window invariant
(`stepCoins_space_window`), defines the exact cell encoder `cfgToPlayCell`, verifies that every
valid `atm.next br c` transition satisfies `ctxNextQOut`, `CellStep0Spec`, and `CellStepPosSpec`,
and proves uniqueness of the cell-transition predicates for the completeness proof.

## Main definitions

* `Papers.arxiv_2207_09707.stateToFin`: encodes `Option State` into `Fin (numQ + 1)`.
* `Papers.arxiv_2207_09707.inTapeSym`: symbol on the read-only input tape at cell address `a`.
* `Papers.arxiv_2207_09707.cfgToPlayCell`: encodes `(c, br, a)` as a `PlayCell k numQ`.
* `Papers.arxiv_2207_09707.CfgInWindow`: space-window invariant on a configuration `c`.

## Main results

* `Papers.arxiv_2207_09707.stepCoins_space_window`: every reachable configuration of an
  `S`-space `MultiTapeATM` satisfies `CfgInWindow`.
* `Papers.arxiv_2207_09707.ctxNextQOut_of_cfg`, `cfgToPlayCell_step0`, `cfgToPlayCell_stepPos`:
  single-step simulation fidelity for control, output, input tape, and all `k` work tapes.
* `Papers.arxiv_2207_09707.cellStep0Spec_unique`, `cellStepPosSpec_unique`: cell-transition
  uniqueness for completeness.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*, JACM 28(1):114–133, 1981.
-/

public section

namespace Papers.arxiv_2207_09707

open Turing Turing.MultiTapeTM RosnerDecomp

/-! ### Space-Window Invariant for `MultiTapeATM` -/

/-- A configuration `c` fits strictly inside the symmetric space window `(-S, S)` on every work
tape (both head position and all non-blank cells). -/
def CfgInWindow {k : ℕ} {State : Type} {w : List Bool} (S : ℕ)
    (c : Cfg k Bool State w) : Prop :=
  ∀ j : Fin k, (c.workTapePos j).natAbs < S ∧ ∀ z : ℤ, c.workTapes j z ≠ none → z.natAbs < S

/-- Every configuration reachable by replaying any coin sequence on an `S`-space `MultiTapeATM`
satisfies `CfgInWindow S`. -/
theorem stepCoins_space_window {k : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) {w : List Bool} {S : ℕ}
    (hspace : atm.toPTM.toNTM.RunsInSpace w S) (coins : List Bool) :
    CfgInWindow S (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)) := by
  obtain ⟨p, hhead, _, hlast⟩ :=
    (atm.toPTM.exists_runPath_toNTM_iff (c := atm.toPTM.toNTM.initCfg w) (n := coins.length)).mpr
      ⟨coins, rfl, rfl⟩
  have hblank : ∀ i z, p.head.workTapes i z = none := fun _ _ => by rw [hhead]; rfl
  have hpos : ∀ i, p.head.workTapePos i = 0 := fun _ => by rw [hhead]; rfl
  intro j
  have hnat := p.natAbs_lt_spaceUsedByTape hblank hpos j
  have hle_space : p.spaceUsedByTape j ≤ p.space := by
    unfold MultiTapeNTM.RunPath.space
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hsp : p.space ≤ S := hspace ⟨p, hhead⟩
  rw [← hlast]
  exact ⟨lt_of_lt_of_le hnat.1 (hle_space.trans hsp),
    fun z hz => lt_of_lt_of_le (hnat.2 z hz) (hle_space.trans hsp)⟩

/-! ### Exact Configuration-to-`PlayCell` Encoder -/

/-- Encode `Option State` into `Fin (numQ + 1)` (`none ↦ 0`, `some q ↦ (eState q).val + 1`). -/
@[expose] def stateToFin {State : Type} {numQ : ℕ} (eState : State ≃ Fin numQ) :
    Option State → Fin (numQ + 1)
  | none => 0
  | some q => ⟨(eState q).val + 1, by omega⟩

@[simp] theorem stateToFin_none {State : Type} {numQ : ℕ} (eState : State ≃ Fin numQ) :
    stateToFin eState none = 0 := by rfl

@[simp] theorem stateToFin_some {State : Type} {numQ : ℕ} (eState : State ≃ Fin numQ) (q : State) :
    stateToFin eState (some q) = ⟨(eState q).val + 1, by omega⟩ := by rfl

theorem stateToFin_eq_zero_iff {State : Type} {numQ : ℕ} (eState : State ≃ Fin numQ)
    (s : Option State) : stateToFin eState s = 0 ↔ s = none := by
  cases s with
  | none => simp [stateToFin]
  | some q =>
    simp only [stateToFin, Fin.ext_iff, Fin.val_zero, reduceCtorEq]

theorem stateToFin_eq_succ_iff {State : Type} {numQ : ℕ} (eState : State ≃ Fin numQ)
    (s : Option State) (q : Fin numQ) :
    stateToFin eState s = ⟨1 + q.val, by omega⟩ ↔ s = some (eState.symm q) := by
  cases s with
  | none =>
    simp only [stateToFin, Fin.ext_iff, Fin.val_zero, reduceCtorEq, iff_false]
    omega
  | some st =>
    simp only [stateToFin, Fin.ext_iff, Option.some.injEq]
    constructor
    · intro h
      have heq : eState st = q := Fin.ext (by omega)
      rw [← heq, eState.symm_apply_apply]
    · intro h
      rw [h, eState.apply_symm_apply]
      omega

/-- Input tape symbol at cell address `a`: `w[a - 1]` for `1 ≤ a ≤ w.length`, blank otherwise. -/
@[expose] def inTapeSym (w : List Bool) (a : ℕ) : Fin 3 :=
  if h : 1 ≤ a ∧ a - 1 < w.length then symToFin (some (w[a - 1]'h.2)) else 0

theorem inTapeSym_inner (w : List Bool) {p : ℕ} (hp : p < w.length) :
    inTapeSym w (1 + p) = symToFin (some (w.getD p false)) := by
  dsimp only [inTapeSym]
  have h : 1 ≤ 1 + p ∧ (1 + p) - 1 < w.length := ⟨by omega, by omega⟩
  rw [dite_eq_left h]
  simp [List.getD_eq_getElem?_getD, hp]

theorem inTapeSym_outer (w : List Bool) {a : ℕ} (h : ∀ p < w.length, a ≠ 1 + p) :
    inTapeSym w a = 0 := by
  dsimp only [inTapeSym]
  have hneg : ¬ (1 ≤ a ∧ a - 1 < w.length) := by
    rintro ⟨h1, h2⟩
    exact h (a - 1) h2 (by omega)
  rw [dite_eq_right hneg]

theorem inTapeSym_inputPos {k : ℕ} {State : Type} {w : List Bool}
    (c : Cfg k Bool State w) :
    inTapeSym w c.inputPos.val = symToFin c.inputSymbol := by
  by_cases h0 : c.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (Or.inl h0), inTapeSym_outer w (by omega)]; rfl
  · by_cases h1 : c.inputPos.val = w.length + 1
    · rw [inputSymbol_eq_none_of_boundary (Or.inr h1), inTapeSym_outer w (by omega)]; rfl
    · have hlt : c.inputPos.val - 1 < w.length := by have := c.inputPos.isLt; omega
      have hsym := inputSymbolInner (cfg := c) (c.inputPos.val - 1) (by omega) hlt
      rw [hsym]
      dsimp only [inTapeSym]
      rw [dite_eq_left ⟨by omega, hlt⟩]

/-- Encode configuration `c`, branch choice `br`, and cell address `a` as a `PlayCell`. -/
@[expose] def cfgToPlayCell {k numQ : ℕ} {State : Type} (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) :
    PlayCell k numQ where
  addr := a
  q := stateToFin eState c.state
  br := br
  out := outTrack c.output
  inSym := inTapeSym w a
  inHead := decide (c.inputPos.val = a)
  wSym j := symToFin (c.workTapes j ((a : ℤ) - (rosnerShift c₁ c₂ w.length : ℤ)))
  wHead j := decide (c.workTapePos j = (a : ℤ) - (rosnerShift c₁ c₂ w.length : ℤ))
  hIn := symToFin c.inputSymbol
  hW j := symToFin (c.workTapeSymbols j)

theorem cfgToPlayCell_addr {k numQ : ℕ} {State : Type} (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) :
    (cfgToPlayCell eState c₁ c₂ c br a).addr = a := by rfl
theorem cfgToPlayCell_q {k numQ : ℕ} {State : Type} (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) :
    (cfgToPlayCell eState c₁ c₂ c br a).q = stateToFin eState c.state := by rfl
theorem cfgToPlayCell_br {k numQ : ℕ} {State : Type} (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) :
    (cfgToPlayCell eState c₁ c₂ c br a).br = br := by rfl
theorem cfgToPlayCell_out {k numQ : ℕ} {State : Type} (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) :
    (cfgToPlayCell eState c₁ c₂ c br a).out = outTrack c.output := by rfl
theorem cfgToPlayCell_inSym {k numQ : ℕ} {State : Type} (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) :
    (cfgToPlayCell eState c₁ c₂ c br a).inSym = inTapeSym w a := by rfl
theorem cfgToPlayCell_inHead {k numQ : ℕ} {State : Type} (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) :
    (cfgToPlayCell eState c₁ c₂ c br a).inHead = decide (c.inputPos.val = a) := by rfl
theorem cfgToPlayCell_wSym {k numQ : ℕ} {State : Type} (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) (j : Fin k) :
    (cfgToPlayCell eState c₁ c₂ c br a).wSym j =
      symToFin (c.workTapes j ((a : ℤ) - (rosnerShift c₁ c₂ w.length : ℤ))) := by rfl
theorem cfgToPlayCell_wHead {k numQ : ℕ} {State : Type} (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) (j : Fin k) :
    (cfgToPlayCell eState c₁ c₂ c br a).wHead j =
      decide (c.workTapePos j = (a : ℤ) - (rosnerShift c₁ c₂ w.length : ℤ)) := by rfl
theorem cfgToPlayCell_hIn {k numQ : ℕ} {State : Type} (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) :
    (cfgToPlayCell eState c₁ c₂ c br a).hIn = symToFin c.inputSymbol := by rfl
theorem cfgToPlayCell_hW {k numQ : ℕ} {State : Type} (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) (j : Fin k) :
    (cfgToPlayCell eState c₁ c₂ c br a).hW j = symToFin (c.workTapeSymbols j) := by rfl

theorem cfgToPlayCell_headRead {k numQ : ℕ} {State : Type} (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) :
    ((cfgToPlayCell eState c₁ c₂ c br a).inHead = true →
      (cfgToPlayCell eState c₁ c₂ c br a).hIn = (cfgToPlayCell eState c₁ c₂ c br a).inSym) ∧
    ∀ j : Fin k, (cfgToPlayCell eState c₁ c₂ c br a).wHead j = true →
      (cfgToPlayCell eState c₁ c₂ c br a).hW j = (cfgToPlayCell eState c₁ c₂ c br a).wSym j := by
  refine ⟨fun hh => ?_, fun j hh => ?_⟩
  · simp only [cfgToPlayCell, decide_eq_true_eq] at hh ⊢
    rw [← hh, inTapeSym_inputPos]
  · simp only [cfgToPlayCell, decide_eq_true_eq] at hh ⊢
    rw [← hh]; rfl

theorem cfgToPlayCell_init {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) (w : List Bool) (br : Bool) (a : ℕ) :
    let M := FinATMData.ofATM atm eState
    let cell := cfgToPlayCell eState c₁ c₂ (atm.toPTM.toNTM.initCfg w) br a
    cell.q = ⟨1 + M.q₀.val, by have h : M.q₀.val < numQ := M.q₀.isLt; omega⟩ ∧
    cell.out = 0 ∧
    (cell.inHead = true ↔ cell.addr = 1) ∧
    (∀ p < w.length, cell.addr = 1 + p → cell.inSym = symToFin (some (w.getD p false))) ∧
    ((∀ p < w.length, cell.addr ≠ 1 + p) → cell.inSym = 0) ∧
    (∀ j : Fin k, cell.wSym j = 0 ∧
      (cell.wHead j = true ↔ cell.addr = rosnerShift c₁ c₂ w.length)) := by
  have hinit : atm.toPTM.toNTM.initCfg w = Cfg.init atm.toPTM.initial w := rfl
  have h1val : ((1 : Fin (w.length + 2)).val) = 1 :=
    Nat.mod_eq_of_lt (show 1 < w.length + 2 by omega)
  refine ⟨?_, rfl, ?_, ?_, ?_, fun j => ⟨rfl, ?_⟩⟩
  · simp only [hinit, cfgToPlayCell, Cfg.init, stateToFin, FinATMData.ofATM_q₀, Fin.ext_iff]
    omega
  · simp only [hinit, cfgToPlayCell, Cfg.init, decide_eq_true_eq, h1val]
    exact eq_comm
  · intro p hp ha
    simp only [cfgToPlayCell] at ha ⊢
    rw [ha, inTapeSym_inner w hp]
  · intro hne
    exact inTapeSym_outer w hne
  · simp only [hinit, cfgToPlayCell, Cfg.init, decide_eq_true_eq]
    omega

/-! ### Single-Step Transition Fidelity for `FinATMData.ofATM` -/

theorem ctxNextQOut_of_cfg {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) :
    ctxNextQOut (FinATMData.ofATM atm eState)
      (cfgToPlayCell eState c₁ c₂ c br a).ctx (outTrack c.output) =
      (stateToFin eState (atm.next br c).state, outTrack (atm.next br c).output) := by
  cases hs : c.state with
  | none =>
    rw [atm.next_of_halted hs, PlayCell.ctx_eq]
    simp only [cfgToPlayCell, stateToFin, hs]
    exact ctxNextQOut_zero _ _ _ _ _
  | some st =>
    rw [atm.next_of_state hs, PlayCell.ctx_eq]
    simp only [cfgToPlayCell, stateToFin, hs]
    refine (ctxNextQOut_succ (FinATMData.ofATM atm eState) (eState st).val
      (by simp [FinATMData.ofATM_numQ]) _ _ _ _).trans ?_
    refine (congrArg (fun t => (t.1, outTrackStep (outTrack c.output) t.2.2.2))
      (FinATMData.ofATM_step atm eState (eState st) (symToFin c.inputSymbol)
        (fun j => symToFin (c.workTapeSymbols j)) br)).trans ?_
    simp only [Action.apply_state, Action.apply_output, outTrack_append_toList,
      eState.symm_apply_apply, finToSym_symToFin]
    cases (atm.action st c.inputSymbol c.workTapeSymbols br).state with
    | none => rfl
    | some q' => exact Prod.ext (Fin.ext (by simp; omega)) rfl

theorem ctxInDir_of_cfg {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) :
    ctxInDir (FinATMData.ofATM atm eState) (cfgToPlayCell eState c₁ c₂ c br a).ctx =
      match c.state with
      | none => .zero
      | some st => (atm.action st c.inputSymbol c.workTapeSymbols br).inputTape := by
  cases hs : c.state with
  | none =>
    rw [PlayCell.ctx_eq]
    simp only [cfgToPlayCell, stateToFin, hs]
    exact ctxInDir_zero _ _ _ _
  | some st =>
    rw [PlayCell.ctx_eq]
    simp only [cfgToPlayCell, stateToFin, hs]
    exact (ctxInDir_succ (FinATMData.ofATM atm eState) (eState st).val
      (by simp [FinATMData.ofATM_numQ]) _ _ _).trans
      ((congrArg (fun t => t.2.1) (FinATMData.ofATM_step atm eState (eState st)
        (symToFin c.inputSymbol) (fun j => symToFin (c.workTapeSymbols j)) br)).trans
        (by simp [eState.symm_apply_apply, finToSym_symToFin]))

theorem ctxWorkAct_of_cfg {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} (c : Cfg k Bool State w) (br : Bool) (a : ℕ) (j : Fin k) :
    ctxWorkAct (FinATMData.ofATM atm eState) (cfgToPlayCell eState c₁ c₂ c br a).ctx j =
      match c.state with
      | none => (none, .zero)
      | some st =>
        let act := atm.action st c.inputSymbol c.workTapeSymbols br
        ((act.workTapes j).1.map symToFin, (act.workTapes j).2) := by
  cases hs : c.state with
  | none =>
    rw [PlayCell.ctx_eq]
    simp only [cfgToPlayCell, stateToFin, hs]
    exact ctxWorkAct_zero _ _ _ _ _
  | some st =>
    rw [PlayCell.ctx_eq]
    simp only [cfgToPlayCell, stateToFin, hs]
    exact (ctxWorkAct_succ (FinATMData.ofATM atm eState) (eState st).val
      (by simp [FinATMData.ofATM_numQ]) _ _ _ _).trans
      ((congrArg (fun t => t.2.2.1 j) (FinATMData.ofATM_step atm eState (eState st)
        (symToFin c.inputSymbol) (fun j => symToFin (c.workTapeSymbols j)) br)).trans
        (by simp [eState.symm_apply_apply, finToSym_symToFin]))

/-- Single-step fidelity at cell `a = 0` (`CellStep0Spec`). -/
theorem cfgToPlayCell_step0 {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} {c : Cfg k Bool State w} (br br' : Bool)
    (hwin : CfgInWindow (rosnerSpace c₁ c₂ w.length) c)
    (hwin' : CfgInWindow (rosnerSpace c₁ c₂ w.length) (atm.next br c)) :
    CellStep0Spec (FinATMData.ofATM atm eState)
      (cfgToPlayCell eState c₁ c₂ c br 0)
      (cfgToPlayCell eState c₁ c₂ c br 1)
      (cfgToPlayCell eState c₁ c₂ (atm.next br c) br' 0) := by
  have hsh_eq : rosnerShift c₁ c₂ w.length = rosnerSpace c₁ c₂ w.length + 1 := rfl
  refine ⟨rfl, ?_, fun j => ?_⟩
  · -- Input head at address 0
    have hdir0 := ctxInDir_of_cfg atm eState c₁ c₂ c br 0
    erw [hdir0]
    cases hs : c.state with
    | none =>
      rw [atm.next_of_halted hs]
      simp [cfgToPlayCell]
    | some st =>
      rw [atm.next_of_state hs]
      simp only [cfgToPlayCell, Action.apply_inputPos, decide_eq_true_eq]
      have hmv := val_moveInputPos_eq c.inputPos
        (atm.action st c.inputSymbol c.workTapeSymbols br).inputTape
      have hlt : c.inputPos.val < w.length + 2 := c.inputPos.isLt
      cases hdir : (atm.action st c.inputSymbol c.workTapeSymbols br).inputTape with
      | zero => simp only [hdir, SignType.cast] at hmv ⊢; omega
      | neg => simp only [hdir, SignType.cast] at hmv ⊢; omega
      | pos => simp only [hdir, SignType.cast, iff_false] at hmv ⊢; omega
  · -- Work tape j at address 0
    have hw0 := (hwin j).1
    have hw0' := (hwin' j).1
    have hnot0 : c.workTapePos j ≠ (0 : ℤ) - (rosnerShift c₁ c₂ w.length : ℤ) := by omega
    have hnot1 : c.workTapePos j ≠ (1 : ℤ) - (rosnerShift c₁ c₂ w.length : ℤ) := by omega
    have hwa0 := ctxWorkAct_of_cfg atm eState c₁ c₂ c br 0 j
    erw [hwa0]
    cases hs : c.state with
    | none =>
      rw [atm.next_of_halted hs]
      simp [cfgToPlayCell]
    | some st =>
      rw [atm.next_of_state hs]
      have hposEq :
          ((atm.action st c.inputSymbol c.workTapeSymbols br).apply c).workTapePos j =
            c.workTapePos j +
              (((atm.action st c.inputSymbol c.workTapeSymbols br).workTapes j).2.cast : ℤ) := rfl
      have hw0'' :
          (((atm.action st c.inputSymbol c.workTapeSymbols br).apply c).workTapePos j).natAbs <
            rosnerSpace c₁ c₂ w.length := by rwa [← atm.next_of_state hs]
      refine ⟨?_, ?_⟩
      · cases hopt : ((atm.action st c.inputSymbol c.workTapeSymbols br).workTapes j).1 with
        | none =>
          simp [cfgToPlayCell, Action.apply_workTapes, hopt]
        | some sym =>
          simp only [Option.map_some, cfgToPlayCell, Action.apply_workTapes, hopt,
            decide_eq_true_eq, decide_eq_false_iff_not]
          refine ⟨fun hh => absurd hh (by omega), fun hf => ?_⟩
          rw [Function.update_of_ne (Ne.symm hf)]
      · simp only [cfgToPlayCell, hposEq, decide_eq_true_eq]
        cases hdir : ((atm.action st c.inputSymbol c.workTapeSymbols br).workTapes j).2 with
        | pos => simp only [SignType.cast, iff_false]; omega
        | zero => simp only [SignType.cast]; omega
        | neg => simp only [SignType.cast]; omega

/-- Single-step fidelity at cell `0 < a < 2 ^ m` (`CellStepPosSpec`). -/
theorem cfgToPlayCell_stepPos {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) {w : List Bool} {c : Cfg k Bool State w} (br br' : Bool)
    {a : ℕ} (ha0 : 0 < a) (haLt : a < 2 ^ rosnerAddrBits c₁ c₂ w.length)
    (hwin : CfgInWindow (rosnerSpace c₁ c₂ w.length) c)
    (hwin' : CfgInWindow (rosnerSpace c₁ c₂ w.length) (atm.next br c))
    (cR : PlayCell k numQ)
    (hR : a < 2 ^ rosnerAddrBits c₁ c₂ w.length - 1 →
      cR = cfgToPlayCell eState c₁ c₂ c br (a + 1)) :
    CellStepPosSpec (FinATMData.ofATM atm eState) w.length (rosnerAddrBits c₁ c₂ w.length)
      (cfgToPlayCell eState c₁ c₂ c br (a - 1))
      (cfgToPlayCell eState c₁ c₂ c br a)
      cR
      (cfgToPlayCell eState c₁ c₂ (atm.next br c) br' a) := by
  have h2m := two_pow_rosnerAddrBits_ge c₁ c₂ w.length
  have hsh_eq : rosnerShift c₁ c₂ w.length = rosnerSpace c₁ c₂ w.length + 1 := rfl
  refine ⟨rfl, ?_, fun j => ?_⟩
  · -- Input head at address a > 0
    have hdirA := ctxInDir_of_cfg atm eState c₁ c₂ c br (a - 1)
    erw [hdirA]
    cases hs : c.state with
    | none =>
      rw [atm.next_of_halted hs]
      have hlt : c.inputPos.val < w.length + 2 := c.inputPos.isLt
      simp only [cfgToPlayCell, decide_eq_true_eq]
      omega
    | some st =>
      rw [atm.next_of_state hs]
      simp only [cfgToPlayCell, Action.apply_inputPos, decide_eq_true_eq]
      have hmv := val_moveInputPos_eq c.inputPos
        (atm.action st c.inputSymbol c.workTapeSymbols br).inputTape
      have hlt : c.inputPos.val < w.length + 2 := c.inputPos.isLt
      cases hdir : (atm.action st c.inputSymbol c.workTapeSymbols br).inputTape with
      | zero => simp only [hdir, SignType.cast] at hmv ⊢; omega
      | pos => simp only [hdir, SignType.cast] at hmv ⊢; omega
      | neg =>
        by_cases hmax : a = 2 ^ rosnerAddrBits c₁ c₂ w.length - 1
        · simp only [hdir, SignType.cast] at hmv ⊢
          omega
        · have hReq := hR (by omega)
          rw [hReq]
          simp only [cfgToPlayCell, decide_eq_true_eq, hdir, SignType.cast] at hmv ⊢
          omega
  · -- Work tape j at address a > 0
    have hw := (hwin j).1
    have hw' := (hwin' j).1
    have hwaA := ctxWorkAct_of_cfg atm eState c₁ c₂ c br (a - 1) j
    erw [hwaA]
    cases hs : c.state with
    | none =>
      rw [atm.next_of_halted hs]
      simp [cfgToPlayCell]
    | some st =>
      rw [atm.next_of_state hs]
      refine ⟨?_, ?_⟩
      · cases hopt : ((atm.action st c.inputSymbol c.workTapeSymbols br).workTapes j).1 with
        | none =>
          simp [cfgToPlayCell, Action.apply_workTapes, hopt]
        | some sym =>
          simp only [Option.map_some, cfgToPlayCell, Action.apply_workTapes, hopt,
            decide_eq_true_eq, decide_eq_false_iff_not]
          refine ⟨fun hh => by rw [← hh, Function.update_self], fun hf => ?_⟩
          rw [Function.update_of_ne (Ne.symm hf)]
      · have hposEq :
            ((atm.action st c.inputSymbol c.workTapeSymbols br).apply c).workTapePos j =
              c.workTapePos j +
                (((atm.action st c.inputSymbol c.workTapeSymbols br).workTapes j).2.cast : ℤ) := rfl
        have hw'' :
            (((atm.action st c.inputSymbol c.workTapeSymbols br).apply c).workTapePos j).natAbs <
              rosnerSpace c₁ c₂ w.length := by rwa [← atm.next_of_state hs]
        cases hdir : ((atm.action st c.inputSymbol c.workTapeSymbols br).workTapes j).2 with
        | pos =>
          simp only [cfgToPlayCell, hposEq, hdir, SignType.cast, decide_eq_true_eq]
          omega
        | zero =>
          simp only [cfgToPlayCell, hposEq, hdir, SignType.cast, decide_eq_true_eq]
          omega
        | neg =>
          by_cases hmax : a = 2 ^ rosnerAddrBits c₁ c₂ w.length - 1
          · simp only [cfgToPlayCell, hposEq, hdir, SignType.cast, decide_eq_true_eq]
            omega
          · rw [hR (by omega)]
            simp only [cfgToPlayCell, hposEq, hdir, SignType.cast, decide_eq_true_eq]
            omega

/-! ### Uniqueness of `CellStep0Spec` and `CellStepPosSpec` -/

theorem cellStep0Spec_unique {k : ℕ} {M : FinATMData k} {c0 c1 x y : PlayCell k M.numQ}
    (hx : CellStep0Spec M c0 c1 x) (hy : CellStep0Spec M c0 c1 y) :
    x.inSym = y.inSym ∧ x.inHead = y.inHead ∧ x.wSym = y.wSym ∧ x.wHead = y.wHead := by
  refine ⟨hx.1.trans hy.1.symm, Bool.eq_iff_iff.mpr (hx.2.1.trans hy.2.1.symm),
    funext fun j => ?_, funext fun j => Bool.eq_iff_iff.mpr ((hx.2.2 j).2.trans (hy.2.2 j).2.symm)⟩
  have hxj := (hx.2.2 j).1
  have hyj := (hy.2.2 j).1
  cases hopt : (ctxWorkAct M c0.ctx j).1 with
  | none => simp only [hopt] at hxj hyj; exact hxj.trans hyj.symm
  | some wSym =>
    simp only [hopt] at hxj hyj
    cases hh : c0.wHead j
    · exact (hxj.2 hh).trans (hyj.2 hh).symm
    · exact (hxj.1 hh).trans (hyj.1 hh).symm

theorem cellStepPosSpec_unique {k : ℕ} {M : FinATMData k} {wLen m : ℕ}
    {cL cM cR x y : PlayCell k M.numQ}
    (hx : CellStepPosSpec M wLen m cL cM cR x) (hy : CellStepPosSpec M wLen m cL cM cR y) :
    x.inSym = y.inSym ∧ x.inHead = y.inHead ∧ x.wSym = y.wSym ∧ x.wHead = y.wHead := by
  refine ⟨hx.1.trans hy.1.symm, Bool.eq_iff_iff.mpr (hx.2.1.trans hy.2.1.symm),
    funext fun j => ?_, funext fun j => Bool.eq_iff_iff.mpr ((hx.2.2 j).2.trans (hy.2.2 j).2.symm)⟩
  have hxj := (hx.2.2 j).1
  have hyj := (hy.2.2 j).1
  cases hopt : (ctxWorkAct M cL.ctx j).1 with
  | none => simp only [hopt] at hxj hyj; exact hxj.trans hyj.symm
  | some wSym =>
    simp only [hopt] at hxj hyj
    cases hh : cM.wHead j
    · exact (hxj.2 hh).trans (hyj.2 hh).symm
    · exact (hxj.1 hh).trans (hyj.1 hh).symm

end Papers.arxiv_2207_09707
