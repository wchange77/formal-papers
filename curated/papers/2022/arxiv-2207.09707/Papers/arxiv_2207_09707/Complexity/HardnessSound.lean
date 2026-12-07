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

public import Papers.arxiv_2207_09707.Complexity.HardnessSim
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of the Rosner `ASPACE(2 ^ n)` Game Reduction

Proves the forward direction of the Rosner game reduction (`rosner_sound`): whenever an
`O(2 ^ n)`-space alternating Turing machine `atm` accepts binary input `w`, System (player `0`)
has a winning strategy `σ₀` in `rosnerArena (FinATMData.ofATM atm eState) c₁ c₂ w` forcing
`rosnerLTL` against every Environment (player `1`) strategy `σ₁`.

## Main definitions

* `Papers.arxiv_2207_09707.rosnerBlockTicks`, `brAt`, `coinsBefore`, `playBr`, `playCoins`:
  synchronous extraction of configuration branch bits from finite histories and plays.
* `Papers.arxiv_2207_09707.existBranch`: rank-decreasing existential move selector.
* `Papers.arxiv_2207_09707.rosnerSysStrategy`: System's honest-simulation winning strategy.

## Main results

* `Papers.arxiv_2207_09707.rosner_sound`: `atm.Accepts w → ∃ σ₀, ∀ σ₁, outcome ∈ rosnerLTL`.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* A. Pnueli and R. Rosner, *On the Synthesis of a Reactive Module*, POPL 1989.
-/

public section

namespace Papers.arxiv_2207_09707

open Turing Turing.MultiTapeTM RosnerDecomp

/-! ### Synchronous Branch-Bit Extraction from Histories and Plays -/

/-- Total arena ticks per full `2 ^ m`-cell configuration: `B = 2 ^ m * L`. -/
@[expose] def rosnerBlockTicks (k c₁ c₂ n : ℕ) : ℕ :=
  2 ^ rosnerAddrBits c₁ c₂ n * rosnerPeriod k (rosnerAddrBits c₁ c₂ n)

theorem rosnerBlockTicks_eq (k c₁ c₂ n : ℕ) :
    rosnerBlockTicks k c₁ c₂ n =
      2 ^ rosnerAddrBits c₁ c₂ n * rosnerPeriod k (rosnerAddrBits c₁ c₂ n) := by rfl

theorem rosnerBlockTicks_pos (k c₁ c₂ n : ℕ) : 0 < rosnerBlockTicks k c₁ c₂ n := by
  simp only [rosnerBlockTicks, rosnerPeriod_eq]
  exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)

/-- Extract configuration `τ`'s branch bit from a finite history `h`. -/
def brAt {k numQ : ℕ} (c₁ c₂ n : ℕ)
    (h : List (Fin (rosnerNumStates k numQ (rosnerAddrBits c₁ c₂ n)))) (τ : ℕ) : Bool :=
  decide ((h[τ * rosnerBlockTicks k c₁ c₂ n + (rosnerAddrBits c₁ c₂ n + 2)]?.map Fin.val) =
    some (stBranch (rosnerAddrBits c₁ c₂ n) numQ true))

/-- Extract the list of branch bits `[br_0, …, br_{t-1}]` from a finite history `h`. -/
def coinsBefore {k numQ : ℕ} (c₁ c₂ n : ℕ)
    (h : List (Fin (rosnerNumStates k numQ (rosnerAddrBits c₁ c₂ n)))) (t : ℕ) : List Bool :=
  (List.range t).map (brAt c₁ c₂ n h)

/-- Extract configuration `τ`'s branch bit directly from an infinite play `π`. -/
@[expose] def playBr {k numQ : ℕ} (c₁ c₂ n : ℕ)
    (π : ℕ → Fin (rosnerNumStates k numQ (rosnerAddrBits c₁ c₂ n))) (τ : ℕ) : Bool :=
  decide ((π (τ * rosnerBlockTicks k c₁ c₂ n + (rosnerAddrBits c₁ c₂ n + 2))).val =
    stBranch (rosnerAddrBits c₁ c₂ n) numQ true)

theorem playBr_eq {k numQ : ℕ} (c₁ c₂ n : ℕ)
    (π : ℕ → Fin (rosnerNumStates k numQ (rosnerAddrBits c₁ c₂ n))) (τ : ℕ) :
    playBr c₁ c₂ n π τ =
      decide ((π (τ * rosnerBlockTicks k c₁ c₂ n + (rosnerAddrBits c₁ c₂ n + 2))).val =
        stBranch (rosnerAddrBits c₁ c₂ n) numQ true) := by rfl

/-- Extract the list of branch bits `[br_0, …, br_{t-1}]` from an infinite play `π`. -/
def playCoins {k numQ : ℕ} (c₁ c₂ n : ℕ)
    (π : ℕ → Fin (rosnerNumStates k numQ (rosnerAddrBits c₁ c₂ n))) (t : ℕ) : List Bool :=
  (List.range t).map (playBr c₁ c₂ n π)

theorem brAt_prefixOf {k numQ : ℕ} (c₁ c₂ n : ℕ)
    (π : ℕ → Fin (rosnerNumStates k numQ (rosnerAddrBits c₁ c₂ n))) {u τ : ℕ}
    (hle : τ * rosnerBlockTicks k c₁ c₂ n + (rosnerAddrBits c₁ c₂ n + 2) ≤ u) :
    brAt c₁ c₂ n (Arena.prefixOf π u) τ = playBr c₁ c₂ n π τ := by
  dsimp only [brAt, playBr]
  have hlt : τ * rosnerBlockTicks k c₁ c₂ n + (rosnerAddrBits c₁ c₂ n + 2) <
      (Arena.prefixOf π u).length := by
    rw [Arena.length_prefixOf]; omega
  rw [List.getElem?_eq_getElem hlt, Arena.getElem_prefixOf π u _ hlt, Option.map_some]
  simp

theorem coinsBefore_prefixOf {k numQ : ℕ} (c₁ c₂ n : ℕ)
    (π : ℕ → Fin (rosnerNumStates k numQ (rosnerAddrBits c₁ c₂ n))) {u t : ℕ}
    (hle : t * rosnerBlockTicks k c₁ c₂ n ≤ u) :
    coinsBefore c₁ c₂ n (Arena.prefixOf π u) t = playCoins c₁ c₂ n π t := by
  dsimp only [coinsBefore, playCoins]
  apply List.map_congr_left
  intro τ hτ
  rw [List.mem_range] at hτ
  have h2m : 1 ≤ 2 ^ rosnerAddrBits c₁ c₂ n := Nat.one_le_two_pow
  have hL : rosnerAddrBits c₁ c₂ n + 2 < rosnerPeriod k (rosnerAddrBits c₁ c₂ n) := by
    simp only [rosnerPeriod_eq]; omega
  have hB : rosnerAddrBits c₁ c₂ n + 2 < rosnerBlockTicks k c₁ c₂ n := by
    dsimp only [rosnerBlockTicks]
    nlinarith
  have hle' : τ * rosnerBlockTicks k c₁ c₂ n + (rosnerAddrBits c₁ c₂ n + 2) ≤ u := by
    have h1 : (τ + 1) * rosnerBlockTicks k c₁ c₂ n ≤ t * rosnerBlockTicks k c₁ c₂ n :=
      Nat.mul_le_mul_right _ hτ
    nlinarith
  exact brAt_prefixOf c₁ c₂ n π hle'

theorem playCoins_zero {k numQ : ℕ} (c₁ c₂ n : ℕ)
    (π : ℕ → Fin (rosnerNumStates k numQ (rosnerAddrBits c₁ c₂ n))) :
    playCoins c₁ c₂ n π 0 = [] := by
  simp [playCoins]

theorem playCoins_succ {k numQ : ℕ} (c₁ c₂ n : ℕ)
    (π : ℕ → Fin (rosnerNumStates k numQ (rosnerAddrBits c₁ c₂ n))) (t : ℕ) :
    playCoins c₁ c₂ n π (t + 1) = playCoins c₁ c₂ n π t ++ [playBr c₁ c₂ n π t] := by
  simp [playCoins, List.range_succ]

theorem stepCoins_playCoins_succ {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (c₁ c₂ : ℕ) {w : List Bool}
    (π : ℕ → Fin (rosnerNumStates k numQ (rosnerAddrBits c₁ c₂ w.length))) (t : ℕ) :
    atm.toPTM.stepCoins (playCoins c₁ c₂ w.length π (t + 1)) (atm.toPTM.toNTM.initCfg w) =
      atm.next (playBr c₁ c₂ w.length π t)
        (atm.toPTM.stepCoins (playCoins c₁ c₂ w.length π t) (atm.toPTM.toNTM.initCfg w)) := by
  rw [playCoins_succ, atm.toPTM.stepCoins_append]; rfl

/-! ### Existential Branch Selector and System Strategy `rosnerSysStrategy` -/

/-- Rank-decreasing existential move selector on an accepting configuration. -/
noncomputable def existBranch {k : ℕ} {State : Type} (atm : MultiTapeATM k Bool State)
    {w : List Bool} (c : Cfg k Bool State w) : Bool := by
  classical
  exact if h : ∃ n, atm.AcceptsWithin n c then
    if atm.AcceptsWithin (Nat.find h - 1) (atm.next false c) then false else true
  else false

theorem acceptsWithin_existBranch {k : ℕ} {State : Type} (atm : MultiTapeATM k Bool State)
    {w : List Bool} {c : Cfg k Bool State w} {q : State} {n : ℕ}
    (hacc : atm.AcceptsWithin n c) (hs : c.state = some q) (hu : atm.universal q = false) :
    ∃ m < n, atm.AcceptsWithin m (atm.next (existBranch atm c) c) := by
  classical
  have hex : ∃ n', atm.AcceptsWithin n' c := ⟨n, hacc⟩
  have hle : Nat.find hex ≤ n := Nat.find_min' hex hacc
  have hspec := Nat.find_spec hex
  have hne0 : Nat.find hex ≠ 0 := by
    intro h0; rw [h0] at hspec; exact atm.not_acceptsWithin_zero hs hspec
  have hsucc : Nat.find hex - 1 + 1 = Nat.find hex := by omega
  have hstep : ∃ b, atm.AcceptsWithin (Nat.find hex - 1) (atm.next b c) :=
    (atm.acceptsWithin_succ_of_existential hs hu).mp (hsucc.symm ▸ hspec)
  refine ⟨Nat.find hex - 1, by omega, ?_⟩
  dsimp only [existBranch]
  rw [dite_eq_left hex]
  split_ifs with hf
  · exact hf
  · obtain ⟨b, hb⟩ := hstep
    cases b
    · exact absurd hb hf
    · exact hb

/-! ### Auxiliary Bounds on `encodeCellPhase` -/

private theorem encodeCellPhase_lt_offCtrl {k numQ : ℕ} (m : ℕ) (cell : PlayCell k numQ) {p : ℕ}
    (hp : p ≤ m) : encodeCellPhase m cell p < offCtrl m := by
  rw [encodeCellPhase_eq]
  by_cases h0 : p = 0
  · rw [ite_eq_left h0]; simp only [stStart_eq, offCtrl_eq]; omega
  · rw [ite_eq_right h0, ite_eq_left hp]
    have hb1 : b2n (decide (∀ j ≤ p - 1, cell.addr.testBit j = false)) ≤ 1 := by
      cases decide (∀ j ≤ p - 1, cell.addr.testBit j = false) <;> decide
    have hb2 : b2n (cell.addr.testBit (p - 1)) ≤ 1 := by
      cases cell.addr.testBit (p - 1) <;> decide
    simp only [stAddr_eq, offCtrl_eq]; omega

private theorem encodeCellPhase_lt_stEnd {k numQ : ℕ} (m : ℕ) (cell : PlayCell k numQ) {p : ℕ}
    (hp : p < rosnerPeriod k m) : encodeCellPhase m cell p < stEnd k m numQ := by
  have hch : offCtrl m ≤ offBranch m numQ ∧ offBranch m numQ ≤ offOut m numQ ∧
      offOut m numQ ≤ offInCell m numQ ∧ offInCell m numQ ≤ offWorkCell m numQ ∧
      offWorkCell m numQ ≤ offHeadIn k m numQ ∧ offHeadIn k m numQ ≤ offHeadWork k m numQ ∧
      offHeadWork k m numQ ≤ stEnd k m numQ := by
    simp only [stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq,
      offOut_eq, offBranch_eq, offCtrl_eq]
    omega
  rw [encodeCellPhase_eq]
  by_cases h0 : p = 0
  · rw [ite_eq_left h0]; simp only [stStart_eq, offCtrl_eq] at hch ⊢; omega
  · rw [ite_eq_right h0]
    by_cases h1 : p ≤ m
    · rw [ite_eq_left h1]
      have hb1 : b2n (decide (∀ j ≤ p - 1, cell.addr.testBit j = false)) ≤ 1 := by
        cases decide (∀ j ≤ p - 1, cell.addr.testBit j = false) <;> decide
      have hb2 : b2n (cell.addr.testBit (p - 1)) ≤ 1 := by
        cases cell.addr.testBit (p - 1) <;> decide
      simp only [stAddr_eq, offCtrl_eq] at hch ⊢; omega
    · rw [ite_eq_right h1]
      by_cases h2 : p = m + 1
      · rw [ite_eq_left h2]
        have := cell.q.isLt
        cases decide (cell.addr % 2 ^ m = 0) <;>
          simp only [stCtrl_eq, offBranch_eq, b2n_eq, Bool.false_eq_true, ↓reduceIte] at hch ⊢ <;>
          omega
      · rw [ite_eq_right h2]
        by_cases h3 : p = m + 2
        · rw [ite_eq_left h3]
          cases cell.br <;>
            simp only [stBranch_eq, offOut_eq, b2n_eq, Bool.false_eq_true, ↓reduceIte] at hch ⊢ <;>
            omega
        · rw [ite_eq_right h3]
          by_cases h4 : p = m + 3
          · rw [ite_eq_left h4]
            have := cell.out.isLt
            simp only [stOut_eq, offInCell_eq] at hch ⊢; omega
          · rw [ite_eq_right h4]
            by_cases h5 : p = m + 4
            · rw [ite_eq_left h5]
              have := cell.inSym.isLt
              cases cell.inHead <;>
                simp only [stInCell_eq, offWorkCell_eq, b2n_eq, Bool.false_eq_true,
                  ↓reduceIte] at hch ⊢ <;> omega
            · rw [ite_eq_right h5]
              by_cases h6 : p < m + 5 + k
              · rw [ite_eq_left h6]
                have hj : p - (m + 5) < k := by omega
                rw [dite_eq_left hj]
                have := (cell.wSym ⟨p - (m + 5), hj⟩).isLt
                cases cell.wHead ⟨p - (m + 5), hj⟩ <;>
                  simp only [stWorkCell_eq, offHeadIn_eq, b2n_eq, Bool.false_eq_true,
                    ↓reduceIte] at hch ⊢ <;> omega
              · rw [ite_eq_right h6]
                by_cases h7 : p = m + 5 + k
                · rw [ite_eq_left h7]
                  have := cell.hIn.isLt
                  simp only [stHeadIn_eq, offHeadWork_eq] at hch ⊢; omega
                · rw [ite_eq_right h7]
                  have hj : p - (m + 6 + k) < k := by simp only [rosnerPeriod_eq] at hp; omega
                  rw [dite_eq_left hj]
                  have := (cell.hW ⟨p - (m + 6 + k), hj⟩).isLt
                  simp only [stHeadWork_eq, stEnd_eq, offEnd_eq]
                  omega

private theorem encodeCellPhase_eq_stCtrl_true_imp {k numQ : ℕ} (m : ℕ) (cell : PlayCell k numQ)
    {p q : ℕ} (hp : p < rosnerPeriod k m) (hq : q < numQ + 1)
    (h : encodeCellPhase m cell p = stCtrl m numQ true q) :
    p = m + 1 ∧ cell.addr % 2 ^ m = 0 := by
  have hch : offBranch m numQ ≤ offOut m numQ ∧ offOut m numQ ≤ offInCell m numQ ∧
      offInCell m numQ ≤ offWorkCell m numQ ∧ offWorkCell m numQ ≤ offHeadIn k m numQ ∧
      offHeadIn k m numQ ≤ offHeadWork k m numQ := by
    simp only [offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq, offOut_eq,
      offBranch_eq]
    omega
  rw [encodeCellPhase_eq] at h
  by_cases h0 : p = 0
  · rw [ite_eq_left h0] at h; simp only [stStart_eq, stCtrl_eq, offCtrl_eq, b2n_eq] at h; omega
  · rw [ite_eq_right h0] at h
    by_cases h1 : p ≤ m
    · rw [ite_eq_left h1] at h
      have hb1 : b2n (decide (∀ j ≤ p - 1, cell.addr.testBit j = false)) ≤ 1 := by
        cases decide (∀ j ≤ p - 1, cell.addr.testBit j = false) <;> decide
      have hb2 : b2n (cell.addr.testBit (p - 1)) ≤ 1 := by
        cases cell.addr.testBit (p - 1) <;> decide
      have hbt : b2n true = 1 := rfl
      simp only [stAddr_eq, stCtrl_eq, offCtrl_eq] at h; omega
    · rw [ite_eq_right h1] at h
      by_cases h2 : p = m + 1
      · rw [ite_eq_left h2] at h
        refine ⟨h2, ?_⟩
        by_contra hnz
        have hqlt := cell.q.isLt
        rw [decide_eq_false hnz] at h
        simp only [stCtrl_eq, b2n_false, b2n_true] at h
        omega
      · rw [ite_eq_right h2] at h
        by_cases h3 : p = m + 2
        · rw [ite_eq_left h3] at h
          cases cell.br <;> simp [stBranch_eq, offBranch_eq, stCtrl_eq, b2n_eq] at h <;> omega
        · rw [ite_eq_right h3] at h
          by_cases h4 : p = m + 3
          · rw [ite_eq_left h4] at h
            simp only [stOut_eq, offBranch_eq, stCtrl_eq, b2n_true] at h hch; omega
          · rw [ite_eq_right h4] at h
            by_cases h5 : p = m + 4
            · rw [ite_eq_left h5] at h
              cases cell.inHead <;>
                simp [stInCell_eq, offBranch_eq, stCtrl_eq] at h hch <;> omega
            · rw [ite_eq_right h5] at h
              by_cases h6 : p < m + 5 + k
              · rw [ite_eq_left h6] at h
                have hj : p - (m + 5) < k := by omega
                rw [dite_eq_left hj] at h
                cases cell.wHead ⟨p - (m + 5), hj⟩ <;>
                  simp [stWorkCell_eq, offBranch_eq, stCtrl_eq] at h hch <;> omega
              · rw [ite_eq_right h6] at h
                by_cases h7 : p = m + 5 + k
                · rw [ite_eq_left h7] at h
                  simp only [stHeadIn_eq, offBranch_eq, stCtrl_eq, b2n_true] at h hch; omega
                · rw [ite_eq_right h7] at h
                  have hj : p - (m + 6 + k) < k := by simp only [rosnerPeriod_eq] at hp; omega
                  rw [dite_eq_left hj] at h
                  simp only [stHeadWork_eq, offBranch_eq, stCtrl_eq, b2n_true] at h hch; omega

/-- Natural-number index of System's local successor choice at state index `s`, parameterized by
address width `m` and work-tape shift `shift`. -/
noncomputable def sysNextStateVal {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) (m shift : ℕ) {w : List Bool}
    (s : ℕ) (c : Cfg k Bool State w) (brCur : Bool) (a : ℕ) : ℕ := by
  classical
  exact
    if s = 0 then
      stAddr 0 (decide (a.testBit 0 = false)) (a.testBit 0)
    else if s < offCtrl m then
      let t := s - 1
      let r := t / 4
      let az := decide ((t % 4) / 2 = 1)
      if r + 1 < m then
        stAddr (r + 1) (if a.testBit (r + 1) then false else az) (a.testBit (r + 1))
      else
        stCtrl m numQ az (stateToFin eState c.state).val
    else if s < offBranch m numQ then
      let az := decide (numQ + 1 ≤ s - offCtrl m)
      stBranch m numQ (if az then existBranch atm c else brCur)
    else if s < offOut m numQ then
      stOut m numQ (outTrack c.output).val
    else if s < offInCell m numQ then
      stInCell m numQ (inTapeSym w a).val (decide (c.inputPos.val = a))
    else if s < offWorkCell m numQ then
      if hk : k = 0 then
        stHeadIn k m numQ (symToFin c.inputSymbol).val
      else
        let j0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
        stWorkCell m numQ 0 (symToFin (c.workTapes j0 ((a : ℤ) - (shift : ℤ)))).val
          (decide (c.workTapePos j0 = (a : ℤ) - (shift : ℤ)))
    else if s < offHeadIn k m numQ then
      let j := (s - offWorkCell m numQ) / 6
      if hj : j + 1 < k then
        let j' : Fin k := ⟨j + 1, hj⟩
        stWorkCell m numQ (j + 1) (symToFin (c.workTapes j' ((a : ℤ) - (shift : ℤ)))).val
          (decide (c.workTapePos j' = (a : ℤ) - (shift : ℤ)))
      else
        stHeadIn k m numQ (symToFin c.inputSymbol).val
    else if s < offHeadWork k m numQ then
      if hk : k = 0 then
        if a = 2 ^ m - 1 ∧ c.state = none ∧ c.output = [true] then stEnd k m numQ else stStart
      else
        let j0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
        stHeadWork k m numQ 0 (symToFin (c.workTapeSymbols j0)).val
    else if s < offEnd k m numQ then
      let j := (s - offHeadWork k m numQ) / 3
      if hj : j + 1 < k then
        let j' : Fin k := ⟨j + 1, hj⟩
        stHeadWork k m numQ (j + 1) (symToFin (c.workTapeSymbols j')).val
      else
        if a = 2 ^ m - 1 ∧ c.state = none ∧ c.output = [true] then stEnd k m numQ else stStart
    else
      stSink k m numQ

private theorem sysNextStateVal_lt {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) {m : ℕ} (hm4 : 4 ≤ m)
    (shift : ℕ) {w : List Bool} (s : ℕ) (c : Cfg k Bool State w) (brCur : Bool) (a : ℕ) :
    sysNextStateVal atm eState m shift s c brCur a < rosnerNumStates k numQ m := by
  classical
  unfold sysNextStateVal
  by_cases c0 : s = 0
  · rw [ite_eq_left c0]; exact stAddr_lt _ _ _ (by omega) _ _
  · rw [ite_eq_right c0]
    by_cases c1 : s < offCtrl m
    · rw [ite_eq_left c1]
      by_cases hr1 : (s - 1) / 4 + 1 < m
      · rw [ite_eq_left hr1]; exact stAddr_lt _ _ _ hr1 _ _
      · rw [ite_eq_right hr1]; exact stCtrl_lt _ _ _ _ (stateToFin eState c.state).isLt
    · rw [ite_eq_right c1]
      by_cases c2 : s < offBranch m numQ
      · rw [ite_eq_left c2]; exact stBranch_lt _ _ _ _
      · rw [ite_eq_right c2]
        by_cases c3 : s < offOut m numQ
        · rw [ite_eq_left c3]; exact stOut_lt _ _ _ (outTrack c.output).isLt
        · rw [ite_eq_right c3]
          by_cases c4 : s < offInCell m numQ
          · rw [ite_eq_left c4]; exact stInCell_lt _ _ _ (inTapeSym w a).isLt _
          · rw [ite_eq_right c4]
            by_cases c5 : s < offWorkCell m numQ
            · rw [ite_eq_left c5]
              by_cases hk : k = 0
              · rw [dite_eq_left hk]; exact stHeadIn_lt _ _ _ (symToFin _).isLt
              · rw [dite_eq_right hk]
                exact stWorkCell_lt _ _ _ (Nat.pos_of_ne_zero hk) (symToFin _).isLt _
            · rw [ite_eq_right c5]
              by_cases c6 : s < offHeadIn k m numQ
              · rw [ite_eq_left c6]
                by_cases hj : (s - offWorkCell m numQ) / 6 + 1 < k
                · rw [dite_eq_left hj]; exact stWorkCell_lt _ _ _ hj (symToFin _).isLt _
                · rw [dite_eq_right hj]; exact stHeadIn_lt _ _ _ (symToFin _).isLt
              · rw [ite_eq_right c6]
                by_cases c7 : s < offHeadWork k m numQ
                · rw [ite_eq_left c7]
                  by_cases hk : k = 0
                  · rw [dite_eq_left hk]
                    split_ifs
                    · exact stEnd_lt _ _ _
                    · exact stStart_lt _ _ _
                  · rw [dite_eq_right hk]
                    exact stHeadWork_lt _ _ _ (Nat.pos_of_ne_zero hk) (symToFin _).isLt
                · rw [ite_eq_right c7]
                  by_cases c8 : s < offEnd k m numQ
                  · rw [ite_eq_left c8]
                    by_cases hj : (s - offHeadWork k m numQ) / 3 + 1 < k
                    · rw [dite_eq_left hj]; exact stHeadWork_lt _ _ _ hj (symToFin _).isLt
                    · rw [dite_eq_right hj]
                      split_ifs
                      · exact stEnd_lt _ _ _
                      · exact stStart_lt _ _ _
                  · rw [ite_eq_right c8]; exact stSink_lt _ _ _

/-- Local successor choice for System (player `0`) at state `s`, configuration `c`, current
configuration branch bit `brCur`, and cell address `a`. -/
noncomputable def sysNextState {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) (c₁ c₂ : ℕ) {w : List Bool}
    (s : Fin (rosnerNumStates k (FinATMData.ofATM atm eState).numQ (rosnerAddrBits c₁ c₂ w.length)))
    (c : Cfg k Bool State w) (brCur : Bool) (a : ℕ) :
    Fin (rosnerNumStates k (FinATMData.ofATM atm eState).numQ (rosnerAddrBits c₁ c₂ w.length)) :=
  ⟨sysNextStateVal atm eState (rosnerAddrBits c₁ c₂ w.length) (rosnerShift c₁ c₂ w.length)
      s.val c brCur a,
    sysNextStateVal_lt atm eState (rosnerAddrBits_ge_four c₁ c₂ w.length)
      (rosnerShift c₁ c₂ w.length) s.val c brCur a⟩

private theorem sysNextState_valid {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) (c₁ c₂ : ℕ) (w : List Bool)
    (s : Fin (rosnerNumStates k (FinATMData.ofATM atm eState).numQ (rosnerAddrBits c₁ c₂ w.length)))
    (hown : (rosnerArena (FinATMData.ofATM atm eState) c₁ c₂ w).owner s = 0)
    (c : Cfg k Bool State w) (brCur : Bool) (a : ℕ) :
    (rosnerArena (FinATMData.ofATM atm eState) c₁ c₂ w).edges s
      (sysNextState atm eState c₁ c₂ s c brCur a) := by
  classical
  have hm4 : 4 ≤ rosnerAddrBits c₁ c₂ w.length := rosnerAddrBits_ge_four c₁ c₂ w.length
  have hlt : s.val < 6 * rosnerAddrBits c₁ c₂ w.length + 2 * numQ + 9 * k + 19 :=
    rosnerNumStates_eq k numQ (rosnerAddrBits c₁ c₂ w.length) ▸ s.isLt
  have hne1 : (rosnerArena (FinATMData.ofATM atm eState) c₁ c₂ w).owner s ≠ 1 := by
    rw [hown]; decide
  have hno1 := mt (rosnerArena_owner_eq_one_iff (FinATMData.ofATM atm eState) c₁ c₂ w s).mpr hne1
  push Not at hno1
  have hval : ∀ s', (sysNextState atm eState c₁ c₂ s' c brCur a).val =
      sysNextStateVal atm eState (rosnerAddrBits c₁ c₂ w.length) (rosnerShift c₁ c₂ w.length)
        s'.val c brCur a := fun _ => rfl
  by_cases c0 : s.val = 0
  · have hs : s = ⟨stStart, stStart_lt _ _ _⟩ := Fin.ext c0
    have hval_s : (⟨stStart, stStart_lt _ _ _⟩ :
        Fin (rosnerNumStates k (FinATMData.ofATM atm eState).numQ
          (rosnerAddrBits c₁ c₂ w.length))).val = 0 := rfl
    rw [hs, rosnerArena_edges_start, hval, hval_s, sysNextStateVal, ite_eq_left rfl]
    cases a.testBit 0 <;> simp
  · by_cases c1 : s.val < offCtrl (rosnerAddrBits c₁ c₂ w.length)
    · set t := s.val - 1
      have hsr : t / 4 < rosnerAddrBits c₁ c₂ w.length := by simp only [offCtrl_eq] at c1; omega
      have hs : s = ⟨stAddr (t / 4) (decide ((t % 4) / 2 = 1)) (decide (t % 2 = 1)),
          stAddr_lt _ _ _ hsr _ _⟩ := by
        apply Fin.ext; simp only [stAddr_eq, b2n_eq, decide_eq_true_eq]; split_ifs <;> omega
      have hval_s := (congrArg Fin.val hs).symm
      rw [hs, rosnerArena_edges_addr (hr := hsr), hval, hval_s, sysNextStateVal, ite_eq_right c0,
        ite_eq_left c1]
      by_cases hr1 : t / 4 + 1 < rosnerAddrBits c₁ c₂ w.length
      · rw [ite_eq_left hr1, ite_eq_left hr1]
        cases a.testBit (t / 4 + 1) <;> simp [t]
      · rw [ite_eq_right hr1, ite_eq_right hr1]
        exact ⟨_, (stateToFin eState c.state).isLt, rfl⟩
    · by_cases c2 : s.val < offBranch (rosnerAddrBits c₁ c₂ w.length) numQ
      · set t := s.val - offCtrl (rosnerAddrBits c₁ c₂ w.length)
        by_cases ct : t < numQ + 1
        · have ct' : t < (FinATMData.ofATM atm eState).numQ + 1 := ct
          have hs : s = ⟨stCtrl (rosnerAddrBits c₁ c₂ w.length)
              (FinATMData.ofATM atm eState).numQ false t, stCtrl_lt _ _ _ false ct'⟩ := by
            apply Fin.ext; simp [stCtrl_eq, b2n_eq]; omega
          have hval_s := (congrArg Fin.val hs).symm
          rw [hs, rosnerArena_edges_ctrl (hq := ct'), hval, hval_s, sysNextStateVal,
            ite_eq_right c0, ite_eq_right c1, ite_eq_left c2]
          exact ⟨_, rfl⟩
        · have hq : t - (numQ + 1) < (FinATMData.ofATM atm eState).numQ + 1 := by
            simp only [offBranch_eq, FinATMData.ofATM_numQ] at c2 ⊢; omega
          have hs : s = ⟨stCtrl (rosnerAddrBits c₁ c₂ w.length)
              (FinATMData.ofATM atm eState).numQ true (t - (numQ + 1)),
              stCtrl_lt _ _ _ true hq⟩ := by
            apply Fin.ext; simp [stCtrl_eq, b2n_eq, FinATMData.ofATM_numQ]; omega
          have hval_s := (congrArg Fin.val hs).symm
          rw [hs, rosnerArena_edges_ctrl (hq := hq), hval, hval_s, sysNextStateVal,
            ite_eq_right c0, ite_eq_right c1, ite_eq_left c2]
          exact ⟨_, rfl⟩
      · by_cases c3 : s.val < offOut (rosnerAddrBits c₁ c₂ w.length) numQ
        · have hs : s = ⟨stBranch (rosnerAddrBits c₁ c₂ w.length)
              (FinATMData.ofATM atm eState).numQ
              (decide (s.val = offBranch (rosnerAddrBits c₁ c₂ w.length) numQ + 1)),
              stBranch_lt _ _ _ _⟩ := by
            apply Fin.ext
            simp only [stBranch_eq, offOut_eq, b2n_eq, FinATMData.ofATM_numQ,
              decide_eq_true_eq] at c2 c3 ⊢
            split_ifs <;> omega
          have hval_s := (congrArg Fin.val hs).symm
          rw [hs, rosnerArena_edges_branch, hval, hval_s, sysNextStateVal, ite_eq_right c0,
            ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
          exact ⟨_, (outTrack c.output).isLt, rfl⟩
        · by_cases c4 : s.val < offInCell (rosnerAddrBits c₁ c₂ w.length) numQ
          · have ho : s.val - offOut (rosnerAddrBits c₁ c₂ w.length) numQ < 3 := by
              simp only [offInCell_eq] at c4; omega
            have hs : s = ⟨stOut (rosnerAddrBits c₁ c₂ w.length)
                (FinATMData.ofATM atm eState).numQ
                (s.val - offOut (rosnerAddrBits c₁ c₂ w.length) numQ), stOut_lt _ _ _ ho⟩ := by
              apply Fin.ext; simp only [stOut_eq, FinATMData.ofATM_numQ]; omega
            have hval_s := (congrArg Fin.val hs).symm
            rw [hs, rosnerArena_edges_out (ho := ho), hval, hval_s, sysNextStateVal,
              ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]
            exact ⟨_, (inTapeSym w a).isLt, _, rfl⟩
          · by_cases c5 : s.val < offWorkCell (rosnerAddrBits c₁ c₂ w.length) numQ
            · set t := s.val - offInCell (rosnerAddrBits c₁ c₂ w.length) numQ
              have hsy : t / 2 < 3 := by simp only [offWorkCell_eq] at c5; omega
              have hs : s = ⟨stInCell (rosnerAddrBits c₁ c₂ w.length)
                  (FinATMData.ofATM atm eState).numQ (t / 2)
                  (decide (t % 2 = 1)), stInCell_lt _ _ _ hsy _⟩ := by
                apply Fin.ext
                simp only [stInCell_eq, b2n_eq, FinATMData.ofATM_numQ, decide_eq_true_eq]
                split_ifs <;> omega
              have hval_s := (congrArg Fin.val hs).symm
              rw [hs, rosnerArena_edges_inCell (hs := hsy), hval, hval_s, sysNextStateVal,
                ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
                ite_eq_right c4, ite_eq_left c5]
              by_cases hk : k = 0
              · rw [dite_eq_left hk, ite_eq_left hk]; exact ⟨_, (symToFin _).isLt, rfl⟩
              · rw [dite_eq_right hk, ite_eq_right hk]; exact ⟨_, (symToFin _).isLt, _, rfl⟩
            · by_cases c6 : s.val < offHeadIn k (rosnerAddrBits c₁ c₂ w.length) numQ
              · set t := s.val - offWorkCell (rosnerAddrBits c₁ c₂ w.length) numQ
                have hj : t / 6 < k := by simp only [offHeadIn_eq] at c6; omega
                have hsy : (t % 6) / 2 < 3 := by omega
                have hs : s = ⟨stWorkCell (rosnerAddrBits c₁ c₂ w.length)
                    (FinATMData.ofATM atm eState).numQ (t / 6) ((t % 6) / 2)
                    (decide (t % 2 = 1)), stWorkCell_lt _ _ _ hj hsy _⟩ := by
                  apply Fin.ext
                  simp only [stWorkCell_eq, b2n_eq, FinATMData.ofATM_numQ, decide_eq_true_eq]
                  split_ifs <;> omega
                have hval_s := (congrArg Fin.val hs).symm
                rw [hs, rosnerArena_edges_workCell (hj := hj) (hs := hsy), hval, hval_s,
                  sysNextStateVal, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2,
                  ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_left c6]
                by_cases hj1 : t / 6 + 1 < k
                · rw [dite_eq_left hj1, ite_eq_left hj1]; exact ⟨_, (symToFin _).isLt, _, rfl⟩
                · rw [dite_eq_right hj1, ite_eq_right hj1]; exact ⟨_, (symToFin _).isLt, rfl⟩
              · by_cases c7 : s.val < offHeadWork k (rosnerAddrBits c₁ c₂ w.length) numQ
                · have hsy : s.val - offHeadIn k (rosnerAddrBits c₁ c₂ w.length) numQ < 3 := by
                    simp only [offHeadWork_eq] at c7; omega
                  have hs : s = ⟨stHeadIn k (rosnerAddrBits c₁ c₂ w.length)
                      (FinATMData.ofATM atm eState).numQ
                      (s.val - offHeadIn k (rosnerAddrBits c₁ c₂ w.length) numQ),
                      stHeadIn_lt _ _ _ hsy⟩ := by
                    apply Fin.ext; simp only [stHeadIn_eq, FinATMData.ofATM_numQ]; omega
                  have hval_s := (congrArg Fin.val hs).symm
                  rw [hs, rosnerArena_edges_headIn (hs := hsy), hval, hval_s, sysNextStateVal,
                    ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
                    ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_left c7]
                  by_cases hk : k = 0
                  · rw [dite_eq_left hk, ite_eq_left hk]
                    split_ifs
                    · exact Or.inr rfl
                    · exact Or.inl rfl
                  · rw [dite_eq_right hk, ite_eq_right hk]; exact ⟨_, (symToFin _).isLt, rfl⟩
                · by_cases c8 : s.val < offEnd k (rosnerAddrBits c₁ c₂ w.length) numQ
                  · set t := s.val - offHeadWork k (rosnerAddrBits c₁ c₂ w.length) numQ
                    have hj : t / 3 < k := by simp only [offEnd_eq] at c8; omega
                    have hsy : t % 3 < 3 := by omega
                    have hs : s = ⟨stHeadWork k (rosnerAddrBits c₁ c₂ w.length)
                        (FinATMData.ofATM atm eState).numQ (t / 3) (t % 3),
                        stHeadWork_lt _ _ _ hj hsy⟩ := by
                      apply Fin.ext; simp only [stHeadWork_eq, FinATMData.ofATM_numQ]; omega
                    have hval_s := (congrArg Fin.val hs).symm
                    rw [hs, rosnerArena_edges_headWork (hj := hj) (hs := hsy), hval, hval_s,
                      sysNextStateVal, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2,
                      ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6,
                      ite_eq_right c7, ite_eq_left c8]
                    by_cases hj1 : t / 3 + 1 < k
                    · rw [dite_eq_left hj1, ite_eq_left hj1]; exact ⟨_, (symToFin _).isLt, rfl⟩
                    · rw [dite_eq_right hj1, ite_eq_right hj1]
                      split_ifs
                      · exact Or.inr rfl
                      · exact Or.inl rfl
                  · have hneEnd : s.val ≠ stEnd k (rosnerAddrBits c₁ c₂ w.length) numQ := hno1.2.1
                    have hsink : s.val = stSink k (rosnerAddrBits c₁ c₂ w.length) numQ := by
                      by_contra hneS
                      have hltS : s.val < stSink k (rosnerAddrBits c₁ c₂ w.length) numQ := by
                        simp only [stSink_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq,
                          offWorkCell_eq, offInCell_eq, offOut_eq, offBranch_eq,
                          offCtrl_eq] at hlt hneS ⊢
                        omega
                      set t := s.val - (offEnd k (rosnerAddrBits c₁ c₂ w.length) numQ + 1)
                      have htarg := hno1.2.2 (t / 2)
                        (by simp only [stSink_eq, stEnd_eq] at hltS hneEnd; omega)
                        (decide (t % 2 = 1))
                      apply htarg
                      have hb : b2n (decide (t % 2 = 1)) = t % 2 := by
                        by_cases h2 : t % 2 = 1
                        · rw [decide_eq_true h2, b2n_true]; omega
                        · rw [decide_eq_false h2, b2n_false]; omega
                      simp only [stTarget_eq, stEnd_eq, FinATMData.ofATM_numQ] at hneEnd ⊢; omega
                    have hs : s = ⟨stSink k (rosnerAddrBits c₁ c₂ w.length)
                        (FinATMData.ofATM atm eState).numQ, stSink_lt _ _ _⟩ := Fin.ext hsink
                    have hval_s := (congrArg Fin.val hs).symm
                    rw [hs, rosnerArena_edges_sink, hval, hval_s, sysNextStateVal, ite_eq_right c0,
                      ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4,
                      ite_eq_right c5, ite_eq_right c6, ite_eq_right c7, ite_eq_right c8]
                    rfl

/-- System's honest-simulation strategy in `rosnerArena (FinATMData.ofATM atm eState) c₁ c₂ w`. -/
noncomputable def rosnerSysStrategy {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) (c₁ c₂ : ℕ) (w : List Bool) :
    (rosnerArena (FinATMData.ofATM atm eState) c₁ c₂ w).Strategy 0 where
  move h hh :=
    let G := rosnerArena (FinATMData.ofATM atm eState) c₁ c₂ w
    let u := h.length - 1
    let m := rosnerAddrBits c₁ c₂ w.length
    let L := rosnerPeriod k m
    let B := rosnerBlockTicks k c₁ c₂ w.length
    let t := u / B
    let a := (u / L) % 2 ^ m
    let c := atm.toPTM.stepCoins (coinsBefore c₁ c₂ w.length h t) (atm.toPTM.toNTM.initCfg w)
    sysNextState atm eState c₁ c₂ (G.histLast (G.mem_Hist_of_mem_HistOf hh)) c
      (brAt c₁ c₂ w.length h t) a
  valid _h hh :=
    sysNextState_valid atm eState c₁ c₂ w _
      ((rosnerArena (FinATMData.ofATM atm eState) c₁ c₂ w).owner_histLast_of_mem_HistOf hh) _ _ _

/-! ### Phase Agreement Helper for `sysNextStateVal` on `encodeCellPhase` -/

private theorem sysNextStateVal_on_cell {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) (c₁ c₂ : ℕ) {w : List Bool}
    (c : Cfg k Bool State w) (br : Bool) {m a p : ℕ} (hm4 : 4 ≤ m)
    (ha : a < 2 ^ m) (hp : p < rosnerPeriod k m) (hp_ne : p ≠ m + 1 ∨ a ≠ 0) :
    sysNextStateVal atm eState m (rosnerShift c₁ c₂ w.length)
        (encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p) c br a =
      if p + 1 < rosnerPeriod k m then
        encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) (p + 1)
      else if a = 2 ^ m - 1 ∧ c.state = none ∧ c.output = [true] then stEnd k m numQ
      else stStart := by
  classical
  have hch : 0 < offCtrl m ∧ offCtrl m ≤ offBranch m numQ ∧
      offBranch m numQ ≤ offOut m numQ ∧ offOut m numQ ≤ offInCell m numQ ∧
      offInCell m numQ ≤ offWorkCell m numQ ∧ offWorkCell m numQ ≤ offHeadIn k m numQ ∧
      offHeadIn k m numQ ≤ offHeadWork k m numQ ∧ offHeadWork k m numQ ≤ offEnd k m numQ := by
    simp only [offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq,
      offOut_eq, offBranch_eq, offCtrl_eq]
    omega
  unfold sysNextStateVal
  by_cases h0 : p = 0
  · subst h0
    have hph0 : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) 0 = 0 := rfl
    have h1lt : 1 < rosnerPeriod k m := by simp only [rosnerPeriod_eq]; omega
    rw [ite_eq_left hph0, ite_eq_left h1lt, encodeCellPhase_eq, ite_eq_right (by omega),
      ite_eq_left (by omega)]
    simp only [cfgToPlayCell_addr, Nat.sub_self, Nat.le_zero, forall_eq]
  · by_cases h1 : p ≤ m
    · have hph : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p =
          stAddr (p - 1) (decide (∀ j ≤ p - 1, a.testBit j = false)) (a.testBit (p - 1)) := by
        rw [encodeCellPhase_eq, ite_eq_right h0, ite_eq_left h1]; rfl
      have hne0 : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p ≠ 0 := by
        rw [hph]; simp only [stAddr_eq]; omega
      have hltC : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p < offCtrl m :=
        encodeCellPhase_lt_offCtrl m _ h1
      have hdiv : (encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p - 1) / 4 = p - 1 := by
        rw [hph]; cases decide (∀ j ≤ p - 1, a.testBit j = false) <;>
          cases a.testBit (p - 1) <;> simp [stAddr_eq, b2n_eq] <;> omega
      have haz :
          decide (((encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p - 1) % 4) / 2 = 1) =
            decide (∀ j ≤ p - 1, a.testBit j = false) := by
        rw [hph]; cases decide (∀ j ≤ p - 1, a.testBit j = false) <;>
          cases a.testBit (p - 1) <;> simp [stAddr_eq, b2n_eq] <;> omega
      have hplt : p + 1 < rosnerPeriod k m := by simp only [rosnerPeriod_eq]; omega
      rw [ite_eq_right hne0, ite_eq_left hltC, ite_eq_left hplt]
      dsimp only
      rw [hdiv, haz]
      by_cases hpm : p < m
      · have hr1 : p - 1 + 1 < m := by omega
        rw [ite_eq_left hr1]
        conv_rhs => rw [encodeCellPhase_eq, ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [cfgToPlayCell_addr, show p - 1 + 1 = p by omega, Nat.add_sub_cancel]
        congr 1
        apply Bool.eq_iff_iff.mpr
        cases hbp : a.testBit p
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          constructor
          · intro hall j hj
            by_cases hjp : j = p
            · subst hjp; exact hbp
            · exact hall j (by omega)
          · intro hall j hj; exact hall j (by omega)
        · simp only [↓reduceIte, Bool.false_eq_true, false_iff, decide_eq_true_eq]
          intro hall; have := hall p le_rfl; rw [hbp] at this; cases this
      · have hpeq : p = m := by omega
        have hr1 : ¬ (p - 1 + 1 < m) := by omega
        rw [ite_eq_right hr1, encodeCellPhase_eq, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]
        simp only [cfgToPlayCell_addr, cfgToPlayCell_q]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Nat.mod_eq_of_lt ha]
        constructor
        · intro hall
          apply Nat.eq_of_testBit_eq; intro r
          rw [Nat.zero_testBit]
          by_cases hr : r < m
          · exact hall r (by omega)
          · exact Nat.testBit_lt_two_pow
              (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
        · intro ha0 j _; subst ha0; exact Nat.zero_testBit j
    · by_cases h2 : p = m + 1
      · have ha_nz : a ≠ 0 := hp_ne.resolve_left (not_not.mpr h2)
        have hph : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p =
            stCtrl m numQ false (stateToFin eState c.state).val := by
          rw [encodeCellPhase_eq, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
          simp only [cfgToPlayCell_addr, cfgToPlayCell_q, Nat.mod_eq_of_lt ha, ha_nz, decide_false]
        have hqlt := (stateToFin eState c.state).isLt
        have hne0 : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p ≠ 0 := by
          rw [hph]; simp only [stCtrl_eq, offCtrl_eq]; omega
        have hgeC : ¬ encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p < offCtrl m := by
          rw [hph]; simp only [stCtrl_eq]; omega
        have hltB : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p < offBranch m numQ := by
          rw [hph]; simp only [stCtrl_eq, offBranch_eq, b2n_false]; omega
        have hazF : ¬ numQ + 1 ≤ encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p -
            offCtrl m := by
          rw [hph]; simp only [stCtrl_eq, b2n_false]; omega
        have hplt : p + 1 < rosnerPeriod k m := by simp only [rosnerPeriod_eq]; omega
        rw [ite_eq_right hne0, ite_eq_right hgeC, ite_eq_left hltB, ite_eq_left hplt]
        dsimp only
        rw [decide_eq_false hazF, ite_eq_right Bool.false_ne_true, encodeCellPhase_eq,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]
        rfl
      · by_cases h3 : p = m + 2
        · have hph : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p =
              stBranch m numQ br := by
            rw [encodeCellPhase_eq, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
              ite_eq_left h3]
            rfl
          have hplt : p + 1 < rosnerPeriod k m := by simp only [rosnerPeriod_eq]; omega
          have h0' : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p ≠ 0 := by
            rw [hph]; simp only [stBranch_eq, offBranch_eq, offCtrl_eq]; omega
          have h1' : ¬ encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p < offCtrl m := by
            rw [hph]; simp only [stBranch_eq, offBranch_eq]; omega
          have h2' : ¬ encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p <
              offBranch m numQ := by
            rw [hph]; simp only [stBranch_eq]; omega
          have h3' : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p < offOut m numQ := by
            rw [hph]; cases br <;> simp [stBranch_eq, offOut_eq, b2n_eq]
          rw [ite_eq_right h0', ite_eq_right h1', ite_eq_right h2', ite_eq_left h3',
            ite_eq_left hplt, encodeCellPhase_eq, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          rfl
        · by_cases h4 : p = m + 3
          · have hph : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p =
                stOut m numQ (outTrack c.output).val := by
              rw [encodeCellPhase_eq, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
                ite_eq_right h3, ite_eq_left h4]
              rfl
            have hplt : p + 1 < rosnerPeriod k m := by simp only [rosnerPeriod_eq]; omega
            have ho := (outTrack c.output).isLt
            have h0' : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p ≠ 0 := by
              rw [hph]; simp only [stOut_eq, offOut_eq, offBranch_eq, offCtrl_eq]; omega
            have h1' : ¬ encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p < offCtrl m := by
              rw [hph]; simp only [stOut_eq, offOut_eq, offBranch_eq]; omega
            have h2' : ¬ encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p <
                offBranch m numQ := by
              rw [hph]; simp only [stOut_eq, offOut_eq]; omega
            have h3' : ¬ encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p <
                offOut m numQ := by
              rw [hph]; simp only [stOut_eq]; omega
            have h4' : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p <
                offInCell m numQ := by
              rw [hph]; simp only [stOut_eq, offInCell_eq]; omega
            rw [ite_eq_right h0', ite_eq_right h1', ite_eq_right h2', ite_eq_right h3',
              ite_eq_left h4', ite_eq_left hplt, encodeCellPhase_eq, ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega)]
            rfl
          · by_cases h5 : p = m + 4
            · have hph : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p =
                  stInCell m numQ (inTapeSym w a).val (decide (c.inputPos.val = a)) := by
                rw [encodeCellPhase_eq, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
                  ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
                rfl
              have hplt : p + 1 < rosnerPeriod k m := by simp only [rosnerPeriod_eq]; omega
              have hs := (inTapeSym w a).isLt
              have hge : offInCell m numQ ≤
                  encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p := by
                rw [hph]; simp only [stInCell_eq]; omega
              have h5' : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p <
                  offWorkCell m numQ := by
                rw [hph]; cases decide (c.inputPos.val = a) <;>
                  simp [stInCell_eq, offWorkCell_eq, b2n_eq] <;> omega
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h5',
                ite_eq_left hplt]
              by_cases hk : k = 0
              · rw [dite_eq_left hk, encodeCellPhase_eq, ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left (by omega)]
                rfl
              · rw [dite_eq_right hk, encodeCellPhase_eq, ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
                dsimp only
                rw [show p + 1 - (m + 5) = 0 by omega, dite_eq_left (Nat.pos_of_ne_zero hk)]
                rfl
            · by_cases h6 : p < m + 5 + k
              · have hj : p - (m + 5) < k := by omega
                let jFin : Fin k := ⟨p - (m + 5), hj⟩
                have hph : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p =
                    stWorkCell m numQ jFin.val
                      (symToFin (c.workTapes jFin ((a : ℤ) - (rosnerShift c₁ c₂ w.length : ℤ)))).val
                      (decide (c.workTapePos jFin =
                        (a : ℤ) - (rosnerShift c₁ c₂ w.length : ℤ))) := by
                  rw [encodeCellPhase_eq, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
                    ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6]
                  dsimp only; rw [dite_eq_left hj]; rfl
                have hplt : p + 1 < rosnerPeriod k m := by simp only [rosnerPeriod_eq]; omega
                have hsy :=
                  (symToFin (c.workTapes jFin ((a : ℤ) - (rosnerShift c₁ c₂ w.length : ℤ)))).isLt
                have hge : offWorkCell m numQ ≤
                    encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p := by
                  rw [hph]; simp only [stWorkCell_eq]; omega
                have h6' : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p <
                    offHeadIn k m numQ := by
                  rw [hph]
                  cases decide (c.workTapePos jFin = (a : ℤ) - (rosnerShift c₁ c₂ w.length : ℤ)) <;>
                    simp [stWorkCell_eq, offHeadIn_eq, b2n_eq] <;> omega
                have hdiv : (encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p -
                    offWorkCell m numQ) / 6 = jFin.val := by
                  rw [hph]
                  cases decide (c.workTapePos jFin = (a : ℤ) - (rosnerShift c₁ c₂ w.length : ℤ)) <;>
                    simp [stWorkCell_eq, b2n_eq] <;> omega
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left h6', ite_eq_left hplt]
                dsimp only
                rw [hdiv]
                by_cases hj1 : jFin.val + 1 < k
                · rw [dite_eq_left hj1, encodeCellPhase_eq, ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_left (by dsimp [jFin] at hj1; omega)]
                  dsimp only
                  have hj1' : p + 1 - (m + 5) = jFin.val + 1 := by dsimp [jFin]; omega
                  simp only [hj1', hj1, ↓reduceDIte]; rfl
                · rw [dite_eq_right hj1, encodeCellPhase_eq, ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by dsimp [jFin] at hj1; omega),
                    ite_eq_left (by dsimp [jFin] at hj1; omega)]
                  rfl
              · by_cases h8 : p = m + 5 + k
                · have hph : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p =
                      stHeadIn k m numQ (symToFin c.inputSymbol).val := by
                    rw [encodeCellPhase_eq, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
                      ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
                      ite_eq_left h8]
                    rfl
                  have hsy := (symToFin c.inputSymbol).isLt
                  have hge : offHeadIn k m numQ ≤
                      encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p := by
                    rw [hph]; simp only [stHeadIn_eq]; omega
                  have h7' : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p <
                      offHeadWork k m numQ := by
                    rw [hph]; simp only [stHeadIn_eq, offHeadWork_eq]; omega
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_left h7']
                  by_cases hk : k = 0
                  · have hnl : ¬ p + 1 < rosnerPeriod k m := by simp only [rosnerPeriod_eq]; omega
                    rw [dite_eq_left hk, ite_eq_right hnl]
                  · have hplt : p + 1 < rosnerPeriod k m := by simp only [rosnerPeriod_eq]; omega
                    rw [dite_eq_right hk, ite_eq_left hplt, encodeCellPhase_eq,
                      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right (by omega), ite_eq_right (by omega)]
                    dsimp only
                    rw [show p + 1 - (m + 6 + k) = 0 by omega, dite_eq_left (Nat.pos_of_ne_zero hk)]
                    rfl
                · have hj : p - (m + 6 + k) < k := by simp only [rosnerPeriod_eq] at hp; omega
                  let jFin : Fin k := ⟨p - (m + 6 + k), hj⟩
                  have hph : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p =
                      stHeadWork k m numQ jFin.val (symToFin (c.workTapeSymbols jFin)).val := by
                    rw [encodeCellPhase_eq, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
                      ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
                      ite_eq_right h8]
                    dsimp only; rw [dite_eq_left hj]; rfl
                  have hsy := (symToFin (c.workTapeSymbols jFin)).isLt
                  have hge : offHeadWork k m numQ ≤
                      encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p := by
                    rw [hph]; simp only [stHeadWork_eq]; omega
                  have h8' : encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p <
                      offEnd k m numQ := by
                    rw [hph]; simp only [stHeadWork_eq, offEnd_eq]; omega
                  have hdiv : (encodeCellPhase m (cfgToPlayCell eState c₁ c₂ c br a) p -
                      offHeadWork k m numQ) / 3 = jFin.val := by
                    rw [hph]; simp only [stHeadWork_eq]; omega
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h8']
                  dsimp only
                  rw [hdiv]
                  by_cases hj1 : jFin.val + 1 < k
                  · have hplt : p + 1 < rosnerPeriod k m := by
                      simp only [rosnerPeriod_eq, jFin] at hj1 ⊢; omega
                    rw [dite_eq_left hj1, ite_eq_left hplt, encodeCellPhase_eq,
                      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right (by omega), ite_eq_right (by omega)]
                    dsimp only
                    have hj1' : p + 1 - (m + 6 + k) = jFin.val + 1 := by dsimp [jFin]; omega
                    simp only [hj1', hj1, ↓reduceDIte]; rfl
                  · have hnl : ¬ p + 1 < rosnerPeriod k m := by
                      simp only [rosnerPeriod_eq, jFin] at hj1 hp ⊢; omega
                    rw [dite_eq_right hj1, ite_eq_right hnl]

/-! ### Forward Soundness Theorem (`rosner_sound`) -/

private theorem div_succ_of_mod_ne_zero {i d : ℕ} (hd : 0 < d) (h : (i + 1) % d ≠ 0) :
    (i + 1) / d = i / d ∧ i % d + 1 = (i + 1) % d := by
  have h1 := Nat.div_add_mod i d
  have h2 := Nat.div_add_mod (i + 1) d
  have hm1 := Nat.mod_lt i hd
  have hm2 := Nat.mod_lt (i + 1) hd
  have hdiv : (i + 1) / d = i / d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hlt); rw [Nat.mul_succ] at this; omega
    · have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hgt); rw [Nat.mul_succ] at this; omega
  rw [hdiv] at h2
  exact ⟨hdiv, by omega⟩

private theorem div_succ_of_mod_eq_zero {i d : ℕ} (hd : 0 < d) (h : (i + 1) % d = 0) :
    (i + 1) / d = i / d + 1 := by
  have h1 := Nat.div_add_mod i d
  have h2 := Nat.div_add_mod (i + 1) d
  have hm1 := Nat.mod_lt i hd
  rw [h, Nat.add_zero] at h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Nat.mul_le_mul_left d (show (i + 1) / d ≤ i / d by omega)
    omega
  · have := Nat.mul_le_mul_left d (show i / d + 2 ≤ (i + 1) / d by omega)
    rw [Nat.mul_add] at this; omega

/-- **Forward Soundness**: if `atm` accepts `w` within `O(2 ^ n)` space, then `rosnerSysStrategy`
wins `rosnerLTL` against every Environment strategy `σ₁`. -/
theorem rosner_sound {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) (w : List Bool)
    (hspace : atm.toPTM.toNTM.RunsInSpace w (rosnerSpace c₁ c₂ w.length))
    (hacc : atm.Accepts w) :
    let M := FinATMData.ofATM atm eState
    let G := rosnerArena M c₁ c₂ w
    let hser := (rosnerInstance M c₁ c₂ w).toArena_isSerial (rosnerInstance_wellFormed M c₁ c₂ w)
    ∃ σ₀ : G.Strategy 0, ∀ σ₁ : G.Strategy 1,
      G.outcome hser (profile2 G σ₀ σ₁) ∈ (rosnerLTL M c₁ c₂ w).objective G := by
  classical
  let M := FinATMData.ofATM atm eState
  let G := rosnerArena M c₁ c₂ w
  let hser := (rosnerInstance M c₁ c₂ w).toArena_isSerial (rosnerInstance_wellFormed M c₁ c₂ w)
  let m := rosnerAddrBits c₁ c₂ w.length
  let L := rosnerPeriod k m
  let B := rosnerBlockTicks k c₁ c₂ w.length
  have hm4 : 4 ≤ m := rosnerAddrBits_ge_four c₁ c₂ w.length
  have hLpos : 0 < L := by simp only [L, rosnerPeriod_eq]; omega
  have hBpos : 0 < B := rosnerBlockTicks_pos k c₁ c₂ w.length
  have h2mPos : 0 < 2 ^ m := Nat.two_pow_pos m
  refine ⟨rosnerSysStrategy atm eState c₁ c₂ w, fun σ₁ => ?_⟩
  set π := G.outcome hser (profile2 G (rosnerSysStrategy atm eState c₁ c₂ w) σ₁)
  have hπ_out : G.IsOutcome (profile2 G (rosnerSysStrategy atm eState c₁ c₂ w) σ₁) π :=
    G.isOutcome_outcome hser _
  have hπ_play : π ∈ G.Plays := hπ_out.mem_Plays
  have hσ0_comp : G.Compatible (rosnerSysStrategy atm eState c₁ c₂ w) π := by
    simpa using hπ_out.compatible 0
  let cfgAt : ℕ → Cfg k Bool State w := fun t =>
    atm.toPTM.stepCoins (playCoins c₁ c₂ w.length π t) (atm.toPTM.toNTM.initCfg w)
  let brOf : ℕ → Bool := playBr c₁ c₂ w.length π
  have hcfg0 : cfgAt 0 = atm.toPTM.toNTM.initCfg w := rfl
  have hcfg_succ : ∀ t, cfgAt (t + 1) = atm.next (brOf t) (cfgAt t) := fun t =>
    stepCoins_playCoins_succ atm c₁ c₂ π t
  -- Helper: if `π (t * B) = stStart` and `∃ n, atm.AcceptsWithin n (cfgAt t)`, then the entire
  -- configuration block `t` follows `cfgToPlayCell eState c₁ c₂ (cfgAt t) (brOf t) a`, and either
  -- `cfgAt t` is halted-accepting (ending at `stEnd`) or `π ((t + 1) * B) = stStart` with
  -- strictly smaller acceptance rank for `cfgAt (t + 1)`.
  have hblock : ∀ t, (π (t * B)).val = stStart → (hAt : ∃ n, atm.AcceptsWithin n (cfgAt t)) →
      (∀ a < 2 ^ m, ∀ p < L,
        (π (t * B + a * L + p)).val =
          encodeCellPhase m (cfgToPlayCell eState c₁ c₂ (cfgAt t) (brOf t) a) p) ∧
      (if (cfgAt t).state = none ∧ (cfgAt t).output = [true] then
        (π ((t + 1) * B)).val = stEnd k m numQ
      else
        (π ((t + 1) * B)).val = stStart ∧
        ∃ n' < Nat.find hAt, atm.AcceptsWithin n' (cfgAt (t + 1))) := by
    intro t htStart hAt
    -- Prove cell-by-cell by induction on `a < 2 ^ m` that `π (t * B + a * L)` starts at `stStart`
    -- and every phase `p < L` matches `encodeCellPhase m (cfgToPlayCell ... a) p`.
    have hcellA : ∀ a < 2 ^ m, (π (t * B + a * L)).val = stStart →
        (∀ p < L, (π (t * B + a * L + p)).val =
          encodeCellPhase m (cfgToPlayCell eState c₁ c₂ (cfgAt t) (brOf t) a) p) ∧
        (π (t * B + (a + 1) * L)).val =
          if a = 2 ^ m - 1 ∧ (cfgAt t).state = none ∧ (cfgAt t).output = [true] then
            stEnd k m numQ
          else stStart := by
      intro a ha haStart
      -- First handle phases `p < L` and the transition out of `p = L - 1` by induction on `p`.
      have hphase : ∀ p ≤ L,
          if hp : p < L then
            (π (t * B + a * L + p)).val =
              encodeCellPhase m (cfgToPlayCell eState c₁ c₂ (cfgAt t) (brOf t) a) p
          else
            (π (t * B + a * L + p)).val =
              if a = 2 ^ m - 1 ∧ (cfgAt t).state = none ∧ (cfgAt t).output = [true] then
                stEnd k m numQ
              else stStart := by
        intro p
        induction p with
        | zero =>
          intro _; rw [dite_eq_left hLpos]; simpa [encodeCellPhase_eq] using haStart
        | succ p ih =>
          intro hpLe
          have hp : p < L := by omega
          have hcur := ih (by omega)
          rw [dite_eq_left hp] at hcur
          set u := t * B + a * L + p
          have hdivB : u / B = t := by
            have h1 : a * L + p < B := by dsimp only [B, rosnerBlockTicks]; nlinarith
            rw [show u = B * t + (a * L + p) by ring, Nat.mul_add_div hBpos,
              Nat.div_eq_of_lt h1, Nat.add_zero]
          have hmodA : (u / L) % 2 ^ m = a := by
            rw [show u = L * (t * 2 ^ m + a) + p by
                dsimp only [u, B, L, m, rosnerBlockTicks]; ring,
              Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp, Nat.add_zero, Nat.mul_comm t (2 ^ m),
              Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
          have hcoins : coinsBefore c₁ c₂ w.length (Arena.prefixOf π u) t =
              playCoins c₁ c₂ w.length π t :=
            coinsBefore_prefixOf c₁ c₂ w.length π (by dsimp only [u, B]; omega)
          -- Special case: `p = m + 1` and `a = 0` (branch selection step!).
          by_cases hbrStep : p = m + 1 ∧ a = 0
          · rcases hbrStep with ⟨rfl, rfl⟩
            have hnextLt : m + 1 + 1 < L := by simp only [L, rosnerPeriod_eq]; omega
            rw [dite_eq_left hnextLt]
            have hctrlEq : π u = ⟨stCtrl m numQ true (stateToFin eState (cfgAt t).state).val,
                stCtrl_lt _ _ _ true (stateToFin eState (cfgAt t).state).isLt⟩ := by
              apply Fin.ext
              rw [hcur]
              simp only [encodeCellPhase_eq, cfgToPlayCell_addr, cfgToPlayCell_q]
              simp only [show m + 1 ≠ 0 by omega, show ¬ m + 1 ≤ m by omega, ↓reduceIte,
                Nat.zero_mod, decide_true]
            have hedge := (rosnerArena_edges_ctrl M c₁ c₂ w true
              (stateToFin eState (cfgAt t).state).isLt (π (u + 1))).mp
              (hctrlEq ▸ G.mem_Plays_edge hπ_play u)
            obtain ⟨b, hb⟩ := hedge
            have hbrEq : brOf t = b := by
              dsimp only [brOf, playBr]
              have hu1 : t * B + (m + 2) = u + 1 := by dsimp [u]; omega
              rw [hu1, hb]
              cases b <;> simp [stBranch_eq, b2n_eq]
            rw [hbrEq, show t * B + 0 * L + (m + 1 + 1) = u + 1 by dsimp [u]; omega, hb]
            rw [encodeCellPhase_eq, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega)]
            rfl
          · -- All other steps are controlled by System (player `0`)!
            have hp_ne : p ≠ m + 1 ∨ a ≠ 0 := by tauto
            have hown0 : G.owner (π u) = 0 := by
              have hne1 : G.owner (π u) ≠ 1 := by
                intro h1
                have ho1 := (rosnerArena_owner_eq_one_iff M c₁ c₂ w (π u)).mp h1
                rw [hcur] at ho1
                rcases ho1 with ⟨q, hq, _⟩ | hend | ⟨r, hr, b, htarg⟩
                · have hqlt : 1 + q.val < numQ + 1 := by
                    have := q.isLt; simp only [M, FinATMData.ofATM_numQ] at this; omega
                  have ⟨hpEq, haMod⟩ :=
                    encodeCellPhase_eq_stCtrl_true_imp m _ hp hqlt hq
                  rw [cfgToPlayCell_addr] at haMod
                  rw [Nat.mod_eq_of_lt ha] at haMod
                  exact hbrStep ⟨hpEq, haMod⟩
                · exact encodeCellPhase_ne_end m _ hp hend
                · have hltEnd := encodeCellPhase_lt_stEnd m
                    (cfgToPlayCell eState c₁ c₂ (cfgAt t) (brOf t) a) hp
                  simp only [M, FinATMData.ofATM_numQ] at htarg
                  rw [htarg] at hltEnd
                  simp only [stTarget_eq, stEnd_eq, b2n_eq, m] at hltEnd; omega
              have hlt2 := (G.owner (π u)).isLt
              apply Fin.ext
              have : (G.owner (π u)).val ≠ 1 := fun hv => hne1 (Fin.ext hv)
              omega
            have hstep := hσ0_comp.step u (G.prefixOf_mem_HistOf hπ_play hown0)
            dsimp only [rosnerSysStrategy] at hstep
            rw [G.histLast_prefixOf hπ_play u, Arena.length_prefixOf, Nat.add_sub_cancel,
              hdivB, hmodA, hcoins] at hstep
            have hval : (π (u + 1)).val =
                sysNextStateVal atm eState m (rosnerShift c₁ c₂ w.length)
                  (encodeCellPhase m (cfgToPlayCell eState c₁ c₂ (cfgAt t) (brOf t) a) p)
                  (cfgAt t) (brAt c₁ c₂ w.length (Arena.prefixOf π u) t) a := by
              rw [← hstep]; dsimp only [sysNextState]; rw [hcur]
            have hsysEq :
                sysNextStateVal atm eState m (rosnerShift c₁ c₂ w.length)
                  (encodeCellPhase m (cfgToPlayCell eState c₁ c₂ (cfgAt t) (brOf t) a) p)
                  (cfgAt t) (brAt c₁ c₂ w.length (Arena.prefixOf π u) t) a =
                sysNextStateVal atm eState m (rosnerShift c₁ c₂ w.length)
                  (encodeCellPhase m (cfgToPlayCell eState c₁ c₂ (cfgAt t) (brOf t) a) p)
                  (cfgAt t) (brOf t) a := by
              by_cases ha0 : a = 0
              · by_cases hpm2 : m + 2 ≤ p
                · rw [brAt_prefixOf c₁ c₂ w.length π (by dsimp only [u, B, m]; omega)]
                · have hpm : p ≤ m := by
                    have hne := hp_ne.resolve_right (not_not.mpr ha0); omega
                  have hltC := encodeCellPhase_lt_offCtrl m
                    (cfgToPlayCell eState c₁ c₂ (cfgAt t) (brOf t) a) hpm
                  unfold sysNextStateVal
                  by_cases hz : encodeCellPhase m
                      (cfgToPlayCell eState c₁ c₂ (cfgAt t) (brOf t) a) p = 0
                  · rw [ite_eq_left hz, ite_eq_left hz]
                  · rw [ite_eq_right hz, ite_eq_left hltC, ite_eq_right hz, ite_eq_left hltC]
              · have hle : t * B + (m + 2) ≤ u := by
                  have h1 : m + 2 < L := by simp only [L, rosnerPeriod_eq]; omega
                  have h2 : L ≤ a * L := Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero ha0)
                  dsimp [u]; omega
                rw [brAt_prefixOf c₁ c₂ w.length π hle]
            rw [show t * B + a * L + (p + 1) = u + 1 by dsimp [u]; omega, hval, hsysEq,
              sysNextStateVal_on_cell atm eState c₁ c₂ (cfgAt t) (brOf t) hm4 ha hp hp_ne]
            by_cases hp1 : p + 1 < L
            · rw [dite_eq_left hp1, ite_eq_left hp1]
            · rw [dite_eq_right hp1, ite_eq_right hp1]
      refine ⟨fun p hp => by simpa [hp] using hphase p (by omega), ?_⟩
      have hLend := hphase L le_rfl
      rw [dite_eq_right (lt_irrefl L),
        show t * B + a * L + L = t * B + (a + 1) * L by ring] at hLend
      exact hLend
    -- Induct on `a < 2 ^ m` to get `π (t * B + a * L) = stStart` for every `a < 2 ^ m`
    have haStartAll : ∀ a < 2 ^ m, (π (t * B + a * L)).val = stStart := by
      intro a ha
      induction a with
      | zero => simpa using htStart
      | succ a ih =>
        have haLt : a < 2 ^ m := by omega
        have hstep := (hcellA a haLt (ih haLt)).2
        have hneMax : ¬ (a = 2 ^ m - 1 ∧ (cfgAt t).state = none ∧ (cfgAt t).output = [true]) := by
          intro h; omega
        rw [ite_eq_right hneMax] at hstep
        exact hstep
    have hcellsAll : ∀ a < 2 ^ m, ∀ p < L,
        (π (t * B + a * L + p)).val =
          encodeCellPhase m (cfgToPlayCell eState c₁ c₂ (cfgAt t) (brOf t) a) p :=
      fun a ha => (hcellA a ha (haStartAll a ha)).1
    have hlastStep := (hcellA (2 ^ m - 1) (Nat.sub_lt h2mPos Nat.one_pos)
      (haStartAll (2 ^ m - 1) (Nat.sub_lt h2mPos Nat.one_pos))).2
    rw [show t * B + (2 ^ m - 1 + 1) * L = (t + 1) * B by
      rw [Nat.sub_add_cancel h2mPos]; dsimp only [B, rosnerBlockTicks]; ring] at hlastStep
    refine ⟨hcellsAll, ?_⟩
    by_cases hhaltAcc : (cfgAt t).state = none ∧ (cfgAt t).output = [true]
    · rw [ite_eq_left hhaltAcc]
      rwa [ite_eq_left ⟨rfl, hhaltAcc⟩] at hlastStep
    · rw [ite_eq_right hhaltAcc]
      rw [ite_eq_right (fun h => hhaltAcc h.2)] at hlastStep
      refine ⟨hlastStep, ?_⟩
      -- Show `cfgAt (t + 1) = atm.next (brOf t) (cfgAt t)` has strictly smaller acceptance rank!
      have hspec := Nat.find_spec hAt
      cases hs : (cfgAt t).state with
      | none =>
        exfalso
        exact hhaltAcc ⟨hs, (atm.acceptsWithin_of_halted hs).mp hspec⟩
      | some st =>
        have hne0 : Nat.find hAt ≠ 0 := by
          intro h0; rw [h0] at hspec; exact atm.not_acceptsWithin_zero hs hspec
        have hsucc : Nat.find hAt - 1 + 1 = Nat.find hAt := by omega
        cases hu : atm.universal st with
        | true =>
          refine ⟨Nat.find hAt - 1, by omega, ?_⟩
          rw [hcfg_succ]
          exact ((atm.acceptsWithin_succ_of_universal hs hu).mp (hsucc.symm ▸ hspec)) (brOf t)
        | false =>
          -- System controls `(t, 0, m + 1)`, so `brOf t = existBranch atm (cfgAt t)`!
          have huTick := hcellsAll 0 h2mPos (m + 1) (by simp only [L, rosnerPeriod_eq]; omega)
          set u0 := t * B + 0 * L + (m + 1)
          have hctrl : (π u0).val = stCtrl m numQ true ((eState st).val + 1) := by
            rw [huTick, encodeCellPhase_eq, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left rfl]
            simp only [cfgToPlayCell_addr, cfgToPlayCell_q, stateToFin_some, hs,
              Nat.zero_mod, decide_true]
          have hown0 : G.owner (π u0) = 0 := by
            have hne1 : G.owner (π u0) ≠ 1 := by
              intro h1
              have ho1 := (rosnerArena_owner_eq_one_iff M c₁ c₂ w (π u0)).mp h1
              rw [hctrl] at ho1
              rcases ho1 with ⟨q, hq, hqu⟩ | hend | ⟨r, hr, b, htarg⟩
              · have hqeq : q = eState st := by
                  apply Fin.ext
                  simp [M, FinATMData.ofATM_numQ, stCtrl_eq, b2n_eq, m] at hq
                  omega
                rw [hqeq] at hqu
                simp [M, FinATMData.ofATM_isUniv, hu] at hqu
              · simp only [M, FinATMData.ofATM_numQ, stCtrl_eq, stEnd_eq, offEnd_eq,
                  offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq,
                  offOut_eq, offBranch_eq, b2n_true, m] at hend
                omega
              · cases b <;> simp [M, FinATMData.ofATM_numQ, stCtrl_eq, stTarget_eq, offEnd_eq,
                  offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
                  offInCell_eq, offOut_eq, offBranch_eq, b2n_eq, m] at htarg <;> omega
            have hlt2 := (G.owner (π u0)).isLt
            apply Fin.ext
            have : (G.owner (π u0)).val ≠ 1 := fun hv => hne1 (Fin.ext hv)
            omega
          have hstep := hσ0_comp.step u0 (G.prefixOf_mem_HistOf hπ_play hown0)
          dsimp only [rosnerSysStrategy] at hstep
          rw [G.histLast_prefixOf hπ_play u0, Arena.length_prefixOf, Nat.add_sub_cancel] at hstep
          have hdivB : u0 / B = t := by
            have h1 : m + 1 < B := by simp only [B, rosnerBlockTicks, rosnerPeriod_eq]; nlinarith
            rw [show u0 = B * t + (m + 1) by dsimp [u0]; ring, Nat.mul_add_div hBpos,
              Nat.div_eq_of_lt h1, Nat.add_zero]
          have hcoins : coinsBefore c₁ c₂ w.length (Arena.prefixOf π u0) t =
              playCoins c₁ c₂ w.length π t :=
            coinsBefore_prefixOf c₁ c₂ w.length π (by dsimp only [u0, B]; omega)
          rw [hdivB, hcoins] at hstep
          have hsys : (π (u0 + 1)).val = stBranch m numQ (existBranch atm (cfgAt t)) := by
            rw [← hstep]; dsimp only [sysNextState]; rw [hctrl]; unfold sysNextStateVal
            have h0' : stCtrl m numQ true ((eState st).val + 1) ≠ 0 := by
              simp only [stCtrl_eq, offCtrl_eq]; omega
            have h1' : ¬ stCtrl m numQ true ((eState st).val + 1) < offCtrl m := by
              simp only [stCtrl_eq]; omega
            have h2' : stCtrl m numQ true ((eState st).val + 1) < offBranch m numQ := by
              simp only [stCtrl_eq, offBranch_eq, b2n_true]; omega
            have h3' : numQ + 1 ≤ stCtrl m numQ true ((eState st).val + 1) - offCtrl m := by
              simp only [stCtrl_eq, b2n_true]; omega
            rw [ite_eq_right h0', ite_eq_right h1', ite_eq_left h2']
            dsimp only
            rw [decide_eq_true h3', ite_eq_left rfl]
          have hbr_eq : brOf t = existBranch atm (cfgAt t) := by
            dsimp only [brOf, playBr]
            have hu1 : t * rosnerBlockTicks k c₁ c₂ w.length +
                (rosnerAddrBits c₁ c₂ w.length + 2) = u0 + 1 := by
              dsimp only [u0, B, m]; omega
            rw [hu1, hsys]
            cases existBranch atm (cfgAt t) <;>
              simp [stBranch_eq, b2n_eq, M, FinATMData.ofATM_numQ, m]
          rw [hcfg_succ, hbr_eq]
          exact acceptsWithin_existBranch atm (Nat.find_spec hAt) hs hu
  -- Strong induction: find `T` where `(cfgAt T).state = none ∧ (cfgAt T).output = [true]`
  -- and every earlier configuration `t ≤ T` starts at `stStart` with decreasing rank!
  have hreach : ∀ r : ℕ, ∀ t : ℕ, (π (t * B)).val = stStart →
      (hAt : ∃ n, atm.AcceptsWithin n (cfgAt t)) → Nat.find hAt ≤ r →
      ∃ T ≥ t,
        (∀ τ, t ≤ τ → τ ≤ T →
          ∀ a < 2 ^ m, ∀ p < L,
            (π (τ * B + a * L + p)).val =
              encodeCellPhase m (cfgToPlayCell eState c₁ c₂ (cfgAt τ) (brOf τ) a) p) ∧
        (cfgAt T).state = none ∧ (cfgAt T).output = [true] ∧
        (π ((T + 1) * B)).val = stEnd k m numQ := by
    intro r
    induction r with
    | zero =>
      intro t htStart hAt hle0
      have h0 : Nat.find hAt = 0 := by omega
      have hspec := Nat.find_spec hAt
      rw [h0] at hspec
      have hspec' : (cfgAt t).state = none ∧ (cfgAt t).output = [true] := by
        simpa [MultiTapeATM.AcceptsWithin] using hspec
      have hb := hblock t htStart hAt
      rw [ite_eq_left hspec'] at hb
      refine ⟨t, le_rfl, fun τ h1 h2 => by
          have : τ = t := by omega
          subst this; exact hb.1,
        hspec'.1, hspec'.2, hb.2⟩
    | succ r ih =>
      intro t htStart hAt hler
      have hb := hblock t htStart hAt
      by_cases hdone : (cfgAt t).state = none ∧ (cfgAt t).output = [true]
      · rw [ite_eq_left hdone] at hb
        refine ⟨t, le_rfl, fun τ h1 h2 => by
            have : τ = t := by omega
            subst this; exact hb.1,
          hdone.1, hdone.2, hb.2⟩
      · rw [ite_eq_right hdone] at hb
        obtain ⟨hcells_t, hnextStart, n', hn'Lt, hn'Acc⟩ := hb
        have hAt1 : ∃ n, atm.AcceptsWithin n (cfgAt (t + 1)) := ⟨n', hn'Acc⟩
        have hfind1 : Nat.find hAt1 ≤ r := by
          have : Nat.find hAt1 ≤ n' := Nat.find_min' hAt1 hn'Acc
          omega
        obtain ⟨T, hTge, hTcells, hTst, hTout, hTend⟩ := ih (t + 1) hnextStart hAt1 hfind1
        refine ⟨T, by omega, fun τ h1 h2 => ?_, hTst, hTout, hTend⟩
        by_cases hτt : τ = t
        · subst hτt; exact hcells_t
        · exact hTcells τ (by omega) h2
  have h0Start : (π (0 * B)).val = stStart := by
    rw [Nat.zero_mul, G.mem_Plays_init hπ_play, rosnerArena_init_val]
  obtain ⟨T, _, hTcells, hTst, hTout, hTend⟩ :=
    hreach (Nat.find hacc) 0 h0Start hacc le_rfl
  obtain ⟨aStar, haStar, hsuf⟩ := rosner_play_end_suffix M c₁ c₂ w hπ_play hTend
  -- Assemble the explicit `RosnerDecomp` for `π`!
  let D : RosnerDecomp M c₁ c₂ w π :=
    { numCells := (T + 1) * 2 ^ m
      cells := fun i =>
        cfgToPlayCell eState c₁ c₂ (cfgAt (i / 2 ^ m)) (brOf (i / 2 ^ m)) (i % 2 ^ m)
      aStar := aStar
      numCells_pos := Nat.mul_pos (Nat.succ_pos T) h2mPos
      addr_lt := fun i _ => Nat.mod_lt i h2mPos
      aStar_lt := haStar
      cell_eq := fun i hi p hp => by
        have hτ : i / 2 ^ m ≤ T := by
          have : i / 2 ^ m < T + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          omega
        have ha : i % 2 ^ m < 2 ^ m := Nat.mod_lt i h2mPos
        have heq : i * L + p = (i / 2 ^ m) * B + (i % 2 ^ m) * L + p := by
          have hdm := Nat.div_add_mod i (2 ^ m)
          dsimp only [B, rosnerBlockTicks]
          nlinarith
        rw [heq]
        exact hTcells (i / 2 ^ m) (Nat.zero_le _) hτ (i % 2 ^ m) ha p hp
      end_eq := fun d => by
        rw [show (T + 1) * 2 ^ m * L + d = (T + 1) * B + d by
          dsimp only [B, rosnerBlockTicks]; ring]
        exact hsuf d }
  -- Verify all 9 conjuncts of `rosnerLTL` via `HardnessEval` & `HardnessEvalTarget`!
  have hmod : ∀ i < D.numCells, (D.cells i).addr = i % 2 ^ m := fun _ _ => rfl
  have hwinAll : ∀ τ, CfgInWindow (rosnerSpace c₁ c₂ w.length) (cfgAt τ) := fun τ =>
    stepCoins_space_window atm hspace (playCoins c₁ c₂ w.length π τ)
  rw [LTLFormula.mem_objective_iff, rosnerLTL_eq]
  simp only [eval_ltlAnd]
  refine ⟨D.eval_ltlEndReached, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 2. `ltlEndLegal`
    rw [D.eval_ltlEndLegal_iff]
    have hlastEq : (T + 1) * 2 ^ m - 1 = 2 ^ m * T + (2 ^ m - 1) := by
      rw [Nat.succ_mul, Nat.mul_comm T (2 ^ m)]; omega
    have hdivLast : ((T + 1) * 2 ^ m - 1) / 2 ^ m = T := by
      rw [hlastEq, Nat.mul_add_div h2mPos, Nat.div_eq_of_lt (Nat.sub_lt h2mPos Nat.one_pos),
        Nat.add_zero]
    have hmodLast : ((T + 1) * 2 ^ m - 1) % 2 ^ m = 2 ^ m - 1 := by
      rw [hlastEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt h2mPos Nat.one_pos)]
    change (D.cells ((T + 1) * 2 ^ m - 1)).q = 0 ∧
      (D.cells ((T + 1) * 2 ^ m - 1)).out = 1 ∧
      (D.cells ((T + 1) * 2 ^ m - 1)).addr = 2 ^ m - 1
    dsimp only [D]
    rw [hdivLast, hmodLast]
    refine ⟨(cfgToPlayCell_q ..).trans (by rw [hTst]; exact stateToFin_none eState),
      (cfgToPlayCell_out ..).trans (by rw [hTout, outTrack_true]),
      cfgToPlayCell_addr ..⟩
  · -- 3. `ltlAddr`
    exact D.eval_ltlAddr_iff.mpr hmod
  · -- 4. `ltlCtrlSame`
    rw [D.eval_ltlCtrlSame_iff hmod]
    intro i _ hnz
    have hdivSame : (i + 1) / 2 ^ m = i / 2 ^ m := (div_succ_of_mod_ne_zero h2mPos hnz).1
    dsimp only [D]
    rw [hdivSame]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · -- 5. `ltlHeadReadMatch`
    rw [D.eval_ltlHeadReadMatch_iff]
    intro i _
    exact cfgToPlayCell_headRead eState c₁ c₂ _ _ _
  · -- 6. `ltlCtrlStep`
    rw [D.eval_ltlCtrlStep_iff hmod]
    intro i _ hz
    have hdivStep : (i + 1) / 2 ^ m = i / 2 ^ m + 1 := div_succ_of_mod_eq_zero h2mPos hz
    dsimp only [D]
    rw [hdivStep, hcfg_succ]
    exact (ctxNextQOut_of_cfg atm eState c₁ c₂ (cfgAt (i / 2 ^ m)) (brOf (i / 2 ^ m))
      (i % 2 ^ m)).symm
  · -- 7. `ltlInit`
    have hge : 2 ^ m ≤ D.numCells := by
      dsimp only [D]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos T)
    rw [D.eval_ltlInit_iff hmod hge]
    intro a ha
    rw [D.eval_initCellCond_iff (lt_of_lt_of_le ha hge)]
    dsimp only [D]
    rw [Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha]
    exact cfgToPlayCell_init atm eState c₁ c₂ w (brOf 0) a
  · -- 8a. `ltlTargetStep0`
    rw [D.eval_ltlTargetStep0_iff hmod]
    intro i _ hmod0 _
    have hmod0' : i % 2 ^ m = 0 := hmod0
    have hdiv1 : (i + 1) / 2 ^ m = i / 2 ^ m := by
      have h1 := Nat.div_add_mod i (2 ^ m)
      rw [hmod0', Nat.add_zero] at h1
      rw [show i + 1 = 2 ^ m * (i / 2 ^ m) + 1 by omega, Nat.mul_add_div h2mPos,
        Nat.div_eq_of_lt (show 1 < 2 ^ m by
          calc 1 < 2 ^ 4 := by decide
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm4), Nat.add_zero]
    have hmod1 : (i + 1) % 2 ^ m = 1 := by
      have h1 := Nat.div_add_mod i (2 ^ m)
      rw [hmod0', Nat.add_zero] at h1
      rw [show i + 1 = 2 ^ m * (i / 2 ^ m) + 1 by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (show 1 < 2 ^ m by
          calc 1 < 2 ^ 4 := by decide
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm4)]
    have hdivNext : (i + 2 ^ m) / 2 ^ m = i / 2 ^ m + 1 := by
      rw [Nat.add_div_right i h2mPos]
    have hmodNext : (i + 2 ^ m) % 2 ^ m = 0 := by rw [Nat.add_mod_right, hmod0']
    dsimp only [D]
    rw [hmod0', hdiv1, hmod1, hdivNext, hmodNext, hcfg_succ]
    exact cfgToPlayCell_step0 atm eState c₁ c₂ _ _ (hwinAll _)
      (by rw [← hcfg_succ]; exact hwinAll _)
  · -- 8b. `ltlTargetStepPos`
    rw [D.eval_ltlTargetStepPos_iff hmod]
    intro i _ hnz _
    have hstepDiv := div_succ_of_mod_ne_zero h2mPos hnz
    set τ := i / 2 ^ m
    set a := (i + 1) % 2 ^ m
    have ha0 : 0 < a := Nat.pos_of_ne_zero hnz
    have haLt : a < 2 ^ m := Nat.mod_lt (i + 1) h2mPos
    have hdiv1 : (i + 1) / 2 ^ m = τ := hstepDiv.1
    have hmod0 : i % 2 ^ m = a - 1 := by have := hstepDiv.2; omega
    have hdivNext : (i + 1 + 2 ^ m) / 2 ^ m = τ + 1 := by
      rw [Nat.add_div_right (i + 1) h2mPos, hdiv1]
    have hmodNext : (i + 1 + 2 ^ m) % 2 ^ m = a := by rw [Nat.add_mod_right]
    dsimp only [D]
    rw [hmod0, hdiv1, hdivNext, hmodNext, hcfg_succ]
    refine cfgToPlayCell_stepPos atm eState c₁ c₂ _ _ ha0 haLt (hwinAll τ)
      (by rw [← hcfg_succ]; exact hwinAll (τ + 1)) _ ?_
    intro haMax
    have haMax' : a < 2 ^ m - 1 := haMax
    have h2 : i + 2 = 2 ^ m * τ + (a + 1) := by
      have h1 := Nat.div_add_mod (i + 1) (2 ^ m)
      rw [hdiv1] at h1; omega
    have hdiv2 : (i + 2) / 2 ^ m = τ := by
      rw [h2, Nat.mul_add_div h2mPos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod2 : (i + 2) % 2 ^ m = a + 1 := by
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv2, hmod2]
    rfl

end Papers.arxiv_2207_09707
