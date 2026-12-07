module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhuti Das, "Universal Rendezvous of
   Anonymous Agents with Footprints", arXiv:2608.08981, https://arxiv.org/abs/2608.08981.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08981.StringTransform

import Mathlib.Data.List.Infix

/-!
# `AlgorithmFootprint`, Period Schedule, Single-Bit Semantics, and Remark 2.1

Formalization of `AlgorithmFootprint` (Algorithm 1, `main.tex:187-243`) as a genuine local
state-machine `Algorithm.ofMachine`, its period schedule `3 i³`, Remark 2.1 (`main.tex:257-259`),
decoupled single-agent single-bit execution invariants, and the active-vs-passive meeting lemma.

## Main definitions

- `periodLen`, `startRound`: round length `3 i³` and start round of 1-based bit index `i`.
- `BitPhase`, `LevelStage`, `FootprintState`, `algorithmFootprint`: local state-machine
  implementation of `AlgorithmFootprint`, parameterized by any path encoding
  `enc : PortPath → List Bool`.
- `singleRun`: single-agent execution driven by an ambient marked-set sequence `markedAt`.

## Main results

- `remark_period_bounds`: Remark 2.1 (`main.tex:257-259`).
- `runState_eq_singleRun_A`, `runState_eq_singleRun_B`: exact coupling with two-agent execution.
- `run_single_bit_passive`, `run_single_bit_active`: exact round-by-round single-bit invariants.
- `rendezvous_of_active_passive_bit`: meeting criterion for an active-vs-passive bit.
-/

public section

namespace Papers.arxiv_2608_08981

/-! ### Period schedule and Remark 2.1 (`main.tex:211-218, 257-259`) -/

/-- Duration in rounds reserved for processing the `i`-th bit (1-based, `i ≥ 1`): `3 i³`. -/
def periodLen (i : ℕ) : ℕ :=
  3 * i ^ 3

/-- Starting round of the `i`-th bit (1-based): `startRound 1 = 0`,
`startRound (i + 1) = startRound i + 3 i³`. -/
def startRound : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | i + 2 => startRound (i + 1) + periodLen (i + 1)

/-- `startRound 1 = 0`. -/
@[simp]
theorem startRound_one : startRound 1 = 0 := by
  simp [startRound]

/-- Recurrence `startRound (i + 1) = startRound i + 3 i³` for `i ≥ 1`. -/
theorem startRound_succ {i : ℕ} (hi : 1 ≤ i) :
    startRound (i + 1) = startRound i + periodLen i := by
  cases i with
  | zero => omega
  | succ m => rw [startRound]

/-- `periodLen i ≥ 3` whenever `1 ≤ i`. -/
theorem three_le_periodLen {i : ℕ} (hi : 1 ≤ i) : 3 ≤ periodLen i := by
  unfold periodLen
  have : 1 ≤ i ^ 3 := Nat.one_le_pow 3 i hi
  omega

/-- **Remark 2.1** (`main.tex:257-259`): if `i` is a 1-based bit index in block `k` (`k ≤ i`),
then for all `1 ≤ j ≤ k`, `2 j ≤ 2 k ≤ 2 i ≤ 3 i²` and `k · 3 i² ≤ 3 i³`. -/
theorem remark_period_bounds {i k : ℕ} (hk : 1 ≤ k) (hki : k ≤ i) :
    (∀ j, 1 ≤ j → j ≤ k → 2 * j ≤ 2 * k ∧ 2 * k ≤ 2 * i ∧ 2 * i ≤ 3 * i ^ 2) ∧
    k * (3 * i ^ 2) ≤ 3 * i ^ 3 := by
  have hi2 : i ≤ i ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left i (by omega)
  refine ⟨?_, ?_⟩
  · intro j _ hjk
    exact ⟨by omega, by omega, by omega⟩
  · have hmul : k * (3 * i ^ 2) ≤ i * (3 * i ^ 2) := Nat.mul_le_mul_right (3 * i ^ 2) hki
    have heq : i * (3 * i ^ 2) = 3 * i ^ 3 := by
      calc i * (3 * i ^ 2)
          = 3 * (i * i ^ 2) := by rw [← Nat.mul_assoc, Nat.mul_comm i 3, Nat.mul_assoc]
        _ = 3 * (i ^ 2 * i) := by rw [Nat.mul_comm i (i ^ 2)]
        _ = 3 * i ^ 3 := by rw [show i ^ 3 = i ^ 2 * i from pow_succ i 2]
    omega

/-- Inside an active bit `i` (`1 ≤ k ≤ i`), the wait duration `3 i² - 2 q` at the `q`-th node
(`1 ≤ q ≤ k`) is at least `1`. -/
theorem one_le_nodeWait {i k q : ℕ} (hki : k ≤ i) (hq1 : 1 ≤ q) (hqk : q ≤ k) :
    1 ≤ 3 * i ^ 2 - 2 * q := by
  have hi : 1 ≤ i := by omega
  have hi2 : i ≤ i ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left i hi
  omega

/-! ### Local state machine for `AlgorithmFootprint` (Algorithm 1, `main.tex:187-243`) -/

/-- Guarded port move: returns `.move p` if `p < deg`, else `.stay`. -/
def safeMove (deg p : ℕ) : Action :=
  if p < deg then .move p else .stay

/-- `safeMove` always satisfies degree validity. -/
theorem safeMove_valid (deg p p' : ℕ) (h : safeMove deg p = .move p') : p' < deg := by
  unfold safeMove at h
  split_ifs at h with hp
  · injection h with heq
    rwa [← heq]

/-- Inner round-by-round phase within the processing of a single bit `lᵢ`. -/
inductive BitPhase where
  /-- Passive wait at base for `rem` additional rounds (after the current `.stay`). -/
  | waitBase (rem : ℕ)
  /-- Active bit `1`, excursion `q`, walking forward: `lastOut` is the port just traversed,
  `fwdRem` are remaining forward ports, `revPairs` are previously recorded `(out, in)` pairs. -/
  | walkFwd (q : ℕ) (lastOut : ℕ) (fwdRem : List ℕ) (revPairs : List (ℕ × ℕ))
  /-- Active bit `1`, excursion `q`, waiting at `q`-th node for `rem` additional rounds,
  holding return ports `backPorts`. -/
  | waitNode (q : ℕ) (rem : ℕ) (backPorts : List ℕ)
  /-- Active bit `1`, excursion `q`, walking back to base along remaining `backPorts`. -/
  | walkBack (q : ℕ) (backPorts : List ℕ)
  deriving DecidableEq

/-- Outer tape stage within level `k ≥ 1`. -/
inductive LevelStage where
  /-- Segment `j = 0` (`1`-based `j = 1`) of `Bₖ`: copy `p`, bit offset `bitPos` within `c₁ᵏ`. -/
  | explore (p : ℕ) (bitPos : ℕ) (c1 : List Bool)
      (accPaths : List PortPath) (accV : List Bool) (accNextOut : List (List ℕ))
  /-- Segment `j` (`1 ≤ j < nₖ`) of `Bₖ`: copy `p`, bit offset `bitPos` within `cⱼᵏ`. -/
  | segB (j : ℕ) (p : ℕ) (bitPos : ℕ) (cList : List (List Bool))
      (fk : List Bool) (Wk : List Bool) (nextOut : List (List ℕ))
  /-- Segment `Fₖ`: copy `p`, bit offset `bitPos` within `fₖ = T₂(Wₖ)`. -/
  | segF (p : ℕ) (bitPos : ℕ) (fk : List Bool) (Wk : List Bool) (nextOut : List (List ℕ))
  /-- Degenerate halt state (unreachable on graphs with all degrees `≥ 1`). -/
  | halted
  deriving DecidableEq

/-- Complete local state of an agent executing `AlgorithmFootprint`. -/
structure FootprintState where
  /-- Current level `k ≥ 1`. -/
  level : ℕ
  /-- Current 1-based bit index `i ≥ 1`. -/
  bitIdx : ℕ
  /-- Cumulative footprint bits `W_{k-1} = V₁ ⋯ V_{k-1}` from previous levels. -/
  prevW : List Bool
  /-- Lexicographically ordered outgoing-port sequences of length `k` from the agent's base. -/
  outPaths : List (List ℕ)
  /-- Current outer tape stage within `level`. -/
  stage : LevelStage
  /-- Current outgoing-port sequence `πₚᵏ` associated to the active bit `bitIdx`. -/
  currOutP : List ℕ
  /-- Whether the current bit is the first `1` of an exploration copy (records `πₚᵏ`, `d`, `sₚ`). -/
  recording : Bool
  /-- Result recorded when reaching the `k`-th node during an exploration bit:
  `(πₚᵏ, endpointDegree, footprintBit)`. -/
  recorded : Option (PortPath × ℕ × Bool)
  /-- Inner round-by-round phase within the current bit period `3 i³`. -/
  phase : BitPhase
  deriving DecidableEq

/-- Extract `(bit, outPath, isRecordingBit)` for the current `(outPaths, stage)`. -/
def stageBitInfo (outPaths : List (List ℕ)) (stage : LevelStage) :
    Bool × List ℕ × Bool :=
  match stage with
  | .explore p bitPos c1 _ _ _ =>
      let outP := outPaths.getD p []
      if bitPos = 0 then (false, outP, false)
      else if bitPos = 1 then (true, outP, true)
      else (c1.getD bitPos false, outP, false)
  | .segB j p bitPos cList _ _ _ =>
      let cj := cList.getD j []
      (cj.getD bitPos false, outPaths.getD p [], false)
  | .segF p bitPos fk _ _ =>
      (fk.getD bitPos false, outPaths.getD p [], false)
  | .halted => (false, [], false)

/-- Advance the outer tape state after finishing the current bit (and absorbing any `recorded`
exploration data). -/
def advanceOuter (enc : PortPath → List Bool) (st : FootprintState) : FootprintState :=
  let n := st.outPaths.length
  let nextI := st.bitIdx + 1
  match st.stage with
  | .halted => { st with bitIdx := nextI, recorded := none }
  | .explore p bitPos c1 accPaths accV accNextOut =>
      if bitPos = 0 then
        { st with
          bitIdx := nextI
          stage := .explore p 1 c1 accPaths accV accNextOut
          recorded := none }
      else if bitPos = 1 then
        let (π, degEnd, sBit) := st.recorded.getD ([], 0, false)
        let c1' := if p = 0 then T3 (enc π) else c1
        let outP := st.outPaths.getD p []
        let extOut := (List.range degEnd).map (fun r ↦ outP ++ [r])
        let accPaths' := accPaths ++ [π]
        let accV' := accV ++ [sBit]
        let accNextOut' := accNextOut ++ extOut
        { st with
          bitIdx := nextI
          stage := .explore p 2 c1' accPaths' accV' accNextOut'
          recorded := none }
      else
        if bitPos + 1 < c1.length then
          { st with
            bitIdx := nextI
            stage := .explore p (bitPos + 1) c1 accPaths accV accNextOut
            recorded := none }
        else if p + 1 < n then
          { st with
            bitIdx := nextI
            stage := .explore (p + 1) 0 c1 accPaths accV accNextOut
            recorded := none }
        else
          let cList := accPaths.map (fun π ↦ T3 (enc π))
          let Wk := st.prevW ++ accV
          let fk := T2 Wk
          let nextStage :=
            if 1 < n then LevelStage.segB 1 0 0 cList fk Wk accNextOut
            else LevelStage.segF 0 0 fk Wk accNextOut
          { st with
            bitIdx := nextI
            stage := nextStage
            recorded := none }
  | .segB j p bitPos cList fk Wk nextOut =>
      let cj := cList.getD j []
      if bitPos + 1 < cj.length then
        { st with
          bitIdx := nextI
          stage := .segB j p (bitPos + 1) cList fk Wk nextOut
          recorded := none }
      else if p + 1 < n then
        { st with
          bitIdx := nextI
          stage := .segB j (p + 1) 0 cList fk Wk nextOut
          recorded := none }
      else if j + 1 < n then
        { st with
          bitIdx := nextI
          stage := .segB (j + 1) 0 0 cList fk Wk nextOut
          recorded := none }
      else
        { st with
          bitIdx := nextI
          stage := .segF 0 0 fk Wk nextOut
          recorded := none }
  | .segF p bitPos fk Wk nextOut =>
      if bitPos + 1 < fk.length then
        { st with
          bitIdx := nextI
          stage := .segF p (bitPos + 1) fk Wk nextOut
          recorded := none }
      else if p + 1 < n then
        { st with
          bitIdx := nextI
          stage := .segF (p + 1) 0 fk Wk nextOut
          recorded := none }
      else if nextOut.isEmpty then
        { st with
          bitIdx := nextI
          stage := .halted
          recorded := none }
      else
        { st with
          level := st.level + 1
          bitIdx := nextI
          prevW := Wk
          outPaths := nextOut
          stage := .explore 0 0 [] [] [] []
          recorded := none }

/-- Begin executing the bit specified by `st.stage` from the agent's base (having just received
`obs` at the base). Returns `(nextState, action)`. -/
def startCurrentBit (st : FootprintState) (obs : Obs) : FootprintState × Action :=
  let info := stageBitInfo st.outPaths st.stage
  let st' := { st with currOutP := info.2.1, recording := info.2.2, recorded := none }
  if !info.1 then
    ({ st' with phase := .waitBase (periodLen st'.bitIdx - 1) }, .stay)
  else
    match info.2.1 with
    | [] => ({ st' with phase := .waitBase (periodLen st'.bitIdx - 1) }, .stay)
    | p₀ :: _ =>
        ({ st' with phase := .walkFwd 1 p₀ [] [] }, safeMove obs.degree p₀)

/-- `startCurrentBit` depends on `obs` only through `obs.degree`. -/
theorem startCurrentBit_eq_of_degree_eq (st : FootprintState) {o₁ o₂ : Obs}
    (hd : o₁.degree = o₂.degree) : startCurrentBit st o₁ = startCurrentBit st o₂ := by
  unfold startCurrentBit
  simp [hd]

/-- `startCurrentBit` overwrites `currOutP`, `recording`, `recorded`, and `phase`. -/
theorem startCurrentBit_congr_transient (st : FootprintState) (p : List ℕ) (r : Bool)
    (rec : Option (PortPath × ℕ × Bool)) (ph : BitPhase) (obs : Obs) :
    startCurrentBit { st with currOutP := p, recording := r, recorded := rec, phase := ph } obs =
      startCurrentBit st obs := by
  unfold startCurrentBit
  rfl

/-- Initial transition of `AlgorithmFootprint` at round `0` upon observing `obs` at the base. -/
def footprintInit (obs : Obs) : FootprintState × Action :=
  if obs.degree = 0 then
    let st0 : FootprintState :=
      { level := 1, bitIdx := 1, prevW := [], outPaths := [],
        stage := .halted, currOutP := [], recording := false, recorded := none,
        phase := .waitBase 0 }
    (st0, .stay)
  else
    let out1 := (List.range obs.degree).map fun p ↦ [p]
    let st0 : FootprintState :=
      { level := 1, bitIdx := 1, prevW := [], outPaths := out1,
        stage := .explore 0 0 [] [] [] [], currOutP := [0], recording := false,
        recorded := none, phase := .waitBase (periodLen 1 - 1) }
    (st0, .stay)

/-- Single-round local transition of `AlgorithmFootprint`. -/
def footprintNext (enc : PortPath → List Bool) (st : FootprintState) (obs : Obs) :
    FootprintState × Action :=
  match st.phase with
  | .waitBase 0 =>
      match st.stage with
      | .halted => (st, .stay)
      | _ => startCurrentBit (advanceOuter enc st) obs
  | .waitBase (rem + 1) =>
      ({ st with phase := .waitBase rem }, .stay)
  | .walkFwd q lastOut fwdRem revPairs =>
      let qIn := obs.inPort.getD 0
      let revPairs' := (lastOut, qIn) :: revPairs
      match fwdRem with
      | pNext :: moreFwd =>
          ({ st with phase := .walkFwd q pNext moreFwd revPairs' }, safeMove obs.degree pNext)
      | [] =>
          let rec' :=
            if st.recording && q = st.level then
              some (revPairs'.reverse, obs.degree, obs.wasMarked)
            else
              st.recorded
          let waitRounds := 3 * st.bitIdx ^ 2 - 2 * q
          let backPorts := revPairs'.map Prod.snd
          if waitRounds = 0 then
            match backPorts with
            | [] => ({ st with recorded := rec', phase := .waitBase 0 }, .stay)
            | bHead :: bTail =>
                ({ st with recorded := rec', phase := .walkBack q bTail },
                  safeMove obs.degree bHead)
          else
            ({ st with recorded := rec', phase := .waitNode q (waitRounds - 1) backPorts }, .stay)
  | .waitNode q 0 backPorts =>
      match backPorts with
      | [] => ({ st with phase := .waitBase 0 }, .stay)
      | bHead :: bTail =>
          ({ st with phase := .walkBack q bTail }, safeMove obs.degree bHead)
  | .waitNode q (rem + 1) backPorts =>
      ({ st with phase := .waitNode q rem backPorts }, .stay)
  | .walkBack q (bHead :: bTail) =>
      ({ st with phase := .walkBack q bTail }, safeMove obs.degree bHead)
  | .walkBack q [] =>
      if q < st.level then
        match st.currOutP.take (q + 1) with
        | [] => ({ st with phase := .waitBase 0 }, .stay)
        | p₀ :: rest =>
            ({ st with phase := .walkFwd (q + 1) p₀ rest [] }, safeMove obs.degree p₀)
      else
        let remBase := periodLen st.bitIdx - st.level * (3 * st.bitIdx ^ 2)
        if remBase = 0 then
          startCurrentBit (advanceOuter enc st) obs
        else
          ({ st with phase := .waitBase (remBase - 1) }, .stay)

/-- Degree validity of `startCurrentBit`. -/
private theorem startCurrentBit_valid (st : FootprintState) (obs : Obs) (p : ℕ)
    (h : (startCurrentBit st obs).2 = .move p) : p < obs.degree := by
  unfold startCurrentBit at h
  dsimp only at h
  split_ifs at h with hbit
  · generalize hP : (stageBitInfo st.outPaths st.stage).2.1 = outP at h
    cases outP with
    | nil => cases h
    | cons p₀ rest => exact safeMove_valid obs.degree p₀ p h

/-- Degree validity of `footprintInit`. -/
private theorem footprintInit_valid (obs : Obs) (p : ℕ)
    (h : (footprintInit obs).2 = .move p) : p < obs.degree := by
  unfold footprintInit at h
  split_ifs at h

/-- Degree validity of `footprintNext`. -/
private theorem footprintNext_valid (enc : PortPath → List Bool) (st : FootprintState) (obs : Obs)
    (p : ℕ) (h : (footprintNext enc st obs).2 = .move p) : p < obs.degree := by
  unfold footprintNext at h
  cases hph : st.phase with
  | waitBase rem =>
      rw [hph] at h
      cases rem with
      | zero =>
          cases hst : st.stage <;> rw [hst] at h
          · exact startCurrentBit_valid _ obs p h
          · exact startCurrentBit_valid _ obs p h
          · exact startCurrentBit_valid _ obs p h
          · cases h
      | succ rem' => cases h
  | walkFwd q lastOut fwdRem revPairs =>
      rw [hph] at h
      cases fwdRem with
      | cons pNext moreFwd =>
          exact safeMove_valid obs.degree pNext p h
      | nil =>
          dsimp only at h
          by_cases hw : 3 * st.bitIdx ^ 2 - 2 * q = 0
          · simp only [hw, ↓reduceIte] at h
            exact safeMove_valid obs.degree _ p h
          · simp only [hw, ↓reduceIte] at h
            cases h
  | waitNode q rem backPorts =>
      rw [hph] at h
      cases rem with
      | zero =>
          cases backPorts with
          | nil => cases h
          | cons bHead bTail => exact safeMove_valid obs.degree bHead p h
      | succ rem' => cases h
  | walkBack q backPorts =>
      rw [hph] at h
      cases backPorts with
      | cons bHead bTail => exact safeMove_valid obs.degree bHead p h
      | nil =>
          dsimp only at h
          split_ifs at h with hql hrem
          · generalize htk : st.currOutP.take (q + 1) = tk at h
            cases tk with
            | nil => cases h
            | cons p₀ rest => exact safeMove_valid obs.degree p₀ p h
          · exact startCurrentBit_valid _ obs p h

/-- **`AlgorithmFootprint`** (Algorithm 1, `main.tex:221-243`): deterministic anonymous rendezvous
algorithm in the footprint model, parameterized by a path-to-bitstring encoding `enc`. -/
def algorithmFootprint (enc : PortPath → List Bool) : Algorithm :=
  Algorithm.ofMachine footprintInit (footprintNext enc)
    footprintInit_valid (footprintNext_valid enc)

/-! ### Single-agent decoupled trace and single-bit execution invariants -/

/-- Decoupled single-agent execution of `algorithmFootprint enc` starting at `base` against an
arbitrary sequence of marked vertex sets `markedAt : ℕ → Set V`. -/
noncomputable def singleRun {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) : ℕ → V × FootprintState × Action
  | 0 =>
      let sa := footprintInit ⟨G.deg base, none, false⟩
      (base, sa.1, sa.2)
  | t + 1 =>
      let (pos, st, act) := singleRun G enc markedAt base t
      let (pos', obs') := execMoveOne G (markedAt t) pos act
      let sa' := footprintNext enc st obs'
      (pos', sa'.1, sa'.2)

/-- `singleRun` at round `0`. -/
@[simp]
theorem singleRun_zero {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) :
    singleRun G enc markedAt base 0 =
      (base, (footprintInit ⟨G.deg base, none, false⟩).1,
        (footprintInit ⟨G.deg base, none, false⟩).2) := by
  simp [singleRun]

/-- `singleRun` at round `t + 1`. -/
theorem singleRun_succ {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (t : ℕ) :
    singleRun G enc markedAt base (t + 1) =
      let (pos, st, act) := singleRun G enc markedAt base t
      let (pos', obs') := execMoveOne G (markedAt t) pos act
      let sa' := footprintNext enc st obs'
      (pos', sa'.1, sa'.2) := by
  rw [singleRun]

/-- Exact coupling between agent `A` in `inst.runState (algorithmFootprint enc)` and `singleRun`
driven by the actual marked sequence `t ↦ (inst.runState (algorithmFootprint enc) t).marked`. -/
theorem runState_eq_singleRun_A {V : Type*} (inst : Instance V) (enc : PortPath → List Bool)
    (t : ℕ) :
    let sr := singleRun inst.graph enc
      (fun r ↦ (inst.runState (algorithmFootprint enc) r).marked) inst.baseA t
    (inst.runState (algorithmFootprint enc) t).posA = sr.1 ∧
    Algorithm.ofMachineState footprintInit (footprintNext enc)
      (inst.runState (algorithmFootprint enc) t).histA = some (sr.2.1, sr.2.2) := by
  induction t with
  | zero =>
      simp [singleRun, Instance.runState_zero, execInit_posA, execInit_histA,
        Algorithm.ofMachineState_singleton]
  | succ t ih =>
      rcases ih with ⟨hpos, hst⟩
      dsimp only at hpos hst ⊢
      have hact : (algorithmFootprint enc).step
          (inst.runState (algorithmFootprint enc) t).histA =
          (singleRun inst.graph enc
            (fun r ↦ (inst.runState (algorithmFootprint enc) r).marked) inst.baseA t).2.2 :=
        Algorithm.ofMachine_step_eq footprintInit (footprintNext enc)
          footprintInit_valid (footprintNext_valid enc) hst
      rw [singleRun_succ]
      simp only [Instance.runState_succ, execStep_posA, execStep_histA, hact, hpos]
      exact ⟨trivial, Algorithm.ofMachineState_append footprintInit (footprintNext enc) _ hst⟩

/-- Exact coupling between agent `B` in `inst.runState (algorithmFootprint enc)` and `singleRun`
driven by the actual marked sequence `t ↦ (inst.runState (algorithmFootprint enc) t).marked`. -/
theorem runState_eq_singleRun_B {V : Type*} (inst : Instance V) (enc : PortPath → List Bool)
    (t : ℕ) :
    let sr := singleRun inst.graph enc
      (fun r ↦ (inst.runState (algorithmFootprint enc) r).marked) inst.baseB t
    (inst.runState (algorithmFootprint enc) t).posB = sr.1 ∧
    Algorithm.ofMachineState footprintInit (footprintNext enc)
      (inst.runState (algorithmFootprint enc) t).histB = some (sr.2.1, sr.2.2) := by
  induction t with
  | zero =>
      simp [singleRun, Instance.runState_zero, execInit_posB, execInit_histB,
        Algorithm.ofMachineState_singleton]
  | succ t ih =>
      rcases ih with ⟨hpos, hst⟩
      dsimp only at hpos hst ⊢
      have hact : (algorithmFootprint enc).step
          (inst.runState (algorithmFootprint enc) t).histB =
          (singleRun inst.graph enc
            (fun r ↦ (inst.runState (algorithmFootprint enc) r).marked) inst.baseB t).2.2 :=
        Algorithm.ofMachine_step_eq footprintInit (footprintNext enc)
          footprintInit_valid (footprintNext_valid enc) hst
      rw [singleRun_succ]
      simp only [Instance.runState_succ, execStep_posB, execStep_histB, hact, hpos]
      exact ⟨trivial, Algorithm.ofMachineState_append footprintInit (footprintNext enc) _ hst⟩

/-- Running `waitBase rem` stays at `pos` for `d ≤ rem` steps, reaching `waitBase (rem - d)`. -/
private theorem singleRun_waitBase {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (r : ℕ) (pos : V) (st : FootprintState) (rem : ℕ)
    (hstart : singleRun G enc markedAt base r = (pos, { st with phase := .waitBase rem }, .stay)) :
    ∀ d ≤ rem,
      singleRun G enc markedAt base (r + d) =
        (pos, { st with phase := .waitBase (rem - d) }, .stay) := by
  intro d hd
  induction d with
  | zero => simpa using hstart
  | succ d ih =>
      have hprev := ih (Nat.le_of_succ_le hd)
      have hrem : rem - d = (rem - (d + 1)) + 1 := by omega
      rw [Nat.add_succ, singleRun_succ, hprev]
      dsimp only
      rw [execMoveOne_stay]
      simp only [footprintNext, hrem]

/-- Helper: walking forward along `fwd` from `v` matching valid path `π`. -/
private theorem singleRun_walkFwd {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (q : ℕ) (st : FootprintState)
    (r : ℕ) (v : V) (p₀ : ℕ) (fwd : List ℕ) (revPairs : List (ℕ × ℕ)) (π : PortPath) (w : V)
    (hvalid : G.toPortPath v (p₀ :: fwd) = some π)
    (hfol : G.followPath v π = some w)
    (hstart : singleRun G enc markedAt base r =
      (v, { st with phase := .walkFwd q p₀ fwd revPairs }, safeMove (G.deg v) p₀)) :
    ∃ (obsEnd : Obs),
      let revFinal := π.reverse ++ revPairs
      let rec' :=
        if st.recording && q = st.level then
          some (revFinal.reverse, G.deg w, obsEnd.wasMarked)
        else
          st.recorded
      let waitRounds := 3 * st.bitIdx ^ 2 - 2 * q
      obsEnd.degree = G.deg w ∧
      (obsEnd.wasMarked = true ↔ w ∈ markedAt (r + fwd.length)) ∧
      (∀ d ≤ fwd.length, ∃ u,
        (singleRun G enc markedAt base (r + d)).1 = u ∧
        G.followPath v (π.take d) = some u) ∧
      (1 ≤ waitRounds →
        singleRun G enc markedAt base (r + fwd.length + 1) =
          (w, { st with
                recorded := rec'
                phase := .waitNode q (waitRounds - 1) (revFinal.map Prod.snd) }, .stay)) := by
  induction fwd generalizing r v p₀ revPairs π with
  | nil =>
      rw [PortGraph.toPortPath_cons] at hvalid
      split_ifs at hvalid with hp₀
      · simp only [PortGraph.toPortPath_nil, Option.map_some, Option.some.injEq] at hvalid
        subst hvalid
        rw [PortGraph.followPath_cons] at hfol
        simp only [hp₀, ↓reduceDIte, ↓reduceIte, PortGraph.followPath_nil,
          Option.some.injEq] at hfol
        subst hfol
        have hsm : safeMove (G.deg v) p₀ = .move p₀ := by simp [safeMove, hp₀]
        have hm := execMoveOne_move G (markedAt r) v hp₀
        refine ⟨(execMoveOne G (markedAt r) v (.move p₀)).2, hm.2.1, hm.2.2.2, ?_, ?_⟩
        · intro d hd
          have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
          subst hd0
          exact ⟨v, by simp [hstart], G.followPath_nil v⟩
        · intro hw
          have hwne : 3 * st.bitIdx ^ 2 - 2 * q ≠ 0 := by omega
          simp only [List.length_nil, Nat.add_zero]
          rw [singleRun_succ, hstart, hsm]
          dsimp only
          rw [hm.1]
          simp only [footprintNext, hm.2.1, hm.2.2.1, Option.getD_some, hwne, ↓reduceIte]
          rfl
  | cons p₁ rest ih =>
      rw [PortGraph.toPortPath_cons] at hvalid
      split_ifs at hvalid with hp₀
      · cases hrest : G.toPortPath (G.neighbor v ⟨p₀, hp₀⟩) (p₁ :: rest) with
        | none => simp [hrest] at hvalid
        | some π' =>
            simp only [hrest, Option.map_some, Option.some.injEq] at hvalid
            subst hvalid
            rw [PortGraph.followPath_cons] at hfol
            simp only [hp₀, ↓reduceDIte, ↓reduceIte] at hfol
            have hsm : safeMove (G.deg v) p₀ = .move p₀ := by simp [safeMove, hp₀]
            have hm := execMoveOne_move G (markedAt r) v hp₀
            let rp' : List (ℕ × ℕ) := (p₀, (G.enterPort v ⟨p₀, hp₀⟩).val) :: revPairs
            have hstep1 :
                singleRun G enc markedAt base (r + 1) =
                  (G.neighbor v ⟨p₀, hp₀⟩,
                    { st with phase := .walkFwd q p₁ rest rp' },
                    safeMove (G.deg (G.neighbor v ⟨p₀, hp₀⟩)) p₁) := by
              rw [singleRun_succ, hstart, hsm]
              dsimp only
              rw [hm.1]
              simp only [footprintNext, hm.2.1, hm.2.2.1, Option.getD_some, rp']
            rcases ih (r + 1) (G.neighbor v ⟨p₀, hp₀⟩) p₁ rp' π' hrest hfol hstep1 with
              ⟨obsEnd, hdeg, hwm, hmid, hend⟩
            have hrevEq :
                ((p₀, (G.enterPort v ⟨p₀, hp₀⟩).val) :: π').reverse ++ revPairs =
                π'.reverse ++ (p₀, (G.enterPort v ⟨p₀, hp₀⟩).val) :: revPairs := by
              simp
            have hr1 : r + 1 + rest.length = r + (p₁ :: rest).length := by simp; omega
            have hr2 : r + 1 + rest.length + 1 = r + (p₁ :: rest).length + 1 := by simp; omega
            refine ⟨obsEnd, hdeg, by rwa [← hr1], ?_, ?_⟩
            · intro d hd
              cases d with
              | zero => exact ⟨v, by simp [hstart], G.followPath_nil v⟩
              | succ d' =>
                  have hd' : d' ≤ rest.length := by simpa using hd
                  rcases hmid d' hd' with ⟨u, hu1, hu2⟩
                  refine ⟨u, ?_, ?_⟩
                  · have hidx : r + (d' + 1) = r + 1 + d' := by omega
                    rwa [hidx]
                  · simp only [List.take_succ_cons]
                    rw [PortGraph.followPath_cons]
                    simp only [hp₀, ↓reduceDIte, ↓reduceIte]
                    exact hu2
            · intro hw
              rw [← hr2, hrevEq]
              exact hend hw

/-- Helper: staying at a node during `waitNode`, then initiating the first backward move. -/
private theorem singleRun_waitNode {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (q : ℕ) (st : FootprintState)
    (r : ℕ) (w : V) (rem : ℕ) (backPorts : List ℕ)
    (hstart : singleRun G enc markedAt base r =
      (w, { st with phase := .waitNode q rem backPorts }, .stay)) :
    (∀ d ≤ rem,
      singleRun G enc markedAt base (r + d) =
        (w, { st with phase := .waitNode q (rem - d) backPorts }, .stay)) ∧
    (∀ bHead bTail, backPorts = bHead :: bTail →
      singleRun G enc markedAt base (r + rem + 1) =
        (w, { st with phase := .walkBack q bTail }, safeMove (G.deg w) bHead)) := by
  have hstay : ∀ d ≤ rem,
      singleRun G enc markedAt base (r + d) =
        (w, { st with phase := .waitNode q (rem - d) backPorts }, .stay) := by
    intro d hd
    induction d with
    | zero => simpa using hstart
    | succ d ih =>
        have hprev := ih (Nat.le_of_succ_le hd)
        have hrem : rem - d = (rem - (d + 1)) + 1 := by omega
        rw [Nat.add_succ, singleRun_succ, hprev]
        dsimp only
        rw [execMoveOne_stay]
        simp only [footprintNext, hrem]
  refine ⟨hstay, ?_⟩
  intro bHead bTail hb
  have hrem0 := hstay rem le_rfl
  rw [Nat.sub_self, hb] at hrem0
  rw [singleRun_succ, hrem0]
  dsimp only
  have hobs : (execMoveOne G (markedAt (r + rem)) w .stay).1 = w ∧
      (execMoveOne G (markedAt (r + rem)) w .stay).2.degree = G.deg w := by
    refine ⟨execMoveOne_stay _ _ _, ?_⟩
    simpa [execMoveOne_stay] using execMoveOne_degree G (markedAt (r + rem)) w .stay
  rw [hobs.1]
  simp only [footprintNext, hobs.2]

/-- Helper: walking backward along `bHead :: bTail` matching `π.rev` back to `base`. -/
private theorem singleRun_walkBack {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (q : ℕ) (st : FootprintState)
    (r : ℕ) (w : V) (bHead : ℕ) (bTail : List ℕ) (πRev : PortPath) (target : V)
    (hvalid : G.toPortPath w (bHead :: bTail) = some πRev)
    (hfol : G.followPath w πRev = some target)
    (hstart : singleRun G enc markedAt base r =
      (w, { st with phase := .walkBack q bTail }, safeMove (G.deg w) bHead)) :
    (∀ d ≤ bTail.length, ∃ u,
      (singleRun G enc markedAt base (r + d)).1 = u ∧
      G.followPath w (πRev.take d) = some u) ∧
    (singleRun G enc markedAt base (r + bTail.length + 1) =
      let (st', act') :=
        footprintNext enc { st with phase := .walkBack q [] }
          (execMoveOne G (markedAt (r + bTail.length))
            (singleRun G enc markedAt base (r + bTail.length)).1
            (singleRun G enc markedAt base (r + bTail.length)).2.2).2
      (target, st', act')) := by
  induction bTail generalizing r w bHead πRev with
  | nil =>
      rw [PortGraph.toPortPath_cons] at hvalid
      split_ifs at hvalid with hb
      · simp only [PortGraph.toPortPath_nil, Option.map_some, Option.some.injEq] at hvalid
        subst hvalid
        rw [PortGraph.followPath_cons] at hfol
        simp only [hb, ↓reduceDIte, ↓reduceIte, PortGraph.followPath_nil, Option.some.injEq] at hfol
        subst hfol
        have hsm : safeMove (G.deg w) bHead = .move bHead := by simp [safeMove, hb]
        have hm := execMoveOne_move G (markedAt r) w hb
        refine ⟨?_, ?_⟩
        · intro d hd
          have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
          subst hd0
          exact ⟨w, by simp [hstart], G.followPath_nil w⟩
        · simp only [List.length_nil, Nat.add_zero]
          rw [singleRun_succ, hstart, hsm]
          dsimp only
          rw [hm.1]
  | cons bNext moreBack ih =>
      rw [PortGraph.toPortPath_cons] at hvalid
      split_ifs at hvalid with hb
      · cases hrest : G.toPortPath (G.neighbor w ⟨bHead, hb⟩) (bNext :: moreBack) with
        | none => simp [hrest] at hvalid
        | some πRev' =>
            simp only [hrest, Option.map_some, Option.some.injEq] at hvalid
            subst hvalid
            rw [PortGraph.followPath_cons] at hfol
            simp only [hb, ↓reduceDIte, ↓reduceIte] at hfol
            have hsm : safeMove (G.deg w) bHead = .move bHead := by simp [safeMove, hb]
            have hm := execMoveOne_move G (markedAt r) w hb
            have hstep1 :
                singleRun G enc markedAt base (r + 1) =
                  (G.neighbor w ⟨bHead, hb⟩, { st with phase := .walkBack q moreBack },
                    safeMove (G.deg (G.neighbor w ⟨bHead, hb⟩)) bNext) := by
              rw [singleRun_succ, hstart, hsm]
              dsimp only
              rw [hm.1]
              simp only [footprintNext, hm.2.1]
            rcases ih (r + 1) (G.neighbor w ⟨bHead, hb⟩) bNext πRev' hrest hfol hstep1 with
              ⟨hmid, hend⟩
            have hr1 : r + 1 + moreBack.length = r + (bNext :: moreBack).length := by simp; omega
            have hr2 : r + 1 + moreBack.length + 1 = r + (bNext :: moreBack).length + 1 := by
              simp; omega
            refine ⟨?_, ?_⟩
            · intro d hd
              cases d with
              | zero => exact ⟨w, by simp [hstart], G.followPath_nil w⟩
              | succ d' =>
                  have hd' : d' ≤ moreBack.length := by simpa using hd
                  rcases hmid d' hd' with ⟨u, hu1, hu2⟩
                  refine ⟨u, ?_, ?_⟩
                  · have hidx : r + (d' + 1) = r + 1 + d' := by omega
                    rwa [hidx]
                  · simp only [List.take_succ_cons]
                    rw [PortGraph.followPath_cons]
                    simp only [hb, ↓reduceDIte, ↓reduceIte]
                    exact hu2
            · rw [← hr2, ← hr1]
              exact hend

/-- Full single-excursion lemma (`q` forward steps, `3 i² - 2 q` waits at `q`-th node, `q` backward
steps back to `base`, total `3 i²` rounds). -/
private theorem singleRun_excursion {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (st : FootprintState) (r q : ℕ)
    (πFull : PortPath) (hfull : G.IsValidPath base πFull)
    (hlen : πFull.length = st.level)
    (hout : st.currOutP = πFull.map Prod.fst)
    (hq1 : 1 ≤ q) (hql : q ≤ st.level) (hli : st.level ≤ st.bitIdx)
    (p₀ : ℕ) (rest : List ℕ)
    (htake : st.currOutP.take q = p₀ :: rest)
    (hstart : singleRun G enc markedAt base r =
      (base, { st with phase := .walkFwd q p₀ rest [] }, safeMove (G.deg base) p₀)) :
    let w := G.pathNodeAt base πFull q
    let πq := πFull.take q
    ∃ (obsEnd : Obs),
      let rec' :=
        if st.recording && q = st.level then
          some (πq, G.deg w, obsEnd.wasMarked)
        else
          st.recorded
      (obsEnd.wasMarked = true ↔ w ∈ markedAt (r + q - 1)) ∧
      (singleRun G enc markedAt base (r + q)).1 = w ∧
      (∀ d, q ≤ d → d ≤ 3 * st.bitIdx ^ 2 - q →
        (singleRun G enc markedAt base (r + d)).1 = w) ∧
      (∀ d ≤ 3 * st.bitIdx ^ 2, ∃ m ≤ q,
        (singleRun G enc markedAt base (r + d)).1 = G.pathNodeAt base πFull m) ∧
      (singleRun G enc markedAt base (r + 3 * st.bitIdx ^ 2) =
        let (st', act') :=
          footprintNext enc { st with recorded := rec', phase := .walkBack q [] }
            (execMoveOne G (markedAt (r + 3 * st.bitIdx ^ 2 - 1))
              (singleRun G enc markedAt base (r + 3 * st.bitIdx ^ 2 - 1)).1
              (singleRun G enc markedAt base (r + 3 * st.bitIdx ^ 2 - 1)).2.2).2
        (base, st', act')) := by
  have hπq_val : G.IsValidPath base (πFull.take q) :=
    G.isValidPath_of_prefix (List.take_prefix q πFull) hfull
  obtain ⟨w, hw⟩ := (G.isValidPath_iff_exists base (πFull.take q)).1 hπq_val
  have hw_eq : G.pathNodeAt base πFull q = w := G.pathNodeAt_of_followPath hw
  have hπq_len : (πFull.take q).length = q := by
    rw [List.length_take, hlen]
    exact Nat.min_eq_left hql
  have hmap : (πFull.take q).map Prod.fst = p₀ :: rest := by
    rw [List.map_take, ← hout, htake]
  have hrest_len : rest.length = q - 1 := by
    have := congrArg List.length hmap
    simp only [List.length_map, hπq_len, List.length_cons] at this
    omega
  have htoP : G.toPortPath base (p₀ :: rest) = some (πFull.take q) := by
    rw [← hmap]
    exact G.toPortPath_map_fst hπq_val
  rcases singleRun_walkFwd G enc markedAt base q st r base p₀ rest [] (πFull.take q) w
      htoP hw hstart with ⟨obsEnd, hobsDeg, hobsWM, hfwdMid, hfwdEnd⟩
  have hwaitPos : 1 ≤ 3 * st.bitIdx ^ 2 - 2 * q := one_le_nodeWait hli hq1 hql
  have hfwdEnd' := hfwdEnd hwaitPos
  simp only [List.append_nil, List.reverse_reverse] at hfwdEnd'
  have hrq : r + rest.length + 1 = r + q := by omega
  have hrq1 : r + rest.length = r + q - 1 := by omega
  rw [hrq] at hfwdEnd'
  rw [hrq1] at hobsWM
  let stRec : FootprintState :=
    { st with
      recorded :=
        if st.recording && q = st.level then some (πFull.take q, G.deg w, obsEnd.wasMarked)
        else st.recorded }
  have hwn := singleRun_waitNode G enc markedAt base q stRec (r + q) w
    (3 * st.bitIdx ^ 2 - 2 * q - 1) ((πFull.take q).reverse.map Prod.snd) hfwdEnd'
  have hrevFol : G.followPath w (PortPath.rev (πFull.take q)) = some base :=
    G.followPath_rev hw
  have hrevVal : G.IsValidPath w (PortPath.rev (πFull.take q)) :=
    (G.isValidPath_iff_exists w _).2 ⟨base, hrevFol⟩
  have hbackMap : (PortPath.rev (πFull.take q)).map Prod.fst =
      (πFull.take q).reverse.map Prod.snd := PortPath.map_fst_rev (πFull.take q)
  have hbackLen : ((πFull.take q).reverse.map Prod.snd).length = q := by
    rw [List.length_map, List.length_reverse, hπq_len]
  cases hbp : (πFull.take q).reverse.map Prod.snd with
  | nil =>
      rw [hbp] at hbackLen
      simp at hbackLen
      omega
  | cons bHead bTail =>
      have hbTailLen : bTail.length = q - 1 := by
        rw [hbp] at hbackLen
        simp only [List.length_cons] at hbackLen
        omega
      have hwbStart := hwn.2 bHead bTail hbp
      have hbackToP : G.toPortPath w (bHead :: bTail) = some (PortPath.rev (πFull.take q)) := by
        rw [← hbp, ← hbackMap]
        exact G.toPortPath_map_fst hrevVal
      have hrWait : r + q + (3 * st.bitIdx ^ 2 - 2 * q - 1) + 1 = r + (3 * st.bitIdx ^ 2 - q) := by
        omega
      rw [hrWait] at hwbStart
      rcases singleRun_walkBack G enc markedAt base q stRec (r + (3 * st.bitIdx ^ 2 - q)) w
          bHead bTail (PortPath.rev (πFull.take q)) base hbackToP hrevFol hwbStart with
        ⟨hbackMid, hbackEnd⟩
      have hrEnd : r + (3 * st.bitIdx ^ 2 - q) + bTail.length + 1 = r + 3 * st.bitIdx ^ 2 := by
        omega
      have hrEnd1 : r + (3 * st.bitIdx ^ 2 - q) + bTail.length = r + 3 * st.bitIdx ^ 2 - 1 := by
        omega
      rw [hrEnd, hrEnd1] at hbackEnd
      refine ⟨obsEnd, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hw_eq] using hobsWM
      · simpa [hw_eq] using congrArg Prod.fst hfwdEnd'
      · intro d hd1 hd2
        by_cases hd_eq : d = 3 * st.bitIdx ^ 2 - q
        · subst hd_eq
          simpa [hw_eq] using congrArg Prod.fst hwbStart
        · have hd' : d - q ≤ 3 * st.bitIdx ^ 2 - 2 * q - 1 := by omega
          have hstay := hwn.1 (d - q) hd'
          have hidx : r + q + (d - q) = r + d := by omega
          rw [hidx] at hstay
          simpa [hw_eq] using congrArg Prod.fst hstay
      · intro d hd
        by_cases h1 : d ≤ rest.length
        · rcases hfwdMid d h1 with ⟨u, hu1, hu2⟩
          refine ⟨d, by omega, ?_⟩
          have htk : (πFull.take q).take d = πFull.take d := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [htk] at hu2
          exact hu1.trans (G.pathNodeAt_of_followPath hu2).symm
        · by_cases h2 : d ≤ 3 * st.bitIdx ^ 2 - q
          · refine ⟨q, le_rfl, ?_⟩
            by_cases hd_eq : d = 3 * st.bitIdx ^ 2 - q
            · subst hd_eq
              simpa [hw_eq] using congrArg Prod.fst hwbStart
            · have hd' : d - q ≤ 3 * st.bitIdx ^ 2 - 2 * q - 1 := by omega
              have hstay := hwn.1 (d - q) hd'
              have hidx : r + q + (d - q) = r + d := by omega
              rw [hidx] at hstay
              simpa [hw_eq] using congrArg Prod.fst hstay
          · by_cases h3 : d = 3 * st.bitIdx ^ 2
            · subst h3
              refine ⟨0, Nat.zero_le q, ?_⟩
              simp [hbackEnd]
            · have hd' : d - (3 * st.bitIdx ^ 2 - q) ≤ bTail.length := by omega
              rcases hbackMid (d - (3 * st.bitIdx ^ 2 - q)) hd' with ⟨u, hu1, hu2⟩
              have hidx : r + (3 * st.bitIdx ^ 2 - q) + (d - (3 * st.bitIdx ^ 2 - q)) = r + d := by
                omega
              rw [hidx] at hu1
              set d' := d - (3 * st.bitIdx ^ 2 - q)
              refine ⟨q - d', by omega, ?_⟩
              have hsplit : πFull.take q = πFull.take (q - d') ++ (πFull.take q).drop (q - d') :=
                (List.take_append_drop (q - d') (πFull.take q)).symm.trans
                  (by rw [List.take_take, Nat.min_eq_left (by omega)])
              have hval_m : G.IsValidPath base (πFull.take (q - d')) :=
                G.isValidPath_of_prefix (List.take_prefix (q - d') πFull) hfull
              obtain ⟨um, hum⟩ := (G.isValidPath_iff_exists base (πFull.take (q - d'))).1 hval_m
              have hdropFol : G.followPath um ((πFull.take q).drop (q - d')) = some w := by
                have hw' := hw
                rw [hsplit, PortGraph.followPath_append, hum] at hw'
                exact hw'
              have hrevDrop := G.followPath_rev hdropFol
              have hrevEq : PortPath.rev ((πFull.take q).drop (q - d')) =
                  (PortPath.rev (πFull.take q)).take d' := by
                have hlenDrop : ((πFull.take q).drop (q - d')).length = d' := by
                  rw [List.length_drop, hπq_len]
                  omega
                have hrevSplit : PortPath.rev (πFull.take q) =
                    PortPath.rev ((πFull.take q).drop (q - d')) ++
                      PortPath.rev (πFull.take (q - d')) := by
                  conv_lhs => rw [hsplit]
                  exact PortPath.rev_append _ _
                have hlenRevDrop : (PortPath.rev ((πFull.take q).drop (q - d'))).length = d' := by
                  rw [PortPath.length_rev, hlenDrop]
                rw [hrevSplit, List.take_append_of_le_length (by omega)]
                exact (List.take_of_length_le (by omega)).symm
              rw [hrevEq] at hrevDrop
              have hu_eq : u = um := Option.some.inj (hu2.symm.trans hrevDrop)
              rw [hu1, hu_eq, G.pathNodeAt_of_followPath hum]
      · simpa [stRec, hw_eq] using hbackEnd

/-- Exact round-by-round invariant for a **passive** bit (`bit = false`) starting at round `r` at
`base`: stays at `base` for all `3 i³` rounds and starts bit `i + 1` at `r + 3 i³`. -/
theorem run_single_bit_passive {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (r : ℕ) (st : FootprintState)
    (hnotHalt : st.stage ≠ .halted)
    (hi : 1 ≤ st.bitIdx)
    (hbit : (stageBitInfo st.outPaths st.stage).1 = false)
    (hstart : singleRun G enc markedAt base r =
      (base, (startCurrentBit st ⟨G.deg base, none, true⟩).1,
        (startCurrentBit st ⟨G.deg base, none, true⟩).2)) :
    (∀ d ≤ periodLen st.bitIdx, (singleRun G enc markedAt base (r + d)).1 = base) ∧
    (singleRun G enc markedAt base (r + periodLen st.bitIdx) =
      let stNext := advanceOuter enc
        { st with
          currOutP := (stageBitInfo st.outPaths st.stage).2.1
          recording := (stageBitInfo st.outPaths st.stage).2.2
          recorded := none }
      (base, (startCurrentBit stNext ⟨G.deg base, none, true⟩).1,
        (startCurrentBit stNext ⟨G.deg base, none, true⟩).2)) := by
  have hper : 3 ≤ periodLen st.bitIdx := three_le_periodLen hi
  let st0 : FootprintState :=
    { st with
      currOutP := (stageBitInfo st.outPaths st.stage).2.1
      recording := (stageBitInfo st.outPaths st.stage).2.2
      recorded := none }
  have hst0 : startCurrentBit st ⟨G.deg base, none, true⟩ =
      ({ st0 with phase := .waitBase (periodLen st.bitIdx - 1) }, .stay) := by
    unfold startCurrentBit
    simp [hbit, st0]
  rw [hst0] at hstart
  have hwb := singleRun_waitBase G enc markedAt base r base st0 (periodLen st.bitIdx - 1) hstart
  have hend : singleRun G enc markedAt base (r + (periodLen st.bitIdx - 1)) =
      (base, { st0 with phase := .waitBase 0 }, .stay) := by
    simpa using hwb (periodLen st.bitIdx - 1) le_rfl
  have hlast : r + (periodLen st.bitIdx - 1) + 1 = r + periodLen st.bitIdx := by omega
  have hstepEnd :
      singleRun G enc markedAt base (r + periodLen st.bitIdx) =
        (base, (startCurrentBit (advanceOuter enc st0) ⟨G.deg base, none, true⟩).1,
          (startCurrentBit (advanceOuter enc st0) ⟨G.deg base, none, true⟩).2) := by
    rw [← hlast, singleRun_succ, hend]
    dsimp only
    have hobsDeg :
        (execMoveOne G (markedAt (r + (periodLen st.bitIdx - 1))) base .stay).2.degree =
          G.deg base := (execMoveOne_stay_obs G _ base).1
    rw [execMoveOne_stay]
    have hfn :
        footprintNext enc { st0 with phase := .waitBase 0 }
          (execMoveOne G (markedAt (r + (periodLen st.bitIdx - 1))) base .stay).2 =
        startCurrentBit (advanceOuter enc { st0 with phase := .waitBase 0 })
          (execMoveOne G (markedAt (r + (periodLen st.bitIdx - 1))) base .stay).2 := by
      unfold footprintNext
      cases hst : st.stage with
      | halted => exact absurd hst hnotHalt
      | explore _ _ _ _ _ _ => simp [st0, hst]
      | segB _ _ _ _ _ _ _ => simp [st0, hst]
      | segF _ _ _ _ _ => simp [st0, hst]
    have hadvPhase : advanceOuter enc { st0 with phase := .waitBase 0 } =
        { advanceOuter enc st0 with phase := .waitBase 0 } := by
      unfold advanceOuter; cases st.stage <;> dsimp only [st0] <;> split_ifs <;> rfl
    have hscPhase : ∀ s obs,
        startCurrentBit { s with phase := .waitBase 0 } obs = startCurrentBit s obs := fun _ _ ↦ rfl
    rw [hfn, hadvPhase, hscPhase,
      startCurrentBit_eq_of_degree_eq _ (o₂ := ⟨G.deg base, none, true⟩) hobsDeg]
  refine ⟨?_, hstepEnd⟩
  intro d hd
  by_cases hdeq : d = periodLen st.bitIdx
  · subst hdeq
    simp [hstepEnd]
  · have hd' : d ≤ periodLen st.bitIdx - 1 := by omega
    simpa using congrArg Prod.fst (hwb d hd')

/-- Exact round-by-round invariant for an **active** bit (`bit = true`) starting at round `r` at
`base` with valid path `πFull` of length `k = st.level` (`1 ≤ k ≤ st.bitIdx`). -/
theorem run_single_bit_active {V : Type*} (G : PortGraph V) (enc : PortPath → List Bool)
    (markedAt : ℕ → Set V) (base : V) (r : ℕ) (st : FootprintState)
    (πFull : PortPath) (hfull : G.IsValidPath base πFull)
    (hlen : πFull.length = st.level)
    (hlevel : 1 ≤ st.level) (hli : st.level ≤ st.bitIdx)
    (hbit : (stageBitInfo st.outPaths st.stage).1 = true)
    (hout : (stageBitInfo st.outPaths st.stage).2.1 = πFull.map Prod.fst)
    (hstart : singleRun G enc markedAt base r =
      (base, (startCurrentBit st ⟨G.deg base, none, true⟩).1,
        (startCurrentBit st ⟨G.deg base, none, true⟩).2)) :
    let wEnd := G.pathNodeAt base πFull st.level
    ∃ (wmEnd : Bool),
      (wmEnd = true ↔
        wEnd ∈ markedAt (r + (st.level - 1) * (3 * st.bitIdx ^ 2) + st.level - 1)) ∧
      (∀ q, 1 ≤ q → q ≤ st.level →
        ∀ d, q ≤ d → d ≤ 3 * st.bitIdx ^ 2 - q →
          (singleRun G enc markedAt base (r + (q - 1) * (3 * st.bitIdx ^ 2) + d)).1 =
            G.pathNodeAt base πFull q) ∧
      (∀ d, (d = 0 ∨ st.level * (3 * st.bitIdx ^ 2) ≤ d) → d ≤ periodLen st.bitIdx →
        (singleRun G enc markedAt base (r + d)).1 = base) ∧
      (∀ d ≤ periodLen st.bitIdx, ∃ m ≤ st.level,
        (singleRun G enc markedAt base (r + d)).1 = G.pathNodeAt base πFull m) ∧
      (singleRun G enc markedAt base (r + periodLen st.bitIdx) =
        let recFinal :=
          if (stageBitInfo st.outPaths st.stage).2.2 then
            some (πFull, G.deg wEnd, wmEnd)
          else
            none
        let stNext := advanceOuter enc
          { st with
            currOutP := πFull.map Prod.fst
            recording := (stageBitInfo st.outPaths st.stage).2.2
            recorded := recFinal }
        (base, (startCurrentBit stNext ⟨G.deg base, none, true⟩).1,
          (startCurrentBit stNext ⟨G.deg base, none, true⟩).2)) := by
  have hscPhase : ∀ (s : FootprintState) (ph : BitPhase) (obs : Obs),
      startCurrentBit (advanceOuter enc { s with phase := ph }) obs =
        startCurrentBit (advanceOuter enc s) obs := by
    intro s ph obs
    have hadv : advanceOuter enc { s with phase := ph } =
        { advanceOuter enc s with phase := ph } := by
      unfold advanceOuter
      cases s.stage <;> dsimp only <;> split_ifs <;> rfl
    rw [hadv]
    rfl
  let st0 : FootprintState :=
    { st with
      currOutP := πFull.map Prod.fst
      recording := (stageBitInfo st.outPaths st.stage).2.2
      recorded := none }
  have hst0_lvl : st0.level = st.level := rfl
  have hst0_bi : st0.bitIdx = st.bitIdx := rfl
  have hπne : πFull ≠ [] := by
    intro hnil
    rw [hnil] at hlen
    simp at hlen
    omega
  obtain ⟨⟨p₀, q₀⟩, πRest, hπ⟩ := List.exists_cons_of_ne_nil hπne
  have hst0_start :
      singleRun G enc markedAt base r =
        (base, { st0 with phase := .walkFwd 1 p₀ [] [] }, safeMove (G.deg base) p₀) := by
    rw [hstart]
    unfold startCurrentBit
    simp [hbit, hout, hπ, st0]
  have hexcursions : ∀ m, 1 ≤ m → m ≤ st.level →
      (∀ q, 1 ≤ q → q ≤ m →
        ∀ d, q ≤ d → d ≤ 3 * st.bitIdx ^ 2 - q →
          (singleRun G enc markedAt base (r + (q - 1) * (3 * st.bitIdx ^ 2) + d)).1 =
            G.pathNodeAt base πFull q) ∧
      (∀ d ≤ m * (3 * st.bitIdx ^ 2), ∃ j ≤ m,
        (singleRun G enc markedAt base (r + d)).1 = G.pathNodeAt base πFull j) ∧
      (m < st.level →
        ∃ p' rest',
          st0.currOutP.take (m + 1) = p' :: rest' ∧
          singleRun G enc markedAt base (r + m * (3 * st.bitIdx ^ 2)) =
            (base, { st0 with phase := .walkFwd (m + 1) p' rest' [] },
              safeMove (G.deg base) p')) ∧
      (m = st.level →
        ∃ wmEnd : Bool,
          (wmEnd = true ↔
            G.pathNodeAt base πFull st.level ∈
              markedAt (r + (st.level - 1) * (3 * st.bitIdx ^ 2) + st.level - 1)) ∧
          let recFinal :=
            if st0.recording then some (πFull, G.deg (G.pathNodeAt base πFull st.level), wmEnd)
            else none
          let remBase := periodLen st.bitIdx - st.level * (3 * st.bitIdx ^ 2)
          singleRun G enc markedAt base (r + st.level * (3 * st.bitIdx ^ 2)) =
            if remBase = 0 then
              let stNext := advanceOuter enc { st0 with recorded := recFinal }
              (base, (startCurrentBit stNext ⟨G.deg base, none, true⟩).1,
                (startCurrentBit stNext ⟨G.deg base, none, true⟩).2)
            else
              (base, { st0 with recorded := recFinal, phase := .waitBase (remBase - 1) },
                .stay)) := by
    intro m hm1 hml
    induction m with
    | zero => omega
    | succ m ih =>
        have hstepPrev :
            (∀ q, 1 ≤ q → q ≤ m →
              ∀ d, q ≤ d → d ≤ 3 * st.bitIdx ^ 2 - q →
                (singleRun G enc markedAt base (r + (q - 1) * (3 * st.bitIdx ^ 2) + d)).1 =
                  G.pathNodeAt base πFull q) ∧
            (∀ d ≤ m * (3 * st.bitIdx ^ 2), ∃ j ≤ m,
              (singleRun G enc markedAt base (r + d)).1 = G.pathNodeAt base πFull j) ∧
            (∃ p' rest',
              st0.currOutP.take (m + 1) = p' :: rest' ∧
              singleRun G enc markedAt base (r + m * (3 * st.bitIdx ^ 2)) =
                (base, { st0 with phase := .walkFwd (m + 1) p' rest' [] },
                  safeMove (G.deg base) p')) := by
          by_cases hm0 : m = 0
          · subst hm0
            refine ⟨by intro q hq1 hq0; omega, ?_, p₀, [], by simp [st0, hπ],
              by simpa using hst0_start⟩
            intro d hd
            have hd0 : d = 0 := Nat.eq_zero_of_le_zero (by simpa using hd)
            subst hd0
            exact ⟨0, le_rfl, by simp [hst0_start]⟩
          · rcases ih (by omega) (by omega) with ⟨ihW, ihM, ihN, _⟩
            exact ⟨ihW, ihM, ihN (by omega)⟩
        rcases hstepPrev with ⟨ihWait, ihMid, p', rest', htk, hstartM⟩
        have hexM := singleRun_excursion G enc markedAt base st0
          (r + m * (3 * st.bitIdx ^ 2)) (m + 1) πFull
          hfull hlen rfl (by omega) hml hli p' rest' htk hstartM
        rcases hexM with ⟨obsEnd, hwm, _, hwait, hmid, hend⟩
        have hidxAdd :
            r + m * (3 * st.bitIdx ^ 2) + 3 * st.bitIdx ^ 2 =
              r + (m + 1) * (3 * st.bitIdx ^ 2) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [hidxAdd] at hend
        have hobsDeg :
            (execMoveOne G (markedAt (r + (m + 1) * (3 * st.bitIdx ^ 2) - 1))
              (singleRun G enc markedAt base (r + (m + 1) * (3 * st.bitIdx ^ 2) - 1)).1
              (singleRun G enc markedAt base
                (r + (m + 1) * (3 * st.bitIdx ^ 2) - 1)).2.2).2.degree = G.deg base := by
          set tPrev := r + (m + 1) * (3 * st.bitIdx ^ 2) - 1
          have h1 := execMoveOne_degree G (markedAt tPrev)
            (singleRun G enc markedAt base tPrev).1 (singleRun G enc markedAt base tPrev).2.2
          have hpos : 1 ≤ 3 * st.bitIdx ^ 2 := by
            have := one_le_nodeWait hli le_rfl hlevel; omega
          have hsucc : r + (m + 1) * (3 * st.bitIdx ^ 2) = tPrev + 1 := by
            have : 1 ≤ (m + 1) * (3 * st.bitIdx ^ 2) := Nat.mul_pos (by omega) hpos
            omega
          have hs := congrArg Prod.fst (singleRun_succ G enc markedAt base tPrev)
          rw [← hsucc] at hs
          exact h1.trans (congrArg G.deg (hs.symm.trans (congrArg Prod.fst hend)))
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro q hq1 hqle d hd1 hd2
          by_cases hqm : q ≤ m
          · exact ihWait q hq1 hqm d hd1 hd2
          · have hqeq : q = m + 1 := by omega
            subst hqeq
            simpa using hwait d hd1 hd2
        · intro d hd
          by_cases hdm : d ≤ m * (3 * st.bitIdx ^ 2)
          · rcases ihMid d hdm with ⟨j, hj, hpos⟩
            exact ⟨j, by omega, hpos⟩
          · have hd' : d - m * (3 * st.bitIdx ^ 2) ≤ 3 * st.bitIdx ^ 2 := by
              rw [Nat.add_mul, Nat.one_mul] at hd
              omega
            rcases hmid (d - m * (3 * st.bitIdx ^ 2)) hd' with ⟨j, hj, hpos⟩
            have hidx : r + m * (3 * st.bitIdx ^ 2) + (d - m * (3 * st.bitIdx ^ 2)) =
                r + d := by omega
            rw [hidx] at hpos
            exact ⟨j, hj, hpos⟩
        · intro hlt
          have hne : st0.currOutP.take (m + 2) ≠ [] := by
            intro hnil
            have hlenT := congrArg List.length hnil
            simp only [List.length_take, st0, List.length_map, hlen, List.length_nil] at hlenT
            omega
          cases htk2 : st0.currOutP.take (m + 2) with
          | nil => exact absurd htk2 hne
          | cons p'' rest'' =>
              refine ⟨p'', rest'', rfl, ?_⟩
              have hnem : m + 1 ≠ st.level := by omega
              have hcond : (st0.recording && decide (m + 1 = st.level)) = false := by
                simp [hnem]
              rw [hend]
              simp only [footprintNext, hst0_lvl, hst0_bi, hlt, ↓reduceIte, htk2, hcond, hobsDeg]
              rfl
        · intro heq
          have htake_all : πFull.take st.level = πFull := by
            rw [← hlen, List.take_length]
          refine ⟨obsEnd.wasMarked, ?_, ?_⟩
          · have hidx : r + (st.level - 1) * (3 * st.bitIdx ^ 2) + st.level - 1 =
                r + m * (3 * st.bitIdx ^ 2) + (m + 1) - 1 := by
              rw [← heq]
              simp only [Nat.add_sub_cancel]
            rw [hidx]
            simpa [← heq] using hwm
          · rw [← heq, hend]
            have hnotlt : ¬ (m + 1 < st.level) := by omega
            have hcond : (st0.recording && decide (m + 1 = st.level)) = st0.recording := by
              simp [← heq]
            have htkM : πFull.take (m + 1) = πFull := by rw [heq, htake_all]
            have hrec0 : st0.recorded = none := rfl
            simp only [footprintNext, hst0_lvl, hst0_bi, hnotlt, ↓reduceIte, hcond, htkM, hrec0]
            by_cases hrem : periodLen st.bitIdx - st.level * (3 * st.bitIdx ^ 2) = 0
            · have hrem' : periodLen st.bitIdx - (m + 1) * (3 * st.bitIdx ^ 2) = 0 := by
                rw [heq]; exact hrem
              simp only [hrem, hrem', ↓reduceIte]
              let recM :=
                if st0.recording then
                  some (πFull, G.deg (G.pathNodeAt base πFull (m + 1)), obsEnd.wasMarked)
                else none
              let sRec : FootprintState := { st0 with recorded := recM }
              have hph := hscPhase sRec (.walkBack (m + 1) [])
                (execMoveOne G (markedAt (r + (m + 1) * (3 * st.bitIdx ^ 2) - 1))
                  (singleRun G enc markedAt base (r + (m + 1) * (3 * st.bitIdx ^ 2) - 1)).1
                  (singleRun G enc markedAt base
                    (r + (m + 1) * (3 * st.bitIdx ^ 2) - 1)).2.2).2
              have hdeg := startCurrentBit_eq_of_degree_eq (advanceOuter enc sRec)
                (o₂ := ⟨G.deg base, none, true⟩) hobsDeg
              have hcomb := hph.trans hdeg
              have hfst := congrArg Prod.fst hcomb
              have hsnd := congrArg Prod.snd hcomb
              simp only [sRec, recM, hst0_lvl, ← heq] at hfst hsnd ⊢
              exact Prod.ext rfl (Prod.ext hfst hsnd)
            · simp only [← heq] at hrem ⊢
              simp only [hrem, ↓reduceIte]
  rcases hexcursions st.level hlevel le_rfl with ⟨hWaitAll, hMidAll, _, hDoneAll⟩
  rcases hDoneAll rfl with ⟨wmEnd, hwmEnd, hEndState⟩
  have hkle : st.level * (3 * st.bitIdx ^ 2) ≤ periodLen st.bitIdx :=
    (remark_period_bounds hlevel hli).2
  let recFinal :=
    if (stageBitInfo st.outPaths st.stage).2.2 then
      some (πFull, G.deg (G.pathNodeAt base πFull st.level), wmEnd)
    else none
  by_cases hrem0 : periodLen st.bitIdx - st.level * (3 * st.bitIdx ^ 2) = 0
  · have heqPer : st.level * (3 * st.bitIdx ^ 2) = periodLen st.bitIdx := by omega
    refine ⟨wmEnd, hwmEnd, hWaitAll, ?_, ?_, ?_⟩
    · rintro d (rfl | hge) hd
      · simpa using congrArg Prod.fst hstart
      · have hdeq : d = st.level * (3 * st.bitIdx ^ 2) := by omega
        subst hdeq; simpa [hrem0] using congrArg Prod.fst hEndState
    · intro d hd
      exact hMidAll d (by omega)
    · rw [← heqPer]
      simpa [hrem0, st0] using hEndState
  · simp only [hrem0, ↓reduceIte] at hEndState
    let remBase := periodLen st.bitIdx - st.level * (3 * st.bitIdx ^ 2)
    have hwb := singleRun_waitBase G enc markedAt base
      (r + st.level * (3 * st.bitIdx ^ 2)) base { st0 with recorded := recFinal }
      (remBase - 1) hEndState
    have hwbEnd :
        singleRun G enc markedAt base (r + periodLen st.bitIdx - 1) =
          (base, { st0 with recorded := recFinal, phase := .waitBase 0 }, .stay) := by
      have hidx : r + st.level * (3 * st.bitIdx ^ 2) + (remBase - 1) =
          r + periodLen st.bitIdx - 1 := by omega
      simpa [hidx] using hwb (remBase - 1) le_rfl
    have hlast : r + periodLen st.bitIdx = (r + periodLen st.bitIdx - 1) + 1 := by omega
    have hfinalStep :
        singleRun G enc markedAt base (r + periodLen st.bitIdx) =
          let stNext := advanceOuter enc { st0 with recorded := recFinal }
          (base, (startCurrentBit stNext ⟨G.deg base, none, true⟩).1,
            (startCurrentBit stNext ⟨G.deg base, none, true⟩).2) := by
      rw [hlast, singleRun_succ, hwbEnd]
      dsimp only
      have hobsDeg :
          (execMoveOne G (markedAt (r + periodLen st.bitIdx - 1)) base .stay).2.degree =
            G.deg base := (execMoveOne_stay_obs G _ base).1
      rw [execMoveOne_stay]
      have hnotHalt : st.stage ≠ .halted := fun hh ↦ by simp [stageBitInfo, hh] at hbit
      have hfn :
          footprintNext enc { st0 with recorded := recFinal, phase := .waitBase 0 }
            (execMoveOne G (markedAt (r + periodLen st.bitIdx - 1)) base .stay).2 =
          startCurrentBit
            (advanceOuter enc { st0 with recorded := recFinal, phase := .waitBase 0 })
            (execMoveOne G (markedAt (r + periodLen st.bitIdx - 1)) base .stay).2 := by
        unfold footprintNext
        cases hst : st.stage <;> simp [st0, hst] at hnotHalt ⊢
      rw [hfn, hscPhase { st0 with recorded := recFinal } (.waitBase 0),
        startCurrentBit_eq_of_degree_eq _ (o₂ := ⟨G.deg base, none, true⟩) hobsDeg]
    have hbaseAfter : ∀ d, st.level * (3 * st.bitIdx ^ 2) ≤ d → d ≤ periodLen st.bitIdx →
        (singleRun G enc markedAt base (r + d)).1 = base := by
      intro d hge hd
      by_cases h2 : d = periodLen st.bitIdx
      · subst h2; simp [hfinalStep]
      · have hd' : d - st.level * (3 * st.bitIdx ^ 2) ≤ remBase - 1 := by omega
        have hpos := congrArg Prod.fst (hwb (d - st.level * (3 * st.bitIdx ^ 2)) hd')
        have hidx : r + st.level * (3 * st.bitIdx ^ 2) +
            (d - st.level * (3 * st.bitIdx ^ 2)) = r + d := by omega
        simpa [hidx] using hpos
    refine ⟨wmEnd, hwmEnd, hWaitAll, ?_, ?_, ?_⟩
    · rintro d (rfl | hge) hd
      · simpa using congrArg Prod.fst hstart
      · exact hbaseAfter d hge hd
    · intro d hd
      by_cases h1 : d ≤ st.level * (3 * st.bitIdx ^ 2)
      · exact hMidAll d h1
      · exact ⟨0, Nat.zero_le _, by simp [hbaseAfter d (by omega) hd]⟩
    · simpa [st0, recFinal] using hfinalStep

/-- `stageBitInfo` on `LevelStage.explore`. -/
theorem stageBitInfo_explore (outPaths : List (List ℕ)) (p bitPos : ℕ) (c1 : List Bool)
    (accP : List PortPath) (accV : List Bool) (accN : List (List ℕ)) :
    stageBitInfo outPaths (.explore p bitPos c1 accP accV accN) =
      let outP := outPaths.getD p []
      if bitPos = 0 then (false, outP, false)
      else if bitPos = 1 then (true, outP, true)
      else (c1.getD bitPos false, outP, false) := by
  simp [stageBitInfo]

/-- `stageBitInfo` on `LevelStage.segB`. -/
theorem stageBitInfo_segB (outPaths : List (List ℕ)) (j p bitPos : ℕ)
    (cList : List (List Bool)) (fk Wk : List Bool) (nextOut : List (List ℕ)) :
    stageBitInfo outPaths (.segB j p bitPos cList fk Wk nextOut) =
      ((cList.getD j []).getD bitPos false, outPaths.getD p [], false) := by
  simp [stageBitInfo]

/-- `stageBitInfo` on `LevelStage.segF`. -/
theorem stageBitInfo_segF (outPaths : List (List ℕ)) (p bitPos : ℕ)
    (fk Wk : List Bool) (nextOut : List (List ℕ)) :
    stageBitInfo outPaths (.segF p bitPos fk Wk nextOut) =
      (fk.getD bitPos false, outPaths.getD p [], false) := by
  simp [stageBitInfo]

/-- `advanceOuter` on `LevelStage.explore` with `bitPos = 0`. -/
theorem advanceOuter_explore_zero (enc : PortPath → List Bool) (st : FootprintState)
    (p : ℕ) (c1 : List Bool) (accP : List PortPath) (accV : List Bool) (accN : List (List ℕ))
    (hs : st.stage = .explore p 0 c1 accP accV accN) :
    advanceOuter enc st =
      { st with bitIdx := st.bitIdx + 1, stage := .explore p 1 c1 accP accV accN,
                recorded := none } := by
  unfold advanceOuter; simp [hs]

/-- `advanceOuter` on `LevelStage.explore` with `bitPos = 1`. -/
theorem advanceOuter_explore_one (enc : PortPath → List Bool) (st : FootprintState)
    (p : ℕ) (c1 : List Bool) (accP : List PortPath) (accV : List Bool) (accN : List (List ℕ))
    (hs : st.stage = .explore p 1 c1 accP accV accN) :
    advanceOuter enc st =
      let (π, degEnd, sBit) := st.recorded.getD ([], 0, false)
      let c1' := if p = 0 then T3 (enc π) else c1
      let extOut := (List.range degEnd).map (fun r ↦ st.outPaths.getD p [] ++ [r])
      { st with
        bitIdx := st.bitIdx + 1
        stage := .explore p 2 c1' (accP ++ [π]) (accV ++ [sBit]) (accN ++ extOut)
        recorded := none } := by
  unfold advanceOuter; simp [hs]

/-- `advanceOuter` on `LevelStage.explore` with `2 ≤ bitPos`. -/
theorem advanceOuter_explore_ge_two (enc : PortPath → List Bool) (st : FootprintState)
    (p bitPos : ℕ) (hbp : 2 ≤ bitPos) (c1 : List Bool)
    (accP : List PortPath) (accV : List Bool) (accN : List (List ℕ))
    (hs : st.stage = .explore p bitPos c1 accP accV accN) :
    advanceOuter enc st =
      if bitPos + 1 < c1.length then
        { st with
          bitIdx := st.bitIdx + 1, stage := .explore p (bitPos + 1) c1 accP accV accN
          recorded := none }
      else if p + 1 < st.outPaths.length then
        { st with
          bitIdx := st.bitIdx + 1, stage := .explore (p + 1) 0 c1 accP accV accN
          recorded := none }
      else
        let cList := accP.map (fun π ↦ T3 (enc π))
        let Wk := st.prevW ++ accV
        let fk := T2 Wk
        let nextStage :=
          if 1 < st.outPaths.length then LevelStage.segB 1 0 0 cList fk Wk accN
          else LevelStage.segF 0 0 fk Wk accN
        { st with bitIdx := st.bitIdx + 1, stage := nextStage, recorded := none } := by
  unfold advanceOuter
  have h0 : bitPos ≠ 0 := by omega
  have h1 : bitPos ≠ 1 := by omega
  simp [hs, h0, h1]

/-- `advanceOuter` on `LevelStage.segB`. -/
theorem advanceOuter_segB (enc : PortPath → List Bool) (st : FootprintState)
    (j p bitPos : ℕ) (cList : List (List Bool)) (fk Wk : List Bool) (nextOut : List (List ℕ))
    (hs : st.stage = .segB j p bitPos cList fk Wk nextOut) :
    advanceOuter enc st =
      if bitPos + 1 < (cList.getD j []).length then
        { st with
          bitIdx := st.bitIdx + 1, stage := .segB j p (bitPos + 1) cList fk Wk nextOut
          recorded := none }
      else if p + 1 < st.outPaths.length then
        { st with
          bitIdx := st.bitIdx + 1, stage := .segB j (p + 1) 0 cList fk Wk nextOut
          recorded := none }
      else if j + 1 < st.outPaths.length then
        { st with
          bitIdx := st.bitIdx + 1, stage := .segB (j + 1) 0 0 cList fk Wk nextOut
          recorded := none }
      else
        { st with
          bitIdx := st.bitIdx + 1, stage := .segF 0 0 fk Wk nextOut
          recorded := none } := by
  unfold advanceOuter; simp [hs]

/-- `advanceOuter` on `LevelStage.segF`. -/
theorem advanceOuter_segF (enc : PortPath → List Bool) (st : FootprintState)
    (p bitPos : ℕ) (fk Wk : List Bool) (nextOut : List (List ℕ))
    (hs : st.stage = .segF p bitPos fk Wk nextOut) :
    advanceOuter enc st =
      if bitPos + 1 < fk.length then
        { st with
          bitIdx := st.bitIdx + 1, stage := .segF p (bitPos + 1) fk Wk nextOut
          recorded := none }
      else if p + 1 < st.outPaths.length then
        { st with
          bitIdx := st.bitIdx + 1, stage := .segF (p + 1) 0 fk Wk nextOut
          recorded := none }
      else if nextOut.isEmpty then
        { st with bitIdx := st.bitIdx + 1, stage := .halted, recorded := none }
      else
        { st with
          level := st.level + 1, bitIdx := st.bitIdx + 1, prevW := Wk, outPaths := nextOut
          stage := .explore 0 0 [] [] [] [], recorded := none } := by
  unfold advanceOuter; simp [hs]

/-- Initial `singleRun` state at round `0` equals `startCurrentBit` of the initial level-1 state. -/
theorem singleRun_zero_eq_startCurrentBit {V : Type*} (G : PortGraph V)
    (enc : PortPath → List Bool) (markedAt : ℕ → Set V) (base : V) (hd : 1 ≤ G.deg base) :
    let stInit : FootprintState :=
      { level := 1, bitIdx := 1, prevW := [],
        outPaths := (G.pathsOfLength base 1).map (List.map Prod.fst),
        stage := .explore 0 0 [] [] [] [], currOutP := [], recording := false, recorded := none,
        phase := .waitBase 0 }
    singleRun G enc markedAt base 0 =
      (base, (startCurrentBit stInit ⟨G.deg base, none, true⟩).1,
        (startCurrentBit stInit ⟨G.deg base, none, true⟩).2) := by
  have hdne : G.deg base ≠ 0 := by omega
  have hout1 : (G.pathsOfLength base 1).map (List.map Prod.fst) =
      (List.range (G.deg base)).map fun p ↦ [p] := by
    rw [PortGraph.pathsOfLength_succ]
    simp only [PortGraph.pathsOfLength_zero, List.map_flatMap, List.map_cons, List.map_nil]
    have hstep : ∀ l : List (Fin (G.deg base)),
        l.flatMap (fun p ↦ [[p.val]]) = l.map (fun p ↦ [p.val]) := fun l ↦ by
      induction l with | nil => rfl | cons a tl ih => simp [ih]
    rw [hstep]
    exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
  dsimp only
  rw [singleRun_zero, hout1]
  unfold footprintInit startCurrentBit
  simp only [hdne, ↓reduceIte, stageBitInfo, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by rw [List.length_range]; exact hd)]
  simp

/-- **Meeting lemma**: if at some 1-based bit index `i` (at level `k ≤ i`), agent `A` is active
along a path `π` whose `q`-th node (`1 ≤ q ≤ k`) is `baseB`, while agent `B` is passive, then
the two agents meet at `baseB` at round `startRound i + (q - 1) * 3 i² + q`. -/
theorem rendezvous_of_active_passive_bit {V : Type*} (inst : Instance V)
    (enc : PortPath → List Bool) {i k q : ℕ} {π : PortPath}
    (hq1 : 1 ≤ q) (hqk : q ≤ k) (hki : k ≤ i)
    (hnode : inst.graph.pathNodeAt inst.baseA π q = inst.baseB)
    (hA : ∀ d, q ≤ d → d ≤ 3 * i ^ 2 - q →
      (singleRun inst.graph enc
        (fun r ↦ (inst.runState (algorithmFootprint enc) r).marked) inst.baseA
        (startRound i + (q - 1) * (3 * i ^ 2) + d)).1 =
        inst.graph.pathNodeAt inst.baseA π q)
    (hB : ∀ d ≤ periodLen i,
      (singleRun inst.graph enc
        (fun r ↦ (inst.runState (algorithmFootprint enc) r).marked) inst.baseB
        (startRound i + d)).1 = inst.baseB) :
    inst.AchievesRendezvous (algorithmFootprint enc) := by
  rw [Instance.achievesRendezvous_iff]
  let t := startRound i + (q - 1) * (3 * i ^ 2) + q
  refine ⟨t, ?_⟩
  have h1 := one_le_nodeWait hki hq1 hqk
  have hA' := hA q le_rfl (by omega)
  have hposA := (runState_eq_singleRun_A inst enc t).1
  have hposB := (runState_eq_singleRun_B inst enc t).1
  have hkle : k * (3 * i ^ 2) ≤ periodLen i := (remark_period_bounds (by omega) hki).2
  have hle_q : (q - 1) * (3 * i ^ 2) + q ≤ k * (3 * i ^ 2) := by
    have hqsub : (q - 1) * (3 * i ^ 2) + 3 * i ^ 2 = q * (3 * i ^ 2) := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have hqm : q * (3 * i ^ 2) ≤ k * (3 * i ^ 2) := Nat.mul_le_mul_right _ hqk
    omega
  have hB' := hB ((q - 1) * (3 * i ^ 2) + q) (le_trans hle_q hkle)
  have ht_eq : startRound i + ((q - 1) * (3 * i ^ 2) + q) = t := by
    simp only [t, Nat.add_assoc]
  rw [ht_eq] at hB'
  rw [hposA, hposB, hA', hnode, hB']

end Papers.arxiv_2608_08981
