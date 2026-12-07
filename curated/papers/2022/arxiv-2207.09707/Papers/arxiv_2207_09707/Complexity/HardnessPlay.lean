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

public import Papers.arxiv_2207_09707.Complexity.HardnessArenaLookup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Synchronous Rosner Play Decomposition and LTL Evaluation Semantics

Proves the synchronous cell-and-suffix decomposition (`rosner_play_decomp`) for plays of
`rosnerArena` satisfying `◇ apEnd`, the binary-increment characterization
(`eq_succ_mod_two_pow_iff`), and LTL evaluation lemmas for `eqConstAt` and `allOnesAt`.

## Main definitions

* `Papers.arxiv_2207_09707.PlayCell`: decoded data of one `L`-tick tape cell.
* `Papers.arxiv_2207_09707.encodeCellPhase`, `encodeEndPhase`: exact phase state encoders.

## Main results

* `Papers.arxiv_2207_09707.rosner_play_decomp`: complete play decomposition under `◇ apEnd`.
* `Papers.arxiv_2207_09707.eq_succ_mod_two_pow_iff`: binary increment mod `2 ^ m`.
* `Papers.arxiv_2207_09707.eval_eqConstAt_of_cell`, `eval_allOnesAt_of_cell`.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* A. Pnueli and R. Rosner, *On the Synthesis of a Reactive Module*, POPL 1989.
-/

public section

namespace Papers.arxiv_2207_09707

section ArenaAPI

variable {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) (w : List Bool)

/-! ### Decoded `PlayCell` and Synchronous Play Decomposition -/

/-- Decoded contents of one `L`-tick tape cell emitted along a play of `rosnerArena`. -/
@[ext]
structure PlayCell (k numQ : ℕ) where
  /-- Cell address (`< 2 ^ m`). -/
  addr : ℕ
  /-- Control state (`0` = halted, `1 + q` = running `q`). -/
  q : Fin (numQ + 1)
  /-- Branch bit chosen at `(t, 0)`. -/
  br : Bool
  /-- Output tape tracker (`0 = []`, `1 = [true]`, `2 = other`). -/
  out : Fin 3
  /-- Input tape symbol at `addr`. -/
  inSym : Fin 3
  /-- Whether the input head is at `addr`. -/
  inHead : Bool
  /-- Work tape `j` symbol at `addr`. -/
  wSym : Fin k → Fin 3
  /-- Whether work head `j` is at `addr`. -/
  wHead : Fin k → Bool
  /-- Announced input head symbol of this configuration. -/
  hIn : Fin 3
  /-- Announced work head `j` symbol of this configuration. -/
  hW : Fin k → Fin 3

/-- Exact arena state at phase `p < rosnerPeriod k m` inside a cell `cell`. -/
@[expose] def encodeCellPhase {k numQ : ℕ} (m : ℕ) (cell : PlayCell k numQ) (p : ℕ) : ℕ :=
  if p = 0 then stStart
  else if p ≤ m then
    let r := p - 1
    let az := decide (∀ j ≤ r, cell.addr.testBit j = false)
    stAddr r az (cell.addr.testBit r)
  else if p = m + 1 then stCtrl m numQ (decide (cell.addr % 2 ^ m = 0)) cell.q.val
  else if p = m + 2 then stBranch m numQ cell.br
  else if p = m + 3 then stOut m numQ cell.out.val
  else if p = m + 4 then stInCell m numQ cell.inSym.val cell.inHead
  else if p < m + 5 + k then
    let j := p - (m + 5)
    if hj : j < k then stWorkCell m numQ j (cell.wSym ⟨j, hj⟩).val (cell.wHead ⟨j, hj⟩)
    else stStart
  else if p = m + 5 + k then stHeadIn k m numQ cell.hIn.val
  else
    let j := p - (m + 6 + k)
    if hj : j < k then stHeadWork k m numQ j (cell.hW ⟨j, hj⟩).val
    else stStart

theorem encodeCellPhase_eq {k numQ : ℕ} (m : ℕ) (cell : PlayCell k numQ) (p : ℕ) :
    encodeCellPhase m cell p =
      if p = 0 then stStart
      else if p ≤ m then
        let r := p - 1
        stAddr r (decide (∀ j ≤ r, cell.addr.testBit j = false)) (cell.addr.testBit r)
      else if p = m + 1 then stCtrl m numQ (decide (cell.addr % 2 ^ m = 0)) cell.q.val
      else if p = m + 2 then stBranch m numQ cell.br
      else if p = m + 3 then stOut m numQ cell.out.val
      else if p = m + 4 then stInCell m numQ cell.inSym.val cell.inHead
      else if p < m + 5 + k then
        let j := p - (m + 5)
        if hj : j < k then stWorkCell m numQ j (cell.wSym ⟨j, hj⟩).val (cell.wHead ⟨j, hj⟩)
        else stStart
      else if p = m + 5 + k then stHeadIn k m numQ cell.hIn.val
      else
        let j := p - (m + 6 + k)
        if hj : j < k then stHeadWork k m numQ j (cell.hW ⟨j, hj⟩).val
        else stStart := by rfl

theorem encodeCellPhase_lt {k numQ : ℕ} (m : ℕ) (cell : PlayCell k numQ) {p : ℕ}
    (_hp : p < rosnerPeriod k m) :
    encodeCellPhase m cell p < rosnerNumStates k numQ m := by
  dsimp only [encodeCellPhase]
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exact stStart_lt _ _ _
  · exact stAddr_lt _ _ _ (by omega) _ _
  · exact stCtrl_lt _ _ _ _ cell.q.isLt
  · exact stBranch_lt _ _ _ _
  · exact stOut_lt _ _ _ cell.out.isLt
  · exact stInCell_lt _ _ _ cell.inSym.isLt _
  · exact stWorkCell_lt _ _ _ h7 (cell.wSym _).isLt _
  · exact stStart_lt _ _ _
  · exact stHeadIn_lt _ _ _ cell.hIn.isLt
  · exact stHeadWork_lt _ _ _ h9 (cell.hW _).isLt
  · exact stStart_lt _ _ _

/-- Exact arena state at offset `d` starting from `stEnd` when Environment picks `aStar`. -/
@[expose] def encodeEndPhase (k numQ m aStar d : ℕ) : ℕ :=
  if d = 0 then stEnd k m numQ
  else if d ≤ m then stTarget k m numQ (d - 1) (aStar.testBit (d - 1))
  else stSink k m numQ

theorem encodeEndPhase_eq (k numQ m aStar d : ℕ) :
    encodeEndPhase k numQ m aStar d =
      if d = 0 then stEnd k m numQ
      else if d ≤ m then stTarget k m numQ (d - 1) (aStar.testBit (d - 1))
      else stSink k m numQ := by rfl

theorem encodeEndPhase_lt (k numQ m aStar d : ℕ) :
    encodeEndPhase k numQ m aStar d < rosnerNumStates k numQ m := by
  dsimp only [encodeEndPhase]
  split_ifs with h0 h1
  · exact stEnd_lt _ _ _
  · exact stTarget_lt _ _ _ (by omega) _
  · exact stSink_lt _ _ _

private theorem mod_two_pow_eq_zero_iff_testBit (a m : ℕ) :
    a % 2 ^ m = 0 ↔ ∀ r < m, a.testBit r = false := by
  constructor
  · intro h r hr
    have hb := Nat.testBit_mod_two_pow a m r
    simp only [h, Nat.zero_testBit, hr, decide_true, Bool.true_and] at hb
    exact hb.symm
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hr : r < m
    · simp [hr, h r hr]
    · simp [hr]

/-- Value of a `Fin`-indexed bit list of length `m` in `[0, 2 ^ m)`. -/
def bitsToNat (m : ℕ) (f : ℕ → Bool) : ℕ :=
  (List.range m).foldl (fun acc r => if f r then acc + 2 ^ r else acc) 0

theorem bitsToNat_lt_and_testBit (m : ℕ) (f : ℕ → Bool) :
    bitsToNat m f < 2 ^ m ∧ ∀ r < m, (bitsToNat m f).testBit r = f r := by
  induction m with
  | zero => simp [bitsToNat]
  | succ m ih =>
    have hstep : bitsToNat (m + 1) f =
        if f m then bitsToNat m f + 2 ^ m else bitsToNat m f := by
      simp [bitsToNat, List.range_succ, List.foldl_append]
    rw [hstep]
    have hlt : bitsToNat m f < 2 ^ m := ih.1
    split_ifs with hfm
    · refine ⟨by rw [Nat.pow_succ]; omega, fun r hr => ?_⟩
      by_cases hrm : r < m
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hrm, ih.2 r hrm]
      · have hreq : r = m := by omega
        subst hreq
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, hfm,
          Nat.testBit_lt_two_pow hlt, Bool.not_false]
    · refine ⟨by rw [Nat.pow_succ]; omega, fun r hr => ?_⟩
      by_cases hrm : r < m
      · exact ih.2 r hrm
      · have hreq : r = m := by omega
        subst hreq
        rw [Nat.testBit_lt_two_pow hlt]
        exact (Bool.eq_false_iff.mpr hfm).symm

theorem rosnerArena_init_val : ((rosnerArena M c₁ c₂ w).init).val = stStart :=
  congrArg Fin.val ((rosnerInstance M c₁ c₂ w).toArena_init (rosnerInstance_wellFormed M c₁ c₂ w))

theorem rosnerArena_label_iff
    (s : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) (a : ℕ) :
    a ∈ (rosnerArena M c₁ c₂ w).label s ↔
      a ∈ (rosnerLabels k M.numQ (rosnerAddrBits c₁ c₂ w.length)).getD s.val [] :=
  (rosnerInstance M c₁ c₂ w).toArena_label (rosnerInstance_wellFormed M c₁ c₂ w) s a

/-- Any valid cell starting with `π t = stStart` matches `encodeCellPhase m cell` on all
`p < rosnerPeriod k m`, and lands at `stStart` or `stEnd` at `t + rosnerPeriod k m`. -/
theorem rosner_play_cell {π : ℕ → Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))}
    (hπ : π ∈ (rosnerArena M c₁ c₂ w).Plays) {t : ℕ} (ht : (π t).val = stStart) :
    ∃ cell : PlayCell k M.numQ,
      cell.addr < 2 ^ rosnerAddrBits c₁ c₂ w.length ∧
      (∀ p < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length),
        (π (t + p)).val = encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) cell p) ∧
      ((π (t + rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))).val = stStart ∨
       (π (t + rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))).val =
         stEnd k (rosnerAddrBits c₁ c₂ w.length) M.numQ) := by
  let m := rosnerAddrBits c₁ c₂ w.length
  have hm4 : 4 ≤ m := rosnerAddrBits_ge_four c₁ c₂ w.length
  have hedge := fun i => (rosnerArena M c₁ c₂ w).mem_Plays_edge hπ i
  have haddr : ∀ r < m, ∃ az b : Bool, (π (t + (1 + r))).val = stAddr r az b ∧
      (az = true ↔ ∀ j ≤ r, ∃ az', (π (t + (1 + j))).val = stAddr j az' false) := by
    intro r
    induction r with
    | zero =>
      intro hr0
      have h0 : π t = ⟨stStart, stStart_lt _ _ _⟩ := Fin.ext ht
      have he0 := (rosnerArena_edges_start M c₁ c₂ w (π (t + 1))).mp (h0 ▸ hedge t)
      rcases he0 with hF | hT
      · refine ⟨true, false, hF, ⟨fun _ j hj => ?_, fun _ => rfl⟩⟩
        have hj0 : j = 0 := by omega
        subst hj0; exact ⟨true, hF⟩
      · refine ⟨false, true, hT, ⟨fun h => Bool.noConfusion h, fun hall => ?_⟩⟩
        obtain ⟨az', haz'⟩ := hall 0 le_rfl
        rw [hT] at haz'; cases az' <;> simp [stAddr_eq, b2n_eq] at haz'
    | succ r ih =>
      intro hr1
      obtain ⟨az, b, hprev, haz_iff⟩ := ih (by omega)
      have hpr : π (t + (1 + r)) = ⟨stAddr r az b, stAddr_lt _ _ _ (by omega) az b⟩ :=
        Fin.ext hprev
      have he := (rosnerArena_edges_addr M c₁ c₂ w (by omega) az b (π (t + (1 + r) + 1))).mp
        (hpr ▸ hedge (t + (1 + r)))
      have hlt' : r + 1 < rosnerAddrBits c₁ c₂ w.length := hr1
      simp only [hlt', ↓reduceIte] at he
      rw [show t + (1 + (r + 1)) = t + (1 + r) + 1 by omega]
      rcases he with hF | hT
      · refine ⟨az, false, hF, ⟨fun haz j hj => ?_, fun hall => ?_⟩⟩
        · by_cases hjr : j ≤ r
          · exact haz_iff.mp haz j hjr
          · have hjeq : j = r + 1 := by omega
            subst hjeq
            exact ⟨az, by rwa [show t + (1 + (r + 1)) = t + (1 + r) + 1 by omega]⟩
        · exact haz_iff.mpr fun j hj => hall j (by omega)
      · refine ⟨false, true, hT, ⟨fun h => Bool.noConfusion h, fun hall => ?_⟩⟩
        obtain ⟨az', haz'⟩ := hall (r + 1) le_rfl
        rw [show t + (1 + (r + 1)) = t + (1 + r) + 1 by omega, hT] at haz'
        cases az' <;> simp [stAddr_eq, b2n_eq] at haz'
  choose azF bitF hAddrEq hAzIff using haddr
  let addr := bitsToNat m fun r => if hr : r < m then bitF r hr else false
  have haddr_spec := bitsToNat_lt_and_testBit m fun r => if hr : r < m then bitF r hr else false
  have hbitEq : ∀ r (hr : r < m), addr.testBit r = bitF r hr := by
    intro r hr; simpa [hr] using haddr_spec.2 r hr
  have hazEq : ∀ r (hr : r < m), azF r hr = decide (∀ j ≤ r, addr.testBit j = false) := by
    intro r hr
    apply Bool.eq_iff_iff.mpr
    rw [hAzIff r hr, decide_eq_true_eq]
    constructor
    · intro hall j hj
      obtain ⟨az', haz'⟩ := hall j hj
      have hjlt : j < m := by omega
      rw [hAddrEq j hjlt] at haz'
      rw [hbitEq j hjlt]
      cases haz : azF j hjlt <;> cases hbf : bitF j hjlt <;> cases az' <;>
        simp [haz, hbf, stAddr_eq, b2n_eq] at haz' ⊢; omega
    · intro hall j hj
      refine ⟨azF j (by omega), ?_⟩
      rw [hAddrEq j (by omega)]
      have hbf : bitF j (by omega) = false := by rw [← hbitEq j (by omega)]; exact hall j hj
      rw [hbf]
  have hlastAddr : π (t + m) =
      ⟨stAddr (m - 1) (azF (m - 1) (by omega)) (bitF (m - 1) (by omega)),
        stAddr_lt _ _ _ (by omega) _ _⟩ := by
    apply Fin.ext
    rw [show t + m = t + (1 + (m - 1)) by omega]
    exact hAddrEq (m - 1) (by omega)
  have hctrlE := (rosnerArena_edges_addr M c₁ c₂ w (by omega) _ _ (π (t + m + 1))).mp
    (hlastAddr ▸ hedge (t + m))
  have hnotlt : ¬ (m - 1 + 1 < rosnerAddrBits c₁ c₂ w.length) := by omega
  simp only [hnotlt, ↓reduceIte] at hctrlE
  obtain ⟨qVal, hqLt, hctrlVal⟩ := hctrlE
  have hazLast : azF (m - 1) (by omega) = decide (addr % 2 ^ m = 0) := by
    rw [hazEq (m - 1) (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, mod_two_pow_eq_zero_iff_testBit]
    exact ⟨fun h r hr => h r (by omega), fun h r hr => h r (by omega)⟩
  rw [hazLast] at hctrlVal
  have hctrlF : π (t + (m + 1)) =
      ⟨stCtrl m M.numQ (decide (addr % 2 ^ m = 0)) qVal, stCtrl_lt _ _ _ _ hqLt⟩ := by
    apply Fin.ext; rw [show t + (m + 1) = t + m + 1 by omega]; exact hctrlVal
  obtain ⟨br, hbrVal⟩ := (rosnerArena_edges_ctrl M c₁ c₂ w _ hqLt (π (t + (m + 1) + 1))).mp
    (hctrlF ▸ hedge (t + (m + 1)))
  have hbrF : π (t + (m + 2)) = ⟨stBranch m M.numQ br, stBranch_lt _ _ _ br⟩ := by
    apply Fin.ext; rw [show t + (m + 2) = t + (m + 1) + 1 by omega]; exact hbrVal
  obtain ⟨oVal, hoLt, hoVal⟩ := (rosnerArena_edges_branch M c₁ c₂ w br (π (t + (m + 2) + 1))).mp
    (hbrF ▸ hedge (t + (m + 2)))
  have hoF : π (t + (m + 3)) = ⟨stOut m M.numQ oVal, stOut_lt _ _ _ hoLt⟩ := by
    apply Fin.ext; rw [show t + (m + 3) = t + (m + 2) + 1 by omega]; exact hoVal
  obtain ⟨inS, hinSLt, inH, hinVal⟩ :=
    (rosnerArena_edges_out M c₁ c₂ w hoLt (π (t + (m + 3) + 1))).mp (hoF ▸ hedge (t + (m + 3)))
  have hinF : π (t + (m + 4)) = ⟨stInCell m M.numQ inS inH, stInCell_lt _ _ _ hinSLt inH⟩ := by
    apply Fin.ext; rw [show t + (m + 4) = t + (m + 3) + 1 by omega]; exact hinVal
  have hwork : ∀ j < k, ∃ s < 3, ∃ hd : Bool,
      (π (t + (m + 5 + j))).val = stWorkCell m M.numQ j s hd := by
    intro j
    induction j with
    | zero =>
      intro hk0
      have he := (rosnerArena_edges_inCell M c₁ c₂ w hinSLt inH (π (t + (m + 4) + 1))).mp
        (hinF ▸ hedge (t + (m + 4)))
      simp only [show k ≠ 0 by omega, ↓reduceIte] at he
      rwa [show t + (m + 5 + 0) = t + (m + 4) + 1 by omega]
    | succ j ih =>
      intro hj1
      obtain ⟨s, hs, hd, hprev⟩ := ih (by omega)
      have hpr : π (t + (m + 5 + j)) =
          ⟨stWorkCell m M.numQ j s hd, stWorkCell_lt _ _ _ (by omega) hs hd⟩ := Fin.ext hprev
      have he := (rosnerArena_edges_workCell M c₁ c₂ w (by omega) hs hd
          (π (t + (m + 5 + j) + 1))).mp (hpr ▸ hedge (t + (m + 5 + j)))
      simp only [hj1, ↓reduceIte] at he
      rwa [show t + (m + 5 + (j + 1)) = t + (m + 5 + j) + 1 by omega]
  choose wSF wSLt wHF hWorkEq using hwork
  have hheadInEx : ∃ s < 3, (π (t + (m + 5 + k))).val = stHeadIn k m M.numQ s := by
    by_cases hk0 : k = 0
    · subst hk0
      have he := (rosnerArena_edges_inCell M c₁ c₂ w hinSLt inH (π (t + (m + 4) + 1))).mp
        (hinF ▸ hedge (t + (m + 4)))
      simp only [↓reduceIte] at he
      rwa [show t + (m + 5 + 0) = t + (m + 4) + 1 by omega]
    · have hpr : π (t + (m + 5 + (k - 1))) =
          ⟨stWorkCell m M.numQ (k - 1) (wSF (k - 1) (by omega)) (wHF (k - 1) (by omega)),
            stWorkCell_lt _ _ _ (by omega) (wSLt (k - 1) (by omega)) _⟩ :=
        Fin.ext (hWorkEq (k - 1) (by omega))
      have he := (rosnerArena_edges_workCell M c₁ c₂ w (by omega) (wSLt (k - 1) (by omega)) _
          (π (t + (m + 5 + (k - 1)) + 1))).mp (hpr ▸ hedge (t + (m + 5 + (k - 1))))
      have hnl : ¬ (k - 1 + 1 < k) := by omega
      simp only [hnl, ↓reduceIte] at he
      rwa [show t + (m + 5 + k) = t + (m + 5 + (k - 1)) + 1 by omega]
  obtain ⟨hInVal, hInLt, hInEq⟩ := hheadInEx
  have hInF : π (t + (m + 5 + k)) = ⟨stHeadIn k m M.numQ hInVal, stHeadIn_lt _ _ _ hInLt⟩ :=
    Fin.ext hInEq
  have hheadWork : ∀ j < k, ∃ s < 3, (π (t + (m + 6 + k + j))).val = stHeadWork k m M.numQ j s := by
    intro j
    induction j with
    | zero =>
      intro hk0
      have he := (rosnerArena_edges_headIn M c₁ c₂ w hInLt (π (t + (m + 5 + k) + 1))).mp
        (hInF ▸ hedge (t + (m + 5 + k)))
      simp only [show k ≠ 0 by omega, ↓reduceIte] at he
      rwa [show t + (m + 6 + k + 0) = t + (m + 5 + k) + 1 by omega]
    | succ j ih =>
      intro hj1
      obtain ⟨s, hs, hprev⟩ := ih (by omega)
      have hpr : π (t + (m + 6 + k + j)) =
          ⟨stHeadWork k m M.numQ j s, stHeadWork_lt _ _ _ (by omega) hs⟩ := Fin.ext hprev
      have he := (rosnerArena_edges_headWork M c₁ c₂ w (by omega) hs
          (π (t + (m + 6 + k + j) + 1))).mp (hpr ▸ hedge (t + (m + 6 + k + j)))
      simp only [hj1, ↓reduceIte] at he
      rwa [show t + (m + 6 + k + (j + 1)) = t + (m + 6 + k + j) + 1 by omega]
  choose hWSF hWSLt hHWEq using hheadWork
  have hnextStartOrEnd : (π (t + rosnerPeriod k m)).val = stStart ∨
      (π (t + rosnerPeriod k m)).val = stEnd k m M.numQ := by
    by_cases hk0 : k = 0
    · subst hk0
      have he := (rosnerArena_edges_headIn M c₁ c₂ w hInLt (π (t + (m + 5 + 0) + 1))).mp
        (hInF ▸ hedge (t + (m + 5 + 0)))
      simp only [↓reduceIte] at he
      rwa [show t + rosnerPeriod 0 m = t + (m + 5 + 0) + 1 by simp only [rosnerPeriod_eq]; omega]
    · have hpr : π (t + (m + 6 + k + (k - 1))) =
          ⟨stHeadWork k m M.numQ (k - 1) (hWSF (k - 1) (by omega)),
            stHeadWork_lt _ _ _ (by omega) (hWSLt (k - 1) (by omega))⟩ :=
        Fin.ext (hHWEq (k - 1) (by omega))
      have he := (rosnerArena_edges_headWork M c₁ c₂ w (by omega) (hWSLt (k - 1) (by omega))
          (π (t + (m + 6 + k + (k - 1)) + 1))).mp (hpr ▸ hedge (t + (m + 6 + k + (k - 1))))
      have hnl : ¬ (k - 1 + 1 < k) := by omega
      simp only [hnl, ↓reduceIte] at he
      rwa [show t + rosnerPeriod k m =
        t + (m + 6 + k + (k - 1)) + 1 by simp only [rosnerPeriod_eq]; omega]
  let cell : PlayCell k M.numQ :=
    ⟨addr, ⟨qVal, hqLt⟩, br, ⟨oVal, hoLt⟩, ⟨inS, hinSLt⟩, inH,
      fun j => ⟨wSF j.val j.isLt, wSLt j.val j.isLt⟩, fun j => wHF j.val j.isLt,
      ⟨hInVal, hInLt⟩, fun j => ⟨hWSF j.val j.isLt, hWSLt j.val j.isLt⟩⟩
  refine ⟨cell, haddr_spec.1, fun p hp => ?_, hnextStartOrEnd⟩
  change (π (t + p)).val = encodeCellPhase m cell p
  dsimp only [encodeCellPhase]
  by_cases h0 : p = 0
  · subst h0; simp [ht]
  · rw [ite_eq_right h0]
    by_cases h1 : p ≤ m
    · rw [ite_eq_left h1]
      have hpm : p - 1 < m := by omega
      have h1eq : (π (t + p)).val = stAddr (p - 1) (azF (p - 1) hpm) (bitF (p - 1) hpm) := by
        rw [show t + p = t + (1 + (p - 1)) by omega]
        exact hAddrEq (p - 1) hpm
      rw [h1eq, hazEq (p - 1) hpm, ← hbitEq (p - 1) hpm]
    · rw [ite_eq_right h1]
      by_cases h2 : p = m + 1
      · rw [ite_eq_left h2, h2]; exact congrArg Fin.val hctrlF
      · rw [ite_eq_right h2]
        by_cases h3 : p = m + 2
        · rw [ite_eq_left h3, h3]; exact congrArg Fin.val hbrF
        · rw [ite_eq_right h3]
          by_cases h4 : p = m + 3
          · rw [ite_eq_left h4, h4]; exact congrArg Fin.val hoF
          · rw [ite_eq_right h4]
            by_cases h5 : p = m + 4
            · rw [ite_eq_left h5, h5]; exact congrArg Fin.val hinF
            · rw [ite_eq_right h5]
              by_cases h6 : p < m + 5 + k
              · rw [ite_eq_left h6]
                have h7 : p - (m + 5) < k := by omega
                rw [dite_eq_left h7, show t + p = t + (m + 5 + (p - (m + 5))) by omega]
                exact hWorkEq (p - (m + 5)) h7
              · rw [ite_eq_right h6]
                by_cases h8 : p = m + 5 + k
                · rw [ite_eq_left h8, h8]; exact hInEq
                · rw [ite_eq_right h8]
                  have h9 : p - (m + 6 + k) < k := by simp only [rosnerPeriod_eq] at hp; omega
                  rw [dite_eq_left h9, show t + p = t + (m + 6 + k + (p - (m + 6 + k))) by omega]
                  exact hHWEq (p - (m + 6 + k)) h9

/-- Once a play reaches `stEnd` at tick `tEnd`, it follows `encodeEndPhase` forever for a unique
target address `aStar < 2 ^ m`. -/
theorem rosner_play_end_suffix
    {π : ℕ → Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))}
    (hπ : π ∈ (rosnerArena M c₁ c₂ w).Plays) {tEnd : ℕ}
    (htEnd : (π tEnd).val = stEnd k (rosnerAddrBits c₁ c₂ w.length) M.numQ) :
    ∃ aStar < 2 ^ rosnerAddrBits c₁ c₂ w.length,
      ∀ d : ℕ, (π (tEnd + d)).val =
        encodeEndPhase k M.numQ (rosnerAddrBits c₁ c₂ w.length) aStar d := by
  let m := rosnerAddrBits c₁ c₂ w.length
  have hm4 : 4 ≤ m := rosnerAddrBits_ge_four c₁ c₂ w.length
  have hedge := fun i => (rosnerArena M c₁ c₂ w).mem_Plays_edge hπ i
  have htarg : ∀ r < m, ∃ b : Bool, (π (tEnd + (1 + r))).val = stTarget k m M.numQ r b := by
    intro r
    induction r with
    | zero =>
      intro _
      have h0 : π tEnd = ⟨stEnd k m M.numQ, stEnd_lt _ _ _⟩ := Fin.ext htEnd
      have he := (rosnerArena_edges_end M c₁ c₂ w (π (tEnd + 1))).mp (h0 ▸ hedge tEnd)
      rcases he with hF | hT
      · exact ⟨false, hF⟩
      · exact ⟨true, hT⟩
    | succ r ih =>
      intro hr1
      obtain ⟨b, hb⟩ := ih (by omega)
      have hpr : π (tEnd + (1 + r)) = ⟨stTarget k m M.numQ r b, stTarget_lt _ _ _ (by omega) b⟩ :=
        Fin.ext hb
      have he := (rosnerArena_edges_target M c₁ c₂ w (by omega) b (π (tEnd + (1 + r) + 1))).mp
        (hpr ▸ hedge (tEnd + (1 + r)))
      have hr1' : r + 1 < rosnerAddrBits c₁ c₂ w.length := hr1
      simp only [hr1', ↓reduceIte] at he
      rw [show tEnd + (1 + (r + 1)) = tEnd + (1 + r) + 1 by omega]
      rcases he with hF | hT
      · exact ⟨false, hF⟩
      · exact ⟨true, hT⟩
  choose tbit htbit using htarg
  let aStar := bitsToNat m fun r => if hr : r < m then tbit r hr else false
  have haspec := bitsToNat_lt_and_testBit m fun r => if hr : r < m then tbit r hr else false
  have hsink : ∀ e : ℕ, (π (tEnd + (m + 1) + e)).val = stSink k m M.numQ := by
    intro e
    induction e with
    | zero =>
      have hpr : π (tEnd + m) =
          ⟨stTarget k m M.numQ (m - 1) (tbit (m - 1) (by omega)), stTarget_lt _ _ _ (by omega) _⟩ :=
        Fin.ext (by rw [show tEnd + m =
          tEnd + (1 + (m - 1)) by omega]; exact htbit (m - 1) (by omega))
      have he := (rosnerArena_edges_target M c₁ c₂ w (by omega) _ (π (tEnd + m + 1))).mp
        (hpr ▸ hedge (tEnd + m))
      have hnl : ¬ (m - 1 + 1 < rosnerAddrBits c₁ c₂ w.length) := by omega
      simp only [hnl, ↓reduceIte] at he
      rwa [show tEnd + (m + 1) + 0 = tEnd + m + 1 by omega]
    | succ e ih =>
      have hpr : π (tEnd + (m + 1) + e) = ⟨stSink k m M.numQ, stSink_lt _ _ _⟩ := Fin.ext ih
      exact (rosnerArena_edges_sink M c₁ c₂ w _).mp (hpr ▸ hedge (tEnd + (m + 1) + e))
  refine ⟨aStar, haspec.1, fun d => ?_⟩
  dsimp only [encodeEndPhase]
  split_ifs with h0 h1
  · subst h0; simpa using htEnd
  · have hbt : aStar.testBit (d - 1) = tbit (d - 1) (by omega) := by
      simpa [show d - 1 < m by omega] using haspec.2 (d - 1) (by omega)
    rw [hbt, show tEnd + d = tEnd + (1 + (d - 1)) by omega]
    exact htbit (d - 1) (by omega)
  · rw [show tEnd + d = tEnd + (m + 1) + (d - (m + 1)) by omega]
    exact hsink (d - (m + 1))

/-! ### Complete Play Decomposition Under `◇ apEnd` and LTL Formula Evaluation -/

/-- Exact label checks on `encodeCellPhase` and `encodeEndPhase`. -/
theorem encodeCellPhase_ne_start_of_pos {k numQ : ℕ} (m : ℕ) (cell : PlayCell k numQ) {p : ℕ}
    (hp0 : 0 < p) (hp : p < rosnerPeriod k m) : encodeCellPhase m cell p ≠ stStart := by
  dsimp only [encodeCellPhase]
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  · omega
  · simp only [stAddr_eq, stStart_eq, b2n_eq]; omega
  · simp only [stCtrl_eq, offCtrl_eq, stStart_eq, b2n_eq]; omega
  · simp only [stBranch_eq, offBranch_eq, offCtrl_eq, stStart_eq, b2n_eq]; omega
  · simp only [stOut_eq, offOut_eq, offBranch_eq, offCtrl_eq, stStart_eq]; omega
  · simp only [stInCell_eq, offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq, stStart_eq,
    b2n_eq]; omega
  · simp only [stWorkCell_eq, offWorkCell_eq, offInCell_eq, offOut_eq, offBranch_eq, offCtrl_eq,
    stStart_eq, b2n_eq]; omega
  · omega
  · simp only [stHeadIn_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq, offOut_eq, offBranch_eq,
    offCtrl_eq, stStart_eq]; omega
  · simp only [stHeadWork_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq, offOut_eq,
    offBranch_eq, offCtrl_eq, stStart_eq]; omega
  · simp only [rosnerPeriod_eq] at hp; omega

theorem encodeCellPhase_ne_end {k numQ : ℕ} (m : ℕ) (cell : PlayCell k numQ) {p : ℕ}
    (hp : p < rosnerPeriod k m) : encodeCellPhase m cell p ≠ stEnd k m numQ := by
  have h1 := cell.q.isLt
  have h2 := cell.out.isLt
  have h3 := cell.inSym.isLt
  have h4 := cell.hIn.isLt
  dsimp only [encodeCellPhase]
  split_ifs with h0 h1' h2' h3' h4' h5' h6' h7' h8' h9'
  · simp only [stStart_eq, stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
    offInCell_eq, offOut_eq,
      offBranch_eq, offCtrl_eq]; omega
  · simp only [stAddr_eq, stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
    offInCell_eq, offOut_eq,
      offBranch_eq, offCtrl_eq, b2n_eq]; cases decide (∀ j ≤ p - 1, cell.addr.testBit j = false) <;>
        cases cell.addr.testBit (p - 1) <;> simp <;> omega
  · simp only [stCtrl_eq, stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
    offInCell_eq, offOut_eq,
      offBranch_eq, offCtrl_eq, b2n_eq]; cases decide (cell.addr % 2 ^ m = 0) <;> simp <;> omega
  · simp only [stBranch_eq, stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
    offInCell_eq, offOut_eq,
      offBranch_eq, offCtrl_eq, b2n_eq]; cases cell.br <;> simp <;> omega
  · simp only [stOut_eq, stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
    offInCell_eq, offOut_eq,
      offBranch_eq, offCtrl_eq]; omega
  · simp only [stInCell_eq, stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
    offInCell_eq, offOut_eq,
      offBranch_eq, offCtrl_eq, b2n_eq]; cases cell.inHead <;> simp <;> omega
  · have hw := (cell.wSym ⟨p - (m + 5), h7'⟩).isLt
    simp only [stWorkCell_eq, stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
      offInCell_eq, offOut_eq,
      offBranch_eq, offCtrl_eq, b2n_eq]; cases cell.wHead _ <;> simp <;> omega
  · omega
  · simp only [stHeadIn_eq, stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
    offInCell_eq, offOut_eq,
      offBranch_eq, offCtrl_eq]; omega
  · have hhw := (cell.hW ⟨p - (m + 6 + k), h9'⟩).isLt
    simp only [stHeadWork_eq, stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
      offInCell_eq, offOut_eq,
      offBranch_eq, offCtrl_eq]; omega
  · simp only [rosnerPeriod_eq] at hp; omega

theorem encodeEndPhase_ne_start (k numQ m aStar d : ℕ) :
    encodeEndPhase k numQ m aStar d ≠ stStart := by
  dsimp only [encodeEndPhase]
  split_ifs
  · simp only [stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq,
    offOut_eq, offBranch_eq,
      offCtrl_eq, stStart_eq]; omega
  · simp only [stTarget_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq,
    offOut_eq, offBranch_eq,
      offCtrl_eq, stStart_eq, b2n_eq]; omega
  · simp only [stSink_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq,
    offOut_eq, offBranch_eq,
      offCtrl_eq, stStart_eq]; omega

theorem encodeEndPhase_ne_end_of_pos (k numQ m aStar : ℕ) {d : ℕ} (hd : 0 < d) :
    encodeEndPhase k numQ m aStar d ≠ stEnd k m numQ := by
  dsimp only [encodeEndPhase]
  split_ifs with h0 h1
  · omega
  · simp only [stTarget_eq, stEnd_eq, b2n_eq]; omega
  · simp only [stSink_eq, stEnd_eq]; omega

theorem mem_label_apStart_iff
    (s : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    apStart ∈ (rosnerArena M c₁ c₂ w).label s ↔ s.val = stStart := by
  let m := rosnerAddrBits c₁ c₂ w.length
  rw [rosnerArena_label_iff]
  change apStart ∈ (rosnerLabels k M.numQ m).getD s.val [] ↔ s.val = stStart
  have hL := rosnerLabels_getD_eq k M.numQ m
  constructor
  · intro hmem
    by_contra hne
    have hlt : s.val < 6 * m + 2 * M.numQ + 9 * k + 19 :=
      rosnerNumStates_eq k M.numQ m ▸ s.isLt
    have hcases : (∃ r < m, ∃ az b, s.val = stAddr r az b) ∨
        (∃ az, ∃ q < M.numQ + 1, s.val = stCtrl m M.numQ az q) ∨
        (∃ b, s.val = stBranch m M.numQ b) ∨
        (∃ o < 3, s.val = stOut m M.numQ o) ∨
        (∃ sy < 3, ∃ hd, s.val = stInCell m M.numQ sy hd) ∨
        (∃ j < k, ∃ sy < 3, ∃ hd, s.val = stWorkCell m M.numQ j sy hd) ∨
        (∃ sy < 3, s.val = stHeadIn k m M.numQ sy) ∨
        (∃ j < k, ∃ sy < 3, s.val = stHeadWork k m M.numQ j sy) ∨
        s.val = stEnd k m M.numQ ∨
        (∃ r < m, ∃ b, s.val = stTarget k m M.numQ r b) ∨
        s.val = stSink k m M.numQ := by
      by_cases c1 : s.val < offCtrl m
      · left; set t := s.val - 1
        refine ⟨t / 4, by simp only [offCtrl_eq, stStart_eq] at *; omega,
          decide ((t % 4) / 2 = 1), decide (t % 2 = 1), ?_⟩
        simp only [stAddr_eq, stStart_eq, b2n_eq, decide_eq_true_eq] at *; split_ifs <;> omega
      · by_cases c2 : s.val < offBranch m M.numQ
        · right; left; set t := s.val - offCtrl m
          by_cases ct : t < M.numQ + 1
          · exact ⟨false, t, ct, by simp [stCtrl_eq, b2n_eq]; omega⟩
          · exact ⟨true, t - (M.numQ + 1), by simp only [offBranch_eq] at c2; omega,
              by simp [stCtrl_eq, b2n_eq]; omega⟩
        · by_cases c3 : s.val < offOut m M.numQ
          · right; right; left
            refine ⟨decide (s.val = offBranch m M.numQ + 1), ?_⟩
            simp only [stBranch_eq, offOut_eq, b2n_eq,
              decide_eq_true_eq] at c2 c3 ⊢; split_ifs <;> omega
          · by_cases c4 : s.val < offInCell m M.numQ
            · right; right; right; left
              exact ⟨s.val - offOut m M.numQ, by simp only [offInCell_eq] at c4; omega,
                by simp only [stOut_eq]; omega⟩
            · by_cases c5 : s.val < offWorkCell m M.numQ
              · right; right; right; right; left
                set t := s.val - offInCell m M.numQ
                refine ⟨t / 2, by simp only [offWorkCell_eq] at c5; omega, decide (t % 2 = 1), ?_⟩
                simp only [stInCell_eq, b2n_eq, decide_eq_true_eq]; split_ifs <;> omega
              · by_cases c6 : s.val < offHeadIn k m M.numQ
                · right; right; right; right; right; left
                  set t := s.val - offWorkCell m M.numQ
                  refine ⟨t / 6, by simp only [offHeadIn_eq] at c6; omega, (t % 6) / 2, by omega,
                    decide (t % 2 = 1), ?_⟩
                  simp only [stWorkCell_eq, b2n_eq, decide_eq_true_eq]; split_ifs <;> omega
                · by_cases c7 : s.val < offHeadWork k m M.numQ
                  · right; right; right; right; right; right; left
                    exact ⟨s.val - offHeadIn k m M.numQ, by simp only [offHeadWork_eq] at c7; omega,
                      by simp only [stHeadIn_eq]; omega⟩
                  · by_cases c8 : s.val < offEnd k m M.numQ
                    · right; right; right; right; right; right; right; left
                      set t := s.val - offHeadWork k m M.numQ
                      exact ⟨t / 3, by simp only [offEnd_eq] at c8; omega, t % 3, by omega,
                        by simp only [stHeadWork_eq]; omega⟩
                    · by_cases c9 : s.val = offEnd k m M.numQ
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                          (Or.inl c9))))))))
                      · by_cases c10 : s.val < stSink k m M.numQ
                        · right; right; right; right; right; right; right; right; right; left
                          set t := s.val - (offEnd k m M.numQ + 1)
                          refine ⟨t / 2, by simp only [stSink_eq] at c10; omega, decide (t % 2 =
                            1), ?_⟩
                          simp only [stTarget_eq, b2n_eq, decide_eq_true_eq]; split_ifs <;> omega
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                            (Or.inr (Or.inr (by
                              simp only [stSink_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq,
                                offWorkCell_eq, offInCell_eq,
                                offOut_eq, offBranch_eq, offCtrl_eq] at c10 hlt ⊢; omega))))))))))
    rcases hcases with ⟨r, hr, az, b, h⟩ | ⟨az, q, hq, h⟩ | ⟨b, h⟩ | ⟨o, ho, h⟩ |
        ⟨sy, hsy, hd, h⟩ | ⟨j, hj, sy, hsy, hd, h⟩ | ⟨sy, hsy, h⟩ | ⟨j, hj, sy, hsy, h⟩ |
        h | ⟨r, hr, b, h⟩ | h
    · rw [h, hL.2.1 r hr az b] at hmem; cases b <;> simp [apStart_eq, apBit1_eq] at hmem
    · rw [h, hL.2.2.1 az q hq] at hmem; cases az <;> simp [apStart_eq, apQ_eq,
      apAddr0_eq] at hmem <;> omega
    · rw [h, hL.2.2.2.1 b] at hmem; cases b <;> simp [apStart_eq, apBranch1_eq] at hmem
    · rw [h, hL.2.2.2.2.1 o ho] at hmem; simp [apStart_eq, apOut_eq] at hmem; omega
    · rw [h, hL.2.2.2.2.2.1 sy hsy hd] at hmem
      cases hd <;> simp [apStart_eq, apSym_eq, apHead_eq] at hmem <;> omega
    · rw [h, hL.2.2.2.2.2.2.1 j hj sy hsy hd] at hmem
      cases hd <;> simp [apStart_eq, apSym_eq, apHead_eq] at hmem <;> omega
    · rw [h, hL.2.2.2.2.2.2.2.1 sy hsy] at hmem; simp [apStart_eq, apSym_eq] at hmem; omega
    · rw [h, hL.2.2.2.2.2.2.2.2.1 j hj sy hsy] at hmem; simp [apStart_eq, apSym_eq] at hmem; omega
    · rw [h, hL.2.2.2.2.2.2.2.2.2.1] at hmem; simp [apStart_eq, apEnd_eq] at hmem
    · rw [h, hL.2.2.2.2.2.2.2.2.2.2.1 r hr b] at hmem; cases b <;> simp [apStart_eq,
      apBit1_eq] at hmem
    · rw [h, hL.2.2.2.2.2.2.2.2.2.2.2] at hmem; simp at hmem
  · intro h; rw [h, hL.1]; simp

theorem mem_label_apEnd_iff
    (s : Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))) :
    apEnd ∈ (rosnerArena M c₁ c₂ w).label s ↔
      s.val = stEnd k (rosnerAddrBits c₁ c₂ w.length) M.numQ := by
  let m := rosnerAddrBits c₁ c₂ w.length
  rw [rosnerArena_label_iff]
  change apEnd ∈ (rosnerLabels k M.numQ m).getD s.val [] ↔ s.val = stEnd k m M.numQ
  have hL := rosnerLabels_getD_eq k M.numQ m
  constructor
  · intro hmem
    by_contra hne
    have hlt : s.val < 6 * m + 2 * M.numQ + 9 * k + 19 :=
      rosnerNumStates_eq k M.numQ m ▸ s.isLt
    by_cases c0 : s.val = 0
    · rw [show s.val = stStart from c0, hL.1] at hmem; simp [apEnd_eq, apStart_eq] at hmem
    · by_cases c1 : s.val < offCtrl m
      · set t := s.val - 1
        have h : s.val = stAddr (t / 4) (decide ((t % 4) / 2 = 1)) (decide (t % 2 = 1)) := by
          simp only [stAddr_eq, b2n_eq, decide_eq_true_eq]; split_ifs <;> omega
        rw [h, hL.2.1 (t / 4) (by simp only [offCtrl_eq] at c1; omega)] at hmem
        split_ifs at hmem <;> simp [apEnd_eq, apBit1_eq] at hmem
      · by_cases c2 : s.val < offBranch m M.numQ
        · set t := s.val - offCtrl m
          by_cases ct : t < M.numQ + 1
          · rw [show s.val = stCtrl m M.numQ false t by simp [stCtrl_eq, b2n_eq]; omega,
              hL.2.2.1 false t ct] at hmem
            simp [apEnd_eq, apQ_eq] at hmem; omega
          · rw [show s.val =
            stCtrl m M.numQ true (t - (M.numQ + 1)) by simp [stCtrl_eq, b2n_eq]; omega,
              hL.2.2.1 true _ (by simp only [offBranch_eq] at c2; omega)] at hmem
            simp [apEnd_eq, apQ_eq, apAddr0_eq] at hmem; omega
        · by_cases c3 : s.val < offOut m M.numQ
          · have h : s.val = stBranch m M.numQ (decide (s.val = offBranch m M.numQ + 1)) := by
              simp only [stBranch_eq, offOut_eq, b2n_eq,
                decide_eq_true_eq] at c2 c3 ⊢; split_ifs <;> omega
            rw [h, hL.2.2.2.1] at hmem
            split_ifs at hmem <;> simp [apEnd_eq, apBranch1_eq] at hmem
          · by_cases c4 : s.val < offInCell m M.numQ
            · rw [show s.val =
              stOut m M.numQ (s.val - offOut m M.numQ) by simp only [stOut_eq]; omega,
                hL.2.2.2.2.1 _ (by simp only [offInCell_eq] at c4; omega)] at hmem
              simp [apEnd_eq, apOut_eq] at hmem; omega
            · by_cases c5 : s.val < offWorkCell m M.numQ
              · set t := s.val - offInCell m M.numQ
                have h : s.val = stInCell m M.numQ (t / 2) (decide (t % 2 = 1)) := by
                  simp only [stInCell_eq, b2n_eq, decide_eq_true_eq]; split_ifs <;> omega
                rw [h, hL.2.2.2.2.2.1 (t / 2) (by simp only [offWorkCell_eq] at c5; omega)] at hmem
                split_ifs at hmem <;> simp [apEnd_eq, apSym_eq, apHead_eq] at hmem <;> omega
              · by_cases c6 : s.val < offHeadIn k m M.numQ
                · set t := s.val - offWorkCell m M.numQ
                  have h : s.val = stWorkCell m M.numQ (t / 6) ((t % 6) / 2)
                      (decide (t % 2 = 1)) := by
                    simp only [stWorkCell_eq, b2n_eq, decide_eq_true_eq]; split_ifs <;> omega
                  rw [h, hL.2.2.2.2.2.2.1 (t / 6) (by simp only [offHeadIn_eq] at c6; omega)
                    ((t % 6) / 2) (by omega)] at hmem
                  split_ifs at hmem <;> simp [apEnd_eq, apSym_eq, apHead_eq] at hmem <;> omega
                · by_cases c7 : s.val < offHeadWork k m M.numQ
                  · rw [show s.val = stHeadIn k m M.numQ (s.val - offHeadIn k m M.numQ) by
                        simp only [stHeadIn_eq]; omega,
                      hL.2.2.2.2.2.2.2.1 _ (by simp only [offHeadWork_eq] at c7; omega)] at hmem
                    simp [apEnd_eq, apSym_eq] at hmem; omega
                  · by_cases c8 : s.val < offEnd k m M.numQ
                    · set t := s.val - offHeadWork k m M.numQ
                      rw [show s.val = stHeadWork k m M.numQ (t / 3) (t % 3) by
                          simp only [stHeadWork_eq]; omega,
                        hL.2.2.2.2.2.2.2.2.1 (t / 3) (by simp only [offEnd_eq] at c8; omega)
                          (t % 3) (by omega)] at hmem
                      simp [apEnd_eq, apSym_eq] at hmem; omega
                    · by_cases c10 : s.val < stSink k m M.numQ
                      · set t := s.val - (offEnd k m M.numQ + 1)
                        have h : s.val = stTarget k m M.numQ (t / 2) (decide (t % 2 = 1)) := by
                          simp only [stTarget_eq, stEnd_eq, b2n_eq, decide_eq_true_eq] at hne ⊢
                          split_ifs <;> omega
                        rw [h, hL.2.2.2.2.2.2.2.2.2.2.1 (t / 2)
                          (by simp only [stSink_eq, stEnd_eq] at c10 hne; omega)] at hmem
                        split_ifs at hmem <;> simp [apEnd_eq, apBit1_eq] at hmem
                      · have hs : s.val = stSink k m M.numQ := by
                          simp only [stSink_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq,
                            offWorkCell_eq, offInCell_eq,
                            offOut_eq, offBranch_eq, offCtrl_eq] at c10 hlt ⊢; omega
                        rw [hs, hL.2.2.2.2.2.2.2.2.2.2.2] at hmem; simp at hmem
  · intro h; rw [h, hL.2.2.2.2.2.2.2.2.2.1]; simp

/-- Full decomposition of any play satisfying `◇ apEnd` into `numCells > 0` synchronous cells
followed by the `encodeEndPhase` suffix for a unique `aStar < 2 ^ m`. -/
theorem rosner_play_decomp
    {π : ℕ → Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))}
    (hπ : π ∈ (rosnerArena M c₁ c₂ w).Plays)
    (hend : LTLFormula.eval (rosnerArena M c₁ c₂ w).label π ltlEndReached) :
    ∃ (numCells : ℕ) (cells : ℕ → PlayCell k M.numQ) (aStar : ℕ),
      0 < numCells ∧
      (∀ i < numCells, (cells i).addr < 2 ^ rosnerAddrBits c₁ c₂ w.length) ∧
      aStar < 2 ^ rosnerAddrBits c₁ c₂ w.length ∧
      (∀ i < numCells, ∀ p < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length),
        (π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + p)).val =
          encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) (cells i) p) ∧
      (∀ d : ℕ, (π (numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + d)).val =
        encodeEndPhase k M.numQ (rosnerAddrBits c₁ c₂ w.length) aStar d) := by
  classical
  let m := rosnerAddrBits c₁ c₂ w.length
  let L := rosnerPeriod k m
  have hLpos : 0 < L := by simp only [L, rosnerPeriod_eq]; omega
  rw [ltlEndReached_eq, eval_ltlEventually] at hend
  obtain ⟨uEnd, huEnd⟩ := hend
  rw [LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero, mem_label_apEnd_iff] at huEnd
  -- Find the first cell index where `π (i * L) = stEnd`.
  have hwalk : ∀ n : ℕ, (∀ i < n, (π (i * L)).val = stStart) →
      (π (n * L)).val = stStart ∨ (π (n * L)).val = stEnd k m M.numQ := by
    intro n
    cases n with
    | zero =>
      intro _; left
      have h0 : π 0 = (rosnerArena M c₁ c₂ w).init := (rosnerArena M c₁ c₂ w).mem_Plays_init hπ
      rw [Nat.zero_mul, h0, rosnerArena_init_val]
    | succ n =>
      intro hall
      have hn : (π (n * L)).val = stStart := hall n (by omega)
      obtain ⟨_, _, _, hnext⟩ := rosner_play_cell M c₁ c₂ w hπ hn
      rwa [show (n + 1) * L = n * L + L by ring]
  have hexEnd : ∃ n : ℕ, (π (n * L)).val ≠ stStart := by
    by_contra hnone
    push Not at hnone
    have hcell := rosner_play_cell M c₁ c₂ w hπ (hnone (uEnd / L))
    obtain ⟨cell, _, hph, _⟩ := hcell
    have heq := hph (uEnd % L) (Nat.mod_lt uEnd hLpos)
    rw [show uEnd / L * L + uEnd % L = uEnd by rw [Nat.mul_comm]; exact Nat.div_add_mod uEnd L,
      huEnd] at heq
    exact encodeCellPhase_ne_end m cell (Nat.mod_lt uEnd hLpos) heq.symm
  let numCells := Nat.find hexEnd
  have hstartLt : ∀ i < numCells, (π (i * L)).val = stStart := by
    intro i hi; by_contra hne; exact Nat.find_min hexEnd hi hne
  have hnumNe : (π (numCells * L)).val ≠ stStart := Nat.find_spec hexEnd
  have hnumEnd : (π (numCells * L)).val = stEnd k m M.numQ :=
    (hwalk numCells hstartLt).resolve_left hnumNe
  have hnumPos : 0 < numCells := by
    by_contra hz
    have h0 : numCells = 0 := by omega
    rw [h0, Nat.zero_mul] at hnumNe
    exact hnumNe ((congrArg Fin.val ((rosnerArena M c₁ c₂ w).mem_Plays_init hπ)).trans
      (rosnerArena_init_val M c₁ c₂ w))
  have hcellF : ∀ i < numCells, ∃ cell : PlayCell k M.numQ,
      cell.addr < 2 ^ m ∧
      ∀ p < L, (π (i * L + p)).val = encodeCellPhase m cell p := by
    intro i hi
    obtain ⟨cell, ha, hp, _⟩ := rosner_play_cell M c₁ c₂ w hπ (hstartLt i hi)
    exact ⟨cell, ha, hp⟩
  let defCell : PlayCell k M.numQ :=
    ⟨0, ⟨0, Nat.succ_pos _⟩, false, 0, 0, false, fun _ => 0, fun _ => false, 0, fun _ => 0⟩
  let cells : ℕ → PlayCell k M.numQ := fun i =>
    if hi : i < numCells then Classical.choose (hcellF i hi) else defCell
  obtain ⟨aStar, haStar, hsuf⟩ := rosner_play_end_suffix M c₁ c₂ w hπ hnumEnd
  refine ⟨numCells, cells, aStar, hnumPos, ?_, haStar, ?_, hsuf⟩
  · intro i hi
    dsimp only [cells]; rw [dite_eq_left hi]
    exact (Classical.choose_spec (hcellF i hi)).1
  · intro i hi p hp
    dsimp only [cells]; rw [dite_eq_left hi]
    exact (Classical.choose_spec (hcellF i hi)).2 p hp

/-! ### Binary Increment Lemma and LTL Formula Evaluation Helpers -/

theorem testBit_succ_iff (a r : ℕ) :
    (a + 1).testBit r = ((a.testBit r) != decide (∀ j < r, a.testBit j = true)) := by
  induction r generalizing a with
  | zero =>
    simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, decide_true, Bool.bne_true,
      Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [Nat.add_mod, h]
  | succ r ih =>
    rw [Nat.testBit_succ, Nat.testBit_succ]
    by_cases ha0 : a % 2 = 0
    · have hdiv : (a + 1) / 2 = a / 2 := by omega
      have hf : ¬ (∀ j ≤ r, a.testBit j = true) := by
        intro h; have := h 0 (Nat.zero_le r)
        simp [Nat.testBit_zero, ha0] at this
      simp [hdiv, hf]
    · have ha1 : a % 2 = 1 := by omega
      have hdiv : (a + 1) / 2 = a / 2 + 1 := by omega
      have hiff : (∀ j ≤ r, a.testBit j = true) ↔ ∀ j < r, (a / 2).testBit j = true := by
        constructor
        · intro h j hj
          have := h (j + 1) (by omega)
          rwa [Nat.testBit_succ] at this
        · intro h j hj
          cases j with
          | zero => simp [Nat.testBit_zero, ha1]
          | succ j => rw [Nat.testBit_succ]; exact h j (by omega)
      rw [hdiv, ih (a / 2)]
      simp [hiff]

theorem eq_succ_mod_two_pow_iff {m a b : ℕ} (hb : b < 2 ^ m) :
    b = (a + 1) % 2 ^ m ↔
      ∀ r < m, b.testBit r = ((a.testBit r) != decide (∀ j < r, a.testBit j = true)) := by
  constructor
  · intro heq r hr
    rw [heq, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, testBit_succ_iff]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < m
    · rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, testBit_succ_iff]
      exact h r hr
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m))
            (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- Evaluate `eqConstAt` at a decomposed cell offset. -/
theorem eval_eqConstAt_of_cell
    {π : ℕ → Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))}
    {cell : PlayCell k M.numQ} {t off val : ℕ}
    (ha : cell.addr < 2 ^ rosnerAddrBits c₁ c₂ w.length)
    (hval : val < 2 ^ rosnerAddrBits c₁ c₂ w.length)
    (hcell : ∀ p < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length),
      (π (t + off + p)).val = encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) cell p) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label (LTLFormula.shift π t)
        (eqConstAt off (rosnerAddrBits c₁ c₂ w.length) val) ↔ cell.addr = val := by
  let m := rosnerAddrBits c₁ c₂ w.length
  have hm4 : 4 ≤ m := rosnerAddrBits_ge_four c₁ c₂ w.length
  have hL := rosnerLabels_getD_eq k M.numQ m
  rw [eqConstAt_eq, eval_ltlAndList]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  have hbit : ∀ r < m,
      LTLFormula.eval (rosnerArena M c₁ c₂ w).label (LTLFormula.shift π t) (bitAt off r) ↔
        cell.addr.testBit r = true := by
    intro r hr
    rw [bitAt_eq, eval_ltlNextIter, LTLFormula.eval_atom, LTLFormula.shift_apply,
      LTLFormula.shift_apply, Nat.add_zero, rosnerArena_label_iff]
    rw [show t + (off + 1 + r) = t + off + (1 + r) by omega,
      hcell (1 + r) (by simp only [rosnerPeriod_eq]; omega)]
    have hph : encodeCellPhase m cell (1 + r) =
        stAddr r (decide (∀ j ≤ r, cell.addr.testBit j = false)) (cell.addr.testBit r) := by
      dsimp only [encodeCellPhase]
      simp only [show 1 + r ≠ 0 by omega, show 1 + r ≤ m by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
    rw [hph, hL.2.1 r hr]
    cases cell.addr.testBit r <;> simp
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < m
    · have h := hall r hr
      cases hv : val.testBit r
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, LTLFormula.eval_not, hbit r hr] at h
        exact Bool.eq_false_iff.mpr h
      · simp only [hv, ↓reduceIte, hbit r hr] at h
        exact h
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) (by omega)))]
  · intro heq r hr
    cases hv : val.testBit r
    · simp only [Bool.false_eq_true, ↓reduceIte, LTLFormula.eval_not, hbit r hr, heq, hv]
      decide
    · simp only [↓reduceIte, hbit r hr, heq, hv]

/-- Evaluate `allOnesAt` at a decomposed cell offset. -/
theorem eval_allOnesAt_of_cell
    {π : ℕ → Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))}
    {cell : PlayCell k M.numQ} {t off : ℕ}
    (ha : cell.addr < 2 ^ rosnerAddrBits c₁ c₂ w.length)
    (hcell : ∀ p < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length),
      (π (t + off + p)).val = encodeCellPhase (rosnerAddrBits c₁ c₂ w.length) cell p) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label (LTLFormula.shift π t)
        (allOnesAt off (rosnerAddrBits c₁ c₂ w.length)) ↔
      cell.addr = 2 ^ rosnerAddrBits c₁ c₂ w.length - 1 := by
  let m := rosnerAddrBits c₁ c₂ w.length
  have h1 : allOnesAt off m = eqConstAt off m (2 ^ m - 1) := by
    simp only [allOnesAt_eq, eqConstAt_eq]
    congr 1
    apply List.map_congr_left
    intro r hr
    rw [List.mem_range] at hr
    simp [Nat.testBit_two_pow_sub_one, hr]
  rw [h1]
  exact eval_eqConstAt_of_cell M c₁ c₂ w ha (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos) hcell

end ArenaAPI

end Papers.arxiv_2207_09707
