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

public import Papers.arxiv_2207_09707.Complexity.HardnessSound
public import Papers.arxiv_2207_09707.Complexity.Membership
import Papers.arxiv_2207_09707.Complexity.HardnessArenaPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `2EXPTIME`-Hardness and `2EXPTIME`-Completeness of Bounded Careful Synthesis (Theorem 5)

Proves the reverse (completeness) direction of the Rosner `ASPACE(2 ^ n)` game reduction
(`rosner_complete`), establishes the exact membership equivalence
`rosnerInstance_mem_BoundedCarefulLTL_iff`, proves `2EXPTIME`-hardness
(`boundedCarefulLTL_twoExpTimeHard`), combines with `boundedCarefulLTL_mem_twoExpTime` to obtain
**Theorem 5** (`boundedCarefulLTL_twoExpTimeComplete`), and certifies non-vacuity of both
`BoundedCarefulLTL` and its complement.

## Main definitions

* `Papers.arxiv_2207_09707.univBadBranch`: refuting universal move selector on non-accepting
  `MultiTapeATM` configurations.
* `Papers.arxiv_2207_09707.rosnerEnvBadStrategy`: Environment's counter-strategy combining
  refuting universal branching with post-run mismatch address selection.

## Main results

* `Papers.arxiv_2207_09707.rosner_complete`: reverse direction of the Rosner game reduction.
* `Papers.arxiv_2207_09707.rosnerInstance_mem_BoundedCarefulLTL_iff`: exact equivalence between
  `atm.Accepts w` and `rosnerInstance (FinATMData.ofATM atm eState) c₁ c₂ w ∈ BoundedCarefulLTL`.
* `Papers.arxiv_2207_09707.boundedCarefulLTL_twoExpTimeHard`: `2EXPTIME`-hardness.
* `Papers.arxiv_2207_09707.boundedCarefulLTL_twoExpTimeComplete`: **Theorem 5**
  (`2EXPTIME`-completeness of bounded careful cooperative rational synthesis with LTL objectives).
* `Papers.arxiv_2207_09707.boundedCarefulLTL_nonempty`,
  `Papers.arxiv_2207_09707.boundedCarefulLTL_compl_nonempty`: intended-domain non-vacuity.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* A. Pnueli and R. Rosner, *On the Synthesis of a Reactive Module*, POPL 1989.
* A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*, JACM 28(1):114–133, 1981.
-/

public section

namespace Papers.arxiv_2207_09707

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM RosnerDecomp

/-! ### Prefix Determinism of `RosnerDecomp` Cells -/

private theorem prefixOf_take_eq {S : Type*} (π : ℕ → S) (N r : ℕ) :
    (Arena.prefixOf π (N + (r + 1))).take
      ((Arena.prefixOf π (N + (r + 1))).length - (r + 1)) = Arena.prefixOf π N := by
  apply List.ext_getElem
  · simp [Arena.length_prefixOf]; omega
  · intro i hi1 hi2
    rw [List.getElem_take]
    have hlt1 : i < (Arena.prefixOf π (N + (r + 1))).length := by
      rw [Arena.length_prefixOf] at hi2 ⊢; omega
    rw [Arena.getElem_prefixOf π (N + (r + 1)) i hlt1, Arena.getElem_prefixOf π N i hi2]

private theorem stepCoins_workTapePos_natAbs_lt {k : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) {w : List Bool} {S : ℕ}
    (hspace : atm.toPTM.toNTM.RunsInSpace w S) (coins : List Bool) (j : Fin k) :
    ((atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)).workTapePos j).natAbs < S := by
  obtain ⟨p, hhead, _, hlast⟩ :=
    (atm.toPTM.exists_runPath_toNTM_iff (c := atm.toPTM.toNTM.initCfg w) (n := coins.length)).mpr
      ⟨coins, rfl, rfl⟩
  have hblank : ∀ i z, p.head.workTapes i z = none := fun _ _ => by rw [hhead]; rfl
  have hpos : ∀ i, p.head.workTapePos i = 0 := fun _ => by rw [hhead]; rfl
  have hnat := (p.natAbs_lt_spaceUsedByTape hblank hpos j).1
  have hle_space : p.spaceUsedByTape j ≤ p.space := by
    unfold MultiTapeNTM.RunPath.space
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [← hlast]
  exact lt_of_lt_of_le hnat (hle_space.trans (hspace ⟨p, hhead⟩))

/-- Two `RosnerDecomp`s whose plays share the same finite prefix up to `stEnd` have the same
`numCells` and identical decoded `PlayCell`s at every cell index `i < numCells`. -/
theorem RosnerDecomp.cells_eq_of_prefix_eq {k : ℕ} {M : FinATMData k} {c₁ c₂ : ℕ} {w : List Bool}
    {π₁ π₂ : ℕ → Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))}
    (D₁ : RosnerDecomp M c₁ c₂ w π₁) (D₂ : RosnerDecomp M c₁ c₂ w π₂)
    (hpre : Arena.prefixOf π₁ (D₁.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)) =
      Arena.prefixOf π₂ (D₂.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))) :
    D₁.numCells = D₂.numCells ∧ ∀ i < D₁.numCells, D₁.cells i = D₂.cells i := by
  have hLpos : 0 < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
    simp only [rosnerPeriod_eq]; omega
  have hlen : D₁.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) =
      D₂.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
    have h := congrArg List.length hpre
    rw [Arena.length_prefixOf, Arena.length_prefixOf] at h
    omega
  have hnum : D₁.numCells = D₂.numCells := Nat.eq_of_mul_eq_mul_right hLpos hlen
  have hpt : ∀ u ≤ D₁.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length), π₁ u = π₂ u := by
    intro u hu
    have h1 : u < (Arena.prefixOf π₁
        (D₁.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))).length := by
      rw [Arena.length_prefixOf]; omega
    have h2 : u < (Arena.prefixOf π₂
        (D₂.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))).length := by
      rw [Arena.length_prefixOf, ← hlen]; omega
    have hget : (Arena.prefixOf π₁
          (D₁.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))[u]'h1 =
        (Arena.prefixOf π₂
          (D₂.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))[u]'h2 := by
      congr 1
    rwa [Arena.getElem_prefixOf, Arena.getElem_prefixOf] at hget
  refine ⟨hnum, fun i hi => ?_⟩
  have hi2 : i < D₂.numCells := hnum ▸ hi
  have hatom : ∀ p < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length), ∀ a : ℕ,
      LTLFormula.eval (rosnerArena M c₁ c₂ w).label
        (LTLFormula.shift π₁ (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
        (ltlNextIter p (.atom a)) ↔
      LTLFormula.eval (rosnerArena M c₁ c₂ w).label
        (LTLFormula.shift π₂ (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
        (ltlNextIter p (.atom a)) := by
    intro p hp a
    have hle : i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + p ≤
        D₁.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
      have h1 : (i + 1) * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) ≤
          D₁.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) :=
        Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, one_mul] at h1; omega
    simp only [eval_ltlNextIter, LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero]
    rw [hpt _ hle]
  apply PlayCell.ext
  · -- `addr`
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < rosnerAddrBits c₁ c₂ w.length
    · apply Bool.eq_iff_iff.mpr
      rw [← D₁.eval_bitAt_zero hi hr, ← D₂.eval_bitAt_zero hi2 hr]
      simpa [bitAt_eq] using hatom (1 + r) (by simp only [rosnerPeriod_eq]; omega) apBit1
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (D₁.addr_lt i hi)
          (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (D₂.addr_lt i hi2)
          (Nat.pow_le_pow_right (by decide) (by omega)))]
  · -- `q`
    apply Fin.ext
    have h := hatom (rosnerAddrBits c₁ c₂ w.length + 1) (by simp only [rosnerPeriod_eq]; omega)
      (apQ (D₂.cells i).q.val)
    rw [D₁.eval_apQ hi, D₂.eval_apQ hi2] at h
    exact h.mpr rfl
  · -- `br`
    apply Bool.eq_iff_iff.mpr
    rw [← D₁.eval_apBranch1 hi, ← D₂.eval_apBranch1 hi2]
    exact hatom (rosnerAddrBits c₁ c₂ w.length +
      2) (by simp only [rosnerPeriod_eq]; omega) apBranch1
  · -- `out`
    apply Fin.ext
    have h := hatom (rosnerAddrBits c₁ c₂ w.length + 3) (by simp only [rosnerPeriod_eq]; omega)
      (apOut (D₂.cells i).out.val)
    rw [D₁.eval_apOut hi, D₂.eval_apOut hi2] at h
    exact h.mpr rfl
  · -- `inSym`
    apply Fin.ext
    have h := hatom (rosnerAddrBits c₁ c₂ w.length + 4) (by simp only [rosnerPeriod_eq]; omega)
      (apSym (D₂.cells i).inSym.val)
    rw [D₁.eval_inSym hi, D₂.eval_inSym hi2] at h
    exact h.mpr rfl
  · -- `inHead`
    apply Bool.eq_iff_iff.mpr
    rw [← D₁.eval_inHead hi, ← D₂.eval_inHead hi2]
    exact hatom (rosnerAddrBits c₁ c₂ w.length + 4) (by simp only [rosnerPeriod_eq]; omega) apHead
  · -- `wSym`
    funext j
    apply Fin.ext
    have h := hatom (rosnerAddrBits c₁ c₂ w.length + 5 + j.val)
      (by simp only [rosnerPeriod_eq]; omega) (apSym ((D₂.cells i).wSym j).val)
    rw [D₁.eval_wSym hi j, D₂.eval_wSym hi2 j] at h
    exact h.mpr rfl
  · -- `wHead`
    funext j
    apply Bool.eq_iff_iff.mpr
    rw [← D₁.eval_wHead hi j, ← D₂.eval_wHead hi2 j]
    exact hatom (rosnerAddrBits c₁ c₂ w.length + 5 + j.val)
      (by simp only [rosnerPeriod_eq]; omega) apHead
  · -- `hIn`
    apply Fin.ext
    have h := hatom (rosnerAddrBits c₁ c₂ w.length + 5 + k)
      (by simp only [rosnerPeriod_eq]; omega) (apSym (D₂.cells i).hIn.val)
    rw [D₁.eval_hIn hi, D₂.eval_hIn hi2] at h
    exact h.mpr rfl
  · -- `hW`
    funext j
    apply Fin.ext
    have h := hatom (rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val)
      (by simp only [rosnerPeriod_eq]; omega) (apSym ((D₂.cells i).hW j).val)
    rw [D₁.eval_hW hi j, D₂.eval_hW hi2 j] at h
    exact h.mpr rfl

/-! ### Universal Refuting Branch and Challenge-Address Selection -/

/-- Refuting universal branch selector: picks `false` if `atm.next false c` is non-accepting,
otherwise picks `true`. -/
noncomputable def univBadBranch {k : ℕ} {State : Type} (atm : MultiTapeATM k Bool State)
    {w : List Bool} (c : Cfg k Bool State w) : Bool := by
  classical
  exact if ¬ ∃ n, atm.AcceptsWithin n (atm.next false c) then false else true

theorem not_acceptsWithin_univBadBranch {k : ℕ} {State : Type} (atm : MultiTapeATM k Bool State)
    {w : List Bool} {c : Cfg k Bool State w} {q : State}
    (hno : ∀ n, ¬ atm.AcceptsWithin n c) (hs : c.state = some q) (hu : atm.universal q = true) :
    ∀ n, ¬ atm.AcceptsWithin n (atm.next (univBadBranch atm c) c) := by
  classical
  dsimp only [univBadBranch]
  by_cases hf : ¬ ∃ n, atm.AcceptsWithin n (atm.next false c)
  · rw [ite_eq_left hf]
    intro n hn; exact hf ⟨n, hn⟩
  · rw [ite_eq_right hf]
    push Not at hf
    obtain ⟨n₀, hn₀⟩ := hf
    intro n₁ hn₁
    have hboth : ∀ b, atm.AcceptsWithin (max n₀ n₁) (atm.next b c) := fun b => by
      cases b
      · exact hn₀.mono (le_max_left n₀ n₁)
      · exact hn₁.mono (le_max_right n₀ n₁)
    exact hno (max n₀ n₁ + 1) ((atm.acceptsWithin_succ_of_universal hs hu).mpr hboth)

/-- Tape-field agreement between configuration `c` and decoded `cell` at address `a`. -/
private def CellTapeMatches {k numQ : ℕ} {State : Type} (c₁ c₂ : ℕ) {w : List Bool}
    (c : Cfg k Bool State w) (cell : PlayCell k numQ) (a : ℕ) : Prop :=
  cell.inSym = inTapeSym w a ∧
  cell.inHead = decide (c.inputPos.val = a) ∧
  (∀ j : Fin k, cell.wSym j =
    symToFin (c.workTapes j ((a : ℤ) - (rosnerShift c₁ c₂ w.length : ℤ)))) ∧
  (∀ j : Fin k, cell.wHead j =
    decide (c.workTapePos j = (a : ℤ) - (rosnerShift c₁ c₂ w.length : ℤ)))

/-- Full block agreement of configuration block `τ` in `D` with configuration `c`. -/
private def BlockMatches {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) (c₁ c₂ : ℕ) {w : List Bool}
    {π : ℕ → Fin (rosnerNumStates k (FinATMData.ofATM atm eState).numQ
      (rosnerAddrBits c₁ c₂ w.length))}
    (D : RosnerDecomp (FinATMData.ofATM atm eState) c₁ c₂ w π)
    (τ : ℕ) (c : Cfg k Bool State w) : Prop :=
  ∀ a < 2 ^ rosnerAddrBits c₁ c₂ w.length,
    D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length + a) =
      cfgToPlayCell eState c₁ c₂ c (D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length)).br a

/-- Existence of a tape-field mismatch at cell `a` between an honest block `τ` and block `τ + 1`
in a play whose `stEnd`-prefix equals `hPre`. -/
private def HasChallengeWitness {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) (c₁ c₂ : ℕ) (w : List Bool)
    (hPre : List (Fin (rosnerNumStates k (FinATMData.ofATM atm eState).numQ
      (rosnerAddrBits c₁ c₂ w.length)))) (a : ℕ) : Prop :=
  a < 2 ^ rosnerAddrBits c₁ c₂ w.length ∧
  ∃ (π : ℕ → Fin (rosnerNumStates k (FinATMData.ofATM atm eState).numQ
      (rosnerAddrBits c₁ c₂ w.length)))
    (D : RosnerDecomp (FinATMData.ofATM atm eState) c₁ c₂ w π) (τ : ℕ),
    hPre = Arena.prefixOf π (D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)) ∧
    (τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length + 2 ^ rosnerAddrBits c₁ c₂ w.length ≤ D.numCells ∧
    BlockMatches atm eState c₁ c₂ D τ
      (atm.toPTM.stepCoins (playCoins c₁ c₂ w.length π τ) (atm.toPTM.toNTM.initCfg w)) ∧
    ¬ CellTapeMatches c₁ c₂
      (atm.toPTM.stepCoins (playCoins c₁ c₂ w.length π (τ + 1)) (atm.toPTM.toNTM.initCfg w))
      (D.cells ((τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length + a)) a

/-- Challenge address selected by Environment after seeing prefix `hPre` up to `stEnd`. -/
private noncomputable def chooseChallengeAddr {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) (c₁ c₂ : ℕ) (w : List Bool)
    (hPre : List (Fin (rosnerNumStates k (FinATMData.ofATM atm eState).numQ
      (rosnerAddrBits c₁ c₂ w.length)))) : ℕ := by
  classical
  exact if h : ∃ a, HasChallengeWitness atm eState c₁ c₂ w hPre a then Classical.choose h else 0

private theorem chooseChallengeAddr_lt {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) (c₁ c₂ : ℕ) (w : List Bool)
    (hPre : List (Fin (rosnerNumStates k (FinATMData.ofATM atm eState).numQ
      (rosnerAddrBits c₁ c₂ w.length)))) :
    chooseChallengeAddr atm eState c₁ c₂ w hPre < 2 ^ rosnerAddrBits c₁ c₂ w.length := by
  classical
  dsimp only [chooseChallengeAddr]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact Nat.two_pow_pos _

/-! ### Environment's Refutation Strategy `rosnerEnvBadStrategy` -/

/-- Local move function for Environment (player `1`) at history `h` ending in state `s`. -/
private noncomputable def envBadMove {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) (c₁ c₂ : ℕ) (w : List Bool)
    (h : List (Fin (rosnerNumStates k (FinATMData.ofATM atm eState).numQ
      (rosnerAddrBits c₁ c₂ w.length))))
    (s : Fin (rosnerNumStates k (FinATMData.ofATM atm eState).numQ
      (rosnerAddrBits c₁ c₂ w.length))) :
    Fin (rosnerNumStates k (FinATMData.ofATM atm eState).numQ
      (rosnerAddrBits c₁ c₂ w.length)) :=
  let m := rosnerAddrBits c₁ c₂ w.length
  let nQ := (FinATMData.ofATM atm eState).numQ
  if s.val < offBranch m nQ then
    let t := (h.length - 1) / rosnerBlockTicks k c₁ c₂ w.length
    let c := atm.toPTM.stepCoins (coinsBefore c₁ c₂ w.length h t) (atm.toPTM.toNTM.initCfg w)
    ⟨stBranch m nQ (univBadBranch atm c), stBranch_lt _ _ _ _⟩
  else if s.val = stEnd k m nQ then
    let aStar := chooseChallengeAddr atm eState c₁ c₂ w h
    ⟨stTarget k m nQ 0 (aStar.testBit 0),
      stTarget_lt _ _ _ (by have := rosnerAddrBits_ge_four c₁ c₂ w.length; omega) _⟩
  else
    let r := (s.val - (offEnd k m nQ + 1)) / 2
    let hPre := h.take (h.length - (r + 1))
    let aStar := chooseChallengeAddr atm eState c₁ c₂ w hPre
    if hr1 : r + 1 < m then
      ⟨stTarget k m nQ (r + 1) (aStar.testBit (r + 1)), stTarget_lt _ _ _ hr1 _⟩
    else
      ⟨stSink k m nQ, stSink_lt _ _ _⟩

private theorem envBadMove_valid {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) (c₁ c₂ : ℕ) (w : List Bool)
    (h : List (Fin (rosnerNumStates k (FinATMData.ofATM atm eState).numQ
      (rosnerAddrBits c₁ c₂ w.length))))
    (s : Fin (rosnerNumStates k (FinATMData.ofATM atm eState).numQ
      (rosnerAddrBits c₁ c₂ w.length)))
    (hown : (rosnerArena (FinATMData.ofATM atm eState) c₁ c₂ w).owner s = 1) :
    (rosnerArena (FinATMData.ofATM atm eState) c₁ c₂ w).edges s
      (envBadMove atm eState c₁ c₂ w h s) := by
  have ho := (rosnerArena_owner_eq_one_iff (FinATMData.ofATM atm eState) c₁ c₂ w s).mp hown
  rcases ho with ⟨q, hq, _⟩ | hend | ⟨r, hr, b, htarg⟩
  · have hqlt : 1 + q.val < (FinATMData.ofATM atm eState).numQ + 1 := by omega
    have hltB : s.val < offBranch (rosnerAddrBits c₁ c₂ w.length)
        (FinATMData.ofATM atm eState).numQ := by
      rw [hq]; simp only [stCtrl_eq, offBranch_eq, b2n_true]; omega
    have hs : s = ⟨stCtrl (rosnerAddrBits c₁ c₂ w.length)
        (FinATMData.ofATM atm eState).numQ true (1 + q.val),
        stCtrl_lt _ _ _ true hqlt⟩ := Fin.ext hq
    have hmv : (envBadMove atm eState c₁ c₂ w h s).val =
        stBranch (rosnerAddrBits c₁ c₂ w.length) (FinATMData.ofATM atm eState).numQ
          (univBadBranch atm (atm.toPTM.stepCoins
            (coinsBefore c₁ c₂ w.length h ((h.length - 1) / rosnerBlockTicks k c₁ c₂ w.length))
            (atm.toPTM.toNTM.initCfg w))) := by
      dsimp only [envBadMove]; rw [ite_eq_left hltB]
    conv_lhs => rw [hs]
    rw [rosnerArena_edges_ctrl (hq := hqlt)]
    exact ⟨_, hmv⟩
  · have hgeB : ¬ s.val < offBranch (rosnerAddrBits c₁ c₂ w.length)
        (FinATMData.ofATM atm eState).numQ := by
      rw [hend]; simp only [stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
        offInCell_eq, offOut_eq]
      omega
    have hs : s = ⟨stEnd k (rosnerAddrBits c₁ c₂ w.length) (FinATMData.ofATM atm eState).numQ,
        stEnd_lt _ _ _⟩ := Fin.ext hend
    have hmv : (envBadMove atm eState c₁ c₂ w h s).val =
        stTarget k (rosnerAddrBits c₁ c₂ w.length) (FinATMData.ofATM atm eState).numQ 0
          ((chooseChallengeAddr atm eState c₁ c₂ w h).testBit 0) := by
      dsimp only [envBadMove]; rw [ite_eq_right hgeB, ite_eq_left hend]
    conv_lhs => rw [hs]
    rw [rosnerArena_edges_end, hmv]
    cases (chooseChallengeAddr atm eState c₁ c₂ w h).testBit 0 <;> simp
  · have hgeB : ¬ s.val < offBranch (rosnerAddrBits c₁ c₂ w.length)
        (FinATMData.ofATM atm eState).numQ := by
      rw [htarg]
      simp only [stTarget_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq, offInCell_eq,
        offOut_eq]
      omega
    have hneE : s.val ≠ stEnd k (rosnerAddrBits c₁ c₂ w.length)
        (FinATMData.ofATM atm eState).numQ := by
      rw [htarg]; simp only [stTarget_eq, stEnd_eq]; omega
    have hdiv : (s.val - (offEnd k (rosnerAddrBits c₁ c₂ w.length)
        (FinATMData.ofATM atm eState).numQ + 1)) / 2 = r := by
      rw [htarg]; cases b <;> simp [stTarget_eq, b2n_eq]; omega
    have hs : s = ⟨stTarget k (rosnerAddrBits c₁ c₂ w.length)
        (FinATMData.ofATM atm eState).numQ r b, stTarget_lt _ _ _ hr b⟩ := Fin.ext htarg
    conv_lhs => rw [hs]
    rw [rosnerArena_edges_target (hr := hr)]
    have hmv : (envBadMove atm eState c₁ c₂ w h s).val =
        if r + 1 < rosnerAddrBits c₁ c₂ w.length then
          stTarget k (rosnerAddrBits c₁ c₂ w.length) (FinATMData.ofATM atm eState).numQ (r + 1)
            ((chooseChallengeAddr atm eState c₁ c₂ w (h.take (h.length - (r + 1)))).testBit (r + 1))
        else stSink k (rosnerAddrBits c₁ c₂ w.length) (FinATMData.ofATM atm eState).numQ := by
      dsimp only [envBadMove]
      rw [ite_eq_right hgeB, ite_eq_right hneE]
      by_cases hr1 : r + 1 < rosnerAddrBits c₁ c₂ w.length
      · have hr1' : (s.val - (offEnd k (rosnerAddrBits c₁ c₂ w.length)
            (FinATMData.ofATM atm eState).numQ + 1)) / 2 + 1 < rosnerAddrBits c₁ c₂ w.length := by
          rw [hdiv]; exact hr1
        rw [dite_eq_left hr1', ite_eq_left hr1]
        dsimp only
        rw [hdiv]
      · have hr1' : ¬ ((s.val - (offEnd k (rosnerAddrBits c₁ c₂ w.length)
            (FinATMData.ofATM atm eState).numQ + 1)) / 2 + 1 < rosnerAddrBits c₁ c₂ w.length) := by
          rw [hdiv]; exact hr1
        rw [dite_eq_right hr1', ite_eq_right hr1]
    rw [hmv]
    by_cases hr1 : r + 1 < rosnerAddrBits c₁ c₂ w.length
    · rw [ite_eq_left hr1, ite_eq_left hr1]
      cases (chooseChallengeAddr atm eState c₁ c₂ w (h.take (h.length - (r + 1)))).testBit (r + 1)
        <;> simp
    · rw [ite_eq_right hr1, ite_eq_right hr1]

/-- Environment's refutation strategy in `rosnerArena (FinATMData.ofATM atm eState) c₁ c₂ w`. -/
noncomputable def rosnerEnvBadStrategy {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ) (c₁ c₂ : ℕ) (w : List Bool) :
    (rosnerArena (FinATMData.ofATM atm eState) c₁ c₂ w).Strategy 1 where
  move h hh :=
    let G := rosnerArena (FinATMData.ofATM atm eState) c₁ c₂ w
    envBadMove atm eState c₁ c₂ w h (G.histLast (G.mem_Hist_of_mem_HistOf hh))
  valid _h hh :=
    envBadMove_valid atm eState c₁ c₂ w _ _
      ((rosnerArena (FinATMData.ofATM atm eState) c₁ c₂ w).owner_histLast_of_mem_HistOf hh)

/-! ### Reverse Completeness Theorem (`rosner_complete`) -/

/-- **Reverse Completeness**: if System has a winning strategy for `rosnerLTL` against every
Environment strategy on an `O(2 ^ n)`-space `MultiTapeATM`, then `atm` accepts `w`. -/
theorem rosner_complete {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) (w : List Bool)
    (hspace : atm.toPTM.toNTM.RunsInSpace w (rosnerSpace c₁ c₂ w.length))
    (hwin :
      let M := FinATMData.ofATM atm eState
      let G := rosnerArena M c₁ c₂ w
      let hser := (rosnerInstance M c₁ c₂ w).toArena_isSerial (rosnerInstance_wellFormed M c₁ c₂ w)
      ∃ σ₀ : G.Strategy 0, ∀ σ₁ : G.Strategy 1,
        G.outcome hser (profile2 G σ₀ σ₁) ∈ (rosnerLTL M c₁ c₂ w).objective G) :
    atm.Accepts w := by
  classical
  by_contra hnotAcc
  have hno0 : ∀ n, ¬ atm.AcceptsWithin n (atm.toPTM.toNTM.initCfg w) := fun n hn =>
    hnotAcc ⟨n, hn⟩
  let M := FinATMData.ofATM atm eState
  let G := rosnerArena M c₁ c₂ w
  let hser := (rosnerInstance M c₁ c₂ w).toArena_isSerial (rosnerInstance_wellFormed M c₁ c₂ w)
  have hm4 : 4 ≤ rosnerAddrBits c₁ c₂ w.length := rosnerAddrBits_ge_four c₁ c₂ w.length
  have hLpos : 0 < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
    simp only [rosnerPeriod_eq]; omega
  have hBpos : 0 < rosnerBlockTicks k c₁ c₂ w.length := rosnerBlockTicks_pos k c₁ c₂ w.length
  have h2mPos : 0 < 2 ^ rosnerAddrBits c₁ c₂ w.length := Nat.two_pow_pos _
  have h2mGe := two_pow_rosnerAddrBits_ge c₁ c₂ w.length
  obtain ⟨σ₀, hσ₀⟩ := hwin
  let σ₁ : G.Strategy 1 := rosnerEnvBadStrategy atm eState c₁ c₂ w
  set π := G.outcome hser (profile2 G σ₀ σ₁)
  have hπ_out : G.IsOutcome (profile2 G σ₀ σ₁) π := G.isOutcome_outcome hser _
  have hπ_play : π ∈ G.Plays := hπ_out.mem_Plays
  have hσ1_comp : G.Compatible σ₁ π := by simpa using hπ_out.compatible 1
  have hltl : LTLFormula.eval G.label π (rosnerLTL M c₁ c₂ w) :=
    (LTLFormula.mem_objective_iff G _ π).mp (hσ₀ σ₁)
  rw [rosnerLTL_eq] at hltl
  simp only [eval_ltlAnd] at hltl
  obtain ⟨hEndR, hEndL, hAddr, hSame, hHead, hCtrlSt, hInit, hStep0, hStepPos⟩ := hltl
  obtain ⟨D⟩ := RosnerDecomp.exists_of_play hπ_play hEndR
  have hmod : ∀ i < D.numCells, (D.cells i).addr = i % 2 ^ rosnerAddrBits c₁ c₂ w.length :=
    D.eval_ltlAddr_iff.mp hAddr
  have hEnd := D.eval_ltlEndLegal_iff.mp hEndL
  obtain ⟨T, hTnum⟩ := D.numCells_dvd_of_endLegal_addr hmod hEnd.2.2
  have hSame' := (D.eval_ltlCtrlSame_iff hmod).mp hSame
  have hHead' := D.eval_ltlHeadReadMatch_iff.mp hHead
  have hCtrlSt' := (D.eval_ltlCtrlStep_iff hmod).mp hCtrlSt
  have hge2m : 2 ^ rosnerAddrBits c₁ c₂ w.length ≤ D.numCells := by
    rw [hTnum]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos T)
  have hInit' := (D.eval_ltlInit_iff hmod hge2m).mp hInit
  have hStep0' := (D.eval_ltlTargetStep0_iff hmod).mp hStep0
  have hStepPos' := (D.eval_ltlTargetStepPos_iff hmod).mp hStepPos
  -- Control/branch/output/head-read fields are constant across every block `τ ≤ T`.
  have hblockConst : ∀ τ ≤ T, ∀ a < 2 ^ rosnerAddrBits c₁ c₂ w.length,
      (D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length + a)).q =
        (D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length)).q ∧
      (D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length + a)).br =
        (D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length)).br ∧
      (D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length + a)).out =
        (D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length)).out ∧
      (D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length + a)).hIn =
        (D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length)).hIn ∧
      (D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length + a)).hW =
        (D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length)).hW := by
    intro τ hτ a ha
    induction a with
    | zero => simp
    | succ a ih =>
      have ha' : a < 2 ^ rosnerAddrBits c₁ c₂ w.length := by omega
      have hhi : τ * 2 ^ rosnerAddrBits c₁ c₂ w.length + a + 1 < D.numCells := by
        rw [hTnum]
        have h1 : τ * 2 ^ rosnerAddrBits c₁ c₂ w.length + 2 ^ rosnerAddrBits c₁ c₂ w.length ≤
            (T + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hτ)
        omega
      have hnz : (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length + a + 1) %
          2 ^ rosnerAddrBits c₁ c₂ w.length ≠ 0 := by
        rw [Nat.add_assoc, Nat.mul_comm τ, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]; omega
      have hs := hSame' (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length + a) hhi hnz
      have hp := ih ha'
      exact ⟨hs.1.trans hp.1, hs.2.1.trans hp.2.1, hs.2.2.1.trans hp.2.2.1,
        hs.2.2.2.1.trans hp.2.2.2.1, hs.2.2.2.2.trans hp.2.2.2.2⟩
  let cfgAt : ℕ → Cfg k Bool State w := fun t =>
    atm.toPTM.stepCoins (playCoins c₁ c₂ w.length π t) (atm.toPTM.toNTM.initCfg w)
  have hcfg0 : cfgAt 0 = atm.toPTM.toNTM.initCfg w := by simp [cfgAt, playCoins_zero]
  have hcfg_succ : ∀ t, cfgAt (t + 1) = atm.next (playBr c₁ c₂ w.length π t) (cfgAt t) := fun t =>
    stepCoins_playCoins_succ atm c₁ c₂ π t
  have hwinAll : ∀ τ, CfgInWindow (rosnerSpace c₁ c₂ w.length) (cfgAt τ) := fun τ =>
    stepCoins_space_window atm hspace (playCoins c₁ c₂ w.length π τ)
  have hbr_cell : ∀ τ ≤ T,
      (D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length)).br = playBr c₁ c₂ w.length π τ := by
    intro τ hτ
    have hidx : τ * 2 ^ rosnerAddrBits c₁ c₂ w.length < D.numCells := by
      rw [hTnum]
      have h1 : (τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length ≤
          (T + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ hτ)
      rw [Nat.add_mul, one_mul] at h1; omega
    have hceq := D.cell_eq (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length) hidx
      (rosnerAddrBits c₁ c₂ w.length + 2) (by simp only [rosnerPeriod_eq]; omega)
    have heqTick : τ * 2 ^ rosnerAddrBits c₁ c₂ w.length *
        rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (rosnerAddrBits c₁ c₂ w.length + 2) =
        τ * rosnerBlockTicks k c₁ c₂ w.length + (rosnerAddrBits c₁ c₂ w.length + 2) := by
      simp only [rosnerBlockTicks_eq]; ring
    rw [heqTick, encodeCellPhase_eq, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl] at hceq
    simp only [playBr_eq]
    rw [hceq]
    cases (D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length)).br <;> simp [stBranch_eq, b2n_eq]
  -- Step A: `D.aStar` equals `chooseChallengeAddr` on the `stEnd`-prefix of `π`.
  set hEndPre := Arena.prefixOf π (D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
  have haStar_eq : D.aStar = chooseChallengeAddr atm eState c₁ c₂ w hEndPre := by
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < rosnerAddrBits c₁ c₂ w.length
    · cases r with
      | zero =>
        set u := D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)
        have huEnd : (π u).val = stEnd k (rosnerAddrBits c₁ c₂ w.length) M.numQ := by
          have := D.end_eq 0; simpa [u, encodeEndPhase_eq] using this
        have hown1 : G.owner (π u) = 1 :=
          (rosnerArena_owner_eq_one_iff M c₁ c₂ w (π u)).mpr (Or.inr (Or.inl huEnd))
        have hstep := hσ1_comp.step u (G.prefixOf_mem_HistOf hπ_play hown1)
        dsimp only [σ₁, rosnerEnvBadStrategy] at hstep
        rw [G.histLast_prefixOf hπ_play u] at hstep
        have hval := congrArg Fin.val hstep
        have hgeB : ¬ (π u).val < offBranch (rosnerAddrBits c₁ c₂ w.length) M.numQ := by
          rw [huEnd]; simp only [stEnd_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
            offInCell_eq, offOut_eq]
          omega
        dsimp only [envBadMove] at hval
        rw [ite_eq_right hgeB, ite_eq_left huEnd] at hval
        have hd1 := D.end_eq 1
        rw [encodeEndPhase_eq, ite_eq_right (by omega), ite_eq_left (by omega)] at hd1
        have hcmp : stTarget k (rosnerAddrBits c₁ c₂ w.length) M.numQ 0 (D.aStar.testBit 0) =
            stTarget k (rosnerAddrBits c₁ c₂ w.length) M.numQ 0
              ((chooseChallengeAddr atm eState c₁ c₂ w hEndPre).testBit 0) := by
          rw [← hd1, ← hval]
        cases h1 : D.aStar.testBit 0 <;>
          cases h2 : (chooseChallengeAddr atm eState c₁ c₂ w hEndPre).testBit 0 <;>
          simp [h1, h2, stTarget_eq, b2n_eq] at hcmp <;> rfl
      | succ r =>
        set N := D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)
        set u := N + (r + 1)
        have hr0 : r < rosnerAddrBits c₁ c₂ w.length := by omega
        have huT : (π u).val =
            stTarget k (rosnerAddrBits c₁ c₂ w.length) M.numQ r (D.aStar.testBit r) := by
          have := D.end_eq (r + 1)
          rw [encodeEndPhase_eq, ite_eq_right (by omega), ite_eq_left (by omega),
            Nat.add_sub_cancel] at this
          exact this
        have hown1 : G.owner (π u) = 1 :=
          (rosnerArena_owner_eq_one_iff M c₁ c₂ w (π u)).mpr
            (Or.inr (Or.inr ⟨r, hr0, D.aStar.testBit r, huT⟩))
        have hstep := hσ1_comp.step u (G.prefixOf_mem_HistOf hπ_play hown1)
        dsimp only [σ₁, rosnerEnvBadStrategy] at hstep
        rw [G.histLast_prefixOf hπ_play u] at hstep
        have hval := congrArg Fin.val hstep
        have hgeB : ¬ (π u).val < offBranch (rosnerAddrBits c₁ c₂ w.length) M.numQ := by
          rw [huT]
          simp only [stTarget_eq, offEnd_eq, offHeadWork_eq, offHeadIn_eq, offWorkCell_eq,
            offInCell_eq, offOut_eq]
          omega
        have hneE : (π u).val ≠ stEnd k (rosnerAddrBits c₁ c₂ w.length) M.numQ := by
          rw [huT]; simp only [stTarget_eq, stEnd_eq]; omega
        have hdiv :
            ((π u).val - (offEnd k (rosnerAddrBits c₁ c₂ w.length) M.numQ + 1)) / 2 = r := by
          rw [huT]; cases D.aStar.testBit r <;> simp [stTarget_eq, b2n_eq]; omega
        have hr1' : ((π u).val - (offEnd k (rosnerAddrBits c₁ c₂ w.length) M.numQ + 1)) / 2 + 1 <
            rosnerAddrBits c₁ c₂ w.length := by rw [hdiv]; exact hr
        dsimp only [envBadMove] at hval
        rw [ite_eq_right hgeB, ite_eq_right hneE, dite_eq_left hr1'] at hval
        dsimp only at hval
        rw [hdiv, prefixOf_take_eq π N r] at hval
        have hd2 := D.end_eq (r + 2)
        rw [encodeEndPhase_eq, ite_eq_right (by omega), ite_eq_left (by omega),
          show r + 2 - 1 = r + 1 by omega] at hd2
        have hcmp : stTarget k (rosnerAddrBits c₁ c₂ w.length) M.numQ (r + 1)
              (D.aStar.testBit (r + 1)) =
            stTarget k (rosnerAddrBits c₁ c₂ w.length) M.numQ (r + 1)
              ((chooseChallengeAddr atm eState c₁ c₂ w hEndPre).testBit (r + 1)) := by
          rw [show N + (r + 2) = u + 1 by dsimp [u]; omega] at hd2
          rw [← hd2, ← hval]
        cases h1 : D.aStar.testBit (r + 1) <;>
          cases h2 : (chooseChallengeAddr atm eState c₁ c₂ w hEndPre).testBit (r + 1) <;>
          simp [h1, h2, stTarget_eq, b2n_eq] at hcmp <;> rfl
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le D.aStar_lt
          (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (chooseChallengeAddr_lt atm eState c₁ c₂ w hEndPre)
          (Nat.pow_le_pow_right (by decide) (by omega)))]
  -- Step B: Not all blocks `τ ≤ T` match `cfgAt τ` (else `cfgAt T` accepts, contradicting `hno0`).
  have hexBad : ∃ τ ≤ T, ¬ BlockMatches atm eState c₁ c₂ D τ (cfgAt τ) := by
    by_contra hnone
    push Not at hnone
    have hnonAccAll : ∀ τ ≤ T, ∀ n, ¬ atm.AcceptsWithin n (cfgAt τ) := by
      intro τ
      induction τ with
      | zero => intro _ n; rw [hcfg0]; exact hno0 n
      | succ τ ih =>
        intro hτ1
        have hnoτ := ih (by omega)
        have hmatchτ := hnone τ (by omega)
        rw [hcfg_succ]
        cases hs : (cfgAt τ).state with
        | none =>
          rw [atm.next_of_halted hs]; exact hnoτ
        | some q =>
          cases hu : atm.universal q with
          | false =>
            intro n hn
            exact hnoτ (n + 1) ((atm.acceptsWithin_succ_of_existential hs hu).mpr ⟨_, hn⟩)
          | true =>
            -- Block `τ` matches `cfgAt τ`, so tick `u = τ * B + (m + 1)` is `stCtrl true (1 + q)`
            -- owned by Environment, which picks `univBadBranch atm (cfgAt τ)`!
            have hcell0 : D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length) =
                cfgToPlayCell eState c₁ c₂ (cfgAt τ)
                  (D.cells (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length)).br 0 := by
              simpa using hmatchτ 0 h2mPos
            have hidx0 : τ * 2 ^ rosnerAddrBits c₁ c₂ w.length < D.numCells := by
              rw [hTnum]
              have h1 : (τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length ≤
                  (T + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega
            set u := τ * rosnerBlockTicks k c₁ c₂ w.length + (rosnerAddrBits c₁ c₂ w.length + 1)
            have huCtrl : (π u).val =
                stCtrl (rosnerAddrBits c₁ c₂ w.length) M.numQ true (1 + (eState q).val) := by
              have hceq := D.cell_eq (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length) hidx0
                (rosnerAddrBits c₁ c₂ w.length + 1) (by simp only [rosnerPeriod_eq]; omega)
              have heqTick : τ * 2 ^ rosnerAddrBits c₁ c₂ w.length *
                  rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                  (rosnerAddrBits c₁ c₂ w.length + 1) = u := by
                simp only [u, rosnerBlockTicks_eq]; ring
              rw [heqTick, encodeCellPhase_eq, ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_left rfl, hcell0] at hceq
              rw [hceq]
              simp only [cfgToPlayCell_addr, cfgToPlayCell_q, stateToFin_some, hs, Nat.zero_mod,
                decide_true, stCtrl_eq, M, FinATMData.ofATM_numQ]
              omega
            have hown1 : G.owner (π u) = 1 :=
              (rosnerArena_owner_eq_one_iff M c₁ c₂ w (π u)).mpr
                (Or.inl ⟨eState q, huCtrl, by simp [M, FinATMData.ofATM_isUniv, hu]⟩)
            have hstep := hσ1_comp.step u (G.prefixOf_mem_HistOf hπ_play hown1)
            dsimp only [σ₁, rosnerEnvBadStrategy] at hstep
            rw [G.histLast_prefixOf hπ_play u] at hstep
            have hdivB : u / rosnerBlockTicks k c₁ c₂ w.length = τ := by
              have h1 : rosnerAddrBits c₁ c₂ w.length + 1 < rosnerBlockTicks k c₁ c₂ w.length := by
                have hL1 : rosnerAddrBits c₁ c₂ w.length + 1 <
                    rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
                  simp only [rosnerPeriod_eq]; omega
                simp only [rosnerBlockTicks_eq]; nlinarith
              rw [show u = rosnerBlockTicks k c₁ c₂ w.length * τ +
                  (rosnerAddrBits c₁ c₂ w.length + 1) by dsimp [u]; ring,
                Nat.mul_add_div hBpos, Nat.div_eq_of_lt h1, Nat.add_zero]
            have hcoins : coinsBefore c₁ c₂ w.length (Arena.prefixOf π u) τ =
                playCoins c₁ c₂ w.length π τ :=
              coinsBefore_prefixOf c₁ c₂ w.length π (by dsimp [u]; omega)
            have hltB : (π u).val < offBranch (rosnerAddrBits c₁ c₂ w.length) M.numQ := by
              rw [huCtrl]
              simp only [stCtrl_eq, offBranch_eq, b2n_true, M, FinATMData.ofATM_numQ]
              omega
            have hval : (π (u + 1)).val =
                stBranch (rosnerAddrBits c₁ c₂ w.length) M.numQ (univBadBranch atm (cfgAt τ)) := by
              rw [← hstep]
              dsimp only [envBadMove]
              rw [ite_eq_left hltB]
              dsimp only
              rw [Arena.length_prefixOf, Nat.add_sub_cancel, hdivB, hcoins]
            have hbrEq : playBr c₁ c₂ w.length π τ = univBadBranch atm (cfgAt τ) := by
              simp only [playBr_eq]
              rw [show τ * rosnerBlockTicks k c₁ c₂ w.length +
                  (rosnerAddrBits c₁ c₂ w.length + 2) = u + 1 by dsimp [u]; omega, hval]
              cases univBadBranch atm (cfgAt τ) <;> simp [stBranch_eq, b2n_eq]
            rw [hbrEq]
            exact not_acceptsWithin_univBadBranch atm hnoτ hs hu
    -- At `τ = T`, `hEnd` says halted & output `[true]`, giving `AcceptsWithin 0 (cfgAt T)`!
    have hlastIdx : D.numCells - 1 = T * 2 ^ rosnerAddrBits c₁ c₂ w.length +
        (2 ^ rosnerAddrBits c₁ c₂ w.length - 1) := by
      rw [hTnum, Nat.succ_mul]; omega
    have hcellT := hnone T le_rfl (2 ^ rosnerAddrBits c₁ c₂ w.length - 1)
      (Nat.sub_lt h2mPos Nat.one_pos)
    rw [← hlastIdx] at hcellT
    have hqT : stateToFin eState (cfgAt T).state = 0 := by
      have := hEnd.1; rw [hcellT] at this; exact this
    have houtT : outTrack (cfgAt T).output = 1 := by
      have := hEnd.2.1; rw [hcellT] at this; exact this
    have hstNone : (cfgAt T).state = none := (stateToFin_eq_zero_iff eState _).mp hqT
    have houtTrue : (cfgAt T).output = [true] := (outTrack_eq_one_iff _).mp houtT
    exact hnonAccAll T le_rfl 0 ⟨hstNone, houtTrue⟩
  -- Step C: Take the least `t ≤ T` where `¬ BlockMatches D t (cfgAt t)`.
  set t := Nat.find hexBad
  have htSpec : t ≤ T ∧ ¬ BlockMatches atm eState c₁ c₂ D t (cfgAt t) := Nat.find_spec hexBad
  have htPos : 0 < t := by
    by_contra ht0
    have hteq : t = 0 := by omega
    apply htSpec.2
    rw [hteq, hcfg0]
    -- Show block `0` matches `initCfg w` using `hInit'`, `hHead'`, `hblockConst 0`,
    -- and `cfgToPlayCell`.
    have hinitCell : ∀ a < 2 ^ rosnerAddrBits c₁ c₂ w.length,
        (D.cells a).q = (cfgToPlayCell eState c₁ c₂ (atm.toPTM.toNTM.initCfg w)
          (D.cells 0).br a).q ∧
        (D.cells a).out = (cfgToPlayCell eState c₁ c₂ (atm.toPTM.toNTM.initCfg w)
          (D.cells 0).br a).out ∧
        (D.cells a).inSym = (cfgToPlayCell eState c₁ c₂ (atm.toPTM.toNTM.initCfg w)
          (D.cells 0).br a).inSym ∧
        (D.cells a).inHead = (cfgToPlayCell eState c₁ c₂ (atm.toPTM.toNTM.initCfg w)
          (D.cells 0).br a).inHead ∧
        (D.cells a).wSym = (cfgToPlayCell eState c₁ c₂ (atm.toPTM.toNTM.initCfg w)
          (D.cells 0).br a).wSym ∧
        (D.cells a).wHead = (cfgToPlayCell eState c₁ c₂ (atm.toPTM.toNTM.initCfg w)
          (D.cells 0).br a).wHead := by
      intro a ha
      have haD : a < D.numCells := lt_of_lt_of_le ha hge2m
      have h1 := (D.eval_initCellCond_iff haD).mp (hInit' a ha)
      have h2 := cfgToPlayCell_init atm eState c₁ c₂ w (D.cells 0).br a
      have haddr : (D.cells a).addr = a := by rw [hmod a haD, Nat.mod_eq_of_lt ha]
      refine ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, ?_, ?_, ?_, ?_⟩
      · by_cases hin : ∃ p < w.length, a = 1 + p
        · obtain ⟨p, hp, rfl⟩ := hin
          exact (h1.2.2.2.1 p hp haddr).trans (h2.2.2.2.1 p hp rfl).symm
        · push Not at hin
          exact (h1.2.2.2.2.1 fun p hp => haddr.symm ▸ hin p hp).trans
            (h2.2.2.2.2.1 hin).symm
      · exact Bool.eq_iff_iff.mpr ((h1.2.2.1.trans (by rw [haddr]; rfl)).trans h2.2.2.1.symm)
      · funext j; exact (h1.2.2.2.2.2 j).1.trans (h2.2.2.2.2.2 j).1.symm
      · funext j
        exact Bool.eq_iff_iff.mpr
          (((h1.2.2.2.2.2 j).2.trans (by rw [haddr]; rfl)).trans (h2.2.2.2.2.2 j).2.symm)
    have h1lt : 1 < 2 ^ rosnerAddrBits c₁ c₂ w.length := by omega
    have hshlt : rosnerShift c₁ c₂ w.length < 2 ^ rosnerAddrBits c₁ c₂ w.length := by
      simp only [rosnerShift_eq]; omega
    have hhIn0 : (D.cells 0).hIn = symToFin (atm.toPTM.toNTM.initCfg w).inputSymbol := by
      have hc1 := hblockConst 0 (Nat.zero_le T) 1 h1lt
      rw [Nat.zero_mul, Nat.zero_add] at hc1
      have h1 := hinitCell 1 h1lt
      have hhd1 : (D.cells 1).inHead = true := by
        rw [h1.2.2.2.1]; exact (cfgToPlayCell_init atm eState c₁ c₂ w _ 1).2.2.1.mpr rfl
      have hhr := (hHead' 1 (lt_of_lt_of_le h1lt hge2m)).1 hhd1
      rw [hc1.2.2.2.1] at hhr
      rw [hhr, h1.2.2.1]
      exact (cfgToPlayCell_headRead eState c₁ c₂ _ _ 1).1
        ((cfgToPlayCell_init atm eState c₁ c₂ w _ 1).2.2.1.mpr rfl) |>.symm
    have hhW0 : (D.cells 0).hW =
        fun j => symToFin ((atm.toPTM.toNTM.initCfg w).workTapeSymbols j) := by
      funext j
      have hcS := hblockConst 0 (Nat.zero_le T) (rosnerShift c₁ c₂ w.length) hshlt
      rw [Nat.zero_mul, Nat.zero_add] at hcS
      have hS := hinitCell (rosnerShift c₁ c₂ w.length) hshlt
      have hhdS : (D.cells (rosnerShift c₁ c₂ w.length)).wHead j = true := by
        rw [hS.2.2.2.2.2]
        exact ((cfgToPlayCell_init atm eState c₁ c₂ w _ _).2.2.2.2.2 j).2.mpr rfl
      have hhr := (hHead' (rosnerShift c₁ c₂ w.length) (lt_of_lt_of_le hshlt hge2m)).2 j hhdS
      rw [hcS.2.2.2.2] at hhr
      rw [hhr, hS.2.2.2.2.1]
      exact ((cfgToPlayCell_headRead eState c₁ c₂ _ _ (rosnerShift c₁ c₂ w.length)).2 j
        (((cfgToPlayCell_init atm eState c₁ c₂ w _ _).2.2.2.2.2 j).2.mpr rfl)).symm
    intro a ha
    rw [Nat.zero_mul, Nat.zero_add]
    have haD : a < D.numCells := lt_of_lt_of_le ha hge2m
    have hi := hinitCell a ha
    have hc := hblockConst 0 (Nat.zero_le T) a ha
    rw [Nat.zero_mul, Nat.zero_add] at hc
    apply PlayCell.ext
    · rw [hmod a haD, Nat.mod_eq_of_lt ha]; rfl
    · exact hi.1
    · exact hc.2.1
    · exact hi.2.1
    · exact hi.2.2.1
    · exact hi.2.2.2.1
    · exact hi.2.2.2.2.1
    · exact hi.2.2.2.2.2
    · rw [hc.2.2.2.1, hhIn0]; rfl
    · rw [hc.2.2.2.2, hhW0]; rfl
  -- Write `t = τ + 1` with `τ < T`: block `τ` matches `cfgAt τ`, block `τ + 1` does not.
  set τ := t - 1
  have htEq : τ + 1 = t := by omega
  have hτLt : τ < T := by omega
  have hMatchτ : BlockMatches atm eState c₁ c₂ D τ (cfgAt τ) := by
    have hmin := Nat.find_min hexBad (show τ < t by omega)
    push Not at hmin
    exact hmin (by omega)
  have hNotMatch1 : ¬ BlockMatches atm eState c₁ c₂ D (τ + 1) (cfgAt (τ + 1)) :=
    htEq.symm ▸ htSpec.2
  -- Step D: Find a tape-field mismatch address `a < 2 ^ m` in block `τ + 1`.
  have hHasWit : ∃ a, HasChallengeWitness atm eState c₁ c₂ w hEndPre a := by
    have hexTape : ∃ a < 2 ^ rosnerAddrBits c₁ c₂ w.length,
        ¬ CellTapeMatches c₁ c₂ (cfgAt (τ + 1))
            (D.cells ((τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length + a)) a := by
      by_contra hAllTape
      push Not at hAllTape
      -- From `hCtrlSt'` + `hMatchτ`, cell `(τ + 1) * 2 ^ m` has exact `q` and `out`.
      have hidxLast : τ * 2 ^ rosnerAddrBits c₁ c₂ w.length +
          (2 ^ rosnerAddrBits c₁ c₂ w.length - 1) + 1 =
          (τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length := by
        rw [Nat.succ_mul]; omega
      have hidxLt : τ * 2 ^ rosnerAddrBits c₁ c₂ w.length +
          (2 ^ rosnerAddrBits c₁ c₂ w.length - 1) + 1 < D.numCells := by
        rw [hidxLast, hTnum]
        have h1 : (τ + 1 + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length ≤
            (T + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega
      have hqout : ((D.cells ((τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length)).q,
          (D.cells ((τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length)).out) =
          (stateToFin eState (cfgAt (τ + 1)).state, outTrack (cfgAt (τ + 1)).output) := by
        have hcs := hCtrlSt'
          (τ * 2 ^ rosnerAddrBits c₁ c₂ w.length + (2 ^ rosnerAddrBits c₁ c₂ w.length - 1))
          hidxLt (by rw [hidxLast, Nat.mul_mod_left])
        rw [hidxLast, hMatchτ (2 ^ rosnerAddrBits c₁ c₂ w.length - 1)
          (Nat.sub_lt h2mPos Nat.one_pos), hbr_cell τ (by omega)] at hcs
        rw [hcs, hcfg_succ]
        exact ctxNextQOut_of_cfg atm eState c₁ c₂ (cfgAt τ) (playBr c₁ c₂ w.length π τ) _
      have hq0 : (D.cells ((τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length)).q =
          stateToFin eState (cfgAt (τ + 1)).state := congrArg Prod.fst hqout
      have hout0 : (D.cells ((τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length)).out =
          outTrack (cfgAt (τ + 1)).output := congrArg Prod.snd hqout
      -- Deduce `hIn` and `hW` of block `τ + 1` via `hHead'` at the actual head addresses!
      have haInLt : (cfgAt (τ + 1)).inputPos.val < 2 ^ rosnerAddrBits c₁ c₂ w.length := by
        have := (cfgAt (τ + 1)).inputPos.isLt; omega
      have hInIdxLt : (τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length +
          (cfgAt (τ + 1)).inputPos.val < D.numCells := by
        rw [hTnum]
        have h1 : (τ + 1 + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length ≤
            (T + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega
      have hhIn1 : (D.cells ((τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length)).hIn =
          symToFin (cfgAt (τ + 1)).inputSymbol := by
        have ht := hAllTape (cfgAt (τ + 1)).inputPos.val haInLt
        have hc := hblockConst (τ + 1) (by omega) (cfgAt (τ + 1)).inputPos.val haInLt
        have hhd : (D.cells ((τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length +
            (cfgAt (τ + 1)).inputPos.val)).inHead = true := by
          rw [ht.2.1]; simp
        have hhr := (hHead' _ hInIdxLt).1 hhd
        rw [hc.2.2.2.1] at hhr
        rw [hhr, ht.1, inTapeSym_inputPos]
      have hhW1 : (D.cells ((τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length)).hW =
          fun j => symToFin ((cfgAt (τ + 1)).workTapeSymbols j) := by
        funext j
        have hwj : ((cfgAt (τ + 1)).workTapePos j).natAbs < rosnerSpace c₁ c₂ w.length :=
          stepCoins_workTapePos_natAbs_lt atm hspace (playCoins c₁ c₂ w.length π (τ + 1)) j
        have hsh : rosnerShift c₁ c₂ w.length = rosnerSpace c₁ c₂ w.length + 1 := rfl
        set aw := ((cfgAt (τ + 1)).workTapePos j + (rosnerShift c₁ c₂ w.length : ℤ)).toNat
        have hawEq : (cfgAt (τ + 1)).workTapePos j =
            (aw : ℤ) - (rosnerShift c₁ c₂ w.length : ℤ) := by dsimp [aw]; omega
        have hawLt : aw < 2 ^ rosnerAddrBits c₁ c₂ w.length := by dsimp [aw]; omega
        have hWIdxLt : (τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length + aw < D.numCells := by
          rw [hTnum]
          have h1 : (τ + 1 + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length ≤
              (T + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega
        have ht := hAllTape aw hawLt
        have hc := hblockConst (τ + 1) (by omega) aw hawLt
        have hhd : (D.cells ((τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length + aw)).wHead j =
            true := by rw [ht.2.2.2 j, hawEq]; simp
        have hhr := (hHead' _ hWIdxLt).2 j hhd
        rw [hc.2.2.2.2] at hhr
        rw [hhr, ht.2.2.1 j, ← hawEq]; rfl
      -- Assemble `BlockMatches D (τ + 1) (cfgAt (τ + 1))` — contradiction!
      apply hNotMatch1
      intro a ha
      have haIdx : (τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length + a < D.numCells := by
        rw [hTnum]
        have h1 : (τ + 1 + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length ≤
            (T + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega
      have ht := hAllTape a ha
      have hc := hblockConst (τ + 1) (by omega) a ha
      apply PlayCell.ext
      · rw [hmod _ haIdx, Nat.mul_comm (τ + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt ha]; rfl
      · rw [hc.1, hq0]; rfl
      · exact hc.2.1
      · rw [hc.2.2.1, hout0]; rfl
      · exact ht.1
      · exact ht.2.1
      · funext j; exact ht.2.2.1 j
      · funext j; exact ht.2.2.2 j
      · rw [hc.2.2.2.1, hhIn1]; rfl
      · rw [hc.2.2.2.2, hhW1]; rfl
    obtain ⟨a, ha, hbad⟩ := hexTape
    have hnumLe : (τ + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length +
        2 ^ rosnerAddrBits c₁ c₂ w.length ≤ D.numCells := by
      rw [hTnum, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    exact ⟨a, ha, π, D, τ, rfl, hnumLe, hMatchτ, hbad⟩
  -- Step E: Unpack `HasChallengeWitness` at `D.aStar`, transfer via `cells_eq_of_prefix_eq`,
  -- and contradict `hStep0'` or `hStepPos'` via `cellStep0Spec_unique` / `cellStepPosSpec_unique`!
  have hWitStar : HasChallengeWitness atm eState c₁ c₂ w hEndPre D.aStar := by
    rw [haStar_eq]
    dsimp only [chooseChallengeAddr]
    rw [dite_eq_left hHasWit]
    exact Classical.choose_spec hHasWit
  obtain ⟨haStarLt, π', D', τ', hpreEq, hnumLe', hMatch', hBad'⟩ := hWitStar
  obtain ⟨hnumEq, hcellsEq⟩ := D.cells_eq_of_prefix_eq D' hpreEq
  have hτ'Le : τ' + 1 ≤ T := by
    rw [← hnumEq, hTnum, ← Nat.succ_mul] at hnumLe'
    have := Nat.le_of_mul_le_mul_right hnumLe' h2mPos
    omega
  -- Equal prefixes give equal `playCoins` up to `τ' + 1`, hence equal `cfgAt` at `τ'`, `τ' + 1`.
  have hcoinsEq : ∀ s ≤ τ' + 1, playCoins c₁ c₂ w.length π' s = playCoins c₁ c₂ w.length π s := by
    intro s hs
    have hleU : s * rosnerBlockTicks k c₁ c₂ w.length ≤
        D.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
      rw [hTnum]
      have h1 : s ≤ T + 1 := by omega
      have h2 := Nat.mul_le_mul_right (rosnerBlockTicks k c₁ c₂ w.length) h1
      simp only [rosnerBlockTicks_eq] at h2 ⊢
      linarith
    have hleU' : s * rosnerBlockTicks k c₁ c₂ w.length ≤
        D'.numCells * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
      rw [← hnumEq]; exact hleU
    rw [← coinsBefore_prefixOf c₁ c₂ w.length π hleU,
      ← coinsBefore_prefixOf c₁ c₂ w.length π' hleU', ← hpreEq]
  have hnumLeD : (τ' + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length +
      2 ^ rosnerAddrBits c₁ c₂ w.length ≤ D.numCells := by
    rwa [← hnumEq] at hnumLe'
  have hMatchD : BlockMatches atm eState c₁ c₂ D τ' (cfgAt τ') := by
    intro a ha
    have hbase : τ' * 2 ^ rosnerAddrBits c₁ c₂ w.length +
        2 ^ rosnerAddrBits c₁ c₂ w.length ≤ D.numCells := by
      rw [← Nat.add_one_mul]; omega
    have hidx : τ' * 2 ^ rosnerAddrBits c₁ c₂ w.length + a < D.numCells := by omega
    have hidx0 : τ' * 2 ^ rosnerAddrBits c₁ c₂ w.length < D.numCells := by omega
    rw [hcellsEq _ hidx, hcellsEq _ hidx0, hMatch' a ha, hcoinsEq τ' (by omega)]
  have hBadD : ¬ CellTapeMatches c₁ c₂ (cfgAt (τ' + 1))
      (D.cells ((τ' + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length + D.aStar)) D.aStar := by
    have hidx : (τ' + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length + D.aStar < D.numCells := by omega
    rw [hcellsEq _ hidx]
    simpa [cfgAt, hcoinsEq (τ' + 1) le_rfl] using hBad'
  have hbrτ' : (D.cells (τ' * 2 ^ rosnerAddrBits c₁ c₂ w.length)).br =
      playBr c₁ c₂ w.length π τ' := hbr_cell τ' (by omega)
  by_cases ha0 : D.aStar = 0
  · -- Case `D.aStar = 0`: apply `hStep0'` at `i = τ' * 2 ^ m`
    have hnextLt : τ' * 2 ^ rosnerAddrBits c₁ c₂ w.length +
        2 ^ rosnerAddrBits c₁ c₂ w.length < D.numCells := by
      rw [← Nat.add_one_mul]; omega
    have hspD := hStep0' (τ' * 2 ^ rosnerAddrBits c₁ c₂ w.length) hnextLt
      (Nat.mul_mod_left _ _) ha0
    have h0eq : D.cells (τ' * 2 ^ rosnerAddrBits c₁ c₂ w.length) =
        cfgToPlayCell eState c₁ c₂ (cfgAt τ') (playBr c₁ c₂ w.length π τ') 0 := by
      simpa [hbrτ'] using hMatchD 0 h2mPos
    have h1lt : 1 < 2 ^ rosnerAddrBits c₁ c₂ w.length := by omega
    have h1eq : D.cells (τ' * 2 ^ rosnerAddrBits c₁ c₂ w.length + 1) =
        cfgToPlayCell eState c₁ c₂ (cfgAt τ') (playBr c₁ c₂ w.length π τ') 1 := by
      simpa [hbrτ'] using hMatchD 1 h1lt
    rw [h0eq, h1eq, show τ' * 2 ^ rosnerAddrBits c₁ c₂ w.length +
        2 ^ rosnerAddrBits c₁ c₂ w.length = (τ' + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length by
          rw [Nat.succ_mul]] at hspD
    have hspCfg := cfgToPlayCell_step0 atm eState c₁ c₂ (playBr c₁ c₂ w.length π τ') false
      (hwinAll τ') (by rw [← hcfg_succ]; exact hwinAll (τ' + 1))
    rw [← hcfg_succ] at hspCfg
    have huniq := cellStep0Spec_unique hspD hspCfg
    apply hBadD
    rw [ha0, Nat.add_zero]
    exact ⟨huniq.1, huniq.2.1, fun j => congrFun huniq.2.2.1 j, fun j => congrFun huniq.2.2.2 j⟩
  · -- Case `0 < D.aStar`: apply `hStepPos'` at `i = τ' * 2 ^ m + (D.aStar - 1)`
    have haPos : 0 < D.aStar := Nat.pos_of_ne_zero ha0
    set i := τ' * 2 ^ rosnerAddrBits c₁ c₂ w.length + (D.aStar - 1)
    have hi1 : i + 1 = τ' * 2 ^ rosnerAddrBits c₁ c₂ w.length + D.aStar := by dsimp [i]; omega
    have hiNext : i + 1 + 2 ^ rosnerAddrBits c₁ c₂ w.length =
        (τ' + 1) * 2 ^ rosnerAddrBits c₁ c₂ w.length + D.aStar := by
      rw [hi1, Nat.succ_mul]; omega
    have hiMod : (i + 1) % 2 ^ rosnerAddrBits c₁ c₂ w.length = D.aStar := by
      rw [hi1, Nat.mul_comm τ', Nat.mul_add_mod, Nat.mod_eq_of_lt haStarLt]
    have hspD := hStepPos' i (by rw [hiNext]; omega) (by rw [hiMod]; exact ha0) hiMod
    have hLeq : D.cells i =
        cfgToPlayCell eState c₁ c₂ (cfgAt τ') (playBr c₁ c₂ w.length π τ') (D.aStar - 1) := by
      simpa [i, hbrτ'] using hMatchD (D.aStar - 1) (by omega)
    have hMeq : D.cells (i + 1) =
        cfgToPlayCell eState c₁ c₂ (cfgAt τ') (playBr c₁ c₂ w.length π τ') D.aStar := by
      simpa [hi1, hbrτ'] using hMatchD D.aStar haStarLt
    rw [hLeq, hMeq, hiNext] at hspD
    have hspCfg := cfgToPlayCell_stepPos atm eState c₁ c₂ (playBr c₁ c₂ w.length π τ') false
      haPos haStarLt (hwinAll τ') (by rw [← hcfg_succ]; exact hwinAll (τ' + 1)) (D.cells (i + 2))
      (fun hmax => by
        have hi2 : i + 2 = τ' * 2 ^ rosnerAddrBits c₁ c₂ w.length + (D.aStar + 1) := by
          dsimp [i]; omega
        have hstepR := hMatchD (D.aStar + 1) (by omega)
        rw [hbrτ'] at hstepR
        rw [hi2]
        exact hstepR)
    rw [← hcfg_succ] at hspCfg
    have huniq := cellStepPosSpec_unique hspD hspCfg
    apply hBadD
    exact ⟨huniq.1, huniq.2.1, fun j => congrFun huniq.2.2.1 j, fun j => congrFun huniq.2.2.2 j⟩

/-! ### Exact Reduction Equivalence and Theorem 5 (`2EXPTIME`-Completeness) -/

/-- Exact membership equivalence for the Rosner reduction: an `O(2 ^ n)`-space `MultiTapeATM`
accepts `w` if and only if `rosnerInstance (FinATMData.ofATM atm eState) c₁ c₂ w` belongs to
`BoundedCarefulLTL`. -/
theorem rosnerInstance_mem_BoundedCarefulLTL_iff {k numQ : ℕ} {State : Type}
    (atm : MultiTapeATM k Bool State) (eState : State ≃ Fin numQ)
    (c₁ c₂ : ℕ) (w : List Bool)
    (hspace : atm.toPTM.toNTM.RunsInSpace w (rosnerSpace c₁ c₂ w.length)) :
    atm.Accepts w ↔ rosnerInstance (FinATMData.ofATM atm eState) c₁ c₂ w ∈ BoundedCarefulLTL := by
  let M := FinATMData.ofATM atm eState
  rw [rosnerInstance_eq, toCareful2P_mem_BoundedCarefulLTL_iff _ _ _ _ _ _
    (rosnerInstance_wellFormed M c₁ c₂ w)]
  exact ⟨rosner_sound atm eState c₁ c₂ w hspace, rosner_complete atm eState c₁ c₂ w hspace⟩

/-- **Theorem 5 (Lower Bound, `arXiv:2207.09707` Section 4)**: bounded careful cooperative rational
synthesis with LTL objectives (`BoundedCarefulLTL`) is `2EXPTIME`-hard under polynomial-time
many-one reductions. -/
theorem boundedCarefulLTL_twoExpTimeHard :
    TwoExpTimeHard encBoundedCarefulInstance BoundedCarefulLTL := by
  intro α enc A hA
  obtain ⟨k, State, hfin, atm, c₁, c₂, g, hg_poly, hspace, _, hred⟩ :=
    exists_polyTime_aspace_two_pow_of_mem_TwoExpTime hA
  have : Fintype State := Fintype.ofFinite State
  let eState : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  let M : FinATMData k := FinATMData.ofATM atm eState
  refine ⟨fun a => rosnerInstance M c₁ c₂ (g a),
    (computableInPolyTime_rosnerInstance M c₁ c₂).comp hg_poly, fun a => ?_⟩
  exact (hred a).trans (rosnerInstance_mem_BoundedCarefulLTL_iff atm eState c₁ c₂ (g a) (hspace a))

/-- **Theorem 5 (`arXiv:2207.09707` Section 4, `main.tex:1135-1137`)**: bounded careful cooperative
rational synthesis with LTL objectives is `2EXPTIME`-complete when the counters (resources) are
bounded. -/
theorem boundedCarefulLTL_twoExpTimeComplete :
    TwoExpTimeComplete encBoundedCarefulInstance BoundedCarefulLTL :=
  ⟨boundedCarefulLTL_mem_twoExpTime, boundedCarefulLTL_twoExpTimeHard⟩

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Positive non-vacuity witness: a concrete well-formed 2-player, 1-resource `BoundedCarefulLTL`
yes-instance. -/
theorem boundedCarefulLTL_nonempty : BoundedCarefulLTL.Nonempty := by
  refine ⟨toCareful2P 1 0 [true] [[true]] [[]] ltlTT, ?_⟩
  have hwf : (toCareful2P 1 0 [true] [[true]] [[]] ltlTT).WellFormed :=
    toCareful2P_wellFormed ltlTT (by decide) (by decide) rfl rfl (by simp) rfl
  rw [toCareful2P_mem_BoundedCarefulLTL_iff _ _ _ _ _ _ hwf]
  let inst := toCareful2P 1 0 [true] [[true]] [[]] ltlTT
  let G : Arena (Fin inst.numStates) (Fin 2) ℕ := inst.toArena hwf
  refine ⟨{
    move := fun _ _ => ⟨0, by decide⟩
    valid := fun h hh => by
      have h0 : G.histLast (G.mem_Hist_of_mem_HistOf hh) = ⟨0, by decide⟩ :=
        Fin.ext (Nat.lt_one_iff.mp (G.histLast (G.mem_Hist_of_mem_HistOf hh)).isLt)
      change G.edges (G.histLast (G.mem_Hist_of_mem_HistOf hh)) ⟨0, by decide⟩
      rw [h0]
      exact (inst.toArena_edges hwf ⟨0, by decide⟩ ⟨0, by decide⟩).mpr (by decide) }, fun _ => ?_⟩
  change _ ∈ LTLFormula.objective G ltlTT
  rw [LTLFormula.mem_objective_iff, eval_ltlTT]
  trivial

/-- Negative non-vacuity witness: a concrete well-formed 2-player, 1-resource `BoundedCarefulLTL`
no-instance. -/
theorem boundedCarefulLTL_compl_nonempty : BoundedCarefulLTLᶜ.Nonempty := by
  refine ⟨toCareful2P 1 0 [true] [[true]] [[]] ltlFF, ?_⟩
  change toCareful2P 1 0 [true] [[true]] [[]] ltlFF ∉ BoundedCarefulLTL
  have hwf : (toCareful2P 1 0 [true] [[true]] [[]] ltlFF).WellFormed :=
    toCareful2P_wellFormed ltlFF (by decide) (by decide) rfl rfl (by simp) rfl
  rw [toCareful2P_mem_BoundedCarefulLTL_iff _ _ _ _ _ _ hwf]
  rintro ⟨σ₀, hσ₀⟩
  let inst := toCareful2P 1 0 [true] [[true]] [[]] ltlFF
  let G : Arena (Fin inst.numStates) (Fin 2) ℕ := inst.toArena hwf
  let σ₁ : G.Strategy 1 :=
    { move := fun _ _ => ⟨0, by decide⟩
      valid := fun h hh => by
        have h0 : G.histLast (G.mem_Hist_of_mem_HistOf hh) = ⟨0, by decide⟩ :=
          Fin.ext (Nat.lt_one_iff.mp (G.histLast (G.mem_Hist_of_mem_HistOf hh)).isLt)
        change G.edges (G.histLast (G.mem_Hist_of_mem_HistOf hh)) ⟨0, by decide⟩
        rw [h0]
        exact (inst.toArena_edges hwf ⟨0, by decide⟩ ⟨0, by decide⟩).mpr (by decide) }
  have h := (LTLFormula.mem_objective_iff G ltlFF _).mp (hσ₀ σ₁)
  exact (eval_ltlFF G.label _).mp h

end Papers.arxiv_2207_09707
