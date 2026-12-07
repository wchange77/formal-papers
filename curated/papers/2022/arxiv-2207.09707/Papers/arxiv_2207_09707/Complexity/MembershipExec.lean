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

public import Papers.arxiv_2207_09707.Automata.ParityGameBridge
public import Papers.arxiv_2207_09707.Complexity.ExecGames
public import Papers.arxiv_2207_09707.Complexity.ExecPiterman
public import Papers.arxiv_2207_09707.Complexity.ExecUnfolding
import Mathlib.Tactic.Push

/-!
# Executable `2EXPTIME` Decision Procedure for `BoundedCarefulLTL` and Exactness

Defines the plain-list decision procedure `decideBoundedCareful` for bounded careful cooperative
rational synthesis with LTL objectives (Section 4, Theorem 5 of `arXiv:2207.09707`):
1. Unfolds the multi-resource arena into `U := buildUnfoldingTable inst pad`,
2. For each player `i`, builds the Vardi–Wolper NBA and Piterman DPA for `¬(φ_i ∧ ¬◇⊥)`, forms the
   product parity game `buildProdParityGameTable U D_i i pad`, and solves it via `spmWinTable`,
3. Enumerates every winning coalition bitmask `wMask < 2 ^ p`, compiles the coalition LTL formula
   `φ ∧ ¬◇⊥ ∧ ⋀_{i ∈ W} φ_i` to a Vardi–Wolper NBA `B_W`, builds the punishment-guarded product
   graph of `U`, the losing-player DPAs `(D_i)_{i ∉ W}`, and `B_W`, and checks non-emptiness via
   `buchiLassoCheck`,

and proves exact semantic equivalence (`decideBoundedCareful_eq_true_iff`) whenever
`2 ^ (2 ^ padExponent inst) ≤ pad`. The polynomial-time certificate and `2EXPTIME` membership
theorem live in `Complexity.Membership`.

## Main definitions

* `Papers.arxiv_2207_09707.notTokens`, `andTokens`, `liftBotTokens`, `coalitionTokens`:
  Polish-token LTL combinators.
* `Papers.arxiv_2207_09707.buildProdParityGameTable`, `buildPunishEntry`, `buildPunishData`:
  product parity-game construction and Small Progress Measures punishment table.
* `Papers.arxiv_2207_09707.checkCoalition`, `decideBoundedCareful`: complete plain-table
  decision procedure.

## Main results

* `Papers.arxiv_2207_09707.decideBoundedCareful_eq_true_iff`: for
  `2 ^ (2 ^ padExponent inst) ≤ pad`,
  `decideBoundedCareful inst pad = true ↔ inst ∈ BoundedCarefulLTL`.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* D. Fisman, O. Kupferman, Y. Lustig, *Rational Synthesis*, TACAS 2010.
-/

public section

namespace Papers.arxiv_2207_09707

/-! ### Polish-Token LTL Combinators -/

/-- Polish prefix tokens for `¬φ`. -/
@[expose] def notTokens (t : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (1, 0) :: t

/-- Polish prefix tokens for `φ ∧ ψ := ¬(¬φ ∨ ¬ψ)`. -/
@[expose] def andTokens (t1 t2 : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (1, 0) :: (2, 0) :: (1, 0) :: (t1 ++ ((1, 0) :: t2))

theorem andTokens_eq (t1 t2 : List (ℕ × ℕ)) :
    andTokens t1 t2 = (1, 0) :: (2, 0) :: (1, 0) :: (t1 ++ ((1, 0) :: t2)) := by rfl

/-- Polish prefix tokens for `φ ∧ ¬◇(atom bAP)`. -/
@[expose] def liftBotTokens (bAP : ℕ) (t : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  andTokens t [(1, 0), (4, 0), (2, 0), (0, bAP), (1, 0), (0, bAP), (0, bAP)]

/-- Raw conjunction `¬(¬φ ∨ ¬ψ)` using base `LTLFormula` constructors (matching `andTokens`). -/
private def andRaw (φ ψ : LTLFormula ℕ) : LTLFormula ℕ :=
  .not (.or (.not φ) (.not ψ))

/-- Raw careful lift `φ ∧ ¬◇(atom bAP)` using base `LTLFormula` constructors. -/
private def liftBotRaw (bAP : ℕ) (φ : LTLFormula ℕ) : LTLFormula ℕ :=
  andRaw φ (.not (.untl (.or (.atom bAP) (.not (.atom bAP))) (.atom bAP)))

private theorem eval_andRaw_iff {S : Type*} (lab : S → Set ℕ) (ρ : ℕ → S) (φ ψ : LTLFormula ℕ) :
    LTLFormula.eval lab ρ (andRaw φ ψ) ↔ LTLFormula.eval lab ρ φ ∧ LTLFormula.eval lab ρ ψ := by
  simp [andRaw, not_or]

private theorem eval_liftBotRaw_iff {S : Type*} (lab : S → Set ℕ) (ρ : ℕ → S)
    (inst : BoundedCarefulInstance) (φ : LTLFormula ℕ) :
    LTLFormula.eval lab ρ (liftBotRaw (botAP inst) φ) ↔
      LTLFormula.eval lab ρ (liftBotLTL inst φ) := by
  rw [liftBotLTL_eq]
  simp only [liftBotRaw, eval_andRaw_iff, LTLFormula.eval_not, LTLFormula.eval_untl,
    LTLFormula.eval_or, LTLFormula.eval_atom, em, imp_true_iff, and_true,
    LTLFormula.eval_and, LTLFormula.eval_eventually]

/-- Coalition LTL objective `(globalObj ∧ ¬◇⊥) ∧ ⋀_{i ∈ W} playerObjs[i]` in raw constructors. -/
def coalitionFormula (inst : BoundedCarefulInstance) (wMask : ℕ) : LTLFormula ℕ :=
  (List.range inst.playerObjs.length).foldl
    (fun acc i => if testBitNat wMask i then andRaw acc (inst.playerObjs.getD i (.atom 0)) else acc)
    (liftBotRaw (botAP inst) inst.globalObj)

/-- Polish prefix tokens matching `coalitionFormula inst wMask`. -/
@[expose] def coalitionTokens (inst : BoundedCarefulInstance) (wMask : ℕ) : List (ℕ × ℕ) :=
  (List.range inst.playerObjs.length).foldl
    (fun acc i =>
      if testBitNat wMask i then
        andTokens acc (inst.playerObjs.getD i (.atom 0)).toTokens
      else acc)
    (liftBotTokens (botAP inst) inst.globalObj.toTokens)

theorem notTokens_eq (φ : LTLFormula ℕ) : notTokens φ.toTokens = (LTLFormula.not φ).toTokens := by
  simp [notTokens]
private theorem andTokens_eq_raw (φ ψ : LTLFormula ℕ) :
    andTokens φ.toTokens ψ.toTokens = (andRaw φ ψ).toTokens := by simp [andTokens, andRaw]
private theorem liftBotTokens_eq_raw (bAP : ℕ) (φ : LTLFormula ℕ) :
    liftBotTokens bAP φ.toTokens = (liftBotRaw bAP φ).toTokens := by
  simp [liftBotTokens, liftBotRaw, andTokens, andRaw]

theorem coalitionTokens_eq (inst : BoundedCarefulInstance) (wMask : ℕ) :
    coalitionTokens inst wMask = (coalitionFormula inst wMask).toTokens := by
  have haux : ∀ (l : List ℕ) (acc : LTLFormula ℕ),
      l.foldl (fun a i =>
        if testBitNat wMask i then andTokens a (inst.playerObjs.getD i (.atom 0)).toTokens else a)
        acc.toTokens =
      (l.foldl (fun a i =>
        if testBitNat wMask i then andRaw a (inst.playerObjs.getD i (.atom 0)) else a)
        acc).toTokens := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i l ih =>
      intro acc
      simp only [List.foldl_cons]
      split_ifs
      · rw [andTokens_eq_raw]; exact ih _
      · exact ih _
  dsimp only [coalitionTokens, coalitionFormula]
  rw [liftBotTokens_eq_raw]
  exact haux _ _

private theorem foldl_playerObjs_length_le (inst : BoundedCarefulInstance) (wMask : ℕ) :
    (coalitionFormula inst wMask).toTokens.length ≤
      inst.globalObj.toTokens.length +
        inst.playerObjs.foldl (fun acc φ => acc + φ.toTokens.length) 0 +
        20 * (inst.playerObjs.length + 2) := by
  rw [← coalitionTokens_eq]
  have hlen_and : ∀ t1 t2 : List (ℕ × ℕ), (andTokens t1 t2).length = t1.length + t2.length + 4 := by
    intro t1 t2; simp [andTokens]; omega
  have hpref : ∀ (k : ℕ) (hk : k ≤ inst.playerObjs.length) (acc : List (ℕ × ℕ)),
      ((List.range k).foldl (fun a i =>
        if testBitNat wMask i then andTokens a (inst.playerObjs.getD i (.atom 0)).toTokens else a)
        acc).length ≤
      acc.length + (inst.playerObjs.take k).foldl (fun a φ => a + φ.toTokens.length) 0 + 4 * k := by
    intro k
    induction k with
    | zero => intro _ acc; simp
    | succ k ih =>
      intro hk acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have htake : inst.playerObjs.take (k + 1) =
          inst.playerObjs.take k ++ [inst.playerObjs[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega) acc
      have hget : inst.playerObjs.getD k (.atom 0) = inst.playerObjs[k]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      split_ifs
      · rw [hlen_and, hget]
        omega
      · omega
  have hfull := hpref inst.playerObjs.length le_rfl
    (liftBotTokens (botAP inst) inst.globalObj.toTokens)
  rw [List.take_length] at hfull
  have hlift : (liftBotTokens (botAP inst) inst.globalObj.toTokens).length =
      inst.globalObj.toTokens.length + 11 := by
    simp [liftBotTokens, andTokens]
  dsimp only [coalitionTokens]
  omega

private theorem playerObj_negLift_length_le (inst : BoundedCarefulInstance) {i : ℕ}
    (hi : i < inst.playerObjs.length) :
    (LTLFormula.not (liftBotRaw (botAP inst) inst.playerObjs[i])).toTokens.length ≤
      inst.globalObj.toTokens.length +
        inst.playerObjs.foldl (fun acc φ => acc + φ.toTokens.length) 0 +
        20 * (inst.playerObjs.length + 2) := by
  have hle_sum : ∀ (l : List (LTLFormula ℕ)) (init : ℕ),
      ∀ φ ∈ l, φ.toTokens.length ≤ l.foldl (fun a ψ => a + ψ.toTokens.length) init := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons x l ih =>
      intro init φ hφ
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hφ with rfl | hφ
      · have hmono : ∀ (xs : List (LTLFormula ℕ)) (a : ℕ),
            a ≤ xs.foldl (fun b ψ => b + ψ.toTokens.length) a := by
          intro xs; induction xs with
          | nil => intro _; exact le_rfl
          | cons y xs ihx => intro a; simp only [List.foldl_cons]; exact le_trans (by omega) (ihx _)
        exact le_trans (by omega) (hmono l _)
      · exact ih _ φ hφ
  have h1 := hle_sum inst.playerObjs 0 inst.playerObjs[i] (List.getElem_mem hi)
  have h2 : (LTLFormula.not (liftBotRaw (botAP inst) inst.playerObjs[i])).toTokens.length =
      inst.playerObjs[i].toTokens.length + 12 := by
    rw [← notTokens_eq, ← liftBotTokens_eq_raw]
    simp [notTokens, liftBotTokens, andTokens]
  omega

/-! ### Executable Product Parity Game, Punishment Table, and Coalition Checker -/

/-- Default fallback `TableDPA` (used only for out-of-range list lookups). -/
@[expose] def defaultTableDPA : TableDPA := (1, [[]], [[]], 0)

/-- Plain-table product parity game of unfolded arena `U` and deterministic parity automaton `D`
for coalition `-i` punishing player `i`, guarded by unary `pad`. -/
@[expose] def buildProdParityGameTable (U : TableArena) (D : TableDPA) (i pad : ℕ) :
    TableParityGame :=
  let n := if U.1 * D.1 ≤ pad then U.1 * D.1 else 0
  let ownerEven := (List.range n).map fun v => !(U.2.2.1.getD (v / D.1) 0 == i)
  let prio := (List.range n).map fun v =>
    min ((D.2.2.1.getD (v % D.1) []).getD (v / D.1) 0) D.2.2.2
  let edge := (List.range n).map fun v =>
    let u := v / D.1
    let q := v % D.1
    let nxtRaw := (D.2.1.getD q []).getD u 0
    let nxt := if nxtRaw < D.1 then nxtRaw else 0
    (List.range n).map fun v' =>
      (U.2.2.2.1.getD u []).getD (v' / D.1) false && (v' % D.1 == nxt)
  (n, ownerEven, prio, edge, D.2.2.2 + 1)

/-- Build the punishment DPA and Even-winning-region bitvector for player `i` with objective `φ`. -/
@[expose] def buildPunishEntry (U : TableArena) (bAP : ℕ) (φ : LTLFormula ℕ) (i pad : ℕ) :
    TableDPA × List Bool :=
  let prog := compileTokens (notTokens (liftBotTokens bAP φ.toTokens))
  let nba := buildVWNBATable prog U.2.2.2.2 pad
  let dpa := buildPitermanDPATable nba pad
  let pg := buildProdParityGameTable U dpa i pad
  (dpa, spmWinTable pg pad)

/-- Build the punishment `(DPA, EvenWins)` table for all players `i < inst.playerObjs.length`. -/
@[expose] def buildPunishData (inst : BoundedCarefulInstance) (U : TableArena) (pad : ℕ) :
    List (TableDPA × List Bool) :=
  let bAP := botAP inst
  (List.range inst.playerObjs.length).map fun i =>
    buildPunishEntry U bAP (inst.playerObjs.getD i (.atom 0)) i pad

/-- Core Büchi-lasso punishment-product check given precomputed unfolding `U`, punishment data
`punData`, losing-player list `losing`, DPA radices `radQ`, coalition NBA `bW`, and strides `qb`,
`totalN`. -/
@[expose] def checkCoalitionBody (U : TableArena) (punData : List (TableDPA × List Bool))
    (losing radQ : List ℕ) (bW : TableNBA) (qb totalN pad : ℕ) : Bool :=
  let bCard := bW.1
  let init := (List.range totalN).map fun x =>
    let u := x / qb
    let rem := x % qb
    let qCode := rem / bCard
    let b := rem % bCard
    (u == U.2.1) && (qCode == 0) && bW.2.1.getD b false
  let accept := (List.range totalN).map fun x =>
    let rem := x % qb
    let b := rem % bCard
    bW.2.2.1.getD b false
  let edge := (List.range totalN).map fun x =>
    let u := x / qb
    let rem := x % qb
    let qCode := rem / bCard
    let b := rem % bCard
    let qVec := decodeVec radQ qCode
    let own := U.2.2.1.getD u 0
    let nextQVec := (List.range losing.length).map fun k =>
      let i := losing.getD k 0
      let D := (punData.getD i (defaultTableDPA, [])).1
      let nxtRaw := (D.2.1.getD (qVec.getD k 0) []).getD u 0
      if nxtRaw < D.1 then nxtRaw else 0
    let nextQCode := encodeVecCapped radQ nextQVec pad
    let uEdgeRow := U.2.2.2.1.getD u []
    let bTransRow := (bW.2.2.2.getD u []).getD b []
    (List.range totalN).map fun x' =>
      let u' := x' / qb
      let rem' := x' % qb
      let qCode' := rem' / bCard
      let b' := rem' % bCard
      let punOk := (List.range losing.length).all fun k =>
        let i := losing.getD k 0
        if own == i then
          let entry := punData.getD i (defaultTableDPA, [])
          let D := entry.1
          let win := entry.2
          let qi' := nextQVec.getD k 0
          (List.range U.1).all fun u'' =>
            if uEdgeRow.getD u'' false && !(u'' == u') then
              win.getD (u'' * D.1 + qi') false
            else true
        else true
      uEdgeRow.getD u' false && bTransRow.getD b' false && (qCode' == nextQCode) && punOk
  buchiLassoCheck totalN init accept edge

/-- Check whether coalition bitmask `wMask` admits a punishable play in `U` satisfying
`globalObj ∧ ¬◇⊥ ∧ ⋀_{i ∈ W} φ_i`. -/
@[expose] def checkCoalition (inst : BoundedCarefulInstance) (U : TableArena)
    (punData : List (TableDPA × List Bool)) (pad wMask : ℕ) : Bool :=
  let p := inst.playerObjs.length
  let losing := (List.range p).filter fun i => !testBitNat wMask i
  let radQ := losing.map fun i => (punData.getD i (defaultTableDPA, [])).1.1
  let qProd := radixProd radQ pad
  let progW := compileTokens (coalitionTokens inst wMask)
  let bW := buildVWNBATable progW U.2.2.2.2 pad
  let qb := if qProd * bW.1 ≤ pad then qProd * bW.1 else 0
  let totalN := if U.1 * qb ≤ pad then U.1 * qb else 0
  checkCoalitionBody U punData losing radQ bW qb totalN pad

theorem checkCoalition_eq (inst : BoundedCarefulInstance) (U : TableArena)
    (punData : List (TableDPA × List Bool)) (pad wMask : ℕ) :
    checkCoalition inst U punData pad wMask =
      let losing := (List.range inst.playerObjs.length).filter fun i => !testBitNat wMask i
      let radQ := losing.map fun i => (punData.getD i (defaultTableDPA, [])).1.1
      let bW := buildVWNBATable (compileTokens (coalitionTokens inst wMask)) U.2.2.2.2 pad
      let qb := if radixProd radQ pad * bW.1 ≤ pad then radixProd radQ pad * bW.1 else 0
      checkCoalitionBody U punData losing radQ bW qb
        (if U.1 * qb ≤ pad then U.1 * qb else 0) pad := by rfl

/-- Complete executable decision procedure for `BoundedCarefulLTL` guarded by unary budget `pad`. -/
@[expose] def decideBoundedCareful (inst : BoundedCarefulInstance) (pad : ℕ) : Bool :=
  inst.wellFormedBool &&
    (let U := buildUnfoldingTable inst pad
     let punData := buildPunishData inst U pad
     let numCoalitions := cappedPow 2 inst.playerObjs.length pad
     (List.range numCoalitions).any fun wMask => checkCoalition inst U punData pad wMask)

/-! ### Piterman State-Space Upper Bound and Double-Exponential Inequalities -/

private theorem buildPitermanDPATable_numStates_le (T : TableNBA) (pad : ℕ)
    (hinit : T.2.1.length = T.1) (hacc : T.2.2.1.length = T.1) :
    (buildPitermanDPATable T pad).1 ≤ pitTreeCardBound T.1 := by
  let numLbl := T.2.2.2.length
  let A := tableToFinNBA T numLbl
  have hstep_inv : ∀ (trees : List PitTree),
      trees.Nodup → (∀ tr ∈ trees, PitTreeWF A.numStates tr) →
      (pitBFSStep T pad trees).Nodup ∧ ∀ tr ∈ pitBFSStep T pad trees, PitTreeWF A.numStates tr := by
    intro trees hnd hwf
    have hinner : ∀ (tr : PitTree) (_ : PitTreeWF A.numStates tr) (as : List ℕ)
        (_ : ∀ a ∈ as, a < numLbl) (acc : List PitTree),
        acc.Nodup → (∀ x ∈ acc, PitTreeWF A.numStates x) →
        let acc' := as.foldl (fun acc2 a =>
          let nxt := (pitStepTable T tr a).1
          if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
            acc2 ++ [nxt]
          else acc2) acc
        acc'.Nodup ∧ ∀ x ∈ acc', PitTreeWF A.numStates x := by
      intro tr htr as
      induction as with
      | nil => intro _ acc hnd0 hwf0; exact ⟨hnd0, hwf0⟩
      | cons a as iha =>
        intro has acc hnd0 hwf0
        simp only [List.foldl_cons]
        have ha : a < numLbl := has a (List.mem_cons_self ..)
        have hwf_nxt : PitTreeWF A.numStates (pitStepTable T tr a).1 := by
          rw [pitStepTable_eq T numLbl hacc tr ⟨a, ha⟩]; exact pitStep_wf A htr ⟨a, ha⟩
        refine iha (fun x hx => has x (List.mem_cons_of_mem _ hx)) _ ?_ ?_
        · split_ifs with hc
          · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
            have hnot : (pitStepTable T tr a).1 ∉ acc := fun hmem => by
              have hct := List.contains_iff_mem.mpr hmem; rw [hc.1.2] at hct; cases hct
            rw [List.nodup_append]
            exact ⟨hnd0, List.nodup_singleton _, fun x hx y hy => by
              rw [List.mem_singleton.mp hy]; intro heq; subst heq; exact hnot hx⟩
          · exact hnd0
        · split_ifs
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hwf0 x hx
            · rw [List.mem_singleton.mp hx]; exact hwf_nxt
          · exact hwf0
    have houter : ∀ (l acc : List PitTree),
        (∀ tr ∈ l, PitTreeWF A.numStates tr) → acc.Nodup → (∀ x ∈ acc, PitTreeWF A.numStates x) →
        let acc' := l.foldl (fun acc tr =>
          (List.range numLbl).foldl (fun acc2 a =>
            let nxt := (pitStepTable T tr a).1
            if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
              acc2 ++ [nxt]
            else acc2) acc) acc
        acc'.Nodup ∧ ∀ x ∈ acc', PitTreeWF A.numStates x := by
      intro l
      induction l with
      | nil => intro acc _ hnd0 hwf0; exact ⟨hnd0, hwf0⟩
      | cons t0 l ihl =>
        intro acc hl hnd0 hwf0
        simp only [List.foldl_cons]
        obtain ⟨hnd1, hwf1⟩ := hinner t0 (hl t0 (List.mem_cons_self ..)) (List.range numLbl)
          (fun a ha => List.mem_range.mp ha) acc hnd0 hwf0
        exact ihl _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hnd1 hwf1
    exact houter trees trees hwf hnd hwf
  have hiter : ∀ k,
      ((pitBFSStep T pad)^[k] [pitInitTable T]).Nodup ∧
      ∀ tr ∈ (pitBFSStep T pad)^[k] [pitInitTable T], PitTreeWF A.numStates tr := by
    intro k
    induction k with
    | zero =>
      refine ⟨List.nodup_singleton _, fun tr htr => ?_⟩
      rw [List.mem_singleton.mp htr, pitInitTable_eq T numLbl hinit]
      exact pitInit_wf A
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep_inv _ ih.1 ih.2
  have hres := hiter pad
  exact nodup_length_le_pitTreeCardBound hres.1 hres.2

private theorem succ_le_two_pow_of_pos {n : ℕ} (hn : 1 ≤ n) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n => have := ih (by omega); rw [Nat.pow_succ]; omega

private theorem pitTreeCardBound_le_two_pow_two_pow {q M : ℕ} (hq : q ≤ 2 ^ M) :
    pitTreeCardBound q ≤ 2 ^ (2 ^ (2 * M + 2)) := by
  rw [pitTreeCardBound_eq]
  by_cases hq0 : q = 0
  · subst hq0
    simp only [Nat.zero_add, pow_zero, mul_one]
    exact Nat.one_le_two_pow
  · have hq_le : q + 1 ≤ 2 ^ q := succ_le_two_pow_of_pos (Nat.pos_of_ne_zero hq0)
    have hbase : 2 ^ q * (q + 1) ≤ 2 ^ (2 * q) := by
      rw [two_mul, Nat.pow_add]
      exact Nat.mul_le_mul_left _ hq_le
    have hpow : (2 ^ q * (q + 1)) ^ q ≤ 2 ^ (2 * q * q) := by
      calc (2 ^ q * (q + 1)) ^ q ≤ (2 ^ (2 * q)) ^ q := Nat.pow_le_pow_left hbase q
        _ = 2 ^ (2 * q * q) := by rw [← Nat.pow_mul]
    have htot : (q + 1) * (2 ^ q * (q + 1)) ^ q ≤ 2 ^ (3 * q * q) := by
      calc (q + 1) * (2 ^ q * (q + 1)) ^ q
          ≤ 2 ^ q * 2 ^ (2 * q * q) := Nat.mul_le_mul hq_le hpow
        _ = 2 ^ (q + 2 * q * q) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (3 * q * q) := Nat.pow_le_pow_right (by omega) (by
            have : q ≤ q * q := Nat.le_mul_self q
            rw [Nat.mul_assoc 2, Nat.mul_assoc 3]
            omega)
    have hexp : 3 * q * q ≤ 2 ^ (2 * M + 2) := by
      have hqq : q * q ≤ 2 ^ (2 * M) := by
        rw [two_mul, Nat.pow_add]
        exact Nat.mul_le_mul hq hq
      have h4 : 2 ^ (2 * M + 2) = 4 * 2 ^ (2 * M) := by rw [Nat.pow_add]; ring
      rw [Nat.mul_assoc]
      omega
    exact le_trans htot (Nat.pow_le_pow_right (by omega) hexp)

private theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hi),
    Option.getD_some, List.getElem_map, List.getElem_range]

private theorem tableToFinDPA_step_val (D : TableDPA) (n : ℕ) (hq : 0 < D.1)
    (q : Fin D.1) (a : Fin n) :
    ((tableToFinDPA D n hq).step q a).1.val =
      if (D.2.1.getD q.val []).getD a.val 0 < D.1 then
        (D.2.1.getD q.val []).getD a.val 0 else 0 := by
  rw [tableToFinDPA_step_eq]; dsimp only; split_ifs <;> rfl

private theorem two_pow_add_one_le (e : ℕ) : 2 ^ e + 1 ≤ 2 ^ (e + 1) := by
  rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := e); omega
private theorem two_mul_two_pow (e : ℕ) : 2 * 2 ^ e = 2 ^ (e + 1) := by rw [Nat.pow_succ']
private theorem two_pow_add_le_two_pow_two_pow {a b : ℕ} :
    2 ^ a * 2 ^ (2 ^ b) ≤ 2 ^ (2 ^ (a + b + 2)) := by
  rw [← Nat.pow_add]; refine Nat.pow_le_pow_right (by omega) ?_
  have h1 : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
  have h2 : 2 ^ a ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ^ (a + b + 2) = 4 * 2 ^ (a + b) := by rw [Nat.pow_add]; ring
  omega
private theorem prod_list_le_pow {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.prod ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.prod_cons, List.length_cons, Nat.pow_succ']
    exact Nat.mul_le_mul (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem ltl_eval_tableToArena_iff (U : TableArena) (p : ℕ) (hinit : U.2.1 < U.1)
    (hp : 0 < p) (hlen : U.2.2.2.2.length = U.1) (φ : LTLFormula ℕ)
    (π : ℕ → Fin U.1) :
    LTLFormula.eval (tableToArena U p hinit hp).label π φ ↔
      LTLFormula.eval (fun a => {x | a x = true})
        (fun t x => (U.2.2.2.2[(π t).cast hlen.symm]).contains x) φ := by
  have hlab : ∀ t x,
      x ∈ (tableToArena U p hinit hp).label (π t) ↔
        (U.2.2.2.2[(π t).cast hlen.symm]).contains x = true := by
    intro t x
    rw [tableToArena_label, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hlen]; exact (π t).isLt), Option.getD_some]
    rfl
  suffices ∀ (ψ : LTLFormula ℕ) (i : ℕ),
      LTLFormula.eval (tableToArena U p hinit hp).label (LTLFormula.shift π i) ψ ↔
      LTLFormula.eval (fun a => {x | a x = true})
        (LTLFormula.shift (fun t x => (U.2.2.2.2[(π t).cast hlen.symm]).contains x) i) ψ by
    simpa using this φ 0
  intro ψ
  induction ψ with
  | atom x =>
    intro i; simp only [LTLFormula.eval_atom, LTLFormula.shift_apply, Set.mem_ofPred_eq]
    exact hlab i x
  | not ψ ih => intro i; simp only [LTLFormula.eval_not]; exact not_congr (ih i)
  | next ψ ih => intro i; simp only [LTLFormula.eval_next, LTLFormula.shift_shift]; exact ih (i + 1)
  | or ψ₁ ψ₂ ih1 ih2 => intro i; simp only [LTLFormula.eval_or]; exact or_congr (ih1 i) (ih2 i)
  | untl ψ₁ ψ₂ ih1 ih2 =>
    intro i; simp only [LTLFormula.eval_untl, LTLFormula.shift_shift]
    exact exists_congr fun j => and_congr (ih2 (i + j)) (forall₂_congr fun m _ => ih1 (i + m))

private theorem eval_coalitionFormula_iff {S P : Type*} (G : Arena S P ℕ)
    (inst : BoundedCarefulInstance) (hp : inst.playerObjs.length = inst.numPlayers)
    (wMask : ℕ) (π : ℕ → S) :
    π ∈ (coalitionFormula inst wMask).objective G ↔
      π ∈ (liftBotLTL inst inst.globalObj).objective G ∧
      ∀ i : Fin inst.numPlayers, testBitNat wMask i.val = true →
        π ∈ (liftBotLTL inst (inst.playerObjs[i.val]'(by rw [hp]; exact i.isLt))).objective G := by
  have haux : ∀ (k : ℕ) (hk : k ≤ inst.playerObjs.length),
      LTLFormula.eval G.label π
        ((List.range k).foldl
          (fun acc i => if testBitNat wMask i then
            andRaw acc (inst.playerObjs.getD i (.atom 0)) else acc)
          (liftBotRaw (botAP inst) inst.globalObj)) ↔
        LTLFormula.eval G.label π (liftBotLTL inst inst.globalObj) ∧
        ∀ i (hi : i < k), testBitNat wMask i = true →
          LTLFormula.eval G.label π (inst.playerObjs[i]'(by omega)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, eval_liftBotRaw_iff]
      exact ⟨fun h => ⟨h, fun _ hi => by omega⟩, fun h => h.1⟩
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hget : inst.playerObjs.getD k (.atom 0) = inst.playerObjs[k]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      by_cases hb : testBitNat wMask k = true
      · simp only [hb, ↓reduceIte, eval_andRaw_iff, ih (by omega), hget]
        constructor
        · rintro ⟨⟨hg, hall⟩, hk_ok⟩
          refine ⟨hg, fun i hi hbi => ?_⟩
          by_cases hik : i < k
          · exact hall i hik hbi
          · have : i = k := by omega
            subst this; exact hk_ok
        · rintro ⟨hg, hall⟩
          exact ⟨⟨hg, fun i hi hbi => hall i (by omega) hbi⟩, hall k (by omega) hb⟩
      · have hbf : testBitNat wMask k = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, ih (by omega)]
        refine and_congr_right fun _ => ?_
        constructor
        · intro hall i hi hbi
          by_cases hik : i < k
          · exact hall i hik hbi
          · have : i = k := by omega
            subst this; exact (hb hbi).elim
        · intro hall i hi hbi
          exact hall i (by omega) hbi
  rw [LTLFormula.mem_objective_iff, LTLFormula.mem_objective_iff]
  dsimp only [coalitionFormula]
  rw [haux inst.playerObjs.length le_rfl]
  refine and_congr_right fun hglob => ?_
  have hnbot : ¬ LTLFormula.eval G.label π (.eventually (.atom (botAP inst))) := by
    rw [liftBotLTL_eq] at hglob
    simp only [LTLFormula.eval_and, LTLFormula.eval_not] at hglob
    exact hglob.2
  constructor
  · intro hall i hbi
    rw [LTLFormula.mem_objective_iff, liftBotLTL_eq]
    simp only [LTLFormula.eval_and, LTLFormula.eval_not]
    exact ⟨hall i.val (by rw [hp]; exact i.isLt) hbi, hnbot⟩
  · intro hall i hi hbi
    have h1 := hall ⟨i, by omega⟩ hbi
    rw [LTLFormula.mem_objective_iff, liftBotLTL_eq] at h1
    simp only [LTLFormula.eval_and, LTLFormula.eval_not] at h1
    exact h1.1

/-! ### Exact Correctness Theorem for `decideBoundedCareful` -/

/-- **Exactness of `decideBoundedCareful`**: whenever `2 ^ (2 ^ padExponent inst) ≤ pad`,
`decideBoundedCareful inst pad = true ↔ inst ∈ BoundedCarefulLTL`. -/
theorem decideBoundedCareful_eq_true_iff (inst : BoundedCarefulInstance) (pad : ℕ)
    (hpad : 2 ^ (2 ^ padExponent inst) ≤ pad) :
    decideBoundedCareful inst pad = true ↔ inst ∈ BoundedCarefulLTL := by
  dsimp only [decideBoundedCareful]
  rw [Bool.and_eq_true, inst.wellFormedBool_eq_true_iff, mem_BoundedCarefulLTL_iff]
  refine ⟨fun ⟨hwf, hchk⟩ => ⟨hwf, ?_⟩, fun ⟨hwf, hsol⟩ => ⟨hwf, ?_⟩⟩
  all_goals
    set s := inst.edges.length
    set p := inst.playerObjs.length
    set bBits := inst.bounds.foldl (fun acc b => acc + b.bits.length + 1) 0
    set fSum := inst.globalObj.toTokens.length +
      inst.playerObjs.foldl (fun acc φ => acc + φ.toTokens.length) 0 + 20 * (p + 2)
    set F := 4 * fSum
    set M := 2 * F + 1
    set K := s + bBits + 2 * M + 10
    have hpe : padExponent inst = 2 * K + p + 5 := padExponent_eq inst
    have hs_eq : s = inst.numStates := hwf.edges_length
    have hp_eq : p = inst.numPlayers := hwf.playerObjs_length
    have hns : 0 < inst.numStates := hwf.numStates_pos
    have hp_pos : 0 < inst.numPlayers := hwf.numPlayers_pos
    have huCard_bound : 1 + inst.numStates * (inst.bounds.map (· + 1)).prod ≤
        2 ^ (s + bBits + 1) := by
      have h1 := prod_bounds_le_two_pow inst.bounds
      have h2 : inst.numStates ≤ 2 ^ s := by rw [← hs_eq]; exact Nat.lt_two_pow_self.le
      have h3 : inst.numStates * (inst.bounds.map (· + 1)).prod ≤ 2 ^ (s + bBits) := by
        rw [Nat.pow_add]; exact Nat.mul_le_mul h2 h1
      have h4 : 2 ^ (s + bBits + 1) = 2 * 2 ^ (s + bBits) := by rw [Nat.pow_succ]; ring
      have h5 : 1 ≤ 2 ^ (s + bBits) := Nat.one_le_two_pow
      omega
    have hpad_U : 1 + inst.numStates * (inst.bounds.map (· + 1)).prod ≤ pad := by
      have h1 : s + bBits + 1 ≤ 2 ^ padExponent inst :=
        le_trans (by omega) Nat.lt_two_pow_self.le
      exact le_trans huCard_bound (le_trans (Nat.pow_le_pow_right (by omega) h1) hpad)
    set U := buildUnfoldingTable inst pad
    have huCard_eq : U.1 = 1 + inst.numStates * (inst.bounds.map (· + 1)).prod :=
      buildUnfoldingTable_uCard_eq inst hwf pad hpad_U
    have huCard_pos : 0 < U.1 := by omega
    have huCard_le : U.1 ≤ 2 ^ (s + bBits + 1) := by omega
    have huLbl_len : U.2.2.2.2.length = U.1 := by
      dsimp only [U]; rw [buildUnfoldingTable_eq]; simp
    have huOwn_lt : ∀ u : Fin U.1, U.2.2.1.getD u.val 0 < inst.numPlayers := by
      intro u
      have hu := u.isLt
      have hget : U.2.2.1.getD u.val 0 =
          if u.val = 0 then 0
          else min p (inst.ownerList.getD ((u.val -
            1) / radixProd (capBounds inst.bounds pad) pad) 0) := by
        generalize u.val = v at hu ⊢
        dsimp only [U] at hu ⊢
        rw [buildUnfoldingTable_eq] at hu ⊢
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hu),
          Option.getD_some, List.getElem_map, List.getElem_range]
      rw [hget]
      split_ifs
      · exact hp_pos
      · have hprod_le : (inst.bounds.map (· + 1)).prod ≤ pad := by
          have := Nat.le_mul_of_pos_left (inst.bounds.map (· + 1)).prod hns; omega
        have hpos : ∀ m ∈ inst.bounds.map (· + 1), 0 < m := fun m hm => by
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm; omega
        have hrad_eq : radixProd (capBounds inst.bounds pad) pad =
            (inst.bounds.map (· + 1)).prod := by
          rw [capBounds_eq_map_succ hprod_le]; exact radixProd_eq hpos hprod_le
        rw [hrad_eq]
        have hsIdx : (u.val - 1) / (inst.bounds.map (· + 1)).prod < inst.numStates := by
          have hlt : u.val - 1 < inst.numStates * (inst.bounds.map (· + 1)).prod := by omega
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hlen := hwf.ownerList_length
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact lt_of_le_of_lt (min_le_right _ _) (hwf.ownerList_lt (List.getElem_mem _))
    set Ua :=
      tableToArena U inst.numPlayers (buildUnfoldingTable_init_lt inst hwf pad hpad_U) hp_pos
    obtain ⟨hserU, htable_iff⟩ :=
      hasBoundedCarefulSolution_iff_tableArena_nash inst hwf pad hpad_U
    have h2p_le : 2 ^ p ≤ pad := by
      have hp_le : p ≤ 2 ^ padExponent inst := le_trans (by omega) Nat.lt_two_pow_self.le
      exact le_trans (Nat.pow_le_pow_right (by omega) hp_le) hpad
    have hnumCoal : cappedPow 2 p pad = 2 ^ p := cappedPow_eq h2p_le
    -- NBA/DPA/Parity-Game correspondence for every player `i < p`
    set punData := buildPunishData inst U pad
    have hpun_len : punData.length = p := by simp [punData, buildPunishData, p]
    have hpun_spec : ∀ (i : Fin inst.numPlayers),
        let entry := punData.getD i.val (defaultTableDPA, [])
        let D_tab := entry.1
        let win := entry.2
        ∃ (hq : 0 < D_tab.1),
          D_tab.1 ≤ 2 ^ (2 ^ (2 * M + 2)) ∧
          let D := tableToFinDPA D_tab U.1 hq
          let φi := inst.playerObjs[i.val]'(by rw [hwf.playerObjs_length]; exact i.isLt)
          (∀ π : ℕ → Fin U.1, π ∉ (liftBotLTL inst φi).objective Ua ↔ D.Accepts π) ∧
          ∀ (h : List (Fin U.1)) (hh : h ∈ Ua.Hist),
            Ua.CoalitionCanPunish i ((liftBotLTL inst φi).objective Ua) h ↔
              win.getD
                ((Ua.histLast hh).val * D_tab.1 + (D.runList D.init h.dropLast).val) false =
                  true := by
      intro i
      have hi : i.val < p := by rw [hp_eq]; exact i.isLt
      have hget_entry : punData.getD i.val (defaultTableDPA, []) =
          buildPunishEntry U (botAP inst) (inst.playerObjs[i.val]'hi) i.val pad := by
        dsimp only [punData, buildPunishData]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hi),
          Option.getD_some, List.getElem_map, List.getElem_range]
        have hgetφ : inst.playerObjs.getD i.val (.atom 0) = inst.playerObjs[i.val]'hi := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        rw [hgetφ]
      rw [hget_entry]
      set φi := inst.playerObjs[i.val]'hi
      set negφ := LTLFormula.not (liftBotRaw (botAP inst) φi)
      have htok_eq : notTokens (liftBotTokens (botAP inst) φi.toTokens) = negφ.toTokens := by
        rw [liftBotTokens_eq_raw, notTokens_eq]
      set prog := compileTokens negφ.toTokens
      have hL_eq : prog.length = negφ.toTokens.length := compileTokens_length negφ
      have hL_le : prog.length ≤ fSum := by rw [hL_eq]; exact playerObj_negLift_length_le inst hi
      have hL_pos : 1 ≤ prog.length := by rw [hL_eq]; exact negφ.toTokens_length_pos
      have hm_le_2M : (prog.length + 1) * 2 ^ prog.length ≤ 2 ^ M := by
        calc (prog.length + 1) * 2 ^ prog.length
            ≤ 2 ^ prog.length * 2 ^ prog.length :=
              Nat.mul_le_mul_right _ (succ_le_two_pow_of_pos hL_pos)
          _ = 2 ^ (2 * prog.length) := by rw [two_mul, Nat.pow_add]
          _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
      have hm_le_pad : (prog.length + 1) * 2 ^ prog.length ≤ pad := by
        have hM_le : M ≤ 2 ^ padExponent inst := le_trans (by omega) Nat.lt_two_pow_self.le
        exact le_trans hm_le_2M (le_trans (Nat.pow_le_pow_right (by omega) hM_le) hpad)
      set T := buildVWNBATable prog U.2.2.2.2 pad
      have hT_m : T.1 = (prog.length + 1) * 2 ^ prog.length :=
        buildVWNBATable_numStates_eq prog U.2.2.2.2 pad hm_le_pad
      have hT_lens := buildVWNBATable_lengths prog U.2.2.2.2 pad
      have hpit_le_22 : pitTreeCardBound T.1 ≤ 2 ^ (2 ^ (2 * M + 2)) :=
        pitTreeCardBound_le_two_pow_two_pow (by omega)
      have hpit_le_pad : pitTreeCardBound T.1 ≤ pad :=
        le_trans hpit_le_22 (le_trans (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by omega) (by omega))) hpad)
      set D_tab := buildPitermanDPATable T pad
      have hq_pos : 0 < D_tab.1 := buildPitermanDPATable_pos T pad
      have hD_le_pit : D_tab.1 ≤ pitTreeCardBound T.1 :=
        buildPitermanDPATable_numStates_le T pad hT_lens.2.1 hT_lens.2.2.1
      have hD_le_22 : D_tab.1 ≤ 2 ^ (2 ^ (2 * M + 2)) := le_trans hD_le_pit hpit_le_22
      have hN_le_22 : U.1 * D_tab.1 ≤ 2 ^ (2 ^ (s + bBits + 2 * M + 5)) := by
        calc U.1 * D_tab.1
            ≤ 2 ^ (s + bBits + 1) * 2 ^ (2 ^ (2 * M + 2)) := Nat.mul_le_mul huCard_le hD_le_22
          _ ≤ 2 ^ (2 ^ ((s + bBits + 1) + (2 * M + 2) + 2)) := two_pow_add_le_two_pow_two_pow
          _ = 2 ^ (2 ^ (s + bBits + 2 * M + 5)) :=
              congrArg (fun e => 2 ^ (2 ^ e)) (by omega)
      have hN_le_pad : U.1 * D_tab.1 ≤ pad :=
        le_trans hN_le_22 (le_trans (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by omega) (by omega))) hpad)
      set PG_tab := buildProdParityGameTable U D_tab i.val pad
      have hPG_n : PG_tab.1 = U.1 * D_tab.1 := by
        change (if U.1 * D_tab.1 ≤ pad then U.1 * D_tab.1 else 0) = U.1 * D_tab.1
        simp only [hN_le_pad, ↓reduceIte]
      set D := tableToFinDPA D_tab U.1 hq_pos
      have hD_acc : ∀ π : ℕ → Fin U.1, π ∉ (liftBotLTL inst φi).objective Ua ↔ D.Accepts π := by
        intro π
        have hlen_T : T.2.2.2.length = U.1 := by rw [hT_lens.2.2.2, huLbl_len]
        set w : ℕ → Fin T.2.2.2.length := fun t => (π t).cast hlen_T.symm
        have hD_cast : D.Accepts π ↔
            (tableToFinDPA D_tab T.2.2.2.length hq_pos).Accepts w := by
          have hrun : ∀ t, D.runWord π t =
              (tableToFinDPA D_tab T.2.2.2.length hq_pos).runWord w t := by
            intro t
            induction t with
            | zero => rw [FinDPA.runWord_zero, FinDPA.runWord_zero]; rfl
            | succ t iht =>
              rw [FinDPA.runWord_succ, FinDPA.runWord_succ, iht]
              rfl
          have hprio : D.prioWord π =
              (tableToFinDPA D_tab T.2.2.2.length hq_pos).prioWord w := by
            funext t
            rw [FinDPA.prioWord_eq, FinDPA.prioWord_eq, hrun t]
            rfl
          rw [FinDPA.accepts_iff, FinDPA.accepts_iff, hprio]
        rw [hD_cast, tableToFinDPA_buildPitermanDPATable_accepts_iff T pad hT_lens.2.1
          hT_lens.2.2.1 hpit_le_pad w]
        have hnba_cast : (tableToFinNBA T T.2.2.2.length).Accepts w ↔
            (tableToFinNBA T U.2.2.2.2.length).Accepts (fun t => (π t).cast huLbl_len.symm) := by
          rw [FinNBA.accepts_iff, FinNBA.accepts_iff]
          refine exists_congr fun ρ => ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨h1, h2, h3⟩ := (FinNBA.isAcceptingRun_iff (tableToFinNBA T T.2.2.2.length)
              w ρ).mp h
            exact (FinNBA.isAcceptingRun_iff (tableToFinNBA T U.2.2.2.2.length)
              (fun t => (π t).cast huLbl_len.symm) ρ).mpr ⟨h1, h2, h3⟩
          · obtain ⟨h1, h2, h3⟩ := (FinNBA.isAcceptingRun_iff (tableToFinNBA T U.2.2.2.2.length)
              (fun t => (π t).cast huLbl_len.symm) ρ).mp h
            exact (FinNBA.isAcceptingRun_iff (tableToFinNBA T T.2.2.2.length)
              w ρ).mpr ⟨h1, h2, h3⟩
        rw [hnba_cast, tableToFinNBA_buildVWNBATable_accepts_iff prog U.2.2.2.2 pad hm_le_pad,
          evalProg_compileTokens_iff negφ, ← ltl_eval_tableToArena_iff U inst.numPlayers
            (buildUnfoldingTable_init_lt inst hwf pad hpad_U) hp_pos huLbl_len negφ π]
        simp only [negφ, LTLFormula.mem_objective_iff, LTLFormula.eval_not, eval_liftBotRaw_iff]
        rfl
      -- Bound SPM steps `N * spmTop N (2 * T.1 + 2) ≤ pad`
      set N := U.1 * D_tab.1
      have htop_steps : spmTop N (D_tab.2.2.2 + 1) ≤ pad ∧
          N * spmTop N (D_tab.2.2.2 + 1) ≤ pad := by
        have hbd_eq : D_tab.2.2.2 + 1 = 2 * T.1 + 2 := rfl
        have hdiv2 : (D_tab.2.2.2 + 1) / 2 = T.1 + 1 := by omega
        have hN1 : N + 1 ≤ 2 ^ (2 ^ (s + bBits + 2 * M + 6)) := by
          have h1 : N ≤ 2 ^ (2 ^ (s + bBits + 2 * M + 5)) := hN_le_22
          have h2 : 1 ≤ 2 ^ (2 ^ (s + bBits + 2 * M + 5)) := Nat.one_le_two_pow
          have h3 : 2 ^ (s + bBits + 2 * M + 5) + 1 ≤ 2 ^ (s + bBits + 2 * M + 6) :=
            two_pow_add_one_le (s + bBits + 2 * M + 5)
          calc N + 1 ≤ 2 * 2 ^ (2 ^ (s + bBits + 2 * M + 5)) := by omega
            _ = 2 ^ (2 ^ (s + bBits + 2 * M + 5) + 1) := two_mul_two_pow _
            _ ≤ 2 ^ (2 ^ (s + bBits + 2 * M + 6)) := Nat.pow_le_pow_right (by omega) h3
        have hT2 : T.1 + 2 ≤ 2 ^ (M + 2) := by
          have h4 : 2 ^ (M + 2) = 4 * 2 ^ M := by
            rw [Nat.pow_add, show (2 : ℕ) ^ 2 = 4 from rfl, Nat.mul_comm]
          have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
          omega
        have hprod_le : N * spmTop N (D_tab.2.2.2 + 1) ≤ pad := by
          rw [spmTop_eq, hdiv2]
          have hle_pe : s + bBits + 2 * M + 6 + (M + 2) ≤ padExponent inst := by
            rw [hpe]; dsimp only [K]; omega
          calc N * (N + 1) ^ (T.1 + 1)
              ≤ (N + 1) * (N + 1) ^ (T.1 + 1) := Nat.mul_le_mul_right _ (Nat.le_succ N)
            _ = (N + 1) ^ (T.1 + 2) := Nat.pow_succ'.symm
            _ ≤ (2 ^ (2 ^ (s + bBits + 2 * M + 6))) ^ (2 ^ (M + 2)) :=
                le_trans (Nat.pow_le_pow_left hN1 _) (Nat.pow_le_pow_right (by omega) hT2)
            _ = 2 ^ (2 ^ ((s + bBits + 2 * M + 6) + (M + 2))) := by
                rw [← Nat.pow_mul, ← Nat.pow_add]
            _ ≤ 2 ^ (2 ^ padExponent inst) := Nat.pow_le_pow_right (by omega)
                (Nat.pow_le_pow_right (by omega) hle_pe)
            _ ≤ pad := hpad
        have hN_pos : 1 ≤ N := Nat.mul_pos huCard_pos hq_pos
        exact ⟨le_trans (Nat.le_mul_of_pos_left _ hN_pos) hprod_le, hprod_le⟩
      have hpun_eq : ∀ (h : List (Fin U.1)) (hh : h ∈ Ua.Hist),
          Ua.CoalitionCanPunish i ((liftBotLTL inst φi).objective Ua) h ↔
            (spmWinTable PG_tab pad).getD
              ((Ua.histLast hh).val * D_tab.1 + (D.runList D.init h.dropLast).val) false =
                true := by
        classical
        intro h hh
        rw [coalitionCanPunish_iff_evenWins Ua hserU i ((liftBotLTL inst φi).objective Ua) id D
          hD_acc hh]
        have hmap_id : h.dropLast.map id = h.dropLast := List.map_id _
        rw [hmap_id]
        set PG_fin := productParityGame Ua hserU i id D
        have hPG_cast :
            PG_fin.EvenWins (prodVertex (Ua.histLast hh) (D.runList D.init h.dropLast)) ↔
            (spmWinTable PG_tab pad).getD
              ((Ua.histLast hh).val * D_tab.1 + (D.runList D.init h.dropLast).val) false =
                true := by
          let vFin : Fin PG_tab.1 :=
            (prodVertex (Ua.histLast hh) (D.runList D.init h.dropLast)).cast hPG_n.symm
          have hv_val : vFin.val =
              (Ua.histLast hh).val * D_tab.1 + (D.runList D.init h.dropLast).val :=
            prodVertex_val (Ua.histLast hh) (D.runList D.init h.dropLast)
          rw [← hv_val]
          let PG_fin' : FinParityGame PG_tab.1 :=
            { ownerEven := fun v => PG_fin.ownerEven (v.cast hPG_n)
              edge := fun v u => PG_fin.edge (v.cast hPG_n) (u.cast hPG_n)
              prio := fun v => PG_fin.prio (v.cast hPG_n)
              bound := PG_fin.bound
              prio_lt := fun v => PG_fin.prio_lt (v.cast hPG_n)
              serial := fun v =>
                let ⟨u, hu⟩ := PG_fin.serial (v.cast hPG_n)
                ⟨u.cast hPG_n.symm, by simpa using hu⟩ }
          have heq_win :
              PG_fin.EvenWins (prodVertex (Ua.histLast hh) (D.runList D.init h.dropLast)) ↔
              PG_fin'.EvenWins vFin := by
            have hcast_eq : vFin.cast hPG_n =
                prodVertex (Ua.histLast hh) (D.runList D.init h.dropLast) := Fin.ext rfl
            rw [← hcast_eq, PG_fin.evenWins_iff, PG_fin'.evenWins_iff]
            constructor
            · rintro ⟨σ, hvalid, hwin⟩
              refine ⟨fun H => (σ (H.map (Fin.cast hPG_n))).cast hPG_n.symm,
                fun H hne hown => by
                  have h1 := hvalid (H.map (Fin.cast hPG_n)) (by simp [hne])
                    (by simpa [PG_fin', List.getLast_map] using hown)
                  simpa [PG_fin', List.getLast_map] using h1,
                fun V hV0 hplay hconf => by
                  have hplay' : PG_fin.IsPlay (fun t => (V t).cast hPG_n) :=
                    (PG_fin.isPlay_iff _).mpr fun t => (PG_fin'.isPlay_iff _).mp hplay t
                  have hconf' : PG_fin.ConformsEven σ (fun t => (V t).cast hPG_n) :=
                    (PG_fin.conformsEven_iff _ _).mpr fun t hown => by
                      have hc := (PG_fin'.conformsEven_iff _ _).mp hconf t hown
                      have hmap : ((List.range (t + 1)).map V).map (Fin.cast hPG_n) =
                          (List.range (t + 1)).map (fun k => (V k).cast hPG_n) := by
                        rw [List.map_map]; rfl
                      have := congrArg (Fin.cast hPG_n) hc
                      simpa [hmap] using this
                  have hw := hwin (fun t => (V t).cast hPG_n) (by rw [hV0]) hplay' hconf'
                  exact (PG_fin'.evenWinsPlay_iff _).mpr ((PG_fin.evenWinsPlay_iff _).mp hw)⟩
            · rintro ⟨σ, hvalid, hwin⟩
              refine ⟨fun H => (σ (H.map (Fin.cast hPG_n.symm))).cast hPG_n,
                fun H hne hown => by
                  have h1 := hvalid (H.map (Fin.cast hPG_n.symm)) (by simp [hne])
                    (by simpa [PG_fin', List.getLast_map] using hown)
                  simpa [PG_fin', List.getLast_map] using h1,
                fun V hV0 hplay hconf => by
                  have hplay' : PG_fin'.IsPlay (fun t => (V t).cast hPG_n.symm) :=
                    (PG_fin'.isPlay_iff _).mpr fun t => by
                      simpa [PG_fin'] using (PG_fin.isPlay_iff _).mp hplay t
                  have hconf' : PG_fin'.ConformsEven σ (fun t => (V t).cast hPG_n.symm) :=
                    (PG_fin'.conformsEven_iff _ _).mpr fun t hown => by
                      have hc := (PG_fin.conformsEven_iff _ _).mp hconf t
                        (by simpa [PG_fin'] using hown)
                      have hmap : ((List.range (t + 1)).map V).map (Fin.cast hPG_n.symm) =
                          (List.range (t + 1)).map (fun k => (V k).cast hPG_n.symm) := by
                        rw [List.map_map]; rfl
                      have := congrArg (Fin.cast hPG_n.symm) hc
                      simpa [hmap] using this
                  have hw := hwin (fun t => (V t).cast hPG_n.symm) (by rw [hV0]; exact Fin.ext rfl)
                    hplay' hconf'
                  exact (PG_fin.evenWinsPlay_iff _).mpr ((PG_fin'.evenWinsPlay_iff _).mp hw)⟩
          rw [heq_win]
          have hbd_pg : PG_fin'.bound = PG_tab.2.2.2.2 :=
            productParityGame_bound Ua hserU i id D
          have htop1 : spmTop PG_tab.1 PG_fin'.bound ≤ pad := by
            rw [hbd_pg, hPG_n]; exact htop_steps.1
          have htop2 : PG_tab.1 * spmTop PG_tab.1 PG_fin'.bound ≤ pad := by
            rw [hbd_pg, hPG_n]; exact htop_steps.2
          refine (spmWinTable_getD_eq_true_iff PG_tab PG_fin' pad hbd_pg ?_ ?_ ?_
            htop1 htop2 vFin).symm
          · intro v
            have hv := v.isLt
            dsimp only [PG_tab, buildProdParityGameTable] at hv ⊢
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hv),
              Option.getD_some, List.getElem_map, List.getElem_range]
            have hdiv_lt : v.val / D_tab.1 < U.1 :=
              Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (lt_of_lt_of_eq hv hPG_n) (Nat.mul_comm _ _))
            have hown_v := huOwn_lt ⟨v.val / D_tab.1, hdiv_lt⟩
            dsimp only [PG_fin']
            rw [productParityGame_ownerEven]
            dsimp only [Ua]
            rw [tableToArena_owner]
            simp only [Fin.val_cast, hown_v, ↓reduceDIte, ne_eq, Fin.ext_iff]
            by_cases heq : U.2.2.1.getD (v.val / D_tab.1) 0 = i.val
            · rw [heq]; simp
            · rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
          · intro v
            have hv := v.isLt
            dsimp only [PG_tab, buildProdParityGameTable] at hv ⊢
            rw [getD_map_range _ _ 0 hv]
            dsimp only [PG_fin']
            rw [productParityGame_prio Ua hserU i id D hq_pos]
            rfl
          · intro v u
            have hv := v.isLt
            have hu := u.isLt
            have hrow : PG_tab.2.2.2.1.getD v.val [] =
                (List.range PG_tab.1).map fun v' =>
                  (U.2.2.2.1.getD (v.val / D_tab.1) []).getD (v' / D_tab.1) false &&
                    (v' % D_tab.1 ==
                      if (D_tab.2.1.getD (v.val % D_tab.1) []).getD (v.val / D_tab.1) 0 < D_tab.1
                      then (D_tab.2.1.getD (v.val % D_tab.1) []).getD (v.val / D_tab.1) 0 else 0)
                        := by
              dsimp only [PG_tab, buildProdParityGameTable] at hv ⊢
              exact getD_map_range _ _ [] hv
            rw [hrow, getD_map_range _ _ false hu]
            dsimp only [PG_fin']
            rw [productParityGame_edge Ua hserU i id D hq_pos]
            dsimp only [Ua, D]
            rw [tableToArena_edges, tableToFinDPA_step_eq]
            simp only [Fin.val_cast, id_eq]
            rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            refine and_congr Iff.rfl ?_
            split_ifs <;> simp [Fin.ext_iff]
        exact hPG_cast
      dsimp only [buildPunishEntry]
      rw [htok_eq]
      exact ⟨hq_pos, hD_le_22, hD_acc, hpun_eq⟩
    -- Equivalence for a single coalition mask `wMask`
    have hcoal_iff : ∀ wMask : ℕ,
        checkCoalition inst U punData pad wMask = true ↔
          ∃ π ∈ Ua.Plays,
            π ∈ (liftBotLTL inst inst.globalObj).objective Ua ∧
            (∀ i : Fin inst.numPlayers, testBitNat wMask i.val = true →
              π ∈ (liftBotLTL inst
                (inst.playerObjs[i.val]'(by rw [hwf.playerObjs_length]; exact i.isLt))).objective
                Ua) ∧
            (∀ i : Fin inst.numPlayers, testBitNat wMask i.val = false →
              ∀ (t : ℕ) (u'' : Fin U.1),
                Ua.owner (π t) = i → Ua.edges (π t) u'' → u'' ≠ π (t + 1) →
                Ua.CoalitionCanPunish i
                  ((liftBotLTL inst
                    (inst.playerObjs[i.val]'(by rw [hwf.playerObjs_length]; exact i.isLt))
                    ).objective Ua)
                  (Arena.prefixOf π t ++ [u''])) := by
      intro wMask
      set losing := (List.range p).filter fun i => !testBitNat wMask i
      set radQ := losing.map fun i => (punData.getD i (defaultTableDPA, [])).1.1
      set progW := compileTokens (coalitionTokens inst wMask)
      set bW := buildVWNBATable progW U.2.2.2.2 pad
      have hlos_lt : ∀ i ∈ losing, i < inst.numPlayers := fun i hi => by
        have hm := (List.mem_filter.mp hi).1; rw [List.mem_range] at hm; omega
      have hlos_nd : losing.Nodup := List.Nodup.filter _ List.nodup_range
      have hlos_len_le : losing.length ≤ p := by
        simpa [losing] using List.length_filter_le (fun i => !testBitNat wMask i) (List.range p)
      have hradQ_pos : ∀ m ∈ radQ, 0 < m := fun m hm => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
        exact (hpun_spec ⟨i, hlos_lt i hi⟩).choose
      have hradQ_prod_pos : 0 < radQ.prod := List.prod_pos hradQ_pos
      have hradQ_prod_le : radQ.prod ≤ 2 ^ (2 ^ (2 * M + 2 + p)) := by
        have h1 := prod_list_le_pow (B := 2 ^ (2 ^ (2 * M + 2))) (l := radQ) fun m hm => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
          exact (hpun_spec ⟨i, hlos_lt i hi⟩).choose_spec.1
        have hlen : radQ.length ≤ p := by simp only [radQ, List.length_map]; exact hlos_len_le
        calc radQ.prod ≤ (2 ^ (2 ^ (2 * M + 2))) ^ radQ.length := h1
          _ ≤ (2 ^ (2 ^ (2 * M + 2))) ^ p := Nat.pow_le_pow_right Nat.one_le_two_pow hlen
          _ = 2 ^ (p * 2 ^ (2 * M + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]
          _ ≤ 2 ^ (2 ^ p * 2 ^ (2 * M + 2)) :=
              Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
          _ = 2 ^ (2 ^ (2 * M + 2 + p)) := by rw [← Nat.pow_add, Nat.add_comm]
      have hradQ_le_pad : radQ.prod ≤ pad :=
        le_trans hradQ_prod_le (le_trans (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by omega) (by omega))) hpad)
      have hqProd_eq : radixProd radQ pad = radQ.prod := radixProd_eq hradQ_pos hradQ_le_pad
      have hLW_eq : progW.length = (coalitionFormula inst wMask).toTokens.length := by
        dsimp only [progW]; rw [coalitionTokens_eq]; exact compileTokens_length _
      have hLW_le : progW.length ≤ fSum := by
        rw [hLW_eq]; exact foldl_playerObjs_length_le inst wMask
      have hLW_pos : 1 ≤ progW.length := by
        rw [hLW_eq]; exact (coalitionFormula inst wMask).toTokens_length_pos
      have hbCard_le_2M : (progW.length + 1) * 2 ^ progW.length ≤ 2 ^ M := by
        calc (progW.length + 1) * 2 ^ progW.length
            ≤ 2 ^ progW.length * 2 ^ progW.length :=
              Nat.mul_le_mul_right _ (succ_le_two_pow_of_pos hLW_pos)
          _ = 2 ^ (2 * progW.length) := by rw [two_mul, Nat.pow_add]
          _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
      have hbCard_le_pad : (progW.length + 1) * 2 ^ progW.length ≤ pad := by
        have hM_le : M ≤ 2 ^ padExponent inst := le_trans (by omega) Nat.lt_two_pow_self.le
        exact le_trans hbCard_le_2M (le_trans (Nat.pow_le_pow_right (by omega) hM_le) hpad)
      have hbCard_eq : bW.1 = (progW.length + 1) * 2 ^ progW.length :=
        buildVWNBATable_numStates_eq progW U.2.2.2.2 pad hbCard_le_pad
      have hbCard_pos : 0 < bW.1 := by
        rw [hbCard_eq]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
      have hqb_le_22 : radQ.prod * bW.1 ≤ 2 ^ (2 ^ (2 * M + 2 + p + M + 2)) := by
        rw [Nat.mul_comm]
        calc bW.1 * radQ.prod
            ≤ 2 ^ M * 2 ^ (2 ^ (2 * M + 2 + p)) := Nat.mul_le_mul (by omega) hradQ_prod_le
          _ ≤ 2 ^ (2 ^ (M + (2 * M + 2 + p) + 2)) := two_pow_add_le_two_pow_two_pow
          _ = 2 ^ (2 ^ (2 * M + 2 + p + M + 2)) := by congr 2; omega
      have hqb_le_pad : radQ.prod * bW.1 ≤ pad :=
        le_trans hqb_le_22 (le_trans (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by omega) (by omega))) hpad)
      have htot_le_pad : U.1 * (radQ.prod * bW.1) ≤ pad := by
        have h1 : U.1 * (radQ.prod * bW.1) ≤
          2 ^ (2 ^ ((s + bBits + 1) + (2 * M + 2 + p + M + 2) + 2)) :=
          le_trans (Nat.mul_le_mul huCard_le hqb_le_22) two_pow_add_le_two_pow_two_pow
        exact le_trans h1 (le_trans (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by omega) (by omega))) hpad)
      have hqb_eq : (if radixProd radQ pad * bW.1 ≤ pad then radixProd radQ pad * bW.1 else 0) =
          radQ.prod * bW.1 := by simp only [hqProd_eq, hqb_le_pad, ↓reduceIte]
      have htot_eq : (if U.1 * (if radixProd radQ pad * bW.1 ≤
        pad then radixProd radQ pad * bW.1 else 0)
          ≤ pad then U.1 * (if radixProd radQ pad * bW.1 ≤
            pad then radixProd radQ pad * bW.1 else 0)
          else 0) = U.1 * (radQ.prod * bW.1) := by simp only [hqb_eq, htot_le_pad, ↓reduceIte]
      set qb := radQ.prod * bW.1
      set totalN := U.1 * qb
      have hqb_pos : 0 < qb := Nat.mul_pos hradQ_prod_pos hbCard_pos
      -- Unfold `checkCoalition` to `buchiLassoCheck_eq_true_iff`
      have hchk_eq : checkCoalition inst U punData pad wMask =
          checkCoalitionBody U punData losing radQ bW qb totalN pad := by
        dsimp only [checkCoalition]
        change checkCoalitionBody U punData losing radQ bW
          (if radixProd radQ pad * bW.1 ≤ pad then radixProd radQ pad * bW.1 else 0)
          (if U.1 * (if radixProd radQ pad * bW.1 ≤ pad then radixProd radQ pad * bW.1 else 0)
            ≤ pad then U.1 * (if radixProd radQ pad * bW.1 ≤ pad then
              radixProd radQ pad * bW.1 else 0) else 0) pad = _
        have htot_qb : U.1 * qb ≤ pad := htot_le_pad
        rw [hqb_eq]
        simp only [htot_qb, ↓reduceIte]
        rfl
      rw [hchk_eq]
      dsimp only [checkCoalitionBody]
      rw [buchiLassoCheck_eq_true_iff]
      -- Helper to unpack coordinates of a vertex `x < totalN`
      have hget_init : ∀ x : Fin totalN,
          (((List.range totalN).map fun y =>
            (y / qb == U.2.1) && ((y % qb) / bW.1 == 0) && bW.2.1.getD ((y % qb) % bW.1) false).getD
            x.val false = true) ↔
          x.val / qb = U.2.1 ∧ (x.val % qb) / bW.1 = 0 ∧
            bW.2.1.getD ((x.val % qb) % bW.1) false = true := fun x => by
        rw [getD_map_range totalN _ false x.isLt]
        simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
      have hget_acc : ∀ x : Fin totalN,
          (((List.range totalN).map fun y => bW.2.2.1.getD ((y % qb) % bW.1) false).getD
            x.val false = true) ↔
          bW.2.2.1.getD ((x.val % qb) % bW.1) false = true := fun x => by
        rw [getD_map_range totalN _ false x.isLt]
      -- Prove both directions of `checkCoalition`
      constructor
      · rintro ⟨ρ, hρ_init, hρ_edge, hρ_acc⟩
        let uOf : Fin totalN → Fin U.1 := fun x =>
          ⟨x.val / qb, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (Nat.mul_comm _ _))⟩
        let qOf : Fin totalN → ℕ := fun x => (x.val % qb) / bW.1
        let bOf : Fin totalN → Fin bW.1 := fun x => ⟨(x.val % qb) % bW.1, Nat.mod_lt _ hbCard_pos⟩
        have hqOf_lt : ∀ x, qOf x < radQ.prod := fun x =>
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Nat.mod_lt x.val hqb_pos) (Nat.mul_comm _ _))
        let π : ℕ → Fin U.1 := fun t => uOf (ρ t)
        have hinit0 := (hget_init (ρ 0)).mp hρ_init
        have hedge_t : ∀ t,
            Ua.edges (π t) (π (t + 1)) ∧
            ((bW.2.2.2.getD (π t).val []).getD (bOf (ρ t)).val []).getD (bOf (ρ (t +
              1))).val false =
              true ∧
            qOf (ρ (t + 1)) =
              encodeVecCapped radQ ((List.range losing.length).map fun k =>
                let i := losing.getD k 0
                let D := (punData.getD i (defaultTableDPA, [])).1
                let nxtRaw := (D.2.1.getD ((decodeVec radQ (qOf (ρ t))).getD k 0) []).getD
                  (π t).val 0
                if nxtRaw < D.1 then nxtRaw else 0) pad ∧
            ∀ k (hk : k < losing.length),
              U.2.2.1.getD (π t).val 0 = losing[k]'hk →
              ∀ u'' : Fin U.1, Ua.edges (π t) u'' → u'' ≠ π (t + 1) →
                let i := losing[k]'hk
                let entry := punData.getD i (defaultTableDPA, [])
                let D := entry.1
                let nxtRaw := (D.2.1.getD ((decodeVec radQ (qOf (ρ t))).getD k 0) []).getD
                  (π t).val 0
                let qi' := if nxtRaw < D.1 then nxtRaw else 0
                entry.2.getD (u''.val * D.1 + qi') false = true := by
          intro t
          have ht := hρ_edge t
          rw [getD_map_range totalN _ [] (ρ t).isLt,
            getD_map_range totalN _ false (ρ (t + 1)).isLt] at ht
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ht
          refine ⟨ht.1.1.1, ht.1.1.2, ht.1.2, fun k hk hown u'' hu'' hne => ?_⟩
          have hk_all := ht.2 k hk
          have hgetL : losing.getD k 0 = losing[k]'hk := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          rw [hgetL] at hk_all
          have hown' : U.2.2.1.getD ((ρ t).val / qb) 0 = losing[k]'hk := hown
          simp only [hown', ↓reduceIte, List.all_eq_true, List.mem_range] at hk_all
          have hu_all := hk_all u''.val u''.isLt
          have hne_val : u''.val ≠ (ρ (t + 1)).val / qb := fun h => hne (Fin.ext h)
          have hu_edge : (U.2.2.2.1.getD ((ρ t).val / qb) []).getD u''.val false = true := hu''
          split_ifs at hu_all with hcond
          · have hget_nxt : ((List.range losing.length).map fun k' =>
                let i := losing.getD k' 0
                let D := (punData.getD i (defaultTableDPA, [])).1
                let nxtRaw := (D.2.1.getD ((decodeVec radQ (qOf (ρ t))).getD k' 0) []).getD
                  (π t).val 0
                if nxtRaw < D.1 then nxtRaw else 0).getD k 0 =
                (let D := (punData.getD (losing[k]'hk) (defaultTableDPA, [])).1
                 let nxtRaw := (D.2.1.getD ((decodeVec radQ (qOf (ρ t))).getD k 0) []).getD
                   (π t).val 0
                 if nxtRaw < D.1 then nxtRaw else 0) := by
              rw [getD_map_range _ _ 0 hk, hgetL]
            dsimp only [qOf, π, uOf] at hget_nxt ⊢
            rw [hget_nxt] at hu_all
            exact hu_all
          · exact (hcond ⟨hu_edge, by
              rw [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hne_val⟩).elim
        have hπ_plays : π ∈ Ua.Plays := Ua.mem_Plays_iff.mpr
          ⟨Fin.ext hinit0.1, fun t => (hedge_t t).1⟩
        -- Show `bOf ∘ ρ` is an accepting run of `bW` on `π`
        have hcoal_sat : π ∈ (coalitionFormula inst wMask).objective Ua := by
          have hb_acc : (tableToFinNBA bW U.2.2.2.2.length).Accepts
              (fun t => (π t).cast huLbl_len.symm) := by
            rw [FinNBA.accepts_iff]
            refine ⟨bOf ∘ ρ, (FinNBA.isAcceptingRun_iff _ _ _).mpr ⟨hinit0.2.2, fun t => ?_, ?_⟩⟩
            · exact (hedge_t t).2.1
            · intro N
              obtain ⟨t, htN, hacc_t⟩ := hρ_acc N
              exact ⟨t, htN, (hget_acc (ρ t)).mp hacc_t⟩
          rw [tableToFinNBA_buildVWNBATable_accepts_iff progW U.2.2.2.2 pad hbCard_le_pad] at hb_acc
          have hprog_eq : progW = compileTokens (coalitionFormula inst wMask).toTokens := by
            dsimp only [progW]; rw [coalitionTokens_eq]
          rw [hprog_eq, evalProg_compileTokens_iff] at hb_acc
          rw [LTLFormula.mem_objective_iff, ltl_eval_tableToArena_iff U inst.numPlayers _ hp_pos
            huLbl_len]
          exact hb_acc
        obtain ⟨hglob_sat, hwin_sat⟩ :=
          (eval_coalitionFormula_iff Ua inst hp_eq wMask π).mp hcoal_sat
        -- Track `decodeVec radQ (qOf (ρ t))` against `D_i.runWord π t`
        have hq_track : ∀ t k (hk : k < losing.length),
            let i : Fin inst.numPlayers := ⟨losing[k]'hk, hlos_lt _ (List.getElem_mem hk)⟩
            let D_tab := (punData.getD i.val (defaultTableDPA, [])).1
            let hq := (hpun_spec i).choose
            (decodeVec radQ (qOf (ρ t))).getD k 0 = (tableToFinDPA D_tab U.1 hq).runWord π t := by
          intro t
          induction t with
          | zero =>
            intro k hk
            dsimp only [qOf]
            rw [hinit0.2.1, decodeVec_zero, FinDPA.runWord_zero]
            rfl
          | succ t iht =>
            intro k hk
            have hq_next := (hedge_t t).2.2.1
            have hlt_vec : ∀ j (hj : j < radQ.length),
                ((List.range losing.length).map fun k' =>
                  let i := losing.getD k' 0
                  let D := (punData.getD i (defaultTableDPA, [])).1
                  let nxtRaw := (D.2.1.getD ((decodeVec radQ (qOf (ρ t))).getD k' 0) []).getD
                    (π t).val 0
                  if nxtRaw < D.1 then nxtRaw else 0).getD j 0 < radQ[j] := by
              intro j hj
              have hj' : j < losing.length := by simpa [radQ] using hj
              have hgetL : losing.getD j 0 = losing[j]'hj' := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
              rw [getD_map_range _ _ 0 hj', hgetL]
              simp only [radQ, List.getElem_map]
              have hpos_j := (hpun_spec ⟨losing[j]'hj', hlos_lt _ (List.getElem_mem hj')⟩).choose
              split_ifs with hlt
              · exact hlt
              · exact hpos_j
            dsimp only
            rw [hq_next, decodeVec_encodeVecCapped hradQ_pos hlt_vec hradQ_le_pad k
              (by simp only [radQ, List.length_map]; exact hk)]
            have hgetL : losing.getD k 0 = losing[k]'hk := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
            rw [getD_map_range _ _ 0 hk, hgetL, iht k hk, FinDPA.runWord_succ,
              tableToFinDPA_step_val]
        refine ⟨π, hπ_plays, hglob_sat, hwin_sat, fun i hi_false t u'' hown hu'' hne => ?_⟩
        have hi_mem : i.val ∈ losing := by
          rw [List.mem_filter, List.mem_range]
          exact ⟨by omega, by simp [hi_false]⟩
        obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hi_mem
        have hown_nat : U.2.2.1.getD (π t).val 0 = losing[k]'hk := by
          have h1 := congrArg Fin.val hown
          have hlt := huOwn_lt (π t)
          dsimp only [Ua] at h1
          rw [tableToArena_owner] at h1
          simp only [hlt, ↓reduceDIte] at h1
          omega
        have hwin_bit := (hedge_t t).2.2.2 k hk hown_nat u'' hu'' hne
        have hhist : Arena.prefixOf π t ++ [u''] ∈ Ua.Hist := by
          have hp_mem := Ua.prefixOf_mem_Hist hπ_plays t
          have hlast := Ua.histLast_prefixOf hπ_plays t
          exact Ua.append_mem_Hist_of_isSerial hserU hp_mem (by rwa [hlast])
        have hlast_h : Ua.histLast hhist = u'' := by
          rw [Ua.histLast_eq_getLast]; simp
        have hdrop_h : (Arena.prefixOf π t ++ [u'']).dropLast = Arena.prefixOf π t := by simp
        obtain ⟨hq, _, _, hpun_iff⟩ := hpun_spec i
        rw [hpun_iff _ hhist, hlast_h, hdrop_h]
        have hrun_eq : (tableToFinDPA (punData.getD i.val (defaultTableDPA, [])).1 U.1 hq).runList
            (tableToFinDPA (punData.getD i.val (defaultTableDPA, [])).1 U.1 hq).init
            (Arena.prefixOf π t) =
            (tableToFinDPA (punData.getD i.val (defaultTableDPA, [])).1 U.1 hq).runWord π (t +
              1) := by
          rw [FinDPA.runWord_eq_runList]
          congr 1
          apply List.ext_getElem
          · simp
          · intro r _ _; simp [Arena.getElem_prefixOf]
        rw [hrun_eq, FinDPA.runWord_succ, tableToFinDPA_step_val]
        have hqt_i : (decodeVec radQ (qOf (ρ t))).getD k 0 =
            ((tableToFinDPA (punData.getD i.val (defaultTableDPA, [])).1 U.1 hq).runWord π t).val
            := by
          have hqt := hq_track t k hk
          dsimp only at hqt
          have hirr : ∀ (j1 j2 : ℕ) (_ : j1 = j2)
              (hq1 : 0 < (punData.getD j1 (defaultTableDPA, [])).1.1)
              (hq2 : 0 < (punData.getD j2 (defaultTableDPA, [])).1.1),
              ((tableToFinDPA (punData.getD j1 (defaultTableDPA, [])).1 U.1 hq1).runWord π t).val =
              ((tableToFinDPA (punData.getD j2 (defaultTableDPA, [])).1 U.1 hq2).runWord π t).val
              := by
            rintro _ _ rfl _ _; rfl
          exact hqt.trans (hirr _ _ hki _ hq)
        simp only [hki] at hwin_bit
        rw [hqt_i] at hwin_bit
        exact hwin_bit
      · rintro ⟨π, hπ_plays, hglob_sat, hwin_sat, hpun_all⟩
        have hcoal_sat : π ∈ (coalitionFormula inst wMask).objective Ua :=
          (eval_coalitionFormula_iff Ua inst hp_eq wMask π).mpr ⟨hglob_sat, hwin_sat⟩
        have hb_acc : (tableToFinNBA bW U.2.2.2.2.length).Accepts
            (fun t => (π t).cast huLbl_len.symm) := by
          rw [tableToFinNBA_buildVWNBATable_accepts_iff progW U.2.2.2.2 pad hbCard_le_pad]
          have hprog_eq : progW = compileTokens (coalitionFormula inst wMask).toTokens := by
            dsimp only [progW]; rw [coalitionTokens_eq]
          rw [hprog_eq, evalProg_compileTokens_iff,
            ← ltl_eval_tableToArena_iff U inst.numPlayers
              (buildUnfoldingTable_init_lt inst hwf pad hpad_U) hp_pos huLbl_len]
          exact (LTLFormula.mem_objective_iff _ _ _).mp hcoal_sat
        obtain ⟨ρb, hρb_run⟩ := (FinNBA.accepts_iff _ _).mp hb_acc
        obtain ⟨hρb_init, hρb_step, hρb_acc⟩ := (FinNBA.isAcceptingRun_iff _ _ _).mp hρb_run
        have hρb_lt : ∀ t, (ρb t).val < bW.1 := fun t => (ρb t).isLt
        -- Build joint run `ρ : ℕ → Fin totalN` from `π`, DPA traces, and `ρb`
        let qVecAt : ℕ → List ℕ := fun t =>
          (List.range losing.length).map fun k =>
            if hk : k < losing.length then
              let i : Fin inst.numPlayers := ⟨losing[k]'hk, hlos_lt _ (List.getElem_mem hk)⟩
              let D_tab := (punData.getD i.val (defaultTableDPA, [])).1
              let hq := (hpun_spec i).choose
              ((tableToFinDPA D_tab U.1 hq).runWord π t).val
            else 0
        have hqVec_lt : ∀ t r (hr : r < radQ.length), (qVecAt t).getD r 0 < radQ[r] := by
          intro t r hr
          have hr' : r < losing.length := by simpa [radQ] using hr
          dsimp only [qVecAt]
          rw [getD_map_range _ _ 0 hr']
          simp only [hr', ↓reduceDIte, radQ, List.getElem_map]
          exact ((tableToFinDPA _ U.1 _).runWord π t).isLt
        let qCodeAt : ℕ → ℕ := fun t => encodeVecCapped radQ (qVecAt t) pad
        have hqCode_lt : ∀ t, qCodeAt t < radQ.prod := fun t =>
          encodeVecCapped_lt hradQ_pos (hqVec_lt t) hradQ_le_pad
        let ρ : ℕ → Fin totalN := fun t =>
          ⟨(π t).val * qb + qCodeAt t * bW.1 + (ρb t).val, by
            have h1 : qCodeAt t * bW.1 + (ρb t).val < qb := by
              have hmul : (qCodeAt t + 1) * bW.1 ≤ radQ.prod * bW.1 :=
                Nat.mul_le_mul_right _ (hqCode_lt t)
              rw [Nat.add_mul, Nat.one_mul] at hmul
              have := hρb_lt t; omega
            have h2 : ((π t).val + 1) * qb ≤ U.1 * qb := Nat.mul_le_mul_right _ (π t).isLt
            rw [Nat.add_mul, Nat.one_mul] at h2
            omega⟩
        have hρ_decode : ∀ t,
            (ρ t).val / qb = (π t).val ∧
            ((ρ t).val % qb) / bW.1 = qCodeAt t ∧
            ((ρ t).val % qb) % bW.1 = (ρb t).val := by
          intro t
          have hrem_lt : qCodeAt t * bW.1 + (ρb t).val < qb := by
            have hmul : (qCodeAt t + 1) * bW.1 ≤ radQ.prod * bW.1 :=
              Nat.mul_le_mul_right _ (hqCode_lt t)
            rw [Nat.add_mul, Nat.one_mul] at hmul
            have := hρb_lt t; omega
          have hval : (ρ t).val = (qCodeAt t * bW.1 + (ρb t).val) + qb * (π t).val := by
            dsimp only [ρ]; rw [Nat.mul_comm qb]; omega
          have hdiv1 : (ρ t).val / qb = (π t).val := by
            rw [hval, Nat.add_mul_div_left _ _ hqb_pos, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
          have hmod1 : (ρ t).val % qb = qCodeAt t * bW.1 + (ρb t).val := by
            rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
          have hval2 : (ρ t).val % qb = (ρb t).val + bW.1 * qCodeAt t := by
            rw [hmod1, Nat.mul_comm, Nat.add_comm]
          have hdiv2 : ((ρ t).val % qb) / bW.1 = qCodeAt t := by
            rw [hval2, Nat.add_mul_div_left _ _ hbCard_pos, Nat.div_eq_of_lt (hρb_lt t),
              Nat.zero_add]
          have hmod2 : ((ρ t).val % qb) % bW.1 = (ρb t).val := by
            rw [hval2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hρb_lt t)]
          exact ⟨hdiv1, hdiv2, hmod2⟩
        refine ⟨ρ, ?_, ?_, ?_⟩
        · rw [hget_init (ρ 0)]
          obtain ⟨h1, h2, h3⟩ := hρ_decode 0
          refine ⟨by rw [h1, Ua.mem_Plays_init hπ_plays]; rfl, ?_, by rw [h3]; exact hρb_init⟩
          rw [h2]
          have hq0 : qVecAt 0 = decodeVec radQ 0 := by
            apply List.ext_getElem
            · simp [qVecAt, decodeVec_length, radQ]
            · intro k hk1 hk2
              have hk' : k < losing.length := by simpa [qVecAt] using hk1
              dsimp only [qVecAt]
              rw [List.getElem_map, List.getElem_range]
              simp only [hk', ↓reduceDIte, FinDPA.runWord_zero]
              have hz := decodeVec_zero radQ k
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some] at hz
              exact hz.symm
          dsimp only [qCodeAt]
          rw [hq0, encodeVecCapped_decodeVec hradQ_pos hradQ_prod_pos hradQ_le_pad]
        · intro t
          rw [getD_map_range totalN _ [] (ρ t).isLt,
            getD_map_range totalN _ false (ρ (t + 1)).isLt]
          obtain ⟨hu_t, hq_t, hb_t⟩ := hρ_decode t
          obtain ⟨hu_t1, hq_t1, hb_t1⟩ := hρ_decode (t + 1)
          simp only [hu_t, hq_t, hb_t, hu_t1, hq_t1, hb_t1, Bool.and_eq_true, beq_iff_eq,
            List.all_eq_true, List.mem_range]
          have hnxt_eq : ((List.range losing.length).map fun k =>
              let i := losing.getD k 0
              let D := (punData.getD i (defaultTableDPA, [])).1
              let nxtRaw := (D.2.1.getD ((decodeVec radQ (qCodeAt t)).getD k 0) []).getD
                (π t).val 0
              if nxtRaw < D.1 then nxtRaw else 0) = qVecAt (t + 1) := by
            apply List.ext_getElem
            · simp [qVecAt]
            · intro k hk1 _
              have hk' : k < losing.length := by simpa using hk1
              have hgetL : losing.getD k 0 = losing[k]'hk' := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
              have hdec_k := decodeVec_encodeVecCapped hradQ_pos (hqVec_lt t) hradQ_le_pad k
                (by simp only [radQ, List.length_map]; exact hk')
              have hq_k : (qVecAt t).getD k 0 =
                  ((tableToFinDPA (punData.getD (losing[k]'hk') (defaultTableDPA, [])).1 U.1
                    (hpun_spec ⟨losing[k]'hk', hlos_lt _ (List.getElem_mem hk')⟩).choose).runWord
                    π t).val := by
                dsimp only [qVecAt]
                rw [getD_map_range _ _ 0 hk']
                simp [hk']
              dsimp only [qVecAt]
              rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_range]
              simp only [hk', ↓reduceDIte, hgetL, qCodeAt, hdec_k, hq_k, FinDPA.runWord_succ,
                tableToFinDPA_step_val]
          refine ⟨⟨⟨Ua.mem_Plays_edge hπ_plays t, hρb_step t⟩, ?_⟩, fun k hk => ?_⟩
          · rw [hnxt_eq]
          · have hgetL : losing.getD k 0 = losing[k]'hk := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
            rw [hgetL]
            split_ifs with hown_eq
            · simp only [List.all_eq_true, List.mem_range]
              intro u'' hu''
              split_ifs with hc
              · simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hc
                set i : Fin inst.numPlayers := ⟨losing[k]'hk, hlos_lt _ (List.getElem_mem hk)⟩
                have hi_false : testBitNat wMask i.val = false := by
                  have hm := (List.mem_filter.mp (List.getElem_mem hk)).2
                  simpa [i] using hm
                have hown_Ua : Ua.owner (π t) = i := by
                  apply Fin.ext
                  have hlt := huOwn_lt (π t)
                  dsimp only [Ua]
                  rw [tableToArena_owner]
                  simp only [hlt, ↓reduceDIte]
                  exact hown_eq
                have hpun_i := hpun_all i hi_false t ⟨u'', hu''⟩ hown_Ua hc.1
                  (fun heq => hc.2 (congrArg Fin.val heq))
                have hhist : Arena.prefixOf π t ++ [(⟨u'', hu''⟩ : Fin U.1)] ∈ Ua.Hist := by
                  have hp_mem := Ua.prefixOf_mem_Hist hπ_plays t
                  have hlast := Ua.histLast_prefixOf hπ_plays t
                  exact Ua.append_mem_Hist_of_isSerial hserU hp_mem (by rw [hlast]; exact hc.1)
                have hlast_h : Ua.histLast hhist = (⟨u'', hu''⟩ : Fin U.1) := by
                  rw [Ua.histLast_eq_getLast]; simp
                have hdrop_h : (Arena.prefixOf π t ++ [(⟨u'', hu''⟩ : Fin U.1)]).dropLast =
                    Arena.prefixOf π t := by simp
                obtain ⟨hq, _, _, hpun_iff⟩ := hpun_spec i
                have hwin_ok := (hpun_iff _ hhist).mp hpun_i
                rw [hlast_h, hdrop_h] at hwin_ok
                have hrun_eq : (tableToFinDPA (punData.getD i.val (defaultTableDPA, [])).1 U.1
                    hq).runList
                    (tableToFinDPA (punData.getD i.val (defaultTableDPA, [])).1 U.1 hq).init
                    (Arena.prefixOf π t) =
                    (tableToFinDPA (punData.getD i.val (defaultTableDPA, [])).1 U.1 hq).runWord
                      π (t + 1) := by
                  rw [FinDPA.runWord_eq_runList]
                  congr 1
                  apply List.ext_getElem
                  · simp
                  · intro r _ _; simp [Arena.getElem_prefixOf]
                rw [hrun_eq] at hwin_ok
                have hget_qi' : (qVecAt (t + 1)).getD k 0 =
                    ((tableToFinDPA (punData.getD i.val (defaultTableDPA, [])).1 U.1 hq).runWord
                      π (t + 1)).val := by
                  dsimp only [qVecAt]
                  rw [getD_map_range losing.length _ 0 hk]
                  simp [hk, i]
                rw [hnxt_eq, hget_qi']
                exact hwin_ok
              · rfl
            · rfl
        · intro N
          obtain ⟨t, htN, hacc_t⟩ := hρb_acc N
          refine ⟨t, htN, (hget_acc (ρ t)).mpr ?_⟩
          rw [(hρ_decode t).2.2]
          exact hacc_t
  · -- `(→)` from `wMask < 2 ^ p`
    rw [htable_iff, Ua.exists_nash_iff_exists_punishable_play hserU]
    simp only [hnumCoal, List.any_eq_true, List.mem_range, hcoal_iff] at hchk
    obtain ⟨wMask, _, π, hπ, hglob, hwin, hpun⟩ := hchk
    refine ⟨{i | testBitNat wMask i.val = true}, π, hπ, hglob,
      fun i hi => hwin i hi,
      fun i hi t u'' hown hu'' hne => hpun i (Bool.eq_false_iff.mpr hi) t u'' hown hu'' hne⟩
  · -- `(←)` encode `W : Set (Fin inst.numPlayers)` as `wMask < 2 ^ p`
    rw [htable_iff, Ua.exists_nash_iff_exists_punishable_play hserU] at hsol
    simp only [hnumCoal, List.any_eq_true, List.mem_range, hcoal_iff]
    obtain ⟨W, π, hπ, hglob, hwin, hpun⟩ := hsol
    classical
    let wMask : ℕ := (List.range p).foldl
      (fun acc i => if h : i < inst.numPlayers then
        if (⟨i, h⟩ : Fin inst.numPlayers) ∈ W then acc + 2 ^ i else acc else acc) 0
    have hwMask_spec : ∀ k (hk : k ≤ p),
        let m := (List.range k).foldl
          (fun acc i => if h : i < inst.numPlayers then
            if (⟨i, h⟩ : Fin inst.numPlayers) ∈ W then acc + 2 ^ i else acc else acc) 0
        m < 2 ^ k ∧
        ∀ j (hj : j < k), testBitNat m j = decide ((⟨j, by omega⟩ : Fin inst.numPlayers) ∈ W) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨by simp, fun _ hj => by omega⟩
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hm_lt, hm_bits⟩ := ih (by omega)
        set m := (List.range k).foldl (fun acc i => if h : i < inst.numPlayers then
          if (⟨i, h⟩ : Fin inst.numPlayers) ∈ W then acc + 2 ^ i else acc else acc) 0
        have hlt_p : k < inst.numPlayers := by omega
        simp only [hlt_p, ↓reduceDIte]
        have hbit_add : ∀ a j, a < 2 ^ k → j < k →
            testBitNat (a + 2 ^ k) j = testBitNat a j := by
          intro a j ha hj; rw [testBitNat_eq, testBitNat_eq]
          have hsub : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' hj.le]
          have h2 : 2 ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
            conv_lhs => rw [show k - j = (k - j - 1) + 1 by omega]
            rw [Nat.pow_succ']
          rw [hsub, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), h2, Nat.add_mul_mod_self_left]
        have hbit_self : ∀ a, a < 2 ^ k → testBitNat (a + 2 ^ k) k = true := fun a ha => by
          rw [testBitNat_eq, show a + 2 ^ k = a + 2 ^ k * 1 by omega,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha]; decide
        have hbit_zero : ∀ a, a < 2 ^ k → testBitNat a k = false := fun a ha => by
          rw [testBitNat_eq, Nat.div_eq_of_lt ha]; decide
        split_ifs with hmem
        · refine ⟨by rw [Nat.pow_succ]; omega, fun j hj => ?_⟩
          by_cases hjk : j < k
          · rw [hbit_add m j hm_lt hjk, hm_bits j hjk]
          · obtain rfl : j = k := by omega
            rw [hbit_self m hm_lt, decide_eq_true hmem]
        · refine ⟨by rw [Nat.pow_succ]; omega, fun j hj => ?_⟩
          by_cases hjk : j < k
          · exact hm_bits j hjk
          · obtain rfl : j = k := by omega
            rw [hbit_zero m hm_lt, decide_eq_false hmem]
    obtain ⟨hw_lt, hw_bits⟩ := hwMask_spec p le_rfl
    refine ⟨wMask, hw_lt, π, hπ, hglob, fun i hi => ?_, fun i hi t u'' hown hu'' hne => ?_⟩
    · have hb := hw_bits i.val (by omega); rw [hi] at hb
      exact hwin i (of_decide_eq_true hb.symm)
    · have hb := hw_bits i.val (by omega); rw [hi] at hb
      exact hpun i (of_decide_eq_false hb.symm) t u'' hown hu'' hne

end Papers.arxiv_2207_09707
