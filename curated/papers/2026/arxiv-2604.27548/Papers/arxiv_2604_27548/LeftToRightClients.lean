module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Köppl, Gregory Kucherov, "Smallest
   suffixient set maintenance in near-real-time", arXiv:2604.27548,
   https://arxiv.org/abs/2604.27548. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27548.LeftToRightHelpers

/-!
# Left-to-Right Specification, Invariant, and Composable Sub-Clients (Section 4.2.2)

This module defines the abstract specification `ltrSuffixientSpec`, representation invariant
`ltrRep`, and the four composable sub-clients (`maybeFlipBitLTR`, `testHasTwoClient`,
`lookupWLinkTargetClient`, and `weinerBothClient`) used by `LeftToRightAlgo` to verify
**Theorem 13** (`main.tex` lines 667–669).
-/

namespace Papers.arxiv_2604_27548

open Cslib.DataStructure

public section

universe u

section LeftToRightClients

variable {α : Type u} [DecidableEq α]

/-! ### Abstract specification for Left-to-Right SRE & SSS Maintenance -/

/-- Operations for online left-to-right SRE and leftmost-SSS maintenance (Theorem 13). -/
inductive LTROp (α : Type u) : Type u where
  /-- Append character `x ≠ sent` to the right end of `w`. -/
  | append (x : α)
  /-- Membership query for the current SRE set `S_r(w)`. -/
  | isSRE (u : List α) (c : α)
  /-- Membership query for the leftmost smallest suffixient set `leftmostSSS w`. -/
  | hasLeftmostSSS (i : ℕ)
  /-- Query the suffixient-set cardinality `χ(w)`. -/
  | queryChi

/-- Result type for each `LTROp`. -/
@[expose] def LTRResult (α : Type u) : LTROp α → Type u
  | .append _ => PUnit.{u + 1}
  | .isSRE _ _ => ULift.{u} Bool
  | .hasLeftmostSSS _ => ULift.{u} Bool
  | .queryChi => ULift.{u} ℕ

/-- Mathematical transition function for `ltrSuffixientSpec`. -/
@[expose] noncomputable def ltrStep (w : List α) : (o : LTROp α) → List α × LTRResult α o
  | .append x => (w ++ [x], .unit)
  | .isSRE u c => (w, ⟨decide ((u, c) ∈ sreFinset w)⟩)
  | .hasLeftmostSSS i => (w, ⟨decide (i ∈ leftmostSSS w)⟩)
  | .queryChi => (w, ⟨chi w⟩)

/-- Admissibility precondition for `ltrSuffixientSpec`. -/
@[expose] def ltrValid (sent : α) (w : List α) : LTROp α → Prop
  | .append x => sent ∉ w ∧ x ≠ sent
  | .isSRE _ _ => sent ∉ w
  | .hasLeftmostSSS _ => sent ∉ w
  | .queryChi => sent ∉ w

theorem ltrStep_append (w : List α) (x : α) : ltrStep w (.append x) = (w ++ [x], .unit) := rfl

theorem ltrStep_isSRE (w u : List α) (c : α) :
    ltrStep w (.isSRE u c) = (w, ⟨decide ((u, c) ∈ sreFinset w)⟩) := rfl

theorem ltrStep_hasLeftmostSSS (w : List α) (i : ℕ) :
    ltrStep w (.hasLeftmostSSS i) = (w, ⟨decide (i ∈ leftmostSSS w)⟩) := rfl

theorem ltrStep_queryChi (w : List α) : ltrStep w .queryChi = (w, ⟨chi w⟩) := rfl

end LeftToRightClients

/-- Deterministic specification of online left-to-right SRE and leftmost-SSS maintenance
(**Theorem 13**, `main.tex` lines 667–669). -/
noncomputable abbrev ltrSuffixientSpec (α : Type u) [DecidableEq α] (sent : α) :
    StateTransitionSpec.{u, u, u} :=
  StateTransitionSpec.ofFn (ltrStep (α := α)) (ltrValid sent)

/-! ### Metadata register, lower specification, and representation invariant -/

/-- `O(1)`-updated metadata register for left-to-right maintenance (Section 4.2.2). -/
structure LTRMeta (α : Type u) where
  /-- Current string `w` (with `sent ∉ w`). -/
  word : List α
  /-- Parent `ν` of the newest leaf `revSent w sent` when `w ≠ []` (and `[]` when `w = []`). -/
  newestLeafParent : List α
  /-- Stored rightmost start-distance `rightmostStartDist (revSent w sent) u` for
  `u ∈ ST(revSent w sent)`. -/
  startDist : List α → ℕ
  /-- Current set of SREs `sreFinset w`. -/
  sres : Finset (List α × α)
  /-- Stored leftmost end position `(leftmostEndPos? w (u ++ [c])).getD 0` for `(u, c) ∈ sres`. -/
  srePos : List α × α → ℕ

/-- Lower specification for `ltrSuffixientModule`:
`(fringe(Σ) × fringe(1)) × (bitVectorSpec × regSpec (LTRMeta α))`. -/
noncomputable abbrev ltrLowerSpec (α : Type u) [DecidableEq α] : StateTransitionSpec.{u, u, u} :=
  product
    (product (fringeColoredAncestorSpec (List α) α)
      (fringeColoredAncestorSpec (List α) PUnit.{u + 1}))
    (product bitVectorSpec.{u} (regSpec (LTRMeta α)))

section LeftToRightClients

variable {α : Type u} [DecidableEq α]

/-- Lower-level charge function on `ltrLowerSpec`. -/
@[expose] noncomputable def ltrLowerCharge (T_CP T_CP1 : ℕ → ℕ) (T_LCA T_BV T_reg : ℕ) :
    (ltrLowerSpec α).State → (ltrLowerSpec α).Op → ℕ :=
  prodCharge
    (prodCharge (fringeCharge T_CP T_LCA) (fringeCharge T_CP1 T_LCA))
    (prodCharge (bitVecCharge T_BV) (regCharge T_reg))

theorem ltrLowerCharge_inl_inl (T_CP T_CP1 : ℕ → ℕ) (T_LCA T_BV T_reg : ℕ)
    (s : (ltrLowerSpec α).State) (o : FringeOp (List α) α) :
    ltrLowerCharge T_CP T_CP1 T_LCA T_BV T_reg s (.inl (.inl o)) =
      fringeCharge T_CP T_LCA s.1.1 o := rfl

theorem ltrLowerCharge_inl_inr (T_CP T_CP1 : ℕ → ℕ) (T_LCA T_BV T_reg : ℕ)
    (s : (ltrLowerSpec α).State) (o : FringeOp (List α) PUnit.{u + 1}) :
    ltrLowerCharge T_CP T_CP1 T_LCA T_BV T_reg s (.inl (.inr o)) =
      fringeCharge T_CP1 T_LCA s.1.2 o := rfl

theorem ltrLowerCharge_inr_inl (T_CP T_CP1 : ℕ → ℕ) (T_LCA T_BV T_reg : ℕ)
    (s : (ltrLowerSpec α).State) (o : BitVecOp.{u}) :
    ltrLowerCharge T_CP T_CP1 T_LCA T_BV T_reg s (.inr (.inl o)) =
      bitVecCharge T_BV s.2.1 o := rfl

theorem ltrLowerCharge_inr_inr (T_CP T_CP1 : ℕ → ℕ) (T_LCA T_BV T_reg : ℕ)
    (s : (ltrLowerSpec α).State) (o : RegOp (LTRMeta α)) :
    ltrLowerCharge T_CP T_CP1 T_LCA T_BV T_reg s (.inr (.inr o)) =
      regCharge T_reg s.2.2 o := rfl

/-- Representation invariant linking `w` to `((frW, frD), (bv, m))`. -/
@[expose] def ltrRep (sent : α) (w : List α)
    (e : (FringeState (List α) α × FringeState (List α) PUnit.{u + 1}) ×
      (BitVecState.{u} × LTRMeta α)) : Prop :=
  IsSuffixTreeRTree (revSent w sent) e.1.1.tree ∧
  e.1.2.tree = e.1.1.tree ∧
  (∀ u c, e.1.1.exp u c = true ↔ HasHardWLink (revSent w sent) u c) ∧
  IsExplicitColorCover w sent {u | e.1.2.exp u PUnit.unit = true} ∧
  e.2.1.bits = leftmostSSS w ∧
  e.2.2.word = w ∧
  (w ≠ [] → IsSTChild (revSent w sent) e.2.2.newestLeafParent (revSent w sent)) ∧
  e.2.2.sres = sreFinset w ∧
  (∀ u, IsSTNode (revSent w sent) u →
    e.2.2.startDist u = rightmostStartDist (revSent w sent) u) ∧
  (∀ p ∈ sreFinset w, e.2.2.srePos p = (leftmostEndPos? w (p.1 ++ [p.2])).getD 0)

/-- Unfolding characterization of `ltrRep`. -/
theorem ltrRep_iff {sent : α} {w : List α}
    {e : (FringeState (List α) α × FringeState (List α) PUnit.{u + 1}) ×
      (BitVecState.{u} × LTRMeta α)} :
    ltrRep sent w e ↔
      IsSuffixTreeRTree (revSent w sent) e.1.1.tree ∧
      e.1.2.tree = e.1.1.tree ∧
      (∀ u c, e.1.1.exp u c = true ↔ HasHardWLink (revSent w sent) u c) ∧
      IsExplicitColorCover w sent {u | e.1.2.exp u PUnit.unit = true} ∧
      e.2.1.bits = leftmostSSS w ∧
      e.2.2.word = w ∧
      (w ≠ [] → IsSTChild (revSent w sent) e.2.2.newestLeafParent (revSent w sent)) ∧
      e.2.2.sres = sreFinset w ∧
      (∀ u, IsSTNode (revSent w sent) u →
        e.2.2.startDist u = rightmostStartDist (revSent w sent) u) ∧
      (∀ p ∈ sreFinset w, e.2.2.srePos p = (leftmostEndPos? w (p.1 ++ [p.2])).getD 0) :=
  Iff.rfl

/-- Initial metadata register for the empty string `[]`. -/
@[expose] def ltrInitMeta : LTRMeta α :=
  ⟨[], [], fun _ => 0, ∅, fun _ => 0⟩

/-- Initial 1-color explicit color table `D = ∅` for `w = []`. -/
@[expose] def ltrInitExpD : List α → PUnit.{u + 1} → Bool :=
  fun _ _ => false

/-- Initial representation invariant holds for `w = []`. -/
theorem ltrRep_init (sent : α) :
    ltrRep sent []
      ((⟨weinerInitTree sent, weinerInitExp sent⟩, ⟨weinerInitTree sent, ltrInitExpD⟩),
        ⟨∅⟩, ltrInitMeta) := by
  have hwr := weinerRep_iff.mp (weinerRep_init sent)
  have hrev : revSent ([] : List α) sent = [sent] := by rw [revSent_eq]; rfl
  refine ⟨hrev ▸ hwr.1, rfl, fun u c => hrev ▸ hwr.2.1 u c, ?_, ?_, rfl,
    fun h => (h rfl).elim, sreFinset_nil_eq_empty.symm, ?_, ?_⟩
  · have hset : {u : List α | ltrInitExpD u PUnit.unit = true} = ∅ := by
      ext u; simp [ltrInitExpD]
    rw [hset]
    exact isExplicitColorCover_empty_nil sent
  · exact leftmostSSS_nil_eq_empty.symm
  · intro u hu
    rw [hrev] at hu ⊢
    obtain ⟨j, hj, _, _⟩ := rightmostStartPos?_eq_some hu.isInfix
    rw [rightmostStartDist_of_eq_some hj]
    simp [ltrInitMeta]
  · intro p hp; rw [sreFinset_nil_eq_empty] at hp; exact (Finset.notMem_empty p hp).elim

/-! ### Composable sub-clients (`maybeFlipBitLTR`, `testHasTwo`, `lookupWLink`, `weinerBoth`) -/

/-- Conditional `flipBit` sub-client on `ltrLowerSpec`. -/
@[expose] def maybeFlipBitLTR {β : Type u} (cond : Bool) (pos : ℕ)
    (k : (ltrLowerSpec α).Client β) : (ltrLowerSpec α).Client β :=
  match cond with
  | true => .liftBind (.inr (.inl (.flipBit pos))) fun _ => k
  | false => k

/-- State transition of `maybeFlipBitLTR` on the bit-vector component. -/
@[expose] def flipBitsLTR (cond : Bool) (pos : ℕ) (bv : BitVecState.{u}) : BitVecState.{u} :=
  match cond with
  | true => { bits := if pos ∈ bv.bits then bv.bits.erase pos else insert pos bv.bits }
  | false => bv

theorem flipBitsLTR_true (pos : ℕ) (bv : BitVecState.{u}) :
    (flipBitsLTR true pos bv).bits =
      if pos ∈ bv.bits then bv.bits.erase pos else insert pos bv.bits := rfl

theorem flipBitsLTR_false (pos : ℕ) (bv : BitVecState.{u}) :
    (flipBitsLTR false pos bv).bits = bv.bits := rfl

theorem maybeFlipBitLTR_valid {β : Type u} (cond : Bool) (pos : ℕ)
    (k : (ltrLowerSpec α).Client β)
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α)
    (hk : (ltrLowerSpec α).ValidHistory ((frW, frD), flipBitsLTR cond pos bv, m)
      ((ltrLowerSpec α).clientHistory ((frW, frD), flipBitsLTR cond pos bv, m) k)) :
    (ltrLowerSpec α).ValidHistory ((frW, frD), bv, m)
      ((ltrLowerSpec α).clientHistory ((frW, frD), bv, m) (maybeFlipBitLTR cond pos k)) := by
  cases cond with
  | false => exact hk
  | true =>
    simp only [maybeFlipBitLTR, flipBitsLTR, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, bitVecStep_flipBit] at hk ⊢
    exact ⟨trivial, hk⟩

theorem maybeFlipBitLTR_run {β : Type u} (cond : Bool) (pos : ℕ)
    (k : (ltrLowerSpec α).Client β)
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α) :
    ((ltrLowerSpec α).runClient ((frW, frD), bv, m) (maybeFlipBitLTR cond pos k)).1 =
      ((ltrLowerSpec α).runClient ((frW, frD), flipBitsLTR cond pos bv, m) k).1 ∧
    ((ltrLowerSpec α).runClient ((frW, frD), bv, m) (maybeFlipBitLTR cond pos k)).2.1 =
      ((ltrLowerSpec α).runClient ((frW, frD), flipBitsLTR cond pos bv, m) k).2.1 := by
  cases cond <;> exact ⟨rfl, rfl⟩

theorem maybeFlipBitLTR_cost_le {β : Type u} (T_CP T_CP1 : ℕ → ℕ) (T_LCA T_BV T_reg : ℕ)
    (cond : Bool) (pos : ℕ) (k : (ltrLowerSpec α).Client β)
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α) :
    (ltrLowerSpec α).totalCost (ltrLowerCharge T_CP T_CP1 T_LCA T_BV T_reg)
      ((frW, frD), bv, m)
      ((ltrLowerSpec α).clientHistory ((frW, frD), bv, m) (maybeFlipBitLTR cond pos k)) ≤
    T_BV + (ltrLowerSpec α).totalCost (ltrLowerCharge T_CP T_CP1 T_LCA T_BV T_reg)
      ((frW, frD), flipBitsLTR cond pos bv, m)
      ((ltrLowerSpec α).clientHistory ((frW, frD), flipBitsLTR cond pos bv, m) k) := by
  cases cond with
  | false => dsimp only [maybeFlipBitLTR, flipBitsLTR]; omega
  | true =>
    simp only [maybeFlipBitLTR, flipBitsLTR, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, StateTransitionSpec.totalCost, bitVecStep_flipBit]
    rw [ltrLowerCharge_inr_inl]
    simp only [bitVecCharge_flipBit]
    omega

/-- Sub-client testing `HasTwoSigmaWLinks w sent ν` via `frD` (1 `hasColor`, at most 1
`firstColoredDesc`, 2 `entryIdx`, 1 `exitIdx`). -/
@[expose] def testHasTwoClient {β : Type u} (ν : List α)
    (k : Bool → (ltrLowerSpec α).Client β) : (ltrLowerSpec α).Client β :=
  .liftBind (.inl (.inr (.hasColor ν .unit))) fun b0 =>
    match b0.down with
    | true => k true
    | false =>
      .liftBind (.inl (.inr (.firstColoredDesc ν .unit))) fun d? =>
        match d? with
        | none => k false
        | some d =>
          .liftBind (.inl (.inr (.entryIdx ν))) fun enν =>
          .liftBind (.inl (.inr (.entryIdx d))) fun end_ =>
          .liftBind (.inl (.inr (.exitIdx ν))) fun exν =>
            k (decide (enν.down ≤ end_.down ∧ end_.down ≤ exν.down))

/-- Boolean result of `testHasTwoClient`. -/
@[expose] def testHasTwoBool (frD : FringeState (List α) PUnit.{u + 1}) (ν : List α) : Bool :=
  match frD.exp ν .unit with
  | true => true
  | false =>
    match RTree.eulerSuccAt frD.tree.eulerTour frD.exp (RTree.entryIdx frD.tree ν) .unit with
    | none => false
    | some d => decide (RTree.entryIdx frD.tree ν ≤ RTree.entryIdx frD.tree d ∧
        RTree.entryIdx frD.tree d ≤ RTree.exitIdx frD.tree ν)

theorem testHasTwoBool_eq_true_iff {w ν : List α} {sent : α}
    {frD : FringeState (List α) PUnit.{u + 1}}
    (ht : IsSuffixTreeRTree (revSent w sent) frD.tree)
    (hcov : IsExplicitColorCover w sent {u | frD.exp u PUnit.unit = true})
    (hν_node : IsSTNode (revSent w sent) ν) :
    testHasTwoBool frD ν = true ↔ HasTwoSigmaWLinks w sent ν := by
  rw [hasTwoSigmaWLinks_iff_fringeD ht hcov hν_node]
  unfold testHasTwoBool
  cases h0 : frD.exp ν .unit with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, false_or]
    cases hs : RTree.eulerSuccAt frD.tree.eulerTour frD.exp (RTree.entryIdx frD.tree ν) .unit with
    | none => simp
    | some d => simp

omit [DecidableEq α] in
private theorem mem_nodes_of_eulerSuccAt_eq_some_ltr {t : RTree (List α)}
    {exp : List α → PUnit.{u + 1} → Bool} {idx : ℕ} {d : List α}
    (h : RTree.eulerSuccAt t.eulerTour exp idx .unit = some d) : d ∈ t.nodes := by
  obtain ⟨j, hj, _, _, rfl, _⟩ := (RTree.eulerSuccAt_eq_some_iff ..).mp h
  have hm := List.getElem_mem hj
  cases hb : (t.eulerTour[j]'hj).2
  · have hp : t.eulerTour[j]'hj = ((t.eulerTour[j]'hj).1, false) := Prod.ext rfl hb
    exact (RTree.mem_eulerTour_iff t _ false).mp (hp ▸ hm)
  · have hp : t.eulerTour[j]'hj = ((t.eulerTour[j]'hj).1, true) := Prod.ext rfl hb
    exact (RTree.mem_eulerTour_iff t _ true).mp (hp ▸ hm)

theorem testHasTwoClient_valid {β : Type u} (ν : List α)
    (k : Bool → (ltrLowerSpec α).Client β)
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α)
    (hnodup : frD.tree.Nodup) (hν_mem : ν ∈ frD.tree.nodes)
    (hk : (ltrLowerSpec α).ValidHistory ((frW, frD), bv, m)
      ((ltrLowerSpec α).clientHistory ((frW, frD), bv, m) (k (testHasTwoBool frD ν)))) :
    (ltrLowerSpec α).ValidHistory ((frW, frD), bv, m)
      ((ltrLowerSpec α).clientHistory ((frW, frD), bv, m) (testHasTwoClient ν k)) := by
  simp only [testHasTwoClient, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
    fringeStep_hasColor]
  unfold testHasTwoBool at hk
  cases h0 : frD.exp ν .unit with
  | true =>
    rw [h0] at hk
    exact ⟨trivial, hk⟩
  | false =>
    rw [h0] at hk
    simp only [StateTransitionSpec.runClient, fringeStep_firstColoredDesc]
    cases hs : RTree.eulerSuccAt frD.tree.eulerTour frD.exp (RTree.entryIdx frD.tree ν) .unit with
    | none =>
      rw [hs] at hk
      exact ⟨trivial, ⟨hnodup, hν_mem⟩, hk⟩
    | some d =>
      rw [hs] at hk
      have hd_mem : d ∈ frD.tree.nodes := mem_nodes_of_eulerSuccAt_eq_some_ltr hs
      simp only [StateTransitionSpec.runClient, fringeStep_entryIdx, fringeStep_exitIdx]
      exact ⟨trivial, ⟨hnodup, hν_mem⟩, ⟨hnodup, hν_mem⟩, ⟨hnodup, hd_mem⟩, ⟨hnodup, hν_mem⟩, hk⟩

theorem testHasTwoClient_run {β : Type u} (ν : List α)
    (k : Bool → (ltrLowerSpec α).Client β)
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α) :
    ((ltrLowerSpec α).runClient ((frW, frD), bv, m) (testHasTwoClient ν k)).1 =
      ((ltrLowerSpec α).runClient ((frW, frD), bv, m) (k (testHasTwoBool frD ν))).1 ∧
    ((ltrLowerSpec α).runClient ((frW, frD), bv, m) (testHasTwoClient ν k)).2.1 =
      ((ltrLowerSpec α).runClient ((frW, frD), bv, m) (k (testHasTwoBool frD ν))).2.1 := by
  simp only [testHasTwoClient, testHasTwoBool, StateTransitionSpec.runClient, fringeStep_hasColor]
  cases frD.exp ν .unit with
  | true => exact ⟨rfl, rfl⟩
  | false =>
    simp only [StateTransitionSpec.runClient, fringeStep_firstColoredDesc]
    cases RTree.eulerSuccAt frD.tree.eulerTour frD.exp (RTree.entryIdx frD.tree ν) .unit with
    | none => exact ⟨rfl, rfl⟩
    | some d =>
      simp only [StateTransitionSpec.runClient, fringeStep_entryIdx, fringeStep_exitIdx]
      exact ⟨rfl, rfl⟩

private theorem ltr_runClient_hasColorD {β : Type u}
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α) (u : List α)
    (k : (ltrLowerSpec α).signature.B (.inl (.inr (.hasColor u .unit))) →
      (ltrLowerSpec α).Client β) :
    (ltrLowerSpec α).runClient ((frW, frD), bv, m)
        (.liftBind (.inl (.inr (.hasColor u .unit))) k) =
      let res := (ltrLowerSpec α).runClient ((frW, frD), bv, m) (k ⟨frD.exp u .unit⟩)
      (res.1, res.2.1, .inl (.inr (.hasColor u .unit)) :: res.2.2) := rfl

private theorem ltr_runClient_firstColoredDescD {β : Type u}
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α) (u : List α)
    (k : (ltrLowerSpec α).signature.B (.inl (.inr (.firstColoredDesc u .unit))) →
      (ltrLowerSpec α).Client β) :
    (ltrLowerSpec α).runClient ((frW, frD), bv, m)
        (.liftBind (.inl (.inr (.firstColoredDesc u .unit))) k) =
      let res := (ltrLowerSpec α).runClient ((frW, frD), bv, m)
        (k (RTree.eulerSuccAt frD.tree.eulerTour frD.exp (RTree.entryIdx frD.tree u) .unit))
      (res.1, res.2.1, .inl (.inr (.firstColoredDesc u .unit)) :: res.2.2) := rfl

private theorem ltr_runClient_entryIdxD {β : Type u}
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α) (u : List α)
    (k : (ltrLowerSpec α).signature.B (.inl (.inr (.entryIdx u))) →
      (ltrLowerSpec α).Client β) :
    (ltrLowerSpec α).runClient ((frW, frD), bv, m) (.liftBind (.inl (.inr (.entryIdx u))) k) =
      let res := (ltrLowerSpec α).runClient ((frW, frD), bv, m) (k ⟨frD.tree.entryIdx u⟩)
      (res.1, res.2.1, .inl (.inr (.entryIdx u)) :: res.2.2) := rfl

private theorem ltr_runClient_exitIdxD {β : Type u}
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α) (u : List α)
    (k : (ltrLowerSpec α).signature.B (.inl (.inr (.exitIdx u))) →
      (ltrLowerSpec α).Client β) :
    (ltrLowerSpec α).runClient ((frW, frD), bv, m) (.liftBind (.inl (.inr (.exitIdx u))) k) =
      let res := (ltrLowerSpec α).runClient ((frW, frD), bv, m) (k ⟨frD.tree.exitIdx u⟩)
      (res.1, res.2.1, .inl (.inr (.exitIdx u)) :: res.2.2) := rfl

theorem testHasTwoClient_cost_le {β : Type u} (T_CP T_CP1 : ℕ → ℕ) (T_LCA T_BV T_reg : ℕ)
    (ν : List α) (k : Bool → (ltrLowerSpec α).Client β)
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α) :
    (ltrLowerSpec α).totalCost (ltrLowerCharge T_CP T_CP1 T_LCA T_BV T_reg)
      ((frW, frD), bv, m)
      ((ltrLowerSpec α).clientHistory ((frW, frD), bv, m) (testHasTwoClient ν k)) ≤
    2 * T_CP1 frD.tree.eulerTour.length + 4 * T_LCA +
      (ltrLowerSpec α).totalCost (ltrLowerCharge T_CP T_CP1 T_LCA T_BV T_reg)
        ((frW, frD), bv, m)
        ((ltrLowerSpec α).clientHistory ((frW, frD), bv, m) (k (testHasTwoBool frD ν))) := by
  dsimp only [testHasTwoClient, testHasTwoBool, StateTransitionSpec.clientHistory]
  rw [ltr_runClient_hasColorD]
  dsimp only
  cases frD.exp ν .unit with
  | true =>
    simp only [StateTransitionSpec.totalCost, fringeStep_hasColor]
    rw [ltrLowerCharge_inl_inr]
    simp only [fringeCharge_hasColor]
    exact Nat.add_le_add_right (by omega) _
  | false =>
    rw [ltr_runClient_firstColoredDescD]
    dsimp only
    cases RTree.eulerSuccAt frD.tree.eulerTour frD.exp (RTree.entryIdx frD.tree ν) .unit with
    | none =>
      simp only [StateTransitionSpec.totalCost, fringeStep_hasColor, fringeStep_firstColoredDesc]
      rw [ltrLowerCharge_inl_inr, ltrLowerCharge_inl_inr]
      simp only [fringeCharge_hasColor, fringeCharge_firstColoredDesc, ← Nat.add_assoc]
      exact Nat.add_le_add_right (by omega) _
    | some d =>
      dsimp only
      rw [ltr_runClient_entryIdxD, ltr_runClient_entryIdxD, ltr_runClient_exitIdxD]
      simp only [StateTransitionSpec.totalCost, fringeStep_hasColor, fringeStep_firstColoredDesc,
        fringeStep_entryIdx, fringeStep_exitIdx]
      repeat rw [ltrLowerCharge_inl_inr]
      simp only [fringeCharge_hasColor, fringeCharge_firstColoredDesc,
        fringeCharge_entryIdx, fringeCharge_exitIdx, ← Nat.add_assoc]
      exact Nat.add_le_add_right (by omega) _

/-- Sub-client recovering the W-link target `W_y(ν)` (hard or soft) on `frW` (`main.tex` lines
661–664). -/
@[expose] def lookupWLinkTargetClient {β : Type u} (ν : List α) (y : α)
    (k : List α → (ltrLowerSpec α).Client β) : (ltrLowerSpec α).Client β :=
  .liftBind (.inl (.inl (.hasColor ν y))) fun isHard =>
    match isHard.down with
    | true => k (y :: ν)
    | false =>
      .liftBind (.inl (.inl (.firstColoredDesc ν y))) fun v? =>
        match v? with
        | none => k (y :: ν)
        | some v => k (y :: v)

/-- Target node returned by `lookupWLinkTargetClient`. -/
@[expose] noncomputable def lookupWLinkTargetVal (frW : FringeState (List α) α) (ν : List α)
    (y : α) : List α :=
  match frW.exp ν y with
  | true => y :: ν
  | false =>
    match RTree.eulerSuccAt frW.tree.eulerTour frW.exp (RTree.entryIdx frW.tree ν) y with
    | none => y :: ν
    | some v => y :: v

theorem lookupWLinkTargetVal_spec {r ν : List α} {sent y : α}
    {frW : FringeState (List α) α}
    (hr : HasUniqueSentinel r sent) (ht : IsSuffixTreeRTree r frW.tree)
    (hexp : ∀ u c, frW.exp u c = true ↔ HasHardWLink r u c) (hwl : HasWLink r ν y) :
    IsWLinkTarget r ν y (lookupWLinkTargetVal frW ν y) := by
  unfold lookupWLinkTargetVal
  cases hb : frW.exp ν y with
  | true =>
    have hhard : HasHardWLink r ν y := (hexp ν y).mp hb
    have hyn : IsSTNode r (y :: ν) := (hasHardWLink_iff.mp hhard).2
    refine isWLinkTarget_iff.mpr ⟨hwl, isClosestDescendant_iff.mpr
      ⟨hyn, List.prefix_refl _, fun _ _ h => h, fun _ => Iff.rfl⟩⟩
  | false =>
    have hnot_hard : ¬ HasHardWLink r ν y := fun h => Bool.false_ne_true (hb ▸ (hexp ν y).mpr h)
    have hsoft : HasSoftWLink r ν y := hasSoftWLink_iff.mpr
      ⟨hwl, fun hn => hnot_hard (hasHardWLink_iff.mpr ⟨(hasWLink_iff.mp hwl).1, hn⟩)⟩
    obtain ⟨v, hv_succ, hcd⟩ := softWLink_firstColoredDesc_spec hr ht hexp hsoft
    rw [hv_succ]
    exact isWLinkTarget_iff.mpr ⟨hwl, hcd⟩

theorem lookupWLinkTargetClient_valid {β : Type u} (ν : List α) (y : α)
    (k : List α → (ltrLowerSpec α).Client β)
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α)
    (hnodup : frW.tree.Nodup) (hν_mem : ν ∈ frW.tree.nodes)
    (hk : (ltrLowerSpec α).ValidHistory ((frW, frD), bv, m)
      ((ltrLowerSpec α).clientHistory ((frW, frD), bv, m) (k (lookupWLinkTargetVal frW ν y)))) :
    (ltrLowerSpec α).ValidHistory ((frW, frD), bv, m)
      ((ltrLowerSpec α).clientHistory ((frW, frD), bv, m) (lookupWLinkTargetClient ν y k)) := by
  simp only [lookupWLinkTargetClient, StateTransitionSpec.clientHistory,
    StateTransitionSpec.runClient, fringeStep_hasColor]
  unfold lookupWLinkTargetVal at hk
  cases hb : frW.exp ν y with
  | true => rw [hb] at hk; exact ⟨trivial, hk⟩
  | false =>
    rw [hb] at hk
    simp only [StateTransitionSpec.runClient, fringeStep_firstColoredDesc]
    cases hs : RTree.eulerSuccAt frW.tree.eulerTour frW.exp (RTree.entryIdx frW.tree ν) y with
    | none => rw [hs] at hk; exact ⟨trivial, ⟨hnodup, hν_mem⟩, hk⟩
    | some v => rw [hs] at hk; exact ⟨trivial, ⟨hnodup, hν_mem⟩, hk⟩

theorem lookupWLinkTargetClient_run {β : Type u} (ν : List α) (y : α)
    (k : List α → (ltrLowerSpec α).Client β)
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α) :
    ((ltrLowerSpec α).runClient ((frW, frD), bv, m) (lookupWLinkTargetClient ν y k)).1 =
      ((ltrLowerSpec α).runClient ((frW, frD), bv, m) (k (lookupWLinkTargetVal frW ν y))).1 ∧
    ((ltrLowerSpec α).runClient ((frW, frD), bv, m) (lookupWLinkTargetClient ν y k)).2.1 =
      ((ltrLowerSpec α).runClient ((frW, frD), bv, m) (k (lookupWLinkTargetVal frW ν y))).2.1 := by
  simp only [lookupWLinkTargetClient, lookupWLinkTargetVal, StateTransitionSpec.runClient,
    fringeStep_hasColor]
  cases frW.exp ν y with
  | true => exact ⟨rfl, rfl⟩
  | false =>
    simp only [StateTransitionSpec.runClient, fringeStep_firstColoredDesc]
    cases RTree.eulerSuccAt frW.tree.eulerTour frW.exp (RTree.entryIdx frW.tree ν) y <;>
      exact ⟨rfl, rfl⟩

theorem lookupWLinkTargetClient_cost_le {β : Type u} (T_CP T_CP1 : ℕ → ℕ)
    (T_LCA T_BV T_reg : ℕ) (ν : List α) (y : α) (k : List α → (ltrLowerSpec α).Client β)
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α) :
    (ltrLowerSpec α).totalCost (ltrLowerCharge T_CP T_CP1 T_LCA T_BV T_reg)
      ((frW, frD), bv, m)
      ((ltrLowerSpec α).clientHistory ((frW, frD), bv, m) (lookupWLinkTargetClient ν y k)) ≤
    2 * T_CP frW.tree.eulerTour.length + T_LCA +
      (ltrLowerSpec α).totalCost (ltrLowerCharge T_CP T_CP1 T_LCA T_BV T_reg)
        ((frW, frD), bv, m)
        ((ltrLowerSpec α).clientHistory ((frW, frD), bv, m)
          (k (lookupWLinkTargetVal frW ν y))) := by
  simp only [lookupWLinkTargetClient, lookupWLinkTargetVal, StateTransitionSpec.clientHistory,
    StateTransitionSpec.runClient, fringeStep_hasColor]
  cases frW.exp ν y with
  | true =>
    simp only [StateTransitionSpec.totalCost, fringeStep_hasColor]
    rw [ltrLowerCharge_inl_inl]
    simp only [fringeCharge_hasColor]
    omega
  | false =>
    simp only [StateTransitionSpec.runClient, fringeStep_firstColoredDesc]
    cases RTree.eulerSuccAt frW.tree.eulerTour frW.exp (RTree.entryIdx frW.tree ν) y <;>
    · simp only [StateTransitionSpec.totalCost, fringeStep_hasColor, fringeStep_firstColoredDesc]
      rw [ltrLowerCharge_inl_inl, ltrLowerCharge_inl_inl]
      simp only [fringeCharge_hasColor, fringeCharge_firstColoredDesc]
      omega

/-- Synchronized Weiner tree update on both `frW` and `frD` (leaving `frD.exp` unchanged),
computing the updated `startDist` map for continuation `k`. -/
@[expose] def weinerBothClient {β : Type u} (r : List α) (wlen : ℕ) (sd : List α → ℕ) (x : α)
    (a? : Option (List α)) (k : (List α → ℕ) → (ltrLowerSpec α).Client β) :
    (ltrLowerSpec α).Client β :=
  match a? with
  | none =>
    .liftBind (.inl (.inl (.insertLeaf [] (x :: r)))) fun _ =>
    .liftBind (.inl (.inr (.insertLeaf [] (x :: r)))) fun _ =>
    .liftBind (.inl (.inl (.addColor r x))) fun _ =>
      k (fun u => if u = x :: r then wlen else sd u)
  | some a =>
    .liftBind (.inl (.inl (.hasColor a x))) fun isHard =>
      match isHard.down with
      | true =>
        .liftBind (.inl (.inl (.insertLeaf (x :: a) (x :: r)))) fun _ =>
        .liftBind (.inl (.inr (.insertLeaf (x :: a) (x :: r)))) fun _ =>
        .liftBind (.inl (.inl (.addColor r x))) fun _ =>
          k (fun u => if u = x :: r then wlen else sd u)
      | false =>
        .liftBind (.inl (.inl (.firstColoredDesc a x))) fun v? =>
          match v? with
          | none => k sd
          | some v =>
            .liftBind (.inl (.inl (.splitEdge (x :: v) (x :: a)))) fun _ =>
            .liftBind (.inl (.inr (.splitEdge (x :: v) (x :: a)))) fun _ =>
            .liftBind (.inl (.inl (.insertLeaf (x :: a) (x :: r)))) fun _ =>
            .liftBind (.inl (.inr (.insertLeaf (x :: a) (x :: r)))) fun _ =>
            .liftBind (.inl (.inl (.addColor a x))) fun _ =>
            .liftBind (.inl (.inl (.addColor r x))) fun _ =>
              k (fun u => if u = x :: r then wlen else if u = x :: a then sd (x :: v) else sd u)

/-- Post-step `(frW', frD', sd')` produced by `weinerBothClient`. -/
@[expose] noncomputable def weinerBothNext (r : List α) (wlen : ℕ) (sd : List α → ℕ) (x : α)
    (a? : Option (List α))
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1}) :
    FringeState (List α) α × FringeState (List α) PUnit.{u + 1} × (List α → ℕ) :=
  match a? with
  | none =>
    ({ tree := frW.tree.insertLeaf [] (x :: r),
       exp := fun u d => if u = r ∧ d = x then true else frW.exp u d },
     { tree := frD.tree.insertLeaf [] (x :: r), exp := frD.exp },
     fun u => if u = x :: r then wlen else sd u)
  | some a =>
    match frW.exp a x with
    | true =>
      ({ tree := frW.tree.insertLeaf (x :: a) (x :: r),
         exp := fun u d => if u = r ∧ d = x then true else frW.exp u d },
       { tree := frD.tree.insertLeaf (x :: a) (x :: r), exp := frD.exp },
       fun u => if u = x :: r then wlen else sd u)
    | false =>
      match RTree.eulerSuccAt frW.tree.eulerTour frW.exp (RTree.entryIdx frW.tree a) x with
      | none => (frW, frD, sd)
      | some v =>
        ({ tree := (frW.tree.splitEdge (x :: v) (x :: a)).insertLeaf (x :: a) (x :: r),
           exp := fun u d => if u = r ∧ d = x then true
             else if u = a ∧ d = x then true else frW.exp u d },
         { tree := (frD.tree.splitEdge (x :: v) (x :: a)).insertLeaf (x :: a) (x :: r),
           exp := frD.exp },
         fun u => if u = x :: r then wlen else if u = x :: a then sd (x :: v) else sd u)

private theorem ltr_soft_wlink_spec {w a : List α} {sent x : α}
    {frW : FringeState (List α) α} (hsent : sent ∉ w)
    (ht : IsSuffixTreeRTree (revSent w sent) frW.tree)
    (hexp : ∀ u c, frW.exp u c = true ↔ HasHardWLink (revSent w sent) u c)
    (ha : IsLowestWLinkAncestor (revSent w sent) x a) (hhb : frW.exp a x = false) :
    HasSoftWLink (revSent w sent) a x ∧
    ∃ v, RTree.eulerSuccAt frW.tree.eulerTour frW.exp (RTree.entryIdx frW.tree a) x = some v ∧
      IsClosestDescendant (revSent w sent) (x :: a) (x :: v) := by
  have hw := hasUniqueSentinel_revSent hsent
  have hnot_hard : ¬ HasHardWLink (revSent w sent) a x := fun hh =>
    Bool.false_ne_true (hhb ▸ (hexp a x).mpr hh)
  have hsoft : HasSoftWLink (revSent w sent) a x := hasSoftWLink_iff.mpr
    ⟨(isLowestWLinkAncestor_iff.mp ha).2.2.1, fun hnode =>
      hnot_hard (hasHardWLink_iff.mpr ⟨(isLowestWLinkAncestor_iff.mp ha).1, hnode⟩)⟩
  exact ⟨hsoft, softWLink_firstColoredDesc_spec hw ht hexp hsoft⟩

theorem weinerBothNext_spec {w : List α} {sent x : α}
    {frW : FringeState (List α) α} {frD : FringeState (List α) PUnit.{u + 1}}
    {sd : List α → ℕ}
    (hsent : sent ∉ w) (hx : x ≠ sent)
    (ht : IsSuffixTreeRTree (revSent w sent) frW.tree) (htD : frD.tree = frW.tree)
    (hexp : ∀ u c, frW.exp u c = true ↔ HasHardWLink (revSent w sent) u c)
    (hsd : ∀ u, IsSTNode (revSent w sent) u → sd u = rightmostStartDist (revSent w sent) u) :
    let r := revSent w sent
    let a? := weinerLowestWLinkAnc r x
    let next := weinerBothNext r w.length sd x a? frW frD
    IsSuffixTreeRTree (revSent (w ++ [x]) sent) next.1.tree ∧
    next.2.1.tree = next.1.tree ∧
    next.2.1.exp = frD.exp ∧
    (∀ u c, next.1.exp u c = true ↔ HasHardWLink (revSent (w ++ [x]) sent) u c) ∧
    IsSTChild (revSent (w ++ [x]) sent) (a?.elim [] (fun a => x :: a)) (revSent (w ++ [x]) sent) ∧
    (∀ u, IsSTNode (revSent (w ++ [x]) sent) u →
      next.2.2 u = rightmostStartDist (revSent (w ++ [x]) sent) u) ∧
    next.2.1.tree.eulerTour.length ≤ 4 * (w.length + 2) := by
  have hw := hasUniqueSentinel_revSent hsent
  have hlen_xr : 4 * (x :: revSent w sent).length ≤ 4 * (w.length + 2) := by
    rw [List.length_cons, revSent_eq, List.length_append, List.length_reverse,
      List.length_singleton]
  rw [revSent_append_singleton]
  dsimp only [weinerBothNext]
  cases ha? : weinerLowestWLinkAnc (revSent w sent) x with
  | none =>
    dsimp only
    have hnot_mem := weinerRep_not_mem_of_none hw ha?
    have ht' := ht.weiner_not_mem hnot_mem
    refine ⟨ht', by rw [htD], rfl, fun u c => ?_, isSTChild_weiner_none hnot_mem, fun u hu => ?_,
      by rw [htD]; exact (ht'.eulerTour_length_le (hw.cons hx)).trans hlen_xr⟩
    · simp only [weiner_step_hasHardWLink_not_mem_iff hnot_mem]
      by_cases huc : u = revSent w sent ∧ c = x
      · simp [huc]
      · simp [huc, hexp u c]
    · by_cases hux : u = x :: revSent w sent
      · subst hux; simp only [↓reduceIte]; exact (rightmostStartDist_new_leaf w sent x).symm
      · simp only [hux, ↓reduceIte]
        have hu_old : IsSTNode (revSent w sent) u :=
          ((weiner_step_isSTNode_of_not_mem_iff hnot_mem).mp hu).resolve_right hux
        rw [hsd u hu_old, rightmostStartDist_cons_eq hu_old.isInfix]
  | some a =>
    dsimp only
    have ha := weinerRep_lowest_of_some ha?
    have ha_node : IsSTNode (revSent w sent) a := (isLowestWLinkAncestor_iff.mp ha).1
    cases hhb : frW.exp a x with
    | true =>
      dsimp only
      have hhard : HasHardWLink (revSent w sent) a x := (hexp a x).mp hhb
      have ht' := ht.weiner_hard hw hx ha hhard
      refine ⟨ht', by rw [htD], rfl, fun u c => ?_, isSTChild_weiner_some hw hx ha, fun u hu => ?_,
        by rw [htD]; exact (ht'.eulerTour_length_le (hw.cons hx)).trans hlen_xr⟩
      · simp only [weiner_step_hasHardWLink_hard_iff hw hx ha hhard]
        by_cases huc : u = revSent w sent ∧ c = x
        · simp [huc]
        · simp [huc, hexp u c]
      · by_cases hux : u = x :: revSent w sent
        · subst hux; simp only [↓reduceIte]; exact (rightmostStartDist_new_leaf w sent x).symm
        · simp only [hux, ↓reduceIte]
          have hu_old : IsSTNode (revSent w sent) u := by
            rcases (weiner_step_isSTNode_iff hw hx ha).mp hu with h1 | h2 | h3
            · exact h1
            · exact absurd h2 hux
            · rw [h3]; exact (hasHardWLink_iff.mp hhard).2
          rw [hsd u hu_old, rightmostStartDist_cons_eq hu_old.isInfix]
    | false =>
      dsimp only
      obtain ⟨hsoft, v, hv_succ, hcd⟩ := ltr_soft_wlink_spec hsent ht hexp ha hhb
      rw [hv_succ]
      dsimp only
      have ht' := ht.weiner_soft hw hx ha hsoft hcd
      refine ⟨ht', by rw [htD], rfl, fun u c => ?_, isSTChild_weiner_some hw hx ha, fun u hu => ?_,
        by rw [htD]; exact (ht'.eulerTour_length_le (hw.cons hx)).trans hlen_xr⟩
      · simp only [weiner_step_hasHardWLink_soft_iff hw hx ha hsoft]
        by_cases h1 : u = revSent w sent ∧ c = x
        · simp [h1]
        · by_cases h2 : u = a ∧ c = x
          · simp [h2]
          · simp [h1, h2, hexp u c]
      · by_cases hux : u = x :: revSent w sent
        · subst hux; simp only [↓reduceIte]; exact (rightmostStartDist_new_leaf w sent x).symm
        · by_cases huga : u = x :: a
          · subst huga; simp only [hux, ↓reduceIte]
            rw [hsd (x :: v) (isClosestDescendant_iff.mp hcd).1,
              ← rightmostStartDist_of_isClosestDescendant hcd,
              rightmostStartDist_cons_eq ((hasWLink_iff.mp (hasSoftWLink_iff.mp hsoft).1).2)]
          · simp only [hux, huga, ↓reduceIte]
            have hu_old : IsSTNode (revSent w sent) u := by
              rcases (weiner_step_isSTNode_iff hw hx ha).mp hu with h1 | h2 | h3
              · exact h1
              · exact absurd h2 hux
              · exact absurd h3 huga
            rw [hsd u hu_old, rightmostStartDist_cons_eq hu_old.isInfix]

theorem weinerBothClient_valid {β : Type u} {w : List α} {sent x : α}
    (sd : List α → ℕ) (k : (List α → ℕ) → (ltrLowerSpec α).Client β)
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α)
    (hsent : sent ∉ w)
    (ht : IsSuffixTreeRTree (revSent w sent) frW.tree) (htD : frD.tree = frW.tree)
    (hexp : ∀ u c, frW.exp u c = true ↔ HasHardWLink (revSent w sent) u c)
    (hk :
      let next := weinerBothNext (revSent w sent) w.length sd x
        (weinerLowestWLinkAnc (revSent w sent) x) frW frD
      (ltrLowerSpec α).ValidHistory ((next.1, next.2.1), bv, m)
        ((ltrLowerSpec α).clientHistory ((next.1, next.2.1), bv, m) (k next.2.2))) :
    (ltrLowerSpec α).ValidHistory ((frW, frD), bv, m)
      ((ltrLowerSpec α).clientHistory ((frW, frD), bv, m)
        (weinerBothClient (revSent w sent) w.length sd x
          (weinerLowestWLinkAnc (revSent w sent) x) k)) := by
  have hw := hasUniqueSentinel_revSent hsent
  have hfresh : (x :: revSent w sent) ∉ frW.tree.nodes := by
    rw [ht.mem_nodes_iff]; intro h; have := h.isInfix.length_le; simp at this
  dsimp only [weinerBothClient, weinerBothNext] at hk ⊢
  cases ha? : weinerLowestWLinkAnc (revSent w sent) x with
  | none =>
    rw [ha?] at hk
    have hnil_mem : [] ∈ frW.tree.nodes := (ht.mem_nodes_iff []).mpr (isSTNode_nil _)
    simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
      fringeStep_insertLeaf, fringeStep_addColor] at hk ⊢
    exact ⟨⟨ht.nodup, hnil_mem, hfresh⟩,
      ⟨htD ▸ ht.nodup, htD ▸ hnil_mem, htD ▸ hfresh⟩, trivial, hk⟩
  | some a =>
    rw [ha?] at hk
    have ha := weinerRep_lowest_of_some ha?
    have ha_node : IsSTNode (revSent w sent) a := (isLowestWLinkAncestor_iff.mp ha).1
    have ha_mem : a ∈ frW.tree.nodes := (ht.mem_nodes_iff a).mpr ha_node
    simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
      fringeStep_hasColor] at hk ⊢
    cases hhb : frW.exp a x with
    | true =>
      rw [hhb] at hk
      have hhard : HasHardWLink (revSent w sent) a x := (hexp a x).mp hhb
      have hga_mem : (x :: a) ∈ frW.tree.nodes :=
        (ht.mem_nodes_iff (x :: a)).mpr (hasHardWLink_iff.mp hhard).2
      simp only [StateTransitionSpec.runClient,
        fringeStep_insertLeaf, fringeStep_addColor] at hk ⊢
      exact ⟨trivial, ⟨ht.nodup, hga_mem, hfresh⟩,
        ⟨htD ▸ ht.nodup, htD ▸ hga_mem, htD ▸ hfresh⟩, trivial, hk⟩
    | false =>
      rw [hhb] at hk
      obtain ⟨hsoft, v, hv_succ, hcd⟩ := ltr_soft_wlink_spec hsent ht hexp ha hhb
      rw [hv_succ] at hk
      have hxv_mem : (x :: v) ∈ frW.tree.nodes :=
        (ht.mem_nodes_iff (x :: v)).mpr (isClosestDescendant_iff.mp hcd).1
      have hga_fresh : (x :: a) ∉ frW.tree.nodes := by
        rw [ht.mem_nodes_iff]; exact (hasSoftWLink_iff.mp hsoft).2
      have hsp1 := RTree.splitEdge_spec ht.nodup hxv_mem hga_fresh
      have hga_mem1 : (x :: a) ∈ (frW.tree.splitEdge (x :: v) (x :: a)).nodes :=
        (hsp1.2.1 (x :: a)).mpr (Or.inr rfl)
      have hfresh1 : (x :: revSent w sent) ∉ (frW.tree.splitEdge (x :: v) (x :: a)).nodes := by
        rw [hsp1.2.1, ht.mem_nodes_iff]
        rintro (h | h)
        · have := h.isInfix.length_le; simp at this
        · have := congrArg List.length h
          have hlt := (ha.longest_prefix hw).1
          simp only [List.length_cons] at this; omega
      simp only [StateTransitionSpec.runClient, fringeStep_firstColoredDesc] at hk ⊢
      rw [hv_succ]
      simp only [StateTransitionSpec.runClient,
        fringeStep_splitEdge, fringeStep_insertLeaf, fringeStep_addColor]
      refine ⟨trivial, ⟨ht.nodup, ha_mem⟩, ⟨ht.nodup, hxv_mem, hga_fresh⟩,
        ⟨htD ▸ ht.nodup, htD ▸ hxv_mem, htD ▸ hga_fresh⟩,
        ⟨hsp1.1, hga_mem1, hfresh1⟩, ?_, trivial, trivial, hk⟩
      simp only [fringeStep_splitEdge, fringeValid_insertLeaf]
      rw [htD]
      exact ⟨hsp1.1, hga_mem1, hfresh1⟩

theorem weinerBothClient_run {β : Type u} (r : List α) (wlen : ℕ) (sd : List α → ℕ) (x : α)
    (a? : Option (List α)) (k : (List α → ℕ) → (ltrLowerSpec α).Client β)
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α) :
    let next := weinerBothNext r wlen sd x a? frW frD
    ((ltrLowerSpec α).runClient ((frW, frD), bv, m) (weinerBothClient r wlen sd x a? k)).1 =
      ((ltrLowerSpec α).runClient ((next.1, next.2.1), bv, m) (k next.2.2)).1 ∧
    ((ltrLowerSpec α).runClient ((frW, frD), bv, m) (weinerBothClient r wlen sd x a? k)).2.1 =
      ((ltrLowerSpec α).runClient ((next.1, next.2.1), bv, m) (k next.2.2)).2.1 := by
  dsimp only [weinerBothClient, weinerBothNext]
  cases a? with
  | none =>
    simp only [StateTransitionSpec.runClient, fringeStep_insertLeaf, fringeStep_addColor]
    exact ⟨trivial, trivial⟩
  | some a =>
    simp only [StateTransitionSpec.runClient, fringeStep_hasColor]
    cases frW.exp a x with
    | true =>
      simp only [StateTransitionSpec.runClient, fringeStep_insertLeaf, fringeStep_addColor]
      exact ⟨trivial, trivial⟩
    | false =>
      simp only [StateTransitionSpec.runClient, fringeStep_firstColoredDesc]
      cases RTree.eulerSuccAt frW.tree.eulerTour frW.exp (RTree.entryIdx frW.tree a) x with
      | none => exact ⟨rfl, rfl⟩
      | some v =>
        simp only [StateTransitionSpec.runClient,
          fringeStep_splitEdge, fringeStep_insertLeaf, fringeStep_addColor]
        exact ⟨trivial, trivial⟩

theorem weinerBothClient_cost_le {β : Type u} {w : List α} {sent x : α}
    {T_CP T_CP1 : ℕ → ℕ} (hmono : Monotone T_CP) (hmono1 : Monotone T_CP1)
    (T_LCA T_BV T_reg : ℕ) (sd : List α → ℕ) (k : (List α → ℕ) → (ltrLowerSpec α).Client β)
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α)
    (hsent : sent ∉ w)
    (ht : IsSuffixTreeRTree (revSent w sent) frW.tree) (htD : frD.tree = frW.tree)
    (hexp : ∀ u c, frW.exp u c = true ↔ HasHardWLink (revSent w sent) u c) :
    let next := weinerBothNext (revSent w sent) w.length sd x
      (weinerLowestWLinkAnc (revSent w sent) x) frW frD
    (ltrLowerSpec α).totalCost (ltrLowerCharge T_CP T_CP1 T_LCA T_BV T_reg)
      ((frW, frD), bv, m)
      ((ltrLowerSpec α).clientHistory ((frW, frD), bv, m)
        (weinerBothClient (revSent w sent) w.length sd x
          (weinerLowestWLinkAnc (revSent w sent) x) k)) ≤
    10 * T_CP (4 * (w.length + 2)) + 4 * T_CP1 (4 * (w.length + 2)) + 11 * T_LCA +
      (ltrLowerSpec α).totalCost (ltrLowerCharge T_CP T_CP1 T_LCA T_BV T_reg)
        ((next.1, next.2.1), bv, m)
        ((ltrLowerSpec α).clientHistory ((next.1, next.2.1), bv, m) (k next.2.2)) := by
  have hw := hasUniqueSentinel_revSent hsent
  have hlen_r : (revSent w sent).length = w.length + 1 := by
    rw [revSent_eq, List.length_append, List.length_reverse, List.length_singleton]
  have hlen_et : frW.tree.eulerTour.length ≤ 4 * (w.length + 1) := by
    simpa [hlen_r] using ht.eulerTour_length_le hw
  have h0 := hmono (show frW.tree.eulerTour.length ≤ 4 * (w.length + 2) by omega)
  have h1 := hmono (show frW.tree.eulerTour.length + 1 ≤ 4 * (w.length + 2) by omega)
  have h2 := hmono (show frW.tree.eulerTour.length + 2 ≤ 4 * (w.length + 2) by omega)
  have h3 := hmono (show frW.tree.eulerTour.length + 2 + 1 ≤ 4 * (w.length + 2) by omega)
  have h4 := hmono (show frW.tree.eulerTour.length + 4 ≤ 4 * (w.length + 2) by omega)
  have g1 := hmono1 (show frW.tree.eulerTour.length + 1 ≤ 4 * (w.length + 2) by omega)
  have g3 := hmono1 (show frW.tree.eulerTour.length + 2 + 1 ≤ 4 * (w.length + 2) by omega)
  dsimp only [weinerBothClient, weinerBothNext]
  cases ha? : weinerLowestWLinkAnc (revSent w sent) x with
  | none =>
    have hnil_mem : [] ∈ frW.tree.nodes := (ht.mem_nodes_iff []).mpr (isSTNode_nil _)
    have het1 : (frW.tree.insertLeaf [] (x :: revSent w sent)).eulerTour.length =
        frW.tree.eulerTour.length + 2 := by
      rw [RTree.insertLeaf_eulerTour ht.nodup hnil_mem, length_insertAt, length_insertAt]
    simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
      StateTransitionSpec.totalCost, fringeStep_insertLeaf, fringeStep_addColor]
    repeat first | rw [ltrLowerCharge_inl_inl] | rw [ltrLowerCharge_inl_inr]
    simp only [fringeCharge_insertLeaf, fringeCharge_addColor]
    rw [htD, het1]
    omega
  | some a =>
    have ha := weinerRep_lowest_of_some ha?
    simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
      fringeStep_hasColor]
    cases hhb : frW.exp a x with
    | true =>
      have hhard : HasHardWLink (revSent w sent) a x := (hexp a x).mp hhb
      have hga_mem : (x :: a) ∈ frW.tree.nodes :=
        (ht.mem_nodes_iff (x :: a)).mpr (hasHardWLink_iff.mp hhard).2
      have het1 : (frW.tree.insertLeaf (x :: a) (x :: revSent w sent)).eulerTour.length =
          frW.tree.eulerTour.length + 2 := by
        rw [RTree.insertLeaf_eulerTour ht.nodup hga_mem, length_insertAt, length_insertAt]
      simp only [StateTransitionSpec.runClient, StateTransitionSpec.totalCost,
        fringeStep_hasColor, fringeStep_insertLeaf, fringeStep_addColor]
      repeat first | rw [ltrLowerCharge_inl_inl] | rw [ltrLowerCharge_inl_inr]
      simp only [fringeCharge_hasColor, fringeCharge_insertLeaf, fringeCharge_addColor]
      rw [htD, het1]
      omega
    | false =>
      obtain ⟨hsoft, v, hv_succ, hcd⟩ := ltr_soft_wlink_spec hsent ht hexp ha hhb
      have hxv_mem : (x :: v) ∈ frW.tree.nodes :=
        (ht.mem_nodes_iff (x :: v)).mpr (isClosestDescendant_iff.mp hcd).1
      have hga_fresh : (x :: a) ∉ frW.tree.nodes := by
        rw [ht.mem_nodes_iff]; exact (hasSoftWLink_iff.mp hsoft).2
      have hsp1 := RTree.splitEdge_spec ht.nodup hxv_mem hga_fresh
      have hga_mem1 : (x :: a) ∈ (frW.tree.splitEdge (x :: v) (x :: a)).nodes :=
        (hsp1.2.1 (x :: a)).mpr (Or.inr rfl)
      have het1 : (frW.tree.splitEdge (x :: v) (x :: a)).eulerTour.length =
          frW.tree.eulerTour.length + 2 := by
        rw [RTree.splitEdge_eulerTour ht.nodup hxv_mem, length_insertAt, length_insertAt]
      have het2 :
          ((frW.tree.splitEdge (x :: v) (x :: a)).insertLeaf (x :: a)
            (x :: revSent w sent)).eulerTour.length =
          frW.tree.eulerTour.length + 4 := by
        rw [RTree.insertLeaf_eulerTour hsp1.1 hga_mem1, length_insertAt, length_insertAt, het1]
      simp only [StateTransitionSpec.runClient, fringeStep_firstColoredDesc]
      rw [hv_succ]
      simp only [StateTransitionSpec.runClient, StateTransitionSpec.totalCost,
        fringeStep_hasColor, fringeStep_firstColoredDesc, fringeStep_splitEdge,
        fringeStep_insertLeaf, fringeStep_addColor]
      repeat first | rw [ltrLowerCharge_inl_inl] | rw [ltrLowerCharge_inl_inr]
      simp only [fringeCharge_hasColor, fringeCharge_firstColoredDesc, fringeCharge_splitEdge,
        fringeCharge_insertLeaf, fringeCharge_addColor]
      rw [htD, het1, het2]
      omega

end LeftToRightClients

end

end Papers.arxiv_2604_27548
