module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Christoforos N.
   Hadjicostis, Karl H. Johansson, "Finite Time Privacy Preserving Quantized Average Consensus
   with Transmission Stopping", arXiv:2207.08244 (v1), https://arxiv.org/abs/2207.08244.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08244.Defs

/-!
# Computable Trace and Digraph Setup for Theorem 1 Bound Counterexample

This module defines the 35-node, 51-arc loopless strongly connected digraph `counterDigraph`,
valid private substate assignment `(counterUy, counterUz)`, and computable `FastState` step
evaluator used to disprove the polynomial upper bound of Theorem 1 in
`Disproofs.lean`.

## Main declarations

- `Papers.arxiv_2207_08244.counterDigraph`, `Papers.arxiv_2207_08244.counterOutOrder`,
  `Papers.arxiv_2207_08244.counter_isValidAssignment`
- `Papers.arxiv_2207_08244.FastState`, `Papers.arxiv_2207_08244.fastStep`,
  `Papers.arxiv_2207_08244.fastExec`, `Papers.arxiv_2207_08244.state57`,
  `Papers.arxiv_2207_08244.fastExec_57`, `Papers.arxiv_2207_08244.fastExec_not_cons_le_57`

## Source correspondence

- `main.tex` (`arXiv:2207.08244v1`):
  - Supporting construction for Theorem 1 (`\label{PROP1_max}`, lines 663-667)

## Formalization Notes

See `Disproofs.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_08244

/-- Boolean adjacency predicate for the 35-node binary-counter digraph. -/
@[expose] def counterAdj (u v : Fin 35) : Bool :=
  if u.1 = 0 then v.1 == 1
  else if u.1 ≤ 15 then v.1 == 0 || v.1 == u.1 + 1
  else if u.1 ≤ 33 then v.1 == u.1 + 1
  else v.1 == 16 || v.1 == 0

/-- 35-node loopless strongly connected digraph for the Theorem 1 bound counterexample. -/
@[expose] def counterDigraph : Digraph (Fin 35) where
  Adj u v := counterAdj u v = true

/-- Initial node states on the 35-node counterexample digraph (`1000` at node `16`, `0` else). -/
@[expose] def counterYInit (j : Fin 35) : ℤ :=
  if j.1 = 16 then 1000 else 0

/-- Definitional unfolding of `counterYInit`. -/
lemma counterYInit_def (j : Fin 35) :
    counterYInit j = if j.1 = 16 then 1000 else 0 := rfl

/-- Privacy `y`-substate sequence on the 35-node counterexample digraph. -/
@[expose] def counterUy (j : Fin 35) (s : ℕ) : ℤ :=
  if j.1 < 2 then 0
  else match s with
    | 0 => (j.1 : ℤ) + 1
    | 1 => (j.1 : ℤ) + 2
    | 2 => (j.1 : ℤ) + 3
    | 3 => 4 * counterYInit j - (3 * (j.1 : ℤ) + 6)
    | _ + 4 => 0

/-- Definitional unfolding of `counterUy`. -/
lemma counterUy_def (j : Fin 35) (s : ℕ) :
    counterUy j s = if j.1 < 2 then 0 else match s with
      | 0 => (j.1 : ℤ) + 1
      | 1 => (j.1 : ℤ) + 2
      | 2 => (j.1 : ℤ) + 3
      | 3 => 4 * counterYInit j - (3 * (j.1 : ℤ) + 6)
      | _ + 4 => 0 := rfl

/-- Privacy `z`-substate sequence on the 35-node counterexample digraph. -/
@[expose] def counterUz (_ : Fin 35) (s : ℕ) : ℕ :=
  if s ≤ 3 then 1 else 0

/-- Definitional unfolding of `counterUz`. -/
lemma counterUz_def (j : Fin 35) (s : ℕ) :
    counterUz j s = if s ≤ 3 then 1 else 0 := rfl

/-- Round-robin outgoing arc target index for node `j` at pointer `r`. -/
@[expose] def counterOutTarget (j r : ℕ) : ℕ :=
  if j = 0 then 1
  else if j ≤ 15 then if r % 2 = 0 then 0 else j + 1
  else if j ≤ 33 then j + 1
  else if r % 2 = 0 then 16 else 0

/-- Definitional unfolding of `counterOutTarget`. -/
lemma counterOutTarget_def (j r : ℕ) :
    counterOutTarget j r = if j = 0 then 1
      else if j ≤ 15 then if r % 2 = 0 then 0 else j + 1
      else if j ≤ 33 then j + 1
      else if r % 2 = 0 then 16 else 0 := rfl

/-- Explicit nodup list of in-neighbors for each node of `counterDigraph`. -/
@[expose] def inNbrs (j : ℕ) : List ℕ :=
  if j = 0 then [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 34]
  else if j ≤ 15 then [j - 1]
  else if j = 16 then [15, 34]
  else if j ≤ 34 then [j - 1]
  else []

/-- Computable per-node state snapshot used for fast trace evaluation of `counterDigraph`. -/
structure FastNode where
  /-- Buffered `y` mass. -/ yBuf : ℤ
  /-- Buffered `z` mass. -/ zBuf : ℕ
  /-- State numerator `y^s`. -/ ys : ℤ
  /-- State denominator `z^s`. -/ zs : ℕ
  /-- Substate index counter. -/ subCnt : ℕ
  /-- Outgoing pointer. -/ rrPtr : ℕ
  /-- Pending outgoing mass packet. -/ outMass : Option (ℕ × ℤ × ℕ)
  /-- Broadcast indicator. -/ bcast : Bool
  deriving DecidableEq

/-- Default padding node for out-of-range indices in `Vec6` containers. -/
@[expose] def fastDefault : FastNode :=
  ⟨0, 0, 0, 0, 0, 0, none, false⟩

/-- Fixed 6-tuple container supporting O(1) indexed access in `FastState`. -/
structure Vec6 (α : Type) where
  /-- Slot 0. -/ a0 : α
  /-- Slot 1. -/ a1 : α
  /-- Slot 2. -/ a2 : α
  /-- Slot 3. -/ a3 : α
  /-- Slot 4. -/ a4 : α
  /-- Slot 5. -/ a5 : α
  deriving DecidableEq

/-- Indexed lookup into a `Vec6` container. -/
@[expose] def Vec6.get {α : Type} (v : Vec6 α) : ℕ → α
  | 0 => v.a0
  | 1 => v.a1
  | 2 => v.a2
  | 3 => v.a3
  | 4 => v.a4
  | _ => v.a5

/-- Computable 35-node network state backed by nested `Vec6` containers. -/
abbrev FastState := Vec6 (Vec6 FastNode)

/-- Read node `i` from a `FastState`. -/
@[expose] def fastGet (st : FastState) (i : ℕ) : FastNode :=
  if Nat.blt i 18 then
    if Nat.blt i 6 then st.a0.get i
    else if Nat.blt i 12 then st.a1.get (i - 6)
    else st.a2.get (i - 12)
  else
    if Nat.blt i 24 then st.a3.get (i - 18)
    else if Nat.blt i 30 then st.a4.get (i - 24)
    else st.a5.get (i - 30)

/-- Build a `FastState` from a node function `ℕ → FastNode`. -/
@[expose] def fastOfFn (f : ℕ → FastNode) : FastState :=
  ⟨⟨f 0, f 1, f 2, f 3, f 4, f 5⟩,
   ⟨f 6, f 7, f 8, f 9, f 10, f 11⟩,
   ⟨f 12, f 13, f 14, f 15, f 16, f 17⟩,
   ⟨f 18, f 19, f 20, f 21, f 22, f 23⟩,
   ⟨f 24, f 25, f 26, f 27, f 28, f 29⟩,
   ⟨f 30, f 31, f 32, f 33, f 34, f 35⟩⟩

/-- Computable boolean strict comparison on `ℤ`. -/
@[expose] def intLt : ℤ → ℤ → Bool
  | .ofNat a, .ofNat b => Nat.blt a b
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc a, .negSucc b => Nat.blt b a

/-- Characterization of `intLt a b = true` as `a < b`. -/
lemma intLt_eq (a b : ℤ) : (intLt a b = true) ↔ a < b := by
  rcases a with a | a <;> rcases b with b | b <;> simp [intLt, Nat.blt_eq] <;> omega

/-- Computable boolean strict lexicographic order on `(z, y)`. -/
@[expose] def fastLexLt (z₁ : ℕ) (y₁ : ℤ) (z₂ : ℕ) (y₂ : ℤ) : Bool :=
  Nat.blt z₁ z₂ || (Nat.beq z₁ z₂ && intLt y₁ y₂)

/-- Characterization of `fastLexLt z₁ y₁ z₂ y₂ = true` as `lexLt z₁ y₁ z₂ y₂`. -/
lemma fastLexLt_eq (z₁ : ℕ) (y₁ : ℤ) (z₂ : ℕ) (y₂ : ℤ) :
    (fastLexLt z₁ y₁ z₂ y₂ = true) ↔ lexLt z₁ y₁ z₂ y₂ := by
  simp [fastLexLt, lexLt_def, Nat.blt_eq, Nat.beq_eq, intLt_eq]

/-- Natural-indexed version of `counterUy` for fast evaluation. -/
@[expose] def counterUyNat (j s : ℕ) : ℤ :=
  if Nat.blt j 2 then 0
  else match s with
    | 0 => (j : ℤ) + 1
    | 1 => (j : ℤ) + 2
    | 2 => (j : ℤ) + 3
    | 3 => (if Nat.beq j 16 then 4000 else 0) - (3 * (j : ℤ) + 6)
    | _ + 4 => 0

/-- Definitional unfolding of `counterUyNat`. -/
lemma counterUyNat_def (j s : ℕ) :
    counterUyNat j s = if Nat.blt j 2 then 0 else match s with
      | 0 => (j : ℤ) + 1
      | 1 => (j : ℤ) + 2
      | 2 => (j : ℤ) + 3
      | 3 => (if Nat.beq j 16 then 4000 else 0) - (3 * (j : ℤ) + 6)
      | _ + 4 => 0 := rfl

/-- Natural-indexed version of `counterUz` for fast evaluation. -/
@[expose] def counterUzNat (s : ℕ) : ℕ :=
  if Nat.ble s 3 then 1 else 0

/-- Definitional unfolding of `counterUzNat`. -/
lemma counterUzNat_def (s : ℕ) :
    counterUzNat s = if Nat.ble s 3 then 1 else 0 := rfl

/-- Accumulator for the in-neighbor fold in `fastStepNode`. -/
structure FoldAcc where
  /-- Trigger flag. -/ trig : Bool
  /-- Post-reception `y` mass. -/ yP : ℤ
  /-- Post-reception `z` mass. -/ zP : ℕ
  /-- Best received `z^s`. -/ e1Z : ℕ
  /-- Best received `y^s`. -/ e1Y : ℤ

/-- Single in-neighbor update step for `fastStepNode`. -/
@[expose] def foldStep (st : FastState) (j : ℕ) (a : FoldAcc) (i : ℕ) : FoldAcc :=
  let ni := fastGet st i
  let (hasM, ym, zm) := match ni.outMass with
    | some (t, ym, zm) => if Nat.beq t j then (true, ym, zm) else (false, 0, 0)
    | none => (false, 0, 0)
  let rxZ := if ni.bcast then ni.zs else 0
  let rxY := if ni.bcast then ni.ys else 0
  let better := fastLexLt a.e1Z a.e1Y rxZ rxY
  { trig := a.trig || hasM || !Nat.beq rxZ 0
    yP := a.yP + ym
    zP := a.zP + zm
    e1Z := if better then rxZ else a.e1Z
    e1Y := if better then rxY else a.e1Y }

/-- Definitional unfolding of `foldStep`. -/
lemma foldStep_def (st : FastState) (j : ℕ) (a : FoldAcc) (i : ℕ) :
    foldStep st j a i =
      let ni := fastGet st i
      let (hasM, ym, zm) := match ni.outMass with
        | some (t, ym, zm) => if Nat.beq t j then (true, ym, zm) else (false, 0, 0)
        | none => (false, 0, 0)
      let rxZ := if ni.bcast then ni.zs else 0
      let rxY := if ni.bcast then ni.ys else 0
      let better := fastLexLt a.e1Z a.e1Y rxZ rxY
      { trig := a.trig || hasM || !Nat.beq rxZ 0
        yP := a.yP + ym
        zP := a.zP + zm
        e1Z := if better then rxZ else a.e1Z
        e1Y := if better then rxY else a.e1Y } := rfl

/-- Computable single-node transition function for `FastState`. -/
@[expose] def fastStepNode (st : FastState) (j : ℕ) : FastNode :=
  if Nat.blt j 35 then
    let nj := fastGet st j
    let acc0 : FoldAcc := ⟨false, nj.yBuf, nj.zBuf, nj.zs, nj.ys⟩
    let acc := (inNbrs j).foldl (foldStep st j) acc0
    let etc1 := fastLexLt nj.zs nj.ys acc.e1Z acc.e1Y
    let etc2 := fastLexLt acc.e1Z acc.e1Y acc.zP acc.yP
    let nsZ := if acc.trig then (if etc2 then acc.zP else acc.e1Z) else nj.zs
    let nsY := if acc.trig then (if etc2 then acc.yP else acc.e1Y) else nj.ys
    let sBr := acc.trig && (etc1 || etc2)
    let etc3 := (Nat.blt 0 acc.zP && Nat.blt acc.zP nsZ) ||
      (Nat.beq acc.zP nsZ && intLt acc.yP nsY)
    let uzS := counterUzNat nj.subCnt
    let uyS := counterUyNat j nj.subCnt
    let mTr := (acc.trig && etc3) || Nat.beq uzS 1
    let outDeg := if Nat.beq j 0 || (Nat.ble 16 j && Nat.ble j 33) then 1 else 2
    { yBuf := if mTr then 0 else acc.yP
      zBuf := if mTr then 0 else acc.zP
      ys := nsY
      zs := nsZ
      subCnt := if mTr then nj.subCnt + 1 else nj.subCnt
      rrPtr := if mTr then (nj.rrPtr + 1) % outDeg else nj.rrPtr
      outMass := if mTr then
        some (counterOutTarget j nj.rrPtr, acc.yP + uyS, acc.zP + uzS) else none
      bcast := sBr }
  else fastDefault

/-- Definitional unfolding of `fastStepNode` for `j < 35`. -/
lemma fastStepNode_lt (st : FastState) {j : ℕ} (hj : j < 35) :
    fastStepNode st j =
      let nj := fastGet st j
      let acc0 : FoldAcc := ⟨false, nj.yBuf, nj.zBuf, nj.zs, nj.ys⟩
      let acc := (inNbrs j).foldl (foldStep st j) acc0
      let etc1 := fastLexLt nj.zs nj.ys acc.e1Z acc.e1Y
      let etc2 := fastLexLt acc.e1Z acc.e1Y acc.zP acc.yP
      let nsZ := if acc.trig then (if etc2 then acc.zP else acc.e1Z) else nj.zs
      let nsY := if acc.trig then (if etc2 then acc.yP else acc.e1Y) else nj.ys
      let sBr := acc.trig && (etc1 || etc2)
      let etc3 := (Nat.blt 0 acc.zP && Nat.blt acc.zP nsZ) ||
        (Nat.beq acc.zP nsZ && intLt acc.yP nsY)
      let uzS := counterUzNat nj.subCnt
      let uyS := counterUyNat j nj.subCnt
      let mTr := (acc.trig && etc3) || Nat.beq uzS 1
      let outDeg := if Nat.beq j 0 || (Nat.ble 16 j && Nat.ble j 33) then 1 else 2
      { yBuf := if mTr then 0 else acc.yP
        zBuf := if mTr then 0 else acc.zP
        ys := nsY
        zs := nsZ
        subCnt := if mTr then nj.subCnt + 1 else nj.subCnt
        rrPtr := if mTr then (nj.rrPtr + 1) % outDeg else nj.rrPtr
        outMass := if mTr then
          some (counterOutTarget j nj.rrPtr, acc.yP + uyS, acc.zP + uzS) else none
        bcast := sBr } := by
  simp only [fastStepNode, Nat.blt_eq, hj, ↓reduceIte]

/-- Computable one-step network transition on `FastState`. -/
@[expose] def fastStep (st : FastState) : FastState :=
  fastOfFn (fastStepNode st)

/-- Definitional unfolding of `fastStep`. -/
lemma fastStep_def (st : FastState) : fastStep st = fastOfFn (fastStepNode st) := rfl

/-- Computable initial `FastState` matching `initState`. -/
@[expose] def fastInit : FastState :=
  fastOfFn fun j ↦
    if Nat.blt j 35 then
      let u0 := counterUyNat j 0
      { yBuf := u0, zBuf := 1, ys := u0, zs := 1, subCnt := 1, rrPtr := 0,
        outMass := none, bcast := true }
    else fastDefault

/-- `n`-fold iteration of `fastStep`. -/
@[expose] def fastStepN : ℕ → FastState → FastState
  | 0, st => st
  | k + 1, st => fastStep (fastStepN k st)

/-- Zero-step unfolding of `fastStepN`. -/
lemma fastStepN_zero (st : FastState) : fastStepN 0 st = st := rfl

/-- Successor-step unfolding of `fastStepN`. -/
lemma fastStepN_succ (k : ℕ) (st : FastState) :
    fastStepN (k + 1) st = fastStep (fastStepN k st) := rfl

/-- Computable trajectory starting from `fastInit`. -/
@[expose] def fastExec : ℕ → FastState
  | 0 => fastInit
  | k + 1 => fastStep (fastExec k)

/-- Zero-step unfolding of `fastExec`. -/
lemma fastExec_zero : fastExec 0 = fastInit := rfl

/-- Successor-step unfolding of `fastExec`. -/
lemma fastExec_succ (k : ℕ) : fastExec (k + 1) = fastStep (fastExec k) := rfl

/-- Shift property `fastExec (a + b) = fastStepN b (fastExec a)`. -/
lemma fastExec_add (a b : ℕ) : fastExec (a + b) = fastStepN b (fastExec a) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc]; exact congrArg fastStep ih

/-- Shorthand `FastNode` with empty buffers, no pending mass, and `bcast = false`. -/
abbrev fnZ (ys : ℤ) (zs sc ptr : ℕ) : FastNode :=
  ⟨0, 0, ys, zs, sc, ptr, none, false⟩

/-- General `FastNode` literal shorthand for intermediate trace states. -/
abbrev fnN (yb : ℤ) (zb : ℕ) (ys : ℤ) (zs sc ptr : ℕ)
    (om : Option (ℕ × ℤ × ℕ)) (bc : Bool) : FastNode :=
  ⟨yb, zb, ys, zs, sc, ptr, om, bc⟩

private def state4 : FastState :=
  ⟨⟨fnN (-18) 62 (-18) 62 4 0 none true, fnN 0 0 280 31 5 0 (some (2, 106, 4)) false,
   fnN 0 0 280 31 4 1 none true, fnN 0 0 0 3 4 1 none true, fnZ 6 1 4 1, fnZ 7 1 4 1⟩,
  ⟨fnZ 8 1 4 1, fnZ 9 1 4 1, fnZ 10 1 4 1, fnZ 11 1 4 1, fnZ 12 1 4 1, fnZ 13 1 4 1⟩,
  ⟨fnZ 14 1 4 1, fnZ 15 1 4 1, fnZ 16 1 4 1, fnZ 17 1 4 1, fnN (-5) 4 (-5) 4 4 0 none true,
   fnN 0 0 90 3 5 0 (some (18, 3964, 2)) false⟩,
  ⟨fnN 33 4 33 4 4 0 none true, fnN (-5) 4 (-5) 4 4 0 none true,
   fnN (-5) 4 (-5) 4 4 0 none true, fnN (-5) 4 (-5) 4 4 0 none true,
   fnN (-5) 4 (-5) 4 4 0 none true, fnN (-5) 4 (-5) 4 4 0 none true⟩,
  ⟨fnN (-5) 4 (-5) 4 4 0 none true, fnN (-5) 4 (-5) 4 4 0 none true,
   fnN (-5) 4 (-5) 4 4 0 none true, fnN (-5) 4 (-5) 4 4 0 none true,
   fnN (-5) 4 (-5) 4 4 0 none true, fnN (-5) 4 (-5) 4 4 0 none true⟩,
  ⟨fnN (-5) 4 (-5) 4 4 0 none true, fnN (-5) 4 (-5) 4 4 0 none true,
   fnN (-5) 4 (-5) 4 4 0 none true, fnN (-5) 4 (-5) 4 4 0 none true,
   fnN (-5) 4 (-5) 4 4 1 none true, fastDefault⟩⟩

private def state8 : FastState :=
  ⟨⟨fnN (-18) 62 (-18) 62 4 0 none false, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0, fnN 0 0 (-18) 62 5 0 none true,
   fnN 0 0 280 31 5 0 (some (6, 106, 4)) false⟩,
  ⟨fnN 0 0 280 31 4 1 none true, fnN 0 0 0 3 4 1 none true, fnZ 10 1 4 1, fnZ 11 1 4 1,
   fnZ 12 1 4 1, fnZ 13 1 4 1⟩,
  ⟨fnZ 14 1 4 1, fnZ 15 1 4 1, fnZ 16 1 4 1, fnZ 17 1 4 1, fnN (-5) 4 (-5) 4 4 0 none false,
   fnZ (-5) 4 5 0⟩,
  ⟨fnN 3997 6 3997 6 4 0 none false, fnZ 3997 6 5 0, fnN (-10) 8 (-10) 8 4 0 none false,
   fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 0 none true, fnN (-5) 4 (-5) 4 4 0 none false⟩,
  ⟨fnN (-5) 4 (-5) 4 4 0 none false, fnN (-5) 4 (-5) 4 4 0 none false,
   fnN (-5) 4 (-5) 4 4 0 none false, fnN (-5) 4 (-5) 4 4 0 none false,
   fnN (-5) 4 (-5) 4 4 0 none false, fnN (-5) 4 (-5) 4 4 0 none false⟩,
  ⟨fnN (-5) 4 (-5) 4 4 0 none false, fnN (-5) 4 (-5) 4 4 0 none false,
   fnN (-5) 4 (-5) 4 4 0 none false, fnN (-5) 4 (-5) 4 4 0 none false,
   fnN (-5) 4 (-5) 4 4 1 none false, fastDefault⟩⟩

private def state12 : FastState :=
  ⟨⟨fnN (-18) 62 (-18) 62 4 0 none false, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnN 0 0 (-18) 62 5 0 none true,
   fnN 0 0 280 31 5 0 (some (10, 106, 4)) false, fnN 0 0 280 31 4 1 none true,
   fnN 0 0 0 3 4 1 none true⟩,
  ⟨fnZ 14 1 4 1, fnZ 15 1 4 1, fnZ 16 1 4 1, fnZ 17 1 4 1, fnN (-5) 4 (-5) 4 4 0 none false,
   fnZ (-5) 4 5 0⟩,
  ⟨fnN 3997 6 3997 6 4 0 none false, fnZ 3997 6 5 0, fnN (-10) 8 (-10) 8 4 0 none false,
   fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0⟩,
  ⟨fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 0 none true,
   fnN (-5) 4 (-5) 4 4 0 none false, fnN (-5) 4 (-5) 4 4 0 none false,
   fnN (-5) 4 (-5) 4 4 0 none false⟩,
  ⟨fnN (-5) 4 (-5) 4 4 0 none false, fnN (-5) 4 (-5) 4 4 0 none false,
   fnN (-5) 4 (-5) 4 4 0 none false, fnN (-5) 4 (-5) 4 4 0 none false,
   fnN (-5) 4 (-5) 4 4 1 none false, fastDefault⟩⟩

private def state16 : FastState :=
  ⟨⟨fnN (-18) 62 (-18) 62 4 0 none false, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0⟩,
  ⟨fnN 0 0 (-18) 62 5 0 none true, fnN 0 0 280 31 5 0 (some (14, 106, 4)) false,
   fnN 0 0 280 31 4 1 none true, fnN 0 0 0 3 4 1 none true, fnN (-5) 4 (-5) 4 4 0 none false,
   fnZ (-5) 4 5 0⟩,
  ⟨fnN 3997 6 3997 6 4 0 none false, fnZ 3997 6 5 0, fnN (-10) 8 (-10) 8 4 0 none false,
   fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0⟩,
  ⟨fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 0 none false,
   fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0⟩,
  ⟨fnN (-10) 8 (-10) 8 4 0 none true, fnN (-5) 4 (-5) 4 4 0 none false,
   fnN (-5) 4 (-5) 4 4 0 none false, fnN (-5) 4 (-5) 4 4 0 none false,
   fnN (-5) 4 (-5) 4 4 1 none false, fastDefault⟩⟩

private def state20 : FastState :=
  ⟨⟨fnN (-18) 62 (-18) 62 4 0 none false, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnN 0 0 (-18) 62 6 0 none true, fnN 0 0 280 31 7 0 (some (18, 106, 4)) false⟩,
  ⟨fnN 0 0 280 31 5 0 (some (19, 3992, 10)) true, fnZ 3997 6 5 0,
   fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 0 none false,
   fnZ (-10) 8 5 0⟩,
  ⟨fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 0 none false,
   fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0⟩,
  ⟨fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 0 none false,
   fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 1 none true, fastDefault⟩⟩

private def state24 : FastState :=
  ⟨⟨fnN (-18) 62 (-18) 62 4 0 none false, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 6 0,
   fnZ (-18) 62 7 0⟩,
  ⟨fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnN 0 0 (-18) 62 6 0 none true,
   fnN 0 0 280 31 7 0 (some (22, 106, 4)) false,
   fnN 0 0 280 31 5 0 (some (23, 3972, 26)) true, fnZ (-10) 8 5 0⟩,
  ⟨fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 0 none false,
   fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0⟩,
  ⟨fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 0 none false,
   fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 1 none false, fastDefault⟩⟩

private def state28 : FastState :=
  ⟨⟨fnN (-18) 62 (-18) 62 4 0 none false, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 6 0,
   fnZ (-18) 62 7 0⟩,
  ⟨fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0,
   fnZ (-18) 62 7 0⟩,
  ⟨fnN 0 0 (-18) 62 5 0 (some (25, 4068, 38)) true, fnN 0 0 4068 38 5 0 none true,
   fnN 0 0 3962 34 5 0 (some (27, (-10), 8)) true, fnZ (-10) 8 5 0,
   fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0⟩,
  ⟨fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 0 none false,
   fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 1 none false, fastDefault⟩⟩

private def state32 : FastState :=
  ⟨⟨fnN (-18) 62 (-18) 62 4 0 none false, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 6 0,
   fnZ (-18) 62 7 0⟩,
  ⟨fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0,
   fnZ (-18) 62 7 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 6 0, fnZ (-18) 62 6 0, fnZ (-18) 62 7 0,
   fnN 0 0 (-18) 62 6 0 (some (29, 4068, 38)) true, fnN 0 0 4068 38 6 0 none true⟩,
  ⟨fnN 0 0 3962 34 5 0 (some (31, (-30), 24)) true, fnZ (-10) 8 5 0,
   fnN (-10) 8 (-10) 8 4 0 none false, fnZ (-10) 8 5 0, fnN (-10) 8 (-10) 8 4 1 none false,
   fastDefault⟩⟩

private def state36 : FastState :=
  ⟨⟨fnN (-18) 62 (-18) 62 4 0 none false, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 6 0,
   fnZ (-18) 62 7 0⟩,
  ⟨fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0,
   fnZ (-18) 62 7 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 6 0, fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0,
   fnZ (-18) 62 7 0⟩,
  ⟨fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnN 0 0 (-18) 62 6 0 (some (33, 4068, 38)) true,
   fnN 0 0 4068 38 6 0 none true, fnN (-50) 40 (-50) 40 4 1 none true, fastDefault⟩⟩

private def state40 : FastState :=
  ⟨⟨fnZ 4018 78 5 0, fnN 0 0 4018 78 6 1 (some (0, (-18), 62)) true, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ 4018 78 6 0,
   fnN 0 0 4018 78 7 0 none true⟩,
  ⟨fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0,
   fnZ (-18) 62 7 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 6 0, fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0,
   fnZ (-18) 62 7 0⟩,
  ⟨fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0, fnZ (-18) 62 7 0,
   fnN 4018 78 4018 78 4 1 none false, fastDefault⟩⟩

private def state44 : FastState :=
  ⟨⟨fnN 0 0 4018 78 7 0 (some (1, (-18), 62)) false, fnZ 4018 78 7 0, fnZ 4018 78 6 1,
   fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnN 0 0 4018 78 5 0 none true⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ 4018 78 6 0,
   fnZ 4018 78 7 0⟩,
  ⟨fnZ 4018 78 6 0, fnZ 4018 78 7 0, fnZ 4018 78 6 0, fnN 0 0 4018 78 7 0 none true,
   fnZ (-18) 62 6 0, fnZ (-18) 62 7 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 6 0, fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0,
   fnZ (-18) 62 7 0⟩,
  ⟨fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0, fnZ (-18) 62 7 0,
   fnN 4018 78 4018 78 4 1 none false, fastDefault⟩⟩

private def state48 : FastState :=
  ⟨⟨fnZ 4018 78 8 0, fnZ 4018 78 9 0, fnN 0 0 4018 78 7 0 (some (3, (-18), 62)) false,
   fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0⟩,
  ⟨fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnN 0 0 4018 78 5 0 none true,
   fnZ (-18) 62 5 0, fnZ (-18) 62 5 0⟩,
  ⟨fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0, fnZ 4018 78 6 0,
   fnZ 4018 78 7 0⟩,
  ⟨fnZ 4018 78 6 0, fnZ 4018 78 7 0, fnZ 4018 78 6 0, fnZ 4018 78 7 0, fnZ 4018 78 6 0,
   fnZ 4018 78 7 0⟩,
  ⟨fnZ 4018 78 5 0, fnN 0 0 4018 78 6 0 none true, fnZ (-18) 62 6 0, fnZ (-18) 62 7 0,
   fnZ (-18) 62 6 0, fnZ (-18) 62 7 0⟩,
  ⟨fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0, fnZ (-18) 62 7 0,
   fnN 4018 78 4018 78 4 1 none false, fastDefault⟩⟩

private def state52 : FastState :=
  ⟨⟨fnN 0 0 4018 78 10 0 (some (1, (-18), 62)) false, fnZ 4018 78 10 1, fnZ 4018 78 7 0,
   fnZ 4018 78 6 1, fnZ 4018 78 5 0, fnZ 4018 78 5 0⟩,
⟨fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0,
   fnZ 4018 78 5 0⟩,
  ⟨fnZ 4018 78 5 0, fnN 0 0 4018 78 5 0 none true, fnZ (-18) 62 5 0, fnZ (-18) 62 5 0,
   fnZ 4018 78 6 0, fnZ 4018 78 7 0⟩,
  ⟨fnZ 4018 78 6 0, fnZ 4018 78 7 0, fnZ 4018 78 6 0, fnZ 4018 78 7 0, fnZ 4018 78 6 0,
   fnZ 4018 78 7 0⟩,
  ⟨fnZ 4018 78 5 0, fnZ 4018 78 6 0, fnZ 4018 78 6 0, fnZ 4018 78 7 0, fnZ 4018 78 6 0,
   fnN 0 0 4018 78 7 0 none true⟩,
  ⟨fnZ (-18) 62 6 0, fnZ (-18) 62 7 0, fnZ (-18) 62 6 0, fnZ (-18) 62 7 0,
   fnN 4018 78 4018 78 4 1 none false, fastDefault⟩⟩

private def state56 : FastState :=
  ⟨⟨fnZ 4018 78 11 0, fnN 0 0 4018 78 12 1 (some (0, (-18), 62)) false, fnZ 4018 78 8 1,
   fnZ 4018 78 6 1, fnZ 4018 78 5 0, fnZ 4018 78 5 0⟩,
  ⟨fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0,
   fnZ 4018 78 5 0⟩,
  ⟨fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 6 0,
   fnZ 4018 78 7 0⟩,
  ⟨fnZ 4018 78 6 0, fnZ 4018 78 7 0, fnZ 4018 78 6 0, fnZ 4018 78 7 0, fnZ 4018 78 6 0,
   fnZ 4018 78 7 0⟩,
  ⟨fnZ 4018 78 5 0, fnZ 4018 78 6 0, fnZ 4018 78 6 0, fnZ 4018 78 7 0, fnZ 4018 78 6 0,
   fnZ 4018 78 7 0⟩,
  ⟨fnZ 4018 78 6 0, fnZ 4018 78 7 0, fnZ 4018 78 6 0, fnN 0 0 4018 78 7 0 none true,
   fnN 4018 78 4018 78 4 1 none false, fastDefault⟩⟩

/-- Explicit `FastState` reached at step `57` (`CounterPhase 0 1 7`). -/
@[expose] def state57 : FastState :=
  ⟨⟨fnN 0 0 4018 78 12 0 (some (1, (-18), 62)) false, fnZ 4018 78 12 1, fnZ 4018 78 8 1,
   fnZ 4018 78 6 1, fnZ 4018 78 5 0, fnZ 4018 78 5 0⟩,
  ⟨fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0,
   fnZ 4018 78 5 0⟩,
  ⟨fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 5 0, fnZ 4018 78 6 0,
   fnZ 4018 78 7 0⟩,
  ⟨fnZ 4018 78 6 0, fnZ 4018 78 7 0, fnZ 4018 78 6 0, fnZ 4018 78 7 0, fnZ 4018 78 6 0,
   fnZ 4018 78 7 0⟩,
  ⟨fnZ 4018 78 5 0, fnZ 4018 78 6 0, fnZ 4018 78 6 0, fnZ 4018 78 7 0, fnZ 4018 78 6 0,
   fnZ 4018 78 7 0⟩,
  ⟨fnZ 4018 78 6 0, fnZ 4018 78 7 0, fnZ 4018 78 6 0, fnZ 4018 78 7 0,
   fnN 4018 78 4018 78 4 1 none false, fastDefault⟩⟩

private lemma fastExec_4 : fastExec 4 = state4 := by
  rw [show (4 : ℕ) = 0 + 4 from rfl, fastExec_add]; rfl

private lemma fastExec_8 : fastExec 8 = state8 := by
  rw [show (8 : ℕ) = 4 + 4 from rfl, fastExec_add, fastExec_4]; rfl

private lemma fastExec_12 : fastExec 12 = state12 := by
  rw [show (12 : ℕ) = 8 + 4 from rfl, fastExec_add, fastExec_8]; rfl

private lemma fastExec_16 : fastExec 16 = state16 := by
  rw [show (16 : ℕ) = 12 + 4 from rfl, fastExec_add, fastExec_12]; rfl

private lemma fastExec_20 : fastExec 20 = state20 := by
  rw [show (20 : ℕ) = 16 + 4 from rfl, fastExec_add, fastExec_16]; rfl

private lemma fastExec_24 : fastExec 24 = state24 := by
  rw [show (24 : ℕ) = 20 + 4 from rfl, fastExec_add, fastExec_20]; rfl

private lemma fastExec_28 : fastExec 28 = state28 := by
  rw [show (28 : ℕ) = 24 + 4 from rfl, fastExec_add, fastExec_24]; rfl

private lemma fastExec_32 : fastExec 32 = state32 := by
  rw [show (32 : ℕ) = 28 + 4 from rfl, fastExec_add, fastExec_28]; rfl

private lemma fastExec_36 : fastExec 36 = state36 := by
  rw [show (36 : ℕ) = 32 + 4 from rfl, fastExec_add, fastExec_32]; rfl

private lemma fastExec_40 : fastExec 40 = state40 := by
  rw [show (40 : ℕ) = 36 + 4 from rfl, fastExec_add, fastExec_36]; rfl

private lemma fastExec_44 : fastExec 44 = state44 := by
  rw [show (44 : ℕ) = 40 + 4 from rfl, fastExec_add, fastExec_40]; rfl

private lemma fastExec_48 : fastExec 48 = state48 := by
  rw [show (48 : ℕ) = 44 + 4 from rfl, fastExec_add, fastExec_44]; rfl

private lemma fastExec_52 : fastExec 52 = state52 := by
  rw [show (52 : ℕ) = 48 + 4 from rfl, fastExec_add, fastExec_48]; rfl

private lemma fastExec_56 : fastExec 56 = state56 := by
  rw [show (56 : ℕ) = 52 + 4 from rfl, fastExec_add, fastExec_52]; rfl

/-- Verification that `fastExec 57 = state57`. -/
lemma fastExec_57 : fastExec 57 = state57 := by
  rw [show (57 : ℕ) = 56 + 1 from rfl, fastExec_add, fastExec_56]; rfl

/-- Node `0` has not reached average consensus at any step `k ≤ 57`. -/
lemma fastExec_not_cons_le_57 (k : ℕ) (hk : k ≤ 57) :
    (fastGet (fastExec k) 0).ys * 35 ≠ (fastGet (fastExec k) 0).zs * 1000 := by
  have nc : ∀ (st : FastState) (n : ℕ),
      (∀ r : Fin n, (fastGet (fastStepN r.1 st) 0).ys * 35 ≠
        (fastGet (fastStepN r.1 st) 0).zs * 1000) →
      ∀ r < n, (fastGet (fastStepN r st) 0).ys * 35 ≠
        (fastGet (fastStepN r st) 0).zs * 1000 := fun _ _ h r hr ↦ h ⟨r, hr⟩
  rcases Nat.lt_or_ge k 4 with h | h
  · rw [← Nat.zero_add k, fastExec_add]; exact nc fastInit 4 (by decide) k h
  rcases Nat.lt_or_ge k 8 with h1 | h1
  · obtain ⟨r, rfl⟩ : ∃ r, k = 4 + r := ⟨k - 4, by omega⟩
    rw [fastExec_add, fastExec_4]; exact nc state4 4 (by decide) r (by omega)
  rcases Nat.lt_or_ge k 12 with h2 | h2
  · obtain ⟨r, rfl⟩ : ∃ r, k = 8 + r := ⟨k - 8, by omega⟩
    rw [fastExec_add, fastExec_8]; exact nc state8 4 (by decide) r (by omega)
  rcases Nat.lt_or_ge k 16 with h3 | h3
  · obtain ⟨r, rfl⟩ : ∃ r, k = 12 + r := ⟨k - 12, by omega⟩
    rw [fastExec_add, fastExec_12]; exact nc state12 4 (by decide) r (by omega)
  rcases Nat.lt_or_ge k 20 with h4 | h4
  · obtain ⟨r, rfl⟩ : ∃ r, k = 16 + r := ⟨k - 16, by omega⟩
    rw [fastExec_add, fastExec_16]; exact nc state16 4 (by decide) r (by omega)
  rcases Nat.lt_or_ge k 24 with h5 | h5
  · obtain ⟨r, rfl⟩ : ∃ r, k = 20 + r := ⟨k - 20, by omega⟩
    rw [fastExec_add, fastExec_20]; exact nc state20 4 (by decide) r (by omega)
  rcases Nat.lt_or_ge k 28 with h6 | h6
  · obtain ⟨r, rfl⟩ : ∃ r, k = 24 + r := ⟨k - 24, by omega⟩
    rw [fastExec_add, fastExec_24]; exact nc state24 4 (by decide) r (by omega)
  rcases Nat.lt_or_ge k 32 with h7 | h7
  · obtain ⟨r, rfl⟩ : ∃ r, k = 28 + r := ⟨k - 28, by omega⟩
    rw [fastExec_add, fastExec_28]; exact nc state28 4 (by decide) r (by omega)
  rcases Nat.lt_or_ge k 36 with h8 | h8
  · obtain ⟨r, rfl⟩ : ∃ r, k = 32 + r := ⟨k - 32, by omega⟩
    rw [fastExec_add, fastExec_32]; exact nc state32 4 (by decide) r (by omega)
  rcases Nat.lt_or_ge k 40 with h9 | h9
  · obtain ⟨r, rfl⟩ : ∃ r, k = 36 + r := ⟨k - 36, by omega⟩
    rw [fastExec_add, fastExec_36]; exact nc state36 4 (by decide) r (by omega)
  rcases Nat.lt_or_ge k 44 with h10 | h10
  · obtain ⟨r, rfl⟩ : ∃ r, k = 40 + r := ⟨k - 40, by omega⟩
    rw [fastExec_add, fastExec_40]; exact nc state40 4 (by decide) r (by omega)
  rcases Nat.lt_or_ge k 48 with h11 | h11
  · obtain ⟨r, rfl⟩ : ∃ r, k = 44 + r := ⟨k - 44, by omega⟩
    rw [fastExec_add, fastExec_44]; exact nc state44 4 (by decide) r (by omega)
  rcases Nat.lt_or_ge k 52 with h12 | h12
  · obtain ⟨r, rfl⟩ : ∃ r, k = 48 + r := ⟨k - 48, by omega⟩
    rw [fastExec_add, fastExec_48]; exact nc state48 4 (by decide) r (by omega)
  rcases Nat.lt_or_ge k 56 with h13 | h13
  · obtain ⟨r, rfl⟩ : ∃ r, k = 52 + r := ⟨k - 52, by omega⟩
    rw [fastExec_add, fastExec_52]; exact nc state52 4 (by decide) r (by omega)
  · obtain ⟨r, rfl⟩ : ∃ r, k = 56 + r := ⟨k - 56, by omega⟩
    rw [fastExec_add, fastExec_56]; exact nc state56 2 (by decide) r (by omega)

private instance instDecRelCounterAdj : DecidableRel counterDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (counterAdj u v = true))

/-- `counterDigraph` has no self-loops. -/
lemma counterDigraph_isLoopless : counterDigraph.IsLoopless := by
  intro v hv
  change counterAdj v v = true at hv
  simp only [counterAdj] at hv
  split_ifs at hv <;> simp at hv <;> omega

private lemma counterDigraph_adj_succ (a : ℕ) (ha : a < 34) :
    counterDigraph.Adj ⟨a, by omega⟩ ⟨a + 1, by omega⟩ := by
  change counterAdj ⟨a, by omega⟩ ⟨a + 1, by omega⟩ = true
  simp only [counterAdj]
  by_cases h0 : a = 0
  · subst h0; decide
  · by_cases h15 : a ≤ 15 <;> simp [h0, h15, show a ≤ 33 by omega]

private lemma counterDigraph_chain (a b : ℕ) (hab : a ≤ b) (hb : b < 35) :
    Relation.ReflTransGen counterDigraph.Adj ⟨a, by omega⟩ ⟨b, hb⟩ := by
  induction b, hab using Nat.le_induction with
  | base => exact .refl
  | succ m hm ih =>
    exact (ih (by omega)).trans (.single (counterDigraph_adj_succ m (by omega)))

/-- `counterDigraph` is strongly connected. -/
lemma counterDigraph_isStronglyConnected : counterDigraph.IsStronglyConnected := by
  intro u v
  by_cases huv : u.1 ≤ v.1
  · exact counterDigraph_chain u.1 v.1 huv v.2
  · have h34 : counterDigraph.Adj (34 : Fin 35) (0 : Fin 35) := by decide
    exact ((counterDigraph_chain u.1 34 (by omega) (by omega)).trans (.single h34)).trans
      (counterDigraph_chain 0 v.1 (Nat.zero_le _) v.2)

/-- Explicit formula for out-degrees in `counterDigraph`. -/
lemma counterDigraph_outDegree (u : Fin 35) :
    counterDigraph.outDegree u =
      if u.1 = 0 ∨ (16 ≤ u.1 ∧ u.1 ≤ 33) then 1 else 2 := by
  rw [Digraph.outDegree_eq_card_filter]
  have hmem (v : Fin 35) : counterDigraph.Adj u v ↔
      if u.1 = 0 then v.1 = 1
      else if u.1 ≤ 15 then v.1 = 0 ∨ v.1 = u.1 + 1
      else if u.1 ≤ 33 then v.1 = u.1 + 1
      else v.1 = 16 ∨ v.1 = 0 := by
    change counterAdj u v = true ↔ _
    simp only [counterAdj]
    split_ifs <;> simp [Bool.or_eq_true, beq_iff_eq]
  by_cases h0 : u.1 = 0
  · have hfilt : Finset.univ.filter (fun v ↦ counterDigraph.Adj u v) = {⟨1, by omega⟩} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmem v, h0,
        ↓reduceIte, Fin.ext_iff]
    rw [hfilt]; simp [h0]
  · by_cases h15 : u.1 ≤ 15
    · have hfilt : Finset.univ.filter (fun v ↦ counterDigraph.Adj u v) =
          {⟨0, by omega⟩, ⟨u.1 + 1, by omega⟩} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hmem v, h0, ↓reduceIte, h15, Fin.ext_iff]
      have hne : (⟨0, by omega⟩ : Fin 35) ≠ ⟨u.1 + 1, by omega⟩ := fun h ↦ by
        have hval : (0 : ℕ) = u.1 + 1 := congrArg Fin.val h
        omega
      rw [hfilt, Finset.card_pair hne]; split_ifs <;> omega
    · by_cases h33 : u.1 ≤ 33
      · have hfilt : Finset.univ.filter (fun v ↦ counterDigraph.Adj u v) =
            {⟨u.1 + 1, by omega⟩} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmem v,
            h0, ↓reduceIte, h15, h33, Fin.ext_iff]
        rw [hfilt]; simp only [Finset.card_singleton]; split_ifs <;> omega
      · have hfilt : Finset.univ.filter (fun v ↦ counterDigraph.Adj u v) =
            {(16 : Fin 35), (0 : Fin 35)} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hmem v, h0, ↓reduceIte, h15, h33, Fin.ext_iff]
          rfl
        have hne : (16 : Fin 35) ≠ (0 : Fin 35) := by decide
        rw [hfilt, Finset.card_pair hne]; split_ifs <;> omega

/-- Maximum out-degree of `counterDigraph` is `2`. -/
lemma counterDigraph_maxOutDegree : counterDigraph.maxOutDegree = 2 := by
  rw [Digraph.maxOutDegree_def]
  apply le_antisymm
  · refine Finset.sup_le fun u _ ↦ ?_
    rw [counterDigraph_outDegree]; split_ifs <;> omega
  · have h1 : counterDigraph.outDegree (1 : Fin 35) = 2 := by
      rw [counterDigraph_outDegree]; decide
    exact h1 ▸ Finset.le_sup (Finset.mem_univ (1 : Fin 35))

/-- `counterDigraph` has exactly `51` directed arcs. -/
lemma counterDigraph_arcCount : counterDigraph.arcCount = 51 := by
  rw [← Digraph.sum_outDegree_eq_arcCount]
  have h : (∑ u : Fin 35, counterDigraph.outDegree u) =
      ∑ u : Fin 35, if u.1 = 0 ∨ (16 ≤ u.1 ∧ u.1 ≤ 33) then 1 else 2 :=
    Finset.sum_congr rfl fun u _ ↦ counterDigraph_outDegree u
  rw [h]; decide

private lemma counterOutTarget_lt (j : Fin 35) (r : ℕ) : counterOutTarget j.1 r < 35 := by
  simp only [counterOutTarget]; split_ifs <;> omega

private lemma counterOutTarget_adj (j : Fin 35) (r : ℕ) :
    counterDigraph.Adj j ⟨counterOutTarget j.1 r, counterOutTarget_lt j r⟩ := by
  change counterAdj j ⟨counterOutTarget j.1 r, _⟩ = true
  simp only [counterAdj, counterOutTarget]; split_ifs <;> simp

/-- Canonical round-robin outgoing-edge ordering on `counterDigraph`. -/
noncomputable def counterOutOrder : OutOrder counterDigraph := fun j ↦ by
  classical
  let f : Fin (counterDigraph.outDegree j) → counterDigraph.outNeighborSet j :=
    fun r ↦ ⟨⟨counterOutTarget j.1 r.1, counterOutTarget_lt j r.1⟩, counterOutTarget_adj j r.1⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hval : counterOutTarget j.1 a.1 = counterOutTarget j.1 b.1 :=
      congrArg (fun x ↦ x.1.1) hab
    have hdeg := counterDigraph_outDegree j
    have ha : a.1 < if j.1 = 0 ∨ (16 ≤ j.1 ∧ j.1 ≤ 33) then 1 else 2 :=
      lt_of_lt_of_eq a.isLt hdeg
    have hb : b.1 < if j.1 = 0 ∨ (16 ≤ j.1 ∧ j.1 ≤ 33) then 1 else 2 :=
      lt_of_lt_of_eq b.isLt hdeg
    by_cases h1 : j.1 = 0 ∨ (16 ≤ j.1 ∧ j.1 ≤ 33)
    · have ha' : a.1 = 0 := by simp only [h1, ↓reduceIte] at ha; omega
      have hb' : b.1 = 0 := by simp only [h1, ↓reduceIte] at hb; omega
      exact Fin.ext (ha'.trans hb'.symm)
    · have ha' : a.1 = 0 ∨ a.1 = 1 := by simp only [h1, ↓reduceIte] at ha; omega
      have hb' : b.1 = 0 ∨ b.1 = 1 := by simp only [h1, ↓reduceIte] at hb; omega
      have hne : counterOutTarget j.1 0 ≠ counterOutTarget j.1 1 := by
        have h0 : j.1 ≠ 0 := fun h ↦ h1 (Or.inl h)
        by_cases h15 : j.1 ≤ 15
        · simp [counterOutTarget, h0, h15]
        · have h33 : ¬ j.1 ≤ 33 := fun h ↦ h1 (Or.inr ⟨by omega, h⟩)
          simp [counterOutTarget, h0, h15, h33]
      rcases ha' with ha0 | ha1 <;> rcases hb' with hb0 | hb1
      · exact Fin.ext (ha0.trans hb0.symm)
      · rw [ha0, hb1] at hval; exact (hne hval).elim
      · rw [ha1, hb0] at hval; exact (hne hval.symm).elim
      · exact Fin.ext (ha1.trans hb1.symm)
  have hcard : Fintype.card (Fin (counterDigraph.outDegree j)) =
      Fintype.card (counterDigraph.outNeighborSet j) := by
    rw [Fintype.card_fin, Digraph.outDegree_eq_ncard, Set.ncard_eq_toFinset_card']
    simp
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

/-- `rrNext` under `counterOutOrder` agrees with `counterOutTarget`. -/
lemma rrNext_counterOutOrder (j : Fin 35) (r : ℕ) :
    (rrNext counterDigraph counterOutOrder j r).1 = counterOutTarget j.1 r := by
  have hpos : 0 < counterDigraph.outDegree j := by
    rw [counterDigraph_outDegree]; split_ifs <;> omega
  simp only [rrNext_def, hpos, ↓reduceDIte, counterOutOrder, Equiv.ofBijective_apply]
  rw [counterDigraph_outDegree]
  by_cases h1 : j.1 = 0 ∨ (16 ≤ j.1 ∧ j.1 ≤ 33)
  · simp only [h1, ↓reduceIte, Nat.mod_one, counterOutTarget]
    split_ifs <;> first | rfl | omega
  · simp only [h1, ↓reduceIte, counterOutTarget]
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;> simp [hr]

/-- Private node set `{j | 2 ≤ j}` for the Theorem 1 bound counterexample. -/
@[expose] def counterVp : Set (Fin 35) := {j : Fin 35 | 2 ≤ j.1}
/-- Curious node set `{0}` for the Theorem 1 bound counterexample. -/
@[expose] def counterVc : Set (Fin 35) := {⟨0, by omega⟩}

/-- Membership characterization for `counterVp`. -/
lemma mem_counterVp (j : Fin 35) : j ∈ counterVp ↔ 2 ≤ j.1 := Iff.rfl

/-- Membership characterization for `counterVc`. -/
lemma mem_counterVc (j : Fin 35) : j ∈ counterVc ↔ j = ⟨0, by omega⟩ := Iff.rfl

/-- `(counterUy, counterUz)` is a valid private assignment on `counterDigraph`. -/
lemma counter_isValidAssignment :
    IsValidAssignment counterDigraph.maxOutDegree counterVp
      counterYInit counterUy counterUz := by
  rw [counterDigraph_maxOutDegree, isValidAssignment_def]
  refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · have hj2 : 2 ≤ j.1 := hj
    have hnot : ¬ j.1 < 2 := by omega
    refine ⟨⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, ?_⟩,
      fun s s' hs hs' hne ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, s = k + 4 := ⟨s - 4, by omega⟩
      simp [counterUy, hnot]
    · simp [counterUz, hs]
    · simp [counterUz, show ¬ s ≤ 3 by omega]
    · change ∑ s ∈ Finset.range 4, counterUy j s = 4 * counterYInit j
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        counterUy, hnot, ↓reduceIte]
      omega
    · by_cases hj16 : j.1 = 16
      · interval_cases s <;> interval_cases s' <;>
          simp [counterUy, counterYInit, hj16] <;> omega
      · interval_cases s <;> interval_cases s' <;>
          simp [counterUy, hnot, counterYInit, hj16] <;> omega
    · by_cases hj16 : j.1 = 16
      · interval_cases s <;> simp [counterUy, counterYInit, hj16]
      · interval_cases s <;> simp [counterUy, hnot, counterYInit, hj16] <;> omega
  · have hi2 : i.1 < 2 := by have : ¬ 2 ≤ i.1 := hi; omega
    have huy : counterUy i = nonPrivateUy 2 (counterYInit i) := by
      funext s; by_cases hs : s ≤ 3
      · simp [counterUy, counterYInit, hi2, hs, show i.1 ≠ 16 by omega]
      · have hgt : 2 + 1 < s := by omega
        simp [counterUy, hi2, hgt]
    have huz : counterUz i = canonicalUz 2 := by
      funext s; by_cases hs : s ≤ 3
      · simp [counterUz, hs]
      · have hgt : 2 + 1 < s := by omega
        simp [counterUz, hs, hgt]
    rw [huy, huz]
    exact isValidSubstates_nonPrivate 2 (counterYInit i)


private lemma vec6_get_sub {α : Type} (a0 a1 a2 a3 a4 a5 : α) (f : ℕ → α) (c i : ℕ)
    (h0 : a0 = f c) (h1 : a1 = f (c + 1)) (h2 : a2 = f (c + 2))
    (h3 : a3 = f (c + 3)) (h4 : a4 = f (c + 4)) (h5 : a5 = f (c + 5))
    (hc : c ≤ i) (hi : i < c + 6) :
    Vec6.get ⟨a0, a1, a2, a3, a4, a5⟩ (i - c) = f i := by
  have hk : i - c = 0 ∨ i - c = 1 ∨ i - c = 2 ∨ i - c = 3 ∨ i - c = 4 ∨ i - c = 5 := by
    omega
  rcases hk with h | h | h | h | h | h <;> rw [h] <;> simp only [Vec6.get]
  · exact h0.trans (congrArg f (by omega))
  · exact h1.trans (congrArg f (by omega))
  · exact h2.trans (congrArg f (by omega))
  · exact h3.trans (congrArg f (by omega))
  · exact h4.trans (congrArg f (by omega))
  · exact h5.trans (congrArg f (by omega))

/-- Evaluation of `fastGet (fastOfFn f) i` for `i < 35`. -/
lemma fastGet_fastOfFn (f : ℕ → FastNode) (i : ℕ) (hi : i < 35) :
    fastGet (fastOfFn f) i = f i := by
  simp only [fastGet, fastOfFn, Nat.blt_eq]
  split_ifs with h18 h6 h12 h24 h30
  · exact vec6_get_sub _ _ _ _ _ _ f 0 i rfl rfl rfl rfl rfl rfl (by omega) h6
  · exact vec6_get_sub _ _ _ _ _ _ f 6 i rfl rfl rfl rfl rfl rfl (by omega) h12
  · exact vec6_get_sub _ _ _ _ _ _ f 12 i rfl rfl rfl rfl rfl rfl (by omega) h18
  · exact vec6_get_sub _ _ _ _ _ _ f 18 i rfl rfl rfl rfl rfl rfl (by omega) h24
  · exact vec6_get_sub _ _ _ _ _ _ f 24 i rfl rfl rfl rfl rfl rfl (by omega) h30
  · exact vec6_get_sub _ _ _ _ _ _ f 30 i rfl rfl rfl rfl rfl rfl (by omega) (by omega)

/-- Node-wise lookup of `fastInit` for `j < 35`. -/
lemma fastGet_fastInit (j : ℕ) (hj : j < 35) :
    fastGet fastInit j =
      let u0 := counterUyNat j 0
      { yBuf := u0, zBuf := 1, ys := u0, zs := 1, subCnt := 1, rrPtr := 0,
        outMass := none, bcast := true } := by
  rw [fastInit, fastGet_fastOfFn _ j hj]
  simp [Nat.blt_eq, hj]


/-- Specification of `inNbrs j`: nodup, `< 35`, and membership iff `Adj`. -/
lemma inNbrs_spec (j : Fin 35) :
    (inNbrs j.1).Nodup ∧ (∀ i ∈ inNbrs j.1, i < 35) ∧
      (∀ i : Fin 35, i.1 ∈ inNbrs j.1 ↔ counterDigraph.Adj i j) := by
  revert j; decide


end Papers.arxiv_2207_08244
