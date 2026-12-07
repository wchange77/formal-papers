module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2601_12361.StarTree
public import Papers.arxiv_2601_12361.SuccinctDAGProps

/-!
# Fixed `Σ_k`/`Π_k` Hyper²LTL Formulas for Acyclic Structures (Section 6)

This module constructs the fixed closed `Σ_k` and `Π_k` Hyper²LTL formulas `phiSigmaAcyclic k` and
`phiPiAcyclic k` used in **Theorem `proofs:exphierarchy:complete`** (`main.tex:805-843`), proves
their syntactic alternation-rank and closure properties, and provides the prenex unpacking lemmas
for `ehBody k`.

## Main definitions

* `matchesSpec`, `blockIndexOf`: witness-block mask matching on variable indices `< 2 ^ r`.
* `ehBody`, `phiSigmaAcyclic`, `phiPiAcyclic`: fixed closed `Σ_k` and `Π_k` Hyper²LTL formulas.
* `ehEnv`: trace environment produced by unpacking all first-order quantifiers of `ehBody k`.

## Main results

* `phiSigmaAcyclic_isSigmaK`, `phiPiAcyclic_isPiK`, `phiSigmaAcyclic_closed`,
  `phiPiAcyclic_closed`: syntactic alternation-rank and closure guarantees.
* `satisfies_ehBody_iff`, `ehEnv_eval`, `sdMatchesBlock_iff`, `sdVarTrace_inj_on_bit`:
  evaluation lemmas for `ehBody k` on `succinctDAG`.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL

/-! ### Witness-Block Mask Specification Matching -/

/-- Whether variable index `v` matches every constrained bit `(true, val)` in `spec` below `r`. -/
@[expose]
def matchesSpec (r : ℕ) (spec : List (Bool × Bool)) (v : ℕ) : Bool :=
  (List.range r).all fun m ↦
    let p := spec.getD m (false, false)
    !p.1 || (v.testBit m == p.2)

theorem matchesSpec_eq_true_iff (r : ℕ) (spec : List (Bool × Bool)) (v : ℕ) :
    matchesSpec r spec v = true ↔
      ∀ m < r, (spec.getD m (false, false)).1 = true →
        v.testBit m = (spec.getD m (false, false)).2 := by
  simp only [matchesSpec, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq]
  refine forall₂_congr fun m _ ↦ ?_
  cases (spec.getD m (false, false)).1 <;> simp

/-- Deterministic block assignment for variable `v`: returns the first matching block index
`b < blocks.length`, or `blocks.length` if no block matches `v`. -/
@[expose]
def blockIndexOf (r : ℕ) (blocks : List (List (Bool × Bool))) (v : ℕ) : ℕ :=
  match (List.range blocks.length).find? (fun b ↦ matchesSpec r (blocks.getD b []) v) with
  | some b => b
  | none => blocks.length

/-- Explicit formula for `blockIndexOf`. -/
theorem blockIndexOf_eq (r : ℕ) (blocks : List (List (Bool × Bool))) (v : ℕ) :
    blockIndexOf r blocks v =
      match (List.range blocks.length).find? (fun b ↦ matchesSpec r (blocks.getD b []) v) with
      | some b => b
      | none => blocks.length := rfl

theorem blockIndexOf_le (r : ℕ) (blocks : List (List (Bool × Bool))) (v : ℕ) :
    blockIndexOf r blocks v ≤ blocks.length := by
  unfold blockIndexOf
  cases h : (List.range blocks.length).find? (fun b ↦ matchesSpec r (blocks.getD b []) v) with
  | none => exact le_rfl
  | some b =>
    have hm := List.mem_of_find?_eq_some h
    rw [List.mem_range] at hm
    dsimp only
    omega

theorem blockIndexOf_eq_of_unique {r : ℕ} {blocks : List (List (Bool × Bool))} {v b : ℕ}
    (hb : b < blocks.length) (hmatch : matchesSpec r (blocks[b]'hb) v = true)
    (huniq : ∀ b' (hb' : b' < blocks.length),
      matchesSpec r (blocks[b']'hb') v = true → b' = b) :
    blockIndexOf r blocks v = b := by
  unfold blockIndexOf
  cases h : (List.range blocks.length).find? (fun i ↦ matchesSpec r (blocks.getD i []) v) with
  | none =>
    have hf := List.find?_eq_none.mp h b (List.mem_range.mpr hb)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some] at hf
    exact absurd hmatch hf
  | some b' =>
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    rw [List.mem_range] at hm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some] at hp
    exact huniq b' hm hp

theorem blockIndexOf_eq_length_of_none {r : ℕ} {blocks : List (List (Bool × Bool))} {v : ℕ}
    (hnone : ∀ b (hb : b < blocks.length), matchesSpec r (blocks[b]'hb) v ≠ true) :
    blockIndexOf r blocks v = blocks.length := by
  unfold blockIndexOf
  have h : (List.range blocks.length).find?
      (fun i ↦ matchesSpec r (blocks.getD i []) v) = none := by
    rw [List.find?_eq_none]
    intro b hb
    rw [List.mem_range] at hb
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    exact hnone b hb
  rw [h]

/-! ### Fixed Prenex Formula Construction -/

/-- Trace variable for the initial-wire eval trace in `ehBody k`. -/
@[expose] def ehTvInit : ℕ := 0
/-- Trace variable for the gate trace in `ehBody k`. -/
@[expose] def ehTvGate : ℕ := 1
/-- Trace variable for the first input eval trace in `ehBody k`. -/
@[expose] def ehTvE1 : ℕ := 2
/-- Trace variable for the second input eval trace in `ehBody k`. -/
@[expose] def ehTvE2 : ℕ := 3
/-- Trace variable for the clause-index eval trace in `ehBody k`. -/
@[expose] def ehTvIdx : ℕ := 4
/-- Trace variable for the auxiliary initial-wire trace in `ehBody k`. -/
@[expose] def ehTvInit' : ℕ := 5
/-- Trace variable for the output-wire eval trace in `ehBody k`. -/
@[expose] def ehTvE0 : ℕ := 6
/-- Trace variable for the variable-assignment trace in `ehBody k`. -/
@[expose] def ehTvVar : ℕ := 7
/-- Trace variable for the literal-tag trace in `ehBody k`. -/
@[expose] def ehTvTag : ℕ := 8
/-- Trace variable for the output-map trace in `ehBody k`. -/
@[expose] def ehTvOM : ℕ := 9
/-- Trace variable for the block-mask trace of block `b` in `ehBody k`. -/
@[expose] def ehTvBlk (b : ℕ) : ℕ := 10 + b
/-- Trace variable for the positive-literal assignment trace of block `b` in `ehBody k`. -/
@[expose] def ehTvPos (k b : ℕ) : ℕ := 10 + k + b
/-- Trace variable for the negative-literal assignment trace of block `b` in `ehBody k`. -/
@[expose] def ehTvNeg (k b : ℕ) : ℕ := 10 + 2 * k + 1 + b
/-- Trace variable for the universal eval-consistency trace in `ehBody k`. -/
@[expose] def ehTvEv (k : ℕ) : ℕ := 10 + 3 * k + 2

/-- Iterated temporal `next` operator `X^n ψ`. -/
@[expose]
def ehNextN : ℕ → QFFormula → QFFormula
  | 0, ψ => ψ
  | n + 1, ψ => .next (ehNextN n ψ)

/-- Finite disjunction of `QFFormula`s (empty list yields `⊥` on `ehTvIdx`). -/
@[expose]
def ehBigOr : List QFFormula → QFFormula
  | [] => QFFormula.bot ehTvIdx
  | [ψ] => ψ
  | ψ :: ψs => .or ψ (ehBigOr ψs)

/-- Finite conjunction of `QFFormula`s (empty list yields `⊤` on `ehTvIdx`). -/
@[expose]
def ehBigAnd : List QFFormula → QFFormula
  | [] => QFFormula.top ehTvIdx
  | [ψ] => ψ
  | ψ :: ψs => QFFormula.and ψ (ehBigAnd ψs)

/-- Guard asserting trace `blkVar` is the unique block-mask trace for block `b`. -/
@[expose]
def ehIsBlockTrace (b blkVar : ℕ) : QFFormula :=
  QFFormula.and (sdAt1 blkVar sdApBlock) (ehNextN (b + 1) (.atom sdApBlockIdx blkVar))

/-- Temporal check that variable trace `vVar` satisfies every constrained bit of `blkVar`. -/
@[expose]
def ehMatchesBlock (vVar blkVar : ℕ) : QFFormula :=
  QFFormula.globally blkVar
    (QFFormula.imp (.atom sdApMask blkVar)
      (QFFormula.iff (.atom sdApBit vVar) (.atom sdApBit blkVar)))

/-- Check that trace `setVar` encodes `(v, true)` for the same variable `v` as `vVar`. -/
@[expose]
def ehVarTrueMatch (vVar setVar : ℕ) : QFFormula :=
  QFFormula.and (sdAt1 setVar sdApVar)
    (QFFormula.and (sdAt1 setVar sdApSign) (sdSameBit vVar setVar))

/-- Literal satisfaction for `vVar` using positive witness `posVar` and negative check `negVar`. -/
@[expose]
def ehLitSatIn (vVar posVar negVar : ℕ) : QFFormula :=
  .or
    (QFFormula.and (sdAt1 vVar sdApSign) (ehVarTrueMatch vVar posVar))
    (QFFormula.and (.neg (sdAt1 vVar sdApSign)) (.neg (ehVarTrueMatch vVar negVar)))

/-- Circuit-evaluation initializer check (E1): every `sdApEval ∧ sdApInit` trace lies in `X_{k+1}`.
-/
@[expose]
def ehInitCheck : QFFormula :=
  QFFormula.imp
    (QFFormula.and (sdAt1 ehTvInit sdApEval) (sdAt1 ehTvInit sdApInit))
    (QFFormula.and (sdAt1 ehTvInit' sdApEval)
    (QFFormula.and (sdSameIdx ehTvInit' ehTvInit)
    (QFFormula.and (sdApEq ehTvInit' sdApWire ehTvInit sdApWire)
      (QFFormula.iff (sdAt1 ehTvInit' sdApVal) (sdAt1 ehTvInit sdApVal)))))

/-- Circuit-evaluation gate closure check (E2) for `not`, `and`, `or` gates in `X_{k+1}`. -/
@[expose]
def ehGateCheck : QFFormula :=
  QFFormula.imp
    (QFFormula.and (sdAt1 ehTvGate sdApGate)
    (QFFormula.and (.or (sdAt1 ehTvGate sdApNot)
        (.or (sdAt1 ehTvGate sdApAnd) (sdAt1 ehTvGate sdApOr)))
    (QFFormula.and (sdAt1 ehTvE1 sdApEval)
    (QFFormula.and (sdAt1 ehTvE2 sdApEval)
    (QFFormula.and (sdSameIdx ehTvE1 ehTvE2)
    (QFFormula.and (sdApEq ehTvE1 sdApWire ehTvGate sdApIn1)
      (sdApEq ehTvE2 sdApWire ehTvGate sdApIn2)))))))
    (QFFormula.and (sdAt1 ehTvE0 sdApEval)
    (QFFormula.and (sdSameIdx ehTvE0 ehTvE1)
    (QFFormula.and (sdApEq ehTvE0 sdApWire ehTvGate sdApOut)
    (QFFormula.and
      (QFFormula.imp (sdAt1 ehTvGate sdApNot)
        (QFFormula.iff (sdAt1 ehTvE0 sdApVal) (.neg (sdAt1 ehTvE1 sdApVal))))
    (QFFormula.and
      (QFFormula.imp (sdAt1 ehTvGate sdApAnd)
        (QFFormula.iff (sdAt1 ehTvE0 sdApVal)
          (QFFormula.and (sdAt1 ehTvE1 sdApVal) (sdAt1 ehTvE2 sdApVal))))
      (QFFormula.imp (sdAt1 ehTvGate sdApOr)
        (QFFormula.iff (sdAt1 ehTvE0 sdApVal)
          (.or (sdAt1 ehTvE1 sdApVal) (sdAt1 ehTvE2 sdApVal)))))))))

/-- Circuit-evaluation uniqueness check (E3): `X_{k+1}` assigns at most one value per `(idx, w)`.
-/
@[expose]
def ehUniqCheck : QFFormula :=
  QFFormula.imp
    (QFFormula.and (sdAt1 ehTvE1 sdApEval)
    (QFFormula.and (sdAt1 ehTvE2 sdApEval)
    (QFFormula.and (sdSameIdx ehTvE1 ehTvE2)
      (sdApEq ehTvE1 sdApWire ehTvE2 sdApWire))))
    (QFFormula.iff (sdAt1 ehTvE1 sdApVal) (sdAt1 ehTvE2 sdApVal))

/-- Literal-decoding check: `ehTvVar` agrees bit-by-bit and on sign with the `ehTvTag`-selected
literal of clause `ehTvIdx` at output-map entry `ehTvOM` via evaluated wire `ehTvEv k`. -/
@[expose]
def ehLitMatch (k : ℕ) : QFFormula :=
  QFFormula.imp
    (QFFormula.and (sdAt1 ehTvOM sdApOutMap) (sdSameLitTag ehTvOM ehTvTag))
    (QFFormula.and (sdAt1 (ehTvEv k) sdApEval)
    (QFFormula.and (sdSameIdx (ehTvEv k) ehTvIdx)
    (QFFormula.and (sdApEq (ehTvEv k) sdApWire ehTvOM sdApWire)
    (QFFormula.and
      (QFFormula.imp (sdAt1 ehTvOM sdApSignMap)
        (QFFormula.iff (sdAt1 ehTvVar sdApSign) (sdAt1 (ehTvEv k) sdApVal)))
      (QFFormula.imp (.neg (sdAt1 ehTvOM sdApSignMap))
        (QFFormula.iff
          (QFFormula.eventually ehTvOM
            (QFFormula.and (.atom sdApPos ehTvOM) (.atom sdApBit ehTvVar)))
          (sdAt1 (ehTvEv k) sdApVal)))))))

/-- Satisfaction of literal `ehTvVar` across witness blocks `0, …, k - 1` or fallback block `k`. -/
@[expose]
def ehLitSat (k : ℕ) : QFFormula :=
  .or
    (ehBigOr ((List.range k).map fun b ↦
      QFFormula.and (ehMatchesBlock ehTvVar (ehTvBlk b))
        (ehLitSatIn ehTvVar (ehTvPos k b) (ehTvNeg k b))))
    (QFFormula.and
      (ehBigAnd ((List.range k).map fun b ↦ .neg (ehMatchesBlock ehTvVar (ehTvBlk b))))
      (ehLitSatIn ehTvVar (ehTvPos k k) (ehTvNeg k k)))

/-- Complete clause-satisfaction conjunct for clause index `ehTvIdx`. -/
@[expose]
def ehSatCheck (k : ℕ) : QFFormula :=
  QFFormula.imp (sdAt1 ehTvIdx sdApEval)
    (QFFormula.and (sdAt1 ehTvVar sdApVar)
    (QFFormula.and (sdAt1 ehTvTag sdApOutMap)
    (QFFormula.and (ehLitMatch k) (ehLitSat k))))

/-- Quantifier-free matrix of `ehBody k`. -/
@[expose]
def ehMatrix (k : ℕ) : QFFormula :=
  QFFormula.imp
    (ehBigAnd ((List.range k).map fun b ↦ ehIsBlockTrace b (ehTvBlk b)))
    (QFFormula.and ehInitCheck
    (QFFormula.and ehGateCheck
    (QFFormula.and ehUniqCheck (ehSatCheck k))))

/-- Prefix `∀ ehTvBlk b ∈ 𝔊` for `b = start, …, start + m - 1`. -/
@[expose]
def ehWrapForallBlk (start : ℕ) : ℕ → Formula → Formula
  | 0, φ => φ
  | m + 1, φ => .forallTrace (ehTvBlk start) globalSetVar (ehWrapForallBlk (start + 1) m φ)

/-- Prefix `∃ ehTvPos k b ∈ X_{b+1}` for `b = start, …, start + m - 1`. -/
@[expose]
def ehWrapExistsPos (k start : ℕ) : ℕ → Formula → Formula
  | 0, φ => φ
  | m + 1, φ => .existsTrace (ehTvPos k start) (start + 1) (ehWrapExistsPos k (start + 1) m φ)

/-- Prefix `∀ ehTvNeg k b ∈ X_{b+1}` for `b = start, …, start + m - 1`. -/
@[expose]
def ehWrapForallNeg (k start : ℕ) : ℕ → Formula → Formula
  | 0, φ => φ
  | m + 1, φ => .forallTrace (ehTvNeg k start) (start + 1) (ehWrapForallNeg k (start + 1) m φ)

/-- Strictly prenex, trace-closed first-order body verifying circuit evaluation in `X_{k+1}` and
3-CNF satisfaction across `X₁, …, X_{k+1}`. -/
@[expose]
def ehBody (k : ℕ) : Formula :=
  .forallTrace ehTvInit globalSetVar
  (.forallTrace ehTvGate globalSetVar
  (.forallTrace ehTvE1 (k + 1)
  (.forallTrace ehTvE2 (k + 1)
  (.forallTrace ehTvIdx globalSetVar
  (ehWrapForallBlk 0 k
    (.existsTrace ehTvInit' (k + 1)
    (.existsTrace ehTvE0 (k + 1)
    (.existsTrace ehTvVar globalSetVar
    (.existsTrace ehTvTag globalSetVar
    (ehWrapExistsPos k 0 (k + 1)
      (.forallTrace ehTvOM globalSetVar
      (ehWrapForallNeg k 0 (k + 1)
        (.existsTrace (ehTvEv k) (k + 1) (.qf (ehMatrix k)))))))))))))))

/-- Fixed closed `Σ_k`-Hyper²LTL formula for `Σ^{EXP}_{k+1}`-completeness on acyclic Kripke
structures (Section 6, Theorem `proofs:exphierarchy:complete`). -/
@[expose]
def phiSigmaAcyclic (k : ℕ) : Formula :=
  wrapSOFrom 0 (k + 1) (wrapNonemptyFrom 0 (k + 1)
    (if k % 2 = 0 then ehBody k else (ehBody k).dual))

/-- Fixed closed `Π_k`-Hyper²LTL formula for `Π^{EXP}_{k+1}`-completeness on acyclic Kripke
structures (Section 6, Theorem `proofs:exphierarchy:complete`), obtained by dualizing
`phiSigmaAcyclic k`. -/
@[expose]
def phiPiAcyclic (k : ℕ) : Formula :=
  (phiSigmaAcyclic k).dual

/-- Explicit formula for `ehIsBlockTrace`. -/
theorem ehIsBlockTrace_eq (b blkVar : ℕ) :
    ehIsBlockTrace b blkVar =
      QFFormula.and (sdAt1 blkVar sdApBlock) (ehNextN (b + 1) (.atom sdApBlockIdx blkVar)) := rfl

/-- Explicit formula for `ehVarTrueMatch`. -/
theorem ehVarTrueMatch_eq (vVar setVar : ℕ) :
    ehVarTrueMatch vVar setVar =
      QFFormula.and (sdAt1 setVar sdApVar)
        (QFFormula.and (sdAt1 setVar sdApSign) (sdSameBit vVar setVar)) := rfl

/-- Explicit formula for `ehLitSatIn`. -/
theorem ehLitSatIn_eq (vVar posVar negVar : ℕ) :
    ehLitSatIn vVar posVar negVar =
      .or
        (QFFormula.and (sdAt1 vVar sdApSign) (ehVarTrueMatch vVar posVar))
        (QFFormula.and (.neg (sdAt1 vVar sdApSign)) (.neg (ehVarTrueMatch vVar negVar))) := rfl

/-- Explicit formula for `ehInitCheck`. -/
theorem ehInitCheck_eq :
    ehInitCheck =
      QFFormula.imp
        (QFFormula.and (sdAt1 ehTvInit sdApEval) (sdAt1 ehTvInit sdApInit))
        (QFFormula.and (sdAt1 ehTvInit' sdApEval)
        (QFFormula.and (sdSameIdx ehTvInit' ehTvInit)
        (QFFormula.and (sdApEq ehTvInit' sdApWire ehTvInit sdApWire)
          (QFFormula.iff (sdAt1 ehTvInit' sdApVal) (sdAt1 ehTvInit sdApVal))))) := rfl

/-- Explicit formula for `ehGateCheck`. -/
theorem ehGateCheck_eq :
    ehGateCheck =
      QFFormula.imp
        (QFFormula.and (sdAt1 ehTvGate sdApGate)
        (QFFormula.and (.or (sdAt1 ehTvGate sdApNot)
            (.or (sdAt1 ehTvGate sdApAnd) (sdAt1 ehTvGate sdApOr)))
        (QFFormula.and (sdAt1 ehTvE1 sdApEval)
        (QFFormula.and (sdAt1 ehTvE2 sdApEval)
        (QFFormula.and (sdSameIdx ehTvE1 ehTvE2)
        (QFFormula.and (sdApEq ehTvE1 sdApWire ehTvGate sdApIn1)
          (sdApEq ehTvE2 sdApWire ehTvGate sdApIn2)))))))
        (QFFormula.and (sdAt1 ehTvE0 sdApEval)
        (QFFormula.and (sdSameIdx ehTvE0 ehTvE1)
        (QFFormula.and (sdApEq ehTvE0 sdApWire ehTvGate sdApOut)
        (QFFormula.and
          (QFFormula.imp (sdAt1 ehTvGate sdApNot)
            (QFFormula.iff (sdAt1 ehTvE0 sdApVal) (.neg (sdAt1 ehTvE1 sdApVal))))
        (QFFormula.and
          (QFFormula.imp (sdAt1 ehTvGate sdApAnd)
            (QFFormula.iff (sdAt1 ehTvE0 sdApVal)
              (QFFormula.and (sdAt1 ehTvE1 sdApVal) (sdAt1 ehTvE2 sdApVal))))
          (QFFormula.imp (sdAt1 ehTvGate sdApOr)
            (QFFormula.iff (sdAt1 ehTvE0 sdApVal)
              (.or (sdAt1 ehTvE1 sdApVal) (sdAt1 ehTvE2 sdApVal))))))))) := rfl

/-- Explicit formula for `ehUniqCheck`. -/
theorem ehUniqCheck_eq :
    ehUniqCheck =
      QFFormula.imp
        (QFFormula.and (sdAt1 ehTvE1 sdApEval)
        (QFFormula.and (sdAt1 ehTvE2 sdApEval)
        (QFFormula.and (sdSameIdx ehTvE1 ehTvE2)
          (sdApEq ehTvE1 sdApWire ehTvE2 sdApWire))))
        (QFFormula.iff (sdAt1 ehTvE1 sdApVal) (sdAt1 ehTvE2 sdApVal)) := rfl

/-- Explicit formula for `ehLitMatch`. -/
theorem ehLitMatch_eq (k : ℕ) :
    ehLitMatch k =
      QFFormula.imp
        (QFFormula.and (sdAt1 ehTvOM sdApOutMap) (sdSameLitTag ehTvOM ehTvTag))
        (QFFormula.and (sdAt1 (ehTvEv k) sdApEval)
        (QFFormula.and (sdSameIdx (ehTvEv k) ehTvIdx)
        (QFFormula.and (sdApEq (ehTvEv k) sdApWire ehTvOM sdApWire)
        (QFFormula.and
          (QFFormula.imp (sdAt1 ehTvOM sdApSignMap)
            (QFFormula.iff (sdAt1 ehTvVar sdApSign) (sdAt1 (ehTvEv k) sdApVal)))
          (QFFormula.imp (.neg (sdAt1 ehTvOM sdApSignMap))
            (QFFormula.iff
              (QFFormula.eventually ehTvOM
                (QFFormula.and (.atom sdApPos ehTvOM) (.atom sdApBit ehTvVar)))
              (sdAt1 (ehTvEv k) sdApVal))))))) := rfl

/-- Explicit formula for `ehLitSat`. -/
theorem ehLitSat_eq (k : ℕ) :
    ehLitSat k =
      .or
        (ehBigOr ((List.range k).map fun b ↦
          QFFormula.and (ehMatchesBlock ehTvVar (ehTvBlk b))
            (ehLitSatIn ehTvVar (ehTvPos k b) (ehTvNeg k b))))
        (QFFormula.and
          (ehBigAnd ((List.range k).map fun b ↦ .neg (ehMatchesBlock ehTvVar (ehTvBlk b))))
          (ehLitSatIn ehTvVar (ehTvPos k k) (ehTvNeg k k))) := rfl

/-- Explicit formula for `ehSatCheck`. -/
theorem ehSatCheck_eq (k : ℕ) :
    ehSatCheck k =
      QFFormula.imp (sdAt1 ehTvIdx sdApEval)
        (QFFormula.and (sdAt1 ehTvVar sdApVar)
        (QFFormula.and (sdAt1 ehTvTag sdApOutMap)
        (QFFormula.and (ehLitMatch k) (ehLitSat k)))) := rfl

/-- Explicit formula for `ehMatrix`. -/
theorem ehMatrix_eq (k : ℕ) :
    ehMatrix k =
      QFFormula.imp
        (ehBigAnd ((List.range k).map fun b ↦ ehIsBlockTrace b (ehTvBlk b)))
        (QFFormula.and ehInitCheck
        (QFFormula.and ehGateCheck
        (QFFormula.and ehUniqCheck (ehSatCheck k)))) := rfl

/-- Explicit formula for `phiSigmaAcyclic`. -/
theorem phiSigmaAcyclic_eq (k : ℕ) :
    phiSigmaAcyclic k =
      wrapSOFrom 0 (k + 1) (wrapNonemptyFrom 0 (k + 1)
        (if k % 2 = 0 then ehBody k else (ehBody k).dual)) := rfl

/-- Explicit formula for `phiPiAcyclic`. -/
theorem phiPiAcyclic_eq (k : ℕ) : phiPiAcyclic k = (phiSigmaAcyclic k).dual := rfl

/-! ### Syntactic Properties: Alternation Rank and Closedness -/

private theorem soQuantifiers_ehWrapForallBlk (s m : ℕ) (φ : Formula) :
    (ehWrapForallBlk s m φ).soQuantifiers = φ.soQuantifiers := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simpa [ehWrapForallBlk, Formula.soQuantifiers_forallTrace] using ih (s + 1)

private theorem soQuantifiers_ehWrapExistsPos (k s m : ℕ) (φ : Formula) :
    (ehWrapExistsPos k s m φ).soQuantifiers = φ.soQuantifiers := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simpa [ehWrapExistsPos, Formula.soQuantifiers_existsTrace] using ih (s + 1)

private theorem soQuantifiers_ehWrapForallNeg (k s m : ℕ) (φ : Formula) :
    (ehWrapForallNeg k s m φ).soQuantifiers = φ.soQuantifiers := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simpa [ehWrapForallNeg, Formula.soQuantifiers_forallTrace] using ih (s + 1)

private theorem mem_freeTraceVars_ehWrapForallBlk (s m : ℕ) (φ : Formula) (x : ℕ) :
    x ∈ (ehWrapForallBlk s m φ).freeTraceVars ↔
      x ∈ φ.freeTraceVars ∧ ∀ b, s ≤ b → b < s + m → x ≠ ehTvBlk b := by
  induction m generalizing s with
  | zero =>
    simp only [ehWrapForallBlk, Nat.add_zero]
    exact ⟨fun h ↦ ⟨h, fun b h1 h2 ↦ by omega⟩, fun h ↦ h.1⟩
  | succ m ih =>
    simp only [ehWrapForallBlk, Formula.freeTraceVars_forallTrace, List.mem_filter, bne_iff_ne,
      ih (s + 1)]
    constructor
    · rintro ⟨⟨hx, hrest⟩, hne⟩
      refine ⟨hx, fun b h1 h2 ↦ ?_⟩
      by_cases hbs : b = s
      · subst hbs; exact hne
      · exact hrest b (by omega) (by omega)
    · rintro ⟨hx, hall⟩
      exact ⟨⟨hx, fun b h1 h2 ↦ hall b (by omega) (by omega)⟩, hall s le_rfl (by omega)⟩

private theorem mem_freeTraceVars_ehWrapExistsPos (k s m : ℕ) (φ : Formula) (x : ℕ) :
    x ∈ (ehWrapExistsPos k s m φ).freeTraceVars ↔
      x ∈ φ.freeTraceVars ∧ ∀ b, s ≤ b → b < s + m → x ≠ ehTvPos k b := by
  induction m generalizing s with
  | zero =>
    simp only [ehWrapExistsPos, Nat.add_zero]
    exact ⟨fun h ↦ ⟨h, fun b h1 h2 ↦ by omega⟩, fun h ↦ h.1⟩
  | succ m ih =>
    simp only [ehWrapExistsPos, Formula.freeTraceVars_existsTrace, List.mem_filter, bne_iff_ne,
      ih (s + 1)]
    constructor
    · rintro ⟨⟨hx, hrest⟩, hne⟩
      refine ⟨hx, fun b h1 h2 ↦ ?_⟩
      by_cases hbs : b = s
      · subst hbs; exact hne
      · exact hrest b (by omega) (by omega)
    · rintro ⟨hx, hall⟩
      exact ⟨⟨hx, fun b h1 h2 ↦ hall b (by omega) (by omega)⟩, hall s le_rfl (by omega)⟩

private theorem mem_freeTraceVars_ehWrapForallNeg (k s m : ℕ) (φ : Formula) (x : ℕ) :
    x ∈ (ehWrapForallNeg k s m φ).freeTraceVars ↔
      x ∈ φ.freeTraceVars ∧ ∀ b, s ≤ b → b < s + m → x ≠ ehTvNeg k b := by
  induction m generalizing s with
  | zero =>
    simp only [ehWrapForallNeg, Nat.add_zero]
    exact ⟨fun h ↦ ⟨h, fun b h1 h2 ↦ by omega⟩, fun h ↦ h.1⟩
  | succ m ih =>
    simp only [ehWrapForallNeg, Formula.freeTraceVars_forallTrace, List.mem_filter, bne_iff_ne,
      ih (s + 1)]
    constructor
    · rintro ⟨⟨hx, hrest⟩, hne⟩
      refine ⟨hx, fun b h1 h2 ↦ ?_⟩
      by_cases hbs : b = s
      · subst hbs; exact hne
      · exact hrest b (by omega) (by omega)
    · rintro ⟨hx, hall⟩
      exact ⟨⟨hx, fun b h1 h2 ↦ hall b (by omega) (by omega)⟩, hall s le_rfl (by omega)⟩

private theorem mem_freeSetVars_ehWrapForallBlk (s m : ℕ) (φ : Formula) (X : ℕ) :
    X ∈ (ehWrapForallBlk s m φ).freeSetVars ↔
      (0 < m ∧ X = globalSetVar) ∨ X ∈ φ.freeSetVars := by
  induction m generalizing s with
  | zero => simp [ehWrapForallBlk]
  | succ m ih =>
    simp only [ehWrapForallBlk, Formula.freeSetVars_forallTrace, List.mem_cons, ih (s + 1)]
    constructor
    · rintro (rfl | ⟨_, rfl⟩ | h)
      · exact Or.inl ⟨Nat.succ_pos m, rfl⟩
      · exact Or.inl ⟨Nat.succ_pos m, rfl⟩
      · exact Or.inr h
    · rintro (⟨_, rfl⟩ | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)

private theorem mem_freeSetVars_ehWrapExistsPos (k s m : ℕ) (φ : Formula) (X : ℕ) :
    X ∈ (ehWrapExistsPos k s m φ).freeSetVars ↔
      (s + 1 ≤ X ∧ X ≤ s + m) ∨ X ∈ φ.freeSetVars := by
  induction m generalizing s with
  | zero =>
    simp only [ehWrapExistsPos, Nat.add_zero]
    exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ by omega) id⟩
  | succ m ih =>
    simp only [ehWrapExistsPos, Formula.freeSetVars_existsTrace, List.mem_cons, ih (s + 1)]
    constructor
    · rintro (rfl | ⟨h1, h2⟩ | h)
      · exact Or.inl ⟨le_rfl, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · by_cases hX : X = s + 1
        · exact Or.inl hX
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr h)

private theorem mem_freeSetVars_ehWrapForallNeg (k s m : ℕ) (φ : Formula) (X : ℕ) :
    X ∈ (ehWrapForallNeg k s m φ).freeSetVars ↔
      (s + 1 ≤ X ∧ X ≤ s + m) ∨ X ∈ φ.freeSetVars := by
  induction m generalizing s with
  | zero =>
    simp only [ehWrapForallNeg, Nat.add_zero]
    exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ by omega) id⟩
  | succ m ih =>
    simp only [ehWrapForallNeg, Formula.freeSetVars_forallTrace, List.mem_cons, ih (s + 1)]
    constructor
    · rintro (rfl | ⟨h1, h2⟩ | h)
      · exact Or.inl ⟨le_rfl, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · by_cases hX : X = s + 1
        · exact Or.inl hX
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr h)

private theorem freeTraceVars_ehNextN (n : ℕ) (ψ : QFFormula) :
    (ehNextN n ψ).freeTraceVars = ψ.freeTraceVars := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [ehNextN, QFFormula.freeTraceVars_next] using ih

private theorem freeTraceVars_ehBigOr (ls : List QFFormula) {x : ℕ}
    (hx : x ∈ (ehBigOr ls).freeTraceVars) :
    x = ehTvIdx ∨ ∃ ψ ∈ ls, x ∈ ψ.freeTraceVars := by
  induction ls with
  | nil =>
    simp only [ehBigOr, QFFormula.freeTraceVars_bot, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl <;> exact Or.inl rfl
  | cons ψ rest ih =>
    cases rest with
    | nil => exact Or.inr ⟨ψ, List.mem_cons_self, hx⟩
    | cons ψ₂ rest' =>
      simp only [ehBigOr, QFFormula.freeTraceVars_or, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact Or.inr ⟨ψ, List.mem_cons_self, h1⟩
      · rcases ih h2 with rfl | ⟨φ, hφ, hxf⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨φ, List.mem_cons_of_mem _ hφ, hxf⟩

private theorem freeTraceVars_ehBigAnd (ls : List QFFormula) {x : ℕ}
    (hx : x ∈ (ehBigAnd ls).freeTraceVars) :
    x = ehTvIdx ∨ ∃ ψ ∈ ls, x ∈ ψ.freeTraceVars := by
  induction ls with
  | nil =>
    simp only [ehBigAnd, QFFormula.freeTraceVars_top, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl <;> exact Or.inl rfl
  | cons ψ rest ih =>
    cases rest with
    | nil => exact Or.inr ⟨ψ, List.mem_cons_self, hx⟩
    | cons ψ₂ rest' =>
      simp only [ehBigAnd, QFFormula.freeTraceVars_and, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact Or.inr ⟨ψ, List.mem_cons_self, h1⟩
      · rcases ih h2 with rfl | ⟨φ, hφ, hxf⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨φ, List.mem_cons_of_mem _ hφ, hxf⟩

private theorem freeTraceVars_ehMatchesBlock {v b x : ℕ}
    (hx : x ∈ (ehMatchesBlock v b).freeTraceVars) : x = v ∨ x = b := by
  simp only [ehMatchesBlock, QFFormula.freeTraceVars_globally, QFFormula.freeTraceVars_imp,
    QFFormula.freeTraceVars_iff, QFFormula.freeTraceVars_atom, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  tauto

private theorem freeTraceVars_ehLitSatIn {v p q x : ℕ}
    (hx : x ∈ (ehLitSatIn v p q).freeTraceVars) : x = v ∨ x = p ∨ x = q := by
  simp only [ehLitSatIn, ehVarTrueMatch, QFFormula.freeTraceVars_or, QFFormula.freeTraceVars_and,
    QFFormula.freeTraceVars_neg, freeTraceVars_sdAt1, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ((rfl | rfl | rfl | h) | (rfl | rfl | rfl | h))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · rcases mem_freeTraceVars_sdSameBit h with rfl | rfl <;> tauto
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr rfl)
  · rcases mem_freeTraceVars_sdSameBit h with rfl | rfl <;> tauto

private theorem freeTraceVars_ehLitMatch {k x : ℕ}
    (hx : x ∈ (ehLitMatch k).freeTraceVars) :
    x = ehTvOM ∨ x = ehTvTag ∨ x = ehTvEv k ∨ x = ehTvIdx ∨ x = ehTvVar := by
  simp only [ehLitMatch, QFFormula.freeTraceVars_imp, QFFormula.freeTraceVars_and,
    QFFormula.freeTraceVars_iff, QFFormula.freeTraceVars_neg, QFFormula.freeTraceVars_eventually,
    QFFormula.freeTraceVars_atom, freeTraceVars_sdAt1, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with (h1 | hlt) | (h2 | hidx | hwire | h3 | h4)
  · tauto
  · rcases mem_freeTraceVars_sdSameLitTag hlt with rfl | rfl <;> tauto
  · tauto
  · rcases mem_freeTraceVars_sdSameIdx hidx with rfl | rfl <;> tauto
  · rcases mem_freeTraceVars_sdApEq hwire with rfl | rfl <;> tauto
  · tauto
  · tauto

theorem soQuantifiers_ehBody (k : ℕ) : (ehBody k).soQuantifiers = [] := by
  simp [ehBody, Formula.soQuantifiers_forallTrace, Formula.soQuantifiers_existsTrace,
    Formula.soQuantifiers_qf, soQuantifiers_ehWrapForallBlk,
    soQuantifiers_ehWrapExistsPos, soQuantifiers_ehWrapForallNeg]

theorem freeTraceVars_ehBody (k : ℕ) : (ehBody k).freeTraceVars = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro x hx
  simp only [ehBody, Formula.freeTraceVars_forallTrace, Formula.freeTraceVars_existsTrace,
    Formula.freeTraceVars_qf, List.mem_filter, bne_iff_ne,
    mem_freeTraceVars_ehWrapForallBlk, mem_freeTraceVars_ehWrapExistsPos,
    mem_freeTraceVars_ehWrapForallNeg] at hx
  rcases hx with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmat, hneEv⟩, hneNeg⟩, hne9⟩, hnePos⟩, hne8⟩, hne7⟩, hne6⟩, hne5⟩,
    hneBlk⟩, hne4⟩, hne3⟩, hne2⟩, hne1⟩, hne0⟩
  simp only [ehMatrix, QFFormula.freeTraceVars_imp, QFFormula.freeTraceVars_and,
    List.mem_append] at hmat
  rcases hmat with hpre | (hI | (hG | (hU | hS)))
  · rcases freeTraceVars_ehBigAnd _ hpre with rfl | ⟨ψ, hψ, hxψ⟩
    · exact hne4 rfl
    · simp only [List.mem_map, List.mem_range] at hψ
      rcases hψ with ⟨b, hb, rfl⟩
      simp only [ehIsBlockTrace, QFFormula.freeTraceVars_and, freeTraceVars_sdAt1,
        freeTraceVars_ehNextN, QFFormula.freeTraceVars_atom, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hxψ
      rcases hxψ with rfl | rfl <;> exact hneBlk b (Nat.zero_le b) (by omega) rfl
  · simp only [ehInitCheck, QFFormula.freeTraceVars_imp, QFFormula.freeTraceVars_and,
      QFFormula.freeTraceVars_iff, freeTraceVars_sdAt1, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hI
    rcases hI with (rfl | rfl) | (rfl | h | h | ((rfl | rfl) | (rfl | rfl)))
    all_goals try exact hne0 rfl
    all_goals try exact hne5 rfl
    · rcases mem_freeTraceVars_sdSameIdx h with rfl | rfl <;> [exact hne5 rfl; exact hne0 rfl]
    · rcases mem_freeTraceVars_sdApEq h with rfl | rfl <;> [exact hne5 rfl; exact hne0 rfl]
  · simp only [ehGateCheck, QFFormula.freeTraceVars_imp, QFFormula.freeTraceVars_and,
      QFFormula.freeTraceVars_or, QFFormula.freeTraceVars_neg, QFFormula.freeTraceVars_iff,
      freeTraceVars_sdAt1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with
      (rfl | (rfl | rfl | rfl) | rfl | rfl | h1 | h2 | h3) |
      (rfl | h4 | h5 | (rfl | ((rfl | rfl) | (rfl | rfl))) |
        (rfl | ((rfl | rfl | rfl) | ((rfl | rfl) | rfl))) |
        (rfl | ((rfl | rfl | rfl) | ((rfl | rfl) | rfl))))
    all_goals try exact hne1 rfl
    all_goals try exact hne2 rfl
    all_goals try exact hne3 rfl
    all_goals try exact hne6 rfl
    · rcases mem_freeTraceVars_sdSameIdx h1 with rfl | rfl <;> [exact hne2 rfl; exact hne3 rfl]
    · rcases mem_freeTraceVars_sdApEq h2 with rfl | rfl <;> [exact hne2 rfl; exact hne1 rfl]
    · rcases mem_freeTraceVars_sdApEq h3 with rfl | rfl <;> [exact hne3 rfl; exact hne1 rfl]
    · rcases mem_freeTraceVars_sdSameIdx h4 with rfl | rfl <;> [exact hne6 rfl; exact hne2 rfl]
    · rcases mem_freeTraceVars_sdApEq h5 with rfl | rfl <;> [exact hne6 rfl; exact hne1 rfl]
  · simp only [ehUniqCheck, QFFormula.freeTraceVars_imp, QFFormula.freeTraceVars_and,
      QFFormula.freeTraceVars_iff, freeTraceVars_sdAt1, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hU
    rcases hU with (rfl | rfl | h1 | h2) | ((rfl | rfl) | (rfl | rfl))
    · exact hne2 rfl
    · exact hne3 rfl
    · rcases mem_freeTraceVars_sdSameIdx h1 with rfl | rfl <;> [exact hne2 rfl; exact hne3 rfl]
    · rcases mem_freeTraceVars_sdApEq h2 with rfl | rfl <;> [exact hne2 rfl; exact hne3 rfl]
    · exact hne2 rfl
    · exact hne3 rfl
    · exact hne3 rfl
    · exact hne2 rfl
  · simp only [ehSatCheck, QFFormula.freeTraceVars_imp, QFFormula.freeTraceVars_and,
      freeTraceVars_sdAt1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | hLM | hLS
    · exact hne4 rfl
    · exact hne7 rfl
    · exact hne8 rfl
    · rcases freeTraceVars_ehLitMatch hLM with rfl | rfl | rfl | rfl | rfl
      · exact hne9 rfl
      · exact hne8 rfl
      · exact hneEv rfl
      · exact hne4 rfl
      · exact hne7 rfl
    · simp only [ehLitSat, QFFormula.freeTraceVars_or, QFFormula.freeTraceVars_and,
        List.mem_append] at hLS
      rcases hLS with hB | (hNotB | hK)
      · rcases freeTraceVars_ehBigOr _ hB with rfl | ⟨ψ, hψ, hxψ⟩
        · exact hne4 rfl
        · simp only [List.mem_map, List.mem_range] at hψ
          rcases hψ with ⟨b, hb, rfl⟩
          simp only [QFFormula.freeTraceVars_and, List.mem_append] at hxψ
          rcases hxψ with hm | hs
          · rcases freeTraceVars_ehMatchesBlock hm with rfl | rfl
            · exact hne7 rfl
            · exact hneBlk b (Nat.zero_le b) (by omega) rfl
          · rcases freeTraceVars_ehLitSatIn hs with rfl | rfl | rfl
            · exact hne7 rfl
            · exact hnePos b (Nat.zero_le b) (by omega) rfl
            · exact hneNeg b (Nat.zero_le b) (by omega) rfl
      · rcases freeTraceVars_ehBigAnd _ hNotB with rfl | ⟨ψ, hψ, hxψ⟩
        · exact hne4 rfl
        · simp only [List.mem_map, List.mem_range] at hψ
          rcases hψ with ⟨b, hb, rfl⟩
          rw [QFFormula.freeTraceVars_neg] at hxψ
          rcases freeTraceVars_ehMatchesBlock hxψ with rfl | rfl
          · exact hne7 rfl
          · exact hneBlk b (Nat.zero_le b) (by omega) rfl
      · rcases freeTraceVars_ehLitSatIn hK with rfl | rfl | rfl
        · exact hne7 rfl
        · exact hnePos k (Nat.zero_le k) (by omega) rfl
        · exact hneNeg k (Nat.zero_le k) (by omega) rfl

theorem freeSetVars_ehBody_le (k : ℕ) :
    ∀ X ∈ (ehBody k).freeSetVars, X ≤ k + 1 := by
  intro X hX
  simp only [ehBody, Formula.freeSetVars_forallTrace, Formula.freeSetVars_existsTrace,
    Formula.freeSetVars_qf, List.mem_cons, List.not_mem_nil, or_false,
    mem_freeSetVars_ehWrapForallBlk, mem_freeSetVars_ehWrapExistsPos,
    mem_freeSetVars_ehWrapForallNeg] at hX
  rcases hX with rfl | rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl |
    ⟨_, h2⟩ | rfl | ⟨_, h2⟩ | rfl
  all_goals first | omega | simp [globalSetVar_eq]

/-- `phiSigmaAcyclic k` belongs to the `Σ_k` fragment of Hyper²LTL. -/
theorem phiSigmaAcyclic_isSigmaK (k : ℕ) : (phiSigmaAcyclic k).IsSigmaK k := by
  unfold phiSigmaAcyclic
  refine isSigmaK_wrapSO_wrapNonempty k _ ?_
  split_ifs
  · exact soQuantifiers_ehBody k
  · rw [Formula.soQuantifiers_dual, soQuantifiers_ehBody]; rfl

/-- `phiPiAcyclic k` belongs to the `Π_k` fragment of Hyper²LTL. -/
theorem phiPiAcyclic_isPiK (k : ℕ) : (phiPiAcyclic k).IsPiK k :=
  (Formula.isPiK_dual_iff k _).mpr (phiSigmaAcyclic_isSigmaK k)

/-- `phiSigmaAcyclic k` is a closed Hyper²LTL formula. -/
theorem phiSigmaAcyclic_closed (k : ℕ) : (phiSigmaAcyclic k).Closed := by
  unfold phiSigmaAcyclic
  refine closed_wrapSO_wrapNonempty k _ ?_ ?_
  · split_ifs
    · exact freeTraceVars_ehBody k
    · rw [freeTraceVars_dual]; exact freeTraceVars_ehBody k
  · intro X hX
    split_ifs at hX
    · exact freeSetVars_ehBody_le k X hX
    · rw [freeSetVars_dual] at hX; exact freeSetVars_ehBody_le k X hX

/-- `phiPiAcyclic k` is a closed Hyper²LTL formula. -/
theorem phiPiAcyclic_closed (k : ℕ) : (phiPiAcyclic k).Closed := by
  have hc := phiSigmaAcyclic_closed k
  exact ⟨by rw [phiPiAcyclic, freeTraceVars_dual]; exact hc.1,
    by rw [phiPiAcyclic, freeSetVars_dual]; exact hc.2⟩

/-! ### Semantic Evaluation Helpers for `ehBody k` -/

theorem satisfies_ehNextN (n : ℕ) (ρ : ℕ → Trace) (ψ : QFFormula) :
    QFFormula.satisfies ρ (ehNextN n ψ) ↔ QFFormula.satisfies (shiftEnv ρ n) ψ := by
  induction n generalizing ρ with
  | zero =>
    have h0 : shiftEnv ρ 0 = ρ := by funext π t; simp [shiftEnv_apply, shiftTrace_apply]
    simp [ehNextN, h0]
  | succ n ih =>
    simp only [ehNextN, QFFormula.satisfies_next, ih]
    have hshift : shiftEnv (shiftEnv ρ 1) n = shiftEnv ρ (n + 1) := by
      funext π t; simp [shiftEnv_apply, shiftTrace_apply]; ac_rfl
    rw [hshift]

theorem satisfies_ehBigOr (ρ : ℕ → Trace) (ls : List QFFormula) :
    QFFormula.satisfies ρ (ehBigOr ls) ↔ ∃ ψ ∈ ls, QFFormula.satisfies ρ ψ := by
  induction ls with
  | nil => simp [ehBigOr, QFFormula.satisfies_bot]
  | cons ψ rest ih =>
    cases rest with
    | nil => simp [ehBigOr]
    | cons ψ₂ rest' =>
      simp only [ehBigOr, QFFormula.satisfies_or, ih, List.mem_cons, exists_eq_or_imp]

theorem satisfies_ehBigAnd (ρ : ℕ → Trace) (ls : List QFFormula) :
    QFFormula.satisfies ρ (ehBigAnd ls) ↔ ∀ ψ ∈ ls, QFFormula.satisfies ρ ψ := by
  induction ls with
  | nil => simp [ehBigAnd, QFFormula.satisfies_top]
  | cons ψ rest ih =>
    cases rest with
    | nil => simp [ehBigAnd]
    | cons ψ₂ rest' =>
      simp only [ehBigAnd, QFFormula.satisfies_and, ih, List.mem_cons, forall_eq_or_imp]

private theorem satisfies_ehWrapForallBlk (T : Set Trace) (Δ : ℕ → Set Trace)
    (s m : ℕ) (φ : Formula) (ρ : ℕ → Trace) :
    Formula.satisfies T ρ Δ (ehWrapForallBlk s m φ) ↔
      ∀ f : Fin m → Trace, (∀ i : Fin m, f i ∈ Δ globalSetVar) →
        Formula.satisfies T
          (fun v ↦ if h : s + 10 ≤ v ∧ v < s + m + 10 then f ⟨v - (s + 10), by omega⟩ else ρ v)
          Δ φ := by
  induction m generalizing s ρ with
  | zero =>
    have hEq : (fun v ↦ if h : s + 10 ≤ v ∧ v < s + 0 + 10 then
        (Fin.elim0 : Fin 0 → Trace) ⟨v - (s + 10), by omega⟩ else ρ v) = ρ := by
      funext v; simp only [Nat.add_zero, show ¬(s + 10 ≤ v ∧ v < s + 10) by omega, ↓reduceDIte]
    constructor
    · intro h f _
      have hfn : (fun v ↦ if h : s + 10 ≤ v ∧ v < s + 0 + 10 then
          f ⟨v - (s + 10), by omega⟩ else ρ v) = ρ := by
        funext v; simp only [Nat.add_zero, show ¬(s + 10 ≤ v ∧ v < s + 10) by omega, ↓reduceDIte]
      rw [hfn]; exact h
    · intro h; simpa [ehWrapForallBlk, hEq] using h Fin.elim0 (fun i ↦ i.elim0)
  | succ m ih =>
    simp only [ehWrapForallBlk, Formula.satisfies_forallTrace, ih (s + 1)]
    constructor
    · intro h f hf
      have h1 := h (f 0) (hf 0) (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
      have hfn :
          (fun v ↦ if h : s + 1 + 10 ≤ v ∧ v < s + 1 + m + 10 then
              f (Fin.succ ⟨v - (s + 1 + 10), by omega⟩)
            else Function.update ρ (ehTvBlk s) (f 0) v) =
          (fun v ↦ if h : s + 10 ≤ v ∧ v < s + (m + 1) + 10 then
              f ⟨v - (s + 10), by omega⟩ else ρ v) := by
        funext v
        by_cases h10 : v = ehTvBlk s
        · subst h10
          have hlo : ¬(s + 1 + 10 ≤ ehTvBlk s ∧ ehTvBlk s < s + 1 + m + 10) := by
            simp only [ehTvBlk]; omega
          have hin : s + 10 ≤ ehTvBlk s ∧ ehTvBlk s < s + (m + 1) + 10 := by
            simp only [ehTvBlk]; omega
          simp only [hlo, hin, and_self, ↓reduceDIte, Function.update_self]
          congr 1; apply Fin.ext; simp only [ehTvBlk, Fin.val_zero]; omega
        · by_cases hr : s + 1 + 10 ≤ v ∧ v < s + 1 + m + 10
          · have hin : s + 10 ≤ v ∧ v < s + (m + 1) + 10 := by omega
            simp only [hr, hin, and_self, ↓reduceDIte]
            congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
          · have hnot : ¬(s + 10 ≤ v ∧ v < s + (m + 1) + 10) := by
              simp only [ehTvBlk] at h10; omega
            simp only [hr, hnot, ↓reduceDIte, Function.update_of_ne h10]
      rwa [hfn] at h1
    · intro h t ht f hf
      have h1 := h (Fin.cons t f) fun i ↦ by
        cases i using Fin.cases with | zero => exact ht | succ j => exact hf j
      have hfn :
          (fun v ↦ if h : s + 10 ≤ v ∧ v < s + (m + 1) + 10 then
              Fin.cons (α := fun _ ↦ Trace) t f ⟨v - (s + 10), by omega⟩ else ρ v) =
          (fun v ↦ if h : s + 1 + 10 ≤ v ∧ v < s + 1 + m + 10 then
              f ⟨v - (s + 1 + 10), by omega⟩
            else Function.update ρ (ehTvBlk s) t v) := by
        funext v
        by_cases h10 : v = ehTvBlk s
        · subst h10
          have hlo : ¬(s + 1 + 10 ≤ ehTvBlk s ∧ ehTvBlk s < s + 1 + m + 10) := by
            simp only [ehTvBlk]; omega
          have hin : s + 10 ≤ ehTvBlk s ∧ ehTvBlk s < s + (m + 1) + 10 := by
            simp only [ehTvBlk]; omega
          simp only [hlo, hin, and_self, ↓reduceDIte, Function.update_self]
          have h0 : (⟨ehTvBlk s - (s + 10), by omega⟩ : Fin (m + 1)) = 0 :=
            Fin.ext (by simp [ehTvBlk]; omega)
          rw [h0]; rfl
        · by_cases hr : s + 1 + 10 ≤ v ∧ v < s + 1 + m + 10
          · have hin : s + 10 ≤ v ∧ v < s + (m + 1) + 10 := by omega
            simp only [hr, hin, and_self, ↓reduceDIte]
            have hfin : (⟨v - (s + 10), by omega⟩ : Fin (m + 1)) =
                Fin.succ ⟨v - (s + 1 + 10), by omega⟩ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            rw [hfin]; rfl
          · have hnot : ¬(s + 10 ≤ v ∧ v < s + (m + 1) + 10) := by
              simp only [ehTvBlk] at h10; omega
            simp only [hr, hnot, ↓reduceDIte, Function.update_of_ne h10]
      rwa [hfn] at h1

private theorem satisfies_ehWrapExistsPos (T : Set Trace) (Δ : ℕ → Set Trace)
    (k s m : ℕ) (φ : Formula) (ρ : ℕ → Trace) :
    Formula.satisfies T ρ Δ (ehWrapExistsPos k s m φ) ↔
      ∃ f : Fin m → Trace, (∀ i : Fin m, f i ∈ Δ (s + i.1 + 1)) ∧
        Formula.satisfies T
          (fun v ↦ if h : 10 + k + s ≤ v ∧ v < 10 + k + s + m then
            f ⟨v - (10 + k + s), by omega⟩ else ρ v) Δ φ := by
  induction m generalizing s ρ with
  | zero =>
    constructor
    · intro h
      refine ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩
      have hfn : (fun v ↦ if h : 10 + k + s ≤ v ∧ v < 10 + k + s + 0 then
          (Fin.elim0 : Fin 0 → Trace) ⟨v - (10 + k + s), by omega⟩ else ρ v) = ρ := by
        funext v
        simp only [Nat.add_zero, show ¬(10 + k + s ≤ v ∧ v < 10 + k + s) by omega, ↓reduceDIte]
      rw [hfn]; exact h
    · rintro ⟨f, _, h⟩
      have hfn : (fun v ↦ if h : 10 + k + s ≤ v ∧ v < 10 + k + s + 0 then
          f ⟨v - (10 + k + s), by omega⟩ else ρ v) = ρ := by
        funext v
        simp only [Nat.add_zero, show ¬(10 + k + s ≤ v ∧ v < 10 + k + s) by omega, ↓reduceDIte]
      rwa [hfn] at h
  | succ m ih =>
    simp only [ehWrapExistsPos, Formula.satisfies_existsTrace, ih (s + 1)]
    constructor
    · rintro ⟨t, ht, f, hf, hsat⟩
      refine ⟨Fin.cons t f, fun i ↦ ?_, ?_⟩
      · cases i using Fin.cases with
        | zero => simpa using ht
        | succ j =>
          have hj := hf j
          rwa [show s + 1 + j.1 + 1 = s + (j.1 + 1) + 1 by omega] at hj
      · have hfn :
            (fun v ↦ if h : 10 + k + (s + 1) ≤ v ∧ v < 10 + k + (s + 1) + m then
                f ⟨v - (10 + k + (s + 1)), by omega⟩
              else Function.update ρ (ehTvPos k s) t v) =
            (fun v ↦ if h : 10 + k + s ≤ v ∧ v < 10 + k + s + (m + 1) then
                Fin.cons (α := fun _ ↦ Trace) t f ⟨v - (10 + k + s), by omega⟩ else ρ v) := by
          funext v
          by_cases h10 : v = ehTvPos k s
          · subst h10
            have hlo : ¬(10 + k + (s + 1) ≤ ehTvPos k s ∧
                ehTvPos k s < 10 + k + (s + 1) + m) := by simp only [ehTvPos]; omega
            have hin : 10 + k + s ≤ ehTvPos k s ∧ ehTvPos k s < 10 + k + s + (m + 1) := by
              simp only [ehTvPos]; omega
            simp only [hlo, hin, and_self, ↓reduceDIte, Function.update_self]
            have h0 : (⟨ehTvPos k s - (10 + k + s), by omega⟩ : Fin (m + 1)) = 0 :=
              Fin.ext (by simp [ehTvPos])
            rw [h0]; rfl
          · by_cases hr : 10 + k + (s + 1) ≤ v ∧ v < 10 + k + (s + 1) + m
            · have hin : 10 + k + s ≤ v ∧ v < 10 + k + s + (m + 1) := by omega
              simp only [hr, hin, and_self, ↓reduceDIte]
              have hfin : (⟨v - (10 + k + s), by omega⟩ : Fin (m + 1)) =
                  Fin.succ ⟨v - (10 + k + (s + 1)), by omega⟩ :=
                Fin.ext (by simp only [Fin.val_succ]; omega)
              rw [hfin]; rfl
            · have hnot : ¬(10 + k + s ≤ v ∧ v < 10 + k + s + (m + 1)) := by
                simp only [ehTvPos] at h10; omega
              simp only [hr, hnot, ↓reduceDIte, Function.update_of_ne h10]
        rwa [hfn] at hsat
    · rintro ⟨f, hf, hsat⟩
      refine ⟨f 0, by simpa using hf 0, fun i ↦ f i.succ, fun i ↦ ?_, ?_⟩
      · have hi := hf i.succ
        simp only [Fin.val_succ] at hi
        rwa [show s + (i.1 + 1) + 1 = s + 1 + i.1 + 1 by omega] at hi
      · have hfn :
            (fun v ↦ if h : 10 + k + s ≤ v ∧ v < 10 + k + s + (m + 1) then
                f ⟨v - (10 + k + s), by omega⟩ else ρ v) =
            (fun v ↦ if h : 10 + k + (s + 1) ≤ v ∧ v < 10 + k + (s + 1) + m then
                f (Fin.succ ⟨v - (10 + k + (s + 1)), by omega⟩)
              else Function.update ρ (ehTvPos k s) (f 0) v) := by
          funext v
          by_cases h10 : v = ehTvPos k s
          · subst h10
            have hlo : ¬(10 + k + (s + 1) ≤ ehTvPos k s ∧
                ehTvPos k s < 10 + k + (s + 1) + m) := by simp only [ehTvPos]; omega
            have hin : 10 + k + s ≤ ehTvPos k s ∧ ehTvPos k s < 10 + k + s + (m + 1) := by
              simp only [ehTvPos]; omega
            simp only [hlo, hin, and_self, ↓reduceDIte, Function.update_self]
            congr 1; apply Fin.ext; simp [ehTvPos]
          · by_cases hr : 10 + k + (s + 1) ≤ v ∧ v < 10 + k + (s + 1) + m
            · have hin : 10 + k + s ≤ v ∧ v < 10 + k + s + (m + 1) := by omega
              simp only [hr, hin, and_self, ↓reduceDIte]
              congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
            · have hnot : ¬(10 + k + s ≤ v ∧ v < 10 + k + s + (m + 1)) := by
                simp only [ehTvPos] at h10; omega
              simp only [hr, hnot, ↓reduceDIte, Function.update_of_ne h10]
        rwa [hfn] at hsat

private theorem satisfies_ehWrapForallNeg (T : Set Trace) (Δ : ℕ → Set Trace)
    (k s m : ℕ) (φ : Formula) (ρ : ℕ → Trace) :
    Formula.satisfies T ρ Δ (ehWrapForallNeg k s m φ) ↔
      ∀ f : Fin m → Trace, (∀ i : Fin m, f i ∈ Δ (s + i.1 + 1)) →
        Formula.satisfies T
          (fun v ↦ if h : 10 + 2 * k + 1 + s ≤ v ∧ v < 10 + 2 * k + 1 + s + m then
            f ⟨v - (10 + 2 * k + 1 + s), by omega⟩ else ρ v) Δ φ := by
  induction m generalizing s ρ with
  | zero =>
    constructor
    · intro h f _
      have hfn : (fun v ↦ if h : 10 + 2 * k + 1 + s ≤ v ∧ v < 10 + 2 * k + 1 + s + 0 then
          f ⟨v - (10 + 2 * k + 1 + s), by omega⟩ else ρ v) = ρ := by
        funext v
        simp only [Nat.add_zero,
          show ¬(10 + 2 * k + 1 + s ≤ v ∧ v < 10 + 2 * k + 1 + s) by omega, ↓reduceDIte]
      rw [hfn]; exact h
    · intro h
      have h1 := h Fin.elim0 (fun i ↦ i.elim0)
      have hfn : (fun v ↦ if h : 10 + 2 * k + 1 + s ≤ v ∧ v < 10 + 2 * k + 1 + s + 0 then
          (Fin.elim0 : Fin 0 → Trace) ⟨v - (10 + 2 * k + 1 + s), by omega⟩ else ρ v) = ρ := by
        funext v
        simp only [Nat.add_zero,
          show ¬(10 + 2 * k + 1 + s ≤ v ∧ v < 10 + 2 * k + 1 + s) by omega, ↓reduceDIte]
      rwa [hfn] at h1
  | succ m ih =>
    simp only [ehWrapForallNeg, Formula.satisfies_forallTrace, ih (s + 1)]
    constructor
    · intro h f hf
      have h1 := h (f 0) (by simpa using hf 0) (fun i ↦ f i.succ) (fun i ↦ by
        have hi := hf i.succ
        simp only [Fin.val_succ] at hi
        rwa [show s + (i.1 + 1) + 1 = s + 1 + i.1 + 1 by omega] at hi)
      have hfn :
          (fun v ↦ if h : 10 + 2 * k + 1 + (s + 1) ≤ v ∧ v < 10 + 2 * k + 1 + (s + 1) + m then
              f (Fin.succ ⟨v - (10 + 2 * k + 1 + (s + 1)), by omega⟩)
            else Function.update ρ (ehTvNeg k s) (f 0) v) =
          (fun v ↦ if h : 10 + 2 * k + 1 + s ≤ v ∧ v < 10 + 2 * k + 1 + s + (m + 1) then
              f ⟨v - (10 + 2 * k + 1 + s), by omega⟩ else ρ v) := by
        funext v
        by_cases h10 : v = ehTvNeg k s
        · subst h10
          have hlo : ¬(10 + 2 * k + 1 + (s + 1) ≤ ehTvNeg k s ∧
              ehTvNeg k s < 10 + 2 * k + 1 + (s + 1) + m) := by simp only [ehTvNeg]; omega
          have hin : 10 + 2 * k + 1 + s ≤ ehTvNeg k s ∧
              ehTvNeg k s < 10 + 2 * k + 1 + s + (m + 1) := by simp only [ehTvNeg]; omega
          simp only [hlo, hin, and_self, ↓reduceDIte, Function.update_self]
          congr 1; apply Fin.ext; simp [ehTvNeg]
        · by_cases hr : 10 + 2 * k + 1 + (s + 1) ≤ v ∧ v < 10 + 2 * k + 1 + (s + 1) + m
          · have hin : 10 + 2 * k + 1 + s ≤ v ∧ v < 10 + 2 * k + 1 + s + (m + 1) := by omega
            simp only [hr, hin, and_self, ↓reduceDIte]
            congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
          · have hnot : ¬(10 + 2 * k + 1 + s ≤ v ∧ v < 10 + 2 * k + 1 + s + (m + 1)) := by
              simp only [ehTvNeg] at h10; omega
            simp only [hr, hnot, ↓reduceDIte, Function.update_of_ne h10]
      rwa [hfn] at h1
    · intro h t ht f hf
      have h1 := h (Fin.cons t f) fun i ↦ by
        cases i using Fin.cases with
        | zero => simpa using ht
        | succ j =>
          have hj := hf j
          rwa [show s + 1 + j.1 + 1 = s + (j.1 + 1) + 1 by omega] at hj
      have hfn :
          (fun v ↦ if h : 10 + 2 * k + 1 + s ≤ v ∧ v < 10 + 2 * k + 1 + s + (m + 1) then
              Fin.cons (α := fun _ ↦ Trace) t f ⟨v - (10 + 2 * k + 1 + s), by omega⟩ else ρ v) =
          (fun v ↦ if h : 10 + 2 * k + 1 + (s + 1) ≤ v ∧ v < 10 + 2 * k + 1 + (s + 1) + m then
              f ⟨v - (10 + 2 * k + 1 + (s + 1)), by omega⟩
            else Function.update ρ (ehTvNeg k s) t v) := by
        funext v
        by_cases h10 : v = ehTvNeg k s
        · subst h10
          have hlo : ¬(10 + 2 * k + 1 + (s + 1) ≤ ehTvNeg k s ∧
              ehTvNeg k s < 10 + 2 * k + 1 + (s + 1) + m) := by simp only [ehTvNeg]; omega
          have hin : 10 + 2 * k + 1 + s ≤ ehTvNeg k s ∧
              ehTvNeg k s < 10 + 2 * k + 1 + s + (m + 1) := by simp only [ehTvNeg]; omega
          simp only [hlo, hin, and_self, ↓reduceDIte, Function.update_self]
          have h0 : (⟨ehTvNeg k s - (10 + 2 * k + 1 + s), by omega⟩ : Fin (m + 1)) = 0 :=
            Fin.ext (by simp [ehTvNeg])
          rw [h0]; rfl
        · by_cases hr : 10 + 2 * k + 1 + (s + 1) ≤ v ∧ v < 10 + 2 * k + 1 + (s + 1) + m
          · have hin : 10 + 2 * k + 1 + s ≤ v ∧ v < 10 + 2 * k + 1 + s + (m + 1) := by omega
            simp only [hr, hin, and_self, ↓reduceDIte]
            have hfin : (⟨v - (10 + 2 * k + 1 + s), by omega⟩ : Fin (m + 1)) =
                Fin.succ ⟨v - (10 + 2 * k + 1 + (s + 1)), by omega⟩ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            rw [hfin]; rfl
          · have hnot : ¬(10 + 2 * k + 1 + s ≤ v ∧ v < 10 + 2 * k + 1 + s + (m + 1)) := by
              simp only [ehTvNeg] at h10; omega
            simp only [hr, hnot, ↓reduceDIte, Function.update_of_ne h10]
      rwa [hfn] at h1

/-- Trace environment built by instantiating all bound variables of `ehBody k`. -/
@[expose]
def ehEnv (k : ℕ) (tInit tGate tE1 tE2 tIdx : Trace) (tBlk : Fin k → Trace)
    (tInit' tE0 tVar tTag : Trace) (tPos : Fin (k + 1) → Trace) (tOM : Trace)
    (tNeg : Fin (k + 1) → Trace) (tEv : Trace) (ρ : ℕ → Trace) : ℕ → Trace :=
  fun v ↦
    if v = ehTvInit then tInit
    else if v = ehTvGate then tGate
    else if v = ehTvE1 then tE1
    else if v = ehTvE2 then tE2
    else if v = ehTvIdx then tIdx
    else if v = ehTvInit' then tInit'
    else if v = ehTvE0 then tE0
    else if v = ehTvVar then tVar
    else if v = ehTvTag then tTag
    else if v = ehTvOM then tOM
    else if h : 10 ≤ v ∧ v < 10 + k then tBlk ⟨v - 10, by omega⟩
    else if h : 10 + k ≤ v ∧ v < 10 + 2 * k + 1 then tPos ⟨v - (10 + k), by omega⟩
    else if h : 10 + 2 * k + 1 ≤ v ∧ v < 10 + 3 * k + 2 then
      tNeg ⟨v - (10 + 2 * k + 1), by omega⟩
    else if v = ehTvEv k then tEv
    else ρ v

theorem ehEnv_eval (k : ℕ) (tInit tGate tE1 tE2 tIdx : Trace) (tBlk : Fin k → Trace)
    (tInit' tE0 tVar tTag : Trace) (tPos : Fin (k + 1) → Trace) (tOM : Trace)
    (tNeg : Fin (k + 1) → Trace) (tEv : Trace) (ρ : ℕ → Trace) :
    let e := ehEnv k tInit tGate tE1 tE2 tIdx tBlk tInit' tE0 tVar tTag tPos tOM tNeg tEv ρ
    e ehTvInit = tInit ∧ e ehTvGate = tGate ∧ e ehTvE1 = tE1 ∧ e ehTvE2 = tE2 ∧
    e ehTvIdx = tIdx ∧ e ehTvInit' = tInit' ∧ e ehTvE0 = tE0 ∧ e ehTvVar = tVar ∧
    e ehTvTag = tTag ∧ e ehTvOM = tOM ∧ e (ehTvEv k) = tEv ∧
    (∀ b : Fin k, e (ehTvBlk b.1) = tBlk b) ∧
    (∀ b : Fin (k + 1), e (ehTvPos k b.1) = tPos b) ∧
    (∀ b : Fin (k + 1), e (ehTvNeg k b.1) = tNeg b) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [ehEnv, ehTvEv, ehTvInit, ehTvGate, ehTvE1, ehTvE2, ehTvIdx, ehTvInit', ehTvE0,
      ehTvVar, ehTvTag, ehTvOM,
      show 10 + 3 * k + 2 ≠ 0 by omega, show 10 + 3 * k + 2 ≠ 1 by omega,
      show 10 + 3 * k + 2 ≠ 2 by omega, show 10 + 3 * k + 2 ≠ 3 by omega,
      show 10 + 3 * k + 2 ≠ 4 by omega, show 10 + 3 * k + 2 ≠ 5 by omega,
      show 10 + 3 * k + 2 ≠ 6 by omega, show 10 + 3 * k + 2 ≠ 7 by omega,
      show 10 + 3 * k + 2 ≠ 8 by omega, show 10 + 3 * k + 2 ≠ 9 by omega,
      show ¬(10 ≤ 10 + 3 * k + 2 ∧ 10 + 3 * k + 2 < 10 + k) by omega,
      show ¬(10 + k ≤ 10 + 3 * k + 2 ∧ 10 + 3 * k + 2 < 10 + 2 * k + 1) by omega,
      show ¬(10 + 2 * k + 1 ≤ 10 + 3 * k + 2 ∧ 10 + 3 * k + 2 < 10 + 3 * k + 2) by omega,
      ↓reduceIte, ↓reduceDIte]
  · intro b
    simp only [ehEnv, ehTvBlk, ehTvInit, ehTvGate, ehTvE1, ehTvE2, ehTvIdx, ehTvInit', ehTvE0,
      ehTvVar, ehTvTag, ehTvOM,
      show 10 + b.1 ≠ 0 by omega, show 10 + b.1 ≠ 1 by omega, show 10 + b.1 ≠ 2 by omega,
      show 10 + b.1 ≠ 3 by omega, show 10 + b.1 ≠ 4 by omega, show 10 + b.1 ≠ 5 by omega,
      show 10 + b.1 ≠ 6 by omega, show 10 + b.1 ≠ 7 by omega, show 10 + b.1 ≠ 8 by omega,
      show 10 + b.1 ≠ 9 by omega,
      show 10 ≤ 10 + b.1 ∧ 10 + b.1 < 10 + k by omega, and_self, ↓reduceIte, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  · intro b
    simp only [ehEnv, ehTvPos, ehTvInit, ehTvGate, ehTvE1, ehTvE2, ehTvIdx, ehTvInit', ehTvE0,
      ehTvVar, ehTvTag, ehTvOM,
      show 10 + k + b.1 ≠ 0 by omega, show 10 + k + b.1 ≠ 1 by omega,
      show 10 + k + b.1 ≠ 2 by omega, show 10 + k + b.1 ≠ 3 by omega,
      show 10 + k + b.1 ≠ 4 by omega, show 10 + k + b.1 ≠ 5 by omega,
      show 10 + k + b.1 ≠ 6 by omega, show 10 + k + b.1 ≠ 7 by omega,
      show 10 + k + b.1 ≠ 8 by omega, show 10 + k + b.1 ≠ 9 by omega,
      show ¬(10 ≤ 10 + k + b.1 ∧ 10 + k + b.1 < 10 + k) by omega,
      show 10 + k ≤ 10 + k + b.1 ∧ 10 + k + b.1 < 10 + 2 * k + 1 by omega,
      and_self, ↓reduceIte, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  · intro b
    simp only [ehEnv, ehTvNeg, ehTvInit, ehTvGate, ehTvE1, ehTvE2, ehTvIdx, ehTvInit', ehTvE0,
      ehTvVar, ehTvTag, ehTvOM,
      show 10 + 2 * k + 1 + b.1 ≠ 0 by omega, show 10 + 2 * k + 1 + b.1 ≠ 1 by omega,
      show 10 + 2 * k + 1 + b.1 ≠ 2 by omega, show 10 + 2 * k + 1 + b.1 ≠ 3 by omega,
      show 10 + 2 * k + 1 + b.1 ≠ 4 by omega, show 10 + 2 * k + 1 + b.1 ≠ 5 by omega,
      show 10 + 2 * k + 1 + b.1 ≠ 6 by omega, show 10 + 2 * k + 1 + b.1 ≠ 7 by omega,
      show 10 + 2 * k + 1 + b.1 ≠ 8 by omega, show 10 + 2 * k + 1 + b.1 ≠ 9 by omega,
      show ¬(10 ≤ 10 + 2 * k + 1 + b.1 ∧ 10 + 2 * k + 1 + b.1 < 10 + k) by omega,
      show ¬(10 + k ≤ 10 + 2 * k + 1 + b.1 ∧ 10 + 2 * k + 1 + b.1 < 10 + 2 * k + 1) by omega,
      show 10 + 2 * k + 1 ≤ 10 + 2 * k + 1 + b.1 ∧
        10 + 2 * k + 1 + b.1 < 10 + 3 * k + 2 by omega,
      and_self, ↓reduceIte, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)

/-- Direct 4-block unpacking of `Formula.satisfies T ρ Δ (ehBody k)` using `ehEnv`. -/
theorem satisfies_ehBody_iff (T : Set Trace) (ρ : ℕ → Trace) {Δ : ℕ → Set Trace}
    (hG : Δ globalSetVar = T) (k : ℕ) :
    Formula.satisfies T ρ Δ (ehBody k) ↔
      ∀ (tInit tGate tE1 tE2 tIdx : Trace) (tBlk : Fin k → Trace),
        tInit ∈ T → tGate ∈ T → tE1 ∈ Δ (k + 1) → tE2 ∈ Δ (k + 1) →
        tIdx ∈ T → (∀ b : Fin k, tBlk b ∈ T) →
      ∃ (tInit' tE0 tVar tTag : Trace) (tPos : Fin (k + 1) → Trace),
        tInit' ∈ Δ (k + 1) ∧ tE0 ∈ Δ (k + 1) ∧ tVar ∈ T ∧ tTag ∈ T ∧
        (∀ b : Fin (k + 1), tPos b ∈ Δ (b.1 + 1)) ∧
      ∀ (tOM : Trace) (tNeg : Fin (k + 1) → Trace),
        tOM ∈ T → (∀ b : Fin (k + 1), tNeg b ∈ Δ (b.1 + 1)) →
      ∃ (tEv : Trace), tEv ∈ Δ (k + 1) ∧
        QFFormula.satisfies
          (ehEnv k tInit tGate tE1 tE2 tIdx tBlk tInit' tE0 tVar tTag tPos tOM tNeg tEv ρ)
          (ehMatrix k) := by
  simp only [ehBody, Formula.satisfies_forallTrace, Formula.satisfies_existsTrace,
    Formula.satisfies_qf, hG, satisfies_ehWrapForallBlk, satisfies_ehWrapExistsPos,
    satisfies_ehWrapForallNeg, Nat.zero_add, Nat.add_zero]
  have hEnvMatch : ∀ (tInit tGate tE1 tE2 tIdx : Trace) (tBlk : Fin k → Trace)
      (tInit' tE0 tVar tTag : Trace) (tPos : Fin (k + 1) → Trace) (tOM : Trace)
      (tNeg : Fin (k + 1) → Trace) (tEv : Trace),
      Function.update
        (fun v ↦ if h : 10 + 2 * k + 1 ≤ v ∧ v < 10 + 2 * k + 1 + (k + 1) then
            tNeg ⟨v - (10 + 2 * k + 1), by omega⟩
          else Function.update
            (fun v ↦ if h : 10 + k ≤ v ∧ v < 10 + k + (k + 1) then
                tPos ⟨v - (10 + k), by omega⟩
              else Function.update
                (Function.update
                  (Function.update
                    (Function.update
                      (fun v ↦ if h : 10 ≤ v ∧ v < k + 10 then tBlk ⟨v - 10, by omega⟩
                        else Function.update
                          (Function.update
                            (Function.update
                              (Function.update
                                (Function.update ρ ehTvInit tInit)
                                ehTvGate tGate)
                              ehTvE1 tE1)
                            ehTvE2 tE2)
                          ehTvIdx tIdx v)
                      ehTvInit' tInit')
                    ehTvE0 tE0)
                  ehTvVar tVar)
                ehTvTag tTag v)
            ehTvOM tOM v)
        (ehTvEv k) tEv =
      ehEnv k tInit tGate tE1 tE2 tIdx tBlk tInit' tE0 tVar tTag tPos tOM tNeg tEv ρ := by
    intro tInit tGate tE1 tE2 tIdx tBlk tInit' tE0 tVar tTag tPos tOM tNeg tEv
    funext v
    by_cases hv10 : v < 10
    · have h1 : ¬(10 + 2 * k + 1 ≤ v ∧ v < 10 + 2 * k + 1 + (k + 1)) := by omega
      have h2 : ¬(10 + k ≤ v) := by omega
      have hEv : v ≠ ehTvEv k := by simp only [ehTvEv]; omega
      rw [Function.update_of_ne hEv]
      simp only [h1, ↓reduceDIte]
      interval_cases v <;>
        simp [ehEnv, ehTvInit, ehTvGate, ehTvE1, ehTvE2, ehTvIdx, ehTvInit', ehTvE0, ehTvVar,
          ehTvTag, ehTvOM, h2]
    · by_cases hvBlk : v < 10 + k
      · have hEv : v ≠ ehTvEv k := by simp only [ehTvEv]; omega
        have h1 : ¬(10 + 2 * k + 1 ≤ v ∧ v < 10 + 2 * k + 1 + (k + 1)) := by omega
        have h2 : ¬(10 + k ≤ v ∧ v < 10 + k + (k + 1)) := by omega
        have h3 : 10 ≤ v ∧ v < k + 10 := by omega
        have h3' : 10 ≤ v ∧ v < 10 + k := by omega
        rw [Function.update_of_ne hEv]
        simp only [h1, ↓reduceDIte]
        rw [Function.update_of_ne (by simp [ehTvOM]; omega)]
        simp only [h2, ↓reduceDIte]
        rw [Function.update_of_ne (by simp [ehTvTag]; omega),
          Function.update_of_ne (by simp [ehTvVar]; omega),
          Function.update_of_ne (by simp [ehTvE0]; omega),
          Function.update_of_ne (by simp [ehTvInit']; omega)]
        simp only [h3, h3', and_self, ↓reduceDIte, ehEnv, ehTvInit, ehTvGate, ehTvE1, ehTvE2,
          ehTvIdx, ehTvInit', ehTvE0, ehTvVar, ehTvTag, ehTvOM, show v ≠ 0 by omega,
          show v ≠ 1 by omega, show v ≠ 2 by omega, show v ≠ 3 by omega, show v ≠ 4 by omega,
          show v ≠ 5 by omega, show v ≠ 6 by omega, show v ≠ 7 by omega, show v ≠ 8 by omega,
          show v ≠ 9 by omega, ↓reduceIte]
      · by_cases hvPos : v < 10 + 2 * k + 1
        · have hEv : v ≠ ehTvEv k := by simp only [ehTvEv]; omega
          have h1 : ¬(10 + 2 * k + 1 ≤ v ∧ v < 10 + 2 * k + 1 + (k + 1)) := by omega
          have h2 : 10 + k ≤ v ∧ v < 10 + k + (k + 1) := by omega
          have h2' : 10 + k ≤ v ∧ v < 10 + 2 * k + 1 := by omega
          have h3' : ¬(10 ≤ v ∧ v < 10 + k) := by omega
          rw [Function.update_of_ne hEv]
          simp only [h1, ↓reduceDIte]
          rw [Function.update_of_ne (by simp [ehTvOM]; omega)]
          simp only [h2, h2', h3', and_self, ↓reduceDIte, ehEnv, ehTvInit, ehTvGate, ehTvE1,
            ehTvE2, ehTvIdx, ehTvInit', ehTvE0, ehTvVar, ehTvTag, ehTvOM, show v ≠ 0 by omega,
            show v ≠ 1 by omega, show v ≠ 2 by omega, show v ≠ 3 by omega, show v ≠ 4 by omega,
            show v ≠ 5 by omega, show v ≠ 6 by omega, show v ≠ 7 by omega, show v ≠ 8 by omega,
            show v ≠ 9 by omega, ↓reduceIte]
        · by_cases hvNeg : v < 10 + 3 * k + 2
          · rw [Function.update_of_ne (show v ≠ ehTvEv k by simp [ehTvEv]; omega)]
            have h1 : 10 + 2 * k + 1 ≤ v ∧ v < 10 + 2 * k + 1 + (k + 1) := by omega
            have h1' : 10 + 2 * k + 1 ≤ v ∧ v < 10 + 3 * k + 2 := by omega
            have h2' : ¬(10 + k ≤ v ∧ v < 10 + 2 * k + 1) := by omega
            have h3' : ¬(10 ≤ v ∧ v < 10 + k) := by omega
            simp only [h1, h1', h2', h3', and_self, ↓reduceDIte,
              ehEnv, ehTvInit, ehTvGate, ehTvE1, ehTvE2, ehTvIdx, ehTvInit', ehTvE0, ehTvVar,
              ehTvTag, ehTvOM, show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega,
              show v ≠ 3 by omega, show v ≠ 4 by omega, show v ≠ 5 by omega, show v ≠ 6 by omega,
              show v ≠ 7 by omega, show v ≠ 8 by omega, show v ≠ 9 by omega, ↓reduceIte]
          · by_cases hvEv : v = ehTvEv k
            · subst hvEv
              rw [Function.update_self]
              simp only [ehEnv, ehTvEv, ehTvInit, ehTvGate, ehTvE1, ehTvE2, ehTvIdx, ehTvInit',
                ehTvE0, ehTvVar, ehTvTag, ehTvOM,
                show 10 + 3 * k + 2 ≠ 0 by omega, show 10 + 3 * k + 2 ≠ 1 by omega,
                show 10 + 3 * k + 2 ≠ 2 by omega, show 10 + 3 * k + 2 ≠ 3 by omega,
                show 10 + 3 * k + 2 ≠ 4 by omega, show 10 + 3 * k + 2 ≠ 5 by omega,
                show 10 + 3 * k + 2 ≠ 6 by omega, show 10 + 3 * k + 2 ≠ 7 by omega,
                show 10 + 3 * k + 2 ≠ 8 by omega, show 10 + 3 * k + 2 ≠ 9 by omega,
                show ¬(10 ≤ 10 + 3 * k + 2 ∧ 10 + 3 * k + 2 < 10 + k) by omega,
                show ¬(10 + k ≤ 10 + 3 * k + 2 ∧ 10 + 3 * k + 2 < 10 + 2 * k + 1) by omega,
                show ¬(10 + 2 * k + 1 ≤ 10 + 3 * k + 2 ∧
                  10 + 3 * k + 2 < 10 + 3 * k + 2) by omega,
                ↓reduceIte, ↓reduceDIte]
            · have h1 : ¬(10 + 2 * k + 1 ≤ v ∧ v < 10 + 2 * k + 1 + (k + 1)) := by omega
              have h2 : ¬(10 + k ≤ v ∧ v < 10 + k + (k + 1)) := by omega
              have h3 : ¬(10 ≤ v ∧ v < k + 10) := by omega
              have h1' : ¬(10 + 2 * k + 1 ≤ v ∧ v < 10 + 3 * k + 2) := by omega
              have h2' : ¬(10 + k ≤ v ∧ v < 10 + 2 * k + 1) := by omega
              have h3' : ¬(10 ≤ v ∧ v < 10 + k) := by omega
              rw [Function.update_of_ne hvEv]
              simp only [h1, ↓reduceDIte]
              rw [Function.update_of_ne (by simp [ehTvOM]; omega)]
              simp only [h2, ↓reduceDIte]
              rw [Function.update_of_ne (by simp [ehTvTag]; omega),
                Function.update_of_ne (by simp [ehTvVar]; omega),
                Function.update_of_ne (by simp [ehTvE0]; omega),
                Function.update_of_ne (by simp [ehTvInit']; omega)]
              simp only [h3, ↓reduceDIte]
              rw [Function.update_of_ne (by simp [ehTvIdx]; omega),
                Function.update_of_ne (by simp [ehTvE2]; omega),
                Function.update_of_ne (by simp [ehTvE1]; omega),
                Function.update_of_ne (by simp [ehTvGate]; omega),
                Function.update_of_ne (by simp [ehTvInit]; omega)]
              simp only [ehEnv, ehTvInit, ehTvGate, ehTvE1, ehTvE2, ehTvIdx, ehTvInit', ehTvE0,
                ehTvVar, ehTvTag, ehTvOM, h1', h2', h3', hvEv, show v ≠ 0 by omega,
                show v ≠ 1 by omega, show v ≠ 2 by omega, show v ≠ 3 by omega, show v ≠ 4 by omega,
                show v ≠ 5 by omega, show v ≠ 6 by omega, show v ≠ 7 by omega, show v ≠ 8 by omega,
                show v ≠ 9 by omega, ↓reduceIte, ↓reduceDIte]
  refine forall_congr' fun tInit ↦ ?_
  constructor
  · intro h tGate tE1 tE2 tIdx tBlk hInit hGate hE1 hE2 hIdx hBlk
    obtain ⟨tInit', hI', tE0, hE0, tVar, hVar, tTag, hTag, tPos, hPos, hrest⟩ :=
      h hInit tGate hGate tE1 hE1 tE2 hE2 tIdx hIdx tBlk hBlk
    refine ⟨tInit', tE0, tVar, tTag, tPos, hI', hE0, hVar, hTag, hPos, fun tOM tNeg hOM hNeg ↦ ?_⟩
    obtain ⟨tEv, htEv, hmat⟩ := hrest tOM hOM tNeg hNeg
    refine ⟨tEv, htEv, ?_⟩
    rwa [hEnvMatch] at hmat
  · intro h hInit tGate hGate tE1 hE1 tE2 hE2 tIdx hIdx tBlk hBlk
    obtain ⟨tInit', tE0, tVar, tTag, tPos, hI', hE0, hVar, hTag, hPos, hrest⟩ :=
      h tGate tE1 tE2 tIdx tBlk hInit hGate hE1 hE2 hIdx hBlk
    refine ⟨tInit', hI', tE0, hE0, tVar, hVar, tTag, hTag, tPos, hPos, fun tOM hOM tNeg hNeg ↦ ?_⟩
    obtain ⟨tEv, htEv, hmat⟩ := hrest tOM tNeg hOM hNeg
    refine ⟨tEv, htEv, ?_⟩
    rwa [hEnvMatch]

theorem sdMatchesBlock_iff {r b v : ℕ} {s : Bool} {spec : List (Bool × Bool)}
    {ρ : ℕ → Trace} {vVar blkVar : ℕ}
    (hv : ρ vVar = sdVarTrace r v s) (hb : ρ blkVar = sdBlockTrace r b spec) :
    QFFormula.satisfies ρ (ehMatchesBlock vVar blkVar) ↔ matchesSpec r spec v = true := by
  simp only [ehMatchesBlock, QFFormula.satisfies_globally, QFFormula.satisfies_imp,
    QFFormula.satisfies_iff, QFFormula.satisfies_atom, shiftEnv_apply, shiftTrace_apply,
    Nat.zero_add, hv, hb, sdBlockTrace_mem_aps, sdVarTrace_mem_bit, matchesSpec_eq_true_iff]
  constructor
  · intro h m hm hmask
    have := h (m + 2) ⟨by omega, by omega, by simpa using hmask⟩
    rw [Bool.eq_iff_iff]
    simpa [hm] using this
  · intro h n ⟨hn2, hnr, hmask⟩
    have hm : n - 2 < r := by omega
    have := h (n - 2) hm hmask
    simp only [hn2, hnr, true_and, this]

theorem sdVarTrace_inj_on_bit {r v₁ v₂ : ℕ} {s₁ s₂ : Bool}
    (hv₁ : v₁ < 2 ^ r) (hv₂ : v₂ < 2 ^ r)
    (h : ∀ n, sdApBit ∈ sdVarTrace r v₁ s₁ n ↔ sdApBit ∈ sdVarTrace r v₂ s₂ n) :
    v₁ = v₂ :=
  nat_eq_of_testBit_lt hv₁ hv₂ fun m hm ↦ Bool.eq_iff_iff.mpr <| by
    have := h (m + 2)
    rw [sdVarTrace_mem_bit, sdVarTrace_mem_bit] at this
    simpa [hm] using this

end Papers.arxiv_2601_12361
