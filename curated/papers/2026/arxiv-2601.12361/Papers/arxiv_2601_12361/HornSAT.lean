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

public import CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct
public import CslibFrontier.Computability.Circuit.Boolean.Tableau.Space
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2601_12361.LogSpaceWriter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Horn-Satisfiability and Its Log-Space `P`-Completeness

This module formalizes the Horn-satisfiability problem (Definition in Section 3.1,
`main.tex:437-441`) and proves that it is `P`-complete under logarithmic-space reductions by
reducing directly from the uniform Turing machine tableau circuit (`Cslib.Circuits.Boolean.Tableau`)
using a dual-rail Horn encoding (padded to 3 clauses per gate for regular indexing) and
`IndexedWriterSpec`.

## Main definitions

* `HornLit`, `HornClause3`, `HornFormula3`, `HornSAT3`: 3-literal Horn formulas `(¬l₁ ∨ ¬l₂ ∨ l₃)`
  with `l₁, l₂, l₃ ∈ {x₀, ..., x_{k-1}, ⊤, ⊥}`.
* `encHornLit`, `encHornClause3`, `encHornFormula3`: canonical binary encodings (with `numVars` in
  unary and variable indices in binary).
* `gateHornClauses`, `inputHornClause`, `outputHornClause`, `tableauToHorn`: dual-rail reduction
  from Turing-machine tableau circuits to `HornSAT3`.

## Main results

* `hornSAT3_mem_P`: `HornSAT3 ∈ P`.
* `tableauToHorn_mem_iff`: exact soundness and completeness of `tableauToHorn`.
* `hornSAT3_logSpaceHard`, `hornSAT3_logSpaceComplete`: `HornSAT3` is `P`-complete under
  logarithmic-space reductions.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Turing MultiTapeTM

/-! ### Horn-Satisfiability (`main.tex:437-441`) -/

/-- A Horn literal `l ∈ {x₀, ..., x_{k-1}, ⊤, ⊥}` (Section 3.1). -/
inductive HornLit where
  /-- Propositional variable `x_i`. -/
  | var (idx : ℕ)
  /-- Logical constant `⊤`. -/
  | top
  /-- Logical constant `⊥`. -/
  | bot
  deriving DecidableEq, Repr, Inhabited

namespace HornLit

/-- Evaluate a Horn literal under a Boolean assignment `α : ℕ → Bool`. -/
@[expose]
def eval (α : ℕ → Bool) : HornLit → Bool
  | .var i => α i
  | .top => true
  | .bot => false

/-- Evaluating a variable Horn literal looks up the assignment. -/
theorem eval_var (α : ℕ → Bool) (i : ℕ) : (HornLit.var i).eval α = α i := rfl

/-- Evaluating `⊤` yields `true`. -/
theorem eval_top (α : ℕ → Bool) : HornLit.top.eval α = true := rfl

/-- Evaluating `⊥` yields `false`. -/
theorem eval_bot (α : ℕ → Bool) : HornLit.bot.eval α = false := rfl

/-- Check whether a Horn literal refers only to variables `< numVars`. -/
@[expose]
def InRange (numVars : ℕ) : HornLit → Prop
  | .var i => i < numVars
  | .top => True
  | .bot => True

/-- Range condition for a variable Horn literal. -/
theorem inRange_var (numVars i : ℕ) : (HornLit.var i).InRange numVars ↔ i < numVars := Iff.rfl

/-- `⊤` is always in range. -/
theorem inRange_top (numVars : ℕ) : HornLit.top.InRange numVars := trivial

/-- `⊥` is always in range. -/
theorem inRange_bot (numVars : ℕ) : HornLit.bot.InRange numVars := trivial

/-- Pair code `(tag, idx)` used to encode `HornLit`. -/
@[expose]
def toCode : HornLit → ℕ × ℕ
  | .var i => (0, i)
  | .top => (1, 0)
  | .bot => (2, 0)

theorem toCode_injective : Function.Injective toCode := by
  intro a b h
  cases a <;> cases b <;>
    simp only [toCode, Prod.mk.injEq] at h
  · exact congrArg HornLit.var h.2
  · cases h.1
  · cases h.1
  · cases h.1
  · rfl
  · cases h.1
  · cases h.1
  · cases h.1
  · rfl

end HornLit

/-- A 3-literal Horn clause `(¬l₁ ∨ ¬l₂ ∨ l₃)` (Section 3.1). -/
@[ext]
structure HornClause3 where
  /-- First negated literal `l₁`. -/
  neg1 : HornLit
  /-- Second negated literal `l₂`. -/
  neg2 : HornLit
  /-- Positive head literal `l₃`. -/
  pos : HornLit
  deriving DecidableEq, Repr, Inhabited

namespace HornClause3

/-- Satisfaction of a 3-literal Horn clause `(¬l₁ ∨ ¬l₂ ∨ l₃)` under assignment `α`. -/
@[expose]
def eval (α : ℕ → Bool) (c : HornClause3) : Bool :=
  !(c.neg1.eval α) || !(c.neg2.eval α) || c.pos.eval α

/-- Explicit formula for `HornClause3.eval`. -/
theorem eval_eq (α : ℕ → Bool) (c : HornClause3) :
    c.eval α = (!(c.neg1.eval α) || !(c.neg2.eval α) || c.pos.eval α) := rfl

/-- All literals in the clause lie within `{x₀, ..., x_{numVars-1}, ⊤, ⊥}`. -/
@[expose]
def InRange (numVars : ℕ) (c : HornClause3) : Prop :=
  c.neg1.InRange numVars ∧ c.neg2.InRange numVars ∧ c.pos.InRange numVars

end HornClause3

/-- A Horn formula `h = c₁ ∧ ... ∧ c_n` over `numVars` variables (Section 3.1). -/
@[ext]
structure HornFormula3 where
  /-- Number of variables `k`. -/
  numVars : ℕ
  /-- Conjunction of Horn clauses `c₁, ..., c_n`. -/
  clauses : List HornClause3
  deriving DecidableEq, Repr, Inhabited

namespace HornFormula3

/-- Well-formedness: every variable index occurring in `clauses` is `< numVars`. -/
@[expose]
def WellFormed (h : HornFormula3) : Prop :=
  ∀ c ∈ h.clauses, c.InRange h.numVars

/-- Satisfaction of a Horn formula `h` under assignment `α : ℕ → Bool`. -/
@[expose]
def SatisfiedBy (h : HornFormula3) (α : ℕ → Bool) : Prop :=
  ∀ c ∈ h.clauses, c.eval α = true

end HornFormula3

/-- The Horn-satisfiability decision problem (`main.tex:437-441`). -/
@[expose]
def HornSAT3 : Set HornFormula3 :=
  { h | h.WellFormed ∧ ∃ α : ℕ → Bool, h.SatisfiedBy α }

/-- Membership characterization for `HornSAT3`. -/
theorem mem_HornSAT3_iff (h : HornFormula3) :
    h ∈ HornSAT3 ↔ h.WellFormed ∧ ∃ α : ℕ → Bool, h.SatisfiedBy α := Iff.rfl

/-- Binary encoding of a `HornLit`. -/
@[expose]
def encHornLit : HornLit ↪ List Bool :=
  ⟨fun l ↦ encPair encNat encNat l.toCode, fun _ _ h ↦
    HornLit.toCode_injective ((encPair encNat encNat).injective h)⟩

/-- Binary encoding of a `HornClause3`. -/
@[expose]
def encHornClause3 : HornClause3 ↪ List Bool :=
  ⟨fun c ↦ encPair encHornLit (encPair encHornLit encHornLit) (c.neg1, (c.neg2, c.pos)), by
    intro c₁ c₂ h
    have h' := (encPair encHornLit (encPair encHornLit encHornLit)).injective h
    rcases c₁ with ⟨a₁, b₁, p₁⟩
    rcases c₂ with ⟨a₂, b₂, p₂⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl⟩
    rfl⟩

/-- Binary encoding of a `HornFormula3`: `numVars` in unary (matching `L = {x_1, ..., x_k}` in the
input) and `clauses` as a framed list of binary-indexed Horn clauses. -/
@[expose]
def encHornFormula3 : HornFormula3 ↪ List Bool :=
  ⟨fun h ↦ encPair encUnary (encList encHornClause3) (h.numVars, h.clauses), by
    intro h₁ h₂ heq
    have h' := (encPair encUnary (encList encHornClause3)).injective heq
    rcases h₁ with ⟨k₁, cs₁⟩
    rcases h₂ with ⟨k₂, cs₂⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl⟩
    rfl⟩

/-! ### `HornSAT3 ∈ P` via Unit Propagation -/

private def hornLitEvalMask (mask : List Bool) : HornLit → Bool
  | .var i => mask.getD i false
  | .top => true
  | .bot => false

private def hornStepMask (h : HornFormula3) (mask : List Bool) : List Bool :=
  (List.range h.numVars).map fun v ↦
    mask.getD v false ||
    h.clauses.any fun c ↦
      hornLitEvalMask mask c.neg1 &&
      hornLitEvalMask mask c.neg2 &&
      decide (c.pos = .var v)

private def hornMinMask (h : HornFormula3) : List Bool :=
  (hornStepMask h)^[h.numVars] (List.replicate h.numVars false)

private def hornWellFormedBool (h : HornFormula3) : Bool :=
  let litOk (l : HornLit) : Bool :=
    match l with
    | .var i => decide (i < h.numVars)
    | .top => true
    | .bot => true
  h.clauses.all fun c ↦ litOk c.neg1 && litOk c.neg2 && litOk c.pos

private def decideHornSAT3 (h : HornFormula3) : Bool :=
  hornWellFormedBool h &&
  let mask := hornMinMask h
  h.clauses.all fun c ↦
    !(hornLitEvalMask mask c.neg1) || !(hornLitEvalMask mask c.neg2) || hornLitEvalMask mask c.pos

private theorem hornWellFormedBool_eq_true_iff (h : HornFormula3) :
    hornWellFormedBool h = true ↔ h.WellFormed := by
  simp only [hornWellFormedBool, List.all_eq_true, Bool.and_eq_true, HornFormula3.WellFormed,
    HornClause3.InRange]
  refine forall₂_congr fun c _ ↦ ?_
  have hlit : ∀ l : HornLit, (match l with
      | .var i => decide (i < h.numVars)
      | .top => true
      | .bot => true) = true ↔ l.InRange h.numVars := by
    intro l; cases l <;> simp [HornLit.InRange]
  simp [hlit, and_assoc]

private theorem hornMinMask_length (h : HornFormula3) :
    ∀ t, ((hornStepMask h)^[t] (List.replicate h.numVars false)).length = h.numVars := by
  intro t
  cases t with
  | zero => simp
  | succ t =>
    rw [Function.iterate_succ_apply']
    simp [hornStepMask]

private theorem hornMinMask_mono (h : HornFormula3) :
    ∀ t v, v < h.numVars →
      ((hornStepMask h)^[t] (List.replicate h.numVars false)).getD v false = true →
      ((hornStepMask h)^[t + 1] (List.replicate h.numVars false)).getD v false = true := by
  intro t v hv htrue
  rw [Function.iterate_succ_apply']
  simp only [hornStepMask, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hv, Option.map_some, Option.getD_some, Bool.or_eq_true]
  left
  exact htrue

private theorem hornMinMask_sound {h : HornFormula3} {α : ℕ → Bool}
    (hα : h.SatisfiedBy α) :
    ∀ t v, ((hornStepMask h)^[t] (List.replicate h.numVars false)).getD v false = true →
      α v = true := by
  intro t
  induction t with
  | zero =>
    intro v hv
    by_cases hlt : v < h.numVars
    · simp only [Function.iterate_zero, id_eq, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, hlt, ↓reduceIte, Option.getD_some] at hv
      cases hv
    · simp only [Function.iterate_zero, id_eq, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, hlt, ↓reduceIte, Option.getD_none] at hv
      cases hv
  | succ t ih =>
    intro v hv
    rw [Function.iterate_succ_apply'] at hv
    by_cases hlt : v < h.numVars
    · simp only [hornStepMask, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hlt, Option.map_some, Option.getD_some, Bool.or_eq_true,
        List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with hprev | ⟨c, hc, ⟨h1, h2⟩, hpos⟩
      · exact ih v hprev
      · have hlit : ∀ l : HornLit,
            hornLitEvalMask ((hornStepMask h)^[t] (List.replicate h.numVars false)) l = true →
            l.eval α = true := by
          intro l hl
          cases l with
          | var u => exact ih u hl
          | top => rfl
          | bot => cases hl
        have hc_sat := hα c hc
        rw [HornClause3.eval, hlit c.neg1 h1, hlit c.neg2 h2, hpos, HornLit.eval] at hc_sat
        simpa using hc_sat
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hornStepMask]; omega)] at hv
      cases hv

private theorem hornMinMask_closed (h : HornFormula3) :
    hornStepMask h (hornMinMask h) = hornMinMask h := by
  let f := hornStepMask h
  let m0 := List.replicate h.numVars false
  have hsub : ∀ t,
      ((List.range h.numVars).filter fun v ↦ (f^[t] m0).getD v false).toFinset ⊆
      ((List.range h.numVars).filter fun v ↦ (f^[t + 1] m0).getD v false).toFinset := by
    intro t v hv
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hv ⊢
    exact ⟨hv.1, hornMinMask_mono h t v hv.1 hv.2⟩
  have heq_of_set : ∀ t,
      ((List.range h.numVars).filter fun v ↦ (f^[t] m0).getD v false).toFinset =
      ((List.range h.numVars).filter fun v ↦ (f^[t + 1] m0).getD v false).toFinset →
      f (f^[t] m0) = f^[t] m0 := by
    intro t hset
    apply List.ext_getElem
    · rw [← Function.iterate_succ_apply' f t m0, hornMinMask_length, hornMinMask_length]
    · intro i hi1 hi2
      have hi : i < h.numVars := by rw [hornMinMask_length] at hi2; exact hi2
      have hm := Finset.ext_iff.mp hset i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, hi, true_and,
        Function.iterate_succ_apply'] at hm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at hm
      exact Bool.eq_iff_iff.mpr hm.symm
  by_contra hne
  have hstrict : ∀ t ≤ h.numVars,
      (((List.range h.numVars).filter fun v ↦ (f^[t] m0).getD v false).toFinset).card <
      (((List.range h.numVars).filter fun v ↦ (f^[t + 1] m0).getD v false).toFinset).card := by
    intro t ht
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub t, fun heq ↦ hne ?_⟩)
    have hfix := heq_of_set t heq
    have hconst : ∀ d, f^[t + d] m0 = f^[t] m0 := by
      intro d
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply' f (t + d) m0, ihd]
        exact hfix
    have hfin : f^[h.numVars] m0 = f^[t] m0 := by
      have := hconst (h.numVars - t)
      rwa [Nat.add_sub_cancel' ht] at this
    simpa [hornMinMask, f, m0, hfin] using hfix
  have hcard : ∀ t ≤ h.numVars + 1,
      t ≤ (((List.range h.numVars).filter fun v ↦ (f^[t] m0).getD v false).toFinset).card := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have := hstrict t (by omega)
      have := ih (by omega)
      omega
  have hbig := hcard (h.numVars + 1) le_rfl
  have hle : (((List.range h.numVars).filter
      fun v ↦ (f^[h.numVars + 1] m0).getD v false).toFinset).card ≤ h.numVars :=
    (List.toFinset_card_le _).trans ((List.length_filter_le _ _).trans (by simp))
  omega

private theorem decideHornSAT3_eq_true_iff (h : HornFormula3) :
    decideHornSAT3 h = true ↔ h ∈ HornSAT3 := by
  simp only [decideHornSAT3, HornSAT3, Set.mem_ofPred_eq, Bool.and_eq_true,
    hornWellFormedBool_eq_true_iff, List.all_eq_true]
  refine and_congr_right fun hWF ↦ ?_
  constructor
  · intro hsat
    refine ⟨fun v ↦ (hornMinMask h).getD v false, fun c hc ↦ ?_⟩
    have hlit : ∀ l : HornLit, l.eval (fun v ↦ (hornMinMask h).getD v false) =
        hornLitEvalMask (hornMinMask h) l := by
      intro l; cases l <;> rfl
    rw [HornClause3.eval, hlit c.neg1, hlit c.neg2, hlit c.pos]
    exact hsat c hc
  · rintro ⟨α, hα⟩ c hc
    by_contra hfalse
    have hfalse' : (!(hornLitEvalMask (hornMinMask h) c.neg1) ||
        !(hornLitEvalMask (hornMinMask h) c.neg2) ||
        hornLitEvalMask (hornMinMask h) c.pos) = false := Bool.eq_false_iff.mpr hfalse
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hfalse'
    rcases hfalse' with ⟨⟨h1, h2⟩, hpos⟩
    have hlit : ∀ l : HornLit, hornLitEvalMask (hornMinMask h) l = true → l.eval α = true := by
      intro l hl
      cases l with
      | var u => exact hornMinMask_sound hα h.numVars u hl
      | top => rfl
      | bot => cases hl
    have hc_sat := hα c hc
    rw [HornClause3.eval, hlit c.neg1 h1, hlit c.neg2 h2] at hc_sat
    simp only [Bool.not_true, Bool.false_or] at hc_sat
    cases hcp : c.pos with
    | bot => rw [hcp] at hc_sat; cases hc_sat
    | top => rw [hcp] at hpos; cases hpos
    | var v =>
      have hv_lt : v < h.numVars := by
        have hcr := (hWF c hc).2.2
        rw [hcp] at hcr
        exact hcr
      have hfix := hornMinMask_closed h
      have htrue : (hornStepMask h (hornMinMask h)).getD v false = true := by
        simp only [hornStepMask, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hv_lt, Option.map_some, Option.getD_some, Bool.or_eq_true,
          List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        right
        exact ⟨c, hc, ⟨h1, h2⟩, hcp⟩
      rw [hfix] at htrue
      rw [hcp, hornLitEvalMask] at hpos
      rw [htrue] at hpos
      cases hpos

private theorem computableInPolyTime_hornLitEvalMask :
    ComputableInPolyTime (fun p : List Bool × HornLit ↦ hornLitEvalMask p.1 p.2)
      (encPair encBits encHornLit) encBool := by
  have hM := ComputableInPolyTime.fst encBits encHornLit
  have hL := ComputableInPolyTime.snd encBits encHornLit
  have hCode : ComputableInPolyTime (fun p : List Bool × HornLit ↦ p.2.toCode)
      (encPair encBits encHornLit) (encPair encNat encNat) :=
    (ComputableInPolyTime.of_eq (encIn := encHornLit) (encOut := encPair encNat encNat)
      (f := HornLit.toCode) fun _ ↦ rfl).comp hL
  have hTag := (ComputableInPolyTime.fst encNat encNat).comp hCode
  have hIdx := (ComputableInPolyTime.snd encNat encNat).comp hCode
  have hLenU := ComputableInPolyTime.length_bits.comp hM
  have hLenB := ComputableInPolyTime.unary_to_binary.comp hLenU
  have hLt := ComputableInPolyTime.binary_lt' hIdx hLenB
  have hIdxU := ComputableInPolyTime.binary_min_unary' hLenU hIdx
  have hBit := ComputableInPolyTime.bool_and' hLt
    (ComputableInPolyTime.bitsGetDWithInput hM hIdxU false)
  have hc0 := ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 0)
  have hc1 := ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 1)
  exact (ComputableInPolyTime.ite hc0 hBit
    (ComputableInPolyTime.ite hc1 (ComputableInPolyTime.const true)
      (ComputableInPolyTime.const false))).of_enc_eq fun p ↦ by
    rcases p with ⟨m, l⟩
    cases l with
    | var i =>
      simp only [hornLitEvalMask, HornLit.toCode, Function.comp_apply, decide_eq_true_eq,
        ↓reduceIte]
      congr 1
      by_cases hi : i < m.length
      · simp [hi, min_eq_right (Nat.le_of_lt hi)]
      · simp only [hi, decide_false, Bool.false_and]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
        rfl
    | top => simp [hornLitEvalMask, HornLit.toCode]
    | bot => simp [hornLitEvalMask, HornLit.toCode]

private theorem computableInPolyTime_hornClause_projs :
    ComputableInPolyTime HornClause3.neg1 encHornClause3 encHornLit ∧
    ComputableInPolyTime HornClause3.neg2 encHornClause3 encHornLit ∧
    ComputableInPolyTime HornClause3.pos encHornClause3 encHornLit := by
  have hPair : ComputableInPolyTime (fun c : HornClause3 ↦ (c.neg1, (c.neg2, c.pos)))
      encHornClause3 (encPair encHornLit (encPair encHornLit encHornLit)) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  refine ⟨?_, ?_, ?_⟩
  · exact ((ComputableInPolyTime.fst encHornLit _).comp hPair).of_enc_eq fun _ ↦ rfl
  · exact (((ComputableInPolyTime.fst encHornLit encHornLit).comp
      (ComputableInPolyTime.snd encHornLit _)).comp hPair).of_enc_eq fun _ ↦ rfl
  · exact (((ComputableInPolyTime.snd encHornLit encHornLit).comp
      (ComputableInPolyTime.snd encHornLit _)).comp hPair).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_hornFormula_projs :
    ComputableInPolyTime HornFormula3.numVars encHornFormula3 encUnary ∧
    ComputableInPolyTime HornFormula3.clauses encHornFormula3 (encList encHornClause3) := by
  have hPair : ComputableInPolyTime (fun h : HornFormula3 ↦ (h.numVars, h.clauses))
      encHornFormula3 (encPair encUnary (encList encHornClause3)) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  exact ⟨((ComputableInPolyTime.fst encUnary _).comp hPair).of_enc_eq fun _ ↦ rfl,
    ((ComputableInPolyTime.snd encUnary _).comp hPair).of_enc_eq fun _ ↦ rfl⟩

/-- `HornSAT3` is decidable in polynomial time (`HornSAT3 ∈ P`). -/
theorem hornSAT3_mem_P : HornSAT3 ∈ P encHornFormula3 := by
  refine ⟨decideHornSAT3, ?_, fun h ↦ (decideHornSAT3_eq_true_iff h).symm⟩
  obtain ⟨hK, hCs⟩ := computableInPolyTime_hornFormula_projs
  obtain ⟨hN1, hN2, hPos⟩ := computableInPolyTime_hornClause_projs
  have hKB := ComputableInPolyTime.unary_to_binary.comp hK
  have hLitOk : ComputableInPolyTime
      (fun p : ℕ × HornLit ↦ match p.2 with
        | .var i => decide (i < p.1)
        | .top => true
        | .bot => true)
      (encPair encNat encHornLit) encBool := by
    have hN := ComputableInPolyTime.fst encNat encHornLit
    have hL := ComputableInPolyTime.snd encNat encHornLit
    have hCode : ComputableInPolyTime (fun p : ℕ × HornLit ↦ p.2.toCode)
        (encPair encNat encHornLit) (encPair encNat encNat) :=
      (ComputableInPolyTime.of_eq (encIn := encHornLit) (encOut := encPair encNat encNat)
        (f := HornLit.toCode) fun _ ↦ rfl).comp hL
    have hTag := (ComputableInPolyTime.fst encNat encNat).comp hCode
    have hIdx := (ComputableInPolyTime.snd encNat encNat).comp hCode
    exact (ComputableInPolyTime.ite
      (ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.binary_lt' hIdx hN)
      (ComputableInPolyTime.const true)).of_enc_eq fun p ↦ by
        rcases p with ⟨n, l⟩
        cases l <;> rfl
  have hWF : ComputableInPolyTime hornWellFormedBool encHornFormula3 encBool := by
    refine (ComputableInPolyTime.allWithInput hCs ?_).of_enc_eq fun _ ↦ rfl
    have hH := ComputableInPolyTime.fst encHornFormula3 encHornClause3
    have hC := ComputableInPolyTime.snd encHornFormula3 encHornClause3
    have hK' := hKB.comp hH
    exact (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (hLitOk.comp (hK'.prod (hN1.comp hC)))
        (hLitOk.comp (hK'.prod (hN2.comp hC))))
      (hLitOk.comp (hK'.prod (hPos.comp hC)))).of_enc_eq fun _ ↦ rfl
  have hStep : ComputableInPolyTime (fun p : HornFormula3 × List Bool ↦ hornStepMask p.1 p.2)
      (encPair encHornFormula3 encBits) encBits := by
    have hH := ComputableInPolyTime.fst encHornFormula3 encBits
    have hM := ComputableInPolyTime.snd encHornFormula3 encBits
    refine ComputableInPolyTime.mapToBitsWithInput
      (ComputableInPolyTime.range.comp (hK.comp hH)) ?_
    have hHM := ComputableInPolyTime.fst (encPair encHornFormula3 encBits) encUnary
    have hV := ComputableInPolyTime.snd (encPair encHornFormula3 encBits) encUnary
    have hPrev := ComputableInPolyTime.bitsGetDWithInput (hM.comp hHM) hV false
    have hAny : ComputableInPolyTime
        (fun q : (HornFormula3 × List Bool) × ℕ ↦
          q.1.1.clauses.any fun c ↦
            hornLitEvalMask q.1.2 c.neg1 &&
            hornLitEvalMask q.1.2 c.neg2 &&
            decide (c.pos = .var q.2))
        (encPair (encPair encHornFormula3 encBits) encUnary) encBool := by
      refine ComputableInPolyTime.anyWithInput (hCs.comp (hH.comp hHM)) ?_
      have hQ := ComputableInPolyTime.fst
        (encPair (encPair encHornFormula3 encBits) encUnary) encHornClause3
      have hC := ComputableInPolyTime.snd
        (encPair (encPair encHornFormula3 encBits) encUnary) encHornClause3
      have hM' := (hM.comp hHM).comp hQ
      have hVB := ComputableInPolyTime.unary_to_binary.comp (hV.comp hQ)
      have hPosCode : ComputableInPolyTime
          (fun x : ((HornFormula3 × List Bool) × ℕ) × HornClause3 ↦ x.2.pos.toCode)
          (encPair (encPair (encPair encHornFormula3 encBits) encUnary) encHornClause3)
          (encPair encNat encNat) :=
        ((ComputableInPolyTime.of_eq (encIn := encHornLit) (encOut := encPair encNat encNat)
          (f := HornLit.toCode) fun _ ↦ rfl).comp (hPos.comp hC)).of_enc_eq fun _ ↦ rfl
      have hPosEq : ComputableInPolyTime
          (fun x : ((HornFormula3 × List Bool) × ℕ) × HornClause3 ↦ decide (x.2.pos = .var x.1.2))
          (encPair (encPair (encPair encHornFormula3 encBits) encUnary) encHornClause3)
          encBool :=
        (ComputableInPolyTime.decide_eq' hPosCode
          ((ComputableInPolyTime.const 0).prod hVB)).of_enc_eq fun x ↦ by
            simp only [Function.comp_apply]
            congr 1
            cases x.2.pos <;> simp [HornLit.toCode]
      exact (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (computableInPolyTime_hornLitEvalMask.comp (hM'.prod (hN1.comp hC)))
          (computableInPolyTime_hornLitEvalMask.comp (hM'.prod (hN2.comp hC))))
        hPosEq).of_enc_eq fun _ ↦ rfl
    exact (ComputableInPolyTime.bool_or' hPrev hAny).of_enc_eq fun _ ↦ rfl
  have hMin : ComputableInPolyTime hornMinMask encHornFormula3 encBits := by
    refine ComputableInPolyTime.iterateWith
      (par := id) (count := HornFormula3.numVars)
      (init := fun h ↦ List.replicate h.numVars false) (step := hornStepMask)
      ComputableInPolyTime.id' hK ((ComputableInPolyTime.bitsReplicate false).comp hK) hStep
      (bound := HornFormula3.numVars) (ComputableInPolyTime.polyBounded hK) ?_
    intro h i _
    simp [encBits_apply, hornMinMask_length]
  have hCheck : ComputableInPolyTime
      (fun h : HornFormula3 ↦
        h.clauses.all fun c ↦
          !(hornLitEvalMask (hornMinMask h) c.neg1) ||
          !(hornLitEvalMask (hornMinMask h) c.neg2) ||
          hornLitEvalMask (hornMinMask h) c.pos)
      encHornFormula3 encBool := by
    refine ComputableInPolyTime.allWithInput hCs ?_
    have hH := ComputableInPolyTime.fst encHornFormula3 encHornClause3
    have hC := ComputableInPolyTime.snd encHornFormula3 encHornClause3
    have hM := hMin.comp hH
    exact (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp
          (computableInPolyTime_hornLitEvalMask.comp (hM.prod (hN1.comp hC))))
        (ComputableInPolyTime.bool_not.comp
          (computableInPolyTime_hornLitEvalMask.comp (hM.prod (hN2.comp hC)))))
      (computableInPolyTime_hornLitEvalMask.comp (hM.prod (hPos.comp hC)))).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.bool_and' hWF hCheck).of_enc_eq fun _ ↦ rfl

/-! ### Dual-Rail Reduction from Turing-Machine Tableau Circuits to `HornSAT3` -/

section TableauToHorn

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
  (tm : MultiTapeTM k Bool State) (C d : ℕ)

/-- Dual-rail Horn clauses encoding a single gate `w = op(args)` of `Tableau.circuit`, padded to
**exact length 3** for uniform indexing: wire `u` is represented by variables `2 * u` (true) and
`2 * u + 1` (false). -/
@[expose]
def gateHornClauses (w : ℕ) (op : Op) (args : List ℕ) : List HornClause3 :=
  let a := args.getD 0 0
  let b := args.getD 1 0
  match op with
  | .const false =>
      let c : HornClause3 := ⟨.top, .top, .var (2 * w + 1)⟩
      [c, c, c]
  | .const true =>
      let c : HornClause3 := ⟨.top, .top, .var (2 * w)⟩
      [c, c, c]
  | .not =>
      let c₁ : HornClause3 := ⟨.var (2 * a), .top, .var (2 * w + 1)⟩
      let c₂ : HornClause3 := ⟨.var (2 * a + 1), .top, .var (2 * w)⟩
      [c₁, c₂, c₂]
  | .and =>
      [⟨.var (2 * a), .var (2 * b), .var (2 * w)⟩,
       ⟨.var (2 * a + 1), .top, .var (2 * w + 1)⟩,
       ⟨.var (2 * b + 1), .top, .var (2 * w + 1)⟩]
  | .or =>
      [⟨.var (2 * a), .top, .var (2 * w)⟩,
       ⟨.var (2 * b), .top, .var (2 * w)⟩,
       ⟨.var (2 * a + 1), .var (2 * b + 1), .var (2 * w + 1)⟩]

theorem length_gateHornClauses (w : ℕ) (op : Op) (args : List ℕ) :
    (gateHornClauses w op args).length = 3 := by
  cases op with
  | const b => cases b <;> rfl
  | not => rfl
  | and => rfl
  | or => rfl

/-- Clauses emitted by `gateHornClauses` for a constant-`false` gate. -/
theorem gateHornClauses_const_false (w : ℕ) (args : List ℕ) :
    gateHornClauses w (.const false) args =
      [⟨.top, .top, .var (2 * w + 1)⟩, ⟨.top, .top, .var (2 * w + 1)⟩,
       ⟨.top, .top, .var (2 * w + 1)⟩] := rfl

/-- Clauses emitted by `gateHornClauses` for a constant-`true` gate. -/
theorem gateHornClauses_const_true (w : ℕ) (args : List ℕ) :
    gateHornClauses w (.const true) args =
      [⟨.top, .top, .var (2 * w)⟩, ⟨.top, .top, .var (2 * w)⟩,
       ⟨.top, .top, .var (2 * w)⟩] := rfl

/-- Clauses emitted by `gateHornClauses` for a `not` gate. -/
theorem gateHornClauses_not (w : ℕ) (args : List ℕ) :
    gateHornClauses w .not args =
      [⟨.var (2 * args.getD 0 0), .top, .var (2 * w + 1)⟩,
       ⟨.var (2 * args.getD 0 0 + 1), .top, .var (2 * w)⟩,
       ⟨.var (2 * args.getD 0 0 + 1), .top, .var (2 * w)⟩] := rfl

/-- Clauses emitted by `gateHornClauses` for an `and` gate. -/
theorem gateHornClauses_and (w : ℕ) (args : List ℕ) :
    gateHornClauses w .and args =
      [⟨.var (2 * args.getD 0 0), .var (2 * args.getD 1 0), .var (2 * w)⟩,
       ⟨.var (2 * args.getD 0 0 + 1), .top, .var (2 * w + 1)⟩,
       ⟨.var (2 * args.getD 1 0 + 1), .top, .var (2 * w + 1)⟩] := rfl

/-- Clauses emitted by `gateHornClauses` for an `or` gate. -/
theorem gateHornClauses_or (w : ℕ) (args : List ℕ) :
    gateHornClauses w .or args =
      [⟨.var (2 * args.getD 0 0), .top, .var (2 * w)⟩,
       ⟨.var (2 * args.getD 1 0), .top, .var (2 * w)⟩,
       ⟨.var (2 * args.getD 0 0 + 1), .var (2 * args.getD 1 0 + 1), .var (2 * w + 1)⟩] := rfl

/-- Input-bit Horn clause forcing wire `i` to take value `b`. -/
@[expose]
def inputHornClause (i : ℕ) (b : Bool) : HornClause3 :=
  ⟨.top, .top, .var (if b then 2 * i else 2 * i + 1)⟩

/-- Explicit value of `inputHornClause`. -/
theorem inputHornClause_eq (i : ℕ) (b : Bool) :
    inputHornClause i b = ⟨.top, .top, .var (if b then 2 * i else 2 * i + 1)⟩ := rfl

/-- Output-check Horn clause forbidding wire `out` from being false. -/
@[expose]
def outputHornClause (out : ℕ) : HornClause3 :=
  ⟨.var (2 * out + 1), .top, .bot⟩

/-- Explicit value of `outputHornClause`. -/
theorem outputHornClause_eq (out : ℕ) :
    outputHornClause out = ⟨.var (2 * out + 1), .top, .bot⟩ := rfl

/-- The dual-rail Horn formula simulating `tm` for `CircuitValue.timeBound C d w.length` steps on
input `w`. -/
@[expose]
noncomputable def tableauToHorn (w : List Bool) : HornFormula3 :=
  let n := w.length
  let T := CircuitValue.timeBound C d n
  let N := Tableau.numGates k State T
  let out := Tableau.outWire k State n T
  let gateClauses := (List.range N).flatMap fun g ↦
    let gc := Tableau.gateCode tm n T g
    gateHornClauses (n + g) gc.1 gc.2
  let inputClauses := (List.range n).map fun i ↦ inputHornClause i (w.getD i false)
  ⟨2 * (n + N), gateClauses ++ [outputHornClause out] ++ inputClauses⟩

theorem tableauToHorn_numClauses (w : List Bool) :
    (tableauToHorn tm C d w).clauses.length =
      3 * Tableau.numGates k State (CircuitValue.timeBound C d w.length) + 1 + w.length := by
  simp only [tableauToHorn, List.length_append, List.length_flatMap, List.length_singleton,
    List.length_map, List.length_range, length_gateHornClauses, List.map_const',
    List.sum_replicate, smul_eq_mul]
  omega

theorem tableauToHorn_wellFormed (w : List Bool) :
    (tableauToHorn tm C d w).WellFormed := by
  unfold tableauToHorn HornFormula3.WellFormed
  dsimp only
  set n := w.length
  set T := CircuitValue.timeBound C d n
  set N := Tableau.numGates k State T
  have hcode := Tableau.isCodeFrom_gates tm n T
  intro c hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_singleton, List.mem_map] at hc
  rcases hc with (⟨g, hg, hcg⟩ | rfl) | ⟨i, hi, rfl⟩
  · have hwf_g := hcode.getElem g
      (by simp only [Tableau.gates, List.length_map, List.length_range]; exact hg)
    have hargs_lt : ∀ u ∈ (Tableau.gateCode tm n T g).2, u < n + g := by
      intro u hu
      have := hwf_g.2 u (by simpa [Tableau.gates] using hu)
      omega
    have h0 : (Tableau.gateCode tm n T g).2.getD 0 0 < n + N := by
      cases hls : (Tableau.gateCode tm n T g).2 with
      | nil => simp; omega
      | cons x xs =>
        have hx := hargs_lt x (by rw [hls]; simp)
        simp only [List.getD_cons_zero]
        omega
    have h1 : (Tableau.gateCode tm n T g).2.getD 1 0 < n + N := by
      cases hls : (Tableau.gateCode tm n T g).2 with
      | nil => simp; omega
      | cons x xs =>
        cases xs with
        | nil => simp; omega
        | cons y ys =>
          have hy := hargs_lt y (by rw [hls]; simp)
          simp only [List.getD_cons_succ, List.getD_cons_zero]
          omega
    simp only [List.getD_eq_getElem?_getD] at h0 h1
    cases hop : (Tableau.gateCode tm n T g).1 with
    | const b =>
      cases b <;>
        simp only [hop, gateHornClauses, List.mem_cons, List.not_mem_nil, or_false] at hcg
      · rcases hcg with rfl | rfl | rfl <;>
          simp [HornClause3.InRange, HornLit.InRange] <;> omega
      · rcases hcg with rfl | rfl | rfl <;>
          simp [HornClause3.InRange, HornLit.InRange] <;> omega
    | not =>
      simp only [hop, gateHornClauses, List.mem_cons, List.not_mem_nil, or_false] at hcg
      rcases hcg with rfl | rfl | rfl <;>
        simp [HornClause3.InRange, HornLit.InRange] <;> omega
    | and =>
      simp only [hop, gateHornClauses, List.mem_cons, List.not_mem_nil, or_false] at hcg
      rcases hcg with rfl | rfl | rfl <;>
        simp [HornClause3.InRange, HornLit.InRange] <;> omega
    | or =>
      simp only [hop, gateHornClauses, List.mem_cons, List.not_mem_nil, or_false] at hcg
      rcases hcg with rfl | rfl | rfl <;>
        simp [HornClause3.InRange, HornLit.InRange] <;> omega
  · have hout_lt : Tableau.outWire k State n T < n + N :=
      Tableau.outWire_lt (k := k) (State := State) n T
    simp only [outputHornClause, HornClause3.InRange, HornLit.InRange, and_true]
    omega
  · simp only [inputHornClause, HornClause3.InRange, HornLit.InRange, true_and]
    split_ifs <;> omega

/-- **Correctness of `tableauToHorn`**: the dual-rail Horn formula is satisfiable iff the tableau
circuit evaluates to `true` on `w`. -/
theorem tableauToHorn_mem_iff (w : List Bool) :
    tableauToHorn tm C d w ∈ HornSAT3 ↔
      (Tableau.circuit tm w.length (CircuitValue.timeBound C d w.length)).eval interpretation
        (fun i ↦ w[i]) 0 = true := by
  set n := w.length
  set T := CircuitValue.timeBound C d n
  set N := Tableau.numGates k State T
  set out := Tableau.outWire k State n T
  have heval_eq : (Tableau.circuit tm n T).eval interpretation (fun i ↦ w[i]) 0 =
      Tableau.val tm T w out := by
    have hw : List.ofFn (fun i : Fin n ↦ w[i]) = w := List.ofFn_getElem
    rw [Tableau.eval_circuit tm (by simp only [T, CircuitValue.timeBound]; omega), hw]
    exact (Tableau.evalOutput_gates tm (by simp only [T, CircuitValue.timeBound]; omega)).symm
  rw [heval_eq]
  simp only [HornSAT3, Set.mem_ofPred_eq, tableauToHorn_wellFormed tm C d w, true_and]
  constructor
  · rintro ⟨α, hα⟩
    have hsound : ∀ u < n + N,
        (Tableau.val tm T w u = true → α (2 * u) = true) ∧
        (Tableau.val tm T w u = false → α (2 * u + 1) = true) := by
      intro u
      induction u using Nat.strong_induction_on with
      | ind u ih =>
        intro hu
        by_cases hlt : u < n
        · have hval : Tableau.val tm T w u = w[u]'hlt := Tableau.val_input tm hlt
          have hmem : inputHornClause u (w.getD u false) ∈ (tableauToHorn tm C d w).clauses := by
            simp only [tableauToHorn, List.mem_append, List.mem_map, List.mem_range]
            right
            exact ⟨u, hlt, rfl⟩
          have hc := hα _ hmem
          simp only [inputHornClause, HornClause3.eval, HornLit.eval, Bool.not_true,
            Bool.false_or, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
            Option.getD_some] at hc
          rw [hval]
          cases hw_u : w[u]'hlt with
          | false =>
            simp only [hw_u, Bool.false_eq_true, ↓reduceIte] at hc
            exact ⟨(fun h ↦ by cases h), (fun _ ↦ hc)⟩
          | true =>
            simp only [hw_u, ↓reduceIte] at hc
            exact ⟨(fun _ ↦ hc), (fun h ↦ by cases h)⟩
        · let g := u - n
          have hg : g < N := by omega
          have hu_eq : u = n + g := by omega
          have hval : Tableau.val tm T w u =
              interpretation (Tableau.gateCode tm n T g).1
                fun a ↦ (Tableau.gateCode tm n T g).2[a.val]?.elim false (Tableau.val tm T w) := by
            rw [hu_eq]
            exact Tableau.val_add tm hg
          have hcode := (Tableau.isCodeFrom_gates tm n T).getElem g
            (by simp only [Tableau.gates, List.length_map, List.length_range]; exact hg)
          have hargs_lt : ∀ v ∈ (Tableau.gateCode tm n T g).2, v < u := by
            intro v hv
            have := hcode.2 v (by simpa [Tableau.gates] using hv)
            omega
          have hgate_mem : ∀ c ∈ gateHornClauses u (Tableau.gateCode tm n T g).1
              (Tableau.gateCode tm n T g).2, c ∈ (tableauToHorn tm C d w).clauses := by
            intro c hc
            simp only [tableauToHorn, List.mem_append, List.mem_flatMap, List.mem_range]
            left; left
            exact ⟨g, hg, by rwa [← hu_eq]⟩
          have ha_len : (Tableau.gateCode tm n T g).2.length =
              signature.Arity (Tableau.gateCode tm n T g).1 := by
            simpa [Tableau.gates] using hcode.1
          cases hop : (Tableau.gateCode tm n T g).1 with
          | const b =>
            cases b with
            | false =>
              have hc := hα ⟨.top, .top, .var (2 * u + 1)⟩
                (hgate_mem _ (by simp [hop, gateHornClauses]))
              simp only [HornClause3.eval, HornLit.eval, Bool.not_true, Bool.false_or] at hc
              rw [hval, hop]
              simp only [interpretation]
              exact ⟨(fun h ↦ by cases h), (fun _ ↦ hc)⟩
            | true =>
              have hc := hα ⟨.top, .top, .var (2 * u)⟩
                (hgate_mem _ (by simp [hop, gateHornClauses]))
              simp only [HornClause3.eval, HornLit.eval, Bool.not_true, Bool.false_or] at hc
              rw [hval, hop]
              simp only [interpretation]
              exact ⟨(fun _ ↦ hc), (fun h ↦ by cases h)⟩
          | not =>
            rw [hop] at ha_len
            cases hargs : (Tableau.gateCode tm n T g).2 with
            | nil => simp [hargs] at ha_len
            | cons a rest =>
              cases rest with
              | cons _ _ => simp [hargs] at ha_len
              | nil =>
                have ha_lt : a < u := hargs_lt a (by rw [hargs]; simp)
                have hiha := ih a ha_lt (by omega)
                have hc1 := hα ⟨.var (2 * a), .top, .var (2 * u + 1)⟩
                  (hgate_mem _ (by simp [hop, hargs, gateHornClauses]))
                have hc2 := hα ⟨.var (2 * a + 1), .top, .var (2 * u)⟩
                  (hgate_mem _ (by simp [hop, hargs, gateHornClauses]))
                simp only [HornClause3.eval, HornLit.eval, Bool.not_true, Bool.or_false,
                  Bool.or_eq_true, Bool.not_eq_true'] at hc1 hc2
                rw [hval, hop]
                simp only [hargs, interpretation, Fin.val_zero, List.getElem?_cons_zero,
                  Option.elim_some]
                cases hva : Tableau.val tm T w a
                · simp only [Bool.not_false]
                  refine ⟨fun _ ↦ ?_, (fun h ↦ by cases h)⟩
                  have hfa := hiha.2 hva
                  rcases hc2 with h1 | h2
                  · rw [hfa] at h1; cases h1
                  · exact h2
                · simp only [Bool.not_true]
                  refine ⟨(fun h ↦ by cases h), fun _ ↦ ?_⟩
                  have hta := hiha.1 hva
                  rcases hc1 with h1 | h2
                  · rw [hta] at h1; cases h1
                  · exact h2
          | and =>
            rw [hop] at ha_len
            cases hargs : (Tableau.gateCode tm n T g).2 with
            | nil => simp [hargs] at ha_len
            | cons a rest =>
              cases rest with
              | nil => simp [hargs] at ha_len
              | cons b rest2 =>
                cases rest2 with
                | cons _ _ => simp [hargs] at ha_len
                | nil =>
                  have ha_lt : a < u := hargs_lt a (by rw [hargs]; simp)
                  have hb_lt : b < u := hargs_lt b (by rw [hargs]; simp)
                  have hiha := ih a ha_lt (by omega)
                  have hihb := ih b hb_lt (by omega)
                  have hc1 := hα ⟨.var (2 * a), .var (2 * b), .var (2 * u)⟩
                    (hgate_mem _ (by simp [hop, hargs, gateHornClauses]))
                  have hc2 := hα ⟨.var (2 * a + 1), .top, .var (2 * u + 1)⟩
                    (hgate_mem _ (by simp [hop, hargs, gateHornClauses]))
                  have hc3 := hα ⟨.var (2 * b + 1), .top, .var (2 * u + 1)⟩
                    (hgate_mem _ (by simp [hop, hargs, gateHornClauses]))
                  simp only [HornClause3.eval, HornLit.eval, Bool.not_true, Bool.or_false,
                    Bool.or_eq_true, Bool.not_eq_true'] at hc1 hc2 hc3
                  rw [hval, hop]
                  simp only [hargs, interpretation, Fin.val_zero, Fin.val_one,
                    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim_some]
                  cases hva : Tableau.val tm T w a <;> cases hvb : Tableau.val tm T w b
                  · simp only [Bool.false_and]
                    refine ⟨(fun h ↦ by cases h), fun _ ↦ ?_⟩
                    have hfa := hiha.2 hva
                    rcases hc2 with h1 | h2
                    · rw [hfa] at h1; cases h1
                    · exact h2
                  · simp only [Bool.false_and]
                    refine ⟨(fun h ↦ by cases h), fun _ ↦ ?_⟩
                    have hfa := hiha.2 hva
                    rcases hc2 with h1 | h2
                    · rw [hfa] at h1; cases h1
                    · exact h2
                  · simp only [Bool.true_and]
                    refine ⟨(fun h ↦ by cases h), fun _ ↦ ?_⟩
                    have hfb := hihb.2 hvb
                    rcases hc3 with h1 | h2
                    · rw [hfb] at h1; cases h1
                    · exact h2
                  · simp only [Bool.true_and]
                    refine ⟨fun _ ↦ ?_, (fun h ↦ by cases h)⟩
                    have hta := hiha.1 hva
                    have htb := hihb.1 hvb
                    rcases hc1 with (h1 | h2) | h3
                    · rw [hta] at h1; cases h1
                    · rw [htb] at h2; cases h2
                    · exact h3
          | or =>
            rw [hop] at ha_len
            cases hargs : (Tableau.gateCode tm n T g).2 with
            | nil => simp [hargs] at ha_len
            | cons a rest =>
              cases rest with
              | nil => simp [hargs] at ha_len
              | cons b rest2 =>
                cases rest2 with
                | cons _ _ => simp [hargs] at ha_len
                | nil =>
                  have ha_lt : a < u := hargs_lt a (by rw [hargs]; simp)
                  have hb_lt : b < u := hargs_lt b (by rw [hargs]; simp)
                  have hiha := ih a ha_lt (by omega)
                  have hihb := ih b hb_lt (by omega)
                  have hc1 := hα ⟨.var (2 * a), .top, .var (2 * u)⟩
                    (hgate_mem _ (by simp [hop, hargs, gateHornClauses]))
                  have hc2 := hα ⟨.var (2 * b), .top, .var (2 * u)⟩
                    (hgate_mem _ (by simp [hop, hargs, gateHornClauses]))
                  have hc3 := hα ⟨.var (2 * a + 1), .var (2 * b + 1), .var (2 * u + 1)⟩
                    (hgate_mem _ (by simp [hop, hargs, gateHornClauses]))
                  simp only [HornClause3.eval, HornLit.eval, Bool.not_true, Bool.or_false,
                    Bool.or_eq_true, Bool.not_eq_true'] at hc1 hc2 hc3
                  rw [hval, hop]
                  simp only [hargs, interpretation, Fin.val_zero, Fin.val_one,
                    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim_some]
                  cases hva : Tableau.val tm T w a <;> cases hvb : Tableau.val tm T w b
                  · simp only [Bool.false_or]
                    refine ⟨(fun h ↦ by cases h), fun _ ↦ ?_⟩
                    have hfa := hiha.2 hva
                    have hfb := hihb.2 hvb
                    rcases hc3 with (h1 | h2) | h3
                    · rw [hfa] at h1; cases h1
                    · rw [hfb] at h2; cases h2
                    · exact h3
                  · simp only [Bool.false_or]
                    refine ⟨fun _ ↦ ?_, (fun h ↦ by cases h)⟩
                    have htb := hihb.1 hvb
                    rcases hc2 with h1 | h2
                    · rw [htb] at h1; cases h1
                    · exact h2
                  · simp only [Bool.true_or]
                    refine ⟨fun _ ↦ ?_, (fun h ↦ by cases h)⟩
                    have hta := hiha.1 hva
                    rcases hc1 with h1 | h2
                    · rw [hta] at h1; cases h1
                    · exact h2
                  · simp only [Bool.true_or]
                    refine ⟨fun _ ↦ ?_, (fun h ↦ by cases h)⟩
                    have hta := hiha.1 hva
                    rcases hc1 with h1 | h2
                    · rw [hta] at h1; cases h1
                    · exact h2
    have hout_mem : outputHornClause out ∈ (tableauToHorn tm C d w).clauses := by
      simp [tableauToHorn, out, T, n]
    have hout_sat := hα _ hout_mem
    simp only [outputHornClause, HornClause3.eval, HornLit.eval,
      Bool.not_true, Bool.or_false] at hout_sat
    cases hv : Tableau.val tm T w out with
    | true => rfl
    | false =>
      have hf := (hsound out (Tableau.outWire_lt (k := k) (State := State) n T)).2 hv
      rw [hf] at hout_sat
      cases hout_sat
  · intro hout_true
    let α : ℕ → Bool := fun v ↦
      if v % 2 = 0 then Tableau.val tm T w (v / 2) else !(Tableau.val tm T w (v / 2))
    refine ⟨α, fun c hc ↦ ?_⟩
    have hα_even : ∀ u, α (2 * u) = Tableau.val tm T w u := fun u ↦ by simp [α]
    have hα_odd : ∀ u, α (2 * u + 1) = !(Tableau.val tm T w u) := fun u ↦ by
      simp [α, show (2 * u + 1) / 2 = u by omega]
    simp only [tableauToHorn, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_singleton, List.mem_map] at hc
    rcases hc with (⟨g, hg, hcg⟩ | rfl) | ⟨i, hi, rfl⟩
    · change g < N at hg
      change c ∈ gateHornClauses (n + g) (Tableau.gateCode tm n T g).1
        (Tableau.gateCode tm n T g).2 at hcg
      have hval : Tableau.val tm T w (n + g) =
          interpretation (Tableau.gateCode tm n T g).1
            fun a ↦ (Tableau.gateCode tm n T g).2[a.val]?.elim false (Tableau.val tm T w) :=
        Tableau.val_add tm (T := T) (x := w) hg
      have hcode := (Tableau.isCodeFrom_gates tm n T).getElem g
        (by simp only [Tableau.gates, List.length_map, List.length_range]; exact hg)
      have ha_len : (Tableau.gateCode tm n T g).2.length =
          signature.Arity (Tableau.gateCode tm n T g).1 := by
        simpa [Tableau.gates] using hcode.1
      cases hop : (Tableau.gateCode tm n T g).1 with
      | const b =>
        rw [hop] at hval
        simp only [interpretation] at hval
        cases b with
        | false =>
          simp only [hop, gateHornClauses, List.mem_cons, List.not_mem_nil, or_false] at hcg
          rcases hcg with rfl | rfl | rfl <;>
            simp [HornClause3.eval, HornLit.eval, hα_odd, hval]
        | true =>
          simp only [hop, gateHornClauses, List.mem_cons, List.not_mem_nil, or_false] at hcg
          rcases hcg with rfl | rfl | rfl <;>
            simp [HornClause3.eval, HornLit.eval, hα_even, hval]
      | not =>
        rw [hop] at ha_len
        cases hargs : (Tableau.gateCode tm n T g).2 with
        | nil => simp [hargs] at ha_len
        | cons a rest =>
          cases rest with
          | cons _ _ => simp [hargs] at ha_len
          | nil =>
            simp only [hop, hargs, gateHornClauses, List.mem_cons, List.not_mem_nil,
              or_false] at hcg
            rw [hop, hargs] at hval
            simp only [interpretation, Fin.val_zero, List.getElem?_cons_zero,
              Option.elim_some] at hval
            rcases hcg with rfl | rfl | rfl <;>
              cases hva : Tableau.val tm T w a <;>
              simp [HornClause3.eval, HornLit.eval, hα_even, hα_odd, hval, hva]
      | and =>
        rw [hop] at ha_len
        cases hargs : (Tableau.gateCode tm n T g).2 with
        | nil => simp [hargs] at ha_len
        | cons a rest =>
          cases rest with
          | nil => simp [hargs] at ha_len
          | cons b rest2 =>
            cases rest2 with
            | cons _ _ => simp [hargs] at ha_len
            | nil =>
              simp only [hop, hargs, gateHornClauses, List.mem_cons, List.not_mem_nil,
                or_false] at hcg
              rw [hop, hargs] at hval
              simp only [interpretation, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.elim_some] at hval
              rcases hcg with rfl | rfl | rfl <;>
                cases hva : Tableau.val tm T w a <;> cases hvb : Tableau.val tm T w b <;>
                simp [HornClause3.eval, HornLit.eval, hα_even, hα_odd, hval, hva, hvb]
      | or =>
        rw [hop] at ha_len
        cases hargs : (Tableau.gateCode tm n T g).2 with
        | nil => simp [hargs] at ha_len
        | cons a rest =>
          cases rest with
          | nil => simp [hargs] at ha_len
          | cons b rest2 =>
            cases rest2 with
            | cons _ _ => simp [hargs] at ha_len
            | nil =>
              simp only [hop, hargs, gateHornClauses, List.mem_cons, List.not_mem_nil,
                or_false] at hcg
              rw [hop, hargs] at hval
              simp only [interpretation, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.elim_some] at hval
              rcases hcg with rfl | rfl | rfl <;>
                cases hva : Tableau.val tm T w a <;> cases hvb : Tableau.val tm T w b <;>
                simp [HornClause3.eval, HornLit.eval, hα_even, hα_odd, hval, hva, hvb]
    · change (outputHornClause out).eval α = true
      simp [outputHornClause, HornClause3.eval, HornLit.eval, hα_odd, hout_true]
    · have hvi : Tableau.val tm T w i = w[i]'hi := Tableau.val_input tm hi
      simp only [inputHornClause, HornClause3.eval, HornLit.eval, Bool.not_true, Bool.false_or,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      cases hwi : w[i]'hi <;> simp [hwi, hα_even, hα_odd, hvi]

/-! ### Log-Space Realization of `tableauToHorn` -/

/-- The `IndexedWriterSpec` emitting `encHornFormula3 (tableauToHorn tm C d w)`. -/
noncomputable def hornWriterSpec : IndexedWriterSpec where
  countUnit := [true, true, true, true]
  countEnd := []
  numChunks n := 2 * Tableau.numGates k State (CircuitValue.timeBound C d n) + 1 +
    Tableau.numGates k State (CircuitValue.timeBound C d n)
  chunk n j :=
    let T := CircuitValue.timeBound C d n
    let N := Tableau.numGates k State T
    if j < 2 * N then [true, true]
    else if j = 2 * N then [false]
    else
      let g := j - (2 * N + 1)
      let gc := Tableau.gateCode tm n T g
      encList encHornClause3 (gateHornClauses (n + g) gc.1 gc.2)
  trailer n :=
    let T := CircuitValue.timeBound C d n
    let out := Tableau.outWire k State n T
    frame (encHornClause3 (outputHornClause out))
  copyBit _ i b := frame (encHornClause3 (inputHornClause i b))

private theorem encList_eq_flatten_frame {α : Type} (enc : α ↪ List Bool) (l : List α) :
    encList enc l = (l.map fun x ↦ frame (enc x)).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [encList_cons, ih]

private theorem hornWriterSpec_output (w : List Bool) :
    encHornFormula3 (tableauToHorn tm C d w) = (hornWriterSpec tm C d).output w := by
  simp only [encHornFormula3, Function.Embedding.coeFn_mk, encPair_apply, encUnary_apply,
    tableauToHorn, encList_append, encList_cons, encList_nil, List.append_nil,
    IndexedWriterSpec.output_eq, hornWriterSpec]
  set n := w.length
  set T := CircuitValue.timeBound C d n
  set N := Tableau.numGates k State T
  have hpref : frame (List.replicate (2 * (n + N)) true) =
      (List.replicate n [true, true, true, true]).flatten ++
      ((List.range (2 * N)).map fun _ ↦ [true, true]).flatten ++ [false] := by
    have hdoub : ∀ m,
        doubled (List.replicate m true) = (List.replicate m [true, true]).flatten := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [List.replicate_succ, doubled, List.flatMap_cons, List.flatten_cons]
        exact congrArg ([true, true] ++ ·) ih
    rw [frame_eq_doubled, hdoub]
    have hsplit : 2 * (n + N) = 2 * n + 2 * N := by omega
    rw [hsplit, List.replicate_add, List.flatten_append, List.map_const', List.length_range]
    congr 1
    congr 1
    clear hsplit hdoub T N
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, List.replicate_add, List.flatten_append, ih]
      simp [List.replicate_succ]
  have hg_enc : encList encHornClause3
      ((List.range N).flatMap fun g ↦
        let gc := Tableau.gateCode tm n T g
        gateHornClauses (n + g) gc.1 gc.2) =
      ((List.range N).map fun g ↦
        let gc := Tableau.gateCode tm n T g
        encList encHornClause3 (gateHornClauses (n + g) gc.1 gc.2)).flatten := by
    have hflat : ∀ (L : List ℕ) (f : ℕ → List HornClause3),
        encList encHornClause3 (L.flatMap f) =
          (L.map fun g ↦ encList encHornClause3 (f g)).flatten := by
      intro L f
      induction L with
      | nil => rfl
      | cons a as ih => simp [encList_append, ih]
    exact hflat (List.range N) _
  have hinp_enc : encList encHornClause3
      ((List.range n).map fun i ↦ inputHornClause i (w.getD i false)) =
      ((List.range n).map fun i ↦
        frame (encHornClause3 (inputHornClause i (w.getD i false)))).flatten := by
    rw [encList_eq_flatten_frame, List.map_map]
    rfl
  have hchunks : ((List.range (2 * N + 1 + N)).map fun j ↦
      if j < 2 * N then [true, true]
      else if j = 2 * N then [false]
      else
        let g := j - (2 * N + 1)
        let gc := Tableau.gateCode tm n T g
        encList encHornClause3 (gateHornClauses (n + g) gc.1 gc.2)).flatten =
      ((List.range (2 * N)).map fun _ ↦ [true, true]).flatten ++ [false] ++
      ((List.range N).map fun g ↦
        let gc := Tableau.gateCode tm n T g
        encList encHornClause3 (gateHornClauses (n + g) gc.1 gc.2)).flatten := by
    rw [List.range_add, List.map_append, List.flatten_append,
      List.range_add, List.map_append, List.flatten_append]
    congr 1
    · congr 1
      · congr 1
        apply List.map_congr_left
        intro j hj
        simp only [List.mem_range] at hj
        simp [hj]
      · simp
    · congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro g _
      simp only [Function.comp_apply]
      split_ifs
      · omega
      · omega
      · simp only [Nat.add_sub_cancel_left]
  rw [hpref, hg_enc, hinp_enc, hchunks]
  simp only [List.append_assoc]

section SpaceProof

open ComputableInSpace IndexedWriterSpec

private theorem encHornLit_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {tag idx : α → ℕ} (ht : ComputableInSpace tag encIn encNat Bs)
    (hi : ComputableInSpace idx encIn encNat Bs) :
    ComputableInSpace (fun x ↦ encPair encNat encNat (tag x, idx x)) encIn encBits Bs :=
  (budget_prod ht hi).of_enc_eq fun _ ↦ rfl

private theorem frame_encHornClause3_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {t1 i1 t2 i2 t3 i3 : α → ℕ}
    (ht1 : ComputableInSpace t1 encIn encNat Bs) (hi1 : ComputableInSpace i1 encIn encNat Bs)
    (ht2 : ComputableInSpace t2 encIn encNat Bs) (hi2 : ComputableInSpace i2 encIn encNat Bs)
    (ht3 : ComputableInSpace t3 encIn encNat Bs) (hi3 : ComputableInSpace i3 encIn encNat Bs) :
    ComputableInSpace
      (fun x ↦ frame (encPair encBits (encPair encBits encBits)
        (encPair encNat encNat (t1 x, i1 x),
          (encPair encNat encNat (t2 x, i2 x), encPair encNat encNat (t3 x, i3 x)))))
      encIn encBits Bs := by
  have hl1 := encHornLit_inSpace ht1 hi1
  have hl2 := encHornLit_inSpace ht2 hi2
  have hl3 := encHornLit_inSpace ht3 hi3
  have h123b : ComputableInSpace
      (fun x ↦ encPair encBits (encPair encBits encBits)
        (encPair encNat encNat (t1 x, i1 x),
          (encPair encNat encNat (t2 x, i2 x), encPair encNat encNat (t3 x, i3 x))))
      encIn encBits Bs :=
    (budget_prod hl1 (budget_prod hl2 hl3)).of_enc_eq fun _ ↦ rfl
  exact budget_comp_linear (ComputableInSpace.frame encBits) h123b

private theorem encClause_eq_bits (c : HornClause3) :
    frame (encHornClause3 c) =
      frame (encPair encBits (encPair encBits encBits)
        (encPair encNat encNat c.neg1.toCode,
          (encPair encNat encNat c.neg2.toCode, encPair encNat encNat c.pos.toCode))) :=
  rfl

private theorem encGateHornClauses_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {w : α → ℕ} {gc : α → Op × List ℕ}
    (hw : ComputableInSpace w encIn encNat Bs)
    (hgc : ComputableInSpace gc encIn encGate Bs) :
    ComputableInSpace (fun x ↦ encList encHornClause3 (gateHornClauses (w x) (gc x).1 (gc x).2))
      encIn encBits Bs := by
  have hop : ComputableInSpace (fun x ↦ (gc x).1) encIn encOp Bs := fst' hgc
  have hargs : ComputableInSpace (fun x ↦ (gc x).2) encIn (encList encNat) Bs := snd' hgc
  have ha : ComputableInSpace (fun x ↦ (gc x).2.getD 0 0) encIn encNat Bs :=
    (budget_headD 0 hargs).of_enc_eq fun x ↦ by cases (gc x).2 <;> rfl
  have hb : ComputableInSpace (fun x ↦ (gc x).2.getD 1 0) encIn encNat Bs :=
    (budget_headD 0 (budget_tail hargs)).of_enc_eq fun x ↦ by
      cases (gc x).2 with
      | nil => rfl
      | cons _ xs => cases xs <;> rfl
  have c0 : ComputableInSpace (fun _ : α ↦ (0 : ℕ)) encIn encNat Bs := budget_const 0
  have c1 : ComputableInSpace (fun _ : α ↦ (1 : ℕ)) encIn encNat Bs := budget_const 1
  have c2 : ComputableInSpace (fun _ : α ↦ (2 : ℕ)) encIn encNat Bs := budget_const 2
  have hwT := budget_natMul c2 hw
  have hwF := budget_natAdd hwT c1
  have haT := budget_natMul c2 ha
  have haF := budget_natAdd haT c1
  have hbT := budget_natMul c2 hb
  have hbF := budget_natAdd hbT c1
  have hfls1 := frame_encHornClause3_inSpace c1 c0 c1 c0 c0 hwF
  have hfls := budget_bitsAppend (budget_bitsAppend hfls1 hfls1) hfls1
  have htru1 := frame_encHornClause3_inSpace c1 c0 c1 c0 c0 hwT
  have htru := budget_bitsAppend (budget_bitsAppend htru1 htru1) htru1
  have hnot1 := frame_encHornClause3_inSpace c0 haT c1 c0 c0 hwF
  have hnot2 := frame_encHornClause3_inSpace c0 haF c1 c0 c0 hwT
  have hnot := budget_bitsAppend (budget_bitsAppend hnot1 hnot2) hnot2
  have hand := budget_bitsAppend
    (budget_bitsAppend
      (frame_encHornClause3_inSpace c0 haT c0 hbT c0 hwT)
      (frame_encHornClause3_inSpace c0 haF c1 c0 c0 hwF))
    (frame_encHornClause3_inSpace c0 hbF c1 c0 c0 hwF)
  have hor := budget_bitsAppend
    (budget_bitsAppend
      (frame_encHornClause3_inSpace c0 haT c1 c0 c0 hwT)
      (frame_encHornClause3_inSpace c0 hbT c1 c0 c0 hwT))
    (frame_encHornClause3_inSpace c0 haF c0 hbF c0 hwF)
  have isFls := budget_finite (encC := encBool) (fun o : Op ↦ decide (o = .const false)) hop
  have isTru := budget_finite (encC := encBool) (fun o : Op ↦ decide (o = .const true)) hop
  have isNot := budget_finite (encC := encBool) (fun o : Op ↦ decide (o = .not)) hop
  have isAnd := budget_finite (encC := encBool) (fun o : Op ↦ decide (o = .and)) hop
  refine (budget_ite isFls hfls
    (budget_ite isTru htru
      (budget_ite isNot hnot
        (budget_ite isAnd hand hor)))).of_enc_eq fun x ↦ ?_
  simp only [encBits_apply]
  cases ho : (gc x).1 with
  | const b =>
    cases b <;>
      simp [gateHornClauses, encList_cons, encList_nil, encClause_eq_bits, HornLit.toCode,
        List.append_assoc]
  | not =>
    simp [gateHornClauses, encList_cons, encList_nil, encClause_eq_bits, HornLit.toCode,
      List.append_assoc]
  | and =>
    simp [gateHornClauses, encList_cons, encList_nil, encClause_eq_bits, HornLit.toCode,
      List.append_assoc]
  | or =>
    simp [gateHornClauses, encList_cons, encList_nil, encClause_eq_bits, HornLit.toCode,
      List.append_assoc]

/-- Log-space computability of `tableauToHorn tm C d` from framed inputs. -/
theorem computableInLogSpace_tableauToHorn :
    ComputableInLogSpace (tableauToHorn tm C d) (encFramed encBits) encHornFormula3 := by
  have hin : (fun p ↦ (IndexedWriterSpec.encStepIn p).length) ≼
      fun p ↦ IndexedWriterSpec.budget p.1 :=
    .of_le_linear 2 0 fun p ↦ by
      simp only [length_encPair, encBool_apply, IndexedWriterSpec.budget_eq]
      enc_len [encNat_apply, zero_add, add_zero, Order.add_one_le_iff]
  have hs := (ComputableInSpace.fst encNat3 encBool).weaken hin
  have hb := (ComputableInSpace.snd encNat3 encBool).weaken hin
  have hn := fst' (snd' hs)
  have hj := snd' (snd' hs)
  have hT := CircuitValue.timeBound_inSpace C d hn
  have hN := CircuitValue.numGates_inSpace (k := k) (State := State) hT
  have c0 : ComputableInSpace (fun _ : (ℕ × ℕ × ℕ) × Bool ↦ (0 : ℕ))
      IndexedWriterSpec.encStepIn encNat fun p ↦ IndexedWriterSpec.budget p.1 := budget_const 0
  have c1 : ComputableInSpace (fun _ : (ℕ × ℕ × ℕ) × Bool ↦ (1 : ℕ))
      IndexedWriterSpec.encStepIn encNat fun p ↦ IndexedWriterSpec.budget p.1 := budget_const 1
  have c2 : ComputableInSpace (fun _ : (ℕ × ℕ × ℕ) × Bool ↦ (2 : ℕ))
      IndexedWriterSpec.encStepIn encNat fun p ↦ IndexedWriterSpec.budget p.1 := budget_const 2
  have h2N := budget_natMul c2 hN
  have hNumChunks : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool ↦ (hornWriterSpec tm C d).numChunks p.1.2.1)
      IndexedWriterSpec.encStepIn encNat fun p ↦ IndexedWriterSpec.budget p.1 :=
    budget_natAdd (budget_natAdd h2N c1) hN
  have hChunk : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool ↦ (hornWriterSpec tm C d).chunk p.1.2.1 p.1.2.2)
      IndexedWriterSpec.encStepIn encBits fun p ↦ IndexedWriterSpec.budget p.1 := by
    have hg := budget_natSub hj (budget_natAdd h2N c1)
    have hgc := Tableau.gateCode_inSpace tm hn hT hg
    have hcl := encGateHornClauses_inSpace (budget_natAdd hn hg) hgc
    exact (budget_ite (budget_natLt hj h2N) (budget_const (encB := encBits) [true, true])
      (budget_ite (budget_natEq hj h2N) (budget_const (encB := encBits) [false]) hcl)).of_enc_eq
      fun p ↦ by simp [hornWriterSpec]
  have hTrailer : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool ↦ (hornWriterSpec tm C d).trailer p.1.2.1)
      IndexedWriterSpec.encStepIn encBits fun p ↦ IndexedWriterSpec.budget p.1 := by
    have hout := Tableau.outWire_inSpace (k := k) (State := State) hT hn
    have houtF := budget_natAdd (budget_natMul c2 hout) c1
    exact (frame_encHornClause3_inSpace c0 houtF c1 c0 c2 c0).of_enc_eq fun p ↦ by
      simp [hornWriterSpec, outputHornClause, encClause_eq_bits, HornLit.toCode]
  have hCopy : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool ↦ (hornWriterSpec tm C d).copyBit p.1.2.1 p.1.2.2 p.2)
      IndexedWriterSpec.encStepIn encBits fun p ↦ IndexedWriterSpec.budget p.1 := by
    have hv := budget_ite hb (budget_natMul c2 hj) (budget_natAdd (budget_natMul c2 hj) c1)
    exact (frame_encHornClause3_inSpace c1 c0 c1 c0 c0 hv).of_enc_eq fun p ↦ by
      simp [hornWriterSpec, inputHornClause, encClause_eq_bits, HornLit.toCode]
  have hpoly : PolynomiallyBounded (hornWriterSpec tm C d).numChunks := by
    have hNpoly := CircuitValue.polynomiallyBounded_numGates_timeBound (k := k) (State := State) C d
    have hlin : PolynomiallyBounded (fun m ↦ 2 * m + 1 + m) := by fun_prop
    exact hlin.comp hNpoly
  exact IndexedWriterSpec.computableInLogSpace (hornWriterSpec_output tm C d)
    hNumChunks hChunk hTrailer hCopy hpoly

end SpaceProof

end TableauToHorn

/-- **`HornSAT3` is `P`-hard under logarithmic-space reductions.** -/
theorem hornSAT3_logSpaceHard : LogSpaceHard @P encHornFormula3 HornSAT3 := by
  intro α enc A hA
  obtain ⟨f, hfpoly, hAf⟩ := hA
  obtain ⟨t, _, ht, -, k, State, hfin, tm, htm⟩ := hfpoly
  have := Fintype.ofFinite State
  classical
  obtain ⟨C, d, htle⟩ := polynomiallyBounded_iff_le.mp ht
  refine ⟨fun a ↦ tableauToHorn tm C d (enc a),
    (computableInLogSpace_tableauToHorn tm C d).comp (computableInLogSpace_frame enc),
    fun a ↦ ?_⟩
  rw [hAf a, tableauToHorn_mem_iff tm C d (enc a),
    CircuitValue.eval_tableau_of_computesFun tm C d htm htle a]

/-- **`HornSAT3` is `P`-complete under logarithmic-space reductions** (and hence also under
polynomial-time reductions). -/
theorem hornSAT3_logSpaceComplete : LogSpaceComplete @P encHornFormula3 HornSAT3 :=
  ⟨hornSAT3_mem_P, hornSAT3_logSpaceHard⟩

end Papers.arxiv_2601_12361
