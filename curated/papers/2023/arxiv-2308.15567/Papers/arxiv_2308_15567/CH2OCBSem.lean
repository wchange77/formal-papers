module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Wils, Bart Jacobs, "Certifying C
   program correctness with respect to CH2O with VeriFast", arXiv:2308.15567,
   https://arxiv.org/abs/2308.15567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2308_15567.CoreCAxiomatic

/-!
# CH2O Core C Combined Big-Step Semantics (`ch2o_cbsem`)

This module formalizes Section 4.1 of Stefan Wils and Bart Jacobs, *"Certifying C program
correctness with respect to CH2O with VeriFast"* (`arXiv:2308.15567`).

## Main definitions

- `CH2OStoreTyped`: well-typedness predicate `store_typed` on CH2O big-step stores
  (`main.tex:677`).
- `UnopOk`, `BinopOk`, `CH2OEval`: inductive expression evaluation for the supported subset
  of CH2O Core C expressions (`def:ch2o_cbsem.eval`, `main.tex:612-636`).
- `CH2OOutcome`: terminating outcomes (`ONormal`, `OReturn`, `OThrow`, `main.tex:643-647`).
- `CH2OExecStmt`: inductive terminating big-step semantics (`def:ch2o_cbsem.exec_stmt`,
  `main.tex:640-655`).
- `CH2OExecInfStmt`: coinductive diverging big-step semantics via `OrderHom.gfp`
  (`def:ch2o_cbsem.execinf_stmt`, `main.tex:657-666`).
- `ch2oCbsemExecFuncCorrect`, `ch2oCbsemExecProgCorrect`: CH2O big-step function and program
  correctness predicates (`def:ch2o_cbsem.exec_func_correct`, `def:ch2o_cbsem.exec_prog_correct`,
  `main.tex:668-689`).
-/

public section

namespace Papers.arxiv_2308_15567

/-! ### Store Typing and Expression Evaluation (`def:ch2o_cbsem.eval`) -/

/-- Well-typedness predicate `store_typed` on a CH2O big-step store: every entry is an
initialized integer within the signed `int` bounds of architecture `K` (`main.tex:677`). -/
def CH2OStoreTyped (K : Arch) (σ : CH2OStore) : Prop :=
  ∀ o ∈ σ, ∃ z, o = some z ∧ K.inRange z

/-- Unpack `CH2OStoreTyped`. -/
theorem CH2OStoreTyped.mem {K : Arch} {σ : CH2OStore} (h : CH2OStoreTyped K σ)
    {o : Option ℤ} (ho : o ∈ σ) : ∃ z, o = some z ∧ K.inRange z :=
  h o ho

/-- Construct `CH2OStoreTyped` pointwise. -/
theorem CH2OStoreTyped.of_forall {K : Arch} {σ : CH2OStore}
    (h : ∀ o ∈ σ, ∃ z, o = some z ∧ K.inRange z) : CH2OStoreTyped K σ :=
  h

/-- Predicate characterizing unary operators supported by `ch2o_cbsem` (`unop_ok`,
`main.tex:635`). -/
inductive UnopOk : CUnOp → Prop where
  | neg : UnopOk .neg
  | not : UnopOk .not

/-- Predicate characterizing binary operators supported by `ch2o_cbsem` (`binop_ok`,
`main.tex:635`). -/
inductive BinopOk : CBinOp → Prop where
  | add : BinopOk .add
  | sub : BinopOk .sub
  | mul : BinopOk .mul
  | div : BinopOk .div
  | mod : BinopOk .mod
  | eq : BinopOk .eq
  | ne : BinopOk .ne
  | lt : BinopOk .lt
  | le : BinopOk .le
  | gt : BinopOk .gt
  | ge : BinopOk .ge

/-- Inductive expression evaluation relation `ch2o_cbsem.eval` for the supported subset of
CH2O Core C expressions (`def:ch2o_cbsem.eval`, `main.tex:612-636`). -/
inductive CH2OEval (K : Arch) (σ : CH2OStore) : CExpr → ℤ → Prop where
  | val {z : ℤ} :
      K.inRange z → CH2OEval K σ (.eVal (.vInt z)) z
  | var {n : ℕ} {z : ℤ} :
      σ[n]? = some (some z) → K.inRange z → CH2OEval K σ (.eLoad (.eVar n)) z
  | unOp {op : CUnOp} {e : CExpr} {z r : ℤ} :
      UnopOk op → CH2OEval K σ e z → evalCUnOp K op z = some r →
      CH2OEval K σ (.eUnOp op e) r
  | binOp {op : CBinOp} {e1 e2 : CExpr} {z1 z2 r : ℤ} :
      BinopOk op → CH2OEval K σ e1 z1 → CH2OEval K σ e2 z2 →
      evalCBinOp K op z1 z2 = some r →
      CH2OEval K σ (.eBinOp op e1 e2) r

/-- Every expression evaluated by `CH2OEval` yields an in-range integer. -/
theorem CH2OEval.inRange {K : Arch} {σ : CH2OStore} {e : CExpr} {z : ℤ}
    (h : CH2OEval K σ e z) : K.inRange z := by
  induction h with
  | val hr => exact hr
  | var _ hr => exact hr
  | unOp _ _ hr => exact evalCUnOp_inRange hr
  | binOp _ _ _ hr => exact evalCBinOp_inRange hr

/-- Lifting `CH2OEval` across a newly pushed local variable by shifting de Bruijn indices by `1`. -/
theorem CH2OEval.shift_cons {K : Arch} {σ : CH2OStore} {e : CExpr} {z : ℤ}
    (h : CH2OEval K σ e z) (o : Option ℤ) : CH2OEval K (o :: σ) (e.shift 0) z := by
  induction h with
  | val hr => simpa using CH2OEval.val hr
  | var hn hr =>
    simp only [CExpr.shift_eLoad, CExpr.shift_eVar, Nat.zero_le, ↓reduceIte]
    exact CH2OEval.var (by simpa using hn) hr
  | unOp hok _ hr ih =>
    simp only [CExpr.shift_eUnOp]
    exact CH2OEval.unOp hok ih hr
  | binOp hok _ _ hr ih1 ih2 =>
    simp only [CExpr.shift_eBinOp]
    exact CH2OEval.binOp hok ih1 ih2 hr

/-- Consistency between `CH2OEval` on a CH2O big-step store and `evalRVal` on any heap
satisfying `assertStack σ`. -/
theorem CH2OEval.evalRVal_of_assertStack {K : Arch} {σ : CH2OStore} {e : CExpr} {z : ℤ}
    (he : CH2OEval K σ e z) {ρ : Stack} {m : Mem} (hstk : assertStack σ ρ m) :
    evalRVal K ρ m e = some z := by
  induction he with
  | val hr =>
    simp [hr]
  | var hn hr =>
    obtain ⟨a, hρa, hma⟩ := assertStack_lookup hstk hn
    simp only [evalRVal_eLoad_eVar, hρa, hma, optIntToVal_some, hr, ↓reduceIte]
  | unOp _ _ hr ih =>
    simp only [evalRVal_eUnOp, ih, hr]
  | binOp _ _ _ hr ih1 ih2 =>
    simp only [evalRVal_eBinOp, ih1, ih2, hr]

/-! ### Terminating and Diverging Big-Step Semantics (`def:ch2o_cbsem.exec_stmt`, `execinf_stmt`) -/

/-- Outcome of a terminating CH2O Core C big-step statement execution (`ONormal`, `OReturn`,
`OThrow`; `main.tex:643-647`). -/
inductive CH2OOutcome : Type where
  | normal : CH2OStore → CH2OOutcome
  | ret : ℤ → CH2OOutcome
  | throw : ℕ → CH2OStore → CH2OOutcome
  deriving DecidableEq, Repr

/-- Terminating big-step relation `ch2o_cbsem.exec_stmt` (`def:ch2o_cbsem.exec_stmt`,
`main.tex:640-655`). -/
inductive CH2OExecStmt (K : Arch) : CStmt → CH2OStore → CH2OOutcome → Prop where
  | skip {σ : CH2OStore} :
      CH2OExecStmt K .sSkip σ (.normal σ)
  | assign {n : ℕ} {e : CExpr} {σ : CH2OStore} {z : ℤ} :
      n < σ.length → CH2OEval K σ e z →
      CH2OExecStmt K (.sDo (.eAssign (.eVar n) e)) σ (.normal (σ.set n (some z)))
  | throw {d : ℕ} {σ : CH2OStore} :
      CH2OExecStmt K (.sThrow d) σ (.throw d σ)
  | ret {e : CExpr} {σ : CH2OStore} {z : ℤ} :
      CH2OEval K σ e z →
      CH2OExecStmt K (.sReturn (some e)) σ (.ret z)
  | compNormal {s1 s2 : CStmt} {σ σ1 : CH2OStore} {out : CH2OOutcome} :
      CH2OExecStmt K s1 σ (.normal σ1) →
      CH2OExecStmt K s2 σ1 out →
      CH2OExecStmt K (.sComp s1 s2) σ out
  | compRet {s1 s2 : CStmt} {σ : CH2OStore} {v : ℤ} :
      CH2OExecStmt K s1 σ (.ret v) →
      CH2OExecStmt K (.sComp s1 s2) σ (.ret v)
  | compThrow {s1 s2 : CStmt} {σ σ1 : CH2OStore} {d : ℕ} :
      CH2OExecStmt K s1 σ (.throw d σ1) →
      CH2OExecStmt K (.sComp s1 s2) σ (.throw d σ1)
  | ifTrue {e : CExpr} {s1 s2 : CStmt} {σ : CH2OStore} {z : ℤ} {out : CH2OOutcome} :
      CH2OEval K σ e z → z ≠ 0 →
      CH2OExecStmt K s1 σ out →
      CH2OExecStmt K (.sIf e s1 s2) σ out
  | ifFalse {e : CExpr} {s1 s2 : CStmt} {σ : CH2OStore} {out : CH2OOutcome} :
      CH2OEval K σ e 0 →
      CH2OExecStmt K s2 σ out →
      CH2OExecStmt K (.sIf e s1 s2) σ out
  | loopNormal {s : CStmt} {σ σ1 : CH2OStore} {out : CH2OOutcome} :
      CH2OExecStmt K s σ (.normal σ1) →
      CH2OExecStmt K (.sLoop s) σ1 out →
      CH2OExecStmt K (.sLoop s) σ out
  | loopRet {s : CStmt} {σ : CH2OStore} {v : ℤ} :
      CH2OExecStmt K s σ (.ret v) →
      CH2OExecStmt K (.sLoop s) σ (.ret v)
  | loopThrow {s : CStmt} {σ σ1 : CH2OStore} {d : ℕ} :
      CH2OExecStmt K s σ (.throw d σ1) →
      CH2OExecStmt K (.sLoop s) σ (.throw d σ1)
  | catchNormal {s : CStmt} {σ σ1 : CH2OStore} :
      CH2OExecStmt K s σ (.normal σ1) →
      CH2OExecStmt K (.sCatch s) σ (.normal σ1)
  | catchRet {s : CStmt} {σ : CH2OStore} {v : ℤ} :
      CH2OExecStmt K s σ (.ret v) →
      CH2OExecStmt K (.sCatch s) σ (.ret v)
  | catchThrowZero {s : CStmt} {σ σ1 : CH2OStore} :
      CH2OExecStmt K s σ (.throw 0 σ1) →
      CH2OExecStmt K (.sCatch s) σ (.normal σ1)
  | catchThrowSucc {s : CStmt} {σ σ1 : CH2OStore} {d : ℕ} :
      CH2OExecStmt K s σ (.throw (d + 1) σ1) →
      CH2OExecStmt K (.sCatch s) σ (.throw d σ1)
  | localNormal {s : CStmt} {σ σ' : CH2OStore} {o : Option ℤ} :
      CH2OExecStmt K s (none :: σ) (.normal (o :: σ')) →
      CH2OExecStmt K (.sLocal .int s) σ (.normal σ')
  | localRet {s : CStmt} {σ : CH2OStore} {v : ℤ} :
      CH2OExecStmt K s (none :: σ) (.ret v) →
      CH2OExecStmt K (.sLocal .int s) σ (.ret v)
  | localThrow {s : CStmt} {σ σ' : CH2OStore} {o : Option ℤ} {d : ℕ} :
      CH2OExecStmt K s (none :: σ) (.throw d (o :: σ')) →
      CH2OExecStmt K (.sLocal .int s) σ (.throw d σ')

/-- Terminating CH2O big-step execution preserves the length of the local store on normal and
throwing exits. -/
theorem CH2OExecStmt.length_eq {K : Arch} {s : CStmt} {σ : CH2OStore} {out : CH2OOutcome}
    (h : CH2OExecStmt K s σ out) :
    (∀ σ', out = .normal σ' → σ'.length = σ.length) ∧
    (∀ d σ', out = .throw d σ' → σ'.length = σ.length) := by
  induction h with
  | skip =>
    exact ⟨fun _ heq => by cases heq; rfl, fun _ _ heq => by cases heq⟩
  | assign _ _ =>
    exact ⟨fun _ heq => by cases heq; exact List.length_set, fun _ _ h => by cases h⟩
  | throw =>
    exact ⟨fun _ heq => (by cases heq), fun _ _ heq => by cases heq; rfl⟩
  | ret _ =>
    exact ⟨fun _ heq => (by cases heq), fun _ _ heq => by cases heq⟩
  | compNormal _ _ ih1 ih2 =>
    have h1 := ih1.1 _ rfl
    exact ⟨fun σ' heq => (ih2.1 σ' heq).trans h1, fun d σ' heq => (ih2.2 d σ' heq).trans h1⟩
  | compRet _ _ =>
    exact ⟨fun _ heq => (by cases heq), fun _ _ heq => by cases heq⟩
  | compThrow _ ih =>
    exact ⟨fun _ heq => (by cases heq), fun _ _ heq => by cases heq; exact ih.2 _ _ rfl⟩
  | ifTrue _ _ _ ih => exact ih
  | ifFalse _ _ ih => exact ih
  | loopNormal _ _ ih1 ih2 =>
    have h1 := ih1.1 _ rfl
    exact ⟨fun σ' heq => (ih2.1 σ' heq).trans h1, fun d σ' heq => (ih2.2 d σ' heq).trans h1⟩
  | loopRet _ _ =>
    exact ⟨fun _ heq => (by cases heq), fun _ _ heq => by cases heq⟩
  | loopThrow _ ih =>
    exact ⟨fun _ heq => (by cases heq), fun _ _ heq => by cases heq; exact ih.2 _ _ rfl⟩
  | catchNormal _ ih =>
    exact ⟨fun _ heq => by cases heq; exact ih.1 _ rfl, fun _ _ h => by cases h⟩
  | catchRet _ _ =>
    exact ⟨fun _ heq => (by cases heq), fun _ _ heq => by cases heq⟩
  | catchThrowZero _ ih =>
    exact ⟨fun _ heq => by cases heq; exact ih.2 _ _ rfl, fun _ _ h => by cases h⟩
  | catchThrowSucc _ ih =>
    exact ⟨fun _ h => (by cases h), fun _ _ heq => by cases heq; exact ih.2 _ _ rfl⟩
  | localNormal _ ih =>
    refine ⟨fun σ' heq => ?_, fun _ _ h => by cases h⟩
    cases heq
    have h1 := ih.1 _ rfl
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1
    exact h1
  | localRet _ _ =>
    exact ⟨fun _ heq => (by cases heq), fun _ _ heq => by cases heq⟩
  | localThrow _ ih =>
    refine ⟨fun _ h => (by cases h), fun d σ' heq => ?_⟩
    cases heq
    have h1 := ih.2 _ _ rfl
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1
    exact h1

/-- One-step monotone generator for coinductive diverging execution in `ch2o_cbsem`. -/
inductive CH2OExecInfStep (K : Arch) (R : CStmt → CH2OStore → Prop) :
    CStmt → CH2OStore → Prop where
  | compLeft {s1 s2 : CStmt} {σ : CH2OStore} :
      R s1 σ → CH2OExecInfStep K R (.sComp s1 s2) σ
  | compRight {s1 s2 : CStmt} {σ σ1 : CH2OStore} :
      CH2OExecStmt K s1 σ (.normal σ1) → R s2 σ1 →
      CH2OExecInfStep K R (.sComp s1 s2) σ
  | ifTrue {e : CExpr} {s1 s2 : CStmt} {σ : CH2OStore} {z : ℤ} :
      CH2OEval K σ e z → z ≠ 0 → R s1 σ →
      CH2OExecInfStep K R (.sIf e s1 s2) σ
  | ifFalse {e : CExpr} {s1 s2 : CStmt} {σ : CH2OStore} :
      CH2OEval K σ e 0 → R s2 σ →
      CH2OExecInfStep K R (.sIf e s1 s2) σ
  | loopBody {s : CStmt} {σ : CH2OStore} :
      R s σ → CH2OExecInfStep K R (.sLoop s) σ
  | loopIter {s : CStmt} {σ σ1 : CH2OStore} :
      CH2OExecStmt K s σ (.normal σ1) → R (.sLoop s) σ1 →
      CH2OExecInfStep K R (.sLoop s) σ
  | catchBody {s : CStmt} {σ : CH2OStore} :
      R s σ → CH2OExecInfStep K R (.sCatch s) σ
  | localBody {s : CStmt} {σ : CH2OStore} :
      R s (none :: σ) → CH2OExecInfStep K R (.sLocal .int s) σ

/-- Monotonicity of `CH2OExecInfStep` as an order homomorphism. -/
def ch2oExecInfHom (K : Arch) :
    (CStmt → CH2OStore → Prop) →o (CStmt → CH2OStore → Prop) where
  toFun := CH2OExecInfStep K
  monotone' := by
    intro R1 R2 hle s σ h
    cases h with
    | compLeft hr => exact .compLeft (hle _ _ hr)
    | compRight hs hr => exact .compRight hs (hle _ _ hr)
    | ifTrue he hz hr => exact .ifTrue he hz (hle _ _ hr)
    | ifFalse he hr => exact .ifFalse he (hle _ _ hr)
    | loopBody hr => exact .loopBody (hle _ _ hr)
    | loopIter hs hr => exact .loopIter hs (hle _ _ hr)
    | catchBody hr => exact .catchBody (hle _ _ hr)
    | localBody hr => exact .localBody (hle _ _ hr)

/-- Coinductive diverging big-step relation `ch2o_cbsem.execinf_stmt` defined as the greatest
fixed point of `ch2oExecInfHom K` (`def:ch2o_cbsem.execinf_stmt`, `main.tex:657-666`). -/
def CH2OExecInfStmt (K : Arch) : CStmt → CH2OStore → Prop :=
  OrderHom.gfp (ch2oExecInfHom K)

/-- Coinduction principle for `CH2OExecInfStmt`. -/
theorem CH2OExecInfStmt.coind {K : Arch} {R : CStmt → CH2OStore → Prop}
    (hstep : ∀ s σ, R s σ → CH2OExecInfStep K R s σ) {s : CStmt} {σ : CH2OStore}
    (hr : R s σ) : CH2OExecInfStmt K s σ :=
  OrderHom.le_gfp (ch2oExecInfHom K) (fun s' σ' h => hstep s' σ' h) s σ hr

/-- Unfolding lemma for `CH2OExecInfStmt`. -/
theorem CH2OExecInfStmt.unfold {K : Arch} {s : CStmt} {σ : CH2OStore}
    (h : CH2OExecInfStmt K s σ) : CH2OExecInfStep K (CH2OExecInfStmt K) s σ := by
  have hfix : CH2OExecInfStep K (CH2OExecInfStmt K) = CH2OExecInfStmt K :=
    OrderHom.map_gfp (ch2oExecInfHom K)
  simpa [hfix] using h

/-- Folding lemma for `CH2OExecInfStmt`. -/
theorem CH2OExecInfStmt.fold {K : Arch} {s : CStmt} {σ : CH2OStore}
    (h : CH2OExecInfStep K (CH2OExecInfStmt K) s σ) : CH2OExecInfStmt K s σ := by
  have hfix : CH2OExecInfStep K (CH2OExecInfStmt K) = CH2OExecInfStmt K :=
    OrderHom.map_gfp (ch2oExecInfHom K)
  simpa [hfix] using h

/-! ### CH2O Big-Step Correctness Predicates (`def:ch2o_cbsem.exec_func_correct`) -/

/-- Correctness of a CH2O Core C function with `n` parameters in `ch2o_cbsem`
(`def:ch2o_cbsem.exec_func_correct`, `main.tex:668-678`). -/
def ch2oCbsemExecFuncCorrect (K : Arch) (n : ℕ) (s : CStmt) : Prop :=
  ∀ σ : CH2OStore, σ.length = n → CH2OStoreTyped K σ →
    (∃ v, CH2OExecStmt K s σ (.ret v)) ∨ CH2OExecInfStmt K s σ

/-- Construct `ch2oCbsemExecFuncCorrect`. -/
theorem ch2oCbsemExecFuncCorrect.of_forall {K : Arch} {n : ℕ} {s : CStmt}
    (h : ∀ σ : CH2OStore, σ.length = n → CH2OStoreTyped K σ →
      (∃ v, CH2OExecStmt K s σ (.ret v)) ∨ CH2OExecInfStmt K s σ) :
    ch2oCbsemExecFuncCorrect K n s :=
  h

/-- Apply `ch2oCbsemExecFuncCorrect`. -/
theorem ch2oCbsemExecFuncCorrect.apply {K : Arch} {n : ℕ} {s : CStmt}
    (h : ch2oCbsemExecFuncCorrect K n s) {σ : CH2OStore} (hlen : σ.length = n)
    (htyp : CH2OStoreTyped K σ) :
    (∃ v, CH2OExecStmt K s σ (.ret v)) ∨ CH2OExecInfStmt K s σ :=
  h σ hlen htyp

/-- Correctness of a CH2O Core C program (`main` with 0 parameters) in `ch2o_cbsem`
(`def:ch2o_cbsem.exec_prog_correct`, `main.tex:680-689`). -/
def ch2oCbsemExecProgCorrect (K : Arch) (s : CStmt) : Prop :=
  ch2oCbsemExecFuncCorrect K 0 s

/-- Equivalence between `ch2oCbsemExecProgCorrect` and 0-parameter `ch2oCbsemExecFuncCorrect`. -/
theorem ch2oCbsemExecProgCorrect_eq_func (K : Arch) (s : CStmt) :
    ch2oCbsemExecProgCorrect K s ↔ ch2oCbsemExecFuncCorrect K 0 s := by
  rfl

end Papers.arxiv_2308_15567
