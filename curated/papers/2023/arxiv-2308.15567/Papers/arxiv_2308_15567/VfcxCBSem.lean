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
public import Papers.arxiv_2308_15567.Vfcx
import Mathlib.Data.Finset.Insert

/-!
# VeriFast Cx Combined Big-Step Semantics (`cbsem`) and Symbolic Execution Soundness

This module formalizes Section 3.3 of Stefan Wils and Bart Jacobs, *"Certifying C program
correctness with respect to CH2O with VeriFast"* (`arXiv:2308.15567`).

## Main definitions

- `VfcxOutcome`: terminating execution outcome (`normal` or `ret z`).
- `VfcxExecStmt`: inductive terminating big-step semantics (`def:vfcx_cbsem.exec_stmt`,
  `main.tex:506-516`).
- `VfcxExecInfStmt`: coinductive diverging big-step semantics defined via `OrderHom.gfp`
  (`def:vfcx_cbsem.execinf_stmt`, `main.tex:518-529`).
- `vfcxCbsemExecFuncCorrect`, `vfcxCbsemExecProgCorrect`: function and program correctness in
  `cbsem` (`def:vfcx_cbsem.exec_func_correct`, `def:vfcx_cbsem.exec_prog_correct`,
  `main.tex:531-561`).

## Main results

- `vfcx_symexec_exec_func_sound`: soundness of symbolic execution of a function with respect
  to `cbsem` (`thm:vfcx_symexec__vfcx_cbsem.exec_func_sound`, `main.tex:565-575`).
- `vfcx_symexec_exec_prog_sound`: soundness of symbolic execution of a program with respect
  to `cbsem` (`thm:vfcx_symexec__vfcx_cbsem.exec_prog_sound`, `main.tex:577-586`).
- `simplifyVfStmt_exec_iff` and `simplifyVfStmt_execInf_iff`: semantic equivalence of AST
  simplification (`simplify_vf_stmt`, `main.tex:327`).
-/

public section

namespace Papers.arxiv_2308_15567

/-! ### Terminating Big-Step Semantics (`def:vfcx_cbsem.exec_stmt`) -/

/-- Outcome of a terminating VeriFast Cx statement execution (`OutcomeNormal` / `OutcomeReturn z`,
`main.tex:509`). -/
inductive VfcxOutcome : Type where
  | normal : VfcxOutcome
  | ret : ℤ → VfcxOutcome
  deriving DecidableEq, Repr

/-- Terminating big-step relation `vfcx_cbsem.exec_stmt` (`def:vfcx_cbsem.exec_stmt`,
`main.tex:506-516`). -/
inductive VfcxExecStmt (K : Arch) : VfcxStmt → VfcxStore → VfcxStore → VfcxOutcome → Prop where
  | skip {σ : VfcxStore} :
      VfcxExecStmt K .sSkip σ σ .normal
  | seqNormal {s1 s2 : VfcxStmt} {σ σ1 σ2 : VfcxStore} {out : VfcxOutcome} :
      VfcxExecStmt K s1 σ σ1 .normal →
      VfcxExecStmt K s2 σ1 σ2 out →
      VfcxExecStmt K (.sSeq s1 s2) σ σ2 out
  | seqRet {s1 s2 : VfcxStmt} {σ σ1 : VfcxStore} {z : ℤ} :
      VfcxExecStmt K s1 σ σ1 (.ret z) →
      VfcxExecStmt K (.sSeq s1 s2) σ σ1 (.ret z)
  | letNormal {x : String} {e : VfcxExpr} {body : VfcxStmt} {σ σ' : VfcxStore} {z : ℤ} :
      x ∉ σ.dom →
      vfcxEvalInt K σ e = some z →
      VfcxExecStmt K body (σ.insert x z) σ' .normal →
      VfcxExecStmt K (.sLet x e body) σ (σ'.delete x) .normal
  | letRet {x : String} {e : VfcxExpr} {body : VfcxStmt} {σ σ' : VfcxStore} {z v : ℤ} :
      x ∉ σ.dom →
      vfcxEvalInt K σ e = some z →
      VfcxExecStmt K body (σ.insert x z) σ' (.ret v) →
      VfcxExecStmt K (.sLet x e body) σ (σ'.delete x) (.ret v)
  | assign {x : String} {e : VfcxExpr} {σ : VfcxStore} {z : ℤ} :
      x ∈ σ.dom →
      vfcxEvalInt K σ e = some z →
      VfcxExecStmt K (.sAssign x e) σ (σ.insert x z) .normal
  | ifTrue {cond : VfcxExpr} {s1 s2 : VfcxStmt} {σ σ' : VfcxStore} {out : VfcxOutcome} :
      vfcxEvalBool K σ cond = some true →
      VfcxExecStmt K s1 σ σ' out →
      VfcxExecStmt K (.sIf cond s1 s2) σ σ' out
  | ifFalse {cond : VfcxExpr} {s1 s2 : VfcxStmt} {σ σ' : VfcxStore} {out : VfcxOutcome} :
      vfcxEvalBool K σ cond = some false →
      VfcxExecStmt K s2 σ σ' out →
      VfcxExecStmt K (.sIf cond s1 s2) σ σ' out
  | whileFalse {cond inv : VfcxExpr} {body : VfcxStmt} {σ : VfcxStore} :
      vfcxEvalBool K σ cond = some false →
      VfcxExecStmt K (.sWhile cond inv body) σ σ .normal
  | whileTrueNormal {cond inv : VfcxExpr} {body : VfcxStmt} {σ σ1 σ2 : VfcxStore}
      {out : VfcxOutcome} :
      vfcxEvalBool K σ cond = some true →
      VfcxExecStmt K body σ σ1 .normal →
      VfcxExecStmt K (.sWhile cond inv body) σ1 σ2 out →
      VfcxExecStmt K (.sWhile cond inv body) σ σ2 out
  | whileTrueRet {cond inv : VfcxExpr} {body : VfcxStmt} {σ σ1 : VfcxStore} {z : ℤ} :
      vfcxEvalBool K σ cond = some true →
      VfcxExecStmt K body σ σ1 (.ret z) →
      VfcxExecStmt K (.sWhile cond inv body) σ σ1 (.ret z)
  | ret {e : VfcxExpr} {σ : VfcxStore} {z : ℤ} :
      vfcxEvalInt K σ e = some z →
      VfcxExecStmt K (.sReturn e) σ σ (.ret z)

/-! ### Coinductive Diverging Big-Step Semantics (`def:vfcx_cbsem.execinf_stmt`) -/

/-- One-step monotone generator for coinductive diverging execution in VeriFast Cx. -/
inductive VfcxExecInfStep (K : Arch) (R : VfcxStmt → VfcxStore → Prop) :
    VfcxStmt → VfcxStore → Prop where
  | seqLeft {s1 s2 : VfcxStmt} {σ : VfcxStore} :
      R s1 σ → VfcxExecInfStep K R (.sSeq s1 s2) σ
  | seqRight {s1 s2 : VfcxStmt} {σ σ1 : VfcxStore} :
      VfcxExecStmt K s1 σ σ1 .normal → R s2 σ1 → VfcxExecInfStep K R (.sSeq s1 s2) σ
  | letBody {x : String} {e : VfcxExpr} {body : VfcxStmt} {σ : VfcxStore} {z : ℤ} :
      x ∉ σ.dom → vfcxEvalInt K σ e = some z → R body (σ.insert x z) →
      VfcxExecInfStep K R (.sLet x e body) σ
  | ifTrue {cond : VfcxExpr} {s1 s2 : VfcxStmt} {σ : VfcxStore} :
      vfcxEvalBool K σ cond = some true → R s1 σ → VfcxExecInfStep K R (.sIf cond s1 s2) σ
  | ifFalse {cond : VfcxExpr} {s1 s2 : VfcxStmt} {σ : VfcxStore} :
      vfcxEvalBool K σ cond = some false → R s2 σ → VfcxExecInfStep K R (.sIf cond s1 s2) σ
  | whileBody {cond inv : VfcxExpr} {body : VfcxStmt} {σ : VfcxStore} :
      vfcxEvalBool K σ cond = some true → R body σ →
      VfcxExecInfStep K R (.sWhile cond inv body) σ
  | whileLoop {cond inv : VfcxExpr} {body : VfcxStmt} {σ σ1 : VfcxStore} :
      vfcxEvalBool K σ cond = some true →
      VfcxExecStmt K body σ σ1 .normal →
      R (.sWhile cond inv body) σ1 →
      VfcxExecInfStep K R (.sWhile cond inv body) σ

/-- Monotonicity of `VfcxExecInfStep` as an order homomorphism on predicates. -/
def vfcxExecInfHom (K : Arch) :
    (VfcxStmt → VfcxStore → Prop) →o (VfcxStmt → VfcxStore → Prop) where
  toFun := VfcxExecInfStep K
  monotone' := by
    intro R1 R2 hle s σ h
    cases h with
    | seqLeft hr => exact .seqLeft (hle _ _ hr)
    | seqRight hs hr => exact .seqRight hs (hle _ _ hr)
    | letBody hx he hr => exact .letBody hx he (hle _ _ hr)
    | ifTrue hc hr => exact .ifTrue hc (hle _ _ hr)
    | ifFalse hc hr => exact .ifFalse hc (hle _ _ hr)
    | whileBody hc hr => exact .whileBody hc (hle _ _ hr)
    | whileLoop hc hb hr => exact .whileLoop hc hb (hle _ _ hr)

/-- Coinductive diverging big-step relation `vfcx_cbsem.execinf_stmt` defined as the greatest
fixed point of `vfcxExecInfHom K` (`def:vfcx_cbsem.execinf_stmt`, `main.tex:518-529`). -/
def VfcxExecInfStmt (K : Arch) : VfcxStmt → VfcxStore → Prop :=
  OrderHom.gfp (vfcxExecInfHom K)

/-- Coinduction principle for `VfcxExecInfStmt`. -/
theorem VfcxExecInfStmt.coind {K : Arch} {R : VfcxStmt → VfcxStore → Prop}
    (hstep : ∀ s σ, R s σ → VfcxExecInfStep K R s σ) {s : VfcxStmt} {σ : VfcxStore}
    (hr : R s σ) : VfcxExecInfStmt K s σ :=
  OrderHom.le_gfp (vfcxExecInfHom K) (fun s' σ' h => hstep s' σ' h) s σ hr

/-- Unfolding lemma for `VfcxExecInfStmt`. -/
theorem VfcxExecInfStmt.unfold {K : Arch} {s : VfcxStmt} {σ : VfcxStore}
    (h : VfcxExecInfStmt K s σ) : VfcxExecInfStep K (VfcxExecInfStmt K) s σ := by
  have hfix : VfcxExecInfStep K (VfcxExecInfStmt K) = VfcxExecInfStmt K :=
    OrderHom.map_gfp (vfcxExecInfHom K)
  simpa [hfix] using h

/-- Folding lemma for `VfcxExecInfStmt`. -/
theorem VfcxExecInfStmt.fold {K : Arch} {s : VfcxStmt} {σ : VfcxStore}
    (h : VfcxExecInfStep K (VfcxExecInfStmt K) s σ) : VfcxExecInfStmt K s σ := by
  have hfix : VfcxExecInfStep K (VfcxExecInfStmt K) = VfcxExecInfStmt K :=
    OrderHom.map_gfp (vfcxExecInfHom K)
  simpa [hfix] using h

/-! ### Correctness in `cbsem` (`def:vfcx_cbsem.exec_func_correct`, `exec_prog_correct`) -/

/-- Correctness of a VeriFast Cx function in `cbsem` (`def:vfcx_cbsem.exec_func_correct`,
`main.tex:531-551`). -/
def vfcxCbsemExecFuncCorrect (K : Arch) (xs : Finset String)
    (p : VfcxExpr) (s : VfcxStmt) (q : VfcxExpr) : Prop :=
  ∀ σ : VfcxStore,
    σ.wb K →
    VfcxStore.storeEquivMod xs VfcxStore.empty σ →
    xs ⊆ σ.dom →
    vfcxEvalProp σ p →
    (∃ σ' v, VfcxExecStmt K s σ σ' (.ret v) ∧
      vfcxEvalProp (VfcxStore.empty.insert "result" v) q) ∨
    VfcxExecInfStmt K s σ

/-- Apply `vfcxCbsemExecFuncCorrect` to a well-bounded store satisfying the precondition. -/
theorem vfcxCbsemExecFuncCorrect.apply {K : Arch} {xs : Finset String}
    {p : VfcxExpr} {s : VfcxStmt} {q : VfcxExpr}
    (h : vfcxCbsemExecFuncCorrect K xs p s q) {σ : VfcxStore}
    (hwb : σ.wb K) (heqv : VfcxStore.storeEquivMod xs VfcxStore.empty σ)
    (hsub : xs ⊆ σ.dom) (hp : vfcxEvalProp σ p) :
    (∃ σ' v, VfcxExecStmt K s σ σ' (.ret v) ∧
      vfcxEvalProp (VfcxStore.empty.insert "result" v) q) ∨
    VfcxExecInfStmt K s σ :=
  h σ hwb heqv hsub hp

/-- Correctness of a VeriFast Cx program (`main` taking no arguments with precondition `true`;
`def:vfcx_cbsem.exec_prog_correct`, `main.tex:552-561`). -/
def vfcxCbsemExecProgCorrect (K : Arch) (s : VfcxStmt) (q : VfcxExpr) : Prop :=
  vfcxCbsemExecFuncCorrect K ∅ (.eBool true) s q

/-- Equivalence between `vfcxCbsemExecProgCorrect` and 0-argument `vfcxCbsemExecFuncCorrect`. -/
theorem vfcxCbsemExecProgCorrect_eq_func (K : Arch) (s : VfcxStmt) (q : VfcxExpr) :
    vfcxCbsemExecProgCorrect K s q ↔ vfcxCbsemExecFuncCorrect K ∅ (.eBool true) s q := by
  rfl

/-! ### Frame / Domain Preservation Lemmas and Soundness of Symbolic Execution -/

/-- Statement-level soundness of VeriFast symbolic execution with respect to `cbsem`:
a verified statement either terminates normally (preserving `wb`, domain, and unmodified
variables, and establishing `k`), terminates by returning an in-range value satisfying `q`,
or diverges coinductively. -/
theorem vfcx_symexec_stmt_sound (K : Arch) (q : VfcxExpr) (s : VfcxStmt) :
    ∀ (σ : VfcxStore) (k : VfcxStore → Prop),
      σ.wb K →
      vfcxSymExecStmt K q s σ k →
      (∃ σ', VfcxExecStmt K s σ σ' .normal ∧ σ'.wb K ∧ σ'.dom = σ.dom ∧
        (∀ y, y ∉ modVars s → σ'.lookup y = σ.lookup y) ∧ k σ') ∨
      (∃ σ' v, VfcxExecStmt K s σ σ' (.ret v) ∧ K.inRange v ∧
        vfcxEvalProp (VfcxStore.empty.insert "result" v) q) ∨
      VfcxExecInfStmt K s σ := by
  induction s with
  | sSkip =>
    intro σ k hwb hse
    rw [vfcxSymExecStmt_skip] at hse
    exact Or.inl ⟨σ, .skip, hwb, rfl, fun _ _ => rfl, hse⟩
  | sSeq s1 s2 ih1 ih2 =>
    intro σ k hwb hse
    rw [vfcxSymExecStmt_seq] at hse
    rcases ih1 σ _ hwb hse with
      ⟨σ1, hex1, hwb1, hdom1, hmod1, hse2⟩ | ⟨σ1, v, hex1, hv, hq⟩ | hinf1
    · rcases ih2 σ1 k hwb1 hse2 with
        ⟨σ2, hex2, hwb2, hdom2, hmod2, hk2⟩ | ⟨σ2, v, hex2, hv, hq⟩ | hinf2
      · refine Or.inl ⟨σ2, .seqNormal hex1 hex2, hwb2, hdom2.trans hdom1, ?_, hk2⟩
        intro y hy
        simp only [modVars_seq, List.mem_append, not_or] at hy
        exact (hmod2 y hy.2).trans (hmod1 y hy.1)
      · exact Or.inr (Or.inl ⟨σ2, v, .seqNormal hex1 hex2, hv, hq⟩)
      · exact Or.inr (Or.inr (.fold (.seqRight hex1 hinf2)))
    · exact Or.inr (Or.inl ⟨σ1, v, .seqRet hex1, hv, hq⟩)
    · exact Or.inr (Or.inr (.fold (.seqLeft hinf1)))
  | sLet x e body ih =>
    intro σ k hwb hse
    rw [vfcxSymExecStmt_let] at hse
    rcases hse with ⟨hx, z, he, hbody⟩
    have hz : K.inRange z := vfcxEvalInt_inRange he
    have hwb' : (σ.insert x z).wb K := VfcxStore.wb_insert hwb hz
    rcases ih (σ.insert x z) _ hwb' hbody with
      ⟨σ', hex', hwb', hdom', hmod', hk'⟩ | ⟨σ', v, hex', hv, hq⟩ | hinf
    · refine Or.inl ⟨σ'.delete x, .letNormal hx he hex', VfcxStore.wb_delete hwb', ?_, ?_, hk'⟩
      · rw [VfcxStore.dom_delete, hdom', VfcxStore.dom_insert, Finset.erase_insert hx]
      · intro y hy
        simp only [modVars_let, List.mem_filter, decide_eq_true_eq, not_and] at hy
        by_cases hyx : y = x
        · subst hyx
          have hnone : σ.lookup y = none := by
            by_contra hne; exact hx ((σ.mem_dom_iff y).mpr hne)
          simp [hnone]
        · have hynot : y ∉ modVars body := fun hmem => hy hmem hyx
          rw [VfcxStore.lookup_delete_of_ne _ hyx, hmod' y hynot,
            VfcxStore.lookup_insert_of_ne _ hyx]
    · exact Or.inr (Or.inl ⟨σ'.delete x, v, .letRet hx he hex', hv, hq⟩)
    · exact Or.inr (Or.inr (.fold (.letBody hx he hinf)))
  | sAssign x e =>
    intro σ k hwb hse
    rw [vfcxSymExecStmt_assign] at hse
    rcases hse with ⟨hx, z, he, hk⟩
    have hz : K.inRange z := vfcxEvalInt_inRange he
    refine Or.inl ⟨σ.insert x z, .assign hx he, VfcxStore.wb_insert hwb hz, ?_, ?_, hk⟩
    · rw [VfcxStore.dom_insert, Finset.insert_eq_of_mem hx]
    · intro y hy
      simp only [modVars_assign, List.mem_singleton] at hy
      exact VfcxStore.lookup_insert_of_ne σ hy z
  | sIf cond s1 s2 ih1 ih2 =>
    intro σ k hwb hse
    rw [vfcxSymExecStmt_if] at hse
    rcases hse with ⟨b, hb, h1, h2⟩
    cases b with
    | true =>
      rcases ih1 σ k hwb (h1 rfl) with
        ⟨σ', hex, hwb', hdom', hmod', hk'⟩ | ⟨σ', v, hex, hv, hq⟩ | hinf
      · refine Or.inl ⟨σ', .ifTrue hb hex, hwb', hdom', ?_, hk'⟩
        intro y hy
        simp only [modVars_if, List.mem_append, not_or] at hy
        exact hmod' y hy.1
      · exact Or.inr (Or.inl ⟨σ', v, .ifTrue hb hex, hv, hq⟩)
      · exact Or.inr (Or.inr (.fold (.ifTrue hb hinf)))
    | false =>
      rcases ih2 σ k hwb (h2 rfl) with
        ⟨σ', hex, hwb', hdom', hmod', hk'⟩ | ⟨σ', v, hex, hv, hq⟩ | hinf
      · refine Or.inl ⟨σ', .ifFalse hb hex, hwb', hdom', ?_, hk'⟩
        intro y hy
        simp only [modVars_if, List.mem_append, not_or] at hy
        exact hmod' y hy.2
      · exact Or.inr (Or.inl ⟨σ', v, .ifFalse hb hex, hv, hq⟩)
      · exact Or.inr (Or.inr (.fold (.ifFalse hb hinf)))
  | sWhile cond inv body ih =>
    intro σ k hwb hse
    rw [vfcxSymExecStmt_while] at hse
    rcases hse with ⟨hinv0, hloop⟩
    let Good : VfcxStore → Prop := fun τ =>
      τ.wb K ∧ τ.dom = σ.dom ∧ (∀ y, y ∉ modVars body → τ.lookup y = σ.lookup y) ∧
        vfcxEvalProp τ inv
    let TermGood : VfcxStore → Prop := fun τ =>
      (∃ τ', VfcxExecStmt K (.sWhile cond inv body) τ τ' .normal ∧ Good τ' ∧ k τ') ∨
      (∃ τ' v, VfcxExecStmt K (.sWhile cond inv body) τ τ' (.ret v) ∧ K.inRange v ∧
        vfcxEvalProp (VfcxStore.empty.insert "result" v) q)
    have hGood0 : Good σ := ⟨hwb, rfl, fun _ _ => rfl, hinv0⟩
    by_cases hterm : TermGood σ
    · rcases hterm with ⟨σ', hex, ⟨hwb', hdom', hmod', _⟩, hk'⟩ | ⟨σ', v, hex, hv, hq⟩
      · exact Or.inl ⟨σ', hex, hwb', hdom', by simpa [modVars_while] using hmod', hk'⟩
      · exact Or.inr (Or.inl ⟨σ', v, hex, hv, hq⟩)
    · right; right
      let R : VfcxStmt → VfcxStore → Prop := fun t τ =>
        (t = .sWhile cond inv body ∧ Good τ ∧ ¬ TermGood τ) ∨ VfcxExecInfStmt K t τ
      apply VfcxExecInfStmt.coind (R := R) ?_ (Or.inl ⟨rfl, hGood0, hterm⟩)
      intro t τ hR
      rcases hR with ⟨rfl, ⟨hwbτ, hdomτ, hmodτ, hinvτ⟩, hnt⟩ | hinf
      · have hbranch := forZsInDom_apply hloop hwbτ hdomτ hmodτ hinvτ
        rcases hbranch with ⟨b, hb, htrue, hfalse⟩
        cases b with
        | false =>
          exfalso
          exact hnt (Or.inl ⟨τ, .whileFalse hb, ⟨hwbτ, hdomτ, hmodτ, hinvτ⟩, hfalse rfl⟩)
        | true =>
          rcases ih τ _ hwbτ (htrue rfl) with
            ⟨τ', hexB, hwb', hdom', hmod', hinv'⟩ | ⟨τ', v, hexB, hv, hq⟩ | hinfB
          · have hGood' : Good τ' :=
              ⟨hwb', hdom'.trans hdomτ, fun y hy => (hmod' y hy).trans (hmodτ y hy), hinv'⟩
            have hnt' : ¬ TermGood τ' := by
              intro htg'
              apply hnt
              rcases htg' with ⟨τ'', hexW, hGood'', hk''⟩ | ⟨τ'', v, hexW, hv, hq⟩
              · exact Or.inl ⟨τ'', .whileTrueNormal hb hexB hexW, hGood'', hk''⟩
              · exact Or.inr ⟨τ'', v, .whileTrueNormal hb hexB hexW, hv, hq⟩
            exact .whileLoop hb hexB (Or.inl ⟨rfl, hGood', hnt'⟩)
          · exfalso
            exact hnt (Or.inr ⟨τ', v, .whileTrueRet hb hexB, hv, hq⟩)
          · exact .whileBody hb (Or.inr hinfB)
      · exact (vfcxExecInfHom K).monotone' (fun _ _ h => Or.inr h) t τ (VfcxExecInfStmt.unfold hinf)
  | sReturn e =>
    intro σ k _ hse
    rw [vfcxSymExecStmt_return] at hse
    rcases hse with ⟨z, he, hq⟩
    exact Or.inr (Or.inl ⟨σ, z, .ret he, vfcxEvalInt_inRange he, hq⟩)

/-- **Theorem (Soundness of symbolic execution of a function with respect to `cbsem`)**
(`thm:vfcx_symexec__vfcx_cbsem.exec_func_sound`, `main.tex:565-575`). -/
theorem vfcx_symexec_exec_func_sound (K : Arch) (xs : List String)
    (p : VfcxExpr) (s : VfcxStmt) (q : VfcxExpr)
    (hse : vfcxSymExecFuncCorrect K xs p s q) :
    vfcxCbsemExecFuncCorrect K xs.toFinset p s q := by
  intro σ hwb heqv hsub hp
  rw [vfcxSymExecFuncCorrect_iff] at hse
  have hstmt : vfcxSymExecStmt K q s σ fun _ => False := by
    have hprod := forZs_apply hse hwb
      (fun y hy => (heqv.apply (by simpa using hy)).symm)
      (fun y hy => hsub (by simpa using hy))
    exact hprod hp
  rcases vfcx_symexec_stmt_sound K q s σ (fun _ => False) hwb hstmt with
    ⟨_, _, _, _, _, hfalse⟩ | ⟨σ', v, hex, _, hq⟩ | hinf
  · exact False.elim hfalse
  · exact Or.inl ⟨σ', v, hex, hq⟩
  · exact Or.inr hinf

/-- **Theorem (Soundness of symbolic execution of a program with respect to `cbsem`)**
(`thm:vfcx_symexec__vfcx_cbsem.exec_prog_sound`, `main.tex:577-586`). -/
theorem vfcx_symexec_exec_prog_sound (K : Arch) (s : VfcxStmt) (q : VfcxExpr)
    (hse : vfcxSymExecProgCorrect K s q) :
    vfcxCbsemExecProgCorrect K s q := by
  rw [vfcxSymExecProgCorrect_eq_func] at hse
  simpa [vfcxCbsemExecProgCorrect] using
    vfcx_symexec_exec_func_sound K [] (.eBool true) s q hse

/-! ### Semantic Preservation of `simplifyVfStmt` (`main.tex:327`) -/

/-- Eliminating a trailing `sSkip` in `sSeq s sSkip` preserves terminating big-step execution. -/
theorem vfcxExecStmt_seq_skip_iff (K : Arch) (s : VfcxStmt) (σ σ' : VfcxStore)
    (out : VfcxOutcome) :
    VfcxExecStmt K (.sSeq s .sSkip) σ σ' out ↔ VfcxExecStmt K s σ σ' out := by
  constructor
  · intro h
    cases h with
    | seqNormal h1 h2 =>
      cases h2
      exact h1
    | seqRet h1 => exact h1
  · intro h
    cases out with
    | normal => exact .seqNormal h .skip
    | ret z => exact .seqRet h

/-- `simplifyVfStmt` preserves terminating big-step execution (`main.tex:327`). -/
theorem simplifyVfStmt_exec_iff (K : Arch) (s : VfcxStmt) :
    ∀ σ σ' out, VfcxExecStmt K (simplifyVfStmt s) σ σ' out ↔ VfcxExecStmt K s σ σ' out := by
  induction s with
  | sSkip => intro _ _ _; rw [simplifyVfStmt_skip]
  | sAssign x e => intro _ _ _; rw [simplifyVfStmt_assign]
  | sReturn e => intro _ _ _; rw [simplifyVfStmt_return]
  | sLet x e body ih =>
    intro σ σ' out
    rw [simplifyVfStmt_let]
    constructor
    · intro h
      cases h with
      | letNormal hx he hb => exact .letNormal hx he ((ih _ _ _).mp hb)
      | letRet hx he hb => exact .letRet hx he ((ih _ _ _).mp hb)
    · intro h
      cases h with
      | letNormal hx he hb => exact .letNormal hx he ((ih _ _ _).mpr hb)
      | letRet hx he hb => exact .letRet hx he ((ih _ _ _).mpr hb)
  | sIf cond s1 s2 ih1 ih2 =>
    intro σ σ' out
    rw [simplifyVfStmt_if]
    constructor
    · intro h
      cases h with
      | ifTrue hc h1 => exact .ifTrue hc ((ih1 _ _ _).mp h1)
      | ifFalse hc h2 => exact .ifFalse hc ((ih2 _ _ _).mp h2)
    · intro h
      cases h with
      | ifTrue hc h1 => exact .ifTrue hc ((ih1 _ _ _).mpr h1)
      | ifFalse hc h2 => exact .ifFalse hc ((ih2 _ _ _).mpr h2)
  | sSeq s1 s2 ih1 ih2 =>
    intro σ σ' out
    rw [simplifyVfStmt_seq]
    cases hs2 : simplifyVfStmt s2 with
    | sSkip =>
      have hskip : ∀ τ τ' o, VfcxExecStmt K s2 τ τ' o ↔ VfcxExecStmt K .sSkip τ τ' o := by
        intro τ τ' o; rw [← ih2, hs2]
      constructor
      · intro h
        have h1 := (ih1 σ σ' out).mp h
        cases out with
        | normal => exact .seqNormal h1 ((hskip σ' σ' .normal).mpr .skip)
        | ret z => exact .seqRet h1
      · intro h
        cases h with
        | seqNormal h1 h2 =>
          have h2' := (hskip _ _ _).mp h2
          cases h2'
          exact (ih1 _ _ _).mpr h1
        | seqRet h1 => exact (ih1 _ _ _).mpr h1
    | sSeq _ _ | sLet _ _ _ | sAssign _ _ | sIf _ _ _ | sWhile _ _ _ | sReturn _ =>
      dsimp only
      constructor
      · intro h
        cases h with
        | seqNormal h1 h2 =>
          exact .seqNormal ((ih1 _ _ _).mp h1) ((ih2 _ _ _).mp (hs2 ▸ h2))
        | seqRet h1 => exact .seqRet ((ih1 _ _ _).mp h1)
      · intro h
        cases h with
        | seqNormal h1 h2 =>
          exact .seqNormal ((ih1 _ _ _).mpr h1) (hs2 ▸ (ih2 _ _ _).mpr h2)
        | seqRet h1 => exact .seqRet ((ih1 _ _ _).mpr h1)
  | sWhile cond inv body ih =>
    intro σ σ' out
    rw [simplifyVfStmt_while]
    constructor
    · intro h
      generalize hw : VfcxStmt.sWhile cond inv (simplifyVfStmt body) = w at h
      induction h with
      | whileFalse hc => cases hw; exact .whileFalse hc
      | whileTrueNormal hc hb _ _ ihw =>
        cases hw
        exact .whileTrueNormal hc ((ih _ _ _).mp hb) (ihw rfl)
      | whileTrueRet hc hb =>
        cases hw
        exact .whileTrueRet hc ((ih _ _ _).mp hb)
      | _ => cases hw
    · intro h
      generalize hw : VfcxStmt.sWhile cond inv body = w at h
      induction h with
      | whileFalse hc => cases hw; exact .whileFalse hc
      | whileTrueNormal hc hb _ _ ihw =>
        cases hw
        exact .whileTrueNormal hc ((ih _ _ _).mpr hb) (ihw rfl)
      | whileTrueRet hc hb =>
        cases hw
        exact .whileTrueRet hc ((ih _ _ _).mpr hb)
      | _ => cases hw

end Papers.arxiv_2308_15567
