module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Mommen, Bart Jacobs, "Verifying C++
   Dynamic Binding", arXiv:2306.02073, https://arxiv.org/abs/2306.02073. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02073.Logic

import Mathlib.Data.Multiset.AddSub
import Mathlib.Logic.Relation

/-!
# Soundness of the Separation Logic (Lemma 4 and Theorem 1)

This module proves the **Main Soundness Lemma** (Appendix D, `main.tex:1064-1081`) and
**Theorem 1 (Soundness)** (Section 3.6, `main.tex:554-557`) for Niels Mommen and Bart Jacobs,
*Verifying C++ Dynamic Binding* (`arXiv:2306.02073`).

The proof follows the coinduction-up-to-`DivGuarded` and allocation-stripping architecture:
1. Define the four-component non-termination invariant `RawS prog` corresponding to the four
   conjuncts of the Main Soundness Lemma, and its closure `RawSExt prog` under stripping pure
   allocation-token heaps (`IsAllocHeap`).
2. Prove `DivEquiv prog (RawSExt prog)` and `DivStripAlloc (RawSExt prog)` using equivariance of
   the Hoare calculus (`hoare*_renameId`), big-step semantics (`eval*_renameId`), and assertion
   satisfaction (`satisfies_renameId_iff`).
3. Prove by 4-way mutual structural induction on `HoareExpr`, `HoareCmd`, `HoareCtor`, and
   `HoareDtor` that every derivable triple is valid up to `DivGuarded prog (RawSExt prog)`
   — using `hcontext_expr_divGuarded` / `hcontext_cmd_divGuarded` for `HContext`, `asnWeaken_sound`
   for `HConseq`, `sat_subst_mono` for `HFrame`, and transitive behavioral subtyping
   (`methodOverride_of_subClass` / `dtorOverride_of_subClass`) for `HDynamicDispatch` and `HDelete`.
4. Conclude `RawS prog ⊆ RawSExt prog ⊆ DivSet prog` by `le_divSet_of_le_divGuarded`, yielding
   Lemma 4 (`main_soundness_lemma`) and Theorem 1 (`soundness`).

## Main results

- `main_soundness_lemma`: Main Soundness Lemma (Appendix D, `main.tex:1064-1081`).
- `hoareExpr_sound`, `hoareCmd_sound`, `hoareCtor_sound`, `hoareDtor_sound`: semantic soundness
  of all four Hoare judgments (`ValidExpr`, `ValidCmd`, `ValidCtor`, `ValidDtor`).
- `soundness`: Theorem 1 (`main.tex:554-557`): a verified program's `main` command, executed from
  the empty heap `0`, either terminates or diverges.
-/

public section

namespace Papers.arxiv_2306_02073

/-! ### Coinductive Soundness Candidate `RawS` and Allocation-Stripped Closure `RawSExt` -/

/-- Four-component coinductive invariant of the Main Soundness Lemma (`main.tex:1064-1081`). -/
private def RawS (prog : Program) : Set DivGoal := { g |
  match g with
  | .expr h_tot e =>
      ∃ h h_f P Q, h_tot = h + h_f ∧ HoareExpr prog P e Q ∧ Satisfies prog h P ∧
        ¬ ∃ h' v, EvalExpr prog (h + h_f) e (h' + h_f) v ∧
            Satisfies prog h' (Q.subst varResult (.val v))
  | .cmd h_tot c =>
      ∃ h h_f P Q, h_tot = h + h_f ∧ HoareCmd prog P c Q ∧ Satisfies prog h P ∧
        ¬ ∃ h', EvalCmd prog (h + h_f) c (h' + h_f) ∧ Satisfies prog h' Q
  | .ctor h_tot o C args =>
      ∃ h h_f P Q, h_tot = h + h_f ∧ HoareCtor prog P o C args Q ∧ Satisfies prog h P ∧
        ¬ ∃ h', EvalCtor prog (h + h_f) o C args (h' + h_f) ∧ Satisfies prog h' Q
  | .dtor h_tot o C =>
      ∃ h h_f P Q, h_tot = h + h_f ∧ HoareDtor prog P o C Q ∧ Satisfies prog h P ∧
        ¬ ∃ h', EvalDtor prog (h + h_f) o C (h' + h_f) ∧ Satisfies prog h' Q }

/-- Closure of `RawS prog` under stripping pure allocation-token heaps (`IsAllocHeap`). -/
private def RawSExt (prog : Program) : Set DivGoal :=
  { g | ∃ a, IsAllocHeap a ∧ g.addHeap a ∈ RawS prog }

private theorem rawS_subset_rawSExt {prog : Program} : RawS prog ⊆ RawSExt prog := by
  intro g hg
  refine ⟨0, (fun _ hr => by cases hr), ?_⟩
  cases g <;> simpa using hg

private theorem rawSExt_stripAlloc (prog : Program) : DivStripAlloc (RawSExt prog) := by
  intro a ha g ⟨b, hb, hmem⟩
  refine ⟨a + b, isAllocHeap_add ha hb, ?_⟩
  cases g <;> simpa [Multiset.add_assoc] using hmem

private theorem isAllocHeap_renameId {π : ℕ ≃ ℕ} {a : Heap} (ha : IsAllocHeap a) :
    IsAllocHeap (a.renameId π) := by
  intro r hr
  simp only [Heap.renameId_eq, Multiset.mem_map] at hr
  rcases hr with ⟨r', hr', rfl⟩
  obtain ⟨id, rfl⟩ := ha r' hr'
  exact ⟨π id, rfl⟩

private theorem subst_asn_renameId' (π : ℕ ≃ ℕ) (x : VarName) (ν : AVal) (P : Asn) :
    (P.subst x ν).renameId π = (P.renameId π).subst x (ν.renameId π) := by
  simp only [Asn.subst_eq_substEnv]
  rw [asn_renameId_substEnv]
  apply asn_substEnv_congr
  intro y; by_cases hy : y = x <;> simp [hy]

private theorem rawS_equiv (prog : Program) : DivEquiv prog (RawS prog) := by
  intro π hfix g hg
  have hfix' : FixesProg prog π.symm := fixesProg_symm hfix
  cases g with
  | expr h_tot e =>
      rcases hg with ⟨h, h_f, P, Q, rfl, hhoare, hsat, hnot⟩
      refine ⟨h.renameId π, h_f.renameId π, P.renameId π, Q.renameId π, by simp,
        hoareExpr_renameId hfix hhoare, (satisfies_renameId_iff hfix).mpr hsat, ?_⟩
      rintro ⟨h', v, hev, hq⟩
      have hev' := evalExpr_renameId hfix' hev
      simp only [Heap.renameId_add, Heap.renameId_symm, Expr.renameId_symm] at hev'
      have hq' := (satisfies_renameId_iff hfix').mpr hq
      rw [subst_asn_renameId'] at hq'
      simp only [Asn.renameId_symm, AVal.renameId_val] at hq'
      exact hnot ⟨h'.renameId π.symm, v.renameId π.symm, hev', hq'⟩
  | cmd h_tot c =>
      rcases hg with ⟨h, h_f, P, Q, rfl, hhoare, hsat, hnot⟩
      refine ⟨h.renameId π, h_f.renameId π, P.renameId π, Q.renameId π, by simp,
        hoareCmd_renameId hfix hhoare, (satisfies_renameId_iff hfix).mpr hsat, ?_⟩
      rintro ⟨h', hev, hq⟩
      have hev' := evalCmd_renameId hfix' hev
      simp only [Heap.renameId_add, Heap.renameId_symm, Cmd.renameId_symm] at hev'
      have hq' := (satisfies_renameId_iff hfix').mpr hq
      simp only [Asn.renameId_symm] at hq'
      exact hnot ⟨h'.renameId π.symm, hev', hq'⟩
  | ctor h_tot o C args =>
      rcases hg with ⟨h, h_f, P, Q, rfl, hhoare, hsat, hnot⟩
      refine ⟨h.renameId π, h_f.renameId π, P.renameId π, Q.renameId π, by simp,
        hoareCtor_renameId hfix hhoare, (satisfies_renameId_iff hfix).mpr hsat, ?_⟩
      rintro ⟨h', hev, hq⟩
      have hev' := evalCtor_renameId hfix' hev
      simp only [Heap.renameId_add, Heap.renameId_symm, ObjPtr.renameId_symm,
        List.map_map, Function.comp_def, Expr.renameId_symm, List.map_id'] at hev'
      have hq' := (satisfies_renameId_iff hfix').mpr hq
      simp only [Asn.renameId_symm] at hq'
      exact hnot ⟨h'.renameId π.symm, hev', hq'⟩
  | dtor h_tot o C =>
      rcases hg with ⟨h, h_f, P, Q, rfl, hhoare, hsat, hnot⟩
      refine ⟨h.renameId π, h_f.renameId π, P.renameId π, Q.renameId π, by simp,
        hoareDtor_renameId hfix hhoare, (satisfies_renameId_iff hfix).mpr hsat, ?_⟩
      rintro ⟨h', hev, hq⟩
      have hev' := evalDtor_renameId hfix' hev
      simp only [Heap.renameId_add, Heap.renameId_symm, ObjPtr.renameId_symm] at hev'
      have hq' := (satisfies_renameId_iff hfix').mpr hq
      simp only [Asn.renameId_symm] at hq'
      exact hnot ⟨h'.renameId π.symm, hev', hq'⟩

private theorem rawSExt_equiv (prog : Program) : DivEquiv prog (RawSExt prog) := by
  intro π hfix g ⟨a, ha, hmem⟩
  refine ⟨a.renameId π, isAllocHeap_renameId ha, ?_⟩
  have h1 := rawS_equiv prog hfix hmem
  cases g <;> simpa using h1

/-! ### Helper Lemmas for `HConsContext`, `OConstruct`, and `ODestruct` -/

private theorem divGuarded_expr_ne_val' {prog : Program} {X : Set DivGoal} {h : Heap} {e : Expr}
    (hd : DivGuarded prog X (.expr h e)) (w : Val) : e ≠ .val w :=
  fun heq => by rw [heq] at hd; exact divExprs_val_not_mem hd

private theorem split_vals_cons_eq_append' {vs : List Val} {e e' : Expr}
    {es es₁ es₂ : List Expr}
    (heq : vs.map .val ++ e :: es = es₁ ++ e' :: es₂)
    (hnotval : ∀ w, e' ≠ .val w) :
    (es₁ = vs.map .val ∧ e' = e ∧ es₂ = es) ∨
      ∃ es₁', es₁ = vs.map .val ++ e :: es₁' ∧ es = es₁' ++ e' :: es₂ := by
  induction vs generalizing es₁ with
  | nil =>
      simp only [List.map_nil, List.nil_append] at heq
      cases es₁ with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          exact .inl ⟨rfl, heq.1.symm, heq.2.symm⟩
      | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact .inr ⟨as, by simp [heq.1], heq.2⟩
  | cons v vs ih =>
      simp only [List.map_cons, List.cons_append] at heq
      cases es₁ with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          exact absurd heq.1.symm (hnotval v)
      | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases ih heq.2 with ⟨rfl, rfl, rfl⟩ | ⟨es₁', rfl, rfl⟩
          · exact .inl ⟨by simp [heq.1], rfl, rfl⟩
          · exact .inr ⟨es₁', by simp [heq.1], rfl⟩

/-- Soundness of `HConsContext` (`main.tex:1127-1135`) up to `DivGuarded prog X`. -/
private theorem hconsContext_divGuarded {prog : Program} {X : Set DivGoal}
    {P Q R : Asn} {o : ObjPtr} {C : ClassName} {vs : List Val} {e : Expr} {es : List Expr}
    (he : SemExprG prog X P e Q)
    (hK : ∀ v : Val,
      SemCtorG prog X (Q.subst varResult (.val v)) o C (vs.map .val ++ .val v :: es) R) :
    SemCtorG prog X P o C (vs.map .val ++ e :: es) R := by
  intro h h_f hp
  rcases he h h_f hp with hdiv | ⟨h₁, v, hev, hq⟩
  · exact .inl (.ctorArgs (es₁ := vs.map .val) rfl (evalExprs_vals vs) hdiv)
  · rcases hK v h₁ h_f hq with hdivC | ⟨h', hct, hr⟩
    · left
      cases hdivC with
      | ctorArgs hargs hevs hd0 =>
          rcases split_vals_cons_eq_append' hargs (divGuarded_expr_ne_val' hd0) with
            ⟨_, heq, _⟩ | ⟨es₁', rfl, rfl⟩
          · exact absurd heq (divGuarded_expr_ne_val' hd0 v)
          · obtain ⟨hmid, ws1, ws2, _, hev1, hev2⟩ := evalExprs_append.mp hevs
            obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
            subst ws1
            cases hev2 with
            | @cons _ _ _ _ _ v_val vs_rest hevw hevRest =>
                obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hevw
                have hevAll : EvalExprs prog (h + h_f) (vs.map .val ++ e :: es₁') _
                    (vs ++ v_val :: vs_rest) :=
                  evalExprs_append.mpr ⟨h + h_f, vs, v_val :: vs_rest, rfl,
                    evalExprs_vals vs, .cons hev hevRest⟩
                exact .ctorArgs (es₁ := vs.map .val ++ e :: es₁')
                  (by simp only [List.append_assoc, List.cons_append]; rfl) hevAll hd0
      | ctorBases hcls hname hargs hlen hdb =>
          obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp hargs
          obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
          subst ws1
          cases hev2 with
          | @cons _ _ _ _ _ v_val vs_rest hevw hevRest =>
              obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hevw
              refine .ctorBases hcls hname ?_ hlen hdb
              exact evalExprs_append.mpr ⟨h + h_f, vs, v_val :: vs_rest, rfl,
                evalExprs_vals vs, .cons hev hevRest⟩
      | ctorBody hcls hname hargs hlen hbases hdb =>
          obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp hargs
          obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
          subst ws1
          cases hev2 with
          | @cons _ _ _ _ _ v_val vs_rest hevw hevRest =>
              obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hevw
              refine .ctorBody hcls hname ?_ hlen hbases hdb
              exact evalExprs_append.mpr ⟨h + h_f, vs, v_val :: vs_rest, rfl,
                evalExprs_vals vs, .cons hev hevRest⟩
    · right
      cases hct with
      | construct hcls hname hargs hlen hbases hbody =>
          obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp hargs
          obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
          subst ws1
          cases hev2 with
          | @cons _ _ _ _ _ v_val vs_rest hevw hevRest =>
              obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hevw
              refine ⟨h', .construct hcls hname ?_ hlen hbases hbody, hr⟩
              exact evalExprs_append.mpr ⟨h + h_f, vs, v_val :: vs_rest, rfl,
                evalExprs_vals vs, .cons hev hevRest⟩

private theorem satisfies_dyn_self {prog : Program} {o : ObjPtr} {C : ClassName}
    (hval : ValidPtr prog o) (hst : o.staticType = C) :
    Satisfies prog (dtype prog o C) (.dyn (.lit (.val (.obj o))) (.lit (.cls C))) := by
  rw [satisfies_dyn]
  simp only [evalAExpr_lit]
  exact ⟨o, C, o, rfl, rfl, hval, Downcast.refl hst, le_rfl⟩

/-- Stepping along `CtorBasesCorrect` produces either `DivCtorBases` (guarded in `RawSExt`)
or an `EvalCtorBases` execution landing in `Pₙ`. -/
private theorem ctorBases_semG {prog : Program} {o : ObjPtr} {xs : List VarName} {vs : List Val}
    {P₀ Pₙ : Asn} {inits : List (ClassName × List Expr)}
    (hb : CtorBasesCorrect prog o xs vs P₀ inits Pₙ) :
    ∀ h h_f, Satisfies prog h P₀ →
      DivCtorBases prog (RawSExt prog) o xs vs (h + h_f) inits ∨
        ∃ hₙ, EvalCtorBases prog o xs vs (h + h_f) inits (hₙ + h_f) ∧ Satisfies prog hₙ Pₙ := by
  induction hb with
  | nil =>
      intro h h_f hp
      exact .inr ⟨h, .nil, hp⟩
  | @cons P₀ P₁ Pₙ B es rest hhead _ ih =>
      intro h h_f hp
      by_cases hterm :
          ∃ h', EvalCtor prog (h + h_f) (.sub o B) B
              (es.map (Expr.substThisArgs o xs vs)) (h' + h_f) ∧
            Satisfies prog h' (.sep P₁ (.dyn (.lit (.val (.obj (.sub o B)))) (.lit (.cls B))))
      · rcases hterm with ⟨h', hevB, hpostB⟩
        rw [satisfies_sep] at hpostB
        rcases hpostB with ⟨h₁, h_d, rfl, hp₁, hdyn⟩
        rw [satisfies_dyn] at hdyn
        simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq,
          AVal.cls.injEq] at hdyn
        rcases hdyn with ⟨o₁, C₁, _, rfl, rfl, _, _, hle⟩
        obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.mp hle
        have hsat₁ : Satisfies prog (h₁ + r) P₁ :=
          satisfies_mono_heap (Multiset.le_add_right h₁ r) hp₁
        have heq_post : (h₁ + (dtype prog (.sub o B) B + r)) + h_f =
            ((h₁ + r) + h_f) + dtype prog (.sub o B) B := by
          rw [Multiset.add_comm (dtype prog (.sub o B) B) r,
            ← Multiset.add_assoc h₁ r,
            Multiset.add_assoc (h₁ + r) (dtype prog (.sub o B) B) h_f,
            Multiset.add_comm (dtype prog (.sub o B) B) h_f,
            ← Multiset.add_assoc (h₁ + r) h_f]
        rw [heq_post] at hevB
        rcases ih (h₁ + r) h_f hsat₁ with hdivRest | ⟨hₙ, hevRest, hpₙ⟩
        · exact .inl (.tail hevB hdivRest)
        · exact .inr ⟨hₙ, .cons hevB hevRest, hpₙ⟩
      · exact .inl (.head (rawS_subset_rawSExt ⟨h, h_f, P₀, _, rfl, hhead, hp, hterm⟩))

/-- Direct soundness of `HoareCtor.construct` (used both in `HoareCtor.construct` and
`HoareExpr.new`, since all sub-calls are guarded in `RawSExt prog`). -/
private theorem hoareCtor_construct_semG {prog : Program} (hprog : ProgramCorrect prog)
    {o : ObjPtr} {C : ClassName} {cls : ClassDecl} {vs : List Val}
    (hcls : cls ∈ prog.classes) (hname : cls.name = C)
    (hval : ValidPtr prog o) (hst : o.staticType = C)
    (hlen : vs.length = cls.ctor.params.length) :
    SemCtorG prog (RawSExt prog)
      (cls.ctor.req.substArgs cls.ctor.params vs) o C (vs.map .val)
      (cls.ctor.ens.substThisArgs o cls.ctor.params vs) := by
  intro h h_f hp
  obtain ⟨Pₙ, hbases_ok, hbody_ok⟩ :=
    (hprog.2.1 cls hcls).1 o vs hval (hst.trans hname.symm) hlen
  rcases ctorBases_semG hbases_ok h h_f hp with hdivB | ⟨hₙ, hevB, hpₙ⟩
  · exact .inl (.ctorBases hcls hname (evalExprs_vals vs) hlen hdivB)
  · have hpre_body :
        Satisfies prog (hₙ + fieldNullRes o cls.fields + dtype prog o C)
          (.sep (.sep Pₙ (fieldNullAsn o cls.fields))
            (.dyn (.lit (.val (.obj o))) (.lit (.cls cls.name)))) := by
      rw [satisfies_sep]
      refine ⟨hₙ + fieldNullRes o cls.fields, dtype prog o C, rfl, ?_, ?_⟩
      · rw [satisfies_sep]
        exact ⟨hₙ, fieldNullRes o cls.fields, rfl, hpₙ, satisfies_fieldNullAsn prog o cls.fields⟩
      · simpa [hname] using satisfies_dyn_self hval hst
    have hheap_eq :
        (hₙ + h_f) + fieldNullRes o cls.fields + dtype prog o C =
          (hₙ + fieldNullRes o cls.fields + dtype prog o C) + h_f := by
      rw [Multiset.add_assoc hₙ h_f, Multiset.add_comm h_f (fieldNullRes o cls.fields),
        ← Multiset.add_assoc hₙ, Multiset.add_assoc (hₙ + fieldNullRes o cls.fields) h_f,
        Multiset.add_comm h_f (dtype prog o C), ← Multiset.add_assoc]
    by_cases hterm :
        ∃ h', EvalCmd prog ((hₙ + fieldNullRes o cls.fields + dtype prog o C) + h_f)
            (cls.ctor.body.substThisArgs o cls.ctor.params vs) (h' + h_f) ∧
          Satisfies prog h' (cls.ctor.ens.substThisArgs o cls.ctor.params vs)
    · rcases hterm with ⟨h', hevBody, hq⟩
      rw [← hheap_eq] at hevBody
      exact .inr ⟨h', .construct hcls hname (evalExprs_vals vs) hlen hevB hevBody, hq⟩
    · left
      refine .ctorBody hcls hname (evalExprs_vals vs) hlen hevB ?_
      rw [hheap_eq]
      exact rawS_subset_rawSExt ⟨_, h_f, _, _, rfl, hbody_ok, hpre_body, hterm⟩

/-- Stepping along `DtorBasesCorrect` produces either `DivDtorBases` (guarded in `RawSExt`)
or an `EvalDtorBases` execution landing in `P₀`. -/
private theorem dtorBases_semG {prog : Program} {o : ObjPtr} {Pₙ P₀ : Asn}
    {bs : List ClassName}
    (hval : ValidPtr prog o)
    (hmem : ∀ B ∈ bs, DirectBase prog o.staticType B)
    (hb : DtorBasesCorrect prog o Pₙ bs P₀) :
    ∀ h h_f, Satisfies prog h Pₙ →
      DivDtorBases prog (RawSExt prog) o (h + h_f) bs ∨
        ∃ h₀, EvalDtorBases prog o (h + h_f) bs (h₀ + h_f) ∧ Satisfies prog h₀ P₀ := by
  induction hb with
  | nil =>
      intro h h_f hp
      exact .inr ⟨h, .nil, hp⟩
  | @cons Pₙ P₁ P₀ B rest hhead _ ih =>
      intro h h_f hp
      have hB : DirectBase prog o.staticType B := hmem B List.mem_cons_self
      have hrest : ∀ B' ∈ rest, DirectBase prog o.staticType B' :=
        fun B' h' => hmem B' (List.mem_cons_of_mem B h')
      have hvalB : ValidPtr prog (.sub o B) := ValidPtr.sub hval hB
      have hpreB :
          Satisfies prog (h + dtype prog (.sub o B) B)
            (.sep Pₙ (.dyn (.lit (.val (.obj (.sub o B)))) (.lit (.cls B)))) := by
        rw [satisfies_sep]
        exact ⟨h, dtype prog (.sub o B) B, rfl, hp, satisfies_dyn_self hvalB rfl⟩
      have hheap_eq : (h + h_f) + dtype prog (.sub o B) B =
          (h + dtype prog (.sub o B) B) + h_f := by
        rw [Multiset.add_assoc h h_f, Multiset.add_comm h_f (dtype prog (.sub o B) B),
          ← Multiset.add_assoc h]
      by_cases hterm :
          ∃ h', EvalDtor prog ((h + dtype prog (.sub o B) B) + h_f) (.sub o B) B (h' + h_f) ∧
            Satisfies prog h' P₁
      · rcases hterm with ⟨h', hevB, hp₁⟩
        rw [← hheap_eq] at hevB
        rcases ih hrest h' h_f hp₁ with hdivRest | ⟨h₀, hevRest, hp₀⟩
        · exact .inl (.tail hevB hdivRest)
        · exact .inr ⟨h₀, .cons hevB hevRest, hp₀⟩
      · left
        refine .head ?_
        rw [hheap_eq]
        exact rawS_subset_rawSExt ⟨_, h_f, _, _, rfl, hhead, hpreB, hterm⟩

/-! ### 4-Way Mutual Structural Soundness Up to `DivGuarded prog (RawSExt prog)` -/

mutual

private theorem hoareExpr_semG {prog : Program} (hprog : ProgramCorrect prog) :
    ∀ {P Q : Asn} {e : Expr}, HoareExpr prog P e Q → SemExprG prog (RawSExt prog) P e Q
  | _, _, _, .frame he => fun h h_f hp => by
      rw [satisfies_sep] at hp
      rcases hp with ⟨h₁, h₂, rfl, hp₁, hr⟩
      rcases hoareExpr_semG hprog he h₁ (h₂ + h_f) hp₁ with hdiv | ⟨h₁', v, hev, hq⟩
      · left; rwa [Multiset.add_assoc]
      · right
        rw [← Multiset.add_assoc, ← Multiset.add_assoc] at hev
        refine ⟨h₁' + h₂, v, hev, ?_⟩
        rw [Asn.subst_sep, satisfies_sep]
        exact ⟨h₁', h₂, rfl, hq, sat_subst_mono hr⟩
  | _, _, _, .conseq hp he hq => fun h h_f hsat => by
      rcases hoareExpr_semG hprog he h h_f (asnWeaken_sound hprog.1 hp hsat) with
        hdiv | ⟨h', v, hev, hq'⟩
      · exact .inl hdiv
      · exact .inr ⟨h', v, hev, asnWeaken_sound hprog.1 (hq v) hq'⟩
  | _, _, _, .null => fun h h_f _ =>
      .inr ⟨h, .null, .val, by
        rw [Asn.subst_eq, satisfies_eq]
        exact ⟨.val .null, .val .null, by simp [AExpr.subst_eq_substEnv], rfl, rfl⟩⟩
  | _, _, _, .ptr => fun h h_f _ =>
      .inr ⟨h, .obj _, .val, by
        rw [Asn.subst_eq, satisfies_eq]
        exact ⟨.val (.obj _), .val (.obj _), by simp [AExpr.subst_eq_substEnv], rfl, rfl⟩⟩
  | _, _, _, @HoareExpr.lookup _ o f v => fun h h_f hp => by
      rw [satisfies_field] at hp
      simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq] at hp
      rcases hp with ⟨_, _, rfl, rfl, hmem⟩
      obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hmem
      have hheq : (Resource.field o f v ::ₘ r) + h_f = (r + h_f) + {Resource.field o f v} := by
        rw [← Multiset.singleton_add, Multiset.add_assoc,
          Multiset.add_comm {Resource.field o f v} (r + h_f)]
      refine .inr ⟨Resource.field o f v ::ₘ r, v, ?_, ?_⟩
      · rw [hheq]; exact .lookup .val
      · rw [Asn.subst_and, Asn.subst_field, Asn.subst_eq, satisfies_and, satisfies_field,
          satisfies_eq]
        exact ⟨⟨o, v, rfl, rfl, Multiset.mem_cons_self _ _⟩,
          ⟨.val v, .val v, by simp [AExpr.subst_eq_substEnv], rfl, rfl⟩⟩
  | _, _, _, .context he hK =>
      hcontext_expr_divGuarded (rawSExt_equiv prog) (rawSExt_stripAlloc prog)
        (hoareExpr_semG hprog he) (fun v => hoareExpr_semG hprog (hK v))
  | _, _, _, @HoareExpr.new _ C cls vs hcls hname hlen => fun h h_f hp => by
      obtain ⟨id, hid⟩ := exists_fresh_id (h + h_f).ids
      have hfr : Resource.alloc id ∉ h + h_f := alloc_not_mem_of_not_mem_ids hid
      have hval : ValidPtr prog (.alloc id C) := .alloc ⟨cls, hcls, hname⟩
      rcases hoareCtor_construct_semG hprog hcls hname hval rfl hlen
          h (h_f + {Resource.alloc id}) hp with hdiv | ⟨h', hct, hq⟩
      · left
        have hdiv' : DivGuarded prog (RawSExt prog)
            (.ctor ((h + h_f) + {Resource.alloc id}) (.alloc id C) C (vs.map .val)) := by
          rwa [Multiset.add_assoc]
        exact .new hfr hdiv'
      · right
        rw [← Multiset.add_assoc] at hct
        have heq_post : (h' + (h_f + {Resource.alloc id})) + {Resource.cted (.alloc id C) C} =
            (h' + {Resource.alloc id} + {Resource.cted (.alloc id C) C}) + h_f := by
          rw [Multiset.add_comm h_f {Resource.alloc id}, ← Multiset.add_assoc h',
            Multiset.add_assoc (h' + {Resource.alloc id}) h_f,
            Multiset.add_comm h_f {Resource.cted (.alloc id C) C}, ← Multiset.add_assoc]
        refine ⟨h' + {Resource.alloc id} + {Resource.cted (.alloc id C) C}, .obj (.alloc id C),
          ?_, ?_⟩
        · rw [← heq_post]; exact .new hfr hct
        · rw [Asn.subst_sep, satisfies_sep]
          refine ⟨h' + {Resource.alloc id}, {Resource.cted (.alloc id C) C}, rfl, ?_, ?_⟩
          · rw [substNewPost_subst_result (o := .alloc id C) (xs := cls.ctor.params) (vs := vs)
              (hprog.1.ctor_ens_no_result cls hcls)]
            exact satisfies_mono_heap (Multiset.le_add_right h' _) hq
          · rw [Asn.subst_cted, satisfies_cted]
            exact ⟨.alloc id C, C, .alloc id C, by simp [AExpr.subst_eq_substEnv], rfl,
              hval, Downcast.refl rfl, Multiset.mem_singleton_self _⟩
  | _, _, _, .upcast hst hbase => fun h h_f hp =>
      .inr ⟨h, .obj (.sub _ _), .upcast .val hst hbase, hp⟩
  | _, _, _, .exists_ hder => fun h h_f hp => by
      rw [satisfies_exists] at hp
      rcases hp with ⟨ν, hpν⟩
      exact hoareExpr_semG hprog (hder ν) h h_f hpν
  | _, _, _, .false_ => fun _ _ hp => absurd hp (satisfies_false _ _)

private theorem hoareCmd_semG {prog : Program} (hprog : ProgramCorrect prog) :
    ∀ {P Q : Asn} {c : Cmd}, HoareCmd prog P c Q → SemCmdG prog (RawSExt prog) P c Q
  | _, _, _, .frame hc => fun h h_f hp => by
      rw [satisfies_sep] at hp
      rcases hp with ⟨h₁, h₂, rfl, hp₁, hr⟩
      rcases hoareCmd_semG hprog hc h₁ (h₂ + h_f) hp₁ with hdiv | ⟨h₁', hev, hq⟩
      · left; rwa [Multiset.add_assoc]
      · right
        rw [← Multiset.add_assoc, ← Multiset.add_assoc] at hev
        exact ⟨h₁' + h₂, hev, by rw [satisfies_sep]; exact ⟨h₁', h₂, rfl, hq, hr⟩⟩
  | _, _, _, .conseq hp hc hq => fun h h_f hsat => by
      rcases hoareCmd_semG hprog hc h h_f (asnWeaken_sound hprog.1 hp hsat) with
        hdiv | ⟨h', hev, hq'⟩
      · exact .inl hdiv
      · exact .inr ⟨h', hev, asnWeaken_sound hprog.1 hq hq'⟩
  | _, _, _, @HoareCmd.update _ o f v => fun h h_f hp => by
      rw [satisfies_exists] at hp
      rcases hp with ⟨ν, hpν⟩
      rw [Asn.subst_field, satisfies_field] at hpν
      simp only [AExpr.subst_eq_substEnv, AExpr.substEnv_lit, AExpr.substEnv_var, ↓reduceIte,
        evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq] at hpν
      rcases hpν with ⟨_, v₀, rfl, hν, hmem⟩
      obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hmem
      have hheq : (Resource.field o f v₀ ::ₘ r) + h_f = (r + h_f) + {Resource.field o f v₀} := by
        rw [← Multiset.singleton_add, Multiset.add_assoc,
          Multiset.add_comm {Resource.field o f v₀} (r + h_f)]
      have hheq' : (r + h_f) + {Resource.field o f v} = (r + {Resource.field o f v}) + h_f := by
        rw [Multiset.add_assoc r h_f, Multiset.add_comm h_f {Resource.field o f v},
          ← Multiset.add_assoc]
      refine .inr ⟨r + {Resource.field o f v}, ?_, ?_⟩
      · rw [hheq, ← hheq']; exact .update .val .val
      · rw [satisfies_field]
        exact ⟨o, v, rfl, rfl, Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))⟩
  | _, _, _, .letIn he hc => fun h h_f hp => by
      rcases hoareExpr_semG hprog he h h_f hp with hdiv | ⟨h₁, v, hev, hq⟩
      · exact .inl (.letE hdiv)
      · rcases hoareCmd_semG hprog (hc v) h₁ h_f hq with hdivC | ⟨h₂, hevC, hr⟩
        · exact .inl (.letC hev hdivC)
        · exact .inr ⟨h₂, .letIn hev hevC, hr⟩
  | _, _, _, .seq hc₁ hc₂ => fun h h_f hp => by
      rcases hoareCmd_semG hprog hc₁ h h_f hp with hdiv₁ | ⟨h₁, hev₁, hq⟩
      · exact .inl (.seqL hdiv₁)
      · rcases hoareCmd_semG hprog hc₂ h₁ h_f hq with hdiv₂ | ⟨h₂, hev₂, hr⟩
        · exact .inl (.seqR hev₁ hdiv₂)
        · exact .inr ⟨h₂, .seq hev₁ hev₂, hr⟩
  | _, _, _, .skip => fun h h_f hp => .inr ⟨h, .skip, hp⟩
  | _, _, _, .context he hK =>
      hcontext_cmd_divGuarded (rawSExt_equiv prog) (rawSExt_stripAlloc prog)
        (hoareExpr_semG hprog he) (fun v => hoareCmd_semG hprog (hK v))
  | _, _, _, .deleteNull => fun h h_f _ =>
      .inr ⟨h, .deleteNull .val, satisfies_true prog h⟩
  | _, _, _, @HoareCmd.delete _ o C C' cls hcls hname hst => fun h h_f hp => by
      rw [satisfies_sep] at hp
      rcases hp with ⟨h₁, h₂, rfl, hct, hreq⟩
      rw [satisfies_cted] at hct
      simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq,
        AVal.cls.injEq] at hct
      rcases hct with ⟨_, _, o', rfl, rfl, hval, hdc, hmem⟩
      obtain ⟨h₁', rfl⟩ := Multiset.exists_cons_of_mem hmem
      obtain ⟨hval', hsub⟩ := downcast_validPtr_subClass hval hdc
      rw [hst] at hsub
      have hst' : o'.staticType = C' := downcast_staticType hdc
      obtain ⟨cls', hcls', hname'⟩ := validPtr_class_declared hprog.1 hval'
      rw [hst'] at hname'
      have href := dtorOverride_of_subClass hprog hsub hcls' hname' hcls hname o o' hval hst hdc
      have hdtor : HoareDtor prog (cls.dtor.req.substDtor o C') o' C'
          (cls.dtor.ens.substDtor o C') :=
        specDerives_hoareDtor href (.destruct hcls' hname' hval' hst')
      have hheq : ((Resource.cted o' C' ::ₘ h₁') + h₂) + h_f =
          (h₂ + (h₁' + h_f)) + {Resource.cted o' C'} := by
        rw [← Multiset.singleton_add, Multiset.add_assoc, Multiset.add_assoc,
          Multiset.add_comm {Resource.cted o' C'} (h₁' + (h₂ + h_f)),
          Multiset.add_comm h₁' (h₂ + h_f), Multiset.add_assoc h₂ h_f h₁',
          Multiset.add_comm h_f h₁']
      by_cases hterm :
          ∃ h', EvalDtor prog (h₂ + (h₁' + h_f)) o' C' (h' + (h₁' + h_f)) ∧
            Satisfies prog h' (cls.dtor.ens.substDtor o C')
      · rcases hterm with ⟨h', hevD, hq⟩
        refine .inr ⟨h' + h₁', ?_, satisfies_mono_heap (Multiset.le_add_right h' h₁') hq⟩
        rw [hheq]
        have hevD' : EvalDtor prog (h₂ + (h₁' + h_f)) o' C' ((h' + h₁') + h_f) := by
          rwa [Multiset.add_assoc]
        exact .deleteObj hdc .val hevD'
      · left
        refine .deleteDtor hdc (h' := h₂ + (h₁' + h_f)) (by rw [hheq]; exact .val) ?_
        exact rawS_subset_rawSExt ⟨h₂, h₁' + h_f, _, _, rfl, hdtor, hreq, hterm⟩
  | _, _, _, @HoareCmd.staticDispatch _ o C m cls md vs
      hcls hname hmd hmname hval hst hlen => fun h h_f hp => by
      have hbody := (hprog.2.1 cls hcls).2.2.1 md hmd |>.2 o vs hval (hst.trans hname.symm) hlen
      rw [hname] at hbody
      by_cases hterm :
          ∃ h', EvalCmd prog (h + h_f) (md.body.substThisArgs o md.params vs) (h' + h_f) ∧
            Satisfies prog h' (md.ens.substMethod o C md.params vs)
      · rcases hterm with ⟨h', hevB, hq⟩
        exact .inr ⟨h',
          .staticDispatch hcls hname hmd hmname .val hst (evalExprs_vals vs) hlen hevB, hq⟩
      · exact .inl (.staticBody hcls hname hmd hmname .val hst (evalExprs_vals vs) hlen
          (rawS_subset_rawSExt ⟨h, h_f, _, _, rfl, hbody, hp, hterm⟩))
  | _, _, _, @HoareCmd.dynamicDispatch _ o C C' m cls md vs
      hcls hname hmd hmname hst hlen => fun h h_f hp => by
      rw [satisfies_and] at hp
      rcases hp with ⟨hdyn, hreq⟩
      rw [satisfies_dyn] at hdyn
      simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq,
        AVal.cls.injEq] at hdyn
      rcases hdyn with ⟨_, _, o', rfl, rfl, hval, hdc, hle⟩
      obtain ⟨hval', hsub⟩ := downcast_validPtr_subClass hval hdc
      rw [hst] at hsub
      have hst' : o'.staticType = C' := downcast_staticType hdc
      obtain ⟨cls', hcls', hname'⟩ := validPtr_class_declared hprog.1 hval'
      rw [hst'] at hname'
      obtain ⟨md', hmd', hmname', hlen', href⟩ :=
        methodOverride_of_subClass hprog hsub hcls' hname' hcls hname hmd hmname
      have hbody' := (hprog.2.1 cls' hcls').2.2.1 md' hmd' |>.2 o' vs hval' (hst'.trans hname'.symm)
        (hlen.trans hlen'.symm)
      rw [hname'] at hbody'
      have hbody : HoareCmd prog (md.req.substMethod o C' md.params vs)
          (md'.body.substThisArgs o' md'.params vs) (md.ens.substMethod o C' md.params vs) :=
        specDerives_hoareCmd (href o o' vs hval hst hdc hlen) hbody'
      have hdyn_tot : dtype prog o cls'.name ≤ h + h_f := by
        rw [hname']; exact le_trans hle (Multiset.le_add_right h h_f)
      have hlen_vs : vs.length = md'.params.length := hlen.trans hlen'.symm
      by_cases hterm :
          ∃ h', EvalCmd prog (h + h_f) (md'.body.substThisArgs o' md'.params vs) (h' + h_f) ∧
            Satisfies prog h' (md.ens.substMethod o C' md.params vs)
      · rcases hterm with ⟨h', hevB, hq⟩
        exact .inr ⟨h',
          .dynamicDispatch hcls' hmd' hmname' .val (evalExprs_vals vs) hlen_vs hdyn_tot
            (hname'.symm ▸ hdc) hevB, hq⟩
      · exact .inl (.dynamicBody hcls' hmd' hmname' .val (evalExprs_vals vs) hlen_vs hdyn_tot
          (hname'.symm ▸ hdc) (rawS_subset_rawSExt ⟨h, h_f, _, _, rfl, hbody, hreq, hterm⟩))
  | _, _, _, .exists_ hder => fun h h_f hp => by
      rw [satisfies_exists] at hp
      rcases hp with ⟨ν, hpν⟩
      exact hoareCmd_semG hprog (hder ν) h h_f hpν
  | _, _, _, .false_ => fun _ _ hp => absurd hp (satisfies_false _ _)

private theorem hoareCtor_semG {prog : Program} (hprog : ProgramCorrect prog) :
    ∀ {P Q : Asn} {o : ObjPtr} {C : ClassName} {args : List Expr},
      HoareCtor prog P o C args Q → SemCtorG prog (RawSExt prog) P o C args Q
  | _, _, _, _, _, .frame hc => fun h h_f hp => by
      rw [satisfies_sep] at hp
      rcases hp with ⟨h₁, h₂, rfl, hp₁, hr⟩
      rcases hoareCtor_semG hprog hc h₁ (h₂ + h_f) hp₁ with hdiv | ⟨h₁', hev, hq⟩
      · left; rwa [Multiset.add_assoc]
      · right
        rw [← Multiset.add_assoc, ← Multiset.add_assoc] at hev
        exact ⟨h₁' + h₂, hev, by rw [satisfies_sep]; exact ⟨h₁', h₂, rfl, hq, hr⟩⟩
  | _, _, _, _, _, .conseq hp hc hq => fun h h_f hsat => by
      rcases hoareCtor_semG hprog hc h h_f (asnWeaken_sound hprog.1 hp hsat) with
        hdiv | ⟨h', hev, hq'⟩
      · exact .inl hdiv
      · exact .inr ⟨h', hev, asnWeaken_sound hprog.1 hq hq'⟩
  | _, _, _, _, _, .context he hK =>
      hconsContext_divGuarded (hoareExpr_semG hprog he) (fun v => hoareCtor_semG hprog (hK v))
  | _, _, _, _, _, .construct hcls hname hval hst hlen =>
      hoareCtor_construct_semG hprog hcls hname hval hst hlen
  | _, _, _, _, _, .exists_ hder => fun h h_f hp => by
      rw [satisfies_exists] at hp
      rcases hp with ⟨ν, hpν⟩
      exact hoareCtor_semG hprog (hder ν) h h_f hpν
  | _, _, _, _, _, .false_ => fun _ _ hp => absurd hp (satisfies_false _ _)

private theorem hoareDtor_semG {prog : Program} (hprog : ProgramCorrect prog) :
    ∀ {P Q : Asn} {o : ObjPtr} {C : ClassName},
      HoareDtor prog P o C Q → SemDtorG prog (RawSExt prog) P o C Q
  | _, _, _, _, .frame hd => fun h h_f hp => by
      rw [satisfies_sep] at hp
      rcases hp with ⟨h₁, h₂, rfl, hp₁, hr⟩
      rcases hoareDtor_semG hprog hd h₁ (h₂ + h_f) hp₁ with hdiv | ⟨h₁', hev, hq⟩
      · left; rwa [Multiset.add_assoc]
      · right
        rw [← Multiset.add_assoc, ← Multiset.add_assoc] at hev
        exact ⟨h₁' + h₂, hev, by rw [satisfies_sep]; exact ⟨h₁', h₂, rfl, hq, hr⟩⟩
  | _, _, _, _, .conseq hp hd hq => fun h h_f hsat => by
      rcases hoareDtor_semG hprog hd h h_f (asnWeaken_sound hprog.1 hp hsat) with
        hdiv | ⟨h', hev, hq'⟩
      · exact .inl hdiv
      · exact .inr ⟨h', hev, asnWeaken_sound hprog.1 hq hq'⟩
  | _, _, _, _, @HoareDtor.destruct _ o C cls hcls hname hval hst => fun h h_f hp => by
      obtain ⟨Pₙ, hbody_ok, hbases_ok⟩ :=
        (hprog.2.1 cls hcls).2.1.2 o hval (hst.trans hname.symm)
      rw [hname] at hbody_ok hbases_ok
      by_cases hterm :
          ∃ h', EvalCmd prog (h + h_f) (cls.dtor.body.substThis o) (h' + h_f) ∧
            Satisfies prog h'
              (.sep (.sep Pₙ (fieldAnyAsn o cls.fields))
                (.dyn (.lit (.val (.obj o))) (.lit (.cls C))))
      · rcases hterm with ⟨h_mid, hevBody, hpost⟩
        rw [satisfies_sep] at hpost
        rcases hpost with ⟨h₁, h_d, rfl, h1, hdyn⟩
        rw [satisfies_sep] at h1
        rcases h1 with ⟨h_p, h_fld, rfl, hpₙ, hfld⟩
        rw [satisfies_dyn] at hdyn
        simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq,
          AVal.cls.injEq] at hdyn
        rcases hdyn with ⟨_, _, _, rfl, rfl, _, _, hle⟩
        obtain ⟨r_d, rfl⟩ := Multiset.le_iff_exists_add.mp hle
        obtain ⟨r_f, fvals, hflen, rfl⟩ := satisfies_fieldAnyAsn_inv hfld
        have hsat_next : Satisfies prog (h_p + r_f + r_d) Pₙ :=
          satisfies_mono_heap
            (le_trans (Multiset.le_add_right h_p r_f) (Multiset.le_add_right (h_p + r_f) r_d))
            hpₙ
        have hheq : ((h_p + (r_f + fieldRes o cls.fields fvals)) + (dtype prog o C + r_d)) + h_f =
            ((h_p + r_f + r_d) + h_f) + dtype prog o C + fieldRes o cls.fields fvals := by
          ac_rfl
        rw [hheq] at hevBody
        have hmem_bases : ∀ B ∈ cls.bases.reverse, DirectBase prog o.staticType B := fun B hB =>
          ⟨cls, hcls, hname.trans hst.symm, List.mem_reverse.mp hB⟩
        rcases dtorBases_semG hval hmem_bases hbases_ok (h_p + r_f + r_d) h_f hsat_next with
          hdivB | ⟨h₀, hevB, hq₀⟩
        · exact .inl (.dtorBases hcls hname hflen hevBody hdivB)
        · exact .inr ⟨h₀, .destruct hcls hname hflen hevBody hevB, hq₀⟩
      · exact .inl (.dtorBody hcls hname
          (rawS_subset_rawSExt ⟨h, h_f, _, _, rfl, hbody_ok, hp, hterm⟩))
  | _, _, _, _, .exists_ hder => fun h h_f hp => by
      rw [satisfies_exists] at hp
      rcases hp with ⟨ν, hpν⟩
      exact hoareDtor_semG hprog (hder ν) h h_f hpν
  | _, _, _, _, .false_ => fun _ _ hp => absurd hp (satisfies_false _ _)

end

/-! ### Coinductive Closure, Lemma 4, and Theorem 1 -/

private theorem rawS_subset_divGuarded {prog : Program} (hprog : ProgramCorrect prog) :
    ∀ g ∈ RawS prog, DivGuarded prog (RawSExt prog) g := by
  intro g hg
  cases g with
  | expr h_tot e =>
      rcases hg with ⟨h, h_f, P, Q, rfl, hhoare, hsat, hnot⟩
      exact (hoareExpr_semG hprog hhoare h h_f hsat).resolve_right hnot
  | cmd h_tot c =>
      rcases hg with ⟨h, h_f, P, Q, rfl, hhoare, hsat, hnot⟩
      exact (hoareCmd_semG hprog hhoare h h_f hsat).resolve_right hnot
  | ctor h_tot o C args =>
      rcases hg with ⟨h, h_f, P, Q, rfl, hhoare, hsat, hnot⟩
      exact (hoareCtor_semG hprog hhoare h h_f hsat).resolve_right hnot
  | dtor h_tot o C =>
      rcases hg with ⟨h, h_f, P, Q, rfl, hhoare, hsat, hnot⟩
      exact (hoareDtor_semG hprog hhoare h h_f hsat).resolve_right hnot

private theorem rawSExt_subset_divSet {prog : Program} (hprog : ProgramCorrect prog) :
    RawSExt prog ⊆ DivSet prog := by
  refine le_divSet_of_le_divGuarded fun g ⟨a, ha, hmem⟩ => ?_
  exact divGuarded_stripAlloc (rawSExt_stripAlloc prog) ha (rawS_subset_divGuarded hprog _ hmem)

/-- **Main Soundness Lemma (Lemma 4, Appendix D, `main.tex:1064-1081`)**:
For any verified program (`ProgramCorrect prog`), any heap split `h + h_f` with `h ⊨ P`, and any
derivable expression, command, constructor, or destructor Hoare triple whose execution from
`h + h_f` does not terminate in a post-heap `h' + h_f` with `h' ⊨ Q`, the execution diverges. -/
theorem main_soundness_lemma {prog : Program} (hprog : ProgramCorrect prog) :
    ∀ (h h_f : Heap) (P Q : Asn), Satisfies prog h P →
      (∀ e : Expr, HoareExpr prog P e Q ∧
        (¬ ∃ h' v, EvalExpr prog (h + h_f) e (h' + h_f) v ∧
          Satisfies prog h' (Q.subst varResult (.val v))) →
        DivExpr prog (h + h_f) e) ∧
      (∀ c : Cmd, HoareCmd prog P c Q ∧
        (¬ ∃ h', EvalCmd prog (h + h_f) c (h' + h_f) ∧ Satisfies prog h' Q) →
        DivCmd prog (h + h_f) c) ∧
      (∀ (o : ObjPtr) (C : ClassName) (args : List Expr), HoareCtor prog P o C args Q ∧
        (¬ ∃ h', EvalCtor prog (h + h_f) o C args (h' + h_f) ∧ Satisfies prog h' Q) →
        DivCtor prog (h + h_f) o C args) ∧
      (∀ (o : ObjPtr) (C : ClassName), HoareDtor prog P o C Q ∧
        (¬ ∃ h', EvalDtor prog (h + h_f) o C (h' + h_f) ∧ Satisfies prog h' Q) →
        DivDtor prog (h + h_f) o C) := by
  intro h h_f P Q hp
  have hsub : RawS prog ⊆ DivSet prog :=
    Set.Subset.trans rawS_subset_rawSExt (rawSExt_subset_divSet hprog)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro e ⟨hhoare, hnot⟩
    exact hsub ⟨h, h_f, P, Q, rfl, hhoare, hp, hnot⟩
  · rintro c ⟨hhoare, hnot⟩
    exact hsub ⟨h, h_f, P, Q, rfl, hhoare, hp, hnot⟩
  · rintro o C args ⟨hhoare, hnot⟩
    exact hsub ⟨h, h_f, P, Q, rfl, hhoare, hp, hnot⟩
  · rintro o C ⟨hhoare, hnot⟩
    exact hsub ⟨h, h_f, P, Q, rfl, hhoare, hp, hnot⟩

/-- Semantic soundness of expression Hoare judgments: `⊢ {P} e {Q} → ⊨ {P} e {Q}`. -/
theorem hoareExpr_sound {prog : Program} (hprog : ProgramCorrect prog)
    {P Q : Asn} {e : Expr} (h : HoareExpr prog P e Q) : ValidExpr prog P e Q := by
  intro heap h_f hp
  by_cases ht : ∃ h' v, EvalExpr prog (heap + h_f) e (h' + h_f) v ∧
      Satisfies prog h' (Q.subst varResult (.val v))
  · exact .inr ht
  · exact .inl ((main_soundness_lemma hprog heap h_f P Q hp).1 e ⟨h, ht⟩)

/-- Semantic soundness of command Hoare judgments: `⊢ {P} c {Q} → ⊨ {P} c {Q}`. -/
theorem hoareCmd_sound {prog : Program} (hprog : ProgramCorrect prog)
    {P Q : Asn} {c : Cmd} (h : HoareCmd prog P c Q) : ValidCmd prog P c Q := by
  intro heap h_f hp
  by_cases ht : ∃ h', EvalCmd prog (heap + h_f) c (h' + h_f) ∧ Satisfies prog h' Q
  · exact .inr ht
  · exact .inl ((main_soundness_lemma hprog heap h_f P Q hp).2.1 c ⟨h, ht⟩)

/-- Semantic soundness of constructor Hoare judgments: `⊢ {P} o->C(es) {Q} → ⊨ {P} o->C(es) {Q}`. -/
theorem hoareCtor_sound {prog : Program} (hprog : ProgramCorrect prog)
    {P Q : Asn} {o : ObjPtr} {C : ClassName} {args : List Expr}
    (h : HoareCtor prog P o C args Q) : ValidCtor prog P o C args Q := by
  intro heap h_f hp
  by_cases ht : ∃ h', EvalCtor prog (heap + h_f) o C args (h' + h_f) ∧ Satisfies prog h' Q
  · exact .inr ht
  · exact .inl ((main_soundness_lemma hprog heap h_f P Q hp).2.2.1 o C args ⟨h, ht⟩)

/-- Semantic soundness of destructor Hoare judgments: `⊢ {P} o->~C() {Q} → ⊨ {P} o->~C() {Q}`. -/
theorem hoareDtor_sound {prog : Program} (hprog : ProgramCorrect prog)
    {P Q : Asn} {o : ObjPtr} {C : ClassName}
    (h : HoareDtor prog P o C Q) : ValidDtor prog P o C Q := by
  intro heap h_f hp
  by_cases ht : ∃ h', EvalDtor prog (heap + h_f) o C (h' + h_f) ∧ Satisfies prog h' Q
  · exact .inr ht
  · exact .inl ((main_soundness_lemma hprog heap h_f P Q hp).2.2.2 o C ⟨h, ht⟩)

/-- **Theorem 1 (Soundness, Section 3.6, `main.tex:554-557`)**:
Given that `prog` is correct (`ProgramCorrect prog`), executing `prog.main` from the empty heap `0`
does not get stuck: it either terminates in some heap `h'` or diverges. -/
theorem soundness {prog : Program} (hprog : ProgramCorrect prog) :
    (∃ h', EvalCmd prog 0 prog.main h') ∨ DivCmd prog 0 prog.main := by
  have hvalid := hoareCmd_sound hprog hprog.2.2 0 0 (satisfies_true prog 0)
  simp only [Multiset.add_zero] at hvalid
  rcases hvalid with hdiv | ⟨h', hev, _⟩
  · exact .inr hdiv
  · exact .inl ⟨h', hev⟩

end Papers.arxiv_2306_02073

end
