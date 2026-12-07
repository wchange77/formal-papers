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

public import Papers.arxiv_2306_02073.SemanticsProps
public import Papers.arxiv_2306_02073.Assertions

import Mathlib.Data.Multiset.AddSub
import Mathlib.Logic.Equiv.Basic

/-!
# Semantic Triples and Soundness of Evaluation-Context Framing (`HContext`)

This module defines semantic validity of Hoare triples for expressions, commands, constructors,
and destructors (both parameterized by a call-guarded divergence set `X` for coinduction and at
the full coinductive divergence set `DivSet prog`), and proves **Lemma 3**
(`\label{lemma:hcontext-soundness}`, `main.tex:1051-1054`) for both expression contexts `ExprCtx`
and command contexts `CmdCtx`.

## Main definitions

- `SemExprG`, `SemCmdG`, `SemCtorG`, `SemDtorG`: semantic triples with respect to
  `DivGuarded prog X`.
- `ValidExpr`, `ValidCmd`, `ValidCtor`, `ValidDtor`: semantic triples $\vDash \{P\}\ \_\ \{Q\}$
  with respect to `DivSet prog` (Appendix D, `main.tex:1022-1049`).

## Main results

- `hcontext_expr_divGuarded`, `hcontext_cmd_divGuarded`: evaluation-context soundness for
  `DivGuarded prog X` under `DivEquiv prog X` and `DivStripAlloc X`.
- `hcontext_expr_sound`, `hcontext_cmd_sound` (**Lemma 3**, `\label{lemma:hcontext-soundness}`):
  evaluation-context soundness for `ValidExpr` and `ValidCmd`.
-/

public section

namespace Papers.arxiv_2306_02073

/-! ### Semantic Hoare Triples -/

/-- Expression semantic triple parameterized by a coinductive divergence candidate `X`. -/
@[expose] public def SemExprG (prog : Program) (X : Set DivGoal) (P : Asn) (e : Expr)
    (Q : Asn) : Prop :=
  ∀ (h h_f : Heap), Satisfies prog h P →
    DivGuarded prog X (.expr (h + h_f) e) ∨
      ∃ h' v, EvalExpr prog (h + h_f) e (h' + h_f) v ∧
        Satisfies prog h' (Q.subst varResult (.val v))

/-- Command semantic triple parameterized by a coinductive divergence candidate `X`. -/
@[expose] public def SemCmdG (prog : Program) (X : Set DivGoal) (P : Asn) (c : Cmd)
    (Q : Asn) : Prop :=
  ∀ (h h_f : Heap), Satisfies prog h P →
    DivGuarded prog X (.cmd (h + h_f) c) ∨
      ∃ h', EvalCmd prog (h + h_f) c (h' + h_f) ∧ Satisfies prog h' Q

/-- Constructor semantic triple parameterized by a coinductive divergence candidate `X`. -/
@[expose] public def SemCtorG (prog : Program) (X : Set DivGoal) (P : Asn) (o : ObjPtr)
    (C : ClassName) (args : List Expr) (Q : Asn) : Prop :=
  ∀ (h h_f : Heap), Satisfies prog h P →
    DivGuarded prog X (.ctor (h + h_f) o C args) ∨
      ∃ h', EvalCtor prog (h + h_f) o C args (h' + h_f) ∧ Satisfies prog h' Q

/-- Destructor semantic triple parameterized by a coinductive divergence candidate `X`. -/
@[expose] public def SemDtorG (prog : Program) (X : Set DivGoal) (P : Asn) (o : ObjPtr)
    (C : ClassName) (Q : Asn) : Prop :=
  ∀ (h h_f : Heap), Satisfies prog h P →
    DivGuarded prog X (.dtor (h + h_f) o C) ∨
      ∃ h', EvalDtor prog (h + h_f) o C (h' + h_f) ∧ Satisfies prog h' Q

/-- Expression semantic validity $\vDash \{P\}\ e\ \{Q\}$ (Appendix D, `main.tex:1022-1028`). -/
@[expose] public def ValidExpr (prog : Program) (P : Asn) (e : Expr) (Q : Asn) : Prop :=
  ∀ (h h_f : Heap), Satisfies prog h P →
    DivExpr prog (h + h_f) e ∨
      ∃ h' v, EvalExpr prog (h + h_f) e (h' + h_f) v ∧
        Satisfies prog h' (Q.subst varResult (.val v))

/-- Command semantic validity $\vDash \{P\}\ c\ \{Q\}$ (Appendix D, `main.tex:1030-1035`). -/
@[expose] public def ValidCmd (prog : Program) (P : Asn) (c : Cmd) (Q : Asn) : Prop :=
  ∀ (h h_f : Heap), Satisfies prog h P →
    DivCmd prog (h + h_f) c ∨
      ∃ h', EvalCmd prog (h + h_f) c (h' + h_f) ∧ Satisfies prog h' Q

/-- Constructor semantic validity $\vDash \{P\}\ o \deref C(\overline{e})\ \{Q\}$
(Appendix D, `main.tex:1037-1042`). -/
@[expose] public def ValidCtor (prog : Program) (P : Asn) (o : ObjPtr) (C : ClassName)
    (args : List Expr) (Q : Asn) : Prop :=
  ∀ (h h_f : Heap), Satisfies prog h P →
    DivCtor prog (h + h_f) o C args ∨
      ∃ h', EvalCtor prog (h + h_f) o C args (h' + h_f) ∧ Satisfies prog h' Q

/-- Destructor semantic validity $\vDash \{P\}\ o \deref \texttt{\textasciitilde}C()\ \{Q\}$
(Appendix D, `main.tex:1044-1048`). -/
@[expose] public def ValidDtor (prog : Program) (P : Asn) (o : ObjPtr) (C : ClassName)
    (Q : Asn) : Prop :=
  ∀ (h h_f : Heap), Satisfies prog h P →
    DivDtor prog (h + h_f) o C ∨
      ∃ h', EvalDtor prog (h + h_f) o C (h' + h_f) ∧ Satisfies prog h' Q

theorem validExpr_iff_semExprG {prog : Program} {P : Asn} {e : Expr} {Q : Asn} :
    ValidExpr prog P e Q ↔ SemExprG prog (DivSet prog) P e Q := by
  simp only [ValidExpr, SemExprG, divExpr_iff_mem, divSet_iff_divGuarded]

theorem validCmd_iff_semCmdG {prog : Program} {P : Asn} {c : Cmd} {Q : Asn} :
    ValidCmd prog P c Q ↔ SemCmdG prog (DivSet prog) P c Q := by
  simp only [ValidCmd, SemCmdG, divCmd_iff_mem, divSet_iff_divGuarded]

/-! ### Private Combinatorial Helpers for Evaluation-Context Splitting -/

private theorem heap_add_right_comm (x y z : Heap) : x + y + z = x + z + y := by
  rw [Multiset.add_assoc, Multiset.add_comm y z, ← Multiset.add_assoc]

private theorem swap_eq_self_of_not_mem {a b : ℕ} {s : Finset ℕ} (ha : a ∉ s) (hb : b ∉ s) :
    ∀ id ∈ s, Equiv.swap a b id = id := by
  intro id hid
  exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hid)) (fun h => hb (h ▸ hid))

private theorem list_map_expr_renameId_eq_self {π : ℕ ≃ ℕ} {es : List Expr}
    (h : ∀ id ∈ es.foldr (fun e acc => e.ids ∪ acc) ∅, π id = id) :
    es.map (Expr.renameId π) = es := by
  induction es with
  | nil => rfl
  | cons a as ih =>
      simp only [List.foldr_cons, Finset.mem_union] at h
      simp only [List.map_cons,
        Expr.renameId_eq_self (fun id hid => h id (.inl hid)),
        ih (fun id hid => h id (.inr hid))]

private theorem list_map_val_renameId_eq_self {π : ℕ ≃ ℕ} {vs : List Val}
    (h : ∀ id ∈ vs.foldr (fun v acc => v.ids ∪ acc) ∅, π id = id) :
    vs.map (Val.renameId π) = vs := by
  induction vs with
  | nil => rfl
  | cons a as ih =>
      simp only [List.foldr_cons, Finset.mem_union] at h
      simp only [List.map_cons,
        Val.renameId_eq_self (fun id hid => h id (.inl hid)),
        ih (fun id hid => h id (.inr hid))]

private theorem list_map_expr_val_renameId (π : ℕ ≃ ℕ) (vs : List Val) :
    (vs.map Expr.val).map (Expr.renameId π) = (vs.map (Val.renameId π)).map Expr.val := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

private theorem not_mem_exprCtx_plug_ids {x : ℕ} {K : ExprCtx} {e : Expr}
    (hxK : x ∉ K.ids) (hxe : x ∉ e.ids) : x ∉ (K.plug e).ids := by
  induction K with
  | hole => exact hxe
  | field K f ih => simp only [ExprCtx.plug_field, Expr.ids_field]; exact ih hxK
  | upcast C K ih => simp only [ExprCtx.plug_upcast, Expr.ids_upcast]; exact ih hxK
  | new C vs K es ih =>
      simp only [ExprCtx.ids_new, Finset.mem_union, not_or] at hxK
      simp only [ExprCtx.plug_new, Expr.ids_new]
      have hfold : ∀ l : List Expr, (∀ a ∈ l, x ∉ a.ids) →
          x ∉ l.foldr (fun a acc => a.ids ∪ acc) ∅ := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ihl =>
            simp only [List.foldr_cons, Finset.mem_union, not_or]
            exact ⟨hl a List.mem_cons_self, ihl (fun b hb => hl b (List.mem_cons_of_mem a hb))⟩
      apply hfold
      intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨v, hv, rfl⟩
        have hfv : ∀ l : List Val, x ∉ l.foldr (fun v acc => v.ids ∪ acc) ∅ →
            ∀ v ∈ l, x ∉ v.ids := by
          intro l; induction l with
          | nil => intro _ _ hm; cases hm
          | cons b bs ihv =>
              intro hnb w hw
              simp only [List.foldr_cons, Finset.mem_union, not_or] at hnb
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact hnb.1
              · exact ihv hnb.2 w hw'
        simp only [Expr.ids_val]
        exact hfv vs hxK.1.1 v hv
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact ih hxK.1.2
        · have hfe : ∀ l : List Expr, x ∉ l.foldr (fun e acc => e.ids ∪ acc) ∅ →
              ∀ e ∈ l, x ∉ e.ids := by
            intro l; induction l with
            | nil => intro _ _ hm; cases hm
            | cons b bs ihe =>
                intro hnb w hw
                simp only [List.foldr_cons, Finset.mem_union, not_or] at hnb
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact hnb.1
                · exact ihe hnb.2 w hw'
          exact hfe es hxK.2 a h3

private theorem split_vals_cons_eq_append {vs : List Val} {e e' : Expr}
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

private theorem multiset_add_eq_singleton_not_alloc {r : Resource} {h₁ h₂ a : Heap}
    (hnot : r ∉ a) (heq : h₁ + a = h₂ + {r}) :
    ∃ h₃, h₁ = h₃ + {r} ∧ h₂ = h₃ + a := by
  have hr : r ∈ h₁ := by
    have hmem : r ∈ h₁ + a := by rw [heq]; simp
    exact (Multiset.mem_add.mp hmem).resolve_right hnot
  obtain ⟨h₃, rfl⟩ := Multiset.exists_cons_of_mem hr
  refine ⟨h₃, by rw [Multiset.add_comm, Multiset.singleton_add], ?_⟩
  have h1 : (h₃ + a) + {r} = h₂ + {r} := by
    rw [← Multiset.singleton_add] at heq
    rw [heap_add_right_comm, Multiset.add_comm h₃ {r}]
    exact heq
  exact (heap_add_cancel_right h1).symm

private theorem mem_objPtr_renameId_ids {π : ℕ ≃ ℕ} {x : ℕ} (o : ObjPtr)
    (h : π.symm x ∈ o.ids) : x ∈ (o.renameId π).ids := by
  induction o with
  | alloc id _ =>
      simp only [ObjPtr.ids_alloc, Finset.mem_singleton] at h
      simp only [ObjPtr.renameId_alloc, ObjPtr.ids_alloc, Finset.mem_singleton]
      exact (Equiv.symm_apply_eq π).mp h
  | sub o _ ih => exact ih h

private theorem mem_val_renameId_ids {π : ℕ ≃ ℕ} {x : ℕ} {v : Val}
    (hx : π.symm x ∈ v.ids) : x ∈ (v.renameId π).ids := by
  cases v with
  | null => cases hx
  | obj o => exact mem_objPtr_renameId_ids o hx

private theorem mem_heap_renameId_ids {π : ℕ ≃ ℕ} {x : ℕ} {h : Heap}
    (hx : π.symm x ∈ h.ids) : x ∈ (h.renameId π).ids := by
  rw [mem_heap_ids_iff] at hx ⊢
  rcases hx with ⟨r, hr, hxr⟩
  refine ⟨r.renameId π, Multiset.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
  cases r with
  | alloc id =>
      simp only [Resource.ids_alloc, Finset.mem_singleton] at hxr
      simp only [Resource.renameId_alloc, Resource.ids_alloc, Finset.mem_singleton]
      exact (Equiv.symm_apply_eq π).mp hxr
  | cted o _ | dyn o _ =>
      exact mem_objPtr_renameId_ids o hxr
  | field o _ v =>
      simp only [Resource.ids_field, Finset.mem_union] at hxr
      simp only [Resource.renameId_field, Resource.ids_field, Finset.mem_union]
      exact hxr.elim (fun h => .inl (mem_objPtr_renameId_ids o h))
        (fun h => .inr (mem_val_renameId_ids h))

private theorem divGuarded_expr_ne_val {prog : Program} {X : Set DivGoal} {h : Heap} {e : Expr}
    (hd : DivGuarded prog X (.expr h e)) (w : Val) : e ≠ .val w :=
  fun heq => by rw [heq] at hd; exact divExprs_val_not_mem hd

/-! ### Generalized Expression-Context Soundness (`ExprCtx`) -/

private theorem hcontext_expr_aux {prog : Program} {X : Set DivGoal}
    (heqX : DivEquiv prog X) (hstripX : DivStripAlloc X)
    {P Q : Asn} {e : Expr}
    (he : SemExprG prog X P e Q)
    (K : ExprCtx) :
    ∀ (S_post : Finset ℕ) (FinalPost : Heap → Heap → Val → Prop),
      (∀ a h_f h_out w, IsAllocHeap a →
        FinalPost (h_f + a) (h_out + a) w → FinalPost h_f h_out w) →
      (∀ π h_f h_out w, FixesProg prog π → (∀ id ∈ S_post, π id = id) →
        FinalPost h_f h_out w →
        FinalPost (h_f.renameId π) (h_out.renameId π) (w.renameId π)) →
      (∀ v h h_f, Satisfies prog h (Q.subst varResult (.val v)) →
        DivGuarded prog X (.expr (h + h_f) (K.plug (.val v))) ∨
          ∃ h_out w, EvalExpr prog (h + h_f) (K.plug (.val v)) h_out w ∧
            FinalPost h_f h_out w) →
      ∀ h h_f, Satisfies prog h P →
        DivGuarded prog X (.expr (h + h_f) (K.plug e)) ∨
          ∃ h_out w, EvalExpr prog (h + h_f) (K.plug e) h_out w ∧
            FinalPost h_f h_out w := by
  induction K with
  | hole =>
      intro S_post FinalPost _ _ hK h h_f hp
      rcases he h h_f hp with hdiv | ⟨h', v, hev, hq⟩
      · exact .inl hdiv
      · rcases hK v h' h_f hq with hdivK | ⟨h_out, w, hevK, hpost⟩
        · exact absurd hdivK divExprs_val_not_mem
        · obtain ⟨rfl, hw⟩ := evalExpr_val_inv hevK
          exact .inr ⟨h' + h_f, w, hw ▸ hev, hpost⟩
  | field K' f ih =>
      intro S_post FinalPost hP_strip hP_equiv hK h h_f hp
      let Post' : Heap → Heap → Val → Prop := fun hf hout w =>
        ∃ o hrem vf, w = .obj o ∧ hout = hrem + {Resource.field o f vf} ∧ FinalPost hf hout vf
      have hstrip' : ∀ a hf hout w, IsAllocHeap a →
          Post' (hf + a) (hout + a) w → Post' hf hout w := by
        rintro a hf hout w ha ⟨o, hrem, vf, rfl, heq, hfp⟩
        have hnot : Resource.field o f vf ∉ a := fun hm => by
          obtain ⟨_, hc⟩ := ha _ hm; cases hc
        obtain ⟨h3, rfl, rfl⟩ := multiset_add_eq_singleton_not_alloc hnot heq
        exact ⟨o, h3, vf, rfl, rfl, hP_strip a hf _ vf ha hfp⟩
      have hequiv' : ∀ π hf hout w, FixesProg prog π → (∀ id ∈ S_post, π id = id) →
          Post' hf hout w → Post' (hf.renameId π) (hout.renameId π) (w.renameId π) := by
        rintro π hf hout w hfix hS ⟨o, hrem, vf, rfl, rfl, hfp⟩
        exact ⟨o.renameId π, hrem.renameId π, vf.renameId π, rfl, by simp,
          hP_equiv π hf _ vf hfix hS hfp⟩
      have hK' : ∀ v h₀ hf₀, Satisfies prog h₀ (Q.subst varResult (.val v)) →
          DivGuarded prog X (.expr (h₀ + hf₀) (K'.plug (.val v))) ∨
            ∃ hout w, EvalExpr prog (h₀ + hf₀) (K'.plug (.val v)) hout w ∧
              Post' hf₀ hout w := by
        intro v h₀ hf₀ hq
        rcases hK v h₀ hf₀ hq with hdiv | ⟨hout, w, hev, hfp⟩
        · cases hdiv with
          | lookup hd => exact .inl hd
        · cases hev with
          | lookup hev' => exact .inr ⟨_, _, hev', ⟨_, _, _, rfl, rfl, hfp⟩⟩
      rcases ih S_post Post' hstrip' hequiv' hK' h h_f hp with hdiv | ⟨hout, w, hev, hpost'⟩
      · exact .inl (.lookup hdiv)
      · rcases hpost' with ⟨o, hrem, vf, rfl, rfl, hfp⟩
        exact .inr ⟨_, vf, .lookup hev, hfp⟩
  | upcast C K' ih =>
      intro S_post FinalPost hP_strip hP_equiv hK h h_f hp
      let Post' : Heap → Heap → Val → Prop := fun hf hout w =>
        ∃ o, w = .obj o ∧ DirectBase prog o.staticType C ∧ FinalPost hf hout (.obj (.sub o C))
      have hstrip' : ∀ a hf hout w, IsAllocHeap a →
          Post' (hf + a) (hout + a) w → Post' hf hout w := by
        rintro a hf hout w ha ⟨o, rfl, hdb, hfp⟩
        exact ⟨o, rfl, hdb, hP_strip a hf hout _ ha hfp⟩
      have hequiv' : ∀ π hf hout w, FixesProg prog π → (∀ id ∈ S_post, π id = id) →
          Post' hf hout w → Post' (hf.renameId π) (hout.renameId π) (w.renameId π) := by
        rintro π hf hout w hfix hS ⟨o, rfl, hdb, hfp⟩
        exact ⟨o.renameId π, rfl, by simpa using hdb, hP_equiv π hf hout _ hfix hS hfp⟩
      have hK' : ∀ v h₀ hf₀, Satisfies prog h₀ (Q.subst varResult (.val v)) →
          DivGuarded prog X (.expr (h₀ + hf₀) (K'.plug (.val v))) ∨
            ∃ hout w, EvalExpr prog (h₀ + hf₀) (K'.plug (.val v)) hout w ∧
              Post' hf₀ hout w := by
        intro v h₀ hf₀ hq
        rcases hK v h₀ hf₀ hq with hdiv | ⟨hout, w, hev, hfp⟩
        · cases hdiv with
          | upcast hd => exact .inl hd
        · cases hev with
          | upcast hev' hst hdb =>
              exact .inr ⟨hout, _, hev', ⟨_, rfl, hst.symm ▸ hdb, hfp⟩⟩
      rcases ih S_post Post' hstrip' hequiv' hK' h h_f hp with hdiv | ⟨hout, w, hev, hpost'⟩
      · exact .inl (.upcast hdiv)
      · rcases hpost' with ⟨o, rfl, hdb, hfp⟩
        exact .inr ⟨hout, .obj (.sub o C), .upcast hev rfl hdb, hfp⟩
  | new C vs K' es ih =>
      intro S_post FinalPost hP_strip hP_equiv hK h h_f hp
      let S_k : Finset ℕ := (ExprCtx.new C vs K' es).ids
      let S_post' : Finset ℕ := S_post ∪ S_k
      let Post' : Heap → Heap → Val → Prop := fun hf hout w =>
        ∀ id : ℕ, id ∉ prog.classIds ∪ hf.ids ∪ hout.ids ∪ w.ids ∪ S_post' →
          DivGuarded prog X (.ctor (hout + {Resource.alloc id}) (.alloc id C) C
            (vs.map .val ++ .val w :: es)) ∨
          ∃ hc, EvalCtor prog (hout + {Resource.alloc id}) (.alloc id C) C
            (vs.map .val ++ .val w :: es) hc ∧
            FinalPost hf (hc + {Resource.cted (.alloc id C) C}) (.obj (.alloc id C))
      have hvs_sub : ∀ id ∈ vs.foldr (fun v acc => v.ids ∪ acc) ∅, id ∈ S_post' := fun id hid =>
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ hid))
      have hes_sub : ∀ id ∈ es.foldr (fun e acc => e.ids ∪ acc) ∅, id ∈ S_post' := fun id hid =>
        Finset.mem_union_right _ (Finset.mem_union_right _ hid)
      have hswap_post : ∀ {id₁ id₂ : ℕ} {hf hout : Heap} {w : Val},
          id₁ ∉ prog.classIds ∪ hf.ids ∪ hout.ids ∪ w.ids ∪ S_post' →
          id₂ ∉ prog.classIds ∪ hf.ids ∪ hout.ids ∪ w.ids ∪ S_post' →
          (DivGuarded prog X (.ctor (hout + {Resource.alloc id₁}) (.alloc id₁ C) C
            (vs.map .val ++ .val w :: es)) ∨
          ∃ hc, EvalCtor prog (hout + {Resource.alloc id₁}) (.alloc id₁ C) C
            (vs.map .val ++ .val w :: es) hc ∧
            FinalPost hf (hc + {Resource.cted (.alloc id₁ C) C}) (.obj (.alloc id₁ C))) →
          DivGuarded prog X (.ctor (hout + {Resource.alloc id₂}) (.alloc id₂ C) C
            (vs.map .val ++ .val w :: es)) ∨
          ∃ hc, EvalCtor prog (hout + {Resource.alloc id₂}) (.alloc id₂ C) C
            (vs.map .val ++ .val w :: es) hc ∧
            FinalPost hf (hc + {Resource.cted (.alloc id₂ C) C}) (.obj (.alloc id₂ C)) := by
        intro id₁ id₂ hf hout w hid₁ hid₂ hres
        simp only [Finset.mem_union, not_or] at hid₁ hid₂
        let π : ℕ ≃ ℕ := Equiv.swap id₁ id₂
        have hfix : FixesProg prog π :=
          swap_eq_self_of_not_mem hid₁.1.1.1.1 hid₂.1.1.1.1
        have hS : ∀ id ∈ S_post, π id = id :=
          swap_eq_self_of_not_mem (fun hm => hid₁.2 (Finset.mem_union_left _ hm))
            (fun hm => hid₂.2 (Finset.mem_union_left _ hm))
        have hhf : hf.renameId π = hf :=
          Heap.renameId_eq_self (swap_eq_self_of_not_mem hid₁.1.1.1.2 hid₂.1.1.1.2)
        have hhout : hout.renameId π = hout :=
          Heap.renameId_eq_self (swap_eq_self_of_not_mem hid₁.1.1.2 hid₂.1.1.2)
        have hw : w.renameId π = w :=
          Val.renameId_eq_self (swap_eq_self_of_not_mem hid₁.1.2 hid₂.1.2)
        have hvs : vs.map (Val.renameId π) = vs :=
          list_map_val_renameId_eq_self
            (swap_eq_self_of_not_mem (fun hm => hid₁.2 (hvs_sub _ hm))
              (fun hm => hid₂.2 (hvs_sub _ hm)))
        have hes : es.map (Expr.renameId π) = es :=
          list_map_expr_renameId_eq_self
            (swap_eq_self_of_not_mem (fun hm => hid₁.2 (hes_sub _ hm))
              (fun hm => hid₂.2 (hes_sub _ hm)))
        have hargs : (vs.map Expr.val ++ Expr.val w :: es).map (Expr.renameId π) =
            vs.map Expr.val ++ Expr.val w :: es := by
          simp only [List.map_append, List.map_cons, list_map_expr_val_renameId, hvs,
            Expr.renameId_val, hw, hes]
        rcases hres with hdiv | ⟨hc, hct, hfp⟩
        · left
          have h1 := divGuarded_renameId heqX hfix hdiv
          simp only [DivGoal.renameId_ctor, Heap.renameId_add, Heap.renameId_singleton,
            Resource.renameId_alloc, ObjPtr.renameId_alloc, hhout, hargs, π,
            Equiv.swap_apply_left] at h1
          exact h1
        · right
          have h1 := evalCtor_renameId hfix hct
          simp only [Heap.renameId_add, Heap.renameId_singleton, Resource.renameId_alloc,
            ObjPtr.renameId_alloc, hhout, hargs, π, Equiv.swap_apply_left] at h1
          have h2 := hP_equiv π hf _ _ hfix hS hfp
          simp only [Heap.renameId_add, Heap.renameId_singleton, Resource.renameId_cted,
            ObjPtr.renameId_alloc, Val.renameId_obj, hhf, π, Equiv.swap_apply_left] at h2
          exact ⟨hc.renameId π, h1, h2⟩
      have hstrip' : ∀ a hf hout w, IsAllocHeap a →
          Post' (hf + a) (hout + a) w → Post' hf hout w := by
        intro a hf hout w ha hpa id hid
        obtain ⟨idf, hidf⟩ := exists_fresh_id
          (prog.classIds ∪ (hf + a).ids ∪ (hout + a).ids ∪ w.ids ∪ S_post' ∪ hf.ids ∪ hout.ids)
        simp only [Finset.mem_union, not_or] at hidf
        have hidf_pa : idf ∉ prog.classIds ∪ (hf + a).ids ∪ (hout + a).ids ∪ w.ids ∪ S_post' := by
          simp only [Finset.mem_union, not_or]
          exact ⟨⟨⟨⟨hidf.1.1.1.1.1.1, hidf.1.1.1.1.1.2⟩, hidf.1.1.1.1.2⟩,
            hidf.1.1.1.2⟩, hidf.1.1.2⟩
        have hidf_p : idf ∉ prog.classIds ∪ hf.ids ∪ hout.ids ∪ w.ids ∪ S_post' := by
          simp only [Finset.mem_union, not_or]
          exact ⟨⟨⟨⟨hidf.1.1.1.1.1.1, hidf.1.2⟩, hidf.2⟩, hidf.1.1.1.2⟩, hidf.1.1.2⟩
        apply hswap_post hidf_p hid
        rcases hpa idf hidf_pa with hdiv | ⟨hc, hct, hfp⟩
        · left
          have hdiv' : DivGuarded prog X (DivGoal.addHeap a
              (.ctor (hout + {Resource.alloc idf}) (.alloc idf C) C
                (vs.map .val ++ .val w :: es))) := by
            simp only [DivGoal.addHeap_ctor]
            rwa [heap_add_right_comm hout {Resource.alloc idf} a]
          exact divGuarded_stripAlloc hstripX ha hdiv'
        · right
          have hct' : EvalCtor prog ((hout + {Resource.alloc idf}) + a) (.alloc idf C) C
              (vs.map .val ++ .val w :: es) hc := by
            rwa [heap_add_right_comm hout {Resource.alloc idf} a]
          obtain ⟨hc', rfl, hct''⟩ := evalCtor_stripAlloc ha hct'
          have hfp' : FinalPost (hf + a)
              ((hc' + {Resource.cted (.alloc idf C) C}) + a) (.obj (.alloc idf C)) := by
            rwa [heap_add_right_comm hc' {Resource.cted (.alloc idf C) C} a]
          exact ⟨hc', hct'', hP_strip a hf _ _ ha hfp'⟩
      have hequiv' : ∀ π hf hout w, FixesProg prog π → (∀ id ∈ S_post', π id = id) →
          Post' hf hout w → Post' (hf.renameId π) (hout.renameId π) (w.renameId π) := by
        intro π hf hout w hfix hS' hpost id hid
        simp only [Finset.mem_union, not_or] at hid
        have hS : ∀ k ∈ S_post, π k = k := fun k hk => hS' k (Finset.mem_union_left _ hk)
        have hvs : vs.map (Val.renameId π) = vs :=
          list_map_val_renameId_eq_self (fun k hk => hS' k (hvs_sub k hk))
        have hes : es.map (Expr.renameId π) = es :=
          list_map_expr_renameId_eq_self (fun k hk => hS' k (hes_sub k hk))
        have hargs : (vs.map Expr.val ++ Expr.val w :: es).map (Expr.renameId π) =
            vs.map Expr.val ++ Expr.val (w.renameId π) :: es := by
          simp only [List.map_append, List.map_cons, list_map_expr_val_renameId, hvs,
            Expr.renameId_val, hes]
        have hsym_id : π.symm id ∉ prog.classIds ∪ hf.ids ∪ hout.ids ∪ w.ids ∪ S_post' := by
          simp only [Finset.mem_union, not_or]
          refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
          · intro hm
            have h := hfix _ hm; rw [Equiv.apply_symm_apply] at h
            exact hid.1.1.1.1 (h ▸ hm)
          · intro hm; exact hid.1.1.1.2 (mem_heap_renameId_ids hm)
          · intro hm; exact hid.1.1.2 (mem_heap_renameId_ids hm)
          · intro hm; exact hid.1.2 (mem_val_renameId_ids hm)
          · intro hm
            have h := hS' _ hm; rw [Equiv.apply_symm_apply] at h
            exact hid.2 (h ▸ hm)
        rcases hpost (π.symm id) hsym_id with hdiv | ⟨hc, hct, hfp⟩
        · left
          have h1 := divGuarded_renameId heqX hfix hdiv
          simp only [DivGoal.renameId_ctor, Heap.renameId_add, Heap.renameId_singleton,
            Resource.renameId_alloc, ObjPtr.renameId_alloc, hargs, Equiv.apply_symm_apply] at h1
          exact h1
        · right
          have h1 := evalCtor_renameId hfix hct
          simp only [Heap.renameId_add, Heap.renameId_singleton, Resource.renameId_alloc,
            ObjPtr.renameId_alloc, hargs, Equiv.apply_symm_apply] at h1
          have h2 := hP_equiv π hf _ _ hfix hS hfp
          simp only [Heap.renameId_add, Heap.renameId_singleton, Resource.renameId_cted,
            ObjPtr.renameId_alloc, Val.renameId_obj, Equiv.apply_symm_apply] at h2
          exact ⟨hc.renameId π, h1, h2⟩
      have hK' : ∀ v h₀ hf₀, Satisfies prog h₀ (Q.subst varResult (.val v)) →
          DivGuarded prog X (.expr (h₀ + hf₀) (K'.plug (.val v))) ∨
            ∃ hout w, EvalExpr prog (h₀ + hf₀) (K'.plug (.val v)) hout w ∧
              Post' hf₀ hout w := by
        intro v h₀ hf₀ hq
        let S_big : Finset ℕ := prog.classIds ∪ h₀.ids ∪ hf₀.ids ∪ S_post' ∪ v.ids
        let af : Heap := allocFinset S_big
        have haf : IsAllocHeap af := isAllocHeap_allocFinset S_big
        rcases hK v h₀ (hf₀ + af) hq with hdiv | ⟨hfin, wfin, hev, hfp⟩
        · cases hdiv with
          | @new _ _ _ id' hfresh hdivCtor =>
              have hid'_not_S : id' ∉ S_big := fun hm => by
                apply hfresh
                rw [← Multiset.add_assoc]
                exact Multiset.mem_add.mpr (.inr (mem_allocFinset_iff.mpr hm))
              have hid'_parts := hid'_not_S
              simp only [S_big, Finset.mem_union, not_or] at hid'_parts
              let abig : Heap := af + {Resource.alloc id'}
              have habig : IsAllocHeap abig := isAllocHeap_add haf (isAllocHeap_singleton id')
              have hid'_in_abig : Resource.alloc id' ∈ abig :=
                Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))
              have hxK'v : id' ∉ (K'.plug (.val v)).ids :=
                not_mem_exprCtx_plug_ids
                  (fun hm => hid'_parts.1.2 (Finset.mem_union_right _
                    (Finset.mem_union_left _ (Finset.mem_union_right _ hm))))
                  (by simp only [Expr.ids_val]; exact hid'_parts.2)
              have hxh0 : id' ∉ (h₀ + hf₀).ids :=
                not_mem_heap_add_ids.mpr ⟨hid'_parts.1.1.1.2, hid'_parts.1.1.2⟩
              have hheapEq : h₀ + (hf₀ + af) + {Resource.alloc id'} = (h₀ + hf₀) + abig := by
                simp only [abig, Multiset.add_assoc]
              cases hdivCtor with
              | ctorArgs hargs hevs hd0 =>
                  rcases split_vals_cons_eq_append hargs (divGuarded_expr_ne_val hd0) with
                    ⟨rfl, rfl, rfl⟩ | ⟨es₁', rfl, rfl⟩
                  · left
                    obtain ⟨rfl, _⟩ := evalExprs_vals_inv hevs
                    rw [hheapEq] at hd0
                    exact divGuarded_stripAlloc hstripX habig hd0
                  · right
                    obtain ⟨hmid, ws1, ws2, _, hev1, hev2⟩ := evalExprs_append.mp hevs
                    obtain ⟨rfl, _⟩ := evalExprs_vals_inv hev1
                    cases hev2 with
                    | @cons _ h3 _ _ _ w vs' hevK' hevRest =>
                        rw [hheapEq] at hevK'
                        obtain ⟨hout, rfl, hevK'', hxhout, hxw⟩ :=
                          evalExpr_stripAlloc_avoids habig hid'_in_abig hid'_parts.1.1.1.1
                            hevK' hxh0 hxK'v
                        refine ⟨hout, w, hevK'', fun id hid => ?_⟩
                        have hid'_out :
                            id' ∉ prog.classIds ∪ hf₀.ids ∪ hout.ids ∪ w.ids ∪ S_post' := by
                          simp only [Finset.mem_union, not_or]
                          exact ⟨⟨⟨⟨hid'_parts.1.1.1.1, hid'_parts.1.1.2⟩, hxhout⟩, hxw⟩,
                            hid'_parts.1.2⟩
                        apply hswap_post hid'_out hid
                        left
                        apply divGuarded_stripAlloc hstripX haf
                        simp only [DivGoal.addHeap_ctor]
                        have heq_ab : hout + {Resource.alloc id'} + af = hout + abig := by
                          simp only [abig]
                          rw [Multiset.add_assoc, Multiset.add_comm {Resource.alloc id'} af]
                        rw [heq_ab]
                        have hevAll : EvalExprs prog (hout + abig)
                            (vs.map .val ++ [.val w] ++ es₁') _ ((vs ++ [w]) ++ vs') :=
                          evalExprs_append.mpr ⟨hout + abig, vs ++ [w], vs', rfl,
                            evalExprs_append.mpr ⟨hout + abig, vs, [w], rfl,
                              evalExprs_vals vs, .cons .val .nil⟩, hevRest⟩
                        exact .ctorArgs (es₁ := vs.map .val ++ [.val w] ++ es₁')
                          (by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
                          hevAll hd0
              | ctorBases hcls hname hargs hlen hdb =>
                  right
                  obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp hargs
                  obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
                  subst ws1
                  cases hev2 with
                  | @cons _ h3 _ _ _ w ws' hevK' hevRest =>
                      rw [hheapEq] at hevK'
                      obtain ⟨hout, rfl, hevK'', hxhout, hxw⟩ :=
                        evalExpr_stripAlloc_avoids habig hid'_in_abig hid'_parts.1.1.1.1
                          hevK' hxh0 hxK'v
                      refine ⟨hout, w, hevK'', fun id hid => ?_⟩
                      have hid'_out :
                          id' ∉ prog.classIds ∪ hf₀.ids ∪ hout.ids ∪ w.ids ∪ S_post' := by
                        simp only [Finset.mem_union, not_or]
                        exact ⟨⟨⟨⟨hid'_parts.1.1.1.1, hid'_parts.1.1.2⟩, hxhout⟩, hxw⟩,
                          hid'_parts.1.2⟩
                      apply hswap_post hid'_out hid
                      left
                      have hctor_af : DivGuarded prog X (DivGoal.addHeap af
                          (.ctor (hout + {Resource.alloc id'}) (.alloc id' C) C
                            (vs.map .val ++ .val w :: es))) := by
                        simp only [DivGoal.addHeap_ctor]
                        have heq_ab : hout + {Resource.alloc id'} + af = hout + abig := by
                          simp only [abig]
                          rw [Multiset.add_assoc, Multiset.add_comm {Resource.alloc id'} af]
                        rw [heq_ab]
                        refine .ctorBases hcls hname ?_ hlen hdb
                        exact evalExprs_append.mpr ⟨hout + abig, vs, w :: ws', rfl,
                          evalExprs_vals vs, .cons .val hevRest⟩
                      exact divGuarded_stripAlloc hstripX haf hctor_af
              | ctorBody hcls hname hargs hlen hbases hdb =>
                  right
                  obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp hargs
                  obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
                  subst ws1
                  cases hev2 with
                  | @cons _ h3 _ _ _ w ws' hevK' hevRest =>
                      rw [hheapEq] at hevK'
                      obtain ⟨hout, rfl, hevK'', hxhout, hxw⟩ :=
                        evalExpr_stripAlloc_avoids habig hid'_in_abig hid'_parts.1.1.1.1
                          hevK' hxh0 hxK'v
                      refine ⟨hout, w, hevK'', fun id hid => ?_⟩
                      have hid'_out :
                          id' ∉ prog.classIds ∪ hf₀.ids ∪ hout.ids ∪ w.ids ∪ S_post' := by
                        simp only [Finset.mem_union, not_or]
                        exact ⟨⟨⟨⟨hid'_parts.1.1.1.1, hid'_parts.1.1.2⟩, hxhout⟩, hxw⟩,
                          hid'_parts.1.2⟩
                      apply hswap_post hid'_out hid
                      left
                      have hctor_af : DivGuarded prog X (DivGoal.addHeap af
                          (.ctor (hout + {Resource.alloc id'}) (.alloc id' C) C
                            (vs.map .val ++ .val w :: es))) := by
                        simp only [DivGoal.addHeap_ctor]
                        have heq_ab : hout + {Resource.alloc id'} + af = hout + abig := by
                          simp only [abig]
                          rw [Multiset.add_assoc, Multiset.add_comm {Resource.alloc id'} af]
                        rw [heq_ab]
                        refine .ctorBody hcls hname ?_ hlen hbases hdb
                        exact evalExprs_append.mpr ⟨hout + abig, vs, w :: ws', rfl,
                          evalExprs_vals vs, .cons .val hevRest⟩
                      exact divGuarded_stripAlloc hstripX haf hctor_af
        · right
          cases hev with
          | @new _ hc' _ _ id' hfresh hctor =>
              have hid'_not_S : id' ∉ S_big := fun hm => by
                apply hfresh
                rw [← Multiset.add_assoc]
                exact Multiset.mem_add.mpr (.inr (mem_allocFinset_iff.mpr hm))
              have hid'_parts := hid'_not_S
              simp only [S_big, Finset.mem_union, not_or] at hid'_parts
              let abig : Heap := af + {Resource.alloc id'}
              have habig : IsAllocHeap abig := isAllocHeap_add haf (isAllocHeap_singleton id')
              have hid'_in_abig : Resource.alloc id' ∈ abig :=
                Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))
              have hxK'v : id' ∉ (K'.plug (.val v)).ids :=
                not_mem_exprCtx_plug_ids
                  (fun hm => hid'_parts.1.2 (Finset.mem_union_right _
                    (Finset.mem_union_left _ (Finset.mem_union_right _ hm))))
                  (by simp only [Expr.ids_val]; exact hid'_parts.2)
              have hxh0 : id' ∉ (h₀ + hf₀).ids :=
                not_mem_heap_add_ids.mpr ⟨hid'_parts.1.1.1.2, hid'_parts.1.1.2⟩
              have hheapEq : h₀ + (hf₀ + af) + {Resource.alloc id'} = (h₀ + hf₀) + abig := by
                simp only [abig, Multiset.add_assoc]
              cases hctor with
              | construct hcls hname hargs hlen hbases hbody =>
                  obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp hargs
                  obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
                  subst ws1
                  cases hev2 with
                  | @cons _ h3 _ _ _ w ws' hevK' hevRest =>
                      rw [hheapEq] at hevK'
                      obtain ⟨hout, rfl, hevK'', hxhout, hxw⟩ :=
                        evalExpr_stripAlloc_avoids habig hid'_in_abig hid'_parts.1.1.1.1
                          hevK' hxh0 hxK'v
                      refine ⟨hout, w, hevK'', fun id hid => ?_⟩
                      have hid'_out :
                          id' ∉ prog.classIds ∪ hf₀.ids ∪ hout.ids ∪ w.ids ∪ S_post' := by
                        simp only [Finset.mem_union, not_or]
                        exact ⟨⟨⟨⟨hid'_parts.1.1.1.1, hid'_parts.1.1.2⟩, hxhout⟩, hxw⟩,
                          hid'_parts.1.2⟩
                      apply hswap_post hid'_out hid
                      right
                      have hctor_af : EvalCtor prog ((hout + {Resource.alloc id'}) + af)
                          (.alloc id' C) C (vs.map .val ++ .val w :: es) hc' := by
                        have heq_ab : hout + {Resource.alloc id'} + af = hout + abig := by
                          simp only [abig]
                          rw [Multiset.add_assoc, Multiset.add_comm {Resource.alloc id'} af]
                        rw [heq_ab]
                        refine .construct hcls hname ?_ hlen hbases hbody
                        exact evalExprs_append.mpr ⟨hout + abig, vs, w :: ws', rfl,
                          evalExprs_vals vs, .cons .val hevRest⟩
                      obtain ⟨hc'', rfl, hct''⟩ := evalCtor_stripAlloc haf hctor_af
                      have hfp' : FinalPost (hf₀ + af)
                          ((hc'' + {Resource.cted (.alloc id' C) C}) + af)
                          (.obj (.alloc id' C)) := by
                        rwa [heap_add_right_comm hc'' {Resource.cted (.alloc id' C) C} af]
                      exact ⟨hc'', hct'', hP_strip af hf₀ _ _ haf hfp'⟩
      -- Now run IH on `K'` with `Post'` at `(h, h_f)`!
      let S_fresh : Finset ℕ :=
        prog.classIds ∪ h.ids ∪ h_f.ids ∪ e.ids ∪ S_post'
      obtain ⟨id, hid⟩ := exists_fresh_id S_fresh
      have hid_parts := hid
      simp only [S_fresh, Finset.mem_union, not_or] at hid_parts
      have hfr_init : Resource.alloc id ∉ h + h_f :=
        alloc_not_mem_of_not_mem_ids
          (not_mem_heap_add_ids.mpr ⟨hid_parts.1.1.1.2, hid_parts.1.1.2⟩)
      have ha_id : IsAllocHeap ({Resource.alloc id} : Heap) := isAllocHeap_singleton id
      rcases ih S_post' Post' hstrip' hequiv' hK' h (h_f + {Resource.alloc id}) hp with
        hdiv | ⟨hout_id, w, hev_id, hpost'⟩
      · left
        have hdiv' : DivGuarded prog X
            (.expr ((h + h_f) + {Resource.alloc id}) (K'.plug e)) := by
          rwa [Multiset.add_assoc]
        exact .new hfr_init (.ctorArgs (es₁ := vs.map .val) rfl (evalExprs_vals vs) hdiv')
      · have hev_id' : EvalExpr prog ((h + h_f) + {Resource.alloc id}) (K'.plug e) hout_id w := by
          rwa [Multiset.add_assoc]
        have hxK'e : id ∉ (K'.plug e).ids :=
          not_mem_exprCtx_plug_ids
            (fun hm => hid_parts.2 (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_union_right _ hm))))
            hid_parts.1.2
        have hxhhf : id ∉ (h + h_f).ids :=
          not_mem_heap_add_ids.mpr ⟨hid_parts.1.1.1.2, hid_parts.1.1.2⟩
        obtain ⟨hout, rfl, hev_plain, hxhout, hxw⟩ :=
          evalExpr_stripAlloc_avoids ha_id (Multiset.mem_singleton_self _)
            hid_parts.1.1.1.1 hev_id' hxhhf hxK'e
        have hpost'' : Post' h_f hout w := hstrip' {Resource.alloc id} h_f hout w ha_id hpost'
        have hid_out : id ∉ prog.classIds ∪ h_f.ids ∪ hout.ids ∪ w.ids ∪ S_post' := by
          simp only [Finset.mem_union, not_or]
          exact ⟨⟨⟨⟨hid_parts.1.1.1.1, hid_parts.1.1.2⟩, hxhout⟩, hxw⟩, hid_parts.2⟩
        rcases hpost'' id hid_out with hdivC | ⟨hc, hct, hfp⟩
        · left
          cases hdivC with
          | ctorArgs hargs hevs hd0 =>
              rcases split_vals_cons_eq_append hargs (divGuarded_expr_ne_val hd0) with
                ⟨_, heq, _⟩ | ⟨es₁', rfl, rfl⟩
              · exact absurd heq (divGuarded_expr_ne_val hd0 w)
              · obtain ⟨hmid, ws1, ws2, _, hev1, hev2⟩ := evalExprs_append.mp hevs
                obtain ⟨rfl, _⟩ := evalExprs_vals_inv hev1
                cases hev2 with
                | @cons _ _ _ _ _ v_val vs_rest hevw hevRest =>
                    obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hevw
                    have hevAll : EvalExprs prog ((h + h_f) + {Resource.alloc id})
                        (vs.map .val ++ K'.plug e :: es₁') _ (vs ++ v_val :: vs_rest) :=
                      evalExprs_append.mpr ⟨(h + h_f) + {Resource.alloc id}, vs, v_val :: vs_rest,
                        rfl, evalExprs_vals vs, .cons hev_id' hevRest⟩
                    exact .new hfr_init (.ctorArgs (es₁ := vs.map .val ++ K'.plug e :: es₁')
                      (by simp only [List.append_assoc, List.cons_append]; rfl)
                      hevAll hd0)
          | ctorBases hcls hname hargs hlen hdb =>
              obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp hargs
              obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
              subst ws1
              cases hev2 with
              | cons hevw hevRest =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hevw
                  refine .new hfr_init (.ctorBases hcls hname ?_ hlen hdb)
                  exact evalExprs_append.mpr ⟨(h + h_f) + {Resource.alloc id}, vs, _, rfl,
                    evalExprs_vals vs, .cons hev_id' hevRest⟩
          | ctorBody hcls hname hargs hlen hbases hdb =>
              obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp hargs
              obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
              subst ws1
              cases hev2 with
              | cons hevw hevRest =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hevw
                  refine .new hfr_init (.ctorBody hcls hname ?_ hlen hbases hdb)
                  exact evalExprs_append.mpr ⟨(h + h_f) + {Resource.alloc id}, vs, _, rfl,
                    evalExprs_vals vs, .cons hev_id' hevRest⟩
        · right
          cases hct with
          | construct hcls hname hargs hlen hbases hbody =>
              obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp hargs
              obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
              subst ws1
              cases hev2 with
              | cons hevw hevRest =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hevw
                  refine ⟨hc + {Resource.cted (.alloc id C) C}, .obj (.alloc id C),
                    .new hfr_init (.construct hcls hname ?_ hlen hbases hbody), hfp⟩
                  exact evalExprs_append.mpr ⟨(h + h_f) + {Resource.alloc id}, vs, _, rfl,
                    evalExprs_vals vs, .cons hev_id' hevRest⟩

/-- Evaluation-context soundness for expressions (`ExprCtx`) with respect to `DivGuarded prog X`. -/
theorem hcontext_expr_divGuarded {prog : Program} {X : Set DivGoal}
    (heqX : DivEquiv prog X) (hstripX : DivStripAlloc X)
    {P Q R : Asn} {e : Expr} {K : ExprCtx}
    (he : SemExprG prog X P e Q)
    (hK : ∀ v, SemExprG prog X (Q.subst varResult (.val v)) (K.plug (.val v)) R) :
    SemExprG prog X P (K.plug e) R := by
  let FinalPost : Heap → Heap → Val → Prop := fun hf hout w =>
    ∃ h', hout = h' + hf ∧ Satisfies prog h' (R.subst varResult (.val w))
  have hstrip : ∀ a hf hout w, IsAllocHeap a →
      FinalPost (hf + a) (hout + a) w → FinalPost hf hout w := by
    rintro a hf hout w _ ⟨h', heq, hsat⟩
    rw [← Multiset.add_assoc] at heq
    exact ⟨h', heap_add_cancel_right heq, hsat⟩
  have hequiv : ∀ π hf hout w, FixesProg prog π → (∀ id ∈ R.ids, π id = id) →
      FinalPost hf hout w →
      FinalPost (hf.renameId π) (hout.renameId π) (w.renameId π) := by
    rintro π hf hout w hfix hR ⟨h', rfl, hsat⟩
    refine ⟨h'.renameId π, by simp, ?_⟩
    have hsub : (R.subst varResult (.val w)).renameId π =
        R.subst varResult (.val (w.renameId π)) := by
      simp only [Asn.subst_eq_substEnv]
      rw [asn_renameId_substEnv, Asn.renameId_eq_self hR]
      apply asn_substEnv_congr
      intro y; by_cases hy : y = varResult <;> simp [hy]
    rw [← hsub]
    exact (satisfies_renameId_iff hfix).mpr hsat
  have hK' : ∀ v h hf, Satisfies prog h (Q.subst varResult (.val v)) →
      DivGuarded prog X (.expr (h + hf) (K.plug (.val v))) ∨
        ∃ hout w, EvalExpr prog (h + hf) (K.plug (.val v)) hout w ∧ FinalPost hf hout w := by
    intro v h hf hq
    rcases hK v h hf hq with hdiv | ⟨h', w, hev, hsat⟩
    · exact .inl hdiv
    · exact .inr ⟨h' + hf, w, hev, ⟨h', rfl, hsat⟩⟩
  intro h h_f hp
  rcases hcontext_expr_aux heqX hstripX he K R.ids FinalPost hstrip hequiv hK' h h_f hp with
    hdiv | ⟨hout, w, hev, ⟨h', rfl, hsat⟩⟩
  · exact .inl hdiv
  · exact .inr ⟨h', w, hev, hsat⟩

/-! ### Command-Context Soundness (`CmdCtx`) -/

/-- Uniform helper lifting an expression context `K'` inside a command shell `wrapCmd`. -/
private theorem hcontext_cmd_lift {prog : Program} {X : Set DivGoal}
    (heqX : DivEquiv prog X) (hstripX : DivStripAlloc X)
    {P Q R : Asn} {e : Expr} {K' : ExprCtx}
    (he : SemExprG prog X P e Q)
    (S_shell : Finset ℕ)
    (wrapCmd : Expr → Cmd)
    (hwrap_ren : ∀ (π : ℕ ≃ ℕ) (e₀ : Expr), (∀ id ∈ S_shell, π id = id) →
      (wrapCmd e₀).renameId π = wrapCmd (e₀.renameId π))
    (hdiv_split : ∀ (h₀ : Heap) (e₀ : Expr),
      DivGuarded prog X (.cmd h₀ (wrapCmd e₀)) →
        DivGuarded prog X (.expr h₀ e₀) ∨
        ∃ hout w, EvalExpr prog h₀ e₀ hout w ∧
          DivGuarded prog X (.cmd hout (wrapCmd (.val w))))
    (heval_split : ∀ (h₀ hfin : Heap) (e₀ : Expr),
      EvalCmd prog h₀ (wrapCmd e₀) hfin →
        ∃ hout w, EvalExpr prog h₀ e₀ hout w ∧
          EvalCmd prog hout (wrapCmd (.val w)) hfin)
    (hdiv_join_e : ∀ (h₀ : Heap) (e₀ : Expr),
      DivGuarded prog X (.expr h₀ e₀) →
        DivGuarded prog X (.cmd h₀ (wrapCmd e₀)))
    (hdiv_join_c : ∀ (h₀ hout : Heap) (e₀ : Expr) (w : Val),
      EvalExpr prog h₀ e₀ hout w →
      DivGuarded prog X (.cmd hout (wrapCmd (.val w))) →
        DivGuarded prog X (.cmd h₀ (wrapCmd e₀)))
    (heval_join : ∀ (h₀ hout hfin : Heap) (e₀ : Expr) (w : Val),
      EvalExpr prog h₀ e₀ hout w →
      EvalCmd prog hout (wrapCmd (.val w)) hfin →
        EvalCmd prog h₀ (wrapCmd e₀) hfin)
    (hK : ∀ v, SemCmdG prog X (Q.subst varResult (.val v)) (wrapCmd (K'.plug (.val v))) R) :
    SemCmdG prog X P (wrapCmd (K'.plug e)) R := by
  let FinalPost : Heap → Heap → Val → Prop := fun hf hout w =>
    DivGuarded prog X (.cmd hout (wrapCmd (.val w))) ∨
      ∃ h', EvalCmd prog hout (wrapCmd (.val w)) (h' + hf) ∧ Satisfies prog h' R
  have hstrip : ∀ a hf hout w, IsAllocHeap a →
      FinalPost (hf + a) (hout + a) w → FinalPost hf hout w := by
    intro a hf hout w ha hfp
    rcases hfp with hdiv | ⟨h', hev, hsat⟩
    · exact .inl (divGuarded_stripAlloc hstripX ha hdiv)
    · obtain ⟨h'', heq, hev'⟩ := evalCmd_stripAlloc ha hev
      rw [← Multiset.add_assoc] at heq
      have hEq : h' + hf = h'' := heap_add_cancel_right heq
      subst hEq
      exact .inr ⟨h', hev', hsat⟩
  have hequiv : ∀ π hf hout w, FixesProg prog π → (∀ id ∈ R.ids ∪ S_shell, π id = id) →
      FinalPost hf hout w →
      FinalPost (hf.renameId π) (hout.renameId π) (w.renameId π) := by
    intro π hf hout w hfix hS hfp
    have hR : ∀ id ∈ R.ids, π id = id := fun id hid => hS id (Finset.mem_union_left _ hid)
    have hSh : ∀ id ∈ S_shell, π id = id := fun id hid => hS id (Finset.mem_union_right _ hid)
    rcases hfp with hdiv | ⟨h', hev, hsat⟩
    · left
      have h1 := divGuarded_renameId heqX hfix hdiv
      simp only [DivGoal.renameId_cmd, hwrap_ren π _ hSh, Expr.renameId_val] at h1
      exact h1
    · right
      have h1 := evalCmd_renameId hfix hev
      simp only [Heap.renameId_add, hwrap_ren π _ hSh, Expr.renameId_val] at h1
      have h2 := (satisfies_renameId_iff hfix).mpr hsat
      rw [Asn.renameId_eq_self hR] at h2
      exact ⟨h'.renameId π, h1, h2⟩
  have hK' : ∀ v h hf, Satisfies prog h (Q.subst varResult (.val v)) →
      DivGuarded prog X (.expr (h + hf) (K'.plug (.val v))) ∨
        ∃ hout w, EvalExpr prog (h + hf) (K'.plug (.val v)) hout w ∧ FinalPost hf hout w := by
    intro v h hf hq
    rcases hK v h hf hq with hdiv | ⟨h', hev, hsat⟩
    · rcases hdiv_split (h + hf) (K'.plug (.val v)) hdiv with hdE | ⟨hout, w, hevE, hdC⟩
      · exact .inl hdE
      · exact .inr ⟨hout, w, hevE, .inl hdC⟩
    · obtain ⟨hout, w, hevE, hevC⟩ := heval_split (h + hf) (h' + hf) (K'.plug (.val v)) hev
      exact .inr ⟨hout, w, hevE, .inr ⟨h', hevC, hsat⟩⟩
  intro h h_f hp
  rcases hcontext_expr_aux heqX hstripX he K' (R.ids ∪ S_shell) FinalPost hstrip hequiv hK'
      h h_f hp with hdivE | ⟨hout, w, hevE, hfp⟩
  · exact .inl (hdiv_join_e (h + h_f) (K'.plug e) hdivE)
  · rcases hfp with hdivC | ⟨h', hevC, hsat⟩
    · exact .inl (hdiv_join_c (h + h_f) hout (K'.plug e) w hevE hdivC)
    · exact .inr ⟨h', heval_join (h + h_f) hout (h' + h_f) (K'.plug e) w hevE hevC, hsat⟩

/-- Evaluation-context soundness for commands (`CmdCtx`) with respect to `DivGuarded prog X`. -/
theorem hcontext_cmd_divGuarded {prog : Program} {X : Set DivGoal}
    (heqX : DivEquiv prog X) (hstripX : DivStripAlloc X)
    {P Q R : Asn} {e : Expr} {K : CmdCtx}
    (he : SemExprG prog X P e Q)
    (hK : ∀ v, SemCmdG prog X (Q.subst varResult (.val v)) (K.plug (.val v)) R) :
    SemCmdG prog X P (K.plug e) R := by
  cases K with
  | delete K' =>
      refine hcontext_cmd_lift heqX hstripX he ∅ Cmd.delete
        (fun _ _ _ => rfl) ?_ ?_ ?_ ?_ ?_ hK
      · intro h₀ e₀ hd
        cases hd with
        | deleteE hd' => exact .inl hd'
        | deleteDtor hdc hev hdt => exact .inr ⟨_, _, hev, .deleteDtor hdc .val hdt⟩
      · intro h₀ hfin e₀ hev
        cases hev with
        | deleteNull hev' => exact ⟨_, _, hev', .deleteNull .val⟩
        | deleteObj hdc hev' hdt => exact ⟨_, _, hev', .deleteObj hdc .val hdt⟩
      · intro _ _ hd; exact .deleteE hd
      · intro _ _ _ _ hev hd
        cases hd with
        | deleteE hdv => exact absurd hdv divExprs_val_not_mem
        | deleteDtor hdc hev' hdt =>
            obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hev'
            exact .deleteDtor hdc hev hdt
      · intro _ _ _ _ _ hev hc
        cases hc with
        | deleteNull hev' =>
            obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hev'
            exact .deleteNull hev
        | deleteObj hdc hev' hdt =>
            obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hev'
            exact .deleteObj hdc hev hdt
  | updateL K' f e₂ =>
      refine hcontext_cmd_lift heqX hstripX he e₂.ids (fun e₀ => Cmd.update e₀ f e₂)
        (fun π e₀ hS => by simp [Expr.renameId_eq_self hS])
        ?_ ?_ ?_ ?_ ?_ hK
      · intro h₀ e₀ hd
        cases hd with
        | updateL hd' => exact .inl hd'
        | updateR hev hd' => exact .inr ⟨_, _, hev, .updateR .val hd'⟩
      · intro h₀ hfin e₀ hev
        cases hev with
        | update he1 he2 => exact ⟨_, _, he1, .update .val he2⟩
      · intro _ _ hd; exact .updateL hd
      · intro _ _ _ _ hev hd
        cases hd with
        | updateL hdv => exact absurd hdv divExprs_val_not_mem
        | updateR hev' hd' =>
            obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hev'
            exact .updateR hev hd'
      · intro _ _ _ _ _ hev hc
        cases hc with
        | update he1 he2 =>
            obtain ⟨rfl, rfl⟩ := evalExpr_val_inv he1
            exact .update hev he2
  | updateR o f K' =>
      refine hcontext_cmd_lift heqX hstripX he o.ids (fun e₀ => Cmd.update (.val (.obj o)) f e₀)
        (fun π e₀ hS => by
          simp [ObjPtr.renameId_eq_self hS])
        ?_ ?_ ?_ ?_ ?_ hK
      · intro h₀ e₀ hd
        cases hd with
        | updateL hdv => exact absurd hdv divExprs_val_not_mem
        | updateR hev hd' =>
            obtain ⟨rfl, _⟩ := evalExpr_val_inv hev
            exact .inl hd'
      · intro h₀ hfin e₀ hev
        cases hev with
        | update he1 he2 =>
            obtain ⟨rfl, heqo⟩ := evalExpr_val_inv he1
            injection heqo with ho; subst ho
            exact ⟨_, _, he2, .update .val .val⟩
      · intro _ _ hd; exact .updateR .val hd
      · intro _ _ _ _ _ hd
        cases hd with
        | updateL hdv => exact absurd hdv divExprs_val_not_mem
        | updateR _ hdv => exact absurd hdv divExprs_val_not_mem
      · intro _ _ _ _ _ hev hc
        cases hc with
        | update he1 he2 =>
            obtain ⟨rfl, heqo⟩ := evalExpr_val_inv he1
            injection heqo with ho; subst ho
            obtain ⟨rfl, rfl⟩ := evalExpr_val_inv he2
            exact .update .val hev
  | staticRecv K' C m es =>
      refine hcontext_cmd_lift heqX hstripX he (es.foldr (fun e acc => e.ids ∪ acc) ∅)
        (fun e₀ => Cmd.staticCall e₀ C m es)
        (fun π e₀ hS => by simp [list_map_expr_renameId_eq_self hS])
        ?_ ?_ ?_ ?_ ?_ hK
      · intro h₀ e₀ hd
        cases hd with
        | staticE hd' => exact .inl hd'
        | staticArgs hev hargs hevs hd' =>
            exact .inr ⟨_, _, hev, .staticArgs .val hargs hevs hd'⟩
        | staticBody h1 h2 h3 h4 hev h6 h7 h8 h9 =>
            exact .inr ⟨_, _, hev, .staticBody h1 h2 h3 h4 .val h6 h7 h8 h9⟩
      · intro h₀ hfin e₀ hev
        cases hev with
        | staticDispatch h1 h2 h3 h4 hev' h6 h7 h8 h9 =>
            exact ⟨_, _, hev', .staticDispatch h1 h2 h3 h4 .val h6 h7 h8 h9⟩
      · intro _ _ hd; exact .staticE hd
      · intro _ _ _ _ hev hd
        cases hd with
        | staticE hdv => exact absurd hdv divExprs_val_not_mem
        | staticArgs hev' hargs hevs hd' =>
            obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hev'
            exact .staticArgs hev hargs hevs hd'
        | staticBody h1 h2 h3 h4 hev' h6 h7 h8 h9 =>
            obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hev'
            exact .staticBody h1 h2 h3 h4 hev h6 h7 h8 h9
      · intro _ _ _ _ _ hev hc
        cases hc with
        | staticDispatch h1 h2 h3 h4 hev' h6 h7 h8 h9 =>
            obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hev'
            exact .staticDispatch h1 h2 h3 h4 hev h6 h7 h8 h9
  | staticArg o C m vs K' es =>
      refine hcontext_cmd_lift heqX hstripX he
        (o.ids ∪ vs.foldr (fun v acc => v.ids ∪ acc) ∅ ∪ es.foldr (fun e acc => e.ids ∪ acc) ∅)
        (fun e₀ => Cmd.staticCall (.val (.obj o)) C m (vs.map Expr.val ++ e₀ :: es))
        (fun π e₀ hS => by
          have ho : ∀ id ∈ o.ids, π id = id :=
            fun id hid => hS id (Finset.mem_union_left _ (Finset.mem_union_left _ hid))
          have hvs : ∀ id ∈ vs.foldr (fun v acc => v.ids ∪ acc) ∅, π id = id :=
            fun id hid => hS id (Finset.mem_union_left _ (Finset.mem_union_right _ hid))
          have hes : ∀ id ∈ es.foldr (fun e acc => e.ids ∪ acc) ∅, π id = id :=
            fun id hid => hS id (Finset.mem_union_right _ hid)
          simp only [Cmd.renameId_staticCall, Expr.renameId_val, Val.renameId_obj,
            ObjPtr.renameId_eq_self ho, List.map_append, List.map_cons,
            list_map_expr_val_renameId, list_map_val_renameId_eq_self hvs,
            list_map_expr_renameId_eq_self hes])
        ?_ ?_ ?_ ?_ ?_ hK
      · intro h₀ e₀ hd
        cases hd with
        | staticE hdv => exact absurd hdv divExprs_val_not_mem
        | staticArgs hev hargs hevs hd' =>
            obtain ⟨rfl, heqo⟩ := evalExpr_val_inv hev
            injection heqo with ho; subst ho
            rcases split_vals_cons_eq_append hargs (divGuarded_expr_ne_val hd') with
              ⟨rfl, rfl, rfl⟩ | ⟨es₁', rfl, rfl⟩
            · obtain ⟨rfl, _⟩ := evalExprs_vals_inv hevs
              exact .inl hd'
            · obtain ⟨hmid, ws1, ws2, _, hev1, hev2⟩ := evalExprs_append.mp hevs
              obtain ⟨rfl, _⟩ := evalExprs_vals_inv hev1
              cases hev2 with
              | @cons _ h1 _ _ _ v_val vs_rest hevE hevRest =>
                  have hevAll : EvalExprs prog h1 (vs.map Expr.val ++ [.val v_val] ++ es₁') _
                      ((vs ++ [v_val]) ++ vs_rest) :=
                    evalExprs_append.mpr ⟨h1, vs ++ [v_val], vs_rest, rfl,
                      evalExprs_append.mpr ⟨h1, vs, [v_val], rfl,
                        evalExprs_vals vs, .cons .val .nil⟩, hevRest⟩
                  exact .inr ⟨h1, v_val, hevE, .staticArgs .val
                    (es₁ := vs.map Expr.val ++ [.val v_val] ++ es₁')
                    (by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
                    hevAll hd'⟩
        | staticBody h1 h2 h3 h4 hev h6 h7 h8 h9 =>
            obtain ⟨rfl, heqo⟩ := evalExpr_val_inv hev
            injection heqo with ho; subst ho
            obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp h7
            obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
            subst ws1
            cases hev2 with
            | cons hevE hevRest =>
                refine .inr ⟨_, _, hevE, .staticBody h1 h2 h3 h4 .val h6 ?_ h8 h9⟩
                exact evalExprs_append.mpr ⟨_, vs, _, rfl, evalExprs_vals vs, .cons .val hevRest⟩
      · intro h₀ hfin e₀ hev
        cases hev with
        | staticDispatch h1 h2 h3 h4 hev' h6 h7 h8 h9 =>
            obtain ⟨rfl, heqo⟩ := evalExpr_val_inv hev'
            injection heqo with ho; subst ho
            obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp h7
            obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
            subst ws1
            cases hev2 with
            | cons hevE hevRest =>
                refine ⟨_, _, hevE, .staticDispatch h1 h2 h3 h4 .val h6 ?_ h8 h9⟩
                exact evalExprs_append.mpr ⟨_, vs, _, rfl, evalExprs_vals vs, .cons .val hevRest⟩
      · intro _ _ hd
        exact .staticArgs .val (es₁ := vs.map Expr.val) rfl (evalExprs_vals vs) hd
      · intro _ _ _ _ hev hd
        cases hd with
        | staticE hdv => exact absurd hdv divExprs_val_not_mem
        | staticArgs hev' hargs hevs hd' =>
            obtain ⟨rfl, heqo⟩ := evalExpr_val_inv hev'
            injection heqo with ho; subst ho
            rcases split_vals_cons_eq_append hargs (divGuarded_expr_ne_val hd') with
              ⟨_, heq, _⟩ | ⟨es₁', rfl, rfl⟩
            · exact absurd heq (divGuarded_expr_ne_val hd' _)
            · obtain ⟨hmid, ws1, ws2, _, hev1, hev2⟩ := evalExprs_append.mp hevs
              obtain ⟨rfl, _⟩ := evalExprs_vals_inv hev1
              cases hev2 with
              | @cons _ _ _ _ _ v_val vs_rest hevw hevRest =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hevw
                  have hevAll : EvalExprs prog _ (vs.map Expr.val ++ _ :: es₁') _
                      (vs ++ v_val :: vs_rest) :=
                    evalExprs_append.mpr ⟨_, vs, v_val :: vs_rest, rfl,
                      evalExprs_vals vs, .cons hev hevRest⟩
                  exact .staticArgs .val (es₁ := vs.map Expr.val ++ _ :: es₁')
                    (by simp only [List.append_assoc, List.cons_append]; rfl) hevAll hd'
        | staticBody h1 h2 h3 h4 hev' h6 h7 h8 h9 =>
            obtain ⟨rfl, heqo⟩ := evalExpr_val_inv hev'
            injection heqo with ho; subst ho
            obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp h7
            obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
            subst ws1
            cases hev2 with
            | cons hevw hevRest =>
                obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hevw
                refine .staticBody h1 h2 h3 h4 .val h6 ?_ h8 h9
                exact evalExprs_append.mpr ⟨_, vs, _, rfl, evalExprs_vals vs, .cons hev hevRest⟩
      · intro _ _ _ _ _ hev hc
        cases hc with
        | staticDispatch h1 h2 h3 h4 hev' h6 h7 h8 h9 =>
            obtain ⟨rfl, heqo⟩ := evalExpr_val_inv hev'
            injection heqo with ho; subst ho
            obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp h7
            obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
            subst ws1
            cases hev2 with
            | cons hevw hevRest =>
                obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hevw
                refine .staticDispatch h1 h2 h3 h4 .val h6 ?_ h8 h9
                exact evalExprs_append.mpr ⟨_, vs, _, rfl, evalExprs_vals vs, .cons hev hevRest⟩
  | dynamicRecv K' m es =>
      refine hcontext_cmd_lift heqX hstripX he (es.foldr (fun e acc => e.ids ∪ acc) ∅)
        (fun e₀ => Cmd.dynamicCall e₀ m es)
        (fun π e₀ hS => by simp [list_map_expr_renameId_eq_self hS])
        ?_ ?_ ?_ ?_ ?_ hK
      · intro h₀ e₀ hd
        cases hd with
        | dynamicE hd' => exact .inl hd'
        | dynamicArgs hev hargs hevs hd' =>
            exact .inr ⟨_, _, hev, .dynamicArgs .val hargs hevs hd'⟩
        | dynamicBody h1 h2 h3 hev h5 h6 h7 h8 h9 =>
            exact .inr ⟨_, _, hev, .dynamicBody h1 h2 h3 .val h5 h6 h7 h8 h9⟩
      · intro h₀ hfin e₀ hev
        cases hev with
        | dynamicDispatch h1 h2 h3 hev' h5 h6 h7 h8 h9 =>
            exact ⟨_, _, hev', .dynamicDispatch h1 h2 h3 .val h5 h6 h7 h8 h9⟩
      · intro _ _ hd; exact .dynamicE hd
      · intro _ _ _ _ hev hd
        cases hd with
        | dynamicE hdv => exact absurd hdv divExprs_val_not_mem
        | dynamicArgs hev' hargs hevs hd' =>
            obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hev'
            exact .dynamicArgs hev hargs hevs hd'
        | dynamicBody h1 h2 h3 hev' h5 h6 h7 h8 h9 =>
            obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hev'
            exact .dynamicBody h1 h2 h3 hev h5 h6 h7 h8 h9
      · intro _ _ _ _ _ hev hc
        cases hc with
        | dynamicDispatch h1 h2 h3 hev' h5 h6 h7 h8 h9 =>
            obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hev'
            exact .dynamicDispatch h1 h2 h3 hev h5 h6 h7 h8 h9
  | dynamicArg o m vs K' es =>
      refine hcontext_cmd_lift heqX hstripX he
        (o.ids ∪ vs.foldr (fun v acc => v.ids ∪ acc) ∅ ∪ es.foldr (fun e acc => e.ids ∪ acc) ∅)
        (fun e₀ => Cmd.dynamicCall (.val (.obj o)) m (vs.map Expr.val ++ e₀ :: es))
        (fun π e₀ hS => by
          have ho : ∀ id ∈ o.ids, π id = id :=
            fun id hid => hS id (Finset.mem_union_left _ (Finset.mem_union_left _ hid))
          have hvs : ∀ id ∈ vs.foldr (fun v acc => v.ids ∪ acc) ∅, π id = id :=
            fun id hid => hS id (Finset.mem_union_left _ (Finset.mem_union_right _ hid))
          have hes : ∀ id ∈ es.foldr (fun e acc => e.ids ∪ acc) ∅, π id = id :=
            fun id hid => hS id (Finset.mem_union_right _ hid)
          simp only [Cmd.renameId_dynamicCall, Expr.renameId_val, Val.renameId_obj,
            ObjPtr.renameId_eq_self ho, List.map_append, List.map_cons,
            list_map_expr_val_renameId, list_map_val_renameId_eq_self hvs,
            list_map_expr_renameId_eq_self hes])
        ?_ ?_ ?_ ?_ ?_ hK
      · intro h₀ e₀ hd
        cases hd with
        | dynamicE hdv => exact absurd hdv divExprs_val_not_mem
        | dynamicArgs hev hargs hevs hd' =>
            obtain ⟨rfl, heqo⟩ := evalExpr_val_inv hev
            injection heqo with ho; subst ho
            rcases split_vals_cons_eq_append hargs (divGuarded_expr_ne_val hd') with
              ⟨rfl, rfl, rfl⟩ | ⟨es₁', rfl, rfl⟩
            · obtain ⟨rfl, _⟩ := evalExprs_vals_inv hevs
              exact .inl hd'
            · obtain ⟨hmid, ws1, ws2, _, hev1, hev2⟩ := evalExprs_append.mp hevs
              obtain ⟨rfl, _⟩ := evalExprs_vals_inv hev1
              cases hev2 with
              | @cons _ h1 _ _ _ v_val vs_rest hevE hevRest =>
                  have hevAll : EvalExprs prog h1 (vs.map Expr.val ++ [.val v_val] ++ es₁') _
                      ((vs ++ [v_val]) ++ vs_rest) :=
                    evalExprs_append.mpr ⟨h1, vs ++ [v_val], vs_rest, rfl,
                      evalExprs_append.mpr ⟨h1, vs, [v_val], rfl,
                        evalExprs_vals vs, .cons .val .nil⟩, hevRest⟩
                  exact .inr ⟨h1, v_val, hevE, .dynamicArgs .val
                    (es₁ := vs.map Expr.val ++ [.val v_val] ++ es₁')
                    (by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
                    hevAll hd'⟩
        | dynamicBody h1 h2 h3 hev h5 h6 h7 h8 h9 =>
            obtain ⟨rfl, heqo⟩ := evalExpr_val_inv hev
            injection heqo with ho; subst ho
            obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp h5
            obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
            subst ws1
            cases hev2 with
            | cons hevE hevRest =>
                refine .inr ⟨_, _, hevE, .dynamicBody h1 h2 h3 .val ?_ h6 h7 h8 h9⟩
                exact evalExprs_append.mpr ⟨_, vs, _, rfl, evalExprs_vals vs, .cons .val hevRest⟩
      · intro h₀ hfin e₀ hev
        cases hev with
        | dynamicDispatch h1 h2 h3 hev' h5 h6 h7 h8 h9 =>
            obtain ⟨rfl, heqo⟩ := evalExpr_val_inv hev'
            injection heqo with ho; subst ho
            obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp h5
            obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
            subst ws1
            cases hev2 with
            | cons hevE hevRest =>
                refine ⟨_, _, hevE, .dynamicDispatch h1 h2 h3 .val ?_ h6 h7 h8 h9⟩
                exact evalExprs_append.mpr ⟨_, vs, _, rfl, evalExprs_vals vs, .cons .val hevRest⟩
      · intro _ _ hd
        exact .dynamicArgs .val (es₁ := vs.map Expr.val) rfl (evalExprs_vals vs) hd
      · intro _ _ _ _ hev hd
        cases hd with
        | dynamicE hdv => exact absurd hdv divExprs_val_not_mem
        | dynamicArgs hev' hargs hevs hd' =>
            obtain ⟨rfl, heqo⟩ := evalExpr_val_inv hev'
            injection heqo with ho; subst ho
            rcases split_vals_cons_eq_append hargs (divGuarded_expr_ne_val hd') with
              ⟨_, heq, _⟩ | ⟨es₁', rfl, rfl⟩
            · exact absurd heq (divGuarded_expr_ne_val hd' _)
            · obtain ⟨hmid, ws1, ws2, _, hev1, hev2⟩ := evalExprs_append.mp hevs
              obtain ⟨rfl, _⟩ := evalExprs_vals_inv hev1
              cases hev2 with
              | @cons _ _ _ _ _ v_val vs_rest hevw hevRest =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hevw
                  have hevAll : EvalExprs prog _ (vs.map Expr.val ++ _ :: es₁') _
                      (vs ++ v_val :: vs_rest) :=
                    evalExprs_append.mpr ⟨_, vs, v_val :: vs_rest, rfl,
                      evalExprs_vals vs, .cons hev hevRest⟩
                  exact .dynamicArgs .val (es₁ := vs.map Expr.val ++ _ :: es₁')
                    (by simp only [List.append_assoc, List.cons_append]; rfl) hevAll hd'
        | dynamicBody h1 h2 h3 hev' h5 h6 h7 h8 h9 =>
            obtain ⟨rfl, heqo⟩ := evalExpr_val_inv hev'
            injection heqo with ho; subst ho
            obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp h5
            obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
            subst ws1
            cases hev2 with
            | cons hevw hevRest =>
                obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hevw
                refine .dynamicBody h1 h2 h3 .val ?_ h6 h7 h8 h9
                exact evalExprs_append.mpr ⟨_, vs, _, rfl, evalExprs_vals vs, .cons hev hevRest⟩
      · intro _ _ _ _ _ hev hc
        cases hc with
        | dynamicDispatch h1 h2 h3 hev' h5 h6 h7 h8 h9 =>
            obtain ⟨rfl, heqo⟩ := evalExpr_val_inv hev'
            injection heqo with ho; subst ho
            obtain ⟨hmid, ws1, ws2, rfl, hev1, hev2⟩ := evalExprs_append.mp h5
            obtain ⟨rfl, hws1⟩ := evalExprs_vals_inv hev1
            subst ws1
            cases hev2 with
            | cons hevw hevRest =>
                obtain ⟨rfl, rfl⟩ := evalExpr_val_inv hevw
                refine .dynamicDispatch h1 h2 h3 .val ?_ h6 h7 h8 h9
                exact evalExprs_append.mpr ⟨_, vs, _, rfl, evalExprs_vals vs, .cons hev hevRest⟩

/-! ### Lemma 3 (`\label{lemma:hcontext-soundness}`, `main.tex:1051-1054`) -/

/-- **Lemma 3 (Soundness of `HContext` for expressions, `\label{lemma:hcontext-soundness}`)**:
If $\vDash \{P\}\ e\ \{Q\}$ and $\forall v.\ \vDash \{Q[v/\texttt{result}]\}\ K[v]\ \{R\}$,
then $\vDash \{P\}\ K[e]\ \{R\}$. -/
theorem hcontext_expr_sound {prog : Program} {P Q R : Asn} {e : Expr} {K : ExprCtx}
    (he : ValidExpr prog P e Q)
    (hK : ∀ v, ValidExpr prog (Q.subst varResult (.val v)) (K.plug (.val v)) R) :
    ValidExpr prog P (K.plug e) R :=
  validExpr_iff_semExprG.mpr
    (hcontext_expr_divGuarded (divSet_equiv prog) (divSet_stripAlloc prog)
      (validExpr_iff_semExprG.mp he)
      (fun v => validExpr_iff_semExprG.mp (hK v)))

/-- **Lemma 3 (Soundness of `HContext` for commands, `\label{lemma:hcontext-soundness}`)**:
If $\vDash \{P\}\ e\ \{Q\}$ and $\forall v.\ \vDash \{Q[v/\texttt{result}]\}\ K[v]\ \{R\}$,
then $\vDash \{P\}\ K[e]\ \{R\}$. -/
theorem hcontext_cmd_sound {prog : Program} {P Q R : Asn} {e : Expr} {K : CmdCtx}
    (he : ValidExpr prog P e Q)
    (hK : ∀ v, ValidCmd prog (Q.subst varResult (.val v)) (K.plug (.val v)) R) :
    ValidCmd prog P (K.plug e) R :=
  validCmd_iff_semCmdG.mpr
    (hcontext_cmd_divGuarded (divSet_equiv prog) (divSet_stripAlloc prog)
      (validExpr_iff_semExprG.mp he)
      (fun v => validCmd_iff_semCmdG.mp (hK v)))

end Papers.arxiv_2306_02073

end
