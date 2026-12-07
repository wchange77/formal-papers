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

public import Papers.arxiv_2306_02073.Soundness

import Mathlib.Data.Multiset.AddSub
import Mathlib.Logic.Relation

/-!
# Section 4 Multiple-Inheritance Verification Witness (`S`, `T`, `N : S, T`)

This module constructs and verifies a concrete multiple-inheritance C++ program `nodeProg` modeled
after Section 4 (`main.tex:559-603`) of Niels Mommen and Bart Jacobs, *Verifying C++ Dynamic
Binding* (`arXiv:2306.02073`).

The program defines:
- Base class `S` with field `t`, abstract predicate family entries `sdyn(d)` and `Sok()`, virtual
  method `setTarget(x)` mutating `this->t := x`, constructor `S()` dynamically dispatching
  `this->setTarget(null)`, and virtual destructor `~S()`.
- Symmetric base class `T` with field `s`, predicates `tdyn(d)` and `Tok()`, virtual method
  `setSource(x)` mutating `this->s := x`, constructor `T()` dynamically dispatching
  `this->setSource(null)`, and virtual destructor `~T()`.
- Derived class `N : S, T` exhibiting multiple inheritance, overriding predicates `sdyn`/`tdyn`/
  `Sok`/`Tok`, overriding `setTarget`/`setSource`, constructing `S` and `T` and dynamically
  dispatching `((S*) this)->setTarget((T*) this)` and `((T*) this)->setSource((S*) this)` during
  `N()`, and overriding `~S`/`~T` using the behavioral subtyping proof tree from Section 4
  (`main.tex:566-601`, combining `AMovePred`, `APredDef`, and `ADyntype`).
- Main command `let n := new N() in let t := (T*) n in delete t`, exercising allocation, upcast,
  and polymorphic deletion through a base-class subobject pointer.

This serves as an unconditional, non-degenerate joint non-vacuity witness for `Program.WellFormed`,
`ProgramCorrect`, `main_soundness_lemma`, and `soundness`.

## Main definitions

- `nodeProg`: the Section 4 multiple-inheritance `S`, `T`, `N` program.

## Main results

- `nodeProg_wellFormed`: `nodeProg.WellFormed`.
- `nodeProg_correct`: `ProgramCorrect nodeProg`.
- `nodeProg_safe`: direct instantiation of Theorem 1 (`soundness`) on `nodeProg`.
-/

public section

namespace Papers.arxiv_2306_02073

/-! ### Program Construction (`S`, `T`, `N : S, T`) -/

/-- Base class `S` of the Section 4 multiple-inheritance witness. -/
@[expose] public def clsS : ClassDecl where
  name := "S"
  bases := []
  fields := ["t"]
  preds :=
    [ { name := "sdyn", params := ["d"],
        body := .dyn (.var varThis) (.var "d") },
      { name := "Sok", params := [],
        body := .exists_ "_w" (.field (.var varThis) "t" (.var "_w")) } ]
  methods :=
    [ { name := "setTarget", params := ["x"],
        req := .sep (.dyn (.var varThis) (.var varTheta))
          (.pred (.var varThis) "Sok" (.var varTheta) []),
        ens := .sep (.dyn (.var varThis) (.var varTheta))
          (.pred (.var varThis) "Sok" (.var varTheta) []),
        body := .update (.var varThis) "t" (.var "x") } ]
  ctor :=
    { params := [], baseInits := [],
      req := .true,
      ens := .sep (.pred (.var varThis) "Sok" (.lit (.cls "S")) [])
        (.dyn (.var varThis) (.lit (.cls "S"))),
      body := .dynamicCall (.var varThis) "setTarget" [.val .null] }
  dtor :=
    { req := .sep (.pred (.var varThis) "sdyn" (.var varTheta) [.var varTheta])
        (.pred (.var varThis) "Sok" (.var varTheta) []),
      ens := .true,
      body := .skip }

/-- Symmetric base class `T` of the Section 4 multiple-inheritance witness. -/
@[expose] public def clsT : ClassDecl where
  name := "T"
  bases := []
  fields := ["s"]
  preds :=
    [ { name := "tdyn", params := ["d"],
        body := .dyn (.var varThis) (.var "d") },
      { name := "Tok", params := [],
        body := .exists_ "_w" (.field (.var varThis) "s" (.var "_w")) } ]
  methods :=
    [ { name := "setSource", params := ["x"],
        req := .sep (.dyn (.var varThis) (.var varTheta))
          (.pred (.var varThis) "Tok" (.var varTheta) []),
        ens := .sep (.dyn (.var varThis) (.var varTheta))
          (.pred (.var varThis) "Tok" (.var varTheta) []),
        body := .update (.var varThis) "s" (.var "x") } ]
  ctor :=
    { params := [], baseInits := [],
      req := .true,
      ens := .sep (.pred (.var varThis) "Tok" (.lit (.cls "T")) [])
        (.dyn (.var varThis) (.lit (.cls "T"))),
      body := .dynamicCall (.var varThis) "setSource" [.val .null] }
  dtor :=
    { req := .sep (.pred (.var varThis) "tdyn" (.var varTheta) [.var varTheta])
        (.pred (.var varThis) "Tok" (.var varTheta) []),
      ens := .true,
      body := .skip }

/-- Derived class `N : S, T` of the Section 4 multiple-inheritance witness. -/
@[expose] public def clsN : ClassDecl where
  name := "N"
  bases := ["S", "T"]
  fields := []
  preds :=
    [ { name := "sdyn", params := ["d"],
        body := .sep (.pred (.sub (.var varThis) "S") "sdyn" (.lit (.cls "S")) [.var "d"])
          (.pred (.sub (.var varThis) "T") "tdyn" (.lit (.cls "T")) [.var "d"]) },
      { name := "tdyn", params := ["d"],
        body := .sep (.pred (.sub (.var varThis) "S") "sdyn" (.lit (.cls "S")) [.var "d"])
          (.pred (.sub (.var varThis) "T") "tdyn" (.lit (.cls "T")) [.var "d"]) },
      { name := "Sok", params := [],
        body := .sep (.pred (.sub (.var varThis) "S") "Sok" (.lit (.cls "S")) [])
          (.pred (.sub (.var varThis) "T") "Tok" (.lit (.cls "T")) []) },
      { name := "Tok", params := [],
        body := .sep (.pred (.sub (.var varThis) "S") "Sok" (.lit (.cls "S")) [])
          (.pred (.sub (.var varThis) "T") "Tok" (.lit (.cls "T")) []) } ]
  methods :=
    [ { name := "setTarget", params := ["x"],
        req := .sep (.dyn (.sub (.var varThis) "S") (.var varTheta))
          (.pred (.var varThis) "Sok" (.var varTheta) []),
        ens := .sep (.dyn (.sub (.var varThis) "S") (.var varTheta))
          (.pred (.var varThis) "Sok" (.var varTheta) []),
        body := .update (.upcast "S" (.var varThis)) "t" (.var "x") },
      { name := "setSource", params := ["x"],
        req := .sep (.dyn (.sub (.var varThis) "T") (.var varTheta))
          (.pred (.var varThis) "Tok" (.var varTheta) []),
        ens := .sep (.dyn (.sub (.var varThis) "T") (.var varTheta))
          (.pred (.var varThis) "Tok" (.var varTheta) []),
        body := .update (.upcast "T" (.var varThis)) "s" (.var "x") } ]
  ctor :=
    { params := [], baseInits := [("S", []), ("T", [])],
      req := .true,
      ens := .sep
        (.sep (.pred (.sub (.var varThis) "S") "sdyn" (.lit (.cls "S")) [.lit (.cls "N")])
          (.pred (.sub (.var varThis) "T") "tdyn" (.lit (.cls "T")) [.lit (.cls "N")]))
        (.sep (.pred (.sub (.var varThis) "S") "Sok" (.lit (.cls "S")) [])
          (.pred (.sub (.var varThis) "T") "Tok" (.lit (.cls "T")) [])),
      body := .seq
        (.dynamicCall (.upcast "S" (.var varThis)) "setTarget" [.upcast "T" (.var varThis)])
        (.dynamicCall (.upcast "T" (.var varThis)) "setSource" [.upcast "S" (.var varThis)]) }
  dtor :=
    { req := .sep (.pred (.var varThis) "sdyn" (.var varTheta) [.var varTheta])
        (.pred (.var varThis) "Sok" (.var varTheta) []),
      ens := .true,
      body := .skip }

/-- The Section 4 multiple-inheritance `S`, `T`, `N : S, T` example program (`main.tex:559-603`):
`main` allocates `new N()`, upcasts to `T*`, and polymorphically deletes through the base pointer.
-/
@[expose] public def nodeProg : Program where
  classes := [clsS, clsT, clsN]
  main := .letIn "n" (.new "N" [])
    (.letIn "t" (.upcast "T" (.var "n")) (.delete (.var "t")))

/-! ### Structural and Assertion-Weakening Helpers -/

private theorem nodeProg_directBase_iff {C B : ClassName} :
    DirectBase nodeProg C B ↔ C = "N" ∧ (B = "S" ∨ B = "T") := by
  constructor
  · rintro ⟨cls, hcls, hname, hB⟩
    simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    rcases hcls with rfl | rfl | rfl
    · simp [clsS] at hB
    · simp [clsT] at hB
    · simp only [clsN, List.mem_cons, List.not_mem_nil, or_false] at hname hB
      exact ⟨hname.symm, hB⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨clsN, by simp [nodeProg], rfl, by simp [clsN]⟩
    · exact ⟨clsN, by simp [nodeProg], rfl, by simp [clsN]⟩

/-- `nodeProg` satisfies all standing well-formedness conditions (`Program.WellFormed`). -/
theorem nodeProg_wellFormed : nodeProg.WellFormed where
  classes_nodup := by decide
  bases_declared := by
    intro cls hcls B hB
    simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    rcases hcls with rfl | rfl | rfl
    · simp [clsS] at hB
    · simp [clsT] at hB
    · simp only [clsN, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact ⟨clsS, by simp [nodeProg], rfl⟩
      · exact ⟨clsT, by simp [nodeProg], rfl⟩
  bases_nodup := by
    intro cls hcls
    simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    rcases hcls with rfl | rfl | rfl <;> decide
  bases_acyclic := by
    intro C hcy
    rcases Relation.TransGen.head'_iff.mp hcy with ⟨B, hCB, hBC⟩
    have ⟨hCN, hBST⟩ := nodeProg_directBase_iff.mp hCB
    rcases Relation.ReflTransGen.cases_head hBC with rfl | ⟨D, hBD, _⟩
    · rcases hBST with h | h <;> simp [hCN] at h
    · have ⟨hBN, _⟩ := nodeProg_directBase_iff.mp hBD
      rcases hBST with h | h <;> simp [hBN] at h
  fields_nodup := by
    intro cls hcls
    simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    rcases hcls with rfl | rfl | rfl <;> decide
  preds_nodup := by
    intro cls hcls
    simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    rcases hcls with rfl | rfl | rfl <;> decide
  methods_nodup := by
    intro cls hcls
    simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    rcases hcls with rfl | rfl | rfl <;> decide
  ctor_inits_match := by
    intro cls hcls
    simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    rcases hcls with rfl | rfl | rfl <;> decide
  overrides_all_base_methods := by
    intro cls hcls B hB bcls hbcls hnameB bm hbm
    simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls hbcls
    rcases hcls with rfl | rfl | rfl
    · simp [clsS] at hB
    · simp [clsT] at hB
    · simp only [clsN, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · rcases hbcls with rfl | rfl | rfl
        · simp only [clsS, List.mem_cons, List.not_mem_nil, or_false] at hbm
          subst hbm; exact ⟨clsN.methods[0], by simp [clsN], rfl, rfl⟩
        · simp [clsT] at hnameB
        · simp [clsN] at hnameB
      · rcases hbcls with rfl | rfl | rfl
        · simp [clsS] at hnameB
        · simp only [clsT, List.mem_cons, List.not_mem_nil, or_false] at hbm
          subst hbm; exact ⟨clsN.methods[1], by simp [clsN], rfl, rfl⟩
        · simp [clsN] at hnameB
  ctor_params_nodup := by
    intro cls hcls
    simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    rcases hcls with rfl | rfl | rfl <;> decide
  ctor_ens_no_result := by
    intro cls hcls
    simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    rcases hcls with rfl | rfl | rfl <;>
      simp [clsS, clsT, clsN, Asn.noVar_sep, Asn.noVar_pred, Asn.noVar_dyn, AExpr.noVar_var,
        AExpr.noVar_lit, AExpr.noVar_sub, varResult_eq, varThis_eq]
  method_params_nodup := by
    intro cls hcls m hm
    simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    rcases hcls with rfl | rfl | rfl
    · simp only [clsS, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm; decide
    · simp only [clsT, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm; decide
    · simp only [clsN, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> decide
  pred_params_nodup := by
    intro cls hcls p hp
    simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    rcases hcls with rfl | rfl | rfl
    · simp only [clsS, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide
    · simp only [clsT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide
    · simp only [clsN, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide

private theorem nodeProg_downcast_N_of_base {o o' : ObjPtr} {B : ClassName}
    (hB : B = "S" ∨ B = "T") (hval : ValidPtr nodeProg o)
    (hst : o.staticType = B) (hdc : Downcast o "N" o') :
    o = .sub o' B ∧ o'.staticType = "N" := by
  cases hdc with
  | refl h =>
      rw [hst] at h
      rcases hB with rfl | rfl <;> exact absurd h (by decide)
  | sub hdc' =>
      cases hval with
      | sub hval₁ hdb =>
          have hst₁ : _ = "N" := (nodeProg_directBase_iff.mp hdb).1
          have hstB : _ = B := hst
          subst hstB
          have ho' := downcast_eq_self_of_staticType nodeProg_wellFormed hval₁ hst₁ hdc'
          subst ho'
          exact ⟨rfl, hst₁⟩

private theorem asnWeaken_id {prog : Program} {P : Asn} : AsnWeaken prog P P :=
  .imply fun _ _ h => h

private theorem asnWeaken_sep_comm {prog : Program} {P Q : Asn} :
    AsnWeaken prog (.sep P Q) (.sep Q P) :=
  .imply fun _ _ h => by
    rw [sat_sep] at h ⊢
    rcases h with ⟨h₁, h₂, rfl, hp, hq⟩
    exact ⟨h₂, h₁, Multiset.add_comm h₁ h₂, hq, hp⟩

private theorem asnWeaken_sep_right {prog : Program} {P Q Q' : Asn}
    (h : AsnWeaken prog Q Q') : AsnWeaken prog (.sep P Q) (.sep P Q') :=
  .trans asnWeaken_sep_comm (.trans (.frame h) asnWeaken_sep_comm)

private theorem asnWeaken_sep_congr {prog : Program} {P P' Q Q' : Asn}
    (hp : AsnWeaken prog P P') (hq : AsnWeaken prog Q Q') :
    AsnWeaken prog (.sep P Q) (.sep P' Q') :=
  .trans (.frame hp) (asnWeaken_sep_right hq)

private theorem asnWeaken_sep_assoc_lr {prog : Program} {P Q R : Asn} :
    AsnWeaken prog (.sep (.sep P Q) R) (.sep P (.sep Q R)) :=
  .imply fun _ _ h => by
    rw [sat_sep] at h ⊢
    rcases h with ⟨h₁₂, h₃, rfl, h12, hr⟩
    rw [sat_sep] at h12
    rcases h12 with ⟨h₁, h₂, rfl, hp, hq⟩
    exact ⟨h₁, h₂ + h₃, Multiset.add_assoc h₁ h₂ h₃, hp,
      (sat_sep _ _ _ _ _).mpr ⟨h₂, h₃, rfl, hq, hr⟩⟩

private theorem asnWeaken_sep_assoc_rl {prog : Program} {P Q R : Asn} :
    AsnWeaken prog (.sep P (.sep Q R)) (.sep (.sep P Q) R) :=
  .imply fun _ _ h => by
    rw [sat_sep] at h ⊢
    rcases h with ⟨h₁, h₂₃, rfl, hp, h23⟩
    rw [sat_sep] at h23
    rcases h23 with ⟨h₂, h₃, rfl, hq, hr⟩
    exact ⟨h₁ + h₂, h₃, (Multiset.add_assoc h₁ h₂ h₃).symm,
      (sat_sep _ _ _ _ _).mpr ⟨h₁, h₂, rfl, hp, hq⟩, hr⟩

private theorem asnWeaken_dyn_dup_and {prog : Program} {o : ObjPtr} {C : ClassName} {P : Asn} :
    AsnWeaken prog (.sep (.dyn (.lit (.val (.obj o))) (.lit (.cls C))) P)
      (.and (.dyn (.lit (.val (.obj o))) (.lit (.cls C)))
        (.sep (.dyn (.lit (.val (.obj o))) (.lit (.cls C))) P)) :=
  .imply fun _ _ hsat => by
    rw [sat_and]
    refine ⟨?_, hsat⟩
    rw [sat_sep] at hsat
    rcases hsat with ⟨h₁, h₂, rfl, hdyn, _⟩
    rw [sat_dyn] at hdyn ⊢
    rcases hdyn with ⟨o₁, C₁, o', h1, h2, hv, hdc, hle⟩
    exact ⟨o₁, C₁, o', h1, h2, hv, hdc, le_trans hle (Multiset.le_add_right h₁ h₂)⟩

private theorem asnWeaken_field_exists {prog : Program} {o : ObjPtr} {f : FieldName} {v : Val} :
    AsnWeaken prog (.field (.lit (.val (.obj o))) f (.lit (.val v)))
      (.exists_ "_w" (.field (.lit (.val (.obj o))) f (.var "_w"))) :=
  .imply fun _ _ h => by
    rw [sat_exists]
    exact ⟨.val v, h⟩

private theorem asnWeaken_true_field {prog : Program} {o : ObjPtr} {f : FieldName} {v : Val} :
    AsnWeaken prog (.sep .true (.field (.lit (.val (.obj o))) f (.lit (.val v))))
      (.field (.lit (.val (.obj o))) f (.lit (.val v))) :=
  .imply fun _ _ h => by
    rw [sat_sep] at h
    rcases h with ⟨h₁, h₂, rfl, _, hf⟩
    rw [sat_field] at hf ⊢
    rcases hf with ⟨o₁, v₁, h1, h2, hmem⟩
    exact ⟨o₁, v₁, h1, h2, Multiset.mem_add.mpr (.inr hmem)⟩

private theorem asnWeaken_and_eq_self {prog : Program} {P : Asn} {v : Val} :
    AsnWeaken prog P
      ((Asn.and P (.eq (.var varResult) (.lit (.val v)))).subst varResult (.val v)) :=
  .imply fun _ _ h => by
    rw [Asn.subst_and, Asn.subst_eq, sat_and, sat_eq]
    exact ⟨sat_subst_mono h, .val v, .val v, by simp [AExpr.subst_eq_substEnv], rfl, rfl⟩

private theorem asnWeaken_and_eq_ne_false {prog : Program} {P : Asn} {v w : Val} (hne : w ≠ v) :
    AsnWeaken prog
      ((Asn.and P (.eq (.var varResult) (.lit (.val v)))).subst varResult (.val w)) .false :=
  .imply fun _ _ h => by
    rw [Asn.subst_and, Asn.subst_eq, sat_and, sat_eq] at h
    rcases h.2 with ⟨ν₁, ν₂, h1, h2, rfl⟩
    simp only [AExpr.subst_eq_substEnv, AExpr.substEnv_var, AExpr.substEnv_lit, ↓reduceIte,
      evalAExpr_lit, Option.some.injEq] at h1 h2
    exact (sat_false _ _ _).mpr (hne (AVal.val.inj (h1.trans h2.symm)))

private theorem hoareCmd_upcast_update {prog : Program} {o : ObjPtr} {B : ClassName}
    {f : FieldName} {v : Val}
    (hbase : DirectBase prog o.staticType B) :
    HoareCmd prog
      (.exists_ "_w" (.field (.lit (.val (.obj (.sub o B)))) f (.var "_w")))
      (.update (.upcast B (.val (.obj o))) f (.val v))
      (.field (.lit (.val (.obj (.sub o B)))) f (.lit (.val v))) := by
  have hctx : Cmd.update (.upcast B (.val (.obj o))) f (.val v) =
      (CmdCtx.updateL .hole f (.val v)).plug (.upcast B (.val (.obj o))) := rfl
  rw [hctx]
  let P0 : Asn := .exists_ "_w" (.field (.lit (.val (.obj (.sub o B)))) f (.var "_w"))
  refine .context (Q := .and P0 (.eq (.var varResult) (.lit (.val (.obj (.sub o B)))))) ?_ ?_
  · exact .conseq asnWeaken_and_eq_self (.upcast rfl hbase) (fun _ => asnWeaken_id)
  · intro w
    by_cases hw : w = .obj (.sub o B)
    · subst hw
      refine .conseq ?_ .update asnWeaken_id
      exact .imply fun _ _ h => by
        rw [Asn.subst_and, sat_and] at h
        have h1 : Sat prog _ _ P0 := h.1
        exact h1
    · exact .conseq (asnWeaken_and_eq_ne_false hw) .false_ asnWeaken_id

/-! ### Verification of `S` -/

private theorem clsS_predFold_sdyn {o : ObjPtr} {d : ClassName}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "S") :
    AsnWeaken nodeProg (.dyn (.lit (.val (.obj o))) (.lit (.cls d)))
      (.pred (.lit (.val (.obj o))) "sdyn" (.lit (.cls "S")) [.lit (.cls d)]) :=
  AsnWeaken.predFold (prog := nodeProg) (o := o) (C := "S") (p := "sdyn")
    (νs := [.cls d]) (cls := clsS) (pd := clsS.preds[0])
    hval hst (by simp [nodeProg]) rfl (by simp [clsS]) rfl rfl

private theorem clsS_predUnfold_sdyn {o : ObjPtr} {d : ClassName}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "S") :
    AsnWeaken nodeProg
      (.pred (.lit (.val (.obj o))) "sdyn" (.lit (.cls "S")) [.lit (.cls d)])
      (.dyn (.lit (.val (.obj o))) (.lit (.cls d))) :=
  AsnWeaken.predUnfold (prog := nodeProg) (o := o) (C := "S") (p := "sdyn")
    (νs := [.cls d]) (cls := clsS) (pd := clsS.preds[0])
    hval hst (by simp [nodeProg]) rfl (by simp [clsS]) rfl rfl

private theorem clsS_predFold_Sok {o : ObjPtr}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "S") :
    AsnWeaken nodeProg (.exists_ "_w" (.field (.lit (.val (.obj o))) "t" (.var "_w")))
      (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "S")) []) :=
  AsnWeaken.predFold (prog := nodeProg) (o := o) (C := "S") (p := "Sok")
    (νs := []) (cls := clsS) (pd := clsS.preds[1])
    hval hst (by simp [nodeProg]) rfl (by simp [clsS]) rfl rfl

private theorem clsS_predUnfold_Sok {o : ObjPtr}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "S") :
    AsnWeaken nodeProg (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "S")) [])
      (.exists_ "_w" (.field (.lit (.val (.obj o))) "t" (.var "_w"))) :=
  AsnWeaken.predUnfold (prog := nodeProg) (o := o) (C := "S") (p := "Sok")
    (νs := []) (cls := clsS) (pd := clsS.preds[1])
    hval hst (by simp [nodeProg]) rfl (by simp [clsS]) rfl rfl

private theorem clsS_Sok_absorb_true {o : ObjPtr}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "S") :
    AsnWeaken nodeProg
      (.sep (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "S")) []) .true)
      (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "S")) []) :=
  .trans (.frame (clsS_predUnfold_Sok hval hst))
    (.trans (.imply fun _ _ h => by
        rw [sat_sep] at h
        rcases h with ⟨h₁, h₂, rfl, hex, _⟩
        rw [sat_exists] at hex ⊢
        rcases hex with ⟨ν, hf⟩
        refine ⟨ν, ?_⟩
        rw [Asn.subst_field, sat_field] at hf ⊢
        rcases hf with ⟨o₁, v, h1, h2, hmem⟩
        exact ⟨o₁, v, h1, h2, Multiset.mem_add.mpr (.inl hmem)⟩)
      (clsS_predFold_Sok hval hst))

private theorem clsS_correct : ClassCorrect nodeProg clsS := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- CtorCorrect for S
    intro o vs hval hst hlen
    cases vs with
    | cons _ _ => simp [clsS] at hlen
    | nil =>
        refine ⟨.true, .nil, ?_⟩
        simp only [clsS, Cmd.substThisArgs_eq_substEnv, Cmd.substEnv_dynamicCall,
          Expr.substEnv_var, Expr.substEnv_val, List.map_cons, List.map_nil]
        change HoareCmd nodeProg
          (.sep (.sep .true (.field (.lit (.val (.obj o))) "t" (.lit (.val .null))))
            (.dyn (.lit (.val (.obj o))) (.lit (.cls "S"))))
          (.dynamicCall (.val (.obj o)) "setTarget" [.val .null])
          (.sep (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "S")) [])
            (.dyn (.lit (.val (.obj o))) (.lit (.cls "S"))))
        have hd := HoareCmd.dynamicDispatch (prog := nodeProg) (o := o) (C := "S") (C' := "S")
          (m := "setTarget") (cls := clsS) (md := clsS.methods[0]) (vs := [.null])
          (by simp [nodeProg]) rfl (by simp [clsS]) rfl hst rfl
        change HoareCmd nodeProg
          (.and (.dyn (.lit (.val (.obj o))) (.lit (.cls "S")))
            (.sep (.dyn (.lit (.val (.obj o))) (.lit (.cls "S")))
              (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "S")) [])))
          (.dynamicCall (.val (.obj o)) "setTarget" [.val .null])
          (.sep (.dyn (.lit (.val (.obj o))) (.lit (.cls "S")))
            (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "S")) [])) at hd
        refine .conseq ?_ hd asnWeaken_sep_comm
        refine .trans ?_ asnWeaken_dyn_dup_and
        refine .trans asnWeaken_sep_comm ?_
        refine asnWeaken_sep_right (.trans ?_ (clsS_predFold_Sok hval hst))
        exact .trans asnWeaken_true_field asnWeaken_field_exists
  · -- DtorCorrect for S
    refine ⟨fun C' hC' => by simp [clsS] at hC', fun o hval hst => ⟨.true, ?_, .nil⟩⟩
    change HoareCmd nodeProg
      (.sep (.pred (.lit (.val (.obj o))) "sdyn" (.lit (.cls "S")) [.lit (.cls "S")])
        (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "S")) []))
      .skip
      (.sep (.sep .true (.exists_ "_w" (.field (.lit (.val (.obj o))) "t" (.var "_w"))))
        (.dyn (.lit (.val (.obj o))) (.lit (.cls "S"))))
    refine .conseq ?_ .skip asnWeaken_id
    refine .trans (asnWeaken_sep_congr (clsS_predUnfold_sdyn hval hst)
      (clsS_predUnfold_Sok hval hst)) ?_
    refine .trans asnWeaken_sep_comm (.frame ?_)
    exact .imply fun _ _ h => by
      rw [sat_sep]
      exact ⟨0, _, (Multiset.zero_add _).symm, (sat_true _ _ _).mpr trivial, h⟩
  · -- MethodCorrect for S (setTarget)
    intro md hmd
    simp only [clsS, List.mem_cons, List.not_mem_nil, or_false] at hmd
    subst hmd
    refine ⟨fun C' hC' => by simp [clsS] at hC', fun o vs hval hst hlen => ?_⟩
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
        cases vs with
        | cons _ _ => simp at hlen
        | nil =>
            simp only [clsS, Cmd.substThisArgs_eq_substEnv, Cmd.substEnv_update,
              Expr.substEnv_var]
            change HoareCmd nodeProg
              (.sep (.dyn (.lit (.val (.obj o))) (.lit (.cls "S")))
                (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "S")) []))
              (.update (.val (.obj o)) "t" (.val v))
              (.sep (.dyn (.lit (.val (.obj o))) (.lit (.cls "S")))
                (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "S")) []))
            refine .conseq (.trans asnWeaken_sep_comm (.frame (clsS_predUnfold_Sok hval hst)))
              (.frame .update)
              (.trans (.frame (.trans asnWeaken_field_exists (clsS_predFold_Sok hval hst)))
                asnWeaken_sep_comm)
  · intro B hB; simp [clsS] at hB

/-! ### Verification of `T` -/

private theorem clsT_predFold_tdyn {o : ObjPtr} {d : ClassName}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "T") :
    AsnWeaken nodeProg (.dyn (.lit (.val (.obj o))) (.lit (.cls d)))
      (.pred (.lit (.val (.obj o))) "tdyn" (.lit (.cls "T")) [.lit (.cls d)]) :=
  AsnWeaken.predFold (prog := nodeProg) (o := o) (C := "T") (p := "tdyn")
    (νs := [.cls d]) (cls := clsT) (pd := clsT.preds[0])
    hval hst (by simp [nodeProg]) rfl (by simp [clsT]) rfl rfl

private theorem clsT_predUnfold_tdyn {o : ObjPtr} {d : ClassName}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "T") :
    AsnWeaken nodeProg
      (.pred (.lit (.val (.obj o))) "tdyn" (.lit (.cls "T")) [.lit (.cls d)])
      (.dyn (.lit (.val (.obj o))) (.lit (.cls d))) :=
  AsnWeaken.predUnfold (prog := nodeProg) (o := o) (C := "T") (p := "tdyn")
    (νs := [.cls d]) (cls := clsT) (pd := clsT.preds[0])
    hval hst (by simp [nodeProg]) rfl (by simp [clsT]) rfl rfl

private theorem clsT_predFold_Tok {o : ObjPtr}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "T") :
    AsnWeaken nodeProg (.exists_ "_w" (.field (.lit (.val (.obj o))) "s" (.var "_w")))
      (.pred (.lit (.val (.obj o))) "Tok" (.lit (.cls "T")) []) :=
  AsnWeaken.predFold (prog := nodeProg) (o := o) (C := "T") (p := "Tok")
    (νs := []) (cls := clsT) (pd := clsT.preds[1])
    hval hst (by simp [nodeProg]) rfl (by simp [clsT]) rfl rfl

private theorem clsT_predUnfold_Tok {o : ObjPtr}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "T") :
    AsnWeaken nodeProg (.pred (.lit (.val (.obj o))) "Tok" (.lit (.cls "T")) [])
      (.exists_ "_w" (.field (.lit (.val (.obj o))) "s" (.var "_w"))) :=
  AsnWeaken.predUnfold (prog := nodeProg) (o := o) (C := "T") (p := "Tok")
    (νs := []) (cls := clsT) (pd := clsT.preds[1])
    hval hst (by simp [nodeProg]) rfl (by simp [clsT]) rfl rfl

private theorem clsT_correct : ClassCorrect nodeProg clsT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- CtorCorrect for T
    intro o vs hval hst hlen
    cases vs with
    | cons _ _ => simp [clsT] at hlen
    | nil =>
        refine ⟨.true, .nil, ?_⟩
        simp only [clsT, Cmd.substThisArgs_eq_substEnv, Cmd.substEnv_dynamicCall,
          Expr.substEnv_var, Expr.substEnv_val, List.map_cons, List.map_nil]
        change HoareCmd nodeProg
          (.sep (.sep .true (.field (.lit (.val (.obj o))) "s" (.lit (.val .null))))
            (.dyn (.lit (.val (.obj o))) (.lit (.cls "T"))))
          (.dynamicCall (.val (.obj o)) "setSource" [.val .null])
          (.sep (.pred (.lit (.val (.obj o))) "Tok" (.lit (.cls "T")) [])
            (.dyn (.lit (.val (.obj o))) (.lit (.cls "T"))))
        have hd := HoareCmd.dynamicDispatch (prog := nodeProg) (o := o) (C := "T") (C' := "T")
          (m := "setSource") (cls := clsT) (md := clsT.methods[0]) (vs := [.null])
          (by simp [nodeProg]) rfl (by simp [clsT]) rfl hst rfl
        change HoareCmd nodeProg
          (.and (.dyn (.lit (.val (.obj o))) (.lit (.cls "T")))
            (.sep (.dyn (.lit (.val (.obj o))) (.lit (.cls "T")))
              (.pred (.lit (.val (.obj o))) "Tok" (.lit (.cls "T")) [])))
          (.dynamicCall (.val (.obj o)) "setSource" [.val .null])
          (.sep (.dyn (.lit (.val (.obj o))) (.lit (.cls "T")))
            (.pred (.lit (.val (.obj o))) "Tok" (.lit (.cls "T")) [])) at hd
        refine .conseq ?_ hd asnWeaken_sep_comm
        refine .trans ?_ asnWeaken_dyn_dup_and
        refine .trans asnWeaken_sep_comm ?_
        refine asnWeaken_sep_right (.trans ?_ (clsT_predFold_Tok hval hst))
        exact .trans asnWeaken_true_field asnWeaken_field_exists
  · -- DtorCorrect for T
    refine ⟨fun C' hC' => by simp [clsT] at hC', fun o hval hst => ⟨.true, ?_, .nil⟩⟩
    change HoareCmd nodeProg
      (.sep (.pred (.lit (.val (.obj o))) "tdyn" (.lit (.cls "T")) [.lit (.cls "T")])
        (.pred (.lit (.val (.obj o))) "Tok" (.lit (.cls "T")) []))
      .skip
      (.sep (.sep .true (.exists_ "_w" (.field (.lit (.val (.obj o))) "s" (.var "_w"))))
        (.dyn (.lit (.val (.obj o))) (.lit (.cls "T"))))
    refine .conseq ?_ .skip asnWeaken_id
    refine .trans (asnWeaken_sep_congr (clsT_predUnfold_tdyn hval hst)
      (clsT_predUnfold_Tok hval hst)) ?_
    refine .trans asnWeaken_sep_comm (.frame ?_)
    exact .imply fun _ _ h => by
      rw [sat_sep]
      exact ⟨0, _, (Multiset.zero_add _).symm, (sat_true _ _ _).mpr trivial, h⟩
  · -- MethodCorrect for T (setSource)
    intro md hmd
    simp only [clsT, List.mem_cons, List.not_mem_nil, or_false] at hmd
    subst hmd
    refine ⟨fun C' hC' => by simp [clsT] at hC', fun o vs hval hst hlen => ?_⟩
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
        cases vs with
        | cons _ _ => simp at hlen
        | nil =>
            simp only [clsT, Cmd.substThisArgs_eq_substEnv, Cmd.substEnv_update,
              Expr.substEnv_var]
            change HoareCmd nodeProg
              (.sep (.dyn (.lit (.val (.obj o))) (.lit (.cls "T")))
                (.pred (.lit (.val (.obj o))) "Tok" (.lit (.cls "T")) []))
              (.update (.val (.obj o)) "s" (.val v))
              (.sep (.dyn (.lit (.val (.obj o))) (.lit (.cls "T")))
                (.pred (.lit (.val (.obj o))) "Tok" (.lit (.cls "T")) []))
            refine .conseq (.trans asnWeaken_sep_comm (.frame (clsT_predUnfold_Tok hval hst)))
              (.frame .update)
              (.trans (.frame (.trans asnWeaken_field_exists (clsT_predFold_Tok hval hst)))
                asnWeaken_sep_comm)
  · intro B hB; simp [clsT] at hB

/-! ### Verification of `N : S, T` (Multiple Inheritance & Section 4 Behavioral Subtyping) -/

private theorem clsN_predFold_sdyn {o : ObjPtr} {d : ClassName}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "N") :
    AsnWeaken nodeProg
      (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "sdyn" (.lit (.cls "S")) [.lit (.cls d)])
        (.pred (.sub (.lit (.val (.obj o))) "T") "tdyn" (.lit (.cls "T")) [.lit (.cls d)]))
      (.pred (.lit (.val (.obj o))) "sdyn" (.lit (.cls "N")) [.lit (.cls d)]) :=
  AsnWeaken.predFold (prog := nodeProg) (o := o) (C := "N") (p := "sdyn")
    (νs := [.cls d]) (cls := clsN) (pd := clsN.preds[0])
    hval hst (by simp [nodeProg]) rfl (by simp [clsN]) rfl rfl

private theorem clsN_predUnfold_sdyn {o : ObjPtr} {d : ClassName}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "N") :
    AsnWeaken nodeProg
      (.pred (.lit (.val (.obj o))) "sdyn" (.lit (.cls "N")) [.lit (.cls d)])
      (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "sdyn" (.lit (.cls "S")) [.lit (.cls d)])
        (.pred (.sub (.lit (.val (.obj o))) "T") "tdyn" (.lit (.cls "T")) [.lit (.cls d)])) :=
  AsnWeaken.predUnfold (prog := nodeProg) (o := o) (C := "N") (p := "sdyn")
    (νs := [.cls d]) (cls := clsN) (pd := clsN.preds[0])
    hval hst (by simp [nodeProg]) rfl (by simp [clsN]) rfl rfl

private theorem clsN_predFold_tdyn {o : ObjPtr} {d : ClassName}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "N") :
    AsnWeaken nodeProg
      (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "sdyn" (.lit (.cls "S")) [.lit (.cls d)])
        (.pred (.sub (.lit (.val (.obj o))) "T") "tdyn" (.lit (.cls "T")) [.lit (.cls d)]))
      (.pred (.lit (.val (.obj o))) "tdyn" (.lit (.cls "N")) [.lit (.cls d)]) :=
  AsnWeaken.predFold (prog := nodeProg) (o := o) (C := "N") (p := "tdyn")
    (νs := [.cls d]) (cls := clsN) (pd := clsN.preds[1])
    hval hst (by simp [nodeProg]) rfl (by simp [clsN]) rfl rfl

private theorem clsN_predUnfold_tdyn {o : ObjPtr} {d : ClassName}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "N") :
    AsnWeaken nodeProg
      (.pred (.lit (.val (.obj o))) "tdyn" (.lit (.cls "N")) [.lit (.cls d)])
      (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "sdyn" (.lit (.cls "S")) [.lit (.cls d)])
        (.pred (.sub (.lit (.val (.obj o))) "T") "tdyn" (.lit (.cls "T")) [.lit (.cls d)])) :=
  AsnWeaken.predUnfold (prog := nodeProg) (o := o) (C := "N") (p := "tdyn")
    (νs := [.cls d]) (cls := clsN) (pd := clsN.preds[1])
    hval hst (by simp [nodeProg]) rfl (by simp [clsN]) rfl rfl

private theorem clsN_predFold_Sok {o : ObjPtr}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "N") :
    AsnWeaken nodeProg
      (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "Sok" (.lit (.cls "S")) [])
        (.pred (.sub (.lit (.val (.obj o))) "T") "Tok" (.lit (.cls "T")) []))
      (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "N")) []) :=
  AsnWeaken.predFold (prog := nodeProg) (o := o) (C := "N") (p := "Sok")
    (νs := []) (cls := clsN) (pd := clsN.preds[2])
    hval hst (by simp [nodeProg]) rfl (by simp [clsN]) rfl rfl

private theorem clsN_predUnfold_Sok {o : ObjPtr}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "N") :
    AsnWeaken nodeProg (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "N")) [])
      (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "Sok" (.lit (.cls "S")) [])
        (.pred (.sub (.lit (.val (.obj o))) "T") "Tok" (.lit (.cls "T")) [])) :=
  AsnWeaken.predUnfold (prog := nodeProg) (o := o) (C := "N") (p := "Sok")
    (νs := []) (cls := clsN) (pd := clsN.preds[2])
    hval hst (by simp [nodeProg]) rfl (by simp [clsN]) rfl rfl

private theorem clsN_predFold_Tok {o : ObjPtr}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "N") :
    AsnWeaken nodeProg
      (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "Sok" (.lit (.cls "S")) [])
        (.pred (.sub (.lit (.val (.obj o))) "T") "Tok" (.lit (.cls "T")) []))
      (.pred (.lit (.val (.obj o))) "Tok" (.lit (.cls "N")) []) :=
  AsnWeaken.predFold (prog := nodeProg) (o := o) (C := "N") (p := "Tok")
    (νs := []) (cls := clsN) (pd := clsN.preds[3])
    hval hst (by simp [nodeProg]) rfl (by simp [clsN]) rfl rfl

private theorem clsN_predUnfold_Tok {o : ObjPtr}
    (hval : ValidPtr nodeProg o) (hst : o.staticType = "N") :
    AsnWeaken nodeProg (.pred (.lit (.val (.obj o))) "Tok" (.lit (.cls "N")) [])
      (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "Sok" (.lit (.cls "S")) [])
        (.pred (.sub (.lit (.val (.obj o))) "T") "Tok" (.lit (.cls "T")) [])) :=
  AsnWeaken.predUnfold (prog := nodeProg) (o := o) (C := "N") (p := "Tok")
    (νs := []) (cls := clsN) (pd := clsN.preds[3])
    hval hst (by simp [nodeProg]) rfl (by simp [clsN]) rfl rfl

private theorem aexpr_sub_pred_eq {prog : Program} {o : ObjPtr} {B : ClassName}
    {p : PredName} {idx : AExpr} {args : List AExpr} :
    AsnWeaken prog (.pred (.sub (.lit (.val (.obj o))) B) p idx args)
      (.pred (.lit (.val (.obj (.sub o B)))) p idx args) :=
  .imply fun _ _ h => by
    rw [sat_pred] at h ⊢
    exact h

private theorem aexpr_pred_sub_eq {prog : Program} {o : ObjPtr} {B : ClassName}
    {p : PredName} {idx : AExpr} {args : List AExpr} :
    AsnWeaken prog (.pred (.lit (.val (.obj (.sub o B)))) p idx args)
      (.pred (.sub (.lit (.val (.obj o))) B) p idx args) :=
  .imply fun _ _ h => by
    rw [sat_pred] at h ⊢
    exact h

private theorem aexpr_sub_dyn_eq {prog : Program} {o : ObjPtr} {B C : ClassName} :
    AsnWeaken prog (.dyn (.sub (.lit (.val (.obj o))) B) (.lit (.cls C)))
      (.dyn (.lit (.val (.obj (.sub o B)))) (.lit (.cls C))) :=
  .imply fun _ _ h => by
    rw [sat_dyn] at h ⊢
    exact h

private theorem aexpr_dyn_sub_eq {prog : Program} {o : ObjPtr} {B C : ClassName} :
    AsnWeaken prog (.dyn (.lit (.val (.obj (.sub o B)))) (.lit (.cls C)))
      (.dyn (.sub (.lit (.val (.obj o))) B) (.lit (.cls C))) :=
  .imply fun _ _ h => by
    rw [sat_dyn] at h ⊢
    exact h

private theorem clsN_ctor_step1 {o : ObjPtr} (hst : o.staticType = "N") :
    HoareCmd nodeProg
      (.sep (.sep (.dyn (.lit (.val (.obj (.sub o "S")))) (.lit (.cls "N")))
        (.pred (.lit (.val (.obj (.sub o "S")))) "Sok" (.lit (.cls "N")) []))
        (.dyn (.lit (.val (.obj (.sub o "T")))) (.lit (.cls "N"))))
      (.dynamicCall (.upcast "S" (.val (.obj o))) "setTarget" [.upcast "T" (.val (.obj o))])
      (.sep (.sep (.dyn (.lit (.val (.obj (.sub o "S")))) (.lit (.cls "N")))
        (.pred (.lit (.val (.obj (.sub o "S")))) "Sok" (.lit (.cls "N")) []))
        (.dyn (.lit (.val (.obj (.sub o "T")))) (.lit (.cls "N")))) := by
  have hS : DirectBase nodeProg o.staticType "S" := nodeProg_directBase_iff.mpr ⟨hst, .inl rfl⟩
  have hT : DirectBase nodeProg o.staticType "T" := nodeProg_directBase_iff.mpr ⟨hst, .inr rfl⟩
  refine .frame ?_
  let P0 : Asn := .sep (.dyn (.lit (.val (.obj (.sub o "S")))) (.lit (.cls "N")))
    (.pred (.lit (.val (.obj (.sub o "S")))) "Sok" (.lit (.cls "N")) [])
  have hc1 : Cmd.dynamicCall (.upcast "S" (.val (.obj o))) "setTarget"
      [.upcast "T" (.val (.obj o))] =
      (CmdCtx.dynamicRecv .hole "setTarget" [.upcast "T" (.val (.obj o))]).plug
        (.upcast "S" (.val (.obj o))) := rfl
  rw [hc1]
  refine .context (Q := .and P0 (.eq (.var varResult) (.lit (.val (.obj (.sub o "S")))))) ?_ ?_
  · exact .conseq asnWeaken_and_eq_self (.upcast rfl hS) (fun _ => asnWeaken_id)
  · intro w
    by_cases hw : w = .obj (.sub o "S")
    · subst hw
      have hc2 : (CmdCtx.dynamicRecv .hole "setTarget" [.upcast "T" (.val (.obj o))]).plug
          (.val (.obj (.sub o "S"))) =
          (CmdCtx.dynamicArg (.sub o "S") "setTarget" [] .hole []).plug
            (.upcast "T" (.val (.obj o))) := rfl
      rw [hc2]
      refine .conseq (P' := P0) ?_ (.context (Q := P0) ?_ ?_) asnWeaken_id
      · exact .imply fun _ _ h => ((sat_and _ _ _ _ _).mp h).1
      · exact .conseq (.imply fun _ _ h => sat_subst_mono h) (.upcast rfl hT)
          (fun _ => asnWeaken_id)
      · intro arg
        have hd := HoareCmd.dynamicDispatch (prog := nodeProg) (o := .sub o "S")
          (C := "S") (C' := "N") (m := "setTarget") (cls := clsS) (md := clsS.methods[0])
          (vs := [arg]) (by simp [nodeProg]) rfl (by simp [clsS]) rfl rfl rfl
        change HoareCmd nodeProg
          (.and (.dyn (.lit (.val (.obj (.sub o "S")))) (.lit (.cls "N"))) P0)
          (.dynamicCall (.val (.obj (.sub o "S"))) "setTarget" [.val arg]) P0 at hd
        exact .conseq asnWeaken_dyn_dup_and hd asnWeaken_id
    · exact .conseq (asnWeaken_and_eq_ne_false hw) .false_ asnWeaken_id

private theorem clsN_ctor_step2 {o : ObjPtr} (hst : o.staticType = "N") :
    HoareCmd nodeProg
      (.sep (.sep (.dyn (.lit (.val (.obj (.sub o "T")))) (.lit (.cls "N")))
        (.pred (.lit (.val (.obj (.sub o "T")))) "Tok" (.lit (.cls "N")) []))
        (.dyn (.lit (.val (.obj (.sub o "S")))) (.lit (.cls "N"))))
      (.dynamicCall (.upcast "T" (.val (.obj o))) "setSource" [.upcast "S" (.val (.obj o))])
      (.sep (.sep (.dyn (.lit (.val (.obj (.sub o "T")))) (.lit (.cls "N")))
        (.pred (.lit (.val (.obj (.sub o "T")))) "Tok" (.lit (.cls "N")) []))
        (.dyn (.lit (.val (.obj (.sub o "S")))) (.lit (.cls "N")))) := by
  have hS : DirectBase nodeProg o.staticType "S" := nodeProg_directBase_iff.mpr ⟨hst, .inl rfl⟩
  have hT : DirectBase nodeProg o.staticType "T" := nodeProg_directBase_iff.mpr ⟨hst, .inr rfl⟩
  refine .frame ?_
  let P0 : Asn := .sep (.dyn (.lit (.val (.obj (.sub o "T")))) (.lit (.cls "N")))
    (.pred (.lit (.val (.obj (.sub o "T")))) "Tok" (.lit (.cls "N")) [])
  have hc1 : Cmd.dynamicCall (.upcast "T" (.val (.obj o))) "setSource"
      [.upcast "S" (.val (.obj o))] =
      (CmdCtx.dynamicRecv .hole "setSource" [.upcast "S" (.val (.obj o))]).plug
        (.upcast "T" (.val (.obj o))) := rfl
  rw [hc1]
  refine .context (Q := .and P0 (.eq (.var varResult) (.lit (.val (.obj (.sub o "T")))))) ?_ ?_
  · exact .conseq asnWeaken_and_eq_self (.upcast rfl hT) (fun _ => asnWeaken_id)
  · intro w
    by_cases hw : w = .obj (.sub o "T")
    · subst hw
      have hc2 : (CmdCtx.dynamicRecv .hole "setSource" [.upcast "S" (.val (.obj o))]).plug
          (.val (.obj (.sub o "T"))) =
          (CmdCtx.dynamicArg (.sub o "T") "setSource" [] .hole []).plug
            (.upcast "S" (.val (.obj o))) := rfl
      rw [hc2]
      refine .conseq (P' := P0) ?_ (.context (Q := P0) ?_ ?_) asnWeaken_id
      · exact .imply fun _ _ h => ((sat_and _ _ _ _ _).mp h).1
      · exact .conseq (.imply fun _ _ h => sat_subst_mono h) (.upcast rfl hS)
          (fun _ => asnWeaken_id)
      · intro arg
        have hd := HoareCmd.dynamicDispatch (prog := nodeProg) (o := .sub o "T")
          (C := "T") (C' := "N") (m := "setSource") (cls := clsT) (md := clsT.methods[0])
          (vs := [arg]) (by simp [nodeProg]) rfl (by simp [clsT]) rfl rfl rfl
        change HoareCmd nodeProg
          (.and (.dyn (.lit (.val (.obj (.sub o "T")))) (.lit (.cls "N"))) P0)
          (.dynamicCall (.val (.obj (.sub o "T"))) "setSource" [.val arg]) P0 at hd
        exact .conseq asnWeaken_dyn_dup_and hd asnWeaken_id
    · exact .conseq (asnWeaken_and_eq_ne_false hw) .false_ asnWeaken_id

private theorem clsN_correct : ClassCorrect nodeProg clsN := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- CtorCorrect for N : S, T
    intro o vs hval hst hlen
    cases vs with
    | cons _ _ => simp [clsN] at hlen
    | nil =>
        have hS : DirectBase nodeProg o.staticType "S" :=
          nodeProg_directBase_iff.mpr ⟨hst, .inl rfl⟩
        have hT : DirectBase nodeProg o.staticType "T" :=
          nodeProg_directBase_iff.mpr ⟨hst, .inr rfl⟩
        have hvalS : ValidPtr nodeProg (.sub o "S") := .sub hval hS
        have hvalT : ValidPtr nodeProg (.sub o "T") := .sub hval hT
        let P1 : Asn := .pred (.lit (.val (.obj (.sub o "S")))) "Sok" (.lit (.cls "S")) []
        let P2 : Asn := .sep P1 (.pred (.lit (.val (.obj (.sub o "T")))) "Tok" (.lit (.cls "T")) [])
        refine ⟨P2, ?_, ?_⟩
        · -- Base initializers S() then T()
          refine .cons (P₁ := P1) ?_ (.cons (P₁ := P2) ?_ .nil)
          · exact HoareCtor.construct (prog := nodeProg) (o := .sub o "S") (C := "S")
              (cls := clsS) (vs := []) (by simp [nodeProg]) rfl hvalS rfl rfl
          · have hctT := HoareCtor.construct (prog := nodeProg) (o := .sub o "T") (C := "T")
              (cls := clsT) (vs := []) (by simp [nodeProg]) rfl hvalT rfl rfl
            have hfrT := HoareCtor.frame (R := P1) hctT
            refine .conseq ?_ hfrT ?_
            · exact .imply fun _ _ h => by
                change Sat nodeProg _ _ (.sep .true P1)
                rw [sat_sep]
                exact ⟨0, _, (Multiset.zero_add _).symm, (sat_true _ _ _).mpr trivial, h⟩
            · change AsnWeaken nodeProg
                (.sep (.sep (.pred (.lit (.val (.obj (.sub o "T")))) "Tok" (.lit (.cls "T")) [])
                    (.dyn (.lit (.val (.obj (.sub o "T")))) (.lit (.cls "T")))) P1)
                (.sep P2 (.dyn (.lit (.val (.obj (.sub o "T")))) (.lit (.cls "T"))))
              exact .trans (.frame asnWeaken_sep_comm)
                (.trans asnWeaken_sep_assoc_lr
                  (.trans asnWeaken_sep_comm (.frame asnWeaken_sep_comm)))
        · -- Body of N(): dynamic calls to setTarget and setSource
          simp only [clsN, Cmd.substThisArgs_eq_substEnv, Cmd.substEnv_seq,
            Cmd.substEnv_dynamicCall, Expr.substEnv_upcast, Expr.substEnv_var,
            List.map_cons, List.map_nil]
          change HoareCmd nodeProg
            (.sep (.sep P2 .true) (.dyn (.lit (.val (.obj o))) (.lit (.cls "N"))))
            (.seq
              (.dynamicCall (.upcast "S" (.val (.obj o))) "setTarget" [.upcast "T" (.val (.obj o))])
              (.dynamicCall (.upcast "T" (.val (.obj o))) "setSource"
                [.upcast "S" (.val (.obj o))]))
            (.sep
              (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "sdyn" (.lit (.cls "S"))
                  [.lit (.cls "N")])
                (.pred (.sub (.lit (.val (.obj o))) "T") "tdyn" (.lit (.cls "T"))
                  [.lit (.cls "N")]))
              (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "Sok" (.lit (.cls "S")) [])
                (.pred (.sub (.lit (.val (.obj o))) "T") "Tok" (.lit (.cls "T")) [])))
          have hsplit : AsnWeaken nodeProg (.dyn (.lit (.val (.obj o))) (.lit (.cls "N")))
              (.sep (.dyn (.lit (.val (.obj (.sub o "S")))) (.lit (.cls "N")))
                (.dyn (.lit (.val (.obj (.sub o "T")))) (.lit (.cls "N")))) :=
            AsnWeaken.dynTypeSplit (prog := nodeProg) (o := o) (C := "N") (C' := "N")
              (b := "S") (bs := ["T"]) hst rfl
          have hmoveS_down : AsnWeaken nodeProg
              (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "N")) [])
              (.pred (.lit (.val (.obj (.sub o "S")))) "Sok" (.lit (.cls "N")) []) :=
            AsnWeaken.movePredDown (prog := nodeProg) (o := o) (C := "N") (C' := "S") (C'' := "N")
              (p := "Sok") (νs := []) hst (nodeProg_directBase_iff.mpr ⟨rfl, .inl rfl⟩) (by decide)
          have hmoveS_up : AsnWeaken nodeProg
              (.pred (.lit (.val (.obj (.sub o "S")))) "Sok" (.lit (.cls "N")) [])
              (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "N")) []) :=
            AsnWeaken.movePredUp (prog := nodeProg) (o := o) (C := "N") (C' := "S") (C'' := "N")
              (p := "Sok") (νs := []) hst (nodeProg_directBase_iff.mpr ⟨rfl, .inl rfl⟩) (by decide)
          have hmoveT_down : AsnWeaken nodeProg
              (.pred (.lit (.val (.obj o))) "Tok" (.lit (.cls "N")) [])
              (.pred (.lit (.val (.obj (.sub o "T")))) "Tok" (.lit (.cls "N")) []) :=
            AsnWeaken.movePredDown (prog := nodeProg) (o := o) (C := "N") (C' := "T") (C'' := "N")
              (p := "Tok") (νs := []) hst (nodeProg_directBase_iff.mpr ⟨rfl, .inr rfl⟩) (by decide)
          have hmoveT_up : AsnWeaken nodeProg
              (.pred (.lit (.val (.obj (.sub o "T")))) "Tok" (.lit (.cls "N")) [])
              (.pred (.lit (.val (.obj o))) "Tok" (.lit (.cls "N")) []) :=
            AsnWeaken.movePredUp (prog := nodeProg) (o := o) (C := "N") (C' := "T") (C'' := "N")
              (p := "Tok") (νs := []) hst (nodeProg_directBase_iff.mpr ⟨rfl, .inr rfl⟩) (by decide)
          refine .seq (.conseq ?_ (clsN_ctor_step1 hst) ?_)
            (.conseq asnWeaken_id (clsN_ctor_step2 hst) ?_)
          · -- Before step1
            have h1 : AsnWeaken nodeProg (.sep (.sep P2 .true)
                (.dyn (.lit (.val (.obj o))) (.lit (.cls "N"))))
                (.sep (.pred (.lit (.val (.obj (.sub o "S")))) "Sok" (.lit (.cls "N")) [])
                  (.sep (.dyn (.lit (.val (.obj (.sub o "S")))) (.lit (.cls "N")))
                    (.dyn (.lit (.val (.obj (.sub o "T")))) (.lit (.cls "N"))))) := by
              refine asnWeaken_sep_congr ?_ hsplit
              have habs : AsnWeaken nodeProg (.sep P2 .true) P2 :=
                .trans (.frame asnWeaken_sep_comm)
                  (.trans asnWeaken_sep_assoc_lr
                    (.trans (asnWeaken_sep_right (clsS_Sok_absorb_true hvalS rfl))
                      asnWeaken_sep_comm))
              refine .trans habs ?_
              refine .trans (asnWeaken_sep_congr aexpr_pred_sub_eq aexpr_pred_sub_eq) ?_
              exact .trans (clsN_predFold_Sok hval hst) hmoveS_down
            refine .trans h1 ?_
            exact .trans asnWeaken_sep_assoc_rl (.frame asnWeaken_sep_comm)
          · -- Between step1 and step2
            have hswap : AsnWeaken nodeProg
                (.pred (.lit (.val (.obj (.sub o "S")))) "Sok" (.lit (.cls "N")) [])
                (.pred (.lit (.val (.obj (.sub o "T")))) "Tok" (.lit (.cls "N")) []) :=
              .trans hmoveS_up (.trans (clsN_predUnfold_Sok hval hst)
                (.trans (clsN_predFold_Tok hval hst) hmoveT_down))
            refine .trans (.frame (asnWeaken_sep_right hswap)) ?_
            exact .trans asnWeaken_sep_assoc_lr
              (.trans asnWeaken_sep_comm (.frame asnWeaken_sep_comm))
          · -- After step2 -> (sdyn_S(N) * tdyn_T(N)) * (Sok_S() * Tok_T())
            have hSok : AsnWeaken nodeProg
                (.pred (.lit (.val (.obj (.sub o "T")))) "Tok" (.lit (.cls "N")) [])
                (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "Sok" (.lit (.cls "S")) [])
                  (.pred (.sub (.lit (.val (.obj o))) "T") "Tok" (.lit (.cls "T")) [])) :=
              .trans hmoveT_up (clsN_predUnfold_Tok hval hst)
            have hsdyn : AsnWeaken nodeProg
                (.sep (.dyn (.lit (.val (.obj (.sub o "S")))) (.lit (.cls "N")))
                  (.dyn (.lit (.val (.obj (.sub o "T")))) (.lit (.cls "N"))))
                (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "sdyn" (.lit (.cls "S"))
                    [.lit (.cls "N")])
                  (.pred (.sub (.lit (.val (.obj o))) "T") "tdyn" (.lit (.cls "T"))
                    [.lit (.cls "N")])) :=
              asnWeaken_sep_congr
                (.trans (clsS_predFold_sdyn hvalS rfl) aexpr_pred_sub_eq)
                (.trans (clsT_predFold_tdyn hvalT rfl) aexpr_pred_sub_eq)
            refine .trans (.frame (asnWeaken_sep_right hSok)) ?_
            refine .trans (.frame asnWeaken_sep_comm) ?_
            refine .trans asnWeaken_sep_assoc_lr ?_
            refine .trans asnWeaken_sep_comm ?_
            exact .frame (.trans asnWeaken_sep_comm hsdyn)
  · -- DtorCorrect for N : S, T (including Section 4 behavioral subtyping proof tree!)
    refine ⟨?_, ?_⟩
    · -- DtorOverrideCorrect for S and T
      intro C' hC'
      simp only [clsN, List.mem_cons, List.not_mem_nil, or_false] at hC'
      rcases hC' with rfl | rfl
      · -- ~N overrides ~S (AMovePred)
        refine .mk (clsC := clsN) (clsC' := clsS) (by simp [nodeProg]) rfl (by simp [nodeProg]) rfl
          ?_ (fun C'' hC'' => by simp [clsS] at hC'')
        intro o o' hval hst hdc
        obtain ⟨rfl, hst'⟩ := nodeProg_downcast_N_of_base (.inl rfl) hval hst hdc
        have hS : DirectBase nodeProg "N" "S" := nodeProg_directBase_iff.mpr ⟨rfl, .inl rfl⟩
        change SpecDerives nodeProg
          (.sep (.pred (.lit (.val (.obj o'))) "sdyn" (.lit (.cls "N")) [.lit (.cls "N")])
            (.pred (.lit (.val (.obj o'))) "Sok" (.lit (.cls "N")) [])) .true
          (.sep (.pred (.lit (.val (.obj (.sub o' "S")))) "sdyn" (.lit (.cls "N"))
              [.lit (.cls "N")])
            (.pred (.lit (.val (.obj (.sub o' "S")))) "Sok" (.lit (.cls "N")) [])) .true
        refine .conseq ?_ .leaf asnWeaken_id
        exact asnWeaken_sep_congr
          (AsnWeaken.movePredUp (C'' := "N") (νs := [.cls "N"]) hst' hS (by decide))
          (AsnWeaken.movePredUp (C'' := "N") (νs := []) hst' hS (by decide))
      · -- ~N overrides ~T (exact Section 4 proof tree, `main.tex:566-601`!)
        refine .mk (clsC := clsN) (clsC' := clsT) (by simp [nodeProg]) rfl (by simp [nodeProg]) rfl
          ?_ (fun C'' hC'' => by simp [clsT] at hC'')
        intro o o' hval hst hdc
        obtain ⟨rfl, hst'⟩ := nodeProg_downcast_N_of_base (.inr rfl) hval hst hdc
        have hval' : ValidPtr nodeProg o' := (downcast_validPtr_subClass hval hdc).1
        have hT : DirectBase nodeProg "N" "T" := nodeProg_directBase_iff.mpr ⟨rfl, .inr rfl⟩
        change SpecDerives nodeProg
          (.sep (.pred (.lit (.val (.obj o'))) "sdyn" (.lit (.cls "N")) [.lit (.cls "N")])
            (.pred (.lit (.val (.obj o'))) "Sok" (.lit (.cls "N")) [])) .true
          (.sep (.pred (.lit (.val (.obj (.sub o' "T")))) "tdyn" (.lit (.cls "N"))
              [.lit (.cls "N")])
            (.pred (.lit (.val (.obj (.sub o' "T")))) "Tok" (.lit (.cls "N")) [])) .true
        refine .conseq ?_ .leaf asnWeaken_id
        exact asnWeaken_sep_congr
          (.trans (AsnWeaken.movePredUp (C'' := "N") (νs := [.cls "N"]) hst' hT (by decide))
            (.trans (clsN_predUnfold_tdyn hval' hst') (clsN_predFold_sdyn hval' hst')))
          (.trans (AsnWeaken.movePredUp (C'' := "N") (νs := []) hst' hT (by decide))
            (.trans (clsN_predUnfold_Tok hval' hst') (clsN_predFold_Sok hval' hst')))
    · -- Destructor body + reverse base destructors ~T then ~S
      intro o hval hst
      have hS : DirectBase nodeProg o.staticType "S" := nodeProg_directBase_iff.mpr ⟨hst, .inl rfl⟩
      have hT : DirectBase nodeProg o.staticType "T" := nodeProg_directBase_iff.mpr ⟨hst, .inr rfl⟩
      have hvalS : ValidPtr nodeProg (.sub o "S") := .sub hval hS
      have hvalT : ValidPtr nodeProg (.sub o "T") := .sub hval hT
      let PS : Asn := .pred (.lit (.val (.obj (.sub o "S")))) "Sok" (.lit (.cls "S")) []
      let PT : Asn := .pred (.lit (.val (.obj (.sub o "T")))) "Tok" (.lit (.cls "T")) []
      refine ⟨.sep PS PT, ?_, ?_⟩
      · -- Body of ~N() is skip; join dyn(o_S, N) * dyn(o_T, N) -> dyn(o, N) via ADyntype!
        change HoareCmd nodeProg
          (.sep (.pred (.lit (.val (.obj o))) "sdyn" (.lit (.cls "N")) [.lit (.cls "N")])
            (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "N")) []))
          .skip
          (.sep (.sep (.sep PS PT) .true) (.dyn (.lit (.val (.obj o))) (.lit (.cls "N"))))
        refine .conseq ?_ .skip asnWeaken_id
        have hjoin : AsnWeaken nodeProg
            (.sep (.dyn (.lit (.val (.obj (.sub o "S")))) (.lit (.cls "N")))
              (.dyn (.lit (.val (.obj (.sub o "T")))) (.lit (.cls "N"))))
            (.dyn (.lit (.val (.obj o))) (.lit (.cls "N"))) :=
          AsnWeaken.dynTypeJoin (prog := nodeProg) (o := o) (C := "N") (C' := "N")
            (b := "S") (bs := ["T"]) hst rfl (by decide)
        have hsdyn_to_dyn : AsnWeaken nodeProg
            (.pred (.lit (.val (.obj o))) "sdyn" (.lit (.cls "N")) [.lit (.cls "N")])
            (.dyn (.lit (.val (.obj o))) (.lit (.cls "N"))) :=
          .trans (clsN_predUnfold_sdyn hval hst)
            (.trans (asnWeaken_sep_congr
                (.trans aexpr_sub_pred_eq (clsS_predUnfold_sdyn hvalS rfl))
                (.trans aexpr_sub_pred_eq (clsT_predUnfold_tdyn hvalT rfl)))
              hjoin)
        have hSok_to_PSPT : AsnWeaken nodeProg
            (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "N")) [])
            (.sep (.sep PS PT) .true) :=
          .trans (clsN_predUnfold_Sok hval hst)
            (.trans (asnWeaken_sep_congr aexpr_sub_pred_eq aexpr_sub_pred_eq)
              (.imply fun _ _ h => by
                rw [sat_sep]
                exact ⟨_, 0, (Multiset.add_zero _).symm, h, (sat_true _ _ _).mpr trivial⟩))
        exact .trans (asnWeaken_sep_congr hsdyn_to_dyn hSok_to_PSPT) asnWeaken_sep_comm
      · -- Reverse base destructors: ["T", "S"]
        change DtorBasesCorrect nodeProg o (.sep PS PT) ["T", "S"] .true
        refine .cons (P₁ := PS) ?_ (.cons (P₁ := .true) ?_ .nil)
        · -- Destruct T subobject, framing PS
          have hdT := HoareDtor.destruct (prog := nodeProg) (o := .sub o "T") (C := "T")
            (cls := clsT) (by simp [nodeProg]) rfl hvalT rfl
          change HoareDtor nodeProg
            (.sep (.pred (.lit (.val (.obj (.sub o "T")))) "tdyn" (.lit (.cls "T"))
                [.lit (.cls "T")])
              PT)
            (.sub o "T") "T" .true at hdT
          refine .conseq ?_ (.frame (R := PS) hdT) ?_
          · exact .trans asnWeaken_sep_assoc_lr
              (.trans asnWeaken_sep_comm
                (.frame (.trans asnWeaken_sep_comm (.frame (clsT_predFold_tdyn hvalT rfl)))))
          · exact .trans asnWeaken_sep_comm (clsS_Sok_absorb_true hvalS rfl)
        · -- Destruct S subobject
          have hdS := HoareDtor.destruct (prog := nodeProg) (o := .sub o "S") (C := "S")
            (cls := clsS) (by simp [nodeProg]) rfl hvalS rfl
          change HoareDtor nodeProg
            (.sep (.pred (.lit (.val (.obj (.sub o "S")))) "sdyn" (.lit (.cls "S"))
                [.lit (.cls "S")])
              PS)
            (.sub o "S") "S" .true at hdS
          exact .conseq (.trans asnWeaken_sep_comm (.frame (clsS_predFold_sdyn hvalS rfl)))
            hdS asnWeaken_id
  · -- MethodCorrect for N (setTarget and setSource)
    intro md hmd
    simp only [clsN, List.mem_cons, List.not_mem_nil, or_false] at hmd
    rcases hmd with rfl | rfl
    · -- N::setTarget
      refine ⟨?_, ?_⟩
      · intro C' hC' cls' hcls' hname' md' hmd' hmname'
        simp only [clsN, List.mem_cons, List.not_mem_nil, or_false] at hC'
        simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls'
        rcases hC' with rfl | rfl
        · rcases hcls' with rfl | rfl | rfl
          · simp only [clsS, List.mem_cons, List.not_mem_nil, or_false] at hmd'
            subst hmd'
            refine .mk (clsC := clsN) (clsC' := clsS) (mdC := clsN.methods[0])
              (mdC' := clsS.methods[0]) (by simp [nodeProg]) rfl (by simp [clsN]) rfl
              (by simp [nodeProg]) rfl (by simp [clsS]) rfl rfl ?_
              (fun C'' hC'' => by simp [clsS] at hC'')
            intro o o' vs hval hst hdc hlen
            obtain ⟨rfl, hst'⟩ := nodeProg_downcast_N_of_base (.inl rfl) hval hst hdc
            have hS : DirectBase nodeProg "N" "S" := nodeProg_directBase_iff.mpr ⟨rfl, .inl rfl⟩
            change SpecDerives nodeProg
              (.sep (.dyn (.sub (.lit (.val (.obj o'))) "S") (.lit (.cls "N")))
                (.pred (.lit (.val (.obj o'))) "Sok" (.lit (.cls "N")) []))
              (.sep (.dyn (.sub (.lit (.val (.obj o'))) "S") (.lit (.cls "N")))
                (.pred (.lit (.val (.obj o'))) "Sok" (.lit (.cls "N")) []))
              (.sep (.dyn (.lit (.val (.obj (.sub o' "S")))) (.lit (.cls "N")))
                (.pred (.lit (.val (.obj (.sub o' "S")))) "Sok" (.lit (.cls "N")) []))
              (.sep (.dyn (.lit (.val (.obj (.sub o' "S")))) (.lit (.cls "N")))
                (.pred (.lit (.val (.obj (.sub o' "S")))) "Sok" (.lit (.cls "N")) []))
            exact .conseq (asnWeaken_sep_congr aexpr_dyn_sub_eq
                (AsnWeaken.movePredUp (C'' := "N") (νs := []) hst' hS (by decide)))
              .leaf
              (asnWeaken_sep_congr aexpr_sub_dyn_eq
                (AsnWeaken.movePredDown (C'' := "N") (νs := []) hst' hS (by decide)))
          · simp [clsT] at hname'
          · simp [clsN] at hname'
        · rcases hcls' with rfl | rfl | rfl
          · simp [clsS] at hname'
          · simp only [clsT, List.mem_cons, List.not_mem_nil, or_false] at hmd'
            subst hmd'; simp at hmname'
          · simp [clsN] at hname'
      · intro o vs hval hst hlen
        cases vs with
        | nil => simp at hlen
        | cons v vs =>
            cases vs with
            | cons _ _ => simp at hlen
            | nil =>
                have hS : DirectBase nodeProg o.staticType "S" :=
                  nodeProg_directBase_iff.mpr ⟨hst, .inl rfl⟩
                have hvalS : ValidPtr nodeProg (.sub o "S") := .sub hval hS
                simp only [clsN, Cmd.substThisArgs_eq_substEnv, Cmd.substEnv_update,
                  Expr.substEnv_upcast, Expr.substEnv_var]
                change HoareCmd nodeProg
                  (.sep (.dyn (.sub (.lit (.val (.obj o))) "S") (.lit (.cls "N")))
                    (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "N")) []))
                  (.update (.upcast "S" (.val (.obj o))) "t" (.val v))
                  (.sep (.dyn (.sub (.lit (.val (.obj o))) "S") (.lit (.cls "N")))
                    (.pred (.lit (.val (.obj o))) "Sok" (.lit (.cls "N")) []))
                let FR : Asn := .sep (.dyn (.sub (.lit (.val (.obj o))) "S") (.lit (.cls "N")))
                  (.pred (.sub (.lit (.val (.obj o))) "T") "Tok" (.lit (.cls "T")) [])
                refine .conseq ?_ (.frame (R := FR) (hoareCmd_upcast_update hS)) ?_
                · refine .trans (asnWeaken_sep_right (clsN_predUnfold_Sok hval hst)) ?_
                  refine .trans asnWeaken_sep_assoc_rl ?_
                  refine .trans (.frame asnWeaken_sep_comm) ?_
                  refine .trans asnWeaken_sep_assoc_lr ?_
                  exact .frame (.trans aexpr_sub_pred_eq (clsS_predUnfold_Sok hvalS rfl))
                · refine .trans (.frame (.trans asnWeaken_field_exists
                      (.trans (clsS_predFold_Sok hvalS rfl) aexpr_pred_sub_eq))) ?_
                  refine .trans asnWeaken_sep_assoc_rl ?_
                  refine .trans (.frame asnWeaken_sep_comm) ?_
                  refine .trans asnWeaken_sep_assoc_lr ?_
                  exact asnWeaken_sep_right (clsN_predFold_Sok hval hst)
    · -- N::setSource
      refine ⟨?_, ?_⟩
      · intro C' hC' cls' hcls' hname' md' hmd' hmname'
        simp only [clsN, List.mem_cons, List.not_mem_nil, or_false] at hC'
        simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls'
        rcases hC' with rfl | rfl
        · rcases hcls' with rfl | rfl | rfl
          · simp only [clsS, List.mem_cons, List.not_mem_nil, or_false] at hmd'
            subst hmd'; simp at hmname'
          · simp [clsT] at hname'
          · simp [clsN] at hname'
        · rcases hcls' with rfl | rfl | rfl
          · simp [clsS] at hname'
          · simp only [clsT, List.mem_cons, List.not_mem_nil, or_false] at hmd'
            subst hmd'
            refine .mk (clsC := clsN) (clsC' := clsT) (mdC := clsN.methods[1])
              (mdC' := clsT.methods[0]) (by simp [nodeProg]) rfl (by simp [clsN]) rfl
              (by simp [nodeProg]) rfl (by simp [clsT]) rfl rfl ?_
              (fun C'' hC'' => by simp [clsT] at hC'')
            intro o o' vs hval hst hdc hlen
            obtain ⟨rfl, hst'⟩ := nodeProg_downcast_N_of_base (.inr rfl) hval hst hdc
            have hT : DirectBase nodeProg "N" "T" := nodeProg_directBase_iff.mpr ⟨rfl, .inr rfl⟩
            change SpecDerives nodeProg
              (.sep (.dyn (.sub (.lit (.val (.obj o'))) "T") (.lit (.cls "N")))
                (.pred (.lit (.val (.obj o'))) "Tok" (.lit (.cls "N")) []))
              (.sep (.dyn (.sub (.lit (.val (.obj o'))) "T") (.lit (.cls "N")))
                (.pred (.lit (.val (.obj o'))) "Tok" (.lit (.cls "N")) []))
              (.sep (.dyn (.lit (.val (.obj (.sub o' "T")))) (.lit (.cls "N")))
                (.pred (.lit (.val (.obj (.sub o' "T")))) "Tok" (.lit (.cls "N")) []))
              (.sep (.dyn (.lit (.val (.obj (.sub o' "T")))) (.lit (.cls "N")))
                (.pred (.lit (.val (.obj (.sub o' "T")))) "Tok" (.lit (.cls "N")) []))
            exact .conseq (asnWeaken_sep_congr aexpr_dyn_sub_eq
                (AsnWeaken.movePredUp (C'' := "N") (νs := []) hst' hT (by decide)))
              .leaf
              (asnWeaken_sep_congr aexpr_sub_dyn_eq
                (AsnWeaken.movePredDown (C'' := "N") (νs := []) hst' hT (by decide)))
          · simp [clsN] at hname'
      · intro o vs hval hst hlen
        cases vs with
        | nil => simp at hlen
        | cons v vs =>
            cases vs with
            | cons _ _ => simp at hlen
            | nil =>
                have hT : DirectBase nodeProg o.staticType "T" :=
                  nodeProg_directBase_iff.mpr ⟨hst, .inr rfl⟩
                have hvalT : ValidPtr nodeProg (.sub o "T") := .sub hval hT
                simp only [clsN, Cmd.substThisArgs_eq_substEnv, Cmd.substEnv_update,
                  Expr.substEnv_upcast, Expr.substEnv_var]
                change HoareCmd nodeProg
                  (.sep (.dyn (.sub (.lit (.val (.obj o))) "T") (.lit (.cls "N")))
                    (.pred (.lit (.val (.obj o))) "Tok" (.lit (.cls "N")) []))
                  (.update (.upcast "T" (.val (.obj o))) "s" (.val v))
                  (.sep (.dyn (.sub (.lit (.val (.obj o))) "T") (.lit (.cls "N")))
                    (.pred (.lit (.val (.obj o))) "Tok" (.lit (.cls "N")) []))
                let FR : Asn := .sep (.dyn (.sub (.lit (.val (.obj o))) "T") (.lit (.cls "N")))
                  (.pred (.sub (.lit (.val (.obj o))) "S") "Sok" (.lit (.cls "S")) [])
                refine .conseq ?_ (.frame (R := FR) (hoareCmd_upcast_update hT)) ?_
                · refine .trans (asnWeaken_sep_right
                      (.trans (clsN_predUnfold_Tok hval hst) asnWeaken_sep_comm)) ?_
                  refine .trans asnWeaken_sep_assoc_rl ?_
                  refine .trans (.frame asnWeaken_sep_comm) ?_
                  refine .trans asnWeaken_sep_assoc_lr ?_
                  exact .frame (.trans aexpr_sub_pred_eq (clsT_predUnfold_Tok hvalT rfl))
                · refine .trans (.frame (.trans asnWeaken_field_exists
                      (.trans (clsT_predFold_Tok hvalT rfl) aexpr_pred_sub_eq))) ?_
                  refine .trans asnWeaken_sep_assoc_rl ?_
                  refine .trans (.frame asnWeaken_sep_comm) ?_
                  refine .trans asnWeaken_sep_assoc_lr ?_
                  exact asnWeaken_sep_right
                    (.trans asnWeaken_sep_comm (clsN_predFold_Tok hval hst))
  · -- N overrides all base methods (setTarget from S, setSource from T)
    intro B hB clsB hclsB hnameB mdB hmdB
    simp only [clsN, List.mem_cons, List.not_mem_nil, or_false] at hB
    simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hclsB
    rcases hB with rfl | rfl
    · rcases hclsB with rfl | rfl | rfl
      · simp only [clsS, List.mem_cons, List.not_mem_nil, or_false] at hmdB
        subst hmdB
        exact ⟨clsN.methods[0], by simp [clsN], rfl, rfl⟩
      · simp [clsT] at hnameB
      · simp [clsN] at hnameB
    · rcases hclsB with rfl | rfl | rfl
      · simp [clsS] at hnameB
      · simp only [clsT, List.mem_cons, List.not_mem_nil, or_false] at hmdB
        subst hmdB
        exact ⟨clsN.methods[1], by simp [clsN], rfl, rfl⟩
      · simp [clsN] at hnameB

/-! ### Verification of `nodeProg.main` and Joint Non-Vacuity Witness -/

private theorem nodeProg_main_correct : HoareCmd nodeProg .true nodeProg.main .true := by
  change HoareCmd nodeProg .true
    (.letIn "n" (.new "N" []) (.letIn "t" (.upcast "T" (.var "n")) (.delete (.var "t")))) .true
  have hnew := HoareExpr.new (prog := nodeProg) (C := "N") (cls := clsN) (vs := [])
    (by simp [nodeProg]) rfl rfl
  change HoareExpr nodeProg .true (.new "N" []) _ at hnew
  refine .letIn hnew fun v => ?_
  simp only [Cmd.subst_eq_substEnv, Cmd.substEnv_letIn, Cmd.substEnv_delete,
    Expr.substEnv_upcast, Expr.substEnv_var]
  change HoareCmd nodeProg _ (.letIn "t" (.upcast "T" (.val v)) (.delete (.var "t"))) .true
  cases v with
  | null =>
      refine .conseq ?_ .false_ asnWeaken_id
      exact .imply fun _ _ h => by
        rw [Asn.subst_sep, Asn.subst_cted, sat_sep] at h
        rcases h with ⟨_, _, _, _, hct⟩
        rw [sat_cted] at hct
        rcases hct with ⟨_, _, _, h1, _⟩
        cases h1
  | obj o =>
      by_cases hN : ValidPtr nodeProg o ∧ o.staticType = "N"
      · obtain ⟨hval, hst⟩ := hN
        have hT : DirectBase nodeProg "N" "T" := nodeProg_directBase_iff.mpr ⟨rfl, .inr rfl⟩
        -- Fold subobject predicates into N's tdyn_N/Tok_N and move cted/preds down to o_T
        let PostNew : Asn := .sep
          (.sep
            (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "sdyn" (.lit (.cls "S"))
                [.lit (.cls "N")])
              (.pred (.sub (.lit (.val (.obj o))) "T") "tdyn" (.lit (.cls "T")) [.lit (.cls "N")]))
            (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "Sok" (.lit (.cls "S")) [])
              (.pred (.sub (.lit (.val (.obj o))) "T") "Tok" (.lit (.cls "T")) [])))
          (.cted (.lit (.val (.obj o))) (.lit (.cls "N")))
        let PreDel : Asn := .sep (.cted (.lit (.val (.obj (.sub o "T")))) (.lit (.cls "N")))
          (.sep (.pred (.lit (.val (.obj (.sub o "T")))) "tdyn" (.lit (.cls "N")) [.lit (.cls "N")])
            (.pred (.lit (.val (.obj (.sub o "T")))) "Tok" (.lit (.cls "N")) []))
        have hprep : AsnWeaken nodeProg PostNew PreDel := by
          refine .trans asnWeaken_sep_comm ?_
          refine asnWeaken_sep_congr
            (AsnWeaken.moveCtedDown hst hT (by decide)) ?_
          exact asnWeaken_sep_congr
            (.trans (clsN_predFold_tdyn hval hst)
              (AsnWeaken.movePredDown (C'' := "N") (νs := [.cls "N"]) hst hT (by decide)))
            (.trans (clsN_predFold_Tok hval hst)
              (AsnWeaken.movePredDown (C'' := "N") (νs := []) hst hT (by decide)))
        refine .letIn (Q := .and PreDel (.eq (.var varResult) (.lit (.val (.obj (.sub o "T"))))))
          ?_ ?_
        · refine .conseq ?_ (.upcast hst hT) (fun _ => asnWeaken_id)
          exact .trans hprep asnWeaken_and_eq_self
        · intro t
          simp only [Cmd.subst_eq_substEnv, Cmd.substEnv_delete, Expr.substEnv_var]
          change HoareCmd nodeProg _ (.delete (.val t)) .true
          by_cases ht : t = .obj (.sub o "T")
          · subst ht
            have hdel := HoareCmd.delete (prog := nodeProg) (o := .sub o "T") (C := "T") (C' := "N")
              (cls := clsT) (by simp [nodeProg]) rfl rfl
            change HoareCmd nodeProg PreDel (.delete (.val (.obj (.sub o "T")))) .true at hdel
            refine .conseq ?_ hdel asnWeaken_id
            exact .imply fun _ _ h => ((sat_and _ _ _ _ _).mp h).1
          · exact .conseq (asnWeaken_and_eq_ne_false ht) .false_ asnWeaken_id
      · refine .conseq ?_ .false_ asnWeaken_id
        exact .imply fun _ _ h => by
          change Sat nodeProg _ _
            (.sep
              (.sep
                (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "sdyn" (.lit (.cls "S"))
                    [.lit (.cls "N")])
                  (.pred (.sub (.lit (.val (.obj o))) "T") "tdyn" (.lit (.cls "T"))
                    [.lit (.cls "N")]))
                (.sep (.pred (.sub (.lit (.val (.obj o))) "S") "Sok" (.lit (.cls "S")) [])
                  (.pred (.sub (.lit (.val (.obj o))) "T") "Tok" (.lit (.cls "T")) [])))
              (.cted (.lit (.val (.obj o))) (.lit (.cls "N")))) at h
          rw [sat_sep] at h
          rcases h with ⟨_, _, _, h1, _⟩
          rw [sat_sep] at h1
          rcases h1 with ⟨_, _, _, h2, _⟩
          rw [sat_sep] at h2
          rcases h2 with ⟨_, _, _, hS, _⟩
          rw [sat_pred] at hS
          simp only [evalAExpr_sub, evalAExpr_lit, Option.some.injEq, AVal.val.injEq,
            Val.obj.injEq] at hS
          rcases hS with ⟨_, _, _, _, rfl, _, _, hvalS, _, _⟩
          cases hvalS with
          | sub hval hdb =>
              exact (sat_false _ _ _).mpr (hN ⟨hval, (nodeProg_directBase_iff.mp hdb).1⟩)

/-- Joint non-vacuity witness: the Section 4 multiple-inheritance program `nodeProg` satisfies
`ProgramCorrect nodeProg` (hence `Program.WellFormed`, all class/method/ctor/dtor checks, and
`main` verification). -/
theorem nodeProg_correct : ProgramCorrect nodeProg := by
  refine ⟨nodeProg_wellFormed, ?_, nodeProg_main_correct⟩
  intro cls hcls
  simp only [nodeProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
  rcases hcls with rfl | rfl | rfl
  · exact clsS_correct
  · exact clsT_correct
  · exact clsN_correct

/-- Direct instantiation of **Theorem 1 (`soundness`)** on `nodeProg`: executing `nodeProg.main`
from the empty heap does not get stuck. -/
theorem nodeProg_safe :
    (∃ h', EvalCmd nodeProg 0 nodeProg.main h') ∨ DivCmd nodeProg 0 nodeProg.main :=
  soundness nodeProg_correct

end Papers.arxiv_2306_02073

end
