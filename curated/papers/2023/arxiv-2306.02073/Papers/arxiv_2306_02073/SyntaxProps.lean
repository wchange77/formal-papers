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

public import Papers.arxiv_2306_02073.Syntax

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Count

/-!
# Structural Properties of Syntax, Downcast, `dtype`, and Substitution

This module proves the structural properties of the object model and substitution defined in
`Papers.«arxiv-2306.02073».Syntax`: lookup uniqueness in well-formed programs, uniqueness of
downcast on valid pointers, fuel stabilization and recursive defining equations of `dtype`,
pairwise disjointness of sibling dynamic-type sets, and algebraic substitution laws.

## Main definitions

- `SubDescendant`: reflexive-transitive subobject descendant relation.

## Main results

- `findClass_eq_some_iff`, `findPred_eq_some_iff`, `findMethod_eq_some_iff`: lookup equivalences.
- `downcast_unique`: uniqueness of downcast $o \downarrow C$ on valid pointers in an acyclic
  class hierarchy.
- `dtypeSet_eq_leaf`, `dtypeSet_eq_bases`, `dtype_eq_sum_bases`: recursive defining equations
  of `dtype(o, C)` for well-formed programs.
- `substNewPost_subst_result`: evaluation of `substNewPost` followed by `[o/result]`.
-/

public section

namespace Papers.arxiv_2306_02073

/-! ### Basic Lemmas on Lookup, ValidPtr, Downcast, and `dtype` -/

private theorem list_eq_of_nodup_map {α β : Type*} (f : α → β) :
    ∀ l : List α, (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  intro l hl
  induction l with
  | nil => intro _ ha; cases ha
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
      intro a ha b hb hname
      rcases List.mem_cons.mp ha with rfl | ha' <;>
        rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exfalso; exact hl.1 ⟨b, hb', hname.symm⟩
      · exfalso; exact hl.1 ⟨a, ha', hname⟩
      · exact ih hl.2 a ha' b hb' hname

private theorem list_find?_eq_some_iff_of_nodup {α β : Type*} [DecidableEq β]
    (f : α → β) {l : List α} (hl : (l.map f).Nodup) {k : β} {a : α} :
    l.find? (fun d => f d == k) = some a ↔ a ∈ l ∧ f a = k := by
  constructor
  · intro h
    exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  · rintro ⟨hmem, rfl⟩
    cases h : l.find? (fun d => f d == f a) with
    | none =>
        have := List.find?_eq_none.mp h a hmem
        simp at this
    | some d =>
        have hd_mem := List.mem_of_find?_eq_some h
        have hd_eq : f d = f a := by simpa using List.find?_some h
        rw [list_eq_of_nodup_map f l hl d hd_mem a hmem hd_eq]

/-- Class lookup succeeds iff the class belongs to `prog.classes` with matching name. -/
theorem findClass_eq_some_iff {prog : Program} (hwf : prog.WellFormed)
    {C : ClassName} {cls : ClassDecl} :
    prog.findClass C = some cls ↔ cls ∈ prog.classes ∧ cls.name = C := by
  rw [Program.findClass_eq]
  exact list_find?_eq_some_iff_of_nodup ClassDecl.name hwf.classes_nodup

/-- Membership in `prog.bases C` is equivalent to `DirectBase prog C B`. -/
theorem findClass_mem_bases_iff {prog : Program} (hwf : prog.WellFormed)
    {C B : ClassName} :
    B ∈ prog.bases C ↔ DirectBase prog C B := by
  rw [Program.bases_eq, directBase_iff]
  cases h : prog.findClass C with
  | none =>
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro cls hmem hname _
      have := (findClass_eq_some_iff hwf).mpr ⟨hmem, hname⟩
      rw [h] at this
      cases this
  | some cls =>
      obtain ⟨hmem, hname⟩ := (findClass_eq_some_iff hwf).mp h
      constructor
      · intro hB; exact ⟨cls, hmem, hname, hB⟩
      · rintro ⟨cls', hmem', hname', hB⟩
        have h1 := (findClass_eq_some_iff hwf).mpr ⟨hmem', hname'⟩
        rw [h] at h1
        injection h1 with hcls
        subst hcls
        exact hB

/-- Predicate lookup succeeds iff the predicate belongs to `cls.preds` with matching name. -/
theorem findPred_eq_some_iff {prog : Program} (hwf : prog.WellFormed)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes) {p : PredName} {pd : PredDecl} :
    cls.findPred p = some pd ↔ pd ∈ cls.preds ∧ pd.name = p := by
  rw [ClassDecl.findPred_eq]
  exact list_find?_eq_some_iff_of_nodup PredDecl.name (hwf.preds_nodup cls hcls)

/-- Method lookup succeeds iff the method belongs to `cls.methods` with matching name. -/
theorem findMethod_eq_some_iff {prog : Program} (hwf : prog.WellFormed)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes) {m : MethodName} {md : MethodDecl} :
    cls.findMethod m = some md ↔ md ∈ cls.methods ∧ md.name = m := by
  rw [ClassDecl.findMethod_eq]
  exact list_find?_eq_some_iff_of_nodup MethodDecl.name (hwf.methods_nodup cls hcls)

/-- Every valid pointer has a declared static type. -/
theorem validPtr_class_declared {prog : Program} (hwf : prog.WellFormed)
    {o : ObjPtr} (ho : ValidPtr prog o) :
    ∃ cls ∈ prog.classes, cls.name = o.staticType := by
  cases ho with
  | alloc hC => exact hC
  | sub _ hB =>
      rcases hB with ⟨cls, hcls, _, hmem⟩
      exact hwf.bases_declared cls hcls _ hmem

/-- Downcast always yields an object pointer of the target static type. -/
theorem downcast_staticType {o o' : ObjPtr} {C : ClassName} (h : Downcast o C o') :
    o'.staticType = C := by
  induction h with
  | refl hst => exact hst
  | sub _ ih => exact ih

/-- Downcast on a valid pointer preserves validity and implies `SubClass prog C o.staticType`. -/
theorem downcast_validPtr_subClass {prog : Program} {o o' : ObjPtr} {C : ClassName}
    (ho : ValidPtr prog o) (hd : Downcast o C o') :
    ValidPtr prog o' ∧ SubClass prog C o.staticType := by
  induction hd with
  | refl hst =>
      subst hst
      exact ⟨ho, Relation.ReflTransGen.refl⟩
  | sub hd ih =>
      cases ho with
      | sub ho' hB =>
          obtain ⟨hval, hsub⟩ := ih ho'
          exact ⟨hval, Relation.ReflTransGen.tail hsub hB⟩

/-- Strict downcast (`Downcast o C o'` where `o` is a strict subobject) implies transitive base. -/
theorem downcast_transGen_of_sub {prog : Program} {o o' : ObjPtr} {C B : ClassName}
    (ho : ValidPtr prog (.sub o B)) (hd : Downcast o C o') :
    Relation.TransGen (DirectBase prog) C B := by
  cases ho with
  | sub ho' hB =>
      obtain ⟨_, hsub⟩ := downcast_validPtr_subClass ho' hd
      exact Relation.TransGen.tail'_iff.mpr ⟨o.staticType, hsub, hB⟩

/-- Downcast `o ↓ C` is unique on valid pointers in an acyclic class hierarchy. -/
theorem downcast_unique {prog : Program} (hwf : prog.WellFormed)
    {o o₁ o₂ : ObjPtr} {C : ClassName}
    (ho : ValidPtr prog o) (h₁ : Downcast o C o₁) (h₂ : Downcast o C o₂) :
    o₁ = o₂ := by
  induction h₁ with
  | refl hst =>
      cases h₂ with
      | refl _ => rfl
      | sub h₂' =>
          exfalso
          subst hst
          exact hwf.bases_acyclic _ (downcast_transGen_of_sub ho h₂')
  | sub h₁' ih =>
      cases h₂ with
      | refl hst =>
          exfalso
          simp only [ObjPtr.staticType_sub] at hst
          subst hst
          exact hwf.bases_acyclic _ (downcast_transGen_of_sub ho h₁')
      | sub h₂' =>
          cases ho with
          | sub ho' _ => exact ih ho' h₂'

/-- On a valid pointer `o` with `o :_st C`, `o ↓ C = o'` forces `o' = o`. -/
theorem downcast_eq_self_of_staticType {prog : Program} (hwf : prog.WellFormed)
    {o o' : ObjPtr} {C : ClassName}
    (ho : ValidPtr prog o) (hst : o.staticType = C) (hd : Downcast o C o') :
    o' = o :=
  downcast_unique hwf ho hd (.refl hst)

/-- Inversion of downcast on a subobject pointer `o_B` when `B ≠ C`. -/
theorem downcast_sub_iff_of_ne {o o' : ObjPtr} {B C : ClassName} (hne : B ≠ C) :
    Downcast (.sub o B) C o' ↔ Downcast o C o' := by
  constructor
  · intro h
    cases h with
    | refl hst =>
        simp only [ObjPtr.staticType_sub] at hst
        exact absurd hst hne
    | sub h' => exact h'
  · exact .sub

/-- Equivalence of `ValidPtr` between `o` and `o_B` when `B ∈ bases(o.staticType)`. -/
theorem validPtr_sub_iff {prog : Program} {o : ObjPtr} {B : ClassName}
    (hB : DirectBase prog o.staticType B) :
    ValidPtr prog (.sub o B) ↔ ValidPtr prog o := by
  constructor
  · intro h; cases h with | sub ho _ => exact ho
  · intro ho; exact .sub ho hB

/-! ### Path Length Bound in Acyclic Class Hierarchies and `dtypeSet` Equations -/

/-- Reverse direct-base chain: each element is a direct base of the next. -/
private def IsRevChain (prog : Program) : List ClassName → Prop
  | [] => True
  | [_] => True
  | b :: c :: rest => DirectBase prog c b ∧ IsRevChain prog (c :: rest)

/-- A chain of reverse direct-base steps `l` has no duplicate elements in an acyclic hierarchy. -/
private theorem revChain_nodup_of_acyclic {prog : Program} (hwf : prog.WellFormed) :
    ∀ l : List ClassName, IsRevChain prog l → l.Nodup := by
  intro l hch
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      rw [List.nodup_cons]
      cases xs with
      | nil => exact ⟨by simp, List.nodup_nil⟩
      | cons y ys =>
          rcases hch with ⟨hyx, htail⟩
          refine ⟨?_, ih htail⟩
          intro hxmem
          have hreach : Relation.ReflTransGen (DirectBase prog) x y := by
            clear hyx ih
            induction ys generalizing y with
            | nil =>
                simp only [List.mem_singleton] at hxmem
                subst hxmem
                exact .refl
            | cons z zs ih2 =>
                rcases htail with ⟨hzy, htail2⟩
                rcases List.mem_cons.mp hxmem with rfl | hmem'
                · exact .refl
                · exact Relation.ReflTransGen.tail (ih2 z htail2 hmem') hzy
          exact hwf.bases_acyclic x (Relation.TransGen.tail'_iff.mpr ⟨y, hreach, hyx⟩)

private theorem revChain_length_le_classes {prog : Program} (hwf : prog.WellFormed)
    (l : List ClassName) (hch : IsRevChain prog l)
    (hmem : ∀ C ∈ l, ∃ cls ∈ prog.classes, cls.name = C) :
    l.length ≤ prog.classes.length := by
  have hnodup : l.Nodup := revChain_nodup_of_acyclic hwf l hch
  have hsub : l ⊆ prog.classes.map ClassDecl.name := by
    intro C hC
    obtain ⟨cls, hcls, rfl⟩ := hmem C hC
    exact List.mem_map.mpr ⟨cls, hcls, rfl⟩
  have hlen : l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
  have hcard : l.toFinset.card ≤ (prog.classes.map ClassDecl.name).toFinset.card :=
    Finset.card_le_card (by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact hsub hx)
  have hcard2 : (prog.classes.map ClassDecl.name).toFinset.card ≤ prog.classes.length := by
    calc (prog.classes.map ClassDecl.name).toFinset.card
        ≤ (prog.classes.map ClassDecl.name).length := List.toFinset_card_le _
      _ = prog.classes.length := List.length_map _
  omega

private theorem bases_nil_of_revChain_full {prog : Program} (hwf : prog.WellFormed)
    {l : List ClassName} {o : ObjPtr} (hch : IsRevChain prog l)
    (hdecl : ∀ D ∈ l, ∃ cls ∈ prog.classes, cls.name = D)
    (hhead : ∀ hd, l.head? = some hd → hd = o.staticType)
    (hfull : l.length ≥ prog.classes.length) :
    prog.bases o.staticType = [] := by
  by_contra hne
  obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil _ hne
  have hdb : DirectBase prog o.staticType B := (findClass_mem_bases_iff hwf).mp hB
  have hB_decl : ∃ cls ∈ prog.classes, cls.name = B := by
    rcases hdb with ⟨cls, hcls, _, hmem⟩
    exact hwf.bases_declared cls hcls B hmem
  have hch' : IsRevChain prog (B :: l) := by
    cases l with
    | nil => trivial
    | cons hd tl =>
        have heq : hd = o.staticType := hhead hd rfl
        subst heq
        exact ⟨hdb, hch⟩
  have hdecl' : ∀ D ∈ B :: l, ∃ cls ∈ prog.classes, cls.name = D := by
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact hB_decl
    · exact hdecl D hD'
  have hlen := revChain_length_le_classes hwf (B :: l) hch' hdecl'
  simp only [List.length_cons] at hlen
  omega

/-- Auxiliary stabilization lemma: `dtypeSetAux` stabilizes once fuel plus visited ancestor
chain length reaches `prog.classes.length`. -/
private theorem dtypeSetAux_eq_of_revChain {prog : Program} (hwf : prog.WellFormed) :
    ∀ (m n : ℕ) (l : List ClassName) (o : ObjPtr) (C : ClassName),
      IsRevChain prog l →
      (∀ D ∈ l, ∃ cls ∈ prog.classes, cls.name = D) →
      (∀ hd, l.head? = some hd → hd = o.staticType) →
      l.length + m ≥ prog.classes.length →
      l.length + n ≥ prog.classes.length →
      dtypeSetAux prog m o C = dtypeSetAux prog n o C := by
  intro m
  induction m with
  | zero =>
      intro n l o C hch hdecl hhead hm hn
      cases n with
      | zero => rfl
      | succ n' =>
          have hnobase := bases_nil_of_revChain_full hwf hch hdecl hhead (by omega)
          rw [dtypeSetAux_zero, dtypeSetAux_succ, hnobase]
  | succ m' ih =>
      intro n l o C hch hdecl hhead hm hn
      cases n with
      | zero =>
          have hnobase := bases_nil_of_revChain_full hwf hch hdecl hhead (by omega)
          rw [dtypeSetAux_succ, dtypeSetAux_zero, hnobase]
      | succ n' =>
          rw [dtypeSetAux_succ, dtypeSetAux_succ]
          cases hbs : prog.bases o.staticType with
          | nil => rfl
          | cons b bs =>
              have hstep : ∀ B ∈ b :: bs,
                  dtypeSetAux prog m' (.sub o B) C = dtypeSetAux prog n' (.sub o B) C := by
                intro B hB
                have hB_mem : B ∈ prog.bases o.staticType := by rw [hbs]; exact hB
                have hdb : DirectBase prog o.staticType B := (findClass_mem_bases_iff hwf).mp hB_mem
                have hB_decl : ∃ cls ∈ prog.classes, cls.name = B := by
                  rcases hdb with ⟨cls, hcls, _, hmem⟩
                  exact hwf.bases_declared cls hcls B hmem
                have ho_decl : ∃ cls ∈ prog.classes, cls.name = o.staticType := by
                  rcases hdb with ⟨cls, hcls, hname, _⟩
                  exact ⟨cls, hcls, hname⟩
                cases l with
                | nil =>
                    have hch2 : IsRevChain prog [B, o.staticType] := ⟨hdb, trivial⟩
                    have hdecl2 : ∀ D ∈ [B, o.staticType],
                        ∃ cls ∈ prog.classes, cls.name = D := by
                      intro D hD
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
                      rcases hD with rfl | rfl
                      · exact hB_decl
                      · exact ho_decl
                    exact ih n' [B, o.staticType] (.sub o B) C hch2 hdecl2
                      (by intro hd hhd; simp at hhd; exact hhd.symm)
                      (by simp at hm ⊢; omega) (by simp at hn ⊢; omega)
                | cons hd tl =>
                    have heq : hd = o.staticType := hhead hd rfl
                    subst heq
                    have hch' : IsRevChain prog (B :: o.staticType :: tl) := ⟨hdb, hch⟩
                    have hdecl' : ∀ D ∈ B :: o.staticType :: tl,
                        ∃ cls ∈ prog.classes, cls.name = D := by
                      intro D hD
                      rcases List.mem_cons.mp hD with rfl | hD'
                      · exact hB_decl
                      · exact hdecl D hD'
                    exact ih n' (B :: o.staticType :: tl) (.sub o B) C hch' hdecl'
                      (by intro hd' hhd'; simp at hhd'; exact hhd'.symm)
                      (by simp at hm ⊢; omega) (by simp at hn ⊢; omega)
              have hfold : ∀ (l' : List ClassName), (∀ B ∈ l',
                  dtypeSetAux prog m' (.sub o B) C = dtypeSetAux prog n' (.sub o B) C) →
                  l'.foldr (fun B acc => dtypeSetAux prog m' (.sub o B) C ∪ acc) ∅ =
                  l'.foldr (fun B acc => dtypeSetAux prog n' (.sub o B) C ∪ acc) ∅ := by
                intro l' hl'
                induction l' with
                | nil => rfl
                | cons x xs ihf =>
                    simp only [List.foldr_cons]
                    rw [hl' x (List.mem_cons_self),
                      ihf (fun B hB => hl' B (List.mem_cons_of_mem x hB))]
              exact hfold (b :: bs) hstep

/-- `dtypeSetAux` stabilizes for any fuel `n ≥ prog.classes.length` when `prog` is well-formed. -/
theorem dtypeSetAux_eq_dtypeSet {prog : Program} (hwf : prog.WellFormed)
    {n : ℕ} (hn : prog.classes.length ≤ n) (o : ObjPtr) (C : ClassName) :
    dtypeSetAux prog n o C = dtypeSet prog o C :=
  dtypeSetAux_eq_of_revChain hwf n prog.classes.length [] o C
    trivial (by simp) (by simp) (by simpa using hn) (by simp)

/-- For a leaf class (`bases(o.staticType) = []`), `dtypeSet prog o C = {dyn o C}`. -/
theorem dtypeSet_eq_leaf {prog : Program} (hwf : prog.WellFormed)
    {o : ObjPtr} (hleaf : prog.bases o.staticType = []) (C : ClassName) :
    dtypeSet prog o C = {Resource.dyn o C} := by
  have h1 := (dtypeSetAux_eq_dtypeSet hwf (Nat.le_succ _) o C).symm
  rw [h1, dtypeSetAux_succ, hleaf]

/-- For a non-leaf class (`bases(o.staticType) = b :: bs`), `dtypeSet prog o C` is the union of
`dtypeSet prog (o.sub B) C` over all direct bases `B ∈ b :: bs` (Section 2). -/
theorem dtypeSet_eq_bases {prog : Program} (hwf : prog.WellFormed)
    {o : ObjPtr} {b : ClassName} {bs : List ClassName}
    (hbases : prog.bases o.staticType = b :: bs) (C : ClassName) :
    dtypeSet prog o C =
      (b :: bs).foldr (fun B acc => dtypeSet prog (.sub o B) C ∪ acc) ∅ := by
  have h1 := (dtypeSetAux_eq_dtypeSet hwf (Nat.le_succ _) o C).symm
  rw [h1, dtypeSetAux_succ, hbases]
  simp only [dtypeSet_eq_aux]

/-- Membership in `foldr (∪) ∅`. -/
theorem mem_foldr_union {α β : Type*} [DecidableEq β] (f : α → Finset β) :
    ∀ (l : List α) (x : β),
      x ∈ l.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ l, x ∈ f a := by
  intro l x
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- Subobject descendant relation `SubDescendant o p` (`p` is obtained from `o` by 0 or more
`.sub` projections). -/
public inductive SubDescendant : ObjPtr → ObjPtr → Prop where
  /-- Reflexive case: every pointer is a descendant of itself. -/
  | refl (o : ObjPtr) : SubDescendant o o
  /-- Subobject step: `p.sub B` is a descendant of `o` whenever `p` is. -/
  | sub {o p : ObjPtr} {B : ClassName} (h : SubDescendant o p) : SubDescendant o (.sub p B)

/-- Two distinct sibling subobjects `o.sub B₁` and `o.sub B₂` (`B₁ ≠ B₂`) share no common
descendant. -/
theorem subDescendant_disjoint_of_ne {o p : ObjPtr} {B₁ B₂ : ClassName} (hne : B₁ ≠ B₂)
    (h₁ : SubDescendant (.sub o B₁) p) (h₂ : SubDescendant (.sub o B₂) p) : False := by
  have hdepth : ∀ {a b : ObjPtr}, SubDescendant a b → a.depth ≤ b.depth := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | sub _ ih => simp only [ObjPtr.depth_sub]; omega
  induction h₁ with
  | refl =>
      cases h₂ with
      | refl => exact hne rfl
      | sub h₂' =>
          have hd := hdepth h₂'
          simp only [ObjPtr.depth_sub] at hd
          omega
  | @sub p' B h₁' ih =>
      cases h₂ with
      | refl =>
          have hd := hdepth h₁'
          simp only [ObjPtr.depth_sub] at hd
          omega
      | sub h₂' => exact ih h₂'

/-- Every resource in `dtypeSetAux prog n o C` has the form `Resource.dyn p C` where
`SubDescendant o p`. -/
theorem mem_dtypeSetAux_imp {prog : Program} :
    ∀ (n : ℕ) (o : ObjPtr) (C : ClassName) (r : Resource),
      r ∈ dtypeSetAux prog n o C →
      ∃ p, r = Resource.dyn p C ∧ SubDescendant o p := by
  intro n
  induction n with
  | zero =>
      intro o C r hr
      simp only [dtypeSetAux_zero, Finset.mem_singleton] at hr
      exact ⟨o, hr, .refl o⟩
  | succ n' ih =>
      intro o C r hr
      rw [dtypeSetAux_succ] at hr
      cases hbs : prog.bases o.staticType with
      | nil =>
          rw [hbs] at hr
          simp only [Finset.mem_singleton] at hr
          exact ⟨o, hr, .refl o⟩
      | cons b bs =>
          rw [hbs] at hr
          obtain ⟨B, _, hmem⟩ := (mem_foldr_union _ (b :: bs) r).mp hr
          obtain ⟨p, rfl, hdesc⟩ := ih (.sub o B) C r hmem
          have htrans : ∀ {a b c : ObjPtr},
              SubDescendant a b → SubDescendant b c → SubDescendant a c := by
            intro a b c hab hbc
            induction hbc with
            | refl => exact hab
            | sub _ ih' => exact .sub ih'
          exact ⟨p, rfl, htrans (.sub (.refl o)) hdesc⟩

/-- Pairwise disjointness of `dtypeSet prog (o.sub B₁) C` and `dtypeSet prog (o.sub B₂) C`
whenever `B₁ ≠ B₂`. -/
theorem dtypeSet_disjoint_of_ne (prog : Program) (o : ObjPtr) {B₁ B₂ : ClassName}
    (hne : B₁ ≠ B₂) (C : ClassName) :
    Disjoint (dtypeSet prog (.sub o B₁) C) (dtypeSet prog (.sub o B₂) C) := by
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  obtain ⟨p₁, rfl, h₁⟩ := mem_dtypeSetAux_imp _ _ _ _ hr₁
  obtain ⟨p₂, heq, h₂⟩ := mem_dtypeSetAux_imp _ _ _ _ hr₂
  injection heq with hp _
  subst hp
  exact subDescendant_disjoint_of_ne hne h₁ h₂

/-- Converting a `foldr` of pairwise-disjoint `Finset`s to a `Multiset` sum. -/
theorem foldr_union_val_eq_sum {α : Type*} [DecidableEq α]
    (f : ClassName → Finset α) (l : List ClassName) (hl : l.Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Disjoint (f a) (f b)) :
    (l.foldr (fun B acc => f B ∪ acc) ∅).val = (l.map (fun B => (f B).val)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hdisj_x : Disjoint (f x) (xs.foldr (fun B acc => f B ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro r hrx hrxs
        obtain ⟨y, hy, hry⟩ := (mem_foldr_union f xs r).mp hrxs
        have hne : x ≠ y := fun h => hl.1 (h ▸ hy)
        exact Finset.disjoint_left.mp
          (hdisj x (List.mem_cons_self) y (List.mem_cons_of_mem x hy) hne) hrx hry
      rw [← Finset.disjUnion_eq_union _ _ hdisj_x]
      change (f x).val + (xs.foldr (fun B acc => f B ∪ acc) ∅).val = _
      congr 1
      exact ih hl.2 (fun a ha b hb =>
        hdisj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))

/-- For a non-leaf class in a well-formed program, `dtype prog o C` decomposes as a multiset sum
over its direct bases `B ∈ bases(o.staticType)`. -/
theorem dtype_eq_sum_bases {prog : Program} (hwf : prog.WellFormed)
    {o : ObjPtr} {b : ClassName} {bs : List ClassName}
    (hbases : prog.bases o.staticType = b :: bs) (C : ClassName) :
    dtype prog o C = ((b :: bs).map (fun B => dtype prog (.sub o B) C)).sum := by
  have hnodup : (b :: bs).Nodup := by
    have hdb : DirectBase prog o.staticType b :=
      (findClass_mem_bases_iff hwf).mp (by rw [hbases]; exact List.mem_cons_self)
    rcases hdb with ⟨cls, hcls, hname, _⟩
    have hfc := (findClass_eq_some_iff hwf).mpr ⟨hcls, hname⟩
    have heq : prog.bases o.staticType = cls.bases := by rw [Program.bases_eq, hfc]
    rw [← hbases, heq]
    exact hwf.bases_nodup cls hcls
  simp only [dtype_eq_val]
  rw [dtypeSet_eq_bases hwf hbases C]
  exact foldr_union_val_eq_sum (fun B => dtypeSet prog (.sub o B) C) (b :: bs) hnodup
    (fun B₁ _ B₂ _ hne => dtypeSet_disjoint_of_ne prog o hne C)

/-- `dtype prog o C ≤ h` iff every resource in `dtypeSet prog o C` belongs to `h`. -/
theorem dtype_le_iff {prog : Program} {o : ObjPtr} {C : ClassName} {h : Heap} :
    dtype prog o C ≤ h ↔ ∀ r ∈ dtypeSet prog o C, r ∈ h := by
  simp only [dtype_eq_val, Multiset.le_iff_count]
  constructor
  · intro hle r hr
    have h1 : 0 < (dtypeSet prog o C).val.count r :=
      Multiset.count_pos.mpr hr
    exact Multiset.count_pos.mp (lt_of_lt_of_le h1 (hle r))
  · intro hmem r
    by_cases hr : r ∈ dtypeSet prog o C
    · have hc : (dtypeSet prog o C).val.count r = 1 :=
        Multiset.count_eq_one_of_mem (dtypeSet prog o C).nodup hr
      rw [hc]
      exact Nat.succ_le_of_lt (Multiset.count_pos.mpr (hmem r hr))
    · have hc : (dtypeSet prog o C).val.count r = 0 :=
        Multiset.count_eq_zero.mpr hr
      rw [hc]
      exact Nat.zero_le _

/-! ### Substitution Algebraic Lemmas -/

/-- Extensional congruence for `AExpr.substEnv`. -/
theorem aexpr_substEnv_congr {σ₁ σ₂ : VarName → Option AVal} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ e : AExpr, e.substEnv σ₁ = e.substEnv σ₂
  | .var x => by simp [h x]
  | .lit _ => rfl
  | .sub e C => by simp [aexpr_substEnv_congr h e]

/-- Extensional congruence for `Asn.substEnv`. -/
theorem asn_substEnv_congr {σ₁ σ₂ : VarName → Option AVal} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ P : Asn, P.substEnv σ₁ = P.substEnv σ₂
  | .true => rfl
  | .false => rfl
  | .eq e₁ e₂ => by simp [aexpr_substEnv_congr h]
  | .and P Q => by simp [asn_substEnv_congr h P, asn_substEnv_congr h Q]
  | .or P Q => by simp [asn_substEnv_congr h P, asn_substEnv_congr h Q]
  | .sep P Q => by simp [asn_substEnv_congr h P, asn_substEnv_congr h Q]
  | .exists_ x P => by
      simp only [Asn.substEnv_exists]
      congr 1
      exact asn_substEnv_congr (fun y => by simp [envRemove_apply, h y]) P
  | .field e₁ f e₂ => by simp [aexpr_substEnv_congr h]
  | .pred e p idx args => by
      simp only [Asn.substEnv_pred, aexpr_substEnv_congr h]
      congr 1
      induction args with
      | nil => rfl
      | cons a as ih => simp [aexpr_substEnv_congr h a, ih]
  | .cted e idx => by simp [aexpr_substEnv_congr h]
  | .dyn e idx => by simp [aexpr_substEnv_congr h]

/-- Sequential composition law for `AExpr.substEnv`. -/
theorem aexpr_substEnv_comp (σ₁ σ₂ : VarName → Option AVal) :
    ∀ e : AExpr,
      (e.substEnv σ₁).substEnv σ₂ =
        e.substEnv (fun y => (σ₁ y).orElse (fun _ => σ₂ y))
  | .var x => by
      simp only [AExpr.substEnv_var]
      cases σ₁ x <;> simp
  | .lit _ => rfl
  | .sub e C => by simp [aexpr_substEnv_comp σ₁ σ₂ e]

/-- Sequential composition law for `Asn.substEnv`. -/
theorem asn_substEnv_comp (σ₁ σ₂ : VarName → Option AVal) :
    ∀ P : Asn,
      (P.substEnv σ₁).substEnv σ₂ =
        P.substEnv (fun y => (σ₁ y).orElse (fun _ => σ₂ y))
  | .true => rfl
  | .false => rfl
  | .eq e₁ e₂ => by simp [aexpr_substEnv_comp]
  | .and P Q => by simp [asn_substEnv_comp σ₁ σ₂ P, asn_substEnv_comp σ₁ σ₂ Q]
  | .or P Q => by simp [asn_substEnv_comp σ₁ σ₂ P, asn_substEnv_comp σ₁ σ₂ Q]
  | .sep P Q => by simp [asn_substEnv_comp σ₁ σ₂ P, asn_substEnv_comp σ₁ σ₂ Q]
  | .exists_ x P => by
      simp only [Asn.substEnv_exists]
      rw [asn_substEnv_comp]
      congr 1
      apply asn_substEnv_congr
      intro y
      by_cases hy : y = x <;> simp [hy]
  | .field e₁ f e₂ => by simp [aexpr_substEnv_comp]
  | .pred e p idx args => by
      simp only [Asn.substEnv_pred, aexpr_substEnv_comp, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      exact aexpr_substEnv_comp σ₁ σ₂ a
  | .cted e idx => by simp [aexpr_substEnv_comp]
  | .dyn e idx => by simp [aexpr_substEnv_comp]

/-- Evaluation of `substNewPost` followed by substituting `o` for `result` recovers
`substThisArgs o xs vs` whenever `varResult` does not occur in `P`. -/
theorem substNewPost_subst_result {xs : List VarName} {vs : List Val} {o : ObjPtr} {P : Asn}
    (hres : P.noVar varResult) :
    (P.substNewPost xs vs).subst varResult (.val (.obj o)) = P.substThisArgs o xs vs := by
  have hA : ∀ (τ : VarName → Option AVal) (subThis : Bool) (e : AExpr),
      e.noVar varResult →
      (substNewPostAExpr τ subThis e).subst varResult (.val (.obj o)) =
        e.substEnv (fun y => if subThis ∧ y = varThis then some (.val (.obj o)) else τ y) := by
    intro τ subThis e he
    induction e with
    | var y =>
        simp only [substNewPostAExpr_var, AExpr.subst_eq_substEnv]
        by_cases hst : subThis = true ∧ y = varThis
        · simp [hst]
        · simp only [hst, ↓reduceIte]
          cases hτ : τ y with
          | none =>
              have hne : y ≠ varResult := (AExpr.noVar_var _ _).mp he
              simp [hst, hne, hτ]
          | some ν => simp [hst, hτ]
    | lit ν => rfl
    | sub e C ih =>
        simp only [substNewPostAExpr_sub, AExpr.subst_sub, AExpr.substEnv_sub]
        congr 1
        exact ih ((AExpr.noVar_sub _ _ _).mp he)
  have hP : ∀ (τ : VarName → Option AVal) (subThis : Bool) (Q : Asn),
      Q.noVar varResult →
      (substNewPostAsn τ subThis Q).subst varResult (.val (.obj o)) =
        Q.substEnv (fun y => if subThis ∧ y = varThis then some (.val (.obj o)) else τ y) := by
    intro τ subThis Q
    induction Q generalizing τ subThis with
    | true => intro _; rfl
    | false => intro _; rfl
    | eq e₁ e₂ =>
        intro hq
        obtain ⟨h₁, h₂⟩ := (Asn.noVar_eq _ _ _).mp hq
        simp only [substNewPostAsn_eq, Asn.subst_eq, Asn.substEnv_eq]
        exact congrArg₂ Asn.eq (hA τ subThis e₁ h₁) (hA τ subThis e₂ h₂)
    | and Q₁ Q₂ ih₁ ih₂ =>
        intro hq
        obtain ⟨h₁, h₂⟩ := (Asn.noVar_and _ _ _).mp hq
        simp only [substNewPostAsn_and, Asn.subst_and, Asn.substEnv_and]
        exact congrArg₂ Asn.and (ih₁ τ subThis h₁) (ih₂ τ subThis h₂)
    | or Q₁ Q₂ ih₁ ih₂ =>
        intro hq
        obtain ⟨h₁, h₂⟩ := (Asn.noVar_or _ _ _).mp hq
        simp only [substNewPostAsn_or, Asn.subst_or, Asn.substEnv_or]
        exact congrArg₂ Asn.or (ih₁ τ subThis h₁) (ih₂ τ subThis h₂)
    | sep Q₁ Q₂ ih₁ ih₂ =>
        intro hq
        obtain ⟨h₁, h₂⟩ := (Asn.noVar_sep _ _ _).mp hq
        simp only [substNewPostAsn_sep, Asn.subst_sep, Asn.substEnv_sep]
        exact congrArg₂ Asn.sep (ih₁ τ subThis h₁) (ih₂ τ subThis h₂)
    | exists_ x Q ih =>
        intro hq
        obtain ⟨hx, hQ'⟩ := (Asn.noVar_exists _ _ _).mp hq
        simp only [substNewPostAsn_exists, Asn.subst_eq_substEnv, Asn.substEnv_exists]
        congr 1
        have hrem : ∀ y,
            envRemove (fun z => if z = varResult then some (AVal.val (.obj o)) else none) x y =
              (if y = varResult then some (AVal.val (.obj o)) else none) := by
          intro y
          by_cases hy : y = x
          · subst hy; simp [hx]
          · simp [hy]
        rw [asn_substEnv_congr hrem]
        change (substNewPostAsn (envRemove τ x) (subThis && (x != varThis)) Q).subst
          varResult (.val (.obj o)) = _
        rw [ih (envRemove τ x) (subThis && (x != varThis)) hQ']
        apply asn_substEnv_congr
        intro y
        by_cases hyx : y = x
        · subst hyx
          by_cases hyt : y = varThis <;> simp [hyt]
        · by_cases hxt : x = varThis
          · subst hxt; simp [hyx]
          · by_cases hyt : y = varThis
            · subst hyt; simp [hyx, hxt]
            · simp [hyx, hyt]
    | field e₁ f e₂ =>
        intro hq
        obtain ⟨h₁, h₂⟩ := (Asn.noVar_field _ _ _ _).mp hq
        simp only [substNewPostAsn_field, Asn.subst_field, Asn.substEnv_field]
        exact congrArg₂ (fun a b => Asn.field a f b) (hA τ subThis e₁ h₁) (hA τ subThis e₂ h₂)
    | pred e p idx args =>
        intro hq
        obtain ⟨h₁, h₂, h₃⟩ := (Asn.noVar_pred _ _ _ _ _).mp hq
        simp only [substNewPostAsn_pred, Asn.subst_pred, Asn.substEnv_pred, List.map_map]
        rw [hA τ subThis e h₁, hA τ subThis idx h₂]
        congr 1
        apply List.map_congr_left
        intro a ha
        exact hA τ subThis a (h₃ a ha)
    | cted e idx =>
        intro hq
        obtain ⟨h₁, h₂⟩ := (Asn.noVar_cted _ _ _).mp hq
        simp only [substNewPostAsn_cted, Asn.subst_cted, Asn.substEnv_cted]
        exact congrArg₂ Asn.cted (hA τ subThis e h₁) (hA τ subThis idx h₂)
    | dyn e idx =>
        intro hq
        obtain ⟨h₁, h₂⟩ := (Asn.noVar_dyn _ _ _).mp hq
        simp only [substNewPostAsn_dyn, Asn.subst_dyn, Asn.substEnv_dyn]
        exact congrArg₂ Asn.dyn (hA τ subThis e h₁) (hA τ subThis idx h₂)
  rw [Asn.substNewPost_eq, Asn.substThisArgs_eq_substEnv]
  rw [hP (envOfList (xs.zip (vs.map AVal.val))) Bool.true P hres]
  exact asn_substEnv_congr (fun y => by simp) P

/-- Mapping values through `envOfList` commutes with `Option.map`. -/
theorem envOfList_map {α β : Type*} (f : α → β) (l : List (VarName × α)) (y : VarName) :
    (envOfList l y).map f = envOfList (l.map fun p => (p.1, f p.2)) y := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨x, a⟩
      simp only [List.map_cons, envOfList_cons]
      by_cases hy : y = x <;> simp [hy, ih]

end Papers.arxiv_2306_02073

end
