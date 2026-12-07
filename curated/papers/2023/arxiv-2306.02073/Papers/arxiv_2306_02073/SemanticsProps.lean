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

public import Papers.arxiv_2306_02073.Semantics

import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count

/-!
# Equivariance and `alloc`-Stripping Properties of Operational Semantics

This module proves two key structural properties of both big-step termination (`Eval*`) and
coinductive divergence (`DivGuarded`, `DivSet`) for `arXiv:2306.02073`:
1. Allocation-identifier equivariance under any bijection `π : ℕ ≃ ℕ` fixing `prog.classIds`.
2. Invariance under stripping unused `Resource.alloc` tokens (`IsAllocHeap a`) from the heap.

## Main definitions

- `DivEquiv`: equivariance predicate on `Set DivGoal`.
- `DivGoal.addHeap`, `DivStripAlloc`: closure of `Set DivGoal` under stripping `IsAllocHeap`s.

## Main results

- `evalExpr_renameId`, `evalCmd_renameId`, `evalCtor_renameId`, `evalDtor_renameId`:
  equivariance of big-step termination.
- `evalExpr_stripAlloc`, `evalCmd_stripAlloc`, `evalCtor_stripAlloc`, `evalDtor_stripAlloc`:
  preservation of big-step termination when removing unused `alloc` tokens.
- `divGuarded_renameId`, `divSet_equiv`: equivariance of `DivGuarded` and `DivSet`.
- `divGuarded_stripAlloc`, `divSet_stripAlloc`: `alloc`-stripping invariance of `DivGuarded`
  and `DivSet`.
-/

public section

namespace Papers.arxiv_2306_02073

private theorem substThisArgs_cmd_renameId (π : ℕ ≃ ℕ)
    {c : Cmd} (hc : c.renameId π = c) (o : ObjPtr) (xs : List VarName) (vs : List Val) :
    (c.substThisArgs o xs vs).renameId π =
      c.substThisArgs (o.renameId π) xs (vs.map (Val.renameId π)) := by
  simp only [Cmd.substThisArgs_eq_substEnv]
  rw [cmd_renameId_substEnv, hc]
  apply cmd_substEnv_congr
  intro y
  rw [envOfList_map]
  have hzip : (xs.zip vs).map (fun p => (p.1, p.2.renameId π)) =
      xs.zip (vs.map (Val.renameId π)) := by
    clear hc c o y
    induction xs generalizing vs with
    | nil => simp
    | cons x xs ih =>
        cases vs with
        | nil => simp
        | cons v vs => simp [ih]
  simp only [List.map_cons, Val.renameId_obj]
  congr 1
  exact congrArg (List.cons _) hzip

private theorem substThisArgs_expr_renameId (π : ℕ ≃ ℕ) {e : Expr} (he : e.renameId π = e)
    (o : ObjPtr) (xs : List VarName) (vs : List Val) :
    (e.substThisArgs o xs vs).renameId π =
      e.substThisArgs (o.renameId π) xs (vs.map (Val.renameId π)) := by
  simp only [Expr.substThisArgs_eq_substEnv]
  rw [expr_renameId_substEnv, he]
  apply expr_substEnv_congr
  intro y
  rw [envOfList_map]
  have hzip : (xs.zip vs).map (fun p => (p.1, p.2.renameId π)) =
      xs.zip (vs.map (Val.renameId π)) := by
    clear he e o y
    induction xs generalizing vs with
    | nil => simp
    | cons x xs ih =>
        cases vs with
        | nil => simp
        | cons v vs => simp [ih]
  simp only [List.map_cons, Val.renameId_obj]
  congr 1
  exact congrArg (List.cons _) hzip

private theorem subst_cmd_renameId (π : ℕ ≃ ℕ) (x : VarName) (v : Val) (c : Cmd) :
    (c.subst x v).renameId π = (c.renameId π).subst x (v.renameId π) := by
  simp only [Cmd.subst_eq_substEnv]
  rw [cmd_renameId_substEnv]
  apply cmd_substEnv_congr
  intro y
  by_cases hy : y = x <;> simp [hy]

/- Simultaneous equivariance of the 7 mutually inductive big-step termination judgments. -/
mutual

/-- Equivariance of big-step expression evaluation `EvalExpr`. -/
theorem evalExpr_renameId {prog : Program} {π : ℕ ≃ ℕ} (hfix : FixesProg prog π) :
    ∀ {h h' : Heap} {e : Expr} {v : Val}, EvalExpr prog h e h' v →
      EvalExpr prog (h.renameId π) (e.renameId π) (h'.renameId π) (v.renameId π)
  | _, _, _, _, .val => by
      simp only [Expr.renameId_val]
      exact .val
  | _, _, _, _, .lookup he' => by
      have ih := evalExpr_renameId hfix he'
      simp only [Heap.renameId_add, Heap.renameId_singleton, Resource.renameId_field,
        Val.renameId_obj] at ih
      simp only [Expr.renameId_field, Heap.renameId_add, Heap.renameId_singleton,
        Resource.renameId_field]
      exact .lookup ih
  | _, _, _, _, .upcast he' hst hbase => by
      have ih := evalExpr_renameId hfix he'
      simp only [Val.renameId_obj] at ih
      simp only [Expr.renameId_upcast, Val.renameId_obj, ObjPtr.renameId_sub]
      exact .upcast ih (by simpa using hst) hbase
  | _, _, _, _, @EvalExpr.new _ _ _ _ _ id hfresh hctor => by
      have hfr : Resource.alloc (π id) ∉ _ := fun hmem =>
        hfresh ((Heap.mem_renameId_iff π).mp hmem)
      have ih := evalCtor_renameId hfix hctor
      simp only [Heap.renameId_add, Heap.renameId_singleton, Resource.renameId_alloc,
        ObjPtr.renameId_alloc] at ih
      simp only [Expr.renameId_new, Heap.renameId_add, Heap.renameId_singleton,
        Resource.renameId_cted, ObjPtr.renameId_alloc, Val.renameId_obj]
      exact .new hfr ih

/-- Equivariance of big-step expression-list evaluation `EvalExprs`. -/
theorem evalExprs_renameId {prog : Program} {π : ℕ ≃ ℕ} (hfix : FixesProg prog π) :
    ∀ {h h' : Heap} {es : List Expr} {vs : List Val}, EvalExprs prog h es h' vs →
      EvalExprs prog (h.renameId π) (es.map (Expr.renameId π))
        (h'.renameId π) (vs.map (Val.renameId π))
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons he hes' =>
      .cons (evalExpr_renameId hfix he) (evalExprs_renameId hfix hes')

/-- Equivariance of big-step command execution `EvalCmd`. -/
theorem evalCmd_renameId {prog : Program} {π : ℕ ≃ ℕ} (hfix : FixesProg prog π) :
    ∀ {h h' : Heap} {c : Cmd}, EvalCmd prog h c h' →
      EvalCmd prog (h.renameId π) (c.renameId π) (h'.renameId π)
  | _, _, _, .skip => .skip
  | _, _, _, .seq h1 h2 => .seq (evalCmd_renameId hfix h1) (evalCmd_renameId hfix h2)
  | _, _, _, .letIn he hc' => by
      have ihc := evalCmd_renameId hfix hc'
      rw [subst_cmd_renameId] at ihc
      exact .letIn (evalExpr_renameId hfix he) ihc
  | _, _, _, .update he1 he2 => by
      have ih1 := evalExpr_renameId hfix he1
      have ih2 := evalExpr_renameId hfix he2
      simp only [Val.renameId_obj] at ih1
      simp only [Heap.renameId_add, Heap.renameId_singleton, Resource.renameId_field] at ih2 ⊢
      exact .update ih1 ih2
  | _, _, _, .deleteNull he => .deleteNull (evalExpr_renameId hfix he)
  | _, _, _, .deleteObj hdc he hdtor => by
      have ihe := evalExpr_renameId hfix he
      simp only [Heap.renameId_add, Heap.renameId_singleton, Resource.renameId_cted,
        Val.renameId_obj] at ihe
      exact .deleteObj ((downcast_renameId_iff π).mpr hdc) ihe (evalDtor_renameId hfix hdtor)
  | _, _, _, .staticDispatch hcls hname hmd hmname he hst hargs hlen hbody => by
      have ihb := evalCmd_renameId hfix hbody
      rw [substThisArgs_cmd_renameId π (fixesProg_method_body hfix hcls hmd)] at ihb
      exact .staticDispatch hcls hname hmd hmname
        (evalExpr_renameId hfix he) (by simpa using hst)
        (evalExprs_renameId hfix hargs) (by simpa using hlen) ihb
  | _, _, _, .dynamicDispatch hcls hmd hmname he hargs hlen hdyn hdc hbody => by
      have ihb := evalCmd_renameId hfix hbody
      rw [substThisArgs_cmd_renameId π (fixesProg_method_body hfix hcls hmd)] at ihb
      have hdyn' := (Heap.renameId_le_iff π).mpr hdyn
      rw [← dtype_renameId] at hdyn'
      exact .dynamicDispatch hcls hmd hmname
        (evalExpr_renameId hfix he) (evalExprs_renameId hfix hargs) (by simpa using hlen)
        hdyn' ((downcast_renameId_iff π).mpr hdc) ihb

/-- Equivariance of big-step constructor execution `EvalCtor`. -/
theorem evalCtor_renameId {prog : Program} {π : ℕ ≃ ℕ} (hfix : FixesProg prog π) :
    ∀ {h h' : Heap} {o : ObjPtr} {C : ClassName} {args : List Expr},
      EvalCtor prog h o C args h' →
      EvalCtor prog (h.renameId π) (o.renameId π) C (args.map (Expr.renameId π)) (h'.renameId π)
  | _, _, _, _, _, .construct hcls hname hargs hlen hbases hbody => by
      have ihb := evalCmd_renameId hfix hbody
      rw [substThisArgs_cmd_renameId π (fixesProg_ctor_body hfix hcls)] at ihb
      simp only [Heap.renameId_add, fieldNullRes_renameId, ← dtype_renameId] at ihb
      exact .construct hcls hname (evalExprs_renameId hfix hargs) (by simpa using hlen)
        (evalCtorBases_renameId hfix hbases
          (fun bi hbi e he => fixesProg_ctor_baseInit hfix hcls hbi he)) ihb

/-- Equivariance of base-constructor list execution `EvalCtorBases`. -/
theorem evalCtorBases_renameId {prog : Program} {π : ℕ ≃ ℕ} (hfix : FixesProg prog π) :
    ∀ {o : ObjPtr} {xs : List VarName} {vs : List Val} {h h' : Heap}
      {inits : List (ClassName × List Expr)},
      EvalCtorBases prog o xs vs h inits h' →
      (∀ bi ∈ inits, ∀ e ∈ bi.2, e.renameId π = e) →
      EvalCtorBases prog (o.renameId π) xs (vs.map (Val.renameId π))
        (h.renameId π) inits (h'.renameId π)
  | _, _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, _, @EvalCtorBases.cons _ o xs vs _ _ _ B es _ hhead htail, hinits => by
      have ihh := evalCtor_renameId hfix hhead
      simp only [Heap.renameId_add, ← dtype_renameId, ObjPtr.renameId_sub, List.map_map] at ihh
      have hes_eq : es.map (Expr.renameId π ∘ Expr.substThisArgs o xs vs) =
          es.map (Expr.substThisArgs (o.renameId π) xs (vs.map (Val.renameId π))) := by
        apply List.map_congr_left
        intro e he
        exact substThisArgs_expr_renameId π (hinits (B, es) List.mem_cons_self e he) o xs vs
      rw [hes_eq] at ihh
      exact .cons ihh
        (evalCtorBases_renameId hfix htail (fun bi hbi => hinits bi (List.mem_cons_of_mem _ hbi)))

/-- Equivariance of big-step destructor execution `EvalDtor`. -/
theorem evalDtor_renameId {prog : Program} {π : ℕ ≃ ℕ} (hfix : FixesProg prog π) :
    ∀ {h h' : Heap} {o : ObjPtr} {C : ClassName}, EvalDtor prog h o C h' →
      EvalDtor prog (h.renameId π) (o.renameId π) C (h'.renameId π)
  | _, _, _, _, .destruct hcls hname hflen hbody hbases => by
      have ihb := evalCmd_renameId hfix hbody
      simp only [Cmd.substThis_eq_subst] at ihb ⊢
      rw [subst_cmd_renameId, fixesProg_dtor_body hfix hcls] at ihb
      simp only [Heap.renameId_add, ← dtype_renameId, fieldRes_renameId] at ihb
      exact .destruct hcls hname (by simpa using hflen) ihb (evalDtorBases_renameId hfix hbases)

/-- Equivariance of base-destructor list execution `EvalDtorBases`. -/
theorem evalDtorBases_renameId {prog : Program} {π : ℕ ≃ ℕ} (hfix : FixesProg prog π) :
    ∀ {o : ObjPtr} {h h' : Heap} {bs : List ClassName}, EvalDtorBases prog o h bs h' →
      EvalDtorBases prog (o.renameId π) (h.renameId π) bs (h'.renameId π)
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons hhead htail => by
      have ihh := evalDtor_renameId hfix hhead
      simp only [Heap.renameId_add, ← dtype_renameId, ObjPtr.renameId_sub] at ihh
      exact .cons ihh (evalDtorBases_renameId hfix htail)

end

/-! ### Removing Unused `alloc` Tokens (`stripAlloc`) -/

private theorem multiset_add_right_comm (x y z : Heap) : x + y + z = x + z + y := by
  rw [Multiset.add_assoc, Multiset.add_comm y z, ← Multiset.add_assoc]

private theorem heap_add_right_cancel {x y z : Heap} (h : x + z = y + z) : x = y := by
  ext r
  have := congrArg (Multiset.count r) h
  simp only [Multiset.count_add] at this
  exact Nat.add_right_cancel this

private theorem multiset_add_eq_add_singleton_of_not_mem {r : Resource} {h₁ h₂ a : Heap}
    (hnot : r ∉ a) (heq : h₁ + a = h₂ + {r}) :
    ∃ h₃, h₁ = h₃ + {r} ∧ h₂ = h₃ + a := by
  have hr : r ∈ h₁ := by
    have hmem : r ∈ h₁ + a := by rw [heq]; simp
    rcases Multiset.mem_add.mp hmem with h | h
    · exact h
    · exact absurd h hnot
  obtain ⟨h₃, rfl⟩ := Multiset.exists_cons_of_mem hr
  refine ⟨h₃, by rw [Multiset.add_comm, Multiset.singleton_add], ?_⟩
  have h1 : (h₃ + a) + {r} = h₂ + {r} := by
    rw [← Multiset.singleton_add] at heq
    rw [multiset_add_right_comm, Multiset.add_comm h₃ {r}]
    exact heq
  exact (heap_add_right_cancel h1).symm

private theorem multiset_le_of_add_alloc {s h a : Heap}
    (hnoalloc : ∀ r ∈ s, ∀ id, r ≠ Resource.alloc id)
    (ha : IsAllocHeap a) (hle : s ≤ h + a) : s ≤ h := by
  rw [Multiset.le_iff_count] at hle ⊢
  intro r
  by_cases hrs : r ∈ s
  · have hna : r ∉ a := by
      intro hra
      obtain ⟨id, rfl⟩ := ha r hra
      exact hnoalloc _ hrs id rfl
    have hca : a.count r = 0 := Multiset.count_eq_zero.mpr hna
    have := hle r
    simp only [Multiset.count_add, hca, Nat.add_zero] at this
    exact this
  · rw [Multiset.count_eq_zero.mpr hrs]
    exact Nat.zero_le _

private theorem multiset_add_eq_add_noalloc {s h₁ h₂ a : Heap}
    (hnoalloc : ∀ r ∈ s, ∀ id, r ≠ Resource.alloc id)
    (ha : IsAllocHeap a) (heq : h₁ + a = h₂ + s) :
    ∃ h₃, h₁ = h₃ + s ∧ h₂ = h₃ + a := by
  have hle : s ≤ h₁ + a := by rw [heq]; exact Multiset.le_add_left s h₂
  have hle₁ : s ≤ h₁ := multiset_le_of_add_alloc hnoalloc ha hle
  obtain ⟨h₃, rfl⟩ := Multiset.le_iff_exists_add.mp hle₁
  refine ⟨h₃, Multiset.add_comm s h₃, ?_⟩
  have h1 : (h₃ + a) + s = h₂ + s := by
    rw [multiset_add_right_comm, Multiset.add_comm h₃ s]
    exact heq
  exact (heap_add_right_cancel h1).symm

theorem dtype_no_alloc (prog : Program) (o : ObjPtr) (C : ClassName) :
    ∀ r ∈ dtype prog o C, ∀ id, r ≠ Resource.alloc id := by
  intro r hr id
  have hr' : r ∈ dtypeSet prog o C := hr
  obtain ⟨p, rfl, _⟩ := mem_dtypeSetAux_imp _ _ _ _ hr'
  intro h; cases h

theorem fieldRes_no_alloc (o : ObjPtr) (fs : List FieldName) (vs : List Val) :
    ∀ r ∈ fieldRes o fs vs, ∀ id, r ≠ Resource.alloc id := by
  intro r hr id
  simp only [fieldRes_eq, Multiset.mem_coe, List.mem_map] at hr
  rcases hr with ⟨_, _, rfl⟩
  intro h; cases h

private theorem dtype_add_fieldRes_no_alloc (prog : Program) (o : ObjPtr) (C : ClassName)
    (fs : List FieldName) (vs : List Val) :
    ∀ r ∈ dtype prog o C + fieldRes o fs vs, ∀ id, r ≠ Resource.alloc id := by
  intro r hr id
  rcases Multiset.mem_add.mp hr with hr1 | hr2
  · exact dtype_no_alloc prog o C r hr1 id
  · exact fieldRes_no_alloc o fs vs r hr2 id

/- Auxiliary 7-way structural recursion for stripping `IsAllocHeap a` with free initial `h₀`. -/
mutual

private theorem evalExpr_stripAlloc_aux {prog : Program} {a : Heap} (ha : IsAllocHeap a) :
    ∀ {h₀ h' : Heap} {e : Expr} {v : Val}, EvalExpr prog h₀ e h' v →
      ∀ h, h₀ = h + a → ∃ h'', h' = h'' + a ∧ EvalExpr prog h e h'' v
  | _, _, _, _, .val, h, hinit => ⟨h, hinit, .val⟩
  | _, _, _, _, @EvalExpr.lookup _ _ _ _ o f w he', h, hinit => by
      obtain ⟨h1', heq, ih⟩ := evalExpr_stripAlloc_aux ha he' h hinit
      have hnot : Resource.field o f w ∉ a := fun hm => by
        obtain ⟨_, hc⟩ := ha _ hm; cases hc
      obtain ⟨h3, rfl, rfl⟩ := multiset_add_eq_add_singleton_of_not_mem hnot heq.symm
      exact ⟨h3 + {Resource.field o f w}, multiset_add_right_comm h3 a _, .lookup ih⟩
  | _, _, _, _, .upcast he' hst hbase, h, hinit => by
      obtain ⟨h1', rfl, ih⟩ := evalExpr_stripAlloc_aux ha he' h hinit
      exact ⟨h1', rfl, .upcast ih hst hbase⟩
  | _, _, _, _, @EvalExpr.new _ _ _ C _ id hfresh hctor, h, hinit => by
      have hfr : Resource.alloc id ∉ h := fun hm =>
        hfresh (hinit ▸ Multiset.mem_add.mpr (.inl hm))
      obtain ⟨h1', rfl, ih⟩ := evalCtor_stripAlloc_aux ha hctor (h + {Resource.alloc id})
        (by rw [hinit, multiset_add_right_comm])
      exact ⟨h1' + {Resource.cted (.alloc id C) C}, multiset_add_right_comm h1' a _, .new hfr ih⟩

private theorem evalExprs_stripAlloc_aux {prog : Program} {a : Heap} (ha : IsAllocHeap a) :
    ∀ {h₀ h' : Heap} {es : List Expr} {vs : List Val}, EvalExprs prog h₀ es h' vs →
      ∀ h, h₀ = h + a → ∃ h'', h' = h'' + a ∧ EvalExprs prog h es h'' vs
  | _, _, _, _, .nil, h, hinit => ⟨h, hinit, .nil⟩
  | _, _, _, _, .cons he hes', h, hinit => by
      obtain ⟨h1, heq1, ih1⟩ := evalExpr_stripAlloc_aux ha he h hinit
      obtain ⟨h2, heq2, ih2⟩ := evalExprs_stripAlloc_aux ha hes' h1 heq1
      exact ⟨h2, heq2, .cons ih1 ih2⟩

private theorem evalCmd_stripAlloc_aux {prog : Program} {a : Heap} (ha : IsAllocHeap a) :
    ∀ {h₀ h' : Heap} {c : Cmd}, EvalCmd prog h₀ c h' →
      ∀ h, h₀ = h + a → ∃ h'', h' = h'' + a ∧ EvalCmd prog h c h''
  | _, _, _, .skip, h, hinit => ⟨h, hinit, .skip⟩
  | _, _, _, .seq h1 h2, h, hinit => by
      obtain ⟨h1', heq1, ih1⟩ := evalCmd_stripAlloc_aux ha h1 h hinit
      obtain ⟨h2', heq2, ih2⟩ := evalCmd_stripAlloc_aux ha h2 h1' heq1
      exact ⟨h2', heq2, .seq ih1 ih2⟩
  | _, _, _, .letIn he hc', h, hinit => by
      obtain ⟨h1', heq1, ihe⟩ := evalExpr_stripAlloc_aux ha he h hinit
      obtain ⟨h2', heq2, ihc⟩ := evalCmd_stripAlloc_aux ha hc' h1' heq1
      exact ⟨h2', heq2, .letIn ihe ihc⟩
  | _, _, _, @EvalCmd.update _ _ _ _ _ _ o f v v' he1 he2, h, hinit => by
      obtain ⟨h1', heq1, ih1⟩ := evalExpr_stripAlloc_aux ha he1 h hinit
      obtain ⟨h2', heq2, ih2⟩ := evalExpr_stripAlloc_aux ha he2 h1' heq1
      have hnot : Resource.field o f v ∉ a := fun hm => by
        obtain ⟨_, hc⟩ := ha _ hm; cases hc
      obtain ⟨h3, rfl, rfl⟩ := multiset_add_eq_add_singleton_of_not_mem hnot heq2.symm
      exact ⟨h3 + {Resource.field o f v'}, multiset_add_right_comm h3 a _, .update ih1 ih2⟩
  | _, _, _, .deleteNull he, h, hinit => by
      obtain ⟨h1', heq1, ihe⟩ := evalExpr_stripAlloc_aux ha he h hinit
      exact ⟨h1', heq1, .deleteNull ihe⟩
  | _, _, _, @EvalCmd.deleteObj _ _ _ _ _ _ o' C hdc he hdtor, h, hinit => by
      obtain ⟨h1', heq1, ihe⟩ := evalExpr_stripAlloc_aux ha he h hinit
      have hnot : Resource.cted o' C ∉ a := fun hm => by
        obtain ⟨_, hc⟩ := ha _ hm; cases hc
      obtain ⟨h3, rfl, heq3⟩ := multiset_add_eq_add_singleton_of_not_mem hnot heq1.symm
      obtain ⟨h2', heq2, ihd⟩ := evalDtor_stripAlloc_aux ha hdtor h3 heq3
      exact ⟨h2', heq2, .deleteObj hdc ihe ihd⟩
  | _, _, _, .staticDispatch hcls hname hmd hmname he hst hargs hlen hbody, h, hinit => by
      obtain ⟨h1', heq1, ihe⟩ := evalExpr_stripAlloc_aux ha he h hinit
      obtain ⟨h2', heq2, iha⟩ := evalExprs_stripAlloc_aux ha hargs h1' heq1
      obtain ⟨h3', heq3, ihb⟩ := evalCmd_stripAlloc_aux ha hbody h2' heq2
      exact ⟨h3', heq3, .staticDispatch hcls hname hmd hmname ihe hst iha hlen ihb⟩
  | _, _, _, .dynamicDispatch hcls hmd hmname he hargs hlen hdyn hdc hbody, h, hinit => by
      obtain ⟨h1', heq1, ihe⟩ := evalExpr_stripAlloc_aux ha he h hinit
      obtain ⟨h2', heq2, iha⟩ := evalExprs_stripAlloc_aux ha hargs h1' heq1
      have hdyn' := multiset_le_of_add_alloc (dtype_no_alloc prog _ _) ha (heq2 ▸ hdyn)
      obtain ⟨h3', heq3, ihb⟩ := evalCmd_stripAlloc_aux ha hbody h2' heq2
      exact ⟨h3', heq3, .dynamicDispatch hcls hmd hmname ihe iha hlen hdyn' hdc ihb⟩

private theorem evalCtor_stripAlloc_aux {prog : Program} {a : Heap} (ha : IsAllocHeap a) :
    ∀ {h₀ h' : Heap} {o : ObjPtr} {C : ClassName} {args : List Expr},
      EvalCtor prog h₀ o C args h' →
      ∀ h, h₀ = h + a → ∃ h'', h' = h'' + a ∧ EvalCtor prog h o C args h''
  | _, _, o, C, _, @EvalCtor.construct _ _ _ hn _ _ _ _ cls _
      hcls hname hargs hlen hbases hbody, h, hinit => by
      obtain ⟨h0', heq0, iha⟩ := evalExprs_stripAlloc_aux ha hargs h hinit
      obtain ⟨hn', heqn, ihbs⟩ := evalCtorBases_stripAlloc_aux ha hbases h0' heq0
      have hbodyEq :
          hn + fieldNullRes o cls.fields + dtype prog o C =
            (hn' + fieldNullRes o cls.fields + dtype prog o C) + a := by
        rw [heqn, multiset_add_right_comm hn' a, multiset_add_right_comm (hn' + _) a]
      obtain ⟨h'', heq'', ihb⟩ := evalCmd_stripAlloc_aux ha hbody
        (hn' + fieldNullRes o cls.fields + dtype prog o C) hbodyEq
      exact ⟨h'', heq'', .construct hcls hname iha hlen ihbs ihb⟩

private theorem evalCtorBases_stripAlloc_aux {prog : Program} {a : Heap} (ha : IsAllocHeap a) :
    ∀ {o : ObjPtr} {xs : List VarName} {vs : List Val} {h₀ h' : Heap}
      {inits : List (ClassName × List Expr)},
      EvalCtorBases prog o xs vs h₀ inits h' →
      ∀ h, h₀ = h + a → ∃ h'', h' = h'' + a ∧ EvalCtorBases prog o xs vs h inits h''
  | _, _, _, _, _, _, .nil, h, hinit => ⟨h, hinit, .nil⟩
  | _, _, _, _, _, _, @EvalCtorBases.cons _ o _ _ _ _ _ B _ _ hhead htail, h, hinit => by
      obtain ⟨h1', heq1, ihh⟩ := evalCtor_stripAlloc_aux ha hhead h hinit
      obtain ⟨h3, rfl, heq3⟩ :=
        multiset_add_eq_add_noalloc (dtype_no_alloc prog (.sub o B) B) ha heq1.symm
      obtain ⟨h2', heq2, iht⟩ := evalCtorBases_stripAlloc_aux ha htail h3 heq3
      exact ⟨h2', heq2, .cons ihh iht⟩

private theorem evalDtor_stripAlloc_aux {prog : Program} {a : Heap} (ha : IsAllocHeap a) :
    ∀ {h₀ h' : Heap} {o : ObjPtr} {C : ClassName}, EvalDtor prog h₀ o C h' →
      ∀ h, h₀ = h + a → ∃ h'', h' = h'' + a ∧ EvalDtor prog h o C h''
  | _, _, o, C, @EvalDtor.destruct _ _ hn _ _ _ cls fvals
      hcls hname hflen hbody hbases, h, hinit => by
      obtain ⟨h1', heq, ihb⟩ := evalCmd_stripAlloc_aux ha hbody h hinit
      have heq' : h1' + a = hn + (dtype prog o C + fieldRes o cls.fields fvals) := by
        rw [← heq, Multiset.add_assoc]
      obtain ⟨h3, rfl, heq3⟩ :=
        multiset_add_eq_add_noalloc (dtype_add_fieldRes_no_alloc prog o C cls.fields fvals) ha heq'
      obtain ⟨h0', heq0, ihbs⟩ := evalDtorBases_stripAlloc_aux ha hbases h3 heq3
      have ihb' : EvalCmd prog h (cls.dtor.body.substThis o)
          (h3 + dtype prog o C + fieldRes o cls.fields fvals) := by
        rwa [← Multiset.add_assoc] at ihb
      exact ⟨h0', heq0, .destruct hcls hname hflen ihb' ihbs⟩

private theorem evalDtorBases_stripAlloc_aux {prog : Program} {a : Heap} (ha : IsAllocHeap a) :
    ∀ {o : ObjPtr} {h₀ h' : Heap} {bs : List ClassName}, EvalDtorBases prog o h₀ bs h' →
      ∀ h, h₀ = h + a → ∃ h'', h' = h'' + a ∧ EvalDtorBases prog o h bs h''
  | _, _, _, _, .nil, h, hinit => ⟨h, hinit, .nil⟩
  | _, _, _, _, @EvalDtorBases.cons _ o _ _ _ B _ hhead htail, h, hinit => by
      obtain ⟨h1', heq1, ihh⟩ := evalDtor_stripAlloc_aux ha hhead (h + dtype prog (.sub o B) B)
        (by rw [hinit, multiset_add_right_comm])
      obtain ⟨h2', heq2, iht⟩ := evalDtorBases_stripAlloc_aux ha htail h1' heq1
      exact ⟨h2', heq2, .cons ihh iht⟩

end

/-- Removing an `IsAllocHeap` component `a` from the initial heap preserves `EvalExpr`. -/
theorem evalExpr_stripAlloc {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {h h' : Heap} {e : Expr} {v : Val} (he : EvalExpr prog (h + a) e h' v) :
    ∃ h'', h' = h'' + a ∧ EvalExpr prog h e h'' v :=
  evalExpr_stripAlloc_aux ha he h rfl

/-- Removing an `IsAllocHeap` component `a` from the initial heap preserves `EvalExprs`. -/
theorem evalExprs_stripAlloc {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {h h' : Heap} {es : List Expr} {vs : List Val} (hes : EvalExprs prog (h + a) es h' vs) :
    ∃ h'', h' = h'' + a ∧ EvalExprs prog h es h'' vs :=
  evalExprs_stripAlloc_aux ha hes h rfl

/-- Removing an `IsAllocHeap` component `a` from the initial heap preserves `EvalCmd`. -/
theorem evalCmd_stripAlloc {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {h h' : Heap} {c : Cmd} (hc : EvalCmd prog (h + a) c h') :
    ∃ h'', h' = h'' + a ∧ EvalCmd prog h c h'' :=
  evalCmd_stripAlloc_aux ha hc h rfl

/-- Removing an `IsAllocHeap` component `a` from the initial heap preserves `EvalCtor`. -/
theorem evalCtor_stripAlloc {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {h h' : Heap} {o : ObjPtr} {C : ClassName} {args : List Expr}
    (hc : EvalCtor prog (h + a) o C args h') :
    ∃ h'', h' = h'' + a ∧ EvalCtor prog h o C args h'' :=
  evalCtor_stripAlloc_aux ha hc h rfl

/-- Removing an `IsAllocHeap` component `a` from the initial heap preserves `EvalCtorBases`. -/
theorem evalCtorBases_stripAlloc {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {o : ObjPtr} {xs : List VarName} {vs : List Val} {h h' : Heap}
    {inits : List (ClassName × List Expr)}
    (hb : EvalCtorBases prog o xs vs (h + a) inits h') :
    ∃ h'', h' = h'' + a ∧ EvalCtorBases prog o xs vs h inits h'' :=
  evalCtorBases_stripAlloc_aux ha hb h rfl

/-- Removing an `IsAllocHeap` component `a` from the initial heap preserves `EvalDtor`. -/
theorem evalDtor_stripAlloc {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {h h' : Heap} {o : ObjPtr} {C : ClassName} (hd : EvalDtor prog (h + a) o C h') :
    ∃ h'', h' = h'' + a ∧ EvalDtor prog h o C h'' :=
  evalDtor_stripAlloc_aux ha hd h rfl

/-- Removing an `IsAllocHeap` component `a` from the initial heap preserves `EvalDtorBases`. -/
theorem evalDtorBases_stripAlloc {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {o : ObjPtr} {h h' : Heap} {bs : List ClassName}
    (hb : EvalDtorBases prog o (h + a) bs h') :
    ∃ h'', h' = h'' + a ∧ EvalDtorBases prog o h bs h'' :=
  evalDtorBases_stripAlloc_aux ha hb h rfl

/-! ### Equivariance and `stripAlloc` for `DivGuarded` and `DivSet` -/

/-- A set `X : Set DivGoal` is equivariant for `prog` if closed under `DivGoal.renameId π` for
every bijection `π` fixing `prog`. -/
@[expose] public def DivEquiv (prog : Program) (X : Set DivGoal) : Prop :=
  ∀ {π : ℕ ≃ ℕ}, FixesProg prog π → ∀ {g}, g ∈ X → g.renameId π ∈ X

/-- Shift the heap inside a `DivGoal` by adding `a : Heap`. -/
@[expose] public def DivGoal.addHeap (a : Heap) : DivGoal → DivGoal
  | .expr h e => .expr (h + a) e
  | .cmd h c => .cmd (h + a) c
  | .ctor h o C args => .ctor (h + a) o C args
  | .dtor h o C => .dtor (h + a) o C

/-- A set `X : Set DivGoal` is closed under stripping unused `IsAllocHeap` tokens. -/
@[expose] public def DivStripAlloc (X : Set DivGoal) : Prop :=
  ∀ {a : Heap}, IsAllocHeap a → ∀ {g : DivGoal}, g.addHeap a ∈ X → g ∈ X

theorem divCtorBases_renameId {prog : Program} {X Y : Set DivGoal} {π : ℕ ≃ ℕ}
    (hfix : FixesProg prog π) (hXY : ∀ g ∈ X, g.renameId π ∈ Y)
    {o : ObjPtr} {xs : List VarName} {vs : List Val} {h : Heap}
    {inits : List (ClassName × List Expr)}
    (hinits : ∀ bi ∈ inits, ∀ e ∈ bi.2, e.renameId π = e)
    (hd : DivCtorBases prog X o xs vs h inits) :
    DivCtorBases prog Y (o.renameId π) xs (vs.map (Val.renameId π)) (h.renameId π) inits := by
  induction hd with
  | @head h' B es rest hdiv =>
      have h1 := hXY _ hdiv
      simp only [DivGoal.renameId_ctor, ObjPtr.renameId_sub, List.map_map] at h1
      have hes_eq : es.map (Expr.renameId π ∘ Expr.substThisArgs o xs vs) =
          es.map (Expr.substThisArgs (o.renameId π) xs (vs.map (Val.renameId π))) := by
        apply List.map_congr_left
        intro e he
        exact substThisArgs_expr_renameId π (hinits (B, es) List.mem_cons_self e he) o xs vs
      rw [hes_eq] at h1
      exact .head h1
  | @tail h' h₁ B es rest hhead _ ih =>
      have ihh := evalCtor_renameId hfix hhead
      simp only [Heap.renameId_add, ← dtype_renameId, ObjPtr.renameId_sub, List.map_map] at ihh
      have hes_eq : es.map (Expr.renameId π ∘ Expr.substThisArgs o xs vs) =
          es.map (Expr.substThisArgs (o.renameId π) xs (vs.map (Val.renameId π))) := by
        apply List.map_congr_left
        intro e he
        exact substThisArgs_expr_renameId π (hinits (B, es) List.mem_cons_self e he) o xs vs
      rw [hes_eq] at ihh
      exact .tail ihh (ih (fun bi hbi => hinits bi (List.mem_cons_of_mem _ hbi)))

theorem divDtorBases_renameId {prog : Program} {X Y : Set DivGoal} {π : ℕ ≃ ℕ}
    (hfix : FixesProg prog π) (hXY : ∀ g ∈ X, g.renameId π ∈ Y)
    {o : ObjPtr} {h : Heap} {bs : List ClassName} (hd : DivDtorBases prog X o h bs) :
    DivDtorBases prog Y (o.renameId π) (h.renameId π) bs := by
  induction hd with
  | head hdiv =>
      have h1 := hXY _ hdiv
      simp only [DivGoal.renameId_dtor, Heap.renameId_add, ← dtype_renameId,
        ObjPtr.renameId_sub] at h1
      exact .head h1
  | tail hhead _ ih =>
      have ihh := evalDtor_renameId hfix hhead
      simp only [Heap.renameId_add, ← dtype_renameId, ObjPtr.renameId_sub] at ihh
      exact .tail ihh ih

theorem divGuarded_renameId_map {prog : Program} {X Y : Set DivGoal} {π : ℕ ≃ ℕ}
    (hfix : FixesProg prog π) (hXY : ∀ g ∈ X, g.renameId π ∈ Y)
    {g : DivGoal} (hg : DivGuarded prog X g) :
    DivGuarded prog Y (g.renameId π) := by
  induction hg with
  | lookup _ ih =>
      simp only [DivGoal.renameId_expr, Expr.renameId_field]
      exact .lookup ih
  | upcast _ ih =>
      simp only [DivGoal.renameId_expr, Expr.renameId_upcast]
      exact .upcast ih
  | new hf _ ih =>
      have hfr : Resource.alloc (π _) ∉ _ := fun hm => hf ((Heap.mem_renameId_iff π).mp hm)
      simp only [DivGoal.renameId_ctor, Heap.renameId_add, Heap.renameId_singleton,
        Resource.renameId_alloc, ObjPtr.renameId_alloc] at ih
      simp only [DivGoal.renameId_expr, Expr.renameId_new]
      exact .new hfr ih
  | seqL _ ih => exact .seqL ih
  | seqR hc₁ _ ih => exact .seqR (evalCmd_renameId hfix hc₁) ih
  | letE _ ih => exact .letE ih
  | letC he _ ih =>
      rw [DivGoal.renameId_cmd, subst_cmd_renameId] at ih
      exact .letC (evalExpr_renameId hfix he) ih
  | updateL _ ih => exact .updateL ih
  | updateR he₁ _ ih => exact .updateR (evalExpr_renameId hfix he₁) ih
  | deleteE _ ih => exact .deleteE ih
  | deleteDtor hdc he hdiv =>
      have ihe := evalExpr_renameId hfix he
      simp only [Heap.renameId_add, Heap.renameId_singleton, Resource.renameId_cted,
        Val.renameId_obj] at ihe
      exact .deleteDtor ((downcast_renameId_iff π).mpr hdc) ihe (hXY _ hdiv)
  | staticE _ ih => exact .staticE ih
  | @staticArgs _ _ _ _ _ _ _ _ _ es₂ _ _ he hargs hevs _ ih =>
      exact .staticArgs (es₂ := es₂.map (Expr.renameId π)) (evalExpr_renameId hfix he)
        (by rw [hargs]; simp [List.map_append]) (evalExprs_renameId hfix hevs) ih
  | staticBody hcls hname hmd hmname he hst hargs hlen hdiv =>
      have h1 := hXY _ hdiv
      simp only [DivGoal.renameId_cmd] at h1
      rw [substThisArgs_cmd_renameId π (fixesProg_method_body hfix hcls hmd)] at h1
      exact .staticBody hcls hname hmd hmname
        (evalExpr_renameId hfix he) (by simpa using hst)
        (evalExprs_renameId hfix hargs) (by simpa using hlen) h1
  | dynamicE _ ih => exact .dynamicE ih
  | @dynamicArgs _ _ _ _ _ _ _ _ es₂ _ _ he hargs hevs _ ih =>
      exact .dynamicArgs (es₂ := es₂.map (Expr.renameId π)) (evalExpr_renameId hfix he)
        (by rw [hargs]; simp [List.map_append]) (evalExprs_renameId hfix hevs) ih
  | dynamicBody hcls hmd hmname he hargs hlen hdyn hdc hdiv =>
      have h1 := hXY _ hdiv
      simp only [DivGoal.renameId_cmd] at h1
      rw [substThisArgs_cmd_renameId π (fixesProg_method_body hfix hcls hmd)] at h1
      have hdyn' := (Heap.renameId_le_iff π).mpr hdyn
      rw [← dtype_renameId] at hdyn'
      exact .dynamicBody hcls hmd hmname
        (evalExpr_renameId hfix he) (evalExprs_renameId hfix hargs) (by simpa using hlen)
        hdyn' ((downcast_renameId_iff π).mpr hdc) h1
  | @ctorArgs _ _ _ _ _ _ _ es₂ _ hargs hevs _ ih =>
      exact .ctorArgs (es₂ := es₂.map (Expr.renameId π))
        (by rw [hargs]; simp [List.map_append]) (evalExprs_renameId hfix hevs) ih
  | ctorBases hcls hname hargs hlen hd =>
      exact .ctorBases hcls hname (evalExprs_renameId hfix hargs) (by simpa using hlen)
        (divCtorBases_renameId hfix hXY
          (fun bi hbi e he => fixesProg_ctor_baseInit hfix hcls hbi he) hd)
  | ctorBody hcls hname hargs hlen hbases hdiv =>
      have h1 := hXY _ hdiv
      simp only [DivGoal.renameId_cmd, Heap.renameId_add, fieldNullRes_renameId,
        ← dtype_renameId] at h1
      rw [substThisArgs_cmd_renameId π (fixesProg_ctor_body hfix hcls)] at h1
      exact .ctorBody hcls hname (evalExprs_renameId hfix hargs) (by simpa using hlen)
        (evalCtorBases_renameId hfix hbases
          (fun bi hbi e he => fixesProg_ctor_baseInit hfix hcls hbi he)) h1
  | dtorBody hcls hname hdiv =>
      have h1 := hXY _ hdiv
      simp only [DivGoal.renameId_cmd, Cmd.substThis_eq_subst] at h1 ⊢
      rw [subst_cmd_renameId, fixesProg_dtor_body hfix hcls] at h1
      exact .dtorBody hcls hname h1
  | dtorBases hcls hname hflen hbody hd =>
      have ihb := evalCmd_renameId hfix hbody
      simp only [Cmd.substThis_eq_subst] at ihb ⊢
      rw [subst_cmd_renameId, fixesProg_dtor_body hfix hcls] at ihb
      simp only [Heap.renameId_add, ← dtype_renameId, fieldRes_renameId] at ihb
      exact .dtorBases hcls hname (by simpa using hflen) ihb
        (divDtorBases_renameId hfix hXY hd)

theorem divGuarded_renameId {prog : Program} {X : Set DivGoal}
    (heqX : DivEquiv prog X) {π : ℕ ≃ ℕ} (hfix : FixesProg prog π)
    {g : DivGoal} (hg : DivGuarded prog X g) :
    DivGuarded prog X (g.renameId π) :=
  divGuarded_renameId_map hfix (fun _ h => heqX hfix h) hg

/-- `DivSet prog` is equivariant under allocation-ID bijections fixing `prog`. -/
theorem divSet_equiv (prog : Program) : DivEquiv prog (DivSet prog) := by
  intro π hfix g hg
  let S : Set DivGoal := {g' | ∃ g₀ ∈ DivSet prog, g' = g₀.renameId π}
  have hS : ∀ g' ∈ S, DivGuarded prog S g' := by
    rintro g' ⟨g₀, hg₀, rfl⟩
    exact divGuarded_renameId_map (Y := S) hfix (fun x hx => ⟨x, hx, rfl⟩)
      ((divSet_iff_divGuarded prog).mp hg₀)
  exact le_divSet_of_le_divGuarded hS ⟨g, hg, rfl⟩

theorem divGuarded_stripAlloc_map {prog : Program} {X Y : Set DivGoal}
    {a : Heap} (ha : IsAllocHeap a) (hXY : ∀ g, g.addHeap a ∈ X → g ∈ Y)
    {g : DivGoal} (hg : DivGuarded prog X (g.addHeap a)) :
    DivGuarded prog Y g := by
  generalize hga : g.addHeap a = g0 at hg
  induction hg generalizing g with
  | lookup _ ih =>
      cases g <;> cases hga
      exact .lookup (ih rfl)
  | upcast _ ih =>
      cases g <;> cases hga
      exact .upcast (ih rfl)
  | @new h0 C args id hfresh _ ih =>
      cases g with
      | expr h e =>
          injection hga with hh he
          subst hh he
          have hfr : Resource.alloc id ∉ h := fun hm => hfresh (Multiset.mem_add.mpr (.inl hm))
          exact .new hfr (ih (g := .ctor (h + {Resource.alloc id}) (.alloc id C) C args)
            (by simp only [DivGoal.addHeap]; rw [multiset_add_right_comm]))
      | _ => cases hga
  | seqL _ ih =>
      cases g <;> cases hga
      exact .seqL (ih rfl)
  | seqR hc₁ _ ih =>
      cases g with
      | cmd h c =>
          injection hga with hh hc
          subst hh hc
          obtain ⟨h1', rfl, ih1⟩ := evalCmd_stripAlloc ha hc₁
          exact .seqR ih1 (ih rfl)
      | _ => cases hga
  | letE _ ih =>
      cases g <;> cases hga
      exact .letE (ih rfl)
  | letC he _ ih =>
      cases g with
      | cmd h c =>
          injection hga with hh hc
          subst hh hc
          obtain ⟨h1', rfl, ihe⟩ := evalExpr_stripAlloc ha he
          exact .letC ihe (ih rfl)
      | _ => cases hga
  | updateL _ ih =>
      cases g <;> cases hga
      exact .updateL (ih rfl)
  | updateR he₁ _ ih =>
      cases g with
      | cmd h c =>
          injection hga with hh hc
          subst hh hc
          obtain ⟨h1', rfl, ih1⟩ := evalExpr_stripAlloc ha he₁
          exact .updateR ih1 (ih rfl)
      | _ => cases hga
  | deleteE _ ih =>
      cases g <;> cases hga
      exact .deleteE (ih rfl)
  | @deleteDtor h0 h' e o o' C hdc he hdiv =>
      cases g with
      | cmd h c =>
          injection hga with hh hc
          subst hh hc
          obtain ⟨h1', heq, ihe⟩ := evalExpr_stripAlloc ha he
          have hnot : Resource.cted o' C ∉ a := fun hm => by
            obtain ⟨_, hc'⟩ := ha _ hm; cases hc'
          obtain ⟨h3, rfl, rfl⟩ := multiset_add_eq_add_singleton_of_not_mem hnot heq.symm
          exact .deleteDtor hdc ihe (hXY _ hdiv)
      | _ => cases hga
  | staticE _ ih =>
      cases g <;> cases hga
      exact .staticE (ih rfl)
  | staticArgs he hargs hevs _ ih =>
      cases g with
      | cmd h c =>
          injection hga with hh hc
          subst hh hc
          obtain ⟨h1', rfl, ihe⟩ := evalExpr_stripAlloc ha he
          obtain ⟨h2', rfl, ihevs⟩ := evalExprs_stripAlloc ha hevs
          exact .staticArgs ihe hargs ihevs (ih rfl)
      | _ => cases hga
  | staticBody hcls hname hmd hmname he hst hargs hlen hdiv =>
      cases g with
      | cmd h c =>
          injection hga with hh hc
          subst hh hc
          obtain ⟨h1', rfl, ihe⟩ := evalExpr_stripAlloc ha he
          obtain ⟨h2', rfl, iha⟩ := evalExprs_stripAlloc ha hargs
          exact .staticBody hcls hname hmd hmname ihe hst iha hlen (hXY _ hdiv)
      | _ => cases hga
  | dynamicE _ ih =>
      cases g <;> cases hga
      exact .dynamicE (ih rfl)
  | dynamicArgs he hargs hevs _ ih =>
      cases g with
      | cmd h c =>
          injection hga with hh hc
          subst hh hc
          obtain ⟨h1', rfl, ihe⟩ := evalExpr_stripAlloc ha he
          obtain ⟨h2', rfl, ihevs⟩ := evalExprs_stripAlloc ha hevs
          exact .dynamicArgs ihe hargs ihevs (ih rfl)
      | _ => cases hga
  | dynamicBody hcls hmd hmname he hargs hlen hdyn hdc hdiv =>
      cases g with
      | cmd h c =>
          injection hga with hh hc
          subst hh hc
          obtain ⟨h1', rfl, ihe⟩ := evalExpr_stripAlloc ha he
          obtain ⟨h2', rfl, iha⟩ := evalExprs_stripAlloc ha hargs
          have hdyn' := multiset_le_of_add_alloc (dtype_no_alloc prog _ _) ha hdyn
          exact .dynamicBody hcls hmd hmname ihe iha hlen hdyn' hdc (hXY _ hdiv)
      | _ => cases hga
  | ctorArgs hargs hevs _ ih =>
      cases g with
      | ctor h o C args =>
          injection hga with hh ho hC hargs'
          subst hh ho hC hargs'
          obtain ⟨h2', rfl, ihevs⟩ := evalExprs_stripAlloc ha hevs
          exact .ctorArgs hargs ihevs (ih rfl)
      | _ => cases hga
  | @ctorBases _ _ _ _ _ cls _ hcls hname hargs hlen hd =>
      cases g with
      | ctor h o C args =>
          injection hga with hh ho hC hargs'
          subst hh ho hC hargs'
          obtain ⟨h0', rfl, iha⟩ := evalExprs_stripAlloc ha hargs
          refine .ctorBases hcls hname iha hlen ?_
          clear hcls hname hargs iha hlen
          generalize hinit : h0' + a = h0 at hd
          generalize hbi : cls.ctor.baseInits = inits at hd ⊢
          clear hbi
          induction hd generalizing h0' with
          | head hdiv =>
              subst hinit
              exact .head (hXY _ hdiv)
          | @tail _ h1 B es rest hhead _ ih' =>
              subst hinit
              obtain ⟨h1', heq, ihh⟩ := evalCtor_stripAlloc ha hhead
              obtain ⟨h3, rfl, rfl⟩ :=
                multiset_add_eq_add_noalloc (dtype_no_alloc prog (.sub o B) B) ha heq.symm
              exact .tail ihh (ih' h3 rfl)
      | _ => cases hga
  | @ctorBody _ _ _ _ _ _ cls vs hcls hname hargs hlen hbases hdiv =>
      cases g with
      | ctor h o C args =>
          injection hga with hh ho hC hargs'
          subst hh ho hC hargs'
          obtain ⟨h0', rfl, iha⟩ := evalExprs_stripAlloc ha hargs
          obtain ⟨hn', rfl, ihbs⟩ := evalCtorBases_stripAlloc ha hbases
          have hdiv' : DivGoal.addHeap a
              (.cmd (hn' + fieldNullRes o cls.fields + dtype prog o C)
                (cls.ctor.body.substThisArgs o cls.ctor.params vs)) ∈ X := by
            simp only [DivGoal.addHeap]
            rw [← multiset_add_right_comm (hn' + _) a, ← multiset_add_right_comm hn' a]
            exact hdiv
          exact .ctorBody hcls hname iha hlen ihbs (hXY _ hdiv')
      | _ => cases hga
  | dtorBody hcls hname hdiv =>
      cases g with
      | dtor h o C =>
          injection hga with hh ho hC
          subst hh ho hC
          exact .dtorBody hcls hname (hXY _ hdiv)
      | _ => cases hga
  | @dtorBases h0 hn o0 C0 cls fvals hcls hname hflen hbody hd =>
      cases g with
      | dtor h o C =>
          injection hga with hh ho hC
          subst hh ho hC
          obtain ⟨h1', heq, ihb⟩ := evalCmd_stripAlloc ha hbody
          have heq' : h1' + a = hn + (dtype prog o C + fieldRes o cls.fields fvals) := by
            rw [← heq, Multiset.add_assoc]
          obtain ⟨h3, rfl, rfl⟩ :=
            multiset_add_eq_add_noalloc (dtype_add_fieldRes_no_alloc prog o C cls.fields fvals) ha
              heq'
          have ihb' : EvalCmd prog h (cls.dtor.body.substThis o)
              (h3 + dtype prog o C + fieldRes o cls.fields fvals) := by
            rwa [← Multiset.add_assoc] at ihb
          refine .dtorBases hcls hname hflen ihb' ?_
          clear hcls hname hflen hbody ihb ihb' heq heq'
          generalize hinit : h3 + a = h3a at hd
          generalize hbs : cls.bases.reverse = bs at hd ⊢
          clear hbs
          induction hd generalizing h3 with
          | @head _ B rest hdiv =>
              subst hinit
              have hdiv' : DivGoal.addHeap a
                  (.dtor (h3 + dtype prog (.sub o B) B) (.sub o B) B) ∈ X := by
                simp only [DivGoal.addHeap]
                rwa [← multiset_add_right_comm h3 a]
              exact .head (hXY _ hdiv')
          | @tail _ h1 B rest hhead _ ih' =>
              subst hinit
              have hhead' : EvalDtor prog ((h3 + dtype prog (.sub o B) B) + a)
                  (.sub o B) B h1 := by
                rwa [← multiset_add_right_comm h3 a]
              obtain ⟨h1', rfl, ihh⟩ := evalDtor_stripAlloc ha hhead'
              exact .tail ihh (ih' h1' rfl)
      | _ => cases hga

theorem divGuarded_stripAlloc {prog : Program} {X : Set DivGoal}
    (hstripX : DivStripAlloc X) {a : Heap} (ha : IsAllocHeap a)
    {g : DivGoal} (hg : DivGuarded prog X (g.addHeap a)) :
    DivGuarded prog X g :=
  divGuarded_stripAlloc_map ha (fun _ h => hstripX ha h) hg

/-- `DivSet prog` is invariant under stripping any `IsAllocHeap` from the heap. -/
theorem divSet_stripAlloc (prog : Program) : DivStripAlloc (DivSet prog) := by
  intro a ha g hg
  let S : Set DivGoal := {g' | ∃ a', IsAllocHeap a' ∧ g'.addHeap a' ∈ DivSet prog}
  have hS : ∀ g' ∈ S, DivGuarded prog S g' := by
    rintro g' ⟨a', ha', hg'⟩
    exact divGuarded_stripAlloc_map (Y := S) ha' (fun x hx => ⟨a', ha', hx⟩)
      ((divSet_iff_divGuarded prog).mp hg')
  exact le_divSet_of_le_divGuarded hS ⟨a, ha, hg⟩

/-! ### Avoidance of Pre-Allocated Identifiers During `Eval*` -/

theorem heap_add_cancel_right {x y z : Heap} (h : x + z = y + z) : x = y :=
  heap_add_right_cancel h

theorem mem_heap_ids_iff {h : Heap} {x : ℕ} :
    x ∈ h.ids ↔ ∃ r ∈ h, x ∈ r.ids := by
  simp [Heap.ids_eq, Multiset.mem_toFinset]

theorem not_mem_heap_add_ids {h₁ h₂ : Heap} {x : ℕ} :
    x ∉ (h₁ + h₂).ids ↔ x ∉ h₁.ids ∧ x ∉ h₂.ids := by
  simp only [mem_heap_ids_iff, Multiset.mem_add, not_exists, not_and]
  constructor
  · intro h
    exact ⟨fun r hr => h r (.inl hr), fun r hr => h r (.inr hr)⟩
  · rintro ⟨h1, h2⟩ r (hr | hr)
    · exact h1 r hr
    · exact h2 r hr

private theorem mem_foldr_ids_iff {α : Type*} (f : α → Finset ℕ) (l : List α) (x : ℕ) :
    x ∈ l.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons a as ih => simp [Finset.mem_union, ih]

private theorem dtypeSetAux_no_id (prog : Program) {x : ℕ} :
    ∀ (fuel : ℕ) (o : ObjPtr) (C : ClassName),
      x ∉ o.ids → ∀ r ∈ dtypeSetAux prog fuel o C, x ∉ r.ids
  | 0, o, C, hxo, r, hr => by
      simp only [dtypeSetAux_zero, Finset.mem_singleton] at hr
      subst hr; exact hxo
  | fuel + 1, o, C, hxo, r, hr => by
      rw [dtypeSetAux_succ] at hr
      cases hb : prog.bases o.staticType with
      | nil =>
          rw [hb, Finset.mem_singleton] at hr
          subst hr; exact hxo
      | cons b bs =>
          rw [hb] at hr
          have hfold : ∀ (l : List ClassName),
              r ∈ l.foldr (fun B acc => dtypeSetAux prog fuel (.sub o B) C ∪ acc) ∅ →
              ∃ B ∈ l, r ∈ dtypeSetAux prog fuel (.sub o B) C := by
            intro l
            induction l with
            | nil => intro h; cases h
            | cons a as ih =>
                intro h
                simp only [List.foldr_cons, Finset.mem_union] at h
                rcases h with h1 | h2
                · exact ⟨a, List.mem_cons_self, h1⟩
                · obtain ⟨B, hB, hrB⟩ := ih h2
                  exact ⟨B, List.mem_cons_of_mem a hB, hrB⟩
          obtain ⟨B, _, hrB⟩ := hfold (b :: bs) hr
          exact dtypeSetAux_no_id prog fuel (.sub o B) C hxo r hrB

private theorem not_mem_dtype_ids {prog : Program} {o : ObjPtr} {C : ClassName} {x : ℕ}
    (hxo : x ∉ o.ids) : x ∉ (dtype prog o C).ids := by
  rw [mem_heap_ids_iff]
  rintro ⟨r, hr, hxr⟩
  have hr' : r ∈ dtypeSet prog o C := hr
  exact dtypeSetAux_no_id prog _ o C hxo r hr' hxr

private theorem not_mem_fieldNullRes_ids {o : ObjPtr} {fs : List FieldName} {x : ℕ}
    (hxo : x ∉ o.ids) : x ∉ (fieldNullRes o fs).ids := by
  rw [mem_heap_ids_iff]
  rintro ⟨r, hr, hxr⟩
  simp only [fieldNullRes_eq, Multiset.mem_coe, List.mem_map] at hr
  rcases hr with ⟨f, _, rfl⟩
  simp only [Resource.ids_field, Val.ids_null, Finset.union_empty] at hxr
  exact hxo hxr

private theorem not_mem_fieldRes_ids {o : ObjPtr} {fs : List FieldName} {vs : List Val} {x : ℕ}
    (hxo : x ∉ o.ids) (hxvs : ∀ v ∈ vs, x ∉ v.ids) : x ∉ (fieldRes o fs vs).ids := by
  rw [mem_heap_ids_iff]
  rintro ⟨r, hr, hxr⟩
  simp only [fieldRes_eq, Multiset.mem_coe, List.mem_map] at hr
  rcases hr with ⟨⟨f, v⟩, hmem, rfl⟩
  simp only [Resource.ids_field, Finset.mem_union] at hxr
  rcases hxr with h1 | h2
  · exact hxo h1
  · exact hxvs v (List.of_mem_zip hmem).2 h2

private theorem not_mem_expr_substEnv_ids {σ : VarName → Option Val} {x : ℕ}
    (hσ : ∀ y v, σ y = some v → x ∉ v.ids) :
    ∀ {e : Expr}, x ∉ e.ids → x ∉ (e.substEnv σ).ids
  | .val v, hxe => by simpa using hxe
  | .var y, _ => by
      simp only [Expr.substEnv_var]
      cases h : σ y with
      | none => simp
      | some v => simpa using hσ y v h
  | .field e _, hxe => by
      simp only [Expr.substEnv_field, Expr.ids_field] at hxe ⊢
      exact not_mem_expr_substEnv_ids hσ hxe
  | .new _ args, hxe => by
      simp only [Expr.substEnv_new, Expr.ids_new, mem_foldr_ids_iff, List.mem_map] at hxe ⊢
      rintro ⟨_, ⟨a, ha, rfl⟩, hxa⟩
      have : sizeOf a < sizeOf args := List.sizeOf_lt_of_mem ha
      exact not_mem_expr_substEnv_ids hσ (fun h => hxe ⟨a, ha, h⟩) hxa
  | .upcast _ e, hxe => by
      simp only [Expr.substEnv_upcast, Expr.ids_upcast] at hxe ⊢
      exact not_mem_expr_substEnv_ids hσ hxe
termination_by e => sizeOf e

private theorem not_mem_cmd_substEnv_ids {σ : VarName → Option Val} {x : ℕ}
    (hσ : ∀ y v, σ y = some v → x ∉ v.ids) {c : Cmd} (hxc : x ∉ c.ids) :
    x ∉ (c.substEnv σ).ids := by
  induction c generalizing σ with
  | letIn y e c ih =>
      simp only [Cmd.substEnv_letIn, Cmd.ids_letIn, Finset.mem_union, not_or] at hxc ⊢
      refine ⟨not_mem_expr_substEnv_ids hσ hxc.1, ih ?_ hxc.2⟩
      intro z v hz
      by_cases hzy : z = y
      · subst hzy; simp only [envRemove_self, reduceCtorEq] at hz
      · simp only [envRemove_ne _ hzy] at hz
        exact hσ z v hz
  | delete e =>
      simp only [Cmd.substEnv_delete, Cmd.ids_delete] at hxc ⊢
      exact not_mem_expr_substEnv_ids hσ hxc
  | update e₁ _ e₂ =>
      simp only [Cmd.substEnv_update, Cmd.ids_update, Finset.mem_union, not_or] at hxc ⊢
      exact ⟨not_mem_expr_substEnv_ids hσ hxc.1, not_mem_expr_substEnv_ids hσ hxc.2⟩
  | staticCall e _ _ args =>
      simp only [Cmd.substEnv_staticCall, Cmd.ids_staticCall, Finset.mem_union, not_or,
        mem_foldr_ids_iff, List.mem_map] at hxc ⊢
      refine ⟨not_mem_expr_substEnv_ids hσ hxc.1, ?_⟩
      rintro ⟨_, ⟨a, ha, rfl⟩, hxa⟩
      exact not_mem_expr_substEnv_ids hσ (fun h => hxc.2 ⟨a, ha, h⟩) hxa
  | dynamicCall e _ args =>
      simp only [Cmd.substEnv_dynamicCall, Cmd.ids_dynamicCall, Finset.mem_union, not_or,
        mem_foldr_ids_iff, List.mem_map] at hxc ⊢
      refine ⟨not_mem_expr_substEnv_ids hσ hxc.1, ?_⟩
      rintro ⟨_, ⟨a, ha, rfl⟩, hxa⟩
      exact not_mem_expr_substEnv_ids hσ (fun h => hxc.2 ⟨a, ha, h⟩) hxa
  | seq c₁ c₂ ih₁ ih₂ =>
      simp only [Cmd.substEnv_seq, Cmd.ids_seq, Finset.mem_union, not_or] at hxc ⊢
      exact ⟨ih₁ hσ hxc.1, ih₂ hσ hxc.2⟩
  | skip => simp

private theorem envOfList_val_no_id {o : ObjPtr} {xs : List VarName} {vs : List Val} {x : ℕ}
    (hxo : x ∉ o.ids) (hxvs : ∀ v ∈ vs, x ∉ v.ids) :
    ∀ y v, envOfList ((varThis, Val.obj o) :: xs.zip vs) y = some v → x ∉ v.ids := by
  intro y v hy
  have hmem : (y, v) ∈ (varThis, Val.obj o) :: xs.zip vs := by
    have haux : ∀ l : List (VarName × Val), envOfList l y = some v → (y, v) ∈ l := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons p ps ih =>
          rcases p with ⟨k, a⟩
          intro h
          simp only [envOfList_cons] at h
          split at h
          · rename_i heq; injection h with hv; subst hv; subst heq; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih h)
    exact haux _ hy
  rcases List.mem_cons.mp hmem with h1 | h2
  · injection h1 with _ hv; subst hv; exact hxo
  · exact hxvs v (List.of_mem_zip h2).2

private theorem not_mem_method_body_ids {prog : Program} {x : ℕ} (hx : x ∉ prog.classIds)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes) {md : MethodDecl} (hmd : md ∈ cls.methods) :
    x ∉ md.body.ids := by
  intro hmem
  apply hx
  refine (mem_foldr_ids_iff ClassDecl.ids prog.classes x).mpr ⟨cls, hcls, ?_⟩
  rw [ClassDecl.ids_eq]
  exact Finset.mem_union_right _
    ((mem_foldr_ids_iff MethodDecl.ids cls.methods x).mpr ⟨md, hmd, Finset.mem_union_right _ hmem⟩)

private theorem not_mem_ctor_body_ids {prog : Program} {x : ℕ} (hx : x ∉ prog.classIds)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes) : x ∉ cls.ctor.body.ids := by
  intro hmem
  apply hx
  refine (mem_foldr_ids_iff ClassDecl.ids prog.classes x).mpr ⟨cls, hcls, ?_⟩
  rw [ClassDecl.ids_eq]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem)))))

private theorem not_mem_ctor_baseInit_ids {prog : Program} {x : ℕ} (hx : x ∉ prog.classIds)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes)
    {bi : ClassName × List Expr} (hbi : bi ∈ cls.ctor.baseInits) {e : Expr} (he : e ∈ bi.2) :
    x ∉ e.ids := by
  intro hmem
  apply hx
  refine (mem_foldr_ids_iff ClassDecl.ids prog.classes x).mpr ⟨cls, hcls, ?_⟩
  rw [ClassDecl.ids_eq]
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))
  rw [baseInitsIds_eq]
  exact (mem_foldr_ids_iff
    (fun b : ClassName × List Expr => b.2.foldr (fun ex a => ex.ids ∪ a) ∅)
    cls.ctor.baseInits x).mpr ⟨bi, hbi, (mem_foldr_ids_iff Expr.ids bi.2 x).mpr ⟨e, he, hmem⟩⟩

private theorem not_mem_dtor_body_ids {prog : Program} {x : ℕ} (hx : x ∉ prog.classIds)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes) : x ∉ cls.dtor.body.ids := by
  intro hmem
  apply hx
  refine (mem_foldr_ids_iff ClassDecl.ids prog.classes x).mpr ⟨cls, hcls, ?_⟩
  rw [ClassDecl.ids_eq]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)

private theorem not_mem_downcast_ids {o o' : ObjPtr} {C : ClassName} {x : ℕ}
    (hdc : Downcast o C o') (hxo : x ∉ o.ids) : x ∉ o'.ids := by
  induction hdc with
  | refl _ => exact hxo
  | sub _ ih => exact ih hxo

/- 7-way structural recursion proving pre-allocated token `Resource.alloc x ∈ a` prevents `x` from
appearing in any post-heap or return value after stripping `a`. -/
mutual

private theorem evalExpr_avoids_aux {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {x : ℕ} (hxa : Resource.alloc x ∈ a) (hxprog : x ∉ prog.classIds) :
    ∀ {h₀ h' : Heap} {e : Expr} {v : Val}, EvalExpr prog h₀ e h' v →
      ∀ h, h₀ = h + a → x ∉ h.ids → x ∉ e.ids →
        ∃ h'', h' = h'' + a ∧ x ∉ h''.ids ∧ x ∉ v.ids
  | _, _, _, _, .val, h, hinit, hxh, hxe => by
      simp only [Expr.ids] at hxe
      exact ⟨h, hinit, hxh, hxe⟩
  | _, _, _, _, @EvalExpr.lookup _ _ _ _ o f w he', h, hinit, hxh, hxe => by
      simp only [Expr.ids] at hxe
      obtain ⟨h1', heq, hx1, _⟩ := evalExpr_avoids_aux ha hxa hxprog he' h hinit hxh hxe
      have hnot : Resource.field o f w ∉ a := fun hm => by
        obtain ⟨_, hc⟩ := ha _ hm; cases hc
      obtain ⟨h3, rfl, rfl⟩ := multiset_add_eq_add_singleton_of_not_mem hnot heq.symm
      have hx3 : x ∉ h3.ids ∧ x ∉ ({Resource.field o f w} : Heap).ids :=
        not_mem_heap_add_ids.mp hx1
      have hxw : x ∉ w.ids := fun hw =>
        hx3.2 (mem_heap_ids_iff.mpr ⟨Resource.field o f w, by simp,
          Finset.mem_union_right _ hw⟩)
      exact ⟨h3 + {Resource.field o f w}, multiset_add_right_comm h3 a _, hx1, hxw⟩
  | _, _, _, _, .upcast he' _ _, h, hinit, hxh, hxe => by
      simp only [Expr.ids_upcast] at hxe
      obtain ⟨h1', heq, hx1, hxv⟩ := evalExpr_avoids_aux ha hxa hxprog he' h hinit hxh hxe
      exact ⟨h1', heq, hx1, hxv⟩
  | _, _, _, _, @EvalExpr.new _ _ _ C args id hfresh hctor, h, hinit, hxh, hxe => by
      simp only [Expr.ids_new] at hxe
      have hne : id ≠ x := fun hEq =>
        hfresh (hinit ▸ Multiset.mem_add.mpr (.inr (hEq ▸ hxa)))
      have hxid : x ∉ ({Resource.alloc id} : Heap).ids := by
        rw [mem_heap_ids_iff]; rintro ⟨r, hr, hxr⟩
        simp only [Multiset.mem_singleton] at hr; subst hr
        simp only [Resource.ids_alloc, Finset.mem_singleton] at hxr; exact hne hxr.symm
      have hxo : x ∉ (ObjPtr.alloc id C).ids := by
        simp only [ObjPtr.ids_alloc, Finset.mem_singleton]; exact Ne.symm hne
      have hxargs : ∀ a' ∈ args, x ∉ a'.ids := fun a' ha' h =>
        hxe ((mem_foldr_ids_iff Expr.ids args x).mpr ⟨a', ha', h⟩)
      obtain ⟨h1', heq, hx1⟩ := evalCtor_avoids_aux ha hxa hxprog hctor (h + {Resource.alloc id})
        (by rw [hinit, multiset_add_right_comm]) (not_mem_heap_add_ids.mpr ⟨hxh, hxid⟩) hxo hxargs
      have hxct : x ∉ ({Resource.cted (.alloc id C) C} : Heap).ids := by
        rw [mem_heap_ids_iff]; rintro ⟨r, hr, hxr⟩
        simp only [Multiset.mem_singleton] at hr; subst hr; exact hxo hxr
      exact ⟨h1' + {Resource.cted (.alloc id C) C}, by rw [heq, multiset_add_right_comm],
        not_mem_heap_add_ids.mpr ⟨hx1, hxct⟩, hxo⟩

private theorem evalExprs_avoids_aux {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {x : ℕ} (hxa : Resource.alloc x ∈ a) (hxprog : x ∉ prog.classIds) :
    ∀ {h₀ h' : Heap} {es : List Expr} {vs : List Val}, EvalExprs prog h₀ es h' vs →
      ∀ h, h₀ = h + a → x ∉ h.ids → (∀ e ∈ es, x ∉ e.ids) →
        ∃ h'', h' = h'' + a ∧ x ∉ h''.ids ∧ (∀ v ∈ vs, x ∉ v.ids)
  | _, _, _, _, .nil, h, hinit, hxh, _ => ⟨h, hinit, hxh, fun _ hm => by cases hm⟩
  | _, _, _, _, .cons he hes', h, hinit, hxh, hxes => by
      obtain ⟨h1, heq1, hx1, hxv⟩ :=
        evalExpr_avoids_aux ha hxa hxprog he h hinit hxh (hxes _ List.mem_cons_self)
      obtain ⟨h2, heq2, hx2, hxvs⟩ :=
        evalExprs_avoids_aux ha hxa hxprog hes' h1 heq1 hx1
          (fun e he' => hxes e (List.mem_cons_of_mem _ he'))
      refine ⟨h2, heq2, hx2, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hxv
      · exact hxvs v hv'

private theorem evalCmd_avoids_aux {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {x : ℕ} (hxa : Resource.alloc x ∈ a) (hxprog : x ∉ prog.classIds) :
    ∀ {h₀ h' : Heap} {c : Cmd}, EvalCmd prog h₀ c h' →
      ∀ h, h₀ = h + a → x ∉ h.ids → x ∉ c.ids → ∃ h'', h' = h'' + a ∧ x ∉ h''.ids
  | _, _, _, .skip, h, hinit, hxh, _ => ⟨h, hinit, hxh⟩
  | _, _, _, .seq h1 h2, h, hinit, hxh, hxc => by
      simp only [Cmd.ids_seq, Finset.mem_union, not_or] at hxc
      obtain ⟨h1', heq1, hx1⟩ := evalCmd_avoids_aux ha hxa hxprog h1 h hinit hxh hxc.1
      exact evalCmd_avoids_aux ha hxa hxprog h2 h1' heq1 hx1 hxc.2
  | _, _, _, @EvalCmd.letIn _ _ _ _ y _ c v he hc', h, hinit, hxh, hxc => by
      simp only [Cmd.ids_letIn, Finset.mem_union, not_or] at hxc
      obtain ⟨h1', heq1, hx1, hxv⟩ := evalExpr_avoids_aux ha hxa hxprog he h hinit hxh hxc.1
      have hxsub : x ∉ (c.subst y v).ids := by
        simp only [Cmd.subst_eq_substEnv]
        apply not_mem_cmd_substEnv_ids _ hxc.2
        intro z w hz
        by_cases hzy : z = y
        · simp only [hzy, ↓reduceIte, Option.some.injEq] at hz
          subst hz; exact hxv
        · simp only [hzy, ↓reduceIte, reduceCtorEq] at hz
      exact evalCmd_avoids_aux ha hxa hxprog hc' h1' heq1 hx1 hxsub
  | _, _, _, @EvalCmd.update _ _ _ _ _ _ o f v v' he1 he2, h, hinit, hxh, hxc => by
      simp only [Cmd.ids_update, Finset.mem_union, not_or] at hxc
      obtain ⟨h1', heq1, hx1, hxo⟩ := evalExpr_avoids_aux ha hxa hxprog he1 h hinit hxh hxc.1
      obtain ⟨h2', heq2, hx2, hxv'⟩ := evalExpr_avoids_aux ha hxa hxprog he2 h1' heq1 hx1 hxc.2
      have hnot : Resource.field o f v ∉ a := fun hm => by
        obtain ⟨_, hc⟩ := ha _ hm; cases hc
      obtain ⟨h3, rfl, rfl⟩ := multiset_add_eq_add_singleton_of_not_mem hnot heq2.symm
      have hx3 : x ∉ h3.ids := (not_mem_heap_add_ids.mp hx2).1
      have hxf : x ∉ ({Resource.field o f v'} : Heap).ids := by
        rw [mem_heap_ids_iff]; rintro ⟨r, hr, hxr⟩
        simp only [Multiset.mem_singleton] at hr; subst hr
        simp only [Resource.ids_field, Finset.mem_union] at hxr
        exact hxr.elim hxo hxv'
      exact ⟨h3 + {Resource.field o f v'}, multiset_add_right_comm h3 a _,
        not_mem_heap_add_ids.mpr ⟨hx3, hxf⟩⟩
  | _, _, _, .deleteNull he, h, hinit, hxh, hxc => by
      obtain ⟨h1', heq1, hx1, _⟩ := evalExpr_avoids_aux ha hxa hxprog he h hinit hxh hxc
      exact ⟨h1', heq1, hx1⟩
  | _, _, _, @EvalCmd.deleteObj _ _ _ _ _ _ o' C hdc he hdtor, h, hinit, hxh, hxc => by
      obtain ⟨h1', heq1, hx1, hxo⟩ := evalExpr_avoids_aux ha hxa hxprog he h hinit hxh hxc
      have hnot : Resource.cted o' C ∉ a := fun hm => by
        obtain ⟨_, hc⟩ := ha _ hm; cases hc
      obtain ⟨h3, rfl, heq3⟩ := multiset_add_eq_add_singleton_of_not_mem hnot heq1.symm
      exact evalDtor_avoids_aux ha hxa hxprog hdtor h3 heq3
        (not_mem_heap_add_ids.mp hx1).1 (not_mem_downcast_ids hdc hxo)
  | _, _, _, @EvalCmd.staticDispatch _ _ _ _ _ _ _ _ _ _ md o vs
      hcls _ hmd _ he _ hargs _ hbody, h, hinit, hxh, hxc => by
      simp only [Cmd.ids_staticCall, Finset.mem_union, not_or] at hxc
      obtain ⟨h1', heq1, hx1, hxo⟩ := evalExpr_avoids_aux ha hxa hxprog he h hinit hxh hxc.1
      obtain ⟨h2', heq2, hx2, hxvs⟩ := evalExprs_avoids_aux ha hxa hxprog hargs h1' heq1 hx1
        (fun e he' h => hxc.2 ((mem_foldr_ids_iff Expr.ids _ x).mpr ⟨e, he', h⟩))
      have hxb : x ∉ (md.body.substThisArgs o md.params vs).ids := by
        simp only [Cmd.substThisArgs_eq_substEnv]
        exact not_mem_cmd_substEnv_ids (envOfList_val_no_id hxo hxvs)
          (not_mem_method_body_ids hxprog hcls hmd)
      exact evalCmd_avoids_aux ha hxa hxprog hbody h2' heq2 hx2 hxb
  | _, _, _, @EvalCmd.dynamicDispatch _ _ _ _ _ _ _ _ _ md _ o' vs
      hcls hmd _ he hargs _ _ hdc hbody, h, hinit, hxh, hxc => by
      simp only [Cmd.ids_dynamicCall, Finset.mem_union, not_or] at hxc
      obtain ⟨h1', heq1, hx1, hxo⟩ := evalExpr_avoids_aux ha hxa hxprog he h hinit hxh hxc.1
      obtain ⟨h2', heq2, hx2, hxvs⟩ := evalExprs_avoids_aux ha hxa hxprog hargs h1' heq1 hx1
        (fun e he' h => hxc.2 ((mem_foldr_ids_iff Expr.ids _ x).mpr ⟨e, he', h⟩))
      have hxb : x ∉ (md.body.substThisArgs o' md.params vs).ids := by
        simp only [Cmd.substThisArgs_eq_substEnv]
        exact not_mem_cmd_substEnv_ids (envOfList_val_no_id (not_mem_downcast_ids hdc hxo) hxvs)
          (not_mem_method_body_ids hxprog hcls hmd)
      exact evalCmd_avoids_aux ha hxa hxprog hbody h2' heq2 hx2 hxb

private theorem evalCtor_avoids_aux {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {x : ℕ} (hxa : Resource.alloc x ∈ a) (hxprog : x ∉ prog.classIds) :
    ∀ {h₀ h' : Heap} {o : ObjPtr} {C : ClassName} {args : List Expr},
      EvalCtor prog h₀ o C args h' →
      ∀ h, h₀ = h + a → x ∉ h.ids → x ∉ o.ids → (∀ e ∈ args, x ∉ e.ids) →
        ∃ h'', h' = h'' + a ∧ x ∉ h''.ids
  | _, _, o, C, _, @EvalCtor.construct _ _ _ hn _ _ _ _ cls vs
      hcls _ hargs _ hbases hbody, h, hinit, hxh, hxo, hxargs => by
      obtain ⟨h0', heq0, hx0, hxvs⟩ :=
        evalExprs_avoids_aux ha hxa hxprog hargs h hinit hxh hxargs
      obtain ⟨hn', heqn, hxn⟩ := evalCtorBases_avoids_aux ha hxa hxprog hbases h0' heq0 hx0 hxo hxvs
        (fun bi hbi e he => not_mem_ctor_baseInit_ids hxprog hcls hbi he)
      have hbodyEq :
          hn + fieldNullRes o cls.fields + dtype prog o C =
            (hn' + fieldNullRes o cls.fields + dtype prog o C) + a := by
        rw [heqn, multiset_add_right_comm hn' a, multiset_add_right_comm (hn' + _) a]
      have hxst : x ∉ (hn' + fieldNullRes o cls.fields + dtype prog o C).ids :=
        not_mem_heap_add_ids.mpr ⟨not_mem_heap_add_ids.mpr ⟨hxn, not_mem_fieldNullRes_ids hxo⟩,
          not_mem_dtype_ids hxo⟩
      have hxb : x ∉ (cls.ctor.body.substThisArgs o cls.ctor.params vs).ids := by
        simp only [Cmd.substThisArgs_eq_substEnv]
        exact not_mem_cmd_substEnv_ids (envOfList_val_no_id hxo hxvs)
          (not_mem_ctor_body_ids hxprog hcls)
      exact evalCmd_avoids_aux ha hxa hxprog hbody
        (hn' + fieldNullRes o cls.fields + dtype prog o C) hbodyEq hxst hxb

private theorem evalCtorBases_avoids_aux {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {x : ℕ} (hxa : Resource.alloc x ∈ a) (hxprog : x ∉ prog.classIds) :
    ∀ {o : ObjPtr} {xs : List VarName} {vs : List Val} {h₀ h' : Heap}
      {inits : List (ClassName × List Expr)},
      EvalCtorBases prog o xs vs h₀ inits h' →
      ∀ h, h₀ = h + a → x ∉ h.ids → x ∉ o.ids → (∀ v ∈ vs, x ∉ v.ids) →
        (∀ bi ∈ inits, ∀ e ∈ bi.2, x ∉ e.ids) → ∃ h'', h' = h'' + a ∧ x ∉ h''.ids
  | _, _, _, _, _, _, .nil, h, hinit, hxh, _, _, _ => ⟨h, hinit, hxh⟩
  | _, _, _, _, _, _, @EvalCtorBases.cons _ o xs vs _ _ _ B es _ hhead htail,
      h, hinit, hxh, hxo, hxvs, hxinits => by
      have hxes : ∀ e ∈ es.map (Expr.substThisArgs o xs vs), x ∉ e.ids := by
        intro e he
        rcases List.mem_map.mp he with ⟨e', he', rfl⟩
        exact not_mem_expr_substEnv_ids (envOfList_val_no_id hxo hxvs)
          (hxinits (B, es) List.mem_cons_self e' he')
      obtain ⟨h1', heq1, hx1⟩ :=
        evalCtor_avoids_aux ha hxa hxprog hhead h hinit hxh hxo hxes
      obtain ⟨h3, rfl, heq3⟩ :=
        multiset_add_eq_add_noalloc (dtype_no_alloc prog (.sub o B) B) ha heq1.symm
      exact evalCtorBases_avoids_aux ha hxa hxprog htail h3 heq3
        (not_mem_heap_add_ids.mp hx1).1 hxo hxvs
        (fun bi hbi => hxinits bi (List.mem_cons_of_mem _ hbi))

private theorem evalDtor_avoids_aux {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {x : ℕ} (hxa : Resource.alloc x ∈ a) (hxprog : x ∉ prog.classIds) :
    ∀ {h₀ h' : Heap} {o : ObjPtr} {C : ClassName}, EvalDtor prog h₀ o C h' →
      ∀ h, h₀ = h + a → x ∉ h.ids → x ∉ o.ids → ∃ h'', h' = h'' + a ∧ x ∉ h''.ids
  | _, _, o, C, @EvalDtor.destruct _ _ hn _ _ _ cls fvals
      hcls _ _ hbody hbases, h, hinit, hxh, hxo => by
      have hxb : x ∉ (cls.dtor.body.substThis o).ids := by
        apply not_mem_cmd_substEnv_ids _ (not_mem_dtor_body_ids hxprog hcls)
        intro y v hy
        by_cases hyx : y = varThis
        · simp only [hyx, ↓reduceIte, Option.some.injEq] at hy
          subst hy; exact hxo
        · simp only [hyx, ↓reduceIte, reduceCtorEq] at hy
      obtain ⟨h1', heq, hx1⟩ := evalCmd_avoids_aux ha hxa hxprog hbody h hinit hxh hxb
      have heq' : h1' + a = hn + (dtype prog o C + fieldRes o cls.fields fvals) := by
        rw [← heq, Multiset.add_assoc]
      obtain ⟨h3, rfl, heq3⟩ :=
        multiset_add_eq_add_noalloc (dtype_add_fieldRes_no_alloc prog o C cls.fields fvals) ha heq'
      exact evalDtorBases_avoids_aux ha hxa hxprog hbases h3 heq3
        (not_mem_heap_add_ids.mp hx1).1 hxo

private theorem evalDtorBases_avoids_aux {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {x : ℕ} (hxa : Resource.alloc x ∈ a) (hxprog : x ∉ prog.classIds) :
    ∀ {o : ObjPtr} {h₀ h' : Heap} {bs : List ClassName}, EvalDtorBases prog o h₀ bs h' →
      ∀ h, h₀ = h + a → x ∉ h.ids → x ∉ o.ids → ∃ h'', h' = h'' + a ∧ x ∉ h''.ids
  | _, _, _, _, .nil, h, hinit, hxh, _ => ⟨h, hinit, hxh⟩
  | _, _, _, _, @EvalDtorBases.cons _ o _ _ _ B _ hhead htail, h, hinit, hxh, hxo => by
      obtain ⟨h1', heq1, hx1⟩ := evalDtor_avoids_aux ha hxa hxprog hhead
        (h + dtype prog (.sub o B) B) (by rw [hinit, multiset_add_right_comm])
        (not_mem_heap_add_ids.mpr ⟨hxh, not_mem_dtype_ids hxo⟩) hxo
      exact evalDtorBases_avoids_aux ha hxa hxprog htail h1' heq1 hx1 hxo

end

/-- Stripping `a` (`IsAllocHeap a`) with `Resource.alloc x ∈ a` guarantees that `x` cannot appear
in the stripped post-heap `h''` or result value `v` when `x` is absent from `prog`, `h`, and `e`. -/
theorem evalExpr_stripAlloc_avoids {prog : Program} {a : Heap} (ha : IsAllocHeap a)
    {x : ℕ} (hxa : Resource.alloc x ∈ a) (hxprog : x ∉ prog.classIds)
    {h h' : Heap} {e : Expr} {v : Val} (he : EvalExpr prog (h + a) e h' v)
    (hxh : x ∉ h.ids) (hxe : x ∉ e.ids) :
    ∃ h'', h' = h'' + a ∧ EvalExpr prog h e h'' v ∧ x ∉ h''.ids ∧ x ∉ v.ids := by
  obtain ⟨h₁, heq₁, he₁⟩ := evalExpr_stripAlloc ha he
  obtain ⟨h₂, heq₂, hx₂, hxv⟩ := evalExpr_avoids_aux ha hxa hxprog he h rfl hxh hxe
  have hEq : h₁ = h₂ := heap_add_right_cancel (heq₁.symm.trans heq₂)
  subst hEq
  exact ⟨h₁, heq₁, he₁, hx₂, hxv⟩

/-! ### Constructor Equation API for `DivGoal.addHeap` -/

/-- Adding a heap to an expression `DivGoal`. -/
@[simp] theorem DivGoal.addHeap_expr (a h : Heap) (e : Expr) :
    (DivGoal.expr h e).addHeap a = .expr (h + a) e := rfl

/-- Adding a heap to a command `DivGoal`. -/
@[simp] theorem DivGoal.addHeap_cmd (a h : Heap) (c : Cmd) :
    (DivGoal.cmd h c).addHeap a = .cmd (h + a) c := rfl

/-- Adding a heap to a constructor `DivGoal`. -/
@[simp] theorem DivGoal.addHeap_ctor (a h : Heap) (o : ObjPtr) (C : ClassName)
    (args : List Expr) :
    (DivGoal.ctor h o C args).addHeap a = .ctor (h + a) o C args := rfl

/-- Adding a heap to a destructor `DivGoal`. -/
@[simp] theorem DivGoal.addHeap_dtor (a h : Heap) (o : ObjPtr) (C : ClassName) :
    (DivGoal.dtor h o C).addHeap a = .dtor (h + a) o C := rfl

end Papers.arxiv_2306_02073

end
