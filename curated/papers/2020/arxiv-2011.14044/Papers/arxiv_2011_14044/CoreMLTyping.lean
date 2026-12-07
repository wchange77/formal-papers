module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Lopes Soares, "A Deductive
   Verification Framework For Higher Order Programs", arXiv:2011.14044,
   https://arxiv.org/abs/2011.14044. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_14044.CoreML

/-!
# Core ML Free-Variable Soundness and Typing Metatheory

Proves free-variable deduplication and equivalence (`freeVarList_nodup`, `mem_freeVarList_iff`),
pattern-binding name agreement (`checkPattern_boundVarNames`), syntax-directed type checker
completeness (`inferTypeWith_eq_some_iff`, `inferType_eq_some_iff`), type uniqueness
(`hasTypeWith_unique`, `hasType_unique`), and free-variable scoping (`hasTypeWith_freeVar_bound`,
`hasType_freeVar_bound`) for `Papers.arxiv_2011_14044.CoreML`.

## Main results

* `Papers.arxiv_2011_14044.freeVarList_nodup`: Deduplicated free-variable list invariant.
* `Papers.arxiv_2011_14044.mem_freeVarList_iff`: Equivalence of `freeVarList` and `freeVars`.
* `Papers.arxiv_2011_14044.checkPattern_boundVarNames`: Pattern checker variable-name agreement.
* `Papers.arxiv_2011_14044.inferTypeWith_eq_some_iff`, `inferType_eq_some_iff`: Checker soundness
  and completeness.
* `Papers.arxiv_2011_14044.hasTypeWith_unique`, `hasType_unique`: Type uniqueness.
* `Papers.arxiv_2011_14044.hasTypeWith_freeVar_bound`, `hasType_freeVar_bound`: Free-variable
  scoping.
-/

public section

namespace Papers.arxiv_2011_14044

/-! ### Free-Variable List Correctness and Pattern-Binding Lemmas -/

/-- Membership characterization of iterated `Finset.erase` over a list of variable names. -/
theorem mem_foldr_finsetErase (ks : List String) (s : Finset String) (y : String) :
    y ∈ ks.foldr (fun k acc ↦ acc.erase k) s ↔ y ∈ s ∧ y ∉ ks := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldr_cons, Finset.mem_erase, List.mem_cons, not_or]
    rw [ih]
    tauto

private theorem mem_foldr_listEraseAll (ks xs : List String) (y : String) :
    y ∈ ks.foldr listEraseAll xs ↔ y ∈ xs ∧ y ∉ ks := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldr_cons, listEraseAll_eq, List.mem_filter, decide_eq_true_eq,
      List.mem_cons, not_or]
    rw [ih]
    tauto

private theorem nodup_listInsertUnique {x : String} {xs : List String} (h : xs.Nodup) :
    (listInsertUnique x xs).Nodup := by
  rw [listInsertUnique_eq]
  split_ifs with hx
  · exact h
  · exact List.nodup_cons.mpr ⟨hx, h⟩

private theorem mem_listInsertUnique {x y : String} {xs : List String} :
    y ∈ listInsertUnique x xs ↔ y = x ∨ y ∈ xs := by
  rw [listInsertUnique_eq]
  split_ifs with hx
  · constructor
    · intro hy; exact Or.inr hy
    · rintro (rfl | hy)
      · exact hx
      · exact hy
  · simp [List.mem_cons]

private theorem nodup_listUnionUnique {xs ys : List String} (hy : ys.Nodup) :
    (listUnionUnique xs ys).Nodup := by
  induction xs generalizing ys with
  | nil => simpa using hy
  | cons x xs ih =>
    simpa using nodup_listInsertUnique (ih hy)

private theorem mem_listUnionUnique {xs ys : List String} {z : String} :
    z ∈ listUnionUnique xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [listUnionUnique_cons, mem_listInsertUnique, List.mem_cons]
    rw [ih]
    tauto

private theorem nodup_listEraseAll {x : String} {xs : List String} (h : xs.Nodup) :
    (listEraseAll x xs).Nodup := by
  rw [listEraseAll_eq]
  exact h.filter _

private theorem mem_listEraseAll {x y : String} {xs : List String} :
    y ∈ listEraseAll x xs ↔ y ≠ x ∧ y ∈ xs := by
  simp [listEraseAll_eq, and_comm]

private theorem nodup_foldr_listEraseAll (ks xs : List String) (h : xs.Nodup) :
    (ks.foldr listEraseAll xs).Nodup := by
  induction ks with
  | nil => exact h
  | cons k ks ih => exact nodup_listEraseAll ih

private theorem freeVarList_nodup_aux :
    ∀ n : ℕ,
      (∀ e : Expr, sizeOf e ≤ n → (freeVarList e).Nodup) ∧
      (∀ es : List Expr, sizeOf es ≤ n → (freeVarListExprs es).Nodup) ∧
      (∀ fs : List (String × Expr), sizeOf fs ≤ n → (freeVarListFields fs).Nodup) ∧
      (∀ arms : List (Pattern × Expr), sizeOf arms ≤ n → (freeVarListArms arms).Nodup) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ihE : ∀ e : Expr, sizeOf e < n → (freeVarList e).Nodup :=
      fun e he ↦ (ih (sizeOf e) he).1 e (Nat.le_refl _)
    have ihL : ∀ es : List Expr, sizeOf es < n → (freeVarListExprs es).Nodup :=
      fun es hes ↦ (ih (sizeOf es) hes).2.1 es (Nat.le_refl _)
    have ihF : ∀ fs : List (String × Expr), sizeOf fs < n → (freeVarListFields fs).Nodup :=
      fun fs hfs ↦ (ih (sizeOf fs) hfs).2.2.1 fs (Nat.le_refl _)
    have ihA : ∀ arms : List (Pattern × Expr), sizeOf arms < n → (freeVarListArms arms).Nodup :=
      fun arms ha ↦ (ih (sizeOf arms) ha).2.2.2 arms (Nat.le_refl _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he
      cases e with
      | unit | nil _ | intLit _ | boolLit _ | floatLit _ => simp [freeVarList]
      | var _ => simp [freeVarList]
      | pair e₁ e₂ | binOp _ e₁ e₂ | cons e₁ e₂ | seq e₁ e₂ =>
        exact nodup_listUnionUnique (ihE e₂ (by simp at he; omega))
      | tuple es | adtCtor _ _ es => exact ihL es (by simp at he; omega)
      | record _ _ fs => exact ihF fs (by simp at he; omega)
      | proj e' _ => exact ihE e' (by simp at he; omega)
      | letIn x _ _ e₂ =>
        exact nodup_listUnionUnique (nodup_listEraseAll (ihE e₂ (by simp at he; omega)))
      | letRec fn _ _ _ _ rest =>
        exact nodup_listUnionUnique (nodup_listEraseAll (ihE rest (by simp at he; omega)))
      | matchList _ _ hx hxs cb =>
        exact nodup_listUnionUnique
          (nodup_listEraseAll (nodup_listEraseAll (ihE cb (by simp at he; omega))))
      | matchExpr _ arms => exact nodup_listUnionUnique (ihA arms (by simp at he; omega))
      | ite _ _ f => exact nodup_listUnionUnique (ihE f (by simp at he; omega))
      | lam x _ _ body => exact nodup_listEraseAll (ihE body (by simp at he; omega))
      | lamAnnot x _ _ _ body => exact nodup_listEraseAll (ihE body (by simp at he; omega))
      | app _ e₂ => exact nodup_listUnionUnique (ihE e₂ (by simp at he; omega))
    · intro es hes
      cases es with
      | nil => simp [freeVarListExprs]
      | cons _ es' => exact nodup_listUnionUnique (ihL es' (by simp at hes; omega))
    · intro fs hfs
      cases fs with
      | nil => simp [freeVarListFields]
      | cons f fs' =>
        rcases f with ⟨_, _⟩
        exact nodup_listUnionUnique (ihF fs' (by simp at hfs; omega))
    · intro arms ha
      cases arms with
      | nil => simp [freeVarListArms]
      | cons a arms' =>
        rcases a with ⟨_, _⟩
        exact nodup_listUnionUnique (ihA arms' (by simp at ha; omega))

/-- Every `freeVarList e` is duplicate-free. -/
theorem freeVarList_nodup (e : Expr) : (freeVarList e).Nodup :=
  (freeVarList_nodup_aux (sizeOf e)).1 e (Nat.le_refl _)

private theorem mem_freeVarList_iff_aux :
    ∀ n : ℕ,
      (∀ (e : Expr) (y : String), sizeOf e ≤ n → (y ∈ freeVarList e ↔ y ∈ freeVars e)) ∧
      (∀ (es : List Expr) (y : String), sizeOf es ≤ n →
        (y ∈ freeVarListExprs es ↔ y ∈ freeVarsList es)) ∧
      (∀ (fs : List (String × Expr)) (y : String), sizeOf fs ≤ n →
        (y ∈ freeVarListFields fs ↔ y ∈ freeVarsFields fs)) ∧
      (∀ (arms : List (Pattern × Expr)) (y : String), sizeOf arms ≤ n →
        (y ∈ freeVarListArms arms ↔ y ∈ freeVarsArms arms)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ihE : ∀ (e : Expr) (y : String), sizeOf e < n → (y ∈ freeVarList e ↔ y ∈ freeVars e) :=
      fun e y he ↦ (ih (sizeOf e) he).1 e y (Nat.le_refl _)
    have ihL : ∀ (es : List Expr) (y : String), sizeOf es < n →
        (y ∈ freeVarListExprs es ↔ y ∈ freeVarsList es) :=
      fun es y hes ↦ (ih (sizeOf es) hes).2.1 es y (Nat.le_refl _)
    have ihF : ∀ (fs : List (String × Expr)) (y : String), sizeOf fs < n →
        (y ∈ freeVarListFields fs ↔ y ∈ freeVarsFields fs) :=
      fun fs y hfs ↦ (ih (sizeOf fs) hfs).2.2.1 fs y (Nat.le_refl _)
    have ihA : ∀ (arms : List (Pattern × Expr)) (y : String), sizeOf arms < n →
        (y ∈ freeVarListArms arms ↔ y ∈ freeVarsArms arms) :=
      fun arms y ha ↦ (ih (sizeOf arms) ha).2.2.2 arms y (Nat.le_refl _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e y he
      cases e with
      | unit | nil _ | intLit _ | boolLit _ | floatLit _ => simp [freeVarList]
      | var x => simp [freeVarList]
      | pair e₁ e₂ | binOp _ e₁ e₂ | cons e₁ e₂ | seq e₁ e₂ =>
        simp only [freeVarList, mem_listUnionUnique, freeVars, Finset.mem_union]
        exact or_congr (ihE e₁ y (by simp at he; omega)) (ihE e₂ y (by simp at he; omega))
      | tuple es | adtCtor _ _ es => exact ihL es y (by simp at he; omega)
      | record _ _ fs => exact ihF fs y (by simp at he; omega)
      | proj e' _ => exact ihE e' y (by simp at he; omega)
      | letIn x _ e₁ e₂ =>
        simp only [freeVarList, mem_listUnionUnique, mem_listEraseAll, freeVars,
          Finset.mem_union, Finset.mem_erase]
        exact or_congr (ihE e₁ y (by simp at he; omega))
          (and_congr Iff.rfl (ihE e₂ y (by simp at he; omega)))
      | letRec fn x _ _ body rest =>
        simp only [freeVarList, mem_listUnionUnique, mem_listEraseAll, freeVars,
          Finset.mem_union, Finset.mem_erase]
        exact or_congr
          (and_congr Iff.rfl (and_congr Iff.rfl (ihE body y (by simp at he; omega))))
          (and_congr Iff.rfl (ihE rest y (by simp at he; omega)))
      | matchList s nb hx hxs cb =>
        simp only [freeVarList, mem_listUnionUnique, mem_listEraseAll, freeVars,
          Finset.mem_union, Finset.mem_erase]
        exact or_congr
          (or_congr (ihE s y (by simp at he; omega)) (ihE nb y (by simp at he; omega)))
          (and_congr Iff.rfl (and_congr Iff.rfl (ihE cb y (by simp at he; omega))))
      | matchExpr scrut arms =>
        simp only [freeVarList, mem_listUnionUnique, freeVars, Finset.mem_union]
        exact or_congr (ihE scrut y (by simp at he; omega)) (ihA arms y (by simp at he; omega))
      | ite c t f =>
        simp only [freeVarList, mem_listUnionUnique, freeVars, Finset.mem_union]
        exact or_congr
          (or_congr (ihE c y (by simp at he; omega)) (ihE t y (by simp at he; omega)))
          (ihE f y (by simp at he; omega))
      | lam x _ _ body =>
        simp only [freeVarList, mem_listEraseAll, freeVars, Finset.mem_erase]
        exact and_congr Iff.rfl (ihE body y (by simp at he; omega))
      | lamAnnot x _ _ _ body =>
        simp only [freeVarList, mem_listEraseAll, freeVars, Finset.mem_erase]
        exact and_congr Iff.rfl (ihE body y (by simp at he; omega))
      | app e₁ e₂ =>
        simp only [freeVarList, mem_listUnionUnique, freeVars, Finset.mem_union]
        exact or_congr (ihE e₁ y (by simp at he; omega)) (ihE e₂ y (by simp at he; omega))
    · intro es y hes
      cases es with
      | nil => simp [freeVarListExprs]
      | cons e es' =>
        simp only [freeVarListExprs, mem_listUnionUnique, freeVarsList, Finset.mem_union]
        exact or_congr (ihE e y (by simp at hes; omega)) (ihL es' y (by simp at hes; omega))
    · intro fs y hfs
      cases fs with
      | nil => simp [freeVarListFields]
      | cons f fs' =>
        rcases f with ⟨_, e⟩
        simp only [freeVarListFields, mem_listUnionUnique, freeVarsFields, Finset.mem_union]
        exact or_congr (ihE e y (by simp at hfs; omega)) (ihF fs' y (by simp at hfs; omega))
    · intro arms y ha
      cases arms with
      | nil => simp [freeVarListArms]
      | cons a arms' =>
        rcases a with ⟨p, rhs⟩
        simp only [freeVarListArms, mem_listUnionUnique, mem_foldr_listEraseAll,
          freeVarsArms, Finset.mem_union, mem_foldr_finsetErase]
        exact or_congr (and_congr (ihE rhs y (by simp at ha; omega)) Iff.rfl)
          (ihA arms' y (by simp at ha; omega))

/-- Membership in `freeVarList e` coincides exactly with membership in `freeVars e`. -/
theorem mem_freeVarList_iff (e : Expr) (y : String) :
    y ∈ freeVarList e ↔ y ∈ freeVars e :=
  (mem_freeVarList_iff_aux (sizeOf e)).1 e y (Nat.le_refl _)

private theorem checkPattern_boundVarNames_aux :
    ∀ n : ℕ,
      (∀ (Δ : TypeEnv) (p : Pattern) (τ : Ty) (binds : List (String × Ty)),
        sizeOf p ≤ n → checkPattern Δ p τ = some binds →
        binds.map Prod.fst = p.boundVarNames) ∧
      (∀ (Δ : TypeEnv) (ps : List Pattern) (τs : List Ty) (binds : List (String × Ty)),
        sizeOf ps ≤ n → checkPatternList Δ ps τs = some binds →
        binds.map Prod.fst = (ps.flatMap Pattern.boundVars).map Prod.fst) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ihP : ∀ Δ p τ binds, sizeOf p < n →
        checkPattern Δ p τ = some binds → binds.map Prod.fst = p.boundVarNames :=
      fun Δ p τ binds hp hchk ↦ (ih (sizeOf p) hp).1 Δ p τ binds (Nat.le_refl _) hchk
    have ihL : ∀ Δ ps τs binds, sizeOf ps < n →
        checkPatternList Δ ps τs = some binds →
        binds.map Prod.fst = (ps.flatMap Pattern.boundVars).map Prod.fst :=
      fun Δ ps τs binds hps hchk ↦ (ih (sizeOf ps) hps).2 Δ ps τs binds (Nat.le_refl _) hchk
    refine ⟨?_, ?_⟩
    · intro Δ p τ binds hp hchk
      cases p with
      | unit =>
        cases τ <;> simp only [checkPattern] at hchk <;> cases hchk
        simp
      | wildcard =>
        simp only [checkPattern] at hchk; cases hchk
        simp
      | var x τ' =>
        simp only [checkPattern] at hchk
        split_ifs at hchk
        simp only [Option.some.injEq] at hchk; subst hchk
        simp
      | intLit _ =>
        cases τ <;> simp only [checkPattern] at hchk <;> cases hchk
        simp
      | boolLit _ =>
        cases τ <;> simp only [checkPattern] at hchk <;> cases hchk
        simp
      | floatLit _ =>
        cases τ <;> simp only [checkPattern] at hchk <;> cases hchk
        simp
      | nil =>
        cases τ <;> simp only [checkPattern] at hchk <;> cases hchk
        simp
      | cons p₁ p₂ =>
        cases τ with
        | list τElem =>
          simp only [checkPattern] at hchk
          cases h₁ : checkPattern Δ p₁ τElem with
          | none => rw [h₁] at hchk; simp at hchk
          | some b₁ =>
            cases h₂ : checkPattern Δ p₂ (.list τElem) with
            | none => rw [h₁, h₂] at hchk; simp at hchk
            | some b₂ =>
              rw [h₁, h₂] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
              have e₁ := ihP Δ p₁ τElem b₁ (by simp at hp; omega) h₁
              have e₂ := ihP Δ p₂ (.list τElem) b₂ (by simp at hp; omega) h₂
              simpa [List.map_append] using congrArg₂ (· ++ ·) e₁ e₂
        | _ => simp [checkPattern] at hchk
      | tuple ps =>
        cases τ with
        | tuple τs =>
          have eL := ihL Δ ps τs binds (by simp at hp; omega) hchk
          simpa using eL
        | prod τ₁ τ₂ =>
          cases ps with
          | nil => simp [checkPattern] at hchk
          | cons p₁ r₁ =>
            cases r₁ with
            | nil => simp [checkPattern] at hchk
            | cons p₂ r₂ =>
              cases r₂ with
              | cons _ _ => simp [checkPattern] at hchk
              | nil =>
                simp only [checkPattern] at hchk
                cases h₁ : checkPattern Δ p₁ τ₁ with
                | none => rw [h₁] at hchk; simp at hchk
                | some b₁ =>
                  cases h₂ : checkPattern Δ p₂ τ₂ with
                  | none => rw [h₁, h₂] at hchk; simp at hchk
                  | some b₂ =>
                    rw [h₁, h₂] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
                    have e₁ := ihP Δ p₁ τ₁ b₁ (by simp at hp; omega) h₁
                    have e₂ := ihP Δ p₂ τ₂ b₂ (by simp at hp; omega) h₂
                    rw [Pattern.boundVarNames_def] at e₁ e₂
                    simpa [List.map_append] using congrArg₂ (· ++ ·) e₁ e₂
        | _ =>
          cases ps with
          | nil => simp [checkPattern] at hchk
          | cons _ r => cases r with | nil => simp [checkPattern] at hchk | cons _ r₂ =>
            cases r₂ <;> simp [checkPattern] at hchk
      | ctor c tyArgs ps =>
        cases τ with
        | named tyName argTys =>
          simp only [checkPattern] at hchk
          split_ifs at hchk
          cases hlk : assocLookup Δ.ctors c with
          | none => rw [hlk] at hchk; simp at hchk
          | some val =>
            rcases val with ⟨params, declTyName, fieldTys⟩
            rw [hlk] at hchk; dsimp only at hchk
            split_ifs at hchk
            have eL := ihL Δ ps _ binds (by simp at hp; omega) hchk
            simpa using eL
        | _ => simp [checkPattern] at hchk
    · intro Δ ps τs binds hps hchk
      cases ps with
      | nil =>
        cases τs <;> simp only [checkPatternList] at hchk <;> cases hchk
        simp
      | cons p ps' =>
        cases τs with
        | nil => simp [checkPatternList] at hchk
        | cons τ τs' =>
          simp only [checkPatternList] at hchk
          cases h₁ : checkPattern Δ p τ with
          | none => rw [h₁] at hchk; simp at hchk
          | some b₁ =>
            cases h₂ : checkPatternList Δ ps' τs' with
            | none => rw [h₁, h₂] at hchk; simp at hchk
            | some b₂ =>
              rw [h₁, h₂] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
              have e₁ := ihP Δ p τ b₁ (by simp at hps; omega) h₁
              have e₂ := ihL Δ ps' τs' b₂ (by simp at hps; omega) h₂
              rw [Pattern.boundVarNames_def] at e₁
              simp only [List.flatMap_cons, List.map_append]
              exact congrArg₂ (· ++ ·) e₁ e₂

/-- Variable names bound by `checkPattern` match `p.boundVarNames`. -/
theorem checkPattern_boundVarNames {Δ : TypeEnv} {p : Pattern} {τ : Ty}
    {binds : List (String × Ty)} (h : checkPattern Δ p τ = some binds) :
    binds.map Prod.fst = p.boundVarNames :=
  (checkPattern_boundVarNames_aux (sizeOf p)).1 Δ p τ binds (Nat.le_refl _) h

/-- Pointwise free-variable set equality for record fields. -/
theorem freeVarsFields_eq_list (fs : List (String × Expr)) :
    freeVarsFields fs = freeVarsList (fs.map Prod.snd) := by
  induction fs with
  | nil => simp
  | cons f fs ih => rcases f with ⟨_, e⟩; simp [ih]

/-- Pushing bindings whose names exclude `x` preserves `Γ.top x`. -/
theorem top_pushMany_of_notMem :
    ∀ (ts : List (String × Ty)) (Γ : VarTypeEnv) (x : String),
      x ∉ ts.map Prod.fst → (Γ.pushMany ts).top x = Γ.top x
  | [], _, _, _ => rfl
  | (y, τ) :: ts, Γ, x, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    simp only [VarTypeEnv.pushMany]
    rw [top_pushMany_of_notMem ts (Γ.push y τ) x hx.2, VarTypeEnv.top_push_ne _ _ hx.1]

/-! ### Checker Completeness, Type Uniqueness, and Free-Variable Scoping -/

/-- Equivalence between `inferTypeFields` and `inferTypeList` over projected field expressions. -/
theorem inferTypeFields_eq_inferTypeList (Δ : TypeEnv) (Γ : VarTypeEnv)
    (fs : List (String × Expr)) :
    inferTypeFields Δ Γ fs = inferTypeList Δ Γ (fs.map Prod.snd) := by
  induction fs with
  | nil => simp [inferTypeFields, inferTypeList]
  | cons f fs ih => rcases f with ⟨_, e⟩; simp [inferTypeFields, inferTypeList, ih]

private theorem inferTypeWith_eq_some_iff_aux :
    ∀ n : ℕ,
      (∀ (Δ : TypeEnv) (Γ : VarTypeEnv) (e : Expr) (τ : Ty), sizeOf e ≤ n →
        (inferTypeWith Δ Γ e = some τ ↔ HasTypeWith Δ Γ e τ)) ∧
      (∀ (Δ : TypeEnv) (Γ : VarTypeEnv) (es : List Expr) (τs : List Ty), sizeOf es ≤ n →
        (inferTypeList Δ Γ es = some τs ↔ HasTypeList Δ Γ es τs)) ∧
      (∀ (Δ : TypeEnv) (Γ : VarTypeEnv) (arms : List (Pattern × Expr)) (τScr τ : Ty),
        sizeOf arms ≤ n →
        (inferTypeArms Δ Γ arms τScr = some (some τ) ↔
          arms ≠ [] ∧ HasTypeArms Δ Γ arms τScr τ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ihE : ∀ Δ Γ e τ, sizeOf e < n →
        (inferTypeWith Δ Γ e = some τ ↔ HasTypeWith Δ Γ e τ) :=
      fun Δ Γ e τ he ↦ (ih (sizeOf e) he).1 Δ Γ e τ (Nat.le_refl _)
    have ihL : ∀ Δ Γ es τs, sizeOf es < n →
        (inferTypeList Δ Γ es = some τs ↔ HasTypeList Δ Γ es τs) :=
      fun Δ Γ es τs hes ↦ (ih (sizeOf es) hes).2.1 Δ Γ es τs (Nat.le_refl _)
    have ihA : ∀ Δ Γ arms τScr τ, sizeOf arms < n →
        (inferTypeArms Δ Γ arms τScr = some (some τ) ↔
          arms ≠ [] ∧ HasTypeArms Δ Γ arms τScr τ) :=
      fun Δ Γ arms τScr τ ha ↦ (ih (sizeOf arms) ha).2.2 Δ Γ arms τScr τ (Nat.le_refl _)
    refine ⟨?_, ?_, ?_⟩
    · intro Δ Γ e τ he
      cases e with
      | unit =>
        constructor
        · intro h; simp only [inferTypeWith, Option.some.injEq] at h; subst h; exact .unit Γ
        · intro h; cases h; rfl
      | var x =>
        constructor
        · intro h; exact .var h
        · intro h; cases h with | var htop => exact htop
      | nil τe =>
        constructor
        · intro h; simp only [inferTypeWith, Option.some.injEq] at h; subst h; exact .nil Γ τe
        · intro h; cases h; rfl
      | intLit m =>
        constructor
        · intro h; simp only [inferTypeWith, Option.some.injEq] at h; subst h; exact .intLit Γ m
        · intro h; cases h; rfl
      | boolLit b =>
        constructor
        · intro h; simp only [inferTypeWith, Option.some.injEq] at h; subst h; exact .boolLit Γ b
        · intro h; cases h; rfl
      | floatLit q =>
        constructor
        · intro h; simp only [inferTypeWith, Option.some.injEq] at h; subst h; exact .floatLit Γ q
        · intro h; cases h; rfl
      | pair e₁ e₂ =>
        constructor
        · intro h
          unfold inferTypeWith at h
          cases h₁ : inferTypeWith Δ Γ e₁ with
          | none => rw [h₁] at h; simp at h
          | some τ₁ =>
            cases h₂ : inferTypeWith Δ Γ e₂ with
            | none => rw [h₁, h₂] at h; simp at h
            | some τ₂ =>
              rw [h₁, h₂] at h; simp only [Option.some.injEq] at h; subst h
              exact .pair ((ihE Δ Γ e₁ τ₁ (by simp_all; omega)).mp h₁)
                ((ihE Δ Γ e₂ τ₂ (by simp_all; omega)).mp h₂)
        · intro h; cases h with
          | pair h₁ h₂ =>
            simp [inferTypeWith, (ihE Δ Γ e₁ _ (by simp_all; omega)).mpr h₁,
              (ihE Δ Γ e₂ _ (by simp_all; omega)).mpr h₂]
      | tuple es =>
        constructor
        · intro h
          simp only [inferTypeWith, Option.map_eq_some_iff] at h
          rcases h with ⟨τs, hes, rfl⟩
          exact .tuple ((ihL Δ Γ es τs (by simp_all; omega)).mp hes)
        · intro h; cases h with
          | tuple hes => simp [inferTypeWith, (ihL Δ Γ es _ (by simp_all; omega)).mpr hes]
      | adtCtor c tyArgs es =>
        constructor
        · intro h
          unfold inferTypeWith at h; dsimp only at h
          cases ha : assocLookup Δ.ctors c with
          | none => rw [ha] at h; simp at h
          | some val =>
            rcases val with ⟨params, tyName, fieldTys⟩
            rw [ha] at h; dsimp only at h
            split_ifs at h with hlen
            rw [List.length_map] at hlen
            cases hl : inferTypeList Δ Γ es with
            | none => rw [hl] at h; simp at h
            | some argTys =>
              rw [hl] at h; dsimp only at h
              split_ifs at h with harg
              subst harg
              simp only [Option.some.injEq] at h; subst h
              exact .adtCtor ha hlen ((ihL Δ Γ es _ (by simp_all; omega)).mp hl)
        · intro h; cases h with
          | adtCtor hlk hlen hes =>
            simp [inferTypeWith, hlk, hlen, (ihL Δ Γ es _ (by simp_all; omega)).mpr hes]
      | record tyName tyArgs fields =>
        have hsz : sizeOf (fields.map Prod.snd) < n := by
          have hle : sizeOf (fields.map Prod.snd) ≤ sizeOf fields := by
            clear he; induction fields with
            | nil => simp
            | cons f fs ihf => rcases f with ⟨_, _⟩; simp at ihf ⊢; omega
          simp at he; omega
        constructor
        · intro h
          unfold inferTypeWith at h; dsimp only at h
          rw [inferTypeFields_eq_inferTypeList] at h
          cases ha : assocLookup Δ.records tyName with
          | none => rw [ha] at h; simp at h
          | some val =>
            rcases val with ⟨params, declFields⟩
            rw [ha] at h; dsimp only at h
            split_ifs at h with hcond
            rcases hcond with ⟨hlen, hnames⟩
            rw [List.length_map] at hlen
            cases hl : inferTypeList Δ Γ (fields.map Prod.snd) with
            | none => rw [hl] at h; simp at h
            | some argTys =>
              rw [hl] at h; dsimp only at h
              split_ifs at h with harg
              subst harg
              simp only [Option.some.injEq] at h; subst h
              exact .record ha hlen hnames ((ihL Δ Γ _ _ hsz).mp hl)
        · intro h; cases h with
          | record hlk hlen hnames hes =>
            simp [inferTypeWith, inferTypeFields_eq_inferTypeList, hlk, hlen, hnames,
              (ihL Δ Γ _ _ hsz).mpr hes]
      | proj e₀ field =>
        constructor
        · intro h
          unfold inferTypeWith at h
          cases he₀ : inferTypeWith Δ Γ e₀ with
          | none => rw [he₀] at h; simp at h
          | some τ₀ =>
            cases τ₀ with
            | named tyName tyArgs =>
              rw [he₀] at h; dsimp only at h
              cases ha : assocLookup Δ.records tyName with
              | none => rw [ha] at h; simp at h
              | some val =>
                rcases val with ⟨params, declFields⟩
                rw [ha] at h; dsimp only at h
                split_ifs at h with hlen
                cases hf : assocLookup declFields field with
                | none => rw [hf] at h; simp at h
                | some fieldTy =>
                  rw [hf] at h; simp only [Option.some.injEq] at h; subst h
                  exact .proj ((ihE Δ Γ e₀ _ (by simp_all; omega)).mp he₀) ha hlen hf
            | _ => rw [he₀] at h; simp at h
        · intro h; cases h with
          | proj he₀ hlk hlen hfld =>
            simp [inferTypeWith, (ihE Δ Γ e₀ _ (by simp_all; omega)).mpr he₀, hlk, hlen, hfld]
      | binOp op e₁ e₂ =>
        constructor
        · intro h
          unfold inferTypeWith at h
          cases h₁ : inferTypeWith Δ Γ e₁ with
          | none => rw [h₁] at h; simp at h
          | some τ₁ =>
            cases h₂ : inferTypeWith Δ Γ e₂ with
            | none => rw [h₁, h₂] at h; simp at h
            | some τ₂ =>
              rw [h₁, h₂] at h; dsimp only at h
              split_ifs at h with hcond
              rcases hcond with ⟨rfl, rfl⟩
              simp only [Option.some.injEq] at h; subst h
              exact .binOp ((ihE Δ Γ e₁ _ (by simp_all; omega)).mp h₁)
                ((ihE Δ Γ e₂ _ (by simp_all; omega)).mp h₂)
        · intro h; cases h with
          | binOp h₁ h₂ =>
            simp [inferTypeWith, (ihE Δ Γ e₁ _ (by simp_all; omega)).mpr h₁,
              (ihE Δ Γ e₂ _ (by simp_all; omega)).mpr h₂]
      | cons e₁ e₂ =>
        constructor
        · intro h
          unfold inferTypeWith at h
          cases h₁ : inferTypeWith Δ Γ e₁ with
          | none => rw [h₁] at h; simp at h
          | some τ₁ =>
            cases h₂ : inferTypeWith Δ Γ e₂ with
            | none => rw [h₁, h₂] at h; simp at h
            | some τ₂ =>
              rw [h₁, h₂] at h; dsimp only at h
              split_ifs at h with hcond; subst hcond
              simp only [Option.some.injEq] at h; subst h
              exact .cons ((ihE Δ Γ e₁ _ (by simp_all; omega)).mp h₁)
                ((ihE Δ Γ e₂ _ (by simp_all; omega)).mp h₂)
        · intro h; cases h with
          | cons h₁ h₂ =>
            simp [inferTypeWith, (ihE Δ Γ e₁ _ (by simp_all; omega)).mpr h₁,
              (ihE Δ Γ e₂ _ (by simp_all; omega)).mpr h₂]
      | seq e₁ e₂ =>
        constructor
        · intro h
          unfold inferTypeWith at h
          cases h₁ : inferTypeWith Δ Γ e₁ with
          | none => rw [h₁] at h; simp at h
          | some _ =>
            rw [h₁] at h
            exact .seq ((ihE Δ Γ e₁ _ (by simp_all; omega)).mp h₁)
              ((ihE Δ Γ e₂ _ (by simp_all; omega)).mp h)
        · intro h; cases h with
          | seq h₁ h₂ =>
            simp [inferTypeWith, (ihE Δ Γ e₁ _ (by simp_all; omega)).mpr h₁,
              (ihE Δ Γ e₂ _ (by simp_all; omega)).mpr h₂]
      | letIn x τ₁ e₁ e₂ =>
        constructor
        · intro h
          unfold inferTypeWith at h; dsimp only at h
          cases h₁ : inferTypeWith Δ Γ e₁ with
          | none => rw [h₁] at h; simp at h
          | some _ =>
            rw [h₁] at h; dsimp only at h
            split_ifs at h with hcond; subst hcond
            exact .letIn ((ihE Δ Γ e₁ _ (by simp_all; omega)).mp h₁)
              ((ihE Δ _ e₂ _ (by simp_all; omega)).mp h)
        · intro h; cases h with
          | letIn h₁ h₂ =>
            simp [inferTypeWith, (ihE Δ Γ e₁ _ (by simp_all; omega)).mpr h₁,
              (ihE Δ _ e₂ _ (by simp_all; omega)).mpr h₂]
      | letRec fn x τ₁ τ₂ body rest =>
        constructor
        · intro h
          unfold inferTypeWith at h; dsimp only at h
          cases hb : inferTypeWith Δ ((Γ.push fn (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))).push x
              (Δ.resolveTy τ₁)) body with
          | none => rw [hb] at h; simp at h
          | some _ =>
            rw [hb] at h; dsimp only at h
            split_ifs at h with hcond; subst hcond
            exact .letRec ((ihE Δ _ body _ (by simp_all; omega)).mp hb)
              ((ihE Δ _ rest _ (by simp_all; omega)).mp h)
        · intro h; cases h with
          | letRec hb hr =>
            simp [inferTypeWith, (ihE Δ _ body _ (by simp_all; omega)).mpr hb,
              (ihE Δ _ rest _ (by simp_all; omega)).mpr hr]
      | matchList s nb hx hxs cb =>
        constructor
        · intro h
          unfold inferTypeWith at h
          cases hs : inferTypeWith Δ Γ s with
          | none => rw [hs] at h; simp at h
          | some τs =>
            cases τs with
            | list τElem =>
              rw [hs] at h; dsimp only at h
              cases hn : inferTypeWith Δ Γ nb with
              | none => rw [hn] at h; simp at h
              | some τn =>
                cases hc : inferTypeWith Δ ((Γ.push hx τElem).push hxs (.list τElem)) cb with
                | none => rw [hn, hc] at h; simp at h
                | some τc =>
                  rw [hn, hc] at h; dsimp only at h
                  split_ifs at h with hcond; subst hcond
                  simp only [Option.some.injEq] at h; subst h
                  exact .matchList ((ihE Δ Γ s _ (by simp_all; omega)).mp hs)
                    ((ihE Δ Γ nb _ (by simp_all; omega)).mp hn)
                    ((ihE Δ _ cb _ (by simp_all; omega)).mp hc)
            | _ => rw [hs] at h; simp at h
        · intro h; cases h with
          | matchList hs hn hc =>
            simp [inferTypeWith, (ihE Δ Γ s _ (by simp_all; omega)).mpr hs,
              (ihE Δ Γ nb _ (by simp_all; omega)).mpr hn,
              (ihE Δ _ cb _ (by simp_all; omega)).mpr hc]
      | matchExpr scrut arms =>
        constructor
        · intro h
          unfold inferTypeWith at h
          cases hs : inferTypeWith Δ Γ scrut with
          | none => rw [hs] at h; simp at h
          | some τScr =>
            cases arms with
            | nil => rw [hs] at h; simp at h
            | cons arm rest =>
              rw [hs] at h; dsimp only at h
              cases ha : inferTypeArms Δ Γ (arm :: rest) τScr with
              | none => rw [ha] at h; simp at h
              | some opt =>
                cases opt with
                | none => rw [ha] at h; simp at h
                | some τRes =>
                  rw [ha] at h; simp only [Option.some.injEq] at h; subst h
                  rcases (ihA Δ Γ (arm :: rest) τScr τRes (by simp_all; omega)).mp ha with
                    ⟨hne, harms⟩
                  exact .matchExpr ((ihE Δ Γ scrut _ (by simp_all; omega)).mp hs) hne harms
        · intro h; cases h with
          | @matchExpr _ _ _ τScr _ hs hne harms =>
            cases arms with
            | nil => exact absurd rfl hne
            | cons arm rest =>
              have ha := (ihA Δ Γ (arm :: rest) τScr τ (by simp_all; omega)).mpr ⟨hne, harms⟩
              simp [inferTypeWith, (ihE Δ Γ scrut _ (by simp_all; omega)).mpr hs, ha]
      | ite c t f =>
        constructor
        · intro h
          unfold inferTypeWith at h
          cases hc : inferTypeWith Δ Γ c with
          | none => rw [hc] at h; simp at h
          | some τc =>
            cases τc with
            | bool =>
              rw [hc] at h
              cases ht : inferTypeWith Δ Γ t with
              | none => rw [ht] at h; simp at h
              | some τt =>
                cases hf : inferTypeWith Δ Γ f with
                | none => rw [ht, hf] at h; simp at h
                | some τf =>
                  rw [ht, hf] at h; dsimp only at h
                  split_ifs at h with hcond; subst hcond
                  simp only [Option.some.injEq] at h; subst h
                  exact .ite ((ihE Δ Γ c _ (by simp_all; omega)).mp hc)
                    ((ihE Δ Γ t _ (by simp_all; omega)).mp ht)
                    ((ihE Δ Γ f _ (by simp_all; omega)).mp hf)
            | _ => rw [hc] at h; simp at h
        · intro h; cases h with
          | ite hc ht hf =>
            simp [inferTypeWith, (ihE Δ Γ c _ (by simp_all; omega)).mpr hc,
              (ihE Δ Γ t _ (by simp_all; omega)).mpr ht,
              (ihE Δ Γ f _ (by simp_all; omega)).mpr hf]
      | lam x τ₁ τ₂ body =>
        constructor
        · intro h
          unfold inferTypeWith at h; dsimp only at h
          cases hb : inferTypeWith Δ (Γ.push x (Δ.resolveTy τ₁)) body with
          | none => rw [hb] at h; simp at h
          | some _ =>
            rw [hb] at h; dsimp only at h
            split_ifs at h with hcond; subst hcond
            simp only [Option.some.injEq] at h; subst h
            exact .lam ((ihE Δ _ body _ (by simp_all; omega)).mp hb)
        · intro h; cases h with
          | lam hb => simp [inferTypeWith, (ihE Δ _ body _ (by simp_all; omega)).mpr hb]
      | lamAnnot x τ₁ τ₂ sp body =>
        constructor
        · intro h
          unfold inferTypeWith at h; dsimp only at h
          cases hb : inferTypeWith Δ (Γ.push x (Δ.resolveTy τ₁)) body with
          | none => rw [hb] at h; simp at h
          | some _ =>
            rw [hb] at h; dsimp only at h
            split_ifs at h with hcond; subst hcond
            simp only [Option.some.injEq] at h; subst h
            exact .lamAnnot ((ihE Δ _ body _ (by simp_all; omega)).mp hb)
        · intro h; cases h with
          | lamAnnot hb => simp [inferTypeWith, (ihE Δ _ body _ (by simp_all; omega)).mpr hb]
      | app e₁ e₂ =>
        constructor
        · intro h
          unfold inferTypeWith at h
          cases h₁ : inferTypeWith Δ Γ e₁ with
          | none => rw [h₁] at h; simp at h
          | some τf =>
            cases τf with
            | arrow τ₁ τ₂ =>
              rw [h₁] at h
              cases h₂ : inferTypeWith Δ Γ e₂ with
              | none => rw [h₂] at h; simp at h
              | some _ =>
                rw [h₂] at h; dsimp only at h
                split_ifs at h with hcond; subst hcond
                simp only [Option.some.injEq] at h; subst h
                exact .app ((ihE Δ Γ e₁ _ (by simp_all; omega)).mp h₁)
                  ((ihE Δ Γ e₂ _ (by simp_all; omega)).mp h₂)
            | _ => rw [h₁] at h; simp at h
        · intro h; cases h with
          | app h₁ h₂ =>
            simp [inferTypeWith, (ihE Δ Γ e₁ _ (by simp_all; omega)).mpr h₁,
              (ihE Δ Γ e₂ _ (by simp_all; omega)).mpr h₂]
    · intro Δ Γ es τs hes
      cases es with
      | nil =>
        constructor
        · intro h; simp only [inferTypeList, Option.some.injEq] at h; subst h; exact .nil Γ
        · intro h; cases h; rfl
      | cons e es =>
        constructor
        · intro h
          unfold inferTypeList at h
          cases h₁ : inferTypeWith Δ Γ e with
          | none => rw [h₁] at h; simp at h
          | some _ =>
            cases h₂ : inferTypeList Δ Γ es with
            | none => rw [h₁, h₂] at h; simp at h
            | some _ =>
              rw [h₁, h₂] at h; simp only [Option.some.injEq] at h; subst h
              exact .cons ((ihE Δ Γ e _ (by simp_all; omega)).mp h₁)
                ((ihL Δ Γ es _ (by simp_all; omega)).mp h₂)
        · intro h; cases h with
          | cons he hes' =>
            simp [inferTypeList, (ihE Δ Γ e _ (by simp_all; omega)).mpr he,
              (ihL Δ Γ es _ (by simp_all; omega)).mpr hes']
    · intro Δ Γ arms τScr τ ha
      cases arms with
      | nil =>
        constructor
        · intro h; simp [inferTypeArms] at h
        · rintro ⟨hne, _⟩; exact absurd rfl hne
      | cons arm rest =>
        rcases arm with ⟨p, rhs⟩
        constructor
        · intro h
          unfold inferTypeArms at h
          cases hp : checkPattern Δ p τScr with
          | none => rw [hp] at h; simp at h
          | some binds =>
            rw [hp] at h; dsimp only at h
            cases hr : inferTypeWith Δ (Γ.pushMany binds) rhs with
            | none => rw [hr] at h; simp at h
            | some τr =>
              cases ha' : inferTypeArms Δ Γ rest τScr with
              | none => rw [hr, ha'] at h; simp at h
              | some opt =>
                rw [hr, ha'] at h
                cases opt with
                | none =>
                  cases rest with
                  | nil =>
                    simp only [Option.some.injEq] at h; subst h
                    exact ⟨by simp, .cons hp ((ihE Δ _ rhs _ (by simp_all; omega)).mp hr)
                      (.nil _ _ _)⟩
                  | cons a as =>
                    simp only [inferTypeArms] at ha'
                    cases hc : checkPattern Δ a.1 τScr with
                    | none => rw [hc] at ha'; simp at ha'
                    | some bs =>
                      rw [hc] at ha'; dsimp only at ha'
                      cases hi : inferTypeWith Δ (Γ.pushMany bs) a.2 with
                      | none => rw [hi] at ha'; simp at ha'
                      | some τa =>
                        cases hrest : inferTypeArms Δ Γ as τScr with
                        | none => rw [hi, hrest] at ha'; simp at ha'
                        | some opta =>
                          rw [hi, hrest] at ha'
                          cases opta with
                          | none => simp at ha'
                          | some _ => dsimp only at ha'; split_ifs at ha'; simp at ha'
                | some τ' =>
                  dsimp only at h
                  split_ifs at h with hEq; subst hEq
                  simp only [Option.some.injEq] at h; subst h
                  rcases (ihA Δ Γ rest τScr _ (by simp at ha ⊢; omega)).mp ha' with ⟨_, harms⟩
                  exact ⟨by simp, .cons hp ((ihE Δ _ rhs _ (by simp at ha ⊢; omega)).mp hr) harms⟩
        · rintro ⟨_, harms⟩
          cases harms with
          | cons hp hrhs harms' =>
            have hr := (ihE Δ _ rhs τ (by simp at ha ⊢; omega)).mpr hrhs
            cases rest with
            | nil => simp [inferTypeArms, hp, hr]
            | cons a as =>
              have ha' := (ihA Δ Γ (a :: as) τScr τ (by simp at ha ⊢; omega)).mpr ⟨by simp, harms'⟩
              change (match checkPattern Δ p τScr with
                | some binds =>
                    match inferTypeWith Δ (Γ.pushMany binds) rhs,
                        inferTypeArms Δ Γ (a :: as) τScr with
                    | some τ, some none => some (some τ)
                    | some τ, some (some τ') => if τ = τ' then some (some τ) else none
                    | _, _ => none
                | none => none) = some (some τ)
              rw [hp]; dsimp only
              rw [hr, ha']
              simp

/-- Soundness and completeness of `inferTypeWith` with respect to `HasTypeWith`. -/
theorem inferTypeWith_eq_some_iff (Δ : TypeEnv) (Γ : VarTypeEnv) (e : Expr) (τ : Ty) :
    inferTypeWith Δ Γ e = some τ ↔ HasTypeWith Δ Γ e τ :=
  (inferTypeWith_eq_some_iff_aux (sizeOf e)).1 Δ Γ e τ (Nat.le_refl _)

/-- Soundness and completeness of `inferTypeList` with respect to `HasTypeList`. -/
theorem inferTypeList_eq_some_iff (Δ : TypeEnv) (Γ : VarTypeEnv) (es : List Expr) (τs : List Ty) :
    inferTypeList Δ Γ es = some τs ↔ HasTypeList Δ Γ es τs :=
  (inferTypeWith_eq_some_iff_aux (sizeOf es)).2.1 Δ Γ es τs (Nat.le_refl _)

/-- Soundness and completeness of `inferTypeArms` with respect to non-empty `HasTypeArms`. -/
theorem inferTypeArms_eq_some_iff (Δ : TypeEnv) (Γ : VarTypeEnv)
    (arms : List (Pattern × Expr)) (τScr τ : Ty) :
    inferTypeArms Δ Γ arms τScr = some (some τ) ↔ arms ≠ [] ∧ HasTypeArms Δ Γ arms τScr τ :=
  (inferTypeWith_eq_some_iff_aux (sizeOf arms)).2.2 Δ Γ arms τScr τ (Nat.le_refl _)

/-- Soundness and completeness of `inferType` with respect to `HasType`. -/
theorem inferType_eq_some_iff (Γ : VarTypeEnv) (e : Expr) (τ : Ty) :
    inferType Γ e = some τ ↔ HasType Γ e τ :=
  inferTypeWith_eq_some_iff TypeEnv.empty Γ e τ

/-- Uniqueness of inferred types for the explicitly annotated core language. -/
theorem hasTypeWith_unique {Δ : TypeEnv} {Γ : VarTypeEnv} {e : Expr} {τ₁ τ₂ : Ty}
    (h₁ : HasTypeWith Δ Γ e τ₁) (h₂ : HasTypeWith Δ Γ e τ₂) : τ₁ = τ₂ := by
  have hi₁ := (inferTypeWith_eq_some_iff Δ Γ e τ₁).mpr h₁
  have hi₂ := (inferTypeWith_eq_some_iff Δ Γ e τ₂).mpr h₂
  rw [hi₁] at hi₂
  exact Option.some.inj hi₂

/-- Uniqueness of inferred types for `HasTypeList`. -/
theorem hasTypeList_unique {Δ : TypeEnv} {Γ : VarTypeEnv} {es : List Expr} {τs₁ τs₂ : List Ty}
    (h₁ : HasTypeList Δ Γ es τs₁) (h₂ : HasTypeList Δ Γ es τs₂) : τs₁ = τs₂ := by
  have hi₁ := (inferTypeList_eq_some_iff Δ Γ es τs₁).mpr h₁
  have hi₂ := (inferTypeList_eq_some_iff Δ Γ es τs₂).mpr h₂
  rw [hi₁] at hi₂
  exact Option.some.inj hi₂

/-- Uniqueness of inferred types under `HasType`. -/
theorem hasType_unique {Γ : VarTypeEnv} {e : Expr} {τ₁ τ₂ : Ty}
    (h₁ : HasType Γ e τ₁) (h₂ : HasType Γ e τ₂) : τ₁ = τ₂ :=
  hasTypeWith_unique h₁ h₂

/-- Every free variable of a well-typed expression is bound in `Γ`. -/
theorem hasTypeWith_freeVar_bound {Δ : TypeEnv} :
    ∀ {Γ : VarTypeEnv} {e : Expr} {τ : Ty},
      HasTypeWith Δ Γ e τ → ∀ x ∈ freeVars e, ∃ σ, Γ.top x = some σ := by
  refine @HasTypeWith.rec Δ
    (motive_1 := fun Γ e _ _ ↦ ∀ x ∈ freeVars e, ∃ σ, Γ.top x = some σ)
    (motive_2 := fun Γ es _ _ ↦ ∀ x ∈ freeVarsList es, ∃ σ, Γ.top x = some σ)
    (motive_3 := fun Γ arms _ _ _ ↦ ∀ x ∈ freeVarsArms arms, ∃ σ, Γ.top x = some σ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro Γ x hx; simp at hx
  · intro Γ x τ h y hy
    simp only [freeVars_var, Finset.mem_singleton] at hy
    subst hy; exact ⟨_, h⟩
  · intro Γ τ x hx; simp at hx
  · intro Γ n x hx; simp at hx
  · intro Γ b x hx; simp at hx
  · intro Γ q x hx; simp at hx
  · intro Γ e₁ e₂ τ₁ τ₂ _ _ ih₁ ih₂ x hx
    simp only [freeVars_pair, Finset.mem_union] at hx
    rcases hx with h | h
    · exact ih₁ x h
    · exact ih₂ x h
  · intro Γ es τs _ ihL x hx; exact ihL x hx
  · intro Γ c tyName tyArgs es params fieldTys _ _ _ ihL x hx; exact ihL x hx
  · intro Γ tyName tyArgs fields params declFields _ _ _ _ ihL x hx
    rw [freeVars_record, freeVarsFields_eq_list] at hx; exact ihL x hx
  · intro Γ e field _ _ _ _ _ _ _ _ _ ih x hx; exact ih x hx
  · intro Γ op e₁ e₂ _ _ ih₁ ih₂ x hx
    simp only [freeVars_binOp, Finset.mem_union] at hx
    rcases hx with h | h
    · exact ih₁ x h
    · exact ih₂ x h
  · intro Γ e₁ e₂ τ _ _ ih₁ ih₂ x hx
    simp only [freeVars_cons, Finset.mem_union] at hx
    rcases hx with h | h
    · exact ih₁ x h
    · exact ih₂ x h
  · intro Γ e₁ e₂ τ₁ τ₂ _ _ ih₁ ih₂ x hx
    simp only [freeVars_seq, Finset.mem_union] at hx
    rcases hx with h | h
    · exact ih₁ x h
    · exact ih₂ x h
  · intro Γ x τ₁ τ₂ e₁ e₂ _ _ ih₁ ih₂ y hy
    simp only [freeVars_letIn, Finset.mem_union, Finset.mem_erase] at hy
    rcases hy with h | ⟨hne, h⟩
    · exact ih₁ y h
    · rcases ih₂ y h with ⟨σ, hσ⟩
      rw [VarTypeEnv.top_push_ne _ _ hne] at hσ; exact ⟨σ, hσ⟩
  · intro Γ fn x τ₁ τ₂ τ body rest _ _ ihb ihr y hy
    simp only [freeVars_letRec, Finset.mem_union, Finset.mem_erase] at hy
    rcases hy with ⟨hnef, hnex, h⟩ | ⟨hnef, h⟩
    · rcases ihb y h with ⟨σ, hσ⟩
      rw [VarTypeEnv.top_push_ne _ _ hnex, VarTypeEnv.top_push_ne _ _ hnef] at hσ
      exact ⟨σ, hσ⟩
    · rcases ihr y h with ⟨σ, hσ⟩
      rw [VarTypeEnv.top_push_ne _ _ hnef] at hσ; exact ⟨σ, hσ⟩
  · intro Γ s nb cb hx hxs τElem τ _ _ _ ihs ihn ihc y hy
    simp only [freeVars_matchList, Finset.mem_union, Finset.mem_erase] at hy
    rcases hy with (h | h) | ⟨hne1, hne2, h⟩
    · exact ihs y h
    · exact ihn y h
    · rcases ihc y h with ⟨σ, hσ⟩
      rw [VarTypeEnv.top_push_ne _ _ hne2, VarTypeEnv.top_push_ne _ _ hne1] at hσ
      exact ⟨σ, hσ⟩
  · intro Γ scrut arms τScr τ _ _ _ ihs iha y hy
    simp only [freeVars_matchExpr, Finset.mem_union] at hy
    rcases hy with h | h
    · exact ihs y h
    · exact iha y h
  · intro Γ c t f τ _ _ _ ihc iht ihf y hy
    simp only [freeVars_ite, Finset.mem_union] at hy
    rcases hy with (h | h) | h
    · exact ihc y h
    · exact iht y h
    · exact ihf y h
  · intro Γ x τ₁ τ₂ body _ ih y hy
    simp only [freeVars_lam, Finset.mem_erase] at hy
    rcases ih y hy.2 with ⟨σ, hσ⟩
    rw [VarTypeEnv.top_push_ne _ _ hy.1] at hσ; exact ⟨σ, hσ⟩
  · intro Γ x τ₁ τ₂ sp body _ ih y hy
    simp only [freeVars_lamAnnot, Finset.mem_erase] at hy
    rcases ih y hy.2 with ⟨σ, hσ⟩
    rw [VarTypeEnv.top_push_ne _ _ hy.1] at hσ; exact ⟨σ, hσ⟩
  · intro Γ e₁ e₂ τ₁ τ₂ _ _ ih₁ ih₂ y hy
    simp only [freeVars_app, Finset.mem_union] at hy
    rcases hy with h | h
    · exact ih₁ y h
    · exact ih₂ y h
  · intro Γ x hx; simp at hx
  · intro Γ e es τ τs _ _ ihe ihes x hx
    simp only [freeVarsList_cons, Finset.mem_union] at hx
    rcases hx with h | h
    · exact ihe x h
    · exact ihes x h
  · intro Γ τScr τ x hx; simp at hx
  · intro Γ p rhs arms τScr τ binds hpat _ _ ihr iha x hx
    simp only [freeVarsArms_cons, Finset.mem_union, mem_foldr_finsetErase] at hx
    rcases hx with ⟨hx, hnot⟩ | h
    · rw [← checkPattern_boundVarNames hpat] at hnot
      rcases ihr x hx with ⟨σ, hσ⟩
      rw [top_pushMany_of_notMem binds Γ x hnot] at hσ
      exact ⟨σ, hσ⟩
    · exact iha x h

/-- Every free variable of a well-typed expression is bound in `Γ`. -/
theorem hasType_freeVar_bound {Γ : VarTypeEnv} {e : Expr} {τ : Ty}
    (ht : HasType Γ e τ) : ∀ x ∈ freeVars e, ∃ σ, Γ.top x = some σ :=
  hasTypeWith_freeVar_bound ht

end Papers.arxiv_2011_14044
