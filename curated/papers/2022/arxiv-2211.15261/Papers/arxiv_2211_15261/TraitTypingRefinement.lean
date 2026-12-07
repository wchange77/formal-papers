module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Runge, Tabea Bordis, Alex Potanin,
   Thomas Thüm, Ina Schaefer, "Flexible Correct-by-Construction Programming", arXiv:2211.15261,
   https://arxiv.org/abs/2211.15261v2, DOI: https://doi.org/10.46298/lmcs-19(2:16)2023. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Data.List.Nodup
import Papers.arxiv_2211_15261.TraitRenamingLemmas
public import Papers.arxiv_2211_15261.TraitSyntaxAndTyping

/-!
# Context Monotonicity and Lookup-Refinement Typing Preservation

Context-narrowing monotonicity (`SubTypeEnv`, `exprHasTypeWith_mono_env`, `methodOK_of_instanceOf`)
and lookup-refinement typing/verification preservation (`RefinesLookup`,
`methodOK_of_refinesLookup`) for `TraitCbC`.
-/

public section

namespace Papers.arxiv_2211_15261

universe u

section ContextMonotonicity

variable {Formula : Type u} [AssertionLogic Formula]

/-- Subtyping preorder on typing environments: `Γ₂` has the same declared variable names as `Γ₁`
and assigns each variable in `Γ₁` a subtype `T₂ instanceof T₁`. -/
@[expose]
def SubTypeEnv (Ds : DeclTable Formula) (Γ₂ Γ₁ : TypeEnv) : Prop :=
  Γ₂.vars = Γ₁.vars ∧
  ∀ x T₁, Γ₁.lookup? x = some T₁ → ∃ T₂, Γ₂.lookup? x = some T₂ ∧ InstanceOf Ds T₂ T₁

omit [AssertionLogic Formula] in
private theorem subTypeEnv_methodTypeEnv (Ds : DeclTable Formula)
    {name₁ name₂ : DeclName} (hsub : InstanceOf Ds name₂ name₁)
    (mh : MethodHeader Formula) :
    SubTypeEnv Ds (methodTypeEnv name₂ mh) (methodTypeEnv name₁ mh) := by
  refine ⟨rfl, fun x T₁ hx ↦ ?_⟩
  rw [methodTypeEnv_def, TypeEnv.lookup?_def] at hx ⊢
  simp only [List.find?] at hx ⊢
  cases hcmp : (thisVar == x) <;> simp only [hcmp] at hx ⊢
  · exact ⟨T₁, hx, InstanceOf.refl T₁⟩
  · cases hx
    exact ⟨name₂, rfl, hsub⟩

private theorem methodTypeEnv_toFormula_entails (Ds : DeclTable Formula)
    {name₁ name₂ : DeclName} (hsub : InstanceOf Ds name₂ name₁)
    (mh : MethodHeader Formula) :
    AssertionEntails.entails Ds (methodTypeEnv name₂ mh).toFormula
      (methodTypeEnv name₁ mh).toFormula := by
  rw [TypeEnv.toFormula_def, TypeEnv.toFormula_def, methodTypeEnv_def, methodTypeEnv_def]
  simp only [List.map_cons, foldAnd_cons]
  exact entails_and_mono (AssertionLogic.entails_hasType_of_instanceOf hsub)
    (AssertionLogic.entails_refl Ds _)

private theorem pointwiseEntails_renameArgKnowledge {Ds : DeclTable Formula} :
    ∀ {Ps Qs : List Formula} (xs : List VarName),
      PointwiseEntails Ds Ps Qs →
      PointwiseEntails Ds (renameArgKnowledge Ps xs) (renameArgKnowledge Qs xs)
  | [], _, _, .nil => by rw [renameArgKnowledge]; exact .nil
  | _ :: _, _ :: _, [], .cons _ _ => by rw [renameArgKnowledge]; exact .nil
  | P :: Ps, Q :: Qs, x :: xs, .cons hp hps => by
      simp only [renameArgKnowledge, List.zipWith_cons_cons]
      exact .cons (AssertionLogic.entails_rename _ hp) (pointwiseEntails_renameArgKnowledge xs hps)

private theorem pointwiseEntails_newConstructorKnowledge {Ds : DeclTable Formula} :
    ∀ (getters : List (MethodHeader Formula)) {Ps Qs : List Formula} (xs : List VarName),
      PointwiseEntails Ds Ps Qs →
      PointwiseEntails Ds (newConstructorKnowledge getters Ps xs)
        (newConstructorKnowledge getters Qs xs)
  | [], _, _, _, _ => .nil
  | _ :: _, _, _, _, .nil => .nil
  | _ :: _, _, _, [], .cons _ _ => .nil
  | g :: gs, P :: Ps, Q :: Qs, x :: xs, .cons hp hps => by
      simp only [newConstructorKnowledge]
      exact .cons
        (entails_and_mono (AssertionLogic.entails_rename _ hp) (AssertionLogic.entails_refl Ds _))
        (pointwiseEntails_newConstructorKnowledge gs xs hps)

mutual
  /-- Fresh-variable-preserving monotonicity of expression typing (`ExprHasTypeWith`) under
  context narrowing (`SubTypeEnv Ds Γ₂ Γ₁`). -/
  theorem exprHasTypeWith_mono_env (Ds : DeclTable Formula)
      {Γ₁ Γ₂ : TypeEnv} (hΓ : SubTypeEnv Ds Γ₂ Γ₁) :
      ∀ {e : TraitExprSyntax} {C : DeclName} {P₁ P'₁ : Formula} {fresh : List VarName},
        ExprHasTypeWith Ds Γ₁ e C P₁ P'₁ fresh →
        ∃ P₂ P'₂ : Formula,
          ExprHasTypeWith Ds Γ₂ e C P₂ P'₂ fresh ∧
          AssertionEntails.entails Ds P₂ P₁ ∧
          AssertionEntails.entails Ds P'₁ P'₂ ∧
          (∀ w, w ∈ AssertionSyntax.vars P₂ ↔ w ∈ AssertionSyntax.vars P₁) ∧
          (∀ w, w ∈ AssertionSyntax.vars P'₂ ↔ w ∈ AssertionSyntax.vars P'₁)
    | _, _, _, _, _, .var _ x T hlook => by
        obtain ⟨T₂, hlook₂, hsub⟩ := hΓ.2 x T hlook
        refine ⟨_, _, ExprHasTypeWith.sub Γ₂ (.var x) T₂ T _ _ []
          (ExprHasTypeWith.var Γ₂ x T₂ hlook₂) hsub, ?_, AssertionLogic.entails_refl Ds _,
          ?_, fun _ ↦ Iff.rfl⟩
        · exact entails_and_mono (AssertionLogic.entails_hasType_of_instanceOf hsub)
            (AssertionLogic.entails_refl Ds _)
        · intro w
          simp only [AssertionLogic.vars_and, AssertionLogic.vars_hasType,
            AssertionLogic.vars_varEq]
    | _, _, _, _, _, .method _ e₀ C₀ m args decl P₀ P'₀ Ps P's x'₀ xs' f₀ fargs
        hlook he₀ heargs hlen hnodup hfresh hf₀ hfargs => by
        obtain ⟨Q₀, Q'₀, hq₀, hkp₀, hkop₀, hv₀, hv'₀⟩ := exprHasTypeWith_mono_env Ds hΓ he₀
        obtain ⟨Qs, Q's, hqs, hkps, hkops, hvs, hv's⟩ :=
          exprHasTypeListWith_mono_env Ds hΓ heargs
        have hfresh₂ : ∀ v ∈ x'₀ :: xs',
            v ≠ thisVar ∧ v ≠ resultVar ∧ v ∉ Γ₂.vars ∧
            v ∉ f₀ ∧ v ∉ fargs ∧
            v ∉ AssertionSyntax.vars Q₀ ∧ v ∉ AssertionSyntax.vars Q'₀ ∧
            (∀ Q ∈ Qs, v ∉ AssertionSyntax.vars Q) ∧
            (∀ Q' ∈ Q's, v ∉ AssertionSyntax.vars Q') ∧
            v ∉ AssertionSyntax.vars decl.header.spec.pre ∧
            v ∉ AssertionSyntax.vars decl.header.spec.post := by
          intro v hv
          have hv₁ := hfresh v hv
          refine ⟨hv₁.1, hv₁.2.1, ?_, hv₁.2.2.2.1, hv₁.2.2.2.2.1, ?_, ?_, ?_, ?_,
            hv₁.2.2.2.2.2.2.2.2.2.1, hv₁.2.2.2.2.2.2.2.2.2.2⟩
          · rw [hΓ.1]; exact hv₁.2.2.1
          · exact fun h ↦ hv₁.2.2.2.2.2.1 ((hv₀ v).1 h)
          · exact fun h ↦ hv₁.2.2.2.2.2.2.1 ((hv'₀ v).1 h)
          · exact not_mem_vars_forall_of_forall₂ hvs hv₁.2.2.2.2.2.2.2.1
          · exact not_mem_vars_forall_of_forall₂ hv's hv₁.2.2.2.2.2.2.2.2.1
        have hf₀₂ : ∀ v ∈ f₀, v ∉ fargs ∧
            (∀ Q ∈ Qs, v ∉ AssertionSyntax.vars Q) ∧
            (∀ Q' ∈ Q's, v ∉ AssertionSyntax.vars Q') ∧
            v ∉ AssertionSyntax.vars decl.header.spec.pre ∧
            v ∉ AssertionSyntax.vars decl.header.spec.post := by
          intro v hv
          have hv₁ := hf₀ v hv
          exact ⟨hv₁.1, not_mem_vars_forall_of_forall₂ hvs hv₁.2.1,
            not_mem_vars_forall_of_forall₂ hv's hv₁.2.2.1,
            hv₁.2.2.2.1, hv₁.2.2.2.2⟩
        have hfargs₂ : ∀ v ∈ fargs,
            v ∉ AssertionSyntax.vars Q₀ ∧ v ∉ AssertionSyntax.vars Q'₀ ∧
            v ∉ AssertionSyntax.vars decl.header.spec.pre ∧
            v ∉ AssertionSyntax.vars decl.header.spec.post := by
          intro v hv
          have hv₁ := hfargs v hv
          exact ⟨fun h ↦ hv₁.1 ((hv₀ v).1 h), fun h ↦ hv₁.2.1 ((hv'₀ v).1 h),
            hv₁.2.2.1, hv₁.2.2.2⟩
        refine ⟨methodCallKnowledge decl Q₀ Qs x'₀ xs',
          methodCallObligation decl Q'₀ Q's x'₀ xs',
          ExprHasTypeWith.method Γ₂ e₀ C₀ m args decl Q₀ Q'₀ Qs Q's x'₀ xs' f₀ fargs
            hlook hq₀ hqs hlen hnodup hfresh₂ hf₀₂ hfargs₂, ?_, ?_,
          vars_methodCallKnowledge_congr decl x'₀ xs' hv₀ hvs,
          vars_methodCallObligation_congr decl x'₀ xs' hv'₀ hv's⟩
        · simp only [methodCallKnowledge]
          exact entails_and_mono (AssertionLogic.entails_refl Ds _)
            (entails_and_mono (AssertionLogic.entails_rename _ hkp₀)
              (entails_and_mono
                (entails_foldAnd_of_pointwise (pointwiseEntails_renameArgKnowledge xs' hkps))
                (AssertionLogic.entails_refl Ds _)))
        · simp only [methodCallObligation]
          exact entails_and_mono hkop₀
            (entails_and_mono (entails_foldAnd_of_pointwise hkops)
              (AssertionLogic.entails_refl Ds _))
    | _, _, _, _, _, .new _ C body args Ps P's xs' fargs
        hlook heargs hlen hnodup hfresh hfargs => by
        obtain ⟨Qs, Q's, hqs, hkps, hkops, hvs, hv's⟩ :=
          exprHasTypeListWith_mono_env Ds hΓ heargs
        have hfresh₂ : ∀ v ∈ xs',
            v ≠ thisVar ∧ v ≠ resultVar ∧ v ∉ Γ₂.vars ∧
            v ∉ fargs ∧
            (∀ Q ∈ Qs, v ∉ AssertionSyntax.vars Q) ∧
            (∀ Q' ∈ Q's, v ∉ AssertionSyntax.vars Q') ∧
            (∀ g ∈ body.getters,
              v ∉ AssertionSyntax.vars g.spec.pre ∧
              v ∉ AssertionSyntax.vars g.spec.post) := by
          intro v hv
          have hv₁ := hfresh v hv
          refine ⟨hv₁.1, hv₁.2.1, ?_, hv₁.2.2.2.1, ?_, ?_, hv₁.2.2.2.2.2.2⟩
          · rw [hΓ.1]; exact hv₁.2.2.1
          · exact not_mem_vars_forall_of_forall₂ hvs hv₁.2.2.2.2.1
          · exact not_mem_vars_forall_of_forall₂ hv's hv₁.2.2.2.2.2.1
        refine ⟨newObjKnowledge C body.getters Qs xs', newObjObligation body.getters Q's,
          ExprHasTypeWith.new Γ₂ C body args Qs Q's xs' fargs
            hlook hqs hlen hnodup hfresh₂ hfargs, ?_, ?_,
          vars_newObjKnowledge_congr C body.getters xs' hvs,
          vars_newObjObligation_congr body.getters hv's⟩
        · simp only [newObjKnowledge]
          exact entails_and_mono (AssertionLogic.entails_refl Ds _)
            (entails_foldAnd_of_pointwise
              (pointwiseEntails_newConstructorKnowledge body.getters xs' hkps))
        · simp only [newObjObligation]
          exact entails_and_mono (entails_foldAnd_of_pointwise hkops)
            (AssertionLogic.entails_refl Ds _)
    | _, _, _, _, _, .sub _ e C' C P₁ P'₁ fresh he hsub => by
        obtain ⟨P₂, P'₂, he₂, hkp, hkop, hv, hv'⟩ := exprHasTypeWith_mono_env Ds hΓ he
        exact ⟨P₂, P'₂, ExprHasTypeWith.sub Γ₂ e C' C P₂ P'₂ fresh he₂ hsub,
          hkp, hkop, hv, hv'⟩

  /-- List-valued fresh-variable-preserving monotonicity of `ExprHasTypeListWith` under context
  narrowing (`SubTypeEnv Ds Γ₂ Γ₁`). -/
  theorem exprHasTypeListWith_mono_env (Ds : DeclTable Formula)
      {Γ₁ Γ₂ : TypeEnv} (hΓ : SubTypeEnv Ds Γ₂ Γ₁) :
      ∀ {es : List TraitExprSyntax} {Ts : List DeclName} {Ps₁ P's₁ : List Formula}
        {fresh : List VarName},
        ExprHasTypeListWith Ds Γ₁ es Ts Ps₁ P's₁ fresh →
        ∃ Ps₂ P's₂ : List Formula,
          ExprHasTypeListWith Ds Γ₂ es Ts Ps₂ P's₂ fresh ∧
          PointwiseEntails Ds Ps₂ Ps₁ ∧
          PointwiseEntails Ds P's₁ P's₂ ∧
          List.Forall₂
            (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q ↔ w ∈ AssertionSyntax.vars P)
            Ps₂ Ps₁ ∧
          List.Forall₂
            (fun Q' P' ↦ ∀ w, w ∈ AssertionSyntax.vars Q' ↔ w ∈ AssertionSyntax.vars P')
            P's₂ P's₁
    | _, _, _, _, _, .nil _ =>
        ⟨[], [], ExprHasTypeListWith.nil Γ₂, .nil, .nil, .nil, .nil⟩
    | _, _, _, _, _, .cons he hes hf₀ hfrest => by
        obtain ⟨P₂, P'₂, he₂, hkp, hkop, hv, hv'⟩ := exprHasTypeWith_mono_env Ds hΓ he
        obtain ⟨Ps₂, P's₂, hes₂, hkps, hkops, hvs, hv's⟩ :=
          exprHasTypeListWith_mono_env Ds hΓ hes
        have hf₀₂ : ∀ v ∈ _, v ∉ _ ∧
            (∀ Q ∈ Ps₂, v ∉ AssertionSyntax.vars Q) ∧
            (∀ Q' ∈ P's₂, v ∉ AssertionSyntax.vars Q') := fun v hvmem ↦
          ⟨(hf₀ v hvmem).1, not_mem_vars_forall_of_forall₂ hvs (hf₀ v hvmem).2.1,
            not_mem_vars_forall_of_forall₂ hv's (hf₀ v hvmem).2.2⟩
        have hfrest₂ : ∀ v ∈ _,
            v ∉ AssertionSyntax.vars P₂ ∧ v ∉ AssertionSyntax.vars P'₂ := fun v hvmem ↦
          ⟨fun h ↦ (hfrest v hvmem).1 ((hv v).1 h), fun h ↦ (hfrest v hvmem).2 ((hv' v).1 h)⟩
        exact ⟨P₂ :: Ps₂, P'₂ :: P's₂,
          ExprHasTypeListWith.cons he₂ hes₂ hf₀₂ hfrest₂,
          .cons hkp hkps, .cons hkop hkops, .cons hv hvs, .cons hv' hv's⟩
end

/-- Monotonicity of expression typing and verification (`ExprHasType`) under context narrowing
(`SubTypeEnv Ds Γ₂ Γ₁`). -/
theorem exprHasType_mono_env (Ds : DeclTable Formula)
    {Γ₁ Γ₂ : TypeEnv} (hΓ : SubTypeEnv Ds Γ₂ Γ₁)
    {e : TraitExprSyntax} {C : DeclName} {P₁ P'₁ : Formula}
    (h : ExprHasType Ds Γ₁ e C P₁ P'₁) :
    ∃ P₂ P'₂ : Formula,
      ExprHasType Ds Γ₂ e C P₂ P'₂ ∧
      AssertionEntails.entails Ds P₂ P₁ ∧
      AssertionEntails.entails Ds P'₁ P'₂ :=
  let ⟨fresh, hf⟩ := h
  let ⟨P₂, P'₂, hf₂, hkp, hkop, _, _⟩ := exprHasTypeWith_mono_env Ds hΓ hf
  ⟨P₂, P'₂, ⟨fresh, hf₂⟩, hkp, hkop⟩

/-- List-valued monotonicity of expression typing and verification (`ExprHasTypeList`) under
context narrowing (`SubTypeEnv Ds Γ₂ Γ₁`). -/
theorem exprHasTypeList_mono_env (Ds : DeclTable Formula)
    {Γ₁ Γ₂ : TypeEnv} (hΓ : SubTypeEnv Ds Γ₂ Γ₁)
    {es : List TraitExprSyntax} {Ts : List DeclName} {Ps₁ P's₁ : List Formula}
    (h : ExprHasTypeList Ds Γ₁ es Ts Ps₁ P's₁) :
    ∃ Ps₂ P's₂ : List Formula,
      ExprHasTypeList Ds Γ₂ es Ts Ps₂ P's₂ ∧
      PointwiseEntails Ds Ps₂ Ps₁ ∧
      PointwiseEntails Ds P's₁ P's₂ :=
  let ⟨fresh, hf⟩ := h
  let ⟨Ps₂, P's₂, hf₂, hkps, hkops, _, _⟩ := exprHasTypeListWith_mono_env Ds hΓ hf
  ⟨Ps₂, P's₂, ⟨fresh, hf₂⟩, hkps, hkops⟩

/-- Upgrading receiver declaration type along `InstanceOf Ds name₂ name₁` preserves
`MethodOK`. -/
theorem methodOK_of_instanceOf (Ds : DeclTable Formula)
    {name₁ name₂ : DeclName} (hsub : InstanceOf Ds name₂ name₁)
    {m : MethodDecl Formula} (hm : MethodOK Ds name₁ m) :
    MethodOK Ds name₂ m := by
  cases hm with
  | abstract mh => exact MethodOK.abstract mh
  | concrete mh e P₁ P'₁ fresh he hfresh hent =>
      obtain ⟨P₂, P'₂, he₂, hkp, hkop, _, _⟩ :=
        exprHasTypeWith_mono_env Ds (subTypeEnv_methodTypeEnv Ds hsub mh) he
      refine MethodOK.concrete mh e P₂ P'₂ fresh he₂ hfresh ?_
      exact AssertionLogic.entails_trans
        (entails_and_mono (methodTypeEnv_toFormula_entails Ds hsub mh)
          (entails_and_mono (AssertionLogic.entails_refl Ds _) hkp))
        (AssertionLogic.entails_trans hent
          (entails_and_mono hkop (AssertionLogic.entails_refl Ds _)))

/-- Upgrading declaration type along `InstanceOf Ds name₂ name₁` preserves `BodyOK`. -/
theorem bodyOK_of_instanceOf (Ds : DeclTable Formula)
    {name₁ name₂ : DeclName} (hsub : InstanceOf Ds name₂ name₁)
    {b : TraitBody Formula} (hb : BodyOK Ds name₁ b) :
    BodyOK Ds name₂ b :=
  fun m hm ↦ methodOK_of_instanceOf Ds hsub (hb m hm)

end ContextMonotonicity

section LookupRefinement

variable {Formula : Type u} [AssertionLogic Formula]

/-- Relation witnessing that declaration `name₂` refines `name₁` across implemented interfaces,
method lookups, and full body refinement. -/
@[expose]
def RefinesLookup (Ds : DeclTable Formula) (name₂ name₁ : DeclName) : Prop :=
  (∀ C : ClassName, InstanceOf Ds name₁ (Sum.inr C) → InstanceOf Ds name₂ (Sum.inr C)) ∧
  (∀ (k : MethodName) (d₁ : MethodDecl Formula),
    Ds.lookupMethod? name₁ k = some d₁ →
    ∃ d₂ : MethodDecl Formula, Ds.lookupMethod? name₂ k = some d₂ ∧ RefinesMethod Ds d₁ d₂) ∧
  (∃ b₁ b₂ : TraitBody Formula,
    Ds.lookupBody? name₁ = some b₁ ∧ Ds.lookupBody? name₂ = some b₂ ∧ RefinesBody Ds b₂ b₁)

omit [AssertionLogic Formula] in
/-- `InstanceOf Ds name₁ (Sum.inr C)` transfers from trait `t` to `name` when `name`'s body
implements all interfaces of `t`'s body. -/
theorem instanceOf_inl_inr {Ds : DeclTable Formula} {t : TraitName} {name : DeclName}
    {C : ClassName} {b₁ b₂ : TraitBody Formula}
    (hlook₁ : Ds.lookupBody? (Sum.inl t) = some b₁)
    (hlook₂ : Ds.lookupBody? name = some b₂)
    (hifaces : ∀ c ∈ b₁.interfaces, c ∈ b₂.interfaces)
    (hsub : InstanceOf Ds (Sum.inl t) (Sum.inr C)) :
    InstanceOf Ds name (Sum.inr C) := by
  suffices ∀ {A B : DeclName}, InstanceOf Ds A B →
      (A = Sum.inl t → B = Sum.inl t ∨ InstanceOf Ds name B) from by
    rcases this hsub rfl with hne | hok
    · cases hne
    · exact hok
  intro A B hAB
  induction hAB with
  | refl T =>
      intro hA
      subst hA
      exact Or.inl rfl
  | trans _ h₂₃ ih₁ ih₂ =>
      intro hA
      rcases ih₁ hA with hmid | hname₂
      · exact ih₂ hmid
      · exact Or.inr (InstanceOf.trans hname₂ h₂₃)
  | iface hlook hc =>
      intro hA
      subst hA
      have hb : _ = b₁ := Option.some.inj (hlook.symm.trans hlook₁)
      subst hb
      exact Or.inr (InstanceOf.iface hlook₂ (hifaces _ hc))

omit [AssertionLogic Formula] in
private theorem instanceOf_inl_iff {Ds : DeclTable Formula} {C' : DeclName} {t : TraitName} :
    InstanceOf Ds C' (Sum.inl t) → C' = Sum.inl t := by
  intro h
  suffices ∀ {A B : DeclName}, InstanceOf Ds A B → ∀ u, B = Sum.inl u → A = Sum.inl u from
    this h t rfl
  intro A B hAB
  induction hAB with
  | refl _ => intro u hu; exact hu
  | trans _ _ ih₁ ih₂ => intro u hu; exact ih₁ _ (ih₂ _ hu)
  | iface _ _ => intro _ hne; cases hne

private theorem exprHasTypeWith_inl_inv (Ds : DeclTable Formula) (t : TraitName)
    {Γ : TypeEnv} (hΓ : ∀ x u, Γ.lookup? x = some (Sum.inl u) → u = t) :
    ∀ {e : TraitExprSyntax} {T : DeclName} {P P' : Formula} {fresh : List VarName},
      ExprHasTypeWith Ds Γ e T P P' fresh →
      ∀ t', T = Sum.inl t' → t' = t
  | _, _, _, _, _, .var _ x T hlook => fun t' hTeq ↦ by
      subst hTeq
      exact hΓ x t' hlook
  | _, _, _, _, _, .method _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      fun _ hne ↦ by cases hne
  | _, _, _, _, _, .new _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      fun _ hne ↦ by cases hne
  | _, _, _, _, _, .sub _ _ C' _ _ _ _ he hsub =>
      have ih := exprHasTypeWith_inl_inv Ds t hΓ he
      fun t' hCeq ↦ by
        subst hCeq
        exact ih _ (instanceOf_inl_iff hsub)

omit [AssertionLogic Formula] in
private theorem methodTypeEnv_lookup_inl {name : DeclName} {mh : MethodHeader Formula}
    {x : VarName} {u : TraitName}
    (h : (methodTypeEnv name mh).lookup? x = some (Sum.inl u)) :
    x = thisVar ∧ name = Sum.inl u := by
  rw [methodTypeEnv_def, TypeEnv.lookup?_def] at h
  simp only [List.find?] at h
  cases hcmp : (thisVar == x) with
  | true =>
      simp only [hcmp, Option.map_some] at h
      cases h
      exact ⟨(beq_iff_eq.1 hcmp).symm, rfl⟩
  | false =>
      simp only [hcmp, Option.map_eq_some_iff, List.find?_eq_some_iff_append] at h
      rcases h with ⟨⟨x', T'⟩, ⟨_, _, bs, hmap, _⟩, hsnd⟩
      have hmem :
          (x', T') ∈ mh.params.map (fun p ↦ (p.paramName, (Sum.inr p.paramType : DeclName))) := by
        rw [hmap]
        simp
      rcases List.mem_map.1 hmem with ⟨_, _, heq⟩
      injection heq with _ hsum
      rw [← hsum] at hsnd
      cases hsnd

private theorem vars_typeEnv_toFormula :
    ∀ (Γ : TypeEnv) {w : VarName}, w ∈ AssertionSyntax.vars (Γ.toFormula : Formula) → w ∈ Γ.vars
  | [], w, hw => by
      simp only [TypeEnv.toFormula, List.map_nil, foldAnd_nil] at hw
      exact False.elim (AssertionLogic.vars_top w hw)
  | (x, T) :: Γ, w, hw => by
      simp only [TypeEnv.toFormula, List.map_cons, foldAnd_cons, AssertionLogic.vars_and,
        AssertionLogic.vars_hasType] at hw
      rcases hw with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (vars_typeEnv_toFormula Γ hrest)

private def swapTargetType (name : DeclName) : DeclName → DeclName
  | Sum.inl _ => name
  | Sum.inr C => Sum.inr C

private theorem not_mem_vars_forall_of_subset {Ds : DeclTable Formula}
    {Ps Qs : List Formula} {fresh : List VarName}
    (hvars : List.Forall₂
      (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q →
        w ∈ AssertionSyntax.vars P ∨ w ∈ allSpecVars Ds ∨ w ∈ fresh)
      Qs Ps)
    {v : VarName} (hv_fresh : v ∉ fresh) (hv_spec : v ∉ allSpecVars Ds)
    (h : ∀ P ∈ Ps, v ∉ AssertionSyntax.vars P) :
    ∀ Q ∈ Qs, v ∉ AssertionSyntax.vars Q := by
  induction hvars with
  | nil => intro _ hm; cases hm
  | cons hhd _ ih =>
      intro Q hQ hvQ
      rcases List.mem_cons.1 hQ with rfl | htail
      · rcases hhd v hvQ with hvP | hvDs | hvF
        · exact h _ List.mem_cons_self hvP
        · exact hv_spec hvDs
        · exact hv_fresh hvF
      · exact ih (fun P hP ↦ h P (List.mem_cons_of_mem _ hP)) Q htail hvQ

private theorem vars_foldAnd_subset_of_forall₂ {Ds : DeclTable Formula} {fresh : List VarName} :
    ∀ {Qs Ps : List Formula},
      List.Forall₂
        (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q →
          w ∈ AssertionSyntax.vars P ∨ w ∈ allSpecVars Ds ∨ w ∈ fresh)
        Qs Ps →
      ∀ w, w ∈ AssertionSyntax.vars (foldAnd Qs) →
        w ∈ AssertionSyntax.vars (foldAnd Ps) ∨ w ∈ allSpecVars Ds ∨ w ∈ fresh
  | [], [], .nil, w, hw => Or.inl hw
  | _ :: _, _ :: _, .cons hhd htl, w, hw => by
      simp only [foldAnd_cons, AssertionLogic.vars_and] at hw ⊢
      rcases hw with h₁ | h₂
      · rcases hhd w h₁ with hP | hDs | hF
        · exact Or.inl (Or.inl hP)
        · exact Or.inr (Or.inl hDs)
        · exact Or.inr (Or.inr hF)
      · rcases vars_foldAnd_subset_of_forall₂ htl w h₂ with hPs | hDs | hF
        · exact Or.inl (Or.inr hPs)
        · exact Or.inr (Or.inl hDs)
        · exact Or.inr (Or.inr hF)

private theorem vars_foldAnd_renameArgKnowledge_subset {Ds : DeclTable Formula}
    {xs' fargs : List VarName} :
    ∀ {Qs Ps : List Formula} {xs : List VarName},
      (∀ x ∈ xs, x ∈ xs') →
      List.Forall₂
        (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q →
          w ∈ AssertionSyntax.vars P ∨ w ∈ allSpecVars Ds ∨ w ∈ fargs)
        Qs Ps →
      ∀ w, w ∈ AssertionSyntax.vars (foldAnd (renameArgKnowledge Qs xs)) →
        w ∈ AssertionSyntax.vars (foldAnd (renameArgKnowledge Ps xs)) ∨
          w ∈ allSpecVars Ds ∨ w ∈ (xs' ++ fargs)
  | [], [], _, _, .nil, w, hw => Or.inl hw
  | _ :: _, _ :: _, [], _, .cons _ _, w, hw => Or.inl hw
  | _ :: _, _ :: _, x :: xs, hxs, .cons hhd htl, w, hw => by
      simp only [renameArgKnowledge, List.zipWith_cons_cons, foldAnd_cons,
        AssertionLogic.vars_and] at hw ⊢
      rcases hw with h₁ | h₂
      · rw [AssertionLogic.vars_rename] at h₁
        rcases h₁ with ⟨u, hu, rfl⟩
        rcases hhd u hu with huP | huDs | huF
        · left; left
          rw [AssertionLogic.vars_rename]
          exact ⟨u, huP, rfl⟩
        · by_cases hres : u = resultVar
          · subst hres
            simp only [substOneVar, ↓reduceIte]
            exact Or.inr (Or.inr (List.mem_append_left _ (hxs x List.mem_cons_self)))
          · simp only [substOneVar, hres, ↓reduceIte]
            exact Or.inr (Or.inl huDs)
        · by_cases hres : u = resultVar
          · subst hres
            simp only [substOneVar, ↓reduceIte]
            exact Or.inr (Or.inr (List.mem_append_left _ (hxs x List.mem_cons_self)))
          · simp only [substOneVar, hres, ↓reduceIte]
            exact Or.inr (Or.inr (List.mem_append_right _ huF))
      · rcases vars_foldAnd_renameArgKnowledge_subset
          (fun x' hx' ↦ hxs x' (List.mem_cons_of_mem _ hx')) htl w h₂ with
          hPs | hDs | hF
        · exact Or.inl (Or.inr hPs)
        · exact Or.inr (Or.inl hDs)
        · exact Or.inr (Or.inr hF)

private theorem vars_foldAnd_newConstructorKnowledge_subset {Ds : DeclTable Formula}
    {xs' fargs : List VarName} :
    ∀ {gs : List (MethodHeader Formula)} {Qs Ps : List Formula} {xs : List VarName},
      (∀ x ∈ xs, x ∈ xs') →
      List.Forall₂
        (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q →
          w ∈ AssertionSyntax.vars P ∨ w ∈ allSpecVars Ds ∨ w ∈ fargs)
        Qs Ps →
      ∀ w, w ∈ AssertionSyntax.vars (foldAnd (newConstructorKnowledge gs Qs xs)) →
        w ∈ AssertionSyntax.vars (foldAnd (newConstructorKnowledge gs Ps xs)) ∨
          w ∈ allSpecVars Ds ∨ w ∈ (xs' ++ fargs)
  | [], _, _, _, _, _, w, hw => Or.inl hw
  | _ :: _, [], [], _, _, .nil, w, hw => Or.inl hw
  | _ :: _, _ :: _, _ :: _, [], _, .cons _ _, w, hw => Or.inl hw
  | _ :: _, _ :: _, _ :: _, x :: _, hxs, .cons hhd htl, w, hw => by
      simp only [newConstructorKnowledge, foldAnd_cons, AssertionLogic.vars_and] at hw ⊢
      rcases hw with (h₁ | h₂) | h₃
      · rw [AssertionLogic.vars_rename] at h₁
        rcases h₁ with ⟨u, hu, rfl⟩
        rcases hhd u hu with huP | huDs | huF
        · left; left; left
          rw [AssertionLogic.vars_rename]
          exact ⟨u, huP, rfl⟩
        · by_cases hres : u = resultVar
          · subst hres
            simp only [substOneVar, ↓reduceIte]
            exact Or.inr (Or.inr (List.mem_append_left _ (hxs x List.mem_cons_self)))
          · simp only [substOneVar, hres, ↓reduceIte]
            exact Or.inr (Or.inl huDs)
        · by_cases hres : u = resultVar
          · subst hres
            simp only [substOneVar, ↓reduceIte]
            exact Or.inr (Or.inr (List.mem_append_left _ (hxs x List.mem_cons_self)))
          · simp only [substOneVar, hres, ↓reduceIte]
            exact Or.inr (Or.inr (List.mem_append_right _ huF))
      · exact Or.inl (Or.inl (Or.inr h₂))
      · rcases vars_foldAnd_newConstructorKnowledge_subset
          (fun x' hx' ↦ hxs x' (List.mem_cons_of_mem _ hx')) htl w h₃ with
          hPs | hDs | hF
        · exact Or.inl (Or.inr hPs)
        · exact Or.inr (Or.inl hDs)
        · exact Or.inr (Or.inr hF)

private theorem callRenameMap_vars_mem {Ds : DeclTable Formula}
    {C₀ : DeclName} {m : MethodName} {decl : MethodDecl Formula}
    (hlook : Ds.lookupMethod? C₀ m = some decl)
    {x'₀ : VarName} {xs' : List VarName} {f : Formula}
    (hf : f = decl.header.spec.pre ∨ f = decl.header.spec.post)
    {w : VarName} (hw : w ∈ AssertionSyntax.vars
      (AssertionSyntax.rename (callRenameMap x'₀ decl.header.params xs') f)) :
    w ∈ allSpecVars Ds ∨ w ∈ (x'₀ :: xs') := by
  rw [AssertionLogic.vars_rename] at hw
  rcases hw with ⟨u, hu, rfl⟩
  have huDs : u ∈ allSpecVars Ds := by
    rcases hf with rfl | rfl
    · exact mem_allSpecVars_of_lookupMethod? hlook (Or.inl hu)
    · exact mem_allSpecVars_of_lookupMethod? hlook (Or.inr hu)
  simp only [callRenameMap_def]
  by_cases hut : u = thisVar
  · subst hut; simp
  · simp only [hut, ↓reduceIte]
    rcases applyRenamePairs_mem_right (decl.header.params.map ParamDecl.paramName) xs' u with
      hm | heq
    · exact Or.inr (List.mem_cons_of_mem _ hm)
    · rw [heq]; exact Or.inl huDs

private theorem refinesMethod_callRename_spec (Ds : DeclTable Formula)
    {decl₁ decl₂ : MethodDecl Formula} (href : RefinesMethod Ds decl₁ decl₂)
    {x'₀ : VarName} {xs' : List VarName}
    (hlen : xs'.length = decl₁.header.params.length) (hnodup : xs'.Nodup)
    (hdisj : ∀ w ∈ xs', w ≠ thisVar ∧ w ≠ resultVar ∧
      w ∉ AssertionSyntax.vars decl₁.header.spec.pre ∧
      w ∉ AssertionSyntax.vars decl₁.header.spec.post ∧
      w ∉ AssertionSyntax.vars decl₂.header.spec.pre ∧
      w ∉ AssertionSyntax.vars decl₂.header.spec.post) :
    RefinesSpec Ds
      (renameSpec (callRenameMap x'₀ decl₁.header.params xs') decl₁.header.spec)
      (renameSpec (callRenameMap x'₀ decl₂.header.params xs') decl₂.header.spec) := by
  have hrs := href.2.2.2 xs' hlen hnodup hdisj
  have hnt : ∀ w ∈ xs', w ≠ thisVar := fun w hw ↦ (hdisj w hw).1
  refine ⟨?_, ?_⟩
  · have hr := AssertionLogic.entails_rename (substOneVar thisVar x'₀) hrs.1
    simp only [renameSpec_def] at hr ⊢
    rw [AssertionLogic.rename_comp, AssertionLogic.rename_comp] at hr
    rw [AssertionLogic.rename_congr_vars
      (ρ₁ := substOneVar thisVar x'₀ ∘ paramRenameMap decl₁.header.params xs')
      (ρ₂ := callRenameMap x'₀ decl₁.header.params xs') (fun v _ ↦
        (callRenameMap_eq_comp_paramRenameMap x'₀ decl₁.header.params xs' hnt v).symm)] at hr
    rw [AssertionLogic.rename_congr_vars
      (ρ₁ := substOneVar thisVar x'₀ ∘ paramRenameMap decl₂.header.params xs')
      (ρ₂ := callRenameMap x'₀ decl₂.header.params xs') (fun v _ ↦
        (callRenameMap_eq_comp_paramRenameMap x'₀ decl₂.header.params xs' hnt v).symm)] at hr
    exact hr
  · have hr := AssertionLogic.entails_rename (substOneVar thisVar x'₀) hrs.2
    simp only [renameSpec_def] at hr ⊢
    rw [AssertionLogic.rename_comp, AssertionLogic.rename_comp] at hr
    rw [AssertionLogic.rename_congr_vars
      (ρ₁ := substOneVar thisVar x'₀ ∘ paramRenameMap decl₂.header.params xs')
      (ρ₂ := callRenameMap x'₀ decl₂.header.params xs') (fun v _ ↦
        (callRenameMap_eq_comp_paramRenameMap x'₀ decl₂.header.params xs' hnt v).symm)] at hr
    rw [AssertionLogic.rename_congr_vars
      (ρ₁ := substOneVar thisVar x'₀ ∘ paramRenameMap decl₁.header.params xs')
      (ρ₂ := callRenameMap x'₀ decl₁.header.params xs') (fun v _ ↦
        (callRenameMap_eq_comp_paramRenameMap x'₀ decl₁.header.params xs' hnt v).symm)] at hr
    exact hr

mutual
  private theorem exprHasTypeWith_refinesLookup (Ds : DeclTable Formula)
      {t : TraitName} {name : DeclName} {mh : MethodHeader Formula}
      (href : RefinesLookup Ds name (Sum.inl t)) :
      ∀ {e : TraitExprSyntax} {T : DeclName} {P₁ P'₁ : Formula} {fresh : List VarName},
        ExprHasTypeWith Ds (methodTypeEnv (Sum.inl t) mh) e T P₁ P'₁ fresh →
        (∀ v ∈ fresh, v ∉ allSpecVars Ds) →
        ∃ P₂ P'₂ : Formula,
          ExprHasTypeWith Ds (methodTypeEnv name mh) e (swapTargetType name T) P₂ P'₂ fresh ∧
          AssertionEntails.entails Ds P₂ P₁ ∧
          AssertionEntails.entails Ds P'₁ P'₂ ∧
          (∀ w, w ∈ AssertionSyntax.vars P₂ →
            w ∈ AssertionSyntax.vars P₁ ∨ w ∈ allSpecVars Ds ∨ w ∈ fresh) ∧
          (∀ w, w ∈ AssertionSyntax.vars P'₂ →
            w ∈ AssertionSyntax.vars P'₁ ∨ w ∈ allSpecVars Ds ∨ w ∈ fresh)
    | _, _, _, _, _, .var _ x T hlook => fun _ ↦ by
        cases T with
        | inl u =>
            obtain ⟨rfl, htu⟩ := methodTypeEnv_lookup_inl hlook
            cases htu
            have hlook₂ : (methodTypeEnv name mh).lookup? thisVar = some name := by
              simp [methodTypeEnv, TypeEnv.lookup?]
            obtain ⟨b₁, b₂, hb₁, hb₂, href_body⟩ := href.2.2
            refine ⟨_, _, ExprHasTypeWith.var (methodTypeEnv name mh) thisVar name hlook₂,
              ?_, AssertionLogic.entails_refl Ds _, fun _ h ↦ ?_, fun _ h ↦ Or.inl h⟩
            · exact entails_and_mono
                (AssertionLogic.entails_hasType_of_refinesBody hb₂ hb₁ href_body)
                (AssertionLogic.entails_refl Ds _)
            · left
              simpa only [AssertionLogic.vars_and, AssertionLogic.vars_hasType,
                AssertionLogic.vars_varEq] using h
        | inr C =>
            have hne : x ≠ thisVar := by
              intro hx
              subst hx
              simp [methodTypeEnv, TypeEnv.lookup?] at hlook
            have hlook₂ : (methodTypeEnv name mh).lookup? x = some (Sum.inr C) := by
              simp only [methodTypeEnv_def, TypeEnv.lookup?_def, List.find?,
                beq_false_of_ne hne.symm] at hlook ⊢
              exact hlook
            refine ⟨_, _, ExprHasTypeWith.var (methodTypeEnv name mh) x (Sum.inr C) hlook₂,
              AssertionLogic.entails_refl Ds _, AssertionLogic.entails_refl Ds _,
              fun _ h ↦ Or.inl h, fun _ h ↦ Or.inl h⟩
    | _, _, _, _, _, .method _ e₀ C₀ m args decl₁ P₀ P'₀ Ps P's x'₀ xs' f₀ fargs
        hlook he₀ heargs hlen hnodup hfresh hf₀ hfargs =>
        have ih₀ := exprHasTypeWith_refinesLookup Ds href he₀
        have iha := exprHasTypeListWith_refinesLookup Ds href heargs
        fun hf_spec ↦ by
        have hf₀_spec : ∀ v ∈ f₀, v ∉ allSpecVars Ds := fun v hv ↦
          hf_spec v (List.mem_append_left _ (List.mem_append_right _ hv))
        have hfargs_spec : ∀ v ∈ fargs, v ∉ allSpecVars Ds := fun v hv ↦
          hf_spec v (List.mem_append_right _ hv)
        have hx_spec : ∀ v ∈ x'₀ :: xs', v ∉ allSpecVars Ds := fun v hv ↦
          hf_spec v (List.mem_append_left _ (List.mem_append_left _ hv))
        obtain ⟨Q₀, Q'₀, hq₀, hkp₀, hkop₀, hv₀, hv'₀⟩ := ih₀ hf₀_spec
        obtain ⟨Qs, Q's, hqs, hkps, hkops, hvs, hv's⟩ := iha hfargs_spec
          (fun T hT ↦ by rcases List.mem_map.1 hT with ⟨C, _, rfl⟩; exact ⟨C, rfl⟩)
        have hlen_list := exprHasTypeListWith_length heargs
        have hfresh_sub : ∀ {Γ : TypeEnv} {decl : MethodDecl Formula},
            Ds.lookupMethod? (swapTargetType name C₀) m = some decl →
            RefinesMethod Ds decl₁ decl →
            Γ.vars = (methodTypeEnv (Sum.inl t) mh).vars →
            (∀ v ∈ x'₀ :: xs',
              v ≠ thisVar ∧ v ≠ resultVar ∧ v ∉ Γ.vars ∧
              v ∉ f₀ ∧ v ∉ fargs ∧
              v ∉ AssertionSyntax.vars Q₀ ∧ v ∉ AssertionSyntax.vars Q'₀ ∧
              (∀ Q ∈ Qs, v ∉ AssertionSyntax.vars Q) ∧
              (∀ Q' ∈ Q's, v ∉ AssertionSyntax.vars Q') ∧
              v ∉ AssertionSyntax.vars decl.header.spec.pre ∧
              v ∉ AssertionSyntax.vars decl.header.spec.post) ∧
            (∀ v ∈ f₀, v ∉ fargs ∧
              (∀ Q ∈ Qs, v ∉ AssertionSyntax.vars Q) ∧
              (∀ Q' ∈ Q's, v ∉ AssertionSyntax.vars Q') ∧
              v ∉ AssertionSyntax.vars decl.header.spec.pre ∧
              v ∉ AssertionSyntax.vars decl.header.spec.post) ∧
            (∀ v ∈ fargs,
              v ∉ AssertionSyntax.vars Q₀ ∧ v ∉ AssertionSyntax.vars Q'₀ ∧
              v ∉ AssertionSyntax.vars decl.header.spec.pre ∧
              v ∉ AssertionSyntax.vars decl.header.spec.post) := by
          intro Γ decl hlook₂ _ hΓv
          refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
          · rcases hfresh v hv with
              ⟨hn_this, hn_res, hn_Γ, hn_f₀, hn_fa, hn_P₀, hn_P'₀, hn_Ps, hn_P's, _, _⟩
            have hvx : v ∉ allSpecVars Ds := hx_spec v hv
            refine ⟨hn_this, hn_res, hΓv ▸ hn_Γ, hn_f₀, hn_fa, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro hm
              rcases hv₀ v hm with hP | hDs | hF
              · exact hn_P₀ hP
              · exact hvx hDs
              · exact hn_f₀ hF
            · intro hm
              rcases hv'₀ v hm with hP | hDs | hF
              · exact hn_P'₀ hP
              · exact hvx hDs
              · exact hn_f₀ hF
            · exact not_mem_vars_forall_of_subset hvs hn_fa hvx hn_Ps
            · exact not_mem_vars_forall_of_subset hv's hn_fa hvx hn_P's
            · exact fun hm ↦ hvx (mem_allSpecVars_of_lookupMethod? hlook₂ (Or.inl hm))
            · exact fun hm ↦ hvx (mem_allSpecVars_of_lookupMethod? hlook₂ (Or.inr hm))
          · rcases hf₀ v hv with ⟨hn_fa, hn_Ps, hn_P's, _, _⟩
            have hv0 : v ∉ allSpecVars Ds := hf₀_spec v hv
            refine ⟨hn_fa, not_mem_vars_forall_of_subset hvs hn_fa hv0 hn_Ps,
              not_mem_vars_forall_of_subset hv's hn_fa hv0 hn_P's,
              fun hm ↦ hv0 (mem_allSpecVars_of_lookupMethod? hlook₂ (Or.inl hm)),
              fun hm ↦ hv0 (mem_allSpecVars_of_lookupMethod? hlook₂ (Or.inr hm))⟩
          · rcases hfargs v hv with ⟨hn_P₀, hn_P'₀, _, _⟩
            have hva : v ∉ allSpecVars Ds := hfargs_spec v hv
            refine ⟨?_, ?_,
              fun hm ↦ hva (mem_allSpecVars_of_lookupMethod? hlook₂ (Or.inl hm)),
              fun hm ↦ hva (mem_allSpecVars_of_lookupMethod? hlook₂ (Or.inr hm))⟩
            · intro hm
              rcases hv₀ v hm with hP | hDs | hF
              · exact hn_P₀ hP
              · exact hva hDs
              · exact (hf₀ v hF).1 hv
            · intro hm
              rcases hv'₀ v hm with hP | hDs | hF
              · exact hn_P'₀ hP
              · exact hva hDs
              · exact (hf₀ v hF).1 hv
        cases C₀ with
        | inl u =>
            have htu : u = t := exprHasTypeWith_inl_inv Ds t
              (fun _ _ h ↦ (Sum.inl.inj (methodTypeEnv_lookup_inl h).2).symm) he₀ u rfl
            subst htu
            obtain ⟨decl₂, hlook₂, href_decl⟩ := href.2.1 m decl₁ hlook
            obtain ⟨hf₂, hf₀₂, hfargs₂⟩ := hfresh_sub hlook₂ href_decl rfl
            have hparam_eq : decl₂.header.paramTypes.map (Sum.inr : ClassName → DeclName) =
                decl₁.header.paramTypes.map (Sum.inr : ClassName → DeclName) := by
              rw [href_decl.2.2.1]
            have hret_eq : (Sum.inr decl₂.header.retType : DeclName) =
                Sum.inr decl₁.header.retType := by
              rw [href_decl.2.1]
            have hlen_p : xs'.length = decl₁.header.params.length := by
              have hl := hlen_list.1
              simp only [MethodHeader.paramTypes, List.length_map] at hl
              exact hlen.trans hl
            have hdisj_xs : ∀ w ∈ xs', w ≠ thisVar ∧ w ≠ resultVar ∧
                w ∉ AssertionSyntax.vars decl₁.header.spec.pre ∧
                w ∉ AssertionSyntax.vars decl₁.header.spec.post ∧
                w ∉ AssertionSyntax.vars decl₂.header.spec.pre ∧
                w ∉ AssertionSyntax.vars decl₂.header.spec.post := by
              intro w hw
              rcases hfresh w (List.mem_cons_of_mem _ hw) with
                ⟨hn_this, hn_res, _, _, _, _, _, _, _, hn_pre, hn_post⟩
              have hws := hx_spec w (List.mem_cons_of_mem _ hw)
              exact ⟨hn_this, hn_res, hn_pre, hn_post,
                fun hm ↦ hws (mem_allSpecVars_of_lookupMethod? hlook₂ (Or.inl hm)),
                fun hm ↦ hws (mem_allSpecVars_of_lookupMethod? hlook₂ (Or.inr hm))⟩
            have hspec_ref := refinesMethod_callRename_spec Ds (x'₀ := x'₀) href_decl hlen_p
              ((List.nodup_cons.1 hnodup).2) hdisj_xs
            refine ⟨methodCallKnowledge decl₂ Q₀ Qs x'₀ xs',
              methodCallObligation decl₂ Q'₀ Q's x'₀ xs',
              hret_eq ▸ ExprHasTypeWith.method (methodTypeEnv name mh) e₀
                (swapTargetType name (Sum.inl u))
                m args decl₂ Q₀ Q'₀ Qs Q's x'₀ xs' f₀ fargs
                hlook₂ hq₀ (hparam_eq ▸ hqs) hlen hnodup hf₂ hf₀₂ hfargs₂, ?_, ?_, ?_, ?_⟩
            · simp only [methodCallKnowledge]
              refine entails_and_mono ?_ (entails_and_mono (AssertionLogic.entails_rename _ hkp₀)
                (entails_and_mono
                  (entails_foldAnd_of_pointwise (pointwiseEntails_renameArgKnowledge xs' hkps))
                  (entails_imp_mono hspec_ref.1 hspec_ref.2)))
              rw [href_decl.2.1]
              exact AssertionLogic.entails_refl Ds _
            · simp only [methodCallObligation]
              exact entails_and_mono hkop₀
                (entails_and_mono (entails_foldAnd_of_pointwise hkops) hspec_ref.1)
            · intro w hw
              simp only [methodCallKnowledge, AssertionLogic.vars_and, AssertionLogic.vars_hasType,
                AssertionLogic.vars_imp] at hw
              rcases hw with rfl | hw₁ | hw₂ | hw₃
              · left
                simp only [methodCallKnowledge, AssertionLogic.vars_and,
                  AssertionLogic.vars_hasType]
                exact Or.inl trivial
              · rw [AssertionLogic.vars_rename] at hw₁
                rcases hw₁ with ⟨v, hv, rfl⟩
                rcases hv₀ v hv with hP₀ | hDs | hf0m
                · left
                  simp only [methodCallKnowledge, AssertionLogic.vars_and]
                  right; left
                  rw [AssertionLogic.vars_rename]
                  exact ⟨v, hP₀, rfl⟩
                · by_cases hres : v = resultVar
                  · subst hres
                    simp only [substOneVar, ↓reduceIte]
                    exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_left _
                      List.mem_cons_self)))
                  · simp only [substOneVar, hres, ↓reduceIte]
                    exact Or.inr (Or.inl hDs)
                · by_cases hres : v = resultVar
                  · subst hres
                    simp only [substOneVar, ↓reduceIte]
                    exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_left _
                      List.mem_cons_self)))
                  · simp only [substOneVar, hres, ↓reduceIte]
                    exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_right _ hf0m)))
              · rcases vars_foldAnd_renameArgKnowledge_subset
                  (fun x hx ↦ List.mem_cons_of_mem _ hx) hvs w hw₂ with hPs | hDs | hF
                · left
                  simp only [methodCallKnowledge, AssertionLogic.vars_and]
                  exact Or.inr (Or.inr (Or.inl hPs))
                · exact Or.inr (Or.inl hDs)
                · rcases List.mem_append.1 hF with hx | hfa
                  · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_left _ hx)))
                  · exact Or.inr (Or.inr (List.mem_append_right _ hfa))
              · rcases hw₃ with hpre | hpost
                · rcases callRenameMap_vars_mem hlook₂ (Or.inl rfl) hpre with hDs | hx
                  · exact Or.inr (Or.inl hDs)
                  · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_left _ hx)))
                · rcases callRenameMap_vars_mem hlook₂ (Or.inr rfl) hpost with hDs | hx
                  · exact Or.inr (Or.inl hDs)
                  · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_left _ hx)))
            · intro w hw
              simp only [methodCallObligation, AssertionLogic.vars_and] at hw
              rcases hw with hw₀ | hw₁ | hw₂
              · rcases hv'₀ w hw₀ with hP | hDs | hf0m
                · left
                  simp only [methodCallObligation, AssertionLogic.vars_and]
                  exact Or.inl hP
                · exact Or.inr (Or.inl hDs)
                · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_right _ hf0m)))
              · rcases vars_foldAnd_subset_of_forall₂ hv's w hw₁ with hP | hDs | hfa
                · left
                  simp only [methodCallObligation, AssertionLogic.vars_and]
                  exact Or.inr (Or.inl hP)
                · exact Or.inr (Or.inl hDs)
                · exact Or.inr (Or.inr (List.mem_append_right _ hfa))
              · rcases callRenameMap_vars_mem hlook₂ (Or.inl rfl) hw₂ with hDs | hx
                · exact Or.inr (Or.inl hDs)
                · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_left _ hx)))
        | inr C_cls =>
            obtain ⟨hf₂, hf₀₂, hfargs₂⟩ :=
              hfresh_sub hlook (refinesMethod_refl Ds decl₁) rfl
            refine ⟨methodCallKnowledge decl₁ Q₀ Qs x'₀ xs',
              methodCallObligation decl₁ Q'₀ Q's x'₀ xs',
              ExprHasTypeWith.method (methodTypeEnv name mh) e₀ (Sum.inr C_cls)
                m args decl₁ Q₀ Q'₀ Qs Q's x'₀ xs' f₀ fargs
                hlook hq₀ hqs hlen hnodup hf₂ hf₀₂ hfargs₂, ?_, ?_, ?_, ?_⟩
            · simp only [methodCallKnowledge]
              exact entails_and_mono (AssertionLogic.entails_refl Ds _)
                (entails_and_mono (AssertionLogic.entails_rename _ hkp₀)
                  (entails_and_mono
                    (entails_foldAnd_of_pointwise (pointwiseEntails_renameArgKnowledge xs' hkps))
                    (AssertionLogic.entails_refl Ds _)))
            · simp only [methodCallObligation]
              exact entails_and_mono hkop₀
                (entails_and_mono (entails_foldAnd_of_pointwise hkops)
                  (AssertionLogic.entails_refl Ds _))
            · intro w hw
              simp only [methodCallKnowledge, AssertionLogic.vars_and] at hw
              rcases hw with hw_ty | hw₁ | hw₂ | hw_sp
              · left
                simp only [methodCallKnowledge, AssertionLogic.vars_and]
                exact Or.inl hw_ty
              · rw [AssertionLogic.vars_rename] at hw₁
                rcases hw₁ with ⟨v, hv, rfl⟩
                rcases hv₀ v hv with hP₀ | hDs | hf0m
                · left
                  simp only [methodCallKnowledge, AssertionLogic.vars_and]
                  right; left
                  rw [AssertionLogic.vars_rename]
                  exact ⟨v, hP₀, rfl⟩
                · by_cases hres : v = resultVar
                  · subst hres
                    simp only [substOneVar, ↓reduceIte]
                    exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_left _
                      List.mem_cons_self)))
                  · simp only [substOneVar, hres, ↓reduceIte]
                    exact Or.inr (Or.inl hDs)
                · by_cases hres : v = resultVar
                  · subst hres
                    simp only [substOneVar, ↓reduceIte]
                    exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_left _
                      List.mem_cons_self)))
                  · simp only [substOneVar, hres, ↓reduceIte]
                    exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_right _ hf0m)))
              · rcases vars_foldAnd_renameArgKnowledge_subset
                  (fun x hx ↦ List.mem_cons_of_mem _ hx) hvs w hw₂ with hPs | hDs | hF
                · left
                  simp only [methodCallKnowledge, AssertionLogic.vars_and]
                  exact Or.inr (Or.inr (Or.inl hPs))
                · exact Or.inr (Or.inl hDs)
                · rcases List.mem_append.1 hF with hx | hfa
                  · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_left _ hx)))
                  · exact Or.inr (Or.inr (List.mem_append_right _ hfa))
              · left
                simp only [methodCallKnowledge, AssertionLogic.vars_and]
                exact Or.inr (Or.inr (Or.inr hw_sp))
            · intro w hw
              simp only [methodCallObligation, AssertionLogic.vars_and] at hw
              rcases hw with hw₀ | hw₁ | hw₂
              · rcases hv'₀ w hw₀ with hP | hDs | hf0m
                · left
                  simp only [methodCallObligation, AssertionLogic.vars_and]
                  exact Or.inl hP
                · exact Or.inr (Or.inl hDs)
                · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_right _ hf0m)))
              · rcases vars_foldAnd_subset_of_forall₂ hv's w hw₁ with hP | hDs | hfa
                · left
                  simp only [methodCallObligation, AssertionLogic.vars_and]
                  exact Or.inr (Or.inl hP)
                · exact Or.inr (Or.inl hDs)
                · exact Or.inr (Or.inr (List.mem_append_right _ hfa))
              · left
                simp only [methodCallObligation, AssertionLogic.vars_and]
                exact Or.inr (Or.inr hw₂)
    | _, _, _, _, _, .new _ C body args Ps P's xs' fargs
        hlook heargs hlen hnodup hfresh hfargs =>
        have iha := exprHasTypeListWith_refinesLookup Ds href heargs
        fun hf_spec ↦ by
        have hfargs_spec : ∀ v ∈ fargs, v ∉ allSpecVars Ds := fun v hv ↦
          hf_spec v (List.mem_append_right _ hv)
        obtain ⟨Qs, Q's, hqs, hkps, hkops, hvs, hv's⟩ := iha hfargs_spec
          (fun T hT ↦ by rcases List.mem_map.1 hT with ⟨g, _, rfl⟩; exact ⟨g.retType, rfl⟩)
        have hfresh₂ : ∀ v ∈ xs',
            v ≠ thisVar ∧ v ≠ resultVar ∧ v ∉ (methodTypeEnv name mh).vars ∧
            v ∉ fargs ∧
            (∀ Q ∈ Qs, v ∉ AssertionSyntax.vars Q) ∧
            (∀ Q' ∈ Q's, v ∉ AssertionSyntax.vars Q') ∧
            (∀ g ∈ body.getters,
              v ∉ AssertionSyntax.vars g.spec.pre ∧
              v ∉ AssertionSyntax.vars g.spec.post) := by
          intro v hv
          rcases hfresh v hv with ⟨hn_this, hn_res, hn_Γ, hn_fa, hn_Ps, hn_P's, hn_g⟩
          have hvs_spec : v ∉ allSpecVars Ds := hf_spec v (List.mem_append_left _ hv)
          refine ⟨hn_this, hn_res, hn_Γ, hn_fa,
            not_mem_vars_forall_of_subset hvs hn_fa hvs_spec hn_Ps,
            not_mem_vars_forall_of_subset hv's hn_fa hvs_spec hn_P's,
            hn_g⟩
        refine ⟨newObjKnowledge C body.getters Qs xs', newObjObligation body.getters Q's,
          ExprHasTypeWith.new (methodTypeEnv name mh) C body args Qs Q's xs' fargs
            hlook hqs hlen hnodup hfresh₂ hfargs, ?_, ?_, ?_, ?_⟩
        · simp only [newObjKnowledge]
          exact entails_and_mono (AssertionLogic.entails_refl Ds _)
            (entails_foldAnd_of_pointwise
              (pointwiseEntails_newConstructorKnowledge body.getters xs' hkps))
        · simp only [newObjObligation]
          exact entails_and_mono (entails_foldAnd_of_pointwise hkops)
            (AssertionLogic.entails_refl Ds _)
        · intro w hw
          simp only [newObjKnowledge, AssertionLogic.vars_and] at hw
          rcases hw with hw_ty | hw_k
          · left
            simp only [newObjKnowledge, AssertionLogic.vars_and]
            exact Or.inl hw_ty
          · rcases vars_foldAnd_newConstructorKnowledge_subset
              (fun _ hx ↦ hx) hvs w hw_k with hPs | hDs | hF
            · left
              simp only [newObjKnowledge, AssertionLogic.vars_and]
              exact Or.inr hPs
            · exact Or.inr (Or.inl hDs)
            · exact Or.inr (Or.inr hF)
        · intro w hw
          simp only [newObjObligation, AssertionLogic.vars_and] at hw
          rcases hw with hw₁ | hw₂
          · rcases vars_foldAnd_subset_of_forall₂ hv's w hw₁ with hP | hDs | hF
            · left
              simp only [newObjObligation, AssertionLogic.vars_and]
              exact Or.inl hP
            · exact Or.inr (Or.inl hDs)
            · exact Or.inr (Or.inr (List.mem_append_right _ hF))
          · left
            simp only [newObjObligation, AssertionLogic.vars_and]
            exact Or.inr hw₂
    | _, _, _, _, _, .sub _ e C' C P₁ P'₁ fresh he hsub =>
        have ih := exprHasTypeWith_refinesLookup Ds href he
        fun hf_spec ↦ by
        obtain ⟨P₂, P'₂, he₂, hkp, hkop, hv, hv'⟩ := ih hf_spec
        cases C with
        | inl u =>
            have hC' : C' = Sum.inl u := instanceOf_inl_iff hsub
            subst hC'
            exact ⟨P₂, P'₂, he₂, hkp, hkop, hv, hv'⟩
        | inr C_cls =>
            cases C' with
            | inl u =>
                have htu : u = t := exprHasTypeWith_inl_inv Ds t
                  (fun _ _ h ↦ (Sum.inl.inj (methodTypeEnv_lookup_inl h).2).symm) he u rfl
                subst htu
                have hsub₂ := href.1 C_cls hsub
                exact ⟨P₂, P'₂,
                  ExprHasTypeWith.sub (methodTypeEnv name mh) e name (Sum.inr C_cls) P₂ P'₂ fresh
                    he₂ hsub₂,
                  hkp, hkop, hv, hv'⟩
            | inr C'_cls =>
                exact ⟨P₂, P'₂,
                  ExprHasTypeWith.sub (methodTypeEnv name mh) e (Sum.inr C'_cls) (Sum.inr C_cls)
                    P₂ P'₂ fresh he₂ hsub,
                  hkp, hkop, hv, hv'⟩

  private theorem exprHasTypeListWith_refinesLookup (Ds : DeclTable Formula)
      {t : TraitName} {name : DeclName} {mh : MethodHeader Formula}
      (href : RefinesLookup Ds name (Sum.inl t)) :
      ∀ {es : List TraitExprSyntax} {Ts : List DeclName}
        {Ps₁ P's₁ : List Formula} {fresh : List VarName},
        ExprHasTypeListWith Ds (methodTypeEnv (Sum.inl t) mh) es Ts Ps₁ P's₁ fresh →
        (∀ v ∈ fresh, v ∉ allSpecVars Ds) →
        (∀ T ∈ Ts, ∃ C : ClassName, T = Sum.inr C) →
        ∃ Ps₂ P's₂ : List Formula,
          ExprHasTypeListWith Ds (methodTypeEnv name mh) es Ts Ps₂ P's₂ fresh ∧
          PointwiseEntails Ds Ps₂ Ps₁ ∧
          PointwiseEntails Ds P's₁ P's₂ ∧
          List.Forall₂
            (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q →
              w ∈ AssertionSyntax.vars P ∨ w ∈ allSpecVars Ds ∨ w ∈ fresh)
            Ps₂ Ps₁ ∧
          List.Forall₂
            (fun Q' P' ↦ ∀ w, w ∈ AssertionSyntax.vars Q' →
              w ∈ AssertionSyntax.vars P' ∨ w ∈ allSpecVars Ds ∨ w ∈ fresh)
            P's₂ P's₁
    | _, _, _, _, _, .nil _ => fun _ _ ↦
        ⟨[], [], ExprHasTypeListWith.nil _, .nil, .nil, .nil, .nil⟩
    | _, _, _, _, _, .cons (f₀ := f₀) (frest := frest) he hes hf₀ hfrest =>
        have ih := exprHasTypeWith_refinesLookup Ds href he
        have ihs := exprHasTypeListWith_refinesLookup Ds href hes
        fun hf_spec hTs ↦ by
        obtain ⟨C, rfl⟩ := hTs _ List.mem_cons_self
        have hf₀_spec : ∀ v ∈ f₀, v ∉ allSpecVars Ds :=
          fun v hv ↦ hf_spec v (List.mem_append_left _ hv)
        have hfr_spec : ∀ v ∈ frest, v ∉ allSpecVars Ds :=
          fun v hv ↦ hf_spec v (List.mem_append_right _ hv)
        obtain ⟨P₂, P'₂, he₂, hkp, hkop, hv, hv'⟩ := ih hf₀_spec
        obtain ⟨Ps₂, P's₂, hes₂, hkps, hkops, hvs, hv's⟩ :=
          ihs hfr_spec (fun T' hT' ↦ hTs T' (List.mem_cons_of_mem _ hT'))
        have hf₀₂ : ∀ v ∈ f₀, v ∉ frest ∧
            (∀ Q ∈ Ps₂, v ∉ AssertionSyntax.vars Q) ∧
            (∀ Q' ∈ P's₂, v ∉ AssertionSyntax.vars Q') := fun v hvmem ↦
          ⟨(hf₀ v hvmem).1,
            not_mem_vars_forall_of_subset hvs (hf₀ v hvmem).1 (hf₀_spec v hvmem)
              (hf₀ v hvmem).2.1,
            not_mem_vars_forall_of_subset hv's (hf₀ v hvmem).1 (hf₀_spec v hvmem)
              (hf₀ v hvmem).2.2⟩
        have hfrest₂ : ∀ v ∈ frest,
            v ∉ AssertionSyntax.vars P₂ ∧ v ∉ AssertionSyntax.vars P'₂ := by
          intro v hvmem
          have hva := hfr_spec v hvmem
          have hf0ne : v ∉ f₀ := fun hm ↦ (hf₀ v hm).1 hvmem
          refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
          · rcases hv v hm with hP | hDs | hf
            · exact (hfrest v hvmem).1 hP
            · exact hva hDs
            · exact hf0ne hf
          · rcases hv' v hm with hP | hDs | hf
            · exact (hfrest v hvmem).2 hP
            · exact hva hDs
            · exact hf0ne hf
        have hv_sub : ∀ w, w ∈ AssertionSyntax.vars P₂ →
            w ∈ AssertionSyntax.vars _ ∨ w ∈ allSpecVars Ds ∨ w ∈ f₀ ++ frest := fun w hm ↦ by
          rcases hv w hm with hP | hDs | hf
          · exact Or.inl hP
          · exact Or.inr (Or.inl hDs)
          · exact Or.inr (Or.inr (List.mem_append_left _ hf))
        have hv'_sub : ∀ w, w ∈ AssertionSyntax.vars P'₂ →
            w ∈ AssertionSyntax.vars _ ∨ w ∈ allSpecVars Ds ∨ w ∈ f₀ ++ frest := fun w hm ↦ by
          rcases hv' w hm with hP | hDs | hf
          · exact Or.inl hP
          · exact Or.inr (Or.inl hDs)
          · exact Or.inr (Or.inr (List.mem_append_left _ hf))
        have hvs_sub := List.Forall₂.imp
          (S := fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q →
            w ∈ AssertionSyntax.vars P ∨ w ∈ allSpecVars Ds ∨ w ∈ f₀ ++ frest)
          (fun _ _ h w hm ↦ by
            rcases h w hm with hP | hDs | hf
            · exact Or.inl hP
            · exact Or.inr (Or.inl hDs)
            · exact Or.inr (Or.inr (List.mem_append_right _ hf)))
          hvs
        have hv's_sub := List.Forall₂.imp
          (S := fun Q' P' ↦ ∀ w, w ∈ AssertionSyntax.vars Q' →
            w ∈ AssertionSyntax.vars P' ∨ w ∈ allSpecVars Ds ∨ w ∈ f₀ ++ frest)
          (fun _ _ h w hm ↦ by
            rcases h w hm with hP | hDs | hf
            · exact Or.inl hP
            · exact Or.inr (Or.inl hDs)
            · exact Or.inr (Or.inr (List.mem_append_right _ hf)))
          hv's
        exact ⟨P₂ :: Ps₂, P'₂ :: P's₂,
          ExprHasTypeListWith.cons he₂ hes₂ hf₀₂ hfrest₂,
          .cons hkp hkps, .cons hkop hkops, .cons hv_sub hvs_sub, .cons hv'_sub hv's_sub⟩
end

/-- Transfers `MethodOK Ds (Sum.inl t) m` to `MethodOK Ds name m` along `RefinesLookup`. -/
theorem methodOK_of_refinesLookup (Ds : DeclTable Formula)
    {t : TraitName} {name : DeclName} (href : RefinesLookup Ds name (Sum.inl t))
    {m : MethodDecl Formula} (hm : MethodOK Ds (Sum.inl t) m) :
    MethodOK Ds name m := by
  cases hm with
  | abstract mh => exact MethodOK.abstract mh
  | concrete mh e P₁ P'₁ fresh he hfresh_spec hent =>
      obtain ⟨_, hprop_fr⟩ := exprHasTypeWith_fresh_props Ds he
      let avoid : List VarName :=
        thisVar :: resultVar :: (methodTypeEnv (Sum.inl t) mh).vars ++ fresh ++
        AssertionSyntax.vars mh.spec.pre ++ AssertionSyntax.vars mh.spec.post ++
        AssertionSyntax.vars P₁ ++ AssertionSyntax.vars P'₁ ++ allSpecVars Ds
      obtain ⟨fresh', hlen', hnd', hdisj'⟩ := exists_fresh_vars avoid fresh.length
      have ha_sub : ∀ {w}, w ∉ avoid →
          w ≠ thisVar ∧ w ≠ resultVar ∧ w ∉ (methodTypeEnv (Sum.inl t) mh).vars ∧
          w ∉ fresh ∧ w ∉ AssertionSyntax.vars mh.spec.pre ∧
          w ∉ AssertionSyntax.vars mh.spec.post ∧ w ∉ allSpecVars Ds := by
        intro w hw
        have hmem : ∀ h : w ∈ avoid, False := hw
        refine ⟨fun h ↦ hmem (by simp [avoid, h]), fun h ↦ hmem (by simp [avoid, h]),
          fun h ↦ hmem (by simp [avoid, h]), fun h ↦ hmem (by simp [avoid, h]),
          fun h ↦ hmem (by simp [avoid, h]), fun h ↦ hmem (by simp [avoid, h]),
          fun h ↦ hmem (by simp [avoid, h])⟩
      let σ := applyRenamePairs (List.zip fresh fresh')
      have hmem_fresh' : ∀ v ∈ fresh, σ v ∈ fresh' := fun v hv ↦
        applyRenamePairs_mem_right_of_mem hlen'.symm hv
      have hσ_not_fresh : ∀ u, u ∉ fresh → σ u = u := fun u hu ↦ applyRenamePairs_not_mem_fst hu
      have hσ_this : σ thisVar = thisVar :=
        hσ_not_fresh thisVar (fun hm ↦ (hprop_fr thisVar hm).1 rfl)
      have hσ_res : σ resultVar = resultVar :=
        hσ_not_fresh resultVar (fun hm ↦ (hprop_fr resultVar hm).2.1 rfl)
      have hσ_Γ : ∀ w ∈ (methodTypeEnv (Sum.inl t) mh).vars, σ w = w := fun w hw ↦
        hσ_not_fresh w (fun hm ↦ (hprop_fr w hm).2.2 hw)
      have hfr_neq : ∀ v ∈ fresh,
          σ v ≠ thisVar ∧ σ v ≠ resultVar ∧
          ∀ g ∈ (methodTypeEnv (Sum.inl t) mh).vars, σ v ≠ g := by
        intro v hv
        obtain ⟨h1, h2, h3, _, _, _, _⟩ := ha_sub (hdisj' (σ v) (hmem_fresh' v hv))
        exact ⟨h1, h2, fun g hg heq ↦ h3 (heq ▸ hg)⟩
      have hinj_fresh : ∀ v ∈ fresh, ∀ u,
          (u = thisVar ∨ u = resultVar ∨ u ∈ (methodTypeEnv (Sum.inl t) mh).vars ∨
            u ∈ fresh ∨ u ∈ allSpecVars Ds) →
          σ u = σ v → u = v := by
        intro v hv u hu_dom heq
        have hmem_σv : σ v ∈ fresh' := hmem_fresh' v hv
        have ha := ha_sub (hdisj' (σ v) hmem_σv)
        by_cases hu : u ∈ fresh
        · exact applyRenamePairs_inj_on hnd' hlen'.symm hu hv heq
        · rw [hσ_not_fresh u hu] at heq
          exfalso
          rcases hu_dom with rfl | rfl | hΓu | hfu | hdsu
          · exact ha.1 heq.symm
          · exact ha.2.1 heq.symm
          · exact ha.2.2.1 (heq ▸ hΓu)
          · exact hu hfu
          · exact ha.2.2.2.2.2.2 (heq ▸ hdsu)
      have hspec_fr : ∀ v ∈ fresh, σ v ∉ allSpecVars Ds := fun v hv hm ↦
        (ha_sub (hdisj' (σ v) (hmem_fresh' v hv))).2.2.2.2.2.2 hm
      have he_ren := exprHasTypeWith_rename Ds σ hσ_this hσ_res hσ_Γ he hfr_neq hinj_fresh
        hspec_fr (fun u _ hnu ↦ hσ_not_fresh u hnu)
      have hfresh_map_spec : ∀ v ∈ fresh.map σ,
          v ∉ AssertionSyntax.vars mh.spec.pre ∧ v ∉ AssertionSyntax.vars mh.spec.post := by
        intro v' hv'
        rcases List.mem_map.1 hv' with ⟨v, hv, rfl⟩
        obtain ⟨_, _, _, _, h5, h6, _⟩ := ha_sub (hdisj' (σ v) (hmem_fresh' v hv))
        exact ⟨h5, h6⟩
      have hfresh_map_all : ∀ v ∈ fresh.map σ, v ∉ allSpecVars Ds := by
        intro v' hv'
        rcases List.mem_map.1 hv' with ⟨v, hv, rfl⟩
        exact hspec_fr v hv
      obtain ⟨P₂, P'₂, he₂, hkp, hkop, _, _⟩ :=
        exprHasTypeWith_refinesLookup Ds href he_ren hfresh_map_all
      have hent_ren := AssertionLogic.entails_rename σ hent
      simp only [AssertionLogic.rename_and] at hent_ren
      have hΓ_fix : AssertionSyntax.rename σ (methodTypeEnv (Sum.inl t) mh).toFormula =
          (methodTypeEnv (Sum.inl t) mh).toFormula :=
        (AssertionLogic.rename_congr_vars (Formula := Formula) (ρ₂ := id)
          fun w hw ↦ hσ_Γ w (vars_typeEnv_toFormula _ hw)).trans (AssertionLogic.rename_id _)
      have hpre_fix : AssertionSyntax.rename σ mh.spec.pre = mh.spec.pre :=
        (AssertionLogic.rename_congr_vars (ρ₂ := id)
          fun w hw ↦ hσ_not_fresh w (fun hm ↦ (hfresh_spec w hm).1 hw)).trans
          (AssertionLogic.rename_id _)
      have hpost_fix : AssertionSyntax.rename σ mh.spec.post = mh.spec.post :=
        (AssertionLogic.rename_congr_vars (ρ₂ := id)
          fun w hw ↦ hσ_not_fresh w (fun hm ↦ (hfresh_spec w hm).2 hw)).trans
          (AssertionLogic.rename_id _)
      rw [hΓ_fix, hpre_fix, hpost_fix] at hent_ren
      obtain ⟨b₁, b₂, hb₁, hb₂, href_body⟩ := href.2.2
      have hΓ_ent : AssertionEntails.entails Ds (methodTypeEnv name mh).toFormula
          (methodTypeEnv (Sum.inl t) mh).toFormula := by
        rw [TypeEnv.toFormula_def, TypeEnv.toFormula_def, methodTypeEnv_def, methodTypeEnv_def]
        simp only [List.map_cons, foldAnd_cons]
        exact entails_and_mono (AssertionLogic.entails_hasType_of_refinesBody hb₂ hb₁ href_body)
          (AssertionLogic.entails_refl Ds _)
      refine MethodOK.concrete mh e P₂ P'₂ (fresh.map σ) he₂ hfresh_map_spec ?_
      exact AssertionLogic.entails_trans
        (entails_and_mono hΓ_ent (entails_and_mono (AssertionLogic.entails_refl Ds _) hkp))
        (AssertionLogic.entails_trans hent_ren
          (entails_and_mono hkop (AssertionLogic.entails_refl Ds _)))

end LookupRefinement

end Papers.arxiv_2211_15261
