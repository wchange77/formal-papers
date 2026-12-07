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

public import Papers.arxiv_2211_15261.TraitCaseStudyVerification

/-!
# TraitCbC Incremental Construction, Conflict Resolution, and Reduction Traces

Formalizes the incremental `TraitCbC` process instantiation (`theorem:cbcsound`), `makeAbstract`
conflict resolution (`lemma:makeAbstract`), and small-step call-by-value operational reduction
traces (`f:reduction`) of Sections 4.1--4.3 of Runge, Bordis, Potanin, Thüm, and Schaefer
(*Flexible Correct-by-Construction Programming*, `arXiv:2211.15261`, LMCS 19(2:16), 2023).

## Main declarations

- `Papers.arxiv_2211_15261.cbcIncremental_wellFormed`,
  `Papers.arxiv_2211_15261.maxE_cbcProcess_wellFormed`: well-formedness (`WellFormedDecls`)
  checks on multi-trait `cbcProcessDecls` chains, including the 4-trait `MaxE` chain
  (`Listings 5--9`).
- `Papers.arxiv_2211_15261.cbcDirectProcess_sound`,
  `Papers.arxiv_2211_15261.maxE_cbcProcess_sound`: direct instantiation of
  `Papers.arxiv_2211_15261.sound_cbc_process` (`theorem:cbcsound`) and end-to-end
  `ComposeBody` / `BodyOK` soundness of the 4-trait `MaxE` construction (`Listings 5--9`).
- `Papers.arxiv_2211_15261.composedMax_composeBody`,
  `Papers.arxiv_2211_15261.composedMax_bodyOK`: two-trait composition
  `ComposedMax = MaxElement1 + MaxElement2` (`Listings 11--12`) yielding `maxEClassBody` and
  `BodyOK maxEFlatTable (Sum.inr cMaxE) maxEClassBody`.
- `Papers.arxiv_2211_15261.conflictResolved_bodyOK`: concrete conflict resolution via
  `makeBodyAbstract` and `Papers.arxiv_2211_15261.makeAbstract_correct` (`lemma:makeAbstract`),
  together with conflict rejection and clean composition with `MaxETrait3`.
- `Papers.arxiv_2211_15261.maxE_reduces`, `Papers.arxiv_2211_15261.maxE_singleton_reduces`,
  `Papers.arxiv_2211_15261.maxE_triple_reduces`: multi-step call-by-value operational
  reduction traces (`ReduceSteps`, `f:reduction`) evaluating `new MaxE().maxElement(...)` to
  the exact maximum element.
- `Papers.arxiv_2211_15261.minE_reduces`, `Papers.arxiv_2211_15261.minE_singleton_reduces`,
  `Papers.arxiv_2211_15261.minE_triple_reduces`: multi-step call-by-value operational
  reduction traces (`ReduceSteps`, `f:reduction`) evaluating `new MinEClass().minElement(...)` to
  the exact minimum element.
-/

public section

namespace Papers.arxiv_2211_15261

section IncrementalCbCAndMakeAbstractExamples

/-- Initial abstract CbC trait `t₀` for `selectMax`. -/
@[expose] def tCbC0 : TraitName := ⟨"CbCSpecTrait"⟩
/-- First refinement trait `t₁` for `selectMax`. -/
@[expose] def tCbC1 : TraitName := ⟨"CbCStep1Trait"⟩
/-- Second refinement trait `t₂` implementing `selectHelper`. -/
@[expose] def tCbC2 : TraitName := ⟨"CbCStep2Trait"⟩
/-- Target class `C = t₀ + t₁ + t₂` of the incremental CbC process. -/
@[expose] def cCbCClass : ClassName := ⟨"CbCMaxPairClass"⟩

/-- Specification header for `selectMax(Num x, Num y)`. -/
@[expose] def mhSelectMax : MethodHeader FOLFormula :=
  mkHeader .top (orderSpec true "x" "y") cNum "selectMax" [⟨cNum, "x"⟩, ⟨cNum, "y"⟩]

/-- Specification header for `selectHelper(Num x, Num y)`. -/
@[expose] def mhSelectHelper : MethodHeader FOLFormula :=
  mkHeader .top (orderSpec true "x" "y") cNum "selectHelper" [⟨cNum, "x"⟩, ⟨cNum, "y"⟩]

/-- First CbC construction step trait body `t₁`. -/
@[expose] def bCbCStep1 : TraitBody FOLFormula :=
  { isInterface := false
    interfaces := []
    methods :=
      [ ⟨mhSelectMax, some (.methodCall (.var thisVar) "selectHelper" [.var "x", .var "y"])⟩,
        ⟨mhSelectHelper, none⟩ ] }

/-- Second CbC construction step trait body `t₂`. -/
@[expose] def bCbCStep2 : TraitBody FOLFormula :=
  { isInterface := false
    interfaces := []
    methods :=
      [ ⟨mhSelectHelper, some (.methodCall (.var "x") "maxWith" [.var "y"])⟩ ] }

/-- Well-formedness (`WellFormedDecls`) verification on a multi-trait `cbcProcessDecls` chain
`t₀ = { selectMax; }, t₁ = { selectMax, selectHelper; }, t₂ = { selectHelper }` referencing
`maxWith` with target class `C = t₀ + t₁ + t₂`. -/
theorem cbcIncremental_wellFormed :
    let decls := cbcProcessDecls tCbC0 mhSelectMax
      [(tCbC1, bCbCStep1), (tCbC2, bCbCStep2)] cCbCClass
    WellFormedDecls decls := by
  dsimp only
  refine ⟨by decide, ⟨fun t ↦ Acc.intro t (fun t₂ hdep ↦ ?_)⟩, fun d hd ↦ ?_⟩
  · rcases hdep with ⟨E, hmem, ht₂⟩
    rw [cbcProcessDecls_def] at hmem
    simp only [List.mem_append, List.mem_cons, List.mem_map] at hmem
    rcases hmem with (h₀ | ⟨s, hs, heq⟩) | (hC | hnil)
    · cases h₀
      simp at ht₂
    · cases heq
      simp only [List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> simp at ht₂
    · injection hC with hname
      cases hname
    · cases hnil
  · rw [cbcProcessDecls_def] at hd
    simp only [List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at hd
    rcases hd with (rfl | ⟨s, hs, rfl⟩) | rfl
    · exact ⟨by decide, by decide, fun m hm ↦ by
        rcases List.mem_singleton.1 hm with rfl; exact ⟨by decide, by decide, by decide⟩⟩
    · rcases hs with rfl | rfl
      · exact ⟨by decide, by decide, fun m hm ↦ by
          simp only [bCbCStep1, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩⟩
      · exact ⟨by decide, by decide, fun m hm ↦ by
          rcases List.mem_singleton.1 hm with rfl; exact ⟨by decide, by decide, by decide⟩⟩
    · exact ⟨⟨trivial, trivial⟩, trivial⟩

/-- Direct application of `sound_cbc_process` (`theorem:cbcsound`) to a self-contained 2-step
incremental CbC trait chain. -/
theorem cbcDirectProcess_sound :
    let mhId : MethodHeader FOLFormula :=
      mkHeader .top (.varEq resultVar "x") cNum "idNum" [⟨cNum, "x"⟩]
    let mhHelper : MethodHeader FOLFormula :=
      mkHeader .top (.varEq resultVar "x") cNum "idHelper" [⟨cNum, "x"⟩]
    let s1 : TraitBody FOLFormula :=
      { isInterface := false, interfaces := [],
        methods :=
          [ ⟨mhId, some (.methodCall (.var thisVar) "idHelper" [.var "x"])⟩,
            ⟨mhHelper, none⟩ ] }
    let s2 : TraitBody FOLFormula :=
      { isInterface := false, interfaces := [],
        methods := [⟨mhHelper, some (.var "x")⟩] }
    let sFinal : TraitBody FOLFormula :=
      { isInterface := false, interfaces := [],
        methods :=
          [ ⟨mhId, some (.methodCall (.var thisVar) "idHelper" [.var "x"])⟩,
            ⟨mhHelper, some (.var "x")⟩ ] }
    let flat : DeclTable FOLFormula :=
      [ ⟨Sum.inl tCbC0, { isInterface := false, interfaces := [], methods := [⟨mhId, none⟩] }⟩,
        ⟨Sum.inl tCbC1, s1⟩,
        ⟨Sum.inl tCbC2, s2⟩,
        ⟨Sum.inr cCbCClass, sFinal⟩ ]
    ProgramOK flat ∧ BodyOK flat (Sum.inr cCbCClass) sFinal := by
  intro mhId mhHelper s1 s2 sFinal
  dsimp only
  let flat : DeclTable FOLFormula :=
    [ ⟨Sum.inl tCbC0, { isInterface := false, interfaces := [], methods := [⟨mhId, none⟩] }⟩,
      ⟨Sum.inl tCbC1, s1⟩,
      ⟨Sum.inl tCbC2, s2⟩,
      ⟨Sum.inr cCbCClass, sFinal⟩ ]
  have hproc := sound_cbc_process tCbC0 mhId [(tCbC1, s1), (tCbC2, s2)] cCbCClass (by decide)
    ⟨by decide, by decide, by decide⟩ (fun s hs ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨by decide, by decide, fun m hm ↦ by
          simp only [s1, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩⟩
      · exact ⟨by decide, by decide, fun m hm ↦ by
          rcases List.mem_singleton.1 hm with rfl
          exact ⟨by decide, by decide, by decide⟩⟩)
    (Ds' := flat)
  have hflat : FlattensProg
      (cbcProcessDecls tCbC0 mhId [(tCbC1, s1), (tCbC2, s2)] cCbCClass) flat := by
    refine List.Forall₂.cons ⟨rfl, flattensExpr_body_no_missing
      (b := { isInterface := false, interfaces := [], methods := [⟨mhId, none⟩] }) [] .nil
      (fun _ _ _ h ↦ by cases h) rfl (fun m hm ↦ by
        rcases List.mem_singleton.1 hm with rfl; exact MethodOK.abstract _),
      fun _ h _ ↦ by cases h⟩ ?_
    refine List.Forall₂.cons ⟨rfl, flattensExpr_body_no_missing (b := s1) [] .nil
      (fun _ _ _ h ↦ by cases h) rfl (fun m hm ↦ ?_), fun _ h _ ↦ by cases h⟩ ?_
    · simp only [s1, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · have htyp : ExprHasTypeWith flat (methodTypeEnv (Sum.inl tCbC1) mhId)
            (.methodCall (.var thisVar) "idHelper" [.var "x"]) (Sum.inr cNum) _ _ _ :=
          ExprHasTypeWith.method _ (.var thisVar) (Sum.inl tCbC1) "idHelper" [.var "x"]
            ⟨mhHelper, none⟩ _ _ [_] [_] "_t0" ["_x0"] [] [] rfl
            (ExprHasTypeWith.var _ thisVar (Sum.inl tCbC1) rfl)
            (ExprHasTypeListWith.cons (ExprHasTypeWith.var _ "x" (Sum.inr cNum) rfl)
              (ExprHasTypeListWith.nil _) (by decide) (by decide))
            rfl (by decide) (fun v hv ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl <;> repeat (first | refine ⟨?_, ?_⟩ | decide)) (by decide)
              (by decide)
        refine MethodOK.concrete mhId _ _ _ _ htyp (by decide) (FOLProof.semValid _ _ ?_)
        rintro ty _ benv env ⟨_, _, _, _, ⟨⟨_, hx0⟩, _⟩, himp⟩
        have hres := himp trivial
        exact ⟨⟨trivial, ⟨trivial, trivial⟩, trivial⟩, hres.trans hx0⟩
      · exact MethodOK.abstract _
    refine List.Forall₂.cons ⟨rfl, flattensExpr_body_no_missing (b := s2) [] .nil
      (fun _ _ _ h ↦ by cases h) rfl (fun m hm ↦ ?_), fun _ h _ ↦ by cases h⟩ ?_
    · rcases List.mem_singleton.1 hm with rfl
      refine MethodOK.concrete mhHelper (.var "x") _ _ []
        (ExprHasTypeWith.var _ "x" (Sum.inr cNum) rfl) (by decide) (FOLProof.semValid _ _ ?_)
      exact fun _ _ _ _ ⟨_, _, _, hres⟩ ↦ ⟨trivial, hres⟩
    refine List.Forall₂.cons ⟨rfl, ?_, fun _ h _ ↦ by
      cases h
      exact List.all_eq_true.1 rfl⟩ .nil
    have h01 : ComposeBody flat
        { isInterface := false, interfaces := [], methods := [⟨mhId, none⟩] } s1 s1 :=
      ⟨⟨rfl, rfl⟩, rfl, ComposeMethods.consShared _ _ _ [] _ _ rfl
        (ComposeMethod.concreteRight _ _ _ (refinesMethod_refl_local _)) (ComposeMethods.nil _)⟩
    have h012 : ComposeBody flat s1 s2 sFinal :=
      ⟨⟨rfl, rfl⟩, rfl,
        ComposeMethods.consOnly _ _ _ _ (by decide)
          (ComposeMethods.consShared _ _ _ _ _ _ rfl
            (ComposeMethod.concreteRight _ _ _ (refinesMethod_refl_local _))
            (ComposeMethods.nil _))⟩
    exact FlattensExpr.comp _ _ _ _ _
      (FlattensExpr.comp _ _ _ _ _
        (FlattensExpr.traitRef tCbC0 _ rfl)
        (FlattensExpr.traitRef tCbC1 _ rfl) h01)
      (FlattensExpr.traitRef tCbC2 _ rfl) h012
  obtain ⟨hok, hbody⟩ := hproc hflat
  exact ⟨hok, hbody sFinal (by simp [flat])⟩

/-- Conflict resolution via `makeAbstract` (`lemma:makeAbstract` / `makeAbstract_correct`):
given two concrete traits implementing `accessHead` (which cannot directly compose because
`ComposeMethod` rejects concrete-concrete conflicts), abstracting `accessHead` in one trait via
`makeBodyAbstract` produces a verified body `BodyOK` that composes cleanly with `MaxETrait3`. -/
theorem conflictResolved_bodyOK :
    let tAlt : TraitName := ⟨"AltAccessHeadTrait"⟩
    let tAbs : TraitName := ⟨"AbstractedAccessHeadTrait"⟩
    let bAlt : TraitBody FOLFormula :=
      { isInterface := false, interfaces := [],
        methods := [⟨mhAccessHead, some (.methodCall (.var "list") "element" [])⟩] }
    let bAbs : TraitBody FOLFormula :=
      { isInterface := false, interfaces := [], methods := [⟨mhAccessHead, none⟩] }
    let dsExt : DeclTable FOLFormula :=
      maxEFlatTable ++ [⟨Sum.inl tAlt, bAlt⟩, ⟨Sum.inl tAbs, bAbs⟩]
    makeBodyAbstract bAlt "accessHead" = some bAbs ∧
    BodyOK dsExt (Sum.inl tAbs) bAbs ∧
    ComposeBody dsExt bAbs maxETrait3 maxETrait3 ∧
    ¬ ∃ b, ComposeBody dsExt bAlt maxETrait3 b := by
  intro tAlt tAbs bAlt bAbs dsExt
  have hokAlt : BodyOK dsExt (Sum.inl tAlt) bAlt := by
    intro m hm
    rcases List.mem_singleton.1 hm with rfl
    have htyp : ExprHasTypeWith dsExt (methodTypeEnv (Sum.inl tAlt) mhAccessHead)
        (.methodCall (.var "list") "element" []) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var "list") (Sum.inr cList) "element" []
        ⟨mhElemIface, none⟩ _ _ [] [] "_l0" [] [] [] (by decide)
        (ExprHasTypeWith.var _ "list" (Sum.inr cList) rfl) (ExprHasTypeListWith.nil _)
        rfl (by decide) (fun v hv ↦ by
          rw [List.mem_singleton] at hv; subst hv
          repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    refine MethodOK.concrete mhAccessHead _ _ _ _ htyp (by decide) (FOLProof.semValid _ _ ?_)
    rintro ty _ benv env ⟨_, hpos, _, ⟨_, hl0⟩, _, himp⟩
    change env "_l0" = env "list" at hl0
    rcases hpos with ⟨h, t, hlist⟩
    have hpos0 : ∃ h' t', env "_l0" = .list h' t' := ⟨h, t, hl0.trans hlist⟩
    have hget := himp hpos0
    refine ⟨⟨trivial, trivial, hpos0⟩, ?_⟩
    change (env "list").evalGetter? "element" = some (env "result")
    rw [← hl0]
    exact hget
  refine ⟨rfl, makeAbstract_correct dsExt tAlt (Sum.inl tAbs) "accessHead" bAlt bAbs
    rfl rfl hokAlt rfl, ?_, ?_⟩
  · refine ⟨⟨rfl, rfl⟩, rfl, ComposeMethods.consShared _ _ _ [] _ _ rfl
      (ComposeMethod.concreteRight _ _ _ (refinesMethod_refl_local _)) (ComposeMethods.nil _)⟩
  · rintro ⟨⟨bIface, bIfaces, bMethods⟩, hcomp⟩
    have hmc := hcomp.methods_comp
    dsimp only [bAlt] at hmc
    rw [maxETrait3_methods] at hmc
    cases hmc with
    | consOnly _ _ _ _ hnin _ =>
        exact hnin List.mem_cons_self
    | consShared _ _ _ _ _ _ hfind hm _ =>
        dsimp only [List.find?] at hfind
        rw [beq_self_eq_true] at hfind
        injection hfind with hm₂
        subst hm₂
        cases hm

/-- Well-formedness (`WellFormedDecls`) of the 4-trait `MaxE` incremental CbC declaration chain
`MaxETrait1 + MaxETrait2 + MaxETrait3 + MaxETrait4` (`Listings 5--9`), where `maxETrait2`
declares `interfaces := [cMaxHandler]`. -/
theorem maxE_cbcProcess_wellFormed :
    WellFormedDecls
      (cbcProcessDecls tMax1 mhMaxElement
        [(tMax2, maxETrait2), (tMax3, maxETrait3), (tMax4, maxETrait4)] cMaxE) := by
  refine ⟨by decide, ⟨fun t ↦ Acc.intro t (fun t₂ hdep ↦ ?_)⟩, fun d hd ↦ ?_⟩
  · rcases hdep with ⟨E, hmem, ht₂⟩
    rw [cbcProcessDecls_def] at hmem
    simp only [List.mem_append, List.mem_cons, List.mem_map] at hmem
    rcases hmem with (h₀ | ⟨s, hs, heq⟩) | (hC | hnil)
    · cases h₀
      simp at ht₂
    · cases heq
      simp only [List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp at ht₂
    · injection hC with hname
      cases hname
    · cases hnil
  · rw [cbcProcessDecls_def] at hd
    simp only [List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at hd
    rcases hd with (rfl | ⟨s, hs, rfl⟩) | rfl
    · exact ⟨by decide, by decide, fun m hm ↦ by
        rcases List.mem_singleton.1 hm with rfl
        exact ⟨by decide, by decide, by decide⟩⟩
    · rcases hs with rfl | rfl | rfl
      · exact ⟨by decide, by decide, fun m hm ↦ by
          rw [maxETrait2_methods] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩⟩
      · exact ⟨by decide, by decide, fun m hm ↦ by
          rw [maxETrait3_methods] at hm
          rcases List.mem_singleton.1 hm with rfl
          exact ⟨by decide, by decide, by decide⟩⟩
      · exact ⟨by decide, by decide, fun m hm ↦ by
          rw [maxETrait4_methods] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩⟩
    · exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩

/-- End-to-end soundness of the 4-trait `MaxE = MaxETrait1 + MaxETrait2 + MaxETrait3 + MaxETrait4`
incremental `TraitCbC` chain (`Listings 5--9`, `theorem:cbcsound`): `cbcProcessDecls` is well-formed
(`maxE_cbcProcess_wellFormed`), its `traitSumExpr` flattens via a 3-step `ComposeBody` chain to
`maxEClassBody` in `maxEFlatTable`, each trait `maxETrait1`--`maxETrait4` is `BodyOK`, and both
`ProgramOK maxEFlatTable` and `BodyOK maxEFlatTable (Sum.inr cMaxE) maxEClassBody` hold. -/
theorem maxE_cbcProcess_sound :
    let decls := cbcProcessDecls tMax1 mhMaxElement
      [(tMax2, maxETrait2), (tMax3, maxETrait3), (tMax4, maxETrait4)] cMaxE
    WellFormedDecls decls ∧
    (∃ b₁₂ b₁₂₃ : TraitBody FOLFormula,
      ComposeBody maxEFlatTable maxETrait1 maxETrait2 b₁₂ ∧
      ComposeBody maxEFlatTable b₁₂ maxETrait3 b₁₂₃ ∧
      ComposeBody maxEFlatTable b₁₂₃ maxETrait4 maxEClassBody) ∧
    FlattensExpr maxEFlatTable (Sum.inr cMaxE)
      (traitSumExpr (.traitRef tMax1) [tMax2, tMax3, tMax4]) maxEClassBody ∧
    BodyOK maxEFlatTable (Sum.inl tMax1) maxETrait1 ∧
    BodyOK maxEFlatTable (Sum.inl tMax2) maxETrait2 ∧
    BodyOK maxEFlatTable (Sum.inl tMax3) maxETrait3 ∧
    BodyOK maxEFlatTable (Sum.inl tMax4) maxETrait4 ∧
    ProgramOK maxEFlatTable ∧
    BodyOK maxEFlatTable (Sum.inr cMaxE) maxEClassBody := by
  have h12 : ComposeBody maxEFlatTable maxETrait1 maxETrait2 maxETrait2 :=
    ⟨⟨rfl, rfl⟩, rfl, ComposeMethods.consShared _ _ _ [] _ _ rfl
      (ComposeMethod.concreteRight _ _ _ (refinesMethod_refl_local _)) (ComposeMethods.nil _)⟩
  let b₁₂₃ : TraitBody FOLFormula :=
    { isInterface := false
      interfaces := [cMaxHandler]
      methods :=
        [ ⟨mhMaxElement, some (.methodCall (.var "list") "foldMax" [.var thisVar])⟩,
          ⟨mhAccessHead, some (.methodCall (.var "list") "element" [])⟩,
          ⟨mhMaxTail, none⟩ ] }
  have h123 : ComposeBody maxEFlatTable maxETrait2 maxETrait3 b₁₂₃ :=
    ⟨⟨rfl, rfl⟩, rfl,
      ComposeMethods.consOnly _ _ _ _ (by decide)
        (ComposeMethods.consShared _ _ _ _ _ _ rfl
          (ComposeMethod.concreteRight _ _ _ (refinesMethod_refl_local _))
          (ComposeMethods.consOnly _ _ _ _ (by decide) (ComposeMethods.nil _)))⟩
  have h1234 : ComposeBody maxEFlatTable b₁₂₃ maxETrait4 maxEClassBody :=
    ⟨⟨rfl, rfl⟩, rfl,
      ComposeMethods.consShared _ _ _ _ _ _ rfl
        (ComposeMethod.concreteLeft _ _ _ (refinesMethod_refl_local _))
        (ComposeMethods.consOnly _ _ _ _ (by decide)
          (ComposeMethods.consShared _ _ _ _ _ _ rfl
            (ComposeMethod.concreteRight _ _ _ (refinesMethod_refl_local _))
            (ComposeMethods.nil _)))⟩
  have hflat : FlattensExpr maxEFlatTable (Sum.inr cMaxE)
      (traitSumExpr (.traitRef tMax1) [tMax2, tMax3, tMax4]) maxEClassBody :=
    FlattensExpr.comp _ _ _ _ _
      (FlattensExpr.comp _ _ _ _ _
        (FlattensExpr.comp _ _ _ _ _
          (FlattensExpr.traitRef tMax1 maxETrait1 rfl)
          (FlattensExpr.traitRef tMax2 maxETrait2 rfl) h12)
        (FlattensExpr.traitRef tMax3 maxETrait3 rfl) h123)
      (FlattensExpr.traitRef tMax4 maxETrait4 rfl) h1234
  exact ⟨maxE_cbcProcess_wellFormed, ⟨maxETrait2, b₁₂₃, h12, h123, h1234⟩, hflat,
    maxETrait1_ok, maxETrait2_ok, maxETrait3_ok, maxETrait4_ok,
    maxEProgram_sound, maxEClass_bodyOK⟩

/-- Two-trait composition `ComposedMax = MaxElement1 + MaxElement2` (`Listings 11--12`), where
`MaxElement1 := maxETrait2` and `MaxElement2` is the composition of `maxETrait3` and `maxETrait4`,
yielding `maxEClassBody`. -/
theorem composedMax_composeBody :
    let maxElement2 : TraitBody FOLFormula :=
      { isInterface := false
        interfaces := []
        methods :=
          [ ⟨mhAccessHead, some (.methodCall (.var "list") "element" [])⟩,
            ⟨mhMaxTail, some (.methodCall (.var thisVar) "maxElement"
              [.methodCall (.var "list") "tail" []])⟩,
            ⟨mhMaxElement, none⟩ ] }
    ComposeBody maxEFlatTable maxETrait3 maxETrait4 maxElement2 ∧
    ComposeBody maxEFlatTable maxETrait2 maxElement2 maxEClassBody := by
  refine ⟨⟨⟨rfl, rfl⟩, rfl, ?_⟩, ⟨⟨rfl, rfl⟩, rfl, ?_⟩⟩
  · exact ComposeMethods.consOnly _ _ _ _ (by decide) (ComposeMethods.nil _)
  · exact ComposeMethods.consShared _ _ _ _ _ _ rfl
      (ComposeMethod.concreteLeft _ _ _ (refinesMethod_refl_local _))
      (ComposeMethods.consShared _ _ _ _ _ _ rfl
        (ComposeMethod.concreteRight _ _ _ (refinesMethod_refl_local _))
        (ComposeMethods.consShared _ _ _ _ _ _ rfl
          (ComposeMethod.concreteRight _ _ _ (refinesMethod_refl_local _))
          (ComposeMethods.nil _)))

/-- Verified `BodyOK` soundness for `ComposedMax = MaxElement1 + MaxElement2` (`Listings 11--12`):
`maxETrait3 + maxETrait4` composes with `maxETrait2` to yield `maxEClassBody`, satisfying
`BodyOK maxEFlatTable (Sum.inr cMaxE) maxEClassBody`. -/
theorem composedMax_bodyOK :
    let maxElement2 : TraitBody FOLFormula :=
      { isInterface := false
        interfaces := []
        methods :=
          [ ⟨mhAccessHead, some (.methodCall (.var "list") "element" [])⟩,
            ⟨mhMaxTail, some (.methodCall (.var thisVar) "maxElement"
              [.methodCall (.var "list") "tail" []])⟩,
            ⟨mhMaxElement, none⟩ ] }
    ComposeBody maxEFlatTable maxETrait3 maxETrait4 maxElement2 ∧
    ComposeBody maxEFlatTable maxETrait2 maxElement2 maxEClassBody ∧
    BodyOK maxEFlatTable (Sum.inr cMaxE) maxEClassBody :=
  ⟨composedMax_composeBody.1, composedMax_composeBody.2, maxEClass_bodyOK⟩

/-- Method composition (`def:mplus`) under α-renaming of formal parameter names:
two declarations of `pickMax(Num, Num)` with distinct formal parameter names (`(a, b)` vs `(x, y)`)
compose via `ComposeBody` and preserve `BodyOK` (`lemma:flattening`). -/
theorem alphaRenamed_composeBody_ok :
    let mhXY : MethodHeader FOLFormula :=
      mkHeader .top (orderSpec true "x" "y") cNum "pickMax" [⟨cNum, "x"⟩, ⟨cNum, "y"⟩]
    let mhAB : MethodHeader FOLFormula :=
      mkHeader .top (orderSpec true "a" "b") cNum "pickMax" [⟨cNum, "a"⟩, ⟨cNum, "b"⟩]
    let bAbs : TraitBody FOLFormula :=
      { isInterface := false, interfaces := [], methods := [⟨mhAB, none⟩] }
    let bConc : TraitBody FOLFormula :=
      { isInterface := false, interfaces := [],
        methods := [⟨mhXY, some (.methodCall (.var "x") "maxWith" [.var "y"])⟩] }
    ComposeBody maxEFlatTable bAbs bConc bConc ∧
    BodyOK maxEFlatTable (Sum.inr cMaxE) bConc := by
  intro mhXY mhAB bAbs bConc
  have href : RefinesMethod maxEFlatTable ⟨mhAB, none⟩
      ⟨mhXY, some (.methodCall (.var "x") "maxWith" [.var "y"])⟩ := by
    refine ⟨rfl, rfl, rfl, fun ws hlen _ _ ↦ ?_⟩
    rcases ws with _ | ⟨w₁, _ | ⟨w₂, _ | ws⟩⟩
    · simp [mhAB] at hlen
    · simp [mhAB] at hlen
    · refine ⟨FOLProof.refl _, ?_⟩
      change FOLProof maxEFlatTable
        ((orderSpec true "x" "y").rename (paramRenameMap mhXY.params [w₁, w₂]))
        ((orderSpec true "a" "b").rename (paramRenameMap mhAB.params [w₁, w₂]))
      exact FOLProof.refl _
    · simp [mhAB] at hlen
  have hcomp : ComposeBody maxEFlatTable bAbs bConc bConc :=
    ⟨⟨rfl, rfl⟩, rfl, ComposeMethods.consShared _ _ _ [] _ _ rfl
      (ComposeMethod.concreteRight _ _ _ href) (ComposeMethods.nil _)⟩
  refine ⟨hcomp, fun m hm ↦ ?_⟩
  rcases List.mem_singleton.1 hm with rfl
  have htyp : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cMaxE) mhXY)
      (.methodCall (.var "x") "maxWith" [.var "y"]) (Sum.inr cNum) _ _ _ :=
    ExprHasTypeWith.method _ (.var "x") (Sum.inr cNum) "maxWith" [.var "y"]
      ⟨mhMaxWith, none⟩ _ _ [_] [_] "_x0" ["_y0"] [] [] (by decide)
      (ExprHasTypeWith.var _ "x" (Sum.inr cNum) rfl)
      (ExprHasTypeListWith.cons (ExprHasTypeWith.var _ "y" (Sum.inr cNum) rfl)
        (ExprHasTypeListWith.nil _) (by decide) (by decide))
      rfl (by decide) (fun v hv ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> repeat (first | refine ⟨?_, ?_⟩ | decide))
      (by decide) (by decide)
  refine MethodOK.concrete mhXY _ _ _ _ htyp (by decide) (FOLProof.semValid _ _ ?_)
  rintro ty _ benv env ⟨_, _, _, ⟨_, hx0⟩, ⟨⟨_, hy0⟩, _⟩, himp⟩
  obtain ⟨hor, hge1, hge2⟩ := himp trivial
  change env "_x0" = env "x" at hx0
  change env "_y0" = env "y" at hy0
  refine ⟨⟨trivial, ⟨trivial, trivial⟩, trivial⟩, ?_, ?_, ?_⟩
  · rcases hor with heq | heq
    · left; exact heq.trans hx0
    · right; exact heq.trans hy0
  · obtain ⟨a, b, ha, hb, hab⟩ := hge1
    change env "_x0" = ObjVal.num b at hb
    rw [hx0] at hb
    exact ⟨a, b, ha, hb, hab⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := hge2
    change env "_y0" = ObjVal.num b at hb
    rw [hy0] at hb
    exact ⟨a, b, ha, hb, hab⟩

end IncrementalCbCAndMakeAbstractExamples

section OperationalReductionTraces

/-- Peano value expression `new Zero()` / `new Succ(...)` in `TraitExprSyntax`. -/
@[expose] def numVal : Nat → TraitExprSyntax
  | 0 => .newObj cZero []
  | n + 1 => .newObj cSucc [numVal n]

/-- Every `numVal n` is a runtime value (`IsValue`). -/
theorem isValue_numVal : ∀ n : Nat, IsValue (numVal n)
  | 0 => IsValue.newObj cZero [] (fun _ h ↦ False.elim (List.not_mem_nil h))
  | n + 1 => IsValue.newObj cSucc [numVal n] (fun v hv ↦ by
      rcases List.mem_singleton.1 hv with rfl
      exact isValue_numVal n)

/-- Non-empty list value expression `new SingleList(...)` / `new ConsList(...)`. -/
@[expose] def listVal (h : Nat) : List Nat → TraitExprSyntax
  | [] => .newObj cSingleList [numVal h]
  | h' :: t' => .newObj cConsList [numVal h, listVal h' t']

/-- Every `listVal h t` is a runtime value (`IsValue`). -/
theorem isValue_listVal (h : Nat) : ∀ t : List Nat, IsValue (listVal h t)
  | [] => IsValue.newObj cSingleList [numVal h] (fun v hv ↦ by
      rcases List.mem_singleton.1 hv with rfl
      exact isValue_numVal h)
  | h' :: t' => IsValue.newObj cConsList [numVal h, listVal h' t'] (fun v hv ↦ by
      rcases List.mem_cons.1 hv with rfl | hv'
      · exact isValue_numVal h
      · rcases List.mem_singleton.1 hv' with rfl
        exact isValue_listVal h' t')

private theorem isValue_maxE : IsValue (.newObj cMaxE []) :=
  IsValue.newObj cMaxE [] (fun _ h ↦ False.elim (List.not_mem_nil h))

private theorem reduceSteps_ctx {Ds : DeclTable FOLFormula} (E : EvalCtx)
    {e e' : TraitExprSyntax} (h : ReduceSteps Ds e e') :
    ReduceSteps Ds (E.plug e) (E.plug e') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (ReduceStep.ctx E hstep)

private theorem succ_pred_reduces (k : Nat) :
    ReduceSteps maxEFlatTable (.methodCall (numVal (k + 1)) "pred" []) (numVal k) :=
  Relation.ReflTransGen.single
    (ReduceStep.getter cSucc bSucc [numVal k] 0 (by simp) mhPred
      (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal k)
      rfl rfl rfl rfl)

private theorem num_maxWith_reduces :
    ∀ (s : Nat) (a b : Nat), a + b ≤ s →
      ReduceSteps maxEFlatTable
        (.methodCall (numVal a) "maxWith" [numVal b]) (numVal (max a b))
  | _, 0, b, _ => by
      have hstep : ReduceStep maxEFlatTable
          (.methodCall (.newObj cZero []) "maxWith" [numVal b])
          ((TraitExprSyntax.var "other").subst
            (methodCallSubst cZero [] mhMaxWith [numVal b])) :=
        ReduceStep.mcall cZero [] "maxWith" [numVal b] mhMaxWith (.var "other")
          (fun _ h ↦ False.elim (List.not_mem_nil h))
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal b)
          rfl rfl
      have hsub : (TraitExprSyntax.var "other").subst
          (methodCallSubst cZero [] mhMaxWith [numVal b]) = numVal b := by
        simp
      rw [hsub] at hstep
      rw [Nat.zero_max]
      exact Relation.ReflTransGen.single hstep
  | _, a + 1, 0, _ => by
      have h1 : ReduceStep maxEFlatTable
          (.methodCall (numVal (a + 1)) "maxWith" [.newObj cZero []])
          ((TraitExprSyntax.methodCall (.var "other") "maxWithSucc" [.var thisVar]).subst
            (methodCallSubst cSucc [numVal a] mhMaxWith [.newObj cZero []])) :=
        ReduceStep.mcall cSucc [numVal a] "maxWith" [.newObj cZero []] mhMaxWith
          (.methodCall (.var "other") "maxWithSucc" [.var thisVar])
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal a)
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal 0)
          rfl rfl
      have h1_sub : (TraitExprSyntax.methodCall (.var "other") "maxWithSucc" [.var thisVar]).subst
          (methodCallSubst cSucc [numVal a] mhMaxWith [.newObj cZero []]) =
          .methodCall (.newObj cZero []) "maxWithSucc" [numVal (a + 1)] := by
        simp [numVal]
      rw [h1_sub] at h1
      have h2 : ReduceStep maxEFlatTable
          (.methodCall (.newObj cZero []) "maxWithSucc" [numVal (a + 1)])
          ((TraitExprSyntax.var "s").subst
            (methodCallSubst cZero [] mhMaxWithSucc [numVal (a + 1)])) :=
        ReduceStep.mcall cZero [] "maxWithSucc" [numVal (a + 1)] mhMaxWithSucc (.var "s")
          (fun _ h ↦ False.elim (List.not_mem_nil h))
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal (a + 1))
          rfl rfl
      have h2_sub : (TraitExprSyntax.var "s").subst
          (methodCallSubst cZero [] mhMaxWithSucc [numVal (a + 1)]) = numVal (a + 1) := by
        simp
      rw [h2_sub] at h2
      simpa [numVal] using Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single h1) (Relation.ReflTransGen.single h2)
  | s + 1, a + 1, b + 1, hs => by
      have h1 : ReduceStep maxEFlatTable
          (.methodCall (numVal (a + 1)) "maxWith" [numVal (b + 1)])
          ((TraitExprSyntax.methodCall (.var "other") "maxWithSucc" [.var thisVar]).subst
            (methodCallSubst cSucc [numVal a] mhMaxWith [numVal (b + 1)])) :=
        ReduceStep.mcall cSucc [numVal a] "maxWith" [numVal (b + 1)] mhMaxWith
          (.methodCall (.var "other") "maxWithSucc" [.var thisVar])
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal a)
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal (b + 1))
          rfl rfl
      have h1_sub : (TraitExprSyntax.methodCall (.var "other") "maxWithSucc" [.var thisVar]).subst
          (methodCallSubst cSucc [numVal a] mhMaxWith [numVal (b + 1)]) =
          .methodCall (numVal (b + 1)) "maxWithSucc" [numVal (a + 1)] := by
        simp [numVal]
      rw [h1_sub] at h1
      let bodySucc : TraitExprSyntax :=
        .newObj cSucc [.methodCall (.methodCall (.var thisVar) "pred" []) "maxWith"
          [.methodCall (.var "s") "pred" []]]
      have h2 : ReduceStep maxEFlatTable
          (.methodCall (numVal (b + 1)) "maxWithSucc" [numVal (a + 1)])
          (bodySucc.subst (methodCallSubst cSucc [numVal b] mhMaxWithSucc [numVal (a + 1)])) :=
        ReduceStep.mcall cSucc [numVal b] "maxWithSucc" [numVal (a + 1)] mhMaxWithSucc bodySucc
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal b)
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal (a + 1))
          rfl rfl
      have h2_sub : bodySucc.subst
          (methodCallSubst cSucc [numVal b] mhMaxWithSucc [numVal (a + 1)]) =
          .newObj cSucc [.methodCall (.methodCall (numVal (b + 1)) "pred" []) "maxWith"
            [.methodCall (numVal (a + 1)) "pred" []]] := by
        simp [bodySucc, numVal]
      rw [h2_sub] at h2
      have h3 : ReduceSteps maxEFlatTable
          (.newObj cSucc [.methodCall (.methodCall (numVal (b + 1)) "pred" []) "maxWith"
            [.methodCall (numVal (a + 1)) "pred" []]])
          (.newObj cSucc [.methodCall (numVal b) "maxWith"
            [.methodCall (numVal (a + 1)) "pred" []]]) :=
        reduceSteps_ctx
          (.newArg cSucc [] (fun _ h ↦ False.elim (List.not_mem_nil h)) [])
          (reduceSteps_ctx (.recv "maxWith" [.methodCall (numVal (a + 1)) "pred" []])
            (succ_pred_reduces b))
      have h4 : ReduceSteps maxEFlatTable
          (.newObj cSucc [.methodCall (numVal b) "maxWith"
            [.methodCall (numVal (a + 1)) "pred" []]])
          (.newObj cSucc [.methodCall (numVal b) "maxWith" [numVal a]]) :=
        reduceSteps_ctx
          (.newArg cSucc [] (fun _ h ↦ False.elim (List.not_mem_nil h)) [])
          (reduceSteps_ctx
            (.callArg (numVal b) (isValue_numVal b) "maxWith" []
              (fun _ h ↦ False.elim (List.not_mem_nil h)) [])
            (succ_pred_reduces a))
      have ih := num_maxWith_reduces s b a (by omega)
      have h5 : ReduceSteps maxEFlatTable
          (.newObj cSucc [.methodCall (numVal b) "maxWith" [numVal a]])
          (numVal (max (a + 1) (b + 1))) := by
        have hmax_eq : max b a + 1 = max (a + 1) (b + 1) := by omega
        rw [← hmax_eq]
        exact reduceSteps_ctx
          (.newArg cSucc [] (fun _ h ↦ False.elim (List.not_mem_nil h)) []) ih
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1)
        (Relation.ReflTransGen.trans (Relation.ReflTransGen.single h2)
          (Relation.ReflTransGen.trans h3 (Relation.ReflTransGen.trans h4 h5)))

private theorem foldr_max_comm :
    ∀ (l : List Nat) (a b : Nat), max a (l.foldr max b) = max b (l.foldr max a)
  | [], a, b => Nat.max_comm a b
  | c :: l, a, b => by
      simp only [List.foldr]
      have ih := foldr_max_comm l a c
      have ih2 := foldr_max_comm l b c
      omega

private theorem maxE_foldr_reduces :
    ∀ (t : List Nat) (h : Nat),
      ReduceSteps maxEFlatTable
        (.methodCall (.newObj cMaxE []) "maxElement" [listVal h t])
        (numVal (t.foldr max h))
  | [], h => by
      have h1 : ReduceStep maxEFlatTable
          (.methodCall (.newObj cMaxE []) "maxElement" [listVal h []])
          ((TraitExprSyntax.methodCall (.var "list") "foldMax" [.var thisVar]).subst
            (methodCallSubst cMaxE [] mhMaxElement [listVal h []])) :=
        ReduceStep.mcall cMaxE [] "maxElement" [listVal h []] mhMaxElement
          (.methodCall (.var "list") "foldMax" [.var thisVar])
          (fun _ h ↦ False.elim (List.not_mem_nil h))
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_listVal h [])
          rfl rfl
      have h1_sub : (TraitExprSyntax.methodCall (.var "list") "foldMax" [.var thisVar]).subst
          (methodCallSubst cMaxE [] mhMaxElement [listVal h []]) =
          .methodCall (listVal h []) "foldMax" [.newObj cMaxE []] := by
        simp [listVal]
      rw [h1_sub] at h1
      have h2 : ReduceStep maxEFlatTable
          (.methodCall (listVal h []) "foldMax" [.newObj cMaxE []])
          ((TraitExprSyntax.methodCall (.var "h") "accessHead" [.var thisVar]).subst
            (methodCallSubst cSingleList [numVal h] mhFoldMax [.newObj cMaxE []])) :=
        ReduceStep.mcall cSingleList [numVal h] "foldMax" [.newObj cMaxE []] mhFoldMax
          (.methodCall (.var "h") "accessHead" [.var thisVar])
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal h)
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_maxE)
          rfl rfl
      have h2_sub : (TraitExprSyntax.methodCall (.var "h") "accessHead" [.var thisVar]).subst
          (methodCallSubst cSingleList [numVal h] mhFoldMax [.newObj cMaxE []]) =
          .methodCall (.newObj cMaxE []) "accessHead" [listVal h []] := by
        simp [listVal]
      rw [h2_sub] at h2
      have h3 : ReduceStep maxEFlatTable
          (.methodCall (.newObj cMaxE []) "accessHead" [listVal h []])
          ((TraitExprSyntax.methodCall (.var "list") "element" []).subst
            (methodCallSubst cMaxE [] mhAccessHead [listVal h []])) :=
        ReduceStep.mcall cMaxE [] "accessHead" [listVal h []] mhAccessHead
          (.methodCall (.var "list") "element" [])
          (fun _ h ↦ False.elim (List.not_mem_nil h))
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_listVal h [])
          rfl rfl
      have h3_sub : (TraitExprSyntax.methodCall (.var "list") "element" []).subst
          (methodCallSubst cMaxE [] mhAccessHead [listVal h []]) =
          .methodCall (listVal h []) "element" [] := by
        simp [listVal]
      rw [h3_sub] at h3
      have h4 : ReduceStep maxEFlatTable
          (.methodCall (listVal h []) "element" []) (numVal h) :=
        ReduceStep.getter cSingleList bSingleList [numVal h] 0 (by simp) mhElemGetter
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal h)
          rfl rfl rfl rfl
      simpa using Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1)
        (Relation.ReflTransGen.trans (Relation.ReflTransGen.single h2)
          (Relation.ReflTransGen.trans (Relation.ReflTransGen.single h3)
            (Relation.ReflTransGen.single h4)))
  | h' :: t', h => by
      have h1 : ReduceStep maxEFlatTable
          (.methodCall (.newObj cMaxE []) "maxElement" [listVal h (h' :: t')])
          ((TraitExprSyntax.methodCall (.var "list") "foldMax" [.var thisVar]).subst
            (methodCallSubst cMaxE [] mhMaxElement [listVal h (h' :: t')])) :=
        ReduceStep.mcall cMaxE [] "maxElement" [listVal h (h' :: t')] mhMaxElement
          (.methodCall (.var "list") "foldMax" [.var thisVar])
          (fun _ h ↦ False.elim (List.not_mem_nil h))
          (fun v hv ↦ by
            rcases List.mem_singleton.1 hv with rfl; exact isValue_listVal h (h' :: t'))
          rfl rfl
      have h1_sub : (TraitExprSyntax.methodCall (.var "list") "foldMax" [.var thisVar]).subst
          (methodCallSubst cMaxE [] mhMaxElement [listVal h (h' :: t')]) =
          .methodCall (listVal h (h' :: t')) "foldMax" [.newObj cMaxE []] := by
        simp [listVal]
      rw [h1_sub] at h1
      let bodyFold : TraitExprSyntax :=
        .methodCall (.methodCall (.var "h") "accessHead" [.var thisVar]) "maxWith"
          [.methodCall (.var "h") "maxTail" [.var thisVar]]
      have h2 : ReduceStep maxEFlatTable
          (.methodCall (listVal h (h' :: t')) "foldMax" [.newObj cMaxE []])
          (bodyFold.subst
            (methodCallSubst cConsList [numVal h, listVal h' t'] mhFoldMax [.newObj cMaxE []])) :=
        ReduceStep.mcall cConsList [numVal h, listVal h' t'] "foldMax" [.newObj cMaxE []] mhFoldMax
          bodyFold
          (fun v hv ↦ by
            rcases List.mem_cons.1 hv with rfl | hv'
            · exact isValue_numVal h
            · rcases List.mem_singleton.1 hv' with rfl; exact isValue_listVal h' t')
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_maxE)
          rfl rfl
      have h2_sub : bodyFold.subst
          (methodCallSubst cConsList [numVal h, listVal h' t'] mhFoldMax [.newObj cMaxE []]) =
          .methodCall (.methodCall (.newObj cMaxE []) "accessHead" [listVal h (h' :: t')])
            "maxWith" [.methodCall (.newObj cMaxE []) "maxTail" [listVal h (h' :: t')]] := by
        simp [bodyFold, listVal]
      rw [h2_sub] at h2
      have hHead1 : ReduceStep maxEFlatTable
          (.methodCall (.newObj cMaxE []) "accessHead" [listVal h (h' :: t')])
          ((TraitExprSyntax.methodCall (.var "list") "element" []).subst
            (methodCallSubst cMaxE [] mhAccessHead [listVal h (h' :: t')])) :=
        ReduceStep.mcall cMaxE [] "accessHead" [listVal h (h' :: t')] mhAccessHead
          (.methodCall (.var "list") "element" [])
          (fun _ h ↦ False.elim (List.not_mem_nil h))
          (fun v hv ↦ by
            rcases List.mem_singleton.1 hv with rfl; exact isValue_listVal h (h' :: t'))
          rfl rfl
      have hHead1_sub : (TraitExprSyntax.methodCall (.var "list") "element" []).subst
          (methodCallSubst cMaxE [] mhAccessHead [listVal h (h' :: t')]) =
          .methodCall (listVal h (h' :: t')) "element" [] := by
        simp [listVal]
      rw [hHead1_sub] at hHead1
      have hHead2 : ReduceStep maxEFlatTable
          (.methodCall (listVal h (h' :: t')) "element" []) (numVal h) :=
        ReduceStep.getter cConsList bConsList [numVal h, listVal h' t'] 0 (by simp) mhElemGetter
          (fun v hv ↦ by
            rcases List.mem_cons.1 hv with rfl | hv'
            · exact isValue_numVal h
            · rcases List.mem_singleton.1 hv' with rfl; exact isValue_listVal h' t')
          rfl rfl rfl rfl
      have h3 : ReduceSteps maxEFlatTable
          (.methodCall (.methodCall (.newObj cMaxE []) "accessHead" [listVal h (h' :: t')])
            "maxWith" [.methodCall (.newObj cMaxE []) "maxTail" [listVal h (h' :: t')]])
          (.methodCall (numVal h) "maxWith"
            [.methodCall (.newObj cMaxE []) "maxTail" [listVal h (h' :: t')]]) :=
        reduceSteps_ctx
          (.recv "maxWith" [.methodCall (.newObj cMaxE []) "maxTail" [listVal h (h' :: t')]])
          (Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single hHead1) (Relation.ReflTransGen.single hHead2))
      let bodyMaxTail : TraitExprSyntax :=
        .methodCall (.var thisVar) "maxElement" [.methodCall (.var "list") "tail" []]
      have hTail1 : ReduceStep maxEFlatTable
          (.methodCall (.newObj cMaxE []) "maxTail" [listVal h (h' :: t')])
          (bodyMaxTail.subst (methodCallSubst cMaxE [] mhMaxTail [listVal h (h' :: t')])) :=
        ReduceStep.mcall cMaxE [] "maxTail" [listVal h (h' :: t')] mhMaxTail bodyMaxTail
          (fun _ h ↦ False.elim (List.not_mem_nil h))
          (fun v hv ↦ by
            rcases List.mem_singleton.1 hv with rfl; exact isValue_listVal h (h' :: t'))
          rfl rfl
      have hTail1_sub : bodyMaxTail.subst
          (methodCallSubst cMaxE [] mhMaxTail [listVal h (h' :: t')]) =
          .methodCall (.newObj cMaxE []) "maxElement"
            [.methodCall (listVal h (h' :: t')) "tail" []] := by
        simp [bodyMaxTail]
      rw [hTail1_sub] at hTail1
      have hTail2 : ReduceStep maxEFlatTable
          (.methodCall (listVal h (h' :: t')) "tail" []) (listVal h' t') :=
        ReduceStep.getter cConsList bConsList [numVal h, listVal h' t'] 1 (by simp) mhTailGetter
          (fun v hv ↦ by
            rcases List.mem_cons.1 hv with rfl | hv'
            · exact isValue_numVal h
            · rcases List.mem_singleton.1 hv' with rfl; exact isValue_listVal h' t')
          rfl rfl rfl rfl
      have hTailSteps : ReduceSteps maxEFlatTable
          (.methodCall (.newObj cMaxE []) "maxTail" [listVal h (h' :: t')])
          (numVal (t'.foldr max h')) :=
        Relation.ReflTransGen.trans (Relation.ReflTransGen.single hTail1)
          (Relation.ReflTransGen.trans
            (reduceSteps_ctx
              (.callArg (.newObj cMaxE []) isValue_maxE "maxElement" []
                (fun _ h ↦ False.elim (List.not_mem_nil h)) [])
              (Relation.ReflTransGen.single hTail2))
            (maxE_foldr_reduces t' h'))
      have h4 : ReduceSteps maxEFlatTable
          (.methodCall (numVal h) "maxWith"
            [.methodCall (.newObj cMaxE []) "maxTail" [listVal h (h' :: t')]])
          (.methodCall (numVal h) "maxWith" [numVal (t'.foldr max h')]) :=
        reduceSteps_ctx
          (.callArg (numVal h) (isValue_numVal h) "maxWith" []
            (fun _ h ↦ False.elim (List.not_mem_nil h)) [])
          hTailSteps
      have h5 := num_maxWith_reduces (h + t'.foldr max h') h (t'.foldr max h') (Nat.le_refl _)
      have hcomm : max h (t'.foldr max h') = max h' (t'.foldr max h) :=
        foldr_max_comm t' h h'
      simp only [List.foldr]
      rw [← hcomm]
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1)
        (Relation.ReflTransGen.trans (Relation.ReflTransGen.single h2)
          (Relation.ReflTransGen.trans h3 (Relation.ReflTransGen.trans h4 h5)))

/-- **General operational correctness of `MaxE`** (`f:reduction`): for every non-empty list
`h :: t`, `new MaxE().maxElement(listVal h t)` reduces in finitely many small-step transitions to
`numVal (t.foldr max h)`. -/
theorem maxE_reduces (h : Nat) (t : List Nat) :
    ReduceSteps maxEFlatTable
      (.methodCall (.newObj cMaxE []) "maxElement" [listVal h t])
      (numVal (t.foldr max h)) :=
  maxE_foldr_reduces t h

/-- Operational trace on singleton list `[7]`: `new MaxE().maxElement([7]) →* 7`. -/
theorem maxE_singleton_reduces :
    ReduceSteps maxEFlatTable
      (.methodCall (.newObj cMaxE []) "maxElement" [listVal 7 []])
      (numVal 7) :=
  maxE_reduces 7 []

/-- Operational trace on multi-element list `[3, 9, 5]`: `new MaxE().maxElement([3, 9, 5]) →* 9`.
-/
theorem maxE_triple_reduces :
    ReduceSteps maxEFlatTable
      (.methodCall (.newObj cMaxE []) "maxElement" [listVal 3 [9, 5]])
      (numVal 9) := by
  simpa using maxE_reduces 3 [9, 5]

private theorem isValue_minE : IsValue (.newObj cMinE []) :=
  IsValue.newObj cMinE [] (fun _ h ↦ False.elim (List.not_mem_nil h))

private theorem num_minWith_reduces :
    ∀ (s : Nat) (a b : Nat), a + b ≤ s →
      ReduceSteps maxEFlatTable
        (.methodCall (numVal a) "minWith" [numVal b]) (numVal (min a b))
  | _, 0, b, _ => by
      have hstep : ReduceStep maxEFlatTable
          (.methodCall (.newObj cZero []) "minWith" [numVal b])
          ((TraitExprSyntax.var thisVar).subst
            (methodCallSubst cZero [] mhMinWith [numVal b])) :=
        ReduceStep.mcall cZero [] "minWith" [numVal b] mhMinWith (.var thisVar)
          (fun _ h ↦ False.elim (List.not_mem_nil h))
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal b)
          rfl rfl
      have hsub : (TraitExprSyntax.var thisVar).subst
          (methodCallSubst cZero [] mhMinWith [numVal b]) = numVal 0 := by
        simp [numVal]
      rw [hsub] at hstep
      rw [Nat.zero_min]
      exact Relation.ReflTransGen.single hstep
  | _, a + 1, 0, _ => by
      have h1 : ReduceStep maxEFlatTable
          (.methodCall (numVal (a + 1)) "minWith" [.newObj cZero []])
          ((TraitExprSyntax.methodCall (.var "other") "minWithSucc" [.var thisVar]).subst
            (methodCallSubst cSucc [numVal a] mhMinWith [.newObj cZero []])) :=
        ReduceStep.mcall cSucc [numVal a] "minWith" [.newObj cZero []] mhMinWith
          (.methodCall (.var "other") "minWithSucc" [.var thisVar])
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal a)
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal 0)
          rfl rfl
      have h1_sub : (TraitExprSyntax.methodCall (.var "other") "minWithSucc" [.var thisVar]).subst
          (methodCallSubst cSucc [numVal a] mhMinWith [.newObj cZero []]) =
          .methodCall (.newObj cZero []) "minWithSucc" [numVal (a + 1)] := by
        simp [numVal]
      rw [h1_sub] at h1
      have h2 : ReduceStep maxEFlatTable
          (.methodCall (.newObj cZero []) "minWithSucc" [numVal (a + 1)])
          ((TraitExprSyntax.var thisVar).subst
            (methodCallSubst cZero [] mhMinWithSucc [numVal (a + 1)])) :=
        ReduceStep.mcall cZero [] "minWithSucc" [numVal (a + 1)] mhMinWithSucc (.var thisVar)
          (fun _ h ↦ False.elim (List.not_mem_nil h))
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal (a + 1))
          rfl rfl
      have h2_sub : (TraitExprSyntax.var thisVar).subst
          (methodCallSubst cZero [] mhMinWithSucc [numVal (a + 1)]) = numVal 0 := by
        simp [numVal]
      rw [h2_sub] at h2
      simpa [numVal] using Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single h1) (Relation.ReflTransGen.single h2)
  | s + 1, a + 1, b + 1, hs => by
      have h1 : ReduceStep maxEFlatTable
          (.methodCall (numVal (a + 1)) "minWith" [numVal (b + 1)])
          ((TraitExprSyntax.methodCall (.var "other") "minWithSucc" [.var thisVar]).subst
            (methodCallSubst cSucc [numVal a] mhMinWith [numVal (b + 1)])) :=
        ReduceStep.mcall cSucc [numVal a] "minWith" [numVal (b + 1)] mhMinWith
          (.methodCall (.var "other") "minWithSucc" [.var thisVar])
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal a)
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal (b + 1))
          rfl rfl
      have h1_sub : (TraitExprSyntax.methodCall (.var "other") "minWithSucc" [.var thisVar]).subst
          (methodCallSubst cSucc [numVal a] mhMinWith [numVal (b + 1)]) =
          .methodCall (numVal (b + 1)) "minWithSucc" [numVal (a + 1)] := by
        simp [numVal]
      rw [h1_sub] at h1
      let bodySucc : TraitExprSyntax :=
        .newObj cSucc [.methodCall (.methodCall (.var thisVar) "pred" []) "minWith"
          [.methodCall (.var "s") "pred" []]]
      have h2 : ReduceStep maxEFlatTable
          (.methodCall (numVal (b + 1)) "minWithSucc" [numVal (a + 1)])
          (bodySucc.subst (methodCallSubst cSucc [numVal b] mhMinWithSucc [numVal (a + 1)])) :=
        ReduceStep.mcall cSucc [numVal b] "minWithSucc" [numVal (a + 1)] mhMinWithSucc bodySucc
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal b)
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal (a + 1))
          rfl rfl
      have h2_sub : bodySucc.subst
          (methodCallSubst cSucc [numVal b] mhMinWithSucc [numVal (a + 1)]) =
          .newObj cSucc [.methodCall (.methodCall (numVal (b + 1)) "pred" []) "minWith"
            [.methodCall (numVal (a + 1)) "pred" []]] := by
        simp [bodySucc, numVal]
      rw [h2_sub] at h2
      have h3 : ReduceSteps maxEFlatTable
          (.newObj cSucc [.methodCall (.methodCall (numVal (b + 1)) "pred" []) "minWith"
            [.methodCall (numVal (a + 1)) "pred" []]])
          (.newObj cSucc [.methodCall (numVal b) "minWith"
            [.methodCall (numVal (a + 1)) "pred" []]]) :=
        reduceSteps_ctx
          (.newArg cSucc [] (fun _ h ↦ False.elim (List.not_mem_nil h)) [])
          (reduceSteps_ctx (.recv "minWith" [.methodCall (numVal (a + 1)) "pred" []])
            (succ_pred_reduces b))
      have h4 : ReduceSteps maxEFlatTable
          (.newObj cSucc [.methodCall (numVal b) "minWith"
            [.methodCall (numVal (a + 1)) "pred" []]])
          (.newObj cSucc [.methodCall (numVal b) "minWith" [numVal a]]) :=
        reduceSteps_ctx
          (.newArg cSucc [] (fun _ h ↦ False.elim (List.not_mem_nil h)) [])
          (reduceSteps_ctx
            (.callArg (numVal b) (isValue_numVal b) "minWith" []
              (fun _ h ↦ False.elim (List.not_mem_nil h)) [])
            (succ_pred_reduces a))
      have ih := num_minWith_reduces s b a (by omega)
      have h5 : ReduceSteps maxEFlatTable
          (.newObj cSucc [.methodCall (numVal b) "minWith" [numVal a]])
          (numVal (min (a + 1) (b + 1))) := by
        have hmin_eq : min b a + 1 = min (a + 1) (b + 1) := by omega
        rw [← hmin_eq]
        exact reduceSteps_ctx
          (.newArg cSucc [] (fun _ h ↦ False.elim (List.not_mem_nil h)) []) ih
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1)
        (Relation.ReflTransGen.trans (Relation.ReflTransGen.single h2)
          (Relation.ReflTransGen.trans h3 (Relation.ReflTransGen.trans h4 h5)))

private theorem foldr_min_comm :
    ∀ (l : List Nat) (a b : Nat), min a (l.foldr min b) = min b (l.foldr min a)
  | [], a, b => Nat.min_comm a b
  | c :: l, a, b => by
      simp only [List.foldr]
      have ih := foldr_min_comm l a c
      have ih2 := foldr_min_comm l b c
      omega

private theorem minE_foldr_reduces :
    ∀ (t : List Nat) (h : Nat),
      ReduceSteps maxEFlatTable
        (.methodCall (.newObj cMinE []) "minElement" [listVal h t])
        (numVal (t.foldr min h))
  | [], h => by
      have h1 : ReduceStep maxEFlatTable
          (.methodCall (.newObj cMinE []) "minElement" [listVal h []])
          ((TraitExprSyntax.methodCall (.var "list") "foldMin" [.var thisVar]).subst
            (methodCallSubst cMinE [] mhMinElement [listVal h []])) :=
        ReduceStep.mcall cMinE [] "minElement" [listVal h []] mhMinElement
          (.methodCall (.var "list") "foldMin" [.var thisVar])
          (fun _ h ↦ False.elim (List.not_mem_nil h))
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_listVal h [])
          rfl rfl
      have h1_sub : (TraitExprSyntax.methodCall (.var "list") "foldMin" [.var thisVar]).subst
          (methodCallSubst cMinE [] mhMinElement [listVal h []]) =
          .methodCall (listVal h []) "foldMin" [.newObj cMinE []] := by
        simp [listVal]
      rw [h1_sub] at h1
      have h2 : ReduceStep maxEFlatTable
          (.methodCall (listVal h []) "foldMin" [.newObj cMinE []])
          ((TraitExprSyntax.methodCall (.var "h") "accessHead" [.var thisVar]).subst
            (methodCallSubst cSingleList [numVal h] mhFoldMin [.newObj cMinE []])) :=
        ReduceStep.mcall cSingleList [numVal h] "foldMin" [.newObj cMinE []] mhFoldMin
          (.methodCall (.var "h") "accessHead" [.var thisVar])
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal h)
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_minE)
          rfl rfl
      have h2_sub : (TraitExprSyntax.methodCall (.var "h") "accessHead" [.var thisVar]).subst
          (methodCallSubst cSingleList [numVal h] mhFoldMin [.newObj cMinE []]) =
          .methodCall (.newObj cMinE []) "accessHead" [listVal h []] := by
        simp [listVal]
      rw [h2_sub] at h2
      have h3 : ReduceStep maxEFlatTable
          (.methodCall (.newObj cMinE []) "accessHead" [listVal h []])
          ((TraitExprSyntax.methodCall (.var "list") "element" []).subst
            (methodCallSubst cMinE [] mhAccessHead [listVal h []])) :=
        ReduceStep.mcall cMinE [] "accessHead" [listVal h []] mhAccessHead
          (.methodCall (.var "list") "element" [])
          (fun _ h ↦ False.elim (List.not_mem_nil h))
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_listVal h [])
          rfl rfl
      have h3_sub : (TraitExprSyntax.methodCall (.var "list") "element" []).subst
          (methodCallSubst cMinE [] mhAccessHead [listVal h []]) =
          .methodCall (listVal h []) "element" [] := by
        simp [listVal]
      rw [h3_sub] at h3
      have h4 : ReduceStep maxEFlatTable
          (.methodCall (listVal h []) "element" []) (numVal h) :=
        ReduceStep.getter cSingleList bSingleList [numVal h] 0 (by simp) mhElemGetter
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_numVal h)
          rfl rfl rfl rfl
      simpa using Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1)
        (Relation.ReflTransGen.trans (Relation.ReflTransGen.single h2)
          (Relation.ReflTransGen.trans (Relation.ReflTransGen.single h3)
            (Relation.ReflTransGen.single h4)))
  | h' :: t', h => by
      have h1 : ReduceStep maxEFlatTable
          (.methodCall (.newObj cMinE []) "minElement" [listVal h (h' :: t')])
          ((TraitExprSyntax.methodCall (.var "list") "foldMin" [.var thisVar]).subst
            (methodCallSubst cMinE [] mhMinElement [listVal h (h' :: t')])) :=
        ReduceStep.mcall cMinE [] "minElement" [listVal h (h' :: t')] mhMinElement
          (.methodCall (.var "list") "foldMin" [.var thisVar])
          (fun _ h ↦ False.elim (List.not_mem_nil h))
          (fun v hv ↦ by
            rcases List.mem_singleton.1 hv with rfl; exact isValue_listVal h (h' :: t'))
          rfl rfl
      have h1_sub : (TraitExprSyntax.methodCall (.var "list") "foldMin" [.var thisVar]).subst
          (methodCallSubst cMinE [] mhMinElement [listVal h (h' :: t')]) =
          .methodCall (listVal h (h' :: t')) "foldMin" [.newObj cMinE []] := by
        simp [listVal]
      rw [h1_sub] at h1
      let bodyFold : TraitExprSyntax :=
        .methodCall (.methodCall (.var "h") "accessHead" [.var thisVar]) "minWith"
          [.methodCall (.var "h") "minElement" [.methodCall (.var thisVar) "tail" []]]
      have h2 : ReduceStep maxEFlatTable
          (.methodCall (listVal h (h' :: t')) "foldMin" [.newObj cMinE []])
          (bodyFold.subst
            (methodCallSubst cConsList [numVal h, listVal h' t'] mhFoldMin [.newObj cMinE []])) :=
        ReduceStep.mcall cConsList [numVal h, listVal h' t'] "foldMin" [.newObj cMinE []] mhFoldMin
          bodyFold
          (fun v hv ↦ by
            rcases List.mem_cons.1 hv with rfl | hv'
            · exact isValue_numVal h
            · rcases List.mem_singleton.1 hv' with rfl; exact isValue_listVal h' t')
          (fun v hv ↦ by rcases List.mem_singleton.1 hv with rfl; exact isValue_minE)
          rfl rfl
      have h2_sub : bodyFold.subst
          (methodCallSubst cConsList [numVal h, listVal h' t'] mhFoldMin [.newObj cMinE []]) =
          .methodCall (.methodCall (.newObj cMinE []) "accessHead" [listVal h (h' :: t')])
            "minWith"
            [.methodCall (.newObj cMinE []) "minElement"
              [.methodCall (listVal h (h' :: t')) "tail" []]] := by
        simp [bodyFold, listVal]
      rw [h2_sub] at h2
      have hHead1 : ReduceStep maxEFlatTable
          (.methodCall (.newObj cMinE []) "accessHead" [listVal h (h' :: t')])
          ((TraitExprSyntax.methodCall (.var "list") "element" []).subst
            (methodCallSubst cMinE [] mhAccessHead [listVal h (h' :: t')])) :=
        ReduceStep.mcall cMinE [] "accessHead" [listVal h (h' :: t')] mhAccessHead
          (.methodCall (.var "list") "element" [])
          (fun _ h ↦ False.elim (List.not_mem_nil h))
          (fun v hv ↦ by
            rcases List.mem_singleton.1 hv with rfl; exact isValue_listVal h (h' :: t'))
          rfl rfl
      have hHead1_sub : (TraitExprSyntax.methodCall (.var "list") "element" []).subst
          (methodCallSubst cMinE [] mhAccessHead [listVal h (h' :: t')]) =
          .methodCall (listVal h (h' :: t')) "element" [] := by
        simp [listVal]
      rw [hHead1_sub] at hHead1
      have hHead2 : ReduceStep maxEFlatTable
          (.methodCall (listVal h (h' :: t')) "element" []) (numVal h) :=
        ReduceStep.getter cConsList bConsList [numVal h, listVal h' t'] 0 (by simp) mhElemGetter
          (fun v hv ↦ by
            rcases List.mem_cons.1 hv with rfl | hv'
            · exact isValue_numVal h
            · rcases List.mem_singleton.1 hv' with rfl; exact isValue_listVal h' t')
          rfl rfl rfl rfl
      have h3 : ReduceSteps maxEFlatTable
          (.methodCall (.methodCall (.newObj cMinE []) "accessHead" [listVal h (h' :: t')])
            "minWith"
            [.methodCall (.newObj cMinE []) "minElement"
              [.methodCall (listVal h (h' :: t')) "tail" []]])
          (.methodCall (numVal h) "minWith"
            [.methodCall (.newObj cMinE []) "minElement"
              [.methodCall (listVal h (h' :: t')) "tail" []]]) :=
        reduceSteps_ctx
          (.recv "minWith"
            [.methodCall (.newObj cMinE []) "minElement"
              [.methodCall (listVal h (h' :: t')) "tail" []]])
          (Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single hHead1) (Relation.ReflTransGen.single hHead2))
      have hTail1 : ReduceStep maxEFlatTable
          (.methodCall (listVal h (h' :: t')) "tail" []) (listVal h' t') :=
        ReduceStep.getter cConsList bConsList [numVal h, listVal h' t'] 1 (by simp) mhTailGetter
          (fun v hv ↦ by
            rcases List.mem_cons.1 hv with rfl | hv'
            · exact isValue_numVal h
            · rcases List.mem_singleton.1 hv' with rfl; exact isValue_listVal h' t')
          rfl rfl rfl rfl
      have hTailSteps : ReduceSteps maxEFlatTable
          (.methodCall (.newObj cMinE []) "minElement"
            [.methodCall (listVal h (h' :: t')) "tail" []])
          (numVal (t'.foldr min h')) :=
        Relation.ReflTransGen.trans
          (reduceSteps_ctx
            (.callArg (.newObj cMinE []) isValue_minE "minElement" []
              (fun _ h ↦ False.elim (List.not_mem_nil h)) [])
            (Relation.ReflTransGen.single hTail1))
          (minE_foldr_reduces t' h')
      have h4 : ReduceSteps maxEFlatTable
          (.methodCall (numVal h) "minWith"
            [.methodCall (.newObj cMinE []) "minElement"
              [.methodCall (listVal h (h' :: t')) "tail" []]])
          (.methodCall (numVal h) "minWith" [numVal (t'.foldr min h')]) :=
        reduceSteps_ctx
          (.callArg (numVal h) (isValue_numVal h) "minWith" []
            (fun _ h ↦ False.elim (List.not_mem_nil h)) [])
          hTailSteps
      have h5 := num_minWith_reduces (h + t'.foldr min h') h (t'.foldr min h') (Nat.le_refl _)
      have hcomm : min h (t'.foldr min h') = min h' (t'.foldr min h) :=
        foldr_min_comm t' h h'
      simp only [List.foldr]
      rw [← hcomm]
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1)
        (Relation.ReflTransGen.trans (Relation.ReflTransGen.single h2)
          (Relation.ReflTransGen.trans h3 (Relation.ReflTransGen.trans h4 h5)))

/-- **General operational correctness of `MinEClass`** (`f:reduction`): for every non-empty list
`h :: t`, `new MinEClass().minElement(listVal h t)` reduces in finitely many small-step transitions
to `numVal (t.foldr min h)`. -/
theorem minE_reduces (h : Nat) (t : List Nat) :
    ReduceSteps maxEFlatTable
      (.methodCall (.newObj cMinE []) "minElement" [listVal h t])
      (numVal (t.foldr min h)) :=
  minE_foldr_reduces t h

/-- Operational trace on singleton list `[7]`: `new MinEClass().minElement([7]) →* 7`. -/
theorem minE_singleton_reduces :
    ReduceSteps maxEFlatTable
      (.methodCall (.newObj cMinE []) "minElement" [listVal 7 []])
      (numVal 7) :=
  minE_reduces 7 []

/-- Operational trace on multi-element list `[3, 9, 5]`:
`new MinEClass().minElement([3, 9, 5]) →* 3`. -/
theorem minE_triple_reduces :
    ReduceSteps maxEFlatTable
      (.methodCall (.newObj cMinE []) "minElement" [listVal 3 [9, 5]])
      (numVal 3) := by
  simpa using minE_reduces 3 [9, 5]

end OperationalReductionTraces

end Papers.arxiv_2211_15261
