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

public import Papers.arxiv_2211_15261.TraitSpecificationModel

/-!
# TraitCbC Case Study: Flattening and Soundness Verification of `MaxE` and `MinE`

Formalizes the modular verification, flattening derivation (`maxEProgramDecls ⇓ maxEFlatTable`),
and trait reuse proofs for the running `MaxE` and `MinE` case study in Sections 4.1--4.3
(Listings 5--10, `f:flattening`, and `theorem:soundness`) of Runge, Bordis, Potanin, Thüm, and
Schaefer (*Flexible Correct-by-Construction Programming*, `arXiv:2211.15261`, LMCS 19(2:16), 2023).

## Main declarations

- `Papers.arxiv_2211_15261.maxETrait1_ok` -- `Papers.arxiv_2211_15261.maxETrait4_ok`: modular
  `BodyOK` verification of `MaxETrait1`--`MaxETrait4` (`Listings 5--8`).
- `Papers.arxiv_2211_15261.minETrait_ok`: modular `BodyOK` verification of `MinE` (`Listing 10`).
- `Papers.arxiv_2211_15261.maxEProgram_wellFormed`: well-formedness (`WellFormedDecls`) of
  `maxEProgramDecls`.
- `Papers.arxiv_2211_15261.maxEProgram`,
  `Papers.arxiv_2211_15261.maxEProgram_program_wellFormed`: complete `MaxE` / `MinE` program
  `Prog ::= Ds e` (`Section 4.1`) and its `WellFormedProgram` proof.
- `Papers.arxiv_2211_15261.minEClass_composeBody`: `ComposeBody` witness for
  `MinEClass = MinE + MaxETrait3` (`Section 4.1`, line 834).
- `Papers.arxiv_2211_15261.maxEProgram_flattens`: big-step flattening derivation
  `maxEProgramDecls ⇓ maxEFlatTable` (`FlatTop`).
- `Papers.arxiv_2211_15261.maxEProgram_sound`: end-to-end `ProgramOK maxEFlatTable` theorem via
  `Papers.arxiv_2211_15261.general_soundness` (`theorem:soundness`).
- `Papers.arxiv_2211_15261.maxEClass_bodyOK`, `Papers.arxiv_2211_15261.minEClass_bodyOK`:
  verified flattened classes `MaxE` (`Listing 9`) and `MinEClass = MinE + MaxETrait3`
  (`Section 4.1`, `Listing 10`), reusing `MaxETrait3.accessHead` without re-verifying its body.
-/

public section

namespace Papers.arxiv_2211_15261

section MethodAndProgramVerification

private theorem methodOK_of_sem (name : DeclName) (mh : MethodHeader FOLFormula)
    (e : TraitExprSyntax) (P P' : FOLFormula) {fresh : List VarName}
    (htyp : ExprHasTypeWith maxEFlatTable (methodTypeEnv name mh) e (Sum.inr mh.retType)
      P P' fresh)
    (hfresh : ∀ v ∈ fresh,
      v ∉ AssertionSyntax.vars mh.spec.pre ∧ v ∉ AssertionSyntax.vars mh.spec.post)
    (hsem : ∀ (ty : DeclName → ObjVal → Prop), ValidDomainTy ty →
      ∀ (benv : List Nat) (env : VarName → ObjVal),
        ((AssertionSyntax.and (methodTypeEnv name mh).toFormula
          (AssertionSyntax.and mh.spec.pre P)).semEval ty benv env) →
        ((AssertionSyntax.and P' mh.spec.post).semEval ty benv env)) :
    MethodOK maxEFlatTable name { header := mh, body := some e } :=
  MethodOK.concrete mh e P P' fresh htyp hfresh (FOLProof.semValid _ _ hsem)

private theorem allAbsAreGetters_of_all {Formula : Type*} {b : TraitBody Formula}
    (h : b.absMethods.all MethodHeader.isGetter = true) : b.allAbsAreGetters :=
  List.all_eq_true.1 h

private theorem exprHasTypeListWith_single {Ds : DeclTable FOLFormula} {Γ : TypeEnv}
    {e : TraitExprSyntax} {T : DeclName} {P P' : FOLFormula}
    (he : ExprHasTypeWith Ds Γ e T P P' []) :
    ExprHasTypeListWith Ds Γ [e] [T] [P] [P'] [] :=
  ExprHasTypeListWith.cons he (ExprHasTypeListWith.nil _)
    (fun _ h ↦ False.elim (List.not_mem_nil h))
    (fun _ h ↦ False.elim (List.not_mem_nil h))

private theorem forall_pair {v₁ v₂ : VarName} {P : VarName → Prop}
    (h₁ : P v₁) (h₂ : P v₂) : ∀ v ∈ [v₁, v₂], P v := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact h₁
  · exact h₂

private theorem bZeroTag_ok : BodyOK maxEFlatTable (Sum.inr cZeroTag) bZeroTag := by
  intro m hm
  rcases List.mem_singleton.1 hm with rfl
  exact MethodOK.abstract _

private theorem bSuccTag_ok : BodyOK maxEFlatTable (Sum.inr cSuccTag) bSuccTag := by
  intro m hm
  rcases List.mem_singleton.1 hm with rfl
  exact MethodOK.abstract _

private theorem bSingleTag_ok : BodyOK maxEFlatTable (Sum.inr cSingleTag) bSingleTag := by
  intro m hm
  rcases List.mem_singleton.1 hm with rfl
  exact MethodOK.abstract _

private theorem bConsTag_ok : BodyOK maxEFlatTable (Sum.inr cConsTag) bConsTag := by
  intro m hm
  rcases List.mem_singleton.1 hm with rfl
  exact MethodOK.abstract _

private theorem bNum_ok : BodyOK maxEFlatTable (Sum.inr cNum) bNum := by
  intro m hm
  rw [bNum_methods] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> exact MethodOK.abstract _

private theorem bZero_ok : BodyOK maxEFlatTable (Sum.inr cZero) bZero := by
  intro m hm
  rw [bZero_methods] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · refine methodOK_of_sem (Sum.inr cZero) mhMaxWith (.var "other") _ _
      (ExprHasTypeWith.var _ "other" (Sum.inr cNum) rfl) (by decide) ?_
    rintro ty ⟨hZero, _, hNum, _⟩ benv env ⟨⟨hthis, hother, _⟩, _, _, hres⟩
    have hz := hZero _ hthis
    obtain ⟨n, hn⟩ := hNum _ hother
    refine ⟨trivial, Or.inr hres, ?_, ?_⟩
    · exact ⟨n, 0, hres.trans hn, hz, Nat.zero_le n⟩
    · exact ⟨n, n, hres.trans hn, hn, Nat.le_refl n⟩
  · refine methodOK_of_sem (Sum.inr cZero) mhMaxWithSucc (.var "s") _ _
      (ExprHasTypeWith.sub _ _ (Sum.inr cSucc) (Sum.inr cNum) _ _ _
        (ExprHasTypeWith.var _ "s" (Sum.inr cSucc) rfl)
        (InstanceOf.iface rfl (by decide))) (by decide) ?_
    rintro ty ⟨hZero, hSucc, _⟩ benv env ⟨⟨hthis, hs, _⟩, _, _, hres⟩
    have hz := hZero _ hthis
    obtain ⟨k, hk⟩ := hSucc _ hs
    refine ⟨trivial, Or.inr hres, ?_, ?_⟩
    · exact ⟨k + 1, 0, hres.trans hk, hz, Nat.zero_le _⟩
    · exact ⟨k + 1, k + 1, hres.trans hk, hk, Nat.le_refl _⟩
  · refine methodOK_of_sem (Sum.inr cZero) mhMinWith (.var thisVar) _ _
      (ExprHasTypeWith.sub _ _ (Sum.inr cZero) (Sum.inr cNum) _ _ _
        (ExprHasTypeWith.var _ thisVar (Sum.inr cZero) rfl)
        (InstanceOf.iface rfl (by decide))) (by decide) ?_
    rintro ty ⟨hZero, _, hNum, _⟩ benv env ⟨⟨hthis, hother, _⟩, _, _, hres⟩
    have hz := hZero _ hthis
    obtain ⟨n, hn⟩ := hNum _ hother
    refine ⟨trivial, Or.inl hres, ?_, ?_⟩
    · exact ⟨0, 0, hres.trans hz, hz, Nat.le_refl 0⟩
    · exact ⟨0, n, hres.trans hz, hn, Nat.zero_le n⟩
  · refine methodOK_of_sem (Sum.inr cZero) mhMinWithSucc (.var thisVar) _ _
      (ExprHasTypeWith.sub _ _ (Sum.inr cZero) (Sum.inr cNum) _ _ _
        (ExprHasTypeWith.var _ thisVar (Sum.inr cZero) rfl)
        (InstanceOf.iface rfl (by decide))) (by decide) ?_
    rintro ty ⟨hZero, hSucc, _⟩ benv env ⟨⟨hthis, hs, _⟩, _, _, hres⟩
    have hz := hZero _ hthis
    obtain ⟨k, hk⟩ := hSucc _ hs
    refine ⟨trivial, Or.inl hres, ?_, ?_⟩
    · exact ⟨0, 0, hres.trans hz, hz, Nat.le_refl 0⟩
    · exact ⟨0, k + 1, hres.trans hz, hk, Nat.zero_le _⟩
  · refine methodOK_of_sem (Sum.inr cZero) (mkHeader .top .top cNum "zeroTag" [])
      (.var thisVar) _ _
      (ExprHasTypeWith.sub _ _ (Sum.inr cZero) (Sum.inr cNum) _ _ _
        (ExprHasTypeWith.var _ thisVar (Sum.inr cZero) rfl)
        (InstanceOf.iface rfl (by decide))) (by decide) ?_
    exact fun _ _ _ _ _ ↦ ⟨trivial, trivial⟩

private theorem bSucc_ok : BodyOK maxEFlatTable (Sum.inr cSucc) bSucc := by
  intro m hm
  rw [bSucc_methods] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact MethodOK.abstract _
  · have htyp : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSucc) mhMaxWith)
        (.methodCall (.var "other") "maxWithSucc" [.var thisVar]) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var "other") (Sum.inr cNum) "maxWithSucc" [.var thisVar]
        ⟨mhMaxWithSucc, none⟩ _ _ [_] [_] "_x0" ["_x1"] [] [] (by decide)
        (ExprHasTypeWith.var _ "other" (Sum.inr cNum) rfl)
        (ExprHasTypeListWith.cons (ExprHasTypeWith.var _ thisVar (Sum.inr cSucc) rfl)
          (ExprHasTypeListWith.nil _) (by decide) (by decide))
        rfl (by decide) (fun v hv ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;>
            refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
              by decide, by decide, by decide, by decide, by decide⟩) (by decide) (by decide)
    refine methodOK_of_sem (Sum.inr cSucc) mhMaxWith
      (.methodCall (.var "other") "maxWithSucc" [.var thisVar]) _ _ htyp (by decide) ?_
    rintro ty ⟨_, hSucc, _⟩ benv env
      ⟨⟨hthis, _⟩, _, _, ⟨_, x0eq⟩, ⟨⟨_, x1eq⟩, _⟩, himp⟩
    change env "_x0" = env "other" at x0eq
    change env "_x1" = env thisVar at x1eq
    obtain ⟨k, hk⟩ := hSucc _ hthis
    have hpos : ∃ k', env "_x1" = .num (k' + 1) := ⟨k, x1eq.trans hk⟩
    obtain ⟨hor, ⟨a, b, ha, hb, hab⟩, ⟨c, d, hc, hd, hcd⟩⟩ := himp hpos
    change env "result" = ObjVal.num a at ha
    change env "_x0" = ObjVal.num b at hb
    change env "result" = ObjVal.num c at hc
    change env "_x1" = ObjVal.num d at hd
    refine ⟨⟨trivial, ⟨trivial, trivial⟩, hpos⟩, ?_, ?_, ?_⟩
    · rcases hor with hr | hr
      · change env "result" = env "_x0" at hr
        exact Or.inr (hr.trans x0eq)
      · change env "result" = env "_x1" at hr
        exact Or.inl (hr.trans x1eq)
    · rw [x1eq] at hd
      exact ⟨c, d, hc, hd, hcd⟩
    · rw [x0eq] at hb
      exact ⟨a, b, ha, hb, hab⟩
  · have hpred1 : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSucc) mhMaxWithSucc)
        (.methodCall (.var thisVar) "pred" []) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var thisVar) (Sum.inr cSucc) "pred" [] ⟨mhPred, none⟩
        _ _ [] [] "_p0" [] [] [] (by decide)
        (ExprHasTypeWith.var _ thisVar (Sum.inr cSucc) rfl) (ExprHasTypeListWith.nil _)
        rfl (by decide) (fun v hv ↦ by
          rw [List.mem_singleton] at hv; subst hv
          repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    have hpred2 : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSucc) mhMaxWithSucc)
        (.methodCall (.var "s") "pred" []) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var "s") (Sum.inr cSucc) "pred" [] ⟨mhPred, none⟩
        _ _ [] [] "_p1" [] [] [] (by decide)
        (ExprHasTypeWith.var _ "s" (Sum.inr cSucc) rfl) (ExprHasTypeListWith.nil _)
        rfl (by decide) (fun v hv ↦ by
          rw [List.mem_singleton] at hv; subst hv
          repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    have hmax : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSucc) mhMaxWithSucc)
        (.methodCall (.methodCall (.var thisVar) "pred" []) "maxWith"
          [.methodCall (.var "s") "pred" []]) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.methodCall (.var thisVar) "pred" []) (Sum.inr cNum) "maxWith"
        [.methodCall (.var "s") "pred" []] ⟨mhMaxWith, none⟩
        _ _ [_] [_] "_m0" ["_m1"] ["_p0"] ["_p1"] (by decide) hpred1
        (ExprHasTypeListWith.cons hpred2 (ExprHasTypeListWith.nil _) (by decide) (by decide))
        rfl (by decide) (fun v hv ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    have hnew : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSucc) mhMaxWithSucc)
        (.newObj cSucc [.methodCall (.methodCall (.var thisVar) "pred" []) "maxWith"
          [.methodCall (.var "s") "pred" []]]) (Sum.inr cSucc) _ _ _ :=
      ExprHasTypeWith.new _ cSucc bSucc
        [.methodCall (.methodCall (.var thisVar) "pred" []) "maxWith"
          [.methodCall (.var "s") "pred" []]]
        [_] [_] ["_n0"] ["_m0", "_m1", "_p0", "_p1"] (by decide)
        (ExprHasTypeListWith.cons hmax (ExprHasTypeListWith.nil _) (by decide) (by decide))
        rfl (by decide) (by decide) (by decide)
    have hsub := ExprHasTypeWith.sub _ _ (Sum.inr cSucc) (Sum.inr cNum) _ _ _ hnew
      (InstanceOf.iface rfl (by decide))
    refine methodOK_of_sem (Sum.inr cSucc) mhMaxWithSucc _ _ _ hsub (by decide) ?_
    rintro ty ⟨_, hSucc, _⟩ benv env
      ⟨⟨hthis, hs, _⟩, _, hresTy,
        ⟨⟨_, ⟨_, ⟨_, hm0_this⟩, _, himpP1⟩, ⟨⟨_, ⟨_, hm1_s⟩, _, himpP2⟩, _⟩, himpMax⟩,
          hgetRes⟩,
        _⟩
    change env "_p0" = env thisVar at hm0_this
    change env "_p1" = env "s" at hm1_s
    obtain ⟨k, hk⟩ := hSucc _ hthis
    obtain ⟨m, hm⟩ := hSucc _ hs
    obtain ⟨r, hr⟩ := hSucc _ hresTy
    have hp1 : (env "_p0").evalGetter? "pred" = some (env "_m0") :=
      himpP1 trivial
    have hp2 : (env "_p1").evalGetter? "pred" = some (env "_m1") :=
      himpP2 trivial
    have hm0_val : env "_m0" = .num k := by
      have h1 : env "_p0" = .num (k + 1) := hm0_this.trans hk
      rw [h1, ObjVal.evalGetter?_succ_pred] at hp1
      exact (Option.some.inj hp1).symm
    have hm1_val : env "_m1" = .num m := by
      have h2 : env "_p1" = .num (m + 1) := hm1_s.trans hm
      rw [h2, ObjVal.evalGetter?_succ_pred] at hp2
      exact (Option.some.inj hp2).symm
    obtain ⟨hor, ⟨a, b, ha, hb, hab⟩, ⟨c, d, hc, hd, hcd⟩⟩ := himpMax trivial
    change env "_n0" = ObjVal.num a at ha
    change env "_m0" = ObjVal.num b at hb
    change env "_n0" = ObjVal.num c at hc
    change env "_m1" = ObjVal.num d at hd
    have hn0_eq : env "_n0" = .num r := by
      have hg := hgetRes trivial
      change (env resultVar).evalGetter? "pred" = some (env "_n0") at hg
      rw [hr, ObjVal.evalGetter?_succ_pred] at hg
      exact (Option.some.inj hg).symm
    rw [hn0_eq] at ha hc
    rw [hm0_val] at hb
    rw [hm1_val] at hd
    cases ha; cases hb; cases hc; cases hd
    refine ⟨⟨⟨⟨⟨trivial, trivial, trivial⟩, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩,
        trivial⟩, ⟨trivial, trivial⟩⟩, ?_, ?_, ?_⟩
    · rcases hor with h_eq | h_eq
      · change env "_n0" = env "_m0" at h_eq
        left
        have hrk : r = k := by
          have : ObjVal.num r = ObjVal.num k := hn0_eq.symm.trans (h_eq.trans hm0_val)
          cases this; rfl
        change env resultVar = env thisVar
        rw [hr, hk, hrk]
      · change env "_n0" = env "_m1" at h_eq
        right
        have hrm : r = m := by
          have : ObjVal.num r = ObjVal.num m := hn0_eq.symm.trans (h_eq.trans hm1_val)
          cases this; rfl
        change env resultVar = env "s"
        rw [hr, hm, hrm]
    · exact ⟨r + 1, k + 1, hr, hk, Nat.succ_le_succ hab⟩
    · exact ⟨r + 1, m + 1, hr, hm, Nat.succ_le_succ hcd⟩
  · have htyp : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSucc) mhMinWith)
        (.methodCall (.var "other") "minWithSucc" [.var thisVar]) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var "other") (Sum.inr cNum) "minWithSucc" [.var thisVar]
        ⟨mhMinWithSucc, none⟩ _ _ [_] [_] "_x0" ["_x1"] [] [] (by decide)
        (ExprHasTypeWith.var _ "other" (Sum.inr cNum) rfl)
        (ExprHasTypeListWith.cons (ExprHasTypeWith.var _ thisVar (Sum.inr cSucc) rfl)
          (ExprHasTypeListWith.nil _) (by decide) (by decide))
        rfl (by decide) (fun v hv ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    refine methodOK_of_sem (Sum.inr cSucc) mhMinWith
      (.methodCall (.var "other") "minWithSucc" [.var thisVar]) _ _ htyp (by decide) ?_
    rintro ty ⟨_, hSucc, _⟩ benv env
      ⟨⟨hthis, _⟩, _, _, ⟨_, x0eq⟩, ⟨⟨_, x1eq⟩, _⟩, himp⟩
    change env "_x0" = env "other" at x0eq
    change env "_x1" = env thisVar at x1eq
    obtain ⟨k, hk⟩ := hSucc _ hthis
    have hpos : ∃ k', env "_x1" = .num (k' + 1) := ⟨k, x1eq.trans hk⟩
    obtain ⟨hor, ⟨a, b, ha, hb, hab⟩, ⟨c, d, hc, hd, hcd⟩⟩ := himp hpos
    change env "result" = ObjVal.num a at ha
    change env "_x0" = ObjVal.num b at hb
    change env "result" = ObjVal.num c at hc
    change env "_x1" = ObjVal.num d at hd
    refine ⟨⟨trivial, ⟨trivial, trivial⟩, hpos⟩, ?_, ?_, ?_⟩
    · rcases hor with hr | hr
      · change env "result" = env "_x0" at hr
        exact Or.inr (hr.trans x0eq)
      · change env "result" = env "_x1" at hr
        exact Or.inl (hr.trans x1eq)
    · rw [x1eq] at hd
      exact ⟨c, d, hc, hd, hcd⟩
    · rw [x0eq] at hb
      exact ⟨a, b, ha, hb, hab⟩
  · have hpred1 : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSucc) mhMinWithSucc)
        (.methodCall (.var thisVar) "pred" []) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var thisVar) (Sum.inr cSucc) "pred" [] ⟨mhPred, none⟩
        _ _ [] [] "_p0" [] [] [] (by decide)
        (ExprHasTypeWith.var _ thisVar (Sum.inr cSucc) rfl) (ExprHasTypeListWith.nil _)
        rfl (by decide) (fun v hv ↦ by
          rw [List.mem_singleton] at hv; subst hv
          repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    have hpred2 : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSucc) mhMinWithSucc)
        (.methodCall (.var "s") "pred" []) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var "s") (Sum.inr cSucc) "pred" [] ⟨mhPred, none⟩
        _ _ [] [] "_p1" [] [] [] (by decide)
        (ExprHasTypeWith.var _ "s" (Sum.inr cSucc) rfl) (ExprHasTypeListWith.nil _)
        rfl (by decide) (fun v hv ↦ by
          rw [List.mem_singleton] at hv; subst hv
          repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    have hmin : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSucc) mhMinWithSucc)
        (.methodCall (.methodCall (.var thisVar) "pred" []) "minWith"
          [.methodCall (.var "s") "pred" []]) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.methodCall (.var thisVar) "pred" []) (Sum.inr cNum) "minWith"
        [.methodCall (.var "s") "pred" []] ⟨mhMinWith, none⟩
        _ _ [_] [_] "_m0" ["_m1"] ["_p0"] ["_p1"] (by decide) hpred1
        (ExprHasTypeListWith.cons hpred2 (ExprHasTypeListWith.nil _) (by decide) (by decide))
        rfl (by decide) (fun v hv ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    have hnew : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSucc) mhMinWithSucc)
        (.newObj cSucc [.methodCall (.methodCall (.var thisVar) "pred" []) "minWith"
          [.methodCall (.var "s") "pred" []]]) (Sum.inr cSucc) _ _ _ :=
      ExprHasTypeWith.new _ cSucc bSucc
        [.methodCall (.methodCall (.var thisVar) "pred" []) "minWith"
          [.methodCall (.var "s") "pred" []]]
        [_] [_] ["_n0"] ["_m0", "_m1", "_p0", "_p1"] (by decide)
        (ExprHasTypeListWith.cons hmin (ExprHasTypeListWith.nil _) (by decide) (by decide))
        rfl (by decide) (by decide) (by decide)
    have hsub := ExprHasTypeWith.sub _ _ (Sum.inr cSucc) (Sum.inr cNum) _ _ _ hnew
      (InstanceOf.iface rfl (by decide))
    refine methodOK_of_sem (Sum.inr cSucc) mhMinWithSucc _ _ _ hsub (by decide) ?_
    rintro ty ⟨_, hSucc, _⟩ benv env
      ⟨⟨hthis, hs, _⟩, _, hresTy,
        ⟨⟨_, ⟨_, ⟨_, hm0_this⟩, _, himpP1⟩, ⟨⟨_, ⟨_, hm1_s⟩, _, himpP2⟩, _⟩, himpMin⟩,
          hgetRes⟩,
        _⟩
    change env "_p0" = env thisVar at hm0_this
    change env "_p1" = env "s" at hm1_s
    obtain ⟨k, hk⟩ := hSucc _ hthis
    obtain ⟨m, hm⟩ := hSucc _ hs
    obtain ⟨r, hr⟩ := hSucc _ hresTy
    have hp1 : (env "_p0").evalGetter? "pred" = some (env "_m0") :=
      himpP1 trivial
    have hp2 : (env "_p1").evalGetter? "pred" = some (env "_m1") :=
      himpP2 trivial
    have hm0_val : env "_m0" = .num k := by
      have h1 : env "_p0" = .num (k + 1) := hm0_this.trans hk
      rw [h1, ObjVal.evalGetter?_succ_pred] at hp1
      exact (Option.some.inj hp1).symm
    have hm1_val : env "_m1" = .num m := by
      have h2 : env "_p1" = .num (m + 1) := hm1_s.trans hm
      rw [h2, ObjVal.evalGetter?_succ_pred] at hp2
      exact (Option.some.inj hp2).symm
    obtain ⟨hor, ⟨a, b, ha, hb, hab⟩, ⟨c, d, hc, hd, hcd⟩⟩ := himpMin trivial
    change env "_n0" = ObjVal.num a at ha
    change env "_m0" = ObjVal.num b at hb
    change env "_n0" = ObjVal.num c at hc
    change env "_m1" = ObjVal.num d at hd
    have hn0_eq : env "_n0" = .num r := by
      have hg := hgetRes trivial
      change (env resultVar).evalGetter? "pred" = some (env "_n0") at hg
      rw [hr, ObjVal.evalGetter?_succ_pred] at hg
      exact (Option.some.inj hg).symm
    rw [hn0_eq] at ha hc
    rw [hm0_val] at hb
    rw [hm1_val] at hd
    cases ha; cases hb; cases hc; cases hd
    refine ⟨⟨⟨⟨⟨trivial, trivial, trivial⟩, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩,
        trivial⟩, ⟨trivial, trivial⟩⟩, ?_, ?_, ?_⟩
    · rcases hor with h_eq | h_eq
      · change env "_n0" = env "_m0" at h_eq
        left
        have hrk : r = k := by
          have : ObjVal.num r = ObjVal.num k := hn0_eq.symm.trans (h_eq.trans hm0_val)
          cases this; rfl
        change env resultVar = env thisVar
        rw [hr, hk, hrk]
      · change env "_n0" = env "_m1" at h_eq
        right
        have hrm : r = m := by
          have : ObjVal.num r = ObjVal.num m := hn0_eq.symm.trans (h_eq.trans hm1_val)
          cases this; rfl
        change env resultVar = env "s"
        rw [hr, hm, hrm]
    · exact ⟨r + 1, k + 1, hr, hk, Nat.succ_le_succ hab⟩
    · exact ⟨r + 1, m + 1, hr, hm, Nat.succ_le_succ hcd⟩
  · refine methodOK_of_sem (Sum.inr cSucc) (mkHeader .top .top cNum "succTag" [])
      (.var thisVar) _ _
      (ExprHasTypeWith.sub _ _ (Sum.inr cSucc) (Sum.inr cNum) _ _ _
        (ExprHasTypeWith.var _ thisVar (Sum.inr cSucc) rfl)
        (InstanceOf.iface rfl (by decide))) (by decide) ?_
    exact fun _ _ _ _ _ ↦ ⟨trivial, trivial⟩

private theorem bList_ok : BodyOK maxEFlatTable (Sum.inr cList) bList := by
  intro m hm
  rw [bList_methods] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact MethodOK.abstract _

private theorem bSingleList_ok : BodyOK maxEFlatTable (Sum.inr cSingleList) bSingleList := by
  intro m hm
  rw [bSingleList_methods] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact MethodOK.abstract _
  · have hzero : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSingleList) mhSize)
        (.newObj cZero []) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.sub _ _ (Sum.inr cZero) (Sum.inr cNum) _ _ _
        (ExprHasTypeWith.new _ cZero bZero [] [] [] [] [] rfl (ExprHasTypeListWith.nil _)
          rfl (by decide) (by decide) (by decide))
        (InstanceOf.iface rfl (by decide))
    have hsucc : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSingleList) mhSize)
        (.newObj cSucc [.newObj cZero []]) (Sum.inr cSucc) _ _ _ :=
      ExprHasTypeWith.new _ cSucc bSucc [.newObj cZero []] [_] [_] ["_z0"] [] rfl
        (ExprHasTypeListWith.cons hzero (ExprHasTypeListWith.nil _) (by decide) (by decide))
        rfl (by decide) (by decide) (by decide)
    have hsub := ExprHasTypeWith.sub _ _ (Sum.inr cSucc) (Sum.inr cNum) _ _ _ hsucc
      (InstanceOf.iface rfl (by decide))
    refine methodOK_of_sem (Sum.inr cSingleList) mhSize _ _ _ hsub (by decide) ?_
    rintro ty ⟨hZero, hSucc, _, hSingle, _⟩ benv env
      ⟨⟨hthis, _⟩, _, hres, ⟨⟨⟨hz, _⟩, hget⟩, _⟩⟩
    obtain ⟨a, ha⟩ := hSingle _ hthis
    obtain ⟨r, hr⟩ := hSucc _ hres
    have hz0 := hZero _ hz
    change env "_z0" = .num 0 at hz0
    have hg := hget trivial
    change (env resultVar).evalGetter? "pred" = some (env "_z0") at hg
    rw [hr, hz0, ObjVal.evalGetter?_succ_pred] at hg
    have hr0 : r = 0 := by
      have : ObjVal.num r = ObjVal.num 0 := Option.some.inj hg
      cases this; rfl
    refine ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨trivial, trivial⟩⟩, ?_⟩
    change (env thisVar).evalGetter? "size" = some (env resultVar)
    rw [ha, hr, hr0, ObjVal.evalGetter?_single_size]
  · refine methodOK_of_sem (Sum.inr cSingleList) mhTailIface (.var thisVar) _ _
      (ExprHasTypeWith.sub _ _ (Sum.inr cSingleList) (Sum.inr cList) _ _ _
        (ExprHasTypeWith.var _ thisVar (Sum.inr cSingleList) rfl)
        (InstanceOf.iface rfl (by decide))) (by decide) ?_
    rintro ty ⟨_, _, _, hSingle, _⟩ benv env ⟨⟨hthis, _⟩, hgt, _⟩
    obtain ⟨a, ha⟩ := hSingle _ hthis
    rcases hgt with ⟨h, h', t', hlist⟩
    rw [ha] at hlist
    cases hlist
  · have harg : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSingleList) mhFoldMax)
        (.var thisVar) (Sum.inr cList) _ _ _ :=
      ExprHasTypeWith.sub _ _ (Sum.inr cSingleList) (Sum.inr cList) _ _ _
        (ExprHasTypeWith.var _ thisVar (Sum.inr cSingleList) rfl)
        (InstanceOf.iface rfl (by decide))
    have htyp : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSingleList) mhFoldMax)
        (.methodCall (.var "h") "accessHead" [.var thisVar]) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var "h") (Sum.inr cMaxHandler) "accessHead" [.var thisVar]
        ⟨mhAccessHead, none⟩ _ _ [_] [_] "_h0" ["_l0"] [] [] (by decide)
        (ExprHasTypeWith.var _ "h" (Sum.inr cMaxHandler) rfl)
        (exprHasTypeListWith_single harg) rfl (by decide)
        (forall_pair (by repeat (first | refine ⟨?_, ?_⟩ | decide))
          (by repeat (first | refine ⟨?_, ?_⟩ | decide)))
        (by decide) (by decide)
    refine methodOK_of_sem (Sum.inr cSingleList) mhFoldMax _ _ _ htyp (by decide) ?_
    rintro ty ⟨_, _, _, hSingle, _⟩ benv env
      ⟨⟨hthis, _⟩, _, _, _, ⟨⟨_, hl0⟩, _⟩, himp⟩
    change env "_l0" = env thisVar at hl0
    obtain ⟨a, ha⟩ := hSingle _ hthis
    have hpos : ∃ h t, env "_l0" = .list h t := ⟨a, [], hl0.trans ha⟩
    have hget := himp hpos
    change (env "_l0").evalGetter? "element" = some (env "result") at hget
    rw [hl0, ha, ObjVal.evalGetter?_single_element] at hget
    have hres : env "result" = .num a := (Option.some.inj hget).symm
    refine ⟨⟨trivial, ⟨trivial, trivial⟩, hpos⟩, ⟨a, [], a, ha, hres, List.mem_cons_self⟩,
      fun n hn ↦ ?_⟩
    rcases hn with ⟨h, t, b, hlt, hbn, hb⟩
    obtain rfl : n = b := Option.some.inj hbn
    rw [ha] at hlt
    cases hlt
    obtain rfl : n = a := List.mem_singleton.1 hb
    exact ⟨n, n, hres, rfl, Nat.le_refl n⟩
  · have harg : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSingleList) mhFoldMin)
        (.var thisVar) (Sum.inr cList) _ _ _ :=
      ExprHasTypeWith.sub _ _ (Sum.inr cSingleList) (Sum.inr cList) _ _ _
        (ExprHasTypeWith.var _ thisVar (Sum.inr cSingleList) rfl)
        (InstanceOf.iface rfl (by decide))
    have htyp : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cSingleList) mhFoldMin)
        (.methodCall (.var "h") "accessHead" [.var thisVar]) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var "h") (Sum.inr cMinHandler) "accessHead" [.var thisVar]
        ⟨mhAccessHead, none⟩ _ _ [_] [_] "_h0" ["_l0"] [] [] (by decide)
        (ExprHasTypeWith.var _ "h" (Sum.inr cMinHandler) rfl)
        (exprHasTypeListWith_single harg) rfl (by decide)
        (forall_pair (by repeat (first | refine ⟨?_, ?_⟩ | decide))
          (by repeat (first | refine ⟨?_, ?_⟩ | decide)))
        (by decide) (by decide)
    refine methodOK_of_sem (Sum.inr cSingleList) mhFoldMin _ _ _ htyp (by decide) ?_
    rintro ty ⟨_, _, _, hSingle, _⟩ benv env
      ⟨⟨hthis, _⟩, _, _, _, ⟨⟨_, hl0⟩, _⟩, himp⟩
    change env "_l0" = env thisVar at hl0
    obtain ⟨a, ha⟩ := hSingle _ hthis
    have hpos : ∃ h t, env "_l0" = .list h t := ⟨a, [], hl0.trans ha⟩
    have hget := himp hpos
    change (env "_l0").evalGetter? "element" = some (env "result") at hget
    rw [hl0, ha, ObjVal.evalGetter?_single_element] at hget
    have hres : env "result" = .num a := (Option.some.inj hget).symm
    refine ⟨⟨trivial, ⟨trivial, trivial⟩, hpos⟩, ⟨a, [], a, ha, hres, List.mem_cons_self⟩,
      fun n hn ↦ ?_⟩
    rcases hn with ⟨h, t, b, hlt, hbn, hb⟩
    obtain rfl : n = b := Option.some.inj hbn
    rw [ha] at hlt
    cases hlt
    obtain rfl : n = a := List.mem_singleton.1 hb
    exact ⟨n, n, hres, rfl, Nat.le_refl n⟩
  · have hzero : ExprHasTypeWith maxEFlatTable
        (methodTypeEnv (Sum.inr cSingleList) (mkHeader .top .top cNum "singleTag" []))
        (.newObj cZero []) (Sum.inr cZero) _ _ _ :=
      ExprHasTypeWith.new _ cZero bZero [] [] [] [] [] rfl (ExprHasTypeListWith.nil _)
        rfl (by decide) (by decide) (by decide)
    have hsub := ExprHasTypeWith.sub _ _ (Sum.inr cZero) (Sum.inr cNum) _ _ _ hzero
      (InstanceOf.iface rfl (by decide))
    refine methodOK_of_sem (Sum.inr cSingleList) (mkHeader .top .top cNum "singleTag" [])
      (.newObj cZero []) _ _ hsub (by decide) ?_
    exact fun _ _ _ _ _ ↦ ⟨⟨trivial, trivial⟩, trivial⟩

private theorem bConsList_ok : BodyOK maxEFlatTable (Sum.inr cConsList) bConsList := by
  intro m hm
  rw [bConsList_methods] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact MethodOK.abstract _
  · exact MethodOK.abstract _
  · have htail : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cConsList) mhSize)
        (.methodCall (.var thisVar) "tail" []) (Sum.inr cList) _ _ _ :=
      ExprHasTypeWith.method _ (.var thisVar) (Sum.inr cConsList) "tail" [] ⟨mhTailGetter, none⟩
        _ _ [] [] "_t0" [] [] [] (by decide)
        (ExprHasTypeWith.var _ thisVar (Sum.inr cConsList) rfl) (ExprHasTypeListWith.nil _)
        rfl (by decide) (fun v hv ↦ by
          rw [List.mem_singleton] at hv; subst hv
          repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    have hsize : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cConsList) mhSize)
        (.methodCall (.methodCall (.var thisVar) "tail" []) "size" []) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.methodCall (.var thisVar) "tail" []) (Sum.inr cList) "size" []
        ⟨mhSize, none⟩ _ _ [] [] "_s0" [] ["_t0"] [] (by decide) htail
        (ExprHasTypeListWith.nil _) rfl (by decide)
        (fun v hv ↦ by
          rw [List.mem_singleton] at hv; subst hv
          repeat (first | refine ⟨?_, ?_⟩ | decide)) (by decide) (by decide)
    have hnew : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cConsList) mhSize)
        (.newObj cSucc [.methodCall (.methodCall (.var thisVar) "tail" []) "size" []])
        (Sum.inr cSucc) _ _ _ :=
      ExprHasTypeWith.new _ cSucc bSucc
        [.methodCall (.methodCall (.var thisVar) "tail" []) "size" []]
        [_] [_] ["_n0"] ["_s0", "_t0"] rfl
        (ExprHasTypeListWith.cons hsize (ExprHasTypeListWith.nil _) (by decide) (by decide))
        rfl (by decide) (by decide) (by decide)
    have hsub := ExprHasTypeWith.sub _ _ (Sum.inr cSucc) (Sum.inr cNum) _ _ _ hnew
      (InstanceOf.iface rfl (by decide))
    refine methodOK_of_sem (Sum.inr cConsList) mhSize _ _ _ hsub (by decide) ?_
    rintro ty ⟨_, hSucc, _, _, hCons, _⟩ benv env
      ⟨⟨hthis, _⟩, _, hres, ⟨⟨_, ⟨_, ⟨_, ht0⟩, _, himpT⟩, _, himpS⟩, hgetPred⟩, _⟩
    change env "_t0" = env thisVar at ht0
    obtain ⟨a, b, bs, ha⟩ := hCons _ hthis
    obtain ⟨r, hr⟩ := hSucc _ hres
    have hteq := himpT trivial
    rcases hteq with ⟨h₁, h₂, t₂, hl₁, hs0⟩
    change env "_t0" = ObjVal.list h₁ (h₂ :: t₂) at hl₁
    change env "_s0" = ObjVal.list h₂ t₂ at hs0
    rw [ht0, ha] at hl₁
    cases hl₁
    have hs_get := himpS trivial
    change (env "_s0").evalGetter? "size" = some (env "_n0") at hs_get
    have hp := hgetPred trivial
    change (env resultVar).evalGetter? "pred" = some (env "_n0") at hp
    rw [hr, ObjVal.evalGetter?_succ_pred] at hp
    refine ⟨⟨⟨⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩, trivial⟩, ⟨trivial, trivial⟩⟩, ?_⟩
    change (env thisVar).evalGetter? "size" = some (env resultVar)
    cases bs with
    | nil =>
        rw [hs0, ObjVal.evalGetter?_single_size] at hs_get
        have hr1 : r = 1 := by
          have : some (ObjVal.num r) = some (ObjVal.num 1) := hp.trans hs_get.symm
          cases this; rfl
        rw [ha, hr, hr1, ObjVal.evalGetter?_cons_size]
        rfl
    | cons c cs =>
        rw [hs0, ObjVal.evalGetter?_cons_size] at hs_get
        have hrc : r = 2 + cs.length := by
          have : some (ObjVal.num r) = some (ObjVal.num (2 + cs.length)) := hp.trans hs_get.symm
          cases this; rfl
        rw [ha, hr, hrc, ObjVal.evalGetter?_cons_size]
        simp [Nat.add_assoc, Nat.add_comm]
        omega
  · have harg : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cConsList) mhFoldMax)
        (.var thisVar) (Sum.inr cList) _ _ _ :=
      ExprHasTypeWith.sub _ _ (Sum.inr cConsList) (Sum.inr cList) _ _ _
        (ExprHasTypeWith.var _ thisVar (Sum.inr cConsList) rfl)
        (InstanceOf.iface rfl (by decide))
    have hhead : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cConsList) mhFoldMax)
        (.methodCall (.var "h") "accessHead" [.var thisVar]) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var "h") (Sum.inr cMaxHandler) "accessHead" [.var thisVar]
        ⟨mhAccessHead, none⟩ _ _ [_] [_] "_h0" ["_l0"] [] [] (by decide)
        (ExprHasTypeWith.var _ "h" (Sum.inr cMaxHandler) rfl)
        (exprHasTypeListWith_single harg) rfl (by decide)
        (forall_pair (by repeat (first | refine ⟨?_, ?_⟩ | decide))
          (by repeat (first | refine ⟨?_, ?_⟩ | decide)))
        (by decide) (by decide)
    have htail : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cConsList) mhFoldMax)
        (.methodCall (.var "h") "maxTail" [.var thisVar]) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var "h") (Sum.inr cMaxHandler) "maxTail" [.var thisVar]
        ⟨mhMaxTail, none⟩ _ _ [_] [_] "_h1" ["_l1"] [] [] (by decide)
        (ExprHasTypeWith.var _ "h" (Sum.inr cMaxHandler) rfl)
        (exprHasTypeListWith_single harg) rfl (by decide)
        (forall_pair (by repeat (first | refine ⟨?_, ?_⟩ | decide))
          (by repeat (first | refine ⟨?_, ?_⟩ | decide)))
        (by decide) (by decide)
    have hmax : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cConsList) mhFoldMax)
        (.methodCall (.methodCall (.var "h") "accessHead" [.var thisVar]) "maxWith"
          [.methodCall (.var "h") "maxTail" [.var thisVar]]) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.methodCall (.var "h") "accessHead" [.var thisVar])
        (Sum.inr cNum) "maxWith" [.methodCall (.var "h") "maxTail" [.var thisVar]]
        ⟨mhMaxWith, none⟩ _ _ [_] [_] "_m0" ["_m1"] ["_h0", "_l0"] ["_h1", "_l1"] (by decide)
        hhead (ExprHasTypeListWith.cons htail (ExprHasTypeListWith.nil _) (by decide) (by decide))
        rfl (by decide) (fun v hv ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    refine methodOK_of_sem (Sum.inr cConsList) mhFoldMax _ _ _ hmax (by decide) ?_
    rintro ty ⟨_, _, _, _, hCons, _⟩ benv env
      ⟨⟨hthis, _⟩, _, _,
        ⟨_, _, ⟨⟨_, hl0⟩, _⟩, himpH⟩,
        ⟨⟨_, _, ⟨⟨_, hl1⟩, _⟩, himpT⟩, _⟩,
        himpM⟩
    obtain ⟨a, b, bs, ha⟩ := hCons _ hthis
    change env "_l0" = env thisVar at hl0
    change env "_l1" = env thisVar at hl1
    have hpos0 : ∃ h t, env "_l0" = .list h t := ⟨a, b :: bs, hl0.trans ha⟩
    have hgt1 : ∃ h h' t', env "_l1" = .list h (h' :: t') := ⟨a, b, bs, hl1.trans ha⟩
    have hgetH := himpH hpos0
    change (env "_l0").evalGetter? "element" = some (env "_m0") at hgetH
    rw [hl0, ha, ObjVal.evalGetter?_cons_element] at hgetH
    have hm0_val : env "_m0" = .num a := (Option.some.inj hgetH).symm
    obtain ⟨⟨h₁, t₁, m, hl1_eq, hm1_val, hm_mem⟩, hmaxTail⟩ := himpT hgt1
    change env "_l1" = ObjVal.list h₁ t₁ at hl1_eq
    change env "_m1" = ObjVal.num m at hm1_val
    rw [hl1, ha] at hl1_eq
    cases hl1_eq
    obtain ⟨hor, ⟨r₁, n₁, hr₁, hn₁, hrn₁⟩, ⟨r₂, n₂, hr₂, hn₂, hrn₂⟩⟩ := himpM trivial
    change env "result" = ObjVal.num r₁ at hr₁
    change env "_m0" = ObjVal.num n₁ at hn₁
    change env "result" = ObjVal.num r₂ at hr₂
    change env "_m1" = ObjVal.num n₂ at hn₂
    obtain rfl : a = n₁ := by
      have : ObjVal.num a = ObjVal.num n₁ := hm0_val.symm.trans hn₁
      cases this; rfl
    obtain rfl : m = n₂ := by
      have : ObjVal.num m = ObjVal.num n₂ := hm1_val.symm.trans hn₂
      cases this; rfl
    obtain rfl : r₁ = r₂ := by
      have : ObjVal.num r₁ = ObjVal.num r₂ := hr₁.symm.trans hr₂
      cases this; rfl
    refine ⟨⟨⟨trivial, ⟨trivial, trivial⟩, hpos0⟩,
        ⟨⟨trivial, ⟨trivial, trivial⟩, hgt1⟩, trivial⟩, trivial⟩, ?_, ?_⟩
    · refine ⟨a, b :: bs, r₁, ha, hr₁, ?_⟩
      rcases hor with heq | heq
      · change env "result" = env "_m0" at heq
        obtain rfl : r₁ = a := by
          have : ObjVal.num r₁ = ObjVal.num a := hr₁.symm.trans (heq.trans hm0_val)
          cases this; rfl
        exact List.mem_cons_self
      · change env "result" = env "_m1" at heq
        obtain rfl : r₁ = m := by
          have : ObjVal.num r₁ = ObjVal.num m := hr₁.symm.trans (heq.trans hm1_val)
          cases this; rfl
        exact List.mem_cons_of_mem _ hm_mem
    · rintro n ⟨h, t, x, hlt, hxn, hx⟩
      obtain rfl : n = x := Option.some.inj hxn
      rw [ha] at hlt
      cases hlt
      rcases List.mem_cons.1 hx with rfl | hx_tail
      · exact ⟨r₁, n, hr₁, rfl, hrn₁⟩
      · obtain ⟨m', x', hm', hx', hmx⟩ := hmaxTail n ⟨a, b :: bs, n, hl1.trans ha, rfl, hx_tail⟩
        change env "_m1" = ObjVal.num m' at hm'
        obtain rfl : m = m' := by
          have : ObjVal.num m = ObjVal.num m' := hm1_val.symm.trans hm'
          cases this; rfl
        obtain rfl : n = x' := Option.some.inj hx'
        exact ⟨r₁, n, hr₁, rfl, Nat.le_trans hmx hrn₂⟩
  · have harg : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cConsList) mhFoldMin)
        (.var thisVar) (Sum.inr cList) _ _ _ :=
      ExprHasTypeWith.sub _ _ (Sum.inr cConsList) (Sum.inr cList) _ _ _
        (ExprHasTypeWith.var _ thisVar (Sum.inr cConsList) rfl)
        (InstanceOf.iface rfl (by decide))
    have hhead : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cConsList) mhFoldMin)
        (.methodCall (.var "h") "accessHead" [.var thisVar]) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var "h") (Sum.inr cMinHandler) "accessHead" [.var thisVar]
        ⟨mhAccessHead, none⟩ _ _ [_] [_] "_h0" ["_l0"] [] [] (by decide)
        (ExprHasTypeWith.var _ "h" (Sum.inr cMinHandler) rfl)
        (exprHasTypeListWith_single harg) rfl (by decide)
        (forall_pair (by repeat (first | refine ⟨?_, ?_⟩ | decide))
          (by repeat (first | refine ⟨?_, ?_⟩ | decide)))
        (by decide) (by decide)
    have htail : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cConsList) mhFoldMin)
        (.methodCall (.var thisVar) "tail" []) (Sum.inr cList) _ _ _ :=
      ExprHasTypeWith.method _ (.var thisVar) (Sum.inr cConsList) "tail" [] ⟨mhTailGetter, none⟩
        _ _ [] [] "_t1" [] [] [] (by decide)
        (ExprHasTypeWith.var _ thisVar (Sum.inr cConsList) rfl)
        (ExprHasTypeListWith.nil _) rfl (by decide)
        (fun v hv ↦ by
          rw [List.mem_singleton] at hv; subst hv
          repeat (first | refine ⟨?_, ?_⟩ | decide)) (by decide) (by decide)
    have hminElem : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cConsList) mhFoldMin)
        (.methodCall (.var "h") "minElement" [.methodCall (.var thisVar) "tail" []])
        (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var "h") (Sum.inr cMinHandler) "minElement"
        [.methodCall (.var thisVar) "tail" []] ⟨mhMinElement, none⟩
        _ _ [_] [_] "_h1" ["_l1"] [] ["_t1"] (by decide)
        (ExprHasTypeWith.var _ "h" (Sum.inr cMinHandler) rfl)
        (ExprHasTypeListWith.cons htail (ExprHasTypeListWith.nil _) (by decide) (by decide))
        rfl (by decide) (fun v hv ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    have hmin : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inr cConsList) mhFoldMin)
        (.methodCall (.methodCall (.var "h") "accessHead" [.var thisVar]) "minWith"
          [.methodCall (.var "h") "minElement" [.methodCall (.var thisVar) "tail" []]])
        (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.methodCall (.var "h") "accessHead" [.var thisVar])
        (Sum.inr cNum) "minWith"
        [.methodCall (.var "h") "minElement" [.methodCall (.var thisVar) "tail" []]]
        ⟨mhMinWith, none⟩ _ _ [_] [_] "_m0" ["_m1"] ["_h0", "_l0"] ["_h1", "_l1", "_t1"]
        (by decide) hhead
        (ExprHasTypeListWith.cons hminElem (ExprHasTypeListWith.nil _) (by decide) (by decide))
        rfl (by decide) (fun v hv ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    refine methodOK_of_sem (Sum.inr cConsList) mhFoldMin _ _ _ hmin (by decide) ?_
    rintro ty ⟨_, _, _, _, hCons, _⟩ benv env
      ⟨⟨hthis, _⟩, _, _,
        ⟨_, _, ⟨⟨_, hl0⟩, _⟩, himpH⟩,
        ⟨⟨_, _, ⟨⟨_, ⟨_, ht1⟩, _, himpTail⟩, _⟩, himpMinElem⟩, _⟩,
        himpM⟩
    obtain ⟨a, b, bs, ha⟩ := hCons _ hthis
    change env "_l0" = env thisVar at hl0
    change env "_t1" = env thisVar at ht1
    have hpos0 : ∃ h t, env "_l0" = .list h t := ⟨a, b :: bs, hl0.trans ha⟩
    have hgetH := himpH hpos0
    change (env "_l0").evalGetter? "element" = some (env "_m0") at hgetH
    rw [hl0, ha, ObjVal.evalGetter?_cons_element] at hgetH
    have hm0_val : env "_m0" = .num a := (Option.some.inj hgetH).symm
    obtain ⟨h₁, h₂, t₂, ht1_eq, hl1_eq⟩ := himpTail trivial
    change env "_t1" = ObjVal.list h₁ (h₂ :: t₂) at ht1_eq
    change env "_l1" = ObjVal.list h₂ t₂ at hl1_eq
    rw [ht1, ha] at ht1_eq
    cases ht1_eq
    have hpos1 : ∃ h t, env "_l1" = .list h t := ⟨b, bs, hl1_eq⟩
    obtain ⟨⟨h₃, t₃, m, hl1_eq', hm1_val, hm_mem⟩, hminTail⟩ := himpMinElem hpos1
    change env "_l1" = ObjVal.list h₃ t₃ at hl1_eq'
    change env "_m1" = ObjVal.num m at hm1_val
    rw [hl1_eq] at hl1_eq'
    cases hl1_eq'
    obtain ⟨hor, ⟨r₁, n₁, hr₁, hn₁, hrn₁⟩, ⟨r₂, n₂, hr₂, hn₂, hrn₂⟩⟩ := himpM trivial
    change env "result" = ObjVal.num r₁ at hr₁
    change env "_m0" = ObjVal.num n₁ at hn₁
    change env "result" = ObjVal.num r₂ at hr₂
    change env "_m1" = ObjVal.num n₂ at hn₂
    obtain rfl : a = n₁ := by
      have : ObjVal.num a = ObjVal.num n₁ := hm0_val.symm.trans hn₁
      cases this; rfl
    obtain rfl : m = n₂ := by
      have : ObjVal.num m = ObjVal.num n₂ := hm1_val.symm.trans hn₂
      cases this; rfl
    obtain rfl : r₁ = r₂ := by
      have : ObjVal.num r₁ = ObjVal.num r₂ := hr₁.symm.trans hr₂
      cases this; rfl
    refine ⟨⟨⟨trivial, ⟨trivial, trivial⟩, hpos0⟩,
        ⟨⟨trivial, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, hpos1⟩, trivial⟩, trivial⟩, ?_, ?_⟩
    · refine ⟨a, b :: bs, r₁, ha, hr₁, ?_⟩
      rcases hor with heq | heq
      · change env "result" = env "_m0" at heq
        obtain rfl : r₁ = a := by
          have : ObjVal.num r₁ = ObjVal.num a := hr₁.symm.trans (heq.trans hm0_val)
          cases this; rfl
        exact List.mem_cons_self
      · change env "result" = env "_m1" at heq
        obtain rfl : r₁ = m := by
          have : ObjVal.num r₁ = ObjVal.num m := hr₁.symm.trans (heq.trans hm1_val)
          cases this; rfl
        exact List.mem_cons_of_mem _ hm_mem
    · rintro n ⟨h, t, x, hlt, hxn, hx⟩
      obtain rfl : n = x := Option.some.inj hxn
      rw [ha] at hlt
      cases hlt
      rcases List.mem_cons.1 hx with rfl | hx_tail
      · exact ⟨r₁, n, hr₁, rfl, hrn₁⟩
      · obtain ⟨m', x', hm', hx', hmx⟩ := hminTail n ⟨b, bs, n, hl1_eq, rfl, hx_tail⟩
        change env "_m1" = ObjVal.num m' at hm'
        obtain rfl : m = m' := by
          have : ObjVal.num m = ObjVal.num m' := hm1_val.symm.trans hm'
          cases this; rfl
        obtain rfl : n = x' := Option.some.inj hx'
        exact ⟨r₁, n, hr₁, rfl, Nat.le_trans hrn₂ hmx⟩
  · have hzero : ExprHasTypeWith maxEFlatTable
        (methodTypeEnv (Sum.inr cConsList) (mkHeader .top .top cNum "consTag" []))
        (.newObj cZero []) (Sum.inr cZero) _ _ _ :=
      ExprHasTypeWith.new _ cZero bZero [] [] [] [] [] rfl (ExprHasTypeListWith.nil _)
        rfl (by decide) (by decide) (by decide)
    have hsub := ExprHasTypeWith.sub _ _ (Sum.inr cZero) (Sum.inr cNum) _ _ _ hzero
      (InstanceOf.iface rfl (by decide))
    refine methodOK_of_sem (Sum.inr cConsList) (mkHeader .top .top cNum "consTag" [])
      (.newObj cZero []) _ _ hsub (by decide) ?_
    exact fun _ _ _ _ _ ↦ ⟨⟨trivial, trivial⟩, trivial⟩

private theorem bMaxHandler_ok : BodyOK maxEFlatTable (Sum.inr cMaxHandler) bMaxHandler := by
  intro m hm
  rw [bMaxHandler_methods] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> exact MethodOK.abstract _

private theorem bMinHandler_ok : BodyOK maxEFlatTable (Sum.inr cMinHandler) bMinHandler := by
  intro m hm
  rw [bMinHandler_methods] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> exact MethodOK.abstract _

/-- `MaxETrait1` (`Listing 5`) is well-typed and verified (`BodyOK`). -/
theorem maxETrait1_ok : BodyOK maxEFlatTable (Sum.inl tMax1) maxETrait1 := by
  intro m hm
  rcases List.mem_singleton.1 hm with rfl
  exact MethodOK.abstract _

/-- `MaxETrait2` (`Listing 6`) is well-typed and verified (`BodyOK`). -/
theorem maxETrait2_ok : BodyOK maxEFlatTable (Sum.inl tMax2) maxETrait2 := by
  intro m hm
  rw [maxETrait2_methods] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · have harg : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inl tMax2) mhMaxElement)
        (.var thisVar) (Sum.inr cMaxHandler) _ _ _ :=
      ExprHasTypeWith.sub _ _ (Sum.inl tMax2) (Sum.inr cMaxHandler) _ _ _
        (ExprHasTypeWith.var _ thisVar (Sum.inl tMax2) rfl)
        (InstanceOf.iface rfl (by decide))
    have htyp : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inl tMax2) mhMaxElement)
        (.methodCall (.var "list") "foldMax" [.var thisVar]) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var "list") (Sum.inr cList) "foldMax" [.var thisVar]
        ⟨mhFoldMax, none⟩ _ _ [_] [_] "_l0" ["_h0"] [] [] (by decide)
        (ExprHasTypeWith.var _ "list" (Sum.inr cList) rfl)
        (exprHasTypeListWith_single harg) rfl (by decide)
        (forall_pair (by repeat (first | refine ⟨?_, ?_⟩ | decide))
          (by repeat (first | refine ⟨?_, ?_⟩ | decide)))
        (by decide) (by decide)
    refine methodOK_of_sem (Sum.inl tMax2) mhMaxElement _ _ _ htyp (by decide) ?_
    rintro ty _ benv env ⟨_, hpos, _, ⟨_, hl0⟩, _, himp⟩
    change env "_l0" = env "list" at hl0
    rcases hpos with ⟨h, t, hlist⟩
    have hpos0 : ∃ h' t', env "_l0" = .list h' t' := ⟨h, t, hl0.trans hlist⟩
    obtain ⟨⟨h₁, t₁, a, hl1, ha, hamem⟩, hmax⟩ := himp hpos0
    change env "_l0" = ObjVal.list h₁ t₁ at hl1
    change env "result" = ObjVal.num a at ha
    rw [hl0, hlist] at hl1
    cases hl1
    refine ⟨⟨trivial, ⟨trivial, trivial⟩, hpos0⟩, ⟨h, t, a, hlist, ha, hamem⟩, fun n hn ↦ ?_⟩
    rcases hn with ⟨h₂, t₂, x, hl, hxn, hx⟩
    exact hmax n ⟨h₂, t₂, x, hl0.symm ▸ hl, hxn, hx⟩
  · exact MethodOK.abstract _
  · exact MethodOK.abstract _

/-- `MaxETrait3` (`Listing 7`) is well-typed and verified (`BodyOK`). -/
theorem maxETrait3_ok : BodyOK maxEFlatTable (Sum.inl tMax3) maxETrait3 := by
  intro m hm
  rcases List.mem_singleton.1 hm with rfl
  have htyp : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inl tMax3) mhAccessHead)
      (.methodCall (.var "list") "element" []) (Sum.inr cNum) _ _ _ :=
    ExprHasTypeWith.method _ (.var "list") (Sum.inr cList) "element" []
      ⟨mhElemIface, none⟩ _ _ [] [] "_l0" [] [] [] (by decide)
      (ExprHasTypeWith.var _ "list" (Sum.inr cList) rfl) (ExprHasTypeListWith.nil _)
      rfl (by decide) (fun v hv ↦ by
          rw [List.mem_singleton] at hv; subst hv
          repeat (first | refine ⟨?_, ?_⟩ | decide))
      (by decide) (by decide)
  refine methodOK_of_sem (Sum.inl tMax3) mhAccessHead _ _ _ htyp (by decide) ?_
  rintro ty _ benv env ⟨_, hpos, _, ⟨_, hl0⟩, _, himp⟩
  change env "_l0" = env "list" at hl0
  rcases hpos with ⟨h, t, hlist⟩
  have hpos0 : ∃ h' t', env "_l0" = .list h' t' := ⟨h, t, hl0.trans hlist⟩
  have hget := himp hpos0
  refine ⟨⟨trivial, trivial, hpos0⟩, ?_⟩
  change (env "list").evalGetter? "element" = some (env "result")
  rw [← hl0]
  exact hget

/-- `MaxETrait4` (`Listing 8`) is well-typed and verified (`BodyOK`). -/
theorem maxETrait4_ok : BodyOK maxEFlatTable (Sum.inl tMax4) maxETrait4 := by
  intro m hm
  rw [maxETrait4_methods] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · have htail : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inl tMax4) mhMaxTail)
        (.methodCall (.var "list") "tail" []) (Sum.inr cList) _ _ _ :=
      ExprHasTypeWith.method _ (.var "list") (Sum.inr cList) "tail" []
        ⟨mhTailIface, none⟩ _ _ [] [] "_l0" [] [] [] (by decide)
        (ExprHasTypeWith.var _ "list" (Sum.inr cList) rfl) (ExprHasTypeListWith.nil _)
        rfl (by decide) (fun v hv ↦ by
          rw [List.mem_singleton] at hv; subst hv
          repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    have htyp : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inl tMax4) mhMaxTail)
        (.methodCall (.var thisVar) "maxElement" [.methodCall (.var "list") "tail" []])
        (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var thisVar) (Sum.inl tMax4) "maxElement"
        [.methodCall (.var "list") "tail" []] ⟨mhMaxElement, none⟩
        _ _ [_] [_] "_t0" ["_l1"] [] ["_l0"] (by decide)
        (ExprHasTypeWith.var _ thisVar (Sum.inl tMax4) rfl)
        (ExprHasTypeListWith.cons htail (ExprHasTypeListWith.nil _) (by decide) (by decide))
        rfl (by decide) (fun v hv ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    refine methodOK_of_sem (Sum.inl tMax4) mhMaxTail _ _ _ htyp (by decide) ?_
    rintro ty _ benv env ⟨_, hgt1, _, _, ⟨⟨_, ⟨_, hl0⟩, _, himpT⟩, _⟩, himpM⟩
    change env "_l0" = env "list" at hl0
    rcases hgt1 with ⟨h, h', t', hlist⟩
    have hgt0 : ∃ h₁ h₂ t₂, env "_l0" = .list h₁ (h₂ :: t₂) := ⟨h, h', t', hl0.trans hlist⟩
    obtain ⟨h₁, h₂, t₂, hl0_eq, hl1_eq⟩ := himpT hgt0
    change env "_l0" = ObjVal.list h₁ (h₂ :: t₂) at hl0_eq
    change env "_l1" = ObjVal.list h₂ t₂ at hl1_eq
    rw [hl0, hlist] at hl0_eq
    cases hl0_eq
    have hpos1 : ∃ h₃ t₃, env "_l1" = .list h₃ t₃ := ⟨h', t', hl1_eq⟩
    obtain ⟨⟨h₃, t₃, a, hl1', ha, hamem⟩, hmax⟩ := himpM hpos1
    change env "_l1" = ObjVal.list h₃ t₃ at hl1'
    change env "result" = ObjVal.num a at ha
    rw [hl1_eq] at hl1'
    cases hl1'
    refine ⟨⟨trivial, ⟨⟨trivial, trivial, hgt0⟩, trivial⟩, hpos1⟩,
      ⟨h, h' :: t', a, hlist, ha, hamem⟩, fun n hn ↦ ?_⟩
    rcases hn with ⟨h₄, t₄, b, hlist', hbn, hbmem⟩
    rw [hlist] at hlist'
    cases hlist'
    exact hmax n ⟨h', t', b, hl1_eq, hbn, hbmem⟩
  · exact MethodOK.abstract _

/-- `MinE` (`Listing 10`) is well-typed and verified (`BodyOK`). -/
theorem minETrait_ok : BodyOK maxEFlatTable (Sum.inl tMin) minETrait := by
  intro m hm
  rw [minETrait_methods] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · have harg : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inl tMin) mhMinElement)
        (.var thisVar) (Sum.inr cMinHandler) _ _ _ :=
      ExprHasTypeWith.sub _ _ (Sum.inl tMin) (Sum.inr cMinHandler) _ _ _
        (ExprHasTypeWith.var _ thisVar (Sum.inl tMin) rfl)
        (InstanceOf.iface rfl (by decide))
    have htyp : ExprHasTypeWith maxEFlatTable (methodTypeEnv (Sum.inl tMin) mhMinElement)
        (.methodCall (.var "list") "foldMin" [.var thisVar]) (Sum.inr cNum) _ _ _ :=
      ExprHasTypeWith.method _ (.var "list") (Sum.inr cList) "foldMin" [.var thisVar]
        ⟨mhFoldMin, none⟩ _ _ [_] [_] "_l0" ["_h0"] [] [] (by decide)
        (ExprHasTypeWith.var _ "list" (Sum.inr cList) rfl)
        (ExprHasTypeListWith.cons harg (ExprHasTypeListWith.nil _) (by decide) (by decide))
        rfl (by decide) (fun v hv ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> repeat (first | refine ⟨?_, ?_⟩ | decide))
        (by decide) (by decide)
    refine methodOK_of_sem (Sum.inl tMin) mhMinElement _ _ _ htyp (by decide) ?_
    rintro ty _ benv env ⟨_, hpos, _, ⟨_, hl0⟩, _, himp⟩
    change env "_l0" = env "list" at hl0
    rcases hpos with ⟨h, t, hlist⟩
    have hpos0 : ∃ h' t', env "_l0" = .list h' t' := ⟨h, t, hl0.trans hlist⟩
    obtain ⟨⟨h₁, t₁, a, hl1, ha, hamem⟩, hmin⟩ := himp hpos0
    change env "_l0" = ObjVal.list h₁ t₁ at hl1
    change env "result" = ObjVal.num a at ha
    rw [hl0, hlist] at hl1
    cases hl1
    refine ⟨⟨trivial, ⟨trivial, trivial⟩, hpos0⟩, ⟨h, t, a, hlist, ha, hamem⟩, fun n hn ↦ ?_⟩
    rcases hn with ⟨h₂, t₂, x, hl, hxn, hx⟩
    exact hmin n ⟨h₂, t₂, x, hl0.symm ▸ hl, hxn, hx⟩
  · exact MethodOK.abstract _

/-- Helper establishing `FlattensExpr` for a literal body `b` whose interfaces are already
satisfied without importing missing methods. -/
theorem flattensExpr_body_no_missing {Ds : DeclTable FOLFormula} {name : DeclName}
    {b : TraitBody FOLFormula} (ifaceBodies : List (TraitBody FOLFormula))
    (hspec : List.Forall₂
      (fun C ib ↦ Ds.lookupBody? (Sum.inr C) = some ib ∧ ib.isInterface = true)
      b.interfaces ifaceBodies)
    (href : ∀ d ∈ b.methods, ∀ ib ∈ ifaceBodies, ∀ d_i,
      ib.lookupMethod? d.header.name = some d_i → RefinesMethod Ds d_i d)
    (hmiss : ((ifaceBodies.flatMap TraitBody.dom).dedup).filter (fun m ↦ m ∉ b.dom) = [])
    (hok : BodyOK Ds name b) :
    FlattensExpr Ds name (.body b) b := by
  have himp : ImportsInterfaces Ds b [] :=
    { ifaceBodies := ifaceBodies
      ifaceBodies_spec := hspec
      declared_refines_ifaces := href
      missingNames := []
      missingNames_eq := hmiss.symm
      imported_spec := List.Forall₂.nil }
  exact FlattensExpr.body b b [] himp (by simp) hok

/-- Local reflexivity helper for `RefinesMethod Ds m m`. -/
theorem refinesMethod_refl_local {Ds : DeclTable FOLFormula} (m : MethodDecl FOLFormula) :
    RefinesMethod Ds m m :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ ↦ ⟨FOLProof.refl _, FOLProof.refl _⟩⟩

private theorem refine_of_lookup_some {Ds : DeclTable FOLFormula}
    {m₁ m₂ d_i : MethodDecl FOLFormula}
    (heq : some m₁ = some d_i) (href : RefinesMethod Ds m₁ m₂) :
    RefinesMethod Ds d_i m₂ := by
  cases heq
  exact href

private def false_of_lookup_none {Formula : Type*} {d_i : MethodDecl Formula} {α : Sort*}
    (heq : (none : Option (MethodDecl Formula)) = some d_i) : α := by
  cases heq

private def checkWellFormedHeader (mh : MethodHeader FOLFormula) : Bool :=
  mh.paramNames.Nodup && !(thisVar ∈ mh.paramNames) && !(resultVar ∈ mh.paramNames)

private def checkWellFormedBody (b : TraitBody FOLFormula) : Bool :=
  b.interfaces.Nodup && b.dom.Nodup && b.methods.all (fun m ↦ checkWellFormedHeader m.header)

private theorem wellFormedBody_of_check {b : TraitBody FOLFormula}
    (h : checkWellFormedBody b = true) : WellFormedBody b := by
  simp only [checkWellFormedBody, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, h.1.2, fun m hm ↦ ?_⟩
  have hm' := h.2 m hm
  simp only [checkWellFormedHeader, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at hm'
  exact ⟨hm'.1.1, hm'.1.2, hm'.2⟩

private def checkWellFormedExpr : TraitExpr FOLFormula → Bool
  | .body b => checkWellFormedBody b
  | .traitRef _ => true
  | .comp e₁ e₂ => checkWellFormedExpr e₁ && checkWellFormedExpr e₂
  | .makeAbstract e _ => checkWellFormedExpr e

private theorem wellFormedBodies_of_check :
    ∀ E : TraitExpr FOLFormula, checkWellFormedExpr E = true → E.WellFormedBodies
  | .body _, h => wellFormedBody_of_check h
  | .traitRef _, _ => trivial
  | .comp e₁ e₂, h => by
      simp only [checkWellFormedExpr, Bool.and_eq_true] at h
      exact ⟨wellFormedBodies_of_check e₁ h.1, wellFormedBodies_of_check e₂ h.2⟩
  | .makeAbstract e _, h => wellFormedBodies_of_check e h

/-- Well-formedness of `maxEProgramDecls` (`Section 4.2.1`). -/
theorem maxEProgram_wellFormed : WellFormedDecls maxEProgramDecls := by
  refine ⟨by decide, ⟨fun t ↦ Acc.intro t (fun t₂ hdep ↦ ?_)⟩, fun d hd ↦ ?_⟩
  · rcases hdep with ⟨E, hmem, ht₂⟩
    rw [maxEProgramDecls_def] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      cases h <;> simp at ht₂
  · exact wellFormedBodies_of_check d.expr
      (List.all_eq_true.1
        (by decide : maxEProgramDecls.all (fun d ↦ checkWellFormedExpr d.expr) = true) d hd)

/-- Complete `MaxE` / `MinE` program `Prog ::= Ds e` (`Section 4.1`). -/
@[expose] def maxEProgram : Program FOLFormula :=
  { decls := maxEProgramDecls
    main := .methodCall (.newObj cMaxE []) "maxElement"
      [.newObj cSingleList [.newObj cZero []]] }

/-- Well-formedness of the complete `MaxE` / `MinE` program (`WellFormedProgram`). -/
theorem maxEProgram_program_wellFormed : WellFormedProgram maxEProgram :=
  maxEProgram_wellFormed

/-- `ComposeBody` witness for `MinEClass = MinE + MaxETrait3` (`Section 4.1`, line 834). -/
theorem minEClass_composeBody :
    ComposeBody maxEFlatTable minETrait maxETrait3 minEClassBody :=
  ⟨⟨rfl, rfl⟩, rfl,
    ComposeMethods.consOnly _ _ _ _ (by decide)
      (ComposeMethods.consShared _ _ _ _ _ _ rfl
        (ComposeMethod.concreteRight _ _ _ (refinesMethod_refl_local _))
        (ComposeMethods.nil _))⟩

/-- Big-step flattening derivation `maxEProgramDecls ⇓ maxEFlatTable` (`FlatTop`). -/
theorem maxEProgram_flattens : FlattensProg maxEProgramDecls maxEFlatTable := by
  refine List.Forall₂.cons ⟨rfl, flattensExpr_body_no_missing [] .nil
      (fun _ _ _ h ↦ by cases h) rfl bZeroTag_ok, fun _ _ hni ↦ by cases hni⟩ ?_
  refine List.Forall₂.cons ⟨rfl, flattensExpr_body_no_missing [] .nil
      (fun _ _ _ h ↦ by cases h) rfl bSuccTag_ok, fun _ _ hni ↦ by cases hni⟩ ?_
  refine List.Forall₂.cons ⟨rfl, flattensExpr_body_no_missing [] .nil
      (fun _ _ _ h ↦ by cases h) rfl bSingleTag_ok, fun _ _ hni ↦ by cases hni⟩ ?_
  refine List.Forall₂.cons ⟨rfl, flattensExpr_body_no_missing [] .nil
      (fun _ _ _ h ↦ by cases h) rfl bConsTag_ok, fun _ _ hni ↦ by cases hni⟩ ?_
  refine List.Forall₂.cons ⟨rfl, flattensExpr_body_no_missing [] .nil
      (fun _ _ _ h ↦ by cases h) rfl bNum_ok, fun _ _ hni ↦ by cases hni⟩ ?_
  refine List.Forall₂.cons
      ⟨rfl, ?_, fun _ h _ ↦ by cases h; exact allAbsAreGetters_of_all rfl⟩ ?_
  · refine flattensExpr_body_no_missing [bNum, bZeroTag]
      (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (fun d hd ib hib d_i hlook ↦ ?_)
      rfl bZero_ok
    rcases List.mem_cons.1 hib with rfl | hib
    · rw [bZero_methods] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact false_of_lookup_none hlook
    · rcases List.mem_singleton.1 hib with rfl
      rw [bZero_methods] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
  refine List.Forall₂.cons
      ⟨rfl, ?_, fun _ h _ ↦ by cases h; exact allAbsAreGetters_of_all rfl⟩ ?_
  · refine flattensExpr_body_no_missing [bNum, bSuccTag]
      (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (fun d hd ib hib d_i hlook ↦ ?_)
      rfl bSucc_ok
    rcases List.mem_cons.1 hib with rfl | hib
    · rw [bSucc_methods] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact false_of_lookup_none hlook
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact false_of_lookup_none hlook
    · rcases List.mem_singleton.1 hib with rfl
      rw [bSucc_methods] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
  refine List.Forall₂.cons ⟨rfl, flattensExpr_body_no_missing [] .nil
      (fun _ _ _ h ↦ by cases h) rfl bList_ok, fun _ _ hni ↦ by cases hni⟩ ?_
  refine List.Forall₂.cons
      ⟨rfl, ?_, fun _ h _ ↦ by cases h; exact allAbsAreGetters_of_all rfl⟩ ?_
  · refine flattensExpr_body_no_missing [bList, bSingleTag]
      (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (fun d hd ib hib d_i hlook ↦ ?_)
      rfl bSingleList_ok
    rcases List.mem_cons.1 hib with rfl | hib
    · rw [bSingleList_methods] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact refine_of_lookup_some hlook
          ⟨rfl, rfl, rfl, fun _ _ _ _ ↦
            ⟨FOLProof.semValid _ _ (fun _ _ _ _ _ ↦ trivial), FOLProof.refl _⟩⟩
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact false_of_lookup_none hlook
    · rcases List.mem_singleton.1 hib with rfl
      rw [bSingleList_methods] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
  refine List.Forall₂.cons
      ⟨rfl, ?_, fun _ h _ ↦ by cases h; exact allAbsAreGetters_of_all rfl⟩ ?_
  · refine flattensExpr_body_no_missing [bList, bConsTag]
      (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (fun d hd ib hib d_i hlook ↦ ?_)
      rfl bConsList_ok
    rcases List.mem_cons.1 hib with rfl | hib
    · rw [bConsList_methods] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact refine_of_lookup_some hlook
          ⟨rfl, rfl, rfl, fun _ _ _ _ ↦
            ⟨FOLProof.semValid _ _ (fun _ _ _ _ _ ↦ trivial), FOLProof.refl _⟩⟩
      · exact refine_of_lookup_some hlook
          ⟨rfl, rfl, rfl, fun _ _ _ _ ↦
            ⟨FOLProof.semValid _ _ (fun _ _ _ _ _ ↦ trivial), FOLProof.refl _⟩⟩
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
      · exact false_of_lookup_none hlook
    · rcases List.mem_singleton.1 hib with rfl
      rw [bConsList_methods] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact false_of_lookup_none hlook
      · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
  refine List.Forall₂.cons ⟨rfl, flattensExpr_body_no_missing [] .nil
      (fun _ _ _ h ↦ by cases h) rfl bMaxHandler_ok, fun _ _ hni ↦ by cases hni⟩ ?_
  refine List.Forall₂.cons ⟨rfl, flattensExpr_body_no_missing [] .nil
      (fun _ _ _ h ↦ by cases h) rfl bMinHandler_ok, fun _ _ hni ↦ by cases hni⟩ ?_
  refine List.Forall₂.cons ⟨rfl, flattensExpr_body_no_missing [] .nil
      (fun _ _ _ h ↦ by cases h) rfl maxETrait1_ok, fun _ h _ ↦ by cases h⟩ ?_
  refine List.Forall₂.cons ⟨rfl, ?_, fun _ h _ ↦ by cases h⟩ ?_
  · refine flattensExpr_body_no_missing [bMaxHandler] (.cons ⟨rfl, rfl⟩ .nil)
      (fun d hd ib hib d_i hlook ↦ ?_) rfl maxETrait2_ok
    rcases List.mem_singleton.1 hib with rfl
    rw [maxETrait2_methods] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact false_of_lookup_none hlook
    · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
    · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
  refine List.Forall₂.cons ⟨rfl, flattensExpr_body_no_missing [] .nil
      (fun _ _ _ h ↦ by cases h) rfl maxETrait3_ok, fun _ h _ ↦ by cases h⟩ ?_
  refine List.Forall₂.cons ⟨rfl, flattensExpr_body_no_missing [] .nil
      (fun _ _ _ h ↦ by cases h) rfl maxETrait4_ok, fun _ h _ ↦ by cases h⟩ ?_
  refine List.Forall₂.cons
      ⟨rfl, ?_, fun _ h _ ↦ by cases h; exact allAbsAreGetters_of_all rfl⟩ ?_
  · have h12 : ComposeBody maxEFlatTable maxETrait1 maxETrait2 maxETrait2 :=
      ⟨⟨rfl, rfl⟩, rfl, ComposeMethods.consShared _ _ _ [] _ _ rfl
        (ComposeMethod.concreteRight _ _ _ (refinesMethod_refl_local _)) (ComposeMethods.nil _)⟩
    have h123 : ComposeBody maxEFlatTable maxETrait2 maxETrait3
        { isInterface := false
          interfaces := [cMaxHandler]
          methods :=
            [ ⟨mhMaxElement, some (.methodCall (.var "list") "foldMax" [.var thisVar])⟩,
              ⟨mhAccessHead, some (.methodCall (.var "list") "element" [])⟩,
              ⟨mhMaxTail, none⟩ ] } :=
      ⟨⟨rfl, rfl⟩, rfl,
        ComposeMethods.consOnly _ _ _ _ (by decide)
          (ComposeMethods.consShared _ _ _ _ _ _ rfl
            (ComposeMethod.concreteRight _ _ _ (refinesMethod_refl_local _))
            (ComposeMethods.consOnly _ _ _ _ (by decide) (ComposeMethods.nil _)))⟩
    have h1234 : ComposeBody maxEFlatTable
        { isInterface := false
          interfaces := [cMaxHandler]
          methods :=
            [ ⟨mhMaxElement, some (.methodCall (.var "list") "foldMax" [.var thisVar])⟩,
              ⟨mhAccessHead, some (.methodCall (.var "list") "element" [])⟩,
              ⟨mhMaxTail, none⟩ ] } maxETrait4 maxEClassBody :=
      ⟨⟨rfl, rfl⟩, rfl,
        ComposeMethods.consShared _ _ _ _ _ _ rfl
          (ComposeMethod.concreteLeft _ _ _ (refinesMethod_refl_local _))
          (ComposeMethods.consOnly _ _ _ _ (by decide)
            (ComposeMethods.consShared _ _ _ _ _ _ rfl
              (ComposeMethod.concreteRight _ _ _ (refinesMethod_refl_local _))
              (ComposeMethods.nil _)))⟩
    exact FlattensExpr.comp _ _ _ _ _
      (FlattensExpr.comp _ _ _ _ _
        (FlattensExpr.comp _ _ _ _ _
          (FlattensExpr.traitRef tMax1 maxETrait1 rfl)
          (FlattensExpr.traitRef tMax2 maxETrait2 rfl) h12)
        (FlattensExpr.traitRef tMax3 maxETrait3 rfl) h123)
      (FlattensExpr.traitRef tMax4 maxETrait4 rfl) h1234
  refine List.Forall₂.cons ⟨rfl, ?_, fun _ h _ ↦ by cases h⟩ ?_
  · refine flattensExpr_body_no_missing [bMinHandler] (.cons ⟨rfl, rfl⟩ .nil)
      (fun d hd ib hib d_i hlook ↦ ?_) rfl minETrait_ok
    rcases List.mem_singleton.1 hib with rfl
    rw [minETrait_methods] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
    · exact refine_of_lookup_some hlook (refinesMethod_refl_local _)
  refine List.Forall₂.cons
      ⟨rfl, ?_, fun _ h _ ↦ by cases h; exact allAbsAreGetters_of_all rfl⟩ .nil
  · exact FlattensExpr.comp _ _ _ _ _
      (FlattensExpr.traitRef tMin minETrait rfl)
      (FlattensExpr.traitRef tMax3 maxETrait3 rfl) minEClass_composeBody

/-- **End-to-end soundness of `MaxE` and `MinE` (`theorem:soundness`)**: flattening
`maxEProgramDecls` produces `maxEFlatTable` satisfying `ProgramOK maxEFlatTable`. -/
theorem maxEProgram_sound : ProgramOK maxEFlatTable :=
  general_soundness maxEProgram_wellFormed maxEProgram_flattens

/-- `MaxE` (`Listing 9`) is well-typed and verified (`BodyOK`). -/
theorem maxEClass_bodyOK : BodyOK maxEFlatTable (Sum.inr cMaxE) maxEClassBody :=
  maxEProgram_sound ⟨Sum.inr cMaxE, maxEClassBody⟩
    (by repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-- `MinEClass = MinE + MaxETrait3` (`Listing 10`, line 834) is well-typed and verified (`BodyOK`),
reusing `MaxETrait3.accessHead` without re-verifying its body. -/
theorem minEClass_bodyOK : BodyOK maxEFlatTable (Sum.inr cMinE) minEClassBody :=
  maxEProgram_sound ⟨Sum.inr cMinE, minEClassBody⟩
    (by repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

end MethodAndProgramVerification

end Papers.arxiv_2211_15261
