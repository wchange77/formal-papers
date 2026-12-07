module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars-Henrik Eriksson, "Why does it fail?
   Explanation of verification failures", arXiv:2603.21788, https://arxiv.org/abs/2603.21788.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21788.ExplanationTree

/-! # Railway Domain Model, Syntactic Interest, and Interlocking Verification

Formalizes the railway domain theory, intact and faulty interlocking models, 5-tier syntactic
interest assignment, verification condition proof, and faulty counterexample from Section 4
(`A worked example`, `main.tex:256-380`) of Lars-Henrik Eriksson, *"Why does it fail? Explanation
of verification failures"* (`arXiv:2603.21788`).

## Main definitions

- `RailObj`, `RailSort`, `RailPred`, `RailVar`, `railSig`: many-sorted railway domain signature
  with points as a subsort of track units (`main.tex:269`).
- `railIntactDefs`, `railFaultyDefs`: domain, bridge, and interlocking predicate definition
  systems (`main.tex:328-370`).
- `railVC`: verification condition `∀ s. (proceed(s) → ∃ r. (entry(s, r) ∧ safe(r)))`
  (`main.tex:343`).
- `railAtomIntr`: computable 5-tier interest assignment (`main.tex:373-380`).
- `railFaultyInterp`: concrete counterexample interpretation with `green21 = true`,
  `right21 = true`, `tc1 = false` (`main.tex:370`).

## Main results

- `railAtomIntr_eq_syntacticInterest`: verifies the 5-tier syntactic interest hierarchy
  (`tc1` = 4 > `occupied` = 3 > `conflict` = 2 > `partof` = 1 > equality = 0).
- `railway_intact_vc_holds`: proves `railVC` for every interpretation satisfying `railIntactDefs`
  and the point mutual-exclusion axioms (`main.tex:370`).
- `railway_faulty_vc_fails`: exhibits the faulty counterexample violating `railVC`
  (`main.tex:370`).
-/

public section

namespace Papers.arxiv_2603_21788

/-- Universe objects for the railway domain (`main.tex:267-269`): track units (with points as a
subsort), signals, and train routes. -/
inductive RailObj : Type
  | north | pt21 | track1 | track2 | pt22 | south
  | si21 | si22
  | rt2131 | rt2133 | rt2231 | rt2233 | rt32 | rt34
  deriving DecidableEq

/-- Sorts of the railway domain (`main.tex:269`): track units, points (`⊆` units), signals, and
train routes. -/
inductive RailSort : Type
  | unit | point | signal | route
  deriving DecidableEq

/-- Predicate symbols of the railway domain, interlocking, and bridge (`main.tex:275-368`). -/
inductive RailPred : Type
  | connectsto | leftbranch | rightbranch | partof | before | ahead | inrear
  | conflict | first | entry
  | left | occupied | proceed | right | routelocked
  | inconflict | pointsok | safe | unoccupied
  | green21 | red21 | green22 | red22
  | lock21 | lock22 | lock32 | lock34
  | tcn | tc21 | tc1 | tc2 | tc22 | tcs
  | left21 | right21 | left22 | right22
  deriving DecidableEq

/-- Variables used in railway domain definitions (`main.tex:269, 329-340`). -/
inductive RailVar : Type
  | u | u1 | p | s | r | r1
  deriving DecidableEq

/-- Arity of each railway predicate symbol. -/
abbrev railArity : RailPred → ℕ
  | .connectsto | .leftbranch | .rightbranch | .partof | .before | .ahead | .inrear
  | .conflict | .first | .entry => 2
  | .left | .occupied | .proceed | .right | .routelocked
  | .inconflict | .pointsok | .safe | .unoccupied => 1
  | .green21 | .red21 | .green22 | .red22
  | .lock21 | .lock22 | .lock32 | .lock34
  | .tcn | .tc21 | .tc1 | .tc2 | .tc22 | .tcs
  | .left21 | .right21 | .left22 | .right22 => 0

/-- Many-sorted signature for the Section 4 railway interlocking system. -/
abbrev railSig : Signature.{0, 0, 0} where
  U := RailObj
  SortId := RailSort
  Pred := RailPred
  arity := railArity
  sortDom := fun
    | .unit => [.north, .pt21, .track1, .track2, .pt22, .south]
    | .point => [.pt21, .pt22]
    | .signal => [.si21, .si22]
    | .route => [.rt2131, .rt2133, .rt2231, .rt2233, .rt32, .rt34]
  sortDom_nonempty := fun σ ↦ by cases σ <;> simp

/-- Default variable assignment for closed railway formulas. -/
@[expose]
def railEnv : RailVar → RailObj := fun _ ↦ .north

/-- 0-ary predicate formula in `railSig`. -/
@[expose]
def rProp (p : RailPred) (hp : railArity p = 0 := by rfl) : Formula railSig RailVar :=
  .pred p (fun i ↦ Fin.elim0 (hp ▸ i))

/-- Unary predicate formula in `railSig`. -/
@[expose]
def rPred1 (p : RailPred) (t : Term RailObj RailVar) : Formula railSig RailVar :=
  .pred p (fun _ ↦ t)

/-- Binary predicate formula in `railSig`. -/
@[expose]
def rPred2 (p : RailPred) (t₁ t₂ : Term RailObj RailVar) : Formula railSig RailVar :=
  .pred p (fun i ↦ if i.1 = 0 then t₁ else t₂)

/-- Ground 0-ary predicate atom in `railSig`. -/
@[expose]
def rAtom0 (p : RailPred) (hp : railArity p = 0 := by rfl) : PredAtom railSig :=
  ⟨p, fun i ↦ Fin.elim0 (hp ▸ i)⟩

/-- Ground unary predicate atom in `railSig`. -/
@[expose]
def rAtom1 (p : RailPred) (c : RailObj) : PredAtom railSig :=
  ⟨p, fun _ ↦ c⟩

/-- Ground binary predicate atom in `railSig`. -/
@[expose]
def rAtom2 (p : RailPred) (c₁ c₂ : RailObj) : PredAtom railSig :=
  ⟨p, fun i ↦ if i.1 = 0 then c₁ else c₂⟩

/-- Positive ground predicate literal in `railSig`. -/
@[expose]
def rPos (a : PredAtom railSig) : GroundLit railSig := GroundLit.pos (.pred a)

/-- Negative ground predicate literal in `railSig`. -/
@[expose]
def rNeg (a : PredAtom railSig) : GroundLit railSig := GroundLit.neg (.pred a)

/-- Equality `var v = const c` in `railSig`. -/
@[expose]
def railEqConst (v : RailVar) (c : RailObj) : Formula railSig RailVar :=
  .eq (.var v) (.const c)

/-- Symmetric track adjacency clause `(u = a ∧ u1 = b) ∨ (u = b ∧ u1 = a)`. -/
@[expose]
def railSymEdge (a b : RailObj) : Formula railSig RailVar :=
  .or (.and (railEqConst .u a) (railEqConst .u1 b))
    (.and (railEqConst .u b) (railEqConst .u1 a))

/-- Layout body for `connectsto(u, u1)` (`main.tex:276, 285`). -/
@[expose]
def connectstoBody : Formula railSig RailVar :=
  .or (railSymEdge .north .pt21)
    (.or (railSymEdge .pt21 .track1)
      (.or (railSymEdge .pt21 .track2)
        (.or (railSymEdge .track1 .pt22)
          (.or (railSymEdge .track2 .pt22) (railSymEdge .pt22 .south)))))

/-- Layout body for `leftbranch(p, u)` (`main.tex:277`). -/
@[expose]
def leftbranchBody : Formula railSig RailVar :=
  .or (.and (railEqConst .p .pt21) (railEqConst .u .track2))
    (.and (railEqConst .p .pt22) (railEqConst .u .track1))

/-- Layout body for `rightbranch(p, u)` (`main.tex:278`). -/
@[expose]
def rightbranchBody : Formula railSig RailVar :=
  .or (.and (railEqConst .p .pt21) (railEqConst .u .track1))
    (.and (railEqConst .p .pt22) (railEqConst .u .track2))

/-- Layout body for `partof(u, r)` (`main.tex:279, 289-293`). -/
@[expose]
def partofBody : Formula railSig RailVar :=
  .or (.and (railEqConst .r .rt2131) (.or (railEqConst .u .pt21) (railEqConst .u .track1)))
    (.or (.and (railEqConst .r .rt2133) (.or (railEqConst .u .pt21) (railEqConst .u .track2)))
      (.or (.and (railEqConst .r .rt2231) (.or (railEqConst .u .pt22) (railEqConst .u .track1)))
        (.or (.and (railEqConst .r .rt2233) (.or (railEqConst .u .pt22) (railEqConst .u .track2)))
          (.or (.and (railEqConst .r .rt32) (.or (railEqConst .u .pt21) (railEqConst .u .north)))
            (.and (railEqConst .r .rt34)
              (.or (railEqConst .u .pt21) (railEqConst .u .north)))))))

/-- Layout body for `before(u, r)` (`main.tex:280`). -/
@[expose]
def beforeBody : Formula railSig RailVar :=
  .or (.and (railEqConst .u .north) (.or (railEqConst .r .rt2131) (railEqConst .r .rt2133)))
    (.or (.and (railEqConst .u .south) (.or (railEqConst .r .rt2231) (railEqConst .r .rt2233)))
      (.or (.and (railEqConst .u .track1) (railEqConst .r .rt32))
        (.and (railEqConst .u .track2) (railEqConst .r .rt34))))

/-- Layout body for `ahead(s, u)` (`main.tex:281`). -/
@[expose]
def aheadBody : Formula railSig RailVar :=
  .or (.and (railEqConst .s .si21) (railEqConst .u .north))
    (.and (railEqConst .s .si22) (railEqConst .u .south))

/-- Layout body for `inrear(s, u)` (`main.tex:282`). -/
@[expose]
def inrearBody : Formula railSig RailVar :=
  .or (.and (railEqConst .s .si21) (railEqConst .u .pt21))
    (.and (railEqConst .s .si22) (railEqConst .u .pt22))

/-- Domain definition body for `conflict(r, r1)` (`main.tex:330`). -/
@[expose]
def conflictBody : Formula railSig RailVar :=
  .and (.not (.eq (.var .r) (.var .r1)))
    (.ex .u .unit (.and (rPred2 .partof (.var .u) (.var .r))
      (rPred2 .partof (.var .u) (.var .r1))))

/-- Domain definition body for `first(u, r)` (`main.tex:333`). -/
@[expose]
def firstBody : Formula railSig RailVar :=
  .and (rPred2 .partof (.var .u) (.var .r))
    (.all .u1 .unit (.imp (rPred2 .before (.var .u1) (.var .r))
      (rPred2 .connectsto (.var .u) (.var .u1))))

/-- Domain definition body for `entry(s, r)` (`main.tex:331-332`). -/
@[expose]
def entryBody : Formula railSig RailVar :=
  .and (.ex .u .unit (.and (rPred2 .ahead (.var .s) (.var .u))
      (rPred2 .before (.var .u) (.var .r))))
    (.ex .u .unit (.and (rPred2 .inrear (.var .s) (.var .u))
      (rPred2 .first (.var .u) (.var .r))))

/-- Domain definition body for `inconflict(r)` (`main.tex:334`). -/
@[expose]
def inconflictBody : Formula railSig RailVar :=
  .ex .r1 .route (.and (.not (.eq (.var .r1) (.var .r)))
    (.and (rPred1 .routelocked (.var .r1)) (rPred2 .conflict (.var .r) (.var .r1))))

/-- Domain definition body for `pointsok(r)` (`main.tex:335-337`). -/
@[expose]
def pointsokBody : Formula railSig RailVar :=
  .all .p .point (.imp (rPred2 .partof (.var .p) (.var .r))
    (.and
      (.imp (.ex .u .unit (.and (rPred2 .leftbranch (.var .p) (.var .u))
          (.or (rPred2 .partof (.var .u) (.var .r)) (rPred2 .before (.var .u) (.var .r)))))
        (rPred1 .left (.var .p)))
      (.imp (.ex .u .unit (.and (rPred2 .rightbranch (.var .p) (.var .u))
          (.or (rPred2 .partof (.var .u) (.var .r)) (rPred2 .before (.var .u) (.var .r)))))
        (rPred1 .right (.var .p)))))

/-- Domain definition body for `safe(r)` (`main.tex:338`). -/
@[expose]
def safeBody : Formula railSig RailVar :=
  .and (rPred1 .routelocked (.var .r))
    (.and (rPred1 .pointsok (.var .r))
      (.and (rPred1 .unoccupied (.var .r)) (.not (rPred1 .inconflict (.var .r)))))

/-- Domain definition body for `unoccupied(r)` (`main.tex:339`). -/
@[expose]
def unoccupiedBody : Formula railSig RailVar :=
  .all .u .unit (.imp (rPred2 .partof (.var .u) (.var .r))
    (.not (rPred1 .occupied (.var .u))))

/-- Intact interlocking definition body for `green21` (`main.tex:349-351`). -/
@[expose]
def green21IntactBody : Formula railSig RailVar :=
  .and (rProp .lock21)
    (.and (.not (rProp .lock32))
      (.and (.not (rProp .lock34))
        (.and (rProp .tc21)
          (.or
            (.and (rProp .left21) (.and (rProp .tc2) (.or (.not (rProp .lock22)) (rProp .left22))))
            (.and (rProp .right21)
              (.and (rProp .tc1) (.or (.not (rProp .lock22)) (rProp .right22))))))))

/-- Faulty interlocking definition body for `green21` with `tc1` omitted (`main.tex:370`). -/
@[expose]
def green21FaultyBody : Formula railSig RailVar :=
  .and (rProp .lock21)
    (.and (.not (rProp .lock32))
      (.and (.not (rProp .lock34))
        (.and (rProp .tc21)
          (.or
            (.and (rProp .left21) (.and (rProp .tc2) (.or (.not (rProp .lock22)) (rProp .left22))))
            (.and (rProp .right21) (.or (.not (rProp .lock22)) (rProp .right22)))))))

/-- Interlocking definition body for `red21` (`main.tex:352`). -/
@[expose]
def red21Body : Formula railSig RailVar := .not (rProp .green21)

/-- Symmetric interlocking definition body for `green22`. -/
@[expose]
def green22Body : Formula railSig RailVar :=
  .and (rProp .lock22)
    (.and (.not (rProp .lock32))
      (.and (.not (rProp .lock34))
        (.and (rProp .tc22)
          (.or
            (.and (rProp .left22) (.and (rProp .tc1) (.or (.not (rProp .lock21)) (rProp .left21))))
            (.and (rProp .right22)
              (.and (rProp .tc2) (.or (.not (rProp .lock21)) (rProp .right21))))))))

/-- Interlocking definition body for `red22`. -/
@[expose]
def red22Body : Formula railSig RailVar := .not (rProp .green22)

/-- Bridge body for `left(p)` (`main.tex:363`). -/
@[expose]
def leftBody : Formula railSig RailVar :=
  .or (.and (railEqConst .p .pt21) (rProp .left21))
    (.and (railEqConst .p .pt22) (rProp .left22))

/-- Bridge body for `right(p)` (`main.tex:366`). -/
@[expose]
def rightBody : Formula railSig RailVar :=
  .or (.and (railEqConst .p .pt21) (rProp .right21))
    (.and (railEqConst .p .pt22) (rProp .right22))

/-- Bridge body for `occupied(u)` (`main.tex:364`). -/
@[expose]
def occupiedBody : Formula railSig RailVar :=
  .or (.and (railEqConst .u .north) (.not (rProp .tcn)))
    (.or (.and (railEqConst .u .pt21) (.not (rProp .tc21)))
      (.or (.and (railEqConst .u .track1) (.not (rProp .tc1)))
        (.or (.and (railEqConst .u .track2) (.not (rProp .tc2)))
          (.or (.and (railEqConst .u .pt22) (.not (rProp .tc22)))
            (.and (railEqConst .u .south) (.not (rProp .tcs)))))))

/-- Bridge body for `proceed(s)` (`main.tex:365, 387-388`). -/
@[expose]
def proceedBody : Formula railSig RailVar :=
  .or (.and (railEqConst .s .si21) (.and (rProp .green21) (.not (rProp .red21))))
    (.and (railEqConst .s .si22) (.and (rProp .green22) (.not (rProp .red22))))

/-- Bridge body for `routelocked(r)` (`main.tex:367`). -/
@[expose]
def routelockedBody : Formula railSig RailVar :=
  .or (.and (rProp .lock21)
      (.or (.and (railEqConst .r .rt2131) (rProp .right21))
        (.and (railEqConst .r .rt2133) (rProp .left21))))
    (.or (.and (rProp .lock22)
        (.or (.and (railEqConst .r .rt2231) (rProp .left22))
          (.and (railEqConst .r .rt2233) (rProp .right22))))
      (.or (.and (railEqConst .r .rt32) (rProp .lock32))
        (.and (railEqConst .r .rt34) (rProp .lock34))))

/-- The railway verification condition `∀ s. (proceed(s) → ∃ r. (entry(s, r) ∧ safe(r)))`
(`main.tex:343`). -/
@[expose]
def railVC : Formula railSig RailVar :=
  .all .s .signal (.imp (rPred1 .proceed (.var .s))
    (.ex .r .route (.and (rPred2 .entry (.var .s) (.var .r)) (rPred1 .safe (.var .r)))))

/-- Physical mutual-exclusion axiom `¬(left21 ∧ right21)` for points 21 (`main.tex:358`). -/
@[expose]
def railAxPt21 : Formula railSig RailVar :=
  .not (.and (rProp .left21) (rProp .right21))

/-- Physical mutual-exclusion axiom `¬(left22 ∧ right22)` for points 22. -/
@[expose]
def railAxPt22 : Formula railSig RailVar :=
  .not (.and (rProp .left22) (rProp .right22))

/-- Constructor for a 0-ary `PredicateDef` in `railSig`. -/
@[expose]
def railMkDef0 (p : RailPred) (hp : railArity p = 0) (body : Formula railSig RailVar)
    (hcl : body.freeVars = ∅ := by decide) : PredicateDef railSig RailVar where
  pred := p
  params := fun i ↦ Fin.elim0 (hp ▸ i)
  paramSorts := fun i ↦ Fin.elim0 (hp ▸ i)
  params_injective := fun i ↦ Fin.elim0 (hp ▸ i)
  body := body
  body_freeVars_sub := by rw [hcl]; exact Finset.empty_subset _

/-- Constructor for a unary `PredicateDef` in `railSig`. -/
@[expose]
def railMkDef1 (p : RailPred) (hp : railArity p = 1) (x : RailVar) (σ : RailSort)
    (body : Formula railSig RailVar) (hsub : body.freeVars ⊆ {x} := by decide) :
    PredicateDef railSig RailVar where
  pred := p
  params := fun _ ↦ x
  paramSorts := fun _ ↦ σ
  params_injective := fun i j _ ↦ by
    have hi : i.1 < 1 := hp ▸ i.2
    have hj : j.1 < 1 := hp ▸ j.2
    ext; omega
  body := body
  body_freeVars_sub := by
    refine hsub.trans ?_
    intro y hy
    rw [Finset.mem_singleton] at hy; subst hy
    exact Finset.mem_image.mpr ⟨⟨0, by change 0 < railArity p; omega⟩, Finset.mem_univ _, rfl⟩

/-- Constructor for a binary `PredicateDef` in `railSig`. -/
@[expose]
def railMkDef2 (p : RailPred) (hp : railArity p = 2) (x₁ x₂ : RailVar)
    (σ₁ σ₂ : RailSort) (hne : x₁ ≠ x₂ := by decide) (body : Formula railSig RailVar)
    (hsub : body.freeVars ⊆ {x₁, x₂} := by decide) :
    PredicateDef railSig RailVar where
  pred := p
  params := fun i ↦ if i.1 = 0 then x₁ else x₂
  paramSorts := fun i ↦ if i.1 = 0 then σ₁ else σ₂
  params_injective := fun i j hij ↦ by
    have hi : i.1 < 2 := hp ▸ i.2
    have hj : j.1 < 2 := hp ▸ j.2
    by_cases h0 : i.1 = 0 <;> by_cases h1 : j.1 = 0
    · ext; omega
    · simp only [h0, h1, ↓reduceIte] at hij; exact absurd hij hne
    · simp only [h0, h1, ↓reduceIte] at hij; exact absurd hij.symm hne
    · ext; omega
  body := body
  body_freeVars_sub := by
    refine hsub.trans ?_
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_image.mpr ⟨⟨0, by change 0 < railArity p; omega⟩, Finset.mem_univ _, by simp⟩
    · exact Finset.mem_image.mpr ⟨⟨1, by change 1 < railArity p; omega⟩, Finset.mem_univ _, by simp⟩

/-- Lookup function for the railway definition system, parameterized by `green21`'s body. -/
@[expose]
def railLookup (g21Body : Formula railSig RailVar) (hg21 : g21Body.freeVars = ∅) :
    RailPred → Option (PredicateDef railSig RailVar)
  | .connectsto => some (railMkDef2 .connectsto rfl .u .u1 .unit .unit (by decide) connectstoBody)
  | .leftbranch => some (railMkDef2 .leftbranch rfl .p .u .point .unit (by decide) leftbranchBody)
  | .rightbranch =>
    some (railMkDef2 .rightbranch rfl .p .u .point .unit (by decide) rightbranchBody)
  | .partof => some (railMkDef2 .partof rfl .u .r .unit .route (by decide) partofBody)
  | .before => some (railMkDef2 .before rfl .u .r .unit .route (by decide) beforeBody)
  | .ahead => some (railMkDef2 .ahead rfl .s .u .signal .unit (by decide) aheadBody)
  | .inrear => some (railMkDef2 .inrear rfl .s .u .signal .unit (by decide) inrearBody)
  | .conflict => some (railMkDef2 .conflict rfl .r .r1 .route .route (by decide) conflictBody)
  | .first => some (railMkDef2 .first rfl .u .r .unit .route (by decide) firstBody)
  | .entry => some (railMkDef2 .entry rfl .s .r .signal .route (by decide) entryBody)
  | .left => some (railMkDef1 .left rfl .p .point leftBody)
  | .right => some (railMkDef1 .right rfl .p .point rightBody)
  | .occupied => some (railMkDef1 .occupied rfl .u .unit occupiedBody)
  | .proceed => some (railMkDef1 .proceed rfl .s .signal proceedBody)
  | .routelocked => some (railMkDef1 .routelocked rfl .r .route routelockedBody)
  | .inconflict => some (railMkDef1 .inconflict rfl .r .route inconflictBody)
  | .pointsok => some (railMkDef1 .pointsok rfl .r .route pointsokBody)
  | .safe => some (railMkDef1 .safe rfl .r .route safeBody)
  | .unoccupied => some (railMkDef1 .unoccupied rfl .r .route unoccupiedBody)
  | .green21 => some (railMkDef0 .green21 rfl g21Body hg21)
  | .red21 => some (railMkDef0 .red21 rfl red21Body)
  | .green22 => some (railMkDef0 .green22 rfl green22Body)
  | .red22 => some (railMkDef0 .red22 rfl red22Body)
  | _ => none

/-- Intact railway definition system (`main.tex:328-368`). -/
@[expose]
def railIntactDefs : DefSystem railSig RailVar where
  lookup := railLookup green21IntactBody (by decide)
  lookup_pred := fun p d hd ↦ by
    cases p <;> (dsimp only [railLookup] at hd; cases hd)
    all_goals rfl

/-- Faulty railway definition system with `tc1` dropped from `green21` (`main.tex:370`). -/
@[expose]
def railFaultyDefs : DefSystem railSig RailVar where
  lookup := railLookup green21FaultyBody (by decide)
  lookup_pred := fun p d hd ↦ by
    cases p <;> (dsimp only [railLookup] at hd; cases hd)
    all_goals rfl

/-- Computable 5-tier interest function for railway atoms (`main.tex:373-380`). -/
@[expose]
def railAtomIntr : GroundAtom railSig → ℕ
  | .eq _ _ => 0
  | .pred a =>
    match a.pred with
    | .connectsto | .leftbranch | .rightbranch | .partof | .before | .ahead | .inrear => 1
    | .conflict | .first | .entry => 2
    | .left | .occupied | .proceed | .right | .routelocked
    | .inconflict | .pointsok | .safe | .unoccupied
    | .green21 | .red21 | .green22 | .red22 => 3
    | .lock21 | .lock22 | .lock32 | .lock34
    | .tcn | .tc21 | .tc1 | .tc2 | .tc22 | .tcs
    | .left21 | .right21 | .left22 | .right22 => 4

private theorem dep1 (p q : RailPred) (d : PredicateDef railSig RailVar)
    (hl : railFaultyDefs.lookup p = some d) (hq : q ∈ d.body.mentionedPreds) :
    PredDepends railFaultyDefs p q :=
  PredDepends.single d hl hq

private theorem no_dep_of_tier1 {p q : RailPred}
    (hp : p = .connectsto ∨ p = .leftbranch ∨ p = .rightbranch ∨ p = .partof ∨
      p = .before ∨ p = .ahead ∨ p = .inrear)
    (h : PredDepends railFaultyDefs p q) : False := by
  rcases h.head'_cases with ⟨r, d, hd, hr, _⟩
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [railFaultyDefs, railLookup] at hd; cases hd;
      simp [railMkDef2, connectstoBody, leftbranchBody, rightbranchBody, partofBody,
        beforeBody, aheadBody, inrearBody, railSymEdge, railEqConst] at hr)

private theorem no_free_dep_of_tier2 {p q : RailPred}
    (hp : p = .conflict ∨ p = .first ∨ p = .entry)
    (h : PredDepends railFaultyDefs p q) : ¬ IsFreePred railFaultyDefs q := by
  intro hfree
  rcases h.head'_cases with ⟨r, d, hd, hr, hrest⟩
  have htier1_or_first : r = .connectsto ∨ r = .leftbranch ∨ r = .rightbranch ∨ r = .partof ∨
      r = .before ∨ r = .ahead ∨ r = .inrear ∨ r = .first := by
    rcases hp with rfl | rfl | rfl <;>
      (dsimp only [railFaultyDefs, railLookup] at hd; cases hd;
        simp [railMkDef2, conflictBody, firstBody, entryBody, rPred2] at hr;
        tauto)
  rcases hrest with rfl | htail
  · rcases htier1_or_first with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact not_isFreePred_of_lookup_some (d := _) rfl hfree
  · rcases htier1_or_first with h1 | h1 | h1 | h1 | h1 | h1 | h1 | rfl
    · exact no_dep_of_tier1 (Or.inl h1) htail
    · exact no_dep_of_tier1 (Or.inr (Or.inl h1)) htail
    · exact no_dep_of_tier1 (Or.inr (Or.inr (Or.inl h1))) htail
    · exact no_dep_of_tier1 (Or.inr (Or.inr (Or.inr (Or.inl h1)))) htail
    · exact no_dep_of_tier1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))) htail
    · exact no_dep_of_tier1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))) htail
    · exact no_dep_of_tier1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1)))))) htail
    · rcases htail.head'_cases with ⟨r', d', hd', hr', hrest'⟩
      dsimp only [railFaultyDefs, railLookup] at hd'; cases hd'
      simp only [railMkDef2, firstBody, rPred2, Formula.mentionedPreds_and,
        Formula.mentionedPreds_all, Formula.mentionedPreds_imp, Formula.mentionedPreds_pred,
        Finset.mem_union, Finset.mem_singleton] at hr'
      rcases hrest' with rfl | htail'
      · rcases hr' with rfl | rfl | rfl <;>
          exact not_isFreePred_of_lookup_some (d := _) rfl hfree
      · rcases hr' with rfl | rfl | rfl
        · exact no_dep_of_tier1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) htail'
        · exact no_dep_of_tier1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) htail'
        · exact no_dep_of_tier1 (Or.inl rfl) htail'

/-- Verification of the 5-tier syntactic interest hierarchy (`main.tex:373-380`): `railAtomIntr`
agrees identically with `syntacticInterest railFaultyDefs` on every ground atom (confirming
`tc1` → 4, `occupied` → 3, `conflict` → 2, `partof` → 1, equality → 0). -/
theorem railAtomIntr_eq_syntacticInterest (a : GroundAtom railSig) :
    railAtomIntr a = syntacticInterest railFaultyDefs a := by
  cases a with
  | eq c₁ c₂ => simp [railAtomIntr, syntacticInterest_eq]
  | pred pa =>
    have h_g21_free : PredDepends railFaultyDefs .green21 .lock21 :=
      dep1 .green21 .lock21 _ rfl (by decide)
    have h_r21_free : PredDepends railFaultyDefs .red21 .lock21 :=
      (dep1 .red21 .green21 _ rfl (by decide)).trans h_g21_free
    have h_left_free : PredDepends railFaultyDefs .left .left21 :=
      dep1 .left .left21 _ rfl (by decide)
    have h_right_free : PredDepends railFaultyDefs .right .right21 :=
      dep1 .right .right21 _ rfl (by decide)
    have h_occ_free : PredDepends railFaultyDefs .occupied .tc1 :=
      dep1 .occupied .tc1 _ rfl (by decide)
    have h_proc_free : PredDepends railFaultyDefs .proceed .lock21 :=
      (dep1 .proceed .green21 _ rfl (by decide)).trans h_g21_free
    have h_rl_free : PredDepends railFaultyDefs .routelocked .lock21 :=
      dep1 .routelocked .lock21 _ rfl (by decide)
    have h_inc_free : PredDepends railFaultyDefs .inconflict .lock21 :=
      (dep1 .inconflict .routelocked _ rfl (by decide)).trans h_rl_free
    have h_pok_free : PredDepends railFaultyDefs .pointsok .left21 :=
      (dep1 .pointsok .left _ rfl (by decide)).trans h_left_free
    have h_safe_free : PredDepends railFaultyDefs .safe .lock21 :=
      (dep1 .safe .routelocked _ rfl (by decide)).trans h_rl_free
    have h_unocc_free : PredDepends railFaultyDefs .unoccupied .tc1 :=
      (dep1 .unoccupied .occupied _ rfl (by decide)).trans h_occ_free
    have h_g22_free : PredDepends railFaultyDefs .green22 .lock22 :=
      dep1 .green22 .lock22 _ rfl (by decide)
    have h_r22_free : PredDepends railFaultyDefs .red22 .lock22 :=
      (dep1 .red22 .green22 _ rfl (by decide)).trans h_g22_free
    cases hp : pa.pred
    · rw [railAtomIntr, hp, syntacticInterest_no_dep railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        (fun ⟨q, hq⟩ ↦ no_dep_of_tier1 (Or.inl rfl) (hp ▸ hq))]
    · rw [railAtomIntr, hp, syntacticInterest_no_dep railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        (fun ⟨q, hq⟩ ↦ no_dep_of_tier1 (Or.inr (Or.inl rfl)) (hp ▸ hq))]
    · rw [railAtomIntr, hp, syntacticInterest_no_dep railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        (fun ⟨q, hq⟩ ↦ no_dep_of_tier1 (Or.inr (Or.inr (Or.inl rfl))) (hp ▸ hq))]
    · rw [railAtomIntr, hp, syntacticInterest_no_dep railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        (fun ⟨q, hq⟩ ↦ no_dep_of_tier1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (hp ▸ hq))]
    · rw [railAtomIntr, hp, syntacticInterest_no_dep railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        (fun ⟨q, hq⟩ ↦ no_dep_of_tier1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (hp ▸ hq))]
    · rw [railAtomIntr, hp, syntacticInterest_no_dep railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        (fun ⟨q, hq⟩ ↦ no_dep_of_tier1
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (hp ▸ hq))]
    · rw [railAtomIntr, hp, syntacticInterest_no_dep railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        (fun ⟨q, hq⟩ ↦ no_dep_of_tier1
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (hp ▸ hq))]
    · rw [railAtomIntr, hp, syntacticInterest_dep_defined_only railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        (fun ⟨q, hq, hf⟩ ↦ no_free_dep_of_tier2 (Or.inl rfl) (hp ▸ hq) hf)
        ⟨.partof, hp.symm ▸ dep1 .conflict .partof _ rfl (by decide)⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_defined_only railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        (fun ⟨q, hq, hf⟩ ↦ no_free_dep_of_tier2 (Or.inr (Or.inl rfl)) (hp ▸ hq) hf)
        ⟨.partof, hp.symm ▸ dep1 .first .partof _ rfl (by decide)⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_defined_only railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        (fun ⟨q, hq, hf⟩ ↦ no_free_dep_of_tier2 (Or.inr (Or.inr rfl)) (hp ▸ hq) hf)
        ⟨.ahead, hp.symm ▸ dep1 .entry .ahead _ rfl (by decide)⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_free railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        ⟨.left21, hp.symm ▸ h_left_free, isFreePred_of_lookup_none rfl⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_free railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        ⟨.tc1, hp.symm ▸ h_occ_free, isFreePred_of_lookup_none rfl⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_free railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        ⟨.lock21, hp.symm ▸ h_proc_free, isFreePred_of_lookup_none rfl⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_free railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        ⟨.right21, hp.symm ▸ h_right_free, isFreePred_of_lookup_none rfl⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_free railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        ⟨.lock21, hp.symm ▸ h_rl_free, isFreePred_of_lookup_none rfl⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_free railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        ⟨.lock21, hp.symm ▸ h_inc_free, isFreePred_of_lookup_none rfl⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_free railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        ⟨.left21, hp.symm ▸ h_pok_free, isFreePred_of_lookup_none rfl⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_free railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        ⟨.lock21, hp.symm ▸ h_safe_free, isFreePred_of_lookup_none rfl⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_free railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        ⟨.tc1, hp.symm ▸ h_unocc_free, isFreePred_of_lookup_none rfl⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_free railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        ⟨.lock21, hp.symm ▸ h_g21_free, isFreePred_of_lookup_none rfl⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_free railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        ⟨.lock21, hp.symm ▸ h_r21_free, isFreePred_of_lookup_none rfl⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_free railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        ⟨.lock22, hp.symm ▸ h_g22_free, isFreePred_of_lookup_none rfl⟩]
    · rw [railAtomIntr, hp, syntacticInterest_dep_free railFaultyDefs pa
        (not_isFreePred_of_lookup_some (d := _) (by rw [hp]; rfl))
        ⟨.lock22, hp.symm ▸ h_r22_free, isFreePred_of_lookup_none rfl⟩]
    all_goals
      rw [railAtomIntr, hp, syntacticInterest_free railFaultyDefs pa
        (isFreePred_of_lookup_none (by rw [hp]; rfl))]

/-- An interpretation satisfies a definition system `ds` if every defined predicate satisfies
its quantified biconditional `d.toFormula`. -/
@[expose]
def SatDefSystem (I : Interpretation railSig) (ds : DefSystem railSig RailVar) : Prop :=
  ∀ p d, ds.lookup p = some d → Sat I railEnv d.toFormula

/-- Characterization of `SatDefSystem`. -/
theorem satDefSystem_iff (I : Interpretation railSig) (ds : DefSystem railSig RailVar) :
    SatDefSystem I ds ↔ ∀ p d, ds.lookup p = some d → Sat I railEnv d.toFormula :=
  by rfl

private theorem finRange_eq_one {n : ℕ} (h : n = 1) :
    List.finRange n = [⟨0, by omega⟩] := by
  subst h; rfl

private theorem finRange_eq_two {n : ℕ} (h : n = 2) :
    List.finRange n = [⟨0, by omega⟩, ⟨1, by omega⟩] := by
  subst h; rfl

private theorem evalB_rProp (I : Interpretation railSig) (env : RailVar → RailObj)
    (p : RailPred) (hp : railArity p = 0 := by decide) :
    evalB I env (rProp p hp) = I (rAtom0 p hp) := by
  simp only [rProp, evalB_pred, rAtom0]
  congr 1; congr 1; funext i; exact Fin.elim0 (hp ▸ i)

private theorem evalB_rPred1 (I : Interpretation railSig) (env : RailVar → railSig.U)
    (p : RailPred) (t : Term railSig.U RailVar) :
    evalB I env (rPred1 p t) = I (rAtom1 p (evalTerm env t)) := rfl

private theorem evalB_rPred2 (I : Interpretation railSig) (env : RailVar → railSig.U)
    (p : RailPred) (t₁ t₂ : Term railSig.U RailVar) :
    evalB I env (rPred2 p t₁ t₂) =
      I (rAtom2 p (evalTerm env t₁) (evalTerm env t₂)) := by
  simp only [rPred2, evalB_pred, rAtom2]
  congr 1; congr 1; funext i; by_cases h : i.1 = 0 <;> simp [h]

private theorem sat_def0 {I : Interpretation railSig} {ds : DefSystem railSig RailVar}
    (hI : SatDefSystem I ds) {p : RailPred} (hp : railArity p = 0)
    {body : Formula railSig RailVar} {hcl : body.freeVars = ∅}
    (hl : ds.lookup p = some (railMkDef0 p hp body hcl)) :
    I (rAtom0 p hp) = evalB I railEnv body := by
  have hsat := (predicateDef_toFormula_sat_iff I railEnv (railMkDef0 p hp body hcl)).mp
    (hI p _ hl)
  have hspec := hsat (fun i ↦ Fin.elim0 (hp ▸ i)) (fun i ↦ Fin.elim0 (hp ▸ i))
  have hlen : List.finRange (railSig.arity p) = [] := by
    change List.finRange (railArity p) = []; rw [hp]; rfl
  simp only [PredicateDef.unfold_eq_substList, railMkDef0, hlen, List.map_nil] at hspec
  rw [Formula.substList_nil] at hspec
  exact hspec

private theorem sat_def1 {I : Interpretation railSig} {ds : DefSystem railSig RailVar}
    (hI : SatDefSystem I ds) {p : RailPred} (hp : railArity p = 1)
    {x : RailVar} {σ : RailSort} {body : Formula railSig RailVar} {hsub : body.freeVars ⊆ {x}}
    (hl : ds.lookup p = some (railMkDef1 p hp x σ body hsub))
    (c : RailObj) (hc : c ∈ railSig.sortDom σ) :
    I (rAtom1 p c) = evalB I (updateEnv railEnv x c) body := by
  have hsat := (predicateDef_toFormula_sat_iff I railEnv (railMkDef1 p hp x σ body hsub)).mp
    (hI p _ hl)
  have hspec := hsat (fun _ ↦ c) (fun _ ↦ hc)
  have hrange : List.finRange (railSig.arity p) = [⟨0, by change 0 < railArity p; omega⟩] :=
    finRange_eq_one hp
  simp only [PredicateDef.unfold_eq_substList, railMkDef1, hrange, List.map_cons,
    List.map_nil] at hspec
  rw [Formula.substList_cons, Formula.substList_nil, evalB_substConst I] at hspec
  exact hspec

private theorem sat_def2 {I : Interpretation railSig} {ds : DefSystem railSig RailVar}
    (hI : SatDefSystem I ds) {p : RailPred} (hp : railArity p = 2)
    {x₁ x₂ : RailVar} {σ₁ σ₂ : RailSort} {hne : x₁ ≠ x₂}
    {body : Formula railSig RailVar} {hsub : body.freeVars ⊆ {x₁, x₂}}
    (hl : ds.lookup p = some (railMkDef2 p hp x₁ x₂ σ₁ σ₂ hne body hsub))
    (c₁ c₂ : RailObj) (hc₁ : c₁ ∈ railSig.sortDom σ₁) (hc₂ : c₂ ∈ railSig.sortDom σ₂) :
    I (rAtom2 p c₁ c₂) = evalB I (updateEnv (updateEnv railEnv x₁ c₁) x₂ c₂) body := by
  have hsat :=
    (predicateDef_toFormula_sat_iff I railEnv (railMkDef2 p hp x₁ x₂ σ₁ σ₂ hne body hsub)).mp
      (hI p _ hl)
  have hspec := hsat (fun i ↦ if i.1 = 0 then c₁ else c₂) (fun i ↦ by
    by_cases h0 : i.1 = 0 <;> simp [railMkDef2, h0, hc₁, hc₂])
  have hrange : List.finRange (railSig.arity p) =
      [⟨0, by change 0 < railArity p; omega⟩, ⟨1, by change 1 < railArity p; omega⟩] :=
    finRange_eq_two hp
  simp only [PredicateDef.unfold_eq_substList, railMkDef2, hrange, List.map_cons, List.map_nil,
    ↓reduceIte, Nat.one_ne_zero] at hspec
  rw [Formula.substList_cons, Formula.substList_cons, Formula.substList_nil,
    evalB_substConst I, evalB_substConst I] at hspec
  exact hspec

private theorem intact_layout_vals {I : Interpretation railSig}
    (hI : SatDefSystem I railIntactDefs) :
    (∀ u ∈ railSig.sortDom .unit, ∀ r ∈ railSig.sortDom .route,
      I (rAtom2 .partof u r) = decide
        ((r = .rt2131 ∧ (u = .pt21 ∨ u = .track1)) ∨
         (r = .rt2133 ∧ (u = .pt21 ∨ u = .track2)) ∨
         (r = .rt2231 ∧ (u = .pt22 ∨ u = .track1)) ∨
         (r = .rt2233 ∧ (u = .pt22 ∨ u = .track2)) ∨
         (r = .rt32 ∧ (u = .pt21 ∨ u = .north)) ∨
         (r = .rt34 ∧ (u = .pt21 ∨ u = .north)))) ∧
    (∀ u ∈ railSig.sortDom .unit, ∀ r ∈ railSig.sortDom .route,
      I (rAtom2 .before u r) = decide
        ((u = .north ∧ (r = .rt2131 ∨ r = .rt2133)) ∨
         (u = .south ∧ (r = .rt2231 ∨ r = .rt2233)) ∨
         (u = .track1 ∧ r = .rt32) ∨ (u = .track2 ∧ r = .rt34))) ∧
    (∀ s ∈ railSig.sortDom .signal, ∀ u ∈ railSig.sortDom .unit,
      I (rAtom2 .ahead s u) = decide ((s = .si21 ∧ u = .north) ∨ (s = .si22 ∧ u = .south))) ∧
    (∀ s ∈ railSig.sortDom .signal, ∀ u ∈ railSig.sortDom .unit,
      I (rAtom2 .inrear s u) = decide ((s = .si21 ∧ u = .pt21) ∨ (s = .si22 ∧ u = .pt22))) ∧
    (∀ p ∈ railSig.sortDom .point, ∀ u ∈ railSig.sortDom .unit,
      I (rAtom2 .leftbranch p u) =
        decide ((p = .pt21 ∧ u = .track2) ∨ (p = .pt22 ∧ u = .track1))) ∧
    (∀ p ∈ railSig.sortDom .point, ∀ u ∈ railSig.sortDom .unit,
      I (rAtom2 .rightbranch p u) =
        decide ((p = .pt21 ∧ u = .track1) ∨ (p = .pt22 ∧ u = .track2))) ∧
    (∀ u₁ ∈ railSig.sortDom .unit, ∀ u₂ ∈ railSig.sortDom .unit,
      I (rAtom2 .connectsto u₁ u₂) = decide
        ((u₁ = .north ∧ u₂ = .pt21) ∨ (u₁ = .pt21 ∧ u₂ = .north) ∨
         (u₁ = .pt21 ∧ u₂ = .track1) ∨ (u₁ = .track1 ∧ u₂ = .pt21) ∨
         (u₁ = .pt21 ∧ u₂ = .track2) ∨ (u₁ = .track2 ∧ u₂ = .pt21) ∨
         (u₁ = .track1 ∧ u₂ = .pt22) ∨ (u₁ = .pt22 ∧ u₂ = .track1) ∨
         (u₁ = .track2 ∧ u₂ = .pt22) ∨ (u₁ = .pt22 ∧ u₂ = .track2) ∨
         (u₁ = .pt22 ∧ u₂ = .south) ∨ (u₁ = .south ∧ u₂ = .pt22))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu r hr
    have h := sat_def2 hI (p := .partof) rfl rfl u r hu hr
    rcases (by simpa [railSig] using hu : u = .north ∨ u = .pt21 ∨ u = .track1 ∨
      u = .track2 ∨ u = .pt22 ∨ u = .south) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by simpa [railSig] using hr : r = .rt2131 ∨ r = .rt2133 ∨ r = .rt2231 ∨
      r = .rt2233 ∨ r = .rt32 ∨ r = .rt34) with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
  · intro u hu r hr
    have h := sat_def2 hI (p := .before) rfl rfl u r hu hr
    rcases (by simpa [railSig] using hu : u = .north ∨ u = .pt21 ∨ u = .track1 ∨
      u = .track2 ∨ u = .pt22 ∨ u = .south) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by simpa [railSig] using hr : r = .rt2131 ∨ r = .rt2133 ∨ r = .rt2231 ∨
      r = .rt2233 ∨ r = .rt32 ∨ r = .rt34) with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
  · intro s hs u hu
    have h := sat_def2 hI (p := .ahead) rfl rfl s u hs hu
    rcases (by simpa [railSig] using hs : s = .si21 ∨ s = .si22) with rfl | rfl <;>
    rcases (by simpa [railSig] using hu : u = .north ∨ u = .pt21 ∨ u = .track1 ∨
      u = .track2 ∨ u = .pt22 ∨ u = .south) with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
  · intro s hs u hu
    have h := sat_def2 hI (p := .inrear) rfl rfl s u hs hu
    rcases (by simpa [railSig] using hs : s = .si21 ∨ s = .si22) with rfl | rfl <;>
    rcases (by simpa [railSig] using hu : u = .north ∨ u = .pt21 ∨ u = .track1 ∨
      u = .track2 ∨ u = .pt22 ∨ u = .south) with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
  · intro p hp u hu
    have h := sat_def2 hI (p := .leftbranch) rfl rfl p u hp hu
    rcases (by simpa [railSig] using hp : p = .pt21 ∨ p = .pt22) with rfl | rfl <;>
    rcases (by simpa [railSig] using hu : u = .north ∨ u = .pt21 ∨ u = .track1 ∨
      u = .track2 ∨ u = .pt22 ∨ u = .south) with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
  · intro p hp u hu
    have h := sat_def2 hI (p := .rightbranch) rfl rfl p u hp hu
    rcases (by simpa [railSig] using hp : p = .pt21 ∨ p = .pt22) with rfl | rfl <;>
    rcases (by simpa [railSig] using hu : u = .north ∨ u = .pt21 ∨ u = .track1 ∨
      u = .track2 ∨ u = .pt22 ∨ u = .south) with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
  · intro u₁ hu₁ u₂ hu₂
    have h := sat_def2 hI (p := .connectsto) rfl rfl u₁ u₂ hu₁ hu₂
    rcases (by simpa [railSig] using hu₁ : u₁ = .north ∨ u₁ = .pt21 ∨ u₁ = .track1 ∨
      u₁ = .track2 ∨ u₁ = .pt22 ∨ u₁ = .south) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by simpa [railSig] using hu₂ : u₂ = .north ∨ u₂ = .pt21 ∨ u₂ = .track1 ∨
      u₂ = .track2 ∨ u₂ = .pt22 ∨ u₂ = .south) with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h

/-- Main verification theorem for the intact railway interlocking (`main.tex:370`):
for EVERY interpretation `I` satisfying the intact domain, bridge, and interlocking definitions
together with the physical point mutual-exclusion axioms `¬(left21 ∧ right21)` and
`¬(left22 ∧ right22)`, the verification condition `∀ s. (proceed(s) → ∃ r. (entry(s, r) ∧ safe(r)))`
holds. -/
theorem railway_intact_vc_holds (I : Interpretation railSig)
    (hI : SatDefSystem I railIntactDefs)
    (hpt21 : Sat I railEnv railAxPt21) (hpt22 : Sat I railEnv railAxPt22) :
    Sat I railEnv railVC := by
  obtain ⟨hpart, hbef, hahead, hinrear, hlb, hrb, hconn⟩ := intact_layout_vals hI
  have hfirst_pt21_2131 : I (rAtom2 .first .pt21 .rt2131) = true := by
    rw [sat_def2 hI (p := .first) rfl rfl .pt21 .rt2131 (by decide) (by decide)]
    simp [firstBody, evalB_rPred2, railSig, hpart, hbef, hconn]
  have hfirst_pt21_2133 : I (rAtom2 .first .pt21 .rt2133) = true := by
    rw [sat_def2 hI (p := .first) rfl rfl .pt21 .rt2133 (by decide) (by decide)]
    simp [firstBody, evalB_rPred2, railSig, hpart, hbef, hconn]
  have hfirst_pt22_2231 : I (rAtom2 .first .pt22 .rt2231) = true := by
    rw [sat_def2 hI (p := .first) rfl rfl .pt22 .rt2231 (by decide) (by decide)]
    simp [firstBody, evalB_rPred2, railSig, hpart, hbef, hconn]
  have hfirst_pt22_2233 : I (rAtom2 .first .pt22 .rt2233) = true := by
    rw [sat_def2 hI (p := .first) rfl rfl .pt22 .rt2233 (by decide) (by decide)]
    simp [firstBody, evalB_rPred2, railSig, hpart, hbef, hconn]
  have hentry_21_2131 : I (rAtom2 .entry .si21 .rt2131) = true := by
    rw [sat_def2 hI (p := .entry) rfl rfl .si21 .rt2131 (by decide) (by decide)]
    simp [entryBody, evalB_rPred2, railSig,
      hahead .si21 (by decide) .north (by decide),
      hbef .north (by decide) .rt2131 (by decide),
      hinrear .si21 (by decide) .pt21 (by decide), hfirst_pt21_2131]
  have hentry_21_2133 : I (rAtom2 .entry .si21 .rt2133) = true := by
    rw [sat_def2 hI (p := .entry) rfl rfl .si21 .rt2133 (by decide) (by decide)]
    simp [entryBody, evalB_rPred2, railSig,
      hahead .si21 (by decide) .north (by decide),
      hbef .north (by decide) .rt2133 (by decide),
      hinrear .si21 (by decide) .pt21 (by decide), hfirst_pt21_2133]
  have hentry_22_2231 : I (rAtom2 .entry .si22 .rt2231) = true := by
    rw [sat_def2 hI (p := .entry) rfl rfl .si22 .rt2231 (by decide) (by decide)]
    simp [entryBody, evalB_rPred2, railSig,
      hahead .si22 (by decide) .south (by decide),
      hbef .south (by decide) .rt2231 (by decide),
      hinrear .si22 (by decide) .pt22 (by decide), hfirst_pt22_2231]
  have hentry_22_2233 : I (rAtom2 .entry .si22 .rt2233) = true := by
    rw [sat_def2 hI (p := .entry) rfl rfl .si22 .rt2233 (by decide) (by decide)]
    simp [entryBody, evalB_rPred2, railSig,
      hahead .si22 (by decide) .south (by decide),
      hbef .south (by decide) .rt2233 (by decide),
      hinrear .si22 (by decide) .pt22 (by decide), hfirst_pt22_2233]
  have hnc_2131_2233 : I (rAtom2 .conflict .rt2131 .rt2233) = false := by
    rw [sat_def2 hI (p := .conflict) rfl rfl .rt2131 .rt2233 (by decide) (by decide)]
    simp [conflictBody, evalB_rPred2, railSig, hpart]
  have hnc_2133_2231 : I (rAtom2 .conflict .rt2133 .rt2231) = false := by
    rw [sat_def2 hI (p := .conflict) rfl rfl .rt2133 .rt2231 (by decide) (by decide)]
    simp [conflictBody, evalB_rPred2, railSig, hpart]
  have hnc_2231_2133 : I (rAtom2 .conflict .rt2231 .rt2133) = false := by
    rw [sat_def2 hI (p := .conflict) rfl rfl .rt2231 .rt2133 (by decide) (by decide)]
    simp [conflictBody, evalB_rPred2, railSig, hpart]
  have hnc_2233_2131 : I (rAtom2 .conflict .rt2233 .rt2131) = false := by
    rw [sat_def2 hI (p := .conflict) rfl rfl .rt2233 .rt2131 (by decide) (by decide)]
    simp [conflictBody, evalB_rPred2, railSig, hpart]
  have hleft_21 : I (rAtom1 .left .pt21) = I (rAtom0 .left21) := by
    have h := sat_def1 hI (p := .left) rfl rfl .pt21 (by decide)
    simpa [leftBody, evalB_rProp, railEqConst] using h
  have hright_21 : I (rAtom1 .right .pt21) = I (rAtom0 .right21) := by
    have h := sat_def1 hI (p := .right) rfl rfl .pt21 (by decide)
    simpa [rightBody, evalB_rProp, railEqConst] using h
  have hleft_22 : I (rAtom1 .left .pt22) = I (rAtom0 .left22) := by
    have h := sat_def1 hI (p := .left) rfl rfl .pt22 (by decide)
    simpa [leftBody, evalB_rProp, railEqConst] using h
  have hright_22 : I (rAtom1 .right .pt22) = I (rAtom0 .right22) := by
    have h := sat_def1 hI (p := .right) rfl rfl .pt22 (by decide)
    simpa [rightBody, evalB_rProp, railEqConst] using h
  have hocc_pt21 : I (rAtom1 .occupied .pt21) = !(I (rAtom0 .tc21)) := by
    have h := sat_def1 hI (p := .occupied) rfl rfl .pt21 (by decide)
    simpa [occupiedBody, evalB_rProp, railEqConst] using h
  have hocc_t1 : I (rAtom1 .occupied .track1) = !(I (rAtom0 .tc1)) := by
    have h := sat_def1 hI (p := .occupied) rfl rfl .track1 (by decide)
    simpa [occupiedBody, evalB_rProp, railEqConst] using h
  have hocc_t2 : I (rAtom1 .occupied .track2) = !(I (rAtom0 .tc2)) := by
    have h := sat_def1 hI (p := .occupied) rfl rfl .track2 (by decide)
    simpa [occupiedBody, evalB_rProp, railEqConst] using h
  have hocc_pt22 : I (rAtom1 .occupied .pt22) = !(I (rAtom0 .tc22)) := by
    have h := sat_def1 hI (p := .occupied) rfl rfl .pt22 (by decide)
    simpa [occupiedBody, evalB_rProp, railEqConst] using h
  have hrl_2131 :
      I (rAtom1 .routelocked .rt2131) = (I (rAtom0 .lock21) && I (rAtom0 .right21)) := by
    have h := sat_def1 hI (p := .routelocked) rfl rfl .rt2131 (by decide)
    simpa [routelockedBody, evalB_rProp, railEqConst] using h
  have hrl_2133 : I (rAtom1 .routelocked .rt2133) = (I (rAtom0 .lock21) && I (rAtom0 .left21)) := by
    have h := sat_def1 hI (p := .routelocked) rfl rfl .rt2133 (by decide)
    simpa [routelockedBody, evalB_rProp, railEqConst] using h
  have hrl_2231 : I (rAtom1 .routelocked .rt2231) = (I (rAtom0 .lock22) && I (rAtom0 .left22)) := by
    have h := sat_def1 hI (p := .routelocked) rfl rfl .rt2231 (by decide)
    simpa [routelockedBody, evalB_rProp, railEqConst] using h
  have hrl_2233 :
      I (rAtom1 .routelocked .rt2233) = (I (rAtom0 .lock22) && I (rAtom0 .right22)) := by
    have h := sat_def1 hI (p := .routelocked) rfl rfl .rt2233 (by decide)
    simpa [routelockedBody, evalB_rProp, railEqConst] using h
  have hrl_32 : I (rAtom1 .routelocked .rt32) = I (rAtom0 .lock32) := by
    have h := sat_def1 hI (p := .routelocked) rfl rfl .rt32 (by decide)
    simpa [routelockedBody, evalB_rProp, railEqConst] using h
  have hrl_34 : I (rAtom1 .routelocked .rt34) = I (rAtom0 .lock34) := by
    have h := sat_def1 hI (p := .routelocked) rfl rfl .rt34 (by decide)
    simpa [routelockedBody, evalB_rProp, railEqConst] using h
  have hproc_21 : I (rAtom1 .proceed .si21) = (I (rAtom0 .green21) && !(I (rAtom0 .red21))) := by
    have h := sat_def1 hI (p := .proceed) rfl rfl .si21 (by decide)
    simpa [proceedBody, evalB_rProp, railEqConst] using h
  have hproc_22 : I (rAtom1 .proceed .si22) = (I (rAtom0 .green22) && !(I (rAtom0 .red22))) := by
    have h := sat_def1 hI (p := .proceed) rfl rfl .si22 (by decide)
    simpa [proceedBody, evalB_rProp, railEqConst] using h
  have hg21 := sat_def0 hI (p := .green21) rfl rfl
  have hg22 := sat_def0 hI (p := .green22) rfl rfl
  simp only [sat_iff_evalB, railVC, evalB_all, evalB_imp, evalB_ex, evalB_and, evalB_rPred1,
    evalB_rPred2, evalTerm_var, updateEnv_same, updateEnv_of_ne _ _ (by decide : RailVar.s ≠ .r),
    railSig, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true]
  have hmut21 : ¬(I (rAtom0 .left21) = true ∧ I (rAtom0 .right21) = true) := by
    intro ⟨h1, h2⟩; simp [sat_iff_evalB, railAxPt21, evalB_rProp, h1, h2] at hpt21
  have hmut22 : ¬(I (rAtom0 .left22) = true ∧ I (rAtom0 .right22) = true) := by
    intro ⟨h1, h2⟩; simp [sat_iff_evalB, railAxPt22, evalB_rProp, h1, h2] at hpt22
  constructor
  · by_cases hp21 : I (rAtom1 .proceed .si21) = true
    · right
      have hg21t : I (rAtom0 .green21) = true := by
        rw [hproc_21, Bool.and_eq_true] at hp21; exact hp21.1
      rw [hg21] at hg21t
      simp only [green21IntactBody, evalB_rProp, evalB_and, evalB_or, evalB_not, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at hg21t
      obtain ⟨hl21, hl32, hl34, htc21, hbranch⟩ := hg21t
      rcases hbranch with ⟨hleft21, htc2, hl22_or⟩ | ⟨hright21, htc1, hl22_or⟩
      · refine ⟨.rt2133, by simp, hentry_21_2133, ?_⟩
        have hsafe := sat_def1 hI (p := .safe) rfl rfl .rt2133 (by decide)
        have hpok := sat_def1 hI (p := .pointsok) rfl rfl .rt2133 (by decide)
        have hunocc := sat_def1 hI (p := .unoccupied) rfl rfl .rt2133 (by decide)
        have hinc := sat_def1 hI (p := .inconflict) rfl rfl .rt2133 (by decide)
        have hright21f : I (rAtom0 .right21) = false := by
          cases h : I (rAtom0 .right21)
          · rfl
          · exact absurd ⟨hleft21, h⟩ hmut21
        have hrl2233f : I (rAtom1 .routelocked .rt2233) = false := by
          rw [hrl_2233]
          rcases hl22_or with hnl22 | hl22
          · simp [hnl22]
          · cases hr22 : I (rAtom0 .right22)
            · simp
            · exact absurd ⟨hl22, hr22⟩ hmut22
        rw [hsafe]
        simp only [safeBody, evalB_rPred1, evalB_and, evalB_not, evalTerm_var, updateEnv_same,
          Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hrl_2133]; simp [hl21, hleft21]
        · rw [hpok]
          simp [pointsokBody, evalB_rPred1, evalB_rPred2, railSig,
            hpart, hbef, hlb, hrb, hleft_21, hleft21]
        · rw [hunocc]
          simp [unoccupiedBody, evalB_rPred1, evalB_rPred2, railSig,
            hpart, hocc_pt21, hocc_t2, htc21, htc2]
        · rw [hinc]
          have hrl2131f : I (rAtom1 .routelocked .rt2131) = false := by
            rw [hrl_2131]; simp [hright21f]
          have hrl32f : I (rAtom1 .routelocked .rt32) = false := by rw [hrl_32]; exact hl32
          have hrl34f : I (rAtom1 .routelocked .rt34) = false := by rw [hrl_34]; exact hl34
          have hnc_self : I (rAtom2 .conflict .rt2133 .rt2133) = false := by
            rw [sat_def2 hI (p := .conflict) rfl rfl .rt2133 .rt2133 (by decide) (by decide)]
            simp [conflictBody, evalB_rPred2, railSig]
          simp [inconflictBody, evalB_rPred1, evalB_rPred2, railSig,
            hrl2131f, hrl2233f, hrl32f, hrl34f, hnc_self, hnc_2133_2231]
      · refine ⟨.rt2131, by simp, hentry_21_2131, ?_⟩
        have hsafe := sat_def1 hI (p := .safe) rfl rfl .rt2131 (by decide)
        have hpok := sat_def1 hI (p := .pointsok) rfl rfl .rt2131 (by decide)
        have hunocc := sat_def1 hI (p := .unoccupied) rfl rfl .rt2131 (by decide)
        have hinc := sat_def1 hI (p := .inconflict) rfl rfl .rt2131 (by decide)
        have hleft21f : I (rAtom0 .left21) = false := by
          cases h : I (rAtom0 .left21)
          · rfl
          · exact absurd ⟨h, hright21⟩ hmut21
        have hrl2231f : I (rAtom1 .routelocked .rt2231) = false := by
          rw [hrl_2231]
          rcases hl22_or with hnl22 | hr22
          · simp [hnl22]
          · cases hl22 : I (rAtom0 .left22)
            · simp
            · exact absurd ⟨hl22, hr22⟩ hmut22
        rw [hsafe]
        simp only [safeBody, evalB_rPred1, evalB_and, evalB_not, evalTerm_var, updateEnv_same,
          Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hrl_2131]; simp [hl21, hright21]
        · rw [hpok]
          simp [pointsokBody, evalB_rPred1, evalB_rPred2, railSig,
            hpart, hbef, hlb, hrb, hright_21, hright21]
        · rw [hunocc]
          simp [unoccupiedBody, evalB_rPred1, evalB_rPred2, railSig,
            hpart, hocc_pt21, hocc_t1, htc21, htc1]
        · rw [hinc]
          have hrl2133f : I (rAtom1 .routelocked .rt2133) = false := by
            rw [hrl_2133]; simp [hleft21f]
          have hrl32f : I (rAtom1 .routelocked .rt32) = false := by rw [hrl_32]; exact hl32
          have hrl34f : I (rAtom1 .routelocked .rt34) = false := by rw [hrl_34]; exact hl34
          have hnc_self : I (rAtom2 .conflict .rt2131 .rt2131) = false := by
            rw [sat_def2 hI (p := .conflict) rfl rfl .rt2131 .rt2131 (by decide) (by decide)]
            simp [conflictBody, evalB_rPred2, railSig]
          simp [inconflictBody, evalB_rPred1, evalB_rPred2, railSig,
            hrl2133f, hrl2231f, hrl32f, hrl34f, hnc_self, hnc_2131_2233]
    · left; exact Bool.eq_false_iff.mpr hp21
  · by_cases hp22 : I (rAtom1 .proceed .si22) = true
    · right
      have hg22t : I (rAtom0 .green22) = true := by
        rw [hproc_22, Bool.and_eq_true] at hp22; exact hp22.1
      rw [hg22] at hg22t
      simp only [green22Body, evalB_rProp, evalB_and, evalB_or, evalB_not, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at hg22t
      obtain ⟨hl22, hl32, hl34, htc22, hbranch⟩ := hg22t
      rcases hbranch with ⟨hleft22, htc1, hl21_or⟩ | ⟨hright22, htc2, hl21_or⟩
      · refine ⟨.rt2231, by simp, hentry_22_2231, ?_⟩
        have hsafe := sat_def1 hI (p := .safe) rfl rfl .rt2231 (by decide)
        have hpok := sat_def1 hI (p := .pointsok) rfl rfl .rt2231 (by decide)
        have hunocc := sat_def1 hI (p := .unoccupied) rfl rfl .rt2231 (by decide)
        have hinc := sat_def1 hI (p := .inconflict) rfl rfl .rt2231 (by decide)
        have hright22f : I (rAtom0 .right22) = false := by
          cases h : I (rAtom0 .right22)
          · rfl
          · exact absurd ⟨hleft22, h⟩ hmut22
        have hrl2131f : I (rAtom1 .routelocked .rt2131) = false := by
          rw [hrl_2131]
          rcases hl21_or with hnl21 | hl21
          · simp [hnl21]
          · cases hr21 : I (rAtom0 .right21)
            · simp
            · exact absurd ⟨hl21, hr21⟩ hmut21
        rw [hsafe]
        simp only [safeBody, evalB_rPred1, evalB_and, evalB_not, evalTerm_var, updateEnv_same,
          Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hrl_2231]; simp [hl22, hleft22]
        · rw [hpok]
          simp [pointsokBody, evalB_rPred1, evalB_rPred2, railSig,
            hpart, hbef, hlb, hrb, hleft_22, hleft22]
        · rw [hunocc]
          simp [unoccupiedBody, evalB_rPred1, evalB_rPred2, railSig,
            hpart, hocc_pt22, hocc_t1, htc22, htc1]
        · rw [hinc]
          have hrl2233f : I (rAtom1 .routelocked .rt2233) = false := by
            rw [hrl_2233]; simp [hright22f]
          have hrl32f : I (rAtom1 .routelocked .rt32) = false := by rw [hrl_32]; exact hl32
          have hrl34f : I (rAtom1 .routelocked .rt34) = false := by rw [hrl_34]; exact hl34
          have hnc_self : I (rAtom2 .conflict .rt2231 .rt2231) = false := by
            rw [sat_def2 hI (p := .conflict) rfl rfl .rt2231 .rt2231 (by decide) (by decide)]
            simp [conflictBody, evalB_rPred2, railSig]
          simp [inconflictBody, evalB_rPred1, evalB_rPred2, railSig,
            hrl2131f, hrl2233f, hrl32f, hrl34f, hnc_self, hnc_2231_2133]
      · refine ⟨.rt2233, by simp, hentry_22_2233, ?_⟩
        have hsafe := sat_def1 hI (p := .safe) rfl rfl .rt2233 (by decide)
        have hpok := sat_def1 hI (p := .pointsok) rfl rfl .rt2233 (by decide)
        have hunocc := sat_def1 hI (p := .unoccupied) rfl rfl .rt2233 (by decide)
        have hinc := sat_def1 hI (p := .inconflict) rfl rfl .rt2233 (by decide)
        have hleft22f : I (rAtom0 .left22) = false := by
          cases h : I (rAtom0 .left22)
          · rfl
          · exact absurd ⟨h, hright22⟩ hmut22
        have hrl2133f : I (rAtom1 .routelocked .rt2133) = false := by
          rw [hrl_2133]
          rcases hl21_or with hnl21 | hr21
          · simp [hnl21]
          · cases hl21 : I (rAtom0 .left21)
            · simp
            · exact absurd ⟨hl21, hr21⟩ hmut21
        rw [hsafe]
        simp only [safeBody, evalB_rPred1, evalB_and, evalB_not, evalTerm_var, updateEnv_same,
          Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hrl_2233]; simp [hl22, hright22]
        · rw [hpok]
          simp [pointsokBody, evalB_rPred1, evalB_rPred2, railSig,
            hpart, hbef, hlb, hrb, hright_22, hright22]
        · rw [hunocc]
          simp [unoccupiedBody, evalB_rPred1, evalB_rPred2, railSig,
            hpart, hocc_pt22, hocc_t2, htc22, htc2]
        · rw [hinc]
          have hrl2231f : I (rAtom1 .routelocked .rt2231) = false := by
            rw [hrl_2231]; simp [hleft22f]
          have hrl32f : I (rAtom1 .routelocked .rt32) = false := by rw [hrl_32]; exact hl32
          have hrl34f : I (rAtom1 .routelocked .rt34) = false := by rw [hrl_34]; exact hl34
          have hnc_self : I (rAtom2 .conflict .rt2233 .rt2233) = false := by
            rw [sat_def2 hI (p := .conflict) rfl rfl .rt2233 .rt2233 (by decide) (by decide)]
            simp [conflictBody, evalB_rPred2, railSig]
          simp [inconflictBody, evalB_rPred1, evalB_rPred2, railSig,
            hrl2133f, hrl2231f, hrl32f, hrl34f, hnc_self, hnc_2233_2131]
    · left; exact Bool.eq_false_iff.mpr hp22

/-- Concrete counterexample interpretation for the faulty interlocking (`tc1` dropped from
`green21`, `main.tex:370`): `lock21 = true`, `tc21 = true`, `right21 = true`, `tc1 = false`,
`lock22 = false`, `lock32 = false`, `lock34 = false`, `left21 = false`. -/
@[expose]
def railFaultyInterp : Interpretation railSig
  | ⟨.connectsto, args⟩ =>
    let u₁ := args 0; let u₂ := args 1
    decide ((u₁ = .north ∧ u₂ = .pt21) ∨ (u₁ = .pt21 ∧ u₂ = .north) ∨
      (u₁ = .pt21 ∧ u₂ = .track1) ∨ (u₁ = .track1 ∧ u₂ = .pt21) ∨
      (u₁ = .pt21 ∧ u₂ = .track2) ∨ (u₁ = .track2 ∧ u₂ = .pt21) ∨
      (u₁ = .track1 ∧ u₂ = .pt22) ∨ (u₁ = .pt22 ∧ u₂ = .track1) ∨
      (u₁ = .track2 ∧ u₂ = .pt22) ∨ (u₁ = .pt22 ∧ u₂ = .track2) ∨
      (u₁ = .pt22 ∧ u₂ = .south) ∨ (u₁ = .south ∧ u₂ = .pt22))
  | ⟨.leftbranch, args⟩ => decide ((args 0 = .pt21 ∧ args 1 = .track2) ∨
      (args 0 = .pt22 ∧ args 1 = .track1))
  | ⟨.rightbranch, args⟩ => decide ((args 0 = .pt21 ∧ args 1 = .track1) ∨
      (args 0 = .pt22 ∧ args 1 = .track2))
  | ⟨.partof, args⟩ =>
    let u := args 0; let r := args 1
    decide ((r = .rt2131 ∧ (u = .pt21 ∨ u = .track1)) ∨
      (r = .rt2133 ∧ (u = .pt21 ∨ u = .track2)) ∨
      (r = .rt2231 ∧ (u = .pt22 ∨ u = .track1)) ∨
      (r = .rt2233 ∧ (u = .pt22 ∨ u = .track2)) ∨
      (r = .rt32 ∧ (u = .pt21 ∨ u = .north)) ∨
      (r = .rt34 ∧ (u = .pt21 ∨ u = .north)))
  | ⟨.before, args⟩ =>
    let u := args 0; let r := args 1
    decide ((u = .north ∧ (r = .rt2131 ∨ r = .rt2133)) ∨
      (u = .south ∧ (r = .rt2231 ∨ r = .rt2233)) ∨
      (u = .track1 ∧ r = .rt32) ∨ (u = .track2 ∧ r = .rt34))
  | ⟨.ahead, args⟩ => decide ((args 0 = .si21 ∧ args 1 = .north) ∨
      (args 0 = .si22 ∧ args 1 = .south))
  | ⟨.inrear, args⟩ => decide ((args 0 = .si21 ∧ args 1 = .pt21) ∨
      (args 0 = .si22 ∧ args 1 = .pt22))
  | ⟨.conflict, args⟩ =>
    let r₁ := args 0; let r₂ := args 1
    decide (r₁ ≠ r₂ ∧
      (r₁ = .rt2131 ∧ (r₂ = .rt2133 ∨ r₂ = .rt2231 ∨ r₂ = .rt32 ∨ r₂ = .rt34) ∨
       r₁ = .rt2133 ∧ (r₂ = .rt2131 ∨ r₂ = .rt2233 ∨ r₂ = .rt32 ∨ r₂ = .rt34) ∨
       r₁ = .rt2231 ∧ (r₂ = .rt2131 ∨ r₂ = .rt2233) ∨
       r₁ = .rt2233 ∧ (r₂ = .rt2133 ∨ r₂ = .rt2231) ∨
       (r₁ = .rt32 ∨ r₁ = .rt34) ∧
          (r₂ = .rt2131 ∨ r₂ = .rt2133 ∨ r₂ = .rt32 ∨ r₂ = .rt34)))
  | ⟨.first, args⟩ =>
    let u := args 0; let r := args 1
    decide ((r = .rt2131 ∧ u = .pt21) ∨ (r = .rt2133 ∧ u = .pt21) ∨
      (r = .rt2231 ∧ u = .pt22) ∨ (r = .rt2233 ∧ u = .pt22) ∨
      (r = .rt32 ∧ u = .pt21) ∨ (r = .rt34 ∧ u = .pt21))
  | ⟨.entry, args⟩ =>
    let s := args 0; let r := args 1
    decide ((s = .si21 ∧ (r = .rt2131 ∨ r = .rt2133)) ∨
      (s = .si22 ∧ (r = .rt2231 ∨ r = .rt2233)))
  | ⟨.left, _⟩ => false
  | ⟨.right, args⟩ => decide (args 0 = .pt21)
  | ⟨.occupied, args⟩ => decide (args 0 = .track1)
  | ⟨.proceed, args⟩ => decide (args 0 = .si21)
  | ⟨.routelocked, args⟩ => decide (args 0 = .rt2131)
  | ⟨.inconflict, args⟩ => decide (args 0 = .rt2133 ∨ args 0 = .rt2231 ∨
      args 0 = .rt32 ∨ args 0 = .rt34)
  | ⟨.pointsok, args⟩ => decide (args 0 = .rt2131 ∨ args 0 = .rt32)
  | ⟨.safe, _⟩ => false
  | ⟨.unoccupied, args⟩ => decide (args 0 = .rt2133 ∨ args 0 = .rt2233 ∨
      args 0 = .rt32 ∨ args 0 = .rt34)
  | ⟨.green21, _⟩ => true
  | ⟨.red21, _⟩ => false
  | ⟨.green22, _⟩ => false
  | ⟨.red22, _⟩ => true
  | ⟨.lock21, _⟩ => true
  | ⟨.lock22, _⟩ => false
  | ⟨.lock32, _⟩ => false
  | ⟨.lock34, _⟩ => false
  | ⟨.tcn, _⟩ => true
  | ⟨.tc21, _⟩ => true
  | ⟨.tc1, _⟩ => false
  | ⟨.tc2, _⟩ => true
  | ⟨.tc22, _⟩ => true
  | ⟨.tcs, _⟩ => true
  | ⟨.left21, _⟩ => false
  | ⟨.right21, _⟩ => true
  | ⟨.left22, _⟩ => false
  | ⟨.right22, _⟩ => false

/-- Joint non-vacuity and counterexample theorem (`main.tex:370`): `railFaultyInterp` satisfies
all domain, bridge, and faulty interlocking definitions plus both physical point axioms, has
`green21 = true`, `right21 = true`, `tc1 = false`, and falsifies `railVC`. -/
theorem railway_faulty_vc_fails :
    SatDefSystem railFaultyInterp railFaultyDefs ∧
    Sat railFaultyInterp railEnv railAxPt21 ∧
    Sat railFaultyInterp railEnv railAxPt22 ∧
    railFaultyInterp (rAtom0 .green21) = true ∧
    railFaultyInterp (rAtom0 .right21) = true ∧
    railFaultyInterp (rAtom0 .tc1) = false ∧
    ¬ Sat railFaultyInterp railEnv railVC := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro p d hd
    cases p <;> (dsimp only [railFaultyDefs, railLookup] at hd; cases hd)
    all_goals rfl
  · intro h
    cases h

/-- Concrete non-degenerate satisfying interpretation for the intact railway interlocking
(`main.tex:328-368`): identical to `railFaultyInterp` except `tc1 = true`, so `track1` is
unoccupied, `rt2131` is safe, `green21` and `proceed(si21)` are true, and `railVC` holds
non-vacuously. -/
@[expose]
def railIntactInterp : Interpretation railSig
  | ⟨.tc1, _⟩ => true
  | ⟨.occupied, _⟩ => false
  | ⟨.unoccupied, _⟩ => true
  | ⟨.safe, args⟩ => decide (args 0 = .rt2131)
  | a => railFaultyInterp a

/-- Joint non-vacuity witness for `railway_intact_vc_holds`: `railIntactInterp` satisfies every
intact definition and both physical point axioms, has `proceed(si21) = true` and
`safe(rt2131) = true`, and satisfies `railVC`. -/
theorem railway_intact_nonvacuous :
    SatDefSystem railIntactInterp railIntactDefs ∧
    Sat railIntactInterp railEnv railAxPt21 ∧
    Sat railIntactInterp railEnv railAxPt22 ∧
    railIntactInterp (rAtom1 .proceed .si21) = true ∧
    railIntactInterp (rAtom1 .safe .rt2131) = true ∧
    Sat railIntactInterp railEnv railVC := by
  have hdef : SatDefSystem railIntactInterp railIntactDefs := by
    intro p d hd
    cases p <;> (dsimp only [railIntactDefs, railLookup] at hd; cases hd)
    all_goals rfl
  exact ⟨hdef, rfl, rfl, rfl, rfl, railway_intact_vc_holds railIntactInterp hdef rfl rfl⟩

end Papers.arxiv_2603_21788
