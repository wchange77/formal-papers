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

public import Papers.arxiv_2603_21788.RailwayModel
public import Papers.arxiv_2603_21788.Provenance

/-! # Railway Explanation Trees and Provenance Comparison

Formalizes the Phase-1 explanation computations at every node of Figures 2–3
(`main.tex:382-464`), the validity of both Phase-2 explanation trees (`main.tex:398-436, 471-508`),
and the Section 6 provenance comparison on the railway model (`main.tex:532-534`) of Lars-Henrik
Eriksson, *"Why does it fail? Explanation of verification failures"* (`arXiv:2603.21788`).

## Main definitions

- `railExplTree`: Phase-2 explanation tree corresponding to Figure 2 (`main.tex:398-436`).
- `railExplTreeAlt`: alternative Phase-2 explanation tree corresponding to Figure 3
  (`main.tex:471-508`).

## Main results

- `railExpl_vc`, `railExpl_proceed_si21`, `railExpl_green21_faulty`, `railExpl_not_red21`,
  `railExpl_not_safe_rt2131`, `railExpl_not_unoccupied_rt2131`, `railExpl_occupied_track1`,
  `railExpl_not_safe_rt2133`, `railExpl_not_pointsok_rt2133`, `railExpl_not_left_pt21`,
  `railExpl_not_routelocked_rt2133`: exact Phase-1 explanation sets under `syntacticInterest`.
- `railExplTree_valid`, `railExplTreeAlt_valid`: soundness/validity of both explanation trees.
- `railProvenance_not_unoccupied_rt2131`, `railProvenance_not_left21_and`,
  `railProvenance_not_left21_or`: Section 6 provenance comparison (`main.tex:532-534`).
-/

public section

namespace Papers.arxiv_2603_21788

private theorem expl_fuel_eq {φ : Formula railSig RailVar}
    {S : Finset (Finset (GroundLit railSig))}
    (h : explChoicesFuel φ.weight railFaultyInterp railEnv railAtomIntr φ = S) :
    explChoices railFaultyInterp railEnv (syntacticInterest railFaultyDefs) φ = S := by
  have hf : railAtomIntr = syntacticInterest railFaultyDefs :=
    funext railAtomIntr_eq_syntacticInterest
  rw [← hf, ← explChoicesFuel_eq_explChoices railFaultyInterp railEnv railAtomIntr φ.weight φ
    le_rfl]
  exact h

/-- Top-level verification condition explanation (`main.tex:383`):
`expl(railVC) = {{proceed(si21), ¬safe(rt2131), ¬safe(rt2133)}}`. -/
theorem railExpl_vc :
    explChoices railFaultyInterp railEnv (syntacticInterest railFaultyDefs) railVC =
      {{rPos (rAtom1 .proceed .si21),
        rNeg (rAtom1 .safe .rt2131),
        rNeg (rAtom1 .safe .rt2133)}} :=
  expl_fuel_eq (by decide)

/-- Explanation of `proceed(si21)` unfolding (`main.tex:387-388, 402-414`):
`{{green21, ¬red21}}`. -/
theorem railExpl_proceed_si21 :
    ∃ φ, railFaultyDefs.unfoldLit (rPos (rAtom1 .proceed .si21)) = some φ ∧
      explChoices railFaultyInterp railEnv (syntacticInterest railFaultyDefs) φ =
        {{rPos (rAtom0 .green21), rNeg (rAtom0 .red21)}} :=
  ⟨proceedBody.substConst .s .si21, rfl, expl_fuel_eq (by decide)⟩

/-- Explanation of faulty `green21` unfolding (`main.tex:403-410`):
`{{lock21, ¬lock32, ¬lock34, tc21, right21, ¬lock22}}`. -/
theorem railExpl_green21_faulty :
    ∃ φ, railFaultyDefs.unfoldLit (rPos (rAtom0 .green21)) = some φ ∧
      explChoices railFaultyInterp railEnv (syntacticInterest railFaultyDefs) φ =
        {{rPos (rAtom0 .lock21), rNeg (rAtom0 .lock32), rNeg (rAtom0 .lock34),
          rPos (rAtom0 .tc21), rPos (rAtom0 .right21), rNeg (rAtom0 .lock22)}} :=
  ⟨green21FaultyBody, rfl, expl_fuel_eq (by decide)⟩

/-- Explanation of `¬red21` unfolding (`main.tex:411-413`): `{{green21}}`. -/
theorem railExpl_not_red21 :
    ∃ φ, railFaultyDefs.unfoldLit (rNeg (rAtom0 .red21)) = some φ ∧
      explChoices railFaultyInterp railEnv (syntacticInterest railFaultyDefs) φ =
        {{rPos (rAtom0 .green21)}} :=
  ⟨.not red21Body, rfl, expl_fuel_eq (by decide)⟩

/-- Explanation of `¬safe(rt2131)` unfolding (`main.tex:389-390, 415-416`):
`{{¬unoccupied(rt2131)}}`. -/
theorem railExpl_not_safe_rt2131 :
    ∃ φ, railFaultyDefs.unfoldLit (rNeg (rAtom1 .safe .rt2131)) = some φ ∧
      explChoices railFaultyInterp railEnv (syntacticInterest railFaultyDefs) φ =
        {{rNeg (rAtom1 .unoccupied .rt2131)}} :=
  ⟨.not (safeBody.substConst .r .rt2131), rfl, expl_fuel_eq (by decide)⟩

/-- Detailed worked calculation of `expl(¬unoccupied(rt2131))` (`main.tex:444-463`):
`{{occupied(track1)}}`. -/
theorem railExpl_not_unoccupied_rt2131 :
    ∃ φ, railFaultyDefs.unfoldLit (rNeg (rAtom1 .unoccupied .rt2131)) = some φ ∧
      explChoices railFaultyInterp railEnv (syntacticInterest railFaultyDefs) φ =
        {{rPos (rAtom1 .occupied .track1)}} :=
  ⟨.not (unoccupiedBody.substConst .r .rt2131), rfl, expl_fuel_eq (by decide)⟩

/-- Explanation of `occupied(track1)` unfolding (`main.tex:417-418`): `{{¬tc1}}`. -/
theorem railExpl_occupied_track1 :
    ∃ φ, railFaultyDefs.unfoldLit (rPos (rAtom1 .occupied .track1)) = some φ ∧
      explChoices railFaultyInterp railEnv (syntacticInterest railFaultyDefs) φ =
        {{rNeg (rAtom0 .tc1)}} :=
  ⟨occupiedBody.substConst .u .track1, rfl, expl_fuel_eq (by decide)⟩

/-- Explanation choices for `¬safe(rt2133)` unfolding (`main.tex:391-392, 422-424`):
three conjuncts (`routelocked`, `pointsok`, `¬inconflict`) are false at equal interest tier 3,
so `explChoices` admits `{¬routelocked(rt2133)}`, `{¬pointsok(rt2133)}`, and `{inconflict(rt2133)}`.
-/
theorem railExpl_not_safe_rt2133 :
    ∃ φ, railFaultyDefs.unfoldLit (rNeg (rAtom1 .safe .rt2133)) = some φ ∧
      explChoices railFaultyInterp railEnv (syntacticInterest railFaultyDefs) φ =
        {{rNeg (rAtom1 .routelocked .rt2133)},
         {rNeg (rAtom1 .pointsok .rt2133)},
         {rPos (rAtom1 .inconflict .rt2133)}} :=
  ⟨.not (safeBody.substConst .r .rt2133), rfl, expl_fuel_eq (by decide)⟩

/-- Explanation of `¬pointsok(rt2133)` unfolding (`main.tex:424-425`): `{{¬left(pt21)}}`. -/
theorem railExpl_not_pointsok_rt2133 :
    ∃ φ, railFaultyDefs.unfoldLit (rNeg (rAtom1 .pointsok .rt2133)) = some φ ∧
      explChoices railFaultyInterp railEnv (syntacticInterest railFaultyDefs) φ =
        {{rNeg (rAtom1 .left .pt21)}} :=
  ⟨.not (pointsokBody.substConst .r .rt2133), rfl, expl_fuel_eq (by decide)⟩

/-- Explanation of `¬left(pt21)` unfolding (`main.tex:425-426`): `{{¬left21}}`. -/
theorem railExpl_not_left_pt21 :
    ∃ φ, railFaultyDefs.unfoldLit (rNeg (rAtom1 .left .pt21)) = some φ ∧
      explChoices railFaultyInterp railEnv (syntacticInterest railFaultyDefs) φ =
        {{rNeg (rAtom0 .left21)}} :=
  ⟨.not (leftBody.substConst .p .pt21), rfl, expl_fuel_eq (by decide)⟩

/-- Explanation of `¬routelocked(rt2133)` unfolding (`main.tex:367, 423`): `{{¬left21}}`. -/
theorem railExpl_not_routelocked_rt2133 :
    ∃ φ, railFaultyDefs.unfoldLit (rNeg (rAtom1 .routelocked .rt2133)) = some φ ∧
      explChoices railFaultyInterp railEnv (syntacticInterest railFaultyDefs) φ =
        {{rNeg (rAtom0 .left21)}} :=
  ⟨.not (routelockedBody.substConst .r .rt2133), rfl, expl_fuel_eq (by decide)⟩

/-- Complete Phase-2 explanation tree for the faulty railway interlocking (`Figure 2`,
`main.tex:398-436`), cutting off the second occurrence of `green21` and expanding the
`¬pointsok(rt2133)` choice of `¬safe(rt2133)`. -/
@[expose]
def railExplTree : ExplTree railSig RailVar where
  root := railVC
  branches :=
    [ .node (rPos (rAtom1 .proceed .si21))
        [ .node (rPos (rAtom0 .green21))
            [ .node (rPos (rAtom0 .lock21)) []
            , .node (rNeg (rAtom0 .lock32)) []
            , .node (rNeg (rAtom0 .lock34)) []
            , .node (rPos (rAtom0 .tc21)) []
            , .node (rPos (rAtom0 .right21)) []
            , .node (rNeg (rAtom0 .lock22)) [] ]
        , .node (rNeg (rAtom0 .red21))
            [ .node (rPos (rAtom0 .green21)) [] ] ]
    , .node (rNeg (rAtom1 .safe .rt2131))
        [ .node (rNeg (rAtom1 .unoccupied .rt2131))
            [ .node (rPos (rAtom1 .occupied .track1))
                [ .node (rNeg (rAtom0 .tc1)) [] ] ] ]
    , .node (rNeg (rAtom1 .safe .rt2133))
        [ .node (rNeg (rAtom1 .pointsok .rt2133))
            [ .node (rNeg (rAtom1 .left .pt21))
                [ .node (rNeg (rAtom0 .left21)) [] ] ] ] ]

/-- Alternative Phase-2 explanation tree (`Figure 3`, `main.tex:471-508`), expanding `¬red21`
before `green21` (so the direct `green21` child is cut off after `green21` is already explained)
and taking the `¬routelocked(rt2133)` branch of `¬safe(rt2133)`. -/
@[expose]
def railExplTreeAlt : ExplTree railSig RailVar where
  root := railVC
  branches :=
    [ .node (rPos (rAtom1 .proceed .si21))
        [ .node (rNeg (rAtom0 .red21))
            [ .node (rPos (rAtom0 .green21))
                [ .node (rPos (rAtom0 .lock21)) []
                , .node (rNeg (rAtom0 .lock32)) []
                , .node (rNeg (rAtom0 .lock34)) []
                , .node (rPos (rAtom0 .tc21)) []
                , .node (rPos (rAtom0 .right21)) []
                , .node (rNeg (rAtom0 .lock22)) [] ] ]
        , .node (rPos (rAtom0 .green21)) [] ]
    , .node (rNeg (rAtom1 .safe .rt2131))
        [ .node (rNeg (rAtom1 .unoccupied .rt2131))
            [ .node (rPos (rAtom1 .occupied .track1))
                [ .node (rNeg (rAtom0 .tc1)) [] ] ] ]
    , .node (rNeg (rAtom1 .safe .rt2133))
        [ .node (rNeg (rAtom1 .routelocked .rt2133))
            [ .node (rNeg (rAtom0 .left21)) [] ] ] ]

private theorem railGreen21Subtree_validFrom (seen : List (GroundLit railSig)) :
    ExplSubtree.ValidFrom railFaultyInterp railEnv railFaultyDefs
      (syntacticInterest railFaultyDefs) seen
      (.node (rPos (rAtom0 .green21))
        [ .node (rPos (rAtom0 .lock21)) []
        , .node (rNeg (rAtom0 .lock32)) []
        , .node (rNeg (rAtom0 .lock34)) []
        , .node (rPos (rAtom0 .tc21)) []
        , .node (rPos (rAtom0 .right21)) []
        , .node (rNeg (rAtom0 .lock22)) [] ])
      (rPos (rAtom0 .green21) :: seen) := by
  obtain ⟨φ, hunf, hexpl⟩ := railExpl_green21_faulty
  refine .expand seen (rPos (rAtom0 .green21) :: seen) _ φ
    {rPos (rAtom0 .lock21), rNeg (rAtom0 .lock32), rNeg (rAtom0 .lock34),
     rPos (rAtom0 .tc21), rPos (rAtom0 .right21), rNeg (rAtom0 .lock22)}
    _ rfl hunf (by rw [hexpl]; simp) ?_ ?_ ?_
  · intro l hl
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_toList, Finset.mem_insert, Finset.mem_singleton] at hl ⊢
    tauto
  · intro l hl
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton] at hl ⊢
    tauto
  · refine .cons _ _ _ _ _ (.leaf _ _ rfl (Or.inl rfl)) ?_
    refine .cons _ _ _ _ _ (.leaf _ _ rfl (Or.inl rfl)) ?_
    refine .cons _ _ _ _ _ (.leaf _ _ rfl (Or.inl rfl)) ?_
    refine .cons _ _ _ _ _ (.leaf _ _ rfl (Or.inl rfl)) ?_
    refine .cons _ _ _ _ _ (.leaf _ _ rfl (Or.inl rfl)) ?_
    refine .cons _ _ _ _ _ (.leaf _ _ rfl (Or.inl rfl)) (.nil _)

private theorem railBranch2_validFrom (seen : List (GroundLit railSig)) :
    ∃ seen', ExplSubtree.ValidFrom railFaultyInterp railEnv railFaultyDefs
      (syntacticInterest railFaultyDefs) seen
      (.node (rNeg (rAtom1 .safe .rt2131))
        [ .node (rNeg (rAtom1 .unoccupied .rt2131))
            [ .node (rPos (rAtom1 .occupied .track1))
                [ .node (rNeg (rAtom0 .tc1)) [] ] ] ])
      seen' := by
  obtain ⟨φ₁, h₁, he₁⟩ := railExpl_not_safe_rt2131
  obtain ⟨φ₂, h₂, he₂⟩ := railExpl_not_unoccupied_rt2131
  obtain ⟨φ₃, h₃, he₃⟩ := railExpl_occupied_track1
  refine ⟨_, .expand seen _ _ φ₁ {rNeg (rAtom1 .unoccupied .rt2131)} _ rfl h₁
    (by rw [he₁]; simp) (by simp) (by simp)
    (.cons _ _ _ _ _
      (.expand _ _ _ φ₂ {rPos (rAtom1 .occupied .track1)} _ rfl h₂
        (by rw [he₂]; simp) (by simp) (by simp)
        (.cons _ _ _ _ _
          (.expand _ _ _ φ₃ {rNeg (rAtom0 .tc1)} _ rfl h₃
            (by rw [he₃]; simp) (by simp) (by simp)
            (.cons _ _ _ _ _ (.leaf _ _ rfl (Or.inl rfl)) (.nil _)))
          (.nil _)))
      (.nil _))⟩

/-- Validity of `railExplTree` (`Figure 2`, `main.tex:398-436`) under `syntacticInterest`. -/
theorem railExplTree_valid :
    ExplTree.Valid railFaultyInterp railEnv railFaultyDefs
      (syntacticInterest railFaultyDefs) railExplTree := by
  obtain ⟨φp, hp, hep⟩ := railExpl_proceed_si21
  obtain ⟨φr, hr, her⟩ := railExpl_not_red21
  obtain ⟨φs, hs, hes⟩ := railExpl_not_safe_rt2133
  obtain ⟨φk, hk, hek⟩ := railExpl_not_pointsok_rt2133
  obtain ⟨φl, hl, hel⟩ := railExpl_not_left_pt21
  have hb1 : ExplSubtree.ValidFrom railFaultyInterp railEnv railFaultyDefs
      (syntacticInterest railFaultyDefs) []
      (.node (rPos (rAtom1 .proceed .si21))
        [ .node (rPos (rAtom0 .green21))
            [ .node (rPos (rAtom0 .lock21)) []
            , .node (rNeg (rAtom0 .lock32)) []
            , .node (rNeg (rAtom0 .lock34)) []
            , .node (rPos (rAtom0 .tc21)) []
            , .node (rPos (rAtom0 .right21)) []
            , .node (rNeg (rAtom0 .lock22)) [] ]
        , .node (rNeg (rAtom0 .red21))
            [ .node (rPos (rAtom0 .green21)) [] ] ])
      (rNeg (rAtom0 .red21) :: rPos (rAtom0 .green21) :: [rPos (rAtom1 .proceed .si21)]) := by
    refine .expand [] _ _ φp {rPos (rAtom0 .green21), rNeg (rAtom0 .red21)} _ rfl hp
      (by rw [hep]; simp) ?_ ?_ ?_
    · intro l hl'
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_toList, Finset.mem_insert, Finset.mem_singleton] at hl' ⊢
      tauto
    · intro l hl'
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton] at hl' ⊢
      tauto
    · refine .cons _ _ _ _ _ (railGreen21Subtree_validFrom _) ?_
      refine .cons _ _ _ _ _
        (.expand _ _ _ φr {rPos (rAtom0 .green21)} _ rfl hr (by rw [her]; simp)
          (by simp) (by simp)
          (.cons _ _ _ _ _ (.leaf _ _ rfl (Or.inr (by simp))) (.nil _)))
        (.nil _)
  obtain ⟨seen2, hb2⟩ := railBranch2_validFrom
    (rNeg (rAtom0 .red21) :: rPos (rAtom0 .green21) :: [rPos (rAtom1 .proceed .si21)])
  have hb3 : ExplSubtree.ValidFrom railFaultyInterp railEnv railFaultyDefs
      (syntacticInterest railFaultyDefs) seen2
      (.node (rNeg (rAtom1 .safe .rt2133))
        [ .node (rNeg (rAtom1 .pointsok .rt2133))
            [ .node (rNeg (rAtom1 .left .pt21))
                [ .node (rNeg (rAtom0 .left21)) [] ] ] ])
      (rNeg (rAtom1 .left .pt21) :: rNeg (rAtom1 .pointsok .rt2133) ::
        rNeg (rAtom1 .safe .rt2133) :: seen2) :=
    .expand seen2 _ _ φs {rNeg (rAtom1 .pointsok .rt2133)} _ rfl hs
      (by rw [hes]; simp) (by simp) (by simp)
      (.cons _ _ _ _ _
        (.expand _ _ _ φk {rNeg (rAtom1 .left .pt21)} _ rfl hk
          (by rw [hek]; simp) (by simp) (by simp)
          (.cons _ _ _ _ _
            (.expand _ _ _ φl {rNeg (rAtom0 .left21)} _ rfl hl
              (by rw [hel]; simp) (by simp) (by simp)
              (.cons _ _ _ _ _ (.leaf _ _ rfl (Or.inl rfl)) (.nil _)))
            (.nil _)))
        (.nil _))
  refine ExplTree.Valid.mk
    {rPos (rAtom1 .proceed .si21), rNeg (rAtom1 .safe .rt2131), rNeg (rAtom1 .safe .rt2133)}
    (by dsimp only [railExplTree]; rw [railExpl_vc]; simp) ?_ ?_ _
    (.cons _ _ _ _ _ hb1 (.cons _ _ _ _ _ hb2 (.cons _ _ _ _ _ hb3 (.nil _))))
  · intro l hl'
    simp only [railExplTree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_toList, Finset.mem_insert, Finset.mem_singleton] at hl' ⊢
    tauto
  · intro l hl'
    simp only [railExplTree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_insert, Finset.mem_singleton] at hl' ⊢
    tauto

/-- Validity of `railExplTreeAlt` (`Figure 3`, `main.tex:471-508`) under `syntacticInterest`. -/
theorem railExplTreeAlt_valid :
    ExplTree.Valid railFaultyInterp railEnv railFaultyDefs
      (syntacticInterest railFaultyDefs) railExplTreeAlt := by
  obtain ⟨φp, hp, hep⟩ := railExpl_proceed_si21
  obtain ⟨φr, hr, her⟩ := railExpl_not_red21
  obtain ⟨φs, hs, hes⟩ := railExpl_not_safe_rt2133
  obtain ⟨φrl, hrl, herl⟩ := railExpl_not_routelocked_rt2133
  have hb1 : ExplSubtree.ValidFrom railFaultyInterp railEnv railFaultyDefs
      (syntacticInterest railFaultyDefs) []
      (.node (rPos (rAtom1 .proceed .si21))
        [ .node (rNeg (rAtom0 .red21))
            [ .node (rPos (rAtom0 .green21))
                [ .node (rPos (rAtom0 .lock21)) []
                , .node (rNeg (rAtom0 .lock32)) []
                , .node (rNeg (rAtom0 .lock34)) []
                , .node (rPos (rAtom0 .tc21)) []
                , .node (rPos (rAtom0 .right21)) []
                , .node (rNeg (rAtom0 .lock22)) [] ] ]
        , .node (rPos (rAtom0 .green21)) [] ])
      (rPos (rAtom0 .green21) :: rNeg (rAtom0 .red21) :: [rPos (rAtom1 .proceed .si21)]) := by
    refine .expand [] _ _ φp {rPos (rAtom0 .green21), rNeg (rAtom0 .red21)} _ rfl hp
      (by rw [hep]; simp) ?_ ?_ ?_
    · intro l hl'
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_toList, Finset.mem_insert, Finset.mem_singleton] at hl' ⊢
      tauto
    · intro l hl'
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton] at hl' ⊢
      tauto
    · refine .cons _ _ _ _ _
        (.expand _ _ _ φr {rPos (rAtom0 .green21)} _ rfl hr (by rw [her]; simp)
          (by simp) (by simp)
          (.cons _ _ _ _ _ (railGreen21Subtree_validFrom _) (.nil _)))
        ?_
      refine .cons _ _ _ _ _ (.leaf _ _ rfl (Or.inr (by simp))) (.nil _)
  obtain ⟨seen2, hb2⟩ := railBranch2_validFrom
    (rPos (rAtom0 .green21) :: rNeg (rAtom0 .red21) :: [rPos (rAtom1 .proceed .si21)])
  have hb3 : ExplSubtree.ValidFrom railFaultyInterp railEnv railFaultyDefs
      (syntacticInterest railFaultyDefs) seen2
      (.node (rNeg (rAtom1 .safe .rt2133))
        [ .node (rNeg (rAtom1 .routelocked .rt2133))
            [ .node (rNeg (rAtom0 .left21)) [] ] ])
      (rNeg (rAtom1 .routelocked .rt2133) :: rNeg (rAtom1 .safe .rt2133) :: seen2) :=
    .expand seen2 _ _ φs {rNeg (rAtom1 .routelocked .rt2133)} _ rfl hs
      (by rw [hes]; simp) (by simp) (by simp)
      (.cons _ _ _ _ _
        (.expand _ _ _ φrl {rNeg (rAtom0 .left21)} _ rfl hrl
          (by rw [herl]; simp) (by simp) (by simp)
          (.cons _ _ _ _ _ (.leaf _ _ rfl (Or.inl rfl)) (.nil _)))
        (.nil _))
  refine ExplTree.Valid.mk
    {rPos (rAtom1 .proceed .si21), rNeg (rAtom1 .safe .rt2131), rNeg (rAtom1 .safe .rt2133)}
    (by dsimp only [railExplTreeAlt]; rw [railExpl_vc]; simp) ?_ ?_ _
    (.cons _ _ _ _ _ hb1 (.cons _ _ _ _ _ hb2 (.cons _ _ _ _ _ hb3 (.nil _))))
  · intro l hl'
    simp only [railExplTreeAlt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_toList, Finset.mem_insert, Finset.mem_singleton] at hl' ⊢
    tauto
  · intro l hl'
    simp only [railExplTreeAlt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_insert, Finset.mem_singleton] at hl' ⊢
    tauto

/-- Section 6 provenance comparison on `¬unoccupied(rt2131)` (`main.tex:532`): given the
definitional equivalences for `unoccupied(rt2131)` and `safe(rt2131)`, the provenance algorithm
`Y` produces BOTH the definitional explanation `{¬∀ u. (partof(u, rt2131) → ¬occupied(u))}` and
the undirected backwards explanation
`{¬safe(rt2131), routelocked(rt2131), pointsok(rt2131), ¬inconflict(rt2131)}`. -/
theorem railProvenance_not_unoccupied_rt2131 :
    let L : PredLit railSig := PredLit.neg (rAtom1 .unoccupied .rt2131)
    let unoccRhs : Formula railSig RailVar :=
      .all .u .unit (.imp (rPred2 .partof (.var .u) (.const .rt2131))
        (.not (rPred1 .occupied (.var .u))))
    let unoccEq : Formula railSig RailVar :=
      .iff (rPred1 .unoccupied (.const .rt2131)) unoccRhs
    let safeEq : Formula railSig RailVar :=
      .iff (rPred1 .safe (.const .rt2131))
        (.and (rPred1 .routelocked (.const .rt2131))
          (.and (rPred1 .pointsok (.const .rt2131))
            (.and (rPred1 .unoccupied (.const .rt2131))
              (.not (rPred1 .inconflict (.const .rt2131))))))
    provenanceTheory railFaultyInterp railEnv L [unoccEq, safeEq] =
      { {.not unoccRhs}
      , { .not (rPred1 .safe (.const .rt2131))
        , rPred1 .routelocked (.const .rt2131)
        , rPred1 .pointsok (.const .rt2131)
        , .not (rPred1 .inconflict (.const .rt2131)) } } := by
  intro L unoccRhs unoccEq safeEq
  have h1 : provenancePos railFaultyInterp railEnv L unoccEq = {{.not unoccRhs}} := by
    change provenancePos railFaultyInterp railEnv L
      (.iff (rPred1 .unoccupied (.const .rt2131)) unoccRhs) = _
    rw [provenancePos_iff railFaultyInterp]
    simp only [provenanceAux_and_pos, flattenAnd_and, flattenAnd_imp, List.cons_append,
      List.nil_append, List.foldr_cons, List.foldr_nil]
    have ha : evalB (alternate railFaultyInterp L) railEnv
        (.imp (rPred1 .unoccupied (.const .rt2131)) unoccRhs) = false := rfl
    have hb : evalB (alternate railFaultyInterp L) railEnv
        (.imp unoccRhs (rPred1 .unoccupied (.const .rt2131))) = true := rfl
    simp only [ha, hb, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Finset.union_empty, provenanceAux_imp, rewriteStep_imp, provenanceAux_not, Bool.not_true]
    rw [provenanceNeg_and_false_true railFaultyInterp railEnv L
      (rPred1 .unoccupied (.const .rt2131)) (.not unoccRhs) rfl rfl rfl rfl]
    have hp : provenanceAux false railFaultyInterp railEnv L
        (rPred1 .unoccupied (.const .rt2131)) = {∅} := by
      change provenanceAux false railFaultyInterp railEnv L (.pred _ _) = _
      exact provenanceAux_pred _ _ _ _ _ _
    rw [hp, Finset.image_singleton]
    rfl
  have h2 : provenancePos railFaultyInterp railEnv L safeEq =
      {{ .not (rPred1 .safe (.const .rt2131))
       , rPred1 .routelocked (.const .rt2131)
       , rPred1 .pointsok (.const .rt2131)
       , .not (rPred1 .inconflict (.const .rt2131)) }} := by
    change provenancePos railFaultyInterp railEnv L (.iff _ _) = _
    rw [provenancePos_iff railFaultyInterp]
    simp only [provenanceAux_and_pos, flattenAnd_and, flattenAnd_imp, List.cons_append,
      List.nil_append, List.foldr_cons, List.foldr_nil]
    have ha : evalB (alternate railFaultyInterp L) railEnv
        (.imp (rPred1 .safe (.const .rt2131))
          (.and (rPred1 .routelocked (.const .rt2131))
            (.and (rPred1 .pointsok (.const .rt2131))
              (.and (rPred1 .unoccupied (.const .rt2131))
                (.not (rPred1 .inconflict (.const .rt2131))))))) = true := rfl
    have hb : evalB (alternate railFaultyInterp L) railEnv
        (.imp
          (.and (rPred1 .routelocked (.const .rt2131))
            (.and (rPred1 .pointsok (.const .rt2131))
              (.and (rPred1 .unoccupied (.const .rt2131))
                (.not (rPred1 .inconflict (.const .rt2131))))))
          (rPred1 .safe (.const .rt2131))) = false := rfl
    simp only [ha, hb, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      Finset.union_empty]
    simp only [provenanceAux_imp, rewriteStep_imp, provenanceAux_not, Bool.not_true,
      provenanceAux_and_neg]
    have hflat : flattenAnd (.and
        (.and (rPred1 .routelocked (.const .rt2131))
          (.and (rPred1 .pointsok (.const .rt2131))
            (.and (rPred1 .unoccupied (.const .rt2131))
              (.not (rPred1 .inconflict (.const .rt2131))))))
        (.not (rPred1 .safe (.const .rt2131)))) =
      [ rPred1 .routelocked (.const .rt2131)
      , rPred1 .pointsok (.const .rt2131)
      , rPred1 .unoccupied (.const .rt2131)
      , .not (rPred1 .inconflict (.const .rt2131))
      , .not (rPred1 .safe (.const .rt2131)) ] := rfl
    rw [hflat]
    have hm1 : evalB railFaultyInterp railEnv (rPred1 .routelocked (.const .rt2131)) = true := rfl
    have hm2 : evalB railFaultyInterp railEnv (rPred1 .pointsok (.const .rt2131)) = true := rfl
    have hm3 : evalB railFaultyInterp railEnv (rPred1 .unoccupied (.const .rt2131)) = false := rfl
    have hm4 : evalB railFaultyInterp railEnv (.not (rPred1 .inconflict (.const .rt2131))) =
        true := rfl
    have hm5 : evalB railFaultyInterp railEnv (.not (rPred1 .safe (.const .rt2131))) = true := rfl
    have hp3 : provenanceAux false railFaultyInterp railEnv L
        (rPred1 .unoccupied (.const .rt2131)) = {∅} := by
      change provenanceAux false railFaultyInterp railEnv L (.pred _ _) = _
      exact provenanceAux_pred _ _ _ _ _ _
    simp only [List.filter_cons, List.filter_nil, hm1, hm2, hm3, hm4, hm5, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_nil,
      hp3, finsetUnionProd_singleton_singleton, Finset.image_singleton,
      Finset.union_empty, List.toFinset_cons, List.toFinset_nil]
    congr 1; ext φ
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]; tauto
  have halt1 : evalB (alternate railFaultyInterp L) railEnv unoccEq = false := rfl
  have halt2 : evalB (alternate railFaultyInterp L) railEnv safeEq = false := rfl
  simp only [provenanceTheory_cons, provenanceTheory_nil, halt1, halt2, Bool.not_false,
    ↓reduceIte, Finset.union_empty, h1, h2, Finset.singleton_union]

/-- Section 6 provenance comparison on the mutual-exclusion axiom (`main.tex:358, 534`):
from `¬(left21 ∧ right21)`, `Y` explains `¬left21` directly by `{right21}`. -/
theorem railProvenance_not_left21_and :
    provenancePos railFaultyInterp railEnv (PredLit.neg (rAtom0 .left21)) railAxPt21 =
      {{rProp .right21}} := by
  change provenancePos railFaultyInterp railEnv (PredLit.neg (rAtom0 .left21))
    (.not (.and (rProp .left21) (rProp .right21))) = _
  rw [provenancePos_not railFaultyInterp]
  change provenanceAux false railFaultyInterp _ _ _ = _
  rw [provenanceNeg_and_false_true railFaultyInterp railEnv (PredLit.neg (rAtom0 .left21))
    (rProp .left21) (rProp .right21) rfl rfl rfl rfl]
  have hp : provenanceAux false railFaultyInterp railEnv (PredLit.neg (rAtom0 .left21))
      (rProp .left21) = {∅} := by
    change provenanceAux false railFaultyInterp railEnv _ (.pred _ _) = _
    exact provenanceAux_pred _ _ _ _ _ _
  rw [hp, Finset.image_singleton]
  rfl

/-- Section 6 provenance comparison on the disjunctive form `¬left21 ∨ ¬right21` (`main.tex:534`):
rewriting `∨` via `rewriteStep` yields `{{¬¬right21}}`, which is logically equivalent to
`{right21}` and is a valid provenance for `¬left21`. -/
theorem railProvenance_not_left21_or :
    provenancePos railFaultyInterp railEnv (PredLit.neg (rAtom0 .left21))
      (.or (.not (rProp .left21)) (.not (rProp .right21))) =
      {{.not (.not (rProp .right21))}} := by
  rw [provenancePos_or_binary railFaultyInterp _ _ _ _ rfl rfl]
  change provenanceAux false railFaultyInterp _ _ _ = _
  rw [provenanceNeg_and_false_true railFaultyInterp railEnv (PredLit.neg (rAtom0 .left21))
    (.not (.not (rProp .left21))) (.not (.not (rProp .right21))) rfl rfl rfl rfl]
  simp only [provenanceAux_not, Bool.not_false, Bool.not_true]
  have hp : provenanceAux false railFaultyInterp railEnv (PredLit.neg (rAtom0 .left21))
      (rProp .left21) = {∅} := by
    change provenanceAux false railFaultyInterp railEnv _ (.pred _ _) = _
    exact provenanceAux_pred _ _ _ _ _ _
  rw [hp, Finset.image_singleton]
  rfl

end Papers.arxiv_2603_21788
