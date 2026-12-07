module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Bolotov, "On the Expressive Power
   of the Normal Form for Branching-Time Temporal Logics", arXiv:2204.06736,
   https://arxiv.org/abs/2204.06736, DOI: https://doi.org/10.4204/EPTCS.358.19. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06736.TableauDefs

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Tableau Decidability for BNF (Theorem 2) and Definition 11 Counterexample

Formalizes Theorem 2 (`emerson-tableau-decidability`) and the Definition 11 counterexample from
Section 6 (`snf-buchi`) of Alexander Bolotov,
"On the Expressive Power of the Normal Form for Branching-Time Temporal Logics"
(`arXiv:2204.06736`, `main.tex:1019-1055`).

## Main definitions

- `LiteralCyclicAFSubgraph`: literal (unrestricted, possibly cyclic) finite-subgraph condition of
  Definition 11 (`main.tex:1025-1028`).

## Main results

- `emerson_tableau_decidability` (Theorem 2, `emerson-tableau-decidability`,
  `main.tex:1051-1054`): for any finite BNF clause set `C`, its reduced tableau is empty if and
  only if `C` is unsatisfiable.
- `counterexample_cyclic_subgraph_vacuous`: disproof witness showing that omitting acyclicity
  from the finite-subgraph condition for `A ◇ l` in literal Definition 11 (`main.tex:1025-1028`)
  makes every `A ◇ l` vacuously pseudo-fulfilled on a cyclic subgraph with no terminal nodes.
-/

public section

namespace Papers.arxiv_2204_06736

open Cslib

universe u v

/-! ### Purely Propositional Helper Predicate -/

/-- Purely propositional formulas (containing no `start` or temporal/path operators). -/
private def IsPropositional {PropVar : Type u} {Idx : Type v} : Formula PropVar Idx → Prop
  | .tt => True
  | .ff => True
  | .atom _ => True
  | .neg φ => IsPropositional φ
  | .and φ ψ => IsPropositional φ ∧ IsPropositional ψ
  | .or φ ψ => IsPropositional φ ∧ IsPropositional ψ
  | .imp φ ψ => IsPropositional φ ∧ IsPropositional ψ
  | _ => False

private lemma literal_isPropositional {PropVar : Type u} {Idx : Type v}
    (l : Literal PropVar) : IsPropositional (l.toFormula (Idx := Idx)) := by
  cases l <;> trivial

private lemma conjLiterals_isPropositional {PropVar : Type u} {Idx : Type v}
    (ls : List (Literal PropVar)) : IsPropositional (conjLiterals (Idx := Idx) ls) := by
  induction ls with
  | nil => trivial
  | cons l ls ih => exact ⟨literal_isPropositional l, ih⟩

private lemma disjLiterals_isPropositional {PropVar : Type u} {Idx : Type v}
    (ls : List (Literal PropVar)) : IsPropositional (disjLiterals (Idx := Idx) ls) := by
  induction ls with
  | nil => trivial
  | cons l ls ih => exact ⟨literal_isPropositional l, ih⟩

private lemma initConj_isPropositional {PropVar : Type u} {Idx : Type v}
    (C : List (BNFClause PropVar Idx)) : IsPropositional (initConj C) := by
  induction C with
  | nil => trivial
  | cons c cs ih =>
    cases c with
    | init rhs => exact ⟨disjLiterals_isPropositional rhs, ih⟩
    | aStep _ _ | eStep _ _ _ | aSometime _ _ | eSometime _ _ _ => exact ih

/-! ### Soundness Direction (`Satisfiable C → (reducedTableau ...).Nonempty`) -/

/-- Soundness direction: if a clause set `C` is satisfiable, its reduced tableau is nonempty. -/
private lemma reducedTableau_nonempty_of_satisfiable {PropVar : Type u} {Idx : Type v}
    [Nonempty Idx] (C : List (BNFClause PropVar Idx)) (hsat : Satisfiable C) :
    (reducedTableau (bnfInitGlobalFormula C)).Nonempty := by
  classical
  rcases (satisfiable_iff C).1 hsat with ⟨M, hM⟩
  let φ₀ := bnfInitGlobalFormula C
  have hroot_sat : M.Sat M.root φ₀ := (M.satisfiesBNF_iff_init_and_ag_global C).1 hM
  let nodeOf : M.State → TableauNode φ₀ := fun x ↦ {
    formulas := { ψ ∈ gfl φ₀ | M.Sat x ψ }
    subset_gfl := fun _ h ↦ h.1
    tt_mem := fun htt ↦ ⟨htt, by simp⟩
    ff_notMem := fun hff ↦ by simpa using hff.2
    neg_iff := fun A hA ↦ by
      have hsub : A ∈ gfl φ₀ := gfl_neg_elim hA
      constructor
      · rintro ⟨_, hsatA⟩ ⟨_, hA'⟩
        exact (M.sat_neg x A).1 hsatA hA'
      · intro hnot
        refine ⟨hA, (M.sat_neg x A).2 fun hA' ↦ hnot ⟨hsub, hA'⟩⟩
    and_iff := fun A B hAB ↦ by
      have hA : A ∈ gfl φ₀ := gfl_and_left hAB
      have hB : B ∈ gfl φ₀ := gfl_and_right hAB
      constructor
      · rintro ⟨_, h⟩
        rcases (M.sat_and_iff x A B).1 h with ⟨h1, h2⟩
        exact ⟨⟨hA, h1⟩, ⟨hB, h2⟩⟩
      · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
        exact ⟨hAB, (M.sat_and_iff x A B).2 ⟨h1, h2⟩⟩
    or_iff := fun A B hAB ↦ by
      have hA : A ∈ gfl φ₀ := gfl_or_left hAB
      have hB : B ∈ gfl φ₀ := gfl_or_right hAB
      constructor
      · rintro ⟨_, h⟩
        rcases (M.sat_or_iff x A B).1 h with h1 | h2
        · exact Or.inl ⟨hA, h1⟩
        · exact Or.inr ⟨hB, h2⟩
      · rintro (⟨_, h1⟩ | ⟨_, h2⟩)
        · exact ⟨hAB, (M.sat_or_iff x A B).2 (Or.inl h1)⟩
        · exact ⟨hAB, (M.sat_or_iff x A B).2 (Or.inr h2)⟩
    imp_iff := fun A B hAB ↦ by
      have hA : A ∈ gfl φ₀ := gfl_imp_left hAB
      have hB : B ∈ gfl φ₀ := gfl_imp_right hAB
      constructor
      · rintro ⟨_, h⟩ ⟨_, h1⟩
        exact ⟨hB, (M.sat_imp_iff x A B).1 h h1⟩
      · intro h
        exact ⟨hAB, (M.sat_imp_iff x A B).2 fun h1 ↦ (h ⟨hA, h1⟩).2⟩
    ag_elim := fun A hA ↦ by
      have hsub : A ∈ gfl φ₀ := gfl_ag_elim hA.1
      have hax : .ax (.ag A) ∈ gfl φ₀ := gfl_ag hA.1
      rcases (M.sat_ag_iff x A).1 hA.2 with ⟨h1, h2⟩
      exact ⟨⟨hsub, h1⟩, ⟨hax, h2⟩⟩
    af_elim := fun A hA ↦ by
      have hsub : A ∈ gfl φ₀ := gfl_af_elim hA.1
      have hax : .ax (.af A) ∈ gfl φ₀ := gfl_af hA.1
      rcases (M.sat_af_iff x A).1 hA.2 with h1 | h2
      · exact Or.inl ⟨hsub, h1⟩
      · exact Or.inr ⟨hax, h2⟩
    ef_elim := fun i A hA ↦ by
      have hsub : A ∈ gfl φ₀ := gfl_ef_elim hA.1
      have hex : .ex i (.ef i A) ∈ gfl φ₀ := gfl_ef hA.1
      rcases (M.sat_ef_iff x i A).1 hA.2 with h1 | h2
      · exact Or.inl ⟨hsub, h1⟩
      · exact Or.inr ⟨hex, h2⟩
  }
  have hedge : ∀ (x : M.State) (ind : Idx),
      TableauEdge ind (nodeOf x) (nodeOf (M.succ ind x)) := by
    intro x ind
    refine tableauEdge_iff.2 ⟨fun B hB ↦ ?_, fun C hC ↦ ?_⟩
    · exact ⟨gfl_ax_elim hB.1, (M.sat_ax_iff x B).1 hB.2 ind⟩
    · exact ⟨gfl_ex_elim hC.1, (M.sat_ex x ind C).1 hC.2⟩
  let W : Set (TableauNode φ₀) := Set.range nodeOf
  have hW_post : W ≤ (tableauSurvivalOp φ₀) W := by
    rintro _ ⟨x, rfl⟩
    refine mem_tableauSurvivalOp_iff.2
      ⟨⟨x, rfl⟩, fun ind ↦ ⟨nodeOf (M.succ ind x), ⟨_, rfl⟩, hedge x ind⟩,
      fun B hB ↦ ?_, fun ind B hB ↦ ?_⟩
    · by_contra hnot
      have hstep_bad : ∀ y : M.State, ¬ IsAFPseudoFulfilled W B (nodeOf y) →
          ∃ ind : Idx, ¬ IsAFPseudoFulfilled W B (nodeOf (M.succ ind y)) := by
        intro y hy
        by_contra hall
        push Not at hall
        have hfin : (Set.range (fun ind : Idx ↦ nodeOf (M.succ ind y))).Finite := Set.toFinite _
        let rankOf : TableauNode φ₀ → ℕ := fun t ↦
          if ht : IsAFPseudoFulfilled W B t then Nat.find (isAFPseudoFulfilled_iff.1 ht) else 0
        let K : ℕ := hfin.toFinset.sup rankOf
        have hbound : ∀ ind : Idx, IsAFPseudoFulfilledIn W B K (nodeOf (M.succ ind y)) := by
          intro ind
          have hmem : nodeOf (M.succ ind y) ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨ind, rfl⟩
          have hle : rankOf (nodeOf (M.succ ind y)) ≤ K := Finset.le_sup (f := rankOf) hmem
          have hpf : IsAFPseudoFulfilled W B (nodeOf (M.succ ind y)) := hall ind
          have hspec : IsAFPseudoFulfilledIn W B
              (Nat.find (isAFPseudoFulfilled_iff.1 hpf)) (nodeOf (M.succ ind y)) :=
            Nat.find_spec (isAFPseudoFulfilled_iff.1 hpf)
          have hreq : rankOf (nodeOf (M.succ ind y)) =
              Nat.find (isAFPseudoFulfilled_iff.1 hpf) := by
            simp only [rankOf, hpf, ↓reduceDIte]
          rw [hreq] at hle
          have hmono : ∀ {a b : ℕ} {t : TableauNode φ₀}, a ≤ b →
              IsAFPseudoFulfilledIn W B a t → IsAFPseudoFulfilledIn W B b t := by
            intro a b t hab ha
            induction hab with
            | refl => exact ha
            | step _ ih => exact isAFPseudoFulfilledIn_succ_iff.2 (Or.inl ih)
          exact hmono hle hspec
        exact hy (isAFPseudoFulfilled_iff.2 ⟨K + 1,
          isAFPseudoFulfilledIn_succ_iff.2 (Or.inr ⟨⟨y, rfl⟩,
            fun ind ↦ ⟨nodeOf (M.succ ind y), hedge y ind, hbound ind⟩⟩)⟩)
      let badNext : M.State → M.State := fun y ↦
        if hy : ¬ IsAFPseudoFulfilled W B (nodeOf y) then
          M.succ (Classical.choose (hstep_bad y hy)) y
        else
          M.succ (Classical.arbitrary Idx) y
      let π : ωSequence M.State :=
        fun n : ℕ ↦ Nat.rec (motive := fun _ ↦ M.State) x (fun _ y ↦ badNext y) n
      have hbad : ∀ n, ¬ IsAFPseudoFulfilled W B (nodeOf (π n)) := by
        intro n
        induction n with
        | zero => exact hnot
        | succ n ih =>
          change ¬ IsAFPseudoFulfilled W B (nodeOf (badNext (π n)))
          dsimp only [badNext]
          simp only [ih]
          exact Classical.choose_spec (hstep_bad (π n) ih)
      have hπ : M.IsPathFrom x π := by
        rw [M.isPathFrom_iff]
        refine ⟨rfl, fun n ↦ ?_⟩
        rw [M.step_iff]
        change ∃ ind : Idx, M.succ ind (π n) = badNext (π n)
        dsimp only [badNext]
        simp only [hbad n]
        exact ⟨Classical.choose (hstep_bad (π n) (hbad n)), rfl⟩
      rcases (M.sat_af_def_iff x B).1 hB.2 π hπ with ⟨n, hn⟩
      have hsubB : B ∈ gfl φ₀ := gfl_af_elim hB.1
      exact hbad n (isAFPseudoFulfilled_iff.2 ⟨0,
        isAFPseudoFulfilledIn_zero_iff.2 ⟨⟨π n, rfl⟩, ⟨hsubB, hn⟩⟩⟩)
    · rcases (M.sat_ef_def_iff x ind B).1 hB.2 with ⟨n, hn⟩
      have hsubB : B ∈ gfl φ₀ := gfl_ef_elim hB.1
      have hpath_pf : ∀ k (y : M.State), M.Sat (M.indPath ind y k) B →
          IsEFPseudoFulfilledIn W ind B k (nodeOf y) := by
        intro k
        induction k with
        | zero =>
          intro y hy
          rw [M.indPath_apply] at hy
          exact isEFPseudoFulfilledIn_zero_iff.2 ⟨⟨y, rfl⟩, ⟨hsubB, hy⟩⟩
        | succ k ih =>
          intro y hy
          refine isEFPseudoFulfilledIn_succ_iff.2
            (Or.inr ⟨⟨y, rfl⟩, nodeOf (M.succ ind y), hedge y ind, ih (M.succ ind y) ?_⟩)
          rw [M.indPath_apply] at hy ⊢
          rwa [Function.iterate_succ_apply] at hy
      exact isEFPseudoFulfilled_iff.2 ⟨n, hpath_pf n x hn⟩
  have hW_le : W ⊆ reducedTableauCore φ₀ := subset_reducedTableauCore_of_postfixed hW_post
  have hs₀_core : nodeOf M.root ∈ reducedTableauCore φ₀ := hW_le ⟨M.root, rfl⟩
  have hs₀_init : nodeOf M.root ∈ reducedTableauInit φ₀ :=
    mem_reducedTableauInit_iff.2 ⟨hs₀_core, mem_gfl_self φ₀, hroot_sat⟩
  exact ⟨nodeOf M.root, mem_reducedTableau_of_init hs₀_init⟩

/-! ### Completeness Direction (Emerson–Halpern Round-Robin Model Construction) -/

/-- Completeness direction: if the reduced tableau of `bnfInitGlobalFormula C` is nonempty,
then `C` is satisfiable (Emerson–Halpern round-robin model construction). -/
private lemma satisfiable_of_reducedTableau_nonempty {PropVar : Type u} {Idx : Type v}
    [Nonempty Idx] (C : List (BNFClause PropVar Idx))
    (hne : (reducedTableau (bnfInitGlobalFormula C)).Nonempty) :
    Satisfiable C := by
  classical
  let φ₀ := bnfInitGlobalFormula C
  rcases hne with ⟨_, hmem⟩
  rcases (mem_reducedTableau_iff.1 hmem).2 with ⟨s₀, hs₀_init, _⟩
  let R := { s : TableauNode φ₀ // s ∈ reducedTableauCore φ₀ }
  let r₀ : R := ⟨s₀, (mem_reducedTableauInit_iff.1 hs₀_init).1⟩
  let evens : List (Formula PropVar Idx) :=
    (gflList φ₀).filter fun ψ ↦
      match ψ with
      | .af _ => true
      | .ef _ _ => true
      | _ => false
  let Mlen : ℕ := evens.length + 1
  have hMlen_pos : 0 < Mlen := Nat.succ_pos _
  let adv (j : Fin Mlen) : Fin Mlen := ⟨(j.1 + 1) % Mlen, Nat.mod_lt _ hMlen_pos⟩
  have hadv_ne : 1 < Mlen → ∀ j : Fin Mlen, adv j ≠ j := by
    intro hgt j heq
    have hval : (j.1 + 1) % Mlen = j.1 := congrArg Fin.val heq
    have hlt := j.2
    by_cases hlast : j.1 + 1 < Mlen
    · rw [Nat.mod_eq_of_lt hlast] at hval
      omega
    · have hEq : j.1 + 1 = Mlen := by omega
      rw [hEq, Nat.mod_self] at hval
      omega
  let dfltSucc (u : R) (ind : Idx) : R :=
    let h := (mem_reducedTableauCore_iff u.2).1 ind
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hdfltEdge : ∀ u ind, TableauEdge ind u.1 (dfltSucc u ind).1 :=
    fun u ind ↦ (Classical.choose_spec ((mem_reducedTableauCore_iff u.2).1 ind)).2
  let afRank (u : R) (B : Formula PropVar Idx)
      (hpf : IsAFPseudoFulfilled (reducedTableauCore φ₀) B u.1) : ℕ :=
    Nat.find (isAFPseudoFulfilled_iff.1 hpf)
  have hafRank_congr : ∀ {B : Formula PropVar Idx} {r₁ r₂ : R} (heq : r₁ = r₂)
      (h₁ : IsAFPseudoFulfilled (reducedTableauCore φ₀) B r₁.1)
      (h₂ : IsAFPseudoFulfilled (reducedTableauCore φ₀) B r₂.1),
      afRank r₁ B h₁ = afRank r₂ B h₂ := by
    rintro B r₁ _ rfl h₁ h₂
    rfl
  let efRank (u : R) (f : Idx) (B : Formula PropVar Idx)
      (hpf : IsEFPseudoFulfilled (reducedTableauCore φ₀) f B u.1) : ℕ :=
    Nat.find (isEFPseudoFulfilled_iff.1 hpf)
  have hefRank_congr : ∀ {f : Idx} {B : Formula PropVar Idx} {r₁ r₂ : R} (heq : r₁ = r₂)
      (h₁ : IsEFPseudoFulfilled (reducedTableauCore φ₀) f B r₁.1)
      (h₂ : IsEFPseudoFulfilled (reducedTableauCore φ₀) f B r₂.1),
      efRank r₁ f B h₁ = efRank r₂ f B h₂ := by
    rintro f B r₁ _ rfl h₁ h₂
    rfl
  have haf_step : ∀ (u : R) (B : Formula PropVar Idx)
      (hpf : IsAFPseudoFulfilled (reducedTableauCore φ₀) B u.1) (hnotB : B ∉ u.1.formulas)
      (ind : Idx),
      ∃ v : R, TableauEdge ind u.1 v.1 ∧
        ∃ hpf' : IsAFPseudoFulfilled (reducedTableauCore φ₀) B v.1,
          afRank v B hpf' < afRank u B hpf := by
    intro u B hpf hnotB ind
    have hspec := Nat.find_spec (isAFPseudoFulfilled_iff.1 hpf)
    cases hfind : afRank u B hpf with
    | zero =>
      change Nat.find (isAFPseudoFulfilled_iff.1 hpf) = 0 at hfind
      rw [hfind] at hspec
      exact False.elim (hnotB (isAFPseudoFulfilledIn_zero_iff.1 hspec).2)
    | succ k =>
      change Nat.find (isAFPseudoFulfilled_iff.1 hpf) = k + 1 at hfind
      rw [hfind] at hspec
      rcases isAFPseudoFulfilledIn_succ_iff.1 hspec with hk | ⟨_, hsucc⟩
      · exact False.elim (Nat.find_min (isAFPseudoFulfilled_iff.1 hpf) (by omega) hk)
      · rcases hsucc ind with ⟨t, hedge, ht⟩
        have htcore : t ∈ reducedTableauCore φ₀ := isAFPseudoFulfilledIn_mem ht
        have hpf' : IsAFPseudoFulfilled (reducedTableauCore φ₀) B t :=
          isAFPseudoFulfilled_iff.2 ⟨k, ht⟩
        refine ⟨⟨t, htcore⟩, hedge, hpf', ?_⟩
        exact lt_of_le_of_lt
          (Nat.find_min' (isAFPseudoFulfilled_iff.1 hpf') ht) (Nat.lt_succ_self k)
  have hef_step : ∀ (u : R) (f : Idx) (B : Formula PropVar Idx)
      (hpf : IsEFPseudoFulfilled (reducedTableauCore φ₀) f B u.1) (hnotB : B ∉ u.1.formulas),
      ∃ v : R, TableauEdge f u.1 v.1 ∧
        ∃ hpf' : IsEFPseudoFulfilled (reducedTableauCore φ₀) f B v.1,
          efRank v f B hpf' < efRank u f B hpf := by
    intro u f B hpf hnotB
    have hspec := Nat.find_spec (isEFPseudoFulfilled_iff.1 hpf)
    cases hfind : efRank u f B hpf with
    | zero =>
      change Nat.find (isEFPseudoFulfilled_iff.1 hpf) = 0 at hfind
      rw [hfind] at hspec
      exact False.elim (hnotB (isEFPseudoFulfilledIn_zero_iff.1 hspec).2)
    | succ k =>
      change Nat.find (isEFPseudoFulfilled_iff.1 hpf) = k + 1 at hfind
      rw [hfind] at hspec
      rcases isEFPseudoFulfilledIn_succ_iff.1 hspec with hk | ⟨_, t, hedge, ht⟩
      · exact False.elim (Nat.find_min (isEFPseudoFulfilled_iff.1 hpf) (by omega) hk)
      · have htcore : t ∈ reducedTableauCore φ₀ := isEFPseudoFulfilledIn_mem ht
        have hpf' : IsEFPseudoFulfilled (reducedTableauCore φ₀) f B t :=
          isEFPseudoFulfilled_iff.2 ⟨k, ht⟩
        refine ⟨⟨t, htcore⟩, hedge, hpf', ?_⟩
        exact lt_of_le_of_lt
          (Nat.find_min' (isEFPseudoFulfilled_iff.1 hpf') ht) (Nat.lt_succ_self k)
  let stepPair (ind : Idx) (st : R × Fin Mlen) : R × Fin Mlen :=
    let u := st.1
    let j := st.2
    if hj : j.1 < evens.length then
      match evens[j.1] with
      | .af B =>
        if hmem : .af B ∈ u.1.formulas then
          if hB : B ∈ u.1.formulas then
            (dfltSucc u ind, adv j)
          else
            let hpf := (mem_reducedTableauCore_iff u.2).2.1 B hmem
            (Classical.choose (haf_step u B hpf hB ind), j)
        else
          (dfltSucc u ind, adv j)
      | .ef f B =>
        if hmem : .ef f B ∈ u.1.formulas then
          if hB : B ∈ u.1.formulas then
            (dfltSucc u ind, adv j)
          else if hf : ind = f then
            let hpf := (mem_reducedTableauCore_iff u.2).2.2 f B hmem
            (Classical.choose (hef_step u f B hpf hB), j)
          else
            (dfltSucc u ind, adv j)
        else
          (dfltSucc u ind, adv j)
      | _ => (dfltSucc u ind, adv j)
    else
      (dfltSucc u ind, adv j)
  have hstep_edge : ∀ ind st, TableauEdge ind st.1.1 (stepPair ind st).1.1 := by
    intro ind ⟨u, j⟩
    dsimp only [stepPair]
    split_ifs with hj
    · cases hget : evens[j.1] with
      | af B =>
        dsimp only
        split_ifs with hmem hB
        · exact hdfltEdge u ind
        · exact (Classical.choose_spec
            (haf_step u B ((mem_reducedTableauCore_iff u.2).2.1 B hmem) hB ind)).1
        · exact hdfltEdge u ind
      | ef f B =>
        dsimp only
        split_ifs with hmem hB hf
        · exact hdfltEdge u ind
        · subst hf
          exact (Classical.choose_spec
            (hef_step u ind B ((mem_reducedTableauCore_iff u.2).2.2 ind B hmem) hB)).1
        · exact hdfltEdge u ind
        · exact hdfltEdge u ind
      | tt | ff | start | atom _ | neg _ | and _ _ | or _ _ | imp _ _ | ax _ | ex _ _ | ag _ =>
        exact hdfltEdge u ind
    · exact hdfltEdge u ind
  have hstep_slot : ∀ ind st, (stepPair ind st).2 = st.2 ∨ (stepPair ind st).2 = adv st.2 := by
    intro ind ⟨u, j⟩
    dsimp only [stepPair]
    split_ifs with hj
    · cases evens[j.1] <;> dsimp only <;> (try split_ifs) <;> simp
    · exact Or.inr rfl
  let pairAt : List Idx → R × Fin Mlen :=
    List.foldl (fun st ind ↦ stepPair ind st) (r₀, ⟨0, hMlen_pos⟩)
  have pairAt_append : ∀ w ind, pairAt (w ++ [ind]) = stepPair ind (pairAt w) := by
    intro w ind
    simp [pairAt, List.foldl_append]
  let nodeAt (w : List Idx) : TableauNode φ₀ := (pairAt w).1.1
  let M : IndexedModel.{u, v, v} PropVar Idx := {
    State := List Idx
    root := []
    succ := fun ind w ↦ w ++ [ind]
    val := fun w ↦ { p | .atom p ∈ (nodeAt w).formulas }
    noPredRoot := fun _ _ h ↦ by simp at h
  }
  have hM_edge : ∀ w ind, TableauEdge ind (nodeAt w) (nodeAt (w ++ [ind])) := by
    intro w ind
    change TableauEdge ind (pairAt w).1.1 (pairAt (w ++ [ind])).1.1
    rw [pairAt_append]
    exact hstep_edge ind (pairAt w)
  have no_strict_desc : ∀ (f : ℕ → ℕ), ¬ (∀ k, f (k + 1) < f k) := by
    intro f hdesc
    have hle : ∀ k, f k + k ≤ f 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk := hdesc k
        omega
    have hbad := hle (f 0 + 1)
    omega
  have h_advances : 1 < Mlen →
      ∀ (π : ωSequence (List Idx)), (∀ n, ∃ ind, π (n + 1) = π n ++ [ind]) →
      ∀ N : ℕ, ∃ n ≥ N, (pairAt (π (n + 1))).2 = adv (pairAt (π n)).2 := by
    intro hMgt π hπ N
    by_contra hno
    push Not at hno
    let j₀ := (pairAt (π N)).2
    have hstay : ∀ k, (pairAt (π (N + k))).2 = j₀ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rcases hπ (N + k) with ⟨ind, hind⟩
        have hne := hno (N + k) (Nat.le_add_right N k)
        have hopt := hstep_slot ind (pairAt (π (N + k)))
        rw [← pairAt_append, ← hind] at hopt
        rw [← Nat.add_assoc]
        rcases hopt with hsame | hadv
        · exact hsame.trans ih
        · exact False.elim (hne hadv)
    have hstay_step : ∀ k (ind : Idx), π (N + k + 1) = π (N + k) ++ [ind] →
        (stepPair ind (pairAt (π (N + k)))).2 ≠ adv j₀ := by
      intro k ind hind
      rw [← pairAt_append, ← hind, Nat.add_assoc, hstay (k + 1)]
      exact (hadv_ne hMgt j₀).symm
    by_cases hj : j₀.1 < evens.length
    · cases hget : evens[j₀.1] with
      | af B =>
        have hstep_info : ∀ k, ∃ (hmem : .af B ∈ (pairAt (π (N + k))).1.1.formulas),
            B ∉ (pairAt (π (N + k))).1.1.formulas ∧
            ∃ (hpf' : IsAFPseudoFulfilled (reducedTableauCore φ₀) B
                (pairAt (π (N + (k + 1)))).1.1),
              afRank (pairAt (π (N + (k + 1)))).1 B hpf' <
                afRank (pairAt (π (N + k))).1 B
                  ((mem_reducedTableauCore_iff (pairAt (π (N + k))).1.2).2.1 B hmem) := by
          intro k
          rcases hπ (N + k) with ⟨ind, hind⟩
          have hst := hstay_step k ind hind
          have hpair : pairAt (π (N + (k + 1))) = stepPair ind (pairAt (π (N + k))) := by
            rw [← Nat.add_assoc, hind, pairAt_append]
          have hj_eq : (pairAt (π (N + k))).2 = j₀ := hstay k
          dsimp only [stepPair] at hst hpair
          rw [hj_eq] at hst hpair
          simp only [hj, ↓reduceDIte, hget] at hst hpair
          by_cases hmem : .af B ∈ (pairAt (π (N + k))).1.1.formulas
          · simp only [hmem, ↓reduceDIte] at hst hpair
            by_cases hB : B ∈ (pairAt (π (N + k))).1.1.formulas
            · simp only [hB, ↓reduceDIte] at hst
              exact False.elim (hst rfl)
            · simp only [hB, ↓reduceDIte] at hpair
              refine ⟨hmem, hB, ?_⟩
              have hspec := Classical.choose_spec
                (haf_step (pairAt (π (N + k))).1 B
                  ((mem_reducedTableauCore_iff (pairAt (π (N + k))).1.2).2.1 B hmem) hB ind)
              have h1eq : (pairAt (π (N + (k + 1)))).1 =
                  Classical.choose (haf_step (pairAt (π (N + k))).1 B
                    ((mem_reducedTableauCore_iff (pairAt (π (N + k))).1.2).2.1 B hmem) hB ind) :=
                congrArg Prod.fst hpair
              rcases hspec.2 with ⟨hpf', hlt⟩
              have hpf1 : IsAFPseudoFulfilled (reducedTableauCore φ₀) B
                  (pairAt (π (N + (k + 1)))).1.1 := h1eq.symm ▸ hpf'
              refine ⟨hpf1, ?_⟩
              rwa [hafRank_congr h1eq hpf1 hpf']
          · simp only [hmem, ↓reduceDIte] at hst
            exact False.elim (hst rfl)
        let rk : ℕ → ℕ := fun k ↦
          afRank (pairAt (π (N + k))).1 B
            ((mem_reducedTableauCore_iff (pairAt (π (N + k))).1.2).2.1 B (hstep_info k).1)
        refine no_strict_desc rk fun k ↦ ?_
        rcases (hstep_info k).2.2 with ⟨hpf', hlt⟩
        exact hlt
      | ef f B =>
        have hstep_info : ∀ k, ∃ (hmem : .ef f B ∈ (pairAt (π (N + k))).1.1.formulas),
            B ∉ (pairAt (π (N + k))).1.1.formulas ∧
            ∃ (hpf' : IsEFPseudoFulfilled (reducedTableauCore φ₀) f B
                (pairAt (π (N + (k + 1)))).1.1),
              efRank (pairAt (π (N + (k + 1)))).1 f B hpf' <
                efRank (pairAt (π (N + k))).1 f B
                  ((mem_reducedTableauCore_iff (pairAt (π (N + k))).1.2).2.2 f B hmem) := by
          intro k
          rcases hπ (N + k) with ⟨ind, hind⟩
          have hst := hstay_step k ind hind
          have hpair : pairAt (π (N + (k + 1))) = stepPair ind (pairAt (π (N + k))) := by
            rw [← Nat.add_assoc, hind, pairAt_append]
          have hj_eq : (pairAt (π (N + k))).2 = j₀ := hstay k
          dsimp only [stepPair] at hst hpair
          rw [hj_eq] at hst hpair
          simp only [hj, ↓reduceDIte, hget] at hst hpair
          by_cases hmem : .ef f B ∈ (pairAt (π (N + k))).1.1.formulas
          · simp only [hmem, ↓reduceDIte] at hst hpair
            by_cases hB : B ∈ (pairAt (π (N + k))).1.1.formulas
            · simp only [hB, ↓reduceDIte] at hst
              exact False.elim (hst rfl)
            · simp only [hB, ↓reduceDIte] at hst hpair
              by_cases hf : ind = f
              · simp only [hf, ↓reduceDIte] at hpair
                refine ⟨hmem, hB, ?_⟩
                have hspec := Classical.choose_spec
                  (hef_step (pairAt (π (N + k))).1 f B
                    ((mem_reducedTableauCore_iff (pairAt (π (N + k))).1.2).2.2 f B hmem) hB)
                have h1eq : (pairAt (π (N + (k + 1)))).1 =
                    Classical.choose (hef_step (pairAt (π (N + k))).1 f B
                      ((mem_reducedTableauCore_iff (pairAt (π (N + k))).1.2).2.2 f B hmem) hB) :=
                  congrArg Prod.fst hpair
                rcases hspec.2 with ⟨hpf', hlt⟩
                have hpf1 : IsEFPseudoFulfilled (reducedTableauCore φ₀) f B
                    (pairAt (π (N + (k + 1)))).1.1 := h1eq.symm ▸ hpf'
                refine ⟨hpf1, ?_⟩
                rwa [hefRank_congr h1eq hpf1 hpf']
              · simp only [hf, ↓reduceDIte] at hst
                exact False.elim (hst rfl)
          · simp only [hmem, ↓reduceDIte] at hst
            exact False.elim (hst rfl)
        let rk : ℕ → ℕ := fun k ↦
          efRank (pairAt (π (N + k))).1 f B
            ((mem_reducedTableauCore_iff (pairAt (π (N + k))).1.2).2.2 f B (hstep_info k).1)
        refine no_strict_desc rk fun k ↦ ?_
        rcases (hstep_info k).2.2 with ⟨hpf', hlt⟩
        exact hlt
      | tt | ff | start | atom _ | neg _ | and _ _ | or _ _ | imp _ _ | ax _ | ex _ _ | ag _ =>
        rcases hπ (N + 0) with ⟨ind, hind⟩
        have hst := hstay_step 0 ind hind
        dsimp only [stepPair] at hst
        have hj_eq : (pairAt (π (N + 0))).2 = j₀ := hstay 0
        rw [hj_eq] at hst
        simp only [hj, ↓reduceDIte, hget] at hst
        exact hst rfl
    · rcases hπ (N + 0) with ⟨ind, hind⟩
      have hst := hstay_step 0 ind hind
      dsimp only [stepPair] at hst
      have hj_eq : (pairAt (π (N + 0))).2 = j₀ := hstay 0
      rw [hj_eq] at hst
      simp only [hj, ↓reduceDIte] at hst
      exact hst rfl
  have h_hits_slot : 1 < Mlen →
      ∀ (π : ωSequence (List Idx)), (∀ n, ∃ ind, π (n + 1) = π n ++ [ind]) →
      ∀ (N : ℕ) (jStar : Fin Mlen), ∃ n ≥ N, (pairAt (π n)).2 = jStar := by
    intro hMgt π hπ N jStar
    let dist : Fin Mlen → ℕ := fun j ↦ (jStar.1 + Mlen - j.1) % Mlen
    have hdist_adv : ∀ j : Fin Mlen, j ≠ jStar → dist (adv j) < dist j := by
      intro j hne
      have hval : j.1 ≠ jStar.1 := fun h ↦ hne (Fin.ext h)
      have hj := j.2
      have hjs := jStar.2
      dsimp only [dist, adv]
      by_cases hjlast : j.1 + 1 < Mlen
      · rw [Nat.mod_eq_of_lt hjlast]
        by_cases hlt : j.1 < jStar.1
        · have e1 : jStar.1 + Mlen - (j.1 + 1) = Mlen + (jStar.1 - j.1 - 1) := by omega
          have e2 : jStar.1 + Mlen - j.1 = Mlen + (jStar.1 - j.1) := by omega
          rw [e1, e2, Nat.add_mod_left, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      · have hjEq : j.1 + 1 = Mlen := by omega
        rw [hjEq, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hjs]
        have e2 : jStar.1 + Mlen - j.1 = jStar.1 + 1 := by omega
        rw [e2, Nat.mod_eq_of_lt (by omega)]
        omega
    have hmain : ∀ d : ℕ, ∀ n₀ : ℕ, dist (pairAt (π n₀)).2 = d →
        ∃ n ≥ n₀, (pairAt (π n)).2 = jStar := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro n₀ hd
        by_cases heq : (pairAt (π n₀)).2 = jStar
        · exact ⟨n₀, le_rfl, heq⟩
        · have hex : ∃ k, (pairAt (π (n₀ + k + 1))).2 = adv (pairAt (π (n₀ + k))).2 := by
            rcases h_advances hMgt π hπ n₀ with ⟨n, hn, hadv⟩
            exact ⟨n - n₀, by rwa [Nat.add_sub_of_le hn]⟩
          let k₀ := Nat.find hex
          have hk₀ : (pairAt (π (n₀ + k₀ + 1))).2 = adv (pairAt (π (n₀ + k₀))).2 :=
            Nat.find_spec hex
          have hstay : ∀ m ≤ k₀, (pairAt (π (n₀ + m))).2 = (pairAt (π n₀)).2 := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m ihm =>
              have hlt : m < k₀ := by omega
              have hnot := Nat.find_min hex hlt
              rcases hπ (n₀ + m) with ⟨ind, hind⟩
              have hopt := hstep_slot ind (pairAt (π (n₀ + m)))
              rw [← pairAt_append, ← hind] at hopt
              rw [← Nat.add_assoc]
              rcases hopt with hsame | hadv
              · exact hsame.trans (ihm (by omega))
              · exact False.elim (hnot hadv)
          have hprev : (pairAt (π (n₀ + k₀))).2 = (pairAt (π n₀)).2 := hstay k₀ le_rfl
          rw [hprev] at hk₀
          have hlt : dist (pairAt (π (n₀ + k₀ + 1))).2 < d := by
            rw [hk₀, ← hd]
            exact hdist_adv (pairAt (π n₀)).2 heq
          rcases ih _ hlt (n₀ + k₀ + 1) rfl with ⟨n, hn, hhit⟩
          exact ⟨n, by omega, hhit⟩
    exact hmain _ N rfl
  -- Truth Lemma Part 1: Purely propositional formulas in gfl φ₀ match M.Sat
  have hprop_sat : ∀ (ψ : Formula PropVar Idx), ψ ∈ gfl φ₀ → IsPropositional ψ →
      ∀ w : List Idx, ψ ∈ (nodeAt w).formulas ↔ M.Sat w ψ := by
    intro ψ hψ hprop
    induction ψ with
    | tt =>
      intro w
      exact ⟨fun _ ↦ by simp, fun _ ↦ (nodeAt w).tt_mem hψ⟩
    | ff =>
      intro w
      exact ⟨fun h ↦ False.elim ((nodeAt w).ff_notMem h), fun h ↦ by simp at h⟩
    | atom p =>
      intro w
      exact (M.sat_atom w p).symm
    | neg A ih =>
      intro w
      have hA : A ∈ gfl φ₀ := gfl_neg_elim hψ
      rw [(nodeAt w).neg_iff A hψ, M.sat_neg]
      exact not_congr (ih hA hprop w)
    | and A B ihA ihB =>
      intro w
      have hA : A ∈ gfl φ₀ := gfl_and_left hψ
      have hB : B ∈ gfl φ₀ := gfl_and_right hψ
      rw [(nodeAt w).and_iff A B hψ, M.sat_and_iff]
      exact and_congr (ihA hA hprop.1 w) (ihB hB hprop.2 w)
    | or A B ihA ihB =>
      intro w
      have hA : A ∈ gfl φ₀ := gfl_or_left hψ
      have hB : B ∈ gfl φ₀ := gfl_or_right hψ
      rw [(nodeAt w).or_iff A B hψ, M.sat_or_iff]
      exact or_congr (ihA hA hprop.1 w) (ihB hB hprop.2 w)
    | imp A B ihA ihB =>
      intro w
      have hA : A ∈ gfl φ₀ := gfl_imp_left hψ
      have hB : B ∈ gfl φ₀ := gfl_imp_right hψ
      rw [(nodeAt w).imp_iff A B hψ, M.sat_imp_iff]
      exact imp_congr (ihA hA hprop.1 w) (ihB hB hprop.2 w)
    | start | ax _ | ex _ _ | ag _ | af _ | ef _ _ =>
      exact False.elim hprop
  -- Truth Lemma Part 2: A ◇ B eventuality fulfillment
  have haf_sat : ∀ (B : Formula PropVar Idx), IsPropositional B →
      ∀ w : List Idx, .af B ∈ (nodeAt w).formulas → M.Sat w (.af B) := by
    intro B hBprop w hmem
    rw [M.sat_af_def_iff]
    intro π hπ
    rcases (M.isPathFrom_iff w π).1 hπ with ⟨hπ0, hπst⟩
    have hπsucc : ∀ n, ∃ ind, π (n + 1) = π n ++ [ind] := fun n ↦
      let ⟨ind, h⟩ := (M.step_iff (π n) (π (n + 1))).1 (hπst n)
      ⟨ind, h.symm⟩
    have hmem_gfl : .af B ∈ gfl φ₀ := (nodeAt w).subset_gfl hmem
    have hsubB : B ∈ gfl φ₀ := gfl_af_elim hmem_gfl
    have hev_mem : .af B ∈ evens := List.mem_filter.2 ⟨mem_gfl_iff.1 hmem_gfl, rfl⟩
    rcases List.mem_iff_getElem.1 hev_mem with ⟨jIdx, hjlt, hjget⟩
    have hMgt : 1 < Mlen := by omega
    let jStar : Fin Mlen := ⟨jIdx, by omega⟩
    by_contra hnever
    push Not at hnever
    have hnotB : ∀ n, B ∉ (nodeAt (π n)).formulas := fun n hBn ↦
      hnever n ((hprop_sat B hsubB hBprop (π n)).1 hBn)
    have hpersist : ∀ n, .af B ∈ (nodeAt (π n)).formulas := by
      intro n
      induction n with
      | zero => rwa [hπ0]
      | succ n ih =>
        rcases (nodeAt (π n)).af_elim B ih with hB | hax
        · exact False.elim (hnotB n hB)
        · rcases hπsucc n with ⟨ind, hind⟩
          rw [hind]
          exact (tableauEdge_iff.1 (hM_edge (π n) ind)).1 (.af B) hax
    rcases h_hits_slot hMgt π hπsucc 0 jStar with ⟨n₀, _, hn₀⟩
    have hstuck : ∀ k, (pairAt (π (n₀ + k))).2 = jStar := by
      intro k
      induction k with
      | zero => exact hn₀
      | succ k ih =>
        rcases hπsucc (n₀ + k) with ⟨ind, hind⟩
        rw [← Nat.add_assoc, hind, pairAt_append]
        dsimp only [stepPair]
        rw [ih]
        have hlt' : jStar.1 < evens.length := hjlt
        simp only [hlt', ↓reduceDIte]
        have hget' : evens[jStar.1] = .af B := hjget
        simp only [hget']
        have hm' : .af B ∈ (pairAt (π (n₀ + k))).1.1.formulas := hpersist (n₀ + k)
        have hn' : B ∉ (pairAt (π (n₀ + k))).1.1.formulas := hnotB (n₀ + k)
        simp only [hm', hn', ↓reduceDIte]
    rcases h_advances hMgt π hπsucc n₀ with ⟨n, hn, hadv⟩
    have heq1 : (pairAt (π n)).2 = jStar := by
      have := hstuck (n - n₀)
      rwa [Nat.add_sub_of_le hn] at this
    have heq2 : (pairAt (π (n + 1))).2 = jStar := by
      have := hstuck (n - n₀ + 1)
      have hadd : n₀ + (n - n₀ + 1) = n + 1 := by omega
      rwa [hadd] at this
    rw [heq1, heq2] at hadv
    exact hadv_ne hMgt jStar hadv.symm
  -- Truth Lemma Part 3: E ◇ B_{f} eventuality fulfillment
  have hef_sat : ∀ (f : Idx) (B : Formula PropVar Idx), IsPropositional B →
      ∀ w : List Idx, .ef f B ∈ (nodeAt w).formulas → M.Sat w (.ef f B) := by
    intro f B hBprop w hmem
    rw [M.sat_ef_def_iff]
    let π : ωSequence (List Idx) := M.indPath f w
    have hπf : ∀ n, π (n + 1) = π n ++ [f] := by
      intro n
      change M.indPath f w (n + 1) = M.indPath f w n ++ [f]
      rw [M.indPath_apply, M.indPath_apply, Function.iterate_succ_apply']
    have hπsucc : ∀ n, ∃ ind, π (n + 1) = π n ++ [ind] := fun n ↦ ⟨f, hπf n⟩
    have hmem_gfl : .ef f B ∈ gfl φ₀ := (nodeAt w).subset_gfl hmem
    have hsubB : B ∈ gfl φ₀ := gfl_ef_elim hmem_gfl
    have hev_mem : .ef f B ∈ evens := List.mem_filter.2 ⟨mem_gfl_iff.1 hmem_gfl, rfl⟩
    rcases List.mem_iff_getElem.1 hev_mem with ⟨jIdx, hjlt, hjget⟩
    have hMgt : 1 < Mlen := by omega
    let jStar : Fin Mlen := ⟨jIdx, by omega⟩
    by_contra hnever
    push Not at hnever
    have hnotB : ∀ n, B ∉ (nodeAt (π n)).formulas := fun n hBn ↦
      hnever n ((hprop_sat B hsubB hBprop (π n)).1 hBn)
    have hpersist : ∀ n, .ef f B ∈ (nodeAt (π n)).formulas := by
      intro n
      induction n with
      | zero =>
        have h0 : π 0 = w := M.indPath_apply f w 0
        rwa [h0]
      | succ n ih =>
        rcases (nodeAt (π n)).ef_elim f B ih with hB | hex
        · exact False.elim (hnotB n hB)
        · rw [hπf n]
          exact (tableauEdge_iff.1 (hM_edge (π n) f)).2 (.ef f B) hex
    rcases h_hits_slot hMgt π hπsucc 0 jStar with ⟨n₀, _, hn₀⟩
    have hstuck : ∀ k, (pairAt (π (n₀ + k))).2 = jStar := by
      intro k
      induction k with
      | zero => exact hn₀
      | succ k ih =>
        rw [← Nat.add_assoc, hπf (n₀ + k), pairAt_append]
        dsimp only [stepPair]
        rw [ih]
        have hlt' : jStar.1 < evens.length := hjlt
        simp only [hlt', ↓reduceDIte]
        have hget' : evens[jStar.1] = .ef f B := hjget
        simp only [hget']
        have hm' : .ef f B ∈ (pairAt (π (n₀ + k))).1.1.formulas := hpersist (n₀ + k)
        have hn' : B ∉ (pairAt (π (n₀ + k))).1.1.formulas := hnotB (n₀ + k)
        simp only [hm', hn', ↓reduceDIte]
    rcases h_advances hMgt π hπsucc n₀ with ⟨n, hn, hadv⟩
    have heq1 : (pairAt (π n)).2 = jStar := by
      have := hstuck (n - n₀)
      rwa [Nat.add_sub_of_le hn] at this
    have heq2 : (pairAt (π (n + 1))).2 = jStar := by
      have := hstuck (n - n₀ + 1)
      have hadd : n₀ + (n - n₀ + 1) = n + 1 := by omega
      rwa [hadd] at this
    rw [heq1, heq2] at hadv
    exact hadv_ne hMgt jStar hadv.symm
  -- Truth Lemma Part 4: Verify M satisfies bnfInitGlobalFormula C = initConj C ∧ A □ (globalConj C)
  have hroot_mem : φ₀ ∈ (nodeAt []).formulas := (mem_reducedTableauInit_iff.1 hs₀_init).2
  have hinit_and_ag : initConj C ∈ (nodeAt []).formulas ∧
      .ag (globalConj C) ∈ (nodeAt []).formulas :=
    ((nodeAt []).and_iff (initConj C) (.ag (globalConj C)) (mem_gfl_self φ₀)).1 hroot_mem
  have hinit_sat : M.Sat [] (initConj C) := by
    have hsub : initConj C ∈ gfl φ₀ := by
      have hself : .and (initConj C) (.ag (globalConj C)) ∈ gfl φ₀ := by
        rw [← bnfInitGlobalFormula_eq]
        exact mem_gfl_self φ₀
      exact gfl_and_left hself
    exact (hprop_sat (initConj C) hsub (initConj_isPropositional C) []).1 hinit_and_ag.1
  have hag_all : ∀ w : List Idx, .ag (globalConj C) ∈ (nodeAt w).formulas := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact hinit_and_ag.2
    | append_singleton u ind ih =>
      have hax := ((nodeAt u).ag_elim (globalConj C) ih).2
      exact (tableauEdge_iff.1 (hM_edge u ind)).1 (.ag (globalConj C)) hax
  have hclause_sat : ∀ (c : BNFClause PropVar Idx) (w : List Idx),
      (∀ rhs, c ≠ .init rhs) → c.toFormula ∈ (nodeAt w).formulas → M.Sat w c.toFormula := by
    intro c w hne hc
    have hcgfl : c.toFormula ∈ gfl φ₀ := (nodeAt w).subset_gfl hc
    cases c with
    | init rhs => exact False.elim (hne rhs rfl)
    | aStep lhs rhs =>
      rw [BNFClause.toFormula_aStep] at hcgfl hc ⊢
      have hlhs_gfl : conjLiterals (Idx := Idx) lhs ∈ gfl φ₀ := gfl_imp_left hcgfl
      have hrhs_gfl : Formula.ax (disjLiterals (Idx := Idx) rhs) ∈ gfl φ₀ := gfl_imp_right hcgfl
      have hdisj_gfl : disjLiterals (Idx := Idx) rhs ∈ gfl φ₀ := gfl_ax_elim hrhs_gfl
      rw [M.sat_imp_iff]
      intro hlhs
      have hlhs' : conjLiterals (Idx := Idx) lhs ∈ (nodeAt w).formulas :=
        (hprop_sat _ hlhs_gfl (conjLiterals_isPropositional lhs) w).2 hlhs
      have hax' : Formula.ax (disjLiterals (Idx := Idx) rhs) ∈ (nodeAt w).formulas :=
        ((nodeAt w).imp_iff _ _ hcgfl).1 hc hlhs'
      rw [M.sat_ax_iff]
      intro ind
      have hnext : disjLiterals (Idx := Idx) rhs ∈ (nodeAt (w ++ [ind])).formulas :=
        (tableauEdge_iff.1 (hM_edge w ind)).1 _ hax'
      exact (hprop_sat _ hdisj_gfl (disjLiterals_isPropositional rhs) (w ++ [ind])).1 hnext
    | eStep lhs rhs i =>
      rw [BNFClause.toFormula_eStep] at hcgfl hc ⊢
      have hlhs_gfl : conjLiterals (Idx := Idx) lhs ∈ gfl φ₀ := gfl_imp_left hcgfl
      have hrhs_gfl : Formula.ex i (disjLiterals (Idx := Idx) rhs) ∈ gfl φ₀ := gfl_imp_right hcgfl
      have hdisj_gfl : disjLiterals (Idx := Idx) rhs ∈ gfl φ₀ := gfl_ex_elim hrhs_gfl
      rw [M.sat_imp_iff]
      intro hlhs
      have hlhs' : conjLiterals (Idx := Idx) lhs ∈ (nodeAt w).formulas :=
        (hprop_sat _ hlhs_gfl (conjLiterals_isPropositional lhs) w).2 hlhs
      have hex' : Formula.ex i (disjLiterals (Idx := Idx) rhs) ∈ (nodeAt w).formulas :=
        ((nodeAt w).imp_iff _ _ hcgfl).1 hc hlhs'
      rw [M.sat_ex]
      have hnext : disjLiterals (Idx := Idx) rhs ∈ (nodeAt (w ++ [i])).formulas :=
        (tableauEdge_iff.1 (hM_edge w i)).2 _ hex'
      exact (hprop_sat _ hdisj_gfl (disjLiterals_isPropositional rhs) (w ++ [i])).1 hnext
    | aSometime lhs target =>
      rw [BNFClause.toFormula_aSometime] at hcgfl hc ⊢
      have hlhs_gfl : conjLiterals (Idx := Idx) lhs ∈ gfl φ₀ := gfl_imp_left hcgfl
      rw [M.sat_imp_iff]
      intro hlhs
      have hlhs' : conjLiterals (Idx := Idx) lhs ∈ (nodeAt w).formulas :=
        (hprop_sat _ hlhs_gfl (conjLiterals_isPropositional lhs) w).2 hlhs
      have haf' : Formula.af (target.toFormula (Idx := Idx)) ∈ (nodeAt w).formulas :=
        ((nodeAt w).imp_iff _ _ hcgfl).1 hc hlhs'
      exact haf_sat target.toFormula (literal_isPropositional target) w haf'
    | eSometime lhs target i =>
      rw [BNFClause.toFormula_eSometime] at hcgfl hc ⊢
      have hlhs_gfl : conjLiterals (Idx := Idx) lhs ∈ gfl φ₀ := gfl_imp_left hcgfl
      rw [M.sat_imp_iff]
      intro hlhs
      have hlhs' : conjLiterals (Idx := Idx) lhs ∈ (nodeAt w).formulas :=
        (hprop_sat _ hlhs_gfl (conjLiterals_isPropositional lhs) w).2 hlhs
      have hef' : Formula.ef i (target.toFormula (Idx := Idx)) ∈ (nodeAt w).formulas :=
        ((nodeAt w).imp_iff _ _ hcgfl).1 hc hlhs'
      exact hef_sat i target.toFormula (literal_isPropositional target) w hef'
  have hglobal_sat : ∀ (L : List (BNFClause PropVar Idx)) (w : List Idx),
      globalConj L ∈ (nodeAt w).formulas → M.Sat w (globalConj L) := by
    intro L w hL
    induction L with
    | nil =>
      rw [globalConj_nil]
      exact (M.sat_tt w).2 trivial
    | cons c cs ih =>
      cases c with
      | init _ => exact ih hL
      | aStep _ _ | eStep _ _ _ | aSometime _ _ | eSometime _ _ _ =>
        have hLgfl : globalConj (_ :: cs) ∈ gfl φ₀ := (nodeAt w).subset_gfl hL
        have hpair := ((nodeAt w).and_iff _ _ hLgfl).1 hL
        exact (M.sat_and_iff w _ _).2 ⟨hclause_sat _ w (by intro r; simp) hpair.1, ih hpair.2⟩
  refine (satisfiable_iff C).2 ⟨M, (M.satisfiesBNF_iff_init_and_ag_global C).2 ?_⟩
  refine (M.sat_and_iff [] (initConj C) (.ag (globalConj C))).2 ⟨hinit_sat, ?_⟩
  rw [M.sat_ag_iff_reachable]
  intro w _
  exact hglobal_sat C w ((nodeAt w).ag_elim (globalConj C) (hag_all w)).1

/-! ### Theorem 2 (`emerson-tableau-decidability`) -/

/-- **Theorem 2** (`emerson-tableau-decidability`, `main.tex:1051-1054`):
For any finite BNF clause set `C`, its reduced tableau is empty if and only if `C` is
unsatisfiable. -/
theorem emerson_tableau_decidability {PropVar : Type u} {Idx : Type v} [Nonempty Idx]
    (C : List (BNFClause PropVar Idx)) :
    bnfReducedTableau C = ∅ ↔ ¬ Satisfiable C := by
  rw [satisfiable_iff_activeIdx C, ← satisfiable_augment_iff (restrictToActiveIdx C),
    bnfReducedTableau_eq]
  constructor
  · intro hemp hsat
    rcases reducedTableau_nonempty_of_satisfiable _ hsat with ⟨s, hs⟩
    rw [hemp] at hs
    exact hs
  · intro hunsat
    by_contra hne
    have hnonempty : (reducedTableau _).Nonempty := Set.nonempty_iff_ne_empty.2 hne
    exact hunsat (satisfiable_of_reducedTableau_nonempty _ hnonempty)

/-! ### Formalization Notes Counterexample for Definition 11 (`main.tex:1025-1028`) -/

/-- Literal (unrestricted) finite-subgraph condition of Definition 11 (`main.tex:1025-1028`)
without acyclicity: there exists a finite set `H` containing `s` such that every terminal node
`t ∈ H` (having no `H`-successor) contains `B`. -/
def LiteralCyclicAFSubgraph {PropVar : Type u} {Idx : Type v} {φ₀ : Formula PropVar Idx}
    (S : Set (TableauNode φ₀)) (B : Formula PropVar Idx) (s : TableauNode φ₀) : Prop :=
  ∃ H : Set (TableauNode φ₀), H.Finite ∧ H ⊆ S ∧ s ∈ H ∧
    ∀ t ∈ H, (∀ u ∈ H, ¬ ∃ ind : Idx, TableauEdge ind t u) → B ∈ t.formulas

/-- Boolean evaluator for the Definition 11 cyclic-subgraph counterexample. -/
private def fakeSatB : Formula Bool Unit → Bool
  | .tt => true
  | .ff => false
  | .start => false
  | .atom b => b
  | .neg A => !(fakeSatB A)
  | .and A B => fakeSatB A && fakeSatB B
  | .or A B => fakeSatB A || fakeSatB B
  | .imp A B => !(fakeSatB A) || fakeSatB B
  | .ax _ => true
  | .ex _ _ => true
  | .ag _ => true
  | .af _ => true
  | .ef _ _ => true

/-- Subformula invariant checked across `subformulasList φ₀` in the Definition 11 counterexample. -/
private def checkCounterexampleSub : Formula Bool Unit → Bool
  | .ag A => fakeSatB A
  | .ax B => fakeSatB B
  | .ex _ _ => false
  | _ => true

/-- Counterexample showing why acyclicity is required in Definition 11 (`main.tex:1025-1028`):
for the unsatisfiable clause set `C = [start ⇒ a, start ⇒ ¬b, a ⇒ A ◇ b, T ⇒ A ○ ¬b]`,
there exists a consistent self-looping tableau state `s` containing `a`, `¬b`, and `A ◇ b`
whose singleton subgraph `{s}` has no terminal nodes and therefore vacuously satisfies
`LiteralCyclicAFSubgraph`, whereas `¬ Satisfiable C` (and `bnfReducedTableau C = ∅`). -/
theorem counterexample_cyclic_subgraph_vacuous :
    let C : List (BNFClause Bool Unit) :=
      [ .init [.pos true],
        .init [.neg false],
        .aSometime [.pos true] (.pos false),
        .aStep [] [.neg false] ]
    ¬ Satisfiable C ∧
      ∃ s : TableauNode (bnfInitGlobalFormula C),
        bnfInitGlobalFormula C ∈ s.formulas ∧
        Formula.af (.atom false) ∈ s.formulas ∧
        Formula.atom false ∉ s.formulas ∧
        LiteralCyclicAFSubgraph {s} (.atom false) s := by
  intro C
  constructor
  · intro hsat
    rcases (satisfiable_iff C).1 hsat with ⟨M, hM⟩
    rw [M.satisfiesBNF_iff_clauses] at hM
    have ha : true ∈ M.val M.root := by
      have h0 := (M.sat_disjLiterals_iff _ _).1 (hM.1 [.pos true] (by simp [C]))
      rcases h0 with ⟨l, hl, hval⟩
      simp only [List.mem_singleton] at hl; subst hl; exact hval
    have hnb0 : false ∉ M.val M.root := by
      have h0 := (M.sat_disjLiterals_iff _ _).1 (hM.1 [.neg false] (by simp [C]))
      rcases h0 with ⟨l, hl, hval⟩
      simp only [List.mem_singleton] at hl; subst hl; exact hval
    have haf := (M.sat_aSometime_iff M.root [.pos true] (.pos false)).1
      (hM.2 M.root (M.reachable_refl M.root) (.aSometime [.pos true] (.pos false))
        (by simp [C]) (by intro r; simp))
      (by intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact ha)
    rcases haf (M.indPath () M.root) (M.indPath_isPathFrom () M.root) with ⟨n, hn⟩
    cases n with
    | zero =>
      rw [M.indPath_apply] at hn
      exact hnb0 hn
    | succ n =>
      have hreach : M.Reachable M.root (M.indPath () M.root n) :=
        M.reachable_of_path (M.indPath_isPathFrom () M.root) n
      have hstep := ((M.sat_aStep_iff (M.indPath () M.root n) [] [.neg false]).1
        (hM.2 _ hreach (.aStep [] [.neg false]) (by simp [C]) (by intro r; simp)) (by simp)) ()
      rcases hstep with ⟨l, hl, hval⟩
      simp only [List.mem_singleton] at hl; subst hl
      have heq : M.succ () (M.indPath () M.root n) = M.indPath () M.root (n + 1) := by
        rw [M.indPath_apply, M.indPath_apply, Function.iterate_succ_apply']
      rw [heq] at hval
      exact hval hn
  · let φ₀ := bnfInitGlobalFormula C
    have hall : (subformulasList φ₀).all checkCounterexampleSub = true := by rfl
    have hchk : ∀ ψ ∈ subformulasList φ₀, checkCounterexampleSub ψ = true :=
      List.all_eq_true.1 hall
    have hsub_ag : ∀ A, .ag A ∈ gfl φ₀ → fakeSatB A = true := fun A hA ↦
      hchk (.ag A) (mem_subformulas_of_ag_mem_gfl hA)
    let s : TableauNode φ₀ := {
      formulas := { ψ ∈ gfl φ₀ | fakeSatB ψ = true }
      subset_gfl := fun _ h ↦ h.1
      tt_mem := fun h ↦ ⟨h, rfl⟩
      ff_notMem := fun h ↦ Bool.false_ne_true h.2
      neg_iff := fun A hA ↦ by
        have hsub : A ∈ gfl φ₀ := gfl_neg_elim hA
        constructor
        · intro h ⟨_, hA'⟩
          have : (!fakeSatB A) = true := h.2
          rw [hA'] at this
          exact Bool.false_ne_true this
        · intro hnot
          refine ⟨hA, ?_⟩
          cases hval : fakeSatB A
          · simp [fakeSatB, hval]
          · exact False.elim (hnot ⟨hsub, hval⟩)
      and_iff := fun A B hAB ↦ by
        have hA : A ∈ gfl φ₀ := gfl_and_left hAB
        have hB : B ∈ gfl φ₀ := gfl_and_right hAB
        constructor
        · intro h
          have hp := Bool.and_eq_true_iff.1 h.2
          exact ⟨⟨hA, hp.1⟩, ⟨hB, hp.2⟩⟩
        · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
          exact ⟨hAB, Bool.and_eq_true_iff.2 ⟨h1, h2⟩⟩
      or_iff := fun A B hAB ↦ by
        have hA : A ∈ gfl φ₀ := gfl_or_left hAB
        have hB : B ∈ gfl φ₀ := gfl_or_right hAB
        constructor
        · intro h
          rcases Bool.or_eq_true_iff.1 h.2 with h1 | h2
          · exact Or.inl ⟨hA, h1⟩
          · exact Or.inr ⟨hB, h2⟩
        · rintro (⟨_, h1⟩ | ⟨_, h2⟩)
          · exact ⟨hAB, Bool.or_eq_true_iff.2 (Or.inl h1)⟩
          · exact ⟨hAB, Bool.or_eq_true_iff.2 (Or.inr h2)⟩
      imp_iff := fun A B hAB ↦ by
        have hA : A ∈ gfl φ₀ := gfl_imp_left hAB
        have hB : B ∈ gfl φ₀ := gfl_imp_right hAB
        constructor
        · intro h ⟨_, h1⟩
          refine ⟨hB, ?_⟩
          rcases Bool.or_eq_true_iff.1 h.2 with hna | hb
          · rw [h1] at hna
            exact False.elim (Bool.false_ne_true hna)
          · exact hb
        · intro h
          refine ⟨hAB, ?_⟩
          cases hval : fakeSatB A
          · exact Bool.or_eq_true_iff.2 (Or.inl (by simp [hval]))
          · exact Bool.or_eq_true_iff.2 (Or.inr (h ⟨hA, hval⟩).2)
      ag_elim := fun A hA ↦
        ⟨⟨gfl_ag_elim hA.1, hsub_ag A hA.1⟩, ⟨gfl_ag hA.1, rfl⟩⟩
      af_elim := fun A hA ↦ Or.inr ⟨gfl_af hA.1, rfl⟩
      ef_elim := fun i A hA ↦ Or.inr ⟨gfl_ef hA.1, rfl⟩
    }
    have hself_edge : TableauEdge () s s := by
      refine tableauEdge_iff.2 ⟨fun B hB ↦ ?_, fun B hB ↦ ?_⟩
      · refine ⟨gfl_ax_elim hB.1, ?_⟩
        rcases ax_mem_gfl_cases hB.1 with hax | ⟨A, rfl⟩ | ⟨A, rfl⟩
        · exact hchk (.ax B) hax
        · rfl
        · rfl
      · rcases ex_mem_gfl_cases hB.1 with hex | ⟨A, rfl⟩
        · exact False.elim (Bool.false_ne_true (hchk (.ex () B) hex))
        · exact ⟨gfl_ex_elim hB.1, rfl⟩
    have hroot_fake : fakeSatB φ₀ = true := by rfl
    have haf_mem : Formula.af (.atom false) ∈ gfl φ₀ := by
      have h0 : .and (initConj C) (.ag (globalConj C)) ∈ gfl φ₀ := by
        rw [← bnfInitGlobalFormula_eq]
        exact mem_gfl_self φ₀
      have hglob : globalConj C ∈ gfl φ₀ := gfl_ag_elim (gfl_and_right h0)
      have hglob1 :
          globalConj [.aSometime [.pos true] (.pos false), .aStep [] [.neg false]] ∈ gfl φ₀ := by
        dsimp only [C] at hglob
        rwa [globalConj_cons_init, globalConj_cons_init] at hglob
      have hclause :
          (BNFClause.aSometime (Idx := Unit) [.pos true] (.pos false)).toFormula ∈ gfl φ₀ := by
        rw [globalConj_cons_nonInit (by intro r; simp)] at hglob1
        exact gfl_and_left hglob1
      rw [BNFClause.toFormula_aSometime] at hclause
      exact gfl_imp_right hclause
    refine ⟨s, ⟨mem_gfl_self φ₀, hroot_fake⟩, ⟨haf_mem, rfl⟩, fun h ↦ Bool.false_ne_true h.2,
      {s}, Set.finite_singleton s, Set.Subset.rfl, rfl, ?_⟩
    intro t ht hterm
    simp only [Set.mem_singleton_iff] at ht
    subst ht
    exact False.elim (hterm s rfl ⟨(), hself_edge⟩)

attribute [nolint defsWithUnderscore] LiteralCyclicAFSubgraph

end Papers.arxiv_2204_06736
