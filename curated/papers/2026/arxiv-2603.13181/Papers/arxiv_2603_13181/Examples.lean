module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, "Verification of
   Robust Properties for Access Control Policies", arXiv:2603.13181,
   https://arxiv.org/abs/2603.13181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13181.Soundness
import Mathlib.Data.Finset.Insert

/-! # Running Examples, Non-Vacuity Witnesses, and Formalization Notes Counterexamples

This module formalizes the concrete examples, intended-domain non-vacuity witnesses, and
compiling counterexamples accompanying Alexander V. Gheorghiu, *Verification of Robust
Properties for Access Control Policies* (`arXiv:2603.13181`):

- **Example 9 (`ex:lp`, `main.tex:799-821`)**: Conference Management Policy `conferencePolicy`,
  proving `conflicted(alice, p007)` is derivable, `violation(alice, p007)` is not derivable,
  the policy is consistent (`¬ Supports conferencePolicy .falsum`), and the robust implication
  `canReview(alice, p007) ⇒ violation(alice, p007)` holds.
- **Example 11 (`ex:encoding`, `main.tex:865-895`)**: exact equivalence between nested binary
  robust disjunction `(φ₁ ⊕ φ₂) ⊕ φ₃` (and `φ₁ ⊕ (φ₂ ⊕ φ₃)`) and the flattened 3-branch CPS
  clause `∀ X. ((⌜φ₁⌝ ⊃ X) ⊃ (⌜φ₂⌝ ⊃ X) ⊃ (⌜φ₃⌝ ⊃ X) ⊃ X)`.
- **Formalization Notes counterexamples**:
  1. Reversed extension direction (`P ⊇ Q`) in Proposition 6 (`main.tex:693`) and Lemma 8
     (`main.tex:792`).
  2. Literal five-rule operational semantics (`LiteralDerives`, `main.tex:766-777`) as well as
     isolated depth-1 `Backchain` (`Depth1Derives`) and `β ≠ A` `Instance`
     (`RestrictedInstDerives`) counterexamples to Theorem 12 completeness and Example 9.
  3. Disproof of the prose claim (`main.tex:512-515`) that individual support of `φ` and `ψ`
     need not entail support of `φ ⊗ ψ`.

## Main definitions

- `TruthModelEnv`, `TruthModel`: propositional second-order valuation semantics for proving
  non-derivability and policy consistency.
- `conferencePolicy`: ground logic program of Example 9 (`main.tex:803-812`).
- `tripleOrClause`: direct 3-branch CPS clause of Example 11 (`main.tex:878-883`).
- `LiteralDerives`, `Depth1Derives`, `RestrictedInstDerives`: literal / partially restricted
  operational provability systems from `main.tex:766-777`.

## Main results

- `conferencePolicy_derives_conflicted`, `conferencePolicy_not_derives_violation`,
  `conferencePolicy_supports_canReview_imp_violation`, `conferencePolicy_consistent`.
- `derives_encode_or_triple_left_iff`, `derives_encode_or_triple_right_iff`.
- `prop_monotonicity_literal_counterexample`, `lem_mono_lp_literal_counterexample`.
- `literalDerives_completeness_counterexample_falsum_imp`,
  `literalDerives_completeness_counterexample_and`,
  `depth1Derives_completeness_counterexample`,
  `restrictedInstDerives_completeness_counterexample`,
  `conferencePolicy_literal_not_derives_conflicted`.
- `supports_conjunction_prose_disproof`.
- `main_theorems_nonvacuity`.
-/

public section

namespace Papers.arxiv_2603_13181

universe u

section TruthModelSoundness

variable {Atom : Type u}

/-- Classical second-order propositional valuation of clauses `Clause Atom n`, used as a
sound semantic invariant for proving non-derivability and policy consistency. -/
@[expose] def TruthModelEnv (v : Atom → Prop) :
    ∀ {n : ℕ}, (Fin n → Prop) → Clause Atom n → Prop
  | _, _, .atom a => v a
  | _, ρ, .var i => ρ i
  | _, ρ, .imp c₁ c₂ => TruthModelEnv v ρ c₁ → TruthModelEnv v ρ c₂
  | _, ρ, .all c => ∀ p : Prop, TruthModelEnv v (Fin.cases p ρ) c

/-- Evaluation of a closed clause under an atomic truth valuation `v : Atom → Prop`. -/
@[expose] def TruthModel (v : Atom → Prop) (c : Clause Atom 0) : Prop :=
  TruthModelEnv v Fin.elim0 c

private theorem truthModelEnv_substVar {m n : ℕ} (v : Atom → Prop)
    (ρ : Fin n → Prop) (f : Fin m → Atom ⊕ Fin n) (c : Clause Atom m) :
    TruthModelEnv v ρ (c.substVar f) ↔
      TruthModelEnv v (fun i => match f i with | .inl a => v a | .inr j => ρ j) c := by
  induction c generalizing n with
  | atom _ => exact Iff.rfl
  | var i =>
      cases h : f i with
      | inl a =>
          rw [Clause.substVar_var_inl h]
          simp [TruthModelEnv, h]
      | inr j =>
          rw [Clause.substVar_var_inr h]
          simp [TruthModelEnv, h]
  | imp c₁ c₂ ih₁ ih₂ =>
      exact imp_congr (ih₁ ρ f) (ih₂ ρ f)
  | all c ih =>
      refine forall_congr' (fun p => ?_)
      rw [ih (Fin.cases p ρ) (Clause.liftSubst f)]
      refine iff_of_eq (congrArg (fun ρ' => TruthModelEnv v ρ' c) ?_)
      funext i
      refine Fin.cases rfl ?_ i
      intro j
      simp only [Clause.liftSubst_succ, Fin.cases_succ]
      cases f j <;> rfl

private theorem truthModel_openAtom (v : Atom → Prop) (b : Atom) (c : Clause Atom 1) :
    TruthModel v (c.openAtom b) ↔ TruthModelEnv v (Fin.cases (v b) Fin.elim0) c := by
  rw [Clause.openAtom_eq_substVar]
  unfold TruthModel
  rw [truthModelEnv_substVar]
  refine iff_of_eq (congrArg (fun ρ' => TruthModelEnv v ρ' c) ?_)
  funext i
  refine Fin.cases rfl (fun j => Fin.elim0 j) i

section DecEqTruthModel

variable [DecidableEq Atom]

private theorem truthModelEnv_congr {n : ℕ} {v w : Atom → Prop} {ρ : Fin n → Prop}
    {c : Clause Atom n} (hvw : ∀ a ∈ c.atoms, v a ↔ w a) :
    TruthModelEnv v ρ c ↔ TruthModelEnv w ρ c := by
  induction c with
  | atom a =>
      exact hvw a (Finset.mem_singleton_self a)
  | var _ =>
      exact Iff.rfl
  | imp c₁ c₂ ih₁ ih₂ =>
      exact imp_congr
        (ih₁ (fun a ha => hvw a (Finset.mem_union_left _ ha)))
        (ih₂ (fun a ha => hvw a (Finset.mem_union_right _ ha)))
  | all c ih =>
      exact forall_congr' (fun _ => ih hvw)

mutual
  /-- Soundness of uniform proof-search with respect to `TruthModel`. -/
  theorem derives_sound_truthModel {P : Program Atom} {G : Clause Atom 0}
      (h : Derives P G) (v : Atom → Prop) (hP : ∀ D ∈ P, TruthModel v D) :
      TruthModel v G := by
    match h with
    | .decide hD hf =>
        exact focus_sound_truthModel hf v hP (hP _ hD)
    | .augment h' =>
        intro hD
        refine derives_sound_truthModel h' v (fun E hE => ?_)
        rcases Finset.mem_insert.mp hE with rfl | hEP
        · exact hD
        · exact hP E hEP
    | @Derives.generic _ _ _ G' α hαP hαG h' =>
        intro p
        let v' : Atom → Prop := Function.update v α p
        have hP' : ∀ D ∈ P, TruthModel v' D := by
          intro D hD
          have hαD : α ∉ D.atoms := notMem_atoms_of_notMem_programAtoms hαP hD
          refine (truthModelEnv_congr (fun a ha => ?_)).mpr (hP D hD)
          have hne : a ≠ α := fun heq => hαD (heq ▸ ha)
          simp [v', Function.update_of_ne hne]
        have hopen : TruthModel v' (G'.openAtom α) := derives_sound_truthModel h' v' hP'
        rw [truthModel_openAtom] at hopen
        have hvα : v' α = p := Function.update_self α p v
        rw [hvα] at hopen
        refine (truthModelEnv_congr (fun a ha => ?_)).mp hopen
        have hne : a ≠ α := fun heq => hαG (heq ▸ ha)
        simp [v', Function.update_of_ne hne]

  /-- Soundness of focused backchaining with respect to `TruthModel`. -/
  theorem focus_sound_truthModel {P : Program Atom} {D : Clause Atom 0} {a : Atom}
      (hf : Focus P D a) (v : Atom → Prop) (hP : ∀ E ∈ P, TruthModel v E)
      (hD : TruthModel v D) : v a := by
    match hf with
    | .init => exact hD
    | .impL hG hf' =>
        exact focus_sound_truthModel hf' v hP (hD (derives_sound_truthModel hG v hP))
    | @Focus.allL _ _ _ D' b _ hf' =>
        exact focus_sound_truthModel hf' v hP ((truthModel_openAtom v b D').mpr (hD (v b)))
end

/-- No atom is derivable from the empty policy. -/
theorem not_derives_empty_atom (a : Atom) : ¬ Derives (∅ : Program Atom) (.atom a) := by
  intro h
  exact derives_sound_truthModel h (fun _ => False) (fun _ hmem => by simp at hmem)

end DecEqTruthModel

end TruthModelSoundness

section ConferenceManagementExample

/-- Ground atom `pcMember(alice)` in Example 9 (`ex:lp`, `main.tex:804`). -/
@[expose] def pcMemberAlice : ℕ := 0

/-- Ground atom `author(alice, p007)` in Example 9 (`ex:lp`, `main.tex:805`). -/
@[expose] def authorAliceP007 : ℕ := 1

/-- Ground atom `conflicted(alice, p007)` in Example 9 (`ex:lp`, `main.tex:808`). -/
@[expose] def conflictedAliceP007 : ℕ := 2

/-- Ground atom `canReview(alice, p007)` in Example 9 (`ex:lp`, `main.tex:810`). -/
@[expose] def canReviewAliceP007 : ℕ := 3

/-- Ground atom `violation(alice, p007)` in Example 9 (`ex:lp`, `main.tex:811`). -/
@[expose] def violationAliceP007 : ℕ := 4

/-- Ground instantiation of the conference management policy `𝒞` from Example 9 (`ex:lp`,
`main.tex:803-812`):
1. `pcMember(alice)`
2. `author(alice, p007)`
3. `pcMember(alice) ⊃ author(alice, p007) ⊃ conflicted(alice, p007)`
4. `conflicted(alice, p007) ⊃ canReview(alice, p007) ⊃ violation(alice, p007)`. -/
@[expose] def conferencePolicy : Program ℕ :=
  { Clause.atom pcMemberAlice,
    Clause.atom authorAliceP007,
    Clause.imp (.atom pcMemberAlice)
      (Clause.imp (.atom authorAliceP007) (.atom conflictedAliceP007)),
    Clause.imp (.atom conflictedAliceP007)
      (Clause.imp (.atom canReviewAliceP007) (.atom violationAliceP007)) }

/-- **Example 9 (`ex:lp`, `main.tex:816-817`)**: `conflicted(alice, p007)` is derivable from
`conferencePolicy`. -/
theorem conferencePolicy_derives_conflicted :
    Derives conferencePolicy (.atom conflictedAliceP007) := by
  refine derives_backchain₂ ?_
    (derives_fact (a := pcMemberAlice) ?_) (derives_fact (a := authorAliceP007) ?_)
  · simp [conferencePolicy]
  · simp [conferencePolicy]
  · simp [conferencePolicy]

/-- **Example 9 (`ex:lp`, `main.tex:817-820`)**: `violation(alice, p007)` is not yet derivable
from `conferencePolicy` because `canReview(alice, p007)` is a pending decision. -/
theorem conferencePolicy_not_derives_violation :
    ¬ Derives conferencePolicy (.atom violationAliceP007) := by
  intro h
  have hval : (fun n : ℕ => n ≤ 2) violationAliceP007 := by
    refine derives_sound_truthModel h (fun n => n ≤ 2) ?_
    intro D hD
    simp only [conferencePolicy, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · simp [TruthModel, TruthModelEnv, pcMemberAlice]
    · simp [TruthModel, TruthModelEnv, authorAliceP007]
    · intro _ _; simp [TruthModelEnv, conflictedAliceP007]
    · intro _ h3
      simp only [TruthModelEnv, canReviewAliceP007] at h3
      omega
  simp [violationAliceP007] at hval

/-- `conferencePolicy` is consistent (`main.tex:574-575`): it does not support corruption `0`. -/
theorem conferencePolicy_consistent : ¬ Supports conferencePolicy .falsum :=
  fun h => conferencePolicy_not_derives_violation (h violationAliceP007)

/-- Robust implication on `conferencePolicy`: although `canReview(alice, p007)` is pending,
every extension establishing `canReview(alice, p007)` derives `violation(alice, p007)`. -/
theorem conferencePolicy_supports_canReview_imp_violation :
    Supports conferencePolicy (.imp (.atom canReviewAliceP007) (.atom violationAliceP007)) := by
  rw [soundness_and_completeness]
  apply Derives.augment
  have hconf : Derives (insert (.atom canReviewAliceP007) conferencePolicy)
      (.atom conflictedAliceP007) :=
    derives_mono conferencePolicy_derives_conflicted (Finset.subset_insert _ _)
  have hrev : Derives (insert (.atom canReviewAliceP007) conferencePolicy)
      (.atom canReviewAliceP007) :=
    derives_fact (Finset.mem_insert_self _ _)
  refine derives_backchain₂ ?_ hconf hrev
  simp [conferencePolicy]

end ConferenceManagementExample

section SeparationOfDutyExample

variable {Atom : Type u} [DecidableEq Atom] [Infinite Atom]

/-- Direct 3-branch CPS clause from Example 11 (`ex:encoding`, `main.tex:878-883`):
`∀ X. ((c₁ ⊃ X) ⊃ (c₂ ⊃ X) ⊃ (c₃ ⊃ X) ⊃ X)`. -/
@[expose] def tripleOrClause (c₁ c₂ c₃ : Clause Atom 0) : Clause Atom 0 :=
  .all (.imp (.imp c₁.weaken (.var 0))
    (.imp (.imp c₂.weaken (.var 0))
      (.imp (.imp c₃.weaken (.var 0)) (.var 0))))

/-- **Example 11 (`ex:encoding`, `main.tex:870-884`, left-associated)**:
the nested encoding `⌜(φ₁ ⊕ φ₂) ⊕ φ₃⌝` is derivability-equivalent to the flattened 3-branch
CPS clause `∀ X. ((⌜φ₁⌝ ⊃ X) ⊃ (⌜φ₂⌝ ⊃ X) ⊃ (⌜φ₃⌝ ⊃ X) ⊃ X)`. -/
theorem derives_encode_or_triple_left_iff (P : Program Atom)
    (φ₁ φ₂ φ₃ : Formula Atom) :
    Derives P (encode ((φ₁.or φ₂).or φ₃)) ↔
      Derives P (tripleOrClause (encode φ₁) (encode φ₂) (encode φ₃)) := by
  rw [← soundness_and_completeness, supports_or_iff]
  unfold tripleOrClause
  rw [derives_all_iff_forall]
  simp only [Clause.openAtom_imp, Clause.openAtom_weaken, Clause.openAtom_var_zero,
    derives_imp_iff]
  constructor
  · intro hor a
    let C₁ : Clause Atom 0 := (encode φ₁).imp (.atom a)
    let C₂ : Clause Atom 0 := (encode φ₂).imp (.atom a)
    let C₃ : Clause Atom 0 := (encode φ₃).imp (.atom a)
    let Q : Program Atom := insert C₃ (insert C₂ (insert C₁ P))
    have hPQ : P ⊆ Q :=
      Finset.Subset.trans (Finset.subset_insert C₁ P)
        (Finset.Subset.trans (Finset.subset_insert C₂ _) (Finset.subset_insert C₃ _))
    refine hor Q hPQ a ?_ ?_
    · intro Q' hQQ' hΓ
      have h12 : Supports Q' (φ₁.or φ₂) := hΓ (φ₁.or φ₂) (Set.mem_singleton _)
      refine (supports_or_iff Q' φ₁ φ₂).mp h12 Q' (Finset.Subset.refl Q') a ?_ ?_
      · intro R hQ'R hΓ₁
        have hmem : C₁ ∈ R :=
          hQ'R (hQQ' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_self C₁ P))))
        exact derives_backchain hmem (completeness (hΓ₁ φ₁ (Set.mem_singleton φ₁)))
      · intro R hQ'R hΓ₂
        have hmem : C₂ ∈ R :=
          hQ'R (hQQ' (Finset.mem_insert_of_mem (Finset.mem_insert_self C₂ _)))
        exact derives_backchain hmem (completeness (hΓ₂ φ₂ (Set.mem_singleton φ₂)))
    · intro Q' hQQ' hΓ₃
      have hmem : C₃ ∈ Q' := hQQ' (Finset.mem_insert_self C₃ _)
      exact derives_backchain hmem (completeness (hΓ₃ φ₃ (Set.mem_singleton φ₃)))
  · intro htri Q hPQ a h12 h3
    have hinst : Derives
        (insert ((encode φ₃).imp (.atom a))
          (insert ((encode φ₂).imp (.atom a))
            (insert ((encode φ₁).imp (.atom a)) Q)))
        (.atom a) := by
      have hmono := derives_mono (htri a)
        (Finset.insert_subset_insert _
          (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hPQ)))
      exact hmono
    have hC₁ : Derives Q ((encode φ₁).imp (.atom a)) := by
      apply Derives.augment
      refine h12 (insert (encode φ₁) Q) (Finset.subset_insert _ Q) (fun χ hχ => ?_)
      rw [Set.mem_singleton_iff.mp hχ]
      rw [supportsWith_or_iff]
      intro R hsub b hb₁ _
      exact hb₁ R (Finset.Subset.refl R) (fun ψ hψ => by
        rw [Set.mem_singleton_iff.mp hψ]
        exact soundness (derives_of_mem (hsub (Finset.mem_insert_self _ Q))))
    have hC₂ : Derives (insert ((encode φ₁).imp (.atom a)) Q) ((encode φ₂).imp (.atom a)) := by
      apply Derives.augment
      have hsub : Q ⊆ insert (encode φ₂) (insert ((encode φ₁).imp (.atom a)) Q) :=
        Finset.Subset.trans (Finset.subset_insert _ Q) (Finset.subset_insert _ _)
      refine h12 _ hsub (fun χ hχ => ?_)
      rw [Set.mem_singleton_iff.mp hχ]
      rw [supportsWith_or_iff]
      intro R hsubR b _ hb₂
      exact hb₂ R (Finset.Subset.refl R) (fun ψ hψ => by
        rw [Set.mem_singleton_iff.mp hψ]
        exact soundness (derives_of_mem (hsubR (Finset.mem_insert_self _ _))))
    have hC₃ : Derives
        (insert ((encode φ₂).imp (.atom a)) (insert ((encode φ₁).imp (.atom a)) Q))
        ((encode φ₃).imp (.atom a)) := by
      apply Derives.augment
      have hsub : Q ⊆ insert (encode φ₃)
          (insert ((encode φ₂).imp (.atom a)) (insert ((encode φ₁).imp (.atom a)) Q)) :=
        Finset.Subset.trans (Finset.subset_insert _ Q)
          (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _))
      refine h3 _ hsub (fun χ hχ => ?_)
      rw [Set.mem_singleton_iff.mp hχ]
      exact soundness (derives_of_mem (Finset.mem_insert_self _ _))
    exact derives_cut_self hC₁ (derives_cut_self hC₂ (derives_cut_self hC₃ hinst))

/-- **Example 11 (`ex:encoding`, `main.tex:870-884`, right-associated)**:
the nested encoding `⌜φ₁ ⊕ (φ₂ ⊕ φ₃)⌝` is also derivability-equivalent to the flattened
3-branch CPS clause. -/
theorem derives_encode_or_triple_right_iff (P : Program Atom)
    (φ₁ φ₂ φ₃ : Formula Atom) :
    Derives P (encode (φ₁.or (φ₂.or φ₃))) ↔
      Derives P (tripleOrClause (encode φ₁) (encode φ₂) (encode φ₃)) := by
  rw [← soundness_and_completeness, supports_or_iff]
  unfold tripleOrClause
  rw [derives_all_iff_forall]
  simp only [Clause.openAtom_imp, Clause.openAtom_weaken, Clause.openAtom_var_zero,
    derives_imp_iff]
  constructor
  · intro hor a
    let C₁ : Clause Atom 0 := (encode φ₁).imp (.atom a)
    let C₂ : Clause Atom 0 := (encode φ₂).imp (.atom a)
    let C₃ : Clause Atom 0 := (encode φ₃).imp (.atom a)
    let Q : Program Atom := insert C₃ (insert C₂ (insert C₁ P))
    have hPQ : P ⊆ Q :=
      Finset.Subset.trans (Finset.subset_insert C₁ P)
        (Finset.Subset.trans (Finset.subset_insert C₂ _) (Finset.subset_insert C₃ _))
    refine hor Q hPQ a ?_ ?_
    · intro Q' hQQ' hΓ₁
      have hmem : C₁ ∈ Q' :=
        hQQ' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self C₁ P)))
      exact derives_backchain hmem (completeness (hΓ₁ φ₁ (Set.mem_singleton φ₁)))
    · intro Q' hQQ' hΓ
      have h23 : Supports Q' (φ₂.or φ₃) := hΓ (φ₂.or φ₃) (Set.mem_singleton _)
      refine (supports_or_iff Q' φ₂ φ₃).mp h23 Q' (Finset.Subset.refl Q') a ?_ ?_
      · intro R hQ'R hΓ₂
        have hmem : C₂ ∈ R :=
          hQ'R (hQQ' (Finset.mem_insert_of_mem (Finset.mem_insert_self C₂ _)))
        exact derives_backchain hmem (completeness (hΓ₂ φ₂ (Set.mem_singleton φ₂)))
      · intro R hQ'R hΓ₃
        have hmem : C₃ ∈ R := hQ'R (hQQ' (Finset.mem_insert_self C₃ _))
        exact derives_backchain hmem (completeness (hΓ₃ φ₃ (Set.mem_singleton φ₃)))
  · intro htri Q hPQ a h1 h23
    have hinst : Derives
        (insert ((encode φ₃).imp (.atom a))
          (insert ((encode φ₂).imp (.atom a))
            (insert ((encode φ₁).imp (.atom a)) Q)))
        (.atom a) :=
      derives_mono (htri a)
        (Finset.insert_subset_insert _
          (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hPQ)))
    have hC₁ : Derives Q ((encode φ₁).imp (.atom a)) := by
      apply Derives.augment
      refine h1 (insert (encode φ₁) Q) (Finset.subset_insert _ Q) (fun χ hχ => ?_)
      rw [Set.mem_singleton_iff.mp hχ]
      exact soundness (derives_of_mem (Finset.mem_insert_self _ Q))
    have hC₂ : Derives (insert ((encode φ₁).imp (.atom a)) Q) ((encode φ₂).imp (.atom a)) := by
      apply Derives.augment
      have hsub : Q ⊆ insert (encode φ₂) (insert ((encode φ₁).imp (.atom a)) Q) :=
        Finset.Subset.trans (Finset.subset_insert _ Q) (Finset.subset_insert _ _)
      refine h23 _ hsub (fun χ hχ => ?_)
      rw [Set.mem_singleton_iff.mp hχ]
      rw [supportsWith_or_iff]
      intro R hsubR b hb₂ _
      exact hb₂ R (Finset.Subset.refl R) (fun ψ hψ => by
        rw [Set.mem_singleton_iff.mp hψ]
        exact soundness (derives_of_mem (hsubR (Finset.mem_insert_self _ _))))
    have hC₃ : Derives
        (insert ((encode φ₂).imp (.atom a)) (insert ((encode φ₁).imp (.atom a)) Q))
        ((encode φ₃).imp (.atom a)) := by
      apply Derives.augment
      have hsub : Q ⊆ insert (encode φ₃)
          (insert ((encode φ₂).imp (.atom a)) (insert ((encode φ₁).imp (.atom a)) Q)) :=
        Finset.Subset.trans (Finset.subset_insert _ Q)
          (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _))
      refine h23 _ hsub (fun χ hχ => ?_)
      rw [Set.mem_singleton_iff.mp hχ]
      rw [supportsWith_or_iff]
      intro R hsubR b _ hb₃
      exact hb₃ R (Finset.Subset.refl R) (fun ψ hψ => by
        rw [Set.mem_singleton_iff.mp hψ]
        exact soundness (derives_of_mem (hsubR (Finset.mem_insert_self _ _))))
    exact derives_cut_self hC₁ (derives_cut_self hC₂ (derives_cut_self hC₃ hinst))

end SeparationOfDutyExample

section FormalizationNotesCounterexamples

/-- **Counterexample to literal printed Proposition 6 (`prop:monotonicity`, `main.tex:693`)**:
with `\baseext` defined as `\supseteq` (`main.tex:29, 355`), the literal printed antecedent
`P ⊇ Q` (`Q ⊆ P`) does not preserve support: `P = {0}` supports atom `0`, `∅ ⊆ {0}`, yet
`∅` does not support `0`. -/
theorem prop_monotonicity_literal_counterexample :
    ∃ (P Q : Program ℕ) (φ : Formula ℕ), Supports P φ ∧ Q ⊆ P ∧ ¬ Supports Q φ := by
  refine ⟨{Clause.atom 0}, ∅, .atom 0, ?_, Finset.empty_subset _, not_derives_empty_atom 0⟩
  exact derives_fact (Finset.mem_singleton_self _)

/-- **Counterexample to literal printed Lemma 8 (`lem:mono-lp`, `main.tex:792`)**:
under the literal printed antecedent `P ⊇ Q` (`Q ⊆ P`), `P = {0}` derives atom `0` while
`Q = ∅` does not. -/
theorem lem_mono_lp_literal_counterexample :
    ∃ (P Q : Program ℕ) (G : Clause ℕ 0), Derives P G ∧ Q ⊆ P ∧ ¬ Derives Q G := by
  refine ⟨{Clause.atom 0}, ∅, .atom 0, ?_, Finset.empty_subset _, not_derives_empty_atom 0⟩
  exact derives_fact (Finset.mem_singleton_self _)

/-- **Disproof of prose claim on robust conjunction (`main.tex:512-515`)**:
under base-extension semantics, it is impossible for a policy `P` to support `φ` and `ψ`
individually while failing to support `φ ⊗ ψ`. -/
theorem supports_conjunction_prose_disproof {Atom : Type u} [DecidableEq Atom] [Infinite Atom] :
    ¬ ∃ (P : Program Atom) (φ ψ : Formula Atom),
      Supports P φ ∧ Supports P ψ ∧ ¬ Supports P (.and φ ψ) := by
  rintro ⟨P, φ, ψ, hφ, hψ, hnot⟩
  exact hnot (supports_and_of_and hφ hψ)

section LiteralFiveRuleSystems

variable {Atom : Type u} [DecidableEq Atom]

/-- Literal five-rule operational provability from `main.tex:766-777`, featuring depth-1
`Backchain` (`G ⊃ A ∈ P`) and the side condition `β ≠ A` on `Instance` (even omitting the
additional freshness constraint on `β`, which makes non-derivability results strictly
stronger). -/
inductive LiteralDerives : Program Atom → Clause Atom 0 → Prop where
  | fact {P : Program Atom} {a : Atom} :
      Clause.atom a ∈ P → LiteralDerives P (.atom a)
  | backchain {P : Program Atom} {G : Clause Atom 0} {a : Atom} :
      G.imp (.atom a) ∈ P → LiteralDerives P G → LiteralDerives P (.atom a)
  | augment {P : Program Atom} {D G : Clause Atom 0} :
      LiteralDerives (insert D P) G → LiteralDerives P (.imp D G)
  | generic {P : Program Atom} {G : Clause Atom 1} {α : Atom} :
      α ∉ programAtoms P → α ∉ G.atoms →
      LiteralDerives P (G.openAtom α) → LiteralDerives P (.all G)
  | inst {P : Program Atom} {D : Clause Atom 1} {β a : Atom} :
      Clause.all D ∈ P → β ≠ a →
      LiteralDerives (insert (D.openAtom β) P) (.atom a) → LiteralDerives P (.atom a)

/-- Partially restricted system isolating the depth-1 `Backchain` restriction of
`main.tex:768-769` while allowing arbitrary atoms `b` in `Instance`. -/
inductive Depth1Derives : Program Atom → Clause Atom 0 → Prop where
  | fact {P : Program Atom} {a : Atom} :
      Clause.atom a ∈ P → Depth1Derives P (.atom a)
  | backchain {P : Program Atom} {G : Clause Atom 0} {a : Atom} :
      G.imp (.atom a) ∈ P → Depth1Derives P G → Depth1Derives P (.atom a)
  | augment {P : Program Atom} {D G : Clause Atom 0} :
      Depth1Derives (insert D P) G → Depth1Derives P (.imp D G)
  | generic {P : Program Atom} {G : Clause Atom 1} {α : Atom} :
      α ∉ programAtoms P → α ∉ G.atoms →
      Depth1Derives P (G.openAtom α) → Depth1Derives P (.all G)
  | inst {P : Program Atom} {D : Clause Atom 1} {b a : Atom} :
      Clause.all D ∈ P →
      Depth1Derives (insert (D.openAtom b) P) (.atom a) → Depth1Derives P (.atom a)

/-- Partially restricted system isolating the `β ≠ A` side condition on `Instance`
(`main.tex:774-776`) while allowing generalized left-implication `impL`. -/
inductive RestrictedInstDerives : Program Atom → Clause Atom 0 → Prop where
  | fact {P : Program Atom} {a : Atom} :
      Clause.atom a ∈ P → RestrictedInstDerives P (.atom a)
  | impL {P : Program Atom} {G D : Clause Atom 0} {a : Atom} :
      G.imp D ∈ P → RestrictedInstDerives P G →
      RestrictedInstDerives (insert D P) (.atom a) → RestrictedInstDerives P (.atom a)
  | augment {P : Program Atom} {D G : Clause Atom 0} :
      RestrictedInstDerives (insert D P) G → RestrictedInstDerives P (.imp D G)
  | generic {P : Program Atom} {G : Clause Atom 1} {α : Atom} :
      α ∉ programAtoms P → α ∉ G.atoms →
      RestrictedInstDerives P (G.openAtom α) → RestrictedInstDerives P (.all G)
  | inst {P : Program Atom} {D : Clause Atom 1} {β a : Atom} :
      Clause.all D ∈ P → β ≠ a →
      RestrictedInstDerives (insert (D.openAtom β) P) (.atom a) →
      RestrictedInstDerives P (.atom a)

end LiteralFiveRuleSystems

private theorem not_literalDerives_atom_zero {Q : Program ℕ} {G : Clause ℕ 0}
    (h : LiteralDerives Q G) :
    G = .atom 0 →
    (∀ D ∈ Q, D = .all (.var 0) ∨ ∃ b : ℕ, b ≠ 0 ∧ D = .atom b) →
    False := by
  induction h with
  | fact hmem =>
      intro hEq hQ
      cases hEq
      rcases hQ _ hmem with h1 | ⟨b, hb, h2⟩
      · cases h1
      · cases h2; exact hb rfl
  | backchain hmem _ _ =>
      intro hEq hQ
      cases hEq
      rcases hQ _ hmem with h1 | ⟨_, _, h2⟩
      · cases h1
      · cases h2
  | augment _ _ =>
      intro hEq _
      cases hEq
  | generic _ _ _ _ =>
      intro hEq _
      cases hEq
  | @inst P D β a hmem hne _ ih =>
      intro hEq hQ
      cases hEq
      rcases hQ _ hmem with h1 | ⟨_, _, h2⟩
      · cases h1
        refine ih rfl (fun E hE => ?_)
        rcases Finset.mem_insert.mp hE with rfl | hEP
        · exact Or.inr ⟨β, hne, rfl⟩
        · exact hQ E hEP
      · cases h2

private theorem not_restrictedInstDerives_atom_zero {Q : Program ℕ} {G : Clause ℕ 0}
    (h : RestrictedInstDerives Q G) :
    G = .atom 0 →
    (∀ D ∈ Q, D = .all (.var 0) ∨ ∃ b : ℕ, b ≠ 0 ∧ D = .atom b) →
    False := by
  induction h with
  | fact hmem =>
      intro hEq hQ
      cases hEq
      rcases hQ _ hmem with h1 | ⟨b, hb, h2⟩
      · cases h1
      · cases h2; exact hb rfl
  | impL hmem _ _ _ _ =>
      intro hEq hQ
      cases hEq
      rcases hQ _ hmem with h1 | ⟨_, _, h2⟩
      · cases h1
      · cases h2
  | augment _ _ =>
      intro hEq _
      cases hEq
  | generic _ _ _ _ =>
      intro hEq _
      cases hEq
  | @inst P D β a hmem hne _ ih =>
      intro hEq hQ
      cases hEq
      rcases hQ _ hmem with h1 | ⟨_, _, h2⟩
      · cases h1
        refine ih rfl (fun E hE => ?_)
        rcases Finset.mem_insert.mp hE with rfl | hEP
        · exact Or.inr ⟨β, hne, rfl⟩
        · exact hQ E hEP
      · cases h2

/-- **Counterexample to Theorem 12 completeness under literal rules (`main.tex:766-777`)**:
`0 ⇒ 0` (explosion to atom `0`) is vacuously supported by `∅` under `LiteralDerives`, yet
`∅ ⊬_lit ⌜0 ⇒ 0⌝` because literal `Instance` forbids instantiating `X` with the goal atom `0`. -/
theorem literalDerives_completeness_counterexample_falsum_imp :
    SupportsWith (fun Q a => LiteralDerives Q (.atom a)) (∅ : Program ℕ)
      (.imp .falsum (.atom 0)) ∧
    ¬ LiteralDerives (∅ : Program ℕ) (encode (.imp .falsum (.atom 0))) := by
  refine ⟨fun Q _ h0 => h0 0, ?_⟩
  intro h
  cases h with
  | augment h' =>
      refine not_literalDerives_atom_zero h' rfl (fun D hD => ?_)
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hD
      exact Or.inl hD

/-- **Isolated `β ≠ A` `Instance` counterexample (`main.tex:774-776`)**:
even with generalized `impL`, restricting `Instance` to `β ≠ A` breaks completeness of
Theorem 12 on `∅` and `0 ⇒ atom 0`. -/
theorem restrictedInstDerives_completeness_counterexample :
    SupportsWith (fun Q a => RestrictedInstDerives Q (.atom a)) (∅ : Program ℕ)
      (.imp .falsum (.atom 0)) ∧
    ¬ RestrictedInstDerives (∅ : Program ℕ) (encode (.imp .falsum (.atom 0))) := by
  refine ⟨fun Q _ h0 => h0 0, ?_⟩
  intro h
  cases h with
  | augment h' =>
      refine not_restrictedInstDerives_atom_zero h' rfl (fun D hD => ?_)
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hD
      exact Or.inl hD

/-- **Isolated depth-1 `Backchain` counterexample (`main.tex:768-769`)**:
even with unrestricted `Instance`, restricting `Backchain` to single-premise `G ⊃ A ∈ P`
breaks completeness of Theorem 12 on `P = {atom 0, atom 1}` and `atom 0 ⊗ atom 1`. -/
theorem depth1Derives_completeness_counterexample :
    SupportsWith (fun Q a => Depth1Derives Q (.atom a))
      ({Clause.atom 0, Clause.atom 1} : Program ℕ) (.and (.atom 0) (.atom 1)) ∧
    ¬ Depth1Derives ({Clause.atom 0, Clause.atom 1} : Program ℕ)
      (encode (.and (.atom 0) (.atom 1))) := by
  constructor
  · intro Q hPQ a hcond
    refine hcond Q (Finset.Subset.refl Q) ?_ ?_
    · exact Depth1Derives.fact (hPQ (by simp))
    · exact Depth1Derives.fact (hPQ (by simp))
  · intro h
    cases h with
    | @generic _ _ α hαP _ h' =>
        simp only [Clause.openAtom_imp, Clause.openAtom_weaken, Clause.openAtom_var_zero,
          encode_atom] at h'
        cases h' with
        | augment h'' =>
            have hne0 : α ≠ 0 := by
              intro h0
              apply hαP
              subst h0
              exact mem_programAtoms_of_mem (D := Clause.atom 0) (by simp)
                (Finset.mem_singleton_self 0)
            have hne1 : α ≠ 1 := by
              intro h1
              apply hαP
              subst h1
              exact mem_programAtoms_of_mem (D := Clause.atom 1) (by simp)
                (Finset.mem_singleton_self 1)
            cases h'' with
            | fact hmem =>
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2 | h3
                · cases h1
                · cases h2; exact hne0 rfl
                · cases h3; exact hne1 rfl
            | backchain hmem _ =>
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2 | h3
                · cases h1
                · cases h2
                · cases h3
            | inst hmem _ =>
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2 | h3
                · cases h1
                · cases h2
                · cases h3

/-- **Conjunction completeness counterexample under full `LiteralDerives`**:
`{atom 0, atom 1}` supports `atom 0 ⊗ atom 1`, yet `LiteralDerives` cannot derive its
encoding because of depth-1 `Backchain`. -/
theorem literalDerives_completeness_counterexample_and :
    SupportsWith (fun Q a => LiteralDerives Q (.atom a))
      ({Clause.atom 0, Clause.atom 1} : Program ℕ) (.and (.atom 0) (.atom 1)) ∧
    ¬ LiteralDerives ({Clause.atom 0, Clause.atom 1} : Program ℕ)
      (encode (.and (.atom 0) (.atom 1))) := by
  constructor
  · intro Q hPQ a hcond
    refine hcond Q (Finset.Subset.refl Q) ?_ ?_
    · exact LiteralDerives.fact (hPQ (by simp))
    · exact LiteralDerives.fact (hPQ (by simp))
  · intro h
    cases h with
    | @generic _ _ α hαP _ h' =>
        simp only [Clause.openAtom_imp, Clause.openAtom_weaken, Clause.openAtom_var_zero,
          encode_atom] at h'
        cases h' with
        | augment h'' =>
            have hne0 : α ≠ 0 := by
              intro h0
              apply hαP
              subst h0
              exact mem_programAtoms_of_mem (D := Clause.atom 0) (by simp)
                (Finset.mem_singleton_self 0)
            have hne1 : α ≠ 1 := by
              intro h1
              apply hαP
              subst h1
              exact mem_programAtoms_of_mem (D := Clause.atom 1) (by simp)
                (Finset.mem_singleton_self 1)
            cases h'' with
            | fact hmem =>
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2 | h3
                · cases h1
                · cases h2; exact hne0 rfl
                · cases h3; exact hne1 rfl
            | backchain hmem _ =>
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2 | h3
                · cases h1
                · cases h2
                · cases h3
            | inst hmem _ _ =>
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2 | h3
                · cases h1
                · cases h2
                · cases h3

/-- Under literal depth-1 `Backchain` (`main.tex:768-769`), even Example 9 (`ex:lp`,
`main.tex:816-817`) cannot derive `conflicted(alice, p007)` from `conferencePolicy`. -/
theorem conferencePolicy_literal_not_derives_conflicted :
    ¬ LiteralDerives conferencePolicy (.atom conflictedAliceP007) := by
  intro h
  cases h with
  | fact hmem =>
      simp only [conferencePolicy, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3 | h4
      · cases h1
      · cases h2
      · cases h3
      · cases h4
  | backchain hmem _ =>
      simp only [conferencePolicy, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3 | h4
      · cases h1
      · cases h2
      · cases h3
      · cases h4
  | inst hmem _ _ =>
      simp only [conferencePolicy, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3 | h4
      · cases h1
      · cases h2
      · cases h3
      · cases h4

end FormalizationNotesCounterexamples

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness for Proposition 6 (`supports_mono`), Lemma 7
(`derives_cut`), Lemma 8 (`derives_mono`), and Theorem 12 (`soundness_and_completeness`):
on concrete consistent policies `conferencePolicy ⊂ insert (atom canReviewAliceP007)
conferencePolicy`, the robust property `conflicted ⊗ (canReview ⇒ violation)` is supported
in `conferencePolicy`, persists to the strict extension, corresponds to uniform proof-search
of its goal encoding, and triggers `violation` upon extending with `canReview` without
holding beforehand. -/
theorem main_theorems_nonvacuity :
    ∃ (P Q : Program ℕ) (φ : Formula ℕ),
      P ⊆ Q ∧
      ¬ Supports P .falsum ∧
      ¬ Supports P (.atom violationAliceP007) ∧
      Supports Q (.atom violationAliceP007) ∧
      Supports P φ ∧
      Supports Q φ ∧
      Derives P (encode φ) := by
  let P : Program ℕ := conferencePolicy
  let Q : Program ℕ := insert (.atom canReviewAliceP007) conferencePolicy
  let φ : Formula ℕ :=
    .and (.atom conflictedAliceP007)
      (.imp (.atom canReviewAliceP007) (.atom violationAliceP007))
  have hPQ : P ⊆ Q := Finset.subset_insert _ _
  have hPφ : Supports P φ :=
    supports_and_of_and conferencePolicy_derives_conflicted
      conferencePolicy_supports_canReview_imp_violation
  have hQviol : Supports Q (.atom violationAliceP007) :=
    conferencePolicy_supports_canReview_imp_violation Q hPQ
      (derives_fact (Finset.mem_insert_self _ _))
  exact ⟨P, Q, φ, hPQ, conferencePolicy_consistent, conferencePolicy_not_derives_violation,
    hQviol, hPφ, supports_mono hPφ hPQ, completeness hPφ⟩

end NonVacuityWitness

end Papers.arxiv_2603_13181
