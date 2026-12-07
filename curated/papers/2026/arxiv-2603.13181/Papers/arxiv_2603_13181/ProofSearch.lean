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

public import Papers.arxiv_2603_13181.Language
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Insert

/-! # Uniform Proof-Search, Cut Elimination, and Monotonicity

This module formalizes the operational semantics of the nested clausal logic programming
policy language of Alexander V. Gheorghiu, *Verification of Robust Properties for Access
Control Policies* (`arXiv:2603.13181`), Section 4.1 (`main.tex:740-797`):

- `Derives` and `Focus`: Miller et al.'s uniform proof-search relation `P ⊢_O G` and focused
  backchaining judgment `P; D ≫ A` for `H ::= A | H ⊃ H | ∀ X. H`.
- `ExtDerives`: the equivalent five-rule program-extending formulation (`Fact`, generalized
  `Backchain`/left-implication, `Augment`, `Generic`, and unrestricted `Instance`).
- `IntuitDerives`: standard intuitionistic natural deduction for this fragment, verifying the
  uniform-proof adequacy claim of `main.tex:779-781`.

## Main definitions

- `Derives`, `Focus`: mutually inductive uniform proof-search judgments.
- `ExtDerives`: five-rule program-extending uniform proof-search judgment.
- `IntuitDerives`: intuitionistic natural deduction judgment for `Clause Atom 0`.

## Main results

- `derives_mono` (Lemma 8, `lem:mono-lp`, `main.tex:790-794`, repaired extension direction
  `P ⊆ Q`): monotonicity of uniform proof-search under policy extension.
- `derives_cut` (Lemma 7, `lem:cut`, `main.tex:784-788`): cut admissibility via predicative
  structural cut elimination on clause size.
- `derives_of_mem`: identity / reflexivity (`D ∈ P → Derives P D`).
- `extDerives_iff_derives`: equivalence of `ExtDerives` and `Derives`.
- `intuitDerives_iff_derives`: uniform-proof adequacy (`IntuitDerives P G ↔ Derives P G`,
  `main.tex:779-781`).
-/

public section

namespace Papers.arxiv_2603_13181

universe u

section UniformProofSearch

variable {Atom : Type u} [DecidableEq Atom]

mutual
  /-- Uniform proof-search provability `P ⊢_O G` (`main.tex:760-781`, Miller et al. 1991).
  Non-atomic goals are decomposed by their right-introduction rules (`augment`, `generic`),
  and the program `P` is consulted only at atomic goals (`decide`), focusing on a clause
  `D ∈ P` via `Focus`. -/
  inductive Derives : Program Atom → Clause Atom 0 → Prop where
    /-- Focus on a program clause `D ∈ P` to prove an atomic goal `a`. -/
    | decide {P : Program Atom} {D : Clause Atom 0} {a : Atom} :
        D ∈ P → Focus P D a → Derives P (.atom a)
    /-- Right introduction for implication (`Augment`, `main.tex:770-771`). -/
    | augment {P : Program Atom} {D G : Clause Atom 0} :
        Derives (insert D P) G → Derives P (.imp D G)
    /-- Right introduction for atomic universal quantification (`Generic`, `main.tex:772-773`),
    introducing a fresh eigenvariable atom `α` not occurring in `P` or `G`. -/
    | generic {P : Program Atom} {G : Clause Atom 1} {α : Atom} :
        α ∉ programAtoms P → α ∉ G.atoms →
        Derives P (G.openAtom α) → Derives P (.all G)

  /-- Focused backchaining `P; D ≫ a` decomposing a selected program clause `D` down to an
  atomic goal `a`. -/
  inductive Focus : Program Atom → Clause Atom 0 → Atom → Prop where
    /-- Atomic match (`Fact`, `main.tex:767`). -/
    | init {P : Program Atom} {a : Atom} :
        Focus P (.atom a) a
    /-- Left implication / backchaining step (`Backchain`, generalized from `main.tex:768-769`
    to curried/nested clauses). -/
    | impL {P : Program Atom} {G D : Clause Atom 0} {a : Atom} :
        Derives P G → Focus P D a → Focus P (.imp G D) a
    /-- Left instantiation of an atomic universal quantifier with an arbitrary atom `b`
    (`Instance`, repaired from `main.tex:774-776`). -/
    | allL {P : Program Atom} {D : Clause Atom 1} {b a : Atom} :
        Focus P (D.openAtom b) a → Focus P (.all D) a
end

/-- `Fact` (`main.tex:767`): any atom belonging to `P` is derivable. -/
theorem derives_fact {P : Program Atom} {a : Atom} (h : Clause.atom a ∈ P) :
    Derives P (.atom a) :=
  Derives.decide h Focus.init

/-- Single-premise `Backchain` (`main.tex:768-769`): if `G ⊃ a ∈ P` and `P ⊢_O G`, then
`P ⊢_O a`. -/
theorem derives_backchain {P : Program Atom} {G : Clause Atom 0} {a : Atom}
    (hmem : G.imp (.atom a) ∈ P) (hG : Derives P G) :
    Derives P (.atom a) :=
  Derives.decide hmem (Focus.impL hG Focus.init)

/-- Two-premise curried backchaining: if `G₁ ⊃ G₂ ⊃ a ∈ P` and both `G₁, G₂` are derivable,
then `a` is derivable (used in Example 9 and the conjunction case of Theorem 12). -/
theorem derives_backchain₂ {P : Program Atom} {G₁ G₂ : Clause Atom 0} {a : Atom}
    (hmem : G₁.imp (G₂.imp (.atom a)) ∈ P) (h₁ : Derives P G₁) (h₂ : Derives P G₂) :
    Derives P (.atom a) :=
  Derives.decide hmem (Focus.impL h₁ (Focus.impL h₂ Focus.init))

/-- Inversion of `Augment` (`main.tex:770-771`): `P ⊢_O D ⊃ G` iff `P ∪ {D} ⊢_O G`. -/
theorem derives_imp_iff {P : Program Atom} {D G : Clause Atom 0} :
    Derives P (.imp D G) ↔ Derives (insert D P) G := by
  constructor
  · intro h
    cases h with
    | augment h' => exact h'
  · exact Derives.augment

/-- Inversion of `Generic` (`main.tex:772-773`) with existential fresh eigenvariable. -/
theorem derives_all_iff_fresh {P : Program Atom} {G : Clause Atom 1} :
    Derives P (.all G) ↔
      ∃ α : Atom, α ∉ programAtoms P ∧ α ∉ G.atoms ∧ Derives P (G.openAtom α) := by
  constructor
  · intro h
    cases h with
    | generic hP hG h' => exact ⟨_, hP, hG, h'⟩
  · rintro ⟨α, hP, hG, h'⟩
    exact Derives.generic hP hG h'

mutual
  private theorem derives_mono_rename_aux [Infinite Atom]
      {P : Program Atom} {G : Clause Atom 0}
      (h : Derives P G) {Q : Program Atom} (σ : Atom → Atom)
      (hsub : renameProgram σ P ⊆ Q) : Derives Q (G.renameAtoms σ) := by
    match h with
    | .decide hD hf =>
        exact Derives.decide (hsub (mem_renameProgram_of_mem σ hD))
          (focus_mono_rename_aux hf σ hsub)
    | .augment h' =>
        apply Derives.augment
        refine derives_mono_rename_aux h' σ ?_
        rw [renameProgram_insert]
        exact Finset.insert_subset_insert _ hsub
    | @Derives.generic _ _ _ G' α hαP hαG h' =>
        obtain ⟨β, hβ⟩ := Infinite.exists_notMem_finset
          (programAtoms Q ∪ (G'.renameAtoms σ).atoms)
        have hβQ : β ∉ programAtoms Q := fun hb => hβ (Finset.mem_union_left _ hb)
        have hβG : β ∉ (G'.renameAtoms σ).atoms := fun hb => hβ (Finset.mem_union_right _ hb)
        let τ : Atom → Atom := Function.update σ α β
        have hsub' : renameProgram τ P ⊆ Q := by
          rw [renameProgram_update_of_notMem σ hαP]
          exact hsub
        have hopen : (G'.openAtom α).renameAtoms τ = (G'.renameAtoms σ).openAtom β := by
          rw [Clause.renameAtoms_openAtom]
          simp only [τ, Function.update_self]
          rw [Clause.renameAtoms_update_of_notMem σ hαG]
        have hder : Derives Q ((G'.renameAtoms σ).openAtom β) := by
          rw [← hopen]
          exact derives_mono_rename_aux h' τ hsub'
        exact Derives.generic hβQ hβG hder

  private theorem focus_mono_rename_aux [Infinite Atom]
      {P : Program Atom} {D : Clause Atom 0} {a : Atom}
      (hf : Focus P D a) {Q : Program Atom} (σ : Atom → Atom)
      (hsub : renameProgram σ P ⊆ Q) : Focus Q (D.renameAtoms σ) (σ a) := by
    match hf with
    | .init => exact Focus.init
    | .impL hG hf' =>
        exact Focus.impL (derives_mono_rename_aux hG σ hsub)
          (focus_mono_rename_aux hf' σ hsub)
    | @Focus.allL _ _ _ D' b _ hf' =>
        apply Focus.allL (b := σ b)
        rw [← Clause.renameAtoms_openAtom]
        exact focus_mono_rename_aux hf' σ hsub
end

section InfiniteAtom

variable [Infinite Atom]

/-- **Lemma 8 (Monotonicity of Logic Programming)** (`lem:mono-lp`, `main.tex:790-794`, repaired
extension direction `P ⊆ Q`, i.e., `Q ⊇ P`): if `P ⊢_O G` and `P ⊆ Q`, then `Q ⊢_O G`. -/
theorem derives_mono {P Q : Program Atom} {G : Clause Atom 0}
    (hG : Derives P G) (hPQ : P ⊆ Q) : Derives Q G := by
  have h := derives_mono_rename_aux hG id (by simpa using hPQ)
  simpa using h

/-- Monotonicity of focused backchaining under policy extension. -/
theorem focus_mono {P Q : Program Atom} {D : Clause Atom 0} {a : Atom}
    (hf : Focus P D a) (hPQ : P ⊆ Q) : Focus Q D a := by
  have h := focus_mono_rename_aux hf id (by simpa using hPQ)
  simpa using h

/-- Uniform proof-search is equivariant under arbitrary (not necessarily injective) atom
renamings `σ : Atom → Atom`. -/
theorem derives_rename (σ : Atom → Atom) {P : Program Atom} {G : Clause Atom 0}
    (hG : Derives P G) : Derives (renameProgram σ P) (G.renameAtoms σ) :=
  derives_mono_rename_aux hG σ (Finset.Subset.refl _)

/-- Focused backchaining is equivariant under arbitrary atom renamings `σ : Atom → Atom`. -/
theorem focus_rename (σ : Atom → Atom) {P : Program Atom} {D : Clause Atom 0} {a : Atom}
    (hf : Focus P D a) : Focus (renameProgram σ P) (D.renameAtoms σ) (σ a) :=
  focus_mono_rename_aux hf σ (Finset.Subset.refl _)

/-- Instantiation elimination for `Generic`: if `P ⊢_O ∀ X. G`, then `P ⊢_O G[b/X]` for every
ground atom `b`. -/
theorem derives_all_elim {P : Program Atom} {G : Clause Atom 1}
    (h : Derives P (.all G)) (b : Atom) : Derives P (G.openAtom b) := by
  rcases derives_all_iff_fresh.mp h with ⟨α, hαP, hαG, h'⟩
  have hren := derives_rename (Function.update id α b) h'
  rw [renameProgram_update_id_of_notMem hαP, Clause.renameAtoms_openAtom,
    Function.update_self, Clause.renameAtoms_update_id_of_notMem hαG] at hren
  exact hren

/-- Characterization of universally quantified goals: `P ⊢_O ∀ X. G` iff `P ⊢_O G[b/X]` for
every atom `b`. -/
theorem derives_all_iff_forall {P : Program Atom} {G : Clause Atom 1} :
    Derives P (.all G) ↔ ∀ b : Atom, Derives P (G.openAtom b) := by
  constructor
  · exact derives_all_elim
  · intro hall
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset (programAtoms P ∪ G.atoms)
    exact Derives.generic
      (fun h => hα (Finset.mem_union_left _ h))
      (fun h => hα (Finset.mem_union_right _ h))
      (hall α)

/-- Helper for identity (`derives_of_mem`): any clause whose focused consequences are all
derivable in every extension of `P` is itself derivable from `P`. -/
private theorem derives_of_focus_closed :
    ∀ (n : ℕ) {D : Clause Atom 0}, D.size ≤ n →
      ∀ {P : Program Atom},
        (∀ {Q : Program Atom} {a : Atom}, P ⊆ Q → Focus Q D a → Derives Q (.atom a)) →
        Derives P D := by
  intro n
  induction n with
  | zero =>
      intro D hsz
      cases D with
      | atom _ => simp at hsz
      | var i => exact Fin.elim0 i
      | imp _ _ => simp at hsz
      | all _ => simp at hsz
  | succ k ih =>
      intro D hsz P hclosed
      cases D with
      | atom a =>
          exact hclosed (Finset.Subset.refl P) Focus.init
      | var i =>
          exact Fin.elim0 i
      | imp D₁ D₂ =>
          have hsz₁ : D₁.size ≤ k := by
            simp only [Clause.size_imp] at hsz
            omega
          have hsz₂ : D₂.size ≤ k := by
            simp only [Clause.size_imp] at hsz
            omega
          apply Derives.augment
          refine ih hsz₂ (fun {Q} {a} hsub hf₂ => ?_)
          have hD₁ : Derives Q D₁ :=
            ih hsz₁ (fun {R} {b} hQR hf₁ =>
              Derives.decide (hQR (hsub (Finset.mem_insert_self D₁ P))) hf₁)
          exact hclosed (Finset.Subset.trans (Finset.subset_insert D₁ P) hsub)
            (Focus.impL hD₁ hf₂)
      | all D₁ =>
          have hsz₁ : ∀ b : Atom, (D₁.openAtom b).size ≤ k := by
            intro b
            simp only [Clause.size_openAtom]
            simp only [Clause.size_all] at hsz
            omega
          refine derives_all_iff_forall.mpr (fun b => ?_)
          refine ih (hsz₁ b) (fun {Q} {a} hsub hf => ?_)
          exact hclosed hsub (Focus.allL hf)

/-- **Identity** (generalized `Fact`): every clause `D ∈ P` (not merely atomic facts) is
derivable from `P`. -/
theorem derives_of_mem {P : Program Atom} {D : Clause Atom 0} (hD : D ∈ P) :
    Derives P D :=
  derives_of_focus_closed D.size (Nat.le_refl _)
    (fun hsub hf => Derives.decide (hsub hD) hf)

end InfiniteAtom

mutual
  private theorem derives_context_cut [Infinite Atom] {D : Clause Atom 0} {P : Program Atom}
      (hprinc : ∀ {P' : Program Atom} {a : Atom},
        Derives P' D → Focus P' D a → Derives P' (.atom a))
      (hPD : Derives P D)
      {R : Program Atom} {G : Clause Atom 0} (hRG : Derives R G)
      {Q : Program Atom} (σ : Atom → Atom)
      (hcov : ∀ x ∈ R, x.renameAtoms σ = D ∨ x.renameAtoms σ ∈ Q) :
      Derives (Q ∪ P) (G.renameAtoms σ) := by
    match hRG with
    | .decide hE hf =>
        have hf' := focus_context_cut hprinc hPD hf σ hcov
        rcases hcov _ hE with hEq | hmem
        · rw [hEq] at hf'
          exact hprinc (derives_mono hPD Finset.subset_union_right) hf'
        · exact Derives.decide (Finset.mem_union_left P hmem) hf'
    | @Derives.augment _ _ _ E _ h' =>
        apply Derives.augment
        have hcov' : ∀ x ∈ insert E R,
            x.renameAtoms σ = D ∨ x.renameAtoms σ ∈ insert (E.renameAtoms σ) Q := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxR
          · exact Or.inr (Finset.mem_insert_self _ _)
          · rcases hcov x hxR with hEq | hQ
            · exact Or.inl hEq
            · exact Or.inr (Finset.mem_insert_of_mem hQ)
        have hres := derives_context_cut hprinc hPD h' σ hcov'
        rwa [Finset.insert_union] at hres
    | @Derives.generic _ _ _ G' α hαR hαG h' =>
        obtain ⟨β, hβ⟩ := Infinite.exists_notMem_finset
          (programAtoms (Q ∪ P) ∪ (G'.renameAtoms σ).atoms)
        have hβQP : β ∉ programAtoms (Q ∪ P) :=
          fun hb => hβ (Finset.mem_union_left _ hb)
        have hβG : β ∉ (G'.renameAtoms σ).atoms :=
          fun hb => hβ (Finset.mem_union_right _ hb)
        let τ : Atom → Atom := Function.update σ α β
        have hcov' : ∀ x ∈ R, x.renameAtoms τ = D ∨ x.renameAtoms τ ∈ Q := by
          intro x hx
          have hαx : α ∉ x.atoms := notMem_atoms_of_notMem_programAtoms hαR hx
          rw [Clause.renameAtoms_update_of_notMem σ hαx]
          exact hcov x hx
        have hopen : (G'.openAtom α).renameAtoms τ = (G'.renameAtoms σ).openAtom β := by
          rw [Clause.renameAtoms_openAtom]
          simp only [τ, Function.update_self]
          rw [Clause.renameAtoms_update_of_notMem σ hαG]
        have hder : Derives (Q ∪ P) ((G'.renameAtoms σ).openAtom β) := by
          rw [← hopen]
          exact derives_context_cut hprinc hPD h' τ hcov'
        exact Derives.generic hβQP hβG hder

  private theorem focus_context_cut [Infinite Atom] {D : Clause Atom 0} {P : Program Atom}
      (hprinc : ∀ {P' : Program Atom} {a : Atom},
        Derives P' D → Focus P' D a → Derives P' (.atom a))
      (hPD : Derives P D)
      {R : Program Atom} {E : Clause Atom 0} {a : Atom} (hf : Focus R E a)
      {Q : Program Atom} (σ : Atom → Atom)
      (hcov : ∀ x ∈ R, x.renameAtoms σ = D ∨ x.renameAtoms σ ∈ Q) :
      Focus (Q ∪ P) (E.renameAtoms σ) (σ a) := by
    match hf with
    | .init => exact Focus.init
    | .impL hG hf' =>
        exact Focus.impL (derives_context_cut hprinc hPD hG σ hcov)
          (focus_context_cut hprinc hPD hf' σ hcov)
    | @Focus.allL _ _ _ E' b _ hf' =>
        apply Focus.allL (b := σ b)
        rw [← Clause.renameAtoms_openAtom]
        exact focus_context_cut hprinc hPD hf' σ hcov
end

section CutElim

variable [Infinite Atom]

/-- Principal focus-cut proved by strong induction on cut-clause size `D.size`. -/
private theorem derives_principal_cut :
    ∀ (n : ℕ) {D : Clause Atom 0}, D.size ≤ n →
      ∀ {P : Program Atom} {a : Atom},
        Derives P D → Focus P D a → Derives P (.atom a) := by
  intro n
  induction n with
  | zero =>
      intro D hsz
      cases D with
      | atom _ => simp at hsz
      | var i => exact Fin.elim0 i
      | imp _ _ => simp at hsz
      | all _ => simp at hsz
  | succ k ih =>
      intro D hsz P a hPD hf
      cases D with
      | atom b =>
          cases hf
          exact hPD
      | var i =>
          exact Fin.elim0 i
      | imp D₁ D₂ =>
          have hsz₁ : D₁.size ≤ k := by
            simp only [Clause.size_imp] at hsz
            omega
          have hsz₂ : D₂.size ≤ k := by
            simp only [Clause.size_imp] at hsz
            omega
          cases hf with
          | impL hD₁ hf₂ =>
              have hD₂_ins : Derives (insert D₁ P) D₂ := derives_imp_iff.mp hPD
              have hD₂ : Derives (P ∪ P) D₂ := by
                have h := derives_context_cut (ih hsz₁) hD₁ hD₂_ins id (fun x hx => by
                  simp only [Clause.renameAtoms_id]
                  rcases Finset.mem_insert.mp hx with rfl | hxP
                  · exact Or.inl rfl
                  · exact Or.inr hxP)
                simpa using h
              rw [Finset.union_idempotent] at hD₂
              exact ih hsz₂ hD₂ hf₂
      | all D₁ =>
          cases hf with
          | @allL _ _ b _ hf₁ =>
              have hsz₁ : (D₁.openAtom b).size ≤ k := by
                simp only [Clause.size_openAtom]
                simp only [Clause.size_all] at hsz
                omega
              exact ih hsz₁ (derives_all_elim hPD b) hf₁

/-- **Lemma 7 (Cut)** (`lem:cut`, `main.tex:784-788`):
if `P ⊢_O D` and `Q ∪ {D} ⊢_O G`, then `Q ∪ P ⊢_O G`. -/
theorem derives_cut {P Q : Program Atom} {D G : Clause Atom 0}
    (hD : Derives P D) (hG : Derives (insert D Q) G) :
    Derives (Q ∪ P) G := by
  have hres := derives_context_cut (derives_principal_cut D.size (Nat.le_refl _)) hD hG id
    (fun x hx => by
      simp only [Clause.renameAtoms_id]
      rcases Finset.mem_insert.mp hx with rfl | hxQ
      · exact Or.inl rfl
      · exact Or.inr hxQ)
  simpa using hres

/-- Same-program cut: if `P ⊢_O D` and `P ∪ {D} ⊢_O G`, then `P ⊢_O G`. -/
theorem derives_cut_self {P : Program Atom} {D G : Clause Atom 0}
    (hD : Derives P D) (hG : Derives (insert D P) G) :
    Derives P G := by
  simpa [Finset.union_idempotent] using derives_cut hD hG

/-- Modus ponens for uniform proof-search: if `P ⊢_O D ⊃ G` and `P ⊢_O D`, then `P ⊢_O G`. -/
theorem derives_mp {P : Program Atom} {D G : Clause Atom 0}
    (himp : Derives P (.imp D G)) (hD : Derives P D) :
    Derives P G :=
  derives_cut_self hD (derives_imp_iff.mp himp)

/-- Repaired `Instance` rule (cf. `main.tex:774-776`, allowing any atom `b` including `a`):
if `∀ X. D ∈ P` and `P ∪ {D[b/X]} ⊢_O a`, then `P ⊢_O a`. -/
theorem derives_instance {P : Program Atom} {D : Clause Atom 1} {b a : Atom}
    (hmem : Clause.all D ∈ P) (h : Derives (insert (D.openAtom b) P) (.atom a)) :
    Derives P (.atom a) :=
  derives_cut_self (derives_all_elim (derives_of_mem hmem) b) h

/-- Generalized left-implication / backchaining rule: if `G ⊃ D ∈ P`, `P ⊢_O G`, and
`P ∪ {D} ⊢_O a`, then `P ⊢_O a`. -/
theorem derives_impL {P : Program Atom} {G D : Clause Atom 0} {a : Atom}
    (hmem : G.imp D ∈ P) (hG : Derives P G) (hD : Derives (insert D P) (.atom a)) :
    Derives P (.atom a) :=
  derives_cut_self (derives_mp (derives_of_mem hmem) hG) hD

/-- Atomic CPS stability for arbitrary closed clauses:
`P ⊢_O ∀ X. ((G ⊃ X) ⊃ X)` iff `P ⊢_O G`. -/
theorem derives_atomic_cps_iff :
    ∀ (n : ℕ) {G : Clause Atom 0}, G.size ≤ n →
      ∀ {P : Program Atom},
        Derives P (.all (.imp (.imp G.weaken (.var 0)) (.var 0))) ↔ Derives P G := by
  intro n
  induction n with
  | zero =>
      intro G hsz
      cases G with
      | atom _ => simp at hsz
      | var i => exact Fin.elim0 i
      | imp _ _ => simp at hsz
      | all _ => simp at hsz
  | succ k ih =>
      intro G hsz P
      constructor
      · intro hcps
        cases G with
        | atom a =>
            have hinst0 := derives_all_elim hcps a
            simp only [Clause.openAtom_imp, Clause.openAtom_weaken, Clause.openAtom_var_zero]
              at hinst0
            have hinst := derives_imp_iff.mp hinst0
            have hrefl : Derives P (.imp (.atom a) (.atom a)) :=
              Derives.augment (derives_fact (Finset.mem_insert_self _ _))
            exact derives_cut_self hrefl hinst
        | var i =>
            exact Fin.elim0 i
        | imp G₁ G₂ =>
            have hsz₂ : G₂.size ≤ k := by
              simp only [Clause.size_imp] at hsz
              omega
            apply Derives.augment
            refine (ih hsz₂).mp ?_
            refine derives_all_iff_forall.mpr (fun a => ?_)
            simp only [Clause.openAtom_imp, Clause.openAtom_weaken, Clause.openAtom_var_zero]
            apply Derives.augment
            have hinst0 := derives_all_elim
              (derives_mono hcps
                (Finset.Subset.trans (Finset.subset_insert G₁ P)
                  (Finset.subset_insert (G₂.imp (.atom a)) (insert G₁ P)))) a
            simp only [Clause.openAtom_imp, Clause.openAtom_weaken, Clause.openAtom_var_zero]
              at hinst0
            have hinst := derives_imp_iff.mp hinst0
            have hcont : Derives (insert (G₂.imp (.atom a)) (insert G₁ P))
                ((G₁.imp G₂).imp (.atom a)) := by
              apply Derives.augment
              have hG₁ : Derives (insert (G₁.imp G₂)
                  (insert (G₂.imp (.atom a)) (insert G₁ P))) G₁ :=
                derives_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
              have hG₁G₂ : Derives (insert (G₁.imp G₂)
                  (insert (G₂.imp (.atom a)) (insert G₁ P))) (G₁.imp G₂) :=
                derives_of_mem (Finset.mem_insert_self _ _)
              have hG₂ : Derives (insert (G₁.imp G₂)
                  (insert (G₂.imp (.atom a)) (insert G₁ P))) G₂ :=
                derives_mp hG₁G₂ hG₁
              exact derives_backchain
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hG₂
            exact derives_cut_self hcont hinst
        | all G₁ =>
            refine derives_all_iff_forall.mpr (fun b => ?_)
            have hsz₁ : (G₁.openAtom b).size ≤ k := by
              simp only [Clause.size_openAtom]
              simp only [Clause.size_all] at hsz
              omega
            refine (ih hsz₁).mp ?_
            refine derives_all_iff_forall.mpr (fun a => ?_)
            simp only [Clause.openAtom_imp, Clause.openAtom_weaken, Clause.openAtom_var_zero]
            apply Derives.augment
            have hinst0 := derives_all_elim
              (derives_mono hcps (Finset.subset_insert ((G₁.openAtom b).imp (.atom a)) P)) a
            simp only [Clause.openAtom_imp, Clause.openAtom_weaken, Clause.openAtom_var_zero]
              at hinst0
            have hinst := derives_imp_iff.mp hinst0
            have hcont : Derives (insert ((G₁.openAtom b).imp (.atom a)) P)
                ((Clause.all G₁).imp (.atom a)) := by
              apply Derives.augment
              have hall : Derives (insert (Clause.all G₁)
                  (insert ((G₁.openAtom b).imp (.atom a)) P)) (.all G₁) :=
                derives_of_mem (Finset.mem_insert_self _ _)
              exact derives_backchain
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                (derives_all_elim hall b)
            exact derives_cut_self hcont hinst
      · intro hG
        refine derives_all_iff_forall.mpr (fun a => ?_)
        simp only [Clause.openAtom_imp, Clause.openAtom_weaken, Clause.openAtom_var_zero]
        apply Derives.augment
        exact derives_backchain (Finset.mem_insert_self _ _)
          (derives_mono hG (Finset.subset_insert _ P))

end CutElim

end UniformProofSearch

section EquivalentSystems

variable {Atom : Type u} [DecidableEq Atom]

/-- Program-extending five-rule uniform proof-search (repaired from `main.tex:766-777` by
generalizing `Backchain` to arbitrary implication conclusions `G ⊃ D ∈ P` and allowing any
atom `b` in `Instance`). -/
inductive ExtDerives : Program Atom → Clause Atom 0 → Prop where
  /-- Atomic fact lookup (`Fact`). -/
  | fact {P : Program Atom} {a : Atom} :
      Clause.atom a ∈ P → ExtDerives P (.atom a)
  /-- Generalized backchaining / left implication. -/
  | impL {P : Program Atom} {G D : Clause Atom 0} {a : Atom} :
      G.imp D ∈ P → ExtDerives P G → ExtDerives (insert D P) (.atom a) →
      ExtDerives P (.atom a)
  /-- Right introduction for implication (`Augment`). -/
  | augment {P : Program Atom} {D G : Clause Atom 0} :
      ExtDerives (insert D P) G → ExtDerives P (.imp D G)
  /-- Right introduction for universal quantification (`Generic`). -/
  | generic {P : Program Atom} {G : Clause Atom 1} {α : Atom} :
      α ∉ programAtoms P → α ∉ G.atoms →
      ExtDerives P (G.openAtom α) → ExtDerives P (.all G)
  /-- Left instantiation of an atomic quantifier with an arbitrary atom `b` (`Instance`). -/
  | inst {P : Program Atom} {D : Clause Atom 1} {b a : Atom} :
      Clause.all D ∈ P → ExtDerives (insert (D.openAtom b) P) (.atom a) →
      ExtDerives P (.atom a)

/-- Standard intuitionistic natural deduction for the second-order atomic clausal fragment
`H ::= A | H ⊃ H | ∀ X. H` (cf. Miller et al. 1991, cited at `main.tex:779-781`). -/
inductive IntuitDerives : Program Atom → Clause Atom 0 → Prop where
  /-- Hypothesis assumption rule. -/
  | ax {P : Program Atom} {D : Clause Atom 0} :
      D ∈ P → IntuitDerives P D
  /-- Implication introduction. -/
  | impI {P : Program Atom} {D G : Clause Atom 0} :
      IntuitDerives (insert D P) G → IntuitDerives P (.imp D G)
  /-- Implication elimination (modus ponens). -/
  | impE {P : Program Atom} {D G : Clause Atom 0} :
      IntuitDerives P (.imp D G) → IntuitDerives P D → IntuitDerives P G
  /-- Atomic universal introduction with fresh eigenvariable `α`. -/
  | allI {P : Program Atom} {G : Clause Atom 1} {α : Atom} :
      α ∉ programAtoms P → α ∉ G.atoms →
      IntuitDerives P (G.openAtom α) → IntuitDerives P (.all G)
  /-- Atomic universal elimination with an arbitrary atom `b`. -/
  | allE {P : Program Atom} {G : Clause Atom 1} (b : Atom) :
      IntuitDerives P (.all G) → IntuitDerives P (G.openAtom b)

mutual
  private theorem derives_to_extDerives_aux [Infinite Atom]
      {P : Program Atom} {G : Clause Atom 0}
      (h : Derives P G) {Q : Program Atom} (σ : Atom → Atom)
      (hsub : renameProgram σ P ⊆ Q) : ExtDerives Q (G.renameAtoms σ) := by
    match h with
    | .decide hD hf =>
        exact focus_to_extDerives_aux hf σ hsub (hsub (mem_renameProgram_of_mem σ hD))
    | .augment h' =>
        apply ExtDerives.augment
        refine derives_to_extDerives_aux h' σ ?_
        rw [renameProgram_insert]
        exact Finset.insert_subset_insert _ hsub
    | @Derives.generic _ _ _ G' α hαP hαG h' =>
        obtain ⟨β, hβ⟩ := Infinite.exists_notMem_finset
          (programAtoms Q ∪ (G'.renameAtoms σ).atoms)
        have hβQ : β ∉ programAtoms Q := fun hb => hβ (Finset.mem_union_left _ hb)
        have hβG : β ∉ (G'.renameAtoms σ).atoms := fun hb => hβ (Finset.mem_union_right _ hb)
        let τ : Atom → Atom := Function.update σ α β
        have hsub' : renameProgram τ P ⊆ Q := by
          rw [renameProgram_update_of_notMem σ hαP]
          exact hsub
        have hopen : (G'.openAtom α).renameAtoms τ = (G'.renameAtoms σ).openAtom β := by
          rw [Clause.renameAtoms_openAtom]
          simp only [τ, Function.update_self]
          rw [Clause.renameAtoms_update_of_notMem σ hαG]
        have hder : ExtDerives Q ((G'.renameAtoms σ).openAtom β) := by
          rw [← hopen]
          exact derives_to_extDerives_aux h' τ hsub'
        exact ExtDerives.generic hβQ hβG hder

  private theorem focus_to_extDerives_aux [Infinite Atom]
      {P : Program Atom} {D : Clause Atom 0} {a : Atom}
      (hf : Focus P D a) {Q : Program Atom} (σ : Atom → Atom)
      (hsub : renameProgram σ P ⊆ Q) (hmem : D.renameAtoms σ ∈ Q) :
      ExtDerives Q (.atom (σ a)) := by
    match hf with
    | .init => exact ExtDerives.fact hmem
    | .impL hG hf' =>
        exact ExtDerives.impL hmem (derives_to_extDerives_aux hG σ hsub)
          (focus_to_extDerives_aux hf' σ
            (Finset.Subset.trans hsub (Finset.subset_insert _ Q))
            (Finset.mem_insert_self _ Q))
    | @Focus.allL _ _ _ D' b _ hf' =>
        apply ExtDerives.inst (b := σ b) hmem
        refine focus_to_extDerives_aux hf' σ
          (Finset.Subset.trans hsub (Finset.subset_insert _ Q)) ?_
        rw [Clause.renameAtoms_openAtom]
        exact Finset.mem_insert_self _ Q
end

mutual
  private theorem derives_to_intuit {P : Program Atom} {G : Clause Atom 0}
      (h : Derives P G) : IntuitDerives P G := by
    match h with
    | .decide hD hf => exact focus_to_intuit hf (IntuitDerives.ax hD)
    | .augment h' => exact IntuitDerives.impI (derives_to_intuit h')
    | .generic hP hG h' => exact IntuitDerives.allI hP hG (derives_to_intuit h')

  private theorem focus_to_intuit {P : Program Atom} {D : Clause Atom 0} {a : Atom}
      (hf : Focus P D a) (hD : IntuitDerives P D) : IntuitDerives P (.atom a) := by
    match hf with
    | .init => exact hD
    | .impL hG hf' => exact focus_to_intuit hf' (IntuitDerives.impE hD (derives_to_intuit hG))
    | @Focus.allL _ _ _ _ b _ hf' => exact focus_to_intuit hf' (IntuitDerives.allE b hD)
end

section InfiniteAtomEquiv

variable [Infinite Atom]

/-- Equivalence between the repaired five-rule program-extending system `ExtDerives` and
focused uniform proof-search `Derives`. -/
theorem extDerives_iff_derives {P : Program Atom} {G : Clause Atom 0} :
    ExtDerives P G ↔ Derives P G := by
  constructor
  · intro h
    induction h with
    | fact hmem => exact derives_fact hmem
    | impL hmem _ _ ihG ihD => exact derives_impL hmem ihG ihD
    | augment _ ih => exact Derives.augment ih
    | generic hP hG _ ih => exact Derives.generic hP hG ih
    | inst hmem _ ih => exact derives_instance hmem ih
  · intro h
    simpa using derives_to_extDerives_aux h id (by simp)

/-- **Uniform-proof adequacy** (Miller et al. 1991, cited at `main.tex:779-781`):
intuitionistic derivability `IntuitDerives P G` coincides with uniform proof-search
`Derives P G` on the second-order atomic clausal fragment `H ::= A | H ⊃ H | ∀ X. H`. -/
theorem intuitDerives_iff_derives {P : Program Atom} {G : Clause Atom 0} :
    IntuitDerives P G ↔ Derives P G := by
  constructor
  · intro h
    induction h with
    | ax hD => exact derives_of_mem hD
    | impI _ ih => exact Derives.augment ih
    | impE _ _ ih₁ ih₂ => exact derives_mp ih₁ ih₂
    | allI hP hG _ ih => exact Derives.generic hP hG ih
    | allE b _ ih => exact derives_all_elim ih b
  · exact derives_to_intuit

end InfiniteAtomEquiv

end EquivalentSystems

end Papers.arxiv_2603_13181
