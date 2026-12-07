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

public import Papers.arxiv_2603_21788.Logic
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-! # Interest-Guided Explanation Finding (Phase 1)

Formalizes Section 3 (`Finding explanations`, `main.tex:132-255`) and the Section 5
fault-exclusion completeness argument (`main.tex:513-517`) of Lars-Henrik Eriksson,
*"Why does it fail? Explanation of verification failures"* (`arXiv:2603.21788`).
Phase-2 explanation trees and the 5-tier syntactic interest hierarchy live in
`Papers.arxiv_2603_21788.ExplanationTree`.

## Main definitions

- `intr`: interest measure of a formula (`Definition expl and intr`, `Table 1`).
- `explChoices`: exact finite set of explanations produced by the nondeterministic rules of
  `Definition expl and intr` and `Table 1` (`main.tex:164-240`).
- `explDet`: deterministic left-biased specialization of `explChoices`.
- `intrFuel`, `explChoicesFuel`: fuel-bounded structurally recursive evaluators matching `intr`
  and `explChoices` whenever `φ.weight ≤ n`.
- `intrMaxFF`, `explChoicesMaxFF`: modified false-false maximum-interest variant contrasted in
  `main.tex:250`.

## Main results

- `explChoices_nonempty`, `mem_explChoices_nonempty`: existence of nonempty explanations.
- `mem_explChoices_sat`: every literal in an explanation is true under the interpretation.
- `mem_explChoices_intr_eq`: every literal in an explanation has interest equal to `intr φ`.
- `intr_and_comm`, `intr_and_assoc`, `explChoices_and_comm`, `explChoices_and_assoc`,
  `intr_conjListNe_perm`, `explChoices_conjListNe_perm`: associativity, commutativity, and
  quantifier sort-order independence of `intr` and `explChoices`.
- `expl_constant_interest_sufficient`: under constant atom interest, every explanation entails
  the truth value of `φ` across all interpretations.
- `intrFuel_eq_intr`, `explChoicesFuel_eq_explChoices`: soundness of fuel-bounded evaluation.
- `example1_expl`, `example1_maxFF_contrast`: worked `Example 1` (`motivatinginterest`,
  `main.tex:138-142, 242-250`).
- `example2_true_false_and`, `example3_true_true_eq`, `example3_true_true_gt`,
  `example4_false_false_eq`, `example4_false_false_gt`: `Examples 2–4` (`main.tex:146-160`).
- `iterative_fault_exclusion_explains_second`: Section 5 completeness under fault exclusion
  (`main.tex:513-517`).
-/

public section

namespace Papers.arxiv_2603_21788

universe u s p v w

section CoreExplanation

variable {Sig : Signature.{u, s, p}} {Var : Type v} {α : Type w}

/-- Pairwise union product `A ×_∪ B = {a ∪ b | a ∈ A, b ∈ B}` on finite sets of finite sets. -/
@[expose]
def finsetUnionProd {β : Type*} [DecidableEq β]
    (A B : Finset (Finset β)) : Finset (Finset β) :=
  A.biUnion (fun a ↦ B.image (fun b ↦ a ∪ b))

/-- Membership characterization for `finsetUnionProd`. -/
theorem mem_finsetUnionProd_iff {β : Type*} [DecidableEq β]
    {A B : Finset (Finset β)} {s : Finset β} :
    s ∈ finsetUnionProd A B ↔ ∃ a ∈ A, ∃ b ∈ B, a ∪ b = s := by
  simp [finsetUnionProd]

/-- Commutativity of `finsetUnionProd`. -/
theorem finsetUnionProd_comm {β : Type*} [DecidableEq β]
    (A B : Finset (Finset β)) : finsetUnionProd A B = finsetUnionProd B A := by
  ext s
  simp only [mem_finsetUnionProd_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, Finset.union_comm b a⟩
  · rintro ⟨b, hb, a, ha, rfl⟩; exact ⟨a, ha, b, hb, Finset.union_comm a b⟩

/-- Associativity of `finsetUnionProd`. -/
theorem finsetUnionProd_assoc {β : Type*} [DecidableEq β]
    (A B C : Finset (Finset β)) :
    finsetUnionProd (finsetUnionProd A B) C = finsetUnionProd A (finsetUnionProd B C) := by
  ext s
  simp only [mem_finsetUnionProd_iff]
  constructor
  · rintro ⟨ab, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b ∪ c, ⟨b, hb, c, hc, rfl⟩, (Finset.union_assoc a b c).symm⟩
  · rintro ⟨a, ha, bc, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a ∪ b, ⟨a, ha, b, hb, rfl⟩, c, hc, Finset.union_assoc a b c⟩

/-- `finsetUnionProd` on two singletons yields the singleton of their union. -/
@[simp]
theorem finsetUnionProd_singleton_singleton {β : Type*} [DecidableEq β] (a b : Finset β) :
    finsetUnionProd {a} {b} = {a ∪ b} := by
  simp [finsetUnionProd]

/-- `finsetUnionProd` with `{∅}` on the right is the identity. -/
@[simp]
theorem finsetUnionProd_singleton_empty_right {β : Type*} [DecidableEq β]
    (A : Finset (Finset β)) : finsetUnionProd A {∅} = A := by
  ext s; simp [mem_finsetUnionProd_iff]

/-- Interest measure `intr(φ)` of a formula (`Definition expl and intr`, `Table 1`,
`main.tex:164-240`). -/
@[expose]
def intr [DecidableEq Var] [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (φ : Formula Sig Var) : α :=
  match φ with
  | .pred p args => atomIntr (.pred ⟨p, fun i ↦ evalTerm env (args i)⟩)
  | .eq t₁ t₂ => atomIntr (.eq (evalTerm env t₁) (evalTerm env t₂))
  | .not ψ => intr I env atomIntr ψ
  | .and ψ₁ ψ₂ =>
    let b₁ := evalB I env ψ₁
    let b₂ := evalB I env ψ₂
    let i₁ := intr I env atomIntr ψ₁
    let i₂ := intr I env atomIntr ψ₂
    match b₁, b₂ with
    | false, false => min i₁ i₂
    | false, true => i₁
    | true, false => i₂
    | true, true => max i₁ i₂
  | .or ψ₁ ψ₂ => intr I env atomIntr (rewriteStep (.or ψ₁ ψ₂))
  | .imp ψ₁ ψ₂ => intr I env atomIntr (rewriteStep (.imp ψ₁ ψ₂))
  | .iff ψ₁ ψ₂ => intr I env atomIntr (rewriteStep (.iff ψ₁ ψ₂))
  | .all x σ ψ => intr I env atomIntr (rewriteStep (.all x σ ψ))
  | .ex x σ ψ => intr I env atomIntr (rewriteStep (.ex x σ ψ))
termination_by φ.weight
decreasing_by
  · simp
  · simp; omega
  · simp; omega
  · exact weight_rewriteStep_lt (.or _ _) trivial
  · exact weight_rewriteStep_lt (.imp _ _) trivial
  · exact weight_rewriteStep_lt (.iff _ _) trivial
  · exact weight_rewriteStep_lt (.all _ _ _) trivial
  · exact weight_rewriteStep_lt (.ex _ _ _) trivial

/-- Exact set of explanations `expl(φ)` produced by the nondeterministic rules of
`Definition expl and intr` and `Table 1` (`main.tex:164-240`).
In row 2 of `Table 1` (`false, false, =`), both `expl(P)` and `expl(Q)` are admitted. -/
@[expose]
def explChoices [DecidableEq Var] [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (φ : Formula Sig Var) : Finset (Finset (GroundLit Sig)) :=
  match φ with
  | .pred p args =>
    let a : GroundAtom Sig := .pred ⟨p, fun i ↦ evalTerm env (args i)⟩
    {{(a, evalGroundAtom I a)}}
  | .eq t₁ t₂ =>
    let a : GroundAtom Sig := .eq (evalTerm env t₁) (evalTerm env t₂)
    {{(a, evalGroundAtom I a)}}
  | .not ψ => explChoices I env atomIntr ψ
  | .and ψ₁ ψ₂ =>
    let b₁ := evalB I env ψ₁
    let b₂ := evalB I env ψ₂
    let i₁ := intr I env atomIntr ψ₁
    let i₂ := intr I env atomIntr ψ₂
    let e₁ := explChoices I env atomIntr ψ₁
    let e₂ := explChoices I env atomIntr ψ₂
    match b₁, b₂ with
    | false, false =>
      if i₁ < i₂ then e₁
      else if i₂ < i₁ then e₂
      else e₁ ∪ e₂
    | false, true => e₁
    | true, false => e₂
    | true, true =>
      if i₁ < i₂ then e₂
      else if i₂ < i₁ then e₁
      else finsetUnionProd e₁ e₂
  | .or ψ₁ ψ₂ => explChoices I env atomIntr (rewriteStep (.or ψ₁ ψ₂))
  | .imp ψ₁ ψ₂ => explChoices I env atomIntr (rewriteStep (.imp ψ₁ ψ₂))
  | .iff ψ₁ ψ₂ => explChoices I env atomIntr (rewriteStep (.iff ψ₁ ψ₂))
  | .all x σ ψ => explChoices I env atomIntr (rewriteStep (.all x σ ψ))
  | .ex x σ ψ => explChoices I env atomIntr (rewriteStep (.ex x σ ψ))
termination_by φ.weight
decreasing_by
  · simp
  · simp; omega
  · simp; omega
  · exact weight_rewriteStep_lt (.or _ _) trivial
  · exact weight_rewriteStep_lt (.imp _ _) trivial
  · exact weight_rewriteStep_lt (.iff _ _) trivial
  · exact weight_rewriteStep_lt (.all _ _ _) trivial
  · exact weight_rewriteStep_lt (.ex _ _ _) trivial

/-- Deterministic specialization of `expl` choosing the left conjunct on a false-false tie. -/
@[expose]
def explDet [DecidableEq Var] [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (φ : Formula Sig Var) : Finset (GroundLit Sig) :=
  match φ with
  | .pred p args =>
    let a : GroundAtom Sig := .pred ⟨p, fun i ↦ evalTerm env (args i)⟩
    {(a, evalGroundAtom I a)}
  | .eq t₁ t₂ =>
    let a : GroundAtom Sig := .eq (evalTerm env t₁) (evalTerm env t₂)
    {(a, evalGroundAtom I a)}
  | .not ψ => explDet I env atomIntr ψ
  | .and ψ₁ ψ₂ =>
    let b₁ := evalB I env ψ₁
    let b₂ := evalB I env ψ₂
    let i₁ := intr I env atomIntr ψ₁
    let i₂ := intr I env atomIntr ψ₂
    let e₁ := explDet I env atomIntr ψ₁
    let e₂ := explDet I env atomIntr ψ₂
    match b₁, b₂ with
    | false, false =>
      if i₁ < i₂ then e₁
      else if i₂ < i₁ then e₂
      else e₁
    | false, true => e₁
    | true, false => e₂
    | true, true =>
      if i₁ < i₂ then e₂
      else if i₂ < i₁ then e₁
      else e₁ ∪ e₂
  | .or ψ₁ ψ₂ => explDet I env atomIntr (rewriteStep (.or ψ₁ ψ₂))
  | .imp ψ₁ ψ₂ => explDet I env atomIntr (rewriteStep (.imp ψ₁ ψ₂))
  | .iff ψ₁ ψ₂ => explDet I env atomIntr (rewriteStep (.iff ψ₁ ψ₂))
  | .all x σ ψ => explDet I env atomIntr (rewriteStep (.all x σ ψ))
  | .ex x σ ψ => explDet I env atomIntr (rewriteStep (.ex x σ ψ))
termination_by φ.weight
decreasing_by
  · simp
  · simp; omega
  · simp; omega
  · exact weight_rewriteStep_lt (.or _ _) trivial
  · exact weight_rewriteStep_lt (.imp _ _) trivial
  · exact weight_rewriteStep_lt (.iff _ _) trivial
  · exact weight_rewriteStep_lt (.all _ _ _) trivial
  · exact weight_rewriteStep_lt (.ex _ _ _) trivial

/-- Every deterministic explanation `explDet` belongs to `explChoices`. -/
theorem explDet_mem_explChoices [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (φ : Formula Sig Var) :
    explDet I env atomIntr φ ∈ explChoices I env atomIntr φ := by
  induction h : φ.weight using Nat.strong_induction_on generalizing φ with
  | _ n ih =>
    cases φ with
    | pred p args => simp [explDet, explChoices]
    | eq t₁ t₂ => simp [explDet, explChoices]
    | not ψ =>
      rw [explDet, explChoices]
      exact ih ψ.weight (by subst h; simp) ψ rfl
    | and ψ₁ ψ₂ =>
      rw [explDet, explChoices]
      have h₁ := ih ψ₁.weight (by subst h; simp; omega) ψ₁ rfl
      have h₂ := ih ψ₂.weight (by subst h; simp; omega) ψ₂ rfl
      cases evalB I env ψ₁ <;> cases evalB I env ψ₂ <;> dsimp only
      · split_ifs
        · exact h₁
        · exact h₂
        · exact Finset.mem_union_left _ h₁
      · exact h₁
      · exact h₂
      · split_ifs
        · exact h₂
        · exact h₁
        · exact mem_finsetUnionProd_iff.mpr ⟨_, h₁, _, h₂, rfl⟩
    | or ψ₁ ψ₂ =>
      rw [explDet, explChoices]
      exact ih _ (h ▸ weight_rewriteStep_lt (.or ψ₁ ψ₂) trivial) _ rfl
    | imp ψ₁ ψ₂ =>
      rw [explDet, explChoices]
      exact ih _ (h ▸ weight_rewriteStep_lt (.imp ψ₁ ψ₂) trivial) _ rfl
    | iff ψ₁ ψ₂ =>
      rw [explDet, explChoices]
      exact ih _ (h ▸ weight_rewriteStep_lt (.iff ψ₁ ψ₂) trivial) _ rfl
    | all x σ ψ =>
      rw [explDet, explChoices]
      exact ih _ (h ▸ weight_rewriteStep_lt (.all x σ ψ) trivial) _ rfl
    | ex x σ ψ =>
      rw [explDet, explChoices]
      exact ih _ (h ▸ weight_rewriteStep_lt (.ex x σ ψ) trivial) _ rfl

/-- `explChoices` is always nonempty. -/
theorem explChoices_nonempty [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (φ : Formula Sig Var) : (explChoices I env atomIntr φ).Nonempty :=
  ⟨explDet I env atomIntr φ, explDet_mem_explChoices I env atomIntr φ⟩

/-- Every explanation produced by `explChoices` is a nonempty set of literals. -/
theorem mem_explChoices_nonempty [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (φ : Formula Sig Var) {E : Finset (GroundLit Sig)} (hE : E ∈ explChoices I env atomIntr φ) :
    E.Nonempty := by
  induction h : φ.weight using Nat.strong_induction_on generalizing φ E with
  | _ n ih =>
    cases φ with
    | pred p args =>
      simp only [explChoices, Finset.mem_singleton] at hE
      subst hE; exact Finset.singleton_nonempty _
    | eq t₁ t₂ =>
      simp only [explChoices, Finset.mem_singleton] at hE
      subst hE; exact Finset.singleton_nonempty _
    | not ψ =>
      rw [explChoices] at hE
      exact ih ψ.weight (by subst h; simp) ψ hE rfl
    | and ψ₁ ψ₂ =>
      rw [explChoices] at hE
      have ih₁ : ∀ {E'}, E' ∈ explChoices I env atomIntr ψ₁ → E'.Nonempty :=
        fun hE' ↦ ih ψ₁.weight (by subst h; simp; omega) ψ₁ hE' rfl
      have ih₂ : ∀ {E'}, E' ∈ explChoices I env atomIntr ψ₂ → E'.Nonempty :=
        fun hE' ↦ ih ψ₂.weight (by subst h; simp; omega) ψ₂ hE' rfl
      cases hb₁ : evalB I env ψ₁ <;> cases hb₂ : evalB I env ψ₂ <;> simp only [hb₁, hb₂] at hE
      · split_ifs at hE
        · exact ih₁ hE
        · exact ih₂ hE
        · rcases Finset.mem_union.mp hE with h₁ | h₂
          · exact ih₁ h₁
          · exact ih₂ h₂
      · exact ih₁ hE
      · exact ih₂ hE
      · split_ifs at hE
        · exact ih₂ hE
        · exact ih₁ hE
        · rcases mem_finsetUnionProd_iff.mp hE with ⟨s₁, hs₁, _, _, rfl⟩
          exact (ih₁ hs₁).mono Finset.subset_union_left
    | or ψ₁ ψ₂ =>
      rw [explChoices] at hE
      exact ih _ (h ▸ weight_rewriteStep_lt (.or ψ₁ ψ₂) trivial) _ hE rfl
    | imp ψ₁ ψ₂ =>
      rw [explChoices] at hE
      exact ih _ (h ▸ weight_rewriteStep_lt (.imp ψ₁ ψ₂) trivial) _ hE rfl
    | iff ψ₁ ψ₂ =>
      rw [explChoices] at hE
      exact ih _ (h ▸ weight_rewriteStep_lt (.iff ψ₁ ψ₂) trivial) _ hE rfl
    | all x σ ψ =>
      rw [explChoices] at hE
      exact ih _ (h ▸ weight_rewriteStep_lt (.all x σ ψ) trivial) _ hE rfl
    | ex x σ ψ =>
      rw [explChoices] at hE
      exact ih _ (h ▸ weight_rewriteStep_lt (.ex x σ ψ) trivial) _ hE rfl

/-- Truth soundness: every literal in every explanation `E ∈ explChoices I env atomIntr φ` is true
under `I`. -/
theorem mem_explChoices_sat [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (φ : Formula Sig Var) {E : Finset (GroundLit Sig)} (hE : E ∈ explChoices I env atomIntr φ)
    {l : GroundLit Sig} (hl : l ∈ E) : evalGroundLit I l = true := by
  induction h : φ.weight using Nat.strong_induction_on generalizing φ E with
  | _ n ih =>
    cases φ with
    | pred p args =>
      simp only [explChoices, Finset.mem_singleton] at hE
      subst hE
      simp only [Finset.mem_singleton] at hl
      subst hl
      rw [evalGroundLit_eq_ite]; cases evalGroundAtom I _ <;> rfl
    | eq t₁ t₂ =>
      simp only [explChoices, Finset.mem_singleton] at hE
      subst hE
      simp only [Finset.mem_singleton] at hl
      subst hl
      rw [evalGroundLit_eq_ite]; cases evalGroundAtom I _ <;> rfl
    | not ψ =>
      rw [explChoices] at hE
      exact ih ψ.weight (by subst h; simp) ψ hE hl rfl
    | and ψ₁ ψ₂ =>
      rw [explChoices] at hE
      have ih₁ : ∀ {E'}, E' ∈ explChoices I env atomIntr ψ₁ → l ∈ E' →
          evalGroundLit I l = true :=
        fun hE' hl' ↦ ih ψ₁.weight (by subst h; simp; omega) ψ₁ hE' hl' rfl
      have ih₂ : ∀ {E'}, E' ∈ explChoices I env atomIntr ψ₂ → l ∈ E' →
          evalGroundLit I l = true :=
        fun hE' hl' ↦ ih ψ₂.weight (by subst h; simp; omega) ψ₂ hE' hl' rfl
      cases hb₁ : evalB I env ψ₁ <;> cases hb₂ : evalB I env ψ₂ <;> simp only [hb₁, hb₂] at hE
      · split_ifs at hE
        · exact ih₁ hE hl
        · exact ih₂ hE hl
        · rcases Finset.mem_union.mp hE with h₁ | h₂
          · exact ih₁ h₁ hl
          · exact ih₂ h₂ hl
      · exact ih₁ hE hl
      · exact ih₂ hE hl
      · split_ifs at hE
        · exact ih₂ hE hl
        · exact ih₁ hE hl
        · rcases mem_finsetUnionProd_iff.mp hE with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
          rcases Finset.mem_union.mp hl with hl₁ | hl₂
          · exact ih₁ hs₁ hl₁
          · exact ih₂ hs₂ hl₂
    | or ψ₁ ψ₂ =>
      rw [explChoices] at hE
      exact ih _ (h ▸ weight_rewriteStep_lt (.or ψ₁ ψ₂) trivial) _ hE hl rfl
    | imp ψ₁ ψ₂ =>
      rw [explChoices] at hE
      exact ih _ (h ▸ weight_rewriteStep_lt (.imp ψ₁ ψ₂) trivial) _ hE hl rfl
    | iff ψ₁ ψ₂ =>
      rw [explChoices] at hE
      exact ih _ (h ▸ weight_rewriteStep_lt (.iff ψ₁ ψ₂) trivial) _ hE hl rfl
    | all x σ ψ =>
      rw [explChoices] at hE
      exact ih _ (h ▸ weight_rewriteStep_lt (.all x σ ψ) trivial) _ hE hl rfl
    | ex x σ ψ =>
      rw [explChoices] at hE
      exact ih _ (h ▸ weight_rewriteStep_lt (.ex x σ ψ) trivial) _ hE hl rfl

/-- Uniform interest invariant: every literal `l ∈ E` for `E ∈ explChoices I env atomIntr φ` has
atom interest exactly equal to `intr I env atomIntr φ`. -/
theorem mem_explChoices_intr_eq [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (φ : Formula Sig Var) {E : Finset (GroundLit Sig)} (hE : E ∈ explChoices I env atomIntr φ)
    {l : GroundLit Sig} (hl : l ∈ E) :
    atomIntr l.1 = intr I env atomIntr φ := by
  induction h : φ.weight using Nat.strong_induction_on generalizing φ E with
  | _ n ih =>
    cases φ with
    | pred p args =>
      simp only [explChoices, Finset.mem_singleton] at hE
      subst hE
      simp only [Finset.mem_singleton] at hl
      subst hl; rw [intr]
    | eq t₁ t₂ =>
      simp only [explChoices, Finset.mem_singleton] at hE
      subst hE
      simp only [Finset.mem_singleton] at hl
      subst hl; rw [intr]
    | not ψ =>
      rw [explChoices] at hE; rw [intr]
      exact ih ψ.weight (by subst h; simp) ψ hE hl rfl
    | and ψ₁ ψ₂ =>
      rw [explChoices] at hE; rw [intr]
      have ih₁ : ∀ {E'}, E' ∈ explChoices I env atomIntr ψ₁ → l ∈ E' →
          atomIntr l.1 = intr I env atomIntr ψ₁ :=
        fun hE' hl' ↦ ih ψ₁.weight (by subst h; simp; omega) ψ₁ hE' hl' rfl
      have ih₂ : ∀ {E'}, E' ∈ explChoices I env atomIntr ψ₂ → l ∈ E' →
          atomIntr l.1 = intr I env atomIntr ψ₂ :=
        fun hE' hl' ↦ ih ψ₂.weight (by subst h; simp; omega) ψ₂ hE' hl' rfl
      cases hb₁ : evalB I env ψ₁ <;> cases hb₂ : evalB I env ψ₂ <;> simp only [hb₁, hb₂] at hE ⊢
      · split_ifs at hE with hlt₁ hlt₂
        · rw [ih₁ hE hl, min_eq_left hlt₁.le]
        · rw [ih₂ hE hl, min_eq_right hlt₂.le]
        · have heq : intr I env atomIntr ψ₁ = intr I env atomIntr ψ₂ :=
            le_antisymm (not_lt.mp hlt₂) (not_lt.mp hlt₁)
          rw [heq, min_self]
          rcases Finset.mem_union.mp hE with h₁ | h₂
          · rw [ih₁ h₁ hl, heq]
          · exact ih₂ h₂ hl
      · exact ih₁ hE hl
      · exact ih₂ hE hl
      · split_ifs at hE with hlt₁ hlt₂
        · rw [ih₂ hE hl, max_eq_right hlt₁.le]
        · rw [ih₁ hE hl, max_eq_left hlt₂.le]
        · have heq : intr I env atomIntr ψ₁ = intr I env atomIntr ψ₂ :=
            le_antisymm (not_lt.mp hlt₂) (not_lt.mp hlt₁)
          rw [heq, max_self]
          rcases mem_finsetUnionProd_iff.mp hE with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
          rcases Finset.mem_union.mp hl with hl₁ | hl₂
          · rw [ih₁ hs₁ hl₁, heq]
          · exact ih₂ hs₂ hl₂
    | or ψ₁ ψ₂ =>
      rw [explChoices] at hE; rw [intr]
      exact ih _ (h ▸ weight_rewriteStep_lt (.or ψ₁ ψ₂) trivial) _ hE hl rfl
    | imp ψ₁ ψ₂ =>
      rw [explChoices] at hE; rw [intr]
      exact ih _ (h ▸ weight_rewriteStep_lt (.imp ψ₁ ψ₂) trivial) _ hE hl rfl
    | iff ψ₁ ψ₂ =>
      rw [explChoices] at hE; rw [intr]
      exact ih _ (h ▸ weight_rewriteStep_lt (.iff ψ₁ ψ₂) trivial) _ hE hl rfl
    | all x σ ψ =>
      rw [explChoices] at hE; rw [intr]
      exact ih _ (h ▸ weight_rewriteStep_lt (.all x σ ψ) trivial) _ hE hl rfl
    | ex x σ ψ =>
      rw [explChoices] at hE; rw [intr]
      exact ih _ (h ▸ weight_rewriteStep_lt (.ex x σ ψ) trivial) _ hE hl rfl

/-- `intr` depends only on the values of `env` at free variables of `φ`. -/
theorem intr_congr_freeVars [DecidableEq Var] [LinearOrder α]
    (I : Interpretation Sig) (atomIntr : GroundAtom Sig → α)
    {env₁ env₂ : Var → Sig.U} (φ : Formula Sig Var)
    (h : ∀ x ∈ φ.freeVars, env₁ x = env₂ x) :
    intr I env₁ atomIntr φ = intr I env₂ atomIntr φ := by
  induction hw : φ.weight using Nat.strong_induction_on generalizing φ with
  | _ n ih =>
    cases φ with
    | pred p args =>
      simp only [intr]
      have hargs : (fun i ↦ evalTerm env₁ (args i)) = (fun i ↦ evalTerm env₂ (args i)) := by
        funext i
        exact evalTerm_congr_freeVars (args i) (fun x hx ↦
          h x (by
            simp only [Formula.freeVars_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨i, hx⟩))
      rw [hargs]
    | eq t₁ t₂ =>
      simp only [intr]
      rw [evalTerm_congr_freeVars t₁ (fun x hx ↦ h x (by simp [hx])),
        evalTerm_congr_freeVars t₂ (fun x hx ↦ h x (by simp [hx]))]
    | not ψ =>
      rw [intr, intr]
      exact ih ψ.weight (by subst hw; simp) ψ h rfl
    | and ψ₁ ψ₂ =>
      rw [intr, intr]
      have h₁ : ∀ x ∈ ψ₁.freeVars, env₁ x = env₂ x :=
        fun x hx ↦ h x (by simp [hx])
      have h₂ : ∀ x ∈ ψ₂.freeVars, env₁ x = env₂ x :=
        fun x hx ↦ h x (by simp [hx])
      rw [evalB_congr_freeVars I ψ₁ h₁, evalB_congr_freeVars I ψ₂ h₂,
        ih ψ₁.weight (by subst hw; simp; omega) ψ₁ h₁ rfl,
        ih ψ₂.weight (by subst hw; simp; omega) ψ₂ h₂ rfl]
    | or ψ₁ ψ₂ =>
      rw [intr, intr]
      exact ih _ (hw ▸ weight_rewriteStep_lt (.or ψ₁ ψ₂) trivial) _
        (by simpa [freeVars_rewriteStep] using h) rfl
    | imp ψ₁ ψ₂ =>
      rw [intr, intr]
      exact ih _ (hw ▸ weight_rewriteStep_lt (.imp ψ₁ ψ₂) trivial) _
        (by simpa [freeVars_rewriteStep] using h) rfl
    | iff ψ₁ ψ₂ =>
      rw [intr, intr]
      exact ih _ (hw ▸ weight_rewriteStep_lt (.iff ψ₁ ψ₂) trivial) _
        (by simpa [freeVars_rewriteStep] using h) rfl
    | all x σ ψ =>
      rw [intr, intr]
      exact ih _ (hw ▸ weight_rewriteStep_lt (.all x σ ψ) trivial) _
        (by simpa [freeVars_rewriteStep] using h) rfl
    | ex x σ ψ =>
      rw [intr, intr]
      exact ih _ (hw ▸ weight_rewriteStep_lt (.ex x σ ψ) trivial) _
        (by simpa [freeVars_rewriteStep] using h) rfl

/-- `explChoices` depends only on the values of `env` at free variables of `φ`. -/
theorem explChoices_congr_freeVars [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (atomIntr : GroundAtom Sig → α)
    {env₁ env₂ : Var → Sig.U} (φ : Formula Sig Var)
    (h : ∀ x ∈ φ.freeVars, env₁ x = env₂ x) :
    explChoices I env₁ atomIntr φ = explChoices I env₂ atomIntr φ := by
  induction hw : φ.weight using Nat.strong_induction_on generalizing φ with
  | _ n ih =>
    cases φ with
    | pred p args =>
      simp only [explChoices]
      have hargs : (fun i ↦ evalTerm env₁ (args i)) = (fun i ↦ evalTerm env₂ (args i)) := by
        funext i
        exact evalTerm_congr_freeVars (args i) (fun x hx ↦
          h x (by
            simp only [Formula.freeVars_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨i, hx⟩))
      rw [hargs]
    | eq t₁ t₂ =>
      simp only [explChoices]
      rw [evalTerm_congr_freeVars t₁ (fun x hx ↦ h x (by simp [hx])),
        evalTerm_congr_freeVars t₂ (fun x hx ↦ h x (by simp [hx]))]
    | not ψ =>
      rw [explChoices, explChoices]
      exact ih ψ.weight (by subst hw; simp) ψ h rfl
    | and ψ₁ ψ₂ =>
      rw [explChoices, explChoices]
      have h₁ : ∀ x ∈ ψ₁.freeVars, env₁ x = env₂ x :=
        fun x hx ↦ h x (by simp [hx])
      have h₂ : ∀ x ∈ ψ₂.freeVars, env₁ x = env₂ x :=
        fun x hx ↦ h x (by simp [hx])
      rw [evalB_congr_freeVars I ψ₁ h₁, evalB_congr_freeVars I ψ₂ h₂,
        intr_congr_freeVars I atomIntr ψ₁ h₁, intr_congr_freeVars I atomIntr ψ₂ h₂,
        ih ψ₁.weight (by subst hw; simp; omega) ψ₁ h₁ rfl,
        ih ψ₂.weight (by subst hw; simp; omega) ψ₂ h₂ rfl]
    | or ψ₁ ψ₂ =>
      rw [explChoices, explChoices]
      exact ih _ (hw ▸ weight_rewriteStep_lt (.or ψ₁ ψ₂) trivial) _
        (by simpa [freeVars_rewriteStep] using h) rfl
    | imp ψ₁ ψ₂ =>
      rw [explChoices, explChoices]
      exact ih _ (hw ▸ weight_rewriteStep_lt (.imp ψ₁ ψ₂) trivial) _
        (by simpa [freeVars_rewriteStep] using h) rfl
    | iff ψ₁ ψ₂ =>
      rw [explChoices, explChoices]
      exact ih _ (hw ▸ weight_rewriteStep_lt (.iff ψ₁ ψ₂) trivial) _
        (by simpa [freeVars_rewriteStep] using h) rfl
    | all x σ ψ =>
      rw [explChoices, explChoices]
      exact ih _ (hw ▸ weight_rewriteStep_lt (.all x σ ψ) trivial) _
        (by simpa [freeVars_rewriteStep] using h) rfl
    | ex x σ ψ =>
      rw [explChoices, explChoices]
      exact ih _ (hw ▸ weight_rewriteStep_lt (.ex x σ ψ) trivial) _
        (by simpa [freeVars_rewriteStep] using h) rfl

/-- Commutativity of `intr` on conjunction. -/
theorem intr_and_comm [DecidableEq Var] [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (P Q : Formula Sig Var) :
    intr I env atomIntr (.and P Q) = intr I env atomIntr (.and Q P) := by
  rw [intr, intr]
  cases evalB I env P <;> cases evalB I env Q <;> simp [min_comm, max_comm]

/-- Associativity of `intr` on conjunction. -/
theorem intr_and_assoc [DecidableEq Var] [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (P Q R : Formula Sig Var) :
    intr I env atomIntr (.and (.and P Q) R) = intr I env atomIntr (.and P (.and Q R)) := by
  simp only [intr, evalB_and]
  cases evalB I env P <;> cases evalB I env Q <;> cases evalB I env R <;>
    simp [min_assoc, max_assoc]

/-- Commutativity of `explChoices` on conjunction. -/
theorem explChoices_and_comm [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (P Q : Formula Sig Var) :
    explChoices I env atomIntr (.and P Q) = explChoices I env atomIntr (.and Q P) := by
  rw [explChoices, explChoices]
  cases evalB I env P <;> cases evalB I env Q <;> dsimp only
  · rcases lt_trichotomy (intr I env atomIntr P) (intr I env atomIntr Q) with h | h | h
    · simp [h, not_lt_of_gt h]
    · simp [h, Finset.union_comm]
    · simp [h, not_lt_of_gt h]
  · rcases lt_trichotomy (intr I env atomIntr P) (intr I env atomIntr Q) with h | h | h
    · simp [h, not_lt_of_gt h]
    · simp [h, finsetUnionProd_comm]
    · simp [h, not_lt_of_gt h]

/-- Helper for combining two false-branch explanation sets by minimum interest. -/
private theorem explChoices_ff_assoc {β : Type*} [DecidableEq β] [LinearOrder α]
    (i₁ i₂ i₃ : α) (e₁ e₂ e₃ : Finset (Finset β)) :
    (if min i₁ i₂ < i₃ then (if i₁ < i₂ then e₁ else if i₂ < i₁ then e₂ else e₁ ∪ e₂)
      else if i₃ < min i₁ i₂ then e₃
      else (if i₁ < i₂ then e₁ else if i₂ < i₁ then e₂ else e₁ ∪ e₂) ∪ e₃) =
    (if i₁ < min i₂ i₃ then e₁
      else if min i₂ i₃ < i₁ then (if i₂ < i₃ then e₂ else if i₃ < i₂ then e₃ else e₂ ∪ e₃)
      else e₁ ∪ (if i₂ < i₃ then e₂ else if i₃ < i₂ then e₃ else e₂ ∪ e₃)) := by
  rcases lt_trichotomy i₁ i₂ with h₁₂ | h₁₂ | h₁₂
  · rw [min_eq_left h₁₂.le]
    rcases lt_trichotomy i₂ i₃ with h₂₃ | h₂₃ | h₂₃
    · rw [min_eq_left h₂₃.le]
      have h₁₃ : i₁ < i₃ := h₁₂.trans h₂₃
      simp [h₁₂, h₁₃]
    · subst h₂₃; simp [h₁₂]
    · rw [min_eq_right h₂₃.le]
      rcases lt_trichotomy i₁ i₃ with h₁₃ | h₁₃ | h₁₃
      · simp [h₁₂, h₁₃]
      · subst h₁₃; simp [h₁₂, not_lt_of_gt h₂₃]
      · simp [h₁₃, h₂₃, not_lt_of_gt h₁₃, not_lt_of_gt h₂₃]
  · subst h₁₂
    rcases lt_trichotomy i₁ i₃ with h₁₃ | h₁₃ | h₁₃
    · simp [min_eq_left h₁₃.le, h₁₃]
    · subst h₁₃; simp [Finset.union_assoc]
    · simp [min_eq_right h₁₃.le, h₁₃, not_lt_of_gt h₁₃]
  · rw [min_eq_right h₁₂.le]
    rcases lt_trichotomy i₂ i₃ with h₂₃ | h₂₃ | h₂₃
    · simp [min_eq_left h₂₃.le, h₁₂, h₂₃, not_lt_of_gt h₁₂]
    · subst h₂₃; simp [h₁₂, not_lt_of_gt h₁₂]
    · rw [min_eq_right h₂₃.le]
      have h₃₁ : i₃ < i₁ := h₂₃.trans h₁₂
      simp [h₂₃, h₃₁, not_lt_of_gt h₂₃, not_lt_of_gt h₃₁]

/-- Helper for combining two true-branch explanation sets by maximum interest. -/
private theorem explChoices_tt_assoc {β : Type*} [DecidableEq β] [LinearOrder α]
    (i₁ i₂ i₃ : α) (e₁ e₂ e₃ : Finset (Finset β)) :
    (if max i₁ i₂ < i₃ then e₃
      else if i₃ < max i₁ i₂ then
        (if i₁ < i₂ then e₂ else if i₂ < i₁ then e₁ else finsetUnionProd e₁ e₂)
      else finsetUnionProd
        (if i₁ < i₂ then e₂ else if i₂ < i₁ then e₁ else finsetUnionProd e₁ e₂) e₃) =
    (if i₁ < max i₂ i₃ then
        (if i₂ < i₃ then e₃ else if i₃ < i₂ then e₂ else finsetUnionProd e₂ e₃)
      else if max i₂ i₃ < i₁ then e₁
      else finsetUnionProd e₁
        (if i₂ < i₃ then e₃ else if i₃ < i₂ then e₂ else finsetUnionProd e₂ e₃)) := by
  rcases lt_trichotomy i₁ i₂ with h₁₂ | h₁₂ | h₁₂
  · rw [max_eq_right h₁₂.le]
    rcases lt_trichotomy i₂ i₃ with h₂₃ | h₂₃ | h₂₃
    · rw [max_eq_right h₂₃.le]
      have h₁₃ : i₁ < i₃ := h₁₂.trans h₂₃
      simp [h₂₃, h₁₃]
    · subst h₂₃; simp [h₁₂]
    · simp [max_eq_left h₂₃.le, h₁₂, h₂₃, not_lt_of_gt h₂₃]
  · subst h₁₂
    rcases lt_trichotomy i₁ i₃ with h₁₃ | h₁₃ | h₁₃
    · simp [max_eq_right h₁₃.le, h₁₃]
    · subst h₁₃; simp [finsetUnionProd_assoc]
    · simp [max_eq_left h₁₃.le, h₁₃, not_lt_of_gt h₁₃]
  · rw [max_eq_left h₁₂.le]
    rcases lt_trichotomy i₂ i₃ with h₂₃ | h₂₃ | h₂₃
    · rw [max_eq_right h₂₃.le]
      rcases lt_trichotomy i₁ i₃ with h₁₃ | h₁₃ | h₁₃
      · simp [h₂₃, h₁₃]
      · subst h₁₃; simp [h₁₂, not_lt_of_gt h₁₂]
      · simp [h₁₂, h₁₃, not_lt_of_gt h₁₂, not_lt_of_gt h₁₃]
    · subst h₂₃; simp [h₁₂, not_lt_of_gt h₁₂]
    · rw [max_eq_left h₂₃.le]
      have h₃₁ : i₃ < i₁ := h₂₃.trans h₁₂
      simp [h₁₂, h₃₁, not_lt_of_gt h₁₂, not_lt_of_gt h₃₁]

/-- Associativity of `explChoices` on conjunction. -/
theorem explChoices_and_assoc [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (P Q R : Formula Sig Var) :
    explChoices I env atomIntr (.and (.and P Q) R) =
      explChoices I env atomIntr (.and P (.and Q R)) := by
  simp only [explChoices, intr, evalB_and]
  cases evalB I env P <;> cases evalB I env Q <;> cases evalB I env R <;> dsimp only
  · exact explChoices_ff_assoc _ _ _ _ _ _
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact explChoices_tt_assoc _ _ _ _ _ _

/-- Auxiliary congruence for `intr` and `explChoices` over `and`. -/
private theorem intr_and_congr_right [DecidableEq Var] [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (P Q₁ Q₂ : Formula Sig Var)
    (heval : evalB I env Q₁ = evalB I env Q₂)
    (hintr : intr I env atomIntr Q₁ = intr I env atomIntr Q₂) :
    intr I env atomIntr (.and P Q₁) = intr I env atomIntr (.and P Q₂) := by
  simp only [intr, heval, hintr]

private theorem explChoices_and_congr_right
    [DecidableEq Var] [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (P Q₁ Q₂ : Formula Sig Var)
    (heval : evalB I env Q₁ = evalB I env Q₂)
    (hintr : intr I env atomIntr Q₁ = intr I env atomIntr Q₂)
    (hexpl : explChoices I env atomIntr Q₁ = explChoices I env atomIntr Q₂) :
    explChoices I env atomIntr (.and P Q₁) = explChoices I env atomIntr (.and P Q₂) := by
  simp only [explChoices, heval, hintr, hexpl]

private theorem intr_and_congr_left [DecidableEq Var] [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (P₁ P₂ Q : Formula Sig Var)
    (heval : evalB I env P₁ = evalB I env P₂)
    (hintr : intr I env atomIntr P₁ = intr I env atomIntr P₂) :
    intr I env atomIntr (.and P₁ Q) = intr I env atomIntr (.and P₂ Q) := by
  simp only [intr, heval, hintr]

private theorem explChoices_and_congr_left
    [DecidableEq Var] [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (P₁ P₂ Q : Formula Sig Var)
    (heval : evalB I env P₁ = evalB I env P₂)
    (hintr : intr I env atomIntr P₁ = intr I env atomIntr P₂)
    (hexpl : explChoices I env atomIntr P₁ = explChoices I env atomIntr P₂) :
    explChoices I env atomIntr (.and P₁ Q) = explChoices I env atomIntr (.and P₂ Q) := by
  simp only [explChoices, heval, hintr, hexpl]

/-- Order independence: permuting a nonempty list of conjuncts preserves `evalB`, `intr`, and
`explChoices`. In particular, universal quantification explanations are independent of the
enumeration order of `Sig.sortDom`. -/
theorem explChoices_and_intr_conjListNe_perm
    [DecidableEq Var] [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U)
    (atomIntr : GroundAtom Sig → α) {l₁ l₂ : List (Formula Sig Var)}
    (hperm : l₁.Perm l₂) (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    evalB I env (conjListNe l₁ hl₁) = evalB I env (conjListNe l₂ hl₂) ∧
    intr I env atomIntr (conjListNe l₁ hl₁) = intr I env atomIntr (conjListNe l₂ hl₂) ∧
    explChoices I env atomIntr (conjListNe l₁ hl₁) =
      explChoices I env atomIntr (conjListNe l₂ hl₂) := by
  induction hperm with
  | nil => exact absurd rfl hl₁
  | @cons x l₁ l₂ hperm ih =>
    cases l₁ with
    | nil =>
      have hl₂' : l₂ = [] := hperm.symm.eq_nil
      subst hl₂'; exact ⟨rfl, rfl, rfl⟩
    | cons y ys =>
      have hl₂' : l₂ ≠ [] := fun h ↦ by
        rw [h] at hperm; exact List.cons_ne_nil y ys hperm.eq_nil
      obtain ⟨heval, hintr, hexpl⟩ := ih (List.cons_ne_nil _ _) hl₂'
      cases l₂ with
      | nil => exact absurd rfl hl₂'
      | cons z zs =>
        refine ⟨?_, ?_, ?_⟩
        · simp only [conjListNe_cons_cons, evalB_and]; rw [heval]
        · exact intr_and_congr_right I env atomIntr x _ _ heval hintr
        · exact explChoices_and_congr_right I env atomIntr x _ _ heval hintr hexpl
  | @swap x y l =>
    cases l with
    | nil =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [conjListNe_cons_cons, conjListNe_singleton, evalB_and, Bool.and_comm]
      · exact intr_and_comm I env atomIntr y x
      · exact explChoices_and_comm I env atomIntr y x
    | cons z zs =>
      have hz : (z :: zs) ≠ [] := List.cons_ne_nil _ _
      refine ⟨?_, ?_, ?_⟩
      · simp only [conjListNe_cons_cons, evalB_and]; rw [← Bool.and_assoc,
          Bool.and_comm (evalB I env y), Bool.and_assoc]
      · simp only [conjListNe_cons_cons]
        rw [← intr_and_assoc,
          intr_and_congr_left I env atomIntr (.and y x) (.and x y) (conjListNe (z :: zs) hz)
            (by simp [Bool.and_comm]) (intr_and_comm I env atomIntr y x),
          intr_and_assoc]
      · simp only [conjListNe_cons_cons]
        rw [← explChoices_and_assoc,
          explChoices_and_congr_left I env atomIntr (.and y x) (.and x y) (conjListNe (z :: zs) hz)
            (by simp [Bool.and_comm]) (intr_and_comm I env atomIntr y x)
            (explChoices_and_comm I env atomIntr y x),
          explChoices_and_assoc]
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
    have hne₂ : l₂ ≠ [] := fun h ↦ hl₁ (by rw [h] at h₁₂; exact h₁₂.eq_nil)
    obtain ⟨e₁, i₁, x₁⟩ := ih₁ hl₁ hne₂
    obtain ⟨e₂, i₂, x₂⟩ := ih₂ hne₂ hl₂
    exact ⟨e₁.trans e₂, i₁.trans i₂, x₁.trans x₂⟩

/-- Corollary: permuting a nonempty list of conjuncts preserves `intr`. -/
theorem intr_conjListNe_perm [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U)
    (atomIntr : GroundAtom Sig → α) {l₁ l₂ : List (Formula Sig Var)}
    (hperm : l₁.Perm l₂) (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    intr I env atomIntr (conjListNe l₁ hl₁) = intr I env atomIntr (conjListNe l₂ hl₂) := by
  classical
  exact (explChoices_and_intr_conjListNe_perm I env atomIntr hperm hl₁ hl₂).2.1

/-- Corollary: permuting a nonempty list of conjuncts preserves `explChoices`. -/
theorem explChoices_conjListNe_perm [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U)
    (atomIntr : GroundAtom Sig → α) {l₁ l₂ : List (Formula Sig Var)}
    (hperm : l₁.Perm l₂) (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    explChoices I env atomIntr (conjListNe l₁ hl₁) =
      explChoices I env atomIntr (conjListNe l₂ hl₂) :=
  (explChoices_and_intr_conjListNe_perm I env atomIntr hperm hl₁ hl₂).2.2

/-- Semantic sufficiency under constant interest: when all atoms have equal interest, every
explanation `E ∈ explChoices I env atomIntr φ` completely determines the truth value of `φ`
across all interpretations satisfying `E` (`E ⊨ φ` when `I ⊨ φ`, and `E ⊨ ¬φ` when `I ⊭ φ`). -/
theorem expl_constant_interest_sufficient
    [DecidableEq Var] [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U)
    (atomIntr : GroundAtom Sig → α) (hconst : ∀ a₁ a₂, atomIntr a₁ = atomIntr a₂)
    (φ : Formula Sig Var) {E : Finset (GroundLit Sig)} (hE : E ∈ explChoices I env atomIntr φ)
    (J : Interpretation Sig) (hJ : ∀ l ∈ E, evalGroundLit J l = true) :
    evalB J env φ = evalB I env φ := by
  induction h : φ.weight using Nat.strong_induction_on generalizing φ E with
  | _ n ih =>
    cases φ with
    | pred p args =>
      simp only [explChoices, Finset.mem_singleton] at hE
      subst hE
      have hlit := hJ _ (Finset.mem_singleton_self _)
      rw [evalGroundLit_eq_ite] at hlit
      simp only [evalGroundAtom_pred, evalB_pred] at hlit ⊢
      cases hI : I ⟨p, fun i ↦ evalTerm env (args i)⟩ <;> simp_all
    | eq t₁ t₂ =>
      simp only [evalB_eq]
    | not ψ =>
      rw [explChoices] at hE
      simp only [evalB_not]
      rw [ih ψ.weight (by subst h; simp) ψ hE hJ rfl]
    | and ψ₁ ψ₂ =>
      rw [explChoices] at hE
      have ih₁ : ∀ {E'}, E' ∈ explChoices I env atomIntr ψ₁ →
          (∀ l ∈ E', evalGroundLit J l = true) → evalB J env ψ₁ = evalB I env ψ₁ :=
        fun hE' hJ' ↦ ih ψ₁.weight (by subst h; simp; omega) ψ₁ hE' hJ' rfl
      have ih₂ : ∀ {E'}, E' ∈ explChoices I env atomIntr ψ₂ →
          (∀ l ∈ E', evalGroundLit J l = true) → evalB J env ψ₂ = evalB I env ψ₂ :=
        fun hE' hJ' ↦ ih ψ₂.weight (by subst h; simp; omega) ψ₂ hE' hJ' rfl
      have hintr_eq : intr I env atomIntr ψ₁ = intr I env atomIntr ψ₂ := by
        obtain ⟨E₁, hE₁⟩ := explChoices_nonempty I env atomIntr ψ₁
        obtain ⟨l₁, hl₁⟩ := mem_explChoices_nonempty I env atomIntr ψ₁ hE₁
        obtain ⟨E₂, hE₂⟩ := explChoices_nonempty I env atomIntr ψ₂
        obtain ⟨l₂, hl₂⟩ := mem_explChoices_nonempty I env atomIntr ψ₂ hE₂
        rw [← mem_explChoices_intr_eq I env atomIntr ψ₁ hE₁ hl₁,
          ← mem_explChoices_intr_eq I env atomIntr ψ₂ hE₂ hl₂]
        exact hconst l₁.1 l₂.1
      simp only [evalB_and]
      cases hb₁ : evalB I env ψ₁ <;> cases hb₂ : evalB I env ψ₂ <;>
        simp only [hb₁, hb₂, hintr_eq, lt_self_iff_false, ↓reduceIte] at hE ⊢
      · rcases Finset.mem_union.mp hE with h₁ | h₂
        · rw [ih₁ h₁ hJ, hb₁]; rfl
        · rw [ih₂ h₂ hJ, hb₂]; simp
      · rw [ih₁ hE hJ, hb₁]; rfl
      · rw [ih₂ hE hJ, hb₂]; simp
      · rcases mem_finsetUnionProd_iff.mp hE with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
        rw [ih₁ hs₁ (fun l hl ↦ hJ l (Finset.mem_union_left _ hl)),
          ih₂ hs₂ (fun l hl ↦ hJ l (Finset.mem_union_right _ hl)), hb₁, hb₂]
    | or ψ₁ ψ₂ =>
      rw [explChoices] at hE
      rw [← evalB_rewriteStep J env (.or ψ₁ ψ₂), ← evalB_rewriteStep I env (.or ψ₁ ψ₂)]
      exact ih _ (h ▸ weight_rewriteStep_lt (.or ψ₁ ψ₂) trivial) _ hE hJ rfl
    | imp ψ₁ ψ₂ =>
      rw [explChoices] at hE
      rw [← evalB_rewriteStep J env (.imp ψ₁ ψ₂), ← evalB_rewriteStep I env (.imp ψ₁ ψ₂)]
      exact ih _ (h ▸ weight_rewriteStep_lt (.imp ψ₁ ψ₂) trivial) _ hE hJ rfl
    | iff ψ₁ ψ₂ =>
      rw [explChoices] at hE
      rw [← evalB_rewriteStep J env (.iff ψ₁ ψ₂), ← evalB_rewriteStep I env (.iff ψ₁ ψ₂)]
      exact ih _ (h ▸ weight_rewriteStep_lt (.iff ψ₁ ψ₂) trivial) _ hE hJ rfl
    | all x σ ψ =>
      rw [explChoices] at hE
      rw [← evalB_rewriteStep J env (.all x σ ψ), ← evalB_rewriteStep I env (.all x σ ψ)]
      exact ih _ (h ▸ weight_rewriteStep_lt (.all x σ ψ) trivial) _ hE hJ rfl
    | ex x σ ψ =>
      rw [explChoices] at hE
      rw [← evalB_rewriteStep J env (.ex x σ ψ), ← evalB_rewriteStep I env (.ex x σ ψ)]
      exact ih _ (h ▸ weight_rewriteStep_lt (.ex x σ ψ) trivial) _ hE hJ rfl

/-- Fuel-bounded structurally recursive evaluator for `intr`, enabling direct kernel reduction
whenever `φ.weight ≤ n`. -/
@[expose]
def intrFuel [DecidableEq Var] [LinearOrder α] [Inhabited α] :
    ℕ → Interpretation Sig → (Var → Sig.U) → (GroundAtom Sig → α) → Formula Sig Var → α
  | 0, _, _, _, _ => default
  | n + 1, I, env, atomIntr, φ =>
    match φ with
    | .pred p args => atomIntr (.pred ⟨p, fun i ↦ evalTerm env (args i)⟩)
    | .eq t₁ t₂ => atomIntr (.eq (evalTerm env t₁) (evalTerm env t₂))
    | .not ψ => intrFuel n I env atomIntr ψ
    | .and ψ₁ ψ₂ =>
      let b₁ := evalB I env ψ₁
      let b₂ := evalB I env ψ₂
      let i₁ := intrFuel n I env atomIntr ψ₁
      let i₂ := intrFuel n I env atomIntr ψ₂
      match b₁, b₂ with
      | false, false => min i₁ i₂
      | false, true => i₁
      | true, false => i₂
      | true, true => max i₁ i₂
    | .or ψ₁ ψ₂ => intrFuel n I env atomIntr (rewriteStep (.or ψ₁ ψ₂))
    | .imp ψ₁ ψ₂ => intrFuel n I env atomIntr (rewriteStep (.imp ψ₁ ψ₂))
    | .iff ψ₁ ψ₂ => intrFuel n I env atomIntr (rewriteStep (.iff ψ₁ ψ₂))
    | .all x σ ψ => intrFuel n I env atomIntr (rewriteStep (.all x σ ψ))
    | .ex x σ ψ => intrFuel n I env atomIntr (rewriteStep (.ex x σ ψ))

/-- Fuel-bounded structurally recursive evaluator for `explChoices`, enabling direct kernel
reduction whenever `φ.weight ≤ n`. -/
@[expose]
def explChoicesFuel [DecidableEq Var] [LinearOrder α]
    [Inhabited α] :
    ℕ → Interpretation Sig → (Var → Sig.U) → (GroundAtom Sig → α) → Formula Sig Var →
      Finset (Finset (GroundLit Sig))
  | 0, _, _, _, _ => ∅
  | n + 1, I, env, atomIntr, φ =>
    match φ with
    | .pred p args =>
      let a : GroundAtom Sig := .pred ⟨p, fun i ↦ evalTerm env (args i)⟩
      {{(a, evalGroundAtom I a)}}
    | .eq t₁ t₂ =>
      let a : GroundAtom Sig := .eq (evalTerm env t₁) (evalTerm env t₂)
      {{(a, evalGroundAtom I a)}}
    | .not ψ => explChoicesFuel n I env atomIntr ψ
    | .and ψ₁ ψ₂ =>
      let b₁ := evalB I env ψ₁
      let b₂ := evalB I env ψ₂
      let i₁ := intrFuel n I env atomIntr ψ₁
      let i₂ := intrFuel n I env atomIntr ψ₂
      let e₁ := explChoicesFuel n I env atomIntr ψ₁
      let e₂ := explChoicesFuel n I env atomIntr ψ₂
      match b₁, b₂ with
      | false, false =>
        if i₁ < i₂ then e₁
        else if i₂ < i₁ then e₂
        else e₁ ∪ e₂
      | false, true => e₁
      | true, false => e₂
      | true, true =>
        if i₁ < i₂ then e₂
        else if i₂ < i₁ then e₁
        else finsetUnionProd e₁ e₂
    | .or ψ₁ ψ₂ => explChoicesFuel n I env atomIntr (rewriteStep (.or ψ₁ ψ₂))
    | .imp ψ₁ ψ₂ => explChoicesFuel n I env atomIntr (rewriteStep (.imp ψ₁ ψ₂))
    | .iff ψ₁ ψ₂ => explChoicesFuel n I env atomIntr (rewriteStep (.iff ψ₁ ψ₂))
    | .all x σ ψ => explChoicesFuel n I env atomIntr (rewriteStep (.all x σ ψ))
    | .ex x σ ψ => explChoicesFuel n I env atomIntr (rewriteStep (.ex x σ ψ))

/-- `intrFuel` agrees with `intr` whenever the fuel is at least `φ.weight`. -/
theorem intrFuel_eq_intr [DecidableEq Var] [LinearOrder α] [Inhabited α]
    (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (n : ℕ) (φ : Formula Sig Var) (hn : φ.weight ≤ n) :
    intrFuel n I env atomIntr φ = intr I env atomIntr φ := by
  induction n generalizing φ with
  | zero => cases φ <;> simp at hn
  | succ k ih =>
    cases φ with
    | pred p args => rw [intrFuel, intr]
    | eq t₁ t₂ => rw [intrFuel, intr]
    | not ψ =>
      rw [intrFuel, intr]
      exact ih ψ (by simp at hn; omega)
    | and ψ₁ ψ₂ =>
      rw [intrFuel, intr]
      rw [ih ψ₁ (by simp at hn; omega), ih ψ₂ (by simp at hn; omega)]
    | or ψ₁ ψ₂ =>
      rw [intrFuel, intr]
      exact ih _ (Nat.lt_succ_iff.mp (lt_of_lt_of_le (weight_rewriteStep_lt (.or _ _) trivial) hn))
    | imp ψ₁ ψ₂ =>
      rw [intrFuel, intr]
      exact ih _ (Nat.lt_succ_iff.mp (lt_of_lt_of_le (weight_rewriteStep_lt (.imp _ _) trivial) hn))
    | iff ψ₁ ψ₂ =>
      rw [intrFuel, intr]
      exact ih _ (Nat.lt_succ_iff.mp (lt_of_lt_of_le (weight_rewriteStep_lt (.iff _ _) trivial) hn))
    | all x σ ψ =>
      rw [intrFuel, intr]
      exact ih _ (Nat.lt_succ_iff.mp
        (lt_of_lt_of_le (weight_rewriteStep_lt (.all _ _ _) trivial) hn))
    | ex x σ ψ =>
      rw [intrFuel, intr]
      exact ih _ (Nat.lt_succ_iff.mp
        (lt_of_lt_of_le (weight_rewriteStep_lt (.ex _ _ _) trivial) hn))

/-- `explChoicesFuel` agrees with `explChoices` whenever the fuel is at least `φ.weight`. -/
theorem explChoicesFuel_eq_explChoices [DecidableEq Var]
    [LinearOrder α] [Inhabited α] (I : Interpretation Sig) (env : Var → Sig.U)
    (atomIntr : GroundAtom Sig → α) (n : ℕ) (φ : Formula Sig Var) (hn : φ.weight ≤ n) :
    explChoicesFuel n I env atomIntr φ = explChoices I env atomIntr φ := by
  induction n generalizing φ with
  | zero => cases φ <;> simp at hn
  | succ k ih =>
    cases φ with
    | pred p args => rw [explChoicesFuel, explChoices]
    | eq t₁ t₂ => rw [explChoicesFuel, explChoices]
    | not ψ =>
      rw [explChoicesFuel, explChoices]
      exact ih ψ (by simp at hn; omega)
    | and ψ₁ ψ₂ =>
      rw [explChoicesFuel, explChoices]
      have h₁ : ψ₁.weight ≤ k := by simp at hn; omega
      have h₂ : ψ₂.weight ≤ k := by simp at hn; omega
      rw [intrFuel_eq_intr I env atomIntr k ψ₁ h₁, intrFuel_eq_intr I env atomIntr k ψ₂ h₂,
        ih ψ₁ h₁, ih ψ₂ h₂]
    | or ψ₁ ψ₂ =>
      rw [explChoicesFuel, explChoices]
      exact ih _ (Nat.lt_succ_iff.mp (lt_of_lt_of_le (weight_rewriteStep_lt (.or _ _) trivial) hn))
    | imp ψ₁ ψ₂ =>
      rw [explChoicesFuel, explChoices]
      exact ih _ (Nat.lt_succ_iff.mp (lt_of_lt_of_le (weight_rewriteStep_lt (.imp _ _) trivial) hn))
    | iff ψ₁ ψ₂ =>
      rw [explChoicesFuel, explChoices]
      exact ih _ (Nat.lt_succ_iff.mp (lt_of_lt_of_le (weight_rewriteStep_lt (.iff _ _) trivial) hn))
    | all x σ ψ =>
      rw [explChoicesFuel, explChoices]
      exact ih _ (Nat.lt_succ_iff.mp
        (lt_of_lt_of_le (weight_rewriteStep_lt (.all _ _ _) trivial) hn))
    | ex x σ ψ =>
      rw [explChoicesFuel, explChoices]
      exact ih _ (Nat.lt_succ_iff.mp
        (lt_of_lt_of_le (weight_rewriteStep_lt (.ex _ _ _) trivial) hn))

end CoreExplanation

section Section3And5Examples

variable {Sig : Signature.{u, s, p}} {Var : Type v} {α : Type w}

/-- `Example 2` (`main.tex:146-148`): if `P` is true and `Q` is false, then `expl(P ∧ Q)` equals
`expl(Q)`, `intr(P ∧ Q) = intr(Q)`, and changing the truth value of `Q` to true changes `P ∧ Q`
from false to true. -/
theorem example2_true_false_and [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (P Q : Formula Sig Var) (hP : Sat I env P) (hQ : ¬ Sat I env Q) :
    explChoices I env atomIntr (.and P Q) = explChoices I env atomIntr Q ∧
    intr I env atomIntr (.and P Q) = intr I env atomIntr Q ∧
    (∀ J : Interpretation Sig, Sat J env P → Sat J env Q → Sat J env (.and P Q)) := by
  have hPb : evalB I env P = true := hP
  have hQb : evalB I env Q = false := Bool.eq_false_iff.mpr hQ
  refine ⟨?_, ?_, ?_⟩
  · rw [explChoices]; simp [hPb, hQb]
  · rw [intr]; simp [hPb, hQb]
  · intro J hJP hJQ
    rw [sat_iff_evalB] at hJP hJQ ⊢
    simp [hJP, hJQ]

/-- `Example 3` (`main.tex:152-154`, equal interest): if `P` and `Q` are both true and
`intr(P) = intr(Q)`, then `expl(P ∧ Q)` takes the union of explanations of `P` and `Q`. -/
theorem example3_true_true_eq [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (P Q : Formula Sig Var) (hP : Sat I env P) (hQ : Sat I env Q)
    (heq : intr I env atomIntr P = intr I env atomIntr Q) :
    explChoices I env atomIntr (.and P Q) =
      finsetUnionProd (explChoices I env atomIntr P) (explChoices I env atomIntr Q) := by
  have hPb : evalB I env P = true := hP
  have hQb : evalB I env Q = true := hQ
  rw [explChoices]
  simp [hPb, hQb, heq]

/-- `Example 3` (`main.tex:152-154`, strict inequality): if `P` and `Q` are both true and
`intr(P) > intr(Q)`, then `expl(P ∧ Q) = expl(P)`. -/
theorem example3_true_true_gt [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (P Q : Formula Sig Var) (hP : Sat I env P) (hQ : Sat I env Q)
    (hgt : intr I env atomIntr Q < intr I env atomIntr P) :
    explChoices I env atomIntr (.and P Q) = explChoices I env atomIntr P := by
  have hPb : evalB I env P = true := hP
  have hQb : evalB I env Q = true := hQ
  rw [explChoices]
  simp [hPb, hQb, hgt, not_lt_of_gt hgt]

/-- `Example 4` (`main.tex:158-160`, equal interest): if `P` and `Q` are
both false and `intr(P) = intr(Q)`, then `expl(P ∧ Q)` admits either `expl(P)` or `expl(Q)`. -/
theorem example4_false_false_eq [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (P Q : Formula Sig Var) (hP : ¬ Sat I env P) (hQ : ¬ Sat I env Q)
    (heq : intr I env atomIntr P = intr I env atomIntr Q) :
    explChoices I env atomIntr (.and P Q) =
      explChoices I env atomIntr P ∪ explChoices I env atomIntr Q := by
  have hPb : evalB I env P = false := Bool.eq_false_iff.mpr hP
  have hQb : evalB I env Q = false := Bool.eq_false_iff.mpr hQ
  rw [explChoices]
  simp [hPb, hQb, heq]

/-- `Example 4` (`main.tex:158-160`, strict inequality): if `P` and `Q` are
both false and `intr(P) > intr(Q)`, then `expl(P ∧ Q)` chooses the lesser-interest explanation
`expl(Q)`. -/
theorem example4_false_false_gt [DecidableEq Var]
    [LinearOrder α] (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (P Q : Formula Sig Var) (hP : ¬ Sat I env P) (hQ : ¬ Sat I env Q)
    (hgt : intr I env atomIntr Q < intr I env atomIntr P) :
    explChoices I env atomIntr (.and P Q) = explChoices I env atomIntr Q := by
  have hPb : evalB I env P = false := Bool.eq_false_iff.mpr hP
  have hQb : evalB I env Q = false := Bool.eq_false_iff.mpr hQ
  rw [explChoices]
  simp [hPb, hQb, hgt, not_lt_of_gt hgt]

/-- Section 5 iterative fault exclusion (`main.tex:513-517`): if `P` and `Q` are both false in an
initial counterexample `I₁`, then `intr(P ∧ Q) = min (intr(P)) (intr(Q))` and whichever conjunct has
at most the interest of the other is included in `expl(P ∧ Q)`. If excluding that fault yields a
new counterexample `I₂` where `P` holds while `Q` remains false, then `expl(P ∧ Q)` and
`intr(P ∧ Q)` under `I₂` necessarily equal `expl(Q)` and `intr(Q)`, regardless of the relative
interest measures of `P` and `Q`. -/
theorem iterative_fault_exclusion_explains_second
    [DecidableEq Var] [LinearOrder α] (I₁ I₂ : Interpretation Sig) (env : Var → Sig.U)
    (atomIntr : GroundAtom Sig → α) (P Q : Formula Sig Var)
    (hP₁ : ¬ Sat I₁ env P) (hQ₁ : ¬ Sat I₁ env Q)
    (hP₂ : Sat I₂ env P) (hQ₂ : ¬ Sat I₂ env Q) :
    (intr I₁ env atomIntr (.and P Q) = min (intr I₁ env atomIntr P) (intr I₁ env atomIntr Q) ∧
      (intr I₁ env atomIntr P ≤ intr I₁ env atomIntr Q →
        explChoices I₁ env atomIntr P ⊆ explChoices I₁ env atomIntr (.and P Q)) ∧
      (intr I₁ env atomIntr Q ≤ intr I₁ env atomIntr P →
        explChoices I₁ env atomIntr Q ⊆ explChoices I₁ env atomIntr (.and P Q))) ∧
    (explChoices I₂ env atomIntr (.and P Q) = explChoices I₂ env atomIntr Q ∧
      intr I₂ env atomIntr (.and P Q) = intr I₂ env atomIntr Q) := by
  have hPb₁ : evalB I₁ env P = false := Bool.eq_false_iff.mpr hP₁
  have hQb₁ : evalB I₁ env Q = false := Bool.eq_false_iff.mpr hQ₁
  refine ⟨⟨?_, ?_, ?_⟩, (example2_true_false_and I₂ env atomIntr P Q hP₂ hQ₂).1,
    (example2_true_false_and I₂ env atomIntr P Q hP₂ hQ₂).2.1⟩
  · rw [intr]; simp [hPb₁, hQb₁]
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [explChoices_and_comm, example4_false_false_gt I₁ env atomIntr Q P hQ₁ hP₁ hlt]
    · rw [example4_false_false_eq I₁ env atomIntr P Q hP₁ hQ₁ heq]
      exact Finset.subset_union_left
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [example4_false_false_gt I₁ env atomIntr P Q hP₁ hQ₁ hlt]
    · rw [example4_false_false_eq I₁ env atomIntr P Q hP₁ hQ₁ heq.symm]
      exact Finset.subset_union_right

/-- Contrasting interest measure choosing the *maximum* interest on the false-false conjunction
case (`main.tex:250`). -/
@[expose]
def intrMaxFF [DecidableEq Var] [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (φ : Formula Sig Var) : α :=
  match φ with
  | .pred p args => atomIntr (.pred ⟨p, fun i ↦ evalTerm env (args i)⟩)
  | .eq t₁ t₂ => atomIntr (.eq (evalTerm env t₁) (evalTerm env t₂))
  | .not ψ => intrMaxFF I env atomIntr ψ
  | .and ψ₁ ψ₂ =>
    let b₁ := evalB I env ψ₁
    let b₂ := evalB I env ψ₂
    let i₁ := intrMaxFF I env atomIntr ψ₁
    let i₂ := intrMaxFF I env atomIntr ψ₂
    match b₁, b₂ with
    | false, false => max i₁ i₂
    | false, true => i₁
    | true, false => i₂
    | true, true => max i₁ i₂
  | .or ψ₁ ψ₂ => intrMaxFF I env atomIntr (rewriteStep (.or ψ₁ ψ₂))
  | .imp ψ₁ ψ₂ => intrMaxFF I env atomIntr (rewriteStep (.imp ψ₁ ψ₂))
  | .iff ψ₁ ψ₂ => intrMaxFF I env atomIntr (rewriteStep (.iff ψ₁ ψ₂))
  | .all x σ ψ => intrMaxFF I env atomIntr (rewriteStep (.all x σ ψ))
  | .ex x σ ψ => intrMaxFF I env atomIntr (rewriteStep (.ex x σ ψ))
termination_by φ.weight
decreasing_by
  · simp
  · simp; omega
  · simp; omega
  · exact weight_rewriteStep_lt (.or _ _) trivial
  · exact weight_rewriteStep_lt (.imp _ _) trivial
  · exact weight_rewriteStep_lt (.iff _ _) trivial
  · exact weight_rewriteStep_lt (.all _ _ _) trivial
  · exact weight_rewriteStep_lt (.ex _ _ _) trivial

/-- Contrasting explanation function choosing the *most* interesting conjunct in the false-false
case (`main.tex:250`), used to formally demonstrate why Table 1 picks the *least* interesting
conjunct instead. -/
@[expose]
def explChoicesMaxFF [DecidableEq Var] [LinearOrder α]
    (I : Interpretation Sig) (env : Var → Sig.U) (atomIntr : GroundAtom Sig → α)
    (φ : Formula Sig Var) : Finset (Finset (GroundLit Sig)) :=
  match φ with
  | .pred p args =>
    let a : GroundAtom Sig := .pred ⟨p, fun i ↦ evalTerm env (args i)⟩
    {{(a, evalGroundAtom I a)}}
  | .eq t₁ t₂ =>
    let a : GroundAtom Sig := .eq (evalTerm env t₁) (evalTerm env t₂)
    {{(a, evalGroundAtom I a)}}
  | .not ψ => explChoicesMaxFF I env atomIntr ψ
  | .and ψ₁ ψ₂ =>
    let b₁ := evalB I env ψ₁
    let b₂ := evalB I env ψ₂
    let i₁ := intrMaxFF I env atomIntr ψ₁
    let i₂ := intrMaxFF I env atomIntr ψ₂
    let e₁ := explChoicesMaxFF I env atomIntr ψ₁
    let e₂ := explChoicesMaxFF I env atomIntr ψ₂
    match b₁, b₂ with
    | false, false =>
      if i₁ < i₂ then e₂
      else if i₂ < i₁ then e₁
      else e₁ ∪ e₂
    | false, true => e₁
    | true, false => e₂
    | true, true =>
      if i₁ < i₂ then e₂
      else if i₂ < i₁ then e₁
      else finsetUnionProd e₁ e₂
  | .or ψ₁ ψ₂ => explChoicesMaxFF I env atomIntr (rewriteStep (.or ψ₁ ψ₂))
  | .imp ψ₁ ψ₂ => explChoicesMaxFF I env atomIntr (rewriteStep (.imp ψ₁ ψ₂))
  | .iff ψ₁ ψ₂ => explChoicesMaxFF I env atomIntr (rewriteStep (.iff ψ₁ ψ₂))
  | .all x σ ψ => explChoicesMaxFF I env atomIntr (rewriteStep (.all x σ ψ))
  | .ex x σ ψ => explChoicesMaxFF I env atomIntr (rewriteStep (.ex x σ ψ))
termination_by φ.weight
decreasing_by
  · simp
  · simp; omega
  · simp; omega
  · exact weight_rewriteStep_lt (.or _ _) trivial
  · exact weight_rewriteStep_lt (.imp _ _) trivial
  · exact weight_rewriteStep_lt (.iff _ _) trivial
  · exact weight_rewriteStep_lt (.all _ _ _) trivial
  · exact weight_rewriteStep_lt (.ex _ _ _) trivial

/-- Universe `{a, b, c}` for `Example 1` (`motivatinginterest`, `main.tex:138-142, 242-250`). -/
inductive Ex1Obj : Type
  | a | b | c
  deriving DecidableEq

/-- Predicates `p` and `q` for `Example 1` (`motivatinginterest`). -/
inductive Ex1Pred : Type
  | p | q
  deriving DecidableEq

/-- Single-sorted signature for `Example 1`. -/
abbrev ex1Sig : Signature.{0, 0, 0} where
  U := Ex1Obj
  SortId := Unit
  Pred := Ex1Pred
  arity := fun _ ↦ 1
  sortDom := fun _ ↦ [.a, .b, .c]
  sortDom_nonempty := fun _ ↦ by simp

/-- Interpretation of `Example 1`: `p(a), q(a), q(c)` are true; `p(b), p(c), q(b)` are false. -/
@[expose]
def ex1Interp : Interpretation ex1Sig := fun atom ↦
  match atom.pred, atom.args 0 with
  | .p, .a => true
  | .q, .a => true
  | .q, .c => true
  | _, _ => false

/-- The quantified formula `∀ x. (p(x) → q(x))` of `Example 1`. -/
@[expose]
def ex1Formula : Formula ex1Sig Unit :=
  .all () () (.imp (.pred .p (fun _ ↦ .var ())) (.pred .q (fun _ ↦ .var ())))

/-- Positive ground literal `q(x)` in `Example 1`. -/
@[expose]
def ex1QLit (x : Ex1Obj) : GroundLit ex1Sig :=
  GroundLit.pos (.pred ⟨.q, fun _ ↦ x⟩)

/-- `Example 1` (`main.tex:141`): `∀ x. (p(x) → q(x))` is true under `ex1Interp`. -/
theorem example1_formula_sat : Sat ex1Interp (fun _ ↦ .a) ex1Formula :=
  rfl

/-- `Example 1` (`motivatinginterest`, `main.tex:138-142, 242-250`): whenever every `p(x)` has
strictly lower interest than every `q(y)`, `expl(∀ x. (p(x) → q(x)))` is uniquely `{q(a)}`. -/
theorem example1_expl [LinearOrder α] (atomIntr : GroundAtom ex1Sig → α)
    (hpq : ∀ x y : Ex1Obj,
      atomIntr (.pred ⟨.p, fun _ ↦ x⟩) < atomIntr (.pred ⟨.q, fun _ ↦ y⟩)) :
    explChoices ex1Interp (fun _ ↦ .a) atomIntr ex1Formula = {{ex1QLit .a}} := by
  let env : Unit → Ex1Obj := fun _ ↦ .a
  let pF : Ex1Obj → Formula ex1Sig Unit := fun x ↦ .pred .p (fun _ ↦ .const x)
  let qF : Ex1Obj → Formula ex1Sig Unit := fun x ↦ .pred .q (fun _ ↦ .const x)
  let f : Ex1Obj → Formula ex1Sig Unit := fun x ↦ .imp (pF x) (qF x)
  have hrew : rewriteStep ex1Formula = .and (f .a) (.and (f .b) (f .c)) := rfl
  have hfa_eval : evalB ex1Interp env (f .a) = true := rfl
  have hfb_eval : evalB ex1Interp env (f .b) = true := rfl
  have hfc_eval : evalB ex1Interp env (f .c) = true := rfl
  have hbc_eval : evalB ex1Interp env (.and (f .b) (f .c)) = true := rfl
  have hfa_intr : intr ex1Interp env atomIntr (f .a) = atomIntr (.pred ⟨.q, fun _ ↦ .a⟩) := by
    rw [intr, rewriteStep_imp, intr, intr]
    have h₁ : evalB ex1Interp env (pF .a) = true := rfl
    have h₂ : evalB ex1Interp env (.not (qF .a)) = false := rfl
    simp only [h₁, h₂]; rw [intr, intr]; rfl
  have hfa_expl : explChoices ex1Interp env atomIntr (f .a) = {{ex1QLit .a}} := by
    rw [explChoices, rewriteStep_imp, explChoices, explChoices]
    have h₁ : evalB ex1Interp env (pF .a) = true := rfl
    have h₂ : evalB ex1Interp env (.not (qF .a)) = false := rfl
    simp only [h₁, h₂]; rw [explChoices, explChoices]; rfl
  have hfb_intr : intr ex1Interp env atomIntr (f .b) = atomIntr (.pred ⟨.p, fun _ ↦ .b⟩) := by
    rw [intr, rewriteStep_imp, intr, intr]
    have h₁ : evalB ex1Interp env (pF .b) = false := rfl
    have h₂ : evalB ex1Interp env (.not (qF .b)) = true := rfl
    simp only [h₁, h₂]; rw [intr]; rfl
  have hfc_intr : intr ex1Interp env atomIntr (f .c) = atomIntr (.pred ⟨.p, fun _ ↦ .c⟩) := by
    rw [intr, rewriteStep_imp, intr, intr]
    have h₁ : evalB ex1Interp env (pF .c) = false := rfl
    have h₂ : evalB ex1Interp env (.not (qF .c)) = false := rfl
    simp only [h₁, h₂]; rw [intr, intr, intr]
    exact min_eq_left (hpq .c .c).le
  have hbc_intr : intr ex1Interp env atomIntr (.and (f .b) (f .c)) =
      max (atomIntr (.pred ⟨.p, fun _ ↦ .b⟩)) (atomIntr (.pred ⟨.p, fun _ ↦ .c⟩)) := by
    rw [intr]; simp only [hfb_eval, hfc_eval, hfb_intr, hfc_intr]
  have hlt : intr ex1Interp env atomIntr (.and (f .b) (f .c)) <
      intr ex1Interp env atomIntr (f .a) := by
    rw [hbc_intr, hfa_intr]; exact max_lt (hpq .b .a) (hpq .c .a)
  change explChoices ex1Interp env atomIntr ex1Formula = _
  conv_lhs => rw [ex1Formula, explChoices]
  change explChoices ex1Interp env atomIntr (rewriteStep ex1Formula) = _
  rw [hrew, explChoices]
  simp only [hfa_eval, hbc_eval, hlt, not_lt_of_gt hlt, ↓reduceIte, hfa_expl]

/-- Contrast theorem (`main.tex:250`): if the false-false conjunction rule instead chose the
*more* interesting conjunct (`explChoicesMaxFF`), then `Example 1` with uniform `q`-interest would
erroneously produce `{q(a), q(c)}` instead of `{q(a)}`. -/
theorem example1_maxFF_contrast [LinearOrder α] (atomIntr : GroundAtom ex1Sig → α)
    (hpq : ∀ x y : Ex1Obj,
      atomIntr (.pred ⟨.p, fun _ ↦ x⟩) < atomIntr (.pred ⟨.q, fun _ ↦ y⟩))
    (hqq : atomIntr (.pred ⟨.q, fun _ ↦ .a⟩) = atomIntr (.pred ⟨.q, fun _ ↦ .c⟩)) :
    explChoicesMaxFF ex1Interp (fun _ ↦ .a) atomIntr ex1Formula =
      {{ex1QLit .a, ex1QLit .c}} := by
  let env : Unit → Ex1Obj := fun _ ↦ .a
  let pF : Ex1Obj → Formula ex1Sig Unit := fun x ↦ .pred .p (fun _ ↦ .const x)
  let qF : Ex1Obj → Formula ex1Sig Unit := fun x ↦ .pred .q (fun _ ↦ .const x)
  let f : Ex1Obj → Formula ex1Sig Unit := fun x ↦ .imp (pF x) (qF x)
  have hrew : rewriteStep ex1Formula = .and (f .a) (.and (f .b) (f .c)) := rfl
  have hfa_eval : evalB ex1Interp env (f .a) = true := rfl
  have hfb_eval : evalB ex1Interp env (f .b) = true := rfl
  have hfc_eval : evalB ex1Interp env (f .c) = true := rfl
  have hbc_eval : evalB ex1Interp env (.and (f .b) (f .c)) = true := rfl
  have hfa_intr : intrMaxFF ex1Interp env atomIntr (f .a) =
      atomIntr (.pred ⟨.q, fun _ ↦ .a⟩) := by
    rw [intrMaxFF, rewriteStep_imp, intrMaxFF, intrMaxFF]
    have h₁ : evalB ex1Interp env (pF .a) = true := rfl
    have h₂ : evalB ex1Interp env (.not (qF .a)) = false := rfl
    simp only [h₁, h₂]; rw [intrMaxFF, intrMaxFF]; rfl
  have hfa_expl : explChoicesMaxFF ex1Interp env atomIntr (f .a) = {{ex1QLit .a}} := by
    rw [explChoicesMaxFF, rewriteStep_imp, explChoicesMaxFF, explChoicesMaxFF]
    have h₁ : evalB ex1Interp env (pF .a) = true := rfl
    have h₂ : evalB ex1Interp env (.not (qF .a)) = false := rfl
    simp only [h₁, h₂]; rw [explChoicesMaxFF, explChoicesMaxFF]; rfl
  have hfb_intr : intrMaxFF ex1Interp env atomIntr (f .b) =
      atomIntr (.pred ⟨.p, fun _ ↦ .b⟩) := by
    rw [intrMaxFF, rewriteStep_imp, intrMaxFF, intrMaxFF]
    have h₁ : evalB ex1Interp env (pF .b) = false := rfl
    have h₂ : evalB ex1Interp env (.not (qF .b)) = true := rfl
    simp only [h₁, h₂]; rw [intrMaxFF]; rfl
  have hfc_intr : intrMaxFF ex1Interp env atomIntr (f .c) =
      atomIntr (.pred ⟨.q, fun _ ↦ .c⟩) := by
    rw [intrMaxFF, rewriteStep_imp, intrMaxFF, intrMaxFF]
    have h₁ : evalB ex1Interp env (pF .c) = false := rfl
    have h₂ : evalB ex1Interp env (.not (qF .c)) = false := rfl
    simp only [h₁, h₂]; rw [intrMaxFF, intrMaxFF, intrMaxFF]
    exact max_eq_right (hpq .c .c).le
  have hfc_expl : explChoicesMaxFF ex1Interp env atomIntr (f .c) = {{ex1QLit .c}} := by
    rw [explChoicesMaxFF, rewriteStep_imp, explChoicesMaxFF, explChoicesMaxFF]
    have h₁ : evalB ex1Interp env (pF .c) = false := rfl
    have h₂ : evalB ex1Interp env (.not (qF .c)) = false := rfl
    have hpc_qc : intrMaxFF ex1Interp env atomIntr (pF .c) <
        intrMaxFF ex1Interp env atomIntr (.not (qF .c)) := by
      rw [intrMaxFF, intrMaxFF, intrMaxFF]; exact hpq .c .c
    simp only [h₁, h₂, hpc_qc, ↓reduceIte]; rw [explChoicesMaxFF, explChoicesMaxFF]; rfl
  have hbc_intr : intrMaxFF ex1Interp env atomIntr (.and (f .b) (f .c)) =
      atomIntr (.pred ⟨.q, fun _ ↦ .c⟩) := by
    rw [intrMaxFF]; simp only [hfb_eval, hfc_eval, hfb_intr, hfc_intr]
    exact max_eq_right (hpq .b .c).le
  have hbc_expl : explChoicesMaxFF ex1Interp env atomIntr (.and (f .b) (f .c)) =
      {{ex1QLit .c}} := by
    rw [explChoicesMaxFF]
    have hlt_bc : intrMaxFF ex1Interp env atomIntr (f .b) <
        intrMaxFF ex1Interp env atomIntr (f .c) := by
      rw [hfb_intr, hfc_intr]; exact hpq .b .c
    simp only [hfb_eval, hfc_eval, hlt_bc, ↓reduceIte, hfc_expl]
  change explChoicesMaxFF ex1Interp env atomIntr ex1Formula = _
  conv_lhs => rw [ex1Formula, explChoicesMaxFF]
  change explChoicesMaxFF ex1Interp env atomIntr (rewriteStep ex1Formula) = _
  rw [hrew, explChoicesMaxFF]
  have heq : intrMaxFF ex1Interp env atomIntr (f .a) =
      intrMaxFF ex1Interp env atomIntr (.and (f .b) (f .c)) := by
    rw [hfa_intr, hbc_intr, hqq]
  simp only [hfa_eval, hbc_eval, heq, lt_self_iff_false, ↓reduceIte, hfa_expl, hbc_expl,
    finsetUnionProd, Finset.biUnion_singleton, Finset.image_singleton, Finset.singleton_union]

end Section3And5Examples

end Papers.arxiv_2603_21788
