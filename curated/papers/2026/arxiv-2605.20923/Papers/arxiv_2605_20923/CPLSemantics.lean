module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Bollig, "Causal Past Logic for
   Runtime Verification of Distributed LLM Agent Workflows", arXiv:2605.20923,
   https://arxiv.org/abs/2605.20923. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20923.MSC
public import Papers.arxiv_2605_20923.CPLSyntax

/-!
# Denotational Semantics of Causal Past Logic

This module formalizes Section 4 (`def:cpl-semantics`, `main.tex:548-642`) of Benedikt Bollig,
*Causal Past Logic for Runtime Verification of Distributed LLM Agent Workflows*
(`arXiv:2605.20923`): partial variable-term evaluation, atomic condition evaluation, the
inductive satisfaction relation `M, e ⊨ φ`, the past-time `Since` recurrence, and exact
semantic characterizations of the derived operators `P_A(φ)`, `P φ`, and `Seen_A`.

## Main definitions

* `Papers.arxiv_2605_20923.MSC.evalTerm` — partial evaluation `⟦t⟧_M(e) : Option Val`
  (`main.tex:548-555`).
* `Papers.arxiv_2605_20923.evalAtom` — atomic condition evaluation returning `false`
  whenever any argument variable term is undefined (`main.tex:555-558`).
* `Papers.arxiv_2605_20923.MSC.Satisfies` — Definition 3 (`main.tex:578-602`),
  inductive satisfaction relation `M, e ⊨ φ`.

## Main results

* `Papers.arxiv_2605_20923.evalAtom_congr` — atomic evaluation depends only on the term
  values of the arguments appearing in `α.args`.
* `Papers.arxiv_2605_20923.MSC.satisfies_since_iff` — past-time recurrence
  `φ₁ S φ₂ ≡ φ₂ ∨ (φ₁ ∧ Y(φ₁ S φ₂))` (`main.tex:866-870`).
* `Papers.arxiv_2605_20923.MSC.satisfies_pastAt_iff`, `MSC.satisfies_past_iff`,
  `MSC.satisfies_seen_iff` — exact semantics of `P_A`, `P`, and `Seen_A` (`main.tex:610-641`).
-/

public section

namespace Papers.arxiv_2605_20923

universe u v w z p

section AtomicEval

variable {L : Type u} {Var : Type w} {Val : Type z} {Pred : Type p}

/-- Evaluate an atomic condition `α = p(t₁, ..., tₙ)` given an application predicate
interpretation `interp` and a partial term evaluator `evalTerm` (`main.tex:555-558, 748-750`).
Returns `false` whenever any variable term in `α.args` is undefined (`none`). -/
@[expose] def evalAtom (interp : Pred → List Val → Bool)
    (evalTerm : VarTerm L Var → Option Val) (α : Atom L Var Pred) : Bool :=
  match α.args.mapM evalTerm with
  | some vals => interp α.pred vals
  | none => false

private theorem list_mapM_option_congr {α β : Type*} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | hd :: tl, h => by
    have hhd : f hd = g hd := h hd (List.mem_cons_self ..)
    have htl : tl.mapM f = tl.mapM g :=
      list_mapM_option_congr (fun a ha ↦ h a (List.mem_cons_of_mem hd ha))
    simp only [List.mapM_cons, hhd, htl]

/-- Atomic condition evaluation when all arguments evaluate to values `vals`. -/
theorem evalAtom_eq_of_mapM_some (interp : Pred → List Val → Bool)
    {f : VarTerm L Var → Option Val} {α : Atom L Var Pred} {vals : List Val}
    (h : α.args.mapM f = some vals) :
    evalAtom interp f α = interp α.pred vals := by
  unfold evalAtom
  rw [h]

/-- Atomic condition evaluation when at least one argument is undefined. -/
theorem evalAtom_eq_false_of_mapM_none (interp : Pred → List Val → Bool)
    {f : VarTerm L Var → Option Val} {α : Atom L Var Pred}
    (h : α.args.mapM f = none) :
    evalAtom interp f α = false := by
  unfold evalAtom
  rw [h]

/-- Atomic condition evaluation depends only on the values of variable terms occurring in
`α.args`. -/
theorem evalAtom_congr (interp : Pred → List Val → Bool)
    {f g : VarTerm L Var → Option Val} {α : Atom L Var Pred}
    (h : ∀ t ∈ α.args, f t = g t) :
    evalAtom interp f α = evalAtom interp g α := by
  unfold evalAtom
  rw [list_mapM_option_congr h]

end AtomicEval

namespace MSC

variable {L : Type u} {E : Type v} {Var : Type w} {Val : Type z} {Pred : Type p}
variable (M : MSC L E Var Val)

/-- Partial denotational evaluation of a variable term at event `e` (`main.tex:548-555`):
`⟦x⟧_M(e) = some (val e x)` and `⟦@A.x⟧_M(e) = (last_A(e)).map (fun f ↦ val f x)`. -/
noncomputable def evalTerm (e : E) : VarTerm L Var → Option Val
  | .localVar x => some (M.val e x)
  | .atField A x => (M.lastVisible A e).map (fun f ↦ M.val f x)

/-- Evaluation of a local variable term at `e`. -/
@[simp]
theorem evalTerm_localVar (e : E) (x : Var) :
    M.evalTerm e (.localVar x) = some (M.val e x) := by
  unfold evalTerm
  rfl

/-- Evaluation of a cross-lifeline variable term `@A.x` at `e`. -/
@[simp]
theorem evalTerm_atField (e : E) (A : L) (x : Var) :
    M.evalTerm e (.atField A x) = (M.lastVisible A e).map (fun f ↦ M.val f x) := by
  unfold evalTerm
  rfl

/-- **Definition 3 (CPL semantics, `main.tex:578-602`)**:
Denotational satisfaction relation `M, e ⊨ φ` for an MSC `M`, predicate interpretation
`interp`, event `e ∈ E`, and CPL formula `φ`. -/
def Satisfies (interp : Pred → List Val → Bool) : E → Formula L Var Pred → Prop
  | e, .atom α => evalAtom interp (M.evalTerm e) α = true
  | e, .atLifeline A φ => ∃ f : E, M.lastVisible A e = some f ∧ Satisfies interp f φ
  | e, .prev φ => ∃ f : E, M.lastLocal e = some f ∧ Satisfies interp f φ
  | e, .since φ₁ φ₂ =>
      ∃ f : E, M.localLe f e ∧ Satisfies interp f φ₂ ∧
        ∀ g : E, M.localLt f g → M.localLe g e → Satisfies interp g φ₁
  | e, .and φ₁ φ₂ => Satisfies interp e φ₁ ∧ Satisfies interp e φ₂
  | e, .or φ₁ φ₂ => Satisfies interp e φ₁ ∨ Satisfies interp e φ₂
  | e, .not φ => ¬ Satisfies interp e φ

/-- Satisfaction of an atomic condition. -/
theorem satisfies_atom_iff (interp : Pred → List Val → Bool) (e : E) (α : Atom L Var Pred) :
    M.Satisfies interp e (.atom α) ↔ evalAtom interp (M.evalTerm e) α = true :=
  Iff.rfl

/-- Satisfaction of `@A(φ)`. -/
theorem satisfies_atLifeline_iff (interp : Pred → List Val → Bool) (e : E) (A : L)
    (φ : Formula L Var Pred) :
    M.Satisfies interp e (.atLifeline A φ) ↔
      ∃ f : E, M.lastVisible A e = some f ∧ M.Satisfies interp f φ :=
  Iff.rfl

/-- Non-strict self-lifeline evaluation: if `pid e = A`, then `M, e ⊨ @A(φ) ↔ M, e ⊨ φ`
(`main.tex:559-561, 857`). -/
theorem satisfies_atLifeline_self (interp : Pred → List Val → Bool) {A : L} {e : E}
    (he : M.pid e = A) (φ : Formula L Var Pred) :
    M.Satisfies interp e (.atLifeline A φ) ↔ M.Satisfies interp e φ := by
  rw [M.satisfies_atLifeline_iff, M.lastVisible_self he]
  constructor
  · rintro ⟨f, hf, hsat⟩
    cases hf
    exact hsat
  · intro hsat
    exact ⟨e, rfl, hsat⟩

/-- Satisfaction of `Y φ`. -/
theorem satisfies_prev_iff (interp : Pred → List Val → Bool) (e : E)
    (φ : Formula L Var Pred) :
    M.Satisfies interp e (.prev φ) ↔
      ∃ f : E, M.lastLocal e = some f ∧ M.Satisfies interp f φ :=
  Iff.rfl

/-- Satisfaction of `φ₁ ∧ φ₂`. -/
theorem satisfies_and_iff (interp : Pred → List Val → Bool) (e : E)
    (φ₁ φ₂ : Formula L Var Pred) :
    M.Satisfies interp e (.and φ₁ φ₂) ↔
      M.Satisfies interp e φ₁ ∧ M.Satisfies interp e φ₂ :=
  Iff.rfl

/-- Satisfaction of `φ₁ ∨ φ₂`. -/
theorem satisfies_or_iff (interp : Pred → List Val → Bool) (e : E)
    (φ₁ φ₂ : Formula L Var Pred) :
    M.Satisfies interp e (.or φ₁ φ₂) ↔
      M.Satisfies interp e φ₁ ∨ M.Satisfies interp e φ₂ :=
  Iff.rfl

/-- Satisfaction of `¬φ`. -/
theorem satisfies_not_iff (interp : Pred → List Val → Bool) (e : E)
    (φ : Formula L Var Pred) :
    M.Satisfies interp e (.not φ) ↔ ¬ M.Satisfies interp e φ :=
  Iff.rfl

/-- **Past-time Since recurrence (`main.tex:866-870`)**:
`M, e ⊨ φ₁ S φ₂` iff either `M, e ⊨ φ₂`, or `M, e ⊨ φ₁` and `M, e ⊨ Y(φ₁ S φ₂)`. -/
theorem satisfies_since_iff (interp : Pred → List Val → Bool) (e : E)
    (φ₁ φ₂ : Formula L Var Pred) :
    M.Satisfies interp e (.since φ₁ φ₂) ↔
      M.Satisfies interp e φ₂ ∨
        (M.Satisfies interp e φ₁ ∧ M.Satisfies interp e (.prev (.since φ₁ φ₂))) := by
  constructor
  · rintro ⟨f, hfe, hf₂, hmid⟩
    by_cases heq : f = e
    · subst heq
      exact Or.inl hf₂
    · right
      have hflt : M.localLt f e := M.localLt_iff.mpr ⟨hfe, heq⟩
      refine ⟨hmid e hflt (M.localLe_refl e), ?_⟩
      obtain ⟨ePrev, hsucc, _⟩ := M.localLt_iff_exists_localSucc_le.mp hflt
      have hlast : M.lastLocal e = some ePrev := M.lastLocal_eq_some_iff_localSucc.mpr hsucc
      have hmax := (M.lastLocal_eq_some_iff_max.mp hlast).2
      refine ⟨ePrev, hlast, f, hmax f hflt, hf₂, fun g hfg hgp ↦ ?_⟩
      exact hmid g hfg (M.localLe_trans hgp (M.localLe_of_localSucc hsucc))
  · rintro (he₂ | ⟨he₁, ePrev, hlast, f, hfp, hf₂, hmid⟩)
    · refine ⟨e, M.localLe_refl e, he₂, fun g heg hge ↦ ?_⟩
      obtain ⟨hleg, hne⟩ := M.localLt_iff.mp heg
      exact (hne (M.localLe_antisymm hleg hge)).elim
    · have hsucc : M.localSucc ePrev e := M.lastLocal_eq_some_iff_localSucc.mp hlast
      have hmax := (M.lastLocal_eq_some_iff_max.mp hlast).2
      refine ⟨f, M.localLe_trans hfp (M.localLe_of_localSucc hsucc), hf₂, fun g hfg hge ↦ ?_⟩
      by_cases hgeq : g = e
      · exact hgeq ▸ he₁
      · exact hmid g hfg (hmax g (M.localLt_iff.mpr ⟨hge, hgeq⟩))

/-- The encoded tautology `Formula.top p₀` holds at every event. -/
theorem satisfies_top (interp : Pred → List Val → Bool) (e : E) (p₀ : Pred) :
    M.Satisfies interp e (.top p₀) := by
  change M.Satisfies interp e (.atom ⟨p₀, []⟩) ∨ ¬ M.Satisfies interp e (.atom ⟨p₀, []⟩)
  exact Classical.em _

/-- Semantic characterization of `Seen_A := @A(true)` (`main.tex:636-641`):
`M, e ⊨ Seen_A` iff some event on lifeline `A` is causally visible from `e`. -/
theorem satisfies_seen_iff (interp : Pred → List Val → Bool) (e : E) (p₀ : Pred) (A : L) :
    M.Satisfies interp e (.seen p₀ A) ↔ (M.lastVisible A e).isSome := by
  rw [Formula.seen_eq_atLifeline, M.satisfies_atLifeline_iff, Option.isSome_iff_exists]
  constructor
  · rintro ⟨f, hf, _⟩
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, hf, M.satisfies_top interp f p₀⟩

/-- Semantic characterization of lifeline-specific causal past `P_A(φ) := @A(true S φ)`
(`main.tex:617-626`): `M, e ⊨ P_A(φ)` iff some `A`-event in the causal past of `e`
satisfies `φ`. -/
theorem satisfies_pastAt_iff (interp : Pred → List Val → Bool) (e : E) (A : L)
    (φ : Formula L Var Pred) :
    M.Satisfies interp e (.pastAt A φ) ↔
      ∃ f : E, M.pid f = A ∧ M.causalLe f e ∧ M.Satisfies interp f φ := by
  rw [Formula.pastAt_eq_atLifeline, M.satisfies_atLifeline_iff]
  constructor
  · rintro ⟨fMax, hfMax, f, hffMax, hfφ, _⟩
    obtain ⟨hfMaxA, hfMaxe, _⟩ := M.lastVisible_eq_some_iff.mp hfMax
    exact ⟨f, (M.localLe_pid hffMax).trans hfMaxA,
      M.causalLe_trans (M.causalLe_of_localLe hffMax) hfMaxe, hfφ⟩
  · rintro ⟨f, hfA, hfe, hfφ⟩
    have hisSome : (M.lastVisible A e).isSome := M.lastVisible_isSome_iff.mpr ⟨f, hfA, hfe⟩
    obtain ⟨fMax, hfMax⟩ := Option.isSome_iff_exists.mp hisSome
    obtain ⟨_, _, hfmax⟩ := M.lastVisible_eq_some_iff.mp hfMax
    refine ⟨fMax, hfMax, f, hfmax f hfA hfe, hfφ, fun g _ _ ↦ ?_⟩
    exact Classical.em (M.Satisfies interp g φ)

/-- Semantic characterization of global causal past `P φ` (`main.tex:610-626`):
when `lifelines` enumerates all lifelines in `L`, `M, e ⊨ P φ` iff some event in the
causal past of `e` satisfies `φ`. -/
theorem satisfies_past_iff (interp : Pred → List Val → Bool) (e : E)
    (lifelines : List L) (hall : ∀ B : L, B ∈ lifelines) (φ : Formula L Var Pred) :
    M.Satisfies interp e (.past lifelines φ) ↔
      ∃ f : E, M.causalLe f e ∧ M.Satisfies interp f φ := by
  have hfold : ∀ (ls : List L),
      M.Satisfies interp e (Formula.past ls φ) ↔
        ∃ B ∈ ls, M.Satisfies interp e (.pastAt B φ) := by
    intro ls
    induction ls with
    | nil =>
      change (M.Satisfies interp e φ ∧ ¬ M.Satisfies interp e φ) ↔
        ∃ B ∈ ([] : List L), M.Satisfies interp e (.pastAt B φ)
      simp
    | cons B tl ih =>
      change (M.Satisfies interp e (.pastAt B φ) ∨ M.Satisfies interp e (Formula.past tl φ)) ↔
        ∃ C ∈ B :: tl, M.Satisfies interp e (.pastAt C φ)
      rw [ih]
      constructor
      · rintro (hB | ⟨C, hC, hsat⟩)
        · exact ⟨B, List.mem_cons_self .., hB⟩
        · exact ⟨C, List.mem_cons_of_mem B hC, hsat⟩
      · rintro ⟨C, hC, hsat⟩
        rcases List.mem_cons.mp hC with rfl | htl
        · exact Or.inl hsat
        · exact Or.inr ⟨C, htl, hsat⟩
  rw [hfold]
  constructor
  · rintro ⟨B, _, hsat⟩
    obtain ⟨f, _, hfe, hfφ⟩ := (M.satisfies_pastAt_iff interp e B φ).mp hsat
    exact ⟨f, hfe, hfφ⟩
  · rintro ⟨f, hfe, hfφ⟩
    exact ⟨M.pid f, hall (M.pid f),
      (M.satisfies_pastAt_iff interp e (M.pid f) φ).mpr ⟨f, rfl, hfe, hfφ⟩⟩

end MSC

end Papers.arxiv_2605_20923
