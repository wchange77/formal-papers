module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Lopes Soares, "A Deductive
   Verification Framework For Higher Order Programs", arXiv:2011.14044,
   https://arxiv.org/abs/2011.14044. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Confluence
public import Cslib.Foundations.Relation.RelatesInSteps
public import Cslib.Foundations.Syntax.Congruence
public import Cslib.Foundations.Syntax.Context
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Equiv.Defs

/-!
# Case Study 2: Small-Step Arithmetic Interpreter and `lemma post_eval`

Formalizes Section 5.2 (`main.tex:420-514`) and Appendix F (`main.tex:796-811`) of
`arXiv:2011.14044`:

* Expression AST `Exp` (`Const of integer | Sub of exp * exp`), denotational evaluator `eval`,
  predicates `isValue` and `isRedex`, and `headReduction`.
* Evaluation contexts `EvalCtx` implementing `Cslib.HasContext Exp` and small-step reduction
  `Step` (`Sub (Const v₁) (Const v₂) ⟶ Const (v₁ - v₂)` and context congruence
  `e ⟶ e' ⊢ C[e] ⟶ C[e']`), proved deterministic, terminating, confluent, and convergent using
  `Cslib.Foundations.Relation.Confluence` and `Cslib.Foundations.Relation.RelatesInSteps`.
* Defunctionalized continuations `Kont0` (`K2 | K1 e c | K0 n c`, isomorphic to `EvalCtx`),
  `post0`, `apply0`, `decomposeTerm`, `decompose`, and `red`, together with their higher-order CPS
  counterparts.
* The paper's explicit `lemma post_eval` (`main.tex:505-509`, Appendix F `main.tex:798-810`),
  its `Cslib.LawfulCongruence` instance, the generalized meta-lemma (`main.tex:511`), full
  correctness and termination of `red` (`red e = eval e`), and the Section 5.2 / Appendix F
  limitation (`main.tex:513, 809`) proving that extending `Kont0` with an unrelated `exp → exp`
  continuation refutes universal `post_eval` unless guarded by context membership.

## Main definitions

* `Papers.arxiv_2011_14044.Exp`, `EvalCtx`, `Step`: Expression language, evaluation contexts,
  and small-step semantics.
* `Papers.arxiv_2011_14044.Kont0`, `post0`, `apply0`, `decomposeTerm`, `decompose`, `red`:
  Defunctionalized decomposition and small-step interpreter.

## Main results

* `Papers.arxiv_2011_14044.post_eval`: Explicit lemma from `main.tex:505-509` and Appendix F.
* `Papers.arxiv_2011_14044.post_meta_congr`: Generalized meta-lemma (`main.tex:511`).
* `Papers.arxiv_2011_14044.decomposeTerm_spec`, `decompose_spec`, `red_eq_eval`: Why3
  verification conditions and total correctness of the interpreter (`main.tex:468-500`).
* `Papers.arxiv_2011_14044.step_convergent` and `relatesInSteps_const_eval`: Determinism,
  termination, confluence, and exact `numSubs`-step reduction to `Const (eval e)`.
* `Papers.arxiv_2011_14044.not_extended_post_eval` and
  `extended_post_eval_of_isContext`: Formalization of the Section 5.2 / Appendix F limitation.
-/

public section

namespace Papers.arxiv_2011_14044

/-! ### Expressions, Evaluation, and Small-Step Semantics (`main.tex:425-448`) -/

/-- Arithmetic expressions consisting of integer constants and subtractions (`main.tex:425`). -/
inductive Exp : Type where
  /-- Integer literal `Const v`. -/
  | const (v : ℤ) : Exp
  /-- Subtraction `Sub e₁ e₂`. -/
  | sub (e₁ e₂ : Exp) : Exp
  deriving DecidableEq, Repr

instance instInhabitedExp : Inhabited Exp := ⟨.const 0⟩

/-- Big-step denotational semantics of `Exp` (`main.tex:499`). -/
def eval : Exp → ℤ
  | .const v => v
  | .sub e₁ e₂ => eval e₁ - eval e₂

/-- Equation lemma for `eval` on `Exp.const`. -/
@[simp]
theorem eval_const (v : ℤ) : eval (.const v) = v := by
  simp [eval]

/-- Equation lemma for `eval` on `Exp.sub`. -/
@[simp]
theorem eval_sub (e₁ e₂ : Exp) : eval (.sub e₁ e₂) = eval e₁ - eval e₂ := by
  simp [eval]

/-- Number of `Sub` nodes in an expression; decreases by `1` at every small reduction step. -/
def Exp.numSubs : Exp → ℕ
  | .const _ => 0
  | .sub e₁ e₂ => e₁.numSubs + e₂.numSubs + 1

/-- Equation lemma for `Exp.numSubs` on `Exp.const`. -/
@[simp]
theorem Exp.numSubs_const (v : ℤ) : (Exp.const v).numSubs = 0 := by
  simp [Exp.numSubs]

/-- Equation lemma for `Exp.numSubs` on `Exp.sub`. -/
@[simp]
theorem Exp.numSubs_sub (e₁ e₂ : Exp) :
    (Exp.sub e₁ e₂).numSubs = e₁.numSubs + e₂.numSubs + 1 := by
  simp [Exp.numSubs]

/-- Value predicate `is_value e` (`main.tex:469, 475`): `e` is an integer constant. -/
def isValue : Exp → Prop
  | .const _ => True
  | .sub _ _ => False

/-- Equation lemma for `isValue` on `Exp.const`. -/
@[simp]
theorem isValue_const (v : ℤ) : isValue (.const v) := by
  simp [isValue]

/-- Equation lemma for `isValue` on `Exp.sub`. -/
@[simp]
theorem not_isValue_sub (e₁ e₂ : Exp) : ¬ isValue (.sub e₁ e₂) := by
  simp [isValue]

instance instDecidablePredIsValue : DecidablePred isValue
  | .const _ => isTrue (by simp)
  | .sub _ _ => isFalse (by simp)

/-- Redex predicate `is_redex e` (`main.tex:470, 485`):
`e` has the form `Sub (Const v₁) (Const v₂)`. -/
def isRedex : Exp → Prop
  | .sub (.const _) (.const _) => True
  | _ => False

/-- Equation lemma for `isRedex` on a redex `Sub (Const v₁) (Const v₂)`. -/
@[simp]
theorem isRedex_sub_const_const (v₁ v₂ : ℤ) : isRedex (.sub (.const v₁) (.const v₂)) := by
  simp [isRedex]

/-- Characterization of `isRedex`: `e` is a redex iff `e = Sub (Const v₁) (Const v₂)`. -/
theorem isRedex_iff (e : Exp) :
    isRedex e ↔ ∃ v₁ v₂ : ℤ, e = .sub (.const v₁) (.const v₂) := by
  cases e with
  | const v =>
    simp [isRedex]
  | sub e₁ e₂ =>
    cases e₁ with
    | const v₁ =>
      cases e₂ with
      | const v₂ => simp [isRedex]
      | sub a b => simp [isRedex]
    | sub a b =>
      simp [isRedex]

instance instDecidablePredIsRedex : DecidablePred isRedex
  | .sub (.const _) (.const _) => isTrue (by simp)
  | .const _ => isFalse (by simp [isRedex])
  | .sub (.const _) (.sub _ _) => isFalse (by simp [isRedex])
  | .sub (.sub _ _) _ => isFalse (by simp [isRedex])

/-- Head reduction (`main.tex:430, 497`): contracts `Sub (Const v₁) (Const v₂)` to
`Const (v₁ - v₂)` and leaves non-redexes unchanged. -/
@[expose]
def headReduction : Exp → Exp
  | .sub (.const v₁) (.const v₂) => .const (v₁ - v₂)
  | e => e

/-- Equation lemma for `headReduction` on a redex. -/
@[simp]
theorem headReduction_redex (v₁ v₂ : ℤ) :
    headReduction (.sub (.const v₁) (.const v₂)) = .const (v₁ - v₂) := by
  simp [headReduction]

/-- Equation lemma for `headReduction` on a constant. -/
@[simp]
theorem headReduction_const (v : ℤ) :
    headReduction (.const v) = .const v := by
  simp [headReduction]

/-- Equation lemma for `headReduction` on any non-redex expression. -/
theorem headReduction_of_not_isRedex {e : Exp} (h : ¬ isRedex e) :
    headReduction e = e := by
  cases e with
  | const v => simp [headReduction]
  | sub e₁ e₂ =>
    cases e₁ with
    | const v₁ =>
      cases e₂ with
      | const v₂ => exact False.elim (h (isRedex_sub_const_const v₁ v₂))
      | sub a b => simp [headReduction]
    | sub a b => simp [headReduction]

/-- Head reduction preserves `eval`. -/
theorem headReduction_eval (e : Exp) : eval (headReduction e) = eval e := by
  cases e with
  | const v => simp [headReduction]
  | sub e₁ e₂ =>
    cases e₁ <;> cases e₂ <;> simp [headReduction]

/-- Head reduction strictly decreases `numSubs` by `1` on every redex. -/
theorem headReduction_numSubs {e : Exp} (hr : isRedex e) :
    (headReduction e).numSubs + 1 = e.numSubs := by
  rcases (isRedex_iff e).mp hr with ⟨v₁, v₂, rfl⟩
  simp

/-- Reduction contexts (`main.tex:441-446`): `C ::= □ | C[Sub □ e] | C[Sub (Const v) □]`. -/
inductive EvalCtx : Type where
  /-- Empty context `□`. -/
  | hole : EvalCtx
  /-- Context `C[Sub □ e₂]`. -/
  | subLeft (e₂ : Exp) (c : EvalCtx) : EvalCtx
  /-- Context `C[Sub (Const v) □]`. -/
  | subRight (v : ℤ) (c : EvalCtx) : EvalCtx
  deriving DecidableEq, Repr

instance instInhabitedEvalCtx : Inhabited EvalCtx := ⟨.hole⟩

/-- Plugging an expression into a reduction context `C[e]` (`main.tex:448`). -/
def EvalCtx.fill : EvalCtx → Exp → Exp
  | .hole, e => e
  | .subLeft e₂ c, e => c.fill (.sub e e₂)
  | .subRight v c, e => c.fill (.sub (.const v) e)

/-- Equation lemma for `EvalCtx.fill` on `EvalCtx.hole`. -/
@[simp]
theorem EvalCtx.fill_hole (e : Exp) : EvalCtx.hole.fill e = e := by
  simp [EvalCtx.fill]

/-- Equation lemma for `EvalCtx.fill` on `EvalCtx.subLeft`. -/
@[simp]
theorem EvalCtx.fill_subLeft (e₂ : Exp) (c : EvalCtx) (e : Exp) :
    (EvalCtx.subLeft e₂ c).fill e = c.fill (.sub e e₂) := by
  simp [EvalCtx.fill]

/-- Equation lemma for `EvalCtx.fill` on `EvalCtx.subRight`. -/
@[simp]
theorem EvalCtx.fill_subRight (v : ℤ) (c : EvalCtx) (e : Exp) :
    (EvalCtx.subRight v c).fill e = c.fill (.sub (.const v) e) := by
  simp [EvalCtx.fill]

/-- Canonical `Cslib.HasContext` instance on `Exp` using `EvalCtx`. -/
instance instHasContextExp : Cslib.HasContext Exp where
  Context := EvalCtx
  fill := EvalCtx.fill

/-- Context composition `c₁.comp c₂` satisfying `(c₁.comp c₂).fill e = c₂.fill (c₁.fill e)`. -/
def EvalCtx.comp : EvalCtx → EvalCtx → EvalCtx
  | .hole, c₂ => c₂
  | .subLeft e₂ c₁, c₂ => .subLeft e₂ (c₁.comp c₂)
  | .subRight v c₁, c₂ => .subRight v (c₁.comp c₂)

/-- Plugging into a composed context equals nested plugging. -/
@[simp]
theorem EvalCtx.fill_comp (c₁ c₂ : EvalCtx) (e : Exp) :
    (c₁.comp c₂).fill e = c₂.fill (c₁.fill e) := by
  induction c₁ generalizing e with
  | hole => simp [EvalCtx.comp]
  | subLeft e₂ c₁ ih => simp [EvalCtx.comp, ih]
  | subRight v c₁ ih => simp [EvalCtx.comp, ih]

/-- Appending an outermost left-subtraction frame `Sub □ e₂` to a context. -/
private def EvalCtx.snocLeft (c : EvalCtx) (e₂ : Exp) : EvalCtx :=
  c.comp (.subLeft e₂ .hole)

/-- Appending an outermost right-subtraction frame `Sub (Const v) □` to a context. -/
private def EvalCtx.snocRight (v : ℤ) (c : EvalCtx) : EvalCtx :=
  c.comp (.subRight v .hole)

private theorem EvalCtx.fill_snocLeft (c : EvalCtx) (e₂ e : Exp) :
    (c.snocLeft e₂).fill e = .sub (c.fill e) e₂ := by
  simp [EvalCtx.snocLeft]

private theorem EvalCtx.fill_snocRight (v : ℤ) (c : EvalCtx) (e : Exp) :
    (EvalCtx.snocRight v c).fill e = .sub (.const v) (c.fill e) := by
  simp [EvalCtx.snocRight]

/-- Outermost-frame view of `EvalCtx`: every context is either `hole`, `snocLeft`, or
`snocRight`. -/
private theorem EvalCtx.outer_cases (c : EvalCtx) :
    c = .hole ∨
    (∃ (c' : EvalCtx) (e₂ : Exp), c = c'.snocLeft e₂) ∨
    (∃ (v : ℤ) (c' : EvalCtx), c = EvalCtx.snocRight v c') := by
  induction c with
  | hole => exact Or.inl rfl
  | subLeft e₂ c ih =>
    rcases ih with rfl | ⟨c', e', rfl⟩ | ⟨v, c', rfl⟩
    · exact Or.inr (Or.inl ⟨EvalCtx.hole, e₂, rfl⟩)
    · exact Or.inr (Or.inl ⟨EvalCtx.subLeft e₂ c', e', rfl⟩)
    · exact Or.inr (Or.inr ⟨v, EvalCtx.subLeft e₂ c', rfl⟩)
  | subRight v c ih =>
    rcases ih with rfl | ⟨c', e', rfl⟩ | ⟨v', c', rfl⟩
    · exact Or.inr (Or.inr ⟨v, EvalCtx.hole, rfl⟩)
    · exact Or.inr (Or.inl ⟨EvalCtx.subRight v c', e', rfl⟩)
    · exact Or.inr (Or.inr ⟨v', EvalCtx.subRight v c', rfl⟩)

private theorem EvalCtx.not_isValue_fill (c : EvalCtx) {e : Exp} (hne : ¬ isValue e) :
    ¬ isValue (c.fill e) := by
  induction c generalizing e with
  | hole => simpa using hne
  | subLeft _ _ ih => exact ih (by simp)
  | subRight _ _ ih => exact ih (by simp)

/-- Depth (number of frames) of an evaluation context. -/
private def EvalCtx.depth : EvalCtx → ℕ
  | .hole => 0
  | .subLeft _ c => c.depth + 1
  | .subRight _ c => c.depth + 1

private theorem EvalCtx.depth_comp (c₁ c₂ : EvalCtx) :
    (c₁.comp c₂).depth = c₁.depth + c₂.depth := by
  induction c₁ with
  | hole => simp [EvalCtx.comp, EvalCtx.depth]
  | subLeft e₂ c₁ ih => simp [EvalCtx.comp, EvalCtx.depth, ih]; omega
  | subRight v c₁ ih => simp [EvalCtx.comp, EvalCtx.depth, ih]; omega

/-- Unique redex decomposition for evaluation contexts: if `c₁[r₁] = c₂[r₂]` with both `r₁` and
`r₂` redexes, then `c₁ = c₂` and `r₁ = r₂`. -/
theorem EvalCtx.unique_redex_decomp :
    ∀ {c₁ c₂ : EvalCtx} {r₁ r₂ : Exp},
      isRedex r₁ → isRedex r₂ → c₁.fill r₁ = c₂.fill r₂ → c₁ = c₂ ∧ r₁ = r₂ := by
  intro c₁ c₂ r₁ r₂ hr₁ hr₂ hfill
  have aux : ∀ n : ℕ, ∀ {c₁ c₂ : EvalCtx} {r₁ r₂ : Exp},
      c₁.depth + c₂.depth ≤ n →
      isRedex r₁ → isRedex r₂ → c₁.fill r₁ = c₂.fill r₂ → c₁ = c₂ ∧ r₁ = r₂ := by
    intro n
    induction n with
    | zero =>
      intro c₁ c₂ r₁ r₂ hle _ _ hfill
      cases c₁ <;> cases c₂ <;> simp [EvalCtx.depth] at hle
      simpa using hfill
    | succ n ih =>
      intro c₁ c₂ r₁ r₂ hle hr₁ hr₂ hfill
      have hnv₁ : ¬ isValue r₁ := by
        rcases (isRedex_iff r₁).mp hr₁ with ⟨_, _, rfl⟩; simp
      have hnv₂ : ¬ isValue r₂ := by
        rcases (isRedex_iff r₂).mp hr₂ with ⟨_, _, rfl⟩; simp
      rcases c₁.outer_cases with rfl | ⟨c₁', e₁, rfl⟩ | ⟨v₁, c₁', rfl⟩
      · rcases c₂.outer_cases with rfl | ⟨c₂', e₂, rfl⟩ | ⟨v₂, c₂', rfl⟩
        · exact ⟨rfl, by simpa using hfill⟩
        · rcases (isRedex_iff r₁).mp hr₁ with ⟨u₁, u₂, rfl⟩
          rw [EvalCtx.fill_hole, EvalCtx.fill_snocLeft] at hfill
          injection hfill with hl _
          exact False.elim (c₂'.not_isValue_fill hnv₂ (by rw [← hl]; simp))
        · rcases (isRedex_iff r₁).mp hr₁ with ⟨u₁, u₂, rfl⟩
          rw [EvalCtx.fill_hole, EvalCtx.fill_snocRight] at hfill
          injection hfill with _ hr
          exact False.elim (c₂'.not_isValue_fill hnv₂ (by rw [← hr]; simp))
      · rcases c₂.outer_cases with rfl | ⟨c₂', e₂, rfl⟩ | ⟨v₂, c₂', rfl⟩
        · rcases (isRedex_iff r₂).mp hr₂ with ⟨u₁, u₂, rfl⟩
          rw [EvalCtx.fill_snocLeft, EvalCtx.fill_hole] at hfill
          injection hfill with hl _
          exact False.elim (c₁'.not_isValue_fill hnv₁ (by rw [hl]; simp))
        · rw [EvalCtx.fill_snocLeft, EvalCtx.fill_snocLeft] at hfill
          injection hfill with hl hr
          subst hr
          have hlt : c₁'.depth + c₂'.depth ≤ n := by
            simp only [EvalCtx.snocLeft, EvalCtx.depth_comp, EvalCtx.depth] at hle
            omega
          rcases ih hlt hr₁ hr₂ hl with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
        · rw [EvalCtx.fill_snocLeft, EvalCtx.fill_snocRight] at hfill
          injection hfill with hl _
          exact False.elim (c₁'.not_isValue_fill hnv₁ (by rw [hl]; simp))
      · rcases c₂.outer_cases with rfl | ⟨c₂', e₂, rfl⟩ | ⟨v₂, c₂', rfl⟩
        · rcases (isRedex_iff r₂).mp hr₂ with ⟨u₁, u₂, rfl⟩
          rw [EvalCtx.fill_snocRight, EvalCtx.fill_hole] at hfill
          injection hfill with _ hr
          exact False.elim (c₁'.not_isValue_fill hnv₁ (by rw [hr]; simp))
        · rw [EvalCtx.fill_snocRight, EvalCtx.fill_snocLeft] at hfill
          injection hfill with hl _
          exact False.elim (c₂'.not_isValue_fill hnv₂ (by rw [← hl]; simp))
        · rw [EvalCtx.fill_snocRight, EvalCtx.fill_snocRight] at hfill
          injection hfill with hl hr
          injection hl with hv
          subst hv
          have hlt : c₁'.depth + c₂'.depth ≤ n := by
            simp only [EvalCtx.snocRight, EvalCtx.depth_comp, EvalCtx.depth] at hle
            omega
          rcases ih hlt hr₁ hr₂ hr with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
  exact aux (c₁.depth + c₂.depth) (Nat.le_refl _) hr₁ hr₂ hfill

/-- Small-step operational semantics `e ⟶ e'` from Section 5.2 (`main.tex:429-436`). -/
inductive Step : Exp → Exp → Prop where
  /-- Base contraction rule: `Sub (Const v₁) (Const v₂) ⟶ Const (v₁ - v₂)` (`main.tex:430`). -/
  | head (v₁ v₂ : ℤ) : Step (.sub (.const v₁) (.const v₂)) (.const (v₁ - v₂))
  /-- Evaluation-context congruence rule: `e ⟶ e' ⊢ C[e] ⟶ C[e']` (`main.tex:435`). -/
  | ctx (c : EvalCtx) {e e' : Exp} (h : Step e e') : Step (c.fill e) (c.fill e')

/-- Characterization of `Step` as contracting a single redex inside an evaluation context. -/
theorem step_iff_exists_ctx (e e' : Exp) :
    Step e e' ↔
      ∃ (c : EvalCtx) (v₁ v₂ : ℤ),
        e = c.fill (.sub (.const v₁) (.const v₂)) ∧
        e' = c.fill (.const (v₁ - v₂)) := by
  constructor
  · intro h
    induction h with
    | head v₁ v₂ =>
      exact ⟨.hole, v₁, v₂, rfl, rfl⟩
    | ctx c _ ih =>
      rcases ih with ⟨c', v₁, v₂, rfl, rfl⟩
      exact ⟨c'.comp c, v₁, v₂, by simp, by simp⟩
  · rintro ⟨c, v₁, v₂, rfl, rfl⟩
    exact Step.ctx c (Step.head v₁ v₂)

/-- Plugging an expression into a context shifts `numSubs` additively by the context's own
subtractions. -/
theorem EvalCtx.numSubs_fill (c : EvalCtx) (e₁ e₂ : Exp)
    (h : e₂.numSubs + 1 = e₁.numSubs) :
    (c.fill e₂).numSubs + 1 = (c.fill e₁).numSubs := by
  induction c generalizing e₁ e₂ with
  | hole => simpa using h
  | subLeft _ _ ih =>
    apply ih
    simp only [Exp.numSubs_sub]
    omega
  | subRight _ _ ih =>
    apply ih
    simp only [Exp.numSubs_sub, Exp.numSubs_const]
    omega

/-- Context plugging preserves `eval`-equality. -/
theorem EvalCtx.eval_fill_congr (c : EvalCtx) {e₁ e₂ : Exp} (h : eval e₁ = eval e₂) :
    eval (c.fill e₁) = eval (c.fill e₂) := by
  induction c generalizing e₁ e₂ with
  | hole => simpa using h
  | subLeft _ _ ih =>
    apply ih
    simp [h]
  | subRight _ _ ih =>
    apply ih
    simp [h]

/-- Every small step decreases `numSubs` by exactly `1`. -/
theorem step_numSubs {e e' : Exp} (h : Step e e') : e'.numSubs + 1 = e.numSubs := by
  rcases (step_iff_exists_ctx e e').mp h with ⟨c, v₁, v₂, rfl, rfl⟩
  exact c.numSubs_fill _ _ (by simp)

/-- Small-step reduction preserves denotational evaluation `eval`. -/
theorem step_eval_eq {e e' : Exp} (h : Step e e') : eval e' = eval e := by
  rcases (step_iff_exists_ctx e e').mp h with ⟨c, v₁, v₂, rfl, rfl⟩
  exact c.eval_fill_congr (by simp)

/-- Small-step reduction is deterministic (`Relator.RightUnique Step`). -/
theorem step_deterministic : Relator.RightUnique Step := by
  intro e e₁ e₂ h₁ h₂
  rcases (step_iff_exists_ctx e e₁).mp h₁ with ⟨c₁, u₁, u₂, rfl, rfl⟩
  rcases (step_iff_exists_ctx _ e₂).mp h₂ with ⟨c₂, v₁, v₂, heq, rfl⟩
  rcases EvalCtx.unique_redex_decomp (isRedex_sub_const_const u₁ u₂)
    (isRedex_sub_const_const v₁ v₂) heq with ⟨rfl, hred⟩
  cases hred
  rfl

/-- Small-step reduction is terminating (well-founded in reverse via `Exp.numSubs`). -/
theorem step_terminating : Relation.Terminating Step := by
  have hsub : Subrelation (flip Step) (InvImage (· < ·) Exp.numSubs) := by
    intro a b hab
    have h := step_numSubs hab
    change a.numSubs < b.numSubs
    omega
  exact Subrelation.wf hsub (InvImage.wf Exp.numSubs Nat.lt_wfRel.wf)

/-- Small-step reduction is confluent (via `Cslib`'s `Relation.RightUnique.to_confluent`). -/
theorem step_confluent : Relation.Confluent Step :=
  Relation.RightUnique.to_confluent step_deterministic

/-- Small-step reduction is convergent (both confluent and terminating). -/
theorem step_convergent : Relation.Convergent Step :=
  ⟨step_confluent, step_terminating⟩

/-! ### Defunctionalized Continuations `Kont0`, `post0`, `apply0` (`main.tex:455-509, 798-810`) -/

/-- Defunctionalized continuation ADT for `exp → exp` contexts (`main.tex:798-810`):
`k2` is `fun x ↦ x`, `k1 e c` is `fun x ↦ c (Sub x e)`, and `k0 n c` is
`fun x ↦ c (Sub (Const n) x)`. -/
inductive Kont0 : Type where
  /-- Identity continuation `fun x ↦ x` (`K2` in `main.tex:804`). -/
  | k2 : Kont0
  /-- Left-context continuation `fun x ↦ c (Sub x e)` (`K1` in `main.tex:805`). -/
  | k1 (e : Exp) (c : Kont0) : Kont0
  /-- Right-context continuation `fun x ↦ c (Sub (Const n) x)` (`K0` in `main.tex:807`). -/
  | k0 (n : ℤ) (c : Kont0) : Kont0
  deriving DecidableEq, Repr

instance instInhabitedKont0 : Inhabited Kont0 := ⟨.k2⟩

/-- Map from defunctionalized continuations `Kont0` to evaluation contexts `EvalCtx`. -/
def Kont0.toEvalCtx : Kont0 → EvalCtx
  | .k2 => .hole
  | .k1 e c => .subLeft e c.toEvalCtx
  | .k0 n c => .subRight n c.toEvalCtx

/-- Map from evaluation contexts `EvalCtx` to defunctionalized continuations `Kont0`. -/
def EvalCtx.toKont0 : EvalCtx → Kont0
  | .hole => .k2
  | .subLeft e c => .k1 e c.toKont0
  | .subRight n c => .k0 n c.toKont0

/-- Explicit isomorphism between defunctionalized continuations `Kont0` and evaluation contexts
`EvalCtx`. -/
def kont0EquivEvalCtx : Kont0 ≃ EvalCtx where
  toFun := Kont0.toEvalCtx
  invFun := EvalCtx.toKont0
  left_inv k := by
    induction k with
    | k2 => rfl
    | k1 e c ih => exact congrArg (Kont0.k1 e) ih
    | k0 n c ih => exact congrArg (Kont0.k0 n) ih
  right_inv c := by
    induction c with
    | hole => rfl
    | subLeft e c ih => exact congrArg (EvalCtx.subLeft e) ih
    | subRight n c ih => exact congrArg (EvalCtx.subRight n) ih

/-- Defunctionalized GOSPEL `post0` predicate for `Kont0` (`main.tex:461, 465, 482, 800`). -/
def post0 : Kont0 → Exp → Exp → Prop
  | .k2, x, res => res = x
  | .k1 e₂ c, x, res => post0 c (.sub x e₂) res
  | .k0 v c, x, res => post0 c (.sub (.const v) x) res

/-- Equation lemma for `post0` on `Kont0.k2`. -/
@[simp]
theorem post0_k2 (x res : Exp) : post0 .k2 x res ↔ res = x := by
  simp [post0]

/-- Equation lemma for `post0` on `Kont0.k1`. -/
@[simp]
theorem post0_k1 (e₂ : Exp) (c : Kont0) (x res : Exp) :
    post0 (.k1 e₂ c) x res ↔ post0 c (.sub x e₂) res := by
  simp [post0]

/-- Equation lemma for `post0` on `Kont0.k0`. -/
@[simp]
theorem post0_k0 (v : ℤ) (c : Kont0) (x res : Exp) :
    post0 (.k0 v c) x res ↔ post0 c (.sub (.const v) x) res := by
  simp [post0]

/-- Defunctionalized application `apply0` for `Kont0` (`main.tex:462, 466, 482`). -/
def apply0 : Kont0 → Exp → Exp
  | .k2, x => x
  | .k1 e₂ c, x => apply0 c (.sub x e₂)
  | .k0 v c, x => apply0 c (.sub (.const v) x)

/-- Equation lemma for `apply0` on `Kont0.k2`. -/
@[simp]
theorem apply0_k2 (x : Exp) : apply0 .k2 x = x := by
  simp [apply0]

/-- Equation lemma for `apply0` on `Kont0.k1`. -/
@[simp]
theorem apply0_k1 (e₂ : Exp) (c : Kont0) (x : Exp) :
    apply0 (.k1 e₂ c) x = apply0 c (.sub x e₂) := by
  simp [apply0]

/-- Equation lemma for `apply0` on `Kont0.k0`. -/
@[simp]
theorem apply0_k0 (v : ℤ) (c : Kont0) (x : Exp) :
    apply0 (.k0 v c) x = apply0 c (.sub (.const v) x) := by
  simp [apply0]

/-- Defunctionalized `apply0` coincides identically with evaluation-context plugging `EvalCtx.fill`
under `kont0EquivEvalCtx`. -/
theorem apply0_eq_fill (k : Kont0) (x : Exp) :
    apply0 k x = (kont0EquivEvalCtx k).fill x := by
  induction k generalizing x with
  | k2 =>
    simp [kont0EquivEvalCtx, Kont0.toEvalCtx]
  | k1 e₂ c ih =>
    simpa [kont0EquivEvalCtx, Kont0.toEvalCtx] using ih (.sub x e₂)
  | k0 v c ih =>
    simpa [kont0EquivEvalCtx, Kont0.toEvalCtx] using ih (.sub (.const v) x)

/-- Exact characterization of `post0`: `post0 k arg res ↔ res = apply0 k arg`. -/
theorem post0_iff (k : Kont0) (arg res : Exp) :
    post0 k arg res ↔ res = apply0 k arg := by
  induction k generalizing arg with
  | k2 => simp
  | k1 e₂ c ih => simpa using ih (.sub arg e₂)
  | k0 v c ih => simpa using ih (.sub (.const v) arg)

/-- Why3 verification condition for `apply0`: `ensures { post0 k arg result }`. -/
theorem post0_apply0 (k : Kont0) (arg : Exp) :
    post0 k arg (apply0 k arg) :=
  (post0_iff k arg (apply0 k arg)).mpr rfl

/-! ### Explicit Paper Lemma `post_eval` and Meta-Lemma (`main.tex:505-511, 798-810`) -/

/-- Explicit paper lemma `post_eval` from Section 5.2 (`main.tex:505-509`) and Appendix F
(`main.tex:798-810`): if two expressions evaluate to the same integer and are passed to the same
continuation `k : Kont0`, their outputs evaluate to the same integer. -/
theorem post_eval (k : Kont0) (arg₁ arg₂ r₁ r₂ : Exp)
    (heval : eval arg₁ = eval arg₂)
    (hp₁ : post0 k arg₁ r₁) (hp₂ : post0 k arg₂ r₂) :
    eval r₁ = eval r₂ := by
  induction k generalizing arg₁ arg₂ with
  | k2 =>
    rw [post0_k2] at hp₁ hp₂
    rw [hp₁, hp₂, heval]
  | k1 e c ih =>
    rw [post0_k1] at hp₁ hp₂
    exact ih (.sub arg₁ e) (.sub arg₂ e) (by simp [heval]) hp₁ hp₂
  | k0 n c ih =>
    rw [post0_k0] at hp₁ hp₂
    exact ih (.sub (.const n) arg₁) (.sub (.const n) arg₂) (by simp [heval]) hp₁ hp₂

/-- Generalized meta-lemma suggested at `main.tex:511`: for any semantic interpretation
`f : Exp → α` that is a congruence with respect to `Exp.sub`, `post0` preserves `f`-equality. -/
theorem post_meta_congr {α : Type*} (f : Exp → α)
    (hsub : ∀ a₁ a₂ b₁ b₂, f a₁ = f a₂ → f b₁ = f b₂ → f (.sub a₁ b₁) = f (.sub a₂ b₂))
    (k : Kont0) (arg₁ arg₂ r₁ r₂ : Exp)
    (hf : f arg₁ = f arg₂) (hp₁ : post0 k arg₁ r₁) (hp₂ : post0 k arg₂ r₂) :
    f r₁ = f r₂ := by
  induction k generalizing arg₁ arg₂ with
  | k2 =>
    rw [post0_k2] at hp₁ hp₂
    rw [hp₁, hp₂, hf]
  | k1 e c ih =>
    rw [post0_k1] at hp₁ hp₂
    exact ih (.sub arg₁ e) (.sub arg₂ e) (hsub _ _ _ _ hf rfl) hp₁ hp₂
  | k0 n c ih =>
    rw [post0_k0] at hp₁ hp₂
    exact ih (.sub (.const n) arg₁) (.sub (.const n) arg₂) (hsub _ _ _ _ rfl hf) hp₁ hp₂

/-- Evaluation equivalence on `Exp`: `e₁` and `e₂` evaluate to the same integer. -/
@[expose]
def evalEquiv (e₁ e₂ : Exp) : Prop :=
  eval e₁ = eval e₂

/-- `Cslib.Congruence` registration for `evalEquiv`. -/
instance instCongruenceEvalEquiv : Cslib.Congruence evalEquiv := ⟨⟩

/-- `Cslib.LawfulCongruence` instance certifying that `evalEquiv` is an equivalence relation
preserved by all evaluation contexts `EvalCtx`. -/
instance instLawfulCongruenceEvalEquiv : Cslib.LawfulCongruence evalEquiv where
  refl _ := rfl
  symm _ _ h := h.symm
  trans _ _ _ h₁ h₂ := h₁.trans h₂
  elim c _ _ h := EvalCtx.eval_fill_congr c h

/-! ### Defunctionalized `decomposeTerm`, `decompose`, and `red` (`main.tex:455-500`) -/

/-- Defunctionalized `decompose_term` (`main.tex:455-473`): peels the leftmost-innermost redex
out of a non-value expression `e`, accumulating the surrounding evaluation context in `c`. -/
def decomposeTerm : (e : Exp) → Kont0 → ¬ isValue e → Kont0 × Exp
  | .const _, _, hne => False.elim (hne (by simp))
  | .sub (.const v₁) (.const v₂), c, _ => (c, .sub (.const v₁) (.const v₂))
  | .sub (.const v) (.sub a b), c, _ =>
      decomposeTerm (.sub a b) (.k0 v c) (by simp)
  | .sub (.sub a b) e₂, c, _ =>
      decomposeTerm (.sub a b) (.k1 e₂ c) (by simp)

/-- Defunctionalized `decompose` (`main.tex:480-487`). -/
def decompose (e : Exp) (hne : ¬ isValue e) : Kont0 × Exp :=
  decomposeTerm e .k2 hne

/-- Why3 verification condition for `decompose_term` (`main.tex:469-472`):
`ensures { is_redex e_res && forall res. post c e res -> post c_res e_res res }`. -/
theorem decomposeTerm_spec (e : Exp) (c : Kont0) (hne : ¬ isValue e) :
    let res := decomposeTerm e c hne
    isRedex res.2 ∧ ∀ out, post0 c e out → post0 res.1 res.2 out := by
  induction e generalizing c with
  | const v =>
    exact False.elim (hne (by simp))
  | sub e₁ e₂ ih₁ ih₂ =>
    cases e₁ with
    | const v₁ =>
      cases e₂ with
      | const v₂ =>
        refine ⟨?_, ?_⟩
        · simp [decomposeTerm]
        · intro out hout
          simpa [decomposeTerm] using hout
      | sub a b =>
        have h := ih₂ (.k0 v₁ c) (by simp)
        refine ⟨?_, ?_⟩
        · simpa [decomposeTerm] using h.1
        · intro out hout
          simpa [decomposeTerm] using h.2 out (by simpa [post0_k0] using hout)
    | sub a b =>
      have h := ih₁ (.k1 e₂ c) (by simp)
      refine ⟨?_, ?_⟩
      · simpa [decomposeTerm] using h.1
      · intro out hout
        simpa [decomposeTerm] using h.2 out (by simpa [post0_k1] using hout)

/-- Why3 verification condition for `decompose` (`main.tex:484-486`):
`ensures { is_redex e_res && post c_res e_res e }`. -/
theorem decompose_spec (e : Exp) (hne : ¬ isValue e) :
    let res := decompose e hne
    isRedex res.2 ∧ post0 res.1 res.2 e := by
  have h := decomposeTerm_spec e .k2 hne
  exact ⟨h.1, h.2 e (by simp)⟩

/-- Re-plugging the head-reduced redex returned by `decompose` performs one valid small step
`Step e (apply0 c (headReduction r))`. -/
theorem decompose_step (e : Exp) (hne : ¬ isValue e) :
    let res := decompose e hne
    Step e (apply0 res.1 (headReduction res.2)) := by
  intro res
  have hspec := decompose_spec e hne
  rcases (isRedex_iff res.2).mp hspec.1 with ⟨v₁, v₂, hr⟩
  have hpost : e = apply0 res.1 res.2 := (post0_iff res.1 res.2 e).mp hspec.2
  rw [step_iff_exists_ctx]
  refine ⟨kont0EquivEvalCtx res.1, v₁, v₂, ?_, ?_⟩
  · rw [hpost, hr, apply0_eq_fill]
  · rw [hr, headReduction_redex, apply0_eq_fill]

/-- Normal forms of `Step` are precisely values (`Exp.const _`). -/
theorem step_normal_iff_isValue (e : Exp) : Relation.Normal Step e ↔ isValue e := by
  constructor
  · intro hnorm
    by_cases hv : isValue e
    · exact hv
    · exact False.elim (hnorm ⟨_, decompose_step e hv⟩)
  · intro hv hred
    rcases hred with ⟨e', hstep⟩
    rcases (step_iff_exists_ctx e e').mp hstep with ⟨c, v₁, v₂, rfl, _⟩
    exact c.not_isValue_fill (by simp) hv

/-- Termination measure for `red`: one decomposition-plus-head-reduction step strictly decreases
`Exp.numSubs`. -/
theorem decompose_step_numSubs (e : Exp) (hne : ¬ isValue e) :
    (apply0 (decompose e hne).1 (headReduction (decompose e hne).2)).numSubs < e.numSubs := by
  have h := step_numSubs (decompose_step e hne)
  omega

/-- Defunctionalized small-step interpreter `red` (`main.tex:492-500`), proved totally terminating
via `Exp.numSubs`. -/
def red : Exp → ℤ
  | .const v => v
  | .sub e₁ e₂ =>
      let res := decompose (.sub e₁ e₂) (by simp)
      red (apply0 res.1 (headReduction res.2))
termination_by e => e.numSubs
decreasing_by
  exact decompose_step_numSubs (.sub e₁ e₂) (by simp)

/-- Equation lemma for `red` on `Exp.const`. -/
@[simp]
theorem red_const (v : ℤ) : red (.const v) = v := by
  rw [red]

/-- Equation lemma for `red` on `Exp.sub`. -/
theorem red_sub (e₁ e₂ : Exp) :
    red (.sub e₁ e₂) =
      let res := decompose (.sub e₁ e₂) (by simp)
      red (apply0 res.1 (headReduction res.2)) := by
  rw [red]

/-- Main correctness theorem for the small-step interpreter (`main.tex:499`): `red e = eval e`.
Follows the paper's deductive verification proof using `decompose_spec`, `headReduction_eval`,
`post0_apply0`, and `post_eval`. -/
theorem red_eq_eval (e : Exp) : red e = eval e := by
  have aux : ∀ n : ℕ, ∀ e : Exp, e.numSubs ≤ n → red e = eval e := by
    intro n
    induction n with
    | zero =>
      intro e hle
      cases e with
      | const v => simp
      | sub a b => simp at hle
    | succ n ih =>
      intro e hle
      cases e with
      | const v => simp
      | sub e₁ e₂ =>
        rw [red_sub]
        dsimp only
        set res := decompose (.sub e₁ e₂) (by simp)
        have hspec : isRedex res.2 ∧ post0 res.1 res.2 (.sub e₁ e₂) :=
          decompose_spec (.sub e₁ e₂) (by simp)
        have hlt : (apply0 res.1 (headReduction res.2)).numSubs ≤ n := by
          have h := decompose_step_numSubs (.sub e₁ e₂) (by simp)
          change (apply0 res.1 (headReduction res.2)).numSubs < (Exp.sub e₁ e₂).numSubs at h
          omega
        rw [ih _ hlt]
        exact post_eval res.1 (headReduction res.2) res.2
          (apply0 res.1 (headReduction res.2)) (.sub e₁ e₂)
          (headReduction_eval res.2) (post0_apply0 res.1 (headReduction res.2)) hspec.2
  exact aux e.numSubs e (Nat.le_refl _)

/-- Every expression reduces in exactly `e.numSubs` small steps to `Exp.const (eval e)`,
formalized using `Cslib.Foundations.Relation.RelatesInSteps`. -/
theorem relatesInSteps_const_eval (e : Exp) :
    Relation.RelatesInSteps Step e (.const (eval e)) e.numSubs := by
  have aux : ∀ n : ℕ, ∀ e : Exp, e.numSubs = n →
      Relation.RelatesInSteps Step e (.const (eval e)) n := by
    intro n
    induction n with
    | zero =>
      intro e hn
      cases e with
      | const v =>
        exact Relation.RelatesInSteps.refl (r := Step) (.const v)
      | sub a b =>
        simp at hn
    | succ n ih =>
      intro e hn
      have hne : ¬ isValue e := by
        cases e with
        | const v => simp at hn
        | sub a b => simp
      have hstep := decompose_step e hne
      set e' := apply0 (decompose e hne).1 (headReduction (decompose e hne).2)
      have hn' : e'.numSubs = n := by
        have h := step_numSubs hstep
        change e'.numSubs + 1 = e.numSubs at h
        omega
      have heval : eval e' = eval e := step_eval_eq hstep
      have hrec := ih e' hn'
      rw [heval] at hrec
      exact Relation.RelatesInSteps.head e e' (.const (eval e)) n hstep hrec
  exact aux e.numSubs e rfl

/-! ### Higher-Order CPS Interpreter and Equivalence (`main.tex:455-500`) -/

/-- Higher-order `decompose_term` (`main.tex:455-466`). -/
def decomposeTermCps : (e : Exp) → (Exp → Exp) → ¬ isValue e → (Exp → Exp) × Exp
  | .const _, _, hne => False.elim (hne (by simp))
  | .sub (.const v₁) (.const v₂), c, _ => (c, .sub (.const v₁) (.const v₂))
  | .sub (.const v) (.sub a b), c, _ =>
      decomposeTermCps (.sub a b) (fun x ↦ c (.sub (.const v) x)) (by simp)
  | .sub (.sub a b) e₂, c, _ =>
      decomposeTermCps (.sub a b) (fun x ↦ c (.sub x e₂)) (by simp)

/-- Higher-order `decompose` (`main.tex:480-482`). -/
def decomposeCps (e : Exp) (hne : ¬ isValue e) : (Exp → Exp) × Exp :=
  decomposeTermCps e (fun x ↦ x) hne

/-- Exact simulation between defunctionalized `decomposeTerm` and higher-order
`decomposeTermCps`. -/
theorem decomposeTerm_eq_cps (e : Exp) (c : Kont0) (hne : ¬ isValue e) :
    (apply0 (decomposeTerm e c hne).1, (decomposeTerm e c hne).2) =
      decomposeTermCps e (apply0 c) hne := by
  induction e generalizing c with
  | const v => exact False.elim (hne (by simp))
  | sub e₁ e₂ ih₁ ih₂ =>
    cases e₁ with
    | const v₁ =>
      cases e₂ with
      | const v₂ => rfl
      | sub a b =>
        simpa [decomposeTerm, decomposeTermCps, apply0] using ih₂ (.k0 v₁ c) (by simp)
    | sub a b =>
      simpa [decomposeTerm, decomposeTermCps, apply0] using ih₁ (.k1 e₂ c) (by simp)

/-- Exact simulation between defunctionalized `decompose` and higher-order `decomposeCps`. -/
theorem decompose_eq_cps (e : Exp) (hne : ¬ isValue e) :
    (apply0 (decompose e hne).1, (decompose e hne).2) = decomposeCps e hne := by
  simpa [decompose, decomposeCps, apply0] using decomposeTerm_eq_cps e .k2 hne

/-- Higher-order `red` (`main.tex:492-500`). -/
def redCps : Exp → ℤ
  | .const v => v
  | .sub e₁ e₂ =>
      let res := decomposeCps (.sub e₁ e₂) (by simp)
      redCps (res.1 (headReduction res.2))
termination_by e => e.numSubs
decreasing_by
  have hsim := decompose_eq_cps (.sub e₁ e₂) (by simp)
  have h1 : (decomposeCps (.sub e₁ e₂) (by simp)).1 =
      apply0 (decompose (.sub e₁ e₂) (by simp)).1 :=
    (congrArg Prod.fst hsim).symm
  have h2 : (decomposeCps (.sub e₁ e₂) (by simp)).2 =
      (decompose (.sub e₁ e₂) (by simp)).2 :=
    (congrArg Prod.snd hsim).symm
  rw [h1, h2]
  exact decompose_step_numSubs (.sub e₁ e₂) (by simp)

/-- Equivalence between defunctionalized `red` and higher-order `redCps`. -/
theorem red_eq_redCps (e : Exp) : red e = redCps e := by
  have aux : ∀ n : ℕ, ∀ e : Exp, e.numSubs ≤ n → red e = redCps e := by
    intro n
    induction n with
    | zero =>
      intro e hle
      cases e with
      | const v => rw [red_const, redCps]
      | sub a b => simp at hle
    | succ n ih =>
      intro e hle
      cases e with
      | const v => rw [red_const, redCps]
      | sub e₁ e₂ =>
        rw [red_sub, redCps]
        dsimp only
        have hsim := decompose_eq_cps (.sub e₁ e₂) (by simp)
        have h1 : (decomposeCps (.sub e₁ e₂) (by simp)).1 =
            apply0 (decompose (.sub e₁ e₂) (by simp)).1 :=
          (congrArg Prod.fst hsim).symm
        have h2 : (decomposeCps (.sub e₁ e₂) (by simp)).2 =
            (decompose (.sub e₁ e₂) (by simp)).2 :=
          (congrArg Prod.snd hsim).symm
        rw [h1, h2]
        have hlt : (apply0 (decompose (.sub e₁ e₂) (by simp)).1
            (headReduction (decompose (.sub e₁ e₂) (by simp)).2)).numSubs ≤ n := by
          have h := decompose_step_numSubs (.sub e₁ e₂) (by simp)
          omega
        exact ih _ hlt
  exact aux e.numSubs e (Nat.le_refl _)

/-! ### Section 5.2 / Appendix F Limitation: Non-Context `exp → exp` Continuations -/

/-- Extended `exp → exp` continuation type modeling the limitation remarked at `main.tex:513`
and Appendix F (`main.tex:809`): adds a non-context function `kOther` that inspects syntax
(`Const _` → `Const 0`, `Sub _ _` → `Const 1`). -/
inductive ExtendedKont0 : Type where
  /-- Identity context `K2`. -/
  | k2 : ExtendedKont0
  /-- Left-context continuation `K1`. -/
  | k1 (e : Exp) (c : ExtendedKont0) : ExtendedKont0
  /-- Right-context continuation `K0`. -/
  | k0 (n : ℤ) (c : ExtendedKont0) : ExtendedKont0
  /-- Unrelated `exp → exp` continuation inspecting syntactic form rather than `eval`. -/
  | kOther : ExtendedKont0
  deriving DecidableEq, Repr

/-- Postcondition predicate for `ExtendedKont0`. -/
@[expose]
def extendedPost0 : ExtendedKont0 → Exp → Exp → Prop
  | .k2, x, res => res = x
  | .k1 e₂ c, x, res => extendedPost0 c (.sub x e₂) res
  | .k0 v c, x, res => extendedPost0 c (.sub (.const v) x) res
  | .kOther, .const _, res => res = .const 0
  | .kOther, .sub _ _, res => res = .const 1

/-- Predicate identifying the evaluation-context constructors inside `ExtendedKont0`
(`main.tex:513, 804-808`). -/
@[expose]
def ExtendedKont0.IsContext : ExtendedKont0 → Prop
  | .k2 => True
  | .k1 _ c => c.IsContext
  | .k0 _ c => c.IsContext
  | .kOther => False

/-- Formalization of the Section 5.2 limitation (`main.tex:513`): once `Kont0` contains an
unrelated `exp → exp` function (`ExtendedKont0.kOther`), universal `post_eval` no longer holds. -/
theorem not_extended_post_eval :
    ¬ (∀ (k : ExtendedKont0) (arg₁ arg₂ r₁ r₂ : Exp),
        eval arg₁ = eval arg₂ →
        extendedPost0 k arg₁ r₁ →
        extendedPost0 k arg₂ r₂ →
        eval r₁ = eval r₂) := by
  intro hall
  have h := hall .kOther (.const 0) (.sub (.const 1) (.const 1)) (.const 0) (.const 1)
    (by simp) (by simp [extendedPost0]) (by simp [extendedPost0])
  simp at h

/-- Restricting `ExtendedKont0` to evaluation-context continuations restores `post_eval`
(`main.tex:513, 798-808`). -/
theorem extended_post_eval_of_isContext (k : ExtendedKont0) (hk : k.IsContext)
    (arg₁ arg₂ r₁ r₂ : Exp)
    (heval : eval arg₁ = eval arg₂)
    (hp₁ : extendedPost0 k arg₁ r₁) (hp₂ : extendedPost0 k arg₂ r₂) :
    eval r₁ = eval r₂ := by
  induction k generalizing arg₁ arg₂ with
  | k2 =>
    simp only [extendedPost0] at hp₁ hp₂
    rw [hp₁, hp₂, heval]
  | k1 e c ih =>
    exact ih hk (.sub arg₁ e) (.sub arg₂ e) (by simp [heval]) hp₁ hp₂
  | k0 n c ih =>
    exact ih hk (.sub (.const n) arg₁) (.sub (.const n) arg₂) (by simp [heval]) hp₁ hp₂
  | kOther =>
    exact False.elim hk

/-- Non-degenerate ground witness on `(10 - 3) - (5 - 2) = 4`. -/
theorem smallStep_nonvacuity :
    let e : Exp := .sub (.sub (.const 10) (.const 3)) (.sub (.const 5) (.const 2))
    red e = 4 ∧
    redCps e = 4 ∧
    eval e = 4 ∧
    Relation.RelatesInSteps Step e (.const 4) 3 := by
  intro e
  have hev : eval e = 4 := by simp [e]
  have hsteps : e.numSubs = 3 := by simp [e]
  refine ⟨?_, ?_, hev, ?_⟩
  · rw [red_eq_eval, hev]
  · rw [← red_eq_redCps, red_eq_eval, hev]
  · simpa [hev, hsteps] using relatesInSteps_const_eval e

end Papers.arxiv_2011_14044
