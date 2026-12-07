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

public import Mathlib.Data.Int.Notation

/-!
# Curried Defunctionalization Example and GOSPEL `post` Meta-Predicate Translation

Formalizes the concrete curried-lambda defunctionalization example from Section 4.1
(`main.tex:278-341`) and the multi-argument GOSPEL `post` meta-predicate translation from
Section 4.2 (`main.tex:345-374`) of `arXiv:2011.14044`:

1. Two-stage defunctionalization of `fun (x : int) (z : int) : int -> x + y` into separate
   type-indexed continuation types `Kont1` (`int → int`) and `Kont2` (`int → (int → int)`),
   with `post1`, `apply1`, `post2`, `apply2`, verification conditions, and application
   `(k 3) 4 ↦ apply1 (apply2 k 3) 4`.
2. Two-argument and arbitrary-arity curried GOSPEL `post` meta-predicate translation
   (`∀ var0, postOuter g x var0 → postInner var0 y r`, `main.tex:370`), proving caller-side
   elimination soundness, provider-side introduction soundness for functional outer specs (such
   as those emitted by `buildApply`), and exact equivalence with existential composition and
   nested `apply`.

## Main definitions

* `Papers.arxiv_2011_14044.Kont1`, `Kont2`, `post1`, `apply1`, `post2`, `apply2`: Section 4.1
  curried lambda defunctionalization.
* `Papers.arxiv_2011_14044.curriedPost2`: Two-argument GOSPEL `post` translation
  (`main.tex:370`).
* `Papers.arxiv_2011_14044.CurriedSpec` and `CurriedSpec.multiPost`: Arbitrary-arity curried
  GOSPEL `post` chain.

## Main results

* `Papers.arxiv_2011_14044.post1_apply1`, `post2_apply2`, `apply1_apply2_eq`: Verification
  conditions and evaluation of `(k 3) 4` from Section 4.1.
* `Papers.arxiv_2011_14044.curriedPost2_elim`, `curriedPost2_intro_of_functional`,
  `curriedPost2_iff_of_functional`: Soundness and characterization of two-argument `post`.
* `Papers.arxiv_2011_14044.CurriedSpec.multiPost_elim` and
  `CurriedSpec.multiPost_applyChain`: Arbitrary-arity generalization.
-/

public section

namespace Papers.arxiv_2011_14044

universe u v w

/-! ### Section 4.1: Curried Lambda Defunctionalization (`main.tex:278-341`) -/

/-- Defunctionalized continuation type `kont1` for the inner lambda `fun (z : int) : int -> x + y`
capturing free variables `(y, x)` (`main.tex:297`). -/
inductive Kont1 : Type where
  /-- Closure `K1 y x` representing `fun (z : int) ↦ x + y`. -/
  | k1 (y x : ℤ) : Kont1
  deriving DecidableEq, Repr

instance instInhabitedKont1 : Inhabited Kont1 := ⟨.k1 0 0⟩

/-- Default postcondition `post1` for the unannotated inner lambda (`main.tex:299-300`). -/
@[expose]
def post1 : Kont1 → ℤ → ℤ → Prop
  | .k1 _ _, _, _ => True

/-- Defunctionalized application `apply1` for `Kont1` (`main.tex:302-305`). -/
def apply1 : Kont1 → ℤ → ℤ
  | .k1 y x, _ => y + x

/-- Equation lemma for `apply1` on `Kont1.k1`. -/
@[simp]
theorem apply1_k1 (y x arg : ℤ) : apply1 (.k1 y x) arg = y + x := by
  simp [apply1]

/-- Why3 verification condition for `apply1` (`main.tex:303`): `ensures { post1 k arg result }`. -/
theorem post1_apply1 (k : Kont1) (arg : ℤ) : post1 k arg (apply1 k arg) := by
  cases k
  simp [post1]

/-- Defunctionalized continuation type `kont2` for the outer lambda
`fun (x : int) -> (fun (z : int) -> x + y)` capturing free variable `y` (`main.tex:313`). -/
inductive Kont2 : Type where
  /-- Closure `K2 y` representing `fun (x : int) ↦ K1 y x`. -/
  | k2 (y : ℤ) : Kont2
  deriving DecidableEq, Repr

instance instInhabitedKont2 : Inhabited Kont2 := ⟨.k2 0⟩

/-- Exact postcondition `post2` generated for the outer lambda (`main.tex:315-316`):
`match k with K2 y -> let x = arg in result = K1 y x`. -/
def post2 : Kont2 → ℤ → Kont1 → Prop
  | .k2 y, arg, res => res = .k1 y arg

/-- Equation lemma for `post2` on `Kont2.k2`. -/
@[simp]
theorem post2_k2 (y arg : ℤ) (res : Kont1) :
    post2 (.k2 y) arg res ↔ res = .k1 y arg := by
  simp [post2]

/-- Defunctionalized application `apply2` for `Kont2` (`main.tex:319`). -/
def apply2 : Kont2 → ℤ → Kont1
  | .k2 y, arg => .k1 y arg

/-- Equation lemma for `apply2` on `Kont2.k2`. -/
@[simp]
theorem apply2_k2 (y arg : ℤ) : apply2 (.k2 y) arg = .k1 y arg := by
  simp [apply2]

/-- Why3 verification condition for `apply2`: `ensures { post2 k arg result }`. -/
theorem post2_apply2 (k : Kont2) (arg : ℤ) : post2 k arg (apply2 k arg) := by
  cases k
  simp

/-- `post2` is functional: it uniquely determines the returned `Kont1` continuation. -/
theorem post2_functional (k : Kont2) (arg : ℤ) {r₁ r₂ : Kont1}
    (h₁ : post2 k arg r₁) (h₂ : post2 k arg r₂) : r₁ = r₂ := by
  cases k
  simp only [post2_k2] at h₁ h₂
  rw [h₁, h₂]

/-- Defunctionalized two-argument application `apply1 (apply2 (K2 y) x) z` equals the original
curried lambda `(fun x _ ↦ x + y) x z` (`main.tex:278-341`). -/
theorem apply1_apply2_eq (y x z : ℤ) :
    apply1 (apply2 (.k2 y) x) z = x + y := by
  simp [Int.add_comm]

/-- Concrete application `(k 3) 4` translated to `apply1 (apply2 k 3) 4` (`main.tex:325-341`). -/
theorem section4_app_example (y : ℤ) :
    apply1 (apply2 (.k2 y) 3) 4 = 3 + y :=
  apply1_apply2_eq y 3 4

/-! ### Section 4.2: Extending GOSPEL with the `post` Meta-Predicate (`main.tex:345-374`) -/

/-- Two-argument GOSPEL `post` meta-predicate translation (`main.tex:370`):
`post g x y r` translates to `∀ var0, postOuter g x var0 → postInner var0 y r`. -/
@[expose]
def curriedPost2 {K₁ : Type u} {K₂ : Type v} {A B R : Type w}
    (postOuter : K₁ → A → K₂ → Prop) (postInner : K₂ → B → R → Prop)
    (g : K₁) (x : A) (y : B) (r : R) : Prop :=
  ∀ var0 : K₂, postOuter g x var0 → postInner var0 y r

/-- Caller-side soundness (elimination) of two-argument `post` (`main.tex:370-373`): if
`curriedPost2 postOuter postInner g x y r` holds and `applyOuter` satisfies `postOuter`, then
`postInner (applyOuter g x) y r` holds. -/
theorem curriedPost2_elim {K₁ : Type u} {K₂ : Type v} {A B R : Type w}
    {postOuter : K₁ → A → K₂ → Prop} {postInner : K₂ → B → R → Prop}
    {applyOuter : K₁ → A → K₂} {g : K₁} {x : A} {y : B} {r : R}
    (hcur : curriedPost2 postOuter postInner g x y r)
    (houter : postOuter g x (applyOuter g x)) :
    postInner (applyOuter g x) y r :=
  hcur (applyOuter g x) houter

/-- Provider-side soundness (introduction) of two-argument `post`: whenever the outer
specification `postOuter g x` is functional (as generated by `buildApply` in `main.tex:315-316`),
`postOuter g x v₀` and `postInner v₀ y r` establish `curriedPost2 postOuter postInner g x y r`. -/
theorem curriedPost2_intro_of_functional {K₁ : Type u} {K₂ : Type v} {A B R : Type w}
    {postOuter : K₁ → A → K₂ → Prop} {postInner : K₂ → B → R → Prop}
    {g : K₁} {x : A} {y : B} {r : R} {v₀ : K₂}
    (hfunc : ∀ v₁ v₂, postOuter g x v₁ → postOuter g x v₂ → v₁ = v₂)
    (houter : postOuter g x v₀) (hinner : postInner v₀ y r) :
    curriedPost2 postOuter postInner g x y r := by
  intro var0 hvar0
  have heq : var0 = v₀ := hfunc var0 v₀ hvar0 houter
  rwa [heq]

/-- Under a functional outer postcondition satisfied by `applyOuter`, the paper's universal
translation `curriedPost2`, relational existential composition, and direct inner postcondition
on `applyOuter g x` are all equivalent. -/
theorem curriedPost2_iff_of_functional {K₁ : Type u} {K₂ : Type v} {A B R : Type w}
    {postOuter : K₁ → A → K₂ → Prop} {postInner : K₂ → B → R → Prop}
    {applyOuter : K₁ → A → K₂} {g : K₁} {x : A} {y : B} {r : R}
    (hfunc : ∀ v₁ v₂, postOuter g x v₁ → postOuter g x v₂ → v₁ = v₂)
    (houter : postOuter g x (applyOuter g x)) :
    (curriedPost2 postOuter postInner g x y r ↔ postInner (applyOuter g x) y r) ∧
    (curriedPost2 postOuter postInner g x y r ↔ ∃ v₀, postOuter g x v₀ ∧ postInner v₀ y r) := by
  constructor
  · constructor
    · intro hcur
      exact curriedPost2_elim hcur houter
    · intro hinner
      exact curriedPost2_intro_of_functional hfunc houter hinner
  · constructor
    · intro hcur
      exact ⟨applyOuter g x, houter, curriedPost2_elim hcur houter⟩
    · rintro ⟨v₀, hv₀, hinner⟩
      exact curriedPost2_intro_of_functional hfunc hv₀ hinner

/-- Instantiating `curriedPost2` with a refined inner postcondition `result = y + x` on the
Section 4.1 example (`main.tex:315-373`). -/
theorem curriedPost2_section4_example (y x z : ℤ) :
    curriedPost2 post2 (fun k _ r ↦ match k with | .k1 y' x' => r = y' + x')
      (.k2 y) x z (apply1 (apply2 (.k2 y) x) z) :=
  curriedPost2_intro_of_functional (v₀ := apply2 (.k2 y) x)
    (fun _ _ h₁ h₂ ↦ post2_functional (.k2 y) x h₁ h₂)
    (post2_apply2 (.k2 y) x)
    (by simp)

/-! ### Arbitrary-Arity Curried GOSPEL `post` Translation -/

/-- Inductive specification of an `n`-stage curried defunctionalized function taking a list of
argument types `As` from initial continuation type `K` to final result type `R`. -/
inductive CurriedSpec : Type u → List (Type u) → Type u → Type (u + 1) where
  /-- Final single-argument stage `K → A → R`. -/
  | base {K A R : Type u} (applyFn : K → A → R) (postPred : K → A → R → Prop) :
      CurriedSpec K [A] R
  /-- Outer curried stage `K → A → K'` composed with remaining stages `CurriedSpec K' As R`. -/
  | step {K K' A R : Type u} {As : List (Type u)}
      (applyFn : K → A → K') (postPred : K → A → K' → Prop)
      (rest : CurriedSpec K' As R) :
      CurriedSpec K (A :: As) R

/-- Dependent tuple of arguments matching a list of argument types `As`. -/
@[expose]
def ArgTuple : List (Type u) → Type u
  | [] => PUnit
  | A :: As => A × ArgTuple As

namespace CurriedSpec

/-- Chained defunctionalized application across all curried stages. -/
@[expose]
def applyChain : {K R : Type u} → {As : List (Type u)} →
    CurriedSpec K As R → K → ArgTuple As → R
  | _, _, _, .base applyFn _, k, (a, _) => applyFn k a
  | _, _, _, .step applyFn _ rest, k, (a, args) => rest.applyChain (applyFn k a) args

/-- Inductive multi-argument GOSPEL `post` translation generalizing `main.tex:370` to arbitrary
arity `n ≥ 1`. -/
@[expose]
def multiPost : {K R : Type u} → {As : List (Type u)} →
    CurriedSpec K As R → K → ArgTuple As → R → Prop
  | _, _, _, .base _ postPred, k, (a, _), r => postPred k a r
  | _, _, _, .step _ postPred rest, k, (a, args), r =>
      ∀ var0, postPred k a var0 → rest.multiPost var0 args r

/-- Every stage's `applyFn` satisfies its stage-level `postPred`. -/
@[expose]
def AllApplySound : {K R : Type u} → {As : List (Type u)} → CurriedSpec K As R → Prop
  | _, _, _, .base applyFn postPred => ∀ k a, postPred k a (applyFn k a)
  | _, _, _, .step applyFn postPred rest =>
      (∀ k a, postPred k a (applyFn k a)) ∧ rest.AllApplySound

/-- Every intermediate stage's `postPred` uniquely determines its returned continuation. -/
@[expose]
def AllIntermediateFunctional : {K R : Type u} → {As : List (Type u)} → CurriedSpec K As R → Prop
  | _, _, _, .base _ _ => True
  | _, _, _, .step _ postPred rest =>
      (∀ k a v₁ v₂, postPred k a v₁ → postPred k a v₂ → v₁ = v₂) ∧
      rest.AllIntermediateFunctional

/-- Arbitrary-arity caller-side elimination: `multiPost` implies the final stage's postcondition
applied to the chained intermediate continuations. -/
theorem multiPost_elim {K R : Type u} {As : List (Type u)}
    (spec : CurriedSpec K As R) (hsound : spec.AllApplySound)
    (k : K) (args : ArgTuple As) (r : R)
    (hmp : spec.multiPost k args r) :
    match spec, args with
    | .base _ postPred, (a, _) => postPred k a r
    | .step applyFn _ rest, (a, restArgs) => rest.multiPost (applyFn k a) restArgs r := by
  cases spec with
  | base applyFn postPred =>
    rcases args with ⟨a, _⟩
    exact hmp
  | step applyFn postPred rest =>
    rcases args with ⟨a, restArgs⟩
    exact hmp (applyFn k a) (hsound.1 k a)

/-- Arbitrary-arity provider-side soundness: if every stage's `applyFn` satisfies its `postPred`
and every intermediate `postPred` is functional, then `applyChain` satisfies `multiPost`. -/
theorem multiPost_applyChain {K R : Type u} {As : List (Type u)}
    (spec : CurriedSpec K As R)
    (hsound : spec.AllApplySound) (hfunc : spec.AllIntermediateFunctional)
    (k : K) (args : ArgTuple As) :
    spec.multiPost k args (spec.applyChain k args) := by
  induction spec with
  | base applyFn postPred =>
    rcases args with ⟨a, _⟩
    exact hsound k a
  | step applyFn postPred rest ih =>
    rcases args with ⟨a, restArgs⟩
    intro var0 hvar0
    have heq : var0 = applyFn k a := hfunc.1 k a var0 (applyFn k a) hvar0 (hsound.1 k a)
    rw [heq]
    exact ih hsound.2 hfunc.2 (applyFn k a) restArgs

end CurriedSpec

/-- Non-degenerate ground witness exercising Section 4.1's `Kont1`/`Kont2` and Section 4.2's
`CurriedSpec.multiPost` on `(fun x z ↦ x + 10) 3 4 = 13`. -/
theorem gospelPost_nonvacuity :
    let spec : CurriedSpec Kont2 [ℤ, ℤ] ℤ :=
      .step apply2 post2 (.base apply1 (fun k _ r ↦ match k with | .k1 y x => r = y + x))
    spec.applyChain (.k2 10) (3, 4, ⟨⟩) = 13 ∧
    spec.multiPost (.k2 10) (3, 4, ⟨⟩) 13 := by
  intro spec
  have hval : spec.applyChain (.k2 10) (3, 4, ⟨⟩) = 13 := by
    simp [spec, CurriedSpec.applyChain]
  refine ⟨hval, ?_⟩
  rw [← hval]
  apply spec.multiPost_applyChain
  · refine ⟨post2_apply2, ?_⟩
    intro k arg
    cases k
    simp
  · refine ⟨fun k a v₁ v₂ h₁ h₂ ↦ post2_functional k a h₁ h₂, trivial⟩

end Papers.arxiv_2011_14044
