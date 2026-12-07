module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Tao, Hongfei Fu, Jiawei Chen,
   Jean-Baptiste Jeannin, "Probabilistic Floating-Point Round-Off Analysis via Concentration
   Inequalities", arXiv:2605.04232 (v1), https://arxiv.org/abs/2605.04232. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04232.ArithExpr
public import Papers.arxiv_2605_04232.DistributionMoments
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ConditionalProbability

/-!
# Positive-Negative Decomposition and Symbolic Polynomial Expectation

This module formalizes the positive-negative (PN) polynomial relaxation algorithm and its
soundness theorem, together with the factor-group simplification and exact symbolic expectation
computation over independent product measures, from Yichen Tao, Hongfei Fu, Jiawei Chen, and
Jean-Baptiste Jeannin, "Probabilistic Floating-Point Round-Off Analysis via Concentration
Inequalities" (`arXiv:2605.04232v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04232.VarSign`, `VarSign.Holds`, `SignValid`, `PNVar`, `pnAssign`,
  and `pnEval`: variable sign regimes (`nonneg`, `nonpos`, `spanning`), positive-negative
  polynomial variables (`orig`, `pos`, `neg`), real evaluation assignment, and polynomial
  evaluation over PN variables.
* `Papers.arxiv_2605_04232.pnFactorPoly`, `pnTransformPoly`, `eval_pnTransformPoly`,
  `IsSignNonnegMonomial`, `monomial_eval_nonneg`, `posTermsPoly`, `negTermsPoly`,
  `posTermsPoly_sub_negTermsPoly`, `posTermsPoly_nonneg`, `negTermsPoly_nonneg`,
  `absBoundPoly`, `pnDecomp`, `pnDecomp_nonneg`, `pnDecomp_correct`,
  `firstOrderTerm_le_pnDecomp_of_isConstDivFree`, and `firstOrderTerm_le_pnDecomp`:
  positive-negative polynomial transformation, coefficient sign splitting, over-approximation,
  and soundness for bounding the first-order rounding-error functional.
* `Papers.arxiv_2605_04232.ReducedFactor`, `reduceVarGroup`, `eval_reduceVarGroup`,
  `ReducedFactor.expect`, `ReducedFactor.expect_eq_integral`, `symbolicExpectTerm`,
  `symbolicExpectPoly`, `HasAllMoments`, `hasAllMoments_uniformMeasure`,
  `hasAllMoments_truncatedNormalMeasure`, `hasAllMoments_truncLaplaceMeasure`,
  `HasAllMoments.cond`, `integrable_pnEval`, `integrable_pnEval_pow`,
  `integrable_abs_pnEval_pow`, and `symbolicExpectPoly_eq_integral`:
  per-variable factor-group reduction, moment integrability preservation, and exactness of
  symbolic polynomial expectation under `Measure.pi D`.

## Source correspondence (`arXiv:2605.04232v1`)

* Section 4.1, Algorithm 1, Theorem 2, and Appendix B:
  `VarSign`, `SignValid`, `PNVar`, `pnFactorPoly`, `pnTransformPoly`, `posTermsPoly`,
  `negTermsPoly`, `absBoundPoly`, `pnDecomp`, `pnDecomp_correct`, and
  `firstOrderTerm_le_pnDecomp`.
* Section 3.1 and Appendix A:
  `ReducedFactor`, `reduceVarGroup`, `eval_reduceVarGroup`, `symbolicExpectTerm`,
  `symbolicExpectPoly`, `HasAllMoments`, and `symbolicExpectPoly_eq_integral`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators

namespace Papers.arxiv_2605_04232

/-! ### 1. Variable Sign Regimes and Positive-Negative Polynomial Variables -/

/-- Sign regime of an input variable's range: non-negative, non-positive, or zero-spanning. -/
inductive VarSign : Type
  | nonneg | nonpos | spanning
  deriving DecidableEq

instance : Inhabited VarSign := ⟨.spanning⟩

namespace VarSign

/-- Predicate expressing that a real value `t` respects the sign regime `s`. -/
def Holds (s : VarSign) (t : ℝ) : Prop :=
  match s with | .nonneg => 0 ≤ t | .nonpos => t ≤ 0 | .spanning => True

theorem Holds_def (s : VarSign) (t : ℝ) :
    s.Holds t ↔ match s with | .nonneg => 0 ≤ t | .nonpos => t ≤ 0 | .spanning => True := by
  cases s <;> rfl

@[simp, grind =] theorem holds_nonneg (t : ℝ) : VarSign.nonneg.Holds t ↔ 0 ≤ t := by rfl
@[simp, grind =] theorem holds_nonpos (t : ℝ) : VarSign.nonpos.Holds t ↔ t ≤ 0 := by rfl
@[simp] theorem holds_spanning (t : ℝ) : VarSign.spanning.Holds t := by trivial

end VarSign

/-- Coordinatewise sign validity of `x : Fin m → ℝ` with respect to `sign : Fin m → VarSign`. -/
def SignValid {m : ℕ} (sign : Fin m → VarSign) (x : Fin m → ℝ) : Prop :=
  ∀ j, (sign j).Holds (x j)

theorem signValid_def {m : ℕ} (sign : Fin m → VarSign) (x : Fin m → ℝ) :
    SignValid sign x = ∀ j, (sign j).Holds (x j) := by rfl

@[simp, grind =] theorem signValid_iff {m : ℕ} (sign : Fin m → VarSign) (x : Fin m → ℝ) :
    SignValid sign x ↔ ∀ j, (sign j).Holds (x j) := by rfl

/-- Every input vector satisfies the unconstrained `VarSign.spanning` sign assignment. -/
theorem signValid_spanning {m : ℕ} (x : Fin m → ℝ) :
    SignValid (fun _ ↦ VarSign.spanning) x := by intro _; simp

/-- Indeterminates of a PN polynomial in `m` variables: `x_j`, `x_j⁺`, and `x_j⁻`. -/
inductive PNVar (m : ℕ) : Type
  | orig (j : Fin m) : PNVar m
  | pos (j : Fin m) : PNVar m
  | neg (j : Fin m) : PNVar m
  deriving DecidableEq

/-- Canonical equivalence `PNVar m ≃ Fin m × Fin 3` grouping each variable's indeterminates. -/
def pnVarEquiv (m : ℕ) : PNVar m ≃ Fin m × Fin 3 where
  toFun | .orig j => (j, 0) | .pos j => (j, 1) | .neg j => (j, 2)
  invFun p := match p.2 with | ⟨0, _⟩ => .orig p.1 | ⟨1, _⟩ => .pos p.1 | ⟨2, _⟩ => .neg p.1
  left_inv v := by cases v <;> rfl
  right_inv := by rintro ⟨j, ⟨c, hc⟩⟩; interval_cases c <;> rfl

instance (m : ℕ) : Fintype (PNVar m) := Fintype.ofEquiv (Fin m × Fin 3) (pnVarEquiv m).symm

/-- Real assignment mapping `orig j` to `x j`, `pos j` to `posPart (x j)`, and `neg j` to
`negPart (x j)`. -/
def pnAssign {m : ℕ} (x : Fin m → ℝ) : PNVar m → ℝ
  | .orig j => x j | .pos j => posPart (x j) | .neg j => negPart (x j)

theorem pnAssign_def {m : ℕ} (x : Fin m → ℝ) (v : PNVar m) :
    pnAssign x v = match v with
      | .orig j => x j | .pos j => posPart (x j) | .neg j => negPart (x j) := by
  cases v <;> rfl

@[simp, grind =] theorem pnAssign_orig {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    pnAssign x (.orig j) = x j := by rfl
@[simp, grind =] theorem pnAssign_pos {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    pnAssign x (.pos j) = posPart (x j) := by rfl
@[simp, grind =] theorem pnAssign_neg {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    pnAssign x (.neg j) = negPart (x j) := by rfl

/-- Coordinatewise continuity of `pnAssign`. -/
@[fun_prop] theorem continuous_pnAssign_apply {m : ℕ} (v : PNVar m) :
    Continuous (fun x : Fin m → ℝ ↦ pnAssign x v) := by
  cases v with
  | orig j => exact continuous_apply j
  | pos j => exact continuous_posPart.comp (continuous_apply j)
  | neg j => exact continuous_negPart.comp (continuous_apply j)

/-- Continuity of the assignment map `pnAssign : (Fin m → ℝ) → (PNVar m → ℝ)`. -/
@[fun_prop] theorem continuous_pnAssign {m : ℕ} : Continuous (pnAssign (m := m)) :=
  continuous_pi continuous_pnAssign_apply

/-- Measurability of the assignment map `pnAssign : (Fin m → ℝ) → (PNVar m → ℝ)`. -/
@[fun_prop] theorem measurable_pnAssign {m : ℕ} : Measurable (pnAssign (m := m)) :=
  continuous_pnAssign.measurable

/-- Evaluation of a polynomial over `PNVar m` at `x : Fin m → ℝ` via `pnAssign x`. -/
def pnEval {m : ℕ} (x : Fin m → ℝ) (p : MvPolynomial (PNVar m) ℝ) : ℝ :=
  MvPolynomial.eval (pnAssign x) p

theorem pnEval_def {m : ℕ} (x : Fin m → ℝ) (p : MvPolynomial (PNVar m) ℝ) :
    pnEval x p = MvPolynomial.eval (pnAssign x) p := by rfl

@[simp, grind =] theorem pnEval_zero {m : ℕ} (x : Fin m → ℝ) : pnEval x 0 = 0 := by
  simp [pnEval_def]
@[simp, grind =] theorem pnEval_one {m : ℕ} (x : Fin m → ℝ) : pnEval x 1 = 1 := by
  simp [pnEval_def]
@[simp, grind =] theorem pnEval_C {m : ℕ} (x : Fin m → ℝ) (c : ℝ) :
    pnEval x (MvPolynomial.C c) = c := by simp [pnEval_def]
@[simp, grind =] theorem pnEval_add {m : ℕ} (x : Fin m → ℝ) (p q : MvPolynomial (PNVar m) ℝ) :
    pnEval x (p + q) = pnEval x p + pnEval x q := by simp [pnEval_def]
@[simp, grind =] theorem pnEval_sub {m : ℕ} (x : Fin m → ℝ) (p q : MvPolynomial (PNVar m) ℝ) :
    pnEval x (p - q) = pnEval x p - pnEval x q := by simp [pnEval_def]
@[simp, grind =] theorem pnEval_neg {m : ℕ} (x : Fin m → ℝ) (p : MvPolynomial (PNVar m) ℝ) :
    pnEval x (-p) = -pnEval x p := by simp [pnEval_def]
@[simp, grind =] theorem pnEval_mul {m : ℕ} (x : Fin m → ℝ) (p q : MvPolynomial (PNVar m) ℝ) :
    pnEval x (p * q) = pnEval x p * pnEval x q := by simp [pnEval_def]
@[simp, grind =] theorem pnEval_pow {m : ℕ} (x : Fin m → ℝ)
    (p : MvPolynomial (PNVar m) ℝ) (n : ℕ) :
    pnEval x (p ^ n) = pnEval x p ^ n := by simp [pnEval_def]
@[simp] theorem pnEval_sum {m : ℕ} {ι : Type*} (x : Fin m → ℝ) (s : Finset ι)
    (f : ι → MvPolynomial (PNVar m) ℝ) :
    pnEval x (∑ i ∈ s, f i) = ∑ i ∈ s, pnEval x (f i) := by simp [pnEval_def, map_sum]
@[simp] theorem pnEval_prod {m : ℕ} {ι : Type*} (x : Fin m → ℝ) (s : Finset ι)
    (f : ι → MvPolynomial (PNVar m) ℝ) :
    pnEval x (∏ i ∈ s, f i) = ∏ i ∈ s, pnEval x (f i) := by simp [pnEval_def, map_prod]
@[simp] theorem pnEval_monomial {m : ℕ} (x : Fin m → ℝ) (s : PNVar m →₀ ℕ) (c : ℝ) :
    pnEval x (MvPolynomial.monomial s c) = c * ∏ v ∈ s.support, pnAssign x v ^ s v := by
  rw [pnEval_def, MvPolynomial.eval_monomial]; rfl
@[simp, grind =] theorem pnEval_X_orig {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    pnEval x (MvPolynomial.X (.orig j)) = x j := by simp [pnEval_def]
@[simp, grind =] theorem pnEval_X_pos {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    pnEval x (MvPolynomial.X (.pos j)) = posPart (x j) := by simp [pnEval_def]
@[simp, grind =] theorem pnEval_X_neg {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    pnEval x (MvPolynomial.X (.neg j)) = negPart (x j) := by simp [pnEval_def]

/-- Continuity of `x ↦ pnEval x p` for any polynomial `p : MvPolynomial (PNVar m) ℝ`. -/
@[fun_prop] theorem continuous_pnEval {m : ℕ} (p : MvPolynomial (PNVar m) ℝ) :
    Continuous (fun x : Fin m → ℝ ↦ pnEval x p) := by
  have heq : (fun x : Fin m → ℝ ↦ pnEval x p) =
      fun x ↦ ∑ s ∈ p.support, p.coeff s * ∏ v ∈ s.support, pnAssign x v ^ s v := by
    ext x; rw [pnEval_def, MvPolynomial.eval_eq]
  rw [heq]
  fun_prop

/-- Measurability of `x ↦ pnEval x p` for any polynomial `p : MvPolynomial (PNVar m) ℝ`. -/
@[fun_prop] theorem measurable_pnEval {m : ℕ} (p : MvPolynomial (PNVar m) ℝ) :
    Measurable (fun x : Fin m → ℝ ↦ pnEval x p) :=
  (continuous_pnEval p).measurable

/-! ### 2. Positive-Negative Decomposition Algorithm and Soundness -/

/-- Factor-level PN replacement of `x_j ^ a`: odd powers of spanning variables become
`(x_j⁺) ^ a - (x_j⁻) ^ a`, odd powers of non-positive variables become `-(x_j⁻) ^ a`, and even
powers or non-negative variables remain `x_j ^ a`. -/
def pnFactorPoly {m : ℕ} (sign : Fin m → VarSign) (j : Fin m) (a : ℕ) :
    MvPolynomial (PNVar m) ℝ :=
  if a % 2 == 1 then
    match sign j with
    | .spanning => MvPolynomial.X (.pos j) ^ a - MvPolynomial.X (.neg j) ^ a
    | .nonpos => -(MvPolynomial.X (.neg j) ^ a)
    | .nonneg => MvPolynomial.X (.orig j) ^ a
  else
    MvPolynomial.X (.orig j) ^ a

theorem pnFactorPoly_def {m : ℕ} (sign : Fin m → VarSign) (j : Fin m) (a : ℕ) :
    pnFactorPoly sign j a =
      if a % 2 == 1 then
        match sign j with
        | .spanning => MvPolynomial.X (.pos j) ^ a - MvPolynomial.X (.neg j) ^ a
        | .nonpos => -(MvPolynomial.X (.neg j) ^ a)
        | .nonneg => MvPolynomial.X (.orig j) ^ a
      else
        MvPolynomial.X (.orig j) ^ a := by rfl

@[simp] theorem pnFactorPoly_zero {m : ℕ} (sign : Fin m → VarSign) (j : Fin m) :
    pnFactorPoly sign j 0 = 1 := by simp [pnFactorPoly_def]

/-- Evaluating `pnFactorPoly sign j a` at any sign-valid input `x` recovers `x j ^ a`. -/
theorem pnEval_pnFactorPoly {m : ℕ} {sign : Fin m → VarSign} {x : Fin m → ℝ}
    (hx : SignValid sign x) (j : Fin m) (a : ℕ) :
    pnEval x (pnFactorPoly sign j a) = x j ^ a := by
  rw [pnFactorPoly_def]
  split_ifs with ha
  · have hodd : Odd a := Nat.odd_iff.mpr (beq_iff_eq.mp ha)
    have hxj := hx j
    cases hs : sign j with
    | spanning => simp [(pow_odd_eq_posPart_sub_negPart hodd (x j)).symm]
    | nonpos =>
        rw [hs, VarSign.holds_nonpos] at hxj
        simp [negPart_of_nonpos hxj, hodd.neg_pow]
    | nonneg => simp
  · simp

/-- Term-by-term PN polynomial transformation replacing every factor `x_j ^ a` in `q` by
`pnFactorPoly sign j a` and expanding into polynomial form over `PNVar m`. -/
def pnTransformPoly {m : ℕ} (sign : Fin m → VarSign)
    (q : MvPolynomial (Fin m) ℝ) : MvPolynomial (PNVar m) ℝ :=
  ∑ d ∈ q.support, MvPolynomial.C (q.coeff d) * d.prod fun j a ↦ pnFactorPoly sign j a

theorem pnTransformPoly_def {m : ℕ} (sign : Fin m → VarSign)
    (q : MvPolynomial (Fin m) ℝ) :
    pnTransformPoly sign q =
      ∑ d ∈ q.support, MvPolynomial.C (q.coeff d) *
        d.prod fun j a ↦ pnFactorPoly sign j a := by rfl

/-- Semantics preservation of the PN factor-replacement phase: under `SignValid sign x`,
`pnTransformPoly sign q` evaluates to `MvPolynomial.eval x q`. -/
theorem eval_pnTransformPoly {m : ℕ} {sign : Fin m → VarSign} {x : Fin m → ℝ}
    (hx : SignValid sign x) (q : MvPolynomial (Fin m) ℝ) :
    pnEval x (pnTransformPoly sign q) = MvPolynomial.eval x q := by
  rw [pnTransformPoly_def, pnEval_sum, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [pnEval_mul, pnEval_C, Finsupp.prod, pnEval_prod]
  exact congrArg (q.coeff d * ·) (Finset.prod_congr rfl fun j _ ↦ pnEval_pnFactorPoly hx j (d j))

/-- Monomial sign-nonnegativity invariant: every original-variable exponent `s (.orig j)` is
either even or belongs to a variable constrained to be non-negative. -/
def IsSignNonnegMonomial {m : ℕ} (sign : Fin m → VarSign) (s : PNVar m →₀ ℕ) : Prop :=
  ∀ j : Fin m, s (.orig j) % 2 = 0 ∨ sign j = .nonneg

theorem isSignNonnegMonomial_def {m : ℕ} (sign : Fin m → VarSign) (s : PNVar m →₀ ℕ) :
    IsSignNonnegMonomial sign s ↔ ∀ j : Fin m, s (.orig j) % 2 = 0 ∨ sign j = .nonneg := by rfl

@[simp] theorem isSignNonnegMonomial_zero {m : ℕ} (sign : Fin m → VarSign) :
    IsSignNonnegMonomial sign 0 := fun _ ↦ Or.inl rfl

theorem IsSignNonnegMonomial.add {m : ℕ} {sign : Fin m → VarSign}
    {s₁ s₂ : PNVar m →₀ ℕ} (h₁ : IsSignNonnegMonomial sign s₁)
    (h₂ : IsSignNonnegMonomial sign s₂) :
    IsSignNonnegMonomial sign (s₁ + s₂) := fun j ↦
  (h₁ j).elim (fun he₁ ↦ (h₂ j).elim (fun he₂ ↦ Or.inl (by
    simp only [Finsupp.coe_add, Pi.add_apply]; omega)) Or.inr) Or.inr

/-- Every monomial satisfying `IsSignNonnegMonomial sign s` evaluates to a non-negative real
number at any sign-valid point `x`. -/
theorem monomial_eval_nonneg {m : ℕ} {sign : Fin m → VarSign} {s : PNVar m →₀ ℕ}
    (hs : IsSignNonnegMonomial sign s) {x : Fin m → ℝ} (hx : SignValid sign x) :
    0 ≤ ∏ v ∈ s.support, pnAssign x v ^ s v := by
  refine Finset.prod_nonneg fun v _ ↦ ?_
  cases v with
  | pos j => exact pow_nonneg (posPart_nonneg (x j)) _
  | neg j => exact pow_nonneg (negPart_nonneg (x j)) _
  | orig j =>
      rcases hs j with heven | hnn
      · exact (Nat.even_iff.mpr heven).pow_nonneg (x j)
      · have hxj := hx j
        rw [hnn, VarSign.holds_nonneg] at hxj
        exact pow_nonneg hxj _

private lemma support_add_nonnegMonomial {m : ℕ} {sign : Fin m → VarSign}
    {p q : MvPolynomial (PNVar m) ℝ}
    (hp : ∀ s ∈ p.support, IsSignNonnegMonomial sign s)
    (hq : ∀ s ∈ q.support, IsSignNonnegMonomial sign s) :
    ∀ s ∈ (p + q).support, IsSignNonnegMonomial sign s := fun s hs ↦
  (Finset.mem_union.mp (MvPolynomial.support_add hs)).elim (hp s) (hq s)

private lemma support_neg_nonnegMonomial {m : ℕ} {sign : Fin m → VarSign}
    {p : MvPolynomial (PNVar m) ℝ}
    (hp : ∀ s ∈ p.support, IsSignNonnegMonomial sign s) :
    ∀ s ∈ (-p).support, IsSignNonnegMonomial sign s := fun s hs ↦
  hp s (by rwa [MvPolynomial.support_neg] at hs)

private lemma support_mul_nonnegMonomial {m : ℕ} {sign : Fin m → VarSign}
    {p q : MvPolynomial (PNVar m) ℝ}
    (hp : ∀ s ∈ p.support, IsSignNonnegMonomial sign s)
    (hq : ∀ s ∈ q.support, IsSignNonnegMonomial sign s) :
    ∀ s ∈ (p * q).support, IsSignNonnegMonomial sign s := by
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hs
  obtain ⟨⟨s₁, s₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [← Finset.mem_antidiagonal.mp hmem]
  exact (hp s₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))).add
    (hq s₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)))

private lemma support_C_nonnegMonomial {m : ℕ} (sign : Fin m → VarSign) (c : ℝ) :
    ∀ s ∈ (MvPolynomial.C c : MvPolynomial (PNVar m) ℝ).support,
      IsSignNonnegMonomial sign s := by
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hs
  split_ifs at hs with h0
  · subst h0; exact isSignNonnegMonomial_zero sign
  · exact False.elim (hs rfl)

private lemma eq_single_of_mem_support_X_pow {m : ℕ} {v : PNVar m} {a : ℕ} {s : PNVar m →₀ ℕ}
    (hs : s ∈ ((MvPolynomial.X v : MvPolynomial (PNVar m) ℝ) ^ a).support) :
    s = Finsupp.single v a := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial] at hs
  split_ifs at hs with hseq
  · exact hseq.symm
  · exact False.elim (hs rfl)

private lemma support_pnFactorPoly_nonnegMonomial {m : ℕ} (sign : Fin m → VarSign)
    (j : Fin m) (a : ℕ) :
    ∀ s ∈ (pnFactorPoly sign j a).support, IsSignNonnegMonomial sign s := by
  rw [pnFactorPoly_def]
  split_ifs with ha
  · cases hs : sign j with
    | spanning =>
        rw [sub_eq_add_neg]
        refine support_add_nonnegMonomial (fun s hmem ↦ ?_)
          (support_neg_nonnegMonomial fun s hmem ↦ ?_)
        · rw [eq_single_of_mem_support_X_pow hmem]; intro k; left; simp
        · rw [eq_single_of_mem_support_X_pow hmem]; intro k; left; simp
    | nonpos =>
        refine support_neg_nonnegMonomial fun s hmem ↦ ?_
        rw [eq_single_of_mem_support_X_pow hmem]; intro k; left; simp
    | nonneg =>
        intro s hmem k
        rw [eq_single_of_mem_support_X_pow hmem]
        by_cases hkj : k = j
        · subst hkj; exact Or.inr hs
        · left; rw [Finsupp.single_eq_of_ne (fun h ↦ hkj (PNVar.orig.inj h))]; rfl
  · have heven : a % 2 = 0 := by
      have hne : a % 2 ≠ 1 := fun h ↦ ha (beq_iff_eq.mpr h)
      omega
    intro s hmem k
    rw [eq_single_of_mem_support_X_pow hmem]
    left
    by_cases hkj : k = j
    · subst hkj; simp [heven]
    · rw [Finsupp.single_eq_of_ne (fun h ↦ hkj (PNVar.orig.inj h))]; rfl

/-- Every monomial occurring in `pnTransformPoly sign q` satisfies `IsSignNonnegMonomial`, so
each term in `pnTransformPoly sign q` has the same sign as its coefficient. -/
theorem isSignNonnegMonomial_of_mem_support_pnTransformPoly {m : ℕ}
    (sign : Fin m → VarSign) (q : MvPolynomial (Fin m) ℝ) :
    ∀ s ∈ (pnTransformPoly sign q).support, IsSignNonnegMonomial sign s := by
  rw [pnTransformPoly_def]
  have hsum : ∀ (S : Finset (Fin m →₀ ℕ)),
      ∀ s ∈ (∑ d ∈ S, MvPolynomial.C (q.coeff d) *
        d.prod fun j a ↦ pnFactorPoly sign j a).support, IsSignNonnegMonomial sign s := by
    intro S
    classical
    refine Finset.induction_on S (by simp) fun d S hdS ih ↦ ?_
    rw [Finset.sum_insert hdS]
    refine support_add_nonnegMonomial
      (support_mul_nonnegMonomial (support_C_nonnegMonomial _ _) ?_) ih
    rw [Finsupp.prod]
    have hprod : ∀ (T : Finset (Fin m)),
        ∀ s ∈ (∏ j ∈ T, pnFactorPoly sign j (d j)).support, IsSignNonnegMonomial sign s := by
      intro T
      refine Finset.induction_on T ?_ fun j T hjT ihT ↦ ?_
      · rw [Finset.prod_empty]; exact support_C_nonnegMonomial sign 1
      · rw [Finset.prod_insert hjT]
        exact support_mul_nonnegMonomial (support_pnFactorPoly_nonnegMonomial sign j (d j)) ihT
    exact hprod d.support
  exact hsum q.support

/-- Sum of all positive-coefficient terms of a polynomial `p`. -/
def posTermsPoly {σ : Type*} (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ s ∈ p.support, if 0 < p.coeff s then MvPolynomial.monomial s (p.coeff s) else 0

theorem posTermsPoly_def {σ : Type*} (p : MvPolynomial σ ℝ) :
    posTermsPoly p =
      ∑ s ∈ p.support, if 0 < p.coeff s then MvPolynomial.monomial s (p.coeff s) else 0 := by
  rfl

/-- Negated sum of all non-positive-coefficient terms of a polynomial `p`. -/
def negTermsPoly {σ : Type*} (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ s ∈ p.support, if 0 < p.coeff s then 0 else -MvPolynomial.monomial s (p.coeff s)

theorem negTermsPoly_def {σ : Type*} (p : MvPolynomial σ ℝ) :
    negTermsPoly p =
      ∑ s ∈ p.support, if 0 < p.coeff s then 0 else -MvPolynomial.monomial s (p.coeff s) := by
  rfl

/-- Subtracting `negTermsPoly p` from `posTermsPoly p` reconstructs `p`. -/
theorem posTermsPoly_sub_negTermsPoly {σ : Type*} (p : MvPolynomial σ ℝ) :
    posTermsPoly p - negTermsPoly p = p := by
  rw [posTermsPoly_def, negTermsPoly_def, ← Finset.sum_sub_distrib]
  have hcongr : (∑ s ∈ p.support,
      ((if 0 < p.coeff s then MvPolynomial.monomial s (p.coeff s) else 0) -
        (if 0 < p.coeff s then 0 else -MvPolynomial.monomial s (p.coeff s)))) =
      ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> simp
  rw [hcongr, MvPolynomial.support_sum_monomial_coeff]

/-- Non-negativity of `posTermsPoly p` under `IsSignNonnegMonomial` and `SignValid`. -/
theorem posTermsPoly_nonneg {m : ℕ} {sign : Fin m → VarSign} {p : MvPolynomial (PNVar m) ℝ}
    (hp : ∀ s ∈ p.support, IsSignNonnegMonomial sign s) {x : Fin m → ℝ}
    (hx : SignValid sign x) :
    0 ≤ pnEval x (posTermsPoly p) := by
  rw [posTermsPoly_def, pnEval_sum]
  refine Finset.sum_nonneg fun s hs ↦ ?_
  split_ifs with hc
  · rw [pnEval_monomial]; exact mul_nonneg hc.le (monomial_eval_nonneg (hp s hs) hx)
  · simp

/-- Non-negativity of `negTermsPoly p` under `IsSignNonnegMonomial` and `SignValid`. -/
theorem negTermsPoly_nonneg {m : ℕ} {sign : Fin m → VarSign} {p : MvPolynomial (PNVar m) ℝ}
    (hp : ∀ s ∈ p.support, IsSignNonnegMonomial sign s) {x : Fin m → ℝ}
    (hx : SignValid sign x) :
    0 ≤ pnEval x (negTermsPoly p) := by
  rw [negTermsPoly_def, pnEval_sum]
  refine Finset.sum_nonneg fun s hs ↦ ?_
  split_ifs with hc
  · simp
  · rw [pnEval_neg, pnEval_monomial, ← neg_mul]
    exact mul_nonneg (neg_nonneg.mpr (not_lt.mp hc)) (monomial_eval_nonneg (hp s hs) hx)

/-- Single-polynomial PN magnitude relaxation `h⁺(x) + h⁻(x)` bounding `|q(x)|`. -/
def absBoundPoly {m : ℕ} (sign : Fin m → VarSign)
    (q : MvPolynomial (Fin m) ℝ) : MvPolynomial (PNVar m) ℝ :=
  posTermsPoly (pnTransformPoly sign q) + negTermsPoly (pnTransformPoly sign q)

theorem absBoundPoly_def {m : ℕ} (sign : Fin m → VarSign) (q : MvPolynomial (Fin m) ℝ) :
    absBoundPoly sign q =
      posTermsPoly (pnTransformPoly sign q) + negTermsPoly (pnTransformPoly sign q) := by rfl

/-- Positive-negative decomposition polynomial `p(x) = ∑ i, (h_i⁺(x) + h_i⁻(x))` for a tuple of
`k` input polynomials `h : Fin k → MvPolynomial (Fin m) ℝ`. -/
def pnDecomp {m k : ℕ} (sign : Fin m → VarSign)
    (h : Fin k → MvPolynomial (Fin m) ℝ) : MvPolynomial (PNVar m) ℝ :=
  ∑ i : Fin k, absBoundPoly sign (h i)

theorem pnDecomp_def {m k : ℕ} (sign : Fin m → VarSign)
    (h : Fin k → MvPolynomial (Fin m) ℝ) :
    pnDecomp sign h = ∑ i : Fin k, absBoundPoly sign (h i) := by rfl

/-- Non-negativity of `absBoundPoly sign q` at any sign-valid input `x`. -/
theorem absBoundPoly_nonneg {m : ℕ} {sign : Fin m → VarSign} {x : Fin m → ℝ}
    (hx : SignValid sign x) (q : MvPolynomial (Fin m) ℝ) :
    0 ≤ pnEval x (absBoundPoly sign q) := by
  have hsupp := isSignNonnegMonomial_of_mem_support_pnTransformPoly sign q
  rw [absBoundPoly_def, pnEval_add]
  exact add_nonneg (posTermsPoly_nonneg hsupp hx) (negTermsPoly_nonneg hsupp hx)

/-- Non-negativity of `pnDecomp sign h` at any sign-valid input `x`. -/
theorem pnDecomp_nonneg {m k : ℕ} {sign : Fin m → VarSign} {x : Fin m → ℝ}
    (hx : SignValid sign x) (h : Fin k → MvPolynomial (Fin m) ℝ) :
    0 ≤ pnEval x (pnDecomp sign h) := by
  rw [pnDecomp_def, pnEval_sum]
  exact Finset.sum_nonneg fun i _ ↦ absBoundPoly_nonneg hx (h i)

/-- Pointwise bound `|MvPolynomial.eval x q| ≤ pnEval x (absBoundPoly sign q)` under
`SignValid sign x`. -/
theorem abs_eval_le_absBoundPoly {m : ℕ} {sign : Fin m → VarSign} {x : Fin m → ℝ}
    (hx : SignValid sign x) (q : MvPolynomial (Fin m) ℝ) :
    |MvPolynomial.eval x q| ≤ pnEval x (absBoundPoly sign q) := by
  have hsupp := isSignNonnegMonomial_of_mem_support_pnTransformPoly sign q
  have hpos := posTermsPoly_nonneg hsupp hx
  have hneg := negTermsPoly_nonneg hsupp hx
  rw [← eval_pnTransformPoly hx q, ← posTermsPoly_sub_negTermsPoly (pnTransformPoly sign q),
    pnEval_sub, absBoundPoly_def, pnEval_add]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hpos, abs_of_nonneg hneg])

/-- Single-term relaxation `|h_i(x) * e| ≤ (h_i⁺(x) + h_i⁻(x)) * ε` under `SignValid sign x`
and `|e| ≤ ε`. -/
theorem abs_eval_mul_le_absBoundPoly {m : ℕ} {sign : Fin m → VarSign} {x : Fin m → ℝ}
    (hx : SignValid sign x) (q : MvPolynomial (Fin m) ℝ) {e ε : ℝ} (he : |e| ≤ ε) :
    |MvPolynomial.eval x q * e| ≤ pnEval x (absBoundPoly sign q) * ε := by
  have hsupp := isSignNonnegMonomial_of_mem_support_pnTransformPoly sign q
  have hpos := posTermsPoly_nonneg hsupp hx
  have hneg := negTermsPoly_nonneg hsupp hx
  calc
    |MvPolynomial.eval x q * e|
      = |pnEval x (posTermsPoly (pnTransformPoly sign q)) * e -
          pnEval x (negTermsPoly (pnTransformPoly sign q)) * e| := by
        rw [← sub_mul, ← pnEval_sub, posTermsPoly_sub_negTermsPoly, eval_pnTransformPoly hx]
    _ ≤ |pnEval x (posTermsPoly (pnTransformPoly sign q)) * e| +
          |pnEval x (negTermsPoly (pnTransformPoly sign q)) * e| := abs_sub _ _
    _ = (pnEval x (posTermsPoly (pnTransformPoly sign q)) +
          pnEval x (negTermsPoly (pnTransformPoly sign q))) * |e| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hpos, abs_of_nonneg hneg, add_mul]
    _ ≤ pnEval x (absBoundPoly sign q) * ε := by
        rw [absBoundPoly_def, pnEval_add]
        exact mul_le_mul_of_nonneg_left he (add_nonneg hpos hneg)

/-- Soundness of positive-negative decomposition: for any sign-valid input `x : Fin m → ℝ` and
any error vector `e : Fin k → ℝ` bounded coordinatewise by `|e i| ≤ ε`, the sum
`∑ i, |h_i(x) * e_i|` is bounded above by `pnEval x (pnDecomp sign h) * ε`. -/
theorem pnDecomp_correct {m k : ℕ} (sign : Fin m → VarSign)
    (h : Fin k → MvPolynomial (Fin m) ℝ) {x : Fin m → ℝ} (hx : SignValid sign x)
    {e : Fin k → ℝ} {ε : ℝ} (he : ∀ i, |e i| ≤ ε) :
    ∑ i : Fin k, |MvPolynomial.eval x (h i) * e i| ≤
      pnEval x (pnDecomp sign h) * ε := by
  calc
    ∑ i : Fin k, |MvPolynomial.eval x (h i) * e i|
      ≤ ∑ i : Fin k, pnEval x (absBoundPoly sign (h i)) * ε :=
        Finset.sum_le_sum fun i _ ↦ abs_eval_mul_le_absBoundPoly hx (h i) (he i)
    _ = (∑ i : Fin k, pnEval x (absBoundPoly sign (h i))) * ε := (Finset.sum_mul _ _ _).symm
    _ = pnEval x (pnDecomp sign h) * ε := by rw [pnDecomp_def, pnEval_sum]

/-- Bound on `ArithExpr.firstOrderTerm` via `pnDecomp` for any `IsConstDivFree` expression. -/
theorem firstOrderTerm_le_pnDecomp_of_isConstDivFree {m : ℕ} {f : ArithExpr m}
    (hf : f.IsConstDivFree) (sign : Fin m → VarSign) {x : Fin m → ℝ}
    (hx : SignValid sign x) {relErr : Fin f.opCount → ℝ} {ε : ℝ}
    (hErr : ∀ i, |relErr i| ≤ ε) :
    f.firstOrderTerm x relErr ≤ pnEval x (pnDecomp sign f.partialEPoly) * ε := by
  rw [ArithExpr.firstOrderTerm_def]
  have hcongr : (∑ i : Fin f.opCount, |f.partialE x i * relErr i|) =
      ∑ i : Fin f.opCount, |MvPolynomial.eval x (f.partialEPoly i) * relErr i| :=
    Finset.sum_congr rfl fun i _ ↦ by rw [f.eval_partialEPoly_of_isConstDivFree hf x i]
  rw [hcongr]
  exact pnDecomp_correct sign f.partialEPoly hx hErr

/-- Bound on `ArithExpr.firstOrderTerm` via `pnDecomp` for any division-free expression. -/
theorem firstOrderTerm_le_pnDecomp {m : ℕ} {f : ArithExpr m}
    (hf : f.IsDivFree) (sign : Fin m → VarSign) {x : Fin m → ℝ}
    (hx : SignValid sign x) {relErr : Fin f.opCount → ℝ} {ε : ℝ}
    (hErr : ∀ i, |relErr i| ≤ ε) :
    f.firstOrderTerm x relErr ≤ pnEval x (pnDecomp sign f.partialEPoly) * ε :=
  firstOrderTerm_le_pnDecomp_of_isConstDivFree hf.isConstDivFree sign hx hErr

/-! ### 3. Factor-Group Simplification and Symbolic Expectation over Product Measures -/

/-- Canonical single-variable factor resulting from simplifying a product
`t ^ n * posPart t ^ p * negPart t ^ q`. -/
inductive ReducedFactor : Type
  | zero : ReducedFactor
  | rawPow (k : ℕ) : ReducedFactor
  | posPow (k : ℕ) : ReducedFactor
  | negPow (signFlip : ℕ) (k : ℕ) : ReducedFactor
  deriving DecidableEq

instance : Inhabited ReducedFactor := ⟨.zero⟩

/-- Simplifies the factor group `(t ^ n, (t⁺) ^ p, (t⁻) ^ q)` to a single `ReducedFactor`. -/
def reduceVarGroup (n p q : ℕ) : ReducedFactor :=
  if 1 ≤ p ∧ 1 ≤ q then .zero
  else if 1 ≤ p then .posPow (n + p)
  else if 1 ≤ q then .negPow n (n + q)
  else .rawPow n

theorem reduceVarGroup_def (n p q : ℕ) :
    reduceVarGroup n p q =
      if 1 ≤ p ∧ 1 ≤ q then .zero
      else if 1 ≤ p then .posPow (n + p)
      else if 1 ≤ q then .negPow n (n + q)
      else .rawPow n := by rfl

@[simp] theorem reduceVarGroup_of_pos_neg {n p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    reduceVarGroup n p q = .zero := by simp [reduceVarGroup_def, hp, hq]
@[simp] theorem reduceVarGroup_of_pos_zero {n p : ℕ} (hp : 1 ≤ p) :
    reduceVarGroup n p 0 = .posPow (n + p) := by simp [reduceVarGroup_def, hp]
@[simp] theorem reduceVarGroup_of_zero_neg {n q : ℕ} (hq : 1 ≤ q) :
    reduceVarGroup n 0 q = .negPow n (n + q) := by simp [reduceVarGroup_def, hq]
@[simp] theorem reduceVarGroup_zero_zero (n : ℕ) :
    reduceVarGroup n 0 0 = .rawPow n := by simp [reduceVarGroup_def]

namespace ReducedFactor

/-- Pointwise real evaluation of a `ReducedFactor` at `t : ℝ`. -/
def eval (rf : ReducedFactor) (t : ℝ) : ℝ :=
  match rf with
  | .zero => 0 | .rawPow k => t ^ k | .posPow k => posPart t ^ k
  | .negPow n k => (-1 : ℝ) ^ n * negPart t ^ k

theorem eval_def (rf : ReducedFactor) (t : ℝ) :
    rf.eval t = match rf with
      | .zero => 0 | .rawPow k => t ^ k | .posPow k => posPart t ^ k
      | .negPow n k => (-1 : ℝ) ^ n * negPart t ^ k := by cases rf <;> rfl

@[simp, grind =] theorem eval_zero (t : ℝ) : ReducedFactor.zero.eval t = 0 := by rfl
@[simp, grind =] theorem eval_rawPow (k : ℕ) (t : ℝ) :
    (ReducedFactor.rawPow k).eval t = t ^ k := by rfl
@[simp, grind =] theorem eval_posPow (k : ℕ) (t : ℝ) :
    (ReducedFactor.posPow k).eval t = posPart t ^ k := by rfl
@[simp, grind =] theorem eval_negPow (n k : ℕ) (t : ℝ) :
    (ReducedFactor.negPow n k).eval t = (-1 : ℝ) ^ n * negPart t ^ k := by rfl

/-- Symbolic single-variable moment of a `ReducedFactor` under a measure `μ : Measure ℝ`. -/
def expect (rf : ReducedFactor) (μ : Measure ℝ) : ℝ :=
  match rf with
  | .zero => 0 | .rawPow k => ∫ t, t ^ k ∂μ | .posPow k => ∫ t, posPart t ^ k ∂μ
  | .negPow n k => (-1 : ℝ) ^ n * ∫ t, negPart t ^ k ∂μ

theorem expect_def (rf : ReducedFactor) (μ : Measure ℝ) :
    rf.expect μ = match rf with
      | .zero => 0 | .rawPow k => ∫ t, t ^ k ∂μ | .posPow k => ∫ t, posPart t ^ k ∂μ
      | .negPow n k => (-1 : ℝ) ^ n * ∫ t, negPart t ^ k ∂μ := by cases rf <;> rfl

@[simp, grind =] theorem expect_zero (μ : Measure ℝ) : ReducedFactor.zero.expect μ = 0 := by rfl
@[simp, grind =] theorem expect_rawPow (k : ℕ) (μ : Measure ℝ) :
    (ReducedFactor.rawPow k).expect μ = ∫ t, t ^ k ∂μ := by rfl
@[simp, grind =] theorem expect_posPow (k : ℕ) (μ : Measure ℝ) :
    (ReducedFactor.posPow k).expect μ = ∫ t, posPart t ^ k ∂μ := by rfl
@[simp, grind =] theorem expect_negPow (n k : ℕ) (μ : Measure ℝ) :
    (ReducedFactor.negPow n k).expect μ = (-1 : ℝ) ^ n * ∫ t, negPart t ^ k ∂μ := by rfl

/-- `ReducedFactor.expect rf μ` agrees identically with `∫ t, rf.eval t ∂μ`. -/
theorem expect_eq_integral (rf : ReducedFactor) (μ : Measure ℝ) :
    rf.expect μ = ∫ t, rf.eval t ∂μ := by
  cases rf with
  | zero => simp
  | rawPow k | posPow k => rfl
  | negPow n k => simp [integral_const_mul]

end ReducedFactor

/-- Algebraic soundness of single-variable factor-group simplification:
`(reduceVarGroup n p q).eval t = t ^ n * posPart t ^ p * negPart t ^ q`. -/
theorem eval_reduceVarGroup (n p q : ℕ) (t : ℝ) :
    (reduceVarGroup n p q).eval t = t ^ n * posPart t ^ p * negPart t ^ q := by
  rw [reduceVarGroup_def]
  split_ifs with hpq hp hq
  · rw [ReducedFactor.eval_zero, mul_assoc, posPart_pow_mul_negPart_pow hpq.1 hpq.2 t, mul_zero]
  · have hq0 : q = 0 := by omega
    subst hq0; rw [ReducedFactor.eval_posPow, pow_zero, mul_one, pow_mul_posPart_pow n hp t]
  · have hp0 : p = 0 := by omega
    subst hp0; rw [ReducedFactor.eval_negPow, pow_zero, mul_one, pow_mul_negPart_pow n hq t]
  · have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0; simp

/-- Symbolic expectation of a monomial `s : PNVar m →₀ ℕ` under marginals `D`. -/
def symbolicExpectTerm {m : ℕ} (D : Fin m → Measure ℝ) (s : PNVar m →₀ ℕ) : ℝ :=
  ∏ j : Fin m, (reduceVarGroup (s (.orig j)) (s (.pos j)) (s (.neg j))).expect (D j)

theorem symbolicExpectTerm_def {m : ℕ} (D : Fin m → Measure ℝ) (s : PNVar m →₀ ℕ) :
    symbolicExpectTerm D s =
      ∏ j : Fin m, (reduceVarGroup (s (.orig j)) (s (.pos j)) (s (.neg j))).expect (D j) := by
  rfl

/-- Symbolic expectation of `q : MvPolynomial (PNVar m) ℝ` under independent marginals `D`. -/
def symbolicExpectPoly {m : ℕ} (D : Fin m → Measure ℝ) (q : MvPolynomial (PNVar m) ℝ) : ℝ :=
  ∑ s ∈ q.support, q.coeff s * symbolicExpectTerm D s

theorem symbolicExpectPoly_def {m : ℕ} (D : Fin m → Measure ℝ)
    (q : MvPolynomial (PNVar m) ℝ) :
    symbolicExpectPoly D q = ∑ s ∈ q.support, q.coeff s * symbolicExpectTerm D s := by rfl

@[simp] theorem symbolicExpectPoly_zero {m : ℕ} (D : Fin m → Measure ℝ) :
    symbolicExpectPoly D 0 = 0 := by simp [symbolicExpectPoly_def]

/-- Predicate that `μ : Measure ℝ` is finite and admits integrable raw moments of all orders. -/
def HasAllMoments (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ k : ℕ, Integrable (fun t : ℝ ↦ t ^ k) μ

theorem hasAllMoments_def (μ : Measure ℝ) :
    HasAllMoments μ ↔ IsFiniteMeasure μ ∧ ∀ k : ℕ, Integrable (fun t : ℝ ↦ t ^ k) μ := by rfl

namespace HasAllMoments

theorem isFiniteMeasure {μ : Measure ℝ} (hμ : HasAllMoments μ) : IsFiniteMeasure μ := hμ.1

theorem integrable_pow {μ : Measure ℝ} (hμ : HasAllMoments μ) (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k) μ := hμ.2 k

/-- Every positive-part power `posPart t ^ k` is integrable under `μ` when `HasAllMoments μ`. -/
theorem integrable_posPart_pow {μ : Measure ℝ} (hμ : HasAllMoments μ) (k : ℕ) :
    Integrable (fun t : ℝ ↦ posPart t ^ k) μ :=
  (hμ.2 k).mono (continuous_posPart.pow k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, abs_posPart]
      exact pow_le_pow_left₀ (posPart_nonneg t) (posPart_le_abs t) k)

/-- Every negative-part power `negPart t ^ k` is integrable under `μ` when `HasAllMoments μ`. -/
theorem integrable_negPart_pow {μ : Measure ℝ} (hμ : HasAllMoments μ) (k : ℕ) :
    Integrable (fun t : ℝ ↦ negPart t ^ k) μ :=
  (hμ.2 k).mono (continuous_negPart.pow k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, abs_negPart]
      exact pow_le_pow_left₀ (negPart_nonneg t) (negPart_le_abs t) k)

/-- Every `ReducedFactor` evaluation is integrable under `μ` when `HasAllMoments μ`. -/
theorem integrable_reducedFactor {μ : Measure ℝ} (hμ : HasAllMoments μ)
    (rf : ReducedFactor) : Integrable rf.eval μ := by
  cases rf with
  | zero => exact integrable_zero ℝ ℝ μ
  | rawPow k => exact hμ.integrable_pow k
  | posPow k => exact hμ.integrable_posPart_pow k
  | negPow n k => exact (hμ.integrable_negPart_pow k).const_mul ((-1 : ℝ) ^ n)

/-- Conditioning a measure with `HasAllMoments` on any set `S : Set ℝ` preserves
`HasAllMoments`. -/
theorem cond {μ : Measure ℝ} (hμ : HasAllMoments μ) (S : Set ℝ) :
    HasAllMoments (ProbabilityTheory.cond μ S) := by
  have := hμ.isFiniteMeasure
  refine ⟨inferInstance, fun k ↦ ?_⟩
  by_cases hS : μ S = 0
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hS]; exact integrable_zero_measure
  · rw [ProbabilityTheory.cond]
    exact (hμ.2 k).restrict.smul_measure (ENNReal.inv_ne_top.mpr hS)

end HasAllMoments

/-- `uniformMeasure a b` has finite moments of all orders whenever `a < b`. -/
theorem hasAllMoments_uniformMeasure {a b : ℝ} (hab : a < b) :
    HasAllMoments (uniformMeasure a b) :=
  have := isProbabilityMeasure_uniformMeasure hab
  ⟨inferInstance, integrable_pow_uniformMeasure a b⟩

/-- `truncatedNormalMeasure 0 1 (Set.Icc a b)` has finite moments of all orders for `a < b`. -/
theorem hasAllMoments_truncatedNormalMeasure {a b : ℝ} (hab : a < b) :
    HasAllMoments (truncatedNormalMeasure 0 1 (Set.Icc a b)) :=
  have := isProbabilityMeasure_truncatedNormalMeasure_Icc hab
  ⟨inferInstance, integrable_pow_truncatedNormalMeasure a b⟩

/-- `truncLaplaceMeasure σ a b` has finite moments of all orders for `0 < σ` and `a < b`. -/
theorem hasAllMoments_truncLaplaceMeasure {σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) :
    HasAllMoments (truncLaplaceMeasure σ a b) :=
  have := isProbabilityMeasure_truncLaplaceMeasure hσ hab
  ⟨inferInstance, integrable_pow_truncLaplaceMeasure σ a b⟩

/-- Grouping all factors of a PN monomial `s : PNVar m →₀ ℕ` by variable index `j : Fin m`
rewrites its evaluation as the product of `(reduceVarGroup ...).eval (x j)`. -/
theorem monomial_pnAssign_eq_prod_reduceVarGroup {m : ℕ} (x : Fin m → ℝ) (s : PNVar m →₀ ℕ) :
    (∏ v ∈ s.support, pnAssign x v ^ s v) =
      ∏ j : Fin m, (reduceVarGroup (s (.orig j)) (s (.pos j)) (s (.neg j))).eval (x j) := by
  have huniv : (∏ v ∈ s.support, pnAssign x v ^ s v) = ∏ v : PNVar m, pnAssign x v ^ s v :=
    Finset.prod_subset (Finset.subset_univ s.support) fun v _ hv ↦ by
      rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
  rw [huniv, ← (pnVarEquiv m).symm.prod_comp (fun v ↦ pnAssign x v ^ s v),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_three]
  simp only [pnVarEquiv, Equiv.coe_fn_symm_mk, pnAssign_orig, pnAssign_pos, pnAssign_neg,
    eval_reduceVarGroup]

private lemma pnEval_eq_sum_prod_reduceVarGroup {m : ℕ} (x : Fin m → ℝ)
    (q : MvPolynomial (PNVar m) ℝ) :
    pnEval x q = ∑ s ∈ q.support, q.coeff s *
        ∏ j : Fin m, (reduceVarGroup (s (.orig j)) (s (.pos j)) (s (.neg j))).eval (x j) := by
  rw [pnEval_def, MvPolynomial.eval_eq]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [monomial_pnAssign_eq_prod_reduceVarGroup]

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = f i + fun a ↦ ∑ j ∈ s, f j a := by
        ext a; simp [Finset.sum_insert hi]
      rw [heq]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hi_int := hf i (Finset.mem_insert_self i s)
      have hs_int := integrable_sum_finset s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simp_rw [Finset.sum_insert hi]
      rw [integral_add hi_int hs_int, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Every polynomial `q : MvPolynomial (PNVar m) ℝ` is integrable under `Measure.pi D` whenever
every marginal `D j` satisfies `HasAllMoments`. -/
theorem integrable_pnEval {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (q : MvPolynomial (PNVar m) ℝ) :
    Integrable (fun x ↦ pnEval x q) (Measure.pi D) := by
  have hfin : ∀ j, IsFiniteMeasure (D j) := fun j ↦ (hD j).isFiniteMeasure
  rw [show (fun x ↦ pnEval x q) = fun x ↦ ∑ s ∈ q.support, q.coeff s *
      ∏ j : Fin m, (reduceVarGroup (s (.orig j)) (s (.pos j)) (s (.neg j))).eval (x j) from
    funext fun x ↦ pnEval_eq_sum_prod_reduceVarGroup x q]
  exact integrable_sum_finset q.support fun s _ ↦
    (MeasureTheory.Integrable.fintype_prod fun j ↦
      (hD j).integrable_reducedFactor _).const_mul (q.coeff s)

/-- Every natural power `(pnEval x q) ^ n` is integrable under `Measure.pi D`. -/
theorem integrable_pnEval_pow {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (q : MvPolynomial (PNVar m) ℝ) (n : ℕ) :
    Integrable (fun x ↦ pnEval x q ^ n) (Measure.pi D) := by
  rw [show (fun x ↦ pnEval x q ^ n) = fun x ↦ pnEval x (q ^ n) from
    funext fun x ↦ (pnEval_pow x q n).symm]
  exact integrable_pnEval hD (q ^ n)

/-- Every absolute moment `|pnEval x q| ^ n` is integrable under `Measure.pi D`. -/
theorem integrable_abs_pnEval_pow {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (q : MvPolynomial (PNVar m) ℝ) (n : ℕ) :
    Integrable (fun x ↦ |pnEval x q| ^ n) (Measure.pi D) :=
  (integrable_pnEval_pow hD q n).mono (((continuous_pnEval q).abs).pow n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, abs_abs])

/-- Exactness of symbolic polynomial expectation: under independent marginals `D` satisfying
`HasAllMoments`, `symbolicExpectPoly D q` equals `∫ x, pnEval x q ∂Measure.pi D`. -/
theorem symbolicExpectPoly_eq_integral {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (q : MvPolynomial (PNVar m) ℝ) :
    symbolicExpectPoly D q = ∫ x, pnEval x q ∂Measure.pi D := by
  have hfin : ∀ j, IsFiniteMeasure (D j) := fun j ↦ (hD j).isFiniteMeasure
  rw [show (fun x ↦ pnEval x q) = fun x ↦ ∑ s ∈ q.support, q.coeff s *
      ∏ j : Fin m, (reduceVarGroup (s (.orig j)) (s (.pos j)) (s (.neg j))).eval (x j) from
    funext fun x ↦ pnEval_eq_sum_prod_reduceVarGroup x q,
    integral_sum_finset q.support fun s _ ↦
      (MeasureTheory.Integrable.fintype_prod fun j ↦
        (hD j).integrable_reducedFactor _).const_mul (q.coeff s),
    symbolicExpectPoly_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod (fun j t ↦
    (reduceVarGroup (s (.orig j)) (s (.pos j)) (s (.neg j))).eval t), symbolicExpectTerm_def]
  exact congrArg (q.coeff s * ·)
    (Finset.prod_congr rfl fun j _ ↦ ReducedFactor.expect_eq_integral _ _)

/-- Symbolic computation of the `n`-th raw moment `∫ x, pnEval x q ^ n ∂Measure.pi D`. -/
theorem symbolicExpectPoly_pow_eq_integral {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (q : MvPolynomial (PNVar m) ℝ) (n : ℕ) :
    symbolicExpectPoly D (q ^ n) = ∫ x, pnEval x q ^ n ∂Measure.pi D := by
  rw [symbolicExpectPoly_eq_integral hD (q ^ n)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ pnEval_pow x q n)

/-- Symbolic computation of the `n`-th central moment
`∫ x, (pnEval x q - c) ^ n ∂Measure.pi D`. -/
theorem symbolicExpectPoly_sub_C_pow_eq_integral {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (q : MvPolynomial (PNVar m) ℝ) (c : ℝ) (n : ℕ) :
    symbolicExpectPoly D ((q - MvPolynomial.C c) ^ n) =
      ∫ x, (pnEval x q - c) ^ n ∂Measure.pi D := by
  rw [symbolicExpectPoly_eq_integral hD ((q - MvPolynomial.C c) ^ n)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp)

end Papers.arxiv_2605_04232

end

end
