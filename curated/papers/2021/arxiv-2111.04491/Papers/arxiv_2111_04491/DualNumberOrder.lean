module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Chen Ling, Hong Yan, "Dual
   Quaternions and Dual Quaternion Vectors", arXiv:2111.04491, https://arxiv.org/abs/2111.04491.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.DualNumber.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign

import Mathlib.Tactic.Ring

/-!
# Lexicographic Total Order, Square Root, and Absolute Value on Dual Numbers

This module formalizes Sections 2 and 3 of Liqun Qi, Chen Ling, and Hong Yan,
*Dual Quaternions and Dual Quaternion Vectors* (`arXiv:2111.04491`), inside
`namespace Papers.arxiv_2111_04491` under standard Lean axioms, building directly on
`DualNumber R` (`R[ε] = TrivSqZeroExt R R`) and `PaperLib.Algebra.DualNumber.Basic`:

1. **Appreciable and infinitesimal dual numbers**: polymorphic predicates `IsAppreciable`
   (`q.fst ≠ 0`) and `IsInfinitesimal` (`q.fst = 0`) over any `[Zero R]`, reusable on
   both real dual numbers `ℝ[ε]` and dual quaternions `ℍ[ℝ][ε]`.
2. **Lexicographic total order and cones**: scoped instances `instLT`,
   `instLE`, `instPreorder`, `instPartialOrder`, computable
   `instLinearOrder`, ordered additive group instances
   `instAddLeftStrictMono`, `instAddRightStrictMono`,
   `instIsOrderedAddMonoid`, `instZeroLEOneClass`,
   `instIsOrderedRing`, dense order `instDenselyOrdered`, and the
   nonnegative and positive cones `nonnegCone` ($\mathbb{D}_+$) and
   `posCone` ($\mathbb{D}_{++}$).
3. **Arithmetic decompositions and positivity properties**: componentwise formulas for `p + q`,
   `p * q`, and `q ^ k` (`k > 0`), nonnegativity of even powers `q ^ (2 * k)` and
   `p ^ 2 + q ^ 2 - 2 * p * q`, multiplicative closure of `nonnegCone ℝ`, appreciable
   multiplicative closure of `posCone ℝ`, and sharpness witness `ε * ε = 0`.
4. **Dual intervals, invertibility, and square root**: nonemptiness and membership characterizations
   for closed, half-open, open, and unbounded dual intervals; polymorphic unit criterion
   `IsUnit q ↔ IsAppreciable q` and explicit inverse formula over any `[DivisionRing R]`; and
   `sqrt` on `ℝ[ε]` with positivity, squaring, uniqueness for positive-standard-part
   elements, sharpness at `0`, and non-existence of square roots for nonzero infinitesimals.
5. **Dual absolute value function**: agreement of the lattice-group absolute value `|q| = q ⊔ -q`
   on `ℝ[ε]` with the piecewise `Real.sign` formula, definiteness, sign behavior, appreciable
   square-root identity `|q| = sqrt (q ^ 2)` (with `ε` sharpness counterexample), multiplicativity
   `|p * q| = |p| * |q|`, subadditivity `|p + q| ≤ |p| + |q|`, triangle inequality for dual
   distance `|p - q| ≤ |p - r| + |r - q|`, and failure of the intermediate value property on
   `Set.Icc (0 : ℝ[ε]) 1` for `x ↦ x ^ 2 - ε`.

## Main declarations

- `IsAppreciable`, `IsInfinitesimal`, `isAppreciable_iff`,
  `isInfinitesimal_iff`, `not_isAppreciable_iff_isInfinitesimal`,
  `not_isInfinitesimal_iff_isAppreciable`,
  `eq_inr_snd_of_isInfinitesimal`, `isAppreciable_mul_iff`
- `instLT`, `instLE`, `instPreorder`,
  `instPartialOrder`, `instLinearOrder`,
  `instAddLeftStrictMono`, `instAddRightStrictMono`,
  `instIsOrderedAddMonoid`, `instZeroLEOneClass`,
  `instIsOrderedRing`, `instDenselyOrdered`
- `nonnegCone`, `posCone`, `mem_nonnegCone_iff`,
  `mem_posCone_iff`, `eps_pos`
- `add_eq_inl_add_inr`, `mul_eq_inl_add_inr`,
  `pow_eq_inl_add_inr_nsmul`, `pow_eq_inl_add_inr`,
  `even_pow_nonneg`, `even_pow_mem_nonnegCone`,
  `sq_add_sq_sub_two_mul_mem_nonnegCone`, `mul_nonneg_dual`,
  `mul_mem_nonnegCone`, `mul_pos_of_isAppreciable`,
  `mul_mem_posCone_of_isAppreciable`,
  `eps_mem_posCone_and_eps_mul_eps_not_mem_posCone`
- `nonempty_Icc_of_le`, `nonempty_Ici_dual`, `nonempty_Ioi_dual`,
  `nonempty_Iic_dual`, `nonempty_Iio_dual`,
  `nonempty_Ico_of_lt`, `nonempty_Ioc_of_lt`,
  `nonempty_Ioo_of_lt`
- `isUnit_iff_isAppreciable`, `not_isUnit_of_isInfinitesimal`,
  `inv_eq_of_isAppreciable`, `mul_inv_cancel_of_isAppreciable`,
  `inv_mul_cancel_of_isAppreciable`
- `sqrt`, `sqrt_of_fst_pos`, `sqrt_eq_of_pos_of_isAppreciable`,
  `fst_sqrt`, `sqrt_nonneg`, `sqrt_mem_nonnegCone`,
  `sqrt_pos_of_pos_of_isAppreciable`,
  `isAppreciable_sqrt_of_pos_of_isAppreciable`,
  `sq_sqrt_of_nonneg_of_isAppreciable`, `sq_sqrt_of_eq_zero_or_fst_pos`,
  `sqrt_sq_of_nonneg_of_isAppreciable`, `sq_eq_iff_eq_sqrt`,
  `eps_nonneg_and_eps_sq_eq_zero_and_eps_ne_sqrt_zero`,
  `not_exists_sq_eq_inr`
- `abs_eq_ite`, `fst_abs`, `snd_abs_of_isAppreciable`,
  `snd_abs_of_isInfinitesimal`, `abs_inl`, `abs_inr`,
  `abs_smul_eps`, `abs_eps`, `isAppreciable_abs_iff`,
  `abs_mem_nonnegCone`, `abs_eq_zero_iff_dual`,
  `abs_eq_self_of_nonneg_dual`, `lt_abs_of_neg_dual`,
  `abs_eq_sqrt_sq_of_isAppreciable`, `abs_eps_ne_sqrt_eps_sq`,
  `abs_mul_dual`, `abs_add_le_dual`, `abs_sub_le_dual`,
  `ivp_counterexample_sq_sub_eps`

## Source correspondence

- `main.tex`, Section 2 (*A Total Order for Dual Numbers*,
  lines 122–186):
  - Appreciable and infinitesimal dual numbers (line 124; also Section 5, line 344):
    `IsAppreciable`, `IsInfinitesimal`, `isAppreciable_def`,
    `isInfinitesimal_def`, `isAppreciable_iff`,
    `isInfinitesimal_iff`, `not_isAppreciable_iff_isInfinitesimal`,
    `not_isInfinitesimal_iff_isAppreciable`,
    `isAppreciable_or_isInfinitesimal`, `isAppreciable_inl`,
    `isInfinitesimal_inl`, `not_isAppreciable_inr`,
    `isInfinitesimal_inr`, `isInfinitesimal_zero`,
    `not_isAppreciable_zero`, `isAppreciable_one`,
    `not_isInfinitesimal_one`, `not_isAppreciable_eps`,
    `isInfinitesimal_eps`, `eq_inr_snd_of_isInfinitesimal`,
    `isAppreciable_neg_iff`, `isInfinitesimal_neg_iff`,
    `IsInfinitesimal.add`, `IsInfinitesimal.mul_left`,
    `IsInfinitesimal.mul_right`, `isAppreciable_mul_iff`,
    `IsAppreciable.mul`.
  - Lexicographic total order and cones $\mathbb{D}_+, \mathbb{D}_{++}$ (line 126):
    `instLT`, `instLE`, `lt_def`, `le_def`,
    `instPreorder`, `instPartialOrder`, `instLinearOrder`,
    `inl_lt_inl_iff`, `inl_le_inl_iff`, `inr_lt_inr_iff`,
    `inr_le_inr_iff`, `zero_lt_iff`, `zero_le_iff`,
    `fst_le_fst_of_le`, `fst_nonneg_of_nonneg`, `eps_pos`,
    `instAddLeftStrictMono`, `instAddRightStrictMono`,
    `instIsOrderedAddMonoid`, `instZeroLEOneClass`,
    `nonnegCone`, `posCone`, `nonnegCone_def`,
    `posCone_def`, `mem_nonnegCone_iff`, `mem_posCone_iff`.
  - Equations ``–`` (lines 128–137):
    `add_eq_inl_add_inr`, `mul_eq_inl_add_inr`,
    `pow_eq_inl_add_inr_nsmul`, `pow_eq_inl_add_inr`.
  - Theorem 2.1 (1)–(4) (lines 141–162):
    `even_pow_nonneg`, `even_pow_mem_nonnegCone`,
    `sq_add_sq_sub_two_mul_mem_nonnegCone`, `mul_nonneg_dual`,
    `mul_mem_nonnegCone`, `instIsOrderedRing`,
    `mul_pos_of_isAppreciable`, `mul_mem_posCone_of_isAppreciable`,
    `eps_mem_posCone_and_eps_mul_eps_not_mem_posCone`.
  - Dual intervals `[p, q]`, `[p, +∞)`, `(p, +∞)`, `(-∞, q]`, `(-∞, q)`, `[p, q)`, `(p, q]`,
    `(p, q)` (lines 166–176):
    `instDenselyOrdered`, `mem_Icc_dual_iff`,
    `mem_Ici_dual_iff`, `mem_Ioi_dual_iff`,
    `mem_Iic_dual_iff`, `mem_Iio_dual_iff`,
    `mem_Ico_dual_iff`, `mem_Ioc_dual_iff`,
    `mem_Ioo_dual_iff`, `nonempty_Icc_of_le`,
    `nonempty_Ici_dual`, `nonempty_Ioi_dual`,
    `nonempty_Iic_dual`, `nonempty_Iio_dual`,
    `nonempty_Ico_of_lt`, `nonempty_Ioc_of_lt`,
    `nonempty_Ioo_of_lt`.
  - Invertibility and inverse formula (lines 178–180; also Section 5, lines 346–348):
    `isUnit_iff_isAppreciable`, `not_isUnit_of_isInfinitesimal`,
    `inv_eq_of_isAppreciable`, `mul_inv_cancel_of_isAppreciable`,
    `inv_mul_cancel_of_isAppreciable`.
  - Dual square root and Equation `` (lines 105–106, 182–186):
    `pos_and_isAppreciable_iff_fst_pos`,
    `nonneg_and_isAppreciable_iff_fst_pos`, `sqrt`,
    `sqrt_def`, `sqrt_of_fst_pos`,
    `sqrt_eq_of_pos_of_isAppreciable`, `sqrt_zero`,
    `fst_sqrt`, `sqrt_nonneg`, `sqrt_mem_nonnegCone`,
    `sqrt_pos_of_pos_of_isAppreciable`,
    `isAppreciable_sqrt_of_pos_of_isAppreciable`,
    `sq_sqrt_of_nonneg_of_isAppreciable`,
    `sq_sqrt_of_eq_zero_or_fst_pos`,
    `sqrt_sq_of_nonneg_of_isAppreciable`, `sq_eq_iff_eq_sqrt`,
    `eps_nonneg_and_eps_sq_eq_zero_and_eps_ne_sqrt_zero`,
    `not_exists_sq_eq_inr`.
- `main.tex`, Section 3 (*The Absolute Value Function of Dual
  Numbers*, lines 188–271):
  - Equation `` (lines 194–197):
    `abs_eq_ite`, `fst_abs`, `snd_abs_of_isAppreciable`,
    `snd_abs_of_isInfinitesimal`, `abs_inl`, `abs_inr`,
    `abs_smul_eps`, `abs_eps`, `isAppreciable_abs_iff`.
  - Theorem 3.1 (1)–(5) (lines 201–264):
    `abs_nonneg_dual`, `abs_mem_nonnegCone`,
    `abs_eq_zero_iff_dual`, `abs_eq_self_of_nonneg_dual`,
    `lt_abs_of_neg_dual`, `abs_eq_sqrt_sq_of_isAppreciable`,
    `abs_eps_ne_sqrt_eps_sq`, `abs_mul_dual`,
    `abs_add_le_dual`.
  - Dual distance triangle inequality and failure of the intermediate value property
    (lines 268–270):
    `abs_sub_le_dual`, `ivp_counterexample_sq_sub_eps`.

## Formalization Notes

None.
-/

@[expose] public section

open TrivSqZeroExt DualNumber
open scoped DualNumber

namespace Papers.arxiv_2111_04491

/-! ### 1. Appreciable and infinitesimal dual numbers -/

section Appreciable

/-- A dual number `q : R[ε]` is *appreciable* when its standard (scalar) coordinate `q.fst` is
nonzero. -/
def IsAppreciable {R : Type*} [Zero R] (q : R[ε]) : Prop := q.fst ≠ 0

/-- A dual number `q : R[ε]` is *infinitesimal* when its standard (scalar) coordinate `q.fst` is
zero. -/
def IsInfinitesimal {R : Type*} [Zero R] (q : R[ε]) : Prop := q.fst = 0

/-- Definitional unfolding of `IsAppreciable`. -/
theorem isAppreciable_def {R : Type*} [Zero R] (q : R[ε]) : IsAppreciable q ↔ q.fst ≠ 0 := Iff.rfl

/-- Definitional unfolding of `IsInfinitesimal`. -/
theorem isInfinitesimal_def {R : Type*} [Zero R] (q : R[ε]) : IsInfinitesimal q ↔ q.fst = 0 :=
  Iff.rfl

/-- `q : R[ε]` is appreciable if and only if `q.fst ≠ 0`. -/
@[grind =]
theorem isAppreciable_iff {R : Type*} [Zero R] {q : R[ε]} : IsAppreciable q ↔ q.fst ≠ 0 := Iff.rfl

/-- `q : R[ε]` is infinitesimal if and only if `q.fst = 0`. -/
@[grind =]
theorem isInfinitesimal_iff {R : Type*} [Zero R] {q : R[ε]} : IsInfinitesimal q ↔ q.fst = 0 :=
  Iff.rfl

/-- A dual number fails to be appreciable if and only if it is infinitesimal. -/
theorem not_isAppreciable_iff_isInfinitesimal {R : Type*} [Zero R] {q : R[ε]} :
    ¬ IsAppreciable q ↔ IsInfinitesimal q := not_not

/-- A dual number fails to be infinitesimal if and only if it is appreciable. -/
theorem not_isInfinitesimal_iff_isAppreciable {R : Type*} [Zero R] {q : R[ε]} :
    ¬ IsInfinitesimal q ↔ IsAppreciable q := Iff.rfl

/-- Every dual number over a type with zero is either appreciable or infinitesimal. -/
theorem isAppreciable_or_isInfinitesimal {R : Type*} [Zero R] (q : R[ε]) :
    IsAppreciable q ∨ IsInfinitesimal q := ne_or_eq q.fst 0

@[simp, grind =]
theorem isAppreciable_inl {R : Type*} [Zero R] {a : R} :
    IsAppreciable (inl a : R[ε]) ↔ a ≠ 0 := Iff.rfl

@[simp, grind =]
theorem isInfinitesimal_inl {R : Type*} [Zero R] {a : R} :
    IsInfinitesimal (inl a : R[ε]) ↔ a = 0 := Iff.rfl

@[simp]
theorem not_isAppreciable_inr {R : Type*} [Zero R] (b : R) : ¬ IsAppreciable (inr b : R[ε]) :=
  not_not.mpr rfl

/-- Every purely infinitesimal dual number `inr b` is infinitesimal. -/
theorem isInfinitesimal_inr {R : Type*} [Zero R] (b : R) : IsInfinitesimal (inr b : R[ε]) := rfl

/-- Zero is an infinitesimal dual number. -/
theorem isInfinitesimal_zero {R : Type*} [Zero R] : IsInfinitesimal (0 : R[ε]) := rfl

@[simp]
theorem not_isAppreciable_zero {R : Type*} [Zero R] : ¬ IsAppreciable (0 : R[ε]) := not_not.mpr rfl

@[simp]
theorem isAppreciable_one {R : Type*} [Zero R] [One R] [NeZero (1 : R)] :
    IsAppreciable (1 : R[ε]) := one_ne_zero

@[simp]
theorem not_isInfinitesimal_one {R : Type*} [Zero R] [One R] [NeZero (1 : R)] :
    ¬ IsInfinitesimal (1 : R[ε]) := one_ne_zero

@[simp]
theorem not_isAppreciable_eps {R : Type*} [Zero R] [One R] : ¬ IsAppreciable (ε : R[ε]) :=
  not_not.mpr rfl

/-- The infinitesimal unit `ε` is infinitesimal. -/
theorem isInfinitesimal_eps {R : Type*} [Zero R] [One R] : IsInfinitesimal (ε : R[ε]) := rfl

/-- Every infinitesimal dual number equals `inr` of its infinitesimal coordinate. -/
theorem eq_inr_snd_of_isInfinitesimal {R : Type*} [Zero R] {q : R[ε]} (hq : IsInfinitesimal q) :
    q = inr q.snd := ext hq rfl

@[simp]
theorem isAppreciable_neg_iff {R : Type*} [SubtractionMonoid R] {q : R[ε]} :
    IsAppreciable (-q) ↔ IsAppreciable q := by
  simp [isAppreciable_iff]

@[simp]
theorem isInfinitesimal_neg_iff {R : Type*} [SubtractionMonoid R] {q : R[ε]} :
    IsInfinitesimal (-q) ↔ IsInfinitesimal q := by
  simp [isInfinitesimal_iff]

/-- The sum of two infinitesimal dual numbers is infinitesimal. -/
theorem IsInfinitesimal.add {R : Type*} [AddZeroClass R] {p q : R[ε]}
    (hp : IsInfinitesimal p) (hq : IsInfinitesimal q) : IsInfinitesimal (p + q) := by
  rw [isInfinitesimal_iff, fst_add, hp, hq, add_zero]

/-- Left multiplication by an infinitesimal dual number produces an infinitesimal dual number. -/
theorem IsInfinitesimal.mul_right {R : Type*} [Semiring R] {p : R[ε]}
    (hp : IsInfinitesimal p) (q : R[ε]) : IsInfinitesimal (p * q) := by
  rw [isInfinitesimal_iff, fst_mul, hp, zero_mul]

/-- Right multiplication by an infinitesimal dual number produces an infinitesimal dual number. -/
theorem IsInfinitesimal.mul_left {R : Type*} [Semiring R] (p : R[ε]) {q : R[ε]}
    (hq : IsInfinitesimal q) : IsInfinitesimal (p * q) := by
  rw [isInfinitesimal_iff, fst_mul, hq, mul_zero]

/-- Over a zero-divisor-free semiring, a product of dual numbers is appreciable if and only if
both factors are appreciable. -/
theorem isAppreciable_mul_iff {R : Type*} [Semiring R] [NoZeroDivisors R] {p q : R[ε]} :
    IsAppreciable (p * q) ↔ IsAppreciable p ∧ IsAppreciable q := by
  simp [isAppreciable_iff]

/-- Over a zero-divisor-free semiring, the product of two appreciable dual numbers is
appreciable. -/
theorem IsAppreciable.mul {R : Type*} [Semiring R] [NoZeroDivisors R] {p q : R[ε]}
    (hp : IsAppreciable p) (hq : IsAppreciable q) : IsAppreciable (p * q) :=
  isAppreciable_mul_iff.mpr ⟨hp, hq⟩

end Appreciable

/-! ### 2. Lexicographic total order, ordered group structure, and cones -/

section Order

/-- Scoped lexicographic strict order on `R[ε]`: `q < p` holds when `q.fst < p.fst`, or
`q.fst = p.fst` and `q.snd < p.snd`. -/
scoped instance instLT {R : Type*} [LT R] : LT R[ε] :=
  ⟨fun q p ↦ q.fst < p.fst ∨ q.fst = p.fst ∧ q.snd < p.snd⟩

/-- Scoped lexicographic non-strict order on `R[ε]`: `q ≤ p` holds when `q.fst < p.fst`, or
`q.fst = p.fst` and `q.snd ≤ p.snd`. -/
scoped instance instLE {R : Type*} [LT R] [LE R] : LE R[ε] :=
  ⟨fun q p ↦ q.fst < p.fst ∨ q.fst = p.fst ∧ q.snd ≤ p.snd⟩

/-- Explicit coordinate formula for `<` on `R[ε]`. -/
theorem lt_def {R : Type*} [LT R] {q p : R[ε]} :
    q < p ↔ q.fst < p.fst ∨ q.fst = p.fst ∧ q.snd < p.snd :=
  Iff.rfl

/-- Explicit coordinate formula for `≤` on `R[ε]`. -/
theorem le_def {R : Type*} [LT R] [LE R] {q p : R[ε]} :
    q ≤ p ↔ q.fst < p.fst ∨ q.fst = p.fst ∧ q.snd ≤ p.snd :=
  Iff.rfl

/-- Scoped lexicographic `Preorder` on `R[ε]` induced by a `Preorder` on `R`. -/
scoped instance instPreorder {R : Type*} [Preorder R] : Preorder R[ε] where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl _ := Or.inr ⟨rfl, le_rfl⟩
  le_trans _ _ _ hqp hpr := by
    rcases hqp with hqp | ⟨hqp₁, hqp₂⟩ <;> rcases hpr with hpr | ⟨hpr₁, hpr₂⟩
    · exact Or.inl (hqp.trans hpr)
    · exact Or.inl (hpr₁ ▸ hqp)
    · exact Or.inl (hqp₁.symm ▸ hpr)
    · exact Or.inr ⟨hqp₁.trans hpr₁, hqp₂.trans hpr₂⟩
  lt_iff_le_not_ge q p := by
    simp only [lt_def, le_def]
    constructor
    · rintro (h | ⟨h₁, h₂⟩)
      · refine ⟨Or.inl h, ?_⟩
        rintro (h' | ⟨h'₁, _⟩)
        · exact h.asymm h'
        · exact h.ne h'₁.symm
      · refine ⟨Or.inr ⟨h₁, h₂.le⟩, ?_⟩
        rintro (h' | ⟨_, h'₂⟩)
        · exact h'.ne h₁.symm
        · exact h₂.not_ge h'₂
    · rintro ⟨h | ⟨h₁, h₂⟩, hnot⟩
      · exact Or.inl h
      · exact Or.inr ⟨h₁, lt_iff_le_not_ge.mpr ⟨h₂, fun h'₂ ↦ hnot (Or.inr ⟨h₁.symm, h'₂⟩)⟩⟩

/-- Scoped lexicographic `PartialOrder` on `R[ε]` induced by a `PartialOrder` on `R`. -/
scoped instance instPartialOrder {R : Type*} [PartialOrder R] : PartialOrder R[ε] where
  le_antisymm _ _ hqp hpq := by
    rcases hqp with hqp | ⟨hqp₁, hqp₂⟩ <;> rcases hpq with hpq | ⟨hpq₁, hpq₂⟩
    · exact (hqp.asymm hpq).elim
    · exact (hqp.ne hpq₁.symm).elim
    · exact (hpq.ne hqp₁.symm).elim
    · exact ext hqp₁ (hqp₂.antisymm hpq₂)

/-- Computable scoped lexicographic `LinearOrder` on `R[ε]` induced by a `LinearOrder` on `R`. -/
scoped instance instLinearOrder {R : Type*} [LinearOrder R] : LinearOrder R[ε] where
  le_total q p := by
    rcases lt_trichotomy q.fst p.fst with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total q.snd p.snd with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)
  toDecidableLE q p :=
    inferInstanceAs (Decidable (q.fst < p.fst ∨ q.fst = p.fst ∧ q.snd ≤ p.snd))
  toDecidableLT q p :=
    inferInstanceAs (Decidable (q.fst < p.fst ∨ q.fst = p.fst ∧ q.snd < p.snd))
  toDecidableEq q p :=
    decidable_of_iff (q.fst = p.fst ∧ q.snd = p.snd) TrivSqZeroExt.ext_iff.symm

@[simp]
theorem inl_lt_inl_iff {R : Type*} [Zero R] [Preorder R] {a b : R} :
    (inl a : R[ε]) < inl b ↔ a < b := by
  simp [lt_def]

@[simp]
theorem inl_le_inl_iff {R : Type*} [Zero R] [PartialOrder R] {a b : R} :
    (inl a : R[ε]) ≤ inl b ↔ a ≤ b := by
  rw [le_def]
  simp only [fst_inl, snd_inl, le_refl, and_true]
  exact le_iff_lt_or_eq.symm

@[simp]
theorem inr_lt_inr_iff {R : Type*} [Zero R] [Preorder R] {a b : R} :
    (inr a : R[ε]) < inr b ↔ a < b := by
  simp [lt_def]

@[simp]
theorem inr_le_inr_iff {R : Type*} [Zero R] [Preorder R] {a b : R} :
    (inr a : R[ε]) ≤ inr b ↔ a ≤ b := by
  simp [le_def]

/-- Positivity characterization `0 < q` in the lexicographic order on `R[ε]`. -/
theorem zero_lt_iff {R : Type*} [Zero R] [LT R] {q : R[ε]} :
    0 < q ↔ 0 < q.fst ∨ q.fst = 0 ∧ 0 < q.snd := by
  simp [lt_def, eq_comm]

/-- Nonnegativity characterization `0 ≤ q` in the lexicographic order on `R[ε]`. -/
theorem zero_le_iff {R : Type*} [Zero R] [LT R] [LE R] {q : R[ε]} :
    0 ≤ q ↔ 0 < q.fst ∨ q.fst = 0 ∧ 0 ≤ q.snd := by
  simp [le_def, eq_comm]

/-- The standard-part projection `fst : R[ε] → R` is monotone on any `PartialOrder R`. -/
theorem fst_le_fst_of_le {R : Type*} [PartialOrder R] {q p : R[ε]} (h : q ≤ p) :
    q.fst ≤ p.fst := by
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

/-- Every nonnegative dual number has nonnegative standard part. -/
theorem fst_nonneg_of_nonneg {R : Type*} [Zero R] [PartialOrder R] {q : R[ε]} (hq : 0 ≤ q) :
    0 ≤ q.fst :=
  fst_le_fst_of_le hq

/-- Over any nontrivial partially ordered carrier with `0 ≤ 1`, the infinitesimal unit `ε` is
strictly positive (`0 < ε`). -/
theorem eps_pos {R : Type*} [Zero R] [One R] [PartialOrder R] [ZeroLEOneClass R]
    [NeZero (1 : R)] : (0 : R[ε]) < ε :=
  zero_lt_iff.mpr (Or.inr ⟨rfl, zero_lt_one⟩)

/-- Left addition `q ↦ c + q` is strictly monotone on `R[ε]` whenever it is strictly monotone on
`R`. -/
scoped instance instAddLeftStrictMono {R : Type*} [Add R] [LT R] [AddLeftStrictMono R] :
    AddLeftStrictMono R[ε] where
  elim c _ _ h := by
    rcases h with h | ⟨h₁, h₂⟩
    · exact Or.inl (add_lt_add_right h c.fst)
    · exact Or.inr ⟨congrArg (c.fst + ·) h₁, add_lt_add_right h₂ c.snd⟩

/-- Right addition `q ↦ q + c` is strictly monotone on `R[ε]` whenever it is strictly monotone on
`R`. -/
scoped instance instAddRightStrictMono {R : Type*} [Add R] [LT R] [AddRightStrictMono R] :
    AddRightStrictMono R[ε] where
  elim c _ _ h := by
    rcases h with h | ⟨h₁, h₂⟩
    · exact Or.inl (add_lt_add_left h c.fst)
    · exact Or.inr ⟨congrArg (· + c.fst) h₁, add_lt_add_left h₂ c.snd⟩

/-- Ordered additive commutative group compatibility on `R[ε]`. -/
scoped instance instIsOrderedAddMonoid {R : Type*} [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] : IsOrderedAddMonoid R[ε] where
  add_le_add_left _ _ h c := by
    rcases h with h | ⟨h₁, h₂⟩
    · exact Or.inl (add_lt_add_left h c.fst)
    · exact Or.inr ⟨congrArg (· + c.fst) h₁, add_le_add_left h₂ c.snd⟩

/-- `0 ≤ 1` in `R[ε]` whenever `0 ≤ 1` in a partially ordered carrier `R`. -/
scoped instance instZeroLEOneClass {R : Type*} [Zero R] [One R] [PartialOrder R]
    [ZeroLEOneClass R] : ZeroLEOneClass R[ε] where
  zero_le_one := by
    rcases (zero_le_one : (0 : R) ≤ 1).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, le_rfl⟩

/-- The cone of nonnegative dual numbers `{q : R[ε] | 0 ≤ q}`, corresponding to $\mathbb{D}_+$. -/
def nonnegCone (R : Type*) [Zero R] [LT R] [LE R] : Set R[ε] := {q | 0 ≤ q}

/-- The cone of strictly positive dual numbers `{q : R[ε] | 0 < q}`, corresponding to
$\mathbb{D}_{++}$. -/
def posCone (R : Type*) [Zero R] [LT R] : Set R[ε] := {q | 0 < q}

/-- Definitional unfolding of `nonnegCone`. -/
theorem nonnegCone_def (R : Type*) [Zero R] [LT R] [LE R] : nonnegCone R = {q | 0 ≤ q} := rfl

/-- Definitional unfolding of `posCone`. -/
theorem posCone_def (R : Type*) [Zero R] [LT R] : posCone R = {q | 0 < q} := rfl

@[simp, grind =]
theorem mem_nonnegCone_iff {R : Type*} [Zero R] [LT R] [LE R] {q : R[ε]} :
    q ∈ nonnegCone R ↔ 0 ≤ q := Iff.rfl

@[simp, grind =]
theorem mem_posCone_iff {R : Type*} [Zero R] [LT R] {q : R[ε]} :
    q ∈ posCone R ↔ 0 < q := Iff.rfl

end Order

/-! ### 3. Arithmetic decompositions and positivity properties -/

section ArithmeticAndPositivity

/-- Componentwise standard-and-infinitesimal decomposition of `p + q` in `R[ε]`. -/
theorem add_eq_inl_add_inr {R : Type*} [AddZeroClass R] (p q : R[ε]) :
    p + q = inl (p.fst + q.fst) + inr (p.snd + q.snd) :=
  (inl_fst_add_inr_snd_eq (p + q)).symm

/-- Componentwise standard-and-infinitesimal decomposition of `p * q` in `R[ε]` over any semiring
`R`. -/
theorem mul_eq_inl_add_inr {R : Type*} [Semiring R] (p q : R[ε]) :
    p * q = inl (p.fst * q.fst) + inr (p.fst * q.snd + p.snd * q.fst) :=
  (inl_fst_add_inr_snd_eq (p * q)).symm

/-- First-order power formula for `q ^ k` (`0 < k`) in `R[ε]` over any commutative semiring `R`. -/
theorem pow_eq_inl_add_inr_nsmul {R : Type*} [CommSemiring R] {k : ℕ} (hk : 0 < k) (q : R[ε]) :
    q ^ k = inl (q.fst ^ k) + inr (k • (q.fst ^ (k - 1) * q.snd)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  ext
  · simp
  · simp [smul_eq_mul]

/-- First-order power formula `q ^ k = inl (q.fst ^ k) + inr (k * q.fst ^ (k - 1) * q.snd)` on
`ℝ[ε]` for any positive integer `k`. -/
theorem pow_eq_inl_add_inr {k : ℕ} (hk : 0 < k) (q : ℝ[ε]) :
    q ^ k = inl (q.fst ^ k) + inr ((k : ℝ) * q.fst ^ (k - 1) * q.snd) := by
  rw [pow_eq_inl_add_inr_nsmul hk q, nsmul_eq_mul, mul_assoc]

/-- For every positive integer `k` and dual number `q : ℝ[ε]`, the even power `q ^ (2 * k)` belongs
to `nonnegCone ℝ`. -/
theorem even_pow_mem_nonnegCone {k : ℕ} (hk : 0 < k) (q : ℝ[ε]) :
    q ^ (2 * k) ∈ nonnegCone ℝ := by
  rw [mem_nonnegCone_iff]
  rcases ne_or_eq q.fst 0 with hfst | hfst
  · refine Or.inl ?_
    rw [fst_pow, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hfst) k
  · have hq : q = inr q.snd := eq_inr_snd_of_isInfinitesimal hfst
    obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 2 := ⟨2 * k - 2, by omega⟩
    have hzero : q ^ (2 * k) = 0 := by
      rw [hq, hm, pow_add, pow_two, inr_mul_inr, mul_zero]
    rw [hzero]

/-- Every even power `q ^ (2 * k)` in `ℝ[ε]` is nonnegative. -/
theorem even_pow_nonneg (k : ℕ) (q : ℝ[ε]) : 0 ≤ q ^ (2 * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [zero_le_one]
  · exact even_pow_mem_nonnegCone hk q

/-- For any `p, q : ℝ[ε]`, `p ^ 2 + q ^ 2 - 2 * p * q` belongs to `nonnegCone ℝ`. -/
theorem sq_add_sq_sub_two_mul_mem_nonnegCone (p q : ℝ[ε]) :
    p ^ 2 + q ^ 2 - 2 * p * q ∈ nonnegCone ℝ := by
  have hsq : p ^ 2 + q ^ 2 - 2 * p * q = (p - q) ^ (2 * 1) := by ring
  rw [hsq]
  exact even_pow_mem_nonnegCone zero_lt_one (p - q)

/-- Over any strictly ordered commutative ring `R`, `R[ε]` equipped with the lexicographic order is
an ordered ring (`IsOrderedRing R[ε]`). -/
scoped instance instIsOrderedRing {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] : IsOrderedRing R[ε] :=
  IsOrderedRing.of_mul_nonneg fun p q hp hq ↦ by
    rw [zero_le_iff] at hp hq ⊢
    rcases hp with hp | ⟨hp₀, hp₂⟩ <;> rcases hq with hq | ⟨hq₀, hq₂⟩
    · exact Or.inl (mul_pos hp hq)
    · refine Or.inr ⟨by simp [hq₀], ?_⟩
      simp only [DualNumber.snd_mul, hq₀, mul_zero, add_zero]
      exact mul_nonneg hp.le hq₂
    · refine Or.inr ⟨by simp [hp₀], ?_⟩
      simp only [DualNumber.snd_mul, hp₀, zero_mul, zero_add]
      exact mul_nonneg hp₂ hq.le
    · exact Or.inr ⟨by simp [hp₀], by simp [hp₀, hq₀]⟩

/-- The product of two nonnegative dual numbers in `ℝ[ε]` is nonnegative. -/
theorem mul_nonneg_dual {p q : ℝ[ε]} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ p * q :=
  mul_nonneg hp hq

/-- `nonnegCone ℝ` is closed under multiplication. -/
theorem mul_mem_nonnegCone {p q : ℝ[ε]} (hp : p ∈ nonnegCone ℝ) (hq : q ∈ nonnegCone ℝ) :
    p * q ∈ nonnegCone ℝ :=
  mul_nonneg_dual hp hq

/-- If `p, q : ℝ[ε]` are strictly positive and at least one is appreciable, then `p * q` is
strictly positive. -/
theorem mul_pos_of_isAppreciable {p q : ℝ[ε]} (hp : 0 < p) (hq : 0 < q)
    (h : IsAppreciable p ∨ IsAppreciable q) : 0 < p * q := by
  rw [zero_lt_iff] at hp hq ⊢
  rcases h with hpa | hqa
  · have hp_pos : 0 < p.fst := hp.resolve_right fun h0 ↦ hpa h0.1
    rcases hq with hq_pos | ⟨hq₀, hq₂⟩
    · exact Or.inl (mul_pos hp_pos hq_pos)
    · refine Or.inr ⟨by simp [hq₀], ?_⟩
      simp only [DualNumber.snd_mul, hq₀, mul_zero, add_zero]
      exact mul_pos hp_pos hq₂
  · have hq_pos : 0 < q.fst := hq.resolve_right fun h0 ↦ hqa h0.1
    rcases hp with hp_pos | ⟨hp₀, hp₂⟩
    · exact Or.inl (mul_pos hp_pos hq_pos)
    · refine Or.inr ⟨by simp [hp₀], ?_⟩
      simp only [DualNumber.snd_mul, hp₀, zero_mul, zero_add]
      exact mul_pos hp₂ hq_pos

/-- If `p, q ∈ posCone ℝ` and at least one of `p, q` is appreciable, then `p * q ∈ posCone ℝ`. -/
theorem mul_mem_posCone_of_isAppreciable {p q : ℝ[ε]} (hp : p ∈ posCone ℝ) (hq : q ∈ posCone ℝ)
    (h : IsAppreciable p ∨ IsAppreciable q) : p * q ∈ posCone ℝ :=
  mul_pos_of_isAppreciable hp hq h

/-- Sharpness of the appreciable hypothesis in `mul_mem_posCone_of_isAppreciable`: `ε ∈ posCone ℝ`,
yet `ε * ε = 0 ∉ posCone ℝ`. -/
theorem eps_mem_posCone_and_eps_mul_eps_not_mem_posCone :
    (ε : ℝ[ε]) ∈ posCone ℝ ∧ (ε * ε : ℝ[ε]) ∉ posCone ℝ := by
  refine ⟨eps_pos, ?_⟩
  rw [eps_mul_eps, mem_posCone_iff]
  exact lt_irrefl 0

end ArithmeticAndPositivity

/-! ### 4. Dual intervals, invertibility, and square root -/

section Intervals

/-- Whenever `R` is densely ordered, `R[ε]` with the lexicographic order is densely ordered. -/
scoped instance instDenselyOrdered {R : Type*} [Preorder R] [DenselyOrdered R] :
    DenselyOrdered R[ε] where
  dense q p h := by
    rcases h with hlt | ⟨heq, hlt⟩
    · obtain ⟨a, hqa, hap⟩ := exists_between hlt
      exact ⟨⟨a, q.snd⟩, Or.inl hqa, Or.inl hap⟩
    · obtain ⟨b, hqb, hbp⟩ := exists_between hlt
      exact ⟨⟨q.fst, b⟩, Or.inr ⟨rfl, hqb⟩, Or.inr ⟨heq, hbp⟩⟩

/-- Membership characterization for closed dual intervals `[p, q]`. -/
theorem mem_Icc_dual_iff {p q u : ℝ[ε]} : u ∈ Set.Icc p q ↔ p ≤ u ∧ u ≤ q := Set.mem_Icc

/-- Membership characterization for lower-closed unbounded dual rays `[p, +∞)`. -/
theorem mem_Ici_dual_iff {p u : ℝ[ε]} : u ∈ Set.Ici p ↔ p ≤ u := Set.mem_Ici

/-- Membership characterization for open upper dual rays `(p, +∞)`. -/
theorem mem_Ioi_dual_iff {p u : ℝ[ε]} : u ∈ Set.Ioi p ↔ p < u := Set.mem_Ioi

/-- Membership characterization for upper-closed unbounded dual rays `(-∞, q]`. -/
theorem mem_Iic_dual_iff {q u : ℝ[ε]} : u ∈ Set.Iic q ↔ u ≤ q := Set.mem_Iic

/-- Membership characterization for open lower dual rays `(-∞, q)`. -/
theorem mem_Iio_dual_iff {q u : ℝ[ε]} : u ∈ Set.Iio q ↔ u < q := Set.mem_Iio

/-- Membership characterization for right-open dual intervals `[p, q)`. -/
theorem mem_Ico_dual_iff {p q u : ℝ[ε]} : u ∈ Set.Ico p q ↔ p ≤ u ∧ u < q := Set.mem_Ico

/-- Membership characterization for left-open dual intervals `(p, q]`. -/
theorem mem_Ioc_dual_iff {p q u : ℝ[ε]} : u ∈ Set.Ioc p q ↔ p < u ∧ u ≤ q := Set.mem_Ioc

/-- Membership characterization for open dual intervals `(p, q)`. -/
theorem mem_Ioo_dual_iff {p q u : ℝ[ε]} : u ∈ Set.Ioo p q ↔ p < u ∧ u < q := Set.mem_Ioo

/-- For `p ≤ q` in `ℝ[ε]`, the closed dual interval `Set.Icc p q` is nonempty. -/
theorem nonempty_Icc_of_le {p q : ℝ[ε]} (hpq : p ≤ q) : (Set.Icc p q).Nonempty :=
  Set.nonempty_Icc.mpr hpq

/-- Every closed upper dual ray `Set.Ici p` in `ℝ[ε]` is nonempty. -/
theorem nonempty_Ici_dual (p : ℝ[ε]) : (Set.Ici p).Nonempty := Set.nonempty_Ici

/-- Every open upper dual ray `Set.Ioi p` in `ℝ[ε]` is nonempty. -/
theorem nonempty_Ioi_dual (p : ℝ[ε]) : (Set.Ioi p).Nonempty :=
  ⟨p + ε, lt_add_of_pos_right p eps_pos⟩

/-- Every closed lower dual ray `Set.Iic q` in `ℝ[ε]` is nonempty. -/
theorem nonempty_Iic_dual (q : ℝ[ε]) : (Set.Iic q).Nonempty := Set.nonempty_Iic

/-- Every open lower dual ray `Set.Iio q` in `ℝ[ε]` is nonempty. -/
theorem nonempty_Iio_dual (q : ℝ[ε]) : (Set.Iio q).Nonempty :=
  ⟨q - ε, sub_lt_self q eps_pos⟩

/-- For `p < q` in `ℝ[ε]`, the half-open dual interval `Set.Ico p q` is nonempty. -/
theorem nonempty_Ico_of_lt {p q : ℝ[ε]} (hpq : p < q) : (Set.Ico p q).Nonempty :=
  Set.nonempty_Ico.mpr hpq

/-- For `p < q` in `ℝ[ε]`, the half-open dual interval `Set.Ioc p q` is nonempty. -/
theorem nonempty_Ioc_of_lt {p q : ℝ[ε]} (hpq : p < q) : (Set.Ioc p q).Nonempty :=
  Set.nonempty_Ioc.mpr hpq

/-- For `p < q` in `ℝ[ε]`, the open dual interval `Set.Ioo p q` is nonempty (by dense order). -/
theorem nonempty_Ioo_of_lt {p q : ℝ[ε]} (hpq : p < q) : (Set.Ioo p q).Nonempty :=
  Set.nonempty_Ioo.mpr hpq

end Intervals

section Invertibility

/-- Over any division ring `R` (including `ℝ` and `ℍ[ℝ]`), a dual number `q : R[ε]` is a unit if
and only if `q` is appreciable. -/
theorem isUnit_iff_isAppreciable {R : Type*} [DivisionRing R] (q : R[ε]) :
    IsUnit q ↔ IsAppreciable q := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, isAppreciable_iff]

/-- Over any division ring `R`, an infinitesimal element of `R[ε]` is never invertible. -/
theorem not_isUnit_of_isInfinitesimal {R : Type*} [DivisionRing R] {q : R[ε]}
    (hq : IsInfinitesimal q) : ¬ IsUnit q := by
  rw [isUnit_iff_isAppreciable, not_isAppreciable_iff_isInfinitesimal]
  exact hq

/-- Right-inverse cancellation `q * q⁻¹ = 1` for appreciable elements over a division ring `R`. -/
theorem mul_inv_cancel_of_isAppreciable {R : Type*} [DivisionRing R] {q : R[ε]}
    (hq : IsAppreciable q) : q * q⁻¹ = 1 :=
  TrivSqZeroExt.mul_inv_cancel hq

/-- Left-inverse cancellation `q⁻¹ * q = 1` for appreciable elements over a division ring `R`. -/
theorem inv_mul_cancel_of_isAppreciable {R : Type*} [DivisionRing R] {q : R[ε]}
    (hq : IsAppreciable q) : q⁻¹ * q = 1 :=
  TrivSqZeroExt.inv_mul_cancel hq

/-- Explicit inverse formula `q⁻¹ = inl q.fst⁻¹ - inr (q.fst⁻¹ * q.snd * q.fst⁻¹)` for any
appreciable element `q : R[ε]` over a division ring `R`. -/
theorem inv_eq_of_isAppreciable {R : Type*} [DivisionRing R] {q : R[ε]}
    (hq : IsAppreciable q) :
    q⁻¹ = inl q.fst⁻¹ - inr (q.fst⁻¹ * q.snd * q.fst⁻¹) := by
  refine left_inv_eq_right_inv (inv_mul_cancel_of_isAppreciable hq) ?_
  ext
  · simp [mul_inv_cancel₀ hq]
  · simp only [DualNumber.snd_mul, fst_sub, fst_inl, fst_inr, sub_zero, snd_sub, snd_inl,
      snd_inr, zero_sub, mul_neg, snd_one]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hq, one_mul, neg_add_cancel]

end Invertibility

section Sqrt

/-- A dual number `q : ℝ[ε]` is strictly positive and appreciable if and only if `0 < q.fst`. -/
theorem pos_and_isAppreciable_iff_fst_pos {q : ℝ[ε]} :
    0 < q ∧ IsAppreciable q ↔ 0 < q.fst := by
  rw [zero_lt_iff, isAppreciable_iff]
  exact ⟨fun ⟨h, ha⟩ ↦ h.resolve_right fun h0 ↦ ha h0.1, fun h ↦ ⟨Or.inl h, h.ne'⟩⟩

/-- A dual number `q : ℝ[ε]` is nonnegative and appreciable if and only if `0 < q.fst`. -/
theorem nonneg_and_isAppreciable_iff_fst_pos {q : ℝ[ε]} :
    0 ≤ q ∧ IsAppreciable q ↔ 0 < q.fst := by
  rw [zero_le_iff, isAppreciable_iff]
  exact ⟨fun ⟨h, ha⟩ ↦ h.resolve_right fun h0 ↦ ha h0.1, fun h ↦ ⟨Or.inl h, h.ne'⟩⟩

/-- Square root on `ℝ[ε]`: for `0 < q.fst`, `sqrt q = inl (√q.fst) + inr (q.snd / (2 * √q.fst))`;
otherwise `sqrt q = 0` (matching `sqrt 0 = 0` at the origin, while nonzero infinitesimals and
negative dual numbers have no square root in `ℝ[ε]`). -/
noncomputable def sqrt (q : ℝ[ε]) : ℝ[ε] :=
  if 0 < q.fst then inl (√q.fst) + inr (q.snd / (2 * √q.fst)) else 0

/-- Definitional unfolding of `sqrt`. -/
theorem sqrt_def (q : ℝ[ε]) :
    sqrt q = if 0 < q.fst then inl (√q.fst) + inr (q.snd / (2 * √q.fst)) else 0 :=
  rfl

/-- Explicit formula for `sqrt q` when `0 < q.fst`. -/
theorem sqrt_of_fst_pos {q : ℝ[ε]} (hq : 0 < q.fst) :
    sqrt q = inl (√q.fst) + inr (q.snd / (2 * √q.fst)) :=
  ite_eq_left hq

/-- Explicit formula for `sqrt q` when `q` is strictly positive and appreciable. -/
theorem sqrt_eq_of_pos_of_isAppreciable {q : ℝ[ε]} (hq : 0 < q) (ha : IsAppreciable q) :
    sqrt q = inl (√q.fst) + inr (q.snd / (2 * √q.fst)) :=
  sqrt_of_fst_pos (pos_and_isAppreciable_iff_fst_pos.mp ⟨hq, ha⟩)

@[simp, grind =]
theorem sqrt_zero : sqrt 0 = 0 := by
  simp [sqrt_def]

/-- When `0 ≤ q.fst`, the standard coordinate of `sqrt q` equals `√q.fst`. -/
theorem fst_sqrt {q : ℝ[ε]} (hq : 0 ≤ q.fst) : (sqrt q).fst = √q.fst := by
  rcases hq.lt_or_eq with hpos | heq
  · simp [sqrt_of_fst_pos hpos]
  · rw [sqrt_def, ← heq, ite_eq_right (lt_irrefl 0), fst_zero, Real.sqrt_zero]

/-- `sqrt q` is nonnegative for every `q : ℝ[ε]`. -/
theorem sqrt_nonneg (q : ℝ[ε]) : 0 ≤ sqrt q := by
  rw [sqrt_def]
  split_ifs with hpos
  · exact Or.inl (by simpa using Real.sqrt_pos.mpr hpos)
  · exact le_rfl

/-- `sqrt q` belongs to `nonnegCone ℝ` for every `q : ℝ[ε]`. -/
theorem sqrt_mem_nonnegCone (q : ℝ[ε]) : sqrt q ∈ nonnegCone ℝ :=
  sqrt_nonneg q

/-- If `q : ℝ[ε]` is strictly positive and appreciable, then `0 < sqrt q`. -/
theorem sqrt_pos_of_pos_of_isAppreciable {q : ℝ[ε]} (hq : 0 < q) (ha : IsAppreciable q) :
    0 < sqrt q := by
  have hfst : 0 < q.fst := pos_and_isAppreciable_iff_fst_pos.mp ⟨hq, ha⟩
  rw [sqrt_of_fst_pos hfst]
  exact Or.inl (by simpa using Real.sqrt_pos.mpr hfst)

/-- If `q : ℝ[ε]` is strictly positive and appreciable, then `sqrt q` is appreciable. -/
theorem isAppreciable_sqrt_of_pos_of_isAppreciable {q : ℝ[ε]} (hq : 0 < q) (ha : IsAppreciable q) :
    IsAppreciable (sqrt q) := by
  have hfst : 0 < q.fst := pos_and_isAppreciable_iff_fst_pos.mp ⟨hq, ha⟩
  rw [sqrt_of_fst_pos hfst, isAppreciable_iff]
  simpa using (Real.sqrt_pos.mpr hfst).ne'

/-- Squaring `sqrt q` recovers `q` whenever `q` is nonnegative and appreciable. -/
theorem sq_sqrt_of_nonneg_of_isAppreciable {q : ℝ[ε]} (hq : 0 ≤ q) (ha : IsAppreciable q) :
    sqrt q ^ 2 = q := by
  have hfst : 0 < q.fst := nonneg_and_isAppreciable_iff_fst_pos.mp ⟨hq, ha⟩
  have hsqrt_ne : √q.fst ≠ 0 := (Real.sqrt_pos.mpr hfst).ne'
  rw [sqrt_of_fst_pos hfst]
  ext
  · simp [sq, Real.mul_self_sqrt hfst.le]
  · simp only [sq, DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl,
      snd_inr, zero_add]
    field_simp
    ring

/-- Squaring `sqrt q` recovers `q` whenever `q = 0` or `0 < q.fst`. -/
theorem sq_sqrt_of_eq_zero_or_fst_pos {q : ℝ[ε]} (hq : q = 0 ∨ 0 < q.fst) :
    sqrt q ^ 2 = q := by
  rcases hq with rfl | hpos
  · simp
  · exact sq_sqrt_of_nonneg_of_isAppreciable (Or.inl hpos) hpos.ne'

/-- For any nonnegative appreciable dual number `u : ℝ[ε]`, `sqrt (u ^ 2) = u`. -/
theorem sqrt_sq_of_nonneg_of_isAppreciable {u : ℝ[ε]} (hu : 0 ≤ u) (ha : IsAppreciable u) :
    sqrt (u ^ 2) = u := by
  have hufst : 0 < u.fst := nonneg_and_isAppreciable_iff_fst_pos.mp ⟨hu, ha⟩
  have hsq_pos : 0 < (u ^ 2).fst := by
    rw [fst_pow]
    exact sq_pos_of_pos hufst
  rw [sqrt_of_fst_pos hsq_pos]
  ext
  · simp [Real.sqrt_sq hufst.le]
  · rw [fst_pow, Real.sqrt_sq hufst.le]
    simp only [sq, DualNumber.snd_mul, snd_add, snd_inl, snd_inr, zero_add]
    have hu_ne : u.fst ≠ 0 := hufst.ne'
    field_simp
    ring

/-- Uniqueness of nonnegative square roots for appreciable positive dual numbers: when `0 ≤ u` and
`0 < q.fst`, `u ^ 2 = q` holds if and only if `u = sqrt q`. -/
theorem sq_eq_iff_eq_sqrt {u q : ℝ[ε]} (hu : 0 ≤ u) (hq : 0 < q.fst) :
    u ^ 2 = q ↔ u = sqrt q := by
  constructor
  · rintro rfl
    have hua : IsAppreciable u := by
      rw [isAppreciable_iff]
      intro h0
      rw [fst_pow, h0, zero_pow two_ne_zero] at hq
      exact lt_irrefl 0 hq
    exact (sqrt_sq_of_nonneg_of_isAppreciable hu hua).symm
  · rintro rfl
    exact sq_sqrt_of_eq_zero_or_fst_pos (Or.inr hq)

/-- Sharpness of `0 < q.fst` in `sq_eq_iff_eq_sqrt`: at `q = 0`, the nonnegative dual number `ε`
satisfies `0 ≤ ε` and `ε ^ 2 = 0`, yet `ε ≠ sqrt 0`. -/
theorem eps_nonneg_and_eps_sq_eq_zero_and_eps_ne_sqrt_zero :
    (0 : ℝ[ε]) ≤ ε ∧ (ε : ℝ[ε]) ^ 2 = 0 ∧ (ε : ℝ[ε]) ≠ sqrt 0 := by
  refine ⟨eps_pos.le, eps_pow_two, ?_⟩
  rw [sqrt_zero]
  exact eps_ne_zero

/-- No nonzero infinitesimal dual number `inr b` (`b ≠ 0`) admits a square root in `ℝ[ε]`. -/
theorem not_exists_sq_eq_inr {b : ℝ} (hb : b ≠ 0) : ¬ ∃ u : ℝ[ε], u ^ 2 = inr b := by
  rintro ⟨u, hu⟩
  have hfst : u.fst = 0 :=
    sq_eq_zero_iff.mp (by simpa only [fst_pow, fst_inr] using congrArg fst hu)
  have hsnd : b = 0 := by
    have h := congrArg snd hu
    simpa [sq, hfst] using h.symm
  exact hb hsnd

end Sqrt

/-! ### 5. Dual absolute value function, dual distance, and intermediate value failure -/

section Abs

/-- Agreement of the lattice-group absolute value `|q| = q ⊔ -q` on `ℝ[ε]` with the piecewise
`Real.sign` formula: if `q.fst ≠ 0`, `|q| = inl |q.fst| + inr (Real.sign q.fst * q.snd)`;
otherwise `|q| = inr |q.snd|`. -/
theorem abs_eq_ite (q : ℝ[ε]) :
    |q| = if q.fst ≠ 0 then inl |q.fst| + inr (Real.sign q.fst * q.snd) else inr |q.snd| := by
  rcases lt_trichotomy q.fst 0 with hneg | hzero | hpos
  · have hq_neg : q < 0 := Or.inl hneg
    rw [ite_eq_left hneg.ne, abs_of_neg hq_neg, abs_of_neg hneg, Real.sign_of_neg hneg]
    ext <;> simp
  · have hq_eq : q = inr q.snd := eq_inr_snd_of_isInfinitesimal hzero
    rw [ite_eq_right (not_not.mpr hzero), hq_eq, snd_inr]
    rcases le_total 0 q.snd with hsnd | hsnd
    · have h0 : (0 : ℝ[ε]) ≤ inr q.snd := zero_le_iff.mpr (Or.inr ⟨rfl, hsnd⟩)
      rw [abs_of_nonneg h0, abs_of_nonneg hsnd]
    · have h0 : (inr q.snd : ℝ[ε]) ≤ 0 := by
        rw [← inr_zero]
        exact inr_le_inr_iff.mpr hsnd
      rw [abs_of_nonpos h0, abs_of_nonpos hsnd, inr_neg]
  · have hq_pos : 0 < q := Or.inl hpos
    rw [ite_eq_left hpos.ne', abs_of_pos hq_pos, abs_of_pos hpos, Real.sign_of_pos hpos]
    ext <;> simp

@[simp, grind =]
theorem fst_abs (q : ℝ[ε]) : |q|.fst = |q.fst| := by
  rw [abs_eq_ite]
  split_ifs with h
  · simp
  · push Not at h
    simp [h]

/-- Infinitesimal coordinate of `|q|` when `q : ℝ[ε]` is appreciable. -/
theorem snd_abs_of_isAppreciable {q : ℝ[ε]} (hq : IsAppreciable q) :
    |q|.snd = Real.sign q.fst * q.snd := by
  rw [abs_eq_ite, ite_eq_left (isAppreciable_iff.mp hq)]
  simp

/-- Infinitesimal coordinate of `|q|` when `q : ℝ[ε]` is infinitesimal. -/
theorem snd_abs_of_isInfinitesimal {q : ℝ[ε]} (hq : IsInfinitesimal q) :
    |q|.snd = |q.snd| := by
  rw [abs_eq_ite, ite_eq_right (not_not.mpr (isInfinitesimal_iff.mp hq))]
  simp

@[simp, grind =]
theorem abs_inl (r : ℝ) : |(inl r : ℝ[ε])| = inl |r| := by
  rw [abs_eq_ite]
  split_ifs with hr
  · simp
  · have hr0 : r = 0 := not_ne_iff.mp hr
    simp [hr0]

/-- Evaluating `|·|` on an infinitesimal dual number `inr b` produces `inr |b|`. -/
@[grind =]
theorem abs_inr (b : ℝ) : |(inr b : ℝ[ε])| = inr |b| := by
  rw [abs_eq_ite, fst_inr, ite_eq_right (not_not.mpr rfl), snd_inr]

@[simp, grind =]
theorem abs_smul_eps (b : ℝ) : |(b • ε : ℝ[ε])| = |b| • ε := by
  rw [← inr_eq_smul_eps, ← inr_eq_smul_eps, abs_inr]

@[simp, grind =]
theorem abs_eps : |(ε : ℝ[ε])| = ε :=
  abs_of_pos eps_pos

@[simp, grind =]
theorem isAppreciable_abs_iff (q : ℝ[ε]) : IsAppreciable |q| ↔ IsAppreciable q := by
  simp [isAppreciable_iff]

/-- Nonnegativity `0 ≤ |q|` of the dual absolute value for every `q : ℝ[ε]`. -/
theorem abs_nonneg_dual (q : ℝ[ε]) : 0 ≤ |q| :=
  abs_nonneg q

/-- The dual absolute value maps `ℝ[ε]` into `nonnegCone ℝ`. -/
theorem abs_mem_nonnegCone (q : ℝ[ε]) : |q| ∈ nonnegCone ℝ :=
  abs_nonneg q

/-- Definiteness of the dual absolute value: `|q| = 0` if and only if `q = 0`. -/
theorem abs_eq_zero_iff_dual (q : ℝ[ε]) : |q| = 0 ↔ q = 0 :=
  abs_eq_zero

/-- For `0 ≤ q` in `ℝ[ε]`, `|q| = q`. -/
theorem abs_eq_self_of_nonneg_dual {q : ℝ[ε]} (hq : 0 ≤ q) : |q| = q :=
  abs_of_nonneg hq

/-- For `q < 0` in `ℝ[ε]`, `q < |q|`. -/
theorem lt_abs_of_neg_dual {q : ℝ[ε]} (hq : q < 0) : q < |q| := by
  rw [abs_of_neg hq]
  exact hq.trans (neg_pos.mpr hq)

/-- Whenever `q : ℝ[ε]` is appreciable, `|q| = sqrt (q ^ 2)`. -/
theorem abs_eq_sqrt_sq_of_isAppreciable {q : ℝ[ε]} (hq : IsAppreciable q) :
    |q| = sqrt (q ^ 2) := by
  have hsq_pos : 0 < (q ^ 2).fst := by
    rw [fst_pow]
    exact sq_pos_of_ne_zero hq
  rw [abs_eq_ite, ite_eq_left (isAppreciable_iff.mp hq), sqrt_of_fst_pos hsq_pos]
  ext
  · simp [Real.sqrt_sq_eq_abs]
  · rw [fst_pow, Real.sqrt_sq_eq_abs]
    simp only [snd_add, snd_inl, snd_inr, zero_add, sq, DualNumber.snd_mul]
    rcases lt_or_gt_of_ne hq with hneg | hpos
    · have habs : |q.fst| = -q.fst := abs_of_neg hneg
      have hne : q.fst ≠ 0 := hneg.ne
      rw [Real.sign_of_neg hneg, habs]
      field_simp
      ring
    · have habs : |q.fst| = q.fst := abs_of_pos hpos
      have hne : q.fst ≠ 0 := hpos.ne'
      rw [Real.sign_of_pos hpos, habs]
      field_simp
      ring

/-- Sharpness of the appreciable hypothesis in `abs_eq_sqrt_sq_of_isAppreciable`:
`|ε| = ε ≠ 0 = sqrt (ε ^ 2)`. -/
theorem abs_eps_ne_sqrt_eps_sq : |(ε : ℝ[ε])| ≠ sqrt ((ε : ℝ[ε]) ^ 2) := by
  rw [abs_eps, eps_pow_two, sqrt_zero]
  exact eps_ne_zero

/-- Multiplicativity `|p * q| = |p| * |q|` of the dual absolute value on `ℝ[ε]`. -/
@[simp, grind =]
theorem abs_mul_dual (p q : ℝ[ε]) : |p * q| = |p| * |q| := by
  rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg (mul_nonneg_dual hp hq), abs_of_nonneg hp, abs_of_nonneg hq]
  · have hq' : 0 ≤ -q := neg_nonneg.mpr hq
    rw [← abs_neg (p * q), ← mul_neg, abs_of_nonneg (mul_nonneg_dual hp hq'),
      abs_of_nonneg hp, ← abs_neg q, abs_of_nonneg hq']
  · have hp' : 0 ≤ -p := neg_nonneg.mpr hp
    rw [← abs_neg (p * q), ← neg_mul, abs_of_nonneg (mul_nonneg_dual hp' hq),
      ← abs_neg p, abs_of_nonneg hp', abs_of_nonneg hq]
  · have hp' : 0 ≤ -p := neg_nonneg.mpr hp
    have hq' : 0 ≤ -q := neg_nonneg.mpr hq
    rw [← neg_mul_neg p q, abs_of_nonneg (mul_nonneg_dual hp' hq'),
      ← abs_neg p, abs_of_nonneg hp', ← abs_neg q, abs_of_nonneg hq']

/-- Subadditivity `|p + q| ≤ |p| + |q|` of the dual absolute value on `ℝ[ε]`. -/
theorem abs_add_le_dual (p q : ℝ[ε]) : |p + q| ≤ |p| + |q| :=
  abs_add_le p q

/-- Triangle inequality `|p - q| ≤ |p - r| + |r - q|` for the dual distance on `ℝ[ε]`. -/
theorem abs_sub_le_dual (p r q : ℝ[ε]) : |p - q| ≤ |p - r| + |r - q| :=
  abs_sub_le p r q

/-- Failure of the intermediate value property for the polynomial dual function
`x ↦ x ^ 2 - ε` on `Set.Icc (0 : ℝ[ε]) 1`: at `0` it evaluates to `-ε < 0`, at `1` it evaluates
to `1 - ε > 0`, yet no `x ∈ Set.Icc (0 : ℝ[ε]) 1` satisfies `x ^ 2 - ε = 0`. -/
theorem ivp_counterexample_sq_sub_eps :
    ((0 : ℝ[ε]) ^ 2 - ε = -ε) ∧
      ((0 : ℝ[ε]) ^ 2 - ε < 0) ∧
      ((1 : ℝ[ε]) ^ 2 - ε = 1 - ε) ∧
      (0 < (1 : ℝ[ε]) ^ 2 - ε) ∧
      ¬ ∃ x ∈ Set.Icc (0 : ℝ[ε]) 1, x ^ 2 - ε = 0 := by
  refine ⟨by simp, ?_, by simp, ?_, ?_⟩
  · simpa using neg_lt_zero.mpr (eps_pos (R := ℝ))
  · simp only [one_pow]
    exact Or.inl (by simp)
  · rintro ⟨x, _, hx⟩
    exact not_exists_sq_eq_inr (one_ne_zero : (1 : ℝ) ≠ 0) ⟨x, sub_eq_zero.mp hx⟩

end Abs

end Papers.arxiv_2111_04491
