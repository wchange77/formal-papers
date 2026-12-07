module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Berman, Jacob Ginesin, Marco Pacini,
   Robin Walters, "On Uncertainty Calibration for Equivariant Functions", arXiv:2510.21691 (v4),
   https://arxiv.org/abs/2510.21691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2510_21691.ClassificationLowerBounds
public import Papers.arxiv_2510_21691.DiscreteClassificationBounds

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Circle Reflection, Rotation, and 12-Class Sharpness Calibration Examples

This module formalizes the circle classification examples from Sections 4.2, 4.4, and 4.5
of Edward Berman, Jacob Ginesin, Marco Pacini, and Robin Walters, *On Uncertainty Calibration for
Equivariant Functions* (`arXiv:2510.21691v4`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.21691».C2Reflect`, `Papers.«arxiv-2510.21691».CircleRot`,
  `Papers.«arxiv-2510.21691».Circle20`, `Papers.«arxiv-2510.21691».circle20Label`,
  `Papers.«arxiv-2510.21691».circle20Prob`,
  `Papers.«arxiv-2510.21691».circle20_reflect_twoFiber_bounds`,
  `Papers.«arxiv-2510.21691».circle20_reflect_oneFiber_bounds`: `20`-point unit-circle dataset
  under `C₂` reflection across the `x`-axis (`Example 2`, `ex:reflect`, `fig:circle` panels (a)
  and (b)): two-fiber minimum dissent `1 / 10` with `ece ≤ 9 / 10` (attaining right/left fiber
  accuracies `9 / 10` and `1 / 2`), and single-fiber dissent `3 / 10` with `errCls ≥ 3 / 10` and
  `ece ≤ 7 / 10`.
* `Papers.«arxiv-2510.21691».circle20_rotate_bounds`: same `20`-point dataset under discrete and
  ambient `S¹` rotation invariance (`Example 3`, `ex:rotate`, `fig:circle` panel (c)): constant
  prediction, single-orbit dissent `3 / 10`, `errCls ≥ 3 / 10` (with equality iff predicting blue),
  and `ece ≤ 7 / 10`.
* `Papers.«arxiv-2510.21691».Circle12`, `Papers.«arxiv-2510.21691».circle12Label`,
  `Papers.«arxiv-2510.21691».circle12Prob`,
  `Papers.«arxiv-2510.21691».circle12_rotate_calibration_bounds`: `12`-class rotation-invariant
  broken-clock sharpness example on `S¹` (`Example 4`, `main.tex:625-627`), giving exact accuracy
  `1 / 12`, classification error `11 / 12` (refuting the `1 / 12` phrasing), sharp equality
  in `prop:cls_acc_up`, and Theorem 2 (`thm:ece_lb`) ECE lower bound with exact `ece = |1/12 - p₀|`.

## Source correspondence

* Section 4.2 / Section 4.4, Example 2 (`ex:reflect`, `fig:circle` (a)–(b), `main.tex:573-579`):
  `C2Reflect`, `Circle20`, `circle20Label`, `circle20_reflect_twoFiber_bounds`,
  `circle20_reflect_oneFiber_bounds`.
* Section 4.2 / Section 4.4, Example 3 (`ex:rotate`, `fig:circle` (c), `main.tex:584-586`):
  `CircleRot`, `circle20_rotate_bounds`.
* Section 4.5, Example 5 (`main.tex:625-627`): `Circle12`, `circle12Label`,
  `circle12_rotate_calibration_bounds`.
-/

public section

namespace Papers.arxiv_2510_21691

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Real

/-! ### Symmetry groups and 20-point circle geometry (Examples 2 & 3, `fig:circle`) -/

section CircleSymmetries

/-- Two-element reflection group `C₂` acting on `S¹` across the `x`-axis (`z ↦ z⁻¹`). -/
inductive C2Reflect : Type
  | id
  | reflect
  deriving DecidableEq

instance : Fintype C2Reflect :=
  Fintype.ofEquiv Bool
    ⟨fun b ↦ if b then .id else .reflect,
     fun c ↦ match c with | .id => true | .reflect => false,
     fun b ↦ by cases b <;> rfl,
     fun c ↦ by cases c <;> rfl⟩

instance : Group C2Reflect where
  one := .id
  mul a b := match a, b with
    | .id, b => b
    | .reflect, .id => .reflect
    | .reflect, .reflect => .id
  inv a := a
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

instance : MeasurableSpace C2Reflect := ⊤
instance : DiscreteMeasurableSpace C2Reflect := ⟨fun _ ↦ trivial⟩

/-- Finite cyclic rotation group `C_n` indexed by `ZMod n` acting on `S¹` via `ZMod.toCircle`. -/
@[ext]
structure CircleRot (n : ℕ) : Type where
  /-- Cyclic group element index in `ZMod n`. -/
  idx : ZMod n
  deriving DecidableEq

instance (n : ℕ) [NeZero n] : Fintype (CircleRot n) :=
  Fintype.ofEquiv (ZMod n) ⟨CircleRot.mk, CircleRot.idx, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

instance (n : ℕ) : Group (CircleRot n) where
  one := ⟨0⟩
  mul a b := ⟨a.idx + b.idx⟩
  inv a := ⟨-a.idx⟩
  mul_assoc a b c := by ext; exact add_assoc _ _ _
  one_mul a := by ext; exact zero_add _
  mul_one a := by ext; exact add_zero _
  inv_mul_cancel a := by ext; exact neg_add_cancel _

instance (n : ℕ) : MeasurableSpace (CircleRot n) := ⊤
instance (n : ℕ) : DiscreteMeasurableSpace (CircleRot n) := ⟨fun _ ↦ trivial⟩

private lemma c2Reflect_eq (g : C2Reflect) : g = 1 ∨ g = C2Reflect.reflect := by
  cases g
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Angle `θ_k = (2k + 1) π / 20` on `S¹` for `k : ZMod 20`. -/
noncomputable def circle20Angle (k : ZMod 20) : ℝ :=
  (2 * (k.val : ℝ) + 1) * Real.pi / 20

/-- The `k`-th sample point `exp((2k + 1) π i / 20)` on the unit circle `Circle` (`k : ZMod 20`). -/
noncomputable def circle20Point (k : ZMod 20) : Circle :=
  Circle.exp (circle20Angle k)

private lemma circle20Point_eq (k : ZMod 20) :
    circle20Point k = Circle.exp (Real.pi / 20) * ZMod.toCircle k := by
  rw [circle20Point, circle20Angle, ZMod.toCircle_eq_circleExp, ← Circle.exp_add]
  congr 1
  simp only [Nat.cast_ofNat]
  ring

private lemma circle20Point_injective : Function.Injective circle20Point := fun a b hab ↦ by
  rw [circle20Point_eq, circle20Point_eq] at hab
  exact ZMod.injective_toCircle (mul_left_cancel hab)

/-- Complex conjugation / `x`-axis reflection `z ↦ z⁻¹` maps `circle20Point k` to
`circle20Point (-1 - k)`. -/
theorem circle20Point_inv (k : ZMod 20) : (circle20Point k)⁻¹ = circle20Point (-1 - k) := by
  rw [circle20Point_eq, circle20Point_eq, mul_inv,
    sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, ← mul_assoc]
  congr 1
  · rw [ZMod.toCircle_eq_circleExp (1 : ZMod 20), show (1 : ZMod 20).val = 1 by decide,
      ← Circle.exp_neg, ← Circle.exp_neg, ← Circle.exp_add]
    congr 1
    simp only [Nat.cast_one, Nat.cast_ofNat]
    ring
  · exact (AddChar.map_neg_eq_inv _ _).symm

/-- Multiplication by the `20`-th root of unity `ZMod.toCircle j` shifts `circle20Point k` to
`circle20Point (j + k)`. -/
theorem toCircle_mul_circle20Point (j k : ZMod 20) :
    ZMod.toCircle j * circle20Point k = circle20Point (j + k) := by
  rw [circle20Point_eq, circle20Point_eq, AddChar.map_add_eq_mul, mul_left_comm]

/-- Horizontal sign characterization on `circle20Point k`: `0 < (circle20Point k : ℂ).re` holds
if and only if `k.val < 5 ∨ 15 ≤ k.val`. -/
theorem circle20Point_re_pos_iff (k : ZMod 20) :
    0 < ((circle20Point k : Circle) : ℂ).re ↔ k.val < 5 ∨ 15 ≤ k.val := by
  have hre : ((circle20Point k : Circle) : ℂ).re = Real.cos (circle20Angle k) := by
    rw [circle20Point, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hpi := Real.pi_pos
  have hk20 : (k.val : ℝ) < 20 := by exact_mod_cast k.val_lt
  rw [hre]
  by_cases h5 : k.val < 5
  · have h5r : (k.val : ℝ) ≤ 4 := by exact_mod_cast Nat.le_pred_of_lt h5
    have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    have hcos : 0 < Real.cos (circle20Angle k) := Real.cos_pos_of_mem_Ioo
      ⟨by dsimp only [circle20Angle]; nlinarith, by dsimp only [circle20Angle]; nlinarith⟩
    exact ⟨fun _ ↦ Or.inl h5, fun _ ↦ hcos⟩
  · by_cases h15 : 15 ≤ k.val
    · have h15r : (15 : ℝ) ≤ k.val := by exact_mod_cast h15
      have h19r : (k.val : ℝ) ≤ 19 := by
        exact_mod_cast Nat.le_pred_of_lt k.val_lt
      have hcos : 0 < Real.cos (circle20Angle k - 2 * Real.pi) := Real.cos_pos_of_mem_Ioo
        ⟨by dsimp only [circle20Angle]; nlinarith, by dsimp only [circle20Angle]; nlinarith⟩
      rw [Real.cos_sub_two_pi] at hcos
      exact ⟨fun _ ↦ Or.inr h15, fun _ ↦ hcos⟩
    · have h5r : (5 : ℝ) ≤ k.val := by exact_mod_cast Nat.le_of_not_lt h5
      have h14r : (k.val : ℝ) ≤ 14 := by exact_mod_cast Nat.le_pred_of_lt (Nat.lt_of_not_le h15)
      have hcos : 0 < Real.cos (circle20Angle k - Real.pi) := Real.cos_pos_of_mem_Ioo
        ⟨by dsimp only [circle20Angle]; nlinarith, by dsimp only [circle20Angle]; nlinarith⟩
      rw [Real.cos_sub_pi] at hcos
      constructor
      · intro hpos; exfalso; linarith
      · rintro (h | h) <;> contradiction

/-- Left-half characterization on `circle20Point k`: `(circle20Point k : ℂ).re < 0` holds if and
only if `5 ≤ k.val ∧ k.val < 15`. -/
theorem circle20Point_re_neg_iff (k : ZMod 20) :
    ((circle20Point k : Circle) : ℂ).re < 0 ↔ 5 ≤ k.val ∧ k.val < 15 := by
  have hre : ((circle20Point k : Circle) : ℂ).re = Real.cos (circle20Angle k) := by
    rw [circle20Point, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hpi := Real.pi_pos
  by_cases h5 : k.val < 5
  · have hpos := (circle20Point_re_pos_iff k).2 (Or.inl h5)
    exact ⟨fun h ↦ absurd (hpos.trans h) (lt_irrefl _), fun h ↦ absurd h.1 (not_le.2 h5)⟩
  · by_cases h15 : 15 ≤ k.val
    · have hpos := (circle20Point_re_pos_iff k).2 (Or.inr h15)
      exact ⟨fun h ↦ absurd (hpos.trans h) (lt_irrefl _), fun h ↦ absurd h15 (not_le.2 h.2)⟩
    · have h5r : (5 : ℝ) ≤ k.val := by exact_mod_cast Nat.le_of_not_lt h5
      have h14r : (k.val : ℝ) ≤ 14 := by exact_mod_cast Nat.le_pred_of_lt (Nat.lt_of_not_le h15)
      have hcos : 0 < Real.cos (circle20Angle k - Real.pi) := Real.cos_pos_of_mem_Ioo
        ⟨by dsimp only [circle20Angle]; nlinarith, by dsimp only [circle20Angle]; nlinarith⟩
      rw [Real.cos_sub_pi] at hcos
      rw [hre]
      exact ⟨fun _ ↦ ⟨Nat.le_of_not_lt h5, Nat.lt_of_not_le h15⟩, fun _ ↦ by linarith⟩

/-- The `20`-point finite dataset on the unit circle `Circle` from `fig:circle`. -/
@[ext]
structure Circle20 : Type where
  /-- Ambient unit-circle point `val : Circle`. -/
  val : Circle
  /-- Membership witness in the `20`-point discrete circle sample. -/
  mem : val ∈ Set.range circle20Point

/-- Equivalence between `ZMod 20` and `Circle20`. -/
noncomputable def circle20Equiv : ZMod 20 ≃ Circle20 where
  toFun k := ⟨circle20Point k, ⟨k, rfl⟩⟩
  invFun z := Classical.choose z.mem
  left_inv k := circle20Point_injective
    (Classical.choose_spec (⟨circle20Point k, ⟨k, rfl⟩⟩ : Circle20).mem)
  right_inv z := Circle20.ext (Classical.choose_spec z.mem)

@[simp]
lemma circle20Equiv_val (k : ZMod 20) : (circle20Equiv k).val = circle20Point k := by rfl

lemma circle20Equiv_symm_eq_iff (z : Circle20) (k : ZMod 20) :
    circle20Equiv.symm z = k ↔ z = circle20Equiv k :=
  circle20Equiv.symm_apply_eq

noncomputable instance : DecidableEq Circle20 := fun a b ↦
  decidable_of_iff (circle20Equiv.symm a = circle20Equiv.symm b)
    circle20Equiv.symm.injective.eq_iff

noncomputable instance : Fintype Circle20 := Fintype.ofEquiv (ZMod 20) circle20Equiv

instance : MeasurableSpace Circle20 := ⊤
instance : DiscreteMeasurableSpace Circle20 := ⟨fun _ ↦ trivial⟩

noncomputable instance : MulAction C2Reflect Circle20 where
  smul g z := match g with
    | .id => z
    | .reflect => ⟨z.val⁻¹, by
        obtain ⟨k, hk⟩ := z.mem
        exact ⟨-1 - k, by rw [← circle20Point_inv, hk]⟩⟩
  one_smul z := rfl
  mul_smul g₁ g₂ z := by
    cases g₁ <;> cases g₂
    · rfl
    · rfl
    · rfl
    · exact Circle20.ext (inv_inv z.val).symm

noncomputable instance : MulAction (CircleRot 20) Circle20 where
  smul g z := ⟨ZMod.toCircle g.idx * z.val, by
    obtain ⟨k, hk⟩ := z.mem
    exact ⟨g.idx + k, by rw [← toCircle_mul_circle20Point, hk]⟩⟩
  one_smul z := Circle20.ext (by change ZMod.toCircle 0 * z.val = z.val; simp)
  mul_smul g₁ g₂ z := Circle20.ext (by
    change ZMod.toCircle (g₁.idx + g₂.idx) * z.val =
      ZMod.toCircle g₁.idx * (ZMod.toCircle g₂.idx * z.val)
    rw [AddChar.map_add_eq_mul, mul_assoc])

private lemma c2Reflect_smul_equiv (k : ZMod 20) :
    C2Reflect.reflect • circle20Equiv k = circle20Equiv (-1 - k) :=
  Circle20.ext (circle20Point_inv k)

private lemma circleRot20_smul_equiv (j k : ZMod 20) :
    (⟨j⟩ : CircleRot 20) • circle20Equiv k = circle20Equiv (j + k) :=
  Circle20.ext (toCircle_mul_circle20Point j k)

/-- Ambient `x`-axis reflection invariance (`H z⁻¹ = H z`) on `Circle` induces
`C2Reflect`-invariance on `Circle20`. -/
theorem isInvariant_c2Reflect_of_circle_inv {β : Type*} (H : Circle → β)
    (hH : ∀ z : Circle, H z⁻¹ = H z) :
    IsInvariant C2Reflect (fun z : Circle20 ↦ H z.val) :=
  isInvariant_iff.2 fun g z ↦ by
    cases g
    · rfl
    · exact hH z.val

/-- Ambient `SO(2)` / `Circle` rotation invariance (`H (u * z) = H z`) induces
`CircleRot 20`-invariance on `Circle20`. -/
theorem isInvariant_circleRot20_of_circle {β : Type*} (H : Circle → β)
    (hH : ∀ u z : Circle, H (u * z) = H z) :
    IsInvariant (CircleRot 20) (fun z : Circle20 ↦ H z.val) :=
  isInvariant_iff.2 fun g z ↦ hH (ZMod.toCircle g.idx) z.val

/-- Ground-truth binary classification labels on `Circle20` matching `fig:circle`:
`true` = Blue (`14` points: Q1 except index `2`, all of Q2, and all of Q4) and
`false` = Orange (`6` points: index `2` in Q1 and all of Q3). -/
noncomputable def circle20Label (z : Circle20) : Bool :=
  decide ((circle20Equiv.symm z).val ≠ 2 ∧
    ((circle20Equiv.symm z).val < 10 ∨ 15 ≤ (circle20Equiv.symm z).val))

/-- Uniform probability mass `1 / 20` on `Circle20`. -/
noncomputable def circle20Prob (_ : Circle20) : ℝ := 1 / 20

@[simp]
lemma circle20Prob_apply (z : Circle20) : circle20Prob z = 1 / 20 := by rfl

/-- The uniform weights `circle20Prob` sum to `1` over `Circle20`. -/
theorem sum_circle20Prob : ∑ z : Circle20, circle20Prob z = 1 := by
  have hcard : Fintype.card Circle20 = 20 := by
    rw [Fintype.card_congr circle20Equiv.symm, ZMod.card]
  simp [circle20Prob, hcard]

private lemma card_circle20_labels :
    (Finset.univ.filter fun k : ZMod 20 ↦ circle20Label (circle20Equiv k) = true).card = 14 ∧
    (Finset.univ.filter fun k : ZMod 20 ↦ circle20Label (circle20Equiv k) = false).card = 6 := by
  simp only [circle20Label, Equiv.symm_apply_apply]
  decide

private lemma finset_inf'_bool (φ : Bool → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty φ = min (φ false) (φ true) := by
  refine le_antisymm ?_ ?_
  · exact le_min (Finset.inf'_le φ (Finset.mem_univ false))
      (Finset.inf'_le φ (Finset.mem_univ true))
  · refine Finset.le_inf' Finset.univ_nonempty _ fun b _ ↦ ?_
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _

private def circle20LabelBool (k : ZMod 20) : Bool :=
  decide (k.val ≠ 2 ∧ (k.val < 10 ∨ 15 ≤ k.val))

private lemma circle20Label_equiv (k : ZMod 20) :
    circle20Label (circle20Equiv k) = circle20LabelBool k := by
  rw [circle20Label, circle20LabelBool, Equiv.symm_apply_apply]

private lemma circle20_pair_case1 :
    ∀ i : Fin 10, i.1 < 5 → i.1 ≠ 2 →
      circle20LabelBool (i.1 : ZMod 20) = true ∧
        circle20LabelBool (-1 - (i.1 : ZMod 20)) = true := by
  decide

private lemma circle20_pair_case2 :
    circle20LabelBool (2 : ZMod 20) = false ∧
      circle20LabelBool (-1 - (2 : ZMod 20)) = true := by
  decide

private lemma circle20_pair_case3 :
    ∀ i : Fin 10, 5 ≤ i.1 →
      circle20LabelBool (i.1 : ZMod 20) = true ∧
        circle20LabelBool (-1 - (i.1 : ZMod 20)) = false := by
  decide

private lemma c2Reflect_half_preserves :
    ∀ i : Fin 10,
      (i.1 < 5 →
        ((i.1 : ZMod 20).val < 5 ∨ 15 ≤ (i.1 : ZMod 20).val) ∧
          ((-1 - (i.1 : ZMod 20)).val < 5 ∨ 15 ≤ (-1 - (i.1 : ZMod 20)).val)) ∧
      (5 ≤ i.1 →
        ¬ ((i.1 : ZMod 20).val < 5 ∨ 15 ≤ (i.1 : ZMod 20).val) ∧
          ¬ ((-1 - (i.1 : ZMod 20)).val < 5 ∨ 15 ≤ (-1 - (i.1 : ZMod 20)).val)) := by
  decide

/-! ### Example 2 (`ex:reflect`, `fig:circle` panels (a)–(b)): reflection-invariant ECE bounds -/

section ReflectionExample

/-- Upper-semicircle explicit fundamental domain `{k.val < 10}` for `C2Reflect` acting on
`Circle20`. -/
def circle20UpperSemis : Set Circle20 :=
  {z : Circle20 | (circle20Equiv.symm z).val < 10}

private lemma circle20UpperSemis_rep (z : Circle20) :
    ∃! y : Circle20, y ∈ circle20UpperSemis ∧ y ∈ MulAction.orbit C2Reflect z := by
  obtain ⟨k, rfl⟩ : ∃ k : ZMod 20, z = circle20Equiv k := ⟨circle20Equiv.symm z, by simp⟩
  have hrefl : (-1 - k).val = 19 - k.val := by
    fin_cases k <;> decide
  by_cases hk10 : k.val < 10
  · refine ⟨circle20Equiv k, ⟨by simpa [circle20UpperSemis] using hk10, ⟨1, rfl⟩⟩, ?_⟩
    rintro y ⟨hyF, g, rfl⟩
    rcases c2Reflect_eq g with rfl | rfl
    · simp
    · dsimp only at hyF ⊢
      rw [c2Reflect_smul_equiv] at hyF ⊢
      exfalso
      change (circle20Equiv.symm (circle20Equiv (-1 - k))).val < 10 at hyF
      rw [Equiv.symm_apply_apply, hrefl] at hyF
      omega
  · refine ⟨circle20Equiv (-1 - k),
      ⟨by change (circle20Equiv.symm _).val < 10; rw [Equiv.symm_apply_apply, hrefl]; omega,
        ⟨.reflect, c2Reflect_smul_equiv k⟩⟩, ?_⟩
    rintro y ⟨hyF, g, rfl⟩
    rcases c2Reflect_eq g with rfl | rfl
    · exfalso
      change (circle20Equiv.symm ((1 : C2Reflect) • circle20Equiv k)).val < 10 at hyF
      rw [one_smul, Equiv.symm_apply_apply] at hyF
      exact hk10 hyF
    · exact c2Reflect_smul_equiv k

private lemma isOrbitDecomposition_c2Reflect_circle20 :
    IsOrbitDecomposition C2Reflect circle20UpperSemis Measure.count
      (Measure.count.restrict circle20UpperSemis) Measure.count (stabilizerInvWeight C2Reflect) :=
  isOrbitDecomposition_fintype_stabilizer circle20UpperSemis_rep

private lemma orbit_c2Reflect_equiv (k : ZMod 20) :
    MulAction.orbit C2Reflect (circle20Equiv k) = {circle20Equiv k, circle20Equiv (-1 - k)} := by
  ext y
  simp only [MulAction.mem_orbit_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, ?_⟩
  · rcases c2Reflect_eq g with rfl | rfl
    · exact Or.inl hg.symm
    · exact Or.inr (by rw [← hg, c2Reflect_smul_equiv])
  · rintro (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨.reflect, c2Reflect_smul_equiv k⟩

private lemma ne_reflect_equiv {k : ZMod 20} :
    circle20Equiv k ≠ circle20Equiv (-1 - k) := by
  intro h
  have hk := congrArg (fun z ↦ (circle20Equiv.symm z).val) h
  simp only [Equiv.symm_apply_apply] at hk
  have : k.val ≠ (-1 - k).val := by fin_cases k <;> decide
  exact this hk

private lemma integral_orbit_c2Reflect_eq (φ : Circle20 → ℝ) (k : ZMod 20) :
    ∫ z, φ z ∂orbitMeasure Measure.count (stabilizerInvWeight C2Reflect) (circle20Equiv k) =
      φ (circle20Equiv k) + φ (circle20Equiv (-1 - k)) := by
  rw [orbitMeasure_stabilizerInvWeight_eq, orbit_c2Reflect_equiv]
  have h1 : ∀ ψ : Circle20 → ℝ,
      ∫ z, ψ z ∂Measure.count.restrict ({circle20Equiv k, circle20Equiv (-1 - k)} : Set Circle20) =
        ψ (circle20Equiv k) + ψ (circle20Equiv (-1 - k)) := fun ψ ↦ by
    rw [← integral_indicator MeasurableSet.of_discrete, integral_count,
      ← Finset.sum_subset
        (Finset.subset_univ ({circle20Equiv k, circle20Equiv (-1 - k)} : Finset Circle20))]
    · rw [Finset.sum_pair ne_reflect_equiv]
      simp [Set.indicator_of_mem]
    · intro z _ hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rw [Set.indicator_of_notMem (by simp [hz.1, hz.2])]
  exact h1 φ

private lemma integral_circle20UpperSemis_eq (g : Circle20 → ℝ) :
    ∫ x in circle20UpperSemis, g x ∂Measure.count.restrict circle20UpperSemis =
      ∑ i : Fin 10, g (circle20Equiv (i.1 : ZMod 20)) := by
  rw [Measure.restrict_restrict MeasurableSet.of_discrete, inter_self,
    ← integral_indicator MeasurableSet.of_discrete, integral_count,
    Fintype.sum_equiv circle20Equiv.symm _
      (fun k : ZMod 20 ↦ circle20UpperSemis.indicator g (circle20Equiv k)) (fun z ↦ by simp)]
  have heq : (∑ k : ZMod 20, circle20UpperSemis.indicator g (circle20Equiv k)) =
      ∑ i : Fin 10, g (circle20Equiv (i.1 : ZMod 20)) := by
    let emb : Fin 10 ↪ ZMod 20 := ⟨fun i ↦ (i.1 : ZMod 20), fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)⟩
    have hsub : Finset.univ.map emb ⊆ (Finset.univ : Finset (ZMod 20)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : circle20Equiv (emb i) ∈ circle20UpperSemis := by
        change (circle20Equiv.symm (circle20Equiv (i.1 : ZMod 20))).val < 10
        rw [Equiv.symm_apply_apply, ZMod.val_natCast]
        omega
      rw [Set.indicator_of_mem hi]
      rfl
    · intro k _ hk
      have hnot : circle20Equiv k ∉ circle20UpperSemis := by
        intro hm
        change (circle20Equiv.symm (circle20Equiv k)).val < 10 at hm
        rw [Equiv.symm_apply_apply] at hm
        apply hk
        rw [Finset.mem_map]
        refine ⟨⟨k.val, hm⟩, Finset.mem_univ _, ?_⟩
        dsimp only [emb]
        exact ZMod.natCast_zmod_val k
      rw [Set.indicator_of_notMem hnot]
  exact heq

private lemma majorityOrbitDissent_c2Reflect_eq (q : Circle20 → ℝ) (k : ZMod 20) :
    majorityOrbitDissent
        (orbitMeasure Measure.count (stabilizerInvWeight C2Reflect)) q circle20Label
        (circle20Equiv k) =
      min (q (circle20Equiv k) * (if circle20Label (circle20Equiv k) = false then 0 else 1) +
            q (circle20Equiv (-1 - k)) *
              (if circle20Label (circle20Equiv (-1 - k)) = false then 0 else 1))
          (q (circle20Equiv k) * (if circle20Label (circle20Equiv k) = true then 0 else 1) +
            q (circle20Equiv (-1 - k)) *
              (if circle20Label (circle20Equiv (-1 - k)) = true then 0 else 1)) := by
  have hbit (b : Bool) (z : Circle20) :
      {w : Circle20 | circle20Label w ≠ b}.indicator (1 : Circle20 → ℝ) z =
        if circle20Label z = b then 0 else 1 := by
    by_cases h : circle20Label z = b <;> simp [h]
  rw [majorityOrbitDissent_def]
  simp only [integral_orbit_c2Reflect_eq, finset_inf'_bool, hbit]

/-- Exact fiberwise calibration bounds for the `20`-point `Circle20` dataset under `C₂` reflection
(`Example 2`, `ex:reflect`, `fig:circle` panel (a)): when the right-half confidence `p₁ ∈ [0, 1]`
and left-half confidence `p₂ ∈ [0, 1]` satisfy `p₁ ≠ p₂`, the two confidence fibers have
integrated majority dissent `1 / 10` (`x > 0`) and `1 / 2` (`x < 0`), yielding minimum dissent
`m = 1 / 10` and `ece μP κ circle20Label h ≤ 9 / 10`; moreover the constant-`true` classifier on
`Circle20` achieves fiber accuracies `9 / 10` on `p₁` and `1 / 2` on `p₂`. -/
theorem circle20_reflect_twoFiber_bounds
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) (hp_ne : p₁ ≠ p₂)
    {h : Circle20 → Bool × ℝ} (hh_inv : IsInvariant C2Reflect h)
    (hhP : ∀ z : Circle20,
      (h z).2 = if 0 < (z.val : ℂ).re then p₁ else p₂) :
    let μX : Measure Circle20 := Measure.count.withDensity fun z ↦ ENNReal.ofReal (circle20Prob z)
    let μP : Measure ℝ := μX.map (Prod.snd ∘ h)
    let κ : ℝ → Measure Circle20 := discreteFiberMeasure circle20Prob (Prod.snd ∘ h)
    discreteFiberMass circle20Prob (Prod.snd ∘ h) p₁ = 1 / 2 ∧
      discreteFiberMass circle20Prob (Prod.snd ∘ h) p₂ = 1 / 2 ∧
      μP = (1 / 2 : ℝ≥0∞) • Measure.dirac p₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₂ ∧
      ∫ x in circle20UpperSemis,
          majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight C2Reflect))
            (discreteFiberDensity circle20Prob (Prod.snd ∘ h) p₁) circle20Label x
          ∂Measure.count.restrict circle20UpperSemis = 1 / 10 ∧
      ∫ x in circle20UpperSemis,
          majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight C2Reflect))
            (discreteFiberDensity circle20Prob (Prod.snd ∘ h) p₂) circle20Label x
          ∂Measure.count.restrict circle20UpperSemis = 1 / 2 ∧
      ece μP κ circle20Label h ≤ 9 / 10 ∧
      fiberAcc (discreteFiberMeasure circle20Prob (fun z ↦ if 0 < (z.val : ℂ).re then p₁ else p₂))
        circle20Label (fun _ ↦ true) p₁ = 9 / 10 ∧
      fiberAcc (discreteFiberMeasure circle20Prob (fun z ↦ if 0 < (z.val : ℂ).re then p₁ else p₂))
        circle20Label (fun _ ↦ true) p₂ = 1 / 2 := by
  intro μX μP κ
  set hP := Prod.snd ∘ h
  have hhP_eq : ∀ z : Circle20, hP z = if 0 < (z.val : ℂ).re then p₁ else p₂ := hhP
  have hhP_equiv : ∀ k : ZMod 20,
      hP (circle20Equiv k) = if k.val < 5 ∨ 15 ≤ k.val then p₁ else p₂ := fun k ↦ by
    rw [hhP_eq, circle20Equiv_val, if_congr (circle20Point_re_pos_iff k) rfl rfl]
  have hmass1 : discreteFiberMass circle20Prob hP p₁ = 1 / 2 := by
    rw [discreteFiberMass_apply, Fintype.sum_equiv circle20Equiv.symm _
      (fun k ↦ ({hP (circle20Equiv k)} : Set ℝ).indicator (fun _ ↦ circle20Prob (circle20Equiv k))
        p₁) (fun z ↦ by simp)]
    have hcongr : ∀ k : ZMod 20, ({hP (circle20Equiv k)} : Set ℝ).indicator
        (fun _ ↦ circle20Prob (circle20Equiv k)) p₁ =
        if k.val < 5 ∨ 15 ≤ k.val then (1 / 20 : ℝ) else 0 := fun k ↦ by
      rw [hhP_equiv k]
      by_cases hk : k.val < 5 ∨ 15 ≤ k.val
      · simp only [hk, ↓reduceIte]
        rw [Set.indicator_of_mem (mem_singleton_iff.2 rfl), circle20Prob_apply]
      · simp only [hk, ↓reduceIte]
        rw [Set.indicator_of_notMem (fun hm ↦ hp_ne (mem_singleton_iff.1 hm))]
    simp_rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun k : ZMod 20 ↦ k.val < 5 ∨ 15 ≤ k.val).card = 10 := by
      decide
    rw [hc]; norm_num
  have hmass2 : discreteFiberMass circle20Prob hP p₂ = 1 / 2 := by
    rw [discreteFiberMass_apply, Fintype.sum_equiv circle20Equiv.symm _
      (fun k ↦ ({hP (circle20Equiv k)} : Set ℝ).indicator (fun _ ↦ circle20Prob (circle20Equiv k))
        p₂) (fun z ↦ by simp)]
    have hcongr : ∀ k : ZMod 20, ({hP (circle20Equiv k)} : Set ℝ).indicator
        (fun _ ↦ circle20Prob (circle20Equiv k)) p₂ =
        if k.val < 5 ∨ 15 ≤ k.val then 0 else (1 / 20 : ℝ) := fun k ↦ by
      rw [hhP_equiv k]
      by_cases hk : k.val < 5 ∨ 15 ≤ k.val
      · simp only [hk, ↓reduceIte]
        rw [Set.indicator_of_notMem (fun hm ↦ hp_ne (mem_singleton_iff.1 hm).symm)]
      · simp only [hk, ↓reduceIte]
        rw [Set.indicator_of_mem (mem_singleton_iff.2 rfl), circle20Prob_apply]
    simp_rw [hcongr]
    have hsum : (∑ k : ZMod 20, if k.val < 5 ∨ 15 ≤ k.val then (0 : ℝ) else 1 / 20) =
        ∑ _k ∈ Finset.univ.filter (fun k : ZMod 20 ↦ ¬ (k.val < 5 ∨ 15 ≤ k.val)), (1 / 20 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.val < 5 ∨ 15 ≤ k.val <;> simp [hk]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun k : ZMod 20 ↦ ¬ (k.val < 5 ∨ 15 ≤ k.val)).card = 10 := by
      decide
    rw [hc]; norm_num
  have hd1 (k : ZMod 20) :
      discreteFiberDensity circle20Prob hP p₁ (circle20Equiv k) =
        if k.val < 5 ∨ 15 ≤ k.val then (1 / 10 : ℝ) else 0 := by
    by_cases hk : k.val < 5 ∨ 15 ≤ k.val
    · rw [discreteFiberDensity_of_eq _ _ (by simp [hhP_equiv, hk]), hmass1, circle20Prob_apply]
      simp only [hk, ↓reduceIte]
      norm_num
    · rw [discreteFiberDensity_of_ne _ _ (by simp [hhP_equiv, hk, hp_ne.symm])]
      simp only [hk, ↓reduceIte]
  have hd2 (k : ZMod 20) :
      discreteFiberDensity circle20Prob hP p₂ (circle20Equiv k) =
        if k.val < 5 ∨ 15 ≤ k.val then 0 else (1 / 10 : ℝ) := by
    by_cases hk : k.val < 5 ∨ 15 ≤ k.val
    · rw [discreteFiberDensity_of_ne _ _ (by simp [hhP_equiv, hk, hp_ne])]
      simp only [hk, ↓reduceIte]
    · rw [discreteFiberDensity_of_eq _ _ (by simp [hhP_equiv, hk]), hmass2, circle20Prob_apply]
      simp only [hk, ↓reduceIte]
      norm_num
  have hμP_eq : μP = (1 / 2 : ℝ≥0∞) • Measure.dirac p₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₂ := by
    ext B hB
    rw [Measure.map_apply Measurable.of_discrete hB, withDensity_apply _ MeasurableSet.of_discrete,
      ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, tsum_fintype,
      Fintype.sum_equiv circle20Equiv.symm _
        (fun k ↦ (hP ⁻¹' B).indicator (fun z ↦ ENNReal.ofReal (circle20Prob z)) (circle20Equiv k))
        (fun z ↦ by dsimp only [hP]; simp)]
    have hsplit : (∑ k : ZMod 20, (hP ⁻¹' B).indicator (fun z ↦ ENNReal.ofReal (circle20Prob z))
        (circle20Equiv k)) =
        (∑ _k ∈ Finset.univ.filter (fun k : ZMod 20 ↦ k.val < 5 ∨ 15 ≤ k.val),
          B.indicator (fun _ ↦ ENNReal.ofReal (1 / 20)) p₁) +
        (∑ _k ∈ Finset.univ.filter (fun k : ZMod 20 ↦ ¬ (k.val < 5 ∨ 15 ≤ k.val)),
          B.indicator (fun _ ↦ ENNReal.ofReal (1 / 20)) p₂) := by
      have hp := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ZMod 20)))
        (p := fun k : ZMod 20 ↦ k.val < 5 ∨ 15 ≤ k.val)
        (f := fun k ↦ (hP ⁻¹' B).indicator (fun z ↦ ENNReal.ofReal (circle20Prob z))
          (circle20Equiv k))
      rw [← hp]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_filter] at hk
        by_cases h1 : p₁ ∈ B
        · have hmem : circle20Equiv k ∈ hP ⁻¹' B := by simp [mem_preimage, hhP_equiv k, hk.2, h1]
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h1, circle20Prob_apply]
        · have hnot : circle20Equiv k ∉ hP ⁻¹' B := by simp [mem_preimage, hhP_equiv k, hk.2, h1]
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h1]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_filter] at hk
        by_cases h2 : p₂ ∈ B
        · have hmem : circle20Equiv k ∈ hP ⁻¹' B := by simp [mem_preimage, hhP_equiv k, hk.2, h2]
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h2, circle20Prob_apply]
        · have hnot : circle20Equiv k ∉ hP ⁻¹' B := by simp [mem_preimage, hhP_equiv k, hk.2, h2]
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h2]
    have hc1 : (Finset.univ.filter fun k : ZMod 20 ↦ k.val < 5 ∨ 15 ≤ k.val).card = 10 := by
      decide
    have hc2 : (Finset.univ.filter fun k : ZMod 20 ↦ ¬ (k.val < 5 ∨ 15 ≤ k.val)).card = 10 := by
      decide
    rw [hsplit, Finset.sum_const, Finset.sum_const, hc1, hc2, nsmul_eq_mul, nsmul_eq_mul]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
    have h10 : (10 : ℝ≥0∞) * (20 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [show (20 : ℝ≥0∞) = 10 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    by_cases h1 : p₁ ∈ B <;> by_cases h2 : p₂ ∈ B <;> simp [h1, h2, h10]
  have hprob_μP : IsProbabilityMeasure μP := ⟨by
    rw [hμP_eq]
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      one_div, ENNReal.inv_two_add_inv_two]⟩
  have hdiss1 : ∫ x in circle20UpperSemis,
      majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight C2Reflect))
        (discreteFiberDensity circle20Prob hP p₁) circle20Label x
      ∂Measure.count.restrict circle20UpperSemis = 1 / 10 := by
    rw [integral_circle20UpperSemis_eq]
    have hterm : ∀ i : Fin 10,
        majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight C2Reflect))
          (discreteFiberDensity circle20Prob hP p₁) circle20Label (circle20Equiv (i.1 : ZMod 20)) =
          if i = 2 then (1 / 10 : ℝ) else 0 := fun i ↦ by
      rw [majorityOrbitDissent_c2Reflect_eq, hd1, hd1, circle20Label_equiv, circle20Label_equiv]
      have hhalf := c2Reflect_half_preserves i
      by_cases h5 : i.1 < 5
      · have hh := hhalf.1 h5
        by_cases h2 : i = 2
        · subst h2
          have hk2 : ((2 : Fin 10).1 : ZMod 20) = (2 : ZMod 20) := by norm_num
          have h2a : (2 : ZMod 20).val < 5 ∨ 15 ≤ (2 : ZMod 20).val := by decide
          have h2b : (-1 - (2 : ZMod 20)).val < 5 ∨ 15 ≤ (-1 - (2 : ZMod 20)).val := by decide
          have h2f : circle20LabelBool (2 : ZMod 20) = false := by decide
          have h3t : circle20LabelBool (-1 - (2 : ZMod 20)) = true := by decide
          rw [hk2, ite_eq_left h2a, ite_eq_left h2b, h2f, h3t]
          simp only [↓reduceIte]
          norm_num
        · have h2' : i.1 ≠ 2 := Fin.val_ne_of_ne h2
          have hp := circle20_pair_case1 i h5 h2'
          simp only [h2, hh.1, hh.2, ↓reduceIte, hp.1, hp.2]
          norm_num
      · have hge : 5 ≤ i.1 := by omega
        have h2 : i ≠ 2 := fun heq ↦ h5 (by subst heq; decide)
        have hh := hhalf.2 hge
        simp only [h2, hh.1, hh.2, ↓reduceIte]
        norm_num
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdiss2 : ∫ x in circle20UpperSemis,
      majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight C2Reflect))
        (discreteFiberDensity circle20Prob hP p₂) circle20Label x
      ∂Measure.count.restrict circle20UpperSemis = 1 / 2 := by
    rw [integral_circle20UpperSemis_eq]
    have hterm : ∀ i : Fin 10,
        majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight C2Reflect))
          (discreteFiberDensity circle20Prob hP p₂) circle20Label (circle20Equiv (i.1 : ZMod 20)) =
          if 5 ≤ i.1 then (1 / 10 : ℝ) else 0 := fun i ↦ by
      rw [majorityOrbitDissent_c2Reflect_eq, hd2, hd2, circle20Label_equiv, circle20Label_equiv]
      have hhalf := c2Reflect_half_preserves i
      by_cases h5 : i.1 < 5
      · have hh := hhalf.1 h5
        have hnge : ¬ (5 ≤ i.1) := by omega
        simp only [hnge, hh.1, hh.2, ↓reduceIte]
        norm_num
      · have hge : 5 ≤ i.1 := by omega
        have hh := hhalf.2 hge
        have hp := circle20_pair_case3 i hge
        simp only [hge, hh.1, hh.2, ↓reduceIte, hp.1, hp.2]
        norm_num
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun i : Fin 10 ↦ 5 ≤ i.1).card = 5 := by decide
    rw [hc]; norm_num
  have hsupp : μP (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [hμP_eq]
    simp [hp₁, hp₂]
  have hae_p : ∀ᵐ p ∂μP, p = p₁ ∨ p = p₂ := by
    rw [ae_iff, hμP_eq]
    simp
  have hprob_κ : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p) := by
    filter_upwards [hae_p] with p hp
    have hmass_p : discreteFiberMass circle20Prob hP p = 1 / 2 := by
      rcases hp with rfl | rfl <;> assumption
    refine ⟨?_⟩
    dsimp only [κ]
    rw [discreteFiberMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_count, tsum_fintype, Fintype.sum_equiv circle20Equiv.symm _
        (fun k ↦ ENNReal.ofReal (discreteFiberDensity circle20Prob hP p (circle20Equiv k)))
        (fun z ↦ by dsimp only [hP]; simp)]
    have hnn : ∀ k : ZMod 20, 0 ≤ discreteFiberDensity circle20Prob hP p (circle20Equiv k) :=
      fun k ↦ by
        by_cases hk : hP (circle20Equiv k) = p
        · rw [discreteFiberDensity_of_eq _ _ hk, hmass_p]; norm_num
        · rw [discreteFiberDensity_of_ne _ _ hk]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hnn k)]
    have hsum : (∑ k : ZMod 20, discreteFiberDensity circle20Prob hP p (circle20Equiv k)) = 1 := by
      rcases hp with rfl | rfl
      · simp_rw [hd1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc : (Finset.univ.filter fun k : ZMod 20 ↦ k.val < 5 ∨ 15 ≤ k.val).card = 10 := by
          decide
        rw [hc]; norm_num
      · simp_rw [hd2]
        have hflt : (∑ k : ZMod 20, if k.val < 5 ∨ 15 ≤ k.val then (0 : ℝ) else 1 / 10) =
            ∑ _k ∈ Finset.univ.filter (fun k : ZMod 20 ↦ ¬ (k.val < 5 ∨ 15 ≤ k.val)), (1 / 10) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ by
            by_cases hk : k.val < 5 ∨ 15 ≤ k.val <;> simp [hk]
        rw [hflt, Finset.sum_const, nsmul_eq_mul]
        have hc : (Finset.univ.filter fun k : ZMod 20 ↦ ¬ (k.val < 5 ∨ 15 ≤ k.val)).card = 10 := by
          decide
        rw [hc]; norm_num
    rw [hsum, ENNReal.ofReal_one]
  have hece_le : ece μP κ circle20Label h ≤ 9 / 10 := by
    let _ : TopologicalSpace Bool := ⊥
    have : DiscreteTopology Bool := ⟨rfl⟩
    let _ : MeasurableSpace Bool := ⊤
    have : BorelSpace Bool := ⟨by symm; exact borel_eq_top_of_discrete⟩
    refine (ece_le_one_sub_min_fiber_dissent_of_card_two (G := C2Reflect) (X := Circle20)
      (Y := Bool) Fintype.card_bool hsupp hprob_κ (Fp := fun _ ↦ circle20UpperSemis)
      (μFp := fun _ ↦ Measure.count) (νp := fun _ ↦ Measure.count.restrict circle20UpperSemis)
      (μG := Measure.count) (αp := fun _ ↦ stabilizerInvWeight C2Reflect)
      (qp := fun p ↦ discreteFiberDensity circle20Prob hP p)
      Measurable.of_discrete Measurable.of_discrete (hh_inv.comp Prod.fst)
      (m := 1 / 10) ?_).trans_eq (by norm_num)
    filter_upwards [hae_p] with p hp
    refine ⟨discreteFiberMeasure_def _ _ p, isOrbitDecomposition_c2Reflect_circle20,
      Measurable.of_discrete, fun x ↦ ?_, Integrable.of_finite, ?_⟩
    · by_cases hx : hP x = p
      · rw [discreteFiberDensity_of_eq _ _ hx]
        rcases hp with rfl | rfl
        · rw [hmass1]; norm_num
        · rw [hmass2]; norm_num
      · rw [discreteFiberDensity_of_ne _ _ hx]
    · rcases hp with rfl | rfl
      · rw [hdiss1]
      · rw [hdiss2]; norm_num
  have hwit1 :
      fiberAcc (discreteFiberMeasure circle20Prob (fun z ↦ if 0 < (z.val : ℂ).re then p₁ else p₂))
        circle20Label (fun _ ↦ true) p₁ = 9 / 10 := by
    set hP₀ : Circle20 → ℝ := fun z ↦ if 0 < (z.val : ℂ).re then p₁ else p₂
    have hm0 : discreteFiberMass circle20Prob hP₀ p₁ = 1 / 2 := by
      rw [discreteFiberMass_apply, Fintype.sum_equiv circle20Equiv.symm _
        (fun k ↦ ({hP₀ (circle20Equiv k)} : Set ℝ).indicator
          (fun _ ↦ circle20Prob (circle20Equiv k)) p₁) (fun z ↦ by simp)]
      have hcongr : ∀ k : ZMod 20, ({hP₀ (circle20Equiv k)} : Set ℝ).indicator
          (fun _ ↦ circle20Prob (circle20Equiv k)) p₁ =
          if k.val < 5 ∨ 15 ≤ k.val then (1 / 20 : ℝ) else 0 := fun k ↦ by
        have hk_eq : hP₀ (circle20Equiv k) = if k.val < 5 ∨ 15 ≤ k.val then p₁ else p₂ := by
          dsimp only [hP₀]
          rw [circle20Equiv_val, if_congr (circle20Point_re_pos_iff k) rfl rfl]
        rw [hk_eq]
        by_cases hk : k.val < 5 ∨ 15 ≤ k.val
        · simp only [hk, ↓reduceIte]
          rw [Set.indicator_of_mem (mem_singleton_iff.2 rfl), circle20Prob_apply]
        · simp only [hk, ↓reduceIte]
          rw [Set.indicator_of_notMem (fun hm ↦ hp_ne (mem_singleton_iff.1 hm))]
      simp_rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter fun k : ZMod 20 ↦ k.val < 5 ∨ 15 ≤ k.val).card = 10 := by
        decide
      rw [hc]; norm_num
    rw [fiberAcc_apply, discreteFiberMeasure_def,
      integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_fintype Integrable.of_finite, Fintype.sum_equiv circle20Equiv.symm _
        (fun k ↦
          (ENNReal.ofReal (discreteFiberDensity circle20Prob hP₀ p₁ (circle20Equiv k))).toReal •
          {z : Circle20 | circle20Label z = true}.indicator (1 : Circle20 → ℝ) (circle20Equiv k))
        (fun z ↦ by simp)]
    have hterm : ∀ k : ZMod 20,
        (ENNReal.ofReal (discreteFiberDensity circle20Prob hP₀ p₁ (circle20Equiv k))).toReal •
          {z : Circle20 | circle20Label z = true}.indicator (1 : Circle20 → ℝ) (circle20Equiv k) =
        if (k.val < 5 ∨ 15 ≤ k.val) ∧ k.val ≠ 2 then (1 / 10 : ℝ) else 0 := fun k ↦ by
      have hk_pos : ∀ hk : k.val < 5 ∨ 15 ≤ k.val,
          discreteFiberDensity circle20Prob hP₀ p₁ (circle20Equiv k) = 1 / 10 := fun hk ↦ by
        rw [discreteFiberDensity_of_eq _ _ (by simp [hP₀, circle20Point_re_pos_iff, hk]), hm0]
        norm_num
      have hk_neg : ¬ (k.val < 5 ∨ 15 ≤ k.val) →
          discreteFiberDensity circle20Prob hP₀ p₁ (circle20Equiv k) = 0 := fun hk ↦
        discreteFiberDensity_of_ne _ _ (by simp [hP₀, circle20Point_re_pos_iff, hk, hp_ne.symm])
      by_cases hk : k.val < 5 ∨ 15 ≤ k.val <;> by_cases h2 : k.val ≠ 2
      · have hmem : circle20Equiv k ∈ {z : Circle20 | circle20Label z = true} := by
          change circle20Label (circle20Equiv k) = true
          rw [circle20Label_equiv, circle20LabelBool, decide_eq_true_eq]
          exact ⟨h2, hk.imp (fun h ↦ by omega) id⟩
        rw [hk_pos hk, Set.indicator_of_mem hmem, ite_eq_left ⟨hk, h2⟩]
        simp only [Pi.one_apply, smul_eq_mul, mul_one, one_div]
        norm_num
      · have hlbl : circle20Label (circle20Equiv k) = false := by
          rw [circle20Label_equiv, circle20LabelBool, decide_eq_false_iff_not]
          exact fun h ↦ h2 h.1
        rw [hk_pos hk, Set.indicator_of_notMem (by simp [hlbl])]
        simp [hk, h2]
      · rw [hk_neg hk]
        simp [hk, h2]
      · rw [hk_neg hk]
        simp [hk, h2]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc :
        (Finset.univ.filter fun k : ZMod 20 ↦ (k.val < 5 ∨ 15 ≤ k.val) ∧ k.val ≠ 2).card = 9 := by
      decide
    rw [hc]; norm_num
  have hwit2 :
      fiberAcc (discreteFiberMeasure circle20Prob (fun z ↦ if 0 < (z.val : ℂ).re then p₁ else p₂))
        circle20Label (fun _ ↦ true) p₂ = 1 / 2 := by
    set hP₀ : Circle20 → ℝ := fun z ↦ if 0 < (z.val : ℂ).re then p₁ else p₂
    have hm0 : discreteFiberMass circle20Prob hP₀ p₂ = 1 / 2 := by
      rw [discreteFiberMass_apply, Fintype.sum_equiv circle20Equiv.symm _
        (fun k ↦ ({hP₀ (circle20Equiv k)} : Set ℝ).indicator
          (fun _ ↦ circle20Prob (circle20Equiv k)) p₂) (fun z ↦ by simp)]
      have hcongr : ∀ k : ZMod 20, ({hP₀ (circle20Equiv k)} : Set ℝ).indicator
          (fun _ ↦ circle20Prob (circle20Equiv k)) p₂ =
          if k.val < 5 ∨ 15 ≤ k.val then 0 else (1 / 20 : ℝ) := fun k ↦ by
        have hk_eq : hP₀ (circle20Equiv k) = if k.val < 5 ∨ 15 ≤ k.val then p₁ else p₂ := by
          dsimp only [hP₀]
          rw [circle20Equiv_val, if_congr (circle20Point_re_pos_iff k) rfl rfl]
        rw [hk_eq]
        by_cases hk : k.val < 5 ∨ 15 ≤ k.val
        · simp only [hk, ↓reduceIte]
          rw [Set.indicator_of_notMem (fun hm ↦ hp_ne (mem_singleton_iff.1 hm).symm)]
        · simp only [hk, ↓reduceIte]
          rw [Set.indicator_of_mem (mem_singleton_iff.2 rfl), circle20Prob_apply]
      simp_rw [hcongr]
      have hflt : (∑ k : ZMod 20, if k.val < 5 ∨ 15 ≤ k.val then (0 : ℝ) else 1 / 20) =
          ∑ _k ∈ Finset.univ.filter (fun k : ZMod 20 ↦ ¬ (k.val < 5 ∨ 15 ≤ k.val)), (1 / 20) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ by
          by_cases hk : k.val < 5 ∨ 15 ≤ k.val <;> simp [hk]
      rw [hflt, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter fun k : ZMod 20 ↦ ¬ (k.val < 5 ∨ 15 ≤ k.val)).card = 10 := by
        decide
      rw [hc]; norm_num
    rw [fiberAcc_apply, discreteFiberMeasure_def,
      integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_fintype Integrable.of_finite, Fintype.sum_equiv circle20Equiv.symm _
        (fun k ↦
          (ENNReal.ofReal (discreteFiberDensity circle20Prob hP₀ p₂ (circle20Equiv k))).toReal •
          {z : Circle20 | circle20Label z = true}.indicator (1 : Circle20 → ℝ) (circle20Equiv k))
        (fun z ↦ by simp)]
    have hterm : ∀ k : ZMod 20,
        (ENNReal.ofReal (discreteFiberDensity circle20Prob hP₀ p₂ (circle20Equiv k))).toReal •
          {z : Circle20 | circle20Label z = true}.indicator (1 : Circle20 → ℝ) (circle20Equiv k) =
        if 5 ≤ k.val ∧ k.val < 10 then (1 / 10 : ℝ) else 0 := fun k ↦ by
      by_cases hk : k.val < 5 ∨ 15 ≤ k.val
      · have hd0 : discreteFiberDensity circle20Prob hP₀ p₂ (circle20Equiv k) = 0 :=
          discreteFiberDensity_of_ne _ _ (by simp [hP₀, circle20Point_re_pos_iff, hk, hp_ne])
        rw [hd0]
        simp [show ¬ (5 ≤ k.val ∧ k.val < 10) by omega]
      · have hk_pos : discreteFiberDensity circle20Prob hP₀ p₂ (circle20Equiv k) = 1 / 10 := by
          rw [discreteFiberDensity_of_eq _ _ (by simp [hP₀, circle20Point_re_pos_iff, hk]), hm0]
          norm_num
        by_cases hk10 : k.val < 10
        · have hk5 : 5 ≤ k.val := by omega
          have h2 : k.val ≠ 2 := by omega
          have hmem : circle20Equiv k ∈ {z : Circle20 | circle20Label z = true} := by
            change circle20Label (circle20Equiv k) = true
            rw [circle20Label_equiv, circle20LabelBool, decide_eq_true_eq]
            exact ⟨h2, Or.inl hk10⟩
          rw [hk_pos, Set.indicator_of_mem hmem]
          simp only [hk5, hk10, and_self, ↓reduceIte, Pi.one_apply, smul_eq_mul, mul_one]
          norm_num
        · have hk15 : ¬ 15 ≤ k.val := by omega
          have hlbl : circle20Label (circle20Equiv k) = false := by
            rw [circle20Label_equiv, circle20LabelBool, decide_eq_false_iff_not]
            exact fun h ↦ by rcases h.2 with h10 | h15 <;> contradiction
          rw [hk_pos, Set.indicator_of_notMem (by simp [hlbl])]
          simp [hk10]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun k : ZMod 20 ↦ 5 ≤ k.val ∧ k.val < 10).card = 5 := by decide
    rw [hc]; norm_num
  exact ⟨hmass1, hmass2, hμP_eq, hdiss1, hdiss2, hece_le, hwit1, hwit2⟩

/-- Single-fiber calibration bounds for the `20`-point `Circle20` dataset under `C₂` reflection
(`Example 2`, `ex:reflect`, `fig:circle` panel (b)): when `p₁ = p₂ ∈ [0, 1]`, there is a single
confidence fiber with integrated majority orbit dissent `3 / 10`, yielding `errCls ≥ 3 / 10`,
`accCls ≤ 7 / 10`, and `ece μP κ circle20Label h ≤ 7 / 10`. -/
theorem circle20_reflect_oneFiber_bounds
    {p₁ : ℝ} (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) {h : Circle20 → Bool × ℝ}
    (hh_inv : IsInvariant C2Reflect h) (hhP : ∀ z : Circle20, (h z).2 = p₁) :
    let μX : Measure Circle20 := Measure.count.withDensity fun z ↦ ENNReal.ofReal (circle20Prob z)
    let μP : Measure ℝ := μX.map (Prod.snd ∘ h)
    let κ : ℝ → Measure Circle20 := discreteFiberMeasure circle20Prob (Prod.snd ∘ h)
    discreteFiberMass circle20Prob (Prod.snd ∘ h) p₁ = 1 ∧
      μP = Measure.dirac p₁ ∧
      ∫ x in circle20UpperSemis,
          majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight C2Reflect))
            (discreteFiberDensity circle20Prob (Prod.snd ∘ h) p₁) circle20Label x
          ∂Measure.count.restrict circle20UpperSemis = 3 / 10 ∧
      3 / 10 ≤ errCls μX circle20Label (Prod.fst ∘ h) ∧
      accCls μX circle20Label (Prod.fst ∘ h) ≤ 7 / 10 ∧
      ece μP κ circle20Label h ≤ 7 / 10 := by
  intro μX μP κ
  set hP := Prod.snd ∘ h
  have hhP_eq : ∀ z : Circle20, hP z = p₁ := hhP
  have hmass : discreteFiberMass circle20Prob hP p₁ = 1 := by
    rw [discreteFiberMass_apply]
    have hcongr : ∀ z : Circle20, ({hP z} : Set ℝ).indicator (fun _ ↦ circle20Prob z) p₁ =
        circle20Prob z := fun z ↦ by
      rw [hhP_eq z, Set.indicator_of_mem (mem_singleton_iff.2 rfl)]
    simp_rw [hcongr]
    exact sum_circle20Prob
  have hdens : ∀ z : Circle20, discreteFiberDensity circle20Prob hP p₁ z = 1 / 20 := fun z ↦ by
    rw [discreteFiberDensity_of_eq _ _ (hhP_eq z), hmass, div_one, circle20Prob_apply]
  have hdiss : ∫ x in circle20UpperSemis,
      majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight C2Reflect))
        (discreteFiberDensity circle20Prob hP p₁) circle20Label x
      ∂Measure.count.restrict circle20UpperSemis = 3 / 10 := by
    rw [integral_circle20UpperSemis_eq]
    have hterm : ∀ i : Fin 10,
        majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight C2Reflect))
          (discreteFiberDensity circle20Prob hP p₁) circle20Label (circle20Equiv (i.1 : ZMod 20)) =
          if i.1 = 2 ∨ 5 ≤ i.1 then (1 / 20 : ℝ) else 0 := fun i ↦ by
      rw [majorityOrbitDissent_c2Reflect_eq, hdens, hdens, circle20Label_equiv, circle20Label_equiv]
      by_cases h5 : i.1 < 5
      · by_cases h2 : i.1 = 2
        · have hk2 : (i.1 : ZMod 20) = (2 : ZMod 20) := by rw [h2]; norm_num
          have h2f : circle20LabelBool (2 : ZMod 20) = false := by decide
          have h3t : circle20LabelBool (-1 - (2 : ZMod 20)) = true := by decide
          rw [hk2, h2f, h3t]
          simp only [h2, true_or, ↓reduceIte]
          norm_num
        · have hne : ¬ (i.1 = 2 ∨ 5 ≤ i.1) := by omega
          have hp := circle20_pair_case1 i h5 h2
          simp only [hne, ↓reduceIte, hp.1, hp.2]
          norm_num
      · have hge : 5 ≤ i.1 := by omega
        have hp := circle20_pair_case3 i hge
        simp only [hge, or_true, ↓reduceIte, hp.1, hp.2]
        norm_num
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun i : Fin 10 ↦ i.1 = 2 ∨ 5 ≤ i.1).card = 6 := by decide
    rw [hc]; norm_num
  have hμX_prob : IsProbabilityMeasure μX := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by norm_num), sum_circle20Prob,
      ENNReal.ofReal_one]⟩
  have hμP_eq : μP = Measure.dirac p₁ := by
    have heq : Prod.snd ∘ h = fun _ ↦ p₁ := funext hhP_eq
    dsimp only [μP]
    rw [heq, Measure.map_const, measure_univ, one_smul]
  let _ : TopologicalSpace Bool := ⊥
  have : DiscreteTopology Bool := ⟨rfl⟩
  let _ : MeasurableSpace Bool := ⊤
  have : BorelSpace Bool := ⟨by symm; exact borel_eq_top_of_discrete⟩
  have herr : 3 / 10 ≤ errCls μX circle20Label (Prod.fst ∘ h) := by
    have hdiss_q : ∫ x in circle20UpperSemis,
        majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight C2Reflect))
          circle20Prob circle20Label x ∂Measure.count.restrict circle20UpperSemis = 3 / 10 := by
      rw [show circle20Prob = discreteFiberDensity circle20Prob hP p₁ from
        funext fun z ↦ (hdens z).symm, hdiss]
    rw [← hdiss_q]
    exact errCls_withDensity_ge_integral_majorityOrbitDissent
      (hdec := isOrbitDecomposition_c2Reflect_circle20)
      Measurable.of_discrete (fun _ ↦ by norm_num) Integrable.of_finite
      Measurable.of_discrete Measurable.of_discrete (hh_inv.comp Prod.fst)
  have hacc : accCls μX circle20Label (Prod.fst ∘ h) ≤ 7 / 10 := by
    have hsum := accCls_add_errCls μX (hm := MeasurableSet.of_discrete) (f := circle20Label)
      (h := Prod.fst ∘ h)
    linarith
  have hece : ece μP κ circle20Label h ≤ 7 / 10 := by
    have hae_dirac : ∀ᵐ p ∂μP, p = p₁ := by
      rw [hμP_eq, ae_iff]
      have hcomp : {p : ℝ | ¬ p = p₁} = ({p₁} : Set ℝ)ᶜ := rfl
      rw [hcomp, Measure.dirac_apply' _ (measurableSet_singleton p₁).compl]
      simp
    have hsupp : μP (Icc (0 : ℝ) 1)ᶜ = 0 := by rw [hμP_eq]; simp [hp₁]
    have hprob_κ : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p) := by
      filter_upwards [hae_dirac] with p hp
      rw [hp]
      refine ⟨?_⟩
      dsimp only [κ]
      rw [discreteFiberMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_count, tsum_fintype,
        ← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ by rw [hdens z]; norm_num)]
      have hs : (∑ z : Circle20, discreteFiberDensity circle20Prob hP p₁ z) = 1 := by
        simp_rw [hdens]; simpa [circle20Prob] using sum_circle20Prob
      rw [hs, ENNReal.ofReal_one]
    refine (ece_le_one_sub_min_fiber_dissent_of_card_two (G := C2Reflect) (X := Circle20)
      (Y := Bool) Fintype.card_bool hsupp hprob_κ (Fp := fun _ ↦ circle20UpperSemis)
      (μFp := fun _ ↦ Measure.count) (νp := fun _ ↦ Measure.count.restrict circle20UpperSemis)
      (μG := Measure.count) (αp := fun _ ↦ stabilizerInvWeight C2Reflect)
      (qp := fun p ↦ discreteFiberDensity circle20Prob hP p)
      Measurable.of_discrete Measurable.of_discrete (hh_inv.comp Prod.fst)
      (m := 3 / 10) ?_).trans_eq (by norm_num)
    filter_upwards [hae_dirac] with p hp
    rw [hp]
    refine ⟨discreteFiberMeasure_def _ _ p₁, isOrbitDecomposition_c2Reflect_circle20,
      Measurable.of_discrete, fun z ↦ by rw [hdens z]; norm_num, Integrable.of_finite,
      hdiss.ge⟩
  exact ⟨hmass, hμP_eq, hdiss, herr, hacc, hece⟩

end ReflectionExample

/-! ### Example 3 (`ex:rotate`, `fig:circle` panel (c)): rotation-invariant ECE bounds -/

section RotationExample20

private lemma isOrbitDecomposition_circleRot20 :
    IsOrbitDecomposition (CircleRot 20) ({circle20Equiv 0} : Set Circle20) Measure.count
      (Measure.count.restrict {circle20Equiv 0}) Measure.count
      (stabilizerInvWeight (CircleRot 20)) := by
  refine isOrbitDecomposition_fintype_stabilizer fun z ↦ ?_
  obtain ⟨k, rfl⟩ : ∃ k : ZMod 20, z = circle20Equiv k := ⟨circle20Equiv.symm z, by simp⟩
  refine ⟨circle20Equiv 0, ⟨rfl, ⟨⟨-k⟩, ?_⟩⟩, fun y ⟨hy, _⟩ ↦ hy⟩
  dsimp only
  rw [circleRot20_smul_equiv, neg_add_cancel]

private lemma orbit_circleRot20_eq_univ (z : Circle20) :
    MulAction.orbit (CircleRot 20) z = Set.univ := by
  ext y
  simp only [MulAction.mem_orbit_iff, mem_univ, iff_true]
  obtain ⟨k, rfl⟩ : ∃ k : ZMod 20, z = circle20Equiv k := ⟨circle20Equiv.symm z, by simp⟩
  exact ⟨⟨circle20Equiv.symm y - k⟩, by
    rw [circleRot20_smul_equiv, sub_add_cancel, Equiv.apply_symm_apply]⟩

/-- Classification and calibration bounds for the `20`-point `Circle20` dataset under rotation
invariance `CircleRot 20` (`Example 3`, `ex:rotate`, `fig:circle` panel (c)): any invariant
predictor is constant `(y₀, p₀)`, single-orbit majority dissent equals `3 / 10`, classification
error is at least `3 / 10` (with equality iff predicting `true` = blue), accuracy is at most
`7 / 10`, and `ece μP κ circle20Label h ≤ 7 / 10`. -/
theorem circle20_rotate_bounds
    {h : Circle20 → Bool × ℝ} (hh_inv : IsInvariant (CircleRot 20) h)
    (hhP_Icc : ∀ z : Circle20, (h z).2 ∈ Icc (0 : ℝ) 1) :
    let μX : Measure Circle20 := Measure.count.withDensity fun z ↦ ENNReal.ofReal (circle20Prob z)
    let μP : Measure ℝ := μX.map (Prod.snd ∘ h)
    let κ : ℝ → Measure Circle20 := discreteFiberMeasure circle20Prob (Prod.snd ∘ h)
    (∀ z : Circle20, h z = h (circle20Equiv 0)) ∧
      majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight (CircleRot 20)))
        circle20Prob circle20Label (circle20Equiv 0) = 3 / 10 ∧
      3 / 10 ≤ errCls μX circle20Label (Prod.fst ∘ h) ∧
      (errCls μX circle20Label (Prod.fst ∘ h) = 3 / 10 ↔ (h (circle20Equiv 0)).1 = true) ∧
      accCls μX circle20Label (Prod.fst ∘ h) ≤ 7 / 10 ∧
      ece μP κ circle20Label h ≤ 7 / 10 := by
  intro μX μP κ
  have hconst : ∀ z : Circle20, h z = h (circle20Equiv 0) := fun z ↦ by
    have horb : z ∈ MulAction.orbit (CircleRot 20) (circle20Equiv 0) := by
      rw [orbit_circleRot20_eq_univ]; trivial
    obtain ⟨g, rfl⟩ := horb
    exact (isInvariant_iff.1 hh_inv) g (circle20Equiv 0)
  have hdiss : ∀ z : Circle20,
      majorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight (CircleRot 20)))
        circle20Prob circle20Label z = 3 / 10 := fun z ↦ by
    rw [majorityOrbitDissent_def]
    have hterm : ∀ b : Bool,
        (∫ w, circle20Prob w * {u : Circle20 | circle20Label u ≠ b}.indicator (1 : Circle20 → ℝ) w
          ∂orbitMeasure Measure.count (stabilizerInvWeight (CircleRot 20)) z) =
          if b then 3 / 10 else 7 / 10 := fun b ↦ by
      rw [orbitMeasure_stabilizerInvWeight_eq, orbit_circleRot20_eq_univ, Measure.restrict_univ,
        integral_fintype Integrable.of_finite, Fintype.sum_equiv circle20Equiv.symm _
          (fun k ↦ circle20Prob (circle20Equiv k) *
            {u : Circle20 | circle20Label u ≠ b}.indicator 1 (circle20Equiv k))
          (fun w ↦ by simp)]
      cases b
      · have heq : ∀ k : ZMod 20, circle20Prob (circle20Equiv k) *
            {u : Circle20 | circle20Label u ≠ false}.indicator (1 : Circle20 → ℝ)
              (circle20Equiv k) =
            if circle20Label (circle20Equiv k) = true then (1 / 20 : ℝ) else 0 := fun k ↦ by
          by_cases hk : circle20Label (circle20Equiv k) = true <;> simp [hk]
        simp_rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_circle20_labels.1]
        norm_num
      · have heq : ∀ k : ZMod 20, circle20Prob (circle20Equiv k) *
            {u : Circle20 | circle20Label u ≠ true}.indicator (1 : Circle20 → ℝ) (circle20Equiv k) =
            if circle20Label (circle20Equiv k) = false then (1 / 20 : ℝ) else 0 := fun k ↦ by
          by_cases hk : circle20Label (circle20Equiv k) = false <;> simp [hk]
        simp_rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_circle20_labels.2]
        norm_num
    simp only [finset_inf'_bool, hterm]
    norm_num
  have herr_val : errCls μX circle20Label (Prod.fst ∘ h) =
      if (h (circle20Equiv 0)).1 = true then 3 / 10 else 7 / 10 := by
    rw [errCls_def,
      integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_fintype Integrable.of_finite, Fintype.sum_equiv circle20Equiv.symm _
        (fun k ↦ (ENNReal.ofReal (circle20Prob (circle20Equiv k))).toReal •
          {z : Circle20 | circle20Label z ≠ (Prod.fst ∘ h) z}.indicator (1 : Circle20 → ℝ)
            (circle20Equiv k)) (fun z ↦ by simp)]
    have hfst : ∀ z : Circle20, (Prod.fst ∘ h) z = (h (circle20Equiv 0)).1 :=
      fun z ↦ congrArg Prod.fst (hconst z)
    cases hy0 : (h (circle20Equiv 0)).1
    · have heq : ∀ k : ZMod 20,
          (ENNReal.ofReal (circle20Prob (circle20Equiv k))).toReal •
            {z : Circle20 | circle20Label z ≠ (Prod.fst ∘ h) z}.indicator (1 : Circle20 → ℝ)
              (circle20Equiv k) =
            if circle20Label (circle20Equiv k) = true then (1 / 20 : ℝ) else 0 := fun k ↦ by
        simp only [hfst, hy0, circle20Prob_apply,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 20)]
        by_cases hk : circle20Label (circle20Equiv k) = true <;> simp [hk, smul_eq_mul]
      simp_rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_circle20_labels.1]
      norm_num
    · have heq : ∀ k : ZMod 20,
          (ENNReal.ofReal (circle20Prob (circle20Equiv k))).toReal •
            {z : Circle20 | circle20Label z ≠ (Prod.fst ∘ h) z}.indicator (1 : Circle20 → ℝ)
              (circle20Equiv k) =
            if circle20Label (circle20Equiv k) = false then (1 / 20 : ℝ) else 0 := fun k ↦ by
        simp only [hfst, hy0, circle20Prob_apply,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 20)]
        by_cases hk : circle20Label (circle20Equiv k) = false <;> simp [hk, smul_eq_mul]
      simp_rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_circle20_labels.2]
      norm_num
  have herr_ge : 3 / 10 ≤ errCls μX circle20Label (Prod.fst ∘ h) := by
    rw [herr_val]; split_ifs <;> norm_num
  have herr_iff : errCls μX circle20Label (Prod.fst ∘ h) = 3 / 10 ↔
      (h (circle20Equiv 0)).1 = true := by
    rw [herr_val]; cases (h (circle20Equiv 0)).1 <;> norm_num
  have hacc_le : accCls μX circle20Label (Prod.fst ∘ h) ≤ 7 / 10 := by
    have hμX_prob : IsProbabilityMeasure μX := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
        tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by norm_num), sum_circle20Prob,
        ENNReal.ofReal_one]⟩
    have hsum := accCls_add_errCls μX (hm := MeasurableSet.of_discrete) (f := circle20Label)
      (h := Prod.fst ∘ h)
    linarith
  have hece_le : ece μP κ circle20Label h ≤ 7 / 10 :=
    (ece_le_one_sub_discrete_min_orbitDissent_of_card_two (G := CircleRot 20) (X := Circle20)
      (Y := Bool) Fintype.card_bool (fun _ ↦ by norm_num) sum_circle20Prob hh_inv hhP_Icc
      (k_min := 3 / 10) fun z _ ↦ (hdiss z).ge).trans_eq (by norm_num)
  exact ⟨hconst, hdiss (circle20Equiv 0), herr_ge, herr_iff, hacc_le, hece_le⟩

end RotationExample20

/-! ### Example 4 (`main.tex:625-627`): 12-class `S¹` sharpness and erratum witness -/

section Circle12Example

/-- The `12`-point uniformly spaced roots-of-unity dataset on the unit circle `Circle` from Section
4.5, Example 4 (`main.tex:625-627`). -/
@[ext]
structure Circle12 : Type where
  /-- Ambient unit-circle point `val : Circle`. -/
  val : Circle
  /-- Membership witness in the image of `ZMod.toCircle : ZMod 12 → Circle`. -/
  mem : val ∈ Set.range (ZMod.toCircle : ZMod 12 → Circle)

/-- Equivalence between `ZMod 12` and `Circle12`. -/
noncomputable def circle12Equiv : ZMod 12 ≃ Circle12 where
  toFun k := ⟨ZMod.toCircle k, ⟨k, rfl⟩⟩
  invFun z := Classical.choose z.mem
  left_inv k := ZMod.injective_toCircle
    (Classical.choose_spec (⟨ZMod.toCircle k, ⟨k, rfl⟩⟩ : Circle12).mem)
  right_inv z := Circle12.ext (Classical.choose_spec z.mem)

@[simp]
lemma circle12Equiv_val (k : ZMod 12) : (circle12Equiv k).val = ZMod.toCircle k := by rfl

noncomputable instance : DecidableEq Circle12 := fun a b ↦
  decidable_of_iff (circle12Equiv.symm a = circle12Equiv.symm b)
    circle12Equiv.symm.injective.eq_iff

noncomputable instance : Fintype Circle12 := Fintype.ofEquiv (ZMod 12) circle12Equiv

instance : MeasurableSpace Circle12 := ⊤
instance : DiscreteMeasurableSpace Circle12 := ⟨fun _ ↦ trivial⟩

noncomputable instance : MulAction (CircleRot 12) Circle12 where
  smul g z := ⟨ZMod.toCircle g.idx * z.val, by
    obtain ⟨k, hk⟩ := z.mem
    exact ⟨g.idx + k, by rw [AddChar.map_add_eq_mul, hk]⟩⟩
  one_smul z := Circle12.ext (by change ZMod.toCircle 0 * z.val = z.val; simp)
  mul_smul g₁ g₂ z := Circle12.ext (by
    change ZMod.toCircle (g₁.idx + g₂.idx) * z.val =
      ZMod.toCircle g₁.idx * (ZMod.toCircle g₂.idx * z.val)
    rw [AddChar.map_add_eq_mul, mul_assoc])

/-- Ambient `SO(2)` / `Circle` rotation invariance (`H (u * z) = H z`) induces
`CircleRot 12`-invariance on `Circle12`. -/
theorem isInvariant_circleRot12_of_circle {β : Type*} (H : Circle → β)
    (hH : ∀ u z : Circle, H (u * z) = H z) :
    IsInvariant (CircleRot 12) (fun z : Circle12 ↦ H z.val) :=
  isInvariant_iff.2 fun g z ↦ hH (ZMod.toCircle g.idx) z.val

/-- Bijective `12`-class ground-truth labeling `circle12Equiv.symm : Circle12 → ZMod 12`. -/
noncomputable def circle12Label : Circle12 → ZMod 12 := circle12Equiv.symm

/-- Ground-truth map `circle12Label` is a bijection between `Circle12` and `ZMod 12`. -/
theorem bijective_circle12Label : Function.Bijective circle12Label :=
  circle12Equiv.symm.bijective

/-- Uniform probability mass `1 / 12` on `Circle12`. -/
noncomputable def circle12Prob (_ : Circle12) : ℝ := 1 / 12

@[simp]
lemma circle12Prob_apply (z : Circle12) : circle12Prob z = 1 / 12 := by rfl

/-- The uniform weights `circle12Prob` sum to `1` over `Circle12`. -/
theorem sum_circle12Prob : ∑ z : Circle12, circle12Prob z = 1 := by
  have hcard : Fintype.card Circle12 = 12 := by
    rw [Fintype.card_congr circle12Equiv.symm, ZMod.card]
  simp [circle12Prob, hcard]

private lemma circleRot12_smul_equiv (j k : ZMod 12) :
    (⟨j⟩ : CircleRot 12) • circle12Equiv k = circle12Equiv (j + k) :=
  Circle12.ext (AddChar.map_add_eq_mul _ _ _).symm

private lemma isOrbitDecomposition_circleRot12 :
    IsOrbitDecomposition (CircleRot 12) ({circle12Equiv 0} : Set Circle12) Measure.count
      (Measure.count.restrict {circle12Equiv 0}) Measure.count
      (stabilizerInvWeight (CircleRot 12)) := by
  refine isOrbitDecomposition_fintype_stabilizer fun z ↦ ?_
  obtain ⟨k, rfl⟩ : ∃ k : ZMod 12, z = circle12Equiv k := ⟨circle12Equiv.symm z, by simp⟩
  refine ⟨circle12Equiv 0, ⟨rfl, ⟨⟨-k⟩, ?_⟩⟩, fun y ⟨hy, _⟩ ↦ hy⟩
  dsimp only
  rw [circleRot12_smul_equiv, neg_add_cancel]

private lemma orbit_circleRot12_eq_univ (z : Circle12) :
    MulAction.orbit (CircleRot 12) z = Set.univ := by
  ext y
  simp only [MulAction.mem_orbit_iff, mem_univ, iff_true]
  obtain ⟨k, rfl⟩ : ∃ k : ZMod 12, z = circle12Equiv k := ⟨circle12Equiv.symm z, by simp⟩
  exact ⟨⟨circle12Equiv.symm y - k⟩, by
    rw [circleRot12_smul_equiv, sub_add_cancel, Equiv.apply_symm_apply]⟩

/-- Sharpness and erratum witness for the `12`-class rotation-invariant circle example (`Example 4`,
`main.tex:625-627`): any `CircleRot 12`-invariant classifier `h : Circle12 → ZMod 12 × ℝ` is
constant `(y₀, p₀)`, satisfies `minorityOrbitDissent = 11 / 12`, achieves sharp equality in
`prop:cls_acc_up` with `accCls = 1 / 12` and `errCls = 11 / 12 ≠ 1 / 12`, satisfies Theorem 2
(`thm:ece_lb`, `m = 1 / 12`), and has exact calibration error `|1 / 12 - p₀|`. -/
theorem circle12_rotate_calibration_bounds
    {h : Circle12 → ZMod 12 × ℝ} (hh_inv : IsInvariant (CircleRot 12) h) :
    let μX : Measure Circle12 := Measure.count.withDensity fun z ↦ ENNReal.ofReal (circle12Prob z)
    let μP : Measure ℝ := μX.map (Prod.snd ∘ h)
    let κ : ℝ → Measure Circle12 := discreteFiberMeasure circle12Prob (Prod.snd ∘ h)
    let p₀ : ℝ := (h (circle12Equiv 0)).2
    (∀ z : Circle12, h z = h (circle12Equiv 0)) ∧
      minorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight (CircleRot 12)))
        circle12Prob circle12Label (circle12Equiv 0) = 11 / 12 ∧
      accCls μX circle12Label (Prod.fst ∘ h) = 1 / 12 ∧
      errCls μX circle12Label (Prod.fst ∘ h) = 11 / 12 ∧
      errCls μX circle12Label (Prod.fst ∘ h) ≠ 1 / 12 ∧
      ∫ p in Icc (0 : ℝ) (1 / 12 : ℝ), (1 / 12 - p) ∂μP ≤ ece μP κ circle12Label h ∧
      ece μP κ circle12Label h = |1 / 12 - p₀| := by
  intro μX μP κ p₀
  have hconst : ∀ z : Circle12, h z = h (circle12Equiv 0) := fun z ↦ by
    have horb : z ∈ MulAction.orbit (CircleRot 12) (circle12Equiv 0) := by
      rw [orbit_circleRot12_eq_univ]; trivial
    obtain ⟨g, rfl⟩ := horb
    exact (isInvariant_iff.1 hh_inv) g (circle12Equiv 0)
  have hfst : ∀ z : Circle12, (Prod.fst ∘ h) z = (h (circle12Equiv 0)).1 :=
    fun z ↦ congrArg Prod.fst (hconst z)
  have hsnd : ∀ z : Circle12, (Prod.snd ∘ h) z = p₀ :=
    fun z ↦ congrArg Prod.snd (hconst z)
  set y₀ : ZMod 12 := (h (circle12Equiv 0)).1
  have hμX_prob : IsProbabilityMeasure μX := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by norm_num), sum_circle12Prob,
      ENNReal.ofReal_one]⟩
  have hacc : accCls μX circle12Label (Prod.fst ∘ h) = 1 / 12 := by
    rw [accCls_def,
      integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_fintype Integrable.of_finite, Fintype.sum_equiv circle12Equiv.symm _
        (fun k ↦ (ENNReal.ofReal (circle12Prob (circle12Equiv k))).toReal •
          {z : Circle12 | circle12Label z = (Prod.fst ∘ h) z}.indicator (1 : Circle12 → ℝ)
            (circle12Equiv k)) (fun z ↦ by simp)]
    have heq : ∀ k : ZMod 12,
        (ENNReal.ofReal (circle12Prob (circle12Equiv k))).toReal •
          {z : Circle12 | circle12Label z = (Prod.fst ∘ h) z}.indicator (1 : Circle12 → ℝ)
            (circle12Equiv k) =
          if k = y₀ then (1 / 12 : ℝ) else 0 := fun k ↦ by
      simp only [hfst, circle12Prob_apply,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 12)]
      by_cases hk : k = y₀
      · simp [hk, circle12Label, smul_eq_mul]
      · simp [hk, circle12Label, smul_eq_mul]
    simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have herr : errCls μX circle12Label (Prod.fst ∘ h) = 11 / 12 := by
    have hsum := accCls_add_errCls μX (hm := MeasurableSet.of_discrete) (f := circle12Label)
      (h := Prod.fst ∘ h)
    linarith
  have herr_ne : errCls μX circle12Label (Prod.fst ∘ h) ≠ 1 / 12 := by
    rw [herr]; norm_num
  have hdiss : minorityOrbitDissent
      (orbitMeasure Measure.count (stabilizerInvWeight (CircleRot 12)))
      circle12Prob circle12Label (circle12Equiv 0) = 11 / 12 := by
    rw [minorityOrbitDissent_def]
    have hterm : ∀ y : ZMod 12,
        (∫ z, circle12Prob z * {w : Circle12 | circle12Label w ≠ y}.indicator (1 : Circle12 → ℝ) z
          ∂orbitMeasure Measure.count (stabilizerInvWeight (CircleRot 12)) (circle12Equiv 0)) =
          11 / 12 := fun y ↦ by
      rw [orbitMeasure_stabilizerInvWeight_eq, orbit_circleRot12_eq_univ, Measure.restrict_univ,
        integral_fintype Integrable.of_finite, Fintype.sum_equiv circle12Equiv.symm _
          (fun k ↦ circle12Prob (circle12Equiv k) *
            {w : Circle12 | circle12Label w ≠ y}.indicator (1 : Circle12 → ℝ) (circle12Equiv k))
          (fun z ↦ by simp)]
      have heq : ∀ k : ZMod 12,
          circle12Prob (circle12Equiv k) *
            {w : Circle12 | circle12Label w ≠ y}.indicator (1 : Circle12 → ℝ) (circle12Equiv k) =
            (1 / 12 : ℝ) - if k = y then (1 / 12 : ℝ) else 0 := fun k ↦ by
        by_cases hk : k = y <;> simp [hk, circle12Label]
      simp only [heq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]
      norm_num
    simp_rw [hterm]
    exact Finset.sup'_const Finset.univ_nonempty (11 / 12 : ℝ)
  have hμP_eq : μP = Measure.dirac p₀ := by
    have heq : Prod.snd ∘ h = fun _ ↦ p₀ := funext hsnd
    dsimp only [μP]
    rw [heq, Measure.map_const, measure_univ, one_smul]
  have hmass : discreteFiberMass circle12Prob (Prod.snd ∘ h) p₀ = 1 := by
    rw [discreteFiberMass_apply]
    have hcongr : ∀ z : Circle12, ({(Prod.snd ∘ h) z} : Set ℝ).indicator
        (fun _ ↦ circle12Prob z) p₀ = circle12Prob z := fun z ↦ by
      rw [hsnd z, Set.indicator_of_mem (mem_singleton_iff.2 rfl)]
    simp_rw [hcongr]
    exact sum_circle12Prob
  have hdens : ∀ z : Circle12, discreteFiberDensity circle12Prob (Prod.snd ∘ h) p₀ z = 1 / 12 :=
    fun z ↦ by rw [discreteFiberDensity_of_eq _ _ (hsnd z), hmass, div_one, circle12Prob_apply]
  have hκ_eq : κ p₀ = μX := by
    ext B hB
    dsimp only [κ]
    rw [discreteFiberMeasure_def, withDensity_apply _ hB, withDensity_apply _ hB]
    congr 1
    ext z
    rw [hdens z, circle12Prob_apply]
  have hece_eq : ece μP κ circle12Label h = |1 / 12 - p₀| := by
    rw [ece_def, hμP_eq, integral_dirac, fiberAcc_def, hκ_eq, hacc]
  have hthm2 : ∫ p in Icc (0 : ℝ) (1 / 12 : ℝ), (1 / 12 - p) ∂μP ≤ ece μP κ circle12Label h := by
    let _ : TopologicalSpace (ZMod 12) := ⊥
    have : DiscreteTopology (ZMod 12) := ⟨rfl⟩
    let _ : MeasurableSpace (ZMod 12) := ⊤
    have : BorelSpace (ZMod 12) := ⟨by symm; exact borel_eq_top_of_discrete⟩
    have hae_dirac : ∀ᵐ p ∂μP, p = p₀ := by
      rw [hμP_eq, ae_iff]
      have hcomp : {p : ℝ | ¬ p = p₀} = ({p₀} : Set ℝ)ᶜ := rfl
      rw [hcomp, Measure.dirac_apply' _ (measurableSet_singleton p₀).compl]
      simp
    have hprob_μP : IsProbabilityMeasure μP := ⟨by rw [hμP_eq]; simp⟩
    have hprob_κ : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p) := by
      filter_upwards [hae_dirac] with p hp
      rw [hp, hκ_eq]
      exact hμX_prob
    have hdiss_fib :
        ∫ x in ({circle12Equiv 0} : Set Circle12),
            minorityOrbitDissent (orbitMeasure Measure.count (stabilizerInvWeight (CircleRot 12)))
              (discreteFiberDensity circle12Prob (Prod.snd ∘ h) p₀) circle12Label x
            ∂Measure.count.restrict ({circle12Equiv 0} : Set Circle12) = 11 / 12 := by
      rw [Measure.restrict_restrict MeasurableSet.of_discrete, inter_self,
        ← integral_indicator MeasurableSet.of_discrete, integral_count,
        ← Finset.sum_subset (Finset.subset_univ ({circle12Equiv 0} : Finset Circle12))]
      · rw [Finset.sum_singleton, Set.indicator_of_mem (mem_singleton _)]
        have hd_eq : discreteFiberDensity circle12Prob (Prod.snd ∘ h) p₀ = circle12Prob :=
          funext hdens
        rw [hd_eq, hdiss]
      · intro z _ hz
        have hnz : z ∉ ({circle12Equiv 0} : Set Circle12) := by
          simpa using hz
        rw [Set.indicator_of_notMem hnz]
    refine ece_ge_integral_sub_of_fiber_minorityOrbitDissent (G := CircleRot 12) (X := Circle12)
      (Y := ZMod 12) hprob_κ (Fp := fun _ ↦ {circle12Equiv 0}) (μFp := fun _ ↦ Measure.count)
      (νp := fun _ ↦ Measure.count.restrict {circle12Equiv 0}) (μG := Measure.count)
      (αp := fun _ ↦ stabilizerInvWeight (CircleRot 12))
      (qp := fun p ↦ discreteFiberDensity circle12Prob (Prod.snd ∘ h) p)
      Measurable.of_discrete Measurable.of_discrete (hh_inv.comp Prod.fst)
      ((aestronglyMeasurable_const (b := fiberAcc κ circle12Label (Prod.fst ∘ h) p₀)).congr
        (hae_dirac.mono fun p hp ↦ by rw [hp]))
      (by
        rw [hμP_eq]
        exact integrable_dirac (by simp))
      (m := 1 / 12) ?_
    filter_upwards [hae_dirac] with p hp
    rw [hp]
    refine ⟨discreteFiberMeasure_def _ _ p₀, isOrbitDecomposition_circleRot12,
      Measurable.of_discrete, fun z ↦ by rw [hdens z]; norm_num, Integrable.of_finite, ?_⟩
    rw [hdiss_fib]
    norm_num
  exact ⟨hconst, hdiss, hacc, herr, herr_ne, hthm2, hece_eq⟩

end Circle12Example

end CircleSymmetries

end Papers.arxiv_2510_21691
