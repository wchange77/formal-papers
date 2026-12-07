module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin K Tapley, "On the preservation of
   second integrals by Runge-Kutta methods", arXiv:2105.10929, https://arxiv.org/abs/2105.10929.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10929.HigherIntegrals

/-!
# Worked Affine and Rational Examples from Tapley (`arXiv:2105.10929v1`)

This module formalizes Examples 1–5 from Sections 2–3.1 of Tapley (`arXiv:2105.10929v1`):

1. **Example 1 (``, lines 137–167)**: 2D polynomial ODE with three linear Darboux
   polynomials `x + y`, `x - y`, `y`, rational first integral `(x + y)(x - y)³ / y`, and
   exact zero-level-set preservation under Ralston's second-order explicit Runge–Kutta method.
2. **Example 2 (``, lines 224–249)**: 2D Lotka–Volterra system with rational first
   integral `x / y` and explicit cubic discrete cofactor under the one-parameter second-order
   explicit Runge–Kutta family (`θ ≠ 0`).
3. **Example 3 (lines 251–275)**: 2D non-polynomial ODE with rational first integral
   `(x + y + α)/(x - y)` and explicit algebraic discrete cofactor under the two-stage
   second-order explicit Runge–Kutta family.
4. **Example 4 (``, lines 334–364)**: 3D rational ODE whose Forward Euler Jacobian
   determinant factors as `K₁ K₂ / D²`, revealing the common cofactor `(y h + y + z)/(y + z)`
   and rational first integral `(y + z)/(x + y)`.
5. **Example 5 (``, lines 397–419)**: 3D Lotka–Volterra system with linear Darboux
   polynomial `x₁ + x₂ + x₃` of constant cofactor `b` and iteration-index-dependent Forward
   Euler invariant `(1 + b h)^(-k)(x₁ + x₂ + x₃)`.
-/

@[expose] public section

namespace Papers.arxiv_2105_10929

open scoped Matrix
open ButcherTableau Filter Topology

/-! ### Example 1: Planar Quadratic ODE under Ralston's Method (``) -/

section Example1Ralston

/-- Vector field of Example 1 (`\eqref{ralston}`):
`dx/dt = x² + 2xy + 3y²`, `dy/dt = 2y(2x + y)`. -/
def ralstonField (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 ^ 2 + 2 * x 0 * x 1 + 3 * x 1 ^ 2, 2 * x 1 * (2 * x 0 + x 1)]

/-- Ralston's two-stage second-order explicit Runge–Kutta Butcher tableau:
`c = (0, 2/3)ᵀ`, `a₂₁ = 2/3`, `b = (1/4, 3/4)ᵀ`. -/
noncomputable def ralstonTableau : ButcherTableau 2 where
  nodes := ![0, 2 / 3]
  matrix := !![0, 0; 2 / 3, 0]
  weights := ![1 / 4, 3 / 4]

theorem ralstonTableau_isExplicit : ralstonTableau.IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [ralstonTableau] at hij ⊢

theorem ralstonTableau_isOrderTwo : ralstonTableau.IsOrderTwo := by
  rw [isOrderTwo_iff, isOrderOne_iff]
  refine ⟨?_, ?_⟩
  · simp [ralstonTableau, Fin.sum_univ_two]; norm_num
  · simp [ralstonTableau, Fin.sum_univ_two]; norm_num

/-- The three linear Darboux polynomials `p₁ = x + y`, `p₂ = x - y`, `p₃ = y` of Example 1
with cofactors `c₁ = x + 5y`, `c₂ = x - y`, `c₃ = 4x + 2y`. -/
theorem ralstonField_affineSecondIntegrals :
    IsSecondIntegral ralstonField (affineForm ![1, 1] 0) (fun x ↦ x 0 + 5 * x 1) ∧
    IsSecondIntegral ralstonField (affineForm ![1, -1] 0) (fun x ↦ x 0 - x 1) ∧
    IsSecondIntegral ralstonField (affineForm ![0, 1] 0) (fun x ↦ 4 * x 0 + 2 * x 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [isSecondIntegral_affineForm_iff]
    intro x
    simp [ralstonField, affineForm_apply, dotProduct, Fin.sum_univ_two]
    ring

/-- Example 1 first integral `H(x, y) = (x + y)(x - y)³ / y` on `{y ≠ 0}` and exact
discrete second-integral preservation by Ralston's method (``). -/
theorem example1_ralston_integrals :
    IsFirstIntegralOn {x : Fin 2 → ℝ | x 1 ≠ 0} ralstonField
      (fun x ↦ (x 0 + x 1) * (x 0 - x 1) ^ 3 / x 1) ∧
    (∀ h : ℝ,
      IsDiscreteSecondIntegral (ralstonTableau.explicitStep ralstonField h)
        (affineForm ![1, 1] 0)
        (fun x ↦ discreteAffineCofactor ralstonTableau h
          (fun i ↦ let g := ralstonTableau.explicitStages ralstonField h x; g i 0 + 5 * g i 1)) ∧
      IsDiscreteSecondIntegral (ralstonTableau.explicitStep ralstonField h)
        (affineForm ![1, -1] 0)
        (fun x ↦ discreteAffineCofactor ralstonTableau h
          (fun i ↦ let g := ralstonTableau.explicitStages ralstonField h x; g i 0 - g i 1)) ∧
      IsDiscreteSecondIntegral (ralstonTableau.explicitStep ralstonField h)
        (affineForm ![0, 1] 0)
        (fun x ↦ discreteAffineCofactor ralstonTableau h
          (fun i ↦ let g := ralstonTableau.explicitStages ralstonField h x;
            4 * g i 0 + 2 * g i 1))) := by
  obtain ⟨hp1, hp2, hp3⟩ := ralstonField_affineSecondIntegrals
  refine ⟨?_, ?_⟩
  · have hnum : IsSecondIntegral ralstonField
        (fun x ↦ affineForm ![1, 1] 0 x * (affineForm ![1, -1] 0 x) ^ 3)
        (fun x ↦ 4 * x 0 + 2 * x 1) := by
      have hp2_3 : IsSecondIntegral ralstonField
          (fun x ↦ (affineForm ![1, -1] 0 x) ^ 3)
          (fun x ↦ 3 * (x 0 - x 1)) := by
        have hsq := hp2.mul hp2
        have hcub := hsq.mul hp2
        convert hcub using 1 <;> ext x <;> ring
      have hmul := hp1.mul hp2_3
      convert hmul using 1
      ext x; ring
    have hdiv := hnum.div_isFirstIntegralOn hp3
    convert hdiv using 1
    · ext x
      simp [affineForm_apply, dotProduct, Fin.sum_univ_two]
    · ext x
      simp [affineForm_apply, dotProduct, Fin.sum_univ_two]
      ring
  · intro h
    exact ⟨isDiscreteSecondIntegral_explicitStep_affineForm ralstonTableau_isExplicit ralstonField
        hp1 h,
      isDiscreteSecondIntegral_explicitStep_affineForm ralstonTableau_isExplicit ralstonField
        hp2 h,
      isDiscreteSecondIntegral_explicitStep_affineForm ralstonTableau_isExplicit ralstonField
        hp3 h⟩

end Example1Ralston

/-! ### Example 2: 2D Lotka–Volterra System with Rational Integral (``) -/

section Example2LotkaVolterra2D

/-- Vector field of Example 2 (``): `dx/dt = x(x - y)`, `dy/dt = y(x - y)`. -/
def lv2DField (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 * (x 0 - x 1), x 1 * (x 0 - x 1)]

/-- Generic two-stage second-order explicit Runge–Kutta tableau parameterized by `θ`
(`\eqref{eg: LV}`): `c = (0, θ)ᵀ`, `a₂₁ = θ`, `b = (1 - 1/(2θ), 1/(2θ))ᵀ`. -/
noncomputable def rk2ThetaTableau (θ : ℝ) : ButcherTableau 2 where
  nodes := ![0, θ]
  matrix := !![0, 0; θ, 0]
  weights := ![1 - 1 / (2 * θ), 1 / (2 * θ)]

theorem rk2ThetaTableau_isExplicit (θ : ℝ) : (rk2ThetaTableau θ).IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [rk2ThetaTableau] at hij ⊢

theorem rk2ThetaTableau_isOrderTwo {θ : ℝ} (hθ : θ ≠ 0) : (rk2ThetaTableau θ).IsOrderTwo := by
  rw [isOrderTwo_iff, isOrderOne_iff]
  refine ⟨?_, ?_⟩
  · simp [rk2ThetaTableau, Fin.sum_univ_two]
  · simp [rk2ThetaTableau, Fin.sum_univ_two]
    field_simp [hθ]

/-- Classical specializations of the one-parameter two-stage second-order explicit Runge–Kutta
family `rk2ThetaTableau θ`: `θ = 1/2` gives the explicit midpoint tableau, `θ = 2/3` gives
Ralston's tableau, and `θ = 1` gives Heun's tableau. -/
theorem rk2ThetaTableau_specializations :
    rk2ThetaTableau (1 / 2) =
      { nodes := ![0, 1 / 2], matrix := !![0, 0; 1 / 2, 0], weights := ![0, 1] } ∧
    rk2ThetaTableau (2 / 3) = ralstonTableau ∧
    rk2ThetaTableau 1 = heunTableau := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    · fin_cases i <;> fin_cases j <;> simp [rk2ThetaTableau]
    · fin_cases i <;> simp [rk2ThetaTableau]
    · fin_cases i <;> simp [rk2ThetaTableau]
  · ext i j
    · fin_cases i <;> fin_cases j <;> simp [rk2ThetaTableau, ralstonTableau]
    · fin_cases i <;> simp [rk2ThetaTableau, ralstonTableau] <;> norm_num
    · fin_cases i <;> simp [rk2ThetaTableau, ralstonTableau]
  · ext i j
    · fin_cases i <;> fin_cases j <;>
        simp [rk2ThetaTableau, heunTableau_matrix_of_le, heunTableau_matrix_one_zero]
    · fin_cases i <;> simp [rk2ThetaTableau, heunTableau_weights_apply]
      norm_num
    · fin_cases i <;> simp [rk2ThetaTableau, heunTableau_nodes_zero, heunTableau_nodes_one]

/-- **Example 2 (``)**: on `lv2DField`, `x₀` and `x₁` are Darboux polynomials with
common cofactor `x₀ - x₁`, `H(x) = x₀ / x₁` is a continuous first integral on `{x₁ ≠ 0}`, and
for any `θ ≠ 0`, the two-stage second-order explicit Runge–Kutta method has explicit cubic
discrete cofactor `c̃(x) = 1 + (x₀ - x₁)h + (x₀ - x₁)²h² + (θ/2)(x₀ - x₁)³h³`, satisfies
`φ_h(x) = c̃(x) • x`, and preserves `H(x)`. -/
theorem example2_lv2D_rational_integral {θ : ℝ} (hθ : θ ≠ 0) (h : ℝ) :
    let cTilde : (Fin 2 → ℝ) → ℝ := fun x ↦
      1 + (x 0 - x 1) * h + (x 0 - x 1) ^ 2 * h ^ 2 + (θ / 2) * (x 0 - x 1) ^ 3 * h ^ 3
    IsFirstIntegralOn {x : Fin 2 → ℝ | x 1 ≠ 0} lv2DField (fun x ↦ x 0 / x 1) ∧
    (∀ x : Fin 2 → ℝ,
      discreteAffineCofactor (rk2ThetaTableau θ) h
        (fun i ↦ let g := (rk2ThetaTableau θ).explicitStages lv2DField h x; g i 0 - g i 1) =
        cTilde x) ∧
    (∀ x : Fin 2 → ℝ,
      (rk2ThetaTableau θ).explicitStep lv2DField h x = cTilde x • x) ∧
    (∀ x : Fin 2 → ℝ, x 1 ≠ 0 → cTilde x ≠ 0 →
      (rk2ThetaTableau θ).explicitStep lv2DField h x 0 /
        (rk2ThetaTableau θ).explicitStep lv2DField h x 1 = x 0 / x 1) := by
  intro cTilde
  have hp1 : IsSecondIntegral lv2DField (affineForm ![1, 0] 0) (fun y ↦ y 0 - y 1) := by
    rw [isSecondIntegral_affineForm_iff]
    intro y; simp [lv2DField, affineForm_apply, dotProduct, Fin.sum_univ_two]; ring
  have hp2 : IsSecondIntegral lv2DField (affineForm ![0, 1] 0) (fun y ↦ y 0 - y 1) := by
    rw [isSecondIntegral_affineForm_iff]
    intro y; simp [lv2DField, affineForm_apply, dotProduct, Fin.sum_univ_two]; ring
  have hstep_eq : ∀ x : Fin 2 → ℝ,
      (rk2ThetaTableau θ).explicitStep lv2DField h x = cTilde x • x := by
    intro x
    have hg0 : (rk2ThetaTableau θ).explicitStages lv2DField h x 0 = x := by
      rw [explicitStages_apply]
      simp
    have hg1 : (rk2ThetaTableau θ).explicitStages lv2DField h x 1 =
        x + (h * θ) • lv2DField x := by
      rw [explicitStages_apply]
      simp [rk2ThetaTableau, smul_smul]
    ext i
    rw [explicitStep_apply, stageOut_apply, Fin.sum_univ_two, hg0, hg1]
    match i with
    | 0 =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rk2ThetaTableau, lv2DField,
        Matrix.cons_val_zero, Matrix.cons_val_one, cTilde]
      field_simp [hθ]
      ring
    | 1 =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rk2ThetaTableau, lv2DField,
        Matrix.cons_val_zero, Matrix.cons_val_one, cTilde]
      field_simp [hθ]
      ring
  refine ⟨?_, ?_, hstep_eq, ?_⟩
  · have hfn : (fun x : Fin 2 → ℝ ↦ x 0 / x 1) =
        fun x ↦ affineForm ![1, 0] 0 x / affineForm ![0, 1] 0 x := by
      ext x
      rw [affineForm_apply, affineForm_apply, dotProduct, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp
    have hset : {x : Fin 2 → ℝ | x 1 ≠ 0} =
        {x : Fin 2 → ℝ | affineForm ![0, 1] 0 x ≠ 0} := by
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, affineForm_apply, dotProduct, Fin.sum_univ_two]
      simp
    rw [hfn, hset]
    exact hp1.div_isFirstIntegralOn hp2
  · intro x
    let g := (rk2ThetaTableau θ).explicitStages lv2DField h x
    have hg0 : g 0 = x := by
      dsimp only [g]
      rw [explicitStages_apply]
      simp
    have hg1 : g 1 = x + (h * θ) • lv2DField x := by
      dsimp only [g]
      rw [explicitStages_apply]
      simp [rk2ThetaTableau, smul_smul]
    let cVals : Fin 2 → ℝ := fun i ↦ g i 0 - g i 1
    have hcVals0 : cVals 0 = x 0 - x 1 := by
      change g 0 0 - g 0 1 = x 0 - x 1
      rw [hg0]
    have hcVals1 : cVals 1 =
        (x 0 + h * θ * (x 0 * (x 0 - x 1))) - (x 1 + h * θ * (x 1 * (x 0 - x 1))) := by
      change g 1 0 - g 1 1 = _
      rw [hg1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lv2DField,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    have hM_eq : discreteCofactorPencil (rk2ThetaTableau θ) h cVals =
        !![1, 0; -h * θ * (x 0 - x 1), 1] := by
      ext i j
      match i, j with
      | 0, 0 => simp [discreteCofactorPencil_apply, rk2ThetaTableau]
      | 0, 1 => simp [discreteCofactorPencil_apply, rk2ThetaTableau]
      | 1, 0 =>
        simp [discreteCofactorPencil_apply, rk2ThetaTableau, hcVals0]
        ring
      | 1, 1 => simp [discreteCofactorPencil_apply, rk2ThetaTableau]
    have hMinv : (discreteCofactorPencil (rk2ThetaTableau θ) h cVals)⁻¹ =
        !![1, 0; h * θ * (x 0 - x 1), 1] := by
      rw [hM_eq]
      apply Matrix.inv_eq_right_inv
      ext i j
      match i, j with
      | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
      | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]
      | 1, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
      | 1, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]
    change discreteAffineCofactor (rk2ThetaTableau θ) h cVals = cTilde x
    rw [discreteAffineCofactor_eq_dotProduct_mul, hMinv]
    simp only [dotProduct, Pi.mul_apply, Matrix.mulVec, rk2ThetaTableau, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Pi.one_apply, mul_one,
      hcVals0, hcVals1, cTilde]
    field_simp [hθ]
    ring
  · intro x hx1 hc
    rw [hstep_eq x]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hx1, hc]

end Example2LotkaVolterra2D

/-! ### Example 3: Non-Polynomial 2D ODE with Rational Integral (lines 251–275) -/

section Example3NonPolynomial2D

/-- Vector field of Example 3 (lines 251–255):
`dx/dt = (2x + α) / (x - y)^(3/2)`, `dy/dt = (2y + α) / (x - y)^(3/2)`. -/
noncomputable def nonPoly2DField (α : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(2 * x 0 + α) / (x 0 - x 1) ^ ((3 : ℝ) / 2),
    (2 * x 1 + α) / (x 0 - x 1) ^ ((3 : ℝ) / 2)]

private lemma example3_cTilde_eq_explicit {θ h d : ℝ} (hθ : 0 < θ) (hh : 0 < h) (hd : 0 < d) :
    let s0 : ℝ := d ^ ((3 : ℝ) / 2)
    let s1 : ℝ := (d + h * θ * (2 * d / s0)) ^ ((3 : ℝ) / 2)
    let a : ℝ := Real.sqrt (d + 2 * h * θ * d ^ (-(1 : ℝ) / 2))
    1 + h * ((1 - 1 / (2 * θ)) * (2 / s0) +
        (1 / (2 * θ)) * (1 + h * θ * (2 / s0)) * (2 / s1)) =
      (h * Real.sqrt d + a * ((d ^ ((3 : ℝ) / 2) + 2 * h) * θ - h)) /
        (a * θ * d ^ ((3 : ℝ) / 2)) := by
  have hd_ne : d ≠ 0 := hd.ne'
  have hs0_pos : 0 < d ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hd _
  have hsqrt_d_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hrpow32 : ∀ {u : ℝ}, 0 < u → u ^ ((3 : ℝ) / 2) = u * Real.sqrt u := fun {u} hu ↦ by
    have h32 : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [h32, Real.rpow_add hu, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hs0_eq : d ^ ((3 : ℝ) / 2) = d * Real.sqrt d := hrpow32 hd
  have hrpow_neg_half : d ^ (-(1 : ℝ) / 2) = (Real.sqrt d)⁻¹ := by
    rw [neg_div, Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow]
  have hu_pos : 0 < d + h * θ * (2 * d / d ^ ((3 : ℝ) / 2)) := by positivity
  have hu_eq : d + h * θ * (2 * d / d ^ ((3 : ℝ) / 2)) =
      d + 2 * h * θ * d ^ (-(1 : ℝ) / 2) := by
    rw [hs0_eq, hrpow_neg_half]
    field_simp [hd_ne, hsqrt_d_ne]
  have ha_eq : Real.sqrt (d + 2 * h * θ * d ^ (-(1 : ℝ) / 2)) =
      Real.sqrt (d + h * θ * (2 * d / d ^ ((3 : ℝ) / 2))) := by
    rw [← hu_eq]
  have ha_ne : Real.sqrt (d + 2 * h * θ * d ^ (-(1 : ℝ) / 2)) ≠ 0 := by
    rw [ha_eq]
    exact (Real.sqrt_pos.mpr hu_pos).ne'
  have hs1_eq : (d + h * θ * (2 * d / d ^ ((3 : ℝ) / 2))) ^ ((3 : ℝ) / 2) =
      (d + h * θ * (2 * d / d ^ ((3 : ℝ) / 2))) *
        Real.sqrt (d + 2 * h * θ * d ^ (-(1 : ℝ) / 2)) := by
    rw [hrpow32 hu_pos, ← ha_eq]
  have hfactor : d + h * θ * (2 * d / d ^ ((3 : ℝ) / 2)) =
      d * (1 + h * θ * (2 / d ^ ((3 : ℝ) / 2))) := by
    ring
  have h1_ne : 1 + h * θ * (2 / d ^ ((3 : ℝ) / 2)) ≠ 0 := by positivity
  have hterm2_eq :
      (1 + h * θ * (2 / d ^ ((3 : ℝ) / 2))) *
        (2 / (d + h * θ * (2 * d / d ^ ((3 : ℝ) / 2))) ^ ((3 : ℝ) / 2)) =
      2 / (d * Real.sqrt (d + 2 * h * θ * d ^ (-(1 : ℝ) / 2))) := by
    rw [hs1_eq, hfactor]
    field_simp [hd_ne, ha_ne, h1_ne]
  dsimp only
  rw [mul_assoc (1 / (2 * θ)), hterm2_eq, hs0_eq]
  generalize Real.sqrt d = r at hsqrt_d_ne ⊢
  generalize Real.sqrt (d + 2 * h * θ * d ^ (-(1 : ℝ) / 2)) = a at ha_ne ⊢
  have hθ_ne : θ ≠ 0 := hθ.ne'
  field_simp [hθ_ne, hd_ne, hsqrt_d_ne, ha_ne]
  ring

private lemma example3_discreteAffineCofactor_eq (α θ h : ℝ) (x : Fin 2 → ℝ) :
    let s0 : ℝ := (x 0 - x 1) ^ ((3 : ℝ) / 2)
    let s1 : ℝ := ((x 0 - x 1) + h * θ * (2 * (x 0 - x 1) / s0)) ^ ((3 : ℝ) / 2)
    discreteAffineCofactor (rk2ThetaTableau θ) h
      (fun i ↦ let g := (rk2ThetaTableau θ).explicitStages (nonPoly2DField α) h x;
        2 / (g i 0 - g i 1) ^ ((3 : ℝ) / 2)) =
      1 + h * ((1 - 1 / (2 * θ)) * (2 / s0) +
        (1 / (2 * θ)) * (1 + h * θ * (2 / s0)) * (2 / s1)) := by
  intro s0 s1
  let g := (rk2ThetaTableau θ).explicitStages (nonPoly2DField α) h x
  have hg0 : g 0 = x := by
    dsimp only [g]
    rw [explicitStages_apply]
    simp
  have hg1 : g 1 = x + (h * θ) • nonPoly2DField α x := by
    dsimp only [g]
    rw [explicitStages_apply]
    simp [rk2ThetaTableau, smul_smul]
  have hstage1 : x + (h * θ) • nonPoly2DField α x =
      ![x 0 + h * θ * ((2 * x 0 + α) / s0),
        x 1 + h * θ * ((2 * x 1 + α) / s0)] := by
    ext i
    fin_cases i <;> simp [nonPoly2DField, s0]
  let cVals : Fin 2 → ℝ := fun i ↦ 2 / (g i 0 - g i 1) ^ ((3 : ℝ) / 2)
  have hcVals0 : cVals 0 = 2 / s0 := by
    change 2 / (g 0 0 - g 0 1) ^ ((3 : ℝ) / 2) = 2 / s0
    rw [hg0]
  have hcVals1 : cVals 1 = 2 / s1 := by
    change 2 / (g 1 0 - g 1 1) ^ ((3 : ℝ) / 2) = 2 / s1
    rw [hg1, hstage1]
    have harith : (x 0 + h * θ * ((2 * x 0 + α) / s0)) -
        (x 1 + h * θ * ((2 * x 1 + α) / s0)) =
        (x 0 - x 1) + h * θ * (2 * (x 0 - x 1) / s0) := by ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, harith]
    rfl
  have hM_eq : discreteCofactorPencil (rk2ThetaTableau θ) h cVals =
      !![1, 0; -h * θ * (2 / s0), 1] := by
    ext i j
    match i, j with
    | 0, 0 => simp [discreteCofactorPencil_apply, rk2ThetaTableau]
    | 0, 1 => simp [discreteCofactorPencil_apply, rk2ThetaTableau]
    | 1, 0 =>
      simp [discreteCofactorPencil_apply, rk2ThetaTableau, hcVals0]
      ring
    | 1, 1 => simp [discreteCofactorPencil_apply, rk2ThetaTableau]
  have hMinv : (discreteCofactorPencil (rk2ThetaTableau θ) h cVals)⁻¹ =
      !![1, 0; h * θ * (2 / s0), 1] := by
    rw [hM_eq]
    apply Matrix.inv_eq_right_inv
    ext i j
    match i, j with
    | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
    | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]
    | 1, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
    | 1, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]
  change discreteAffineCofactor (rk2ThetaTableau θ) h cVals = _
  rw [discreteAffineCofactor_eq_dotProduct_mul, hMinv]
  simp only [dotProduct, Pi.mul_apply, Matrix.mulVec, rk2ThetaTableau, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Pi.one_apply, mul_one,
    hcVals0, hcVals1]
  ring

/-- **Example 3**: on `{x : Fin 2 → ℝ | 0 < x 0 - x 1}`, `p₁(x) = x₀ + x₁ + α` and
`p₂(x) = x₀ - x₁` are affine second integrals of `nonPoly2DField α` with common cofactor
`c(x) = 2 / (x₀ - x₁)^(3/2)`, so `H(x) = (x₀ + x₁ + α)/(x₀ - x₁)` is a first integral on
`{x₀ - x₁ > 0}`; moreover, for any `θ > 0` and `h > 0`, the generic two-stage second-order
explicit Runge–Kutta method `rk2ThetaTableau θ` preserves both `p₁` and `p₂` with the same
discrete cofactor (matching both the explicit algebraic formula and `discreteAffineCofactor`),
which is positive whenever `1 / 2 ≤ θ`, and preserves `H(x)` whenever `cTilde ≠ 0`. -/
theorem example3_nonPoly2D_rational_integral (α : ℝ) :
    IsSecondIntegralOn {x : Fin 2 → ℝ | 0 < x 0 - x 1}
      (nonPoly2DField α) (affineForm ![1, 1] α)
      (fun x ↦ 2 / (x 0 - x 1) ^ ((3 : ℝ) / 2)) ∧
    IsSecondIntegralOn {x : Fin 2 → ℝ | 0 < x 0 - x 1}
      (nonPoly2DField α) (affineForm ![1, -1] 0)
      (fun x ↦ 2 / (x 0 - x 1) ^ ((3 : ℝ) / 2)) ∧
    IsFirstIntegralOn {x : Fin 2 → ℝ | 0 < x 0 - x 1}
      (nonPoly2DField α) (fun x ↦ (x 0 + x 1 + α) / (x 0 - x 1)) ∧
    (∀ {θ h : ℝ}, 0 < θ → 0 < h → ∀ {x : Fin 2 → ℝ}, 0 < x 0 - x 1 →
      let φ := (rk2ThetaTableau θ).explicitStep (nonPoly2DField α) h
      let s0 : ℝ := (x 0 - x 1) ^ ((3 : ℝ) / 2)
      let s1 : ℝ := ((x 0 - x 1) + h * θ * (2 * (x 0 - x 1) / s0)) ^ ((3 : ℝ) / 2)
      let a : ℝ := Real.sqrt ((x 0 - x 1) + 2 * h * θ * (x 0 - x 1) ^ (-(1 : ℝ) / 2))
      let cTilde : ℝ :=
        1 + h * ((1 - 1 / (2 * θ)) * (2 / s0) +
          (1 / (2 * θ)) * (1 + h * θ * (2 / s0)) * (2 / s1))
      affineForm ![1, 1] α (φ x) = cTilde * affineForm ![1, 1] α x ∧
      affineForm ![1, -1] 0 (φ x) = cTilde * affineForm ![1, -1] 0 x ∧
      (1 / 2 ≤ θ → 0 < cTilde) ∧
      (cTilde ≠ 0 → (φ x 0 + φ x 1 + α) / (φ x 0 - φ x 1) = (x 0 + x 1 + α) / (x 0 - x 1)) ∧
      cTilde =
        (h * Real.sqrt (x 0 - x 1) + a * (((x 0 - x 1) ^ ((3 : ℝ) / 2) + 2 * h) * θ - h)) /
          (a * θ * (x 0 - x 1) ^ ((3 : ℝ) / 2)) ∧
      discreteAffineCofactor (rk2ThetaTableau θ) h
        (fun i ↦ let g := (rk2ThetaTableau θ).explicitStages (nonPoly2DField α) h x;
          2 / (g i 0 - g i 1) ^ ((3 : ℝ) / 2)) = cTilde) := by
  have hp1 : IsSecondIntegralOn {x : Fin 2 → ℝ | 0 < x 0 - x 1}
      (nonPoly2DField α) (affineForm ![1, 1] α)
      (fun x ↦ 2 / (x 0 - x 1) ^ ((3 : ℝ) / 2)) := by
    refine ⟨fun x _ ↦ differentiable_affineForm ![1, 1] α x, fun x _ ↦ ?_⟩
    rw [fderiv_affineForm_apply]
    simp only [nonPoly2DField, affineForm_apply, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    ring
  have hp2 : IsSecondIntegralOn {x : Fin 2 → ℝ | 0 < x 0 - x 1}
      (nonPoly2DField α) (affineForm ![1, -1] 0)
      (fun x ↦ 2 / (x 0 - x 1) ^ ((3 : ℝ) / 2)) := by
    refine ⟨fun x _ ↦ differentiable_affineForm ![1, -1] 0 x, fun x _ ↦ ?_⟩
    rw [fderiv_affineForm_apply]
    simp only [nonPoly2DField, affineForm_apply, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul, add_zero]
    ring
  refine ⟨hp1, hp2, ?_, ?_⟩
  · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hx_ne : x 0 - x 1 ≠ 0 := ne_of_gt hx
      fun_prop (disch := exact hx_ne)
    · have hfn : (fun y : Fin 2 → ℝ ↦ (y 0 + y 1 + α) / (y 0 - y 1)) =
          fun y ↦ affineForm ![1, 1] α y / affineForm ![1, -1] 0 y := by
        ext y
        rw [affineForm_apply, affineForm_apply, dotProduct, dotProduct,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [sub_eq_add_neg]
      have hp2_ne : affineForm ![1, -1] 0 x ≠ 0 := by
        rw [affineForm_apply, dotProduct, Fin.sum_univ_two]
        simpa [sub_eq_add_neg] using ne_of_gt hx
      have hquot : HasFDerivAt
          (fun y : Fin 2 → ℝ ↦ affineForm ![1, 1] α y / affineForm ![1, -1] 0 y)
          (((affineForm ![1, -1] 0 x)⁻¹ • fderiv ℝ (affineForm ![1, 1] α) x) +
            (affineForm ![1, 1] α x •
              ((ContinuousLinearMap.toSpanSingleton ℝ
                (-((affineForm ![1, -1] 0 x) ^ 2)⁻¹)).comp
                (fderiv ℝ (affineForm ![1, -1] 0) x)))) x := by
        have hd1 := (differentiable_affineForm ![1, 1] α x).hasFDerivAt
        have hd2 := (hasFDerivAt_inv hp2_ne).comp x
          (differentiable_affineForm ![1, -1] 0 x).hasFDerivAt
        simpa [div_eq_mul_inv, add_comm] using hd1.fun_mul hd2
      rw [hfn, hquot.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hp1.2 x hx, hp2.2 x hx]
      have hx_ne : x 0 - x 1 ≠ 0 := ne_of_gt hx
      rw [affineForm_apply, affineForm_apply, dotProduct, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul, add_zero]
      field_simp [hx_ne]
      ring
  · intro θ h hθ hh x hx φ s0 s1 a cTilde
    have hg0 : (rk2ThetaTableau θ).explicitStages (nonPoly2DField α) h x 0 = x := by
      rw [explicitStages_apply]
      simp
    have hg1 : (rk2ThetaTableau θ).explicitStages (nonPoly2DField α) h x 1 =
        x + (h * θ) • nonPoly2DField α x := by
      rw [explicitStages_apply]
      simp [rk2ThetaTableau, smul_smul]
    have hs0_ne : s0 ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hs1_pos_base : 0 < (x 0 - x 1) + h * θ * (2 * (x 0 - x 1) / s0) := by
      have hs0_pos : 0 < s0 := Real.rpow_pos_of_pos hx _
      positivity
    have hs1_ne : s1 ≠ 0 := (Real.rpow_pos_of_pos hs1_pos_base _).ne'
    have hstage1 : x + (h * θ) • nonPoly2DField α x =
        ![x 0 + h * θ * ((2 * x 0 + α) / s0),
          x 1 + h * θ * ((2 * x 1 + α) / s0)] := by
      ext i
      fin_cases i
      · simp [nonPoly2DField, s0]
      · simp [nonPoly2DField, s0]
    have hf1_0 : nonPoly2DField α (x + (h * θ) • nonPoly2DField α x) 0 =
        (2 * (x 0 + h * θ * ((2 * x 0 + α) / s0)) + α) / s1 := by
      rw [hstage1]
      have harith : (x 0 + h * θ * ((2 * x 0 + α) / s0)) -
          (x 1 + h * θ * ((2 * x 1 + α) / s0)) =
          x 0 - x 1 + h * θ * (2 * (x 0 - x 1) / s0) := by ring
      simp only [nonPoly2DField, Matrix.cons_val_zero, Matrix.cons_val_one, harith]
      rfl
    have hf1_1 : nonPoly2DField α (x + (h * θ) • nonPoly2DField α x) 1 =
        (2 * (x 1 + h * θ * ((2 * x 1 + α) / s0)) + α) / s1 := by
      rw [hstage1]
      have harith : (x 0 + h * θ * ((2 * x 0 + α) / s0)) -
          (x 1 + h * θ * ((2 * x 1 + α) / s0)) =
          x 0 - x 1 + h * θ * (2 * (x 0 - x 1) / s0) := by ring
      simp only [nonPoly2DField, Matrix.cons_val_zero, Matrix.cons_val_one, harith]
      rfl
    have hf0_0 : nonPoly2DField α x 0 = (2 * x 0 + α) / s0 := by
      simp [nonPoly2DField, s0]
    have hf0_1 : nonPoly2DField α x 1 = (2 * x 1 + α) / s0 := by
      simp [nonPoly2DField, s0]
    have hp1_val_step : φ x 0 + φ x 1 + α = cTilde * (x 0 + x 1 + α) := by
      dsimp only [φ]
      rw [explicitStep_apply, stageOut_apply, Fin.sum_univ_two, hg0, hg1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, rk2ThetaTableau,
        Matrix.cons_val_zero, Matrix.cons_val_one, hf0_0, hf0_1, hf1_0, hf1_1]
      dsimp only [cTilde]
      field_simp [hθ.ne', hs0_ne, hs1_ne]
      ring
    have hp2_val_step : φ x 0 - φ x 1 = cTilde * (x 0 - x 1) := by
      dsimp only [φ]
      rw [explicitStep_apply, stageOut_apply, Fin.sum_univ_two, hg0, hg1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, rk2ThetaTableau,
        Matrix.cons_val_zero, Matrix.cons_val_one, hf0_0, hf0_1, hf1_0, hf1_1]
      dsimp only [cTilde]
      field_simp [hθ.ne', hs0_ne, hs1_ne]
      ring
    have hp1_step : affineForm ![1, 1] α (φ x) = cTilde * affineForm ![1, 1] α x := by
      rw [affineForm_apply, affineForm_apply, dotProduct, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      exact hp1_val_step
    have hp2_step : affineForm ![1, -1] 0 (φ x) = cTilde * affineForm ![1, -1] 0 x := by
      rw [affineForm_apply, affineForm_apply, dotProduct, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul, add_zero,
        ← sub_eq_add_neg]
      exact hp2_val_step
    have hc_pos : 1 / 2 ≤ θ → 0 < cTilde := fun hθ_half ↦ by
      have hw0 : 0 ≤ 1 - 1 / (2 * θ) := by
        have h1 : 1 / (2 * θ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        linarith
      have ha1 : 0 < 2 / s0 := by
        have hs0_pos : 0 < s0 := Real.rpow_pos_of_pos hx _
        positivity
      have ha2 : 0 < 2 / s1 := by
        have hs1_pos : 0 < s1 := Real.rpow_pos_of_pos hs1_pos_base _
        positivity
      have hterm1 : 0 ≤ (1 - 1 / (2 * θ)) * (2 / s0) := mul_nonneg hw0 (le_of_lt ha1)
      have hterm2 : 0 < (1 / (2 * θ)) * (1 + h * θ * (2 / s0)) * (2 / s1) := by positivity
      dsimp only [cTilde]
      nlinarith
    have hx_ne : x 0 - x 1 ≠ 0 := ne_of_gt hx
    have hfirst : cTilde ≠ 0 →
        (φ x 0 + φ x 1 + α) / (φ x 0 - φ x 1) = (x 0 + x 1 + α) / (x 0 - x 1) := fun hc_ne ↦ by
      rw [hp1_val_step, hp2_val_step]
      field_simp [hc_ne, hx_ne]
    exact ⟨hp1_step, hp2_step, hc_pos, hfirst,
      example3_cTilde_eq_explicit hθ hh hx,
      example3_discreteAffineCofactor_eq α θ h x⟩

/-- Counterexample to the literal `a(x)` formula in `AffineDPs.tex` (line 271), where
`(x - y)^(1/2)` appears instead of `(x - y)` inside the outer square root: at `α = 0`, `θ = 1`,
`h = 1`, and `x = ![4, 0]`, the literal formula gives `9/8 + 1/(4√3)` whereas the actual
discrete cofactor of `p₂(x) = x - y` is `9/8 + 1/(4√5)`. -/
theorem example3_literal_a_counterexample :
    let x : Fin 2 → ℝ := ![4, 0]
    let φ := (rk2ThetaTableau 1).explicitStep (nonPoly2DField 0) 1
    let aLit : ℝ :=
      Real.sqrt ((x 0 - x 1) ^ ((1 : ℝ) / 2) + 2 * 1 * 1 * (x 0 - x 1) ^ (-(1 : ℝ) / 2))
    let cLit : ℝ :=
      (1 * Real.sqrt (x 0 - x 1) +
        aLit * (((x 0 - x 1) ^ ((3 : ℝ) / 2) + 2 * 1) * 1 - 1)) /
        (aLit * 1 * (x 0 - x 1) ^ ((3 : ℝ) / 2))
    0 < x 0 - x 1 ∧ affineForm ![1, -1] 0 (φ x) ≠ cLit * affineForm ![1, -1] 0 x := by
  intro x φ aLit cLit
  have hx_diff : x 0 - x 1 = 4 := by norm_num [x]
  have hx_pos : 0 < x 0 - x 1 := by rw [hx_diff]; norm_num
  refine ⟨hx_pos, ?_⟩
  obtain ⟨_, hp2_step, _, _, hc_eq, _⟩ :=
    (example3_nonPoly2D_rational_integral 0).2.2.2
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hx_pos
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4_half : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow, hsqrt4]
  have h4_neg_half : (4 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 2 := by
    rw [neg_div, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, hsqrt4]
    norm_num
  have h4_three_halves : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, h4_half]
    norm_num
  have haLit : aLit = Real.sqrt 3 := by
    dsimp only [aLit]
    rw [hx_diff, h4_half, h4_neg_half]
    norm_num
  have haTrue : Real.sqrt ((x 0 - x 1) + 2 * 1 * 1 * (x 0 - x 1) ^ (-(1 : ℝ) / 2)) =
      Real.sqrt 5 := by
    rw [hx_diff, h4_neg_half]
    norm_num
  have hp2_x : affineForm ![1, -1] 0 x = 4 := by
    rw [affineForm_apply, dotProduct, Fin.sum_univ_two]
    norm_num [x]
  intro hEq
  rw [hp2_step, hc_eq, hp2_x] at hEq
  have hc_eq' := mul_right_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) hEq
  dsimp only [cLit] at hc_eq'
  rw [haTrue, haLit, hx_diff, hsqrt4, h4_three_halves] at hc_eq'
  have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs5, hs3] at hc_eq'
  have hsqrt_eq : Real.sqrt 3 = Real.sqrt 5 := by linarith
  have hsq : Real.sqrt 3 ^ 2 = Real.sqrt 5 ^ 2 := by rw [hsqrt_eq]
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end Example3NonPolynomial2D

/-! ### Example 4: Rational 3D ODE and Jacobian Determinant Factorization (``) -/

section Example4Rational3D

/-- Vector field of Example 4 (`\eqref{ratode}`):
`dx/dt = x - y + z`, `dy/dt = (2y² - x z - z²) / (y + z)`,
`dz/dt = (z² + z(x + y) - y²) / (y + z)`. -/
noncomputable def ratOde3DField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 - x 1 + x 2,
    (2 * x 1 ^ 2 - x 0 * x 2 - x 2 ^ 2) / (x 1 + x 2),
    (x 2 ^ 2 + x 2 * (x 0 + x 1) - x 1 ^ 2) / (x 1 + x 2)]

private lemma ratOde3DField_coord0_hasFDerivAt (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 - y 1 + y 2)
      ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) -
        (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
  ((hasFDerivAt_apply (0 : Fin 3) x).sub (hasFDerivAt_apply (1 : Fin 3) x)).add
    (hasFDerivAt_apply (2 : Fin 3) x)

private lemma ratOde3DField_coord1_hasFDerivAt {x : Fin 3 → ℝ} (hD : x 1 + x 2 ≠ 0) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ ratOde3DField y 1)
      ((-x 2 / (x 1 + x 2)) • (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        ((4 * x 1 * (x 1 + x 2) - (2 * x 1 ^ 2 - x 0 * x 2 - x 2 ^ 2)) / (x 1 + x 2) ^ 2) •
          (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        (((-x 0 - 2 * x 2) * (x 1 + x 2) - (2 * x 1 ^ 2 - x 0 * x 2 - x 2 ^ 2)) /
          (x 1 + x 2) ^ 2) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) x := by
  have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply 0 x
  have hp1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply 1 x
  have hp2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2)
      (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply 2 x
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 * y 1)
      ((2 * x 1) • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    (hp1.fun_mul hp1).congr_fderiv (by
      ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring)
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 * y 2)
      (x 2 • (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        x 0 • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    (hp0.fun_mul hp2).congr_fderiv (by
      ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring)
  have h3 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2 * y 2)
      ((2 * x 2) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    (hp2.fun_mul hp2).congr_fderiv (by
      ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring)
  have h1c : HasFDerivAt (fun y : Fin 3 → ℝ ↦ 2 * (y 1 * y 1))
      ((2 : ℝ) • ((2 * x 1) • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) x :=
    h1.const_smul (2 : ℝ)
  have h12 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ 2 * (y 1 * y 1) - y 0 * y 2)
      ((2 : ℝ) • ((2 * x 1) • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) -
        (x 2 • (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
          x 0 • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) x :=
    h1c.fun_sub h2
  have hnum : HasFDerivAt (fun y : Fin 3 → ℝ ↦ 2 * (y 1 * y 1) - y 0 * y 2 - y 2 * y 2)
      (((2 : ℝ) • ((2 * x 1) • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) -
        (x 2 • (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
          x 0 • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) -
        ((2 * x 2) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) x :=
    h12.fun_sub h3
  have hnum' : HasFDerivAt (fun y : Fin 3 → ℝ ↦ 2 * y 1 ^ 2 - y 0 * y 2 - y 2 ^ 2)
      (((2 : ℝ) • ((2 * x 1) • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) -
        (x 2 • (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
          x 0 • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) -
        ((2 * x 2) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) x := by
    have heq : (fun y : Fin 3 → ℝ ↦ 2 * y 1 ^ 2 - y 0 * y 2 - y 2 ^ 2) =
        fun y : Fin 3 → ℝ ↦ 2 * (y 1 * y 1) - y 0 * y 2 - y 2 * y 2 := by
      ext y; ring
    rw [heq]
    exact hnum
  have hden : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 + y 2)
      ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    hp1.fun_add hp2
  have hinv := (hasFDerivAt_inv hD).comp x hden
  have hm := hnum'.fun_mul hinv
  have hev : (fun y : Fin 3 → ℝ ↦ ratOde3DField y 1) =ᶠ[nhds x]
      fun y : Fin 3 → ℝ ↦ (2 * y 1 ^ 2 - y 0 * y 2 - y 2 ^ 2) * (y 1 + y 2)⁻¹ :=
    Filter.Eventually.of_forall fun y ↦ by
      simp only [ratOde3DField, Matrix.cons_val_one, Matrix.cons_val_zero, div_eq_mul_inv]
  refine (hm.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
    smul_eq_mul]
  field_simp [hD]
  ring

private lemma ratOde3DField_coord2_hasFDerivAt {x : Fin 3 → ℝ} (hD : x 1 + x 2 ≠ 0) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ ratOde3DField y 2)
      ((x 2 / (x 1 + x 2)) • (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        (((x 2 - 2 * x 1) * (x 1 + x 2) - (x 2 ^ 2 + x 2 * (x 0 + x 1) - x 1 ^ 2)) /
          (x 1 + x 2) ^ 2) • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        (((2 * x 2 + x 0 + x 1) * (x 1 + x 2) - (x 2 ^ 2 + x 2 * (x 0 + x 1) - x 1 ^ 2)) /
          (x 1 + x 2) ^ 2) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) x := by
  have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply 0 x
  have hp1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply 1 x
  have hp2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2)
      (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply 2 x
  have hp01 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 + y 1)
      ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    hp0.fun_add hp1
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2 * y 2)
      ((2 * x 2) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    (hp2.fun_mul hp2).congr_fderiv (by
      ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring)
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2 * (y 0 + y 1))
      ((x 0 + x 1) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        x 2 • ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
          (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) x :=
    (hp2.fun_mul hp01).congr_fderiv (by
      ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring)
  have h3 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 * y 1)
      ((2 * x 1) • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    (hp1.fun_mul hp1).congr_fderiv (by
      ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring)
  have h12 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2 * y 2 + y 2 * (y 0 + y 1))
      ((2 * x 2) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        ((x 0 + x 1) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
          x 2 • ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
            (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)))) x :=
    h1.fun_add h2
  have hnum : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2 * y 2 + y 2 * (y 0 + y 1) - y 1 * y 1)
      (((2 * x 2) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        ((x 0 + x 1) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
          x 2 • ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
            (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)))) -
        ((2 * x 1) • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) x :=
    h12.fun_sub h3
  have hnum' : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2 ^ 2 + y 2 * (y 0 + y 1) - y 1 ^ 2)
      (((2 * x 2) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        ((x 0 + x 1) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
          x 2 • ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
            (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)))) -
        ((2 * x 1) • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) x := by
    have heq : (fun y : Fin 3 → ℝ ↦ y 2 ^ 2 + y 2 * (y 0 + y 1) - y 1 ^ 2) =
        fun y : Fin 3 → ℝ ↦ y 2 * y 2 + y 2 * (y 0 + y 1) - y 1 * y 1 := by
      ext y; ring
    rw [heq]
    exact hnum
  have hden : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 + y 2)
      ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    hp1.fun_add hp2
  have hinv := (hasFDerivAt_inv hD).comp x hden
  have hm := hnum'.fun_mul hinv
  have hev : (fun y : Fin 3 → ℝ ↦ ratOde3DField y 2) =ᶠ[nhds x]
      fun y : Fin 3 → ℝ ↦ (y 2 ^ 2 + y 2 * (y 0 + y 1) - y 1 ^ 2) * (y 1 + y 2)⁻¹ :=
    Filter.Eventually.of_forall fun y ↦ by
      change (y 2 ^ 2 + y 2 * (y 0 + y 1) - y 1 ^ 2) / (y 1 + y 2) =
        (y 2 ^ 2 + y 2 * (y 0 + y 1) - y 1 ^ 2) * (y 1 + y 2)⁻¹
      exact div_eq_mul_inv _ _
  refine (hm.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
    smul_eq_mul]
  field_simp [hD]
  ring

private lemma ratOde3DField_jacobian_det (h x₀ x₁ x₂ : ℝ) (hD : x₁ + x₂ ≠ 0) :
    let D : ℝ := x₁ + x₂
    let K₁ : ℝ := x₁ * h + x₁ + x₂
    let K₂ : ℝ := (x₀ + 2 * x₁ + x₂) * h ^ 2 + (x₀ + 4 * x₁ + 3 * x₂) * h + x₁ + x₂
    let J : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1 + h, -h, h;
        -h * x₂ / D,
        1 + h * ((4 * x₁ * D - (2 * x₁ ^ 2 - x₀ * x₂ - x₂ ^ 2)) / D ^ 2),
        h * (((-x₀ - 2 * x₂) * D - (2 * x₁ ^ 2 - x₀ * x₂ - x₂ ^ 2)) / D ^ 2);
        h * x₂ / D,
        h * (((x₂ - 2 * x₁) * D - (x₂ ^ 2 + x₂ * (x₀ + x₁) - x₁ ^ 2)) / D ^ 2),
        1 + h * (((2 * x₂ + x₀ + x₁) * D - (x₂ ^ 2 + x₂ * (x₀ + x₁) - x₁ ^ 2)) / D ^ 2)]
    J.det = (K₁ * K₂) / D ^ 2 := by
  intro D K₁ K₂ J
  have h00 : J 0 0 = 1 + h := rfl
  have h01 : J 0 1 = -h := rfl
  have h02 : J 0 2 = h := rfl
  have h10 : J 1 0 = -h * x₂ / D := rfl
  have h11 : J 1 1 = 1 + h * ((4 * x₁ * D - (2 * x₁ ^ 2 - x₀ * x₂ - x₂ ^ 2)) / D ^ 2) := rfl
  have h12 : J 1 2 =
      h * (((-x₀ - 2 * x₂) * D - (2 * x₁ ^ 2 - x₀ * x₂ - x₂ ^ 2)) / D ^ 2) := rfl
  have h20 : J 2 0 = h * x₂ / D := rfl
  have h21 : J 2 1 =
      h * (((x₂ - 2 * x₁) * D - (x₂ ^ 2 + x₂ * (x₀ + x₁) - x₁ ^ 2)) / D ^ 2) := rfl
  have h22 : J 2 2 =
      1 + h * (((2 * x₂ + x₀ + x₁) * D - (x₂ ^ 2 + x₂ * (x₀ + x₁) - x₁ ^ 2)) / D ^ 2) := rfl
  rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  dsimp only [D, K₁, K₂]
  field_simp [hD]
  ring

/-- **Example 4 (``)**:
1. Under Forward Euler `φ_h(x) = x + h • ratOde3DField x`, the Jacobian matrix `J_φ(x)` at any
   point with `x₁ + x₂ ≠ 0` has determinant `(K₁ K₂) / D²` where `K₁ = x₁ h + x₁ + x₂`,
   `K₂ = (x₀ + 2 x₁ + x₂) h² + (x₀ + 4 x₁ + 3 x₂) h + x₁ + x₂`, and `D = x₁ + x₂`.
2. Both `p₁(x) = x₁ + x₂` and `p₂(x) = x₀ + x₁` are discrete second integrals of `φ_h` with
   common cofactor `c̃(x) = K₁ / D`, so `H(x) = (x₁ + x₂) / (x₀ + x₁)` is preserved by `φ_h`
   and is a continuous first integral of `ratOde3DField` on `{x₁ + x₂ ≠ 0 ∧ x₀ + x₁ ≠ 0}`.
3. In the continuum limit `h → 0`, `(c̃(x) - 1) / h → x₁ / (x₁ + x₂)`. -/
theorem example4_ratOde3D_jacobian_and_integral :
    (∀ (h : ℝ) (x : Fin 3 → ℝ), x 1 + x 2 ≠ 0 →
      let D : ℝ := x 1 + x 2
      let K₁ : ℝ := x 1 * h + x 1 + x 2
      let K₂ : ℝ := (x 0 + 2 * x 1 + x 2) * h ^ 2 + (x 0 + 4 * x 1 + 3 * x 2) * h + x 1 + x 2
      let J : Matrix (Fin 3) (Fin 3) ℝ :=
        !![1 + h, -h, h;
          -h * x 2 / D,
          1 + h * ((4 * x 1 * D - (2 * x 1 ^ 2 - x 0 * x 2 - x 2 ^ 2)) / D ^ 2),
          h * (((-x 0 - 2 * x 2) * D - (2 * x 1 ^ 2 - x 0 * x 2 - x 2 ^ 2)) / D ^ 2);
          h * x 2 / D,
          h * (((x 2 - 2 * x 1) * D - (x 2 ^ 2 + x 2 * (x 0 + x 1) - x 1 ^ 2)) / D ^ 2),
          1 + h * (((2 * x 2 + x 0 + x 1) * D - (x 2 ^ 2 + x 2 * (x 0 + x 1) - x 1 ^ 2)) / D ^ 2)]
      HasFDerivAt (forwardEulerTableau.explicitStep ratOde3DField h)
        (Matrix.toLin' J).toContinuousLinearMap x ∧
      J.det = (K₁ * K₂) / D ^ 2) ∧
    (∀ (h : ℝ) (x : Fin 3 → ℝ), x 1 + x 2 ≠ 0 →
      let φ := forwardEulerTableau.explicitStep ratOde3DField h
      let cTilde : ℝ := (x 1 * h + x 1 + x 2) / (x 1 + x 2)
      affineForm ![0, 1, 1] 0 (φ x) = cTilde * affineForm ![0, 1, 1] 0 x ∧
      affineForm ![1, 1, 0] 0 (φ x) = cTilde * affineForm ![1, 1, 0] 0 x ∧
      (x 0 + x 1 ≠ 0 → x 1 * h + x 1 + x 2 ≠ 0 →
        (φ x 1 + φ x 2) / (φ x 0 + φ x 1) = (x 1 + x 2) / (x 0 + x 1))) ∧
    IsFirstIntegralOn {x : Fin 3 → ℝ | x 1 + x 2 ≠ 0 ∧ x 0 + x 1 ≠ 0}
      ratOde3DField (fun x ↦ (x 1 + x 2) / (x 0 + x 1)) ∧
    (∀ x : Fin 3 → ℝ, x 1 + x 2 ≠ 0 →
      Tendsto (fun h : ℝ ↦ (((x 1 * h + x 1 + x 2) / (x 1 + x 2)) - 1) / h)
        (nhdsWithin 0 {0}ᶜ) (nhds (x 1 / (x 1 + x 2)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h x hD D K₁ K₂ J
    have hφ_eq : forwardEulerTableau.explicitStep ratOde3DField h =
        fun y : Fin 3 → ℝ ↦ y + h • ratOde3DField y := by
      ext y i
      rw [explicitStep_apply, stageOut_apply, Fin.sum_univ_one]
      have hg0 : forwardEulerTableau.explicitStages ratOde3DField h y 0 = y := by
        rw [explicitStages_apply]
        simp
      rw [hg0, forwardEulerTableau_weights_apply]
      simp [one_smul]
    have hJ00 : J 0 0 = 1 + h := rfl
    have hJ01 : J 0 1 = -h := rfl
    have hJ02 : J 0 2 = h := rfl
    have hJ10 : J 1 0 = -h * x 2 / D := rfl
    have hJ11 : J 1 1 =
        1 + h * ((4 * x 1 * D - (2 * x 1 ^ 2 - x 0 * x 2 - x 2 ^ 2)) / D ^ 2) := rfl
    have hJ12 : J 1 2 =
        h * (((-x 0 - 2 * x 2) * D - (2 * x 1 ^ 2 - x 0 * x 2 - x 2 ^ 2)) / D ^ 2) := rfl
    have hJ20 : J 2 0 = h * x 2 / D := rfl
    have hJ21 : J 2 1 =
        h * (((x 2 - 2 * x 1) * D - (x 2 ^ 2 + x 2 * (x 0 + x 1) - x 1 ^ 2)) / D ^ 2) := rfl
    have hJ22 : J 2 2 =
        1 + h * (((2 * x 2 + x 0 + x 1) * D - (x 2 ^ 2 + x 2 * (x 0 + x 1) - x 1 ^ 2)) / D ^ 2) :=
      rfl
    constructor
    · have h0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 + h * ratOde3DField y 0)
          ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
            (LinearMap.toContinuousLinearMap (Matrix.toLin' J))) x := by
        have h0' : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 + h * (y 0 - y 1 + y 2))
            ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
              h • ((ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) -
                (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
                (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) x :=
          (hasFDerivAt_apply (0 : Fin 3) x).fun_add
            ((ratOde3DField_coord0_hasFDerivAt x).const_smul h)
        refine h0'.congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three, add_apply, sub_apply, smul_apply, smul_eq_mul,
          Fin.isValue]
        rw [hJ00, hJ01, hJ02]
        ring
      have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 + h * ratOde3DField y 1)
          ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
            (LinearMap.toContinuousLinearMap (Matrix.toLin' J))) x := by
        have h1' : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 + h * ratOde3DField y 1)
            ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
              h • ((-x 2 / (x 1 + x 2)) •
                (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
                ((4 * x 1 * (x 1 + x 2) - (2 * x 1 ^ 2 - x 0 * x 2 - x 2 ^ 2)) /
                  (x 1 + x 2) ^ 2) •
                  (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
                (((-x 0 - 2 * x 2) * (x 1 + x 2) - (2 * x 1 ^ 2 - x 0 * x 2 - x 2 ^ 2)) /
                  (x 1 + x 2) ^ 2) •
                  (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) x :=
          (hasFDerivAt_apply (1 : Fin 3) x).fun_add
            ((ratOde3DField_coord1_hasFDerivAt hD).const_smul h)
        refine h1'.congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul, Fin.isValue]
        rw [hJ10, hJ11, hJ12]
        dsimp only [D]
        ring
      have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2 + h * ratOde3DField y 2)
          ((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
            (LinearMap.toContinuousLinearMap (Matrix.toLin' J))) x := by
        have h2' : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2 + h * ratOde3DField y 2)
            ((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
              h • ((x 2 / (x 1 + x 2)) •
                (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
                (((x 2 - 2 * x 1) * (x 1 + x 2) - (x 2 ^ 2 + x 2 * (x 0 + x 1) - x 1 ^ 2)) /
                  (x 1 + x 2) ^ 2) •
                  (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
                (((2 * x 2 + x 0 + x 1) * (x 1 + x 2) - (x 2 ^ 2 + x 2 * (x 0 + x 1) - x 1 ^ 2)) /
                  (x 1 + x 2) ^ 2) •
                  (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) x :=
          (hasFDerivAt_apply (2 : Fin 3) x).fun_add
            ((ratOde3DField_coord2_hasFDerivAt hD).const_smul h)
        refine h2'.congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul, Fin.isValue]
        rw [hJ20, hJ21, hJ22]
        dsimp only [D]
        ring
      have hpi : HasFDerivAt (fun y : Fin 3 → ℝ ↦ fun i : Fin 3 ↦ y i + h * ratOde3DField y i)
          (ContinuousLinearMap.pi fun i : Fin 3 ↦
            (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
              (LinearMap.toContinuousLinearMap (Matrix.toLin' J))) x := by
        refine (hasFDerivAt_pi (φ := fun (i : Fin 3) (y : Fin 3 → ℝ) ↦ y i + h * ratOde3DField y i)
          (φ' := fun i : Fin 3 ↦
            (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
              (LinearMap.toContinuousLinearMap (Matrix.toLin' J)))).mpr fun i ↦ ?_
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      have hpi_congr : HasFDerivAt (fun y : Fin 3 → ℝ ↦ fun i : Fin 3 ↦ y i + h * ratOde3DField y i)
          (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) x := by
        refine hpi.congr_fderiv ?_
        ext v i
        simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap']
      rw [hφ_eq]
      exact hpi_congr
    · exact ratOde3DField_jacobian_det h (x 0) (x 1) (x 2) hD
  · intro h x hD φ cTilde
    have hφ_eq : φ x = x + h • ratOde3DField x := by
      ext i
      change forwardEulerTableau.explicitStep ratOde3DField h x i = (x + h • ratOde3DField x) i
      rw [explicitStep_apply, stageOut_apply, Fin.sum_univ_one]
      have hg0 : forwardEulerTableau.explicitStages ratOde3DField h x 0 = x := by
        rw [explicitStages_apply]
        simp
      rw [hg0, forwardEulerTableau_weights_apply]
      simp [one_smul]
    have hrat0 : ratOde3DField x 0 = x 0 - x 1 + x 2 := rfl
    have hrat1 : ratOde3DField x 1 = (2 * x 1 ^ 2 - x 0 * x 2 - x 2 ^ 2) / (x 1 + x 2) := rfl
    have hrat2 : ratOde3DField x 2 =
        (x 2 ^ 2 + x 2 * (x 0 + x 1) - x 1 ^ 2) / (x 1 + x 2) := rfl
    have hp1_val : φ x 1 + φ x 2 = cTilde * (x 1 + x 2) := by
      rw [hφ_eq]
      simp only [Pi.add_apply, Pi.smul_apply, hrat1, hrat2, smul_eq_mul, cTilde]
      field_simp [hD]
      ring
    have hp2_val : φ x 0 + φ x 1 = cTilde * (x 0 + x 1) := by
      rw [hφ_eq]
      simp only [Pi.add_apply, Pi.smul_apply, hrat0, hrat1, smul_eq_mul, cTilde]
      field_simp [hD]
      ring
    have hp1 : affineForm ![0, 1, 1] 0 (φ x) = cTilde * affineForm ![0, 1, 1] 0 x := by
      rw [affineForm_apply, affineForm_apply, dotProduct, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_three]
      change 0 * φ x 0 + 1 * φ x 1 + 1 * φ x 2 + 0 = cTilde * (0 * x 0 + 1 * x 1 + 1 * x 2 + 0)
      simpa only [zero_mul, one_mul, zero_add, add_zero] using hp1_val
    have hp2 : affineForm ![1, 1, 0] 0 (φ x) = cTilde * affineForm ![1, 1, 0] 0 x := by
      rw [affineForm_apply, affineForm_apply, dotProduct, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_three]
      change 1 * φ x 0 + 1 * φ x 1 + 0 * φ x 2 + 0 = cTilde * (1 * x 0 + 1 * x 1 + 0 * x 2 + 0)
      simpa only [one_mul, zero_mul, add_zero] using hp2_val
    refine ⟨hp1, hp2, ?_⟩
    intro hx01 hK1
    have hc_ne : cTilde ≠ 0 := div_ne_zero hK1 hD
    rw [hp1_val, hp2_val]
    field_simp [hc_ne, hx01]
  · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · fun_prop (disch := exact hx.2)
    · have hD : x 1 + x 2 ≠ 0 := hx.1
      have hx01 : x 0 + x 1 ≠ 0 := hx.2
      have hfn : (fun y : Fin 3 → ℝ ↦ (y 1 + y 2) / (y 0 + y 1)) =
          fun y ↦ affineForm ![0, 1, 1] 0 y / affineForm ![1, 1, 0] 0 y := by
        ext y
        rw [affineForm_apply, affineForm_apply, dotProduct, dotProduct,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp
      have hrat0 : ratOde3DField x 0 = x 0 - x 1 + x 2 := rfl
      have hrat1 : ratOde3DField x 1 = (2 * x 1 ^ 2 - x 0 * x 2 - x 2 ^ 2) / (x 1 + x 2) := rfl
      have hrat2 : ratOde3DField x 2 =
          (x 2 ^ 2 + x 2 * (x 0 + x 1) - x 1 ^ 2) / (x 1 + x 2) := rfl
      have hp1_der : fderiv ℝ (affineForm ![0, 1, 1] 0) x (ratOde3DField x) =
          (x 1 / (x 1 + x 2)) * affineForm ![0, 1, 1] 0 x := by
        rw [fderiv_affineForm_apply, affineForm_apply, dotProduct, dotProduct,
          Fin.sum_univ_three, Fin.sum_univ_three]
        change 0 * ratOde3DField x 0 + 1 * ratOde3DField x 1 + 1 * ratOde3DField x 2 =
          x 1 / (x 1 + x 2) * (0 * x 0 + 1 * x 1 + 1 * x 2 + 0)
        rw [hrat1, hrat2]
        field_simp [hD]
        ring
      have hp2_der : fderiv ℝ (affineForm ![1, 1, 0] 0) x (ratOde3DField x) =
          (x 1 / (x 1 + x 2)) * affineForm ![1, 1, 0] 0 x := by
        rw [fderiv_affineForm_apply, affineForm_apply, dotProduct, dotProduct,
          Fin.sum_univ_three, Fin.sum_univ_three]
        change 1 * ratOde3DField x 0 + 1 * ratOde3DField x 1 + 0 * ratOde3DField x 2 =
          x 1 / (x 1 + x 2) * (1 * x 0 + 1 * x 1 + 0 * x 2 + 0)
        rw [hrat0, hrat1]
        field_simp [hD]
        ring
      have hp2_ne : affineForm ![1, 1, 0] 0 x ≠ 0 := by
        rw [affineForm_apply, dotProduct, Fin.sum_univ_three]
        simpa using hx01
      have hp1_diff : DifferentiableAt ℝ (affineForm ![0, 1, 1] 0) x :=
        differentiable_affineForm ![0, 1, 1] 0 x
      have hp2_diff : DifferentiableAt ℝ (affineForm ![1, 1, 0] 0) x :=
        differentiable_affineForm ![1, 1, 0] 0 x
      have hquot : HasFDerivAt
          (fun y : Fin 3 → ℝ ↦ affineForm ![0, 1, 1] 0 y / affineForm ![1, 1, 0] 0 y)
          (((affineForm ![1, 1, 0] 0 x)⁻¹ • fderiv ℝ (affineForm ![0, 1, 1] 0) x) +
            (affineForm ![0, 1, 1] 0 x •
              ((ContinuousLinearMap.toSpanSingleton ℝ
                (-((affineForm ![1, 1, 0] 0 x) ^ 2)⁻¹)).comp
                (fderiv ℝ (affineForm ![1, 1, 0] 0) x)))) x := by
        simpa [div_eq_mul_inv, add_comm] using
          hp1_diff.hasFDerivAt.fun_mul ((hasFDerivAt_inv hp2_ne).comp x hp2_diff.hasFDerivAt)
      rw [hfn, hquot.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hp1_der, hp2_der]
      field_simp [hp2_ne]
      ring
  · intro x hD
    have hev : ∀ᶠ h : ℝ in nhdsWithin 0 {0}ᶜ,
        (((x 1 * h + x 1 + x 2) / (x 1 + x 2)) - 1) / h = x 1 / (x 1 + x 2) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh_ne : h ≠ 0 := hh
      field_simp [hD, hh_ne]
      ring
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

end Example4Rational3D

/-! ### Example 5: 3D Lotka–Volterra System with Constant Cofactor (``) -/

section Example5LotkaVolterra3D

/-- Vector field of Example 5 (`\eqref{LV}`):
`dx₁/dt = x₁(a₁ x₂ - a₂ x₃ + b)`, `dx₂/dt = x₂(-a₁ x₁ + a₃ x₃ + b)`,
`dx₃/dt = x₃(a₂ x₁ - a₃ x₂ + b)`. -/
def lv3DField (a₁ a₂ a₃ b : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (a₁ * x 1 - a₂ * x 2 + b),
    x 1 * (-a₁ * x 0 + a₃ * x 2 + b),
    x 2 * (a₂ * x 0 - a₃ * x 1 + b)]

theorem forwardEuler_re_stabilityFunction (c h : ℝ) :
    (stabilityFunction forwardEulerTableau ((h * c : ℝ) : ℂ)).re = 1 + c * h := by
  rw [re_stabilityFunction_ofReal_eq_discreteAffineCofactor]
  · rw [discreteAffineCofactor_const]
    have hm : 1 - (h * c) • forwardEulerTableau.matrix = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; simp
    rw [hm, inv_one, Matrix.one_mulVec]
    simp [dotProduct, mul_comm]
  · rw [← discreteCofactorPencil_const,
      det_discreteCofactorPencil_of_isExplicit forwardEulerTableau_isExplicit]
    exact isUnit_one

/-- **Example 5 (``)**: `p₁(x) = x₀ + x₁ + x₂` is an affine second integral of
`lv3DField a₁ a₂ a₃ b` with constant cofactor `b`; under Forward Euler `φ_h`, `p₁` has constant
discrete cofactor `1 + b h`, and `(1 + b h)^(-k) p₁(φ_h^[k](x)) = p₁(x)` for every iterate `k`. -/
theorem example5_lv3D_constant_cofactor (a₁ a₂ a₃ b : ℝ) :
    IsSecondIntegral (lv3DField a₁ a₂ a₃ b) (affineForm ![1, 1, 1] 0) (fun _ ↦ b) ∧
    (∀ h : ℝ,
      IsDiscreteSecondIntegral
        (forwardEulerTableau.explicitStep (lv3DField a₁ a₂ a₃ b) h)
        (affineForm ![1, 1, 1] 0) (fun _ ↦ 1 + b * h)) ∧
    (∀ (h : ℝ) (k : ℕ) (x : Fin 3 → ℝ), 1 + b * h ≠ 0 →
      (1 + b * h) ^ (- (k : ℤ)) *
        affineForm ![1, 1, 1] 0
          ((forwardEulerTableau.explicitStep (lv3DField a₁ a₂ a₃ b) h)^[k] x) =
        affineForm ![1, 1, 1] 0 x) := by
  have hp1 : IsSecondIntegral (lv3DField a₁ a₂ a₃ b) (affineForm ![1, 1, 1] 0) (fun _ ↦ b) := by
    rw [isSecondIntegral_affineForm_iff]
    intro x
    simp [lv3DField, affineForm_apply, dotProduct, Fin.sum_univ_three]
    ring
  have hdisc : ∀ h : ℝ,
      IsDiscreteSecondIntegral
        (forwardEulerTableau.explicitStep (lv3DField a₁ a₂ a₃ b) h)
        (affineForm ![1, 1, 1] 0) (fun _ ↦ 1 + b * h) := by
    intro h
    have h1 := isDiscreteSecondIntegral_explicitStep_const_cofactor
      forwardEulerTableau_isExplicit (lv3DField a₁ a₂ a₃ b) hp1 h
    rwa [forwardEuler_re_stabilityFunction b h] at h1
  refine ⟨hp1, hdisc, fun h k x hc ↦ ?_⟩
  exact (hdisc h).iterate_const_cofactor_inv hc k x

/-- Counterexample to the literal positive-exponent formula `\tilde{H} = \tilde{c}_1^k p_1(x)`
in `AffineDPs.tex` (Example 5, line 416): for `a₁ = a₂ = a₃ = 0`, `b = 1`, `h = 1`, `k = 1`,
and `x = ![1, 0, 0]`, `(1 + b h)^1 * p₁(φ_h(x)) = 4 ≠ 1 = p₁(x)`. -/
theorem example5_literal_positive_exponent_counterexample :
    let φ := forwardEulerTableau.explicitStep (lv3DField 0 0 0 1) 1
    let x : Fin 3 → ℝ := ![1, 0, 0]
    (1 + (1 : ℝ) * 1) ^ (1 : ℕ) * affineForm ![1, 1, 1] 0 (φ^[1] x) ≠
      affineForm ![1, 1, 1] 0 x := by
  intro φ x
  have hstep : affineForm ![1, 1, 1] 0 (φ x) = (1 + 1 * 1) * affineForm ![1, 1, 1] 0 x :=
    (example5_lv3D_constant_cofactor 0 0 0 1).2.1 1 x
  have hx : affineForm ![1, 1, 1] 0 x = 1 := by
    rw [affineForm_apply, dotProduct, Fin.sum_univ_three]
    norm_num [x]
  rw [Function.iterate_one, hstep, hx]
  norm_num

end Example5LotkaVolterra3D

end Papers.arxiv_2105_10929
