module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin K Tapley, "On the preservation of
   second integrals by Runge-Kutta methods", arXiv:2105.10929 (v1),
   https://arxiv.org/abs/2105.10929. Original paper copyright (c) 2021 Benjamin K Tapley,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_10929.HigherIntegrals

/-!
# Worked Higher-Integral and Decoupling Examples from Tapley (`arXiv:2105.10929v1`)

This module formalizes Examples 6–10 from Subsections 3.1 and 4–4.1 of Tapley
(`arXiv:2105.10929v1`):

6. **Example 6 (``, lines 466–496)**: 3D quadratic ODE with non-rational first
   integral `(x₁ + x₂)^σ / (x₁ + x₂ + x₃)`, Forward Euler modified integral with exponent
   `σ̃(h) = ln(1 + σ h)/ln(1 + h)`, and continuum limit `σ̃(h) → σ`.
7. **Example 7 (lines 547–577)**: 3D quadratic ODE with a 2D linear subsystem in Jordan form
   `dp/dt = [[σ, 1], [0, σ]] p` and its exact Kahan evolution
   `p(x') = [[R(h σ), h R'(h σ)], [0, R(h σ)]] p(x)`.
8. **Example 8 (lines 602–625)**: 3D quadratic ODE with skew-symmetric 2D linear subsystem and
   exact quadratic first integral `(x₁ + x₂)² + (x₂ + x₃)²` preserved by all diagonal Padé
   Runge–Kutta methods and Kahan's method.
9. **Example 9 (lines 662–716)**: 5D quadratic ODE with four complex-conjugate linear Darboux
   polynomials and two independent real quadratic first integrals `H₁, H₂` preserved by Kahan's
   method.
10. **Example 10 (lines 852–969)**: 5D quadratic ODE decoupled via Algorithm 1 (``)
    into a 3D lower-triangular linear subsystem `dp/dt = L p` and a 2D nonlinear subsystem.
-/

@[expose] public section

namespace Papers.arxiv_2105_10929

open scoped Matrix
open ButcherTableau Filter Topology

/-! ### Example 6: 3D ODE with Non-Rational Integral (``) -/

section Example6NonRational3D

private lemma forwardEuler_re_stability (c h : ℝ) :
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

/-- Vector field of Example 6 (``):
`dx₁/dt = x₁ x₂ + x₂ x₃ + x₁`, `dx₂/dt = -x₁ x₂ - x₂ x₃ + x₂`,
`dx₃/dt = (σ - 1)(x₁ + x₂) + σ x₃`. -/
def nonRat3DField (σ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * x 1 + x 1 * x 2 + x 0,
    -x 0 * x 1 - x 1 * x 2 + x 1,
    (σ - 1) * (x 0 + x 1) + σ * x 2]

/-- **Example 6 (``)**:
1. `p₁(x) = x₀ + x₁` and `p₂(x) = x₀ + x₁ + x₂` are affine Darboux polynomials of
   `nonRat3DField σ` with constant cofactors `1` and `σ`.
2. Under Forward Euler `φ_h`, their discrete cofactors are `1 + h` and `1 + σ h`, so for
   `1 + h > 0`, `1 + h ≠ 1`, and `1 + σ h > 0`, `φ_h` preserves the modified integral
   `H̃(x) = (x₀ + x₁)^σ̃ / (x₀ + x₁ + x₂)` where `σ̃ = ln(1 + σ h) / ln(1 + h)`.
3. As `h → 0`, `σ̃(h) → σ` and `H̃(x) → H(x)` pointwise on `{x | 0 < x₀ + x₁ ∧ x₀ + x₁ + x₂ ≠ 0}`,
   where `H(x) = (x₀ + x₁)^σ / (x₀ + x₁ + x₂)` is a continuous first integral of
   `nonRat3DField σ`. -/
theorem example6_nonRat3D_integral (σ : ℝ) :
    IsSecondIntegral (nonRat3DField σ) (affineForm ![1, 1, 0] 0) (fun _ ↦ 1) ∧
    IsSecondIntegral (nonRat3DField σ) (affineForm ![1, 1, 1] 0) (fun _ ↦ σ) ∧
    IsFirstIntegralOn {x : Fin 3 → ℝ | 0 < x 0 + x 1 ∧ x 0 + x 1 + x 2 ≠ 0}
      (nonRat3DField σ) (fun x ↦ (x 0 + x 1) ^ σ / (x 0 + x 1 + x 2)) ∧
    (∀ {h : ℝ}, 0 < 1 + h → 1 + h ≠ 1 → 0 < 1 + σ * h →
      let σTilde : ℝ := Real.log (1 + σ * h) / Real.log (1 + h)
      IsDiscreteFirstIntegralOn
        {x : Fin 3 → ℝ | 0 < x 0 + x 1 ∧ x 0 + x 1 + x 2 ≠ 0}
        (forwardEulerTableau.explicitStep (nonRat3DField σ) h)
        (fun x ↦ (x 0 + x 1) ^ σTilde / (x 0 + x 1 + x 2))) ∧
    Tendsto (fun h : ℝ ↦ Real.log (1 + σ * h) / Real.log (1 + h))
      (nhdsWithin 0 {0}ᶜ) (nhds σ) ∧
    (∀ x : Fin 3 → ℝ, 0 < x 0 + x 1 → x 0 + x 1 + x 2 ≠ 0 →
      Tendsto
        (fun h : ℝ ↦ (x 0 + x 1) ^ (Real.log (1 + σ * h) / Real.log (1 + h)) / (x 0 + x 1 + x 2))
        (nhdsWithin 0 {0}ᶜ) (nhds ((x 0 + x 1) ^ σ / (x 0 + x 1 + x 2)))) := by
  have hp1 : IsSecondIntegral (nonRat3DField σ) (affineForm ![1, 1, 0] 0) (fun _ ↦ 1) := by
    rw [isSecondIntegral_affineForm_iff]
    intro x; simp [nonRat3DField, affineForm_apply, dotProduct, Fin.sum_univ_three]; ring
  have hp2 : IsSecondIntegral (nonRat3DField σ) (affineForm ![1, 1, 1] 0) (fun _ ↦ σ) := by
    rw [isSecondIntegral_affineForm_iff]
    intro x; simp [nonRat3DField, affineForm_apply, dotProduct, Fin.sum_univ_three]; ring
  have hp1_eval : ∀ x : Fin 3 → ℝ, affineForm ![1, 1, 0] 0 x = x 0 + x 1 := by
    intro x
    rw [affineForm_apply, dotProduct, Fin.sum_univ_three]
    simp
  have hp2_eval : ∀ x : Fin 3 → ℝ, affineForm ![1, 1, 1] 0 x = x 0 + x 1 + x 2 := by
    intro x
    rw [affineForm_apply, dotProduct, Fin.sum_univ_three]
    simp [add_assoc]
  have hset_eq : {x : Fin 3 → ℝ | 0 < x 0 + x 1 ∧ x 0 + x 1 + x 2 ≠ 0} =
      {x : Fin 3 → ℝ | 0 < affineForm ![1, 1, 0] 0 x ∧ affineForm ![1, 1, 1] 0 x ≠ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, hp1_eval, hp2_eval]
  have hlim_exp : Tendsto (fun h : ℝ ↦ Real.log (1 + σ * h) / Real.log (1 + h))
      (nhdsWithin 0 {0}ᶜ) (nhds σ) := by
    have hlim := tendsto_modifiedExponent_zero forwardEulerTableau_isOrderOne
      (by norm_num : (1 : ℝ) ≠ 0) (c₂ := σ)
    have heq : ∀ h : ℝ,
        Real.log (stabilityFunction forwardEulerTableau ((h * σ : ℝ) : ℂ)).re /
          Real.log (stabilityFunction forwardEulerTableau ((h * 1 : ℝ) : ℂ)).re =
        Real.log (1 + σ * h) / Real.log (1 + h) := by
      intro h
      rw [forwardEuler_re_stability σ h, forwardEuler_re_stability 1 h, one_mul]
    simp_rw [heq] at hlim
    simpa [div_one] using hlim
  refine ⟨hp1, hp2, ?_, ?_, hlim_exp, ?_⟩
  · have hcont := isFirstIntegralOn_rpow_div_of_const_cofactor
      (by norm_num : (1 : ℝ) ≠ 0) hp1 hp2
    have hfn : (fun x : Fin 3 → ℝ ↦ (x 0 + x 1) ^ σ / (x 0 + x 1 + x 2)) =
        fun x ↦ (affineForm ![1, 1, 0] 0 x) ^ (σ / 1) / affineForm ![1, 1, 1] 0 x := by
      ext x
      rw [hp1_eval, hp2_eval, div_one]
    rw [hset_eq, hfn]
    exact hcont
  · intro h hh1 hh1_ne hh2 σTilde
    have h1 : 0 < (stabilityFunction forwardEulerTableau ((h * 1 : ℝ) : ℂ)).re := by
      rw [forwardEuler_re_stability]; linarith
    have h1_ne : (stabilityFunction forwardEulerTableau ((h * 1 : ℝ) : ℂ)).re ≠ 1 := by
      rw [forwardEuler_re_stability]; simpa using hh1_ne
    have h2 : 0 < (stabilityFunction forwardEulerTableau ((h * σ : ℝ) : ℂ)).re := by
      rw [forwardEuler_re_stability]; exact hh2
    have hdisc := isDiscreteFirstIntegralOn_explicitStep_rpow_div
      forwardEulerTableau_isExplicit (nonRat3DField σ) hp1 hp2 h1 h1_ne h2
    have hfn : (fun x : Fin 3 → ℝ ↦ (x 0 + x 1) ^ σTilde / (x 0 + x 1 + x 2)) =
        fun x ↦ (affineForm ![1, 1, 0] 0 x) ^
          (Real.log (stabilityFunction forwardEulerTableau ((h * σ : ℝ) : ℂ)).re /
            Real.log (stabilityFunction forwardEulerTableau ((h * 1 : ℝ) : ℂ)).re) /
          affineForm ![1, 1, 1] 0 x := by
      ext x
      rw [hp1_eval, hp2_eval, forwardEuler_re_stability σ h,
        forwardEuler_re_stability 1 h, one_mul]
    rw [hset_eq, hfn]
    exact hdisc
  · intro x hx1 _
    have hpow : ContinuousAt (fun t : ℝ ↦ (x 0 + x 1) ^ t / (x 0 + x 1 + x 2)) σ :=
      (Real.continuousAt_const_rpow hx1.ne').div_const (x 0 + x 1 + x 2)
    exact hpow.tendsto.comp hlim_exp

end Example6NonRational3D

/-! ### Example 7: 3D Quadratic ODE with 2D Jordan Block Subsystem (lines 547–577) -/

section Example7JordanBlock3D

/-- Vector field of Example 7 (lines 549–558):
`dx₁/dt = x₁ x₂ + x₂ x₃ + σ x₂`, `dx₂/dt = -x₁ x₂ - x₂ x₃ + σ x₁`,
`dx₃/dt = (x₁ + x₂) + σ x₃`. -/
def jordan3DField (σ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * x 1 + x 1 * x 2 + σ * x 1,
    -x 0 * x 1 - x 1 * x 2 + σ * x 0,
    (x 0 + x 1) + σ * x 2]

/-- **Example 7 (lines 547–577)**: setting `p(x) = (x₀ + x₁ + x₂, x₀ + x₁)ᵀ`, the vector field
`jordan3DField σ` induces the 2D Jordan-block linear subsystem
`dp/dt = !![σ, 1; 0, σ] *ᵥ p(x)`. Under Kahan's method (`thetaPadeTableau (-1/2)` and
`IsThetaPadeStep (jordan3DField σ) (-1/2) h`), whenever `h σ - 2 ≠ 0`, the matrix stability
function `R(h L)` equals `!![(-h σ - 2)/(h σ - 2), 4 h / (h σ - 2)²; 0, (-h σ - 2)/(h σ - 2)]`
and `p(x') = R(h L) *ᵥ p(x)`. -/
theorem example7_jordan3D_kahan (σ : ℝ) :
    let P : Fin 2 → Fin 3 → ℝ := ![![1, 1, 1], ![1, 1, 0]]
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![σ, 1; 0, σ]
    (∀ x : Fin 3 → ℝ,
      (fun a : Fin 2 ↦ dotProduct (P a) (jordan3DField σ x)) =
        L *ᵥ (fun a : Fin 2 ↦ affineForm (P a) 0 x)) ∧
    (∀ {h : ℝ}, h * σ - 2 ≠ 0 →
      matrixStabilityFunction (thetaPadeTableau (-1 / 2 : ℝ)) (h • L) =
        !![(-h * σ - 2) / (h * σ - 2), 4 * h / (h * σ - 2) ^ 2;
          0, (-h * σ - 2) / (h * σ - 2)]) ∧
    (∀ {h : ℝ} {x x' : Fin 3 → ℝ},
      IsThetaPadeStep (jordan3DField σ) (-1 / 2 : ℝ) h x x' →
      h * σ - 2 ≠ 0 →
      (fun a : Fin 2 ↦ affineForm (P a) 0 x') =
        !![(-h * σ - 2) / (h * σ - 2), 4 * h / (h * σ - 2) ^ 2;
          0, (-h * σ - 2) / (h * σ - 2)] *ᵥ
          (fun a : Fin 2 ↦ affineForm (P a) 0 x)) := by
  intro P L
  have hL : ∀ x : Fin 3 → ℝ,
      (fun a : Fin 2 ↦ dotProduct (P a) (jordan3DField σ x)) =
        L *ᵥ (fun a : Fin 2 ↦ affineForm (P a) 0 x) := by
    intro x
    ext a
    fin_cases a <;>
    · simp [P, L, jordan3DField, affineForm_apply, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, Fin.sum_univ_three]
      ring
  refine ⟨hL, ?_, ?_⟩
  · intro h hden
    rw [matrixStabilityFunction_def, thetaPadeTableau_stabilityNum,
      thetaPadeTableau_stabilityDenom]
    have hnum : Polynomial.aeval (h • L) (diagPadeNum 1) = 1 + ((1 / 2 : ℝ) * h) • L := by
      change Polynomial.aeval (h • L) (Matrix.diagPadePoly 1 (Polynomial.X : Polynomial ℝ)) = _
      rw [Matrix.diagPadePoly_one, map_add, map_one, map_smul, Polynomial.aeval_X, smul_smul]
    have hden_mat : Polynomial.aeval (h • L) (diagPadeDenom 1) = 1 - ((1 / 2 : ℝ) * h) • L := by
      change Polynomial.aeval (h • L) (Matrix.diagPadePoly 1 (-(Polynomial.X : Polynomial ℝ))) = _
      rw [Matrix.diagPadePoly_one, map_add, map_one, map_smul, map_neg, Polynomial.aeval_X,
        smul_neg, ← sub_eq_add_neg, smul_smul]
    have hinv : (1 - ((1 / 2 : ℝ) * h) • L)⁻¹ =
        !![-2 / (h * σ - 2), 2 * h / (h * σ - 2) ^ 2; 0, -2 / (h * σ - 2)] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [hden]; ring
      · field_simp [hden]; ring
      · field_simp [hden]; ring
    rw [hnum, hden_mat, hinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hden]; ring
    · field_simp [hden]; ring
    · field_simp [hden]; ring
  · intro h x x' hstep hden
    let pVec : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun y a ↦ affineForm (P a) 0 y
    have hp_step : IsThetaPadeStep (fun y ↦ L *ᵥ y) (-1 / 2 : ℝ) h (pVec x) (pVec x') := by
      ext a
      have ha := congrArg (dotProduct (P a)) hstep
      simp only [dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul] at ha
      have hL_pt : ∀ y : Fin 3 → ℝ, dotProduct (P a) (jordan3DField σ y) = (L *ᵥ pVec y) a :=
        fun y ↦ congrFun (hL y) a
      have hmid : pVec ((1 / 2 : ℝ) • (x + x')) = (1 / 2 : ℝ) • (pVec x + pVec x') := by
        ext b
        simp only [pVec, affineForm_apply, Pi.smul_apply, Pi.add_apply, dotProduct_smul,
          dotProduct_add, smul_eq_mul]
        ring
      rw [hL_pt, hL_pt, hL_pt, hmid] at ha
      simp only [pVec, affineForm_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul] at ha ⊢
      linarith
    have hlin := thetaPadeStep_linear_eq L (-1 / 2 : ℝ) h hp_step
    have h0 : (1 - (1 / 2 * h) * σ) * affineForm (P 0) 0 x' -
        (1 / 2 * h) * affineForm (P 1) 0 x' =
        (1 + (1 / 2 * h) * σ) * affineForm (P 0) 0 x +
          (1 / 2 * h) * affineForm (P 1) 0 x := by
      have hthis := congrFun hlin 0
      simp only [L, pVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.add_apply, Matrix.one_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
        Matrix.smul_apply, smul_eq_mul, zero_add, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hthis
      linarith
    have h1 : (1 - (1 / 2 * h) * σ) * affineForm (P 1) 0 x' =
        (1 + (1 / 2 * h) * σ) * affineForm (P 1) 0 x := by
      have hthis := congrFun hlin 1
      simp only [L, pVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.add_apply, Matrix.one_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
        Matrix.smul_apply, smul_eq_mul, zero_sub, zero_add, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hthis
      linarith
    have hp1 : affineForm (P 1) 0 x' = (-h * σ - 2) / (h * σ - 2) * affineForm (P 1) 0 x := by
      field_simp [hden]
      linear_combination -2 * h1
    have hp0 : affineForm (P 0) 0 x' =
        (-h * σ - 2) / (h * σ - 2) * affineForm (P 0) 0 x +
          (4 * h / (h * σ - 2) ^ 2) * affineForm (P 1) 0 x := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hden)
      calc (h * σ - 2) ^ 2 * affineForm (P 0) 0 x'
          = (h * σ - 2) * ((2 - h * σ) * affineForm (P 0) 0 x' * (-1)) := by ring
        _ = (h * σ - 2) * (-((2 + h * σ) * affineForm (P 0) 0 x +
              h * (affineForm (P 1) 0 x + affineForm (P 1) 0 x'))) := by
            linear_combination -((h * σ - 2) * 2) * h0
        _ = (h * σ - 2) * (-((2 + h * σ) * affineForm (P 0) 0 x +
              h * (affineForm (P 1) 0 x + (-h * σ - 2) / (h * σ - 2) *
                affineForm (P 1) 0 x))) := by rw [hp1]
        _ = (h * σ - 2) ^ 2 * ((-h * σ - 2) / (h * σ - 2) * affineForm (P 0) 0 x +
              4 * h / (h * σ - 2) ^ 2 * affineForm (P 1) 0 x) := by
            field_simp [hden]
            ring
    ext a
    fin_cases a
    · change affineForm (P 0) 0 x' = _
      rw [hp0]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · change affineForm (P 1) 0 x' = _
      rw [hp1]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Example7JordanBlock3D

/-! ### Example 8: 3D ODE with Exact Quadratic First Integral (lines 602–625) -/

section Example8SkewQuad3D

/-- Vector field of Example 8 (lines 604–615):
`dx₁/dt = 2 x₂ + x₁ + x₃ + x₃(x₁ + x₂) + x₁²`,
`dx₂/dt = -x₁ - x₂ - x₃(x₁ + x₂) - x₁²`,
`dx₃/dt = x₃(x₁ + x₂) + x₁²`. -/
def skewQuad3DField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * x 1 + x 0 + x 2 + x 2 * (x 0 + x 1) + x 0 ^ 2,
    -x 0 - x 1 - x 2 * (x 0 + x 1) - x 0 ^ 2,
    x 2 * (x 0 + x 1) + x 0 ^ 2]

/-- **Example 8 (lines 602–625)**: setting `p(x) = (x₀ + x₁, x₁ + x₂)ᵀ`, the system satisfies
`dp/dt = !![0, 1; -1, 0] *ᵥ p(x)` with skew-symmetric `A = !![0, 1; -1, 0]` and symmetric `S = 1`.
Consequently `H(x) = (x₀ + x₁)² + (x₁ + x₂)²` is a continuous first integral of `skewQuad3DField`
and is preserved exactly by every diagonal Padé Runge–Kutta method and every `IsThetaPadeStep`
(including Kahan's method `θ = -1/2`). -/
theorem example8_skewQuad3D_preserved :
    IsFirstIntegral skewQuad3DField (fun x ↦ (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2) ∧
    (∀ {s : ℕ} {T : ButcherTableau s}, IsDiagonalPadeTableau T →
      ∀ {h : ℝ} {x : Fin 3 → ℝ} {g : Fin s → Fin 3 → ℝ},
      T.IsStageSolution skewQuad3DField h x g →
      IsUnit (Polynomial.aeval (h • !![(0 : ℝ), 1; -1, 0]) (stabilityDenom T)).det →
      let x' := T.stageOut skewQuad3DField h x g
      (x' 0 + x' 1) ^ 2 + (x' 1 + x' 2) ^ 2 = (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2) ∧
    (∀ {θ h : ℝ} {x x' : Fin 3 → ℝ},
      IsThetaPadeStep skewQuad3DField θ h x x' →
      (x' 0 + x' 1) ^ 2 + (x' 1 + x' 2) ^ 2 = (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2) := by
  let P : Fin 2 → Fin 3 → ℝ := ![![1, 1, 0], ![0, 1, 1]]
  let r : Fin 2 → ℝ := 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; -1, 0]
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA : Aᵀ = -A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hS : Sᵀ = S := Matrix.transpose_one
  have hL : ∀ x : Fin 3 → ℝ,
      (fun a : Fin 2 ↦ dotProduct (P a) (skewQuad3DField x)) =
        (A * S) *ᵥ (fun a : Fin 2 ↦ affineForm (P a) (r a) x) := by
    intro x
    rw [Matrix.mul_one]
    ext a
    fin_cases a <;>
    · simp [P, r, A, skewQuad3DField, affineForm_apply, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, Fin.sum_univ_three]
      ring
  have hquad_eq : ∀ y : Fin 3 → ℝ,
      dotProduct (fun a : Fin 2 ↦ affineForm (P a) (r a) y)
        (S *ᵥ (fun a : Fin 2 ↦ affineForm (P a) (r a) y)) =
      (y 0 + y 1) ^ 2 + (y 1 + y 2) ^ 2 := by
    intro y
    simp [S, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, P, r, affineForm_apply,
      Fin.sum_univ_three]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 := isFirstIntegral_skewSymm_quadForm P r A S hA hS hL
    convert h1 using 1
    ext y
    exact (hquad_eq y).symm
  · intro s T hT h x g hY hu_pos x'
    have hu_pos' : IsUnit (Polynomial.aeval (h • (A * S)) (stabilityDenom T)).det := by
      simpa [A, S] using hu_pos
    have h1 := stageOut_skewSymm_quadForm_preserved hT P r A S hA hS hL hY hu_pos'
    dsimp only at h1
    rw [hquad_eq, hquad_eq] at h1
    exact h1
  · intro θ h x x' hstep
    have hdet : 1 + ((1 / 2 : ℝ) * h) ^ 2 ≠ 0 := by positivity
    have hu_minus : IsUnit (1 - ((1 / 2 : ℝ) * h) • (A * S)).det := by
      rw [isUnit_iff_ne_zero]
      have hd : (1 - ((1 / 2 : ℝ) * h) • (A * S)).det = 1 + ((1 / 2 : ℝ) * h) ^ 2 := by
        simp [A, S, Matrix.det_fin_two]; ring
      rwa [hd]
    have h1 := thetaPadeStep_skewSymm_quadForm_preserved P r A S hA hS hL θ h hstep hu_minus
    dsimp only at h1
    rw [hquad_eq, hquad_eq] at h1
    exact h1

end Example8SkewQuad3D

/-! ### Example 9: 5D System with Two Real Quadratic Integrals (lines 662–716) -/

section Example9FiveDimQuadratic

/-- Vector field of Example 9 (lines 666–687) in `ℝ⁵`. -/
def fiveDimQuadField (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let q := x 2 ^ 2 + 2 * x 2 * x 3 + 2 * x 2 * x 4 + 2 * x 3 ^ 2 + 2 * x 3 * x 4 + 2 * x 4 ^ 2
  ![q - 10 * x 0 - 17 * x 1 - 7 * x 2 - 5 * x 3 + 4 * x 4,
    -q + 6 * x 0 + 11 * x 1 + 5 * x 2 + 5 * x 3 - 3 * x 4,
    q - x 1 - x 2 - 4 * x 3 + 2 * x 4,
    -x 0 - 2 * x 1 - x 2 + 2 * x 3,
    x 0 + 3 * x 1 + 2 * x 2 + 2 * x 3 - 2 * x 4]

/-- The four complex linear Darboux polynomials `p₁, p₂, p₃, p₄` of Example 9 (lines 688–706). -/
noncomputable def fiveDimComplexDP (j : Fin 4) (x : Fin 5 → ℝ) : ℂ :=
  match j with
  | 0 => (x 0 : ℂ) + 2 * (x 1 : ℂ) + (x 2 : ℂ) - Complex.I * (x 3 : ℂ)
  | 1 => (65 + 52 * Complex.I) * (x 0 : ℂ) + (106 + 52 * Complex.I) * (x 1 : ℂ) +
      41 * (x 2 : ℂ) + (12 - 15 * Complex.I) * (x 3 : ℂ) - (52 - 24 * Complex.I) * (x 4 : ℂ)
  | 2 => (x 0 : ℂ) + 2 * (x 1 : ℂ) + (x 2 : ℂ) + Complex.I * (x 3 : ℂ)
  | 3 => (65 - 52 * Complex.I) * (x 0 : ℂ) + (106 - 52 * Complex.I) * (x 1 : ℂ) +
      41 * (x 2 : ℂ) + (12 + 15 * Complex.I) * (x 3 : ℂ) - (52 + 24 * Complex.I) * (x 4 : ℂ)

/-- Complex constant cofactors `λ, -λ, λ*, -λ*` with `λ = 2 + i` for Example 9. -/
noncomputable def fiveDimComplexCofactor (j : Fin 4) : ℂ :=
  match j with
  | 0 => 2 + Complex.I
  | 1 => -(2 + Complex.I)
  | 2 => 2 - Complex.I
  | 3 => -(2 - Complex.I)

private lemma fiveDimComplexDP_linear (j : Fin 4) (u v : Fin 5 → ℝ) (a b : ℝ) :
    fiveDimComplexDP j (a • u + b • v) =
      (a : ℂ) * fiveDimComplexDP j u + (b : ℂ) * fiveDimComplexDP j v := by
  fin_cases j <;>
  · simp [fiveDimComplexDP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma fiveDimComplexDP_deriv (j : Fin 4) (x : Fin 5 → ℝ) :
    fiveDimComplexDP j (fiveDimQuadField x) = fiveDimComplexCofactor j * fiveDimComplexDP j x := by
  fin_cases j
  · simp [fiveDimComplexDP, fiveDimComplexCofactor, fiveDimQuadField]
    linear_combination (x 3 : ℂ) * Complex.I_sq
  · simp [fiveDimComplexDP, fiveDimComplexCofactor, fiveDimQuadField]
    linear_combination
      (52 * (x 0 : ℂ) + 52 * (x 1 : ℂ) - 15 * (x 3 : ℂ) + 24 * (x 4 : ℂ)) * Complex.I_sq
  · simp [fiveDimComplexDP, fiveDimComplexCofactor, fiveDimQuadField]
    ring_nf
    simp [Complex.I_sq]
    ring
  · simp [fiveDimComplexDP, fiveDimComplexCofactor, fiveDimQuadField]
    ring_nf
    simp [Complex.I_sq]
    ring

/-- **Example 9 (lines 662–716)**:
1. The four complex linear forms `p₁, p₂, p₃, p₄` satisfy `p_j(f(x)) = c_j p_j(x)` with
   `c₁ = 2 + i`, `c₂ = -(2 + i)`, `c₃ = 2 - i`, `c₄ = -(2 - i)`.
2. The complex quadratic products `K₁ = p₁ p₂` and `K₂ = p₃ p₄` satisfy `K₁ = K₂*`, so
   `K₁ + K₂` and `i (K₁ - K₂)` have zero imaginary part (are genuinely real-valued).
3. Under Kahan's method (`IsThetaPadeStep fiveDimQuadField (-1/2) h x x'`), for every real step
   size `h`, `1 ± (h/2)(2 ± i) ≠ 0`, each `p_j` satisfies the discrete Darboux identity
   `p_j(x') = ((1 + (h/2) c_j) / (1 - (h/2) c_j)) * p_j(x)`, so `K₁` and `K₂` are preserved and
   the two real quadratic functions `H₁(x) = (K₁(x) + K₂(x)).re` and
   `H₂(x) = (Complex.I * (K₁(x) - K₂(x))).re` are preserved by Kahan's method and are continuous
   first integrals of `fiveDimQuadField`. -/
theorem example9_fiveDim_two_quadratic_integrals :
    let K₁ : (Fin 5 → ℝ) → ℂ := fun x ↦ fiveDimComplexDP 0 x * fiveDimComplexDP 1 x
    let K₂ : (Fin 5 → ℝ) → ℂ := fun x ↦ fiveDimComplexDP 2 x * fiveDimComplexDP 3 x
    let H₁ : (Fin 5 → ℝ) → ℝ := fun x ↦ (K₁ x + K₂ x).re
    let H₂ : (Fin 5 → ℝ) → ℝ := fun x ↦ (Complex.I * (K₁ x - K₂ x)).re
    (∀ (j : Fin 4) (x : Fin 5 → ℝ),
      fiveDimComplexDP j (fiveDimQuadField x) = fiveDimComplexCofactor j * fiveDimComplexDP j x) ∧
    (∀ x : Fin 5 → ℝ,
      K₁ x = starRingEnd ℂ (K₂ x) ∧
      (K₁ x + K₂ x).im = 0 ∧
      (Complex.I * (K₁ x - K₂ x)).im = 0) ∧
    (∀ {h : ℝ} {x x' : Fin 5 → ℝ},
      IsThetaPadeStep fiveDimQuadField (-1 / 2 : ℝ) h x x' →
      (∀ j : Fin 4,
        fiveDimComplexDP j x' =
          ((1 + ((1 / 2 : ℝ) * h : ℂ) * fiveDimComplexCofactor j) /
            (1 - ((1 / 2 : ℝ) * h : ℂ) * fiveDimComplexCofactor j)) *
            fiveDimComplexDP j x) ∧
      H₁ x' = H₁ x ∧ H₂ x' = H₂ x) ∧
    IsFirstIntegral fiveDimQuadField H₁ ∧
    IsFirstIntegral fiveDimQuadField H₂ := by
  intro K₁ K₂ H₁ H₂
  have hdp := fiveDimComplexDP_deriv
  have hkahan_dp : ∀ {h : ℝ} {x x' : Fin 5 → ℝ},
      IsThetaPadeStep fiveDimQuadField (-1 / 2 : ℝ) h x x' →
      ∀ (j : Fin 4),
        (1 - ((1 / 2 : ℝ) * h : ℂ) * fiveDimComplexCofactor j) * fiveDimComplexDP j x' =
          (1 + ((1 / 2 : ℝ) * h : ℂ) * fiveDimComplexCofactor j) * fiveDimComplexDP j x := by
    intro h x x' hstep j
    have h1 := congrArg (fiveDimComplexDP j) hstep
    have hsub : fiveDimComplexDP j (x' - x) =
        fiveDimComplexDP j x' - fiveDimComplexDP j x := by
      have h := fiveDimComplexDP_linear j x' x 1 (-1)
      simpa [sub_eq_add_neg] using h
    have hrhs : fiveDimComplexDP j
        (h • ((1 - 2 * (-1 / 2 : ℝ)) • fiveDimQuadField ((1 / 2 : ℝ) • (x + x')) +
          (-1 / 2 : ℝ) • fiveDimQuadField x' + (-1 / 2 : ℝ) • fiveDimQuadField x)) =
        (h : ℂ) * ((2 : ℂ) * fiveDimComplexDP j (fiveDimQuadField ((1 / 2 : ℝ) • (x + x'))) +
          (-1 / 2 : ℝ) * fiveDimComplexDP j (fiveDimQuadField x') +
          (-1 / 2 : ℝ) * fiveDimComplexDP j (fiveDimQuadField x)) := by
      let u1 : Fin 5 → ℝ := (1 - 2 * (-1 / 2 : ℝ)) • fiveDimQuadField ((1 / 2 : ℝ) • (x + x'))
      let u2 : Fin 5 → ℝ := (-1 / 2 : ℝ) • fiveDimQuadField x'
      let u3 : Fin 5 → ℝ := (-1 / 2 : ℝ) • fiveDimQuadField x
      have ha := fiveDimComplexDP_linear j (u1 + u2 + u3) 0 h 0
      have hc := fiveDimComplexDP_linear j (u1 + u2) (fiveDimQuadField x) (1 : ℝ) (-1 / 2 : ℝ)
      have hb := fiveDimComplexDP_linear j
        (fiveDimQuadField ((1 / 2 : ℝ) • (x + x'))) (fiveDimQuadField x')
        (1 - 2 * (-1 / 2 : ℝ)) (-1 / 2 : ℝ)
      simp only [zero_smul, add_zero, one_smul, Complex.ofReal_zero, zero_mul] at ha hc
      change fiveDimComplexDP j (h • (u1 + u2 + u3)) = _
      rw [ha]
      have ha' : fiveDimComplexDP j (u1 + u2 + u3) =
          (2 : ℂ) * fiveDimComplexDP j (fiveDimQuadField ((1 / 2 : ℝ) • (x + x'))) +
            (-1 / 2 : ℝ) * fiveDimComplexDP j (fiveDimQuadField x') +
            (-1 / 2 : ℝ) * fiveDimComplexDP j (fiveDimQuadField x) := by
        change fiveDimComplexDP j (u1 + u2 + (-1 / 2 : ℝ) • fiveDimQuadField x) = _
        rw [hc]
        change (1 : ℂ) * fiveDimComplexDP j (u1 + u2) +
            ((-1 / 2 : ℝ) : ℂ) * fiveDimComplexDP j (fiveDimQuadField x) = _
        rw [hb]
        push_cast
        ring
      rw [ha']
    have hmid : fiveDimComplexDP j ((1 / 2 : ℝ) • (x + x')) =
        (1 / 2 : ℂ) * (fiveDimComplexDP j x + fiveDimComplexDP j x') := by
      have hm := fiveDimComplexDP_linear j x x' (1 / 2 : ℝ) (1 / 2 : ℝ)
      rw [← smul_add, ← mul_add] at hm
      simpa [one_div] using hm
    rw [hsub, hrhs, hdp, hdp, hdp, hmid] at h1
    push_cast at h1 ⊢
    linear_combination h1
  refine ⟨hdp, ?_, ?_, ?_, ?_⟩
  · intro x
    have hconj : K₁ x = starRingEnd ℂ (K₂ x) := by
      dsimp only [K₁, K₂]
      rw [map_mul]
      congr 1
      · simp [fiveDimComplexDP, map_ofNat]; ring
      · simp [fiveDimComplexDP, map_ofNat]; ring
    refine ⟨hconj, ?_, ?_⟩
    · rw [hconj]; simp
    · rw [hconj]; simp
  · intro h x x' hstep
    have hnz : ∀ c : ℂ, c.im = 1 ∨ c.im = -1 →
        (1 : ℂ) - ((1 / 2 : ℝ) * h : ℂ) * c ≠ 0 ∧
        (1 : ℂ) + ((1 / 2 : ℝ) * h : ℂ) * c ≠ 0 := by
      intro c hc
      constructor <;> intro hzero <;> by_cases hh : h = 0
      · subst hh; norm_num at hzero
      · have him := congrArg Complex.im hzero
        simp [Complex.sub_im, Complex.mul_im, Complex.mul_re] at him
        rcases hc with hc | hc <;> simp [hc, hh] at him
      · subst hh; norm_num at hzero
      · have him := congrArg Complex.im hzero
        simp [Complex.add_im, Complex.mul_im, Complex.mul_re] at him
        rcases hc with hc | hc <;> simp [hc, hh] at him
    obtain ⟨hm0, hp0⟩ := hnz (2 + Complex.I) (Or.inl (by simp))
    obtain ⟨hm2, hp2⟩ := hnz (2 - Complex.I) (Or.inr (by simp))
    have hdp_kahan : ∀ j : Fin 4,
        fiveDimComplexDP j x' =
          ((1 + ((1 / 2 : ℝ) * h : ℂ) * fiveDimComplexCofactor j) /
            (1 - ((1 / 2 : ℝ) * h : ℂ) * fiveDimComplexCofactor j)) *
            fiveDimComplexDP j x := by
      intro j
      have hden : (1 : ℂ) - ((1 / 2 : ℝ) * h : ℂ) * fiveDimComplexCofactor j ≠ 0 := by
        fin_cases j
        · exact hm0
        · intro hz; exact hp0 (by simp only [fiveDimComplexCofactor] at hz; linear_combination hz)
        · exact hm2
        · intro hz; exact hp2 (by simp only [fiveDimComplexCofactor] at hz; linear_combination hz)
      rw [div_mul_eq_mul_div, eq_div_iff hden]
      linear_combination hkahan_dp hstep j
    have hd0 := hkahan_dp hstep 0
    have hd1 := hkahan_dp hstep 1
    have hd2 := hkahan_dp hstep 2
    have hd3 := hkahan_dp hstep 3
    simp only [fiveDimComplexCofactor] at hd0 hd1 hd2 hd3
    have hK1 : K₁ x' = K₁ x := by
      dsimp only [K₁]
      have hprod : ((1 - ((1 / 2 : ℝ) * h : ℂ) * (2 + Complex.I)) *
          (1 + ((1 / 2 : ℝ) * h : ℂ) * (2 + Complex.I))) *
          (fiveDimComplexDP 0 x' * fiveDimComplexDP 1 x') =
          ((1 - ((1 / 2 : ℝ) * h : ℂ) * (2 + Complex.I)) *
          (1 + ((1 / 2 : ℝ) * h : ℂ) * (2 + Complex.I))) *
          (fiveDimComplexDP 0 x * fiveDimComplexDP 1 x) := by
        calc _ = ((1 - ((1 / 2 : ℝ) * h : ℂ) * (2 + Complex.I)) * fiveDimComplexDP 0 x') *
              ((1 - ((1 / 2 : ℝ) * h : ℂ) * -(2 + Complex.I)) * fiveDimComplexDP 1 x') := by ring
          _ = ((1 + ((1 / 2 : ℝ) * h : ℂ) * (2 + Complex.I)) * fiveDimComplexDP 0 x) *
              ((1 + ((1 / 2 : ℝ) * h : ℂ) * -(2 + Complex.I)) * fiveDimComplexDP 1 x) := by
            rw [hd0, hd1]
          _ = _ := by ring
      exact mul_left_cancel₀ (mul_ne_zero hm0 hp0) hprod
    have hK2 : K₂ x' = K₂ x := by
      dsimp only [K₂]
      have hprod : ((1 - ((1 / 2 : ℝ) * h : ℂ) * (2 - Complex.I)) *
          (1 + ((1 / 2 : ℝ) * h : ℂ) * (2 - Complex.I))) *
          (fiveDimComplexDP 2 x' * fiveDimComplexDP 3 x') =
          ((1 - ((1 / 2 : ℝ) * h : ℂ) * (2 - Complex.I)) *
          (1 + ((1 / 2 : ℝ) * h : ℂ) * (2 - Complex.I))) *
          (fiveDimComplexDP 2 x * fiveDimComplexDP 3 x) := by
        calc _ = ((1 - ((1 / 2 : ℝ) * h : ℂ) * (2 - Complex.I)) * fiveDimComplexDP 2 x') *
              ((1 - ((1 / 2 : ℝ) * h : ℂ) * -(2 - Complex.I)) * fiveDimComplexDP 3 x') := by ring
          _ = ((1 + ((1 / 2 : ℝ) * h : ℂ) * (2 - Complex.I)) * fiveDimComplexDP 2 x) *
              ((1 + ((1 / 2 : ℝ) * h : ℂ) * -(2 - Complex.I)) * fiveDimComplexDP 3 x) := by
            rw [hd2, hd3]
          _ = _ := by ring
      exact mul_left_cancel₀ (mul_ne_zero hm2 hp2) hprod
    exact ⟨hdp_kahan, by simp [H₁, hK1, hK2], by simp [H₂, hK1, hK2]⟩
  · have hH1_poly : H₁ = fun x : Fin 5 → ℝ ↦
        2 * (65 * x 0 ^ 2 + 236 * x 0 * x 1 + 106 * x 0 * x 2 + 64 * x 0 * x 3 - 52 * x 0 * x 4 +
          212 * x 1 ^ 2 + 188 * x 1 * x 2 + 76 * x 1 * x 3 - 104 * x 1 * x 4 +
          41 * x 2 ^ 2 + 12 * x 2 * x 3 - 52 * x 2 * x 4 - 15 * x 3 ^ 2 + 24 * x 3 * x 4) := by
      ext x
      simp [H₁, K₁, K₂, fiveDimComplexDP, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hH1_poly]
    refine ⟨fun x ↦ by fun_prop, fun x ↦ ?_⟩
    have hderiv : HasFDerivAt
        (fun y : Fin 5 → ℝ ↦
          2 * (65 * y 0 ^ 2 + 236 * y 0 * y 1 + 106 * y 0 * y 2 + 64 * y 0 * y 3 -
            52 * y 0 * y 4 + 212 * y 1 ^ 2 + 188 * y 1 * y 2 + 76 * y 1 * y 3 -
            104 * y 1 * y 4 + 41 * y 2 ^ 2 + 12 * y 2 * y 3 - 52 * y 2 * y 4 -
            15 * y 3 ^ 2 + 24 * y 3 * y 4))
        ((2 : ℝ) •
          ((2 * (65 * x 0 + 118 * x 1 + 53 * x 2 + 32 * x 3 - 26 * x 4)) •
            (ContinuousLinearMap.proj (0 : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ) +
          (2 * (118 * x 0 + 212 * x 1 + 94 * x 2 + 38 * x 3 - 52 * x 4)) •
            (ContinuousLinearMap.proj (1 : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ) +
          (2 * (53 * x 0 + 94 * x 1 + 41 * x 2 + 6 * x 3 - 26 * x 4)) •
            (ContinuousLinearMap.proj (2 : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ) +
          (2 * (32 * x 0 + 38 * x 1 + 6 * x 2 - 15 * x 3 + 12 * x 4)) •
            (ContinuousLinearMap.proj (3 : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ) +
          (2 * (-26 * x 0 - 52 * x 1 - 26 * x 2 + 12 * x 3)) •
            (ContinuousLinearMap.proj (4 : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ))) x := by
      have hp : ∀ i : Fin 5, HasFDerivAt (fun y : Fin 5 → ℝ ↦ y i)
          (ContinuousLinearMap.proj i : (Fin 5 → ℝ) →L[ℝ] ℝ) x :=
        fun i ↦ hasFDerivAt_apply i x
      have h00 := (hp 0).fun_mul (hp 0)
      have h01 := (hp 0).fun_mul (hp 1)
      have h02 := (hp 0).fun_mul (hp 2)
      have h03 := (hp 0).fun_mul (hp 3)
      have h04 := (hp 0).fun_mul (hp 4)
      have h11 := (hp 1).fun_mul (hp 1)
      have h12 := (hp 1).fun_mul (hp 2)
      have h13 := (hp 1).fun_mul (hp 3)
      have h14 := (hp 1).fun_mul (hp 4)
      have h22 := (hp 2).fun_mul (hp 2)
      have h23 := (hp 2).fun_mul (hp 3)
      have h24 := (hp 2).fun_mul (hp 4)
      have h33 := (hp 3).fun_mul (hp 3)
      have h34 := (hp 3).fun_mul (hp 4)
      have hcomb := (((((((((((((h00.const_smul 65).add (h01.const_smul 236)).add
        (h02.const_smul 106)).add (h03.const_smul 64)).sub (h04.const_smul 52)).add
        (h11.const_smul 212)).add (h12.const_smul 188)).add (h13.const_smul 76)).sub
        (h14.const_smul 104)).add (h22.const_smul 41)).add (h23.const_smul 12)).sub
        (h24.const_smul 52)).sub (h33.const_smul 15)).add (h34.const_smul 24)
      convert hcomb.const_smul (2 : ℝ) using 1
      · ext y
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        ring
      · ext v
        simp [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        ring
    rw [hderiv.fderiv]
    simp [fiveDimQuadField, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  · have hH2_poly : H₂ = fun x : Fin 5 → ℝ ↦
        -2 * (52 * x 0 ^ 2 + 156 * x 0 * x 1 + 52 * x 0 * x 2 - 80 * x 0 * x 3 + 24 * x 0 * x 4 +
          104 * x 1 ^ 2 + 52 * x 1 * x 2 - 136 * x 1 * x 3 + 48 * x 1 * x 4 -
          56 * x 2 * x 3 + 24 * x 2 * x 4 - 12 * x 3 ^ 2 + 52 * x 3 * x 4) := by
      ext x
      simp [H₂, K₁, K₂, fiveDimComplexDP, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    rw [hH2_poly]
    refine ⟨fun x ↦ by fun_prop, fun x ↦ ?_⟩
    have hderiv : HasFDerivAt
        (fun y : Fin 5 → ℝ ↦
          -2 * (52 * y 0 ^ 2 + 156 * y 0 * y 1 + 52 * y 0 * y 2 - 80 * y 0 * y 3 +
            24 * y 0 * y 4 + 104 * y 1 ^ 2 + 52 * y 1 * y 2 - 136 * y 1 * y 3 +
            48 * y 1 * y 4 - 56 * y 2 * y 3 + 24 * y 2 * y 4 - 12 * y 3 ^ 2 + 52 * y 3 * y 4))
        ((-2 : ℝ) •
          ((2 * (52 * x 0 + 78 * x 1 + 26 * x 2 - 40 * x 3 + 12 * x 4)) •
            (ContinuousLinearMap.proj (0 : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ) +
          (2 * (78 * x 0 + 104 * x 1 + 26 * x 2 - 68 * x 3 + 24 * x 4)) •
            (ContinuousLinearMap.proj (1 : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ) +
          (2 * (26 * x 0 + 26 * x 1 - 28 * x 3 + 12 * x 4)) •
            (ContinuousLinearMap.proj (2 : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ) +
          (2 * (-40 * x 0 - 68 * x 1 - 28 * x 2 - 12 * x 3 + 26 * x 4)) •
            (ContinuousLinearMap.proj (3 : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ) +
          (2 * (12 * x 0 + 24 * x 1 + 12 * x 2 + 26 * x 3)) •
            (ContinuousLinearMap.proj (4 : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ))) x := by
      have hp : ∀ i : Fin 5, HasFDerivAt (fun y : Fin 5 → ℝ ↦ y i)
          (ContinuousLinearMap.proj i : (Fin 5 → ℝ) →L[ℝ] ℝ) x :=
        fun i ↦ hasFDerivAt_apply i x
      have h00 := (hp 0).fun_mul (hp 0)
      have h01 := (hp 0).fun_mul (hp 1)
      have h02 := (hp 0).fun_mul (hp 2)
      have h03 := (hp 0).fun_mul (hp 3)
      have h04 := (hp 0).fun_mul (hp 4)
      have h11 := (hp 1).fun_mul (hp 1)
      have h12 := (hp 1).fun_mul (hp 2)
      have h13 := (hp 1).fun_mul (hp 3)
      have h14 := (hp 1).fun_mul (hp 4)
      have h23 := (hp 2).fun_mul (hp 3)
      have h24 := (hp 2).fun_mul (hp 4)
      have h33 := (hp 3).fun_mul (hp 3)
      have h34 := (hp 3).fun_mul (hp 4)
      have hcomb := ((((((((((((h00.const_smul 52).add (h01.const_smul 156)).add
        (h02.const_smul 52)).sub (h03.const_smul 80)).add (h04.const_smul 24)).add
        (h11.const_smul 104)).add (h12.const_smul 52)).sub (h13.const_smul 136)).add
        (h14.const_smul 48)).sub (h23.const_smul 56)).add (h24.const_smul 24)).sub
        (h33.const_smul 12)).add (h34.const_smul 52)
      convert hcomb.const_smul (-2 : ℝ) using 1
      · ext y
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        ring
      · ext v
        simp [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        ring
    rw [hderiv.fderiv]
    simp [fiveDimQuadField, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring

end Example9FiveDimQuadratic

/-! ### Example 10: 5D Decoupling Demonstration of Algorithm 1 (lines 852–969) -/

section Example10Algorithm1Demo

/-- Vector field of Example 10 (lines 857–879) in `ℝ⁵`. -/
def alg1DemoField (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-2 * x 0 * x 2 + 5 * x 1 ^ 2 + x 3 ^ 2 - 2 * x 4 ^ 2 + x 1 + x 4,
    (-2 * x 2 + 15) * x 0 + 5 * x 1 ^ 2 + x 3 ^ 2 - 2 * x 4 ^ 2 +
      6 * x 1 + 12 * x 2 + 8 * x 3 + x 4,
    (2 * x 2 + 2) * x 0 - 5 * x 1 ^ 2 - x 3 ^ 2 + 2 * x 4 ^ 2 + x 2 + 2 * x 3 - x 4,
    (2 * x 2 - 7) * x 0 - 5 * x 1 ^ 2 - x 3 ^ 2 + 2 * x 4 ^ 2 - 3 * x 1 - 6 * x 2 - 3 * x 3 - x 4,
    x 0 * x 2 - 2 * x 1 ^ 2 + x 4 ^ 2]

/-- **Example 10 (lines 852–969)**:
1. The three linear forms `p₁(x) = x₀ + x₁ + 2 x₃`, `p₂(x) = -x₁ + x₂ - 2 x₃`, and
   `p₃(x) = -x₂ + x₃` form a nested chain of constant-cofactor Darboux polynomials (each with
   cofactor `1` on the zero locus of the preceding forms).
2. With `Q = !![1, 1, 0, 2, 0; 0, -1, 1, -2, 0; 0, 0, -1, 1, 0]`,
   `L = !![1, 0, 0; 1, 1, 0; -9, -6, 1]`, and `R = !![0, 0, 0, 1, 0; 0, 0, 0, 0, 1]`,
   `Q *ᵥ alg1DemoField x = L *ᵥ (Q *ᵥ x)` identically on `ℝ⁵`, the coordinate change
   `x ↦ (Q *ᵥ x, R *ᵥ x)` has explicit inverse
   `invCoord p y = ![p 0 + p 1 + p 2 - y 0, -p 1 - p 2 - y 0, -p 2 + y 0, y 0, y 1]`, and
   `R *ᵥ alg1DemoField (invCoord p y)` gives the decoupled 2D nonlinear subsystem. -/
theorem example10_algorithm1_decoupling :
    let P : Fin 3 → Fin 5 → ℝ :=
      ![![1, 1, 0, 2, 0], ![0, -1, 1, -2, 0], ![0, 0, -1, 1, 0]]
    let Q : Matrix (Fin 3) (Fin 5) ℝ := Matrix.of P
    let L : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, 1, 0; -9, -6, 1]
    let R : Matrix (Fin 2) (Fin 5) ℝ := !![0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
    let invCoord : (Fin 3 → ℝ) → (Fin 2 → ℝ) → (Fin 5 → ℝ) :=
      fun p y ↦ ![p 0 + p 1 + p 2 - y 0, -p 1 - p 2 - y 0, -p 2 + y 0, y 0, y 1]
    (∀ x : Fin 5 → ℝ,
      dotProduct (P 0) (alg1DemoField x) = 1 * affineForm (P 0) 0 x) ∧
    (∀ x : Fin 5 → ℝ,
      affineForm (P 0) 0 x = 0 →
      dotProduct (P 1) (alg1DemoField x) = 1 * affineForm (P 1) 0 x) ∧
    (∀ x : Fin 5 → ℝ,
      affineForm (P 0) 0 x = 0 → affineForm (P 1) 0 x = 0 →
      dotProduct (P 2) (alg1DemoField x) = 1 * affineForm (P 2) 0 x) ∧
    (∀ x : Fin 5 → ℝ, Q *ᵥ alg1DemoField x = L *ᵥ (Q *ᵥ x)) ∧
    (∀ x : Fin 5 → ℝ, invCoord (Q *ᵥ x) (R *ᵥ x) = x) ∧
    (∀ (p : Fin 3 → ℝ) (y : Fin 2 → ℝ),
      Q *ᵥ invCoord p y = p ∧ R *ᵥ invCoord p y = y) ∧
    (∀ (p : Fin 3 → ℝ) (y : Fin 2 → ℝ),
      R *ᵥ alg1DemoField (invCoord p y) =
        ![2 * (p 0 + p 1 + p 2 - y 0) * (y 0 - p 2) - 5 * (p 1 + p 2 + y 0) ^ 2 -
            y 0 ^ 2 + 2 * y 1 ^ 2 - 7 * p 0 - 4 * p 1 + 2 * p 2 + y 0 - y 1,
          (p 0 + p 1 + p 2 - y 0) * (y 0 - p 2) - 2 * (p 1 + p 2 + y 0) ^ 2 + y 1 ^ 2]) := by
  intro P Q L R invCoord
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [P, alg1DemoField, affineForm_apply, dotProduct, Fin.sum_univ_five]
    ring
  · intro x hp0
    have hp0' : x 0 + x 1 + 2 * x 3 = 0 := by
      rw [affineForm_apply, dotProduct, Fin.sum_univ_five] at hp0
      have hp0'' : ![1, 1, 0, 2, 0] 0 * x 0 + ![1, 1, 0, 2, 0] 1 * x 1 +
          ![1, 1, 0, 2, 0] 2 * x 2 + ![1, 1, 0, 2, 0] 3 * x 3 +
          ![1, 1, 0, 2, 0] 4 * x 4 + 0 = 0 := hp0
      norm_num at hp0''
      linarith
    have hx0 : x 0 = -x 1 - 2 * x 3 := by linarith
    have hgoal : dotProduct (P 1) (alg1DemoField x) = affineForm (P 1) 0 x := by
      rw [affineForm_apply, dotProduct, dotProduct, Fin.sum_univ_five, Fin.sum_univ_five]
      change P 1 0 * alg1DemoField x 0 + P 1 1 * alg1DemoField x 1 + P 1 2 * alg1DemoField x 2 +
          P 1 3 * alg1DemoField x 3 + P 1 4 * alg1DemoField x 4 =
        P 1 0 * x 0 + P 1 1 * x 1 + P 1 2 * x 2 + P 1 3 * x 3 + P 1 4 * x 4 + 0
      have hm10 : P 1 0 = 0 := rfl
      have hm11 : P 1 1 = -1 := rfl
      have hm12 : P 1 2 = 1 := rfl
      have hm13 : P 1 3 = -2 := rfl
      have hm14 : P 1 4 = 0 := rfl
      have hf1 : alg1DemoField x 1 =
          (-2 * x 2 + 15) * x 0 + 5 * x 1 ^ 2 + x 3 ^ 2 - 2 * x 4 ^ 2 +
            6 * x 1 + 12 * x 2 + 8 * x 3 + x 4 := rfl
      have hf2 : alg1DemoField x 2 =
          (2 * x 2 + 2) * x 0 - 5 * x 1 ^ 2 - x 3 ^ 2 + 2 * x 4 ^ 2 +
            x 2 + 2 * x 3 - x 4 := rfl
      have hf3 : alg1DemoField x 3 =
          (2 * x 2 - 7) * x 0 - 5 * x 1 ^ 2 - x 3 ^ 2 + 2 * x 4 ^ 2 -
            3 * x 1 - 6 * x 2 - 3 * x 3 - x 4 := rfl
      rw [hm10, hm11, hm12, hm13, hm14, hf1, hf2, hf3, hx0]
      ring
    simpa only [one_mul] using hgoal
  · intro x hp0 hp1
    have hp0' : x 0 + x 1 + 2 * x 3 = 0 := by
      rw [affineForm_apply, dotProduct, Fin.sum_univ_five] at hp0
      have hp0'' : ![1, 1, 0, 2, 0] 0 * x 0 + ![1, 1, 0, 2, 0] 1 * x 1 +
          ![1, 1, 0, 2, 0] 2 * x 2 + ![1, 1, 0, 2, 0] 3 * x 3 +
          ![1, 1, 0, 2, 0] 4 * x 4 + 0 = 0 := hp0
      norm_num at hp0''
      linarith
    have hp1' : -x 1 + x 2 - 2 * x 3 = 0 := by
      rw [affineForm_apply, dotProduct, Fin.sum_univ_five] at hp1
      have hp1'' : ![0, -1, 1, -2, 0] 0 * x 0 + ![0, -1, 1, -2, 0] 1 * x 1 +
          ![0, -1, 1, -2, 0] 2 * x 2 + ![0, -1, 1, -2, 0] 3 * x 3 +
          ![0, -1, 1, -2, 0] 4 * x 4 + 0 = 0 := hp1
      norm_num at hp1''
      linarith
    have hx0 : x 0 = -x 1 - 2 * x 3 := by linarith
    have hx1 : x 1 = x 2 - 2 * x 3 := by linarith
    have hgoal : dotProduct (P 2) (alg1DemoField x) = affineForm (P 2) 0 x := by
      rw [affineForm_apply, dotProduct, dotProduct, Fin.sum_univ_five, Fin.sum_univ_five]
      change P 2 0 * alg1DemoField x 0 + P 2 1 * alg1DemoField x 1 + P 2 2 * alg1DemoField x 2 +
          P 2 3 * alg1DemoField x 3 + P 2 4 * alg1DemoField x 4 =
        P 2 0 * x 0 + P 2 1 * x 1 + P 2 2 * x 2 + P 2 3 * x 3 + P 2 4 * x 4 + 0
      have hm20 : P 2 0 = 0 := rfl
      have hm21 : P 2 1 = 0 := rfl
      have hm22 : P 2 2 = -1 := rfl
      have hm23 : P 2 3 = 1 := rfl
      have hm24 : P 2 4 = 0 := rfl
      have hf2 : alg1DemoField x 2 =
          (2 * x 2 + 2) * x 0 - 5 * x 1 ^ 2 - x 3 ^ 2 + 2 * x 4 ^ 2 +
            x 2 + 2 * x 3 - x 4 := rfl
      have hf3 : alg1DemoField x 3 =
          (2 * x 2 - 7) * x 0 - 5 * x 1 ^ 2 - x 3 ^ 2 + 2 * x 4 ^ 2 -
            3 * x 1 - 6 * x 2 - 3 * x 3 - x 4 := rfl
      rw [hm20, hm21, hm22, hm23, hm24, hf2, hf3, hx0, hx1]
      ring
    simpa only [one_mul] using hgoal
  · intro x
    ext a
    fin_cases a <;>
    · simp [Q, P, L, alg1DemoField, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_five]
      ring
  · intro x
    ext i
    fin_cases i
    · simp [invCoord, Q, P, R, dotProduct, Fin.sum_univ_five]; ring
    · simp [invCoord, Q, P, R, dotProduct, Fin.sum_univ_five]; ring
    · simp [invCoord, Q, P, R, dotProduct, Fin.sum_univ_five]
    · simp [invCoord, Q, P, R, dotProduct, Fin.sum_univ_five]
    · simp [invCoord, Q, P, R, dotProduct, Fin.sum_univ_five]
  · intro p y
    constructor
    · ext a
      fin_cases a
      · simp [invCoord, Q, P, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
      · simp [invCoord, Q, P, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
      · simp [invCoord, Q, P, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    · ext b
      fin_cases b
      · simp [invCoord, R, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      · simp [invCoord, R, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  · intro p y
    ext b
    fin_cases b
    · simp [invCoord, R, alg1DemoField, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
    · simp [invCoord, R, alg1DemoField, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring

/-- Counterexample to the literal transformed nonlinear equations in `AffineDPs.tex`
(Example 10, lines 964–967), which write `\dot{y}_2 = p_1 p_3 - 2 p_2^2 + y_2^2` (among other
terms): at `p = ![0, 0, 0]` and `y = ![1, 0]`, the true decoupled second component is
`(R *ᵥ alg1DemoField (invCoord p y)) 1 = -3`, whereas `p 0 * p 2 - 2 * p 1 ^ 2 + y 1 ^ 2 = 0`. -/
theorem example10_literal_decoupled_counterexample :
    let R : Matrix (Fin 2) (Fin 5) ℝ := !![0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
    let invCoord : (Fin 3 → ℝ) → (Fin 2 → ℝ) → (Fin 5 → ℝ) :=
      fun p y ↦ ![p 0 + p 1 + p 2 - y 0, -p 1 - p 2 - y 0, -p 2 + y 0, y 0, y 1]
    let p : Fin 3 → ℝ := ![0, 0, 0]
    let y : Fin 2 → ℝ := ![1, 0]
    (R *ᵥ alg1DemoField (invCoord p y)) 1 ≠ p 0 * p 2 - 2 * p 1 ^ 2 + y 1 ^ 2 := by
  intro R invCoord p y
  have h := congrFun (example10_algorithm1_decoupling.2.2.2.2.2.2 p y) 1
  change (R *ᵥ alg1DemoField (invCoord p y)) 1 = _ at h
  rw [h]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, p, y]
  norm_num

end Example10Algorithm1Demo

end Papers.arxiv_2105_10929
