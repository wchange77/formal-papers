module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Gadella, Luis P. Lara, "An Extended
   Picard Method to solve non-linear systems of ODE with applications", arXiv:2503.02856 (v1),
   https://arxiv.org/abs/2503.02856. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2503_02856.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases

/-!
# Chemical Reaction Models: Glycolysis and Brusselator

This module formalizes the mathematical analysis of the two nonlinear chemical reaction systems
studied in Section 4 of `arXiv:2503.02856v1`: the Selkov glycolysis model and the Brusselator
autocatalytic oscillator. For both systems we establish unique positive-parameter equilibria,
exact Fréchet differentiability of the vector fields, determinant and trace formulas for the
linearized Jacobians, Hopf bifurcation and stability criteria, Extended Picard vs. Standard Picard
differential recurrences, and the exact second-order reduction of the Brusselator via $w = y + z$.

## Main declarations

- `Papers.arxiv_2503_02856.glycolysisRHS`,
  `Papers.arxiv_2503_02856.glycolysisEquilibrium`,
  `Papers.arxiv_2503_02856.glycolysisRHS_eq_zero_iff`: Selkov glycolysis system and its unique
  fixed point $(b, b/(a + b^2))$ for $a > 0$.
- `Papers.arxiv_2503_02856.glycolysisJacobian`,
  `Papers.arxiv_2503_02856.hasFDerivAt_glycolysisRHS`,
  `Papers.arxiv_2503_02856.glycolysisJacobian_equilibrium_trace`,
  `Papers.arxiv_2503_02856.glycolysis_discriminant_pos`,
  `Papers.arxiv_2503_02856.glycolysisJacobian_equilibrium_trace_pos_iff`: Jacobian Fréchet
  derivative, trace formula, radical positivity, and Hopf instability window $b_- < b < b_+$.
- `Papers.arxiv_2503_02856.hasDerivAt_glycolysisExtendedPicardIter`,
  `Papers.arxiv_2503_02856.hasDerivAt_glycolysisStandardPicardIter`: Extended Picard and
  Standard Picard differential recurrences for glycolysis.
- `Papers.arxiv_2503_02856.brusselatorRHS`,
  `Papers.arxiv_2503_02856.brusselatorEquilibrium`,
  `Papers.arxiv_2503_02856.brusselatorRHS_eq_zero_iff`: Brusselator system and its unique
  fixed point $(1, b/a)$ for $a > 0$.
- `Papers.arxiv_2503_02856.brusselatorJacobian`,
  `Papers.arxiv_2503_02856.hasFDerivAt_brusselatorRHS`,
  `Papers.arxiv_2503_02856.brusselatorJacobian_equilibrium_det`,
  `Papers.arxiv_2503_02856.brusselatorJacobian_equilibrium_trace`: Jacobian Fréchet derivative,
  determinant $a$, trace $b - a - 1$, and stability threshold $b = 1 + a$.
- `Papers.arxiv_2503_02856.hasDerivAt_brusselatorExtendedPicardIter`: Extended Picard
  differential recurrence for the Brusselator.
- `Papers.arxiv_2503_02856.brusselatorTransformedF`,
  `Papers.arxiv_2503_02856.brusselator_secondOrder_reduction`,
  `Papers.arxiv_2503_02856.brusselator_of_transformed_system`,
  `Papers.arxiv_2503_02856.brusselator_transformed_system_equiv`: Exact reduction between the
  Brusselator and the second-order equation $w'' + a w = F(w, w')$ via $w = y + z$.

## Source correspondence

- Section 4.1 (Glycolysis), Equations (50)–(54), `PICARD_N.tex`
  (lines 533–673).
- Section 4.2 (Brusselator), Equations (56)–(60), `PICARD_N.tex`
  (lines 674–799).

## Formalization Notes

- On line 553 of `PICARD_N.tex`, the instability region is misprinted as $b_+ < b < b_+$; the
  exact condition proved in `glycolysisJacobian_equilibrium_trace_pos_iff` is $b_- < b < b_+$.
- On line 683 of `PICARD_N.tex`, the Brusselator fixed point is misprinted as $(1, b - a - 1)$
  and the Jacobian determinant as $1$; for general $a > 0$, the unique fixed point is $(1, b/a)$
  and the Jacobian determinant at the fixed point is $a$ (which equals $1$ when $a = 1$), while
  the trace is indeed $\tau = b - a - 1$.
-/

public section

namespace Papers.arxiv_2503_02856

private theorem matCLM_finTwo_apply (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    matCLM A v i = A i 0 * v 0 + A i 1 * v 1 := by
  rw [matCLM_def]
  have h := congr_fun (Matrix.ofLp_toEuclideanCLM A v) i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
  exact h

private theorem euclideanFinTwo_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem hasFDerivAt_euclideanFinTwo {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {D₀ D₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    {J : Matrix (Fin 2) (Fin 2) ℝ} (h₀ : HasFDerivAt f₀ D₀ v) (h₁ : HasFDerivAt f₁ D₁ v)
    (hJ₀ : ∀ w, D₀ w = J 0 0 * w 0 + J 0 1 * w 1)
    (hJ₁ : ∀ w, D₁ w = J 1 0 * w 0 + J 1 1 * w 1) :
    HasFDerivAt (fun u ↦ WithLp.toLp 2 ![f₀ u, f₁ u]) (matCLM J) v := by
  have hpi : HasFDerivAt (fun u (i : Fin 2) ↦ if i = 0 then f₀ u else f₁ u)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then D₀ else D₁) v := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  have hcomp := (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp v hpi
  have hfun : (⇑(EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
        fun u (i : Fin 2) ↦ if i = 0 then f₀ u else f₁ u) =
      (fun u ↦ WithLp.toLp 2 ![f₀ u, f₁ u]) := by
    ext u i
    fin_cases i <;> rfl
  have hmap : (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then D₀ else D₁) = matCLM J := by
    ext w i
    fin_cases i
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, ContinuousLinearMap.pi_apply]
      change D₀ w = matCLM J w 0
      rw [hJ₀ w, matCLM_finTwo_apply]
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, ContinuousLinearMap.pi_apply]
      change D₁ w = matCLM J w 1
      rw [hJ₁ w, matCLM_finTwo_apply]
  rwa [hfun, hmap] at hcomp

private theorem hasDerivAt_proj_finTwo {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hf : HasDerivAt f v t) (i : Fin 2) :
    HasDerivAt (fun s ↦ f s i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf

/-! ### Section 4.1: Glycolysis (Selkov Model) -/

/-- Nonlinear reaction rate $a z + z y^2$ in the Selkov glycolysis model. -/
noncomputable def glycolysisReaction (a y z : ℝ) : ℝ :=
  a * z + z * y ^ 2

/-- Unfolding identity for `glycolysisReaction`. -/
theorem glycolysisReaction_def (a y z : ℝ) :
    glycolysisReaction a y z = a * z + z * y ^ 2 := by
  rfl

/-- Right-hand side vector field of the Selkov glycolysis system on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def glycolysisRHS (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 0 + glycolysisReaction a (v 0) (v 1), b - glycolysisReaction a (v 0) (v 1)]

/-- Unfolding identity for `glycolysisRHS`. -/
theorem glycolysisRHS_def (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    glycolysisRHS a b v = WithLp.toLp 2
      ![-v 0 + glycolysisReaction a (v 0) (v 1), b - glycolysisReaction a (v 0) (v 1)] := by
  rfl

/-- First coordinate of `glycolysisRHS`. -/
@[simp]
theorem glycolysisRHS_apply_zero (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    glycolysisRHS a b v 0 = -v 0 + glycolysisReaction a (v 0) (v 1) := by
  rfl

/-- Second coordinate of `glycolysisRHS`. -/
@[simp]
theorem glycolysisRHS_apply_one (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    glycolysisRHS a b v 1 = b - glycolysisReaction a (v 0) (v 1) := by
  rfl

/-- Equilibrium point $(b, b / (a + b^2))$ of the Selkov glycolysis system. -/
noncomputable def glycolysisEquilibrium (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![b, b / (a + b ^ 2)]

/-- Unfolding identity for `glycolysisEquilibrium`. -/
theorem glycolysisEquilibrium_def (a b : ℝ) :
    glycolysisEquilibrium a b = WithLp.toLp 2 ![b, b / (a + b ^ 2)] := by
  rfl

/-- First coordinate of `glycolysisEquilibrium`. -/
@[simp]
theorem glycolysisEquilibrium_zero (a b : ℝ) :
    glycolysisEquilibrium a b 0 = b := by
  rfl

/-- Second coordinate of `glycolysisEquilibrium`. -/
@[simp]
theorem glycolysisEquilibrium_one (a b : ℝ) :
    glycolysisEquilibrium a b 1 = b / (a + b ^ 2) := by
  rfl

/-- Uniqueness of the Selkov glycolysis fixed point: for $a > 0$, `glycolysisRHS a b v = 0` holds
if and only if `v = glycolysisEquilibrium a b`. -/
theorem glycolysisRHS_eq_zero_iff {a : ℝ} (ha : 0 < a) (b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    glycolysisRHS a b v = 0 ↔ v = glycolysisEquilibrium a b := by
  have hden : a + b ^ 2 ≠ 0 := by positivity
  constructor
  · intro hv
    have h0 : glycolysisRHS a b v 0 = 0 := by rw [hv]; rfl
    have h1 : glycolysisRHS a b v 1 = 0 := by rw [hv]; rfl
    simp only [glycolysisRHS_apply_zero, glycolysisRHS_apply_one, glycolysisReaction_def] at h0 h1
    have hv0 : v 0 = b := by linarith
    have hv1 : v 1 = b / (a + b ^ 2) := by
      rw [hv0] at h1
      exact (eq_div_iff_mul_eq hden).mpr (by linarith)
    exact euclideanFinTwo_ext hv0 hv1
  · intro hv
    subst hv
    refine euclideanFinTwo_ext ?_ ?_
    · simp only [glycolysisRHS_apply_zero, glycolysisEquilibrium_zero, glycolysisEquilibrium_one,
        glycolysisReaction_def, PiLp.zero_apply]
      field_simp
      ring
    · simp only [glycolysisRHS_apply_one, glycolysisEquilibrium_zero, glycolysisEquilibrium_one,
        glycolysisReaction_def, PiLp.zero_apply]
      field_simp
      ring

/-- Verification that `glycolysisEquilibrium a b` is a zero of `glycolysisRHS a b` for $a > 0$. -/
theorem glycolysisRHS_equilibrium {a : ℝ} (ha : 0 < a) (b : ℝ) :
    glycolysisRHS a b (glycolysisEquilibrium a b) = 0 :=
  (glycolysisRHS_eq_zero_iff ha b (glycolysisEquilibrium a b)).mpr rfl

/-- Jacobian matrix of `glycolysisRHS a b` at state $(y, z)$. -/
noncomputable def glycolysisJacobian (a y z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1 + 2 * y * z, a + y ^ 2], ![-2 * y * z, -(a + y ^ 2)]]

/-- Unfolding identity for `glycolysisJacobian`. -/
theorem glycolysisJacobian_def (a y z : ℝ) :
    glycolysisJacobian a y z =
      Matrix.of ![![-1 + 2 * y * z, a + y ^ 2], ![-2 * y * z, -(a + y ^ 2)]] := by
  rfl

/-- Top-left entry of `glycolysisJacobian`. -/
@[simp]
theorem glycolysisJacobian_zero_zero (a y z : ℝ) :
    glycolysisJacobian a y z 0 0 = -1 + 2 * y * z := by
  rfl

/-- Top-right entry of `glycolysisJacobian`. -/
@[simp]
theorem glycolysisJacobian_zero_one (a y z : ℝ) :
    glycolysisJacobian a y z 0 1 = a + y ^ 2 := by
  rfl

/-- Bottom-left entry of `glycolysisJacobian`. -/
@[simp]
theorem glycolysisJacobian_one_zero (a y z : ℝ) :
    glycolysisJacobian a y z 1 0 = -2 * y * z := by
  rfl

/-- Bottom-right entry of `glycolysisJacobian`. -/
@[simp]
theorem glycolysisJacobian_one_one (a y z : ℝ) :
    glycolysisJacobian a y z 1 1 = -(a + y ^ 2) := by
  rfl

/-- Exact Fréchet differentiability of `glycolysisRHS a b` with derivative given by
`glycolysisJacobian`. -/
theorem hasFDerivAt_glycolysisRHS (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (glycolysisRHS a b) (matCLM (glycolysisJacobian a (v 0) (v 1))) v := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hp₀ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) p₀ v := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) p₁ v := p₁.hasFDerivAt
  have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 ^ 2)
      ((2 • (v 0) ^ 1) • p₀) v := hp₀.pow 2
  have hmul : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 * u 0 ^ 2)
      (v 1 • ((2 • (v 0) ^ 1) • p₀) + v 0 ^ 2 • p₁) v := hp₁.mul hsq
  have hreac : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ glycolysisReaction a (u 0) (u 1))
      (a • p₁ + (v 1 • ((2 • (v 0) ^ 1) • p₀) + v 0 ^ 2 • p₁)) v := by
    have hsum := (hp₁.const_mul a).add hmul
    convert hsum using 1
    ext u
    simp only [Pi.add_apply, glycolysisReaction_def]
  have h₀ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦
        -u 0 + glycolysisReaction a (u 0) (u 1))
      (-p₀ + (a • p₁ + (v 1 • ((2 • (v 0) ^ 1) • p₀) + v 0 ^ 2 • p₁))) v := by
    have hsum := hp₀.neg.add hreac
    convert hsum using 1
  have h₁ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦
        b - glycolysisReaction a (u 0) (u 1))
      (-(a • p₁ + (v 1 • ((2 • (v 0) ^ 1) • p₀) + v 0 ^ 2 • p₁))) v := by
    have hsub := (hasFDerivAt_const b v).sub hreac
    rw [zero_sub] at hsub
    convert hsub using 1
  refine hasFDerivAt_euclideanFinTwo h₀ h₁ ?_ ?_
  · intro w
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, glycolysisJacobian_zero_zero,
      glycolysisJacobian_zero_one, p₀, p₁, EuclideanSpace.coe_proj]
    ring
  · intro w
    simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, glycolysisJacobian_one_zero,
      glycolysisJacobian_one_one, p₀, p₁, EuclideanSpace.coe_proj]
    ring

/-- Determinant of `glycolysisJacobian a y z`. -/
theorem glycolysisJacobian_det (a y z : ℝ) :
    (glycolysisJacobian a y z).det = a + y ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [glycolysisJacobian_zero_zero, glycolysisJacobian_zero_one,
    glycolysisJacobian_one_zero, glycolysisJacobian_one_one]
  ring

/-- Determinant of the glycolysis Jacobian at the equilibrium equals $a + b^2$. -/
theorem glycolysisJacobian_equilibrium_det (a b : ℝ) :
    (glycolysisJacobian a b (b / (a + b ^ 2))).det = a + b ^ 2 :=
  glycolysisJacobian_det a b (b / (a + b ^ 2))

/-- Positivity of the glycolysis Jacobian determinant at the equilibrium for $a > 0$. -/
theorem glycolysisJacobian_equilibrium_det_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    0 < (glycolysisJacobian a b (b / (a + b ^ 2))).det := by
  rw [glycolysisJacobian_equilibrium_det]
  positivity

/-- Trace formula for the glycolysis Jacobian at $(b, b / (a + b^2))$ for $a > 0$. -/
theorem glycolysisJacobian_equilibrium_trace {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (glycolysisJacobian a b (b / (a + b ^ 2))).trace =
      -(b ^ 4 + (2 * a - 1) * b ^ 2 + a * (1 + a)) /
        (glycolysisJacobian a b (b / (a + b ^ 2))).det := by
  rw [Matrix.trace_fin_two, glycolysisJacobian_equilibrium_det]
  simp only [glycolysisJacobian_zero_zero, glycolysisJacobian_one_one]
  have hden : a + b ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Lower Hopf bifurcation curve $b_-(a) = \frac{1}{\sqrt{2}} \sqrt{1 - 2a - \sqrt{1 - 8a}}$
for the Selkov glycolysis model. -/
noncomputable def glycolysisBifurcationMinus (a : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * Real.sqrt (1 - 2 * a - Real.sqrt (1 - 8 * a))

/-- Unfolding identity for `glycolysisBifurcationMinus`. -/
theorem glycolysisBifurcationMinus_def (a : ℝ) :
    glycolysisBifurcationMinus a =
      (1 / Real.sqrt 2) * Real.sqrt (1 - 2 * a - Real.sqrt (1 - 8 * a)) := by
  rfl

/-- Upper Hopf bifurcation curve $b_+(a) = \frac{1}{\sqrt{2}} \sqrt{1 - 2a + \sqrt{1 - 8a}}$
for the Selkov glycolysis model. -/
noncomputable def glycolysisBifurcationPlus (a : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * Real.sqrt (1 - 2 * a + Real.sqrt (1 - 8 * a))

/-- Unfolding identity for `glycolysisBifurcationPlus`. -/
theorem glycolysisBifurcationPlus_def (a : ℝ) :
    glycolysisBifurcationPlus a =
      (1 / Real.sqrt 2) * Real.sqrt (1 - 2 * a + Real.sqrt (1 - 8 * a)) := by
  rfl

/-- Positivity of the inner radical $1 - 8a$ for $a < 1/8$. -/
theorem glycolysis_discriminant_pos {a : ℝ} (ha₁ : a < 1 / 8) :
    0 < 1 - 8 * a := by
  linarith

/-- Positivity of the lower Hopf radicand $1 - 2a - \sqrt{1 - 8a}$ for $0 < a < 1/8$. -/
theorem glycolysis_radicand_minus_pos {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1 / 8) :
    0 < 1 - 2 * a - Real.sqrt (1 - 8 * a) := by
  have hdisc : 0 < 1 - 8 * a := glycolysis_discriminant_pos ha₁
  have h12a : 0 < 1 - 2 * a := by linarith
  have hsq : Real.sqrt (1 - 8 * a) ^ 2 < (1 - 2 * a) ^ 2 := by
    rw [Real.sq_sqrt hdisc.le]
    nlinarith
  have hlt : Real.sqrt (1 - 8 * a) < 1 - 2 * a := by
    nlinarith [Real.sqrt_nonneg (1 - 8 * a)]
  linarith

/-- Positivity and strict ordering $0 < b_-(a) < b_+(a)$ for $0 < a < 1/8$. -/
theorem glycolysisBifurcation_pos_and_lt {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1 / 8) :
    0 < glycolysisBifurcationMinus a ∧
      glycolysisBifurcationMinus a < glycolysisBifurcationPlus a := by
  have hdisc : 0 < 1 - 8 * a := glycolysis_discriminant_pos ha₁
  have hrad : 0 < 1 - 2 * a - Real.sqrt (1 - 8 * a) :=
    glycolysis_radicand_minus_pos ha₀ ha₁
  have hsqrt_pos : 0 < Real.sqrt (1 - 8 * a) := Real.sqrt_pos.mpr hdisc
  have hrad_lt : 1 - 2 * a - Real.sqrt (1 - 8 * a) < 1 - 2 * a + Real.sqrt (1 - 8 * a) := by
    linarith
  have hinv2 : 0 < 1 / Real.sqrt 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [glycolysisBifurcationMinus_def]
    exact mul_pos hinv2 (Real.sqrt_pos.mpr hrad)
  · rw [glycolysisBifurcationMinus_def, glycolysisBifurcationPlus_def]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hrad.le hrad_lt) hinv2

private theorem glycolysis_trace_num_factor {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1 / 8) (b : ℝ) :
    b ^ 4 + (2 * a - 1) * b ^ 2 + a * (1 + a) =
      (b ^ 2 - glycolysisBifurcationMinus a ^ 2) *
        (b ^ 2 - glycolysisBifurcationPlus a ^ 2) := by
  have hdisc : 0 ≤ 1 - 8 * a := (glycolysis_discriminant_pos ha₁).le
  have hradm : 0 ≤ 1 - 2 * a - Real.sqrt (1 - 8 * a) :=
    (glycolysis_radicand_minus_pos ha₀ ha₁).le
  have hradp : 0 ≤ 1 - 2 * a + Real.sqrt (1 - 8 * a) := by
    linarith [Real.sqrt_nonneg (1 - 8 * a)]
  have hbm_sq : glycolysisBifurcationMinus a ^ 2 = (1 - 2 * a - Real.sqrt (1 - 8 * a)) / 2 := by
    rw [glycolysisBifurcationMinus_def, mul_pow, div_pow, one_pow]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hradm]
    ring
  have hbp_sq : glycolysisBifurcationPlus a ^ 2 = (1 - 2 * a + Real.sqrt (1 - 8 * a)) / 2 := by
    rw [glycolysisBifurcationPlus_def, mul_pow, div_pow, one_pow]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hradp]
    ring
  rw [hbm_sq, hbp_sq]
  have hs : Real.sqrt (1 - 8 * a) ^ 2 = 1 - 8 * a := Real.sq_sqrt hdisc
  calc
    b ^ 4 + (2 * a - 1) * b ^ 2 + a * (1 + a)
        = b ^ 4 - (1 - 2 * a) * b ^ 2 + ((1 - 2 * a) ^ 2 - (1 - 8 * a)) / 4 := by ring
    _ = b ^ 4 - (1 - 2 * a) * b ^ 2 + ((1 - 2 * a) ^ 2 - Real.sqrt (1 - 8 * a) ^ 2) / 4 := by
        rw [hs]
    _ = (b ^ 2 - (1 - 2 * a - Real.sqrt (1 - 8 * a)) / 2) *
          (b ^ 2 - (1 - 2 * a + Real.sqrt (1 - 8 * a)) / 2) := by ring

/-- Exact Hopf locus characterization: for $0 < a < 1/8$ and $b > 0$, the equilibrium trace
vanishes if and only if $b = b_-(a)$ or $b = b_+(a)$. -/
theorem glycolysisJacobian_equilibrium_trace_eq_zero_iff {a b : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1 / 8) (hb : 0 < b) :
    (glycolysisJacobian a b (b / (a + b ^ 2))).trace = 0 ↔
      b = glycolysisBifurcationMinus a ∨ b = glycolysisBifurcationPlus a := by
  have ⟨hbm_pos, hbm_lt⟩ := glycolysisBifurcation_pos_and_lt ha₀ ha₁
  have hbp_pos : 0 < glycolysisBifurcationPlus a := hbm_pos.trans hbm_lt
  have hdet_pos := glycolysisJacobian_equilibrium_det_pos ha₀ b
  rw [glycolysisJacobian_equilibrium_trace ha₀ b, div_eq_zero_iff, neg_eq_zero,
    glycolysis_trace_num_factor ha₀ ha₁ b, mul_eq_zero]
  simp only [hdet_pos.ne', or_false, sub_eq_zero]
  constructor
  · rintro (hm | hp)
    · left; nlinarith
    · right; nlinarith
  · rintro (rfl | rfl)
    · left; rfl
    · right; rfl

/-- Exact instability region for the Selkov glycolysis equilibrium: for $0 < a < 1/8$ and
$b > 0$, the equilibrium trace is strictly positive if and only if $b_-(a) < b < b_+(a)$. -/
theorem glycolysisJacobian_equilibrium_trace_pos_iff {a b : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1 / 8) (hb : 0 < b) :
    0 < (glycolysisJacobian a b (b / (a + b ^ 2))).trace ↔
      glycolysisBifurcationMinus a < b ∧ b < glycolysisBifurcationPlus a := by
  have ⟨hbm_pos, hbm_lt⟩ := glycolysisBifurcation_pos_and_lt ha₀ ha₁
  have hbp_pos : 0 < glycolysisBifurcationPlus a := hbm_pos.trans hbm_lt
  have hdet_pos := glycolysisJacobian_equilibrium_det_pos ha₀ b
  rw [glycolysisJacobian_equilibrium_trace ha₀ b, div_pos_iff_of_pos_right hdet_pos,
    neg_pos, glycolysis_trace_num_factor ha₀ ha₁ b]
  have hbm_sq_lt : glycolysisBifurcationMinus a ^ 2 < glycolysisBifurcationPlus a ^ 2 :=
    sq_lt_sq' (by linarith) hbm_lt
  constructor
  · intro hprod
    have hsq : glycolysisBifurcationMinus a ^ 2 < b ^ 2 ∧
        b ^ 2 < glycolysisBifurcationPlus a ^ 2 := by
      by_cases hm : b ^ 2 ≤ glycolysisBifurcationMinus a ^ 2
      · have hp : b ^ 2 - glycolysisBifurcationPlus a ^ 2 < 0 := by linarith
        nlinarith
      · push Not at hm
        refine ⟨hm, ?_⟩
        by_contra hp
        push Not at hp
        nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hm, hp⟩
    have hm_sq : glycolysisBifurcationMinus a ^ 2 < b ^ 2 := sq_lt_sq' (by linarith) hm
    have hp_sq : b ^ 2 < glycolysisBifurcationPlus a ^ 2 := sq_lt_sq' (by linarith) hp
    nlinarith

/-- Unconditional linear stability of the glycolysis equilibrium for $a > 1/8$. -/
theorem glycolysisJacobian_equilibrium_trace_neg_of_gt {a : ℝ} (ha : 1 / 8 < a) (b : ℝ) :
    (glycolysisJacobian a b (b / (a + b ^ 2))).trace < 0 := by
  have ha₀ : 0 < a := by linarith
  have hdet_pos := glycolysisJacobian_equilibrium_det_pos ha₀ b
  rw [glycolysisJacobian_equilibrium_trace ha₀ b, div_neg_iff]
  right
  refine ⟨?_, hdet_pos⟩
  have hsq : b ^ 4 + (2 * a - 1) * b ^ 2 + a * (1 + a) =
      (b ^ 2 + (2 * a - 1) / 2) ^ 2 + (8 * a - 1) / 4 := by
    ring
  rw [neg_lt_zero, hsq]
  have h1 : 0 ≤ (b ^ 2 + (2 * a - 1) / 2) ^ 2 := sq_nonneg _
  have h2 : 0 < (8 * a - 1) / 4 := by linarith
  linarith

/-- Numerical stability regime from Section 4.1: at $(a, b) = (0.4, 0.6)$, the equilibrium has
positive Jacobian determinant and negative trace. -/
theorem glycolysis_regime_stable :
    0 < (glycolysisJacobian (2 / 5) (3 / 5) ((3 / 5) / (2 / 5 + (3 / 5) ^ 2))).det ∧
      (glycolysisJacobian (2 / 5) (3 / 5) ((3 / 5) / (2 / 5 + (3 / 5) ^ 2))).trace < 0 := by
  refine ⟨glycolysisJacobian_equilibrium_det_pos (by norm_num) (3 / 5), ?_⟩
  exact glycolysisJacobian_equilibrium_trace_neg_of_gt (by norm_num) (3 / 5)

/-- Numerical unstable limit-cycle regime from Section 4.1: at $(a, b) = (0.04, 0.6)$, the
equilibrium has positive Jacobian determinant and strictly positive trace. -/
theorem glycolysis_regime_unstable :
    0 < (glycolysisJacobian (1 / 25) (3 / 5) ((3 / 5) / (1 / 25 + (3 / 5) ^ 2))).det ∧
      0 < (glycolysisJacobian (1 / 25) (3 / 5) ((3 / 5) / (1 / 25 + (3 / 5) ^ 2))).trace := by
  have ha₀ : (0 : ℝ) < 1 / 25 := by norm_num
  refine ⟨glycolysisJacobian_equilibrium_det_pos ha₀ (3 / 5), ?_⟩
  rw [glycolysisJacobian_equilibrium_trace ha₀ (3 / 5)]
  have hdet_pos := glycolysisJacobian_equilibrium_det_pos ha₀ (3 / 5)
  rw [div_pos_iff_of_pos_right hdet_pos]
  norm_num

/-- Linear operator matrix $A$ in the Extended Picard splitting of the glycolysis system. -/
noncomputable def glycolysisLinearMat (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, a], ![0, -a]]

/-- Unfolding identity for `glycolysisLinearMat`. -/
theorem glycolysisLinearMat_def (a : ℝ) :
    glycolysisLinearMat a = Matrix.of ![![-1, a], ![0, -a]] := by
  rfl

/-- Top-left entry of `glycolysisLinearMat`. -/
@[simp]
theorem glycolysisLinearMat_zero_zero (a : ℝ) : glycolysisLinearMat a 0 0 = -1 := by rfl

/-- Top-right entry of `glycolysisLinearMat`. -/
@[simp]
theorem glycolysisLinearMat_zero_one (a : ℝ) : glycolysisLinearMat a 0 1 = a := by rfl

/-- Bottom-left entry of `glycolysisLinearMat`. -/
@[simp]
theorem glycolysisLinearMat_one_zero (a : ℝ) : glycolysisLinearMat a 1 0 = 0 := by rfl

/-- Bottom-right entry of `glycolysisLinearMat`. -/
@[simp]
theorem glycolysisLinearMat_one_one (a : ℝ) : glycolysisLinearMat a 1 1 = -a := by rfl

/-- Nonlinear remainder $\mathbf{G}(t, \mathbf{v}) = (v_1 v_0^2, b - v_1 v_0^2)^T$ in the
Extended Picard splitting of the glycolysis system. -/
noncomputable def glycolysisNonlinearG (b : ℝ) (_t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v 1 * v 0 ^ 2, b - v 1 * v 0 ^ 2]

/-- Unfolding identity for `glycolysisNonlinearG`. -/
theorem glycolysisNonlinearG_def (b t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    glycolysisNonlinearG b t v = WithLp.toLp 2 ![v 1 * v 0 ^ 2, b - v 1 * v 0 ^ 2] := by
  rfl

/-- First coordinate of `glycolysisNonlinearG`. -/
@[simp]
theorem glycolysisNonlinearG_apply_zero (b t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    glycolysisNonlinearG b t v 0 = v 1 * v 0 ^ 2 := by
  rfl

/-- Second coordinate of `glycolysisNonlinearG`. -/
@[simp]
theorem glycolysisNonlinearG_apply_one (b t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    glycolysisNonlinearG b t v 1 = b - v 1 * v 0 ^ 2 := by
  rfl

/-- Exact Extended Picard splitting $\mathbf{F}(\mathbf{v}) = A\mathbf{v} +
\mathbf{G}(t, \mathbf{v})$ for the glycolysis system. -/
theorem glycolysisRHS_eq_linear_add_nonlinear (a b t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    glycolysisRHS a b v = matCLM (glycolysisLinearMat a) v + glycolysisNonlinearG b t v := by
  refine euclideanFinTwo_ext ?_ ?_
  · rw [PiLp.add_apply, matCLM_finTwo_apply]
    simp only [glycolysisRHS_apply_zero, glycolysisReaction_def, glycolysisLinearMat_zero_zero,
      glycolysisLinearMat_zero_one, glycolysisNonlinearG_apply_zero]
    ring
  · rw [PiLp.add_apply, matCLM_finTwo_apply]
    simp only [glycolysisRHS_apply_one, glycolysisReaction_def, glycolysisLinearMat_one_zero,
      glycolysisLinearMat_one_one, glycolysisNonlinearG_apply_one]
    ring

/-- Joint continuity of `glycolysisNonlinearG b`. -/
theorem continuous_glycolysisNonlinearG (b : ℝ) :
    Continuous (Function.uncurry (glycolysisNonlinearG b)) := by
  have hfun : Function.uncurry (glycolysisNonlinearG b) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i : Fin 2 ↦ if i = 0 then p.2 1 * p.2 0 ^ 2 else b - p.2 1 * p.2 0 ^ 2) := by
    ext p i
    fin_cases i <;> rfl
  rw [hfun]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have hc0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd
  have hc1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd
  fin_cases i
  · exact hc1.mul (hc0.pow 2)
  · exact continuous_const.sub (hc1.mul (hc0.pow 2))

/-- Joint continuity of `fun _ v ↦ glycolysisRHS a b v`. -/
theorem continuous_glycolysisRHS (a b : ℝ) :
    Continuous (Function.uncurry (fun _t : ℝ ↦ glycolysisRHS a b)) := by
  have hfun : Function.uncurry (fun _t : ℝ ↦ glycolysisRHS a b) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        matCLM (glycolysisLinearMat a) p.2 + glycolysisNonlinearG b p.1 p.2 := by
    ext p i
    exact congr_fun (congr_arg WithLp.ofLp
      (glycolysisRHS_eq_linear_add_nonlinear a b p.1 p.2)) i
  rw [hfun]
  exact ((matCLM (glycolysisLinearMat a)).continuous.comp continuous_snd).add
    (continuous_glycolysisNonlinearG b)

/-- Extended Picard differential recurrence for the Selkov glycolysis system in vector form. -/
theorem hasDerivAt_glycolysisExtendedPicardIter (a b α : ℝ)
    {y₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy₀ : ∀ x : ℝ, HasDerivAt y₀ (matCLM (glycolysisLinearMat a) (y₀ x)) x)
    (k : ℕ) (x : ℝ) :
    HasDerivAt (extendedPicardIter (glycolysisLinearMat a) (glycolysisNonlinearG b) α y₀ (k + 1))
      (matCLM (glycolysisLinearMat a)
          (extendedPicardIter (glycolysisLinearMat a) (glycolysisNonlinearG b) α y₀ (k + 1) x) +
        glycolysisNonlinearG b x
          (extendedPicardIter (glycolysisLinearMat a) (glycolysisNonlinearG b) α y₀ k x)) x :=
  hasDerivAt_extendedPicardIter (glycolysisLinearMat a)
    (continuous_glycolysisNonlinearG b) α hy₀ k x

/-- Extended Picard differential recurrence for glycolysis in coordinate form. -/
theorem hasDerivAt_glycolysisExtendedPicardIter_coords (a b α : ℝ)
    {y₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy₀ : ∀ x : ℝ, HasDerivAt y₀ (matCLM (glycolysisLinearMat a) (y₀ x)) x)
    (k : ℕ) (x : ℝ) :
    let iter := extendedPicardIter (glycolysisLinearMat a) (glycolysisNonlinearG b) α y₀
    HasDerivAt (fun t ↦ iter (k + 1) t 0)
        (-iter (k + 1) x 0 + a * iter (k + 1) x 1 + iter k x 1 * iter k x 0 ^ 2) x ∧
      HasDerivAt (fun t ↦ iter (k + 1) t 1)
        (b - a * iter (k + 1) x 1 - iter k x 1 * iter k x 0 ^ 2) x := by
  intro iter
  have hvec := hasDerivAt_glycolysisExtendedPicardIter a b α hy₀ k x
  have h0 := hasDerivAt_proj_finTwo hvec 0
  have h1 := hasDerivAt_proj_finTwo hvec 1
  rw [PiLp.add_apply, matCLM_finTwo_apply] at h0 h1
  simp only [glycolysisLinearMat_zero_zero, glycolysisLinearMat_zero_one,
    glycolysisLinearMat_one_zero, glycolysisLinearMat_one_one, glycolysisNonlinearG_apply_zero,
    glycolysisNonlinearG_apply_one] at h0 h1
  refine ⟨?_, ?_⟩
  · convert h0 using 1
    ring
  · convert h1 using 1
    ring

/-- Standard Picard differential recurrence for the Selkov glycolysis system (with zero linear
splitting matrix $A = 0$). -/
theorem hasDerivAt_glycolysisStandardPicardIter (a b α : ℝ)
    {y₀ : ℝ → EuclideanSpace ℝ (Fin 2)} (hy₀ : ∀ x : ℝ, HasDerivAt y₀ 0 x)
    (k : ℕ) (x : ℝ) :
    HasDerivAt (extendedPicardIter 0 (fun _ v ↦ glycolysisRHS a b v) α y₀ (k + 1))
      (glycolysisRHS a b
        (extendedPicardIter 0 (fun _ v ↦ glycolysisRHS a b v) α y₀ k x)) x := by
  have hy₀' : ∀ u : ℝ, HasDerivAt y₀ (matCLM 0 (y₀ u)) u := by
    intro u
    simpa [matCLM_def] using hy₀ u
  have hvec := hasDerivAt_extendedPicardIter 0 (continuous_glycolysisRHS a b) α hy₀' k x
  simpa [matCLM_def] using hvec

/-- Standard Picard differential recurrence for glycolysis in coordinate form. -/
theorem hasDerivAt_glycolysisStandardPicardIter_coords (a b α : ℝ)
    {y₀ : ℝ → EuclideanSpace ℝ (Fin 2)} (hy₀ : ∀ x : ℝ, HasDerivAt y₀ 0 x)
    (k : ℕ) (x : ℝ) :
    let iter := extendedPicardIter 0 (fun _ v ↦ glycolysisRHS a b v) α y₀
    HasDerivAt (fun t ↦ iter (k + 1) t 0)
        (-iter k x 0 + a * iter k x 1 + iter k x 1 * iter k x 0 ^ 2) x ∧
      HasDerivAt (fun t ↦ iter (k + 1) t 1)
        (b - a * iter k x 1 - iter k x 1 * iter k x 0 ^ 2) x := by
  intro iter
  have hvec := hasDerivAt_glycolysisStandardPicardIter a b α hy₀ k x
  have h0 := hasDerivAt_proj_finTwo hvec 0
  have h1 := hasDerivAt_proj_finTwo hvec 1
  simp only [glycolysisRHS_apply_zero, glycolysisRHS_apply_one, glycolysisReaction_def] at h0 h1
  refine ⟨?_, ?_⟩
  · convert h0 using 1
    ring
  · convert h1 using 1
    ring

/-! ### Section 4.2: Brusselator -/

/-- Autocatalytic cubic reaction rate $a y^2 z$ in the Brusselator system. -/
noncomputable def brusselatorReaction (a y z : ℝ) : ℝ :=
  a * y ^ 2 * z

/-- Unfolding identity for `brusselatorReaction`. -/
theorem brusselatorReaction_def (a y z : ℝ) :
    brusselatorReaction a y z = a * y ^ 2 * z := by
  rfl

/-- Right-hand side vector field of the Brusselator system on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def brusselatorRHS (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 - (1 + b) * v 0 + brusselatorReaction a (v 0) (v 1),
    b * v 0 - brusselatorReaction a (v 0) (v 1)]

/-- Unfolding identity for `brusselatorRHS`. -/
theorem brusselatorRHS_def (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    brusselatorRHS a b v = WithLp.toLp 2
      ![1 - (1 + b) * v 0 + brusselatorReaction a (v 0) (v 1),
        b * v 0 - brusselatorReaction a (v 0) (v 1)] := by
  rfl

/-- First coordinate of `brusselatorRHS`. -/
@[simp]
theorem brusselatorRHS_apply_zero (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    brusselatorRHS a b v 0 = 1 - (1 + b) * v 0 + brusselatorReaction a (v 0) (v 1) := by
  rfl

/-- Second coordinate of `brusselatorRHS`. -/
@[simp]
theorem brusselatorRHS_apply_one (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    brusselatorRHS a b v 1 = b * v 0 - brusselatorReaction a (v 0) (v 1) := by
  rfl

/-- Equilibrium point $(1, b / a)$ of the Brusselator system. -/
noncomputable def brusselatorEquilibrium (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, b / a]

/-- Unfolding identity for `brusselatorEquilibrium`. -/
theorem brusselatorEquilibrium_def (a b : ℝ) :
    brusselatorEquilibrium a b = WithLp.toLp 2 ![1, b / a] := by
  rfl

/-- First coordinate of `brusselatorEquilibrium`. -/
@[simp]
theorem brusselatorEquilibrium_zero (a b : ℝ) :
    brusselatorEquilibrium a b 0 = 1 := by
  rfl

/-- Second coordinate of `brusselatorEquilibrium`. -/
@[simp]
theorem brusselatorEquilibrium_one (a b : ℝ) :
    brusselatorEquilibrium a b 1 = b / a := by
  rfl

/-- Uniqueness of the Brusselator fixed point: for $a > 0$, `brusselatorRHS a b v = 0` holds if
and only if `v = brusselatorEquilibrium a b`. -/
theorem brusselatorRHS_eq_zero_iff {a : ℝ} (ha : 0 < a) (b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    brusselatorRHS a b v = 0 ↔ v = brusselatorEquilibrium a b := by
  have ha0 : a ≠ 0 := ha.ne'
  constructor
  · intro hv
    have h0 : brusselatorRHS a b v 0 = 0 := by rw [hv]; rfl
    have h1 : brusselatorRHS a b v 1 = 0 := by rw [hv]; rfl
    simp only [brusselatorRHS_apply_zero, brusselatorRHS_apply_one,
      brusselatorReaction_def] at h0 h1
    have hv0 : v 0 = 1 := by linarith
    have hv1 : v 1 = b / a := by
      rw [hv0] at h1
      exact (eq_div_iff_mul_eq ha0).mpr (by linarith)
    exact euclideanFinTwo_ext hv0 hv1
  · intro hv
    subst hv
    refine euclideanFinTwo_ext ?_ ?_
    · simp only [brusselatorRHS_apply_zero, brusselatorEquilibrium_zero,
        brusselatorEquilibrium_one, brusselatorReaction_def, PiLp.zero_apply]
      field_simp
      ring
    · simp only [brusselatorRHS_apply_one, brusselatorEquilibrium_zero,
        brusselatorEquilibrium_one, brusselatorReaction_def, PiLp.zero_apply]
      field_simp
      ring

/-- Verification that `brusselatorEquilibrium a b` is a zero of `brusselatorRHS a b` for $a > 0$. -/
theorem brusselatorRHS_equilibrium {a : ℝ} (ha : 0 < a) (b : ℝ) :
    brusselatorRHS a b (brusselatorEquilibrium a b) = 0 :=
  (brusselatorRHS_eq_zero_iff ha b (brusselatorEquilibrium a b)).mpr rfl

/-- Jacobian matrix of `brusselatorRHS a b` at state $(y, z)$. -/
noncomputable def brusselatorJacobian (a b y z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(1 + b) + 2 * a * y * z, a * y ^ 2], ![b - 2 * a * y * z, -a * y ^ 2]]

/-- Unfolding identity for `brusselatorJacobian`. -/
theorem brusselatorJacobian_def (a b y z : ℝ) :
    brusselatorJacobian a b y z =
      Matrix.of ![![-(1 + b) + 2 * a * y * z, a * y ^ 2], ![b - 2 * a * y * z, -a * y ^ 2]] := by
  rfl

/-- Top-left entry of `brusselatorJacobian`. -/
@[simp]
theorem brusselatorJacobian_zero_zero (a b y z : ℝ) :
    brusselatorJacobian a b y z 0 0 = -(1 + b) + 2 * a * y * z := by
  rfl

/-- Top-right entry of `brusselatorJacobian`. -/
@[simp]
theorem brusselatorJacobian_zero_one (a b y z : ℝ) :
    brusselatorJacobian a b y z 0 1 = a * y ^ 2 := by
  rfl

/-- Bottom-left entry of `brusselatorJacobian`. -/
@[simp]
theorem brusselatorJacobian_one_zero (a b y z : ℝ) :
    brusselatorJacobian a b y z 1 0 = b - 2 * a * y * z := by
  rfl

/-- Bottom-right entry of `brusselatorJacobian`. -/
@[simp]
theorem brusselatorJacobian_one_one (a b y z : ℝ) :
    brusselatorJacobian a b y z 1 1 = -a * y ^ 2 := by
  rfl

/-- Exact Fréchet differentiability of `brusselatorRHS a b` with derivative given by
`brusselatorJacobian`. -/
theorem hasFDerivAt_brusselatorRHS (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (brusselatorRHS a b) (matCLM (brusselatorJacobian a b (v 0) (v 1))) v := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hp₀ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) p₀ v := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) p₁ v := p₁.hasFDerivAt
  have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ a * u 0 ^ 2)
      (a • ((2 • (v 0) ^ 1) • p₀)) v := (hp₀.pow 2).const_mul a
  have hreac : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ brusselatorReaction a (u 0) (u 1))
      ((a * v 0 ^ 2) • p₁ + v 1 • (a • ((2 • (v 0) ^ 1) • p₀))) v := by
    have hmul := hsq.mul hp₁
    convert hmul using 1
    ext u
    simp only [Pi.mul_apply, brusselatorReaction_def]
  have h₀ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦
        1 - (1 + b) * u 0 + brusselatorReaction a (u 0) (u 1))
      (-((1 + b) • p₀) + ((a * v 0 ^ 2) • p₁ + v 1 • (a • ((2 • (v 0) ^ 1) • p₀)))) v := by
    have hsub := (hasFDerivAt_const 1 v).sub (hp₀.const_mul (1 + b))
    rw [zero_sub] at hsub
    have hsum := hsub.add hreac
    convert hsum using 1
  have h₁ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦
        b * u 0 - brusselatorReaction a (u 0) (u 1))
      (b • p₀ - ((a * v 0 ^ 2) • p₁ + v 1 • (a • ((2 • (v 0) ^ 1) • p₀)))) v := by
    have hsub := (hp₀.const_mul b).sub hreac
    convert hsub using 1
  refine hasFDerivAt_euclideanFinTwo h₀ h₁ ?_ ?_
  · intro w
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, brusselatorJacobian_zero_zero,
      brusselatorJacobian_zero_one, p₀, p₁, EuclideanSpace.coe_proj]
    ring
  · intro w
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, brusselatorJacobian_one_zero,
      brusselatorJacobian_one_one, p₀, p₁, EuclideanSpace.coe_proj]
    ring

/-- Determinant of `brusselatorJacobian a b y z`. -/
theorem brusselatorJacobian_det (a b y z : ℝ) :
    (brusselatorJacobian a b y z).det = a * y ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [brusselatorJacobian_zero_zero, brusselatorJacobian_zero_one,
    brusselatorJacobian_one_zero, brusselatorJacobian_one_one]
  ring

/-- Determinant of the Brusselator Jacobian at the equilibrium $(1, b/a)$ equals $a$. -/
theorem brusselatorJacobian_equilibrium_det (a b : ℝ) :
    (brusselatorJacobian a b 1 (b / a)).det = a := by
  rw [brusselatorJacobian_det]
  ring

/-- Positivity of the Brusselator Jacobian determinant at the equilibrium for $a > 0$. -/
theorem brusselatorJacobian_equilibrium_det_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    0 < (brusselatorJacobian a b 1 (b / a)).det := by
  rw [brusselatorJacobian_equilibrium_det]
  exact ha

/-- Trace of the Brusselator Jacobian at the equilibrium $(1, b/a)$ equals $b - a - 1$ for
$a > 0$. -/
theorem brusselatorJacobian_equilibrium_trace {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (brusselatorJacobian a b 1 (b / a)).trace = b - a - 1 := by
  rw [Matrix.trace_fin_two]
  simp only [brusselatorJacobian_zero_zero, brusselatorJacobian_one_one]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp
  ring

/-- Linear stability threshold for the Brusselator equilibrium: $\tau < 0 \iff b < 1 + a$. -/
theorem brusselatorJacobian_equilibrium_trace_lt_zero_iff {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (brusselatorJacobian a b 1 (b / a)).trace < 0 ↔ b < 1 + a := by
  rw [brusselatorJacobian_equilibrium_trace ha b]
  constructor <;> intro h <;> linarith

/-- Linear instability threshold for the Brusselator equilibrium: $\tau > 0 \iff 1 + a < b$. -/
theorem brusselatorJacobian_equilibrium_trace_gt_zero_iff {a : ℝ} (ha : 0 < a) (b : ℝ) :
    0 < (brusselatorJacobian a b 1 (b / a)).trace ↔ 1 + a < b := by
  rw [brusselatorJacobian_equilibrium_trace ha b]
  constructor <;> intro h <;> linarith

/-- Numerical limit-cycle regime from Section 4.2: at $a = 1$ and $b = 5/2$, the equilibrium
Jacobian has determinant $1$ and trace $1/2 > 0$. -/
theorem brusselator_regime_unstable :
    (brusselatorJacobian 1 (5 / 2) 1 ((5 / 2) / 1)).det = 1 ∧
      (brusselatorJacobian 1 (5 / 2) 1 ((5 / 2) / 1)).trace = 1 / 2 ∧
      0 < (brusselatorJacobian 1 (5 / 2) 1 ((5 / 2) / 1)).trace := by
  rw [brusselatorJacobian_equilibrium_det, brusselatorJacobian_equilibrium_trace (by norm_num)]
  norm_num

/-- Linear operator matrix $A$ in the Extended Picard splitting of the Brusselator system. -/
noncomputable def brusselatorLinearMat (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(1 + b), 0], ![b, 0]]

/-- Unfolding identity for `brusselatorLinearMat`. -/
theorem brusselatorLinearMat_def (b : ℝ) :
    brusselatorLinearMat b = Matrix.of ![![-(1 + b), 0], ![b, 0]] := by
  rfl

/-- Top-left entry of `brusselatorLinearMat`. -/
@[simp]
theorem brusselatorLinearMat_zero_zero (b : ℝ) : brusselatorLinearMat b 0 0 = -(1 + b) := by rfl

/-- Top-right entry of `brusselatorLinearMat`. -/
@[simp]
theorem brusselatorLinearMat_zero_one (b : ℝ) : brusselatorLinearMat b 0 1 = 0 := by rfl

/-- Bottom-left entry of `brusselatorLinearMat`. -/
@[simp]
theorem brusselatorLinearMat_one_zero (b : ℝ) : brusselatorLinearMat b 1 0 = b := by rfl

/-- Bottom-right entry of `brusselatorLinearMat`. -/
@[simp]
theorem brusselatorLinearMat_one_one (b : ℝ) : brusselatorLinearMat b 1 1 = 0 := by rfl

/-- Nonlinear remainder $\mathbf{G}(t, \mathbf{v}) = (1 + a v_1 v_0^2, -a v_1 v_0^2)^T$ in
the Extended Picard splitting of the Brusselator system. -/
noncomputable def brusselatorNonlinearG (a : ℝ) (_t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 + a * v 1 * v 0 ^ 2, -a * v 1 * v 0 ^ 2]

/-- Unfolding identity for `brusselatorNonlinearG`. -/
theorem brusselatorNonlinearG_def (a t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    brusselatorNonlinearG a t v =
      WithLp.toLp 2 ![1 + a * v 1 * v 0 ^ 2, -a * v 1 * v 0 ^ 2] := by
  rfl

/-- First coordinate of `brusselatorNonlinearG`. -/
@[simp]
theorem brusselatorNonlinearG_apply_zero (a t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    brusselatorNonlinearG a t v 0 = 1 + a * v 1 * v 0 ^ 2 := by
  rfl

/-- Second coordinate of `brusselatorNonlinearG`. -/
@[simp]
theorem brusselatorNonlinearG_apply_one (a t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    brusselatorNonlinearG a t v 1 = -a * v 1 * v 0 ^ 2 := by
  rfl

/-- Exact Extended Picard splitting for the Brusselator system. -/
theorem brusselatorRHS_eq_linear_add_nonlinear (a b t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    brusselatorRHS a b v = matCLM (brusselatorLinearMat b) v + brusselatorNonlinearG a t v := by
  refine euclideanFinTwo_ext ?_ ?_
  · rw [PiLp.add_apply, matCLM_finTwo_apply]
    simp only [brusselatorRHS_apply_zero, brusselatorReaction_def, brusselatorLinearMat_zero_zero,
      brusselatorLinearMat_zero_one, brusselatorNonlinearG_apply_zero]
    ring
  · rw [PiLp.add_apply, matCLM_finTwo_apply]
    simp only [brusselatorRHS_apply_one, brusselatorReaction_def, brusselatorLinearMat_one_zero,
      brusselatorLinearMat_one_one, brusselatorNonlinearG_apply_one]
    ring

/-- Joint continuity of `brusselatorNonlinearG a`. -/
theorem continuous_brusselatorNonlinearG (a : ℝ) :
    Continuous (Function.uncurry (brusselatorNonlinearG a)) := by
  have hfun : Function.uncurry (brusselatorNonlinearG a) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i : Fin 2 ↦
          if i = 0 then 1 + a * p.2 1 * p.2 0 ^ 2 else -a * p.2 1 * p.2 0 ^ 2) := by
    ext p i
    fin_cases i <;> rfl
  rw [hfun]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have hc0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd
  have hc1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd
  fin_cases i
  · exact continuous_const.add (((continuous_const.mul hc1).mul (hc0.pow 2)))
  · exact (continuous_const.mul hc1).mul (hc0.pow 2)

/-- Extended Picard differential recurrence for the Brusselator system in vector form. -/
theorem hasDerivAt_brusselatorExtendedPicardIter (a b α : ℝ)
    {y₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy₀ : ∀ x : ℝ, HasDerivAt y₀ (matCLM (brusselatorLinearMat b) (y₀ x)) x)
    (k : ℕ) (x : ℝ) :
    HasDerivAt (extendedPicardIter (brusselatorLinearMat b) (brusselatorNonlinearG a) α y₀ (k + 1))
      (matCLM (brusselatorLinearMat b)
          (extendedPicardIter (brusselatorLinearMat b) (brusselatorNonlinearG a) α y₀ (k + 1) x) +
        brusselatorNonlinearG a x
          (extendedPicardIter (brusselatorLinearMat b) (brusselatorNonlinearG a) α y₀ k x)) x :=
  hasDerivAt_extendedPicardIter (brusselatorLinearMat b) (continuous_brusselatorNonlinearG a) α hy₀
    k x

/-- Extended Picard differential recurrence for the Brusselator system in coordinate form. -/
theorem hasDerivAt_brusselatorExtendedPicardIter_coords (a b α : ℝ)
    {y₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy₀ : ∀ x : ℝ, HasDerivAt y₀ (matCLM (brusselatorLinearMat b) (y₀ x)) x)
    (k : ℕ) (x : ℝ) :
    let iter := extendedPicardIter (brusselatorLinearMat b) (brusselatorNonlinearG a) α y₀
    HasDerivAt (fun t ↦ iter (k + 1) t 0)
        (-(1 + b) * iter (k + 1) x 0 + 1 + a * iter k x 1 * iter k x 0 ^ 2) x ∧
      HasDerivAt (fun t ↦ iter (k + 1) t 1)
        (b * iter (k + 1) x 0 - a * iter k x 1 * iter k x 0 ^ 2) x := by
  intro iter
  have hvec := hasDerivAt_brusselatorExtendedPicardIter a b α hy₀ k x
  have h0 := hasDerivAt_proj_finTwo hvec 0
  have h1 := hasDerivAt_proj_finTwo hvec 1
  rw [PiLp.add_apply, matCLM_finTwo_apply] at h0 h1
  simp only [brusselatorLinearMat_zero_zero, brusselatorLinearMat_zero_one,
    brusselatorLinearMat_one_zero, brusselatorLinearMat_one_one, brusselatorNonlinearG_apply_zero,
    brusselatorNonlinearG_apply_one] at h0 h1
  refine ⟨?_, ?_⟩
  · convert h0 using 1
    ring
  · convert h1 using 1
    ring

/-- Nonlinear forcing function $F(w, w')$ in the transformed second-order Brusselator equation
$w'' + a w = F(w, w')$. -/
noncomputable def brusselatorTransformedF (a b w w' : ℝ) : ℝ :=
  a + b - (1 + b + a * (3 - 2 * w)) * w' - a * (w - 3) * w' ^ 2 - a * w' ^ 3

/-- Unfolding identity for `brusselatorTransformedF`. -/
theorem brusselatorTransformedF_def (a b w w' : ℝ) :
    brusselatorTransformedF a b w w' =
      a + b - (1 + b + a * (3 - 2 * w)) * w' - a * (w - 3) * w' ^ 2 - a * w' ^ 3 := by
  rfl

/-- Algebraic identity connecting `brusselatorTransformedF` under $w = y + z$, $w' = 1 - y$ to
the first Brusselator equation. -/
theorem brusselatorTransformedF_identity (a b y z : ℝ) :
    brusselatorTransformedF a b (y + z) (1 - y) =
      a * (y + z) - (1 - (1 + b) * y + brusselatorReaction a y z) := by
  rw [brusselatorTransformedF_def, brusselatorReaction_def]
  ring

/-- Second-order reduction of the Brusselator system: on any open set $U \subseteq \mathbb{R}$,
any differentiable solution $(y, z)$ gives rise to $w = y + z$ satisfying $w' = 1 - y$ and
$w''(t) + a w(t) = F(w(t), w'(t))$. -/
theorem brusselator_secondOrder_reduction {a b : ℝ} {y z : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hy : ∀ t ∈ U, HasDerivAt y (1 - (1 + b) * y t + brusselatorReaction a (y t) (z t)) t)
    (hz : ∀ t ∈ U, HasDerivAt z (b * y t - brusselatorReaction a (y t) (z t)) t)
    {t : ℝ} (ht : t ∈ U) :
    let w := fun s ↦ y s + z s
    HasDerivAt w (1 - y t) t ∧
      HasDerivAt (deriv w) (-a * w t + brusselatorTransformedF a b (w t) (deriv w t)) t ∧
      deriv (deriv w) t + a * w t = brusselatorTransformedF a b (w t) (deriv w t) := by
  intro w
  have hw_all : ∀ s ∈ U, HasDerivAt w (1 - y s) s := by
    intro s hs
    have hsum := (hy s hs).add (hz s hs)
    convert hsum using 1
    ring
  have hwt : HasDerivAt w (1 - y t) t := hw_all t ht
  have hdw_eq : deriv w =ᶠ[nhds t] (fun s ↦ 1 - y s) := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact (hw_all s hs).deriv
  have hdw_rhs : HasDerivAt (fun s ↦ 1 - y s)
      (-a * w t + brusselatorTransformedF a b (w t) (1 - y t)) t := by
    have hneg := (hasDerivAt_const t (1 : ℝ)).sub (hy t ht)
    convert hneg using 1
    rw [brusselatorTransformedF_identity]
    dsimp [w]
    ring
  have hdw : HasDerivAt (deriv w) (-a * w t + brusselatorTransformedF a b (w t) (deriv w t)) t := by
    rw [hwt.deriv]
    exact hdw_rhs.congr_of_eventuallyEq hdw_eq
  refine ⟨hwt, hdw, ?_⟩
  rw [hdw.deriv]
  ring

/-- Inverse reconstruction from the transformed first-order Brusselator system: if $(W, Z)$ solves
$W' = Z$, $Z' = -a W + F(W, Z)$, then $y = 1 - Z$ and $z = W - 1 + Z$ satisfy $y + z = W$ and
solve the original Brusselator system. -/
theorem brusselator_of_transformed_system {a b : ℝ} {W Z : ℝ → ℝ} {t : ℝ}
    (hW : HasDerivAt W (Z t) t)
    (hZ : HasDerivAt Z (-a * W t + brusselatorTransformedF a b (W t) (Z t)) t) :
    let y := fun s ↦ 1 - Z s
    let z := fun s ↦ W s - 1 + Z s
    (∀ s, y s + z s = W s) ∧
      HasDerivAt y (1 - (1 + b) * y t + brusselatorReaction a (y t) (z t)) t ∧
      HasDerivAt z (b * y t - brusselatorReaction a (y t) (z t)) t := by
  intro y z
  refine ⟨fun s ↦ by dsimp [y, z]; ring, ?_, ?_⟩
  · have hy' := (hasDerivAt_const t (1 : ℝ)).sub hZ
    convert hy' using 1
    have hW_eq : W t = y t + z t := by dsimp [y, z]; ring
    have hZ_eq : Z t = 1 - y t := by dsimp [y]; ring
    rw [hW_eq, hZ_eq, brusselatorTransformedF_identity]
    ring
  · have hz' := (hW.sub (hasDerivAt_const t (1 : ℝ))).add hZ
    convert hz' using 1
    have hW_eq : W t = y t + z t := by dsimp [y, z]; ring
    have hZ_eq : Z t = 1 - y t := by dsimp [y]; ring
    rw [hW_eq, hZ_eq, brusselatorTransformedF_identity]
    ring

/-- Exact bidirectional equivalence on any subset $U \subseteq \mathbb{R}$ between solutions
$(y, z)$ of the Brusselator system and solutions $(W, Z) = (y + z, 1 - y)$ of the transformed
first-order system. -/
theorem brusselator_transformed_system_equiv {a b : ℝ} {y z : ℝ → ℝ} {U : Set ℝ} :
    (∀ t ∈ U,
        HasDerivAt y (1 - (1 + b) * y t + brusselatorReaction a (y t) (z t)) t ∧
        HasDerivAt z (b * y t - brusselatorReaction a (y t) (z t)) t) ↔
      (∀ t ∈ U,
        HasDerivAt (fun s ↦ y s + z s) (1 - y t) t ∧
        HasDerivAt (fun s ↦ 1 - y s)
          (-a * (y t + z t) + brusselatorTransformedF a b (y t + z t) (1 - y t)) t) := by
  constructor
  · intro h t ht
    obtain ⟨hy, hz⟩ := h t ht
    refine ⟨?_, ?_⟩
    · convert hy.add hz using 1
      ring
    · convert (hasDerivAt_const t (1 : ℝ)).sub hy using 1
      rw [brusselatorTransformedF_identity]
      ring
  · intro h t ht
    obtain ⟨hW, hZ⟩ := h t ht
    have hy' := (hasDerivAt_const t (1 : ℝ)).sub hZ
    have hz' := (hW.sub (hasDerivAt_const t (1 : ℝ))).add hZ
    have hy_fun : (fun s ↦ 1 - (1 - y s)) = y := by ext s; ring
    have hz_fun : (fun s ↦ y s + z s - 1 + (1 - y s)) = z := by ext s; ring
    refine ⟨?_, ?_⟩
    · rw [← hy_fun]
      convert hy' using 1
      simp only [brusselatorTransformedF_identity, brusselatorReaction_def]
      ring
    · rw [← hz_fun]
      convert hz' using 1
      simp only [brusselatorTransformedF_identity, brusselatorReaction_def]
      ring

end Papers.arxiv_2503_02856
