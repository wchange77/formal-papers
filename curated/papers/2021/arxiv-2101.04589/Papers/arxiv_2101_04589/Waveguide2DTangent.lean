module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Gradoni, Federico Panichi, Giorgio
   Turchetti, "Propagation of rays in 2D and 3D waveguides: a stability analysis with Lyapunov
   and Reversibility fast indicators", arXiv:2101.04589 (v1), https://arxiv.org/abs/2101.04589,
   DOI: https://doi.org/10.1063/5.0043782. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04589.Waveguide2D
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Matrix.Block
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arcsin
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# 2D Corrugated Waveguide Tangent Map and Cosine Model Linearization

Formalization of the Appendix A implicit transit-time derivatives (`eqA1`), the 2D corrugated
waveguide tangent map Jacobian (`eqA3`) with Fréchet differentiability and `Sp(1, ℝ)`
symplecticity, the `ε → 0` unperturbed limit (`eqA4`), the `x = 2π x'` rescaled Jacobian (`eqA5`),
and the Section 5 `f(x) = cos x` fixed points, linearizations, and elliptic/hyperbolic
conjugacies (`eq28`–`eq30`) from Gradoni–Panichi–Turchetti (`arXiv:2101.04589v1`).

## Source Correspondence
`paper.tex`, Section 5 (`eq28`–`eq30`, lines 814–876) and
Appendix A (`eqA1`–`eqA5`, lines 1371–1458).

## Formalization Notes
None in the definitions and identities of this module.
-/

namespace Papers.arxiv_2101_04589

public section

open Filter Matrix
open scoped Topology

section ImplicitTransitDerivatives

/-- Strict partial derivative `∂τ/∂x` of the implicit transit-time function (`eqA1`). -/
theorem hasStrictDerivAt_transitTime2D_x {f f' : ℝ → ℝ} {ε x₀ v₀ : ℝ} {τ : ℝ × ℝ → ℝ}
    (hv : |v₀| < 1)
    (hf : HasStrictDerivAt f (f' (x₀ + τ (x₀, v₀) * v₀)) (x₀ + τ (x₀, v₀) * v₀))
    (hroot : ∀ᶠ z in 𝓝 (x₀, v₀), transitEq2D f ε z.1 z.2 (τ z) = 0)
    (hcont : ContinuousAt τ (x₀, v₀))
    (hnondeg : Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ (x₀, v₀) * v₀) ≠ 0) :
    HasStrictDerivAt (fun x ↦ τ (x, v₀)) ((ε * f' (x₀ + τ (x₀, v₀) * v₀)) /
      (Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ (x₀, v₀) * v₀))) x₀ := by
  have hτ := hasStrictFDerivAt_transitTime2D hv hf hroot hcont hnondeg
  have hline : HasStrictDerivAt (fun x : ℝ ↦ (x, v₀)) (1, 0) x₀ :=
    (hasStrictDerivAt_id x₀).prodMk (hasStrictDerivAt_const x₀ v₀)
  simpa [Function.comp_def, smul_eq_mul] using! hτ.comp_hasStrictDerivAt x₀ hline

/-- Scalar derivative `∂τ/∂x` of the implicit transit-time function (`eqA1`). -/
theorem hasDerivAt_transitTime2D_x {f f' : ℝ → ℝ} {ε x₀ v₀ : ℝ} {τ : ℝ × ℝ → ℝ}
    (hv : |v₀| < 1)
    (hf : HasStrictDerivAt f (f' (x₀ + τ (x₀, v₀) * v₀)) (x₀ + τ (x₀, v₀) * v₀))
    (hroot : ∀ᶠ z in 𝓝 (x₀, v₀), transitEq2D f ε z.1 z.2 (τ z) = 0)
    (hcont : ContinuousAt τ (x₀, v₀))
    (hnondeg : Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ (x₀, v₀) * v₀) ≠ 0) :
    HasDerivAt (fun x ↦ τ (x, v₀)) ((ε * f' (x₀ + τ (x₀, v₀) * v₀)) /
      (Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ (x₀, v₀) * v₀))) x₀ :=
  (hasStrictDerivAt_transitTime2D_x hv hf hroot hcont hnondeg).hasDerivAt

/-- Strict partial derivative `∂τ/∂v` of the implicit transit-time function (`eqA1`). -/
theorem hasStrictDerivAt_transitTime2D_v {f f' : ℝ → ℝ} {ε x₀ v₀ : ℝ} {τ : ℝ × ℝ → ℝ}
    (hv : |v₀| < 1)
    (hf : HasStrictDerivAt f (f' (x₀ + τ (x₀, v₀) * v₀)) (x₀ + τ (x₀, v₀) * v₀))
    (hroot : ∀ᶠ z in 𝓝 (x₀, v₀), transitEq2D f ε z.1 z.2 (τ z) = 0)
    (hcont : ContinuousAt τ (x₀, v₀))
    (hnondeg : Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ (x₀, v₀) * v₀) ≠ 0) :
    HasStrictDerivAt (fun v ↦ τ (x₀, v)) ((ε * τ (x₀, v₀) * f' (x₀ + τ (x₀, v₀) * v₀) +
        τ (x₀, v₀) * v₀ / Real.sqrt (1 - v₀ ^ 2)) /
      (Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ (x₀, v₀) * v₀))) v₀ := by
  have hτ := hasStrictFDerivAt_transitTime2D hv hf hroot hcont hnondeg
  have hline : HasStrictDerivAt (fun v : ℝ ↦ (x₀, v)) (0, 1) v₀ :=
    (hasStrictDerivAt_const v₀ x₀).prodMk (hasStrictDerivAt_id v₀)
  simpa [Function.comp_def, smul_eq_mul] using! hτ.comp_hasStrictDerivAt v₀ hline

/-- Scalar derivative `∂τ/∂v` of the implicit transit-time function (`eqA1`). -/
theorem hasDerivAt_transitTime2D_v {f f' : ℝ → ℝ} {ε x₀ v₀ : ℝ} {τ : ℝ × ℝ → ℝ}
    (hv : |v₀| < 1)
    (hf : HasStrictDerivAt f (f' (x₀ + τ (x₀, v₀) * v₀)) (x₀ + τ (x₀, v₀) * v₀))
    (hroot : ∀ᶠ z in 𝓝 (x₀, v₀), transitEq2D f ε z.1 z.2 (τ z) = 0)
    (hcont : ContinuousAt τ (x₀, v₀))
    (hnondeg : Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ (x₀, v₀) * v₀) ≠ 0) :
    HasDerivAt (fun v ↦ τ (x₀, v)) ((ε * τ (x₀, v₀) * f' (x₀ + τ (x₀, v₀) * v₀) +
        τ (x₀, v₀) * v₀ / Real.sqrt (1 - v₀ ^ 2)) /
      (Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ (x₀, v₀) * v₀))) v₀ :=
  (hasStrictDerivAt_transitTime2D_v hv hf hroot hcont hnondeg).hasDerivAt

end ImplicitTransitDerivatives

section CorrugatedJacobian2D

/-- Continuous linear map on `ℝ × ℝ` induced by a `Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ`. -/
noncomputable def prodMatrixCLM (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (M (Sum.inl 0) (Sum.inl 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      M (Sum.inl 0) (Sum.inr 0) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (M (Sum.inr 0) (Sum.inl 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      M (Sum.inr 0) (Sum.inr 0) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem prodMatrixCLM_def (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    prodMatrixCLM M = (M (Sum.inl 0) (Sum.inl 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        M (Sum.inl 0) (Sum.inr 0) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (M (Sum.inr 0) (Sum.inl 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        M (Sum.inr 0) (Sum.inr 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by rfl

@[simp] theorem prodMatrixCLM_apply (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (p : ℝ × ℝ) :
    prodMatrixCLM M p = (M (Sum.inl 0) (Sum.inl 0) * p.1 + M (Sum.inl 0) (Sum.inr 0) * p.2,
      M (Sum.inr 0) (Sum.inl 0) * p.1 + M (Sum.inr 0) (Sum.inr 0) * p.2) := by
  simp [prodMatrixCLM]

private abbrev matTwoSum (a b c d : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) (Matrix.of fun _ _ ↦ b)
    (Matrix.of fun _ _ ↦ c) (Matrix.of fun _ _ ↦ d)

private lemma finSum0 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 := rfl
private lemma finSum1 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 := rfl

private lemma det_sum_fin_one (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    M.det = M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0) -
      M (Sum.inl 0) (Sum.inr 0) * M (Sum.inr 0) (Sum.inl 0) := by
  rw [← Matrix.det_reindex_self (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2), Matrix.det_fin_two]
  simp [Matrix.reindex_apply, finSum0, finSum1]

private lemma reindex_matTwoSum (a b c d : ℝ) :
    Matrix.reindexRingEquiv ℝ (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) (matTwoSum a b c d) =
      !![a, b; c, d] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.coe_reindexRingEquiv, Matrix.reindex_apply, finSum0, finSum1]

private lemma trace_reindex_sum_fin_one (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    (Matrix.reindexRingEquiv ℝ (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) M).trace = M.trace := by
  rw [Matrix.trace_fin_two, Matrix.coe_reindexRingEquiv]
  simp [Matrix.reindex_apply, finSum0, finSum1, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private lemma mat_fin_two_ext {a b c d a' b' c' d' : ℝ}
    (h00 : a = a') (h01 : b = b') (h10 : c = c') (h11 : d = d') :
    !![a, b; c, d] = !![a', b'; c', d'] := by subst h00 h01 h10 h11; rfl

/-- Explicit `2 × 2` tangent map Jacobian of the corrugated 2D waveguide map (`eqA3`). -/
noncomputable def corrugated2DJacobian (f' f'' : ℝ → ℝ) (ε τ : ℝ) (z : ℝ × ℝ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  let x := z.1; let v := z.2; let fp := f' (x + τ * v); let fpp := f'' (x + τ * v)
  let vz := Real.sqrt (1 - v ^ 2)
  let v₁ := v - 2 * (ε ^ 2 * fp ^ 2 * v - ε * fp * vz) / (1 + ε ^ 2 * fp ^ 2)
  let vz₁ := Real.sqrt (1 - v₁ ^ 2)
  let τx := (ε * fp) / (vz - ε * v * fp); let τv := (ε * τ * fp + τ * v / vz) / (vz - ε * v * fp)
  let κ := (2 * ε * fpp / (1 + ε ^ 2 * fp ^ 2) ^ 2) *
    (-2 * ε * v * fp + vz * (1 - ε ^ 2 * fp ^ 2))
  let dv₁dx := κ * (1 + v * τx)
  let dv₁dv := 1 - (2 * ε * fp / (1 + ε ^ 2 * fp ^ 2)) * (ε * fp + v / vz) + κ * (τ + v * τv)
  let dx₁dx := 1 + (v + v₁ * vz / vz₁) * τx + τ * vz / (1 - v₁ ^ 2) ^ (3 / 2 : ℝ) * dv₁dx
  let dx₁dv := τ + (v + v₁ * vz / vz₁) * τv + τ * vz / (1 - v₁ ^ 2) ^ (3 / 2 : ℝ) * dv₁dv -
    τ * (v / vz) * (v₁ / vz₁)
  matTwoSum dx₁dx dx₁dv dv₁dx dv₁dv

theorem corrugated2DJacobian_def (f' f'' : ℝ → ℝ) (ε τ x v : ℝ) :
    corrugated2DJacobian f' f'' ε τ (x, v) = Matrix.fromBlocks
      (Matrix.of fun _ _ ↦ corrugated2DJacobian f' f'' ε τ (x, v) (Sum.inl 0) (Sum.inl 0))
      (Matrix.of fun _ _ ↦ corrugated2DJacobian f' f'' ε τ (x, v) (Sum.inl 0) (Sum.inr 0))
      (Matrix.of fun _ _ ↦ corrugated2DJacobian f' f'' ε τ (x, v) (Sum.inr 0) (Sum.inl 0))
      (Matrix.of fun _ _ ↦ corrugated2DJacobian f' f'' ε τ (x, v) (Sum.inr 0) (Sum.inr 0)) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem corrugated2DJacobian_inr_inl (f' f'' : ℝ → ℝ) (ε τ x v : ℝ) :
    corrugated2DJacobian f' f'' ε τ (x, v) (Sum.inr 0) (Sum.inl 0) =
      (2 * ε * f'' (x + τ * v) / (1 + ε ^ 2 * f' (x + τ * v) ^ 2) ^ 2) *
        (-2 * ε * v * f' (x + τ * v) + Real.sqrt (1 - v ^ 2) *
          (1 - ε ^ 2 * f' (x + τ * v) ^ 2)) *
        (1 + v * ((ε * f' (x + τ * v)) /
          (Real.sqrt (1 - v ^ 2) - ε * v * f' (x + τ * v)))) := by rfl

@[simp] theorem corrugated2DJacobian_inr_inr (f' f'' : ℝ → ℝ) (ε τ x v : ℝ) :
    corrugated2DJacobian f' f'' ε τ (x, v) (Sum.inr 0) (Sum.inr 0) =
      1 - (2 * ε * f' (x + τ * v) / (1 + ε ^ 2 * f' (x + τ * v) ^ 2)) *
          (ε * f' (x + τ * v) + v / Real.sqrt (1 - v ^ 2)) +
        (2 * ε * f'' (x + τ * v) / (1 + ε ^ 2 * f' (x + τ * v) ^ 2) ^ 2) *
          (-2 * ε * v * f' (x + τ * v) + Real.sqrt (1 - v ^ 2) *
            (1 - ε ^ 2 * f' (x + τ * v) ^ 2)) *
          (τ + v * ((ε * τ * f' (x + τ * v) + τ * v / Real.sqrt (1 - v ^ 2)) /
            (Real.sqrt (1 - v ^ 2) - ε * v * f' (x + τ * v)))) := by rfl

@[simp] theorem corrugated2DJacobian_inl_inl (f' f'' : ℝ → ℝ) (ε τ x v : ℝ) :
    corrugated2DJacobian f' f'' ε τ (x, v) (Sum.inl 0) (Sum.inl 0) =
      let fp := f' (x + τ * v); let vz := Real.sqrt (1 - v ^ 2)
      let v₁ := v - 2 * (ε ^ 2 * fp ^ 2 * v - ε * fp * vz) / (1 + ε ^ 2 * fp ^ 2)
      1 + (v + v₁ * vz / Real.sqrt (1 - v₁ ^ 2)) * ((ε * fp) / (vz - ε * v * fp)) +
        τ * vz / (1 - v₁ ^ 2) ^ (3 / 2 : ℝ) *
          corrugated2DJacobian f' f'' ε τ (x, v) (Sum.inr 0) (Sum.inl 0) := by rfl

@[simp] theorem corrugated2DJacobian_inl_inr (f' f'' : ℝ → ℝ) (ε τ x v : ℝ) :
    corrugated2DJacobian f' f'' ε τ (x, v) (Sum.inl 0) (Sum.inr 0) =
      let fp := f' (x + τ * v); let vz := Real.sqrt (1 - v ^ 2)
      let v₁ := v - 2 * (ε ^ 2 * fp ^ 2 * v - ε * fp * vz) / (1 + ε ^ 2 * fp ^ 2)
      let vz₁ := Real.sqrt (1 - v₁ ^ 2); let τv := (ε * τ * fp + τ * v / vz) / (vz - ε * v * fp)
      τ + (v + v₁ * vz / vz₁) * τv + τ * vz / (1 - v₁ ^ 2) ^ (3 / 2 : ℝ) *
        corrugated2DJacobian f' f'' ε τ (x, v) (Sum.inr 0) (Sum.inr 0) -
        τ * (v / vz) * (v₁ / vz₁) := by rfl

/-- Entrywise identification of `corrugated2DJacobian` with `prodMatrixCLM`. -/
theorem corrugated2DJacobian_eq_fderiv_matrix (f' f'' : ℝ → ℝ) (ε τ x v : ℝ) :
    let df := prodMatrixCLM (corrugated2DJacobian f' f'' ε τ (x, v))
    corrugated2DJacobian f' f'' ε τ (x, v) =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (df (1, 0)).1) (Matrix.of fun _ _ ↦ (df (0, 1)).1)
        (Matrix.of fun _ _ ↦ (df (1, 0)).2) (Matrix.of fun _ _ ↦ (df (0, 1)).2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma one_sub_sq_pos_of_abs {v : ℝ} (hv : |v| < 1) : 0 < 1 - v ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one v).mpr hv)

private lemma three_halves_rpow_eq_mul_sqrt {y : ℝ} (hy : 0 < y) :
    y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
  rw [show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hy, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma reflectedVel2D_one_eq (f' : ℝ → ℝ) (ε τ x v : ℝ) :
    reflectedVel2D f' ε τ x v 1 = -((1 - ε ^ 2 * f' (x + τ * v) ^ 2) * Real.sqrt (1 - v ^ 2) -
        2 * ε * v * f' (x + τ * v)) / (1 + ε ^ 2 * f' (x + τ * v) ^ 2) := by
  rw [reflectedVel2D_def, normalVec2D_def]; simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp : 0 < 1 + ε ^ 2 * f' (x + τ * v) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + ε ^ 2 * f' (x + τ * v) ^ 2) ^ 2 =
      1 + ε ^ 2 * f' (x + τ * v) ^ 2 := Real.sq_sqrt hp.le
  field_simp [hp.ne']; rw [mul_comm v τ, hsq]; ring

/-- Downward reflection (`reflectedVel2D ... 1 < 0`) with `|v| < 1` forces `|v₁| < 1` and
`√(1 - v²) - ε v f' > 0`. -/
theorem abs_corrugated2DMap_vel_lt_one_of_downward {f' : ℝ → ℝ} {ε τ x v : ℝ}
    (hv : |v| < 1) (hdown : reflectedVel2D f' ε τ x v 1 < 0) :
    |(corrugated2DMap f' ε τ (x, v)).2| < 1 ∧
      0 < Real.sqrt (1 - v ^ 2) - ε * v * f' (x + τ * v) := by
  have hsq := reflectedVel2D_sq_add_sq (f' := f') (ε := ε) (τ := τ) (x := x) hv.le
  have hv1sq : (corrugated2DMap f' ε τ (x, v)).2 ^ 2 < 1 := by
    have := sq_pos_of_neg hdown; linarith
  have hw_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs hv)
  have hnum_pos : 0 < (1 - ε ^ 2 * f' (x + τ * v) ^ 2) * Real.sqrt (1 - v ^ 2) -
      2 * ε * v * f' (x + τ * v) := by
    rw [reflectedVel2D_one_eq] at hdown; have hp : 0 < 1 + ε ^ 2 * f' (x + τ * v) ^ 2 := by
      positivity
    rcases div_neg_iff.mp hdown with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  have hle : (1 - ε ^ 2 * f' (x + τ * v) ^ 2) * Real.sqrt (1 - v ^ 2) ≤
      Real.sqrt (1 - v ^ 2) := by nlinarith [sq_nonneg (ε * f' (x + τ * v)), hw_pos]
  refine ⟨(sq_lt_one_iff_abs_lt_one _).mp hv1sq, ?_⟩
  by_cases hsign : ε * v * f' (x + τ * v) ≤ 0 <;> linarith

private lemma hasFDerivAt_fun_div {c d : ℝ × ℝ → ℝ} {c' d' : (ℝ × ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hc : HasFDerivAt c c' p) (hd : HasFDerivAt d d' p) (hd0 : d p ≠ 0) :
    HasFDerivAt (fun z ↦ c z / d z) ((d p)⁻¹ • c' - (c p / d p ^ 2) • d') p := by
  refine ((hc.fun_mul ((hasDerivAt_inv hd0).comp_hasFDerivAt p hd)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)).congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ ?_)
  simp [smul_eq_mul]; ring

private lemma eqA3_x1_fderiv_alg {v₀ vz₀ v₁₀ vz₁₀ τ₀ τx τv dv₁dx dv₁dv p1 p2 : ℝ}
    (hvz0 : vz₀ ≠ 0) (hvz1 : vz₁₀ ≠ 0) (hsq1 : vz₁₀ ^ 2 + v₁₀ ^ 2 = 1) :
    p1 + (τ₀ * (p2 + (v₁₀ * (vz₁₀⁻¹ * (-v₀ / vz₀ * p2) -
          vz₀ / vz₁₀ ^ 2 * (-v₁₀ / vz₁₀ * (dv₁dx * p1 + dv₁dv * p2))) +
        vz₀ / vz₁₀ * (dv₁dx * p1 + dv₁dv * p2))) +
      (v₀ + v₁₀ * (vz₀ / vz₁₀)) * (τx * p1 + τv * p2)) =
    (1 + (v₀ + v₁₀ * vz₀ / vz₁₀) * τx + τ₀ * vz₀ / vz₁₀ ^ 3 * dv₁dx) * p1 +
    (τ₀ + (v₀ + v₁₀ * vz₀ / vz₁₀) * τv + τ₀ * vz₀ / vz₁₀ ^ 3 * dv₁dv -
      τ₀ * (v₀ / vz₀) * (v₁₀ / vz₁₀)) * p2 := by
  field_simp [hvz0, hvz1]; linear_combination (τ₀ * vz₀ ^ 2 * (dv₁dx * p1 + dv₁dv * p2)) * hsq1

/-- Fréchet derivative of `z ↦ corrugated2DMap f' ε (τ z) z` equals
`prodMatrixCLM (corrugated2DJacobian ...)` (`eqA3`). -/
theorem hasFDerivAt_corrugated2DMap {f f' f'' : ℝ → ℝ} {ε x₀ v₀ : ℝ} {τ : ℝ × ℝ → ℝ}
    (hv₀ : |v₀| < 1) (hv₁ : |(corrugated2DMap f' ε (τ (x₀, v₀)) (x₀, v₀)).2| < 1)
    (hf : HasStrictDerivAt f (f' (x₀ + τ (x₀, v₀) * v₀)) (x₀ + τ (x₀, v₀) * v₀))
    (hf' : HasDerivAt f' (f'' (x₀ + τ (x₀, v₀) * v₀)) (x₀ + τ (x₀, v₀) * v₀))
    (hroot : ∀ᶠ z in 𝓝 (x₀, v₀), transitEq2D f ε z.1 z.2 (τ z) = 0)
    (hcont : ContinuousAt τ (x₀, v₀))
    (hnondeg : Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ (x₀, v₀) * v₀) ≠ 0) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ corrugated2DMap f' ε (τ z) z)
      (prodMatrixCLM (corrugated2DJacobian f' f'' ε (τ (x₀, v₀)) (x₀, v₀))) (x₀, v₀) := by
  set τ₀ := τ (x₀, v₀); set fp := f' (x₀ + τ₀ * v₀); set fpp := f'' (x₀ + τ₀ * v₀)
  set vz₀ := Real.sqrt (1 - v₀ ^ 2)
  set v₁₀ := v₀ - 2 * (ε ^ 2 * fp ^ 2 * v₀ - ε * fp * vz₀) / (1 + ε ^ 2 * fp ^ 2)
  set vz₁₀ := Real.sqrt (1 - v₁₀ ^ 2)
  have hw0_pos : 0 < 1 - v₀ ^ 2 := one_sub_sq_pos_of_abs hv₀
  have hvz0_pos : 0 < vz₀ := Real.sqrt_pos.mpr hw0_pos
  have hv₁' : |v₁₀| < 1 := by simpa [corrugated2DMap_apply, τ₀, fp, vz₀, v₁₀] using hv₁
  have hw1_pos : 0 < 1 - v₁₀ ^ 2 := one_sub_sq_pos_of_abs hv₁'
  have hvz1_pos : 0 < vz₁₀ := Real.sqrt_pos.mpr hw1_pos
  have hden_pos : 0 < 1 + ε ^ 2 * fp ^ 2 := by positivity
  have hnd : vz₀ - ε * v₀ * fp ≠ 0 := hnondeg
  set τx := (ε * fp) / (vz₀ - ε * v₀ * fp)
  set τv := (ε * τ₀ * fp + τ₀ * v₀ / vz₀) / (vz₀ - ε * v₀ * fp)
  have hτeval : τ (x₀, v₀) = τ₀ := rfl; have hvzeval : Real.sqrt (1 - v₀ ^ 2) = vz₀ := rfl
  have hvz1eval : Real.sqrt (1 - v₁₀ ^ 2) = vz₁₀ := rfl
  have hfpeval : f' (x₀ + τ₀ * v₀) = fp := rfl; have hfppeval : f'' (x₀ + τ₀ * v₀) = fpp := rfl
  let Lτ : (ℝ × ℝ) →L[ℝ] ℝ :=
    τx • ContinuousLinearMap.fst ℝ ℝ ℝ + τv • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hτ : HasFDerivAt τ Lτ (x₀, v₀) :=
    (hasStrictFDerivAt_transitTime2D hv₀ hf hroot hcont hnondeg).hasFDerivAt
  let Ls : (ℝ × ℝ) →L[ℝ] ℝ := (1 + v₀ * τx) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (τ₀ + v₀ * τv) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hs : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 + τ z * z.2) Ls (x₀, v₀) := by
    refine (hasFDerivAt_fst.fun_add (hτ.fun_mul hasFDerivAt_snd)).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_); simp [Ls, Lτ, τ₀]; ring
  have hp : HasFDerivAt (fun z : ℝ × ℝ ↦ f' (z.1 + τ z * z.2)) (fpp • Ls) (x₀, v₀) :=
    hf'.comp_hasFDerivAt (x₀, v₀) hs
  have hvz : HasFDerivAt (fun z : ℝ × ℝ ↦ Real.sqrt (1 - z.2 ^ 2))
      ((-v₀ / vz₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, v₀) := by
    refine ((((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x₀, v₀))).pow 2).const_sub
      1).sqrt hw0_pos.ne').congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    rw [hvzeval]; simp; ring
  let dv₁dx := corrugated2DJacobian f' f'' ε τ₀ (x₀, v₀) (Sum.inr 0) (Sum.inl 0)
  let dv₁dv := corrugated2DJacobian f' f'' ε τ₀ (x₀, v₀) (Sum.inr 0) (Sum.inr 0)
  let Lv₁ : (ℝ × ℝ) →L[ℝ] ℝ :=
    dv₁dx • ContinuousLinearMap.fst ℝ ℝ ℝ + dv₁dv • ContinuousLinearMap.snd ℝ ℝ ℝ
  let v₁fn : ℝ × ℝ → ℝ := fun z ↦
    let fpz := f' (z.1 + τ z * z.2); let vzz := Real.sqrt (1 - z.2 ^ 2)
    z.2 - 2 * (ε ^ 2 * fpz ^ 2 * z.2 - ε * fpz * vzz) / (1 + ε ^ 2 * fpz ^ 2)
  have hv₁_map : HasFDerivAt v₁fn Lv₁ (x₀, v₀) := by
    have hnum := ((((hp.pow 2).const_mul (ε ^ 2)).fun_mul hasFDerivAt_snd).fun_sub
      ((hp.const_mul ε).fun_mul hvz)).const_mul 2
    have hden := ((hp.pow 2).const_mul (ε ^ 2)).const_add 1
    refine (hasFDerivAt_snd.fun_sub (hasFDerivAt_fun_div hnum hden hden_pos.ne')).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    dsimp only; simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one,
      Nat.cast_ofNat, hτeval, hvzeval, hfpeval, hfppeval, Lv₁, Ls, dv₁dx, dv₁dv,
      corrugated2DJacobian_inr_inl, corrugated2DJacobian_inr_inr]
    dsimp only [τx, τv]; field_simp [hden_pos.ne', hvz0_pos.ne', hnd]; ring
  have hvz1 : HasFDerivAt (fun z : ℝ × ℝ ↦ Real.sqrt (1 - v₁fn z ^ 2))
      ((-v₁₀ / vz₁₀) • Lv₁) (x₀, v₀) := by
    refine (((hv₁_map.pow 2).const_sub 1).sqrt hw1_pos.ne').congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    have hv1eval : v₁fn (x₀, v₀) = v₁₀ := rfl
    rw [hv1eval, hvz1eval]; simp [smul_eq_mul, div_eq_mul_inv]; ring
  have hx₁_map : HasFDerivAt
      (fun z : ℝ × ℝ ↦
        z.1 + τ z * (z.2 + v₁fn z * (Real.sqrt (1 - z.2 ^ 2) / Real.sqrt (1 - v₁fn z ^ 2))))
      ((corrugated2DJacobian f' f'' ε τ₀ (x₀, v₀) (Sum.inl 0) (Sum.inl 0)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (corrugated2DJacobian f' f'' ε τ₀ (x₀, v₀) (Sum.inl 0) (Sum.inr 0)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, v₀) := by
    have hq := hv₁_map.fun_mul (hasFDerivAt_fun_div hvz hvz1 hvz1_pos.ne')
    refine (hasFDerivAt_fst.fun_add (hτ.fun_mul (hasFDerivAt_snd.fun_add hq))).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    have hvz1_sq : vz₁₀ ^ 2 + v₁₀ ^ 2 = 1 := by
      have := Real.sq_sqrt hw1_pos.le; rw [hvz1eval] at this; linarith
    have hrpow : (1 - v₁₀ ^ 2) ^ (3 / 2 : ℝ) = vz₁₀ ^ 3 := by
      rw [three_halves_rpow_eq_mul_sqrt hw1_pos, hvz1eval, ← Real.sq_sqrt hw1_pos.le, hvz1eval]
      ring
    have hv1eval : v₁fn (x₀, v₀) = v₁₀ := rfl
    dsimp only; simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, hv1eval, hτeval, hvz1eval, hvzeval,
      corrugated2DJacobian_inl_inl, corrugated2DJacobian_inl_inr, Lv₁, Lτ]
    change _ = (1 + (v₀ + v₁₀ * vz₀ / vz₁₀) * τx +
        τ₀ * vz₀ / (1 - v₁₀ ^ 2) ^ (3 / 2 : ℝ) * dv₁dx) * p.1 +
      (τ₀ + (v₀ + v₁₀ * vz₀ / vz₁₀) * τv + τ₀ * vz₀ / (1 - v₁₀ ^ 2) ^ (3 / 2 : ℝ) * dv₁dv -
        τ₀ * (v₀ / vz₀) * (v₁₀ / vz₁₀)) * p.2
    rw [hrpow]; exact eqA3_x1_fderiv_alg hvz0_pos.ne' hvz1_pos.ne' hvz1_sq
  have heq : (fun z : ℝ × ℝ ↦ corrugated2DMap f' ε (τ z) z) = fun z ↦
      (z.1 + τ z * (z.2 + v₁fn z * (Real.sqrt (1 - z.2 ^ 2) / Real.sqrt (1 - v₁fn z ^ 2))),
        v₁fn z) := by funext ⟨x, v⟩; simp only [corrugated2DMap_apply, v₁fn]
  rw [heq]; exact hx₁_map.prodMk hv₁_map

/-- `M ∈ Matrix.symplecticGroup (Fin 1) ℝ` if and only if `M.det = 1`. -/
theorem mem_symplecticGroup_fin_one_iff_det_eq_one
    {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} :
    M ∈ Matrix.symplecticGroup (Fin 1) ℝ ↔ M.det = 1 := by
  refine ⟨SymplecticGroup.det_eq_one, fun hdet ↦ ?_⟩
  rw [SymplecticGroup.mem_iff']
  have hdet' : M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0) -
      M (Sum.inl 0) (Sum.inr 0) * M (Sum.inr 0) (Sum.inl 0) = 1 :=
    (det_sum_fin_one M).symm.trans hdet
  ext a b; fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
    Matrix.one_apply_eq, Matrix.zero_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    mul_one, mul_neg_one, mul_zero, add_zero, zero_add]
  · ring
  · linear_combination -hdet'
  · linear_combination hdet'
  · ring

private lemma eqA3_det_algebra (ε τ v w fp v₁ w₁ κ q : ℝ)
    (hw : w ≠ 0) (hw1 : w₁ ≠ 0) (hp : 1 + ε ^ 2 * fp ^ 2 ≠ 0) (hnd : w - ε * v * fp ≠ 0)
    (hv1 : v₁ = ((1 - ε ^ 2 * fp ^ 2) * v + 2 * ε * fp * w) / (1 + ε ^ 2 * fp ^ 2))
    (hw1_eq : w₁ = ((1 - ε ^ 2 * fp ^ 2) * w - 2 * ε * v * fp) / (1 + ε ^ 2 * fp ^ 2)) :
    let τx := (ε * fp) / (w - ε * v * fp); let τv := (ε * τ * fp + τ * v / w) / (w - ε * v * fp)
    let dv₁dx := κ * (1 + v * τx)
    let dv₁dv := 1 - (2 * ε * fp / (1 + ε ^ 2 * fp ^ 2)) * (ε * fp + v / w) + κ * (τ + v * τv)
    let dx₁dx := 1 + (v + v₁ * w / w₁) * τx + q * dv₁dx
    let dx₁dv := τ + (v + v₁ * w / w₁) * τv + q * dv₁dv - τ * (v / w) * (v₁ / w₁)
    dx₁dx * dv₁dv - dx₁dv * dv₁dx = 1 := by
  intro τx τv dv₁dx dv₁dv dx₁dx dx₁dv; set d := w - ε * v * fp
  have hB : 1 - (2 * ε * fp / (1 + ε ^ 2 * fp ^ 2)) * (ε * fp + v / w) = w₁ / w := by
    rw [hw1_eq]; field_simp [hp, hw]; ring
  have hcancel : (1 + (v + v₁ * w / w₁) * τx) * (τ + v * τv) -
      (τ + (v + v₁ * w / w₁) * τv - τ * (v / w) * (v₁ / w₁)) * (1 + v * τx) = 0 := by
    change (1 + (v + v₁ * w / w₁) * ((ε * fp) / d)) * (τ + v * ((ε * τ * fp + τ * v / w) / d)) -
      (τ + (v + v₁ * w / w₁) * ((ε * τ * fp + τ * v / w) / d) -
        τ * (v / w) * (v₁ / w₁)) * (1 + v * ((ε * fp) / d)) = 0
    have hd : d ≠ 0 := hnd; field_simp [hw, hw1, hd]; dsimp only [d]; ring
  have hmain : (1 + (v + v₁ * w / w₁) * τx) * (w₁ / w) = 1 := by
    change (1 + (v + v₁ * w / w₁) * ((ε * fp) / d)) * (w₁ / w) = 1
    have hd : d ≠ 0 := hnd; field_simp [hw, hw1, hd]
    dsimp only [d]; rw [hv1, hw1_eq]; field_simp [hp]; ring
  calc dx₁dx * dv₁dv - dx₁dv * dv₁dx
      = (1 + (v + v₁ * w / w₁) * τx) * dv₁dv -
          (τ + (v + v₁ * w / w₁) * τv - τ * (v / w) * (v₁ / w₁)) * dv₁dx := by
        dsimp only [dx₁dx, dx₁dv]; ring
    _ = (1 + (v + v₁ * w / w₁) * τx) * (w₁ / w) +
          κ * ((1 + (v + v₁ * w / w₁) * τx) * (τ + v * τv) -
            (τ + (v + v₁ * w / w₁) * τv - τ * (v / w) * (v₁ / w₁)) * (1 + v * τx)) := by
        dsimp only [dv₁dx, dv₁dv]; rw [hB]; ring
    _ = 1 := by rw [hmain, hcancel]; ring

/-- Exact unit determinant `det (corrugated2DJacobian ...) = 1` for downward-reflecting rays
(`eqA3`). -/
theorem corrugated2DJacobian_det_eq_one (f' f'' : ℝ → ℝ) (ε τ x v : ℝ)
    (hv : |v| < 1) (hdown : reflectedVel2D f' ε τ x v 1 < 0) :
    (corrugated2DJacobian f' f'' ε τ (x, v)).det = 1 := by
  obtain ⟨hv₁, hnondeg_pos⟩ := abs_corrugated2DMap_vel_lt_one_of_downward hv hdown
  set fp := f' (x + τ * v); set fpp := f'' (x + τ * v); set w := Real.sqrt (1 - v ^ 2)
  set v₁ := v - 2 * (ε ^ 2 * fp ^ 2 * v - ε * fp * w) / (1 + ε ^ 2 * fp ^ 2)
  set w₁ := Real.sqrt (1 - v₁ ^ 2)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs hv)
  have hv₁' : |v₁| < 1 := by simpa [corrugated2DMap_apply, fp, w, v₁] using hv₁
  have hw1_pos : 0 < w₁ := Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs hv₁')
  have hp_pos : 0 < 1 + ε ^ 2 * fp ^ 2 := by positivity
  have hw_sq : w ^ 2 + v ^ 2 = 1 := by
    have := Real.sq_sqrt (one_sub_sq_pos_of_abs hv).le
    rw [show Real.sqrt (1 - v ^ 2) = w from rfl] at this; linarith
  have hv₁_def : v₁ = ((1 - ε ^ 2 * fp ^ 2) * v + 2 * ε * fp * w) / (1 + ε ^ 2 * fp ^ 2) := by
    dsimp only [v₁]; field_simp [hp_pos.ne']; ring
  have hw1_eq : w₁ = ((1 - ε ^ 2 * fp ^ 2) * w - 2 * ε * v * fp) / (1 + ε ^ 2 * fp ^ 2) := by
    have hnum_pos : 0 < (1 - ε ^ 2 * fp ^ 2) * w - 2 * ε * v * fp := by
      rw [reflectedVel2D_one_eq] at hdown
      rcases div_neg_iff.mp hdown with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
    have hsum : v₁ ^ 2 + (((1 - ε ^ 2 * fp ^ 2) * w - 2 * ε * v * fp) /
        (1 + ε ^ 2 * fp ^ 2)) ^ 2 = 1 := by
      rw [hv₁_def]; field_simp [hp_pos.ne']; linear_combination (1 + ε ^ 2 * fp ^ 2) ^ 2 * hw_sq
    have hsq1 : w₁ ^ 2 =
        (((1 - ε ^ 2 * fp ^ 2) * w - 2 * ε * v * fp) / (1 + ε ^ 2 * fp ^ 2)) ^ 2 := by
      linarith [Real.sq_sqrt (one_sub_sq_pos_of_abs hv₁').le, hsum]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq1).resolve_right
      (by linarith [div_pos hnum_pos hp_pos])
  rw [det_sum_fin_one]; simp only [corrugated2DJacobian_inl_inl, corrugated2DJacobian_inl_inr,
    corrugated2DJacobian_inr_inl, corrugated2DJacobian_inr_inr]
  exact eqA3_det_algebra ε τ v w fp v₁ w₁
    ((2 * ε * fpp / (1 + ε ^ 2 * fp ^ 2) ^ 2) * (-2 * ε * v * fp + w * (1 - ε ^ 2 * fp ^ 2)))
    (τ * w / (1 - v₁ ^ 2) ^ (3 / 2 : ℝ))
    hw_pos.ne' hw1_pos.ne' hp_pos.ne' hnondeg_pos.ne' hv₁_def hw1_eq

/-- The tangent map Jacobian `corrugated2DJacobian` belongs to `Matrix.symplecticGroup (Fin 1) ℝ`
for every downward-reflecting ray with `|v| < 1`. -/
theorem corrugated2DJacobian_mem_symplecticGroup (f' f'' : ℝ → ℝ) (ε τ x v : ℝ)
    (hv : |v| < 1) (hdown : reflectedVel2D f' ε τ x v 1 < 0) :
    corrugated2DJacobian f' f'' ε τ (x, v) ∈ Matrix.symplecticGroup (Fin 1) ℝ :=
  mem_symplecticGroup_fin_one_iff_det_eq_one.mpr
    (corrugated2DJacobian_det_eq_one f' f'' ε τ x v hv hdown)

end CorrugatedJacobian2D

section UnperturbedLimitAndRescaling

/-- At `ε = 0` with `τ = (√(1 - v²))⁻¹`, `corrugated2DMap` reduces to `unperturbed2DMap`. -/
theorem corrugated2DMap_zero (f' : ℝ → ℝ) {x v : ℝ} (hv : |v| < 1) :
    corrugated2DMap f' 0 (Real.sqrt (1 - v ^ 2))⁻¹ (x, v) = unperturbed2DMap (x, v) := by
  have hw_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs hv)
  simp only [corrugated2DMap_apply, unperturbed2DMap_apply, unperturbed2DFreq_def]
  ext <;> [ (simp [hw_pos.ne']; field_simp [hw_pos.ne']; ring) ; simp ]

/-- At `ε = 0` with `τ = (√(1 - v²))⁻¹`, `corrugated2DJacobian` reduces to
`unperturbed2DJacobian v` (`eqA4`). -/
theorem corrugated2DJacobian_zero (f' f'' : ℝ → ℝ) {x v : ℝ} (hv : |v| < 1) :
    corrugated2DJacobian f' f'' 0 (Real.sqrt (1 - v ^ 2))⁻¹ (x, v) = unperturbed2DJacobian v := by
  have h1_pos : 0 < 1 - v ^ 2 := one_sub_sq_pos_of_abs hv
  have hw_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr h1_pos
  rw [unperturbed2DJacobian_eq_fderiv_matrix v]; ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.of_apply, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add]
  · simp [hw_pos.ne']
  · simp only [corrugated2DJacobian_inl_inr, corrugated2DJacobian_inr_inr, zero_pow two_ne_zero,
      zero_mul, mul_zero, sub_zero, add_zero, zero_div, mul_one]
    rw [Real.rpow_neg h1_pos.le (3 / 2 : ℝ), three_halves_rpow_eq_mul_sqrt h1_pos]
    field_simp [hw_pos.ne', h1_pos.ne']; rw [Real.sq_sqrt h1_pos.le]; ring
  · simp
  · simp

/-- Continuity of `(ε, τ) ↦ corrugated2DMap f' ε τ (x, v)` at `(0, (√(1 - v²))⁻¹)` (`eqA4`). -/
theorem continuousAt_corrugated2DMap_zero {f' : ℝ → ℝ} {x v : ℝ} (hv : |v| < 1)
    (hf' : ContinuousAt f' (x + (Real.sqrt (1 - v ^ 2))⁻¹ * v)) :
    ContinuousAt (fun p : ℝ × ℝ ↦ corrugated2DMap f' p.1 p.2 (x, v))
      (0, (Real.sqrt (1 - v ^ 2))⁻¹) := by
  have hw_ne : Real.sqrt (1 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs hv)).ne'
  have hfp : ContinuousAt (fun p : ℝ × ℝ ↦ f' (x + p.2 * v)) (0, (Real.sqrt (1 - v ^ 2))⁻¹) :=
    ContinuousAt.comp (g := f') (f := fun p : ℝ × ℝ ↦ x + p.2 * v) hf' (by fun_prop)
  have hv₁ : ContinuousAt (fun p : ℝ × ℝ ↦ (corrugated2DMap f' p.1 p.2 (x, v)).2)
      (0, (Real.sqrt (1 - v ^ 2))⁻¹) := by
    simp only [corrugated2DMap_apply]; fun_prop (disch := norm_num)
  have hx₁ : ContinuousAt (fun p : ℝ × ℝ ↦ (corrugated2DMap f' p.1 p.2 (x, v)).1)
      (0, (Real.sqrt (1 - v ^ 2))⁻¹) := by
    simp only [corrugated2DMap_apply]; fun_prop (disch := simp [hw_ne])
  exact hx₁.prodMk hv₁

/-- `ε → 0` limit of `corrugated2DMap` along any `τ ε → (√(1 - v²))⁻¹` (`eqA4`). -/
theorem tendsto_corrugated2DMap_zero {f' : ℝ → ℝ} {τ : ℝ → ℝ} {x v : ℝ} (hv : |v| < 1)
    (hf' : ContinuousAt f' (x + (Real.sqrt (1 - v ^ 2))⁻¹ * v))
    (hτ : Tendsto τ (𝓝 0) (𝓝 (Real.sqrt (1 - v ^ 2))⁻¹)) :
    Tendsto (fun ε ↦ corrugated2DMap f' ε (τ ε) (x, v)) (𝓝 0) (𝓝 (unperturbed2DMap (x, v))) := by
  have hc := (continuousAt_corrugated2DMap_zero (x := x) hv hf').tendsto
  rw [corrugated2DMap_zero f' hv] at hc; exact hc.comp (tendsto_id.prodMk_nhds hτ)

/-- Continuity of `(ε, τ) ↦ corrugated2DJacobian f' f'' ε τ (x, v)` at `(0, (√(1 - v²))⁻¹)`
(`eqA4`). -/
theorem continuousAt_corrugated2DJacobian_zero {f' f'' : ℝ → ℝ} {x v : ℝ} (hv : |v| < 1)
    (hf' : ContinuousAt f' (x + (Real.sqrt (1 - v ^ 2))⁻¹ * v))
    (hf'' : ContinuousAt f'' (x + (Real.sqrt (1 - v ^ 2))⁻¹ * v)) :
    ContinuousAt (fun p : ℝ × ℝ ↦ corrugated2DJacobian f' f'' p.1 p.2 (x, v))
      (0, (Real.sqrt (1 - v ^ 2))⁻¹) := by
  have h1_pos : 0 < 1 - v ^ 2 := one_sub_sq_pos_of_abs hv
  have hw_ne : Real.sqrt (1 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1_pos).ne'
  have hrpow_ne : (1 - v ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1_pos _).ne'
  have hs : ContinuousAt (fun p : ℝ × ℝ ↦ x + p.2 * v) (0, (Real.sqrt (1 - v ^ 2))⁻¹) := by
    fun_prop
  have hfp : ContinuousAt (fun p : ℝ × ℝ ↦ f' (x + p.2 * v)) (0, (Real.sqrt (1 - v ^ 2))⁻¹) :=
    ContinuousAt.comp (g := f') (f := fun p : ℝ × ℝ ↦ x + p.2 * v) hf' hs
  have hfpp : ContinuousAt (fun p : ℝ × ℝ ↦ f'' (x + p.2 * v))
      (0, (Real.sqrt (1 - v ^ 2))⁻¹) :=
    ContinuousAt.comp (g := f'') (f := fun p : ℝ × ℝ ↦ x + p.2 * v) hf'' hs
  refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta]
  · simp only [corrugated2DJacobian_inl_inl, corrugated2DJacobian_inr_inl]
    fun_prop (disch := simp [hw_ne, hrpow_ne])
  · simp only [corrugated2DJacobian_inl_inr, corrugated2DJacobian_inr_inr]
    fun_prop (disch := simp [hw_ne, hrpow_ne])
  · simp only [corrugated2DJacobian_inr_inl]; fun_prop (disch := simp [hw_ne])
  · simp only [corrugated2DJacobian_inr_inr]; fun_prop (disch := simp [hw_ne])

/-- `ε → 0` limit of `corrugated2DJacobian` along any `τ ε → (√(1 - v²))⁻¹` (`eqA4`). -/
theorem tendsto_corrugated2DJacobian_zero {f' f'' : ℝ → ℝ} {τ : ℝ → ℝ} {x v : ℝ} (hv : |v| < 1)
    (hf' : ContinuousAt f' (x + (Real.sqrt (1 - v ^ 2))⁻¹ * v))
    (hf'' : ContinuousAt f'' (x + (Real.sqrt (1 - v ^ 2))⁻¹ * v))
    (hτ : Tendsto τ (𝓝 0) (𝓝 (Real.sqrt (1 - v ^ 2))⁻¹)) :
    Tendsto (fun ε ↦ corrugated2DJacobian f' f'' ε (τ ε) (x, v)) (𝓝 0)
      (𝓝 (unperturbed2DJacobian v)) := by
  have hc := (continuousAt_corrugated2DJacobian_zero (x := x) hv hf' hf'').tendsto.comp
    (tendsto_id.prodMk_nhds hτ)
  rwa [corrugated2DJacobian_zero f' f'' hv] at hc

/-- Diagonal rescaling matrix `diag(2π, 1)` for `x = 2π x'`. -/
noncomputable def rescaled2DScale : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  matTwoSum (2 * Real.pi) 0 0 1

theorem rescaled2DScale_def : rescaled2DScale = Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ 2 * Real.pi) (Matrix.of fun _ _ ↦ 0)
    (Matrix.of fun _ _ ↦ 0) (Matrix.of fun _ _ ↦ 1) := by rfl

/-- Tangent map Jacobian in rescaled cylinder coordinates `x = 2π x'` (`eqA5`), given by
diagonal conjugation `diag(2π, 1)⁻¹ * J * diag(2π, 1)`. -/
noncomputable def rescaled2DJacobian (J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  rescaled2DScale⁻¹ * J * rescaled2DScale

theorem rescaled2DJacobian_def (J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    rescaled2DJacobian J = rescaled2DScale⁻¹ * J * rescaled2DScale := by rfl

private lemma rescaled2DScale_inv : rescaled2DScale⁻¹ = matTwoSum (2 * Real.pi)⁻¹ 0 0 1 := by
  refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [rescaled2DScale_def, Matrix.mul_apply, Fintype.sum_sum_type]
  field_simp [Real.pi_ne_zero]

private lemma rescaled2DJacobian_eq (J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    rescaled2DJacobian J = matTwoSum (J (Sum.inl 0) (Sum.inl 0))
      (J (Sum.inl 0) (Sum.inr 0) / (2 * Real.pi)) (2 * Real.pi * J (Sum.inr 0) (Sum.inl 0))
      (J (Sum.inr 0) (Sum.inr 0)) := by
  rw [rescaled2DJacobian_def, rescaled2DScale_inv]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [rescaled2DScale_def, Matrix.mul_apply, Fintype.sum_sum_type, div_eq_mul_inv, mul_comm]
  field_simp [Real.pi_ne_zero]

@[simp] theorem rescaled2DJacobian_inl_inl (J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    rescaled2DJacobian J (Sum.inl 0) (Sum.inl 0) = J (Sum.inl 0) (Sum.inl 0) := by
  rw [rescaled2DJacobian_eq]; rfl

@[simp] theorem rescaled2DJacobian_inl_inr (J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    rescaled2DJacobian J (Sum.inl 0) (Sum.inr 0) = J (Sum.inl 0) (Sum.inr 0) / (2 * Real.pi) := by
  rw [rescaled2DJacobian_eq]; rfl

@[simp] theorem rescaled2DJacobian_inr_inl (J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    rescaled2DJacobian J (Sum.inr 0) (Sum.inl 0) = 2 * Real.pi * J (Sum.inr 0) (Sum.inl 0) := by
  rw [rescaled2DJacobian_eq]; rfl

@[simp] theorem rescaled2DJacobian_inr_inr (J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    rescaled2DJacobian J (Sum.inr 0) (Sum.inr 0) = J (Sum.inr 0) (Sum.inr 0) := by
  rw [rescaled2DJacobian_eq]; rfl

/-- The rescaled Jacobian preserves the determinant. -/
theorem rescaled2DJacobian_det (J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    (rescaled2DJacobian J).det = J.det := by
  rw [det_sum_fin_one, det_sum_fin_one]; simp; field_simp [Real.pi_ne_zero]

/-- Symplecticity is preserved under the `x = 2π x'` coordinate rescaling (`eqA5`). -/
theorem rescaled2DJacobian_mem_symplecticGroup {J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    (hJ : J ∈ Matrix.symplecticGroup (Fin 1) ℝ) :
    rescaled2DJacobian J ∈ Matrix.symplecticGroup (Fin 1) ℝ :=
  mem_symplecticGroup_fin_one_iff_det_eq_one.mpr
    ((rescaled2DJacobian_det J).trans (SymplecticGroup.det_eq_one hJ))

/-- Chain-rule correspondence for `eqA5`: conjugating `DM` by `diag(2π, 1)` gives the
differential of `(x', v) ↦ ((M (2π x', v)).1 / (2π), (M (2π x', v)).2)`. -/
theorem hasFDerivAt_rescaled2DMap {M : ℝ × ℝ → ℝ × ℝ}
    {J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} {x' v : ℝ}
    (hM : HasFDerivAt M (prodMatrixCLM J) (2 * Real.pi * x', v)) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ ((M (2 * Real.pi * z.1, z.2)).1 / (2 * Real.pi),
        (M (2 * Real.pi * z.1, z.2)).2))
      (prodMatrixCLM (rescaled2DJacobian J)) (x', v) := by
  let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hS : HasFDerivAt (fun z : ℝ × ℝ ↦ (2 * Real.pi * z.1, z.2)) S (x', v) :=
    (hasFDerivAt_fst.const_mul (2 * Real.pi)).prodMk hasFDerivAt_snd
  let Sinv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hSinv := Sinv.hasFDerivAt.comp (x', v) (hM.comp (x', v) hS)
  have hfun : (fun z : ℝ × ℝ ↦ ((M (2 * Real.pi * z.1, z.2)).1 / (2 * Real.pi),
      (M (2 * Real.pi * z.1, z.2)).2)) = fun z ↦ Sinv (M (2 * Real.pi * z.1, z.2)) := by
    funext z; ext <;> simp [Sinv, div_eq_mul_inv, mul_comm]
  rw [hfun]; refine hSinv.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  simp [S, Sinv, div_eq_mul_inv]; constructor <;> field_simp [Real.pi_ne_zero]

end UnperturbedLimitAndRescaling

section CosineWaveguideModel

/-- 2D corrugated waveguide map for `f(x) = cos x` (`eq28`). -/
noncomputable def cosWaveguide2D (ε τ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  corrugated2DMap (fun y ↦ -Real.sin y) ε τ z

theorem cosWaveguide2D_def (ε τ : ℝ) (z : ℝ × ℝ) :
    cosWaveguide2D ε τ z = corrugated2DMap (fun y ↦ -Real.sin y) ε τ z := by rfl

@[simp] theorem cosWaveguide2D_apply (ε τ x v : ℝ) :
    cosWaveguide2D ε τ (x, v) = corrugated2DMap (fun y ↦ -Real.sin y) ε τ (x, v) := by rfl

/-- At `(0, 0)`, `transitEq2D Real.cos ε 0 0 τ = 0` holds iff `τ = 1 + ε`. -/
theorem transitEq2D_cos_at_zero (ε τ : ℝ) : transitEq2D Real.cos ε 0 0 τ = 0 ↔ τ = 1 + ε := by
  rw [transitEq2D_def]; simp only [mul_zero, add_zero, Real.cos_zero, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one]
  constructor <;> intro h <;> linarith

/-- `(0, 0)` is a fixed point of `cosWaveguide2D ε (1 + ε)` (`eq28`–`eq30`). -/
theorem cosWaveguide2D_fixed_zero (ε : ℝ) : cosWaveguide2D ε (1 + ε) (0, 0) = (0, 0) := by
  simp [cosWaveguide2D_apply, corrugated2DMap_apply]

/-- Downward reflection holds at `(0, 0)` for `cosWaveguide2D`. -/
theorem reflectedVel2D_cos_at_zero (ε : ℝ) :
    reflectedVel2D (fun y ↦ -Real.sin y) ε (1 + ε) 0 0 1 = -1 := by
  rw [reflectedVel2D_one_eq]; simp

/-- At `(π, 0)`, `transitEq2D Real.cos ε π 0 τ = 0` holds iff `τ = 1 - ε`. -/
theorem transitEq2D_cos_at_pi (ε τ : ℝ) : transitEq2D Real.cos ε Real.pi 0 τ = 0 ↔ τ = 1 - ε := by
  rw [transitEq2D_def]; simp only [mul_zero, add_zero, Real.cos_pi, mul_neg, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one]
  constructor <;> intro h <;> linarith

/-- `(π, 0)` is a fixed point of `cosWaveguide2D ε (1 - ε)` (physical for `ε < 1`). -/
theorem cosWaveguide2D_fixed_pi (ε : ℝ) :
    cosWaveguide2D ε (1 - ε) (Real.pi, 0) = (Real.pi, 0) := by
  simp [cosWaveguide2D_apply, corrugated2DMap_apply]

/-- Downward reflection holds at `(π, 0)` for `cosWaveguide2D`. -/
theorem reflectedVel2D_cos_at_pi (ε : ℝ) :
    reflectedVel2D (fun y ↦ -Real.sin y) ε (1 - ε) Real.pi 0 1 = -1 := by
  rw [reflectedVel2D_one_eq]; simp

/-- Linearized tangent matrix at the elliptic fixed point `(0, 0)` of `f(x) = cos x` (`eq30`),
with `τ = 1 + ε`. -/
def cosEllipticMatrix (ε : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  let τ := 1 + ε; matTwoSum (1 - 2 * ε * τ) (2 * τ - 2 * ε * τ ^ 2) (-2 * ε) (1 - 2 * ε * τ)

theorem cosEllipticMatrix_def (ε : ℝ) : cosEllipticMatrix ε = let τ := 1 + ε
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1 - 2 * ε * τ)
      (Matrix.of fun _ _ ↦ 2 * τ - 2 * ε * τ ^ 2) (Matrix.of fun _ _ ↦ -2 * ε)
      (Matrix.of fun _ _ ↦ 1 - 2 * ε * τ) := by rfl

@[simp] theorem cosEllipticMatrix_inl_inl (ε : ℝ) :
    cosEllipticMatrix ε (Sum.inl 0) (Sum.inl 0) = 1 - 2 * ε * (1 + ε) := by rfl
@[simp] theorem cosEllipticMatrix_inl_inr (ε : ℝ) :
    cosEllipticMatrix ε (Sum.inl 0) (Sum.inr 0) = 2 * (1 + ε) - 2 * ε * (1 + ε) ^ 2 := by rfl
@[simp] theorem cosEllipticMatrix_inr_inl (ε : ℝ) :
    cosEllipticMatrix ε (Sum.inr 0) (Sum.inl 0) = -2 * ε := by rfl
@[simp] theorem cosEllipticMatrix_inr_inr (ε : ℝ) :
    cosEllipticMatrix ε (Sum.inr 0) (Sum.inr 0) = 1 - 2 * ε * (1 + ε) := by rfl

/-- Explicit `eq29` linearized map formula `L (x, v)` for `cosEllipticMatrix ε`. -/
theorem prodMatrixCLM_cosEllipticMatrix (ε x v : ℝ) :
    let τ := 1 + ε; let v₁ := v - 2 * ε * (x + τ * v)
    prodMatrixCLM (cosEllipticMatrix ε) (x, v) = (x + τ * (v + v₁), v₁) := by
  ext <;> simp <;> ring

/-- Reindexing `cosEllipticMatrix ε` to `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem reindex_cosEllipticMatrix (ε : ℝ) :
    Matrix.reindexRingEquiv ℝ (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) (cosEllipticMatrix ε) =
      !![1 - 2 * ε * (1 + ε), 2 * (1 + ε) - 2 * ε * (1 + ε) ^ 2;
        -2 * ε, 1 - 2 * ε * (1 + ε)] := reindex_matTwoSum _ _ _ _

/-- Linearized tangent matrix at the hyperbolic fixed point `(π, 0)` of `f(x) = cos x`
(`ε ↦ -ε`, `τ = 1 - ε`). -/
def cosHyperbolicMatrix (ε : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  let τ := 1 - ε; matTwoSum (1 + 2 * ε * τ) (2 * τ + 2 * ε * τ ^ 2) (2 * ε) (1 + 2 * ε * τ)

theorem cosHyperbolicMatrix_def (ε : ℝ) : cosHyperbolicMatrix ε = let τ := 1 - ε
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1 + 2 * ε * τ)
      (Matrix.of fun _ _ ↦ 2 * τ + 2 * ε * τ ^ 2) (Matrix.of fun _ _ ↦ 2 * ε)
      (Matrix.of fun _ _ ↦ 1 + 2 * ε * τ) := by rfl

@[simp] theorem cosHyperbolicMatrix_inl_inl (ε : ℝ) :
    cosHyperbolicMatrix ε (Sum.inl 0) (Sum.inl 0) = 1 + 2 * ε * (1 - ε) := by rfl
@[simp] theorem cosHyperbolicMatrix_inl_inr (ε : ℝ) :
    cosHyperbolicMatrix ε (Sum.inl 0) (Sum.inr 0) = 2 * (1 - ε) + 2 * ε * (1 - ε) ^ 2 := by rfl
@[simp] theorem cosHyperbolicMatrix_inr_inl (ε : ℝ) :
    cosHyperbolicMatrix ε (Sum.inr 0) (Sum.inl 0) = 2 * ε := by rfl
@[simp] theorem cosHyperbolicMatrix_inr_inr (ε : ℝ) :
    cosHyperbolicMatrix ε (Sum.inr 0) (Sum.inr 0) = 1 + 2 * ε * (1 - ε) := by rfl

/-- Reindexing `cosHyperbolicMatrix ε` to `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem reindex_cosHyperbolicMatrix (ε : ℝ) :
    Matrix.reindexRingEquiv ℝ (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
        (cosHyperbolicMatrix ε) =
      !![1 + 2 * ε * (1 - ε), 2 * (1 - ε) + 2 * ε * (1 - ε) ^ 2;
        2 * ε, 1 + 2 * ε * (1 - ε)] := reindex_matTwoSum _ _ _ _

/-- Hyperbolic rotation matrix `R_H(α) = !![cosh α, sinh α; sinh α, cosh α]`. -/
noncomputable def hypRot (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh α, Real.sinh α; Real.sinh α, Real.cosh α]

theorem hypRot_def (α : ℝ) :
    hypRot α = !![Real.cosh α, Real.sinh α; Real.sinh α, Real.cosh α] := by rfl

@[simp] theorem hypRot_zero_zero (α : ℝ) : hypRot α 0 0 = Real.cosh α := by rfl
@[simp] theorem hypRot_zero_one (α : ℝ) : hypRot α 0 1 = Real.sinh α := by rfl
@[simp] theorem hypRot_one_zero (α : ℝ) : hypRot α 1 0 = Real.sinh α := by rfl
@[simp] theorem hypRot_one_one (α : ℝ) : hypRot α 1 1 = Real.cosh α := by rfl

/-- `corrugated2DJacobian` for `f(x) = cos x` at `(0, 0)` equals
`cosEllipticMatrix ε` (`eq30`). -/
theorem corrugated2DJacobian_cos_at_zero (ε : ℝ) :
    corrugated2DJacobian (fun y ↦ -Real.sin y) (fun y ↦ -Real.cos y) ε (1 + ε) (0, 0) =
      cosEllipticMatrix ε := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `corrugated2DJacobian` for `f(x) = cos x` at `(π, 0)` equals `cosHyperbolicMatrix ε`. -/
theorem corrugated2DJacobian_cos_at_pi (ε : ℝ) :
    corrugated2DJacobian (fun y ↦ -Real.sin y) (fun y ↦ -Real.cos y) ε (1 - ε) (Real.pi, 0) =
      cosHyperbolicMatrix ε := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Fréchet derivative of the cosine waveguide map at the elliptic fixed point `(0, 0)`. -/
theorem hasFDerivAt_cosWaveguide2D_zero {ε : ℝ} {τ : ℝ × ℝ → ℝ}
    (hroot : ∀ᶠ z in 𝓝 (0, 0), transitEq2D Real.cos ε z.1 z.2 (τ z) = 0)
    (hcont : ContinuousAt τ (0, 0)) :
    HasFDerivAt (fun z ↦ cosWaveguide2D ε (τ z) z)
      (prodMatrixCLM (cosEllipticMatrix ε)) (0, 0) := by
  have hτ0 : τ (0, 0) = 1 + ε := (transitEq2D_cos_at_zero ε (τ (0, 0))).mp hroot.self_of_nhds
  have hf : HasStrictDerivAt Real.cos (-Real.sin (0 + τ (0, 0) * 0)) (0 + τ (0, 0) * 0) := by
    simpa using Real.hasStrictDerivAt_cos (0 : ℝ)
  have hf' : HasDerivAt (fun y ↦ -Real.sin y)
      (-Real.cos (0 + τ (0, 0) * 0)) (0 + τ (0, 0) * 0) := by
    simpa using (Real.hasDerivAt_sin (0 : ℝ)).fun_neg
  have hder := hasFDerivAt_corrugated2DMap (f := Real.cos) (f' := fun y ↦ -Real.sin y)
    (f'' := fun y ↦ -Real.cos y) (ε := ε) (x₀ := 0) (v₀ := 0) (τ := τ)
    (by norm_num) (by simp [corrugated2DMap_apply]) hf hf' hroot hcont (by norm_num)
  rwa [hτ0, corrugated2DJacobian_cos_at_zero] at hder

/-- Fréchet derivative of the cosine waveguide map at the hyperbolic fixed point `(π, 0)`. -/
theorem hasFDerivAt_cosWaveguide2D_pi {ε : ℝ} {τ : ℝ × ℝ → ℝ}
    (hroot : ∀ᶠ z in 𝓝 (Real.pi, 0), transitEq2D Real.cos ε z.1 z.2 (τ z) = 0)
    (hcont : ContinuousAt τ (Real.pi, 0)) : HasFDerivAt (fun z ↦ cosWaveguide2D ε (τ z) z)
      (prodMatrixCLM (cosHyperbolicMatrix ε)) (Real.pi, 0) := by
  have hτ0 : τ (Real.pi, 0) = 1 - ε :=
    (transitEq2D_cos_at_pi ε (τ (Real.pi, 0))).mp hroot.self_of_nhds
  have hf : HasStrictDerivAt Real.cos (-Real.sin (Real.pi + τ (Real.pi, 0) * 0))
      (Real.pi + τ (Real.pi, 0) * 0) := by simpa using Real.hasStrictDerivAt_cos Real.pi
  have hf' : HasDerivAt (fun y ↦ -Real.sin y)
      (-Real.cos (Real.pi + τ (Real.pi, 0) * 0)) (Real.pi + τ (Real.pi, 0) * 0) := by
    simpa using (Real.hasDerivAt_sin Real.pi).fun_neg
  have hder := hasFDerivAt_corrugated2DMap (f := Real.cos) (f' := fun y ↦ -Real.sin y)
    (f'' := fun y ↦ -Real.cos y) (ε := ε) (x₀ := Real.pi) (v₀ := 0) (τ := τ)
    (by norm_num) (by simp [corrugated2DMap_apply, hτ0]) hf hf' hroot hcont (by simp)
  rwa [hτ0, corrugated2DJacobian_cos_at_pi] at hder

/-- `det (cosEllipticMatrix ε) = 1` (`eq30`). -/
theorem cosEllipticMatrix_det (ε : ℝ) : (cosEllipticMatrix ε).det = 1 := by
  rw [det_sum_fin_one]; simp; ring

/-- `cosEllipticMatrix ε ∈ Matrix.symplecticGroup (Fin 1) ℝ`. -/
theorem cosEllipticMatrix_mem_symplecticGroup (ε : ℝ) :
    cosEllipticMatrix ε ∈ Matrix.symplecticGroup (Fin 1) ℝ :=
  mem_symplecticGroup_fin_one_iff_det_eq_one.mpr (cosEllipticMatrix_det ε)

/-- `(1/2) * trace (cosEllipticMatrix ε) = 1 - 2 ε (1 + ε)` (`eq30`). -/
theorem cosEllipticMatrix_half_trace (ε : ℝ) :
    (1 / 2 : ℝ) * (cosEllipticMatrix ε).trace = 1 - 2 * ε * (1 + ε) := by
  rw [← trace_reindex_sum_fin_one, reindex_cosEllipticMatrix, Matrix.trace_fin_two_of]; ring

/-- `det (cosHyperbolicMatrix ε) = 1`. -/
theorem cosHyperbolicMatrix_det (ε : ℝ) : (cosHyperbolicMatrix ε).det = 1 := by
  rw [det_sum_fin_one]; simp; ring

/-- `cosHyperbolicMatrix ε ∈ Matrix.symplecticGroup (Fin 1) ℝ`. -/
theorem cosHyperbolicMatrix_mem_symplecticGroup (ε : ℝ) :
    cosHyperbolicMatrix ε ∈ Matrix.symplecticGroup (Fin 1) ℝ :=
  mem_symplecticGroup_fin_one_iff_det_eq_one.mpr (cosHyperbolicMatrix_det ε)

/-- `(1/2) * trace (cosHyperbolicMatrix ε) = 1 + 2 ε (1 - ε)`. -/
theorem cosHyperbolicMatrix_half_trace (ε : ℝ) :
    (1 / 2 : ℝ) * (cosHyperbolicMatrix ε).trace = 1 + 2 * ε * (1 - ε) := by
  rw [← trace_reindex_sum_fin_one, reindex_cosHyperbolicMatrix, Matrix.trace_fin_two_of]; ring

private lemma diag_conj_fin_two (d : ℝ) (hd : d ≠ 0) (a b c : ℝ) : ∃ V : GL (Fin 2) ℝ,
    (V : Matrix (Fin 2) (Fin 2) ℝ) * !![a, b; c, a] * (V⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
      !![a, d * b; d⁻¹ * c, a] := by
  have hVdet : (!![d, (0 : ℝ); 0, 1]).det ≠ 0 := by rw [Matrix.det_fin_two_of]; simpa using hd
  let V : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![d, 0; 0, 1] hVdet
  have hVcoe : (V : Matrix (Fin 2) (Fin 2) ℝ) = !![d, 0; 0, 1] := rfl
  have hVinv : (V⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = !![d⁻¹, 0; 0, 1] := by
    rw [hVcoe]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hd]
  refine ⟨V, ?_⟩; rw [hVinv, hVcoe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hd]

/-- Elliptic rotation angle `ω = 2 arcsin √(ε (1 + ε))` (`eq30`). -/
noncomputable def cosEllipticAngle (ε : ℝ) : ℝ :=
  2 * Real.arcsin (Real.sqrt (ε * (1 + ε)))

theorem cosEllipticAngle_def (ε : ℝ) :
    cosEllipticAngle ε = 2 * Real.arcsin (Real.sqrt (ε * (1 + ε))) := by rfl

/-- `sin²(ω / 2) = ε (1 + ε)` for `0 ≤ ε` and `ε (1 + ε) ≤ 1` (`eq30`). -/
theorem sin_half_cosEllipticAngle_sq {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε * (1 + ε) ≤ 1) :
    Real.sin (cosEllipticAngle ε / 2) ^ 2 = ε * (1 + ε) := by
  have hs0 : 0 ≤ ε * (1 + ε) := by positivity
  rw [cosEllipticAngle_def, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin
    (by linarith [Real.sqrt_nonneg (ε * (1 + ε))]) ((Real.sqrt_le_one).mpr hε1), Real.sq_sqrt hs0]

/-- Explicit conjugacy `V * rotation ω * V⁻¹ = cosEllipticMatrix ε` in `GL(2, ℝ)` for
`0 < ε` and `ε (1 + ε) < 1` (`eq30`). -/
theorem cosEllipticMatrix_conj_rotation {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε * (1 + ε) < 1) :
    ∃ V : GL (Fin 2) ℝ, (V : Matrix (Fin 2) (Fin 2) ℝ) *
        (Matrix.SpecialLinearGroup.rotation (cosEllipticAngle ε) : Matrix (Fin 2) (Fin 2) ℝ) *
        (V⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.reindexRingEquiv ℝ (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
        (cosEllipticMatrix ε) := by
  set s := Real.sqrt (ε * (1 + ε)); have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = ε * (1 + ε) := Real.sq_sqrt (by positivity)
  have h1s_pos : 0 < 1 - s ^ 2 := by rw [hs_sq]; linarith
  have hcos : Real.cos (cosEllipticAngle ε) = 1 - 2 * ε * (1 + ε) := by
    rw [cosEllipticAngle_def, Real.cos_two_mul, Real.cos_arcsin, Real.sq_sqrt h1s_pos.le, hs_sq]
    ring
  have hsin : Real.sin (cosEllipticAngle ε) = 2 * s * Real.sqrt (1 - s ^ 2) := by
    rw [cosEllipticAngle_def]; exact Real.sin_two_mul_arcsin
  have hsin_pos : 0 < Real.sin (cosEllipticAngle ε) := by
    rw [hsin]; exact mul_pos (mul_pos two_pos hs_pos) (Real.sqrt_pos.mpr h1s_pos)
  have hsin_sq : Real.sin (cosEllipticAngle ε) ^ 2 = 4 * ε * (1 + ε) * (1 - ε * (1 + ε)) := by
    rw [hsin, mul_pow, mul_pow, Real.sq_sqrt h1s_pos.le, hs_sq]; ring
  obtain ⟨V, hV⟩ := diag_conj_fin_two (Real.sin (cosEllipticAngle ε) / (2 * ε))
    (div_pos hsin_pos (mul_pos two_pos hε0)).ne'
    (Real.cos (cosEllipticAngle ε)) (Real.sin (cosEllipticAngle ε))
    (-Real.sin (cosEllipticAngle ε))
  refine ⟨V, ?_⟩; rw [Matrix.SpecialLinearGroup.coe_rotation, hV, reindex_cosEllipticMatrix]
  refine mat_fin_two_ext hcos ?_ ?_ hcos
  · rw [div_mul_eq_mul_div, ← pow_two, hsin_sq]; field_simp [hε0.ne']; ring
  · field_simp [hε0.ne', hsin_pos.ne']

/-- Hyperbolic parameter `α = 2 arsinh √(ε (1 - ε))`. -/
noncomputable def cosHyperbolicParam (ε : ℝ) : ℝ :=
  2 * Real.arsinh (Real.sqrt (ε * (1 - ε)))

theorem cosHyperbolicParam_def (ε : ℝ) :
    cosHyperbolicParam ε = 2 * Real.arsinh (Real.sqrt (ε * (1 - ε))) := by rfl

/-- `sinh²(α / 2) = ε (1 - ε)` for `0 ≤ ε ≤ 1`. -/
theorem sinh_half_cosHyperbolicParam_sq {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.sinh (cosHyperbolicParam ε / 2) ^ 2 = ε * (1 - ε) := by
  rw [cosHyperbolicParam_def, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh,
    Real.sq_sqrt (mul_nonneg hε0 (sub_nonneg.mpr hε1))]

/-- Explicit conjugacy `V_H * hypRot α * V_H⁻¹ = cosHyperbolicMatrix ε` in `GL(2, ℝ)` for
`0 < ε < 1`. -/
theorem cosHyperbolicMatrix_conj_hypRot {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ V : GL (Fin 2) ℝ, (V : Matrix (Fin 2) (Fin 2) ℝ) * hypRot (cosHyperbolicParam ε) *
        (V⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.reindexRingEquiv ℝ (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
        (cosHyperbolicMatrix ε) := by
  set s := Real.sqrt (ε * (1 - ε)); have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hε0 h1ε)
  have hs_sq : s ^ 2 = ε * (1 - ε) := Real.sq_sqrt (mul_pos hε0 h1ε).le
  set half := Real.arsinh s; have hsinh_half : Real.sinh half = s := Real.sinh_arsinh s
  have hcosh_half_sq : Real.cosh half ^ 2 = 1 + ε * (1 - ε) := by
    rw [Real.cosh_sq', hsinh_half, hs_sq]
  have hcosh : Real.cosh (cosHyperbolicParam ε) = 1 + 2 * ε * (1 - ε) := by
    rw [cosHyperbolicParam_def, Real.cosh_two_mul, hcosh_half_sq, hsinh_half, hs_sq]; ring
  have hsinh : Real.sinh (cosHyperbolicParam ε) = 2 * s * Real.cosh half := by
    rw [cosHyperbolicParam_def, Real.sinh_two_mul, hsinh_half]
  have hsinh_pos : 0 < Real.sinh (cosHyperbolicParam ε) := by
    rw [hsinh]; exact mul_pos (mul_pos two_pos hs_pos) (Real.cosh_pos half)
  have hsinh_sq : Real.sinh (cosHyperbolicParam ε) ^ 2 =
      4 * ε * (1 - ε) * (1 + ε * (1 - ε)) := by
    rw [hsinh, mul_pow, mul_pow, hcosh_half_sq, hs_sq]; ring
  obtain ⟨V, hV⟩ := diag_conj_fin_two (Real.sinh (cosHyperbolicParam ε) / (2 * ε))
    (div_pos hsinh_pos (mul_pos two_pos hε0)).ne'
    (Real.cosh (cosHyperbolicParam ε)) (Real.sinh (cosHyperbolicParam ε))
    (Real.sinh (cosHyperbolicParam ε))
  refine ⟨V, ?_⟩; rw [hypRot_def, hV, reindex_cosHyperbolicMatrix]
  refine mat_fin_two_ext hcosh ?_ ?_ hcosh
  · rw [div_mul_eq_mul_div, ← pow_two, hsinh_sq]; field_simp [hε0.ne']; ring
  · field_simp [hε0.ne', hsinh_pos.ne']

/-- Trace of the `n`-th power of the elliptic linearization `(L^n).trace = 2 cos (n ω)`
(`eq30`). -/
theorem cosEllipticMatrix_pow_trace {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε * (1 + ε) ≤ 1) (n : ℕ) :
    (cosEllipticMatrix ε ^ n).trace = 2 * Real.cos (n * cosEllipticAngle ε) := by
  have hs_sq : Real.sqrt (ε * (1 + ε)) ^ 2 = ε * (1 + ε) := Real.sq_sqrt (by positivity)
  have hcos : Real.cos (cosEllipticAngle ε) = 1 - 2 * ε * (1 + ε) := by
    rw [cosEllipticAngle_def, Real.cos_two_mul, Real.cos_arcsin,
      Real.sq_sqrt (by linarith [hs_sq]), hs_sq]; ring
  have htr : (cosEllipticMatrix ε).trace = 2 * Real.cos (cosEllipticAngle ε) := by
    rw [← trace_reindex_sum_fin_one, reindex_cosEllipticMatrix, Matrix.trace_fin_two_of, hcos]
    ring
  let e := Matrix.reindexRingEquiv ℝ (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
  have hpow : (e (cosEllipticMatrix ε ^ n)).trace = 2 * Real.cos (n * cosEllipticAngle ε) := by
    rw [map_pow]
    refine Matrix.trace_pow_eq_two_mul_cos_fin_two (A := e (cosEllipticMatrix ε)) ?_ ?_ n
    · rw [Matrix.coe_reindexRingEquiv, Matrix.det_reindex_self]; exact cosEllipticMatrix_det ε
    · rw [trace_reindex_sum_fin_one]; exact htr
  rwa [trace_reindex_sum_fin_one] at hpow

end CosineWaveguideModel

end

end Papers.arxiv_2101_04589
