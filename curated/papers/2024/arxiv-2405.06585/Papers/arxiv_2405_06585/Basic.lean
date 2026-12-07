module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Emma D'Aniello, Henrique M.
   Oliveira, "Huygens Synchronization of Three Aligned Clocks", arXiv:2405.06585,
   https://arxiv.org/abs/2405.06585, DOI: https://doi.org/10.1007/s11071-024-10524-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Huygens Synchronization of Three Aligned Clocks: Model and Local Analysis

Formalization of Sections 1 and 2.1 of *Huygens Synchronization of Three Aligned Clocks* by
Jorge Buescu, Emma D'Aniello, and Henrique M. Oliveira (`arXiv:2405.06585`,
`BuescuDanielloOliveiraSubimission.tex`, lines 87–440):

1. **Maps and equations**: `fMap`, `phiMap`, `stepMap`, `triangleMap`, `uCoord`, `vCoord`, and
   their algebraic decompositions.
2. **Jacobian, determinant, characteristic polynomial, and global analytic diffeomorphism**:
   `jacobianMatrix`, `jacobianCLM`, strict differentiability and analyticity of `stepMap`,
   `det_jacobianMatrix_pos` (`0 ≤ a < 1 / 6`), `charpoly_jacobianMatrix`, global `(3 * |a|)`
   contraction of `id - stepMap a`, `bijective_stepMap`, `stepHomeomorph`, `jacobianCLE`, and
   strict differentiability and analyticity of the global inverse.
3. **Fixed points and local hyperbolic classification**: `fixedPtP0`–`fixedPtP3`, complete fixed
   point characterization for `a ≠ 0`, `2π`-periodicity of the Jacobian, characteristic polynomial
   factorizations at `P₀..P₃`, eigenvectors `vsVec`/`vuVec` and splitting `p2SplitEquiv` at
   `P₂ = (π, 0)`, and strict eigenvalue bounds for `0 < a < 1 / 6`.
4. **Nullclines**: `verticalNullcline` and `horizontalNullcline`, and their step-coordinate and
   fixed-point characterizations.

## Main declarations

- `Papers.arxiv_2405_06585.fMap`, `Papers.arxiv_2405_06585.phiMap`,
  `Papers.arxiv_2405_06585.stepMap`, `Papers.arxiv_2405_06585.triangleMap`,
  `Papers.arxiv_2405_06585.uCoord`, `Papers.arxiv_2405_06585.vCoord`
- `Papers.arxiv_2405_06585.jacobianMatrix`, `Papers.arxiv_2405_06585.jacobianCLM`,
  `Papers.arxiv_2405_06585.hasStrictFDerivAt_stepMap`,
  `Papers.arxiv_2405_06585.analyticOnNhd_stepMap`,
  `Papers.arxiv_2405_06585.det_jacobianMatrix`,
  `Papers.arxiv_2405_06585.det_jacobianMatrix_pos`,
  `Papers.arxiv_2405_06585.charpoly_jacobianMatrix`
- `Papers.arxiv_2405_06585.norm_sub_stepMap_sub_le`,
  `Papers.arxiv_2405_06585.bijective_stepMap`,
  `Papers.arxiv_2405_06585.stepHomeomorph`, `Papers.arxiv_2405_06585.jacobianCLE`,
  `Papers.arxiv_2405_06585.hasStrictFDerivAt_stepHomeomorph_symm`,
  `Papers.arxiv_2405_06585.analyticOnNhd_stepHomeomorph_symm`
- `Papers.arxiv_2405_06585.fixedPtP0`–`Papers.arxiv_2405_06585.fixedPtP3`,
  `Papers.arxiv_2405_06585.isFixedPt_stepMap_iff`
- `Papers.arxiv_2405_06585.vsVec`, `Papers.arxiv_2405_06585.vuVec`,
  `Papers.arxiv_2405_06585.p2SplitEquiv`, `Papers.arxiv_2405_06585.jacobianCLM_P2_eq_conj`
- `Papers.arxiv_2405_06585.verticalNullcline`,
  `Papers.arxiv_2405_06585.horizontalNullcline`

## Source correspondence

`BuescuDanielloOliveiraSubimission.tex` (Sections 1 and 2.1):
- Lines 104–127 (`\eqref{eq:01}`), 209–225 (`\eqref{eq: 02}`): `triangleMap`,
  `triangleMap_eq_stepMap_add`.
- Lines 233–292 (`\eqref{Eq3}`, `\eqref{eq_f}`, `\eqref{eq_varphi}`): `fMap`, `phiMap`,
  `stepMap`, `fMap_eq_add_mul_phiMap`, `stepMap_eq_add_smul`, `uCoord`, `vCoord`,
  `uCoord_stepMap`, `vCoord_stepMap`.
- Lines 307–335: `jacobianMatrix`, `jacobianCLM`, `hasStrictFDerivAt_stepMap`,
  `analyticOnNhd_stepMap`, `det_jacobianMatrix`, `det_jacobianMatrix_pos`,
  `charpoly_jacobianMatrix`, `bijective_stepMap`, `stepHomeomorph`,
  `analyticOnNhd_stepHomeomorph_symm`.
- Lines 337–387 (`\eqref{eq: stableEV}`, `\eqref{eq: unstableEV}`): `fixedPtP0`–`fixedPtP3`,
  `isFixedPt_stepMap_iff`, `jacobianMatrix_add_two_pi_mul_int`, `charpoly_jacobianMatrix_P0`–`P3`,
  `vsVec`, `vuVec`, `jacobianCLM_P2_vsVec`, `jacobianCLM_P2_vuVec`, `p2SplitEquiv`,
  `jacobianCLM_P2_eq_conj`, and eigenvalue bounds.
- Lines 414–431: `verticalNullcline`, `horizontalNullcline`,
  `mem_verticalNullcline_iff_stepMap_fst`, `mem_horizontalNullcline_iff_stepMap_snd`.
-/

@[expose] public section

namespace Papers.arxiv_2405_06585

section MapsAndEquations

/-- Coordinate update function $f(x, y) = x + 2a\sin x + a\sin y$. -/
noncomputable def fMap (a x y : ℝ) : ℝ := x + 2 * a * Real.sin x + a * Real.sin y

/-- Definitional equation for `fMap`. -/
lemma fMap_def (a x y : ℝ) : fMap a x y = x + 2 * a * Real.sin x + a * Real.sin y := rfl

/-- Perturbation field component $\varphi(x, y) = 2\sin x + \sin y$. -/
noncomputable def phiMap (x y : ℝ) : ℝ := 2 * Real.sin x + Real.sin y

/-- Definitional equation for `phiMap`. -/
lemma phiMap_def (x y : ℝ) : phiMap x y = 2 * Real.sin x + Real.sin y := rfl

/-- Aligned-clock step map $F(x, y) = (f(x, y), f(y, x))$. -/
noncomputable def stepMap (a : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (fMap a z.1 z.2, fMap a z.2 z.1)

/-- Definitional equation for `stepMap`. -/
lemma stepMap_def (a : ℝ) (z : ℝ × ℝ) : stepMap a z = (fMap a z.1 z.2, fMap a z.2 z.1) := rfl

/-- First coordinate of `stepMap a z`. -/
@[simp, grind =] lemma stepMap_fst (a : ℝ) (z : ℝ × ℝ) : (stepMap a z).1 = fMap a z.1 z.2 := rfl

/-- Second coordinate of `stepMap a z`. -/
@[simp, grind =] lemma stepMap_snd (a : ℝ) (z : ℝ × ℝ) : (stepMap a z).2 = fMap a z.2 z.1 := rfl

/-- Evaluation of `stepMap a` on a pair `(x, y)`. -/
@[simp, grind =] lemma stepMap_apply (a x y : ℝ) :
    stepMap a (x, y) = (fMap a x y, fMap a y x) := rfl

/-- All-to-all triangle-arrangement step map $\Omega(x, y)$. -/
noncomputable def triangleMap (a : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + 2 * a * Real.sin z.1 + a * Real.sin z.2 + a * Real.sin (z.1 - z.2),
   z.2 + a * Real.sin z.1 + 2 * a * Real.sin z.2 + a * Real.sin (z.2 - z.1))

/-- Definitional equation for `triangleMap`. -/
lemma triangleMap_def (a : ℝ) (z : ℝ × ℝ) :
    triangleMap a z =
      (z.1 + 2 * a * Real.sin z.1 + a * Real.sin z.2 + a * Real.sin (z.1 - z.2),
       z.2 + a * Real.sin z.1 + 2 * a * Real.sin z.2 + a * Real.sin (z.2 - z.1)) := rfl

/-- First coordinate of `triangleMap a z`. -/
@[simp, grind =]
lemma triangleMap_fst (a : ℝ) (z : ℝ × ℝ) :
    (triangleMap a z).1 =
      z.1 + 2 * a * Real.sin z.1 + a * Real.sin z.2 + a * Real.sin (z.1 - z.2) := rfl

/-- Second coordinate of `triangleMap a z`. -/
@[simp, grind =]
lemma triangleMap_snd (a : ℝ) (z : ℝ × ℝ) :
    (triangleMap a z).2 =
      z.2 + a * Real.sin z.1 + 2 * a * Real.sin z.2 + a * Real.sin (z.2 - z.1) := rfl

/-- Evaluation of `triangleMap a` on `(x, y)`. -/
@[simp, grind =]
lemma triangleMap_apply (a x y : ℝ) :
    triangleMap a (x, y) =
      (x + 2 * a * Real.sin x + a * Real.sin y + a * Real.sin (x - y),
       y + a * Real.sin x + 2 * a * Real.sin y + a * Real.sin (y - x)) := rfl

/-- Sum coordinate $u(x, y) = x + y$. -/
def uCoord (z : ℝ × ℝ) : ℝ := z.1 + z.2

/-- Definitional equation for `uCoord`. -/
lemma uCoord_def (z : ℝ × ℝ) : uCoord z = z.1 + z.2 := rfl

/-- Evaluation of `uCoord` on `(x, y)`. -/
@[simp, grind =] lemma uCoord_apply (x y : ℝ) : uCoord (x, y) = x + y := rfl

/-- Difference coordinate $v(x, y) = y - x$. -/
def vCoord (z : ℝ × ℝ) : ℝ := z.2 - z.1

/-- Definitional equation for `vCoord`. -/
lemma vCoord_def (z : ℝ × ℝ) : vCoord z = z.2 - z.1 := rfl

/-- Evaluation of `vCoord` on `(x, y)`. -/
@[simp, grind =] lemma vCoord_apply (x y : ℝ) : vCoord (x, y) = y - x := rfl

/-- Decomposition $f(x, y) = x + a \varphi(x, y)$. -/
theorem fMap_eq_add_mul_phiMap (a x y : ℝ) : fMap a x y = x + a * phiMap x y := by
  rw [fMap_def, phiMap_def]; ring

/-- Perturbation-of-identity decomposition $F(z) = z + a \cdot (\varphi(z_1, z_2),
\varphi(z_2, z_1))$. -/
theorem stepMap_eq_add_smul (a : ℝ) (z : ℝ × ℝ) :
    stepMap a z = z + a • (phiMap z.1 z.2, phiMap z.2 z.1) := by
  ext <;> simp [fMap_eq_add_mul_phiMap]

/-- Relation between `triangleMap` and `stepMap`. -/
theorem triangleMap_eq_stepMap_add (a : ℝ) (z : ℝ × ℝ) :
    triangleMap a z = stepMap a z + (a * Real.sin (z.1 - z.2), a * Real.sin (z.2 - z.1)) :=
  Prod.ext (by simp [fMap_def]) (by simp [fMap_def]; ring)

/-- Action of `stepMap a` on `uCoord`. -/
theorem uCoord_stepMap (a : ℝ) (z : ℝ × ℝ) :
    uCoord (stepMap a z) = uCoord z + 3 * a * (Real.sin z.1 + Real.sin z.2) := by
  rw [uCoord_def, uCoord_def, stepMap_fst, stepMap_snd, fMap_def, fMap_def]; ring

/-- Action of `stepMap a` on `vCoord`. -/
theorem vCoord_stepMap (a : ℝ) (z : ℝ × ℝ) :
    vCoord (stepMap a z) = vCoord z + a * (Real.sin z.2 - Real.sin z.1) := by
  rw [vCoord_def, vCoord_def, stepMap_fst, stepMap_snd, fMap_def, fMap_def]; ring

/-- Recovery of the first coordinate from `uCoord` and `vCoord`. -/
theorem fst_eq_uCoord_sub_vCoord (z : ℝ × ℝ) : z.1 = (uCoord z - vCoord z) / 2 := by
  rw [uCoord_def, vCoord_def]; ring

/-- Recovery of the second coordinate from `uCoord` and `vCoord`. -/
theorem snd_eq_uCoord_add_vCoord (z : ℝ × ℝ) : z.2 = (uCoord z + vCoord z) / 2 := by
  rw [uCoord_def, vCoord_def]; ring

end MapsAndEquations

section JacobianAndDiffeomorphism

/-- Jacobian matrix $DF(x, y)$ of `stepMap a` at `(x, y)`. -/
noncomputable def jacobianMatrix (a x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1 + 2 * a * Real.cos x
    | 0, 1 => a * Real.cos y
    | 1, 0 => a * Real.cos x
    | 1, 1 => 1 + 2 * a * Real.cos y

/-- Definitional equation for `jacobianMatrix`. -/
lemma jacobianMatrix_def (a x y : ℝ) :
    jacobianMatrix a x y = Matrix.of fun
      | 0, 0 => 1 + 2 * a * Real.cos x
      | 0, 1 => a * Real.cos y
      | 1, 0 => a * Real.cos x
      | 1, 1 => 1 + 2 * a * Real.cos y := rfl

/-- Top-left entry of `jacobianMatrix a x y`. -/
@[simp, grind =] lemma jacobianMatrix_zero_zero (a x y : ℝ) :
    jacobianMatrix a x y 0 0 = 1 + 2 * a * Real.cos x := rfl

/-- Top-right entry of `jacobianMatrix a x y`. -/
@[simp, grind =] lemma jacobianMatrix_zero_one (a x y : ℝ) :
    jacobianMatrix a x y 0 1 = a * Real.cos y := rfl

/-- Bottom-left entry of `jacobianMatrix a x y`. -/
@[simp, grind =] lemma jacobianMatrix_one_zero (a x y : ℝ) :
    jacobianMatrix a x y 1 0 = a * Real.cos x := rfl

/-- Bottom-right entry of `jacobianMatrix a x y`. -/
@[simp, grind =] lemma jacobianMatrix_one_one (a x y : ℝ) :
    jacobianMatrix a x y 1 1 = 1 + 2 * a * Real.cos y := rfl

/-- Jacobian continuous linear map of `stepMap a` at `(x, y)` on `ℝ × ℝ`. -/
noncomputable def jacobianCLM (a x y : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) where
  toFun v :=
    ((1 + 2 * a * Real.cos x) * v.1 + (a * Real.cos y) * v.2,
     (a * Real.cos x) * v.1 + (1 + 2 * a * Real.cos y) * v.2)
  map_add' _ _ := by refine Prod.ext (by simp; ring) (by simp; ring)
  map_smul' _ _ := by refine Prod.ext (by simp; ring) (by simp; ring)
  cont := by fun_prop

/-- Definitional equation for `jacobianCLM`. -/
lemma jacobianCLM_def (a x y : ℝ) (v : ℝ × ℝ) :
    jacobianCLM a x y v =
      ((1 + 2 * a * Real.cos x) * v.1 + (a * Real.cos y) * v.2,
       (a * Real.cos x) * v.1 + (1 + 2 * a * Real.cos y) * v.2) := rfl

/-- Evaluation of `jacobianCLM a x y` on `v : ℝ × ℝ`. -/
@[simp, grind =]
lemma jacobianCLM_apply (a x y : ℝ) (v : ℝ × ℝ) :
    jacobianCLM a x y v =
      ((1 + 2 * a * Real.cos x) * v.1 + (a * Real.cos y) * v.2,
       (a * Real.cos x) * v.1 + (1 + 2 * a * Real.cos y) * v.2) := rfl

/-- Strict Fréchet differentiability of `stepMap a` at `z : ℝ × ℝ` with derivative
`jacobianCLM a z.1 z.2`. -/
theorem hasStrictFDerivAt_stepMap (a : ℝ) (z : ℝ × ℝ) :
    HasStrictFDerivAt (stepMap a) (jacobianCLM a z.1 z.2) z := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst : HasStrictFDerivAt Prod.fst fst z := hasStrictFDerivAt_fst
  have hsnd : HasStrictFDerivAt Prod.snd snd z := hasStrictFDerivAt_snd
  have hsin1 := (Real.hasStrictDerivAt_sin z.1).comp_hasStrictFDerivAt z hfst
  have hsin2 := (Real.hasStrictDerivAt_sin z.2).comp_hasStrictFDerivAt z hsnd
  have hprod := ((hfst.add (hsin1.const_mul (2 * a))).add (hsin2.const_mul a)).prodMk
    ((hsnd.add (hsin2.const_mul (2 * a))).add (hsin1.const_mul a))
  have heq :
      jacobianCLM a z.1 z.2 =
        (fst + (2 * a) • (Real.cos z.1 • fst) + a • (Real.cos z.2 • snd)).prod
          (snd + (2 * a) • (Real.cos z.2 • snd) + a • (Real.cos z.1 • fst)) := by
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_ <;> (simp [fst, snd, smul_eq_mul]; ring)
  rwa [heq]

/-- Real analyticity of `stepMap a` at every point `z : ℝ × ℝ`. -/
theorem analyticAt_stepMap (a : ℝ) (z : ℝ × ℝ) : AnalyticAt ℝ (stepMap a) z := by
  have hsin1 : AnalyticAt ℝ (fun w : ℝ × ℝ ↦ Real.sin w.1) z :=
    (Real.analyticAt_sin (x := z.1)).comp analyticAt_fst
  have hsin2 : AnalyticAt ℝ (fun w : ℝ × ℝ ↦ Real.sin w.2) z :=
    (Real.analyticAt_sin (x := z.2)).comp analyticAt_snd
  have h1 : AnalyticAt ℝ (fun w : ℝ × ℝ ↦ fMap a w.1 w.2) z :=
    ((analyticAt_fst.add (hsin1.const_smul (c := 2 * a))).add (hsin2.const_smul (c := a))).congr
      (Filter.Eventually.of_forall fun w ↦ by simp [fMap_def, smul_eq_mul])
  have h2 : AnalyticAt ℝ (fun w : ℝ × ℝ ↦ fMap a w.2 w.1) z :=
    ((analyticAt_snd.add (hsin2.const_smul (c := 2 * a))).add (hsin1.const_smul (c := a))).congr
      (Filter.Eventually.of_forall fun w ↦ by simp [fMap_def, smul_eq_mul])
  exact h1.prod h2

/-- Real analyticity of `stepMap a` on `Set.univ`. -/
theorem analyticOnNhd_stepMap (a : ℝ) : AnalyticOnNhd ℝ (stepMap a) Set.univ :=
  fun z _ ↦ analyticAt_stepMap a z

/-- Explicit formula for the Jacobian determinant of `stepMap a` at `(x, y)`. -/
theorem det_jacobianMatrix (a x y : ℝ) :
    (jacobianMatrix a x y).det =
      1 + 2 * a * (Real.cos y + Real.cos x) + 3 * a ^ 2 * Real.cos x * Real.cos y := by
  rw [Matrix.det_fin_two]
  simp only [jacobianMatrix_zero_zero, jacobianMatrix_zero_one, jacobianMatrix_one_zero,
    jacobianMatrix_one_one]
  ring

/-- Positivity of the Jacobian determinant everywhere on `ℝ × ℝ` for `0 ≤ a < 1 / 6`. -/
theorem det_jacobianMatrix_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 6) (x y : ℝ) :
    0 < (jacobianMatrix a x y).det := by
  rw [det_jacobianMatrix]
  have hx1 := Real.neg_one_le_cos x; have hx2 := Real.cos_le_one x
  have hy1 := Real.neg_one_le_cos y; have hy2 := Real.cos_le_one y
  have hxy : -1 ≤ Real.cos x * Real.cos y := by nlinarith
  have hlin : -4 * a ≤ 2 * a * (Real.cos y + Real.cos x) := by nlinarith
  have hquad : -(3 * a ^ 2) ≤ 3 * a ^ 2 * Real.cos x * Real.cos y := by
    have ha2 : 0 ≤ 3 * a ^ 2 := by positivity
    nlinarith
  nlinarith

/-- Explicit formula for the trace of `jacobianMatrix a x y`. -/
theorem trace_jacobianMatrix (a x y : ℝ) :
    (jacobianMatrix a x y).trace = 2 * (1 + a * (Real.cos x + Real.cos y)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, jacobianMatrix_zero_zero,
    jacobianMatrix_one_one]
  ring

/-- Characteristic polynomial of `jacobianMatrix a x y` in standard quadratic form. -/
theorem charpoly_jacobianMatrix (a x y : ℝ) :
    (jacobianMatrix a x y).charpoly =
      Polynomial.X ^ 2 -
        Polynomial.C (2 * (1 + a * (Real.cos x + Real.cos y))) * Polynomial.X +
        Polynomial.C
          (1 + 2 * a * (Real.cos y + Real.cos x) + 3 * a ^ 2 * Real.cos x * Real.cos y) := by
  rw [Matrix.charpoly_fin_two, trace_jacobianMatrix, det_jacobianMatrix]

/-- Factored determinantal form of the characteristic polynomial of `jacobianMatrix a x y`. -/
theorem charpoly_jacobianMatrix_eq_sub_mul_sub (a x y : ℝ) :
    (jacobianMatrix a x y).charpoly =
      (Polynomial.C (1 + 2 * a * Real.cos x) - Polynomial.X) *
        (Polynomial.C (1 + 2 * a * Real.cos y) - Polynomial.X) -
        Polynomial.C (a ^ 2 * Real.cos x * Real.cos y) := by
  rw [charpoly_jacobianMatrix]
  simp only [map_add, map_mul, map_one, map_pow, map_ofNat]
  ring

private lemma abs_two_mul_sin_sub_add_sin_sub_le (a x₁ x₂ y₁ y₂ : ℝ) :
    |-(2 * a * (Real.sin x₁ - Real.sin x₂) + a * (Real.sin y₁ - Real.sin y₂))| ≤
      3 * |a| * max |x₁ - x₂| |y₁ - y₂| := by
  have hx : |Real.sin x₁ - Real.sin x₂| ≤ max |x₁ - x₂| |y₁ - y₂| := by
    have hs := Real.lipschitzWith_sin.dist_le_mul x₁ x₂
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hs
    exact hs.trans (le_max_left _ _)
  have hy : |Real.sin y₁ - Real.sin y₂| ≤ max |x₁ - x₂| |y₁ - y₂| := by
    have hs := Real.lipschitzWith_sin.dist_le_mul y₁ y₂
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hs
    exact hs.trans (le_max_right _ _)
  calc
    |-(2 * a * (Real.sin x₁ - Real.sin x₂) + a * (Real.sin y₁ - Real.sin y₂))|
        = |2 * a * (Real.sin x₁ - Real.sin x₂) + a * (Real.sin y₁ - Real.sin y₂)| := abs_neg _
    _ ≤ |2 * a * (Real.sin x₁ - Real.sin x₂)| + |a * (Real.sin y₁ - Real.sin y₂)| :=
        abs_add_le _ _
    _ = 2 * |a| * |Real.sin x₁ - Real.sin x₂| + |a| * |Real.sin y₁ - Real.sin y₂| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * |a| * max |x₁ - x₂| |y₁ - y₂| + |a| * max |x₁ - x₂| |y₁ - y₂| := by gcongr
    _ = 3 * |a| * max |x₁ - x₂| |y₁ - y₂| := by ring

/-- Global `(3 * |a|)`-Lipschitz bound on the perturbation `z ↦ z - stepMap a z`. -/
theorem norm_sub_stepMap_sub_le (a : ℝ) (z₁ z₂ : ℝ × ℝ) :
    ‖(z₁ - stepMap a z₁) - (z₂ - stepMap a z₂)‖ ≤ 3 * |a| * ‖z₁ - z₂‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, stepMap_fst, stepMap_snd, fMap_def, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · rw [show z₁.1 - (z₁.1 + 2 * a * Real.sin z₁.1 + a * Real.sin z₁.2) -
        (z₂.1 - (z₂.1 + 2 * a * Real.sin z₂.1 + a * Real.sin z₂.2)) =
        -(2 * a * (Real.sin z₁.1 - Real.sin z₂.1) + a * (Real.sin z₁.2 - Real.sin z₂.2)) by ring]
    exact abs_two_mul_sin_sub_add_sin_sub_le a z₁.1 z₂.1 z₁.2 z₂.2
  · rw [show z₁.2 - (z₁.2 + 2 * a * Real.sin z₁.2 + a * Real.sin z₁.1) -
        (z₂.2 - (z₂.2 + 2 * a * Real.sin z₂.2 + a * Real.sin z₂.1)) =
        -(2 * a * (Real.sin z₁.2 - Real.sin z₂.2) + a * (Real.sin z₁.1 - Real.sin z₂.1)) by ring,
      max_comm]
    exact abs_two_mul_sin_sub_add_sin_sub_le a z₁.2 z₂.2 z₁.1 z₂.1

/-- `fun z ↦ z - stepMap a z` is globally Lipschitz with constant `3 * |a|`. -/
theorem lipschitzWith_id_sub_stepMap (a : ℝ) :
    LipschitzWith ⟨3 * |a|, by positivity⟩ (fun z : ℝ × ℝ ↦ z - stepMap a z) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    change ‖(z₁ - stepMap a z₁) - (z₂ - stepMap a z₂)‖ ≤ 3 * |a| * ‖z₁ - z₂‖
    exact norm_sub_stepMap_sub_le a z₁ z₂

/-- Lower Lipschitz estimate `(1 - 3 * |a|) * ‖z₁ - z₂‖ ≤ ‖stepMap a z₁ - stepMap a z₂‖`. -/
theorem mul_norm_le_norm_stepMap_sub (a : ℝ) (z₁ z₂ : ℝ × ℝ) :
    (1 - 3 * |a|) * ‖z₁ - z₂‖ ≤ ‖stepMap a z₁ - stepMap a z₂‖ := by
  have hdecomp :
      z₁ - z₂ = (stepMap a z₁ - stepMap a z₂) + ((z₁ - stepMap a z₁) - (z₂ - stepMap a z₂)) := by
    abel
  have htri :
      ‖z₁ - z₂‖ ≤
        ‖stepMap a z₁ - stepMap a z₂‖ + ‖(z₁ - stepMap a z₁) - (z₂ - stepMap a z₂)‖ := by
    conv_lhs => rw [hdecomp]
    exact norm_add_le _ _
  linarith [norm_sub_stepMap_sub_le a z₁ z₂]

private lemma contractingWith_shift_stepMap {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (w : ℝ × ℝ) :
    ContractingWith ⟨3 * a, by positivity⟩ (fun z : ℝ × ℝ ↦ w + (z - stepMap a z)) := by
  refine ⟨NNReal.coe_lt_coe.mp (by change 3 * a < 1; linarith),
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  change ‖(w + (z₁ - stepMap a z₁)) - (w + (z₂ - stepMap a z₂))‖ ≤ 3 * a * ‖z₁ - z₂‖
  calc
    ‖(w + (z₁ - stepMap a z₁)) - (w + (z₂ - stepMap a z₂))‖
        = ‖(z₁ - stepMap a z₁) - (z₂ - stepMap a z₂)‖ := by rw [add_sub_add_left_eq_sub]
    _ ≤ 3 * |a| * ‖z₁ - z₂‖ := norm_sub_stepMap_sub_le a z₁ z₂
    _ = 3 * a * ‖z₁ - z₂‖ := by rw [abs_of_pos ha0]

/-- Global bijectivity of `stepMap a` on `ℝ × ℝ` for `0 < a < 1 / 6` via Banach's contraction
mapping theorem. -/
theorem bijective_stepMap {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    Function.Bijective (stepMap a) := by
  rw [Function.bijective_iff_existsUnique]
  intro w
  let T : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦ w + (z - stepMap a z)
  have hT : ContractingWith ⟨3 * a, by positivity⟩ T := contractingWith_shift_stepMap ha0 ha1 w
  refine ⟨hT.fixedPoint T, ?_, fun z hz ↦ ?_⟩
  · have hfix : w + (hT.fixedPoint T - stepMap a (hT.fixedPoint T)) = hT.fixedPoint T :=
      hT.fixedPoint_isFixedPt
    have hsub : w - stepMap a (hT.fixedPoint T) = 0 := by
      calc
        w - stepMap a (hT.fixedPoint T)
            = (w + (hT.fixedPoint T - stepMap a (hT.fixedPoint T))) - hT.fixedPoint T := by abel
        _ = 0 := by rw [hfix, sub_self]
    exact (sub_eq_zero.mp hsub).symm
  · refine hT.fixedPoint_unique ?_
    change w + (z - stepMap a z) = z
    rw [hz]; abel

/-- Global homeomorphism `ℝ × ℝ ≃ₜ ℝ × ℝ` induced by `stepMap a` for `0 < a < 1 / 6`. -/
noncomputable def stepHomeomorph (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toEquiv := Equiv.ofBijective (stepMap a) (bijective_stepMap ha0 ha1)
  continuous_toFun := continuous_iff_continuousAt.mpr fun z ↦ (analyticAt_stepMap a z).continuousAt
  continuous_invFun := by
    have hpos : 0 < 1 - 3 * a := by linarith
    have hinv_lip :
        LipschitzWith ⟨(1 - 3 * a)⁻¹, by positivity⟩
          (Equiv.ofBijective (stepMap a) (bijective_stepMap ha0 ha1)).symm := by
      refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
      let e := Equiv.ofBijective (stepMap a) (bijective_stepMap ha0 ha1)
      have hlow := mul_norm_le_norm_stepMap_sub a (e.symm w₁) (e.symm w₂)
      rw [abs_of_pos ha0, show stepMap a (e.symm w₁) = w₁ from e.apply_symm_apply w₁,
        show stepMap a (e.symm w₂) = w₂ from e.apply_symm_apply w₂] at hlow
      change ‖e.symm w₁ - e.symm w₂‖ ≤ (1 - 3 * a)⁻¹ * ‖w₁ - w₂‖
      exact (le_inv_mul_iff₀ hpos).mpr hlow
    exact hinv_lip.continuous

/-- Definitional equation for the underlying equivalence of `stepHomeomorph`. -/
lemma stepHomeomorph_def (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    (stepHomeomorph a ha0 ha1).toEquiv =
      Equiv.ofBijective (stepMap a) (bijective_stepMap ha0 ha1) := rfl

/-- Evaluation of `stepHomeomorph a ha0 ha1` at `z`. -/
@[simp, grind =] lemma stepHomeomorph_apply (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (z : ℝ × ℝ) : stepHomeomorph a ha0 ha1 z = stepMap a z := rfl

/-- Left-inverse property of `(stepHomeomorph a ha0 ha1).symm` with respect to `stepMap a`. -/
@[simp, grind =] lemma stepHomeomorph_symm_apply_stepMap (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (z : ℝ × ℝ) : (stepHomeomorph a ha0 ha1).symm (stepMap a z) = z :=
  (stepHomeomorph a ha0 ha1).symm_apply_apply z

/-- Right-inverse property of `stepMap a` with respect to `(stepHomeomorph a ha0 ha1).symm`. -/
@[simp, grind =] lemma stepMap_stepHomeomorph_symm (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (w : ℝ × ℝ) : stepMap a ((stepHomeomorph a ha0 ha1).symm w) = w :=
  (stepHomeomorph a ha0 ha1).apply_symm_apply w

/-- Global Lipschitz constant `(1 - 3 * a)⁻¹` for `(stepHomeomorph a ha0 ha1).symm`. -/
theorem lipschitzWith_stepHomeomorph_symm (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    LipschitzWith ⟨(1 - 3 * a)⁻¹, inv_nonneg.mpr (by linarith)⟩
      (stepHomeomorph a ha0 ha1).symm := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  have hpos : 0 < 1 - 3 * a := by linarith
  have hlow := mul_norm_le_norm_stepMap_sub a
    ((stepHomeomorph a ha0 ha1).symm w₁) ((stepHomeomorph a ha0 ha1).symm w₂)
  rw [abs_of_pos ha0, stepMap_stepHomeomorph_symm, stepMap_stepHomeomorph_symm] at hlow
  change ‖(stepHomeomorph a ha0 ha1).symm w₁ - (stepHomeomorph a ha0 ha1).symm w₂‖ ≤
    (1 - 3 * a)⁻¹ * ‖w₁ - w₂‖
  exact (le_inv_mul_iff₀ hpos).mpr hlow

/-- Invertible Jacobian continuous linear equivalence at `(x, y)` for `0 < a < 1 / 6`. -/
noncomputable def jacobianCLE (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (x y : ℝ) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let inv : (ℝ × ℝ) → (ℝ × ℝ) := fun w ↦
    ((jacobianMatrix a x y).det)⁻¹ •
      ((1 + 2 * a * Real.cos y) * w.1 - (a * Real.cos y) * w.2,
       -(a * Real.cos x) * w.1 + (1 + 2 * a * Real.cos x) * w.2)
  { toLinearEquiv :=
      { toLinearMap := (jacobianCLM a x y).toLinearMap
        invFun := inv
        left_inv := fun v ↦ by
          have hd : (jacobianMatrix a x y).det ≠ 0 := (det_jacobianMatrix_pos ha0.le ha1 x y).ne'
          have hdet := det_jacobianMatrix a x y
          change inv (jacobianCLM a x y v) = v
          refine Prod.ext ?_ ?_ <;>
            (simp only [inv, jacobianCLM_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul];
              field_simp [hd]; rw [hdet]; ring)
        right_inv := fun w ↦ by
          have hd : (jacobianMatrix a x y).det ≠ 0 := (det_jacobianMatrix_pos ha0.le ha1 x y).ne'
          have hdet := det_jacobianMatrix a x y
          change jacobianCLM a x y (inv w) = w
          refine Prod.ext ?_ ?_ <;>
            (simp only [inv, jacobianCLM_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul];
              field_simp [hd]; rw [hdet]; ring) }
    continuous_toFun := (jacobianCLM a x y).continuous
    continuous_invFun := by dsimp [inv]; fun_prop }

/-- Coercion of `jacobianCLE` to a continuous linear map equals `jacobianCLM`. -/
@[simp, grind =] lemma coe_jacobianCLE (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (x y : ℝ) :
    (jacobianCLE a ha0 ha1 x y : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = jacobianCLM a x y := rfl

/-- Evaluation of `jacobianCLE` on a vector `v : ℝ × ℝ`. -/
lemma jacobianCLE_apply (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (x y : ℝ) (v : ℝ × ℝ) :
    jacobianCLE a ha0 ha1 x y v = jacobianCLM a x y v := rfl

/-- Strict Fréchet differentiability of the global inverse `(stepHomeomorph a ha0 ha1).symm` at
every point `w : ℝ × ℝ`. -/
theorem hasStrictFDerivAt_stepHomeomorph_symm (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6)
    (w : ℝ × ℝ) :
    HasStrictFDerivAt (stepHomeomorph a ha0 ha1).symm
      (((jacobianCLE a ha0 ha1 ((stepHomeomorph a ha0 ha1).symm w).1
          ((stepHomeomorph a ha0 ha1).symm w).2).symm) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) w := by
  let hopen := (stepHomeomorph a ha0 ha1).toOpenPartialHomeomorph
  have ha_target : w ∈ hopen.target := by simp [hopen]
  have hfn : ⇑hopen = stepMap a := funext (stepHomeomorph_apply a ha0 ha1)
  have hderiv :
      HasStrictFDerivAt hopen
        (jacobianCLE a ha0 ha1 (hopen.symm w).1 (hopen.symm w).2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
        (hopen.symm w) := by
    rw [hfn, coe_jacobianCLE]
    exact hasStrictFDerivAt_stepMap a (hopen.symm w)
  simpa [hopen] using hopen.hasStrictFDerivAt_symm ha_target hderiv

/-- Real analyticity of `(stepHomeomorph a ha0 ha1).symm` at every point `w : ℝ × ℝ`. -/
theorem analyticAt_stepHomeomorph_symm (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) (w : ℝ × ℝ) :
    AnalyticAt ℝ (stepHomeomorph a ha0 ha1).symm w := by
  let hopen := (stepHomeomorph a ha0 ha1).toOpenPartialHomeomorph
  have ha_target : w ∈ hopen.target := by simp [hopen]
  have hfn : ⇑hopen = stepMap a := funext (stepHomeomorph_apply a ha0 ha1)
  have ha_fwd : AnalyticAt ℝ hopen (hopen.symm w) := by
    rw [hfn]; exact analyticAt_stepMap a (hopen.symm w)
  have hfderiv :
      fderiv ℝ hopen (hopen.symm w) =
        (jacobianCLE a ha0 ha1 (hopen.symm w).1 (hopen.symm w).2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    have hs :
        HasStrictFDerivAt hopen (jacobianCLM a (hopen.symm w).1 (hopen.symm w).2)
          (hopen.symm w) := by
      rw [hfn]; exact hasStrictFDerivAt_stepMap a (hopen.symm w)
    rw [hs.hasFDerivAt.fderiv, coe_jacobianCLE]
  simpa [hopen] using hopen.analyticAt_symm ha_target ha_fwd hfderiv

/-- Global real analyticity of `(stepHomeomorph a ha0 ha1).symm` on `Set.univ`. -/
theorem analyticOnNhd_stepHomeomorph_symm (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    AnalyticOnNhd ℝ (stepHomeomorph a ha0 ha1).symm Set.univ :=
  fun w _ ↦ analyticAt_stepHomeomorph_symm a ha0 ha1 w

end JacobianAndDiffeomorphism

section FixedPointsAndHyperbolicClassification

/-- First fixed-point family $P_0^{l,k} = (2l\pi, 2k\pi)$. -/
noncomputable def fixedPtP0 (l k : ℤ) : ℝ × ℝ := (2 * (l : ℝ) * Real.pi, 2 * (k : ℝ) * Real.pi)

/-- Definitional equation for `fixedPtP0`. -/
lemma fixedPtP0_def (l k : ℤ) :
    fixedPtP0 l k = (2 * (l : ℝ) * Real.pi, 2 * (k : ℝ) * Real.pi) := rfl

/-- First coordinate of `fixedPtP0 l k`. -/
@[simp, grind =] lemma fixedPtP0_fst (l k : ℤ) : (fixedPtP0 l k).1 = 2 * (l : ℝ) * Real.pi := rfl

/-- Second coordinate of `fixedPtP0 l k`. -/
@[simp, grind =] lemma fixedPtP0_snd (l k : ℤ) : (fixedPtP0 l k).2 = 2 * (k : ℝ) * Real.pi := rfl

/-- Base representative `P₀ = (0, 0)`. -/
@[simp, grind =] lemma fixedPtP0_zero_zero : fixedPtP0 0 0 = (0, 0) := by simp [fixedPtP0_def]

/-- Second fixed-point family $P_1^{l,k} = (2l\pi, \pi + 2k\pi)$. -/
noncomputable def fixedPtP1 (l k : ℤ) : ℝ × ℝ :=
  (2 * (l : ℝ) * Real.pi, Real.pi + 2 * (k : ℝ) * Real.pi)

/-- Definitional equation for `fixedPtP1`. -/
lemma fixedPtP1_def (l k : ℤ) :
    fixedPtP1 l k = (2 * (l : ℝ) * Real.pi, Real.pi + 2 * (k : ℝ) * Real.pi) := rfl

/-- First coordinate of `fixedPtP1 l k`. -/
@[simp, grind =] lemma fixedPtP1_fst (l k : ℤ) : (fixedPtP1 l k).1 = 2 * (l : ℝ) * Real.pi := rfl

/-- Second coordinate of `fixedPtP1 l k`. -/
@[simp, grind =] lemma fixedPtP1_snd (l k : ℤ) :
    (fixedPtP1 l k).2 = Real.pi + 2 * (k : ℝ) * Real.pi := rfl

/-- Base representative `P₁ = (0, π)`. -/
@[simp, grind =] lemma fixedPtP1_zero_zero : fixedPtP1 0 0 = (0, Real.pi) := by simp [fixedPtP1_def]

/-- Third fixed-point family $P_2^{l,k} = (\pi + 2l\pi, 2k\pi)$. -/
noncomputable def fixedPtP2 (l k : ℤ) : ℝ × ℝ :=
  (Real.pi + 2 * (l : ℝ) * Real.pi, 2 * (k : ℝ) * Real.pi)

/-- Definitional equation for `fixedPtP2`. -/
lemma fixedPtP2_def (l k : ℤ) :
    fixedPtP2 l k = (Real.pi + 2 * (l : ℝ) * Real.pi, 2 * (k : ℝ) * Real.pi) := rfl

/-- First coordinate of `fixedPtP2 l k`. -/
@[simp, grind =] lemma fixedPtP2_fst (l k : ℤ) :
    (fixedPtP2 l k).1 = Real.pi + 2 * (l : ℝ) * Real.pi := rfl

/-- Second coordinate of `fixedPtP2 l k`. -/
@[simp, grind =] lemma fixedPtP2_snd (l k : ℤ) : (fixedPtP2 l k).2 = 2 * (k : ℝ) * Real.pi := rfl

/-- Base representative `P₂ = (π, 0)`. -/
@[simp, grind =] lemma fixedPtP2_zero_zero : fixedPtP2 0 0 = (Real.pi, 0) := by simp [fixedPtP2_def]

/-- Fourth fixed-point family $P_3^{l,k} = (\pi + 2l\pi, \pi + 2k\pi)$. -/
noncomputable def fixedPtP3 (l k : ℤ) : ℝ × ℝ :=
  (Real.pi + 2 * (l : ℝ) * Real.pi, Real.pi + 2 * (k : ℝ) * Real.pi)

/-- Definitional equation for `fixedPtP3`. -/
lemma fixedPtP3_def (l k : ℤ) :
    fixedPtP3 l k = (Real.pi + 2 * (l : ℝ) * Real.pi, Real.pi + 2 * (k : ℝ) * Real.pi) := rfl

/-- First coordinate of `fixedPtP3 l k`. -/
@[simp, grind =] lemma fixedPtP3_fst (l k : ℤ) :
    (fixedPtP3 l k).1 = Real.pi + 2 * (l : ℝ) * Real.pi := rfl

/-- Second coordinate of `fixedPtP3 l k`. -/
@[simp, grind =] lemma fixedPtP3_snd (l k : ℤ) :
    (fixedPtP3 l k).2 = Real.pi + 2 * (k : ℝ) * Real.pi := rfl

/-- Base representative `P₃ = (π, π)`. -/
@[simp, grind =] lemma fixedPtP3_zero_zero :
    fixedPtP3 0 0 = (Real.pi, Real.pi) := by simp [fixedPtP3_def]

private lemma sin_two_mul_int_mul_pi (m : ℤ) : Real.sin (2 * (m : ℝ) * Real.pi) = 0 := by
  rw [show 2 * (m : ℝ) * Real.pi = 0 + (m : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_zero]

private lemma sin_pi_add_two_mul_int_mul_pi (m : ℤ) :
    Real.sin (Real.pi + 2 * (m : ℝ) * Real.pi) = 0 := by
  rw [show Real.pi + 2 * (m : ℝ) * Real.pi = Real.pi + (m : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_pi]

/-- Every point `fixedPtP0 l k` is a fixed point of `stepMap a`. -/
theorem isFixedPt_stepMap_fixedPtP0 (a : ℝ) (l k : ℤ) :
    Function.IsFixedPt (stepMap a) (fixedPtP0 l k) :=
  Prod.ext (by simp [fMap_def, sin_two_mul_int_mul_pi])
    (by simp [fMap_def, sin_two_mul_int_mul_pi])

/-- Every point `fixedPtP1 l k` is a fixed point of `stepMap a`. -/
theorem isFixedPt_stepMap_fixedPtP1 (a : ℝ) (l k : ℤ) :
    Function.IsFixedPt (stepMap a) (fixedPtP1 l k) :=
  Prod.ext (by simp [fMap_def, sin_two_mul_int_mul_pi, sin_pi_add_two_mul_int_mul_pi])
    (by simp [fMap_def, sin_two_mul_int_mul_pi, sin_pi_add_two_mul_int_mul_pi])

/-- Every point `fixedPtP2 l k` is a fixed point of `stepMap a`. -/
theorem isFixedPt_stepMap_fixedPtP2 (a : ℝ) (l k : ℤ) :
    Function.IsFixedPt (stepMap a) (fixedPtP2 l k) :=
  Prod.ext (by simp [fMap_def, sin_two_mul_int_mul_pi, sin_pi_add_two_mul_int_mul_pi])
    (by simp [fMap_def, sin_two_mul_int_mul_pi, sin_pi_add_two_mul_int_mul_pi])

/-- Every point `fixedPtP3 l k` is a fixed point of `stepMap a`. -/
theorem isFixedPt_stepMap_fixedPtP3 (a : ℝ) (l k : ℤ) :
    Function.IsFixedPt (stepMap a) (fixedPtP3 l k) :=
  Prod.ext (by simp [fMap_def, sin_pi_add_two_mul_int_mul_pi])
    (by simp [fMap_def, sin_pi_add_two_mul_int_mul_pi])

/-- Complete classification of all fixed points of `stepMap a` for `a ≠ 0`. -/
theorem isFixedPt_stepMap_iff {a : ℝ} (ha : a ≠ 0) {z : ℝ × ℝ} :
    Function.IsFixedPt (stepMap a) z ↔
      (∃ l k : ℤ, z = fixedPtP0 l k) ∨ (∃ l k : ℤ, z = fixedPtP1 l k) ∨
      (∃ l k : ℤ, z = fixedPtP2 l k) ∨ (∃ l k : ℤ, z = fixedPtP3 l k) := by
  constructor
  · intro hz
    change stepMap a z = z at hz
    have h1 : a * (2 * Real.sin z.1 + Real.sin z.2) = 0 := by
      have := congr_arg Prod.fst hz; simp only [stepMap_fst, fMap_def] at this; linarith
    have h2 : a * (Real.sin z.1 + 2 * Real.sin z.2) = 0 := by
      have := congr_arg Prod.snd hz; simp only [stepMap_snd, fMap_def] at this; linarith
    have hs12 : 2 * Real.sin z.1 + Real.sin z.2 = 0 := (mul_eq_zero.mp h1).resolve_left ha
    have hs21 : Real.sin z.1 + 2 * Real.sin z.2 = 0 := (mul_eq_zero.mp h2).resolve_left ha
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp (by linarith : Real.sin z.1 = 0)
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp (by linarith : Real.sin z.2 = 0)
    rcases Int.even_or_odd m with ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine Or.inl ⟨l, k, Prod.ext ?_ ?_⟩ <;>
        [rw [← hm, fixedPtP0_fst]; rw [← hn, fixedPtP0_snd]] <;> (push_cast; ring)
    · refine Or.inr (Or.inl ⟨l, k, Prod.ext ?_ ?_⟩) <;>
        [rw [← hm, fixedPtP1_fst]; rw [← hn, fixedPtP1_snd]] <;> (push_cast; ring)
    · refine Or.inr (Or.inr (Or.inl ⟨l, k, Prod.ext ?_ ?_⟩)) <;>
        [rw [← hm, fixedPtP2_fst]; rw [← hn, fixedPtP2_snd]] <;> (push_cast; ring)
    · refine Or.inr (Or.inr (Or.inr ⟨l, k, Prod.ext ?_ ?_⟩)) <;>
        [rw [← hm, fixedPtP3_fst]; rw [← hn, fixedPtP3_snd]] <;> (push_cast; ring)
  · rintro (⟨l, k, rfl⟩ | ⟨l, k, rfl⟩ | ⟨l, k, rfl⟩ | ⟨l, k, rfl⟩)
    · exact isFixedPt_stepMap_fixedPtP0 a l k
    · exact isFixedPt_stepMap_fixedPtP1 a l k
    · exact isFixedPt_stepMap_fixedPtP2 a l k
    · exact isFixedPt_stepMap_fixedPtP3 a l k

private lemma cos_add_two_mul_int_mul_pi (x : ℝ) (m : ℤ) :
    Real.cos (x + 2 * (m : ℝ) * Real.pi) = Real.cos x := by
  rw [show x + 2 * (m : ℝ) * Real.pi = x + (m : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

/-- `2π`-periodicity of `jacobianMatrix` in both phase-difference coordinates. -/
theorem jacobianMatrix_add_two_pi_mul_int (a x y : ℝ) (l k : ℤ) :
    jacobianMatrix a (x + 2 * (l : ℝ) * Real.pi) (y + 2 * (k : ℝ) * Real.pi) =
      jacobianMatrix a x y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cos_add_two_mul_int_mul_pi]

/-- `2π`-periodicity of `jacobianCLM` in both phase-difference coordinates. -/
theorem jacobianCLM_add_two_pi_mul_int (a x y : ℝ) (l k : ℤ) :
    jacobianCLM a (x + 2 * (l : ℝ) * Real.pi) (y + 2 * (k : ℝ) * Real.pi) =
      jacobianCLM a x y :=
  ContinuousLinearMap.ext fun v ↦ by simp [cos_add_two_mul_int_mul_pi]

/-- Jacobian matrix at `fixedPtP0 l k` coincides with `jacobianMatrix a 0 0`. -/
theorem jacobianMatrix_fixedPtP0 (a : ℝ) (l k : ℤ) :
    jacobianMatrix a (fixedPtP0 l k).1 (fixedPtP0 l k).2 = jacobianMatrix a 0 0 := by
  simpa [fixedPtP0_def] using jacobianMatrix_add_two_pi_mul_int a 0 0 l k

/-- Jacobian matrix at `fixedPtP1 l k` coincides with `jacobianMatrix a 0 Real.pi`. -/
theorem jacobianMatrix_fixedPtP1 (a : ℝ) (l k : ℤ) :
    jacobianMatrix a (fixedPtP1 l k).1 (fixedPtP1 l k).2 = jacobianMatrix a 0 Real.pi := by
  simpa [fixedPtP1_def] using jacobianMatrix_add_two_pi_mul_int a 0 Real.pi l k

/-- Jacobian matrix at `fixedPtP2 l k` coincides with `jacobianMatrix a Real.pi 0`. -/
theorem jacobianMatrix_fixedPtP2 (a : ℝ) (l k : ℤ) :
    jacobianMatrix a (fixedPtP2 l k).1 (fixedPtP2 l k).2 = jacobianMatrix a Real.pi 0 := by
  simpa [fixedPtP2_def] using jacobianMatrix_add_two_pi_mul_int a Real.pi 0 l k

/-- Jacobian matrix at `fixedPtP3 l k` coincides with `jacobianMatrix a Real.pi Real.pi`. -/
theorem jacobianMatrix_fixedPtP3 (a : ℝ) (l k : ℤ) :
    jacobianMatrix a (fixedPtP3 l k).1 (fixedPtP3 l k).2 = jacobianMatrix a Real.pi Real.pi := by
  simpa [fixedPtP3_def] using jacobianMatrix_add_two_pi_mul_int a Real.pi Real.pi l k

/-- Jacobian operator at `fixedPtP0 l k` coincides with `jacobianCLM a 0 0`. -/
theorem jacobianCLM_fixedPtP0 (a : ℝ) (l k : ℤ) :
    jacobianCLM a (fixedPtP0 l k).1 (fixedPtP0 l k).2 = jacobianCLM a 0 0 := by
  simpa [fixedPtP0_def] using jacobianCLM_add_two_pi_mul_int a 0 0 l k

/-- Jacobian operator at `fixedPtP1 l k` coincides with `jacobianCLM a 0 Real.pi`. -/
theorem jacobianCLM_fixedPtP1 (a : ℝ) (l k : ℤ) :
    jacobianCLM a (fixedPtP1 l k).1 (fixedPtP1 l k).2 = jacobianCLM a 0 Real.pi := by
  simpa [fixedPtP1_def] using jacobianCLM_add_two_pi_mul_int a 0 Real.pi l k

/-- Jacobian operator at `fixedPtP2 l k` coincides with `jacobianCLM a Real.pi 0`. -/
theorem jacobianCLM_fixedPtP2 (a : ℝ) (l k : ℤ) :
    jacobianCLM a (fixedPtP2 l k).1 (fixedPtP2 l k).2 = jacobianCLM a Real.pi 0 := by
  simpa [fixedPtP2_def] using jacobianCLM_add_two_pi_mul_int a Real.pi 0 l k

/-- Jacobian operator at `fixedPtP3 l k` coincides with `jacobianCLM a Real.pi Real.pi`. -/
theorem jacobianCLM_fixedPtP3 (a : ℝ) (l k : ℤ) :
    jacobianCLM a (fixedPtP3 l k).1 (fixedPtP3 l k).2 = jacobianCLM a Real.pi Real.pi := by
  simpa [fixedPtP3_def] using jacobianCLM_add_two_pi_mul_int a Real.pi Real.pi l k

/-- Factorization of the characteristic polynomial at $P_0 = (0, 0)$. -/
theorem charpoly_jacobianMatrix_P0 (a : ℝ) :
    (jacobianMatrix a 0 0).charpoly =
      (Polynomial.X - Polynomial.C (1 + a)) * (Polynomial.X - Polynomial.C (1 + 3 * a)) := by
  rw [charpoly_jacobianMatrix, Real.cos_zero]
  simp only [map_add, map_mul, map_one, map_pow, map_ofNat]; ring

private lemma charpoly_saddle_of_cos {a x y : ℝ} (hsum : Real.cos x + Real.cos y = 0)
    (hprod : Real.cos x * Real.cos y = -1) :
    (jacobianMatrix a x y).charpoly =
      (Polynomial.X - Polynomial.C (1 - a * Real.sqrt 3)) *
        (Polynomial.X - Polynomial.C (1 + a * Real.sqrt 3)) := by
  have hsum' : Real.cos y + Real.cos x = 0 := by linarith
  have hc : 1 + 2 * a * (Real.cos y + Real.cos x) + 3 * a ^ 2 * Real.cos x * Real.cos y =
      1 - 3 * a ^ 2 := by rw [hsum', mul_assoc (3 * a ^ 2), hprod]; ring
  rw [charpoly_jacobianMatrix, hsum, hc]
  simp only [mul_zero, add_zero, map_add, map_sub, map_mul, map_one, map_pow, map_ofNat]
  have hsq : Polynomial.C (Real.sqrt 3) ^ 2 = (3 : Polynomial ℝ) := by
    rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
  ring_nf; rw [hsq]

/-- Factorization of the characteristic polynomial at $P_1 = (0, \pi)$. -/
theorem charpoly_jacobianMatrix_P1 (a : ℝ) :
    (jacobianMatrix a 0 Real.pi).charpoly =
      (Polynomial.X - Polynomial.C (1 - a * Real.sqrt 3)) *
        (Polynomial.X - Polynomial.C (1 + a * Real.sqrt 3)) :=
  charpoly_saddle_of_cos (by simp) (by simp)

/-- Factorization of the characteristic polynomial at $P_2 = (\pi, 0)$. -/
theorem charpoly_jacobianMatrix_P2 (a : ℝ) :
    (jacobianMatrix a Real.pi 0).charpoly =
      (Polynomial.X - Polynomial.C (1 - a * Real.sqrt 3)) *
        (Polynomial.X - Polynomial.C (1 + a * Real.sqrt 3)) :=
  charpoly_saddle_of_cos (by simp) (by simp)

/-- Factorization of the characteristic polynomial at $P_3 = (\pi, \pi)$. -/
theorem charpoly_jacobianMatrix_P3 (a : ℝ) :
    (jacobianMatrix a Real.pi Real.pi).charpoly =
      (Polynomial.X - Polynomial.C (1 - 3 * a)) * (Polynomial.X - Polynomial.C (1 - a)) := by
  rw [charpoly_jacobianMatrix, Real.cos_pi]
  simp only [map_add, map_mul, map_sub, map_neg, map_one, map_pow, map_ofNat]; ring

/-- Stable eigenvector $v_s(\pi, 0) = (2 + \sqrt{3}, 1)$ at $P_2 = (\pi, 0)$. -/
noncomputable def vsVec : ℝ × ℝ := (2 + Real.sqrt 3, 1)

/-- Definitional equation for `vsVec`. -/
lemma vsVec_def : vsVec = (2 + Real.sqrt 3, 1) := rfl

/-- First coordinate of `vsVec`. -/
@[simp, grind =] lemma vsVec_fst : vsVec.1 = 2 + Real.sqrt 3 := rfl

/-- Second coordinate of `vsVec`. -/
@[simp, grind =] lemma vsVec_snd : vsVec.2 = 1 := rfl

/-- Unstable eigenvector $v_u(\pi, 0) = (2 - \sqrt{3}, 1)$ at $P_2 = (\pi, 0)$. -/
noncomputable def vuVec : ℝ × ℝ := (2 - Real.sqrt 3, 1)

/-- Definitional equation for `vuVec`. -/
lemma vuVec_def : vuVec = (2 - Real.sqrt 3, 1) := rfl

/-- First coordinate of `vuVec`. -/
@[simp, grind =] lemma vuVec_fst : vuVec.1 = 2 - Real.sqrt 3 := rfl

/-- Second coordinate of `vuVec`. -/
@[simp, grind =] lemma vuVec_snd : vuVec.2 = 1 := rfl

/-- Action of `jacobianCLM a Real.pi 0` on `vsVec` with eigenvalue `1 - a * Real.sqrt 3`. -/
theorem jacobianCLM_P2_vsVec (a : ℝ) :
    jacobianCLM a Real.pi 0 vsVec = (1 - a * Real.sqrt 3) • vsVec := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine Prod.ext (by simp [Real.cos_pi, Real.cos_zero]; ring_nf; rw [hsq]; ring)
    (by simp [Real.cos_pi, Real.cos_zero]; ring)

/-- Action of `jacobianCLM a Real.pi 0` on `vuVec` with eigenvalue `1 + a * Real.sqrt 3`. -/
theorem jacobianCLM_P2_vuVec (a : ℝ) :
    jacobianCLM a Real.pi 0 vuVec = (1 + a * Real.sqrt 3) • vuVec := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine Prod.ext (by simp [Real.cos_pi, Real.cos_zero]; ring_nf; rw [hsq]; ring)
    (by simp [Real.cos_pi, Real.cos_zero]; ring)

/-- Linear-coordinate continuous equivalence `(xs, yu) ↦ xs • vsVec + yu • vuVec` splitting the
tangent space at $P_2 = (\pi, 0)$ into stable and unstable eigenspaces. -/
noncomputable def p2SplitEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := p.1 • vsVec + p.2 • vuVec
  invFun w :=
    ((w.1 - (2 - Real.sqrt 3) * w.2) / (2 * Real.sqrt 3),
     ((2 + Real.sqrt 3) * w.2 - w.1) / (2 * Real.sqrt 3))
  map_add' _ _ := by refine Prod.ext (by simp; ring) (by simp; ring)
  map_smul' _ _ := by refine Prod.ext (by simp; ring) (by simp)
  left_inv p := by
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    refine Prod.ext ?_ ?_ <;> (simp; field_simp [hne]; ring)
  right_inv w := by
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    refine Prod.ext ?_ ?_ <;> (simp; field_simp [hne]; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Definitional equation for `p2SplitEquiv`. -/
lemma p2SplitEquiv_def (p : ℝ × ℝ) : p2SplitEquiv p = p.1 • vsVec + p.2 • vuVec := rfl

/-- Evaluation of `p2SplitEquiv` on `(xs, yu)`. -/
@[simp, grind =] lemma p2SplitEquiv_apply (p : ℝ × ℝ) :
    p2SplitEquiv p = p.1 • vsVec + p.2 • vuVec := rfl

/-- Evaluation of `p2SplitEquiv.symm` on `w : ℝ × ℝ`. -/
@[simp, grind =] lemma p2SplitEquiv_symm_apply (w : ℝ × ℝ) :
    p2SplitEquiv.symm w =
      ((w.1 - (2 - Real.sqrt 3) * w.2) / (2 * Real.sqrt 3),
       ((2 + Real.sqrt 3) * w.2 - w.1) / (2 * Real.sqrt 3)) := rfl

/-- Conjugation of `jacobianCLM a Real.pi 0` by `p2SplitEquiv` into the diagonal product of
stable and unstable scalings. -/
theorem jacobianCLM_P2_eq_conj (a : ℝ) :
    jacobianCLM a Real.pi 0 =
      (p2SplitEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
        ((((1 - a * Real.sqrt 3) • ContinuousLinearMap.id ℝ ℝ).prodMap
            ((1 + a * Real.sqrt 3) • ContinuousLinearMap.id ℝ ℝ)).comp
          (p2SplitEquiv.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hcoord : v = p2SplitEquiv (p2SplitEquiv.symm v) := (p2SplitEquiv.apply_symm_apply v).symm
  conv_lhs => rw [hcoord]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.coe_prodMap', Prod.map_apply, smul_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul,
    p2SplitEquiv_apply, map_add, map_smul, map_smul, jacobianCLM_P2_vsVec,
    jacobianCLM_P2_vuVec, p2SplitEquiv_apply, smul_smul, smul_smul,
    mul_comm (p2SplitEquiv.symm v).1, mul_comm (p2SplitEquiv.symm v).2]

/-- Strict eigenvalue inequalities at the hyperbolic repeller `P₀` for `0 < a`. -/
theorem p0_eigenvalues_gt_one {a : ℝ} (ha0 : 0 < a) : 1 < 1 + a ∧ 1 + a < 1 + 3 * a :=
  ⟨by linarith, by linarith⟩

/-- Strict hyperbolic eigenvalue inequalities `0 < 1 - a√3 < 1 < 1 + a√3` at the saddles
`P₁` and `P₂` for `0 < a < 1 / 6`. -/
theorem p2_eigenvalues_hyperbolic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    0 < 1 - a * Real.sqrt 3 ∧ 1 - a * Real.sqrt 3 < 1 ∧ 1 < 1 + a * Real.sqrt 3 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 2 := by nlinarith
  have hprod_pos : 0 < a * Real.sqrt 3 := mul_pos ha0 hsqrt_pos
  have hprod_lt : a * Real.sqrt 3 < 1 := by nlinarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Strict contractive eigenvalue inequalities `0 < 1 - 3a < 1 - a < 1` at the hyperbolic sink
`P₃` for `0 < a < 1 / 6`. -/
theorem p3_eigenvalues_contractive {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    0 < 1 - 3 * a ∧ 1 - 3 * a < 1 - a ∧ 1 - a < 1 :=
  ⟨by linarith, by linarith, by linarith⟩

/-- Stable-direction scaling `ℝ ≃L[ℝ] ℝ` at `P₂` for `0 < a < 1 / 6`. -/
noncomputable def p2StableCLE (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) : ℝ ≃L[ℝ] ℝ where
  toLinearEquiv :=
    LinearEquiv.smulOfNeZero ℝ ℝ (1 - a * Real.sqrt 3)
      (p2_eigenvalues_hyperbolic ha0 ha1).1.ne'
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

/-- Coercion of `p2StableCLE` to a continuous linear map. -/
@[simp, grind =] lemma coe_p2StableCLE (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    (p2StableCLE a ha0 ha1 : ℝ →L[ℝ] ℝ) =
      (1 - a * Real.sqrt 3) • ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext fun _ ↦ rfl

/-- Contraction norm bound `‖p2StableCLE a ha0 ha1‖ < 1` for `0 < a < 1 / 6`. -/
theorem norm_p2StableCLE_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    ‖(p2StableCLE a ha0 ha1 : ℝ →L[ℝ] ℝ)‖ < 1 := by
  have ⟨h0, h1, _⟩ := p2_eigenvalues_hyperbolic ha0 ha1
  rw [coe_p2StableCLE, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg h0.le]
  exact h1

/-- Unstable-direction scaling `ℝ ≃L[ℝ] ℝ` at `P₂` for `0 < a < 1 / 6`. -/
noncomputable def p2UnstableCLE (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) : ℝ ≃L[ℝ] ℝ where
  toLinearEquiv :=
    LinearEquiv.smulOfNeZero ℝ ℝ (1 + a * Real.sqrt 3)
      (by have h := (p2_eigenvalues_hyperbolic ha0 ha1).2.2; linarith)
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

/-- Coercion of `p2UnstableCLE` to a continuous linear map. -/
@[simp, grind =] lemma coe_p2UnstableCLE (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    (p2UnstableCLE a ha0 ha1 : ℝ →L[ℝ] ℝ) =
      (1 + a * Real.sqrt 3) • ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext fun _ ↦ rfl

/-- Inverse contraction norm bound `‖(p2UnstableCLE a ha0 ha1).symm‖ < 1` for
`0 < a < 1 / 6`. -/
theorem norm_p2UnstableCLE_symm_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 6) :
    ‖((p2UnstableCLE a ha0 ha1).symm : ℝ →L[ℝ] ℝ)‖ < 1 := by
  have h1 := (p2_eigenvalues_hyperbolic ha0 ha1).2.2
  have hpos : 0 < 1 + a * Real.sqrt 3 := by linarith
  have hsymm :
      ((p2UnstableCLE a ha0 ha1).symm : ℝ →L[ℝ] ℝ) =
        (1 + a * Real.sqrt 3)⁻¹ • ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [hsymm, norm_smul, ContinuousLinearMap.norm_id, mul_one,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact inv_lt_one_of_one_lt₀ h1

end FixedPointsAndHyperbolicClassification

section Nullclines

/-- Vertical nullcline $\{z \in \mathbb{R}^2 : \varphi(z_1, z_2) = 0\}$. -/
def verticalNullcline : Set (ℝ × ℝ) := {z : ℝ × ℝ | phiMap z.1 z.2 = 0}

/-- Definitional equation for `verticalNullcline`. -/
lemma verticalNullcline_def : verticalNullcline = {z : ℝ × ℝ | phiMap z.1 z.2 = 0} := rfl

/-- Membership characterization for `verticalNullcline`. -/
@[simp, grind =] lemma mem_verticalNullcline_iff (z : ℝ × ℝ) :
    z ∈ verticalNullcline ↔ phiMap z.1 z.2 = 0 := Iff.rfl

/-- Horizontal nullcline $\{z \in \mathbb{R}^2 : \varphi(z_2, z_1) = 0\}$. -/
def horizontalNullcline : Set (ℝ × ℝ) := {z : ℝ × ℝ | phiMap z.2 z.1 = 0}

/-- Definitional equation for `horizontalNullcline`. -/
lemma horizontalNullcline_def : horizontalNullcline = {z : ℝ × ℝ | phiMap z.2 z.1 = 0} := rfl

/-- Membership characterization for `horizontalNullcline`. -/
@[simp, grind =] lemma mem_horizontalNullcline_iff (z : ℝ × ℝ) :
    z ∈ horizontalNullcline ↔ phiMap z.2 z.1 = 0 := Iff.rfl

/-- For `a ≠ 0`, `z ∈ verticalNullcline` iff the first coordinate is fixed by `stepMap a`. -/
theorem mem_verticalNullcline_iff_stepMap_fst {a : ℝ} (ha : a ≠ 0) {z : ℝ × ℝ} :
    z ∈ verticalNullcline ↔ (stepMap a z).1 = z.1 := by
  rw [mem_verticalNullcline_iff, stepMap_fst, fMap_eq_add_mul_phiMap, add_eq_left, mul_eq_zero,
    or_iff_right ha]

/-- For `a ≠ 0`, `z ∈ horizontalNullcline` iff the second coordinate is fixed by `stepMap a`. -/
theorem mem_horizontalNullcline_iff_stepMap_snd {a : ℝ} (ha : a ≠ 0) {z : ℝ × ℝ} :
    z ∈ horizontalNullcline ↔ (stepMap a z).2 = z.2 := by
  rw [mem_horizontalNullcline_iff, stepMap_snd, fMap_eq_add_mul_phiMap, add_eq_left, mul_eq_zero,
    or_iff_right ha]

/-- For `a ≠ 0`, `verticalNullcline ∩ horizontalNullcline` is the fixed-point set of `stepMap a`.
-/
theorem mem_nullclines_inter_iff_isFixedPt {a : ℝ} (ha : a ≠ 0) {z : ℝ × ℝ} :
    z ∈ verticalNullcline ∩ horizontalNullcline ↔ Function.IsFixedPt (stepMap a) z := by
  rw [Set.mem_inter_iff, mem_verticalNullcline_iff_stepMap_fst ha,
    mem_horizontalNullcline_iff_stepMap_snd ha]
  change (stepMap a z).1 = z.1 ∧ (stepMap a z).2 = z.2 ↔ stepMap a z = z
  rw [Prod.ext_iff]

end Nullclines

end Papers.arxiv_2405_06585
