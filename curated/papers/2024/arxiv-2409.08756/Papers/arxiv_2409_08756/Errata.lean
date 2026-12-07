module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bubel, Jochen Schmid, Maximilian
   Carmesin, Volodymyr Kozachynskyi, Erik Esche, Michael Bortz, "Cubature-based uncertainty
   estimation for nonlinear regression models", arXiv:2409.08756 (v1),
   https://arxiv.org/abs/2409.08756. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussianCubature.Basic
public import Papers.arxiv_2409_08756.Models

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Statement Discrepancies and Concrete Counterexamples

Compiling counterexamples on genuine carriers for two typographical discrepancies in the
compiled source of Bubel et al., "Cubature-based uncertainty estimation for nonlinear regression
models" (`arXiv:2409.08756v1`):

1. **Intercept formula for the linearized quadratic least-squares estimator**
   (`appendix.tex`, Lemma 3,
   Eq. `\eqref{eq:ls-estimator-linearized-quadratic-model}`): the displayed formula for
   $\hat{\theta}_0$ carries an extraneous square $(\sum_{i=1}^n x_{i,k} z_i)^2$ copied from the
   nonlinear formula, whereas the actual unique least-squares minimizer is linear in
   $\sum_{i=1}^n x_{i,k} z_i$ (as confirmed by the gradient equation and estimated model formula
   in the same lemma).
2. **Diagonal coordinate denominator in the Lu--Darmofal simplex generator**
   (`text.tex`, Section 2.3.3, Eq. `(36)`): the diagonal case $k = i$ is printed with
   denominator $\sqrt{n(n - i + 1)}$ instead of $\sqrt{n(n - i + 2)}$, which breaks unit norm,
   zero centroid, and fifth-degree Gaussian cubature exactness.

## Main declarations

- `Papers.arxiv_2409_08756.printedLinearizedQuadTheta0`,
  `Papers.arxiv_2409_08756.counterexample_printedLinearizedQuadTheta0_not_minimizer`.
- `Papers.arxiv_2409_08756.printedLuDarmofalVertex`,
  `Papers.arxiv_2409_08756.counterexample_printedLuDarmofalVertex_not_unit_norm`,
  `Papers.arxiv_2409_08756.counterexample_printedLuDarmofalVertex_sum_ne_zero`.

## Source correspondence

- `appendix.tex`, lines 163–168.
- `text.tex`, lines 310–316 (Section 2.3.3).
- Both discrepancies are documented in `README.md#formalization-notes` and refuted here via
  concrete counterexamples; the repaired statements are formalized in
  `PaperLib/NumericalAnalysis/Quadrature/GaussianCubature/LuDarmofal.lean` and
  `Papers/arxiv_2409_08756/LinearizedQuadratic.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder InnerProductSpace

namespace Papers.arxiv_2409_08756

/-! ### 1. Linearized Quadratic Least-Squares Intercept Formula (`appendix.tex`, Lemma 3) -/

/-- The literal intercept expression $\hat{\theta}_0$ printed in `appendix.tex`,
`\eqref{eq:ls-estimator-linearized-quadratic-model}` (with the extraneous exponent $2$ on
$\sum_{i=1}^n x_{i,k} z_i$). -/
def printedLinearizedQuadTheta0 {n dx : ℕ} (α β : Fin dx → ℝ)
    (xDesign : Fin n → Fin dx → ℝ) (θBar : Fin (dx + 1) → ℝ) (z : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, z i -
    ∑ k : Fin dx,
      (β k / (α k * (n : ℝ))) * θBar k.succ * (∑ i : Fin n, xDesign i k * z i) ^ 2

/-- Linearized sum-of-squares objective for `quadModel α β` around `θBar`. -/
def linearizedQuadSse {n dx : ℕ} (α β : Fin dx → ℝ)
    (xDesign : Fin n → Fin dx → ℝ) (θBar : Fin (dx + 1) → ℝ) (y : Fin n → ℝ)
    (θ : Fin (dx + 1) → ℝ) : ℝ :=
  ∑ i : Fin n,
    (y i - (quadModel α β (xDesign i) θBar +
      (θ 0 - θBar 0) +
      ∑ k : Fin dx,
        (α k * xDesign i k + β k * θBar k.succ * xDesign i k ^ 2) *
          (θ k.succ - θBar k.succ))) ^ 2

/-- Concrete counterexample on the 1-dimensional quadratic model (`α = ![1]`, `β = ![1]`),
4-run orthogonal corner design `univariateFactorialDesign = (-1, -1, 1, 1)`, reference
parameter `θBar = ![0, 1]`, and observations `y = ![0, 0, 4, 4]`: here $z = (1/2, 1/2, 9/2, 9/2)$
has $\sum_{i=1}^4 x_{i,1} z_i = 8 \ne 0$, so the printed formula `printedLinearizedQuadTheta0`
yields $\hat{\theta}_0 = -27/2$ and linearized objective value $784 > 0$, whereas the true
unique minimizer $\hat{\theta} = (1/2, 2)$ achieves $0$. -/
theorem counterexample_printedLinearizedQuadTheta0_not_minimizer :
    let α : Fin 1 → ℝ := ![1]
    let β : Fin 1 → ℝ := ![1]
    let θBar : Fin 2 → ℝ := ![0, 1]
    let y : Fin 4 → ℝ := ![0, 0, 4, 4]
    let z : Fin 4 → ℝ := fun i ↦
      y i - (quadModel α β (univariateFactorialDesign i) θBar -
        (θBar 0 + ∑ k : Fin 1,
          (α k * univariateFactorialDesign i k +
            β k * θBar k.succ * univariateFactorialDesign i k ^ 2) * θBar k.succ))
    let θPrinted : Fin 2 → ℝ :=
      ![printedLinearizedQuadTheta0 α β univariateFactorialDesign θBar z,
        (1 / (1 * (4 : ℝ))) * ∑ i : Fin 4, univariateFactorialDesign i 0 * z i]
    let θTrue : Fin 2 → ℝ := ![1 / 2, 2]
    IsOrthogonalCornerDesign univariateFactorialDesign ∧
      linearizedQuadSse α β univariateFactorialDesign θBar y θTrue = 0 ∧
      linearizedQuadSse α β univariateFactorialDesign θBar y θPrinted = 784 := by
  refine ⟨isOrthogonalCornerDesign_univariateFactorialDesign, ?_, ?_⟩
  · norm_num [linearizedQuadSse, quadModel_apply, univariateFactorialDesign_def,
      Fin.sum_univ_four, Fin.sum_univ_one]
  · norm_num [linearizedQuadSse, printedLinearizedQuadTheta0, quadModel_apply,
      univariateFactorialDesign_def, Fin.sum_univ_four, Fin.sum_univ_one]

/-! ### 2. Lu--Darmofal Simplex Generator Diagonal Denominator (`text.tex`, Section 2.3.3) -/

/-- The literal simplex generator coordinate printed in `text.tex` Section 2.3.3 (Eq. `(36)`),
where the diagonal case $k = i$ has denominator $\sqrt{n(n - i + 1)}$ instead of
$\sqrt{n(n - i + 2)}$. -/
def printedLuDarmofalVertex (n : ℕ) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun k : Fin n ↦
    if k.1 < i.1 then
      -√(((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (k.1 : ℝ) + 2) * ((n : ℝ) - (k.1 : ℝ) + 1)))
    else if k.1 = i.1 then
      √(((n : ℝ) + 1) * ((n : ℝ) - (i.1 : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (i.1 : ℝ) + 1)))
    else
      0

/-- Concrete counterexample at $n = 2$, $i = 0$: the printed formula gives
$\|a^{(0)}\|^2 = 3/2 \ne 1$, violating the unit-norm property of the regular simplex. -/
theorem counterexample_printedLuDarmofalVertex_not_unit_norm :
    ‖printedLuDarmofalVertex 2 0‖ ^ 2 = 3 / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [Fin.sum_univ_two, printedLuDarmofalVertex, WithLp.equiv_symm_apply, div_pow]

/-- Concrete counterexample at $n = 2$: the sum of the printed generators has non-zero first
coordinate $\sqrt{3/2} - \sqrt{1/2} \ne 0$, violating the centered simplex property
$\sum_{i=0}^n a^{(i)} = 0$. -/
theorem counterexample_printedLuDarmofalVertex_sum_ne_zero :
    (∑ i : Fin 3, printedLuDarmofalVertex 2 i) 0 ≠ 0 := by
  simp only [Fin.sum_univ_three, PiLp.add_apply, printedLuDarmofalVertex,
    WithLp.equiv_symm_apply]
  norm_num
  intro h
  have hsq1 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq8 : √8 ^ 2 = (8 : ℝ) := Real.sq_sqrt (by norm_num)
  have heq : √3 / √2 = 2 * (√8)⁻¹ := by linarith
  have hsq : (√3 / √2) ^ 2 = (2 * (√8)⁻¹) ^ 2 := congrArg (· ^ 2) heq
  rw [div_pow, mul_pow, inv_pow, hsq1, hsq2, hsq8] at hsq
  norm_num at hsq

end Papers.arxiv_2409_08756

end
