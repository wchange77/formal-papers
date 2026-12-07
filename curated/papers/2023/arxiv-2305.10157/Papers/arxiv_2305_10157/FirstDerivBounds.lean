module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Eiras, Adel Bibi, Rudy Bunel,
   Krishnamurthy Dj Dvijotham, Philip Torr, M. Pawan Kumar, "Efficient Error Certification for
   Physics-Informed Neural Networks", arXiv:2305.10157 (v1), https://arxiv.org/abs/2305.10157.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10157.HybridBackprop
public import Papers.arxiv_2305_10157.PartialDerivatives

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Theorem 1 and Lemma B.1: Hybrid `∂`-CROWN First-Derivative Bounds (`arXiv:2305.10157v1`)

This module formalizes **Theorem 1** (`\label{thm:first_derivative_bounds}`, Section 4.1
`main.tex:402-406`, Appendix B.3 `main.tex:889-1135`), and **Lemma B.1**
(`\label{lem:closed_form_bounds}`, Appendix B.5 `main.tex:1387-1405`) under standard Lean axioms,
building on the general hybrid back-substitution engine in `HybridBackprop`:

1. **Layerwise Jacobian linear and box bounds (Eqs. 6–7, `main.tex:946-964`)**:
   `jacIota0`–`jacIota3`, `jacLambda0`–`jacLambda3`, `layerJacobianBound`,
   `layerJacobianBound_sound`, `layerJacobianBox`, and `layerJacobianBox_sound`.
2. **Theorem 1 (`thm:first_derivative_bounds`, Eqs. 5 & 8, `main.tex:921-1135`)**:
   McCormick layer step coefficients `firstDerivAlpha0`–`firstDerivAlpha4` and
   `firstDerivBeta0`–`firstDerivBeta4`, `firstDerivLayerStepAt`, `firstDerivHiddenBox`,
   `firstDerivHiddenBound`, `firstDerivBound`, `firstDerivBound_sound`,
   `partialDeriv_realize_bounds`, and `firstDerivBound_eq_coordSum`.
3. **Lemma B.1 (`lem:closed_form_bounds`, `main.tex:1387-1405`) and non-vacuity witness**:
   `firstDerivGlobalBox`, `firstDerivGlobalBox_sound`, explicit `κ^L`/`κ^U` formulas
   (`firstDerivGlobalBox_lo_coordSum`, `firstDerivGlobalBox_hi_coordSum`), and
   `exists_firstDerivBound_tanh_witness` on a concrete `2 → 2 → 1` `Real.tanh` network.

## Source notes

In Appendix B.3 (`main.tex:979`), the paper prints `+ \alpha^{(k)}_{2, j, n}` in the formula for
`\beta^{(k)}_{4, j, n}`; the mathematically sound lower McCormick offset is
`+ \beta^{(k)}_{2, j, n}`, implemented in `firstDerivBeta4`. Additionally, `main.tex:996-997`
prints `1 / d_{L-2}` instead of `1 / d_{L-3}` in the two-layer expansion (whereas the general
recurrences at `main.tex:1021, 1049, 1093, 1121` use `1 / d_{k-2}`, matching `1 / dPrev` in
`HybridCoordBound.stepBackwardAvg`), and minor index slips (`y^{(k-1)}` at `main.tex:940`, swapped
`L`/`U` prose at `957`, upper limit `d_{L-1}` at `990`, and `k = L` instead of `L - 1` at
`1016, 1020, 1024, 1044, 1048, 1052`) are resolved in this module.
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis
open scoped Matrix

noncomputable section

/-! ### Layerwise Jacobian Linear and Box Bounds (Eqs. 6–7, Appendix B.3) -/

section LayerJacobianBounds

section JacobianDefs
variable (Φ : ANN) {σ σ' : ℝ → ℝ} {C : Set (Fin Φ.inDim → ℝ)}
  (P : PreActivationBounds Φ σ C)
  (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
    LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))

/-- Intermediate pre-activation slope `ι^{(k)}_{0, j, n}` in the upper Jacobian bound
(Eq. 6, `main.tex:946`). -/
def jacIota0 (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) : ℝ :=
  (rel1 k j).upper.slope * NumericalAnalysis.posPart ((Φ.layerAt k).weight j n) +
    (rel1 k j).lower.slope * NumericalAnalysis.negPart ((Φ.layerAt k).weight j n)

/-- Intermediate pre-activation intercept `ι^{(k)}_{1, j, n}` in the upper Jacobian bound
(Eq. 6, `main.tex:946`). -/
def jacIota1 (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) : ℝ :=
  (rel1 k j).upper.intercept * NumericalAnalysis.posPart ((Φ.layerAt k).weight j n) +
    (rel1 k j).lower.intercept * NumericalAnalysis.negPart ((Φ.layerAt k).weight j n)

/-- Intermediate pre-activation slope `λ^{(k)}_{0, j, n}` in the lower Jacobian bound
(Eq. 6, `main.tex:947`). -/
def jacLambda0 (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) : ℝ :=
  (rel1 k j).lower.slope * NumericalAnalysis.posPart ((Φ.layerAt k).weight j n) +
    (rel1 k j).upper.slope * NumericalAnalysis.negPart ((Φ.layerAt k).weight j n)

/-- Intermediate pre-activation intercept `λ^{(k)}_{1, j, n}` in the lower Jacobian bound
(Eq. 6, `main.tex:947`). -/
def jacLambda1 (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) : ℝ :=
  (rel1 k j).lower.intercept * NumericalAnalysis.posPart ((Φ.layerAt k).weight j n) +
    (rel1 k j).upper.intercept * NumericalAnalysis.negPart ((Φ.layerAt k).weight j n)

/-- Input-substituted upper Jacobian slope `ι^{(k)}_{2, j, n}` (Eq. 7, `main.tex:961`). -/
def jacIota2 (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) : Fin Φ.inDim → ℝ :=
  NumericalAnalysis.posPart (jacIota0 Φ P rel1 k j n) • (P.linBounds k).matU j +
    NumericalAnalysis.negPart (jacIota0 Φ P rel1 k j n) • (P.linBounds k).matL j

/-- Input-substituted upper Jacobian bias `ι^{(k)}_{3, j, n}` (Eq. 7, `main.tex:961`). -/
def jacIota3 (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) : ℝ :=
  NumericalAnalysis.posPart (jacIota0 Φ P rel1 k j n) * (P.linBounds k).biasU j +
    NumericalAnalysis.negPart (jacIota0 Φ P rel1 k j n) * (P.linBounds k).biasL j +
    jacIota1 Φ P rel1 k j n

/-- Input-substituted lower Jacobian slope `λ^{(k)}_{2, j, n}` (Eq. 7, `main.tex:962`). -/
def jacLambda2 (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) : Fin Φ.inDim → ℝ :=
  NumericalAnalysis.posPart (jacLambda0 Φ P rel1 k j n) • (P.linBounds k).matL j +
    NumericalAnalysis.negPart (jacLambda0 Φ P rel1 k j n) • (P.linBounds k).matU j

/-- Input-substituted lower Jacobian bias `λ^{(k)}_{3, j, n}` (Eq. 7, `main.tex:962`). -/
def jacLambda3 (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) : ℝ :=
  NumericalAnalysis.posPart (jacLambda0 Φ P rel1 k j n) * (P.linBounds k).biasL j +
    NumericalAnalysis.negPart (jacLambda0 Φ P rel1 k j n) * (P.linBounds k).biasU j +
    jacLambda1 Φ P rel1 k j n

theorem jacIota0_def (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    jacIota0 Φ P rel1 k j n =
      (rel1 k j).upper.slope * NumericalAnalysis.posPart ((Φ.layerAt k).weight j n) +
        (rel1 k j).lower.slope * NumericalAnalysis.negPart ((Φ.layerAt k).weight j n) := by rfl

theorem jacIota1_def (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    jacIota1 Φ P rel1 k j n =
      (rel1 k j).upper.intercept * NumericalAnalysis.posPart ((Φ.layerAt k).weight j n) +
        (rel1 k j).lower.intercept * NumericalAnalysis.negPart ((Φ.layerAt k).weight j n) := by
  rfl

theorem jacLambda0_def (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    jacLambda0 Φ P rel1 k j n =
      (rel1 k j).lower.slope * NumericalAnalysis.posPart ((Φ.layerAt k).weight j n) +
        (rel1 k j).upper.slope * NumericalAnalysis.negPart ((Φ.layerAt k).weight j n) := by rfl

theorem jacLambda1_def (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    jacLambda1 Φ P rel1 k j n =
      (rel1 k j).lower.intercept * NumericalAnalysis.posPart ((Φ.layerAt k).weight j n) +
        (rel1 k j).upper.intercept * NumericalAnalysis.negPart ((Φ.layerAt k).weight j n) := by
  rfl

theorem jacIota2_def (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    jacIota2 Φ P rel1 k j n =
      NumericalAnalysis.posPart (jacIota0 Φ P rel1 k j n) • (P.linBounds k).matU j +
        NumericalAnalysis.negPart (jacIota0 Φ P rel1 k j n) • (P.linBounds k).matL j := by rfl

theorem jacIota3_def (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    jacIota3 Φ P rel1 k j n =
      NumericalAnalysis.posPart (jacIota0 Φ P rel1 k j n) * (P.linBounds k).biasU j +
        NumericalAnalysis.negPart (jacIota0 Φ P rel1 k j n) * (P.linBounds k).biasL j +
        jacIota1 Φ P rel1 k j n := by rfl

theorem jacLambda2_def (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    jacLambda2 Φ P rel1 k j n =
      NumericalAnalysis.posPart (jacLambda0 Φ P rel1 k j n) • (P.linBounds k).matL j +
        NumericalAnalysis.negPart (jacLambda0 Φ P rel1 k j n) • (P.linBounds k).matU j := by rfl

theorem jacLambda3_def (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    jacLambda3 Φ P rel1 k j n =
      NumericalAnalysis.posPart (jacLambda0 Φ P rel1 k j n) * (P.linBounds k).biasL j +
        NumericalAnalysis.negPart (jacLambda0 Φ P rel1 k j n) * (P.linBounds k).biasU j +
        jacLambda1 Φ P rel1 k j n := by rfl

/-- Affine bounds in `x` on row `j` of `layerJacobian Φ σ σ' k x` (Eqs. 6–7,
`main.tex:946-964`). -/
def layerJacobianBound (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) :
    AffineVecBound (Φ.dimAt k) Φ.inDim where
  matL := Matrix.of fun n ↦ jacLambda2 Φ P rel1 k j n
  matU := Matrix.of fun n ↦ jacIota2 Φ P rel1 k j n
  biasL := fun n ↦ jacLambda3 Φ P rel1 k j n
  biasU := fun n ↦ jacIota3 Φ P rel1 k j n

@[simp, grind =] lemma layerJacobianBound_matL (k : ℕ) (j : Fin (Φ.dimAt (k + 1)))
    (n : Fin (Φ.dimAt k)) :
    (layerJacobianBound Φ P rel1 k j).matL n = jacLambda2 Φ P rel1 k j n := by rfl
@[simp, grind =] lemma layerJacobianBound_matU (k : ℕ) (j : Fin (Φ.dimAt (k + 1)))
    (n : Fin (Φ.dimAt k)) :
    (layerJacobianBound Φ P rel1 k j).matU n = jacIota2 Φ P rel1 k j n := by rfl
@[simp, grind =] lemma layerJacobianBound_biasL (k : ℕ) (j : Fin (Φ.dimAt (k + 1)))
    (n : Fin (Φ.dimAt k)) :
    (layerJacobianBound Φ P rel1 k j).biasL n = jacLambda3 Φ P rel1 k j n := by rfl
@[simp, grind =] lemma layerJacobianBound_biasU (k : ℕ) (j : Fin (Φ.dimAt (k + 1)))
    (n : Fin (Φ.dimAt k)) :
    (layerJacobianBound Φ P rel1 k j).biasU n = jacIota3 Φ P rel1 k j n := by rfl

/-- Soundness of `layerJacobianBound` for row `j` of `layerJacobian Φ σ σ' k` over `C`
(`main.tex:943-964`). -/
theorem layerJacobianBound_sound (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) :
    (layerJacobianBound Φ P rel1 k j).IsSoundOn
      (fun x n ↦ layerJacobian Φ σ σ' k x j n) C := by
  intro x hx n
  have hbox := P.box_sound k x hx j
  have hL_act := (rel1 k j).lower_le _ hbox
  have hU_act := (rel1 k j).le_upper _ hbox
  rw [AffineFun.eval_def] at hL_act hU_act
  have hW_lo := le_mul_of_bounds (a := (Φ.layerAt k).weight j n) hL_act hU_act
  have hW_hi := mul_le_of_bounds (a := (Φ.layerAt k).weight j n) hL_act hU_act
  have hpre := P.lin_sound k x hx j
  rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply] at hpre
  have hiota_hi := mul_le_of_bounds (a := jacIota0 Φ P rel1 k j n) hpre.1 hpre.2
  have hlam_lo := le_mul_of_bounds (a := jacLambda0 Φ P rel1 k j n) hpre.1 hpre.2
  dsimp only
  rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply,
    layerJacobianBound_matL, layerJacobianBound_matU, layerJacobianBound_biasL,
    layerJacobianBound_biasU, layerJacobian_apply]
  simp only [jacIota2, jacIota3, jacLambda2, jacLambda3, jacIota0, jacIota1, jacLambda0,
    jacLambda1, add_dotProduct, smul_dotProduct, smul_eq_mul] at hiota_hi hlam_lo ⊢
  constructor <;> linarith

end JacobianDefs

/-- Concretized constant scalar box bounds on row `j` of `layerJacobian Φ σ σ' k` over `B`. -/
def layerJacobianBox (Φ : ANN) {σ σ' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) : IntervalBox (Φ.dimAt k) :=
  (layerJacobianBound Φ P rel1 k j).concretize B

theorem layerJacobianBox_def (Φ : ANN) {σ σ' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) :
    layerJacobianBox Φ B P rel1 k j =
      (layerJacobianBound Φ P rel1 k j).concretize B := by rfl

/-- Soundness of `layerJacobianBox` for row `j` of `layerJacobian Φ σ σ' k` on `B`. -/
theorem layerJacobianBox_sound (Φ : ANN) {σ σ' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (j : Fin (Φ.dimAt (k + 1))) {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    (layerJacobianBox Φ B P rel1 k j).mem (fun n ↦ layerJacobian Φ σ σ' k x j n) :=
  (layerJacobianBound Φ P rel1 k j).mem_concretize B x hx
    (layerJacobianBound_sound Φ P rel1 k j)

end LayerJacobianBounds

/-! ### Theorem 1: Hybrid Backprop Bounds on `∂_{x_i} u_θ` (Appendix B.3) -/

section FirstDerivativeBounds

/-- McCormick upper coefficient `α^{(k)}_{0, j, n}` on `∂_{x_i} z^{(k-1)}_n`
(Eq. 5, `main.tex:927`). -/
def firstDerivAlpha0 (zL zU jL jU η : ℝ) : ℝ := mcUpperA zL zU jL jU (1 - η)
/-- McCormick upper coefficient `α^{(k)}_{1, j, n}` on `∂_{z^{(k-1)}} z^{(k)}_{j, n}`
(Eq. 5, `main.tex:928`). -/
def firstDerivAlpha1 (zL zU jL jU η : ℝ) : ℝ := mcUpperB zL zU jL jU (1 - η)
/-- McCormick upper constant `α^{(k)}_{2, j, n}` (Eq. 5, `main.tex:929`). -/
def firstDerivAlpha2 (zL zU jL jU η : ℝ) : ℝ := mcUpperC zL zU jL jU (1 - η)
/-- McCormick lower coefficient `β^{(k)}_{0, j, n}` on `∂_{x_i} z^{(k-1)}_n`
(Eq. 5, `main.tex:930`). -/
def firstDerivBeta0 (zL zU jL jU ζ : ℝ) : ℝ := mcLowerA zL zU jL jU (1 - ζ)
/-- McCormick lower coefficient `β^{(k)}_{1, j, n}` on `∂_{z^{(k-1)}} z^{(k)}_{j, n}`
(Eq. 5, `main.tex:931`). -/
def firstDerivBeta1 (zL zU jL jU ζ : ℝ) : ℝ := mcLowerB zL zU jL jU (1 - ζ)
/-- McCormick lower constant `β^{(k)}_{2, j, n}` (Eq. 5, `main.tex:932`). -/
def firstDerivBeta2 (zL zU jL jU ζ : ℝ) : ℝ := mcLowerC zL zU jL jU (1 - ζ)

theorem firstDerivAlpha0_eq (zL zU jL jU η : ℝ) :
    firstDerivAlpha0 zL zU jL jU η = η * jU + (1 - η) * jL := by
  rw [firstDerivAlpha0, mcUpperA_def]; ring
theorem firstDerivAlpha1_eq (zL zU jL jU η : ℝ) :
    firstDerivAlpha1 zL zU jL jU η = η * zL + (1 - η) * zU := by
  rw [firstDerivAlpha1, mcUpperB_def]; ring
theorem firstDerivAlpha2_eq (zL zU jL jU η : ℝ) :
    firstDerivAlpha2 zL zU jL jU η = -η * jU * zL - (1 - η) * jL * zU := by
  rw [firstDerivAlpha2, mcUpperC_def]; ring
theorem firstDerivBeta0_eq (zL zU jL jU ζ : ℝ) :
    firstDerivBeta0 zL zU jL jU ζ = ζ * jL + (1 - ζ) * jU := by
  rw [firstDerivBeta0, mcLowerA_def]; ring
theorem firstDerivBeta1_eq (zL zU jL jU ζ : ℝ) :
    firstDerivBeta1 zL zU jL jU ζ = ζ * zL + (1 - ζ) * zU := by
  rw [firstDerivBeta1, mcLowerB_def]; ring
theorem firstDerivBeta2_eq (zL zU jL jU ζ : ℝ) :
    firstDerivBeta2 zL zU jL jU ζ = -ζ * jL * zL - (1 - ζ) * jU * zU := by
  rw [firstDerivBeta2, mcLowerC_def]; ring

/-- Input-substituted upper coefficient vector `α^{(k)}_{3, j, n}` (Eq. 8, `main.tex:976`). -/
def firstDerivAlpha3 {dX : ℕ} (zL zU jL jU η : ℝ) (jacMatL jacMatU : Fin dX → ℝ) :
    Fin dX → ℝ :=
  NumericalAnalysis.posPart (firstDerivAlpha1 zL zU jL jU η) • jacMatU +
    NumericalAnalysis.negPart (firstDerivAlpha1 zL zU jL jU η) • jacMatL

/-- Input-substituted upper bias `α^{(k)}_{4, j, n}` (Eq. 8, `main.tex:977`). -/
def firstDerivAlpha4 (zL zU jL jU η jacBiasL jacBiasU : ℝ) : ℝ :=
  NumericalAnalysis.posPart (firstDerivAlpha1 zL zU jL jU η) * jacBiasU +
    NumericalAnalysis.negPart (firstDerivAlpha1 zL zU jL jU η) * jacBiasL +
    firstDerivAlpha2 zL zU jL jU η

/-- Input-substituted lower coefficient vector `β^{(k)}_{3, j, n}` (Eq. 8, `main.tex:978`). -/
def firstDerivBeta3 {dX : ℕ} (zL zU jL jU ζ : ℝ) (jacMatL jacMatU : Fin dX → ℝ) :
    Fin dX → ℝ :=
  NumericalAnalysis.posPart (firstDerivBeta1 zL zU jL jU ζ) • jacMatL +
    NumericalAnalysis.negPart (firstDerivBeta1 zL zU jL jU ζ) • jacMatU

/-- Input-substituted lower bias `β^{(k)}_{4, j, n}` (repaired Eq. 8, `main.tex:979`, using
`β^{(k)}_{2, j, n}` in place of the source typo `α^{(k)}_{2, j, n}`). -/
def firstDerivBeta4 (zL zU jL jU ζ jacBiasL jacBiasU : ℝ) : ℝ :=
  NumericalAnalysis.posPart (firstDerivBeta1 zL zU jL jU ζ) * jacBiasL +
    NumericalAnalysis.negPart (firstDerivBeta1 zL zU jL jU ζ) * jacBiasU +
    firstDerivBeta2 zL zU jL jU ζ

theorem firstDerivAlpha3_def {dX : ℕ} (zL zU jL jU η : ℝ)
    (jacMatL jacMatU : Fin dX → ℝ) :
    firstDerivAlpha3 zL zU jL jU η jacMatL jacMatU =
      NumericalAnalysis.posPart (firstDerivAlpha1 zL zU jL jU η) • jacMatU +
        NumericalAnalysis.negPart (firstDerivAlpha1 zL zU jL jU η) • jacMatL := by rfl

theorem firstDerivAlpha4_def (zL zU jL jU η jacBiasL jacBiasU : ℝ) :
    firstDerivAlpha4 zL zU jL jU η jacBiasL jacBiasU =
      NumericalAnalysis.posPart (firstDerivAlpha1 zL zU jL jU η) * jacBiasU +
        NumericalAnalysis.negPart (firstDerivAlpha1 zL zU jL jU η) * jacBiasL +
        firstDerivAlpha2 zL zU jL jU η := by rfl

theorem firstDerivBeta3_def {dX : ℕ} (zL zU jL jU ζ : ℝ)
    (jacMatL jacMatU : Fin dX → ℝ) :
    firstDerivBeta3 zL zU jL jU ζ jacMatL jacMatU =
      NumericalAnalysis.posPart (firstDerivBeta1 zL zU jL jU ζ) • jacMatL +
        NumericalAnalysis.negPart (firstDerivBeta1 zL zU jL jU ζ) • jacMatU := by rfl

theorem firstDerivBeta4_def (zL zU jL jU ζ jacBiasL jacBiasU : ℝ) :
    firstDerivBeta4 zL zU jL jU ζ jacBiasL jacBiasU =
      NumericalAnalysis.posPart (firstDerivBeta1 zL zU jL jU ζ) * jacBiasL +
        NumericalAnalysis.negPart (firstDerivBeta1 zL zU jL jU ζ) * jacBiasU +
        firstDerivBeta2 zL zU jL jU ζ := by rfl

/-- Construct the `HybridLayerStep` at stage `k` for bounding `∂_{x_i} z^{(k+1)}` from a box
bound `zBox` on `∂_{x_i} z^{(k)}` (`main.tex:967-980`). -/
def firstDerivLayerStepAt (Φ : ANN) {σ σ' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (ηk ζk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (zBox : IntervalBox (Φ.dimAt k)) :
    HybridLayerStep (Φ.dimAt k) (Φ.dimAt (k + 1)) Φ.inDim where
  beta0 := Matrix.of fun j n ↦
    firstDerivBeta0 (zBox.lo n) (zBox.hi n)
      ((layerJacobianBox Φ B P rel1 k j).lo n)
      ((layerJacobianBox Φ B P rel1 k j).hi n) (ζk j n)
  alpha0 := Matrix.of fun j n ↦
    firstDerivAlpha0 (zBox.lo n) (zBox.hi n)
      ((layerJacobianBox Φ B P rel1 k j).lo n)
      ((layerJacobianBox Φ B P rel1 k j).hi n) (ηk j n)
  beta3 := fun j n ↦
    firstDerivBeta3 (zBox.lo n) (zBox.hi n)
      ((layerJacobianBox Φ B P rel1 k j).lo n)
      ((layerJacobianBox Φ B P rel1 k j).hi n) (ζk j n)
      ((layerJacobianBound Φ P rel1 k j).matL n)
      ((layerJacobianBound Φ P rel1 k j).matU n)
  alpha3 := fun j n ↦
    firstDerivAlpha3 (zBox.lo n) (zBox.hi n)
      ((layerJacobianBox Φ B P rel1 k j).lo n)
      ((layerJacobianBox Φ B P rel1 k j).hi n) (ηk j n)
      ((layerJacobianBound Φ P rel1 k j).matL n)
      ((layerJacobianBound Φ P rel1 k j).matU n)
  beta4 := fun j n ↦
    firstDerivBeta4 (zBox.lo n) (zBox.hi n)
      ((layerJacobianBox Φ B P rel1 k j).lo n)
      ((layerJacobianBox Φ B P rel1 k j).hi n) (ζk j n)
      ((layerJacobianBound Φ P rel1 k j).biasL n)
      ((layerJacobianBound Φ P rel1 k j).biasU n)
  alpha4 := fun j n ↦
    firstDerivAlpha4 (zBox.lo n) (zBox.hi n)
      ((layerJacobianBox Φ B P rel1 k j).lo n)
      ((layerJacobianBox Φ B P rel1 k j).hi n) (ηk j n)
      ((layerJacobianBound Φ P rel1 k j).biasL n)
      ((layerJacobianBound Φ P rel1 k j).biasU n)

theorem firstDerivLayerStepAt_beta0 (Φ : ANN) {σ σ' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (ηk ζk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (zBox : IntervalBox (Φ.dimAt k))
    (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    (firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).beta0 j n =
      firstDerivBeta0 (zBox.lo n) (zBox.hi n)
        ((layerJacobianBox Φ B P rel1 k j).lo n)
        ((layerJacobianBox Φ B P rel1 k j).hi n) (ζk j n) := by rfl

theorem firstDerivLayerStepAt_alpha0 (Φ : ANN) {σ σ' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (ηk ζk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (zBox : IntervalBox (Φ.dimAt k))
    (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    (firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).alpha0 j n =
      firstDerivAlpha0 (zBox.lo n) (zBox.hi n)
        ((layerJacobianBox Φ B P rel1 k j).lo n)
        ((layerJacobianBox Φ B P rel1 k j).hi n) (ηk j n) := by rfl

theorem firstDerivLayerStepAt_beta3 (Φ : ANN) {σ σ' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (ηk ζk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (zBox : IntervalBox (Φ.dimAt k))
    (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    (firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).beta3 j n =
      firstDerivBeta3 (zBox.lo n) (zBox.hi n)
        ((layerJacobianBox Φ B P rel1 k j).lo n)
        ((layerJacobianBox Φ B P rel1 k j).hi n) (ζk j n)
        ((layerJacobianBound Φ P rel1 k j).matL n)
        ((layerJacobianBound Φ P rel1 k j).matU n) := by rfl

theorem firstDerivLayerStepAt_alpha3 (Φ : ANN) {σ σ' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (ηk ζk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (zBox : IntervalBox (Φ.dimAt k))
    (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    (firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).alpha3 j n =
      firstDerivAlpha3 (zBox.lo n) (zBox.hi n)
        ((layerJacobianBox Φ B P rel1 k j).lo n)
        ((layerJacobianBox Φ B P rel1 k j).hi n) (ηk j n)
        ((layerJacobianBound Φ P rel1 k j).matL n)
        ((layerJacobianBound Φ P rel1 k j).matU n) := by rfl

theorem firstDerivLayerStepAt_beta4 (Φ : ANN) {σ σ' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (ηk ζk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (zBox : IntervalBox (Φ.dimAt k))
    (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    (firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).beta4 j n =
      firstDerivBeta4 (zBox.lo n) (zBox.hi n)
        ((layerJacobianBox Φ B P rel1 k j).lo n)
        ((layerJacobianBox Φ B P rel1 k j).hi n) (ζk j n)
        ((layerJacobianBound Φ P rel1 k j).biasL n)
        ((layerJacobianBound Φ P rel1 k j).biasU n) := by rfl

theorem firstDerivLayerStepAt_alpha4 (Φ : ANN) {σ σ' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (ηk ζk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (zBox : IntervalBox (Φ.dimAt k))
    (j : Fin (Φ.dimAt (k + 1))) (n : Fin (Φ.dimAt k)) :
    (firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).alpha4 j n =
      firstDerivAlpha4 (zBox.lo n) (zBox.hi n)
        ((layerJacobianBox Φ B P rel1 k j).lo n)
        ((layerJacobianBox Φ B P rel1 k j).hi n) (ηk j n)
        ((layerJacobianBound Φ P rel1 k j).biasL n)
        ((layerJacobianBound Φ P rel1 k j).biasU n) := by rfl

/-- Soundness of `firstDerivLayerStepAt` at stage `k` (`k + 1 < Φ.length`) whenever `zBox`
encloses `firstDerivPost Φ σ σ' i k x` and `ηk, ζk ∈ [0, 1]`. -/
theorem firstDerivLayerStepAt_sound (Φ : ANN) {σ σ' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (k : ℕ) (hk : k + 1 < Φ.length)
    (ηk ζk : Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (hη : ∀ j n, ηk j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ j n, ζk j n ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim) (zBox : IntervalBox (Φ.dimAt k))
    {x : Fin Φ.inDim → ℝ} (hx : B.mem x)
    (hz : zBox.mem (firstDerivPost Φ σ σ' i k x)) :
    (firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).IsSoundAt
      (firstDerivPost Φ σ σ' i k x) x (firstDerivPost Φ σ σ' i (k + 1) x) := by
  rw [HybridLayerStep.isSoundAt_def]
  intro j
  rw [firstDerivPost_succ_eq_layerJacobian Φ σ σ' i hk x]
  change (firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).lowerEval
      (firstDerivPost Φ σ σ' i k x) x j ≤
      (layerJacobian Φ σ σ' k x j) ⬝ᵥ (firstDerivPost Φ σ σ' i k x) ∧
    (layerJacobian Φ σ σ' k x j) ⬝ᵥ (firstDerivPost Φ σ σ' i k x) ≤
      (firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).upperEval
        (firstDerivPost Φ σ σ' i k x) x j
  rw [HybridLayerStep.lowerEval_apply, HybridLayerStep.upperEval_apply, dotProduct]
  have hjacBox := layerJacobianBox_sound Φ B P rel1 k j hx
  have hjacLin := layerJacobianBound_sound Φ P rel1 k j x hx
  have hterm : ∀ n : Fin (Φ.dimAt k),
      ((firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).beta0 j n *
          firstDerivPost Φ σ σ' i k x n +
        (firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).beta3 j n ⬝ᵥ x +
        (firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).beta4 j n ≤
          layerJacobian Φ σ σ' k x j n * firstDerivPost Φ σ σ' i k x n) ∧
      (layerJacobian Φ σ σ' k x j n * firstDerivPost Φ σ σ' i k x n ≤
        (firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).alpha0 j n *
          firstDerivPost Φ σ σ' i k x n +
        (firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).alpha3 j n ⬝ᵥ x +
        (firstDerivLayerStepAt Φ B P rel1 k ηk ζk zBox).alpha4 j n) := by
    intro n
    obtain ⟨hzL, hzU⟩ := hz n
    obtain ⟨hjL, hjU⟩ := hjacBox n
    obtain ⟨hlinL, hlinU⟩ := hjacLin n
    rw [AffineVecBound.lowerEval_apply] at hlinL
    rw [AffineVecBound.upperEval_apply] at hlinU
    have hη' : 0 ≤ 1 - ηk j n ∧ 1 - ηk j n ≤ 1 :=
      ⟨sub_nonneg.mpr (hη j n).2, sub_le_self 1 (hη j n).1⟩
    have hζ' : 0 ≤ 1 - ζk j n ∧ 1 - ζk j n ≤ 1 :=
      ⟨sub_nonneg.mpr (hζ j n).2, sub_le_self 1 (hζ j n).1⟩
    have hmcU := mul_le_mcUpper hzL hzU hjL hjU hη'.1 hη'.2
    have hmcL := mcLower_le_mul hzL hzU hjL hjU hζ'.1 hζ'.2
    have hsubU := mul_le_of_bounds
      (a := firstDerivAlpha1 (zBox.lo n) (zBox.hi n)
        ((layerJacobianBox Φ B P rel1 k j).lo n)
        ((layerJacobianBox Φ B P rel1 k j).hi n) (ηk j n)) hlinL hlinU
    have hsubL := le_mul_of_bounds
      (a := firstDerivBeta1 (zBox.lo n) (zBox.hi n)
        ((layerJacobianBox Φ B P rel1 k j).lo n)
        ((layerJacobianBox Φ B P rel1 k j).hi n) (ζk j n)) hlinL hlinU
    dsimp [firstDerivLayerStepAt, firstDerivBeta0, firstDerivBeta1, firstDerivBeta2,
      firstDerivBeta3, firstDerivBeta4, firstDerivAlpha0, firstDerivAlpha1, firstDerivAlpha2,
      firstDerivAlpha3, firstDerivAlpha4] at hsubU hsubL ⊢
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    constructor <;> linarith
  exact ⟨Finset.sum_le_sum fun n _ ↦ (hterm n).1,
    Finset.sum_le_sum fun n _ ↦ (hterm n).2⟩

private lemma firstDerivPost_zero_cast (Φ : ANN) (σ σ' : ℝ → ℝ) (i : Fin Φ.inDim)
    (x : Fin Φ.inDim → ℝ) :
    firstDerivPost Φ σ σ' i 0 x = Pi.single (i.cast Φ.dimAt_zero.symm) (1 : ℝ) := by
  obtain ⟨m, n, c⟩ := Φ
  rw [firstDerivPost_zero]
  cases c <;> rfl

section FirstDerivPipeline
variable (Φ : ANN) {σ σ' : ℝ → ℝ}
  (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
  (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
    LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
  (η ζ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)

/-- Stage-by-stage constant box bounds on `∂_{x_i} z^{(k)}` computed recursively by hybrid
back-substitution (`\partial_{x_i} z^{(k), L/U}`, `main.tex:983-1064`). -/
def firstDerivHiddenBox (i : Fin Φ.inDim) : (k : ℕ) → IntervalBox (Φ.dimAt k)
  | 0 =>
    let e : Fin (Φ.dimAt 0) → ℝ := Pi.single (i.cast Φ.dimAt_zero.symm) 1
    ⟨e, e, fun _ ↦ le_rfl⟩
  | k + 1 =>
    let stepsFin : (j : ℕ) → j < k + 1 →
        HybridLayerStep (Φ.dimAt j) (Φ.dimAt (j + 1)) Φ.inDim :=
      fun j _ ↦
        firstDerivLayerStepAt Φ B P rel1 j (η j) (ζ j)
          (firstDerivHiddenBox i j)
    let hb := hybridBackpropFin Φ.dimAt (k + 1) stepsFin (HybridLinearBound.ofReadout 1)
    (hb.toAffineVecBound (Pi.single (i.cast Φ.dimAt_zero.symm) 1)).concretize B

/-- Stage-`k` `HybridLayerStep` for `∂_{x_i} z^{(k)}` fed by `firstDerivHiddenBox`. -/
def firstDerivLayerStep (i : Fin Φ.inDim) (k : ℕ) :
    HybridLayerStep (Φ.dimAt k) (Φ.dimAt (k + 1)) Φ.inDim :=
  firstDerivLayerStepAt Φ B P rel1 k (η k) (ζ k) (firstDerivHiddenBox Φ B P rel1 η ζ i k)

/-- Affine lower and upper bounds in `x` on the stage-`k` post-activation derivative
`∂_{x_i} z^{(k)}` (`main.tex:983-1064`). -/
def firstDerivHiddenBound (i : Fin Φ.inDim) (k : ℕ) :
    AffineVecBound (Φ.dimAt k) Φ.inDim :=
  (hybridBackprop Φ.dimAt (firstDerivLayerStep Φ B P rel1 η ζ i) k
    (HybridLinearBound.ofReadout 1)).toAffineVecBound
      (Pi.single (i.cast Φ.dimAt_zero.symm) 1)

theorem firstDerivHiddenBox_zero_lo (i : Fin Φ.inDim) :
    (firstDerivHiddenBox Φ B P rel1 η ζ i 0).lo =
      Pi.single (i.cast Φ.dimAt_zero.symm) (1 : ℝ) := by
  rw [firstDerivHiddenBox]

theorem firstDerivHiddenBox_zero_hi (i : Fin Φ.inDim) :
    (firstDerivHiddenBox Φ B P rel1 η ζ i 0).hi =
      Pi.single (i.cast Φ.dimAt_zero.symm) (1 : ℝ) := by
  rw [firstDerivHiddenBox]

theorem firstDerivLayerStep_def (i : Fin Φ.inDim) (k : ℕ) :
    firstDerivLayerStep Φ B P rel1 η ζ i k =
      firstDerivLayerStepAt Φ B P rel1 k (η k) (ζ k)
        (firstDerivHiddenBox Φ B P rel1 η ζ i k) := by rfl

theorem firstDerivHiddenBound_def (i : Fin Φ.inDim) (k : ℕ) :
    firstDerivHiddenBound Φ B P rel1 η ζ i k =
      (hybridBackprop Φ.dimAt (firstDerivLayerStep Φ B P rel1 η ζ i) k
        (HybridLinearBound.ofReadout 1)).toAffineVecBound
          (Pi.single (i.cast Φ.dimAt_zero.symm) 1) := by rfl

theorem firstDerivHiddenBound_zero_matL (i : Fin Φ.inDim) :
    (firstDerivHiddenBound Φ B P rel1 η ζ i 0).matL = 0 := by
  simp [firstDerivHiddenBound_def]

theorem firstDerivHiddenBound_zero_matU (i : Fin Φ.inDim) :
    (firstDerivHiddenBound Φ B P rel1 η ζ i 0).matU = 0 := by
  simp [firstDerivHiddenBound_def]

theorem firstDerivHiddenBound_zero_biasL (i : Fin Φ.inDim) :
    (firstDerivHiddenBound Φ B P rel1 η ζ i 0).biasL =
      Pi.single (i.cast Φ.dimAt_zero.symm) (1 : ℝ) := by
  rw [firstDerivHiddenBound_def, hybridBackprop_zero, HybridLinearBound.toAffineVecBound_biasL,
    HybridLinearBound.ofReadout_matU_L, HybridLinearBound.ofReadout_biasL,
    Matrix.one_mulVec, add_zero]

theorem firstDerivHiddenBound_zero_biasU (i : Fin Φ.inDim) :
    (firstDerivHiddenBound Φ B P rel1 η ζ i 0).biasU =
      Pi.single (i.cast Φ.dimAt_zero.symm) (1 : ℝ) := by
  rw [firstDerivHiddenBound_def, hybridBackprop_zero, HybridLinearBound.toAffineVecBound_biasU,
    HybridLinearBound.ofReadout_matU_U, HybridLinearBound.ofReadout_biasU,
    Matrix.one_mulVec, add_zero]

/-- Concretizing `firstDerivHiddenBound` over `B` recovers `firstDerivHiddenBox` identically. -/
theorem firstDerivHiddenBound_concretize_eq (i : Fin Φ.inDim) (k : ℕ) :
    (firstDerivHiddenBound Φ B P rel1 η ζ i k).concretize B =
      firstDerivHiddenBox Φ B P rel1 η ζ i k := by
  cases k with
  | zero =>
    let e : Fin (Φ.dimAt 0) → ℝ := Pi.single (i.cast Φ.dimAt_zero.symm) 1
    have hsound : (firstDerivHiddenBound Φ B P rel1 η ζ i 0).IsSoundOn
        (fun _ ↦ e) {x | B.mem x} := by
      intro x _ r
      rw [firstDerivHiddenBound, hybridBackprop_zero,
        HybridLinearBound.toAffineVecBound_lowerEval,
        HybridLinearBound.toAffineVecBound_upperEval,
        HybridLinearBound.ofReadout_lowerEval,
        HybridLinearBound.ofReadout_upperEval, Matrix.one_mulVec]
      exact ⟨le_rfl, le_rfl⟩
    have h0r : ∀ r : Fin (Φ.dimAt 0),
        (0 : Matrix (Fin (Φ.dimAt 0)) (Fin Φ.inDim) ℝ) r = 0 := fun _ ↦ rfl
    ext r
    · rw [AffineVecBound.concretize_lo, IntervalBox.affineBoxMin_def, firstDerivHiddenBound,
        hybridBackprop_zero, HybridLinearBound.toAffineVecBound_matL,
        HybridLinearBound.toAffineVecBound_biasL, HybridLinearBound.ofReadout_matX_L,
        HybridLinearBound.ofReadout_matU_L, HybridLinearBound.ofReadout_biasL,
        Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply, add_zero, h0r r, vecPos_def, vecNeg_def]
      simp [firstDerivHiddenBox]
    · rw [AffineVecBound.concretize_hi_eq B _ hsound r, IntervalBox.affineBoxMax_def,
        firstDerivHiddenBound, hybridBackprop_zero, HybridLinearBound.toAffineVecBound_matU,
        HybridLinearBound.toAffineVecBound_biasU, HybridLinearBound.ofReadout_matX_U,
        HybridLinearBound.ofReadout_matU_U, HybridLinearBound.ofReadout_biasU,
        Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply, add_zero, h0r r, vecPos_def, vecNeg_def]
      simp [firstDerivHiddenBox]
  | succ k' =>
    rw [firstDerivHiddenBound, firstDerivHiddenBox]
    have heq := hybridBackpropFin_eq_hybridBackprop (dOut := Φ.dimAt (k' + 1)) Φ.dimAt
      (firstDerivLayerStep Φ B P rel1 η ζ i) (k' + 1)
      (fun j _ ↦ firstDerivLayerStepAt Φ B P rel1 j (η j) (ζ j)
        (firstDerivHiddenBox Φ B P rel1 η ζ i j))
      (fun _ _ ↦ rfl) (HybridLinearBound.ofReadout 1)
    rw [heq]

/-- Soundness of `firstDerivHiddenBound` and `firstDerivHiddenBox` for `firstDerivPost Φ σ σ' i k`
over `{x | B.mem x}` for every hidden stage `k < Φ.length`. -/
theorem firstDerivHiddenBound_sound
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim) :
    ∀ k < Φ.length,
      (firstDerivHiddenBound Φ B P rel1 η ζ i k).IsSoundOn
        (firstDerivPost Φ σ σ' i k) {x | B.mem x} ∧
      ∀ x : Fin Φ.inDim → ℝ, B.mem x →
        (firstDerivHiddenBox Φ B P rel1 η ζ i k).mem (firstDerivPost Φ σ σ' i k x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hlin : (firstDerivHiddenBound Φ B P rel1 η ζ i k).IsSoundOn
        (firstDerivPost Φ σ σ' i k) {x | B.mem x} := by
      intro x hx j
      rw [firstDerivHiddenBound, HybridLinearBound.toAffineVecBound_lowerEval,
        HybridLinearBound.toAffineVecBound_upperEval,
        ← firstDerivPost_zero_cast Φ σ σ' i x]
      refine hybridBackprop_sound Φ.dimAt (firstDerivLayerStep Φ B P rel1 η ζ i) k
        (HybridLinearBound.ofReadout 1) (fun m ↦ firstDerivPost Φ σ σ' i m x) x
        (firstDerivPost Φ σ σ' i k x) ?_ ?_ j
      · intro m hm
        have hm_lt : m < Φ.length := lt_trans hm hk
        have hbox_m := (ih m hm hm_lt).2 x hx
        exact firstDerivLayerStepAt_sound Φ B P rel1 m (by omega) (η m) (ζ m) (hη m) (hζ m) i
          (firstDerivHiddenBox Φ B P rel1 η ζ i m) hx hbox_m
      · intro r
        rw [HybridLinearBound.ofReadout_lowerEval, HybridLinearBound.ofReadout_upperEval,
          Matrix.one_mulVec]
        exact ⟨le_rfl, le_rfl⟩
    refine ⟨hlin, fun x hx ↦ ?_⟩
    rw [← firstDerivHiddenBound_concretize_eq]
    exact (firstDerivHiddenBound Φ B P rel1 η ζ i k).mem_concretize B x hx hlin

/-- Soundness of `firstDerivHiddenBox` for `firstDerivPost Φ σ σ' i k` over `B`. -/
theorem firstDerivHiddenBox_sound
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim) {k : ℕ} (hk : k < Φ.length) {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    (firstDerivHiddenBox Φ B P rel1 η ζ i k).mem (firstDerivPost Φ σ σ' i k x) :=
  (firstDerivHiddenBound_sound Φ B P rel1 η ζ hη hζ i k hk).2 x hx

/-- Coupled hybrid linear bound at the readout layer for `∂_{x_i} u_θ` before instantiating
`u₀ = e_i`. -/
def firstDerivHybridBound (i : Fin Φ.inDim) :
    HybridLinearBound Φ.outDim (Φ.dimAt 0) Φ.inDim :=
  hybridBackpropReadout (Φ.length - 1) Φ.dimAt
    (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)

/-- Affine lower and upper bounds `∂_{x_i} u^{L/U}_θ` in **Theorem 1**
(`\label{thm:first_derivative_bounds}`, `main.tex:402-406, 892-900`) on `∂_{x_i} u_θ(x)`. -/
def firstDerivBound (i : Fin Φ.inDim) : AffineVecBound Φ.outDim Φ.inDim :=
  (firstDerivHybridBound Φ B P rel1 η ζ i).toAffineVecBound
    (Pi.single (i.cast Φ.dimAt_zero.symm) 1)

theorem firstDerivHybridBound_def (i : Fin Φ.inDim) :
    firstDerivHybridBound Φ B P rel1 η ζ i =
      hybridBackpropReadout (Φ.length - 1) Φ.dimAt
        (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ) := by rfl

theorem firstDerivBound_def (i : Fin Φ.inDim) :
    firstDerivBound Φ B P rel1 η ζ i =
      (firstDerivHybridBound Φ B P rel1 η ζ i).toAffineVecBound
        (Pi.single (i.cast Φ.dimAt_zero.symm) 1) := by rfl

/-- Soundness of `firstDerivBound` for the algebraic recursive expression
`firstDerivOut Φ σ σ' i` over `B`. -/
theorem firstDerivOut_bound_sound
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim) :
    (firstDerivBound Φ B P rel1 η ζ i).IsSoundOn (firstDerivOut Φ σ σ' i) {x | B.mem x} := by
  intro x hx j
  rw [firstDerivBound, HybridLinearBound.toAffineVecBound_lowerEval,
    HybridLinearBound.toAffineVecBound_upperEval, firstDerivHybridBound,
    firstDerivOut_def, ← outputWeightMatrix_mulVec_eq,
    ← firstDerivPost_zero_cast Φ σ σ' i x]
  exact hybridBackpropReadout_sound (Φ.length - 1) Φ.dimAt
    (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)
    (fun k ↦ firstDerivPost Φ σ σ' i k x) x
    (fun k _ ↦
      have hk_len : k + 1 < Φ.length := by have := Φ.one_le_length; omega
      firstDerivLayerStepAt_sound Φ B P rel1 k hk_len (η k) (ζ k) (hη k) (hζ k) i
        (firstDerivHiddenBox Φ B P rel1 η ζ i k) hx
        (firstDerivHiddenBox_sound Φ B P rel1 η ζ hη hζ i
          (Nat.lt_of_succ_lt hk_len) hx)) j

/-- **Theorem 1** (`\label{thm:first_derivative_bounds}`, `main.tex:402-406, 892-1135`) with
explicit activation derivative `σ'`: `firstDerivBound` is sound for `partialDeriv i (Φ.realize σ)`
over `{x | B.mem x}`. -/
theorem firstDerivBound_sound (hσ : ∀ y : ℝ, HasDerivAt σ (σ' y) y)
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim) :
    (firstDerivBound Φ B P rel1 η ζ i).IsSoundOn
      (partialDeriv i (Φ.realize σ)) {x | B.mem x} := by
  intro x hx j
  rw [partialDeriv_realize_eq' Φ hσ i x]
  exact firstDerivOut_bound_sound Φ B P rel1 η ζ hη hζ i x hx j

/-- Distributed coordinate form `hybridBackpropReadoutAvg` for Theorem 1 (`main.tex:896-897,
1082, 1110`), matching `φ^{(1), U/L}_{0, j, i} + ∑ r, (φ^{(1), U/L}_{1, j, r} ⬝ᵥ x +
φ^{(1), U/L}_{2, j, r})` whenever `Φ.HasPosDims`. -/
theorem firstDerivBound_eq_coordSum (hpos : Φ.HasPosDims)
    (i : Fin Φ.inDim) (x : Fin Φ.inDim → ℝ) (j : Fin Φ.outDim) :
    let cb := hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
      (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)
    let i0 := i.cast Φ.dimAt_zero.symm
    (firstDerivBound Φ B P rel1 η ζ i).lowerEval x j =
        cb.coeffU_L j i0 +
          ∑ r : Fin (Φ.dimAt 0), (cb.coeffX_L j r ⬝ᵥ x + cb.coeffBias_L j r) ∧
      (firstDerivBound Φ B P rel1 η ζ i).upperEval x j =
        cb.coeffU_U j i0 +
          ∑ r : Fin (Φ.dimAt 0), (cb.coeffX_U j r ⬝ᵥ x + cb.coeffBias_U j r) := by
  have hdim : ∀ k < Φ.length - 1, 0 < Φ.dimAt k :=
    fun k hk ↦ (Φ.hasPosDims_iff.mp hpos) k (by omega)
  let i0 : Fin (Φ.dimAt 0) := i.cast Φ.dimAt_zero.symm
  obtain ⟨heqL, heqU⟩ := hybridBackpropReadoutAvg_eq (Φ.length - 1) Φ.dimAt
    (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ) hdim (Pi.single i0 1) x
  have hsum : ∀ (M : Matrix (Fin Φ.outDim) (Fin (Φ.dimAt 0)) ℝ)
      (cx : Fin Φ.outDim → Fin (Φ.dimAt 0) → Fin Φ.inDim → ℝ)
      (cbias : Fin Φ.outDim → Fin (Φ.dimAt 0) → ℝ),
      (∑ r : Fin (Φ.dimAt 0),
        (M j r * (Pi.single i0 (1 : ℝ) : Fin (Φ.dimAt 0) → ℝ) r +
          cx j r ⬝ᵥ x + cbias j r)) =
        M j i0 + ∑ r : Fin (Φ.dimAt 0), (cx j r ⬝ᵥ x + cbias j r) := by
    intro M cx cbias
    simp only [Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [firstDerivBound, HybridLinearBound.toAffineVecBound_lowerEval,
    HybridLinearBound.toAffineVecBound_upperEval, firstDerivHybridBound]
  have heqL_j := congrFun heqL j
  have heqU_j := congrFun heqU j
  rw [HybridCoordBound.lowerEval_apply] at heqL_j
  rw [HybridCoordBound.upperEval_apply] at heqU_j
  change (hybridBackpropReadout (Φ.length - 1) Φ.dimAt
      (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)).lowerEval
      (Pi.single i0 1) x j = _ ∧
    (hybridBackpropReadout (Φ.length - 1) Φ.dimAt
      (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)).upperEval
      (Pi.single i0 1) x j = _
  rw [← heqL_j, ← heqU_j]
  exact ⟨hsum _ _ _, hsum _ _ _⟩

end FirstDerivPipeline

/-- **Theorem 1** for any differentiable activation `σ`:
`(firstDerivBound ... i).lowerEval x j ≤ ∂_{x_i} u_θ(x)_j ≤ (firstDerivBound ... i).upperEval x j`
for all `x ∈ B`. -/
theorem partialDeriv_realize_bounds (Φ : ANN) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation (deriv σ) ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (η ζ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim) {x : Fin Φ.inDim → ℝ} (hx : B.mem x) (j : Fin Φ.outDim) :
    (firstDerivBound Φ B P rel1 η ζ i).lowerEval x j ≤ partialDeriv i (Φ.realize σ) x j ∧
      partialDeriv i (Φ.realize σ) x j ≤ (firstDerivBound Φ B P rel1 η ζ i).upperEval x j :=
  firstDerivBound_sound Φ B P rel1 η ζ (fun y ↦ (hσ y).hasDerivAt) hη hζ i x hx j

end FirstDerivativeBounds

/-! ### Lemma B.1: Closed-Form Global Box Bounds and Concrete Witness -/

section LemmaB1

section BoxBounds
variable (Φ : ANN) {σ σ' : ℝ → ℝ}
  (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
  (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
    LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
  (η ζ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)

/-- Closed-form constant global box bounds `[κ^L_j, κ^U_j]` on `∂_{x_i} u_θ` over
`B : IntervalBox Φ.inDim` (**Lemma B.1**,
`main.tex:1387-1405`). -/
def firstDerivGlobalBox (i : Fin Φ.inDim) : IntervalBox Φ.outDim :=
  (firstDerivBound Φ B P rel1 η ζ i).concretize B

theorem firstDerivGlobalBox_def (i : Fin Φ.inDim) :
    firstDerivGlobalBox Φ B P rel1 η ζ i =
      (firstDerivBound Φ B P rel1 η ζ i).concretize B := by rfl

/-- **Lemma B.1** with explicit `σ'`:
`(firstDerivGlobalBox ... i).mem (partialDeriv i (Φ.realize σ) x)` for all `x ∈ B`. -/
theorem firstDerivGlobalBox_sound' (hσ : ∀ y : ℝ, HasDerivAt σ (σ' y) y)
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim) {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    (firstDerivGlobalBox Φ B P rel1 η ζ i).mem (partialDeriv i (Φ.realize σ) x) :=
  (firstDerivBound Φ B P rel1 η ζ i).mem_concretize B x hx
    (firstDerivBound_sound Φ B P rel1 η ζ hσ hη hζ i)

/-- Closed-form `κ^L_j` formula of Lemma B.1 (`main.tex:1393`) in terms of the distributed
coordinate coefficients `hybridBackpropReadoutAvg` under `Φ.HasPosDims`. -/
theorem firstDerivGlobalBox_lo_coordSum (hpos : Φ.HasPosDims)
    (i : Fin Φ.inDim) (j : Fin Φ.outDim) :
    let cb := hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
      (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)
    let BL : Fin Φ.inDim → ℝ := fun r ↦ ∑ r₀ : Fin (Φ.dimAt 0), cb.coeffX_L j r₀ r
    (firstDerivGlobalBox Φ B P rel1 η ζ i).lo j =
      vecPos BL ⬝ᵥ B.lo + vecNeg BL ⬝ᵥ B.hi + cb.coeffU_L j (i.cast Φ.dimAt_zero.symm) +
        ∑ r : Fin (Φ.dimAt 0), cb.coeffBias_L j r := by
  have hdim : ∀ k < Φ.length - 1, 0 < Φ.dimAt k :=
    fun k hk ↦ (Φ.hasPosDims_iff.mp hpos) k (by omega)
  have heq := toLinearBound_hybridBackpropAvg Φ.dimAt
    (firstDerivLayerStep Φ B P rel1 η ζ i) (Φ.length - 1)
    (HybridCoordBound.ofReadout (outputWeightMatrix Φ)) hdim
  change ((firstDerivBound Φ B P rel1 η ζ i).concretize B).lo j = _
  rw [AffineVecBound.concretize_lo, IntervalBox.affineBoxMin_def, firstDerivBound,
    HybridLinearBound.toAffineVecBound_matL, HybridLinearBound.toAffineVecBound_biasL,
    firstDerivHybridBound]
  have hread : hybridBackpropReadout (Φ.length - 1) Φ.dimAt
      (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ) =
      (hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
        (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)).toLinearBound := by
    rw [hybridBackpropReadout_def, hybridBackpropReadoutAvg_def, heq]
    simp
  rw [hread]
  have hdot : ((hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
      (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)).toLinearBound.matU_L *ᵥ
        Pi.single (i.cast Φ.dimAt_zero.symm) (1 : ℝ)) j =
      (hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
        (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)).coeffU_L j
          (i.cast Φ.dimAt_zero.symm) := by
    rw [HybridCoordBound.toLinearBound_matU_L, Matrix.mulVec, dotProduct]
    simp [Pi.single_apply, Finset.sum_ite_eq']
  rw [Pi.add_apply, hdot, HybridCoordBound.toLinearBound_biasL_apply]
  rw [show (hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
      (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)).toLinearBound.matX_L j =
      fun r ↦ ∑ r₀ : Fin (Φ.dimAt 0),
        (hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
          (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)).coeffX_L j r₀ r from
    funext fun r ↦ HybridCoordBound.toLinearBound_matX_L_apply _ j r]
  ring

/-- Closed-form `κ^U_j` formula of Lemma B.1 (`main.tex:1392`) in terms of the distributed
coordinate coefficients `hybridBackpropReadoutAvg` under `Φ.HasPosDims` whenever
`firstDerivBound` is sound on `B`. -/
theorem firstDerivGlobalBox_hi_coordSum (hpos : Φ.HasPosDims)
    (hσ : ∀ y : ℝ, HasDerivAt σ (σ' y) y)
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim) (j : Fin Φ.outDim) :
    let cb := hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
      (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)
    let BU : Fin Φ.inDim → ℝ := fun r ↦ ∑ r₀ : Fin (Φ.dimAt 0), cb.coeffX_U j r₀ r
    (firstDerivGlobalBox Φ B P rel1 η ζ i).hi j =
      vecPos BU ⬝ᵥ B.hi + vecNeg BU ⬝ᵥ B.lo + cb.coeffU_U j (i.cast Φ.dimAt_zero.symm) +
        ∑ r : Fin (Φ.dimAt 0), cb.coeffBias_U j r := by
  have hdim : ∀ k < Φ.length - 1, 0 < Φ.dimAt k :=
    fun k hk ↦ (Φ.hasPosDims_iff.mp hpos) k (by omega)
  have heq := toLinearBound_hybridBackpropAvg Φ.dimAt
    (firstDerivLayerStep Φ B P rel1 η ζ i) (Φ.length - 1)
    (HybridCoordBound.ofReadout (outputWeightMatrix Φ)) hdim
  have hsound := firstDerivBound_sound Φ B P rel1 η ζ hσ hη hζ i
  change ((firstDerivBound Φ B P rel1 η ζ i).concretize B).hi j = _
  rw [AffineVecBound.concretize_hi_eq B _ hsound j, IntervalBox.affineBoxMax_def,
    firstDerivBound, HybridLinearBound.toAffineVecBound_matU,
    HybridLinearBound.toAffineVecBound_biasU, firstDerivHybridBound]
  have hread : hybridBackpropReadout (Φ.length - 1) Φ.dimAt
      (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ) =
      (hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
        (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)).toLinearBound := by
    rw [hybridBackpropReadout_def, hybridBackpropReadoutAvg_def, heq]
    simp
  rw [hread]
  have hdot : ((hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
      (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)).toLinearBound.matU_U *ᵥ
        Pi.single (i.cast Φ.dimAt_zero.symm) (1 : ℝ)) j =
      (hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
        (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)).coeffU_U j
          (i.cast Φ.dimAt_zero.symm) := by
    rw [HybridCoordBound.toLinearBound_matU_U, Matrix.mulVec, dotProduct]
    simp [Pi.single_apply, Finset.sum_ite_eq']
  rw [Pi.add_apply, hdot, HybridCoordBound.toLinearBound_biasU_apply]
  rw [show (hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
      (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)).toLinearBound.matX_U j =
      fun r ↦ ∑ r₀ : Fin (Φ.dimAt 0),
        (hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
          (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)).coeffX_U j r₀ r from
    funext fun r ↦ HybridCoordBound.toLinearBound_matX_U_apply _ j r]
  ring

end BoxBounds

/-- **Lemma B.1** (`\label{lem:closed_form_bounds}`, `main.tex:1387-1405`) for any differentiable
activation `σ`: `(firstDerivGlobalBox ... i).mem (partialDeriv i (Φ.realize σ) x)` for all
`x ∈ B`. -/
theorem firstDerivGlobalBox_sound (Φ : ANN) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation (deriv σ) ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (η ζ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim) {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    (firstDerivGlobalBox Φ B P rel1 η ζ i).mem (partialDeriv i (Φ.realize σ) x) :=
  firstDerivGlobalBox_sound' Φ B P rel1 η ζ (fun y ↦ (hσ y).hasDerivAt) hη hζ i hx

/-- Canonical `κ^L_j ≤ ∂_{x_i} u_θ(x)_j ≤ κ^U_j` bound combining `firstDerivGlobalBox_sound` with
the closed-form `κ^L`/`κ^U` formulas under `Φ.HasPosDims`. -/
theorem partialDeriv_realize_closed_form_bounds (Φ : ANN) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (hpos : Φ.HasPosDims)
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation (deriv σ) ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (η ζ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin Φ.inDim) {x : Fin Φ.inDim → ℝ} (hx : B.mem x) (j : Fin Φ.outDim) :
    let cb := hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
      (firstDerivLayerStep Φ B P rel1 η ζ i) (outputWeightMatrix Φ)
    let BL : Fin Φ.inDim → ℝ := fun r ↦ ∑ r₀ : Fin (Φ.dimAt 0), cb.coeffX_L j r₀ r
    let BU : Fin Φ.inDim → ℝ := fun r ↦ ∑ r₀ : Fin (Φ.dimAt 0), cb.coeffX_U j r₀ r
    (vecPos BL ⬝ᵥ B.lo + vecNeg BL ⬝ᵥ B.hi + cb.coeffU_L j (i.cast Φ.dimAt_zero.symm) +
        ∑ r : Fin (Φ.dimAt 0), cb.coeffBias_L j r ≤ partialDeriv i (Φ.realize σ) x j) ∧
      (partialDeriv i (Φ.realize σ) x j ≤
        vecPos BU ⬝ᵥ B.hi + vecNeg BU ⬝ᵥ B.lo + cb.coeffU_U j (i.cast Φ.dimAt_zero.symm) +
          ∑ r : Fin (Φ.dimAt 0), cb.coeffBias_U j r) := by
  have hmem := firstDerivGlobalBox_sound Φ hσ B P rel1 η ζ hη hζ i hx j
  rw [firstDerivGlobalBox_lo_coordSum Φ B P rel1 η ζ hpos i j,
    firstDerivGlobalBox_hi_coordSum Φ B P rel1 η ζ hpos (fun y ↦ (hσ y).hasDerivAt) hη hζ i j]
    at hmem
  exact hmem

private def witnessBox1 : IntervalBox 2 where
  lo := ![-1, -1]; hi := ![1, 1]; le := fun i ↦ by fin_cases i <;> norm_num
private def witnessL1 : AffineLayer 2 2 where
  weight := Matrix.of ![![1, 2], ![-1, 3]]; bias := ![1, -1]
private def witnessL2 : AffineLayer 2 1 where
  weight := Matrix.of ![![2, -3]]; bias := ![1]

private def witnessTanhDerivRel (l u : ℝ) :
    LinearRelaxation (fun y ↦ 1 - Real.tanh y ^ 2) l u where
  lower := ⟨0, min (1 - Real.tanh l ^ 2) (1 - Real.tanh u ^ 2)⟩
  upper := ⟨0, 1⟩
  lower_le y hy := by
    rw [AffineFun.eval_mk, zero_mul, zero_add]
    have hmono := StrictMono.monotone Real.tanh_strictMono
    have hly : Real.tanh l ≤ Real.tanh y := hmono hy.1
    have hyu : Real.tanh y ≤ Real.tanh u := hmono hy.2
    have hsq : Real.tanh y ^ 2 ≤ max (Real.tanh l ^ 2) (Real.tanh u ^ 2) := by
      rcases le_total 0 (Real.tanh y) with hy0 | hy0
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)
    rcases le_max_iff.mp hsq with h1 | h2
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)
  le_upper y _ := by
    rw [AffineFun.eval_mk, zero_mul, zero_add]; linarith [sq_nonneg (Real.tanh y)]

private lemma one_sub_tanh_sq_pos (y : ℝ) : 0 < 1 - Real.tanh y ^ 2 := by
  rw [Real.one_sub_tanh_sq]; positivity

private lemma hybridBackpropReadoutAvg_one_lo {dOut dX : ℕ} (d : ℕ → ℕ)
    (steps : ∀ k, HybridLayerStep (d k) (d (k + 1)) dX)
    (W : Matrix (Fin dOut) (Fin (d 1)) ℝ) (j : Fin dOut) (n : Fin (d 0)) (r : Fin dX) :
    (hybridBackpropReadoutAvg 1 d steps W).coeffU_L j n =
        ∑ l : Fin (d 1), (NumericalAnalysis.posPart (W j l) * (steps 0).beta0 l n +
          NumericalAnalysis.negPart (W j l) * (steps 0).alpha0 l n) ∧
      (hybridBackpropReadoutAvg 1 d steps W).coeffX_L j n r =
        ∑ l : Fin (d 1), (NumericalAnalysis.posPart (W j l) * (steps 0).beta3 l n r +
          NumericalAnalysis.negPart (W j l) * (steps 0).alpha3 l n r) ∧
      (hybridBackpropReadoutAvg 1 d steps W).coeffBias_L j n =
        ∑ l : Fin (d 1), (NumericalAnalysis.posPart (W j l) * (steps 0).beta4 l n +
          NumericalAnalysis.negPart (W j l) * (steps 0).alpha4 l n) := by
  rw [hybridBackpropReadoutAvg_def, hybridBackpropAvg_succ, hybridBackpropAvg_zero]
  simp

private lemma hybridBackpropReadoutAvg_one_hi {dOut dX : ℕ} (d : ℕ → ℕ)
    (steps : ∀ k, HybridLayerStep (d k) (d (k + 1)) dX)
    (W : Matrix (Fin dOut) (Fin (d 1)) ℝ) (j : Fin dOut) (n : Fin (d 0)) (r : Fin dX) :
    (hybridBackpropReadoutAvg 1 d steps W).coeffU_U j n =
        ∑ l : Fin (d 1), (NumericalAnalysis.posPart (W j l) * (steps 0).alpha0 l n +
          NumericalAnalysis.negPart (W j l) * (steps 0).beta0 l n) ∧
      (hybridBackpropReadoutAvg 1 d steps W).coeffX_U j n r =
        ∑ l : Fin (d 1), (NumericalAnalysis.posPart (W j l) * (steps 0).alpha3 l n r +
          NumericalAnalysis.negPart (W j l) * (steps 0).beta3 l n r) ∧
      (hybridBackpropReadoutAvg 1 d steps W).coeffBias_U j n =
        ∑ l : Fin (d 1), (NumericalAnalysis.posPart (W j l) * (steps 0).alpha4 l n +
          NumericalAnalysis.negPart (W j l) * (steps 0).beta4 l n) := by
  rw [hybridBackpropReadoutAvg_def, hybridBackpropAvg_succ, hybridBackpropAvg_zero]
  simp

/-- Non-vacuity and strict interior witness for **Theorem 1** (`firstDerivBound_sound`) and
**Lemma B.1** (`firstDerivGlobalBox_sound`) on a concrete 2-layer `Real.tanh` network
(`2 → 2 → 1`) over `[-1, 1]^2`: certifies `0 < κ^L_0 < ∂_{x_0} u_θ(x)_0 < κ^U_0` across the
entire input box. -/
theorem exists_firstDerivBound_tanh_witness :
    ∃ (Φ : ANN) (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ Real.tanh {x | B.mem x})
      (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
        LinearRelaxation (fun y ↦ 1 - Real.tanh y ^ 2)
          ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
      (η ζ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
      (i₀ : Fin Φ.inDim) (j₀ : Fin Φ.outDim),
      Φ.inDim = 2 ∧ Φ.outDim = 1 ∧ Φ.length = 2 ∧ Φ.HasPosDims ∧ i₀.1 = 0 ∧ j₀.1 = 0 ∧
      (∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1) ∧
      (firstDerivBound Φ B P rel1 η ζ i₀).IsSoundOn
        (partialDeriv i₀ (Φ.realize Real.tanh)) {x | B.mem x} ∧
      (∀ x : Fin Φ.inDim → ℝ, B.mem x →
        (firstDerivGlobalBox Φ B P rel1 η ζ i₀).mem
          (partialDeriv i₀ (Φ.realize Real.tanh) x)) ∧
      0 < (firstDerivGlobalBox Φ B P rel1 η ζ i₀).lo j₀ ∧
      (firstDerivGlobalBox Φ B P rel1 η ζ i₀).lo j₀ <
        partialDeriv i₀ (Φ.realize Real.tanh) 0 j₀ ∧
      partialDeriv i₀ (Φ.realize Real.tanh) 0 j₀ <
        (firstDerivGlobalBox Φ B P rel1 η ζ i₀).hi j₀ := by
  let c : ANNChain 2 1 := ANNChain.cons witnessL1 (ANNChain.single witnessL2)
  let Φ : ANN := ⟨2, 1, c⟩
  have hdim0 : Φ.dimAt 0 = 2 := by simp [Φ, c]
  have hdim1 : Φ.dimAt 1 = 2 := by simp [Φ, c]
  let P : PreActivationBounds Φ Real.tanh {x | witnessBox1.mem x} :=
    { linBounds := fun k ↦
        { matL := Matrix.of fun j n ↦
            if k = 0 then (if j.1 = 0 then (if n.1 = 0 then 1 else 2)
              else (if n.1 = 0 then -1 else 3)) else 0
          matU := Matrix.of fun j n ↦
            if k = 0 then (if j.1 = 0 then (if n.1 = 0 then 1 else 2)
              else (if n.1 = 0 then -1 else 3)) else 0
          biasL := fun j ↦ if k = 0 then (if j.1 = 0 then 1 else -1) else -6
          biasU := fun j ↦ if k = 0 then (if j.1 = 0 then 1 else -1) else 6 }
      boxBounds := fun k ↦
        { lo := fun j ↦ if k = 0 then (if j.1 = 0 then -2 else -5) else -6
          hi := fun j ↦ if k = 0 then (if j.1 = 0 then 4 else 3) else 6
          le := fun j ↦ by split_ifs <;> norm_num }
      lin_sound := fun k x _ j ↦ by
        match k with
        | 0 =>
          have hpre : Φ.preAct Real.tanh 0 x j = witnessL1.eval x (j.cast hdim1) := by
            rw [ANN.preAct_zero, ANN.layerAt_mk, ANNChain.layerAt_cons_zero]; rfl
          rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply, hpre]
          have hj2 : j.1 = 0 ∨ j.1 = 1 := by
            have := Nat.lt_of_lt_of_eq j.isLt hdim1; omega
          have hsum_in : ∀ f : Fin Φ.inDim → ℝ, (∑ n, f n) = f 0 + f 1 := fun f ↦
            Fin.sum_univ_two f
          rcases hj2 with hj0 | hj1
          · have hjc : j.cast hdim1 = 0 := Fin.ext hj0
            simp only [hj0, hjc, Matrix.of_apply, ↓reduceIte, dotProduct, hsum_in,
              witnessL1, AffineLayer.eval_apply, Matrix.mulVec, Fin.sum_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
            simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
            constructor <;> linarith
          · have hjc : j.cast hdim1 = 1 := Fin.ext hj1
            simp only [hj1, hjc, Matrix.of_apply, one_ne_zero, ↓reduceIte, dotProduct, hsum_in,
              witnessL1, AffineLayer.eval_apply, Matrix.mulVec, Fin.sum_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
            simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
            constructor <;> linarith
        | 1 =>
          have hdim2 : Φ.dimAt (1 + 1) = 1 := by simp [Φ, c]
          have hj0 : j.1 = 0 := by
            have := Nat.lt_of_lt_of_eq j.isLt hdim2; omega
          have hjc : j.cast hdim2 = 0 := Fin.ext hj0
          have hpre : Φ.preAct Real.tanh 1 x j =
              witnessL2.eval (multidimAct Real.tanh (witnessL1.eval x)) (j.cast hdim2) := by
            rw [ANN.preAct_mk, ANNChain.preAct_cons_succ, ANNChain.preAct_single_zero]; rfl
          rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply, hpre, hjc]
          have ht0 : -1 < Real.tanh (witnessL1.eval x 0) ∧ Real.tanh (witnessL1.eval x 0) < 1 :=
            ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
          have ht1 : -1 < Real.tanh (witnessL1.eval x 1) ∧ Real.tanh (witnessL1.eval x 1) < 1 :=
            ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
          simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte,
            dotProduct, zero_mul, Finset.sum_const_zero, zero_add, AffineLayer.eval_apply,
            Matrix.mulVec, witnessL2, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, multidimAct_apply, Fin.isValue] at ht0 ht1 ⊢
          constructor <;> linarith [ht0.1, ht0.2, ht1.1, ht1.2]
        | k + 2 =>
          have hdim : Φ.dimAt (k + 2 + 1) = 0 := by
            change c.dimAt (k + 3) = 0
            exact c.dimAt_eq_zero_of_gt (by simp [c])
          exact absurd (Nat.lt_of_lt_of_eq j.isLt hdim) (Nat.not_lt_zero _)
      box_sound := fun k x hx j ↦ by
        have hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := hx 0
        have hx1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := hx 1
        match k with
        | 0 =>
          have hpre : Φ.preAct Real.tanh 0 x j = witnessL1.eval x (j.cast hdim1) := by
            rw [ANN.preAct_zero, ANN.layerAt_mk, ANNChain.layerAt_cons_zero]; rfl
          rw [hpre]
          have hj2 : j.1 = 0 ∨ j.1 = 1 := by
            have := Nat.lt_of_lt_of_eq j.isLt hdim1; omega
          rcases hj2 with hj0 | hj1
          · have hjc : j.cast hdim1 = 0 := Fin.ext hj0
            simp only [hj0, hjc, ↓reduceIte, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two, witnessL1, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Fin.isValue]
            constructor <;> linarith
          · have hjc : j.cast hdim1 = 1 := Fin.ext hj1
            simp only [hj1, hjc, one_ne_zero, ↓reduceIte, AffineLayer.eval_apply, Matrix.mulVec,
              dotProduct, Fin.sum_univ_two, witnessL1, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Fin.isValue]
            constructor <;> linarith
        | 1 =>
          have hdim2 : Φ.dimAt (1 + 1) = 1 := by simp [Φ, c]
          have hj0 : j.1 = 0 := by
            have := Nat.lt_of_lt_of_eq j.isLt hdim2; omega
          have hjc : j.cast hdim2 = 0 := Fin.ext hj0
          have hpre : Φ.preAct Real.tanh 1 x j =
              witnessL2.eval (multidimAct Real.tanh (witnessL1.eval x)) (j.cast hdim2) := by
            rw [ANN.preAct_mk, ANNChain.preAct_cons_succ, ANNChain.preAct_single_zero]; rfl
          rw [hpre, hjc]
          have ht0 : -1 < Real.tanh (witnessL1.eval x 0) ∧ Real.tanh (witnessL1.eval x 0) < 1 :=
            ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
          have ht1 : -1 < Real.tanh (witnessL1.eval x 1) ∧ Real.tanh (witnessL1.eval x 1) < 1 :=
            ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
          simp only [one_ne_zero, ↓reduceIte,
            AffineLayer.eval_apply, Matrix.mulVec, dotProduct, witnessL2, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, multidimAct_apply,
            Fin.isValue] at ht0 ht1 ⊢
          constructor <;> linarith [ht0.1, ht0.2, ht1.1, ht1.2]
        | k + 2 =>
          have hdim : Φ.dimAt (k + 2 + 1) = 0 := by
            change c.dimAt (k + 3) = 0
            exact c.dimAt_eq_zero_of_gt (by simp [c])
          exact absurd (Nat.lt_of_lt_of_eq j.isLt hdim) (Nat.not_lt_zero _) }
  let rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation (fun y ↦ 1 - Real.tanh y ^ 2)
        ((P.boxBounds k).lo j) ((P.boxBounds k).hi j) :=
    fun k j ↦ witnessTanhDerivRel ((P.boxBounds k).lo j) ((P.boxBounds k).hi j)
  let η : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 1 / 2
  let ζ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 1 / 2
  let i₀ : Fin (Φ.dimAt (0 + 1)) := ⟨0, by decide⟩
  let i₁ : Fin (Φ.dimAt (0 + 1)) := ⟨1, by decide⟩
  let r₀ : Fin (Φ.dimAt 0) := ⟨0, by decide⟩
  let r₁ : Fin (Φ.dimAt 0) := ⟨1, by decide⟩
  have hη : ∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [η]
  have hζ : ∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [ζ]
  have hsound := firstDerivBound_sound Φ witnessBox1 P rel1 η ζ
    hasDerivAt_tanh_one_sub_sq hη hζ 0
  have hbox : ∀ x : Fin Φ.inDim → ℝ, witnessBox1.mem x →
      (firstDerivGlobalBox Φ witnessBox1 P rel1 η ζ 0).mem
        (partialDeriv 0 (Φ.realize Real.tanh) x) :=
    fun _ hx ↦ firstDerivGlobalBox_sound' Φ witnessBox1 P rel1 η ζ
      hasDerivAt_tanh_one_sub_sq hη hζ 0 hx
  have hpbox0_lo0 : (P.boxBounds 0).lo i₀ = -2 := by simp [P, i₀]
  have hpbox0_hi0 : (P.boxBounds 0).hi i₀ = 4 := by simp [P, i₀]
  have hpbox0_lo1 : (P.boxBounds 0).lo i₁ = -5 := by simp [P, i₁]
  have hpbox0_hi1 : (P.boxBounds 0).hi i₁ = 3 := by simp [P, i₁]
  have hval0 :
      partialDeriv 0 (Φ.realize Real.tanh) 0 0 = 5 * (1 - Real.tanh 1 ^ 2) := by
    have hpd0 := congrFun (partialDeriv_realize_eq' Φ hasDerivAt_tanh_one_sub_sq 0 0) 0
    rw [hpd0, firstDerivOut_def]
    change (witnessL2.weight *ᵥ
      firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) 0 1 0) 0 = _
    have hk : 0 + 1 < Φ.length := by decide
    rw [firstDerivPost_succ Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) 0 hk 0,
      firstDerivPost_zero, ANN.preAct_zero, ANN.layerAt_mk, ANNChain.layerAt_cons_zero]
    change (witnessL2.weight *ᵥ fun j ↦ (1 - Real.tanh (witnessL1.eval 0 j) ^ 2) *
      (witnessL1.weight *ᵥ Pi.single 0 1) j) 0 = _
    simp only [witnessL1, witnessL2, AffineLayer.eval_apply, Fin.sum_univ_two, Matrix.mulVec,
      dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply,
      Pi.zero_apply, one_ne_zero, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add,
      Real.tanh_neg]
    ring
  have ht1pos : 0 < Real.tanh 1 := by
    simpa [Real.tanh_zero] using Real.tanh_strictMono zero_lt_one
  have ht13 : Real.tanh 1 < Real.tanh 3 := Real.tanh_strictMono (by norm_num)
  have ht14 : Real.tanh 1 < Real.tanh 4 := Real.tanh_strictMono (by norm_num)
  have hpos_m0 : 0 < min (1 - Real.tanh (-2) ^ 2) (1 - Real.tanh 4 ^ 2) :=
    lt_min (one_sub_tanh_sq_pos (-2)) (one_sub_tanh_sq_pos 4)
  have hpos_m1 : 0 < min (1 - Real.tanh (-5) ^ 2) (1 - Real.tanh 3 ^ 2) :=
    lt_min (one_sub_tanh_sq_pos (-5)) (one_sub_tanh_sq_pos 3)
  have hrel0_eval : ∀ (j : Fin (Φ.dimAt (0 + 1))),
      (rel1 0 j).lower.slope = 0 ∧ (rel1 0 j).upper.slope = 0 ∧
      (rel1 0 j).lower.intercept =
        min (1 - Real.tanh ((P.boxBounds 0).lo j) ^ 2)
          (1 - Real.tanh ((P.boxBounds 0).hi j) ^ 2) ∧
      (rel1 0 j).upper.intercept = 1 := fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  have hjac_zero : ∀ j : Fin (Φ.dimAt (0 + 1)), ∀ n : Fin (Φ.dimAt 0),
      jacIota0 Φ P rel1 0 j n = 0 ∧ jacLambda0 Φ P rel1 0 j n = 0 ∧
      (layerJacobianBound Φ P rel1 0 j).matL n = 0 ∧
      (layerJacobianBound Φ P rel1 0 j).matU n = 0 := by
    intro j n
    have h0 : jacIota0 Φ P rel1 0 j n = 0 := by
      simp [jacIota0, (hrel0_eval j).1, (hrel0_eval j).2.1]
    have h1 : jacLambda0 Φ P rel1 0 j n = 0 := by
      simp [jacLambda0, (hrel0_eval j).1, (hrel0_eval j).2.1]
    refine ⟨h0, h1, ?_, ?_⟩
    · rw [layerJacobianBound_matL, jacLambda2, h1, NumericalAnalysis.posPart_zero,
        NumericalAnalysis.negPart_zero, zero_smul, add_zero]
    · rw [layerJacobianBound_matU, jacIota2, h0, NumericalAnalysis.posPart_zero,
        NumericalAnalysis.negPart_zero, zero_smul, add_zero]
  have hjbox0_lo : (layerJacobianBox Φ witnessBox1 P rel1 0 i₀).lo r₀ =
      min (1 - Real.tanh (-2) ^ 2) (1 - Real.tanh 4 ^ 2) := by
    rw [layerJacobianBox, AffineVecBound.concretize_lo, IntervalBox.affineBoxMin_def,
      (hjac_zero i₀ r₀).2.2.1, layerJacobianBound_biasL, jacLambda3, (hjac_zero i₀ r₀).2.1,
      NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
    simp only [jacLambda1, (hrel0_eval i₀).2.2.1, (hrel0_eval i₀).2.2.2, hpbox0_lo0, hpbox0_hi0,
      vecPos_def, vecNeg_def, Pi.zero_apply, NumericalAnalysis.posPart_zero,
      NumericalAnalysis.negPart_zero, dotProduct, zero_mul, Finset.sum_const_zero, zero_add,
      add_zero]
    have hw : (Φ.layerAt 0).weight i₀ r₀ = 1 := by simp [Φ, c, i₀, r₀, witnessL1]
    rw [hw, NumericalAnalysis.posPart_of_nonneg (by norm_num),
      NumericalAnalysis.negPart_of_nonneg (by norm_num)]; ring
  have hjbox0_hi : (layerJacobianBox Φ witnessBox1 P rel1 0 i₀).hi r₀ = 1 := by
    rw [layerJacobianBox, AffineVecBound.concretize_hi_eq witnessBox1 _
      (layerJacobianBound_sound Φ P rel1 0 i₀) r₀, IntervalBox.affineBoxMax_def,
      (hjac_zero i₀ r₀).2.2.2, layerJacobianBound_biasU, jacIota3, (hjac_zero i₀ r₀).1,
      NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
    simp only [jacIota1, (hrel0_eval i₀).2.2.1, (hrel0_eval i₀).2.2.2, vecPos_def, vecNeg_def,
      Pi.zero_apply, NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero, dotProduct,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    have hw : (Φ.layerAt 0).weight i₀ r₀ = 1 := by simp [Φ, c, i₀, r₀, witnessL1]
    rw [hw, NumericalAnalysis.posPart_of_nonneg (by norm_num),
      NumericalAnalysis.negPart_of_nonneg (by norm_num)]; norm_num
  have hjbox1_lo : (layerJacobianBox Φ witnessBox1 P rel1 0 i₁).lo r₀ = -1 := by
    rw [layerJacobianBox, AffineVecBound.concretize_lo, IntervalBox.affineBoxMin_def,
      (hjac_zero i₁ r₀).2.2.1, layerJacobianBound_biasL, jacLambda3, (hjac_zero i₁ r₀).2.1,
      NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
    simp only [jacLambda1, (hrel0_eval i₁).2.2.1, (hrel0_eval i₁).2.2.2, vecPos_def, vecNeg_def,
      Pi.zero_apply, NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero, dotProduct,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    have hw : (Φ.layerAt 0).weight i₁ r₀ = -1 := by simp [Φ, c, i₁, r₀, witnessL1]
    rw [hw, NumericalAnalysis.posPart_of_nonpos (by norm_num),
      NumericalAnalysis.negPart_of_nonpos (by norm_num)]; norm_num
  have hjbox1_hi : (layerJacobianBox Φ witnessBox1 P rel1 0 i₁).hi r₀ =
      -min (1 - Real.tanh (-5) ^ 2) (1 - Real.tanh 3 ^ 2) := by
    rw [layerJacobianBox, AffineVecBound.concretize_hi_eq witnessBox1 _
      (layerJacobianBound_sound Φ P rel1 0 i₁) r₀, IntervalBox.affineBoxMax_def,
      (hjac_zero i₁ r₀).2.2.2, layerJacobianBound_biasU, jacIota3, (hjac_zero i₁ r₀).1,
      NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
    simp only [jacIota1, (hrel0_eval i₁).2.2.1, (hrel0_eval i₁).2.2.2, hpbox0_lo1, hpbox0_hi1,
      vecPos_def, vecNeg_def, Pi.zero_apply, NumericalAnalysis.posPart_zero,
      NumericalAnalysis.negPart_zero, dotProduct, zero_mul, Finset.sum_const_zero, zero_add,
      add_zero]
    have hw : (Φ.layerAt 0).weight i₁ r₀ = -1 := by simp [Φ, c, i₁, r₀, witnessL1]
    rw [hw, NumericalAnalysis.posPart_of_nonpos (by norm_num),
      NumericalAnalysis.negPart_of_nonpos (by norm_num)]; ring
  have hjbias0 : (layerJacobianBound Φ P rel1 0 i₀).biasL r₀ =
      min (1 - Real.tanh (-2) ^ 2) (1 - Real.tanh 4 ^ 2) ∧
      (layerJacobianBound Φ P rel1 0 i₀).biasU r₀ = 1 ∧
      (layerJacobianBound Φ P rel1 0 i₁).biasL r₀ = -1 ∧
      (layerJacobianBound Φ P rel1 0 i₁).biasU r₀ =
      -min (1 - Real.tanh (-5) ^ 2) (1 - Real.tanh 3 ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [layerJacobianBound_biasL, jacLambda3, (hjac_zero i₀ r₀).2.1,
        NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero, zero_mul, zero_mul,
        zero_add, zero_add, jacLambda1, (hrel0_eval i₀).2.2.1, (hrel0_eval i₀).2.2.2,
        hpbox0_lo0, hpbox0_hi0]
      have hw : (Φ.layerAt 0).weight i₀ r₀ = 1 := by simp [Φ, c, i₀, r₀, witnessL1]
      rw [hw, NumericalAnalysis.posPart_of_nonneg (by norm_num),
        NumericalAnalysis.negPart_of_nonneg (by norm_num)]; norm_num
    · rw [layerJacobianBound_biasU, jacIota3, (hjac_zero i₀ r₀).1,
        NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero, zero_mul, zero_mul,
        zero_add, zero_add, jacIota1, (hrel0_eval i₀).2.2.1, (hrel0_eval i₀).2.2.2]
      have hw : (Φ.layerAt 0).weight i₀ r₀ = 1 := by simp [Φ, c, i₀, r₀, witnessL1]
      rw [hw, NumericalAnalysis.posPart_of_nonneg (by norm_num),
        NumericalAnalysis.negPart_of_nonneg (by norm_num)]; norm_num
    · rw [layerJacobianBound_biasL, jacLambda3, (hjac_zero i₁ r₀).2.1,
        NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero, zero_mul, zero_mul,
        zero_add, zero_add, jacLambda1, (hrel0_eval i₁).2.2.1, (hrel0_eval i₁).2.2.2]
      have hw : (Φ.layerAt 0).weight i₁ r₀ = -1 := by simp [Φ, c, i₁, r₀, witnessL1]
      rw [hw, NumericalAnalysis.posPart_of_nonpos (by norm_num),
        NumericalAnalysis.negPart_of_nonpos (by norm_num)]; norm_num
    · rw [layerJacobianBound_biasU, jacIota3, (hjac_zero i₁ r₀).1,
        NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero, zero_mul, zero_mul,
        zero_add, zero_add, jacIota1, (hrel0_eval i₁).2.2.1, (hrel0_eval i₁).2.2.2,
        hpbox0_lo1, hpbox0_hi1]
      have hw : (Φ.layerAt 0).weight i₁ r₀ = -1 := by simp [Φ, c, i₁, r₀, witnessL1]
      rw [hw, NumericalAnalysis.posPart_of_nonpos (by norm_num),
        NumericalAnalysis.negPart_of_nonpos (by norm_num)]; ring
  have hsum1 : ∀ f : Fin (Φ.dimAt 1) → ℝ, (∑ j, f j) = f i₀ + f i₁ := fun f ↦ by
    rw [← Equiv.sum_comp (finCongr hdim1).symm f, Fin.sum_univ_two]; rfl
  have hsum0 : ∀ f : Fin (Φ.dimAt 0) → ℝ, (∑ r, f r) = f r₀ + f r₁ := fun f ↦ by
    rw [← Equiv.sum_comp (finCongr hdim0).symm f, Fin.sum_univ_two]; rfl
  have hsing0 : (Pi.single ((0 : Fin Φ.inDim).cast Φ.dimAt_zero.symm) (1 : ℝ) :
      Fin (Φ.dimAt 0) → ℝ) r₀ = 1 := by
    change (Pi.single r₀ (1 : ℝ) : Fin (Φ.dimAt 0) → ℝ) r₀ = 1; simp
  have hsing1 : (Pi.single ((0 : Fin Φ.inDim).cast Φ.dimAt_zero.symm) (1 : ℝ) :
      Fin (Φ.dimAt 0) → ℝ) r₁ = 0 := by
    change (Pi.single r₀ (1 : ℝ) : Fin (Φ.dimAt 0) → ℝ) r₁ = 0
    have hne : r₁ ≠ r₀ := by decide
    simp [hne]
  have hstep_r0 : ∀ j : Fin (Φ.dimAt (0 + 1)),
      (firstDerivLayerStep Φ witnessBox1 P rel1 η ζ 0 0).beta3 j r₀ = 0 ∧
      (firstDerivLayerStep Φ witnessBox1 P rel1 η ζ 0 0).alpha3 j r₀ = 0 := fun j ↦ by
    refine ⟨?_, ?_⟩
    · dsimp [firstDerivLayerStep, firstDerivLayerStepAt]
      rw [firstDerivBeta3, (hjac_zero j r₀).2.2.1, (hjac_zero j r₀).2.2.2,
        smul_zero, smul_zero, add_zero]
    · dsimp [firstDerivLayerStep, firstDerivLayerStepAt]
      rw [firstDerivAlpha3, (hjac_zero j r₀).2.2.1, (hjac_zero j r₀).2.2.2,
        smul_zero, smul_zero, add_zero]
  have hstep_r1 : ∀ j : Fin (Φ.dimAt (0 + 1)),
      (firstDerivLayerStep Φ witnessBox1 P rel1 η ζ 0 0).beta3 j r₁ = 0 ∧
      (firstDerivLayerStep Φ witnessBox1 P rel1 η ζ 0 0).alpha3 j r₁ = 0 ∧
      (firstDerivLayerStep Φ witnessBox1 P rel1 η ζ 0 0).beta4 j r₁ = 0 ∧
      (firstDerivLayerStep Φ witnessBox1 P rel1 η ζ 0 0).alpha4 j r₁ = 0 := fun j ↦ by
    have hzL : (firstDerivHiddenBox Φ witnessBox1 P rel1 η ζ 0 0).lo r₁ = 0 := by
      rw [firstDerivHiddenBox]; exact hsing1
    have hzU : (firstDerivHiddenBox Φ witnessBox1 P rel1 η ζ 0 0).hi r₁ = 0 := by
      rw [firstDerivHiddenBox]; exact hsing1
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [firstDerivLayerStep, firstDerivLayerStepAt]
      rw [firstDerivBeta3, (hjac_zero j r₁).2.2.1, (hjac_zero j r₁).2.2.2,
        smul_zero, smul_zero, add_zero]
    · dsimp [firstDerivLayerStep, firstDerivLayerStepAt]
      rw [firstDerivAlpha3, (hjac_zero j r₁).2.2.1, (hjac_zero j r₁).2.2.2,
        smul_zero, smul_zero, add_zero]
    · dsimp [firstDerivLayerStep, firstDerivLayerStepAt]
      rw [firstDerivBeta4, firstDerivBeta1_eq, firstDerivBeta2_eq, hzL, hzU]
      simp only [mul_zero, add_zero, NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero,
        zero_mul, sub_zero]
    · dsimp [firstDerivLayerStep, firstDerivLayerStepAt]
      rw [firstDerivAlpha4, firstDerivAlpha1_eq, firstDerivAlpha2_eq, hzL, hzU]
      simp only [mul_zero, add_zero, NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero,
        zero_mul, sub_zero]
  have hp2 : NumericalAnalysis.posPart (2 : ℝ) = 2 :=
    NumericalAnalysis.posPart_of_nonneg (by norm_num)
  have hn2 : NumericalAnalysis.negPart (2 : ℝ) = 0 :=
    NumericalAnalysis.negPart_of_nonneg (by norm_num)
  have hpm3 : NumericalAnalysis.posPart (-3 : ℝ) = 0 :=
    NumericalAnalysis.posPart_of_nonpos (by norm_num)
  have hnm3 : NumericalAnalysis.negPart (-3 : ℝ) = -3 :=
    NumericalAnalysis.negPart_of_nonpos (by norm_num)
  have hp1 : NumericalAnalysis.posPart (1 : ℝ) = 1 :=
    NumericalAnalysis.posPart_of_nonneg (by norm_num)
  have hn1 : NumericalAnalysis.negPart (1 : ℝ) = 0 :=
    NumericalAnalysis.negPart_of_nonneg (by norm_num)
  have hw0 : outputWeightMatrix Φ 0 i₀ = 2 := by
    change outputWeightMatrix Φ 0 ⟨0, by simp [Φ, c]⟩ = 2
    rw [outputWeightMatrix_apply]
    simp [Φ, c, witnessL2]
  have hw1 : outputWeightMatrix Φ 0 i₁ = -3 := by
    change outputWeightMatrix Φ 0 ⟨1, by simp [Φ, c]⟩ = -3
    rw [outputWeightMatrix_apply]
    simp [Φ, c, witnessL2]
  have hlo_eq : (firstDerivGlobalBox Φ witnessBox1 P rel1 η ζ 0).lo 0 =
      2 * min (1 - Real.tanh (-2) ^ 2) (1 - Real.tanh 4 ^ 2) +
        3 * min (1 - Real.tanh (-5) ^ 2) (1 - Real.tanh 3 ^ 2) := by
    have hpos_dim : Φ.HasPosDims := by simp [Φ, c]
    let cb1 := hybridBackpropReadoutAvg 1 Φ.dimAt
      (firstDerivLayerStep Φ witnessBox1 P rel1 η ζ 0) (outputWeightMatrix Φ)
    have hcb := hybridBackpropReadoutAvg_one_lo Φ.dimAt
      (firstDerivLayerStep Φ witnessBox1 P rel1 η ζ 0) (outputWeightMatrix Φ) 0
    rw [firstDerivGlobalBox_lo_coordSum Φ witnessBox1 P rel1 η ζ hpos_dim 0 0]
    change (vecPos fun r ↦ ∑ r₀, cb1.coeffX_L 0 r₀ r) ⬝ᵥ witnessBox1.lo +
        (vecNeg fun r ↦ ∑ r₀, cb1.coeffX_L 0 r₀ r) ⬝ᵥ witnessBox1.hi +
        cb1.coeffU_L 0 (Fin.cast Φ.dimAt_zero.symm 0) +
        ∑ r, cb1.coeffBias_L 0 r = _
    have hcast0 : (0 : Fin Φ.inDim).cast Φ.dimAt_zero.symm = r₀ := rfl
    rw [hcast0]
    simp only [cb1, (hcb _ 0).1, (hcb _ _).2.1, (hcb _ 0).2.2]
    simp only [hsum0, hsum1]
    simp only [(hstep_r0 _).1, (hstep_r0 _).2, (hstep_r1 _).1, (hstep_r1 _).2.1,
      (hstep_r1 _).2.2.1, (hstep_r1 _).2.2.2, dotProduct, vecPos_def, vecNeg_def,
      Pi.zero_apply, NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero,
      mul_zero, zero_add]
    simp only [firstDerivLayerStep, firstDerivLayerStepAt, firstDerivHiddenBox, Matrix.of_apply,
      firstDerivBeta0_eq, firstDerivBeta1_eq, firstDerivBeta2_eq, firstDerivBeta4,
      firstDerivAlpha0_eq, firstDerivAlpha1_eq, firstDerivAlpha2_eq, firstDerivAlpha4,
      hjbox0_lo, hjbox0_hi, hjbox1_lo, hjbox1_hi, hjbias0.1, hjbias0.2.1, hjbias0.2.2.1,
      hjbias0.2.2.2, η, ζ, hsing0, hw0, hw1, hp2, hn2, hpm3, hnm3]
    norm_num [Finset.sum_const_zero, hp1, hn1]
    ring
  have hhi_eq : (firstDerivGlobalBox Φ witnessBox1 P rel1 η ζ 0).hi 0 = 5 := by
    have hpos_dim : Φ.HasPosDims := by simp [Φ, c]
    let cb1 := hybridBackpropReadoutAvg 1 Φ.dimAt
      (firstDerivLayerStep Φ witnessBox1 P rel1 η ζ 0) (outputWeightMatrix Φ)
    have hcb := hybridBackpropReadoutAvg_one_hi Φ.dimAt
      (firstDerivLayerStep Φ witnessBox1 P rel1 η ζ 0) (outputWeightMatrix Φ) 0
    rw [firstDerivGlobalBox_hi_coordSum Φ witnessBox1 P rel1 η ζ hpos_dim
      hasDerivAt_tanh_one_sub_sq hη hζ 0 0]
    change (vecPos fun r ↦ ∑ r₀, cb1.coeffX_U 0 r₀ r) ⬝ᵥ witnessBox1.hi +
        (vecNeg fun r ↦ ∑ r₀, cb1.coeffX_U 0 r₀ r) ⬝ᵥ witnessBox1.lo +
        cb1.coeffU_U 0 (Fin.cast Φ.dimAt_zero.symm 0) +
        ∑ r, cb1.coeffBias_U 0 r = _
    have hcast0 : (0 : Fin Φ.inDim).cast Φ.dimAt_zero.symm = r₀ := rfl
    rw [hcast0]
    simp only [cb1, (hcb _ 0).1, (hcb _ _).2.1, (hcb _ 0).2.2]
    simp only [hsum0, hsum1]
    simp only [(hstep_r0 _).1, (hstep_r0 _).2, (hstep_r1 _).1, (hstep_r1 _).2.1,
      (hstep_r1 _).2.2.1, (hstep_r1 _).2.2.2, dotProduct, vecPos_def, vecNeg_def,
      Pi.zero_apply, NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero,
      mul_zero, zero_add]
    simp only [firstDerivLayerStep, firstDerivLayerStepAt, firstDerivHiddenBox, Matrix.of_apply,
      firstDerivBeta0_eq, firstDerivBeta1_eq, firstDerivBeta2_eq, firstDerivBeta4,
      firstDerivAlpha0_eq, firstDerivAlpha1_eq, firstDerivAlpha2_eq, firstDerivAlpha4,
      hjbox0_lo, hjbox0_hi, hjbox1_lo, hjbox1_hi, hjbias0.1, hjbias0.2.1, hjbias0.2.2.1,
      hjbias0.2.2.2, η, ζ, hsing0, hw0, hw1, hp2, hn2, hpm3, hnm3]
    norm_num [Finset.sum_const_zero, hp1, hn1]
    ring
  refine ⟨Φ, witnessBox1, P, rel1, η, ζ, 0, 0, rfl, rfl, rfl,
    by simp [Φ, c], rfl, rfl, hη, hζ, hsound, hbox, ?_, ?_, ?_⟩
  · rw [hlo_eq]; linarith
  · rw [hlo_eq, hval0]
    have hlt4 : Real.tanh 1 ^ 2 < Real.tanh 4 ^ 2 := by nlinarith
    have hlt3 : Real.tanh 1 ^ 2 < Real.tanh 3 ^ 2 := by nlinarith
    have hm0 : min (1 - Real.tanh (-2) ^ 2) (1 - Real.tanh 4 ^ 2) < 1 - Real.tanh 1 ^ 2 :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hm1 : min (1 - Real.tanh (-5) ^ 2) (1 - Real.tanh 3 ^ 2) < 1 - Real.tanh 1 ^ 2 :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    linarith
  · rw [hhi_eq, hval0]; nlinarith

end LemmaB1

end

end Papers.arxiv_2305_10157
