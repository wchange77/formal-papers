module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan,
"Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective",
arXiv:2509.17886, https://arxiv.org/abs/2509.17886.
Original paper copyright (c) 2026 Sunder Ram Krishnan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2509_17886.CurvedNormalModel

import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# One-Parameter Curved Normal Family: Explicit Curvature Correction to the Cramér--Rao Bound

Analytical evaluation of the score moments, $2 \times 2$ jet Gram matrix, Cramér--Rao bound,
Christoffel connection coefficient, second fundamental form, and curvature-corrected variance lower
bound for Section 5, Example 1 ("One-parameter curved normal family", `CRB.tex:965–1071`) of
Sunder Ram Krishnan, *Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry
Perspective* (`CRB.tex`, `arXiv:2509.17886`).

For the Gaussian curve $\mathcal{N}(\theta, 1 + \theta^2)$ ($\theta \in \mathbb{R}$) and the
location-equivariant unbiased estimator $T(x) = x$, we compute closed-form rational expressions in
$\theta$ and $B = 1 + \theta^2$ for:
- all mixed score and centered-error moments (`\label{eq:Itheta}`–`\label{eq:UY1sq}` and
  `CRB.tex:1010–1014`),
- the jet Gram entries $G_{11}, G_{12}, G_{22}$ (`\label{eq:G11}`–`\label{eq:G22}`) and linear
  independence of the jet tuples at orders $m = 1, 2$,
- the ambient error inner products $a_1 = 1/2$ and $a_2 = -\theta / (1 + \theta^2)$,
- the Cramér--Rao lower bound $\mathcal{B}^{(1)}(\theta) = (1 + \theta^2)^2 / (1 + 3\theta^2)$,
  the induced connection coefficient $\Gamma_{11}(\theta)$, the squared second fundamental form
  norm $\|\mathrm{II}(\eta_1, \eta_1)\|^2$, and the error correlation
  $\langle Z_0 s_\theta, \mathrm{II}(\eta_1, \eta_1) \rangle$,
- the explicit curvature-corrected bound $\mathcal{C}^{(1)}(\theta)$,
  its domination by $\mathrm{Var}_\theta[T]$, strict improvement $\mathcal{B}^{(1)}(\theta) <
  \mathcal{C}^{(1)}(\theta)$ for every $\theta \neq 0$, and exact saturation
  $\mathrm{Var}_0[T] = \mathcal{B}^{(1)}(0) = 1$ at $\theta = 0$.

## Main declarations

- `Papers.arxiv_2509_17886.rawFisherInfo_curvedNormal`,
  `Papers.arxiv_2509_17886.integral_rawScore_one_mul_two_curvedNormal`,
  `Papers.arxiv_2509_17886.integral_rawScore_two_sq_curvedNormal`,
  `Papers.arxiv_2509_17886.integral_rawScore_one_cube_curvedNormal`,
  `Papers.arxiv_2509_17886.integral_centered_mul_rawScore_two_curvedNormal`,
  `Papers.arxiv_2509_17886.integral_centered_mul_rawScore_one_sq_curvedNormal`,
  `Papers.arxiv_2509_17886.integral_rawScore_two_mul_one_sq_curvedNormal`,
  `Papers.arxiv_2509_17886.integral_rawScore_one_pow_four_curvedNormal`.
- `Papers.arxiv_2509_17886.jetGram_curvedNormal_00`,
  `Papers.arxiv_2509_17886.jetGram_curvedNormal_01`,
  `Papers.arxiv_2509_17886.jetGram_curvedNormal_10`,
  `Papers.arxiv_2509_17886.jetGram_curvedNormal_11`,
  `Papers.arxiv_2509_17886.det_jetGram_curvedNormal_two`,
  `Papers.arxiv_2509_17886.linearIndependent_jetTuple_curvedNormal_one`,
  `Papers.arxiv_2509_17886.linearIndependent_jetTuple_curvedNormal_two`,
  `Papers.arxiv_2509_17886.integral_centered_mul_rawScore_one_curvedNormal`,
  `Papers.arxiv_2509_17886.inner_ambientError_jet_one_curvedNormal`,
  `Papers.arxiv_2509_17886.inner_ambientError_jet_two_curvedNormal`.
- `Papers.arxiv_2509_17886.jetBound_curvedNormal_one`,
  `Papers.arxiv_2509_17886.scoreImageBound_curvedNormal_one`,
  `Papers.arxiv_2509_17886.scoreBound_curvedNormal_one`,
  `Papers.arxiv_2509_17886.jetBound_curvedNormal_one_lt_variance_of_ne_zero`,
  `Papers.arxiv_2509_17886.inducedConnCoeff_curvedNormal_one`,
  `Papers.arxiv_2509_17886.norm_secondFundVec_curvedNormal_one_sq`,
  `Papers.arxiv_2509_17886.inner_ambientError_secondFundVec_curvedNormal_one`,
  `Papers.arxiv_2509_17886.curvCorrectedBound_curvedNormal_one`,
  `Papers.arxiv_2509_17886.curvCorrectedBound_curvedNormal_le_variance`,
  `Papers.arxiv_2509_17886.jetBound_lt_curvCorrectedBound_curvedNormal_of_ne_zero`,
  `Papers.arxiv_2509_17886.variance_curvedNormal_zero_eq_jetBound`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`, Section 5, Example 1):
- Score and error moment identities `\label{eq:Itheta}`, and `CRB.tex:1010–1014`:
  `rawFisherInfo_curvedNormal`, `integral_rawScore_one_mul_two_curvedNormal`,
  `integral_rawScore_two_sq_curvedNormal`, `integral_rawScore_one_cube_curvedNormal`,
  `integral_centered_mul_rawScore_two_curvedNormal`,
  `integral_centered_mul_rawScore_one_sq_curvedNormal`,
  `integral_rawScore_two_mul_one_sq_curvedNormal`, `integral_rawScore_one_pow_four_curvedNormal`.
- Gram matrix entries `\label{eq:G11}`, `\label{eq:G22}` and error inner
  products `\label{eq:b1b2}` (`CRB.tex:991–1027`):
  `jetGram_curvedNormal_00`, `jetGram_curvedNormal_01`, `jetGram_curvedNormal_10`,
  `jetGram_curvedNormal_11`, `det_jetGram_curvedNormal_two`,
  `linearIndependent_jetTuple_curvedNormal_one`, `linearIndependent_jetTuple_curvedNormal_two`,
  `integral_centered_mul_rawScore_one_curvedNormal`, `inner_ambientError_jet_one_curvedNormal`,
  `inner_ambientError_jet_two_curvedNormal`.
- Cramér--Rao bound, Christoffel coefficient, second fundamental form `\label{eq:IInorm}`, and
  curvature-corrected bound `\label{eq:curv-corr-m1}` (`CRB.tex:1029–1070`):
  `jetBound_curvedNormal_one`, `scoreImageBound_curvedNormal_one`, `scoreBound_curvedNormal_one`,
  `jetBound_curvedNormal_one_lt_variance_of_ne_zero`, `inducedConnCoeff_curvedNormal_one`,
  `norm_secondFundVec_curvedNormal_one_sq`, `inner_ambientError_secondFundVec_curvedNormal_one`,
  `curvCorrectedBound_curvedNormal_one`, `curvCorrectedBound_curvedNormal_le_variance`,
  `jetBound_lt_curvCorrectedBound_curvedNormal_of_ne_zero`,
  `variance_curvedNormal_zero_eq_jetBound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory Combinatorics Filter
open scoped InnerProductSpace Matrix Topology ENNReal NNReal Submodule

/-! ### 1. Exact score and centered-error moment identities (`eq:Itheta`--`eq:UY1sq`) -/

private theorem integral_curvedNormal_of_centered_poly8 {θ c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ}
    {g : ℝ → ℝ} (hval : ∀ x, g x = c₀ + c₁ * (x - θ) + c₂ * (x - θ) ^ 2 +
      c₃ * (x - θ) ^ 3 + c₄ * (x - θ) ^ 4 + c₅ * (x - θ) ^ 5 + c₆ * (x - θ) ^ 6 +
      c₇ * (x - θ) ^ 7 + c₈ * (x - θ) ^ 8) {res : ℝ}
    (hres : c₀ + c₂ * (1 + θ ^ 2) + 3 * c₄ * (1 + θ ^ 2) ^ 2 +
      15 * c₆ * (1 + θ ^ 2) ^ 3 + 105 * c₈ * (1 + θ ^ 2) ^ 4 = res) :
    ∫ x, g x ∂(densityMeasure volume curvedNormalDensity θ) = res := by
  rw [integral_eq_of_centered_poly8 hval, hres]

/-- Fisher information of the curved normal family:
$$\mathcal{I}(\theta) = \mathbb{E}_\theta[Y_1^2] = \frac{1 + 3\theta^2}{(1 + \theta^2)^2}.$$ -/
theorem rawFisherInfo_curvedNormal (θ : ℝ) :
    rawFisherInfo volume curvedNormalDensity θ = (1 + 3 * θ ^ 2) / (1 + θ ^ 2) ^ 2 := by
  rw [rawFisherInfo_def]
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  refine integral_curvedNormal_of_centered_poly8
    (c₀ := θ ^ 2 / (1 + θ ^ 2) ^ 2) (c₁ := -2 * θ / (1 + θ ^ 2) ^ 2)
    (c₂ := (1 - θ ^ 2) / (1 + θ ^ 2) ^ 3) (c₃ := 2 * θ / (1 + θ ^ 2) ^ 3)
    (c₄ := θ ^ 2 / (1 + θ ^ 2) ^ 4) (c₅ := 0) (c₆ := 0) (c₇ := 0) (c₈ := 0)
    (fun x ↦ by rw [rawScore_curvedNormal_one, curvedNormalVar_def]; field_simp; ring)
    (by field_simp; ring)

/-- Cross-moment of the first and second raw scores:
$$\mathbb{E}_\theta[Y_1 Y_2] = -\frac{2\theta(1 + 5\theta^2)}{(1 + \theta^2)^3}.$$ -/
theorem integral_rawScore_one_mul_two_curvedNormal (θ : ℝ) :
    ∫ x, rawScore curvedNormalDensity 1 θ x * rawScore curvedNormalDensity 2 θ x
      ∂(densityMeasure volume curvedNormalDensity θ) =
      -2 * θ * (1 + 5 * θ ^ 2) / (1 + θ ^ 2) ^ 3 := by
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  refine integral_curvedNormal_of_centered_poly8
    (c₀ := 2 * θ / (1 + θ ^ 2) ^ 3) (c₁ := (-2 + 4 * θ ^ 2) / (1 + θ ^ 2) ^ 3)
    (c₂ := (-7 * θ - θ ^ 3) / (1 + θ ^ 2) ^ 4) (c₃ := (1 - 7 * θ ^ 2) / (1 + θ ^ 2) ^ 4)
    (c₄ := θ * (1 - 3 * θ ^ 2) / (1 + θ ^ 2) ^ 5) (c₅ := 0) (c₆ := 0) (c₇ := 0) (c₈ := 0)
    (fun x ↦ by
      rw [rawScore_curvedNormal_one, rawScore_curvedNormal_two, curvedNormalVar_def]
      field_simp; ring)
    (by field_simp; ring)

/-- Second moment of the second-order raw score:
$$\mathbb{E}_\theta[Y_2^2] = \frac{3 + 10\theta^2 + 43\theta^4}{(1 + \theta^2)^4}.$$ -/
theorem integral_rawScore_two_sq_curvedNormal (θ : ℝ) :
    ∫ x, rawScore curvedNormalDensity 2 θ x ^ 2
      ∂(densityMeasure volume curvedNormalDensity θ) =
      (3 + 10 * θ ^ 2 + 43 * θ ^ 4) / (1 + θ ^ 2) ^ 4 := by
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  refine integral_curvedNormal_of_centered_poly8
    (c₀ := 4 / (1 + θ ^ 2) ^ 4) (c₁ := 16 * θ / (1 + θ ^ 2) ^ 4)
    (c₂ := (-4 + 28 * θ ^ 2 + 16 * θ ^ 4) / (1 + θ ^ 2) ^ 5)
    (c₃ := -8 * θ * (1 - 3 * θ ^ 2) / (1 + θ ^ 2) ^ 5)
    (c₄ := (1 - 3 * θ ^ 2) ^ 2 / (1 + θ ^ 2) ^ 6) (c₅ := 0) (c₆ := 0) (c₇ := 0) (c₈ := 0)
    (fun x ↦ by rw [rawScore_curvedNormal_two, curvedNormalVar_def]; field_simp; ring)
    (by field_simp; ring)

/-- Third moment of the first-order raw score:
$$\mathbb{E}_\theta[Y_1^3] = \frac{6\theta + 14\theta^3}{(1 + \theta^2)^3}.$$ -/
theorem integral_rawScore_one_cube_curvedNormal (θ : ℝ) :
    ∫ x, rawScore curvedNormalDensity 1 θ x ^ 3
      ∂(densityMeasure volume curvedNormalDensity θ) =
      (6 * θ + 14 * θ ^ 3) / (1 + θ ^ 2) ^ 3 := by
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  refine integral_curvedNormal_of_centered_poly8
    (c₀ := -θ ^ 3 / (1 + θ ^ 2) ^ 3) (c₁ := 3 * θ ^ 2 / (1 + θ ^ 2) ^ 3)
    (c₂ := -3 * θ / (1 + θ ^ 2) ^ 4) (c₃ := (1 - 5 * θ ^ 2) / (1 + θ ^ 2) ^ 4)
    (c₄ := 3 * θ / (1 + θ ^ 2) ^ 5) (c₅ := 3 * θ ^ 2 / (1 + θ ^ 2) ^ 5)
    (c₆ := θ ^ 3 / (1 + θ ^ 2) ^ 6) (c₇ := 0) (c₈ := 0)
    (fun x ↦ by rw [rawScore_curvedNormal_one, curvedNormalVar_def]; field_simp; ring)
    (by field_simp; ring)

/-- Correlation between the centered error $U = x - \theta$ and $Y_2$:
$$\mathbb{E}_\theta[(X - \theta) Y_2] = -\frac{4\theta}{1 + \theta^2}.$$ -/
theorem integral_centered_mul_rawScore_two_curvedNormal (θ : ℝ) :
    ∫ x, (x - θ) * rawScore curvedNormalDensity 2 θ x
      ∂(densityMeasure volume curvedNormalDensity θ) = -4 * θ / (1 + θ ^ 2) := by
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  refine integral_curvedNormal_of_centered_poly8
    (c₀ := 0) (c₁ := -2 / (1 + θ ^ 2) ^ 2) (c₂ := -4 * θ / (1 + θ ^ 2) ^ 2)
    (c₃ := (1 - 3 * θ ^ 2) / (1 + θ ^ 2) ^ 3) (c₄ := 0) (c₅ := 0) (c₆ := 0) (c₇ := 0) (c₈ := 0)
    (fun x ↦ by rw [rawScore_curvedNormal_two, curvedNormalVar_def]; ring)
    (by field_simp; ring)

/-- Correlation between the centered error $U = x - \theta$ and $Y_1^2$:
$$\mathbb{E}_\theta[(X - \theta) Y_1^2] = \frac{4\theta}{1 + \theta^2}.$$ -/
theorem integral_centered_mul_rawScore_one_sq_curvedNormal (θ : ℝ) :
    ∫ x, (x - θ) * rawScore curvedNormalDensity 1 θ x ^ 2
      ∂(densityMeasure volume curvedNormalDensity θ) = 4 * θ / (1 + θ ^ 2) := by
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  refine integral_curvedNormal_of_centered_poly8
    (c₀ := 0) (c₁ := θ ^ 2 / (1 + θ ^ 2) ^ 2) (c₂ := -2 * θ / (1 + θ ^ 2) ^ 2)
    (c₃ := (1 - θ ^ 2) / (1 + θ ^ 2) ^ 3) (c₄ := 2 * θ / (1 + θ ^ 2) ^ 3)
    (c₅ := θ ^ 2 / (1 + θ ^ 2) ^ 4) (c₆ := 0) (c₇ := 0) (c₈ := 0)
    (fun x ↦ by rw [rawScore_curvedNormal_one, curvedNormalVar_def]; field_simp; ring)
    (by field_simp; ring)

/-- Mixed moment $\mathbb{E}_\theta[Y_2 Y_1^2]$ of the curved normal family (`CRB.tex:1010–1011`):
$$\mathbb{E}_\theta[Y_2 Y_1^2] = \frac{-55\theta^4 - 18\theta^2 + 1}{(1 + \theta^2)^4}.$$ -/
theorem integral_rawScore_two_mul_one_sq_curvedNormal (θ : ℝ) :
    ∫ x, rawScore curvedNormalDensity 2 θ x * rawScore curvedNormalDensity 1 θ x ^ 2
      ∂(densityMeasure volume curvedNormalDensity θ) =
      (-55 * θ ^ 4 - 18 * θ ^ 2 + 1) / (1 + θ ^ 2) ^ 4 := by
  let B := 1 + θ ^ 2
  rw [integral_eq_of_centered_poly8
    (c₀ := -2 * θ ^ 2 / B ^ 4)
    (c₁ := (4 * θ - 4 * θ ^ 3) / B ^ 4)
    (c₂ := (-2 + 11 * θ ^ 2 + 5 * θ ^ 4) / B ^ 5)
    (c₃ := (-10 * θ + 10 * θ ^ 3) / B ^ 5)
    (c₄ := (1 - 14 * θ ^ 2 - 5 * θ ^ 4) / B ^ 6)
    (c₅ := (2 * θ - 10 * θ ^ 3) / B ^ 6)
    (c₆ := (θ ^ 2 - 3 * θ ^ 4) / B ^ 7) (c₇ := 0) (c₈ := 0)
    (fun x ↦ by
      dsimp only [B]
      have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
      rw [rawScore_curvedNormal_one, rawScore_curvedNormal_two, curvedNormalVar_def]
      field_simp; ring)]
  dsimp only [B]
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Fourth moment of the first-order raw score of the curved normal family (`CRB.tex:1013–1014`):
$$\mathbb{E}_\theta[Y_1^4] = \frac{3(41\theta^4 + 22\theta^2 + 1)}{(1 + \theta^2)^4}.$$ -/
theorem integral_rawScore_one_pow_four_curvedNormal (θ : ℝ) :
    ∫ x, rawScore curvedNormalDensity 1 θ x ^ 4
      ∂(densityMeasure volume curvedNormalDensity θ) =
      3 * (41 * θ ^ 4 + 22 * θ ^ 2 + 1) / (1 + θ ^ 2) ^ 4 := by
  let B := 1 + θ ^ 2
  rw [integral_eq_of_centered_poly8
    (c₀ := θ ^ 4 / B ^ 4)
    (c₁ := -4 * θ ^ 3 / B ^ 4)
    (c₂ := (6 * θ ^ 2 + 2 * θ ^ 4) / B ^ 5)
    (c₃ := (-4 * θ + 8 * θ ^ 3) / B ^ 5)
    (c₄ := (1 - 10 * θ ^ 2 - 5 * θ ^ 4) / B ^ 6)
    (c₅ := (4 * θ - 8 * θ ^ 3) / B ^ 6)
    (c₆ := (6 * θ ^ 2 + 2 * θ ^ 4) / B ^ 7)
    (c₇ := 4 * θ ^ 3 / B ^ 7)
    (c₈ := θ ^ 4 / B ^ 8)
    (fun x ↦ by
      dsimp only [B]
      have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
      rw [rawScore_curvedNormal_one, curvedNormalVar_def]
      field_simp; ring)]
  dsimp only [B]
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-! ### 2. Jet Gram matrix, linear independence, and ambient-error inner products -/

/-- Top-left entry $G_{11}(\theta) = \langle \eta_1, \eta_1 \rangle$ of the curved normal jet Gram
matrix:
$$G_{11}(\theta) = \frac{1 + 3\theta^2}{4(1 + \theta^2)^2}.$$ -/
theorem jetGram_curvedNormal_00 (θ : ℝ) :
    jetGram volume curvedNormalDensity 2 θ 0 0 =
      (1 + 3 * θ ^ 2) / (4 * (1 + θ ^ 2) ^ 2) := by
  rw [jetGram_apply, Fin.val_zero, zero_add,
    inner_jetLp_one_self (isRegularStatisticalModel_curvedNormal θ) (by decide),
    rawFisherInfo_curvedNormal]
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- Off-diagonal entry $G_{12}(\theta) = \langle \eta_1, \eta_2 \rangle$ of the curved normal jet
Gram matrix:
$$G_{12}(\theta) = \frac{\theta(1 - 3\theta^2)}{4(1 + \theta^2)^3}.$$ -/
theorem jetGram_curvedNormal_01 (θ : ℝ) :
    jetGram volume curvedNormalDensity 2 θ 0 1 =
      θ * (1 - 3 * θ ^ 2) / (4 * (1 + θ ^ 2) ^ 3) := by
  have hM := isRegularStatisticalModel_curvedNormal θ
  have h12 : Integrable (fun x ↦ rawScore curvedNormalDensity 1 θ x *
      rawScore curvedNormalDensity 2 θ x) (densityMeasure volume curvedNormalDensity θ) :=
    (hM.memLp_rawScore 1 le_rfl (by decide)).integrable_mul
      (hM.memLp_rawScore 2 (by decide) le_rfl)
  have h13 : Integrable (fun x ↦ rawScore curvedNormalDensity 1 θ x ^ 3)
      (densityMeasure volume curvedNormalDensity θ) :=
    integrable_of_poly_curvedNormal θ (curvedNormalScoreOnePoly θ ^ 3)
      (fun x ↦ by simp [Polynomial.eval_pow, eval_curvedNormalScoreOnePoly])
  rw [jetGram_two_zero_one hM le_rfl h12 h13,
    integral_rawScore_one_mul_two_curvedNormal, integral_rawScore_one_cube_curvedNormal]
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Symmetric off-diagonal entry $G_{21}(\theta) = G_{12}(\theta)$ of the curved normal jet Gram
matrix. -/
theorem jetGram_curvedNormal_10 (θ : ℝ) :
    jetGram volume curvedNormalDensity 2 θ 1 0 =
      θ * (1 - 3 * θ ^ 2) / (4 * (1 + θ ^ 2) ^ 3) := by
  rw [jetGram_apply, real_inner_comm, ← jetGram_apply (m := 2) (i := 0) (j := 1),
    jetGram_curvedNormal_01]

/-- Bottom-right entry $G_{22}(\theta) = \langle \eta_2, \eta_2 \rangle$ of the curved normal jet
Gram matrix:
$$G_{22}(\theta) = \frac{19 + 34\theta^2 + 75\theta^4}{16(1 + \theta^2)^4}.$$ -/
theorem jetGram_curvedNormal_11 (θ : ℝ) :
    jetGram volume curvedNormalDensity 2 θ 1 1 =
      (19 + 34 * θ ^ 2 + 75 * θ ^ 4) / (16 * (1 + θ ^ 2) ^ 4) := by
  have hM := isRegularStatisticalModel_curvedNormal θ
  have h22 : Integrable (fun x ↦ rawScore curvedNormalDensity 2 θ x ^ 2)
      (densityMeasure volume curvedNormalDensity θ) :=
    (hM.memLp_rawScore 2 (by decide) le_rfl).integrable_sq
  have h211 : Integrable (fun x ↦ rawScore curvedNormalDensity 2 θ x *
      rawScore curvedNormalDensity 1 θ x ^ 2) (densityMeasure volume curvedNormalDensity θ) :=
    integrable_of_poly_curvedNormal θ
      (curvedNormalScoreTwoPoly θ * curvedNormalScoreOnePoly θ ^ 2)
      (fun x ↦ by
        simp [Polynomial.eval_mul, Polynomial.eval_pow, eval_curvedNormalScoreOnePoly,
          eval_curvedNormalScoreTwoPoly])
  have h14 : Integrable (fun x ↦ rawScore curvedNormalDensity 1 θ x ^ 4)
      (densityMeasure volume curvedNormalDensity θ) :=
    integrable_of_poly_curvedNormal θ (curvedNormalScoreOnePoly θ ^ 4)
      (fun x ↦ by simp [Polynomial.eval_pow, eval_curvedNormalScoreOnePoly])
  rw [jetGram_two_one_one hM le_rfl h22 h211 h14,
    integral_rawScore_two_sq_curvedNormal, integral_rawScore_two_mul_one_sq_curvedNormal,
    integral_rawScore_one_pow_four_curvedNormal]
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Determinant of the $2 \times 2$ curved normal jet Gram matrix:
$$\det G(\theta) = \frac{189\theta^6 + 201\theta^4 + 87\theta^2 + 19}{64(1 + \theta^2)^6}.$$ -/
theorem det_jetGram_curvedNormal_two (θ : ℝ) :
    (jetGram volume curvedNormalDensity 2 θ).det =
      (189 * θ ^ 6 + 201 * θ ^ 4 + 87 * θ ^ 2 + 19) / (64 * (1 + θ ^ 2) ^ 6) := by
  rw [Matrix.det_fin_two, jetGram_curvedNormal_00, jetGram_curvedNormal_01,
    jetGram_curvedNormal_10, jetGram_curvedNormal_11]
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- The first-order jet tuple $(\eta_1(\theta))$ of the curved normal family is linearly
independent over $\mathbb{R}$ for every $\theta \in \mathbb{R}$. -/
theorem linearIndependent_jetTuple_curvedNormal_one (θ : ℝ) :
    LinearIndependent ℝ (jetTuple volume curvedNormalDensity 1 θ) :=
  linearIndependent_jetTuple_one_of_unbiased (isRegularStatisticalModel_curvedNormal θ) (by decide)
    (isUnbiasedRegularEstimator_curvedNormal θ)

/-- The second-order jet tuple $(\eta_1(\theta), \eta_2(\theta))$ of the curved normal family is
linearly independent over $\mathbb{R}$ for every $\theta \in \mathbb{R}$. -/
theorem linearIndependent_jetTuple_curvedNormal_two (θ : ℝ) :
    LinearIndependent ℝ (jetTuple volume curvedNormalDensity 2 θ) := by
  refine Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ) ?_
  rw [← jetGram_def, det_jetGram_curvedNormal_two]
  positivity

/-- Unit correlation $\mathbb{E}_\theta[Z_0 Y_1] = 1$ between the centered error $Z_0 = x - \theta$
and the first-order score (`CRB.tex:1027`). -/
theorem integral_centered_mul_rawScore_one_curvedNormal (θ : ℝ) :
    ∫ x, (x - θ) * rawScore curvedNormalDensity 1 θ x
      ∂(densityMeasure volume curvedNormalDensity θ) = 1 := by
  simpa only [centeredError_apply, curvedNormalEstimator_apply] using
    integral_centeredError_mul_rawScore_one (isRegularStatisticalModel_curvedNormal θ) (by decide)
      (isUnbiasedRegularEstimator_curvedNormal θ)

/-- Ambient inner product $a_1 = \langle Z_0 s_\theta, \eta_1 \rangle = \frac{1}{2}$. -/
theorem inner_ambientError_jet_one_curvedNormal (θ : ℝ) :
    ⟪ambientErrorLp volume curvedNormalDensity curvedNormalEstimator θ,
      jetLp volume curvedNormalDensity 1 θ⟫_ℝ = 1 / 2 :=
  inner_ambientErrorLp_jetLp_one (isRegularStatisticalModel_curvedNormal θ) (by decide)
    (isUnbiasedRegularEstimator_curvedNormal θ)

/-- Ambient inner product $a_2 = \langle Z_0 s_\theta, \eta_2 \rangle =
-\frac{\theta}{1+\theta^2}$. -/
theorem inner_ambientError_jet_two_curvedNormal (θ : ℝ) :
    ⟪ambientErrorLp volume curvedNormalDensity curvedNormalEstimator θ,
      jetLp volume curvedNormalDensity 2 θ⟫_ℝ = -θ / (1 + θ ^ 2) := by
  have hM := isRegularStatisticalModel_curvedNormal θ
  have hT := isUnbiasedRegularEstimator_curvedNormal θ
  rw [L2.inner_def]
  have hint_eq : ∫ x, ⟪(ambientErrorLp volume curvedNormalDensity curvedNormalEstimator θ :
        ℝ → ℝ) x, (jetLp volume curvedNormalDensity 2 θ : ℝ → ℝ) x⟫_ℝ ∂volume =
      ∫ x, curvedNormalDensity θ x *
        ((1 / 4 : ℝ) * ((x - θ) * rawScore curvedNormalDensity 1 θ x ^ 2) +
          (1 / 2 : ℝ) * ((x - θ) * rawScore curvedNormalDensity 2 θ x)) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ambientErrorLp (hT.memLp_ambientErrorFun hM), coeFn_jetLp_two hM le_rfl]
      with x hx_err hx_jet
    rw [hx_err, hx_jet]
    simp only [RCLike.inner_apply, conj_trivial, ambientErrorFun_apply,
      curvedNormalEstimator_apply, sqrtDensity_apply]
    calc
      √(curvedNormalDensity θ x) *
          (1 / 4 * rawScore curvedNormalDensity 1 θ x ^ 2 +
            1 / 2 * rawScore curvedNormalDensity 2 θ x) *
        ((x - θ) * √(curvedNormalDensity θ x))
        = (√(curvedNormalDensity θ x) * √(curvedNormalDensity θ x)) *
            ((1 / 4 : ℝ) * ((x - θ) * rawScore curvedNormalDensity 1 θ x ^ 2) +
              (1 / 2 : ℝ) * ((x - θ) * rawScore curvedNormalDensity 2 θ x)) := by ring
      _ = curvedNormalDensity θ x *
            ((1 / 4 : ℝ) * ((x - θ) * rawScore curvedNormalDensity 1 θ x ^ 2) +
              (1 / 2 : ℝ) * ((x - θ) * rawScore curvedNormalDensity 2 θ x)) := by
          rw [Real.mul_self_sqrt (curvedNormalDensity_pos θ x).le]
  rw [hint_eq, ← integral_densityMeasure hM]
  have hU12 : Integrable (fun x ↦ (x - θ) * rawScore curvedNormalDensity 1 θ x ^ 2)
      (densityMeasure volume curvedNormalDensity θ) :=
    integrable_of_poly_curvedNormal θ
      ((Polynomial.X - Polynomial.C θ) * curvedNormalScoreOnePoly θ ^ 2)
      (fun x ↦ by
        simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
          eval_curvedNormalScoreOnePoly])
  have hU2 : Integrable (fun x ↦ (x - θ) * rawScore curvedNormalDensity 2 θ x)
      (densityMeasure volume curvedNormalDensity θ) :=
    ((hT.memLp_centeredError hM).integrable_mul (hM.memLp_rawScore 2 (by decide) le_rfl)).congr
      (Filter.Eventually.of_forall fun x ↦ by
        simp [centeredError_apply, curvedNormalEstimator_apply])
  rw [integral_add (hU12.const_mul (1 / 4 : ℝ)) (hU2.const_mul (1 / 2 : ℝ)),
    integral_const_mul, integral_const_mul,
    integral_centered_mul_rawScore_one_sq_curvedNormal,
    integral_centered_mul_rawScore_two_curvedNormal]
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-! ### 3. Cramér--Rao bound, connection, second fundamental form, and curvature correction -/

/-- First-order jet-subspace Cramér--Rao bound $\mathcal{B}^{(1)}_{\mathrm{jet}}(\theta)$ for the
curved normal family (`CRB.tex:1031–1033`):
$$\mathcal{B}^{(1)}_{\mathrm{jet}}(\theta) = \frac{(1 + \theta^2)^2}{1 + 3\theta^2}.$$ -/
theorem jetBound_curvedNormal_one (θ : ℝ) :
    jetBound volume curvedNormalDensity curvedNormalEstimator 1 θ =
      (1 + θ ^ 2) ^ 2 / (1 + 3 * θ ^ 2) := by
  rw [jetBound_one_eq_inv_rawFisherInfo (isRegularStatisticalModel_curvedNormal θ) (by decide)
      (isUnbiasedRegularEstimator_curvedNormal θ),
    rawFisherInfo_curvedNormal]
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  have hI : (1 + 3 * θ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- First-order score-image Cramér--Rao bound $\mathcal{B}^{(1)}_{\mathrm{score}}(\theta)$ for the
curved normal family (`CRB.tex:1031–1033`). -/
theorem scoreImageBound_curvedNormal_one (θ : ℝ) :
    scoreImageBound volume curvedNormalDensity curvedNormalEstimator 1 θ =
      (1 + θ ^ 2) ^ 2 / (1 + 3 * θ ^ 2) := by
  rw [← jetBound_one_eq_scoreImageBound_one (isRegularStatisticalModel_curvedNormal θ) (by decide)
      curvedNormalEstimator,
    jetBound_curvedNormal_one]

/-- First-order score-subspace Cramér--Rao bound $\mathcal{B}^{(1)}(\theta)$ in $L^2(P_\theta)$ for
the curved normal family (`CRB.tex:1031–1033`). -/
theorem scoreBound_curvedNormal_one (θ : ℝ) :
    scoreBound volume curvedNormalDensity curvedNormalEstimator 1 θ =
      (1 + θ ^ 2) ^ 2 / (1 + 3 * θ ^ 2) := by
  rw [scoreBound_eq_scoreImageBound (isRegularStatisticalModel_curvedNormal θ)
      (isUnbiasedRegularEstimator_curvedNormal θ) (by decide),
    scoreImageBound_curvedNormal_one]

/-- For every $\theta \neq 0$, the estimator $T(x) = x$ is strictly inefficient at first order:
$\mathcal{B}^{(1)}(\theta) < \mathrm{Var}_\theta[T]$ (`CRB.tex:930, 1031–1033`). -/
theorem jetBound_curvedNormal_one_lt_variance_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    jetBound volume curvedNormalDensity curvedNormalEstimator 1 θ <
      Var[curvedNormalEstimator; densityMeasure volume curvedNormalDensity θ] := by
  rw [jetBound_curvedNormal_one, variance_curvedNormalEstimator, div_lt_iff₀ (by positivity)]
  have hsq : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ
  nlinarith

/-- Induced connection (Christoffel) coefficient $\Gamma_{11}(\theta)$ of the curved normal family
(`CRB.tex:1037–1039`):
$$\Gamma_{11}(\theta) = \frac{G_{12}(\theta)}{G_{11}(\theta)} =
  \frac{-3\theta^3 + \theta}{3\theta^4 + 4\theta^2 + 1}.$$ -/
theorem inducedConnCoeff_curvedNormal_one (θ : ℝ) :
    inducedConnCoeff volume curvedNormalDensity 1 θ 0 =
      (-3 * θ ^ 3 + θ) / (3 * θ ^ 4 + 4 * θ ^ 2 + 1) := by
  rw [inducedConnCoeff_one (linearIndependent_jetTuple_curvedNormal_one θ), real_inner_comm]
  have h12 := jetGram_curvedNormal_01 θ
  have h11 := jetGram_curvedNormal_00 θ
  rw [jetGram_apply, Fin.val_zero, zero_add, Fin.val_one] at h12
  rw [jetGram_apply, Fin.val_zero, zero_add] at h11
  rw [h12, h11]
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  have hI : (1 + 3 * θ ^ 2 : ℝ) ≠ 0 := by positivity
  have hD : (3 * θ ^ 4 + 4 * θ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Squared $L^2(\mu)$-norm of the second fundamental form $\mathrm{II}(\eta_1, \eta_1)$ for the
curved normal family:
$$\|\mathrm{II}(\eta_1, \eta_1)\|^2 =
  \frac{189\theta^6 + 201\theta^4 + 87\theta^2 + 19}
  {48\theta^{10} + 208\theta^8 + 352\theta^6 + 288\theta^4 + 112\theta^2 + 16}.$$ -/
theorem norm_secondFundVec_curvedNormal_one_sq (θ : ℝ) :
    ‖secondFundVec volume curvedNormalDensity 1 θ‖ ^ 2 =
      (189 * θ ^ 6 + 201 * θ ^ 4 + 87 * θ ^ 2 + 19) /
        (48 * θ ^ 10 + 208 * θ ^ 8 + 352 * θ ^ 6 + 288 * θ ^ 4 + 112 * θ ^ 2 + 16) := by
  rw [← real_inner_self_eq_norm_sq, secondFundVec_def, Fin.sum_univ_one, jetTuple_apply,
    Fin.val_zero, zero_add, show (1 + 1 : ℕ) = 2 from rfl,
    inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  rw [real_inner_comm (jetLp volume curvedNormalDensity 1 θ)
    (jetLp volume curvedNormalDensity 2 θ)]
  have h11 := jetGram_curvedNormal_00 θ
  have h12 := jetGram_curvedNormal_01 θ
  have h22 := jetGram_curvedNormal_11 θ
  rw [jetGram_apply, Fin.val_zero, zero_add] at h11
  rw [jetGram_apply, Fin.val_zero, zero_add, Fin.val_one, show (1 + 1 : ℕ) = 2 from rfl] at h12
  rw [jetGram_apply, Fin.val_one, show (1 + 1 : ℕ) = 2 from rfl] at h22
  rw [h22, h12, h11, inducedConnCoeff_curvedNormal_one]
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  have hD1 : (3 * θ ^ 4 + 4 * θ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  have hD2 : (48 * θ ^ 10 + 208 * θ ^ 8 + 352 * θ ^ 6 + 288 * θ ^ 4 + 112 * θ ^ 2 + 16 : ℝ) ≠ 0 :=
    by positivity
  field_simp; ring

/-- Ambient inner product between the centered estimation error $Z_0 s_\theta$ and the second
fundamental form $\mathrm{II}(\eta_1, \eta_1)$:
$$\langle Z_0 s_\theta, \mathrm{II}(\eta_1, \eta_1) \rangle = -\frac{3\theta}{2(3\theta^2 + 1)}.$$
-/
theorem inner_ambientError_secondFundVec_curvedNormal_one (θ : ℝ) :
    ⟪ambientErrorLp volume curvedNormalDensity curvedNormalEstimator θ,
      secondFundVec volume curvedNormalDensity 1 θ⟫_ℝ =
      -3 * θ / (2 * (3 * θ ^ 2 + 1)) := by
  rw [secondFundVec_def, Fin.sum_univ_one, jetTuple_apply, Fin.val_zero, zero_add,
    inner_sub_right, inner_smul_right,
    inner_ambientError_jet_two_curvedNormal, inner_ambientError_jet_one_curvedNormal,
    inducedConnCoeff_curvedNormal_one]
  have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  have hD1 : (3 * θ ^ 4 + 4 * θ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  have hD2 : (3 * θ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Explicit closed form of the $m = 1$ curvature-corrected variance lower bound for the curved
normal family:
$$\mathcal{C}^{(1)}(\theta) = \frac{(1 + \theta^2)^2}{1 + 3\theta^2} +
  \frac{36\theta^2(\theta^8 + 4\theta^6 + 6\theta^4 + 4\theta^2 + 1)}
  {567\theta^8 + 792\theta^6 + 462\theta^4 + 144\theta^2 + 19}.$$ -/
theorem curvCorrectedBound_curvedNormal_one (θ : ℝ) :
    curvCorrectedBound volume curvedNormalDensity curvedNormalEstimator 1 θ =
      (1 + θ ^ 2) ^ 2 / (1 + 3 * θ ^ 2) +
        36 * θ ^ 2 * (θ ^ 8 + 4 * θ ^ 6 + 6 * θ ^ 4 + 4 * θ ^ 2 + 1) /
          (567 * θ ^ 8 + 792 * θ ^ 6 + 462 * θ ^ 4 + 144 * θ ^ 2 + 19) := by
  rw [curvCorrectedBound_one_eq (isRegularStatisticalModel_curvedNormal θ) (by decide)
      (isUnbiasedRegularEstimator_curvedNormal θ),
    ← jetBound_one_eq_inv_rawFisherInfo (isRegularStatisticalModel_curvedNormal θ) (by decide)
      (isUnbiasedRegularEstimator_curvedNormal θ),
    jetBound_curvedNormal_one, inner_ambientError_secondFundVec_curvedNormal_one,
    norm_secondFundVec_curvedNormal_one_sq]
  congr 1
  have hD1 : (3 * θ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  have hN : (189 * θ ^ 6 + 201 * θ ^ 4 + 87 * θ ^ 2 + 19 : ℝ) ≠ 0 := by positivity
  have hD2 : (48 * θ ^ 10 + 208 * θ ^ 8 + 352 * θ ^ 6 + 288 * θ ^ 4 + 112 * θ ^ 2 + 16 : ℝ) ≠ 0 :=
    by positivity
  have hD3 : (567 * θ ^ 8 + 792 * θ ^ 6 + 462 * θ ^ 4 + 144 * θ ^ 2 + 19 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- The curvature-corrected lower bound $\mathcal{C}^{(1)}(\theta)$ bounds the variance of
$T(x) = x$ from below for every $\theta \in \mathbb{R}$. -/
theorem curvCorrectedBound_curvedNormal_le_variance (θ : ℝ) :
    curvCorrectedBound volume curvedNormalDensity curvedNormalEstimator 1 θ ≤
      Var[curvedNormalEstimator; densityMeasure volume curvedNormalDensity θ] :=
  variance_ge_curvCorrectedBound (isRegularStatisticalModel_curvedNormal θ)
    (isUnbiasedRegularEstimator_curvedNormal θ) (linearIndependent_jetTuple_curvedNormal_one θ)

/-- For every $\theta \neq 0$, the $m = 1$ curvature correction yields a strictly sharper variance
lower bound than the Cramér--Rao bound $\mathcal{B}^{(1)}(\theta)$ (`CRB.tex:1070`). -/
theorem jetBound_lt_curvCorrectedBound_curvedNormal_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    jetBound volume curvedNormalDensity curvedNormalEstimator 1 θ <
      curvCorrectedBound volume curvedNormalDensity curvedNormalEstimator 1 θ := by
  rw [curvCorrectedBound_curvedNormal_one, jetBound_curvedNormal_one]
  refine lt_add_of_pos_right _ ?_
  have hsq : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ
  positivity

/-- At $\theta = 0$, the estimator variance $\mathrm{Var}_0[T]$ already saturates the Cramér--Rao
bound $\mathcal{B}^{(1)}(0) = 1$ (`CRB.tex:1070`). -/
theorem variance_curvedNormal_zero_eq_jetBound :
    Var[curvedNormalEstimator; densityMeasure volume curvedNormalDensity 0] =
      jetBound volume curvedNormalDensity curvedNormalEstimator 1 0 ∧
      jetBound volume curvedNormalDensity curvedNormalEstimator 1 0 = 1 := by
  rw [variance_curvedNormalEstimator, jetBound_curvedNormal_one]
  norm_num

end Papers.arxiv_2509_17886
