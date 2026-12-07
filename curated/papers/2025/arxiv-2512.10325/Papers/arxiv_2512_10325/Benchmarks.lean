module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Alemanno, "Residual subspace
   evolution strategies for nonlinear inverse problems", arXiv:2512.10325 (v1),
   https://arxiv.org/abs/2512.10325v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10325.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Papers.arxiv_2512_10325.Descent
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytical Properties of the RSES Benchmark Models

This module formalizes the deterministic mathematical structures and analytical properties of the
forward models studied in Section 3 of Alemanno (2025), and provides a
concrete non-degenerate intended-domain verification of the subspace descent theorem.

## Main declarations

- `Papers.arxiv_2512_10325.linearBenchmarkA`,
  `Papers.arxiv_2512_10325.linearBenchmarkXStar`,
  `Papers.arxiv_2512_10325.linearBenchmarkF`: the ill-conditioned `2 × 2` linear system
  (`eq:linear_system`) with `det A = -1` and unique solution `x_* = (1, 1)ᵀ`.
- `Papers.arxiv_2512_10325.rsesStep_linearBenchmark_strict_descent`: concrete intended-domain
  witness showing `rsesStep` achieves strict residual energy decrease on `linearBenchmarkF`.
- `Papers.arxiv_2512_10325.softsignSqrt`, `Papers.arxiv_2512_10325.contDiff_softsignSqrt`,
  `Papers.arxiv_2512_10325.abs_softsignSqrt_lt_one`,
  `Papers.arxiv_2512_10325.deriv_softsignSqrt_pos_and_le_one`,
  `Papers.arxiv_2512_10325.strictMono_softsignSqrt`: smoothness, range bound `|φ(s)| < 1`,
  bounded derivative `φ'(s) = (1 + s²)⁻³ᐟ² ∈ (0, 1]`, and strict monotonicity of the MLP
  activation `φ(s) = s / √(1 + s²)`.
- `Papers.arxiv_2512_10325.tikhonovRegressionLoss`: stacked Tikhonov-regularized regression
  loss `ℒ(θ) = ‖misfit θ‖² + (lam / 2) * ‖θ‖²` (`eq:mlp_loss`, `main.tex:318–328`).
- `Papers.arxiv_2512_10325.intactWeightMatrix`,
  `Papers.arxiv_2512_10325.norm_intactWeightMatrix_toEuclideanLin`: isometric property of the
  intact deconvolution weighting matrix `B_w = [I; 0; 0]` (`eq:residual_weightings`).

## Source correspondence

- `main.tex`:
  - Section 3.1 (Eqs. (12)–(13), lines 231–239): `linearBenchmarkA`,
    `linearBenchmarkXStar`, `linearBenchmarkF`, `linearBenchmarkA_det`,
    `linearBenchmarkF_eq_zero_iff`, `rsesStep_linearBenchmark_strict_descent`.
  - Section 3.3 (Eqs. (19)–(22), lines 304–328):
    `softsignSqrt`, `contDiff_softsignSqrt`, `abs_softsignSqrt_lt_one`,
    `hasDerivAt_softsignSqrt`, `deriv_softsignSqrt_pos_and_le_one`, `strictMono_softsignSqrt`,
    `tikhonovRegressionLoss`, `tikhonovRegressionLoss_eq_norm_sq`.
  - Section 3.4 (Eq. (28), lines 370–377): `intactWeightMatrix`,
    `intactWeightMatrix_transpose_mul_self`, `norm_intactWeightMatrix_toEuclideanLin`.

## Formalization Notes

None.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2512_10325

/-! ### Section 3.1: Linear algebraic benchmark -/

section LinearBenchmark

/-- The `2 × 2` matrix `A = [[101, -100], [1, -1]]` of Section 3.1 (`eq:linear_system`). -/
@[expose, nolint defsWithUnderscore]
def linearBenchmarkA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![101, -100], ![1, -1]]

/-- The exact solution `x_* = (1, 1)ᵀ` of the linear algebraic benchmark. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearBenchmarkXStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- The right-hand side `R = A x_* = (1, 0)ᵀ` of the linear algebraic benchmark. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearBenchmarkR : EuclideanSpace ℝ (Fin 2) :=
  linearBenchmarkA.toEuclideanLin linearBenchmarkXStar

/-- The residual map `F(x) = A x - R` of the linear algebraic benchmark (`eq:linear_system`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearBenchmarkF (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  linearBenchmarkA.toEuclideanLin x - linearBenchmarkR

/-- `linearBenchmarkA` has determinant `-1` (hence is invertible). -/
theorem linearBenchmarkA_det : linearBenchmarkA.det = -1 := by
  rw [Matrix.det_fin_two]
  simp [linearBenchmarkA]
  norm_num

/-- `linearBenchmarkF x = 0` if and only if `x = linearBenchmarkXStar`. -/
theorem linearBenchmarkF_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    linearBenchmarkF x = 0 ↔ x = linearBenchmarkXStar := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [linearBenchmarkF, linearBenchmarkR, h]⟩
  have hsub : linearBenchmarkA.toEuclideanLin x -
      linearBenchmarkA.toEuclideanLin linearBenchmarkXStar = 0 := h
  have hlin : linearBenchmarkA.toEuclideanLin (x - linearBenchmarkXStar) = 0 := by
    rw [map_sub]
    exact hsub
  have hmul : linearBenchmarkA *ᵥ (x - linearBenchmarkXStar).ofLp = 0 :=
    congrArg WithLp.ofLp hlin
  have hdet : IsUnit linearBenchmarkA.det := by
    rw [linearBenchmarkA_det]
    exact isUnit_one.neg
  have hinv := congrArg (fun v ↦ linearBenchmarkA⁻¹ *ᵥ v) hmul
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv
  exact sub_eq_zero.mp ((WithLp.ofLp_injective 2) hinv)

/-- `linearBenchmarkF` is everywhere Fréchet differentiable with derivative
`linearBenchmarkA.toEuclideanLin.toContinuousLinearMap`. -/
theorem linearBenchmarkF_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt linearBenchmarkF linearBenchmarkA.toEuclideanLin.toContinuousLinearMap x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      linearBenchmarkA.toEuclideanLin.toContinuousLinearMap y)
      linearBenchmarkA.toEuclideanLin.toContinuousLinearMap x :=
    linearBenchmarkA.toEuclideanLin.toContinuousLinearMap.hasFDerivAt
  exact h1.sub_const linearBenchmarkR

/-- `linearBenchmarkF` satisfies the exact affine increment identity
`F(x + z) = F(x) + A z` for all `x, z ∈ ℝ²`. -/
theorem linearBenchmarkF_affine (x z : EuclideanSpace ℝ (Fin 2)) :
    linearBenchmarkF (x + z) = linearBenchmarkF x + linearBenchmarkA.toEuclideanLin z := by
  simp only [linearBenchmarkF, map_add]
  abel

/-- **Intended-domain witness for `rsesStep_subspace_descent`.** Starting from `x₀ = 0` with
standard basis probes `P = 1 : Matrix (Fin 2) (Fin 2) ℝ` and default parameters `β = 10⁻⁵`,
`ε = 10⁻⁸`, the RSES update strictly reduces the residual energy on `linearBenchmarkF`. -/
theorem rsesStep_linearBenchmark_strict_descent :
    residualEnergy linearBenchmarkF
      (rsesStep linearBenchmarkF (1e-5) (1e-8) 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) <
      residualEnergy linearBenchmarkF 0 := by
  refine (rsesStep_subspace_descent (linearBenchmarkF_hasFDerivAt 0)
    (fun z _ ↦ linearBenchmarkF_affine 0 z) (1e-5) (by norm_num)).2 ?_
  intro hG
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hG
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    linearBenchmarkF, linearBenchmarkR, linearBenchmarkA, linearBenchmarkXStar,
    Fin.sum_univ_two] at h0
  norm_num at h0

end LinearBenchmark

/-! ### Section 3.3: Smooth MLP activation and Tikhonov regression loss -/

section MLPBenchmark

/-- The smooth softsign-like activation `φ(s) = s / √(1 + s²)` (`eq:mlp_activation`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def softsignSqrt (s : ℝ) : ℝ :=
  s / Real.sqrt (1 + s ^ 2)

/-- Definitional formula for `softsignSqrt`. -/
theorem softsignSqrt_def (s : ℝ) :
    softsignSqrt s = s / Real.sqrt (1 + s ^ 2) := rfl

private lemma softsignSqrt_eq_mul_rpow (s : ℝ) :
    softsignSqrt s = s * (1 + s ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hpos : 0 ≤ 1 + s ^ 2 := by positivity
  rw [softsignSqrt_def, div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos]

/-- `softsignSqrt` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_softsignSqrt : ContDiff ℝ ⊤ softsignSqrt := by
  have heq : softsignSqrt = fun s : ℝ ↦ s * (1 + s ^ 2) ^ (-(1 / 2 : ℝ)) :=
    funext softsignSqrt_eq_mul_rpow
  rw [heq]
  have hbase : ContDiff ℝ ⊤ (fun s : ℝ ↦ 1 + s ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  have hrpow : ContDiff ℝ ⊤ (fun s : ℝ ↦ (1 + s ^ 2) ^ (-(1 / 2 : ℝ))) :=
    ContDiff.rpow hbase contDiff_const fun s ↦ by positivity
  exact contDiff_id.mul hrpow

/-- `softsignSqrt` is strictly bounded in `(-1, 1)` for every `s : ℝ`. -/
theorem abs_softsignSqrt_lt_one (s : ℝ) : |softsignSqrt s| < 1 := by
  rw [softsignSqrt_def, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
  have hlt : Real.sqrt (s ^ 2) < Real.sqrt (1 + s ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
  simpa only [Real.sqrt_sq_eq_abs] using hlt

/-- Exact derivative of `softsignSqrt`: `φ'(s) = (1 + s ^ 2) ^ (-(3 / 2 : ℝ))`. -/
theorem hasDerivAt_softsignSqrt (s : ℝ) :
    HasDerivAt softsignSqrt ((1 + s ^ 2) ^ (-(3 / 2 : ℝ))) s := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hmul_id : HasDerivAt (fun t : ℝ ↦ t * t) (1 * s + s * 1) s :=
    (hasDerivAt_id s).mul (hasDerivAt_id s)
  have hsq_deriv : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
    simpa only [sq] using hmul_id.congr_deriv (by ring)
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s := by
    simpa using hsq_deriv.const_add (1 : ℝ)
  have hrpow : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(1 / 2 : ℝ)))
      (2 * s * (-(1 / 2 : ℝ)) * (1 + s ^ 2) ^ (-(1 / 2 : ℝ) - 1)) s :=
    HasDerivAt.rpow_const hinner (Or.inl hpos.ne')
  have hprod : HasDerivAt (fun t : ℝ ↦ t * (1 + t ^ 2) ^ (-(1 / 2 : ℝ)))
      (1 * (1 + s ^ 2) ^ (-(1 / 2 : ℝ)) +
        s * (2 * s * (-(1 / 2 : ℝ)) * (1 + s ^ 2) ^ (-(1 / 2 : ℝ) - 1))) s :=
    (hasDerivAt_id s).mul hrpow
  have heq : (fun t : ℝ ↦ t * (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) = softsignSqrt :=
    funext fun t ↦ (softsignSqrt_eq_mul_rpow t).symm
  rw [heq] at hprod
  convert hprod using 1
  have hsplit : (1 + s ^ 2) ^ (-(1 / 2 : ℝ)) =
      (1 + s ^ 2) * (1 + s ^ 2) ^ (-(3 / 2 : ℝ)) := by
    have h1 : (-(1 / 2 : ℝ)) = 1 + (-(3 / 2 : ℝ)) := by norm_num
    conv_lhs => rw [h1, Real.rpow_add hpos, Real.rpow_one]
  have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [hexp, hsplit]
  ring

/-- The derivative of `softsignSqrt` is strictly positive and bounded above by `1`. -/
theorem deriv_softsignSqrt_pos_and_le_one (s : ℝ) :
    0 < deriv softsignSqrt s ∧ deriv softsignSqrt s ≤ 1 := by
  rw [(hasDerivAt_softsignSqrt s).deriv]
  have hpos : 0 < 1 + s ^ 2 := by positivity
  refine ⟨Real.rpow_pos_of_pos hpos _, ?_⟩
  rw [Real.rpow_neg hpos.le, inv_le_one_iff₀]
  right
  exact Real.one_le_rpow (by linarith [sq_nonneg s]) (by norm_num)

private lemma softsignSqrt_lt_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    softsignSqrt a < softsignSqrt b := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hda : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdb : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [softsignSqrt_def, softsignSqrt_def, div_lt_div_iff₀ hda hdb]
  refine (sq_lt_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  nlinarith

/-- `softsignSqrt` is strictly increasing on `ℝ`. -/
theorem strictMono_softsignSqrt : StrictMono softsignSqrt := by
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · exact softsignSqrt_lt_of_nonneg ha hab
  · rcases le_or_gt 0 b with hb | hb
    · have h1 : softsignSqrt a < 0 :=
        div_neg_of_neg_of_pos ha (Real.sqrt_pos.mpr (by positivity))
      have h2 : 0 ≤ softsignSqrt b :=
        div_nonneg hb (Real.sqrt_nonneg _)
      exact lt_of_lt_of_le h1 h2
    · have hneg := softsignSqrt_lt_of_nonneg (by linarith : 0 ≤ -b) (by linarith : -b < -a)
      have hodd (x : ℝ) : softsignSqrt (-x) = -softsignSqrt x := by
        simp [softsignSqrt_def, neg_div]
      rw [hodd, hodd] at hneg
      linarith

/-- The Tikhonov-regularized MLP regression loss
`ℒ(θ) = ‖misfit θ‖² + (lam / 2) * ‖θ‖²` (`eq:mlp_loss`, `main.tex:318–328`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def tikhonovRegressionLoss {Θ : Type*} [Norm Θ] {m : ℕ}
    (misfit : Θ → EuclideanSpace ℝ (Fin m)) (lam : ℝ) (theta : Θ) : ℝ :=
  ‖misfit theta‖ ^ 2 + (lam / 2 : ℝ) * ‖theta‖ ^ 2

/-- For `0 ≤ lam`, `tikhonovRegressionLoss` equals the squared norm of the stacked Tikhonov
residual `[misfit θ, √(lam / 2) · θ]` (`main.tex:318–328`). -/
theorem tikhonovRegressionLoss_eq_norm_sq {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {m : ℕ} (misfit : Θ → EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam) (theta : Θ) :
    tikhonovRegressionLoss misfit lam theta =
      ‖misfit theta‖ ^ 2 + ‖Real.sqrt (lam / 2) • theta‖ ^ 2 := by
  rw [tikhonovRegressionLoss, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg (lam / 2)), mul_pow, Real.sq_sqrt (by positivity)]

end MLPBenchmark

/-! ### Section 3.4: Deconvolution intact residual weighting -/

section DeconvolutionBenchmark

/-- The intact residual weighting matrix `B_w = [I_n; 0; 0] ∈ ℝ^{(3 × n) × n}`
(`eq:residual_weightings`). -/
@[expose, nolint defsWithUnderscore]
def intactWeightMatrix (n : ℕ) : Matrix (Fin 3 × Fin n) (Fin n) ℝ :=
  Matrix.of fun p j ↦ if p.1 = 0 ∧ p.2 = j then 1 else 0

/-- `B_wᵀ * B_w = I_n` for the intact deconvolution weighting matrix. -/
theorem intactWeightMatrix_transpose_mul_self (n : ℕ) :
    (intactWeightMatrix n)ᵀ * intactWeightMatrix n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, intactWeightMatrix, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, Ne.symm hij]

/-- Multiplication by `intactWeightMatrix n` preserves the Euclidean norm (`‖B_w v‖₂ = ‖v‖₂`). -/
theorem norm_intactWeightMatrix_toEuclideanLin (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖(intactWeightMatrix n).toEuclideanLin v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fin.sum_univ_three]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    intactWeightMatrix]

end DeconvolutionBenchmark

end Papers.arxiv_2512_10325
