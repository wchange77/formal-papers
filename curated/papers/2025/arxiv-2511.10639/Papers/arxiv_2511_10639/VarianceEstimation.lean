module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Gelsleichter Probst Curtarelli,
   Stephan Paul, and Anderson Wedderhoff Spengler, "Direction-of-Arrival and Noise Covariance
   Matrix joint estimation for beamforming", arXiv:2511.10639 (v1),
   https://arxiv.org/abs/2511.10639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.OrthantQuadraticProgram.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Papers.arxiv_2511_10639.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Variance Estimation, Lagrangian Stationarity, and KKT Complementarity

Formalizes the frequency-bin Frobenius cost expansions, real Gram normal equations, slack-variable
Lagrangian partial derivatives, unconstrained variance estimation, and orthant-constrained
Karush-Kuhn-Tucker complementarity from Section 3.1 of Curtarelli, Paul, and Spengler,
*"Direction-of-Arrival and Noise Covariance Matrix joint estimation for beamforming"*
(`arXiv:2511.10639v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_10639.freqCost_eq_modeledCMWith_sub_normSq`,
  `Papers.arxiv_2511_10639.freqCost_eq_sum_norm_sq_entry`,
  `Papers.arxiv_2511_10639.freqCost_eq_sum_re_im`.
- `Papers.arxiv_2511_10639.entryInner`, `Papers.arxiv_2511_10639.gramMatrix`,
  `Papers.arxiv_2511_10639.posSemidef_gramMatrix`,
  `Papers.arxiv_2511_10639.posDef_gramMatrix_iff`,
  `Papers.arxiv_2511_10639.gramRhs`, `Papers.arxiv_2511_10639.lagrangianRhs`,
  `Papers.arxiv_2511_10639.freqCost_add_eq`.
- `Papers.arxiv_2511_10639.unconstrainedVariances`,
  `Papers.arxiv_2511_10639.freqCost_unconstrainedVariances_le`,
  `Papers.arxiv_2511_10639.eq_unconstrainedVariances_of_isMin`.
- `Papers.arxiv_2511_10639.hasDerivAt_lagrangian_sigma`,
  `Papers.arxiv_2511_10639.hasDerivAt_lagrangian_zeta`,
  `Papers.arxiv_2511_10639.hasDerivAt_lagrangian_mu`,
  `Papers.arxiv_2511_10639.stationarity_lagrangian_sigma_iff`,
  `Papers.arxiv_2511_10639.stationarity_lagrangian_sigma_iff_eq_inv_mulVec`,
  `Papers.arxiv_2511_10639.not_bddBelow_lagrangian_zeta`.
- `Papers.arxiv_2511_10639.constrainedVariances`,
  `Papers.arxiv_2511_10639.isMinOn_nonneg_freqCost_iff_orthantQP`,
  `Papers.arxiv_2511_10639.isMinOn_nonneg_constrainedVariances`,
  `Papers.arxiv_2511_10639.eq_constrainedVariances_of_isMinOn`,
  `Papers.arxiv_2511_10639.eq_constrainedVariances_iff_kkt`.

## Source correspondence

- `parts/3.DoaEstimation.tex` (`arXiv:2511.10639v1`): single-bin Frobenius cost
  (`\label{eq:sec3:cost_function}`, lines 8–16),
  real-imaginary decomposition (`\label{eq:sec3:cost_function_longform}`, lines 18–28),
  slack-variable Lagrangian (`\label{eq:sec3:lagrangian_function}`, lines 40–48), partial
  derivatives
  (`\label{eq:sec3:partial_derivative_var-z}`, lines 52–70), and Gram normal equations
  (`\label{subeq:sec3:definition_bvA}`, lines 74–101).

## Formalization Notes

- In `parts/3.DoaEstimation.tex` (`arXiv:2511.10639v1`), `\label{eq:sec3:lagrangian_multiplier_eq}`
  states global minimization of `lagrangian` over `(Σ, Θ_b, ζ, μ)`, whereas `lagrangian` is
  unbounded below in `ζ` whenever `σ_z[k] ≠ μ_z[k]^2` (`not_bddBelow_lagrangian_zeta`);
  `\label{eq:sec3:partial_derivative_xi-z}` omits the minus sign and slack square on `μ_z[k]`
  (`hasDerivAt_lagrangian_zeta`); and line 89 of `\label{subeq:sec3:definition_bvq}` prints `ζ_u`
  for `ζ_p`. See `README.md#formalization-notes`.
-/

public section

open Complex Matrix PaperLib
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2511_10639

/-! ### 1. Frequency-bin Frobenius cost expansions -/

/-- Nonnegativity of the single-bin squared Frobenius residual cost. -/
theorem freqCost_nonneg {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) (σ : SourceTag → ℝ) :
    0 ≤ freqCost Ry barRx barRp barRγ barRv ε σ := by
  rw [freqCost_def]; exact sq_nonneg _

/-- `freqCost` equals the squared Frobenius distance from `modeledCMWith` to `Ry`. -/
theorem freqCost_eq_modeledCMWith_sub_normSq {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) (σ : SourceTag → ℝ) :
    freqCost Ry barRx barRp barRγ barRv ε σ =
      ‖modeledCMWith barRx barRp barRγ barRv
        (σ .desired) (σ .interferer) (σ .isotropic) (σ .white) ε - Ry‖ ^ 2 := by
  rw [freqCost_def, modelResidual_eq_modeledCMWith_sub]

/-- Entrywise complex modulus-squared expansion of `freqCost` over all matrix entries `(i, j)`. -/
theorem freqCost_eq_sum_norm_sq_entry {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) (σ : SourceTag → ℝ) :
    freqCost Ry barRx barRp barRγ barRv ε σ =
      ∑ i : Fin M, ∑ j : Fin M,
        ‖(∑ z : SourceTag, (σ z : ℂ) * sourceMatrices barRx barRp barRγ barRv z i j) -
          shiftedObsCov Ry ε i j‖ ^ 2 := by
  rw [freqCost_def, Matrix.frobenius_norm_sq_eq_sum_normSq, modelResidual_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq]
  simp [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply]

/-- Split real-imaginary least-squares expansion of `freqCost` over all matrix entries `(i, j)`. -/
theorem freqCost_eq_sum_re_im {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) (σ : SourceTag → ℝ) :
    freqCost Ry barRx barRp barRγ barRv ε σ =
      (∑ i : Fin M, ∑ j : Fin M,
        ((∑ z : SourceTag, (sourceMatrices barRx barRp barRγ barRv z i j).re * σ z) -
          (shiftedObsCov Ry ε i j).re) ^ 2) +
      (∑ i : Fin M, ∑ j : Fin M,
        ((∑ z : SourceTag, (sourceMatrices barRx barRp barRγ barRv z i j).im * σ z) -
          (shiftedObsCov Ry ε i j).im) ^ 2) := by
  rw [freqCost_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
  have hterm : ∀ i j : Fin M,
      Complex.normSq (modelResidual Ry barRx barRp barRγ barRv ε σ i j) =
        ((∑ z : SourceTag, (sourceMatrices barRx barRp barRγ barRv z i j).re * σ z) -
          (shiftedObsCov Ry ε i j).re) ^ 2 +
        ((∑ z : SourceTag, (sourceMatrices barRx barRp barRγ barRv z i j).im * σ z) -
          (shiftedObsCov Ry ε i j).im) ^ 2 := fun i j ↦ by
    rw [Complex.normSq_apply, modelResidual_def]
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.im_sum, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, sq]
    simp_rw [mul_comm (σ _)]
  simp_rw [hterm, Finset.sum_add_distrib]

/-! ### 2. Entrywise real Frobenius pairing, Gram matrix, and quadratic Taylor expansion -/

/-- Twice the real Frobenius inner product
`2 ∑_{i, j} (Re P_{ij} Re Q_{ij} + Im P_{ij} Im Q_{ij})` of two complex `M × M` matrices. -/
def entryInner {M : ℕ} (P Q : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  2 * ∑ i : Fin M, ∑ j : Fin M, ((P i j).re * (Q i j).re + (P i j).im * (Q i j).im)

theorem entryInner_def {M : ℕ} (P Q : Matrix (Fin M) (Fin M) ℂ) :
    entryInner P Q =
      2 * ∑ i : Fin M, ∑ j : Fin M, ((P i j).re * (Q i j).re + (P i j).im * (Q i j).im) := by rfl

/-- Symmetry of `entryInner`. -/
theorem entryInner_symm {M : ℕ} (P Q : Matrix (Fin M) (Fin M) ℂ) :
    entryInner P Q = entryInner Q P := by
  simp only [entryInner_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Self-pairing under `entryInner` equals twice the squared Frobenius norm. -/
theorem entryInner_self_eq_two_mul_norm_sq {M : ℕ} (P : Matrix (Fin M) (Fin M) ℂ) :
    entryInner P P = 2 * ‖P‖ ^ 2 := by
  rw [entryInner_def, Matrix.frobenius_norm_sq_eq_sum_normSq]; congr 1

/-- Finite-sum linearity of `entryInner` in its first argument. -/
theorem entryInner_sum_left {M : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → Matrix (Fin M) (Fin M) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) :
    entryInner (∑ a ∈ s, P a) Q = ∑ a ∈ s, entryInner (P a) Q := by
  simp only [entryInner_def, Matrix.sum_apply, Complex.re_sum, Complex.im_sum]
  have h1 : ∑ i : Fin M, ∑ j : Fin M,
      ((∑ a ∈ s, (P a i j).re) * (Q i j).re + (∑ a ∈ s, (P a i j).im) * (Q i j).im) =
      ∑ a ∈ s, ∑ i : Fin M, ∑ j : Fin M,
        ((P a i j).re * (Q i j).re + (P a i j).im * (Q i j).im) := by
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [h1, Finset.mul_sum]

/-- Real-scalar homogeneity of `entryInner` in its first argument. -/
theorem entryInner_smul_real_left {M : ℕ} (r : ℝ) (P Q : Matrix (Fin M) (Fin M) ℂ) :
    entryInner ((r : ℂ) • P) Q = r * entryInner P Q := by
  simp only [entryInner_def, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Subtraction linearity of `entryInner` in its first argument. -/
theorem entryInner_sub_left {M : ℕ} (P₁ P₂ Q : Matrix (Fin M) (Fin M) ℂ) :
    entryInner (P₁ - P₂) Q = entryInner P₁ Q - entryInner P₂ Q := by
  simp only [entryInner_def, Matrix.sub_apply, Complex.sub_re, Complex.sub_im, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetric `4 × 4` real Gram matrix whose `(z, w)` entry is `entryInner R̄_w R̄_z`. -/
def gramMatrix {M : ℕ} (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) :
    Matrix SourceTag SourceTag ℝ :=
  Matrix.of fun z w ↦
    entryInner (sourceMatrices barRx barRp barRγ barRv w)
      (sourceMatrices barRx barRp barRγ barRv z)

theorem gramMatrix_def {M : ℕ} (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) :
    gramMatrix barRx barRp barRγ barRv =
      Matrix.of fun z w ↦
        entryInner (sourceMatrices barRx barRp barRγ barRv w)
          (sourceMatrices barRx barRp barRγ barRv z) := by rfl

@[simp]
theorem gramMatrix_apply {M : ℕ} (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (z w : SourceTag) :
    gramMatrix barRx barRp barRγ barRv z w =
      entryInner (sourceMatrices barRx barRp barRγ barRv w)
        (sourceMatrices barRx barRp barRγ barRv z) := by rfl

/-- `gramMatrix` is symmetric. -/
theorem isSymm_gramMatrix {M : ℕ} (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) :
    (gramMatrix barRx barRp barRγ barRv).IsSymm := by
  ext z w; exact entryInner_symm _ _

/-- `gramMatrix` is Hermitian over `ℝ`. -/
theorem isHermitian_gramMatrix {M : ℕ} (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) :
    (gramMatrix barRx barRp barRγ barRv).IsHermitian := by
  exact isHermitian_iff_isSymm.mpr (isSymm_gramMatrix barRx barRp barRγ barRv)

/-- Observed-covariance Gram right-hand side vector `z ↦ entryInner (shiftedObsCov Ry ε) R̄_z`. -/
def gramRhs {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    SourceTag → ℝ :=
  fun z ↦ entryInner (shiftedObsCov Ry ε) (sourceMatrices barRx barRp barRγ barRv z)

theorem gramRhs_def {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    gramRhs Ry barRx barRp barRγ barRv ε =
      fun z ↦ entryInner (shiftedObsCov Ry ε) (sourceMatrices barRx barRp barRγ barRv z) := by rfl

@[simp]
theorem gramRhs_apply {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) (z : SourceTag) :
    gramRhs Ry barRx barRp barRγ barRv ε z =
      entryInner (shiftedObsCov Ry ε) (sourceMatrices barRx barRp barRγ barRv z) := by rfl

/-- Multiplier-shifted right-hand side vector `gramRhs Ry barRx barRp barRγ barRv ε + ζ` appearing
in the Lagrangian stationarity system. -/
def lagrangianRhs {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (ζ : SourceTag → ℝ) : SourceTag → ℝ :=
  gramRhs Ry barRx barRp barRγ barRv ε + ζ

theorem lagrangianRhs_def {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) (ζ : SourceTag → ℝ) :
    lagrangianRhs Ry barRx barRp barRγ barRv ε ζ =
      gramRhs Ry barRx barRp barRγ barRv ε + ζ := by rfl

@[simp]
theorem lagrangianRhs_apply {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) (ζ : SourceTag → ℝ) (z : SourceTag) :
    lagrangianRhs Ry barRx barRp barRγ barRv ε ζ z =
      gramRhs Ry barRx barRp barRγ barRv ε z + ζ z := by rfl

@[simp]
theorem lagrangianRhs_zero {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) :
    lagrangianRhs Ry barRx barRp barRγ barRv ε 0 = gramRhs Ry barRx barRp barRγ barRv ε := by
  simp [lagrangianRhs_def]

/-- Quadratic form of `gramMatrix` equals twice the squared Frobenius norm of the corresponding
real linear combination of normalized covariance matrices. -/
theorem dotProduct_mulVec_gramMatrix_eq {M : ℕ}
    (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (x : SourceTag → ℝ) :
    x ⬝ᵥ (gramMatrix barRx barRp barRγ barRv *ᵥ x) =
      2 * ‖∑ z : SourceTag, (x z : ℂ) • sourceMatrices barRx barRp barRγ barRv z‖ ^ 2 := by
  let R := sourceMatrices barRx barRp barRγ barRv
  rw [← entryInner_self_eq_two_mul_norm_sq, entryInner_sum_left]
  simp only [dotProduct, mulVec, gramMatrix_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [entryInner_smul_real_left, entryInner_symm (R z), entryInner_sum_left]
  simp_rw [entryInner_smul_real_left]
  congr 1
  exact Finset.sum_congr rfl fun w _ ↦ by dsimp only [R]; ring

/-- `gramMatrix` is positive semidefinite for any four component matrices. -/
theorem posSemidef_gramMatrix {M : ℕ} (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) :
    (gramMatrix barRx barRp barRγ barRv).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_gramMatrix barRx barRp barRγ barRv) fun x ↦ ?_
  rw [star_trivial, dotProduct_mulVec_gramMatrix_eq]; positivity

/-- `gramMatrix` is strictly positive definite if and only if the four normalized covariance
matrices are linearly independent over `ℝ`. -/
theorem posDef_gramMatrix_iff {M : ℕ} (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) :
    (gramMatrix barRx barRp barRγ barRv).PosDef ↔
      (∀ x : SourceTag → ℝ,
        ∑ z : SourceTag, (x z : ℂ) • sourceMatrices barRx barRp barRγ barRv z = 0 → x = 0) := by
  constructor
  · intro hA x hsum
    by_contra hx
    have hpos := hA.dotProduct_mulVec_pos hx
    rw [star_trivial, dotProduct_mulVec_gramMatrix_eq, hsum, norm_zero] at hpos
    norm_num at hpos
  · intro hli
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_gramMatrix barRx barRp barRγ barRv) fun x hx ↦ ?_
    rw [star_trivial, dotProduct_mulVec_gramMatrix_eq]
    have hnorm : 0 < ‖∑ z : SourceTag, (x z : ℂ) • sourceMatrices barRx barRp barRγ barRv z‖ :=
      norm_pos_iff.mpr fun h0 ↦ hx (hli x h0)
    positivity

/-- Dot product of `x` with `gramRhs` equals `entryInner` of `∑ z, x_z R̄_z` with
`shiftedObsCov Ry ε`. -/
theorem dotProduct_gramRhs_eq {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) (x : SourceTag → ℝ) :
    x ⬝ᵥ gramRhs Ry barRx barRp barRγ barRv ε =
      entryInner (∑ z : SourceTag, (x z : ℂ) • sourceMatrices barRx barRp barRγ barRv z)
        (shiftedObsCov Ry ε) := by
  rw [entryInner_sum_left, dotProduct]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [entryInner_smul_real_left, gramRhs_apply, entryInner_symm]

/-- Exact second-order expansion of `freqCost` around `σ` in direction `h`:
`F(σ + h) = F(σ) + h ⬝ᵥ (A *ᵥ σ - q₀) + (1 / 2) * (h ⬝ᵥ (A *ᵥ h))`. -/
theorem freqCost_add_eq {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) (σ h : SourceTag → ℝ) :
    freqCost Ry barRx barRp barRγ barRv ε (σ + h) =
      freqCost Ry barRx barRp barRγ barRv ε σ +
        h ⬝ᵥ (gramMatrix barRx barRp barRγ barRv *ᵥ σ -
          gramRhs Ry barRx barRp barRγ barRv ε) +
        (1 / 2 : ℝ) * (h ⬝ᵥ (gramMatrix barRx barRp barRγ barRv *ᵥ h)) := by
  let R := sourceMatrices barRx barRp barRγ barRv
  let Sσ : Matrix (Fin M) (Fin M) ℂ := ∑ z : SourceTag, (σ z : ℂ) • R z
  let Sh : Matrix (Fin M) (Fin M) ℂ := ∑ z : SourceTag, (h z : ℂ) • R z
  have hres : modelResidual Ry barRx barRp barRγ barRv ε (σ + h) =
      modelResidual Ry barRx barRp barRγ barRv ε σ + Sh := by
    have hsum : (∑ z : SourceTag, ((σ + h) z : ℂ) • R z) = Sσ + Sh := by
      simp only [Sσ, Sh, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
    rw [modelResidual_def, modelResidual_def, hsum]; abel
  have hnorm_add : ‖modelResidual Ry barRx barRp barRγ barRv ε σ + Sh‖ ^ 2 =
      ‖modelResidual Ry barRx barRp barRγ barRv ε σ‖ ^ 2 +
        entryInner (modelResidual Ry barRx barRp barRγ barRv ε σ) Sh + ‖Sh‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
      Matrix.frobenius_norm_sq_eq_sum_normSq, entryInner_def, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.add_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
  have hlin : entryInner (modelResidual Ry barRx barRp barRγ barRv ε σ) Sh =
      h ⬝ᵥ (gramMatrix barRx barRp barRγ barRv *ᵥ σ -
        gramRhs Ry barRx barRp barRγ barRv ε) := by
    rw [modelResidual_def, entryInner_sub_left, entryInner_symm Sσ Sh, entryInner_symm _ Sh]
    have h1 : entryInner Sh Sσ = h ⬝ᵥ (gramMatrix barRx barRp barRγ barRv *ᵥ σ) := by
      rw [entryInner_sum_left, dotProduct]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [entryInner_smul_real_left, entryInner_symm (R z), entryInner_sum_left]
      simp_rw [entryInner_smul_real_left]
      simp only [mulVec, dotProduct, gramMatrix_apply]; congr 1
      exact Finset.sum_congr rfl fun w _ ↦ by dsimp only [R]; ring
    rw [h1, ← dotProduct_gramRhs_eq Ry barRx barRp barRγ barRv ε h, dotProduct_sub]
  have hquad : ‖Sh‖ ^ 2 = (1 / 2 : ℝ) * (h ⬝ᵥ (gramMatrix barRx barRp barRγ barRv *ᵥ h)) := by
    rw [dotProduct_mulVec_gramMatrix_eq]; ring
  rw [freqCost_def, hres, hnorm_add, hlin, hquad, freqCost_def]

/-! ### 3. Unconstrained variance solution and Lagrangian partial derivatives -/

/-- Unconstrained single-bin variance estimator `A⁻¹ *ᵥ q₀`. -/
noncomputable def unconstrainedVariances {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) : SourceTag → ℝ :=
  (gramMatrix barRx barRp barRγ barRv)⁻¹ *ᵥ gramRhs Ry barRx barRp barRγ barRv ε

theorem unconstrainedVariances_def {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    unconstrainedVariances Ry barRx barRp barRγ barRv ε =
      (gramMatrix barRx barRp barRγ barRv)⁻¹ *ᵥ gramRhs Ry barRx barRp barRγ barRv ε := by rfl

/-- When `gramMatrix` is positive definite, `unconstrainedVariances` solves `A *ᵥ σ★ = q₀`. -/
theorem gramMatrix_mulVec_unconstrainedVariances {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ) :
    gramMatrix barRx barRp barRγ barRv *ᵥ
        unconstrainedVariances Ry barRx barRp barRγ barRv ε =
      gramRhs Ry barRx barRp barRγ barRv ε := by
  let _ := hA.isUnit.invertible
  rw [unconstrainedVariances_def, mulVec_mulVec, mul_inv_of_invertible, one_mulVec]

/-- Centered quadratic decomposition of `freqCost` around `unconstrainedVariances`:
`F(σ) = F(σ★) + (1 / 2) * quadForm A (σ - σ★)`. -/
theorem freqCost_eq_unconstrained_add {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ) (σ : SourceTag → ℝ) :
    freqCost Ry barRx barRp barRγ barRv ε σ =
      freqCost Ry barRx barRp barRγ barRv ε
          (unconstrainedVariances Ry barRx barRp barRγ barRv ε) +
        (1 / 2 : ℝ) * OrthantQuadraticProgram.quadForm (gramMatrix barRx barRp barRγ barRv)
          (σ - unconstrainedVariances Ry barRx barRp barRγ barRv ε) := by
  set σstar := unconstrainedVariances Ry barRx barRp barRγ barRv ε
  conv_lhs => rw [(add_sub_cancel σstar σ).symm]
  rw [freqCost_add_eq, gramMatrix_mulVec_unconstrainedVariances hA ε, sub_self, dotProduct_zero,
    add_zero, OrthantQuadraticProgram.quadForm_apply]

/-- Global unconstrained optimality of `unconstrainedVariances` when `gramMatrix` is positive
definite. -/
theorem freqCost_unconstrainedVariances_le {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ) (σ : SourceTag → ℝ) :
    freqCost Ry barRx barRp barRγ barRv ε
        (unconstrainedVariances Ry barRx barRp barRγ barRv ε) ≤
      freqCost Ry barRx barRp barRγ barRv ε σ := by
  rw [freqCost_eq_unconstrained_add hA ε σ]
  exact le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (OrthantQuadraticProgram.quadForm_nonneg_of_posDef hA _))

/-- Uniqueness of the unconstrained global minimizer when `gramMatrix` is positive definite: any
variance vector attaining minimum `freqCost` over `SourceTag → ℝ` equals
`unconstrainedVariances`. -/
theorem eq_unconstrainedVariances_of_isMin {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ) {σ : SourceTag → ℝ}
    (hmin : ∀ τ : SourceTag → ℝ,
      freqCost Ry barRx barRp barRγ barRv ε σ ≤
        freqCost Ry barRx barRp barRγ barRv ε τ) :
    σ = unconstrainedVariances Ry barRx barRp barRγ barRv ε := by
  set σstar := unconstrainedVariances Ry barRx barRp barRγ barRv ε
  have hle := hmin σstar
  rw [freqCost_eq_unconstrained_add hA ε σ] at hle
  have hnonneg := OrthantQuadraticProgram.quadForm_nonneg_of_posDef hA (σ - σstar)
  have hzero : OrthantQuadraticProgram.quadForm (gramMatrix barRx barRp barRγ barRv)
      (σ - σstar) = 0 := by linarith
  exact sub_eq_zero.mp ((OrthantQuadraticProgram.quadForm_eq_zero_iff_of_posDef hA).mp hzero)

private lemma sum_pair_eq_add_of_ne {K : ℕ} (f g : Fin K → SourceTag → ℝ)
    (k₀ : Fin K) (z₀ : SourceTag) (hg : ∀ k z, k ≠ k₀ ∨ z ≠ z₀ → g k z = f k z) :
    (∑ k : Fin K, ∑ z : SourceTag, g k z) =
      (∑ k : Fin K, ∑ z : SourceTag, f k z) + (g k₀ z₀ - f k₀ z₀) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
    ← Finset.add_sum_erase Finset.univ (fun k ↦ ∑ z : SourceTag, f k z) (Finset.mem_univ k₀)]
  have hrest : ∑ k ∈ Finset.univ.erase k₀, ∑ z : SourceTag, g k z =
      ∑ k ∈ Finset.univ.erase k₀, ∑ z : SourceTag, f k z :=
    Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun z _ ↦
      hg k z (Or.inl (Finset.ne_of_mem_erase hk))
  rw [hrest, ← Finset.add_sum_erase Finset.univ (fun z ↦ g k₀ z) (Finset.mem_univ z₀),
    ← Finset.add_sum_erase Finset.univ (fun z ↦ f k₀ z) (Finset.mem_univ z₀)]
  have hinner : ∑ z ∈ Finset.univ.erase z₀, g k₀ z = ∑ z ∈ Finset.univ.erase z₀, f k₀ z :=
    Finset.sum_congr rfl fun z hz ↦ hg k₀ z (Or.inr (Finset.ne_of_mem_erase hz))
  rw [hinner]; ring

private lemma function_update_pair_ne {K : ℕ} {α : Type*} (u : Fin K → SourceTag → α)
    (k₀ : Fin K) (z₀ : SourceTag) (v : α) {k : Fin K} {z : SourceTag}
    (hne : k ≠ k₀ ∨ z ≠ z₀) :
    Function.update u k₀ (Function.update (u k₀) z₀ v) k z = u k z := by
  rcases hne with hk | hz
  · rw [Function.update_of_ne hk]
  · by_cases hk : k = k₀
    · subst hk; rw [Function.update_self, Function.update_of_ne hz]
    · rw [Function.update_of_ne hk]

/-- Partial derivative of `lagrangian` with respect to the variance coordinate `σs k₀ z₀`. -/
theorem hasDerivAt_lagrangian_sigma {M K : ℕ}
    (Ry barRx barRp barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (σs ζ μ : Fin K → SourceTag → ℝ) (k₀ : Fin K) (z₀ : SourceTag) :
    HasDerivAt
      (fun t : ℝ ↦ lagrangian Ry barRx barRp barRγ barRv ε
        (Function.update σs k₀ (Function.update (σs k₀) z₀ t)) ζ μ)
      ((gramMatrix (barRx k₀) (barRp k₀) (barRγ k₀) (barRv k₀) *ᵥ (σs k₀)) z₀ -
        gramRhs (Ry k₀) (barRx k₀) (barRp k₀) (barRγ k₀) (barRv k₀) ε z₀ - ζ k₀ z₀)
      (σs k₀ z₀) := by
  let A := gramMatrix (barRx k₀) (barRp k₀) (barRγ k₀) (barRv k₀)
  let q := gramRhs (Ry k₀) (barRx k₀) (barRp k₀) (barRγ k₀) (barRv k₀) ε
  let F₀ := freqCost (Ry k₀) (barRx k₀) (barRp k₀) (barRγ k₀) (barRv k₀) ε
  have hfun : (fun t : ℝ ↦ lagrangian Ry barRx barRp barRγ barRv ε
        (Function.update σs k₀ (Function.update (σs k₀) z₀ t)) ζ μ) =
      fun t : ℝ ↦
        (broadbandCost Ry barRx barRp barRγ barRv ε σs -
          ∑ k : Fin K, ∑ z : SourceTag, ζ k z * (σs k z - (μ k z) ^ 2)) +
        ((A *ᵥ (σs k₀)) z₀ - q z₀ - ζ k₀ z₀) * (t - σs k₀ z₀) +
        ((1 / 2 : ℝ) * A z₀ z₀) * (t - σs k₀ z₀) ^ 2 := by
    ext t
    have hupd : Function.update (σs k₀) z₀ t = σs k₀ + Pi.single z₀ (t - σs k₀ z₀) := by
      ext z; by_cases hz : z = z₀ <;> simp [hz]
    have hF : F₀ (Function.update (σs k₀) z₀ t) =
        F₀ (σs k₀) + ((A *ᵥ (σs k₀)) z₀ - q z₀) * (t - σs k₀ z₀) +
          ((1 / 2 : ℝ) * A z₀ z₀) * (t - σs k₀ z₀) ^ 2 := by
      dsimp only [F₀, A, q]
      rw [hupd, freqCost_add_eq, single_dotProduct, Pi.sub_apply, single_dotProduct, mulVec_single,
        Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply]
      ring
    have hB : broadbandCost Ry barRx barRp barRγ barRv ε
        (Function.update σs k₀ (Function.update (σs k₀) z₀ t)) =
        broadbandCost Ry barRx barRp barRγ barRv ε σs - F₀ (σs k₀) +
          F₀ (Function.update (σs k₀) z₀ t) := by
      simp only [broadbandCost_def]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
        ← Finset.add_sum_erase Finset.univ (fun k ↦ freqCost _ _ _ _ _ _ (σs k))
          (Finset.mem_univ k₀)]
      simp only [Function.update_self]
      have hrest : ∑ k ∈ Finset.univ.erase k₀,
          freqCost (Ry k) (barRx k) (barRp k) (barRγ k) (barRv k) ε
            (Function.update σs k₀ (Function.update (σs k₀) z₀ t) k) =
          ∑ k ∈ Finset.univ.erase k₀,
            freqCost (Ry k) (barRx k) (barRp k) (barRγ k) (barRv k) ε (σs k) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hrest]; change F₀ (Function.update (σs k₀) z₀ t) + _ = _; ring
    have hpen : ∑ k : Fin K, ∑ z : SourceTag,
        ζ k z * (Function.update σs k₀ (Function.update (σs k₀) z₀ t) k z - (μ k z) ^ 2) =
        (∑ k : Fin K, ∑ z : SourceTag, ζ k z * (σs k z - (μ k z) ^ 2)) +
          ζ k₀ z₀ * (t - σs k₀ z₀) := by
      rw [sum_pair_eq_add_of_ne (fun k z ↦ ζ k z * (σs k z - (μ k z) ^ 2)) _ k₀ z₀
        (fun k z hne ↦ by rw [function_update_pair_ne σs k₀ z₀ t hne])]
      simp only [Function.update_self]; ring
    rw [lagrangian_def, hB, hpen, hF]; ring
  rw [hfun]
  have hd_sub : HasDerivAt (fun t : ℝ ↦ t - σs k₀ z₀) 1 (σs k₀ z₀) :=
    (hasDerivAt_id (σs k₀ z₀)).sub_const (σs k₀ z₀)
  have hd_lin : HasDerivAt
      (fun t : ℝ ↦ ((A *ᵥ (σs k₀)) z₀ - q z₀ - ζ k₀ z₀) * (t - σs k₀ z₀))
      ((A *ᵥ (σs k₀)) z₀ - q z₀ - ζ k₀ z₀) (σs k₀ z₀) := by
    simpa using hd_sub.const_mul ((A *ᵥ (σs k₀)) z₀ - q z₀ - ζ k₀ z₀)
  have hd_quad : HasDerivAt
      (fun t : ℝ ↦ ((1 / 2 : ℝ) * A z₀ z₀) * (t - σs k₀ z₀) ^ 2) 0 (σs k₀ z₀) := by
    have hsq : HasDerivAt (fun t : ℝ ↦ (t - σs k₀ z₀) ^ 2)
        (2 * (σs k₀ z₀ - σs k₀ z₀) ^ 1 * 1) (σs k₀ z₀) := hd_sub.pow 2
    have hsq0 : HasDerivAt (fun t : ℝ ↦ (t - σs k₀ z₀) ^ 2) 0 (σs k₀ z₀) := by simpa using hsq
    simpa using hsq0.const_mul ((1 / 2 : ℝ) * A z₀ z₀)
  convert (((hasDerivAt_const (σs k₀ z₀)
    (broadbandCost Ry barRx barRp barRγ barRv ε σs -
      ∑ k : Fin K, ∑ z : SourceTag, ζ k z * (σs k z - (μ k z) ^ 2))).add hd_lin).add hd_quad)
    using 1
  dsimp only [A, q]; ring

/-- Partial derivative of `lagrangian` with respect to the multiplier coordinate `ζ k₀ z₀`, equal
to `-(σs k₀ z₀ - (μ k₀ z₀) ^ 2)`. -/
theorem hasDerivAt_lagrangian_zeta {M K : ℕ}
    (Ry barRx barRp barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (σs ζ μ : Fin K → SourceTag → ℝ) (k₀ : Fin K) (z₀ : SourceTag) :
    HasDerivAt
      (fun t : ℝ ↦ lagrangian Ry barRx barRp barRγ barRv ε σs
        (Function.update ζ k₀ (Function.update (ζ k₀) z₀ t)) μ)
      (-(σs k₀ z₀ - (μ k₀ z₀) ^ 2)) (ζ k₀ z₀) := by
  have hfun : (fun t : ℝ ↦ lagrangian Ry barRx barRp barRγ barRv ε σs
        (Function.update ζ k₀ (Function.update (ζ k₀) z₀ t)) μ) =
      fun t : ℝ ↦
        (broadbandCost Ry barRx barRp barRγ barRv ε σs -
          ∑ k : Fin K, ∑ z : SourceTag, ζ k z * (σs k z - (μ k z) ^ 2)) +
        (-(σs k₀ z₀ - (μ k₀ z₀) ^ 2)) * (t - ζ k₀ z₀) := by
    ext t
    rw [lagrangian_def, sum_pair_eq_add_of_ne (fun k z ↦ ζ k z * (σs k z - (μ k z) ^ 2)) _ k₀ z₀
      (fun k z hne ↦ by rw [function_update_pair_ne ζ k₀ z₀ t hne])]
    simp only [Function.update_self]; ring
  rw [hfun]
  have hd_sub : HasDerivAt (fun t : ℝ ↦ t - ζ k₀ z₀) 1 (ζ k₀ z₀) :=
    (hasDerivAt_id (ζ k₀ z₀)).sub_const (ζ k₀ z₀)
  convert (hasDerivAt_const (ζ k₀ z₀)
    (broadbandCost Ry barRx barRp barRγ barRv ε σs -
      ∑ k : Fin K, ∑ z : SourceTag, ζ k z * (σs k z - (μ k z) ^ 2))).add
    (hd_sub.const_mul (-(σs k₀ z₀ - (μ k₀ z₀) ^ 2))) using 1
  ring

/-- Partial derivative of `lagrangian` with respect to the slack coordinate `μ k₀ z₀`, equal to
`2 * ζ k₀ z₀ * μ k₀ z₀`. -/
theorem hasDerivAt_lagrangian_mu {M K : ℕ}
    (Ry barRx barRp barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (σs ζ μ : Fin K → SourceTag → ℝ) (k₀ : Fin K) (z₀ : SourceTag) :
    HasDerivAt
      (fun t : ℝ ↦ lagrangian Ry barRx barRp barRγ barRv ε σs ζ
        (Function.update μ k₀ (Function.update (μ k₀) z₀ t)))
      (2 * ζ k₀ z₀ * μ k₀ z₀) (μ k₀ z₀) := by
  have hfun : (fun t : ℝ ↦ lagrangian Ry barRx barRp barRγ barRv ε σs ζ
        (Function.update μ k₀ (Function.update (μ k₀) z₀ t))) =
      fun t : ℝ ↦
        (broadbandCost Ry barRx barRp barRγ barRv ε σs -
          ∑ k : Fin K, ∑ z : SourceTag, ζ k z * (σs k z - (μ k z) ^ 2)) +
        ζ k₀ z₀ * (t ^ 2 - (μ k₀ z₀) ^ 2) := by
    ext t
    rw [lagrangian_def, sum_pair_eq_add_of_ne (fun k z ↦ ζ k z * (σs k z - (μ k z) ^ 2)) _ k₀ z₀
      (fun k z hne ↦ by rw [function_update_pair_ne μ k₀ z₀ t hne])]
    simp only [Function.update_self]; ring
  rw [hfun]
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 - (μ k₀ z₀) ^ 2) (2 * μ k₀ z₀ ^ 1) (μ k₀ z₀) := by
    simpa using ((hasDerivAt_id (μ k₀ z₀)).pow 2).sub_const ((μ k₀ z₀) ^ 2)
  have hmul : HasDerivAt (fun t : ℝ ↦ ζ k₀ z₀ * (t ^ 2 - (μ k₀ z₀) ^ 2))
      (2 * ζ k₀ z₀ * μ k₀ z₀) (μ k₀ z₀) := by convert hsq.const_mul (ζ k₀ z₀) using 1; ring
  convert (hasDerivAt_const (μ k₀ z₀)
    (broadbandCost Ry barRx barRp barRγ barRv ε σs -
      ∑ k : Fin K, ∑ z : SourceTag, ζ k z * (σs k z - (μ k z) ^ 2))).add hmul using 1
  ring

/-- Vanishing of all four variance partial derivatives in bin `k₀` is equivalent to the linear
system `A[k₀] *ᵥ σ[k₀] = lagrangianRhs ... (ζ k₀)`. -/
theorem stationarity_lagrangian_sigma_iff {M K : ℕ}
    (Ry barRx barRp barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (σs ζ : Fin K → SourceTag → ℝ) (k₀ : Fin K) :
    (∀ z : SourceTag,
        (gramMatrix (barRx k₀) (barRp k₀) (barRγ k₀) (barRv k₀) *ᵥ σs k₀) z -
          gramRhs (Ry k₀) (barRx k₀) (barRp k₀) (barRγ k₀) (barRv k₀) ε z - ζ k₀ z = 0) ↔
      gramMatrix (barRx k₀) (barRp k₀) (barRγ k₀) (barRv k₀) *ᵥ σs k₀ =
        lagrangianRhs (Ry k₀) (barRx k₀) (barRp k₀) (barRγ k₀) (barRv k₀) ε (ζ k₀) := by
  rw [funext_iff]
  refine forall_congr' fun z ↦ ?_
  rw [lagrangianRhs_apply]
  constructor <;> intro h <;> linarith

/-- When `gramMatrix` at bin `k₀` is positive definite, variance stationarity is equivalent to
`σ[k₀] = A[k₀]⁻¹ *ᵥ lagrangianRhs ... (ζ k₀)`. -/
theorem stationarity_lagrangian_sigma_iff_eq_inv_mulVec {M K : ℕ}
    (Ry barRx barRp barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) {k₀ : Fin K}
    (hA : (gramMatrix (barRx k₀) (barRp k₀) (barRγ k₀) (barRv k₀)).PosDef) (ε : ℝ)
    (σs ζ : Fin K → SourceTag → ℝ) :
    (∀ z : SourceTag,
        (gramMatrix (barRx k₀) (barRp k₀) (barRγ k₀) (barRv k₀) *ᵥ σs k₀) z -
          gramRhs (Ry k₀) (barRx k₀) (barRp k₀) (barRγ k₀) (barRv k₀) ε z - ζ k₀ z = 0) ↔
      σs k₀ = (gramMatrix (barRx k₀) (barRp k₀) (barRγ k₀) (barRv k₀))⁻¹ *ᵥ
        lagrangianRhs (Ry k₀) (barRx k₀) (barRp k₀) (barRγ k₀) (barRv k₀) ε (ζ k₀) := by
  rw [stationarity_lagrangian_sigma_iff]
  let _ := hA.isUnit.invertible
  exact ⟨fun h ↦ by rw [← h, mulVec_mulVec, inv_mul_of_invertible, one_mulVec],
    fun h ↦ by rw [h, mulVec_mulVec, mul_inv_of_invertible, one_mulVec]⟩

/-- Whenever `σs k₀ z₀ ≠ (μ k₀ z₀) ^ 2`, `lagrangian` is unbounded below as a function of the
multiplier array `ζ`. -/
theorem not_bddBelow_lagrangian_zeta {M K : ℕ}
    (Ry barRx barRp barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (σs μ : Fin K → SourceTag → ℝ) {k₀ : Fin K} {z₀ : SourceTag}
    (hne : σs k₀ z₀ ≠ (μ k₀ z₀) ^ 2) :
    ¬ BddBelow (Set.range fun ζ : Fin K → SourceTag → ℝ ↦
      lagrangian Ry barRx barRp barRγ barRv ε σs ζ μ) := by
  intro ⟨B, hB⟩
  set c : ℝ := broadbandCost Ry barRx barRp barRγ barRv ε σs
  set d : ℝ := σs k₀ z₀ - (μ k₀ z₀) ^ 2
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  let ζ₀ : Fin K → SourceTag → ℝ := fun k z ↦
    if k = k₀ ∧ z = z₀ then (c - B + 1) / d else 0
  have hle : B ≤ lagrangian Ry barRx barRp barRγ barRv ε σs ζ₀ μ := hB ⟨ζ₀, rfl⟩
  have hval : lagrangian Ry barRx barRp barRγ barRv ε σs ζ₀ μ = B - 1 := by
    rw [lagrangian_def]
    have hsingle : ∀ k : Fin K, (∑ z : SourceTag, ζ₀ k z * (σs k z - (μ k z) ^ 2)) =
        if k = k₀ then (c - B + 1) else 0 := fun k ↦ by
      by_cases hk : k = k₀
      · subst hk; simp [ζ₀, d, div_mul_cancel₀ _ hd]
      · simp [ζ₀, hk]
    simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change c - (c - B + 1) = B - 1; ring
  linarith

/-! ### 4. Orthant-constrained minimizer and KKT complementarity -/

/-- Nonnegative orthant-constrained variance minimizer for a single frequency bin, obtained from
`OrthantQuadraticProgram.orthantQPMinimizer` with covariance inverse `A⁻¹` and shift `-σ★`. -/
noncomputable def constrainedVariances {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) : SourceTag → ℝ :=
  let A := gramMatrix barRx barRp barRγ barRv
  let σstar := unconstrainedVariances Ry barRx barRp barRγ barRv ε
  σstar + OrthantQuadraticProgram.orthantQPMinimizer A⁻¹ (-σstar)

theorem constrainedVariances_def {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    constrainedVariances Ry barRx barRp barRγ barRv ε =
      unconstrainedVariances Ry barRx barRp barRγ barRv ε +
        OrthantQuadraticProgram.orthantQPMinimizer
          (gramMatrix barRx barRp barRγ barRv)⁻¹
          (-unconstrainedVariances Ry barRx barRp barRγ barRv ε) := by rfl

private lemma inv_inv_gramMatrix {M : ℕ}
    {barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) :
    ((gramMatrix barRx barRp barRγ barRv)⁻¹)⁻¹ = gramMatrix barRx barRp barRγ barRv := by
  let _ := hA.isUnit.invertible
  exact Matrix.inv_eq_left_inv (mul_inv_of_invertible (gramMatrix barRx barRp barRγ barRv))

/-- Equivalence between minimizing `freqCost` over `{σ | ∀ z, 0 ≤ σ z}` and
`OrthantQuadraticProgram.IsOrthantQPMinimizer` for `(A⁻¹, -σ★)`. -/
theorem isMinOn_nonneg_freqCost_iff_orthantQP {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ) (σ : SourceTag → ℝ) :
    ((∀ z, 0 ≤ σ z) ∧ ∀ τ : SourceTag → ℝ, (∀ z, 0 ≤ τ z) →
        freqCost Ry barRx barRp barRγ barRv ε σ ≤
          freqCost Ry barRx barRp barRγ barRv ε τ) ↔
      OrthantQuadraticProgram.IsOrthantQPMinimizer
        (gramMatrix barRx barRp barRγ barRv)⁻¹
        (-unconstrainedVariances Ry barRx barRp barRγ barRv ε)
        (σ - unconstrainedVariances Ry barRx barRp barRγ barRv ε) := by
  let A := gramMatrix barRx barRp barRγ barRv
  let σstar := unconstrainedVariances Ry barRx barRp barRγ barRv ε
  have hinv : (A⁻¹)⁻¹ = A := inv_inv_gramMatrix hA
  rw [OrthantQuadraticProgram.isOrthantQPMinimizer_iff, OrthantQuadraticProgram.mem_upperOrthant]
  constructor
  · rintro ⟨hσ, hmin⟩
    refine ⟨fun z ↦ by simp only [Pi.sub_apply, Pi.neg_apply]; linarith [hσ z], fun y hy ↦ ?_⟩
    rw [OrthantQuadraticProgram.mem_upperOrthant] at hy
    have hτ : ∀ z, 0 ≤ (σstar + y) z := fun z ↦ by
      have hyz := hy z; simp only [Pi.neg_apply] at hyz; simp only [Pi.add_apply]; linarith
    have hle := hmin (σstar + y) hτ
    rw [freqCost_eq_unconstrained_add hA ε σ, freqCost_eq_unconstrained_add hA ε (σstar + y),
      add_sub_cancel_left σstar y] at hle
    rw [hinv]; linarith
  · rintro ⟨hx, hmin⟩
    refine ⟨fun z ↦ by have hxz := hx z; simp only [Pi.sub_apply, Pi.neg_apply] at hxz; linarith,
      fun τ hτ ↦ ?_⟩
    have hmem : τ - σstar ∈ OrthantQuadraticProgram.upperOrthant (-σstar) := by
      rw [OrthantQuadraticProgram.mem_upperOrthant]
      intro z; simp only [Pi.sub_apply, Pi.neg_apply]; linarith [hτ z]
    have hle := hmin (τ - σstar) hmem
    rw [hinv] at hle
    rw [freqCost_eq_unconstrained_add hA ε σ, freqCost_eq_unconstrained_add hA ε τ]; linarith

/-- Nonnegativity and global optimality of `constrainedVariances` on `{σ | ∀ z, 0 ≤ σ z}`. -/
theorem isMinOn_nonneg_constrainedVariances {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ) :
    (∀ z, 0 ≤ constrainedVariances Ry barRx barRp barRγ barRv ε z) ∧
      ∀ τ : SourceTag → ℝ, (∀ z, 0 ≤ τ z) →
        freqCost Ry barRx barRp barRγ barRv ε
            (constrainedVariances Ry barRx barRp barRγ barRv ε) ≤
          freqCost Ry barRx barRp barRγ barRv ε τ := by
  refine (isMinOn_nonneg_freqCost_iff_orthantQP hA ε _).mpr ?_
  rw [constrainedVariances_def, add_sub_cancel_left]
  exact OrthantQuadraticProgram.isOrthantQPMinimizer_orthantQPMinimizer hA.inv _

/-- Uniqueness of the nonnegative orthant minimizer `constrainedVariances` when `gramMatrix` is
positive definite. -/
theorem eq_constrainedVariances_of_isMinOn {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ) {σ : SourceTag → ℝ}
    (hσ : ∀ z, 0 ≤ σ z)
    (hmin : ∀ τ : SourceTag → ℝ, (∀ z, 0 ≤ τ z) →
      freqCost Ry barRx barRp barRγ barRv ε σ ≤
        freqCost Ry barRx barRp barRγ barRv ε τ) :
    σ = constrainedVariances Ry barRx barRp barRγ barRv ε := by
  have hqp := (isMinOn_nonneg_freqCost_iff_orthantQP hA ε σ).mp ⟨hσ, hmin⟩
  rw [constrainedVariances_def]
  exact eq_add_of_sub_eq' ((OrthantQuadraticProgram.eq_orthantQPMinimizer_iff hA.inv).mp hqp)

/-- Necessary and sufficient Karush-Kuhn-Tucker conditions for `constrainedVariances`: primal
nonnegativity `0 ≤ σ`, dual gradient nonnegativity `0 ≤ A *ᵥ σ - q₀`, and coordinatewise
complementarity `σ z * (A *ᵥ σ - q₀) z = 0`. -/
theorem eq_constrainedVariances_iff_kkt {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ) (σ : SourceTag → ℝ) :
    σ = constrainedVariances Ry barRx barRp barRγ barRv ε ↔
      (∀ z, 0 ≤ σ z) ∧
        (∀ z, 0 ≤ (gramMatrix barRx barRp barRγ barRv *ᵥ σ -
          gramRhs Ry barRx barRp barRγ barRv ε) z) ∧
        (∀ z, σ z * (gramMatrix barRx barRp barRγ barRv *ᵥ σ -
          gramRhs Ry barRx barRp barRγ barRv ε) z = 0) := by
  let A := gramMatrix barRx barRp barRγ barRv
  let σstar := unconstrainedVariances Ry barRx barRp barRγ barRv ε
  have hgrad : A *ᵥ (σ - σstar) = A *ᵥ σ - gramRhs Ry barRx barRp barRγ barRv ε := by
    rw [mulVec_sub, gramMatrix_mulVec_unconstrainedVariances hA ε]
  have heq_iff : σ = constrainedVariances Ry barRx barRp barRγ barRv ε ↔
      OrthantQuadraticProgram.IsOrthantQPMinimizer A⁻¹ (-σstar) (σ - σstar) := by
    rw [← isMinOn_nonneg_freqCost_iff_orthantQP hA ε σ]
    exact ⟨fun h ↦ h ▸ isMinOn_nonneg_constrainedVariances hA ε,
      fun h ↦ eq_constrainedVariances_of_isMinOn hA ε h.1 h.2⟩
  rw [heq_iff, OrthantQuadraticProgram.isOrthantQPMinimizer_iff_kkt hA.inv,
    inv_inv_gramMatrix hA, hgrad]
  simp only [Pi.neg_apply, sub_neg_eq_add, Pi.sub_apply]
  refine and_congr (forall_congr' fun z ↦ by constructor <;> intro hz <;> linarith)
    (and_congr Iff.rfl (forall_congr' fun z ↦ by
      rw [show (σ z - σstar z) + σstar z = σ z by ring]))

end Papers.arxiv_2511_10639
