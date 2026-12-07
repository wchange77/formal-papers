module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Li, "A new symmetric linearly implicit
   exponential integrator preserving polynomial invariants or Lyapunov functions for
   conservative or dissipative systems", arXiv:2104.12118v1, https://arxiv.org/abs/2104.12118v1,
   DOI: https://doi.org/10.1016/j.jcp.2021.110800. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12118.Defs

import PaperLib.NumericalAnalysis.TimeIntegration.RosenbrockWanner
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Normed

/-!
# Linearly Implicit Solvability and Reversal Symmetry for LIEEP Integrators

Linearly implicit matrix-system reformulation, small-step unique solvability, exact time-reversal
residual characterization, and repaired high-dimensional and one-dimensional reversal-symmetry
theorems for the two-step and $p$-step linearly implicit energy-preserving exponential (LIEEP)
integrators of Lu Li (`arXiv:2104.12118v1`, Section 2).

## Main declarations

- **Linearly implicit step reformulation and small-step unique solvability**:
  `Papers.arxiv_2104_12118.IsAffineInLastStep`,
  `Papers.arxiv_2104_12118.isAffineInLastStep_def`,
  `Papers.arxiv_2104_12118.isAffineInLastStep_iff`,
  `Papers.arxiv_2104_12118.lieepStepMatrix`,
  `Papers.arxiv_2104_12118.lieepStepRHS`,
  `Papers.arxiv_2104_12118.isHigherLIEEPStep_snoc_iff_linearSystem`,
  `Papers.arxiv_2104_12118.isLIEEPStep_iff_linearSystem`,
  `Papers.arxiv_2104_12118.existsUnique_isHigherLIEEPStep_of_isUnit_det`,
  `Papers.arxiv_2104_12118.exists_pos_forall_isUnit_lieepStepMatrix`,
  `Papers.arxiv_2104_12118.exists_pos_forall_existsUnique_isHigherLIEEPStep`,
  `Papers.arxiv_2104_12118.exists_pos_forall_existsUnique_isLIEEPStep`.
- **Time-reversal characterization and repaired symmetry theorems**:
  `Papers.arxiv_2104_12118.isHigherLIEEPStep_rev_iff_of_step`,
  `Papers.arxiv_2104_12118.isLIEEPStep_rev_iff_of_step`,
  `Papers.arxiv_2104_12118.isHigherLIEEPStep_neg_iff_of_rev_eq`,
  `Papers.arxiv_2104_12118.isHigherLIEEPStep_neg_iff_of_isSymmetricPolarizedDiscreteGradient`,
  `Papers.arxiv_2104_12118.isHigherLIEEPStep_symmetrizePolarizedGrad_neg_iff`,
  `Papers.arxiv_2104_12118.isHigherLIEEPStep_neg_iff_of_unique`,
  `Papers.arxiv_2104_12118.isSymmetricPolarizedDiscreteGradient_two_symmetrizePolarizedGrad`,
  `Papers.arxiv_2104_12118.isLIEEPStep_neg_iff_of_rev_eq`,
  `Papers.arxiv_2104_12118.isLIEEPStep_neg_iff_of_isSymmetricPolarizedDiscreteGradient`,
  `Papers.arxiv_2104_12118.isLIEEPStep_symmetrizePolarizedGrad_neg_iff`,
  `Papers.arxiv_2104_12118.isLIEEPStep_neg_iff_of_unique`.

## Source correspondence

- `LIEEP_Lu_arxiv.tex` (`arXiv:2104.12118v1`):
  - Section 1 and Section 2, Eq. (6), Remark 2 / Eq. (8): `IsAffineInLastStep`, `lieepStepMatrix`,
    `lieepStepRHS`, `isHigherLIEEPStep_snoc_iff_linearSystem`, `isLIEEPStep_iff_linearSystem`,
    `existsUnique_isHigherLIEEPStep_of_isUnit_det`, `exists_pos_forall_isUnit_lieepStepMatrix`,
    `exists_pos_forall_existsUnique_isHigherLIEEPStep`,
    `exists_pos_forall_existsUnique_isLIEEPStep`.
  - Section 2, Theorem 3 (Eq. (15)) and Corollary 3: `isHigherLIEEPStep_rev_iff_of_step`,
    `isLIEEPStep_rev_iff_of_step`, `isHigherLIEEPStep_neg_iff_of_rev_eq`,
    `isHigherLIEEPStep_neg_iff_of_isSymmetricPolarizedDiscreteGradient`,
    `isHigherLIEEPStep_symmetrizePolarizedGrad_neg_iff`, `isHigherLIEEPStep_neg_iff_of_unique`,
    `isSymmetricPolarizedDiscreteGradient_two_symmetrizePolarizedGrad`,
    `isLIEEPStep_neg_iff_of_rev_eq`, `isLIEEPStep_neg_iff_of_isSymmetricPolarizedDiscreteGradient`,
    `isLIEEPStep_symmetrizePolarizedGrad_neg_iff`, `isLIEEPStep_neg_iff_of_unique`.

## Formalization Notes

In `arXiv:2104.12118v1`, Section 2, Theorem 3 and Corollary 3 deduce reversal invariance
$\overline{\nabla}\overline{U}(y_{n+p}, \dots, y_n) =
\overline{\nabla}\overline{U}(y_n, \dots, y_{n+p})$ (Eq. (15)) directly
from the scalar discrete-gradient identity together with cyclic or permutation invariance of
$\overline{U}$. In state dimension $d \ge 2$, the scalar directional identity determines
$\overline{\nabla}\overline{U}$ only modulo vector fields orthogonal to $y_{n+p} - y_n$, so
reversal symmetry of the scheme holds unconditionally in dimension $1$ under continuity of the
polarized discrete gradient (`isLIEEPStep_neg_iff_of_unique`, `isHigherLIEEPStep_neg_iff_of_unique`)
and in arbitrary dimension after Dahlby–Owren reversal symmetrization `symmetrizePolarizedGrad`
(`isLIEEPStep_symmetrizePolarizedGrad_neg_iff`, `isHigherLIEEPStep_symmetrizePolarizedGrad_neg_iff`)
or whenever $\overline{\nabla}\overline{U}$ itself is reversal-symmetric. Explicit planar
canonical Hamiltonian counterexamples are formalized in
`Papers.arxiv_2104_12118.Counterexamples`; see `README.md` (`## Formalization Notes`).
-/

public section

open NumericalAnalysis
open scoped BigOperators Matrix

namespace Papers.arxiv_2104_12118

/-! ### 1. Linearly Implicit Step Reformulation and Small-Step Unique Solvability -/

section AffinePredicate

variable {n : Type*} [Fintype n]

/-- A $(p + 1)$-point discrete gradient `dg` is *affine in the last step* with matrix coefficient
`A` and vector offset `b` if $\overline{\nabla}\overline{U}(y_0, \dots, y_{p-1}, z) =
A(y_0, \dots, y_{p-1}) z + b(y_0, \dots, y_{p-1})$ for all history tuples `init` and next states
`z`. This holds whenever $\overline{U}$ is a quadratic polarization of a polynomial potential. -/
def IsAffineInLastStep (p : ℕ) (dg : (Fin (p + 1) → n → ℝ) → (n → ℝ))
    (A : (Fin p → n → ℝ) → Matrix n n ℝ) (b : (Fin p → n → ℝ) → (n → ℝ)) : Prop :=
  ∀ (init : Fin p → n → ℝ) (z : n → ℝ), dg (Fin.snoc init z) = A init *ᵥ z + b init

/-- Definitional unfolding of `IsAffineInLastStep`. -/
theorem isAffineInLastStep_def (p : ℕ) (dg : (Fin (p + 1) → n → ℝ) → (n → ℝ))
    (A : (Fin p → n → ℝ) → Matrix n n ℝ) (b : (Fin p → n → ℝ) → (n → ℝ)) :
    IsAffineInLastStep p dg A b =
      ∀ (init : Fin p → n → ℝ) (z : n → ℝ), dg (Fin.snoc init z) = A init *ᵥ z + b init := by rfl

@[simp, grind =]
theorem isAffineInLastStep_iff {p : ℕ} {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)}
    {A : (Fin p → n → ℝ) → Matrix n n ℝ} {b : (Fin p → n → ℝ) → (n → ℝ)} :
    IsAffineInLastStep p dg A b ↔
      ∀ (init : Fin p → n → ℝ) (z : n → ℝ), dg (Fin.snoc init z) = A init *ᵥ z + b init := Iff.rfl

end AffinePredicate

section LinearSystemSolvability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Linearly implicit coefficient matrix
$I - p h \, \varphi_1(p h J M) J A$ governing a single step of the $p$-step LIEEP scheme when the
polarized discrete gradient has last-argument Jacobian matrix `A`. -/
noncomputable def lieepStepMatrix (p : ℕ) (J M A : Matrix n n ℝ) (h : ℝ) : Matrix n n ℝ :=
  1 - ((p : ℝ) * h) • (phiSeries 1 (((p : ℝ) * h) • (J * M)) * J * A)

/-- Definitional formula for `lieepStepMatrix`. -/
theorem lieepStepMatrix_def (p : ℕ) (J M A : Matrix n n ℝ) (h : ℝ) :
    lieepStepMatrix p J M A h =
      1 - ((p : ℝ) * h) • (phiSeries 1 (((p : ℝ) * h) • (J * M)) * J * A) := by rfl

@[simp, grind =]
theorem lieepStepMatrix_zero (p : ℕ) (J M A : Matrix n n ℝ) :
    lieepStepMatrix p J M A 0 = 1 := by
  simp [lieepStepMatrix_def]

/-- Known right-hand side vector
$\exp(p h J M) y_0 + p h \, \varphi_1(p h J M) J b$ of the linear system solved at each step of
the $p$-step LIEEP scheme. -/
noncomputable def lieepStepRHS (p : ℕ) (J M : Matrix n n ℝ) (y₀ b : n → ℝ) (h : ℝ) : n → ℝ :=
  NormedSpace.exp (((p : ℝ) * h) • (J * M)) *ᵥ y₀ +
    ((p : ℝ) * h) • (phiSeries 1 (((p : ℝ) * h) • (J * M)) *ᵥ (J *ᵥ b))

/-- Definitional formula for `lieepStepRHS`. -/
theorem lieepStepRHS_def (p : ℕ) (J M : Matrix n n ℝ) (y₀ b : n → ℝ) (h : ℝ) :
    lieepStepRHS p J M y₀ b h =
      NormedSpace.exp (((p : ℝ) * h) • (J * M)) *ᵥ y₀ +
        ((p : ℝ) * h) • (phiSeries 1 (((p : ℝ) * h) • (J * M)) *ᵥ (J *ᵥ b)) := by rfl

@[simp, grind =]
theorem lieepStepRHS_zero (p : ℕ) (J M : Matrix n n ℝ) (y₀ b : n → ℝ) :
    lieepStepRHS p J M y₀ b 0 = y₀ := by
  simp [lieepStepRHS_def]

/-- Exact linearly implicit reformulation of the $p$-step LIEEP scheme: when $p > 0$ and `dg` is
affine in its last argument (`dg (Fin.snoc init z) = A init *ᵥ z + b init`), advancing from history
`init` to next state `z` is equivalent to solving the single linear system
`lieepStepMatrix p J M (A init) h *ᵥ z = lieepStepRHS p J M (init ⟨0, hp⟩) (b init) h`. -/
theorem isHigherLIEEPStep_snoc_iff_linearSystem {p : ℕ} (hp : 0 < p) {J M : Matrix n n ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)} {A : (Fin p → n → ℝ) → Matrix n n ℝ}
    {b : (Fin p → n → ℝ) → (n → ℝ)} (haff : IsAffineInLastStep p dg A b)
    (h : ℝ) (init : Fin p → n → ℝ) (z : n → ℝ) :
    IsHigherLIEEPStep p J M dg h (Fin.snoc init z) ↔
      lieepStepMatrix p J M (A init) h *ᵥ z = lieepStepRHS p J M (init ⟨0, hp⟩) (b init) h := by
  have hz0 : Fin.snoc (α := fun _ ↦ n → ℝ) init z 0 = init ⟨0, hp⟩ := by
    have h0 : (0 : Fin (p + 1)) = (⟨0, hp⟩ : Fin p).castSucc := by ext; simp
    rw [h0, Fin.snoc_castSucc]
  rw [isHigherLIEEPStep_iff, Fin.snoc_last, hz0, isAffineInLastStep_iff.mp haff init z,
    lieepStepMatrix_def, lieepStepRHS_def]
  simp only [Matrix.mulVec_add, smul_add, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  constructor <;> intro heq <;> ext i
  · have hi := congrFun heq i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  · have hi := congrFun heq i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith

/-- Two-step linearly implicit reformulation: when `IsAffineInLastStep 2 dg A b`, `IsLIEEPStep`
with history `(y₀, y₁)` and unknown `z` is equivalent to the linear system
`lieepStepMatrix 2 J M (A ![y₀, y₁]) h *ᵥ z = lieepStepRHS 2 J M y₀ (b ![y₀, y₁]) h`. -/
theorem isLIEEPStep_iff_linearSystem {J M : Matrix n n ℝ}
    {dg : (Fin 3 → n → ℝ) → (n → ℝ)} {A : (Fin 2 → n → ℝ) → Matrix n n ℝ}
    {b : (Fin 2 → n → ℝ) → (n → ℝ)} (haff : IsAffineInLastStep 2 dg A b)
    (h : ℝ) (y₀ y₁ z : n → ℝ) :
    IsLIEEPStep J M dg h y₀ y₁ z ↔
      lieepStepMatrix 2 J M (A ![y₀, y₁]) h *ᵥ z = lieepStepRHS 2 J M y₀ (b ![y₀, y₁]) h := by
  have hsnoc : (![y₀, y₁, z] : Fin 3 → n → ℝ) = Fin.snoc ![y₀, y₁] z := by
    ext k; fin_cases k <;> rfl
  rw [← isHigherLIEEPStep_two_vec_iff, hsnoc,
    isHigherLIEEPStep_snoc_iff_linearSystem Nat.zero_lt_two haff]
  rfl

/-- Unique solvability of a single $p$-step LIEEP update whenever the step matrix determinant is a
unit: the unique solution is `(lieepStepMatrix p J M (A init) h)⁻¹ *ᵥ lieepStepRHS ...`. -/
theorem existsUnique_isHigherLIEEPStep_of_isUnit_det {p : ℕ} (hp : 0 < p) {J M : Matrix n n ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)} {A : (Fin p → n → ℝ) → Matrix n n ℝ}
    {b : (Fin p → n → ℝ) → (n → ℝ)} (haff : IsAffineInLastStep p dg A b)
    {h : ℝ} {init : Fin p → n → ℝ} (hdet : IsUnit (lieepStepMatrix p J M (A init) h).det) :
    ∃! z : n → ℝ, IsHigherLIEEPStep p J M dg h (Fin.snoc init z) := by
  let W := lieepStepMatrix p J M (A init) h
  let rhs := lieepStepRHS p J M (init ⟨0, hp⟩) (b init) h
  refine ⟨W⁻¹ *ᵥ rhs, ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [isHigherLIEEPStep_snoc_iff_linearSystem hp haff, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv W hdet, Matrix.one_mulVec]
  · have hlin := (isHigherLIEEPStep_snoc_iff_linearSystem hp haff h init z).mp hz
    calc z = 1 *ᵥ z := (Matrix.one_mulVec z).symm
      _ = (W⁻¹ * W) *ᵥ z := by rw [Matrix.nonsing_inv_mul W hdet]
      _ = W⁻¹ *ᵥ rhs := by rw [← Matrix.mulVec_mulVec, hlin]

private lemma norm_phiSeries_one_le_of_norm_le_one :
    open scoped Matrix.Norms.Operator in
    ∀ {X : Matrix n n ℝ}, ‖X‖ ≤ 1 →
      ‖phiSeries 1 X‖ ≤ ‖(1 : Matrix n n ℝ)‖ + Real.exp 1 := by
  open scoped Matrix.Norms.Operator in
  intro X hX
  have hsum := norm_summable_phiSeries_term 1 X
  have htsum : ‖phiSeries 1 X‖ ≤ ∑' k : ℕ, ‖(((k + 1).factorial : ℚ)⁻¹) • X ^ k‖ := by
    rw [phiSeries_def]
    exact norm_tsum_le_tsum_norm hsum
  rw [hsum.tsum_eq_zero_add] at htsum
  simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero] at htsum
  have htail : (∑' k : ℕ, ‖(((k + 1 + 1).factorial : ℚ)⁻¹) • X ^ (k + 1)‖) ≤ Real.exp 1 := by
    rw [Real.exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).tsum_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsum.comp_injective Nat.succ_injective)
      (Real.summable_pow_div_factorial 1)
    rw [norm_smul, norm_inv, ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast, one_pow]
    have hpow : ‖X ^ (k + 1)‖ ≤ 1 :=
      (norm_pow_le' X (Nat.succ_pos k)).trans (pow_le_one₀ (norm_nonneg X) hX)
    have hfac : ((k + 1 + 1).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr k.factorial_pos)
        (by exact_mod_cast Nat.factorial_le (by omega))
    calc ((k + 1 + 1).factorial : ℝ)⁻¹ * ‖X ^ (k + 1)‖
        ≤ ((k + 1 + 1).factorial : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (k.factorial : ℝ)⁻¹ := by linarith
      _ = 1 / (k.factorial : ℝ) := (one_div _).symm
  exact htsum.trans (add_le_add_right htail _)

/-- Small-step nonsingularity of `lieepStepMatrix`: for any $p \in \mathbb{N}$ and matrices
`J M A : Matrix n n ℝ`, there exists a threshold $h_0 > 0$ such that
`lieepStepMatrix p J M A h` has unit determinant for all step sizes $|h| < h_0$. -/
theorem exists_pos_forall_isUnit_lieepStepMatrix (p : ℕ) (J M A : Matrix n n ℝ) :
    ∃ h₀ > 0, ∀ h : ℝ, |h| < h₀ → IsUnit (lieepStepMatrix p J M A h).det := by
  open scoped Matrix.Norms.Operator in
  set C : ℝ := ‖(1 : Matrix n n ℝ)‖ + Real.exp 1
  have hC : 0 ≤ C := by positivity
  set den : ℝ := (p : ℝ) * ‖J * M‖ + (p : ℝ) * (C * ‖J‖ * ‖A‖) + 1
  have hden : 0 < den := by positivity
  refine ⟨den⁻¹, inv_pos.mpr hden, fun h hh ↦ ?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det, lieepStepMatrix_def]
  refine isUnit_one_sub_of_norm_lt_one_matrix ?_
  have hmul_lt : |h| * den < 1 :=
    (mul_lt_mul_of_pos_right hh hden).trans_eq (inv_mul_cancel₀ hden.ne')
  have hJM_le : ‖((p : ℝ) * h) • (J * M)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
    have hnn : 0 ≤ (p : ℝ) * (C * ‖J‖ * ‖A‖) := by positivity
    have hden_ge : (p : ℝ) * ‖J * M‖ ≤ den := by dsimp only [den]; linarith
    have hle : (p : ℝ) * |h| * ‖J * M‖ ≤ |h| * den := by
      calc (p : ℝ) * |h| * ‖J * M‖ = |h| * ((p : ℝ) * ‖J * M‖) := by ring
        _ ≤ |h| * den := mul_le_mul_of_nonneg_left hden_ge (abs_nonneg h)
    exact hle.trans hmul_lt.le
  have hphi : ‖phiSeries 1 (((p : ℝ) * h) • (J * M))‖ ≤ C :=
    norm_phiSeries_one_le_of_norm_le_one hJM_le
  have hprod : ‖phiSeries 1 (((p : ℝ) * h) • (J * M)) * J * A‖ ≤ C * ‖J‖ * ‖A‖ := by
    calc ‖phiSeries 1 (((p : ℝ) * h) • (J * M)) * J * A‖
        ≤ ‖phiSeries 1 (((p : ℝ) * h) • (J * M)) * J‖ * ‖A‖ := norm_mul_le _ _
      _ ≤ (‖phiSeries 1 (((p : ℝ) * h) • (J * M))‖ * ‖J‖) * ‖A‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg A)
      _ ≤ (C * ‖J‖) * ‖A‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hphi (norm_nonneg J)) (norm_nonneg A)
      _ = C * ‖J‖ * ‖A‖ := by ring
  have hnn_JM : 0 ≤ (p : ℝ) * ‖J * M‖ := by positivity
  have hden_ge2 : (p : ℝ) * (C * ‖J‖ * ‖A‖) ≤ den := by dsimp only [den]; linarith
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
  calc (p : ℝ) * |h| * ‖phiSeries 1 (((p : ℝ) * h) • (J * M)) * J * A‖
      ≤ (p : ℝ) * |h| * (C * ‖J‖ * ‖A‖) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg (Nat.cast_nonneg p) (abs_nonneg h))
    _ = |h| * ((p : ℝ) * (C * ‖J‖ * ‖A‖)) := by ring
    _ ≤ |h| * den := mul_le_mul_of_nonneg_left hden_ge2 (abs_nonneg h)
    _ < 1 := hmul_lt

/-- Small-step unique solvability of the $p$-step LIEEP scheme: when $p > 0$ and `dg` is affine in
the last step, for every history `init : Fin p → n → ℝ` there exists $h_0 > 0$ such that for all
$|h| < h_0$ there is a unique next state `z` satisfying
`IsHigherLIEEPStep p J M dg h (Fin.snoc init z)`. -/
theorem exists_pos_forall_existsUnique_isHigherLIEEPStep {p : ℕ} (hp : 0 < p)
    (J M : Matrix n n ℝ) {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)}
    {A : (Fin p → n → ℝ) → Matrix n n ℝ} {b : (Fin p → n → ℝ) → (n → ℝ)}
    (haff : IsAffineInLastStep p dg A b) (init : Fin p → n → ℝ) :
    ∃ h₀ > 0, ∀ h : ℝ, |h| < h₀ → ∃! z : n → ℝ, IsHigherLIEEPStep p J M dg h (Fin.snoc init z) := by
  obtain ⟨h₀, hh₀, hunit⟩ := exists_pos_forall_isUnit_lieepStepMatrix p J M (A init)
  exact ⟨h₀, hh₀, fun h hh ↦ existsUnique_isHigherLIEEPStep_of_isUnit_det hp haff (hunit h hh)⟩

/-- Small-step unique solvability of the two-step LIEEP scheme: when `IsAffineInLastStep 2 dg A b`,
for every initial pair `(y₀, y₁)` there exists $h_0 > 0$ such that for all $|h| < h_0$ there is a
unique `z` satisfying `IsLIEEPStep J M dg h y₀ y₁ z`. -/
theorem exists_pos_forall_existsUnique_isLIEEPStep (J M : Matrix n n ℝ)
    {dg : (Fin 3 → n → ℝ) → (n → ℝ)} {A : (Fin 2 → n → ℝ) → Matrix n n ℝ}
    {b : (Fin 2 → n → ℝ) → (n → ℝ)} (haff : IsAffineInLastStep 2 dg A b) (y₀ y₁ : n → ℝ) :
    ∃ h₀ > 0, ∀ h : ℝ, |h| < h₀ → ∃! z : n → ℝ, IsLIEEPStep J M dg h y₀ y₁ z := by
  obtain ⟨h₀, hh₀, hex⟩ :=
    exists_pos_forall_existsUnique_isHigherLIEEPStep Nat.zero_lt_two J M haff ![y₀, y₁]
  refine ⟨h₀, hh₀, fun h hh ↦ ?_⟩
  have hiff : ∀ z : n → ℝ,
      IsLIEEPStep J M dg h y₀ y₁ z ↔ IsHigherLIEEPStep 2 J M dg h (Fin.snoc ![y₀, y₁] z) := by
    intro z
    have hsnoc : (![y₀, y₁, z] : Fin 3 → n → ℝ) = Fin.snoc ![y₀, y₁] z := by
      ext k; fin_cases k <;> rfl
    rw [← isHigherLIEEPStep_two_vec_iff, hsnoc]
  simpa only [hiff] using hex h hh

end LinearSystemSolvability

/-! ### 2. Exact Reversal Residual Characterization and Repaired Symmetry Theorems -/

section ReversalSymmetry

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact time-reversal residual characterization for the $p$-step LIEEP scheme: if `ys` satisfies
the forward step `IsHigherLIEEPStep p J M dg h ys`, then the reversed tuple `ys ∘ Fin.rev` satisfies
`IsHigherLIEEPStep p J M dg (-h) (ys ∘ Fin.rev)` if and only if
$p h \, \varphi_1(-p h J M) J \bigl(\overline{\nabla}\overline{U}(ys \circ \mathrm{rev}) -
\overline{\nabla}\overline{U}(ys)\bigr) = 0$. -/
theorem isHigherLIEEPStep_rev_iff_of_step {p : ℕ} {J M : Matrix n n ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)} {h : ℝ} {ys : Fin (p + 1) → n → ℝ}
    (hstep : IsHigherLIEEPStep p J M dg h ys) :
    IsHigherLIEEPStep p J M dg (-h) (ys ∘ Fin.rev) ↔
      ((p : ℝ) * h) •
        (phiSeries 1 (-((p : ℝ) * h) • (J * M)) *ᵥ (J *ᵥ (dg (ys ∘ Fin.rev) - dg ys))) = 0 := by
  let s : ℝ := (p : ℝ) * h
  let L : Matrix n n ℝ := J * M
  rw [isHigherLIEEPStep_iff] at hstep ⊢
  have hmul := congrArg (fun w : n → ℝ ↦ NormedSpace.exp (-(s • L)) *ᵥ w) hstep
  have hexp_inv : NormedSpace.exp (-(s • L)) * NormedSpace.exp (s • L) = 1 := by
    rw [← Matrix.exp_add_of_commute (-(s • L)) (s • L)
      (((Commute.refl L).smul_left s).neg_left.smul_right s), neg_add_cancel,
      NormedSpace.exp_zero]
  have hrefl : NormedSpace.exp (-(s • L)) * phiSeries 1 (s • L) = phiSeries 1 (-(s • L)) := by
    simpa only [neg_neg] using matrix_exp_mul_phiSeries_one_neg (-(s • L))
  change NormedSpace.exp (-(s • L)) *ᵥ ys (Fin.last p) =
    NormedSpace.exp (-(s • L)) *ᵥ
      (NormedSpace.exp (s • L) *ᵥ ys 0 + s • (phiSeries 1 (s • L) *ᵥ (J *ᵥ dg ys))) at hmul
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hexp_inv, Matrix.one_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, hrefl] at hmul
  have hlast_rev : (ys ∘ Fin.rev) (Fin.last p) = ys 0 := by simp
  have hzero_rev : (ys ∘ Fin.rev) 0 = ys (Fin.last p) := by simp
  have hs_neg : (p : ℝ) * (-h) = -s := by dsimp [s]; ring
  rw [hlast_rev, hzero_rev, hs_neg]
  change ys 0 = NormedSpace.exp ((-s) • L) *ᵥ ys (Fin.last p) +
      (-s) • (phiSeries 1 ((-s) • L) *ᵥ (J *ᵥ dg (ys ∘ Fin.rev))) ↔
    s • (phiSeries 1 ((-s) • L) *ᵥ (J *ᵥ (dg (ys ∘ Fin.rev) - dg ys))) = 0
  rw [neg_smul, neg_smul, Matrix.mulVec_sub, Matrix.mulVec_sub, smul_sub]
  constructor <;> intro heq <;> ext i
  · have hi := congrFun heq i
    have hm := congrFun hmul i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at hi hm ⊢
    linarith
  · have hi := congrFun heq i
    have hm := congrFun hmul i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at hi hm ⊢
    linarith

/-- Exact time-reversal residual characterization for the two-step LIEEP scheme: if
`IsLIEEPStep J M dg h y₀ y₁ y₂`, then `IsLIEEPStep J M dg (-h) y₂ y₁ y₀` holds if and only if
$2 h \, \varphi_1(-2 h J M) J \bigl(\overline{\nabla}\overline{U}(y_2, y_1, y_0) -
\overline{\nabla}\overline{U}(y_0, y_1, y_2)\bigr) = 0$. -/
theorem isLIEEPStep_rev_iff_of_step {J M : Matrix n n ℝ} {dg : (Fin 3 → n → ℝ) → (n → ℝ)}
    {h : ℝ} {y₀ y₁ y₂ : n → ℝ} (hstep : IsLIEEPStep J M dg h y₀ y₁ y₂) :
    IsLIEEPStep J M dg (-h) y₂ y₁ y₀ ↔
      (2 * h) •
        (phiSeries 1 (-(2 * h) • (J * M)) *ᵥ (J *ᵥ (dg ![y₂, y₁, y₀] - dg ![y₀, y₁, y₂]))) = 0 := by
  have hrev_vec : (![y₀, y₁, y₂] : Fin 3 → n → ℝ) ∘ Fin.rev = ![y₂, y₁, y₀] := by
    ext k; fin_cases k <;> rfl
  have hstep' : IsHigherLIEEPStep 2 J M dg h ![y₀, y₁, y₂] :=
    (isHigherLIEEPStep_two_vec_iff J M dg h y₀ y₁ y₂).mpr hstep
  rw [← isHigherLIEEPStep_two_vec_iff, ← hrev_vec, isHigherLIEEPStep_rev_iff_of_step hstep',
    hrev_vec, Nat.cast_ofNat]

/-- Pointwise time-reversal equivalence for `IsHigherLIEEPStep` whenever
`dg (ys ∘ Fin.rev) = dg ys`. -/
theorem isHigherLIEEPStep_neg_iff_of_rev_eq {p : ℕ} {J M : Matrix n n ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)} {h : ℝ} {ys : Fin (p + 1) → n → ℝ}
    (hrev : dg (ys ∘ Fin.rev) = dg ys) :
    IsHigherLIEEPStep p J M dg h ys ↔ IsHigherLIEEPStep p J M dg (-h) (ys ∘ Fin.rev) := by
  have hfwd : ∀ {h' : ℝ} {zs : Fin (p + 1) → n → ℝ},
      dg (zs ∘ Fin.rev) = dg zs → IsHigherLIEEPStep p J M dg h' zs →
        IsHigherLIEEPStep p J M dg (-h') (zs ∘ Fin.rev) := by
    intro h' zs hz hs
    rw [isHigherLIEEPStep_rev_iff_of_step hs, hz, sub_self, Matrix.mulVec_zero,
      Matrix.mulVec_zero, smul_zero]
  refine ⟨hfwd hrev, fun hback ↦ ?_⟩
  have hinv : (ys ∘ Fin.rev) ∘ Fin.rev = ys := funext fun k ↦ by simp
  have hrev' : dg ((ys ∘ Fin.rev) ∘ Fin.rev) = dg (ys ∘ Fin.rev) := by rw [hinv, hrev]
  simpa only [neg_neg, hinv] using hfwd hrev' hback

/-- Time-reversal symmetry of the $p$-step LIEEP scheme for any reversal-symmetric polarized
discrete gradient `dg` (`IsSymmetricPolarizedDiscreteGradient`). -/
theorem isHigherLIEEPStep_neg_iff_of_isSymmetricPolarizedDiscreteGradient {p : ℕ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin p → n → ℝ) → ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)}
    (hdg : IsSymmetricPolarizedDiscreteGradient p gradU Ubar dg)
    (J M : Matrix n n ℝ) (h : ℝ) (ys : Fin (p + 1) → n → ℝ) :
    IsHigherLIEEPStep p J M dg h ys ↔ IsHigherLIEEPStep p J M dg (-h) (ys ∘ Fin.rev) :=
  isHigherLIEEPStep_neg_iff_of_rev_eq (hdg.rev ys)

/-- Repaired high-dimensional $p$-step symmetry via Dahlby–Owren symmetrization: for any
permutation-free polarization `Ubar` and polarized discrete gradient `dg`, the symmetrized polarized
discrete gradient `symmetrizePolarizedGrad dg` makes `IsHigherLIEEPStep` unconditionally
time-reversal symmetric. -/
theorem isHigherLIEEPStep_symmetrizePolarizedGrad_neg_iff {p : ℕ} {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin p → n → ℝ) → ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)}
    (hpol : IsPermutationFreePolarization p U Ubar)
    (hdg : IsPolarizedDiscreteGradient p gradU Ubar dg)
    (J M : Matrix n n ℝ) (h : ℝ) (ys : Fin (p + 1) → n → ℝ) :
    IsHigherLIEEPStep p J M (symmetrizePolarizedGrad dg) h ys ↔
      IsHigherLIEEPStep p J M (symmetrizePolarizedGrad dg) (-h) (ys ∘ Fin.rev) :=
  isHigherLIEEPStep_neg_iff_of_isSymmetricPolarizedDiscreteGradient
    (isSymmetricPolarizedDiscreteGradient_symmetrizePolarizedGrad hdg hpol.rev_eq) J M h ys

/-- One-dimensional $p$-step LIEEP time-reversal symmetry: on any 1D state space (`[Unique n]`),
every continuous $p$-step polarized discrete gradient ($p > 0$) associated with a permutation-free
polarization renders `IsHigherLIEEPStep` time-reversal symmetric without explicit symmetrization. -/
theorem isHigherLIEEPStep_neg_iff_of_unique [Unique n] {p : ℕ} (hp : 0 < p) {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin p → n → ℝ) → ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)} (hcont : Continuous dg)
    (hpol : IsPermutationFreePolarization p U Ubar)
    (hdg : IsPolarizedDiscreteGradient p gradU Ubar dg)
    (J M : Matrix n n ℝ) (h : ℝ) (ys : Fin (p + 1) → n → ℝ) :
    IsHigherLIEEPStep p J M dg h ys ↔ IsHigherLIEEPStep p J M dg (-h) (ys ∘ Fin.rev) :=
  isHigherLIEEPStep_neg_iff_of_isSymmetricPolarizedDiscreteGradient
    (isSymmetricPolarizedDiscreteGradient_of_unique hp hcont hpol.rev_eq hdg) J M h ys

end ReversalSymmetry

section TwoStepSymmetrization

variable {n : Type*} [Fintype n]

/-- For $p = 2$, Dahlby–Owren reversal symmetrization `symmetrizePolarizedGrad dg` of *any*
polarized discrete gradient `dg` (`IsPolarizedDiscreteGradient 2 gradU Ubar dg`) yields a symmetric
polarized discrete gradient for `(gradU, Ubar)`, since `dg` automatically forces swap invariance of
`Ubar`. -/
theorem isSymmetricPolarizedDiscreteGradient_two_symmetrizePolarizedGrad
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin 2 → n → ℝ) → ℝ}
    {dg : (Fin 3 → n → ℝ) → (n → ℝ)} (hdg : IsPolarizedDiscreteGradient 2 gradU Ubar dg) :
    IsSymmetricPolarizedDiscreteGradient 2 gradU Ubar (symmetrizePolarizedGrad dg) := by
  refine isSymmetricPolarizedDiscreteGradient_symmetrizePolarizedGrad hdg fun us ↦ ?_
  have hrev : us ∘ Fin.rev = ![us 1, us 0] := by ext k; fin_cases k <;> rfl
  have hus : us = ![us 0, us 1] := by ext k; fin_cases k <;> rfl
  rw [hrev]
  conv_rhs => rw [hus]
  exact ubar_two_swap_of_isPolarizedDiscreteGradient hdg (us 0) (us 1)

end TwoStepSymmetrization

section TwoStepReversalSymmetry

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Pointwise time-reversal equivalence for the two-step LIEEP scheme `IsLIEEPStep` whenever
`dg ![y₂, y₁, y₀] = dg ![y₀, y₁, y₂]`. -/
theorem isLIEEPStep_neg_iff_of_rev_eq {J M : Matrix n n ℝ} {dg : (Fin 3 → n → ℝ) → (n → ℝ)}
    {h : ℝ} {y₀ y₁ y₂ : n → ℝ} (hrev : dg ![y₂, y₁, y₀] = dg ![y₀, y₁, y₂]) :
    IsLIEEPStep J M dg h y₀ y₁ y₂ ↔ IsLIEEPStep J M dg (-h) y₂ y₁ y₀ := by
  have hrev_vec : (![y₀, y₁, y₂] : Fin 3 → n → ℝ) ∘ Fin.rev = ![y₂, y₁, y₀] := by
    ext k; fin_cases k <;> rfl
  rw [← isHigherLIEEPStep_two_vec_iff, ← isHigherLIEEPStep_two_vec_iff, ← hrev_vec]
  exact isHigherLIEEPStep_neg_iff_of_rev_eq (by rwa [hrev_vec])

/-- Time-reversal symmetry of the two-step LIEEP scheme for any reversal-symmetric 2-step polarized
discrete gradient (`IsSymmetricPolarizedDiscreteGradient 2 gradU Ubar dg`). -/
theorem isLIEEPStep_neg_iff_of_isSymmetricPolarizedDiscreteGradient
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin 2 → n → ℝ) → ℝ}
    {dg : (Fin 3 → n → ℝ) → (n → ℝ)}
    (hdg : IsSymmetricPolarizedDiscreteGradient 2 gradU Ubar dg)
    (J M : Matrix n n ℝ) (h : ℝ) (y₀ y₁ y₂ : n → ℝ) :
    IsLIEEPStep J M dg h y₀ y₁ y₂ ↔ IsLIEEPStep J M dg (-h) y₂ y₁ y₀ := by
  have hrev_vec : (![y₀, y₁, y₂] : Fin 3 → n → ℝ) ∘ Fin.rev = ![y₂, y₁, y₀] := by
    ext k; fin_cases k <;> rfl
  exact isLIEEPStep_neg_iff_of_rev_eq (hrev_vec ▸ hdg.rev ![y₀, y₁, y₂])

/-- Repaired high-dimensional two-step LIEEP symmetry via Dahlby–Owren symmetrization: for *every*
2-step polarized discrete gradient `dg` (`IsPolarizedDiscreteGradient 2 gradU Ubar dg`), the
symmetrized polarized discrete gradient `symmetrizePolarizedGrad dg` renders `IsLIEEPStep`
time-reversal symmetric while preserving the polarized discrete gradient identity. -/
theorem isLIEEPStep_symmetrizePolarizedGrad_neg_iff
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin 2 → n → ℝ) → ℝ}
    {dg : (Fin 3 → n → ℝ) → (n → ℝ)} (hdg : IsPolarizedDiscreteGradient 2 gradU Ubar dg)
    (J M : Matrix n n ℝ) (h : ℝ) (y₀ y₁ y₂ : n → ℝ) :
    IsLIEEPStep J M (symmetrizePolarizedGrad dg) h y₀ y₁ y₂ ↔
      IsLIEEPStep J M (symmetrizePolarizedGrad dg) (-h) y₂ y₁ y₀ :=
  isLIEEPStep_neg_iff_of_isSymmetricPolarizedDiscreteGradient
    (isSymmetricPolarizedDiscreteGradient_two_symmetrizePolarizedGrad hdg) J M h y₀ y₁ y₂

/-- One-dimensional two-step LIEEP time-reversal symmetry: on any 1D state space (`[Unique n]`),
every continuous 2-step polarized discrete gradient (`IsPolarizedDiscreteGradient 2 gradU Ubar dg`)
makes `IsLIEEPStep` unconditionally time-reversal symmetric. -/
theorem isLIEEPStep_neg_iff_of_unique [Unique n]
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin 2 → n → ℝ) → ℝ}
    {dg : (Fin 3 → n → ℝ) → (n → ℝ)} (hcont : Continuous dg)
    (hdg : IsPolarizedDiscreteGradient 2 gradU Ubar dg)
    (J M : Matrix n n ℝ) (h : ℝ) (y₀ y₁ y₂ : n → ℝ) :
    IsLIEEPStep J M dg h y₀ y₁ y₂ ↔ IsLIEEPStep J M dg (-h) y₂ y₁ y₀ := by
  have hrev : ∀ us : Fin 2 → n → ℝ, Ubar (us ∘ Fin.rev) = Ubar us := fun us ↦ by
    have h1 : us ∘ Fin.rev = ![us 1, us 0] := by ext k; fin_cases k <;> rfl
    have h2 : us = ![us 0, us 1] := by ext k; fin_cases k <;> rfl
    rw [h1]
    conv_rhs => rw [h2]
    exact ubar_two_swap_of_isPolarizedDiscreteGradient hdg (us 0) (us 1)
  exact isLIEEPStep_neg_iff_of_isSymmetricPolarizedDiscreteGradient
    (isSymmetricPolarizedDiscreteGradient_of_unique Nat.zero_lt_two hcont hrev hdg) J M h y₀ y₁ y₂

end TwoStepReversalSymmetry

end Papers.arxiv_2104_12118
