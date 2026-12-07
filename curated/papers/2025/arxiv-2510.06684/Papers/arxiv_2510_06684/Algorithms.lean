module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang An, Chenhao Si, Ming Yan, Shiqian Ma,
   "AutoBalance: An Automatic Balancing Framework for Training Physics-Informed Neural
   Networks", arXiv:2510.06684 (v1), https://arxiv.org/abs/2510.06684v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order

/-!
# Diagonal Preconditioning Matrices and AutoBalance Algorithms

This module formalizes the diagonal curvature preconditioners and the three adaptive
optimization algorithms analyzed in Kang An, Chenhao Si, Ming Yan, and Shiqian Ma, *"AutoBalance:
An Automatic Balancing Framework for Training Physics-Informed Neural Networks"*
(`arXiv:2510.06684v1`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `absDiag`, `invSqrtAbsDiag`: diagonal preconditioner `\mathrm{diag}(|v|)` and inverse
  square-root preconditioner `\mathrm{diag}(|v|^{-1/2})`, together with symmetry, positive
  semidefiniteness, positive definiteness, invertibility, continuous-functional-calculus square
  root (`cfc_sqrt_absDiag_eq`), sandwich identities, and Loewner order bounds
  (`smul_one_le_absDiag`, `absDiag_le_smul_one`).
* `AutoAdamWState`, `autoAdamWStep`, `autoAdamWRollout`: multi-loss `AutoAdamW` optimizer with
  decoupled bias-corrected moment estimates and decoupled weight decay, together with second-moment
  nonnegativity (`autoAdamWRollout_secondMoment_nonneg`) and square-root denominator positivity
  (`autoAdamWRollout_sqrt_denom_pos`).
* `NoBiasAdamState`, `noBiasAdamStep`, `noBiasAdamRollout`: single-loss Adam without bias
  correction, together with its exact preconditioned gradient descent reduction at `\beta_1 = 0`,
  `\beta_2 = 1` (`noBiasAdamRollout_zero_one_params_succ`).
* `NoBiasAutoAdamState`, `noBiasAutoAdamStep`, `noBiasAutoAdamRollout`: multi-loss AutoAdam
  without bias correction, its reduction at `\beta_1 = 0`, `\beta_2 = 1` for general `n` and
  `n = 2` (`noBiasAutoAdamRollout_zero_one_params_succ`,
  `noBiasAutoAdamRollout_zero_one_params_succ_two`), and positive gradient-scale invariance of its
  normalized update directions (`noBiasAutoAdam_direction_scale_invariant`).

## Source correspondence

* Diagonal preconditioning matrices `D = \mathrm{diag}(|\nabla L(w^0)|)` and `D^{-1/2}`:
  Section 3.2 (Definition `\ref{def:bounded_init}`), Appendix `\ref{append:LemmaProof}`
  (proofs of Theorem `\ref{thm:main_result}` and Corollary `\ref{cor:condnum}`).
* Update-scale harmonization under gradient rescaling: Section 3.3 (`\ref{sec:GradientBalance}`).
* `AutoAdamW` for `n` loss terms: Appendix `\ref{AutoAdamW}`.
* Adam without bias correction: Appendix `\ref{alg:AdamWwithnobias}`.
* AutoAdam for `n` loss functions without bias correction: Appendix `\ref{alg:nobiasAutoAdam}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped MatrixOrder

namespace Papers.arxiv_2510_06684

/-! ### Diagonal Preconditioning Matrices -/

section DiagonalPreconditioner

variable {ι : Type*} [DecidableEq ι]

/-- Diagonal preconditioning matrix `\mathrm{diag}(|v|)` with diagonal entries `|v i|`. -/
def absDiag (v : ι → ℝ) : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ |v i|)

/-- Inverse square-root diagonal preconditioning matrix `\mathrm{diag}(|v|^{-1/2})` with diagonal
entries `(Real.sqrt |v i|)⁻¹`. -/
def invSqrtAbsDiag (v : ι → ℝ) : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt |v i|)⁻¹)

/-- Definitional unfolding of `absDiag`. -/
theorem absDiag_def (v : ι → ℝ) : absDiag v = Matrix.diagonal (fun i ↦ |v i|) := rfl

@[simp, grind =]
theorem absDiag_apply (v : ι → ℝ) (i j : ι) :
    absDiag v i j = if i = j then |v i| else 0 :=
  Matrix.diagonal_apply (fun i ↦ |v i|) i j

/-- Definitional unfolding of `invSqrtAbsDiag`. -/
theorem invSqrtAbsDiag_def (v : ι → ℝ) :
    invSqrtAbsDiag v = Matrix.diagonal (fun i ↦ (Real.sqrt |v i|)⁻¹) := rfl

@[simp, grind =]
theorem invSqrtAbsDiag_apply (v : ι → ℝ) (i j : ι) :
    invSqrtAbsDiag v i j = if i = j then (Real.sqrt |v i|)⁻¹ else 0 :=
  Matrix.diagonal_apply (fun i ↦ (Real.sqrt |v i|)⁻¹) i j

private lemma isSymm_diagonal (d : ι → ℝ) : (Matrix.diagonal d).IsSymm := by
  ext i j
  by_cases h : i = j <;> simp [h, eq_comm]

/-- The diagonal matrix `absDiag v` is symmetric. -/
theorem absDiag_isSymm (v : ι → ℝ) : (absDiag v).IsSymm := isSymm_diagonal _

/-- The diagonal matrix `absDiag v` is positive semidefinite. -/
theorem absDiag_posSemidef (v : ι → ℝ) : (absDiag v).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun i ↦ abs_nonneg (v i)

/-- The inverse square-root diagonal matrix `invSqrtAbsDiag v` is symmetric. -/
theorem invSqrtAbsDiag_isSymm (v : ι → ℝ) : (invSqrtAbsDiag v).IsSymm := isSymm_diagonal _

/-- The inverse square-root diagonal matrix `invSqrtAbsDiag v` is positive semidefinite. -/
theorem invSqrtAbsDiag_posSemidef (v : ι → ℝ) : (invSqrtAbsDiag v).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- When every entry of `v` is nonzero, `absDiag v` is positive definite. -/
theorem absDiag_posDef_of_ne_zero {v : ι → ℝ} (hv : ∀ i, v i ≠ 0) : (absDiag v).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ abs_pos.mpr (hv i)

/-- When every entry of `v` is nonzero, `invSqrtAbsDiag v` is positive definite. -/
theorem invSqrtAbsDiag_posDef_of_ne_zero {v : ι → ℝ} (hv : ∀ i, v i ≠ 0) :
    (invSqrtAbsDiag v).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hv i)))

/-- If `c ≤ |v i|` for every coordinate `i`, then `c • 1 ≤ absDiag v` in the Loewner order. -/
theorem smul_one_le_absDiag {c : ℝ} {v : ι → ℝ} (hc : ∀ i, c ≤ |v i|) :
    c • (1 : Matrix ι ι ℝ) ≤ absDiag v := by
  rw [Matrix.le_iff, absDiag_def, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub,
    Matrix.posSemidef_diagonal_iff]
  exact fun i ↦ sub_nonneg.mpr (hc i)

/-- If `|v i| ≤ c` for every coordinate `i`, then `absDiag v ≤ c • 1` in the Loewner order. -/
theorem absDiag_le_smul_one {c : ℝ} {v : ι → ℝ} (hc : ∀ i, |v i| ≤ c) :
    absDiag v ≤ c • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff, absDiag_def, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub,
    Matrix.posSemidef_diagonal_iff]
  exact fun i ↦ sub_nonneg.mpr (hc i)

section FintypeDiagonal

variable [Fintype ι]

private lemma inv_sqrt_abs_mul_abs_mul_inv_sqrt {x : ℝ} (hx : x ≠ 0) :
    (Real.sqrt |x|)⁻¹ * |x| * (Real.sqrt |x|)⁻¹ = 1 := by
  have hs : Real.sqrt |x| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hx)).ne'
  calc
    (Real.sqrt |x|)⁻¹ * |x| * (Real.sqrt |x|)⁻¹
        = (Real.sqrt |x|)⁻¹ * (Real.sqrt |x| * Real.sqrt |x|) * (Real.sqrt |x|)⁻¹ := by
          rw [Real.mul_self_sqrt (abs_nonneg x)]
    _ = ((Real.sqrt |x|)⁻¹ * Real.sqrt |x|) * (Real.sqrt |x| * (Real.sqrt |x|)⁻¹) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hs, mul_inv_cancel₀ hs, mul_one]

/-- When every entry of `v` is nonzero, `absDiag v` is invertible in the matrix ring. -/
theorem isUnit_absDiag_of_ne_zero {v : ι → ℝ} (hv : ∀ i, v i ≠ 0) : IsUnit (absDiag v) :=
  (absDiag_posDef_of_ne_zero hv).isUnit

/-- When every entry of `v` is nonzero, `invSqrtAbsDiag v` is invertible in the matrix ring. -/
theorem isUnit_invSqrtAbsDiag_of_ne_zero {v : ι → ℝ} (hv : ∀ i, v i ≠ 0) :
    IsUnit (invSqrtAbsDiag v) :=
  (invSqrtAbsDiag_posDef_of_ne_zero hv).isUnit

/-- When every entry of `v` is nonzero, the inverse of `absDiag v` is the diagonal matrix with
entries `|v i|⁻¹`. -/
theorem absDiag_inv_eq {v : ι → ℝ} (hv : ∀ i, v i ≠ 0) :
    (absDiag v)⁻¹ = Matrix.diagonal (fun i ↦ |v i|⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [absDiag_def, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i ↦ |v i| * |v i|⁻¹) = fun _ ↦ 1 :=
    funext fun i ↦ mul_inv_cancel₀ (abs_ne_zero.mpr (hv i))
  rw [hdiag]
  exact Matrix.diagonal_one

/-- The continuous-functional-calculus square root of `absDiag v` is the diagonal matrix with
entries `Real.sqrt |v i|`. -/
theorem cfc_sqrt_absDiag_eq (v : ι → ℝ) :
    CFC.sqrt (absDiag v) = Matrix.diagonal (fun i ↦ Real.sqrt |v i|) := by
  refine CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ Real.sqrt_nonneg _))
  rw [absDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1
  exact funext fun i ↦ Real.mul_self_sqrt (abs_nonneg (v i))

/-- When every entry of `v` is nonzero, `invSqrtAbsDiag v` equals `(CFC.sqrt (absDiag v))⁻¹`. -/
theorem invSqrtAbsDiag_eq_inv_cfc_sqrt {v : ι → ℝ} (hv : ∀ i, v i ≠ 0) :
    invSqrtAbsDiag v = (CFC.sqrt (absDiag v))⁻¹ := by
  rw [cfc_sqrt_absDiag_eq v]
  symm
  apply Matrix.inv_eq_right_inv
  rw [invSqrtAbsDiag_def, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i ↦ Real.sqrt |v i| * (Real.sqrt |v i|)⁻¹) = fun _ ↦ 1 :=
    funext fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (abs_pos.mpr (hv i))).ne'
  rw [hdiag]
  exact Matrix.diagonal_one

/-- When every entry of `v` is nonzero, squaring `invSqrtAbsDiag v` recovers `(absDiag v)⁻¹`. -/
theorem invSqrtAbsDiag_mul_invSqrtAbsDiag {v : ι → ℝ} (hv : ∀ i, v i ≠ 0) :
    invSqrtAbsDiag v * invSqrtAbsDiag v = (absDiag v)⁻¹ := by
  rw [invSqrtAbsDiag_def, Matrix.diagonal_mul_diagonal, absDiag_inv_eq hv]
  congr 1
  exact funext fun i ↦ by rw [← mul_inv, Real.mul_self_sqrt (abs_nonneg (v i))]

/-- When every entry of `v` is nonzero, conjugating `absDiag v` by `invSqrtAbsDiag v` gives the
identity matrix `1`. -/
theorem invSqrtAbsDiag_mul_absDiag_mul_invSqrtAbsDiag {v : ι → ℝ} (hv : ∀ i, v i ≠ 0) :
    invSqrtAbsDiag v * absDiag v * invSqrtAbsDiag v = 1 := by
  rw [invSqrtAbsDiag_def, absDiag_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i ↦ (Real.sqrt |v i|)⁻¹ * |v i| * (Real.sqrt |v i|)⁻¹) = fun _ ↦ 1 :=
    funext fun i ↦ inv_sqrt_abs_mul_abs_mul_inv_sqrt (hv i)
  rw [hdiag]
  exact Matrix.diagonal_one

/-- For nonzero-entry vectors `v₁` and `v₂`, conjugating `absDiag v₂ * (absDiag v₁)⁻¹` by
`invSqrtAbsDiag v₂` recovers `(absDiag v₁)⁻¹`. -/
theorem invSqrtAbsDiag_mul_absDiag_mul_inv_mul_invSqrtAbsDiag {v₁ v₂ : ι → ℝ}
    (hv₁ : ∀ i, v₁ i ≠ 0) (hv₂ : ∀ i, v₂ i ≠ 0) :
    invSqrtAbsDiag v₂ * (absDiag v₂ * (absDiag v₁)⁻¹) * invSqrtAbsDiag v₂ = (absDiag v₁)⁻¹ := by
  rw [absDiag_inv_eq hv₁, invSqrtAbsDiag_def, absDiag_def,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  calc
    (Real.sqrt |v₂ i|)⁻¹ * (|v₂ i| * |v₁ i|⁻¹) * (Real.sqrt |v₂ i|)⁻¹
        = ((Real.sqrt |v₂ i|)⁻¹ * |v₂ i| * (Real.sqrt |v₂ i|)⁻¹) * |v₁ i|⁻¹ := by ring
    _ = |v₁ i|⁻¹ := by rw [inv_sqrt_abs_mul_abs_mul_inv_sqrt (hv₂ i), one_mul]

/-- For any vectors `v₁` and `v₂`, the diagonal product `absDiag v₂ * (absDiag v₁)⁻¹` is
symmetric. -/
theorem absDiag_mul_inv_isSymm (v₁ v₂ : ι → ℝ) : (absDiag v₂ * (absDiag v₁)⁻¹).IsSymm := by
  rw [absDiag_def, absDiag_def, Matrix.inv_diagonal, Matrix.diagonal_mul_diagonal]
  exact isSymm_diagonal _

/-- When every entry of `v₁` and `v₂` is nonzero, `absDiag v₂ * (absDiag v₁)⁻¹` is positive
definite. -/
theorem absDiag_mul_inv_posDef {v₁ v₂ : ι → ℝ} (hv₁ : ∀ i, v₁ i ≠ 0) (hv₂ : ∀ i, v₂ i ≠ 0) :
    (absDiag v₂ * (absDiag v₁)⁻¹).PosDef := by
  rw [absDiag_def, absDiag_inv_eq hv₁, Matrix.diagonal_mul_diagonal]
  exact Matrix.PosDef.diagonal fun i ↦
    mul_pos (abs_pos.mpr (hv₂ i)) (inv_pos.mpr (abs_pos.mpr (hv₁ i)))

end FintypeDiagonal

end DiagonalPreconditioner

/-! ### AutoAdamW for `n` Loss Terms -/

section AutoAdamW

variable {ι : Type*}

/-- Optimizer state for `AutoAdamW` with `n` loss components, storing the parameter vector
`params` and per-component first and second moment vectors `firstMoment` and `secondMoment`. -/
@[ext]
structure AutoAdamWState (ι : Type*) (n : ℕ) where
  /-- Current parameter vector `w`. -/
  params : EuclideanSpace ℝ ι
  /-- Per-component first-moment estimates `m_i`. -/
  firstMoment : Fin n → EuclideanSpace ℝ ι
  /-- Per-component second-moment estimates `v_i`. -/
  secondMoment : Fin n → EuclideanSpace ℝ ι

/-- Initial state of `AutoAdamW` at `w₀`, with zero moments `m_i^0 = 0` and `v_i^0 = 0`. -/
def AutoAdamWState.init {n : ℕ} (w₀ : EuclideanSpace ℝ ι) : AutoAdamWState ι n := ⟨w₀, 0, 0⟩

/-- Definitional unfolding of `AutoAdamWState.init`. -/
theorem AutoAdamWState.init_def {n : ℕ} (w₀ : EuclideanSpace ℝ ι) :
    AutoAdamWState.init (n := n) w₀ = { params := w₀, firstMoment := 0, secondMoment := 0 } := rfl

@[simp, grind =]
theorem AutoAdamWState.init_params {n : ℕ} (w₀ : EuclideanSpace ℝ ι) :
    (AutoAdamWState.init (n := n) w₀).params = w₀ := rfl

@[simp, grind =]
theorem AutoAdamWState.init_firstMoment {n : ℕ} (w₀ : EuclideanSpace ℝ ι) :
    (AutoAdamWState.init (n := n) w₀).firstMoment = 0 := rfl

@[simp, grind =]
theorem AutoAdamWState.init_secondMoment {n : ℕ} (w₀ : EuclideanSpace ℝ ι) :
    (AutoAdamWState.init (n := n) w₀).secondMoment = 0 := rfl

/-- Bias-corrected first-moment estimate `\hat{m}_i^{k+1}` for component `i` at step `k`. -/
def autoAdamWFirstMomentHat (n : ℕ) (β₁ : ℝ) (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (k : ℕ) (st : AutoAdamWState ι n) (i : Fin n) : EuclideanSpace ℝ ι :=
  (1 / (1 - β₁ ^ (k + 1))) • (β₁ • st.firstMoment i + (1 - β₁) • g i st.params)

/-- Definitional unfolding of `autoAdamWFirstMomentHat`. -/
theorem autoAdamWFirstMomentHat_def (n : ℕ) (β₁ : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (st : AutoAdamWState ι n)
    (i : Fin n) :
    autoAdamWFirstMomentHat n β₁ g k st i =
      (1 / (1 - β₁ ^ (k + 1))) • (β₁ • st.firstMoment i + (1 - β₁) • g i st.params) := rfl

@[simp, grind =]
theorem autoAdamWFirstMomentHat_ofLp (n : ℕ) (β₁ : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (st : AutoAdamWState ι n)
    (i : Fin n) (j : ι) :
    (autoAdamWFirstMomentHat n β₁ g k st i).ofLp j =
      (1 / (1 - β₁ ^ (k + 1))) *
        (β₁ * (st.firstMoment i).ofLp j + (1 - β₁) * (g i st.params).ofLp j) := rfl

/-- Bias-corrected second-moment estimate `\hat{v}_i^{k+1}` for component `i` at step `k`. -/
def autoAdamWSecondMomentHat (n : ℕ) (β₂ : ℝ) (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (k : ℕ) (st : AutoAdamWState ι n) (i : Fin n) : EuclideanSpace ℝ ι :=
  (1 / (1 - β₂ ^ (k + 1))) •
    (β₂ • st.secondMoment i +
      (1 - β₂) • WithLp.toLp 2 (fun j ↦ (g i st.params).ofLp j * (g i st.params).ofLp j))

/-- Definitional unfolding of `autoAdamWSecondMomentHat`. -/
theorem autoAdamWSecondMomentHat_def (n : ℕ) (β₂ : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (st : AutoAdamWState ι n)
    (i : Fin n) :
    autoAdamWSecondMomentHat n β₂ g k st i = (1 / (1 - β₂ ^ (k + 1))) •
      (β₂ • st.secondMoment i +
        (1 - β₂) • WithLp.toLp 2 (fun j ↦ (g i st.params).ofLp j * (g i st.params).ofLp j)) := rfl

@[simp, grind =]
theorem autoAdamWSecondMomentHat_ofLp (n : ℕ) (β₂ : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (st : AutoAdamWState ι n)
    (i : Fin n) (j : ι) :
    (autoAdamWSecondMomentHat n β₂ g k st i).ofLp j =
      (1 / (1 - β₂ ^ (k + 1))) *
        (β₂ * (st.secondMoment i).ofLp j +
          (1 - β₂) * ((g i st.params).ofLp j * (g i st.params).ofLp j)) := rfl

/-- Preconditioned update direction `d_i^{k+1}` for loss component `i` at step `k`. -/
def autoAdamWDirection (n : ℕ) (β₁ β₂ eps : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (st : AutoAdamWState ι n)
    (i : Fin n) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦
    (autoAdamWFirstMomentHat n β₁ g k st i).ofLp j /
      Real.sqrt ((autoAdamWSecondMomentHat n β₂ g k st i).ofLp j + eps)

/-- Definitional unfolding of `autoAdamWDirection`. -/
theorem autoAdamWDirection_def (n : ℕ) (β₁ β₂ eps : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (st : AutoAdamWState ι n)
    (i : Fin n) :
    autoAdamWDirection n β₁ β₂ eps g k st i =
      WithLp.toLp 2 fun j ↦
        (autoAdamWFirstMomentHat n β₁ g k st i).ofLp j /
          Real.sqrt ((autoAdamWSecondMomentHat n β₂ g k st i).ofLp j + eps) := rfl

@[simp, grind =]
theorem autoAdamWDirection_ofLp (n : ℕ) (β₁ β₂ eps : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (st : AutoAdamWState ι n)
    (i : Fin n) (j : ι) :
    (autoAdamWDirection n β₁ β₂ eps g k st i).ofLp j =
      (autoAdamWFirstMomentHat n β₁ g k st i).ofLp j /
        Real.sqrt ((autoAdamWSecondMomentHat n β₂ g k st i).ofLp j + eps) := rfl

/-- One iteration of `AutoAdamW` for `n` loss components at zero-based step `k` (using
bias-correction exponent `k + 1`), with moment decay rates `β₁`, `β₂`, stabilization constant
`eps`, weight decay `γ`, learning rate `η`, and component gradient maps `g`. -/
def autoAdamWStep (n : ℕ) (β₁ β₂ eps γ η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (st : AutoAdamWState ι n) :
    AutoAdamWState ι n where
  params :=
    (1 - η * γ) • st.params -
      η • ((1 / (n : ℝ)) • ∑ i : Fin n, autoAdamWDirection n β₁ β₂ eps g k st i)
  firstMoment := fun i ↦ β₁ • st.firstMoment i + (1 - β₁) • g i st.params
  secondMoment := fun i ↦
    β₂ • st.secondMoment i +
      (1 - β₂) • WithLp.toLp 2 (fun j ↦ (g i st.params).ofLp j * (g i st.params).ofLp j)

/-- Definitional unfolding of `autoAdamWStep`. -/
theorem autoAdamWStep_def (n : ℕ) (β₁ β₂ eps γ η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (st : AutoAdamWState ι n) :
    autoAdamWStep n β₁ β₂ eps γ η g k st =
      ⟨(1 - η * γ) • st.params -
          η • ((1 / (n : ℝ)) • ∑ i : Fin n, autoAdamWDirection n β₁ β₂ eps g k st i),
        fun i ↦ β₁ • st.firstMoment i + (1 - β₁) • g i st.params,
        fun i ↦ β₂ • st.secondMoment i +
          (1 - β₂) • WithLp.toLp 2 (fun j ↦ (g i st.params).ofLp j * (g i st.params).ofLp j)⟩ :=
  rfl

@[simp, grind =]
theorem autoAdamWStep_params (n : ℕ) (β₁ β₂ eps γ η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (st : AutoAdamWState ι n) :
    (autoAdamWStep n β₁ β₂ eps γ η g k st).params =
      (1 - η * γ) • st.params -
        η • ((1 / (n : ℝ)) • ∑ i : Fin n, autoAdamWDirection n β₁ β₂ eps g k st i) := rfl

@[simp, grind =]
theorem autoAdamWStep_firstMoment (n : ℕ) (β₁ β₂ eps γ η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (st : AutoAdamWState ι n) :
    (autoAdamWStep n β₁ β₂ eps γ η g k st).firstMoment =
      fun i ↦ β₁ • st.firstMoment i + (1 - β₁) • g i st.params := rfl

@[simp, grind =]
theorem autoAdamWStep_secondMoment (n : ℕ) (β₁ β₂ eps γ η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (st : AutoAdamWState ι n) :
    (autoAdamWStep n β₁ β₂ eps γ η g k st).secondMoment = fun i ↦
      β₂ • st.secondMoment i +
        (1 - β₂) • WithLp.toLp 2 (fun j ↦ (g i st.params).ofLp j * (g i st.params).ofLp j) := rfl

/-- `k`-step rollout of `AutoAdamW` starting from `w₀` under step-size schedule `η : ℕ → ℝ`. -/
def autoAdamWRollout (n : ℕ) (β₁ β₂ eps γ : ℝ) (η : ℕ → ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι) :
    ℕ → AutoAdamWState ι n
  | 0 => AutoAdamWState.init w₀
  | k + 1 => autoAdamWStep n β₁ β₂ eps γ (η k) g k (autoAdamWRollout n β₁ β₂ eps γ η g w₀ k)

/-- Definitional unfolding of `autoAdamWRollout`. -/
theorem autoAdamWRollout_def (n : ℕ) (β₁ β₂ eps γ : ℝ) (η : ℕ → ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι) :
    autoAdamWRollout n β₁ β₂ eps γ η g w₀ = fun k ↦ Nat.rec (AutoAdamWState.init w₀)
      (fun m st ↦ autoAdamWStep n β₁ β₂ eps γ (η m) g m st) k := by
  funext k; induction k with | zero => rfl | succ k ih => rw [autoAdamWRollout, ih]

@[simp, grind =]
theorem autoAdamWRollout_zero (n : ℕ) (β₁ β₂ eps γ : ℝ) (η : ℕ → ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι) :
    autoAdamWRollout n β₁ β₂ eps γ η g w₀ 0 = AutoAdamWState.init w₀ := rfl

@[simp, grind =]
theorem autoAdamWRollout_succ (n : ℕ) (β₁ β₂ eps γ : ℝ) (η : ℕ → ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    autoAdamWRollout n β₁ β₂ eps γ η g w₀ (k + 1) =
      autoAdamWStep n β₁ β₂ eps γ (η k) g k (autoAdamWRollout n β₁ β₂ eps γ η g w₀ k) := rfl

/-- When `0 ≤ β₂` and `β₂ ≤ 1`, every coordinate of every component second-moment estimate along
an `AutoAdamW` rollout is nonnegative. -/
theorem autoAdamWRollout_secondMoment_nonneg (n : ℕ) (β₁ β₂ eps γ : ℝ) (η : ℕ → ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι)
    (hβ₂_nonneg : 0 ≤ β₂) (hβ₂_le : β₂ ≤ 1) (k : ℕ) (i : Fin n) (j : ι) :
    0 ≤ ((autoAdamWRollout n β₁ β₂ eps γ η g w₀ k).secondMoment i).ofLp j := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [autoAdamWRollout_succ, autoAdamWStep_secondMoment, WithLp.ofLp_add,
        WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hβ₂_nonneg ih)
        (mul_nonneg (sub_nonneg.mpr hβ₂_le) (mul_self_nonneg _))

/-- When `0 ≤ β₂` and `β₂ < 1`, every coordinate of the bias-corrected second-moment estimate
along an `AutoAdamW` rollout is nonnegative. -/
theorem autoAdamWRollout_secondMomentHat_nonneg (n : ℕ) (β₁ β₂ eps γ : ℝ) (η : ℕ → ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι)
    (hβ₂_nonneg : 0 ≤ β₂) (hβ₂_lt : β₂ < 1) (k : ℕ) (i : Fin n) (j : ι) :
    0 ≤ (autoAdamWSecondMomentHat n β₂ g k
      (autoAdamWRollout n β₁ β₂ eps γ η g w₀ k) i).ofLp j := by
  rw [autoAdamWSecondMomentHat_ofLp]
  have hden : 0 < 1 - β₂ ^ (k + 1) :=
    sub_pos.mpr (pow_lt_one₀ hβ₂_nonneg hβ₂_lt (Nat.succ_ne_zero k))
  have hv : 0 ≤ ((autoAdamWRollout n β₁ β₂ eps γ η g w₀ k).secondMoment i).ofLp j :=
    autoAdamWRollout_secondMoment_nonneg n β₁ β₂ eps γ η g w₀ hβ₂_nonneg hβ₂_lt.le k i j
  exact mul_nonneg (one_div_nonneg.mpr hden.le)
    (add_nonneg (mul_nonneg hβ₂_nonneg hv)
      (mul_nonneg (sub_nonneg.mpr hβ₂_lt.le) (mul_self_nonneg _)))

/-- When `0 ≤ β₂`, `β₂ < 1`, and `0 < eps`, the square-root denominator
`Real.sqrt (vHat j + eps)` in `AutoAdamW` is strictly positive at every step and coordinate. -/
theorem autoAdamWRollout_sqrt_denom_pos (n : ℕ) (β₁ β₂ eps γ : ℝ) (η : ℕ → ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι)
    (hβ₂_nonneg : 0 ≤ β₂) (hβ₂_lt : β₂ < 1) (heps : 0 < eps) (k : ℕ) (i : Fin n) (j : ι) :
    0 < Real.sqrt ((autoAdamWSecondMomentHat n β₂ g k
      (autoAdamWRollout n β₁ β₂ eps γ η g w₀ k) i).ofLp j + eps) := by
  refine Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos ?_ heps)
  exact autoAdamWRollout_secondMomentHat_nonneg n β₁ β₂ eps γ η g w₀ hβ₂_nonneg hβ₂_lt k i j

end AutoAdamW

/-! ### Adam Without Bias Correction -/

section NoBiasAdam

variable {ι : Type*}

/-- Optimizer state for Adam without bias correction, storing the parameter vector `params` and
uncorrected first and second moment vectors `firstMoment` and `secondMoment`. -/
@[ext]
structure NoBiasAdamState (ι : Type*) where
  /-- Current parameter vector `w`. -/
  params : EuclideanSpace ℝ ι
  /-- First-moment estimate `m`. -/
  firstMoment : EuclideanSpace ℝ ι
  /-- Second-moment estimate `v`. -/
  secondMoment : EuclideanSpace ℝ ι

/-- Initial state of Adam without bias correction at `w₀`, with `m^0 = g w₀` and
`v^0 = g w₀ ⊙ g w₀`. -/
def NoBiasAdamState.init (w₀ : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : NoBiasAdamState ι :=
  ⟨w₀, g w₀, WithLp.toLp 2 (fun j ↦ (g w₀).ofLp j * (g w₀).ofLp j)⟩

/-- Definitional unfolding of `NoBiasAdamState.init`. -/
theorem NoBiasAdamState.init_def (w₀ : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    NoBiasAdamState.init w₀ g =
      ⟨w₀, g w₀, WithLp.toLp 2 (fun j ↦ (g w₀).ofLp j * (g w₀).ofLp j)⟩ := rfl

@[simp, grind =]
theorem NoBiasAdamState.init_params (w₀ : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : (NoBiasAdamState.init w₀ g).params = w₀ := rfl

@[simp, grind =]
theorem NoBiasAdamState.init_firstMoment (w₀ : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    (NoBiasAdamState.init w₀ g).firstMoment = g w₀ := rfl

@[simp, grind =]
theorem NoBiasAdamState.init_secondMoment (w₀ : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    (NoBiasAdamState.init w₀ g).secondMoment =
      WithLp.toLp 2 (fun j ↦ (g w₀).ofLp j * (g w₀).ofLp j) := rfl

/-- One iteration of Adam without bias correction with decay rates `β₁`, `β₂`, learning rate `η`,
and gradient map `g`. -/
def noBiasAdamStep (β₁ β₂ η : ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (st : NoBiasAdamState ι) : NoBiasAdamState ι :=
  let mNext := β₁ • st.firstMoment + (1 - β₁) • g st.params
  let vNext := β₂ • st.secondMoment +
    (1 - β₂) • WithLp.toLp 2 (fun j ↦ (g st.params).ofLp j * (g st.params).ofLp j)
  { params := st.params - η • WithLp.toLp 2 (fun j ↦ mNext.ofLp j / Real.sqrt (vNext.ofLp j))
    firstMoment := mNext, secondMoment := vNext }

/-- Definitional unfolding of `noBiasAdamStep`. -/
theorem noBiasAdamStep_def (β₁ β₂ η : ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (st : NoBiasAdamState ι) :
    noBiasAdamStep β₁ β₂ η g st =
      ⟨st.params - η • WithLp.toLp 2 (fun j ↦
          (β₁ • st.firstMoment + (1 - β₁) • g st.params).ofLp j /
            Real.sqrt ((β₂ • st.secondMoment +
              (1 - β₂) • WithLp.toLp 2
                (fun l ↦ (g st.params).ofLp l * (g st.params).ofLp l)).ofLp j)),
        β₁ • st.firstMoment + (1 - β₁) • g st.params,
        β₂ • st.secondMoment +
          (1 - β₂) • WithLp.toLp 2 (fun j ↦ (g st.params).ofLp j * (g st.params).ofLp j)⟩ := rfl

@[simp, grind =]
theorem noBiasAdamStep_params (β₁ β₂ η : ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (st : NoBiasAdamState ι) :
    (noBiasAdamStep β₁ β₂ η g st).params =
      st.params - η • WithLp.toLp 2 (fun j ↦
        (β₁ • st.firstMoment + (1 - β₁) • g st.params).ofLp j /
          Real.sqrt ((β₂ • st.secondMoment +
            (1 - β₂) • WithLp.toLp 2
              (fun l ↦ (g st.params).ofLp l * (g st.params).ofLp l)).ofLp j)) := rfl

@[simp, grind =]
theorem noBiasAdamStep_firstMoment (β₁ β₂ η : ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (st : NoBiasAdamState ι) :
    (noBiasAdamStep β₁ β₂ η g st).firstMoment =
      β₁ • st.firstMoment + (1 - β₁) • g st.params := rfl

@[simp, grind =]
theorem noBiasAdamStep_secondMoment (β₁ β₂ η : ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (st : NoBiasAdamState ι) :
    (noBiasAdamStep β₁ β₂ η g st).secondMoment =
      β₂ • st.secondMoment +
        (1 - β₂) • WithLp.toLp 2 (fun j ↦ (g st.params).ofLp j * (g st.params).ofLp j) := rfl

/-- `k`-step rollout of Adam without bias correction starting from `w₀` with step size `η`. -/
def noBiasAdamRollout (β₁ β₂ η : ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w₀ : EuclideanSpace ℝ ι) : ℕ → NoBiasAdamState ι
  | 0 => NoBiasAdamState.init w₀ g
  | k + 1 => noBiasAdamStep β₁ β₂ η g (noBiasAdamRollout β₁ β₂ η g w₀ k)

/-- Definitional unfolding of `noBiasAdamRollout`. -/
theorem noBiasAdamRollout_def (β₁ β₂ η : ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w₀ : EuclideanSpace ℝ ι) :
    noBiasAdamRollout β₁ β₂ η g w₀ =
      fun k ↦ Nat.rec (NoBiasAdamState.init w₀ g) (fun _ st ↦ noBiasAdamStep β₁ β₂ η g st) k := by
  funext k; induction k with | zero => rfl | succ k ih => rw [noBiasAdamRollout, ih]

@[simp, grind =]
theorem noBiasAdamRollout_zero (β₁ β₂ η : ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w₀ : EuclideanSpace ℝ ι) : noBiasAdamRollout β₁ β₂ η g w₀ 0 = NoBiasAdamState.init w₀ g := rfl

@[simp, grind =]
theorem noBiasAdamRollout_succ (β₁ β₂ η : ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    noBiasAdamRollout β₁ β₂ η g w₀ (k + 1) =
      noBiasAdamStep β₁ β₂ η g (noBiasAdamRollout β₁ β₂ η g w₀ k) := rfl

/-- When `β₁ = 0` and `β₂ = 1`, the first-moment estimate of Adam without bias correction at
step `k + 1` equals the gradient `g w_k` at the preceding iterate. -/
theorem noBiasAdamRollout_zero_one_firstMoment_succ (η : ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (noBiasAdamRollout 0 1 η g w₀ (k + 1)).firstMoment =
      g (noBiasAdamRollout 0 1 η g w₀ k).params := by simp

/-- When `β₁ = 0` and `β₂ = 1`, every coordinate of the second-moment estimate of Adam without
bias correction remains frozen at `((g w₀).ofLp j) ^ 2`. -/
theorem noBiasAdamRollout_zero_one_secondMoment (η : ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι) (k : ℕ) (j : ι) :
    ((noBiasAdamRollout 0 1 η g w₀ k).secondMoment).ofLp j = ((g w₀).ofLp j) ^ 2 := by
  induction k with | zero => simp [sq] | succ k ih => simpa using ih

/-- When `β₁ = 0` and `β₂ = 1`, each step of Adam without bias correction applies the diagonal
matrix `Matrix.diagonal (fun j ↦ |(g w₀).ofLp j|⁻¹)` to `g w_k` (with zero entries at vanishing
initial gradient coordinates). -/
theorem noBiasAdamRollout_zero_one_params_succ_diagonal [Fintype ι] [DecidableEq ι] (η : ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (noBiasAdamRollout 0 1 η g w₀ (k + 1)).params =
      (noBiasAdamRollout 0 1 η g w₀ k).params -
        η • (Matrix.diagonal (fun j ↦ |(g w₀).ofLp j|⁻¹)).toEuclideanLin
          (g (noBiasAdamRollout 0 1 η g w₀ k).params) := by
  simp only [noBiasAdamRollout_succ, noBiasAdamStep_params, zero_smul, sub_zero, one_smul,
    zero_add, sub_self, add_zero]
  congr 2; apply WithLp.ofLp_injective 2; funext j
  rw [WithLp.ofLp_toLp, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_diagonal,
    noBiasAdamRollout_zero_one_secondMoment, Real.sqrt_sq_eq_abs, div_eq_inv_mul]

/-- When `β₁ = 0`, `β₂ = 1`, and the initial gradient `g w₀` has all nonzero coordinates, each step
of Adam without bias correction applies `(absDiag (g w₀).ofLp)⁻¹` to `g w_k`. -/
theorem noBiasAdamRollout_zero_one_params_succ [Fintype ι] [DecidableEq ι] (η : ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w₀ : EuclideanSpace ℝ ι) (hv : ∀ j, (g w₀).ofLp j ≠ 0) (k : ℕ) :
    (noBiasAdamRollout 0 1 η g w₀ (k + 1)).params =
      (noBiasAdamRollout 0 1 η g w₀ k).params -
        η • ((absDiag (g w₀).ofLp)⁻¹).toEuclideanLin
          (g (noBiasAdamRollout 0 1 η g w₀ k).params) := by
  rw [noBiasAdamRollout_zero_one_params_succ_diagonal, absDiag_inv_eq hv]

end NoBiasAdam

/-! ### AutoAdam Without Bias Correction -/

section NoBiasAutoAdam

variable {ι : Type*}

/-- Optimizer state for `AutoAdam` without bias correction over `n` loss components, storing the
parameter vector `params` and per-component uncorrected first and second moment vectors
`firstMoment` and `secondMoment`. -/
@[ext]
structure NoBiasAutoAdamState (ι : Type*) (n : ℕ) where
  /-- Current parameter vector `w`. -/
  params : EuclideanSpace ℝ ι
  /-- Per-component first-moment estimates `m_i`. -/
  firstMoment : Fin n → EuclideanSpace ℝ ι
  /-- Per-component second-moment estimates `v_i`. -/
  secondMoment : Fin n → EuclideanSpace ℝ ι

/-- Initial state of `AutoAdam` without bias correction at `w₀`, with `m_i^0 = g i w₀` and
`v_i^0 = g i w₀ ⊙ g i w₀`. -/
def NoBiasAutoAdamState.init {n : ℕ} (w₀ : EuclideanSpace ℝ ι)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : NoBiasAutoAdamState ι n :=
  ⟨w₀, fun i ↦ g i w₀, fun i ↦ WithLp.toLp 2 (fun j ↦ (g i w₀).ofLp j * (g i w₀).ofLp j)⟩

/-- Definitional unfolding of `NoBiasAutoAdamState.init`. -/
theorem NoBiasAutoAdamState.init_def {n : ℕ} (w₀ : EuclideanSpace ℝ ι)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    NoBiasAutoAdamState.init w₀ g =
      ⟨w₀, fun i ↦ g i w₀, fun i ↦ WithLp.toLp 2 (fun j ↦ (g i w₀).ofLp j * (g i w₀).ofLp j)⟩ :=
  rfl

@[simp, grind =]
theorem NoBiasAutoAdamState.init_params {n : ℕ} (w₀ : EuclideanSpace ℝ ι)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    (NoBiasAutoAdamState.init w₀ g).params = w₀ := rfl

@[simp, grind =]
theorem NoBiasAutoAdamState.init_firstMoment {n : ℕ} (w₀ : EuclideanSpace ℝ ι)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    (NoBiasAutoAdamState.init w₀ g).firstMoment = fun i ↦ g i w₀ := rfl

@[simp, grind =]
theorem NoBiasAutoAdamState.init_secondMoment {n : ℕ} (w₀ : EuclideanSpace ℝ ι)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    (NoBiasAutoAdamState.init w₀ g).secondMoment =
      fun i ↦ WithLp.toLp 2 (fun j ↦ (g i w₀).ofLp j * (g i w₀).ofLp j) := rfl

/-- Normalized update direction `d_i` for component `i` in `AutoAdam` without bias correction. -/
def noBiasAutoAdamDirection {n : ℕ} (β₁ β₂ : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (st : NoBiasAutoAdamState ι n)
    (i : Fin n) : EuclideanSpace ℝ ι :=
  let mNext := β₁ • st.firstMoment i + (1 - β₁) • g i st.params
  let vNext := β₂ • st.secondMoment i +
    (1 - β₂) • WithLp.toLp 2 (fun j ↦ (g i st.params).ofLp j * (g i st.params).ofLp j)
  WithLp.toLp 2 (fun j ↦ mNext.ofLp j / Real.sqrt (vNext.ofLp j))

/-- Definitional unfolding of `noBiasAutoAdamDirection`. -/
theorem noBiasAutoAdamDirection_def {n : ℕ} (β₁ β₂ : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (st : NoBiasAutoAdamState ι n)
    (i : Fin n) :
    noBiasAutoAdamDirection β₁ β₂ g st i =
      WithLp.toLp 2 (fun j ↦
        (β₁ • st.firstMoment i + (1 - β₁) • g i st.params).ofLp j /
          Real.sqrt ((β₂ • st.secondMoment i +
            (1 - β₂) • WithLp.toLp 2
              (fun l ↦ (g i st.params).ofLp l * (g i st.params).ofLp l)).ofLp j)) := rfl

@[simp, grind =]
theorem noBiasAutoAdamDirection_ofLp {n : ℕ} (β₁ β₂ : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (st : NoBiasAutoAdamState ι n)
    (i : Fin n) (j : ι) :
    (noBiasAutoAdamDirection β₁ β₂ g st i).ofLp j =
      (β₁ • st.firstMoment i + (1 - β₁) • g i st.params).ofLp j /
        Real.sqrt ((β₂ • st.secondMoment i +
          (1 - β₂) • WithLp.toLp 2
            (fun l ↦ (g i st.params).ofLp l * (g i st.params).ofLp l)).ofLp j) := rfl

/-- One iteration of `AutoAdam` without bias correction over `n` loss components, with moment
decay rates `β₁`, `β₂`, learning rate `η`, and component gradient maps `g`. -/
def noBiasAutoAdamStep (n : ℕ) (β₁ β₂ η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (st : NoBiasAutoAdamState ι n) :
    NoBiasAutoAdamState ι n where
  params := st.params - η • ((1 / (n : ℝ)) • ∑ i : Fin n, noBiasAutoAdamDirection β₁ β₂ g st i)
  firstMoment := fun i ↦ β₁ • st.firstMoment i + (1 - β₁) • g i st.params
  secondMoment := fun i ↦
    β₂ • st.secondMoment i +
      (1 - β₂) • WithLp.toLp 2 (fun j ↦ (g i st.params).ofLp j * (g i st.params).ofLp j)

/-- Definitional unfolding of `noBiasAutoAdamStep`. -/
theorem noBiasAutoAdamStep_def (n : ℕ) (β₁ β₂ η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (st : NoBiasAutoAdamState ι n) :
    noBiasAutoAdamStep n β₁ β₂ η g st =
      ⟨st.params - η • ((1 / (n : ℝ)) • ∑ i : Fin n, noBiasAutoAdamDirection β₁ β₂ g st i),
        fun i ↦ β₁ • st.firstMoment i + (1 - β₁) • g i st.params,
        fun i ↦ β₂ • st.secondMoment i +
          (1 - β₂) • WithLp.toLp 2 (fun j ↦ (g i st.params).ofLp j * (g i st.params).ofLp j)⟩ :=
  rfl

@[simp, grind =]
theorem noBiasAutoAdamStep_params (n : ℕ) (β₁ β₂ η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (st : NoBiasAutoAdamState ι n) :
    (noBiasAutoAdamStep n β₁ β₂ η g st).params =
      st.params - η • ((1 / (n : ℝ)) • ∑ i : Fin n, noBiasAutoAdamDirection β₁ β₂ g st i) := rfl

@[simp, grind =]
theorem noBiasAutoAdamStep_firstMoment (n : ℕ) (β₁ β₂ η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (st : NoBiasAutoAdamState ι n) :
    (noBiasAutoAdamStep n β₁ β₂ η g st).firstMoment =
      fun i ↦ β₁ • st.firstMoment i + (1 - β₁) • g i st.params := rfl

@[simp, grind =]
theorem noBiasAutoAdamStep_secondMoment (n : ℕ) (β₁ β₂ η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (st : NoBiasAutoAdamState ι n) :
    (noBiasAutoAdamStep n β₁ β₂ η g st).secondMoment = fun i ↦
      β₂ • st.secondMoment i +
        (1 - β₂) • WithLp.toLp 2 (fun j ↦ (g i st.params).ofLp j * (g i st.params).ofLp j) := rfl

/-- `k`-step rollout of `AutoAdam` without bias correction starting from `w₀` with step size `η`. -/
def noBiasAutoAdamRollout (n : ℕ) (β₁ β₂ η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι) :
    ℕ → NoBiasAutoAdamState ι n
  | 0 => NoBiasAutoAdamState.init w₀ g
  | k + 1 => noBiasAutoAdamStep n β₁ β₂ η g (noBiasAutoAdamRollout n β₁ β₂ η g w₀ k)

/-- Definitional unfolding of `noBiasAutoAdamRollout`. -/
theorem noBiasAutoAdamRollout_def (n : ℕ) (β₁ β₂ η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι) :
    noBiasAutoAdamRollout n β₁ β₂ η g w₀ = fun k ↦ Nat.rec (NoBiasAutoAdamState.init w₀ g)
      (fun _ st ↦ noBiasAutoAdamStep n β₁ β₂ η g st) k := by
  funext k; induction k with | zero => rfl | succ k ih => rw [noBiasAutoAdamRollout, ih]

@[simp, grind =]
theorem noBiasAutoAdamRollout_zero (n : ℕ) (β₁ β₂ η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι) :
    noBiasAutoAdamRollout n β₁ β₂ η g w₀ 0 = NoBiasAutoAdamState.init w₀ g := rfl

@[simp, grind =]
theorem noBiasAutoAdamRollout_succ (n : ℕ) (β₁ β₂ η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    noBiasAutoAdamRollout n β₁ β₂ η g w₀ (k + 1) =
      noBiasAutoAdamStep n β₁ β₂ η g (noBiasAutoAdamRollout n β₁ β₂ η g w₀ k) := rfl

/-- When `β₁ = 0` and `β₂ = 1`, the first-moment estimates of `AutoAdam` without bias correction
at step `k + 1` equal `fun i ↦ g i w_k`. -/
theorem noBiasAutoAdamRollout_zero_one_firstMoment_succ (n : ℕ) (η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (noBiasAutoAdamRollout n 0 1 η g w₀ (k + 1)).firstMoment =
      fun i ↦ g i (noBiasAutoAdamRollout n 0 1 η g w₀ k).params := by funext i; simp

/-- When `β₁ = 0` and `β₂ = 1`, every coordinate of every component second-moment estimate of
`AutoAdam` without bias correction remains frozen at `((g i w₀).ofLp j) ^ 2`. -/
theorem noBiasAutoAdamRollout_zero_one_secondMoment (n : ℕ) (η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι) (k : ℕ)
    (i : Fin n) (j : ι) :
    ((noBiasAutoAdamRollout n 0 1 η g w₀ k).secondMoment i).ofLp j = ((g i w₀).ofLp j) ^ 2 := by
  induction k with | zero => simp [sq] | succ k ih => simpa using ih

/-- When `β₁ = 0` and `β₂ = 1`, each step of `AutoAdam` without bias correction averages the
diagonally preconditioned component gradients `Matrix.diagonal (fun j ↦ |(g i w₀).ofLp j|⁻¹)`. -/
theorem noBiasAutoAdamRollout_zero_one_params_succ_diagonal [Fintype ι] [DecidableEq ι]
    (n : ℕ) (η : ℝ) (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (noBiasAutoAdamRollout n 0 1 η g w₀ (k + 1)).params =
      (noBiasAutoAdamRollout n 0 1 η g w₀ k).params -
        (η / (n : ℝ)) • ∑ i : Fin n,
          (Matrix.diagonal (fun j ↦ |(g i w₀).ofLp j|⁻¹)).toEuclideanLin
            (g i (noBiasAutoAdamRollout n 0 1 η g w₀ k).params) := by
  simp only [noBiasAutoAdamRollout_succ, noBiasAutoAdamStep_params, smul_smul, mul_one_div]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply WithLp.ofLp_injective 2; funext j
  simp only [noBiasAutoAdamDirection_ofLp, zero_smul, sub_zero, one_smul, zero_add, sub_self,
    add_zero, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_diagonal,
    noBiasAutoAdamRollout_zero_one_secondMoment, Real.sqrt_sq_eq_abs, div_eq_inv_mul]

/-- When `β₁ = 0`, `β₂ = 1`, and every initial component gradient `g i w₀` has all nonzero
coordinates, each step of `AutoAdam` without bias correction averages
`((absDiag (g i w₀).ofLp)⁻¹).toEuclideanLin (g i w_k)`. -/
theorem noBiasAutoAdamRollout_zero_one_params_succ [Fintype ι] [DecidableEq ι]
    (n : ℕ) (η : ℝ) (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w₀ : EuclideanSpace ℝ ι) (hv : ∀ i j, (g i w₀).ofLp j ≠ 0) (k : ℕ) :
    (noBiasAutoAdamRollout n 0 1 η g w₀ (k + 1)).params =
      (noBiasAutoAdamRollout n 0 1 η g w₀ k).params -
        (η / (n : ℝ)) • ∑ i : Fin n,
          ((absDiag (g i w₀).ofLp)⁻¹).toEuclideanLin
            (g i (noBiasAutoAdamRollout n 0 1 η g w₀ k).params) := by
  rw [noBiasAutoAdamRollout_zero_one_params_succ_diagonal]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [absDiag_inv_eq (hv i)]

/-- Specialization of `noBiasAutoAdamRollout_zero_one_params_succ` to `n = 2` loss components
`![g₀, g₁]` with nonzero initial gradient coordinates. -/
theorem noBiasAutoAdamRollout_zero_one_params_succ_two [Fintype ι] [DecidableEq ι] (η : ℝ)
    (g₀ g₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι)
    (hv₀ : ∀ j, (g₀ w₀).ofLp j ≠ 0) (hv₁ : ∀ j, (g₁ w₀).ofLp j ≠ 0) (k : ℕ) :
    (noBiasAutoAdamRollout 2 0 1 η ![g₀, g₁] w₀ (k + 1)).params =
      (noBiasAutoAdamRollout 2 0 1 η ![g₀, g₁] w₀ k).params -
        (η / 2) •
          (((absDiag (g₀ w₀).ofLp)⁻¹).toEuclideanLin
            (g₀ (noBiasAutoAdamRollout 2 0 1 η ![g₀, g₁] w₀ k).params) +
           ((absDiag (g₁ w₀).ofLp)⁻¹).toEuclideanLin
            (g₁ (noBiasAutoAdamRollout 2 0 1 η ![g₀, g₁] w₀ k).params)) := by
  have hv : ∀ (i : Fin 2) (j : ι), (![g₀, g₁] i w₀).ofLp j ≠ 0 := fun i j ↦ by
    fin_cases i
    · simpa using hv₀ j
    · simpa using hv₁ j
  rw [noBiasAutoAdamRollout_zero_one_params_succ 2 η ![g₀, g₁] w₀ hv k, Fin.sum_univ_two]
  simp

private lemma noBiasAutoAdamDirection_zero_one_scale_of_eq {n : ℕ}
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (st₁ st₂ : NoBiasAutoAdamState ι n) (i : Fin n)
    (hparams : st₁.params = st₂.params)
    (hv₁ : ∀ j, (st₁.secondMoment i).ofLp j = (c i) ^ 2 * ((g i w₀).ofLp j) ^ 2)
    (hv₂ : ∀ j, (st₂.secondMoment i).ofLp j = ((g i w₀).ofLp j) ^ 2) :
    noBiasAutoAdamDirection 0 1 (fun i w ↦ c i • g i w) st₁ i =
      noBiasAutoAdamDirection 0 1 g st₂ i := by
  apply WithLp.ofLp_injective 2; funext j
  simp only [noBiasAutoAdamDirection_ofLp, zero_smul, sub_zero, one_smul, zero_add, sub_self,
    add_zero, hparams, hv₁ j, hv₂ j, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [← mul_pow, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (hc i),
    mul_div_mul_left _ _ (hc i).ne']

private lemma noBiasAutoAdamRollout_zero_one_task_scale_aux (n : ℕ) (η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (k : ℕ) :
    (noBiasAutoAdamRollout n 0 1 η (fun i w ↦ c i • g i w) w₀ k).params =
      (noBiasAutoAdamRollout n 0 1 η g w₀ k).params ∧
    ∀ i j,
      ((noBiasAutoAdamRollout n 0 1 η (fun i w ↦ c i • g i w) w₀ k).secondMoment i).ofLp j =
        (c i) ^ 2 * ((g i w₀).ofLp j) ^ 2 := by
  induction k with
  | zero =>
      refine ⟨rfl, fun i j ↦ ?_⟩
      simp only [noBiasAutoAdamRollout_zero, NoBiasAutoAdamState.init_secondMoment,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      ring
  | succ k ih =>
      refine ⟨?_, fun i j ↦ by simpa using ih.2 i j⟩
      simp only [noBiasAutoAdamRollout_succ, noBiasAutoAdamStep_params, ih.1]
      congr 3
      exact Finset.sum_congr rfl fun i _ ↦ noBiasAutoAdamDirection_zero_one_scale_of_eq g w₀ c hc
        _ _ i ih.1 (ih.2 i) (noBiasAutoAdamRollout_zero_one_secondMoment n η g w₀ k i)

/-- In `AutoAdam` without bias correction with `β₁ = 0` and `β₂ = 1`, rescaling each loss
component's gradient `g i` by an independent positive factor `c i > 0` leaves every component's
normalized update direction `d_i` unchanged at every iteration `k`. -/
theorem noBiasAutoAdam_direction_task_scale_invariant (n : ℕ) (η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (k : ℕ) (i : Fin n) :
    noBiasAutoAdamDirection 0 1 (fun i w ↦ c i • g i w)
        (noBiasAutoAdamRollout n 0 1 η (fun i w ↦ c i • g i w) w₀ k) i =
      noBiasAutoAdamDirection 0 1 g (noBiasAutoAdamRollout n 0 1 η g w₀ k) i :=
  let ⟨hparams, hv₁⟩ := noBiasAutoAdamRollout_zero_one_task_scale_aux n η g w₀ c hc k
  noBiasAutoAdamDirection_zero_one_scale_of_eq g w₀ c hc _ _ i hparams
    (hv₁ i) (noBiasAutoAdamRollout_zero_one_secondMoment n η g w₀ k i)

/-- In `AutoAdam` without bias correction with `β₁ = 0` and `β₂ = 1`, rescaling the component
gradients `g i ↦ c • g i` by a positive scalar `c > 0` leaves every component's normalized update
direction `d_i` unchanged at every iteration `k`. -/
theorem noBiasAutoAdam_direction_scale_invariant (n : ℕ) (η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι)
    (c : ℝ) (hc : 0 < c) (k : ℕ) (i : Fin n) :
    noBiasAutoAdamDirection 0 1 (fun i w ↦ c • g i w)
        (noBiasAutoAdamRollout n 0 1 η (fun i w ↦ c • g i w) w₀ k) i =
      noBiasAutoAdamDirection 0 1 g (noBiasAutoAdamRollout n 0 1 η g w₀ k) i :=
  noBiasAutoAdam_direction_task_scale_invariant n η g w₀ (fun _ ↦ c) (fun _ ↦ hc) k i

/-- In `AutoAdam` without bias correction with `β₁ = 0` and `β₂ = 1`, rescaling each loss
component's gradient `g i` by an independent positive factor `c i > 0` leaves the entire parameter
trajectory `w_k` unchanged. -/
theorem noBiasAutoAdamRollout_zero_one_params_scale_invariant (n : ℕ) (η : ℝ)
    (g : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w₀ : EuclideanSpace ℝ ι)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (k : ℕ) :
    (noBiasAutoAdamRollout n 0 1 η (fun i w ↦ c i • g i w) w₀ k).params =
      (noBiasAutoAdamRollout n 0 1 η g w₀ k).params :=
  (noBiasAutoAdamRollout_zero_one_task_scale_aux n η g w₀ c hc k).1

end NoBiasAutoAdam

end Papers.arxiv_2510_06684
