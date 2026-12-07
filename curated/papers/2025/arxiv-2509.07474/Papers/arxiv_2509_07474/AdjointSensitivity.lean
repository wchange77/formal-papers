module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Wu, Sicheng He, "DKFNet:
   Differentiable Kalman Filter for Field Inversion and Machine Learning", arXiv:2509.07474,
   https://arxiv.org/abs/2509.07474. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07474.AdjointSweep

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Field-Inversion Objectives and Reduced Adjoint Sensitivity

Formalization of the field-inversion observation mismatch residuals and `ℓ²` / squared-`ℓ²`
objectives (`\label{eq:opt}`, `\label{eq:residual_vector}`, lines 354–410; Eq. (17), line 690),
augmented-state partial gradients (`\label{eq:f}`, lines 479–515), and the general reduced
design-sensitivity formulas in both column and `1 × n_d` row forms (`\label{eq:adjoint}`,
lines 421–456) of Yuan Wu and Sicheng He, *DKFNet: Differentiable Kalman Filter for Field
Inversion and Machine Learning* (`arXiv:2509.07474v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Field-inversion observation residuals & objectives** (`\label{eq:opt}`,
  `\label{eq:residual_vector}`, Eq. (17)): `dkfObsResidual`, `dkfFieldInversionSqLoss`,
  `dkfFieldInversionNormLoss`, `dkfFieldInversionSqLoss_eq_sum_sq`,
  `dkfFieldInversionNormLoss_eq_stacked_norm`, `dkfFieldInversionNormLoss_sq`,
  `dkfFieldInversionSqLoss_eq_zero_iff`, `dkfFieldInversionNormLoss_eq_zero_iff`,
  `isMinOn_dkfFieldInversionSqLoss_of_exact`, `isMinOn_dkfFieldInversionNormLoss_of_exact`.
- **Reduced adjoint sensitivity & augmented partial gradients** (`\label{eq:adjoint}`,
  `\label{eq:f}`): `coordGrad_dkfReduced_of_adjoint`, `rowGrad_dkfReduced_of_adjoint`,
  `dkfAugSqLoss`, `dkfAugNormLoss`, `coordGrad_dkfAugSqLoss`, `coordGrad_dkfAugNormLoss`,
  `coordGrad_dkfDesignSqLoss`.

## Source correspondence

- `\label{Subsubsec:Field inv.}`, `\label{eq:opt}`, `\label{eq:residual_vector}` (lines 354–410)
  and `\label{subsec:Rocket}` optimization objective (lines 686–696): `dkfObsResidual`,
  `dkfFieldInversionSqLoss`, `dkfFieldInversionNormLoss`, `dkfFieldInversionSqLoss_eq_sum_sq`,
  `dkfFieldInversionNormLoss_eq_stacked_norm`, `isMinOn_dkfFieldInversionSqLoss_of_exact`,
  `isMinOn_dkfFieldInversionNormLoss_of_exact`.
- `\label{subsubsec:Sensitivity computation}`, `\label{eq:adjoint}`, `\label{eq:f}` (lines
  421–515): `coordGrad_dkfReduced_of_adjoint`, `rowGrad_dkfReduced_of_adjoint`, `dkfAugSqLoss`,
  `dkfAugNormLoss`, `coordGrad_dkfAugSqLoss`, `coordGrad_dkfAugNormLoss`,
  `coordGrad_dkfDesignSqLoss`.
-/

public section

namespace Papers.arxiv_2509_07474

open AdjointSensitivity Filter Matrix Set Topology
open scoped Kronecker Matrix

/-! ### 1. Field-Inversion Observation Residual and Objectives -/

section FieldInversionObjective

variable {nx nu nz : Type*} [Fintype nx]

/-- Stacked observation mismatch residual `e_k = H_{k+1} x_k - z_{k+1}` at step `k : Fin n_t`. -/
def dkfObsResidual {n_t : ℕ} (op : LinearStateSpaceOperators nx nu nz)
    (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) (k : Fin n_t) : nz → ℝ :=
  op.H (k.val + 1) *ᵥ x k - z (k.val + 1)

lemma dkfObsResidual_def {n_t : ℕ} (op : LinearStateSpaceOperators nx nu nz)
    (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) :
    dkfObsResidual op z x = fun k ↦ op.H (k.val + 1) *ᵥ x k - z (k.val + 1) := by rfl

@[simp, grind =] lemma dkfObsResidual_apply {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ)
    (x : Fin n_t → nx → ℝ) (k : Fin n_t) :
    dkfObsResidual op z x k = op.H (k.val + 1) *ᵥ x k - z (k.val + 1) := by rfl

variable [Fintype nz]

/-- Squared Euclidean field-inversion observation loss
`∑ k : Fin n_t, ‖WithLp.toLp 2 (dkfObsResidual op z x k)‖ ^ 2`. -/
noncomputable def dkfFieldInversionSqLoss {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) : ℝ :=
  ∑ k : Fin n_t, ‖WithLp.toLp 2 (dkfObsResidual op z x k)‖ ^ 2

lemma dkfFieldInversionSqLoss_def {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) :
    dkfFieldInversionSqLoss op z x =
      ∑ k : Fin n_t, ‖WithLp.toLp 2 (dkfObsResidual op z x k)‖ ^ 2 := by rfl

/-- Euclidean `ℓ²`-norm field-inversion objective `‖e‖₂ = √(dkfFieldInversionSqLoss op z x)`. -/
noncomputable def dkfFieldInversionNormLoss {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) : ℝ :=
  Real.sqrt (dkfFieldInversionSqLoss op z x)

lemma dkfFieldInversionNormLoss_def {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) :
    dkfFieldInversionNormLoss op z x = Real.sqrt (dkfFieldInversionSqLoss op z x) := by rfl

/-- Coordinatewise sum-of-squares expansion of `dkfFieldInversionSqLoss`. -/
theorem dkfFieldInversionSqLoss_eq_sum_sq {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) :
    dkfFieldInversionSqLoss op z x =
      ∑ k : Fin n_t, ∑ i : nz, (dkfObsResidual op z x k i) ^ 2 := by
  rw [dkfFieldInversionSqLoss_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa [Real.norm_eq_abs, sq_abs] using
    (PiLp.norm_sq_eq_of_L2 (fun _ : nz ↦ ℝ) (WithLp.toLp 2 (dkfObsResidual op z x k)))

/-- `dkfFieldInversionNormLoss` equals the `ℓ²` norm of the stacked residual vector. -/
theorem dkfFieldInversionNormLoss_eq_stacked_norm {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) :
    dkfFieldInversionNormLoss op z x =
      ‖WithLp.toLp 2 (fun ki : Fin n_t × nz ↦ dkfObsResidual op z x ki.1 ki.2)‖ := by
  rw [dkfFieldInversionNormLoss_def, dkfFieldInversionSqLoss_eq_sum_sq, PiLp.norm_eq_of_L2]
  congr 1; rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    simp [Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `dkfFieldInversionSqLoss`. -/
theorem dkfFieldInversionSqLoss_nonneg {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) :
    0 ≤ dkfFieldInversionSqLoss op z x := by
  rw [dkfFieldInversionSqLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `dkfFieldInversionNormLoss`. -/
theorem dkfFieldInversionNormLoss_nonneg {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) :
    0 ≤ dkfFieldInversionNormLoss op z x := by
  rw [dkfFieldInversionNormLoss_def]; exact Real.sqrt_nonneg _

/-- Squaring `dkfFieldInversionNormLoss` recovers `dkfFieldInversionSqLoss`. -/
@[simp, grind =] theorem dkfFieldInversionNormLoss_sq {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) :
    dkfFieldInversionNormLoss op z x ^ 2 = dkfFieldInversionSqLoss op z x := by
  rw [dkfFieldInversionNormLoss_def]
  exact Real.sq_sqrt (dkfFieldInversionSqLoss_nonneg op z x)

/-- `dkfFieldInversionSqLoss op z x = 0` iff `H_{k+1} x_k = z_{k+1}` for all `k`. -/
theorem dkfFieldInversionSqLoss_eq_zero_iff {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) :
    dkfFieldInversionSqLoss op z x = 0 ↔
      ∀ k : Fin n_t, op.H (k.val + 1) *ᵥ x k = z (k.val + 1) := by
  rw [dkfFieldInversionSqLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩
  · have hk := norm_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k)))
    have hres := congr_arg WithLp.ofLp hk
    rw [WithLp.ofLp_toLp, dkfObsResidual_apply] at hres
    exact sub_eq_zero.mp hres
  · simp [dkfObsResidual_apply, h k]

/-- `dkfFieldInversionNormLoss op z x = 0` iff `H_{k+1} x_k = z_{k+1}` for all `k`. -/
theorem dkfFieldInversionNormLoss_eq_zero_iff {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ) (x : Fin n_t → nx → ℝ) :
    dkfFieldInversionNormLoss op z x = 0 ↔
      ∀ k : Fin n_t, op.H (k.val + 1) *ᵥ x k = z (k.val + 1) := by
  rw [dkfFieldInversionNormLoss_def, Real.sqrt_eq_zero (dkfFieldInversionSqLoss_nonneg op z x),
    dkfFieldInversionSqLoss_eq_zero_iff]

/-- Exact observation matching globally minimizes `dkfFieldInversionSqLoss`. -/
theorem isMinOn_dkfFieldInversionSqLoss_of_exact {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ) {x : Fin n_t → nx → ℝ}
    (hexact : ∀ k : Fin n_t, op.H (k.val + 1) *ᵥ x k = z (k.val + 1)) :
    IsMinOn (dkfFieldInversionSqLoss op z) Set.univ x := fun x' _ ↦ by
  change dkfFieldInversionSqLoss op z x ≤ dkfFieldInversionSqLoss op z x'
  rw [(dkfFieldInversionSqLoss_eq_zero_iff op z x).mpr hexact]
  exact dkfFieldInversionSqLoss_nonneg op z x'

/-- Exact observation matching globally minimizes `dkfFieldInversionNormLoss`. -/
theorem isMinOn_dkfFieldInversionNormLoss_of_exact {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ) {x : Fin n_t → nx → ℝ}
    (hexact : ∀ k : Fin n_t, op.H (k.val + 1) *ᵥ x k = z (k.val + 1)) :
    IsMinOn (dkfFieldInversionNormLoss op z) Set.univ x := fun x' _ ↦ by
  change dkfFieldInversionNormLoss op z x ≤ dkfFieldInversionNormLoss op z x'
  rw [(dkfFieldInversionNormLoss_eq_zero_iff op z x).mpr hexact]
  exact dkfFieldInversionNormLoss_nonneg op z x'

end FieldInversionObjective

/-! ### 2. Reduced Adjoint Sensitivity and Augmented-State Partial Gradients -/

section ReducedAdjointSensitivity

/-- **DKF Reduced Design Sensitivity Theorem (Column Form, `\label{eq:adjoint}`)**:
`df/dd = ∂f/∂d - (∂r/∂d)ᵀ ψ` whenever `(∂r/∂y)ᵀ ψ = ∂f/∂y`. -/
theorem coordGrad_dkfReduced_of_adjoint {YIdx DIdx : Type*} [Fintype YIdx] [Finite DIdx]
    [DecidableEq YIdx] [DecidableEq DIdx]
    {obj : (YIdx → ℝ) → (DIdx → ℝ) → ℝ}
    {res : (YIdx → ℝ) → (DIdx → ℝ) → (YIdx → ℝ)}
    {yMap : (DIdx → ℝ) → (YIdx → ℝ)} {d : DIdx → ℝ} {ψ : YIdx → ℝ}
    (hres_ev : ∀ᶠ d' in 𝓝 d, res (yMap d') d' = 0)
    (hobj : DifferentiableAt ℝ (Function.uncurry obj) (yMap d, d))
    (hres : DifferentiableAt ℝ (Function.uncurry res) (yMap d, d))
    (hy : DifferentiableAt ℝ yMap d)
    (hψ : (partialJacX res (yMap d) d)ᵀ *ᵥ ψ = partialGradX obj (yMap d) d) :
    coordGrad (fun d' ↦ obj (yMap d') d') d =
      partialGradU obj (yMap d) d - (partialJacU res (yMap d) d)ᵀ *ᵥ ψ := by
  have hlam : IsFirstOrderAdjoint obj res (yMap d) d (-ψ) := by
    rw [isFirstOrderAdjoint_iff, Matrix.mulVec_neg, hψ]
  simpa [Matrix.mulVec_neg, sub_eq_add_neg] using
    coordGrad_reduced_of_isFirstOrderAdjoint hres_ev hobj hres hy hlam

/-- **DKF Reduced Design Sensitivity Theorem (`1 × n_d` Row Form, `\label{eq:adjoint}`)**:
`df/dd = ∂f/∂d - ψᵀ (∂r/∂d)`. -/
theorem rowGrad_dkfReduced_of_adjoint {YIdx DIdx : Type*} [Fintype YIdx] [Finite DIdx]
    [DecidableEq YIdx] [DecidableEq DIdx]
    {obj : (YIdx → ℝ) → (DIdx → ℝ) → ℝ}
    {res : (YIdx → ℝ) → (DIdx → ℝ) → (YIdx → ℝ)}
    {yMap : (DIdx → ℝ) → (YIdx → ℝ)} {d : DIdx → ℝ} {ψ : YIdx → ℝ}
    (hres_ev : ∀ᶠ d' in 𝓝 d, res (yMap d') d' = 0)
    (hobj : DifferentiableAt ℝ (Function.uncurry obj) (yMap d, d))
    (hres : DifferentiableAt ℝ (Function.uncurry res) (yMap d, d))
    (hy : DifferentiableAt ℝ yMap d)
    (hψ : (partialJacX res (yMap d) d)ᵀ *ᵥ ψ = partialGradX obj (yMap d) d) :
    Matrix.of (fun (_ : Unit) j ↦ coordGrad (fun d' ↦ obj (yMap d') d') d j) =
      Matrix.of (fun (_ : Unit) j ↦ partialGradU obj (yMap d) d j) -
        Matrix.of (fun (_ : Unit) i ↦ ψ i) * partialJacU res (yMap d) d := by
  have hlam : IsFirstOrderAdjoint obj res (yMap d) d (-ψ) := by
    rw [isFirstOrderAdjoint_iff, Matrix.mulVec_neg, hψ]
  have hrow := rowGrad_reduced_of_isFirstOrderAdjoint hres_ev hobj hres hy hlam
  ext ⟨⟩ j
  have hj := congr_fun (congr_fun hrow ()) j
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg] at hj ⊢
  exact hj

/-- Flattened augmented-state field-inversion squared residual loss. -/
noncomputable def dkfAugSqLoss {nx nu nz : Type*} [Fintype nx] [Fintype nz] {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ)
    (y_flat : Fin n_t × (nx ⊕ (nx × nx)) → ℝ) : ℝ :=
  dkfFieldInversionSqLoss op z (fun k i ↦ y_flat (k, Sum.inl i))

lemma dkfAugSqLoss_def {nx nu nz : Type*} [Fintype nx] [Fintype nz] {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ)
    (y_flat : Fin n_t × (nx ⊕ (nx × nx)) → ℝ) :
    dkfAugSqLoss op z y_flat =
      dkfFieldInversionSqLoss op z (fun k i ↦ y_flat (k, Sum.inl i)) := by rfl

/-- Flattened augmented-state Euclidean `ℓ²`-norm field-inversion loss (`\label{eq:opt}`). -/
noncomputable def dkfAugNormLoss {nx nu nz : Type*} [Fintype nx] [Fintype nz] {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ)
    (y_flat : Fin n_t × (nx ⊕ (nx × nx)) → ℝ) : ℝ :=
  dkfFieldInversionNormLoss op z (fun k i ↦ y_flat (k, Sum.inl i))

lemma dkfAugNormLoss_def {nx nu nz : Type*} [Fintype nx] [Fintype nz] {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ)
    (y_flat : Fin n_t × (nx ⊕ (nx × nx)) → ℝ) :
    dkfAugNormLoss op z y_flat =
      dkfFieldInversionNormLoss op z (fun k i ↦ y_flat (k, Sum.inl i)) := by rfl

private lemma hasFDerivAt_dkfAugSqLoss {nx nu nz : Type*} [Fintype nx] [Fintype nz]
    {n_t : ℕ} (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ)
    (y_flat : Fin n_t × (nx ⊕ (nx × nx)) → ℝ) :
    let I := Fin n_t × (nx ⊕ (nx × nx))
    HasFDerivAt (dkfAugSqLoss op z)
      (∑ k : Fin n_t, ∑ r : nz,
        (2 * dkfObsResidual op z (fun k' i ↦ y_flat (k', Sum.inl i)) k r) •
          (∑ j : nx, op.H (k.val + 1) r j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (k, Sum.inl j))) y_flat := by
  dsimp only
  let I := Fin n_t × (nx ⊕ (nx × nx))
  let xOf : (I → ℝ) → Fin n_t → nx → ℝ := fun w k i ↦ w (k, Sum.inl i)
  have hsq : dkfAugSqLoss op z = fun w ↦
      ∑ k : Fin n_t, ∑ r : nz, (dkfObsResidual op z (xOf w) k r) ^ 2 := by
    ext w; rw [dkfAugSqLoss_def, dkfFieldInversionSqLoss_eq_sum_sq]
  have hlin : ∀ (k : Fin n_t) (r : nz), HasFDerivAt
      (fun w : I → ℝ ↦ dkfObsResidual op z (xOf w) k r)
      (∑ j : nx, op.H (k.val + 1) r j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (k, Sum.inl j)) y_flat := by
    intro k r
    have heq : (fun w : I → ℝ ↦ dkfObsResidual op z (xOf w) k r) =
        fun w ↦ (∑ j : nx, op.H (k.val + 1) r j * w (k, Sum.inl j)) - z (k.val + 1) r := by
      ext w; simp [dkfObsResidual_apply, xOf, Matrix.mulVec, dotProduct]
    rw [heq]
    have hsum : HasFDerivAt
        (fun w : I → ℝ ↦ ∑ j : nx, op.H (k.val + 1) r j * w (k, Sum.inl j))
        (∑ j : nx, op.H (k.val + 1) r j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (k, Sum.inl j)) y_flat :=
      HasFDerivAt.fun_sum fun j _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
          (k, Sum.inl j)).hasFDerivAt.const_mul (op.H (k.val + 1) r j)
    exact hsum.sub_const (z (k.val + 1) r)
  rw [hsq]
  refine HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun r _ ↦ ?_
  refine ((hlin k r).pow 2).congr_fderiv ?_
  ext w; dsimp [xOf]; simp [mul_smul, smul_eq_mul]

/-- Coordinate gradient of `dkfAugSqLoss` wrt the flattened augmented state (`\label{eq:f}`). -/
theorem coordGrad_dkfAugSqLoss {nx nu nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx]
    {n_t : ℕ} (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ)
    (y_flat : Fin n_t × (nx ⊕ (nx × nx)) → ℝ) :
    coordGrad (dkfAugSqLoss op z) y_flat = fun kb ↦
      match kb.2 with
      | Sum.inl j =>
          2 * ((op.H (kb.1.val + 1))ᵀ *ᵥ
            dkfObsResidual op z (fun k i ↦ y_flat (k, Sum.inl i)) kb.1) j
      | Sum.inr _ => 0 := by
  have htot := hasFDerivAt_dkfAugSqLoss op z y_flat
  ext ⟨k0, b0⟩
  rw [coordGrad_apply, htot.fderiv]
  rcases b0 with j0 | kl0
  · simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      smul_eq_mul, Prod.mk.injEq, Sum.inl.injEq, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single k0]
    · simp only [true_and, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single j0]
      · simp; ring
      · intro j _ hne; simp [hne]
      · intro hj; exact False.elim (hj (Finset.mem_univ j0))
    · intro k _ hne; simp [hne]
    · intro hk; exact False.elim (hk (Finset.mem_univ k0))
  · simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      smul_eq_mul, Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte, mul_zero,
      Finset.sum_const_zero]

/-- Coordinate gradient of the `ℓ²`-norm objective `dkfAugNormLoss` (`\label{eq:opt}`) at any
augmented trajectory with nonzero residual (`dkfAugNormLoss op z y_flat ≠ 0`). -/
theorem coordGrad_dkfAugNormLoss {nx nu nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx]
    {n_t : ℕ} (op : LinearStateSpaceOperators nx nu nz) (z : ℕ → nz → ℝ)
    {y_flat : Fin n_t × (nx ⊕ (nx × nx)) → ℝ} (hne : dkfAugNormLoss op z y_flat ≠ 0) :
    coordGrad (dkfAugNormLoss op z) y_flat =
      (dkfAugNormLoss op z y_flat)⁻¹ • fun kb ↦
        match kb.2 with
        | Sum.inl j =>
            ((op.H (kb.1.val + 1))ᵀ *ᵥ
              dkfObsResidual op z (fun k i ↦ y_flat (k, Sum.inl i)) kb.1) j
        | Sum.inr _ => 0 := by
  have hsq_ne : dkfAugSqLoss op z y_flat ≠ 0 := by
    intro h0
    apply hne
    rw [dkfAugNormLoss_def, dkfFieldInversionNormLoss_def, ← dkfAugSqLoss_def, h0, Real.sqrt_zero]
  have heq_fn : dkfAugNormLoss op z =
      fun w : Fin n_t × (nx ⊕ (nx × nx)) → ℝ ↦ Real.sqrt (dkfAugSqLoss op z w) := by
    ext w; rw [dkfAugNormLoss_def, dkfFieldInversionNormLoss_def, dkfAugSqLoss_def]
  have htot := (hasFDerivAt_dkfAugSqLoss op z y_flat).sqrt hsq_ne
  rw [← heq_fn] at htot
  have hsq_fderiv := (hasFDerivAt_dkfAugSqLoss op z y_flat).fderiv
  ext kb
  have hkb := congr_fun (coordGrad_dkfAugSqLoss op z y_flat) kb
  rw [coordGrad_apply] at hkb ⊢
  rw [htot.fderiv, smul_apply, smul_eq_mul, ← hsq_fderiv, hkb]
  have hnorm_eq : Real.sqrt (dkfAugSqLoss op z y_flat) = dkfAugNormLoss op z y_flat := by
    rw [dkfAugNormLoss_def, dkfFieldInversionNormLoss_def, dkfAugSqLoss_def]
  rw [hnorm_eq]
  rcases kb with ⟨k0, j0 | kl0⟩
  · simp [Pi.smul_apply, smul_eq_mul]; ring
  · simp

/-- General design-parameterized DKF adjoint gradient formula for `d ↦ opD d` with fixed `H`. -/
theorem coordGrad_dkfDesignSqLoss {nx nu nz DIdx : Type*} [Fintype nx] [Fintype nu] [Fintype nz]
    [DecidableEq nx] [DecidableEq nz] [Finite DIdx] [DecidableEq DIdx] {n_t : ℕ}
    (opD : (DIdx → ℝ) → LinearStateSpaceOperators nx nu nz)
    (Hfix : ℕ → Matrix nz nx ℝ) (hH : ∀ d k, (opD d).H k = Hfix k)
    (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (z : ℕ → nz → ℝ)
    {yMap : (DIdx → ℝ) → (Fin n_t × (nx ⊕ (nx × nx)) → ℝ)} {d : DIdx → ℝ}
    (hres_ev : ∀ᶠ d' in 𝓝 d,
      blockFlattenEquiv n_t (nx ⊕ (nx × nx))
        (dkfAugGlobalResidual (opD d') x₀ P₀ z
          ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm (yMap d'))) = 0)
    (hres_diff : DifferentiableAt ℝ
      (Function.uncurry fun y_flat d' ↦
        blockFlattenEquiv n_t (nx ⊕ (nx × nx))
          (dkfAugGlobalResidual (opD d') x₀ P₀ z
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm y_flat)))
      (yMap d, d))
    (hy : DifferentiableAt ℝ yMap d)
    (hS : ∀ k : Fin n_t, 0 < k.val →
      IsUnit ((opD d).H (k.val + 1) *
        ((opD d).F (k.val + 1) *
          ((dkfAugStateEquiv nx).symm
            (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
              ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm (yMap d)) k)).2 *
          ((opD d).F (k.val + 1))ᵀ + (opD d).Q (k.val + 1)) *
        ((opD d).H (k.val + 1))ᵀ + (opD d).R (k.val + 1))) :
    let res : (Fin n_t × (nx ⊕ (nx × nx)) → ℝ) → (DIdx → ℝ) →
        (Fin n_t × (nx ⊕ (nx × nx)) → ℝ) := fun y_flat d' ↦
      blockFlattenEquiv n_t (nx ⊕ (nx × nx))
        (dkfAugGlobalResidual (opD d') x₀ P₀ z
          ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm y_flat))
    let yBlk := (blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm (yMap d)
    let rhsBlk := (blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm
      (coordGrad (dkfAugSqLoss (opD d) z) (yMap d))
    let ψ := blockFlattenEquiv n_t (nx ⊕ (nx × nx))
      (dkfAdjointSweep (opD d) x₀ P₀ z yBlk rhsBlk)
    coordGrad (fun d' ↦ dkfAugSqLoss (opD d') z (yMap d')) d =
      -((partialJacU res (yMap d) d)ᵀ *ᵥ ψ) := by
  cases nonempty_fintype DIdx
  dsimp only
  let I := Fin n_t × (nx ⊕ (nx × nx))
  let res : (I → ℝ) → (DIdx → ℝ) → (I → ℝ) := fun y_flat d' ↦
    blockFlattenEquiv n_t (nx ⊕ (nx × nx))
      (dkfAugGlobalResidual (opD d') x₀ P₀ z
        ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm y_flat))
  let obj : (I → ℝ) → (DIdx → ℝ) → ℝ := fun y_flat _ ↦ dkfAugSqLoss (opD d) z y_flat
  have hobj_eq : (fun d' ↦ dkfAugSqLoss (opD d') z (yMap d')) = fun d' ↦ obj (yMap d') d' := by
    ext d'; simp only [obj, dkfAugSqLoss_def, dkfFieldInversionSqLoss_def, dkfObsResidual_apply, hH]
  rw [hobj_eq]
  have hobj_diff : DifferentiableAt ℝ (Function.uncurry obj) (yMap d, d) := by
    have hsq : Function.uncurry obj = fun p : (I → ℝ) × (DIdx → ℝ) ↦
        ∑ k : Fin n_t, ∑ r : nz,
          ((∑ j : nx, (opD d).H (k.val + 1) r j * p.1 (k, Sum.inl j)) - z (k.val + 1) r) ^ 2 := by
      ext ⟨y_flat, d'⟩
      simp [obj, dkfAugSqLoss_def, dkfFieldInversionSqLoss_eq_sum_sq, dkfObsResidual_apply,
        Matrix.mulVec, dotProduct]
    rw [hsq]
    refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun r _ ↦ ?_
    refine (DifferentiableAt.sub ?_ (differentiableAt_const _)).pow 2
    refine DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.const_mul ?_ _
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (k, Sum.inl j)).comp
      (ContinuousLinearMap.fst ℝ (I → ℝ) (DIdx → ℝ))).differentiableAt
  let yBlk := (blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm (yMap d)
  let rhsBlk := (blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm
    (coordGrad (dkfAugSqLoss (opD d) z) (yMap d))
  let ψ := blockFlattenEquiv n_t (nx ⊕ (nx × nx)) (dkfAdjointSweep (opD d) x₀ P₀ z yBlk rhsBlk)
  have hjacX : partialJacX res (yMap d) d =
      blockFlattenMatrix n_t
        (Matrix.blockBidiag n_t (dkfAdjointSubdiagSeq (opD d) x₀ P₀ z yBlk)) := by
    rw [partialJacX_def]
    have hflat : blockFlattenEquiv n_t (nx ⊕ (nx × nx)) yBlk = yMap d :=
      (blockFlattenEquiv n_t (nx ⊕ (nx × nx))).apply_symm_apply (yMap d)
    have hglob := coordJacobian_dkfAugGlobalResidual (opD d) x₀ P₀ z yBlk hS
    rwa [hflat] at hglob
  have hψ : (partialJacX res (yMap d) d)ᵀ *ᵥ ψ = partialGradX obj (yMap d) d := by
    rw [hjacX, blockFlattenMatrix_transpose_blockBidiag_mulVec_eq_iff, partialGradX_def]
    dsimp only [ψ]
    rw [dkfAdjointSweep_def]
  have hgrad := coordGrad_dkfReduced_of_adjoint hres_ev hobj_diff hres_diff hy hψ
  have hU : partialGradU obj (yMap d) d = 0 := by
    rw [partialGradU_def]; exact coordGrad_const _ _
  simpa [hU, ψ, yBlk, rhsBlk, res] using hgrad

end ReducedAdjointSensitivity

end Papers.arxiv_2509_07474
