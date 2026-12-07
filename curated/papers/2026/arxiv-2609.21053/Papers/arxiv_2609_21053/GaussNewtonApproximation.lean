module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Haas-Heger and Jur van den Berg,
   "Square Root Gauss-Newton iLQR", arXiv:2609.21053 (v1), https://arxiv.org/abs/2609.21053v1.
   Original paper copyright (c) 2026 Maximilian Haas-Heger and Jur van den Berg, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Local Gauss-Newton Approximations and Cost Quadratization for iLQR

Formalization of the local dynamics linearization, Gauss-Newton residual linearization,
augmented cost quadratization, exact gradient/value preservation, full-column-rank control
positivity, and second-order Hessian analysis from Sections 3.1 and 3.4 of Maximilian Haas-Heger
and Jur van den Berg, *Square Root Gauss-Newton iLQR* (`arXiv:2609.21053v1`).

State, control, and residual spaces are modeled on `EuclideanSpace ℝ (Fin d)`, and all Jacobians,
gradients, and Hessians are defined from genuine Fréchet derivatives (`fderiv ℝ`).

## Main declarations

- **Augmented perturbation vectors**:
  - `augStateVec`, `augControlStateVec` and their coordinate, linearity,
    and dot-product APIs (`augStateVec_castSucc`, `augStateVec_last`, `augControlStateVec_castAdd`,
    `augControlStateVec_natAdd`, etc.).
- **Euclidean Fréchet Jacobians, gradients, and Hessians**:
  - `euclidJacobian`, `toEuclideanLin_euclidJacobian`,
    `euclidJacobian_mulVec_ofLp`,
    `euclidJacobian_toEuclideanLin_add_const`, `euclidJacobian_comp`.
  - `partialJacobianX`, `partialJacobianU`,
    `fderiv_uncurry_eq_partialJacobian`.
  - `euclidGrad`, `inner_euclidGrad_left`,
    `ofLp_euclidGrad_dotProduct`, `partialGradX`,
    `partialGradU`, `fderiv_uncurry_eq_inner_partialGrad`.
  - `euclidHessian`, `isSymm_euclidHessian`.
- **Linearized dynamics and Gauss-Newton cost matrices**:
  - `augDynamicsMatrix`, `dynamicsLinearMatrix`,
    `augDynamicsMatrix_mulVec_augControlStateVec`,
    `isLittleO_dynamics_linearization`.
  - `augResidualMatrix`, `residualLinearMatrix`,
    `augTerminalResidualMatrix`, `terminalResidualLinearMatrix`,
    `augResidualMatrix_mulVec_augControlStateVec`,
    `augTerminalResidualMatrix_mulVec_augStateVec`.
  - `gaussNewtonCostMatrix`, `isSymm_gaussNewtonCostMatrix`,
    `posSemidef_gaussNewtonCostMatrix`.
- **Exactness, full-column-rank positivity, and second-order Hessian structure**:
  - `partialGradU_weightedLeastSquares`,
    `partialGradX_weightedLeastSquares`,
    `euclidGrad_weightedLeastSquares`,
    `gaussNewtonCostMatrix_residual_last_last`,
    `gaussNewtonCostMatrix_residual_castAdd_last`,
    `gaussNewtonCostMatrix_residual_natAdd_castSucc_last`,
    `hasFDerivAt_runningGaussNewtonModel`,
    `hasFDerivAt_terminalGaussNewtonModel`.
  - `posDef_transpose_mul_mul_iff_injective`,
    `injective_mulVec_iff_rank_eq`, `le_of_injective_mulVec`,
    `gaussNewtonCostMatrix_augResidualMatrix_submatrix_castAdd`.
  - `euclidHessian_weightedLeastSquares`,
    `euclidHessian_weightedLeastSquares_of_eq_zero`,
    `euclidHessian_weightedLeastSquares_of_hessian_eq_zero`,
    `euclidHessian_weightedLeastSquares_affine`,
    `parabolicResidual`, `not_posSemidef_parabolicSchurComplement`,
    `eq_false_transpose_mul_self_parabolicSchurComplement`.

## Source correspondence

- `source.tex` (`arXiv:2609.21053v1`):
  - Section 3.1 (`\label{sec:standard}`, lines 126–172):
    - Eq. `\eqref{eq:lindynamics}`: `augDynamicsMatrix`, `dynamicsLinearMatrix`,
      `augDynamicsMatrix_mulVec_augControlStateVec`, `isLittleO_dynamics_linearization`.
    - Eqs. `\eqref{eq:quadcost}`–`\eqref{eq:linresidual}`: `augStateVec`, `augControlStateVec`,
      `augResidualMatrix`, `residualLinearMatrix`, `augTerminalResidualMatrix`,
      `terminalResidualLinearMatrix`, `augResidualMatrix_mulVec_augControlStateVec`,
      `augTerminalResidualMatrix_mulVec_augStateVec`.
    - Eq. `\eqref{eq:cmatrix}`: `gaussNewtonCostMatrix`, `isSymm_gaussNewtonCostMatrix`,
      `posSemidef_gaussNewtonCostMatrix`, `posSemidef_gaussNewtonCostMatrix_of_posDef`.
  - Section 3.4 (`\label{sec:advantages}`, lines 254–273):
    - Point 2 (exact gradients and nominal value in $\mathbf{C}_t$ and $\mathbf{C}_\ell$):
      `partialGradU_weightedLeastSquares`, `partialGradX_weightedLeastSquares`,
      `euclidGrad_weightedLeastSquares`, `gaussNewtonCostMatrix_residual_last_last`,
      `gaussNewtonCostMatrix_residual_castAdd_last`,
      `gaussNewtonCostMatrix_residual_natAdd_castSucc_last`,
      `hasFDerivAt_runningGaussNewtonModel`, `hasFDerivAt_terminalGaussNewtonModel`.
    - Full-column-rank control positivity
      ($C_{\mathbf{uu}} \succ 0 \iff \mathrm{rank}(\nabla_{\mathbf{u}}\mathbf{r}_t) = m
      \implies k \ge m$, line 262):
      `posDef_transpose_mul_mul_iff_injective`, `injective_mulVec_iff_rank_eq`,
      `posDef_transpose_mul_mul_iff_rank_eq`, `le_of_injective_mulVec`,
      `gaussNewtonCostMatrix_augResidualMatrix_submatrix_castAdd`.
    - Eq. `\eqref{eq:secondorderc}` and indefinite Schur-complement obstruction (lines 265–272):
      `euclidHessian_weightedLeastSquares`, `euclidHessian_weightedLeastSquares_of_eq_zero`,
      `euclidHessian_weightedLeastSquares_of_hessian_eq_zero`,
      `euclidHessian_weightedLeastSquares_affine`, `parabolicResidual`,
      `not_posSemidef_parabolicSchurComplement`,
      `eq_false_transpose_mul_self_parabolicSchurComplement`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped Asymptotics ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2609_21053

/-! ### 1. Augmented State and Control-State Perturbation Vectors -/

section AugmentedVectors

variable {m n : ℕ}

/-- Augmented state perturbation vector `[δx; α] ∈ ℝ^{n + 1}`, placing `δx` in the first `n`
entries and the homogeneous scalar `α` in the final entry. -/
def augStateVec (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc δx.ofLp α

lemma augStateVec_def (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    augStateVec δx α = Fin.snoc δx.ofLp α := rfl

@[simp, grind =] theorem augStateVec_castSucc (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) (i : Fin n) :
    augStateVec δx α i.castSucc = δx.ofLp i := by simp [augStateVec]

@[simp, grind =] theorem augStateVec_last (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    augStateVec δx α (Fin.last n) = α := by simp [augStateVec]

@[simp, grind =] theorem augStateVec_zero (n : ℕ) :
    augStateVec (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

@[simp, grind =] theorem augStateVec_smul (c : ℝ) (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    augStateVec (c • δx) (c * α) = c • augStateVec δx α := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

theorem augStateVec_add (δx₁ δx₂ : EuclideanSpace ℝ (Fin n)) (α₁ α₂ : ℝ) :
    augStateVec (δx₁ + δx₂) (α₁ + α₂) = augStateVec δx₁ α₁ + augStateVec δx₂ α₂ := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

theorem augStateVec_sub (δx₁ δx₂ : EuclideanSpace ℝ (Fin n)) (α₁ α₂ : ℝ) :
    augStateVec (δx₁ - δx₂) (α₁ - α₂) = augStateVec δx₁ α₁ - augStateVec δx₂ α₂ := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Dot product of `augStateVec δx α` with an `(n + 1)`-vector splits into state and homogeneous
parts. -/
theorem augStateVec_dotProduct (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) (v : Fin (n + 1) → ℝ) :
    augStateVec δx α ⬝ᵥ v = (δx.ofLp ⬝ᵥ fun i ↦ v i.castSucc) + α * v (Fin.last n) := by
  simp [dotProduct, Fin.sum_univ_castSucc]

/-- Augmented control-state perturbation vector `[δu; δx; α] ∈ ℝ^{m + (n + 1)}`, placing control
`δu` first, state `δx` second, and homogeneous scalar `α` last. -/
def augControlStateVec (δu : EuclideanSpace ℝ (Fin m)) (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Fin (m + (n + 1)) → ℝ :=
  Fin.append δu.ofLp (augStateVec δx α)

lemma augControlStateVec_def (δu : EuclideanSpace ℝ (Fin m)) (δx : EuclideanSpace ℝ (Fin n))
    (α : ℝ) : augControlStateVec δu δx α = Fin.append δu.ofLp (augStateVec δx α) := rfl

@[simp, grind =] theorem augControlStateVec_castAdd (δu : EuclideanSpace ℝ (Fin m))
    (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) (i : Fin m) :
    augControlStateVec δu δx α (Fin.castAdd (n + 1) i) = δu.ofLp i :=
  Fin.append_left δu.ofLp (augStateVec δx α) i

@[simp, grind =] theorem augControlStateVec_natAdd (δu : EuclideanSpace ℝ (Fin m))
    (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) (j : Fin (n + 1)) :
    augControlStateVec δu δx α (Fin.natAdd m j) = augStateVec δx α j :=
  Fin.append_right δu.ofLp (augStateVec δx α) j

@[simp, grind =] theorem augControlStateVec_last (δu : EuclideanSpace ℝ (Fin m))
    (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    augControlStateVec δu δx α (Fin.last (m + n)) = α := by
  rw [← Fin.natAdd_last, augControlStateVec_natAdd, augStateVec_last]

@[simp, grind =] theorem augControlStateVec_zero (m n : ℕ) :
    augControlStateVec (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  ext c; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) c <;> simp

@[simp, grind =] theorem augControlStateVec_smul (c : ℝ) (δu : EuclideanSpace ℝ (Fin m))
    (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    augControlStateVec (c • δu) (c • δx) (c * α) = c • augControlStateVec δu δx α := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

theorem augControlStateVec_add (δu₁ δu₂ : EuclideanSpace ℝ (Fin m))
    (δx₁ δx₂ : EuclideanSpace ℝ (Fin n)) (α₁ α₂ : ℝ) :
    augControlStateVec (δu₁ + δu₂) (δx₁ + δx₂) (α₁ + α₂) =
      augControlStateVec δu₁ δx₁ α₁ + augControlStateVec δu₂ δx₂ α₂ := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [augStateVec_add]

theorem augControlStateVec_sub (δu₁ δu₂ : EuclideanSpace ℝ (Fin m))
    (δx₁ δx₂ : EuclideanSpace ℝ (Fin n)) (α₁ α₂ : ℝ) :
    augControlStateVec (δu₁ - δu₂) (δx₁ - δx₂) (α₁ - α₂) =
      augControlStateVec δu₁ δx₁ α₁ - augControlStateVec δu₂ δx₂ α₂ := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [augStateVec_sub]

/-- Dot product of `augControlStateVec δu δx α` with an `(m + (n + 1))`-vector splits into control
and augmented-state parts. -/
theorem augControlStateVec_dotProduct (δu : EuclideanSpace ℝ (Fin m))
    (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) (w : Fin (m + (n + 1)) → ℝ) :
    augControlStateVec δu δx α ⬝ᵥ w =
      (δu.ofLp ⬝ᵥ fun i ↦ w (Fin.castAdd (n + 1) i)) +
        (augStateVec δx α ⬝ᵥ fun j ↦ w (Fin.natAdd m j)) := by
  simp [dotProduct, Fin.sum_univ_add]

end AugmentedVectors

/-! ### 2. Fréchet Jacobians, Gradients, and Hessians on `EuclideanSpace ℝ (Fin d)` -/

section EuclideanCalculus

variable {d n m k l : ℕ}

private abbrev euclidCoordCLM (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) i

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ j : Fin d, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [Pi.single_apply]

private lemma hasFDerivAt_fst_uncurry {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {h : E → F → G} {x : E} {u : F}
    (hh : DifferentiableAt ℝ (Function.uncurry h) (x, u)) :
    HasFDerivAt (fun x' ↦ h x' u)
      ((fderiv ℝ (Function.uncurry h) (x, u)).comp (ContinuousLinearMap.inl ℝ E F)) x := by
  have hinl : HasFDerivAt (fun x' ↦ (x', u)) (ContinuousLinearMap.inl ℝ E F) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)
  exact hh.hasFDerivAt.comp x hinl

private lemma hasFDerivAt_snd_uncurry {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {h : E → F → G} {x : E} {u : F}
    (hh : DifferentiableAt ℝ (Function.uncurry h) (x, u)) :
    HasFDerivAt (fun u' ↦ h x u')
      ((fderiv ℝ (Function.uncurry h) (x, u)).comp (ContinuousLinearMap.inr ℝ E F)) u := by
  have hinr : HasFDerivAt (fun u' ↦ (x, u')) (ContinuousLinearMap.inr ℝ E F) u :=
    (hasFDerivAt_const x u).prodMk (hasFDerivAt_id u)
  exact hh.hasFDerivAt.comp u hinr

/-- Matrix of `fderiv ℝ g z` in the standard orthonormal bases of `EuclideanSpace ℝ (Fin d)` and
`EuclideanSpace ℝ (Fin k)`. Defaults to `0` when `g` is not differentiable at `z`. -/
noncomputable def euclidJacobian (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin d)) : Matrix (Fin k) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ g z (EuclideanSpace.single j 1)).ofLp i

lemma euclidJacobian_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin d)) :
    euclidJacobian g z =
      Matrix.of fun i j ↦ (fderiv ℝ g z (EuclideanSpace.single j 1)).ofLp i := rfl

@[simp, grind =] theorem euclidJacobian_apply
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin d)) (i : Fin k) (j : Fin d) :
    euclidJacobian g z i j = (fderiv ℝ g z (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Totalized-value guard: `euclidJacobian g z` vanishes when `g` is not differentiable at `z`. -/
theorem euclidJacobian_eq_zero_of_not_differentiableAt
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} {z : EuclideanSpace ℝ (Fin d)}
    (hg : ¬ DifferentiableAt ℝ g z) : euclidJacobian g z = 0 := by
  ext i j; simp [fderiv_zero_of_not_differentiableAt hg]

/-- Multiplying `euclidJacobian g z` by `δz.ofLp` computes `(fderiv ℝ g z δz).ofLp`. -/
theorem euclidJacobian_mulVec_ofLp (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (z δz : EuclideanSpace ℝ (Fin d)) :
    euclidJacobian g z *ᵥ δz.ofLp = (fderiv ℝ g z δz).ofLp := by
  ext i
  conv_rhs => rw [euclideanSpace_eq_sum_single δz]
  rw [map_sum]; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Applying `(euclidJacobian g z).toEuclideanLin` to `δz` equals `fderiv ℝ g z δz`. -/
@[simp] theorem toEuclideanLin_euclidJacobian
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) (z δz : EuclideanSpace ℝ (Fin d)) :
    (euclidJacobian g z).toEuclideanLin δz = fderiv ℝ g z δz := by
  ext i; exact congr_fun (euclidJacobian_mulVec_ofLp g z δz) i

@[simp] theorem euclidJacobian_const (c : EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin d)) :
    euclidJacobian (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) z = 0 := by ext i j; simp

@[simp] theorem euclidJacobian_id (z : EuclideanSpace ℝ (Fin d)) :
    euclidJacobian (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) z = 1 := by
  ext i j; simp [Matrix.one_apply]

/-- The Euclidean Jacobian of an affine map `z ↦ A.toEuclideanLin z + c` is `A` everywhere. -/
@[simp] theorem euclidJacobian_toEuclideanLin_add_const (A : Matrix (Fin k) (Fin d) ℝ)
    (c : EuclideanSpace ℝ (Fin k)) (z : EuclideanSpace ℝ (Fin d)) :
    euclidJacobian (fun w ↦ A.toEuclideanLin w + c) z = A := by
  have haff : HasFDerivAt (fun w ↦ A.toEuclideanLin w + c)
      A.toEuclideanLin.toContinuousLinearMap z :=
    (A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt (x := z)).add_const c
  ext i j; rw [euclidJacobian_apply, haff.fderiv]; simp [Matrix.toLpLin_apply]

/-- The Euclidean Jacobian of the linear map `z ↦ A.toEuclideanLin z` is `A` everywhere. -/
@[simp] theorem euclidJacobian_toEuclideanLin (A : Matrix (Fin k) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    euclidJacobian (fun w ↦ A.toEuclideanLin w) z = A := by
  simpa using euclidJacobian_toEuclideanLin_add_const A 0 z

/-- Local congruence invariance of `euclidJacobian`. -/
theorem euclidJacobian_congr {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {z : EuclideanSpace ℝ (Fin d)} (h : g₁ =ᶠ[𝓝 z] g₂) :
    euclidJacobian g₁ z = euclidJacobian g₂ z := by
  ext i j; rw [euclidJacobian_apply, euclidJacobian_apply, h.fderiv_eq]

/-- Additivity of `euclidJacobian` for differentiable maps. -/
theorem euclidJacobian_add {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {z : EuclideanSpace ℝ (Fin d)}
    (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ z) :
    euclidJacobian (fun w ↦ g₁ w + g₂ w) z = euclidJacobian g₁ z + euclidJacobian g₂ z := by
  ext i j; rw [euclidJacobian_apply, (hg₁.hasFDerivAt.fun_add hg₂.hasFDerivAt).fderiv]; simp

/-- Subtraction rule for `euclidJacobian` on differentiable maps. -/
theorem euclidJacobian_sub {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {z : EuclideanSpace ℝ (Fin d)}
    (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ z) :
    euclidJacobian (fun w ↦ g₁ w - g₂ w) z = euclidJacobian g₁ z - euclidJacobian g₂ z := by
  ext i j; rw [euclidJacobian_apply, (hg₁.hasFDerivAt.fun_sub hg₂.hasFDerivAt).fderiv]; simp

/-- Matrix chain rule for `euclidJacobian` under composition `h ∘ g`. -/
theorem euclidJacobian_comp {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l)} {z : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h (g z)) :
    euclidJacobian (h ∘ g) z = euclidJacobian h (g z) * euclidJacobian g z := by
  apply Matrix.toEuclideanLin.injective
  ext δz i
  rw [toEuclideanLin_euclidJacobian, fderiv_comp z hh hg, ContinuousLinearMap.comp_apply,
    Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2), LinearMap.comp_apply,
    toEuclideanLin_euclidJacobian, toEuclideanLin_euclidJacobian]

/-- Lambda-form matrix chain rule for `euclidJacobian` on `fun w ↦ h (g w)`. -/
theorem euclidJacobian_fun_comp {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l)} {z : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h (g z)) :
    euclidJacobian (fun w ↦ h (g w)) z = euclidJacobian h (g z) * euclidJacobian g z :=
  euclidJacobian_comp hg hh

/-- First-order Taylor approximation remainder for `euclidJacobian`. -/
theorem isLittleO_euclidJacobian {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {z : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g z) :
    (fun w ↦ g w - g z - (euclidJacobian g z).toEuclideanLin (w - z)) =o[𝓝 z] (fun w ↦ w - z) := by
  simpa only [toEuclideanLin_euclidJacobian] using hg.hasFDerivAt.isLittleO

/-- State partial Jacobian `∇_x h(x, u) ∈ ℝ^{k × n}` of a bivariate Euclidean map. -/
noncomputable def partialJacobianX
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : Matrix (Fin k) (Fin n) ℝ :=
  euclidJacobian (fun x' ↦ h x' u) x

lemma partialJacobianX_def
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    partialJacobianX h x u = euclidJacobian (fun x' ↦ h x' u) x := rfl

@[simp, grind =] theorem partialJacobianX_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin k) (j : Fin n) :
    partialJacobianX h x u i j =
      (fderiv ℝ (fun x' ↦ h x' u) x (EuclideanSpace.single j 1)).ofLp i := rfl

@[simp] theorem toEuclideanLin_partialJacobianX
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x δx : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (partialJacobianX h x u).toEuclideanLin δx = fderiv ℝ (fun x' ↦ h x' u) x δx :=
  toEuclideanLin_euclidJacobian (fun x' ↦ h x' u) x δx

theorem partialJacobianX_mulVec_ofLp
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x δx : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    partialJacobianX h x u *ᵥ δx.ofLp = (fderiv ℝ (fun x' ↦ h x' u) x δx).ofLp :=
  euclidJacobian_mulVec_ofLp (fun x' ↦ h x' u) x δx

/-- Control partial Jacobian `∇_u h(x, u) ∈ ℝ^{k × m}` of a bivariate Euclidean map. -/
noncomputable def partialJacobianU
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : Matrix (Fin k) (Fin m) ℝ :=
  euclidJacobian (fun u' ↦ h x u') u

lemma partialJacobianU_def
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    partialJacobianU h x u = euclidJacobian (fun u' ↦ h x u') u := rfl

@[simp, grind =] theorem partialJacobianU_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin k) (j : Fin m) :
    partialJacobianU h x u i j =
      (fderiv ℝ (fun u' ↦ h x u') u (EuclideanSpace.single j 1)).ofLp i := rfl

@[simp] theorem toEuclideanLin_partialJacobianU
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u δu : EuclideanSpace ℝ (Fin m)) :
    (partialJacobianU h x u).toEuclideanLin δu = fderiv ℝ (fun u' ↦ h x u') u δu :=
  toEuclideanLin_euclidJacobian (fun u' ↦ h x u') u δu

theorem partialJacobianU_mulVec_ofLp
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u δu : EuclideanSpace ℝ (Fin m)) :
    partialJacobianU h x u *ᵥ δu.ofLp = (fderiv ℝ (fun u' ↦ h x u') u δu).ofLp :=
  euclidJacobian_mulVec_ofLp (fun u' ↦ h x u') u δu

/-- First-argument slice differentiability from joint differentiability of `Function.uncurry h`. -/
theorem differentiableAt_fst_of_uncurry {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {h : E → F → G} {x : E} {u : F}
    (hh : DifferentiableAt ℝ (Function.uncurry h) (x, u)) :
    DifferentiableAt ℝ (fun x' ↦ h x' u) x :=
  (hasFDerivAt_fst_uncurry hh).differentiableAt

/-- Second-argument slice differentiability from joint differentiability of `Function.uncurry h`. -/
theorem differentiableAt_snd_of_uncurry {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {h : E → F → G} {x : E} {u : F}
    (hh : DifferentiableAt ℝ (Function.uncurry h) (x, u)) :
    DifferentiableAt ℝ (fun u' ↦ h x u') u :=
  (hasFDerivAt_snd_uncurry hh).differentiableAt

/-- Decomposition of the joint Fréchet derivative of `Function.uncurry h` into state and control
partial Jacobians. -/
theorem fderiv_uncurry_eq_partialJacobian
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hh : DifferentiableAt ℝ (Function.uncurry h) (x, u))
    (δx : EuclideanSpace ℝ (Fin n)) (δu : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (Function.uncurry h) (x, u) (δx, δu) =
      (partialJacobianX h x u).toEuclideanLin δx +
        (partialJacobianU h x u).toEuclideanLin δu := by
  have hsplit : (δx, δu) = (δx, 0) + (0, δu) := by simp
  rw [toEuclideanLin_partialJacobianX, toEuclideanLin_partialJacobianU,
    (hasFDerivAt_fst_uncurry hh).fderiv, (hasFDerivAt_snd_uncurry hh).fderiv]
  conv_lhs => rw [hsplit]
  rw [map_add]; rfl

/-- Scalar Euclidean gradient `∇φ(z) ∈ EuclideanSpace ℝ (Fin d)` of `φ`, with `i`-th coordinate
`fderiv ℝ φ z (EuclideanSpace.single i 1)`. Defaults to `0` when `φ` is not differentiable at
`z`. -/
noncomputable def euclidGrad (φ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ fderiv ℝ φ z (EuclideanSpace.single i 1)

lemma euclidGrad_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    euclidGrad φ z = WithLp.toLp 2 fun i ↦ fderiv ℝ φ z (EuclideanSpace.single i 1) := rfl

@[simp, grind =] theorem ofLp_euclidGrad_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (euclidGrad φ z).ofLp i = fderiv ℝ φ z (EuclideanSpace.single i 1) := rfl

/-- Totalized-value guard: `euclidGrad φ z` vanishes when `φ` is not differentiable at `z`. -/
theorem euclidGrad_eq_zero_of_not_differentiableAt {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hφ : ¬ DifferentiableAt ℝ φ z) : euclidGrad φ z = 0 := by
  ext i; simp [fderiv_zero_of_not_differentiableAt hφ]

/-- Coordinate dot product `(euclidGrad φ z).ofLp ⬝ᵥ v.ofLp` equals `fderiv ℝ φ z v`. -/
@[simp, grind =] theorem ofLp_euclidGrad_dotProduct (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z v : EuclideanSpace ℝ (Fin d)) :
    (euclidGrad φ z).ofLp ⬝ᵥ v.ofLp = fderiv ℝ φ z v := by
  conv_rhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum]; simp [dotProduct, mul_comm]

@[simp, grind =] theorem dotProduct_ofLp_euclidGrad (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ (euclidGrad φ z).ofLp = fderiv ℝ φ z v := by
  rw [dotProduct_comm, ofLp_euclidGrad_dotProduct]

/-- Riesz representation identity `⟪euclidGrad φ z, v⟫_ℝ = fderiv ℝ φ z v`. -/
@[simp] theorem inner_euclidGrad_left (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z v : EuclideanSpace ℝ (Fin d)) : ⟪euclidGrad φ z, v⟫_ℝ = fderiv ℝ φ z v := by
  rw [PiLp.inner_apply]; simpa [dotProduct, mul_comm] using ofLp_euclidGrad_dotProduct φ z v

@[simp] theorem inner_euclidGrad_right (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z v : EuclideanSpace ℝ (Fin d)) : ⟪v, euclidGrad φ z⟫_ℝ = fderiv ℝ φ z v := by
  rw [real_inner_comm, inner_euclidGrad_left]

/-- State partial gradient `∇_x φ(x, u) ∈ EuclideanSpace ℝ (Fin n)` of a bivariate scalar map. -/
noncomputable def partialGradX (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  euclidGrad (fun x' ↦ φ x' u) x

lemma partialGradX_def (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    partialGradX φ x u = euclidGrad (fun x' ↦ φ x' u) x := rfl

@[simp, grind =] theorem ofLp_partialGradX_apply
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (partialGradX φ x u).ofLp i = fderiv ℝ (fun x' ↦ φ x' u) x (EuclideanSpace.single i 1) := rfl

@[simp, grind =] theorem ofLp_partialGradX_dotProduct
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x δx : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (partialGradX φ x u).ofLp ⬝ᵥ δx.ofLp = fderiv ℝ (fun x' ↦ φ x' u) x δx :=
  ofLp_euclidGrad_dotProduct (fun x' ↦ φ x' u) x δx

@[simp] theorem inner_partialGradX_left
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x δx : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪partialGradX φ x u, δx⟫_ℝ = fderiv ℝ (fun x' ↦ φ x' u) x δx :=
  inner_euclidGrad_left (fun x' ↦ φ x' u) x δx

/-- Control partial gradient `∇_u φ(x, u) ∈ EuclideanSpace ℝ (Fin m)` of a bivariate scalar map. -/
noncomputable def partialGradU (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  euclidGrad (fun u' ↦ φ x u') u

lemma partialGradU_def (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    partialGradU φ x u = euclidGrad (fun u' ↦ φ x u') u := rfl

@[simp, grind =] theorem ofLp_partialGradU_apply
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (partialGradU φ x u).ofLp j = fderiv ℝ (fun u' ↦ φ x u') u (EuclideanSpace.single j 1) := rfl

@[simp, grind =] theorem ofLp_partialGradU_dotProduct
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u δu : EuclideanSpace ℝ (Fin m)) :
    (partialGradU φ x u).ofLp ⬝ᵥ δu.ofLp = fderiv ℝ (fun u' ↦ φ x u') u δu :=
  ofLp_euclidGrad_dotProduct (fun u' ↦ φ x u') u δu

@[simp] theorem inner_partialGradU_left
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u δu : EuclideanSpace ℝ (Fin m)) :
    ⟪partialGradU φ x u, δu⟫_ℝ = fderiv ℝ (fun u' ↦ φ x u') u δu :=
  inner_euclidGrad_left (fun u' ↦ φ x u') u δu

/-- Decomposition of the joint scalar Fréchet derivative of `Function.uncurry φ` into inner
products with `partialGradX` and `partialGradU`. -/
theorem fderiv_uncurry_eq_inner_partialGrad
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (x, u))
    (δx : EuclideanSpace ℝ (Fin n)) (δu : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (Function.uncurry φ) (x, u) (δx, δu) =
      ⟪partialGradX φ x u, δx⟫_ℝ + ⟪partialGradU φ x u, δu⟫_ℝ := by
  have hsplit : (δx, δu) = (δx, 0) + (0, δu) := by simp
  rw [inner_partialGradX_left, inner_partialGradU_left,
    (hasFDerivAt_fst_uncurry hφ).fderiv, (hasFDerivAt_snd_uncurry hφ).fderiv]
  conv_lhs => rw [hsplit]
  rw [map_add]; rfl

/-- Scalar Euclidean Hessian matrix `∇²_{zz} φ(z) ∈ ℝ^{d × d}`, whose `(i, j)`-entry is the
directional derivative along basis vector `i` of `w ↦ fderiv ℝ φ w (EuclideanSpace.single j 1)`. -/
noncomputable def euclidHessian (φ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun w ↦ fderiv ℝ φ w (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1)

lemma euclidHessian_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    euclidHessian φ z = Matrix.of fun i j ↦
      fderiv ℝ (fun w ↦ fderiv ℝ φ w (EuclideanSpace.single j 1)) z
        (EuclideanSpace.single i 1) := rfl

@[simp, grind =] theorem euclidHessian_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    euclidHessian φ z i j =
      fderiv ℝ (fun w ↦ fderiv ℝ φ w (EuclideanSpace.single j 1)) z
        (EuclideanSpace.single i 1) := rfl

@[simp] theorem euclidHessian_const (c : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    euclidHessian (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) z = 0 := by ext i j; simp

/-- The Euclidean Hessian of an affine scalar function `w ↦ L w + c` vanishes everywhere. -/
@[simp] theorem euclidHessian_affine_eq_zero (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : euclidHessian (fun w ↦ L w + c) z = 0 := by
  have hderiv : ∀ w, fderiv ℝ (fun y ↦ L y + c) w = L := fun w ↦
    (L.hasFDerivAt.add_const c).fderiv
  ext i j; simp [hderiv]

private lemma euclidHessian_apply_eq_second_fderiv {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hfd : DifferentiableAt ℝ (fderiv ℝ φ) z) (i j : Fin d) :
    euclidHessian φ z i j =
      fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let evalJ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))
  have hcomp : HasFDerivAt (fun w ↦ fderiv ℝ φ w (EuclideanSpace.single j 1))
      (evalJ.comp (fderiv ℝ (fderiv ℝ φ) z)) z := evalJ.hasFDerivAt.comp z hfd.hasFDerivAt
  rw [euclidHessian_apply, hcomp.fderiv]; rfl

/-- Symmetry of the Euclidean Hessian matrix `euclidHessian φ z` for `C²` scalar functions. -/
theorem isSymm_euclidHessian {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (z : EuclideanSpace ℝ (Fin d)) : (euclidHessian φ z).IsSymm := by
  have hdf : Differentiable ℝ (fderiv ℝ φ) :=
    (contDiff_succ_iff_fderiv.mp hφ).2.2.differentiable one_ne_zero
  ext i j
  rw [Matrix.transpose_apply, euclidHessian_apply_eq_second_fderiv (hdf z) j i,
    euclidHessian_apply_eq_second_fderiv (hdf z) i j]
  exact second_derivative_symmetric (fun w ↦ (hφ.differentiable (by decide) w).hasFDerivAt)
    (hdf z).hasFDerivAt (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

end EuclideanCalculus

/-! ### 3. Linearized Dynamics and Gauss-Newton Residual/Cost Matrices -/

section LinearizedModels

variable {n m k : ℕ}

private lemma isLittleO_bivariate_linearization
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    (hh : DifferentiableAt ℝ (Function.uncurry h) (xStar, uStar)) :
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      h p.1 p.2 - h xStar uStar -
        ((partialJacobianU h xStar uStar).toEuclideanLin (p.2 - uStar) +
          (partialJacobianX h xStar uStar).toEuclideanLin (p.1 - xStar))) =o[𝓝 (xStar, uStar)]
      (fun p ↦ p - (xStar, uStar)) := by
  refine hh.hasFDerivAt.isLittleO.congr' (Eventually.of_forall fun p ↦ ?_) EventuallyEq.rfl
  dsimp only
  change h p.1 p.2 - h xStar uStar -
      fderiv ℝ (Function.uncurry h) (xStar, uStar) (p.1 - xStar, p.2 - uStar) = _
  rw [fderiv_uncurry_eq_partialJacobian hh (p.1 - xStar) (p.2 - uStar), add_comm]

/-- Augmented linearized dynamics matrix
`F = [[B, A, 0]; [0ᵀ, 0ᵀ, 1]] ∈ ℝ^{(n + 1) × (m + (n + 1))}`, placing control Jacobian `B` in the
first `m` columns, state Jacobian `A` in the next `n` columns, and `1` in the bottom-right entry. -/
def augDynamicsMatrix (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ :=
  Matrix.of fun r c ↦
    Fin.lastCases
      (Fin.addCases (fun _ ↦ 0) (Fin.lastCases 1 fun _ ↦ 0) c)
      (fun i ↦ Fin.addCases (fun j ↦ B i j) (Fin.lastCases 0 fun l ↦ A i l) c)
      r

lemma augDynamicsMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    augDynamicsMatrix A B = Matrix.of fun r c ↦
      Fin.lastCases
        (Fin.addCases (fun _ ↦ 0) (Fin.lastCases 1 fun _ ↦ 0) c)
        (fun i ↦ Fin.addCases (fun j ↦ B i j) (Fin.lastCases 0 fun l ↦ A i l) c)
        r := rfl

@[simp, grind =] theorem augDynamicsMatrix_castSucc_castAdd (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    augDynamicsMatrix A B i.castSucc (Fin.castAdd (n + 1) j) = B i j := by simp [augDynamicsMatrix]

@[simp, grind =] theorem augDynamicsMatrix_castSucc_natAdd_castSucc (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i l : Fin n) :
    augDynamicsMatrix A B i.castSucc (Fin.natAdd m l.castSucc) = A i l := by
  simp [augDynamicsMatrix]

@[simp, grind =] theorem augDynamicsMatrix_castSucc_last (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    augDynamicsMatrix A B i.castSucc (Fin.last (m + n)) = 0 := by
  rw [← Fin.natAdd_last]
  simp only [augDynamicsMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.addCases_right,
    Fin.lastCases_last]

theorem augDynamicsMatrix_castSucc_natAdd_last (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    augDynamicsMatrix A B i.castSucc (Fin.natAdd m (Fin.last n)) = 0 := by simp

@[simp, grind =] theorem augDynamicsMatrix_last_castAdd (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    augDynamicsMatrix A B (Fin.last n) (Fin.castAdd (n + 1) j) = 0 := by simp [augDynamicsMatrix]

@[simp, grind =] theorem augDynamicsMatrix_last_natAdd_castSucc (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (l : Fin n) :
    augDynamicsMatrix A B (Fin.last n) (Fin.natAdd m l.castSucc) = 0 := by simp [augDynamicsMatrix]

@[simp, grind =] theorem augDynamicsMatrix_last_last (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    augDynamicsMatrix A B (Fin.last n) (Fin.last (m + n)) = 1 := by
  rw [← Fin.natAdd_last]
  simp only [augDynamicsMatrix, Matrix.of_apply, Fin.lastCases_last, Fin.addCases_right]

theorem augDynamicsMatrix_last_natAdd_last (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    augDynamicsMatrix A B (Fin.last n) (Fin.natAdd m (Fin.last n)) = 1 := by simp

/-- Action of `augDynamicsMatrix A B` on an augmented control-state vector `[δu; δx; α]`. -/
@[simp, grind =] theorem augDynamicsMatrix_mulVec_augControlStateVec
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (δu : EuclideanSpace ℝ (Fin m)) (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    augDynamicsMatrix A B *ᵥ augControlStateVec δu δx α =
      augStateVec (B.toEuclideanLin δu + A.toEuclideanLin δx) α := by
  ext r
  refine Fin.lastCases ?_ (fun i ↦ ?_) r
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_castSucc]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_castSucc, Matrix.toLpLin_apply]

/-- Augmented dynamics Jacobian matrix `F_t = [[∇_u f_t, ∇_x f_t, 0]; [0ᵀ, 0ᵀ, 1]]` evaluated at
`(xStar, uStar)`. -/
noncomputable def dynamicsLinearMatrix
    (f_t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (uStar : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ :=
  augDynamicsMatrix (partialJacobianX f_t xStar uStar) (partialJacobianU f_t xStar uStar)

lemma dynamicsLinearMatrix_def
    (f_t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (uStar : EuclideanSpace ℝ (Fin m)) :
    dynamicsLinearMatrix f_t xStar uStar =
      augDynamicsMatrix (partialJacobianX f_t xStar uStar)
        (partialJacobianU f_t xStar uStar) := rfl

@[simp, grind =] theorem dynamicsLinearMatrix_mulVec_augControlStateVec
    (f_t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xStar δx : EuclideanSpace ℝ (Fin n)) (uStar δu : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    dynamicsLinearMatrix f_t xStar uStar *ᵥ augControlStateVec δu δx α =
      augStateVec
        (fderiv ℝ (fun u' ↦ f_t xStar u') uStar δu +
          fderiv ℝ (fun x' ↦ f_t x' uStar) xStar δx) α := by
  simp [dynamicsLinearMatrix_def]

/-- When `f_t` is jointly differentiable at `(xStar, uStar)`, `dynamicsLinearMatrix` evaluates the
joint Fréchet derivative on `(δx, δu)` in the top `n` coordinates. -/
theorem dynamicsLinearMatrix_mulVec_eq_fderiv
    {f_t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ (Function.uncurry f_t) (xStar, uStar))
    (δu : EuclideanSpace ℝ (Fin m)) (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    dynamicsLinearMatrix f_t xStar uStar *ᵥ augControlStateVec δu δx α =
      augStateVec (fderiv ℝ (Function.uncurry f_t) (xStar, uStar) (δx, δu)) α := by
  rw [dynamicsLinearMatrix_def, augDynamicsMatrix_mulVec_augControlStateVec,
    fderiv_uncurry_eq_partialJacobian hf,
    add_comm ((partialJacobianU f_t xStar uStar).toEuclideanLin δu)]

/-- First-order Taylor approximation of `f_t(x, u) - f_t(xStar, uStar)` around `(xStar, uStar)`. -/
theorem isLittleO_dynamics_linearization
    {f_t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ (Function.uncurry f_t) (xStar, uStar)) :
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      f_t p.1 p.2 - f_t xStar uStar -
        ((partialJacobianU f_t xStar uStar).toEuclideanLin (p.2 - uStar) +
          (partialJacobianX f_t xStar uStar).toEuclideanLin (p.1 - xStar))) =o[𝓝 (xStar, uStar)]
      (fun p ↦ p - (xStar, uStar)) :=
  isLittleO_bivariate_linearization hf

/-- Augmented-vector remainder identity `[f_t(x, u) - f_t(xStar, uStar); 1] - F_t [δu; δx; 1]`. -/
theorem augStateVec_sub_dynamicsLinearMatrix_mulVec
    (f_t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x xStar : EuclideanSpace ℝ (Fin n)) (u uStar : EuclideanSpace ℝ (Fin m)) :
    augStateVec (f_t x u - f_t xStar uStar) 1 -
        dynamicsLinearMatrix f_t xStar uStar *ᵥ
          augControlStateVec (u - uStar) (x - xStar) 1 =
      augStateVec
        (f_t x u - f_t xStar uStar -
          ((partialJacobianU f_t xStar uStar).toEuclideanLin (u - uStar) +
            (partialJacobianX f_t xStar uStar).toEuclideanLin (x - xStar))) 0 := by
  rw [dynamicsLinearMatrix_def, augDynamicsMatrix_mulVec_augControlStateVec, ← augStateVec_sub,
    sub_self]

/-- Augmented running-residual matrix `[Ju, Jx, r₀] ∈ ℝ^{k × (m + (n + 1))}`. -/
def augResidualMatrix {k m n : ℕ} (Ju : Matrix (Fin k) (Fin m) ℝ) (Jx : Matrix (Fin k) (Fin n) ℝ)
    (r₀ : Fin k → ℝ) : Matrix (Fin k) (Fin (m + (n + 1))) ℝ :=
  Matrix.of fun i c ↦ Fin.addCases (fun j ↦ Ju i j) (Fin.lastCases (r₀ i) fun l ↦ Jx i l) c

lemma augResidualMatrix_def (Ju : Matrix (Fin k) (Fin m) ℝ) (Jx : Matrix (Fin k) (Fin n) ℝ)
    (r₀ : Fin k → ℝ) : augResidualMatrix Ju Jx r₀ = Matrix.of fun i c ↦
      Fin.addCases (fun j ↦ Ju i j) (Fin.lastCases (r₀ i) fun l ↦ Jx i l) c := rfl

@[simp, grind =] theorem augResidualMatrix_castAdd (Ju : Matrix (Fin k) (Fin m) ℝ)
    (Jx : Matrix (Fin k) (Fin n) ℝ) (r₀ : Fin k → ℝ) (i : Fin k) (j : Fin m) :
    augResidualMatrix Ju Jx r₀ i (Fin.castAdd (n + 1) j) = Ju i j := by simp [augResidualMatrix]

@[simp, grind =] theorem augResidualMatrix_natAdd_castSucc (Ju : Matrix (Fin k) (Fin m) ℝ)
    (Jx : Matrix (Fin k) (Fin n) ℝ) (r₀ : Fin k → ℝ) (i : Fin k) (l : Fin n) :
    augResidualMatrix Ju Jx r₀ i (Fin.natAdd m l.castSucc) = Jx i l := by simp [augResidualMatrix]

@[simp, grind =] theorem augResidualMatrix_last (Ju : Matrix (Fin k) (Fin m) ℝ)
    (Jx : Matrix (Fin k) (Fin n) ℝ) (r₀ : Fin k → ℝ) (i : Fin k) :
    augResidualMatrix Ju Jx r₀ i (Fin.last (m + n)) = r₀ i := by
  rw [← Fin.natAdd_last]
  simp only [augResidualMatrix, Matrix.of_apply, Fin.addCases_right, Fin.lastCases_last]

theorem augResidualMatrix_natAdd_last (Ju : Matrix (Fin k) (Fin m) ℝ)
    (Jx : Matrix (Fin k) (Fin n) ℝ) (r₀ : Fin k → ℝ) (i : Fin k) :
    augResidualMatrix Ju Jx r₀ i (Fin.natAdd m (Fin.last n)) = r₀ i := by simp

/-- Action of `augResidualMatrix Ju Jx r₀` on `[δu; δx; α]` evaluates `Ju δu + Jx δx + α r₀`. -/
@[simp, grind =] theorem augResidualMatrix_mulVec_augControlStateVec
    (Ju : Matrix (Fin k) (Fin m) ℝ) (Jx : Matrix (Fin k) (Fin n) ℝ) (r₀ : Fin k → ℝ)
    (δu : EuclideanSpace ℝ (Fin m)) (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    augResidualMatrix Ju Jx r₀ *ᵥ augControlStateVec δu δx α =
      Ju *ᵥ δu.ofLp + Jx *ᵥ δx.ofLp + α • r₀ := by
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_castSucc, add_assoc,
    mul_comm]

/-- Linearized running-residual matrix `R_t = [∇_u r_t, ∇_x r_t, r_t] |_{(xStar, uStar)}`. -/
noncomputable def residualLinearMatrix
    (r_t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (xStar : EuclideanSpace ℝ (Fin n)) (uStar : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin k) (Fin (m + (n + 1))) ℝ :=
  augResidualMatrix (partialJacobianU r_t xStar uStar)
    (partialJacobianX r_t xStar uStar) (r_t xStar uStar).ofLp

lemma residualLinearMatrix_def
    (r_t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (xStar : EuclideanSpace ℝ (Fin n)) (uStar : EuclideanSpace ℝ (Fin m)) :
    residualLinearMatrix r_t xStar uStar =
      augResidualMatrix (partialJacobianU r_t xStar uStar)
        (partialJacobianX r_t xStar uStar) (r_t xStar uStar).ofLp := rfl

@[simp, grind =] theorem residualLinearMatrix_mulVec_augControlStateVec
    (r_t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (xStar δx : EuclideanSpace ℝ (Fin n)) (uStar δu : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    residualLinearMatrix r_t xStar uStar *ᵥ augControlStateVec δu δx α =
      partialJacobianU r_t xStar uStar *ᵥ δu.ofLp +
        partialJacobianX r_t xStar uStar *ᵥ δx.ofLp + α • (r_t xStar uStar).ofLp := by
  rw [residualLinearMatrix_def, augResidualMatrix_mulVec_augControlStateVec]

/-- First-order Taylor approximation of `r_t(x, u)` by `R_t [u - uStar; x - xStar; 1]`. -/
theorem isLittleO_residual_linearization
    {r_t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    (hr : DifferentiableAt ℝ (Function.uncurry r_t) (xStar, uStar)) :
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      r_t p.1 p.2 - WithLp.toLp 2 (residualLinearMatrix r_t xStar uStar *ᵥ
        augControlStateVec (p.2 - uStar) (p.1 - xStar) 1)) =o[𝓝 (xStar, uStar)]
      (fun p ↦ p - (xStar, uStar)) := by
  refine (isLittleO_bivariate_linearization hr).congr' (Eventually.of_forall fun p ↦ ?_)
    EventuallyEq.rfl
  dsimp only
  ext i
  rw [residualLinearMatrix_mulVec_augControlStateVec]
  simp [Matrix.toLpLin_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Augmented terminal-residual matrix `[Jx, r₀] ∈ ℝ^{k × (n + 1)}`. -/
def augTerminalResidualMatrix {k n : ℕ} (Jx : Matrix (Fin k) (Fin n) ℝ) (r₀ : Fin k → ℝ) :
    Matrix (Fin k) (Fin (n + 1)) ℝ :=
  Matrix.of fun i c ↦ Fin.lastCases (r₀ i) (fun l ↦ Jx i l) c

lemma augTerminalResidualMatrix_def (Jx : Matrix (Fin k) (Fin n) ℝ) (r₀ : Fin k → ℝ) :
    augTerminalResidualMatrix Jx r₀ =
      Matrix.of fun i c ↦ Fin.lastCases (r₀ i) (fun l ↦ Jx i l) c := rfl

@[simp, grind =] theorem augTerminalResidualMatrix_castSucc (Jx : Matrix (Fin k) (Fin n) ℝ)
    (r₀ : Fin k → ℝ) (i : Fin k) (l : Fin n) :
    augTerminalResidualMatrix Jx r₀ i l.castSucc = Jx i l := by simp [augTerminalResidualMatrix]

@[simp, grind =] theorem augTerminalResidualMatrix_last (Jx : Matrix (Fin k) (Fin n) ℝ)
    (r₀ : Fin k → ℝ) (i : Fin k) :
    augTerminalResidualMatrix Jx r₀ i (Fin.last n) = r₀ i := by simp [augTerminalResidualMatrix]

/-- Action of `augTerminalResidualMatrix Jx r₀` on `[δx; α]` evaluates `Jx δx + α r₀`. -/
@[simp, grind =] theorem augTerminalResidualMatrix_mulVec_augStateVec
    (Jx : Matrix (Fin k) (Fin n) ℝ) (r₀ : Fin k → ℝ)
    (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    augTerminalResidualMatrix Jx r₀ *ᵥ augStateVec δx α = Jx *ᵥ δx.ofLp + α • r₀ := by
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]

/-- Linearized terminal-residual matrix `R_ℓ = [∇_x r_ℓ, r_ℓ] |_{xStar}`. -/
noncomputable def terminalResidualLinearMatrix
    (r_ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (xStar : EuclideanSpace ℝ (Fin n)) : Matrix (Fin k) (Fin (n + 1)) ℝ :=
  augTerminalResidualMatrix (euclidJacobian r_ℓ xStar) (r_ℓ xStar).ofLp

lemma terminalResidualLinearMatrix_def
    (r_ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    terminalResidualLinearMatrix r_ℓ xStar =
      augTerminalResidualMatrix (euclidJacobian r_ℓ xStar) (r_ℓ xStar).ofLp := rfl

@[simp, grind =] theorem terminalResidualLinearMatrix_mulVec_augStateVec
    (r_ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (xStar δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    terminalResidualLinearMatrix r_ℓ xStar *ᵥ augStateVec δx α =
      euclidJacobian r_ℓ xStar *ᵥ δx.ofLp + α • (r_ℓ xStar).ofLp := by
  rw [terminalResidualLinearMatrix_def, augTerminalResidualMatrix_mulVec_augStateVec]

/-- First-order Taylor approximation of `r_ℓ(x)` by `R_ℓ [x - xStar; 1]`. -/
theorem isLittleO_terminalResidual_linearization
    {r_ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hr : DifferentiableAt ℝ r_ℓ xStar) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦
      r_ℓ x - WithLp.toLp 2 (terminalResidualLinearMatrix r_ℓ xStar *ᵥ
        augStateVec (x - xStar) 1)) =o[𝓝 xStar] (fun x ↦ x - xStar) := by
  refine (isLittleO_euclidJacobian hr).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  ext i
  rw [terminalResidualLinearMatrix_mulVec_augStateVec]
  simp [Matrix.toLpLin_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Gauss-Newton quadratized cost matrix `Rᵀ * W * R`, pulling back a residual weight matrix `W`
along a linearized residual matrix `R`. -/
def gaussNewtonCostMatrix {ι κ : Type*} [Fintype ι] (R : Matrix ι κ ℝ) (W : Matrix ι ι ℝ) :
    Matrix κ κ ℝ := Rᵀ * W * R

lemma gaussNewtonCostMatrix_def {ι κ : Type*} [Fintype ι] (R : Matrix ι κ ℝ) (W : Matrix ι ι ℝ) :
    gaussNewtonCostMatrix R W = Rᵀ * W * R := rfl

/-- Evaluating the quadratic form of `gaussNewtonCostMatrix R W` on `v` equals the `W`-weighted
quadratic form on `R *ᵥ v`. -/
@[simp, grind =] theorem dotProduct_gaussNewtonCostMatrix_mulVec {ι κ : Type*}
    [Fintype ι] [Fintype κ] (R : Matrix ι κ ℝ) (W : Matrix ι ι ℝ) (v : κ → ℝ) :
    v ⬝ᵥ (gaussNewtonCostMatrix R W *ᵥ v) = (R *ᵥ v) ⬝ᵥ (W *ᵥ (R *ᵥ v)) := by
  rw [gaussNewtonCostMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]

/-- Symmetry of `gaussNewtonCostMatrix R W` whenever `W` is symmetric. -/
theorem isSymm_gaussNewtonCostMatrix {ι κ : Type*} [Fintype ι]
    (R : Matrix ι κ ℝ) {W : Matrix ι ι ℝ} (hW : W.IsSymm) :
    (gaussNewtonCostMatrix R W).IsSymm := by
  rw [Matrix.IsSymm, gaussNewtonCostMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hW.eq, Matrix.mul_assoc]

/-- Positive-semidefiniteness of `gaussNewtonCostMatrix R W` whenever `W` is
positive-semidefinite. -/
theorem posSemidef_gaussNewtonCostMatrix {ι κ : Type*} [Fintype ι] [Finite κ]
    (R : Matrix ι κ ℝ) {W : Matrix ι ι ℝ} (hW : W.PosSemidef) :
    (gaussNewtonCostMatrix R W).PosSemidef := by
  simpa [gaussNewtonCostMatrix_def] using hW.conjTranspose_mul_mul_same R

/-- Positive-semidefiniteness of `gaussNewtonCostMatrix R W` whenever `W` is positive-definite. -/
theorem posSemidef_gaussNewtonCostMatrix_of_posDef {ι κ : Type*} [Fintype ι] [Finite κ]
    (R : Matrix ι κ ℝ) {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    (gaussNewtonCostMatrix R W).PosSemidef :=
  posSemidef_gaussNewtonCostMatrix R hW.posSemidef

end LinearizedModels

/-! ### 4. Advantages of the Gauss-Newton Approach: Exactness, Positivity, and True Hessians -/

section GaussNewtonAdvantages

variable {d n m k : ℕ}

/-- Fréchet derivative of a weighted least-squares composition
`z ↦ (1 / 2) * ((g z).ofLp ⬝ᵥ (W *ᵥ (g z).ofLp))` on any real normed space `E` for symmetric `W`. -/
theorem hasFDerivAt_weightedLeastSquares_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → EuclideanSpace ℝ (Fin k)} {g' : E →L[ℝ] EuclideanSpace ℝ (Fin k)} {z₀ : E}
    {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.IsSymm) (hg : HasFDerivAt g g' z₀) :
    HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ((g z).ofLp ⬝ᵥ (W *ᵥ (g z).ofLp)))
      ((innerSL ℝ (WithLp.toLp 2 (W *ᵥ (g z₀).ofLp))).comp g') z₀ := by
  have hcoord : ∀ i : Fin k, HasFDerivAt (fun z ↦ (g z).ofLp i) ((euclidCoordCLM i).comp g') z₀ :=
    fun i ↦ (euclidCoordCLM i).hasFDerivAt.comp z₀ hg
  have hquad : HasFDerivAt
      (fun z ↦ ∑ i : Fin k, ∑ j : Fin k, W i j * ((g z).ofLp i * (g z).ofLp j))
      (∑ i : Fin k, ∑ j : Fin k, W i j •
        ((g z₀).ofLp i • ((euclidCoordCLM j).comp g') +
          (g z₀).ofLp j • ((euclidCoordCLM i).comp g'))) z₀ :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      ((hcoord i).fun_mul (hcoord j)).const_smul (W i j)
  have hrew : (fun z ↦ (1 / 2 : ℝ) * ((g z).ofLp ⬝ᵥ (W *ᵥ (g z).ofLp))) =
      fun z ↦ (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, W i j * ((g z).ofLp i * (g z).ofLp j) := by
    ext z; simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]
  rw [hrew]
  refine (hquad.const_smul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [_root_.smul_apply, _root_.sum_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, smul_eq_mul, coe_innerSL_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hsum1 : ∑ i : Fin k, ∑ j : Fin k, W i j * ((g z₀).ofLp i * (g' v).ofLp j) =
      ∑ j : Fin k, (g' v).ofLp j * (W *ᵥ (g z₀).ofLp) j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : W i j = W j i := by rw [← hW.apply i j]
    rw [hij]; ring
  have hsum2 : ∑ i : Fin k, ∑ j : Fin k, W i j * ((g z₀).ofLp j * (g' v).ofLp i) =
      ∑ i : Fin k, (g' v).ofLp i * (W *ᵥ (g z₀).ofLp) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum1, hsum2]; ring

/-- Euclidean gradient of a single-variable weighted least-squares cost
`c_ℓ(x) = (1 / 2) * r_ℓ(x)ᵀ W r_ℓ(x)` equals `(∇_x r_ℓ(xStar))ᵀ W r_ℓ(xStar)`. -/
theorem euclidGrad_weightedLeastSquares {r_ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {W : Matrix (Fin k) (Fin k) ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hW : W.IsSymm) (hr : DifferentiableAt ℝ r_ℓ xStar) :
    euclidGrad (fun x ↦ (1 / 2 : ℝ) * ((r_ℓ x).ofLp ⬝ᵥ (W *ᵥ (r_ℓ x).ofLp))) xStar =
      WithLp.toLp 2 ((euclidJacobian r_ℓ xStar)ᵀ *ᵥ (W *ᵥ (r_ℓ xStar).ofLp)) := by
  have hfd := hasFDerivAt_weightedLeastSquares_comp hW hr.hasFDerivAt
  ext i; rw [ofLp_euclidGrad_apply, hfd.fderiv]
  simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Joint Fréchet derivative of the running weighted least-squares cost
`c(x, u) = (1 / 2) * r(x, u)ᵀ W r(x, u)` at `(xStar, uStar)`. -/
theorem hasFDerivAt_uncurry_weightedLeastSquares
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {W : Matrix (Fin k) (Fin k) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    (hW : W.IsSymm) (hr : DifferentiableAt ℝ (Function.uncurry r) (xStar, uStar)) :
    HasFDerivAt
      (Function.uncurry fun x u ↦ (1 / 2 : ℝ) * ((r x u).ofLp ⬝ᵥ (W *ᵥ (r x u).ofLp)))
      ((innerSL ℝ (WithLp.toLp 2 (W *ᵥ (r xStar uStar).ofLp))).comp
        (fderiv ℝ (Function.uncurry r) (xStar, uStar)))
      (xStar, uStar) :=
  (hasFDerivAt_weightedLeastSquares_comp hW hr.hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun ⟨_, _⟩ ↦ rfl)

/-- Control partial gradient of `c(x, u) = (1 / 2) * r(x, u)ᵀ W r(x, u)` at `(xStar, uStar)`. -/
theorem partialGradU_weightedLeastSquares
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {W : Matrix (Fin k) (Fin k) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    (hW : W.IsSymm) (hr : DifferentiableAt ℝ (Function.uncurry r) (xStar, uStar)) :
    partialGradU (fun x u ↦ (1 / 2 : ℝ) * ((r x u).ofLp ⬝ᵥ (W *ᵥ (r x u).ofLp))) xStar uStar =
      WithLp.toLp 2 ((partialJacobianU r xStar uStar)ᵀ *ᵥ (W *ᵥ (r xStar uStar).ofLp)) :=
  euclidGrad_weightedLeastSquares hW (differentiableAt_snd_of_uncurry hr)

/-- State partial gradient of `c(x, u) = (1 / 2) * r(x, u)ᵀ W r(x, u)` at `(xStar, uStar)`. -/
theorem partialGradX_weightedLeastSquares
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {W : Matrix (Fin k) (Fin k) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    (hW : W.IsSymm) (hr : DifferentiableAt ℝ (Function.uncurry r) (xStar, uStar)) :
    partialGradX (fun x u ↦ (1 / 2 : ℝ) * ((r x u).ofLp ⬝ᵥ (W *ᵥ (r x u).ofLp))) xStar uStar =
      WithLp.toLp 2 ((partialJacobianX r xStar uStar)ᵀ *ᵥ (W *ᵥ (r xStar uStar).ofLp)) :=
  euclidGrad_weightedLeastSquares hW (differentiableAt_fst_of_uncurry hr)

/-- The bottom-right `(last, last)` entry of the Gauss-Newton running cost matrix `C_t` equals
twice the nominal running cost `2 * c(xStar, uStar)`. -/
theorem gaussNewtonCostMatrix_residual_last_last
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (W : Matrix (Fin k) (Fin k) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (uStar : EuclideanSpace ℝ (Fin m)) :
    gaussNewtonCostMatrix (residualLinearMatrix r xStar uStar) W
        (Fin.natAdd m (Fin.last n)) (Fin.natAdd m (Fin.last n)) =
      2 * ((1 / 2 : ℝ) * ((r xStar uStar).ofLp ⬝ᵥ (W *ᵥ (r xStar uStar).ofLp))) := by
  simp only [gaussNewtonCostMatrix_def, residualLinearMatrix_def, Matrix.mul_apply,
    Matrix.transpose_apply, augResidualMatrix_natAdd_last, dotProduct, Matrix.mulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]; ring_nf

/-- The `(u, last)` column slice of `C_t = R_tᵀ W R_t` equals `∇_u c(xStar, uStar)`. -/
theorem gaussNewtonCostMatrix_residual_castAdd_last
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {W : Matrix (Fin k) (Fin k) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    (hW : W.IsSymm) (hr : DifferentiableAt ℝ (Function.uncurry r) (xStar, uStar)) :
    (fun i : Fin m ↦
      gaussNewtonCostMatrix (residualLinearMatrix r xStar uStar) W
        (Fin.castAdd (n + 1) i) (Fin.natAdd m (Fin.last n))) =
      (partialGradU (fun x u ↦ (1 / 2 : ℝ) * ((r x u).ofLp ⬝ᵥ (W *ᵥ (r x u).ofLp)))
        xStar uStar).ofLp := by
  rw [partialGradU_weightedLeastSquares hW hr]; ext i
  simp only [gaussNewtonCostMatrix_def, residualLinearMatrix_def, Matrix.mul_apply,
    Matrix.transpose_apply, augResidualMatrix_castAdd, augResidualMatrix_natAdd_last,
    Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The `(x, last)` column slice of `C_t = R_tᵀ W R_t` equals `∇_x c(xStar, uStar)`. -/
theorem gaussNewtonCostMatrix_residual_natAdd_castSucc_last
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {W : Matrix (Fin k) (Fin k) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    (hW : W.IsSymm) (hr : DifferentiableAt ℝ (Function.uncurry r) (xStar, uStar)) :
    (fun i : Fin n ↦
      gaussNewtonCostMatrix (residualLinearMatrix r xStar uStar) W
        (Fin.natAdd m i.castSucc) (Fin.natAdd m (Fin.last n))) =
      (partialGradX (fun x u ↦ (1 / 2 : ℝ) * ((r x u).ofLp ⬝ᵥ (W *ᵥ (r x u).ofLp)))
        xStar uStar).ofLp := by
  rw [partialGradX_weightedLeastSquares hW hr]; ext i
  simp only [gaussNewtonCostMatrix_def, residualLinearMatrix_def, Matrix.mul_apply,
    Matrix.transpose_apply, augResidualMatrix_natAdd_castSucc, augResidualMatrix_natAdd_last,
    Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact first-order agreement: the Gauss-Newton running quadratic cost model around
`(xStar, uStar)` has the exact Fréchet derivative of `Function.uncurry c` at `(xStar, uStar)`. -/
theorem hasFDerivAt_runningGaussNewtonModel
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {W : Matrix (Fin k) (Fin k) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    (hW : W.IsSymm) (hr : DifferentiableAt ℝ (Function.uncurry r) (xStar, uStar)) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        (1 / 2 : ℝ) *
          (augControlStateVec (p.2 - uStar) (p.1 - xStar) 1 ⬝ᵥ
            (gaussNewtonCostMatrix (residualLinearMatrix r xStar uStar) W *ᵥ
              augControlStateVec (p.2 - uStar) (p.1 - xStar) 1)))
      (fderiv ℝ
        (Function.uncurry fun x u ↦ (1 / 2 : ℝ) * ((r x u).ofLp ⬝ᵥ (W *ᵥ (r x u).ofLp)))
        (xStar, uStar))
      (xStar, uStar) := by
  let Lx := (partialJacobianX r xStar uStar).toEuclideanLin.toContinuousLinearMap
  let Lu := (partialJacobianU r xStar uStar).toEuclideanLin.toContinuousLinearMap
  let L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    Lx.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) +
      Lu.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
  let rHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) :=
    fun p ↦ L (p - (xStar, uStar)) + r xStar uStar
  have hrHat_fd : HasFDerivAt rHat L (xStar, uStar) := by
    have hsub : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        p - (xStar, uStar)) (ContinuousLinearMap.id ℝ _) (xStar, uStar) := by
      simpa using (hasFDerivAt_id (xStar, uStar)).sub_const (xStar, uStar)
    simpa [rHat] using (L.hasFDerivAt.comp (xStar, uStar) hsub).add_const (r xStar uStar)
  have hL_eq : L = fderiv ℝ (Function.uncurry r) (xStar, uStar) :=
    ContinuousLinearMap.ext fun ⟨δx, δu⟩ ↦ (fderiv_uncurry_eq_partialJacobian hr δx δu).symm
  have hrHat0 : rHat (xStar, uStar) = r xStar uStar := by simp [rHat]
  have hmod : HasFDerivAt (fun p ↦ (1 / 2 : ℝ) * ((rHat p).ofLp ⬝ᵥ (W *ᵥ (rHat p).ofLp)))
      (fderiv ℝ
        (Function.uncurry fun x u ↦ (1 / 2 : ℝ) * ((r x u).ofLp ⬝ᵥ (W *ᵥ (r x u).ofLp)))
        (xStar, uStar)) (xStar, uStar) := by
    rw [(hasFDerivAt_uncurry_weightedLeastSquares hW hr).fderiv, ← hL_eq, ← hrHat0]
    exact hasFDerivAt_weightedLeastSquares_comp hW hrHat_fd
  refine hmod.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [dotProduct_gaussNewtonCostMatrix_mulVec]
  have hvec : residualLinearMatrix r xStar uStar *ᵥ
      augControlStateVec (p.2 - uStar) (p.1 - xStar) 1 = (rHat p).ofLp := by
    ext i; simp [rHat, L, Lx, Lu, Matrix.toLpLin_apply, add_comm]
  rw [hvec]

/-- The bottom-right `(last, last)` entry of the Gauss-Newton terminal cost matrix `C_ℓ` equals
twice the nominal terminal cost `2 * c_ℓ(xStar)`. -/
theorem gaussNewtonCostMatrix_terminalResidual_last_last
    (r_ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (W : Matrix (Fin k) (Fin k) ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    gaussNewtonCostMatrix (terminalResidualLinearMatrix r_ℓ xStar) W (Fin.last n) (Fin.last n) =
      2 * ((1 / 2 : ℝ) * ((r_ℓ xStar).ofLp ⬝ᵥ (W *ᵥ (r_ℓ xStar).ofLp))) := by
  simp only [gaussNewtonCostMatrix_def, terminalResidualLinearMatrix_def, Matrix.mul_apply,
    Matrix.transpose_apply, augTerminalResidualMatrix_last, dotProduct, Matrix.mulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]; ring_nf

/-- The `(x, last)` column slice of `C_ℓ = R_ℓᵀ W R_ℓ` equals `∇_x c_ℓ(xStar)`. -/
theorem gaussNewtonCostMatrix_terminalResidual_castSucc_last
    {r_ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {W : Matrix (Fin k) (Fin k) ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hW : W.IsSymm) (hr : DifferentiableAt ℝ r_ℓ xStar) :
    (fun i : Fin n ↦
      gaussNewtonCostMatrix (terminalResidualLinearMatrix r_ℓ xStar) W i.castSucc (Fin.last n)) =
      (euclidGrad (fun x ↦ (1 / 2 : ℝ) * ((r_ℓ x).ofLp ⬝ᵥ (W *ᵥ (r_ℓ x).ofLp))) xStar).ofLp := by
  rw [euclidGrad_weightedLeastSquares hW hr]; ext i
  simp only [gaussNewtonCostMatrix_def, terminalResidualLinearMatrix_def, Matrix.mul_apply,
    Matrix.transpose_apply, augTerminalResidualMatrix_castSucc, augTerminalResidualMatrix_last,
    Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact first-order agreement: the Gauss-Newton terminal quadratic cost model around `xStar` has
the exact Fréchet derivative of `c_ℓ` at `xStar`. -/
theorem hasFDerivAt_terminalGaussNewtonModel
    {r_ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {W : Matrix (Fin k) (Fin k) ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hW : W.IsSymm) (hr : DifferentiableAt ℝ r_ℓ xStar) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) *
          (augStateVec (x - xStar) 1 ⬝ᵥ
            (gaussNewtonCostMatrix (terminalResidualLinearMatrix r_ℓ xStar) W *ᵥ
              augStateVec (x - xStar) 1)))
      (fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * ((r_ℓ x).ofLp ⬝ᵥ (W *ᵥ (r_ℓ x).ofLp))) xStar)
      xStar := by
  let L := (euclidJacobian r_ℓ xStar).toEuclideanLin.toContinuousLinearMap
  let rHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) :=
    fun x ↦ L (x - xStar) + r_ℓ xStar
  have hrHat_fd : HasFDerivAt rHat L xStar := by
    simpa [rHat] using
      (L.hasFDerivAt.comp xStar ((hasFDerivAt_id xStar).sub_const xStar)).add_const (r_ℓ xStar)
  have hL_eq : L = fderiv ℝ r_ℓ xStar :=
    ContinuousLinearMap.ext fun δx ↦ toEuclideanLin_euclidJacobian r_ℓ xStar δx
  have hrHat0 : rHat xStar = r_ℓ xStar := by simp [rHat]
  have hmod : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ((rHat x).ofLp ⬝ᵥ (W *ᵥ (rHat x).ofLp)))
      (fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * ((r_ℓ x).ofLp ⬝ᵥ (W *ᵥ (r_ℓ x).ofLp))) xStar) xStar := by
    rw [(hasFDerivAt_weightedLeastSquares_comp hW hr.hasFDerivAt).fderiv, ← hL_eq, ← hrHat0]
    exact hasFDerivAt_weightedLeastSquares_comp hW hrHat_fd
  refine hmod.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [dotProduct_gaussNewtonCostMatrix_mulVec]
  have hvec : terminalResidualLinearMatrix r_ℓ xStar *ᵥ augStateVec (x - xStar) 1 =
      (rHat x).ofLp := by ext i; simp [rHat, L, Matrix.toLpLin_apply]
  rw [hvec]

/-- Top-left `Fin m × Fin m` control Hessian block `C_{uu}` of `gaussNewtonCostMatrix` on an
augmented residual matrix `[Ju, Jx, r₀]` equals `Juᵀ * W * Ju`. -/
@[simp, grind =] theorem gaussNewtonCostMatrix_augResidualMatrix_submatrix_castAdd
    (Ju : Matrix (Fin k) (Fin m) ℝ) (Jx : Matrix (Fin k) (Fin n) ℝ)
    (r₀ : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ) :
    (gaussNewtonCostMatrix (augResidualMatrix Ju Jx r₀) W).submatrix
      (Fin.castAdd (n + 1)) (Fin.castAdd (n + 1)) = Juᵀ * W * Ju := by
  ext i j; simp [gaussNewtonCostMatrix_def, Matrix.mul_apply]

/-- For `W ≻ 0`, `Juᵀ * W * Ju` is positive-definite if and only if `Ju.mulVec` is injective. -/
theorem posDef_transpose_mul_mul_iff_injective {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.PosDef)
    (Ju : Matrix (Fin k) (Fin m) ℝ) :
    (Juᵀ * W * Ju).PosDef ↔ Function.Injective Ju.mulVec := by
  refine ⟨fun hPD u₁ u₂ hu ↦ hPD.mulVec_injective ?_, fun hinj ↦ ?_⟩
  · simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hu]
  · simpa using hW.conjTranspose_mul_mul_same hinj

/-- Equivalence between injectivity of `Ju.mulVec` and full column rank `Ju.rank = m`. -/
theorem injective_mulVec_iff_rank_eq (Ju : Matrix (Fin k) (Fin m) ℝ) :
    Function.Injective Ju.mulVec ↔ Ju.rank = m := by
  have hdim := LinearMap.finrank_range_add_finrank_ker Ju.mulVecLin
  rw [Module.finrank_fin_fun ℝ] at hdim
  change Function.Injective Ju.mulVecLin ↔ Module.finrank ℝ (LinearMap.range Ju.mulVecLin) = m
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]; omega

/-- For `W ≻ 0`, `Juᵀ * W * Ju` is positive-definite if and only if `Ju.rank = m`. -/
theorem posDef_transpose_mul_mul_iff_rank_eq {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.PosDef)
    (Ju : Matrix (Fin k) (Fin m) ℝ) : (Juᵀ * W * Ju).PosDef ↔ Ju.rank = m :=
  (posDef_transpose_mul_mul_iff_injective hW Ju).trans (injective_mulVec_iff_rank_eq Ju)

/-- Injectivity of `Ju.mulVec` for `Ju : Matrix (Fin k) (Fin m) ℝ` requires `m ≤ k`. -/
theorem le_of_injective_mulVec {Ju : Matrix (Fin k) (Fin m) ℝ}
    (hJu : Function.Injective Ju.mulVec) : m ≤ k := by
  rw [← (injective_mulVec_iff_rank_eq Ju).mp hJu]; exact Ju.rank_le_height

/-- Positive-definiteness of `Juᵀ * W * Ju` requires `m ≤ k`. -/
theorem le_of_posDef_transpose_mul_mul {W : Matrix (Fin k) (Fin k) ℝ}
    {Ju : Matrix (Fin k) (Fin m) ℝ} (hPD : (Juᵀ * W * Ju).PosDef) : m ≤ k := by
  refine le_of_injective_mulVec (Ju := Ju) fun u₁ u₂ hu ↦ hPD.mulVec_injective ?_
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hu]

/-- Exact second-order Hessian decomposition for a weighted least-squares cost
`c(z) = (1 / 2) * r(z)ᵀ W r(z)`: the true Hessian equals `(∇_z r)ᵀ W (∇_z r)` plus
`∑ p, (W r)_p ∇²_{zz} r_p`. -/
theorem euclidHessian_weightedLeastSquares {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.IsSymm) (hr : ContDiff ℝ 2 r)
    (z : EuclideanSpace ℝ (Fin d)) :
    euclidHessian (fun w ↦ (1 / 2 : ℝ) * ((r w).ofLp ⬝ᵥ (W *ᵥ (r w).ofLp))) z =
      (euclidJacobian r z)ᵀ * W * euclidJacobian r z +
        ∑ p : Fin k, (W *ᵥ (r z).ofLp) p • euclidHessian (fun w ↦ (r w).ofLp p) z := by
  have hr_diff : Differentiable ℝ r := hr.differentiable (by decide)
  have hrp_c2 : ∀ p : Fin k, ContDiff ℝ 2 (fun w ↦ (r w).ofLp p) :=
    fun p ↦ (euclidCoordCLM p).contDiff.comp hr
  have hrp_dfd : ∀ p : Fin k, Differentiable ℝ (fderiv ℝ fun w ↦ (r w).ofLp p) :=
    fun p ↦ (contDiff_succ_iff_fderiv.mp (hrp_c2 p)).2.2.differentiable one_ne_zero
  ext i j
  have hfirst : ∀ w : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * ((r y).ofLp ⬝ᵥ (W *ᵥ (r y).ofLp))) w
        (EuclideanSpace.single j 1) =
        ∑ p : Fin k, (W *ᵥ (r w).ofLp) p *
          fderiv ℝ (fun y ↦ (r y).ofLp p) w (EuclideanSpace.single j 1) := by
    intro w
    rw [(hasFDerivAt_weightedLeastSquares_comp hW (hr_diff w).hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, coe_innerSL_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp : HasFDerivAt (fun y ↦ (r y).ofLp p) ((euclidCoordCLM p).comp (fderiv ℝ r w)) w :=
      (euclidCoordCLM p).hasFDerivAt.comp w (hr_diff w).hasFDerivAt
    rw [hp.fderiv, mul_comm]; rfl
  have hA : ∀ p : Fin k, HasFDerivAt (fun w ↦ (W *ᵥ (r w).ofLp) p)
      (∑ q : Fin k, W p q • ((euclidCoordCLM q).comp (fderiv ℝ r z))) z := by
    intro p
    have hp_eq : (fun w ↦ (W *ᵥ (r w).ofLp) p) = fun w ↦ ∑ q : Fin k, W p q * (r w).ofLp q := by
      ext w; simp [Matrix.mulVec, dotProduct]
    rw [hp_eq]
    exact HasFDerivAt.fun_sum fun q _ ↦
      ((euclidCoordCLM q).hasFDerivAt.comp z (hr_diff z).hasFDerivAt).const_smul (W p q)
  have hB : ∀ p : Fin k,
      HasFDerivAt (fun w ↦ fderiv ℝ (fun y ↦ (r y).ofLp p) w (EuclideanSpace.single j 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ fun y ↦ (r y).ofLp p) z)) z :=
    fun p ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp z
      (hrp_dfd p z).hasFDerivAt
  have hB_val : ∀ p : Fin k,
      fderiv ℝ (fun y ↦ (r y).ofLp p) z (EuclideanSpace.single j 1) = euclidJacobian r z p j := by
    intro p
    have hp : HasFDerivAt (fun y ↦ (r y).ofLp p) ((euclidCoordCLM p).comp (fderiv ℝ r z)) z :=
      (euclidCoordCLM p).hasFDerivAt.comp z (hr_diff z).hasFDerivAt
    rw [hp.fderiv]; rfl
  have hsum_fd := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ (hA p).fun_mul (hB p)
  rw [euclidHessian_apply, funext hfirst, hsum_fd.fderiv]
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, PiLp.proj_apply, smul_eq_mul, Finset.sum_add_distrib,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
  rw [add_comm]
  congr 1
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, hB_val]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hpq : W p q = W q p := by rw [← hW.apply p q]
    rw [hpq, euclidJacobian_apply, euclidJacobian_apply]; ring
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [euclidHessian_apply_eq_second_fderiv (hrp_dfd p z) i j]

/-- When `W *ᵥ (r z).ofLp = 0`, the Gauss-Newton Hessian equals the exact Hessian. -/
theorem euclidHessian_weightedLeastSquares_of_mulVec_eq_zero
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.IsSymm) (hr : ContDiff ℝ 2 r)
    {z : EuclideanSpace ℝ (Fin d)} (hz : W *ᵥ (r z).ofLp = 0) :
    euclidHessian (fun w ↦ (1 / 2 : ℝ) * ((r w).ofLp ⬝ᵥ (W *ᵥ (r w).ofLp))) z =
      (euclidJacobian r z)ᵀ * W * euclidJacobian r z := by
  rw [euclidHessian_weightedLeastSquares hW hr z, hz]; simp

/-- At any zero-residual point `r z = 0`, the Gauss-Newton Hessian equals the exact Hessian. -/
theorem euclidHessian_weightedLeastSquares_of_eq_zero
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.IsSymm) (hr : ContDiff ℝ 2 r)
    {z : EuclideanSpace ℝ (Fin d)} (hz : r z = 0) :
    euclidHessian (fun w ↦ (1 / 2 : ℝ) * ((r w).ofLp ⬝ᵥ (W *ᵥ (r w).ofLp))) z =
      (euclidJacobian r z)ᵀ * W * euclidJacobian r z :=
  euclidHessian_weightedLeastSquares_of_mulVec_eq_zero hW hr (by simp [hz])

/-- Whenever every residual component has zero Hessian at `z`, the Gauss-Newton Hessian equals the
exact Hessian regardless of residual magnitude. -/
theorem euclidHessian_weightedLeastSquares_of_hessian_eq_zero
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.IsSymm) (hr : ContDiff ℝ 2 r)
    {z : EuclideanSpace ℝ (Fin d)}
    (hlin : ∀ i : Fin k, euclidHessian (fun w ↦ (r w).ofLp i) z = 0) :
    euclidHessian (fun w ↦ (1 / 2 : ℝ) * ((r w).ofLp ⬝ᵥ (W *ᵥ (r w).ofLp))) z =
      (euclidJacobian r z)ᵀ * W * euclidJacobian r z := by
  rw [euclidHessian_weightedLeastSquares hW hr z]; simp [hlin]

/-- For an affine residual `r(w) = A w + b`, the Gauss-Newton Hessian `Aᵀ * W * A` is exact
everywhere. -/
theorem euclidHessian_weightedLeastSquares_affine (A : Matrix (Fin k) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin k)) {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.IsSymm)
    (z : EuclideanSpace ℝ (Fin d)) :
    euclidHessian
        (fun w ↦ (1 / 2 : ℝ) *
          ((A.toEuclideanLin w + b).ofLp ⬝ᵥ (W *ᵥ (A.toEuclideanLin w + b).ofLp))) z =
      Aᵀ * W * A := by
  have hr : ContDiff ℝ 2 (fun w ↦ A.toEuclideanLin w + b) :=
    A.toEuclideanLin.toContinuousLinearMap.contDiff.add contDiff_const
  rw [euclidHessian_weightedLeastSquares_of_hessian_eq_zero hW hr,
    euclidJacobian_toEuclideanLin_add_const]
  intro i
  exact euclidHessian_affine_eq_zero
    ((euclidCoordCLM i).comp A.toEuclideanLin.toContinuousLinearMap) (b.ofLp i) z

/-- Smooth scalar nonlinear residual `r([u, x]) = [u - x²]` on `EuclideanSpace ℝ (Fin 2)`
(`m = 1` control coordinate `0`, `n = 1` state coordinate `1`, `k = 1` residual coordinate `0`),
witnessing how nonzero residuals with negative curvature make the true-Hessian Riccati Schur
complement strictly negative even when `H_{uu} ≻ 0` and Levenberg-Marquardt regularization is
applied to `Q_{uu}`. -/
noncomputable def parabolicResidual (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  (z.ofLp 0 - z.ofLp 1 ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

lemma parabolicResidual_def (z : EuclideanSpace ℝ (Fin 2)) :
    parabolicResidual z = (z.ofLp 0 - z.ofLp 1 ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  rfl

@[simp, grind =] theorem ofLp_parabolicResidual_zero (z : EuclideanSpace ℝ (Fin 2)) :
    (parabolicResidual z).ofLp 0 = z.ofLp 0 - z.ofLp 1 ^ 2 := by simp [parabolicResidual]

/-- Smoothness (`C²`) of `parabolicResidual`. -/
theorem contDiff_parabolicResidual : ContDiff ℝ 2 parabolicResidual :=
  (((euclidCoordCLM (0 : Fin 2)).contDiff).sub
    (((euclidCoordCLM (1 : Fin 2)).contDiff).pow 2)).smul contDiff_const

/-- Evaluation point `zStar = [1, 0]` (`u = 1`, `x = 0`), where `r(zStar) = [1] > 0`. -/
noncomputable def parabolicNominalPoint : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

lemma parabolicNominalPoint_def :
    parabolicNominalPoint = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

private lemma hasFDerivAt_parabolicScalar (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0 - w.ofLp 1 ^ 2)
      (euclidCoordCLM (0 : Fin 2) - (2 * z.ofLp 1) • euclidCoordCLM (1 : Fin 2)) z := by
  have hp0 := (euclidCoordCLM (0 : Fin 2)).hasFDerivAt (x := z)
  have hp1 := (euclidCoordCLM (1 : Fin 2)).hasFDerivAt (x := z)
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1 ^ 2)
      ((2 * z.ofLp 1) • euclidCoordCLM (1 : Fin 2)) z := by
    simpa [sq, two_mul, add_smul] using hp1.fun_mul hp1
  exact hp0.sub hsq

/-- Jacobian of `parabolicResidual` at `parabolicNominalPoint` has full column rank on the control
channel (`∂r/∂u = 1`, `∂r/∂x = 0`). -/
theorem euclidJacobian_parabolicResidual_nominal :
    euclidJacobian parabolicResidual parabolicNominalPoint =
      Matrix.of fun _ j ↦ if j = 0 then 1 else 0 := by
  have hfd : HasFDerivAt parabolicResidual
      ((euclidCoordCLM (0 : Fin 2) -
        (2 * parabolicNominalPoint.ofLp 1) • euclidCoordCLM (1 : Fin 2)).smulRight
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) parabolicNominalPoint :=
    (hasFDerivAt_parabolicScalar parabolicNominalPoint).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  ext i j; fin_cases i
  rw [euclidJacobian_apply, hfd.fderiv]
  fin_cases j <;> simp [parabolicNominalPoint]

/-- Exact Hessian of `c(z) = (1 / 2) * ‖parabolicResidual z‖²` (`W = 1 ≻ 0`) at
`parabolicNominalPoint = [1, 0]` equals `diag(1, -2)`. -/
theorem euclidHessian_parabolicResidual_nominal :
    euclidHessian
        (fun z ↦ (1 / 2 : ℝ) *
          ((parabolicResidual z).ofLp ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
            (parabolicResidual z).ofLp)))
        parabolicNominalPoint =
      Matrix.diagonal ![1, -2] := by
  rw [euclidHessian_weightedLeastSquares Matrix.isSymm_one contDiff_parabolicResidual,
    euclidJacobian_parabolicResidual_nominal, Fin.sum_univ_one]
  have hderiv : ∀ w : EuclideanSpace ℝ (Fin 2), ∀ j : Fin 2,
      fderiv ℝ (fun y ↦ (parabolicResidual y).ofLp 0) w (EuclideanSpace.single j 1) =
        if j = 0 then 1 else -2 * w.ofLp 1 := by
    intro w j
    have heq : (fun y ↦ (parabolicResidual y).ofLp 0) = fun y ↦ y.ofLp 0 - y.ofLp 1 ^ 2 := by
      ext y; simp
    rw [heq, (hasFDerivAt_parabolicScalar w).fderiv]
    fin_cases j <;> simp
  have hhess : euclidHessian (fun w ↦ (parabolicResidual w).ofLp 0) parabolicNominalPoint =
      Matrix.diagonal ![0, -2] := by
    ext i j
    rw [euclidHessian_apply, funext (fun w ↦ hderiv w j)]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · fin_cases i <;> simp
    · have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ -2 * w.ofLp 1)
          ((-2 : ℝ) • euclidCoordCLM (1 : Fin 2)) parabolicNominalPoint :=
        ((euclidCoordCLM (1 : Fin 2)).hasFDerivAt (x := parabolicNominalPoint)).const_smul (-2 : ℝ)
      have hfn : (fun w : EuclideanSpace ℝ (Fin 2) ↦
          if (1 : Fin 2) = 0 then (1 : ℝ) else -2 * w.ofLp 1) =
          fun w ↦ -2 * w.ofLp 1 := by ext w; simp
      rw [hfn, hlin.fderiv]
      fin_cases i <;> simp
  rw [hhess]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, parabolicNominalPoint]

/-- Regularized true-Hessian Schur complement `H_{xx} - H_{ux}ᵀ (H_{uu} + μ I)⁻¹ H_{ux}` for the
parabolic residual cost at `parabolicNominalPoint` with Levenberg-Marquardt parameter `μ : ℝ`. -/
noncomputable def parabolicSchurComplement (μ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  let H := euclidHessian
    (fun z ↦ (1 / 2 : ℝ) *
      ((parabolicResidual z).ofLp ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
        (parabolicResidual z).ofLp)))
    parabolicNominalPoint
  let Quu : Matrix (Fin 1) (Fin 1) ℝ := H.submatrix (Fin.castAdd 1) (Fin.castAdd 1) + μ • 1
  let Hux : Matrix (Fin 1) (Fin 1) ℝ := H.submatrix (Fin.castAdd 1) (Fin.natAdd 1)
  let Hxx : Matrix (Fin 1) (Fin 1) ℝ := H.submatrix (Fin.natAdd 1) (Fin.natAdd 1)
  Hxx - Huxᵀ * Quu⁻¹ * Hux

lemma parabolicSchurComplement_def (μ : ℝ) :
    parabolicSchurComplement μ =
      let H := euclidHessian
        (fun z ↦ (1 / 2 : ℝ) *
          ((parabolicResidual z).ofLp ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
            (parabolicResidual z).ofLp)))
        parabolicNominalPoint
      (H.submatrix (Fin.natAdd 1) (Fin.natAdd 1)) -
        (H.submatrix (Fin.castAdd 1) (Fin.natAdd 1))ᵀ *
          (H.submatrix (Fin.castAdd 1) (Fin.castAdd 1) + μ • 1)⁻¹ *
          (H.submatrix (Fin.castAdd 1) (Fin.natAdd 1)) := rfl

/-- For every `μ ≥ 0` (including unregularized `μ = 0`), `H_{uu} + μ I` is positive-definite, yet
`parabolicSchurComplement μ` is strictly negative (`[-2]`) and not positive-semidefinite. -/
theorem not_posSemidef_parabolicSchurComplement {μ : ℝ} (hμ : 0 ≤ μ) :
    ((euclidHessian
        (fun z ↦ (1 / 2 : ℝ) *
          ((parabolicResidual z).ofLp ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
            (parabolicResidual z).ofLp)))
        parabolicNominalPoint).submatrix (Fin.castAdd 1) (Fin.castAdd 1) + μ • 1).PosDef ∧
      ¬ (parabolicSchurComplement μ).PosSemidef := by
  constructor
  · rw [euclidHessian_parabolicResidual_nominal]
    have hblock : (Matrix.diagonal ![1, -2] : Matrix (Fin 2) (Fin 2) ℝ).submatrix
        (Fin.castAdd 1) (Fin.castAdd 1) + μ • 1 = Matrix.diagonal fun _ : Fin 1 ↦ 1 + μ := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hblock]
    exact Matrix.PosDef.diagonal fun _ ↦ by linarith
  · intro hpsd
    have hdiag := hpsd.diag_nonneg (i := 0)
    have hval : parabolicSchurComplement μ 0 0 = -2 := by
      rw [parabolicSchurComplement_def, euclidHessian_parabolicResidual_nominal]
      simp [Matrix.mul_apply]
    linarith

/-- Consequently, for every `μ ≥ 0` and every finite row index `ι`, no real matrix
`U : Matrix ι (Fin 1) ℝ` satisfies `Uᵀ * U = parabolicSchurComplement μ`. -/
theorem eq_false_transpose_mul_self_parabolicSchurComplement {ι : Type*} [Fintype ι]
    {μ : ℝ} (hμ : 0 ≤ μ) (U : Matrix ι (Fin 1) ℝ) :
    Uᵀ * U ≠ parabolicSchurComplement μ := by
  intro hU
  have hpsd : (parabolicSchurComplement μ).PosSemidef := by
    rw [← hU]; simpa using Matrix.posSemidef_conjTranspose_mul_self U
  exact (not_posSemidef_parabolicSchurComplement hμ).2 hpsd

end GaussNewtonAdvantages

end Papers.arxiv_2609_21053
