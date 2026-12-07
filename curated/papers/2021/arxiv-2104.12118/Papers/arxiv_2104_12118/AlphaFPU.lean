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

public import Papers.arxiv_2104_12118.Conservation
public import Papers.arxiv_2104_12118.MonomialPolarizations
public import Papers.arxiv_2104_12118.Symmetry

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Semi-Discrete $\alpha$-FPU System and Homogeneous Dirichlet Operators

Analytical structure matrices, Fr\'echet gradient verification, permutation-free polarization,
symmetric polarized discrete gradient, linearly implicit step reformulation, concrete 1D
homogeneous Dirichlet finite-difference operators, and LIEEP conservation and dissipation laws for
Test problem two (semi-discrete generalized $\alpha$-FPU system) in Section 3 of Lu Li
(`arXiv:2104.12118v1`).

## Main declarations

- **General semi-discrete $\alpha$-FPU structures**:
  `Papers.arxiv_2104_12118.fpuStructureMatrix`,
  `Papers.arxiv_2104_12118.fpuLinearMatrix`,
  `Papers.arxiv_2104_12118.fpuLinearMatrix_isSymm`,
  `Papers.arxiv_2104_12118.fpuStructureMatrix_skew_of_zero`,
  `Papers.arxiv_2104_12118.fpuStructureMatrix_isQuadNonpos`,
  `Papers.arxiv_2104_12118.fpuPotential`,
  `Papers.arxiv_2104_12118.fpuGradU`,
  `Papers.arxiv_2104_12118.hasFDerivAt_fpuPotential`,
  `Papers.arxiv_2104_12118.fpuPolarization`,
  `Papers.arxiv_2104_12118.isPermutationFreePolarization_fpuPolarization`,
  `Papers.arxiv_2104_12118.fpuPolarizedGrad`,
  `Papers.arxiv_2104_12118.isSymmetricPolarizedDiscreteGradient_fpuPolarizedGrad`,
  `Papers.arxiv_2104_12118.fpuLastStepMatrix`,
  `Papers.arxiv_2104_12118.fpuLastStepOffset`,
  `Papers.arxiv_2104_12118.isAffineInLastStep_fpuPolarizedGrad`,
  `Papers.arxiv_2104_12118.fpu_lieep_conservative_and_dissipative`.
- **Concrete 1D homogeneous Dirichlet finite-difference instantiation**:
  `Papers.arxiv_2104_12118.fpuDirichletExtend`,
  `Papers.arxiv_2104_12118.fpuDirichletDiff`,
  `Papers.arxiv_2104_12118.fpuDirichletDiff_mulVec_apply`,
  `Papers.arxiv_2104_12118.fpuDirichletLaplacian`,
  `Papers.arxiv_2104_12118.fpuDirichletLaplacian_isSymm`,
  `Papers.arxiv_2104_12118.posSemidef_neg_fpuDirichletLaplacian`,
  `Papers.arxiv_2104_12118.fpuDirichletLaplacian_mulVec_apply`,
  `Papers.arxiv_2104_12118.fpuDirichlet_polarizedGrad_apply`,
  `Papers.arxiv_2104_12118.fpuDirichlet_gradU_apply`,
  `Papers.arxiv_2104_12118.fpuDirichlet_lieep_conservative_and_dissipative`.

## Source correspondence

- `LIEEP_Lu_arxiv.tex` (`arXiv:2104.12118v1`):
  - Section 3, Test problem two, Eqs. (20)–(21): all declarations in this module.
-/

public section

open NumericalAnalysis
open scoped BigOperators Matrix

namespace Papers.arxiv_2104_12118

/-! ### 1. General Semi-Discrete $\alpha$-FPU Framework -/

section AlphaFPUGeneral

/-- Block structure matrix $Q = \begin{bmatrix} 0 & I \\ -I & \beta D - \gamma I \end{bmatrix}$
for the semi-discrete damped $\alpha$-FPU system. -/
def fpuStructureMatrix {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (β γ : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 1 (-1) (β • D - γ • 1)

/-- Definitional formula for `fpuStructureMatrix`. -/
theorem fpuStructureMatrix_def {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (β γ : ℝ) :
    fpuStructureMatrix D β γ = Matrix.fromBlocks 0 1 (-1) (β • D - γ • 1) := by rfl

/-- Block linear stiffness-mass matrix
$M = \begin{bmatrix} m^2 I - D & 0 \\ 0 & I \end{bmatrix}$ for the semi-discrete $\alpha$-FPU
system. -/
def fpuLinearMatrix {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (m : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks ((m ^ 2) • 1 - D) 0 0 1

/-- Definitional formula for `fpuLinearMatrix`. -/
theorem fpuLinearMatrix_def {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (m : ℝ) :
    fpuLinearMatrix D m = Matrix.fromBlocks ((m ^ 2) • 1 - D) 0 0 1 := by rfl

/-- `fpuLinearMatrix D m` is symmetric whenever `D` is symmetric. -/
theorem fpuLinearMatrix_isSymm {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsSymm) (m : ℝ) :
    (fpuLinearMatrix D m).IsSymm := by
  rw [Matrix.IsSymm, fpuLinearMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero, hD.eq]

/-- In the undamped case $\beta = 0$, $\gamma = 0$, `fpuStructureMatrix D 0 0` is
skew-symmetric. -/
theorem fpuStructureMatrix_skew_of_zero {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) :
    (fpuStructureMatrix D 0 0)ᵀ = -fpuStructureMatrix D 0 0 := by
  rw [fpuStructureMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp

/-- Whenever `-D` is positive semidefinite and $\beta \ge 0$, $\gamma \ge 0$,
`fpuStructureMatrix D β γ` is quadratically nonpositive:
$x^{\mathsf{T}} Q x = -\beta v^{\mathsf{T}} (-D) v - \gamma v^{\mathsf{T}} v \le 0$. -/
theorem fpuStructureMatrix_isQuadNonpos {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : (-D).PosSemidef) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (fpuStructureMatrix D β γ).IsQuadNonpos := by
  rw [Matrix.isQuadNonpos_iff]
  intro x
  let u : Fin N → ℝ := fun i ↦ x (Sum.inl i)
  let v : Fin N → ℝ := fun i ↦ x (Sum.inr i)
  have hx : x = Sum.elim u v := by ext (i | i) <;> rfl
  have hquad : dotProduct x (fpuStructureMatrix D β γ *ᵥ x) =
      -(β * dotProduct v ((-D) *ᵥ v) + γ * dotProduct v v) := by
    rw [hx, fpuStructureMatrix_def]
    simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.neg_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    have hcomm : (∑ i : Fin N, v i * u i) = ∑ i : Fin N, u i * v i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hexp :
        (∑ i : Fin N, u i * v i) +
            ∑ i : Fin N, v i * (-u i + (β * (D *ᵥ v) i - γ * v i)) =
          ((∑ i : Fin N, u i * v i) - ∑ i : Fin N, v i * u i) -
            (β * ∑ i : Fin N, v i * -(D *ᵥ v) i + γ * ∑ i : Fin N, v i * v i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, hcomm, sub_self, zero_sub]
  rw [hquad, neg_nonpos]
  have hDv : 0 ≤ dotProduct v ((-D) *ᵥ v) := by
    simpa only [star_trivial] using hD.dotProduct_mulVec_nonneg v
  have hvv : 0 ≤ dotProduct v v := dotProduct_self_star_nonneg v
  exact add_nonneg (mul_nonneg hβ hDv) (mul_nonneg hγ hvv)

/-- Semi-discrete $\alpha$-FPU cubic potential
$U_{\mathrm{FPU}}(u, v) = \sum_{j=0}^{M-1} \frac{\epsilon}{6} (B u)_j^3$ along any spatial
difference operator $B \in M_{M, N}(\mathbb{R})$. -/
noncomputable def fpuPotential {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ)
    (y : Fin N ⊕ Fin N → ℝ) : ℝ :=
  (ε / 6 : ℝ) * ∑ j : Fin M, ((B *ᵥ fun i ↦ y (Sum.inl i)) j) ^ 3

/-- Definitional formula for `fpuPotential`. -/
theorem fpuPotential_def {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ)
    (y : Fin N ⊕ Fin N → ℝ) :
    fpuPotential B ε y = (ε / 6 : ℝ) * ∑ j : Fin M, ((B *ᵥ fun i ↦ y (Sum.inl i)) j) ^ 3 := by rfl

/-- Exact Euclidean gradient $\nabla U_{\mathrm{FPU}}$ of `fpuPotential`. -/
noncomputable def fpuGradU {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ)
    (y : Fin N ⊕ Fin N → ℝ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim (Bᵀ *ᵥ fun j : Fin M ↦ (ε / 2 : ℝ) * ((B *ᵥ fun i ↦ y (Sum.inl i)) j) ^ 2) 0

/-- Definitional formula for `fpuGradU`. -/
theorem fpuGradU_def {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ) (y : Fin N ⊕ Fin N → ℝ) :
    fpuGradU B ε y =
      Sum.elim (Bᵀ *ᵥ fun j : Fin M ↦ (ε / 2 : ℝ) * ((B *ᵥ fun i ↦ y (Sum.inl i)) j) ^ 2) 0 :=
  by rfl

private lemma fpuExtMatrix_mulVec {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ)
    (y : Fin N ⊕ Fin N → ℝ) :
    (Matrix.of fun (j : Fin M) (x : Fin N ⊕ Fin N) ↦ Sum.elim (B j) 0 x) *ᵥ y =
      B *ᵥ fun i ↦ y (Sum.inl i) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]

/-- Fr\'echet differentiability of `fpuPotential B ε` with gradient `fpuGradU B ε`. -/
theorem hasFDerivAt_fpuPotential {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ)
    (y : Fin N ⊕ Fin N → ℝ) :
    HasFDerivAt (fpuPotential B ε) (Dynamics.dotProductCLM (fpuGradU B ε y)) y := by
  let Bext : Matrix (Fin M) (Fin N ⊕ Fin N) ℝ :=
    Matrix.of fun (j : Fin M) (x : Fin N ⊕ Fin N) ↦ Sum.elim (B j) 0 x
  have hsum : HasFDerivAt
      (fun z : Fin N ⊕ Fin N → ℝ ↦ ∑ j : Fin M, ((Bext *ᵥ z) j) ^ 3)
      (∑ j : Fin M, (3 * ((Bext *ᵥ y) j) ^ 2) • Dynamics.dotProductCLM (Bext j)) y := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hlin : HasFDerivAt (fun z : Fin N ⊕ Fin N → ℝ ↦ (Bext *ᵥ z) j)
        (Dynamics.dotProductCLM (Bext j)) y := by
      rw [show (fun z : Fin N ⊕ Fin N → ℝ ↦ (Bext *ᵥ z) j) = Dynamics.dotProductCLM (Bext j) from
        funext fun z ↦ (Dynamics.dotProductCLM_apply (Bext j) z).symm]
      exact (Dynamics.dotProductCLM (Bext j)).hasFDerivAt
    simpa only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_ofNat] using hlin.pow 3
  have hpot : fpuPotential B ε =
      fun z ↦ (ε / 6 : ℝ) * ∑ j : Fin M, ((Bext *ᵥ z) j) ^ 3 := by
    ext z; rw [fpuPotential_def, fpuExtMatrix_mulVec]
  rw [hpot]
  refine (hsum.const_mul (ε / 6 : ℝ)).congr_fderiv ?_
  ext v
  have hrhs : Dynamics.dotProductCLM (fpuGradU B ε y) v =
      dotProduct (B *ᵥ fun i ↦ v (Sum.inl i))
        (fun j : Fin M ↦ (ε / 2 : ℝ) * ((B *ᵥ fun i ↦ y (Sum.inl i)) j) ^ 2) := by
    simp only [Dynamics.dotProductCLM_apply, fpuGradU_def, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [show (∑ i : Fin N,
          (Bᵀ *ᵥ fun j ↦ (ε / 2) * ((B *ᵥ fun i ↦ y (Sum.inl i)) j) ^ 2) i * v (Sum.inl i)) =
        dotProduct (fun i ↦ v (Sum.inl i))
          (Bᵀ *ᵥ fun j ↦ (ε / 2) * ((B *ᵥ fun i ↦ y (Sum.inl i)) j) ^ 2) from
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; rfl
  rw [hrhs, dotProduct]
  simp only [smul_apply, sum_apply, Dynamics.dotProductCLM_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hBext_y : (Bext *ᵥ y) j = (B *ᵥ fun i ↦ y (Sum.inl i)) j := by
    rw [fpuExtMatrix_mulVec]
  have hBext_v : dotProduct (Bext j) v = (B *ᵥ fun i ↦ v (Sum.inl i)) j := by
    change (Bext *ᵥ v) j = _; rw [fpuExtMatrix_mulVec]
  rw [hBext_y, hBext_v]; ring

/-- Two-step polarized energy $\overline{U}_{\mathrm{FPU}}$ for the semi-discrete $\alpha$-FPU
system. -/
noncomputable def fpuPolarization {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ)
    (us : Fin 2 → Fin N ⊕ Fin N → ℝ) : ℝ :=
  (ε / 6 : ℝ) * ∑ j : Fin M,
    cubicPolarization ((B *ᵥ fun i ↦ us 0 (Sum.inl i)) j) ((B *ᵥ fun i ↦ us 1 (Sum.inl i)) j)

/-- Definitional formula for `fpuPolarization`. -/
theorem fpuPolarization_def {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ)
    (us : Fin 2 → Fin N ⊕ Fin N → ℝ) :
    fpuPolarization B ε us = (ε / 6 : ℝ) * ∑ j : Fin M,
      cubicPolarization ((B *ᵥ fun i ↦ us 0 (Sum.inl i)) j)
        ((B *ᵥ fun i ↦ us 1 (Sum.inl i)) j) := by rfl

/-- `fpuPolarization B ε` is a permutation-free 2-step polarization of `fpuPotential B ε`. -/
theorem isPermutationFreePolarization_fpuPolarization {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ)
    (ε : ℝ) :
    IsPermutationFreePolarization 2 (fpuPotential B ε) (fpuPolarization B ε) := by
  rw [← isMultiStepPolarization_two_iff_isPermutationFreePolarization, isMultiStepPolarization_iff]
  refine ⟨fun x ↦ ?_, fun us ↦ ?_⟩
  · simp only [fpuPolarization_def, fpuPotential_def, cubicPolarization_self]
  · simp only [fpuPolarization_def, cyclicShiftTuple_apply, OfNat.ofNat_ne_zero, ↓reduceDIte,
      Fin.isValue, Fin.val_zero, zero_add, Nat.one_mod, Fin.mk_one, Fin.val_one, Nat.mod_self,
      Fin.zero_eta]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ cubicPolarization_swap _ _

/-- Symmetric 3-point polarized discrete gradient $\overline{\nabla}\overline{U}_{\mathrm{FPU}}$
for the semi-discrete $\alpha$-FPU system. -/
noncomputable def fpuPolarizedGrad {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ)
    (ys : Fin 3 → Fin N ⊕ Fin N → ℝ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim
    (Bᵀ *ᵥ fun j : Fin M ↦
      (ε / 6 : ℝ) * cubicPolarizedGrad fun k : Fin 3 ↦ (B *ᵥ fun i ↦ ys k (Sum.inl i)) j)
    0

/-- Definitional formula for `fpuPolarizedGrad`. -/
theorem fpuPolarizedGrad_def {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ)
    (ys : Fin 3 → Fin N ⊕ Fin N → ℝ) :
    fpuPolarizedGrad B ε ys = Sum.elim (Bᵀ *ᵥ fun j : Fin M ↦
      (ε / 6 : ℝ) * cubicPolarizedGrad fun k : Fin 3 ↦ (B *ᵥ fun i ↦ ys k (Sum.inl i)) j) 0 :=
  by rfl

/-- `fpuPolarizedGrad B ε` is a symmetric 2-step polarized discrete gradient for
`(fpuGradU B ε, fpuPolarization B ε)`. -/
theorem isSymmetricPolarizedDiscreteGradient_fpuPolarizedGrad {M N : ℕ}
    (B : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ) :
    IsSymmetricPolarizedDiscreteGradient 2 (fpuGradU B ε)
      (fpuPolarization B ε) (fpuPolarizedGrad B ε) := by
  have hscalar : ∀ _ : Fin M,
      IsScalarPolarizedDiscreteGradient 2 (fun t ↦ (ε / 2 : ℝ) * t ^ 2)
        (fun us ↦ (ε / 6 : ℝ) * cubicPolarization (us 0) (us 1))
        (fun ys ↦ (ε / 6 : ℝ) * cubicPolarizedGrad ys) := fun _ ↦ by
    rw [isScalarPolarizedDiscreteGradient_iff]
    refine ⟨fun ys ↦ ?_, fun x ↦ ?_⟩
    · have h1 := isScalarPolarizedDiscreteGradient_cubicPolarizedGrad.secant ys
      calc (ε / 6 : ℝ) * cubicPolarization ((ys ∘ Fin.succ) 0) ((ys ∘ Fin.succ) 1) -
            (ε / 6 : ℝ) * cubicPolarization ((ys ∘ Fin.castSucc) 0) ((ys ∘ Fin.castSucc) 1)
          = (ε / 6 : ℝ) * (cubicPolarization ((ys ∘ Fin.succ) 0) ((ys ∘ Fin.succ) 1) -
              cubicPolarization ((ys ∘ Fin.castSucc) 0) ((ys ∘ Fin.castSucc) 1)) := by ring
        _ = (ε / 6 : ℝ) * ((1 / (2 : ℕ)) * ((ys (Fin.last 2) - ys 0) * cubicPolarizedGrad ys)) := by
              rw [h1]
        _ = (1 / (2 : ℕ)) * ((ys (Fin.last 2) - ys 0) * ((ε / 6 : ℝ) * cubicPolarizedGrad ys)) := by
              ring
    · rw [cubicPolarizedGrad_self]; ring
  have hsum := isSymmetricPolarizedDiscreteGradient_sum hscalar fun _ ys ↦ by
    rw [cubicPolarizedGrad_rev]
  let Bext : Matrix (Fin M) (Fin N ⊕ Fin N) ℝ :=
    Matrix.of fun (j : Fin M) (x : Fin N ⊕ Fin N) ↦ Sum.elim (B j) 0 x
  have hcomp := hsum.comp_mulVec Bext
  have hBextT : ∀ w : Fin M → ℝ, Bextᵀ *ᵥ w = Sum.elim (Bᵀ *ᵥ w) 0 := fun w ↦ by
    ext (i | i) <;> simp [Bext, Matrix.mulVec, dotProduct]
  rw [isSymmetricPolarizedDiscreteGradient_iff, isPolarizedDiscreteGradient_iff]
  refine ⟨⟨fun ys ↦ ?_, fun x ↦ ?_⟩, fun ys ↦ ?_⟩
  · have h1 := hcomp.toPolarized.secant ys
    simp only [Bext, fpuExtMatrix_mulVec, hBextT, ← Finset.mul_sum] at h1
    simpa only [fpuPolarization_def, fpuPolarizedGrad_def] using h1
  · have h2 := hcomp.toPolarized.consistent x
    simp only [Bext, fpuExtMatrix_mulVec, hBextT] at h2
    simpa only [fpuGradU_def, fpuPolarizedGrad_def] using h2
  · have h3 := hcomp.rev ys
    simp only [Bext, fpuExtMatrix_mulVec, hBextT] at h3
    simpa only [fpuPolarizedGrad_def] using h3

/-- Last-argument Jacobian matrix block for `fpuPolarizedGrad B ε`. -/
noncomputable def fpuLastStepMatrix {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ)
    (init : Fin 2 → Fin N ⊕ Fin N → ℝ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks
    (Bᵀ * Matrix.diagonal (fun j ↦ (ε / 6 : ℝ) * (B *ᵥ fun i ↦ init 1 (Sum.inl i)) j) * B)
    0 0 0

/-- History-dependent offset vector for `fpuPolarizedGrad B ε`. -/
noncomputable def fpuLastStepOffset {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ)
    (init : Fin 2 → Fin N ⊕ Fin N → ℝ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim (Bᵀ *ᵥ fun j : Fin M ↦ (ε / 6 : ℝ) *
    ((B *ᵥ fun i ↦ init 1 (Sum.inl i)) j *
      ((B *ᵥ fun i ↦ init 0 (Sum.inl i)) j + (B *ᵥ fun i ↦ init 1 (Sum.inl i)) j))) 0

/-- `fpuPolarizedGrad B ε` is affine in its last argument, confirming linear implicitness of the
FPU LIEEP discretization. -/
theorem isAffineInLastStep_fpuPolarizedGrad {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ) :
    IsAffineInLastStep 2 (fpuPolarizedGrad B ε) (fpuLastStepMatrix B ε)
      (fpuLastStepOffset B ε) := by
  rw [isAffineInLastStep_iff]
  intro init z
  have hz : z = Sum.elim (fun i ↦ z (Sum.inl i)) (fun i ↦ z (Sum.inr i)) := by
    ext (i | i) <;> rfl
  have h0 : Fin.snoc (α := fun _ ↦ Fin N ⊕ Fin N → ℝ) init z 0 = init 0 := by
    change Fin.snoc (α := fun _ ↦ Fin N ⊕ Fin N → ℝ) init z (Fin.castSucc 0) = init 0
    rw [Fin.snoc_castSucc]
  have h1 : Fin.snoc (α := fun _ ↦ Fin N ⊕ Fin N → ℝ) init z 1 = init 1 := by
    change Fin.snoc (α := fun _ ↦ Fin N ⊕ Fin N → ℝ) init z (Fin.castSucc 1) = init 1
    rw [Fin.snoc_castSucc]
  have h2 : Fin.snoc (α := fun _ ↦ Fin N ⊕ Fin N → ℝ) init z 2 = z := by
    change Fin.snoc (α := fun _ ↦ Fin N ⊕ Fin N → ℝ) init z (Fin.last 2) = z
    rw [Fin.snoc_last]
  have hcol : ∀ (j : Fin M) (k : Fin 3),
      (B *ᵥ fun i ↦ Fin.snoc (α := fun _ ↦ Fin N ⊕ Fin N → ℝ) init z k (Sum.inl i)) j =
        (if k = 0 then (B *ᵥ fun i ↦ init 0 (Sum.inl i)) j
        else if k = 1 then (B *ᵥ fun i ↦ init 1 (Sum.inl i)) j
        else (B *ᵥ fun i ↦ z (Sum.inl i)) j) := fun j k ↦ by
    fin_cases k <;> simp [h0, h1, h2]
  rw [fpuPolarizedGrad_def, fpuLastStepMatrix, fpuLastStepOffset]
  simp_rw [hcol]
  rw [hz, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero]
  have hrhs :
      ((Bᵀ * Matrix.diagonal (fun j ↦ (ε / 6 : ℝ) * (B *ᵥ fun i ↦ init 1 (Sum.inl i)) j) * B) *ᵥ
          fun i ↦ z (Sum.inl i)) +
        (Bᵀ *ᵥ fun j ↦ (ε / 6 : ℝ) * ((B *ᵥ fun i ↦ init 1 (Sum.inl i)) j *
          ((B *ᵥ fun i ↦ init 0 (Sum.inl i)) j + (B *ᵥ fun i ↦ init 1 (Sum.inl i)) j))) =
      Bᵀ *ᵥ fun j ↦ (ε / 6 : ℝ) * cubicPolarizedGrad
        (fun k ↦ if k = 0 then (B *ᵥ fun i ↦ init 0 (Sum.inl i)) j
          else if k = 1 then (B *ᵥ fun i ↦ init 1 (Sum.inl i)) j
          else (B *ᵥ fun i ↦ z (Sum.inl i)) j) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
    congr 1; ext j
    simp only [Pi.add_apply, Matrix.mulVec_diagonal, cubicPolarizedGrad_def, Fin.isValue,
      ↓reduceIte, one_ne_zero, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    ring
  ext (i | i)
  · simp only [Sum.elim_inl, Pi.add_apply]
    exact (congrFun hrhs i).symm
  · simp

/-- Exact polarized energy conservation ($\beta = \gamma = 0$) and Lyapunov dissipation
($\beta \ge 0, \gamma \ge 0, (-D).\mathrm{PosSemidef}$) for the semi-discrete $\alpha$-FPU
system under two-step LIEEP integration. -/
theorem fpu_lieep_conservative_and_dissipative {M N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD_symm : D.IsSymm) (hD_neg : (-D).PosSemidef) (B : Matrix (Fin M) (Fin N) ℝ)
    (m ε h : ℝ) (y₀ y₁ y₂ : Fin N ⊕ Fin N → ℝ) :
    (IsLIEEPStep (fpuStructureMatrix D 0 0) (fpuLinearMatrix D m) (fpuPolarizedGrad B ε) h
        y₀ y₁ y₂ →
      polarizedEnergyTwo (fpuLinearMatrix D m) (fpuPolarization B ε) y₁ y₂ =
        polarizedEnergyTwo (fpuLinearMatrix D m) (fpuPolarization B ε) y₀ y₁) ∧
    (∀ {β γ : ℝ}, 0 ≤ β → 0 ≤ γ → 0 ≤ h →
      IsLIEEPStep (fpuStructureMatrix D β γ) (fpuLinearMatrix D m) (fpuPolarizedGrad B ε) h
        y₀ y₁ y₂ →
      polarizedEnergyTwo (fpuLinearMatrix D m) (fpuPolarization B ε) y₁ y₂ ≤
        polarizedEnergyTwo (fpuLinearMatrix D m) (fpuPolarization B ε) y₀ y₁) :=
  ⟨fun hstep ↦ hstep.polarizedEnergyTwo_eq_of_skew (fpuStructureMatrix_skew_of_zero D)
      (fpuLinearMatrix_isSymm hD_symm m)
      (isSymmetricPolarizedDiscreteGradient_fpuPolarizedGrad B ε).toPolarized,
    fun hβ hγ hh hstep ↦ hstep.polarizedEnergyTwo_le_of_isQuadNonpos
      (fpuStructureMatrix_isQuadNonpos hD_neg hβ hγ) (fpuLinearMatrix_isSymm hD_symm m) hh
      (isSymmetricPolarizedDiscreteGradient_fpuPolarizedGrad B ε).toPolarized⟩

end AlphaFPUGeneral

/-! ### 2. Concrete 1D Homogeneous Dirichlet Finite-Difference Operators -/

section DirichletStencil

/-- Zero-extended grid function implementing homogeneous Dirichlet boundary conditions
$\tilde{u}_0 = 0$, $\tilde{u}_{K+1} = 0$, and $\tilde{u}_{k+1} = u_k$ for interior indices
$k \in \mathrm{Fin}\,K$. -/
def fpuDirichletExtend {K : ℕ} (u : Fin K → ℝ) (m : ℕ) : ℝ :=
  if h : 1 ≤ m ∧ m ≤ K then u ⟨m - 1, by omega⟩ else 0

@[simp] theorem fpuDirichletExtend_zero {K : ℕ} (u : Fin K → ℝ) :
    fpuDirichletExtend u 0 = 0 := by simp [fpuDirichletExtend]

@[simp] theorem fpuDirichletExtend_succ {K : ℕ} (u : Fin K → ℝ) (k : Fin K) :
    fpuDirichletExtend u (k.1 + 1) = u k := by
  have hk : 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ K := ⟨by omega, k.2⟩
  simp [fpuDirichletExtend, hk]

@[simp] theorem fpuDirichletExtend_top {K : ℕ} (u : Fin K → ℝ) :
    fpuDirichletExtend u (K + 1) = 0 := by
  simp [fpuDirichletExtend]

/-- Concrete $(K + 1) \times K$ forward-difference gradient matrix $B \in M_{K+1, K}(\mathbb{R})$
with spatial mesh step `dx` and homogeneous Dirichlet boundary conditions. -/
noncomputable def fpuDirichletDiff (K : ℕ) (dx : ℝ) : Matrix (Fin (K + 1)) (Fin K) ℝ :=
  Matrix.of fun j k ↦ (if j.1 = k.1 then 1 / dx else 0) - (if j.1 = k.1 + 1 then 1 / dx else 0)

/-- Componentwise forward-difference formula:
$(B u)_j = (\tilde{u}_{j+1} - \tilde{u}_j) / \Delta x$. -/
theorem fpuDirichletDiff_mulVec_apply (K : ℕ) (dx : ℝ) (u : Fin K → ℝ) (j : Fin (K + 1)) :
    (fpuDirichletDiff K dx *ᵥ u) j =
      (fpuDirichletExtend u (j.1 + 1) - fpuDirichletExtend u j.1) / dx := by
  simp only [fpuDirichletDiff, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib]
  have h1 : (∑ k : Fin K, (if j.1 = k.1 then 1 / dx else 0) * u k) =
      fpuDirichletExtend u (j.1 + 1) / dx := by
    by_cases hj : j.1 < K
    · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
      · simp only [↓reduceIte]; rw [← fpuDirichletExtend_succ u ⟨j.1, hj⟩]; ring
      · intro k _ hne
        have hjk : j.1 ≠ k.1 := fun h ↦ hne (Fin.ext h.symm)
        simp [hjk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hj_ge : K ≤ j.1 := Nat.le_of_not_lt hj
      have hj_eq : j.1 = K := by omega
      rw [hj_eq, fpuDirichletExtend_top, zero_div]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : K ≠ k.1 := k.2.ne'
      simp [hk]
  have h2 : (∑ k : Fin K, (if j.1 = k.1 + 1 then 1 / dx else 0) * u k) =
      fpuDirichletExtend u j.1 / dx := by
    by_cases hj : 1 ≤ j.1
    · have hj_lt : j.1 - 1 < K := by omega
      rw [Finset.sum_eq_single ⟨j.1 - 1, hj_lt⟩]
      · have heq : j.1 = (⟨j.1 - 1, hj_lt⟩ : Fin K).1 + 1 := by dsimp; omega
        rw [show (if j.1 = (⟨j.1 - 1, hj_lt⟩ : Fin K).1 + 1 then 1 / dx else 0) = 1 / dx by
          split_ifs; rfl]
        conv_rhs => rw [heq, fpuDirichletExtend_succ]
        ring
      · intro k _ hne
        have hjk : j.1 ≠ k.1 + 1 := fun h ↦ hne (Fin.ext (by dsimp; omega))
        simp [hjk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hj0 : j.1 = 0 := by omega
      simp [hj0]
  rw [h1, h2, sub_div]

/-- Adjoint backward-difference identity: $(B^{\mathsf{T}} w)_k = (w_k - w_{k+1}) / \Delta x$. -/
theorem fpuDirichletDiff_transpose_mulVec_apply (K : ℕ) (dx : ℝ) (w : Fin (K + 1) → ℝ)
    (k : Fin K) :
    ((fpuDirichletDiff K dx)ᵀ *ᵥ w) k = (w k.castSucc - w k.succ) / dx := by
  simp only [fpuDirichletDiff, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ j : Fin (K + 1), (if j.1 = k.1 then 1 / dx else 0) * w j) = w k.castSucc / dx := by
    rw [Finset.sum_eq_single k.castSucc]
    · simp only [Fin.val_castSucc, ↓reduceIte]; ring
    · intro j _ hne
      have hjk : j.1 ≠ k.1 := fun h ↦ hne (Fin.ext h)
      simp [hjk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h2 : (∑ j : Fin (K + 1), (if j.1 = k.1 + 1 then 1 / dx else 0) * w j) = w k.succ / dx := by
    rw [Finset.sum_eq_single k.succ]
    · simp only [Fin.val_succ, ↓reduceIte]; ring
    · intro j _ hne
      have hjk : j.1 ≠ k.1 + 1 := fun h ↦ hne (Fin.ext h)
      simp [hjk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [h1, h2, sub_div]

/-- Concrete $K \times K$ homogeneous Dirichlet central-difference Laplacian matrix
$D = -B^{\mathsf{T}} B$. -/
noncomputable def fpuDirichletLaplacian (K : ℕ) (dx : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  -((fpuDirichletDiff K dx)ᵀ * fpuDirichletDiff K dx)

/-- `fpuDirichletLaplacian K dx` is symmetric for all $K \in \mathbb{N}$ and $\Delta x \in
\mathbb{R}$. -/
theorem fpuDirichletLaplacian_isSymm (K : ℕ) (dx : ℝ) :
    (fpuDirichletLaplacian K dx).IsSymm := by
  rw [Matrix.IsSymm, fpuDirichletLaplacian, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- `-fpuDirichletLaplacian K dx` is positive semidefinite for all $K \in \mathbb{N}$ and
$\Delta x \in \mathbb{R}$. -/
theorem posSemidef_neg_fpuDirichletLaplacian (K : ℕ) (dx : ℝ) :
    (-fpuDirichletLaplacian K dx).PosSemidef := by
  rw [fpuDirichletLaplacian, neg_neg]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact dotProduct_self_star_nonneg (fpuDirichletDiff K dx *ᵥ v)

/-- Three-point central-difference Laplacian stencil:
$(D u)_k = (\tilde{u}_{k+2} - 2 \tilde{u}_{k+1} + \tilde{u}_k) / \Delta x^2$. -/
theorem fpuDirichletLaplacian_mulVec_apply (K : ℕ) (dx : ℝ) (u : Fin K → ℝ) (k : Fin K) :
    (fpuDirichletLaplacian K dx *ᵥ u) k =
      (fpuDirichletExtend u (k.1 + 2) - 2 * fpuDirichletExtend u (k.1 + 1) +
        fpuDirichletExtend u k.1) / dx ^ 2 := by
  rw [fpuDirichletLaplacian, Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec,
    fpuDirichletDiff_transpose_mulVec_apply, fpuDirichletDiff_mulVec_apply,
    fpuDirichletDiff_mulVec_apply]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_assoc, show (1 : ℕ) + 1 = 2 by rfl]
  by_cases hdx : dx = 0
  · simp [hdx]
  · field_simp; ring

/-- Exact component formula for the Dirichlet $\alpha$-FPU polarized discrete gradient at interior
node $k \in \mathrm{Fin}\,K$ in terms of strain differences $w_r = B u_r$. -/
theorem fpuDirichlet_polarizedGrad_apply (K : ℕ) (dx ε : ℝ) (ys : Fin 3 → Fin K ⊕ Fin K → ℝ)
    (k : Fin K) :
    let w : Fin 3 → Fin (K + 1) → ℝ :=
      fun r ↦ fpuDirichletDiff K dx *ᵥ fun i ↦ ys r (Sum.inl i)
    fpuPolarizedGrad (fpuDirichletDiff K dx) ε ys (Sum.inl k) =
      (ε / (6 * dx)) *
        (w 1 k.castSucc * (w 0 k.castSucc + w 1 k.castSucc + w 2 k.castSucc) -
          w 1 k.succ * (w 0 k.succ + w 1 k.succ + w 2 k.succ)) := by
  dsimp only
  rw [fpuPolarizedGrad_def, Sum.elim_inl, fpuDirichletDiff_transpose_mulVec_apply]
  simp only [cubicPolarizedGrad_def]
  by_cases hdx : dx = 0
  · simp [hdx]
  · field_simp

/-- Exact component formula for the Dirichlet $\alpha$-FPU continuous gradient at interior node
$k \in \mathrm{Fin}\,K$. -/
theorem fpuDirichlet_gradU_apply (K : ℕ) (dx ε : ℝ) (y : Fin K ⊕ Fin K → ℝ) (k : Fin K) :
    let w : Fin (K + 1) → ℝ := fpuDirichletDiff K dx *ᵥ fun i ↦ y (Sum.inl i)
    fpuGradU (fpuDirichletDiff K dx) ε y (Sum.inl k) =
      (ε / (2 * dx)) * ((w k.castSucc) ^ 2 - (w k.succ) ^ 2) := by
  dsimp only
  rw [fpuGradU_def, Sum.elim_inl, fpuDirichletDiff_transpose_mulVec_apply]
  by_cases hdx : dx = 0
  · simp [hdx]
  · field_simp

/-- Automatic conservation and Lyapunov dissipation for the concrete 1D homogeneous Dirichlet
semi-discrete $\alpha$-FPU discretization without external `IsSymm` or `PosSemidef` hypotheses. -/
theorem fpuDirichlet_lieep_conservative_and_dissipative (K : ℕ) (dx m ε h : ℝ)
    (y₀ y₁ y₂ : Fin K ⊕ Fin K → ℝ) :
    (IsLIEEPStep (fpuStructureMatrix (fpuDirichletLaplacian K dx) 0 0)
        (fpuLinearMatrix (fpuDirichletLaplacian K dx) m)
        (fpuPolarizedGrad (fpuDirichletDiff K dx) ε) h y₀ y₁ y₂ →
      polarizedEnergyTwo (fpuLinearMatrix (fpuDirichletLaplacian K dx) m)
          (fpuPolarization (fpuDirichletDiff K dx) ε) y₁ y₂ =
        polarizedEnergyTwo (fpuLinearMatrix (fpuDirichletLaplacian K dx) m)
          (fpuPolarization (fpuDirichletDiff K dx) ε) y₀ y₁) ∧
    (∀ {β γ : ℝ}, 0 ≤ β → 0 ≤ γ → 0 ≤ h →
      IsLIEEPStep (fpuStructureMatrix (fpuDirichletLaplacian K dx) β γ)
        (fpuLinearMatrix (fpuDirichletLaplacian K dx) m)
        (fpuPolarizedGrad (fpuDirichletDiff K dx) ε) h y₀ y₁ y₂ →
      polarizedEnergyTwo (fpuLinearMatrix (fpuDirichletLaplacian K dx) m)
          (fpuPolarization (fpuDirichletDiff K dx) ε) y₁ y₂ ≤
        polarizedEnergyTwo (fpuLinearMatrix (fpuDirichletLaplacian K dx) m)
          (fpuPolarization (fpuDirichletDiff K dx) ε) y₀ y₁) :=
  fpu_lieep_conservative_and_dissipative (fpuDirichletLaplacian_isSymm K dx)
    (posSemidef_neg_fpuDirichletLaplacian K dx) (fpuDirichletDiff K dx) m ε h y₀ y₁ y₂

end DirichletStencil

end Papers.arxiv_2104_12118
