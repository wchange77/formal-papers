module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Ollivier, "Which Features are Best for
   Successor Features?", arXiv:2502.10790 (v1), https://arxiv.org/abs/2502.10790. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10790.L2RhoAndLaplacian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Advantage Kernel, Feature Projectors, and Ky Fan Spectral Optimality

Defines the advantage kernel $\mathcal{A}_\pi$ (for $0 \le \gamma < 1$ and $\gamma = 1$), proves
constant rewards lie in its kernel, develops $L^2(\rho)$-orthonormal feature projectors $\Pi$,
and proves the Ky Fan spectral optimality characterization of successor features.

## Main declarations

- `Papers.arxiv_2502_10790.advCenterMatrix`, `Papers.arxiv_2502_10790.advWeightMatrix`,
  `Papers.arxiv_2502_10790.advantageKernel`, `Papers.arxiv_2502_10790.advantageKernelOne`.
- `Papers.arxiv_2502_10790.featureGram`, `Papers.arxiv_2502_10790.IsL2RhoOrthonormal`,
  `Papers.arxiv_2502_10790.l2RhoProjector`, `Papers.arxiv_2502_10790.constFeatureProj`.
- `Papers.arxiv_2502_10790.symKernel`, `Papers.arxiv_2502_10790.kernelEigenvalues`,
  `Papers.arxiv_2502_10790.optimalKernelFeatures`.

## Source correspondence

Corresponds to `whylowfreq.tex`, Section 5 (Definition 7 at `L842-872`,
Corollary 9 at `L936-952`, `L959-977`) and Proofs (Lemma 15 at `L1380-1405`, `L1459-1582`),
proved under standard Lean axioms.
-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2502_10790

section Helpers

private lemma l2RhoInner_self_eq_l2RhoNormSq {S A : Type*} [Fintype S] [Fintype A]
    (ρ f : S × A → ℝ) : l2RhoInner ρ f f = l2RhoNormSq ρ f := by
  simp only [l2RhoInner_def, l2RhoNormSq_def, sq, mul_assoc]
private lemma advInner_self_eq_advNormSq {S A : Type*} [Fintype S] [Fintype A] (ρ : S × A → ℝ)
    (π : Matrix S A ℝ) (f : S × A → ℝ) : advInner ρ π f f = advNormSq ρ π f := by
  rw [advInner_def, advNormSq_def, l2RhoInner_self_eq_l2RhoNormSq]
private lemma dotProduct_mulVec_symm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (x y : ι → ℝ) : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
private lemma eq_of_isSymm_of_dotProduct_mulVec_self_eq {ι : Type*} [Fintype ι]
    {M N : Matrix ι ι ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (h : ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (N *ᵥ x)) : M = N := by
  classical
  have hbilin : ∀ x y : ι → ℝ, x ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ (N *ᵥ y) := fun x y ↦ by
    have hxy := h (x + y); have hx := h x; have hy := h y
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at hxy
    rw [dotProduct_mulVec_symm hM x y, dotProduct_mulVec_symm hN x y] at hxy; linarith
  ext i j; simpa [Matrix.mulVec_single_one] using hbilin (Pi.single i 1) (Pi.single j 1)
private lemma isHermitian_iff_isSymm_real {ι : Type*} {M : Matrix ι ι ℝ} :
    M.IsHermitian ↔ M.IsSymm := by simp [Matrix.IsHermitian, Matrix.IsSymm]
private lemma mulVec_injective_of_linearIndependent {S A : Type*} {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun k : Fin d ↦ fun sa : S × A ↦ Φ sa k)) :
    Function.Injective Φ.mulVec := by
  intro u v huv
  have hsub : Φ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hcomb : ∑ k : Fin d, (u - v) k • (fun sa : S × A ↦ Φ sa k) = 0 := by
    ext sa; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hsub sa
  ext k; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (u - v) hcomb k)
private lemma quad_col_eq {ι κ : Type*} [Fintype ι] (Φ : Matrix ι κ ℝ) (K : Matrix ι ι ℝ)
    (i : κ) : (Φᵀ * K * Φ) i i = (fun x ↦ Φ x i) ⬝ᵥ (K *ᵥ fun x ↦ Φ x i) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

end Helpers

section AdvantageKernel

variable {S A : Type*} [DecidableEq S] [DecidableEq A]

/-- Action-centering projector matrix mapping `f` to `f(s, a) - ∑_{a'} π(a' | s) f(s, a')`. -/
def advCenterMatrix (π : Matrix S A ℝ) : Matrix (S × A) (S × A) ℝ :=
  1 - Matrix.of fun sa sa' ↦ if sa.1 = sa'.1 then π sa.1 sa'.2 else 0
/-- Definitional formula for `advCenterMatrix`. -/
lemma advCenterMatrix_def (π : Matrix S A ℝ) : advCenterMatrix π =
    1 - Matrix.of fun sa sa' ↦ if sa.1 = sa'.1 then π sa.1 sa'.2 else 0 := (rfl)
/-- Entrywise evaluation of `advCenterMatrix`. -/
@[simp, grind =] lemma advCenterMatrix_apply (π : Matrix S A ℝ) (sa sa' : S × A) :
    advCenterMatrix π sa sa' =
      (if sa = sa' then 1 else 0) - if sa.1 = sa'.1 then π sa.1 sa'.2 else 0 := by
  simp [advCenterMatrix, Matrix.one_apply]

variable [Fintype S] [Fintype A]

/-- Matrix-vector action `advCenterMatrix π *ᵥ f = advProjDiff π f`. -/
theorem advCenterMatrix_mulVec (π : Matrix S A ℝ) (f : S × A → ℝ) :
    advCenterMatrix π *ᵥ f = advProjDiff π f := by
  ext ⟨s, a⟩
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, advCenterMatrix_def, Pi.sub_apply,
    advProjDiff_def, policyAvg_def]
  congr 1; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'; simp [Ne.symm hs']
  · simp

/-- Quadratic advantage weight matrix `(advCenterMatrix π)ᵀ * diag(ρ) * advCenterMatrix π`. -/
def advWeightMatrix (ρ : S × A → ℝ) (π : Matrix S A ℝ) : Matrix (S × A) (S × A) ℝ :=
  (advCenterMatrix π)ᵀ * diagRho ρ * advCenterMatrix π
/-- Definitional formula for `advWeightMatrix`. -/
lemma advWeightMatrix_def (ρ : S × A → ℝ) (π : Matrix S A ℝ) :
    advWeightMatrix ρ π = (advCenterMatrix π)ᵀ * diagRho ρ * advCenterMatrix π := (rfl)
/-- Entrywise evaluation of `advWeightMatrix`. -/
@[simp, grind =] lemma advWeightMatrix_apply (ρ : S × A → ℝ) (π : Matrix S A ℝ) (i j : S × A) :
    advWeightMatrix ρ π i j = ∑ k : S × A, advCenterMatrix π k i * ρ k * advCenterMatrix π k j := by
  simp only [advWeightMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, diagRho_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
private lemma isSymm_advWeightMatrix (ρ : S × A → ℝ) (π : Matrix S A ℝ) :
    (advWeightMatrix ρ π).IsSymm := by
  rw [Matrix.IsSymm, advWeightMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, diagRho_transpose, Matrix.mul_assoc]
private lemma posSemidef_advWeightMatrix {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa)
    (π : Matrix S A ℝ) : (advWeightMatrix ρ π).PosSemidef := by
  have hdiag : (diagRho ρ).PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm_real.mpr (diagRho_transpose ρ)) fun x ↦ by
      rw [star_trivial, ← l2RhoInner_eq_dotProduct_diagRho_mulVec, l2RhoInner_self_eq_l2RhoNormSq]
      exact l2RhoNormSq_nonneg hρ x
  rw [advWeightMatrix_def]; simpa using hdiag.conjTranspose_mul_mul_same (advCenterMatrix π)
/-- Bilinear form identity `f ⬝ᵥ (advWeightMatrix ρ π *ᵥ g) = advInner ρ π f g`. -/
theorem dotProduct_advWeightMatrix_mulVec (ρ : S × A → ℝ) (π : Matrix S A ℝ)
    (f g : S × A → ℝ) : f ⬝ᵥ (advWeightMatrix ρ π *ᵥ g) = advInner ρ π f g := by
  rw [advWeightMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, advCenterMatrix_mulVec,
    advCenterMatrix_mulVec, ← l2RhoInner_eq_dotProduct_diagRho_mulVec, advInner_def]
/-- Variance-decomposition form `advWeightMatrix ρ π = diag(ρ) - πᵀ diag(ρ_S) π` for stationary
`ρ`. -/
theorem advWeightMatrix_eq_sub {P : S → A → S → ℝ} {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    {ρ : S × A → ℝ} (hstat : IsStationaryMeasure (stateActionTransition P π) ρ) :
    advWeightMatrix ρ π =
      diagRho ρ -
        (policyMatrix π)ᵀ * diagStateRho (stationaryStateMarginal ρ) * policyMatrix π := by
  refine eq_of_isSymm_of_dotProduct_mulVec_self_eq (isSymm_advWeightMatrix ρ π) ?_ fun f ↦ ?_
  · rw [Matrix.IsSymm, Matrix.transpose_sub, diagRho_transpose, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, diagStateRho_transpose, Matrix.mul_assoc]
  · rw [dotProduct_advWeightMatrix_mulVec, advInner_eq_quadratic hπ hstat f f]

/-- Advantage kernel `A_π = (Δ⁻¹)ᵀ * advWeightMatrix ρ π * Δ⁻¹` of policy `π` at discount `γ`. -/
noncomputable def advantageKernel (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ)
    (π : Matrix S A ℝ) : Matrix (S × A) (S × A) ℝ :=
  ((laplacian P γ π)⁻¹)ᵀ * advWeightMatrix ρ π * (laplacian P γ π)⁻¹
/-- Definitional formula for `advantageKernel`. -/
lemma advantageKernel_def (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ) (π : Matrix S A ℝ) :
    advantageKernel P ρ γ π =
      ((laplacian P γ π)⁻¹)ᵀ * advWeightMatrix ρ π * (laplacian P γ π)⁻¹ := (rfl)
/-- Entrywise evaluation of `advantageKernel`. -/
@[simp, grind =] lemma advantageKernel_apply (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ)
    (π : Matrix S A ℝ) (i j : S × A) : advantageKernel P ρ γ π i j =
      ∑ k : S × A, ∑ l : S × A,
        (laplacian P γ π)⁻¹ k i * advWeightMatrix ρ π k l * (laplacian P γ π)⁻¹ l j := by
  simp only [advantageKernel_def, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm
/-- Symmetry of `advantageKernel`. -/
theorem isSymm_advantageKernel (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ) (π : Matrix S A ℝ) :
    (advantageKernel P ρ γ π).IsSymm := by
  rw [Matrix.IsSymm, advantageKernel_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_advWeightMatrix ρ π).eq, Matrix.mul_assoc]
/-- Hermitian symmetry of `advantageKernel`. -/
theorem isHermitian_advantageKernel (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ)
    (π : Matrix S A ℝ) : (advantageKernel P ρ γ π).IsHermitian :=
  isHermitian_iff_isSymm_real.mpr (isSymm_advantageKernel P ρ γ π)
/-- Positive semidefiniteness of `advantageKernel` for nonnegative `ρ`. -/
theorem posSemidef_advantageKernel (P : S → A → S → ℝ) {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa)
    (γ : ℝ) (π : Matrix S A ℝ) : (advantageKernel P ρ γ π).PosSemidef := by
  rw [advantageKernel_def]
  simpa using (posSemidef_advWeightMatrix hρ π).conjTranspose_mul_mul_same (laplacian P γ π)⁻¹
/-- Explicit inverse-Laplacian formula `A_{π₀} = (Δ⁻¹)ᵀ (diag(ρ) - π₀ᵀ diag(ρ_S) π₀) Δ⁻¹`. -/
theorem advantageKernel_eq_inv_laplacian_sub {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {ρ : S × A → ℝ}
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ) (γ : ℝ) :
    advantageKernel P ρ γ π₀ = ((laplacian P γ π₀)⁻¹)ᵀ *
      (diagRho ρ - (policyMatrix π₀)ᵀ * diagStateRho (stationaryStateMarginal ρ) *
        policyMatrix π₀) * (laplacian P γ π₀)⁻¹ := by
  rw [advantageKernel_def, advWeightMatrix_eq_sub hπ₀ hstat]

section DiscountedProperties

variable {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (ρ : S × A → ℝ)
  {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
include hP hγ₀ hγ₁ hπ

/-- Polar bilinear identity `r₁ᵀ A_π r₂ = ⟨Q^π_{r₁}, Q^π_{r₂}⟩_A` for `0 ≤ γ < 1`. -/
theorem advantageKernel_bilinear_eq_advInner (r₁ r₂ : S → A → ℝ) :
    Function.uncurry r₁ ⬝ᵥ (advantageKernel P ρ γ π *ᵥ Function.uncurry r₂) =
      advInner ρ π (qValue P r₁ γ π) (qValue P r₂ γ π) := by
  rw [advantageKernel_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    ← qValue_eq_inv_laplacian_mulVec hP r₁ hγ₀ hγ₁ hπ,
    ← qValue_eq_inv_laplacian_mulVec hP r₂ hγ₀ hγ₁ hπ, dotProduct_advWeightMatrix_mulVec]
/-- Defining quadratic form identity `rᵀ A_π r = ‖A^π_r‖²_{L²(ρ)}` for `0 ≤ γ < 1`. -/
theorem advantageKernel_quadratic_eq_l2RhoNormSq (r : S → A → ℝ) :
    Function.uncurry r ⬝ᵥ (advantageKernel P ρ γ π *ᵥ Function.uncurry r) =
      l2RhoNormSq ρ (advantageFunction P r γ π) := by
  rw [advantageKernel_bilinear_eq_advInner hP ρ hγ₀ hγ₁ hπ r r, advInner_self_eq_advNormSq,
    advNormSq_qValue hP ρ r hγ₀ hγ₁ hπ]
/-- Uniqueness of the symmetric matrix representing `r ↦ ‖A^π_r‖²_{L²(ρ)}`. -/
theorem advantageKernel_unique {M : Matrix (S × A) (S × A) ℝ} (hM : M.IsSymm)
    (hquad : ∀ r : S → A → ℝ, Function.uncurry r ⬝ᵥ (M *ᵥ Function.uncurry r) =
      l2RhoNormSq ρ (advantageFunction P r γ π)) : M = advantageKernel P ρ γ π := by
  refine eq_of_isSymm_of_dotProduct_mulVec_self_eq hM (isSymm_advantageKernel P ρ γ π) fun x ↦ ?_
  rw [← Function.uncurry_curry x, hquad (Function.curry x),
    advantageKernel_quadratic_eq_l2RhoNormSq hP ρ hγ₀ hγ₁ hπ (Function.curry x)]
/-- Constant vectors lie in the right kernel of `advantageKernel` for `0 ≤ γ < 1`. -/
theorem advantageKernel_mulVec_one : advantageKernel P ρ γ π *ᵥ (1 : S × A → ℝ) = 0 := by
  have hq1 : (laplacian P γ π)⁻¹ *ᵥ (1 : S × A → ℝ) = fun _ ↦ (1 - γ)⁻¹ := by
    change (laplacian P γ π)⁻¹ *ᵥ Function.uncurry (fun _ _ ↦ (1 : ℝ)) = _
    rw [← qValue_eq_inv_laplacian_mulVec hP _ hγ₀ hγ₁ hπ]
    ext sa; exact qValue_const_one hP hγ₀ hγ₁ hπ sa
  have hcenter : advCenterMatrix π *ᵥ (fun _ : S × A ↦ (1 - γ)⁻¹) = 0 := by
    rw [advCenterMatrix_mulVec, advProjDiff_const π hπ]
  rw [advantageKernel_def, advWeightMatrix_def]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hq1, hcenter, Matrix.mulVec_zero]
/-- Constant vectors lie in the left kernel of `advantageKernel` for `0 ≤ γ < 1`. -/
theorem vecMul_one_advantageKernel : (1 : S × A → ℝ) ᵥ* advantageKernel P ρ γ π = 0 := by
  rw [← Matrix.mulVec_transpose, (isSymm_advantageKernel P ρ γ π).eq,
    advantageKernel_mulVec_one hP ρ hγ₀ hγ₁ hπ]

end DiscountedProperties

section AdvantageKernelOne

variable [Nonempty S] [Nonempty A] {P : S → A → S → ℝ} {π₀ : Matrix S A ℝ}
  (hP : IsMDPTransitionKernel P) (hπ₀ : IsStochasticMatrix π₀)
  (hIrr : (stateActionTransition P π₀).IsIrreducible)

/-- Undiscounted (`γ = 1`) advantage kernel constructed via `laplacianOneInv`. -/
noncomputable def advantageKernelOne : Matrix (S × A) (S × A) ℝ :=
  (laplacianOneInv hP hπ₀ hIrr)ᵀ *
    advWeightMatrix (stationaryDist hP hπ₀ hIrr) π₀ * laplacianOneInv hP hπ₀ hIrr
/-- Definitional formula for `advantageKernelOne`. -/
lemma advantageKernelOne_def : advantageKernelOne hP hπ₀ hIrr = (laplacianOneInv hP hπ₀ hIrr)ᵀ *
    advWeightMatrix (stationaryDist hP hπ₀ hIrr) π₀ * laplacianOneInv hP hπ₀ hIrr := (rfl)
/-- Entrywise evaluation of `advantageKernelOne`. -/
@[simp, grind =] lemma advantageKernelOne_apply (i j : S × A) :
    advantageKernelOne hP hπ₀ hIrr i j = ∑ k : S × A, ∑ l : S × A,
      laplacianOneInv hP hπ₀ hIrr k i * advWeightMatrix (stationaryDist hP hπ₀ hIrr) π₀ k l *
        laplacianOneInv hP hπ₀ hIrr l j := by
  simp only [advantageKernelOne_def, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm
/-- Symmetry of `advantageKernelOne`. -/
theorem isSymm_advantageKernelOne : (advantageKernelOne hP hπ₀ hIrr).IsSymm := by
  rw [Matrix.IsSymm, advantageKernelOne_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_advWeightMatrix _ π₀).eq, Matrix.mul_assoc]
/-- Hermitian symmetry of `advantageKernelOne`. -/
theorem isHermitian_advantageKernelOne : (advantageKernelOne hP hπ₀ hIrr).IsHermitian :=
  isHermitian_iff_isSymm_real.mpr (isSymm_advantageKernelOne hP hπ₀ hIrr)
/-- Positive semidefiniteness of `advantageKernelOne`. -/
theorem posSemidef_advantageKernelOne : (advantageKernelOne hP hπ₀ hIrr).PosSemidef := by
  rw [advantageKernelOne_def]
  simpa using (posSemidef_advWeightMatrix (fun sa ↦ (stationaryDist_pos hP hπ₀ hIrr sa).le)
    π₀).conjTranspose_mul_mul_same (laplacianOneInv hP hπ₀ hIrr)
/-- Constant vectors lie in the kernel of `advantageKernelOne`. -/
theorem advantageKernelOne_mulVec_one : advantageKernelOne hP hπ₀ hIrr *ᵥ (1 : S × A → ℝ) = 0 := by
  rw [advantageKernelOne_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    laplacianOneInv_mulVec_one hP hπ₀ hIrr, Matrix.mulVec_zero, Matrix.mulVec_zero]
/-- Quadratic form identity `r ⬝ᵥ (advantageKernelOne *ᵥ r) = ‖Q^{π₀}_r‖_A²` at `γ = 1`. -/
theorem advantageKernelOne_quadratic_eq (r : S × A → ℝ) :
    r ⬝ᵥ (advantageKernelOne hP hπ₀ hIrr *ᵥ r) =
      advNormSq (stationaryDist hP hπ₀ hIrr) π₀ (qValueOne hP hπ₀ hIrr (Function.curry r)) := by
  rw [advantageKernelOne_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_advWeightMatrix_mulVec,
    qValueOne_def, Function.uncurry_curry r, advInner_self_eq_advNormSq]

end AdvantageKernelOne

end AdvantageKernel

section FeatureMatricesAndProjector

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- Feature Gram matrix `Φᵀ * diag(ρ) * Φ` in `L²(ρ)`. -/
def featureGram (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := Φᵀ * diagRho ρ * Φ
/-- Definitional formula for `featureGram`. -/
lemma featureGram_def (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) :
    featureGram ρ Φ = Φᵀ * diagRho ρ * Φ := (rfl)
/-- Entrywise evaluation of `featureGram` as pairwise `L²(ρ)` inner products. -/
@[simp, grind =] lemma featureGram_apply (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ)
    (i j : Fin d) : featureGram ρ Φ i j = l2RhoInner ρ (fun sa ↦ Φ sa i) (fun sa ↦ Φ sa j) := by
  simp only [featureGram_def, Matrix.mul_apply, Matrix.transpose_apply, diagRho_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, l2RhoInner_def]
  refine Finset.sum_congr rfl fun sa _ ↦ by ring

/-- Orthonormality of the columns of `Φ` in `L²(ρ)`: `Φᵀ * diag(ρ) * Φ = I`. -/
def IsL2RhoOrthonormal (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) : Prop :=
  featureGram ρ Φ = 1
/-- Definitional formula for `IsL2RhoOrthonormal`. -/
lemma isL2RhoOrthonormal_def (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) :
    IsL2RhoOrthonormal ρ Φ = (featureGram ρ Φ = 1) := (rfl)
/-- Simp characterization of `IsL2RhoOrthonormal`. -/
@[simp, grind =] lemma isL2RhoOrthonormal_iff (ρ : S × A → ℝ) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) : IsL2RhoOrthonormal ρ Φ ↔ featureGram ρ Φ = 1 := Iff.rfl
/-- Columnwise `L²(ρ)` inner-product characterization of `IsL2RhoOrthonormal`. -/
theorem isL2RhoOrthonormal_iff_l2RhoInner (ρ : S × A → ℝ) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) : IsL2RhoOrthonormal ρ Φ ↔ ∀ i j : Fin d,
      l2RhoInner ρ (fun sa ↦ Φ sa i) (fun sa ↦ Φ sa j) = if i = j then 1 else 0 := by
  rw [isL2RhoOrthonormal_iff, ← Matrix.ext_iff]; simp [Matrix.one_apply]
private lemma orthonormal_diagRhoSqrt_mulVec {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsL2RhoOrthonormal ρ Φ) :
    Orthonormal ℝ (fun i : Fin d ↦
      WithLp.toLp 2 (diagRhoSqrt ρ *ᵥ fun sa ↦ Φ sa i) : Fin d → EuclideanSpace ℝ (S × A)) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, diagRhoSqrt_transpose,
    Matrix.vecMul_vecMul, diagRhoSqrt_mul_diagRhoSqrt hρ, ← Matrix.dotProduct_mulVec,
    ← l2RhoInner_eq_dotProduct_diagRho_mulVec]
  exact (isL2RhoOrthonormal_iff_l2RhoInner ρ Φ).mp hΦ i j
/-- Columns of an `L²(ρ)`-orthonormal feature matrix are linearly independent. -/
theorem linearIndependent_of_isL2RhoOrthonormal {ρ : S × A → ℝ} {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsL2RhoOrthonormal ρ Φ) :
    LinearIndependent ℝ (fun k : Fin d ↦ fun sa : S × A ↦ Φ sa k) := by
  rw [Fintype.linearIndependent_iff]; intro w hw
  have hmul : Φ *ᵥ w = 0 := by
    ext sa; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hw sa
  have hw0 : w = 0 := by
    rw [← Matrix.one_mulVec w, ← hΦ, featureGram_def, ← Matrix.mulVec_mulVec w (Φᵀ * diagRho ρ) Φ,
      hmul, Matrix.mulVec_zero]
  exact fun k ↦ congrFun hw0 k
/-- An `L²(ρ)`-orthonormal feature matrix has at most `|S × A|` columns. -/
theorem card_le_of_isL2RhoOrthonormal {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsL2RhoOrthonormal ρ Φ) :
    d ≤ Fintype.card (S × A) := by
  have hw := orthonormal_diagRhoSqrt_mulVec (fun sa ↦ (hρ sa).le) hΦ
  simpa [finrank_euclideanSpace] using hw.linearIndependent.fintype_card_le_finrank

/-- Orthogonal projector `Π = Φ * (Φᵀ diag(ρ) Φ)⁻¹ * Φᵀ * diag(ρ)` in `L²(ρ)`. -/
noncomputable def l2RhoProjector (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) :
    Matrix (S × A) (S × A) ℝ := Φ * (featureGram ρ Φ)⁻¹ * Φᵀ * diagRho ρ
/-- Definitional formula for `l2RhoProjector`. -/
lemma l2RhoProjector_def (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) :
    l2RhoProjector ρ Φ = Φ * (featureGram ρ Φ)⁻¹ * Φᵀ * diagRho ρ := (rfl)
/-- Entrywise evaluation of `l2RhoProjector`. -/
@[simp, grind =] lemma l2RhoProjector_apply (ρ : S × A → ℝ) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) (i j : S × A) : l2RhoProjector ρ Φ i j =
      (∑ k : Fin d, ∑ l : Fin d, Φ i k * (featureGram ρ Φ)⁻¹ k l * Φ j l) * ρ j := by
  simp only [l2RhoProjector_def, Matrix.mul_apply, Matrix.transpose_apply, diagRho_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  rw [Finset.sum_comm]
/-- Simplified projector formula `Π = Φ * Φᵀ * diag(ρ)` for `L²(ρ)`-orthonormal features. -/
theorem l2RhoProjector_of_orthonormal {ρ : S × A → ℝ} {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : IsL2RhoOrthonormal ρ Φ) : l2RhoProjector ρ Φ = Φ * Φᵀ * diagRho ρ := by
  rw [l2RhoProjector_def, hΦ, Matrix.inv_eq_right_inv (Matrix.one_mul 1), Matrix.mul_one]
/-- Self-adjointness `Π* = Π` of `l2RhoProjector` in `L²(ρ)`. -/
theorem l2RhoAdjoint_l2RhoProjector {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ} : l2RhoAdjoint ρ (l2RhoProjector ρ Φ) = l2RhoProjector ρ Φ := by
  have hGinv_symm : ((featureGram ρ Φ)⁻¹)ᵀ = (featureGram ρ Φ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, featureGram_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, diagRho_transpose, Matrix.mul_assoc]
  rw [l2RhoAdjoint_def, l2RhoProjector_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, diagRho_transpose, hGinv_symm]
  simp only [← Matrix.mul_assoc, diagRhoInv_mul_diagRho fun sa ↦ (hρ sa).ne', Matrix.one_mul]

section LinearIndependentFeatures

variable {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
  (hli : LinearIndependent ℝ (fun k : Fin d ↦ fun sa : S × A ↦ Φ sa k))
include hρ hli

/-- Positive definiteness of `featureGram ρ Φ` for positive `ρ` and linearly independent `Φ`. -/
theorem featureGram_posDef : (featureGram ρ Φ).PosDef := by
  have hdiag : (diagRho ρ).PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm_real.mpr (diagRho_transpose ρ)) fun x hx ↦ by
      rw [star_trivial, ← l2RhoInner_eq_dotProduct_diagRho_mulVec, l2RhoInner_self_eq_l2RhoNormSq]
      exact lt_of_le_of_ne (l2RhoNormSq_nonneg (fun sa ↦ (hρ sa).le) x)
        (Ne.symm ((l2RhoNormSq_eq_zero_iff hρ).not.mpr hx))
  rw [featureGram_def]
  simpa using hdiag.conjTranspose_mul_mul_same (mulVec_injective_of_linearIndependent hli)
/-- Invertibility of `featureGram ρ Φ` for positive `ρ` and linearly independent `Φ`. -/
theorem isUnit_featureGram : IsUnit (featureGram ρ Φ) := (featureGram_posDef hρ hli).isUnit
/-- Idempotence `Π * Π = Π` of `l2RhoProjector` for linearly independent features. -/
theorem l2RhoProjector_mul_self :
    l2RhoProjector ρ Φ * l2RhoProjector ρ Φ = l2RhoProjector ρ Φ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_featureGram hρ hli)
  calc l2RhoProjector ρ Φ * l2RhoProjector ρ Φ
      = Φ * ((featureGram ρ Φ)⁻¹ * (Φᵀ * diagRho ρ * Φ)) *
          (featureGram ρ Φ)⁻¹ * Φᵀ * diagRho ρ := by
          simp only [l2RhoProjector_def, Matrix.mul_assoc]
    _ = l2RhoProjector ρ Φ := by
          rw [← featureGram_def, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, l2RhoProjector_def]
/-- The trace of `l2RhoProjector ρ Φ` equals `d`. -/
theorem trace_l2RhoProjector : (l2RhoProjector ρ Φ).trace = (d : ℝ) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_featureGram hρ hli)
  rw [l2RhoProjector_def, Matrix.mul_assoc (Φ * _), Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← featureGram_def, Matrix.mul_nonsing_inv _ hdet, Matrix.trace_one, Fintype.card_fin]
/-- The trace of the complementary projector `I - Π` equals `|S × A| - d`. -/
theorem trace_one_sub_l2RhoProjector :
    ((1 : Matrix (S × A) (S × A) ℝ) - l2RhoProjector ρ Φ).trace =
      (Fintype.card (S × A) : ℝ) - (d : ℝ) := by
  rw [Matrix.trace_sub, Matrix.trace_one, trace_l2RhoProjector hρ hli]
/-- Orthogonal-complement identity `(I - Π) * diag(ρ)⁻¹ * (I - Π)ᵀ = (I - Π) * diag(ρ)⁻¹`. -/
theorem one_sub_l2RhoProjector_diagRhoInv_mul_transpose :
    (1 - l2RhoProjector ρ Φ) * diagRhoInv ρ * (1 - l2RhoProjector ρ Φ)ᵀ =
      (1 - l2RhoProjector ρ Φ) * diagRhoInv ρ := by
  have hadj : diagRhoInv ρ * (l2RhoProjector ρ Φ)ᵀ = l2RhoProjector ρ Φ * diagRhoInv ρ := by
    calc diagRhoInv ρ * (l2RhoProjector ρ Φ)ᵀ
        = l2RhoAdjoint ρ (l2RhoProjector ρ Φ) * diagRhoInv ρ := by
            simp only [l2RhoAdjoint_def, Matrix.mul_assoc,
              diagRho_mul_diagRhoInv fun sa ↦ (hρ sa).ne', Matrix.mul_one]
      _ = l2RhoProjector ρ Φ * diagRhoInv ρ := by rw [l2RhoAdjoint_l2RhoProjector hρ]
  have hidem : (1 - l2RhoProjector ρ Φ) * (1 - l2RhoProjector ρ Φ) = 1 - l2RhoProjector ρ Φ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      l2RhoProjector_mul_self hρ hli, sub_self, sub_zero]
  calc (1 - l2RhoProjector ρ Φ) * diagRhoInv ρ * (1 - l2RhoProjector ρ Φ)ᵀ
      = (1 - l2RhoProjector ρ Φ) * (diagRhoInv ρ - l2RhoProjector ρ Φ * diagRhoInv ρ) := by
          rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_assoc, Matrix.mul_sub,
            Matrix.mul_one, hadj]
    _ = ((1 - l2RhoProjector ρ Φ) * (1 - l2RhoProjector ρ Φ)) * diagRhoInv ρ := by
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
    _ = (1 - l2RhoProjector ρ Φ) * diagRhoInv ρ := by rw [hidem]

end LinearIndependentFeatures

/-- Trace identity `Tr(K * Π * diag(ρ)⁻¹) = Tr(Φᵀ * K * Φ)` for `L²(ρ)`-orthonormal features. -/
theorem trace_mul_l2RhoProjector_diagRhoInv {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsL2RhoOrthonormal ρ Φ)
    (K : Matrix (S × A) (S × A) ℝ) :
    (K * l2RhoProjector ρ Φ * diagRhoInv ρ).trace = (Φᵀ * K * Φ).trace := by
  calc (K * l2RhoProjector ρ Φ * diagRhoInv ρ).trace = ((K * Φ) * Φᵀ).trace := by
          rw [l2RhoProjector_of_orthonormal hΦ]
          simp only [Matrix.mul_assoc, diagRho_mul_diagRhoInv fun sa ↦ (hρ sa).ne', Matrix.mul_one]
    _ = (Φᵀ * K * Φ).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- Projection `ϕ_cst = Π 1` of the constant reward `1` onto the column span of `Φ` in `L²(ρ)`. -/
noncomputable def constFeatureProj (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) :
    S × A → ℝ := l2RhoProjector ρ Φ *ᵥ 1
/-- Definitional formula for `constFeatureProj`. -/
lemma constFeatureProj_def (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) :
    constFeatureProj ρ Φ = l2RhoProjector ρ Φ *ᵥ 1 := (rfl)
/-- Pointwise evaluation of `constFeatureProj`. -/
@[simp, grind =] lemma constFeatureProj_apply (ρ : S × A → ℝ) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) (sa : S × A) :
    constFeatureProj ρ Φ sa = (l2RhoProjector ρ Φ *ᵥ 1) sa := (rfl)
private lemma constFeatureProj_eq_sum_of_orthonormal {ρ : S × A → ℝ} {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsL2RhoOrthonormal ρ Φ) :
    constFeatureProj ρ Φ = ∑ i : Fin d, l2RhoInner ρ 1 (fun sa ↦ Φ sa i) • (fun sa ↦ Φ sa i) := by
  ext sa
  rw [constFeatureProj_def, l2RhoProjector_of_orthonormal hΦ, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, diagRho_apply, Pi.one_apply, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, l2RhoInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring

end FeatureMatricesAndProjector

section SpectralAndKyFanOptimality

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- Euclidean-symmetrized kernel `diag(ρ)^{-1/2} * K * diag(ρ)^{-1/2}`. -/
noncomputable def symKernel (ρ : S × A → ℝ) (K : Matrix (S × A) (S × A) ℝ) :
    Matrix (S × A) (S × A) ℝ := diagRhoInvSqrt ρ * K * diagRhoInvSqrt ρ
/-- Definitional formula for `symKernel`. -/
lemma symKernel_def (ρ : S × A → ℝ) (K : Matrix (S × A) (S × A) ℝ) :
    symKernel ρ K = diagRhoInvSqrt ρ * K * diagRhoInvSqrt ρ := (rfl)
/-- Entrywise evaluation of `symKernel`. -/
@[simp, grind =] lemma symKernel_apply (ρ : S × A → ℝ) (K : Matrix (S × A) (S × A) ℝ)
    (i j : S × A) : symKernel ρ K i j = (Real.sqrt (ρ i))⁻¹ * K i j * (Real.sqrt (ρ j))⁻¹ := by
  simp [symKernel_def, Matrix.mul_apply]
/-- Hermitian symmetry of `symKernel ρ K` whenever `K` is Hermitian. -/
theorem isHermitian_symKernel (ρ : S × A → ℝ) {K : Matrix (S × A) (S × A) ℝ}
    (hK : K.IsHermitian) : (symKernel ρ K).IsHermitian := by
  rw [isHermitian_iff_isSymm_real] at hK ⊢
  rw [Matrix.IsSymm, symKernel_def, Matrix.transpose_mul, Matrix.transpose_mul,
    diagRhoInvSqrt_transpose, hK.eq, Matrix.mul_assoc]
/-- Self-adjointness of `diag(ρ)⁻¹ * K` in `L²(ρ)` for symmetric `K`. -/
theorem l2RhoAdjoint_diagRhoInv_mul {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
    {K : Matrix (S × A) (S × A) ℝ} (hK : K.IsHermitian) :
    l2RhoAdjoint ρ (diagRhoInv ρ * K) = diagRhoInv ρ * K := by
  rw [l2RhoAdjoint_def, Matrix.transpose_mul, diagRhoInv_transpose,
    (isHermitian_iff_isSymm_real.mp hK).eq, Matrix.mul_assoc, Matrix.mul_assoc,
    diagRhoInv_mul_diagRho fun sa ↦ (hρ sa).ne', Matrix.mul_one]
/-- Equality of characteristic polynomials `charpoly (diag(ρ)⁻¹ * K) = charpoly (symKernel ρ K)`. -/
theorem charpoly_diagRhoInv_mul_eq {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
    (K : Matrix (S × A) (S × A) ℝ) : (diagRhoInv ρ * K).charpoly = (symKernel ρ K).charpoly := by
  rw [← diagRhoInvSqrt_mul_diagRhoInvSqrt fun sa ↦ (hρ sa).le, Matrix.mul_assoc,
    Matrix.charpoly_mul_comm, symKernel_def]
/-- Equality of real spectra `spectrum ℝ (diag(ρ)⁻¹ * K) = spectrum ℝ (symKernel ρ K)`. -/
theorem spectrum_diagRhoInv_mul_eq {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
    (K : Matrix (S × A) (S × A) ℝ) :
    spectrum ℝ (diagRhoInv ρ * K) = spectrum ℝ (symKernel ρ K) := by
  ext μ; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_diagRhoInv_mul_eq hρ K]
/-- Eigenvector correspondence between `diag(ρ)⁻¹ * K` and `symKernel ρ K` via `diag(ρ)^{1/2}`. -/
theorem eigenvector_diagRhoInv_mul_iff {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
    (K : Matrix (S × A) (S × A) ℝ) (v : S × A → ℝ) (μ : ℝ) :
    (diagRhoInv ρ * K) *ᵥ v = μ • v ↔
      symKernel ρ K *ᵥ (diagRhoSqrt ρ *ᵥ v) = μ • (diagRhoSqrt ρ *ᵥ v) := by
  have hmul : symKernel ρ K *ᵥ (diagRhoSqrt ρ *ᵥ v) = (diagRhoInvSqrt ρ * K) *ᵥ v := by
    rw [symKernel_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      diagRhoInvSqrt_mul_diagRhoSqrt hρ, Matrix.mul_one]
  rw [hmul]; constructor <;> intro hv
  · calc (diagRhoInvSqrt ρ * K) *ᵥ v = (diagRhoSqrt ρ * diagRhoInv ρ * K) *ᵥ v := by
          rw [← diagRhoInvSqrt_mul_diagRhoInvSqrt fun sa ↦ (hρ sa).le, ← Matrix.mul_assoc,
            diagRhoSqrt_mul_diagRhoInvSqrt hρ, Matrix.one_mul]
      _ = μ • (diagRhoSqrt ρ *ᵥ v) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  · calc (diagRhoInv ρ * K) *ᵥ v = diagRhoInvSqrt ρ *ᵥ ((diagRhoInvSqrt ρ * K) *ᵥ v) := by
          rw [← diagRhoInvSqrt_mul_diagRhoInvSqrt fun sa ↦ (hρ sa).le, Matrix.mul_assoc,
            Matrix.mulVec_mulVec]
      _ = μ • v := by
          rw [hv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, diagRhoInvSqrt_mul_diagRhoSqrt hρ,
            Matrix.one_mulVec]
/-- Bilinear Rayleigh identity `⟨f, (diag(ρ)⁻¹ * K) g⟩_{L²(ρ)} = f ⬝ᵥ (K *ᵥ g)`. -/
theorem l2RhoInner_diagRhoInv_mul_mulVec {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
    (K : Matrix (S × A) (S × A) ℝ) (f g : S × A → ℝ) :
    l2RhoInner ρ f ((diagRhoInv ρ * K) *ᵥ g) = f ⬝ᵥ (K *ᵥ g) := by
  rw [l2RhoInner_eq_dotProduct_diagRho_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    diagRho_mul_diagRhoInv fun sa ↦ (hρ sa).ne', Matrix.one_mul]

/-- Decreasingly sorted eigenvalues `λ_0 ≥ λ_1 ≥ …` of `diag(ρ)⁻¹ * K`. -/
noncomputable def kernelEigenvalues (ρ : S × A → ℝ) {K : Matrix (S × A) (S × A) ℝ}
    (hK : K.IsHermitian) : Fin (Fintype.card (S × A)) → ℝ :=
  (isHermitian_symKernel ρ hK).eigenvalues₀
/-- Definitional formula for `kernelEigenvalues`. -/
lemma kernelEigenvalues_def (ρ : S × A → ℝ) {K : Matrix (S × A) (S × A) ℝ}
    (hK : K.IsHermitian) : kernelEigenvalues ρ hK = (isHermitian_symKernel ρ hK).eigenvalues₀ :=
  (rfl)
/-- Indexwise evaluation of `kernelEigenvalues`. -/
@[simp, grind =] lemma kernelEigenvalues_apply (ρ : S × A → ℝ) {K : Matrix (S × A) (S × A) ℝ}
    (hK : K.IsHermitian) (i : Fin (Fintype.card (S × A))) :
    kernelEigenvalues ρ hK i = (isHermitian_symKernel ρ hK).eigenvalues₀ i := (rfl)
/-- Antitonicity `i ≤ j → λ_j ≤ λ_i` of `kernelEigenvalues`. -/
theorem kernelEigenvalues_antitone (ρ : S × A → ℝ) {K : Matrix (S × A) (S × A) ℝ}
    (hK : K.IsHermitian) : Antitone (kernelEigenvalues ρ hK) :=
  (isHermitian_symKernel ρ hK).eigenvalues₀_antitone

/-- **Ky Fan trace inequality** in `L²(ρ)`: for any `L²(ρ)`-orthonormal `d`-column feature matrix
`Φ`, `Tr(Φᵀ K Φ)` is at most the sum of the `d` largest eigenvalues of `diag(ρ)⁻¹ K`. -/
theorem trace_orthonormal_quad_le_sum_kernelEigenvalues {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
    {K : Matrix (S × A) (S × A) ℝ} (hK : K.IsHermitian) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : IsL2RhoOrthonormal ρ Φ) : (Φᵀ * K * Φ).trace ≤
      ∑ i : Fin d, kernelEigenvalues ρ hK (Fin.castLE (card_le_of_isL2RhoOrthonormal hρ hΦ) i) := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symKernel ρ hK)
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (S × A)) = Fintype.card (S × A) :=
    finrank_euclideanSpace
  let w : Fin d → EuclideanSpace ℝ (S × A) :=
    fun i ↦ WithLp.toLp 2 (diagRhoSqrt ρ *ᵥ fun sa ↦ Φ sa i)
  have hky := hT.sum_re_inner_apply_self_le_sum_eigenvalues hn
    (orthonormal_diagRhoSqrt_mulVec (fun sa ↦ (hρ sa).le) hΦ)
  have hlhs : ∑ i : Fin d, RCLike.re (inner ℝ (Matrix.toEuclideanLin (symKernel ρ K) (w i))
        (w i)) = (Φᵀ * K * Φ).trace := by
    rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change inner ℝ (Matrix.toEuclideanLin (symKernel ρ K) (w i)) (w i) = (Φᵀ * K * Φ) i i
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (diagRhoSqrt ρ *ᵥ fun sa ↦ Φ sa i) ⬝ᵥ
      (symKernel ρ K *ᵥ (diagRhoSqrt ρ *ᵥ fun sa ↦ Φ sa i)) = (Φᵀ * K * Φ) i i
    rw [symKernel_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      diagRhoInvSqrt_mul_diagRhoSqrt hρ, Matrix.mul_one, ← Matrix.mulVec_mulVec, dotProduct_comm,
      Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, diagRhoInvSqrt_transpose,
      Matrix.vecMul_vecMul, diagRhoInvSqrt_mul_diagRhoSqrt hρ, Matrix.vecMul_one, dotProduct_comm,
      quad_col_eq]
  let hd := card_le_of_isL2RhoOrthonormal hρ hΦ
  have hrhs : (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (S × A)) ↦
        (j : ℕ) < Fintype.card (Fin d)), hT.eigenvalues hn j) =
      ∑ i : Fin d, kernelEigenvalues ρ hK (Fin.castLE hd i) := by
    refine (Finset.sum_bij (fun (i : Fin d) _ ↦ Fin.castLE hd i) ?_ ?_ ?_ ?_).symm
    · intro i _; simp [i.isLt]
    · intro i₁ _ i₂ _ h; exact Fin.castLE_injective hd h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, Fintype.card_fin, true_and] at hj
      exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; rfl
  linarith

/-- Rayleigh quotient upper bound `(xᵀ K x) / ‖x‖²_{L²(ρ)} ≤ λ_0` for all `x ≠ 0`. -/
theorem rayleigh_le_top_kernelEigenvalue [Nonempty S] [Nonempty A] {ρ : S × A → ℝ}
    (hρ : ∀ sa, 0 < ρ sa) {K : Matrix (S × A) (S × A) ℝ} (hK : K.IsHermitian)
    {x : S × A → ℝ} (hx : x ≠ 0) :
    (x ⬝ᵥ (K *ᵥ x)) / l2RhoNormSq ρ x ≤ kernelEigenvalues ρ hK ⟨0, Fintype.card_pos⟩ := by
  have hnorm_pos : 0 < l2RhoNormSq ρ x := lt_of_le_of_ne
    (l2RhoNormSq_nonneg (fun sa ↦ (hρ sa).le) x)
    (Ne.symm ((l2RhoNormSq_eq_zero_iff hρ).not.mpr hx))
  let c : ℝ := (Real.sqrt (l2RhoNormSq ρ x))⁻¹
  let Φ : Matrix (S × A) (Fin 1) ℝ := Matrix.of fun sa _ ↦ c * x sa
  have hΦ : IsL2RhoOrthonormal ρ Φ := by
    rw [isL2RhoOrthonormal_iff_l2RhoInner]; intro i j; fin_cases i; fin_cases j
    simp only [↓reduceIte, Φ, Matrix.of_apply]
    have hsc : (fun sa ↦ c * x sa) = c • x := rfl
    rw [hsc, l2RhoInner_smul_left, l2RhoInner_smul_right, l2RhoInner_self_eq_l2RhoNormSq,
      ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
  have htr : (Φᵀ * K * Φ).trace = (x ⬝ᵥ (K *ᵥ x)) / l2RhoNormSq ρ x := by
    rw [Matrix.trace, Fin.sum_univ_one]; change (Φᵀ * K * Φ) 0 0 = _
    have hcol : (fun sa ↦ Φ sa 0) = c • x := rfl
    have hc2 : c * c = (l2RhoNormSq ρ x)⁻¹ := by
      dsimp only [c]; rw [← mul_inv, Real.mul_self_sqrt hnorm_pos.le]
    rw [quad_col_eq, hcol, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, hc2, inv_mul_eq_div]
  have hle := trace_orthonormal_quad_le_sum_kernelEigenvalues hρ hK hΦ
  rw [htr, Fin.sum_univ_one] at hle; exact hle

section OptimalFeaturesDef

variable (ρ : S × A → ℝ) {K : Matrix (S × A) (S × A) ℝ} (hK : K.IsHermitian)
  {d : ℕ} (hd : d ≤ Fintype.card (S × A))

/-- Optimal top-`d` feature matrix from the top `d` eigenvectors of `symKernel ρ K`. -/
noncomputable def optimalKernelFeatures : Matrix (S × A) (Fin d) ℝ :=
  Matrix.of fun sa i ↦ (diagRhoInvSqrt ρ *ᵥ WithLp.ofLp
    (((Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symKernel ρ hK)).eigenvectorBasis
      finrank_euclideanSpace) (Fin.castLE hd i))) sa
/-- Definitional formula for `optimalKernelFeatures`. -/
lemma optimalKernelFeatures_def : optimalKernelFeatures ρ hK hd = Matrix.of fun sa i ↦
    (diagRhoInvSqrt ρ *ᵥ WithLp.ofLp (((Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_symKernel ρ hK)).eigenvectorBasis finrank_euclideanSpace) (Fin.castLE hd i)))
      sa := (rfl)
/-- Entrywise evaluation of `optimalKernelFeatures`. -/
@[simp, grind =] lemma optimalKernelFeatures_apply (sa : S × A) (i : Fin d) :
    optimalKernelFeatures ρ hK hd sa i = (diagRhoInvSqrt ρ *ᵥ WithLp.ofLp
      (((Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symKernel ρ hK)).eigenvectorBasis
        finrank_euclideanSpace) (Fin.castLE hd i))) sa := (rfl)

end OptimalFeaturesDef

/-- Trace identity `Tr(Φᵀ K Φ) = ∑ i, μ i` for `L²(ρ)`-orthonormal eigenvectors of `diag(ρ)⁻¹ K`. -/
theorem trace_quad_of_orthonormal_eigenvectors {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
    {K : Matrix (S × A) (S × A) ℝ} {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : IsL2RhoOrthonormal ρ Φ) {μ : Fin d → ℝ}
    (heig : ∀ i : Fin d, (diagRhoInv ρ * K) *ᵥ (fun sa ↦ Φ sa i) = μ i • (fun sa ↦ Φ sa i)) :
    (Φᵀ * K * Φ).trace = ∑ i : Fin d, μ i := by
  rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Φᵀ * K * Φ) i i = μ i
  rw [quad_col_eq, ← l2RhoInner_diagRhoInv_mul_mulVec hρ K, heig i, l2RhoInner_smul_right,
    (isL2RhoOrthonormal_iff_l2RhoInner ρ Φ).mp hΦ i i]; simp

section OptimalFeaturesProperties

variable {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {K : Matrix (S × A) (S × A) ℝ}
  (hK : K.IsHermitian) {d : ℕ} (hd : d ≤ Fintype.card (S × A))
include hρ

/-- `optimalKernelFeatures` is `L²(ρ)`-orthonormal. -/
theorem isL2RhoOrthonormal_optimalKernelFeatures :
    IsL2RhoOrthonormal ρ (optimalKernelFeatures ρ hK hd) := by
  let b := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_symKernel ρ hK)).eigenvectorBasis finrank_euclideanSpace
  rw [isL2RhoOrthonormal_iff_l2RhoInner]; intro i j
  change l2RhoInner ρ (diagRhoInvSqrt ρ *ᵥ WithLp.ofLp (b (Fin.castLE hd i)))
    (diagRhoInvSqrt ρ *ᵥ WithLp.ofLp (b (Fin.castLE hd j))) = if i = j then 1 else 0
  rw [l2RhoInner_eq_dotProduct_diagRho_mulVec, Matrix.mulVec_mulVec,
    diagRho_mul_diagRhoInvSqrt hρ, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    diagRhoInvSqrt_transpose, Matrix.vecMul_vecMul, diagRhoInvSqrt_mul_diagRhoSqrt hρ,
    Matrix.vecMul_one]
  have horth := orthonormal_iff_ite.mp b.orthonormal (Fin.castLE hd i) (Fin.castLE hd j)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
  simpa only [(Fin.castLE_injective hd).eq_iff] using horth
/-- Each column `i` of `optimalKernelFeatures` is an eigenvector of `diag(ρ)⁻¹ * K`. -/
theorem diagRhoInv_mul_optimalKernelFeatures_col (i : Fin d) :
    (diagRhoInv ρ * K) *ᵥ (fun sa ↦ optimalKernelFeatures ρ hK hd sa i) =
      kernelEigenvalues ρ hK (Fin.castLE hd i) • (fun sa ↦ optimalKernelFeatures ρ hK hd sa i) := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symKernel ρ hK)
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (S × A)) = Fintype.card (S × A) :=
    finrank_euclideanSpace
  rw [eigenvector_diagRhoInv_mul_iff hρ]
  change symKernel ρ K *ᵥ (diagRhoSqrt ρ *ᵥ (diagRhoInvSqrt ρ *ᵥ _)) =
    kernelEigenvalues ρ hK (Fin.castLE hd i) • (diagRhoSqrt ρ *ᵥ (diagRhoInvSqrt ρ *ᵥ _))
  rw [Matrix.mulVec_mulVec _ (diagRhoSqrt ρ) (diagRhoInvSqrt ρ),
    diagRhoSqrt_mul_diagRhoInvSqrt hρ, Matrix.one_mulVec]
  exact congrArg WithLp.ofLp (hT.apply_eigenvectorBasis hn (Fin.castLE hd i))
/-- `optimalKernelFeatures` attains the Ky Fan upper bound `∑_{i < d} λ_i`. -/
theorem trace_optimalKernelFeatures_eq_sum :
    ((optimalKernelFeatures ρ hK hd)ᵀ * K * optimalKernelFeatures ρ hK hd).trace =
      ∑ i : Fin d, kernelEigenvalues ρ hK (Fin.castLE hd i) :=
  trace_quad_of_orthonormal_eigenvectors hρ (isL2RhoOrthonormal_optimalKernelFeatures hρ hK hd)
    (diagRhoInv_mul_optimalKernelFeatures_col hρ hK hd)

end OptimalFeaturesProperties

/-- Existence of a unit-`L²(ρ)` vector attaining the maximum Rayleigh quotient `λ_0`. -/
theorem exists_rayleigh_eq_top_kernelEigenvalue [Nonempty S] [Nonempty A] {ρ : S × A → ℝ}
    (hρ : ∀ sa, 0 < ρ sa) {K : Matrix (S × A) (S × A) ℝ} (hK : K.IsHermitian) :
    ∃ v : S × A → ℝ, v ≠ 0 ∧ l2RhoNormSq ρ v = 1 ∧
      (v ⬝ᵥ (K *ᵥ v)) / l2RhoNormSq ρ v = kernelEigenvalues ρ hK ⟨0, Fintype.card_pos⟩ := by
  have hd : 1 ≤ Fintype.card (S × A) := Fintype.card_pos
  let Φ := optimalKernelFeatures ρ hK hd; let v : S × A → ℝ := fun sa ↦ Φ sa 0
  have hv_norm : l2RhoNormSq ρ v = 1 := by
    have horth := (isL2RhoOrthonormal_iff_l2RhoInner ρ Φ).mp
      (isL2RhoOrthonormal_optimalKernelFeatures hρ hK hd) 0 0
    rw [← l2RhoInner_self_eq_l2RhoNormSq]; simpa [v] using horth
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    rw [h0, (l2RhoNormSq_eq_zero_iff hρ).mpr rfl] at hv_norm; norm_num at hv_norm
  have htr := trace_optimalKernelFeatures_eq_sum hρ hK hd
  rw [Matrix.trace, Fin.sum_univ_one, Fin.sum_univ_one] at htr
  refine ⟨v, hv_ne, hv_norm, ?_⟩; rw [hv_norm, div_one, ← quad_col_eq Φ K 0]; exact htr

section ScatteredPenaltyOptimality

variable {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {K : Matrix (S × A) (S × A) ℝ}
  (hK_psd : K.PosSemidef)
include hρ hK_psd

/-- If `K *ᵥ 1 = 0` and every column of an `L²(ρ)`-orthonormal `Φ` is an eigenvector of
`diag(ρ)⁻¹ * K`, then `K *ᵥ constFeatureProj ρ Φ = 0`. -/
theorem mulVec_constFeatureProj_eq_zero_of_eigenvectors (hK1 : K *ᵥ (1 : S × A → ℝ) = 0)
    {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsL2RhoOrthonormal ρ Φ) (heig : ∀ i : Fin d,
      ∃ μ : ℝ, (diagRhoInv ρ * K) *ᵥ (fun sa ↦ Φ sa i) = μ • (fun sa ↦ Φ sa i)) :
    K *ᵥ constFeatureProj ρ Φ = 0 := by
  have hKsymm : K.IsSymm := isHermitian_iff_isSymm_real.mp hK_psd.isHermitian
  rw [constFeatureProj_eq_sum_of_orthonormal hΦ]; ext sa; simp only [Pi.zero_apply]
  have hlin : (K *ᵥ ∑ i : Fin d, l2RhoInner ρ 1 (fun x ↦ Φ x i) • (fun x ↦ Φ x i)) sa =
      ∑ i : Fin d, l2RhoInner ρ 1 (fun x ↦ Φ x i) * (K *ᵥ fun x ↦ Φ x i) sa := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hlin]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨μ, hμ⟩ := heig i
  have hKcol : K *ᵥ (fun x ↦ Φ x i) = diagRho ρ *ᵥ (μ • fun x ↦ Φ x i) := by
    rw [← Matrix.one_mul K, ← diagRho_mul_diagRhoInv fun x ↦ (hρ x).ne', Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, hμ]
  have hprod : μ * l2RhoInner ρ 1 (fun x ↦ Φ x i) = 0 := by
    rw [← l2RhoInner_smul_right ρ μ 1 _, ← hμ, l2RhoInner_diagRhoInv_mul_mulVec hρ K 1 _,
      dotProduct_mulVec_symm hKsymm _ 1, hK1, dotProduct_zero]
  rcases mul_eq_zero.mp hprod with rfl | h0
  · simp [hKcol]
  · simp [h0]
/-- Vanishing of `ϕ_cstᵀ K ϕ_cst = 0` on any `L²(ρ)`-orthonormal eigenframe when `K *ᵥ 1 = 0`. -/
theorem quad_constFeatureProj_eq_zero_of_eigenvectors (hK1 : K *ᵥ (1 : S × A → ℝ) = 0)
    {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsL2RhoOrthonormal ρ Φ) (heig : ∀ i : Fin d,
      ∃ μ : ℝ, (diagRhoInv ρ * K) *ᵥ (fun sa ↦ Φ sa i) = μ • (fun sa ↦ Φ sa i)) :
    constFeatureProj ρ Φ ⬝ᵥ (K *ᵥ constFeatureProj ρ Φ) = 0 := by
  rw [mulVec_constFeatureProj_eq_zero_of_eigenvectors hρ hK_psd hK1 hΦ heig, dotProduct_zero]
/-- Scattered-reward gain upper bound
`a * Tr(Φᵀ K Φ) - b * (ϕ_cstᵀ K ϕ_cst) ≤ a * ∑_{i < d} λ_i`. -/
theorem scattered_objective_le_sum_kernelEigenvalues {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsL2RhoOrthonormal ρ Φ) :
    a * (Φᵀ * K * Φ).trace - b * (constFeatureProj ρ Φ ⬝ᵥ (K *ᵥ constFeatureProj ρ Φ)) ≤
      a * ∑ i : Fin d, kernelEigenvalues ρ hK_psd.isHermitian
        (Fin.castLE (card_le_of_isL2RhoOrthonormal hρ hΦ) i) := by
  have htr := trace_orthonormal_quad_le_sum_kernelEigenvalues hρ hK_psd.isHermitian hΦ
  have hpen : 0 ≤ constFeatureProj ρ Φ ⬝ᵥ (K *ᵥ constFeatureProj ρ Φ) := by
    simpa using hK_psd.dotProduct_mulVec_nonneg (constFeatureProj ρ Φ)
  nlinarith [mul_le_mul_of_nonneg_left htr ha, mul_nonneg hb hpen]
/-- Any `L²(ρ)`-orthonormal top-`d` eigenframe attains `a * ∑_{i < d} λ_i` when `K *ᵥ 1 = 0`. -/
theorem scattered_objective_eq_of_top_eigenvectors (hK1 : K *ᵥ (1 : S × A → ℝ) = 0)
    (a b : ℝ) {d : ℕ} (hd : d ≤ Fintype.card (S × A)) {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : IsL2RhoOrthonormal ρ Φ) (heig : ∀ i : Fin d, (diagRhoInv ρ * K) *ᵥ (fun sa ↦ Φ sa i) =
      kernelEigenvalues ρ hK_psd.isHermitian (Fin.castLE hd i) • (fun sa ↦ Φ sa i)) :
    a * (Φᵀ * K * Φ).trace - b * (constFeatureProj ρ Φ ⬝ᵥ (K *ᵥ constFeatureProj ρ Φ)) =
      a * ∑ i : Fin d, kernelEigenvalues ρ hK_psd.isHermitian (Fin.castLE hd i) := by
  rw [trace_quad_of_orthonormal_eigenvectors hρ hΦ heig,
    quad_constFeatureProj_eq_zero_of_eigenvectors hρ hK_psd hK1 hΦ fun i ↦ ⟨_, heig i⟩,
    mul_zero, sub_zero]
/-- `optimalKernelFeatures` attains the scattered-reward upper bound `a * ∑_{i < d} λ_i`. -/
theorem scattered_objective_optimalKernelFeatures_eq (hK1 : K *ᵥ (1 : S × A → ℝ) = 0)
    (a b : ℝ) {d : ℕ} (hd : d ≤ Fintype.card (S × A)) :
    a * ((optimalKernelFeatures ρ hK_psd.isHermitian hd)ᵀ * K *
          optimalKernelFeatures ρ hK_psd.isHermitian hd).trace -
        b * (constFeatureProj ρ (optimalKernelFeatures ρ hK_psd.isHermitian hd) ⬝ᵥ
          (K *ᵥ constFeatureProj ρ (optimalKernelFeatures ρ hK_psd.isHermitian hd))) =
      a * ∑ i : Fin d, kernelEigenvalues ρ hK_psd.isHermitian (Fin.castLE hd i) :=
  scattered_objective_eq_of_top_eigenvectors hρ hK_psd hK1 a b hd
    (isL2RhoOrthonormal_optimalKernelFeatures hρ hK_psd.isHermitian hd)
    (diagRhoInv_mul_optimalKernelFeatures_col hρ hK_psd.isHermitian hd)

end ScatteredPenaltyOptimality

end SpectralAndKyFanOptimality

end Papers.arxiv_2502_10790
