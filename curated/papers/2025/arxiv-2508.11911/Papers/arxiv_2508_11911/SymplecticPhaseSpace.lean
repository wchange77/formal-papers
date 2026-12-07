module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Chen, Wei Guo, Qi Tang, Xinghui
   Zhong, "Reduced-Order Modeling of Hamiltonian Dynamics Based on Symplectic Neural Networks",
   arXiv:2508.11911, https://arxiv.org/abs/2508.11911, DOI: https://doi.org/10.1137/25m1791238.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.SymplecticMap
public import TauCeti.Geometry.Symplectic.Darboux.Basis

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Canonical Symplectic Phase Space and Symplectic Stiefel Subspaces

Formalization of the canonical symplectic phase-space geometry and symplectic matrix manifolds in
Section 2 (`\label{sec:governing}`, lines 118–179) of Yongsheng Chen, Wei Guo, Qi Tang, and
Xinghui Zhong, *Reduced-order modeling of Hamiltonian dynamics based on symplectic neural networks*
(`ex_article.tex`), proved under standard Lean axioms on
`PaperLib.Dynamics.Hamiltonian.SymplecticHenon.SymplecticMap` and
`PaperLib.Algebra.OptimalFactorizationsSymplectic.SymplecticStiefel`.

## Main declarations

- **Canonical symplectic basis and coordinate representations**:
  `Papers.arxiv_2508_11911.finrank_phaseSpace`,
  `Papers.arxiv_2508_11911.canonicalBasisE`, `Papers.arxiv_2508_11911.canonicalBasisW`,
  `Papers.arxiv_2508_11911.canonicalSymplecticBasis`,
  `Papers.arxiv_2508_11911.orthonormal_canonicalSymplecticBasis`,
  `Papers.arxiv_2508_11911.canonicalDarbouxIndexEquiv`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_canonicalBasisE_self`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_canonicalBasisW_self`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_canonicalBasisE_canonicalBasisW`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_canonicalBasisW_canonicalBasisE`,
  `Papers.arxiv_2508_11911.isDarbouxBasis_canonicalSymplecticBasis`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_eq_sum_wedge`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_eq_vecMul_dotProduct`,
  `Papers.arxiv_2508_11911.toMatrix_canonicalSymplecticBasis_canonicalSymplecticForm`.
- **Symplectic matrix manifolds `Sp(2n, ℝ)` and `SpSt(2k, 2n)`**:
  `Papers.arxiv_2508_11911.forall_canonicalSymplecticForm_toEuclideanLin_iff_poissonMatrix`,
  `Papers.arxiv_2508_11911.forall_canonicalSymplecticForm_iff_mem_symplecticStiefelSet`,
  `Papers.arxiv_2508_11911.forall_canonicalSymplecticForm_toEuclideanLin_iff_mem_symplecticGroup`,
  `Papers.arxiv_2508_11911.le_of_mem_symplecticStiefelSet`,
  `Papers.arxiv_2508_11911.toEuclideanLin_injective_of_mem_symplecticStiefelSet`,
  `Papers.arxiv_2508_11911.rank_eq_two_mul_of_mem_symplecticStiefelSet`,
  `Papers.arxiv_2508_11911.finrank_range_toEuclideanLin_of_mem_symplecticStiefelSet`,
  `Papers.arxiv_2508_11911.symplecticStiefelRangeBasis`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_toEuclideanLin_canonicalBasisE_self`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_toEuclideanLin_canonicalBasisW_self`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_map_canonicalBasisE_canonicalBasisW`.

## Source correspondence

Corresponds to Section 2 (`\label{sec:governing}`, lines 118–179) of
`ex_article.tex`:
- Lines 125–139: `Papers.arxiv_2508_11911.finrank_phaseSpace`,
  `Papers.arxiv_2508_11911.canonicalBasisE`, `Papers.arxiv_2508_11911.canonicalBasisW`,
  `Papers.arxiv_2508_11911.canonicalSymplecticBasis`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_canonicalBasisE_self`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_canonicalBasisW_self`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_canonicalBasisE_canonicalBasisW`,
  `Papers.arxiv_2508_11911.isDarbouxBasis_canonicalSymplecticBasis`.
- Lines 140–144:
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_eq_sum_wedge`.
- Lines 145–164:
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_eq_vecMul_dotProduct`,
  `Papers.arxiv_2508_11911.toMatrix_canonicalSymplecticBasis_canonicalSymplecticForm`, together
  with `Dynamics.canonicalSymplecticForm_eq_dotProduct`, `Dynamics.poissonMatrix_eq_fromBlocks`,
  `Dynamics.poissonMatrix_mul_transpose`, `Dynamics.transpose_mul_poissonMatrix`, and
  `Dynamics.poissonMatrix_mul_self` (`SymplecticMap`).
- Lines 166–179 (`Sp(2n, ℝ)` and `SpSt(2k, 2n)`):
  `Papers.arxiv_2508_11911.forall_canonicalSymplecticForm_toEuclideanLin_iff_mem_symplecticGroup`,
  `Papers.arxiv_2508_11911.forall_canonicalSymplecticForm_iff_mem_symplecticStiefelSet`,
  `Papers.arxiv_2508_11911.le_of_mem_symplecticStiefelSet`,
  `Papers.arxiv_2508_11911.rank_eq_two_mul_of_mem_symplecticStiefelSet`,
  `Papers.arxiv_2508_11911.finrank_range_toEuclideanLin_of_mem_symplecticStiefelSet`,
  `Papers.arxiv_2508_11911.symplecticStiefelRangeBasis`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_toEuclideanLin_canonicalBasisE_self`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_toEuclideanLin_canonicalBasisW_self`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_map_canonicalBasisE_canonicalBasisW`,
  together with `Dynamics.mem_symplecticGroup_iff_poissonMatrix`,
  `Dynamics.mem_symplecticStiefelSet_iff_poissonMatrix` (`SymplecticMap`), and
  `Matrix.symplecticStiefelSet_self_eq_symplecticGroup` (`SymplecticStiefel`).

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2508_11911

open Dynamics Function InnerProductSpace Matrix Set
open scoped RealInnerProductSpace

/-! ### Canonical symplectic basis and coordinate representations -/

section CanonicalBasis

/-- The real vector space dimension of `EuclideanSpace ℝ (Fin n ⊕ Fin n)` is `2 * n`. -/
theorem finrank_phaseSpace (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n)) = 2 * n := by
  rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul]

/-- The `i`-th canonical position basis vector `e_i = (e_i, 0)` in
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def canonicalBasisE (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  phasePair (EuclideanSpace.single i 1) 0

/-- The `i`-th canonical momentum basis vector `w_i = (0, e_i)` in
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def canonicalBasisW (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  phasePair 0 (EuclideanSpace.single i 1)

theorem canonicalBasisE_def (n : ℕ) (i : Fin n) :
    canonicalBasisE n i = phasePair (EuclideanSpace.single i 1) 0 := by rfl

theorem canonicalBasisW_def (n : ℕ) (i : Fin n) :
    canonicalBasisW n i = phasePair 0 (EuclideanSpace.single i 1) := by rfl

@[simp, grind =] theorem phaseQ_canonicalBasisE (n : ℕ) (i : Fin n) :
    phaseQ (canonicalBasisE n i) = EuclideanSpace.single i 1 := by
  rw [canonicalBasisE_def, phaseQ_phasePair]

@[simp, grind =] theorem phaseP_canonicalBasisE (n : ℕ) (i : Fin n) :
    phaseP (canonicalBasisE n i) = 0 := by rw [canonicalBasisE_def, phaseP_phasePair]

@[simp, grind =] theorem phaseQ_canonicalBasisW (n : ℕ) (i : Fin n) :
    phaseQ (canonicalBasisW n i) = 0 := by rw [canonicalBasisW_def, phaseQ_phasePair]

@[simp, grind =] theorem phaseP_canonicalBasisW (n : ℕ) (i : Fin n) :
    phaseP (canonicalBasisW n i) = EuclideanSpace.single i 1 := by
  rw [canonicalBasisW_def, phaseP_phasePair]

/-- Identification of `canonicalBasisE n i` with the standard Euclidean unit vector at
`Sum.inl i`. -/
theorem canonicalBasisE_eq_single (n : ℕ) (i : Fin n) :
    canonicalBasisE n i = EuclideanSpace.single (Sum.inl i) 1 := by
  ext (j | j) <;>
    simp [canonicalBasisE_def, phasePair_def, EuclideanSpace.single, PiLp.toLp_single]

/-- Identification of `canonicalBasisW n i` with the standard Euclidean unit vector at
`Sum.inr i`. -/
theorem canonicalBasisW_eq_single (n : ℕ) (i : Fin n) :
    canonicalBasisW n i = EuclideanSpace.single (Sum.inr i) 1 := by
  ext (j | j) <;>
    simp [canonicalBasisW_def, phasePair_def, EuclideanSpace.single, PiLp.toLp_single]

@[simp, grind =] theorem norm_canonicalBasisE (n : ℕ) (i : Fin n) :
    ‖canonicalBasisE n i‖ = 1 := by
  rw [canonicalBasisE_eq_single, PiLp.norm_single, norm_one]

@[simp, grind =] theorem norm_canonicalBasisW (n : ℕ) (i : Fin n) :
    ‖canonicalBasisW n i‖ = 1 := by
  rw [canonicalBasisW_eq_single, PiLp.norm_single, norm_one]

/-- Euclidean orthogonality `⟪e_i, w_j⟫ = 0` between canonical position and momentum basis
vectors. -/
@[simp, grind =] theorem inner_canonicalBasisE_canonicalBasisW (n : ℕ) (i j : Fin n) :
    ⟪canonicalBasisE n i, canonicalBasisW n j⟫_ℝ = 0 := by
  rw [inner_eq_phaseQ_add_phaseP, phaseQ_canonicalBasisE, phaseP_canonicalBasisE,
    phaseQ_canonicalBasisW, phaseP_canonicalBasisW, inner_zero_right, inner_zero_left, add_zero]

/-- Bundled canonical symplectic basis `(e_1, ..., e_n, w_1, ..., w_n)` of
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`, sending `Sum.inl i` to `canonicalBasisE n i` and `Sum.inr i`
to `canonicalBasisW n i`. -/
noncomputable def canonicalSymplecticBasis (n : ℕ) :
    Module.Basis (Fin n ⊕ Fin n) ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  (EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ).toBasis

theorem canonicalSymplecticBasis_def (n : ℕ) :
    canonicalSymplecticBasis n = (EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ).toBasis := by rfl

@[simp, grind =] theorem canonicalSymplecticBasis_inl (n : ℕ) (i : Fin n) :
    canonicalSymplecticBasis n (Sum.inl i) = canonicalBasisE n i := by
  rw [canonicalSymplecticBasis_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    canonicalBasisE_eq_single]

@[simp, grind =] theorem canonicalSymplecticBasis_inr (n : ℕ) (i : Fin n) :
    canonicalSymplecticBasis n (Sum.inr i) = canonicalBasisW n i := by
  rw [canonicalSymplecticBasis_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    canonicalBasisW_eq_single]

/-- `canonicalSymplecticBasis n` is an orthonormal family in `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
theorem orthonormal_canonicalSymplecticBasis (n : ℕ) :
    Orthonormal ℝ (canonicalSymplecticBasis n) := by
  rw [canonicalSymplecticBasis_def]
  exact (EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ).orthonormal

/-- Isotropic pairing `Ω(e_i, e_j) = 0` of canonical position basis vectors. -/
theorem canonicalSymplecticForm_canonicalBasisE_self (n : ℕ) (i j : Fin n) :
    canonicalSymplecticForm n (canonicalBasisE n i) (canonicalBasisE n j) = 0 := by
  rw [canonicalSymplecticForm_eq_inner_phaseQ_phaseP]; simp

/-- Isotropic pairing `Ω(w_i, w_j) = 0` of canonical momentum basis vectors. -/
theorem canonicalSymplecticForm_canonicalBasisW_self (n : ℕ) (i j : Fin n) :
    canonicalSymplecticForm n (canonicalBasisW n i) (canonicalBasisW n j) = 0 := by
  rw [canonicalSymplecticForm_eq_inner_phaseQ_phaseP]; simp

/-- Kronecker-delta pairing `Ω(e_i, w_j) = δ_{ij}` between canonical position and momentum basis
vectors. -/
theorem canonicalSymplecticForm_canonicalBasisE_canonicalBasisW (n : ℕ) (i j : Fin n) :
    canonicalSymplecticForm n (canonicalBasisE n i) (canonicalBasisW n j) =
      if i = j then 1 else 0 := by
  rw [canonicalSymplecticForm_eq_inner_phaseQ_phaseP, phaseQ_canonicalBasisE,
    phaseP_canonicalBasisW, phaseP_canonicalBasisE, phaseQ_canonicalBasisW, inner_zero_left,
    sub_zero, EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single]

/-- Skew-symmetric Kronecker-delta pairing `Ω(w_i, e_j) = -δ_{ij}`. -/
theorem canonicalSymplecticForm_canonicalBasisW_canonicalBasisE (n : ℕ) (i j : Fin n) :
    canonicalSymplecticForm n (canonicalBasisW n i) (canonicalBasisE n j) =
      if i = j then -1 else 0 := by
  rw [← (canonicalSymplecticForm n).neg_eq,
    canonicalSymplecticForm_canonicalBasisE_canonicalBasisW]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · exact neg_zero

/-- Index equivalence `Fin n × Fin 2 ≃ Fin n ⊕ Fin n` sending `(i, 0)` to `Sum.inl i` and
`(i, 1)` to `Sum.inr i`. -/
def canonicalDarbouxIndexEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin n ⊕ Fin n where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun := Sum.elim (fun i ↦ (i, 0)) (fun i ↦ (i, 1))
  left_inv := by rintro ⟨i, a⟩; fin_cases a <;> simp
  right_inv := by rintro (i | i) <;> simp

@[simp, grind =] theorem canonicalDarbouxIndexEquiv_apply (n : ℕ) (p : Fin n × Fin 2) :
    canonicalDarbouxIndexEquiv n p = if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1 := by rfl

@[simp, grind =] theorem canonicalDarbouxIndexEquiv_symm_inl (n : ℕ) (i : Fin n) :
    (canonicalDarbouxIndexEquiv n).symm (Sum.inl i) = (i, 0) := by rfl

@[simp, grind =] theorem canonicalDarbouxIndexEquiv_symm_inr (n : ℕ) (i : Fin n) :
    (canonicalDarbouxIndexEquiv n).symm (Sum.inr i) = (i, 1) := by rfl

/-- Reindexed by `canonicalDarbouxIndexEquiv n`, `canonicalSymplecticBasis n` is a
`TauCeti.SymplecticForm.IsDarbouxBasis` for `canonicalSymplecticForm n`. -/
theorem isDarbouxBasis_canonicalSymplecticBasis (n : ℕ) :
    (canonicalSymplecticForm n).IsDarbouxBasis
      ((canonicalSymplecticBasis n).reindex (canonicalDarbouxIndexEquiv n).symm) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simpa [canonicalDarbouxIndexEquiv] using canonicalSymplecticForm_canonicalBasisE_self n i j
  · simpa [canonicalDarbouxIndexEquiv] using canonicalSymplecticForm_canonicalBasisW_self n i j
  · simpa [canonicalDarbouxIndexEquiv] using
      canonicalSymplecticForm_canonicalBasisE_canonicalBasisW n i j

/-- Canonical wedge coordinate expansion `Ω(v₁, v₂) = ∑_i (q_{1, i} p_{2, i} - p_{1, i} q_{2, i})`
corresponding to `Ω = ∑_{i=1}^n dq_i ∧ dp_i`. -/
theorem canonicalSymplecticForm_eq_sum_wedge {n : ℕ}
    (v₁ v₂ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    canonicalSymplecticForm n v₁ v₂ =
      ∑ i : Fin n,
        ((phaseQ v₁).ofLp i * (phaseP v₂).ofLp i - (phaseP v₁).ofLp i * (phaseQ v₂).ofLp i) := by
  rw [canonicalSymplecticForm_eq_inner_phaseQ_phaseP, PiLp.inner_apply, PiLp.inner_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Left-row Poisson matrix formula `Ω(v₁, v₂) = (v₁ᵀ J_{2n}) v₂`. -/
theorem canonicalSymplecticForm_eq_vecMul_dotProduct {n : ℕ}
    (v₁ v₂ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    canonicalSymplecticForm n v₁ v₂ = (v₁.ofLp ᵥ* poissonMatrix n) ⬝ᵥ v₂.ofLp := by
  rw [canonicalSymplecticForm_eq_dotProduct, dotProduct_mulVec]

/-- The matrix of `canonicalSymplecticForm n` in `canonicalSymplecticBasis n` is
`poissonMatrix n`. -/
theorem toMatrix_canonicalSymplecticBasis_canonicalSymplecticForm (n : ℕ) :
    LinearMap.BilinForm.toMatrix (canonicalSymplecticBasis n)
      (canonicalSymplecticForm n).toBilinForm = poissonMatrix n := by
  ext (i | i) (j | j) <;>
    simp only [LinearMap.BilinForm.toMatrix_apply, canonicalSymplecticBasis_inl,
      canonicalSymplecticBasis_inr]
  · simpa [poissonMatrix_eq_fromBlocks] using canonicalSymplecticForm_canonicalBasisE_self n i j
  · simpa [poissonMatrix_eq_fromBlocks, Matrix.one_apply] using
      canonicalSymplecticForm_canonicalBasisE_canonicalBasisW n i j
  · have h := canonicalSymplecticForm_canonicalBasisW_canonicalBasisE n i j
    change canonicalSymplecticForm n (canonicalBasisW n i) (canonicalBasisE n j) = _
    rw [h, poissonMatrix_eq_fromBlocks]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · simpa [poissonMatrix_eq_fromBlocks] using canonicalSymplecticForm_canonicalBasisW_self n i j

end CanonicalBasis

/-! ### Symplectic matrix manifolds `Sp(2n, ℝ)` and `SpSt(2k, 2n)` -/

section SymplecticStiefelProperties

variable {k n : ℕ}

private lemma dotProduct_poissonMatrix_mulVec_of_transpose_mul
    (A : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    (A *ᵥ z₁.ofLp) ⬝ᵥ (poissonMatrix n *ᵥ (A *ᵥ z₂.ofLp)) =
      z₁.ofLp ⬝ᵥ ((Aᵀ * poissonMatrix n * A) *ᵥ z₂.ofLp) := by
  calc (A *ᵥ z₁.ofLp) ⬝ᵥ (poissonMatrix n *ᵥ (A *ᵥ z₂.ofLp))
      = ((poissonMatrix n *ᵥ (A *ᵥ z₂.ofLp)) ᵥ* A) ⬝ᵥ z₁.ofLp := by
        rw [dotProduct_comm, dotProduct_mulVec]
    _ = z₁.ofLp ⬝ᵥ ((Aᵀ * poissonMatrix n * A) *ᵥ z₂.ofLp) := by
        rw [← mulVec_transpose, dotProduct_comm, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- A matrix `A` satisfies the linear symplectic lift identity `Aᵀ J_{2n} A = J_{2k}` if and only
if `Matrix.toEuclideanLin A` preserves `canonicalSymplecticForm`. -/
theorem forall_canonicalSymplecticForm_toEuclideanLin_iff_poissonMatrix
    {A : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ} :
    (∀ z₁ z₂ : EuclideanSpace ℝ (Fin k ⊕ Fin k),
      canonicalSymplecticForm n (Matrix.toEuclideanLin A z₁) (Matrix.toEuclideanLin A z₂) =
        canonicalSymplecticForm k z₁ z₂) ↔
      Aᵀ * poissonMatrix n * A = poissonMatrix k := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h z₁ z₂ ↦ ?_⟩
  · have hij := h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [canonicalSymplecticForm_eq_dotProduct, canonicalSymplecticForm_eq_dotProduct] at hij
    change (A *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) ⬝ᵥ
      (poissonMatrix n *ᵥ (A *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp)) = _ at hij
    rw [dotProduct_poissonMatrix_mulVec_of_transpose_mul] at hij
    simpa [EuclideanSpace.single, PiLp.toLp_single, mulVec_single] using hij
  · rw [canonicalSymplecticForm_eq_dotProduct, canonicalSymplecticForm_eq_dotProduct]
    change (A *ᵥ z₁.ofLp) ⬝ᵥ (poissonMatrix n *ᵥ (A *ᵥ z₂.ofLp)) = _
    rw [dotProduct_poissonMatrix_mulVec_of_transpose_mul, h]

/-- A rectangular matrix `U` belongs to `Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ` if and only
if `Matrix.toEuclideanLin U` pulls back `canonicalSymplecticForm n` to
`canonicalSymplecticForm k`. -/
theorem forall_canonicalSymplecticForm_iff_mem_symplecticStiefelSet
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ} :
    (∀ z₁ z₂ : EuclideanSpace ℝ (Fin k ⊕ Fin k),
      canonicalSymplecticForm n (Matrix.toEuclideanLin U z₁) (Matrix.toEuclideanLin U z₂) =
        canonicalSymplecticForm k z₁ z₂) ↔
      U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ :=
  forall_canonicalSymplecticForm_toEuclideanLin_iff_poissonMatrix.trans
    mem_symplecticStiefelSet_iff_poissonMatrix.symm

/-- A square matrix `S` belongs to `Matrix.symplecticGroup (Fin n) ℝ` if and only if
`Matrix.toEuclideanLin S` preserves `canonicalSymplecticForm n`. -/
theorem forall_canonicalSymplecticForm_toEuclideanLin_iff_mem_symplecticGroup
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    (∀ v₁ v₂ : EuclideanSpace ℝ (Fin n ⊕ Fin n),
      canonicalSymplecticForm n (Matrix.toEuclideanLin S v₁) (Matrix.toEuclideanLin S v₂) =
        canonicalSymplecticForm n v₁ v₂) ↔
      S ∈ Matrix.symplecticGroup (Fin n) ℝ :=
  forall_canonicalSymplecticForm_toEuclideanLin_iff_poissonMatrix.trans
    mem_symplecticGroup_iff_poissonMatrix.symm

/-- Membership in `Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ` forces `k ≤ n`. -/
theorem le_of_mem_symplecticStiefelSet {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) : k ≤ n := by
  simpa using Matrix.card_le_of_mem_symplecticStiefelSet hU

/-- Every symplectic Stiefel matrix `U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ` induces an
injective Euclidean linear map `Matrix.toEuclideanLin U`. -/
theorem toEuclideanLin_injective_of_mem_symplecticStiefelSet
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) :
    Function.Injective (Matrix.toEuclideanLin U) := fun _ _ huv ↦
  WithLp.ofLp_injective 2
    (Matrix.mulVec_injective_of_mem_symplecticStiefelSet hU (congrArg WithLp.ofLp huv))

/-- Every symplectic Stiefel matrix `U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ` has full
column rank `2 * k`. -/
theorem rank_eq_two_mul_of_mem_symplecticStiefelSet {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) : U.rank = 2 * k := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj
    (Matrix.mulVec_injective_of_mem_symplecticStiefelSet hU), Module.finrank_pi, Fintype.card_sum,
    Fintype.card_fin, two_mul]

/-- The Euclidean column space `LinearMap.range (Matrix.toEuclideanLin U)` of any
`U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ` has dimension `2 * k`. -/
theorem finrank_range_toEuclideanLin_of_mem_symplecticStiefelSet
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin U)) = 2 * k := by
  rw [LinearMap.finrank_range_of_inj (toEuclideanLin_injective_of_mem_symplecticStiefelSet hU),
    finrank_phaseSpace]

/-- The columns of `U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ` form a `Module.Basis` of its
`2 * k`-dimensional Euclidean column space `LinearMap.range (Matrix.toEuclideanLin U)`. -/
noncomputable def symplecticStiefelRangeBasis {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) :
    Module.Basis (Fin k ⊕ Fin k) ℝ (LinearMap.range (Matrix.toEuclideanLin U)) :=
  (canonicalSymplecticBasis k).map (LinearEquiv.ofInjective (Matrix.toEuclideanLin U)
    (toEuclideanLin_injective_of_mem_symplecticStiefelSet hU))

theorem symplecticStiefelRangeBasis_def {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) :
    symplecticStiefelRangeBasis hU =
      (canonicalSymplecticBasis k).map (LinearEquiv.ofInjective (Matrix.toEuclideanLin U)
        (toEuclideanLin_injective_of_mem_symplecticStiefelSet hU)) := by rfl

@[simp, grind =] theorem coe_symplecticStiefelRangeBasis_inl
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) (i : Fin k) :
    ((symplecticStiefelRangeBasis hU (Sum.inl i) :
        LinearMap.range (Matrix.toEuclideanLin U)) : EuclideanSpace ℝ (Fin n ⊕ Fin n)) =
      Matrix.toEuclideanLin U (canonicalBasisE k i) := by simp [symplecticStiefelRangeBasis]

@[simp, grind =] theorem coe_symplecticStiefelRangeBasis_inr
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) (i : Fin k) :
    ((symplecticStiefelRangeBasis hU (Sum.inr i) :
        LinearMap.range (Matrix.toEuclideanLin U)) : EuclideanSpace ℝ (Fin n ⊕ Fin n)) =
      Matrix.toEuclideanLin U (canonicalBasisW k i) := by simp [symplecticStiefelRangeBasis]

/-- Isotropic pairing `Ω(U e_i, U e_j) = 0` of the position columns of any
`U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ`. -/
theorem canonicalSymplecticForm_toEuclideanLin_canonicalBasisE_self
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) (i j : Fin k) :
    canonicalSymplecticForm n (Matrix.toEuclideanLin U (canonicalBasisE k i))
      (Matrix.toEuclideanLin U (canonicalBasisE k j)) = 0 := by
  rw [forall_canonicalSymplecticForm_iff_mem_symplecticStiefelSet.mpr hU,
    canonicalSymplecticForm_canonicalBasisE_self]

/-- Isotropic pairing `Ω(U w_i, U w_j) = 0` of the momentum columns of any
`U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ`. -/
theorem canonicalSymplecticForm_toEuclideanLin_canonicalBasisW_self
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) (i j : Fin k) :
    canonicalSymplecticForm n (Matrix.toEuclideanLin U (canonicalBasisW k i))
      (Matrix.toEuclideanLin U (canonicalBasisW k j)) = 0 := by
  rw [forall_canonicalSymplecticForm_iff_mem_symplecticStiefelSet.mpr hU,
    canonicalSymplecticForm_canonicalBasisW_self]

/-- Canonical symplectic pairing `Ω(U e_i, U w_j) = δ_{ij}` between the position and momentum
columns of any `U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ`. -/
theorem canonicalSymplecticForm_map_canonicalBasisE_canonicalBasisW
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) (i j : Fin k) :
    canonicalSymplecticForm n (Matrix.toEuclideanLin U (canonicalBasisE k i))
      (Matrix.toEuclideanLin U (canonicalBasisW k j)) = if i = j then 1 else 0 := by
  rw [forall_canonicalSymplecticForm_iff_mem_symplecticStiefelSet.mpr hU,
    canonicalSymplecticForm_canonicalBasisE_canonicalBasisW]

end SymplecticStiefelProperties

end Papers.arxiv_2508_11911

end
