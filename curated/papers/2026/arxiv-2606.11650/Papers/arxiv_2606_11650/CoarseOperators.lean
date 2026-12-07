module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Handi Zhang, Adrienne M. Propp, Brooks
   Kinch, Houman Owhadi, Nathaniel Trask, "Structure-Preserving Neural Surrogates with Tractable
   Uncertainty Quantification", arXiv:2606.11650 (v1), https://arxiv.org/abs/2606.11650.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11650.Defs
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Coarse Galerkin Mass and Divergence Matrices and the Boundary Rank Condition

This module formalizes Subsection 3.2 and Appendix A of `arXiv:2606.11650v1`: the coarse Galerkin
mass matrices `M_0`, `M_1`, the coarse divergence matrix `D`, the boundary-block congruence
factorization `D_γ = W_γ B_γ W_γᵀ`, and the sufficient boundary positive-definiteness condition
guaranteeing full row rank `rank(D) = N_0` (and surjectivity of `D.mulVec`).

## Main declarations

* `Papers.arxiv_2606_11650.coarseMassZero`, `Papers.arxiv_2606_11650.coarseMassOne`,
  `Papers.arxiv_2606_11650.coarseDivMatrix`, `Papers.arxiv_2606_11650.coarseBoundaryDivBlock`:
  coarse Galerkin mass and divergence matrices and their positive-(semi)definiteness and bilinear
  testing identities.
* `Papers.arxiv_2606_11650.BdryGroupElem`, `Papers.arxiv_2606_11650.boundaryWeightSubmatrix`,
  `Papers.arxiv_2606_11650.boundaryOrientationCoeff`,
  `Papers.arxiv_2606_11650.boundaryOrientationDiag`,
  `Papers.arxiv_2606_11650.coarseBoundaryDivBlock_apply_eq_sum`,
  `Papers.arxiv_2606_11650.coarseBoundaryDivBlock_eq_mul_diag_mul_transpose`: boundary weight
  submatrix `W_γ`, orientation coefficients `β_e^γ`, and exact congruence factorization
  `D_γ = W_γ B_γ W_γᵀ`.
* `Papers.arxiv_2606_11650.surjective_mulVec_of_transpose_mulVec_eq_zero`,
  `Papers.arxiv_2606_11650.rank_coarseDivMatrix_eq_of_posDef_sum_boundary`: full row rank
  `rank(D) = N_0` and surjectivity of `D.mulVec` whenever `∑_γ W_γ B_γ W_γᵀ` is positive definite.

## Source correspondence

* `main.tex` (`arXiv:2606.11650v1`):
  * `\label{prop:coarse_operators}` (`main.tex:412-422`): `coarseMassZero`, `coarseMassOne`,
    `coarseDivMatrix`, `coarseBoundaryDivBlock`, `posSemidef_coarseMassZero`,
    `posDef_coarseMassZero_iff_linearIndependent`, `posSemidef_coarseMassOne`,
    `posDef_coarseMassOne_iff_linearIndependent`, `inner_coarseScalar_eq_quadForm`,
    `inner_div_coarseFlux_coarseZeroForm_eq_mulVec`.
  * `\label{prop:rank}` (`main.tex:434-439`) and `\label{app:proof_prop_rank}`
    (`main.tex:1220-1252`): `boundaryWeightSubmatrix`, `boundaryOrientationCoeff`,
    `boundaryOrientationDiag`, `coarseBoundaryDivBlock_apply_eq_sum`,
    `coarseBoundaryDivBlock_eq_mul_diag_mul_transpose`,
    `surjective_coarseDivMatrix_of_posDef_sum_boundary`,
    `rank_coarseDivMatrix_eq_of_posDef_sum_boundary`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_11650

open MeasureTheory TopologicalSpace SobolevDiv Matrix
open scoped InnerProductSpace

/-! ### 1. Coarse Galerkin Mass and Divergence Matrices -/

section CoarseMatrices

variable {d N₀ r : ℕ} {Cell IntEdge BdryEdge : Type*}
variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Coarse 0-form mass matrix `(M_0)_{i,j} = (ψ_i^0, ψ_j^0)_Ω` in `ℝ^{N_0 × N_0}`. -/
noncomputable def coarseMassZero [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) : Matrix (Fin N₀) (Fin N₀) ℝ :=
  Matrix.gram ℝ (coarseZeroForm W φ0)

theorem coarseMassZero_def [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) :
    coarseMassZero W φ0 = Matrix.gram ℝ (coarseZeroForm W φ0) := by rfl

@[simp, grind =]
theorem coarseMassZero_apply [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) (i j : Fin N₀) :
    coarseMassZero W φ0 i j = ⟪coarseZeroForm W φ0 i, coarseZeroForm W φ0 j⟫_ℝ := by rfl

/-- Coarse 1-form mass matrix `(M_1)_{α,β} = (ψ_α^1, ψ_β^1)_Ω` on `CoarseEdgeIdx N₀ r`. -/
noncomputable def coarseMassOne [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    Matrix (CoarseEdgeIdx N₀ r) (CoarseEdgeIdx N₀ r) ℝ :=
  Matrix.gram ℝ fun α ↦ HDiv.field (coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α)

theorem coarseMassOne_def [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    coarseMassOne W cellL cellR bdryGroup bdryCell φInt φBdry =
      Matrix.gram ℝ fun α ↦
        HDiv.field (coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α) := by rfl

@[simp, grind =]
theorem coarseMassOne_apply [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (α β : CoarseEdgeIdx N₀ r) :
    coarseMassOne W cellL cellR bdryGroup bdryCell φInt φBdry α β =
      ⟪HDiv.field (coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α),
        HDiv.field (coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry β)⟫_ℝ := by rfl

/-- Coarse divergence matrix `D_{i,α} = (∇ · ψ_α^1, ψ_i^0)_Ω`. -/
noncomputable def coarseDivMatrix [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    Matrix (Fin N₀) (CoarseEdgeIdx N₀ r) ℝ :=
  Matrix.of fun i α ↦
    ⟪HDiv.div (coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α),
      coarseZeroForm W φ0 i⟫_ℝ

theorem coarseDivMatrix_def [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry =
      Matrix.of fun i α ↦
        ⟪HDiv.div (coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α),
          coarseZeroForm W φ0 i⟫_ℝ := by rfl

@[simp, grind =]
theorem coarseDivMatrix_apply [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (i : Fin N₀) (α : CoarseEdgeIdx N₀ r) :
    coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry i α =
      ⟪HDiv.div (coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α),
        coarseZeroForm W φ0 i⟫_ℝ := by rfl

/-- The `N_0 × N_0` boundary column block `D_γ` of `coarseDivMatrix` corresponding to boundary
group `γ : Fin r`. -/
noncomputable def coarseBoundaryDivBlock [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (γ : Fin r) : Matrix (Fin N₀) (Fin N₀) ℝ :=
  Matrix.of fun i α ↦
    coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry i (Sum.inr (α, γ))

theorem coarseBoundaryDivBlock_def [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (γ : Fin r) :
    coarseBoundaryDivBlock W cellL cellR bdryGroup bdryCell φ0 φInt φBdry γ =
      Matrix.of fun i α ↦
        coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry i (Sum.inr (α, γ)) := by rfl

@[simp, grind =]
theorem coarseBoundaryDivBlock_apply [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (γ : Fin r) (i α : Fin N₀) :
    coarseBoundaryDivBlock W cellL cellR bdryGroup bdryCell φ0 φInt φBdry γ i α =
      ⟪HDiv.div (coarseBoundaryOneForm W bdryGroup bdryCell φBdry α γ),
        coarseZeroForm W φ0 i⟫_ℝ := by
  simp [coarseBoundaryDivBlock_def]

/-- The coarse 0-form mass matrix `M_0` is symmetric positive semidefinite. -/
theorem posSemidef_coarseMassZero [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) :
    (coarseMassZero W φ0).PosSemidef := by
  rw [coarseMassZero_def]
  exact Matrix.posSemidef_gram ℝ _

/-- Positive definiteness of the coarse 0-form mass matrix `M_0` is equivalent to linear
independence of the coarse 0-form basis `ψ^0`. -/
theorem posDef_coarseMassZero_iff_linearIndependent [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) :
    (coarseMassZero W φ0).PosDef ↔ LinearIndependent ℝ (coarseZeroForm W φ0) := by
  rw [coarseMassZero_def]
  exact Matrix.posDef_gram_iff_linearIndependent

/-- The coarse 1-form mass matrix `M_1` is symmetric positive semidefinite. -/
theorem posSemidef_coarseMassOne [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    (coarseMassOne W cellL cellR bdryGroup bdryCell φInt φBdry).PosSemidef := by
  rw [coarseMassOne_def]
  exact Matrix.posSemidef_gram ℝ _

/-- Positive definiteness of the coarse 1-form mass matrix `M_1` is equivalent to linear
independence of the vector fields of `ψ^1` in `[L^2(Ω)]^d`. -/
theorem posDef_coarseMassOne_iff_linearIndependent [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    (coarseMassOne W cellL cellR bdryGroup bdryCell φInt φBdry).PosDef ↔
      LinearIndependent ℝ
        (fun α ↦ HDiv.field (coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α)) := by
  rw [coarseMassOne_def]
  exact Matrix.posDef_gram_iff_linearIndependent

/-- Coordinate testing identity `(∑_i q_i ψ_i^0, ψ_k^0)_Ω = (M_0 q)_k` for coarse 0-forms. -/
theorem inner_coarseScalar_eq_mulVec [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) (q : Fin N₀ → ℝ) (k : Fin N₀) :
    ⟪∑ i : Fin N₀, q i • coarseZeroForm W φ0 i, coarseZeroForm W φ0 k⟫_ℝ =
      (coarseMassZero W φ0 *ᵥ q) k := by
  rw [sum_inner]
  change (∑ i : Fin N₀, ⟪q i • coarseZeroForm W φ0 i, coarseZeroForm W φ0 k⟫_ℝ) =
    ∑ i : Fin N₀, coarseMassZero W φ0 k i * q i
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, coarseMassZero_apply, real_inner_comm, mul_comm]

/-- Quadratic/bilinear coordinate identity `(∑_i p_i ψ_i^0, ∑_j q_j ψ_j^0)_Ω = p ⬝ᵥ (M_0 *ᵥ q)`. -/
theorem inner_coarseScalar_eq_quadForm [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) (p q : Fin N₀ → ℝ) :
    ⟪∑ i : Fin N₀, p i • coarseZeroForm W φ0 i,
      ∑ j : Fin N₀, q j • coarseZeroForm W φ0 j⟫_ℝ =
      p ⬝ᵥ (coarseMassZero W φ0 *ᵥ q) := by
  simpa [coarseMassZero_def] using
    (Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) (coarseZeroForm W φ0) p q).symm

/-- Coordinate testing identity `(∇ · (∑_α F_α ψ_α^1), ψ_i^0)_Ω = (D F)_i` for the coarse
divergence matrix. -/
theorem inner_div_coarseFlux_coarseZeroForm_eq_mulVec
    [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (F : CoarseEdgeIdx N₀ r → ℝ) (i : Fin N₀) :
    ⟪HDiv.div (∑ α : CoarseEdgeIdx N₀ r,
        F α • coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α),
      coarseZeroForm W φ0 i⟫_ℝ =
      (coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry *ᵥ F) i := by
  change ⟪(HDiv.divL (mu := volume) (Ω := Ω)) (∑ α : CoarseEdgeIdx N₀ r,
      F α • coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α),
    coarseZeroForm W φ0 i⟫_ℝ =
    ∑ α : CoarseEdgeIdx N₀ r,
      coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry i α * F α
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, real_inner_smul_left, coarseDivMatrix_apply, mul_comm]

end CoarseMatrices

/-! ### 2. Boundary Block Congruence and Full Row Rank of the Coarse Divergence Matrix -/

section RankCondition

variable {d N₀ r : ℕ} {Cell IntEdge BdryEdge : Type*}
variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Subtype of boundary fine edges belonging to the `γ`-th boundary group `E_γ`. -/
abbrev BdryGroupElem [Fintype BdryEdge] (bdryGroup : BdryEdge → Fin r) (γ : Fin r) : Type _ :=
  {e : BdryEdge // e ∈ bdryEdgeGroup bdryGroup γ}

/-- Boundary PoU weight submatrix `W_γ` with entries `(W_γ)_{i,e} = W_{i, K(e)}` for `e ∈ E_γ`. -/
def boundaryWeightSubmatrix [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (γ : Fin r) : Matrix (Fin N₀) (BdryGroupElem bdryGroup γ) ℝ :=
  Matrix.of fun i e ↦ W i (bdryCell e.1)

theorem boundaryWeightSubmatrix_def [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (γ : Fin r) :
    boundaryWeightSubmatrix W bdryGroup bdryCell γ =
      Matrix.of fun i e ↦ W i (bdryCell e.1) := by rfl

@[simp, grind =]
theorem boundaryWeightSubmatrix_apply [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (γ : Fin r) (i : Fin N₀) (e : BdryGroupElem bdryGroup γ) :
    boundaryWeightSubmatrix W bdryGroup bdryCell γ i e = W i (bdryCell e.1) := by rfl

/-- Boundary fine-edge orientation pairing `β_e = (∇ · φ_e^1, φ_{K(e)}^{P_0})_Ω`. -/
noncomputable def boundaryOrientationCoeff
    (φ0 : Cell → DomainL2 Ω) (bdryCell : BdryEdge → Cell) (φBdry : BdryEdge → HDiv volume Ω)
    (e : BdryEdge) : ℝ :=
  ⟪HDiv.div (φBdry e), φ0 (bdryCell e)⟫_ℝ

theorem boundaryOrientationCoeff_def
    (φ0 : Cell → DomainL2 Ω) (bdryCell : BdryEdge → Cell) (φBdry : BdryEdge → HDiv volume Ω)
    (e : BdryEdge) :
    boundaryOrientationCoeff φ0 bdryCell φBdry e =
      ⟪HDiv.div (φBdry e), φ0 (bdryCell e)⟫_ℝ := by rfl

@[simp, grind =]
theorem boundaryOrientationCoeff_apply
    (φ0 : Cell → DomainL2 Ω) (bdryCell : BdryEdge → Cell) (φBdry : BdryEdge → HDiv volume Ω)
    (e : BdryEdge) :
    boundaryOrientationCoeff φ0 bdryCell φBdry e =
      ⟪HDiv.div (φBdry e), φ0 (bdryCell e)⟫_ℝ := by rfl

/-- Diagonal matrix `B_γ = diag{β_e^γ : e ∈ E_γ}` of boundary orientation pairings on group `γ`. -/
noncomputable def boundaryOrientationDiag [Fintype BdryEdge] [DecidableEq BdryEdge]
    (φ0 : Cell → DomainL2 Ω) (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φBdry : BdryEdge → HDiv volume Ω) (γ : Fin r) :
    Matrix (BdryGroupElem bdryGroup γ) (BdryGroupElem bdryGroup γ) ℝ :=
  Matrix.diagonal fun e ↦ boundaryOrientationCoeff φ0 bdryCell φBdry e.1

theorem boundaryOrientationDiag_def [Fintype BdryEdge] [DecidableEq BdryEdge]
    (φ0 : Cell → DomainL2 Ω) (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φBdry : BdryEdge → HDiv volume Ω) (γ : Fin r) :
    boundaryOrientationDiag φ0 bdryGroup bdryCell φBdry γ =
      Matrix.diagonal fun e ↦ boundaryOrientationCoeff φ0 bdryCell φBdry e.1 := by rfl

/-- Entrywise expansion `(D_γ)_{i,α} = ∑_{e ∈ E_γ} β_e^γ W_{α, K(e)} W_{i, K(e)}` when the
divergence of each boundary basis element `φ_e^1` is orthogonal to non-adjacent cells `a ≠ K(e)`. -/
theorem coarseBoundaryDivBlock_apply_eq_sum [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    {γ : Fin r}
    (hsupp : ∀ e ∈ bdryEdgeGroup bdryGroup γ, ∀ a : Cell, a ≠ bdryCell e →
      ⟪HDiv.div (φBdry e), φ0 a⟫_ℝ = 0)
    (i α : Fin N₀) :
    coarseBoundaryDivBlock W cellL cellR bdryGroup bdryCell φ0 φInt φBdry γ i α =
      ∑ e ∈ bdryEdgeGroup bdryGroup γ,
        boundaryOrientationCoeff φ0 bdryCell φBdry e * W α (bdryCell e) * W i (bdryCell e) := by
  rw [coarseBoundaryDivBlock_apply, coarseBoundaryOneForm_apply, coarseZeroForm_apply]
  change ⟪(HDiv.divL (mu := volume) (Ω := Ω))
      (∑ e ∈ bdryEdgeGroup bdryGroup γ, W α (bdryCell e) • φBdry e),
    ∑ a : Cell, W i a • φ0 a⟫_ℝ = _
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [map_smul, real_inner_smul_left, inner_sum]
  have hsingle :
      (∑ a : Cell, ⟪HDiv.div (φBdry e), W i a • φ0 a⟫_ℝ) =
        W i (bdryCell e) * boundaryOrientationCoeff φ0 bdryCell φBdry e := by
    rw [Finset.sum_eq_single (bdryCell e)]
    · rw [real_inner_smul_right, boundaryOrientationCoeff_apply]
    · intro a _ hne
      rw [real_inner_smul_right, hsupp e he a hne, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsingle]
  ring

/-- Matrix congruence identity `D_γ = W_γ B_γ W_γᵀ` for the `γ`-th boundary divergence block. -/
theorem coarseBoundaryDivBlock_eq_mul_diag_mul_transpose
    [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge] [DecidableEq BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    {γ : Fin r}
    (hsupp : ∀ e ∈ bdryEdgeGroup bdryGroup γ, ∀ a : Cell, a ≠ bdryCell e →
      ⟪HDiv.div (φBdry e), φ0 a⟫_ℝ = 0) :
    coarseBoundaryDivBlock W cellL cellR bdryGroup bdryCell φ0 φInt φBdry γ =
      boundaryWeightSubmatrix W bdryGroup bdryCell γ *
        boundaryOrientationDiag φ0 bdryGroup bdryCell φBdry γ *
        (boundaryWeightSubmatrix W bdryGroup bdryCell γ)ᵀ := by
  ext i α
  rw [coarseBoundaryDivBlock_apply_eq_sum W cellL cellR bdryGroup bdryCell φ0 φInt φBdry hsupp i α,
    Matrix.mul_apply]
  simp_rw [boundaryOrientationDiag_def, Matrix.mul_diagonal, Matrix.transpose_apply,
    boundaryWeightSubmatrix_apply]
  rw [← Finset.sum_coe_sort (bdryEdgeGroup bdryGroup γ)]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- Outward orientation (`β_e ≥ 0` on `E_γ`) implies that the boundary divergence block `D_γ` is
symmetric positive semidefinite. -/
theorem posSemidef_coarseBoundaryDivBlock
    [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    {γ : Fin r}
    (hsupp : ∀ e ∈ bdryEdgeGroup bdryGroup γ, ∀ a : Cell, a ≠ bdryCell e →
      ⟪HDiv.div (φBdry e), φ0 a⟫_ℝ = 0)
    (hβ : ∀ e ∈ bdryEdgeGroup bdryGroup γ, 0 ≤ boundaryOrientationCoeff φ0 bdryCell φBdry e) :
    (coarseBoundaryDivBlock W cellL cellR bdryGroup bdryCell φ0 φInt φBdry γ).PosSemidef := by
  classical
  rw [coarseBoundaryDivBlock_eq_mul_diag_mul_transpose
    W cellL cellR bdryGroup bdryCell φ0 φInt φBdry hsupp, boundaryOrientationDiag_def]
  have hdiag :
      (Matrix.diagonal fun e : BdryGroupElem bdryGroup γ ↦
        boundaryOrientationCoeff φ0 bdryCell φBdry e.1).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext e₁ e₂
      obtain rfl | h := eq_or_ne e₁ e₂
      · simp [Matrix.diagonal]
      · simp [Matrix.diagonal, h, h.symm]
    · simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_nonneg fun e _ ↦ ?_
      have heq : x e * (boundaryOrientationCoeff φ0 bdryCell φBdry e.1 * x e) =
          boundaryOrientationCoeff φ0 bdryCell φBdry e.1 * (x e * x e) := by ring
      rw [heq]
      exact mul_nonneg (hβ e.1 e.2) (mul_self_nonneg (x e))
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same (boundaryWeightSubmatrix W bdryGroup bdryCell γ)

/-- Aggregate boundary Gram matrix `G_∂ = ∑_γ W_γ B_γ W_γᵀ` in `ℝ^{N_0 × N_0}`. -/
noncomputable def boundaryAggregateGram [Fintype BdryEdge] [DecidableEq BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    Matrix (Fin N₀) (Fin N₀) ℝ :=
  ∑ γ : Fin r,
    boundaryWeightSubmatrix W bdryGroup bdryCell γ *
      boundaryOrientationDiag φ0 bdryGroup bdryCell φBdry γ *
      (boundaryWeightSubmatrix W bdryGroup bdryCell γ)ᵀ

theorem boundaryAggregateGram_def [Fintype BdryEdge] [DecidableEq BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    boundaryAggregateGram W bdryGroup bdryCell φ0 φBdry =
      ∑ γ : Fin r,
        boundaryWeightSubmatrix W bdryGroup bdryCell γ *
          boundaryOrientationDiag φ0 bdryGroup bdryCell φBdry γ *
          (boundaryWeightSubmatrix W bdryGroup bdryCell γ)ᵀ := by rfl

/-- Left-kernel triviality of a matrix `A` over `ℝ` implies surjectivity of `A.mulVec`. -/
theorem surjective_mulVec_of_transpose_mulVec_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hker : ∀ x : m → ℝ, Aᵀ *ᵥ x = 0 → x = 0) :
    Function.Surjective A.mulVec := by
  classical
  let L : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m := Matrix.toEuclideanLin A
  have horth : (LinearMap.range L)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hzero : Aᵀ *ᵥ v.ofLp = 0 := by
      ext j
      let ej : EuclideanSpace ℝ n := WithLp.toLp 2 (Pi.single j (1 : ℝ))
      have hmem : L ej ∈ LinearMap.range L := ⟨ej, rfl⟩
      have hinner : ⟪L ej, v⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal (LinearMap.range L) v).mp hv _ hmem
      have hcol : L ej = WithLp.toLp 2 (fun i ↦ A i j) := by
        ext i
        change (A *ᵥ Pi.single j (1 : ℝ)) i = A i j
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol, PiLp.inner_apply] at hinner
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hinner
    exact WithLp.ofLp_injective 2 (hker v.ofLp hzero)
  intro b
  have htop : LinearMap.range L = ⊤ := by
    have h1 := Submodule.orthogonal_orthogonal (LinearMap.range L)
    rw [horth, Submodule.bot_orthogonal_eq_top] at h1
    exact h1.symm
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp htop (WithLp.toLp 2 b)
  refine ⟨x.ofLp, ?_⟩
  exact congrArg WithLp.ofLp hx

/-- Positive definiteness of `boundaryAggregateGram` (`G_∂ = ∑_γ W_γ B_γ W_γᵀ`) implies
surjectivity of `coarseDivMatrix.mulVec`. -/
theorem surjective_coarseDivMatrix_of_posDef_sum_boundary
    [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge] [DecidableEq BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (hsupp : ∀ γ : Fin r, ∀ e ∈ bdryEdgeGroup bdryGroup γ, ∀ a : Cell, a ≠ bdryCell e →
      ⟪HDiv.div (φBdry e), φ0 a⟫_ℝ = 0)
    (hpos : (boundaryAggregateGram W bdryGroup bdryCell φ0 φBdry).PosDef) :
    Function.Surjective
      (coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry).mulVec := by
  refine surjective_mulVec_of_transpose_mulVec_eq_zero fun x hx ↦ ?_
  by_contra hx0
  have hpos_quad := hpos.re_dotProduct_pos hx0
  simp only [RCLike.re_to_real, star_trivial] at hpos_quad
  have hblock : ∀ γ : Fin r,
      (coarseBoundaryDivBlock W cellL cellR bdryGroup bdryCell φ0 φInt φBdry γ)ᵀ *ᵥ x = 0 := by
    intro γ
    ext α
    have hα := congrFun hx (Sum.inr (α, γ))
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coarseBoundaryDivBlock_def] using hα
  have hquad_zero :
      x ⬝ᵥ (boundaryAggregateGram W bdryGroup bdryCell φ0 φBdry *ᵥ x) = 0 := by
    have hsum_eq :
        boundaryAggregateGram W bdryGroup bdryCell φ0 φBdry =
          ∑ γ : Fin r, coarseBoundaryDivBlock W cellL cellR bdryGroup bdryCell φ0 φInt φBdry γ :=
      Finset.sum_congr rfl fun γ _ ↦
        (coarseBoundaryDivBlock_eq_mul_diag_mul_transpose
          W cellL cellR bdryGroup bdryCell φ0 φInt φBdry (hsupp γ)).symm
    rw [hsum_eq, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    have htr :
        x ⬝ᵥ (coarseBoundaryDivBlock W cellL cellR bdryGroup bdryCell φ0 φInt φBdry γ *ᵥ x) =
          ((coarseBoundaryDivBlock W cellL cellR bdryGroup bdryCell φ0 φInt φBdry γ)ᵀ *ᵥ x) ⬝ᵥ
            x := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [htr, hblock γ, zero_dotProduct]
  linarith

/-- Rank condition for the coarse divergence matrix: if `boundaryAggregateGram` is positive
definite, then `coarseDivMatrix` has full row rank `N_0`. -/
theorem rank_coarseDivMatrix_eq_of_posDef_sum_boundary
    [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge] [DecidableEq BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (hsupp : ∀ γ : Fin r, ∀ e ∈ bdryEdgeGroup bdryGroup γ, ∀ a : Cell, a ≠ bdryCell e →
      ⟪HDiv.div (φBdry e), φ0 a⟫_ℝ = 0)
    (hpos : (boundaryAggregateGram W bdryGroup bdryCell φ0 φBdry).PosDef) :
    (coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry).rank = N₀ := by
  have hsurj :
      Function.Surjective
        (coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry).mulVecLin :=
    surjective_coarseDivMatrix_of_posDef_sum_boundary
      W cellL cellR bdryGroup bdryCell φ0 φInt φBdry hsupp hpos
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj]
  exact (LinearEquiv.ofTop (⊤ : Submodule ℝ (Fin N₀ → ℝ)) rfl).finrank_eq.trans
    (Module.finrank_fin_fun ℝ)

end RankCondition

end Papers.arxiv_2606_11650
