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

public import Papers.arxiv_2606_11650.CoarseOperators

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Sobolev.W1p.ChainRule

/-!
# Coarse Divergence Surjectivity, Flux Conservation, and 1D Mesh Counterexample

This module formalizes Subsection 3.3 of `arXiv:2606.11650v1`: fine-scale divergence range
inclusion, the dense all-pairs Whitney exchange divergence identity, discrete global interior flux
conservation, positive definiteness of `M_0` under full row rank of `D`, weak/Galerkin coarse
divergence surjectivity onto `\mathcal{W}^0`, conditional strong surjectivity under subspace
invariance, and a concrete three-cell 1D `HDiv` mesh on `(0, 3)` proving joint non-vacuity while
refuting unprojected `\nabla \cdot \mathcal{W}^1 \subseteq \mathcal{W}^0` on sparse meshes.

## Main declarations

* `Papers.arxiv_2606_11650.div_mem_fineScalarSpace_of_mem_fineFluxSpace`,
  `Papers.arxiv_2606_11650.div_mem_fineScalarSpace_of_mem_coarseFluxSpace`,
  `Papers.arxiv_2606_11650.div_double_sum_allPairs_eq`,
  `Papers.arxiv_2606_11650.div_double_sum_allPairs_mem_coarseScalarSpace`.
* `Papers.arxiv_2606_11650.inner_div_coarseInteriorOneForm_eq_zero`,
  `Papers.arxiv_2606_11650.sum_coarseInteriorPairForm_eq_zero`,
  `Papers.arxiv_2606_11650.sum_coarseDivMatrix_mulVec_eq_boundary`.
* `Papers.arxiv_2606_11650.surjective_mulVec_iff_rank_eq`,
  `Papers.arxiv_2606_11650.posDef_coarseMassZero_of_surjective_coarseDivMatrix`,
  `Papers.arxiv_2606_11650.exists_coarseFlux_weak_div_eq_of_surjective`,
  `Papers.arxiv_2606_11650.exists_coarseFlux_weak_div_eq_of_posDef_sum_boundary`,
  `Papers.arxiv_2606_11650.exists_coarseFlux_div_eq_of_surjective`.
* `Papers.arxiv_2606_11650.threeCellDomain`, `Papers.arxiv_2606_11650.threeCellFineZero`,
  `Papers.arxiv_2606_11650.threeCellFineInt`, `Papers.arxiv_2606_11650.threeCellFineBdry`,
  `Papers.arxiv_2606_11650.threeCellWeightMatrix`,
  `Papers.arxiv_2606_11650.posDef_boundaryAggregateGram_threeCell`,
  `Papers.arxiv_2606_11650.threeCell_joint_surjectivity_and_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2606.11650v1`):
  * `\label{subsec:surjective}`, `\label{eq:proj_surjective}`
    (`main.tex:443-503`): `div_mem_fineScalarSpace_of_mem_coarseFluxSpace`,
    `div_double_sum_allPairs_eq`, `posDef_coarseMassZero_of_surjective_coarseDivMatrix`,
    `exists_coarseFlux_weak_div_eq_of_surjective`,
    `exists_coarseFlux_weak_div_eq_of_posDef_sum_boundary`,
    `exists_coarseFlux_div_eq_of_surjective`.
  * Discrete interior flux conservation (`main.tex:505`): `inner_div_coarseInteriorOneForm_eq_zero`,
    `sum_coarseInteriorPairForm_eq_zero`, `sum_coarseDivMatrix_mulVec_eq_boundary`.

## Formalization Notes

* Statement discrepancy in `\label{prop:surjective}` (`main.tex:448-450, 460-475`,
  `arXiv:2606.11650v1`): Eq. (449) asserts unprojected `\nabla \cdot \mathcal{W}^1 \subseteq
  \mathcal{W}^0` by summing `\nabla \cdot \phi_{ab}^{RT_0} = \phi_b^{P_0} - \phi_a^{P_0}` over all
  cell pairs (`div_double_sum_allPairs_eq`). On sparse meshes, `\nabla \cdot \mathcal{W}^1 \subseteq
  Q_h^f` and Galerkin `L^2`-projected surjectivity hold, whereas on
  the 3-cell 1D `\mathrm{RT}_0`/`dgP_0` mesh on `(0, 3)` with `W = [[3/4, 1/3, 1/4], [1/4, 2/3,
  3/4]]` all rank hypotheses hold while neither `\nabla \cdot \psi_{0,1}^{1,\mathrm{int}}` nor
  `\nabla \cdot \psi_{0,0}^{1,\mathrm{bc}}` lies in `\mathcal{W}^0`
  (`threeCell_joint_surjectivity_and_counterexample`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_11650

open Bornology MeasureTheory Set TopologicalSpace SobolevDiv TauCeti TauCeti.PDE Matrix
open scoped ENNReal InnerProductSpace

/-! ### 1. Fine-Scale Divergence Inclusion, All-Pairs Exchange, and Flux Conservation -/

section FluxConservation

variable {d N₀ r : ℕ} {Cell IntEdge BdryEdge : Type*} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Fine flux basis divergence inclusion implies `HDiv.div v ∈ fineScalarSpace φ0` on
`fineFluxSpace`. -/
theorem div_mem_fineScalarSpace_of_mem_fineFluxSpace
    {φ0 : Cell → DomainL2 Ω} {φInt : IntEdge → HDiv volume Ω} {φBdry : BdryEdge → HDiv volume Ω}
    (hInt : ∀ e : IntEdge, HDiv.div (φInt e) ∈ fineScalarSpace φ0)
    (hBdry : ∀ e : BdryEdge, HDiv.div (φBdry e) ∈ fineScalarSpace φ0)
    {v : HDiv volume Ω} (hv : v ∈ fineFluxSpace φInt φBdry) : HDiv.div v ∈ fineScalarSpace φ0 := by
  refine (?_ : fineFluxSpace φInt φBdry ≤
    (fineScalarSpace φ0).comap (HDiv.divL (mu := volume) (Ω := Ω)).toLinearMap) hv
  rw [fineFluxSpace_def, Submodule.span_le]; rintro _ ⟨idx, rfl⟩; exact idx.casesOn hInt hBdry

/-- Fine-scale divergence range inclusion `\nabla \cdot \mathcal{W}^1 \subseteq Q_h^f` on
`coarseFluxSpace`. -/
theorem div_mem_fineScalarSpace_of_mem_coarseFluxSpace [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    {φ0 : Cell → DomainL2 Ω} {φInt : IntEdge → HDiv volume Ω} {φBdry : BdryEdge → HDiv volume Ω}
    (hInt : ∀ e : IntEdge, HDiv.div (φInt e) ∈ fineScalarSpace φ0)
    (hBdry : ∀ e : BdryEdge, HDiv.div (φBdry e) ∈ fineScalarSpace φ0)
    {v : HDiv volume Ω} (hv : v ∈ coarseFluxSpace W cellL cellR bdryGroup bdryCell φInt φBdry) :
    HDiv.div v ∈ fineScalarSpace φ0 :=
  div_mem_fineScalarSpace_of_mem_fineFluxSpace hInt hBdry
    (coarseFluxSpace_le_fineFluxSpace W cellL cellR bdryGroup bdryCell φInt φBdry hv)

/-- Dense all-pairs Whitney exchange divergence identity: when `HDiv.div (φAll a b) = φ0 b - φ0 a`
for all `(a, b)`, `HDiv.div (∑_a ∑_b (W_{i,a} W_{j,b}) φAll a b) = m_i ψ_j^0 - m_j ψ_i^0`. -/
theorem div_double_sum_allPairs_eq [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) (φAll : Cell → Cell → HDiv volume Ω)
    (hdiv : ∀ a b : Cell, HDiv.div (φAll a b) = φ0 b - φ0 a) (i j : Fin N₀) :
    HDiv.div (∑ a : Cell, ∑ b : Cell, (W i a * W j b) • φAll a b) =
      (∑ a : Cell, W i a) • coarseZeroForm W φ0 j -
        (∑ b : Cell, W j b) • coarseZeroForm W φ0 i := by
  change (HDiv.divL (mu := volume) (Ω := Ω))
    (∑ a : Cell, ∑ b : Cell, (W i a * W j b) • φAll a b) = _
  simp_rw [map_sum, map_smul, hdiv, smul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ a : Cell, ∑ b : Cell, (W i a * W j b) • φ0 b) =
      (∑ a : Cell, W i a) • coarseZeroForm W φ0 j := by
    rw [Finset.sum_smul, coarseZeroForm_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun b _ ↦ mul_smul _ _ _
  have h2 : (∑ a : Cell, ∑ b : Cell, (W i a * W j b) • φ0 a) =
      (∑ b : Cell, W j b) • coarseZeroForm W φ0 i := by
    rw [Finset.sum_comm, Finset.sum_smul, coarseZeroForm_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm (W i a), mul_smul]
  rw [h1, h2]

/-- Under `HDiv.div (φAll a b) = φ0 b - φ0 a`, the weak divergence of
`∑_a ∑_b (W_{i,a} W_{j,b}) φAll a b` belongs to `coarseScalarSpace W φ0`. -/
theorem div_double_sum_allPairs_mem_coarseScalarSpace [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) (φAll : Cell → Cell → HDiv volume Ω)
    (hdiv : ∀ a b : Cell, HDiv.div (φAll a b) = φ0 b - φ0 a) (i j : Fin N₀) :
    HDiv.div (∑ a : Cell, ∑ b : Cell, (W i a * W j b) • φAll a b) ∈ coarseScalarSpace W φ0 := by
  rw [div_double_sum_allPairs_eq W φ0 φAll hdiv i j]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (coarseZeroForm_mem_coarseScalarSpace W φ0 j))
    (Submodule.smul_mem _ _ (coarseZeroForm_mem_coarseScalarSpace W φ0 i))

/-- Interior fine-edge conservation implies zero net pairing against `oneΩ` for every ordered-pair
coarse interior 1-form. -/
theorem inner_div_coarseInteriorPairForm_eq_zero [Fintype IntEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    {φInt : IntEdge → HDiv volume Ω} {oneΩ : DomainL2 Ω}
    (hInt : ∀ e : IntEdge, ⟪HDiv.div (φInt e), oneΩ⟫_ℝ = 0) (i j : Fin N₀) :
    ⟪HDiv.div (coarseInteriorPairForm W cellL cellR φInt i j), oneΩ⟫_ℝ = 0 := by
  rw [coarseInteriorPairForm_def]
  change ⟪(HDiv.divL (mu := volume) (Ω := Ω)) (∑ e : IntEdge,
    (W i (cellL e) * W j (cellR e) - W j (cellL e) * W i (cellR e)) • φInt e), oneΩ⟫_ℝ = 0
  rw [map_sum, sum_inner]
  exact Finset.sum_eq_zero fun e _ ↦ by rw [map_smul, real_inner_smul_left, hInt e, mul_zero]

/-- Interior fine-edge conservation implies zero net pairing against `oneΩ` for every basis coarse
interior 1-form `p : CoarseIntIdx N₀`. -/
theorem inner_div_coarseInteriorOneForm_eq_zero [Fintype IntEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    {φInt : IntEdge → HDiv volume Ω} {oneΩ : DomainL2 Ω}
    (hInt : ∀ e : IntEdge, ⟪HDiv.div (φInt e), oneΩ⟫_ℝ = 0) (p : CoarseIntIdx N₀) :
    ⟪HDiv.div (coarseInteriorOneForm W cellL cellR φInt p), oneΩ⟫_ℝ = 0 := by
  rw [coarseInteriorOneForm_def]
  exact inner_div_coarseInteriorPairForm_eq_zero W cellL cellR hInt p.1.1 p.1.2

/-- Antisymmetric cancellation of coarse interior 1-forms summed over all ordered partition pairs:
`∑_i ∑_j ψ_{i,j}^1 = 0`. -/
theorem sum_coarseInteriorPairForm_eq_zero [Fintype IntEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell) (φInt : IntEdge → HDiv volume Ω) :
    (∑ i : Fin N₀, ∑ j : Fin N₀, coarseInteriorPairForm W cellL cellR φInt i j) = 0 := by
  set S : HDiv volume Ω := ∑ i : Fin N₀, ∑ j : Fin N₀, coarseInteriorPairForm W cellL cellR φInt i j
  have hneg : S = -S := by
    calc S = ∑ j : Fin N₀, ∑ i : Fin N₀, coarseInteriorPairForm W cellL cellR φInt i j :=
            Finset.sum_comm
      _ = ∑ i : Fin N₀, ∑ j : Fin N₀, -coarseInteriorPairForm W cellL cellR φInt i j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              coarseInteriorPairForm_swap W cellL cellR φInt i j
      _ = -S := by simp_rw [Finset.sum_neg_distrib]; rfl
  have htwo : (2 : ℝ) • S = 0 := by
    rw [two_smul]; conv_lhs => arg 2; rw [hneg]
    exact add_neg_cancel S
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Antisymmetric cancellation of coarse interior divergences summed over all ordered pairs:
`∑_i ∑_j ∇ · ψ_{i,j}^1 = 0`. -/
theorem sum_div_coarseInteriorPairForm_eq_zero [Fintype IntEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell) (φInt : IntEdge → HDiv volume Ω) :
    (∑ i : Fin N₀, ∑ j : Fin N₀, HDiv.div (coarseInteriorPairForm W cellL cellR φInt i j)) = 0 := by
  change (∑ i : Fin N₀, ∑ j : Fin N₀,
    (HDiv.divL (mu := volume) (Ω := Ω)) (coarseInteriorPairForm W cellL cellR φInt i j)) = 0
  simp_rw [← map_sum]; rw [sum_coarseInteriorPairForm_eq_zero, map_zero]

/-- Global discrete coarse conservation law: summing `(D F)_i` over all coarse vertices cancels all
interior fluxes and leaves only boundary flux terms. -/
theorem sum_coarseDivMatrix_mulVec_eq_boundary [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge]
    {W : Matrix (Fin N₀) Cell ℝ} (hW : IsPoUWeightMatrix W)
    (cellL cellR : IntEdge → Cell) (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    {φ0 : Cell → DomainL2 Ω} {oneΩ : DomainL2 Ω} (hφ : ∑ a : Cell, φ0 a = oneΩ)
    {φInt : IntEdge → HDiv volume Ω} (hInt : ∀ e : IntEdge, ⟪HDiv.div (φInt e), oneΩ⟫_ℝ = 0)
    (φBdry : BdryEdge → HDiv volume Ω) (F : CoarseEdgeIdx N₀ r → ℝ) :
    (∑ i : Fin N₀, (coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry *ᵥ F) i) =
      ∑ q : CoarseBdryIdx N₀ r, F (Sum.inr q) *
        ⟪HDiv.div (coarseBoundaryOneForm W bdryGroup bdryCell φBdry q.1 q.2), oneΩ⟫_ℝ := by
  simp_rw [← inner_div_coarseFlux_coarseZeroForm_eq_mulVec, ← inner_sum,
    sum_coarseZeroForm_eq_unit hW hφ]
  change ⟪(HDiv.divL (mu := volume) (Ω := Ω)) (∑ α : CoarseEdgeIdx N₀ r,
    F α • coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α), oneΩ⟫_ℝ = _
  rw [map_sum, sum_inner, Fintype.sum_sum_type]
  have hint0 : (∑ p : CoarseIntIdx N₀, ⟪(HDiv.divL (mu := volume) (Ω := Ω))
      (F (Sum.inl p) •
        coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry (Sum.inl p)), oneΩ⟫_ℝ) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by
      rw [coarseOneForm_inl, map_smul, real_inner_smul_left,
        inner_div_coarseInteriorOneForm_eq_zero W cellL cellR hInt p, mul_zero]
  rw [hint0, zero_add]; refine Finset.sum_congr rfl fun ⟨i, γ⟩ _ ↦ ?_
  rw [coarseOneForm_inr, map_smul, real_inner_smul_left]

end FluxConservation

/-! ### 2. Full Row Rank, `M_0 ≻ 0`, and Weak / Strong Coarse Divergence Surjectivity -/

section DivergenceSurjectivity

variable {d N₀ r : ℕ} {Cell IntEdge BdryEdge : Type*} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Surjectivity of `A.mulVec` is equivalent to full row rank `A.rank = N₀`. -/
theorem surjective_mulVec_iff_rank_eq {α : Type*} [Fintype α] (A : Matrix (Fin N₀) α ℝ) :
    Function.Surjective A.mulVec ↔ A.rank = N₀ := by
  refine ⟨fun hsurj ↦ ?_, fun hrank ↦ ?_⟩
  · have hsurj' : Function.Surjective A.mulVecLin := hsurj
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj']
    exact (LinearEquiv.ofTop (⊤ : Submodule ℝ (Fin N₀ → ℝ)) rfl).finrank_eq.trans
      (Module.finrank_fin_fun ℝ)
  · exact LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (hrank.trans (Module.finrank_fin_fun ℝ).symm))

section ImplicitCoarseData
variable [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge]
  {W : Matrix (Fin N₀) Cell ℝ} {cellL cellR : IntEdge → Cell}
  {bdryGroup : BdryEdge → Fin r} {bdryCell : BdryEdge → Cell}
  {φ0 : Cell → DomainL2 Ω} {φInt : IntEdge → HDiv volume Ω} {φBdry : BdryEdge → HDiv volume Ω}

/-- Surjectivity of `coarseDivMatrix.mulVec` implies linear independence of `coarseZeroForm`. -/
theorem linearIndependent_coarseZeroForm_of_surjective_coarseDivMatrix
    (hsurj : Function.Surjective
      (coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry).mulVec) :
    LinearIndependent ℝ (coarseZeroForm W φ0) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; obtain ⟨F, hF⟩ := hsurj c
  have hdot : c ⬝ᵥ c = 0 := by
    calc c ⬝ᵥ c
      _ = c ⬝ᵥ (coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry *ᵥ F) := by rw [hF]
      _ = ∑ i : Fin N₀, c i * ⟪HDiv.div (∑ α : CoarseEdgeIdx N₀ r,
            F α • coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α),
            coarseZeroForm W φ0 i⟫_ℝ := by
          simp only [dotProduct, ← inner_div_coarseFlux_coarseZeroForm_eq_mulVec]
      _ = ⟪HDiv.div (∑ α : CoarseEdgeIdx N₀ r,
            F α • coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α),
            ∑ i : Fin N₀, c i • coarseZeroForm W φ0 i⟫_ℝ := by
          rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
      _ = 0 := by rw [hc, inner_zero_right]
  exact congrFun (dotProduct_self_eq_zero.mp hdot)

/-- Surjectivity of `coarseDivMatrix.mulVec` implies `(coarseMassZero W φ0).PosDef`. -/
theorem posDef_coarseMassZero_of_surjective_coarseDivMatrix
    (hsurj : Function.Surjective
      (coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry).mulVec) :
    (coarseMassZero W φ0).PosDef :=
  (posDef_coarseMassZero_iff_linearIndependent W φ0).mpr
    (linearIndependent_coarseZeroForm_of_surjective_coarseDivMatrix hsurj)

/-- Full row rank `rank(D) = N₀` implies linear independence of `coarseZeroForm W φ0` and
`(coarseMassZero W φ0).PosDef`. -/
theorem posDef_coarseMassZero_of_rank_coarseDivMatrix_eq
    (hrank : (coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry).rank = N₀) :
    LinearIndependent ℝ (coarseZeroForm W φ0) ∧ (coarseMassZero W φ0).PosDef :=
  let hsurj := (surjective_mulVec_iff_rank_eq _).mpr hrank
  ⟨linearIndependent_coarseZeroForm_of_surjective_coarseDivMatrix hsurj,
    posDef_coarseMassZero_of_surjective_coarseDivMatrix hsurj⟩

/-- Weak / Galerkin coarse divergence surjectivity onto `coarseScalarSpace W φ0`. -/
theorem exists_coarseFlux_weak_div_eq_of_surjective
    (hsurj : Function.Surjective
      (coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry).mulVec)
    {q : DomainL2 Ω} (hq : q ∈ coarseScalarSpace W φ0) :
    ∃ v ∈ coarseFluxSpace W cellL cellR bdryGroup bdryCell φInt φBdry,
      ∀ q' ∈ coarseScalarSpace W φ0, ⟪HDiv.div v, q'⟫_ℝ = ⟪q, q'⟫_ℝ := by
  rw [coarseScalarSpace_def] at hq
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hq
  obtain ⟨F, hF⟩ := hsurj (coarseMassZero W φ0 *ᵥ c)
  refine ⟨∑ α : CoarseEdgeIdx N₀ r, F α • coarseOneForm W cellL cellR bdryGroup bdryCell
      φInt φBdry α, Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _
      (coarseOneForm_mem_coarseFluxSpace W cellL cellR bdryGroup bdryCell φInt φBdry α), ?_⟩
  intro q' hq'; rw [coarseScalarSpace_def] at hq'
  obtain ⟨d, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hq'
  rw [inner_sum, inner_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_right, inner_div_coarseFlux_coarseZeroForm_eq_mulVec,
    inner_coarseScalar_eq_mulVec, hF]

/-- Subspace invariance `\nabla \cdot \mathcal{W}^1 \subseteq \mathcal{W}^0` from basis forms. -/
theorem div_mem_coarseScalarSpace_of_mem_coarseFluxSpace
    (hinv : ∀ α : CoarseEdgeIdx N₀ r, HDiv.div (coarseOneForm W cellL cellR bdryGroup bdryCell
      φInt φBdry α) ∈ coarseScalarSpace W φ0)
    {v : HDiv volume Ω} (hv : v ∈ coarseFluxSpace W cellL cellR bdryGroup bdryCell φInt φBdry) :
    HDiv.div v ∈ coarseScalarSpace W φ0 := by
  refine (?_ : coarseFluxSpace W cellL cellR bdryGroup bdryCell φInt φBdry ≤
    (coarseScalarSpace W φ0).comap (HDiv.divL (mu := volume) (Ω := Ω)).toLinearMap) hv
  rw [coarseFluxSpace_def, Submodule.span_le]; rintro _ ⟨α, rfl⟩; exact hinv α

/-- Strong `L^2(Ω)` coarse divergence surjectivity under subspace invariance. -/
theorem exists_coarseFlux_div_eq_of_surjective
    (hsurj : Function.Surjective
      (coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry).mulVec)
    (hinv : ∀ α : CoarseEdgeIdx N₀ r, HDiv.div (coarseOneForm W cellL cellR bdryGroup bdryCell
      φInt φBdry α) ∈ coarseScalarSpace W φ0)
    {q : DomainL2 Ω} (hq : q ∈ coarseScalarSpace W φ0) :
    ∃ v ∈ coarseFluxSpace W cellL cellR bdryGroup bdryCell φInt φBdry, HDiv.div v = q := by
  obtain ⟨v, hv, hweak⟩ := exists_coarseFlux_weak_div_eq_of_surjective hsurj hq
  have hmem : HDiv.div v - q ∈ coarseScalarSpace W φ0 :=
    Submodule.sub_mem _ (div_mem_coarseScalarSpace_of_mem_coarseFluxSpace hinv hv) hq
  have horth : ⟪HDiv.div v - q, HDiv.div v - q⟫_ℝ = 0 := by
    rw [inner_sub_left, hweak (HDiv.div v - q) hmem, sub_self]
  exact ⟨v, hv, sub_eq_zero.mp (inner_self_eq_zero.mp horth)⟩
end ImplicitCoarseData

/-- Full row rank `N₀`, `M_0 ≻ 0`, and weak coarse divergence surjectivity from
`(boundaryAggregateGram W bdryGroup bdryCell φ0 φBdry).PosDef`. -/
theorem exists_coarseFlux_weak_div_eq_of_posDef_sum_boundary
    [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge] [DecidableEq BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell) (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (hsupp : ∀ γ : Fin r, ∀ e ∈ bdryEdgeGroup bdryGroup γ, ∀ a : Cell, a ≠ bdryCell e →
      ⟪HDiv.div (φBdry e), φ0 a⟫_ℝ = 0)
    (hpos : (boundaryAggregateGram W bdryGroup bdryCell φ0 φBdry).PosDef) :
    (coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry).rank = N₀ ∧
      (coarseMassZero W φ0).PosDef ∧ ∀ q ∈ coarseScalarSpace W φ0,
        ∃ v ∈ coarseFluxSpace W cellL cellR bdryGroup bdryCell φInt φBdry,
          ∀ q' ∈ coarseScalarSpace W φ0, ⟪HDiv.div v, q'⟫_ℝ = ⟪q, q'⟫_ℝ :=
  let hsurj := surjective_coarseDivMatrix_of_posDef_sum_boundary
    W cellL cellR bdryGroup bdryCell φ0 φInt φBdry hsupp hpos
  ⟨rank_coarseDivMatrix_eq_of_posDef_sum_boundary W cellL cellR bdryGroup bdryCell φ0 φInt φBdry
      hsupp hpos, posDef_coarseMassZero_of_surjective_coarseDivMatrix hsurj,
    fun _ hq ↦ exists_coarseFlux_weak_div_eq_of_surjective hsurj hq⟩
end DivergenceSurjectivity

/-! ### 3. Concrete 3-Cell 1D `HDiv` Mesh & Counterexample to Unprojected `∇ · W^1 ⊆ W^0` -/

section ThreeCellMesh

/-- The open 1D three-cell interval domain `(0, 3) ⊆ EuclideanSpace ℝ (Fin 1)`. -/
def threeCellDomain : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x | x 0 ∈ Set.Ioo (0 : ℝ) 3}, isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)⟩
theorem threeCellDomain_def :
    (threeCellDomain : Set (EuclideanSpace ℝ (Fin 1))) = {x | x 0 ∈ Set.Ioo (0 : ℝ) 3} := by rfl
@[simp, grind =] theorem mem_threeCellDomain_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ threeCellDomain ↔ x 0 ∈ Set.Ioo (0 : ℝ) 3 := by rfl

/-- The `a`-th fine mesh subinterval `(a, a + 1) ⊆ (0, 3)` for `a : Fin 3`. -/
def threeCellSet (a : Fin 3) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Ioo (a : ℝ) ((a : ℝ) + 1)}
theorem threeCellSet_def (a : Fin 3) :
    threeCellSet a = {x | x 0 ∈ Set.Ioo (a : ℝ) ((a : ℝ) + 1)} := by rfl
@[simp, grind =] theorem mem_threeCellSet_iff {a : Fin 3} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ threeCellSet a ↔ x 0 ∈ Set.Ioo (a : ℝ) ((a : ℝ) + 1) := by rfl

private abbrev E₁ := EuclideanSpace ℝ (Fin 1)
private noncomputable abbrev μ₃ : Measure E₁ := volume.restrict (threeCellDomain : Set E₁)

private noncomputable def euclidOneEquiv : E₁ ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := ((sq_eq_sq₀ (norm_nonneg x) (norm_nonneg (x 0))).mp
    (by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one])).symm

private lemma volume_coord_Ioo (a b : ℝ) :
    volume {x : E₁ | x 0 ∈ Set.Ioo a b} = ENNReal.ofReal (b - a) := by
  change volume (euclidOneEquiv ⁻¹' Set.Ioo a b) = _
  rw [euclidOneEquiv.measurePreserving.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]
private lemma volume_coord_eq_singleton (c : ℝ) : volume {x : E₁ | x 0 = c} = 0 := by
  change volume (euclidOneEquiv ⁻¹' {c}) = 0
  rw [euclidOneEquiv.measurePreserving.measure_preimage
    (measurableSet_singleton c).nullMeasurableSet, Real.volume_singleton]
private lemma isBounded_threeCellDomain : IsBounded (threeCellDomain : Set E₁) := by
  refine (Metric.isBounded_ball (x := (0 : E₁)) (r := 4)).subset fun x hx ↦ ?_
  rw [Metric.mem_ball, dist_zero_right, ← euclidOneEquiv.norm_map]; change |x 0| < 4
  have hx' : 0 < x 0 ∧ x 0 < 3 := hx; exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Restricted Lebesgue measure on `threeCellDomain` is finite. -/
scoped instance instIsFiniteMeasureThreeCellDomain :
    IsFiniteMeasure (volume.restrict (threeCellDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
  ⟨by simpa using isBounded_threeCellDomain.measure_lt_top⟩

private lemma measurableSet_threeCellSet (a : Fin 3) : MeasurableSet (threeCellSet a) :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).measurableSet
private lemma threeCellSet_subset (a : Fin 3) : threeCellSet a ⊆ (threeCellDomain : Set E₁) := by
  intro x hx; rw [mem_threeCellSet_iff] at hx
  have ha3 : (a : ℝ) + 1 ≤ 3 := by exact_mod_cast (by omega : a.1 + 1 ≤ 3)
  exact ⟨(Nat.cast_nonneg a.1).trans_lt hx.1, hx.2.trans_le ha3⟩
private lemma restrict_volume_threeCellSet (a : Fin 3) : μ₃ (threeCellSet a) = 1 := by
  rw [Measure.restrict_apply (measurableSet_threeCellSet a),
    Set.inter_eq_self_of_subset_left (threeCellSet_subset a), threeCellSet_def, volume_coord_Ioo]
  norm_num

/-- Fine piecewise-constant `dgP_0` indicator basis `φ_a^{P_0} = 1_{(a, a+1)}` on `(0, 3)`. -/
noncomputable def threeCellFineZero (a : Fin 3) : DomainL2 threeCellDomain :=
  indicatorConstLp 2 (measurableSet_threeCellSet a) (measure_ne_top _ _) (1 : ℝ)
private lemma threeCellFineZero_ae (a : Fin 3) :
    ∀ᵐ x ∂μ₃, threeCellFineZero a x = (threeCellSet a).indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [threeCellFineZero]; exact indicatorConstLp_coeFn

/-- Orthonormality of the 3-cell fine `dgP_0` basis: `⟪φ_a^{P_0}, φ_b^{P_0}⟫ = δ_{a,b}`. -/
theorem inner_threeCellFineZero (a b : Fin 3) :
    ⟪threeCellFineZero a, threeCellFineZero b⟫_ℝ = if a = b then 1 else 0 := by
  rw [L2.inner_def]; split_ifs with hab
  · subst hab
    have hae : (fun x ↦ ⟪threeCellFineZero a x, threeCellFineZero a x⟫_ℝ) =ᵐ[μ₃]
        (threeCellSet a).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [threeCellFineZero_ae a] with x hx
      rw [hx]; by_cases hmem : x ∈ threeCellSet a <;> simp [hmem]
    rw [integral_congr_ae hae, integral_indicator (measurableSet_threeCellSet a), setIntegral_const,
      Measure.real, restrict_volume_threeCellSet]; simp
  · have hdisj : Disjoint (threeCellSet a) (threeCellSet b) :=
      Set.disjoint_left.mpr fun x ha hb ↦ by
        rw [mem_threeCellSet_iff] at ha hb
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · linarith [ha.2, hb.1, (show (a : ℝ) + 1 ≤ b by exact_mod_cast (by omega : a.1 + 1 ≤ b.1))]
        · linarith [hb.2, ha.1, (show (b : ℝ) + 1 ≤ a by exact_mod_cast (by omega : b.1 + 1 ≤ a.1))]
    have hae : (fun x ↦ ⟪threeCellFineZero a x, threeCellFineZero b x⟫_ℝ) =ᵐ[μ₃] 0 := by
      filter_upwards [threeCellFineZero_ae a, threeCellFineZero_ae b] with x hxa hxb
      rw [hxa, hxb]; by_cases hmem : x ∈ threeCellSet a
      · simp [hmem, Set.disjoint_left.mp hdisj hmem]
      · simp [hmem]
    exact (integral_congr_ae hae).trans (integral_zero _ _)

private lemma ae_threeCell_indicators : ∀ᵐ x ∂μ₃,
    ((threeCellSet 0).indicator (fun _ ↦ (1 : ℝ)) x = 1 ∧
      (threeCellSet 1).indicator (fun _ ↦ (1 : ℝ)) x = 0 ∧
      (threeCellSet 2).indicator (fun _ ↦ (1 : ℝ)) x = 0 ∧ ¬(1 < x 0) ∧ ¬(2 < x 0)) ∨
    ((threeCellSet 0).indicator (fun _ ↦ (1 : ℝ)) x = 0 ∧
      (threeCellSet 1).indicator (fun _ ↦ (1 : ℝ)) x = 1 ∧
      (threeCellSet 2).indicator (fun _ ↦ (1 : ℝ)) x = 0 ∧ 1 < x 0 ∧ ¬(2 < x 0)) ∨
    ((threeCellSet 0).indicator (fun _ ↦ (1 : ℝ)) x = 0 ∧
      (threeCellSet 1).indicator (fun _ ↦ (1 : ℝ)) x = 0 ∧
      (threeCellSet 2).indicator (fun _ ↦ (1 : ℝ)) x = 1 ∧ 1 < x 0 ∧ 2 < x 0) := by
  rw [ae_restrict_iff' threeCellDomain.isOpen.measurableSet]
  have h1 : ∀ᵐ x : E₁ ∂volume, x 0 ≠ 1 :=
    ae_iff.mpr (by simpa [not_not] using volume_coord_eq_singleton 1)
  have h2 : ∀ᵐ x : E₁ ∂volume, x 0 ≠ 2 :=
    ae_iff.mpr (by simpa [not_not] using volume_coord_eq_singleton 2)
  filter_upwards [h1, h2] with x hx1 hx2 hxdom
  have hx03 : 0 < x 0 ∧ x 0 < 3 := hxdom
  have hm0 : x ∈ threeCellSet 0 ↔ 0 < x 0 ∧ x 0 < 1 := by simp [mem_threeCellSet_iff]
  have hm1 : x ∈ threeCellSet 1 ↔ 1 < x 0 ∧ x 0 < 2 := by
    rw [mem_threeCellSet_iff]; norm_num [Set.mem_Ioo]
  have hm2 : x ∈ threeCellSet 2 ↔ 2 < x 0 ∧ x 0 < 3 := by
    rw [mem_threeCellSet_iff]; norm_num [Set.mem_Ioo]
  rcases lt_trichotomy (x 0) 1 with hlt1 | heq1 | hgt1
  · exact Or.inl ⟨Set.indicator_of_mem (hm0.mpr ⟨hx03.1, hlt1⟩) _,
      Set.indicator_of_notMem (fun h ↦ by linarith [(hm1.mp h).1]) _,
      Set.indicator_of_notMem (fun h ↦ by linarith [(hm2.mp h).1]) _, by linarith, by linarith⟩
  · exact absurd heq1 hx1
  · rcases lt_trichotomy (x 0) 2 with hlt2 | heq2 | hgt2
    · exact Or.inr (Or.inl ⟨Set.indicator_of_notMem (fun h ↦ by linarith [(hm0.mp h).2]) _,
        Set.indicator_of_mem (hm1.mpr ⟨hgt1, hlt2⟩) _,
        Set.indicator_of_notMem (fun h ↦ by linarith [(hm2.mp h).1]) _, hgt1, by linarith⟩)
    · exact absurd heq2 hx2
    · exact Or.inr (Or.inr ⟨Set.indicator_of_notMem (fun h ↦ by linarith [(hm0.mp h).2]) _,
        Set.indicator_of_notMem (fun h ↦ by linarith [(hm1.mp h).2]) _,
        Set.indicator_of_mem (hm2.mpr ⟨hgt2, hx03.2⟩) _, hgt1, hgt2⟩)

/-- Fine partition-of-unity sum on `(0, 3)`: the three cell indicators sum in `L^2(0, 3)` to `1`. -/
theorem sum_threeCellFineZero_eq_const_one :
    ∑ a : Fin 3, threeCellFineZero a =
      Lp.const 2 (volume.restrict (threeCellDomain : Set (EuclideanSpace ℝ (Fin 1)))) (1 : ℝ) := by
  apply Lp.ext; rw [Fin.sum_univ_three]
  filter_upwards [Lp.coeFn_add (threeCellFineZero 0 + threeCellFineZero 1) (threeCellFineZero 2),
    Lp.coeFn_add (threeCellFineZero 0) (threeCellFineZero 1), threeCellFineZero_ae 0,
    threeCellFineZero_ae 1, threeCellFineZero_ae 2, Lp.coeFn_const 2 μ₃ (1 : ℝ),
    ae_threeCell_indicators] with x hadd1 hadd2 h0 h1 h2 hc hx
  change (threeCellFineZero 0 + threeCellFineZero 1 + threeCellFineZero 2) x = _
  rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, h0, h1, h2, hc, Function.const_apply]
  rcases hx with ⟨i0, i1, i2, -, -⟩ | ⟨i0, i1, i2, -, -⟩ | ⟨i0, i1, i2, -, -⟩ <;>
    rw [i0, i1, i2] <;> norm_num

private noncomputable def scalarW1pToHDivL :
    W1p volume threeCellDomain 2 →L[ℝ] HDiv volume threeCellDomain :=
  sobolevH1VecToHDivL.comp (LinearMap.mkContinuous
    ({ toFun := fun u ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u), map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } :
      W1p volume threeCellDomain 2 →ₗ[ℝ] SobolevH1Vec threeCellDomain) 1 fun u ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; exact le_rfl)
private lemma div_scalarW1pToHDivL (u : W1p volume threeCellDomain 2) :
    HDiv.div (scalarW1pToHDivL u) = w1pPartialDerivL 0 u := by
  rw [scalarW1pToHDivL, ContinuousLinearMap.comp_apply, div_sobolevH1VecToHDivL,
    sobolevDivL_apply, Fin.sum_univ_one]; rfl
private lemma threeCellCoordExists : ∃ v : W1p volume threeCellDomain 2,
    (∀ᵐ x ∂μ₃, W1p.value v x = x 0) ∧
      (∀ᵐ x ∂μ₃, W1p.gradient v x = EuclideanSpace.single 0 (1 : ℝ)) := by
  obtain ⟨v, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume)
    (Omega := threeCellDomain) (p := 2) isBounded_threeCellDomain
    (InnerProductSpace.toDual ℝ E₁ (EuclideanSpace.single 0 (1 : ℝ)))
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [hv] with x hx
    rw [hx, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]; simp
  · filter_upwards [hg] with x hx; simpa using hx
private noncomputable def coordW1p : W1p volume threeCellDomain 2 := threeCellCoordExists.choose
private lemma partialDeriv_posPartAbove_coord_ae {k : ℝ} (hk : 0 ≤ k) : ∀ᵐ x ∂μ₃,
    w1pPartialDerivL 0 (W1p.posPartAbove (by simp : (2 : ℝ≥0∞) ≠ ∞) hk coordW1p) x =
      if k < x 0 then 1 else 0 := by
  have hv0 : ∀ᵐ x ∂μ₃, W1p.value coordW1p x = x 0 := threeCellCoordExists.choose_spec.1
  have hg0 : ∀ᵐ x ∂μ₃, W1p.gradient coordW1p x = EuclideanSpace.single 0 (1 : ℝ) :=
    threeCellCoordExists.choose_spec.2
  filter_upwards [
    w1pPartialDerivL_apply_ae 0 (W1p.posPartAbove (by simp : (2 : ℝ≥0∞) ≠ ∞) hk coordW1p),
    W1p.gradient_posPartAbove_ae (by simp : (2 : ℝ≥0∞) ≠ ∞) hk coordW1p, hv0, hg0]
    with x hp hg hv hgc
  rw [hp, hg]; by_cases hlt : k < x 0
  · have hmem : x ∈ {y : E₁ | k < W1p.value coordW1p y} := by rw [Set.mem_ofPred_eq, hv]; exact hlt
    rw [Set.indicator_of_mem hmem, hgc, EuclideanSpace.inner_single_right]; simp [hlt]
  · have hnot : x ∉ {y : E₁ | k < W1p.value coordW1p y} := by rw [Set.mem_ofPred_eq, hv]; exact hlt
    simp [Set.indicator_of_notMem hnot, hlt]
private noncomputable def hingeOneW1p : W1p volume threeCellDomain 2 :=
  W1p.posPartAbove (by simp : (2 : ℝ≥0∞) ≠ ∞) zero_le_one coordW1p
private noncomputable def hingeTwoW1p : W1p volume threeCellDomain 2 :=
  W1p.posPartAbove (by simp : (2 : ℝ≥0∞) ≠ ∞) (by norm_num : (0 : ℝ) ≤ 2) coordW1p
private lemma partialDeriv_const_one :
    w1pPartialDerivL 0 (W1p.const 1 : W1p volume threeCellDomain 2) = 0 := by
  rw [w1pPartialDerivL_def, ContinuousLinearMap.comp_apply, W1p.gradientL_apply,
    W1p.gradient_const, map_zero]
private lemma partialDeriv_coordW1p :
    w1pPartialDerivL 0 coordW1p =
      threeCellFineZero 0 + threeCellFineZero 1 + threeCellFineZero 2 := by
  have hg0 : ∀ᵐ x ∂μ₃, W1p.gradient coordW1p x = EuclideanSpace.single 0 (1 : ℝ) :=
    threeCellCoordExists.choose_spec.2
  have hsum := sum_threeCellFineZero_eq_const_one
  rw [Fin.sum_univ_three] at hsum; rw [hsum]; apply Lp.ext
  filter_upwards [w1pPartialDerivL_apply_ae 0 coordW1p, hg0, Lp.coeFn_const 2 μ₃ (1 : ℝ)]
    with x hx1 hx2 hc
  rw [hx1, hx2, hc, Function.const_apply, EuclideanSpace.inner_single_right]; simp
private lemma partialDeriv_hingeOneW1p :
    w1pPartialDerivL 0 hingeOneW1p = threeCellFineZero 1 + threeCellFineZero 2 := by
  rw [hingeOneW1p]; apply Lp.ext
  filter_upwards [partialDeriv_posPartAbove_coord_ae zero_le_one,
    Lp.coeFn_add (threeCellFineZero 1) (threeCellFineZero 2),
    threeCellFineZero_ae 1, threeCellFineZero_ae 2, ae_threeCell_indicators] with x hp hadd h1 h2 hx
  change w1pPartialDerivL 0 (W1p.posPartAbove _ zero_le_one coordW1p) x =
    (threeCellFineZero 1 + threeCellFineZero 2) x
  rw [hp, hadd, Pi.add_apply, h1, h2]
  rcases hx with ⟨-, i1, i2, hc1, -⟩ | ⟨-, i1, i2, hc1, -⟩ | ⟨-, i1, i2, hc1, -⟩ <;>
    simp [i1, i2, hc1]
private lemma partialDeriv_hingeTwoW1p :
    w1pPartialDerivL 0 hingeTwoW1p = threeCellFineZero 2 := by
  rw [hingeTwoW1p]; apply Lp.ext
  filter_upwards [partialDeriv_posPartAbove_coord_ae (by norm_num : (0 : ℝ) ≤ 2),
    threeCellFineZero_ae 2, ae_threeCell_indicators] with x hp h2 hx
  rw [hp, h2]
  rcases hx with ⟨-, -, i2, -, hc2⟩ | ⟨-, -, i2, -, hc2⟩ | ⟨-, -, i2, -, hc2⟩ <;> simp [i2, hc2]

/-- Continuous piecewise-affine 1D `\mathrm{RT}_0` interior hat basis at `x = 1` and `x = 2`. -/
noncomputable def threeCellFineInt : Fin 2 → HDiv volume threeCellDomain :=
  ![scalarW1pToHDivL (coordW1p - (2 : ℝ) • hingeOneW1p + hingeTwoW1p),
    scalarW1pToHDivL (hingeOneW1p - (2 : ℝ) • hingeTwoW1p)]

/-- Continuous piecewise-affine 1D `\mathrm{RT}_0` boundary ramp basis at `x = 0` and `x = 3`. -/
noncomputable def threeCellFineBdry : Fin 2 → HDiv volume threeCellDomain :=
  ![scalarW1pToHDivL (coordW1p - (W1p.const 1 : W1p volume threeCellDomain 2) - hingeOneW1p),
    scalarW1pToHDivL hingeTwoW1p]

/-- Left adjacent cell map `cellL = ![0, 1]` on the 3-cell 1D mesh. -/
def threeCellCellL : Fin 2 → Fin 3 := ![0, 1]
theorem threeCellCellL_def : threeCellCellL = ![0, 1] := by rfl
/-- Right adjacent cell map `cellR = ![1, 2]` on the 3-cell 1D mesh. -/
def threeCellCellR : Fin 2 → Fin 3 := ![1, 2]
theorem threeCellCellR_def : threeCellCellR = ![1, 2] := by rfl
/-- Boundary-adjacent cell map `bdryCell = ![0, 2]` on the 3-cell 1D mesh. -/
def threeCellBdryCell : Fin 2 → Fin 3 := ![0, 2]
theorem threeCellBdryCell_def : threeCellBdryCell = ![0, 2] := by rfl
/-- Strictly positive `2 × 3` PoU weight matrix `W = [[3/4, 1/3, 1/4], [1/4, 2/3, 3/4]]`. -/
noncomputable def threeCellWeightMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![3 / 4, 1 / 3, 1 / 4], ![1 / 4, 2 / 3, 3 / 4]]
theorem threeCellWeightMatrix_def :
    threeCellWeightMatrix = Matrix.of ![![3 / 4, 1 / 3, 1 / 4], ![1 / 4, 2 / 3, 3 / 4]] := by rfl

/-- Weak divergence `∇ · φ_0^{int} = φ_0^{P_0} - φ_1^{P_0}`. -/
theorem div_threeCellFineInt_zero :
    HDiv.div (threeCellFineInt 0) = threeCellFineZero 0 - threeCellFineZero 1 := by
  rw [threeCellFineInt, Matrix.cons_val_zero, div_scalarW1pToHDivL, map_add, map_sub, map_smul,
    partialDeriv_coordW1p, partialDeriv_hingeOneW1p, partialDeriv_hingeTwoW1p]; module
/-- Weak divergence `∇ · φ_1^{int} = φ_1^{P_0} - φ_2^{P_0}`. -/
theorem div_threeCellFineInt_one :
    HDiv.div (threeCellFineInt 1) = threeCellFineZero 1 - threeCellFineZero 2 := by
  rw [threeCellFineInt, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_scalarW1pToHDivL, map_sub,
    map_smul, partialDeriv_hingeOneW1p, partialDeriv_hingeTwoW1p]; module
/-- Weak divergence `∇ · φ_0^{bdry} = φ_0^{P_0}`. -/
theorem div_threeCellFineBdry_zero :
    HDiv.div (threeCellFineBdry 0) = threeCellFineZero 0 := by
  rw [threeCellFineBdry, Matrix.cons_val_zero, div_scalarW1pToHDivL, map_sub, map_sub,
    partialDeriv_coordW1p, partialDeriv_const_one, partialDeriv_hingeOneW1p]; module
/-- Weak divergence `∇ · φ_1^{bdry} = φ_2^{P_0}`. -/
theorem div_threeCellFineBdry_one :
    HDiv.div (threeCellFineBdry 1) = threeCellFineZero 2 := by
  rw [threeCellFineBdry, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_scalarW1pToHDivL,
    partialDeriv_hingeTwoW1p]

/-- `threeCellWeightMatrix` is a valid partition-of-unity weight matrix. -/
theorem isPoUWeightMatrix_threeCellWeightMatrix : IsPoUWeightMatrix threeCellWeightMatrix := by
  rw [isPoUWeightMatrix_iff]; refine ⟨fun i a ↦ ?_, fun a ↦ ?_⟩
  · fin_cases i <;> fin_cases a <;> norm_num [threeCellWeightMatrix_def]
  · fin_cases a <;> simp [Fin.sum_univ_two, threeCellWeightMatrix_def] <;> norm_num

/-- Boundary divergence localization on the 3-cell mesh. -/
theorem boundary_support_threeCell (γ : Fin 2) :
    ∀ e ∈ bdryEdgeGroup id γ, ∀ a : Fin 3, a ≠ threeCellBdryCell e →
      ⟪HDiv.div (threeCellFineBdry e), threeCellFineZero a⟫_ℝ = 0 := by
  rw [Fin.forall_fin_two]; refine ⟨fun _ a hne ↦ ?_, fun _ a hne ↦ ?_⟩
  · rw [div_threeCellFineBdry_zero, inner_threeCellFineZero]
    have ha : (0 : Fin 3) ≠ a := fun h ↦ hne h.symm; simp [ha]
  · rw [div_threeCellFineBdry_one, inner_threeCellFineZero]
    have ha : (2 : Fin 3) ≠ a := fun h ↦ hne h.symm; simp [ha]

/-- Both boundary orientation pairings on the 3-cell mesh equal `1 > 0`. -/
theorem boundaryOrientationCoeff_threeCell :
    ∀ e : Fin 2,
      boundaryOrientationCoeff threeCellFineZero threeCellBdryCell threeCellFineBdry e = 1 := by
  rw [Fin.forall_fin_two]
  exact ⟨by rw [boundaryOrientationCoeff_apply, div_threeCellFineBdry_zero]
            simpa [threeCellBdryCell_def] using inner_threeCellFineZero 0 0,
    by rw [boundaryOrientationCoeff_apply, div_threeCellFineBdry_one]
       simpa [threeCellBdryCell_def] using inner_threeCellFineZero 2 2⟩

private lemma boundaryAggregateGram_threeCell_eq :
    boundaryAggregateGram threeCellWeightMatrix id threeCellBdryCell threeCellFineZero
      threeCellFineBdry = Matrix.of ![![5 / 8, 3 / 8], ![3 / 8, 5 / 8]] := by
  have hsum : boundaryAggregateGram threeCellWeightMatrix id threeCellBdryCell threeCellFineZero
      threeCellFineBdry = ∑ γ : Fin 2,
        coarseBoundaryDivBlock threeCellWeightMatrix threeCellCellL threeCellCellR id
          threeCellBdryCell threeCellFineZero threeCellFineInt threeCellFineBdry γ := by
    rw [boundaryAggregateGram_def]; exact Finset.sum_congr rfl fun γ _ ↦
      (coarseBoundaryDivBlock_eq_mul_diag_mul_transpose threeCellWeightMatrix threeCellCellL
        threeCellCellR id threeCellBdryCell threeCellFineZero threeCellFineInt threeCellFineBdry
        (boundary_support_threeCell γ)).symm
  rw [hsum]; ext i α; rw [Matrix.sum_apply, Fin.sum_univ_two,
    coarseBoundaryDivBlock_apply_eq_sum _ _ _ _ _ _ _ _ (boundary_support_threeCell 0),
    coarseBoundaryDivBlock_apply_eq_sum _ _ _ _ _ _ _ _ (boundary_support_threeCell 1)]
  have hg0 : bdryEdgeGroup (id : Fin 2 → Fin 2) 0 = {0} := by ext e; fin_cases e <;> simp
  have hg1 : bdryEdgeGroup (id : Fin 2 → Fin 2) 1 = {1} := by ext e; fin_cases e <;> simp
  rw [hg0, hg1, Finset.sum_singleton, Finset.sum_singleton, boundaryOrientationCoeff_threeCell,
    boundaryOrientationCoeff_threeCell]
  fin_cases i <;> fin_cases α <;> norm_num [threeCellWeightMatrix_def, threeCellBdryCell_def]

/-- The `2 × 2` aggregate boundary Gram matrix `G_∂ = [[5/8, 3/8], [3/8, 5/8]]` is positive
definite. -/
theorem posDef_boundaryAggregateGram_threeCell :
    (boundaryAggregateGram threeCellWeightMatrix id threeCellBdryCell threeCellFineZero
      threeCellFineBdry).PosDef := by
  rw [boundaryAggregateGram_threeCell_eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    fun x hx ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsq : x 0 * (5 / 8 * x 0 + 3 / 8 * x 1) + x 1 * (3 / 8 * x 0 + 5 / 8 * x 1) =
      (1 / 8) * (x 0 - x 1) ^ 2 + (1 / 2) * (x 0 + x 1) ^ 2 := by ring
  rw [hsq]; by_contra hle
  have h1 : x 0 - x 1 = 0 :=
    sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1)])
  have h2 : x 0 + x 1 = 0 :=
    sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1)])
  exact hx (funext (Fin.forall_fin_two.mpr ⟨show x 0 = 0 by linarith, show x 1 = 0 by linarith⟩))

private lemma cell_inner_relation_of_mem_coarseScalarSpace {q : DomainL2 threeCellDomain}
    (hq : q ∈ coarseScalarSpace threeCellWeightMatrix threeCellFineZero) :
    ⟪q, threeCellFineZero 0⟫_ℝ - 6 * ⟪q, threeCellFineZero 1⟫_ℝ +
      5 * ⟪q, threeCellFineZero 2⟫_ℝ = 0 := by
  rw [coarseScalarSpace_def] at hq
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hq
  have evalCell : ∀ b : Fin 3,
      ⟪∑ i : Fin 2, c i • coarseZeroForm threeCellWeightMatrix threeCellFineZero i,
        threeCellFineZero b⟫_ℝ =
        c 0 * threeCellWeightMatrix 0 b + c 1 * threeCellWeightMatrix 1 b := fun b ↦ by
    rw [Fin.sum_univ_two, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      coarseZeroForm_apply, coarseZeroForm_apply, sum_inner, sum_inner]
    simp only [Fin.sum_univ_three, real_inner_smul_left, inner_threeCellFineZero]
    fin_cases b <;> simp
  rw [evalCell 0, evalCell 1, evalCell 2]
  have hw : threeCellWeightMatrix 0 0 = 3 / 4 ∧ threeCellWeightMatrix 1 0 = 1 / 4 ∧
      threeCellWeightMatrix 0 1 = 1 / 3 ∧ threeCellWeightMatrix 1 1 = 2 / 3 ∧
      threeCellWeightMatrix 0 2 = 1 / 4 ∧ threeCellWeightMatrix 1 2 = 3 / 4 := by
    norm_num [threeCellWeightMatrix_def]
  rcases hw with ⟨h00, h10, h01, h11, h02, h12⟩; rw [h00, h10, h01, h11, h02, h12]; ring

/-- On the 3-cell 1D mesh, `HDiv.div (coarseInteriorPairForm ... 0 1)` does not lie in
`coarseScalarSpace threeCellWeightMatrix threeCellFineZero`. -/
theorem not_div_coarseInteriorPairForm_threeCell_mem :
    HDiv.div (coarseInteriorPairForm threeCellWeightMatrix threeCellCellL threeCellCellR
      threeCellFineInt 0 1) ∉ coarseScalarSpace threeCellWeightMatrix threeCellFineZero := by
  intro hmem; have hrel := cell_inner_relation_of_mem_coarseScalarSpace hmem
  have hdiv : HDiv.div (coarseInteriorPairForm threeCellWeightMatrix threeCellCellL threeCellCellR
      threeCellFineInt 0 1) = (5 / 12 : ℝ) • threeCellFineZero 0 -
        (1 / 3 : ℝ) • threeCellFineZero 1 - (1 / 12 : ℝ) • threeCellFineZero 2 := by
    rw [coarseInteriorPairForm_def, Fin.sum_univ_two]
    change (HDiv.divL (mu := volume) (Ω := threeCellDomain)) _ = _; rw [map_add, map_smul, map_smul]
    change _ • HDiv.div (threeCellFineInt 0) + _ • HDiv.div (threeCellFineInt 1) = _
    rw [div_threeCellFineInt_zero, div_threeCellFineInt_one]
    have hc : threeCellWeightMatrix 0 (threeCellCellL 0) *
          threeCellWeightMatrix 1 (threeCellCellR 0) -
          threeCellWeightMatrix 1 (threeCellCellL 0) *
            threeCellWeightMatrix 0 (threeCellCellR 0) = 5 / 12 ∧
        threeCellWeightMatrix 0 (threeCellCellL 1) *
          threeCellWeightMatrix 1 (threeCellCellR 1) -
          threeCellWeightMatrix 1 (threeCellCellL 1) *
            threeCellWeightMatrix 0 (threeCellCellR 1) = 1 / 12 := by
      norm_num [threeCellWeightMatrix_def, threeCellCellL_def, threeCellCellR_def]
    rw [hc.1, hc.2]; module
  rw [hdiv] at hrel; simp only [inner_sub_left, real_inner_smul_left, inner_threeCellFineZero]
    at hrel; norm_num at hrel

/-- On the 3-cell 1D mesh, `HDiv.div (coarseBoundaryOneForm ... 0 0)` does not lie in
`coarseScalarSpace threeCellWeightMatrix threeCellFineZero`. -/
theorem not_div_coarseBoundaryOneForm_threeCell_mem :
    HDiv.div (coarseBoundaryOneForm threeCellWeightMatrix id threeCellBdryCell
      threeCellFineBdry 0 0) ∉ coarseScalarSpace threeCellWeightMatrix threeCellFineZero := by
  intro hmem; have hrel := cell_inner_relation_of_mem_coarseScalarSpace hmem
  have hg0 : bdryEdgeGroup (id : Fin 2 → Fin 2) 0 = {0} := by ext e; fin_cases e <;> simp
  have hdiv : HDiv.div (coarseBoundaryOneForm threeCellWeightMatrix id threeCellBdryCell
      threeCellFineBdry 0 0) = (3 / 4 : ℝ) • threeCellFineZero 0 := by
    rw [coarseBoundaryOneForm_apply, hg0, Finset.sum_singleton]
    change (HDiv.divL (mu := volume) (Ω := threeCellDomain)) _ = _; rw [map_smul]
    change threeCellWeightMatrix 0 (threeCellBdryCell 0) • HDiv.div (threeCellFineBdry 0) = _
    rw [div_threeCellFineBdry_zero]
    have hc0 : threeCellWeightMatrix 0 (threeCellBdryCell 0) = 3 / 4 := by
      norm_num [threeCellWeightMatrix_def, threeCellBdryCell_def]
    rw [hc0]
  rw [hdiv] at hrel
  simp only [real_inner_smul_left, inner_threeCellFineZero] at hrel; norm_num at hrel

/-- Joint non-vacuity and counterexample synthesis on the 3-cell 1D `HDiv` mesh `(0, 3)`: all
standing PoU, fine PoU sum, boundary-localization, orientation-positivity, and boundary-rank
assumptions hold simultaneously (yielding full row rank `2`, `M_0 ≻ 0`, and weak Galerkin coarse
divergence surjectivity), whereas unprojected `\nabla \cdot \mathcal{W}^1 \subseteq \mathcal{W}^0`
fails for both interior and boundary coarse 1-forms (under both fine interior orientation signs). -/
theorem threeCell_joint_surjectivity_and_counterexample :
    IsPoUWeightMatrix threeCellWeightMatrix ∧
      ∑ a : Fin 3, threeCellFineZero a =
        Lp.const 2 (volume.restrict (threeCellDomain : Set (EuclideanSpace ℝ (Fin 1)))) (1 : ℝ) ∧
      (∀ γ : Fin 2, ∀ e ∈ bdryEdgeGroup id γ, ∀ a : Fin 3, a ≠ threeCellBdryCell e →
        ⟪HDiv.div (threeCellFineBdry e), threeCellFineZero a⟫_ℝ = 0) ∧
      (∀ e : Fin 2, 0 < boundaryOrientationCoeff threeCellFineZero threeCellBdryCell
        threeCellFineBdry e) ∧
      (boundaryAggregateGram threeCellWeightMatrix id threeCellBdryCell threeCellFineZero
        threeCellFineBdry).PosDef ∧
      (coarseMassZero threeCellWeightMatrix threeCellFineZero).PosDef ∧
      (coarseDivMatrix threeCellWeightMatrix threeCellCellL threeCellCellR id threeCellBdryCell
        threeCellFineZero threeCellFineInt threeCellFineBdry).rank = 2 ∧
      (∀ q ∈ coarseScalarSpace threeCellWeightMatrix threeCellFineZero,
        ∃ v ∈ coarseFluxSpace threeCellWeightMatrix threeCellCellL threeCellCellR id
          threeCellBdryCell threeCellFineInt threeCellFineBdry,
          ∀ q' ∈ coarseScalarSpace threeCellWeightMatrix threeCellFineZero,
            ⟪HDiv.div v, q'⟫_ℝ = ⟪q, q'⟫_ℝ) ∧
      (HDiv.div (coarseInteriorPairForm threeCellWeightMatrix threeCellCellL threeCellCellR
          threeCellFineInt 0 1) ∉ coarseScalarSpace threeCellWeightMatrix threeCellFineZero ∧
        HDiv.div (coarseInteriorPairForm threeCellWeightMatrix threeCellCellL threeCellCellR
          (-threeCellFineInt) 0 1) ∉ coarseScalarSpace threeCellWeightMatrix threeCellFineZero ∧
        HDiv.div (coarseBoundaryOneForm threeCellWeightMatrix id threeCellBdryCell
          threeCellFineBdry 0 0) ∉ coarseScalarSpace threeCellWeightMatrix threeCellFineZero) := by
  have hmain := exists_coarseFlux_weak_div_eq_of_posDef_sum_boundary threeCellWeightMatrix
    threeCellCellL threeCellCellR id threeCellBdryCell threeCellFineZero threeCellFineInt
    threeCellFineBdry boundary_support_threeCell posDef_boundaryAggregateGram_threeCell
  have hneg : HDiv.div (coarseInteriorPairForm threeCellWeightMatrix threeCellCellL threeCellCellR
      (-threeCellFineInt) 0 1) = -HDiv.div (coarseInteriorPairForm threeCellWeightMatrix
        threeCellCellL threeCellCellR threeCellFineInt 0 1) := by
    have hform : coarseInteriorPairForm threeCellWeightMatrix threeCellCellL threeCellCellR
        (-threeCellFineInt) 0 1 = -coarseInteriorPairForm threeCellWeightMatrix threeCellCellL
          threeCellCellR threeCellFineInt 0 1 := by
      simp only [coarseInteriorPairForm_def, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]
    rw [hform]; exact (HDiv.divL (mu := volume) (Ω := threeCellDomain)).map_neg _
  refine ⟨isPoUWeightMatrix_threeCellWeightMatrix, sum_threeCellFineZero_eq_const_one,
    boundary_support_threeCell, fun e ↦ by rw [boundaryOrientationCoeff_threeCell]; norm_num,
    posDef_boundaryAggregateGram_threeCell, hmain.2.1, hmain.1, hmain.2.2,
    not_div_coarseInteriorPairForm_threeCell_mem, ?_,
    not_div_coarseBoundaryOneForm_threeCell_mem⟩
  rw [hneg, Submodule.neg_mem_iff]; exact not_div_coarseInteriorPairForm_threeCell_mem

end ThreeCellMesh

end Papers.arxiv_2606_11650
