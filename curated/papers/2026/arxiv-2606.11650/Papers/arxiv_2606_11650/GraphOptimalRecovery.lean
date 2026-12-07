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
public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import PaperLib.Analysis.Fourier.MaternKernel

import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Graph Cochain Calculus, Edge GP Kernels, and Schur-Complement Optimal Recovery

This module formalizes Subsection 3.4 and Subsections 4.1--4.2 of `arXiv:2606.11650v1`:
discrete graph cochains, signed incidence matrix, discrete gradient/divergence adjointness,
Kirchhoff conservation, and the FEEC-to-graph incidence bridge; independent block-diagonal and
shared GP Gram matrices, edgewise RBF and anisotropic ARD Matérn `ν = 3 / 2` kernels; and mixed
FEEC flux elimination, the regularized inner optimal recovery objective, the KKT saddle-point
system, Schur-complement uniqueness, and strict constrained global optimality.

## Main declarations

* `Papers.arxiv_2606_11650.signedIncidenceMatrix`, `Papers.arxiv_2606_11650.graphGrad`,
  `Papers.arxiv_2606_11650.graphDiv`, `Papers.arxiv_2606_11650.sum_graphDiv_eq_zero`,
  `Papers.arxiv_2606_11650.coarseDivMatrix_inl_eq_weighted_signedIncidence`.
* `Papers.arxiv_2606_11650.blockDiagEdgeKernel`, `Papers.arxiv_2606_11650.sharedEdgeKernel`,
  `Papers.arxiv_2606_11650.rbfEdgeKernel`, `Papers.arxiv_2606_11650.ardMaternThreeHalvesKernel`.
* `Papers.arxiv_2606_11650.coarseFluxReconstruct`,
  `Papers.arxiv_2606_11650.reducedConservationResidual`,
  `Papers.arxiv_2606_11650.coarseMixedVariational_iff_matrix`,
  `Papers.arxiv_2606_11650.regKernel`,
  `Papers.arxiv_2606_11650.innerRecoveryHessian`,
  `Papers.arxiv_2606_11650.innerRecoveryObjective`,
  `Papers.arxiv_2606_11650.outerRecoveryObjective`, `Papers.arxiv_2606_11650.kktMatrix`,
  `Papers.arxiv_2606_11650.schurMultiplier`, `Papers.arxiv_2606_11650.schurOptimalFlux`,
  `Papers.arxiv_2606_11650.kktMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2606_11650.innerRecoveryObjective_eq_add_quadForm`,
  `Papers.arxiv_2606_11650.outerRecoveryObjective_unique_minimizer`.

## Source correspondence

* `main.tex` (`arXiv:2606.11650v1`):
  * `\label{subsec:graph_cal}` (`main.tex:507-548`): Section 1 declarations.
  * `\label{subsec:opt_formulation}` (`main.tex:553-595, 778-795`): Section 2 declarations.
  * `\label{eq:opt}`, `\label{eq:opt_outer}`
    (`main.tex:597-806`): Section 3 declarations.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_11650

open MeasureTheory TopologicalSpace SobolevDiv Matrix
open scoped InnerProductSpace ComplexOrder

/-! ### 1. Graph Calculus, Circuit Conservation, and FEEC Incidence Bridge -/

section GraphCalculus

/-- Vertex 0-cochain space `C^0(G) = ℝ^V` representing coarse node states. -/
abbrev GraphZeroCochain (V : Type*) : Type _ := V → ℝ

/-- Edge 1-cochain space `C^1(G) = ℝ^E` representing oriented coarse edge fluxes. -/
abbrev GraphOneCochain (E : Type*) : Type _ := E → ℝ

/-- Signed edge-vertex incidence matrix `B_0 ∈ ℝ^{E × V}` (`+1` at `dst e`, `-1` at `src e`). -/
def signedIncidenceMatrix {V E : Type*} [DecidableEq V] (src dst : E → V) : Matrix E V ℝ :=
  Matrix.of fun e v ↦ (if v = dst e then 1 else 0) - (if v = src e then 1 else 0)
theorem signedIncidenceMatrix_def {V E : Type*} [DecidableEq V] (src dst : E → V) :
    signedIncidenceMatrix src dst =
      Matrix.of fun e v ↦ (if v = dst e then 1 else 0) - (if v = src e then 1 else 0) := by rfl
@[simp, grind =] theorem signedIncidenceMatrix_apply {V E : Type*} [DecidableEq V]
    (src dst : E → V) (e : E) (v : V) :
    signedIncidenceMatrix src dst e v =
      (if v = dst e then 1 else 0) - (if v = src e then 1 else 0) := by rfl

/-- Piecewise entries of `signedIncidenceMatrix` at `src e`, `dst e`, and non-incident vertices. -/
theorem signedIncidenceMatrix_apply_src {V E : Type*} [DecidableEq V]
    {src dst : E → V} {e : E} (hne : src e ≠ dst e) :
    signedIncidenceMatrix src dst e (src e) = -1 := by simp [hne]
theorem signedIncidenceMatrix_apply_dst {V E : Type*} [DecidableEq V]
    {src dst : E → V} {e : E} (hne : src e ≠ dst e) :
    signedIncidenceMatrix src dst e (dst e) = 1 := by simp [hne.symm]
theorem signedIncidenceMatrix_apply_of_ne {V E : Type*} [DecidableEq V]
    {src dst : E → V} {e : E} {v : V} (hsrc : v ≠ src e) (hdst : v ≠ dst e) :
    signedIncidenceMatrix src dst e v = 0 := by simp [hsrc, hdst]

/-- Discrete graph gradient `δ_0 : C^0(G) → C^1(G)`, `(δ_0 u)(e) = u_{dst e} - u_{src e}`. -/
def graphGrad {V E : Type*} (src dst : E → V) (u : GraphZeroCochain V) : GraphOneCochain E :=
  fun e ↦ u (dst e) - u (src e)
theorem graphGrad_def {V E : Type*} (src dst : E → V) (u : GraphZeroCochain V) :
    graphGrad src dst u = fun e ↦ u (dst e) - u (src e) := by rfl
@[simp, grind =] theorem graphGrad_apply {V E : Type*} (src dst : E → V) (u : GraphZeroCochain V)
    (e : E) : graphGrad src dst u e = u (dst e) - u (src e) := by rfl

/-- Discrete graph divergence operator `δ_0ᵀ : C^1(G) → C^0(G)` defined as `(B_0)ᵀ *ᵥ F`. -/
def graphDiv {V E : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) (F : GraphOneCochain E) : GraphZeroCochain V :=
  (signedIncidenceMatrix src dst)ᵀ *ᵥ F
theorem graphDiv_def {V E : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) (F : GraphOneCochain E) :
    graphDiv src dst F = (signedIncidenceMatrix src dst)ᵀ *ᵥ F := by rfl

/-- Matrix-vector action of `signedIncidenceMatrix` reproduces `graphGrad`. -/
theorem signedIncidenceMatrix_mulVec {V E : Type*} [Fintype V] [DecidableEq V]
    (src dst : E → V) (u : GraphZeroCochain V) :
    signedIncidenceMatrix src dst *ᵥ u = graphGrad src dst u := by
  ext e; simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- Net inflow-minus-outflow formula `(δ_0ᵀ F)(v) = ∑_{dst e = v} F_e - ∑_{src e = v} F_e`. -/
theorem graphDiv_apply {V E : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) (F : GraphOneCochain E) (v : V) :
    graphDiv src dst F v =
      (∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), F e) -
        ∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), F e := by
  simp only [graphDiv_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    signedIncidenceMatrix_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_filter, ite_mul,
    one_mul, zero_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_ <;> simp [eq_comm]

/-- Discrete integration by parts (cochain adjointness) `⟨δ_0 u, F⟩ = ⟨u, δ_0ᵀ F⟩`. -/
theorem graphGrad_dotProduct_eq_dotProduct_graphDiv
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (u : GraphZeroCochain V) (F : GraphOneCochain E) :
    graphGrad src dst u ⬝ᵥ F = u ⬝ᵥ graphDiv src dst F := by
  rw [← signedIncidenceMatrix_mulVec, graphDiv_def, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Kirchhoff global conservation on a finite directed graph: `∑_v (δ_0ᵀ F)(v) = 0`. -/
theorem sum_graphDiv_eq_zero {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (F : GraphOneCochain E) :
    ∑ v : V, graphDiv src dst F v = 0 := by
  have h1 : (∑ v : V, graphDiv src dst F v) = (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ graphDiv src dst F := by
    simp [dotProduct]
  rw [h1, ← graphGrad_dotProduct_eq_dotProduct_graphDiv]; simp [dotProduct]

section FEECGraphBridge

variable {d N₀ r : ℕ} {Cell IntEdge BdryEdge : Type*} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
variable [Fintype Cell] [DecidableEq Cell] [Fintype IntEdge] [Fintype BdryEdge]

/-- FEEC-to-graph divergence expansion on interior coarse 1-forms for arbitrary PoU weights `W`
against an `L^2`-orthonormal fine scalar basis `φ0`. -/
theorem coarseDivMatrix_inl_eq_sum_graphGrad
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell) (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (hdiv : ∀ e : IntEdge, HDiv.div (φInt e) = φ0 (cellR e) - φ0 (cellL e))
    (horth : ∀ a b : Cell, ⟪φ0 a, φ0 b⟫_ℝ = if a = b then 1 else 0)
    (i : Fin N₀) (p : CoarseIntIdx N₀) :
    coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry i (Sum.inl p) =
      ∑ e : IntEdge,
        (W p.1.1 (cellL e) * W p.1.2 (cellR e) - W p.1.2 (cellL e) * W p.1.1 (cellR e)) *
          graphGrad cellL cellR (W i) e := by
  rw [coarseDivMatrix_apply, coarseOneForm_inl, coarseInteriorOneForm_apply]
  change ⟪(HDiv.divL (mu := volume) (Ω := Ω)) _, coarseZeroForm W φ0 i⟫_ℝ = _
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_smul, real_inner_smul_left]; congr 1
  change ⟪HDiv.div (φInt e), coarseZeroForm W φ0 i⟫_ℝ = _
  rw [hdiv e, coarseZeroForm_apply, inner_sub_left, inner_sum, inner_sum]
  simp [real_inner_smul_right, horth]

/-- Interior coarse 1-forms have zero net coarse divergence across all coarse vertices. -/
theorem sum_coarseDivMatrix_inl_eq_zero
    {W : Matrix (Fin N₀) Cell ℝ} (hW : IsPoUWeightMatrix W)
    (cellL cellR : IntEdge → Cell) (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω) (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (hdiv : ∀ e : IntEdge, HDiv.div (φInt e) = φ0 (cellR e) - φ0 (cellL e))
    (horth : ∀ a b : Cell, ⟪φ0 a, φ0 b⟫_ℝ = if a = b then 1 else 0) (p : CoarseIntIdx N₀) :
    ∑ i : Fin N₀,
      coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry i (Sum.inl p) = 0 := by
  simp_rw [coarseDivMatrix_inl_eq_sum_graphGrad W cellL cellR bdryGroup bdryCell φ0 φInt φBdry
    hdiv horth _ p]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Finset.mul_sum]; simp [graphGrad_apply, Finset.sum_sub_distrib, hW.col_sum_eq_one]

/-- Crisp PoU FEEC-to-graph incidence theorem (`main.tex:547`): when `W` is `{0, 1}`-valued, the
interior columns of `coarseDivMatrix` equal `(signedIncidenceMatrix)ᵀ` weighted by the fine
interface edge count between coarse clusters `p.1.1` and `p.1.2`. -/
theorem coarseDivMatrix_inl_eq_weighted_signedIncidence
    {W : Matrix (Fin N₀) Cell ℝ} (hW : IsPoUWeightMatrix W) (hbin : ∀ i a, W i a = 0 ∨ W i a = 1)
    (cellL cellR : IntEdge → Cell) (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω) (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (hdiv : ∀ e : IntEdge, HDiv.div (φInt e) = φ0 (cellR e) - φ0 (cellL e))
    (horth : ∀ a b : Cell, ⟪φ0 a, φ0 b⟫_ℝ = if a = b then 1 else 0)
    (i : Fin N₀) (p : CoarseIntIdx N₀) :
    coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry i (Sum.inl p) =
      (∑ e : IntEdge,
        (W p.1.1 (cellL e) * W p.1.2 (cellR e) + W p.1.2 (cellL e) * W p.1.1 (cellR e))) *
        signedIncidenceMatrix (fun q : CoarseIntIdx N₀ ↦ q.1.1)
          (fun q : CoarseIntIdx N₀ ↦ q.1.2) p i := by
  have hself : ∀ (k : Fin N₀) (a : Cell), W k a * W k a = W k a := fun k a ↦ by
    rcases hbin k a with h | h <;> simp [h]
  have horthW : ∀ {k l : Fin N₀}, k ≠ l → ∀ a : Cell, W k a * W l a = 0 := fun {k l} hne a ↦ by
    rcases hbin k a with hk | hk; · simp [hk]
    rcases hbin l a with hl | hl; · simp [hl]
    have hp : ({k, l} : Finset (Fin N₀)).sum (fun m ↦ W m a) ≤ ∑ m : Fin N₀, W m a :=
      Finset.sum_le_univ_sum_of_nonneg fun m ↦ hW.nonneg m a
    rw [Finset.sum_pair hne, hk, hl, hW.col_sum_eq_one a] at hp; linarith
  rw [coarseDivMatrix_inl_eq_sum_graphGrad W cellL cellR bdryGroup bdryCell φ0 φInt φBdry
    hdiv horth i p, Finset.sum_mul]
  have hjk : p.1.1 ≠ p.1.2 := p.2.ne
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [graphGrad_apply, signedIncidenceMatrix_apply]
  by_cases hik : i = p.1.2
  · subst hik; simp only [↓reduceIte, hjk.symm, sub_zero, mul_one]
    linear_combination -W p.1.2 (cellR e) * horthW hjk (cellL e) -
      W p.1.2 (cellL e) * horthW hjk (cellR e) + W p.1.1 (cellL e) * hself p.1.2 (cellR e) +
      W p.1.1 (cellR e) * hself p.1.2 (cellL e)
  · by_cases hij : i = p.1.1
    · subst hij; simp only [hik, ↓reduceIte, zero_sub]
      linear_combination W p.1.1 (cellR e) * horthW hjk (cellL e) +
        W p.1.1 (cellL e) * horthW hjk (cellR e) - W p.1.2 (cellR e) * hself p.1.1 (cellL e) -
        W p.1.2 (cellL e) * hself p.1.1 (cellR e)
    · simp only [hik, hij, ↓reduceIte, sub_zero, mul_zero]
      linear_combination W p.1.1 (cellL e) * horthW (Ne.symm hik) (cellR e) -
        W p.1.2 (cellR e) * horthW (Ne.symm hij) (cellL e) -
        W p.1.2 (cellL e) * horthW (Ne.symm hij) (cellR e) +
        W p.1.1 (cellR e) * horthW (Ne.symm hik) (cellL e)

end FEECGraphBridge

end GraphCalculus

/-! ### 2. Edge GP Features and Independent/Shared RBF and ARD Matérn `ν = 3 / 2` Kernels -/

section EdgeGPKernels

/-- Endpoint coarse-edge feature `u_e = (u_i, u_j) ∈ ℝ²` (`main.tex:559`). -/
def edgeEndpointFeature {V : Type*} (u : GraphZeroCochain V) (i j : V) : ℝ × ℝ := (u i, u j)
theorem edgeEndpointFeature_def {V : Type*} (u : GraphZeroCochain V) (i j : V) :
    edgeEndpointFeature u i j = (u i, u j) := by rfl
@[simp, grind =] theorem edgeEndpointFeature_apply {V : Type*} (u : GraphZeroCochain V) (i j : V) :
    edgeEndpointFeature u i j = (u i, u j) := by rfl

/-- Edge-gradient coarse-edge feature `u_e = u_{dst e} - u_{src e}` (`main.tex:560`). -/
def edgeGradFeature {V E : Type*} (src dst : E → V) (u : GraphZeroCochain V) (e : E) : ℝ :=
  graphGrad src dst u e
theorem edgeGradFeature_def {V E : Type*} (src dst : E → V) (u : GraphZeroCochain V) (e : E) :
    edgeGradFeature src dst u e = graphGrad src dst u e := by rfl
@[simp, grind =] theorem edgeGradFeature_apply {V E : Type*} (src dst : E → V)
    (u : GraphZeroCochain V) (e : E) : edgeGradFeature src dst u e = u (dst e) - u (src e) := by rfl

/-- Independent edgewise block-diagonal global GP kernel `K = diag(K_1, …, K_{N_1})`
(`main.tex:572-575`). -/
def blockDiagEdgeKernel {E : Type*} [DecidableEq E] {N : ℕ}
    (K_edge : E → Matrix (Fin N) (Fin N) ℝ) : Matrix (E × Fin N) (E × Fin N) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then K_edge p.1 p.2 q.2 else 0
theorem blockDiagEdgeKernel_def {E : Type*} [DecidableEq E] {N : ℕ}
    (K_edge : E → Matrix (Fin N) (Fin N) ℝ) :
    blockDiagEdgeKernel K_edge =
      Matrix.of fun p q ↦ if p.1 = q.1 then K_edge p.1 p.2 q.2 else 0 := by rfl
@[simp, grind =] theorem blockDiagEdgeKernel_apply {E : Type*} [DecidableEq E] {N : ℕ}
    (K_edge : E → Matrix (Fin N) (Fin N) ℝ) (p q : E × Fin N) :
    blockDiagEdgeKernel K_edge p q = if p.1 = q.1 then K_edge p.1 p.2 q.2 else 0 := by rfl

/-- Positive semidefiniteness of `blockDiagEdgeKernel K_edge` when each `K_edge e` is PSD. -/
theorem posSemidef_blockDiagEdgeKernel {E : Type*} [Finite E] [DecidableEq E] {N : ℕ}
    {K_edge : E → Matrix (Fin N) (Fin N) ℝ} (hK : ∀ e : E, (K_edge e).PosSemidef) :
    (blockDiagEdgeKernel K_edge).PosSemidef := by
  let _ : Fintype E := Fintype.ofFinite E
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext ⟨e₁, n₁⟩ ⟨e₂, n₂⟩
    simp only [Matrix.conjTranspose_apply, star_trivial, blockDiagEdgeKernel_apply]
    obtain rfl | hne := eq_or_ne e₁ e₂
    · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hK e₁).isHermitian n₁) n₂
    · simp [hne, hne.symm]
  · have hdecomp : star x ⬝ᵥ (blockDiagEdgeKernel K_edge *ᵥ x) =
        ∑ e : E, star (fun n ↦ x (e, n)) ⬝ᵥ (K_edge e *ᵥ fun n ↦ x (e, n)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, ite_mul]
    rw [hdecomp]
    exact Finset.sum_nonneg fun e _ ↦ (hK e).dotProduct_mulVec_nonneg (fun n ↦ x (e, n))

/-- Shared global GP Gram matrix `K_{(e,n),(e',m)} = k(x_e^{(n)}, x_{e'}^{(m)})`
(`main.tex:589-593`). -/
def sharedEdgeKernel {E Feature : Type*} {N : ℕ}
    (k : Feature → Feature → ℝ) (X : E × Fin N → Feature) :
    Matrix (E × Fin N) (E × Fin N) ℝ := RKHS.gramMatrix k X
theorem sharedEdgeKernel_def {E Feature : Type*} {N : ℕ}
    (k : Feature → Feature → ℝ) (X : E × Fin N → Feature) :
    sharedEdgeKernel k X = RKHS.gramMatrix k X := by rfl
@[simp, grind =] theorem sharedEdgeKernel_apply {E Feature : Type*} {N : ℕ}
    (k : Feature → Feature → ℝ) (X : E × Fin N → Feature) (p q : E × Fin N) :
    sharedEdgeKernel k X p q = k (X p) (X q) := by simp [sharedEdgeKernel_def]

/-- Any PSD scalar kernel `k` induces a PSD shared global Gram matrix `sharedEdgeKernel k X`. -/
theorem posSemidef_sharedEdgeKernel {E Feature : Type*} [Finite E] {N : ℕ}
    {k : Feature → Feature → ℝ} (hk : RKHS.IsPsdKernel k) (X : E × Fin N → Feature) :
    (sharedEdgeKernel k X).PosSemidef := hk.posSemidef_gramMatrix X

/-- Edgewise radial basis function (RBF) kernel `exp(-‖u - v‖² / (2 l²))` (`main.tex:780`). -/
noncomputable def rbfEdgeKernel {m : ℕ} (l : ℝ) (u v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.exp (-‖u - v‖ ^ 2 / (2 * l ^ 2))
theorem rbfEdgeKernel_def {m : ℕ} (l : ℝ) (u v : EuclideanSpace ℝ (Fin m)) :
    rbfEdgeKernel l u v = Real.exp (-‖u - v‖ ^ 2 / (2 * l ^ 2)) := by rfl
@[simp, grind =] theorem rbfEdgeKernel_self {m : ℕ} (l : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    rbfEdgeKernel l u u = 1 := by simp [rbfEdgeKernel_def]

/-- Exact bridge from `rbfEdgeKernel l` to `RKHS.gaussianKernel (Real.sqrt 2 * |l|)`. -/
theorem rbfEdgeKernel_eq_gaussianKernel {m : ℕ} (l : ℝ) :
    rbfEdgeKernel (m := m) l = RKHS.gaussianKernel (Real.sqrt 2 * |l|) := by
  ext u v; rw [rbfEdgeKernel_def, RKHS.gaussianKernel_def]; congr 1
  rw [mul_pow, Real.sq_sqrt zero_le_two, sq_abs]; ring

/-- Positive semidefiniteness and strict positive definiteness (`0 < l`) of `rbfEdgeKernel l`. -/
theorem isPsdKernel_rbfEdgeKernel {m : ℕ} (l : ℝ) :
    RKHS.IsPsdKernel (rbfEdgeKernel (m := m) l) := by
  rw [rbfEdgeKernel_eq_gaussianKernel]; exact RKHS.isPsdKernel_gaussianKernel _

theorem isStrictPdKernel_rbfEdgeKernel {m : ℕ} {l : ℝ} (hl : 0 < l) :
    RKHS.IsStrictPdKernel (rbfEdgeKernel (m := m) l) := by
  rw [rbfEdgeKernel_eq_gaussianKernel]
  exact RKHS.isStrictPdKernel_gaussianKernel
    (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (abs_pos.mpr hl.ne'))

/-- Coordinatewise ARD normalized difference `((x_i - x'_i) / ℓ_i)_i` (`main.tex:792`). -/
noncomputable def ardScaledDiff {d : ℕ} (ℓ : Fin d → ℝ) (x x' : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (x i - x' i) / ℓ i)
theorem ardScaledDiff_def {d : ℕ} (ℓ : Fin d → ℝ) (x x' : Fin d → ℝ) :
    ardScaledDiff ℓ x x' = WithLp.toLp 2 (fun i ↦ (x i - x' i) / ℓ i) := by rfl

/-- Squared Euclidean norm `r² = ∑_i (x_i - x'_i)² / ℓ_i²` of `ardScaledDiff` (`main.tex:792`). -/
theorem norm_sq_ardScaledDiff {d : ℕ} (ℓ : Fin d → ℝ) (x x' : Fin d → ℝ) :
    ‖ardScaledDiff ℓ x x'‖ ^ 2 = ∑ i : Fin d, (x i - x' i) ^ 2 / ℓ i ^ 2 := by
  rw [ardScaledDiff_def, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, div_pow]

/-- Anisotropic ARD Matérn `ν = 3 / 2` covariance kernel `σ² (1 + √3 r) exp(-√3 r)`
(`main.tex:784-793`). -/
noncomputable def ardMaternThreeHalvesKernel {d : ℕ} (σ : ℝ) (ℓ : Fin d → ℝ)
    (x x' : Fin d → ℝ) : ℝ :=
  σ ^ 2 * (1 + Real.sqrt 3 * ‖ardScaledDiff ℓ x x'‖) *
    Real.exp (-Real.sqrt 3 * ‖ardScaledDiff ℓ x x'‖)
theorem ardMaternThreeHalvesKernel_def {d : ℕ} (σ : ℝ) (ℓ : Fin d → ℝ) (x x' : Fin d → ℝ) :
    ardMaternThreeHalvesKernel σ ℓ x x' =
      σ ^ 2 * (1 + Real.sqrt 3 * ‖ardScaledDiff ℓ x x'‖) *
        Real.exp (-Real.sqrt 3 * ‖ardScaledDiff ℓ x x'‖) := by rfl

/-- Exact bridge from `ardMaternThreeHalvesKernel` to `Real.maternCorrelation (3 / 2) (Real.sqrt 3)`
at `ardScaledDiff ℓ x x'`. -/
theorem ardMaternThreeHalvesKernel_eq_maternCorrelation {d : ℕ} (σ : ℝ) (ℓ : Fin d → ℝ)
    (x x' : Fin d → ℝ) :
    ardMaternThreeHalvesKernel σ ℓ x x' =
      σ ^ 2 * Real.maternCorrelation (3 / 2) (Real.sqrt 3) (ardScaledDiff ℓ x x') := by
  rw [Real.maternCorrelation_three_halves (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)),
    ardMaternThreeHalvesKernel_def, mul_assoc]

/-- Symmetry and diagonal value `σ²` of `ardMaternThreeHalvesKernel`. -/
theorem ardMaternThreeHalvesKernel_symm {d : ℕ} (σ : ℝ) (ℓ : Fin d → ℝ) (x x' : Fin d → ℝ) :
    ardMaternThreeHalvesKernel σ ℓ x x' = ardMaternThreeHalvesKernel σ ℓ x' x := by
  have hneg : ardScaledDiff ℓ x' x = -ardScaledDiff ℓ x x' := by
    ext i; change (x' i - x i) / ℓ i = -((x i - x' i) / ℓ i); ring
  rw [ardMaternThreeHalvesKernel_eq_maternCorrelation,
    ardMaternThreeHalvesKernel_eq_maternCorrelation, hneg, Real.maternCorrelation_neg]

@[simp, grind =] theorem ardMaternThreeHalvesKernel_self {d : ℕ} (σ : ℝ) (ℓ : Fin d → ℝ)
    (x : Fin d → ℝ) : ardMaternThreeHalvesKernel σ ℓ x x = σ ^ 2 := by
  have hzero : ardScaledDiff ℓ x x = 0 := by ext i; change (x i - x i) / ℓ i = 0; simp
  rw [ardMaternThreeHalvesKernel_eq_maternCorrelation, hzero, Real.maternCorrelation_zero, mul_one]

/-- Positive semidefiniteness of `ardMaternThreeHalvesKernel σ ℓ` via
`Real.isPositiveDefiniteSub_maternCorrelation`. -/
theorem isPsdKernel_ardMaternThreeHalvesKernel {d : ℕ} (σ : ℝ) (ℓ : Fin d → ℝ) :
    RKHS.IsPsdKernel (ardMaternThreeHalvesKernel σ ℓ) := by
  rw [RKHS.isPsdKernel_iff]
  refine ⟨ardMaternThreeHalvesKernel_symm σ ℓ, fun T z ↦ ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; simp [Matrix.conjTranspose_apply, ardMaternThreeHalvesKernel_symm]) fun c ↦ ?_
  let v : Fin T → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (fun k ↦ z i k / ℓ k)
  have hdiff : ∀ i j : Fin T, ardScaledDiff ℓ (z i) (z j) = v i - v j := fun i j ↦ by
    ext k; exact sub_div (z i k) (z j k) (ℓ k)
  have hpd := (Real.isPositiveDefiniteSub_maternCorrelation (E := EuclideanSpace ℝ (Fin d))
    (by norm_num : (0 : ℝ) < 3 / 2)
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))).sum_nonneg (fun i ↦ (c i : ℂ)) v
  have hreal : 0 ≤ ∑ i : Fin T, ∑ j : Fin T,
      c i * c j * Real.maternCorrelation (3 / 2) (Real.sqrt 3) (v i - v j) := by
    rw [← Complex.zero_le_real]; push_cast; simpa using hpd
  have hquad : star c ⬝ᵥ (RKHS.gramMatrix (ardMaternThreeHalvesKernel σ ℓ) z *ᵥ c) =
      σ ^ 2 * ∑ i : Fin T, ∑ j : Fin T,
        c i * c j * Real.maternCorrelation (3 / 2) (Real.sqrt 3) (v i - v j) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, RKHS.gramMatrix_apply,
      ardMaternThreeHalvesKernel_eq_maternCorrelation, hdiff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]; exact mul_nonneg (sq_nonneg σ) hreal

end EdgeGPKernels

/-! ### 3. Mixed FEEC Elimination, KKT Schur-Complement Solve, and Global Optimality -/

section OptimalRecoveryKKT

variable {V E ΓIdx : Type*}

private theorem isUnit_det_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'

private theorem mulVec_eq_iff_eq_inv_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A.det) (x y : n → ℝ) : A *ᵥ x = y ↔ x = A⁻¹ *ᵥ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> subst h
  · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]

private theorem vecMul_injective_of_mulVec_surjective [Fintype V] [Fintype E]
    {D : Matrix V E ℝ} (hD : Function.Surjective D.mulVec) : Function.Injective D.vecMul := by
  intro x y hxy; change x ᵥ* D = y ᵥ* D at hxy
  have hdiff : (x - y) ᵥ* D = 0 := by rw [Matrix.sub_vecMul, hxy, sub_self]
  obtain ⟨z, hz⟩ := hD (x - y)
  have hzero : (x - y) ⬝ᵥ (x - y) = 0 := by
    nth_rw 2 [← hz]; rw [Matrix.dotProduct_mulVec, hdiff, zero_dotProduct]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hzero)

private theorem dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Reduced conservation right-hand side `\widehat{b} = f_src + D M_1⁻¹ g_D` (`main.tex:623`). -/
noncomputable def reducedConservationRhs [Fintype E] [DecidableEq E]
    (M₁ : Matrix E E ℝ) (D : Matrix V E ℝ) (f_src : V → ℝ) (g_D : E → ℝ) : V → ℝ :=
  f_src + D *ᵥ (M₁⁻¹ *ᵥ g_D)
theorem reducedConservationRhs_def [Fintype E] [DecidableEq E]
    (M₁ : Matrix E E ℝ) (D : Matrix V E ℝ) (f_src : V → ℝ) (g_D : E → ℝ) :
    reducedConservationRhs M₁ D f_src g_D = f_src + D *ᵥ (M₁⁻¹ *ᵥ g_D) := by rfl

section FeecElimination

variable [Fintype V] [Fintype E] [DecidableEq E]

/-- Elimination formula `\widehat{F} = M_1⁻¹ Dᵀ u + F_gp - M_1⁻¹ g_D` (`main.tex:656, 721`). -/
noncomputable def coarseFluxReconstruct
    (M₁ : Matrix E E ℝ) (D : Matrix V E ℝ) (g_D : E → ℝ) (u : V → ℝ) (F_gp : E → ℝ) : E → ℝ :=
  M₁⁻¹ *ᵥ (Dᵀ *ᵥ u) + F_gp - M₁⁻¹ *ᵥ g_D
theorem coarseFluxReconstruct_def
    (M₁ : Matrix E E ℝ) (D : Matrix V E ℝ) (g_D : E → ℝ) (u : V → ℝ) (F_gp : E → ℝ) :
    coarseFluxReconstruct M₁ D g_D u F_gp = M₁⁻¹ *ᵥ (Dᵀ *ᵥ u) + F_gp - M₁⁻¹ *ᵥ g_D := by rfl

/-- Reduced coarse conservation residual `D M_1⁻¹ Dᵀ u + D F_gp - \widehat{b}` (`main.tex:618`). -/
noncomputable def reducedConservationResidual
    (M₁ : Matrix E E ℝ) (D : Matrix V E ℝ) (f_src : V → ℝ) (g_D : E → ℝ)
    (u : V → ℝ) (F_gp : E → ℝ) : V → ℝ :=
  D *ᵥ (M₁⁻¹ *ᵥ (Dᵀ *ᵥ u)) + D *ᵥ F_gp - reducedConservationRhs M₁ D f_src g_D
theorem reducedConservationResidual_def
    (M₁ : Matrix E E ℝ) (D : Matrix V E ℝ) (f_src : V → ℝ) (g_D : E → ℝ)
    (u : V → ℝ) (F_gp : E → ℝ) :
    reducedConservationResidual M₁ D f_src g_D u F_gp =
      D *ᵥ (M₁⁻¹ *ᵥ (Dᵀ *ᵥ u)) + D *ᵥ F_gp - reducedConservationRhs M₁ D f_src g_D := by rfl

/-- Exact algebraic equivalence between the coupled mixed FEEC system (`main.tex:609-615`) and
flux-eliminated reconstruction + reduced residual (`main.tex:618-623`) when `M₁` is nonsingular. -/
theorem mixedFeecSystem_iff_of_isUnit_det {M₁ : Matrix E E ℝ} (hM₁ : IsUnit M₁.det)
    (D : Matrix V E ℝ) (f_src : V → ℝ) (g_D : E → ℝ) (u : V → ℝ) (F F_gp : E → ℝ) :
    (M₁ *ᵥ F = Dᵀ *ᵥ u + M₁ *ᵥ F_gp - g_D ∧ D *ᵥ F = f_src) ↔
      (F = coarseFluxReconstruct M₁ D g_D u F_gp ∧
        reducedConservationResidual M₁ D f_src g_D u F_gp = 0) := by
  have hcan : M₁⁻¹ *ᵥ (M₁ *ᵥ F_gp) = F_gp := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM₁, Matrix.one_mulVec]
  have hF : M₁ *ᵥ F = Dᵀ *ᵥ u + M₁ *ᵥ F_gp - g_D ↔ F = coarseFluxReconstruct M₁ D g_D u F_gp := by
    rw [mulVec_eq_iff_eq_inv_mulVec hM₁, coarseFluxReconstruct_def, Matrix.mulVec_sub,
      Matrix.mulVec_add, hcan]
  have hres : D *ᵥ coarseFluxReconstruct M₁ D g_D u F_gp - f_src =
      reducedConservationResidual M₁ D f_src g_D u F_gp := by
    ext v; simp only [coarseFluxReconstruct_def, reducedConservationResidual_def,
      reducedConservationRhs_def, Matrix.mulVec_sub, Matrix.mulVec_add, Pi.sub_apply,
      Pi.add_apply]; ring
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨hF.mp h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨hF.mpr h1, ?_⟩⟩
  · rw [← hres, ← hF.mp h1, h2, sub_self]
  · rw [h1]; exact sub_eq_zero.mp (hres.trans h2)

/-- Mixed FEEC flux elimination equivalence when `M₁` is positive definite. -/
theorem mixedFeecSystem_iff_of_posDef {M₁ : Matrix E E ℝ} (hM₁ : M₁.PosDef)
    (D : Matrix V E ℝ) (f_src : V → ℝ) (g_D : E → ℝ) (u : V → ℝ) (F F_gp : E → ℝ) :
    (M₁ *ᵥ F = Dᵀ *ᵥ u + M₁ *ᵥ F_gp - g_D ∧ D *ᵥ F = f_src) ↔
      (F = coarseFluxReconstruct M₁ D g_D u F_gp ∧
        reducedConservationResidual M₁ D f_src g_D u F_gp = 0) :=
  mixedFeecSystem_iff_of_isUnit_det (isUnit_det_of_posDef hM₁) D f_src g_D u F F_gp

/-- Bottom conservation right-hand side `r_b = b - D M_1⁻¹ Dᵀ u` (`main.tex:759, 776`). -/
noncomputable def kktRhsBot (M₁ : Matrix E E ℝ) (D : Matrix V E ℝ) (b u : V → ℝ) : V → ℝ :=
  b - D *ᵥ (M₁⁻¹ *ᵥ (Dᵀ *ᵥ u))
theorem kktRhsBot_def (M₁ : Matrix E E ℝ) (D : Matrix V E ℝ) (b u : V → ℝ) :
    kktRhsBot M₁ D b u = b - D *ᵥ (M₁⁻¹ *ᵥ (Dᵀ *ᵥ u)) := by rfl

/-- Equivalence between `D *ᵥ F_gp = kktRhsBot ...` and `reducedConservationResidual = 0`. -/
theorem mulVec_eq_kktRhsBot_iff (M₁ : Matrix E E ℝ) (D : Matrix V E ℝ) (f_src : V → ℝ)
    (g_D : E → ℝ) (u : V → ℝ) (F_gp : E → ℝ) :
    D *ᵥ F_gp = kktRhsBot M₁ D (reducedConservationRhs M₁ D f_src g_D) u ↔
      reducedConservationResidual M₁ D f_src g_D u F_gp = 0 := by
  simp only [kktRhsBot_def, reducedConservationResidual_def]
  constructor <;> intro h <;> ext v <;>
    (have hv := congrFun h v; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hv ⊢;
      linarith)

end FeecElimination

section CoarseGalerkinBridge

private lemma abstractMixedVariational_field
    {d : ℕ} {E_idx : Type*} [Fintype E_idx] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ1 : E_idx → HDiv volume Ω) (M₁ : Matrix E_idx E_idx ℝ)
    (hM₁ : ∀ α β, M₁ α β = ⟪HDiv.field (ψ1 α), HDiv.field (ψ1 β)⟫_ℝ)
    (X : E_idx → ℝ) (α : E_idx) :
    ⟪HDiv.field (∑ β : E_idx, X β • ψ1 β), HDiv.field (ψ1 α)⟫_ℝ = (M₁ *ᵥ X) α := by
  change ⟪(HDiv.fieldL (mu := volume) (Ω := Ω)) (∑ β : E_idx, X β • ψ1 β),
    HDiv.field (ψ1 α)⟫_ℝ = ∑ β : E_idx, M₁ α β * X β
  rw [_root_.map_sum (HDiv.fieldL (mu := volume) (Ω := Ω)), sum_inner]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_smul, real_inner_smul_left, hM₁ α β, real_inner_comm, mul_comm]

private lemma abstractMixedVariational_divT
    {d N₀ : ℕ} {E_idx : Type*} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ0 : Fin N₀ → DomainL2 Ω) (ψ1 : E_idx → HDiv volume Ω) (D : Matrix (Fin N₀) E_idx ℝ)
    (hD : ∀ i α, D i α = ⟪HDiv.div (ψ1 α), ψ0 i⟫_ℝ)
    (u_hat : Fin N₀ → ℝ) (α : E_idx) :
    ⟪∑ i : Fin N₀, u_hat i • ψ0 i, HDiv.div (ψ1 α)⟫_ℝ = (Dᵀ *ᵥ u_hat) α := by
  rw [sum_inner]
  change (∑ i : Fin N₀, ⟪u_hat i • ψ0 i, HDiv.div (ψ1 α)⟫_ℝ) = ∑ i : Fin N₀, D i α * u_hat i
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm, hD i α, mul_comm]

private lemma abstractMixedVariational_div
    {d N₀ : ℕ} {E_idx : Type*} [Fintype E_idx] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ0 : Fin N₀ → DomainL2 Ω) (ψ1 : E_idx → HDiv volume Ω) (D : Matrix (Fin N₀) E_idx ℝ)
    (hD : ∀ i α, D i α = ⟪HDiv.div (ψ1 α), ψ0 i⟫_ℝ)
    (F_hat : E_idx → ℝ) (i : Fin N₀) :
    ⟪HDiv.div (∑ α : E_idx, F_hat α • ψ1 α), ψ0 i⟫_ℝ = (D *ᵥ F_hat) i := by
  change ⟪(HDiv.divL (mu := volume) (Ω := Ω)) (∑ α : E_idx, F_hat α • ψ1 α), ψ0 i⟫_ℝ =
    ∑ α : E_idx, D i α * F_hat α
  rw [_root_.map_sum (HDiv.divL (mu := volume) (Ω := Ω)), sum_inner]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, real_inner_smul_left, hD i α, mul_comm]

private lemma abstractMixedVariational_sumFieldInner
    {d : ℕ} {E_idx : Type*} [Fintype E_idx] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ1 : E_idx → HDiv volume Ω) (M₁ : Matrix E_idx E_idx ℝ)
    (hM₁ : ∀ α β, M₁ α β = ⟪HDiv.field (ψ1 α), HDiv.field (ψ1 β)⟫_ℝ)
    (X c : E_idx → ℝ) :
    ⟪HDiv.field (∑ α : E_idx, X α • ψ1 α), HDiv.field (∑ α : E_idx, c α • ψ1 α)⟫_ℝ =
      ∑ α : E_idx, c α * (M₁ *ᵥ X) α := by
  change ⟪HDiv.field (∑ α : E_idx, X α • ψ1 α),
    (HDiv.fieldL (mu := volume) (Ω := Ω)) (∑ α : E_idx, c α • ψ1 α)⟫_ℝ = _
  rw [_root_.map_sum (HDiv.fieldL (mu := volume) (Ω := Ω)), inner_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, real_inner_smul_right, abstractMixedVariational_field ψ1 M₁ hM₁ X α]

private lemma abstractMixedVariational_sumDivTInner
    {d N₀ : ℕ} {E_idx : Type*} [Fintype E_idx] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ0 : Fin N₀ → DomainL2 Ω) (ψ1 : E_idx → HDiv volume Ω) (D : Matrix (Fin N₀) E_idx ℝ)
    (hD : ∀ i α, D i α = ⟪HDiv.div (ψ1 α), ψ0 i⟫_ℝ)
    (u_hat : Fin N₀ → ℝ) (c : E_idx → ℝ) :
    ⟪∑ i : Fin N₀, u_hat i • ψ0 i, HDiv.div (∑ α : E_idx, c α • ψ1 α)⟫_ℝ =
      ∑ α : E_idx, c α * (Dᵀ *ᵥ u_hat) α := by
  change ⟪∑ i : Fin N₀, u_hat i • ψ0 i,
    (HDiv.divL (mu := volume) (Ω := Ω)) (∑ α : E_idx, c α • ψ1 α)⟫_ℝ = _
  rw [_root_.map_sum (HDiv.divL (mu := volume) (Ω := Ω)), inner_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, real_inner_smul_right, abstractMixedVariational_divT ψ0 ψ1 D hD u_hat α]

private lemma abstractMixedVariational_sumRealCombine {E_idx : Type*} [Fintype E_idx]
    (a b d c g : E_idx → ℝ) (h1 : a = b + d - g) :
    ∑ α : E_idx, c α * a α =
      (∑ α : E_idx, c α * b α) + (∑ α : E_idx, c α * d α) - ∑ α : E_idx, c α * g α := by
  rw [h1]
  have hsum : (∑ α : E_idx, c α * (b + d - g) α) =
      ∑ α : E_idx, (c α * b α + c α * d α - c α * g α) :=
    Finset.sum_congr rfl fun α _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem abstractMixedVariational_mp
    {d N₀ : ℕ} {E_idx : Type*} [Fintype E_idx] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ0 : Fin N₀ → DomainL2 Ω) (ψ1 : E_idx → HDiv volume Ω)
    (M₁ : Matrix E_idx E_idx ℝ) (D : Matrix (Fin N₀) E_idx ℝ)
    (hM₁ : ∀ α β, M₁ α β = ⟪HDiv.field (ψ1 α), HDiv.field (ψ1 β)⟫_ℝ)
    (hD : ∀ i α, D i α = ⟪HDiv.div (ψ1 α), ψ0 i⟫_ℝ)
    (gD : HDiv volume Ω →L[ℝ] ℝ) (f_L2 : DomainL2 Ω)
    (u_hat : Fin N₀ → ℝ) (F_hat Fgp_hat : E_idx → ℝ)
    (hv : ∀ v ∈ Submodule.span ℝ (Set.range ψ1),
      ⟪HDiv.field (∑ α : E_idx, F_hat α • ψ1 α), HDiv.field v⟫_ℝ =
        ⟪∑ i : Fin N₀, u_hat i • ψ0 i, HDiv.div v⟫_ℝ +
          ⟪HDiv.field (∑ α : E_idx, Fgp_hat α • ψ1 α), HDiv.field v⟫_ℝ - gD v)
    (hq : ∀ q ∈ Submodule.span ℝ (Set.range ψ0),
      ⟪HDiv.div (∑ α : E_idx, F_hat α • ψ1 α), q⟫_ℝ = ⟪f_L2, q⟫_ℝ) :
    M₁ *ᵥ F_hat = Dᵀ *ᵥ u_hat + M₁ *ᵥ Fgp_hat - (fun α ↦ gD (ψ1 α)) ∧
      D *ᵥ F_hat = fun i ↦ ⟪f_L2, ψ0 i⟫_ℝ := by
  refine ⟨funext fun α ↦ ?_, funext fun i ↦ ?_⟩
  · have hα := hv (ψ1 α) (Submodule.subset_span ⟨α, rfl⟩)
    rw [abstractMixedVariational_field ψ1 M₁ hM₁ F_hat α,
      abstractMixedVariational_divT ψ0 ψ1 D hD u_hat α,
      abstractMixedVariational_field ψ1 M₁ hM₁ Fgp_hat α] at hα
    exact hα
  · have hi := hq (ψ0 i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [abstractMixedVariational_div ψ0 ψ1 D hD F_hat i] at hi
    exact hi

private theorem abstractMixedVariational_mpr_flux
    {d N₀ : ℕ} {E_idx : Type*} [Fintype E_idx] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ0 : Fin N₀ → DomainL2 Ω) (ψ1 : E_idx → HDiv volume Ω)
    (M₁ : Matrix E_idx E_idx ℝ) (D : Matrix (Fin N₀) E_idx ℝ)
    (hM₁ : ∀ α β, M₁ α β = ⟪HDiv.field (ψ1 α), HDiv.field (ψ1 β)⟫_ℝ)
    (hD : ∀ i α, D i α = ⟪HDiv.div (ψ1 α), ψ0 i⟫_ℝ)
    (gD : HDiv volume Ω →L[ℝ] ℝ)
    (u_hat : Fin N₀ → ℝ) (F_hat Fgp_hat : E_idx → ℝ)
    (h1 : M₁ *ᵥ F_hat = Dᵀ *ᵥ u_hat + M₁ *ᵥ Fgp_hat - fun α ↦ gD (ψ1 α))
    {v : HDiv volume Ω} (hv : v ∈ Submodule.span ℝ (Set.range ψ1)) :
    ⟪HDiv.field (∑ α : E_idx, F_hat α • ψ1 α), HDiv.field v⟫_ℝ =
      ⟪∑ i : Fin N₀, u_hat i • ψ0 i, HDiv.div v⟫_ℝ +
        ⟪HDiv.field (∑ α : E_idx, Fgp_hat α • ψ1 α), HDiv.field v⟫_ℝ - gD v := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hv
  have h1L := abstractMixedVariational_sumFieldInner ψ1 M₁ hM₁ F_hat c
  have h1R1 := abstractMixedVariational_sumDivTInner ψ0 ψ1 D hD u_hat c
  have h1R2 := abstractMixedVariational_sumFieldInner ψ1 M₁ hM₁ Fgp_hat c
  have hgD : gD (∑ α : E_idx, c α • ψ1 α) = ∑ α : E_idx, c α * gD (ψ1 α) := by
    rw [_root_.map_sum gD]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul]
  rw [h1L, h1R1, h1R2, hgD]
  exact abstractMixedVariational_sumRealCombine (M₁ *ᵥ F_hat) (Dᵀ *ᵥ u_hat) (M₁ *ᵥ Fgp_hat) c
    (fun α ↦ gD (ψ1 α)) h1

private theorem abstractMixedVariational_mpr_div
    {d N₀ : ℕ} {E_idx : Type*} [Fintype E_idx] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ0 : Fin N₀ → DomainL2 Ω) (ψ1 : E_idx → HDiv volume Ω)
    (D : Matrix (Fin N₀) E_idx ℝ)
    (hD : ∀ i α, D i α = ⟪HDiv.div (ψ1 α), ψ0 i⟫_ℝ)
    (f_L2 : DomainL2 Ω) (F_hat : E_idx → ℝ)
    (h2 : D *ᵥ F_hat = fun i ↦ ⟪f_L2, ψ0 i⟫_ℝ)
    {q : DomainL2 Ω} (hq : q ∈ Submodule.span ℝ (Set.range ψ0)) :
    ⟪HDiv.div (∑ α : E_idx, F_hat α • ψ1 α), q⟫_ℝ = ⟪f_L2, q⟫_ℝ := by
  obtain ⟨e, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hq
  rw [inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_right,
    abstractMixedVariational_div ψ0 ψ1 D hD F_hat i, congrFun h2 i]

private theorem abstractMixedVariational_iff
    {d N₀ : ℕ} {E_idx : Type*} [Fintype E_idx] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ0 : Fin N₀ → DomainL2 Ω) (ψ1 : E_idx → HDiv volume Ω)
    (M₁ : Matrix E_idx E_idx ℝ) (D : Matrix (Fin N₀) E_idx ℝ)
    (hM₁ : ∀ α β, M₁ α β = ⟪HDiv.field (ψ1 α), HDiv.field (ψ1 β)⟫_ℝ)
    (hD : ∀ i α, D i α = ⟪HDiv.div (ψ1 α), ψ0 i⟫_ℝ)
    (gD : HDiv volume Ω →L[ℝ] ℝ) (f_L2 : DomainL2 Ω)
    (u_hat : Fin N₀ → ℝ) (F_hat Fgp_hat : E_idx → ℝ) :
    ((∀ v ∈ Submodule.span ℝ (Set.range ψ1),
        ⟪HDiv.field (∑ α : E_idx, F_hat α • ψ1 α), HDiv.field v⟫_ℝ =
          ⟪∑ i : Fin N₀, u_hat i • ψ0 i, HDiv.div v⟫_ℝ +
            ⟪HDiv.field (∑ α : E_idx, Fgp_hat α • ψ1 α), HDiv.field v⟫_ℝ - gD v) ∧
      (∀ q ∈ Submodule.span ℝ (Set.range ψ0),
        ⟪HDiv.div (∑ α : E_idx, F_hat α • ψ1 α), q⟫_ℝ = ⟪f_L2, q⟫_ℝ)) ↔
      (M₁ *ᵥ F_hat = Dᵀ *ᵥ u_hat + M₁ *ᵥ Fgp_hat - (fun α ↦ gD (ψ1 α)) ∧
        D *ᵥ F_hat = fun i ↦ ⟪f_L2, ψ0 i⟫_ℝ) :=
  ⟨fun ⟨hv, hq⟩ ↦ abstractMixedVariational_mp ψ0 ψ1 M₁ D hM₁ hD gD f_L2 u_hat F_hat Fgp_hat hv hq,
    fun ⟨h1, h2⟩ ↦ ⟨fun _ hv ↦ abstractMixedVariational_mpr_flux ψ0 ψ1 M₁ D hM₁ hD gD u_hat
        F_hat Fgp_hat h1 hv,
      fun _ hq ↦ abstractMixedVariational_mpr_div ψ0 ψ1 D hD f_L2 F_hat h2 hq⟩⟩

/-- Equivalence between the infinite-dimensional coarse FEEC weak variational system
(`main.tex:599-603`) and the matrix FEEC equations (`main.tex:609-615`). -/
theorem coarseMixedVariational_iff_matrix
    {d N₀ r : ℕ} {Cell IntEdge BdryEdge : Type*} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [Fintype Cell] [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φ0 : Cell → DomainL2 Ω)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (gD : HDiv volume Ω →L[ℝ] ℝ) (f_L2 : DomainL2 Ω)
    (u_hat : Fin N₀ → ℝ) (F_hat Fgp_hat : CoarseEdgeIdx N₀ r → ℝ) :
    let ψ0 := coarseZeroForm W φ0
    let ψ1 := coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry
    let M₁ := coarseMassOne W cellL cellR bdryGroup bdryCell φInt φBdry
    let D := coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry
    let u := ∑ i : Fin N₀, u_hat i • ψ0 i
    let F := ∑ α : CoarseEdgeIdx N₀ r, F_hat α • ψ1 α
    let F_gp := ∑ α : CoarseEdgeIdx N₀ r, Fgp_hat α • ψ1 α
    let g_D := fun α ↦ gD (ψ1 α)
    let f_src := fun i ↦ ⟪f_L2, ψ0 i⟫_ℝ
    ((∀ v ∈ coarseFluxSpace W cellL cellR bdryGroup bdryCell φInt φBdry,
        ⟪HDiv.field F, HDiv.field v⟫_ℝ =
          ⟪u, HDiv.div v⟫_ℝ + ⟪HDiv.field F_gp, HDiv.field v⟫_ℝ - gD v) ∧
      (∀ q ∈ coarseScalarSpace W φ0, ⟪HDiv.div F, q⟫_ℝ = ⟪f_L2, q⟫_ℝ)) ↔
      (M₁ *ᵥ F_hat = Dᵀ *ᵥ u_hat + M₁ *ᵥ Fgp_hat - g_D ∧ D *ᵥ F_hat = f_src) := by
  rw [coarseFluxSpace_def, coarseScalarSpace_def]
  exact abstractMixedVariational_iff
    (coarseZeroForm W φ0) (coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry)
    (coarseMassOne W cellL cellR bdryGroup bdryCell φInt φBdry)
    (coarseDivMatrix W cellL cellR bdryGroup bdryCell φ0 φInt φBdry)
    (coarseMassOne_apply W cellL cellR bdryGroup bdryCell φInt φBdry)
    (coarseDivMatrix_apply W cellL cellR bdryGroup bdryCell φ0 φInt φBdry)
    gD f_L2 u_hat F_hat Fgp_hat

end CoarseGalerkinBridge

/-- Noise-regularized GP covariance matrix `\widetilde{K} = K + σ_ε² I` (`main.tex:678, 762`). -/
def regKernel [DecidableEq E] (K : Matrix E E ℝ) (σ_ε : ℝ) : Matrix E E ℝ :=
  K + σ_ε ^ 2 • (1 : Matrix E E ℝ)
theorem regKernel_def [DecidableEq E] (K : Matrix E E ℝ) (σ_ε : ℝ) :
    regKernel K σ_ε = K + σ_ε ^ 2 • (1 : Matrix E E ℝ) := by rfl

/-- Primal Hessian `H = \widetilde{K}⁻¹ + R_Γᵀ R_Γ` of the inner recovery problem
(`main.tex:737-739`). -/
noncomputable def innerRecoveryHessian [Fintype E] [DecidableEq E] [Fintype ΓIdx]
    (K_tilde : Matrix E E ℝ) (R_Γ : Matrix ΓIdx E ℝ) : Matrix E E ℝ := K_tilde⁻¹ + R_Γᵀ * R_Γ
theorem innerRecoveryHessian_def [Fintype E] [DecidableEq E] [Fintype ΓIdx]
    (K_tilde : Matrix E E ℝ) (R_Γ : Matrix ΓIdx E ℝ) :
    innerRecoveryHessian K_tilde R_Γ = K_tilde⁻¹ + R_Γᵀ * R_Γ := by rfl

/-- Inner constrained optimal recovery objective (`eq:opt_inner`, `main.tex:715-728`). -/
noncomputable def innerRecoveryObjective [Fintype V] [Fintype E] [DecidableEq E] [Fintype ΓIdx]
    (K_tilde : Matrix E E ℝ) (R_Γ : Matrix ΓIdx E ℝ) (M₁ : Matrix E E ℝ)
    (D : Matrix V E ℝ) (g_D : E → ℝ) (F_data : ΓIdx → ℝ) (u : V → ℝ) (F_gp : E → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (F_data - R_Γ *ᵥ coarseFluxReconstruct M₁ D g_D u F_gp)‖ ^ 2 +
    F_gp ⬝ᵥ (K_tilde⁻¹ *ᵥ F_gp) + Real.log K_tilde.det
theorem innerRecoveryObjective_def [Fintype V] [Fintype E] [DecidableEq E] [Fintype ΓIdx]
    (K_tilde : Matrix E E ℝ) (R_Γ : Matrix ΓIdx E ℝ) (M₁ : Matrix E E ℝ)
    (D : Matrix V E ℝ) (g_D : E → ℝ) (F_data : ΓIdx → ℝ) (u : V → ℝ) (F_gp : E → ℝ) :
    innerRecoveryObjective K_tilde R_Γ M₁ D g_D F_data u F_gp =
      ‖WithLp.toLp 2 (F_data - R_Γ *ᵥ coarseFluxReconstruct M₁ D g_D u F_gp)‖ ^ 2 +
        F_gp ⬝ᵥ (K_tilde⁻¹ *ᵥ F_gp) + Real.log K_tilde.det := by rfl

/-- Top KKT right-hand side `r_t = R_Γᵀ (F_{Γ,data} - R_Γ (M_1⁻¹ Dᵀ u - M_1⁻¹ g_D))`
(`main.tex:750-757, 772`). -/
noncomputable def kktRhsTop [Fintype V] [Fintype E] [DecidableEq E] [Fintype ΓIdx]
    (R_Γ : Matrix ΓIdx E ℝ) (M₁ : Matrix E E ℝ) (D : Matrix V E ℝ)
    (g_D : E → ℝ) (F_data : ΓIdx → ℝ) (u : V → ℝ) : E → ℝ :=
  R_Γᵀ *ᵥ (F_data - R_Γ *ᵥ (M₁⁻¹ *ᵥ (Dᵀ *ᵥ u) - M₁⁻¹ *ᵥ g_D))
theorem kktRhsTop_def [Fintype V] [Fintype E] [DecidableEq E] [Fintype ΓIdx]
    (R_Γ : Matrix ΓIdx E ℝ) (M₁ : Matrix E E ℝ) (D : Matrix V E ℝ)
    (g_D : E → ℝ) (F_data : ΓIdx → ℝ) (u : V → ℝ) :
    kktRhsTop R_Γ M₁ D g_D F_data u =
      R_Γᵀ *ᵥ (F_data - R_Γ *ᵥ (M₁⁻¹ *ᵥ (Dᵀ *ᵥ u) - M₁⁻¹ *ᵥ g_D)) := by rfl

/-- Saddle-point KKT block matrix `[H, Dᵀ; D, 0]` (`main.tex:736-743`). -/
def kktMatrix (H : Matrix E E ℝ) (D : Matrix V E ℝ) : Matrix (E ⊕ V) (E ⊕ V) ℝ :=
  Matrix.fromBlocks H Dᵀ D 0
theorem kktMatrix_def (H : Matrix E E ℝ) (D : Matrix V E ℝ) :
    kktMatrix H D = Matrix.fromBlocks H Dᵀ D 0 := by rfl

/-- Positive definiteness of `regKernel`, `innerRecoveryHessian`, Schur complement, and outer normal
matrix (`alg:bilevel` line 696 and `eq:opt_outer`, `main.tex:802`). -/
theorem posDef_regKernel [DecidableEq E] {K : Matrix E E ℝ} (hK : K.PosSemidef) {σ_ε : ℝ}
    (hσ : 0 < σ_ε) : (regKernel K σ_ε).PosDef := by
  rw [regKernel_def]
  exact Matrix.PosDef.posSemidef_add hK (Matrix.PosDef.one.smul (sq_pos_of_pos hσ))

theorem posDef_innerRecoveryHessian_of_posDef [Fintype E] [DecidableEq E] [Fintype ΓIdx]
    {K_tilde : Matrix E E ℝ} (hK : K_tilde.PosDef) (R_Γ : Matrix ΓIdx E ℝ) :
    (innerRecoveryHessian K_tilde R_Γ).PosDef := by
  rw [innerRecoveryHessian_def]
  exact hK.inv.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self R_Γ)

theorem posDef_innerRecoveryHessian [Fintype E] [DecidableEq E] [Fintype ΓIdx]
    {K : Matrix E E ℝ} (hK : K.PosSemidef) {σ_ε : ℝ} (hσ : 0 < σ_ε) (R_Γ : Matrix ΓIdx E ℝ) :
    (innerRecoveryHessian (regKernel K σ_ε) R_Γ).PosDef :=
  posDef_innerRecoveryHessian_of_posDef (posDef_regKernel hK hσ) R_Γ

theorem surjective_mulVec_iff_rank_eq_card [Fintype V] [Fintype E] (D : Matrix V E ℝ) :
    Function.Surjective D.mulVec ↔ D.rank = Fintype.card V := by
  rw [Matrix.rank, ← Module.finrank_eq_card_basis (Pi.basisFun ℝ V)]
  exact ⟨fun h ↦ by
      rw [LinearMap.range_eq_top.mpr h]
      exact (LinearEquiv.ofTop (⊤ : Submodule ℝ (V → ℝ)) rfl).finrank_eq,
    fun h ↦ LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq h)⟩

theorem posDef_schurComplement [Finite V] [Fintype E] [DecidableEq E]
    {H : Matrix E E ℝ} (hH : H.PosDef) {D : Matrix V E ℝ} (hD : Function.Surjective D.mulVec) :
    (D * H⁻¹ * Dᵀ).PosDef := by
  let _ : Fintype V := Fintype.ofFinite V
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hH.inv.mul_mul_conjTranspose_same (vecMul_injective_of_mulVec_surjective hD)

theorem posDef_outerNormalMatrix [Finite V] [Fintype E] [DecidableEq E]
    {M₁ : Matrix E E ℝ} (hM₁ : M₁.PosDef) {D : Matrix V E ℝ} (hD : Function.Surjective D.mulVec) :
    (D * M₁⁻¹ * Dᵀ).PosDef := posDef_schurComplement hM₁ hD

section SchurKKT

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Schur-complement Lagrange multiplier `λ = (D H⁻¹ Dᵀ)⁻¹ (D H⁻¹ r_t - r_b)` (`main.tex:764`). -/
noncomputable def schurMultiplier (H : Matrix E E ℝ) (D : Matrix V E ℝ) (r_t : E → ℝ)
    (r_b : V → ℝ) : V → ℝ := (D * H⁻¹ * Dᵀ)⁻¹ *ᵥ (D *ᵥ (H⁻¹ *ᵥ r_t) - r_b)
theorem schurMultiplier_def (H : Matrix E E ℝ) (D : Matrix V E ℝ) (r_t : E → ℝ) (r_b : V → ℝ) :
    schurMultiplier H D r_t r_b = (D * H⁻¹ * Dᵀ)⁻¹ *ᵥ (D *ᵥ (H⁻¹ *ᵥ r_t) - r_b) := by rfl

/-- Schur-complement optimal GP flux `\widehat{F}^{gp, \star} = H⁻¹ (r_t - Dᵀ λ)`
(`main.tex:768-770`). -/
noncomputable def schurOptimalFlux (H : Matrix E E ℝ) (D : Matrix V E ℝ) (r_t : E → ℝ)
    (r_b : V → ℝ) : E → ℝ := H⁻¹ *ᵥ (r_t - Dᵀ *ᵥ schurMultiplier H D r_t r_b)
theorem schurOptimalFlux_def (H : Matrix E E ℝ) (D : Matrix V E ℝ) (r_t : E → ℝ) (r_b : V → ℝ) :
    schurOptimalFlux H D r_t r_b = H⁻¹ *ᵥ (r_t - Dᵀ *ᵥ schurMultiplier H D r_t r_b) := by rfl

/-- Unique solution of the outer normal equation `(D * M₁⁻¹ * Dᵀ) *ᵥ u = b - D *ᵥ F_star`. -/
theorem outerNormalMatrix_mulVec_eq_iff {M₁ : Matrix E E ℝ} (hM₁ : M₁.PosDef)
    {D : Matrix V E ℝ} (hD : Function.Surjective D.mulVec) (b : V → ℝ) (F_star : E → ℝ)
    (u : V → ℝ) :
    (D * M₁⁻¹ * Dᵀ) *ᵥ u = b - D *ᵥ F_star ↔
      u = (D * M₁⁻¹ * Dᵀ)⁻¹ *ᵥ (b - D *ᵥ F_star) :=
  mulVec_eq_iff_eq_inv_mulVec (isUnit_det_of_posDef (posDef_outerNormalMatrix hM₁ hD)) _ _

/-- Exact KKT solution and uniqueness theorem (`main.tex:736-771`): under `H.PosDef` and surjective
`D.mulVec`, `(schurOptimalFlux H D r_t r_b, schurMultiplier H D r_t r_b)` is the unique solution of
`kktMatrix H D *ᵥ Sum.elim F_gp lam = Sum.elim r_t r_b`. -/
theorem kktMatrix_mulVec_eq_iff {H : Matrix E E ℝ} (hH : H.PosDef)
    {D : Matrix V E ℝ} (hD : Function.Surjective D.mulVec)
    (r_t : E → ℝ) (r_b : V → ℝ) (F_gp : E → ℝ) (lam : V → ℝ) :
    kktMatrix H D *ᵥ Sum.elim F_gp lam = Sum.elim r_t r_b ↔
      F_gp = schurOptimalFlux H D r_t r_b ∧ lam = schurMultiplier H D r_t r_b := by
  have hH_det : IsUnit H.det := isUnit_det_of_posDef hH
  have hS_det : IsUnit (D * H⁻¹ * Dᵀ).det := isUnit_det_of_posDef (posDef_schurComplement hH hD)
  have hblock : kktMatrix H D *ᵥ Sum.elim F_gp lam = Sum.elim r_t r_b ↔
      H *ᵥ F_gp + Dᵀ *ᵥ lam = r_t ∧ D *ᵥ F_gp = r_b := by
    rw [kktMatrix_def, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero]
    exact ⟨fun h ↦ ⟨funext fun e ↦ congrFun h (Sum.inl e), funext fun v ↦ congrFun h (Sum.inr v)⟩,
      fun ⟨h1, h2⟩ ↦ by ext (e | v) <;> [exact congrFun h1 e; exact congrFun h2 v]⟩
  have htop : H *ᵥ F_gp + Dᵀ *ᵥ lam = r_t ↔ F_gp = H⁻¹ *ᵥ (r_t - Dᵀ *ᵥ lam) := by
    rw [← eq_sub_iff_add_eq, mulVec_eq_iff_eq_inv_mulVec hH_det]
  have hschur : D *ᵥ (H⁻¹ *ᵥ (r_t - Dᵀ *ᵥ lam)) = r_b ↔ lam = schurMultiplier H D r_t r_b := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    have hmul : D *ᵥ (H⁻¹ *ᵥ (Dᵀ *ᵥ lam)) = (D * H⁻¹ * Dᵀ) *ᵥ lam := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hlin : D *ᵥ (H⁻¹ *ᵥ r_t) - (D * H⁻¹ * Dᵀ) *ᵥ lam = r_b ↔
        (D * H⁻¹ * Dᵀ) *ᵥ lam = D *ᵥ (H⁻¹ *ᵥ r_t) - r_b := by
      constructor <;> intro h <;> ext v <;>
        (have hv := congrFun h v; simp only [Pi.sub_apply] at hv ⊢; linarith)
    rw [hmul, hlin, mulVec_eq_iff_eq_inv_mulVec hS_det, schurMultiplier_def]
  rw [hblock]; refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hF := htop.mp h1; rw [hF] at h2; have hlam := hschur.mp h2
    exact ⟨by rw [hF, hlam, schurOptimalFlux_def], hlam⟩
  · subst h1 h2
    have hF : schurOptimalFlux H D r_t r_b = H⁻¹ *ᵥ (r_t - Dᵀ *ᵥ schurMultiplier H D r_t r_b) :=
      schurOptimalFlux_def H D r_t r_b
    exact ⟨htop.mpr hF, by rw [hF]; exact hschur.mpr rfl⟩

theorem kktMatrix_mulVec_schur {H : Matrix E E ℝ} (hH : H.PosDef)
    {D : Matrix V E ℝ} (hD : Function.Surjective D.mulVec) (r_t : E → ℝ) (r_b : V → ℝ) :
    kktMatrix H D *ᵥ Sum.elim (schurOptimalFlux H D r_t r_b) (schurMultiplier H D r_t r_b) =
      Sum.elim r_t r_b := (kktMatrix_mulVec_eq_iff hH hD r_t r_b _ _).mpr ⟨rfl, rfl⟩

theorem mulVec_schurOptimalFlux {H : Matrix E E ℝ} (hH : H.PosDef)
    {D : Matrix V E ℝ} (hD : Function.Surjective D.mulVec) (r_t : E → ℝ) (r_b : V → ℝ) :
    D *ᵥ schurOptimalFlux H D r_t r_b = r_b := by
  have h := kktMatrix_mulVec_schur hH hD r_t r_b
  rw [kktMatrix_def, Matrix.fromBlocks_mulVec] at h; ext v; simpa using congrFun h (Sum.inr v)

end SchurKKT

/-- Uniqueness (`ExistsUnique`) of the full KKT vector solution on `E ⊕ V → ℝ`. -/
theorem existsUnique_kktMatrix_mulVec [Fintype V] [Fintype E]
    {H : Matrix E E ℝ} (hH : H.PosDef) {D : Matrix V E ℝ} (hD : Function.Surjective D.mulVec)
    (r_t : E → ℝ) (r_b : V → ℝ) : ∃! z : E ⊕ V → ℝ, kktMatrix H D *ᵥ z = Sum.elim r_t r_b := by
  classical
  refine ⟨Sum.elim (schurOptimalFlux H D r_t r_b) (schurMultiplier H D r_t r_b),
    kktMatrix_mulVec_schur hH hD r_t r_b, fun z hz ↦ ?_⟩
  have hz_eta : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by ext (e | v) <;> rfl
  rw [← hz_eta] at hz ⊢
  obtain ⟨h1, h2⟩ := (kktMatrix_mulVec_eq_iff hH hD r_t r_b (z ∘ Sum.inl) (z ∘ Sum.inr)).mp hz
  rw [h1, h2]

private theorem innerRecoveryObjective_quadratic_expansion
    [Fintype V] [Fintype E] [DecidableEq E] [Fintype ΓIdx]
    (K_tilde : Matrix E E ℝ) (R_Γ : Matrix ΓIdx E ℝ) (M₁ : Matrix E E ℝ)
    (D : Matrix V E ℝ) (g_D : E → ℝ) (F_data : ΓIdx → ℝ) (u : V → ℝ) (F_gp : E → ℝ) :
    innerRecoveryObjective K_tilde R_Γ M₁ D g_D F_data u F_gp =
      (F_data - R_Γ *ᵥ (M₁⁻¹ *ᵥ (Dᵀ *ᵥ u) - M₁⁻¹ *ᵥ g_D)) ⬝ᵥ
          (F_data - R_Γ *ᵥ (M₁⁻¹ *ᵥ (Dᵀ *ᵥ u) - M₁⁻¹ *ᵥ g_D)) -
        2 * (F_gp ⬝ᵥ kktRhsTop R_Γ M₁ D g_D F_data u) +
        F_gp ⬝ᵥ (innerRecoveryHessian K_tilde R_Γ *ᵥ F_gp) + Real.log K_tilde.det := by
  have hsub_sq : ∀ w : ΓIdx → ℝ, (w - R_Γ *ᵥ F_gp) ⬝ᵥ (w - R_Γ *ᵥ F_gp) =
      w ⬝ᵥ w - 2 * (F_gp ⬝ᵥ (R_Γᵀ *ᵥ w)) + F_gp ⬝ᵥ ((R_Γᵀ * R_Γ) *ᵥ F_gp) := fun w ↦ by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w (R_Γ *ᵥ F_gp),
      dotProduct_transpose_mulVec R_Γ F_gp w, dotProduct_transpose_mulVec R_Γ F_gp (R_Γ *ᵥ F_gp),
      Matrix.mulVec_mulVec]; ring
  set y : ΓIdx → ℝ := F_data - R_Γ *ᵥ (M₁⁻¹ *ᵥ (Dᵀ *ᵥ u) - M₁⁻¹ *ᵥ g_D)
  have hres : F_data - R_Γ *ᵥ coarseFluxReconstruct M₁ D g_D u F_gp = y - R_Γ *ᵥ F_gp := by
    ext γ; simp only [y, coarseFluxReconstruct_def, Matrix.mulVec_sub, Matrix.mulVec_add,
      Pi.sub_apply, Pi.add_apply]; ring
  have hnorm : ‖WithLp.toLp 2 (y - R_Γ *ᵥ F_gp)‖ ^ 2 = (y - R_Γ *ᵥ F_gp) ⬝ᵥ (y - R_Γ *ᵥ F_gp) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq, dotProduct]
  rw [innerRecoveryObjective_def, hres, hnorm, hsub_sq y, kktRhsTop_def, innerRecoveryHessian_def,
    Matrix.add_mulVec, dotProduct_add]; ring

section ConstrainedGlobalOptimality

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ΓIdx]

/-- Quadratic completion-of-squares identity on the conservation subspace: for `K_tilde.PosDef`,
surjective `D.mulVec`, `H = innerRecoveryHessian K_tilde R_Γ`, `r_t = kktRhsTop ...`, and
`F_star = schurOptimalFlux H D r_t r_b`, every feasible `F_gp` satisfying `D *ᵥ F_gp = r_b` obeys
`J(F_gp) = J(F_star) + (F_gp - F_star) ⬝ᵥ (H *ᵥ (F_gp - F_star))`. -/
theorem innerRecoveryObjective_eq_add_quadForm
    {K_tilde : Matrix E E ℝ} (hK : K_tilde.PosDef) (R_Γ : Matrix ΓIdx E ℝ)
    (M₁ : Matrix E E ℝ) {D : Matrix V E ℝ} (hD : Function.Surjective D.mulVec)
    (g_D : E → ℝ) (F_data : ΓIdx → ℝ) (u : V → ℝ) (r_b : V → ℝ)
    {F_gp : E → ℝ} (hfeas : D *ᵥ F_gp = r_b) :
    let H := innerRecoveryHessian K_tilde R_Γ
    let r_t := kktRhsTop R_Γ M₁ D g_D F_data u
    let F_star := schurOptimalFlux H D r_t r_b
    innerRecoveryObjective K_tilde R_Γ M₁ D g_D F_data u F_gp =
      innerRecoveryObjective K_tilde R_Γ M₁ D g_D F_data u F_star +
        (F_gp - F_star) ⬝ᵥ (H *ᵥ (F_gp - F_star)) := by
  dsimp only
  set H := innerRecoveryHessian K_tilde R_Γ
  set r_t := kktRhsTop R_Γ M₁ D g_D F_data u
  set F_star := schurOptimalFlux H D r_t r_b
  set lam := schurMultiplier H D r_t r_b
  set δ : E → ℝ := F_gp - F_star
  have hH : H.PosDef := posDef_innerRecoveryHessian_of_posDef hK R_Γ
  have hH_symm : Hᵀ = H := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.isHermitian
  have hkkt := kktMatrix_mulVec_schur hH hD r_t r_b
  rw [kktMatrix_def, Matrix.fromBlocks_mulVec] at hkkt
  have hstat : H *ᵥ F_star + Dᵀ *ᵥ lam = r_t := by
    ext e; simpa [F_star, lam] using congrFun hkkt (Sum.inl e)
  have hδ_ker : D *ᵥ δ = 0 := by
    simp [δ, F_star, Matrix.mulVec_sub, hfeas, mulVec_schurOptimalFlux hH hD r_t r_b]
  have hcross : δ ⬝ᵥ (H *ᵥ F_star) - δ ⬝ᵥ r_t = 0 := by
    rw [← dotProduct_sub]
    have hsub : H *ᵥ F_star - r_t = -(Dᵀ *ᵥ lam) := by
      ext e; have he := congrFun hstat e
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at he ⊢; linarith
    rw [hsub, dotProduct_neg, ← dotProduct_transpose_mulVec D δ lam, hδ_ker, zero_dotProduct,
      neg_zero]
  have hsym_quad : F_star ⬝ᵥ (H *ᵥ δ) = δ ⬝ᵥ (H *ᵥ F_star) := by
    rw [dotProduct_comm, dotProduct_transpose_mulVec H δ F_star, hH_symm]
  have hF_eq : F_gp = F_star + δ := by simp [δ]
  rw [innerRecoveryObjective_quadratic_expansion K_tilde R_Γ M₁ D g_D F_data u F_gp,
    innerRecoveryObjective_quadratic_expansion K_tilde R_Γ M₁ D g_D F_data u F_star]
  change _ - 2 * (F_gp ⬝ᵥ r_t) + F_gp ⬝ᵥ (H *ᵥ F_gp) + _ =
    (_ - 2 * (F_star ⬝ᵥ r_t) + F_star ⬝ᵥ (H *ᵥ F_star) + _) + δ ⬝ᵥ (H *ᵥ δ)
  rw [hF_eq, add_dotProduct, add_dotProduct, Matrix.mulVec_add, dotProduct_add, dotProduct_add,
    hsym_quad]
  linarith

/-- Global optimality of `schurOptimalFlux` over all conservation-feasible `F_gp`. -/
theorem innerRecoveryObjective_schurOptimalFlux_le
    {K_tilde : Matrix E E ℝ} (hK : K_tilde.PosDef) (R_Γ : Matrix ΓIdx E ℝ)
    (M₁ : Matrix E E ℝ) {D : Matrix V E ℝ} (hD : Function.Surjective D.mulVec)
    (g_D : E → ℝ) (F_data : ΓIdx → ℝ) (u : V → ℝ) (r_b : V → ℝ)
    {F_gp : E → ℝ} (hfeas : D *ᵥ F_gp = r_b) :
    let H := innerRecoveryHessian K_tilde R_Γ
    let r_t := kktRhsTop R_Γ M₁ D g_D F_data u
    innerRecoveryObjective K_tilde R_Γ M₁ D g_D F_data u (schurOptimalFlux H D r_t r_b) ≤
      innerRecoveryObjective K_tilde R_Γ M₁ D g_D F_data u F_gp := by
  dsimp only
  rw [innerRecoveryObjective_eq_add_quadForm hK R_Γ M₁ hD g_D F_data u r_b hfeas]
  have hH := posDef_innerRecoveryHessian_of_posDef hK R_Γ
  simpa using hH.posSemidef.dotProduct_mulVec_nonneg
    (F_gp - schurOptimalFlux (innerRecoveryHessian K_tilde R_Γ) D
      (kktRhsTop R_Γ M₁ D g_D F_data u) r_b)

/-- Strict uniqueness of the constrained global minimizer: for conservation-feasible `F_gp`,
`innerRecoveryObjective` attains its minimum iff `F_gp = schurOptimalFlux H D r_t r_b`. -/
theorem innerRecoveryObjective_eq_iff_eq_schurOptimalFlux
    {K_tilde : Matrix E E ℝ} (hK : K_tilde.PosDef) (R_Γ : Matrix ΓIdx E ℝ)
    (M₁ : Matrix E E ℝ) {D : Matrix V E ℝ} (hD : Function.Surjective D.mulVec)
    (g_D : E → ℝ) (F_data : ΓIdx → ℝ) (u : V → ℝ) (r_b : V → ℝ)
    {F_gp : E → ℝ} (hfeas : D *ᵥ F_gp = r_b) :
    let H := innerRecoveryHessian K_tilde R_Γ
    let r_t := kktRhsTop R_Γ M₁ D g_D F_data u
    let F_star := schurOptimalFlux H D r_t r_b
    innerRecoveryObjective K_tilde R_Γ M₁ D g_D F_data u F_gp =
      innerRecoveryObjective K_tilde R_Γ M₁ D g_D F_data u F_star ↔ F_gp = F_star := by
  dsimp only
  set H := innerRecoveryHessian K_tilde R_Γ
  set r_t := kktRhsTop R_Γ M₁ D g_D F_data u
  set F_star := schurOptimalFlux H D r_t r_b
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  have hH := posDef_innerRecoveryHessian_of_posDef hK R_Γ
  have hpos := hH.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  simp only [star_trivial] at hpos
  have hquad := innerRecoveryObjective_eq_add_quadForm hK R_Γ M₁ hD g_D F_data u r_b hfeas
  dsimp only at hquad; linarith

/-- Outer bilevel optimization objective
`L_outer(u) = ‖F_{Γ,data} - R_Γ (M₁⁻¹ Dᵀ u + F_star - M₁⁻¹ g_D)‖² + ‖u_data - ∑_i u_i Ψ_0_i‖²`
(`eq:opt_outer`, `main.tex:799-801`). -/
noncomputable def outerRecoveryObjective {FineU : Type*} [NormedAddCommGroup FineU]
    [Module ℝ FineU] (M₁ : Matrix E E ℝ) (D : Matrix V E ℝ) (R_Γ : Matrix ΓIdx E ℝ)
    (g_D : E → ℝ) (F_data : ΓIdx → ℝ) (F_star : E → ℝ)
    (u_data : FineU) (Ψ₀ : V → FineU) (u : V → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (F_data - R_Γ *ᵥ coarseFluxReconstruct M₁ D g_D u F_star)‖ ^ 2 +
    ‖u_data - ∑ i : V, u i • Ψ₀ i‖ ^ 2

omit [DecidableEq V] in
theorem outerRecoveryObjective_def {FineU : Type*} [NormedAddCommGroup FineU]
    [Module ℝ FineU] (M₁ : Matrix E E ℝ) (D : Matrix V E ℝ) (R_Γ : Matrix ΓIdx E ℝ)
    (g_D : E → ℝ) (F_data : ΓIdx → ℝ) (F_star : E → ℝ)
    (u_data : FineU) (Ψ₀ : V → FineU) (u : V → ℝ) :
    outerRecoveryObjective M₁ D R_Γ g_D F_data F_star u_data Ψ₀ u =
      ‖WithLp.toLp 2 (F_data - R_Γ *ᵥ coarseFluxReconstruct M₁ D g_D u F_star)‖ ^ 2 +
        ‖u_data - ∑ i : V, u i • Ψ₀ i‖ ^ 2 := by rfl

/-- Outer conservation constraint uniqueness and constrained global optimality (`eq:opt_outer`,
`main.tex:797-805`): under `M₁.PosDef` and surjective `D.mulVec`, the conservation constraint
`D M₁⁻¹ Dᵀ u + D F_star = b` uniquely determines `u_star = (D M₁⁻¹ Dᵀ)⁻¹ (b - D F_star)`, which is
therefore the unique feasible point and unique constrained global minimizer of
`outerRecoveryObjective`. -/
theorem outerRecoveryObjective_unique_minimizer {FineU : Type*} [NormedAddCommGroup FineU]
    [Module ℝ FineU] {M₁ : Matrix E E ℝ} (hM₁ : M₁.PosDef)
    {D : Matrix V E ℝ} (hD : Function.Surjective D.mulVec)
    (R_Γ : Matrix ΓIdx E ℝ) (g_D : E → ℝ) (F_data : ΓIdx → ℝ) (b : V → ℝ) (F_star : E → ℝ)
    (u_data : FineU) (Ψ₀ : V → FineU) :
    let u_star := (D * M₁⁻¹ * Dᵀ)⁻¹ *ᵥ (b - D *ᵥ F_star)
    (D * M₁⁻¹ * Dᵀ) *ᵥ u_star + D *ᵥ F_star = b ∧
      ∀ u : V → ℝ, (D * M₁⁻¹ * Dᵀ) *ᵥ u + D *ᵥ F_star = b →
        u = u_star ∧
          outerRecoveryObjective M₁ D R_Γ g_D F_data F_star u_data Ψ₀ u_star ≤
            outerRecoveryObjective M₁ D R_Γ g_D F_data F_star u_data Ψ₀ u := by
  dsimp only
  set u_star := (D * M₁⁻¹ * Dᵀ)⁻¹ *ᵥ (b - D *ᵥ F_star)
  have hsol : (D * M₁⁻¹ * Dᵀ) *ᵥ u_star = b - D *ᵥ F_star :=
    (outerNormalMatrix_mulVec_eq_iff hM₁ hD b F_star u_star).mpr rfl
  refine ⟨by rw [hsol, sub_add_cancel], fun u hu ↦ ?_⟩
  have hu' : (D * M₁⁻¹ * Dᵀ) *ᵥ u = b - D *ᵥ F_star := eq_sub_of_add_eq hu
  have heq : u = u_star := (outerNormalMatrix_mulVec_eq_iff hM₁ hD b F_star u).mp hu'
  exact ⟨heq, heq ▸ le_rfl⟩

end ConstrainedGlobalOptimality

end OptimalRecoveryKKT

end Papers.arxiv_2606_11650
