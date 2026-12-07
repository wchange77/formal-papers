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

public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
public import PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Basic
public import PaperLib.NumericalAnalysis.SimplexSpline.MacroElement
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2606_11650.Defs
public import TauCeti.Geometry.Convex.FullSimplex

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Coarse $P_0$ and $\mathrm{RT}_0$ Geometric Embeddings and Simplex Integrals

This module formalizes the geometric embeddings of data-driven partition-of-unity (PoU) Whitney
coarse 0-forms and coarse $\mathrm{RT}_0$ 1-forms from `arXiv:2606.11650v1` (Section 4.3), together
with the exact $d$-simplex barycenter and lowest-order Raviart--Thomas element integrals, normal
flux projection, symmetric-pair collinearity criterion, and planar conformal mesh instantiations
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_11650.coarseScalarGeomEmbedding`,
  `Papers.arxiv_2606_11650.coarseScalarGeomEmbedding_eq_sum`,
  `Papers.arxiv_2606_11650.coarseScalarGeomEmbedding_nonneg`,
  `Papers.arxiv_2606_11650.coarseScalarGeomEmbedding_pos`,
  `Papers.arxiv_2606_11650.sum_coarseScalarGeomEmbedding`: coarse $P_0$ scalar geometric
  embedding $s_i = \int_\Omega \psi_i^0(x)\,dx$, fine-cell integral expansion, nonnegativity,
  strict positivity, and total-measure conservation.
* `Papers.arxiv_2606_11650.coarseFluxGeomEmbedding`,
  `Papers.arxiv_2606_11650.coarseFluxGeomEmbedding_inr`,
  `Papers.arxiv_2606_11650.coarseFluxGeomEmbedding_inl`: coarse $\mathrm{RT}_0$ vector geometric
  embedding $\mathbf{s}_\alpha = \int_\Omega \psi_\alpha^1(x)\,dx$ and exact expansions for
  boundary and interior coarse 1-forms.
* `Papers.arxiv_2606_11650.simplexBarycenter`,
  `Papers.arxiv_2606_11650.oppositeFacetCentroid`,
  `Papers.arxiv_2606_11650.volume_real_closedSimplex_pos`,
  `Papers.arxiv_2606_11650.setIntegral_closedSimplex_id`,
  `Papers.arxiv_2606_11650.setIntegral_closedSimplex_sub_point`,
  `Papers.arxiv_2606_11650.localSimplexRT0`,
  `Papers.arxiv_2606_11650.setIntegral_localSimplexRT0`: $d$-simplex barycenter, opposite facet
  centroid, strict volume positivity, exact barycenter integral, and unit-flux local
  $\mathrm{RT}_0$ integral $\frac{1}{d+1}(b_F - v_j)$.
* `Papers.arxiv_2606_11650.interiorEdgeSimplexRT0`,
  `Papers.arxiv_2606_11650.setIntegral_interiorEdgeSimplexRT0`,
  `Papers.arxiv_2606_11650.interiorEdgeGeomCoeff`,
  `Papers.arxiv_2606_11650.inner_setIntegral_interiorEdgeSimplexRT0`,
  `Papers.arxiv_2606_11650.setIntegral_interiorEdgeSimplexRT0_eq_smul_of_collinear`,
  `Papers.arxiv_2606_11650.setIntegral_interiorEdgeSimplexRT0_eq_smul_iff`,
  `Papers.arxiv_2606_11650.setIntegral_interiorEdgeSimplexRT0_dim_one`,
  `Papers.arxiv_2606_11650.setIntegral_interiorEdgeSimplexRT0_stdSquareTriangulation`:
  two-simplex interior-edge $\mathrm{RT}_0$ basis function, exact integral
  $\frac{1}{d+1}(v_R - v_L)$, unconditional normal projection, collinearity characterization,
  unconditional $d = 1$ vector identity, and positive $d = 2$ instantiation on
  `SimplexSpline.stdSquareTriangulation`.
* `Papers.arxiv_2606_11650.shearedRectTriangulation`,
  `Papers.arxiv_2606_11650.shearedRectDiagEdge`,
  `Papers.arxiv_2606_11650.isConformalTriangulation_shearedRectTriangulation`,
  `Papers.arxiv_2606_11650.isInteriorEdge_shearedRectDiagEdge`,
  `Papers.arxiv_2606_11650.oppositeEdgeLength_shearedRectTriangulation`,
  `Papers.arxiv_2606_11650.not_exists_smul_oppositeUnitOutwardNormal_shearedRectTriangulation`:
  two-triangle conformal triangulation of $[0, 2] \times [0, 1]$ along $[(0, 0), (2, 1)]$ showing
  that vector collinearity with the shared edge normal requires opposite-vertex alignment.

## Source correspondence

* `main.tex` (`arXiv:2606.11650v1`),
  `\label{subsec:geom_embedding}` (`main.tex:807-854`):
  * First unnumbered proposition (`main.tex:812-823`): `coarseScalarGeomEmbedding`,
    `coarseScalarGeomEmbedding_eq_sum`, `coarseScalarGeomEmbedding_nonneg`,
    `coarseScalarGeomEmbedding_pos`, `sum_coarseScalarGeomEmbedding`.
  * Second unnumbered proposition, expansion part (`main.tex:826-842`):
    `coarseFluxGeomEmbedding`, `coarseFluxGeomEmbedding_inr`, `coarseFluxGeomEmbedding_inl`.
  * Second unnumbered proposition, elementwise $\mathrm{RT}_0$ integral part (`main.tex:844-851`):
    `simplexBarycenter`, `oppositeFacetCentroid`, `localSimplexRT0`,
    `setIntegral_localSimplexRT0`, `interiorEdgeSimplexRT0`, `setIntegral_interiorEdgeSimplexRT0`,
    `interiorEdgeGeomCoeff`, `inner_setIntegral_interiorEdgeSimplexRT0`,
    `setIntegral_interiorEdgeSimplexRT0_eq_smul_of_collinear`,
    `setIntegral_interiorEdgeSimplexRT0_dim_one`,
    `setIntegral_interiorEdgeSimplexRT0_stdSquareTriangulation`.

## Formalization Notes

* Second unnumbered proposition in Section 4.3 (`main.tex:844-851`, `arXiv:2606.11650v1`): for an
  interior facet $e$ shared by adjacent $d$-simplices $K_L(e)$ and $K_R(e)$ with opposite vertices
  $v_L$ and $v_R$, the exact integral of the unit-flux $\mathrm{RT}_0$ basis function is
  $\int_{K_L(e) \cup K_R(e)} \varphi_e^{\mathrm{RT}_0}(x)\,dx = \frac{1}{d+1}(v_R - v_L)$
  (`setIntegral_interiorEdgeSimplexRT0`). Its normal component
  $\langle \int_{K_L \cup K_R} \varphi_e^{\mathrm{RT}_0}, \hat{n}_e \rangle = c_e |e|$ holds
  unconditionally (`inner_setIntegral_interiorEdgeSimplexRT0`), and the full vector identity
  $\int_{K_L \cup K_R} \varphi_e^{\mathrm{RT}_0}(x)\,dx = c_e \hat{n}_e |e|$ holds whenever
  $v_R - v_L$ is parallel to $\hat{n}_e$ (`setIntegral_interiorEdgeSimplexRT0_eq_smul_iff`), which
  is automatic for $d = 1$ (`setIntegral_interiorEdgeSimplexRT0_dim_one`) and for symmetric planar
  triangle pairs such as `SimplexSpline.stdSquareTriangulation`
  (`setIntegral_interiorEdgeSimplexRT0_stdSquareTriangulation`). On non-symmetric planar conformal
  triangulations, $v_R - v_L$ can acquire a nonzero tangential component along $e$, as witnessed on
  the conformal two-triangle split of $[0, 2] \times [0, 1]$ along $[(0, 0), (2, 1)]$
  (`not_exists_smul_oppositeUnitOutwardNormal_shearedRectTriangulation`).
-/

public section

namespace Papers.arxiv_2606_11650

open MeasureTheory TopologicalSpace SobolevDiv FiniteElement Matrix
open scoped InnerProductSpace

/-! ### 1. Coarse $P_0$ Scalar and Coarse $\mathrm{RT}_0$ Vector Geometric Embeddings -/

section CoarseEmbeddings

private lemma lp_coeFn_finset_sum {d : ℕ} {α E : Type*}
    [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (s : Finset α) (h : α → Lp E 2 μ) :
    ⇑(∑ a ∈ s, h a : Lp E 2 μ) =ᵐ[μ] fun x ↦ ∑ a ∈ s, h a x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
    simpa using hx
  | insert b t hb ih =>
    rw [Finset.sum_insert hb]
    filter_upwards [Lp.coeFn_add (h b) (∑ a ∈ t, h a), ih] with x hx hxt
    rw [hx, Pi.add_apply, hxt, Finset.sum_insert hb]

private lemma integral_lp_finset_sum_smul {d : ℕ} {α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (s : Finset α) (c : α → ℝ) (g : α → Lp E 2 μ) :
    ∫ x, (∑ a ∈ s, c a • g a : Lp E 2 μ) x ∂μ =
      ∑ a ∈ s, c a • ∫ x, g a x ∂μ := by
  rw [integral_congr_ae (lp_coeFn_finset_sum s fun a ↦ c a • g a),
    integral_finsetSum s fun a _ ↦ (Lp.memLp (c a • g a)).integrable one_le_two]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_congr_ae (Lp.coeFn_smul (c a) (g a)), Pi.smul_def, integral_smul]

variable {d N₀ r : ℕ} {Cell IntEdge BdryEdge : Type*}
variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Coarse $P_0$ scalar geometric embedding $s_i = \int_\Omega \psi_i^0(x)\,dx$ associated with
the $i$-th partition-of-unity component. -/
noncomputable def coarseScalarGeomEmbedding [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) (i : Fin N₀) : ℝ :=
  ∫ x, coarseZeroForm W φ0 i x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))

theorem coarseScalarGeomEmbedding_def [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) :
    coarseScalarGeomEmbedding W φ0 =
      fun i ↦ ∫ x, coarseZeroForm W φ0 i x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by rfl

@[simp, grind =]
theorem coarseScalarGeomEmbedding_apply [Fintype Cell]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) (i : Fin N₀) :
    coarseScalarGeomEmbedding W φ0 i =
      ∫ x, coarseZeroForm W φ0 i x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Explicit fine-cell expansion of the coarse $P_0$ scalar geometric embedding:
$s_i = \sum_{a \in \mathcal{C}_h} W_{i,a} \int_\Omega \phi_a^{P_0}(x)\,dx$. -/
theorem coarseScalarGeomEmbedding_eq_sum [Fintype Cell]
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (W : Matrix (Fin N₀) Cell ℝ) (φ0 : Cell → DomainL2 Ω) (i : Fin N₀) :
    coarseScalarGeomEmbedding W φ0 i =
      ∑ a : Cell, W i a * ∫ x, φ0 a x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [coarseScalarGeomEmbedding_apply, coarseZeroForm_apply,
    integral_lp_finset_sum_smul Finset.univ (fun a ↦ W i a) φ0]
  simp only [smul_eq_mul]

/-- Nonnegativity of the coarse $P_0$ scalar geometric embedding when `W` is a PoU weight matrix
and each fine scalar basis element has nonnegative integral. -/
theorem coarseScalarGeomEmbedding_nonneg [Fintype Cell]
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {W : Matrix (Fin N₀) Cell ℝ} (hW : IsPoUWeightMatrix W) {φ0 : Cell → DomainL2 Ω}
    (hφ : ∀ a : Cell, 0 ≤ ∫ x, φ0 a x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (i : Fin N₀) :
    0 ≤ coarseScalarGeomEmbedding W φ0 i := by
  rw [coarseScalarGeomEmbedding_eq_sum]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hW.nonneg i a) (hφ a)

/-- Strict positivity of the coarse $P_0$ scalar geometric embedding when at least one fine cell
`a` carries positive PoU weight `0 < W i a` and positive cell integral. -/
theorem coarseScalarGeomEmbedding_pos [Fintype Cell]
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {W : Matrix (Fin N₀) Cell ℝ} (hW : IsPoUWeightMatrix W) {φ0 : Cell → DomainL2 Ω}
    (hφ : ∀ b : Cell, 0 ≤ ∫ x, φ0 b x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {i : Fin N₀} {a : Cell} (hWa : 0 < W i a)
    (hφa : 0 < ∫ x, φ0 a x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    0 < coarseScalarGeomEmbedding W φ0 i := by
  rw [coarseScalarGeomEmbedding_eq_sum]
  exact lt_of_lt_of_le (mul_pos hWa hφa)
    (Finset.single_le_sum (fun b _ ↦ mul_nonneg (hW.nonneg i b) (hφ b)) (Finset.mem_univ a))

/-- Partition-of-unity total-measure conservation for the coarse $P_0$ geometric embeddings:
$\sum_{i=1}^{N_0} s_i = \sum_{a \in \mathcal{C}_h} \int_\Omega \phi_a^{P_0}(x)\,dx$. -/
theorem sum_coarseScalarGeomEmbedding [Fintype Cell]
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {W : Matrix (Fin N₀) Cell ℝ} (hW : IsPoUWeightMatrix W) (φ0 : Cell → DomainL2 Ω) :
    ∑ i : Fin N₀, coarseScalarGeomEmbedding W φ0 i =
      ∑ a : Cell, ∫ x, φ0 a x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  simp_rw [coarseScalarGeomEmbedding_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_mul, hW.col_sum_eq_one a, one_mul]

/-- Coarse $\mathrm{RT}_0$ vector geometric embedding
$\mathbf{s}_\alpha = \int_\Omega \psi_\alpha^1(x)\,dx \in \mathbb{R}^d$ associated with the
$\alpha$-th coarse flux degree of freedom. -/
noncomputable def coarseFluxGeomEmbedding [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (α : CoarseEdgeIdx N₀ r) : EuclideanSpace ℝ (Fin d) :=
  ∫ x, HDiv.field (coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α) x
    ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))

theorem coarseFluxGeomEmbedding_def [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω) :
    coarseFluxGeomEmbedding W cellL cellR bdryGroup bdryCell φInt φBdry =
      fun α ↦ ∫ x, HDiv.field (coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α) x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by rfl

@[simp, grind =]
theorem coarseFluxGeomEmbedding_apply [Fintype IntEdge] [Fintype BdryEdge]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (α : CoarseEdgeIdx N₀ r) :
    coarseFluxGeomEmbedding W cellL cellR bdryGroup bdryCell φInt φBdry α =
      ∫ x, HDiv.field (coarseOneForm W cellL cellR bdryGroup bdryCell φInt φBdry α) x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Exact fine-basis integral expansion of the coarse $\mathrm{RT}_0$ geometric embedding on a
boundary coarse 1-form $\alpha = \mathrm{inr}(i, \gamma)$:
$\mathbf{s}_{i,\gamma} = \sum_{e \in \mathcal{E}_\gamma} W_{i, K(e)} \int_\Omega \varphi_e(x)\,dx$.
-/
theorem coarseFluxGeomEmbedding_inr [Fintype IntEdge] [Fintype BdryEdge]
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (i : Fin N₀) (γ : Fin r) :
    coarseFluxGeomEmbedding W cellL cellR bdryGroup bdryCell φInt φBdry (Sum.inr (i, γ)) =
      ∑ e ∈ bdryEdgeGroup bdryGroup γ,
        W i (bdryCell e) •
          ∫ x, HDiv.field (φBdry e) x
            ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [coarseFluxGeomEmbedding_apply, coarseOneForm_inr, coarseBoundaryOneForm_apply]
  have hlin :
      HDiv.field (∑ e ∈ bdryEdgeGroup bdryGroup γ, W i (bdryCell e) • φBdry e) =
        ∑ e ∈ bdryEdgeGroup bdryGroup γ, W i (bdryCell e) • HDiv.field (φBdry e) := by
    simp only [map_sum, map_smul]
  rw [hlin]
  exact integral_lp_finset_sum_smul (bdryEdgeGroup bdryGroup γ)
    (fun e ↦ W i (bdryCell e)) (fun e ↦ HDiv.field (φBdry e))

/-- Exact fine-basis integral expansion of the coarse $\mathrm{RT}_0$ geometric embedding on an
interior coarse 1-form $\alpha = \mathrm{inl}(p)$ ($p = (i, j)$ with $i < j$):
$\mathbf{s}_{ij} = \sum_e (W_{i,K_L(e)} W_{j,K_R(e)} - W_{j,K_L(e)} W_{i,K_R(e)})
\int_\Omega \varphi_e(x)\,dx$. -/
theorem coarseFluxGeomEmbedding_inl [Fintype IntEdge] [Fintype BdryEdge]
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (W : Matrix (Fin N₀) Cell ℝ) (cellL cellR : IntEdge → Cell)
    (bdryGroup : BdryEdge → Fin r) (bdryCell : BdryEdge → Cell)
    (φInt : IntEdge → HDiv volume Ω) (φBdry : BdryEdge → HDiv volume Ω)
    (p : CoarseIntIdx N₀) :
    coarseFluxGeomEmbedding W cellL cellR bdryGroup bdryCell φInt φBdry (Sum.inl p) =
      ∑ e : IntEdge,
        (W p.1.1 (cellL e) * W p.1.2 (cellR e) - W p.1.2 (cellL e) * W p.1.1 (cellR e)) •
          ∫ x, HDiv.field (φInt e) x
            ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [coarseFluxGeomEmbedding_apply, coarseOneForm_inl, coarseInteriorOneForm_apply]
  have hlin :
      HDiv.field
        (∑ e : IntEdge,
          (W p.1.1 (cellL e) * W p.1.2 (cellR e) - W p.1.2 (cellL e) * W p.1.1 (cellR e)) •
            φInt e) =
        ∑ e : IntEdge,
          (W p.1.1 (cellL e) * W p.1.2 (cellR e) - W p.1.2 (cellL e) * W p.1.1 (cellR e)) •
            HDiv.field (φInt e) := by
    simp only [map_sum, map_smul]
  rw [hlin]
  exact integral_lp_finset_sum_smul Finset.univ
    (fun e ↦ W p.1.1 (cellL e) * W p.1.2 (cellR e) - W p.1.2 (cellL e) * W p.1.1 (cellR e))
    (fun e ↦ HDiv.field (φInt e))

end CoarseEmbeddings

/-! ### 2. Exact $d$-Simplex Barycenter and Local $\mathrm{RT}_0$ Integrals -/

section SimplexRT0Integrals

/-- Barycenter $\frac{1}{d+1} \sum_{i=0}^d v_i$ of a $d$-simplex `S` in $\mathbb{R}^d$. -/
noncomputable def simplexBarycenter {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : EuclideanSpace ℝ (Fin d) :=
  ((d + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (d + 1), S.points i

theorem simplexBarycenter_def {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexBarycenter S = ((d + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (d + 1), S.points i := by rfl

/-- Centroid $\frac{1}{d} \sum_{i \ne j} v_i$ of the $(d-1)$-dimensional facet of `S` opposite
vertex `j`. -/
noncomputable def oppositeFacetCentroid {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  (d : ℝ)⁻¹ • ∑ i ∈ Finset.univ.erase j, S.points i

theorem oppositeFacetCentroid_def {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j : Fin (d + 1)) :
    oppositeFacetCentroid S j = (d : ℝ)⁻¹ • ∑ i ∈ Finset.univ.erase j, S.points i := by rfl

/-- Every Euclidean $d$-simplex `S` has strictly positive Lebesgue measure
`0 < volume.real S.closedSimplex`. -/
theorem volume_real_closedSimplex_pos {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < volume.real S.closedSimplex := by
  have hpos : 0 < volume S.closedSimplex :=
    (S.isOpen_openSimplex.measure_pos volume S.openSimplex_nonempty).trans_le
      (measure_mono S.openSimplex_subset_closedSimplex)
  exact ENNReal.toReal_pos hpos.ne' S.isCompact_closedSimplex.measure_lt_top.ne

private lemma coordBarycentric_simplexMapAmbient_perm {d : ℕ} (σ : Equiv.Perm (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1)) :
    Affine.Simplex.coordBarycentric (TauCeti.simplexMapAmbient σ x) r =
      Affine.Simplex.coordBarycentric x (σ.symm r) := by
  have hsucc : ∀ j : Fin d,
      Affine.Simplex.coordBarycentric (TauCeti.simplexMapAmbient σ x) j.succ =
        Affine.Simplex.coordBarycentric x (σ.symm j.succ) := fun j ↦ by
    rw [Affine.Simplex.coordBarycentric_succ,
      TauCeti.simplexMapAmbient_apply_of_injective σ.injective x (σ.apply_symm_apply j.succ)]
    cases m : σ.symm j.succ using Fin.cases <;> simp
  cases r using Fin.cases with
  | zero =>
    have hsum1 := Affine.Simplex.sum_coordBarycentric (TauCeti.simplexMapAmbient σ x)
    have hsum2 : ∑ r : Fin (d + 1), Affine.Simplex.coordBarycentric x (σ.symm r) = 1 := by
      rw [Equiv.sum_comp σ.symm, Affine.Simplex.sum_coordBarycentric]
    rw [Fin.sum_univ_succ] at hsum1 hsum2
    simp_rw [hsucc] at hsum1
    linarith
  | succ j => exact hsucc j

private lemma continuous_sum_finset {X α : Type*} [TopologicalSpace X]
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))

private lemma continuous_coordBarycentric {d : ℕ} (i : Fin (d + 1)) :
    Continuous (fun α : EuclideanSpace ℝ (Fin d) ↦ Affine.Simplex.coordBarycentric α i) := by
  cases i using Fin.cases with
  | zero =>
    change Continuous (fun α : EuclideanSpace ℝ (Fin d) ↦ 1 - ∑ k : Fin d, α k)
    exact continuous_const.sub
      (continuous_sum_finset Finset.univ fun k _ ↦ PiLp.continuous_apply 2 _ k)
  | succ j =>
    exact PiLp.continuous_apply 2 _ j

private lemma setIntegral_fullSimplex_coordBarycentric_eq_zero {d : ℕ} (i : Fin (d + 1)) :
    ∫ α in TauCeti.fullSimplex d, Affine.Simplex.coordBarycentric α i =
      ∫ α in TauCeti.fullSimplex d, Affine.Simplex.coordBarycentric α 0 := by
  set σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 i
  set A := TauCeti.simplexMapAmbient σ
  have hinv : ∀ x : EuclideanSpace ℝ (Fin d), A (A x) = x := fun x ↦ by
    refine Affine.Simplex.coordBarycentric_injective d (funext fun r ↦ ?_)
    rw [coordBarycentric_simplexMapAmbient_perm, coordBarycentric_simplexMapAmbient_perm]
    simp [σ]
  have hinj : Function.Injective A := Function.LeftInverse.injective hinv
  have hA_eq : ∀ x : EuclideanSpace ℝ (Fin d), A x = A 0 + A.contLinear x := fun x ↦ by
    simpa [vadd_eq_add, add_comm] using A.map_vadd 0 x
  have hderiv : ∀ x : EuclideanSpace ℝ (Fin d), HasFDerivAt A A.contLinear x := fun x ↦ by
    rw [show (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun y ↦ A 0 + A.contLinear y from funext hA_eq]
    simpa using (A.contLinear.hasFDerivAt (x := x)).const_add (A 0)
  have hL_mul : A.contLinear.toLinearMap * A.contLinear.toLinearMap = 1 :=
    LinearMap.ext fun v ↦ by
      have h0 : A 0 + A.contLinear (A 0) = 0 := by
        have h := hinv 0
        rwa [hA_eq 0, A.contLinear.map_zero, add_zero, hA_eq (A 0)] at h
      have hv : A 0 + (A.contLinear (A 0) + A.contLinear (A.contLinear v)) = v := by
        have h := hinv v
        rwa [hA_eq v, hA_eq (A 0 + A.contLinear v), A.contLinear.map_add] at h
      have hsub := congrArg₂ (· - ·) hv h0
      simpa [add_assoc] using hsub
  have habs_det : |A.contLinear.det| = 1 := by
    have hmul : LinearMap.det A.contLinear.toLinearMap *
        LinearMap.det A.contLinear.toLinearMap = 1 := by
      rw [← LinearMap.det.map_mul, hL_mul, map_one]
    have hsq : |A.contLinear.det| ^ 2 = 1 := by
      change |LinearMap.det A.contLinear.toLinearMap| ^ 2 = 1
      rw [sq_abs, sq, hmul]
    nlinarith [abs_nonneg A.contLinear.det]
  conv_lhs => rw [← TauCeti.image_simplexMapAmbient_perm σ]
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
    (TauCeti.measurableSet_fullSimplex d) (fun x _ ↦ (hderiv x).hasFDerivWithinAt) hinj.injOn]
  refine setIntegral_congr_fun (TauCeti.measurableSet_fullSimplex d) fun α _ ↦ ?_
  rw [habs_det, one_smul, coordBarycentric_simplexMapAmbient_perm]
  simp [σ]

private lemma setIntegral_fullSimplex_coordBarycentric {d : ℕ} (i : Fin (d + 1)) :
    ∫ α in TauCeti.fullSimplex d, Affine.Simplex.coordBarycentric α i =
      ((d + 1 : ℕ) : ℝ)⁻¹ * volume.real (TauCeti.fullSimplex d) := by
  have hsum :
      ∑ j : Fin (d + 1), (∫ α in TauCeti.fullSimplex d, Affine.Simplex.coordBarycentric α j) =
        volume.real (TauCeti.fullSimplex d) := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦
      (continuous_coordBarycentric j).continuousOn.integrableOn_compact
        (TauCeti.isCompact_fullSimplex d)]
    simp_rw [Affine.Simplex.sum_coordBarycentric, setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [setIntegral_fullSimplex_coordBarycentric_eq_zero] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [setIntegral_fullSimplex_coordBarycentric_eq_zero, ← hsum,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))]

/-- Exact barycenter integral over any Euclidean $d$-simplex `S`:
$\int_{S} x\,dx = |S| \cdot \mathrm{simplexBarycenter}(S)$. -/
theorem setIntegral_closedSimplex_id {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∫ x in S.closedSimplex, x = volume.real S.closedSimplex • simplexBarycenter S := by
  have hvol :
      volume.real S.closedSimplex =
        |S.coordLinear.toContinuousLinearMap.det| * volume.real (TauCeti.fullSimplex d) := by
    have h1 : (∫ _ in S.closedSimplex, (1 : ℝ)) = volume.real S.closedSimplex := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [← h1, ← S.image_coordMap_fullSimplex,
      MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
        (TauCeti.measurableSet_fullSimplex d)
        (fun α _ ↦ (S.hasFDerivAt_coordMap α).hasFDerivWithinAt)
        S.coordMap_injective.injOn]
    simp [smul_eq_mul, mul_comm]
  conv_lhs =>
    rw [← S.image_coordMap_fullSimplex,
      MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
        (TauCeti.measurableSet_fullSimplex d)
        (fun α _ ↦ (S.hasFDerivAt_coordMap α).hasFDerivWithinAt)
        S.coordMap_injective.injOn]
  simp_rw [S.coordMap_eq_sum_coordBarycentric, Finset.smul_sum]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
      IntegrableOn
        (fun α ↦ |S.coordLinear.toContinuousLinearMap.det| •
          Affine.Simplex.coordBarycentric α i • S.points i)
        (TauCeti.fullSimplex d) volume := fun i _ ↦ by
    have hc : Continuous (fun α : EuclideanSpace ℝ (Fin d) ↦
        |S.coordLinear.toContinuousLinearMap.det| •
          Affine.Simplex.coordBarycentric α i • S.points i) := by
      have hcb := continuous_coordBarycentric (d := d) i
      fun_prop
    exact hc.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex d)
  rw [integral_finsetSum Finset.univ hint]
  simp_rw [integral_smul, integral_smul_const, setIntegral_fullSimplex_coordBarycentric]
  rw [← Finset.smul_sum, ← Finset.smul_sum, hvol, simplexBarycenter_def, smul_smul, smul_smul]
  congr 1
  ring

/-- Shifted moment integral over `S.closedSimplex`:
$\int_S (x - v_j)\,dx = |S| \cdot (\mathrm{simplexBarycenter}(S) - v_j)$. -/
theorem setIntegral_closedSimplex_sub_point {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j : Fin (d + 1)) :
    ∫ x in S.closedSimplex, (x - S.points j) =
      volume.real S.closedSimplex • (simplexBarycenter S - S.points j) := by
  rw [integral_sub
      (continuous_id'.continuousOn.integrableOn_compact S.isCompact_closedSimplex)
      (continuous_const.continuousOn.integrableOn_compact S.isCompact_closedSimplex),
    setIntegral_closedSimplex_id, setIntegral_const, smul_sub]

private lemma simplexBarycenter_sub_point_eq {d : ℕ} [NeZero d]
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j : Fin (d + 1)) :
    simplexBarycenter S - S.points j =
      ((d : ℝ) * ((d + 1 : ℕ) : ℝ)⁻¹) • (oppositeFacetCentroid S j - S.points j) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  have herase : ∑ i : Fin (d + 1), S.points i =
      S.points j + (d : ℝ) • oppositeFacetCentroid S j := by
    rw [← Finset.add_sum_erase Finset.univ S.points (Finset.mem_univ j), oppositeFacetCentroid_def,
      smul_inv_smul₀ hd]
  rw [simplexBarycenter_def, herase, smul_add, smul_smul, mul_comm ((d + 1 : ℕ) : ℝ)⁻¹]
  ext k
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp [hd1]
  ring

/-- Unit-flux local $\mathrm{RT}_0$ vector field on `S` opposite vertex `j`:
$\varphi_{S,j}^{\mathrm{RT}_0}(x) = \frac{1}{d |S|}(x - v_j)$ on `S.closedSimplex` and $0$
outside. -/
noncomputable def localSimplexRT0 {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  @ite _ (x ∈ S.closedSimplex) (Classical.propDecidable _)
    (((d : ℝ) * volume.real S.closedSimplex)⁻¹ • (x - S.points j)) 0

theorem localSimplexRT0_def {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j : Fin (d + 1)) :
    localSimplexRT0 S j = fun x ↦
      @ite _ (x ∈ S.closedSimplex) (Classical.propDecidable _)
        (((d : ℝ) * volume.real S.closedSimplex)⁻¹ • (x - S.points j)) 0 := by rfl

@[simp, grind =]
theorem localSimplexRT0_apply {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    localSimplexRT0 S j x =
      @ite _ (x ∈ S.closedSimplex) (Classical.propDecidable _)
        (((d : ℝ) * volume.real S.closedSimplex)⁻¹ • (x - S.points j)) 0 := by rfl

private lemma integrable_localSimplexRT0 {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j : Fin (d + 1)) :
    Integrable (localSimplexRT0 S j) volume := by
  have heq : localSimplexRT0 S j = S.closedSimplex.indicator
      (fun x ↦ ((d : ℝ) * volume.real S.closedSimplex)⁻¹ • (x - S.points j)) := by
    ext x
    by_cases hx : x ∈ S.closedSimplex <;> simp [localSimplexRT0_apply, hx]
  rw [heq, integrable_indicator_iff S.isClosed_closedSimplex.measurableSet]
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((d : ℝ) * volume.real S.closedSimplex)⁻¹ • (x - S.points j)) := by fun_prop
  exact hc.continuousOn.integrableOn_compact S.isCompact_closedSimplex

/-- Exact integral of the unit-flux local $\mathrm{RT}_0$ vector field over `S.closedSimplex`:
$\int_S \varphi_{S,j}^{\mathrm{RT}_0}(x)\,dx = \frac{1}{d+1}(b_{F_j} - v_j)$. -/
theorem setIntegral_localSimplexRT0 {d : ℕ} [NeZero d]
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j : Fin (d + 1)) :
    ∫ x in S.closedSimplex, localSimplexRT0 S j x =
      ((d + 1 : ℕ) : ℝ)⁻¹ • (oppositeFacetCentroid S j - S.points j) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hvol : volume.real S.closedSimplex ≠ 0 := (volume_real_closedSimplex_pos S).ne'
  have hcongr :
      ∫ x in S.closedSimplex, localSimplexRT0 S j x =
        ∫ x in S.closedSimplex,
          ((d : ℝ) * volume.real S.closedSimplex)⁻¹ • (x - S.points j) :=
    setIntegral_congr_fun S.isClosed_closedSimplex.measurableSet fun x hx ↦ by
      simp [localSimplexRT0_apply, hx]
  rw [hcongr, integral_smul, setIntegral_closedSimplex_sub_point, simplexBarycenter_sub_point_eq,
    smul_smul, smul_smul]
  congr 1
  field_simp [hd, hvol]

/-- Two-simplex interior-edge $\mathrm{RT}_0$ basis function supported on
`S_L.closedSimplex ∪ S_R.closedSimplex`, orienting unit flux from `S_L` (opposite `j_L`) into
`S_R` (opposite `j_R`). -/
noncomputable def interiorEdgeSimplexRT0 {d : ℕ}
    (S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j_L j_R : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  @ite _ (x ∈ S_L.closedSimplex) (Classical.propDecidable _) (localSimplexRT0 S_L j_L x)
    (@ite _ (x ∈ S_R.closedSimplex) (Classical.propDecidable _) (-localSimplexRT0 S_R j_R x) 0)

theorem interiorEdgeSimplexRT0_def {d : ℕ}
    (S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j_L j_R : Fin (d + 1)) :
    interiorEdgeSimplexRT0 S_L S_R j_L j_R = fun x ↦
      @ite _ (x ∈ S_L.closedSimplex) (Classical.propDecidable _) (localSimplexRT0 S_L j_L x)
        (@ite _ (x ∈ S_R.closedSimplex) (Classical.propDecidable _)
          (-localSimplexRT0 S_R j_R x) 0) := by rfl

@[simp, grind =]
theorem interiorEdgeSimplexRT0_apply {d : ℕ}
    (S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j_L j_R : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    interiorEdgeSimplexRT0 S_L S_R j_L j_R x =
      @ite _ (x ∈ S_L.closedSimplex) (Classical.propDecidable _) (localSimplexRT0 S_L j_L x)
        (@ite _ (x ∈ S_R.closedSimplex) (Classical.propDecidable _)
          (-localSimplexRT0 S_R j_R x) 0) := by rfl

/-- On `S_L.openSimplex`, `interiorEdgeSimplexRT0` agrees with `localSimplexRT0 S_L j_L`. -/
theorem interiorEdgeSimplexRT0_of_mem_openSimplex_left {d : ℕ}
    (S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j_L j_R : Fin (d + 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S_L.openSimplex) :
    interiorEdgeSimplexRT0 S_L S_R j_L j_R x = localSimplexRT0 S_L j_L x := by
  simp [interiorEdgeSimplexRT0_apply, S_L.openSimplex_subset_closedSimplex hx]

/-- On `S_R.openSimplex` (when `S_L.openSimplex` and `S_R.openSimplex` are disjoint),
`interiorEdgeSimplexRT0` agrees with `-localSimplexRT0 S_R j_R`. -/
theorem interiorEdgeSimplexRT0_of_mem_openSimplex_right {d : ℕ}
    {S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hdisj : Disjoint S_L.openSimplex S_R.openSimplex) (j_L j_R : Fin (d + 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S_R.openSimplex) :
    interiorEdgeSimplexRT0 S_L S_R j_L j_R x = -localSimplexRT0 S_R j_R x := by
  have hxL : x ∉ S_L.closedSimplex := by
    rw [← S_L.closure_openSimplex]
    exact Set.disjoint_right.mp (hdisj.closure_left S_R.isOpen_openSimplex) hx
  simp [interiorEdgeSimplexRT0_apply, hxL, S_R.openSimplex_subset_closedSimplex hx]

/-- Outside `S_L.closedSimplex ∪ S_R.closedSimplex`, `interiorEdgeSimplexRT0` vanishes. -/
theorem interiorEdgeSimplexRT0_of_notMem_union {d : ℕ}
    (S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j_L j_R : Fin (d + 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ S_L.closedSimplex ∪ S_R.closedSimplex) :
    interiorEdgeSimplexRT0 S_L S_R j_L j_R x = 0 := by
  have hxL : x ∉ S_L.closedSimplex := fun h ↦ hx (Or.inl h)
  have hxR : x ∉ S_R.closedSimplex := fun h ↦ hx (Or.inr h)
  simp [interiorEdgeSimplexRT0_apply, hxL, hxR]

/-- Two Euclidean $d$-simplices with disjoint open interiors have Lebesgue-null intersection
`volume (S_L.closedSimplex ∩ S_R.closedSimplex) = 0`. -/
theorem volume_closedSimplex_inter_eq_zero {d : ℕ}
    {S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hdisj : Disjoint S_L.openSimplex S_R.openSimplex) :
    volume (S_L.closedSimplex ∩ S_R.closedSimplex) = 0 := by
  refine measure_mono_null (fun x ⟨hxL, hxR⟩ ↦ ?_)
    (S_R.convex_closedSimplex.addHaar_frontier volume)
  rw [S_R.isClosed_closedSimplex.frontier_eq, ← S_R.openSimplex_def]
  refine ⟨hxR, fun hxRo ↦ ?_⟩
  rw [← S_L.closure_openSimplex] at hxL
  exact Set.disjoint_left.mp (hdisj.closure_left S_R.isOpen_openSimplex) hxL hxRo

private lemma integrable_interiorEdgeSimplexRT0 {d : ℕ}
    (S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j_L j_R : Fin (d + 1)) :
    Integrable (interiorEdgeSimplexRT0 S_L S_R j_L j_R) volume := by
  have heq : interiorEdgeSimplexRT0 S_L S_R j_L j_R =
      S_L.closedSimplex.indicator (localSimplexRT0 S_L j_L) +
        S_L.closedSimplexᶜ.indicator
          (S_R.closedSimplex.indicator (-localSimplexRT0 S_R j_R)) := by
    ext x k
    by_cases hxL : x ∈ S_L.closedSimplex
    · simp [interiorEdgeSimplexRT0_apply, hxL]
    · by_cases hxR : x ∈ S_R.closedSimplex <;> simp [interiorEdgeSimplexRT0_apply, hxL, hxR]
  rw [heq]
  have h1 : Integrable (S_L.closedSimplex.indicator (localSimplexRT0 S_L j_L)) volume :=
    (integrable_localSimplexRT0 S_L j_L).indicator S_L.isClosed_closedSimplex.measurableSet
  have h2 : Integrable (S_L.closedSimplexᶜ.indicator
      (S_R.closedSimplex.indicator (-localSimplexRT0 S_R j_R))) volume :=
    ((integrable_localSimplexRT0 S_R j_R).neg.indicator
      S_R.isClosed_closedSimplex.measurableSet).indicator
      (MeasurableSet.compl S_L.isClosed_closedSimplex.measurableSet)
  exact h1.add h2

/-- **Exact Two-Simplex Interior-Edge $\mathrm{RT}_0$ Integral Identity**: for adjacent
$d$-simplices `S_L, S_R` with disjoint interiors sharing a common facet centroid opposite
`j_L` and `j_R`, $\int_{S_L \cup S_R} \varphi_e^{\mathrm{RT}_0}(x)\,dx = \frac{1}{d+1}(v_R - v_L)$.
-/
theorem setIntegral_interiorEdgeSimplexRT0 {d : ℕ} [NeZero d]
    {S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hdisj : Disjoint S_L.openSimplex S_R.openSimplex) {j_L j_R : Fin (d + 1)}
    (hcent : oppositeFacetCentroid S_L j_L = oppositeFacetCentroid S_R j_R) :
    ∫ x in S_L.closedSimplex ∪ S_R.closedSimplex, interiorEdgeSimplexRT0 S_L S_R j_L j_R x =
      ((d + 1 : ℕ) : ℝ)⁻¹ • (S_R.points j_R - S_L.points j_L) := by
  have hae : AEDisjoint volume S_L.closedSimplex S_R.closedSimplex :=
    volume_closedSimplex_inter_eq_zero hdisj
  have hint := integrable_interiorEdgeSimplexRT0 S_L S_R j_L j_R
  have hmR : MeasurableSet S_R.closedSimplex := S_R.isClosed_closedSimplex.measurableSet
  rw [setIntegral_union₀ hae hmR.nullMeasurableSet hint.integrableOn hint.integrableOn]
  have hL :
      ∫ x in S_L.closedSimplex, interiorEdgeSimplexRT0 S_L S_R j_L j_R x =
        ∫ x in S_L.closedSimplex, localSimplexRT0 S_L j_L x :=
    setIntegral_congr_fun S_L.isClosed_closedSimplex.measurableSet fun x hx ↦ by
      simp [interiorEdgeSimplexRT0_apply, hx]
  have hR_ae :
      ∀ᵐ x ∂volume.restrict S_R.closedSimplex,
        interiorEdgeSimplexRT0 S_L S_R j_L j_R x = -localSimplexRT0 S_R j_R x := by
    rw [ae_restrict_iff' hmR]
    have hnull : ∀ᵐ x ∂volume, x ∉ S_L.closedSimplex ∩ S_R.closedSimplex := by
      rw [ae_iff]
      have hset : {x | ¬x ∉ S_L.closedSimplex ∩ S_R.closedSimplex} =
          S_L.closedSimplex ∩ S_R.closedSimplex := by ext x; simp
      rw [hset]
      exact hae
    filter_upwards [hnull] with x hxnot hxR
    have hxL : x ∉ S_L.closedSimplex := fun hxL ↦ hxnot ⟨hxL, hxR⟩
    simp [interiorEdgeSimplexRT0_apply, hxL, hxR]
  rw [hL, integral_congr_ae hR_ae, integral_neg, setIntegral_localSimplexRT0,
    setIntegral_localSimplexRT0, hcent, ← sub_eq_add_neg, ← smul_sub, sub_sub_sub_cancel_left]

end SimplexRT0Integrals

/-! ### 3. Normal Projection, Collinearity Criterion, and Planar Mesh Instantiations -/

section CollinearityAndCounterexample

private abbrev v2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

/-- Scalar geometric factor $c_e = \frac{\langle v_R - v_L, \hat{n}_e \rangle}{(d + 1) |e|}$
measuring the normal displacement between opposite vertices normalized by facet measure `measE`. -/
noncomputable def interiorEdgeGeomCoeff {d : ℕ}
    (S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j_L j_R : Fin (d + 1))
    (n_e : EuclideanSpace ℝ (Fin d)) (measE : ℝ) : ℝ :=
  ⟪S_R.points j_R - S_L.points j_L, n_e⟫_ℝ / (((d + 1 : ℕ) : ℝ) * measE)

theorem interiorEdgeGeomCoeff_def {d : ℕ}
    (S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (j_L j_R : Fin (d + 1))
    (n_e : EuclideanSpace ℝ (Fin d)) (measE : ℝ) :
    interiorEdgeGeomCoeff S_L S_R j_L j_R n_e measE =
      ⟪S_R.points j_R - S_L.points j_L, n_e⟫_ℝ / (((d + 1 : ℕ) : ℝ) * measE) := by rfl

/-- **Unconditional Normal-Component Identity**: on any conformal interior facet of positive
measure `measE`, the normal projection of $\int_{S_L \cup S_R} \varphi_e^{\mathrm{RT}_0}$ equals
$c_e |e|$. -/
theorem inner_setIntegral_interiorEdgeSimplexRT0 {d : ℕ} [NeZero d]
    {S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hdisj : Disjoint S_L.openSimplex S_R.openSimplex) {j_L j_R : Fin (d + 1)}
    (hcent : oppositeFacetCentroid S_L j_L = oppositeFacetCentroid S_R j_R)
    (n_e : EuclideanSpace ℝ (Fin d)) {measE : ℝ} (hmeas : 0 < measE) :
    ⟪∫ x in S_L.closedSimplex ∪ S_R.closedSimplex, interiorEdgeSimplexRT0 S_L S_R j_L j_R x,
      n_e⟫_ℝ =
      interiorEdgeGeomCoeff S_L S_R j_L j_R n_e measE * measE := by
  have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  rw [setIntegral_interiorEdgeSimplexRT0 hdisj hcent, real_inner_smul_left,
    interiorEdgeGeomCoeff_def]
  field_simp [hd1, hmeas.ne']

/-- **Exact Collinearity Characterization**: for a unit facet normal `n_e` (`‖n_e‖ = 1`) and
positive facet measure `0 < measE`, the full vector identity
$\int_{S_L \cup S_R} \varphi_e^{\mathrm{RT}_0}(x)\,dx = (c_e |e|) \hat{n}_e$ holds if and only if
the opposite-vertex displacement $v_R - v_L$ is collinear with $\hat{n}_e$. -/
theorem setIntegral_interiorEdgeSimplexRT0_eq_smul_iff {d : ℕ} [NeZero d]
    {S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hdisj : Disjoint S_L.openSimplex S_R.openSimplex) {j_L j_R : Fin (d + 1)}
    (hcent : oppositeFacetCentroid S_L j_L = oppositeFacetCentroid S_R j_R)
    {n_e : EuclideanSpace ℝ (Fin d)} (hn : ‖n_e‖ = 1) {measE : ℝ} (hmeas : 0 < measE) :
    (∫ x in S_L.closedSimplex ∪ S_R.closedSimplex, interiorEdgeSimplexRT0 S_L S_R j_L j_R x =
        (interiorEdgeGeomCoeff S_L S_R j_L j_R n_e measE * measE) • n_e) ↔
      ∃ α : ℝ, S_R.points j_R - S_L.points j_L = α • n_e := by
  have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  rw [setIntegral_interiorEdgeSimplexRT0 hdisj hcent]
  constructor
  · intro heq
    refine ⟨((d + 1 : ℕ) : ℝ) * (interiorEdgeGeomCoeff S_L S_R j_L j_R n_e measE * measE), ?_⟩
    have hsmul := congrArg (((d + 1 : ℕ) : ℝ) • ·) heq
    rwa [smul_inv_smul₀ hd1, smul_smul] at hsmul
  · rintro ⟨α, hα⟩
    rw [interiorEdgeGeomCoeff_def, hα, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
      one_pow, mul_one, smul_smul]
    congr 1
    field_simp [hd1, hmeas.ne']

/-- **Symmetric-Pair Vector Identity**: when $v_R - v_L$ is a scalar multiple of the unit normal
$\hat{n}_e$, $\int_{S_L \cup S_R} \varphi_e^{\mathrm{RT}_0}(x)\,dx = (c_e |e|) \hat{n}_e$. -/
theorem setIntegral_interiorEdgeSimplexRT0_eq_smul_of_collinear {d : ℕ} [NeZero d]
    {S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hdisj : Disjoint S_L.openSimplex S_R.openSimplex) {j_L j_R : Fin (d + 1)}
    (hcent : oppositeFacetCentroid S_L j_L = oppositeFacetCentroid S_R j_R)
    {n_e : EuclideanSpace ℝ (Fin d)} (hn : ‖n_e‖ = 1) {measE : ℝ} (hmeas : 0 < measE)
    (hcol : ∃ α : ℝ, S_R.points j_R - S_L.points j_L = α • n_e) :
    ∫ x in S_L.closedSimplex ∪ S_R.closedSimplex, interiorEdgeSimplexRT0 S_L S_R j_L j_R x =
      (interiorEdgeGeomCoeff S_L S_R j_L j_R n_e measE * measE) • n_e :=
  (setIntegral_interiorEdgeSimplexRT0_eq_smul_iff hdisj hcent hn hmeas).mpr hcol

/-- **Unconditional One-Dimensional Vector Identity**: in dimension $d = 1$, every adjacent
interval pair satisfies $\int_{S_L \cup S_R} \varphi_e^{\mathrm{RT}_0}(x)\,dx =
(c_e |e|) \hat{n}_e$ unconditionally. -/
theorem setIntegral_interiorEdgeSimplexRT0_dim_one
    {S_L S_R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1}
    (hdisj : Disjoint S_L.openSimplex S_R.openSimplex) {j_L j_R : Fin 2}
    (hcent : oppositeFacetCentroid S_L j_L = oppositeFacetCentroid S_R j_R)
    {n_e : EuclideanSpace ℝ (Fin 1)} (hn : ‖n_e‖ = 1) {measE : ℝ} (hmeas : 0 < measE) :
    ∫ x in S_L.closedSimplex ∪ S_R.closedSimplex, interiorEdgeSimplexRT0 S_L S_R j_L j_R x =
      (interiorEdgeGeomCoeff S_L S_R j_L j_R n_e measE * measE) • n_e := by
  refine setIntegral_interiorEdgeSimplexRT0_eq_smul_of_collinear hdisj hcent hn hmeas ?_
  have hn0 : n_e 0 ≠ 0 := by
    intro h0
    have hnorm : ‖n_e‖ = 0 := norm_eq_zero.mpr (by ext i; fin_cases i; exact h0)
    linarith
  refine ⟨(S_R.points j_R 0 - S_L.points j_L 0) / n_e 0, ?_⟩
  ext i
  fin_cases i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  exact (div_mul_cancel₀ _ hn0).symm

/-- **Positive Planar Instantiation on `SimplexSpline.stdSquareTriangulation`**: on the reflection-
symmetric unit-square triangulation split along $[(0, 0), (1, 1)]$, the interior-edge
$\mathrm{RT}_0$ integral equals $(c_e |e|) \hat{n}_e$ with $c_e = 1 / 3$. -/
theorem setIntegral_interiorEdgeSimplexRT0_stdSquareTriangulation :
    let T₀ := SimplexSpline.stdSquareTriangulation 0
    let T₁ := SimplexSpline.stdSquareTriangulation 1
    let n_e := oppositeUnitOutwardNormal T₀ 1
    let measE := oppositeEdgeLength T₀ 1
    ∫ x in T₀.closedSimplex ∪ T₁.closedSimplex, interiorEdgeSimplexRT0 T₀ T₁ 1 2 x =
      (interiorEdgeGeomCoeff T₀ T₁ 1 2 n_e measE * measE) • n_e ∧
      interiorEdgeGeomCoeff T₀ T₁ 1 2 n_e measE = 1 / 3 := by
  dsimp only
  set T₀ := SimplexSpline.stdSquareTriangulation 0
  set T₁ := SimplexSpline.stdSquareTriangulation 1
  have hT₀ : ∀ i : Fin 3, T₀.points i = (![v2 0 0, v2 1 0, v2 1 1] : Fin 3 → _) i := fun _ ↦ rfl
  have hT₁ : ∀ i : Fin 3, T₁.points i = (![v2 0 0, v2 1 1, v2 0 1] : Fin 3 → _) i := fun _ ↦ rfl
  have hdisj : Disjoint T₀.openSimplex T₁.openSimplex :=
    SimplexSpline.openSimplex_disjoint_of_ne
      SimplexSpline.isConformalTriangulation_stdSquareTriangulation (by decide : (0 : Fin 2) ≠ 1)
  have hcent : oppositeFacetCentroid T₀ 1 = oppositeFacetCentroid T₁ 2 := by
    ext k
    have h1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have h2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    fin_cases k <;> simp [oppositeFacetCentroid_def, h1, h2, hT₀, hT₁, v2]
  have hpos_det : T₀.IsPositivelyOriented := by
    rw [Affine.Simplex.isPositivelyOriented_iff, orientationDet_planarTriangle_eq]
    simp [hT₀, v2]
  have hn_vec : oppositeOutwardNormalVec T₀ 1 = v2 (-1) 1 := by
    rw [oppositeOutwardNormalVec_eq_curl2D_of_isPositivelyOriented hpos_det]
    ext k
    fin_cases k <;>
      simp [hT₀, v2, show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl]
  have hsub : T₁.points 2 - T₀.points 1 = oppositeOutwardNormalVec T₀ 1 := by
    rw [hn_vec]
    ext k
    fin_cases k <;> simp [hT₀, hT₁, v2]
  have hcol : ∃ α : ℝ, T₁.points 2 - T₀.points 1 = α • oppositeUnitOutwardNormal T₀ 1 :=
    ⟨oppositeEdgeLength T₀ 1, by rw [hsub, oppositeEdgeLength_smul_oppositeUnitOutwardNormal]⟩
  refine ⟨setIntegral_interiorEdgeSimplexRT0_eq_smul_of_collinear hdisj hcent
    (norm_oppositeUnitOutwardNormal T₀ 1) (oppositeEdgeLength_pos T₀ 1) hcol, ?_⟩
  rw [interiorEdgeGeomCoeff_def, hsub, ← oppositeEdgeLength_smul_oppositeUnitOutwardNormal T₀ 1,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_oppositeUnitOutwardNormal, one_pow,
    mul_one]
  have hlen : oppositeEdgeLength T₀ 1 ≠ 0 := (oppositeEdgeLength_pos T₀ 1).ne'
  field_simp [hlen]
  norm_num

/-- Two-triangle conformal triangulation of the rectangle $[0, 2] \times [0, 1]$ split along the
diagonal $[(0, 0), (2, 1)]$: `T₀ = [(0, 0), (2, 0), (2, 1)]` and
`T₁ = [(0, 0), (2, 1), (0, 1)]`. -/
noncomputable def shearedRectTriangulation : Fin 2 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
  | 0 => Affine.Simplex.ofLinearIndependentSubZero
      ![v2 0 0, v2 2 0, v2 2 1] (SimplexSpline.linearIndependent_sub_zero_fin2 _ (by simp [v2]))
  | 1 => Affine.Simplex.ofLinearIndependentSubZero
      ![v2 0 0, v2 2 1, v2 0 1] (SimplexSpline.linearIndependent_sub_zero_fin2 _ (by simp [v2]))

/-- Unordered interior diagonal edge `s((0, 0), (2, 1))` of `shearedRectTriangulation`. -/
noncomputable def shearedRectDiagEdge : Sym2 (EuclideanSpace ℝ (Fin 2)) :=
  s(v2 0 0, v2 2 1)

theorem shearedRectDiagEdge_def :
    shearedRectDiagEdge = s(WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![2, 1]) := by rfl

/-- `shearedRectTriangulation` is a conformal planar triangulation. -/
theorem isConformalTriangulation_shearedRectTriangulation :
    SimplexSpline.IsConformalTriangulation shearedRectTriangulation := by
  have he0 : shearedRectDiagEdge ∈ SimplexSpline.triEdgeSet (shearedRectTriangulation 0) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]
    right; right
    simp [shearedRectDiagEdge_def, shearedRectTriangulation, v2, Sym2.eq_swap]
  have he1 : shearedRectDiagEdge ∈ SimplexSpline.triEdgeSet (shearedRectTriangulation 1) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]
    left
    simp [shearedRectDiagEdge_def, shearedRectTriangulation, v2]
  have hinter :
      (shearedRectTriangulation 0).closedSimplex ∩ (shearedRectTriangulation 1).closedSimplex =
        segment ℝ (v2 0 0) (v2 2 1) := by
    refine Set.Subset.antisymm (fun z ⟨hz0, hz1⟩ ↦ ?_)
      (Set.subset_inter
        (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he0).2.2.2
        (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he1).2.2.2)
    obtain ⟨α, hα0, hα1, rfl⟩ := (Affine.Simplex.mem_closedSimplex_iff _).mp hz0
    obtain ⟨β, hβ0, _, hβz⟩ := (Affine.Simplex.mem_closedSimplex_iff _).mp hz1
    have hx := congrFun (congrArg WithLp.ofLp hβz) 0
    have hy := congrFun (congrArg WithLp.ofLp hβz) 1
    rw [Fin.sum_univ_three] at hα1
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hx hy
    simp only [shearedRectTriangulation, v2, Affine.Simplex.ofLinearIndependentSubZero_points,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_add,
      add_zero] at hx hy
    rw [segment_eq_image]
    refine ⟨α 2, ⟨hα0 2, by linarith [hα0 0, hα0 1]⟩, ?_⟩
    ext k
    fin_cases k <;> simp [v2, Fin.sum_univ_three, shearedRectTriangulation]
    linarith [hα0 1, hβ0 2]
  intro t₁ t₂ hne
  right; right
  rcases (show t₁ = 0 ∨ t₁ = 1 by omega) with rfl | rfl <;>
    rcases (show t₂ = 0 ∨ t₂ = 1 by omega) with rfl | rfl
  exacts [absurd rfl hne, ⟨_, _, he0, he1, hinter⟩,
    ⟨_, _, he1, he0, (Set.inter_comm _ _).trans hinter⟩, absurd rfl hne]

/-- `shearedRectDiagEdge` is the shared interior edge of `shearedRectTriangulation` (opposite
vertex `1` in triangle `0` and opposite vertex `2` in triangle `1`). -/
theorem isInteriorEdge_shearedRectDiagEdge :
    IsInteriorEdge shearedRectTriangulation shearedRectDiagEdge := by
  rw [isInteriorEdge_iff]
  have hset : edgeIncidentTriangles shearedRectTriangulation shearedRectDiagEdge = {0, 1} := by
    ext t
    rw [mem_edgeIncidentTriangles_iff]
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp [SimplexSpline.mem_triEdgeSet_iff, shearedRectDiagEdge_def, shearedRectTriangulation,
        v2, Sym2.eq_swap]
    · simp [SimplexSpline.mem_triEdgeSet_iff, shearedRectDiagEdge_def, shearedRectTriangulation,
        v2]
  rw [hset]
  decide

/-- The shared diagonal edge of `shearedRectTriangulation` (opposite vertex `1` of triangle `0`)
has Euclidean length $\sqrt{5}$. -/
theorem oppositeEdgeLength_shearedRectTriangulation :
    oppositeEdgeLength (shearedRectTriangulation 0) 1 = Real.sqrt 5 := by
  rw [oppositeEdgeLength_def, show (1 + 1 : Fin 3) = 2 from rfl,
    show (1 + 2 : Fin 3) = 0 from rfl, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [shearedRectTriangulation, v2, Affine.Simplex.ofLinearIndependentSubZero_points,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, PiLp.sub_apply,
    Real.norm_eq_abs, sq_abs]
  norm_num

/-- **Planar Conformal Triangulation Counterexample to Vector Normal Collinearity**: on
`shearedRectTriangulation`, the interior-edge $\mathrm{RT}_0$ integral across the shared diagonal
$[(0, 0), (2, 1)]$ has a nonzero tangential component along the edge and is not a scalar multiple
of the shared edge normal `oppositeUnitOutwardNormal (shearedRectTriangulation 0) 1`. -/
theorem not_exists_smul_oppositeUnitOutwardNormal_shearedRectTriangulation :
    ¬ ∃ c_e : ℝ,
      ∫ x in (shearedRectTriangulation 0).closedSimplex ∪
          (shearedRectTriangulation 1).closedSimplex,
        interiorEdgeSimplexRT0 (shearedRectTriangulation 0) (shearedRectTriangulation 1) 1 2 x =
      (c_e * oppositeEdgeLength (shearedRectTriangulation 0) 1) •
        oppositeUnitOutwardNormal (shearedRectTriangulation 0) 1 := by
  rintro ⟨c_e, hc⟩
  set T₀ := shearedRectTriangulation 0
  set T₁ := shearedRectTriangulation 1
  have hdisj : Disjoint T₀.openSimplex T₁.openSimplex :=
    SimplexSpline.openSimplex_disjoint_of_ne
      isConformalTriangulation_shearedRectTriangulation (by decide : (0 : Fin 2) ≠ 1)
  have hcent : oppositeFacetCentroid T₀ 1 = oppositeFacetCentroid T₁ 2 := by
    ext k
    have h1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have h2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    fin_cases k <;> simp [oppositeFacetCentroid_def, h1, h2, T₀, T₁, shearedRectTriangulation, v2]
  rw [setIntegral_interiorEdgeSimplexRT0 hdisj hcent, mul_smul,
    oppositeEdgeLength_smul_oppositeUnitOutwardNormal] at hc
  have hinner := congrArg (fun w ↦ ⟪w, T₀.points (1 + 2) - T₀.points (1 + 1)⟫_ℝ) hc
  rw [real_inner_smul_left, real_inner_smul_left, inner_oppositeOutwardNormalVec_sub,
    mul_zero] at hinner
  rw [PiLp.inner_apply, Fin.sum_univ_two] at hinner
  simp only [T₀, T₁, shearedRectTriangulation, v2, show (1 + 1 : Fin 3) = 2 from rfl,
    show (1 + 2 : Fin 3) = 0 from rfl, Affine.Simplex.ofLinearIndependentSubZero_points,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial] at hinner
  norm_num at hinner

end CollinearityAndCounterexample

end Papers.arxiv_2606_11650
