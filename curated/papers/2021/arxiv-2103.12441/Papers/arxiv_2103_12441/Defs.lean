module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Louis Antonsanti, Joan Glaunès,
   Thomas Benseghir, Vincent Jugnon, Irène Kaltenmark, "Partial Matching in the Space of
   Varifolds", arXiv:2103.12441 (v1), https://arxiv.org/abs/2103.12441. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.CocompactEmbedding
public import PaperLib.MeasureTheory.Geometric.Varifold
public import Mathlib.Analysis.InnerProductSpace.Dual

import PaperLib.Analysis.PositiveDefinite.Universal
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Oriented Varifold Shapes, Factored Kernel Embeddings, and Riesz Representers

Formalization of Section 2.1 of `arXiv:2103.12441v1` (*Partial Matching in the Space of
Varifolds*), proved under standard Lean axioms:

* Compact `m`-rectifiable oriented shapes (`OrientedShape`) in `EuclideanSpace ℝ (Fin d)` for curves
  (`m = 1`, unit tangent orientation) and hypersurfaces (`m = d - 1`, unit normal orientation).
* **Proposition 1**: continuous linear embedding of the reproducing
  kernel Hilbert space associated with $k_e \otimes k_t$ into $C_0(\mathbb{R}^d \times
  \mathbb{S}^{d-1})$.
* Admissible varifold kernel pairs (`IsVarifoldKernelPair`) and their concrete instantiation by the
  Gaussian spatial kernel $k_e(x, y) = e^{-\|x - y\|^2 / \sigma_W^2}$ and spherical exponential
  kernel $k_t(u, v) = e^{\langle u, v \rangle_{\mathbb{R}^d}}$.
* Varifold continuous linear functionals $\mu_S \in W'$, canonical Riesz representers $\omega_S \in
  W$, reproducing integral and inner-product identities, varifold distance $d_{W'}(S, T)^2$, and the
  positive-semidefinite kernel support vanishing lemma.

## Main declarations

* `Papers.arxiv_2103_12441.UnitSphere`, `Papers.arxiv_2103_12441.VarifoldPhaseSpace`
* `Papers.arxiv_2103_12441.ShapeKind`, `Papers.arxiv_2103_12441.OrientedShape`,
  `Papers.arxiv_2103_12441.OrientedShape.IsSubshape`
* `Papers.arxiv_2103_12441.proposition_1_tensor_product`,
  `Papers.arxiv_2103_12441.IsVarifoldKernelPair`,
  `Papers.arxiv_2103_12441.varifoldRKHSToZeroAtInftyCLM`,
  `Papers.arxiv_2103_12441.isVarifoldKernelPair_gaussianSpherical`
* `Papers.arxiv_2103_12441.shapeC0Varifold`, `Papers.arxiv_2103_12441.shapeVarifold`,
  `Papers.arxiv_2103_12441.shapeRepresenter`, `Papers.arxiv_2103_12441.varifoldDistSq`,
  `Papers.arxiv_2103_12441.ae_varifoldKernel_eq_zero_of_shapeRepresenter_eq_zero`

## Source correspondence

In `template.tex` (`arXiv:2103.12441v1`), Section 2.1 (lines
192–231): oriented shapes, Proposition 1 (lines 201–204),
Gaussian/exponential kernels (line 208), Riesz representer $\omega_S$ and varifold inner product /
distance (lines 210–223).
-/

public section

namespace Papers.arxiv_2103_12441

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal ZeroAtInfty

/-! ### 1. Phase Space and Compact Rectifiable Oriented Shapes -/

/-- The unit sphere $\mathbb{S}^{d-1} \subseteq \mathbb{R}^d$. -/
abbrev UnitSphere (d : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- The oriented varifold phase space $\mathbb{R}^d \times \mathbb{S}^{d-1}$. -/
abbrev VarifoldPhaseSpace (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × UnitSphere d

/-- Canonical first coordinate basis vector in $\mathbb{S}^{d-1}$ for `d ≠ 0`. -/
def defaultUnitVector (d : ℕ) [NeZero d] : UnitSphere d :=
  ⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖EuclideanSpace.single (⟨0, NeZero.pos d⟩ : Fin d) (1 : ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp
    nlinarith [norm_nonneg (EuclideanSpace.single (⟨0, NeZero.pos d⟩ : Fin d) (1 : ℝ))]⟩

/-- Unfolding equation for `defaultUnitVector`. -/
theorem defaultUnitVector_def (d : ℕ) [NeZero d] :
    (defaultUnitVector d : EuclideanSpace ℝ (Fin d)) =
      EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ) := by
  rfl

/-- Borel-measurable projection of an ambient vector in $\mathbb{R}^d$ to $\mathbb{S}^{d-1}$ that
is the identity on unit vectors and falls back to `defaultUnitVector d` off the unit sphere. -/
def toUnitSphere {d : ℕ} [NeZero d] (u : EuclideanSpace ℝ (Fin d)) : UnitSphere d :=
  if h : ‖u‖ = 1 then ⟨u, by rw [mem_sphere_zero_iff_norm, h]⟩ else defaultUnitVector d

/-- Unfolding equation for `toUnitSphere`. -/
theorem toUnitSphere_def {d : ℕ} [NeZero d] (u : EuclideanSpace ℝ (Fin d)) :
    (toUnitSphere u : EuclideanSpace ℝ (Fin d)) =
      if ‖u‖ = 1 then u else (defaultUnitVector d : EuclideanSpace ℝ (Fin d)) := by
  unfold toUnitSphere
  split_ifs <;> rfl

/-- On vectors of unit norm, `toUnitSphere` preserves the underlying vector in $\mathbb{R}^d$. -/
@[simp]
theorem coe_toUnitSphere_of_norm_eq_one {d : ℕ} [NeZero d] {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) :
    (toUnitSphere u : EuclideanSpace ℝ (Fin d)) = u := by
  simp [toUnitSphere_def, hu]

/-- `toUnitSphere` is Borel measurable. -/
theorem measurable_toUnitSphere (d : ℕ) [NeZero d] :
    Measurable (toUnitSphere (d := d)) := by
  classical
  have hval : Measurable
      (fun u : EuclideanSpace ℝ (Fin d) ↦ (toUnitSphere u : EuclideanSpace ℝ (Fin d))) := by
    have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ (toUnitSphere u : EuclideanSpace ℝ (Fin d))) =
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).piecewise id
          (fun _ ↦ (defaultUnitVector d : EuclideanSpace ℝ (Fin d))) := by
      ext u
      rw [Set.piecewise, toUnitSphere_def]
      simp
    rw [heq]
    exact Measurable.piecewise
      (isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := 1)).measurableSet
      measurable_id measurable_const
  exact hval.subtype_mk

/-- Dimension-and-orientation convention for shapes in $\mathbb{R}^d$: `curve` (`m = 1`, oriented
by unit tangent vector) or `hypersurface` (`m = d - 1`, oriented by unit normal vector). -/
inductive ShapeKind : Type
  | curve
  | hypersurface
  deriving DecidableEq, Repr

/-- Intrinsic Hausdorff dimension `m` associated with a `ShapeKind` in $\mathbb{R}^d$. -/
def ShapeKind.dim (kind : ShapeKind) (d : ℕ) : ℕ :=
  match kind with
  | .curve => 1
  | .hypersurface => d - 1

@[simp]
theorem ShapeKind.dim_curve (d : ℕ) : ShapeKind.curve.dim d = 1 := by
  rfl

@[simp]
theorem ShapeKind.dim_hypersurface (d : ℕ) : ShapeKind.hypersurface.dim d = d - 1 := by
  rfl

/-- Approximate tangent `m`-plane in $\mathbb{R}^d$ encoded by an orientation vector `u`:
`ℝ ∙ u` for curves and `(ℝ ∙ u)ᗮ` for hypersurfaces. -/
def ShapeKind.plane (kind : ShapeKind) {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  match kind with
  | .curve => ℝ ∙ u
  | .hypersurface => (ℝ ∙ u)ᗮ

@[simp]
theorem ShapeKind.plane_curve {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ShapeKind.curve.plane u = ℝ ∙ u := by
  rfl

@[simp]
theorem ShapeKind.plane_hypersurface {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ShapeKind.hypersurface.plane u = (ℝ ∙ u)ᗮ := by
  rfl

/-- A compact `m`-rectifiable oriented shape $S \subseteq \mathbb{R}^d$ of finite `m`-dimensional
Hausdorff measure equipped with a $\mathcal{H}^m|_S$-measurable unit tangent (`curve`) or unit
normal (`hypersurface`) vector field $\tau_x S$. -/
structure OrientedShape (d : ℕ) (kind : ShapeKind) where
  /-- Underlying compact subset $S \subseteq \mathbb{R}^d$. -/
  carrier : Set (EuclideanSpace ℝ (Fin d))
  /-- Compactness of $S$. -/
  isCompact : IsCompact carrier
  /-- Countable `m`-rectifiability of $S$. -/
  countablyRectifiable : TauCeti.CountablyRectifiable (kind.dim d) carrier
  /-- Finite `m`-dimensional Euclidean Hausdorff measure $\mathcal{H}^m(S) < \infty$. -/
  measure_lt_top : μHE[kind.dim d] carrier < ⊤
  /-- Orientation vector field $x \mapsto \tau_x S$ in $\mathbb{R}^d$. -/
  orient : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Strong $\mathcal{H}^m|_S$-measurability of `orient`. -/
  aestronglyMeasurable_orient :
    AEStronglyMeasurable orient (μHE[kind.dim d].restrict carrier)
  /-- Almost everywhere on $S$, $\|\tau_x S\| = 1$. -/
  ae_norm_orient : ∀ᵐ x ∂μHE[kind.dim d], x ∈ carrier → ‖orient x‖ = 1
  /-- Almost everywhere on $S$, `kind.plane (orient x)` is the approximate tangent `m`-plane of $S$
  at $x$. -/
  ae_isApproximateTangentPlaneAt :
    ∀ᵐ x ∂μHE[kind.dim d], x ∈ carrier →
      MeasureTheory.IsApproximateTangentPlaneAt (kind.dim d) carrier x (kind.plane (orient x))

/-- Every `OrientedShape` has a Borel-measurable carrier. -/
theorem OrientedShape.measurableSet_carrier {d : ℕ} {kind : ShapeKind}
    (S : OrientedShape d kind) :
    MeasurableSet S.carrier :=
  S.isCompact.isClosed.measurableSet

/-- The surface measure $\mathcal{H}^m|_S$ of an `OrientedShape` is finite. -/
theorem OrientedShape.isFiniteMeasure_restrict {d : ℕ} {kind : ShapeKind}
    (S : OrientedShape d kind) :
    IsFiniteMeasure (μHE[kind.dim d].restrict S.carrier) :=
  ⟨by simpa using S.measure_lt_top⟩

/-- Unit-sphere lift $x \mapsto \tau_x S \in \mathbb{S}^{d-1}$ of `S.orient`. -/
def OrientedShape.orientSphere {d : ℕ} [NeZero d] {kind : ShapeKind}
    (S : OrientedShape d kind) (x : EuclideanSpace ℝ (Fin d)) : UnitSphere d :=
  toUnitSphere (S.orient x)

/-- Unfolding equation for `OrientedShape.orientSphere`. -/
theorem OrientedShape.orientSphere_def {d : ℕ} [NeZero d] {kind : ShapeKind}
    (S : OrientedShape d kind) (x : EuclideanSpace ℝ (Fin d)) :
    S.orientSphere x = toUnitSphere (S.orient x) := by
  rfl

/-- Almost everywhere on `S.carrier`, `(S.orientSphere x : EuclideanSpace ℝ (Fin d)) = S.orient x`.
-/
theorem OrientedShape.ae_coe_orientSphere {d : ℕ} [NeZero d] {kind : ShapeKind}
    (S : OrientedShape d kind) :
    ∀ᵐ x ∂μHE[kind.dim d], x ∈ S.carrier →
      (S.orientSphere x : EuclideanSpace ℝ (Fin d)) = S.orient x := by
  filter_upwards [S.ae_norm_orient] with x hx hmem
  rw [OrientedShape.orientSphere_def, coe_toUnitSphere_of_norm_eq_one (hx hmem)]

/-- `S.orientSphere` is `AEMeasurable` with respect to $\mathcal{H}^m|_S$. -/
theorem OrientedShape.aemeasurable_orientSphere {d : ℕ} [NeZero d] {kind : ShapeKind}
    (S : OrientedShape d kind) :
    AEMeasurable S.orientSphere (μHE[kind.dim d].restrict S.carrier) :=
  (measurable_toUnitSphere d).comp_aemeasurable S.aestronglyMeasurable_orient.aemeasurable

/-- The phase-space lift $x \mapsto (x, \tau_x S)$ is `AEMeasurable` with respect to
$\mathcal{H}^m|_S$. -/
theorem OrientedShape.aemeasurable_phaseMap {d : ℕ} [NeZero d] {kind : ShapeKind}
    (S : OrientedShape d kind) :
    AEMeasurable (fun x ↦ (x, S.orientSphere x)) (μHE[kind.dim d].restrict S.carrier) :=
  aemeasurable_id.prodMk S.aemeasurable_orientSphere

/-- The phase-space lift $x \mapsto (x, \tau_x S)$ is `AEStronglyMeasurable` with respect to
$\mathcal{H}^m|_S$. -/
theorem OrientedShape.aestronglyMeasurable_phaseMap {d : ℕ} [NeZero d] {kind : ShapeKind}
    (S : OrientedShape d kind) :
    AEStronglyMeasurable (fun x ↦ (x, S.orientSphere x)) (μHE[kind.dim d].restrict S.carrier) :=
  S.aemeasurable_phaseMap.aestronglyMeasurable

/-- Oriented subshape inclusion $S \subseteq T$: carrier inclusion $S \subseteq T$ together with
$\mathcal{H}^m|_S$-almost-everywhere agreement of the orientations $\tau_x S = \tau_x T$. -/
def OrientedShape.IsSubshape {d : ℕ} {kind : ShapeKind}
    (S T : OrientedShape d kind) : Prop :=
  S.carrier ⊆ T.carrier ∧ ∀ᵐ x ∂μHE[kind.dim d], x ∈ S.carrier → S.orient x = T.orient x

/-- Unfolding equation for `OrientedShape.IsSubshape`. -/
theorem OrientedShape.isSubshape_def {d : ℕ} {kind : ShapeKind}
    (S T : OrientedShape d kind) :
    S.IsSubshape T =
      (S.carrier ⊆ T.carrier ∧
        ∀ᵐ x ∂μHE[kind.dim d], x ∈ S.carrier → S.orient x = T.orient x) := by
  rfl

@[simp]
theorem OrientedShape.isSubshape_iff {d : ℕ} {kind : ShapeKind}
    {S T : OrientedShape d kind} :
    S.IsSubshape T ↔
      S.carrier ⊆ T.carrier ∧
        ∀ᵐ x ∂μHE[kind.dim d], x ∈ S.carrier → S.orient x = T.orient x := by
  rfl

theorem OrientedShape.IsSubshape.refl {d : ℕ} {kind : ShapeKind}
    (S : OrientedShape d kind) :
    S.IsSubshape S :=
  ⟨Subset.rfl, Eventually.of_forall fun _ _ ↦ rfl⟩

theorem OrientedShape.IsSubshape.trans {d : ℕ} {kind : ShapeKind}
    {S₁ S₂ S₃ : OrientedShape d kind} (h₁₂ : S₁.IsSubshape S₂) (h₂₃ : S₂.IsSubshape S₃) :
    S₁.IsSubshape S₃ := by
  refine ⟨h₁₂.1.trans h₂₃.1, ?_⟩
  filter_upwards [h₁₂.2, h₂₃.2] with x hx₁₂ hx₂₃ hx
  exact (hx₁₂ hx).trans (hx₂₃ (h₁₂.1 hx))

/-! ### 2. Proposition 1 (`tensor_product`) and Admissible Varifold Kernel Pairs -/

/-- **Proposition 1**: if $k_e$ is a positive-semidefinite continuous
bounded real kernel on $\mathbb{R}^d$ whose sections $k_e(x, \cdot)$ vanish at infinity and $k_t$ is
a positive-semidefinite continuous real kernel on $\mathbb{S}^{d-1}$, then $k_e \otimes k_t$ is
positive semidefinite on $\mathbb{R}^d \times \mathbb{S}^{d-1}$ and its canonical reproducing
kernel Hilbert space embeds continuously and injectively into
$C_0(\mathbb{R}^d \times \mathbb{S}^{d-1})$. -/
theorem proposition_1_tensor_product {d : ℕ}
    {k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {k_t : UnitSphere d → UnitSphere d → ℝ}
    (hpsd_e : Matrix.PosSemidef k_e)
    (hcont_e : Continuous (Function.uncurry k_e))
    (hbdd_e : ∃ B : ℝ, ∀ x y : EuclideanSpace ℝ (Fin d), |k_e x y| ≤ B)
    (hzero_e : ∀ x : EuclideanSpace ℝ (Fin d),
      Tendsto (k_e x) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0))
    (hpsd_t : Matrix.PosSemidef k_t)
    (hcont_t : Continuous (Function.uncurry k_t)) :
    ∃ (hpsd : Matrix.PosSemidef
        (fun p q : VarifoldPhaseSpace d ↦ k_e p.1 q.1 * k_t p.2 q.2))
      (ι : hpsd.KolmogorovSpace →L[ℝ] C₀(VarifoldPhaseSpace d, ℝ)),
      Function.Injective ι ∧
      ∀ (f : hpsd.KolmogorovSpace) (p : VarifoldPhaseSpace d), ι f p = f p := by
  have hdiag : ∃ B₁ : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖k_e x x‖ ≤ B₁ :=
    ⟨hbdd_e.choose, fun x ↦ by simpa only [Real.norm_eq_abs] using hbdd_e.choose_spec x x⟩
  exact ⟨RKHS.posSemidef_prod_mul hpsd_e hpsd_t,
    RKHS.ofKernelProdToZeroAtInftyCLM hpsd_e hcont_e hdiag hzero_e hpsd_t hcont_t,
    RKHS.ofKernelProdToZeroAtInftyCLM_injective hpsd_e hcont_e hdiag hzero_e hpsd_t hcont_t,
    RKHS.ofKernelProdToZeroAtInftyCLM_apply hpsd_e hcont_e hdiag hzero_e hpsd_t hcont_t⟩

/-- Standing assumptions of Section 2.1 (lines 201–206) on a varifold reproducing kernel Hilbert
space $W$ over $\mathbb{R}^d \times \mathbb{S}^{d-1}$ with factored nonnegative kernel $k_e \otimes
k_t$. -/
class IsVarifoldKernelPair (d : ℕ) (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ) : Prop where
  /-- Reproducing kernel factorization `kernel W p q 1 = k_e p.1 q.1 * k_t p.2 q.2`. -/
  kernel_eq : ∀ p q : VarifoldPhaseSpace d, RKHS.kernel W p q 1 = k_e p.1 q.1 * k_t p.2 q.2
  /-- Positive semidefiniteness of $k_e$. -/
  posSemidef_spatial : Matrix.PosSemidef k_e
  /-- Joint continuity of $k_e$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
  continuous_spatial : Continuous (Function.uncurry k_e)
  /-- Uniform boundedness of $k_e$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
  bounded_spatial : ∃ B : ℝ, ∀ x y : EuclideanSpace ℝ (Fin d), |k_e x y| ≤ B
  /-- Each spatial kernel section $k_e(x, \cdot)$ vanishes at infinity. -/
  tendsto_cocompact_spatial :
    ∀ x : EuclideanSpace ℝ (Fin d), Tendsto (k_e x) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0)
  /-- Nonnegativity of $k_e$. -/
  nonneg_spatial : ∀ x y : EuclideanSpace ℝ (Fin d), 0 ≤ k_e x y
  /-- Positive semidefiniteness of $k_t$. -/
  posSemidef_spherical : Matrix.PosSemidef k_t
  /-- Joint continuity of $k_t$ on $\mathbb{S}^{d-1} \times \mathbb{S}^{d-1}$. -/
  continuous_spherical : Continuous (Function.uncurry k_t)
  /-- Nonnegativity of $k_t$. -/
  nonneg_spherical : ∀ u v : UnitSphere d, 0 ≤ k_t u v

/-- Factored phase-space kernel $k(\mathbf{x}, \mathbf{y}) = k_e(x, y) k_t(u, v)$. -/
def varifoldKernel {d : ℕ}
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    (p q : VarifoldPhaseSpace d) : ℝ :=
  k_e p.1 q.1 * k_t p.2 q.2

@[simp]
theorem varifoldKernel_apply {d : ℕ}
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    (p q : VarifoldPhaseSpace d) :
    varifoldKernel k_e k_t p q = k_e p.1 q.1 * k_t p.2 q.2 := by
  rfl

section KernelPairAPI

private lemma norm_scalar_clm_eq_abs_one (L : ℝ →L[ℝ] ℝ) : ‖L‖ = |L 1| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound L (abs_nonneg _) fun z ↦ ?_) ?_
  · have hz : L z = z * L 1 := by
      simpa only [smul_eq_mul, mul_one] using L.map_smul z (1 : ℝ)
    rw [hz, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
  · simpa only [Real.norm_eq_abs, abs_one, mul_one] using L.le_opNorm (1 : ℝ)

private lemma kernel_real_symm {d : ℕ} (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (p q : VarifoldPhaseSpace d) :
    RKHS.kernel W q p 1 = RKHS.kernel W p q 1 := by
  have h1 : RKHS.kernel W p q 1 = ⟪RKHS.kerFun W q 1, RKHS.kerFun W p 1⟫_ℝ := by
    simp
  have h2 : RKHS.kernel W q p 1 = ⟪RKHS.kerFun W p 1, RKHS.kerFun W q 1⟫_ℝ := by
    simp
  rw [h1, h2, real_inner_comm]

/-- Nonnegativity of $k(\mathbf{x}, \mathbf{y}) = k_e(x, y) k_t(u, v)$. -/
theorem varifoldKernel_nonneg {d : ℕ} (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t] (p q : VarifoldPhaseSpace d) :
    0 ≤ varifoldKernel k_e k_t p q :=
  mul_nonneg (IsVarifoldKernelPair.nonneg_spatial (d := d) (W := W) (k_t := k_t) p.1 q.1)
    (IsVarifoldKernelPair.nonneg_spherical (d := d) (W := W) (k_e := k_e) p.2 q.2)

/-- Symmetry of $k(\mathbf{x}, \mathbf{y}) = k(\mathbf{y}, \mathbf{x})$. -/
theorem varifoldKernel_symm {d : ℕ} (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t] (p q : VarifoldPhaseSpace d) :
    varifoldKernel k_e k_t q p = varifoldKernel k_e k_t p q := by
  rw [varifoldKernel_apply, varifoldKernel_apply,
    ← IsVarifoldKernelPair.kernel_eq (W := W) (k_e := k_e) (k_t := k_t) q p,
    ← IsVarifoldKernelPair.kernel_eq (W := W) (k_e := k_e) (k_t := k_t) p q, kernel_real_symm W]

/-- Joint continuity of `(p, q) ↦ varifoldKernel k_e k_t p q`. -/
theorem continuous_varifoldKernel {d : ℕ} (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t] :
    Continuous (Function.uncurry (varifoldKernel k_e k_t)) := by
  have heq : Function.uncurry (varifoldKernel k_e k_t) =
      fun pq : VarifoldPhaseSpace d × VarifoldPhaseSpace d ↦
        Function.uncurry k_e (pq.1.1, pq.2.1) * Function.uncurry k_t (pq.1.2, pq.2.2) := by
    ext pq
    exact varifoldKernel_apply k_e k_t pq.1 pq.2
  rw [heq]
  exact ((IsVarifoldKernelPair.continuous_spatial (W := W) (k_t := k_t)).comp
    ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).mul
    ((IsVarifoldKernelPair.continuous_spherical (W := W) (k_e := k_e)).comp
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))

/-- Uniform bound on `varifoldKernel k_e k_t` over all of
$(\mathbb{R}^d \times \mathbb{S}^{d-1})^2$. -/
theorem exists_varifoldKernel_bound {d : ℕ} (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p q : VarifoldPhaseSpace d, varifoldKernel k_e k_t p q ≤ M := by
  obtain ⟨B₁, hB₁⟩ := IsVarifoldKernelPair.bounded_spatial (W := W) (k_e := k_e) (k_t := k_t)
  obtain ⟨B₂, hB₂⟩ := isCompact_univ.exists_bound_of_continuousOn
    (IsVarifoldKernelPair.continuous_spherical (W := W) (k_e := k_e) (k_t := k_t)).continuousOn
  refine ⟨max 0 B₁ * max 0 B₂, mul_nonneg (le_max_left 0 B₁) (le_max_left 0 B₂), fun p q ↦ ?_⟩
  have h1 : k_e p.1 q.1 ≤ max 0 B₁ :=
    (le_abs_self _).trans ((hB₁ p.1 q.1).trans (le_max_right 0 B₁))
  have h2 : k_t p.2 q.2 ≤ max 0 B₂ := by
    have h := hB₂ (p.2, q.2) trivial
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_right 0 B₂))
  rw [varifoldKernel_apply]
  exact mul_le_mul h1 h2
    (IsVarifoldKernelPair.nonneg_spherical (W := W) (k_e := k_e) p.2 q.2) (le_max_left 0 B₁)

variable {d : ℕ} (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
  (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (k_t : UnitSphere d → UnitSphere d → ℝ)
  [IsVarifoldKernelPair d W k_e k_t]

/-- Continuous linear embedding $W \hookrightarrow C_0(\mathbb{R}^d \times \mathbb{S}^{d-1})$ of an
admissible varifold RKHS. -/
def varifoldRKHSToZeroAtInftyCLM : W →L[ℝ] C₀(VarifoldPhaseSpace d, ℝ) :=
  RKHS.prodKernelToZeroAtInftyCLM
    (IsVarifoldKernelPair.kernel_eq (W := W) (k_e := k_e) (k_t := k_t))
    (IsVarifoldKernelPair.continuous_spatial (W := W) (k_t := k_t))
    ⟨(IsVarifoldKernelPair.bounded_spatial (W := W) (k_e := k_e) (k_t := k_t)).choose, fun x ↦ by
      simpa only [Real.norm_eq_abs] using
        (IsVarifoldKernelPair.bounded_spatial (W := W) (k_e := k_e) (k_t := k_t)).choose_spec x x⟩
    (IsVarifoldKernelPair.tendsto_cocompact_spatial (W := W) (k_t := k_t))
    (IsVarifoldKernelPair.continuous_spherical (W := W) (k_e := k_e))

@[simp]
theorem varifoldRKHSToZeroAtInftyCLM_apply (f : W) (p : VarifoldPhaseSpace d) :
    varifoldRKHSToZeroAtInftyCLM W k_e k_t f p = f p :=
  RKHS.prodKernelToZeroAtInftyCLM_apply _ _ _ _ _ f p

/-- Unfolding characterization of `varifoldRKHSToZeroAtInftyCLM`. -/
theorem varifoldRKHSToZeroAtInftyCLM_def (f : W) :
    ⇑(varifoldRKHSToZeroAtInftyCLM W k_e k_t f) = ⇑f :=
  funext (varifoldRKHSToZeroAtInftyCLM_apply W k_e k_t f)

/-- `varifoldRKHSToZeroAtInftyCLM` is injective. -/
theorem varifoldRKHSToZeroAtInftyCLM_injective :
    Function.Injective (varifoldRKHSToZeroAtInftyCLM W k_e k_t) :=
  RKHS.prodKernelToZeroAtInftyCLM_injective _ _ _ _ _

/-- Pointwise evaluation in $W$ is uniformly bounded by `‖varifoldRKHSToZeroAtInftyCLM‖ * ‖f‖`. -/
theorem norm_varifoldRKHS_apply_le (f : W) (p : VarifoldPhaseSpace d) :
    ‖f p‖ ≤ ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ * ‖f‖ := by
  calc ‖f p‖ = ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t f p‖ := by
        rw [varifoldRKHSToZeroAtInftyCLM_apply]
    _ ≤ ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t f‖ :=
        ZeroAtInftyContinuousMap.norm_coe_le_norm _ p
    _ ≤ ‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ * ‖f‖ :=
        (varifoldRKHSToZeroAtInftyCLM W k_e k_t).le_opNorm f

end KernelPairAPI

/-- Every `f : W` is continuous on $\mathbb{R}^d \times \mathbb{S}^{d-1}$. -/
theorem continuous_varifoldRKHS_apply {d : ℕ} (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t] (f : W) :
    Continuous (f : VarifoldPhaseSpace d → ℝ) := by
  rw [← varifoldRKHSToZeroAtInftyCLM_def W k_e k_t f]
  exact (varifoldRKHSToZeroAtInftyCLM W k_e k_t f).continuous

/-! ### 3. Concrete Gaussian Spatial and Spherical Exponential Kernel Pair -/

/-- Gaussian spatial kernel $k_e(x, y) = e^{-\|x - y\|^2 / \sigma^2}$ on $\mathbb{R}^d$. -/
def gaussianSpatialKernel (d : ℕ) (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / σ ^ 2)

theorem gaussianSpatialKernel_def (d : ℕ) (σ : ℝ) :
    gaussianSpatialKernel d σ = fun x y ↦ Real.exp (-‖x - y‖ ^ 2 / σ ^ 2) := by
  rfl

@[simp]
theorem gaussianSpatialKernel_apply (d : ℕ) (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianSpatialKernel d σ x y = Real.exp (-‖x - y‖ ^ 2 / σ ^ 2) := by
  rfl

/-- Spherical exponential kernel $k_t(u, v) = e^{\langle u, v \rangle_{\mathbb{R}^d}}$ on
$\mathbb{S}^{d-1}$. -/
def sphericalExpKernel (d : ℕ) (u v : UnitSphere d) : ℝ :=
  Real.exp ⟪(u : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫_ℝ

theorem sphericalExpKernel_def (d : ℕ) :
    sphericalExpKernel d = fun u v : UnitSphere d ↦
      Real.exp ⟪(u : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  rfl

@[simp]
theorem sphericalExpKernel_apply (d : ℕ) (u v : UnitSphere d) :
    sphericalExpKernel d u v =
      Real.exp ⟪(u : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  rfl

/-- Positive semidefiniteness of `gaussianSpatialKernel d σ` for all `d` and `σ`. -/
theorem posSemidef_gaussianSpatialKernel (d : ℕ) (σ : ℝ) :
    Matrix.PosSemidef (gaussianSpatialKernel d σ) := by
  have heq : gaussianSpatialKernel d σ =
      fun x y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(σ ^ 2)⁻¹ * dist x y ^ 2) := by
    ext x y
    rw [gaussianSpatialKernel_apply, dist_eq_norm]
    congr 1
    ring
  rw [heq]
  exact TauCeti.posSemidef_exp_neg_mul_sq_dist (inv_nonneg.mpr (sq_nonneg σ))

/-- Positive semidefiniteness of `sphericalExpKernel d` on $\mathbb{S}^{d-1}$. -/
theorem posSemidef_sphericalExpKernel (d : ℕ) :
    Matrix.PosSemidef (sphericalExpKernel d) :=
  (TauCeti.posSemidef_of_inner_eq
    (Φ₀ := (Subtype.val : UnitSphere d → EuclideanSpace ℝ (Fin d))) fun _ _ ↦ rfl).real_exp

/-- Canonical Kolmogorov RKHS on $\mathbb{R}^d \times \mathbb{S}^{d-1}$ associated with
`gaussianSpatialKernel d σ` and `sphericalExpKernel d`. -/
abbrev GaussianSphericalRKHS (d : ℕ) (σ : ℝ) : Type :=
  (RKHS.posSemidef_prod_mul (posSemidef_gaussianSpatialKernel d σ)
    (posSemidef_sphericalExpKernel d)).KolmogorovSpace

/-- For every dimension `d` and scale `σ > 0`, `(gaussianSpatialKernel d σ, sphericalExpKernel d)`
satisfies `IsVarifoldKernelPair` on `GaussianSphericalRKHS d σ`. -/
theorem isVarifoldKernelPair_gaussianSpherical {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    IsVarifoldKernelPair d (GaussianSphericalRKHS d σ)
      (gaussianSpatialKernel d σ) (sphericalExpKernel d) where
  kernel_eq p q := by
    let hpsd := RKHS.posSemidef_prod_mul (posSemidef_gaussianSpatialKernel d σ)
      (posSemidef_sphericalExpKernel d)
    let _ : Fact (TauCeti.positiveDefiniteKernelOperator
        (fun p q : VarifoldPhaseSpace d ↦
          gaussianSpatialKernel d σ p.1 q.1 * sphericalExpKernel d p.2 q.2)).PosSemidef :=
      ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hpsd⟩
    rw [RKHS.OfKernel.kernel_ofKernel]
    change (TauCeti.positiveDefiniteKernelOperator _ p q) (1 : ℝ) = _
    rw [TauCeti.positiveDefiniteKernelOperator_apply, mul_one]
  posSemidef_spatial := posSemidef_gaussianSpatialKernel d σ
  continuous_spatial := by
    change Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-‖p.1 - p.2‖ ^ 2 / σ ^ 2))
    fun_prop
  bounded_spatial := ⟨1, fun x y ↦ by
    rw [gaussianSpatialKernel_apply, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg σ)⟩
  tendsto_cocompact_spatial x := by
    have hnorm : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖)
        (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
      have hsub : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ - ‖x‖)
          (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
        tendsto_norm_cocompact_atTop.atTop_add tendsto_const_nhds
      exact tendsto_atTop_mono (fun y ↦ by rw [norm_sub_rev]; exact norm_sub_norm_le y x) hsub
    have hsq : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ 2 / σ ^ 2)
        (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm).atTop_div_const (sq_pos_of_pos hσ)
    have hneg : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ -‖x - y‖ ^ 2 / σ ^ 2)
        (cocompact (EuclideanSpace ℝ (Fin d))) atBot :=
      (tendsto_neg_atTop_atBot.comp hsq).congr fun y ↦ (neg_div (σ ^ 2) (‖x - y‖ ^ 2)).symm
    exact Real.tendsto_exp_atBot.comp hneg
  nonneg_spatial x y := (Real.exp_pos _).le
  posSemidef_spherical := posSemidef_sphericalExpKernel d
  continuous_spherical :=
    Real.continuous_exp.comp (Continuous.inner
      (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd))
  nonneg_spherical u v := (Real.exp_pos _).le

/-! ### 4. Varifold Linear Functional, Riesz Representer, and Varifold Distance -/

/-- Oriented varifold Radon functional $\tilde{\mu}_S \in C_0(\mathbb{R}^d \times
\mathbb{S}^{d-1})'$ integrating test functions $\varphi \in C_0(\mathbb{R}^d \times
\mathbb{S}^{d-1})$ against $\mathcal{H}^m|_S$. -/
def shapeC0Varifold {d : ℕ} [NeZero d] {kind : ShapeKind}
    (S : OrientedShape d kind) :
    StrongDual ℝ C₀(VarifoldPhaseSpace d, ℝ) :=
  have := S.isFiniteMeasure_restrict
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ x in S.carrier, φ (x, S.orientSphere x) ∂μHE[kind.dim d]
      map_add' := fun φ ψ ↦ by
        have hφ : IntegrableOn (fun x ↦ φ (x, S.orientSphere x)) S.carrier μHE[kind.dim d] :=
          Integrable.of_bound (φ.continuous.comp_aestronglyMeasurable
            S.aestronglyMeasurable_phaseMap) ‖φ‖
            (Eventually.of_forall fun x ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm φ _)
        have hψ : IntegrableOn (fun x ↦ ψ (x, S.orientSphere x)) S.carrier μHE[kind.dim d] :=
          Integrable.of_bound (ψ.continuous.comp_aestronglyMeasurable
            S.aestronglyMeasurable_phaseMap) ‖ψ‖
            (Eventually.of_forall fun x ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm ψ _)
        exact integral_add hφ hψ
      map_smul' := fun c φ ↦ by
        simp [integral_const_mul] }
    (μHE[kind.dim d] S.carrier).toReal
    (fun φ ↦ by
      calc ‖∫ x in S.carrier, φ (x, S.orientSphere x) ∂μHE[kind.dim d]‖
          ≤ ‖φ‖ * (μHE[kind.dim d].restrict S.carrier).real univ :=
            norm_integral_le_of_norm_le_const
              (Eventually.of_forall fun x ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm φ _)
        _ = (μHE[kind.dim d] S.carrier).toReal * ‖φ‖ := by
            simp [Measure.real, mul_comm])

/-- Unfolding characterization of `shapeC0Varifold`. -/
theorem shapeC0Varifold_def {d : ℕ} [NeZero d] {kind : ShapeKind}
    (S : OrientedShape d kind) (φ : C₀(VarifoldPhaseSpace d, ℝ)) :
    shapeC0Varifold S φ = ∫ x in S.carrier, φ (x, S.orientSphere x) ∂μHE[kind.dim d] := by
  rfl

@[simp]
theorem shapeC0Varifold_apply {d : ℕ} [NeZero d] {kind : ShapeKind}
    (S : OrientedShape d kind) (φ : C₀(VarifoldPhaseSpace d, ℝ)) :
    shapeC0Varifold S φ = ∫ x in S.carrier, φ (x, S.orientSphere x) ∂μHE[kind.dim d] := by
  rfl

/-- Integrability of $x \mapsto k(p, (x, \tau_x S))$ on $S$. -/
theorem integrableOn_varifoldKernel_right {d : ℕ} [NeZero d] {kind : ShapeKind}
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t]
    (S : OrientedShape d kind) (p : VarifoldPhaseSpace d) :
    IntegrableOn (fun x ↦ varifoldKernel k_e k_t p (x, S.orientSphere x))
      S.carrier μHE[kind.dim d] := by
  have := S.isFiniteMeasure_restrict
  obtain ⟨M, _, hM⟩ := exists_varifoldKernel_bound W k_e k_t
  have hcont : Continuous (fun q : VarifoldPhaseSpace d ↦ varifoldKernel k_e k_t p q) :=
    (continuous_varifoldKernel W k_e k_t).comp (continuous_const.prodMk continuous_id)
  refine Integrable.of_bound (hcont.comp_aestronglyMeasurable S.aestronglyMeasurable_phaseMap)
    M (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (varifoldKernel_nonneg W k_e k_t p _)]
  exact hM p _

/-- Canonical dual Hilbert inner product $\langle \mu, \nu \rangle_{W'}$ on `StrongDual ℝ W`. -/
def varifoldInner (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (μ ν : StrongDual ℝ W) : ℝ :=
  ⟪(InnerProductSpace.toDual ℝ W).symm μ, (InnerProductSpace.toDual ℝ W).symm ν⟫_ℝ

theorem varifoldInner_def (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (μ ν : StrongDual ℝ W) :
    varifoldInner W μ ν =
      ⟪(InnerProductSpace.toDual ℝ W).symm μ, (InnerProductSpace.toDual ℝ W).symm ν⟫_ℝ := by
  rfl

section Representer

variable {d : ℕ} [NeZero d] {kind : ShapeKind}
  (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
  (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (k_t : UnitSphere d → UnitSphere d → ℝ)
  [IsVarifoldKernelPair d W k_e k_t]

/-- Varifold continuous linear functional $\mu_S \in W'$ obtained by restricting
`shapeC0Varifold S` along the continuous embedding $W \hookrightarrow C_0(\mathbb{R}^d \times
\mathbb{S}^{d-1})$. -/
def shapeVarifold (S : OrientedShape d kind) : StrongDual ℝ W :=
  (shapeC0Varifold S).comp (varifoldRKHSToZeroAtInftyCLM W k_e k_t)

/-- Composition definition of `shapeVarifold`. -/
theorem shapeVarifold_def (S : OrientedShape d kind) :
    shapeVarifold W k_e k_t S =
      (shapeC0Varifold S).comp (varifoldRKHSToZeroAtInftyCLM W k_e k_t) := by
  rfl

@[simp]
theorem shapeVarifold_apply (S : OrientedShape d kind) (f : W) :
    shapeVarifold W k_e k_t S f =
      ∫ x in S.carrier, f (x, S.orientSphere x) ∂μHE[kind.dim d] := by
  rw [shapeVarifold_def, ContinuousLinearMap.comp_apply, shapeC0Varifold_apply]
  exact setIntegral_congr_fun S.measurableSet_carrier fun x _ ↦
    varifoldRKHSToZeroAtInftyCLM_apply W k_e k_t f (x, S.orientSphere x)

/-- Canonical Riesz representer $\omega_S \in W$ of the varifold $\mu_S \in W'$. -/
def shapeRepresenter (S : OrientedShape d kind) : W :=
  (InnerProductSpace.toDual ℝ W).symm (shapeVarifold W k_e k_t S)

/-- Unfolding definition of `shapeRepresenter`. -/
theorem shapeRepresenter_def (S : OrientedShape d kind) :
    shapeRepresenter W k_e k_t S =
      (InnerProductSpace.toDual ℝ W).symm (shapeVarifold W k_e k_t S) := by
  rfl

/-- Riesz duality identity $\langle \omega_S, f \rangle_W = \mu_S(f)$ for all $f \in W$. -/
@[simp]
theorem inner_shapeRepresenter_eq_shapeVarifold (S : OrientedShape d kind) (f : W) :
    ⟪shapeRepresenter W k_e k_t S, f⟫_ℝ = shapeVarifold W k_e k_t S f := by
  rw [shapeRepresenter_def]
  exact InnerProductSpace.toDual_symm_apply

/-- Pointwise reproducing formula for $\omega_S$:
$\omega_S(y, \tau) = \int_S k_e(y, x) k_t(\tau, \tau_x S) \, d\mathcal{H}^m(x)$. -/
theorem shapeRepresenter_apply (S : OrientedShape d kind) (p : VarifoldPhaseSpace d) :
    shapeRepresenter W k_e k_t S p =
      ∫ x in S.carrier, k_e p.1 x * k_t p.2 (S.orientSphere x) ∂μHE[kind.dim d] := by
  calc shapeRepresenter W k_e k_t S p
      = ⟪shapeRepresenter W k_e k_t S p, (1 : ℝ)⟫_ℝ := by simp
    _ = ⟪shapeRepresenter W k_e k_t S, RKHS.kerFun W p 1⟫_ℝ :=
        (RKHS.inner_kerFun p (1 : ℝ) (shapeRepresenter W k_e k_t S)).symm
    _ = shapeVarifold W k_e k_t S (RKHS.kerFun W p 1) :=
        inner_shapeRepresenter_eq_shapeVarifold W k_e k_t S (RKHS.kerFun W p 1)
    _ = ∫ x in S.carrier, RKHS.kerFun W p 1 (x, S.orientSphere x) ∂μHE[kind.dim d] :=
        shapeVarifold_apply W k_e k_t S (RKHS.kerFun W p 1)
    _ = ∫ x in S.carrier, k_e p.1 x * k_t p.2 (S.orientSphere x) ∂μHE[kind.dim d] := by
        refine setIntegral_congr_fun S.measurableSet_carrier fun x _ ↦ ?_
        rw [RKHS.kerFun_apply, kernel_real_symm W,
          IsVarifoldKernelPair.kernel_eq (W := W) (k_e := k_e) (k_t := k_t)]

/-- Nonnegativity of $\omega_S(\mathbf{x})$ everywhere on $\mathbb{R}^d \times \mathbb{S}^{d-1}$. -/
theorem shapeRepresenter_nonneg (S : OrientedShape d kind) (p : VarifoldPhaseSpace d) :
    0 ≤ shapeRepresenter W k_e k_t S p := by
  rw [shapeRepresenter_apply]
  exact integral_nonneg fun x ↦
    show 0 ≤ k_e p.1 x * k_t p.2 (S.orientSphere x) from
      varifoldKernel_nonneg W k_e k_t p (x, S.orientSphere x)

/-- Double-integral identity for the RKHS inner product of shape representers:
$\langle \omega_S, \omega_T \rangle_W = \int_S \int_T k_e(x, y) k_t(\tau_x S, \tau_y T) \, dy \,
dx$. -/
theorem inner_shapeRepresenter {kind' : ShapeKind}
    (S : OrientedShape d kind) (T : OrientedShape d kind') :
    ⟪shapeRepresenter W k_e k_t S, shapeRepresenter W k_e k_t T⟫_ℝ =
      ∫ x in S.carrier,
        (∫ y in T.carrier,
          k_e x y * k_t (S.orientSphere x) (T.orientSphere y) ∂μHE[kind'.dim d])
        ∂μHE[kind.dim d] := by
  rw [inner_shapeRepresenter_eq_shapeVarifold, shapeVarifold_apply]
  exact setIntegral_congr_fun S.measurableSet_carrier fun x _ ↦
    shapeRepresenter_apply W k_e k_t T (x, S.orientSphere x)

@[simp]
theorem varifoldInner_shapeVarifold {kind' : ShapeKind}
    (S : OrientedShape d kind) (T : OrientedShape d kind') :
    varifoldInner W (shapeVarifold W k_e k_t S) (shapeVarifold W k_e k_t T) =
      ⟪shapeRepresenter W k_e k_t S, shapeRepresenter W k_e k_t T⟫_ℝ := by
  rfl

/-- Squared varifold distance $d_{W'}(S, T)^2 = \|\omega_S - \omega_T\|_W^2$. -/
def varifoldDistSq {kind' : ShapeKind}
    (S : OrientedShape d kind) (T : OrientedShape d kind') : ℝ :=
  ‖shapeRepresenter W k_e k_t S - shapeRepresenter W k_e k_t T‖ ^ 2

theorem varifoldDistSq_def {kind' : ShapeKind}
    (S : OrientedShape d kind) (T : OrientedShape d kind') :
    varifoldDistSq W k_e k_t S T =
      ‖shapeRepresenter W k_e k_t S - shapeRepresenter W k_e k_t T‖ ^ 2 := by
  rfl

/-- Equality of primal and dual squared varifold norms and inner-product expansion
(`template.tex:220–223`). -/
theorem varifoldDistSq_eq_dual_and_inner {kind' : ShapeKind}
    (S : OrientedShape d kind) (T : OrientedShape d kind') :
    varifoldDistSq W k_e k_t S T =
        ‖shapeVarifold W k_e k_t S - shapeVarifold W k_e k_t T‖ ^ 2 ∧
      varifoldDistSq W k_e k_t S T =
        varifoldInner W (shapeVarifold W k_e k_t S) (shapeVarifold W k_e k_t S) -
          2 * varifoldInner W (shapeVarifold W k_e k_t S) (shapeVarifold W k_e k_t T) +
          varifoldInner W (shapeVarifold W k_e k_t T) (shapeVarifold W k_e k_t T) := by
  constructor
  · rw [varifoldDistSq_def, shapeRepresenter_def, shapeRepresenter_def, ← map_sub,
      LinearIsometryEquiv.norm_map]
  · rw [varifoldDistSq_def, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [varifoldInner_shapeVarifold]

/-- Positive-semidefinite kernel support lemma: for $\mathcal{H}^m$-almost every $y \in T$, if
$\omega_T(y, \tau_y T) = 0$, then $k(\mathbf{x}, (y, \tau_y T)) = 0$ for every $\mathbf{x} \in
\mathbb{R}^d \times \mathbb{S}^{d-1}$. -/
theorem ae_varifoldKernel_eq_zero_of_shapeRepresenter_eq_zero
    (T : OrientedShape d kind) :
    ∀ᵐ y ∂μHE[kind.dim d], y ∈ T.carrier →
      shapeRepresenter W k_e k_t T (y, T.orientSphere y) = 0 →
        ∀ p : VarifoldPhaseSpace d, varifoldKernel k_e k_t p (y, T.orientSphere y) = 0 := by
  have := T.isFiniteMeasure_restrict
  let μT : Measure (EuclideanSpace ℝ (Fin d)) := μHE[kind.dim d].restrict T.carrier
  let φ : EuclideanSpace ℝ (Fin d) → VarifoldPhaseSpace d := fun y ↦ (y, T.orientSphere y)
  have hφ : AEMeasurable φ μT := T.aemeasurable_phaseMap
  let ν : Measure (VarifoldPhaseSpace d) := Measure.map φ μT
  have hsupp_ae : ∀ᵐ y ∂μT, φ y ∈ ν.support :=
    (ae_map_iff hφ Measure.isClosed_support.measurableSet).mp Measure.support_mem_ae
  rw [ae_restrict_iff' T.measurableSet_carrier] at hsupp_ae
  filter_upwards [hsupp_ae] with y hy_supp hyT hω0 p
  have hz_supp : φ y ∈ ν.support := hy_supp hyT
  have hk_cont : Continuous (fun q : VarifoldPhaseSpace d ↦ varifoldKernel k_e k_t (φ y) q) :=
    (continuous_varifoldKernel W k_e k_t).comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, _, hM⟩ := exists_varifoldKernel_bound W k_e k_t
  have := Measure.isFiniteMeasure_map μT φ
  have hk_int : Integrable (fun q : VarifoldPhaseSpace d ↦ varifoldKernel k_e k_t (φ y) q) ν :=
    Integrable.of_bound hk_cont.aestronglyMeasurable M (Eventually.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (varifoldKernel_nonneg W k_e k_t (φ y) q)]
      exact hM (φ y) q)
  have hint_eq : ∫ q, varifoldKernel k_e k_t (φ y) q ∂ν =
      shapeRepresenter W k_e k_t T (φ y) := by
    rw [integral_map hφ hk_cont.aestronglyMeasurable, shapeRepresenter_apply]
    exact setIntegral_congr_fun T.measurableSet_carrier fun z _ ↦
      varifoldKernel_apply k_e k_t (φ y) (z, T.orientSphere z)
  rw [hω0] at hint_eq
  have hae_zero :
      (fun q : VarifoldPhaseSpace d ↦ varifoldKernel k_e k_t (φ y) q) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun q ↦ varifoldKernel_nonneg W k_e k_t (φ y) q) hk_int).mp hint_eq
  have hclosed : IsClosed {q : VarifoldPhaseSpace d | varifoldKernel k_e k_t (φ y) q = 0} :=
    isClosed_singleton.preimage hk_cont
  have hsub : ν.support ⊆ {q : VarifoldPhaseSpace d | varifoldKernel k_e k_t (φ y) q = 0} :=
    Measure.support_subset_of_isClosed hclosed hae_zero
  have hdiag_zero : varifoldKernel k_e k_t (φ y) (φ y) = 0 := hsub hz_supp
  have hcs := RKHS.norm_kernel_sq_le (H := W) p (φ y)
  rw [norm_scalar_clm_eq_abs_one, norm_scalar_clm_eq_abs_one, norm_scalar_clm_eq_abs_one,
    IsVarifoldKernelPair.kernel_eq (W := W) (k_e := k_e) (k_t := k_t) p (φ y),
    IsVarifoldKernelPair.kernel_eq (W := W) (k_e := k_e) (k_t := k_t) (φ y) (φ y),
    ← varifoldKernel_apply, ← varifoldKernel_apply] at hcs
  rw [hdiag_zero, abs_zero, mul_zero, sq_abs] at hcs
  exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))

end Representer

end
end Papers.arxiv_2103_12441
