module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert C. Sargent, "Minimum-distortion
   continuous cartograms by numerically optimized meshes", arXiv:2411.17129 (v1),
   https://arxiv.org/abs/2411.17129v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17129.Distortion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Plane Cartogram Cost Function, Invariance Properties, and Boundary Barrier

Formalizes Sections 2, 3, and 7 of Robert C. Sargent, *Minimum-Distortion Continuous Cartograms
by Numerically Optimized Meshes* (`arXiv:2411.17129v1`).

## Main declarations

- `Papers.arxiv_2411_17129.desiredArea`, `sum_desiredArea`, and `desiredArea_pos`:
  normalization of raw region data $r_R$ to positive target areas $p_R$ summing to total
  initial area.
- `Papers.arxiv_2411_17129.landPortion`, `regionPortion`, and
  `regionPortion_affine_invariant`: Lebesgue area-portion definition
  $\psi_{R,T} = \mathrm{area}(R \cap T)/\mathrm{area}(T)$ and invariance under invertible affine
  triangle maps.
- `Papers.arxiv_2411_17129.edgeMatrix2D`, `initEdgeMatrix`, `triangleAffineMatrix`,
  `initTriangleArea`, `transformedTriangleArea`, and `transformedTriangleArea_eq_mul_det`:
  triangle edge matrices $G$, $\mathring{G}$, affine Jacobian $K = G \mathring{G}^{-1}$, and area
  scaling $m = \mathring{m} \det K$.
- `Papers.arxiv_2411_17129.basisRotation2D`, `initEdgeMatrix_rot`, `initTriangleArea_rot`,
  `triangleAffineMatrix_rot`, `triangleAffineMatrix_det_rot`,
  `shapeDistortion_triangleAffineMatrix_rot`, and `scaleDistortion_triangleAffineMatrix_rot`:
  invariance under $\mathrm{SO}(2)$ changes of orthonormal tangent basis $(\mathcal{B}_1,
  \mathcal{B}_2)$.
- `Papers.arxiv_2411_17129.intendedScale`, `intendedScale_single_region`,
  `intendedScale_pos`, `landWeight`, `densityWeight`, `wShape`, and `wScale`: intended scale,
  triangle weights, and positivity properties.
- `Papers.arxiv_2411_17129.transformedArea`, `cartographicError`, `planeDistortionReal`,
  `planeDistortion`, `planeCostReal`, `planeCost`, and `continuous_planeCost`: error,
  distortion, total cost, and continuity into $[0, \infty]$.
- `Papers.arxiv_2411_17129.boundaryBarrier`, `boundaryBarrier_ne_top_iff`,
  `continuous_boundaryBarrier`, and `planeDistortionWithBoundary`: polar quadrant
  self-intersection barrier $\delta^{\mathrm{boundary}}$ and its continuity into $[0, \infty]$.
- `Papers.arxiv_2411_17129.single_triangle_subregion_impossibility`: impossibility of
  satisfying unequal target scale ratios for two regions contained in a single mesh triangle.

## Source correspondence

- `ms.tex`, Section 2 (`\label{overview}`, lines 152–188),
  Section 3 (`\label{plane}`, lines 190–374), and Section 7 (`\label{remarks}`, line 618).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_17129

open Matrix
open scoped ENNReal

/-- Target area ("population") $p_R = r_R \frac{\sum_S \mathring{\mu}_S}{\sum_S r_S}$ of region
$R$ obtained by normalizing positive region data $r_R$ to the total initial area. -/
noncomputable def desiredArea {ιR : Type*} [Fintype ιR] (r μ₀ : ιR → ℝ) (R : ιR) : ℝ :=
  r R * (∑ S : ιR, μ₀ S) / (∑ S : ιR, r S)

lemma desiredArea_def {ιR : Type*} [Fintype ιR] (r μ₀ : ιR → ℝ) (R : ιR) :
    desiredArea r μ₀ R = r R * (∑ S : ιR, μ₀ S) / (∑ S : ιR, r S) := by
  unfold desiredArea; rfl

/-- Total desired area equals total initial area whenever the sum of raw region values is
nonzero. -/
theorem sum_desiredArea {ιR : Type*} [Fintype ιR] (r μ₀ : ιR → ℝ) (hr : ∑ S : ιR, r S ≠ 0) :
    ∑ R : ιR, desiredArea r μ₀ R = ∑ S : ιR, μ₀ S := by
  simp only [desiredArea_def, mul_div_assoc, ← Finset.sum_mul]
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hr]

/-- Desired area $p_R$ is strictly positive whenever $r_R > 0$, total initial area is positive,
and the total raw data sum is positive. -/
theorem desiredArea_pos {ιR : Type*} [Fintype ιR] {r μ₀ : ιR → ℝ} {R : ιR}
    (hrR : 0 < r R) (hμ : 0 < ∑ S : ιR, μ₀ S) (hr : 0 < ∑ S : ιR, r S) :
    0 < desiredArea r μ₀ R :=
  div_pos (mul_pos hrR hμ) hr

/-- Total land portion $\overline{\psi}_T = \sum_{R \in \mathcal{R}} \psi_{R,T}$ of triangle
$T$. -/
def landPortion {ιR ιT : Type*} [Fintype ιR] (ψ : ιR → ιT → ℝ) (t : ιT) : ℝ :=
  ∑ R : ιR, ψ R t

lemma landPortion_def {ιR ιT : Type*} [Fintype ιR] (ψ : ιR → ιT → ℝ) (t : ιT) :
    landPortion ψ t = ∑ R : ιR, ψ R t := by
  unfold landPortion; rfl

/-- Geometric area portion $\psi_{R,T} = \frac{\mathrm{area}(R \cap T)}{\mathrm{area}(T)}$
that a planar region $R$ occupies inside a triangle $T$, defined using canonical Lebesgue
measure on $\mathbb{R}^2$. -/
noncomputable def regionPortion (Rset Tset : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  MeasureTheory.volume.real (Rset ∩ Tset) / MeasureTheory.volume.real Tset

lemma regionPortion_def (Rset Tset : Set (EuclideanSpace ℝ (Fin 2))) :
    regionPortion Rset Tset =
      MeasureTheory.volume.real (Rset ∩ Tset) / MeasureTheory.volume.real Tset := by
  unfold regionPortion; rfl

lemma regionPortion_nonneg (Rset Tset : Set (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ regionPortion Rset Tset :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Any invertible affine map $f : \mathbb{R}^2 \to \mathbb{R}^2$ ($\det f_{\mathrm{lin}} \ne 0$)
preserves the area portion $\psi_{R,T} = \mathrm{area}(R \cap T) / \mathrm{area}(T)$ of every
region inside every triangle. -/
theorem regionPortion_affine_invariant
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hf : LinearMap.det f.linear ≠ 0) (Rset Tset : Set (EuclideanSpace ℝ (Fin 2))) :
    regionPortion (f '' Rset) (f '' Tset) = regionPortion Rset Tset := by
  have hlin_inj : Function.Injective f.linear :=
    (LinearMap.equivOfDetNeZero f.linear hf).injective
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hfx : f x = f.linear x + f 0 := congrFun (AffineMap.decomp f) x
    have hfy : f y = f.linear y + f 0 := congrFun (AffineMap.decomp f) y
    rw [hfx, hfy] at hxy
    exact hlin_inj (add_right_cancel hxy)
  have hvol : ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
      MeasureTheory.volume.real (f '' S) =
        |LinearMap.det f.linear| * MeasureTheory.volume.real S := by
    intro S
    rw [MeasureTheory.Measure.real, MeasureTheory.Measure.addHaar_image_affineMap,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  rw [regionPortion_def, regionPortion_def, ← Set.image_inter hf_inj, hvol (Rset ∩ Tset),
    hvol Tset, mul_div_mul_left _ _ (abs_ne_zero.mpr hf)]

/-- $2 \times 2$ matrix $G = [\mathbf{b} - \mathbf{a} \mid \mathbf{c} - \mathbf{a}]$ whose
columns are the transformed planar edge vectors of triangle $(\mathbf{a}, \mathbf{b},
\mathbf{c})$. -/
noncomputable def edgeMatrix2D (a b c : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![b 0 - a 0, c 0 - a 0; b 1 - a 1, c 1 - a 1]

lemma edgeMatrix2D_def (a b c : EuclideanSpace ℝ (Fin 2)) :
    edgeMatrix2D a b c = !![b 0 - a 0, c 0 - a 0; b 1 - a 1, c 1 - a 1] := by
  unfold edgeMatrix2D; rfl

@[simp]
lemma edgeMatrix2D_apply_zero_zero (a b c : EuclideanSpace ℝ (Fin 2)) :
    edgeMatrix2D a b c 0 0 = b 0 - a 0 := by
  unfold edgeMatrix2D; rfl

@[simp]
lemma edgeMatrix2D_apply_zero_one (a b c : EuclideanSpace ℝ (Fin 2)) :
    edgeMatrix2D a b c 0 1 = c 0 - a 0 := by
  unfold edgeMatrix2D; rfl

@[simp]
lemma edgeMatrix2D_apply_one_zero (a b c : EuclideanSpace ℝ (Fin 2)) :
    edgeMatrix2D a b c 1 0 = b 1 - a 1 := by
  unfold edgeMatrix2D; rfl

@[simp]
lemma edgeMatrix2D_apply_one_one (a b c : EuclideanSpace ℝ (Fin 2)) :
    edgeMatrix2D a b c 1 1 = c 1 - a 1 := by
  unfold edgeMatrix2D; rfl

/-- $2 \times 2$ initial edge matrix $\mathring{G}$ obtained by expressing
$\mathring{\mathbf{b}} - \mathring{\mathbf{a}}$ and
$\mathring{\mathbf{c}} - \mathring{\mathbf{a}}$ in an orthonormal basis
$(\mathcal{B}_1, \mathcal{B}_2)$ parallel to the initial 3D triangle. -/
noncomputable def initEdgeMatrix (b₁ b₂ a₀ b₀ c₀ : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![inner ℝ (b₀ - a₀) b₁, inner ℝ (c₀ - a₀) b₁;
     inner ℝ (b₀ - a₀) b₂, inner ℝ (c₀ - a₀) b₂]

lemma initEdgeMatrix_def (b₁ b₂ a₀ b₀ c₀ : EuclideanSpace ℝ (Fin 3)) :
    initEdgeMatrix b₁ b₂ a₀ b₀ c₀ =
      !![inner ℝ (b₀ - a₀) b₁, inner ℝ (c₀ - a₀) b₁;
         inner ℝ (b₀ - a₀) b₂, inner ℝ (c₀ - a₀) b₂] := by
  unfold initEdgeMatrix; rfl

/-- $2 \times 2$ special orthogonal change-of-basis matrix
$\begin{bmatrix} \cos\theta & \sin\theta \\ -\sin\theta & \cos\theta \end{bmatrix} \in
\mathrm{SO}(2)$ corresponding to rotating an orthonormal tangent basis $(\mathcal{B}_1,
\mathcal{B}_2)$ by angle $\theta$. -/
noncomputable def basisRotation2D (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨!![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ], by
    rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
    refine ⟨rfl, by ring, ?_⟩
    simpa [sq] using Real.cos_sq_add_sin_sq θ⟩

lemma basisRotation2D_coe (θ : ℝ) :
    (basisRotation2D θ).1 = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := by
  unfold basisRotation2D; rfl

/-- Rotating the orthonormal tangent basis $(\mathcal{B}_1, \mathcal{B}_2)$ in-plane by $\theta$
left-multiplies $\mathring{G}$ by `basisRotation2D θ` $\in \mathrm{SO}(2)$. -/
theorem initEdgeMatrix_rot (θ : ℝ) (b₁ b₂ a₀ b₀ c₀ : EuclideanSpace ℝ (Fin 3)) :
    initEdgeMatrix (Real.cos θ • b₁ + Real.sin θ • b₂)
      (-Real.sin θ • b₁ + Real.cos θ • b₂) a₀ b₀ c₀ =
      (basisRotation2D θ).1 * initEdgeMatrix b₁ b₂ a₀ b₀ c₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [initEdgeMatrix_def, basisRotation2D_coe, Matrix.mul_apply, Fin.sum_univ_two,
      inner_add_right, inner_smul_right]

/-- $2 \times 2$ affine transformation matrix $K = G \mathring{G}^{-1}$. -/
noncomputable def triangleAffineMatrix (G₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (a b c : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  edgeMatrix2D a b c * G₀⁻¹

lemma triangleAffineMatrix_def (G₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (a b c : EuclideanSpace ℝ (Fin 2)) :
    triangleAffineMatrix G₀ a b c = edgeMatrix2D a b c * G₀⁻¹ := by
  unfold triangleAffineMatrix; rfl

/-- Left-multiplying $\mathring{G}$ by $R \in \mathrm{SO}(2)$ right-multiplies
$K = G \mathring{G}^{-1}$ by $R^{-1} \in \mathrm{SO}(2)$. -/
theorem triangleAffineMatrix_mul_so2_left (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (a b c : EuclideanSpace ℝ (Fin 2)) :
    triangleAffineMatrix (R.1 * G₀) a b c = triangleAffineMatrix G₀ a b c * (R⁻¹).1 := by
  have hR_inv : R.1⁻¹ = (R⁻¹).1 := by
    have hRorth : (R⁻¹).1 * R.1 = 1 := by
      have h := (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
      rw [Matrix.mem_orthogonalGroup_iff'] at h
      exact h
    have hRdet : IsUnit R.1.det := by
      rw [(Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2]
      exact isUnit_one
    calc
      R.1⁻¹ = 1 * R.1⁻¹ := (one_mul _).symm
      _ = ((R⁻¹).1 * R.1) * R.1⁻¹ := by rw [hRorth]
      _ = (R⁻¹).1 * (R.1 * R.1⁻¹) := Matrix.mul_assoc _ _ _
      _ = (R⁻¹).1 * 1 := by rw [Matrix.mul_nonsing_inv _ hRdet]
      _ = (R⁻¹).1 := mul_one _
  rw [triangleAffineMatrix_def, triangleAffineMatrix_def, Matrix.mul_inv_rev, Matrix.mul_assoc,
    hR_inv]

/-- Rotating the orthonormal tangent basis $(\mathcal{B}_1, \mathcal{B}_2)$ in-plane by $\theta$
right-multiplies the triangle Jacobian $K$ by `(basisRotation2D θ)⁻¹` $\in \mathrm{SO}(2)$. -/
theorem triangleAffineMatrix_rot (θ : ℝ) (b₁ b₂ a₀ b₀ c₀ : EuclideanSpace ℝ (Fin 3))
    (a b c : EuclideanSpace ℝ (Fin 2)) :
    triangleAffineMatrix
      (initEdgeMatrix (Real.cos θ • b₁ + Real.sin θ • b₂)
        (-Real.sin θ • b₁ + Real.cos θ • b₂) a₀ b₀ c₀) a b c =
      triangleAffineMatrix (initEdgeMatrix b₁ b₂ a₀ b₀ c₀) a b c * ((basisRotation2D θ)⁻¹).1 := by
  rw [initEdgeMatrix_rot, triangleAffineMatrix_mul_so2_left]

/-- Determinant of $K$ is invariant under rotating the initial orthonormal basis
$(\mathcal{B}_1, \mathcal{B}_2)$. -/
theorem triangleAffineMatrix_det_rot (θ : ℝ) (b₁ b₂ a₀ b₀ c₀ : EuclideanSpace ℝ (Fin 3))
    (a b c : EuclideanSpace ℝ (Fin 2)) :
    (triangleAffineMatrix
      (initEdgeMatrix (Real.cos θ • b₁ + Real.sin θ • b₂)
        (-Real.sin θ • b₁ + Real.cos θ • b₂) a₀ b₀ c₀) a b c).det =
      (triangleAffineMatrix (initEdgeMatrix b₁ b₂ a₀ b₀ c₀) a b c).det := by
  rw [triangleAffineMatrix_rot, Matrix.det_mul,
    (Matrix.mem_specialOrthogonalGroup_iff.mp ((basisRotation2D θ)⁻¹).2).2, mul_one]

/-- Shape distortion of $K$ is invariant under rotating the initial orthonormal basis
$(\mathcal{B}_1, \mathcal{B}_2)$. -/
theorem shapeDistortion_triangleAffineMatrix_rot (θ : ℝ) (b₁ b₂ a₀ b₀ c₀ : EuclideanSpace ℝ (Fin 3))
    (a b c : EuclideanSpace ℝ (Fin 2)) :
    shapeDistortion (triangleAffineMatrix
      (initEdgeMatrix (Real.cos θ • b₁ + Real.sin θ • b₂)
        (-Real.sin θ • b₁ + Real.cos θ • b₂) a₀ b₀ c₀) a b c) =
      shapeDistortion (triangleAffineMatrix (initEdgeMatrix b₁ b₂ a₀ b₀ c₀) a b c) := by
  rw [triangleAffineMatrix_rot, shapeDistortion_mul_so2_right]

/-- Scale distortion of $K$ is invariant under rotating the initial orthonormal basis
$(\mathcal{B}_1, \mathcal{B}_2)$. -/
theorem scaleDistortion_triangleAffineMatrix_rot (s θ : ℝ)
    (b₁ b₂ a₀ b₀ c₀ : EuclideanSpace ℝ (Fin 3)) (a b c : EuclideanSpace ℝ (Fin 2)) :
    scaleDistortion s (triangleAffineMatrix
      (initEdgeMatrix (Real.cos θ • b₁ + Real.sin θ • b₂)
        (-Real.sin θ • b₁ + Real.cos θ • b₂) a₀ b₀ c₀) a b c) =
      scaleDistortion s (triangleAffineMatrix (initEdgeMatrix b₁ b₂ a₀ b₀ c₀) a b c) := by
  rw [triangleAffineMatrix_rot, scaleDistortion_mul_so2_right]

/-- Initial signed triangle area $\mathring{m} = \frac{1}{2} \det \mathring{G}$. -/
noncomputable def initTriangleArea (G₀ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) * G₀.det

lemma initTriangleArea_def (G₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    initTriangleArea G₀ = (1 / 2 : ℝ) * G₀.det := by
  unfold initTriangleArea; rfl

/-- Initial signed triangle area $\mathring{m}$ is invariant under rotating the orthonormal
tangent basis $(\mathcal{B}_1, \mathcal{B}_2)$. -/
theorem initTriangleArea_rot (θ : ℝ) (b₁ b₂ a₀ b₀ c₀ : EuclideanSpace ℝ (Fin 3)) :
    initTriangleArea (initEdgeMatrix (Real.cos θ • b₁ + Real.sin θ • b₂)
      (-Real.sin θ • b₁ + Real.cos θ • b₂) a₀ b₀ c₀) =
      initTriangleArea (initEdgeMatrix b₁ b₂ a₀ b₀ c₀) := by
  rw [initTriangleArea_def, initTriangleArea_def, initEdgeMatrix_rot, Matrix.det_mul,
    (Matrix.mem_specialOrthogonalGroup_iff.mp (basisRotation2D θ).2).2, one_mul]

/-- Transformed signed triangle area $m = \frac{1}{2} \det G$. -/
noncomputable def transformedTriangleArea (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (edgeMatrix2D a b c).det

lemma transformedTriangleArea_def (a b c : EuclideanSpace ℝ (Fin 2)) :
    transformedTriangleArea a b c = (1 / 2 : ℝ) * (edgeMatrix2D a b c).det := by
  unfold transformedTriangleArea; rfl

/-- Transformed area relates to initial area by $m = \mathring{m} \det K$ whenever
$\det \mathring{G} \ne 0$. -/
theorem transformedTriangleArea_eq_mul_det {G₀ : Matrix (Fin 2) (Fin 2) ℝ} (hG₀ : G₀.det ≠ 0)
    (a b c : EuclideanSpace ℝ (Fin 2)) :
    transformedTriangleArea a b c = initTriangleArea G₀ * (triangleAffineMatrix G₀ a b c).det := by
  rw [transformedTriangleArea_def, initTriangleArea_def, triangleAffineMatrix_def,
    Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have h1 : (1 / 2 : ℝ) * G₀.det * ((edgeMatrix2D a b c).det * G₀.det⁻¹) =
      (1 / 2 : ℝ) * (edgeMatrix2D a b c).det * (G₀.det * G₀.det⁻¹) := by ring
  rw [h1, mul_inv_cancel₀ hG₀, mul_one]

/-- Initial area $\mathring{\mu}_R = \sum_{T \in \mathcal{T}} \psi_{R,T} \mathring{m}_T$ of
region $R$. -/
def initRegionArea {ιR ιT : Type*} [Fintype ιT] (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (R : ιR) : ℝ :=
  ∑ t : ιT, ψ R t * m₀ t

lemma initRegionArea_def {ιR ιT : Type*} [Fintype ιT]
    (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (R : ιR) :
    initRegionArea ψ m₀ R = ∑ t : ιT, ψ R t * m₀ t := by
  unfold initRegionArea; rfl

/-- Intended scale $s_T = \sum_{R \in \mathcal{R}} \frac{\psi_{R,T}}{\overline{\psi}_T}
\frac{p_R}{\mathring{\mu}_R}$ on land-intersecting triangles ($\overline{\psi}_T > 0$). -/
noncomputable def intendedScale {ιR ιT : Type*} [Fintype ιR]
    (ψ : ιR → ιT → ℝ) (p μ₀ : ιR → ℝ) (t : ιT) : ℝ :=
  ∑ R : ιR, (ψ R t / landPortion ψ t) * (p R / μ₀ R)

lemma intendedScale_def {ιR ιT : Type*} [Fintype ιR]
    (ψ : ιR → ιT → ℝ) (p μ₀ : ιR → ℝ) (t : ιT) :
    intendedScale ψ p μ₀ t = ∑ R : ιR, (ψ R t / landPortion ψ t) * (p R / μ₀ R) := by
  unfold intendedScale; rfl

/-- If triangle $t$ lies completely inside a single region $R_0$, its intended scale reduces to
$p_{R_0} / \mathring{\mu}_{R_0}$. -/
theorem intendedScale_single_region {ιR ιT : Type*} [Fintype ιR]
    (ψ : ιR → ιT → ℝ) (p μ₀ : ιR → ℝ) (t : ιT) (R₀ : ιR)
    (h1 : ψ R₀ t = 1) (h0 : ∀ R : ιR, R ≠ R₀ → ψ R t = 0) :
    intendedScale ψ p μ₀ t = p R₀ / μ₀ R₀ := by
  classical
  have hland : landPortion ψ t = 1 := by
    rw [landPortion_def, Finset.sum_eq_single R₀]
    · exact h1
    · intro R _ hne
      exact h0 R hne
    · intro hmem
      exact absurd (Finset.mem_univ R₀) hmem
  rw [intendedScale_def, Finset.sum_eq_single R₀]
  · simp [h1, hland]
  · intro R _ hne
    simp [h0 R hne]
  · intro hmem
    exact absurd (Finset.mem_univ R₀) hmem

/-- Intended scale $s_T$ is strictly positive on any land-intersecting triangle
($\overline{\psi}_T > 0$) when $\psi_{R,T} \ge 0$ and $p_R / \mathring{\mu}_R > 0$. -/
theorem intendedScale_pos {ιR ιT : Type*} [Fintype ιR]
    {ψ : ιR → ιT → ℝ} {p μ₀ : ιR → ℝ} {t : ιT}
    (hland : 0 < landPortion ψ t) (hψ : ∀ R : ιR, 0 ≤ ψ R t)
    (hratio : ∀ R : ιR, 0 < p R / μ₀ R) :
    0 < intendedScale ψ p μ₀ t := by
  have hex : ∃ R₀ ∈ (Finset.univ : Finset ιR), 0 < ψ R₀ t := by
    by_contra hall
    push Not at hall
    have hle : landPortion ψ t ≤ 0 := Finset.sum_nonpos fun R _ ↦ hall R (Finset.mem_univ R)
    linarith
  obtain ⟨R₀, _, hR₀⟩ := hex
  rw [intendedScale_def]
  refine Finset.sum_pos' (fun R _ ↦ ?_) ⟨R₀, Finset.mem_univ R₀, ?_⟩
  · exact mul_nonneg (div_nonneg (hψ R) hland.le) (hratio R).le
  · exact mul_pos (div_pos hR₀ hland) (hratio R₀)

/-- Land presence weight $\alpha^{\mathrm{land}}_T$ ($1$ if $\overline{\psi}_T > 0$, $0.1$
otherwise). -/
noncomputable def landWeight {ιR ιT : Type*} [Fintype ιR] (ψ : ιR → ιT → ℝ) (t : ιT) : ℝ := by
  classical
  exact if 0 < landPortion ψ t then 1 else (1 / 10 : ℝ)

lemma landWeight_pos {ιR ιT : Type*} [Fintype ιR] (ψ : ιR → ιT → ℝ) (t : ιT) :
    0 < landWeight ψ t := by
  classical
  unfold landWeight
  split_ifs <;> norm_num

/-- Density weight $\alpha^{\mathrm{density}}_T = 0.2 + 0.8 s_T$. -/
noncomputable def densityWeight (s : ℝ) : ℝ :=
  (1 / 5 : ℝ) + (4 / 5 : ℝ) * s

lemma densityWeight_def (s : ℝ) :
    densityWeight s = (1 / 5 : ℝ) + (4 / 5 : ℝ) * s := by
  unfold densityWeight; rfl

lemma densityWeight_pos {s : ℝ} (hs : 0 ≤ s) : 0 < densityWeight s := by
  rw [densityWeight_def]
  linarith

/-- Default overall shape weight $\alpha^{\mathrm{shape}} = 0.5$. -/
noncomputable def alphaShapeDefault : ℝ := 1 / 2

/-- Default overall scale weight $\alpha^{\mathrm{scale}} = 0.2$. -/
noncomputable def alphaScaleDefault : ℝ := 1 / 5

/-- Triangle shape weight $w^{\mathrm{shape}}_T = \alpha^{\mathrm{shape}}
\alpha^{\mathrm{land}}_T \alpha^{\mathrm{density}}_T$. -/
noncomputable def wShape (αShape αLand αDensity : ℝ) : ℝ :=
  αShape * αLand * αDensity

lemma wShape_def (αShape αLand αDensity : ℝ) :
    wShape αShape αLand αDensity = αShape * αLand * αDensity := by
  unfold wShape; rfl

theorem wShape_pos {αShape αLand αDensity : ℝ}
    (hα : 0 < αShape) (hL : 0 < αLand) (hD : 0 < αDensity) :
    0 < wShape αShape αLand αDensity := by
  rw [wShape_def]
  exact mul_pos (mul_pos hα hL) hD

/-- Triangle scale weight $w^{\mathrm{scale}}_T = \alpha^{\mathrm{scale}}
\alpha^{\mathrm{land}}_T \alpha^{\mathrm{density}}_T$. -/
noncomputable def wScale (αScale αLand αDensity : ℝ) : ℝ :=
  αScale * αLand * αDensity

lemma wScale_def (αScale αLand αDensity : ℝ) :
    wScale αScale αLand αDensity = αScale * αLand * αDensity := by
  unfold wScale; rfl

theorem wScale_pos {αScale αLand αDensity : ℝ}
    (hα : 0 < αScale) (hL : 0 < αLand) (hD : 0 < αDensity) :
    0 < wScale αScale αLand αDensity := by
  rw [wScale_def]
  exact mul_pos (mul_pos hα hL) hD

/-- Transformed area $\mu_R = \sum_{T \in \mathcal{T}} \psi_{R,T} \mathring{m}_T \det K_T$ of
region $R$. -/
def transformedArea {ιR ιT : Type*} [Fintype ιT]
    (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) (R : ιR) : ℝ :=
  ∑ t : ιT, ψ R t * m₀ t * (K t).det

lemma transformedArea_def {ιR ιT : Type*} [Fintype ιT]
    (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) (R : ιR) :
    transformedArea ψ m₀ K R = ∑ t : ιT, ψ R t * m₀ t * (K t).det := by
  unfold transformedArea; rfl

/-- Cartographic area error $\varepsilon_R = \mu_R - p_R$ of region $R$. -/
def regionError {ιR ιT : Type*} [Fintype ιT]
    (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) (R : ιR) : ℝ :=
  transformedArea ψ m₀ K R - p R

lemma regionError_def {ιR ιT : Type*} [Fintype ιT]
    (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) (R : ιR) :
    regionError ψ m₀ p K R = transformedArea ψ m₀ K R - p R := by
  unfold regionError; rfl

/-- Total cartographic error $\mathcal{E} = \sum_{R \in \mathcal{R}} w^{\mathrm{error}}_R
\varepsilon_R^2$. -/
def cartographicError {ιR ιT : Type*} [Fintype ιR] [Fintype ιT]
    (wErr : ιR → ℝ) (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ R : ιR, wErr R * regionError ψ m₀ p K R ^ 2

lemma cartographicError_def {ιR ιT : Type*} [Fintype ιR] [Fintype ιT]
    (wErr : ιR → ℝ) (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) :
    cartographicError wErr ψ m₀ p K = ∑ R : ιR, wErr R * regionError ψ m₀ p K R ^ 2 := by
  unfold cartographicError; rfl

/-- Cartographic error is nonnegative when all region weights $w^{\mathrm{error}}_R > 0$. -/
theorem cartographicError_nonneg {ιR ιT : Type*} [Fintype ιR] [Fintype ιT]
    {wErr : ιR → ℝ} (hw : ∀ R : ιR, 0 < wErr R) (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ cartographicError wErr ψ m₀ p K := by
  refine Finset.sum_nonneg fun R _ ↦ ?_
  exact mul_nonneg (hw R).le (sq_nonneg _)

/-- Total cartographic error attains its minimum $0$ if and only if $\mu_R = p_R$ for every
region $R$. -/
theorem cartographicError_eq_zero_iff {ιR ιT : Type*} [Fintype ιR] [Fintype ιT]
    {wErr : ιR → ℝ} (hw : ∀ R : ιR, 0 < wErr R) (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) :
    cartographicError wErr ψ m₀ p K = 0 ↔ ∀ R : ιR, transformedArea ψ m₀ K R = p R := by
  rw [cartographicError_def, Finset.sum_eq_zero_iff_of_nonneg (fun R _ ↦
    mul_nonneg (hw R).le (sq_nonneg _))]
  constructor
  · intro h R
    have hR := h R (Finset.mem_univ R)
    rcases mul_eq_zero.mp hR with hw0 | hsq0
    · exact absurd hw0 (hw R).ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro h R _
    simp [regionError_def, h R]

/-- Real-valued total distortion $\sum_{T \in \mathcal{T}} \mathring{m}_T (w^{\mathrm{shape}}_T
d^{\mathrm{shape}}_T + w^{\mathrm{scale}}_T d^{\mathrm{scale}}_T)$ on the orientation-preserving
locus. -/
noncomputable def planeDistortionReal {ιT : Type*} [Fintype ιT]
    (m₀ wShp wScl s : ιT → ℝ) (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ t : ιT, m₀ t * (wShp t * shapeDistortionReal (K t) + wScl t * scaleDistortionReal (s t) (K t))

lemma planeDistortionReal_def {ιT : Type*} [Fintype ιT]
    (m₀ wShp wScl s : ιT → ℝ) (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) :
    planeDistortionReal m₀ wShp wScl s K =
      ∑ t : ιT, m₀ t *
        (wShp t * shapeDistortionReal (K t) + wScl t * scaleDistortionReal (s t) (K t)) := by
  unfold planeDistortionReal; rfl

/-- Extended-real total distortion $\mathcal{D} \in \mathbb{R}_{\ge 0}^\infty$ taking the value
$\infty$ whenever any triangle flips ($\det K_T \le 0$). -/
noncomputable def planeDistortion {ιT : Type*} [Fintype ιT]
    (m₀ wShp wScl s : ιT → ℝ) (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) : ENNReal :=
  ∑ t : ιT, ENNReal.ofReal (m₀ t) *
    (ENNReal.ofReal (wShp t) * shapeDistortion (K t) +
     ENNReal.ofReal (wScl t) * scaleDistortion (s t) (K t))

lemma planeDistortion_def {ιT : Type*} [Fintype ιT]
    (m₀ wShp wScl s : ιT → ℝ) (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) :
    planeDistortion m₀ wShp wScl s K =
      ∑ t : ιT, ENNReal.ofReal (m₀ t) *
        (ENNReal.ofReal (wShp t) * shapeDistortion (K t) +
         ENNReal.ofReal (wScl t) * scaleDistortion (s t) (K t)) := by
  unfold planeDistortion; rfl

/-- Real-valued total cost $\mathcal{C} = W^{\mathrm{error}} \mathcal{E} +
W^{\mathrm{dist}} \mathcal{D}$ on the orientation-preserving locus. -/
noncomputable def planeCostReal {ιR ιT : Type*} [Fintype ιR] [Fintype ιT]
    (WErr WDist : ℝ) (wErr : ιR → ℝ) (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (wShp wScl s : ιT → ℝ) (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  WErr * cartographicError wErr ψ m₀ p K + WDist * planeDistortionReal m₀ wShp wScl s K

lemma planeCostReal_def {ιR ιT : Type*} [Fintype ιR] [Fintype ιT]
    (WErr WDist : ℝ) (wErr : ιR → ℝ) (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (wShp wScl s : ιT → ℝ) (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) :
    planeCostReal WErr WDist wErr ψ m₀ p wShp wScl s K =
      WErr * cartographicError wErr ψ m₀ p K + WDist * planeDistortionReal m₀ wShp wScl s K := by
  unfold planeCostReal; rfl

/-- Extended-real total plane cartogram cost $\mathcal{C}(\mathcal{V}) =
W^{\mathrm{error}} \mathcal{E}(\mathcal{V}) + W^{\mathrm{dist}} \mathcal{D}(\mathcal{V}) \in
[0, \infty]$ taking the value $\infty$ on flipped or degenerate triangles. -/
noncomputable def planeCost {ιR ιT : Type*} [Fintype ιR] [Fintype ιT]
    (WErr WDist : ℝ) (wErr : ιR → ℝ) (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (wShp wScl s : ιT → ℝ) (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal WErr * ENNReal.ofReal (cartographicError wErr ψ m₀ p K) +
    ENNReal.ofReal WDist * planeDistortion m₀ wShp wScl s K

lemma planeCost_def {ιR ιT : Type*} [Fintype ιR] [Fintype ιT]
    (WErr WDist : ℝ) (wErr : ιR → ℝ) (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (wShp wScl s : ιT → ℝ) (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) :
    planeCost WErr WDist wErr ψ m₀ p wShp wScl s K =
      ENNReal.ofReal WErr * ENNReal.ofReal (cartographicError wErr ψ m₀ p K) +
        ENNReal.ofReal WDist * planeDistortion m₀ wShp wScl s K := by
  unfold planeCost; rfl

private lemma continuous_triangleAffineMatrix {ιV : Type*}
    (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 3 → ιV) :
    Continuous (fun V : ιV → EuclideanSpace ℝ (Fin 2) ↦
      triangleAffineMatrix G₀ (V (T 0)) (V (T 1)) (V (T 2))) := by
  have hG : Continuous (fun V : ιV → EuclideanSpace ℝ (Fin 2) ↦
      edgeMatrix2D (V (T 0)) (V (T 1)) (V (T 2))) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [edgeMatrix2D_def, Matrix.of_apply] <;>
      fun_prop
  exact hG.mul continuous_const

private lemma continuous_finset_sum {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The extended-real plane cartogram cost $\mathcal{C}(\mathcal{V})$ is continuous as a
function of the planar vertex array $\mathcal{V}$ into $[0, \infty]$ (`ℝ≥0∞`), including at
configurations where triangles collapse or flip ($\mathcal{C}(\mathcal{V}^*) = \infty$). -/
theorem continuous_planeCost {ιV ιR ιT : Type*} [Fintype ιR] [Fintype ιT]
    (G₀ : ιT → Matrix (Fin 2) (Fin 2) ℝ) (T : ιT → Fin 3 → ιV)
    {WErr WDist : ℝ} (hWDist : 0 < WDist) (wErr : ιR → ℝ) (ψ : ιR → ιT → ℝ)
    {m₀ wShp wScl s : ιT → ℝ} (p : ιR → ℝ)
    (hm₀ : ∀ t : ιT, 0 < m₀ t) (hwShp : ∀ t : ιT, 0 ≤ wShp t)
    (hwScl : ∀ t : ιT, 0 < wScl t) (hs : ∀ t : ιT, 0 < s t) :
    Continuous (fun V : ιV → EuclideanSpace ℝ (Fin 2) ↦
      planeCost WErr WDist wErr ψ m₀ p wShp wScl s
        (fun t ↦ triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2)))) := by
  have hK : ∀ t : ιT, Continuous (fun V : ιV → EuclideanSpace ℝ (Fin 2) ↦
      triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2))) :=
    fun t ↦ continuous_triangleAffineMatrix (G₀ t) (T t)
  have herr_real : Continuous (fun V : ιV → EuclideanSpace ℝ (Fin 2) ↦
      cartographicError wErr ψ m₀ p
        (fun t ↦ triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2)))) := by
    refine continuous_finset_sum Finset.univ fun R _ ↦ ?_
    refine continuous_const.mul (Continuous.pow ?_ 2)
    refine (continuous_finset_sum Finset.univ fun t _ ↦ ?_).sub continuous_const
    exact continuous_const.mul (hK t).matrix_det
  have herr : Continuous (fun V : ιV → EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal WErr * ENNReal.ofReal (cartographicError wErr ψ m₀ p
        (fun t ↦ triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2))))) := by
    rw [continuous_iff_continuousAt]
    intro V
    exact ENNReal.Tendsto.const_mul
      (ENNReal.continuous_ofReal.continuousAt.comp herr_real.continuousAt)
      (Or.inr ENNReal.ofReal_ne_top)
  have hdist_term : ∀ t : ιT, Continuous (fun V : ιV → EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (m₀ t) *
        (ENNReal.ofReal (wShp t) *
            shapeDistortion (triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2))) +
         ENNReal.ofReal (wScl t) *
            scaleDistortion (s t)
              (triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2))))) := by
    intro t
    have _ := hm₀ t
    have ht := (continuous_shapeScaleDistortion (hwShp t) (hwScl t) (hs t)).comp (hK t)
    rw [continuous_iff_continuousAt]
    intro V
    exact ENNReal.Tendsto.const_mul ht.continuousAt (Or.inr ENNReal.ofReal_ne_top)
  have hdist_sum : Continuous (fun V : ιV → EuclideanSpace ℝ (Fin 2) ↦
      planeDistortion m₀ wShp wScl s
        (fun t ↦ triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2)))) :=
    continuous_finset_sum Finset.univ fun t _ ↦ hdist_term t
  have hdist : Continuous (fun V : ιV → EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal WDist * planeDistortion m₀ wShp wScl s
        (fun t ↦ triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2)))) := by
    have _ := hWDist
    rw [continuous_iff_continuousAt]
    intro V
    exact ENNReal.Tendsto.const_mul hdist_sum.continuousAt (Or.inr ENNReal.ofReal_ne_top)
  exact herr.add hdist

/-- Extended-real positive-reciprocal barrier function $x \mapsto x^{-1}$ on $x > 0$ and
$\infty$ on $x \le 0$. -/
noncomputable def invPosENNReal (x : ℝ) : ℝ≥0∞ := by
  classical
  exact if 0 < x then ENNReal.ofReal x⁻¹ else ⊤

lemma invPosENNReal_of_pos {x : ℝ} (hx : 0 < x) :
    invPosENNReal x = ENNReal.ofReal x⁻¹ := by
  classical
  unfold invPosENNReal
  simp [hx]

lemma invPosENNReal_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    invPosENNReal x = ⊤ := by
  classical
  unfold invPosENNReal
  simp [not_lt.mpr hx]

@[simp]
lemma invPosENNReal_ne_top_iff {x : ℝ} : invPosENNReal x ≠ ⊤ ↔ 0 < x := by
  by_cases hx : 0 < x
  · simp [invPosENNReal_of_pos hx, hx]
  · simp [invPosENNReal_of_nonpos (not_lt.mp hx), hx]

private lemma continuous_invPosENNReal : Continuous invPosENNReal := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases lt_trichotomy 0 x₀ with hpos | hzero | hneg
  · have hmem : {x : ℝ | 0 < x} ∈ nhds x₀ := Ioi_mem_nhds hpos
    have hreal : ContinuousAt (fun x : ℝ ↦ ENNReal.ofReal x⁻¹) x₀ :=
      ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_inv₀ hpos.ne')
    exact hreal.congr (Filter.Eventually.mono hmem fun x hx ↦ (invPosENNReal_of_pos hx).symm)
  · have htop : invPosENNReal x₀ = ⊤ := invPosENNReal_of_nonpos (by linarith)
    rw [ContinuousAt, htop, ENNReal.tendsto_nhds_top_iff_nat]
    intro n
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hδ : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hpos_n
    have hev : ∀ᶠ x : ℝ in nhds x₀, x < ((n : ℝ) + 1)⁻¹ :=
      gt_mem_nhds (by linarith)
    filter_upwards [hev] with x hx
    by_cases hxpos : 0 < x
    · rw [invPosENNReal_of_pos hxpos]
      have hgt : (n : ℝ) < x⁻¹ := by
        have hlt : (n : ℝ) + 1 < x⁻¹ := (lt_inv_comm₀ hpos_n hxpos).mpr hx
        linarith
      rw [← ENNReal.ofReal_natCast n]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Nat.cast_nonneg n) hgt)).mpr hgt
    · rw [invPosENNReal_of_nonpos (not_lt.mp hxpos)]
      exact ENNReal.natCast_lt_top n
  · have hmem : {x : ℝ | x < 0} ∈ nhds x₀ := Iio_mem_nhds hneg
    have htop : invPosENNReal x₀ = ⊤ := invPosENNReal_of_nonpos hneg.le
    rw [ContinuousAt, htop]
    exact (tendsto_const_nhds (x := (⊤ : ℝ≥0∞))).congr'
      (Filter.Eventually.mono hmem fun x hx ↦ (invPosENNReal_of_nonpos hx.le).symm)

/-- Boundary self-intersection barrier $\delta^{\mathrm{boundary}}$ across the four boundary
quadrant sets $Q_0, Q_1, Q_2, Q_3$ relative to $\mathbf{p}^{\mathrm{north}}$ and
$\mathbf{p}^{\mathrm{south}}$, equal to $\infty$ if any boundary vertex crosses past its
corresponding pole's $x$-coordinate. -/
noncomputable def boundaryBarrier {ιV : Type*} (Q₀ Q₁ Q₂ Q₃ : Finset ιV)
    (pNorth pSouth : ιV) (V : ιV → EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  (∑ v ∈ Q₀, invPosENNReal (V v 0 - V pNorth 0)) +
  (∑ v ∈ Q₁, invPosENNReal (V pNorth 0 - V v 0)) +
  (∑ v ∈ Q₂, invPosENNReal (V pSouth 0 - V v 0)) +
  (∑ v ∈ Q₃, invPosENNReal (V v 0 - V pSouth 0))

lemma boundaryBarrier_def {ιV : Type*} (Q₀ Q₁ Q₂ Q₃ : Finset ιV)
    (pNorth pSouth : ιV) (V : ιV → EuclideanSpace ℝ (Fin 2)) :
    boundaryBarrier Q₀ Q₁ Q₂ Q₃ pNorth pSouth V =
      (∑ v ∈ Q₀, invPosENNReal (V v 0 - V pNorth 0)) +
      (∑ v ∈ Q₁, invPosENNReal (V pNorth 0 - V v 0)) +
      (∑ v ∈ Q₂, invPosENNReal (V pSouth 0 - V v 0)) +
      (∑ v ∈ Q₃, invPosENNReal (V v 0 - V pSouth 0)) := by
  unfold boundaryBarrier; rfl

/-- `boundaryBarrier` is finite if and only if every boundary quadrant vertex strictly maintains
its horizontal side relative to the North and South Poles. -/
theorem boundaryBarrier_ne_top_iff {ιV : Type*} (Q₀ Q₁ Q₂ Q₃ : Finset ιV)
    (pNorth pSouth : ιV) (V : ιV → EuclideanSpace ℝ (Fin 2)) :
    boundaryBarrier Q₀ Q₁ Q₂ Q₃ pNorth pSouth V ≠ ⊤ ↔
      (∀ v ∈ Q₀, V pNorth 0 < V v 0) ∧
      (∀ v ∈ Q₁, V v 0 < V pNorth 0) ∧
      (∀ v ∈ Q₂, V v 0 < V pSouth 0) ∧
      (∀ v ∈ Q₃, V pSouth 0 < V v 0) := by
  simp only [boundaryBarrier_def, ENNReal.add_ne_top, ENNReal.sum_ne_top,
    invPosENNReal_ne_top_iff, sub_pos, and_assoc]

/-- The polar self-intersection barrier $\delta^{\mathrm{boundary}}(\mathcal{V})$ is continuous
into $[0, \infty]$ (`ℝ≥0∞`), smoothly diverging to $\infty$ as any boundary vertex approaches its
pole's $x$-coordinate. -/
theorem continuous_boundaryBarrier {ιV : Type*} (Q₀ Q₁ Q₂ Q₃ : Finset ιV)
    (pNorth pSouth : ιV) :
    Continuous (boundaryBarrier Q₀ Q₁ Q₂ Q₃ pNorth pSouth) := by
  have hx : ∀ v : ιV, Continuous (fun V : ιV → EuclideanSpace ℝ (Fin 2) ↦ V v 0) :=
    fun v ↦ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp (continuous_apply v)
  have h0 : Continuous (fun V : ιV → EuclideanSpace ℝ (Fin 2) ↦
      ∑ v ∈ Q₀, invPosENNReal (V v 0 - V pNorth 0)) :=
    continuous_finset_sum Q₀ fun v _ ↦ continuous_invPosENNReal.comp ((hx v).sub (hx pNorth))
  have h1 : Continuous (fun V : ιV → EuclideanSpace ℝ (Fin 2) ↦
      ∑ v ∈ Q₁, invPosENNReal (V pNorth 0 - V v 0)) :=
    continuous_finset_sum Q₁ fun v _ ↦ continuous_invPosENNReal.comp ((hx pNorth).sub (hx v))
  have h2 : Continuous (fun V : ιV → EuclideanSpace ℝ (Fin 2) ↦
      ∑ v ∈ Q₂, invPosENNReal (V pSouth 0 - V v 0)) :=
    continuous_finset_sum Q₂ fun v _ ↦ continuous_invPosENNReal.comp ((hx pSouth).sub (hx v))
  have h3 : Continuous (fun V : ιV → EuclideanSpace ℝ (Fin 2) ↦
      ∑ v ∈ Q₃, invPosENNReal (V v 0 - V pSouth 0)) :=
    continuous_finset_sum Q₃ fun v _ ↦ continuous_invPosENNReal.comp ((hx v).sub (hx pSouth))
  exact ((h0.add h1).add h2).add h3

/-- Modified plane distortion $\mathcal{D}(\mathcal{V}) + w^{\mathrm{boundary}}
\delta^{\mathrm{boundary}}$ incorporating the polar self-intersection barrier. -/
noncomputable def planeDistortionWithBoundary {ιV ιT : Type*} [Fintype ιT]
    (m₀ wShp wScl s : ιT → ℝ) (K : ιT → Matrix (Fin 2) (Fin 2) ℝ)
    (wBoundary : ℝ) (Q₀ Q₁ Q₂ Q₃ : Finset ιV) (pNorth pSouth : ιV)
    (V : ιV → EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  planeDistortion m₀ wShp wScl s K +
    ENNReal.ofReal wBoundary * boundaryBarrier Q₀ Q₁ Q₂ Q₃ pNorth pSouth V

lemma planeDistortionWithBoundary_def {ιV ιT : Type*} [Fintype ιT]
    (m₀ wShp wScl s : ιT → ℝ) (K : ιT → Matrix (Fin 2) (Fin 2) ℝ)
    (wBoundary : ℝ) (Q₀ Q₁ Q₂ Q₃ : Finset ιV) (pNorth pSouth : ιV)
    (V : ιV → EuclideanSpace ℝ (Fin 2)) :
    planeDistortionWithBoundary m₀ wShp wScl s K wBoundary Q₀ Q₁ Q₂ Q₃ pNorth pSouth V =
      planeDistortion m₀ wShp wScl s K +
        ENNReal.ofReal wBoundary * boundaryBarrier Q₀ Q₁ Q₂ Q₃ pNorth pSouth V := by
  unfold planeDistortionWithBoundary; rfl

/-- If two regions $R_1, R_2$ lie entirely inside a single mesh triangle $t_0$, any triangle-affine
transformation scales both regions' areas by the exact same factor $\det K_{t_0}$, so unequal
desired scale ratios $p_{R_1}/\mathring{\mu}_{R_1} \ne p_{R_2}/\mathring{\mu}_{R_2}$ cannot both
be achieved without subdividing $t_0$. -/
theorem single_triangle_subregion_impossibility {ιR ιT : Type*} [Fintype ιT]
    (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (K : ιT → Matrix (Fin 2) (Fin 2) ℝ) (t₀ : ιT) (R₁ R₂ : ιR)
    (hsupp₁ : ∀ t : ιT, t ≠ t₀ → ψ R₁ t = 0)
    (hsupp₂ : ∀ t : ιT, t ≠ t₀ → ψ R₂ t = 0)
    (hpos₁ : 0 < ψ R₁ t₀ * m₀ t₀)
    (hpos₂ : 0 < ψ R₂ t₀ * m₀ t₀)
    (hneq : p R₁ / initRegionArea ψ m₀ R₁ ≠ p R₂ / initRegionArea ψ m₀ R₂) :
    ¬ (transformedArea ψ m₀ K R₁ = p R₁ ∧ transformedArea ψ m₀ K R₂ = p R₂) := by
  classical
  have hinit₁ : initRegionArea ψ m₀ R₁ = ψ R₁ t₀ * m₀ t₀ := by
    rw [initRegionArea_def, Finset.sum_eq_single t₀]
    · intro t _ hne
      simp [hsupp₁ t hne]
    · intro hmem
      exact absurd (Finset.mem_univ t₀) hmem
  have hinit₂ : initRegionArea ψ m₀ R₂ = ψ R₂ t₀ * m₀ t₀ := by
    rw [initRegionArea_def, Finset.sum_eq_single t₀]
    · intro t _ hne
      simp [hsupp₂ t hne]
    · intro hmem
      exact absurd (Finset.mem_univ t₀) hmem
  have htrans₁ : transformedArea ψ m₀ K R₁ = initRegionArea ψ m₀ R₁ * (K t₀).det := by
    rw [transformedArea_def, Finset.sum_eq_single t₀]
    · rw [hinit₁]
    · intro t _ hne
      simp [hsupp₁ t hne]
    · intro hmem
      exact absurd (Finset.mem_univ t₀) hmem
  have htrans₂ : transformedArea ψ m₀ K R₂ = initRegionArea ψ m₀ R₂ * (K t₀).det := by
    rw [transformedArea_def, Finset.sum_eq_single t₀]
    · rw [hinit₂]
    · intro t _ hne
      simp [hsupp₂ t hne]
    · intro hmem
      exact absurd (Finset.mem_univ t₀) hmem
  rintro ⟨h1, h2⟩
  apply hneq
  have hi₁ : initRegionArea ψ m₀ R₁ ≠ 0 := by linarith
  have hi₂ : initRegionArea ψ m₀ R₂ ≠ 0 := by linarith
  calc
    p R₁ / initRegionArea ψ m₀ R₁
        = (initRegionArea ψ m₀ R₁ * (K t₀).det) / initRegionArea ψ m₀ R₁ := by rw [← h1, htrans₁]
    _ = (K t₀).det := mul_div_cancel_left₀ _ hi₁
    _ = (initRegionArea ψ m₀ R₂ * (K t₀).det) / initRegionArea ψ m₀ R₂ :=
        (mul_div_cancel_left₀ _ hi₂).symm
    _ = p R₂ / initRegionArea ψ m₀ R₂ := by rw [← htrans₂, h2]

end Papers.arxiv_2411_17129
