module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Maxwell Fitzsimmons, Jun
   Liu, "Safe and Robust Domains of Attraction for Discrete-Time Systems: A Set-Based
   Characterization and Certifiable Neural Network Estimation", arXiv:2603.03082 (v1),
   https://arxiv.org/abs/2603.03082v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2603_03082.Hyperspace

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Ellipsoidal Matrix Preliminaries, Quadratic Lyapunov Forms, and Origin Linearization

This module formalizes the Euclidean matrix, spectral, and linearization machinery underlying
Appendix F of Serry, Fitzsimmons, and Liu (`arXiv:2603.03082v1`) in Lean under standard Lean
axioms.

Working directly on `EuclideanSpace ℝ (Fin n)` with canonical `Matrix.PosDef`, positive-definite
square roots `CFC.sqrt P` and `(CFC.sqrt P)⁻¹`, matrix inverses `P⁻¹`, Hermitian spectra
`Matrix.IsHermitian.eigenvalues` and extremal eigenvalues
`Matrix.IsHermitian.{minEigenvalue,maxEigenvalue}` from
`PaperLib.Analysis.Matrix.HermitianInverse`, polytopic matrix hulls `convexHull ℝ (Set.range A)`,
partial Fréchet derivatives `fderiv ℝ`, and Euclidean continuous linear operators
`Matrix.toEuclideanCLM`, we establish diagonal-inverse coordinate bounds on sublevel ellipsoids,
symmetric hyper-rectangles and componentwise absolute-value operator estimates, automatic origin
equilibrium and Fréchet differentiability from the quadratic remainder bound, and convexity of
Stein quadratic differences over matrix polytopes.

## Main declarations

- `Papers.arxiv_2603_03082.euclidHyperRect`, `zero_mem_interior_euclidHyperRect_iff`,
  `vecAbs`, `matAbs`, `norm_toEuclideanCLM_le_of_abs_le`: symmetric hyper-rectangles in
  `EuclideanSpace ℝ (Fin n)`, componentwise absolute values of vectors and matrices, and majorized
  Euclidean operator bounds.
- `Papers.arxiv_2603_03082.maxEigenvalue_pos_of_posDef`, `cfcSqrt_mul_self_of_posDef`,
  `transpose_cfcSqrt`, `inv_mul_cfcSqrt_of_posDef`, `posDef_cfcSqrt_of_posDef`, `quadLyapunov`,
  `minEigenvalue_mul_norm_sq_le_quadLyapunov`, `quadLyapunov_le_maxEigenvalue_mul_norm_sq`,
  `diag_inv_pos_of_posDef`, `sq_ofLp_le_diag_inv_mul_quadLyapunov`,
  `inner_toEuclideanCLM_transpose`, `inner_toEuclideanCLM_right`: spectral positivity,
  positive-definite square-root identities, quadratic Lyapunov forms $\nu(x) = x^{\top} P x$, and
  diagonal-inverse ellipsoid-in-box bounds.
- `Papers.arxiv_2603_03082.jacobianAtOrigin`, `nonlinearRemainder`,
  `differentiableAt_zero_of_nonlinearRemainder_bound`, `convexOn_steinQuadratic`,
  `steinQuadratic_le_of_mem_convexHull`: origin linearization, nonlinear Taylor remainder,
  automatic origin equilibrium and Fréchet differentiability from the quadratic remainder bound,
  and polytopic Stein Lyapunov inequalities.

## Source correspondence

- `\label{sec:Ellipsoidal ROAs}`: `euclidHyperRect`, `vecAbs`, `matAbs`,
  `Matrix.IsHermitian.minEigenvalue`, `Matrix.IsHermitian.maxEigenvalue`, `quadLyapunov`,
  `jacobianAtOrigin`, `nonlinearRemainder`.
- `\label{thm:InitialEllipsoidalROA}` (matrix & linearization ingredients):
  `norm_toEuclideanCLM_le_of_abs_le`, `sq_ofLp_le_diag_inv_mul_quadLyapunov`,
  `steinQuadratic_le_of_mem_convexHull`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Pointwise Topology Matrix MatrixOrder

namespace Papers.arxiv_2603_03082

/-! ### Symmetric Euclidean Hyper-Rectangles and Componentwise Absolute Values -/

section EuclideanHyperRectAndAbs

/-- Symmetric closed hyper-rectangle
$\mathcal{B} = [-R_{\mathcal{B}}, R_{\mathcal{B}}] \subseteq \mathbb{R}^n$ in
`EuclideanSpace ℝ (Fin n)` with half-side-lengths `RB : Fin n → ℝ`. -/
def euclidHyperRect {n : ℕ} (RB : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, -RB i ≤ x.ofLp i ∧ x.ofLp i ≤ RB i}

theorem euclidHyperRect_def {n : ℕ} (RB : Fin n → ℝ) :
    euclidHyperRect RB = {x | ∀ i : Fin n, -RB i ≤ x.ofLp i ∧ x.ofLp i ≤ RB i} := by rfl

@[simp, grind =]
theorem mem_euclidHyperRect {n : ℕ} {RB : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclidHyperRect RB ↔ ∀ i : Fin n, -RB i ≤ x.ofLp i ∧ x.ofLp i ≤ RB i := by
  exact Iff.rfl

/-- Membership in `euclidHyperRect RB` is equivalent to componentwise absolute-value bounds
`|x.ofLp i| ≤ RB i`. -/
theorem mem_euclidHyperRect_iff_abs_le {n : ℕ} {RB : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclidHyperRect RB ↔ ∀ i : Fin n, |x.ofLp i| ≤ RB i := by
  simp only [mem_euclidHyperRect, abs_le]

/-- Identification of `euclidHyperRect RB` with `hyperRect (-RB) RB` along `WithLp.ofLp`. -/
theorem euclidHyperRect_eq_preimage_hyperRect {n : ℕ} (RB : Fin n → ℝ) :
    euclidHyperRect RB = WithLp.ofLp ⁻¹' hyperRect (-RB) RB := by
  ext x
  simp only [mem_euclidHyperRect, Set.mem_preimage, mem_hyperRect_iff_forall, Pi.neg_apply]

/-- The origin belongs to `euclidHyperRect RB` whenever `RB` is componentwise nonnegative. -/
theorem zero_mem_euclidHyperRect {n : ℕ} {RB : Fin n → ℝ} (hRB : ∀ i : Fin n, 0 ≤ RB i) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ euclidHyperRect RB := by
  rw [mem_euclidHyperRect_iff_abs_le]
  intro i
  simpa using hRB i

/-- The origin lies in the topological interior of `euclidHyperRect RB` if and only if every
half-width `RB i` is strictly positive. -/
theorem zero_mem_interior_euclidHyperRect_iff {n : ℕ} {RB : Fin n → ℝ} :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (euclidHyperRect RB) ↔
      ∀ i : Fin n, 0 < RB i := by
  constructor
  · intro h0 i
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (r / 2)
    have hv_norm : ‖v‖ = r / 2 := by
      rw [show v = PiLp.single 2 i (r / 2) from rfl, PiLp.norm_single,
        Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
    have hv_mem : v ∈ euclidHyperRect RB := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, hv_norm]
      exact half_lt_self hr_pos
    have hvi : v.ofLp i = r / 2 := by simp [v]
    have hle : r / 2 ≤ RB i := hvi ▸ (mem_euclidHyperRect.mp hv_mem i).2
    exact (half_pos hr_pos).trans_le hle
  · intro hRB
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    let S : Finset ℝ := insert 1 (Finset.univ.image RB)
    let r : ℝ := S.min' (Finset.insert_nonempty _ _)
    have hr_pos : 0 < r := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact zero_lt_one
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy'
        exact hRB i
    refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [mem_euclidHyperRect_iff_abs_le]
    intro i
    have hi_le : |x.ofLp i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hr_le : r ≤ RB i :=
      Finset.min'_le S (RB i)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem RB (Finset.mem_univ i)))
    exact hi_le.trans (hx.le.trans hr_le)

/-- Componentwise absolute value `|x| ∈ ℝ_+^n` of a Euclidean vector `x`. -/
def vecAbs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ |x.ofLp i|)

theorem vecAbs_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    vecAbs x = WithLp.toLp 2 (fun i ↦ |x.ofLp i|) := by rfl

@[simp, grind =]
theorem ofLp_vecAbs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (vecAbs x).ofLp i = |x.ofLp i| := by rfl

/-- Componentwise absolute value preserves the Euclidean norm `‖vecAbs x‖ = ‖x‖`. -/
@[simp]
theorem norm_vecAbs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖vecAbs x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, ofLp_vecAbs, Real.norm_eq_abs, abs_abs]

/-- Entrywise absolute value `|M| ∈ ℝ_+^{n × k}` of a real matrix `M`. -/
def matAbs {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  fun i j ↦ |M i j|

theorem matAbs_def {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) :
    matAbs M = fun i j ↦ |M i j| := by rfl

@[simp, grind =]
theorem matAbs_apply {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    matAbs M i j = |M i j| := by rfl

theorem matAbs_nonneg {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    0 ≤ matAbs M i j := by exact abs_nonneg (M i j)

/-- Triangle-inequality comparison `‖M x‖ ≤ ‖|M| |x|‖` for rectangular real matrices acting on
Euclidean spaces. -/
theorem norm_toEuclideanLin_le_matAbs_vecAbs {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    ‖Matrix.toEuclideanLin M x‖ ≤ ‖Matrix.toEuclideanLin (matAbs M) (vecAbs x)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, matAbs_apply, ofLp_vecAbs, Real.norm_eq_abs]
  have h1 : |∑ j : Fin k, M i j * x.ofLp j| ≤ ∑ j : Fin k, |M i j| * |x.ofLp j| := by
    calc
      |∑ j : Fin k, M i j * x.ofLp j| ≤ ∑ j : Fin k, |M i j * x.ofLp j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin k, |M i j| * |x.ofLp j| :=
        Finset.sum_congr rfl fun j _ ↦ abs_mul (M i j) (x.ofLp j)
  have h2 : 0 ≤ ∑ j : Fin k, |M i j| * |x.ofLp j| :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [abs_of_nonneg h2]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- Square-matrix specialization `‖M x‖ ≤ ‖|M| |x|‖` for `Matrix.toEuclideanCLM`. -/
theorem norm_toEuclideanCLM_le_matAbs_vecAbs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs M) (vecAbs x)‖ := by
  simpa only [Matrix.toEuclideanCLM_apply] using norm_toEuclideanLin_le_matAbs_vecAbs M x

/-- Majorized Euclidean norm estimate: if `|z_i| ≤ c * η_i` with `0 ≤ c`, then
`‖M z‖ ≤ c * ‖|M| η‖`. -/
theorem norm_toEuclideanCLM_le_of_abs_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {z : EuclideanSpace ℝ (Fin n)} {c : ℝ} {η : Fin n → ℝ} (hc : 0 ≤ c)
    (hz : ∀ i : Fin n, |z.ofLp i| ≤ c * η i) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M z‖ ≤
      c * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs M) (WithLp.toLp 2 η)‖ := by
  have hmon :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs M) (vecAbs z)‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs M) (c • WithLp.toLp 2 η)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, matAbs_apply, ofLp_vecAbs,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    have hnonneg1 : 0 ≤ ∑ j : Fin n, |M i j| * |z.ofLp j| :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hle : (∑ j : Fin n, |M i j| * |z.ofLp j|) ≤ ∑ j : Fin n, |M i j| * (c * η j) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
    have hnonneg2 : 0 ≤ ∑ j : Fin n, |M i j| * (c * η j) := hnonneg1.trans hle
    rw [abs_of_nonneg hnonneg1, abs_of_nonneg hnonneg2]
    exact pow_le_pow_left₀ hnonneg1 hle 2
  calc
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M z‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs M) (vecAbs z)‖ :=
      norm_toEuclideanCLM_le_matAbs_vecAbs M z
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs M) (c • WithLp.toLp 2 η)‖ := hmon
    _ = c * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matAbs M) (WithLp.toLp 2 η)‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

end EuclideanHyperRectAndAbs

/-! ### Extreme Eigenvalues, Positive-Definite Square Roots, and Quadratic Lyapunov Forms -/

section EigenvaluesSqrtAndQuadLyapunov

/-- Every positive-definite matrix `P` on `Fin n` (`n ≠ 0`) has strictly positive maximum
eigenvalue $\overline{\lambda}(P) > 0$. -/
theorem maxEigenvalue_pos_of_posDef {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) : 0 < Matrix.IsHermitian.maxEigenvalue hP.isHermitian := by
  exact (Matrix.PosDef.minEigenvalue_pos hP).trans_le
    (Matrix.IsHermitian.minEigenvalue_le_maxEigenvalue hP.isHermitian)

/-- Square-root factorization `CFC.sqrt P * CFC.sqrt P = P` for a positive-definite real matrix
`P`. -/
theorem cfcSqrt_mul_self_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    CFC.sqrt P * CFC.sqrt P = P := by
  exact CFC.sqrt_mul_sqrt_self P (Matrix.nonneg_iff_posSemidef.mpr hP.posSemidef)

/-- Symmetry `(CFC.sqrt P)ᵀ = CFC.sqrt P` of the matrix square root. -/
theorem transpose_cfcSqrt {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt P)ᵀ = CFC.sqrt P := by
  have hpsd : (CFC.sqrt P).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hpsd.isHermitian

/-- Nonsingularity (`IsUnit (CFC.sqrt P).det`) of `CFC.sqrt P` for positive-definite `P`. -/
theorem isUnit_det_cfcSqrt_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    IsUnit (CFC.sqrt P).det := by
  have hdet : (CFC.sqrt P).det * (CFC.sqrt P).det = P.det := by
    rw [← Matrix.det_mul, cfcSqrt_mul_self_of_posDef hP]
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
  have hPpos : 0 < P.det := hP.det_pos
  nlinarith

/-- Left inverse identity `(CFC.sqrt P)⁻¹ * CFC.sqrt P = 1` for positive-definite `P`. -/
theorem inv_mul_cfcSqrt_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (CFC.sqrt P)⁻¹ * CFC.sqrt P = 1 := by
  exact Matrix.nonsing_inv_mul (CFC.sqrt P) (isUnit_det_cfcSqrt_of_posDef hP)

private lemma inv_cfcSqrt_mul_self_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) : (CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹ = P⁻¹ := by
  rw [← Matrix.mul_inv_rev, cfcSqrt_mul_self_of_posDef hP]

/-- Positive definiteness of `CFC.sqrt P` when `P` is positive definite. -/
theorem posDef_cfcSqrt_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (CFC.sqrt P).PosDef := by
  let K : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt P
  let L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt K
  have hK_nonneg : 0 ≤ K := CFC.sqrt_nonneg P
  have hK_psd : K.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hK_nonneg
  have hL_sq : L * L = K := CFC.sqrt_mul_sqrt_self K hK_nonneg
  have hL_psd : L.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
  have hL_symm : Lᵀ = L := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hL_psd.isHermitian
  have hL_unit : IsUnit L.det := by
    have hdetK : K.det ≠ 0 := isUnit_iff_ne_zero.mp (isUnit_det_cfcSqrt_of_posDef hP)
    have hdetL : L.det * L.det = K.det := by rw [← Matrix.det_mul, hL_sq]
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ hdetK ?_
    rw [← hdetL, h0, zero_mul]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hK_psd.isHermitian, fun x hx ↦ ?_⟩
  have hLx_ne : L.mulVec x ≠ 0 := by
    intro h0
    apply hx
    calc
      x = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec x := (Matrix.one_mulVec x).symm
      _ = (L⁻¹ * L).mulVec x := by rw [Matrix.nonsing_inv_mul L hL_unit]
      _ = L⁻¹.mulVec (L.mulVec x) := (Matrix.mulVec_mulVec x L⁻¹ L).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hdot : star x ⬝ᵥ K.mulVec x = (L.mulVec x) ⬝ᵥ (L.mulVec x) := by
    rw [star_trivial, ← hL_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    nth_rw 1 [← hL_symm]
    rw [Matrix.vecMul_transpose]
  rw [hdot]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, L.mulVec x i ≠ 0 := Function.ne_iff.mp hLx_ne
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (L.mulVec x j)) (Finset.mem_univ i))

/-- Adjoint relation `⟪M x, y⟫ = ⟪x, Mᵀ y⟫` for real Euclidean matrix operators. -/
theorem inner_toEuclideanCLM_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M x) y =
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) Mᵀ y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Adjoint relation `⟪x, M y⟫ = ⟪Mᵀ x, y⟫` for real Euclidean matrix operators. -/
theorem inner_toEuclideanCLM_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M y) =
      inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) Mᵀ x) y := by
  rw [inner_toEuclideanCLM_transpose, Matrix.transpose_transpose]

/-- Quadratic Lyapunov function $\nu(x) = x^{\top} P x$ on `EuclideanSpace ℝ (Fin n)`. -/
def quadLyapunov {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) P x)

theorem quadLyapunov_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadLyapunov P x = inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) P x) := by rfl

@[simp, grind =]
theorem quadLyapunov_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    quadLyapunov P (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [quadLyapunov]

/-- Identity $\nu(x) = \|P^{1/2} x\|^2$ for a positive-definite matrix `P`. -/
theorem quadLyapunov_eq_norm_cfcSqrt_sq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadLyapunov P x = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (CFC.sqrt P) x‖ ^ 2 := by
  rw [quadLyapunov_def]
  nth_rw 1 [← cfcSqrt_mul_self_of_posDef hP]
  rw [map_mul, mul_apply_eq_comp, inner_toEuclideanCLM_right, transpose_cfcSqrt P,
    real_inner_self_eq_norm_sq]

/-- Identity $\|P^{1/2} x\| = \sqrt{\nu(x)}$ for a positive-definite matrix `P`. -/
theorem norm_cfcSqrt_eq_sqrt_quadLyapunov {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (CFC.sqrt P) x‖ =
      Real.sqrt (quadLyapunov P x) := by
  rw [quadLyapunov_eq_norm_cfcSqrt_sq hP, Real.sqrt_sq (norm_nonneg _)]

/-- Nonnegativity `0 ≤ quadLyapunov P x` for positive-definite `P`. -/
theorem quadLyapunov_nonneg_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ quadLyapunov P x := by
  rw [quadLyapunov_eq_norm_cfcSqrt_sq hP]; exact sq_nonneg _

/-- Lower eigenvalue bound $\underline{\lambda}(P) \|x\|^2 \le \nu(x)$. -/
theorem minEigenvalue_mul_norm_sq_le_quadLyapunov {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    hP.isHermitian.minEigenvalue * ‖x‖ ^ 2 ≤ quadLyapunov P x := by
  simpa only [quadLyapunov_def, Matrix.toEuclideanCLM_apply, RCLike.re_to_real] using
    hP.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x

/-- Upper eigenvalue bound $\nu(x) \le \overline{\lambda}(P) \|x\|^2$. -/
theorem quadLyapunov_le_maxEigenvalue_mul_norm_sq {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    quadLyapunov P x ≤ hP.isHermitian.maxEigenvalue * ‖x‖ ^ 2 := by
  simpa only [quadLyapunov_def, Matrix.toEuclideanCLM_apply, RCLike.re_to_real] using
    hP.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq x

/-- Every diagonal entry `P⁻¹ i i` of the inverse of a positive-definite real matrix `P` is
strictly positive. -/
theorem diag_inv_pos_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (i : Fin n) : 0 < P⁻¹ i i := by
  exact hP.inv.diag_pos

/-- Coordinate-square bound $x_i^2 \le P^{-1}_{i, i} \, x^{\top} P x$ for a positive-definite
matrix `P`. -/
theorem sq_ofLp_le_diag_inv_mul_quadLyapunov {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (x.ofLp i) ^ 2 ≤ P⁻¹ i i * quadLyapunov P x := by
  let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let Sinv := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (CFC.sqrt P)⁻¹
  let Sx := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (CFC.sqrt P) x
  have hsymm_inv : ((CFC.sqrt P)⁻¹)ᵀ = (CFC.sqrt P)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, transpose_cfcSqrt P]
  have hx_eq : x = Sinv Sx := by
    dsimp [Sinv, Sx]
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cfcSqrt_of_posDef hP, map_one, one_apply_eq_self]
  have hxi : x.ofLp i = inner ℝ (Sinv ei) Sx := by
    calc
      x.ofLp i = inner ℝ ei x := by simp [ei, EuclideanSpace.inner_single_left]
      _ = inner ℝ ei (Sinv Sx) := by nth_rw 1 [hx_eq]
      _ = inner ℝ (Sinv ei) Sx := by dsimp [Sinv]; rw [inner_toEuclideanCLM_right, hsymm_inv]
  have hcs : (x.ofLp i) ^ 2 ≤ ‖Sinv ei‖ ^ 2 * ‖Sx‖ ^ 2 := by
    rw [hxi, ← mul_pow]
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (Sinv ei) Sx) 2
  have hei_norm : ‖Sinv ei‖ ^ 2 = P⁻¹ i i := by
    dsimp [Sinv]
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanCLM_transpose, hsymm_inv,
      ← mul_apply_eq_comp, ← map_mul, inv_cfcSqrt_mul_self_of_posDef hP]
    simp [ei, EuclideanSpace.inner_single_left, Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply]
  rwa [hei_norm, ← quadLyapunov_eq_norm_cfcSqrt_sq hP] at hcs

end EigenvaluesSqrtAndQuadLyapunov

/-! ### Origin Linearization, Nonlinear Remainder, and Polytopic Stein Convexity -/

section LinearizationAndPolytope

/-- Partial Jacobian matrix $D_x f(0, w) \in \mathbb{R}^{n \times n}$ of `x ↦ f (x, w)` at the
origin, obtained via `Matrix.toEuclideanCLM.symm`. -/
def jacobianAtOrigin {n : ℕ} {F : Type*}
    (f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n)) (w : F) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm (fderiv ℝ (fun x ↦ f (x, w)) 0)

theorem jacobianAtOrigin_def {n : ℕ} {F : Type*}
    (f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n)) (w : F) :
    jacobianAtOrigin f w =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm (fderiv ℝ (fun x ↦ f (x, w)) 0) := by
  rfl

@[simp, grind =]
theorem toEuclideanCLM_jacobianAtOrigin {n : ℕ} {F : Type*}
    (f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n)) (w : F) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (jacobianAtOrigin f w) =
      fderiv ℝ (fun x ↦ f (x, w)) 0 := by
  exact StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) _

/-- Nonlinear Taylor remainder $h(x, w) = f(x, w) - D_x f(0, w) x$ around the origin. -/
def nonlinearRemainder {n : ℕ} {F : Type*}
    (f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (w : F) : EuclideanSpace ℝ (Fin n) :=
  f (x, w) - fderiv ℝ (fun y ↦ f (y, w)) 0 x

theorem nonlinearRemainder_def {n : ℕ} {F : Type*}
    (f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (w : F) :
    nonlinearRemainder f x w = f (x, w) - fderiv ℝ (fun y ↦ f (y, w)) 0 x := by rfl

/-- Decomposition $f(x, w) = D_x f(0, w) x + h(x, w)$. -/
theorem apply_eq_jacobianAtOrigin_add_nonlinearRemainder {n : ℕ} {F : Type*}
    (f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (w : F) :
    f (x, w) = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (jacobianAtOrigin f w) x +
      nonlinearRemainder f x w := by
  rw [toEuclideanCLM_jacobianAtOrigin, nonlinearRemainder_def, add_sub_cancel]

/-- Whenever `0 ∈ euclidHyperRect RB` and `nonlinearRemainder f` obeys the homogeneous quadratic
bound on `euclidHyperRect RB ×ˢ W`, both `nonlinearRemainder f 0 w = 0` and `f (0, w) = 0` hold
automatically for every `w ∈ W`. -/
theorem apply_zero_of_nonlinearRemainder_bound {n : ℕ} {F : Type*} {RB : Fin n → ℝ}
    (h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ euclidHyperRect RB)
    {f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n)} {W : Set F} {ηB : Fin n → ℝ}
    (hrem : ∀ x ∈ euclidHyperRect RB, ∀ w ∈ W, ∀ i : Fin n,
      |(nonlinearRemainder f x w).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB i)
    {w : F} (hw : w ∈ W) :
    nonlinearRemainder f 0 w = 0 ∧ f (0, w) = 0 := by
  have hrem0 : nonlinearRemainder f 0 w = 0 := by
    ext i
    have hi := hrem 0 h0B w hw i
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_mul, abs_nonpos_iff] at hi
    simpa using hi
  refine ⟨hrem0, ?_⟩
  rw [apply_eq_jacobianAtOrigin_add_nonlinearRemainder f 0 w, map_zero, zero_add, hrem0]

/-- When `0 ∈ interior (euclidHyperRect RB)`, the homogeneous quadratic bound on
`nonlinearRemainder f` over `euclidHyperRect RB` automatically implies that `x ↦ f (x, w)` is
Fréchet differentiable at `0` (guarding `fderiv` against non-differentiable junk values). -/
theorem differentiableAt_zero_of_nonlinearRemainder_bound {n : ℕ} {F : Type*} {RB : Fin n → ℝ}
    (hRB_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (euclidHyperRect RB))
    {f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n)} {W : Set F} {ηB : Fin n → ℝ}
    (hrem : ∀ x ∈ euclidHyperRect RB, ∀ w ∈ W, ∀ i : Fin n,
      |(nonlinearRemainder f x w).ofLp i| ≤ (‖x‖ ^ 2 / 2) * ηB i)
    {w : F} (hw : w ∈ W) :
    DifferentiableAt ℝ (fun x ↦ f (x, w)) 0 := by
  have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ euclidHyperRect RB := interior_subset hRB_int
  have hf0 : f (0, w) = 0 := (apply_zero_of_nonlinearRemainder_bound h0B hrem hw).2
  refine HasFDerivAt.differentiableAt (f' := fderiv ℝ (fun y ↦ f (y, w)) 0) ?_
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hRB_int)
  let C : ℝ := ‖WithLp.toLp 2 ηB‖ / 2
  let δ : ℝ := min r (c / (C + 1))
  have hC_nonneg : 0 ≤ C := div_nonneg (norm_nonneg _) zero_le_two
  have hδ_pos : 0 < δ := lt_min hr_pos (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hxB : x ∈ euclidHyperRect RB :=
    hball (by rw [Metric.mem_ball, dist_zero_right]; exact hx.trans_le (min_le_left _ _))
  have hnorm_rem : ‖nonlinearRemainder f x w‖ ≤ C * ‖x‖ ^ 2 := by
    have hsq : ‖nonlinearRemainder f x w‖ ^ 2 ≤ ((‖x‖ ^ 2 / 2) * ‖WithLp.toLp 2 ηB‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 _ (nonlinearRemainder f x w), mul_pow,
        PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 ηB), Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hrem x hxB w hw i
      have h1 : ‖(nonlinearRemainder f x w).ofLp i‖ ^ 2 ≤ ((‖x‖ ^ 2 / 2) * ηB i) ^ 2 := by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      simpa only [mul_pow, Real.norm_eq_abs, sq_abs] using h1
    have hrhs_nonneg : 0 ≤ (‖x‖ ^ 2 / 2) * ‖WithLp.toLp 2 ηB‖ :=
      mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two) (norm_nonneg _)
    have hle := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hrhs_nonneg)
    rw [Real.sqrt_sq (norm_nonneg _)] at hle
    calc
      ‖nonlinearRemainder f x w‖ ≤ (‖x‖ ^ 2 / 2) * ‖WithLp.toLp 2 ηB‖ := hle
      _ = C * ‖x‖ ^ 2 := by dsimp [C]; ring
  have hCx_le : C * ‖x‖ ≤ c := by
    have hx_le : ‖x‖ ≤ c / (C + 1) := hx.le.trans (min_le_right _ _)
    have h1 : (C + 1) * ‖x‖ ≤ c := by
      have := mul_le_mul_of_nonneg_left hx_le (by linarith : 0 ≤ C + 1)
      rwa [mul_div_cancel₀ _ (by linarith : C + 1 ≠ 0)] at this
    nlinarith [norm_nonneg x]
  simp only [zero_add, hf0, sub_zero, ← nonlinearRemainder_def]
  calc
    ‖nonlinearRemainder f x w‖ ≤ C * ‖x‖ ^ 2 := hnorm_rem
    _ = (C * ‖x‖) * ‖x‖ := by ring
    _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right hCx_le (norm_nonneg _)

/-- For positive-definite `P` and fixed `x`, the Stein quadratic difference
`M ↦ ⟪x, (Mᵀ * P * M - P) x⟫` is convex on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem convexOn_steinQuadratic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (Mᵀ * P * M - P) x)) := by
  have hform : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (Mᵀ * P * M - P) x) =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (CFC.sqrt P * M) x‖ ^ 2 -
          quadLyapunov P x := by
    intro M
    rw [map_sub, sub_apply, inner_sub_right, ← quadLyapunov_def P x]
    congr 1
    have hMPM : Mᵀ * P * M = (CFC.sqrt P * M)ᵀ * (CFC.sqrt P * M) := by
      nth_rw 1 [← cfcSqrt_mul_self_of_posDef hP]
      simp only [Matrix.transpose_mul, transpose_cfcSqrt, Matrix.mul_assoc]
    rw [hMPM]
    nth_rw 1 [map_mul]
    rw [mul_apply_eq_comp, inner_toEuclideanCLM_right, Matrix.transpose_transpose,
      real_inner_self_eq_norm_sq]
  refine ⟨convex_univ, fun M₁ _ M₂ _ a b ha hb hab ↦ ?_⟩
  simp only [hform]
  let u₁ : EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (CFC.sqrt P * M₁) x
  let u₂ : EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (CFC.sqrt P * M₂) x
  have hlin : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (CFC.sqrt P * (a • M₁ + b • M₂)) x =
      a • u₁ + b • u₂ := by
    rw [mul_add, mul_smul_comm, mul_smul_comm, map_add, map_smul, map_smul, add_apply,
      smul_apply, smul_apply]
  have htri : ‖a • u₁ + b • u₂‖ ≤ a * ‖u₁‖ + b * ‖u₂‖ := by
    calc
      ‖a • u₁ + b • u₂‖ ≤ ‖a • u₁‖ + ‖b • u₂‖ := norm_add_le _ _
      _ = a * ‖u₁‖ + b * ‖u₂‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  have hsq1 : ‖a • u₁ + b • u₂‖ ^ 2 ≤ (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 ≤ a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 := by
    have hdiff : a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 =
        a * b * (‖u₁‖ - ‖u₂‖) ^ 2 := by
      calc
        a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 =
            a * (a + b) * ‖u₁‖ ^ 2 + b * (a + b) * ‖u₂‖ ^ 2 - (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 := by
          rw [hab, mul_one, mul_one]
        _ = a * b * (‖u₁‖ - ‖u₂‖) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖u₁‖ - ‖u₂‖))]
  rw [hlin]
  have hc : a * (‖u₁‖ ^ 2 - quadLyapunov P x) + b * (‖u₂‖ ^ 2 - quadLyapunov P x) =
      a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - quadLyapunov P x := by
    calc
      a * (‖u₁‖ ^ 2 - quadLyapunov P x) + b * (‖u₂‖ ^ 2 - quadLyapunov P x) =
          a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - (a + b) * quadLyapunov P x := by ring
      _ = a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - quadLyapunov P x := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- Polytopic Stein Lyapunov inequality: if `P` and `Q_i = P - A_iᵀ P A_i` are positive definite
for all vertices `i : q`, then every `M ∈ convexHull ℝ (Set.range A)` satisfies
`⟪x, (Mᵀ P M - P) x⟫ ≤ - (min_i (hQ i).isHermitian.minEigenvalue) * ‖x‖ ^ 2`. -/
theorem steinQuadratic_le_of_mem_convexHull {n : ℕ} [NeZero n] {q : Type*} [Fintype q]
    [Nonempty q] {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {A : q → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i : q, (P - (A i)ᵀ * P * A i).PosDef)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ convexHull ℝ (Set.range A))
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (Mᵀ * P * M - P) x) ≤
      -(Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ Matrix.IsHermitian.minEigenvalue (hQ i).isHermitian)) * ‖x‖ ^ 2 := by
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ Matrix.IsHermitian.minEigenvalue (hQ i).isHermitian)
  let φ : Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun N ↦ inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (Nᵀ * P * N - P) x)
  have hsub :
      Set.range A ⊆ {N : Matrix (Fin n) (Fin n) ℝ | N ∈ Set.univ ∧ φ N ≤ -μ * ‖x‖ ^ 2} := by
    rintro _ ⟨i, rfl⟩
    refine ⟨Set.mem_univ _, ?_⟩
    have hneg : (A i)ᵀ * P * A i - P = -(P - (A i)ᵀ * P * A i) := (neg_sub _ _).symm
    have hray : Matrix.IsHermitian.minEigenvalue (hQ i).isHermitian * ‖x‖ ^ 2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (P - (A i)ᵀ * P * A i) x) := by
      simpa only [Matrix.toEuclideanCLM_apply, RCLike.re_to_real] using
        Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner (hQ i).isHermitian x
    have hμ_le : μ ≤ Matrix.IsHermitian.minEigenvalue (hQ i).isHermitian :=
      Finset.inf'_le _ (Finset.mem_univ i)
    have hmul : μ * ‖x‖ ^ 2 ≤ Matrix.IsHermitian.minEigenvalue (hQ i).isHermitian * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hμ_le (sq_nonneg _)
    dsimp [φ]
    rw [hneg, map_neg, neg_apply, inner_neg_right]
    linarith
  have hconv : Convex ℝ {N : Matrix (Fin n) (Fin n) ℝ | N ∈ Set.univ ∧ φ N ≤ -μ * ‖x‖ ^ 2} :=
    (convexOn_steinQuadratic hP x).convex_le (-μ * ‖x‖ ^ 2)
  exact (convexHull_min hsub hconv hM).2

end LinearizationAndPolytope

end Papers.arxiv_2603_03082

end
