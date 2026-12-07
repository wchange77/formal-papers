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

public import Papers.arxiv_2411_17129.PlaneCartogram
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Gradient Computations and Stencil Sparsity for Plane Cartograms

Formalizes the exact Fréchet derivatives, triangle stencil sparsity, and polar boundary barrier
derivative from Section 3 of Robert C. Sargent, *Minimum-Distortion Continuous Cartograms by
Numerically Optimized Meshes* (`arXiv:2411.17129v1`).

## Main declarations

- `Papers.arxiv_2411_17129.edgeMatrix2DFDeriv` and `hasFDerivAt_edgeMatrix2D`: differential
  $G'_T$ of the $2 \times 2$ triangle edge matrix with respect to planar vertex positions.
- `Papers.arxiv_2411_17129.edgeMatrix2DFDeriv_a_x`, `edgeMatrix2DFDeriv_a_y`,
  `edgeMatrix2DFDeriv_b_x`, `edgeMatrix2DFDeriv_b_y`, `edgeMatrix2DFDeriv_c_x`, and
  `edgeMatrix2DFDeriv_c_y`: explicit basis derivatives of $G_T$ with respect to the $x$ and $y$
  coordinates of $\mathbf{a}_T, \mathbf{b}_T, \mathbf{c}_T$.
- `Papers.arxiv_2411_17129.triangleAffineMatrixFDeriv` and
  `hasFDerivAt_triangleAffineMatrix`: chain-rule differential $K'_T = G'_T \mathring{G}_T^{-1}$.
- `Papers.arxiv_2411_17129.hasFDerivAt_transformedArea`,
  `hasFDerivAt_cartographicError`, `hasFDerivAt_planeDistortionReal`, and
  `hasFDerivAt_planeCostReal`: exact gradient formulas for $\mu_R$, $\mathcal{E}(\mathcal{V})$,
  $\mathcal{D}(\mathcal{V})$, and total plane cost $\mathcal{C}(\mathcal{V})$.
- `Papers.arxiv_2411_17129.triangle_stencil_support`: sparsity of each triangle's gradient
  contribution to its three incident vertices ($6$ scalar coordinates).
- `Papers.arxiv_2411_17129.boundaryBarrierReal` and `hasFDerivAt_boundaryBarrierReal`:
  real-valued polar quadrant barrier and its exact Fréchet derivative.

## Source correspondence

- `ms.tex`, Section 3 (`\label{plane}`, lines 302–341 and
  355–365, including Eq. `\label{costgrad}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_17129

open Matrix

/-- Continuous linear map giving the differential of `edgeMatrix2D (V (T 0)) (V (T 1)) (V (T 2))`
with respect to the planar vertex array `V : ιV → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def edgeMatrix2DFDeriv {ιV : Type*} (T : Fin 3 → ιV) :
    (ιV → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Fin 2 → Fin 2 → ℝ) where
  toFun dV := ![![dV (T 1) 0 - dV (T 0) 0, dV (T 2) 0 - dV (T 0) 0],
                ![dV (T 1) 1 - dV (T 0) 1, dV (T 2) 1 - dV (T 0) 1]]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  cont := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> fun_prop

@[simp]
lemma edgeMatrix2DFDeriv_apply {ιV : Type*} (T : Fin 3 → ιV)
    (dV : ιV → EuclideanSpace ℝ (Fin 2)) :
    edgeMatrix2DFDeriv T dV =
      !![dV (T 1) 0 - dV (T 0) 0, dV (T 2) 0 - dV (T 0) 0;
         dV (T 1) 1 - dV (T 0) 1, dV (T 2) 1 - dV (T 0) 1] := by
  unfold edgeMatrix2DFDeriv; rfl

/-- Derivative of $G_T$ with respect to the $x$-coordinate of $\mathbf{a}_T$ equals
$\begin{bmatrix} -1 & -1 \\ 0 & 0 \end{bmatrix}$ (`ms.tex:336–338`). -/
theorem edgeMatrix2DFDeriv_a_x {ιV : Type*} [DecidableEq ιV] (T : Fin 3 → ιV)
    (h01 : T 0 ≠ T 1) (h02 : T 0 ≠ T 2) :
    edgeMatrix2DFDeriv T (Pi.single (T 0) !₂[1, 0]) = !![-1, -1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [edgeMatrix2DFDeriv_apply, h01.symm, h02.symm]

/-- Derivative of $G_T$ with respect to the $y$-coordinate of $\mathbf{a}_T$ equals
$\begin{bmatrix} 0 & 0 \\ -1 & -1 \end{bmatrix}$. -/
theorem edgeMatrix2DFDeriv_a_y {ιV : Type*} [DecidableEq ιV] (T : Fin 3 → ιV)
    (h01 : T 0 ≠ T 1) (h02 : T 0 ≠ T 2) :
    edgeMatrix2DFDeriv T (Pi.single (T 0) !₂[0, 1]) = !![0, 0; -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [edgeMatrix2DFDeriv_apply, h01.symm, h02.symm]

/-- Derivative of $G_T$ with respect to the $x$-coordinate of $\mathbf{b}_T$ equals
$\begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$. -/
theorem edgeMatrix2DFDeriv_b_x {ιV : Type*} [DecidableEq ιV] (T : Fin 3 → ιV)
    (h10 : T 1 ≠ T 0) (h12 : T 1 ≠ T 2) :
    edgeMatrix2DFDeriv T (Pi.single (T 1) !₂[1, 0]) = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [edgeMatrix2DFDeriv_apply, h10.symm, h12.symm]

/-- Derivative of $G_T$ with respect to the $y$-coordinate of $\mathbf{b}_T$ equals
$\begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$. -/
theorem edgeMatrix2DFDeriv_b_y {ιV : Type*} [DecidableEq ιV] (T : Fin 3 → ιV)
    (h10 : T 1 ≠ T 0) (h12 : T 1 ≠ T 2) :
    edgeMatrix2DFDeriv T (Pi.single (T 1) !₂[0, 1]) = !![0, 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [edgeMatrix2DFDeriv_apply, h10.symm, h12.symm]

/-- Derivative of $G_T$ with respect to the $x$-coordinate of $\mathbf{c}_T$ equals
$\begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$. -/
theorem edgeMatrix2DFDeriv_c_x {ιV : Type*} [DecidableEq ιV] (T : Fin 3 → ιV)
    (h20 : T 2 ≠ T 0) (h21 : T 2 ≠ T 1) :
    edgeMatrix2DFDeriv T (Pi.single (T 2) !₂[1, 0]) = !![0, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [edgeMatrix2DFDeriv_apply, h20.symm, h21.symm]

/-- Derivative of $G_T$ with respect to the $y$-coordinate of $\mathbf{c}_T$ equals
$\begin{bmatrix} 0 & 0 \\ 0 & 1 \end{bmatrix}$. -/
theorem edgeMatrix2DFDeriv_c_y {ιV : Type*} [DecidableEq ιV] (T : Fin 3 → ιV)
    (h20 : T 2 ≠ T 0) (h21 : T 2 ≠ T 1) :
    edgeMatrix2DFDeriv T (Pi.single (T 2) !₂[0, 1]) = !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [edgeMatrix2DFDeriv_apply, h20.symm, h21.symm]

/-- Fréchet derivative of the planar triangle edge matrix $G_T(\mathcal{V})$. -/
theorem hasFDerivAt_edgeMatrix2D {n : ℕ} (T : Fin 3 → Fin n)
    (V : Fin n → EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
        (edgeMatrix2D (W (T 0)) (W (T 1)) (W (T 2)) : Fin 2 → Fin 2 → ℝ))
      (edgeMatrix2DFDeriv T) V := by
  have hlin : (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      (edgeMatrix2D (W (T 0)) (W (T 1)) (W (T 2)) : Fin 2 → Fin 2 → ℝ)) =
      edgeMatrix2DFDeriv T := by
    ext W i j
    fin_cases i <;> fin_cases j <;> simp [edgeMatrix2DFDeriv_apply]
  rw [hlin]
  exact (edgeMatrix2DFDeriv T).hasFDerivAt

/-- Continuous linear map giving the differential $K'_T = G'_T \mathring{G}_T^{-1}$ of the
triangle Jacobian matrix (`ms.tex:333–335`). -/
noncomputable def triangleAffineMatrixFDeriv {ιV : Type*}
    (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 3 → ιV) :
    (ιV → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Fin 2 → Fin 2 → ℝ) where
  toFun dV := ((Matrix.of (edgeMatrix2DFDeriv T dV) * G₀⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) :
    Fin 2 → Fin 2 → ℝ)
  map_add' x y := by
    change Matrix.of (edgeMatrix2DFDeriv T (x + y)) * G₀⁻¹ =
      Matrix.of (edgeMatrix2DFDeriv T x) * G₀⁻¹ + Matrix.of (edgeMatrix2DFDeriv T y) * G₀⁻¹
    rw [map_add]
    exact Matrix.add_mul _ _ _
  map_smul' r x := by
    change Matrix.of (edgeMatrix2DFDeriv T (r • x)) * G₀⁻¹ =
      r • (Matrix.of (edgeMatrix2DFDeriv T x) * G₀⁻¹)
    rw [map_smul]
    exact Matrix.smul_mul r _ _
  cont := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
    fun_prop

@[simp]
lemma triangleAffineMatrixFDeriv_apply {ιV : Type*}
    (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 3 → ιV)
    (dV : ιV → EuclideanSpace ℝ (Fin 2)) :
    Matrix.of (triangleAffineMatrixFDeriv G₀ T dV) =
      Matrix.of (edgeMatrix2DFDeriv T dV) * G₀⁻¹ := by
  unfold triangleAffineMatrixFDeriv; rfl

/-- Fréchet derivative of $K_T(\mathcal{V}) = G_T(\mathcal{V}) \mathring{G}_T^{-1}$. -/
theorem hasFDerivAt_triangleAffineMatrix {n : ℕ}
    (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 3 → Fin n)
    (V : Fin n → EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
        (triangleAffineMatrix G₀ (W (T 0)) (W (T 1)) (W (T 2)) : Fin 2 → Fin 2 → ℝ))
      (triangleAffineMatrixFDeriv G₀ T) V := by
  have hlin : (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      (triangleAffineMatrix G₀ (W (T 0)) (W (T 1)) (W (T 2)) : Fin 2 → Fin 2 → ℝ)) =
      triangleAffineMatrixFDeriv G₀ T := by
    ext W i j
    have hmat : triangleAffineMatrix G₀ (W (T 0)) (W (T 1)) (W (T 2)) =
        Matrix.of (triangleAffineMatrixFDeriv G₀ T W) := by
      rw [triangleAffineMatrix_def, triangleAffineMatrixFDeriv_apply, edgeMatrix2D_def,
        edgeMatrix2DFDeriv_apply]
      rfl
    exact congr_fun (congr_fun hmat i) j
  rw [hlin]
  exact (triangleAffineMatrixFDeriv G₀ T).hasFDerivAt

/-- Differential of the determinant of $K_T(\mathcal{V})$ with respect to planar vertices. -/
noncomputable def triangleDetFDeriv {ιV : Type*}
    (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 3 → ιV)
    (V : ιV → EuclideanSpace ℝ (Fin 2)) :
    (ιV → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  (det2FDeriv (triangleAffineMatrix G₀ (V (T 0)) (V (T 1)) (V (T 2)))).comp
    (triangleAffineMatrixFDeriv G₀ T)

theorem hasFDerivAt_triangleDet {n : ℕ}
    (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 3 → Fin n)
    (V : Fin n → EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
        (triangleAffineMatrix G₀ (W (T 0)) (W (T 1)) (W (T 2))).det)
      (triangleDetFDeriv G₀ T V) V := by
  let K0 : Fin 2 → Fin 2 → ℝ := triangleAffineMatrix G₀ (V (T 0)) (V (T 1)) (V (T 2))
  exact (hasFDerivAt_det2 K0).comp (F := Fin 2 → Fin 2 → ℝ) V
    (hasFDerivAt_triangleAffineMatrix G₀ T V)

/-- Differential of transformed region area $\mu_R(\mathcal{V}) = \sum_{T \in \mathcal{T}}
\psi_{R,T} \mathring{m}_T \det K_T(\mathcal{V})$. -/
noncomputable def transformedAreaFDeriv {ιV ιT : Type*} [Fintype ιT]
    (G₀ : ιT → Matrix (Fin 2) (Fin 2) ℝ) (T : ιT → Fin 3 → ιV)
    (ψR : ιT → ℝ) (m₀ : ιT → ℝ) (V : ιV → EuclideanSpace ℝ (Fin 2)) :
    (ιV → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  ∑ t : ιT, (ψR t * m₀ t) • triangleDetFDeriv (G₀ t) (T t) V

/-- Fréchet derivative of transformed region area $\mu_R(\mathcal{V})$. -/
theorem hasFDerivAt_transformedArea {n : ℕ} {ιR ιT : Type*} [Fintype ιT]
    (G₀ : ιT → Matrix (Fin 2) (Fin 2) ℝ) (T : ιT → Fin 3 → Fin n)
    (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (R : ιR)
    (V : Fin n → EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
        transformedArea ψ m₀
          (fun t ↦ triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2))) R)
      (transformedAreaFDeriv G₀ T (ψ R) m₀ V) V := by
  have hfn : (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      transformedArea ψ m₀
        (fun t ↦ triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2))) R) =
      fun W ↦ ∑ t : ιT, (ψ R t * m₀ t) *
        (triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2))).det := by
    ext W
    simp [transformedArea_def, mul_assoc]
  rw [hfn]
  exact HasFDerivAt.fun_sum (u := Finset.univ) fun t _ ↦
    (hasFDerivAt_triangleDet (G₀ t) (T t) V).const_mul _

/-- Differential of total cartographic error $\mathcal{E}(\mathcal{V})$ arranged as a sum over
triangles (`ms.tex:314–317`):
$d\mathcal{E}(\mathcal{V}) = \sum_{T \in \mathcal{T}} \mathring{m}_T
\big[2 \sum_{R \in \mathcal{R}} w^{\mathrm{error}}_R \varepsilon_R \psi_{R,T}\big]
d(\det K_T)$. -/
noncomputable def cartographicErrorFDeriv {ιV ιR ιT : Type*}
    [Fintype ιR] [Fintype ιT]
    (G₀ : ιT → Matrix (Fin 2) (Fin 2) ℝ) (T : ιT → Fin 3 → ιV)
    (wErr : ιR → ℝ) (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (V : ιV → EuclideanSpace ℝ (Fin 2)) :
    (ιV → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  let K : ιT → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2))
  ∑ t : ιT,
    (m₀ t * (2 * ∑ R : ιR, wErr R * regionError ψ m₀ p K R * ψ R t)) •
      triangleDetFDeriv (G₀ t) (T t) V

/-- Exact Fréchet derivative of total cartographic error $\mathcal{E}(\mathcal{V})$ with the
double sum over regions and triangles swapped (`ms.tex:308–317`). -/
theorem hasFDerivAt_cartographicError {n : ℕ} {ιR ιT : Type*}
    [Fintype ιR] [Fintype ιT]
    (G₀ : ιT → Matrix (Fin 2) (Fin 2) ℝ) (T : ιT → Fin 3 → Fin n)
    (wErr : ιR → ℝ) (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
        cartographicError wErr ψ m₀ p
          (fun t ↦ triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2))))
      (cartographicErrorFDeriv G₀ T wErr ψ m₀ p V) V := by
  let K : ιT → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2))
  have hreg : ∀ R : ιR, HasFDerivAt (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      wErr R * regionError ψ m₀ p
        (fun t ↦ triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2))) R ^ 2)
      ((2 * wErr R * regionError ψ m₀ p K R) • transformedAreaFDeriv G₀ T (ψ R) m₀ V) V := by
    intro R
    have herrR : HasFDerivAt (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
        regionError ψ m₀ p
          (fun t ↦ triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2))) R)
        (transformedAreaFDeriv G₀ T (ψ R) m₀ V) V := by
      simp only [regionError_def]
      exact (hasFDerivAt_transformedArea G₀ T ψ m₀ R V).sub_const (p R)
    have hsq := (herrR.pow 2).const_mul (wErr R)
    refine hsq.congr_fderiv ?_
    ext dV
    simp only [regionError_def, smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one]
    ring
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun R _ ↦ hreg R
  have hfn : (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      cartographicError wErr ψ m₀ p
        (fun t ↦ triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2)))) =
      fun W ↦ ∑ R : ιR, wErr R * regionError ψ m₀ p
        (fun t ↦ triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2))) R ^ 2 := by
    ext W; rw [cartographicError_def]
  rw [hfn]
  refine hsum.congr_fderiv ?_
  ext dV
  simp only [cartographicErrorFDeriv, transformedAreaFDeriv, sum_apply,
    smul_apply, smul_eq_mul]
  calc
    ∑ R : ιR, 2 * wErr R * regionError ψ m₀ p K R *
        ∑ t : ιT, ψ R t * m₀ t * triangleDetFDeriv (G₀ t) (T t) V dV
      = ∑ R : ιR, ∑ t : ιT,
          (2 * wErr R * regionError ψ m₀ p K R * ψ R t) *
            (m₀ t * triangleDetFDeriv (G₀ t) (T t) V dV) := by
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
    _ = ∑ t : ιT, ∑ R : ιR,
          (2 * wErr R * regionError ψ m₀ p K R * ψ R t) *
            (m₀ t * triangleDetFDeriv (G₀ t) (T t) V dV) := Finset.sum_comm
    _ = ∑ t : ιT, m₀ t * (2 * ∑ R : ιR, wErr R * regionError ψ m₀ p K R * ψ R t) *
          triangleDetFDeriv (G₀ t) (T t) V dV := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.sum_mul]
        simp only [mul_assoc, ← Finset.mul_sum]
        ring

/-- Differential of `planeDistortionReal` on the orientation-preserving locus (`ms.tex:319–322`). -/
noncomputable def planeDistortionRealFDeriv {ιV ιT : Type*} [Fintype ιT]
    (G₀ : ιT → Matrix (Fin 2) (Fin 2) ℝ) (T : ιT → Fin 3 → ιV)
    (m₀ wShp wScl s : ιT → ℝ) (V : ιV → EuclideanSpace ℝ (Fin 2)) :
    (ιV → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  ∑ t : ιT,
    m₀ t •
      (wShp t • (shapeDistortionRealFDeriv
          (triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2)))).comp
          (triangleAffineMatrixFDeriv (G₀ t) (T t)) +
       wScl t • (scaleDistortionRealFDeriv (s t)
          (triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2)))).comp
          (triangleAffineMatrixFDeriv (G₀ t) (T t)))

/-- Exact Fréchet derivative of `planeDistortionReal` whenever every triangle has
$\det K_T \ne 0$ (`ms.tex:319–322`). -/
theorem hasFDerivAt_planeDistortionReal {n : ℕ} {ιT : Type*} [Fintype ιT]
    (G₀ : ιT → Matrix (Fin 2) (Fin 2) ℝ) (T : ιT → Fin 3 → Fin n)
    (m₀ wShp wScl s : ιT → ℝ) {V : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hdet : ∀ t : ιT,
      (triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2))).det ≠ 0) :
    HasFDerivAt (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
        planeDistortionReal m₀ wShp wScl s
          (fun t ↦ triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2))))
      (planeDistortionRealFDeriv G₀ T m₀ wShp wScl s V) V := by
  have hterm : ∀ t : ιT, HasFDerivAt (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      m₀ t * (wShp t *
          shapeDistortionReal
            (triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2))) +
        wScl t *
          scaleDistortionReal (s t)
            (triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2)))))
      (m₀ t •
        (wShp t • (shapeDistortionRealFDeriv
            (triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2)))).comp
            (triangleAffineMatrixFDeriv (G₀ t) (T t)) +
         wScl t • (scaleDistortionRealFDeriv (s t)
            (triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2)))).comp
            (triangleAffineMatrixFDeriv (G₀ t) (T t)))) V := by
    intro t
    let Kt : Fin 2 → Fin 2 → ℝ :=
      triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2))
    have hK := hasFDerivAt_triangleAffineMatrix (G₀ t) (T t) V
    have hshp := (hasFDerivAt_shapeDistortionReal (hdet t) (K := Kt)).comp
      (F := Fin 2 → Fin 2 → ℝ) V hK
    have hscl := (hasFDerivAt_scaleDistortionReal (s t) (hdet t) (K := Kt)).comp
      (F := Fin 2 → Fin 2 → ℝ) V hK
    exact ((hshp.const_mul (wShp t)).add (hscl.const_mul (wScl t))).const_mul (m₀ t)
  have hfn : (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      planeDistortionReal m₀ wShp wScl s
        (fun t ↦ triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2)))) =
      fun W ↦ ∑ t : ιT, m₀ t * (wShp t *
          shapeDistortionReal
            (triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2))) +
        wScl t *
          scaleDistortionReal (s t)
            (triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2)))) := by
    ext W; rw [planeDistortionReal_def]
  rw [hfn]
  exact HasFDerivAt.fun_sum (u := Finset.univ) fun t _ ↦ hterm t

/-- Triangle-indexed differential of total plane cost $\mathcal{C}(\mathcal{V})$, matching
Eq. `\label{costgrad}` (`ms.tex:328–331`):
$d\mathcal{C}(\mathcal{V}) = \sum_{T \in \mathcal{T}} \mathring{m}_T
\Big[2 W^{\mathrm{error}} \big(\sum_{R \in \mathcal{R}} w^{\mathrm{error}}_R \varepsilon_R
\psi_{R,T}\big) d(\det K_T) + W^{\mathrm{dist}} \big(w^{\mathrm{shape}}_T d(d^{\mathrm{shape}}_T)
+ w^{\mathrm{scale}}_T d(d^{\mathrm{scale}}_T)\big)\Big]$. -/
noncomputable def planeCostRealFDeriv {ιV ιR ιT : Type*}
    [Fintype ιR] [Fintype ιT]
    (G₀ : ιT → Matrix (Fin 2) (Fin 2) ℝ) (T : ιT → Fin 3 → ιV)
    (WErr WDist : ℝ) (wErr : ιR → ℝ) (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (wShp wScl s : ιT → ℝ) (V : ιV → EuclideanSpace ℝ (Fin 2)) :
    (ιV → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  let K : ιT → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2))
  ∑ t : ιT,
    m₀ t •
      ((2 * WErr * ∑ R : ιR, wErr R * regionError ψ m₀ p K R * ψ R t) •
          triangleDetFDeriv (G₀ t) (T t) V +
       WDist •
         (wShp t • (shapeDistortionRealFDeriv (K t)).comp
            (triangleAffineMatrixFDeriv (G₀ t) (T t)) +
          wScl t • (scaleDistortionRealFDeriv (s t) (K t)).comp
            (triangleAffineMatrixFDeriv (G₀ t) (T t))))

/-- Exact Fréchet derivative of total plane cartogram cost $\mathcal{C}(\mathcal{V})$ on the
orientation-preserving locus $\forall T,\, \det K_T \ne 0$, matching Eq. `\label{costgrad}`
(`ms.tex:328–331`). -/
theorem hasFDerivAt_planeCostReal {n : ℕ} {ιR ιT : Type*}
    [Fintype ιR] [Fintype ιT]
    (G₀ : ιT → Matrix (Fin 2) (Fin 2) ℝ) (T : ιT → Fin 3 → Fin n)
    (WErr WDist : ℝ) (wErr : ιR → ℝ) (ψ : ιR → ιT → ℝ) (m₀ : ιT → ℝ) (p : ιR → ℝ)
    (wShp wScl s : ιT → ℝ) {V : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hdet : ∀ t : ιT,
      (triangleAffineMatrix (G₀ t) (V (T t 0)) (V (T t 1)) (V (T t 2))).det ≠ 0) :
    HasFDerivAt (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
        planeCostReal WErr WDist wErr ψ m₀ p wShp wScl s
          (fun t ↦ triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2))))
      (planeCostRealFDeriv G₀ T WErr WDist wErr ψ m₀ p wShp wScl s V) V := by
  have hcomb := ((hasFDerivAt_cartographicError G₀ T wErr ψ m₀ p V).const_mul WErr).add
    ((hasFDerivAt_planeDistortionReal G₀ T m₀ wShp wScl s hdet).const_mul WDist)
  have hfn : (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      planeCostReal WErr WDist wErr ψ m₀ p wShp wScl s
        (fun t ↦ triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2)))) =
      fun W ↦ WErr * cartographicError wErr ψ m₀ p
          (fun t ↦ triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2))) +
        WDist * planeDistortionReal m₀ wShp wScl s
          (fun t ↦ triangleAffineMatrix (G₀ t) (W (T t 0)) (W (T t 1)) (W (T t 2))) := by
    ext W; rw [planeCostReal_def]
  rw [hfn]
  refine hcomb.congr_fderiv ?_
  ext dV
  simp only [planeCostRealFDeriv, cartographicErrorFDeriv, planeDistortionRealFDeriv,
    add_apply, sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Triangle stencil sparsity (`ms.tex:340`): for each triangle $T$, its differential contribution
to $\nabla \mathcal{C}(\mathcal{V})$ vanishes on any perturbation $d\mathcal{V}$ supported outside
the three vertices $\{T_0, T_1, T_2\}$ (so at most $6$ scalar components are nonzero). -/
theorem triangle_stencil_support {ιV : Type*}
    (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 3 → ιV)
    (dV : ιV → EuclideanSpace ℝ (Fin 2))
    (hsupp : dV (T 0) = 0 ∧ dV (T 1) = 0 ∧ dV (T 2) = 0) :
    edgeMatrix2DFDeriv T dV = 0 ∧ triangleAffineMatrixFDeriv G₀ T dV = 0 := by
  have hG : edgeMatrix2DFDeriv T dV = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [edgeMatrix2DFDeriv_apply, hsupp.1, hsupp.2.1, hsupp.2.2]
  refine ⟨hG, ?_⟩
  have hmul : Matrix.of (triangleAffineMatrixFDeriv G₀ T dV) = 0 := by
    rw [triangleAffineMatrixFDeriv_apply, hG, Matrix.of_zero, Matrix.zero_mul]
  ext i j
  exact congr_fun (congr_fun hmul i) j

/-- Real-valued polar quadrant boundary barrier $\delta^{\mathrm{boundary}}(\mathcal{V})$ on the
strictly admissible locus (`ms.tex:355–360`). -/
noncomputable def boundaryBarrierReal {ιV : Type*} (Q₀ Q₁ Q₂ Q₃ : Finset ιV)
    (pNorth pSouth : ιV) (V : ιV → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ v ∈ Q₀, (V v 0 - V pNorth 0)⁻¹) +
  (∑ v ∈ Q₁, (V pNorth 0 - V v 0)⁻¹) +
  (∑ v ∈ Q₂, (V pSouth 0 - V v 0)⁻¹) +
  (∑ v ∈ Q₃, (V v 0 - V pSouth 0)⁻¹)

/-- Exact Fréchet derivative of `boundaryBarrierReal` whenever all denominators are nonzero
(`ms.tex:364`). -/
noncomputable def boundaryBarrierRealFDeriv {ιV : Type*}
    (Q₀ Q₁ Q₂ Q₃ : Finset ιV) (pNorth pSouth : ιV)
    (V : ιV → EuclideanSpace ℝ (Fin 2)) :
    (ιV → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  let xCLM : ιV → (ιV → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ := fun v ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιV ↦ EuclideanSpace ℝ (Fin 2)) v)
  (∑ v ∈ Q₀, (-((V v 0 - V pNorth 0) ^ 2)⁻¹) • (xCLM v - xCLM pNorth)) +
  (∑ v ∈ Q₁, (-((V pNorth 0 - V v 0) ^ 2)⁻¹) • (xCLM pNorth - xCLM v)) +
  (∑ v ∈ Q₂, (-((V pSouth 0 - V v 0) ^ 2)⁻¹) • (xCLM pSouth - xCLM v)) +
  (∑ v ∈ Q₃, (-((V v 0 - V pSouth 0) ^ 2)⁻¹) • (xCLM v - xCLM pSouth))

theorem hasFDerivAt_boundaryBarrierReal {n : ℕ}
    (Q₀ Q₁ Q₂ Q₃ : Finset (Fin n)) (pNorth pSouth : Fin n)
    {V : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hQ₀ : ∀ v ∈ Q₀, V v 0 - V pNorth 0 ≠ 0)
    (hQ₁ : ∀ v ∈ Q₁, V pNorth 0 - V v 0 ≠ 0)
    (hQ₂ : ∀ v ∈ Q₂, V pSouth 0 - V v 0 ≠ 0)
    (hQ₃ : ∀ v ∈ Q₃, V v 0 - V pSouth 0 ≠ 0) :
    HasFDerivAt (boundaryBarrierReal Q₀ Q₁ Q₂ Q₃ pNorth pSouth)
      (boundaryBarrierRealFDeriv Q₀ Q₁ Q₂ Q₃ pNorth pSouth V) V := by
  let xCLM : Fin n → (Fin n → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ := fun v ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) v)
  have hdiff : ∀ (u w : Fin n) (hne : V u 0 - V w 0 ≠ 0),
      HasFDerivAt (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦ (W u 0 - W w 0)⁻¹)
        ((-((V u 0 - V w 0) ^ 2)⁻¹) • (xCLM u - xCLM w)) V := by
    intro u w hne
    have hlin : HasFDerivAt (fun W : Fin n → EuclideanSpace ℝ (Fin 2) ↦ W u 0 - W w 0)
        (xCLM u - xCLM w) V :=
      (xCLM u).hasFDerivAt.sub (xCLM w).hasFDerivAt
    exact (hasDerivAt_inv hne).comp_hasFDerivAt V hlin
  have h0 : HasFDerivAt (fun W ↦ ∑ v ∈ Q₀, (W v 0 - W pNorth 0)⁻¹)
      (∑ v ∈ Q₀, (-((V v 0 - V pNorth 0) ^ 2)⁻¹) • (xCLM v - xCLM pNorth)) V :=
    HasFDerivAt.fun_sum fun v hv ↦ hdiff v pNorth (hQ₀ v hv)
  have h1 : HasFDerivAt (fun W ↦ ∑ v ∈ Q₁, (W pNorth 0 - W v 0)⁻¹)
      (∑ v ∈ Q₁, (-((V pNorth 0 - V v 0) ^ 2)⁻¹) • (xCLM pNorth - xCLM v)) V :=
    HasFDerivAt.fun_sum fun v hv ↦ hdiff pNorth v (hQ₁ v hv)
  have h2 : HasFDerivAt (fun W ↦ ∑ v ∈ Q₂, (W pSouth 0 - W v 0)⁻¹)
      (∑ v ∈ Q₂, (-((V pSouth 0 - V v 0) ^ 2)⁻¹) • (xCLM pSouth - xCLM v)) V :=
    HasFDerivAt.fun_sum fun v hv ↦ hdiff pSouth v (hQ₂ v hv)
  have h3 : HasFDerivAt (fun W ↦ ∑ v ∈ Q₃, (W v 0 - W pSouth 0)⁻¹)
      (∑ v ∈ Q₃, (-((V v 0 - V pSouth 0) ^ 2)⁻¹) • (xCLM v - xCLM pSouth)) V :=
    HasFDerivAt.fun_sum fun v hv ↦ hdiff v pSouth (hQ₃ v hv)
  exact ((h0.add h1).add h2).add h3

end Papers.arxiv_2411_17129
