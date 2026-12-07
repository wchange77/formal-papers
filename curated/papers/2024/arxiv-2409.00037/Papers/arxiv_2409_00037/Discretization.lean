module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel E. Hurtado, Axel Osses, Rodrigo
   Quezada, "Methods based on Radon transform for non-affine deformable image registration of
   noisy images", arXiv:2409.00037 (v1), https://arxiv.org/abs/2409.00037. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Finite Element Discretization, Discrete Sinogram Similarities, and Error Metrics

This module formalizes Section 5 of `arXiv:2409.00037v1`:
1. The finite-dimensional continuous piecewise-linear finite element space $\mathcal{V}^h$ with
   nodal shape functions $\{N_A\}$ satisfying the Kronecker delta property
   $N_A(x^B) = \delta_{AB}$, and nodal displacement reconstruction $u^h(x) = \sum_A N_A(x) u_A$.
2. The strain-displacement matrix $B_A^T$, isotropic 2D Cauchy elasticity matrix $D$, and the
   discrete LEE quadratic form $\mathcal{S}^h(u^h) = \mathbf{u}^T \mathbf{K} \mathbf{u}$
   (Eq. `\eqref{eq:sch}`).
3. The discrete similarity measures $\mathcal{D}^h_{SSD}$, $\mathcal{D}^h_{RSSD}$, and
   $\mathcal{D}^h_{R^\#RSSD}$ together with their sinogram and backprojection matrix identities
   (Eqs. `\eqref{eq:RSSD_Discrete}`--`\eqref{eq:RSSDFromSinogram2}`).
4. The root mean square error $\mathrm{RMSE}(R, T)$ and the vector deformation field
   difference norm $\|F - G\|$.

## Source correspondence

From `arXiv:2409.00037v1` (`Article.tex`, Section 5):
* Shape functions & $\mathcal{V}^h$: `IsKroneckerDeltaNodes`, `femDisplacement`,
  `femDisplacement_at_node`.
* Eq. `\eqref{eq:sch}`: `strainDispTransposeMat`, `strainDispMat`, `cauchyElasticityMat`,
  `discreteLeeRegularizer`.
* Eqs. `\eqref{eq:RSSD_Discrete}`--`\eqref{eq:RSSDFromSinogram2}`: `discreteSSDSimilarity`,
  `discreteRSSDSimilarity`, `discreteRSSDSimilarity_eq_sinogram`, `discreteRSharpRSSDSimilarity`,
  `discreteRSharpRSSDSimilarity_eq_bp_sinogram`.
* Evaluation metrics: `imageRMSE`, `imageRMSE_eq_zero_iff`, `fieldDiffNorm`,
  `fieldDiffNorm_eq_zero_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_00037

open Matrix
open scoped BigOperators

/-! ### 1. Finite Element Space $\mathcal{V}^h$ and Kronecker Delta Interpolation -/

section FiniteElementSpace

/-- Nodal Kronecker delta property $N_A(x^B) = \delta_{AB}$ for a finite element shape-function
basis $\{N_A\}_{A=1}^{N_{dof}}$ at mesh nodes $\{x^B\}_{B=1}^{N_{dof}}$. -/
def IsKroneckerDeltaNodes {N_dof : ℕ}
    (N : Fin N_dof → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : Fin N_dof → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ A B : Fin N_dof, N A (x B) = if A = B then 1 else 0

/-- Finite element displacement reconstruction
$u^h(y) = \sum_{A=1}^{N_{dof}} N_A(y) u_A \in \mathcal{V}^h$. -/
def femDisplacement {N_dof : ℕ}
    (N : Fin N_dof → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : Fin N_dof → EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ A : Fin N_dof, N A y • u A

/-- Nodal interpolation identity: under the Kronecker delta property $N_A(x^B) = \delta_{AB}$,
the reconstructed field satisfies $u^h(x^B) = u_B$ at every mesh node $x^B$. -/
theorem femDisplacement_at_node {N_dof : ℕ}
    {N : Fin N_dof → EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : Fin N_dof → EuclideanSpace ℝ (Fin 2)}
    (hN : IsKroneckerDeltaNodes N x)
    (u : Fin N_dof → EuclideanSpace ℝ (Fin 2)) (B : Fin N_dof) :
    femDisplacement N u (x B) = u B := by
  unfold IsKroneckerDeltaNodes at hN
  simp only [femDisplacement, hN, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Additivity of `femDisplacement` in the nodal displacement vector. -/
theorem femDisplacement_add {N_dof : ℕ}
    (N : Fin N_dof → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u v : Fin N_dof → EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 2)) :
    femDisplacement N (u + v) y = femDisplacement N u y + femDisplacement N v y := by
  simp [femDisplacement, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `femDisplacement` in the nodal displacement vector. -/
theorem femDisplacement_smul {N_dof : ℕ}
    (N : Fin N_dof → EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : ℝ) (u : Fin N_dof → EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 2)) :
    femDisplacement N (c • u) y = c • femDisplacement N u y := by
  simp [femDisplacement, Pi.smul_apply, smul_smul, Finset.smul_sum, mul_comm]

/-- Zero nodal displacements produce the zero displacement field. -/
theorem femDisplacement_zero {N_dof : ℕ}
    (N : Fin N_dof → EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    femDisplacement N 0 y = 0 := by
  simp [femDisplacement]

end FiniteElementSpace

/-! ### 2. Strain-Displacement Matrix $B_A^T$, Cauchy Matrix $D$, and LEE Stiffness Form -/

section DiscreteElasticity

/-- The transposed strain-displacement matrix
$B_A^T = \begin{bmatrix} N_{A,1} & 0 & N_{A,2} \\ 0 & N_{A,2} & N_{A,1} \end{bmatrix}$
from Section 5. -/
def strainDispTransposeMat (dN1 dN2 : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![dN1, 0, dN2], ![0, dN2, dN1]]

/-- The strain-displacement matrix $B_A = (B_A^T)^T$ mapping planar nodal displacement
$(u_{A,1}, u_{A,2})^T$ to Voigt engineering strain $(\varepsilon_{11}, \varepsilon_{22},
2\varepsilon_{12})^T$. -/
def strainDispMat (dN1 dN2 : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  (strainDispTransposeMat dN1 dN2)ᵀ

/-- Action of $B_A$ on a planar nodal displacement $(u_1, u_2)^T$. -/
theorem strainDispMat_mulVec_eq (dN1 dN2 u1 u2 : ℝ) :
    (strainDispMat dN1 dN2).mulVec ![u1, u2] = ![dN1 * u1, dN2 * u2, dN2 * u1 + dN1 * u2] := by
  ext i
  fin_cases i
  · simp [strainDispMat, strainDispTransposeMat, mulVec, dotProduct]
  · simp [strainDispMat, strainDispTransposeMat, mulVec, dotProduct]
  · simp [strainDispMat, strainDispTransposeMat, mulVec, dotProduct]

/-- The isotropic 2D plane-strain Cauchy elasticity matrix
$D(\mu, \lambda) = \begin{bmatrix} \lambda + 2\mu & \lambda & 0 \\ \lambda & \lambda + 2\mu & 0 \\
0 & 0 & \mu \end{bmatrix}$ appearing in $K = \int_{\Omega^h} B_A^T D B_A\,d\Omega^h$. -/
def cauchyElasticityMat (μ lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![lam + 2 * μ, lam, 0], ![lam, lam + 2 * μ, 0], ![0, 0, μ]]

/-- Symmetry of the Cauchy elasticity matrix $D^T = D$. -/
theorem cauchyElasticityMat_transpose (μ lam : ℝ) :
    (cauchyElasticityMat μ lam)ᵀ = cauchyElasticityMat μ lam := by
  ext i j
  fin_cases i
  · fin_cases j
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl

/-- Explicit quadratic form $e^T D e = 2\mu(e_0^2 + e_1^2) + \lambda(e_0 + e_1)^2 + \mu e_2^2$
for Voigt engineering strain $e = (e_0, e_1, e_2)^T$. -/
theorem cauchyElasticityMat_quadForm_eq (μ lam : ℝ) (e : Fin 3 → ℝ) :
    e ⬝ᵥ (cauchyElasticityMat μ lam).mulVec e =
      2 * μ * (e 0 ^ 2 + e 1 ^ 2) + lam * (e 0 + e 1) ^ 2 + μ * e 2 ^ 2 := by
  simp [dotProduct, mulVec, cauchyElasticityMat, Fin.sum_univ_three]
  ring

/-- Coercivity lower bound $e^T D e \ge \min(\mu, 2\mu + 2\lambda) (e_0^2 + e_1^2 + e_2^2)$
when $\mu > 0$ and $2\mu + 2\lambda > 0$. -/
theorem cauchyElasticityMat_quadForm_ge {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + 2 * lam)
    (e : Fin 3 → ℝ) :
    min μ (2 * μ + 2 * lam) * (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2) ≤
      e ⬝ᵥ (cauchyElasticityMat μ lam).mulVec e := by
  rw [cauchyElasticityMat_quadForm_eq]
  have hid : 2 * μ * (e 0 ^ 2 + e 1 ^ 2) + lam * (e 0 + e 1) ^ 2 + μ * e 2 ^ 2 =
      (4 * μ + 4 * lam) * ((e 0 + e 1) / 2) ^ 2 +
        (4 * μ) * ((e 0 - e 1) / 2) ^ 2 + μ * e 2 ^ 2 := by ring
  rw [hid]
  let c := min μ (2 * μ + 2 * lam)
  have hc_nn : 0 ≤ c := le_min hμ.le hbulk.le
  have hc1 : c ≤ μ := min_le_left _ _
  have hc2 : c ≤ 2 * μ + 2 * lam := min_le_right _ _
  have hc3 : 2 * c ≤ 4 * μ + 4 * lam := by linarith
  have hc4 : 2 * c ≤ 4 * μ := by linarith
  have hsq1 : 0 ≤ ((e 0 + e 1) / 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ ((e 0 - e 1) / 2) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ e 2 ^ 2 := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hc3 hsq1
  have h2 := mul_le_mul_of_nonneg_right hc4 hsq2
  have h3 := mul_le_mul_of_nonneg_right hc1 hsq3
  have hsum : c * (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2) =
      (2 * c) * ((e 0 + e 1) / 2) ^ 2 + (2 * c) * ((e 0 - e 1) / 2) ^ 2 + c * e 2 ^ 2 := by ring
  linarith

/-- The discrete LEE regularizer quadratic form $\mathcal{S}^h(u^h) = \mathbf{u}^T \mathbf{K}
\mathbf{u}$ from Eq. `\eqref{eq:sch}`. -/
def discreteLeeRegularizer {N_dof : ℕ}
    (K : Matrix (Fin N_dof) (Fin N_dof) ℝ) (u : Fin N_dof → ℝ) : ℝ :=
  u ⬝ᵥ K.mulVec u

/-- Nonnegativity of $\mathcal{S}^h(\mathbf{u})$ for positive semidefinite stiffness matrix
$\mathbf{K}$. -/
theorem discreteLeeRegularizer_nonneg {N_dof : ℕ}
    {K : Matrix (Fin N_dof) (Fin N_dof) ℝ}
    (hK : ∀ v : Fin N_dof → ℝ, 0 ≤ v ⬝ᵥ K.mulVec v) (u : Fin N_dof → ℝ) :
    0 ≤ discreteLeeRegularizer K u :=
  hK u

/-- Directional derivative of $\mathcal{S}^h(\mathbf{u}) = \mathbf{u}^T \mathbf{K} \mathbf{u}$
for symmetric stiffness matrix $\mathbf{K}^T = \mathbf{K}$:
$\frac{d}{dt}\big|_{t=0} \mathcal{S}^h(\mathbf{u} + t\mathbf{v}) = 2 \mathbf{u}^T \mathbf{K}
\mathbf{v}$. -/
theorem hasDerivAt_discreteLeeRegularizer {N_dof : ℕ}
    {K : Matrix (Fin N_dof) (Fin N_dof) ℝ} (hK : Kᵀ = K)
    (u v : Fin N_dof → ℝ) :
    HasDerivAt (fun t : ℝ ↦ discreteLeeRegularizer K (u + t • v))
      (2 * (u ⬝ᵥ K.mulVec v)) 0 := by
  have hpoly : (fun t : ℝ ↦ discreteLeeRegularizer K (u + t • v)) =
      fun t : ℝ ↦ (u ⬝ᵥ K.mulVec u) + (2 * (u ⬝ᵥ K.mulVec v)) * t +
        (v ⬝ᵥ K.mulVec v) * t ^ 2 := by
    ext t
    simp only [discreteLeeRegularizer, mulVec_add, mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsym : v ⬝ᵥ K.mulVec u = u ⬝ᵥ K.mulVec v := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hKij : K j i = K i j := by simpa using congrArg (fun M ↦ M i j) hK
      rw [hKij]
      ring
    rw [hsym]
    ring
  rw [hpoly]
  have hd1 : HasDerivAt (fun t : ℝ ↦ (2 * (u ⬝ᵥ K.mulVec v)) * t)
      (2 * (u ⬝ᵥ K.mulVec v)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * (u ⬝ᵥ K.mulVec v))
  have hd2 : HasDerivAt (fun t : ℝ ↦ (v ⬝ᵥ K.mulVec v) * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (v ⬝ᵥ K.mulVec v)
  have hd := (hd1.const_add (u ⬝ᵥ K.mulVec u)).add hd2
  convert hd using 1
  ring

end DiscreteElasticity

/-! ### 3. Discrete Similarity Measures and Sinogram / Backprojection Identities -/

section DiscreteSimilarities

/-- Squared Frobenius norm $\|A\|_F^2 = \sum_{i,j} A_{ij}^2$ of a real matrix. -/
def frobeniusSqNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2

/-- Nonnegativity of `frobeniusSqNorm`. -/
theorem frobeniusSqNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusSqNorm A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `frobeniusSqNorm A = 0 ↔ A = 0`. -/
theorem frobeniusSqNorm_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSqNorm A = 0 ↔ A = 0 := by
  have h1 : (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) = 0 ↔
      ∀ i : Fin m, (∑ j : Fin n, (A i j) ^ 2) = 0 :=
    (Fintype.sum_eq_zero_iff_of_nonneg
      (fun i ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j))).trans funext_iff
  have h2 : ∀ i : Fin m, (∑ j : Fin n, (A i j) ^ 2) = 0 ↔ ∀ j : Fin n, (A i j) ^ 2 = 0 :=
    fun i ↦ (Fintype.sum_eq_zero_iff_of_nonneg (fun j ↦ sq_nonneg (A i j))).trans funext_iff
  rw [frobeniusSqNorm, h1]
  simp only [h2, sq_eq_zero_iff]
  constructor
  · intro h
    ext i j
    exact h i j
  · intro h i j
    rw [h, Matrix.zero_apply]

/-- Discrete SSD similarity measure
$\mathcal{D}^h_{SSD}(R, T; u^h) = \frac{4}{N^2} \|R - T_{u^h}\|_F^2$ from Section 5. -/
noncomputable def discreteSSDSimilarity {N : ℕ}
    (R T_uh : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (4 / (N : ℝ) ^ 2) * frobeniusSqNorm (R - T_uh)

/-- Discrete RSSD similarity measure (Eq. `\eqref{eq:RSSD_Discrete}`):
$\mathcal{D}^h_{RSSD}[R, T; u^h] = \frac{1}{2} \cdot \frac{2\pi}{N_\omega N_s}
  \sum_{\omega=1}^{N_\omega} \sum_{s=1}^{N_s} (\mathcal{R}(T_{u^h})[\omega, s] -
  \mathcal{R}(R)[\omega, s])^2$. -/
noncomputable def discreteRSSDSimilarity {N Nω Ns : ℕ}
    (R_op : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin Ns) (Fin Nω) ℝ)
    (R T_uh : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (2 * Real.pi / ((Nω : ℝ) * (Ns : ℝ))) *
    ∑ ω : Fin Nω, ∑ s : Fin Ns, (R_op T_uh s ω - R_op R s ω) ^ 2

/-- Sinogram matrix norm identity (Eq. `\eqref{eq:RSSDFromSinogram}`):
by linearity of the discrete Radon transform $\mathcal{R}$,
$\mathcal{D}^h_{RSSD}[R, T; u^h] = \frac{1}{2} \cdot \frac{2\pi}{N_\omega N_s}
  \|\mathrm{sinogram}(T_{u^h}) - \mathrm{sinogram}(R)\|_F^2$. -/
theorem discreteRSSDSimilarity_eq_sinogram {N Nω Ns : ℕ}
    (R_op : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin Ns) (Fin Nω) ℝ)
    (R T_uh : Matrix (Fin N) (Fin N) ℝ) :
    discreteRSSDSimilarity R_op R T_uh =
      (1 / 2 : ℝ) * (2 * Real.pi / ((Nω : ℝ) * (Ns : ℝ))) *
        frobeniusSqNorm (R_op T_uh - R_op R) := by
  rw [discreteRSSDSimilarity, frobeniusSqNorm, Finset.sum_comm]
  rfl

/-- Linearity of the discrete sinogram difference:
$\mathrm{sinogram}(T_{u^h}) - \mathrm{sinogram}(R) =
  \mathrm{sinogram}(T_{u^h} - R)$. -/
theorem discreteRSSDSimilarity_eq_sinogram_sub {N Nω Ns : ℕ}
    (R_op : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin Ns) (Fin Nω) ℝ)
    (R T_uh : Matrix (Fin N) (Fin N) ℝ) :
    discreteRSSDSimilarity R_op R T_uh =
      (1 / 2 : ℝ) * (2 * Real.pi / ((Nω : ℝ) * (Ns : ℝ))) *
        frobeniusSqNorm (R_op (T_uh - R)) := by
  rw [discreteRSSDSimilarity_eq_sinogram, map_sub]

/-- Discrete $R^\# RSSD$ similarity measure (Eq. `\eqref{eq:RSSD_Discrete2}`):
$\mathcal{D}^h_{R^\#RSSD}[R, T; u^h] = \frac{1}{2} \cdot \frac{4}{N^2}
  \sum_{i,j=1}^N (\mathcal{R}^\#(\mathcal{R}(T_{u^h}))(i, j) -
  \mathcal{R}^\#(\mathcal{R}(R))(i, j))^2$. -/
noncomputable def discreteRSharpRSSDSimilarity {N Nω Ns : ℕ}
    (R_op : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin Ns) (Fin Nω) ℝ)
    (BP_op : Matrix (Fin Ns) (Fin Nω) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ)
    (R T_uh : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (4 / (N : ℝ) ^ 2) *
    ∑ i : Fin N, ∑ j : Fin N, (BP_op (R_op T_uh) i j - BP_op (R_op R) i j) ^ 2

/-- Backprojection-of-sinogram matrix norm identity (Eq. `\eqref{eq:RSSDFromSinogram2}`):
$\mathcal{D}^h_{R^\#RSSD}[R, T; u^h] = \frac{1}{2} \cdot \frac{4}{N^2}
  \|\mathrm{BP}(\mathrm{sinogram}(T_{u^h})) -
  \mathrm{BP}(\mathrm{sinogram}(R))\|_F^2$. -/
theorem discreteRSharpRSSDSimilarity_eq_bp_sinogram {N Nω Ns : ℕ}
    (R_op : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin Ns) (Fin Nω) ℝ)
    (BP_op : Matrix (Fin Ns) (Fin Nω) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ)
    (R T_uh : Matrix (Fin N) (Fin N) ℝ) :
    discreteRSharpRSSDSimilarity R_op BP_op R T_uh =
      (1 / 2 : ℝ) * (4 / (N : ℝ) ^ 2) *
        frobeniusSqNorm (BP_op (R_op T_uh) - BP_op (R_op R)) := by
  rfl

/-- Linearity of the discrete backprojection-of-sinogram difference:
$\mathrm{BP}(\mathrm{sinogram}(T_{u^h})) -
  \mathrm{BP}(\mathrm{sinogram}(R)) =
  \mathrm{BP}(\mathrm{sinogram}(T_{u^h} - R))$. -/
theorem discreteRSharpRSSDSimilarity_eq_bp_sinogram_sub {N Nω Ns : ℕ}
    (R_op : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin Ns) (Fin Nω) ℝ)
    (BP_op : Matrix (Fin Ns) (Fin Nω) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ)
    (R T_uh : Matrix (Fin N) (Fin N) ℝ) :
    discreteRSharpRSSDSimilarity R_op BP_op R T_uh =
      (1 / 2 : ℝ) * (4 / (N : ℝ) ^ 2) *
        frobeniusSqNorm (BP_op (R_op (T_uh - R))) := by
  rw [discreteRSharpRSSDSimilarity_eq_bp_sinogram, map_sub, map_sub]

end DiscreteSimilarities

/-! ### 4. Image RMSE and Vector Deformation Field Difference Norm -/

section ErrorMetrics

/-- Root mean square error between two $N \times N$ discrete images $R$ and $T$ (Section 5):
$\mathrm{RMSE}(R, T) = \sqrt{\frac{1}{N^2} \sum_{i,j=1}^N (R_{ij} - T_{ij})^2}$. -/
noncomputable def imageRMSE {N : ℕ} (R T : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Real.sqrt ((1 / (N : ℝ) ^ 2) * frobeniusSqNorm (R - T))

/-- Nonnegativity of `imageRMSE`. -/
theorem imageRMSE_nonneg {N : ℕ} (R T : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ imageRMSE R T :=
  Real.sqrt_nonneg _

/-- Symmetry $\mathrm{RMSE}(R, T) = \mathrm{RMSE}(T, R)$. -/
theorem imageRMSE_symm {N : ℕ} (R T : Matrix (Fin N) (Fin N) ℝ) :
    imageRMSE R T = imageRMSE T R := by
  simp only [imageRMSE, frobeniusSqNorm, Matrix.sub_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Identity $\mathrm{RMSE}(R, R) = 0$. -/
@[simp]
theorem imageRMSE_self {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    imageRMSE R R = 0 := by
  simp [imageRMSE, frobeniusSqNorm]

/-- Definiteness of `imageRMSE` for $N \ge 1$: $\mathrm{RMSE}(R, T) = 0 \iff R = T$. -/
theorem imageRMSE_eq_zero_iff {N : ℕ} (hN : 0 < N) (R T : Matrix (Fin N) (Fin N) ℝ) :
    imageRMSE R T = 0 ↔ R = T := by
  rw [imageRMSE, Real.sqrt_eq_zero (mul_nonneg (by positivity) (frobeniusSqNorm_nonneg _)),
    mul_eq_zero]
  have hN_ne : (1 / (N : ℝ) ^ 2) ≠ 0 := by positivity
  simp only [hN_ne, false_or, frobeniusSqNorm_eq_zero_iff, sub_eq_zero]

/-- Vector deformation field difference norm on a discrete object of interest with $M$ points
(Section 5): $\|F - G\| = \sqrt{\|F_1 - G_1\|_2^2 + \|F_2 - G_2\|_2^2}$. -/
noncomputable def fieldDiffNorm {M : ℕ}
    (F G : Fin 2 → EuclideanSpace ℝ (Fin M)) : ℝ :=
  Real.sqrt (‖F 0 - G 0‖ ^ 2 + ‖F 1 - G 1‖ ^ 2)

/-- Nonnegativity of `fieldDiffNorm`. -/
theorem fieldDiffNorm_nonneg {M : ℕ}
    (F G : Fin 2 → EuclideanSpace ℝ (Fin M)) :
    0 ≤ fieldDiffNorm F G :=
  Real.sqrt_nonneg _

/-- Symmetry $\|F - G\| = \|G - F\|$. -/
theorem fieldDiffNorm_symm {M : ℕ}
    (F G : Fin 2 → EuclideanSpace ℝ (Fin M)) :
    fieldDiffNorm F G = fieldDiffNorm G F := by
  simp only [fieldDiffNorm, norm_sub_rev]

/-- Identity $\|F - F\| = 0$. -/
@[simp]
theorem fieldDiffNorm_self {M : ℕ}
    (F : Fin 2 → EuclideanSpace ℝ (Fin M)) :
    fieldDiffNorm F F = 0 := by
  simp [fieldDiffNorm]

/-- Definiteness: $\|F - G\| = 0 \iff F = G$. -/
theorem fieldDiffNorm_eq_zero_iff {M : ℕ}
    (F G : Fin 2 → EuclideanSpace ℝ (Fin M)) :
    fieldDiffNorm F G = 0 ↔ F = G := by
  rw [fieldDiffNorm, Real.sqrt_eq_zero (by positivity),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · intro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · intro h
    subst h
    exact ⟨rfl, rfl⟩

end ErrorMetrics

end Papers.arxiv_2409_00037
