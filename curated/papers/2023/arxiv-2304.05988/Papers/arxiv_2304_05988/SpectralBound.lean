module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipa Valdeira, Cláudia Soares, João
   Gomes, "Parameter-free Maximum Likelihood Localization of a Network of Moving Agents from
   Ranges, Bearings and Velocity measurements", arXiv:2304.05988v2,
   https://arxiv.org/abs/2304.05988v2, DOI: https://doi.org/10.1016/j.sigpro.2024.109471. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2304_05988.CompositeObjective

import PaperLib.Analysis.Matrix.Cholesky
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Lipschitz Bound for the Dynamic Range-Bearing-Velocity Hessian

Explicit spectral-norm upper bound on the dynamic localization Hessian `matM` and concrete
`L`-smoothness certificate for `quadObj` under standard Lean axioms, formalizing Section 4.1 and
Appendix A of Filipa Valdeira, Cláudia Soares, and João Gomes,
*Parameter-free Maximum Likelihood Localization of a Network of Moving Agents from Ranges,
Bearings and Velocity measurements* (`ML_DynRangeBearing.tex`,
`arXiv:2304.05988v2`).

## Main declarations

- **Block Gram spectral identities**: `Papers.arxiv_2304_05988.matM_l2_opNorm_le_add`,
  `Papers.arxiv_2304_05988.matM1_l2_opNorm_eq_maxEigenvalue`,
  `Papers.arxiv_2304_05988.matM2_l2_opNorm_eq_maxEigenvalue`,
  `Papers.arxiv_2304_05988.matM3_l2_opNorm_eq_maxEigenvalue`,
  `Papers.arxiv_2304_05988.matM_l2_opNorm_eq_maxEigenvalue`,
  `Papers.arxiv_2304_05988.matM1_l2_opNorm_eq_sqrt_maxEigenvalue`,
  `Papers.arxiv_2304_05988.matM2_l2_opNorm_eq_sqrt_maxEigenvalue`,
  `Papers.arxiv_2304_05988.matM3_l2_opNorm_eq_sqrt_maxEigenvalue`,
  `Papers.arxiv_2304_05988.matM1_l2_opNorm_eq_blkB1_mul_transpose`,
  `Papers.arxiv_2304_05988.matM2_l2_opNorm_eq_blkB2_mul_transpose`,
  `Papers.arxiv_2304_05988.matM3_l2_opNorm_eq_blkB3_mul_transpose`,
  `Papers.arxiv_2304_05988.l2_opNorm_blkB1_mul_transpose_le`,
  `Papers.arxiv_2304_05988.l2_opNorm_blkB2_mul_transpose_le`,
  `Papers.arxiv_2304_05988.l2_opNorm_blkB3_mul_transpose_le`.
- **Spatial, anchor, and temporal Gram bounds**:
  `Papers.arxiv_2304_05988.transpose_nodeEdgeMat_mul_self_eq_lapMatrix`,
  `Papers.arxiv_2304_05988.l2_opNorm_nodeEdgeMat_mul_transpose_le`,
  `Papers.arxiv_2304_05988.l2_opNorm_matA_mul_transpose_le`,
  `Papers.arxiv_2304_05988.transpose_anchorSelMat_mul_self`,
  `Papers.arxiv_2304_05988.l2_opNorm_anchorSelMat_mul_transpose_le`,
  `Papers.arxiv_2304_05988.l2_opNorm_matE_mul_transpose_le`,
  `Papers.arxiv_2304_05988.velMaxDegree`,
  `Papers.arxiv_2304_05988.pathGraph_degree_le_velMaxDegree`,
  `Papers.arxiv_2304_05988.transpose_velStepMat_mul_self_eq_lapMatrix`,
  `Papers.arxiv_2304_05988.l2_opNorm_velStepMat_mul_transpose_le`,
  `Papers.arxiv_2304_05988.l2_opNorm_matN_mul_transpose_le`.
- **Noise bounds, Lipschitz constant, and network specialization**:
  `Papers.arxiv_2304_05988.l2_opNorm_sigN_le`, `Papers.arxiv_2304_05988.l2_opNorm_sigA_le`,
  `Papers.arxiv_2304_05988.l2_opNorm_sigV_le`, `Papers.arxiv_2304_05988.lipschitzUpperBound`,
  `Papers.arxiv_2304_05988.lipschitzUpperBound_pos`,
  `Papers.arxiv_2304_05988.l2_opNorm_matM_le_lipschitzUpperBound`,
  `Papers.arxiv_2304_05988.hasLipschitzGrad_quadObj_of_lipschitzUpperBound`,
  `Papers.arxiv_2304_05988.maxAnchorDegree`, `Papers.arxiv_2304_05988.minRangeStd`,
  `Papers.arxiv_2304_05988.minAnchorStd`, `Papers.arxiv_2304_05988.minVelStd`,
  `Papers.arxiv_2304_05988.l2_opNorm_matM_le_networkBounds`,
  `Papers.arxiv_2304_05988.hasLipschitzGrad_quadObj_of_networkBounds`.

## Source correspondence

From `ML_DynRangeBearing.tex`:
- Section 4.1 (`\label{sec:FISTA_instantiation}`,
  lines 332–357): `lipschitzUpperBound`, `velMaxDegree`,
  `hasLipschitzGrad_quadObj_of_lipschitzUpperBound`.
- Appendix A (`\label{Appendix_Lipschitz_cte}`, Eqs. (A.1)–(A.2), lines 542–603):
  `matM_l2_opNorm_le_add`,
  `matM1_l2_opNorm_eq_maxEigenvalue`, `matM1_l2_opNorm_eq_sqrt_maxEigenvalue`,
  `matM1_l2_opNorm_eq_blkB1_mul_transpose`, `l2_opNorm_blkB1_mul_transpose_le`,
  `l2_opNorm_matA_mul_transpose_le`, `l2_opNorm_matE_mul_transpose_le`,
  `l2_opNorm_matN_mul_transpose_le`, `l2_opNorm_sigN_le`, `l2_opNorm_sigA_le`,
  `l2_opNorm_sigV_le`, `l2_opNorm_matM_le_lipschitzUpperBound`.

## Formalization notes

- Appendix A (line 593) writes `A A^T` for the Laplacian of the virtual spatial network, and
  Section 4.1 (line 357) and Appendix A (line 590) refer to `\sigma_N`, `\sigma_A`, `\sigma_V`
  as maximum values of `\Sigma_N`, `\Sigma_A`, `\Sigma_V` while writing `1 / \sigma_N^2`,
  `1 / \sigma_A^2`, `1 / \sigma_V^2` in Eq. (A.2) `\eqref{Lip_manipulation}` (lines 567–590);
  in our row-indexed incidence convention `(nodeEdgeMat D)ᵀ * nodeEdgeMat D =
  N.rangeGraph.lapMatrix ℝ` while `‖C Cᵀ‖ = ‖Cᵀ C‖`, and `σN, σA, σV` denote positive lower
  bounds on the respective noise standard deviations.
-/

public section

open scoped InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2304_05988

/-! ### Block Gram spectral identities -/

section GramNormIdentities

variable {V K : Type*} {p T : ℕ}

/-- Subadditivity bound on the spectral norm of `matM`: `‖M‖ ≤ ‖M₁‖ + ‖M₂‖ + ‖M₃‖`. -/
theorem matM_l2_opNorm_le_add [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    ‖matM N D‖ ≤ ‖matM1 N D‖ + ‖matM2 N D‖ + ‖matM3 N D‖ := by
  rw [matM_def]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

/-- Positive semidefiniteness of `M₁ᵀ M₁`. -/
theorem matM1_transpose_mul_self_posSemidef [Fintype V] (N : DynLocNetwork V K p T)
    (D : Digraph V) [Fintype (Arc D)] : ((matM1 N D)ᵀ * matM1 N D).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (matM1 N D)
/-- Positive semidefiniteness of `M₂ᵀ M₂`. -/
theorem matM2_transpose_mul_self_posSemidef [Fintype V] (N : DynLocNetwork V K p T)
    (D : Digraph V) [Fintype (Arc D)] : ((matM2 N D)ᵀ * matM2 N D).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (matM2 N D)
/-- Positive semidefiniteness of `M₃ᵀ M₃`. -/
theorem matM3_transpose_mul_self_posSemidef [Fintype V] (N : DynLocNetwork V K p T)
    (D : Digraph V) [Fintype (Arc D)] : ((matM3 N D)ᵀ * matM3 N D).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (matM3 N D)
/-- Positive semidefiniteness of `Mᵀ M`. -/
theorem matM_transpose_mul_self_posSemidef [Fintype V] (N : DynLocNetwork V K p T)
    (D : Digraph V) [Fintype (Arc D)] : ((matM N D)ᵀ * matM N D).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (matM N D)

/-- Spectral norm of the symmetric PSD block `matM1` equals its maximum eigenvalue. -/
theorem matM1_l2_opNorm_eq_maxEigenvalue [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    [Nonempty (ZIdx V N.anchorRange D p T)] :
    ‖matM1 N D‖ = (matM1_posSemidef N D).isHermitian.maxEigenvalue :=
  (matM1_posSemidef N D).l2_opNorm_eq_maxEigenvalue
/-- Spectral norm of the symmetric PSD block `matM2` equals its maximum eigenvalue. -/
theorem matM2_l2_opNorm_eq_maxEigenvalue [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    [Nonempty (ZIdx V N.anchorRange D p T)] :
    ‖matM2 N D‖ = (matM2_posSemidef N D).isHermitian.maxEigenvalue :=
  (matM2_posSemidef N D).l2_opNorm_eq_maxEigenvalue
/-- Spectral norm of the symmetric PSD block `matM3` equals its maximum eigenvalue. -/
theorem matM3_l2_opNorm_eq_maxEigenvalue [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    [Nonempty (ZIdx V N.anchorRange D p T)] :
    ‖matM3 N D‖ = (matM3_posSemidef N D).isHermitian.maxEigenvalue :=
  (matM3_posSemidef N D).l2_opNorm_eq_maxEigenvalue
/-- Spectral norm of the total symmetric PSD Hessian `matM` equals its maximum eigenvalue. -/
theorem matM_l2_opNorm_eq_maxEigenvalue [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    [Nonempty (ZIdx V N.anchorRange D p T)] :
    ‖matM N D‖ = (matM_posSemidef N D).isHermitian.maxEigenvalue :=
  (matM_posSemidef N D).l2_opNorm_eq_maxEigenvalue

/-- Singular-value representation `‖matM1 N D‖ = √(λ_max(M₁ᵀ M₁))`. -/
theorem matM1_l2_opNorm_eq_sqrt_maxEigenvalue [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    [Nonempty (ZIdx V N.anchorRange D p T)] :
    ‖matM1 N D‖ =
      Real.sqrt (matM1_transpose_mul_self_posSemidef N D).isHermitian.maxEigenvalue := by
  rw [← (matM1_transpose_mul_self_posSemidef N D).l2_opNorm_eq_maxEigenvalue,
    Matrix.l2_opNorm_transpose_mul_self, Real.sqrt_sq (norm_nonneg _)]
/-- Singular-value representation `‖matM2 N D‖ = √(λ_max(M₂ᵀ M₂))`. -/
theorem matM2_l2_opNorm_eq_sqrt_maxEigenvalue [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    [Nonempty (ZIdx V N.anchorRange D p T)] :
    ‖matM2 N D‖ =
      Real.sqrt (matM2_transpose_mul_self_posSemidef N D).isHermitian.maxEigenvalue := by
  rw [← (matM2_transpose_mul_self_posSemidef N D).l2_opNorm_eq_maxEigenvalue,
    Matrix.l2_opNorm_transpose_mul_self, Real.sqrt_sq (norm_nonneg _)]
/-- Singular-value representation `‖matM3 N D‖ = √(λ_max(M₃ᵀ M₃))`. -/
theorem matM3_l2_opNorm_eq_sqrt_maxEigenvalue [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    [Nonempty (ZIdx V N.anchorRange D p T)] :
    ‖matM3 N D‖ =
      Real.sqrt (matM3_transpose_mul_self_posSemidef N D).isHermitian.maxEigenvalue := by
  rw [← (matM3_transpose_mul_self_posSemidef N D).l2_opNorm_eq_maxEigenvalue,
    Matrix.l2_opNorm_transpose_mul_self, Real.sqrt_sq (norm_nonneg _)]

private lemma l2_opNorm_transpose_mul_self_eq_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) : ‖Bᵀ * B‖ = ‖B * Bᵀ‖ := by
  rw [Matrix.l2_opNorm_transpose_mul_self, ← Matrix.l2_opNorm_transpose B,
    ← Matrix.l2_opNorm_transpose_mul_self Bᵀ, Matrix.transpose_transpose]

private lemma l2_opNorm_sq_eq_mul_transpose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (B : Matrix m n ℝ) : ‖B‖ ^ 2 = ‖B * Bᵀ‖ := by
  rw [← Matrix.l2_opNorm_transpose_mul_self, l2_opNorm_transpose_mul_self_eq_mul_transpose]

/-- Row-Gram spectral norm identity `‖matM1 N D‖ = ‖B₁ B₁ᵀ‖`. -/
theorem matM1_l2_opNorm_eq_blkB1_mul_transpose [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    ‖matM1 N D‖ = ‖blkB1 N D * (blkB1 N D)ᵀ‖ := by
  rw [matM1_def, l2_opNorm_transpose_mul_self_eq_mul_transpose]
/-- Row-Gram spectral norm identity `‖matM2 N D‖ = ‖B₂ B₂ᵀ‖`. -/
theorem matM2_l2_opNorm_eq_blkB2_mul_transpose [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    ‖matM2 N D‖ = ‖blkB2 N D * (blkB2 N D)ᵀ‖ := by
  rw [matM2_def, l2_opNorm_transpose_mul_self_eq_mul_transpose]
/-- Row-Gram spectral norm identity `‖matM3 N D‖ = ‖B₃ B₃ᵀ‖`. -/
theorem matM3_l2_opNorm_eq_blkB3_mul_transpose [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    ‖matM3 N D‖ = ‖blkB3 N D * (blkB3 N D)ᵀ‖ := by
  rw [matM3_def, l2_opNorm_transpose_mul_self_eq_mul_transpose]

private lemma l2_opNorm_weighted_gram_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (S : Matrix m m ℝ) (G : Matrix m n ℝ) :
    ‖S * (G * Gᵀ + 1) * S‖ ≤ ‖S‖ ^ 2 * (‖G * Gᵀ‖ + 1) := by
  classical
  have h1 : ‖(1 : Matrix m m ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hmul : ‖S * (G * Gᵀ + 1) * S‖ ≤ ‖S‖ * ‖G * Gᵀ + 1‖ * ‖S‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg S))
  calc ‖S * (G * Gᵀ + 1) * S‖ ≤ ‖S‖ * ‖G * Gᵀ + 1‖ * ‖S‖ := hmul
    _ = ‖S‖ ^ 2 * ‖G * Gᵀ + 1‖ := by ring
    _ ≤ ‖S‖ ^ 2 * (‖G * Gᵀ‖ + 1) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl h1)) (sq_nonneg _)

/-- Weighted node-node Gram bound: `‖B₁ B₁ᵀ‖ ≤ ‖Σ_N‖² (‖A Aᵀ‖ + 1)`. -/
theorem l2_opNorm_blkB1_mul_transpose_le [Fintype V] [DecidableEq V]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    ‖blkB1 N D * (blkB1 N D)ᵀ‖ ≤ ‖sigN N D‖ ^ 2 * (‖matA D p T * (matA D p T)ᵀ‖ + 1) := by
  rw [blkB1_mul_transpose]; exact l2_opNorm_weighted_gram_le (sigN N D) (matA D p T)
/-- Weighted anchor Gram bound: `‖B₂ B₂ᵀ‖ ≤ ‖Σ_A‖² (‖E Eᵀ‖ + 1)`. -/
theorem l2_opNorm_blkB2_mul_transpose_le [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    ‖blkB2 N D * (blkB2 N D)ᵀ‖ ≤
      ‖sigA N‖ ^ 2 * (‖matE N.anchorRange p T * (matE N.anchorRange p T)ᵀ‖ + 1) := by
  rw [blkB2_mul_transpose]; exact l2_opNorm_weighted_gram_le (sigA N) (matE N.anchorRange p T)
/-- Weighted velocity Gram bound: `‖B₃ B₃ᵀ‖ ≤ ‖Σ_V‖² (‖N Nᵀ‖ + 1)`. -/
theorem l2_opNorm_blkB3_mul_transpose_le [Fintype V] [DecidableEq V]
    (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    ‖blkB3 N D * (blkB3 N D)ᵀ‖ ≤ ‖sigV N‖ ^ 2 * (‖matN V p T * (matN V p T)ᵀ‖ + 1) := by
  rw [blkB3_mul_transpose]; exact l2_opNorm_weighted_gram_le (sigV N) (matN V p T)

end GramNormIdentities

/-! ### Spatial, anchor, and temporal Gram bounds -/

section SpatialAnchorTemporalBounds

variable {V K : Type*} {p T : ℕ}

private lemma l2_opNorm_lapMatrix_le_two_mul [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) :
    ‖G.lapMatrix ℝ‖ ≤ 2 * (d : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Subsingleton.elim (G.lapMatrix ℝ) 0, norm_zero]; positivity
  · have hquad : ∀ x : V → ℝ, x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) ≤ 2 * (d : ℝ) * (x ⬝ᵥ x) := by
      intro x
      have h2 : 2 * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) =
          ∑ u : V, ∑ v ∈ G.neighborFinset u, 2 * (x u * (x u - x v)) := by
        simp only [dotProduct, SimpleGraph.lapMatrix_mulVec_apply', Finset.mul_sum]
      have hle : ∑ u : V, ∑ v ∈ G.neighborFinset u, 2 * (x u * (x u - x v)) ≤
          ∑ u : V, ∑ v ∈ G.neighborFinset u, (3 * x u ^ 2 + x v ^ 2) := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        nlinarith [sq_nonneg (x u + x v)]
      have hsum1 : (∑ u : V, ∑ v ∈ G.neighborFinset u, 3 * x u ^ 2) =
          3 * ∑ u : V, (G.degree u : ℝ) * x u ^ 2 := by
        simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      have hsum2 : (∑ u : V, ∑ v ∈ G.neighborFinset u, x v ^ 2) =
          ∑ u : V, (G.degree u : ℝ) * x u ^ 2 := by
        calc (∑ u : V, ∑ v ∈ G.neighborFinset u, x v ^ 2)
            = ∑ u : V, ∑ v : V, if G.Adj u v then x v ^ 2 else 0 := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                ext v; simp [SimpleGraph.mem_neighborFinset]
          _ = ∑ v : V, ∑ u : V, if G.Adj v u then x v ^ 2 else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
                simp only [G.adj_comm]
          _ = ∑ v : V, (G.degree v : ℝ) * x v ^ 2 := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [G.degree_eq_sum_if_adj (R := ℝ) v, Finset.sum_mul]
                simp only [ite_mul, one_mul, zero_mul]
      have hdeg_sum : ∑ u : V, (G.degree u : ℝ) * x u ^ 2 ≤ (d : ℝ) * (x ⬝ᵥ x) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [← sq]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd u)) (sq_nonneg (x u))
      have hbound : 2 * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) ≤ 4 * (d : ℝ) * (x ⬝ᵥ x) := by
        calc 2 * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x))
            = ∑ u : V, ∑ v ∈ G.neighborFinset u, 2 * (x u * (x u - x v)) := h2
          _ ≤ ∑ u : V, ∑ v ∈ G.neighborFinset u, (3 * x u ^ 2 + x v ^ 2) := hle
          _ = (∑ u : V, ∑ v ∈ G.neighborFinset u, 3 * x u ^ 2) +
                (∑ u : V, ∑ v ∈ G.neighborFinset u, x v ^ 2) := by
                simp_rw [Finset.sum_add_distrib]
          _ = 4 * ∑ u : V, (G.degree u : ℝ) * x u ^ 2 := by rw [hsum1, hsum2]; ring
          _ ≤ 4 * ((d : ℝ) * (x ⬝ᵥ x)) := by linarith
          _ = 4 * (d : ℝ) * (x ⬝ᵥ x) := by ring
      linarith
    have hpsd := G.posSemidef_lapMatrix ℝ
    rw [hpsd.l2_opNorm_eq_maxEigenvalue]
    obtain ⟨i, hi⟩ := hpsd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hi]
    let u := hpsd.isHermitian.eigenvectorBasis i
    have hmul : G.lapMatrix ℝ *ᵥ u.ofLp = hpsd.isHermitian.eigenvalues i • u.ofLp :=
      hpsd.isHermitian.mulVec_eigenvectorBasis i
    have hnorm : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      have hu := hpsd.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one i
      have hsq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
      rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] at hsq
    have heig : hpsd.isHermitian.eigenvalues i = u.ofLp ⬝ᵥ (G.lapMatrix ℝ *ᵥ u.ofLp) := by
      rw [hmul, dotProduct_smul, smul_eq_mul, hnorm, mul_one]
    rw [heig]
    have hqu := hquad u.ofLp
    rwa [hnorm, mul_one] at hqu

/-- For any orientation `D` of a finite simple graph `G`, `(nodeEdgeMat D)ᵀ * nodeEdgeMat D`
equals the graph Laplacian `G.lapMatrix ℝ`. -/
theorem transpose_nodeEdgeMat_mul_self_eq_lapMatrix_of_isOrientationOf [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype (Arc D)]
    (hD : D.IsOrientationOf G) : (nodeEdgeMat D)ᵀ * nodeEdgeMat D = G.lapMatrix ℝ := by
  classical
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.diagonal_apply, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    have hself : ¬ G.Adj u u := G.loopless.irrefl u
    simp only [↓reduceIte, hself, sub_zero]
    have hterm : ∀ e : Arc D, nodeEdgeMat D e u * nodeEdgeMat D e u =
        (if e.1.1 = u then (1 : ℝ) else 0) + (if e.1.2 = u then (1 : ℝ) else 0) := fun e ↦ by
      rw [nodeEdgeMat_apply_of_isOrientationOf hD]
      have hne : e.1.1 ≠ e.1.2 := e.ne_of_isOrientationOf hD
      by_cases h1 : u = e.1.1
      · subst h1; simp [hne.symm]
      · by_cases h2 : u = e.1.2
        · subst h2; simp [h1, Ne.symm h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole]
    have hout : (Finset.univ.filter fun e : Arc D ↦ e.1.1 = u).card = D.outDegree u := by
      rw [D.outDegree_eq_card_filter]
      refine Finset.card_bij (fun e _ ↦ e.1.2) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        have he' : e.1.1 = u := he.2
        exact ⟨Finset.mem_univ _, he' ▸ e.2⟩
      · intro e₁ he₁ e₂ he₂ h
        rw [Finset.mem_filter] at he₁ he₂
        exact Arc.ext (he₁.2.trans he₂.2.symm) h
      · intro w hw
        rw [Finset.mem_filter] at hw
        exact ⟨⟨(u, w), hw.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hin : (Finset.univ.filter fun e : Arc D ↦ e.1.2 = u).card = D.inDegree u := by
      rw [D.inDegree_eq_card_filter]
      refine Finset.card_bij (fun e _ ↦ e.1.1) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        have he' : e.1.2 = u := he.2
        exact ⟨Finset.mem_univ _, he' ▸ e.2⟩
      · intro e₁ he₁ e₂ he₂ h
        rw [Finset.mem_filter] at he₁ he₂
        exact Arc.ext h (he₁.2.trans he₂.2.symm)
      · intro w hw
        rw [Finset.mem_filter] at hw
        exact ⟨⟨(w, u), hw.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hout, hin, ← Nat.cast_add, hD.outDegree_add_inDegree u]
  · simp only [huv, ↓reduceIte, zero_sub]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      rcases hD.adj_or_adj_of_adj hadj with huv' | hvu'
      · rw [Finset.sum_eq_single ⟨(u, v), huv'⟩]
        · rw [nodeEdgeMat_apply_of_isOrientationOf hD, nodeEdgeMat_apply_of_isOrientationOf hD]
          simp [Ne.symm huv]
        · intro e _ he
          rw [nodeEdgeMat_apply_of_isOrientationOf hD, nodeEdgeMat_apply_of_isOrientationOf hD]
          by_cases h1 : u = e.1.1
          · by_cases h2 : v = e.1.2
            · exact False.elim (he (Arc.ext h1.symm h2.symm))
            · by_cases h4 : v = e.1.1
              · exact False.elim (huv (h1.trans h4.symm))
              · simp [h1, h2, h4]
          · by_cases h3 : u = e.1.2
            · by_cases h4 : v = e.1.1
              · exact False.elim (hD.isOriented.not_adj_symm huv' (h4 ▸ h3 ▸ e.2))
              · by_cases h2 : v = e.1.2
                · exact False.elim (huv (h3.trans h2.symm))
                · simp [h3, h4, h2]
            · simp [h1, h3]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · rw [Finset.sum_eq_single ⟨(v, u), hvu'⟩]
        · rw [nodeEdgeMat_apply_of_isOrientationOf hD, nodeEdgeMat_apply_of_isOrientationOf hD]
          simp [huv]
        · intro e _ he
          rw [nodeEdgeMat_apply_of_isOrientationOf hD, nodeEdgeMat_apply_of_isOrientationOf hD]
          by_cases h1 : u = e.1.1
          · by_cases h2 : v = e.1.2
            · exact False.elim (hD.isOriented.not_adj_symm hvu' (h1 ▸ h2 ▸ e.2))
            · by_cases h4 : v = e.1.1
              · exact False.elim (huv (h1.trans h4.symm))
              · simp [h1, h2, h4]
          · by_cases h3 : u = e.1.2
            · by_cases h4 : v = e.1.1
              · exact False.elim (he (Arc.ext h4.symm h3.symm))
              · by_cases h2 : v = e.1.2
                · exact False.elim (huv (h3.trans h2.symm))
                · simp [h3, h4, h2]
            · simp [h1, h3]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [hadj, ↓reduceIte, neg_zero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [nodeEdgeMat_apply_of_isOrientationOf hD, nodeEdgeMat_apply_of_isOrientationOf hD]
      have heG := e.graph_adj_of_isOrientationOf hD
      by_cases h1 : u = e.1.1
      · by_cases h2 : v = e.1.2
        · exact False.elim (hadj (h1 ▸ h2 ▸ heG))
        · by_cases h4 : v = e.1.1
          · exact False.elim (huv (h1.trans h4.symm))
          · simp [h1, h2, h4]
      · by_cases h3 : u = e.1.2
        · by_cases h4 : v = e.1.1
          · exact False.elim (hadj ((h3 ▸ h4 ▸ heG).symm))
          · by_cases h2 : v = e.1.2
            · exact False.elim (huv (h3.trans h2.symm))
            · simp [h3, h4, h2]
        · simp [h1, h3]

/-- Orientation incidence Gram matrix `(nodeEdgeMat D)ᵀ * nodeEdgeMat D` equals
`N.rangeGraph.lapMatrix ℝ`. -/
theorem transpose_nodeEdgeMat_mul_self_eq_lapMatrix [Fintype V] [DecidableEq V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    [DecidableRel N.rangeGraph.Adj] (hD : D.IsOrientationOf N.rangeGraph) :
    (nodeEdgeMat D)ᵀ * nodeEdgeMat D = N.rangeGraph.lapMatrix ℝ :=
  transpose_nodeEdgeMat_mul_self_eq_lapMatrix_of_isOrientationOf hD

/-- Spatial incidence Gram bound: `‖C Cᵀ‖ ≤ 2 δ_max`. -/
theorem l2_opNorm_nodeEdgeMat_mul_transpose_le [Fintype V] [DecidableEq V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    [DecidableRel N.rangeGraph.Adj] (hD : D.IsOrientationOf N.rangeGraph) {maxDeg : ℕ}
    (hdeg : ∀ v : V, N.rangeGraph.degree v ≤ maxDeg) :
    ‖nodeEdgeMat D * (nodeEdgeMat D)ᵀ‖ ≤ 2 * (maxDeg : ℝ) := by
  rw [← l2_opNorm_transpose_mul_self_eq_mul_transpose,
    transpose_nodeEdgeMat_mul_self_eq_lapMatrix N hD]
  exact l2_opNorm_lapMatrix_le_two_mul N.rangeGraph hdeg

private lemma l2_opNorm_one_kron_mat_kron_one_le {a m n b : Type*} [Fintype a] [DecidableEq a]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
    (C : Matrix m n ℝ) : ‖((1 : Matrix a a ℝ) ⊗ₖ C) ⊗ₖ (1 : Matrix b b ℝ)‖ ≤ ‖C‖ := by
  classical
  calc ‖((1 : Matrix a a ℝ) ⊗ₖ C) ⊗ₖ (1 : Matrix b b ℝ)‖
      = ‖(1 : Matrix a a ℝ)‖ * ‖C‖ * ‖(1 : Matrix b b ℝ)‖ := by
          rw [Matrix.l2_opNorm_kronecker, Matrix.l2_opNorm_kronecker]
    _ ≤ 1 * ‖C‖ * 1 := by gcongr <;> exact Matrix.l2_opNorm_one_le
    _ = ‖C‖ := by ring

private lemma l2_opNorm_mat_kron_one_kron_one_le {a m n b : Type*} [Fintype a]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
    (C : Matrix a m ℝ) : ‖(C ⊗ₖ (1 : Matrix n n ℝ)) ⊗ₖ (1 : Matrix b b ℝ)‖ ≤ ‖C‖ := by
  classical
  calc ‖(C ⊗ₖ (1 : Matrix n n ℝ)) ⊗ₖ (1 : Matrix b b ℝ)‖
      = ‖C‖ * ‖(1 : Matrix n n ℝ)‖ * ‖(1 : Matrix b b ℝ)‖ := by
          rw [Matrix.l2_opNorm_kronecker, Matrix.l2_opNorm_kronecker]
    _ ≤ ‖C‖ * 1 * 1 := by gcongr <;> exact Matrix.l2_opNorm_one_le
    _ = ‖C‖ := by ring

/-- Spatio-temporal incidence Gram bound: `‖A Aᵀ‖ ≤ 2 δ_max`. -/
theorem l2_opNorm_matA_mul_transpose_le [Fintype V] [DecidableEq V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    [DecidableRel N.rangeGraph.Adj] (hD : D.IsOrientationOf N.rangeGraph) {maxDeg : ℕ}
    (hdeg : ∀ v : V, N.rangeGraph.degree v ≤ maxDeg) :
    ‖matA D p T * (matA D p T)ᵀ‖ ≤ 2 * (maxDeg : ℝ) := by
  rw [← l2_opNorm_sq_eq_mul_transpose, matA_def]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (l2_opNorm_one_kron_mat_kron_one_le (nodeEdgeMat D)) 2).trans ?_
  rw [l2_opNorm_sq_eq_mul_transpose]; exact l2_opNorm_nodeEdgeMat_mul_transpose_le N hD hdeg

/-- Anchor selector Gram identity `E₀ᵀ E₀ = diag(|𝒜_i|)`. -/
theorem transpose_anchorSelMat_mul_self [Fintype V] [DecidableEq V]
    (anchorRange : V → Finset K) :
    (anchorSelMat anchorRange)ᵀ * anchorSelMat anchorRange =
      Matrix.diagonal (fun i : V ↦ ((anchorRange i).card : ℝ)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, anchorSelMat_apply, Matrix.diagonal_apply,
    Fintype.sum_sigma]
  have hterm : ∀ v : V, (∑ _k : {k : K // k ∈ anchorRange v},
      (if i = v then (1 : ℝ) else 0) * (if j = v then 1 else 0)) =
      if v = i ∧ i = j then ((anchorRange v).card : ℝ) else 0 := fun v ↦ by
    by_cases hvi : i = v <;> by_cases hvj : j = v
    · subst hvi; subst hvj; simp
    · subst hvi; simp [hvj, Ne.symm hvj]
    · simp [hvi, Ne.symm hvi]
    · simp [hvi, Ne.symm hvi]
  simp_rw [hterm]; by_cases hij : i = j <;> simp [hij]

/-- Anchor selector Gram bound: `‖E₀ E₀ᵀ‖ ≤ max_i |𝒜_i|`. -/
theorem l2_opNorm_anchorSelMat_mul_transpose_le [Fintype V] [DecidableEq V] [DecidableEq K]
    (anchorRange : V → Finset K) {maxAnchors : ℕ}
    (hanc : ∀ i : V, (anchorRange i).card ≤ maxAnchors) :
    ‖anchorSelMat anchorRange * (anchorSelMat anchorRange)ᵀ‖ ≤ (maxAnchors : ℝ) := by
  rw [← l2_opNorm_transpose_mul_self_eq_mul_transpose, transpose_anchorSelMat_mul_self,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg maxAnchors)).mpr fun i ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr (hanc i)

/-- Spatio-temporal anchor selector Gram bound: `‖E Eᵀ‖ ≤ max_i |𝒜_i|`. -/
theorem l2_opNorm_matE_mul_transpose_le [Fintype V] [DecidableEq V] [DecidableEq K]
    (anchorRange : V → Finset K) (p T : ℕ) {maxAnchors : ℕ}
    (hanc : ∀ i : V, (anchorRange i).card ≤ maxAnchors) :
    ‖matE anchorRange p T * (matE anchorRange p T)ᵀ‖ ≤ (maxAnchors : ℝ) := by
  rw [← l2_opNorm_sq_eq_mul_transpose, matE_def]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (l2_opNorm_one_kron_mat_kron_one_le (anchorSelMat anchorRange)) 2).trans ?_
  rw [l2_opNorm_sq_eq_mul_transpose]
  exact l2_opNorm_anchorSelMat_mul_transpose_le anchorRange hanc

/-- Maximum vertex degree `δ^V_{\max}(T)` of the temporal path graph over a horizon of length
`T`: `0` when `T ≤ 1`, `1` when `T = 2`, and `2` when `2 < T`. -/
def velMaxDegree (T : ℕ) : ℕ := if T ≤ 1 then 0 else if T = 2 then 1 else 2

/-- Definitional formula for `velMaxDegree`. -/
theorem velMaxDegree_def (T : ℕ) :
    velMaxDegree T = if T ≤ 1 then 0 else if T = 2 then 1 else 2 := by rfl
/-- Evaluation of `velMaxDegree` for `T ≤ 1`. -/
@[simp] theorem velMaxDegree_of_le_one {T : ℕ} (hT : T ≤ 1) : velMaxDegree T = 0 := by
  rw [velMaxDegree_def, ite_eq_left_iff.mpr fun h ↦ absurd hT h]
/-- Evaluation of `velMaxDegree` at `T = 2`. -/
@[simp] theorem velMaxDegree_two : velMaxDegree 2 = 1 := by rw [velMaxDegree_def]; decide
/-- Evaluation of `velMaxDegree` for `2 < T`. -/
@[simp] theorem velMaxDegree_of_two_lt {T : ℕ} (hT : 2 < T) : velMaxDegree T = 2 := by
  rw [velMaxDegree_def, ite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Every vertex of `SimpleGraph.pathGraph T` has degree at most `velMaxDegree T`. -/
theorem pathGraph_degree_le_velMaxDegree (T : ℕ) :
    ∀ τ : Fin T, (SimpleGraph.pathGraph T).degree τ ≤ velMaxDegree T := by
  intro τ; rcases le_or_gt T 1 with hT1 | hT1
  · rw [velMaxDegree_of_le_one hT1]
    have hbot : (SimpleGraph.pathGraph T).neighborFinset τ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro σ hσ
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hσ; omega
    simp [SimpleGraph.degree, hbot]
  · by_cases hT2 : T = 2
    · subst hT2; rw [velMaxDegree_two]; fin_cases τ <;> decide
    · rw [velMaxDegree_of_two_lt (by omega)]
      have hsub : (SimpleGraph.pathGraph T).neighborFinset τ ⊆
          {⟨τ.1 - 1, by omega⟩, ⟨min (τ.1 + 1) (T - 1), by omega⟩} := by
        intro σ hσ; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hσ
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        rcases hσ with h | h <;> [right; left] <;> omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two

private def pathOrient (T : ℕ) : Digraph (Fin T) where Adj u v := u.1 = v.1 + 1

private lemma pathOrient_isOrientationOf (T : ℕ) :
    (pathOrient T).IsOrientationOf (SimpleGraph.pathGraph T) := by
  rw [Digraph.isOrientationOf_iff, Digraph.isOriented_iff]
  refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
  · dsimp [pathOrient] at huv hvu; omega
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]
    dsimp [pathOrient]; omega

private def pathOrientArcEquiv (T : ℕ) : Fin (T - 1) ≃ Arc (pathOrient T) where
  toFun k := ⟨(stepCurr k, stepPrev k), by simp [pathOrient]⟩
  invFun e := ⟨e.1.2.1, by have h := e.2; dsimp [pathOrient] at h; omega⟩
  left_inv _ := Fin.ext rfl
  right_inv e := Arc.ext (Fin.ext (e.2 : e.1.1.1 = e.1.2.1 + 1).symm) rfl

/-- Temporal step-difference Gram identity:
`(velStepMat T)ᵀ * velStepMat T = (SimpleGraph.pathGraph T).lapMatrix ℝ`. -/
theorem transpose_velStepMat_mul_self_eq_lapMatrix (T : ℕ) :
    (velStepMat T)ᵀ * velStepMat T = (SimpleGraph.pathGraph T).lapMatrix ℝ := by
  classical
  let _ : Fintype (Arc (pathOrient T)) := Fintype.ofFinite _
  rw [← transpose_nodeEdgeMat_mul_self_eq_lapMatrix_of_isOrientationOf
    (pathOrient_isOrientationOf T)]
  ext τ₁ τ₂; simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [← (pathOrientArcEquiv T).symm.sum_comp]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have he : ∀ τ : Fin T,
      velStepMat T ((pathOrientArcEquiv T).symm e) τ =
        nodeEdgeMat (pathOrient T) e τ := fun τ ↦ by
    rw [velStepMat_apply, nodeEdgeMat_apply_of_isOrientationOf (pathOrient_isOrientationOf T)]
    have hcurr : stepCurr ((pathOrientArcEquiv T).symm e) = e.1.1 :=
      Fin.ext (e.2 : e.1.1.1 = e.1.2.1 + 1).symm
    have hprev : stepPrev ((pathOrientArcEquiv T).symm e) = e.1.2 := rfl
    rw [hcurr, hprev]
  rw [he τ₁, he τ₂]

/-- Temporal difference Gram bound:
`‖C_{\mathrm{vel}, 1} C_{\mathrm{vel}, 1}ᵀ‖ ≤ 2 δ^V_{\max}(T)`. -/
theorem l2_opNorm_velStepMat_mul_transpose_le (T : ℕ) :
    ‖velStepMat T * (velStepMat T)ᵀ‖ ≤ 2 * (velMaxDegree T : ℝ) := by
  rw [← l2_opNorm_transpose_mul_self_eq_mul_transpose, transpose_velStepMat_mul_self_eq_lapMatrix]
  exact l2_opNorm_lapMatrix_le_two_mul (SimpleGraph.pathGraph T)
    (pathGraph_degree_le_velMaxDegree T)

/-- Spatio-temporal velocity Gram bound: `‖N Nᵀ‖ ≤ 2 δ^V_{\max}(T)`. -/
theorem l2_opNorm_matN_mul_transpose_le (V : Type*) [Fintype V] [DecidableEq V] (p T : ℕ) :
    ‖matN V p T * (matN V p T)ᵀ‖ ≤ 2 * (velMaxDegree T : ℝ) := by
  rw [← l2_opNorm_sq_eq_mul_transpose, matN_def]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (l2_opNorm_mat_kron_one_kron_one_le (velStepMat T)) 2).trans ?_
  rw [l2_opNorm_sq_eq_mul_transpose]; exact l2_opNorm_velStepMat_mul_transpose_le T

end SpatialAnchorTemporalBounds

/-! ### Noise weight bounds, analytic Lipschitz constant, and network specialization -/

section NoiseAndLipschitzBound

variable {V K : Type*} {p T : ℕ}

private lemma l2_opNorm_diagonal_inv_le {α : Type*} [Fintype α] [DecidableEq α] {f : α → ℝ}
    {c : ℝ} (hc : 0 < c) (hf : ∀ x : α, c ≤ f x) :
    ‖Matrix.diagonal (fun x ↦ (f x)⁻¹)‖ ≤ c⁻¹ := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hc.le)).mpr fun x ↦ ?_
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hc.trans_le (hf x)).le)]; exact inv_anti₀ hc (hf x)

/-- Spectral norm bound `‖Σ_N‖ ≤ σ_N⁻¹` from uniform lower bound `σ_N ≤ σ_{ij}(τ)`. -/
theorem l2_opNorm_sigN_le [DecidableEq V] (N : DynLocNetwork V K p T) (D : Digraph V)
    [Fintype (Arc D)] {σN : ℝ} (hσN : 0 < σN)
    (hbound : ∀ τ : Fin T, ∀ e : Arc D, σN ≤ N.rangeStd τ e.1.1 e.1.2) :
    ‖sigN N D‖ ≤ σN⁻¹ := by
  rw [sigN_eq_diagonal]; exact l2_opNorm_diagonal_inv_le hσN fun r ↦ hbound r.1.1 r.1.2
/-- Spectral norm bound `‖Σ_A‖ ≤ σ_A⁻¹` from uniform lower bound `σ_A ≤ ς_{ik}(τ)`. -/
theorem l2_opNorm_sigA_le [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) {σA : ℝ} (hσA : 0 < σA)
    (hbound : ∀ τ : Fin T, ∀ ik : AnchorPair N.anchorRange, σA ≤ N.anchorStd τ ik.1 ik.2.1) :
    ‖sigA N‖ ≤ σA⁻¹ := by
  rw [sigA_eq_diagonal]; exact l2_opNorm_diagonal_inv_le hσA fun r ↦ hbound r.1.1 r.1.2
/-- Spectral norm bound `‖Σ_V‖ ≤ σ_V⁻¹` from uniform lower bound `σ_V ≤ σ_i(k)`. -/
theorem l2_opNorm_sigV_le [Fintype V] [DecidableEq V] (N : DynLocNetwork V K p T) {σV : ℝ}
    (hσV : 0 < σV) (hbound : ∀ k : Fin (T - 1), ∀ i : V, σV ≤ N.velStd k i) :
    ‖sigV N‖ ≤ σV⁻¹ := by
  rw [sigV_eq_diagonal]; exact l2_opNorm_diagonal_inv_le hσV fun r ↦ hbound r.1.1 r.1.2

/-- Closed-form spectral Lipschitz upper bound for `quadObj`:
`2 δ_{\max} / σ_N^2 + max_i |𝒜_i| / σ_A^2 + 2 δ^V_{\max}(T) / σ_V^2 +
(1 / σ_N^2 + 1 / σ_A^2 + 1 / σ_V^2)`. -/
noncomputable def lipschitzUpperBound (σN σA σV : ℝ) (maxDeg maxAnchors T : ℕ) : ℝ :=
  2 * (maxDeg : ℝ) / σN ^ 2 + (maxAnchors : ℝ) / σA ^ 2 +
    2 * (velMaxDegree T : ℝ) / σV ^ 2 + (1 / σN ^ 2 + 1 / σA ^ 2 + 1 / σV ^ 2)

/-- Definitional formula for `lipschitzUpperBound`. -/
theorem lipschitzUpperBound_def (σN σA σV : ℝ) (maxDeg maxAnchors T : ℕ) :
    lipschitzUpperBound σN σA σV maxDeg maxAnchors T =
      2 * (maxDeg : ℝ) / σN ^ 2 + (maxAnchors : ℝ) / σA ^ 2 +
        2 * (velMaxDegree T : ℝ) / σV ^ 2 + (1 / σN ^ 2 + 1 / σA ^ 2 + 1 / σV ^ 2) := by rfl
/-- Nonnegativity of `lipschitzUpperBound`. -/
theorem lipschitzUpperBound_nonneg (σN σA σV : ℝ) (maxDeg maxAnchors T : ℕ) :
    0 ≤ lipschitzUpperBound σN σA σV maxDeg maxAnchors T := by
  rw [lipschitzUpperBound_def]; positivity
/-- Strict positivity of `lipschitzUpperBound` for positive standard-deviation lower bounds. -/
theorem lipschitzUpperBound_pos {σN σA σV : ℝ} (hσN : 0 < σN) (hσA : 0 < σA) (hσV : 0 < σV)
    (maxDeg maxAnchors T : ℕ) : 0 < lipschitzUpperBound σN σA σV maxDeg maxAnchors T := by
  rw [lipschitzUpperBound_def]
  have h1 : 0 ≤ 2 * (maxDeg : ℝ) / σN ^ 2 + (maxAnchors : ℝ) / σA ^ 2 +
      2 * (velMaxDegree T : ℝ) / σV ^ 2 := by positivity
  have h2 : 0 < 1 / σN ^ 2 + 1 / σA ^ 2 + 1 / σV ^ 2 := by positivity
  linarith

/-- Main spectral upper bound `‖matM N D‖ ≤ lipschitzUpperBound σN σA σV maxDeg maxAnchors T`. -/
theorem l2_opNorm_matM_le_lipschitzUpperBound [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    [DecidableRel N.rangeGraph.Adj] (hD : D.IsOrientationOf N.rangeGraph)
    {σN σA σV : ℝ} (hσN : 0 < σN) (hσA : 0 < σA) (hσV : 0 < σV)
    (hN : ∀ τ : Fin T, ∀ e : Arc D, σN ≤ N.rangeStd τ e.1.1 e.1.2)
    (hA : ∀ τ : Fin T, ∀ ik : AnchorPair N.anchorRange, σA ≤ N.anchorStd τ ik.1 ik.2.1)
    (hV : ∀ k : Fin (T - 1), ∀ i : V, σV ≤ N.velStd k i)
    {maxDeg maxAnchors : ℕ} (hdeg : ∀ v : V, N.rangeGraph.degree v ≤ maxDeg)
    (hanc : ∀ v : V, (N.anchorRange v).card ≤ maxAnchors) :
    ‖matM N D‖ ≤ lipschitzUpperBound σN σA σV maxDeg maxAnchors T := by
  have hm1 : ‖matM1 N D‖ ≤ (σN⁻¹) ^ 2 * (2 * (maxDeg : ℝ) + 1) := by
    rw [matM1_l2_opNorm_eq_blkB1_mul_transpose]
    refine (l2_opNorm_blkB1_mul_transpose_le N D).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_sigN_le N D hσN hN) 2)
      (add_le_add (l2_opNorm_matA_mul_transpose_le N hD hdeg) le_rfl)
      (by positivity) (by positivity)
  have hm2 : ‖matM2 N D‖ ≤ (σA⁻¹) ^ 2 * ((maxAnchors : ℝ) + 1) := by
    rw [matM2_l2_opNorm_eq_blkB2_mul_transpose]
    refine (l2_opNorm_blkB2_mul_transpose_le N D).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_sigA_le N hσA hA) 2)
      (add_le_add (l2_opNorm_matE_mul_transpose_le N.anchorRange p T hanc) le_rfl)
      (by positivity) (by positivity)
  have hm3 : ‖matM3 N D‖ ≤ (σV⁻¹) ^ 2 * (2 * (velMaxDegree T : ℝ) + 1) := by
    rw [matM3_l2_opNorm_eq_blkB3_mul_transpose]
    refine (l2_opNorm_blkB3_mul_transpose_le N D).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_sigV_le N hσV hV) 2)
      (add_le_add (l2_opNorm_matN_mul_transpose_le V p T) le_rfl) (by positivity) (by positivity)
  calc ‖matM N D‖ ≤ ‖matM1 N D‖ + ‖matM2 N D‖ + ‖matM3 N D‖ := matM_l2_opNorm_le_add N D
    _ ≤ (σN⁻¹) ^ 2 * (2 * (maxDeg : ℝ) + 1) + (σA⁻¹) ^ 2 * ((maxAnchors : ℝ) + 1) +
          (σV⁻¹) ^ 2 * (2 * (velMaxDegree T : ℝ) + 1) := add_le_add (add_le_add hm1 hm2) hm3
    _ = lipschitzUpperBound σN σA σV maxDeg maxAnchors T := by
        rw [lipschitzUpperBound_def]; ring

/-- Concrete `L`-smoothness certificate for `quadObj N D` with Lipschitz gradient constant
`lipschitzUpperBound σN σA σV maxDeg maxAnchors T`. -/
theorem hasLipschitzGrad_quadObj_of_lipschitzUpperBound [Fintype V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    [DecidableRel N.rangeGraph.Adj] (hD : D.IsOrientationOf N.rangeGraph)
    {σN σA σV : ℝ} (hσN : 0 < σN) (hσA : 0 < σA) (hσV : 0 < σV)
    (hN : ∀ τ : Fin T, ∀ e : Arc D, σN ≤ N.rangeStd τ e.1.1 e.1.2)
    (hA : ∀ τ : Fin T, ∀ ik : AnchorPair N.anchorRange, σA ≤ N.anchorStd τ ik.1 ik.2.1)
    (hV : ∀ k : Fin (T - 1), ∀ i : V, σV ≤ N.velStd k i)
    {maxDeg maxAnchors : ℕ} (hdeg : ∀ v : V, N.rangeGraph.degree v ≤ maxDeg)
    (hanc : ∀ v : V, (N.anchorRange v).card ≤ maxAnchors) :
    TauCeti.HasLipschitzGrad (lipschitzUpperBound σN σA σV maxDeg maxAnchors T)
      (quadObj N D) (quadGrad N D) := by
  classical
  exact (hasLipschitzGrad_quadObj N D).mono
    (l2_opNorm_matM_le_lipschitzUpperBound N hD hσN hσA hσV hN hA hV hdeg hanc)

/-- Maximum number of connected anchors `max_i |𝒜_i|` across nodes (`0` when `V` is empty). -/
def maxAnchorDegree [Fintype V] (anchorRange : V → Finset K) : ℕ :=
  Finset.univ.sup fun i ↦ (anchorRange i).card
/-- Definitional formula for `maxAnchorDegree`. -/
theorem maxAnchorDegree_def [Fintype V] (anchorRange : V → Finset K) :
    maxAnchorDegree anchorRange = Finset.univ.sup fun i ↦ (anchorRange i).card := by rfl
/-- Every node's anchor count is bounded by `maxAnchorDegree anchorRange`. -/
theorem card_anchorRange_le_maxAnchorDegree [Fintype V] (anchorRange : V → Finset K) (i : V) :
    (anchorRange i).card ≤ maxAnchorDegree anchorRange := by
  rw [maxAnchorDegree_def]
  exact Finset.le_sup (f := fun j ↦ (anchorRange j).card) (Finset.mem_univ i)

private lemma lt_dite_card_pos_inf' {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ x : α, 0 < f x) :
    0 < if h : 0 < Fintype.card α then
      let _ : Nonempty α := Fintype.card_pos_iff.mp h
      Finset.univ.inf' Finset.univ_nonempty f
    else 1 := by
  split_ifs with h
  · let _ : Nonempty α := Fintype.card_pos_iff.mp h
    rw [Finset.lt_inf'_iff]; exact fun x _ ↦ hf x
  · exact one_pos

/-- Minimum node-node range standard deviation across `(τ, e) : Fin T × Arc D`
(`1` when empty). -/
noncomputable def minRangeStd (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    ℝ :=
  if h : 0 < Fintype.card (Fin T × Arc D) then
    let _ : Nonempty (Fin T × Arc D) := Fintype.card_pos_iff.mp h
    Finset.univ.inf' Finset.univ_nonempty fun q : Fin T × Arc D ↦ N.rangeStd q.1 q.2.1.1 q.2.1.2
  else 1
/-- Definitional formula for `minRangeStd`. -/
theorem minRangeStd_def (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)] :
    minRangeStd N D = if h : 0 < Fintype.card (Fin T × Arc D) then
      let _ : Nonempty (Fin T × Arc D) := Fintype.card_pos_iff.mp h
      Finset.univ.inf' Finset.univ_nonempty fun q : Fin T × Arc D ↦
        N.rangeStd q.1 q.2.1.1 q.2.1.2
    else 1 := by rfl
/-- Evaluation of `minRangeStd` when `Fin T × Arc D` is nonempty. -/
theorem minRangeStd_eq_inf' (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    [Nonempty (Fin T × Arc D)] :
    minRangeStd N D = Finset.univ.inf' Finset.univ_nonempty
      fun q : Fin T × Arc D ↦ N.rangeStd q.1 q.2.1.1 q.2.1.2 := by
  rw [minRangeStd_def, dite_eq_left Fintype.card_pos]
/-- Strict positivity of `minRangeStd` when `D` orients `N.rangeGraph`. -/
theorem minRangeStd_pos (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph) : 0 < minRangeStd N D := by
  rw [minRangeStd_def]
  exact lt_dite_card_pos_inf' fun q ↦ N.rangeStd_pos q.1 (q.2.graph_adj_of_isOrientationOf hD)
/-- Lower-bound property `minRangeStd N D ≤ N.rangeStd τ e.1.1 e.1.2`. -/
theorem minRangeStd_le (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    (τ : Fin T) (e : Arc D) : minRangeStd N D ≤ N.rangeStd τ e.1.1 e.1.2 := by
  let _ : Nonempty (Fin T × Arc D) := ⟨(τ, e)⟩
  rw [minRangeStd_eq_inf']; exact Finset.inf'_le _ (Finset.mem_univ (τ, e))

/-- Minimum node-anchor range standard deviation across `(τ, ik)` (`1` when empty). -/
noncomputable def minAnchorStd [Fintype V] (N : DynLocNetwork V K p T) : ℝ :=
  if h : 0 < Fintype.card (Fin T × AnchorPair N.anchorRange) then
    let _ : Nonempty (Fin T × AnchorPair N.anchorRange) := Fintype.card_pos_iff.mp h
    Finset.univ.inf' Finset.univ_nonempty fun q : Fin T × AnchorPair N.anchorRange ↦
      N.anchorStd q.1 q.2.1 q.2.2.1
  else 1
/-- Definitional formula for `minAnchorStd`. -/
theorem minAnchorStd_def [Fintype V] (N : DynLocNetwork V K p T) :
    minAnchorStd N = if h : 0 < Fintype.card (Fin T × AnchorPair N.anchorRange) then
      let _ : Nonempty (Fin T × AnchorPair N.anchorRange) := Fintype.card_pos_iff.mp h
      Finset.univ.inf' Finset.univ_nonempty fun q : Fin T × AnchorPair N.anchorRange ↦
        N.anchorStd q.1 q.2.1 q.2.2.1
    else 1 := by rfl
/-- Evaluation of `minAnchorStd` when `Fin T × AnchorPair N.anchorRange` is nonempty. -/
theorem minAnchorStd_eq_inf' [Fintype V] (N : DynLocNetwork V K p T)
    [Nonempty (Fin T × AnchorPair N.anchorRange)] :
    minAnchorStd N = Finset.univ.inf' Finset.univ_nonempty
      fun q : Fin T × AnchorPair N.anchorRange ↦ N.anchorStd q.1 q.2.1 q.2.2.1 := by
  rw [minAnchorStd_def, dite_eq_left Fintype.card_pos]
/-- Strict positivity of `minAnchorStd`. -/
theorem minAnchorStd_pos [Fintype V] (N : DynLocNetwork V K p T) : 0 < minAnchorStd N := by
  rw [minAnchorStd_def]; exact lt_dite_card_pos_inf' fun q ↦ N.anchorStd_pos q.1 q.2.mem
/-- Lower-bound property `minAnchorStd N ≤ N.anchorStd τ ik.1 ik.2.1`. -/
theorem minAnchorStd_le [Fintype V] (N : DynLocNetwork V K p T) (τ : Fin T)
    (ik : AnchorPair N.anchorRange) : minAnchorStd N ≤ N.anchorStd τ ik.1 ik.2.1 := by
  let _ : Nonempty (Fin T × AnchorPair N.anchorRange) := ⟨(τ, ik)⟩
  rw [minAnchorStd_eq_inf']; exact Finset.inf'_le _ (Finset.mem_univ (τ, ik))

/-- Minimum velocity step-distance standard deviation across `(k, i)` (`1` when empty). -/
noncomputable def minVelStd [Fintype V] (N : DynLocNetwork V K p T) : ℝ :=
  if h : 0 < Fintype.card (Fin (T - 1) × V) then
    let _ : Nonempty (Fin (T - 1) × V) := Fintype.card_pos_iff.mp h
    Finset.univ.inf' Finset.univ_nonempty fun q : Fin (T - 1) × V ↦ N.velStd q.1 q.2
  else 1
/-- Definitional formula for `minVelStd`. -/
theorem minVelStd_def [Fintype V] (N : DynLocNetwork V K p T) :
    minVelStd N = if h : 0 < Fintype.card (Fin (T - 1) × V) then
      let _ : Nonempty (Fin (T - 1) × V) := Fintype.card_pos_iff.mp h
      Finset.univ.inf' Finset.univ_nonempty fun q : Fin (T - 1) × V ↦ N.velStd q.1 q.2
    else 1 := by rfl
/-- Evaluation of `minVelStd` when `Fin (T - 1) × V` is nonempty. -/
theorem minVelStd_eq_inf' [Fintype V] (N : DynLocNetwork V K p T) [Nonempty (Fin (T - 1) × V)] :
    minVelStd N =
      Finset.univ.inf' Finset.univ_nonempty fun q : Fin (T - 1) × V ↦ N.velStd q.1 q.2 := by
  rw [minVelStd_def, dite_eq_left Fintype.card_pos]
/-- Strict positivity of `minVelStd`. -/
theorem minVelStd_pos [Fintype V] (N : DynLocNetwork V K p T) : 0 < minVelStd N := by
  rw [minVelStd_def]; exact lt_dite_card_pos_inf' fun q ↦ N.velStd_pos q.1 q.2
/-- Lower-bound property `minVelStd N ≤ N.velStd k i`. -/
theorem minVelStd_le [Fintype V] (N : DynLocNetwork V K p T) (k : Fin (T - 1)) (i : V) :
    minVelStd N ≤ N.velStd k i := by
  let _ : Nonempty (Fin (T - 1) × V) := ⟨(k, i)⟩
  rw [minVelStd_eq_inf']; exact Finset.inf'_le _ (Finset.mem_univ (k, i))

/-- Direct network-only spectral norm bound on `matM N D` without uninstantiated scalar
parameters. -/
theorem l2_opNorm_matM_le_networkBounds [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) [DecidableRel N.rangeGraph.Adj] {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph) :
    ‖matM N D‖ ≤ lipschitzUpperBound (minRangeStd N D) (minAnchorStd N) (minVelStd N)
      N.rangeGraph.maxDegree (maxAnchorDegree N.anchorRange) T :=
  l2_opNorm_matM_le_lipschitzUpperBound N hD (minRangeStd_pos N hD) (minAnchorStd_pos N)
    (minVelStd_pos N) (minRangeStd_le N D) (minAnchorStd_le N) (minVelStd_le N)
    (N.rangeGraph.degree_le_maxDegree) (card_anchorRange_le_maxAnchorDegree N.anchorRange)

/-- Direct network-only `L`-smoothness certificate for `quadObj N D` using canonical network
standard-deviation minima and maximum degrees. -/
theorem hasLipschitzGrad_quadObj_of_networkBounds [Fintype V]
    (N : DynLocNetwork V K p T) [DecidableRel N.rangeGraph.Adj] {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph) :
    TauCeti.HasLipschitzGrad
      (lipschitzUpperBound (minRangeStd N D) (minAnchorStd N) (minVelStd N)
        N.rangeGraph.maxDegree (maxAnchorDegree N.anchorRange) T)
      (quadObj N D) (quadGrad N D) := by
  classical
  exact (hasLipschitzGrad_quadObj N D).mono (l2_opNorm_matM_le_networkBounds N hD)

end NoiseAndLipschitzBound

end Papers.arxiv_2304_05988
